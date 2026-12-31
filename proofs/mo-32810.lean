import OMAStatements.S_mo_32810
-- Problem: Are the eigenvalues of the Laplacian of a generic Kähler metric simple?
-- Upstream: formal-conjectures statements/mo-32810.lean:0 (declaration OMA.S_mo_32810.main)
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/IntegralEquation/NystromPerturbation.lean#L140 (lemma oM)
-- Source: https://mathoverflow.net/questions/160659 (asked by Daniel; proof credit @evnsnclr; namespaces aF, aI)
-- Source: https://webhomes.maths.ed.ac.uk/cheltsov/cambridge/pdf/tian97.pdf
open _root_ renaming AEMeasurable→aA5,AddCommGroup→aA7,BorelSpace→aA8,ChartedSpace→aA9,CompactSpace→aAa,CompleteSpace→aAb,ConnectedSpace→aAd,ContDiff→aAe,ContDiffAt→aAf,ContDiffOn→aAg,Continuous→aAh,ContinuousAt→aAi,ContinuousOn→aAj,DecidableEq→aAk,DenseRange→aAl,DifferentiableAt→aAm,ENNReal→aAn,EuclideanSpace→aAo,Filter→aAp,FiniteDimensional→aAq,Finset→aAr,Fintype→aAs,HasCompactSupport→aAt,HasDerivAt→aAu,HasFDerivAt→aAv,InnerProductSpace→aAw,IsClosed→aAy,IsCompact→aAz,IsCompactOperator→aB0,IsManifold→aB2,IsOpen→aB3,IsUnit→aB4,Matrix→aB6,MeasurableSet→aB7,MeasurableSpace→aB8,NormedAddCommGroup→aBb,NormedSpace→aBc,OpenPartialHomeomorph→aBd,StrictMono→aBf,T2Space→aBg,TopologicalSpace→aBi,WithTop→aBj,abs_add_le→aBk,abs_mul→aBl,abs_nonneg→aBm,abs_of_pos→aBn,abs_real_inner_le_norm→aBo,abs_sub→aBp,add_comm→aBq,add_le_add→aBr,add_le_add_right→aBs,add_nonneg→aBt,add_zero→aBu,atlas→aBx,chartAt→aBy,chart_mem_atlas→aBz,congrArg→aC0,congrFun→aC1,contDiffAt_const→aC2,contDiffGroupoid→aC3,contDiffOn_const→aC4,contMDiffOn_chart_symm→aC5,continuousAt_const→aC6,continuousAt_matrix_inv→aC7,continuousOn_const→aC8,continuous_apply→aC9,continuous_const→aCa,continuous_fst→aCb,continuous_iff_continuousAt→aCc,continuous_matrix→aCd,continuous_snd→aCe,deriv→aCf,differentiableAt_const→aCg,dist_eq_norm→aCh,div_eq_inv_mul→aCi,div_le_iff₀→aCj,div_le_one→aCk,div_mul_eq_mul_div→aCl,dotProduct→aCm,extDeriv→aCo,fderiv→aCp,fderiv_comp→aCq,fderiv_const_apply→aCr,fderiv_const_mul→aCs,fderiv_fun_add→aCt,fderiv_fun_mul→aCu,fderiv_fun_sum→aCv,finsum_eq_sum_of_support_subset→aCw,ge_mem_nhds→aCx,half_pos→aCy,hasDerivAt_const→aCz,hasDerivAt_id→aD0,hasFDerivAt_const→aD1,hasFDerivAt_id→aD2,image_eq_zero_of_notMem_tsupport→aD3,inner_add_left→aD4,inner_sub_left→aD5,inner_sub_right→aD6,inner_zero_left→aD7,inner_zero_right→aD8,inv_le_one_of_one_le₀→aDh,inv_mul_cancel₀→aDi,inv_mul_eq_div→aDj,isClosed_eq→aDk,isClosed_tsupport→aDl,isOpen_lt→aDm,iteratedFDeriv→aDn,le_abs_self→aDp,le_add_of_nonneg_left→aDq,le_add_of_nonneg_right→aDr,le_div_iff₀→aDs,le_max_left→aDt,le_max_right→aDu,le_of_sq_le_sq→aDv,le_rfl→aDw,le_top→aDx,map_sum→aDy,mem_chart_source→aE0,minSmoothness_of_isRCLikeNormedField→aE1,modelWithCornersSelf_coe→aE2,modelWithCornersSelf_coe_symm→aE3,mul_comm→aE4,mul_le_mul→aE5,mul_le_mul_of_nonneg_left→aE6,mul_le_mul_of_nonneg_right→aE7,mul_le_of_le_one_left→aE8,mul_left_cancel₀→aE9,mul_nonneg→aEa,mul_pow→aEb,nhdsWithin_le_nhds→aEc,norm_add_le→aEd,norm_le_pi_norm→aEe,norm_mul→aEf,norm_nonneg→aEg,norm_smul→aEh,norm_sub_le→aEi,norm_zero→aEj,one_ne_zero→aEk,one_pos→aEl,one_smul→aEm,pow_eq_zero_iff→aEo,pow_le_pow_left₀→aEp,real_inner_comm→aEq,real_inner_self_eq_norm_sq→aEr,real_inner_smul_left→aEs,real_inner_smul_right→aEt,smul_eq_mul→aEv,smul_smul→aEw,smul_zero→aEx,sq_abs→aEy,sq_nonneg→aEz,sq_pos_of_pos→aF0,squeeze_zero_norm'→aF1,sub_eq_zero→aF2,sub_self→aF3,sub_zero→aF4,subset_closure→aF5,subset_tsupport→aF6,tendsto_const_nhds→aF7,tendsto_nhds_unique→aF8,tsupport→aF9,two_ne_zero→aFa,zero_add→aFc,zero_le_one→aFd,zero_ne_one→aFe,zero_smul→aFf
open MeasureTheory renaming AEStronglyMeasurable→aA6,Integrable→aAx,IsFiniteMeasure→aB1,Measure→aB9,MemLp→aBa,ae_restrict_mem→aBv,integral_add→aD9,integral_congr_ae→aDa,integral_const_mul→aDb,integral_finsetSum→aDc,integral_mono→aDd,integral_mono_of_nonneg→aDe,integral_nonneg→aDf,integral_sub→aDg,memLp_finsetSum'→aDz,setIntegral_eq_integral_of_forall_compl_eq_zero→aEu,withDensity_absolutelyContinuous→aFb
open OMA.S_mo_32810 renaming ComplexModel→aAc,KahlerPotential→aB5,SmoothRealFun→aBe,kahlerPotentialTopology→aDo,perturbedMetric→aEn
open Filter renaming Tendsto→aBh,atTop→aBw,eventually_ge_atTop→aCn,eventually_all_finset→aGl
open Asymptotics.IsBigO renaming of_bound→aFg
open Complex renaming I→aFh,I_mul_I→aFi,basisOneI→aFj,norm_real→aFk,reCLM→aFl
open ContDiffAt renaming sum→aFm
open Continuous renaming integrable_of_hasCompactSupport→aFn
open ContinuousAlternatingMap renaming compContinuousLinearMap_apply→aFo
open ContinuousAt renaming comp→aFp
open ContinuousLinearEquiv renaming ofBijective→aFq
open ContinuousLinearMap renaming add_apply→aFr,apply→aFs,coe_injective→aFt,compL→aFu,comp_apply→aFv,ext→aFw,fderiv→aFx,id→aFy,le_of_opNorm_le→aFz,mul→aG0,neg_apply→aG1,smulRight_apply→aG2,smul_apply→aG3,sum_apply→aG4,zero_apply→aG5
open ContinuousMap renaming coe_sum→aG6,ext→aG7,mul_apply→aG8,norm_le→aG9,smul_apply→aGa,toLp→aGb
open DFunLike renaming congr_fun→aGc
open DifferentiableAt renaming fun_sum→aGd
open ENNReal renaming ofReal→aGe,ofReal_ne_top→aGf,toReal_mono→aGg,toReal_ofReal→aGh
open Eq renaming trans→aGi
open Filter.Eventually renaming of_forall→aGj,mono→aGk
open Fin renaming castLE→aGm
open FiniteDimensional renaming of_injective→aGn
open Finset renaming abs_sum_le_sum_abs→aGo,induction_on→aGp,mem_univ→aGq,mul_sum→aGr,single_le_sum→aGs,sum_add_distrib→aGt,sum_apply→aGu,sum_comm→aGv,sum_congr→aGw,sum_const_zero→aGx,sum_eq_zero→aGy,sum_insert→aGz,sum_le_sum→aH0,sum_mul→aH1,sum_nonneg→aH2,sum_sub_distrib→aH3,univ→aH4
open Fintype renaming card→aH5,sum_prod_type→aH6
open Function renaming Bijective→aH7,Injective→aH8,Surjective→aH9,comp_apply→aHa,comp_def→aHb,comp_id→aHc,id_comp→aHd,support→aHe
open HasCompactSupport renaming of_compactSpace→aHf
open IsManifold renaming chart_mem_maximalAtlas→aHg,subset_maximalAtlas→aHh
open MeasureTheory.L1 renaming integrable_coeFn→aHi
open MeasureTheory.L2 renaming inner_def→aHj
open LinearMap renaming BilinForm→aHk,add_apply→aHn,ext→aHo,extendOfNorm_eq→aHp,ker→aHq,ker_eq_bot→aHr,ker_eq_bot'→aHs,mk₂→aHt,opNorm_extendOfNorm_le→aHu,range→aHv,smul_apply→aHw,toContinuousLinearMap→aHx,toMatrix→aHy
open LinearMap.BilinForm renaming toMatrix_apply→aHl,toMatrix_comp→aHm
open MeasureTheory.Lp renaming coeFn_add→aHz,coeFn_smul→aI0,norm_le_mul_norm_of_ae_le_mul→aI1
open Matrix renaming add_apply→aI2,add_mul→aI3,det_mul→aI4,det_transpose→aI5,diag→aI6,kronecker_mulVec_vec→aI7,mulVec→aI8,mul_add→aI9,mul_apply→aIa,mul_assoc→aIb,mul_inv_rev→aIc,mul_nonsing_inv→aId,mul_one→aIe,mul_smul→aIf,nonsing_inv_mul→aIg,norm_entry_le_entrywise_sup_norm→aIh,of→aIi,one_mul→aIj,smul_apply→aIk,smul_mul→aIl,sub_mul→aIm,trace→aIn,trace_add→aIo,trace_mul_comm→aIp,trace_smul→aIq,trace_sub→aIr,trace_zero→aIs,transpose_nonsing_inv→aIt,transpose_transpose→aIu,vecMulVec→aIv
open MeasureTheory.Measure renaming map→aIw,map_apply_of_aemeasurable→aIx,restrict_apply→aIy,restrict_apply_univ→aIz,restrict_biUnion_congr→aJ0,restrict_restrict→aJ1,smul_apply→aJ2
open MeasureTheory.MemLp renaming toLp_const_smul→aJ3,toLp_sub→aJ4
open Metric renaming ball→aJ5,closedBall→aJ6,mem_ball_self→aJ7,mem_closure_iff→aJ8,tendstoUniformlyOn_iff→aJ9,tendsto_nhds→aJa
open Module.Basis renaming equivFun_apply→aJb
open Module renaming finrank→aJc
open MultilinearMap renaming toLinearMap_apply→aJd
open OpenPartialHomeomorph renaming trans_source→aJe
open Pi renaming add_apply→aJf,mul_apply→aJg,single→aJh,smul_apply→aJi
open Real renaming abs_cos_le_one→aJj,abs_sin_le_one→aJk,cos→aJl,dist_eq→aJm,le_sqrt_of_sq_le→aJn,mul_self_sqrt→aJo,norm_eq_abs→aJp,norm_of_nonneg→aJq,pi→aJr,sin→aJs,sq_sqrt→aJt,sqrt→aJu,sqrt_nonneg→aJv
open Ring renaming inverse→aJw,inverse_eq_inv→aJx
open SchwartzMap renaming compCLMOfContinuousLinearEquiv→aJy,lineDerivOp_apply_eq_fderiv→aJz,lineDerivOp_compCLMOfContinuousLinearEquiv→aK0,norm_fourier_toL2_eq→aK1,postcompCLM_apply→aK2,smul_apply→aK3,sum_apply→aK4
open Set renaming image_id→aK5
open Submodule renaming subtype→aK6
open Subsingleton renaming elim→aK7
open Subtype renaming ext→aK8,val→aK9
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace BigOperators ENNReal NNReal Topology
noncomputable section
section
namespace OMA.aF
variable {n:ℕ}{M:Type*}[aBi M]
abbrev aA(n:ℕ):=Fin n→ℂ
abbrev aZ(n:ℕ):=aA n →L[ℝ] aA n →L[ℝ] ℝ
variable [aA9 (aA n) M]
def aD(n:ℕ):Module.Basis (Fin n×Fin 2) ℝ (aA n):=
 (Pi.basis λ_:Fin n=>aFj).reindex (Equiv.sigmaEquivProd _ _)
def aE(g:aZ n):aB6 (Fin n×Fin 2) (Fin n×Fin 2) ℝ:=
 λi j=>g (aD n i) (aD n j)
def mulI(u:aA n):aA n:=λi=>aFh*u i
structure Ku (n:ℕ) (M:Type*) [aBi M]
  [aA9 (aA n) M] [aB8 M] where
 metric:M→ aA n→ aZ n
 smooth:∀ c,aAg ℝ ∞ (metric c) (aBy (aA n) c).target
 symmetric:∀ c,∀ z∈(aBy (aA n) c).target,∀ u v,
  metric c z u v=metric c z v u
 positive:∀ c,∀ z∈(aBy (aA n) c).target,∀ u≠0,0< metric c z u u
 hermitian:∀ c,∀ z∈(aBy (aA n) c).target,∀ u v,
  metric c z (mulI u) (mulI v)=metric c z u v
 compatible:∀ a b p,p∈(aBy (aA n) a).source →
  p∈(aBy (aA n) b).source→∀ u v,
   let e:=aBy (aA n) a
   let e':=aBy (aA n) b
   let D:=aCp ℝ (λz=>e' (e.symm z)) (e p)
   metric a (e p) u v=metric b (e' p) (D u) (D v)
 closed:∀ c,∀ z∈(aBy (aA n) c).target,∀ u v w,
  let D:=aCp ℝ (metric c) z
  D u (mulI v) w+D v (mulI w) u+D w (mulI u) v=0
 aB:aB9 M
 topWedge_in_chart:∀ c,
  let e:=aBy (aA n) c
  aIw e (aB.restrict e.source) =
   (volume.restrict e.target).withDensity
    (λz=>aGe ((n.factorial:ℝ)*aJu (aE (metric c z)).det))
def bV(v:M→ℝ)(x:M):aA n →L[ℝ] ℝ:=
 let e:=aBy (aA n) x
 aCp ℝ (λz=>v (e.symm z)) (e x)
def fU(v:M→ℝ):Prop:=
 (∀ c:M,let e:=aBy (aA n) c
  aAg ℝ 1 (λz=>v (e.symm z)) e.target) ∧
 ∃ x:M,bV (n:=n) v x≠0
variable [aB8 M]
def bF(g:Ku n M)(v:M→ℝ)(x:M):ℝ:=
 let A:=aE (g.metric x (aBy (aA n) x x))
 let d:=λi=>bV v x (aD n i)
 aCm d (A⁻¹.mulVec d)
end OMA.aF
open ProbabilityTheory
namespace OMA.aI
open OMA.aF
lemma aN{n:ℕ}{G:aZ n}(hsym:∀ u v,G u v=G v u)(hpos:∀ u≠0,0< G u u):(aE G).PosDef:=by
 classical
 let b:=aD n
 refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
 ·ext i j
  simpa[Matrix.conjTranspose_apply,aE] using hsym (b j) (b i)
 ·intro x hx
  let u:aA n:=b.equivFun.symm x
  have hu:u≠0:=λh=>hx (b.equivFun.symm.injective (h.trans (map_zero _).symm))
  have repr:(∑ i,x i•b i)=u:=by
   have hr (i:Fin n×Fin 2):b.repr u i=x i:=by
    rw[←aJb]
    exact aC1 (b.equivFun.apply_symm_apply x) i
   simpa only[hr] using b.sum_repr u
  have h:=hpos u hu
  rw[←repr] at h
  simp only[aDy,aG4,map_smul,aG3,aEv,aGr] at h
  simp only[star_trivial,aCm,aI8,aE,aGr]
  change 0< ∑ i,∑ j,x i*(G (b i) (b j)*x j)
  have hEq:(∑ i,∑ j,x i*(G (b i) (b j)*x j)) =
    ∑ i,∑ j,x i*(x j*G (b j) (b i)):=by
   apply aGw rfl
   intro i hi
   apply aGw rfl
   intro j hj
   rw[hsym (b j) (b i)]
   ring
  rw[hEq]
  exact h
lemma mF{n:ℕ}{M:Type*}[aBi M][aA9 (aA n) M]{v:M→ℝ}(hv:fU (n:=n) v):aAh v:=by
 rw[aCc]
 intro x
 let e:=aBy (aA n) x
 have hx:x∈e.source:=aE0 (H:=aA n) x
 have hcont:=(hv.1 x).continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source hx))
 apply (hcont.comp (e.continuousAt hx)).congr_of_eventuallyEq
 filter_upwards[e.open_source.mem_nhds hx] with y hy
 exact aC0 v (e.left_inv hy).symm
section DualNorm
open Matrix
open scoped MatrixOrder
lemma kG{n:ℕ}(x:Fin n×Fin 2→ℝ):∑ i,x i•aD n i=(aD n).equivFun.symm x:=by
 let b:=aD n
 have hr (i:Fin n×Fin 2):b.repr (b.equivFun.symm x) i=x i:=by
  rw[←aJb]
  exact aC1 (b.equivFun.apply_symm_apply x) i
 simpa only[hr] using b.sum_repr (b.equivFun.symm x)
lemma nV{n:ℕ}(G:aZ n)(x:Fin n×Fin 2→ℝ)(i:Fin n×Fin 2):(aE G).mulVec x i=G (aD n i) ((aD n).equivFun.symm x):=by
 rw[←kG]
 simp[aI8,aCm,aE,aE4]
def fG{n:ℕ}(G:aZ n)(d:aA n →L[ℝ] ℝ):aA n:=
 (aD n).equivFun.symm
  ((aE G)⁻¹.mulVec (λi=>d (aD n i)))
lemma kA{n:ℕ}{G:aZ n}(hs:∀ u v,G u v=G v u)(hp:∀ u≠0,0< G u u)(d:aA n →L[ℝ] ℝ)(u:aA n):G u (fG G d)=d u:=by
 let b:=aD n
 let A:=aE G
 have hA:aB4 A.det:=isUnit_iff_ne_zero.mpr (aN hs hp).det_pos.ne'
 let v:Fin n×Fin 2→ℝ:=λi=>d (b i)
 have hcoord (i:Fin n×Fin 2):G (b i) (fG G d)=d (b i):=by
  change G (b i) (b.equivFun.symm (A⁻¹.mulVec v))=v i
  rw[←nV,Matrix.mulVec_mulVec,aId _ hA,Matrix.one_mulVec]
 rw[←b.sum_repr u]
 simp only[aDy,aG4,map_smul,aG3,hcoord]
lemma oC{n:ℕ}{G:aZ n}(hp:∀ u≠0,0< G u u){u v:aA n}(h:∀ w,G w u=G w v):u=v:=by
 by_contra hne
 have hpos:=hp (u-v) (sub_ne_zero.mpr hne)
 rw[map_sub,h (u-v),aF3] at hpos
 exact (lt_irrefl 0) hpos
lemma fV{n:ℕ}(G:aZ n)(d e:aA n →L[ℝ] ℝ):e (fG G d)=(λi=>e (aD n i)) ⬝ᵥ (aE G)⁻¹.mulVec (λi=>d (aD n i)):=by
 unfold fG
 rw[←kG]
 simp[aCm,aE4]
def cB(n:ℕ):aA n →L[ℝ] aA n:=
 (aFh•aFy ℂ (aA n)).restrictScalars ℝ
lemma fN{n:ℕ}(u:aA n) :
  cB n u=mulI u:=rfl
lemma dM{n:ℕ}(u:aA n):cB n (cB n u)=-u:=by
 ext i
 simp only[fN,mulI,mul_assoc,Pi.neg_apply]
 rw[←mul_assoc,aFi,neg_one_mul]
end DualNorm
section HessianNorm
open Matrix
open scoped MatrixOrder Kronecker
def bT{ι:Type*}[aAs ι][aAk ι](A:aB6 ι ι ℝ)(K:ι×ι→ℝ):ℝ:=
 K ⬝ᵥ (A⁻¹ ⊗ₖ A⁻¹).mulVec K
lemma rC{ι:Type*}[aAs ι][aAk ι]{A:aB6 ι ι ℝ}(hA:A.PosDef)(K:ι×ι→ℝ):0≤ bT A K:=
 (hA.inv.posSemidef.kronecker hA.inv.posSemidef).dotProduct_mulVec_nonneg K
lemma jC{ι:Type*}[aAs ι][aAk ι]{A B P:aB6 ι ι ℝ}(hA:A.PosDef)(hAB:A=Pᵀ*B*P):P*A⁻¹*Pᵀ=B⁻¹:=by
 have hP:aB4 P.det:=by
  apply isUnit_iff_ne_zero.mpr
  intro h
  have hdet:=aC0 Matrix.det hAB
  rw[aI4,aI4,h,mul_zero] at hdet
  exact hA.det_pos.ne' hdet
 have hPt:aB4 Pᵀ.det:=by simpa only[aI5] using hP
 rw[hAB,aIc,aIc,←aIb,←aIb,aId _ hP,aIj,aIb,aIg _ hPt,aIe]
lemma rY{ι:Type*}[aAs ι][aAk ι]{A B P:aB6 ι ι ℝ}(hA:A.PosDef)(hAB:A=Pᵀ*B*P)(K:ι×ι→ℝ):bT A ((Pᵀ ⊗ₖ Pᵀ).mulVec K)=bT B K:=by
 have h:=jC hA hAB
 unfold bT
 let Q:=P ⊗ₖ P
 have hQ:Qᵀ=Pᵀ ⊗ₖ Pᵀ:=rfl
 rw[←hQ,mulVec_mulVec,←Matrix.vecMul_transpose Qᵀ K,aIu]
 rw[dotProduct_mulVec,vecMul_vecMul,←dotProduct_mulVec,←aIb]
 rw[hQ]
 dsimp only[Q]
 rw[←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,h]
end HessianNorm
section HessianChart
open Matrix
open scoped Kronecker
def aX{n:ℕ}(f:aA n→ℝ)(z:aA n):aA n [⋀^Fin 1]→L[ℝ] ℝ:=
 ContinuousAlternatingMap.ofSubsingleton ℝ (aA n) ℝ 0
  ((aCp ℝ f z).comp (cB n))
lemma eF{n:ℕ}{f:aA n→ℝ}{z:aA n}(h:aAf ℝ ∞ f z):aAf ℝ ∞ (aX f) z:=by
 let L:=(ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=aA n) (F:=ℝ) (0:Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
 change aAf ℝ ∞ (λx=>L ((aCp ℝ f x).comp (cB n))) z
 exact L.contDiff.contDiffAt.comp z ((h.fderiv_right (by simp)).clm_comp aC2)
lemma kH{n:ℕ}{T:aA n→ aA n}{z:aA n}(hT:aAm ℂ T z)(u:aA n):aCp ℝ T z (mulI u)=mulI (aCp ℝ T z u):=by
 have he:=hT.fderiv_restrictScalars (𝕜:=ℝ)
 have hm (w:aA n):mulI w=aFh•w:=rfl
 rw[he]
 change aCp ℂ T z (mulI u)=mulI (aCp ℂ T z u)
 simp only[hm,map_smul]
universe u
lemma eG{E F:Type u}[aBb E][aBc ℂ E][aBb F][aBc ℂ F]{T:E→ F}{z:E}(h:aAf ℂ ∞ T z):aAf ℝ ∞ T z:=by
 have hk (k:ℕ) {G:Type u} [aBb G] [aBc ℂ G]
   {f:E→ G} {x:E} (hf:aAf ℂ k f x):aAf ℝ k f x:=by
  induction k generalizing G with
  | zero=>exact contDiffAt_zero.mpr (contDiffAt_zero.mp hf)
  | succ k ih =>
   simp only[Nat.cast_succ] at hf ⊢
   obtain ⟨f',⟨u,hu,hfu⟩,hf'⟩:=contDiffAt_succ_iff_hasFDerivAt.mp hf
   let R:=ContinuousLinearMap.restrictScalarsL ℂ E G ℝ ℝ
   exact contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨λx=>R (f' x),⟨u,hu,λx hx=>(hfu x hx).restrictScalars ℝ⟩,
     R.contDiff.contDiffAt.comp _ (ih hf')⟩
 exact contDiffAt_infty.mpr λk=>hk k (contDiffAt_infty.mp h k)
lemma gA{n:ℕ}{f F:aA n→ℝ}{T:aA n→ aA n}{z:aA n}(hT:aAf ℂ ∞ T z)(hF:aAf ℝ ∞ F (T z))(hcomp:f =ᶠ[nhds z] F∘ T)(u v:aA n):aCo (aX f) z ![mulI u,v]=aCo (aX F) (T z) ![mulI (aCp ℝ T z u),aCp ℝ T z v]:=by
 have hcoe:aX f =ᶠ[nhds z]
   (λx=>(aX F (T x)).compContinuousLinearMap (aCp ℝ T x)):=by
  have hT₁:aAf ℂ 1 T z:=hT.of_le (by simp)
  have hF₁:aAf ℝ 1 F (T z):=hF.of_le (by simp)
  filter_upwards[hT₁.eventually (by simp),
   hT.continuousAt.preimage_mem_nhds (hF₁.eventually (by simp)),hcomp.eventuallyEq_nhds]
   with x hxT hxF hxcomp
  have hxT':aAm ℂ T x:=hxT.differentiableAt (by simp)
  change aAf ℝ 1 F (T x) at hxF
  have hxF':aAm ℝ F (T x):=hxF.differentiableAt_one
  have hd:aCp ℝ f x=(aCp ℝ F (T x)).comp (aCp ℝ T x):=by rw[hxcomp.fderiv_eq,aCq _ hxF' (hxT'.restrictScalars ℝ)]
  ext w
  simp only[aX,aFo,ContinuousAlternatingMap.ofSubsingleton_apply_apply,aFv,fN,hd,kH hxT',aHa]
 rw[hcoe.extDeriv_eq,extDeriv_pullback ((eF hF).differentiableAt (by simp))
  (eG hT) (by
   rw[aE1]
   exact WithTop.coe_le_coe.mpr aDx)]
 simp only[aFo]
 congr 1
 funext i
 fin_cases i<;>simp[kH (hT.differentiableAt (by simp))]
def aY{n:ℕ}(f:aA n→ℝ)(z:aA n)(ij:(Fin n×Fin 2)×(Fin n×Fin 2)):ℝ:=
 aCo (aX f) z
  ![mulI (aD n ij.2),aD n ij.1]
lemma eR{n:ℕ}{f:aA n→ℝ}{z:aA n}(h:aAf ℝ ∞ f z):aAi (aY f) z:=by
 apply continuousAt_pi.mpr
 intro ij
 have hExt:aAi (aCo (aX f)) z:=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (aA n) ℝ).continuous.continuousAt.comp
   ((eF h).fderiv_right (m:=0) (by simp)).continuousAt
 exact (continuous_eval_const _).continuousAt.comp hExt
end HessianChart
section Gradient
variable {n:ℕ}{M:Type*}[aBi M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M]
lemma gP(g:Ku n M){v:M→ℝ}
  (hv:fU (n:=n) v) (c x:M) (hx:x∈(aBy (aA n) c).source) :
  let e:=aBy (aA n) c
  let d:=aCp ℝ (λz=>v (e.symm z)) (e x)
  bF g v x=d (fG (g.metric c (e x)) d):=by
 let e:=aBy (aA n) c
 let e':=aBy (aA n) x
 have hx':x∈e'.source:=aE0 (H:=aA n) x
 have hz:e x∈e.target:=e.map_source hx
 have hz':e' x∈e'.target:=e'.map_source hx'
 let T:=e.symm.trans e'
 have hTx:e x∈T.source:=by
  refine ⟨hz,?_⟩
  change e.symm (e x)∈e'.source
  rwa[e.left_inv hx]
 have htrans:aAg ℂ ∞ T T.source:=by
  let I:=𝓘(ℂ,aA n)
  have h:=I.contDiffOn_extendCoordChange
   (aHg (I:=I) (n:=∞) c)
   (aHg (I:=I) (n:=∞) x)
  rw[I.extendCoordChange_source] at h
  have hsource:I '' T.source=T.source:=aK5 _
  rw[hsource] at h
  exact h
 let D:=aCp ℝ T (e x)
 let F:=λz=>v (e.symm z)
 let F':=λz=>v (e'.symm z)
 let d:=aCp ℝ F (e x)
 let d':=aCp ℝ F' (e' x)
 have hD:aAm ℝ T (e x):=
  ((htrans.differentiableOn (by simp) (e x) hTx).differentiableAt
   (T.open_source.mem_nhds hTx)).restrictScalars ℝ
 have hTval:T (e x)=e' x:=by
  change e' (e.symm (e x))=e' x
  rw[e.left_inv hx]
 have hF':aAm ℝ F' (e' x):=
  ((hv.1 x).differentiableOn_one (e' x) hz').differentiableAt (e'.open_target.mem_nhds hz')
 have hcomp:F =ᶠ[nhds (e x)] F'∘ T:=by
  filter_upwards[T.open_source.mem_nhds hTx] with z hz
  change v (e.symm z)=v (e'.symm (e' (e.symm z)))
  have hz':e.symm z∈e'.source:=hz.2
  exact aC0 v (e'.left_inv hz').symm
 have hderiv:d=d'.comp D:=by
  change aCp ℝ F (e x)=_
  rw[hcomp.fderiv_eq,aCq _ (hTval ▸ hF') hD,hTval]
 let G:=g.metric c (e x)
 let G':=g.metric x (e' x)
 have hcompat (u w:aA n):G u w=G' (D u) (D w):=
  g.compatible c x x hx hx' u w
 have hinj:aH8 D:=by
  intro u w huw
  by_contra hne
  have h:=g.positive c (e x) hz (u-w) (sub_ne_zero.mpr hne)
  change 0< G (u-w) (u-w) at h
  rw[hcompat,map_sub,huw,aF3,map_zero] at h
  exact (lt_irrefl 0) h
 have hsurj:aH9 D:=
  LinearMap.injective_iff_surjective.mp (show aH8 D.toLinearMap from hinj)
 have hw:fG G' d'=D (fG G d):=by
  apply oC (g.positive x (e' x) hz')
  intro u
  obtain ⟨w,rfl⟩:=hsurj u
  rw[kA (g.symmetric x (e' x) hz') (g.positive x (e' x) hz'),←hcompat,kA (g.symmetric c (e x) hz) (g.positive c (e x) hz)]
  exact (aC1 (aC0 DFunLike.coe hderiv) w).symm
 change _=d (fG G d)
 have h₀:bF g v x=d' (fG G' d'):=
  (fV G' d' d').symm
 rw[h₀,hw]
 exact (aC1 (aC0 DFunLike.coe hderiv) _).symm
lemma dD{n:ℕ}:aAh (aE (n:=n)):=by
 apply aCd
 intro i j
 exact (aFs ℝ ℝ (aD n j)).continuous.comp
  (aFs ℝ _ (aD n i)).continuous
lemma jH(g:Ku n M){v:M→ℝ}(hv:fU (n:=n) v):aAh (bF g v):=by
 rw[aCc]
 intro c
 let e:=aBy (aA n) c
 have hc:c∈e.source:=aE0 (H:=aA n) c
 let A (z:aA n):=aE (g.metric c z)
 let d (z:aA n):=aCp ℝ (λz=>v (e.symm z)) z
 let b:=aD n
 let D (z:aA n) (i:Fin n×Fin 2):=d z (b i)
 let F (z:aA n):=D z ⬝ᵥ (A z)⁻¹.mulVec (D z)
 have hA:aAj A e.target:=
  dD.comp_continuousOn (g.smooth c).continuousOn
 have hD:aAj D e.target:=by
  apply continuousOn_pi.mpr
  intro i
  exact (aFs ℝ ℝ (b i)).continuous.comp_continuousOn
   ((hv.1 c).continuousOn_fderiv_of_isOpen e.open_target aDw)
 have hInv:aAj (λz=>(A z)⁻¹) e.target:=by
  intro z hz
  have hdet:(A z).det≠0:=
   (aN (g.symmetric c z hz) (g.positive c z hz)).det_pos.ne'
  have hI:aAi aJw (A z).det:=by
   rw[show (aJw:ℝ→ℝ)=Inv.inv from funext aJx]
   exact continuousAt_inv₀ hdet
  exact (aC7 (A z) hI).comp_continuousWithinAt (hA z hz)
 have hF:aAj F e.target:=by
  have H:aAh (λp:aB6 (Fin n×Fin 2) (Fin n×Fin 2) ℝ ×
    (Fin n×Fin 2→ℝ)=>p.2 ⬝ᵥ p.1.mulVec p.2):=
   continuous_snd.dotProduct (continuous_fst.matrix_mulVec aCe)
  exact H.comp_continuousOn (hInv.prodMk hD)
 apply ((hF.continuousAt (e.open_target.mem_nhds (e.map_source hc))).comp (e.continuousAt hc)).congr_of_eventuallyEq
 filter_upwards[e.open_source.mem_nhds hc] with x hx
 exact (gP g hv c x hx).trans (fV _ _ _)
end Gradient
section HessianGlobal
open Matrix
open scoped Kronecker
variable {n:ℕ}{M:Type*}[aBi M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M]
def bY(v:M→ℝ):Prop:=
 fU (n:=n) v∧∀ c:M,let e:=aBy (aA n) c
  aAg ℝ ∞ (λz=>v (e.symm z)) e.target
def cU{n:ℕ}(f:aA n→ℝ)(z:aA n):aHk ℝ (aA n):=by
 let form:=(aCo (aX f) z).toContinuousMultilinearMap.toMultilinearMap
 have h₀ (u v:aA n) :
   form.toLinearMap ![0,v] 0 u=form ![u,v]:=by
  rw[aJd]
  congr 1
  funext i
  fin_cases i<;>simp
 have h₁ (u v:aA n) :
   form.toLinearMap ![mulI u,0] 1 v=form ![mulI u,v]:=by
  rw[aJd]
  congr 1
  funext i
  fin_cases i<;>simp
 refine aHt ℝ (λu v=>form ![mulI u,v]) ?_ ?_ ?_ ?_
 ·intro u u' v
  simp only[←h₀,←fN,map_add]
 ·intro r u v
  simp only[←h₀,←fN,map_smul]
 ·intro u v v'
  simp only[←h₁,map_add]
 ·intro r u v
  simp only[←h₁,map_smul]
def aH{n:ℕ}(f:aA n→ℝ)(z:aA n):aB6 (Fin n×Fin 2) (Fin n×Fin 2) ℝ:=
 (cU f z).toMatrix (aD n)
lemma cJ{n:ℕ}(f:aA n→ℝ)(z:aA n):(aH f z).vec=aY f z:=by
 funext ij
 rw[aH,Matrix.vec,aHl]
 rfl
def cO{n:ℕ}(G:aZ n):aHk ℝ (aA n):=
 (ContinuousLinearMap.coeLM ℝ).comp G.toLinearMap
def aO(g:Ku n M)(v:M→ℝ)(x:M):ℝ:=
 let e:=aBy (aA n) x
 bT (aE (g.metric x (e x))) (aY (λz=>v (e.symm z)) (e x))
lemma cP(g:Ku n M)(v:M→ℝ)(x:M):0≤ aO g v x:=by
 let e:=aBy (aA n) x
 have hx:e x∈e.target:=e.map_source (aE0 (H:=aA n) x)
 apply rC
 exact aN (g.symmetric x (e x) hx) (g.positive x (e x) hx)
lemma lV(g:Ku n M){v:M→ℝ}
  (hv:bY (n:=n) v) (c x:M) (hx:x∈(aBy (aA n) c).source) :
  let e:=aBy (aA n) c
  let e':=aBy (aA n) x
  let A:=aE (g.metric c (e x))
  let B:=aE (g.metric x (e' x))
  let K:=aH (λz=>v (e.symm z)) (e x)
  let K':=aH (λz=>v (e'.symm z)) (e' x)
  ∃ P,A=Pᵀ*B*P∧K=Pᵀ*K'*P:=by
 let e:=aBy (aA n) c
 let e':=aBy (aA n) x
 have hx':x∈e'.source:=aE0 (H:=aA n) x
 have hz:e x∈e.target:=e.map_source hx
 have hz':e' x∈e'.target:=e'.map_source hx'
 let T:=e.symm.trans e'
 have hTx:e x∈T.source:=by
  refine ⟨hz,?_⟩
  change e.symm (e x)∈e'.source
  rwa[e.left_inv hx]
 have htrans:aAg ℂ ∞ T T.source:=by
  let I:=𝓘(ℂ,aA n)
  have h:=I.contDiffOn_extendCoordChange
   (aHg (I:=I) (n:=∞) c)
   (aHg (I:=I) (n:=∞) x)
  rw[I.extendCoordChange_source] at h
  have hsource:I '' T.source=T.source:=aK5 _
  rw[hsource] at h
  exact h
 have hTval:T (e x)=e' x:=by
  change e' (e.symm (e x))=e' x
  rw[e.left_inv hx]
 let F:=λz=>v (e.symm z)
 let F':=λz=>v (e'.symm z)
 have hcomp:F =ᶠ[nhds (e x)] F'∘ T:=by
  filter_upwards[T.open_source.mem_nhds hTx] with z hz
  change v (e.symm z)=v (e'.symm (e' (e.symm z)))
  have hz':e.symm z∈e'.source:=hz.2
  exact aC0 v (e'.left_inv hz').symm
 let D:=(aCp ℝ T (e x)).toLinearMap
 let b:=aD n
 let P:=aHy b b D
 let A:=aE (g.metric c (e x))
 let B:=aE (g.metric x (e' x))
 let H:=cU F (e x)
 let H':=cU F' (e' x)
 have hG:cO (g.metric c (e x))=(cO (g.metric x (e' x))).comp D D:=by
  apply aHo
  intro u
  apply aHo
  intro w
  exact g.compatible c x x hx hx' u w
 have hmat (G:aZ n):(cO G).toMatrix b=aE G:=by
  apply Matrix.ext
  intro i j
  rw[aHl]
  rfl
 have hA:A=Pᵀ*B*P:=by
  dsimp only[A,B]
  rw[←hmat,←hmat,hG,aHm b b]
 have hH:H=H'.comp D D:=by
  apply aHo
  intro u
  apply aHo
  intro w
  have h:=gA (htrans.contDiffAt (T.open_source.mem_nhds hTx))
   (hTval ▸ (hv.2 x).contDiffAt (e'.open_target.mem_nhds hz')) hcomp u w
  rw[hTval] at h
  exact h
 refine ⟨P,hA,?_⟩
 change H.toMatrix b=Pᵀ*H'.toMatrix b*P
 rw[hH,aHm b b]
lemma gV(g:Ku n M){v:M→ℝ}
  (hv:bY (n:=n) v) (c x:M) (hx:x∈(aBy (aA n) c).source) :
  let e:=aBy (aA n) c
  aO g v x=bT (aE (g.metric c (e x)))
   (aY (λz=>v (e.symm z)) (e x)):=by
 let e:=aBy (aA n) c
 let e':=aBy (aA n) x
 obtain ⟨P,hA,hK⟩:=lV g hv c x hx
 have hz:e x∈e.target:=e.map_source hx
 have hpd:=aN (g.symmetric c (e x) hz) (g.positive c (e x) hz)
 change bT (aE (g.metric x (e' x))) (aY _ _) =
  bT (aE (g.metric c (e x))) (aY _ _)
 rw[←cJ,←cJ,hK]
 let K':=aH (λz=>v (e'.symm z)) (e' x)
 change bT _ K'.vec=bT _ (Pᵀ*K'*P).vec
 have hvec:=aI7 (A:=Pᵀ) (X:=K') (B:=Pᵀ)
 rw[aIu] at hvec
 rw[←hvec,rY hpd hA]
lemma jS(g:Ku n M){v:M→ℝ}(hv:bY (n:=n) v):aAh (aO g v):=by
 rw[aCc]
 intro c
 let e:=aBy (aA n) c
 have hc:c∈e.source:=aE0 (H:=aA n) c
 let A (z:aA n):=aE (g.metric c z)
 let K:=aY (λz=>v (e.symm z))
 let F (z:aA n):=bT (A z) (K z)
 have hA:aAj A e.target:=
  dD.comp_continuousOn (g.smooth c).continuousOn
 have hK:aAj K e.target:=by
  intro z hz
  exact (eR ((hv.2 c).contDiffAt (e.open_target.mem_nhds hz))).continuousWithinAt
 have hInv:aAj (λz=>(A z)⁻¹) e.target:=by
  intro z hz
  have hdet:(A z).det≠0:=
   (aN (g.symmetric c z hz) (g.positive c z hz)).det_pos.ne'
  have hI:aAi aJw (A z).det:=by
   rw[show (aJw:ℝ→ℝ)=Inv.inv from funext aJx]
   exact continuousAt_inv₀ hdet
  exact (aC7 (A z) hI).comp_continuousWithinAt (hA z hz)
 have hF:aAj F e.target:=by
  let I:=Fin n×Fin 2
  have hQ:aAh (λB:aB6 I I ℝ=>B ⊗ₖ B):=by
   apply aCd
   rintro ⟨i,j⟩ ⟨k,l⟩
   exact (continuous_id.matrix_elem i k).mul (continuous_id.matrix_elem j l)
  have H:aAh (λp:aB6 I I ℝ×(I×I→ℝ) =>
    p.2 ⬝ᵥ (p.1 ⊗ₖ p.1).mulVec p.2):=
   continuous_snd.dotProduct ((hQ.comp aCb).matrix_mulVec aCe)
  exact H.comp_continuousOn (hInv.prodMk hK)
 apply ((hF.continuousAt (e.open_target.mem_nhds (e.map_source hc))).comp (e.continuousAt hc)).congr_of_eventuallyEq
 filter_upwards[e.open_source.mem_nhds hc] with x hx
 exact gV g hv c x hx
def bD(g:Ku n M)(v:M→ℝ)(x:M):ℝ:=
 let e:=aBy (aA n) x
 let A:=aE (g.metric x (e x))
 let K:=aH (λz=>v (e.symm z)) (e x)
 (-(A⁻¹*K).trace)/2
lemma dG(g:Ku n M){v:M→ℝ}
  (hv:bY (n:=n) v) (c x:M) (hx:x∈(aBy (aA n) c).source) :
  let e:=aBy (aA n) c
  let A:=aE (g.metric c (e x))
  let K:=aH (λz=>v (e.symm z)) (e x)
  bD g v x=-(A⁻¹*K).trace/2:=by
 let e:=aBy (aA n) c
 let e':=aBy (aA n) x
 let A:=aE (g.metric c (e x))
 let B:=aE (g.metric x (e' x))
 let K:=aH (λz=>v (e.symm z)) (e x)
 let K':=aH (λz=>v (e'.symm z)) (e' x)
 obtain ⟨P,hA,hK⟩:=lV g hv c x hx
 have hz:e x∈e.target:=e.map_source hx
 have hp:=jC
  (aN (g.symmetric c (e x) hz) (g.positive c (e x) hz)) hA
 change -(B⁻¹*K').trace/2=-(A⁻¹*K).trace/2
 change K=Pᵀ*K'*P at hK
 change P*A⁻¹*Pᵀ=B⁻¹ at hp
 rw[hK,←hp]
 have htrace:((P*A⁻¹*Pᵀ)*K').trace=(A⁻¹*(Pᵀ*K'*P)).trace:=by
  calc
   _=(P*((A⁻¹*Pᵀ)*K')).trace:=by simp only[aIb]
   _=(((A⁻¹*Pᵀ)*K')*P).trace:=aIp _ _
   _=_:=by simp only[aIb]
 rw[htrace]
lemma cG(g:Ku n M){v:M→ℝ}(hv:bY (n:=n) v):aAh (bD g v):=by
 rw[aCc]
 intro c
 let e:=aBy (aA n) c
 have hc:c∈e.source:=aE0 (H:=aA n) c
 let A (z:aA n):=aE (g.metric c z)
 let f:=λz=>v (e.symm z)
 let K:=aH f
 let F (z:aA n):=-((A z)⁻¹*K z).trace/2
 have hA:aAj A e.target:=
  dD.comp_continuousOn (g.smooth c).continuousOn
 have hK:aAj K e.target:=by
  change aAj (λz=>(K z:(Fin n×Fin 2)→(Fin n×Fin 2)→ℝ)) e.target
  refine continuousOn_pi.2 λi=>continuousOn_pi.2 λj z hz=>?_
  have h:=eR ((hv.2 c).contDiffAt (e.open_target.mem_nhds hz))
  have h':=(aC9 (j,i)).continuousAt.comp h
  change ContinuousWithinAt (λz=>K z i j) e.target z
  simpa only[aHb,←cJ,Matrix.vec] using h'.continuousWithinAt
 have hInv:aAj (λz=>(A z)⁻¹) e.target:=by
  intro z hz
  have hdet:(A z).det≠0:=
   (aN (g.symmetric c z hz) (g.positive c z hz)).det_pos.ne'
  have hI:aAi aJw (A z).det:=by
   rw[show (aJw:ℝ→ℝ)=Inv.inv from funext aJx]
   exact continuousAt_inv₀ hdet
  exact (aC7 (A z) hI).comp_continuousWithinAt (hA z hz)
 have htr:aAj (λz=>((A z)⁻¹*K z).trace) e.target:=by
  change aAj (λz=>∑ i,∑ j,((A z)⁻¹) i j*K z j i) e.target
  refine continuousOn_finset_sum _ λi _=>continuousOn_finset_sum _ λj _=>?_
  exact ((continuous_id.matrix_elem i j).comp_continuousOn hInv).mul
   ((continuous_id.matrix_elem j i).comp_continuousOn hK)
 have hF:aAj F e.target:=htr.neg.div_const 2
 apply ((hF.continuousAt (e.open_target.mem_nhds (e.map_source hc))).comp (e.continuousAt hc)).congr_of_eventuallyEq
 filter_upwards[e.open_source.mem_nhds hc] with x hx
 exact dG g hv c x hx
end HessianGlobal
section Charts
variable {n:ℕ}{M:Type*}[aBi M][aA9 (aA n) M][aB8 M][aA8 M]
def cL(g:Ku n M)(c:M)(z:aA n):aAn:=
 aGe ((n.factorial:ℝ)*aJu (aE (g.metric c z)).det)
lemma tQ(g:Ku n M){c:M}{z:aA n}(hz:z∈(aBy (aA n) c).target):0< cL g c z:=by
 exact ENNReal.ofReal_pos.mpr (mul_pos (by exact_mod_cast Nat.factorial_pos n)
  (Real.sqrt_pos_of_pos (aN (g.symmetric c z hz) (g.positive c z hz)).det_pos))
lemma jI(g:Ku n M)(c:M):aAj (cL g c) (aBy (aA n) c).target:=by
 unfold cL
 exact ENNReal.continuous_ofReal.comp_continuousOn
  (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn ((by fun_prop:aAh λA:aB6 (Fin n×Fin 2) (Fin n×Fin 2) ℝ=>A.det).comp_continuousOn (dD.comp_continuousOn (g.smooth c).continuousOn))))
lemma iO{X Y:Type*}[aBi X][aBi Y](e:aBd X Y){s:Set X}(hs:s⊆e.source):(e ⁻¹' (e '' s))∩e.source=s:=by
 ext x
 constructor
 ·rintro ⟨⟨y,hy,hxy⟩,hx⟩
  exact e.injOn (hs hy) hx hxy ▸ hy
 ·intro hx
  exact ⟨mem_image_of_mem e hx,hs hx⟩
lemma oQ(g:Ku n M):Measure.IsOpenPosMeasure g.aB:=by
 refine ⟨?_⟩
 intro U hU hne hzero
 obtain ⟨x,hx⟩:=hne
 let e:=aBy (aA n) x
 have hxs:x∈e.source:=aE0 (H:=aA n) x
 let S:=e '' (U∩e.source)
 have hS:aB3 S:=e.isOpen_image_of_subset_source (hU.inter e.open_source) inter_subset_right
 have hSt:S⊆e.target:=by
  rintro z ⟨y,hy,rfl⟩
  exact e.map_source hy.2
 let ρ:aB9 (aA n):=volume.restrict e.target
 have hden:(ρ.withDensity (cL g x)) S=0:=by
  have hchart:aIw e (g.aB.restrict e.source) =
    ρ.withDensity (cL g x):=g.topWedge_in_chart x
  rw[←hchart]
  rw[aIx (e.continuousOn.aemeasurable e.open_source.measurableSet) hS.measurableSet]
  rw[Measure.restrict_apply' e.open_source.measurableSet,iO e inter_subset_right]
  exact measure_mono_null inter_subset_left hzero
 have hρ:ρ ({z | cL g x z≠0}∩S)=0:=
  (withDensity_apply_eq_zero' ((jI g x).aemeasurable e.open_target.measurableSet)).mp hden
 have hsub:S⊆{z | cL g x z≠0}∩S:=
  λz hz=>⟨(tQ g (hSt hz)).ne',hz⟩
 have hvol:volume S=0:=by
  have hs0:=measure_mono_null hsub hρ
  simpa[ρ,aIy hS.measurableSet,inter_eq_left.mpr hSt] using hs0
 exact (hS.measure_ne_zero volume ⟨e x,mem_image_of_mem e ⟨hx,hxs⟩⟩) hvol
lemma iH(c:M){s:Set M}(hs:aB7 s)(hsub:s⊆(aBy (aA n) c).source):aB7 (aBy (aA n) c '' s):=by
 classical
 let e:=aBy (aA n) c
 let f:=e.target.piecewise e.symm (λ_=>c)
 have hf:Measurable f:=
  e.symm.continuousOn.measurable_piecewise aC8 e.open_target.measurableSet
 have h:e.target∩(e.symm ⁻¹' s)=e.target∩(f ⁻¹' s):=by
  ext z
  by_cases hz:z∈e.target<;>simp[f,hz]
 rw[e.image_eq_target_inter_inv_preimage hsub,h]
 exact e.open_target.measurableSet.inter (hf hs)
end Charts
section EnergyComparison
variable {n:ℕ}{M:Type*}[aBi M][aAa M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
end EnergyComparison
section HessianComparison
variable {n:ℕ}{M:Type*}[aBi M][aAa M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
open Matrix
open scoped Kronecker
end HessianComparison
section Variational
variable {n:ℕ}{M:Type*}[aBi M][aAa M][aA9 (aA n) M][aB8 M][aA8 M]
end Variational
section ChartIntegration
open Matrix
open scoped Matrix.Norms.Elementwise
section RealPartition
variable {n:ℕ}{M:Type*}[aBi M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M]
lemma gB:aB2 (𝓘(ℝ,aA n)) ∞ M:=by
 apply isManifold_of_contDiffOn
 intro e e' he he'
 let I:=𝓘(ℂ,aA n)
 let T:=e.symm.trans e'
 have ht:aAg ℂ ∞ T T.source:=by
  have h:=I.contDiffOn_extendCoordChange
   (aHh (I:=I) (n:=∞) he)
   (aHh (I:=I) (n:=∞) he')
  rw[I.extendCoordChange_source] at h
  have hs:I '' T.source=T.source:=aK5 _
  rw[hs] at h
  exact h
 change aAg ℝ ∞ (id∘ T∘ id) (id ⁻¹' T.source∩range id)
 simp only[aHd,aHc,Set.preimage_id_eq,Set.range_id,Set.inter_univ]
 intro z hz
 exact (eG (ht.contDiffAt (T.open_source.mem_nhds hz))).contDiffWithinAt
lemma lW[aBg M][aAa M]:∃ (S:aAr M) (ρ:M→ M→ℝ),(∀ i,aF9 (ρ i)⊆(aBy (aA n) i).source)∧(∀ i c:M,aAg ℝ ∞ (λz=>ρ i ((aBy (aA n) c).symm z)) (aBy (aA n) c).target)∧(∀ x,∑ i∈S,ρ i x=1):=by
 classical
 let I:=𝓘(ℝ,aA n)
 letI:aB2 I ∞ M:=gB
 obtain ⟨ρ,hρ⟩:=SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M
 let active:={i:M | (aHe (ρ i)).Nonempty}
 have hfin:active.Finite:=ρ.locallyFinite'.finite_nonempty_of_compact
 refine ⟨hfin.toFinset,λi x=>ρ i x,hρ,?_,?_⟩
 ·intro i c
  exact (((ρ i).contMDiff).comp_contMDiffOn (aC5 (I:=I) (x:=c))).contDiffOn
 ·intro x
  rw[←aCw]
  ·exact ρ.sum_eq_one (mem_univ x)
  ·intro i hi
   exact hfin.mem_toFinset.mpr ⟨x,hi⟩
end RealPartition
lemma iP{E:Type*}[aBb E][aBc ℝ E][aAq ℝ E][aB8 E][aA8 E]{μ:aB9 E}[Measure.IsAddHaarMeasure μ]{f:E→ℝ}(hd:aAe ℝ 1 f)(hc:aAt f)(v:E):∫ x,aCp ℝ f x v ∂μ=0:=by
 have hi:aAx f μ:=hd.continuous.integrable_of_hasCompactSupport hc
 have hi':aAx (λx=>aCp ℝ f x v) μ:=
  ((aFs ℝ ℝ v).continuous.comp (hd.continuous_fderiv aEk)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
 simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  (μ:=μ) (f:=λ_=>(1:ℝ)) (g:=f) (v:=v)
  (by simpa using (integrable_zero E ℝ μ)) (by simpa using hi') (by simpa using hi)
  (λ_ _=>aCg _) (λx _=>hd.differentiable_one x)
lemma rD{ι:Type*}[aAs ι][aAk ι]{A P:aB6 ι ι ℝ}(hA:A.PosDef)(hP:Pᵀ*A*P=A)(B:aB6 ι ι ℝ):(A⁻¹*(Pᵀ*B*P)).trace=(A⁻¹*B).trace:=by
 have hinv:=jC hA hP.symm
 calc
  _=((A⁻¹*Pᵀ*B)*P).trace:=by simp only[aIb]
  _=(P*(A⁻¹*Pᵀ*B)).trace:=aIp _ _
  _=(A⁻¹*B).trace:=by rw[←aIb P,←aIb P,hinv]
section HessianIdentities
lemma cV{n:ℕ}{f:aA n→ℝ}{z:aA n}(hf:aAf ℝ ∞ f z)(u v:aA n):aCo (aX f) z ![mulI u,v]=aCp ℝ (aCp ℝ f) z (mulI u) (mulI v)+aCp ℝ (aCp ℝ f) z u v:=by
 let J:=cB n
 let D:=aCp ℝ (aCp ℝ f) z
 change aCo (aX f) z ![J u,v]=D (J u) (J v)+D u v
 have hcf:aAf ℝ ∞ (aCp ℝ f) z:=hf.fderiv_right (by simp)
 have hdf:=hcf.differentiableAt (by simp)
 have ha (w:Fin 1→ aA n) (p:aA n) :
   aCp ℝ (λx=>aX f x w) z p=D p (J (w 0)):=by
  have he:(λx=>aX f x w) =
    (aFs ℝ ℝ (J (w 0)))∘ (aCp ℝ f):=rfl
  rw[he,aCq _ ((aFs ℝ ℝ (J (w 0))).differentiableAt) hdf,aFx]
  rfl
 have h0:(0:Fin 2).removeNth ![J u,v]=![v]:=by
  funext i
  fin_cases i
  rfl
 have h1:(1:Fin 2).removeNth ![J u,v]=![J u]:=by
  funext i
  fin_cases i
  rfl
 have hJ:J (J u)=-u:=dM u
 rw[extDeriv_apply ((eF hf).differentiableAt (by simp))]
 rw[Fin.sum_univ_two]
 simp only[h0,h1,ha,Fin.val_zero,Fin.val_one,pow_zero,pow_one,aEm,Matrix.cons_val_zero,Matrix.cons_val_one]
 have hs:D v u=D u v:=hf.isSymmSndFDerivAt (by
  rw[aE1]
  exact WithTop.coe_le_coe.mpr aDx) v u
 rw[hJ,map_neg,hs]
 ring
lemma kP{n:ℕ}{f:aA n→ℝ}{z:aA n}(hf:aAf ℝ ∞ f z)(u v:aA n):cU f z u v=cU f z v u:=by
 change aCo (aX f) z ![mulI u,v] =
  aCo (aX f) z ![mulI v,u]
 rw[cV hf,cV hf]
 have hs:=hf.isSymmSndFDerivAt (by
  rw[aE1]
  exact WithTop.coe_le_coe.mpr aDx)
 rw[hs (mulI u) (mulI v),hs u v]
lemma kQ{n:ℕ}{f:aA n→ℝ}{z:aA n}(hf:aAf ℝ ∞ f z)(u v:aA n):cU f z (mulI u) (mulI v)=cU f z u v:=by
 change aCo (aX f) z ![mulI (mulI u),mulI v] =
  aCo (aX f) z ![mulI u,v]
 rw[cV hf,cV hf]
 have hJ (w:aA n):mulI (mulI w)=-w:=dM w
 rw[hJ,hJ]
 simp only[map_neg,LinearMap.neg_apply,aG1,neg_neg,aBq]
end HessianIdentities
section DetDerivative
open Polynomial
open scoped Matrix
lemma kR{ι:Type*}[aAs ι][aAk ι](B:aB6 ι ι ℝ):aAu (λt:ℝ=>(1+t•B).det) B.trace 0:=by
 let P:=(1+(X:ℝ[X])•B.map C).det
 have hp:=P.hasDerivAt 0
 rw[show P.derivative.eval 0=B.trace from Matrix.derivative_det_one_add_X_smul B] at hp
 have h (t:ℝ):P.eval t=(1+t•B).det:=by
  dsimp only[P]
  rw[eval_det,matPolyEquiv_eval_eq_map]
  congr 1
  ext i j
  by_cases hij:i=j
  ·subst j
   simp[Matrix.one_apply]<;>exact aE4 _ _
  ·simp[Matrix.one_apply,hij]<;>exact aE4 _ _
 simpa only[h] using hp
lemma fH{ι:Type*}[aAs ι][aAk ι](A H:aB6 ι ι ℝ)(hA:aB4 A.det):aAu (λt:ℝ=>(A+t•H).det) (A.det*(A⁻¹*H).trace) 0:=by
 have h (t:ℝ):A+t•H=A*(1+t•(A⁻¹*H)):=by rw[aI9,aIe,aIf,←aIb,aId _ hA,aIj]
 simp_rw[h,aI4]
 exact (kR (A⁻¹*H)).const_mul A.det
end DetDerivative
section MatrixDifferential
variable {ι E:Type*}[aAs ι][aAk ι][aBb E][aBc ℝ E]{r:aBj ℕ∞}{F:E→ aB6 ι ι ℝ}{z:E}
lemma bJ(hF:aAf ℝ r F z)(i j:ι):aAf ℝ r (λx=>F x i j) z:=
 contDiffAt_pi.mp (contDiffAt_pi.mp hF i) j
lemma aW(hF:aAf ℝ r F z):aAf ℝ r (λx=>(F x).det) z:=by
 simp only[Matrix.det_apply']
 apply aFm
 intro σ _
 exact contDiffAt_const.mul
  (contDiffAt_prod (t:=aH4) λi _=>bJ hF (σ i) i)
lemma bK(hF:aAf ℝ r F z)(hz:(F z).det≠0):aAf ℝ r (λx=>(F x)⁻¹) z:=by
 apply contDiffAt_pi.mpr
 intro i
 apply contDiffAt_pi.mpr
 intro j
 simp only[Matrix.inv_def,aJx,aIk,aEv,Matrix.adjugate_apply]
 apply ((aW hF).inv hz).mul
 apply aW
 apply contDiffAt_pi.mpr
 intro a
 apply contDiffAt_pi.mpr
 intro b
 by_cases hab:a=j
 ·simp[Matrix.updateRow_apply,hab]
  exact aC2
 ·simpa[Matrix.updateRow_apply,hab] using bJ hF a b
lemma oR(hF:aAf ℝ 1 F z)(hz:aB4 (F z).det)(v:E):aCp ℝ (λx=>(F x).det) z v=(F z).det*((F z)⁻¹*(aCp ℝ F z v)).trace:=by
 have hdet:aAm ℝ (λA:aB6 ι ι ℝ=>A.det) (F z):=
  (aW (F:=id) (r:=1) contDiffAt_id).differentiableAt aEk
 have hline:aAu (λt:ℝ=>F z+t•(aCp ℝ F z v))
   (aCp ℝ F z v) 0:=
  by
   have h:=((aD0 (𝕜:=ℝ) 0).smul_const (aCp ℝ F z v)).const_add (F z)
   rw[aEm] at h
   exact h
 have hl:=HasFDerivAt.comp_hasDerivAt_of_eq 0 hdet.hasFDerivAt hline
  (show F z=F z+(0:ℝ)•(aCp ℝ F z v) by simp)
 have hl':=fH (F z) (aCp ℝ F z v) hz
 rw[show (λx=>(F x).det)=(λA:aB6 ι ι ℝ=>A.det)∘ F by rfl,
  aCq z hdet (hF.differentiableAt aEk)]
 exact hl.unique hl'
lemma fL(hF:aAm ℝ F z)(v:E)(i j:ι):aCp ℝ (λx=>F x i j) z v=aCp ℝ F z v i j:=by
 let L:aB6 ι ι ℝ →L[ℝ] ℝ:=(ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:ι=>ℝ) j).comp
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=λ_:ι=>ι→ℝ) i)
 change aCp ℝ (L∘ F) z v=_
 exact aGc (L.hasFDerivAt.comp z hF.hasFDerivAt).fderiv v
lemma oS{G:E→ aB6 ι ι ℝ}(hF:aAm ℝ F z)(hG:aAm ℝ G z)(v:E):aCp ℝ (λx=>F x*G x) z v=aCp ℝ F z v*G z+F z*aCp ℝ G z v:=by
 have hentry {T:E→ aB6 ι ι ℝ} (hT:aAm ℝ T z) (i j:ι) :
   aAm ℝ (λx=>T x i j) z:=
  differentiableAt_pi.mp (differentiableAt_pi.mp hT i) j
 have hprod (i j k:ι):aAm ℝ (λx=>F x i k*G x k j) z:=
  (hentry hF i k).mul (hentry hG k j)
 have hmul:aAm ℝ (λx=>F x*G x) z:=by
  refine differentiableAt_pi.mpr λi=>differentiableAt_pi.mpr λj=>?_
  simp only[aIa]
  exact aGd (u:=aH4) (λk _=>hprod i j k)
 ext i j
 rw[←fL hmul,aI2]
 simp only[aIa]
 rw[aCv (λk _=>hprod i j k)]
 simp only[aG4,←aGt]
 apply aGw rfl
 intro k _
 rw[aCu (hentry hF i k) (hentry hG k j)]
 simp only[aFr,aG3,aEv,fL hF v i k,fL hG v k j]
 ring
lemma kI(hF:aAf ℝ 1 F z)(hz:aB4 (F z).det)(v:E):aCp ℝ (λx=>(F x)⁻¹) z v=-((F z)⁻¹*aCp ℝ F z v*(F z)⁻¹):=by
 let G:=λx=>(F x)⁻¹
 have hG:=(bK hF (isUnit_iff_ne_zero.mp hz)).differentiableAt aEk
 have hu:∀ᶠ x in nhds z,aB4 (F x).det:=by
  filter_upwards[(aW hF).continuousAt.eventually_ne (isUnit_iff_ne_zero.mp hz)]
   with x hx
  exact isUnit_iff_ne_zero.mpr hx
 have he:(λx=>F x*G x) =ᶠ[nhds z] (λ_=>(1:aB6 ι ι ℝ)):=by
  filter_upwards[hu] with x hx
  exact aId _ hx
 have hzero:=aGc (he.fderiv_eq (𝕜:=ℝ)) v
 simp only[aCr] at hzero
 rw[oS (hF.differentiableAt aEk) hG] at hzero
 change aCp ℝ G z v=_
 calc
  _=(F z)⁻¹*(F z*aCp ℝ G z v):=by
   change _=(F z)⁻¹*(F z*_)
   rw[←aIb,aIg _ hz,aIj]
  _=-((F z)⁻¹*aCp ℝ F z v*(F z)⁻¹):=by
   have h:=eq_neg_of_add_eq_zero_right hzero
   change F z*aCp ℝ G z v=-(aCp ℝ F z v*(F z)⁻¹) at h
   rw[h,Matrix.mul_neg,aIb]
end MatrixDifferential
lemma lG{ι:Type*}[aAs ι][aAk ι]{A B P:aB6 ι ι ℝ}(hA:A.det≠0)(hAB:A=Pᵀ*B*P):P*A⁻¹*Pᵀ=B⁻¹:=by
 have hP:aB4 P.det:=by
  apply isUnit_iff_ne_zero.mpr
  intro h
  have hdet:=aC0 Matrix.det hAB
  rw[aI4,aI4,h,mul_zero] at hdet
  exact hA hdet
 have hPt:aB4 Pᵀ.det:=by simpa only[aI5] using hP
 rw[hAB,aIc,aIc,←aIb,←aIb,aId _ hP,aIj,aIb,aIg _ hPt,aIe]
lemma fW{ι:Type*}[aAs ι][aAk ι]{A P:aB6 ι ι ℝ}(hA:A.det≠0)(hP:Pᵀ*A*P=A)(B:aB6 ι ι ℝ):(A⁻¹*(Pᵀ*B*P)).trace=(A⁻¹*B).trace:=by
 have hinv:=lG hA hP.symm
 calc
  _=((A⁻¹*Pᵀ*B)*P).trace:=by simp only[aIb]
  _=(P*(A⁻¹*Pᵀ*B)).trace:=aIp _ _
  _=(A⁻¹*B).trace:=by rw[←aIb P,←aIb P,hinv]
lemma jT{n:ℕ}
  {F:aA n→ aZ n} {z:aA n}
  (hF:aAf ℝ 1 F z)
  (hSymm:∀ᶠ x in nhds z,∀ u v,F x u v=F x v u)
  (hHerm:∀ᶠ x in nhds z,∀ u v,F x (mulI u) (mulI v)=F x u v)
  (hp:0< (aE (F z)).det)
  (hclosed:∀ u v w,let D:=aCp ℝ F z
   D u (mulI v) w+D v (mulI w) u+D w (mulI u) v=0)
  (w:aA n) :
  let D:=aCp ℝ (F) z
  let A:=aE (F z)
  let b:=aD n
  let B:=aIi λi j=>D (b i) (b j) w
  2*(A⁻¹*B).trace=(A⁻¹*aE (D w)).trace:=by
 let D:=aCp ℝ (F) z
 let G:=F z
 let A:=aE G
 let b:=aD n
 let J:=cB n
 let P:=aHy b b J.toLinearMap
 have hdiff:=hF.differentiableAt aEk
 have hev (u v:aA n) :
   aCp ℝ (λx=>F x u v) z =
    (((aFs ℝ ℝ v).comp (aFs ℝ _ u)).comp D):=by
  let L:=(aFs ℝ ℝ v).comp (aFs ℝ _ u)
  change aCp ℝ (L∘ F) z=L.comp D
  rw[aCq _ L.differentiableAt hdiff,L.fderiv]
 have hEq (u v u' v':aA n) (h:∀ᶠ x in nhds z,F x u v=F x u' v') (a:aA n) :
   D a u v=D a u' v':=by
  have hh:(λx=>F x u v) =ᶠ[nhds z] (λx=>F x u' v'):=by exact h
  have he:=hh.fderiv_eq (𝕜:=ℝ)
  rw[hev,hev] at he
  exact aGc he a
 have hSym (a u v:aA n):D a u v=D a v u:=
  hEq u v v u (hSymm.mono λ_ hx=>hx u v) a
 have hJ (a u v:aA n):D a (J u) (J v)=D a u v:=
  hEq _ _ _ _ (hHerm.mono λ_ hx=>hx u v) a
 have hmatrix (G₀:aZ n):(cO G₀).toMatrix b=aE G₀:=by
  ext i j
  rw[aHl]
  rfl
 have hP:Pᵀ*A*P=A:=by
  let FF:=cO G
  have hFF:FF.comp J.toLinearMap J.toLinearMap=FF:=by
   apply aHo
   intro u
   apply aHo
   intro v
   exact Filter.Eventually.self_of_nhds hHerm u v
  change Pᵀ*aE G*P=aE G
  rw[←hmatrix]
  rw[←aHm b b,hFF]
 let FF:aHk ℝ (aA n):=
  ((ContinuousLinearMap.coeLM ℝ).comp D.toLinearMap).compr₂
   (aFs ℝ ℝ w).toLinearMap
 let B:=FF.toMatrix b
 let C:=aE (D w)
 have hFapply (u v:aA n):FF u v=D u v w:=rfl
 have hmat:B+Pᵀ*Bᵀ*P=Pᵀ*C*P:=by
  let C':=cO (D w)
  have hbil:FF+FF.flip.comp J.toLinearMap J.toLinearMap =
    C'.comp J.toLinearMap J.toLinearMap:=by
   apply aHo
   intro u
   apply aHo
   intro v
   change D u v w+D (J v) (J u) w=D w (J u) (J v)
   have h:=hclosed u (J v) w
   change D u (J (J v)) w+D (J v) (J w) u+D w (J u) (J v)=0 at h
   have hskew:D (J v) (J w) u=-D (J v) (J u) w:=by
    have h':=hJ (J v) w (J u)
    change D (J v) (J w) (J (J u))=D (J v) w (J u) at h'
    rw[dM,map_neg,hSym (J v) w (J u)] at h'
    linarith
   rw[dM,map_neg,aG1,hskew] at h
   linarith
  have h:=aC0 (LinearMap.BilinForm.toMatrix b) hbil
  rw[map_add,aHm b b,aHm b b] at h
  have hflip:FF.flip.toMatrix b=Bᵀ:=by
   ext i j
   rfl
  rw[hflip,hmatrix] at h
  exact h
 have hTrace:=aC0 (λE:aB6 _ _ ℝ=>(A⁻¹*E).trace) hmat
 change (A⁻¹*(B+Pᵀ*Bᵀ*P)).trace=_ at hTrace
 rw[aI9,aIo,fW hp.ne' hP,fW hp.ne' hP] at hTrace
 have hAt:Aᵀ=A:=by
  ext i j
  exact hSymm.self_of_nhds (b j) (b i)
 have hs:(A⁻¹)ᵀ=A⁻¹:=by rw[aIt,hAt]
 have hb:(A⁻¹*Bᵀ).trace=(A⁻¹*B).trace:=by rw[←Matrix.trace_transpose (A⁻¹*Bᵀ),Matrix.transpose_mul,aIu,hs,aIp]
 rw[hb] at hTrace
 have hB:B=aIi (λi j=>D (b i) (b j) w):=by
  ext i j
  exact aHl b FF i j
 change 2*(A⁻¹*aIi (λi j=>D (b i) (b j) w)).trace=(A⁻¹*C).trace
 rw[←hB]
 linarith
def dK{ι:Type*}[aAs ι][aAk ι](A:aB6 ι ι ℝ):aB6 ι ι ℝ:=
 aJu A.det•A⁻¹
lemma iQ{ι E:Type*}[aAs ι][aAk ι][aBb E][aBc ℝ E]{r:aBj ℕ∞}{A:E→ aB6 ι ι ℝ}{z:E}(hA:aAf ℝ r A z)(hp:(A z).det≠0):aAf ℝ r (λx=>dK (A x)) z:=
 ((aW hA).sqrt hp).smul (bK hA hp)
lemma iA{ι E:Type*}[aAs ι][aAk ι][aBb E][aBc ℝ E]{A:E→ aB6 ι ι ℝ}{z:E}(hA:aAf ℝ 1 A z)(hp:0< (A z).det)(v:E)(i j:ι):aCp ℝ (λx=>dK (A x) i j) z v=aJu (A z).det*((((A z)⁻¹*aCp ℝ A z v).trace/2)*(A z)⁻¹ i j-((A z)⁻¹*aCp ℝ A z v*(A z)⁻¹) i j):=by
 let ρ:=λx=>aJu (A x).det
 let B:=λx=>(A x)⁻¹
 have hdet:=(aW hA).differentiableAt aEk
 have hρ:=hdet.sqrt hp.ne'
 have hB:=(bK hA hp.ne').differentiableAt aEk
 have hBij:=(bJ (bK hA hp.ne') i j).differentiableAt aEk
 have hu:aB4 (A z).det:=isUnit_iff_ne_zero.mpr hp.ne'
 change aCp ℝ (λx=>ρ x*B x i j) z v=_
 rw[aCu hρ hBij]
 simp only[aFr,aG3,aEv]
 change ρ z*aCp ℝ (λx=>B x i j) z v+B z i j*aCp ℝ ρ z v=_
 rw[fL (F:=B) hB,kI hA hu,Matrix.neg_apply]
 have hρv:aCp ℝ ρ z v =
   ρ z*(((A z)⁻¹*aCp ℝ A z v).trace/2):=by
  dsimp only[ρ]
  rw[fderiv_sqrt hdet hp.ne']
  simp only[aG3,aEv,oR hA hu]
  have hs:=aJt hp.le
  have hs':=Real.sqrt_pos.2 hp
  field_simp[hs'.ne']
  nth_rw 1 [←hs]
 rw[hρv]
 dsimp only[ρ,B]
 ring
lemma nW{n:ℕ}{F:aA n→ aZ n}{z:aA n}(hF:aAm ℝ F z)(u:aA n):aCp ℝ (λx=>aE (F x)) z u=aE (aCp ℝ F z u):=by
 let b:=aD n
 let L (i j:Fin n×Fin 2):=
  (aFs ℝ ℝ (b j)).comp (aFs ℝ _ (b i))
 have he (i j:Fin n×Fin 2) :
   aAm ℝ (λx=>aE (F x) i j) z:=by
  change aAm ℝ (L i j∘ F) z
  exact (L i j).differentiableAt.comp z hF
 have hm:aAm ℝ (λx=>aE (F x)) z:=
  differentiableAt_pi.mpr λi=>differentiableAt_pi.mpr λj=>he i j
 ext i j
 rw[←fL hm]
 change aCp ℝ (L i j∘ F) z u=_
 rw[aCq z (L i j).differentiableAt hF,aFx]
 rfl
lemma bQ{n:ℕ}{F:aA n→ aZ n}{z:aA n}{r:aBj ℕ∞}(hF:aAf ℝ r F z):aAf ℝ r (λx=>aE (F x)) z:=by
 let b:=aD n
 apply contDiffAt_pi.mpr
 intro i
 apply contDiffAt_pi.mpr
 intro j
 let L:=(aFs ℝ ℝ (b j)).comp (aFs ℝ _ (b i))
 exact L.contDiff.contDiffAt.comp z hF
lemma gN{n:ℕ}
  {F:aA n→ aZ n} {z:aA n}
  (hF:aAf ℝ 1 F z)
  (hSymm:∀ᶠ x in nhds z,∀ u v,F x u v=F x v u)
  (hHerm:∀ᶠ x in nhds z,∀ u v,F x (mulI u) (mulI v)=F x u v)
  (hp:0< (aE (F z)).det)
  (hclosed:∀ u v w,let D:=aCp ℝ F z
   D u (mulI v) w+D v (mulI w) u+D w (mulI u) v=0)
  (j:Fin n×Fin 2) :
  ∑ i,aCp ℝ (λx=>dK (aE (F x)) i j) z
   (aD n i)=0:=by
 classical
 let b:=aD n
 let A:=aE (F z)
 let B:=A⁻¹
 let D:=aCp ℝ F z
 let C (i:Fin n×Fin 2):=aE (D (b i))
 simp_rw[iA (bQ hF) hp,nW (hF.differentiableAt aEk)]
 change ∑ i,aJu A.det*(((B*C i).trace/2)*B i j-(B*C i*B) i j)=0
 rw[←aGr,aH3]
 have hctr (k:Fin n×Fin 2) :
   (B*C k).trace/2=(B*aIi (λi l=>D (b i) (b l) (b k))).trace:=by
  have hc:=jT hF hSymm hHerm hp hclosed (b k)
  change 2*_=(B*C k).trace at hc
  linarith
 have hprod :
   ∑ i,(B*C i*B) i j =
    ∑ k,(B*aIi (λi l=>D (b i) (b l) (b k))).trace*B k j:=by
  simp only[aIa,aIn,aI6,aH1]
  rw[aGv]
  apply aGw rfl
  intro k _
  rw[aGv]
  apply aGw rfl
  intro i _
  apply aGw rfl
  intro l _
  change B l i*D (b l) (b i) (b k)*B k j =
   B i l*D (b l) (b i) (b k)*B k j
  have hAt:Aᵀ=A:=by
   ext i l
   exact hSymm.self_of_nhds (b l) (b i)
  have ht:Bᵀ=B:=by change (A⁻¹)ᵀ=A⁻¹;rw[aIt,hAt]
  have hs:B i l=B l i:=(aC1 (congrFun ht i) l).symm
  rw[hs]
 simp_rw[hctr]
 rw[hprod,aF3,mul_zero]
section ChartDivergence
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aA9 (aA n) M][aB8 M][aA8 M]
lemma jU{r:aBj ℕ∞}(c:M)
  {ρ:M→ℝ} (hρ:aF9 ρ⊆(aBy (aA n) c).source)
  {F:aA n→ℝ} (hF:aAg ℝ r F (aBy (aA n) c).target)
  (hzero:∀ z∈(aBy (aA n) c).target,ρ ((aBy (aA n) c).symm z)=0→ F z=0) :
  let e:=aBy (aA n) c
  aAe ℝ r (e.target.indicator F)∧aAt (e.target.indicator F) ∧
   aF9 (e.target.indicator F)⊆e.target:=by
 let e:=aBy (aA n) c
 let K:=e '' aF9 ρ
 have hK:aAz K:=(aDl ρ).isCompact.image_of_continuousOn
  (e.continuousOn.mono hρ)
 have hKt:K⊆e.target:=by
  rintro _ ⟨x,hx,rfl⟩
  exact e.map_source (hρ hx)
 have hsupport:aHe (e.target.indicator F)⊆K:=by
  intro z hz
  have hz':z∈e.target:=by
   by_contra hz'
   exact hz (indicator_of_notMem hz' _)
  have hρ':ρ (e.symm z)≠0:=λh=>hz ((indicator_of_mem hz' _).trans (hzero z hz' h))
  exact ⟨e.symm z,aF6 _ hρ',e.right_inv hz'⟩
 have hts:aF9 (e.target.indicator F)⊆K:=
  closure_minimal hsupport hK.isClosed
 refine ⟨contDiff_iff_contDiffAt.mpr λz=>?_,hK.of_isClosed_subset (aDl _) hts,hts.trans hKt⟩
 by_cases hz:z∈e.target
 ·apply (hF.contDiffAt (e.open_target.mem_nhds hz)).congr_of_eventuallyEq
  filter_upwards[e.open_target.mem_nhds hz] with y hy
  exact indicator_of_mem hy _
 ·apply (aC2 (c:=(0:ℝ))).congr_of_eventuallyEq
  have hzK:z∈Kᶜ:=λh=>hz (hKt h)
  filter_upwards[hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy
  by_contra h
  exact hy (hsupport h)
lemma eS(g:Ku n M)(c:M)
  {F:M→ℝ} (hF:aAh F)
  (hzero:∀ x∉(aBy (aA n) c).source,F x=0) :
  let e:=aBy (aA n) c
  (∫ x,F x ∂g.aB) =
   ∫ z in e.target,(cL g c z).toReal*F (e.symm z):=by
 let e:=aBy (aA n) c
 let μ:=g.aB.restrict e.source
 let ν:aB9 (aA n):=volume.restrict e.target
 let f:=λz=>F (e.symm z)
 have hm:aIw e μ=ν.withDensity (cL g c):=g.topWedge_in_chart c
 have he:aA5 e μ:=e.continuousOn.aemeasurable e.open_source.measurableSet
 have hf:aA5 f ν:=
  (hF.comp_continuousOn e.symm.continuousOn).aemeasurable e.open_target.measurableSet
 have hf':aA6 f (aIw e μ):=by
  rw[hm]
  exact (hf.mono' (aFb ν (cL g c))).aestronglyMeasurable
 have hd:aA5 (cL g c) ν:=
  (jI g c).aemeasurable e.open_target.measurableSet
 change _=∫ z,_ ∂ν
 calc
  (∫ x,F x ∂g.aB)=∫ x,F x ∂μ:=
   (aEu hzero).symm
  _=∫ x,f (e x) ∂μ:=
   aDa ((aBv e.open_source.measurableSet).mono λx hx=>(aC0 F (e.left_inv hx)).symm)
  _=∫ z,f z ∂(ν.withDensity (cL g c)):=by rw[←hm,integral_map he hf']
  _=∫ z,(cL g c z).toReal*f z ∂ν:=
   integral_withDensity_eq_integral_toReal_smul₀ hd
    (.of_forall λ_=>ENNReal.ofReal_lt_top) _
lemma cX[aB2 (𝓘(ℂ,aA n)) ∞ M]
  {f:M→ℝ}
  (hf:∀ c,aAg ℝ 1 (λz=>f ((aBy (aA n) c).symm z))
   (aBy (aA n) c).target)
  (c x:M) (hx:x∈(aBy (aA n) c).source) :
  let e:=aBy (aA n) c
  let e':=aBy (aA n) x
  aCp ℝ (λz=>f (e.symm z)) (e x) =
   (bV f x).comp (aCp ℝ (λz=>e' (e.symm z)) (e x)):=by
 let e:=aBy (aA n) c
 let e':=aBy (aA n) x
 have hx':x∈e'.source:=aE0 (H:=aA n) x
 have hz:e x∈e.target:=e.map_source hx
 have hz':e' x∈e'.target:=e'.map_source hx'
 let T:=e.symm.trans e'
 have hTx:e x∈T.source:=by
  refine ⟨hz,?_⟩
  change e.symm (e x)∈e'.source
  rwa[e.left_inv hx]
 have htrans:aAg ℂ ∞ T T.source:=by
  let I:=𝓘(ℂ,aA n)
  have h:=I.contDiffOn_extendCoordChange
   (aHg (I:=I) (n:=∞) c)
   (aHg (I:=I) (n:=∞) x)
  rw[I.extendCoordChange_source] at h
  have hsource:I '' T.source=T.source:=aK5 _
  rw[hsource] at h
  exact h
 have hD:aAm ℝ T (e x):=by
  exact ((htrans.differentiableOn (by simp) _ hTx).differentiableAt
   (T.open_source.mem_nhds hTx)).restrictScalars ℝ
 have hTval:T (e x)=e' x:=by
  change e' (e.symm (e x))=e' x
  rw[e.left_inv hx]
 let F:=λz=>f (e.symm z)
 let F':=λz=>f (e'.symm z)
 have hF':aAm ℝ F' (e' x):=
  ((hf x).differentiableOn_one _ hz').differentiableAt (e'.open_target.mem_nhds hz')
 have hcomp:F =ᶠ[nhds (e x)] F'∘ T:=by
  filter_upwards[T.open_source.mem_nhds hTx] with z hz
  change f (e.symm z)=f (e'.symm (e' (e.symm z)))
  exact aC0 f (e'.left_inv hz.2).symm
 change aCp ℝ F (e x)=(aCp ℝ F' (e' x)).comp (aCp ℝ T (e x))
 rw[hcomp.fderiv_eq,aCq _ (hTval ▸ hF') hD,hTval]
lemma gG{f:M→ℝ}{F:M→ aA n→ℝ}(hF:∀ c,aAj (F c) (aBy (aA n) c).target)(hval:∀ c x,x∈(aBy (aA n) c).source→ f x=F c ((aBy (aA n) c) x)):aAh f:=by
 rw[aCc]
 intro c
 let e:=aBy (aA n) c
 have hc:=aE0 (H:=aA n) c
 apply (((hF c).continuousAt (e.open_target.mem_nhds (e.map_source hc))).comp (e.continuousAt hc)).congr_of_eventuallyEq
 filter_upwards[e.open_source.mem_nhds hc] with x hx
 exact hval c x hx
end ChartDivergence
section GlobalDivergence
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def aP(g:Ku n M)(c:M)(z:aA n):ℝ:=
 (n.factorial:ℝ)*aJu (aE (g.metric c z)).det
lemma jM(g:Ku n M)(c:M)(z:aA n):(cL g c z).toReal=aP g c z:=by
 exact aGh
  (aEa (Nat.cast_nonneg _) (aJv _))
lemma dN(g:Ku n M)
  [aB1 g.aB] {f:M→ℝ} (hf:aAh f)
  (V:M→ aA n→ aA n)
  (hV:∀ c,aAg ℝ 1 (V c) (aBy (aA n) c).target)
  (hVtrans:∀ c x,x∈(aBy (aA n) c).source→ let e:=aBy (aA n) c
   let e':=aBy (aA n) x
   aCp ℝ (λz=>e' (e.symm z)) (e x) (V c (e x))=V x (e' x))
  (hW:∀ c,aAg ℝ 1 (aP g c) (aBy (aA n) c).target)
  (hdiv:∀ c,∀ z∈(aBy (aA n) c).target,let e:=aBy (aA n) c
   let b:=aD n
   ∑ j,aCp ℝ (λw=>aP g c w*b.repr (V c w) j) z (b j) =
    aP g c z*f (e.symm z)) :
  (∫ x,f x ∂g.aB)=0:=by
 classical
 obtain ⟨S,ρ,hρ,hρsm,hρsum⟩:=lW (n:=n) (M:=M)
 let b:=aD n
 let K (i x:M):=
  bV (ρ i) x (V x ((aBy (aA n) x) x))
 let A (i x:M):=ρ i x*f x+K i x
 have hρ₁ (i c:M):aAg ℝ 1
   (λz=>ρ i ((aBy (aA n) c).symm z)) (aBy (aA n) c).target:=
  (hρsm i c).of_le (by simp)
 have hKchart (i c x:M) (hx:x∈(aBy (aA n) c).source) :
   let e:=aBy (aA n) c
   K i x=aCp ℝ (λz=>ρ i (e.symm z)) (e x) (V c (e x)):=by
  intro e
  rw[cX (hρ₁ i) c x hx,aFv,hVtrans c x hx]
 have hAcont (i:M):aAh (A i):=by
  apply (gG (n:=n) (F:=λc z=>ρ i ((aBy (aA n) c).symm z))
   (λc=>(hρsm i c).continuousOn) (λc x hx=>by rw[(aBy _ c).left_inv hx])).mul hf |>.add
  apply gG (n:=n)
   (F:=λc z=>aCp ℝ (λw=>ρ i ((aBy (aA n) c).symm w)) z (V c z))
  ·intro c
   apply ContinuousOn.clm_apply
   ·exact (hρ₁ i c).continuousOn_fderiv_of_isOpen (aBy (aA n) c).open_target aDw
   ·exact (hV c).continuousOn
  ·exact hKchart i
 have hAoff (i:M):∀ x∉(aBy (aA n) i).source,A i x=0:=by
  intro x hx
  have hx':x∈(aF9 (ρ i))ᶜ:=λh=>hx (hρ i h)
  have hz (y:M) (hy:y∈(aF9 (ρ i))ᶜ):ρ i y=0:=
   by
    by_contra h
    exact hy (aF6 _ h)
  let e:=aBy (aA n) x
  have hxe:=aE0 (H:=aA n) x
  have ht:e x∈e.target:=e.map_source hxe
  have hc:e.symm (e x)=x:=e.left_inv hxe
  have hloc:(λz=>ρ i (e.symm z)) =ᶠ[nhds (e x)] (λ_=>0):=by
   filter_upwards[(e.symm.continuousAt ht).preimage_mem_nhds (show (aF9 (ρ i))ᶜ∈nhds (e.symm (e x)) by
     rw[hc]
     exact (aDl (ρ i)).isOpen_compl.mem_nhds hx')] with z hz'
   exact hz _ hz'
  have hd:bV (n:=n) (ρ i) x=0:=by
   change aCp ℝ _ (e x)=0
   rw[hloc.fderiv_eq]
   exact aCr 0
  simp[A,K,hz _ hx',hd]
 have hAi (c:M):(∫ x,A c x ∂g.aB)=0:=by
  let e:=aBy (aA n) c
  let W:=aP g c
  let σ:=λz=>ρ c (e.symm z)
  let Q (j:Fin n×Fin 2):=λz=>W z*b.repr (V c z) j
  let P (j:Fin n×Fin 2):=e.target.indicator (λz=>σ z*Q j z)
  have hQ (j:Fin n×Fin 2):aAg ℝ 1 (Q j) e.target:=by
   let L:=(b.coord j).toContinuousLinearMap
   exact (hW c).mul (L.contDiff.comp_contDiffOn (hV c))
  have hP (j:Fin n×Fin 2):aAe ℝ 1 (P j)∧aAt (P j)∧aF9 (P j)⊆e.target:=
   jU c (hρ c) ((hρ₁ c c).mul (hQ j))
    (λz _ hz=>show σ z*Q j z=0 by
     have hσz:σ z=0:=hz
     rw[hσz,zero_mul])
  have hPoff (j:Fin n×Fin 2) (z:aA n) (hz:z∉e.target) :
    aCp ℝ (P j) z (b j)=0:=by
   have hz':z∈(aF9 (P j))ᶜ:=λh=>hz ((hP j).2.2 h)
   have heq:P j =ᶠ[nhds z] λ_=>0:=by
    filter_upwards[(aDl (P j)).isOpen_compl.mem_nhds hz'] with w hw
    by_contra h
    exact hw (aF6 _ h)
   rw[heq.fderiv_eq]
   rw[aCr 0,aG5]
  have hPv (j:Fin n×Fin 2) (z:aA n) (hz:z∈e.target) :
    aCp ℝ (P j) z (b j) =
     Q j z*aCp ℝ σ z (b j)+σ z*aCp ℝ (Q j) z (b j):=by
   have heq:P j =ᶠ[nhds z] λw=>σ w*Q j w:=by
    filter_upwards[e.open_target.mem_nhds hz] with w hw
    exact indicator_of_mem hw _
   have hσ:=((hρ₁ c c).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt aEk
   have hq:=((hQ j).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt aEk
   rw[heq.fderiv_eq,aCu hσ hq]
   simp only[aFr,aG3,aEv,aBq,σ,e]
  have hsum (z:aA n) (hz:z∈e.target) :
    ∑ j,aCp ℝ (P j) z (b j)=W z*A c (e.symm z):=by
   simp_rw[hPv _ _ hz,aGt,←aGr]
   rw[show (∑ j,aCp ℝ (Q j) z (b j))=W z*f (e.symm z) from hdiv c z hz]
   have haux:∑ j,Q j z*aCp ℝ σ z (b j) =
     W z*aCp ℝ σ z (V c z):=by
    simp only[Q,mul_assoc,←aGr]
    congr 1
    calc
     _=aCp ℝ σ z (∑ j,b.repr (V c z) j•b j):=by simp only[aDy,map_smul,aEv]
     _=_:=by rw[b.sum_repr]
   rw[haux]
   have hk:=hKchart c c (e.symm z) (e.map_target hz)
   change K c (e.symm z)=aCp ℝ σ (e (e.symm z)) (V c (e (e.symm z))) at hk
   rw[e.right_inv hz] at hk
   rw[←hk]
   dsimp only[A,σ]
   ring
  rw[eS g c (hAcont c) (hAoff c)]
  simp_rw[jM]
  calc
   _=∫ z in e.target,∑ j,aCp ℝ (P j) z (b j):=by
    apply setIntegral_congr_fun e.open_target.measurableSet
    exact λz hz=>(hsum z hz).symm
   _=∫ z,∑ j,aCp ℝ (P j) z (b j):=by
    apply aEu
    intro z hz
    exact aGy λj _=>hPoff j z hz
   _=0:=by
    rw[aDc]
    ·exact aGy λj _ =>
      iP (hP j).1 (hP j).2.1 (b j)
    ·intro j _
     exact ((aFs ℝ ℝ (b j)).continuous.comp ((hP j).1.continuous_fderiv aEk)).integrable_of_hasCompactSupport
      ((hP j).2.1.fderiv_apply ℝ (b j))
 have hsum (x:M):∑ i∈S,A i x=f x:=by
  let e:=aBy (aA n) x
  let z:=e x
  let σ (i:M):=λw=>ρ i (e.symm w)
  have hz:z∈e.target:=e.map_source (aE0 (H:=aA n) x)
  have ht (i:M):aAm ℝ (σ i) z:=
   ((hρ₁ i x).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt aEk
  have he:(λw=>∑ i∈S,σ i w)=λ_=>1:=funext λw=>hρsum (e.symm w)
  have hd:∑ i∈S,aCp ℝ (σ i) z=0:=by
   rw[←aCv (λi _=>ht i),he]
   exact aCr 1
  have hK:∑ i∈S,K i x=0:=by
   have h:=aGc hd (V x z)
   simpa only[K,bV,σ,aG4,aG5] using h
  simp only[A,aGt,←aH1,hρsum x,one_mul,hK,aBu]
 rw[←show (λx=>∑ i∈S,A i x)=f from funext hsum,integral_finsetSum]
 ·exact aGy λc _=>hAi c
 ·intro c _
  exact (hAcont c).integrable_of_hasCompactSupport (aHf _)
end GlobalDivergence
section Green
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def bL(g:Ku n M)(v:M→ℝ)(c:M)(z:aA n):aA n:=
 fG (g.metric c z) (aCp ℝ (λw=>v ((aBy (aA n) c).symm w)) z)
lemma gI(g:Ku n M){v:M→ℝ}
  (hv:bY (n:=n) v) (c x:M)
  (hx:x∈(aBy (aA n) c).source) :
  let e:=aBy (aA n) c
  let e':=aBy (aA n) x
  aCp ℝ (λz=>e' (e.symm z)) (e x) (bL g v c (e x)) =
   bL g v x (e' x):=by
 let e:=aBy (aA n) c
 let e':=aBy (aA n) x
 let D:=aCp ℝ (λz=>e' (e.symm z)) (e x)
 let G:=g.metric c (e x)
 let G':=g.metric x (e' x)
 let d:=aCp ℝ (λw=>v (e.symm w)) (e x)
 let d':=aCp ℝ (λw=>v (e'.symm w)) (e' x)
 have hx':x∈e'.source:=aE0 (H:=aA n) x
 have hz:=e.map_source hx
 have hz':=e'.map_source hx'
 have hcompat (u w:aA n):G u w=G' (D u) (D w):=
  g.compatible c x x hx hx' u w
 have hinj:aH8 D:=by
  intro u w huw
  by_contra hne
  have h:=g.positive c (e x) hz (u-w) (sub_ne_zero.mpr hne)
  change 0< G (u-w) (u-w) at h
  rw[hcompat,map_sub,huw,aF3,map_zero] at h
  exact (lt_irrefl 0) h
 have hsurj:aH9 D:=
  LinearMap.injective_iff_surjective.mp (show aH8 D.toLinearMap from hinj)
 have hd:d=d'.comp D:=cX (λc=>(hv.2 c).of_le (by simp)) c x hx
 change D (fG G d)=fG G' d'
 apply oC (g.positive x (e' x) hz')
 intro u
 obtain ⟨w,rfl⟩:=hsurj u
 rw[←hcompat,kA (g.symmetric c (e x) hz) (g.positive c (e x) hz),kA (g.symmetric x (e' x) hz') (g.positive x (e' x) hz')]
 exact aGc hd w
lemma dU(g:Ku n M){v:M→ℝ}
  (hv:bY (n:=n) v) (c:M) :
  aAg ℝ 1 (bL g v c) (aBy (aA n) c).target:=by
 let e:=aBy (aA n) c
 let b:=aD n
 let f:=λw=>v (e.symm w)
 refine λz hz=>(show aAf ℝ 1 _ z from ?_).contDiffWithinAt
 have hG:aAf ℝ 1 (g.metric c) z:=
  ((g.smooth c).contDiffAt (e.open_target.mem_nhds hz)).of_le (by simp)
 have hf:aAf ℝ ∞ f z:=(hv.2 c).contDiffAt (e.open_target.mem_nhds hz)
 have hd:aAf ℝ 1 (aCp ℝ f) z:=
  (show aAf ℝ ∞ (aCp ℝ f) z from hf.fderiv_right (by simp)).of_le (by simp)
 have hp:=aN (g.symmetric c z hz) (g.positive c z hz)
 have hA:=bK (bQ hG) hp.det_pos.ne'
 let L:=b.equivFun.symm.toLinearMap.toContinuousLinearMap
 apply L.contDiff.contDiffAt.comp
 apply contDiffAt_pi.mpr
 intro i
 apply aFm
 intro j _
 let Lj:=aFs ℝ ℝ (b j)
 exact (bJ hA i j).mul (Lj.contDiff.contDiffAt.comp z hd)
lemma bW(g:Ku n M)(c:M):aAg ℝ 1 (aP g c) (aBy (aA n) c).target:=by
 let e:=aBy (aA n) c
 refine λz hz=>(show aAf ℝ 1 _ z from ?_).contDiffWithinAt
 have hA:=bQ (((g.smooth c).contDiffAt (e.open_target.mem_nhds hz)).of_le (show 1≤ (∞:aBj ℕ∞) by simp))
 have hp:=aN (g.symmetric c z hz) (g.positive c z hz)
 exact contDiffAt_const.mul ((aW hA).sqrt hp.det_pos.ne')
lemma fZ{G:aZ n}
  (hs:∀ u v,G u v=G v u) (hp:∀ u≠0,0< G u u)
  (hJ:∀ u v,G (mulI u) (mulI v)=G u v)
  {f:aA n→ℝ} {z:aA n} (hf:aAf ℝ ∞ f z) :
  let A:=aE G
  let S:=aE (aCp ℝ (aCp ℝ f) z)
  (A⁻¹*aH f z).trace=2*(A⁻¹*S).trace:=by
 let A:=aE G
 let D:=aCp ℝ (aCp ℝ f) z
 let S:=aE D
 let b:=aD n
 let J:=cB n
 let P:=aHy b b J.toLinearMap
 have hmat (F:aZ n):(cO F).toMatrix b=aE F:=by
  ext i j
  rw[aHl]
  rfl
 have hP:Pᵀ*A*P=A:=by
  have hG:(cO G).comp J.toLinearMap J.toLinearMap=cO G:=by
   apply aHo
   intro u
   apply aHo
   intro v
   exact hJ u v
  change Pᵀ*aE G*P=aE G
  rw[←hmat,←aHm b b,hG]
 have hess:aH f z=Pᵀ*S*P+S:=by
  change aH f z=Pᵀ*aE D*P+aE D
  rw[←hmat,←aHm b b]
  ext i j
  simp only[aH,aI2,aHl]
  exact cV hf (b i) (b j)
 change (A⁻¹*aH f z).trace=2*(A⁻¹*S).trace
 rw[hess,aI9,aIo,rD (aN hs hp) hP]
 ring
lemma jV(g:Ku n M){v:M→ℝ}
  (hv:bY (n:=n) v) (c:M) (z:aA n)
  (hz:z∈(aBy (aA n) c).target) :
  let e:=aBy (aA n) c
  let b:=aD n
  ∑ i,aCp ℝ (λw=>aP g c w*b.repr (bL g v c w) i) z (b i) =
   aP g c z*(-bD g v (e.symm z)):=by
 let e:=aBy (aA n) c
 let b:=aD n
 let f:=λw=>v (e.symm w)
 let A:=λw=>aE (g.metric c w)
 let C:=λw=>dK (A w)
 let d (j:Fin n×Fin 2):=λw=>aCp ℝ f w (b j)
 let S:=aE (aCp ℝ (aCp ℝ f) z)
 let k:ℝ:=n.factorial
 let ρ:=aJu (A z).det
 have hF:aAf ℝ 1 (g.metric c) z:=
  ((g.smooth c).contDiffAt (e.open_target.mem_nhds hz)).of_le (by simp)
 have hf:aAf ℝ ∞ f z:=(hv.2 c).contDiffAt (e.open_target.mem_nhds hz)
 have hAp:=aN (g.symmetric c z hz) (g.positive c z hz)
 have hC (i j:Fin n×Fin 2):aAm ℝ (λw=>C w i j) z:=
  (bJ (iQ (bQ hF) hAp.det_pos.ne') i j).differentiableAt aEk
 have hdf:aAm ℝ (aCp ℝ f) z:=
  (show aAf ℝ ∞ (aCp ℝ f) z from hf.fderiv_right (by simp)).differentiableAt (by simp)
 have hd (j:Fin n×Fin 2):aAm ℝ (d j) z:=
  (aFs ℝ ℝ (b j)).differentiableAt.comp z hdf
 have hdv (i j:Fin n×Fin 2):aCp ℝ (d j) z (b i)=S i j:=by
  let L:=aFs ℝ ℝ (b j)
  change aCp ℝ (L∘ aCp ℝ f) z (b i)=_
  rw[aCq _ L.differentiableAt hdf,L.fderiv]
  rfl
 have hform (i:Fin n×Fin 2) :
   (λw=>aP g c w*b.repr (bL g v c w) i) =
    λw=>k*∑ j,C w i j*d j w:=by
  funext w
  change (k*aJu (A w).det) *
   b.equivFun (b.equivFun.symm ((A w)⁻¹.mulVec (λj=>d j w))) i=_
  rw[b.equivFun.apply_symm_apply]
  simp only[C,dK,aIk,aEv,aI8,aCm,mul_assoc,aGr]
 have hcalc (i:Fin n×Fin 2) :
   aCp ℝ (λw=>k*∑ j,C w i j*d j w) z (b i) =
    k*∑ j,(d j z*aCp ℝ (λw=>C w i j) z (b i)+C z i j*S i j):=by
  have hprod (j:Fin n×Fin 2):aAm ℝ (λw=>C w i j*d j w) z:=
   (hC i j).mul (hd j)
  rw[aCs (aGd (u:=aH4) λj _=>hprod j) k,
   aCv (λj _=>hprod j)]
  simp only[aG3,aEv,aG4]
  congr 1
  apply aGw rfl
  intro j _
  rw[aCu (hC i j) (hd j)]
  simp only[aFr,aG3,aEv,aBq]
  rw[hdv]
 have hzero (j:Fin n×Fin 2):∑ i,aCp ℝ (λw=>C w i j) z (b i)=0:=
  gN hF
   (aGk (e.open_target.mem_nhds hz) λw hw=>g.symmetric c w hw)
   (aGk (e.open_target.mem_nhds hz) λw hw=>g.hermitian c w hw)
   hAp.det_pos (g.closed c z hz) j
 have hsumzero :
   ∑ i,∑ j,d j z*aCp ℝ (λw=>C w i j) z (b i)=0:=by
  rw[aGv]
  exact aGy λj _=>by rw[←aGr,hzero,mul_zero]
 have hS (i j:Fin n×Fin 2):S i j=S j i:=
  hf.isSymmSndFDerivAt (by
   rw[aE1]
   exact WithTop.coe_le_coe.mpr aDx) (b i) (b j)
 have hsumtrace:∑ i,∑ j,C z i j*S i j=ρ*((A z)⁻¹*S).trace:=by
  simp only[C,dK,aIk,aEv,mul_assoc,←aGr,aIn,aI6,aIa]
  congr 1
  refine aGw rfl λi _=>aGw rfl λj _=>?_
  rw[hS i j]
 have hl:=dG g hv c (e.symm z) (e.map_target hz)
 change bD g v (e.symm z) =
  -((A (e (e.symm z)))⁻¹*aH f (e (e.symm z))).trace/2 at hl
 rw[e.right_inv hz,fZ (g.symmetric c z hz) (g.positive c z hz) (g.hermitian c z hz) hf] at hl
 change ∑ i,aCp ℝ (λw=>aP g c w*b.repr (bL g v c w) i) z (b i)=_
 simp_rw[hform,hcalc]
 rw[←aGr]
 simp_rw[aGt]
 rw[hsumzero,aFc,hsumtrace]
 rw[hl]
 change k*(ρ*((A z)⁻¹*S).trace)=k*ρ*_
 ring
lemma iR(g:Ku n M)[aB1 g.aB]
  {v:M→ℝ} (hv:bY (n:=n) v) (m:ℝ) :
  (∫ x,bF g v x ∂g.aB) =
   ∫ x,(v x-m)*bD g v x ∂g.aB:=by
 let F:=λx=>bF g v x-(v x-m)*bD g v x
 let U (c:M) (z:aA n):=(v ((aBy (aA n) c).symm z)-m)•bL g v c z
 have hE:=jH g hv.1
 have hL:aAh (λx=>(v x-m)*bD g v x):=
  ((mF hv.1).sub aCa).mul (cG g hv)
 have hU (c:M):aAg ℝ 1 (U c) (aBy (aA n) c).target:=
  (((hv.2 c).of_le (by simp)).sub aC4).smul (dU g hv c)
 have ht (c x:M) (hx:x∈(aBy (aA n) c).source) :
   let e:=aBy (aA n) c
   let e':=aBy (aA n) x
   aCp ℝ (λz=>e' (e.symm z)) (e x) (U c (e x))=U x (e' x):=by
  intro e e'
  change _=(v (e'.symm (e' x))-m)•bL g v x (e' x)
  rw[e'.left_inv (aE0 (H:=aA n) x)]
  have h:=gI g hv c x hx
  change aCp ℝ (λz=>e' (e.symm z)) (e x)
   ((v (e.symm (e x))-m)•bL g v c (e x))=_
  rw[e.left_inv hx,map_smul,h]
 have hdiv (c:M) (z:aA n) (hz:z∈(aBy (aA n) c).target) :
   let e:=aBy (aA n) c
   let b:=aD n
   ∑ i,aCp ℝ (λw=>aP g c w*b.repr (U c w) i) z (b i) =
    aP g c z*F (e.symm z):=by
  let e:=aBy (aA n) c
  let b:=aD n
  let W:=aP g c
  let f:=λw=>v (e.symm w)
  let p:=λw=>f w-m
  let Q (i:Fin n×Fin 2):=λw=>W w*b.repr (bL g v c w) i
  have hform (i:Fin n×Fin 2) :
    (λw=>W w*b.repr (U c w) i)=λw=>p w*Q i w:=by
   funext w
   simp only[U,p,f,Q,map_smul,Finsupp.smul_apply,aEv]
   ring
  have hp:=(((hv.2 c).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)).sub_const m
  have hd (i:Fin n×Fin 2) :
    aCp ℝ (λw=>p w*Q i w) z (b i) =
     Q i z*aCp ℝ f z (b i)+p z*aCp ℝ (Q i) z (b i):=by
   let L:=(b.coord i).toContinuousLinearMap
   have hQ:aAg ℝ 1 (Q i) e.target:=
    (bW g c).mul (L.contDiff.comp_contDiffOn (dU g hv c))
   rw[aCu hp ((hQ.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt aEk),show aCp ℝ p z=aCp ℝ f z from by rw[fderiv_fun_sub (((hv.2 c).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)) (aCg m),aCr,aF4]]
   simp only[aFr,aG3,aEv,aBq,p,f,e]
  have hsum:∑ i,Q i z*aCp ℝ f z (b i) =
    W z*aCp ℝ f z (bL g v c z):=by
   simp only[Q,mul_assoc,←aGr]
   congr 1
   calc
    _=aCp ℝ f z (∑ i,b.repr (bL g v c z) i•b i):=by simp only[aDy,map_smul,aEv]
    _=_:=by rw[b.sum_repr]
  change ∑ i,aCp ℝ (λw=>W w*b.repr (U c w) i) z (b i)=_
  simp_rw[hform,hd,aGt,←aGr]
  rw[hsum,show (∑ i,aCp ℝ (Q i) z (b i))=W z*(-bD g v (e.symm z)) from jV g hv c z hz]
  have hg:=gP g hv.1 c (e.symm z) (e.map_target hz)
  change bF g v (e.symm z)=aCp ℝ f (e (e.symm z)) (bL g v c (e (e.symm z))) at hg
  rw[e.right_inv hz] at hg
  rw[←hg]
  dsimp only[p,f,F]
  change W z*_+_=W z*_
  ring
 have hI:=dN g (hE.sub hL) U hU ht (bW g) hdiv
 change (∫ x,F x ∂g.aB)=0 at hI
 rw[aDg (hE.integrable_of_hasCompactSupport (aHf _)) (hL.integrable_of_hasCompactSupport (aHf _)),aF2] at hI
 exact hI
end Green
open scoped Kronecker
def hermitianize{n:ℕ}:aZ n →L[ℝ] aZ n:=
 aFy ℝ _ +
  (aFu ℝ _ _ _ ((aFu ℝ (aA n) (aA n) ℝ).flip (cB n))).comp
   ((aFu ℝ (aA n) (aA n) (aA n →L[ℝ] ℝ)).flip (cB n))
lemma cD{n:ℕ}(D:aZ n)(u v:aA n) :
  hermitianize D u v=D u v+D (mulI u) (mulI v):=rfl
def aV{n:ℕ}(f:aA n→ℝ)(x:aA n):aZ n:=
 hermitianize (aCp ℝ (aCp ℝ f) x)
lemma cQ{n:ℕ}{f:aA n→ℝ}{x:aA n}(hf:aAf ℝ ∞ f x)(u v:aA n):aV f x u v=cU f x u v:=by
 change hermitianize (aCp ℝ (aCp ℝ f) x) u v =
  aCo (aX f) x ![mulI u,v]
 rw[cV hf,cD,aBq]
lemma fO{n:ℕ}{f:aA n→ℝ}{x:aA n}(hf:aAf ℝ ∞ f x):aAf ℝ ∞ (aV f) x:=by
 have hd:aAf ℝ ∞ (aCp ℝ f) x:=hf.fderiv_right (by simp)
 have hS:aAf ℝ ∞ (λy=>aCp ℝ (aCp ℝ f) y) x:=hd.fderiv_right (by simp)
 let J:=cB n
 let R:(aA n →L[ℝ] ℝ) →L[ℝ] (aA n →L[ℝ] ℝ):=
  (aFu ℝ (aA n) (aA n) ℝ).flip J
 change aAf ℝ ∞
  (λy=>aCp ℝ (aCp ℝ f) y+R.comp ((aCp ℝ (aCp ℝ f) y).comp J)) x
 exact hS.add (contDiffAt_const.clm_comp (hS.clm_comp aC2))
lemma nB{n:ℕ}{f:aA n→ℝ}{x:aA n}
  (hf:aAf ℝ ∞ f x)
  (hfnear:∀ᶠ y in nhds x,aAf ℝ ∞ f y) (u v w:aA n) :
  let D:=aCp ℝ (aV f) x
  D u (mulI v) w+D v (mulI w) u+D w (mulI u) v=0:=by
 let J:=cB n
 let S:=λy=>aCp ℝ (aCp ℝ f) y
 let T:=aCp ℝ S x
 have hm:minSmoothness ℝ 2≤ (∞:aBj ℕ∞):=by
  rw[aE1]
  exact WithTop.coe_le_coe.mpr aDx
 have hdf:aAf ℝ ∞ (aCp ℝ f) x:=hf.fderiv_right (by simp)
 have hT (a b c:aA n):T a b c=T b a c:=
  aGc (hdf.isSymmSndFDerivAt hm a b) c
 have hS (a b:aA n):(λy=>S y a b) =ᶠ[nhds x] λy=>S y b a:=by exact hfnear.mono λy hy=>hy.isSymmSndFDerivAt hm a b
 have hSd:aAm ℝ S x:=
  (show aAf ℝ ∞ S x from hdf.fderiv_right (by simp)).differentiableAt (by simp)
 have hentry (a b:aA n) :
   aCp ℝ (λy=>S y a b) x =
    ((aFs ℝ ℝ b).comp (aFs ℝ _ a)).comp T:=by
  let L:=(aFs ℝ ℝ b).comp (aFs ℝ _ a)
  change aCp ℝ (L∘ S) x=L.comp T
  rw[aCq x L.differentiableAt hSd,L.fderiv]
 have hT' (a b c:aA n):T a b c=T a c b:=by
  have h:=(hS b c).fderiv_eq (𝕜:=ℝ)
  rw[hentry,hentry] at h
  exact aGc h a
 let H:=aCp ℝ (aV f) x
 have hHd:=(fO hf).differentiableAt (by simp)
 have hD (a b c:aA n):H a b c=T a b c+T a (J b) (J c):=by
  let L:=(aFs ℝ ℝ c).comp (aFs ℝ _ b)
  have he:(λy=>aV f y b c) =
    λy=>S y b c+S y (J b) (J c):=funext λy=>cD (S y) b c
  have hdiff (b c:aA n):aAm ℝ (λy=>S y b c) x:=by
   let L:=(aFs ℝ ℝ c).comp (aFs ℝ _ b)
   change aAm ℝ (L∘ S) x
   exact L.differentiableAt.comp x hSd
  have hh:aCp ℝ (λy=>aV f y b c) x a=H a b c:=by
   change aCp ℝ (L∘ aV f) x a=_
   rw[aCq x L.differentiableAt hHd,L.fderiv]
   rfl
  rw[←hh,he,aCt (hdiff b c) (hdiff (J b) (J c)),hentry,hentry]
  rfl
 change H u (mulI v) w+H v (mulI w) u+H w (mulI u) v=0
 rw[hD,hD,hD]
 change T u (J v) w+T u (J (J v)) (J w) +
  (T v (J w) u+T v (J (J w)) (J u)) +
  (T w (J u) v+T w (J (J u)) (J v))=0
 rw[dM v,dM w,dM u]
 simp only[map_neg,aG1]
 have h₁:T u (J v) w=T w u (J v):=(hT' _ _ _).trans (hT _ _ _)
 have h₂:T v (J w) u=T u v (J w):=(hT' _ _ _).trans (hT _ _ _)
 have h₃:T w (J u) v=T v w (J u):=(hT' _ _ _).trans (hT _ _ _)
 rw[h₁,h₂,h₃]
 ring
lemma oY{E:Type*}[aBb E][aBc ℝ E]{F:ℝ×E→ℝ}{z:E}(hF:aAf ℝ 2 F (0,z))(hnear:∀ᶠ p in nhds (0,z),aAm ℝ F p)(u:E):aCp ℝ (λx=>aCp ℝ (λt=>F (t,x)) 0 1) z u=aCp ℝ (λt=>aCp ℝ (λx=>F (t,x)) z u) 0 1:=by
 let D:=aCp ℝ F
 let U:E →L[ℝ] ℝ×E:=(0:E →L[ℝ] ℝ).prod (aFy ℝ E)
 let W:ℝ →L[ℝ] ℝ×E:=(aFy ℝ ℝ).prod (0:ℝ →L[ℝ] E)
 have hU (t:ℝ) (x:E):aAv (λy=>(t,y)) U x:=by exact (aD1 t x).prodMk (aD2 x)
 have hW (x:E) (t:ℝ):aAv (λs=>(s,x)) W t:=by exact (aD2 t).prodMk (aD1 x t)
 let L (p:ℝ×E):=aFs ℝ ℝ p
 have hD:aAm ℝ D (0,z):=
  (hF.fderiv_right (m:=(1:aBj ℕ∞)) (by norm_num)).differentiableAt aEk
 have hl:(λx=>aCp ℝ (λt=>F (t,x)) 0 1) =ᶠ[nhds z]
   λx=>L (1,0) (D (0,x)):=by
  filter_upwards[(hU 0 z).continuousAt.preimage_mem_nhds hnear] with x hx
  exact aGc ((hx.hasFDerivAt).comp 0 (hW x 0)).fderiv 1
 have hr:(λt=>aCp ℝ (λx=>F (t,x)) z u) =ᶠ[nhds 0]
   λt=>L (0,u) (D (t,z)):=by
  filter_upwards[(hW z 0).continuousAt.preimage_mem_nhds hnear] with t ht
  exact aGc ((ht.hasFDerivAt).comp z (hU t z)).fderiv u
 rw[hl.fderiv_eq,hr.fderiv_eq]
 have hl':=((L (1,0)).hasFDerivAt.comp (0,z) hD.hasFDerivAt).comp z (hU 0 z)
 have hr':=((L (0,u)).hasFDerivAt.comp (0,z) hD.hasFDerivAt).comp 0 (hW z 0)
 change (aCp ℝ (((L (1,0))∘ D)∘ (λx=>(0,x))) z) u =
  (aCp ℝ (((L (0,u))∘ D)∘ (λt=>(t,z))) 0) 1
 rw[hl'.fderiv,hr'.fderiv]
 exact hF.isSymmSndFDerivAt (by rw[aE1]) (0,u) (1,0)
lemma gT{E:Type*}[aBb E][aBc ℝ E]{F:ℝ×E→ℝ}{z:E}(hF:aAf ℝ 2 F (0,z))(hnear:∀ᶠ p in nhds (0,z),aAm ℝ F p)(u:E):aAm ℝ (λt=>aCp ℝ (λx=>F (t,x)) z u) 0:=by
 let D:=aCp ℝ F
 let U:E →L[ℝ] ℝ×E:=(0:E →L[ℝ] ℝ).prod (aFy ℝ E)
 have hU (t:ℝ):aAv (λy=>(t,y)) U z:=by exact (aD1 t z).prodMk (aD2 z)
 have hw:aAm ℝ (λt:ℝ=>(t,z)) 0:=
  differentiableAt_id.prodMk (aCg z)
 have hr:(λt=>aCp ℝ (λx=>F (t,x)) z u) =ᶠ[nhds 0]
   λt=>D (t,z) (0,u):=by
  filter_upwards[hw.continuousAt.preimage_mem_nhds hnear] with t ht
  exact aGc ((ht.hasFDerivAt).comp z (hU t)).fderiv u
 apply DifferentiableAt.congr_of_eventuallyEq _ hr
 have hD:aAm ℝ D (0,z):=
  (hF.fderiv_right (m:=(1:aBj ℕ∞)) (by norm_num)).differentiableAt aEk
 exact ((aFs ℝ ℝ (0,u)).differentiableAt.comp (0,z) hD).comp 0 hw
lemma pQ{ι E:Type*}[aAs ι][aBb E][aBc ℝ E](b:ι→ E){F:ι→ℝ×E→ℝ}{z:E}(hF:∀ i,aAf ℝ 2 (F i) (0,z))(hnear:∀ i,∀ᶠ p in nhds (0,z),aAm ℝ (F i) p)(hzero:∀ᶠ t:ℝ in nhds 0,∑ i,aCp ℝ (λx=>F i (t,x)) z (b i)=0):∑ i,aCp ℝ (λx=>aCp ℝ (λt=>F i (t,x)) 0 1) z (b i)=0:=by
 simp_rw[oY (hF _) (hnear _)]
 rw[←aG4,←aCv (λi _=>gT (hF i) (hnear i) (b i))]
 have he:(λt:ℝ=>∑ i,aCp ℝ (λx=>F i (t,x)) z (b i)) =ᶠ[nhds 0]
   λ_=>0:=hzero
 rw[he.fderiv_eq,aCr,aG5]
def fC{ι:Type*}[aAs ι][aAk ι](A K:aB6 ι ι ℝ):aB6 ι ι ℝ:=
 aJu A.det•(((A⁻¹*K).trace/2)•A⁻¹-A⁻¹*K*A⁻¹)
lemma oT{ι:Type*}[aAs ι][aAk ι](A K:aB6 ι ι ℝ)(hp:0< A.det)(i j:ι):aCp ℝ (λt:ℝ=>dK (A+t•K) i j) 0 1=fC A K i j:=by
 have hL:aAf ℝ 1 (λt:ℝ=>A+t•K) 0:=
  contDiffAt_const.add (contDiffAt_id.smul aC2)
 have h0:A+(0:ℝ)•K=A:=by simp
 have hD:aCp ℝ (λt:ℝ=>A+t•K) 0 1=K:=by
  have ht:aAv (λt:ℝ=>A+t•K)
    ((0:ℝ →L[ℝ] aB6 ι ι ℝ)+(aFy ℝ ℝ).smulRight K) 0:=
   (aD1 A (0:ℝ)).fun_add ((aD2 (𝕜:=ℝ) (0:ℝ)).smul_const K)
  rw[ht.fderiv,aFc]
  change (1:ℝ)•K=K
  exact aEm ℝ K
 have hp':0< (A+(0:ℝ)•K).det:=by rw[h0];exact hp
 rw[iA hL hp',h0,hD]
 simp only[fC,aIk,Matrix.sub_apply,aEv]
set_option maxHeartbeats 700000 in
lemma kO {n:ℕ}
  {G H:aA n→ aZ n} {z:aA n}
  (hG:∀ᶠ x in nhds z,aAf ℝ 2 G x)
  (hH:∀ᶠ x in nhds z,aAf ℝ 2 H x)
  (hSymG:∀ᶠ x in nhds z,∀ u v,G x u v=G x v u)
  (hSymH:∀ᶠ x in nhds z,∀ u v,H x u v=H x v u)
  (hHermG:∀ᶠ x in nhds z,∀ u v,G x (mulI u) (mulI v)=G x u v)
  (hHermH:∀ᶠ x in nhds z,∀ u v,H x (mulI u) (mulI v)=H x u v)
  (hpos:0< (aE (G z)).det)
  (hclosedG:∀ u v w,let D:=aCp ℝ G z
   D u (mulI v) w+D v (mulI w) u+D w (mulI u) v=0)
  (hclosedH:∀ u v w,let D:=aCp ℝ H z
   D u (mulI v) w+D v (mulI w) u+D w (mulI u) v=0)
  (j:Fin n×Fin 2) :
  ∑ i,aCp ℝ (λx=>fC (aE (G x)) (aE (H x)) i j) z
   (aD n i)=0:=by
 let A:=λx=>aE (G x)
 let K:=λx=>aE (H x)
 let C (p:ℝ×aA n):=A p.2+p.1•K p.2
 let F (i:Fin n×Fin 2) (p:ℝ×aA n):=dK (C p) i j
 let b:=aD n
 have hA:∀ᶠ x in nhds z,aAf ℝ 2 A x:=hG.mono λ_ hx=>bQ hx
 have hK:∀ᶠ x in nhds z,aAf ℝ 2 K x:=hH.mono λ_ hx=>bQ hx
 have hC:∀ᶠ p in nhds (0,z),aAf ℝ 2 C p:=by
  filter_upwards[continuous_snd.continuousAt.preimage_mem_nhds hA,continuous_snd.continuousAt.preimage_mem_nhds hK] with p hp hq
  exact ((show aAf ℝ 2 A p.2 from hp).comp p contDiff_snd.contDiffAt).add
   (contDiff_fst.contDiffAt.smul ((show aAf ℝ 2 K p.2 from hq).comp p contDiff_snd.contDiffAt))
 have hp:∀ᶠ p in nhds (0,z),0< (C p).det:=by
  apply continuousAt_const.eventually_lt ((aW hC.self_of_nhds).continuousAt)
  simpa[C] using hpos
 have hF:∀ i,∀ᶠ p in nhds (0,z),aAf ℝ 2 (F i) p:=by
  intro i
  filter_upwards[hC,hp] with p hc hp'
  exact bJ (iQ hc hp'.ne') i j
 have hmatrix (t:ℝ) (x:aA n):C (t,x)=aE (G x+t•H x):=by
  ext i l
  rfl
 have hG₁:aAf ℝ 1 G z:=hG.self_of_nhds.of_le (by norm_num)
 have hH₁:aAf ℝ 1 H z:=hH.self_of_nhds.of_le (by norm_num)
 have hzero:∀ᶠ t:ℝ in nhds 0,∑ i,aCp ℝ (λx=>F i (t,x)) z (b i)=0:=by
  have ht:aAi (λt:ℝ=>(t,z)) 0:=
   continuousAt_id.prodMk aC6
  filter_upwards[ht.preimage_mem_nhds hp] with t ht
  have hc:aAf ℝ 1 (λx=>G x+t•H x) z:=
   hG₁.add (hH₁.const_smul t)
  have hs:∀ᶠ x in nhds z,∀ u v,(G x+t•H x) u v=(G x+t•H x) v u:=by
   filter_upwards[hSymG,hSymH] with x hx hy
   intro u v
   simp only[aFr,aG3,hx u v,hy u v]
  have hh:∀ᶠ x in nhds z,∀ u v,
    (G x+t•H x) (mulI u) (mulI v)=(G x+t•H x) u v:=by
   filter_upwards[hHermG,hHermH] with x hx hy
   intro u v
   simp only[aFr,aG3,hx u v,hy u v]
  have hclosed (u v w:aA n) :
    let D:=aCp ℝ (λx=>G x+t•H x) z
    D u (mulI v) w+D v (mulI w) u+D w (mulI u) v=0:=by
   have hd:=(hH₁.differentiableAt aEk).const_smul t
   change let D:=aCp ℝ (λx=>G x+(t•H) x) z
    D u (mulI v) w+D v (mulI w) u+D w (mulI u) v=0
   rw[aCt (hG₁.differentiableAt aEk) hd,fderiv_const_smul (hH₁.differentiableAt aEk)]
   simp only[aFr,aG3,aEv]
   linear_combination hclosedG u v w+t*hclosedH u v w
  have ht':0< (C (t,z)).det:=ht
  rw[hmatrix] at ht'
  have hc':=gN hc hs hh ht' hclosed j
  have he (i:Fin n×Fin 2):(λx=>F i (t,x)) =
    (λx=>dK (aE (G x+t•H x)) i j):=by
   funext x
   exact aC0 (λB=>dK B i j) (hmatrix t x)
  simpa only[he] using (show ∑ i,aCp ℝ (λx=>F i (t,x)) z (b i)=0 from by
   simp_rw[he]
   exact hc')
 have hm:=pQ b (λi=>(hF i).self_of_nhds)
  (λi=>(hF i).mono λ_ h=>h.differentiableAt (by norm_num)) hzero
 have hp':∀ᶠ x in nhds z,0< (A x).det:=by
  apply continuousAt_const.eventually_lt ((aW hA.self_of_nhds).continuousAt)
  exact hpos
 have he (i:Fin n×Fin 2) :
   (λx=>aCp ℝ (λt=>F i (t,x)) 0 1) =ᶠ[nhds z]
    λx=>fC (A x) (K x) i j:=by
  filter_upwards[hp'] with x hx
  exact oT (A x) (K x) hx i j
 simp_rw[(he _).fderiv_eq (𝕜:=ℝ)] at hm
 exact hm
def bH{ι:Type*}[aAs ι][aAk ι](A K:aB6 ι ι ℝ):aB6 ι ι ℝ:=
 ((A⁻¹*K).trace/2)•A⁻¹-A⁻¹*K*A⁻¹
lemma iI{ι E:Type*}[aAs ι][aAk ι][aBb E][aBc ℝ E]{r:aBj ℕ∞}{A K:E→ aB6 ι ι ℝ}{z:E}(hA:aAf ℝ r A z)(hK:aAf ℝ r K z):aAf ℝ r (λx=>A x*K x) z:=by
 apply contDiffAt_pi.mpr
 intro i
 apply contDiffAt_pi.mpr
 intro j
 simp only[aIa]
 exact aFm λk _=>(bJ hA i k).mul (bJ hK k j)
lemma iB{ι E:Type*}[aAs ι][aAk ι][aBb E][aBc ℝ E]{r:aBj ℕ∞}{A K:E→ aB6 ι ι ℝ}{z:E}(hA:aAf ℝ r A z)(hK:aAf ℝ r K z)(hp:(A z).det≠0):aAf ℝ r (λx=>bH (A x) (K x)) z:=by
 have hi:=bK hA hp
 have hm:=iI hi hK
 have ht:aAf ℝ r (λx=>((A x)⁻¹*K x).trace) z:=by
  simp only[aIn,aI6]
  exact aFm λi _=>bJ hm i i
 exact ((ht.div_const 2).smul hi).sub (iI hm hi)
lemma kJ{ι:Type*}[aAs ι][aAk ι]{A B K L P:aB6 ι ι ℝ}(hp:A.PosDef)(hA:A=Pᵀ*B*P)(hK:K=Pᵀ*L*P):P*bH A K*Pᵀ=bH B L:=by
 have hi:=jC hp hA
 have ht:(A⁻¹*K).trace=(B⁻¹*L).trace:=by
  rw[hK,←hi]
  calc
   _=((A⁻¹*Pᵀ*L)*P).trace:=by simp only[aIb]
   _=(P*(A⁻¹*Pᵀ*L)).trace:=aIp _ _
   _=_:=by simp only[aIb]
 simp only[bH,ht,Matrix.mul_sub,aIm,aIf,aIl,hi]
 congr 1
 rw[hK,←hi]
 simp only[aIb]
lemma jJ{ι:Type*}[aAs ι][aAk ι]{A K:aB6 ι ι ℝ}(hA:A.PosDef)(hK:Kᵀ=K):bT A K.vec=(A⁻¹*K*A⁻¹*K).trace:=by
 have hAt:(A⁻¹)ᵀ=A⁻¹:=by simpa only[Matrix.conjTranspose_eq_transpose_of_trivial] using hA.inv.isHermitian.eq
 rw[bT,aI7,hAt,Matrix.vec_dotProduct_vec,hK]
 rw[aIp]
lemma oI{n:ℕ}{G:OMA.aF.aZ n}
  (hs:∀ u v,G u v=G v u) (hp:∀ u≠0,0< G u u)
  (hJ:∀ u v,G (OMA.aF.mulI u) (OMA.aF.mulI v)=G u v)
  {f:OMA.aF.aA n→ℝ} {z:OMA.aF.aA n}
  (hf:aAf ℝ ∞ f z) :
  let A:=OMA.aF.aE G
  let K:=aH f z
  let S:=OMA.aF.aE (aCp ℝ (aCp ℝ f) z)
  (bH A K*S).trace =
   (((A⁻¹*K).trace/2)^2-bT A K.vec/2):=by
 let A:=aE G
 let K:=aH f z
 let S:=aE (aCp ℝ (aCp ℝ f) z)
 let b:=aD n
 let J:=cB n
 let P:=aHy b b J.toLinearMap
 have hmat (F:aZ n):(cO F).toMatrix b=aE F:=by
  ext i j
  rw[aHl]
  rfl
 have hP:Pᵀ*A*P=A:=by
  have hG:(cO G).comp J.toLinearMap J.toLinearMap=cO G:=by
   apply aHo
   intro u
   apply aHo
   intro v
   exact hJ u v
  change Pᵀ*aE G*P=aE G
  rw[←hmat,←aHm b b,hG]
 have hPK:Pᵀ*K*P=K:=by
  have hB:(cU f z).comp J.toLinearMap J.toLinearMap=cU f z:=by
   apply aHo
   intro u
   apply aHo
   intro v
   exact kQ hf u v
  change Pᵀ*(cU f z).toMatrix b*P=(cU f z).toMatrix b
  rw[←aHm b b,hB]
 have hKt:Kᵀ=K:=by
  ext i j
  simp only[K,Matrix.transpose_apply,aH,aHl]
  exact kP hf (b j) (b i)
 have hK:K=Pᵀ*S*P+S:=by
  change aH f z=Pᵀ*aE (aCp ℝ (aCp ℝ f) z)*P+S
  rw[←hmat,←aHm b b]
  ext i j
  simp only[aH,aI2,aHl]
  exact cV hf (b i) (b j)
 let Q:=bH A K
 have hPD:=aN hs hp
 have hQ:P*Q*Pᵀ=Q:=kJ hPD hP.symm hPK.symm
 have hv:(Q*(Pᵀ*S*P)).trace=(Q*S).trace:=by
  calc
   _=((Q*Pᵀ*S)*P).trace:=by simp only[aIb]
   _=(P*(Q*Pᵀ*S)).trace:=aIp _ _
   _=_:=by rw[←aIb P,←aIb P,hQ]
 have htr:(Q*K).trace=2*(Q*S).trace:=by
  calc
   _=(Q*(Pᵀ*S*P+S)).trace:=aC0 (λB=>(Q*B).trace) hK
   _=_:=by rw[aI9,aIo,hv];ring
 have hc:(Q*K).trace=((A⁻¹*K).trace/2)*(A⁻¹*K).trace -
   (A⁻¹*K*A⁻¹*K).trace:=by
  simp only[Q,bH,aIm,aIl,aIr,aIq,aEv]
 change (Q*S).trace=_
 rw[jJ hPD hKt]
 linarith
section HessianChartExplicit
variable {n:ℕ}{M:Type*}[aBi M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M]
lemma mR(g:Ku n M){v:M→ℝ}
  (hv:bY (n:=n) v) (c x:M) (hx:x∈(aBy (aA n) c).source) :
  let e:=aBy (aA n) c
  let e':=aBy (aA n) x
  let A:=aE (g.metric c (e x))
  let B:=aE (g.metric x (e' x))
  let K:=aH (λz=>v (e.symm z)) (e x)
  let K':=aH (λz=>v (e'.symm z)) (e' x)
  let D:=aCp ℝ (λz=>e' (e.symm z)) (e x)
  let b:=aD n
  let P:=aHy b b D.toLinearMap
  A=Pᵀ*B*P∧K=Pᵀ*K'*P:=by
 let e:=aBy (aA n) c
 let e':=aBy (aA n) x
 have hx':x∈e'.source:=aE0 (H:=aA n) x
 have hz:e x∈e.target:=e.map_source hx
 have hz':e' x∈e'.target:=e'.map_source hx'
 let T:=e.symm.trans e'
 have hTx:e x∈T.source:=by
  refine ⟨hz,?_⟩
  change e.symm (e x)∈e'.source
  rwa[e.left_inv hx]
 have htrans:aAg ℂ ∞ T T.source:=by
  let I:=𝓘(ℂ,aA n)
  have h:=I.contDiffOn_extendCoordChange
   (aHg (I:=I) (n:=∞) c)
   (aHg (I:=I) (n:=∞) x)
  rw[I.extendCoordChange_source] at h
  have hsource:I '' T.source=T.source:=aK5 _
  rw[hsource] at h
  exact h
 have hTval:T (e x)=e' x:=by
  change e' (e.symm (e x))=e' x
  rw[e.left_inv hx]
 let F:=λz=>v (e.symm z)
 let F':=λz=>v (e'.symm z)
 have hcomp:F =ᶠ[nhds (e x)] F'∘ T:=by
  filter_upwards[T.open_source.mem_nhds hTx] with z hz
  change v (e.symm z)=v (e'.symm (e' (e.symm z)))
  have hz':e.symm z∈e'.source:=hz.2
  exact aC0 v (e'.left_inv hz').symm
 let D:=(aCp ℝ T (e x)).toLinearMap
 let b:=aD n
 let P:=aHy b b D
 let A:=aE (g.metric c (e x))
 let B:=aE (g.metric x (e' x))
 let H:=cU F (e x)
 let H':=cU F' (e' x)
 have hG:cO (g.metric c (e x))=(cO (g.metric x (e' x))).comp D D:=by
  apply aHo
  intro u
  apply aHo
  intro w
  exact g.compatible c x x hx hx' u w
 have hmat (G:aZ n):(cO G).toMatrix b=aE G:=by
  apply Matrix.ext
  intro i j
  rw[aHl]
  rfl
 have hA:A=Pᵀ*B*P:=by
  dsimp only[A,B]
  rw[←hmat,←hmat,hG,aHm b b]
 have hH:H=H'.comp D D:=by
  apply aHo
  intro u
  apply aHo
  intro w
  have h:=gA (htrans.contDiffAt (T.open_source.mem_nhds hTx))
   (hTval ▸ (hv.2 x).contDiffAt (e'.open_target.mem_nhds hz')) hcomp u w
  rw[hTval] at h
  exact h
 refine ⟨hA,?_⟩
 change H.toMatrix b=Pᵀ*H'.toMatrix b*P
 rw[hH,aHm b b]
end HessianChartExplicit
section HessianIntegral
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def eU(g:Ku n M)(v:M→ℝ)(c:M)(z:aA n):aA n:=
 let b:=aD n
 let f:=λw=>v ((aBy (aA n) c).symm w)
 let A:=aE (g.metric c z)
 let K:=aE (aV f z)
 b.equivFun.symm ((bH A K).mulVec (λi=>aCp ℝ f z (b i)))
lemma bE{f:aA n→ℝ}{z:aA n}(hf:aAf ℝ ∞ f z):aE (aV f z)=aH f z:=by
 ext i j
 rw[aH,aHl]
 exact cQ hf _ _
lemma mS(g:Ku n M){v:M→ℝ}
  (hv:bY (n:=n) v) (c:M) :
  aAg ℝ 1 (eU g v c) (aBy (aA n) c).target:=by
 let e:=aBy (aA n) c
 let b:=aD n
 let f:=λw=>v (e.symm w)
 refine λz hz=>(show aAf ℝ 1 _ z from ?_).contDiffWithinAt
 have hG:aAf ℝ 1 (g.metric c) z:=
  ((g.smooth c).contDiffAt (e.open_target.mem_nhds hz)).of_le (by simp)
 have hf:aAf ℝ ∞ f z:=(hv.2 c).contDiffAt (e.open_target.mem_nhds hz)
 have hd:aAf ℝ 1 (aCp ℝ f) z:=
  (show aAf ℝ ∞ (aCp ℝ f) z from hf.fderiv_right (by simp)).of_le (by simp)
 have hH:aAf ℝ 1 (aV f) z:=(fO hf).of_le (by simp)
 have hp:=aN (g.symmetric c z hz) (g.positive c z hz)
 have hB:=iB (bQ hG)
  (bQ hH) hp.det_pos.ne'
 let L:=b.equivFun.symm.toLinearMap.toContinuousLinearMap
 apply L.contDiff.contDiffAt.comp
 apply contDiffAt_pi.mpr
 intro i
 apply aFm
 intro j _
 let Lj:=aFs ℝ ℝ (b j)
 exact (bJ hB i j).mul (Lj.contDiff.contDiffAt.comp z hd)
lemma mT(g:Ku n M){v:M→ℝ}
  (hv:bY (n:=n) v) (c x:M)
  (hx:x∈(aBy (aA n) c).source) :
  let e:=aBy (aA n) c
  let e':=aBy (aA n) x
  aCp ℝ (λz=>e' (e.symm z)) (e x) (eU g v c (e x)) =
   eU g v x (e' x):=by
 let e:=aBy (aA n) c
 let e':=aBy (aA n) x
 let b:=aD n
 let D:=aCp ℝ (λz=>e' (e.symm z)) (e x)
 let P:=aHy b b D.toLinearMap
 let A:=aE (g.metric c (e x))
 let A':=aE (g.metric x (e' x))
 let f:=λz=>v (e.symm z)
 let f':=λz=>v (e'.symm z)
 let K:=aE (aV f (e x))
 let K':=aE (aV f' (e' x))
 let d:=aCp ℝ f (e x)
 let d':=aCp ℝ f' (e' x)
 have hz:=e.map_source hx
 have hz':=e'.map_source (aE0 (H:=aA n) x)
 have hf:=(hv.2 c).contDiffAt (e.open_target.mem_nhds hz)
 have hf':=(hv.2 x).contDiffAt (e'.open_target.mem_nhds hz')
 have hAK:A=Pᵀ*A'*P∧aH f (e x)=Pᵀ*aH f' (e' x)*P:=
  mR g hv c x hx
 have hK:K=Pᵀ*K'*P:=by
  change aE (aV f (e x))=Pᵀ*aE (aV f' (e' x))*P
  rw[bE hf,bE hf']
  exact hAK.2
 have hd:d=d'.comp D:=cX (λc=>(hv.2 c).of_le (by simp)) c x hx
 have hh:(λi=>d (b i))=Pᵀ.mulVec (λi=>d' (b i)):=by
  funext i
  have h:=aGc hd (b i)
  change d (b i)=d' (D (b i)) at h
  rw[h,←b.sum_repr (D (b i)),aDy]
  simp only[P,aI8,aCm,transpose_apply,LinearMap.toMatrix_apply,map_smul,aEv,aE4]
  rfl
 have hp:=aN (g.symmetric c (e x) hz) (g.positive c (e x) hz)
 have hB:=kJ hp hAK.1 hK
 change P*bH A K*Pᵀ=bH A' K' at hB
 have hrepr (w:aA n):b.equivFun (D w)=P.mulVec (b.equivFun w):=
  (LinearMap.toMatrix_mulVec_repr b b D.toLinearMap w).symm
 apply b.equivFun.injective
 change b.equivFun (D (b.equivFun.symm ((bH A K).mulVec (λi=>d (b i))))) =
  b.equivFun (b.equivFun.symm ((bH A' K').mulVec (λi=>d' (b i))))
 rw[b.equivFun.apply_symm_apply,hh]
 rw[hrepr,b.equivFun.apply_symm_apply]
 have hB':P*(bH A K*Pᵀ)=bH A' K':=by rw[←aIb,hB]
 simp only[Matrix.mulVec_mulVec,aIb,hB']
lemma mU(g:Ku n M){v:M→ℝ}
  (hv:bY (n:=n) v) (c:M) (z:aA n)
  (hz:z∈(aBy (aA n) c).target) :
  let e:=aBy (aA n) c
  let b:=aD n
  ∑ i,aCp ℝ (λw=>aP g c w*b.repr (eU g v c w) i) z (b i) =
   aP g c z*((bD g v (e.symm z))^2-aO g v (e.symm z)/2):=by
 let e:=aBy (aA n) c
 let b:=aD n
 let f:=λw=>v (e.symm w)
 let A:=λw=>aE (g.metric c w)
 let K:=λw=>aE (aV f w)
 let C:=λw=>fC (A w) (K w)
 let d (j:Fin n×Fin 2):=λw=>aCp ℝ f w (b j)
 let S:=aE (aCp ℝ (aCp ℝ f) z)
 let k:ℝ:=n.factorial
 let ρ:=aJu (A z).det
 have hGnear:∀ᶠ w in nhds z,aAf ℝ ∞ (g.metric c) w:=
  aGk (e.open_target.mem_nhds hz) λw hw =>
   (g.smooth c).contDiffAt (e.open_target.mem_nhds hw)
 have hfnear:∀ᶠ w in nhds z,aAf ℝ ∞ f w:=
  aGk (e.open_target.mem_nhds hz) λw hw =>
   (hv.2 c).contDiffAt (e.open_target.mem_nhds hw)
 have hf:=hfnear.self_of_nhds
 have hHnear:∀ᶠ w in nhds z,aAf ℝ ∞ (aV f) w:=
  hfnear.mono λ_ hw=>fO hw
 have hAp:=aN (g.symmetric c z hz) (g.positive c z hz)
 have hC (i j:Fin n×Fin 2):aAm ℝ (λw=>C w i j) z:=by
  have hA:=bQ hGnear.self_of_nhds
  have hK:=bQ hHnear.self_of_nhds
  have hC:aAf ℝ ∞ C z:=((aW hA).sqrt hAp.det_pos.ne').smul
   (iB hA hK hAp.det_pos.ne')
  exact (bJ hC i j).differentiableAt (by simp)
 have hdf:aAm ℝ (aCp ℝ f) z:=
  (show aAf ℝ ∞ (aCp ℝ f) z from hf.fderiv_right (by simp)).differentiableAt (by simp)
 have hd (j:Fin n×Fin 2):aAm ℝ (d j) z:=
  (aFs ℝ ℝ (b j)).differentiableAt.comp z hdf
 have hdv (i j:Fin n×Fin 2):aCp ℝ (d j) z (b i)=S i j:=by
  let L:=aFs ℝ ℝ (b j)
  change aCp ℝ (L∘ aCp ℝ f) z (b i)=_
  rw[aCq _ L.differentiableAt hdf,L.fderiv]
  rfl
 have hform (i:Fin n×Fin 2) :
   (λw=>aP g c w*b.repr (eU g v c w) i) =
    λw=>k*∑ j,C w i j*d j w:=by
  funext w
  change (k*aJu (A w).det) *
   b.equivFun (b.equivFun.symm ((bH (A w) (K w)).mulVec (λj=>d j w))) i=_
  rw[b.equivFun.apply_symm_apply]
  simp only[C,fC,bH,aIk,aEv,aI8,aCm,mul_assoc,aGr]
 have hcalc (i:Fin n×Fin 2) :
   aCp ℝ (λw=>k*∑ j,C w i j*d j w) z (b i) =
    k*∑ j,(d j z*aCp ℝ (λw=>C w i j) z (b i)+C z i j*S i j):=by
  have hprod (j:Fin n×Fin 2):aAm ℝ (λw=>C w i j*d j w) z:=
   (hC i j).mul (hd j)
  rw[aCs (aGd (u:=aH4) λj _=>hprod j) k,
   aCv (λj _=>hprod j)]
  simp only[aG3,aEv,aG4]
  congr 1
  apply aGw rfl
  intro j _
  rw[aCu (hC i j) (hd j)]
  simp only[aFr,aG3,aEv,aBq]
  rw[hdv]
 have hzero (j:Fin n×Fin 2):∑ i,aCp ℝ (λw=>C w i j) z (b i)=0:=
  kO
   (hGnear.mono λ_ h=>h.of_le (WithTop.coe_le_coe.mpr (aDx:(2:ℕ∞)≤ ⊤)))
   (hHnear.mono λ_ h=>h.of_le (WithTop.coe_le_coe.mpr (aDx:(2:ℕ∞)≤ ⊤)))
   (aGk (e.open_target.mem_nhds hz) λw hw=>g.symmetric c w hw)
   (hfnear.mono λ_ h u v=>by rw[cQ h,cQ h,kP h])
   (aGk (e.open_target.mem_nhds hz) λw hw=>g.hermitian c w hw)
   (hfnear.mono λ_ h u v=>by rw[cQ h,cQ h,kQ h])
   hAp.det_pos (g.closed c z hz) (nB hf hfnear) j
 have hsumzero :
   ∑ i,∑ j,d j z*aCp ℝ (λw=>C w i j) z (b i)=0:=by
  rw[aGv]
  exact aGy λj _=>by rw[←aGr,hzero,mul_zero]
 have hS (i j:Fin n×Fin 2):S i j=S j i:=
  hf.isSymmSndFDerivAt (by
   rw[aE1]
   exact WithTop.coe_le_coe.mpr aDx) (b i) (b j)
 have hsumtrace:∑ i,∑ j,C z i j*S i j=ρ*(bH (A z) (K z)*S).trace:=by
  change ∑ i,∑ j,(ρ*bH (A z) (K z) i j)*S i j=_
  simp only[mul_assoc,←aGr,aIn,aI6,aIa]
  congr 1
  refine aGw rfl λi _=>aGw rfl λj _=>?_
  rw[hS i j]
 have hK:K z=aH f z:=bE hf
 have hl:=dG g hv c (e.symm z) (e.map_target hz)
 change bD g v (e.symm z) =
  -((A (e (e.symm z)))⁻¹*aH f (e (e.symm z))).trace/2 at hl
 rw[e.right_inv hz] at hl
 have hN:=gV g hv c (e.symm z) (e.map_target hz)
 change aO g v (e.symm z) =
  bT (A (e (e.symm z))) (aY f (e (e.symm z))) at hN
 rw[e.right_inv hz,←cJ] at hN
 change ∑ i,aCp ℝ (λw=>aP g c w*b.repr (eU g v c w) i) z (b i)=_
 simp_rw[hform,hcalc]
 rw[←aGr]
 simp_rw[aGt]
 rw[hsumzero,aFc,hsumtrace,hK,oI (g.symmetric c z hz) (g.positive c z hz) (g.hermitian c z hz) hf,hl,hN]
 change k*(ρ*_)=k*ρ*_
 ring
lemma nX(g:Ku n M)[aB1 g.aB]
  {v:M→ℝ} (hv:bY (n:=n) v) :
  (∫ x,aO g v x ∂g.aB)/2 =
   ∫ x,(bD g v x)^2 ∂g.aB:=by
 have hL:=(cG g hv).pow 2
 have hH:=(jS g hv).div_const 2
 have hI:=dN g (hL.sub hH)
  (eU g v) (mS g hv)
  (mT g hv) (bW g)
  (λc z hz=>mU g hv c z hz)
 change (∫ x,(bD g v x)^2-aO g v x/2 ∂g.aB)=0 at hI
 rw[aDg (f:=λx=>(bD g v x)^2)
  (hL.integrable_of_hasCompactSupport (aHf _))
  (hH.integrable_of_hasCompactSupport (aHf _)),
  integral_div,aF2] at hI
 exact hI.symm
end HessianIntegral
end ChartIntegration
section HessianAnalytic
variable {n:ℕ}{M:Type*}[aBi M][aAa M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
end HessianAnalytic
end OMA.aI
section
open ProbabilityTheory
namespace OMA.aI
open OMA.aF
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def aT(v:M→ℝ):Prop:=
 ∀ c,aAg ℝ ∞ (v∘ (aBy (aA n) c).symm) (aBy (aA n) c).target
lemma aT.continuous{v:M→ℝ}(hv:aT (n:=n) v):aAh v:=
 gG (λc=>(hv c).continuousOn)
  (λc x hx=>(aC0 v ((aBy (aA n) c).left_inv hx)).symm)
lemma aT.test_or_const[aAd M]{v:M→ℝ}(hv:aT (n:=n) v) :
  bY (n:=n) v∨∃ a:ℝ,v=λ_=>a:=by
 by_cases h:∃ x,bV (n:=n) v x≠0
 ·exact Or.inl ⟨⟨λc=>(hv c).of_le (by simp),h⟩,hv⟩
 push Not at h
 have hloc:IsLocallyConstant v:=by
  rw[IsLocallyConstant.iff_eventually_eq]
  intro c
  let e:=aBy (aA n) c
  have hc:c∈e.source:=aE0 (H:=aA n) c
  have hz:=e.map_source hc
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp e.open_target (e c) hz
  have hzc:e c∈aJ5 (e c) r:=aJ7 hr
  let f:=v∘ e.symm
  have hd (z:aA n) (hz':z∈aJ5 (e c) r) :
    aAm ℝ f z:=
   ((hv c).contDiffAt (e.open_target.mem_nhds (hball hz'))).differentiableAt (by simp)
  have hzero (z:aA n) (hz':z∈aJ5 (e c) r):fderiv ℝ f z=0:=by
   have hh:=cX (f:=v) (λc=>(hv c).of_le (by simp))
    c (e.symm z) (e.map_target (hball hz'))
   change aCp ℝ f (e (e.symm z))=_ at hh
   rw[e.right_inv (hball hz'),h,ContinuousLinearMap.zero_comp] at hh
   exact hh
  have hf:EqOn f (λ_=>f (e c)) (aJ5 (e c) r):=by
   apply Metric.isOpen_ball.eqOn_of_fderiv_eq (convex_ball _ _).isPreconnected
    (λz hz=>(hd z hz).differentiableWithinAt) (differentiableOn_const _)
   ·intro z hz'
    rw[hzero z hz',aCr]
   ·exact hzc
   ·rfl
  filter_upwards[e.open_source.mem_nhds hc,(e.continuousAt hc).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)] with x hx hx'
  have hh:=hf hx'
  change v (e.symm (e x))=v (e.symm (e c)) at hh
  rwa[e.left_inv hx,e.left_inv hc] at hh
 let x₀:M:=Classical.choice (inferInstance:Nonempty M)
 exact Or.inr ⟨v x₀,funext λx=>hloc.apply_eq_of_isPreconnected isPreconnected_univ
  (mem_univ x) (mem_univ x₀)⟩
variable (n M) in
def aC:Submodule ℝ (M→ℝ) where
 carrier:={v | aT (n:=n) v}
 zero_mem':=λ_=>aC4
 add_mem' hf hg:=λc=>(hf c).add (hg c)
 smul_mem' r _ hf:=λc=>(hf c).const_smul r
def dZ(g:Ku n M)(v:M→ℝ)(c:M)(z:aA n):ℝ:=
  let e:=aBy (aA n) c
  let b:=aD n
  let f:=v∘ e.symm
  Neg.neg (∑ i,∑ j,((aE (g.metric c z))⁻¹) i j*aCp ℝ (λw=>aCp ℝ f w (b j)) z (b i))
lemma jW(g:Ku n M){v:M→ℝ}
  (hv:bY (n:=n) v) (c:M) (z:aA n)
  (hz:z∈(aBy (aA n) c).target) :
  bD g v ((aBy (aA n) c).symm z)=dZ g v c z:=by
 let e:=aBy (aA n) c
 let b:=aD n
 let f:=v∘ e.symm
 have he:=dG g hv c (e.symm z) (e.map_target hz)
 change _=-((aE (g.metric c (e (e.symm z))))⁻¹*aH f (e (e.symm z))).trace/2 at he
 have hf:aAf ℝ ∞ f z:=(hv.2 c).contDiffAt (e.open_target.mem_nhds hz)
 rw[e.right_inv hz,fZ (g.symmetric c z hz) (g.positive c z hz) (g.hermitian c z hz) hf] at he
 rw[he,show ∀ a:ℝ,-(2*a)/2=-a from λa=>by ring]
 simp only[dZ,aIn,aI6,aIa]
 congr 1
 refine aGw rfl λi _=>aGw rfl λj _=>?_
 congr 1
 let V:=aFs ℝ ℝ (b j)
 have hdf:aAf ℝ ∞ (aCp ℝ f) z:=hf.fderiv_right (by simp)
 have hd:aAm ℝ (aCp ℝ f) z:=hdf.differentiableAt (by simp)
 have hh:=(V.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
 change aCp ℝ (aCp ℝ f) z (b j) (b i) =
  aCp ℝ (λw=>aCp ℝ f w (b j)) z (b i)
 rw[hf.isSymmSndFDerivAt (by
  rw[aE1]
  exact WithTop.coe_le_coe.mpr aDx) (b j) (b i)]
 exact (aGc hh (b i)).symm
def aJ(g:Ku n M)(v:M→ℝ)(x:M):ℝ:=
 dZ g v x ((aBy (aA n) x) x)
lemma iS(g:Ku n M){v:M→ℝ}(hv:bY (n:=n) v) :
  aJ g v=bD g v:=by
 funext x
 let e:=aBy (aA n) x
 have hx:x∈e.source:=aE0 (H:=aA n) x
 have h:=jW g hv x (e x) (e.map_source hx)
 rw[e.left_inv hx] at h
 exact h.symm
lemma eH(g:Ku n M)(a:ℝ)(c:M)(z:aA n):dZ g (λ_=>a) c z=0:=by simp[dZ,aHb]
lemma tR[aAd M](g:Ku n M){v:M→ℝ}
  (hv:aT (n:=n) v) (c:M) (z:aA n)
  (hz:z∈(aBy (aA n) c).target) :
  aJ g v ((aBy (aA n) c).symm z)=dZ g v c z:=by
 rcases hv.test_or_const with hv | ⟨a,rfl⟩
 ·rw[iS g hv,jW g hv c z hz]
 ·simp[aJ,eH]
lemma aQ[aAd M](g:Ku n M){v:M→ℝ}(hv:aT (n:=n) v):aAh (aJ g v):=by
 rcases hv.test_or_const with hv | ⟨a,rfl⟩
 ·rw[iS g hv]
  exact cG g hv
 ·rw[show aJ g (λ_=>a)=λ_=>0 from funext λx=>eH g a x _]
  exact aCa
lemma uQ(g:Ku n M){u v:M→ℝ}
  (hu:aT (n:=n) u) (hv:aT (n:=n) v) (c:M)
  (z:aA n) (hz:z∈(aBy (aA n) c).target) :
  dZ g (u+v) c z=dZ g u c z+dZ g v c z:=by
 let e:=aBy (aA n) c
 let b:=aD n
 let f:=u∘ e.symm
 let k:=v∘ e.symm
 have hd (j:Fin n×Fin 2) :
   aCp ℝ (λw=>aCp ℝ ((u+v)∘ e.symm) w (b j)) z =
    aCp ℝ (λw=>aCp ℝ f w (b j)) z+aCp ℝ (λw=>aCp ℝ k w (b j)) z:=by
  have he:(λw=>aCp ℝ ((u+v)∘ e.symm) w (b j)) =ᶠ[nhds z]
    (λw=>aCp ℝ f w (b j)+aCp ℝ k w (b j)):=by
   filter_upwards[e.open_target.mem_nhds hz] with w hw
   have hf:=((hu c).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
   have hk:=((hv c).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
   change aCp ℝ (λx=>f x+k x) w (b j)=_
   rw[aCt hf hk,aFr]
  have hD {a:aA n→ℝ} (ha:aAf ℝ ∞ a z) :
    aAm ℝ (λw=>aCp ℝ a w (b j)) z:=by
   have hh:aAf ℝ ∞ (aCp ℝ a) z:=ha.fderiv_right (by simp)
   exact (aFs ℝ ℝ (b j)).differentiableAt.comp z (hh.differentiableAt (by simp))
  rw[he.fderiv_eq,aCt (hD ((hu c).contDiffAt (e.open_target.mem_nhds hz))) (hD ((hv c).contDiffAt (e.open_target.mem_nhds hz)))]
 simp only[dZ,e,b,f,k,hd,aFr,mul_add,aGt,neg_add]
lemma tS(g:Ku n M){v:M→ℝ}
  (hv:aT (n:=n) v) (a:ℝ) (c:M)
  (z:aA n) (hz:z∈(aBy (aA n) c).target) :
  dZ g (a•v) c z=a*dZ g v c z:=by
 let e:=aBy (aA n) c
 let b:=aD n
 let f:=v∘ e.symm
 have hd (j:Fin n×Fin 2) :
   aCp ℝ (λw=>aCp ℝ ((a•v)∘ e.symm) w (b j)) z =
    a•aCp ℝ (λw=>aCp ℝ f w (b j)) z:=by
  have he:(λw=>aCp ℝ ((a•v)∘ e.symm) w (b j)) =ᶠ[nhds z]
    (λw=>a*aCp ℝ f w (b j)):=by
   filter_upwards[e.open_target.mem_nhds hz] with w hw
   have hf:=((hv c).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
   change aCp ℝ (λx=>a*f x) w (b j)=_
   rw[aCs hf,aG3,aEv]
  have hf:aAf ℝ ∞ f z:=(hv c).contDiffAt (e.open_target.mem_nhds hz)
  have hD:aAm ℝ (λw=>aCp ℝ f w (b j)) z:=by
   have hh:aAf ℝ ∞ (aCp ℝ f) z:=hf.fderiv_right (by simp)
   exact (aFs ℝ ℝ (b j)).differentiableAt.comp z (hh.differentiableAt (by simp))
  rw[he.fderiv_eq,aCs hD]
 simp only[dZ,e,b,f,hd,aG3,aEv,aGr,mul_neg]
 congr 1
 refine aGw rfl λi _=>aGw rfl λj _=>?_
 ring
def gJ(g:Ku n M) :
  aC n M →ₗ[ℝ] (M→ℝ) where
 toFun v:=aJ g v
 map_add' u v:=funext λx=>uQ g u.2 v.2 x _
  ((aBy _ x).map_source (aE0 (H:=aA n) x))
 map_smul' a v:=funext λx=>tS g v.2 a x _
  ((aBy _ x).map_source (aE0 (H:=aA n) x))
end OMA.aI
end
section
open ProbabilityTheory
namespace OMA.aI
open OMA.aF
section GreenMixed
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def gK(g:Ku n M)(w v:M→ℝ)(x:M):ℝ:=
 bV w x (bL g v x ((aBy (aA n) x) x))
lemma kS(g:Ku n M){w v:M→ℝ}
  (hw:fU (n:=n) w) (hv:bY (n:=n) v)
  (c x:M) (hx:x∈(aBy (aA n) c).source) :
  let e:=aBy (aA n) c
  gK g w v x =
   aCp ℝ (λz=>w (e.symm z)) (e x) (bL g v c (e x)):=by
 dsimp only
 rw[cX hw.1 c x hx,aFv,gI g hv c x hx]
 rfl
lemma oJ(g:Ku n M){w v:M→ℝ}
  (hw:fU (n:=n) w) (hv:bY (n:=n) v) :
  aAh (gK g w v):=by
 let F (c:M) (z:aA n):=
  aCp ℝ (λw'=>w ((aBy (aA n) c).symm w')) z (bL g v c z)
 apply gG (F:=F)
 ·intro c
  have hh:aAj (aCp ℝ (λz=>w ((aBy (aA n) c).symm z)))
    (aBy (aA n) c).target:=by
   exact (hw.1 c).continuousOn_fderiv_of_isOpen (aBy (aA n) c).open_target aDw
  exact hh.clm_apply (dU g hv c).continuousOn
 ·exact kS g hw hv
lemma iT(g:Ku n M)[aB1 g.aB]
  {w v:M→ℝ} (hw:fU (n:=n) w) (hv:bY (n:=n) v) (m:ℝ) :
  (∫ x,gK g w v x ∂g.aB) =
   ∫ x,(w x-m)*bD g v x ∂g.aB:=by
 let F:=λx=>gK g w v x-(w x-m)*bD g v x
 let U (c:M) (z:aA n):=(w ((aBy (aA n) c).symm z)-m)•bL g v c z
 have hE:=oJ g hw hv
 have hL:aAh (λx=>(w x-m)*bD g v x):=
  ((mF hw).sub aCa).mul (cG g hv)
 have hU (c:M):aAg ℝ 1 (U c) (aBy (aA n) c).target:=
  ((hw.1 c).sub aC4).smul (dU g hv c)
 have ht (c x:M) (hx:x∈(aBy (aA n) c).source) :
   let e:=aBy (aA n) c
   let e':=aBy (aA n) x
   aCp ℝ (λz=>e' (e.symm z)) (e x) (U c (e x))=U x (e' x):=by
  intro e e'
  change _=(w (e'.symm (e' x))-m)•bL g v x (e' x)
  rw[e'.left_inv (aE0 (H:=aA n) x)]
  have h:=gI g hv c x hx
  change aCp ℝ (λz=>e' (e.symm z)) (e x)
   ((w (e.symm (e x))-m)•bL g v c (e x))=_
  rw[e.left_inv hx,map_smul,h]
 have hdiv (c:M) (z:aA n) (hz:z∈(aBy (aA n) c).target) :
   let e:=aBy (aA n) c
   let b:=aD n
   ∑ i,aCp ℝ (λw=>aP g c w*b.repr (U c w) i) z (b i) =
    aP g c z*F (e.symm z):=by
  let e:=aBy (aA n) c
  let b:=aD n
  let W:=aP g c
  let f:=λz=>w (e.symm z)
  let p:=λw=>f w-m
  let Q (i:Fin n×Fin 2):=λw=>W w*b.repr (bL g v c w) i
  have hform (i:Fin n×Fin 2) :
    (λw=>W w*b.repr (U c w) i)=λw=>p w*Q i w:=by
   funext w
   simp only[U,p,f,Q,map_smul,Finsupp.smul_apply,aEv]
   ring
  have hp:=(((hw.1 c).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt aEk).sub_const m
  have hd (i:Fin n×Fin 2) :
    aCp ℝ (λw=>p w*Q i w) z (b i) =
     Q i z*aCp ℝ f z (b i)+p z*aCp ℝ (Q i) z (b i):=by
   let L:=(b.coord i).toContinuousLinearMap
   have hQ:aAg ℝ 1 (Q i) e.target:=
    (bW g c).mul (L.contDiff.comp_contDiffOn (dU g hv c))
   rw[aCu hp ((hQ.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt aEk),show aCp ℝ p z=aCp ℝ f z from by rw[fderiv_fun_sub (((hw.1 c).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt aEk) (aCg m),aCr,aF4]]
   simp only[aFr,aG3,aEv,aBq,p,f,e]
  have hsum:∑ i,Q i z*aCp ℝ f z (b i) =
    W z*aCp ℝ f z (bL g v c z):=by
   simp only[Q,mul_assoc,←aGr]
   congr 1
   calc
    _=aCp ℝ f z (∑ i,b.repr (bL g v c z) i•b i):=by simp only[aDy,map_smul,aEv]
    _=_:=by rw[b.sum_repr]
  change ∑ i,aCp ℝ (λw=>W w*b.repr (U c w) i) z (b i)=_
  simp_rw[hform,hd,aGt,←aGr]
  rw[hsum,show (∑ i,aCp ℝ (Q i) z (b i))=W z*(-bD g v (e.symm z)) from jV g hv c z hz]
  have hg:=kS g hw hv c (e.symm z) (e.map_target hz)
  change gK g w v (e.symm z)=aCp ℝ f (e (e.symm z)) (bL g v c (e (e.symm z))) at hg
  rw[e.right_inv hz] at hg
  rw[←hg]
  dsimp only[p,f,F]
  change W z*_+_=W z*_
  ring
 have hI:=dN g (hE.sub hL) U hU ht (bW g) hdiv
 change (∫ x,F x ∂g.aB)=0 at hI
 rw[aDg (hE.integrable_of_hasCompactSupport (aHf _)) (hL.integrable_of_hasCompactSupport (aHf _)),aF2] at hI
 exact hI
end GreenMixed
end OMA.aI
end
section
namespace OMA.aI
lemma kD{D H:Type*}[aA7 D][aBb H](T:D →+ H){q:ℝ}(hq₀:0≤ q)(hq:q< 1)(h:∀ y,∃ x,‖y-T x‖≤ q*‖y‖):aAl T:=by
 intro y
 rw[aJ8]
 intro ε hε
 have ha (n:ℕ):∃ x,‖y-T x‖≤ q^n*‖y‖:=by
  induction n with
  | zero=>exact ⟨0,by simp⟩
  | succ n ih =>
   obtain ⟨x,hx⟩:=ih
   obtain ⟨z,hz⟩:=h (y-T x)
   refine ⟨x+z,?_⟩
   rw[map_add,←sub_sub,pow_succ']
   exact hz.trans (by rw[mul_assoc];exact aE6 hx hq₀)
 have hlim:aBh (λn:ℕ=>q^n*‖y‖) aBw (𝓝 0):=by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq).mul_const ‖y‖
 obtain ⟨n,hn⟩:=((tendsto_order.1 hlim).2 ε hε).exists
 obtain ⟨x,hx⟩:=ha n
 exact ⟨T x,⟨x,rfl⟩,by rw[aCh];exact hx.trans_lt hn⟩
end OMA.aI
end
section
namespace OMA.aI
variable {X ι:Type*}[aB8 X](μ:aB9 X)
lemma rZ(S:aAr ι)(a b:ι→ℝ)(ha:∑ i∈S,(a i)^2=1):(∑ i∈S,a i*b i)^2≤ ∑ i∈S,(b i)^2:=by simpa only[ha,one_mul] using Finset.sum_mul_sq_le_sq_mul_sq S a b
lemma iF{f k:X→ℝ}(hf:aBa f 2 μ)(hk:aBa k 2 μ):⟪hf.toLp f,hk.toLp k⟫_ℝ=∫ x,f x*k x ∂μ:=by
 rw[MeasureTheory.L2.inner_def]
 apply aDa
 filter_upwards[hf.coeFn_toLp,hk.coeFn_toLp] with x hx hy
 simp[hx,hy,Real.inner_apply,aE4]
lemma kB{f:X→ℝ}(hf:aBa f 2 μ):‖hf.toLp f‖^2=∫ x,(f x)^2 ∂μ:=by
 rw[pow_two,←real_inner_self_eq_norm_mul_norm,iF]
 simp only[pow_two]
lemma jD{f:X→ℝ}(hf:aBa f 2 μ):aAx (λx=>f x^2) μ:=by
 rw[←memLp_one_iff_integrable]
 simpa[aJp,Real.rpow_two] using hf.norm_rpow (by norm_num) (by simp)
end OMA.aI
end
section
open Matrix
namespace OMA.aI
open OMA.aF
section Partition
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M]
lemma kT(U:M→ Set M)(ho:∀ i,aB3 (U i))(hU:∀ i,i∈U i):∃ (S:aAr M) (χ:M→ M→ℝ),(∀ i,aF9 (χ i)⊆U i)∧(∀ i c:M,aAg ℝ ∞ (λz=>χ i ((aBy (aA n) c).symm z)) (aBy (aA n) c).target)∧(∀ x,∑ i∈S,χ i x^2=1):=by
 classical
 let I:=𝓘(ℝ,aA n)
 letI:aB2 I ∞ M:=gB
 obtain ⟨ρ,hρ⟩:=SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U ho
  (λx _=>mem_iUnion_of_mem x (hU x))
 let active:={i:M | (aHe (ρ i)).Nonempty}
 have hfin:active.Finite:=ρ.locallyFinite'.finite_nonempty_of_compact
 let S:=hfin.toFinset
 have hsum (x:M):∑ i∈S,ρ i x=1:=by
  rw[←aCw]
  ·exact ρ.sum_eq_one (mem_univ x)
  ·intro i hi
   exact hfin.mem_toFinset.mpr ⟨x,hi⟩
 let Q (x:M):ℝ:=∑ i∈S,ρ i x^2
 have hQ (x:M):0< Q x:=by
  have hex:∃ i∈S,ρ i x≠0:=by
   by_contra! h
   have hz:=aGy h
   rw[hsum] at hz
   exact aEk hz
  obtain ⟨i,hi,hn⟩:=hex
  exact (sq_pos_of_ne_zero hn).trans_le (aGs (λj _=>aEz (ρ j x)) hi)
 let χ (i x:M):=ρ i x/aJu (Q x)
 refine ⟨S,χ,?_,?_,?_⟩
 ·intro i
  apply (closure_mono ?_).trans (hρ i)
  intro x hx
  change χ i x≠0 at hx
  change ρ i x≠0
  exact λh=>hx (by simp[χ,h])
 ·intro i c
  let e:=aBy (aA n) c
  have hsm (j:M):aAg ℝ ∞ (λz=>ρ j (e.symm z)) e.target:=
   (((ρ j).contMDiff).comp_contMDiffOn (aC5 (I:=I) (x:=c))).contDiffOn
  have hq:aAg ℝ ∞ (λz=>Q (e.symm z)) e.target:=
   ContDiffOn.sum (λj _=>(hsm j).pow 2)
  exact (hsm i).div (hq.sqrt (λz _=>(hQ (e.symm z)).ne'))
   (λz _=>(Real.sqrt_pos.2 (hQ (e.symm z))).ne')
 ·intro x
  simp only[χ,div_pow,←Finset.sum_div,aJt (hQ x).le]
  exact div_self (hQ x).ne'
end Partition
section Ellipticity
variable {ι:Type*}[aAs ι][aAk ι]
lemma oZ(A:aB6 ι ι ℝ)(hA:A.PosDef):∃ κ:ℝ,0< κ∧∀ r:ι→ℝ,κ^2*∑ i,(r i)^2≤ r ⬝ᵥ A.mulVec r:=by
 classical
 let sphere:=Metric.sphere (0:ι→ℝ) 1
 let Q (r:ι→ℝ):ℝ:=r ⬝ᵥ A.mulVec r
 have hQ:aAh Q:=by
  unfold Q aCm aI8
  fun_prop
 by_cases hs:sphere.Nonempty
 ·obtain ⟨r₀,hr₀,hmin⟩:=(isCompact_sphere (0:ι→ℝ) 1).exists_isMinOn hs hQ.continuousOn
  have hr₀n:‖r₀‖=1:=by simpa[sphere,Metric.mem_sphere,aCh] using hr₀
  have hpos:0< Q r₀:=hA.dotProduct_mulVec_pos (by
   intro h
   simp[h] at hr₀n)
  let d:ℝ:=max 1 (aH5 ι)
  have hd:0< d:=zero_lt_one.trans_le (aDt _ _)
  let κ:=aJu (Q r₀/d)
  refine ⟨κ,Real.sqrt_pos.2 (div_pos hpos hd),?_⟩
  intro r
  by_cases hr:r=0
  ·simp[hr]
  have hrn:0< ‖r‖:=norm_pos_iff.mpr hr
  let u:ι→ℝ:=‖r‖⁻¹•r
  have hu:u∈sphere:=by
   change dist u 0=1
   rw[dist_zero_right,aEh,aJp,aBn (inv_pos.mpr hrn),aDi hrn.ne']
  have hmin':Q r₀≤ Q u:=hmin hu
  have hscale:Q u=(‖r‖^2)⁻¹*Q r:=by
   simp[Q,u,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,aEv,inv_pow]
   ring
  rw[hscale,←aCi,aDs (aF0 hrn)] at hmin'
  have hsum:(∑ i,(r i)^2)≤ d*‖r‖^2:=by
   calc
    _≤ ∑ _:ι,‖r‖^2:=by
     apply aH0
     intro i _
     have h:=(sq_le_sq₀ (aBm (r i)) (aEg r)).2
      (by simpa only[aJp] using aEe r i)
     simpa only[aEy] using h
    _=(aH5 ι:ℝ)*‖r‖^2:=by simp
    _≤ _:=aE7 (aDu _ _) (aEz _)
  change κ^2*(∑ i,(r i)^2)≤ Q r
  rw[aJt (div_nonneg hpos.le hd.le)]
  calc
   _≤ (Q r₀/d)*(d*‖r‖^2):=aE6 hsum (div_nonneg hpos.le hd.le)
   _=Q r₀*‖r‖^2:=by field_simp
   _≤ _:=hmin'
 ·refine ⟨1,zero_lt_one,λr=>?_⟩
  have hr:r=0:=by
   by_contra hh
   have hrn:0< ‖r‖:=norm_pos_iff.mpr hh
   refine hs ⟨‖r‖⁻¹•r,?_⟩
   change dist (‖r‖⁻¹•r) 0=1
   rw[dist_zero_right,aEh,aJp,aBn (inv_pos.mpr hrn),aDi hrn.ne']
  simp[hr]
end Ellipticity
end OMA.aI
end
section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OMA.aI
open OMA.aF
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def dH(g:Ku n M)(c:M)(z:aA n) :
  aB6 (Fin n×Fin 2) (Fin n×Fin 2) ℝ:=(aE (g.metric c z))⁻¹
lemma fP(g:Ku n M)(c:M){z:aA n}(hz:z∈(aBy (aA n) c).target):0< aP g c z:=
 mul_pos (by exact_mod_cast Nat.factorial_pos n)
  (Real.sqrt_pos.2 (aN (g.symmetric c z hz) (g.positive c z hz)).det_pos)
lemma fQ(g:Ku n M)(c:M):aAj (dH g c) (aBy (aA n) c).target:=by
 let e:=aBy (aA n) c
 intro z hz
 have hG:=(g.smooth c).contDiffAt (e.open_target.mem_nhds hz)
 have hdet:=(aN (g.symmetric c z hz) (g.positive c z hz)).det_pos
 exact ((bK (bQ hG) hdet.ne').continuousAt).continuousWithinAt
lemma jK(g:Ku n M)(c:M)(δ:ℝ)(hδ:0< δ) :
  ∃ (κ:ℝ) (U:Set M),0< κ∧aB3 U∧c∈U ∧
   U⊆(aBy (aA n) c).source ∧
   (∀ r:Fin n×Fin 2→ℝ,κ^2*∑ i,(r i)^2≤ r ⬝ᵥ (dH g c ((aBy (aA n) c) c)).mulVec r) ∧
   ∀ x∈U,let e:=aBy (aA n) c
    aP g c (e c)/2< aP g c (e x) ∧
    aP g c (e x)< 2*aP g c (e c) ∧
    ∀ i j,|dH g c (e x) i j-dH g c (e c) i j|< δ*κ^2:=by
 let e:=aBy (aA n) c
 let A:=dH g c
 let W:=aP g c
 have hc:c∈e.source:=aE0 (H:=aA n) c
 have hz:=e.map_source hc
 have hA:(A (e c)).PosDef:=
  (aN (g.symmetric c _ hz) (g.positive c _ hz)).inv
 obtain ⟨κ,hκ,hell⟩:=oZ _ hA
 have hWc:=fP g c hz
 have hW:aAi W (e c):=
  (bW g c).continuousOn.continuousAt (e.open_target.mem_nhds hz)
 have hA':aAi A (e c):=
  (fQ g c).continuousAt (e.open_target.mem_nhds hz)
 have hp:∀ᶠ z in 𝓝 (e c),W (e c)/2< W z∧W z< 2*W (e c):=by
  have hs:Ioo (W (e c)/2) (2*W (e c))∈𝓝 (W (e c)):=
   isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩
  exact hW.preimage_mem_nhds hs
 have hdiff (i j:Fin n×Fin 2) :
   ∀ᶠ z in 𝓝 (e c),|A z i j-A (e c) i j|< δ*κ^2:=by
  have hh:aAi (λz=>A z i j-A (e c) i j) (e c):=
   ((continuous_id.matrix_elem i j).continuousAt.comp hA').sub aC6
  have hval:|A (e c) i j-A (e c) i j|< δ*κ^2:=by simpa using mul_pos hδ (aF0 hκ)
  exact hh.abs.eventually_lt aC6 hval
 have hforall:∀ᶠ z in 𝓝 (e c),∀ i j,|A z i j-A (e c) i j|< δ*κ^2:=
  Filter.eventually_all.mpr λi=>Filter.eventually_all.mpr (hdiff i)
 have hm:=(e.continuousAt hc).eventually (hp.and hforall)
 have hev:=hm.and (show ∀ᶠ x in 𝓝 c,x∈e.source from e.open_source.mem_nhds hc)
 obtain ⟨U,hUsub,hUopen,hcU⟩:=mem_nhds_iff.mp hev
 refine ⟨κ,U,hκ,hUopen,hcU,λx hx=>(hUsub hx).2,hell,?_⟩
 intro x hx
 exact ⟨(hUsub hx).1.1.1,(hUsub hx).1.1.2,(hUsub hx).1.2⟩
end OMA.aI
end
section
namespace OMA.aI
open OMA.aF
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def eO(n:ℕ):aA n ≃L[ℝ] aAo ℝ (Fin n×Fin 2):=
 ((aD n).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm).toContinuousLinearEquiv
lemma nC(n:ℕ):∃ c:ℝ≥0,0< c∧aIw (eO n) volume=c•(volume:Measure (aAo ℝ (Fin n×Fin 2))):=by
 let L:=eO n
 let μ:=aIw L (volume:aB9 (aA n))
 let ν:aB9 (aAo ℝ (Fin n×Fin 2)):=volume
 haveI:μ.IsAddHaarMeasure:=L.isAddHaarMeasure_map volume
 exact ⟨Measure.addHaarScalarFactor μ ν,Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ..,Measure.isAddLeftInvariant_eq_smul μ ν⟩
lemma jL(c:M){χ f:M→ℝ}(hχ:aAh χ)(hf:aAh f)
  (h:aF9 χ⊆(aBy (aA n) c).source) :
  let e:=aBy (aA n) c
  aAh (e.target.indicator (λz=>χ (e.symm z)*f (e.symm z))) ∧
   aAt (e.target.indicator (λz=>χ (e.symm z)*f (e.symm z))) ∧
   aF9 (e.target.indicator (λz=>χ (e.symm z)*f (e.symm z)))⊆e '' aF9 χ:=by
 let e:=aBy (aA n) c
 let G:=e.target.indicator (λz=>χ (e.symm z)*f (e.symm z))
 let K:=e '' aF9 χ
 have hK:aAz K:=(aDl χ).isCompact.image_of_continuousOn (e.continuousOn.mono h)
 have hKt:K⊆e.target:=by
  rintro _ ⟨x,hx,rfl⟩
  exact e.map_source (h hx)
 have hsupport:aHe G⊆K:=by
  intro z hz
  have hz':z∈e.target:=by
   by_contra hz'
   exact hz (indicator_of_notMem hz' _)
  have hv:χ (e.symm z)≠0:=λhh=>hz (by simp[G,indicator_of_mem hz',hh])
  exact ⟨e.symm z,aF6 _ hv,e.right_inv hz'⟩
 have hts:=closure_minimal hsupport hK.isClosed
 refine ⟨continuous_iff_continuousAt.mpr λz=>?_,hK.of_isClosed_subset (aDl _) hts,hts⟩
 by_cases hz:z∈e.target
 ·have hf':ContinuousAt (λw=>χ (e.symm w)*f (e.symm w)) z:=
   ((hχ.mul hf).continuousAt.comp (e.symm.continuousAt hz))
  apply hf'.congr_of_eventuallyEq
  filter_upwards[e.open_target.mem_nhds hz] with w hw
  exact indicator_of_mem hw _
 ·apply continuousAt_const.congr_of_eventuallyEq (f:=λ_:aA n=>(0:ℝ))
  filter_upwards[hK.isClosed.isOpen_compl.mem_nhds (show z∈Kᶜ from λhk=>hz (hKt hk))] with w hw
  by_contra hG
  exact hw (hsupport hG)
end OMA.aI
end
section
open scoped SchwartzMap FourierTransform LineDeriv
namespace OMA.aI
section Flat
variable {E ι:Type*}[aBb E][aAw ℝ E][aAq ℝ E][aB8 E][aA8 E][aAs ι]
def eA(s:ℝ)(A:ι→ ι→ℝ)(b:ι→ E)(u:𝓢(E,ℂ)):𝓢(E,ℂ):=
 (s:ℂ)•u-∑ i,∑ j,(A i j:ℂ)•∂_{b i} (∂_{b j} u)
def dY(s:ℝ)(A:ι→ ι→ℝ)(b:ι→ E)(x:E):ℝ:=
 s+∑ i,∑ j,A i j*((2*aJr)*⟪x,b i⟫_ℝ)*((2*aJr)*⟪x,b j⟫_ℝ)
lemma mL(u:𝓢(E,ℂ))(v x:E):(𝓕 (∂_{v} u)) x=(((2*aJr)*⟪x,v⟫_ℝ:ℝ):ℂ)*aFh*(𝓕 u) x:=by
 rw[SchwartzMap.fourier_lineDerivOp_eq]
 have h:(inner ℝ · v).HasTemperateGrowth:=((innerSL ℝ).flip v).hasTemperateGrowth
 simp[h,mul_assoc,mul_left_comm]
lemma oD(s:ℝ)(A:ι→ ι→ℝ)(b:ι→ E)(u:𝓢(E,ℂ))(x:E):(𝓕 (eA s A b u)) x=(dY s A b x:ℂ)*(𝓕 u) x:=by
 simp only[eA,sub_eq_add_neg,FourierTransform.fourier_add,FourierTransform.fourier_neg,FourierTransform.fourier_sum,FourierTransform.fourier_smul,SchwartzMap.add_apply,SchwartzMap.neg_apply,aK4,aK3,aEv,mL,dY,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul]
 simp only[add_mul,aH1,sub_eq_add_neg]
 congr 1
 rw[←Finset.sum_neg_distrib]
 apply aGw rfl
 intro i _
 rw[←Finset.sum_neg_distrib]
 apply aGw rfl
 intro j _
 calc
  _=-(aFh*aFh)*((A i j:ℂ)*(↑(2*aJr)*↑⟪x,b i⟫_ℝ)*(↑(2*aJr)*↑⟪x,b j⟫_ℝ)*(𝓕 u) x):=by push_cast;ring
  _=_:=by simp[aFi,mul_assoc]
lemma sV(s:ℝ)(A:ι→ ι→ℝ)(b:ι→ E):aAe ℝ ∞ (dY s A b):=by
 apply contDiff_const.add
 apply ContDiff.sum
 intro i _
 apply ContDiff.sum
 intro j _
 have hh (k:ι):aAe ℝ ∞ (λx=>⟪x,b k⟫_ℝ):=
  ((innerSL ℝ).flip (b k)).contDiff
 exact (contDiff_const.mul (contDiff_const.mul (hh i))).mul (contDiff_const.mul (hh j))
lemma uR(s:ℝ)(A:ι→ ι→ℝ)(b:ι→ E)(hs:∀ x,dY s A b x≠0):aAl (λu:𝓢(E,ℂ)=>(eA s A b u).toLp 2 volume):=by
 intro f
 rw[aJ8]
 intro ε hε
 let F:=Lp.fourierTransformₗᵢ E ℂ
 obtain ⟨ψ,hψc,hψs,hψa⟩:=MemLp.exist_eLpNorm_sub_le (by simp:(2:ℝ≥0∞)≠⊤)
  (by norm_num:(1:ℝ≥0∞)≤ 2) (Lp.memLp (F f)) (aCy hε)
 let H:𝓢(E,ℂ):=hψc.toSchwartzMap hψs
 let U:E→ℂ:=λx=>(dY s A b x:ℂ)⁻¹*ψ x
 have hUc:aAt U:=hψc.mul_left
 have hUs:aAe ℝ ∞ U:=
  (Complex.ofRealCLM.contDiff.comp (sV s A b)).inv (λx=>by change (dY s A b x:ℂ)≠0;exact_mod_cast hs x)
   |>.mul hψs
 let v:=hUc.toSchwartzMap hUs
 let u:𝓢(E,ℂ):=𝓕⁻ v
 have hu:𝓕 u=v:=FourierTransform.fourier_fourierInv_eq v
 have hP:𝓕 (eA s A b u)=H:=by
  ext x
  rw[oD,hu]
  change (dY s A b x:ℂ)*((dY s A b x:ℂ)⁻¹*ψ x)=ψ x
  have hn:(dY s A b x:ℂ)≠0:=by exact_mod_cast hs x
  rw[←mul_assoc,mul_inv_cancel₀ hn,one_mul]
 refine ⟨_,⟨u,rfl⟩,?_⟩
 have hF:F ((eA s A b u).toLp 2 volume)=H.toLp 2 volume:=by
  change 𝓕 ((eA s A b u).toLp 2 volume)=H.toLp 2 volume
  rw[SchwartzMap.toLp_fourier_eq,hP]
 rw[←F.isometry.dist_eq,hF,Lp.dist_def]
 have hAE:((F f:Lp ℂ 2 (volume:aB9 E)):E→ℂ)-(H.toLp 2 volume:E→ℂ) =ᵐ[volume] ((F f:Lp ℂ 2 (volume:aB9 E)):E→ℂ)-ψ:=by
  filter_upwards[H.coeFn_toLp 2 volume] with x hx
  change _-(H.toLp 2 volume:E→ℂ) x=_-ψ x
  rw[hx]
  rfl
 rw[eLpNorm_congr_ae hAE]
 have hreal:=aGg aGf hψa
 rw[aGh (aCy hε).le] at hreal
 exact hreal.trans_lt (half_lt_self hε)
lemma iJ(s:ℝ)(A:ι→ ι→ℝ)(b:ι→ E)(u v:𝓢(E,ℂ))(C:ℝ)(h:∀ x,‖(𝓕 v) x‖≤ C*‖(𝓕 (eA s A b u)) x‖):‖v.toLp 2 volume‖≤ C*‖(eA s A b u).toLp 2 volume‖:=by
 rw[←aK1 v,←aK1 (eA s A b u)]
 apply aI1
 filter_upwards[(𝓕 v).coeFn_toLp 2 volume,(𝓕 (eA s A b u)).coeFn_toLp 2 volume] with x hx hy
 rw[hx,hy]
 exact h x
lemma pA(t κ:ℝ)(ht:0< t)(hκ:0< κ)(A:ι→ ι→ℝ)(b:ι→ E)(hEll:∀ r:ι→ℝ,κ^2*(∑ i,(r i)^2)≤ ∑ i,∑ j,A i j*r i*r j)(u:𝓢(E,ℂ)):‖u.toLp 2 volume‖≤ (t^2)⁻¹*‖(eA (t^2) A b u).toLp 2 volume‖∧(∀ i,‖(∂_{b i} u).toLp 2 volume‖≤ (t*κ)⁻¹*‖(eA (t^2) A b u).toLp 2 volume‖)∧∀ i j,‖(∂_{b i} (∂_{b j} u)).toLp 2 volume‖≤ (κ^2)⁻¹*‖(eA (t^2) A b u).toLp 2 volume‖:=by
 classical
 have hbound (x:E):t^2+κ^2*(∑ i,((2*aJr)*⟪x,b i⟫_ℝ)^2) ≤
   dY (t^2) A b x:=aBs (hEll (λi=>(2*aJr)*⟪x,b i⟫_ℝ)) _
 have hcoord (i:ι) (x:E):t^2+κ^2*((2*aJr)*⟪x,b i⟫_ℝ)^2 ≤
   dY (t^2) A b x:=by
  refine le_trans (aBs (aE6 ?_ (aEz κ)) _) (hbound x)
  exact aGs (λj _=>aEz ((2*aJr)*⟪x,b j⟫_ℝ)) (aGq i)
 have hsym (x:E):0< dY (t^2) A b x:=
  (by positivity:0< t^2+κ^2*(∑ i,((2*aJr)*⟪x,b i⟫_ℝ)^2))
   |>.trans_le (hbound x)
 have hsymbol (x:E):‖(𝓕 (eA (t^2) A b u)) x‖ =
   dY (t^2) A b x*‖(𝓕 u) x‖:=by
  rw[oD,aEf,aFk,aJp,aBn (hsym x)]
 have hd (f:𝓢(E,ℂ)) (i:ι) (x:E) :
   ‖(𝓕 (∂_{b i} f)) x‖=|(2*aJr)*⟪x,b i⟫_ℝ| * ‖(𝓕 f) x‖:=by
  rw[mL,aEf,aEf,Complex.norm_I,mul_one,aFk,aJp]
 refine ⟨?_,λi=>?_,λi j=>?_⟩
 ·apply iJ
  intro x
  rw[hsymbol,←mul_assoc]
  apply le_mul_of_one_le_left (aEg _)
  rw[←aCi,aDs (by positivity:0< t^2),one_mul]
  exact (aDr (by positivity)).trans (hbound x)
 ·apply iJ
  intro x
  rw[hsymbol,hd,←mul_assoc]
  apply aE7 ?_ (aEg _)
  rw[←aCi,aDs (mul_pos ht hκ)]
  have hh:=hcoord i x
  rw[←aEy ((2*aJr)*⟪x,b i⟫_ℝ)] at hh
  nlinarith[aEz (t-κ*|(2*aJr)*⟪x,b i⟫_ℝ|),aEa (aEa ht.le hκ.le) (aBm ((2*aJr)*⟪x,b i⟫_ℝ))]
 ·apply iJ
  intro x
  rw[hsymbol,hd,hd,←mul_assoc,←mul_assoc]
  apply aE7 ?_ (aEg _)
  rw[←aCi,aDs (by positivity:0< κ^2)]
  have hi:=hcoord i x
  have hj:=hcoord j x
  rw[←aEy ((2*aJr)*⟪x,b i⟫_ℝ)] at hi
  rw[←aEy ((2*aJr)*⟪x,b j⟫_ℝ)] at hj
  nlinarith[aEz t,aEa (aEz κ) (aEz (|(2*aJr)*⟪x,b i⟫_ℝ| - |(2*aJr)*⟪x,b j⟫_ℝ|))]
end Flat
end OMA.aI
end
section
namespace OMA.aI
variable {X Y F G:Type*}[aB8 X][aB8 Y][aBb F][aBb G]
def l2Size(μ:aB9 X)(f:X→ F):ℝ:=
 (eLpNorm f 2 μ).toReal
lemma fS(μ:aB9 X)(f:X→ F):0≤ l2Size μ f:=
 ENNReal.toReal_nonneg
lemma bR{μ:aB9 X}{f:X→ F}(hf:aBa f 2 μ):‖hf.toLp f‖=l2Size μ f:=by rw[Lp.norm_def,l2Size,eLpNorm_congr_ae hf.coeFn_toLp]
lemma qA{μ:aB9 X}{f:X→ F}{g:X→ G}(hg:aBa g 2 μ)(h:∀ᵐ x ∂μ,‖f x‖≤ ‖g x‖):l2Size μ f≤ l2Size μ g:=
 aGg hg.eLpNorm_ne_top (eLpNorm_mono_ae h)
lemma uS{μ:aB9 X}{f:X→ F}{g:X→ G}{a:ℝ}(ha:0≤ a)(hg:aBa g 2 μ)(h:∀ᵐ x ∂μ,‖f x‖≤ a*‖g x‖):l2Size μ f≤ a*l2Size μ g:=by
 have h':=eLpNorm_le_mul_eLpNorm_of_ae_le_mul h (p:=(2:ℝ≥0∞))
 have ht:=aGg (ENNReal.mul_ne_top aGf hg.eLpNorm_ne_top) h'
 simpa[l2Size,ENNReal.toReal_mul,aGh ha] using ht
lemma iG{μ:aB9 X}{f g:X→ F}(hf:aBa f 2 μ)(hg:aBa g 2 μ):l2Size μ (f+g)≤ l2Size μ f+l2Size μ g:=by
 rw[←bR (hf.add hg),←bR hf,←bR hg,MemLp.toLp_add]
 exact aEd _ _
lemma wJ{μ:aB9 X}{f g:X→ F}(hf:aBa f 2 μ)(hg:aBa g 2 μ):l2Size μ (f-g)≤ l2Size μ f+l2Size μ g:=by
 rw[←bR (hf.sub hg),←bR hf,←bR hg,aJ4]
 exact aEi _ _
lemma xX{μ:aB9 X}{f g:X→ F}(hf:aBa f 2 μ)(hg:aBa g 2 μ):l2Size μ (f-g)=dist (hf.toLp f) (hg.toLp g):=by rw[←bR (hf.sub hg),aJ4,aCh]
lemma oK{ι:Type*}{μ:aB9 X}(S:aAr ι)(f:ι→ X→ F)(h:∀ i∈S,aBa (f i) 2 μ):l2Size μ (∑ i∈S,f i)≤ ∑ i∈S,l2Size μ (f i):=by
 classical
 induction S using aGp with
 | empty=>simp[l2Size]
 | @insert i S hi ih =>
  rw[aGz hi,aGz hi]
  have hr:∀ j∈S,aBa (f j) 2 μ:=λj hj=>h j (Finset.mem_insert_of_mem hj)
  exact (iG (h i (Finset.mem_insert_self _ _)) (aDz _ hr)).trans
   (aBs (ih hr) _)
lemma jN(μ:aB9 X)(f:X→ F)(a:ℝ)(ha:0≤ a):l2Size (aGe a•μ) f=aJu a*l2Size μ f:=by
 rw[l2Size,eLpNorm_smul_measure_of_ne_top (by norm_num)]
 change ((aGe a)^((1/2:ℝ≥0∞).toReal)*eLpNorm f 2 μ).toReal=_
 rw[ENNReal.toReal_mul,ENNReal.ofReal_rpow_of_nonneg ha (by positivity),
  aGh (by positivity)]
 congr 1
 norm_num [Real.sqrt_eq_rpow]
lemma pB{μ ν:aB9 X}{f:X→ F}{a:ℝ}(ha:0≤ a)(hμ:μ≤ aGe a•ν)(hf:aBa f 2 ν):l2Size μ f≤ aJu a*l2Size ν f:=by
 rw[←jN _ _ _ ha]
 exact aGg (hf.smul_measure aGf).eLpNorm_ne_top
  (eLpNorm_mono_measure f hμ)
lemma vK{μ:aB9 X}{e:X→ Y}{f:Y→ F}(he:aA5 e μ)(hf:aA6 f (aIw e μ)):l2Size (aIw e μ) f=l2Size μ (f∘ e):=by
 rw[l2Size,eLpNorm_map_measure hf he]
 rfl
lemma oU{μ:aB9 X}{U:Set X}(hU:aB7 U){f:X→ F}:l2Size μ (U.indicator f)=l2Size (μ.restrict U) f:=by rw[l2Size,l2Size,eLpNorm_indicator_eq_eLpNorm_restrict hU]
lemma nA{μ:aB9 X}{f:X→ℝ}(hf:aBa f 2 μ):l2Size μ f^2=∫ x,f x^2 ∂μ:=by rw[←bR hf,kB]
lemma aR[aBi X][aAa X][aA8 X]{μ:aB9 X}[aB1 μ]{f:X→ F}(hf:aAh f):aBa f 2 μ:=
 hf.memLp_of_hasCompactSupport (aHf _)
end OMA.aI
end
section
open scoped SchwartzMap LineDeriv
namespace OMA.aI
open OMA.aF
section FlatReal
variable {E ι:Type*}[aBb E][aAw ℝ E][aAq ℝ E][aB8 E][aA8 E][aAs ι]
def cZ{D:Type*}[aBb D][aBc ℝ D](s:ℝ)(A:ι→ ι→ℝ)(b:ι→ D)(u:𝓢(D,ℝ)):𝓢(D,ℝ):=
 s•u-∑ i,∑ j,A i j•∂_{b i} (∂_{b j} u)
lemma fD(u:𝓢(E,ℂ))(v:E):∂_{v} (u.postcompCLM aFl)=(∂_{v} u).postcompCLM aFl:=by
 ext x
 rw[aJz,aK2,aJz]
 have h:=(Complex.reCLM.hasFDerivAt.comp x (u.hasFDerivAt x)).fderiv
 exact aGc h v
lemma vL(s:ℝ)(A:ι→ ι→ℝ)(b:ι→ E)(u:𝓢(E,ℂ)):cZ s A b (u.postcompCLM aFl)=(eA s A b u).postcompCLM aFl:=by
 ext x
 simp only[cZ,eA,fD,SchwartzMap.sub_apply,aK3,aK4,aK2,aEv,Complex.reCLM_apply,Complex.sub_re,Complex.re_sum,Complex.re_ofReal_mul]
lemma vM(t κ:ℝ)(ht:0< t)(A:ι→ ι→ℝ)(b:ι→ E)(hEll:∀ r:ι→ℝ,κ^2*(∑ i,(r i)^2)≤ ∑ i,∑ j,A i j*r i*r j)(x:E):0< dY (t^2) A b x:=by
 unfold dY
 have h:=hEll (λi=>(2*aJr)*⟪x,b i⟫_ℝ)
 have hnonneg:0≤ κ^2*(∑ i,((2*aJr)*⟪x,b i⟫_ℝ)^2):=by positivity
 exact add_pos_of_pos_of_nonneg (aF0 ht) (hnonneg.trans h)
lemma yU(t κ η:ℝ)(ht:0< t)(hκ:0< κ)(hη:0< η)(A:ι→ ι→ℝ)(b:ι→ E)(hEll:∀ r:ι→ℝ,κ^2*(∑ i,(r i)^2)≤ ∑ i,∑ j,A i j*r i*r j){f:E→ℝ}(hf:aAh f)(hfc:aAt f):∃ u:𝓢(E,ℝ),l2Size volume (f-(cZ (t^2) A b u:E→ℝ))≤ η*l2Size volume f∧l2Size volume u≤ (t^2)⁻¹*((1+η)*l2Size volume f)∧(∀ i,l2Size volume (⇑(∂_{b i} u:𝓢(E,ℝ)))≤ (t*κ)⁻¹*((1+η)*l2Size volume f))∧∀ i j,l2Size volume (⇑(∂_{b i} (∂_{b j} u):𝓢(E,ℝ)))≤ (κ^2)⁻¹*((1+η)*l2Size volume f):=by
 let e:E→ℂ:=λx=>(f x:ℂ)
 have he:aBa e 2 volume:=
  (Complex.continuous_ofReal.comp hf).memLp_of_hasCompactSupport
   (hfc.comp_left Complex.ofReal_zero)
 have hEn:l2Size volume e=l2Size volume f:=by
  unfold l2Size
  rw[eLpNorm_congr_norm_ae (g:=f) (.of_forall λx=>aFk _)]
 by_cases hzero:l2Size volume f=0
 ·exact ⟨0,by simp[cZ,hzero,show l2Size (volume:aB9 E) (0:E→ℝ)=0 by simp[l2Size]]⟩
 have hε:=mul_pos hη (lt_of_le_of_ne (fS volume f) (Ne.symm hzero))
 have hd:=uR (t^2) A b (λx=>(vM t κ ht A b hEll x).ne')
 obtain ⟨_,⟨v,rfl⟩,hd⟩:=Metric.mem_closure_iff.mp (hd (he.toLp e)) _ hε
 let P:=eA (t^2) A b v
 have hp:aBa (P:E→ℂ) 2 volume:=P.memLp _ _
 have hdiff:l2Size volume (e-(P:E→ℂ))≤ η*l2Size volume f:=by
  rw[xX he hp]
  exact hd.le
 have hbound:l2Size volume P≤ (1+η)*l2Size volume f:=by
  have hadd:=iG (he.sub hp) he
  have hneg:l2Size volume (λx=>-P x)=l2Size volume P:=by
   unfold l2Size
   rw[eLpNorm_congr_norm_ae (g:=(P:E→ℂ)) (.of_forall λx=>norm_neg _)]
  have heq:(λx=>-P x)=(e-(P:E→ℂ))-e:=by ext x;simp
  rw[←hneg,heq]
  calc
   _≤ l2Size volume (e-(P:E→ℂ))+l2Size volume e:=wJ (he.sub hp) he
   _≤ _:=by rw[hEn];linarith
 have hlp (p:𝓢(E,ℂ)):‖p.toLp 2 volume‖=l2Size volume p:=
  bR (p.memLp _ _)
 obtain ⟨h₀,h₁,h₂⟩:=pA t κ ht hκ A b hEll v
 simp only[hlp] at h₀ h₁ h₂
 have hre (p:𝓢(E,ℂ)):l2Size volume (p.postcompCLM aFl)≤ l2Size volume p:=
  qA (p.memLp _ _) (.of_forall λx=>Complex.abs_re_le_norm (p x))
 refine ⟨v.postcompCLM aFl,?_,(hre v).trans (h₀.trans ?_),?_,?_⟩
 ·rw[vL]
  apply le_trans (qA (he.sub hp) (.of_forall λx=>?_)) hdiff
  change ‖f x-(P x).re‖≤ ‖(f x:ℂ)-P x‖
  exact Complex.abs_re_le_norm ((f x:ℂ)-P x)
 ·exact aE6 hbound (by positivity)
 ·intro i
  rw[fD]
  exact (hre _).trans ((h₁ i).trans (aE6 hbound (by positivity)))
 ·intro i j
  rw[fD,fD]
  exact (hre _).trans ((h₂ i j).trans (aE6 hbound (by positivity)))
end FlatReal
section ChartFlat
variable {n:ℕ}
lemma pR{a:NNReal}(h:aIw (eO n) volume=a•(volume:Measure (aAo ℝ (Fin n×Fin 2))))(f:(aAo ℝ (Fin n×Fin 2))→ℝ)(hf:aAh f):l2Size (volume:Measure (aA n)) (f∘ eO n)=aJu (a:ℝ)*l2Size volume f:=by
 rw[←vK (eO n).continuous.measurable.aemeasurable hf.aestronglyMeasurable,h]
 change l2Size ((a:ℝ≥0∞)•volume) f=_
 rw[←ENNReal.ofReal_coe_nnreal,jN _ _ _ a.coe_nonneg]
lemma pC{D Y:Type*}[aBb D][aBc ℝ D][aBb Y][aBc ℝ Y]{ι:Type*}[aAs ι](k:D ≃L[ℝ] Y)(s:ℝ)(A:ι→ ι→ℝ)(b:ι→ D)(u:𝓢(Y,ℝ)):cZ s A b (aJy ℝ k u)=aJy ℝ k (cZ s A (λi=>k (b i)) u):=by simp only[cZ,aK0,map_sub,aDy,map_smul]
set_option maxHeartbeats 900000 in
lemma uT (t κ η:ℝ) (ht:0< t) (hκ:0< κ) (hη:0< η)
  (A:(Fin n×Fin 2)→(Fin n×Fin 2)→ℝ) (b:(Fin n×Fin 2)→(aA n))
  (hEll:∀ r:(Fin n×Fin 2)→ℝ,κ^2*(∑ i,(r i)^2)≤ ∑ i,∑ j,A i j*r i*r j)
  {f:(aA n)→ℝ} (hf:aAh f) (hfc:aAt f) :
  ∃ u:𝓢((aA n),ℝ),
   l2Size volume (f-(cZ (t^2) A b u:(aA n)→ℝ))≤ η*l2Size volume f ∧
   l2Size volume u≤ (t^2)⁻¹*((1+η)*l2Size volume f) ∧
   (∀ i,l2Size volume (⇑(∂_{b i} u:𝓢((aA n),ℝ)))≤ (t*κ)⁻¹*((1+η)*l2Size volume f)) ∧
   ∀ i j,l2Size volume (⇑(∂_{b i} (∂_{b j} u):𝓢((aA n),ℝ)))≤ (κ^2)⁻¹*((1+η)*l2Size volume f):=by
 obtain ⟨a,_,ha⟩:=nC n
 let e:=eO n
 let F₀:(aAo ℝ (Fin n×Fin 2))→ℝ:=f∘ e.symm
 have hf₀:aAh F₀:=hf.comp e.symm.continuous
 have hfc₀:aAt F₀:=hfc.comp_homeomorph e.symm.toHomeomorph
 obtain ⟨v,hv,h₀,h₁,h₂⟩:=yU t κ η ht hκ hη A (λi=>e (b i)) hEll hf₀ hfc₀
 let C:𝓢((aAo ℝ (Fin n×Fin 2)),ℝ) →L[ℝ] 𝓢((aA n),ℝ):=aJy ℝ e
 let k:=aJu (a:ℝ)
 have hs (g:(aAo ℝ (Fin n×Fin 2))→ℝ) (hg:aAh g) :
   l2Size (volume:aB9 (aA n)) (g∘ e)=k*l2Size volume g:=
  pR ha g hg
 have hsf:l2Size volume f=k*l2Size volume F₀:=by
  have heq:F₀∘ e=f:=by ext x;simp[F₀]
  simpa only[heq] using hs F₀ hf₀
 have hC (g:𝓢((aAo ℝ (Fin n×Fin 2)),ℝ)):l2Size volume (C g)=k*l2Size volume g:=hs g g.continuous
 refine ⟨C v,?_,?_,?_,?_⟩
 ·have heq:f-(cZ (t^2) A b (C v):(aA n)→ℝ) =
    (F₀-(cZ (t^2) A (λi=>e (b i)) v:(aAo ℝ (Fin n×Fin 2))→ℝ))∘ e:=by
   change f-(cZ (t^2) A b (aJy ℝ e v):(aA n)→ℝ)=_
   rw[pC]
   ext x
   simp[F₀,aJy]
  rw[heq,hs _ (hf₀.sub (cZ _ _ _ _).continuous),hsf]
  calc
   _≤ k*(η*l2Size volume F₀):=aE6 hv (aJv _)
   _=_:=by ring
 ·rw[hC,hsf]
  calc
   _≤ k*((t^2)⁻¹*((1+η)*l2Size volume F₀)):=
    aE6 h₀ (aJv _)
   _=_:=by ring
 ·intro i
  change l2Size volume (⇑(∂_{b i} (aJy ℝ e v):𝓢((aA n),ℝ)))≤ _
  rw[aK0,hC,hsf]
  calc
   _≤ k*((t*κ)⁻¹*((1+η)*l2Size volume F₀)):=
    aE6 (h₁ i) (aJv _)
   _=_:=by ring
 ·intro i j
  change l2Size volume (⇑(∂_{b i} (∂_{b j} (aJy ℝ e v)):𝓢((aA n),ℝ)))≤ _
  rw[aK0,aK0,hC,hsf]
  calc
   _≤ k*((κ^2)⁻¹*((1+η)*l2Size volume F₀)):=
    aE6 (h₂ i j) (aJv _)
   _=_:=by ring
end ChartFlat
end OMA.aI
end
section
namespace OMA.aI
open OMA.aF
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def eB(c:M)(U:Set M)(f:(aA n)→ℝ):M→ℝ:=
 U.indicator (f∘ aBy (aA n) c)
def cN(c:M)(f:M→ℝ):(aA n)→ℝ:=
 (aBy (aA n) c).target.indicator (f∘ (aBy (aA n) c).symm)
lemma sA(g:Ku n M)(c:M){U:Set M}(hU:aB7 U)(hUs:U⊆(aBy (aA n) c).source):aIw (aBy (aA n) c) (g.aB.restrict U)=(volume.restrict ((aBy (aA n) c) '' U)).withDensity (cL g c):=by
 let e:=aBy (aA n) c
 let V:=e '' U
 have hV:aB7 V:=iH c hU hUs
 have hVe:V⊆e.target:=by rintro _ ⟨x,hx,rfl⟩;exact e.map_source (hUs hx)
 have he:aA5 e (g.aB.restrict e.source):=
  e.continuousOn.aemeasurable e.open_source.measurableSet
 have h:=g.topWedge_in_chart c
 change aIw e (g.aB.restrict e.source) =
  (volume.restrict e.target).withDensity (cL g c) at h
 replace h:=aC0 (λμ:aB9 (aA n)=>μ.restrict V) h
 rw[Measure.restrict_map_of_aemeasurable he hV,Measure.restrict_restrict' e.open_source.measurableSet,show e ⁻¹' V∩e.source=U from iO e hUs,restrict_withDensity hV,aJ1 hV,inter_eq_left.mpr hVe] at h
 exact h
lemma eV(g:Ku n M)(c:M){U:Set M}{d D:ℝ}
  (hU:aB7 U) (hUs:U⊆(aBy (aA n) c).source)
  (hd:∀ x∈U,d≤ aP g c (aBy (aA n) c x))
  (hD:∀ x∈U,aP g c (aBy (aA n) c x)≤ D) :
  let e:=aBy (aA n) c
  let V:=e '' U
  aGe d•volume.restrict V≤ aIw e (g.aB.restrict U) ∧
   aIw e (g.aB.restrict U)≤ aGe D•volume.restrict V:=by
 let e:=aBy (aA n) c
 let V:=e '' U
 change _≤ aIw e (g.aB.restrict U)∧aIw e (g.aB.restrict U)≤ _
 rw[sA g c hU hUs,←withDensity_const,←withDensity_const]
 have hV:aB7 V:=iH c hU hUs
 constructor<;>apply withDensity_mono<;>filter_upwards[aBv hV] with z hz
 ·obtain ⟨x,hx,rfl⟩:=hz
  exact ENNReal.ofReal_le_ofReal (hd x hx)
 ·obtain ⟨x,hx,rfl⟩:=hz
  exact ENNReal.ofReal_le_ofReal (hD x hx)
lemma qB(g:Ku n M)(c:M){U:Set M}{f:(aA n)→ℝ}(hU:aB7 U)(hUs:U⊆(aBy (aA n) c).source)(hf:aAh f):l2Size g.aB (eB c U f)=l2Size (aIw (aBy (aA n) c) (g.aB.restrict U)) f:=by
 have he:aA5 (aBy (aA n) c) (g.aB.restrict U):=
  ((aBy (aA n) c).continuousOn.mono hUs).aemeasurable hU
 rw[eB,oU hU,vK he hf.aestronglyMeasurable]
lemma pM(g:Ku n M)(c:M){U:Set M}{D:ℝ}{f:(aA n)→ℝ}(hU:aB7 U)(hUs:U⊆(aBy (aA n) c).source)(hD₀:0≤ D)(hD:∀ x∈U,aP g c (aBy (aA n) c x)≤ D)(hf:aAh f)(hf₂:aBa f 2 volume):aBa (eB c U f) 2 g.aB∧l2Size g.aB (eB c U f)≤ aJu D*l2Size volume f:=by
 let e:=aBy (aA n) c
 let ν:=aIw e (g.aB.restrict U)
 have hv:=(eV g c hU hUs (d:=0) (λ_ _=>by unfold aP;positivity) hD).2
 have hle:ν≤ aGe D•volume:=
  hv.trans (by
   intro s
   rw[aJ2,aJ2]
   exact smul_le_smul_of_nonneg_left (Measure.restrict_le_self (s:=e '' U) (μ:=volume) s) bot_le)
 have he:aA5 e (g.aB.restrict U):=
  (e.continuousOn.mono hUs).aemeasurable hU
 refine ⟨(memLp_indicator_iff_restrict hU).mpr (((hf₂.smul_measure aGf).mono_measure hle).comp_of_map he),?_⟩
 rw[qB g c hU hUs hf]
 exact pB hD₀ hle hf₂
lemma iU(c:M){U:Set M}{χ f:M→ℝ}(hUs:U⊆(aBy (aA n) c).source)(hχU:aF9 χ⊆U)(hχ:aAh χ)(hf:aAh f):aAh (cN (n:=n) c (χ*f))∧aAt (cN (n:=n) c (χ*f)):=
 by
 obtain ⟨h₁,h₂,_⟩:=jL (n:=n) c hχ hf (hχU.trans hUs)
 exact ⟨h₁,h₂⟩
lemma uU(g:Ku n M)[aB1 g.aB](c:M){U:Set M}{d D:ℝ}{χ f:M→ℝ}(hU:aB7 U)(hUs:U⊆(aBy (aA n) c).source)(hd₀:0< d)(hd:∀ x∈U,d≤ aP g c (aBy (aA n) c x))(hD:∀ x∈U,aP g c (aBy (aA n) c x)≤ D)(hχU:aF9 χ⊆U)(hχ:aAh χ)(hf:aAh f):aJu d*l2Size volume (cN (n:=n) c (χ*f))≤ l2Size g.aB (χ*f):=by
 let e:=aBy (aA n) c
 let V:=e '' U
 let F:=cN (n:=n) c (χ*f)
 let ν:=aIw e (g.aB.restrict U)
 have hV:MeasurableSet V:=iH c hU hUs
 have hs:=jL (n:=n) c hχ hf (hχU.trans hUs)
 have hF:aAh F:=hs.1
 have hFV:V.indicator F=F:=by
  funext z
  by_cases hz:z∈V
  ·exact indicator_of_mem hz _
  ·rw[indicator_of_notMem hz]
   by_contra! hFz
   exact hz ((Set.image_mono hχU) (hs.2.2 (aF6 _ (Ne.symm hFz))))
 have hpull:eB c U F=χ*f:=by
  funext x
  by_cases hx:x∈U
  ·rw[eB,indicator_of_mem hx]
   change e.target.indicator (λz=>χ (e.symm z)*f (e.symm z)) (e x)=_
   rw[indicator_of_mem (e.map_source (hUs hx)),e.left_inv (hUs hx)]
   rfl
  ·rw[eB,indicator_of_notMem hx]
   have hzero:χ x=0:=by
    by_contra hh
    exact hx (hχU (aF6 _ hh))
   simp[hzero]
 letI:aB1 ν:=Measure.isFiniteMeasure_map _ _
 have hF₂:aBa F 2 ν:=hF.memLp_of_hasCompactSupport hs.2.1
 have hmeasure:aGe d•volume.restrict V≤ ν:=
  (eV g c hU hUs hd hD).1
 change aJu d*l2Size volume F≤ l2Size g.aB (χ*f)
 rw[←hpull,qB g c hU hUs hF]
 calc
  _=aJu d*l2Size (volume.restrict V) F:=by rw[←oU hV,hFV]
  _=l2Size (aGe d•volume.restrict V) F:=
   (jN _ _ _ hd₀.le).symm
  _≤ l2Size ν F:=aGg hF₂.eLpNorm_ne_top (eLpNorm_mono_measure F hmeasure)
lemma lH(c:M){χ:M→ℝ}{u:(aA n)→ℝ}
  (hχ:aT (n:=n) χ) (hu:aAe ℝ ∞ u)
  (hχs:aF9 χ⊆(aBy (aA n) c).source) :
  aT (n:=n) (λx=>χ x*u (aBy (aA n) c x)):=by
 let e:=aBy (aA n) c
 let I:=𝓘(ℝ,(aA n))
 letI:aB2 I ∞ M:=gB
 intro a z hz
 let d:=aBy (aA n) a
 have hf:=(hχ a).contDiffAt (d.open_target.mem_nhds hz)
 by_cases hzs:d.symm z∈e.source
 ·have he:ContMDiffAt I I ∞ e (d.symm z):=
   (contMDiffOn_chart (I:=I) (x:=c) (n:=∞)).contMDiffAt (e.open_source.mem_nhds hzs)
  have hd:ContMDiffAt I I ∞ d.symm z:=
   (aC5 (I:=I) (x:=a) (n:=∞)).contMDiffAt (d.open_target.mem_nhds hz)
  exact (hf.mul (hu.contDiffAt.comp z (he.comp z hd).contDiffAt)).contDiffWithinAt
 ·refine (aC2 (c:=(0:ℝ))).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  ·filter_upwards[((d.symm.continuousAt hz).eventually ((aDl χ).isOpen_compl.mem_nhds (show d.symm z∈(aF9 χ)ᶜ from λh=>hzs (hχs h)))).filter_mono aEc] with y hy
   have hzero:χ (d.symm y)=0:=by
    by_contra hh
    exact hy (aF6 _ hh)
   exact mul_eq_zero_of_left hzero _
  ·have hzero:χ (d.symm z)=0:=by
    by_contra hh
    exact hzs (hχs (aF6 _ hh))
   exact mul_eq_zero_of_left hzero _
end OMA.aI
end
section
namespace OMA.aI
variable {E:Type*}[aBb E][aBc ℝ E]
lemma jO{f g:E→ℝ}{x:E}(a:E)(hf:aAm ℝ f x)(hg:aAm ℝ g x):aCp ℝ (λz=>f z*g z) x a=f x*aCp ℝ g x a+g x*aCp ℝ f x a:=by
 change aCp ℝ (f*g) x a=_
 rw[fderiv_mul hf hg]
 rfl
lemma nY{f g:E→ℝ}{x:E}(a b:E)(hf:aAf ℝ ∞ f x)(hg:aAf ℝ ∞ g x):aCp ℝ (λz=>aCp ℝ (λy=>f y*g y) z b) x a=f x*aCp ℝ (λz=>aCp ℝ g z b) x a+g x*aCp ℝ (λz=>aCp ℝ f z b) x a+aCp ℝ f x a*aCp ℝ g x b+aCp ℝ g x a*aCp ℝ f x b:=by
 let df:=λz=>aCp ℝ f z b
 let dg:=λz=>aCp ℝ g z b
 have hf':aAf ℝ ∞ (aCp ℝ f) x:=hf.fderiv_right (by simp)
 have hg':aAf ℝ ∞ (aCp ℝ g) x:=hg.fderiv_right (by simp)
 have hdf:aAm ℝ df x:=
  ((aFs ℝ ℝ b).differentiableAt.comp x (hf'.differentiableAt (by simp)))
 have hdg:aAm ℝ dg x:=
  ((aFs ℝ ℝ b).differentiableAt.comp x (hg'.differentiableAt (by simp)))
 have heq:(λz=>aCp ℝ (λy=>f y*g y) z b) =ᶠ[𝓝 x]
   (λz=>f z*dg z+g z*df z):=by
  have hf1:=hf.of_le (by simp:(1:aBj ℕ∞)≤ (∞:aBj ℕ∞))
  have hg1:=hg.of_le (by simp:(1:aBj ℕ∞)≤ (∞:aBj ℕ∞))
  filter_upwards[hf1.eventually (by norm_num),hg1.eventually (by norm_num)] with z hfz hgz
  exact jO b (hfz.differentiableAt (by simp)) (hgz.differentiableAt (by simp))
 rw[heq.fderiv_eq]
 change aCp ℝ ((f*dg)+(g*df)) x a=_
 rw[fderiv_add ((hf.differentiableAt (by simp)).mul hdg)
  ((hg.differentiableAt (by simp)).mul hdf)]
 simp only[aFr]
 change aCp ℝ (λz=>f z*dg z) x a+aCp ℝ (λz=>g z*df z) x a=_
 rw[jO a (hf.differentiableAt (by simp)) hdg,
  jO a (hg.differentiableAt (by simp)) hdf]
 dsimp [df,dg]
 ring
end OMA.aI
end
section
open scoped SchwartzMap LineDeriv
namespace OMA.aI
open OMA.aF
section Operations
variable {E:Type*}[aBb E][aBc ℝ E]
def bS(b:E)(f:E→ℝ)(z:E):ℝ:=aCp ℝ f z b
lemma kU{b:E}{f:E→ℝ}(hf:aAe ℝ ∞ f):aAe ℝ ∞ (bS b f):=
 (aFs ℝ ℝ b).contDiff.comp (hf.fderiv_right (by simp))
lemma lR{direction:E}{f g:E→ℝ}{z:E}(h:f =ᶠ[𝓝 z] g):bS direction f =ᶠ[𝓝 z] bS direction g:=
 (h.fderiv (𝕜:=ℝ)).mono λ_ hy=>aGc hy direction
lemma xG{f g:E→ℝ}{z:E}(a b:E)(hf:aAf ℝ ∞ f z)(hg:aAf ℝ ∞ g z):bS a (bS b (f*g)) z=f z*bS a (bS b g) z+g z*bS a (bS b f) z+bS a f z*bS b g z+bS a g z*bS b f z:=
 nY a b hf hg
end Operations
section Manifold
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
lemma qC(g:Ku n M){v:M→ℝ}{x:M}(h:v =ᶠ[𝓝 x] 0):aJ g v x=0:=by
 let e:=aBy (aA n) x
 have hx:x∈e.source:=aE0 (H:=(aA n)) x
 have he:aAi e.symm (e x):=e.symm.continuousAt (e.map_source hx)
 have hc:(v∘ e.symm) =ᶠ[𝓝 (e x)] (0:(aA n)→ℝ):=by
  apply h.comp_tendsto
  change aBh e.symm (𝓝 (e x)) (𝓝 (e.symm (e x))) at he
  rwa[e.left_inv hx] at he
 have hh (i j:(Fin n×Fin 2)):bS ((aD n) i) (bS ((aD n) j) (v∘ e.symm)) (e x)=0:=by
  have h':=(lR (direction:=(aD n) i) (lR (direction:=(aD n) j) hc)).self_of_nhds
  have hzero:bS ((aD n) j) (0:(aA n)→ℝ)=0:=by
   funext z
   simp[bS,Pi.zero_def,fderiv_const]
  rw[hzero] at h'
  simpa[bS,Pi.zero_def,fderiv_const] using h'
 change -(∑ i,∑ j,dH g x (e x) i j*bS ((aD n) i) (bS ((aD n) j) (v∘ e.symm)) (e x))=0
 simp[hh]
lemma jE(c:M){χ:M→ℝ}
  (hχ:aT (n:=n) χ) (hχs:aF9 χ⊆(aBy (aA n) c).source) :
  aAe ℝ ∞ (cN (n:=n) c χ):=
 (jU c hχs (hχ c) (λ_ _ hz=>hz)).1
def bP(c:M)(K:Set M)(a:M→ℝ)(u:(aA n)→ℝ):M→ℝ:=
 λx=>a x*eB c K u x
lemma nD(g:Ku n M)(c:M){K:Set M}{D B:ℝ}{a:M→ℝ}{u:(aA n)→ℝ}(hK:aB7 K)(hKs:K⊆(aBy (aA n) c).source)(hD₀:0≤ D)(hD:∀ x∈K,aP g c (aBy (aA n) c x)≤ D)(hB₀:0≤ B)(hB:∀ x∈K,|a x|≤ B)(ha:aAj a K)(hu:aAh u)(hu₂:aBa u 2 volume):aBa (bP c K a u) 2 g.aB∧l2Size g.aB (bP c K a u)≤ aJu D*B*l2Size volume u:=by
 obtain ⟨hp,hp'⟩:=pM g c hK hKs hD₀ hD hu hu₂
 have has:aA6 (bP c K a u) g.aB:=by
  rw[show bP c K a u=K.indicator (a*(u∘ aBy (aA n) c)) from funext λx=>by by_cases hx:x∈K<;>simp[bP,eB,hx]]
  rw[aestronglyMeasurable_indicator_iff hK]
  exact (ha.mul (hu.comp_continuousOn ((aBy (aA n) c).continuousOn.mono hKs))).aestronglyMeasurable hK
 have hdom:∀ᵐ x ∂g.aB,‖bP c K a u x‖≤ B*‖eB c K u x‖:=by
  apply aGj
  intro x
  by_cases hx:x∈K
  ·rw[bP,aEf,aJp (a x)]
   exact aE7 (hB x hx) (aEg _)
  ·simp[bP,eB,hx]
 refine ⟨hp.of_le_mul has hdom,(uS hB₀ hp hdom).trans ?_⟩
 calc
  _≤ B*(aJu D*l2Size volume u):=aE6 hp' hB₀
  _=_:=by ring
set_option maxHeartbeats 1000000 in
lemma pD (g:Ku n M) (c:M) (s:ℝ)
  {χ f:M→ℝ} (hχ:aT (n:=n) χ)
  (hχs:aF9 χ⊆(aBy (aA n) c).source)
  (u:𝓢((aA n),ℝ)) :
  let K:=aF9 χ
  let e:=aBy (aA n) c
  let σ:=cN (n:=n) c χ
  let A:=λx=>dH g c (e x)
  let F:=cN (n:=n) c (χ*f)
  let P:=cZ s (A c) (aD n) u
  let R:=eB c K (F-(P:(aA n)→ℝ))+∑ i:(Fin n×Fin 2),∑ j:(Fin n×Fin 2),
   bP c K (λx=>A x i j-A c i j) (⇑(∂_{(aD n) i} (∂_{(aD n) j} u):𝓢((aA n),ℝ)))
  let Q:=∑ i:(Fin n×Fin 2),∑ j:(Fin n×Fin 2),
   (bP c K (λx=>A x i j*bS ((aD n) i) (bS ((aD n) j) σ) (e x)) u +
    bP c K (λx=>A x i j*bS ((aD n) i) σ (e x)) (⇑(∂_{(aD n) j} u:𝓢((aA n),ℝ))) +
    bP c K (λx=>A x i j*bS ((aD n) j) σ (e x)) (⇑(∂_{(aD n) i} u:𝓢((aA n),ℝ))))
  let w:=λx=>χ x*u (e x)
  ∀ x,χ x^2*f x-(aJ g w x+s*w x)=χ x*R x+Q x:=by
 intro K e σ A F P R Q w x
 have hw:aT (n:=n) w:=lH c hχ (u.smooth ⊤) hχs
 by_cases hx:x∈K
 ·have hxs:=hχs hx
  have hxz:=e.map_source hxs
  have heq:(w∘ e.symm) =ᶠ[𝓝 (e x)] (σ*(u:(aA n)→ℝ)):=by
   filter_upwards[e.open_target.mem_nhds hxz] with z hz
   change χ (e.symm z)*u (e (e.symm z))=e.target.indicator (χ∘ e.symm) z*u z
   rw[e.right_inv hz,indicator_of_mem hz]
   rfl
  have hL:=tR g hw c (e x) hxz
  rw[e.left_inv hxs] at hL
  have hσ:aAe ℝ ∞ σ:=jE c hχ hχs
  have hσx:σ (e x)=χ x:=by
   change e.target.indicator (χ∘ e.symm) (e x)=_
   rw[indicator_of_mem hxz]
   exact aC0 χ (e.left_inv hxs)
  have hF:F (e x)=χ x*f x:=by
   change e.target.indicator ((χ*f)∘ e.symm) (e x)=_
   rw[indicator_of_mem hxz]
   exact aC0 (χ*f) (e.left_inv hxs)
  let U (i:(Fin n×Fin 2)):=bS ((aD n) i) (u:(aA n)→ℝ) (e x)
  let V (i j:(Fin n×Fin 2)):=bS ((aD n) i) (bS ((aD n) j) (u:(aA n)→ℝ)) (e x)
  let C (i j:(Fin n×Fin 2)):=
   A x i j*bS ((aD n) i) (bS ((aD n) j) σ) (e x)*u (e x) +
   A x i j*bS ((aD n) i) σ (e x)*U j +
   A x i j*bS ((aD n) j) σ (e x)*U i
  have hd (i:(Fin n×Fin 2)) (v:𝓢((aA n),ℝ)) :
    (⇑(∂_{(aD n) i} v:𝓢((aA n),ℝ)))=bS ((aD n) i) (v:(aA n)→ℝ):=by
   funext z
   exact aJz ((aD n) i) v z
  have hd₂ (i j:(Fin n×Fin 2)):(∂_{(aD n) i} (∂_{(aD n) j} u):𝓢((aA n),ℝ)) (e x)=V i j:=by
   change (⇑(∂_{(aD n) i} (∂_{(aD n) j} u):𝓢((aA n),ℝ))) (e x)=_
   rw[hd,hd]
  have hP:P (e x)=s*u (e x)-∑ i,∑ j,A c i j*V i j:=by
   change (cZ s (A c) (aD n) u) (e x)=_
   simp only[cZ,SchwartzMap.sub_apply,aK3,aK4,aEv,hd₂]
  have hR:R x=χ x*f x-s*u (e x)+∑ i,∑ j,A x i j*V i j:=by
   change ((eB c K (F-(P:(aA n)→ℝ)))+∑ i:(Fin n×Fin 2),∑ j:(Fin n×Fin 2),bP c K (λy=>A y i j-A c i j)
     (⇑(∂_{(aD n) i} (∂_{(aD n) j} u):𝓢((aA n),ℝ)))) x=_
   simp only[eB,bP,aJf,aGu,indicator_of_mem hx,aHa,Pi.sub_apply]
   change F (e x)-P (e x) +
    (∑ i:(Fin n×Fin 2),∑ j:(Fin n×Fin 2),(A x i j-A c i j)*(∂_{(aD n) i} (∂_{(aD n) j} u):𝓢((aA n),ℝ)) (e x))=_
   rw[hF,hP]
   simp only[hd₂,sub_mul,aH3]
   ring
  have hQ:Q x=∑ i,∑ j,C i j:=by
   dsimp only[Q,C]
   simp only[aGu,aJf,bP,eB,indicator_of_mem hx,aHa,hd,U]
   rfl
  have hprod (i j:(Fin n×Fin 2)) :
    A x i j*bS ((aD n) i) (bS ((aD n) j) (w∘ e.symm)) (e x) =
     χ x*(A x i j*V i j)+C i j:=by
   have h:=(lR (direction:=(aD n) i) (lR (direction:=(aD n) j) heq)).self_of_nhds
   rw[h]
   have hp:=xG ((aD n) i) ((aD n) j) hσ.contDiffAt (u.contDiffAt ⊤ (x:=e x))
   change bS ((aD n) i) (bS ((aD n) j) (σ*(u:(aA n)→ℝ))) (e x)=_ at hp
   rw[hp]
   change A x i j*(σ (e x)*V i j+u (e x)*bS ((aD n) i) (bS ((aD n) j) σ) (e x)+bS ((aD n) i) σ (e x)*U j+U i*bS ((aD n) j) σ (e x))=_
   rw[hσx]
   dsimp only[C]
   ring
  have hL':aJ g w x=-(χ x*(∑ i,∑ j,A x i j*V i j)+∑ i,∑ j,C i j):=by
   rw[hL]
   change -(∑ i:(Fin n×Fin 2),∑ j:(Fin n×Fin 2),A x i j*bS ((aD n) i) (bS ((aD n) j) (w∘ e.symm)) (e x))=_
   simp only[hprod,aGt,←aGr]
  rw[hL',hR,hQ]
  change χ x^2*f x-(_+s*(χ x*u (e x)))=_
  ring
 ·have hχx:χ x=0:=by
   by_contra h
   exact hx (aF6 _ h)
  have hzero:w =ᶠ[𝓝 x] 0:=by
   filter_upwards[(aDl χ).isOpen_compl.mem_nhds hx] with y hy
   have hh:χ y=0:=by
    by_contra hn
    exact hy (aF6 _ hn)
   simp[w,hh]
  rw[qC g hzero]
  simp[w,hχx,Q,bP,eB,hx]
end Manifold
end OMA.aI
end
section
open ProbabilityTheory
namespace OMA.aI
open OMA.aF
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def cF(μ:aB9 M)[aB1 μ] :
  aC n M →ₗ[ℝ] Lp ℝ 2 μ where
 toFun u:=(u.2.continuous.memLp_of_hasCompactSupport (aHf _)).toLp u
 map_add' u v:=((u.2.continuous.memLp_of_hasCompactSupport (aHf _)).toLp_add (v.2.continuous.memLp_of_hasCompactSupport (aHf _)))
 map_smul' a u:=aJ3 a
  (u.2.continuous.memLp_of_hasCompactSupport (aHf _))
def dA(g:Ku n M)[aB1 g.aB] :
  aC n M →ₗ[ℝ] Lp ℝ 2 g.aB where
 toFun u:=((aQ g u.2).memLp_of_hasCompactSupport (aHf _)).toLp (aJ g u)
 map_add' u v:=by
  have he:=(gJ g).map_add u v
  change aJ g ((u+v).1)=aJ g u+aJ g v at he
  let hu:=(aQ g u.2).memLp_of_hasCompactSupport
   (μ:=g.aB) (p:=2) (aHf _)
  let hv:=(aQ g v.2).memLp_of_hasCompactSupport
   (μ:=g.aB) (p:=2) (aHf _)
  exact (MemLp.toLp_congr _ (hu.add hv) (aGj (aC1 he))).trans
   (MemLp.toLp_add hu hv)
 map_smul' a u:=by
  have he:=(gJ g).map_smul a u
  change aJ g (a•u).1=a•aJ g u at he
  let hu:=(aQ g u.2).memLp_of_hasCompactSupport
   (μ:=g.aB) (p:=2) (aHf _)
  exact (MemLp.toLp_congr _ (hu.const_smul a) (aGj (aC1 he))).trans
   (aJ3 a hu)
lemma iK(g:Ku n M)[aB1 g.aB]
  {u:M→ℝ} (hu:aT (n:=n) u) :
  (∫ x,aJ g u x ∂g.aB)=0:=by
 rcases hu.test_or_const with hu | ⟨a,rfl⟩
 ·rw[iS g hu]
  have h₀:=iR g hu 0
  have h₁:=iR g hu 1
  simp only[aF4] at h₀
  simp only[sub_mul,one_mul] at h₁
  rw[aDg (f:=λx=>u x*bD g u x) (((mF hu.1).mul (cG g hu)).integrable_of_hasCompactSupport
   (aHf _)) ((cG g hu).integrable_of_hasCompactSupport (aHf _))] at h₁
  linarith
 ·simp[aJ,eH]
end OMA.aI
end
section
namespace OMA.aI
open OMA.aF
section Finite
variable {X ι:Type*}[aB8 X][aAs ι]
variable (μ:aB9 X)
lemma nZ(χ r:ι→ X→ℝ)(hχ:∀ x,∑ i,χ i x^2=1)(hr:∀ i,aBa (r i) 2 μ){a:ℝ}(ha:0≤ a){f:X→ℝ}(hf:aBa f 2 μ)(hχf:∀ i,aBa (χ i*f) 2 μ)(hrχf:∀ i,l2Size μ (r i)≤ a*l2Size μ (χ i*f))(hχr:aBa (∑ i,χ i*r i) 2 μ):l2Size μ (∑ i,χ i*r i)≤ a*l2Size μ f:=by
 have h₁:l2Size μ (∑ i,χ i*r i)^2≤ ∑ i,l2Size μ (r i)^2:=by
  simp_rw[nA hχr,nA (hr _)]
  rw[←aDc]
  ·apply aDd (jD μ hχr)
    (integrable_finsetSum _ λi _=>jD μ (hr i))
   intro x
   simp only[aGu,aJg]
   exact rZ aH4 (λi=>χ i x) (λi=>r i x) (hχ x)
  ·exact λi _=>jD μ (hr i)
 have h₂:∑ i,l2Size μ (χ i*f)^2=l2Size μ f^2:=by
  simp_rw[nA (hχf _),nA hf]
  rw[←aDc]
  ·apply aDa
   apply aGj
   intro x
   simp only[aGu,aJg,aEb,←aH1,hχ x,one_mul]
  ·exact λi _=>jD μ (hχf i)
 apply (sq_le_sq₀ (fS _ _) (aEa ha (fS _ _))).mp
 calc
  _≤ ∑ i,l2Size μ (r i)^2:=h₁
  _≤ ∑ i,(a*l2Size μ (χ i*f))^2:=
   aH0 λi _=>aEp (fS _ _) (hrχf i) 2
  _=_:=by simp only[aEb,←aGr,h₂]
lemma qD(χ:ι→ X→ℝ)(hχ:∀ x,∑ i,χ i x^2=1){f:X→ℝ}(hf:aBa f 2 μ)(i:ι):l2Size μ (χ i*f)≤ l2Size μ f:=by
 apply qA hf
 apply aGj
 intro x
 have h:=aGs (s:=aH4) (f:=λj=>χ j x^2)
  (λj _=>aEz (χ j x)) (aGq i)
 rw[hχ x] at h
 have hi:|χ i x|≤ 1:=by
  apply (sq_le_sq₀ (aBm _) aFd).mp
  simpa using h
 simpa only[aJg,aEf,aJp,one_mul] using
  aE7 hi (aBm (f x))
end Finite
section Global
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def eW(g:Ku n M)(s:ℝ):(aC n M) →ₗ[ℝ] (M→ℝ):=
 gJ g+s•(aC n M).subtype
lemma jX(g:Ku n M)(s:ℝ)(w:(aC n M)):aAh (eW g s w):=
 (aQ g w.2).add (continuous_const.mul w.2.continuous)
lemma mV{ι:Type*}[aAs ι](g:Ku n M)[aB1 g.aB](s:ℝ)(χ:ι→ M→ℝ)(hc:∀ i,aAh (χ i))(hχ:∀ x,∑ i,χ i x^2=1){f:M→ℝ}(hf:aAh f)(hlocal:∀ i,∃ (w:(aC n M)) (r q:M→ℝ),aBa r 2 g.aB∧aBa q 2 g.aB∧l2Size g.aB r≤ (1/4:ℝ)*l2Size g.aB (χ i*f)∧l2Size g.aB q≤ (1/(4*(aH5 ι+1)):ℝ)*l2Size g.aB (χ i*f)∧∀ x,χ i x^2*f x-eW g s w x=χ i x*r x+q x):∃ w:(aC n M),l2Size g.aB (f-eW g s w)≤ (1/2:ℝ)*l2Size g.aB f:=by
 classical
 let μ:=g.aB
 choose w r q hr hq hrnorm hqnorm heq using hlocal
 let w₀:(aC n M):=∑ i,w i
 let p:M→ℝ:=∑ i,χ i*r i
 let q₀:M→ℝ:=∑ i,q i
 have hq₀:aBa q₀ 2 μ:=aDz _ (λi _=>hq i)
 have hfun:f-eW g s w₀=p+q₀:=by
  funext x
  change f x-eW g s (∑ i,w i) x=_
  rw[aDy]
  simp only[p,q₀,aJf,aGu,aJg,←aGt,←heq,aH3,←aH1,hχ x,one_mul]
 have hshift:aBa (f-eW g s w₀) 2 μ:=
  aR (hf.sub (jX g s w₀))
 have hp:aBa p 2 μ:=by
  have h:=hshift.sub hq₀
  rwa[hfun,add_sub_cancel_right] at h
 have hf₂:aBa f 2 μ:=aR hf
 have hpn:l2Size μ p≤ (1/4:ℝ)*l2Size μ f:=
  nZ μ χ r hχ hr (by norm_num) hf₂
   (λi=>aR ((hc i).mul hf)) hrnorm hp
 have hqn:l2Size μ q₀≤ (1/4:ℝ)*l2Size μ f:=by
  let ε:ℝ:=1/(4*(aH5 ι+1))
  have hε:0≤ ε:=by positivity
  calc
   _≤ ∑ i,l2Size μ (q i):=oK _ _ (λi _=>hq i)
   _≤ ∑ _i:ι,ε*l2Size μ f:=aH0 λi _ =>
    (hqnorm i).trans (aE6 (qD μ χ hχ hf₂ i) hε)
   _=(aH5 ι:ℝ)*ε*l2Size μ f:=by simp[mul_assoc]
   _≤ _:=by
    apply aE7 _ (fS _ _)
    dsimp [ε]
    rw[mul_one_div,aCj (by positivity)]
    linarith
 refine ⟨w₀,?_⟩
 rw[hfun]
 exact (iG hp hq₀).trans (by linarith)
lemma jP(g:Ku n M)[aB1 g.aB](s:ℝ)(h:∀ f:M→ℝ,aAh f→∃ w:(aC n M),l2Size g.aB (f-eW g s w)≤ (1/2:ℝ)*l2Size g.aB f):aAl (dA g+s•cF (n:=n) g.aB:(aC n M) →ₗ[ℝ] Lp ℝ 2 g.aB):=by
 let μ:=g.aB
 let T:(aC n M) →ₗ[ℝ] Lp ℝ 2 μ:=dA g+s•cF μ
 letI:=ChartedSpace.secondCountable_of_sigmaCompact (aA n) M
 have hd:=ContinuousMap.toLp_denseRange ℝ μ (p:=2) ℝ (by norm_num)
 apply kD T.toAddMonoidHom
  (q:=3/4) (by norm_num) (by norm_num)
 intro y
 by_cases hy:y=0
 ·exact ⟨0,by simp[hy]⟩
 have hyn:=norm_pos_iff.mpr hy
 let ρ:=‖y‖/8
 obtain ⟨_,⟨f,rfl⟩,hdist⟩:=Metric.mem_closure_iff.mp (hd y) ρ (by positivity)
 let z:=aGb 2 μ ℝ f
 have hyz:‖y-z‖≤ ρ:=by simpa only[z,aCh] using hdist.le
 have hf₂:aBa (f:M→ℝ) 2 μ:=aR f.continuous
 have hz:z=hf₂.toLp f:=rfl
 have hzn:‖z‖≤ ‖y‖+ρ:=by
  have hh:=aEi y (y-z)
  rw[sub_sub_cancel] at hh
  exact hh.trans (aBs hyz _)
 obtain ⟨w,hw⟩:=h f f.continuous
 have hw₂:aBa (eW g s w) 2 μ:=
  aR (jX g s w)
 have hT:T w=hw₂.toLp _:=by
  have ha:aBa (aJ g w) 2 μ:=aR (aQ g w.2)
  have hb:aBa (w:M→ℝ) 2 μ:=aR w.2.continuous
  change ha.toLp _+s•hb.toLp _=_
  rw[←aJ3,←MemLp.toLp_add]
  rfl
 have hzw:‖z-T w‖≤ (1/2:ℝ)*‖z‖:=by
  rw[hz,hT,←aJ4,bR,bR]
  exact hw
 refine ⟨w,?_⟩
 change ‖y-T w‖≤ _
 calc
  _=‖(y-z)+(z-T w)‖:=by congr 1;abel
  _≤ ‖y-z‖+‖z-T w‖:=aEd _ _
  _≤ ρ+(1/2:ℝ)*(‖y‖+ρ):=
   aBr hyz (hzw.trans (aE6 hzn (by norm_num)))
  _≤ _:=by dsimp [ρ];linarith
end Global
end OMA.aI
end
section
open Matrix
open scoped SchwartzMap LineDeriv
namespace OMA.aI
open OMA.aF
section Local
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def gC(n:ℕ):ℝ:=
 1/(32*((aH5 (Fin n×Fin 2):ℝ)^2+1))
lemma mM(n:ℕ):0< gC n:=by
 unfold gC
 positivity
lemma rE(n:ℕ):gC n*(aH5 (Fin n×Fin 2):ℝ)^2≤ 1/32:=by
 let m:=(aH5 (Fin n×Fin 2):ℝ)
 change 1/(32*(m^2+1))*m^2≤ 1/32
 rw[div_mul_eq_mul_div₀,aCj (by positivity)]
 ring_nf
 linarith
lemma tT{ι:Type*}[aAs ι](v:ℝ):(∑ _i:ι,∑ _j:ι,v)=(aH5 ι:ℝ)^2*v:=by simp[pow_two,mul_assoc]
lemma lX{X ι:Type*}[aB8 X][aAs ι](μ:aB9 X)(w:ι→ ι→ X→ℝ)(h:∀ i j,aBa (w i j) 2 μ):aBa (∑ i,∑ j,w i j) 2 μ∧l2Size μ (∑ i,∑ j,w i j)≤ ∑ i,∑ j,l2Size μ (w i j):=by
 have hinner i:aBa (∑ j,w i j) 2 μ:=aDz _ λj _=>h i j
 exact ⟨aDz _ λi _=>hinner i,
  (oK _ _ λi _=>hinner i).trans
   (aH0 λi _=>oK _ _ λj _=>h i j)⟩
lemma rF{X:Type*}[aBi X]{K:Set X}(hK:aAz K)(a₀ a₁ a₂:X→ℝ)(h₀:aAj a₀ K)(h₁:aAj a₁ K)(h₂:aAj a₂ K):∃ B:ℝ,0≤ B∧∀ x∈K,|a₀ x|≤ B∧|a₁ x|≤ B∧|a₂ x|≤ B:=by
 obtain ⟨B₀,hB₀⟩:=hK.exists_bound_of_continuousOn h₀
 obtain ⟨B₁,hB₁⟩:=hK.exists_bound_of_continuousOn h₁
 obtain ⟨B₂,hB₂⟩:=hK.exists_bound_of_continuousOn h₂
 refine ⟨|B₀| + |B₁| + |B₂|,by positivity,?_⟩
 intro x hx
 have h₀':|a₀ x|≤ B₀:=by simpa only[aJp] using hB₀ x hx
 have h₁':|a₁ x|≤ B₁:=by simpa only[aJp] using hB₁ x hx
 have h₂':|a₂ x|≤ B₂:=by simpa only[aJp] using hB₂ x hx
 exact ⟨by linarith[aDp B₀,aBm B₁,aBm B₂],
  by linarith[aDp B₁,aBm B₀,aBm B₂],
  by linarith[aDp B₂,aBm B₀,aBm B₁]⟩
set_option maxHeartbeats 2400000 in
lemma oA (g:Ku n M) [aB1 g.aB]
  (c:M) (κ ε:ℝ) (hκ:0< κ) (hε:0< ε) (U:Set M)
  (hUs:U⊆(aBy (aA n) c).source) {χ:M→ℝ}
  (hχ:aT (n:=n) χ) (hχU:aF9 χ⊆U)
  (hEll:∀ r:(Fin n×Fin 2)→ℝ,κ^2*∑ i,(r i)^2≤ r ⬝ᵥ (dH g c ((aBy (aA n) c) c)).mulVec r)
  (hnear:∀ x∈U,let e:=aBy (aA n) c
    aP g c (e c)/2< aP g c (e x) ∧
    aP g c (e x)< 2*aP g c (e c) ∧
    ∀ i j,|dH g c (e x) i j-dH g c (e c) i j| <
     gC n*κ^2) :
  ∃ T:ℝ,1≤ T∧∀ t ≥ T,∀ (f:M→ℝ),aAh f →
   ∃ (w:(aC n M)) (r q:M→ℝ),aBa r 2 g.aB∧aBa q 2 g.aB ∧
   l2Size g.aB r≤ (1/4:ℝ)*l2Size g.aB (χ*f) ∧
   l2Size g.aB q≤ ε*l2Size g.aB (χ*f) ∧
   ∀ x,χ x^2*f x-eW g (t^2) w x=χ x*r x+q x:=by
 classical
 let μ:=g.aB
 let K:=aF9 χ
 let e:=aBy (aA n) c
 let σ:=cN (n:=n) c χ
 let A:=λx=>dH g c (e x)
 let δ:=gC n
 let η:ℝ:=1/32
 let d:=aP g c (e c)/2
 let D:=2*aP g c (e c)
 have hK:aB7 K:=(aDl χ).measurableSet
 have hKc:aAz K:=(aDl χ).isCompact
 have hKs:K⊆e.source:=hχU.trans hUs
 have hρ:=fP g c (e.map_source (aE0 (H:=(aA n)) c))
 have hd₀:0< d:=by dsimp [d];positivity
 have hD₀:0≤ D:=by dsimp [D];positivity
 have hd x (hx:x∈K):d≤ aP g c (e x):=(hnear x (hχU hx)).1.le
 have hD x (hx:x∈K):aP g c (e x)≤ D:=(hnear x (hχU hx)).2.1.le
 have hsmall i j x (hx:x∈K):|A x i j-A c i j|≤ δ*κ^2:=
  ((hnear x (hχU hx)).2.2 i j).le
 have hsqrt:aJu D=2*aJu d:=by
  have h:D=4*d:=by dsimp [D,d];ring
  rw[h,Real.sqrt_mul (by norm_num:(0:ℝ)≤ 4),show aJu 4=2 by norm_num]
 have hE:aAj e K:=e.continuousOn.mono hKs
 have hA (i j:(Fin n×Fin 2)):aAj (λx=>A x i j) K:=
  (continuous_id.matrix_elem i j).comp_continuousOn
   ((fQ g c).comp hE λx hx=>e.map_source (hKs hx))
 have hσ:aAe ℝ ∞ σ:=jE c hχ hKs
 let C₀ (i j:(Fin n×Fin 2)):=λx=>A x i j*bS ((aD n) i) (bS ((aD n) j) σ) (e x)
 let C₁ (i j:(Fin n×Fin 2)):=λx=>A x i j*bS ((aD n) i) σ (e x)
 let C₂ (i j:(Fin n×Fin 2)):=λx=>A x i j*bS ((aD n) j) σ (e x)
 have hC₀ i j:aAj (C₀ i j) K:=
  (hA i j).mul ((kU (kU hσ)).continuous.comp_continuousOn hE)
 have hC₁ i j:aAj (C₁ i j) K:=
  (hA i j).mul ((kU hσ).continuous.comp_continuousOn hE)
 have hC₂ i j:aAj (C₂ i j) K:=
  (hA i j).mul ((kU hσ).continuous.comp_continuousOn hE)
 have hex i j:=rF hKc (C₀ i j) (C₁ i j) (C₂ i j) (hC₀ i j) (hC₁ i j) (hC₂ i j)
 choose B hB hBc using hex
 let β:=∑ i,∑ j,B i j
 have hβ:0≤ β:=aH2 λi _=>aH2 λj _=>hB i j
 let T:=1+12*β*(κ⁻¹+1)/ε
 have hT:1≤ T:=aDr (by positivity)
 refine ⟨T,hT,?_⟩
 intro t ht f hf
 have ht₁:=hT.trans ht
 have ht₀:0< t:=zero_lt_one.trans_le ht₁
 let F:=cN (n:=n) c (χ*f)
 obtain ⟨hF,hFc⟩:=iU c hKs Subset.rfl hχ.continuous hf
 have hF₂:aBa F 2 volume:=hF.memLp_of_hasCompactSupport hFc
 have hscale:aJu D*l2Size volume F≤ 2*l2Size μ (χ*f):=by
  rw[hsqrt,mul_assoc]
  exact aE6 (uU g c hK hKs hd₀ hd hD Subset.rfl hχ.continuous hf)
   (by norm_num)
 have hell:∀ r:(Fin n×Fin 2)→ℝ,κ^2*(∑ i,(r i)^2) ≤
   ∑ i,∑ j,A c i j*r i*r j:=by
  intro r
  convert hEll r using 1
  simp only[aCm,aI8,aGr]
  exact aGw rfl λi _=>aGw rfl λj _=>by ring
 obtain ⟨u,hu,hu₀,hu₁,hu₂⟩:=uT t κ η ht₀ hκ (by norm_num [η])
  (A c) (aD n) hell hF hFc
 let P:=cZ (t^2) (A c) (aD n) u
 let V (i j:(Fin n×Fin 2)):𝓢((aA n),ℝ):=∂_{(aD n) i} (∂_{(aD n) j} u)
 let V₁ (i:(Fin n×Fin 2)):𝓢((aA n),ℝ):=∂_{(aD n) i} u
 let r₀:=eB c K (F-(P:(aA n)→ℝ))
 let R (i j:(Fin n×Fin 2)):=bP c K (λx=>A x i j-A c i j) (V i j)
 let Q₀ (i j:(Fin n×Fin 2)):=bP c K (C₀ i j) (u:(aA n)→ℝ)
 let Q₁ (i j:(Fin n×Fin 2)):=bP c K (C₁ i j) (V₁ j)
 let Q₂ (i j:(Fin n×Fin 2)):=bP c K (C₂ i j) (V₁ i)
 let r:=r₀+∑ i,∑ j,R i j
 let q:=∑ i,∑ j,(Q₀ i j+Q₁ i j+Q₂ i j)
 let L:=l2Size (volume:aB9 (aA n)) F
 let Lχ:=l2Size μ (χ*f)
 have hη₂:1+η≤ 2:=by norm_num [η]
 have hL:0≤ L:=fS _ _
 have hLχ:0≤ Lχ:=fS _ _
 have hδ:=(mM n).le
 obtain ⟨hr₀,hr₀'⟩:=pM g c hK hKs hD₀ hD
  (hF.sub P.continuous) (hF₂.sub (P.memLp _ _))
 have hr₀n:l2Size μ r₀≤ aJu D*η*L:=
  hr₀'.trans (by rw[mul_assoc];exact aE6 hu (aJv _))
 have hR i j:aBa (R i j) 2 μ∧l2Size μ (R i j)≤ 2*δ*(aJu D*L):=by
  obtain ⟨hw,hn⟩:=nD g c hK hKs hD₀ hD
   (aEa hδ (aEz κ)) (hsmall i j) ((hA i j).sub aC8)
   (V i j).continuous ((V i j).memLp _ _)
  refine ⟨hw,hn.trans ?_⟩
  calc
   _≤ aJu D*(δ*κ^2)*((κ^2)⁻¹*((1+η)*L)):=
    aE6 (hu₂ i j) (by positivity)
   _=(1+η)*(δ*(aJu D*L)):=by field_simp<;>ring
   _≤ _:=by
    rw[mul_assoc]
    exact aE7 hη₂ (by positivity)
 obtain ⟨hRp,hRn⟩:=lX μ R λi j=>(hR i j).1
 have hrn:l2Size μ r≤ (1/4:ℝ)*Lχ:=by
  have hc:η+2*δ*(aH5 (Fin n×Fin 2):ℝ)^2≤ 1/8:=by
   dsimp [η,δ]
   linarith[rE n]
  calc
   _≤ aJu D*η*L+∑ i,∑ j,l2Size μ (R i j):=
    (iG hr₀ hRp).trans (aBr hr₀n hRn)
   _≤ aJu D*η*L+∑ _i:(Fin n×Fin 2),∑ _j:(Fin n×Fin 2),2*δ*(aJu D*L):=
    aBs (aH0 λi _=>aH0 λj _=>(hR i j).2) _
   _=(η+2*δ*(aH5 (Fin n×Fin 2):ℝ)^2)*(aJu D*L):=by rw[tT];ring
   _≤ (1/8:ℝ)*(aJu D*L):=
    aE7 hc (by positivity)
   _≤ _:=by linarith[aE6 hscale (by norm_num:(0:ℝ)≤ 1/8)]
 let J:=2*(κ⁻¹+1)/t
 have hJ:0≤ J:=by dsimp [J];positivity
 have hzer:l2Size volume (u:(aA n)→ℝ)≤ J*L:=by
  refine hu₀.trans ?_
  have hsq:(t^2)⁻¹≤ t⁻¹:=by
   apply inv_anti₀ ht₀
   nlinarith
  calc
   _≤ t⁻¹*(2*L):=
    aE5 hsq (aE7 hη₂ hL) (by positivity) (by positivity)
   _≤ _:=by
    dsimp [J]
    rw[div_eq_mul_inv]
    nlinarith[aEa (inv_nonneg.mpr ht₀.le) (aEa (inv_nonneg.mpr hκ.le) hL)]
 have hfir i:l2Size volume (V₁ i:(aA n)→ℝ)≤ J*L:=by
  refine (hu₁ i).trans ?_
  calc
   _≤ (t*κ)⁻¹*(2*L):=
    aE6 (aE7 hη₂ hL) (by positivity)
   _≤ _:=by
    dsimp [J]
    rw[_root_.mul_inv_rev,div_eq_mul_inv]
    nlinarith[aEa (inv_nonneg.mpr ht₀.le) hL]
 have qw (i j:(Fin n×Fin 2)) (C:M→ℝ) (hC:aAj C K)
   (hCB:∀ x∈K,|C x|≤ B i j) (v:𝓢((aA n),ℝ)) (hv:l2Size volume (v:(aA n)→ℝ)≤ J*L) :
   aBa (bP c K C (v:(aA n)→ℝ)) 2 μ ∧
    l2Size μ (bP c K C (v:(aA n)→ℝ))≤ aJu D*B i j*(J*L):=by
  obtain ⟨hp,hp'⟩:=nD g c hK hKs hD₀ hD (hB i j) hCB hC v.continuous (v.memLp _ _)
  exact ⟨hp,hp'.trans (aE6 hv (aEa (aJv _) (hB i j)))⟩
 have hQ i j:aBa (Q₀ i j+Q₁ i j+Q₂ i j) 2 μ ∧
   l2Size μ (Q₀ i j+Q₁ i j+Q₂ i j)≤ B i j*(3*J*(aJu D*L)):=by
  obtain ⟨ha,ha'⟩:=qw i j _ (hC₀ i j) (λx hx=>(hBc i j x hx).1) u hzer
  obtain ⟨hb,hb'⟩:=qw i j _ (hC₁ i j) (λx hx=>(hBc i j x hx).2.1) (V₁ j) (hfir j)
  obtain ⟨hc,hc'⟩:=qw i j _ (hC₂ i j) (λx hx=>(hBc i j x hx).2.2) (V₁ i) (hfir i)
  refine ⟨(ha.add hb).add hc,(iG (ha.add hb) hc).trans ?_⟩
  have hab:=iG ha hb
  change l2Size μ (Q₀ i j+Q₁ i j)+l2Size μ (Q₂ i j)≤ _
  linarith only[hab,ha',hb',hc',show aJu D*B i j*(J*L)*3=B i j*(3*J*(aJu D*L)) by ring]
 obtain ⟨hqp,hqn⟩:=lX μ _ λi j=>(hQ i j).1
 have hfin:β*(3*J)*2≤ ε:=by
  dsimp [J]
  have hlarge:12*β*(κ⁻¹+1)/ε≤ t:=by dsimp [T] at ht;linarith
  have hlarge':=(aCj hε).mp hlarge
  rw[show β*(3*(2*(κ⁻¹+1)/t))*2=(12*β*(κ⁻¹+1))/t by ring]
  exact (aCj ht₀).mpr (by linarith)
 have hqn':l2Size μ q≤ ε*Lχ:=by
  calc
   _≤ ∑ i,∑ j,l2Size μ (Q₀ i j+Q₁ i j+Q₂ i j):=hqn
   _≤ ∑ i,∑ j,B i j*(3*J*(aJu D*L)):=
    aH0 λi _=>aH0 λj _=>(hQ i j).2
   _=β*(3*J)*(aJu D*L):=by simp only[β,aH1,mul_assoc]
   _≤ β*(3*J)*(2*Lχ):=aE6 hscale (by positivity)
   _=(β*(3*J)*2)*Lχ:=by ring
   _≤ _:=aE7 hfin hLχ
 let w:(aC n M):=⟨λx=>χ x*u (e x),lH c hχ (u.smooth ⊤) hKs⟩
 refine ⟨w,r,q,hr₀.add hRp,hqp,hrn,hqn',?_⟩
 exact pD g c (t^2) hχ hKs u
end Local
end OMA.aI
namespace OMA.aI
open OMA.aF
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
lemma lY(g:Ku n M)[aB1 g.aB] :
  ∃ s:ℝ,0< s∧aAl
   (dA g+s•cF (n:=n) g.aB:aC n M →ₗ[ℝ] Lp ℝ 2 g.aB):=by
 classical
 have hlocal c:=jK g c (gC n) (mM n)
 choose κ U hκ ho hU hUs hEll hnear using hlocal
 obtain ⟨S,χ,hχU,hχ,hpartition⟩:=kT (n:=n) U ho hU
 let ι:={i // i∈S}
 let χ₀ (i:ι):=χ i.1
 have hc (i:ι):aT (n:=n) (χ₀ i):=hχ i.1
 have hsq (x:M):∑ i:ι,χ₀ i x^2=1:=by
  rw[show (aH4:aAr ι)=S.attach by
   ext i
   exact iff_of_true (aGq i) (Finset.mem_attach S i)]
  exact (Finset.sum_attach S (λi=>χ i x^2)).trans (hpartition x)
 let ε:ℝ:=1/(4*(aH5 ι+1))
 have hε:0< ε:=by positivity
 have heach (i:ι):=oA g i.1 (κ i) ε (hκ i) hε (U i)
  (hUs i) (hc i) (hχU i) (hEll i) (hnear i)
 choose T hT happrox using heach
 let t:=1+∑ i:ι,max 0 (T i)
 have ht:0< t:=add_pos_of_pos_of_nonneg zero_lt_one
  (aH2 λi _=>aDt _ _)
 have hall (i:ι):T i≤ t:=by
  have hi:=aGs (s:=aH4) (f:=λj:ι=>max 0 (T j))
   (λj _=>aDt _ _) (aGq i)
  dsimp [t]
  linarith[aDu (0:ℝ) (T i)]
 refine ⟨t^2,aF0 ht,jP g _ ?_⟩
 intro f hf
 exact mV g (t^2) χ₀ (λi=>(hc i).continuous) hsq hf
  (λi=>happrox i t (hall i) f hf)
end OMA.aI
end
end
section
namespace OMA.aG
variable {m:ℕ}{M:Type*}[aBi M]
def aU(m:ℕ):S_mo_32810.ComplexModel m ≃L[ℂ] (Fin m→ℂ):=
 EuclideanSpace.equiv (Fin m) ℂ
abbrev dB[ChartedSpace (S_mo_32810.ComplexModel m) M] :
  ChartedSpace (aF.aA m) M where
 atlas:=(λe=>e.transHomeomorph (aU m).toHomeomorph) ''
  atlas (S_mo_32810.ComplexModel m) M
 chartAt p:=(chartAt (S_mo_32810.ComplexModel m) p).transHomeomorph (aU m).toHomeomorph
 mem_chart_source p:=mem_chart_source (S_mo_32810.ComplexModel m) p
 chart_mem_atlas p:=mem_image_of_mem _ (chart_mem_atlas _ p)
lemma fE[aA9 (S_mo_32810.ComplexModel m) M][aB2 𝓘(ℂ,S_mo_32810.ComplexModel m) ∞ M]:@aB2 ℂ _ (aF.aA m) _ _ (aF.aA m) _ 𝓘(ℂ,aF.aA m) ∞ M _ dB:=by
 letI:=dB (m:=m) (M:=M)
 refine isManifold_of_contDiffOn _ _ _ ?_
 rintro _ _ ⟨e,he,rfl⟩ ⟨e',he',rfl⟩
 have h:aAg ℂ ∞ (e'∘ e.symm) (e.symm ⁻¹' e'.source∩e.target):=by
  have h1:=(aC3 ∞ 𝓘(ℂ,S_mo_32810.ComplexModel m)).compatible he he'
  rw[aC3,mem_groupoid_of_pregroupoid] at h1
  have h2:=h1.1
  simp only[contDiffPregroupoid,aE2,aE3,aHc,aHd,range_id,inter_univ,preimage_id] at h2
  refine h2.mono λx hx=>?_
  simpa[aJe,and_comm] using hx
 have h3:=(aU m).contDiff.comp_contDiffOn
  (h.comp (aU m).symm.contDiff.contDiffOn (mapsTo_preimage _ _))
 simp only[aE2,aE3,aHc,aHd,range_id,inter_univ,preimage_id]
 refine h3.congr_mono (λx _=>rfl) λx hx=>?_
 simp only[aJe,OpenPartialHomeomorph.symm_source] at hx
 exact ⟨hx.2,hx.1⟩
end OMA.aG
end
section
namespace OMA.aG
open S_mo_32810
variable {m:ℕ}{M:Type*}[aBi M][aA9 (aAc m) M]
lemma eT[aB2 𝓘(ℂ,aAc m) ∞ M]{e e':aBd M (aAc m)}(he:e∈aBx (aAc m) M)(he':e'∈aBx (aAc m) M){z:aAc m}(hz:z∈e.target)(hz':e.symm z∈e'.source):aAf ℂ ∞ (e'∘ e.symm) z:=by
 have h1:=(aC3 ∞ 𝓘(ℂ,aAc m)).compatible he he'
 rw[aC3,mem_groupoid_of_pregroupoid] at h1
 have h2:=h1.1
 simp only[contDiffPregroupoid,aE2,aE3,aHc,aHd,range_id,inter_univ,preimage_id] at h2
 exact h2.contDiffAt ((e.symm.trans e').open_source.mem_nhds (by simpa[aJe] using ⟨hz,hz'⟩))
lemma mG[aB2 𝓘(ℂ,aAc m) ∞ M]{e e':aBd M (aAc m)}(he:e∈aBx (aAc m) M)(he':e'∈aBx (aAc m) M){z:aAc m}(hz:z∈e.target)(hz':e.symm z∈e'.source):aAm ℝ (e'∘ e.symm) z:=
 ((eT he he' hz hz').differentiableAt (by simp)).restrictScalars ℝ
lemma sW[aB2 𝓘(ℂ,aAc m) ∞ M]{e e':aBd M (aAc m)}(he:e∈aBx (aAc m) M)(he':e'∈aBx (aAc m) M){z:aAc m}(hz:z∈e.target)(hz':e.symm z∈e'.source)(u:aAc m):aCp ℝ (e'∘ e.symm) z (JMap m u)=JMap m (aCp ℝ (e'∘ e.symm) z u):=by
 have h:=(eT he he' hz hz').differentiableAt (by simp)
 rw[h.fderiv_restrictScalars ℝ]
 exact (aCp ℂ (e'∘ e.symm) z).map_smul aFh u
lemma pN[aB2 𝓘(ℂ,aAc m) ∞ M]{e e' e'':aBd M (aAc m)}(he:e∈aBx (aAc m) M)(he':e'∈aBx (aAc m) M)(he'':e''∈aBx (aAc m) M){z:aAc m}(hz:z∈e.target)(hz':e.symm z∈e'.source)(hz'':e.symm z∈e''.source):aCp ℝ (e''∘ e.symm) z=(aCp ℝ (e''∘ e'.symm) (e' (e.symm z))).comp (aCp ℝ (e'∘ e.symm) z):=by
 have h1:=mG he he' hz hz'
 have h2:aAm ℝ (e''∘ e'.symm) ((e'∘ e.symm) z):=
  mG he' he'' (e'.map_source hz')
   (show e'.symm (e' (e.symm z))∈e''.source by rwa[e'.left_inv hz'])
 have h3:(e''∘ e.symm) =ᶠ[𝓝 z] (e''∘ e'.symm)∘ (e'∘ e.symm):=by
  filter_upwards[(e.symm.continuousAt hz).preimage_mem_nhds (e'.open_source.mem_nhds hz')]
   with x hx
  simp only[aHa]
  rw[e'.left_inv hx]
 rw[h3.fderiv_eq]
 exact aCq z h2 h1
lemma iV[aB2 𝓘(ℂ,aAc m) ∞ M]{e e':aBd M (aAc m)}(he:e∈aBx (aAc m) M)(he':e'∈aBx (aAc m) M){z:aAc m}(hz:z∈e.target)(hz':e.symm z∈e'.source){u:aAc m}(hu:aCp ℝ (e'∘ e.symm) z u=0):u=0:=by
 have h1:=pN he he' he hz hz' (e.map_target hz)
 have h2:(e∘ e.symm) =ᶠ[𝓝 z] id:=by filter_upwards[e.open_target.mem_nhds hz] with x hx using e.right_inv hx
 rw[h2.fderiv_eq,fderiv_id] at h1
 have h3:=aGc h1 u
 simpa[hu] using h3
def dV(m:ℕ):(aAc m →L[ℝ] aAc m →L[ℝ] ℝ) →L[ℝ] aF.aZ m:=
 let L:aF.aA m →L[ℝ] aAc m:=
  ((aU m).symm:aF.aA m →L[ℂ] aAc m).restrictScalars ℝ
 (aFu ℝ (aF.aA m) (aAc m →L[ℝ] ℝ) (aF.aA m →L[ℝ] ℝ) ((aFu ℝ (aF.aA m) (aAc m) ℝ).flip L)).comp
  ((aFu ℝ (aF.aA m) (aAc m) (aAc m →L[ℝ] ℝ)).flip L)
lemma kV(B:aAc m →L[ℝ] aAc m →L[ℝ] ℝ)
  (u v:aF.aA m) :
  dV m B u v=B ((aU m).symm u) ((aU m).symm v):=rfl
lemma iW(u:aF.aA m):(aU m).symm (aF.mulI u)=JMap m ((aU m).symm u):=
 (aU m).symm.map_smul aFh u
lemma eP(g:M→ aAc m →L[ℝ] aAc m →L[ℝ] ℝ)
  (e:aBd M (aAc m)) (z u v:aAc m) :
  metricInChart g e z u v=g (e.symm z)
   (aCp ℝ (aBy (aAc m) (e.symm z)∘ e.symm) z u)
   (aCp ℝ (aBy (aAc m) (e.symm z)∘ e.symm) z v):=rfl
lemma oL[aB2 𝓘(ℂ,aAc m) ∞ M](g:M→ aAc m →L[ℝ] aAc m →L[ℝ] ℝ){e e':aBd M (aAc m)}(he:e∈aBx (aAc m) M)(he':e'∈aBx (aAc m) M){p:M}(hp:p∈e.source)(hp':p∈e'.source)(u v:aAc m):metricInChart g e (e p) u v=metricInChart g e' (e' p) (aCp ℝ (e'∘ e.symm) (e p) u) (aCp ℝ (e'∘ e.symm) (e p) v):=by
 rw[eP,eP,e.left_inv hp,e'.left_inv hp']
 have h:=pN he he' (aBz (aAc m) p) (e.map_source hp)
  (by rwa[e.left_inv hp]) (by rw[e.left_inv hp];exact aE0 _ p)
 rw[e.left_inv hp] at h
 rw[h]
 rfl
def bO(g:KahlerMetric m M)(c:M)(z:aF.aA m):aF.aZ m:=
 dV m (metricInChart g.inner (aBy (aAc m) c) ((aU m).symm z))
section Sandwich
variable {E F G G':Type*}[aBb E][aBc ℝ E][aBb F][aBc ℝ F][aBb G][aBc ℝ G][aBb G'][aBc ℝ G']
lemma fI(R:G →L[ℝ] G')(L:F →L[ℝ] E){f:E→ G}{z:F}(hf:aAm ℝ f (L z)):aCp ℝ (λx=>R (f (L x))) z=(R.comp (aCp ℝ f (L z))).comp L:=
 (R.hasFDerivAt.comp z (hf.hasFDerivAt.comp z L.hasFDerivAt)).fderiv
lemma rG(R:G →L[ℝ] G')(L:F →L[ℝ] E){f:E→ G}{s:Set E}(hf:aAg ℝ ∞ f s):aAg ℝ ∞ (λx=>R (f (L x))) (L ⁻¹' s):=
 R.contDiff.comp_contDiffOn (hf.comp L.contDiff.contDiffOn (mapsTo_preimage _ _))
end Sandwich
def bZ(m:ℕ):aF.aA m →L[ℝ] aAc m:=
 ((aU m).symm:aF.aA m →L[ℂ] aAc m).restrictScalars ℝ
lemma sB(g:KahlerMetric m M)(c:M):aAg ℝ ∞ (bO g c) ((aU m).symm ⁻¹' (aBy (aAc m) c).target):=
 rG (E:=aAc m) (F:=aF.aA m)
  (G:=aAc m →L[ℝ] aAc m →L[ℝ] ℝ) (G':=aF.aZ m)
  (dV m) (bZ m) (g.smooth _ (aBz _ c))
lemma pS(g:KahlerMetric m M)(c:M)(z u v:aF.aA m) :
  bO g c z u v=bO g c z v u:=g.symm _ _ _
lemma qE[aB2 𝓘(ℂ,aAc m) ∞ M](g:KahlerMetric m M)(c:M){z:aF.aA m}(hz:(aU m).symm z∈(aBy (aAc m) c).target){u:aF.aA m}(hu:u≠0):0< bO g c z u u:=by
 refine g.pos _ _ λh=>hu ?_
 have h1:=iV (aBz _ c) (aBz _ _) hz
  (aE0 _ _) h
 simpa using h1
lemma pT[aB2 𝓘(ℂ,aAc m) ∞ M](g:KahlerMetric m M)(c:M){z:aF.aA m}(hz:(aU m).symm z∈(aBy (aAc m) c).target)(u v:aF.aA m):bO g c z (aF.mulI u) (aF.mulI v)=bO g c z u v:=by
 simp only[bO,kV,iW,eP]
 rw[sW (aBz _ c) (aBz _ _) hz (aE0 _ _),sW (aBz _ c) (aBz _ _) hz (aE0 _ _)]
 exact g.jInvariant _ _ _
lemma sC(g:KahlerMetric m M)(c:M){z:aF.aA m}
  (hz:(aU m).symm z∈(aBy (aAc m) c).target)
  (u v w:aF.aA m) :
  let D:=aCp ℝ (bO g c) z
  D u (aF.mulI v) w+D v (aF.mulI w) u+D w (aF.mulI u) v=0:=by
 let e:=aBy (aAc m) c
 let L:=bZ m
 have hG:aAm ℝ (metricInChart g.inner e) (L z):=
  ((g.smooth e (aBz _ c)).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt
   (by simp)
 have hD:aCp ℝ (bO g c) z =
   ((dV m).comp (aCp ℝ (metricInChart g.inner e) (L z))).comp L:=
  fI (E:=aAc m) (F:=aF.aA m)
   (G:=aAc m →L[ℝ] aAc m →L[ℝ] ℝ) (G':=aF.aZ m)
   (dV m) L hG
 have hK (a b c':aAc m):aCp ℝ (kahlerFormInChart g.inner e) (L z) a b c' =
   aCp ℝ (metricInChart g.inner e) (L z) a (JMap m b) c':=by
  let R:=(aFu ℝ (aAc m) (aAc m) (aAc m →L[ℝ] ℝ)).flip (JMap m)
  have h1:aCp ℝ (kahlerFormInChart g.inner e) (L z)=_:=
   fI (E:=aAc m) (F:=aAc m)
    (G:=aAc m →L[ℝ] aAc m →L[ℝ] ℝ)
    (G':=aAc m →L[ℝ] aAc m →L[ℝ] ℝ)
    R (aFy ℝ (aAc m)) hG
  rw[h1]
  rfl
 have h:=g.closed e (aBz _ c) (L z) hz (L u) (L v) (L w)
 rw[hK,hK,hK] at h
 intro D
 simp only[D,hD]
 change aCp ℝ (metricInChart g.inner e) (L z) (L u) (L (aF.mulI v)) (L w) +
  aCp ℝ (metricInChart g.inner e) (L z) (L v) (L (aF.mulI w)) (L u) +
  aCp ℝ (metricInChart g.inner e) (L z) (L w) (L (aF.mulI u)) (L v)=0
 have hJ (x:aF.aA m):L (aF.mulI x)=JMap m (L x):=
  iW x
 rw[hJ,hJ,hJ]
 exact h
end OMA.aG
end
section
namespace OMA.aG
variable {W H:Type*}[aBb W][aBc ℝ W][aBb H][aBc ℝ H]
lemma mH{P:ℝ→ W →L[ℝ] H}{P':W →L[ℝ] H}(hP:aAu P P' 0)(G:H →L[ℝ] W){u:W}{x:ℝ→ W}(hu:P 0 u=0)(hG:∀ᶠ t in 𝓝 0,G (P 0 (x t))=x t)(hx:∀ᶠ t in 𝓝 0,P t (u+x t)=0):aAu x (-G (P' u)) 0:=by
 let K:ℝ→ W →L[ℝ] W:=λt=>G.comp (P t-P 0)
 have hK:aAu K (G.comp P') 0:=by
  have h1:=hP.sub_const (P 0)
  exact ((aFu ℝ W H W G).hasFDerivAt.comp_hasDerivAt (0:ℝ) h1)
 have hK0:K 0=0:=by simp[K]
 have heq:∀ᶠ t in 𝓝 0,x t=-K t u-K t (x t):=by
  filter_upwards[hG,hx] with t h1 h2
  have h3:P 0 (x t)=-((P t-P 0) (u+x t)):=by rw[sub_apply,h2,map_add,hu,aFc,zero_sub,neg_neg]
  calc
   x t=G (P 0 (x t)):=h1.symm
   _=-K t (u+x t):=by rw[h3,map_neg];rfl
   _=_:=by rw[map_add];abel
 have hsmall:∀ᶠ t in 𝓝 0,‖K t‖≤ 1/2:=by
  have:=hK.continuousAt.norm
  rw[aAi,hK0,aEj] at this
  exact this.eventually (aCx (by norm_num))
 have hKO:K =O[𝓝 0] λt:ℝ=>t:=by simpa[hK0] using hK.isBigO_sub
 have hxO:x =O[𝓝 0] λt:ℝ=>t:=by
  have h1:x =O[𝓝 0] K:=by
   refine aFg (2*‖u‖) ?_
   filter_upwards[heq,hsmall] with t h1 h2
   have h3:‖x t‖≤ ‖K t‖*‖u‖+‖K t‖*‖x t‖:=by
    calc
     ‖x t‖=‖-K t u-K t (x t)‖:=by rw[←h1]
     _≤ ‖K t u‖+‖K t (x t)‖:=by simpa using aEi (-K t u) (K t (x t))
     _≤ _:=aBr ((K t).le_opNorm _) ((K t).le_opNorm _)
   nlinarith[aEg (x t),aEg (K t),aEg u]
  exact h1.trans hKO
 have hx0:x 0=0:=by
  have:=heq.self_of_nhds
  simpa[hK0] using this
 have hrest:(λt=>K t (x t)) =o[𝓝 0] λt:ℝ=>t:=by
  have h1:(λt=>K t (x t)) =O[𝓝 0] λt:ℝ=>t*t:=by
   refine (aFg 1 ?_).trans (hKO.norm_left.mul hxO.norm_left)
   filter_upwards with t
   simpa using (K t).le_opNorm (x t)
  refine h1.trans_isLittleO ?_
  have:(λt:ℝ=>t*t) =o[𝓝 0] λt:ℝ=>t*1:=
   (Asymptotics.isBigO_refl _ _).mul_isLittleO
    ((Asymptotics.isLittleO_one_iff ℝ).2 tendsto_id)
  simpa using this
 have hmain:aAu (λt=>-K t u-K t (x t)) (-(G.comp P') u-0) 0:=by
  refine HasDerivAt.sub ?_ ?_
  ·exact ((aFs ℝ W u).hasFDerivAt.comp_hasDerivAt (0:ℝ) hK).neg
  ·rw[hasDerivAt_iff_isLittleO]
   simpa[hK0] using hrest
 simpa using hmain.congr_of_eventuallyEq heq
lemma fF{α:Type*}{f:aAp α}{A:α→ W →L[ℝ] H}{A₀:W →L[ℝ] H}{x:α→ W}{x₀:W}(hA:aBh A f (𝓝 A₀))(hx:aBh x f (𝓝 x₀)):aBh (λk=>A k (x k)) f (𝓝 (A₀ x₀)):=
 ((isBoundedBilinearMap_apply (𝕜:=ℝ) (E:=W) (F:=H)).continuous.tendsto (A₀,x₀)).comp
  (hA.prodMk_nhds hx)
lemma sD[aAb W](J:W →L[ℝ] H)(hJ:aB0 J){A:W →L[ℝ] H}{β:H →L[ℝ] H}{An:ℕ→ W →L[ℝ] H}{βn:ℕ→ H →L[ℝ] H}(hA:aBh An aBw (𝓝 A))(hβ:aBh βn aBw (𝓝 β)){s C:ℝ}(hC:0≤ C)(hcoer:∀ v,‖v‖≤ C*‖A v+s•β (J v)‖){ln:ℕ→ℝ}{l:ℝ}(hl:aBh ln aBw (𝓝 l)){w:ℕ→ W}{M:ℝ}(hw:∀ᶠ n in aBw,‖J (w n)‖≤ M)(he:∀ n,An n (w n)=ln n•βn n (J (w n))):∃ (w0:W) (φ:ℕ→ℕ),aBf φ∧aBh (w∘ φ) aBw (𝓝 w0)∧A w0=l•β (J w0):=by
 let T:W →L[ℝ] H:=A+s•β.comp J
 have hT (v:W):T v=A v+s•β (J v):=rfl
 have hsub:aBh (λn=>‖A-An n‖) aBw (𝓝 0):=by
  have h:aBh (λn=>A-An n) aBw (𝓝 (A-A)):=tendsto_const_nhds.sub hA
  simpa using h.norm
 have hK:aBh (λn=>|ln n| * ‖βn n‖) aBw (𝓝 (|l| * ‖β‖)):=hl.abs.mul hβ.norm
 let R:ℝ:=2*(C*(|s| * (‖β‖*M)+(|l| * ‖β‖+1)*M))
 have hTw (n:ℕ):T (w n)=(A-An n) (w n)+(s•β (J (w n))+ln n•βn n (J (w n))):=by rw[hT,sub_apply,he];abel
 have hbd:∀ᶠ n in aBw,‖w n‖≤ R:=by
  have h1:∀ᶠ n in aBw,C*‖A-An n‖≤ 1/2:=by
   have:=hsub.const_mul C
   rw[mul_zero] at this
   exact this.eventually (aCx (by norm_num))
  have h2:∀ᶠ n in aBw,|ln n| * ‖βn n‖≤ |l| * ‖β‖+1:=
   hK.eventually (aCx (by linarith))
  filter_upwards[h1,h2,hw] with n h1 h2 hw
  have h3:‖T (w n)‖≤ ‖A-An n‖*‖w n‖+(|s| * (‖β‖*M)+(|l| * ‖β‖+1)*M):=by
   rw[hTw]
   refine (aEd _ _).trans (aBr ((A-An n).le_opNorm _) ?_)
   refine (aEd _ _).trans (aBr ?_ ?_)
   ·rw[aEh,aJp]
    gcongr
    exact β.le_opNorm_of_le hw
   ·rw[aEh,aJp]
    calc
     |ln n| * ‖βn n (J (w n))‖≤ |ln n| * (‖βn n‖*M):=by gcongr;exact (βn n).le_opNorm_of_le hw
     _=|ln n| * ‖βn n‖*M:=by ring
     _≤ _:=by gcongr;exact (aEg _).trans hw
  have h4:=(hcoer (w n)).trans (aE6 h3 hC)
  have h5:=aE7 h1 (aEg (w n))
  dsimp only[R]
  nlinarith
 obtain ⟨y,-,φ,hφ,hy⟩:=(hJ.isCompact_closure_image_closedBall R).tendsto_subseq'
  (x:=λn=>J (w n)) (hbd.mono λn hn=>aF5
   (Set.mem_image_of_mem J (by simpa using hn))).frequently
 have hφt:=hφ.tendsto_atTop
 have hsmall:aBh (λn=>(A-An n) (w n)) aBw (𝓝 0):=by
  refine aF1 (a:=λn=>‖A-An n‖*R) ?_ (by simpa using hsub.mul_const R)
  filter_upwards[hbd] with n hn
  exact ((A-An n).le_opNorm _).trans (aE6 hn (aEg _))
 have hβy:aBh (λk=>βn (φ k) (J (w (φ k)))) aBw (𝓝 (β y)):=by
  have h:aBh (λk=>βn (φ k)) aBw (𝓝 β):=hβ.comp hφt
  exact fF h hy
 have hlim:aBh (T∘ (w∘ φ)) atTop (𝓝 (0+(s•β y+l•β y))):=by
  refine Tendsto.congr (λk=>(hTw (φ k)).symm) ?_
  exact (hsmall.comp hφt).add ((((β.continuous.tendsto y).comp hy).const_smul s).add ((hl.comp hφt).smul hβy))
 have hemb:Topology.IsClosedEmbedding T:=
  (T.antilipschitz_of_bound (K:=⟨C,hC⟩) (λv=>hcoer v)).isClosedEmbedding
   T.uniformContinuous
 obtain ⟨w0,hw0⟩:=hemb.isClosed_range.mem_of_tendsto hlim
  (aGj λk=>Set.mem_range_self _)
 rw[←hw0] at hlim
 have hconv:aBh (w∘ φ) aBw (𝓝 w0):=hemb.isInducing.tendsto_nhds_iff.2 hlim
 have hJy:J w0=y:=aF8 ((J.continuous.tendsto w0).comp hconv) hy
 refine ⟨w0,φ,hφ,hconv,?_⟩
 rw[hT,hJy,aFc] at hw0
 rw[hJy]
 exact add_right_cancel (hw0.trans (aBq _ _))
lemma rQ{ι X:Type*}[aBi X](S:aAr ι)(w:ι→ℕ→ X)(h:∀ i,∀ ψ:ℕ→ℕ,aBf ψ→∃ (x:X) (φ:ℕ→ℕ),aBf φ∧aBh (λk=>w i (ψ (φ k))) aBw (𝓝 x)):∃ φ:ℕ→ℕ,aBf φ∧∀ i∈S,∃ x,aBh (λk=>w i (φ k)) aBw (𝓝 x):=by
 classical
 induction S using aGp with
 | empty=>exact ⟨id,strictMono_id,by simp⟩
 | insert a S _ ih =>
  obtain ⟨ψ,hψ,hS⟩:=ih
  obtain ⟨x,φ,hφ,hx⟩:=h a ψ hψ
  refine ⟨ψ∘ φ,hψ.comp hφ,λi hi=>?_⟩
  rcases Finset.mem_insert.1 hi with rfl | hi
  ·exact ⟨x,hx⟩
  ·obtain ⟨y,hy⟩:=hS i hi
   exact ⟨y,hy.comp hφ.tendsto_atTop⟩
end OMA.aG
namespace OMA.aG
variable {W H ι:Type*}[aBb W][aBc ℝ W][aBb H][aAw ℝ H][aAs ι][aAk ι]
def eI(J:W →L[ℝ] H)(C:Set (ι→ℝ))(p:(W →L[ℝ] H)×(H →L[ℝ] H)):Prop:=
 ∃ (l:ι→ℝ) (e:ι→ W),l∈C∧(∀ i,p.1 (e i)=l i•p.2 (J (e i))) ∧
  ∀ i j,⟪J (e i),p.2 (J (e j))⟫_ℝ=if i=j then 1 else 0
lemma iC[aAb W](J:W →L[ℝ] H)(hJ:aB0 J){C:Set (ι→ℝ)}(hC:aAz C){p₀:(W →L[ℝ] H)×(H →L[ℝ] H)}{s K c:ℝ}(hK:0≤ K)(hc:0< c)(hcoer:∀ v,‖v‖≤ K*‖p₀.1 v+s•p₀.2 (J v)‖)(hpos:∀ h,c*‖h‖^2≤ ⟪h,p₀.2 h⟫_ℝ)(hf:∃ᶠ p in 𝓝 p₀,eI J C p):eI J C p₀:=by
 obtain ⟨q,hq,hE⟩:=exists_seq_forall_of_frequently hf
 choose l e hl he ho using hE
 obtain ⟨l₀,hl₀,φ,hφ,hlφ⟩:=hC.tendsto_subseq hl
 have hq1:aBh (λn=>(q n).1) aBw (𝓝 p₀.1):=(continuous_fst.tendsto p₀).comp hq
 have hq2:aBh (λn=>(q n).2) aBw (𝓝 p₀.2):=(continuous_snd.tendsto p₀).comp hq
 have hbound (i:ι):∀ᶠ n in aBw,‖J (e n i)‖≤ √(2/c):=by
  have h1:aBh (λn=>‖(q n).2-p₀.2‖) aBw (𝓝 0):=by
   have h:aBh (λn=>(q n).2-p₀.2) aBw (𝓝 (p₀.2-p₀.2)):=
    hq2.sub aF7
   simpa using h.norm
  filter_upwards[h1.eventually (aCx (aCy hc))] with n hn
  set x:=J (e n i)
  have h2:⟪x,(q n).2 x⟫_ℝ=1:=by simpa using ho n i i
  have h3:|⟪x,((q n).2-p₀.2) x⟫_ℝ|≤ c/2*‖x‖^2:=by
   refine (aBo _ _).trans ?_
   have:=(((q n).2-p₀.2).le_opNorm x).trans
    (aE7 hn (aEg x))
   nlinarith[aEg x]
  rw[sub_apply,aD6,h2] at h3
  have h4:=(abs_le.1 h3).1
  have h5:‖x‖^2≤ 2/c:=by
   rw[aDs hc]
   nlinarith[hpos x]
  exact aJn h5
 obtain ⟨ψ,hψ,hw⟩:=rQ aH4 (λi k=>e (φ k) i) (by
  intro i ψ hψ
  have hmono:=(hφ.comp hψ).tendsto_atTop
  obtain ⟨x,χ,hχ,hx,-⟩:=sD J hJ (hq1.comp hmono) (hq2.comp hmono) hK hcoer
   (((aC9 i).tendsto l₀).comp (hlφ.comp hψ.tendsto_atTop))
   (hmono.eventually (hbound i)) (λn=>he _ i)
  exact ⟨x,χ,hχ,hx⟩)
 choose! e₀ he₀ using hw
 have hmono:=(hφ.comp hψ).tendsto_atTop
 have hv (i:ι):aBh (λk=>J (e (φ (ψ k)) i)) aBw (𝓝 (J (e₀ i))):=
  (J.continuous.tendsto _).comp (he₀ i (aGq i))
 have hβ (i:ι):aBh (λk=>(q (φ (ψ k))).2 (J (e (φ (ψ k)) i))) aBw
   (𝓝 (p₀.2 (J (e₀ i)))):=by
  have h:aBh (λk=>(q (φ (ψ k))).2) aBw (𝓝 p₀.2):=hq2.comp hmono
  exact fF h (hv i)
 refine ⟨l₀,e₀,hl₀,λi=>?_,λi j=>?_⟩
 ·have h1:aBh (λk=>(q (φ (ψ k))).1) aBw (𝓝 p₀.1):=hq1.comp hmono
  have h2:aBh (λk=>l (φ (ψ k)) i) aBw (𝓝 (l₀ i)):=
   ((aC9 i).tendsto l₀).comp (hlφ.comp hψ.tendsto_atTop)
  refine aF8 (fF h1 (he₀ i (aGq i))) ?_
  exact (h2.smul (hβ i)).congr λk=>(he _ i).symm
 ·refine aF8 ((hv i).inner (hβ j)) ?_
  exact tendsto_const_nhds.congr λk=>(ho _ i j).symm
lemma uV{W H:Type*}[aBb W][aBc ℝ W][aBb H][aBc ℝ H]{P:ℝ→ W →L[ℝ] H}(hP:aAi P 0)(Q:W →L[ℝ] W)(G:H →L[ℝ] W)(hG:∀ v,G (P 0 v)=v-Q v)(hQ:∀ v,P 0 (Q v)=0)[aAq ℝ (aHq (P 0).toLinearMap)](hdim:∀ᶠ t in 𝓝 0,aJc ℝ (aHq (P 0).toLinearMap)≤ aJc ℝ (aHq (P t).toLinearMap)):∀ᶠ t in 𝓝 0,∀ u,P 0 u=0→∃ x,Q x=0∧P t (u+x)=0∧‖x‖≤ 2*(‖G‖*‖P t-P 0‖)*‖u‖:=by
 have hsmall:∀ᶠ t in 𝓝 0,‖G‖*‖P t-P 0‖≤ 1/2:=by
  have h:aAi (λt=>‖G‖*‖P t-P 0‖) 0:=
   continuousAt_const.mul (hP.sub aC6).norm
  rw[aAi,aF3,aEj,mul_zero] at h
  exact h.eventually (aCx (by norm_num))
 filter_upwards[hsmall,hdim] with t ht hd u hu
 have hest (y z:W) (hy:P t (z+y)=0) (hz:P 0 z=0) (hQy:Q y=0) :
   ‖y‖≤ ‖G‖*‖P t-P 0‖*(‖z‖+‖y‖):=by
  have h1:-G ((P t-P 0) (z+y))=y:=by
   have h2:(P t-P 0) (z+y)=-P 0 y:=by rw[sub_apply,hy,map_add,hz,aFc,zero_sub]
   rw[h2,map_neg,neg_neg,hG,hQy,aF4]
  calc
   ‖y‖=‖G ((P t-P 0) (z+y))‖:=by rw[←norm_neg (G _),h1]
   _≤ ‖G‖*(‖P t-P 0‖*‖z+y‖):=
    G.le_opNorm_of_le ((P t-P 0).le_opNorm _)
   _≤ ‖G‖*(‖P t-P 0‖*(‖z‖+‖y‖)):=by gcongr;exact aEd _ _
   _=_:=by ring
 let T:aHq (P t).toLinearMap →ₗ[ℝ] aHq (P 0).toLinearMap:=
  (Q.toLinearMap.comp (aK6 _)).codRestrict _ λy=>hQ y
 have hT:aH8 T:=by
  rw[←aHr,aHs]
  intro y hy
  have h1:Q (y:W)=0:=aC0 aK9 hy
  have h2:=hest y 0 (by rw[aFc];exact y.2) (map_zero _) h1
  rw[aEj,aFc] at h2
  have h3:‖(y:W)‖=0:=by nlinarith[aEg (y:W)]
  exact aK8 (norm_eq_zero.1 h3)
 have:aAq ℝ (aHq (P t).toLinearMap):=
  aGn T hT
 have hsurj:aH9 T:=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm (LinearMap.finrank_le_finrank_of_injective hT) hd)).1 hT
 obtain ⟨y,hy⟩:=hsurj ⟨u,hu⟩
 have hQy:Q (y:W)=u:=aC0 aK9 hy
 have hQu:Q u=u:=by
  have:=hG u
  rw[hu,map_zero] at this
  exact (sub_eq_zero.1 this.symm).symm
 have hPy:P t (u+((y:W)-u))=0:=by rw[add_sub_cancel];exact y.2
 have hQx:Q ((y:W)-u)=0:=by rw[map_sub,hQy,hQu,aF3]
 refine ⟨(y:W)-u,hQx,hPy,?_⟩
 have:=hest _ u hPy hu hQx
 nlinarith[aEg ((y:W)-u),aEg u]
lemma pU{W H:Type*}[aBb W][aBc ℝ W][aBb H][aAw ℝ H]{A B:ℝ→ W →L[ℝ] H}{A' B':W →L[ℝ] H}(hA:aAu A A' 0)(hB:aAu B B' 0){l:ℝ→ℝ}{w:ℝ→ W}{u:W}{h:H}(hw:aBh w (𝓝 0) (𝓝 u))(he:∀ᶠ t in 𝓝 0,A t (w t)=l t•B t (w t))(hsymm:∀ v,⟪A 0 v-l 0•B 0 v,h⟫_ℝ=0)(hne:⟪B 0 u,h⟫_ℝ≠0):aAu l (⟪A' u-l 0•B' u,h⟫_ℝ/⟪B 0 u,h⟫_ℝ) 0:=by
 have hBt:aBh B (𝓝[≠] 0) (𝓝 (B 0)):=
  hB.continuousAt.tendsto.mono_left aEc
 rw[hasDerivAt_iff_tendsto_slope_zero] at hA hB ⊢
 simp only[aFc] at hA hB ⊢
 have hw':aBh w (𝓝[≠] 0) (𝓝 u):=hw.mono_left aEc
 have hden:aBh (λt=>⟪B t (w t),h⟫_ℝ) (𝓝[≠] 0) (𝓝 ⟪B 0 u,h⟫_ℝ):=
  (fF hBt hw').inner aF7
 have hnum:aBh (λt=>⟪(t⁻¹•(A t-A 0)) (w t)-l 0•(t⁻¹•(B t-B 0)) (w t),h⟫_ℝ)
   (𝓝[≠] 0) (𝓝 ⟪A' u-l 0•B' u,h⟫_ℝ):=
  ((fF hA hw').sub ((fF hB hw').const_smul (l 0))).inner
   aF7
 refine (hnum.div hden hne).congr' ?_
 filter_upwards[hden.eventually_ne hne,aEc he] with t h1 h2
 rw[Pi.div_apply,div_eq_iff h1]
 have h3:=hsymm (w t)
 rw[aD5,aEs] at h3
 have h4:⟪A t (w t),h⟫_ℝ=l t*⟪B t (w t),h⟫_ℝ:=by rw[h2,aEs]
 simp only[smul_apply,sub_apply,aD5,aEs,aEv]
 linear_combination t⁻¹*h4-t⁻¹*h3
end OMA.aG
end
section
namespace OMA.aG
section Glue
variable {X ι:Type*}[aBi X][aB8 X][aA8 X]
lemma rH(U:ι→ Set X)(hU:∀ i,aB3 (U i))(ν:ι→ aB9 X)(hν:∀ i j,(ν i).restrict (U i∩U j)=(ν j).restrict (U i∩U j))(S:aAr ι):∃ μ:aB9 X,∀ i∈S,μ.restrict (U i)=(ν i).restrict (U i):=by
 classical
 induction S using aGp with
 | empty=>exact ⟨0,by simp⟩
 | insert a S _ ih =>
  obtain ⟨μ,hμ⟩:=ih
  let V:Set X:=⋃ i∈S,U i
  have hV:aB7 V:=(isOpen_biUnion λi _=>hU i).measurableSet
  have hUm (i:ι):aB7 (U i):=(hU i).measurableSet
  refine ⟨μ.restrict V+(ν a).restrict (U a \ V),λi hi=>?_⟩
  rw[Measure.restrict_add,aJ1 (hUm i),aJ1 (hUm i)]
  rcases Finset.mem_insert.1 hi with rfl | hi
  ·have h1:μ.restrict (U i∩V)=(ν i).restrict (U i∩V):=by
    have h2:U i∩V=⋃ j∈(S:Set ι),U i∩U j:=by simp only[V,inter_iUnion,Finset.mem_coe]
    rw[h2,aJ0 S.countable_toSet]
    intro j hj
    have h3:=aC0 (λm:aB9 X=>m.restrict (U i)) (hμ j hj)
    simp only[aJ1 (hUm i)] at h3
    rw[h3,inter_comm (U i) (U j)]
    exact hν j i
   rw[h1,inter_eq_right.2 (diff_subset:U i \ V⊆U i),aBq]
   have:=Measure.restrict_inter_add_diff (μ:=ν i) (U i) hV
   rw[aBq]
   exact this
  ·have hsub:U i⊆V:=subset_biUnion_of_mem (u:=U) hi
   have hempty:U i∩(U a \ V)=∅:=by
    ext x
    simp only[mem_inter_iff,mem_diff,mem_empty_iff_false,iff_false]
    exact λh=>h.2.2 (hsub h.1)
   rw[inter_eq_left.2 hsub,hempty,Measure.restrict_empty,aBu,hμ i hi]
lemma xH[aAa X](U:ι→ Set X)(hU:∀ i,aB3 (U i))(hcov:⋃ i,U i=univ)(ν:ι→ aB9 X)(hν:∀ i j,(ν i).restrict (U i∩U j)=(ν j).restrict (U i∩U j)):∃ μ:aB9 X,∀ i,μ.restrict (U i)=(ν i).restrict (U i):=by
 obtain ⟨S,hS⟩:=isCompact_univ.elim_finite_subcover U hU hcov.ge
 obtain ⟨μ,hμ⟩:=rH U hU ν hν S
 refine ⟨μ,λi=>?_⟩
 have h2:U i=⋃ j∈(S:Set ι),U i∩U j:=by
  rw[←inter_iUnion₂]
  exact (inter_eq_left.2 ((subset_univ _).trans hS)).symm
 rw[h2,aJ0 S.countable_toSet]
 intro j hj
 have h3:=aC0 (λm:aB9 X=>m.restrict (U i)) (hμ j hj)
 simp only[aJ1 (hU i).measurableSet] at h3
 rw[h3,inter_comm (U i) (U j)]
 exact hν j i
end Glue
section FirstVariation
variable {W H:Type*}[aBb W][aBc ℝ W][aBb H][aAw ℝ H]
lemma yV{A:ℝ→ W →L[ℝ] H}{A':W →L[ℝ] H}(J:W →L[ℝ] H)(hA:aAu A A' 0)(hs:∀ᶠ t in 𝓝 0,∀ u v,⟪A t u,J v⟫_ℝ=⟪J u,A t v⟫_ℝ)(u v:W):⟪A' u,J v⟫_ℝ=⟪J u,A' v⟫_ℝ:=by
 have hev (w:W):aAu (λt=>A t w) (A' w) 0:=by simpa using hA.clm_apply (aCz (0:ℝ) w)
 have h1:=(hev u).inner ℝ (aCz (0:ℝ) (J v))
 have h2:=(aCz (0:ℝ) (J u)).inner ℝ (hev v)
 have h3:=h1.unique (h2.congr_of_eventuallyEq (hs.mono λt ht=>ht u v))
 simpa using h3
end FirstVariation
section Algebra
open Matrix
variable {ι:Type*}[aAs ι][aAk ι]
end Algebra
end OMA.aG
end
section
namespace OMA.aG
open S_mo_32810
variable {m:ℕ}{M:Type*}[aBi M][aA9 (aAc m) M]
def cchart(m:ℕ){M:Type*}[aBi M][aA9 (aAc m) M](c:M):aBd M (aF.aA m):=
 (aBy (aAc m) c).transHomeomorph (aU m).toHomeomorph
lemma sX{c:M}{z:aF.aA m}:z∈(cchart m c).target↔(aU m).symm z∈(aBy (aAc m) c).target:=by simp[cchart,OpenPartialHomeomorph.transHomeomorph]
def dI(m:ℕ):aAc m →L[ℝ] aF.aA m:=
 ((aU m):aAc m →L[ℂ] aF.aA m).restrictScalars ℝ
lemma gU[aB2 𝓘(ℂ,aAc m) ∞ M](a b:M){z:aF.aA m}(hz:z∈(cchart m a).target)(hz':(cchart m a).symm z∈(cchart m b).source):aAv (cchart m b∘ (cchart m a).symm) (((dI m).comp (aCp ℝ (aBy (aAc m) b∘ (aBy (aAc m) a).symm) (bZ m z))).comp (bZ m)) z:=by
 have h1:=mG (aBz (aAc m) a) (aBz _ b)
  (sX.1 hz) hz'
 have h2:=fI (E:=aAc m) (F:=aF.aA m)
  (G:=aAc m) (G':=aF.aA m) (dI m) (bZ m) (z:=z) h1
 have h3:aAm ℝ (cchart m b∘ (cchart m a).symm) z:=
  (dI m).differentiableAt.comp z (h1.comp z (bZ m).differentiableAt)
 have h4:=h3.hasFDerivAt
 rwa[show aCp ℝ (cchart m b∘ (cchart m a).symm) z=_ from h2] at h4
lemma kW[aB2 𝓘(ℂ,aAc m) ∞ M](g:KahlerMetric m M)
  (a b p:M) (ha:p∈(cchart m a).source) (hb:p∈(cchart m b).source)
  (u v:aF.aA m) :
  let D:=aCp ℝ (cchart m b∘ (cchart m a).symm) (cchart m a p)
  bO g a (cchart m a p) u v=bO g b (cchart m b p) (D u) (D v):=by
 intro D
 have hD:=(gU a b ((cchart m a).map_source ha) (by rwa[(cchart m a).left_inv ha])).fderiv
 have h:=oL g.inner (aBz (aAc m) a)
  (aBz (aAc m) b) ha hb ((aU m).symm u) ((aU m).symm v)
 have h0 (c:M):(aU m).symm (cchart m c p)=aBy (aAc m) c p:=
  (aU m).symm_apply_apply _
 have h1:bZ m (cchart m a p)=aBy (aAc m) a p:=h0 a
 have h2 (x:aF.aA m):(aU m).symm (D x) =
   aCp ℝ (aBy (aAc m) b∘ (aBy (aAc m) a).symm)
    (aBy (aAc m) a p) ((aU m).symm x):=by
  simp only[D,hD,h1]
  exact (aU m).symm_apply_apply _
 simp only[bO,kV,h0,h2]
 exact h
lemma iD{X Y:Type*}[aBi X][aB8 X][aA8 X][aBi Y][aB8 Y][aA8 Y]{f:X→ Y}{U:Set X}(hf:aAj f U)(hU:aB3 U){t:Set Y}(ht:aB7 t):aB7 (U∩f ⁻¹' t):=by
 have h1:aB7 (U.restrict f ⁻¹' t):=hf.restrict.measurable ht
 have h2:=hU.measurableSet.subtype_image h1
 rwa[show aK9 '' (U.restrict f ⁻¹' t)=U∩f ⁻¹' t from by
  ext x
  constructor
  ·rintro ⟨y,hy,rfl⟩
   exact ⟨y.2,hy⟩
  ·rintro ⟨h,h'⟩
   exact ⟨⟨x,h⟩,h',rfl⟩] at h2
lemma nE{G G':aF.aZ m}(D:aF.aA m →L[ℝ] aF.aA m)(h:∀ u v,G u v=G' (D u) (D v)):√(aF.aE G).det=|D.det| * √(aF.aE G').det:=by
 let b:=aF.aD m
 let P:=aHy b b D.toLinearMap
 have hmat (F:aF.aZ m) :
   (aI.cO F).toMatrix b=aF.aE F:=by
  ext i j
  rw[aHl]
  rfl
 have h1:aF.aE G=P.transpose*aF.aE G'*P:=by
  have hG:(aI.cO G').comp D.toLinearMap D.toLinearMap =
    aI.cO G:=by
   apply aHo
   intro u
   apply aHo
   intro v
   exact (h u v).symm
  rw[←hmat,←hmat,←hG,aHm b b]
 have h2:P.det=D.det:=LinearMap.det_toMatrix b D.toLinearMap
 rw[h1,aI4,aI4,aI5,h2,show D.det*(aF.aE G').det*D.det=D.det^2*(aF.aE G').det by ring,
  Real.sqrt_mul (aEz _),Real.sqrt_sq_eq_abs]
def cdens(g:KahlerMetric m M)(c:M)(z:aF.aA m):ℝ≥0∞:=
 aGe ((m.factorial:ℝ)*√(aF.aE (bO g c z)).det)
variable [aB8 M][aA8 M]
def oV(g:KahlerMetric m M)(c:M):aB9 M:=
 aIw (cchart m c).symm ((volume.restrict (cchart m c).target).withDensity (cdens g c))
lemma nF(g:KahlerMetric m M)(c:M){s:Set M}(hs:aB7 s)(hsub:s⊆(cchart m c).source):oV g c s=∫⁻ z in cchart m c '' s,cdens g c z:=by
 have hm:aA5 (cchart m c).symm
   ((volume.restrict (cchart m c).target).withDensity (cdens g c)):=
  ((cchart m c).continuousOn_symm.aemeasurable (cchart m c).open_target.measurableSet).mono_ac
   (aFb _ _)
 rw[oV,aIx hm hs,withDensity_apply',Measure.restrict_restrict' (cchart m c).open_target.measurableSet,(cchart m c).image_eq_target_inter_inv_preimage hsub,inter_comm]
lemma rI[aB2 𝓘(ℂ,aAc m) ∞ M](g:KahlerMetric m M)(a b:M):(oV g a).restrict ((cchart m a).source∩(cchart m b).source)=(oV g b).restrict ((cchart m a).source∩(cchart m b).source):=by
 have hO:aB7 ((cchart m a).source∩(cchart m b).source):=
  ((cchart m a).open_source.inter (cchart m b).open_source).measurableSet
 ext s hs
 rw[aIy hs,aIy hs]
 set s':=s∩((cchart m a).source∩(cchart m b).source) with hs'
 have hm:aB7 s':=hs.inter hO
 have ha:s'⊆(cchart m a).source:=λx hx=>hx.2.1
 have hb:s'⊆(cchart m b).source:=λx hx=>hx.2.2
 rw[nF g a hm ha,nF g b hm hb]
 let T:=cchart m b∘ (cchart m a).symm
 have himg:cchart m b '' s'=T '' (cchart m a '' s'):=by
  rw[image_image]
  exact image_congr λx hx=>by simp only[T,aHa,(cchart m a).left_inv (ha hx)]
 have hS:aB7 (cchart m a '' s'):=by
  rw[(cchart m a).image_eq_target_inter_inv_preimage ha]
  exact iD (cchart m a).continuousOn_symm (cchart m a).open_target hm
 have hT (z) (hz:z∈cchart m a '' s'):HasFDerivWithinAt T (aCp ℝ T z) (cchart m a '' s') z:=by
  obtain ⟨x,hx,rfl⟩:=hz
  exact (gU a b ((cchart m a).map_source (ha hx)) (by rw[(cchart m a).left_inv (ha hx)];exact hb hx)).differentiableAt.hasFDerivAt.hasFDerivWithinAt
 have hinj:InjOn T (cchart m a '' s'):=by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
  simp only[T,aHa,(cchart m a).left_inv (ha hx),(cchart m a).left_inv (ha hy)] at h
  rw[(cchart m b).injOn (hb hx) (hb hy) h]
 rw[himg,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hT hinj]
 refine setLIntegral_congr_fun hS ?_
 rintro _ ⟨x,hx,rfl⟩
 have h1:=nE (aCp ℝ T (cchart m a x))
  (kW g a b x (ha hx) (hb hx))
 have h2:T (cchart m a x)=cchart m b x:=by simp only[T,aHa,(cchart m a).left_inv (ha hx)]
 simp only[cdens]
 rw[h1,h2,←ENNReal.ofReal_mul (aBm _)]
 congr 1
 ring
lemma uW[aAa M][aB2 𝓘(ℂ,aAc m) ∞ M](g:KahlerMetric m M):∃ μ:aB9 M,∀ c:M,aIw (cchart m c) (μ.restrict (cchart m c).source)=(volume.restrict (cchart m c).target).withDensity (cdens g c):=by
 obtain ⟨μ,hμ⟩:=xH (λc:M=>(cchart m c).source)
  (λc=>(cchart m c).open_source)
  (iUnion_eq_univ_iff.2 λx=>⟨x,aE0 (aAc m) x⟩)
  (oV g) (rI g)
 refine ⟨μ,λc=>?_⟩
 rw[hμ c]
 ext t ht
 have hm:aA5 (cchart m c) ((oV g c).restrict (cchart m c).source):=
  (cchart m c).continuousOn.aemeasurable (cchart m c).open_source.measurableSet
 have h1:=iD (cchart m c).continuousOn (cchart m c).open_source ht
 rw[aIx hm ht,Measure.restrict_apply' (cchart m c).open_source.measurableSet,inter_comm,nF g c h1 inter_subset_left,withDensity_apply _ ht,aJ1 ht]
 congr 2
 ext z
 constructor
 ·rintro ⟨x,hx,rfl⟩
  exact ⟨hx.2,(cchart m c).map_source hx.1⟩
 ·rintro ⟨h2,h3⟩
  exact ⟨(cchart m c).symm z,⟨(cchart m c).map_target h3,by rwa[mem_preimage,(cchart m c).right_inv h3]⟩,(cchart m c).right_inv h3⟩
lemma qF[aAa M][aB2 𝓘(ℂ,aAc m) ∞ M]
  (g:KahlerMetric m M) :
  letI:=dB (m:=m) (M:=M)
  ∃ G:aF.Ku m M,G.metric=bO g:=by
 obtain ⟨μ,hμ⟩:=uW g
 let:=dB (m:=m) (M:=M)
 exact ⟨{
  metric:=bO g
  smooth:=λc=>sB g c
  symmetric:=λc z _ u v=>pS g c z u v
  positive:=λc z hz u hu=>qE g c hz hu
  hermitian:=λc z hz u v=>pT g c hz u v
  compatible:=λa b p ha hb u v=>kW g a b p ha hb u v
  closed:=λc z hz u v w=>sC g c hz u v w
  aB:=μ
  topWedge_in_chart:=λc=>hμ c },rfl⟩
end OMA.aG
end
section
namespace OMA.aG
open S_mo_32810
variable {m:ℕ}
lemma eJ{ψ:aAc m→ℝ}{z:aF.aA m}(hψ:aAf ℝ ∞ ψ (bZ m z)):dV m (leviFormLocal ψ (bZ m z))=(1/2:ℝ)•aI.aV (λx=>ψ (bZ m x)) z:=by
 let L:=bZ m
 let R:(aAc m →L[ℝ] ℝ) →L[ℝ] (aF.aA m →L[ℝ] ℝ):=
  (aFu ℝ (aF.aA m) (aAc m) ℝ).flip L
 have h1:aCp ℝ (λx=>ψ (L x)) =ᶠ[𝓝 z] λx=>R (aCp ℝ ψ (L x)):=by
  have h0:aAf ℝ 1 ψ (L z):=hψ.of_le (by simp)
  have h2:=L.continuous.continuousAt.eventually (h0.eventually (by simp))
  filter_upwards[h2] with x hx
  have h3:aAm ℝ ψ (L x):=hx.differentiableAt (by simp)
  exact (h3.hasFDerivAt.comp x L.hasFDerivAt).fderiv
 have h4:aAm ℝ (aCp ℝ ψ) (L z):=
  (show aAf ℝ ∞ (aCp ℝ ψ) (L z) from hψ.fderiv_right (by simp)).differentiableAt
   (by simp)
 have h5:aCp ℝ (aCp ℝ λx=>ψ (L x)) z =
   (R.comp (aCp ℝ (aCp ℝ ψ) (L z))).comp L:=by
  rw[h1.fderiv_eq]
  exact fI (E:=aAc m) (F:=aF.aA m)
   (G:=aAc m →L[ℝ] ℝ) (G':=aF.aA m →L[ℝ] ℝ) R L h4
 ext u v
 change (1/2:ℝ)*(aCp ℝ (aCp ℝ ψ) (L z) (L u) (L v)+aCp ℝ (aCp ℝ ψ) (L z) (JMap m (L u)) (JMap m (L v))) =
  (1/2:ℝ)*(aCp ℝ (aCp ℝ λx=>ψ (L x)) z u v +
   aCp ℝ (aCp ℝ λx=>ψ (L x)) z (aF.mulI u) (aF.mulI v))
 rw[h5]
 have hJ (x:aF.aA m):L (aF.mulI x)=JMap m (L x):=
  iW x
 change _=(1/2:ℝ)*(aCp ℝ (aCp ℝ ψ) (L z) (L u) (L v)+aCp ℝ (aCp ℝ ψ) (L z) (L (aF.mulI u)) (L (aF.mulI v)))
 rw[hJ,hJ]
lemma wK{F f:aAc m→ℝ}{T:aAc m→ aAc m}{z:aAc m}(hT:aAf ℂ ∞ T z)(hF:aAf ℝ ∞ F (T z))(hcomp:f =ᶠ[𝓝 z] F∘ T)(u v:aAc m):leviFormLocal f z u v=leviFormLocal F (T z) (aCp ℝ T z u) (aCp ℝ T z v):=by
 let C:=aU m
 let L:=bZ m
 have hLC (x:aAc m):L (C x)=x:=C.symm_apply_apply x
 let T':aF.aA m→ aF.aA m:=λx=>C (T (L x))
 let z':=C z
 have hTz:L (T' z')=T z:=by simp only[T',z',hLC]
 have hT1:aAf ℂ ∞ T (C.symm z'):=by rwa[show C.symm z'=z from hLC z]
 have hT':aAf ℂ ∞ T' z':=
  C.contDiff.contDiffAt.comp z' (hT1.comp z' C.symm.contDiff.contDiffAt)
 have hF1:aAf ℝ ∞ F (L (T' z')):=by rwa[hTz]
 have hF':aAf ℝ ∞ (λx=>F (L x)) (T' z'):=
  hF1.comp (T' z') L.contDiff.contDiffAt
 have hTr:aAf ℝ ∞ T z:=aI.eG hT
 have hf:aAf ℝ ∞ f z:=(hF.comp z hTr).congr_of_eventuallyEq hcomp
 have hf1:aAf ℝ ∞ f (L z'):=by rwa[show L z'=z from hLC z]
 have hf':aAf ℝ ∞ (λx=>f (L x)) z':=hf1.comp z' L.contDiff.contDiffAt
 have hc':(λx=>f (L x)) =ᶠ[𝓝 z'] (λx=>F (L x))∘ T':=by
  have h1:aBh L (𝓝 z') (𝓝 z):=by
   have:=L.continuous.tendsto z'
   rwa[show L z'=z from hLC z] at this
  filter_upwards[h1.eventually hcomp] with x hx
  simp only[aHa,T',hLC]
  exact hx
 have hD (x:aAc m):aCp ℝ T' z' (C x)=C (aCp ℝ T z x):=by
  have h1:aAm ℝ T (L z'):=by rw[show L z'=z from hLC z];exact hTr.differentiableAt (by simp)
  let Cr:aAc m →L[ℝ] aF.aA m:=
   (C:aAc m →L[ℂ] aF.aA m).restrictScalars ℝ
  have h2:aCp ℝ T' z'=(Cr.comp (aCp ℝ T (L z'))).comp L:=
   fI (E:=aAc m) (F:=aF.aA m) (G:=aAc m)
    (G':=aF.aA m) Cr L h1
  rw[h2,show L z'=z from hLC z]
  change C (aCp ℝ T z (L (C x)))=_
  rw[hLC]
 have h:=aI.gA hT' hF' hc' (C u) (C v)
 have ha:aI.aV (λx=>f (L x)) z' (C u) (C v) =
   aI.aV (λx=>F (L x)) (T' z') (aCp ℝ T' z' (C u))
    (aCp ℝ T' z' (C v)):=by
  rw[aI.cQ hf',aI.cQ hF']
  exact h
 have h1:=aC0 (λB=>B (C u) (C v)) (eJ hf1)
 have h2:=aC0 (λB=>B (C (aCp ℝ T z u)) (C (aCp ℝ T z v)))
  (eJ hF1)
 have e1 (x:aAc m):(aU m).symm (C x)=x:=C.symm_apply_apply x
 simp only[kV,e1] at h1 h2
 rw[show bZ m z'=z from hLC z] at h1
 rw[show bZ m (T' z')=T z from hTz] at h2
 rw[h1,h2,←hD,←hD]
 exact aC0 ((1/2:ℝ)*·) ha
end OMA.aG
end
section
namespace OMA.aG
open S_mo_32810
variable {m:ℕ}{M:Type*}[aBi M][aA9 (aAc m) M]
lemma lN(φ:aBe m M)(p:M):aAf ℝ ∞ ((φ:M→ℝ)∘ (aBy (aAc m) p).symm) (aBy (aAc m) p p):=by
 have h:=(contMDiffAt_iff.1 (φ.contMDiff p)).2
 simpa[aHb,contDiffWithinAt_univ,chartAt_self_eq] using h
lemma iE(φ:M→ℝ)(e e':aBd M (aAc m)){z:aAc m}(hz:z∈e.target)(hz':e.symm z∈e'.source):φ∘ e.symm =ᶠ[𝓝 z] (φ∘ e'.symm)∘ (e'∘ e.symm):=by
 filter_upwards[(e.symm.continuousAt hz).preimage_mem_nhds (e'.open_source.mem_nhds hz')]
  with x hx
 simp only[aHa]
 rw[e'.left_inv hx]
lemma cY[aB2 𝓘(ℂ,aAc m) ∞ M](φ:aBe m M){e:aBd M (aAc m)}(he:e∈aBx (aAc m) M){z:aAc m}(hz:z∈e.target):aAf ℝ ∞ ((φ:M→ℝ)∘ e.symm) z:=by
 have hT:=aI.eG (eT he (aBz (aAc m) (e.symm z)) hz (aE0 _ _))
 exact ((lN φ (e.symm z)).comp z hT).congr_of_eventuallyEq
  (iE _ _ _ hz (aE0 _ _))
lemma eC[aB2 𝓘(ℂ,aAc m) ∞ M](g₀:KahlerMetric m M)(φ:aBe m M){e:aBd M (aAc m)}(he:e∈aBx (aAc m) M){z:aAc m}(hz:z∈e.target):metricInChart (aEn g₀ φ) e z=metricInChart g₀.inner e z+leviFormLocal ((φ:M→ℝ)∘ e.symm) z:=by
 ext u v
 have h:=wK (eT he (aBz (aAc m) (e.symm z)) hz (aE0 _ _))
  (lN φ (e.symm z))
  (iE (φ:M→ℝ) e _ hz (aE0 _ _)) u v
 change _=metricInChart g₀.inner e z u v+leviFormLocal ((φ:M→ℝ)∘ e.symm) z u v
 rw[h]
 rfl
lemma qG(g₀:KahlerMetric m M)(φ:aBe m M)(p:M)(u v:aAc m):aEn g₀ φ p u v=aEn g₀ φ p v u:=by
 have hs:=(lN φ p).isSymmSndFDerivAt (by
  rw[aE1]
  exact WithTop.coe_le_coe.mpr aDx)
 change g₀.inner p u v+(1/2:ℝ)*(aCp ℝ (aCp ℝ _) _ u v+aCp ℝ (aCp ℝ _) _ (JMap m u) (JMap m v)) =
  g₀.inner p v u+(1/2:ℝ)*(aCp ℝ (aCp ℝ _) _ v u+aCp ℝ (aCp ℝ _) _ (JMap m v) (JMap m u))
 rw[g₀.symm p u v,hs u v,hs (JMap m u) (JMap m v)]
lemma zG(u:aAc m):JMap m (JMap m u)=-u:=by
 change aFh•aFh•u=-u
 rw[aEw,aFi,neg_one_smul]
lemma uX(ψ:aAc m→ℝ)(z u v:aAc m):leviFormLocal ψ z (JMap m u) (JMap m v)=leviFormLocal ψ z u v:=by
 change (1/2:ℝ)*(aCp ℝ (aCp ℝ ψ) z (JMap m u) (JMap m v)+aCp ℝ (aCp ℝ ψ) z (JMap m (JMap m u)) (JMap m (JMap m v))) =
  (1/2:ℝ)*(aCp ℝ (aCp ℝ ψ) z u v+aCp ℝ (aCp ℝ ψ) z (JMap m u) (JMap m v))
 rw[zG,zG]
 simp only[map_neg,aG1]
 ring
def sY(m:ℕ):aF.aZ m →L[ℝ] (aAc m →L[ℝ] aAc m →L[ℝ] ℝ):=
 (aFu ℝ (aAc m) (aF.aA m →L[ℝ] ℝ) (aAc m →L[ℝ] ℝ) ((aFu ℝ (aAc m) (aF.aA m) ℝ).flip (dI m))).comp
  ((aFu ℝ (aAc m) (aF.aA m) (aF.aA m →L[ℝ] ℝ)).flip (dI m))
lemma rJ{E F G G':Type*}[aBb E][aBc ℝ E][aBb F][aBc ℝ F][aBb G][aBc ℝ G][aBb G'][aBc ℝ G'](R:G →L[ℝ] G')(L:F →L[ℝ] E){f:E→ G}{z:F}(hf:aAf ℝ ∞ f (L z)):aAf ℝ ∞ (λx=>R (f (L x))) z:=
 R.contDiff.contDiffAt.comp z (hf.comp z L.contDiff.contDiffAt)
lemma xI{ψ:aAc m→ℝ}{z:aAc m}(hψ:aAf ℝ ∞ ψ z):leviFormLocal ψ z=((1/2:ℝ)•sY m) (aI.aV (λx=>ψ (bZ m x)) (dI m z)):=by
 have hz:bZ m (dI m z)=z:=(aU m).symm_apply_apply z
 have h:=eJ (ψ:=ψ) (z:=dI m z) (by rwa[hz])
 rw[hz] at h
 ext u v
 have h1:=aC0 (λB=>B (aU m u) (aU m v)) h
 simp only[kV,(aU m).symm_apply_apply] at h1
 rw[h1]
 rfl
lemma kE{ψ:aAc m→ℝ}{z:aAc m}(hψ:∀ᶠ y in 𝓝 z,aAf ℝ ∞ ψ y):aAf ℝ ∞ (leviFormLocal ψ) z∧∀ u v w:aAc m,aCp ℝ (leviFormLocal ψ) z u (JMap m v) w+aCp ℝ (leviFormLocal ψ) z v (JMap m w) u+aCp ℝ (leviFormLocal ψ) z w (JMap m u) v=0:=by
 let F:aF.aA m→ℝ:=λx=>ψ (bZ m x)
 let H:=aI.aV F
 have hz:bZ m (dI m z)=z:=(aU m).symm_apply_apply z
 have hev:leviFormLocal ψ =ᶠ[𝓝 z] λy=>((1/2:ℝ)•sY m) (H (dI m y)):=
  hψ.mono λy hy=>xI hy
 have hF:∀ᶠ x in 𝓝 (dI m z),aAf ℝ ∞ F x:=by
  have h1:aBh (bZ m) (𝓝 (dI m z)) (𝓝 z):=by
   have:=(bZ m).continuous.tendsto (dI m z)
   rwa[hz] at this
  exact (h1.eventually hψ).mono λx hx =>
   ContDiffAt.comp (𝕜:=ℝ) (g:=ψ) (f:=bZ m) x hx (bZ m).contDiff.contDiffAt
 have hH:aAf ℝ ∞ H (dI m z):=aI.fO hF.self_of_nhds
 have hcomp:=rJ (E:=aF.aA m) (F:=aAc m)
  (G:=aF.aZ m) (G':=aAc m →L[ℝ] aAc m →L[ℝ] ℝ)
  ((1/2:ℝ)•sY m) (dI m) (z:=z) hH
 refine ⟨hcomp.congr_of_eventuallyEq hev,λu v w=>?_⟩
 have hD:aCp ℝ (leviFormLocal ψ) z=_:=hev.fderiv_eq.trans
  (fI (E:=aF.aA m) (F:=aAc m) (G:=aF.aZ m) (G':=aAc m →L[ℝ] aAc m →L[ℝ] ℝ) ((1/2:ℝ)•sY m) (dI m) (hH.differentiableAt (by simp)))
 have hc:=aI.nB hF.self_of_nhds hF (dI m u) (dI m v)
  (dI m w)
 have hJ (x:aAc m):dI m (JMap m x)=aF.mulI (dI m x):=
  (aU m).map_smul aFh x
 rw[hD]
 change (1/2:ℝ)*aCp ℝ H (dI m z) (dI m u) (dI m (JMap m v)) (dI m w) +
  (1/2:ℝ)*aCp ℝ H (dI m z) (dI m v) (dI m (JMap m w)) (dI m u) +
  (1/2:ℝ)*aCp ℝ H (dI m z) (dI m w) (dI m (JMap m u)) (dI m v)=0
 rw[hJ,hJ,hJ]
 linear_combination (1/2:ℝ)*hc
lemma lS{B:aAc m→ aAc m →L[ℝ] aAc m →L[ℝ] ℝ}{z:aAc m}(hB:aAm ℝ B z)(a b c:aAc m):aCp ℝ (λy=>(B y).comp (JMap m)) z a b c=aCp ℝ B z a (JMap m b) c:=by
 let R:=(aFu ℝ (aAc m) (aAc m) (aAc m →L[ℝ] ℝ)).flip (JMap m)
 have h1:aCp ℝ (λy=>(B y).comp (JMap m)) z=_:=
  fI (E:=aAc m) (F:=aAc m)
   (G:=aAc m →L[ℝ] aAc m →L[ℝ] ℝ)
   (G':=aAc m →L[ℝ] aAc m →L[ℝ] ℝ)
   R (aFy ℝ (aAc m)) hB
 rw[h1]
 rfl
def cI[aB2 𝓘(ℂ,aAc m) ∞ M](g₀:KahlerMetric m M)
  (φ:aB5 g₀):KahlerMetric m M where
 inner:=aEn g₀ φ.1
 symm:=qG g₀ φ.1
 pos:=φ.2
 jInvariant p u v:=by
  change g₀.inner p _ _+leviFormAt _ p _ _=g₀.inner p u v+leviFormAt _ p u v
  rw[g₀.jInvariant]
  exact aC0 _ (uX _ _ u v)
 smooth e he:=by
  have h (z) (hz:z∈e.target):aAf ℝ ∞ (leviFormLocal ((φ.1:M→ℝ)∘ e.symm)) z:=
   (kE (by filter_upwards[e.open_target.mem_nhds hz] with y hy using cY φ.1 he hy)).1
  exact ((g₀.smooth e he).add λz hz=>(h z hz).contDiffWithinAt).congr
   λz hz=>eC g₀ φ.1 he hz
 closed e he z hz u v w:=by
  have hL:=kE (m:=m) (ψ:=(φ.1:M→ℝ)∘ e.symm) (z:=z) (by filter_upwards[e.open_target.mem_nhds hz] with y hy using cY φ.1 he hy)
  have h0:aAm ℝ (metricInChart g₀.inner e) z:=
   ((g₀.smooth e he).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have h1:=hL.1.differentiableAt (by simp)
  have hev:kahlerFormInChart (aEn g₀ φ.1) e =ᶠ[𝓝 z]
    λy=>((metricInChart g₀.inner e+leviFormLocal ((φ.1:M→ℝ)∘ e.symm)) y).comp
     (JMap m):=by
   filter_upwards[e.open_target.mem_nhds hz] with y hy
   change (metricInChart (aEn g₀ φ.1) e y).comp _=_
   rw[eC g₀ φ.1 he hy]
   rfl
  have hc:=g₀.closed e he z hz u v w
  have e0 (a b c:aAc m):aCp ℝ (kahlerFormInChart g₀.inner e) z a b c =
   aCp ℝ (metricInChart g₀.inner e) z a (JMap m b) c:=lS h0 a b c
  rw[e0,e0,e0] at hc
  rw[hev.fderiv_eq,lS (h0.add h1),lS (h0.add h1),lS (h0.add h1),fderiv_add h0 h1]
  simp only[aFr]
  linear_combination hc+hL.2 u v w
end OMA.aG
end
section
open Matrix
namespace OMA.aG
open OMA.aF OMA.aI
lemma kX{Z ι:Type*}[aBi Z][aAs ι][aAk ι]{K:Set Z}(hK:aAz K){A:Z→ aB6 ι ι ℝ}(hA:aAj A K)(hp:∀ z∈K,(A z).PosDef):∃ κ:ℝ,0< κ∧∀ z∈K,∀ r:ι→ℝ,κ*‖r‖^2≤ r ⬝ᵥ (A z).mulVec r:=by
 let S:=K ×ˢ Metric.sphere (0:ι→ℝ) 1
 have hS:aAz S:=hK.prod (isCompact_sphere _ _)
 let q:aB6 ι ι ℝ×(ι→ℝ)→ℝ:=λp=>p.2 ⬝ᵥ p.1.mulVec p.2
 have hq:aAh q:=continuous_snd.dotProduct (continuous_fst.matrix_mulVec aCe)
 have hc:aAj (λp:Z×(ι→ℝ)=>q (A p.1,p.2)) S:=
  hq.comp_continuousOn ((hA.comp continuousOn_fst λp hp=>hp.1).prodMk continuousOn_snd)
 obtain ⟨κ,hκ,h⟩:=hS.exists_forall_le' hc (a:=0) (by
  rintro ⟨z,r⟩ ⟨hz,hr⟩
  have hr0:r≠0:=by
   rintro rfl
   simp at hr
  simpa using (hp z hz).dotProduct_mulVec_pos hr0)
 refine ⟨κ,hκ,λz hz r=>?_⟩
 by_cases hr:r=0
 ·simp[hr]
 have hn:0< ‖r‖:=norm_pos_iff.2 hr
 have h1:=h (z,‖r‖⁻¹•r) ⟨hz,by simp[aEh,hn.ne']⟩
 simp only[q,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,aEv] at h1
 have h2:‖r‖⁻¹*(‖r‖⁻¹*(r ⬝ᵥ (A z).mulVec r))=(r ⬝ᵥ (A z).mulVec r)/‖r‖^2:=by field_simp
 rwa[h2,aDs (by positivity)] at h1
lemma gL{n:ℕ}(a:ℝ):aY (λ_:aA n=>a)=0:=by
 have h:cU (λ_:aA n=>a)=0:=by
  funext z
  refine aHo λu=>aHo λv=>?_
  rw[←cQ aC2]
  have h1:aCp ℝ (λ_:aA n=>a)=0:=by
   funext z
   exact aCr a
  simp[aV,h1]
 funext z
 rw[←cJ,aH,h]
 ext ij
 simp[Matrix.vec,aHl]
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
lemma uY(g:Ku n M):aB1 g.aB:=by
 refine ⟨isCompact_univ.measure_lt_top_of_nhdsWithin λc _=>?_⟩
 rw[nhdsWithin_univ]
 obtain ⟨κ,U,-,hU,hcU,hUs,-,hn⟩:=jK g c 1 aEl
 let e:=aBy (aA n) c
 let V:=U∩(e.source∩e ⁻¹' aJ5 (e c) 1)
 have hV:aB3 V:=hU.inter (e.isOpen_inter_preimage Metric.isOpen_ball)
 have hcV:c∈V:=⟨hcU,aE0 _ c,aJ7 aEl⟩
 have hVs:V⊆e.source:=λx hx=>hx.2.1
 refine ⟨V,hV.mem_nhds hcV,?_⟩
 have h:=(eV g c (d:=0) (D:=2*aP g c (e c)) hV.measurableSet hVs (λx hx=>(fP g c (e.map_source (hVs hx))).le)
  (λx hx=>(hn x hx.1).2.1.le)).2 univ
 rw[aIx ((e.continuousOn.mono hVs).aemeasurable hV.measurableSet) MeasurableSet.univ,preimage_univ,aIz,aJ2,aIz,aEv] at h
 refine h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
 refine (measure_mono (t:=aJ5 (e c) 1) ?_).trans_lt measure_ball_lt_top
 rintro _ ⟨x,hx,rfl⟩
 exact hx.2.2
lemma sZ(g:Ku n M)[aB1 g.aB](c:M){K:Set M}(hK:aAz K)(hKs:K⊆(aBy (aA n) c).source):∃ C:ℝ,0≤ C∧∀ F:M→ℝ,aAh F→(∀ x,0≤ F x)→∫ z in aBy (aA n) c '' K,F ((aBy (aA n) c).symm z)≤ C*∫ x,F x ∂g.aB:=by
 let e:=aBy (aA n) c
 have hρ:aAj (λx=>aP g c (e x)) K:=
  (bW g c).continuousOn.comp (e.continuousOn.mono hKs)
   λx hx=>e.map_source (hKs hx)
 obtain ⟨d,hd,hdK⟩:=hK.exists_forall_le' hρ (a:=0)
  λx hx=>fP g c (e.map_source (hKs hx))
 obtain ⟨D,hD⟩:=hK.exists_bound_of_continuousOn hρ
 obtain ⟨h1,h2⟩:=eV g c hK.measurableSet hKs hdK
  λx hx=>(aDp _).trans (hD x hx)
 refine ⟨d⁻¹,inv_nonneg.2 hd.le,λF hF hF0=>?_⟩
 let f:=λz=>F (e.symm z)
 let ν:=aIw e (g.aB.restrict K)
 have hem:aA5 e (g.aB.restrict K):=
  (e.continuousOn.mono hKs).aemeasurable hK.measurableSet
 have hVt:e '' K⊆e.target:=by
  rintro _ ⟨x,hx,rfl⟩
  exact e.map_source (hKs hx)
 have hVc:aAz (e '' K):=hK.image_of_continuousOn (e.continuousOn.mono hKs)
 have hfV:aAj f (e '' K):=hF.comp_continuousOn (e.continuousOn_symm.mono hVt)
 have hfm:aA6 f ν:=
  (hfV.aestronglyMeasurable hVc.measurableSet).mono_ac
   ((Measure.absolutelyContinuous_of_le h2).trans Measure.smul_absolutelyContinuous)
 have heq:f∘ e =ᵐ[g.aB.restrict K] F:=by
  filter_upwards[aBv hK.measurableSet] with x hx
  exact aC0 F (e.left_inv (hKs hx))
 have hFi:aAx F g.aB:=
  hF.integrable_of_hasCompactSupport (aHf _)
 have hfi:aAx f ν:=(integrable_map_measure hfm hem).2 (hFi.restrict.congr heq.symm)
 have h3:=integral_mono_measure h1 (aGj λz=>hF0 (e.symm z)) hfi
 rw[integral_smul_measure,integral_map hem hfm,aGh hd.le] at h3
 have h4:∫ x in K,f (e x) ∂g.aB=∫ x in K,F x ∂g.aB:=aDa heq
 rw[h4,aEv] at h3
 rw[aDj,aDs hd,aE4]
 exact h3.trans (setIntegral_le_integral hFi (aGj hF0))
lemma kY(g:Ku n M){u:M→ℝ}(hu:aT (n:=n) u) :
  aAh (bF g u)∧∀ c x,x∈(aBy (aA n) c).source →
   bF g u x =
    (λi=>aCp ℝ (u∘ (aBy (aA n) c).symm) (aBy (aA n) c x)
     (aD n i)) ⬝ᵥ
    (aE (g.metric c (aBy (aA n) c x)))⁻¹.mulVec
     (λi=>aCp ℝ (u∘ (aBy (aA n) c).symm)
      (aBy (aA n) c x) (aD n i)):=by
 rcases hu.test_or_const with h | ⟨a,rfl⟩
 ·refine ⟨jH g h.1,λc x hx=>?_⟩
  rw[gP g h.1 c x hx]
  exact fV _ _ _
 ·have h0 (c:M):aCp ℝ ((λ_:M=>a)∘ (aBy (aA n) c).symm)=0:=by
   funext z
   exact aCr a
  have h1:bF g (λ_:M=>a)=0:=by
   funext x
   simp only[bF,bV]
   have h2:=h0 x
   simp only[aHb] at h2
   simp[h2]
  refine ⟨by rw[h1];exact aCa,λc x _=>?_⟩
  simp[h1,h0]
lemma dW(g:Ku n M){u:M→ℝ}(hu:aT (n:=n) u) :
  aAh (aO g u)∧∀ c x,x∈(aBy (aA n) c).source →
   aO g u x =
    bT (aE (g.metric c (aBy (aA n) c x)))
     (aY (u∘ (aBy (aA n) c).symm) (aBy (aA n) c x)):=by
 rcases hu.test_or_const with h | ⟨a,rfl⟩
 ·exact ⟨jS g h,λc x hx=>gV g h c x hx⟩
 ·have h0:=gL (n:=n) a
  have h1:aO g (λ_:M=>a)=0:=by
   funext x
   simp[aO,h0,bT]
  refine ⟨by rw[h1];exact aCa,λc x _=>?_⟩
  change aO g (λ_:M=>a) x =
   bT _ (aY (λ_:aA n=>a) _)
  simp[h1,h0,bT]
lemma mW(g:Ku n M)[aB1 g.aB]{u:M→ℝ}
  (hu:aT (n:=n) u) :
  ∫ x,bF g u x ∂g.aB=∫ x,u x*aJ g u x ∂g.aB:=by
 rcases hu.test_or_const with h | ⟨a,rfl⟩
 ·simpa[iS g h] using iR g h 0
 ·have h0:bF g (λ_:M=>a)=0:=by
   funext x
   simp[bF,bV,aCm]
  have h1:aJ g (λ_:M=>a)=0:=funext λx=>eH g a x _
  simp[h0,h1]
lemma nG(g:Ku n M)[aB1 g.aB]{u:M→ℝ}
  (hu:aT (n:=n) u) :
  ∫ x,aO g u x ∂g.aB=2*∫ x,aJ g u x^2 ∂g.aB:=by
 rcases hu.test_or_const with h | ⟨a,rfl⟩
 ·rw[iS g h,←nX g h]
  ring
 ·have h1:aJ g (λ_:M=>a)=0:=funext λx=>eH g a x _
  have h2:∀ x,aO g (λ_:M=>a) x=0:=λx=>by simp[aO,gL,bT]
  simp[h1,h2]
end OMA.aG
end
section
open Matrix
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
lemma vN(n:ℕ):∃ C:ℝ,0< C∧∀ d:aA n →L[ℝ] ℝ,‖d‖≤ C*‖λi=>d (aD n i)‖:=by
 let T:(aA n →L[ℝ] ℝ) →ₗ[ℝ] (Fin n×Fin 2→ℝ):=
  {toFun:=λd i=>d (aD n i)
   map_add':=λ_ _=>rfl
   map_smul':=λ_ _=>rfl }
 have hT:aHq T=⊥:=by
  refine LinearMap.ker_eq_bot'.2 λd hd=>?_
  exact aFt ((aD n).ext λi=>aC1 hd i)
 obtain ⟨K,hK,h⟩:=T.exists_antilipschitzWith hT
 refine ⟨K,hK,λd=>?_⟩
 have h1:‖d‖≤ K*‖T d‖:=by simpa[aCh] using h.le_mul_dist d 0
 exact h1
lemma cE(g:Ku n M)(c:M):aAj (λz=>(aE (g.metric c z))⁻¹) (aBy (aA n) c).target:=
 fQ g c
lemma sE(g:Ku n M)[aB1 g.aB](c:M)
  {χ:M→ℝ} (hχ:aT (n:=n) χ)
  (hs:aF9 χ⊆(aBy (aA n) c).source) :
  ∃ C:ℝ,0≤ C∧∀ u:M→ℝ,aT (n:=n) u →
   aF9 (cN (n:=n) c (χ*u))⊆aBy (aA n) c '' aF9 χ ∧
   ∫ z,cN (n:=n) c (χ*u) z^2≤ C*∫ x,u x^2 ∂g.aB ∧
   ∫ z,‖aCp ℝ (cN (n:=n) c (χ*u)) z‖^2 ≤
    C*∫ x,(bF g u x+u x^2) ∂g.aB:=by
 let e:=aBy (aA n) c
 let K:=aF9 χ
 have hK:aAz K:=(aDl χ).isCompact
 let V:=e '' K
 have hV:aAz V:=hK.image_of_continuousOn (e.continuousOn.mono hs)
 have hVt:V⊆e.target:=by
  rintro _ ⟨x,hx,rfl⟩
  exact e.map_source (hs hx)
 obtain ⟨C₁,hC₁,hint⟩:=sZ g c hK hs
 obtain ⟨κ,hκ,hell⟩:=kX hV ((cE g c).mono hVt)
  λz hz=>(aN (g.symmetric c z (hVt hz)) (g.positive c z (hVt hz))).inv
 obtain ⟨C₂,hC₂,hcov⟩:=vN n
 let χ':=χ∘ e.symm
 have hχ' (z) (hz:z∈e.target):aAf ℝ ∞ χ' z:=
  (hχ c).contDiffAt (e.open_target.mem_nhds hz)
 obtain ⟨a,ha⟩:=hV.exists_bound_of_continuousOn ((hχ c).continuousOn.mono hVt)
 have hdc:aAj (aCp ℝ χ') V:=λz hz =>
  ((hχ' z (hVt hz)).continuousAt_fderiv (by simp)).continuousWithinAt
 obtain ⟨b,hb⟩:=hV.exists_bound_of_continuousOn hdc
 let C₃:=2*a^2*(C₂^2/κ)+2*b^2
 have hC₃:0≤ C₃:=by positivity
 have hout (u:M→ℝ) (z) (hz:z∉V):cN (n:=n) c (χ*u) z=0:=by
  by_contra h
  have hzt:z∈e.target:=by
   by_contra hzt
   exact h (indicator_of_notMem hzt _)
  have h1:cN (n:=n) c (χ*u) z=χ (e.symm z)*u (e.symm z):=
   indicator_of_mem hzt _
  have h2:χ (e.symm z)≠0:=λh2=>h (by rw[h1,h2,zero_mul])
  exact hz ⟨e.symm z,aF6 _ h2,e.right_inv hzt⟩
 refine ⟨max (a^2*C₁) (C₃*C₁),le_max_of_le_left (by positivity),λu hu=>?_⟩
 let w:=cN (n:=n) c (χ*u)
 let u':=u∘ e.symm
 have hwe (z) (hz:z∈e.target):w =ᶠ[𝓝 z] λy=>χ' y*u' y:=by filter_upwards[e.open_target.mem_nhds hz] with y hy using indicator_of_mem hy _
 have hu' (z) (hz:z∈e.target):aAf ℝ ∞ u' z:=
  (hu c).contDiffAt (e.open_target.mem_nhds hz)
 have hu2:aAh λx=>u x^2:=hu.continuous.pow 2
 obtain ⟨hgc,hgf⟩:=kY g hu
 have hg0 (x:M):0≤ bF g u x:=by
  have hx:=aE0 (aA n) x
  have hz:=(aBy (aA n) x).map_source hx
  rw[hgf x x hx]
  have:=(aN (g.symmetric x _ hz) (g.positive x _ hz)).inv.posSemidef
  simpa using this.dotProduct_mulVec_nonneg _
 have hV0:∀ z∉V,w z=0:=hout u
 have hw:aAe ℝ ∞ w:=by
  have h1:aT (n:=n) (χ*u):=λc'=>(hχ c').mul (hu c')
  refine jE c h1 ((closure_mono ?_).trans hs)
  exact λx hx=>left_ne_zero_of_mul hx
 have hts:aF9 w⊆V:=closure_minimal (λz hz=>by
  by_contra h
  exact hz (hV0 z h)) hV.isClosed
 refine ⟨hts,?_,?_⟩
 ·calc
   ∫ z,w z^2=∫ z in V,w z^2:=
     (aEu λz hz=>by simp[hV0 z hz]).symm
   _≤ ∫ z in V,a^2*u (e.symm z)^2:=by
     refine setIntegral_mono_on ((hw.continuous.pow 2).continuousOn.integrableOn_compact hV)
      ((continuousOn_const.mul (hu2.comp_continuousOn (e.continuousOn_symm.mono hVt))).integrableOn_compact hV) hV.measurableSet
      λz hz=>?_
     have h1:w z=χ' z*u (e.symm z):=(hwe z (hVt hz)).self_of_nhds
     rw[h1,aEb]
     refine aE7 ?_ (aEz _)
     rw[←aEy]
     exact aEp (aBm _) (ha z hz) 2
   _=a^2*∫ z in V,u (e.symm z)^2:=aDb _ _
   _≤ a^2*(C₁*∫ x,u x^2 ∂g.aB):=
     aE6 (hint _ hu2 λx=>aEz _) (aEz _)
   _≤ _:=by
     rw[←mul_assoc]
     exact aE7 (aDt _ _)
      (aDf λx=>aEz _)
 ·let F:=λx=>bF g u x+u x^2
  have hF:aAh F:=hgc.add hu2
  have hF0 (x):0≤ F x:=aBt (hg0 x) (aEz _)
  have hdw:aAh λz=>‖aCp ℝ w z‖^2:=
   ((hw.continuous_fderiv (by simp)).norm.pow 2)
  calc
   ∫ z,‖aCp ℝ w z‖^2=∫ z in V,‖aCp ℝ w z‖^2:=by
     refine (aEu λz hz=>?_).symm
     have h1:w =ᶠ[𝓝 z] λ_=>0:=by filter_upwards[hV.isClosed.isOpen_compl.mem_nhds hz] with y hy using hV0 y hy
     simp[h1.fderiv_eq]
   _≤ ∫ z in V,C₃*F (e.symm z):=by
     refine setIntegral_mono_on (hdw.continuousOn.integrableOn_compact hV)
      ((continuousOn_const.mul (hF.comp_continuousOn (e.continuousOn_symm.mono hVt))).integrableOn_compact hV) hV.measurableSet
      λz hz=>?_
     have hzt:=hVt hz
     have hd1:=(hχ' z hzt).differentiableAt (by simp)
     have hd2:=(hu' z hzt).differentiableAt (by simp)
     rw[(hwe z hzt).fderiv_eq,aCu hd1 hd2]
     have h1:=hgf c (e.symm z) (e.map_target hzt)
     have h2:e (e.symm z)=z:=e.right_inv hzt
     change bF g u (e.symm z)=(λi=>aCp ℝ u' (e (e.symm z)) _) ⬝ᵥ
      (aE (g.metric c (e (e.symm z))))⁻¹.mulVec _ at h1
     rw[h2] at h1
     have h3:=hell z hz λi=>aCp ℝ u' z (aD n i)
     have h4:=hcov (aCp ℝ u' z)
     have h5:‖aCp ℝ u' z‖^2≤ C₂^2/κ*bF g u (e.symm z):=by
      rw[h1,aCl,aDs hκ]
      calc
       ‖aCp ℝ u' z‖^2*κ
        ≤ (C₂*‖λi=>aCp ℝ u' z (aD n i)‖)^2*κ:=
         aE7 (aEp (aEg _) h4 2) hκ.le
       _=C₂^2*(κ*‖λi=>aCp ℝ u' z (aD n i)‖^2):=by ring
       _≤ _:=aE6 h3 (aEz _)
     have h6:‖χ' z•aCp ℝ u' z+u' z•aCp ℝ χ' z‖ ≤
       a*‖aCp ℝ u' z‖+b*|u' z| := by
      refine (aEd _ _).trans (aBr ?_ ?_)
      ·rw[aEh]
       exact aE7 (ha z hz) (aEg _)
      ·rw[aEh,aE4,aJp]
       exact aE7 (hb z hz) (aBm _)
     have h7:|u' z|^2=u (e.symm z)^2:=aEy _
     calc
      _≤ (a*‖aCp ℝ u' z‖+b*|u' z|)^2:=aEp (aEg _) h6 2
      _≤ 2*a^2*‖aCp ℝ u' z‖^2+2*b^2*|u' z|^2:=by nlinarith[aEz (a*‖aCp ℝ u' z‖-b*|u' z|)]
      _≤ 2*a^2*(C₂^2/κ*bF g u (e.symm z)) +
        2*b^2*u (e.symm z)^2:=by
        rw[h7]
        gcongr
      _≤ C₃*F (e.symm z):=by
        have p1:0≤ 2*a^2*(C₂^2/κ):=by positivity
        have p2:0≤ 2*b^2:=by positivity
        have p3:=aEa p1 (aEz (u (e.symm z)))
        have p4:=aEa p2 (hg0 (e.symm z))
        simp only[C₃,F]
        nlinarith
   _=C₃*∫ z in V,F (e.symm z):=aDb _ _
   _≤ C₃*(C₁*∫ x,F x ∂g.aB):=aE6 (hint F hF hF0) hC₃
   _≤ _:=by
     rw[←mul_assoc]
     exact aE7 (aDu _ _) (aDf hF0)
end OMA.aG
end
section
open Matrix
open scoped Kronecker
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
structure Cutoffs (n:ℕ) (M:Type*) [aBi M] [aA9 (aA n) M] where
 S:aAr M
 χ:M→ M→ℝ
 smooth:∀ c,aT (n:=n) (χ c)
 supp:∀ c,aF9 (χ c)⊆(aBy (aA n) c).source
 sum_sq:∀ x,∑ c∈S,χ c x^2=1
omit [aAd M] [aB8 M] [aA8 M] in
lemma nH:Nonempty (Cutoffs n M):=by
 obtain ⟨S,χ,h1,h2,h3⟩:=kT (n:=n)
  (λc:M=>(aBy (aA n) c).source)
  (λc=>(aBy (aA n) c).open_source) (λc=>aE0 _ c)
 exact ⟨⟨S,χ,h2,h1,h3⟩⟩
omit [aBg M] [aAa M] [aAd M] [aB2 (𝓘(ℂ,aA n)) ∞ M]
 [aB8 M] [aA8 M] in
lemma Cutoffs.cover (P:Cutoffs n M) (x:M):∃ c∈P.S,x∈aF9 (P.χ c):=by
 by_contra! h
 have h1:=P.sum_sq x
 rw[aGy λc hc=>by rw[aD3 (h c hc)];simp] at h1
 exact aFe h1
lemma tU(g:Ku n M)[aB1 g.aB](P:Cutoffs n M) :
  ∃ C:ℝ,0≤ C∧∀ (u f:M→ℝ) (δ:ℝ),aT (n:=n) u→ aAh f→0≤ δ →
   (∀ c∈P.S,∀ x∈aF9 (P.χ c),|f x|≤ δ*‖aY (u∘ (aBy (aA n) c).symm) (aBy (aA n) c x)‖) →
   l2Size g.aB f≤ C*δ*l2Size g.aB (aJ g u):=by
 have hloc (c:M):∃ κ:ℝ,0< κ∧∀ x∈aF9 (P.χ c),∀ r,κ*‖r‖^2 ≤
   bT (aE (g.metric c (aBy (aA n) c x))) r:=by
  let e:=aBy (aA n) c
  have hK:aAz (aF9 (P.χ c)):=(aDl _).isCompact
  have hm (x) (hx:x∈aF9 (P.χ c)):e x∈e.target:=e.map_source (P.supp c hx)
  have hc:aAj (λx=>(aE (g.metric c (e x)))⁻¹) (aF9 (P.χ c)):=
   (cE g c).comp (e.continuousOn.mono (P.supp c)) hm
  have hQ:aAh (λB:aB6 (Fin n×Fin 2) (Fin n×Fin 2) ℝ=>B ⊗ₖ B):=by
   apply aCd
   rintro ⟨i,j⟩ ⟨k,l⟩
   exact (continuous_id.matrix_elem i k).mul (continuous_id.matrix_elem j l)
  refine kX hK (hQ.comp_continuousOn hc) λx hx=>?_
  have:=(aN (g.symmetric c _ (hm x hx)) (g.positive c _ (hm x hx))).inv
  exact this.kronecker this
 choose κ hκ hb using hloc
 let A:=∑ c∈P.S,(κ c)⁻¹
 have hA:0≤ A:=aH2 λc _=>(inv_pos.2 (hκ c)).le
 refine ⟨√(2*A),aJv _,λu f δ hu hf hδ h=>?_⟩
 obtain ⟨hc,hh⟩:=dW g hu
 have hL:=aQ g hu
 have hpt (x:M):f x^2≤ δ^2*A*aO g u x:=by
  obtain ⟨c,hcS,hx⟩:=P.cover x
  have h1:=h c hcS x hx
  have h2:=hb c x hx (aY (u∘ (aBy (aA n) c).symm) (aBy (aA n) c x))
  rw[←hh c x (P.supp c hx)] at h2
  have h3:‖aY (u∘ (aBy (aA n) c).symm)
    (aBy (aA n) c x)‖^2≤ (κ c)⁻¹*aO g u x:=by
   rw[aDj,aDs (hκ c),aE4]
   exact h2
  have h4:(κ c)⁻¹≤ A:=
   aGs (f:=λc=>(κ c)⁻¹) (λc _=>(inv_pos.2 (hκ c)).le) hcS
  calc
   f x^2=|f x|^2:=(aEy _).symm
   _≤ (δ*_)^2:=aEp (aBm _) h1 2
   _=δ^2*_:=aEb _ _ _
   _≤ δ^2*((κ c)⁻¹*aO g u x):=aE6 h3 (aEz _)
   _≤ δ^2*(A*aO g u x):=by
     have:=cP g u x
     gcongr
   _=_:=by ring
 have hi {k:M→ℝ} (hk:aAh k):aAx k g.aB:=
  hk.integrable_of_hasCompactSupport (aHf _)
 have h1:l2Size g.aB f^2≤ (√(2*A)*δ*l2Size g.aB (aJ g u))^2:=by
  rw[nA (aR hf),aEb,aEb,nA (aR hL),aJt (by positivity)]
  calc
   ∫ x,f x^2 ∂g.aB≤ ∫ x,δ^2*A*aO g u x ∂g.aB:=
     aDd (hi (hf.pow 2)) (hi (continuous_const.mul hc)) hpt
   _=δ^2*A*(2*∫ x,aJ g u x^2 ∂g.aB):=by rw[aDb,nG g hu]
   _=_:=by ring
 exact aDv h1 (by have:=fS g.aB (aJ g u);positivity)
lemma wL(g:Ku n M)[aB1 g.aB](P:Cutoffs n M)(c:M) :
  ∃ D:ℝ,0≤ D∧∀ u:M→ℝ,aT (n:=n) u →
   ∫ x,(P.χ c x*u x)^2 ∂g.aB≤ D*∫ z,cN (n:=n) c (P.χ c*u) z^2:=by
 let e:=aBy (aA n) c
 have hK:aAz (aF9 (P.χ c)):=(aDl _).isCompact
 have hρ:aAj (λx=>aP g c (e x)) (aF9 (P.χ c)):=
  (bW g c).continuousOn.comp (e.continuousOn.mono (P.supp c))
   λx hx=>e.map_source (P.supp c hx)
 obtain ⟨D,hD⟩:=hK.exists_bound_of_continuousOn hρ
 refine ⟨|D|,aBm _,λu hu=>?_⟩
 have hF:aAh λx=>(P.χ c x*u x)^2:=((P.smooth c).continuous.mul hu.continuous).pow 2
 have h1:=eS g c hF λx hx=>by
  rw[aD3 λh=>hx (P.supp c h)]
  simp
 obtain ⟨hw,hwc⟩:=iU (n:=n) c (P.supp c) subset_rfl (P.smooth c).continuous
  hu.continuous
 have hwi:aAx λz=>|D| * cN (n:=n) c (P.χ c*u) z^2:=
  (((hw.pow 2).integrable_of_hasCompactSupport (by simpa[pow_two] using hwc.mul_left (f':=cN (n:=n) c (P.χ c*u))))).const_mul _
 have hpt (z) (hz:z∈e.target):(cL g c z).toReal *
   (P.χ c (e.symm z)*u (e.symm z))^2≤ |D| * cN (n:=n) c (P.χ c*u) z^2:=by
  have h2:cN (n:=n) c (P.χ c*u) z=P.χ c (e.symm z)*u (e.symm z):=
   indicator_of_mem hz _
  rw[h2]
  by_cases hx:e.symm z∈aF9 (P.χ c)
  ·refine aE7 ?_ (aEz _)
   have h3:=hD _ hx
   simp only[e,(aBy (aA n) c).right_inv hz] at h3
   rw[jM]
   exact (aDp _).trans (h3.trans (aDp _))
  ·simp[aD3 hx]
 calc
  _=_:=h1
  _≤ ∫ z in e.target,|D| * cN (n:=n) c (P.χ c*u) z^2:=by
    refine aDe (aGj λz=>by positivity)
     hwi.integrableOn ?_
    filter_upwards[aBv e.open_target.measurableSet] with z hz using hpt z hz
  _≤ ∫ z,|D| * cN (n:=n) c (P.χ c*u) z^2:=
    setIntegral_le_integral hwi (aGj λz=>by positivity)
  _=_:=aDb _ _
end OMA.aG
end
section
open Function
open scoped Convolution Pointwise
namespace OMA.aG
section Rellich
variable {E:Type*}[aBb E][aBc ℝ E][aAq ℝ E][aB8 E][aA8 E](μ:aB9 E)[μ.IsAddHaarMeasure]
omit [aBc ℝ E] [aAq ℝ E] [μ.IsAddHaarMeasure] in
lemma eQ [IsFiniteMeasureOnCompacts μ] {f:E→ℝ} (hf:aAh f)
  (hc:aAt f):aAx (λx=>f x^2) μ:=
 aFn (by fun_prop) (HasCompactSupport.intro hc.isCompact λx hx=>by simp[aD3 hx])
lemma tA{v:E→ℝ}(hv:aAe ℝ 1 v)(hc:aAt v)(t:E):∫ x,(v x-v (x-t))^2 ∂μ≤ ‖t‖^2*∫ x,‖aCp ℝ v x‖^2 ∂μ:=by
 have hd:aAh (aCp ℝ v):=hv.continuous_fderiv aEk
 have hdi:aAx (λx=>‖aCp ℝ v x‖^2) μ:=
  eQ μ hd.norm (hc.fderiv ℝ).norm
 have hsh (s:ℝ):∫ x,‖aCp ℝ v (x-s•t)‖^2 ∂μ=∫ x,‖aCp ℝ v x‖^2 ∂μ:=
  integral_sub_right_eq_self (λx=>‖aCp ℝ v x‖^2) (s•t)
 have hF:aAx (uncurry fun (x:E) (s:ℝ)=>‖aCp ℝ v (x-s•t)‖^2)
   (μ.prod (volume.restrict (Ioc (0:ℝ) 1))):=by
  have hcont:aAh (uncurry fun (x:E) (s:ℝ)=>‖aCp ℝ v (x-s•t)‖^2):=by unfold uncurry;fun_prop
  rw[integrable_prod_iff' hcont.aestronglyMeasurable]
  refine ⟨.of_forall λs=>hdi.comp_sub_right (s•t),?_⟩
  simp[uncurry,hsh]
 have key (x:E):(v x-v (x-t))^2 ≤
   ‖t‖^2*∫ s in Ioc (0:ℝ) 1,‖aCp ℝ v (x-s•t)‖^2:=by
  rw[←intervalIntegral.integral_of_le aFd]
  have hf:aAh λs:ℝ=>aCp ℝ v (x-s•t) t:=by fun_prop
  have hg:aAh λs:ℝ=>‖aCp ℝ v (x-s•t)‖^2:=by fun_prop
  have h1:∫ s in (0:ℝ)..1,aCp ℝ v (x-s•t) t=v x-v (x-t):=by
   rw[intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=λs:ℝ=>-v (x-s•t))
    (λs _=>?_) (hf.intervalIntegrable _ _)]
   ·simp;ring
   ·have h:=((hv.differentiable aEk (x-s•t)).hasFDerivAt.comp_hasDerivAt s (((aD0 s).smul_const t).const_sub x)).neg
    refine HasDerivAt.congr_deriv (f:=λs:ℝ=>-v (x-s•t)) h ?_
    simp
  set I:=v x-v (x-t)
  have h2:0≤ ∫ s in (0:ℝ)..1,(‖t‖^2*‖aCp ℝ v (x-s•t)‖^2-2*I*aCp ℝ v (x-s•t) t+I ^2):=by
   refine intervalIntegral.integral_nonneg aFd λs _=>?_
   have h3:=aEp (aEg _) ((aCp ℝ v (x-s•t)).le_opNorm t) 2
   rw[aJp,aEy,aEb] at h3
   nlinarith[aEz (aCp ℝ v (x-s•t) t-I)]
  have e1:IntervalIntegrable (λs=>‖t‖^2*‖aCp ℝ v (x-s•t)‖^2) volume 0 1:=
   (hg.const_mul _).intervalIntegrable _ _
  have e2:IntervalIntegrable (λs=>2*I*aCp ℝ v (x-s•t) t) volume 0 1:=
   (hf.const_mul _).intervalIntegrable _ _
  rw[intervalIntegral.integral_add (e1.sub e2) (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_sub e1 e2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,h1,intervalIntegral.integral_const] at h2
  simp only[aF4,aEm] at h2
  nlinarith
 calc
  _≤ ∫ x,(‖t‖^2*∫ s in Ioc (0:ℝ) 1,‖fderiv ℝ v (x-s•t)‖^2) ∂μ:=
    aDe (.of_forall λ_=>aEz _)
     (hF.integral_prod_left.const_mul _) (.of_forall key)
  _=_:=by rw[aDb,integral_integral_swap hF];simp[hsh]
lemma uZ{v:E→ℝ}(hv:aAe ℝ 1 v)(hc:aAt v){D:ℝ}(hD:∫ x,‖aCp ℝ v x‖^2 ∂μ≤ D)(ρ:ContDiffBump (0:E)):∫ x,v x^2 ∂μ≤ ∫ x,(∫ t,v t*ρ.normed μ (x-t) ∂μ)^2 ∂μ+ρ.rOut^2*D:=by
 have hr:aAh (ρ.normed μ):=ρ.continuous_normed
 have hrc:aAt (ρ.normed μ):=ρ.hasCompactSupport_normed
 have hvc:=hv.continuous
 have hD0:0≤ D:=(aDf λ_=>aEz _).trans hD
 have hv2:aAx (λx=>v x^2) μ:=
  eQ μ hvc hc
 set w:E→ℝ:=λx=>∫ t,v t*ρ.normed μ (x-t) ∂μ with hw
 have hwc:aAh w:=hrc.continuous_convolution_right (aG0 ℝ ℝ)
  hvc.locallyIntegrable hr
 have hws:aAt w:=hc.convolution (aG0 ℝ ℝ) hrc
 have hw2:aAx (λx=>w x^2) μ:=
  eQ μ hwc hws
 have hvw:aAx (λx=>v x*w x) μ:=
  (hvc.mul hwc).integrable_of_hasCompactSupport hc.mul_right
 have hwe (x:E):w x=∫ t,ρ.normed μ t*v (x-t) ∂μ:=by rw[hw,←integral_sub_left_eq_self _ μ x];simp[aE4]
 have hP:aAx (uncurry λx t=>v x*(ρ.normed μ t*v (x-t))) (μ.prod μ):=by
  refine aFn (by unfold uncurry;fun_prop)
   (HasCompactSupport.intro (hc.isCompact.prod hrc.isCompact) λp hp=>?_)
  rw[mem_prod,not_and_or] at hp
  rcases hp with hp | hp<;>simp[uncurry,aD3 hp]
 have h1:∫ x,v x*w x ∂μ=∫ t,∫ x,v x*(ρ.normed μ t*v (x-t)) ∂μ ∂μ:=by
  rw[←integral_integral_swap hP]
  simp_rw[hwe,aDb]
 have h2 (t:E):ρ.normed μ t*(∫ x,v x^2 ∂μ-ρ.rOut^2*D/2) ≤
   ∫ x,v x*(ρ.normed μ t*v (x-t)) ∂μ:=by
  have h3:∫ x,v x*(ρ.normed μ t*v (x-t)) ∂μ =
    ρ.normed μ t*∫ x,v x*v (x-t) ∂μ:=by
   rw[←aDb];congr 1;ext x;ring
  rw[h3]
  by_cases ht:t∈aJ5 (0:E) ρ.rOut
  ·refine aE6 ?_ (ρ.nonneg_normed t)
   have h4:=tA μ hv hc t
   have hvt:aAx (λx=>v x*v (x-t)) μ:=
    (hvc.mul (by fun_prop)).integrable_of_hasCompactSupport hc.mul_right
   have h5:∫ x,(v x-v (x-t))^2 ∂μ =
     2*∫ x,v x^2 ∂μ-2*∫ x,v x*v (x-t) ∂μ:=by
    have h6:∫ x,v (x-t)^2 ∂μ=∫ x,v x^2 ∂μ:=
     integral_sub_right_eq_self (λx=>v x^2) t
    have h7:∀ x,(v x-v (x-t))^2 =
      v x^2+v (x-t)^2-2*(v x*v (x-t)):=λx=>by ring
    simp_rw[h7]
    have e:aAx (λx=>v x^2+v (x-t)^2) μ:=hv2.add (hv2.comp_sub_right t)
    rw[integral_sub e (hvt.const_mul 2),aD9 hv2 (hv2.comp_sub_right t),h6,aDb]
    ring
   have h8:‖t‖^2≤ ρ.rOut^2:=
    aEp (aEg _) (mem_ball_zero_iff.1 ht).le 2
   have h9:=aE5 h8 hD (aDf λ_=>aEz _) (aEz _)
   linarith
  ·have:ρ.normed μ t=0:=by rw[←ρ.support_normed_eq (μ:=μ)] at ht;exact notMem_support.1 ht
   simp[this]
 have h3:=aDd (hr.integrable_of_hasCompactSupport hrc |>.mul_const _)
  hP.integral_prod_right h2
 rw[integral_mul_const,ρ.integral_normed,one_mul] at h3
 have h4:∫ x,v x*w x ∂μ≤ ∫ x,(v x^2+w x^2)/2 ∂μ:=
  aDd hvw ((hv2.add hw2).div_const 2) λx=>by dsimp only;nlinarith[aEz (v x-w x)]
 rw[integral_div,aD9 hv2 hw2] at h4
 simp only[uncurry] at h3
 linarith
lemma xY{E:Type*}[aBb E][aBc ℝ E][aAq ℝ E][aB8 E][aA8 E](μ:MeasureTheory.Measure E)[μ.IsAddHaarMeasure]{K:Set E}(hK:aAz K){C:ℝ}(u:ℕ→ E→ℝ)(hu:∀ n,aAe ℝ 1 (u n))(hs:∀ n,aF9 (u n)⊆K)(h0:∀ n,∫ x,(u n x)^2 ∂μ≤ C)(h1:∀ n,∫ x,‖aCp ℝ (u n) x‖^2 ∂μ≤ C):∃ φ:ℕ→ℕ,aBf φ∧∀ ε > 0,∃ N,∀ i ≥ N,∀ j ≥ N,∫ x,(u (φ i) x-u (φ j) x)^2 ∂μ< ε:=by
 have hcs n:aAt (u n):=hK.of_isClosed_subset (aDl _) (hs n)
 have hC:0≤ C:=(aDf λ_=>aEz _).trans (h0 0)
 have hL n:aBa (u n) 2 μ:=(hu n).continuous.memLp_of_hasCompactSupport (hcs n)
 have hin {f g:E→ℝ} (hf:aBa f 2 μ) (hg:aBa g 2 μ) :
   inner ℝ hf.toLp hg.toLp=∫ x,f x*g x ∂μ:=by
  rw[aHj]
  refine aDa ?_
  filter_upwards[hf.coeFn_toLp,hg.coeFn_toLp] with x h1 h2
  simp[h1,h2,aE4]
 have hU n:‖(hL n).toLp‖≤ √C:=aJn (by rw[←aEr,hin];simpa[sq] using h0 n)
 have:Fact ((2:aAn)≠⊤):=⟨by simp⟩
 obtain ⟨a,-,φ,hφ,ha⟩:=WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 2 μ) 0 (√C)
  (x:=λn=>StrongDual.toWeakDual (innerSL ℝ (hL n).toLp)) (λn=>by simpa using hU n)
 refine ⟨φ,hφ,λε hε=>?_⟩
 obtain ⟨δ,hδ,hδε⟩:∃ δ > 0,δ^2*(4*C)< ε/2:=by
  refine ⟨√(ε/(8*C+8)),by positivity,?_⟩
  rw[aJt (by positivity),aCl,div_lt_iff₀ (by positivity)]
  nlinarith
 let ρ:ContDiffBump (0:E):=⟨δ/2,δ,by positivity,by linarith⟩
 have hr:aAh (ρ.normed μ):=ρ.continuous_normed
 have hrc:aAt (ρ.normed μ):=ρ.hasCompactSupport_normed
 have hr2:aAx (λx=>ρ.normed μ x^2) μ:=
  eQ μ hr hrc
 have hu2 n:aAx (λx=>u n x^2) μ:=
  eQ μ (hu n).continuous (hcs n)
 have hd2 n:aAx (λx=>‖aCp ℝ (u n) x‖^2) μ:=
  eQ μ ((hu n).continuous_fderiv aEk).norm ((hcs n).fderiv ℝ).norm
 let w:ℕ→ E→ℝ:=λn x=>∫ t,u n t*ρ.normed μ (x-t) ∂μ
 have hwi n x:aAx (λt=>u n t*ρ.normed μ (x-t)) μ:=
  ((hu n).continuous.mul (by fun_prop)).integrable_of_hasCompactSupport (hcs n).mul_right
 have hwc n:aAh (w n):=hrc.continuous_convolution_right
  (aG0 ℝ ℝ) (hu n).continuous.locallyIntegrable hr
 obtain ⟨B,hB⟩:∃ B,∀ n x,|w n x|≤ B:=by
  refine ⟨C+∫ x,ρ.normed μ x^2 ∂μ,λn x=>?_⟩
  have hx:∫ t,ρ.normed μ (x-t)^2 ∂μ=∫ t,ρ.normed μ t^2 ∂μ:=
   integral_sub_left_eq_self (λt=>ρ.normed μ t^2) μ x
  have hxi:aAx (λt=>ρ.normed μ (x-t)^2) μ:=hr2.comp_sub_left x
  calc
   |w n x|≤ ∫ t,|u n t*ρ.normed μ (x-t)| ∂μ:=abs_integral_le_integral_abs
   _≤ ∫ t,(u n t^2+ρ.normed μ (x-t)^2) ∂μ:=
    aDd (hwi n x).abs ((hu2 n).add hxi) λt=>by
     dsimp only
     rw[abs_le];constructor<;>nlinarith[aEz (u n t-ρ.normed μ (x-t)),aEz (u n t+ρ.normed μ (x-t)),aEz (u n t),aEz (ρ.normed μ (x-t))]
   _≤ _:=by rw[aD9 (hu2 n) hxi,hx];linarith[h0 n]
 have hw0 n x (hx:x∉K+aJ6 (0:E) δ):w n x=0:=by
  refine integral_eq_zero_of_ae (.of_forall λt=>?_)
  by_contra h
  obtain ⟨h1,h2⟩:=mul_ne_zero_iff.1 h
  have h3:x-t∈support (ρ.normed μ):=h2
  rw[ρ.support_normed_eq] at h3
  exact hx ⟨t,hs n (aF6 _ h1),x-t,Metric.ball_subset_closedBall h3,by simp⟩
 have hKc:aAz (K+aJ6 (0:E) δ):=hK.add (isCompact_closedBall _ _)
 have hlim x:∃ l,aBh (λn=>w (φ n) x) aBw (𝓝 l):=by
  have hg:aBa (λt=>ρ.normed μ (x-t)) 2 μ:=
   Continuous.memLp_of_hasCompactSupport (by fun_prop)
    (hrc.comp_homeomorph (Homeomorph.subLeft x))
  refine ⟨a hg.toLp,?_⟩
  have h:=((WeakDual.eval_continuous hg.toLp).tendsto a).comp ha
  refine h.congr λn=>?_
  exact hin (hL (φ n)) hg
 have hT:aBh (λp:ℕ×ℕ=>∫ x,(w (φ p.1) x-w (φ p.2) x)^2 ∂μ) aBw
   (𝓝 (∫ _,(0:ℝ) ∂μ)):=by
  refine tendsto_integral_filter_of_dominated_convergence
   ((K+aJ6 (0:E) δ).indicator λ_=>(2*B)^2)
   (.of_forall λp=>(((hwc _).sub (hwc _)).pow 2).aestronglyMeasurable)
   (.of_forall λp=>.of_forall λx=>?_)
   ((integrable_indicator_iff hKc.measurableSet).2 (integrableOn_const hKc.measure_lt_top.ne)) (.of_forall λx=>?_)
  ·by_cases hx:x∈K+aJ6 (0:E) δ
   ·rw[indicator_of_mem hx,aJp,abs_pow]
    refine aEp (aBm _) ((aBp _ _).trans ?_) 2
    linarith[hB (φ p.1) x,hB (φ p.2) x]
   ·simp[hw0 _ x hx,indicator_of_notMem hx]
  ·obtain ⟨l,hl⟩:=hlim x
   have h:=((hl.comp tendsto_fst).sub (hl.comp tendsto_snd)).pow 2
   rw[prod_atTop_atTop_eq] at h
   simpa using h
 rw[integral_zero] at hT
 obtain ⟨⟨N,M⟩,hN⟩:=eventually_atTop.1 ((tendsto_order.1 hT).2 (ε/2) (by positivity))
 refine ⟨max N M,λi hi j hj=>?_⟩
 have h2:=hN (i,j) ⟨(aDt _ _).trans hi,(aDu _ _).trans hj⟩
 have hD:∫ x,‖aCp ℝ (λx=>u (φ i) x-u (φ j) x) x‖^2 ∂μ≤ 4*C:=by
  calc
   _≤ ∫ x,(2*‖aCp ℝ (u (φ i)) x‖^2+2*‖aCp ℝ (u (φ j)) x‖^2) ∂μ:=by
     refine aDe (.of_forall λ_=>aEz _)
      (((hd2 _).const_mul 2).add ((hd2 _).const_mul 2)) (.of_forall λx=>?_)
     dsimp only
     rw[fderiv_fun_sub ((hu _).differentiable aEk x) ((hu _).differentiable aEk x)]
     have:=aEp (aEg _)
      (aEi (aCp ℝ (u (φ i)) x) (aCp ℝ (u (φ j)) x)) 2
     nlinarith[aEz (‖aCp ℝ (u (φ i)) x‖-‖aCp ℝ (u (φ j)) x‖)]
   _≤ _:=by
     rw[aD9 ((hd2 _).const_mul 2) ((hd2 _).const_mul 2),aDb,aDb]
     linarith[h1 (φ i),h1 (φ j)]
 have h3:=uZ μ ((hu (φ i)).sub (hu (φ j))) ((hcs (φ i)).sub (hcs (φ j))) hD ρ
 have h4:∀ x,∫ t,(u (φ i) t-u (φ j) t)*ρ.normed μ (x-t) ∂μ =
   w (φ i) x-w (φ j) x:=λx=>by
  simp_rw[sub_mul];exact aDg (hwi _ x) (hwi _ x)
 simp only[h4] at h3
 have h5:ρ.rOut=δ:=rfl
 rw[h5] at h3
 linarith
end Rellich
end OMA.aG
end
section
open Matrix
open scoped Kronecker
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def vO(g:Ku n M)[aB1 g.aB]:aC n M →ₗ[ℝ] Lp ℝ 2 g.aB×Lp ℝ 2 g.aB:=
 (cF g.aB).prod (dA g)
abbrev aK(g:Ku n M)[aB1 g.aB]:Submodule ℝ (Lp ℝ 2 g.aB×Lp ℝ 2 g.aB):=
 (aHv (vO g)).topologicalClosure
def toW(g:Ku n M)[aB1 g.aB]:aC n M →ₗ[ℝ] aK g:=
 (vO g).codRestrict _ λv=>Submodule.le_topologicalClosure _ ⟨v,rfl⟩
def aL(g:Ku n M)[aB1 g.aB]:aK g →L[ℝ] Lp ℝ 2 g.aB:=
 (ContinuousLinearMap.fst ℝ _ _).comp (aK g).subtypeL
def lapW(g:Ku n M)[aB1 g.aB]:aK g →L[ℝ] Lp ℝ 2 g.aB:=
 (ContinuousLinearMap.snd ℝ _ _).comp (aK g).subtypeL
lemma cC(g:Ku n M)[aB1 g.aB]
  (v:aC n M):aL g (toW g v)=cF g.aB v:=rfl
lemma kZ(g:Ku n M)[aB1 g.aB]
  (v:aC n M):lapW g (toW g v)=dA g v:=rfl
lemma xZ(g:Ku n M)[aB1 g.aB]
  (v:aC n M) :
  ‖toW g v‖=max ‖cF g.aB v‖ ‖dA g v‖:=rfl
instance aA4 (g:Ku n M) [aB1 g.aB] :
  aAb (aK g):=
 (Submodule.isClosed_topologicalClosure _).completeSpace_coe
lemma bU(g:Ku n M)[aB1 g.aB]:aAl (toW g):=by
 intro x
 rw[aJ8]
 intro ε hε
 have hx:x.1∈closure (aHv (vO g):Set _):=x.2
 obtain ⟨_,⟨v,rfl⟩,hv⟩:=Metric.mem_closure_iff.1 hx ε hε
 exact ⟨toW g v,⟨v,rfl⟩,hv⟩
def qH(n:ℕ):Prop:=∀ {K:Set (aA n)},aAz K→∀ {C:ℝ}
  (u:ℕ→ aA n→ℝ),(∀ k,aAe ℝ 1 (u k))→(∀ k,aF9 (u k)⊆K) →
  (∀ k,∫ x,(u k x)^2≤ C)→(∀ k,∫ x,‖aCp ℝ (u k) x‖^2≤ C) →
  ∃ φ:ℕ→ℕ,aBf φ∧∀ ε > 0,∃ N,∀ i ≥ N,∀ j ≥ N,
   ∫ x,(u (φ i) x-u (φ j) x)^2< ε
lemma pE{X:Type*}[aB8 X]{μ:aB9 X}{f k:X→ℝ}(hf:aBa f 2 μ)(hk:aBa k 2 μ):dist (hf.toLp f) (hk.toLp k)^2=∫ x,(f x-k x)^2 ∂μ:=by
 rw[aCh,←aJ4,kB]
 rfl
lemma tV(hR:qH n)(g:Ku n M)[aB1 g.aB](u:ℕ→ aC n M){C:ℝ}(hb:∀ k,‖toW g (u k)‖≤ C):∃ φ:ℕ→ℕ,aBf φ∧CauchySeq λk=>cF g.aB (u (φ k)):=by
 obtain ⟨P⟩:=nH (n:=n) (M:=M)
 let w (c:M) (k:ℕ):=cN (n:=n) c (P.χ c*(u k).1)
 have hw (c:M) (k:ℕ):aAh (w c k)∧aAt (w c k):=
  iU c (P.supp c) subset_rfl (P.smooth c).continuous (u k).2.continuous
 have hwd (c:M) (k:ℕ):aAe ℝ ∞ (w c k):=by
  have h1:aT (n:=n) (P.χ c*(u k).1):=λc'=>(P.smooth c c').mul ((u k).2 c')
  exact jE c h1 ((closure_mono λx hx=>left_ne_zero_of_mul hx).trans (P.supp c))
 have hwL (c:M) (k:ℕ):aBa (w c k) 2 volume:=
  (hw c k).1.memLp_of_hasCompactSupport (hw c k).2
 have hC:0≤ C:=(aEg _).trans (hb 0)
 have hi {k:M→ℝ} (hk:aAh k):aAx k g.aB:=
  hk.integrable_of_hasCompactSupport (aHf _)
 have hu2 (k:ℕ):∫ x,(u k).1 x^2 ∂g.aB≤ C ^2:=by
  rw[←kB g.aB (aR (u k).2.continuous)]
  exact aEp (aEg _) ((aDt _ _).trans (hb k)) 2
 have hL2 (k:ℕ):∫ x,aJ g (u k).1 x^2 ∂g.aB≤ C ^2:=by
  rw[←kB g.aB (aR (aQ g (u k).2))]
  exact aEp (aEg _) ((aDu _ _).trans (hb k)) 2
 have hgr (k:ℕ):∫ x,(bF g (u k).1 x+(u k).1 x^2) ∂g.aB≤ 2*C ^2:=by
  have huc:=(u k).2.continuous
  have hLc:=aQ g (u k).2
  have hs1:aAh λx=>(u k).1 x^2:=huc.pow 2
  have hs2:aAh λx=>aJ g (u k).1 x^2:=hLc.pow 2
  rw[aD9 (hi (kY g (u k).2).1) (hi hs1),mW g (u k).2]
  have h1:∫ x,(u k).1 x*aJ g (u k).1 x ∂g.aB ≤
    ∫ x,((u k).1 x^2+aJ g (u k).1 x^2)/2 ∂g.aB:=
   aDd (hi (huc.mul hLc)) (hi (((huc.pow 2).add (hLc.pow 2)).div_const 2)) λx=>by
    have:=aEz ((u k).1 x-aJ g (u k).1 x)
    simp only
    linarith
  rw[integral_div,aD9 (hi hs1) (hi hs2)] at h1
  linarith[hu2 k,hL2 k]
 obtain ⟨φ,hφ,hlim⟩:=rQ P.S (λc k=>(hwL c k).toLp (w c k)) (by
  intro c ψ hψ
  obtain ⟨E,hE,hEb⟩:=sE g c (P.smooth c) (P.supp c)
  have hK:aAz (aBy (aA n) c '' aF9 (P.χ c)):=
   (aDl _).isCompact.image_of_continuousOn
    ((aBy (aA n) c).continuousOn.mono (P.supp c))
  obtain ⟨φ,hφ,hcau⟩:=hR hK (C:=E*(2*C ^2)) (λk=>w c (ψ k))
   (λk=>(hwd c _).of_le (by simp)) (λk=>(hEb _ (u (ψ k)).2).1)
   (λk=>((hEb _ (u (ψ k)).2).2.1).trans
    (aE6 ((hu2 _).trans (by nlinarith[aEz C])) hE))
   (λk=>((hEb _ (u (ψ k)).2).2.2).trans (aE6 (hgr _) hE))
  have h1:CauchySeq λk=>(hwL c (ψ (φ k))).toLp (w c (ψ (φ k))):=by
   refine Metric.cauchySeq_iff.2 λε hε=>?_
   obtain ⟨N,hN⟩:=hcau (ε^2) (by positivity)
   refine ⟨N,λi hi j hj=>lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
   rw[pE]
   exact hN i hi j hj
  obtain ⟨x,hx⟩:=cauchySeq_tendsto_of_complete h1
  exact ⟨x,φ,hφ,hx⟩)
 refine ⟨φ,hφ,?_⟩
 choose D hD hDb using wL g P
 have hbd (i j:ℕ):dist (cF g.aB (u i)) (cF g.aB (u j))^2 ≤
   ∑ c∈P.S,D c*dist ((hwL c i).toLp (w c i)) ((hwL c j).toLp (w c j))^2:=by
  have h1:=pE (μ:=g.aB) (aR (u i).2.continuous)
   (aR (u j).2.continuous)
  refine h1.le.trans ?_
  have h2 (x:M):((u i).1 x-(u j).1 x)^2 =
    ∑ c∈P.S,(P.χ c x*(u i-u j).1 x)^2:=by
   simp only[aEb,←aH1,P.sum_sq x,one_mul]
   rfl
  simp only[h2]
  have hcf (c:M):aAh λx=>(P.χ c x*(u i-u j).1 x)^2:=
   ((P.smooth c).continuous.mul (u i-u j).2.continuous).pow 2
  rw[aDc _ λc _=>hi (hcf c)]
  refine aH0 λc _=>(hDb c _ (u i-u j).2).trans (le_of_eq ?_)
  rw[pE]
  congr 1
  refine aDa (aGj λz=>?_)
  simp only[w,cN,indicator]
  split_ifs
  ·simp only[aHa,aJg]
   change (_*((u i).1 _-(u j).1 _))^2=_
   ring
  ·simp
 rw[cauchySeq_iff_tendsto_dist_atTop_0]
 have h1:aBh (λp:ℕ×ℕ=>∑ c∈P.S,D c *
   dist ((hwL c (φ p.1)).toLp (w c (φ p.1))) ((hwL c (φ p.2)).toLp (w c (φ p.2)))^2)
   aBw (𝓝 (∑ c∈P.S,D c*0^2)):=by
  refine tendsto_finsetSum _ λc hc=>?_
  obtain ⟨x,hx⟩:=hlim c hc
  exact ((cauchySeq_iff_tendsto_dist_atTop_0.1 hx.cauchySeq).pow 2).const_mul _
 simp only[ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,aGx] at h1
 have h2:=h1.sqrt
 rw[Real.sqrt_zero] at h2
 exact squeeze_zero (λ_=>dist_nonneg) (λp=>aJn (hbd _ _)) h2
lemma lT(hR:qH n)(g:Ku n M)[aB1 g.aB]:aB0 (aL g):=by
 refine (isCompactOperator_iff_isCompact_closure_image_closedBall (aL g).toLinearMap aEl).2 (IsSeqCompact.isCompact λy hy=>?_)
 have hex (k:ℕ):∃ u:aC n M,‖toW g u‖≤ 2 ∧
   dist (y k) (cF g.aB u)< 2/((k:ℝ)+1):=by
  have hk:(0:ℝ)< 1/((k:ℝ)+1):=by positivity
  have hk1:1/((k:ℝ)+1)≤ 1:=by
   rw[aCk (by positivity)]
   linarith[(Nat.cast_nonneg k:(0:ℝ)≤ k)]
  obtain ⟨_,⟨w,hw,rfl⟩,h1⟩:=Metric.mem_closure_iff.1 (hy k) _ hk
  obtain ⟨_,⟨u,rfl⟩,h2⟩:=Metric.mem_closure_iff.1 (bU g w) _ hk
  have h3:‖w‖≤ 1:=by simpa using hw
  refine ⟨u,?_,?_⟩
  ·have:=norm_le_norm_add_norm_sub' (toW g u) w
   rw[←aCh,dist_comm] at this
   linarith
  ·have h4:dist (aL g w) (aL g (toW g u))≤ dist w (toW g u):=aDt _ _
   have h5:=dist_triangle (y k) (aL g w) (aL g (toW g u))
   have h6:dist (y k) (aL g w)< 1/((k:ℝ)+1):=h1
   rw[cC] at h4 h5
   calc
    _≤ _:=h5
    _< 1/((k:ℝ)+1)+1/((k:ℝ)+1):=by linarith
    _=_:=by ring
 choose u hu hyu using hex
 obtain ⟨φ,hφ,hc⟩:=tV hR g u hu
 obtain ⟨x,hx⟩:=cauchySeq_tendsto_of_complete hc
 have h0:aBh (λk=>dist (y (φ k)) (cF g.aB (u (φ k)))) aBw (𝓝 0):=by
  have h1:aBh (λk:ℕ=>2/((k:ℝ)+1)) aBw (𝓝 0):=
   tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact squeeze_zero (λ_=>dist_nonneg) (λk=>(hyu (φ k)).le)
   (h1.comp hφ.tendsto_atTop)
 have hy':aBh (y∘ φ) aBw (𝓝 x):=(tendsto_iff_of_dist h0).2 hx
 exact ⟨x,isClosed_closure.mem_of_tendsto hy' (aGj λk=>hy (φ k)),
  φ,hφ,hy'⟩
lemma oE(n:ℕ):qH n:=λhK _ u hu hs h0 h1 =>
 xY volume hK u hu hs h0 h1
end OMA.aG
end
section
open Matrix
namespace OMA.aG
open OMA.aF OMA.aI
section MulOp
variable {X:Type*}[aBi X][aAa X][aB8 X][aA8 X](μ:aB9 X)[aB1 μ]
lemma dE(d:C(X,ℝ))(f:Lp ℝ 2 μ):aBa (λx=>d x*f x) 2 μ:=
 (Lp.memLp f).of_le_mul (c:=‖d‖)
  (d.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  (aGj λx=>by
   rw[aEf]
   exact aE7 (d.norm_coe_le_norm x) (aEg _))
def aS:C(X,ℝ) →L[ℝ] Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ:=
 LinearMap.mkContinuous₂ (aHt ℝ (λd f=>(dE μ d f).toLp _)
  (λd d' f=>by
   apply Lp.ext
   filter_upwards[(dE μ (d+d') f).coeFn_toLp,(dE μ d f).coeFn_toLp,(dE μ d' f).coeFn_toLp,aHz ((dE μ d f).toLp _) ((dE μ d' f).toLp _)] with x h1 h2 h3 h4
   rw[h1,h4,aJf,h2,h3,ContinuousMap.add_apply,add_mul])
  (λa d f=>by
   apply Lp.ext
   filter_upwards[(dE μ (a•d) f).coeFn_toLp,(dE μ d f).coeFn_toLp,aI0 a ((dE μ d f).toLp _)] with x h1 h2 h3
   rw[h1,h3,aJi,h2,aGa,aEv,aEv,mul_assoc])
  (λd f f'=>by
   apply Lp.ext
   filter_upwards[(dE μ d (f+f')).coeFn_toLp,(dE μ d f).coeFn_toLp,(dE μ d f').coeFn_toLp,aHz ((dE μ d f).toLp _) ((dE μ d f').toLp _),aHz f f'] with x h1 h2 h3 h4 h5
   rw[h1,h4,aJf,h2,h3,h5,aJf,mul_add])
  (λa d f=>by
   apply Lp.ext
   filter_upwards[(dE μ d (a•f)).coeFn_toLp,(dE μ d f).coeFn_toLp,aI0 a ((dE μ d f).toLp _),aI0 a f] with x h1 h2 h3 h4
   rw[h1,h3,aJi,h2,h4,aJi,aEv,aEv]
   ring)) 1 λd f=>by
  rw[one_mul]
  refine aI1 ?_
  filter_upwards[(dE μ d f).coeFn_toLp] with x hx
  change ‖(dE μ d f).toLp _ x‖≤ _
  rw[hx,aEf]
  exact aE7 (d.norm_coe_le_norm x) (aEg _)
lemma gD(d:C(X,ℝ))(f:Lp ℝ 2 μ):aS μ d f =ᵐ[μ] λx=>d x*f x:=
 (dE μ d f).coeFn_toLp
def cL2:C(X,ℝ) →L[ℝ] Lp ℝ 2 μ:=aGb 2 μ ℝ
lemma qI(f:C(X,ℝ)):cL2 μ f=(aR f.continuous).toLp f:=by
 apply Lp.ext
 exact (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ f).trans (MemLp.coeFn_toLp _).symm
lemma dS(d f:C(X,ℝ)):aS μ d (cL2 μ f)=cL2 μ (d*f):=by
 apply Lp.ext
 rw[qI,qI]
 filter_upwards[gD μ d ((aR (μ:=μ) f.continuous).toLp f),(aR (μ:=μ) f.continuous).coeFn_toLp,(aR (μ:=μ) (d*f).continuous).coeFn_toLp] with x h1 h2 h3
 rw[h1,h2,h3,aG8]
lemma dT(f k:C(X,ℝ)):⟪cL2 μ f,cL2 μ k⟫_ℝ=∫ x,f x*k x ∂μ:=by
 rw[qI,qI]
 exact iF μ (aR f.continuous) (aR k.continuous)
lemma nI(d:C(X,ℝ))(f k:Lp ℝ 2 μ):⟪aS μ d f,k⟫_ℝ=⟪f,aS μ d k⟫_ℝ:=by
 rw[aHj,aHj]
 refine aDa ?_
 filter_upwards[gD μ d f,gD μ d k] with x h1 h2
 simp only[h1,h2,RCLike.inner_apply,conj_trivial]
 ring
end MulOp
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def dF(P:Cutoffs n M)(T:aC n M →ₗ[ℝ] C(M,ℝ))(δ:ℝ):Prop:=
 ∀ v,∀ c∈P.S,∀ x∈aF9 (P.χ c),|T v x|≤ δ *
  ‖aY (v.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)‖
def opW(g:Ku n M)[aB1 g.aB](T:aC n M →ₗ[ℝ] C(M,ℝ)):aK g →L[ℝ] Lp ℝ 2 g.aB:=
 ((cL2 g.aB).toLinearMap ∘ₗ T).extendOfNorm (toW g)
lemma gE(g:Ku n M)[aB1 g.aB](P:Cutoffs n M):∃ C:ℝ,0≤ C∧∀ (T:aC n M →ₗ[ℝ] C(M,ℝ)) (δ:ℝ),0≤ δ→ dF P T δ→(∀ v,opW g T (toW g v)=cL2 g.aB (T v))∧‖opW g T‖≤ C*δ:=by
 obtain ⟨C,hC,h⟩:=tU g P
 refine ⟨C,hC,λT δ hδ hT=>?_⟩
 have h1 (v:aC n M) :
   ‖((cL2 g.aB).toLinearMap ∘ₗ T) v‖≤ C*δ*‖toW g v‖:=by
  have h2:=h v.1 (T v) δ v.2 (T v).continuous hδ (hT v)
  have h3:‖cL2 g.aB (T v)‖=l2Size g.aB (T v):=by rw[qI,bR]
  have h4:‖dA g v‖=l2Size g.aB (aJ g v.1):=
   bR (aR (aQ g v.2))
  change ‖cL2 g.aB (T v)‖≤ _
  rw[h3]
  refine h2.trans (aE6 ?_ (aEa hC hδ))
  rw[←h4]
  exact aDu _ _
 exact ⟨λv=>aHp (bU g) ⟨_,h1⟩ v,
  aHu (bU g) (aEa hC hδ) h1⟩
lemma dJ(g:Ku n M)[aB1 g.aB]{Y:Type*}[aBb Y][aBc ℝ Y]{A B:aK g →L[ℝ] Y}(h:∀ v,A (toW g v)=B (toW g v)):A=B:=by
 refine DFunLike.coe_injective ((bU g).equalizer A.continuous B.continuous ?_)
 funext v
 exact h v
lemma jQ{F:Type*}[aBb F][aBc ℝ F]{f:ℝ→ F}{f':F}{C:ℝ}(hC:0≤ C)(h:∀ ε > 0,∀ᶠ t in 𝓝 (0:ℝ),‖f t-f 0-t•f'‖≤ C*(ε*|t|)):aAu f f' 0:=by
 rw[hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
 intro ε hε
 filter_upwards[h (ε/(C+1)) (by positivity)] with t ht
 have h4:C/(C+1)≤ 1:=by
  rw[aCk (by positivity)]
  linarith
 rw[aFc,aJp]
 calc
  _≤ _:=ht
  _=C/(C+1)*(ε*|t|):=by ring
  _≤ 1*(ε*|t|):=aE7 h4 (by positivity)
  _=_:=one_mul _
lemma qJ(g:Ku n M)[aB1 g.aB](P:Cutoffs n M){T:ℝ→ aC n M →ₗ[ℝ] C(M,ℝ)}{T':aC n M →ₗ[ℝ] C(M,ℝ)}{K:ℝ→ℝ}(hT:∀ᶠ t in 𝓝 0,dF P (T t) (K t)∧0≤ K t){K':ℝ}(hK':0≤ K')(hT':dF P T' K')(h:∀ ε > 0,∀ᶠ t in 𝓝 (0:ℝ),dF P (T t-T 0-t•T') (ε*|t|)):aAu (λt=>opW g (T t)) (opW g T') 0:=by
 obtain ⟨C,hC,hop⟩:=gE g P
 refine jQ (F:=aK g →L[ℝ] Lp ℝ 2 g.aB)
  (f:=λt=>opW g (T t)) (f':=opW g T') hC λε hε=>?_
 have h0:=hT.self_of_nhds
 filter_upwards[hT,h ε hε] with t ht h1
 have h2:0≤ ε*|t| := by positivity
 obtain ⟨e1,e2⟩:=hop _ _ h2 h1
 have h3:opW g (T t)-opW g (T 0)-t•opW g T'=opW g (T t-T 0-t•T'):=by
  refine dJ g λv=>?_
  simp only[_root_.sub_apply,_root_.smul_apply,e1,(hop _ _ ht.2 ht.1).1,(hop _ _ h0.2 h0.1).1,(hop _ _ hK' hT').1]
  rw[show (T t-T 0-t•T') v=T t v-T 0 v-t•T' v from rfl,map_sub,map_sub,map_smul]
 rw[h3]
 exact e2
end OMA.aG
end
section
open Matrix
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def dens(g₀ g:Ku n M)(x:M):ℝ:=
 √(aE (g.metric x (aBy (aA n) x x))).det /
  √(aE (g₀.metric x (aBy (aA n) x x))).det
lemma lA(g:Ku n M)(c:M){z:aA n}(hz:z∈(aBy (aA n) c).target):0< √(aE (g.metric c z)).det:=
 Real.sqrt_pos.2 (aN (g.symmetric c z hz) (g.positive c z hz)).det_pos
lemma eE(g₀ g:Ku n M)(c x:M)(hx:x∈(aBy (aA n) c).source):dens g₀ g x=√(aE (g.metric c (aBy (aA n) c x))).det/√(aE (g₀.metric c (aBy (aA n) c x))).det:=by
 have hx':=aE0 (aA n) x
 let D:=aCp ℝ (λz=>aBy (aA n) x ((aBy (aA n) c).symm z))
  (aBy (aA n) c x)
 have h1:=nE D (g.compatible c x x hx hx')
 have h0:=nE D (g₀.compatible c x x hx hx')
 have hD:|D.det| ≠ 0:=by
  intro h
  rw[h,zero_mul] at h1
  exact (lA g c ((aBy (aA n) c).map_source hx)).ne' h1
 rw[h1,h0,mul_div_mul_left _ _ hD,dens]
lemma fX(g:Ku n M)(c:M):aAj (λz=>√(aE (g.metric c z)).det) (aBy (aA n) c).target:=
 (((continuous_id.matrix_det).comp dD).comp_continuousOn (g.smooth c).continuousOn).sqrt
lemma mI(g₀ g:Ku n M):aAh (dens g₀ g):=by
 rw[aCc]
 intro c
 let e:=aBy (aA n) c
 have hc:c∈e.source:=aE0 (aA n) c
 have h1:aAj (λz=>√(aE (g.metric c z)).det /
   √(aE (g₀.metric c z)).det) e.target:=
  (fX g c).div (fX g₀ c)
   λz hz=>(lA g₀ c hz).ne'
 have h2:aAi (λx=>√(aE (g.metric c (e x))).det /
   √(aE (g₀.metric c (e x))).det) c:=
  aFp (g:=λz=>√(aE (g.metric c z)).det /
   √(aE (g₀.metric c z)).det) (f:=e)
   (h1.continuousAt (e.open_target.mem_nhds (e.map_source hc))) (e.continuousAt hc)
 refine h2.congr_of_eventuallyEq ?_
 filter_upwards[e.open_source.mem_nhds hc] with x hx using eE g₀ g c x hx
lemma jY(g₀ g:Ku n M)[aB1 g₀.aB][aB1 g.aB]{F:M→ℝ}(hF:aAh F):∫ x,F x ∂g.aB=∫ x,dens g₀ g x*F x ∂g₀.aB:=by
 obtain ⟨P⟩:=nH (n:=n) (M:=M)
 have hd:=mI g₀ g
 have hc (c:M):aAh λx=>P.χ c x^2*F x:=((P.smooth c).continuous.pow 2).mul hF
 have hc' (c:M):aAh λx=>P.χ c x^2*(dens g₀ g x*F x):=
  ((P.smooth c).continuous.pow 2).mul (hd.mul hF)
 have hsum (k:M→ℝ) (x:M):k x=∑ c∈P.S,P.χ c x^2*k x:=by rw[←aH1,P.sum_sq,one_mul]
 have hi {μ:aB9 M} [aB1 μ] {k:M→ℝ} (hk:Continuous k):Integrable k μ:=
  hk.integrable_of_hasCompactSupport (aHf _)
 have h1:∫ x,F x ∂g.aB=∑ c∈P.S,∫ x,P.χ c x^2*F x ∂g.aB:=by
  rw[←aDc _ λc _=>hi (hc c)]
  exact aDa (aGj (hsum F))
 have h2:∫ x,dens g₀ g x*F x ∂g₀.aB =
   ∑ c∈P.S,∫ x,P.χ c x^2*(dens g₀ g x*F x) ∂g₀.aB:=by
  rw[←aDc _ λc _=>hi (hc' c)]
  exact aDa (aGj (hsum λx=>dens g₀ g x*F x))
 rw[h1,h2]
 refine aGw rfl λc _=>?_
 have hz (x) (hx:x∉(aBy (aA n) c).source):P.χ c x=0:=
  aD3 λh=>hx (P.supp c h)
 have h3:=eS g c (hc c) λx hx=>by simp[hz x hx]
 have h4:=eS g₀ c (hc' c) λx hx=>by simp[hz x hx]
 refine h3.trans (aGi ?_ h4.symm)
 refine setIntegral_congr_fun (aBy (aA n) c).open_target.measurableSet λz hz=>?_
 have h5:=eE g₀ g c _ ((aBy (aA n) c).map_target hz)
 rw[(aBy (aA n) c).right_inv hz] at h5
 have h6:=(lA g₀ c hz).ne'
 simp only[jM,aP,h5]
 field_simp
def dP(g₀ g:Ku n M) :
  aC n M →ₗ[ℝ] C(M,ℝ) where
 toFun v:=⟨λx=>dens g₀ g x*aJ g v.1 x,
  (mI g₀ g).mul (aQ g v.2)⟩
 map_add' u v:=by
  ext x
  have h:=aC1 ((gJ g).map_add u v) x
  change dens g₀ g x*aJ g (u+v).1 x=dens g₀ g x*aJ g u.1 x +
   dens g₀ g x*aJ g v.1 x
  rw[show aJ g (u+v).1 x=aJ g u.1 x+aJ g v.1 x from h,mul_add]
 map_smul' a u:=by
  ext x
  have h:=aC1 ((gJ g).map_smul a u) x
  change dens g₀ g x*aJ g (a•u).1 x=a*(dens g₀ g x*aJ g u.1 x)
  rw[show aJ g (a•u).1 x=a*aJ g u.1 x from h]
  ring
def eM(A₀ A:aB6 (Fin n×Fin 2) (Fin n×Fin 2) ℝ) :
  aB6 (Fin n×Fin 2) (Fin n×Fin 2) ℝ:=(-(√A.det/√A₀.det)/2)•A⁻¹
lemma jR(a:ℝ)(z:aA n):aH (λ_:aA n=>a) z=0:=by
 have h:=aC1 (gL (n:=n) a) z
 rw[←cJ] at h
 ext i j
 exact aC1 h (j,i)
lemma cM(g:Ku n M){u:M→ℝ}(hu:aT (n:=n) u)(c x:M)
  (hx:x∈(aBy (aA n) c).source) :
  aJ g u x=-((aE (g.metric c (aBy (aA n) c x)))⁻¹*aH (u∘ (aBy (aA n) c).symm) (aBy (aA n) c x)).trace/2:=by
 rcases hu.test_or_const with h | ⟨a,rfl⟩
 ·rw[iS g h]
  exact dG g h c x hx
 ·have h1:aJ g (λ_:M=>a) x=0:=eH g a x _
  rw[h1,show (λ_:M=>a)∘ (aBy (aA n) c).symm=λ_=>a from rfl,
   jR]
  simp
lemma iX(g₀ g:Ku n M)(v:aC n M)(c x:M)(hx:x∈(aBy (aA n) c).source):dP g₀ g v x=(eM (aE (g₀.metric c (aBy (aA n) c x))) (aE (g.metric c (aBy (aA n) c x)))*aH (v.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)).trace:=by
 change dens g₀ g x*aJ g v.1 x=_
 rw[cM g v.2 c x hx,eE g₀ g c x hx,eM,aIl,aIq,aEv]
 ring
lemma tW(B:aB6 (Fin n×Fin 2) (Fin n×Fin 2) ℝ)(f:aA n→ℝ)(z:aA n):|(B*aH f z).trace|≤ (∑ i,∑ j,|B i j|)*‖aY f z‖:=by
 rw[←cJ]
 simp only[aIn,aI6,aIa,aH1]
 refine (aGo _ _).trans (aH0 λi _=>?_)
 refine (aGo _ _).trans (aH0 λj _=>?_)
 rw[aBl]
 exact aE6 (aEe (aH f z).vec (i,j)) (aBm _)
lemma yW(g₀ g:Ku n M)[aB1 g₀.aB][aB1 g.aB](u v:aC n M)(hsym:∫ x,aJ g u.1 x*v.1 x ∂g.aB=∫ x,u.1 x*aJ g v.1 x ∂g.aB):∫ x,dP g₀ g u x*v.1 x ∂g₀.aB=∫ x,u.1 x*dP g₀ g v x ∂g₀.aB:=by
 have hc1:aAh λx=>aJ g u.1 x*v.1 x:=
  (aQ g u.2).mul v.2.continuous
 have hc2:aAh λx=>u.1 x*aJ g v.1 x:=
  u.2.continuous.mul (aQ g v.2)
 rw[jY g₀ g hc1,jY g₀ g hc2] at hsym
 refine (aDa (aGj λx=>?_)).trans
  (hsym.trans (aDa (aGj λx=>?_)))
 ·change dens g₀ g x*aJ g u.1 x*v.1 x=dens g₀ g x*(aJ g u.1 x*v.1 x)
  ring
 ·change dens g₀ g x*(u.1 x*aJ g v.1 x)=u.1 x*(dens g₀ g x*aJ g v.1 x)
  ring
lemma pF(g:Ku n M)[aB1 g.aB](u v:aC n M):∫ x,aJ g u.1 x*v.1 x ∂g.aB=∫ x,u.1 x*aJ g v.1 x ∂g.aB:=by
 have hconst (a:ℝ) (w:aC n M) (hw:w.1=λ_=>a)
   (k:aC n M) :
   ∫ x,aJ g w.1 x*k.1 x ∂g.aB=∫ x,w.1 x*aJ g k.1 x ∂g.aB:=by
  have h1:∀ x,aJ g w.1 x=0:=λx=>by
   rw[hw]
   exact eH g a x _
  have h2:∀ x,w.1 x=a:=aC1 hw
  simp only[h1,h2,zero_mul,integral_zero,aDb]
  rw[iK g k.2,mul_zero]
 rcases u.2.test_or_const with hu | ⟨a,ha⟩
 ·rcases v.2.test_or_const with hv | ⟨b,hb⟩
  ·have h1:=iT g hu.1 hv 0
   have h2:=iT g hv.1 hu 0
   have h3:gK g u.1 v.1=gK g v.1 u.1:=by
    funext x
    have hz:=(aBy (aA n) x).map_source (aE0 (aA n) x)
    have hA:=(aN (g.symmetric x _ hz) (g.positive x _ hz)).inv.isHermitian
    have e1:=fV (g.metric x (aBy (aA n) x x))
     (bV (n:=n) v.1 x) (bV (n:=n) u.1 x)
    have e2:=fV (g.metric x (aBy (aA n) x x))
     (bV (n:=n) u.1 x) (bV (n:=n) v.1 x)
    refine e1.trans (aGi ?_ e2.symm)
    rw[dotProduct_mulVec,←mulVec_transpose,dotProduct_comm]
    congr 2
   rw[h3,h2] at h1
   simp only[aF4,←iS g hu,←iS g hv] at h1
   rw[←h1]
   exact aDa (aGj λx=>aE4 _ _)
  ·have h:=hconst b v hb u
   refine (aGi ?_ h.symm).trans ?_ <;>
    exact aDa (aGj λx=>aE4 _ _)
 ·exact hconst a u ha v
end OMA.aG
end
section
open Matrix
namespace OMA.aG
lemma rR{X Y:Type*}[aBb X][aBc ℝ X][aBb Y][aBc ℝ Y]{U:Set (ℝ×X)}(hU:aB3 U){Ψ:ℝ×X→ Y}(hΨ:aAg ℝ 1 Ψ U){K:Set X}(hK:aAz K)(hKU:∀ x∈K,((0:ℝ),x)∈U){ε:ℝ}(hε:0< ε):∀ᶠ t in 𝓝 (0:ℝ),∀ x∈K,‖Ψ (t,x)-Ψ (0,x)-t•aCp ℝ Ψ (0,x) (1,0)‖≤ ε*|t| := by
 let F':ℝ×X→ Y:=λp=>aCp ℝ Ψ p (1,0)
 have hF:aAj F' U:=
  (hΨ.continuousOn_fderiv_of_isOpen hU aDw).clm_apply aC8
 have h1:∀ᶠ t in 𝓝 (0:ℝ),∀ x∈K,(t,x)∈U∧‖F' (t,x)-F' (0,x)‖≤ ε:=by
  refine hK.eventually_forall_of_forall_eventually λx hx=>?_
  have h2:aAi F' (0,x):=hF.continuousAt (hU.mem_nhds (hKU x hx))
  have h3:aAi (λp:ℝ×X=>((0:ℝ),p.2)) (0,x):=by fun_prop
  have h4:aAi (λp:ℝ×X=>F' (0,p.2)) (0,x):=
   aFp (g:=F') (f:=λp:ℝ×X=>((0:ℝ),p.2)) h2 h3
  have h5:aBh (λp:ℝ×X=>‖F' p-F' (0,p.2)‖) (𝓝 (0,x)) (𝓝 0):=by
   have h6:=(h2.sub h4).norm
   rw[aAi] at h6
   convert h6 using 2
   ·rfl
   ·rw[Pi.sub_apply,aF3,aEj]
  filter_upwards[hU.mem_nhds (hKU x hx),h5.eventually (aCx hε)] with p hp hp'
  exact ⟨hp,hp'⟩
 obtain ⟨r,hr,hball⟩:=Metric.eventually_nhds_iff_ball.1 h1
 filter_upwards[Metric.ball_mem_nhds (0:ℝ) hr] with t ht x hx
 have hd (s:ℝ) (hs:s∈aJ5 (0:ℝ) r) :
   HasDerivWithinAt (λs=>Ψ (s,x)-s•F' (0,x)) (F' (s,x)-F' (0,x))
    (aJ5 0 r) s:=by
  have h2:=((hΨ.contDiffAt (hU.mem_nhds (hball s hs x hx).1)).differentiableAt aEk).hasFDerivAt
  have h3:aAu (λs:ℝ=>(s,x)) ((1:ℝ),(0:X)) s:=
   (aD0 s).prodMk (aCz s x)
  have h4:=(h2.comp_hasDerivAt s h3).sub ((aD0 s).smul_const (F' (0,x)))
  refine HasDerivAt.hasDerivWithinAt ?_
  convert h4 using 1
  ·rfl
  ·rw[aEm]
 have h2:=(convex_ball (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le hd
  (λs hs=>(hball s hs x hx).2) (aJ7 hr) ht
 simpa[sub_right_comm] using h2
lemma qK{X Y:Type*}[aBb X][aBc ℝ X][aBb Y][aBc ℝ Y]{U:Set (ℝ×X)}(hU:aB3 U){Ψ:ℝ×X→ Y}(hΨ:aAg ℝ 1 Ψ U){K:Set X}(hK:aAz K)(hKU:∀ x∈K,((0:ℝ),x)∈U){D:X→ Y}(hD:∀ x∈K,aAu (λt=>Ψ (t,x)) (D x) 0){ε:ℝ}(hε:0< ε):∀ᶠ t in 𝓝 (0:ℝ),∀ x∈K,‖Ψ (t,x)-Ψ (0,x)-t•D x‖≤ ε*|t| := by
 filter_upwards[rR hU hΨ hK hKU hε] with t ht x hx
 have h1:=((hΨ.contDiffAt (hU.mem_nhds (hKU x hx))).differentiableAt aEk).hasFDerivAt.comp_hasDerivAt (0:ℝ)
  ((aD0 (0:ℝ)).prodMk (aCz (0:ℝ) x))
 rw[(hD x hx).unique h1]
 exact ht x hx
end OMA.aG
end
section
open Matrix
namespace OMA.aG
open OMA.aF OMA.aI
lemma fR{n:ℕ}{f k:aA n→ℝ}{z:aA n}(a:ℝ)(hf:aAf ℝ ∞ f z)(hk:aAf ℝ ∞ k z):aH (λx=>f x+a*k x) z=aH f z+a•aH k z:=by
 have hak:aAf ℝ ∞ (λx=>a*k x) z:=contDiffAt_const.mul hk
 have hev:aCp ℝ (λx=>f x+a*k x) =ᶠ[𝓝 z]
   λx=>aCp ℝ f x+a•aCp ℝ k x:=by
  have h1:aAf ℝ 1 f z:=hf.of_le (by simp)
  have h2:aAf ℝ 1 k z:=hk.of_le (by simp)
  filter_upwards[h1.eventually (by simp),h2.eventually (by simp)] with x hx1 hx2
  have d1:=hx1.differentiableAt aEk
  have d2:=hx2.differentiableAt aEk
  rw[aCt d1 (d2.const_mul a),aCs d2]
 have e1:aAm ℝ (aCp ℝ f) z:=
  (show aAf ℝ ∞ (aCp ℝ f) z from hf.fderiv_right (by simp)).differentiableAt (by simp)
 have e2:aAm ℝ (aCp ℝ k) z:=
  (show aAf ℝ ∞ (aCp ℝ k) z from hk.fderiv_right (by simp)).differentiableAt (by simp)
 have h2:aCp ℝ (aCp ℝ λx=>f x+a*k x) z =
   aCp ℝ (aCp ℝ f) z+a•aCp ℝ (aCp ℝ k) z:=by
  rw[hev.fderiv_eq]
  exact (e1.hasFDerivAt.add (e2.hasFDerivAt.const_smul a)).fderiv
 have h3:aV (λx=>f x+a*k x) z=aV f z+a•aV k z:=by simp only[aV,h2,map_add,map_smul]
 rw[←bE (hf.add hak),←bE hf,←bE hk,h3]
 rfl
lemma sF{n:ℕ}{f:aA n→ℝ}{z:aA n}(hf:aAf ℝ ∞ f z):(aH f z)ᵀ=aH f z:=by
 rw[←bE hf]
 ext i j
 change aV f z _ _=aV f z _ _
 have hs:=hf.isSymmSndFDerivAt (by
  rw[aE1]
  exact WithTop.coe_le_coe.mpr aDx)
 simp only[aV,cD]
 exact congrArg₂ (·+·) (hs _ _) (hs _ _)
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def qL(g:Ku n M)(u v:M→ℝ)(x:M):ℝ:=
 (aO g (λy=>u y+1*v y) x-aO g (λy=>u y+(-1)*v y) x)/4
lemma fB{u v:M→ℝ}(hu:aT (n:=n) u)
  (hv:aT (n:=n) v) (a:ℝ):aT (n:=n) λy=>u y+a*v y:=
 λc=>(hu c).add (contDiffOn_const.mul (hv c))
lemma rK(g:Ku n M){u v:M→ℝ}(hu:aT (n:=n) u)
  (hv:aT (n:=n) v):aAh (qL g u v):=
 ((dW g (fB hu hv 1)).1.sub (dW g (fB hu hv (-1))).1).div_const 4
lemma lB(g:Ku n M){u v:M→ℝ}(hu:aT (n:=n) u)
  (hv:aT (n:=n) v) (c x:M) (hx:x∈(aBy (aA n) c).source) :
  let e:=aBy (aA n) c
  let A:=(aE (g.metric c (e x)))⁻¹
  qL g u v x =
   (A*aH (u∘ e.symm) (e x)*A*aH (v∘ e.symm) (e x)).trace:=by
 intro e A
 have hz:e x∈e.target:=e.map_source hx
 have hp:=aN (g.symmetric c _ hz) (g.positive c _ hz)
 have hu':aAf ℝ ∞ (u∘ e.symm) (e x):=(hu c).contDiffAt (e.open_target.mem_nhds hz)
 have hv':aAf ℝ ∞ (v∘ e.symm) (e x):=(hv c).contDiffAt (e.open_target.mem_nhds hz)
 let K:=aH (u∘ e.symm) (e x)
 let L:=aH (v∘ e.symm) (e x)
 have h (a:ℝ):aO g (λy=>u y+a*v y) x =
   (A*(K+a•L)*A*(K+a•L)).trace:=by
  have hw:=fB hu hv a
  rw[(dW g hw).2 c x hx,←cJ,jJ hp (sF ((hw c).contDiffAt (e.open_target.mem_nhds hz)))]
  rw[show (λy=>u y+a*v y)∘ (aBy (aA n) c).symm =
   λz=>(u∘ e.symm) z+a*(v∘ e.symm) z from rfl,fR a hu' hv']
 have hcomm:(A*L*A*K).trace=(A*K*A*L).trace:=by rw[aIb (A*L),aIp,←aIb]
 rw[qL,h 1,h (-1)]
 change _=(A*K*A*L).trace
 simp only[aI9,aI3,aIf,aIl,aIo,aIq,aEv,hcomm]
 ring
def bM(g:Ku n M)(η v:M→ℝ)(x:M):ℝ:=
 -(1/2)*(aJ g η x*aJ g v x)+1/4*qL g η v x
lemma dL(g:Ku n M){η v:M→ℝ}(hη:aT (n:=n) η)
  (hv:aT (n:=n) v) (c x:M) (hx:x∈(aBy (aA n) c).source) :
  let e:=aBy (aA n) c
  let A:=(aE (g.metric c (e x)))⁻¹
  let H:=aH (η∘ e.symm) (e x)
  let B:aB6 (Fin n×Fin 2) (Fin n×Fin 2) ℝ:=
   (-(1/8:ℝ)*(A*H).trace)•A+(1/4:ℝ)•(A*H*A)
  bM g η v x=(B*aH (v∘ e.symm) (e x)).trace:=by
 intro e A H B
 change _=(((-(1/8:ℝ)*(A*H).trace)•A+(1/4:ℝ)•(A*H*A))*aH (v∘ e.symm) (e x)).trace
 rw[bM,cM g hη c x hx,cM g hv c x hx,lB g hη hv c x hx]
 simp only[aI3,aIl,aIo,aIq,aEv]
 ring
lemma lZ(g:Ku n M){η v:M→ℝ}(hη:aT (n:=n) η)
  (hv:aT (n:=n) v):bM g η v=bM g v η:=by
 funext x
 have hx:=aE0 (aA n) x
 rw[bM,bM,lB g hη hv x x hx,lB g hv hη x x hx,aE4 (aJ g η x),aIb (_*_),aIp,←aIb]
end OMA.aG
end
section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}
abbrev RMat(n:ℕ):=aB6 (Fin n×Fin 2) (Fin n×Fin 2) ℝ
def bX(A H:RMat n):RMat n:=
 (-(1/4:ℝ)*(A⁻¹*H).trace)•A⁻¹+(1/2:ℝ)•(A⁻¹*H*A⁻¹)
lemma nJ(A H:RMat n)(hA:0< A.det):aAu (λt:ℝ=>eM A (A+t•H)) (bX A H) 0:=by
 have hs:0< √A.det:=Real.sqrt_pos.2 hA
 have hF:aAf ℝ 1 (λt:ℝ=>A+t•H) 0:=
  contDiffAt_const.add (contDiffAt_id.smul aC2)
 have h0:A+(0:ℝ)•H=A:=by simp
 have hF':aAu (λt:ℝ=>A+t•H) H 0:=by exact (((aD0 (0:ℝ)).smul_const H).const_add A).congr_deriv (aEm ℝ H)
 have h1:=fH A H (isUnit_iff_ne_zero.2 hA.ne')
 have h2:=h1.sqrt (by simpa using hA.ne')
 have h3:aAu (λt:ℝ=>(A+t•H)⁻¹) (-(A⁻¹*H*A⁻¹)) 0:=by
  have e1:=(bK hF (by simpa using hA.ne')).differentiableAt aEk
  have e2:=kI hF (by simpa using hA.ne'.isUnit) 1
  have e4:aCp ℝ (λt:ℝ=>A+t•H) 0 1=H:=hF'.deriv
  refine e1.hasFDerivAt.hasDerivAt.congr_deriv (e2.trans ?_)
  rw[h0]
  exact aC0 (λB=>-(A⁻¹*B*A⁻¹)) e4
 have h4:=((h2.div_const √A.det).neg.div_const 2).smul h3
 refine h4.congr_deriv ?_
 simp only[h0,bX,Pi.neg_apply]
 have h5:√A.det*√A.det=A.det:=aJo hA.le
 have h6:√A.det/√A.det=1:=div_self hs.ne'
 have h7:-(A.det*(A⁻¹*H).trace/(2*√A.det)/√A.det)/2 =
   -(1/4:ℝ)*(A⁻¹*H).trace:=by
  field_simp
  rw[aJt hA.le]
  ring
 rw[h6,h7,smul_neg,←neg_smul,aBq]
 norm_num
lemma vA{K:Set (RMat n×RMat n)}(hK:aAz K)(hKp:∀ p∈K,0< p.1.det){ε:ℝ}(hε:0< ε):∀ᶠ t in 𝓝 (0:ℝ),∀ p∈K,‖eM p.1 (p.1+t•p.2)-eM p.1 p.1-t•bX p.1 p.2‖≤ ε*|t| := by
 let U:Set (ℝ×(RMat n×RMat n)):={q | 0< q.2.1.det∧0< (q.2.1+q.1•q.2.2).det}
 have hc1:aAe ℝ 1 λq:ℝ×(RMat n×RMat n)=>q.2.1:=by fun_prop
 have hc2:aAe ℝ 1 λq:ℝ×(RMat n×RMat n)=>q.2.1+q.1•q.2.2:=by fun_prop
 have hd1:aAe ℝ 1 λq:ℝ×(RMat n×RMat n)=>q.2.1.det:=
  contDiff_iff_contDiffAt.2 λq=>aW hc1.contDiffAt
 have hd2:aAe ℝ 1 λq:ℝ×(RMat n×RMat n)=>(q.2.1+q.1•q.2.2).det:=
  contDiff_iff_contDiffAt.2 λq=>aW hc2.contDiffAt
 have hU:aB3 U:=(aDm aCa hd1.continuous).inter
  (aDm aCa hd2.continuous)
 let Ψ:ℝ×(RMat n×RMat n)→ RMat n:=λq=>eM q.2.1 (q.2.1+q.1•q.2.2)
 have hΨ:aAg ℝ 1 Ψ U:=λq hq=>by
  have e1:=(hd1.contDiffAt (x:=q)).sqrt hq.1.ne'
  have e2:=(hd2.contDiffAt (x:=q)).sqrt hq.2.ne'
  exact (((e2.div e1 (Real.sqrt_pos.2 hq.1).ne').neg.div_const 2).smul (bK hc2.contDiffAt hq.2.ne')).contDiffWithinAt
 have hKU:∀ p∈K,((0:ℝ),p)∈U:=λp hp=>⟨hKp p hp,by simpa using hKp p hp⟩
 have hD:∀ p∈K,aAu (λt=>Ψ (t,p)) (bX p.1 p.2) 0:=
  λp hp=>nJ p.1 p.2 (hKp p hp)
 filter_upwards[qK hU hΨ hK hKU hD hε] with t ht p hp
 have h1:=ht p hp
 have h2:Ψ (0,p)=eM p.1 p.1:=
  aC0 (eM p.1) (by rw[aFf,aBu])
 exact le_of_eq_of_le (aC0 (λB=>‖Ψ (t,p)-B-t•bX p.1 p.2‖) h2.symm) h1
end OMA.aG
end
section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
lemma yX(B:RMat n):∑ i,∑ j,|B i j|≤ (aH5 (Fin n×Fin 2):ℝ)^2*‖B‖:=by
 have h (i j):|B i j|≤ ‖B‖:=aIh B
 calc
  ∑ i,∑ j,|B i j|≤ ∑ _i:Fin n×Fin 2,∑ _j:Fin n×Fin 2,‖B‖:=
    aH0 λi _=>aH0 λj _=>h i j
  _=_:=by
    simp only[Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
lemma dQ(P:Cutoffs n M){T:aC n M →ₗ[ℝ] C(M,ℝ)}{B:M→ aA n→ RMat n}{δ:ℝ}(hT:∀ v,∀ c∈P.S,∀ x∈aF9 (P.χ c),T v x=(B c (aBy (aA n) c x)*aH (v.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)).trace)(hB:∀ c∈P.S,∀ x∈aF9 (P.χ c),‖B c (aBy (aA n) c x)‖≤ δ):dF P T ((aH5 (Fin n×Fin 2):ℝ)^2*δ):=by
 intro v c hc x hx
 rw[hT v c hc x hx]
 refine (tW _ _ _).trans (aE7 ?_ (aEg _))
 exact (yX _).trans (aE6 (hB c hc x hx) (aEz _))
def bC(g:Ku n M)(η:aC n M) :
  aC n M →ₗ[ℝ] C(M,ℝ) where
 toFun v:=⟨bM g η.1 v.1,((continuous_const.mul ((aQ g η.2).mul (aQ g v.2))).add (continuous_const.mul (rK g η.2 v.2)))⟩
 map_add' u v:=by
  ext x
  have hx:=aE0 (aA n) x
  have hz:=(aBy (aA n) x).map_source hx
  have hd (w:aC n M):=(w.2 x).contDiffAt
   ((aBy (aA n) x).open_target.mem_nhds hz)
  have h:=fR 1 (hd u) (hd v)
  have h1:(u+v).1∘ (aBy (aA n) x).symm=λy =>
    (u.1∘ (aBy (aA n) x).symm) y +
     1*(v.1∘ (aBy (aA n) x).symm) y:=by
   funext y
   rw[one_mul]
   rfl
  change bM g η.1 (u+v).1 x=bM g η.1 u.1 x+bM g η.1 v.1 x
  rw[dL g η.2 (u+v).2 x x hx,dL g η.2 u.2 x x hx,dL g η.2 v.2 x x hx,h1,h,aEm,aI9,aIo]
 map_smul' a v:=by
  ext x
  have hx:=aE0 (aA n) x
  have hz:=(aBy (aA n) x).map_source hx
  have hd:=(v.2 x).contDiffAt ((aBy (aA n) x).open_target.mem_nhds hz)
  have h:=fR a (f:=λ_=>0) aC2 hd
  have h1:(a•v).1∘ (aBy (aA n) x).symm=λy =>
    (0:ℝ)+a*(v.1∘ (aBy (aA n) x).symm) y:=by
   funext y
   rw[aFc]
   rfl
  change bM g η.1 (a•v).1 x=a*bM g η.1 v.1 x
  rw[dL g η.2 (a•v).2 x x hx,dL g η.2 v.2 x x hx,h1,h,jR,aFc,aIf,aIq,aEv]
lemma dF.mono{P:Cutoffs n M}{T:aC n M →ₗ[ℝ] C(M,ℝ)}
  {δ δ':ℝ} (h:dF P T δ) (hδ:δ≤ δ'):dF P T δ':=λv c hc x hx =>
 (h v c hc x hx).trans (aE7 hδ (aEg _))
lemma cT(g:Ku n M)(c:M):aAj (λz=>aE (g.metric c z)) (aBy (aA n) c).target:=
 dD.comp_continuousOn (g.smooth c).continuousOn
lemma qM(g₀ g:Ku n M)(c:M):aAj (λz=>eM (aE (g₀.metric c z)) (aE (g.metric c z))) (aBy (aA n) c).target:=
 ((((fX g c).div (fX g₀ c) λ_ hz=>(lA g₀ c hz).ne').neg).div_const 2).smul (cE g c)
lemma bN{u:M→ℝ}(hu:aT (n:=n) u)(c:M) :
  aAj (aH (u∘ (aBy (aA n) c).symm))
   (aBy (aA n) c).target:=by
 intro z hz
 have h:=eR ((hu c).contDiffAt ((aBy (aA n) c).open_target.mem_nhds hz))
 have h2:aAi (λw i j=>aY (u∘ (aBy (aA n) c).symm) w
   (j,i)) z:=
  continuousAt_pi.2 λi=>continuousAt_pi.2 λj=>(aC9 (j,i)).continuousAt.comp h
 simp only[←cJ] at h2
 exact h2.continuousWithinAt
lemma dR(P:Cutoffs n M){B:M→ aA n→ RMat n}(hB:∀ c,aAj (B c) (aBy (aA n) c).target):∃ δ:ℝ,0≤ δ∧∀ c∈P.S,∀ x∈aF9 (P.χ c),‖B c (aBy (aA n) c x)‖≤ δ:=by
 have h (c:M):∃ C,∀ x∈aF9 (P.χ c),‖B c (aBy (aA n) c x)‖≤ C:=
  (aDl (P.χ c)).isCompact.exists_bound_of_continuousOn
   ((hB c).comp ((aBy (aA n) c).continuousOn.mono (P.supp c)) λx hx=>(aBy (aA n) c).map_source (P.supp c hx))
 choose C hC using h
 refine ⟨∑ c∈P.S,|C c|,aH2 λ_ _=>aBm _,λc hc x hx=>?_⟩
 exact ((hC c x hx).trans (aDp _)).trans
  (aGs (f:=λc=>|C c|) (λ_ _=>aBm _) hc)
lemma fJ(P:Cutoffs n M)(g₀ g:Ku n M):∃ δ:ℝ,0≤ δ∧dF P (dP g₀ g) δ:=by
 obtain ⟨δ,hδ,h⟩:=dR P (qM g₀ g)
 exact ⟨(aH5 (Fin n×Fin 2):ℝ)^2*δ,aEa (aEz _) hδ,dQ P (B:=λc z=>eM (aE (g₀.metric c z))
   (aE (g.metric c z)))
   (λv c _ x hx=>iX g₀ g v c x (P.supp c hx)) h⟩
lemma vB(A H V:RMat n):(((-(1/8:ℝ)*(A⁻¹*H).trace)•A⁻¹+(1/4:ℝ)•(A⁻¹*H*A⁻¹))*V).trace=(bX A ((1/2:ℝ)•H)*V).trace:=by
 simp only[bX,aIf,aIl,aI3,aIo,aIq,aEv]
 ring
lemma dC(g:Ku n M)(η v:aC n M)(c x:M)(hx:x∈(aBy (aA n) c).source):bC g η v x=(bX (aE (g.metric c (aBy (aA n) c x))) ((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x))*aH (v.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)).trace:=by
 have h:=dL g η.2 v.2 c x hx
 have h2:=vB (aE (g.metric c (aBy (aA n) c x)))
  (aH (η.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x))
  (aH (v.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x))
 exact aGi h h2
lemma uM(X Y Z L:RMat n)(t:ℝ):(X*L).trace-(Y*L).trace-t*(Z*L).trace=((X-Y-t•Z)*L).trace:=by simp only[aIm,aIl,aIr,aIq,aEv]
lemma gQ{U:Set (aA n)}{A H:aA n→ RMat n}(hi:aAj (λz=>(A z)⁻¹) U)(hH:aAj H U):aAj (λz=>bX (A z) (H z)) U:=by
 have h1:aAj (λz=>(A z)⁻¹*H z) U:=hi.mul hH
 have h2:aAj (λz=>((A z)⁻¹*H z).trace) U:=
  (continuous_id.matrix_trace).comp_continuousOn h1
 exact ((continuousOn_const.mul h2).smul hi).add ((h1.mul hi).const_smul (1/2:ℝ))
lemma sH{X:Type*}[aBi X]{K:Set X}(hK:aAz K){a h:X→ RMat n}(ha:aAj a K)(hh:aAj h K)(hp:∀ x∈K,0< (a x).det){ε:ℝ}(hε:0< ε):∀ᶠ t in 𝓝 (0:ℝ),∀ x∈K,‖eM (a x) (a x+t•h x)-eM (a x) (a x)-t•bX (a x) (h x)‖≤ ε*|t| := by
 have hcK:aAz ((λx=>(a x,h x)) '' K):=hK.image_of_continuousOn (ha.prodMk hh)
 have h1:=vA hcK (by
  rintro _ ⟨x,hx,rfl⟩
  exact hp x hx) hε
 filter_upwards[h1] with t ht x hx
 exact ht (a x,h x) (mem_image_of_mem (λx=>(a x,h x)) hx)
lemma rL(g:Ku n M)[aB1 g.aB](P:Cutoffs n M){T:ℝ→ aC n M →ₗ[ℝ] C(M,ℝ)}{T':aC n M →ₗ[ℝ] C(M,ℝ)}(A H:M→ aA n→ RMat n)(hA:∀ c,aAj (A c) (aBy (aA n) c).target)(hi:∀ c,aAj (λz=>(A c z)⁻¹) (aBy (aA n) c).target)(hH:∀ c,aAj (H c) (aBy (aA n) c).target)(hpos:∀ c,∀ z∈(aBy (aA n) c).target,0< (A c z).det)(hT:∀ t,∃ K:ℝ,0≤ K∧dF P (T t) K)(hTc:∀ᶠ t in 𝓝 (0:ℝ),∀ v,∀ c,∀ x∈(aBy (aA n) c).source,T t v x=(eM (A c (aBy (aA n) c x)) (A c (aBy (aA n) c x)+t•H c (aBy (aA n) c x))*aH (v.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)).trace)(hT':∀ v,∀ c,∀ x∈(aBy (aA n) c).source,T' v x=(bX (A c (aBy (aA n) c x)) (H c (aBy (aA n) c x))*aH (v.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)).trace):aAu (λt=>opW g (T t)) (opW g T') 0:=by
 choose K hK0 hK using hT
 obtain ⟨V,hV0,hV⟩:=dR P λc=>gQ (hi c) (hH c)
 refine qJ g P (T:=T) (T':=T') (K:=K)
  (aGj λt=>⟨hK t,hK0 t⟩)
  (K':=(aH5 (Fin n×Fin 2):ℝ)^2*V) (aEa (aEz _) hV0)
  (dQ P (B:=λc z=>bX (A c z) (H c z))
   (λv c _ x hx=>hT' v c x (P.supp c hx)) hV) λε hε=>?_
 obtain ⟨N,hN⟩:∃ N:ℝ,N=(aH5 (Fin n×Fin 2):ℝ)^2:=⟨_,rfl⟩
 have hN0:0≤ N:=hN ▸ aEz _
 have hun:∀ᶠ t in 𝓝 (0:ℝ),∀ c∈P.S,∀ x∈aF9 (P.χ c),
   ‖eM (A c (aBy (aA n) c x)) (A c (aBy (aA n) c x)+t•H c (aBy (aA n) c x)) -
    eM (A c (aBy (aA n) c x)) (A c (aBy (aA n) c x)) -
    t•bX (A c (aBy (aA n) c x)) (H c (aBy (aA n) c x))‖ ≤
    ε/(N+1)*|t| := by
  refine (aGl P.S).2 λc _=>?_
  have hm:MapsTo (aBy (aA n) c) (aF9 (P.χ c))
    (aBy (aA n) c).target:=
   λx hx=>(aBy (aA n) c).map_source (P.supp c hx)
  have hcc:=(aBy (aA n) c).continuousOn.mono (P.supp c)
  have hδ:0< ε/(N+1):=by positivity
  exact sH (aDl (P.χ c)).isCompact
   (a:=λx=>A c (aBy (aA n) c x))
   (h:=λx=>H c (aBy (aA n) c x)) ((hA c).comp hcc hm) ((hH c).comp hcc hm)
   (λx hx=>hpos c _ (hm hx)) hδ
 filter_upwards[hun,hTc] with t ht hGt
 have h0:=hTc.self_of_nhds
 have hb:=dQ P (T:=T t-T 0-t•T')
  (B:=λc z=>eM (A c z) (A c z+t•H c z)-eM (A c z) (A c z) -
   t•bX (A c z) (H c z)) (λv c _ x hx=>by
    have e0:=h0 v c x (P.supp c hx)
    rw[aFf,aBu] at e0
    have e1:(T t-T 0-t•T') v x=T t v x-T 0 v x-t*T' v x:=rfl
    rw[e1,hGt v c x (P.supp c hx),e0,hT' v c x (P.supp c hx)]
    exact uM _ _ _ _ _) ht
 refine hb.mono ?_
 rw[←hN]
 have h4:N/(N+1)≤ 1:=by
  rw[aCk (by positivity)]
  linarith
 calc
  N*(ε/(N+1)*|t|)=N/(N+1)*(ε*|t|):=by ring
  _≤ 1*(ε*|t|):=aE7 h4 (by positivity)
  _=_:=one_mul _
lemma iL(g:Ku n M)[aB1 g.aB](P:Cutoffs n M)(η:aC n M)(G:ℝ→ Ku n M)(hG:∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((G t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z)):aAu (λt=>opW g (dP g (G t))) (opW g (bC g η)) 0:=by
 refine rL g P (λc z=>aE (g.metric c z))
  (λc z=>(1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z)
  (cT g) (cE g)
  (λc=>(bN η.2 c).const_smul (1/2:ℝ))
  (λc z hz=>(aN (g.symmetric c z hz) (g.positive c z hz)).det_pos)
  (λt=>fJ P g (G t)) ?_
  (λv c x hx=>dC g η v c x hx)
 filter_upwards[hG] with t ht v c x hx
 rw[iX g (G t) v c x hx,ht c _ ((aBy (aA n) c).map_source hx)]
def fT(g₀ g:Ku n M):C(M,ℝ):=⟨dens g₀ g,mI g₀ g⟩
def cW(g:Ku n M)(η:aC n M):C(M,ℝ):=
 ⟨λx=>-(1/2:ℝ)*aJ g η.1 x,continuous_const.mul (aQ g η.2)⟩
lemma tX(A H:RMat n)(hA:0< A.det):aAu (λt:ℝ=>√(A+t•H).det/√A.det) ((1/2:ℝ)*(A⁻¹*H).trace) 0:=by
 have hs:0< √A.det:=Real.sqrt_pos.2 hA
 have h0:A+(0:ℝ)•H=A:=by simp
 have h1:=fH A H (isUnit_iff_ne_zero.2 hA.ne')
 have h2:=h1.sqrt (by simpa using hA.ne')
 refine (h2.div_const √A.det).congr_deriv ?_
 rw[h0]
 field_simp
 rw[aJt hA.le]
 ring
lemma tY{X:Type*}[aBi X]{K:Set X}(hK:aAz K){a h:X→ RMat n}(ha:aAj a K)(hh:aAj h K)(hp:∀ x∈K,0< (a x).det){ε:ℝ}(hε:0< ε):∀ᶠ t in 𝓝 (0:ℝ),∀ x∈K,‖√(a x+t•h x).det/√(a x).det-√(a x).det/√(a x).det-t•((1/2:ℝ)*((a x)⁻¹*h x).trace)‖≤ ε*|t| := by
 let U:Set (ℝ×(RMat n×RMat n)):={q | 0< q.2.1.det∧0< (q.2.1+q.1•q.2.2).det}
 have hc1:aAe ℝ 1 λq:ℝ×(RMat n×RMat n)=>q.2.1:=by fun_prop
 have hc2:aAe ℝ 1 λq:ℝ×(RMat n×RMat n)=>q.2.1+q.1•q.2.2:=by fun_prop
 have hd1:aAe ℝ 1 λq:ℝ×(RMat n×RMat n)=>q.2.1.det:=
  contDiff_iff_contDiffAt.2 λq=>aW hc1.contDiffAt
 have hd2:aAe ℝ 1 λq:ℝ×(RMat n×RMat n)=>(q.2.1+q.1•q.2.2).det:=
  contDiff_iff_contDiffAt.2 λq=>aW hc2.contDiffAt
 have hU:aB3 U:=(aDm aCa hd1.continuous).inter
  (aDm aCa hd2.continuous)
 let Ψ:ℝ×(RMat n×RMat n)→ℝ:=λq=>√(q.2.1+q.1•q.2.2).det/√q.2.1.det
 have hΨ:aAg ℝ 1 Ψ U:=λq hq=>by
  have e1:=(hd1.contDiffAt (x:=q)).sqrt hq.1.ne'
  have e2:=(hd2.contDiffAt (x:=q)).sqrt hq.2.ne'
  exact (e2.div e1 (Real.sqrt_pos.2 hq.1).ne').contDiffWithinAt
 have hcK:aAz ((λx=>(a x,h x)) '' K):=hK.image_of_continuousOn (ha.prodMk hh)
 have hpK:∀ p∈(λx=>(a x,h x)) '' K,0< p.1.det:=by
  rintro _ ⟨x,hx,rfl⟩
  exact hp x hx
 have hKU:∀ p∈(λx=>(a x,h x)) '' K,((0:ℝ),p)∈U:=
  λp hq=>⟨hpK p hq,by simpa using hpK p hq⟩
 have hD:∀ p∈(λx=>(a x,h x)) '' K,aAu (λt=>Ψ (t,p))
   ((1/2:ℝ)*(p.1⁻¹*p.2).trace) 0:=λp hq=>tX p.1 p.2 (hpK p hq)
 filter_upwards[qK hU hΨ hcK hKU hD hε] with t ht x hx
 have h1:=ht (a x,h x) (mem_image_of_mem (λx=>(a x,h x)) hx)
 have h2:Ψ (0,(a x,h x))=√(a x).det/√(a x).det:=by simp only[Ψ,aFf,aBu]
 rw[h2] at h1
 exact h1
lemma lI(g:Ku n M)(P:Cutoffs n M)(η:aC n M)(G:ℝ→ Ku n M)(hG:∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((G t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z)):aAu (λt=>fT g (G t)) (cW g η) 0:=by
 refine jQ aFd λε hε=>?_
 have hun:∀ᶠ t in 𝓝 (0:ℝ),∀ c∈P.S,∀ x∈aF9 (P.χ c),_:=
  (aGl P.S).2 λc _=>tY
   (aDl (P.χ c)).isCompact
   (a:=λx=>aE (g.metric c (aBy (aA n) c x)))
   (h:=λx=>(1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm)
    (aBy (aA n) c x))
   ((cT g c).comp ((aBy (aA n) c).continuousOn.mono (P.supp c)) λx hx=>(aBy (aA n) c).map_source (P.supp c hx))
   (((bN η.2 c).const_smul (1/2:ℝ)).comp ((aBy (aA n) c).continuousOn.mono (P.supp c)) λx hx=>(aBy (aA n) c).map_source (P.supp c hx))
   (λx hx=>(aN
    (g.symmetric c _ ((aBy (aA n) c).map_source (P.supp c hx)))
    (g.positive c _ ((aBy (aA n) c).map_source (P.supp c hx)))).det_pos) hε
 filter_upwards[hun,hG] with t ht hGt
 rw[one_mul]
 refine (aG9 _ (by positivity)).2 λx=>?_
 obtain ⟨c,hc,hx⟩:=P.cover x
 have hs:=P.supp c hx
 have hz:=(aBy (aA n) c).map_source hs
 have h1:=ht c hc x hx
 have h0:=hG.self_of_nhds c _ hz
 rw[aFf,aBu] at h0
 have e1:dens g (G t) x=_:=eE g (G t) c x hs
 have e2:dens g (G 0) x=_:=eE g (G 0) c x hs
 rw[hGt c _ hz] at e1
 rw[h0] at e2
 have e3:=cM g η.2 c x hs
 change ‖dens g (G t) x-dens g (G 0) x-t*(-(1/2:ℝ)*aJ g η.1 x)‖≤ _
 rw[e1,e2,e3]
 refine le_of_eq_of_le (aC0 _ ?_) h1
 rw[aIf,aIq,aEv,aEv]
 ring
lemma aA1(g:Ku n M)[aB1 g.aB](P:Cutoffs n M){T T':aC n M →ₗ[ℝ] C(M,ℝ)}{K K' δ:ℝ}(hK:0≤ K)(hK':0≤ K')(hδ:0≤ δ)(hT:dF P T K)(hT':dF P T' K')(h:dF P (T-T') δ):opW g (T-T')=opW g T-opW g T':=by
 obtain ⟨C,-,hop⟩:=gE g P
 refine dJ g λv=>?_
 rw[_root_.sub_apply,(hop _ _ hδ h).1,(hop _ _ hK hT).1,(hop _ _ hK' hT').1,LinearMap.sub_apply,map_sub]
lemma tB{X Y:Type*}[aBi X][aBb Y]{K:Set X}(hK:aAz K){a:X→ RMat n}(ha:aAj a K)(hp:∀ x∈K,0< (a x).det){F:RMat n→ RMat n→ Y}(hF:∀ A:RMat n,0< A.det→ aAi (λq:RMat n×RMat n=>F q.2 (q.2+q.1)) (0,A)){ε:ℝ}(hε:0< ε):∀ᶠ D in 𝓝 (0:RMat n),∀ x∈K,‖F (a x) (a x+D)-F (a x) (a x)‖≤ ε:=by
 have h1:∀ᶠ D in 𝓝 (0:RMat n),∀ A∈a '' K,‖F A (A+D)-F A A‖≤ ε:=by
  refine (hK.image_of_continuousOn ha).eventually_forall_of_forall_eventually ?_
  rintro _ ⟨x,hx,rfl⟩
  have h2:=hF (a x) (hp x hx)
  have h3:aAi (λp:RMat n×RMat n=>((0:RMat n),p.2)) (0,a x):=by fun_prop
  have h4:aAi (λp:RMat n×RMat n=>F p.2 (p.2+0)) (0,a x):=
   aFp (g:=λq:RMat n×RMat n=>F q.2 (q.2+q.1))
    (f:=λp:RMat n×RMat n=>((0:RMat n),p.2)) h2 h3
  have h6:aBh (λp:RMat n×RMat n=>‖F p.2 (p.2+p.1)-F p.2 (p.2+0)‖)
    (𝓝 (0,a x)) (𝓝 0):=by
   have h7:=(h2.tendsto.sub h4.tendsto).norm
   simp only[aF3,aEj] at h7
   exact h7
  filter_upwards[h6.eventually (aCx hε)] with p hq
  rwa[aBu] at hq
 filter_upwards[h1] with D hD x hx
 exact hD _ (mem_image_of_mem a hx)
lemma pV(A:RMat n)(hA:0< A.det):aAi (λq:RMat n×RMat n=>(q.2+q.1)⁻¹) (0,A):=by
 have hc:aAe ℝ 1 λq:RMat n×RMat n=>q.2+q.1:=by fun_prop
 exact (bK hc.contDiffAt (by simpa using hA.ne')).continuousAt
lemma kK(A:RMat n)(hA:0< A.det):aAi (λq:RMat n×RMat n=>√(q.2+q.1).det/√q.2.det) (0,A):=by
 have hc:aAh λq:RMat n×RMat n=>√(q.2+q.1).det:=
  ((continuous_snd.add aCb).matrix_det).sqrt
 have hc':aAh λq:RMat n×RMat n=>√q.2.det:=(continuous_snd.matrix_det).sqrt
 exact hc.continuousAt.div hc'.continuousAt (Real.sqrt_pos.2 hA).ne'
lemma oB(A:RMat n)(hA:0< A.det):aAi (λq:RMat n×RMat n=>eM q.2 (q.2+q.1)) (0,A):=
 ((kK A hA).neg.div_const 2).smul (pV A hA)
lemma mN{ι E:Type*}[aBb E]{l:aAp ι}{f:ι→ E}{a:E}(h:∀ ε > 0,∀ᶠ i in l,‖f i-a‖< ε):aBh f l (𝓝 a):=
 Metric.tendsto_nhds.2 λε hε=>(h ε hε).mono λ_ hi=>by rwa[aCh]
def eZ{ι:Type*}(P:Cutoffs n M)(l:aAp ι)(G:ι→ Ku n M)(g:Ku n M):Prop:=
 ∀ δ > 0,∀ᶠ i in l,∀ c∈P.S,∀ x∈aF9 (P.χ c),
  ‖aE ((G i).metric c (aBy (aA n) c x)) -
   aE (g.metric c (aBy (aA n) c x))‖< δ
lemma eZ.coef{ι Y:Type*}[aBb Y]{P:Cutoffs n M}{l:aAp ι}{G:ι→ Ku n M}{g:Ku n M}(h:eZ P l G g)(F:RMat n→ RMat n→ Y)(hF:∀ A:RMat n,0< A.det→ aAi (λq:RMat n×RMat n=>F q.2 (q.2+q.1)) (0,A)){ε:ℝ}(hε:0< ε):∀ᶠ i in l,∀ c∈P.S,∀ x∈aF9 (P.χ c),‖F (aE (g.metric c (aBy (aA n) c x))) (aE ((G i).metric c (aBy (aA n) c x)))-F (aE (g.metric c (aBy (aA n) c x))) (aE (g.metric c (aBy (aA n) c x)))‖≤ ε:=by
 have h1:∀ᶠ D in 𝓝 (0:RMat n),∀ c∈P.S,∀ x∈aF9 (P.χ c),
   ‖F (aE (g.metric c (aBy (aA n) c x)))
     (aE (g.metric c (aBy (aA n) c x))+D) -
    F (aE (g.metric c (aBy (aA n) c x)))
     (aE (g.metric c (aBy (aA n) c x)))‖≤ ε:=
  (aGl P.S).2 λc _=>tB
   (aDl (P.χ c)).isCompact
   (a:=λx=>aE (g.metric c (aBy (aA n) c x)))
   ((cT g c).comp ((aBy (aA n) c).continuousOn.mono (P.supp c)) λx hx=>(aBy (aA n) c).map_source (P.supp c hx))
   (λx hx=>(aN
    (g.symmetric c _ ((aBy (aA n) c).map_source (P.supp c hx)))
    (g.positive c _ ((aBy (aA n) c).map_source (P.supp c hx)))).det_pos) hF hε
 obtain ⟨δ,hδ,hb⟩:=Metric.eventually_nhds_iff.1 h1
 filter_upwards[h δ hδ] with i hi c hc x hx
 have h2:=hb (y:=aE ((G i).metric c (aBy (aA n) c x))-aE (g.metric c (aBy (aA n) c x)))
  (by rw[dist_zero_right];exact hi c hc x hx) c hc x hx
 rwa[add_sub_cancel] at h2
lemma wM{ι:Type*}{l:aAp ι}(P:Cutoffs n M)(g:Ku n M)[aB1 g.aB]{G:ι→ Ku n M}(h:eZ P l G g):aBh (λi=>opW g (dP g (G i))) l (𝓝 (opW g (dP g g))):=by
 obtain ⟨C,hC,hop⟩:=gE g P
 obtain ⟨K₀,hK₀,hb₀⟩:=fJ P g g
 refine mN (E:=aK g →L[ℝ] Lp ℝ 2 g.aB) λε hε=>?_
 obtain ⟨N,hN⟩:∃ N:ℝ,N=(aH5 (Fin n×Fin 2):ℝ)^2:=⟨_,rfl⟩
 have hN0:0≤ N:=hN ▸ aEz _
 have hCN:0≤ C*N:=aEa hC hN0
 have hε':0< ε/(2*(C*N+1)):=by positivity
 filter_upwards[h.coef eM oB hε'] with i hi
 obtain ⟨K,hK,hb⟩:=fJ P g (G i)
 have hd:=dQ P (T:=dP g (G i)-dP g g)
  (B:=λc z=>eM (aE (g.metric c z)) (aE ((G i).metric c z)) -
   eM (aE (g.metric c z)) (aE (g.metric c z)))
  (λv c _ x hx=>by
   have e1:(dP g (G i)-dP g g) v x=dP g (G i) v x-dP g g v x:=rfl
   rw[e1,iX g (G i) v c x (P.supp c hx),iX g g v c x (P.supp c hx),aIm,aIr]) hi
 rw[←hN] at hd
 have h0:0≤ N*(ε/(2*(C*N+1))):=mul_nonneg hN0 hε'.le
 rw[←aA1 g P hK hK₀ h0 hb hb₀ hd]
 refine (hop _ _ h0 hd).2.trans_lt ?_
 have h4:C*N/(C*N+1)≤ 1:=by
  rw[aCk (by positivity)]
  linarith
 calc
  C*(N*(ε/(2*(C*N+1))))=C*N/(C*N+1)*(ε/2):=by field_simp
  _≤ 1*(ε/2):=aE7 h4 (by positivity)
  _< ε:=by linarith
lemma wN{ι:Type*}{l:aAp ι}(P:Cutoffs n M)(g:Ku n M){G:ι→ Ku n M}(h:eZ P l G g):aBh (λi=>fT g (G i)) l (𝓝 (fT g g)):=by
 refine mN λε hε=>?_
 filter_upwards[h.coef (λA B=>√B.det/√A.det) kK (aCy hε)]
  with i hi
 refine lt_of_le_of_lt ?_ (half_lt_self hε)
 refine (aG9 _ (aCy hε).le).2 λx=>?_
 obtain ⟨c,hc,hx⟩:=P.cover x
 have h1:=hi c hc x hx
 change ‖dens g (G i) x-dens g g x‖≤ _
 rw[eE g (G i) c x (P.supp c hx),eE g g c x (P.supp c hx)]
 exact h1
lemma gW(g:Ku n M){u:M→ℝ}(hu:aT (n:=n) u)
  (x:M):0≤ bF g u x:=by
 have hx:=aE0 (aA n) x
 have hz:=(aBy (aA n) x).map_source hx
 rw[(kY g hu).2 x x hx]
 have h:=(aN (g.symmetric x _ hz) (g.positive x _ hz)).inv.posSemidef
 simpa using h.dotProduct_mulVec_nonneg _
lemma xJ{H:Type*}[aBb H][aAw ℝ H](a b:H){s:ℝ}(hs:0< s)(h1:0≤ ⟪a,b⟫_ℝ):max ‖a‖ ‖b‖≤ max 1 s⁻¹*‖b+s•a‖:=by
 have h3:‖b+s•a‖^2=‖b‖^2+2*(s*⟪a,b⟫_ℝ)+(s*‖a‖)^2:=by rw[norm_add_sq_real,aEt,aEq,aEh,aJp,aBn hs]
 have h4:0≤ s*⟪a,b⟫_ℝ:=aEa hs.le h1
 have h5:‖b‖≤ ‖b+s•a‖:=
  aDv (by nlinarith[aEz (s*‖a‖)]) (aEg _)
 have h6:s*‖a‖≤ ‖b+s•a‖:=
  aDv (by nlinarith[aEz ‖b‖]) (aEg _)
 refine max_le ?_ ?_
 ·calc
   ‖a‖=s⁻¹*(s*‖a‖):=by field_simp
   _≤ s⁻¹*‖b+s•a‖:=aE6 h6 (inv_nonneg.2 hs.le)
   _≤ _:=aE7 (aDu _ _) (aEg _)
 ·calc
   ‖b‖≤ 1*‖b+s•a‖:=by rwa[one_mul]
   _≤ _:=aE7 (aDt _ _) (aEg _)
lemma jZ(g:Ku n M)[aB1 g.aB]{s:ℝ}(hs:0< s)(v:aK g):‖v‖≤ max 1 s⁻¹*‖lapW g v+s•aL g v‖:=by
 have hcl:aAy {v:aK g | ‖v‖≤ max 1 s⁻¹*‖lapW g v+s•aL g v‖}:=
  isClosed_le continuous_norm (continuous_const.mul ((lapW g).continuous.add ((aL g).continuous.const_smul s)).norm)
 refine (bU g).induction_on (p:=λv=>‖v‖≤ max 1 s⁻¹ *
  ‖lapW g v+s•aL g v‖) v hcl λu=>?_
 have h1:0≤ ⟪cF g.aB u,dA g u⟫_ℝ:=by
  have h2:⟪cF g.aB u,dA g u⟫_ℝ =
    ∫ x,u.1 x*aJ g u.1 x ∂g.aB:=
   iF g.aB (aR u.2.continuous)
    (aR (aQ g u.2))
  rw[h2,←mW g u.2]
  exact aDf (gW g u.2)
 exact xJ _ _ hs h1
lemma rB(g:Ku n M)[aB1 g.aB](u v:aK g):⟪lapW g u,aL g v⟫_ℝ=⟪aL g u,lapW g v⟫_ℝ:=by
 refine (bU g).induction_on₂ (p:=λu v=>⟪lapW g u,aL g v⟫_ℝ =
  ⟪aL g u,lapW g v⟫_ℝ) ?_ (λa b=>?_) u v
 ·exact aDk
   (((lapW g).continuous.comp aCb).inner ((aL g).continuous.comp aCe))
   (((aL g).continuous.comp aCb).inner ((lapW g).continuous.comp aCe))
 ·rw[kZ,kZ,cC,cC]
  have h1:⟪dA g a,cF g.aB b⟫_ℝ =
    ∫ x,aJ g a.1 x*b.1 x ∂g.aB:=
   iF g.aB (aR (aQ g a.2))
    (aR b.2.continuous)
  have h2:⟪cF g.aB a,dA g b⟫_ℝ =
    ∫ x,a.1 x*aJ g b.1 x ∂g.aB:=
   iF g.aB (aR a.2.continuous)
    (aR (aQ g b.2))
  exact h1.trans ((pF g a b).trans h2.symm)
lemma qN(g:Ku n M)[aB1 g.aB]:∃ s:ℝ,0< s∧aH7 (lapW g+s•aL g):=by
 obtain ⟨s,hs,hd⟩:=lY g
 have hc:=jZ g hs
 have hK:(0:ℝ)≤ max 1 s⁻¹:=zero_le_one.trans (aDt _ _)
 have hemb:Topology.IsClosedEmbedding (lapW g+s•aL g):=
  ((lapW g+s•aL g).antilipschitz_of_bound (K:=⟨max 1 s⁻¹,hK⟩) (λv=>hc v)).isClosedEmbedding (lapW g+s•aL g).uniformContinuous
 refine ⟨s,hs,hemb.injective,λy=>?_⟩
 have h1:aAl (lapW g+s•aL g):=
  hd.mono (by rintro _ ⟨u,rfl⟩;exact ⟨toW g u,rfl⟩)
 have h2:=h1 y
 rwa[hemb.isClosed_range.closure_eq] at h2
lemma lO(g:Ku n M):fT g g=1:=by
 ext x
 have hz:=(aBy (aA n) x).map_source (aE0 (aA n) x)
 exact div_self (lA g x hz).ne'
lemma tZ(g:Ku n M)[aB1 g.aB](f:Lp ℝ 2 g.aB):aS g.aB 1 f=f:=by
 apply Lp.ext
 filter_upwards[gD g.aB 1 f] with x hx
 rw[hx,ContinuousMap.one_apply,one_mul]
lemma vP(g:Ku n M)[aB1 g.aB](P:Cutoffs n M):opW g (dP g g)=lapW g:=by
 obtain ⟨C,-,hop⟩:=gE g P
 obtain ⟨K,hK,hb⟩:=fJ P g g
 refine dJ g λv=>?_
 rw[(hop _ _ hK hb).1,kZ]
 have h1:dP g g v=⟨aJ g v.1,aQ g v.2⟩:=by
  ext x
  have h2:dens g g x=1:=aC0 (λf:C(M,ℝ)=>f x) (lO g)
  change dens g g x*aJ g v.1 x=aJ g v.1 x
  rw[h2,one_mul]
 rw[h1,qI]
 rfl
end OMA.aG
end
section
namespace OMA.aG
lemma oM{E:Type*}[aBb E][aBc ℝ E][aAb E](T:E →L[ℝ] E)(hT:aB0 T)(hinj:∀ f:E,f-T f=0→ f=0):aH7 (aFy ℝ E-T):=by
 rcases hT.hasEigenvalue_or_mem_resolventSet (aEk:(1:ℝ)≠0) with heig | hres
 ·exfalso
  obtain ⟨v,hv⟩:=heig.exists_hasEigenvector
  have hTv:T v=v:=by simpa using hv.apply_eq_smul
  exact hv.2 (hinj v (sub_eq_zero.mpr hTv.symm))
 ·rw[spectrum.mem_resolventSet_iff,Algebra.algebraMap_eq_smul_one,aEm] at hres
  exact ContinuousLinearMap.isUnit_iff_bijective.mp hres
lemma oW{E:Type*}[aBb E][aBc ℝ E](K:E →L[ℝ] E)(hK:aB0 K):aAq ℝ (aHq (aFy ℝ E-K).toLinearMap):=by
 let F:=aHq (aFy ℝ E-K).toLinearMap
 have hF:aAy (F:Set E):=(aFy ℝ E-K).isClosed_ker
 have hfix (x:F):K x=x:=(sub_eq_zero.1 x.2).symm
 refine FiniteDimensional.of_isCompact_closedBall₀ ℝ aEl (V:=F) ?_
 rw[hF.isClosedEmbedding_subtypeVal.isInducing.isCompact_iff]
 refine (hK.isCompact_closure_image_closedBall 1).of_isClosed_subset ?_ ?_
 ·exact hF.isClosedEmbedding_subtypeVal.isClosedMap _ Metric.isClosed_closedBall
 ·rintro _ ⟨x,hx,rfl⟩
  exact aF5 ⟨x,by simpa using hx,hfix x⟩
lemma pO{W H:Type*}[aBb W][aBc ℝ W][aAb W][aBb H][aAw ℝ H][aAb H](L J:W →L[ℝ] H)(hJ:aB0 J)(hsym:∀ u v,⟪L u,J v⟫_ℝ=⟪J u,L v⟫_ℝ){s:ℝ}(hT:aH7 (L+s•J))(l:ℝ):aAq ℝ (aHq (L-l•J).toLinearMap)∧∃ (G:H →L[ℝ] W) (Q:W →L[ℝ] W),(∀ v,G ((L-l•J) v)=v-Q v)∧∀ v,(L-l•J) (Q v)=0:=by
 let T:W ≃L[ℝ] H:=aFq (L+s•J)
  (LinearMap.ker_eq_bot.2 hT.1) (LinearMap.range_eq_top.2 hT.2)
 have hTa (v:W):T v=L v+s•J v:=rfl
 let K:H →L[ℝ] H:=(l+s)•J.comp (T.symm:H →L[ℝ] W)
 have hKa (v:W):K (T v)=(l+s)•J v:=by
  change (l+s)•J (T.symm (T v))=_
  rw[T.symm_apply_apply]
 have hKc:aB0 K:=(hJ.comp_clm (T.symm:H →L[ℝ] W)).smul (l+s)
 have hP (v:W):(L-l•J) v=T v-K (T v):=by
  rw[hKa,hTa,_root_.sub_apply,_root_.smul_apply,add_smul]
  abel
 have hKs (x y:H):⟪K x,y⟫_ℝ=⟪x,K y⟫_ℝ:=by
  obtain ⟨u,rfl⟩:=T.surjective x
  obtain ⟨v,rfl⟩:=T.surjective y
  rw[hKa,hKa,hTa,hTa]
  simp only[aEs,aEt,aD4,inner_add_right,hsym]
  ring
 let E:=aHq (aFy ℝ H-K).toLinearMap
 have:aAq ℝ E:=oW K hKc
 have hE (x:H) (hx:x∈E):K x=x:=(sub_eq_zero.1 hx).symm
 let p:H →L[ℝ] H:=E.starProjection
 have hpE (x:H):p x∈E:=E.starProjection_apply_mem x
 have hpid (x:H) (hx:x∈E):p x=x:=E.starProjection_eq_self_iff.2 hx
 have hpc:aB0 p:=
  (isCompactOperator_of_locallyCompactSpace_rng (E.subtypeL)).comp_clm E.orthogonalProjection
 have hinj (f:H) (hf:f-(K-p) f=0):f=0:=by
  have h1:f-K f=-p f:=by
   rw[_root_.sub_apply] at hf
   rw[←aF2,←hf]
   abel
  have h2:⟪f-K f,p f⟫_ℝ=0:=by rw[aD5,hKs,hE _ (hpE f),aF3]
  rw[h1,inner_neg_left,neg_eq_zero,inner_self_eq_zero] at h2
  rw[h2,neg_zero] at h1
  rw[←hpid f h1,h2]
 have hb:=oM (K-p) (hKc.sub hpc) hinj
 let S:H ≃L[ℝ] H:=aFq (aFy ℝ H-(K-p))
  (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
 have hSa (x:H):S x=x-(K x-p x):=rfl
 refine ⟨?_,(T.symm:H →L[ℝ] W).comp (S.symm:H →L[ℝ] H),(T.symm:H →L[ℝ] W).comp (p.comp (T:W →L[ℝ] H)),λv=>?_,λv=>?_⟩
 ·let f:aHq (L-l•J).toLinearMap →ₗ[ℝ] E:=
   (T.toLinearEquiv.toLinearMap.comp (aK6 _)).codRestrict E λv=>by
    have h1:(L-l•J) (v:W)=0:=v.2
    rw[hP] at h1
    exact h1
  refine aGn f λa b hab=>aK8 (T.injective ?_)
  have h2:((f a:E):H)=f b:=aC0 _ hab
  exact h2
 ·change T.symm (S.symm ((L-l•J) v))=v-T.symm (p (T v))
  have h1:S (T v-p (T v))=(L-l•J) v:=by
   rw[hSa,hP,map_sub,map_sub,hE _ (hpE _),hpid _ (hpE _)]
   abel
  rw[←h1,S.symm_apply_apply,map_sub,T.symm_apply_apply]
 ·change (L-l•J) (T.symm (p (T v)))=0
  rw[hP,T.apply_symm_apply,hE _ (hpE _),aF3]
end OMA.aG
end
section
open Matrix
namespace OMA.aG
open S_mo_32810
section Forms
variable {E:Type*}[aBb E][aBc ℝ E]
lemma rM[aAq ℝ E]{B₀:E →L[ℝ] E →L[ℝ] ℝ}(h:∀ u≠0,0< B₀ u u):∀ᶠ B in 𝓝 B₀,∀ u:E,u≠0→0< B u u:=by
 have h1:∀ᶠ B in 𝓝 B₀,∀ u∈Metric.sphere (0:E) 1,0< B u u:=by
  refine (isCompact_sphere (0:E) 1).eventually_forall_of_forall_eventually λu hu=>?_
  have hc:aAh λp:(E →L[ℝ] E →L[ℝ] ℝ)×E=>p.1 p.2 p.2:=
   (continuous_fst.clm_apply aCe).clm_apply aCe
  exact hc.continuousAt.eventually (lt_mem_nhds (h u (ne_zero_of_mem_unit_sphere ⟨u,hu⟩)))
 filter_upwards[h1] with B hB u hu
 have hn:0< ‖u‖:=norm_pos_iff.2 hu
 have h2:=hB (‖u‖⁻¹•u) (by simp[aEh,hn.ne'])
 simp only[map_smul,aG3,aEv] at h2
 have h3:0< ‖u‖⁻¹:=inv_pos.2 hn
 exact (mul_pos_iff_of_pos_left h3).1 ((mul_pos_iff_of_pos_left h3).1 h2)
lemma tC{X Z G:Type*}[aBi X][aBi Z][aBb G][aBc ℝ G]{e:X→ Z}{F L:Z→ G}{x:X}(he:aAi e x)(hF:aAi F (e x))(hL:aAi L (e x)):aAi (λq:ℝ×X=>F (e q.2)+q.1•L (e q.2)) (0,x):=by
 have he2:aAi (λq:ℝ×X=>e q.2) (0,x):=
  aFp (g:=e) (f:=λq:ℝ×X=>q.2) he continuousAt_snd
 exact (aFp (g:=F) (x:=((0:ℝ),x)) hF he2).add (continuousAt_fst.smul (aFp (g:=L) (x:=((0:ℝ),x)) hL he2))
lemma xK{G:Type*}[aA7 G]{a b c d e f:G}(h1:a=b+c)(h2:d=b+e)(h3:c=e+f):a=d+f:=by rw[h1,h2,h3,add_assoc]
lemma vQ{G:Type*}[aA7 G][Module ℝ G](a b:G):a+(0:ℝ)•b=a:=by rw[aFf,aBu]
end Forms
variable {m:ℕ}{M:Type*}[aBi M][aA9 (aAc m) M]
lemma wO{f k:aAc m→ℝ}{z:aAc m}(a:ℝ)(hf:aAf ℝ ∞ f z)(hk:aAf ℝ ∞ k z):leviFormLocal (λx=>f x+a*k x) z=leviFormLocal f z+a•leviFormLocal k z:=by
 have hev:aCp ℝ (λx=>f x+a*k x) =ᶠ[𝓝 z]
   λx=>aCp ℝ f x+a•aCp ℝ k x:=by
  have h1:aAf ℝ 1 f z:=hf.of_le (by simp)
  have h2:aAf ℝ 1 k z:=hk.of_le (by simp)
  filter_upwards[h1.eventually (by simp),h2.eventually (by simp)] with x hx1 hx2
  have d1:=hx1.differentiableAt aEk
  have d2:=hx2.differentiableAt aEk
  rw[aCt d1 (d2.const_mul a),aCs d2]
 have e1:aAm ℝ (aCp ℝ f) z:=
  (show aAf ℝ ∞ (aCp ℝ f) z from hf.fderiv_right (by simp)).differentiableAt (by simp)
 have e2:aAm ℝ (aCp ℝ k) z:=
  (show aAf ℝ ∞ (aCp ℝ k) z from hk.fderiv_right (by simp)).differentiableAt (by simp)
 have h2:aCp ℝ (aCp ℝ λx=>f x+a*k x) z =
   aCp ℝ (aCp ℝ f) z+a•aCp ℝ (aCp ℝ k) z:=by
  rw[hev.fderiv_eq]
  exact (e1.hasFDerivAt.add (e2.hasFDerivAt.const_smul a)).fderiv
 ext u v
 change (1/2:ℝ)*(aCp ℝ (aCp ℝ λx=>f x+a*k x) z u v +
   aCp ℝ (aCp ℝ λx=>f x+a*k x) z (JMap m u) (JMap m v)) =
  (1/2:ℝ)*(aCp ℝ (aCp ℝ f) z u v+aCp ℝ (aCp ℝ f) z (JMap m u) (JMap m v)) +
  a*((1/2:ℝ)*(aCp ℝ (aCp ℝ k) z u v+aCp ℝ (aCp ℝ k) z (JMap m u) (JMap m v)))
 rw[h2]
 simp only[aFr,aG3,aEv]
 ring
variable [aB2 𝓘(ℂ,aAc m) ∞ M]
lemma xL(g:M→ aAc m →L[ℝ] aAc m →L[ℝ] ℝ){e:aBd M (aAc m)}(he:e∈aBx (aAc m) M){p:M}(hp:p∈e.source)(h:∀ u≠0,0< metricInChart g e (e p) u u)(u:aAc m)(hu:u≠0):0< g p u u:=by
 have hinj:aH8
   (aCp ℝ (aBy (aAc m) (e.symm (e p))∘ e.symm) (e p)).toLinearMap:=by
  rw[←aHr,aHs]
  exact λv hv=>iV he (aBz _ _) (e.map_source hp)
   (aE0 _ _) hv
 obtain ⟨v,hv⟩:=LinearMap.injective_iff_surjective.1 hinj u
 have hv0:v≠0:=by
  rintro rfl
  exact hu (by rw[←hv,map_zero])
 have h1:=h v hv0
 rw[eP] at h1
 have hv':aCp ℝ (aBy (aAc m) (e.symm (e p))∘ e.symm) (e p) v=u:=hv
 rwa[hv',e.left_inv hp] at h1
lemma nK(g₀:KahlerMetric m M)(φ η:aBe m M)(t:ℝ){e:aBd M (aAc m)}(he:e∈aBx (aAc m) M){z:aAc m}(hz:z∈e.target):metricInChart (aEn g₀ (φ+t•η)) e z=metricInChart (aEn g₀ φ) e z+t•leviFormLocal ((η:M→ℝ)∘ e.symm) z:=by
 have h3:leviFormLocal (((φ+t•η:aBe m M):M→ℝ)∘ e.symm) z =
   leviFormLocal ((φ:M→ℝ)∘ e.symm) z+t•leviFormLocal ((η:M→ℝ)∘ e.symm) z:=
  wO t (cY φ he hz) (cY η he hz)
 exact xK (G:=aAc m →L[ℝ] aAc m →L[ℝ] ℝ)
  (eC g₀ (φ+t•η) he hz) (eC g₀ φ he hz) h3
lemma pG[aAa M](g₀:KahlerMetric m M)(φ:aB5 g₀)(η:aBe m M):∀ᶠ t in 𝓝 (0:ℝ),IsKahlerPotential g₀ (φ.1+t•η):=by
 have h:∀ᶠ t in 𝓝 (0:ℝ),∀ p∈(univ:Set M),∀ u:aAc m,u≠0 →
   0< aEn g₀ (φ.1+t•η) p u u:=by
  refine isCompact_univ.eventually_forall_of_forall_eventually λp₀ _=>?_
  let e:=aBy (aAc m) p₀
  have he:e∈aBx (aAc m) M:=aBz _ p₀
  have hp₀:p₀∈e.source:=aE0 _ p₀
  have hz₀:=e.map_source hp₀
  let B:ℝ×M→ aAc m →L[ℝ] aAc m →L[ℝ] ℝ:=λq =>
   metricInChart (aEn g₀ φ.1) e (e q.2) +
    q.1•leviFormLocal ((η:M→ℝ)∘ e.symm) (e q.2)
  have hB1:aAi (metricInChart (aEn g₀ φ.1) e) (e p₀):=
   ((cI g₀ φ).smooth e he).continuousOn.continuousAt (e.open_target.mem_nhds hz₀)
  have hB2:aAi (leviFormLocal ((η:M→ℝ)∘ e.symm)) (e p₀):=
   (kE (by
    filter_upwards[e.open_target.mem_nhds hz₀] with y hy
     using cY η he hy)).1.continuousAt
  have hB:aAi B (0,p₀):=
   tC (G:=aAc m →L[ℝ] aAc m →L[ℝ] ℝ) (e.continuousAt hp₀)
    hB1 hB2
  have hB0:∀ u≠0,0< B (0,p₀) u u:=λu hu=>by
   have h1:B (0,p₀)=metricInChart (aEn g₀ φ.1) e (e p₀):=
    vQ (G:=aAc m →L[ℝ] aAc m →L[ℝ] ℝ) _ _
   rw[h1,eP]
   exact φ.2 _ _ λh=>hu (iV he (aBz _ _) hz₀ (aE0 _ _) h)
  have hs:∀ᶠ q:ℝ×M in 𝓝 (0,p₀),q.2∈e.source:=
   continuousAt_snd.eventually (e.open_source.mem_nhds hp₀)
  filter_upwards[hB.eventually (rM hB0),hs] with q hq hqs
  refine xL _ he hqs λu hu=>?_
  rw[nK g₀ φ.1 η q.1 he (e.map_source hqs)]
  exact hq u hu
 exact h.mono λt ht p=>ht p (mem_univ p)
lemma pW(g₀:KahlerMetric m M)(φ:aB5 g₀)(c:M){z:aF.aA m}(hz:(aU m).symm z∈(aBy (aAc m) c).target):bO (cI g₀ φ) c z=bO g₀ c z+dV m (leviFormLocal ((φ.1:M→ℝ)∘ (aBy (aAc m) c).symm) (bZ m z)):=by
 have h1:=eC g₀ φ.1 (aBz _ c) hz
 change dV m (metricInChart (aEn g₀ φ.1) _ _) =
  dV m (metricInChart g₀.inner _ _)+_
 rw[h1,map_add]
 rfl
lemma tD(g₀:KahlerMetric m M)(φ φ':aB5 g₀)(η:aBe m M)(t:ℝ)(h:φ'.1=φ.1+t•η)(c:M){z:aF.aA m}(hz:(aU m).symm z∈(aBy (aAc m) c).target):aF.aE (bO (cI g₀ φ') c z)=aF.aE (bO (cI g₀ φ) c z)+t•((1/2:ℝ)•aI.aH (λx=>η ((aBy (aAc m) c).symm (bZ m x))) z):=by
 have hs:=cY η (aBz _ c) hz
 have h1:bO (cI g₀ φ') c z=bO (cI g₀ φ) c z +
   t•dV m (leviFormLocal ((η:M→ℝ)∘ (aBy (aAc m) c).symm) (bZ m z)):=by
  change dV m (metricInChart (aEn g₀ φ'.1) _ _) =
   dV m (metricInChart (aEn g₀ φ.1) _ _)+_
  rw[h,nK g₀ φ.1 η t (aBz _ c) hz,map_add,map_smul]
  rfl
 have h2:=eJ (ψ:=(η:M→ℝ)∘ (aBy (aAc m) c).symm)
  (z:=z) hs
 have h3:aAf ℝ ∞ (λx=>((η:M→ℝ)∘ (aBy (aAc m) c).symm)
   (bZ m x)) z:=hs.comp z (bZ m).contDiff.contDiffAt
 rw[h1,h2]
 refine aGi (b:=aF.aE (bO (cI g₀ φ) c z)+t•((1/2:ℝ)•aF.aE (aI.aV (λx=>((η:M→ℝ)∘ (aBy (aAc m) c).symm) (bZ m x)) z))) rfl ?_
 rw[aI.bE h3]
 rfl
end OMA.aG
end
section
open Matrix
namespace OMA.aG
open S_mo_32810
variable {m:ℕ}{M:Type*}[aBi M][aA9 (aAc m) M]
lemma mO{ι:Type*}{l:aAp ι}{f:ι→ aBe m M}{φ:aBe m M}:aBh f l (@nhds _ (smoothFrechetTopology m M) φ)↔∀ e∈aBx (aAc m) M,∀ k:ℕ,∀ K:Set (aAc m),aAz K→ K⊆e.target→ TendstoUniformlyOn (λi=>aDn ℝ k ((f i:M→ℝ)∘ e.symm)) (aDn ℝ k ((φ:M→ℝ)∘ e.symm)) l K:=by
 simp only[smoothFrechetTopology,nhds_iInf,tendsto_iInf,nhds_induced,tendsto_comap_iff,UniformOnFun.tendsto_iff_tendstoUniformlyOn,Subtype.forall,mem_setOf_eq,and_imp]
 rfl
variable [aB2 𝓘(ℂ,aAc m) ∞ M]
lemma xM(φ η:aBe m M):aBh (λt:ℝ=>φ+t•η) (𝓝 0) (@nhds _ (smoothFrechetTopology m M) φ):=by
 rw[mO]
 intro e he k K hK hKe
 have hη (z) (hz:z∈K):aAf ℝ k ((η:M→ℝ)∘ e.symm) z:=
  (cY η he (hKe hz)).of_le (by exact_mod_cast aDx)
 have hφ (z) (hz:z∈K):aAf ℝ k ((φ:M→ℝ)∘ e.symm) z:=
  (cY φ he (hKe hz)).of_le (by exact_mod_cast aDx)
 have hc:aAj (aDn ℝ k ((η:M→ℝ)∘ e.symm)) K:=λz hz =>
  ((cY η he (hKe hz)).iteratedFDeriv_right (m:=0) (i:=k) (by rw[aFc];exact_mod_cast aDx)).continuousAt.continuousWithinAt
 obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn hc
 rw[aJ9]
 intro ε hε
 have h1:∀ᶠ t in 𝓝 (0:ℝ),|t| * (|C| + 1)< ε:=by
  have h2:aAi (λt:ℝ=>|t| * (|C| + 1)) 0:=by fun_prop
  exact h2.eventually (gt_mem_nhds (by simpa using hε))
 filter_upwards[h1] with t ht z hz
 have h3:aDn ℝ k (((φ+t•η:aBe m M):M→ℝ)∘ e.symm) z =
   aDn ℝ k ((φ:M→ℝ)∘ e.symm) z +
    t•aDn ℝ k ((η:M→ℝ)∘ e.symm) z:=by
  have hs:aAf ℝ k (t•((η:M→ℝ)∘ e.symm)) z:=contDiffAt_const.smul (hη z hz)
  rw[←iteratedFDeriv_const_smul_apply (hη z hz),←iteratedFDeriv_add_apply (hφ z hz) hs]
  rfl
 rw[h3,aCh,sub_add_cancel_left,norm_neg,aEh,aJp]
 refine lt_of_le_of_lt (aE6 ?_ (aBm t)) ht
 exact (hC z hz).trans ((aDp C).trans (by linarith))
lemma nL(g₀:KahlerMetric m M)(φ:aB5 g₀)(c:M){z:aF.aA m}(hz:(aU m).symm z∈(aBy (aAc m) c).target)(i j:Fin m×Fin 2):aF.aE (bO (cI g₀ φ) c z) i j=aF.aE (bO g₀ c z) i j+(1/2:ℝ)*(aDn ℝ 2 ((φ.1:M→ℝ)∘ (aBy (aAc m) c).symm) (bZ m z) ![bZ m (aF.aD m i),bZ m (aF.aD m j)]+aDn ℝ 2 ((φ.1:M→ℝ)∘ (aBy (aAc m) c).symm) (bZ m z) ![JMap m (bZ m (aF.aD m i)),JMap m (bZ m (aF.aD m j))]):=by
 rw[pW g₀ φ c hz,iteratedFDeriv_two_apply,iteratedFDeriv_two_apply]
 rfl
lemma qO(g₀:KahlerMetric m M)(φ₀:aB5 g₀)(c:M){K:Set (aF.aA m)}(hK:aAz K)(hKs:∀ z∈K,(aU m).symm z∈(aBy (aAc m) c).target)(i j:Fin m×Fin 2){δ:ℝ}(hδ:0< δ):∀ᶠ φ in @nhds _ (aDo g₀) φ₀,∀ z∈K,|aF.aE (bO (cI g₀ φ) c z) i j-aF.aE (bO (cI g₀ φ₀) c z) i j|< δ:=by
 let e:=aBy (aAc m) c
 let v₁:=![bZ m (aF.aD m i),bZ m (aF.aD m j)]
 let v₂:=![JMap m (bZ m (aF.aD m i)),JMap m (bZ m (aF.aD m j))]
 let C:=∏ a,‖v₁ a‖+∏ a,‖v₂ a‖
 have hC:0≤ C:=aBt (Finset.prod_nonneg λ_ _=>aEg _)
  (Finset.prod_nonneg λ_ _=>aEg _)
 have hval:aBh (aK9:aB5 g₀→ aBe m M)
   (@nhds _ (aDo g₀) φ₀) (@nhds _ (smoothFrechetTopology m M) φ₀.1):=by
  rw[@nhds_induced _ _ (smoothFrechetTopology m M) aK9 φ₀]
  exact tendsto_comap
 have h1:=mO.1 hval e (aBz _ c) 2 (bZ m '' K)
  (hK.image (bZ m).continuous) (by rintro _ ⟨z,hz,rfl⟩;exact hKs z hz)
 rw[aJ9] at h1
 filter_upwards[h1 (δ/(C+1)) (by positivity)] with φ hφ z hz
 have h2:=hφ (bZ m z) (mem_image_of_mem _ hz)
 rw[dist_comm,aCh] at h2
 rw[nL g₀ φ c (hKs z hz),nL g₀ φ₀ c (hKs z hz)]
 let D:=aDn ℝ 2 ((φ.1:M→ℝ)∘ e.symm) (bZ m z) -
  iteratedFDeriv ℝ 2 ((φ₀.1:M→ℝ)∘ e.symm) (bZ m z)
 have h3:|D v₁|≤ ‖D‖*∏ a,‖v₁ a‖:=D.le_opNorm v₁
 have h4:|D v₂|≤ ‖D‖*∏ a,‖v₂ a‖:=D.le_opNorm v₂
 have h5:‖D‖*(C+1)< δ:=(lt_div_iff₀ (by positivity)).1 h2
 have h6:=aBk (D v₁) (D v₂)
 have h7:|(1/2:ℝ)*(D v₁+D v₂)|< δ:=by
  rw[abs_mul,aBn (by norm_num:(0:ℝ)< 1/2)]
  have h8:‖D‖*(C+1)=‖D‖*∏ a,‖v₁ a‖+‖D‖*∏ a,‖v₂ a‖+‖D‖:=by
   simp only[C]
   ring
  linarith[aEg D,aBm (D v₁+D v₂)]
 refine lt_of_eq_of_lt (aC0 _ ?_) h7
 simp only[D,ContinuousMultilinearMap.sub_apply]
 ring
end OMA.aG
end
section
open Matrix
namespace OMA.aG
open S_mo_32810
def qP(m:ℕ):Fin m×Fin 2 ≃ Fin m ⊕ Fin m where
 toFun p:=if p.2=0 then Sum.inl p.1 else Sum.inr p.1
 invFun:=Sum.elim (λi=>(i,0)) λi=>(i,1)
 left_inv:=by
  rintro ⟨i,j⟩
  fin_cases j<;>rfl
 right_inv:=by rintro (i | i)<;>rfl
lemma tE(m:ℕ)(p:Fin m×Fin 2):bZ m (aF.aD m p)=realBasisVec m (qP m p):=by
 obtain ⟨i,j⟩:=p
 have h:aF.aD m (i,j)=aJh i (aFj j):=by simp[aF.aD,Equiv.sigmaEquivProd,Pi.basis_apply]
 rw[h]
 ext k
 change (aJh i (aFj j):Fin m→ℂ) k=_
 fin_cases j<;>simp[qP,realBasisVec,Pi.single_apply]
lemma lJ{m:ℕ}(B:aAc m →L[ℝ] aAc m →L[ℝ] ℝ):aF.aE (dV m B)=(bilinearMatrix B).submatrix (qP m) (qP m):=by
 ext i j
 change B (bZ m _) (bZ m _)=B _ _
 rw[tE,tE]
lemma qQ{m:ℕ}(g B:aAc m →L[ℝ] aAc m →L[ℝ] ℝ):metricTrace g B=((aF.aE (dV m g))⁻¹*aF.aE (dV m B)).trace:=by
 rw[lJ,lJ,Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv]
 exact ((qP m).sum_comp λi=>((bilinearMatrix g)⁻¹*bilinearMatrix B) i i).symm
variable {m:ℕ}{M:Type*}[aBi M][aA9 (aAc m) M]
lemma sI(g:M→ aAc m →L[ℝ] aAc m →L[ℝ] ℝ)(p:M):metricInChart g (aBy (aAc m) p) (aBy (aAc m) p p)=g p:=by
 have hp:=aE0 (aAc m) p
 have h1:(aBy (aAc m) p∘ (aBy (aAc m) p).symm) =ᶠ[ 𝓝 (aBy (aAc m) p p)] id:=by
  filter_upwards[(aBy (aAc m) p).open_target.mem_nhds ((aBy (aAc m) p).map_source hp)] with x hx
  exact (aBy (aAc m) p).right_inv hx
 ext u v
 rw[eP,(aBy (aAc m) p).left_inv hp,h1.fderiv_eq,fderiv_id]
 rfl
variable [aB2 𝓘(ℂ,aAc m) ∞ M]
lemma iM(f:aBe m M) :
  letI:=dB (m:=m) (M:=M)
  aI.aT (n:=m) (f:M→ℝ):=by
 let:=dB (m:=m) (M:=M)
 intro c z hz
 exact ((cY f (aBz _ c) hz).comp z (bZ m).contDiff.contDiffAt).contDiffWithinAt
variable [aBg M][aAa M][aAd M][aB8 M][aA8 M]
lemma pX{u:M→ℝ}
  (hu:letI:=dB (m:=m) (M:=M)
   aI.aT (n:=m) u) :
  ContMDiff 𝓘(ℝ,aAc m) 𝓘(ℝ,ℝ) ∞ u:=by
 let:=dB (m:=m) (M:=M)
 have:=fE (m:=m) (M:=M)
 intro p
 have hp:=aE0 (aAc m) p
 have hz:dI m (aBy (aAc m) p p) ∈
   (aBy (aF.aA m) p).target:=
  (aBy (aF.aA m) p).map_source hp
 have h1:=(hu p).contDiffAt
  ((aBy (aF.aA m) p).open_target.mem_nhds hz)
 have h2:aAf ℝ ∞ (u∘ (aBy (aAc m) p).symm)
   (aBy (aAc m) p p):=by
  refine (h1.comp _ (dI m).contDiff.contDiffAt).congr_of_eventuallyEq
   (aGj λx=>?_)
  exact aC0 (λy=>u ((aBy (aAc m) p).symm y))
   ((aU m).symm_apply_apply x).symm
 rw[contMDiffAt_iff]
 exact ⟨hu.continuous.continuousAt,by simpa[aHb,contDiffWithinAt_univ,chartAt_self_eq] using h2⟩
lemma sJ(g:KahlerMetric m M)(f:aBe m M)(p:M) :
  letI:=dB (m:=m) (M:=M)
  ∀ G:aF.Ku m M,G.metric=bO g →
   kahlerLaplacian g.inner f p=aI.aJ G f p:=by
 let:=dB (m:=m) (M:=M)
 intro G hG
 have:=fE (m:=m) (M:=M)
 have hp:=aE0 (aAc m) p
 have hz:=(aBy (aAc m) p).map_source hp
 have hL:(aU m).symm (aU m (aBy (aAc m) p p)) =
   aBy (aAc m) p p:=(aU m).symm_apply_apply _
 have h1:=cM G (iM f) p p hp
 have h2:G.metric p (aBy (aF.aA m) p p)=dV m (g.inner p):=by
  rw[hG]
  change dV m (metricInChart g.inner (aBy (aAc m) p) ((aU m).symm (aU m (aBy (aAc m) p p))))=_
  rw[hL,sI]
 have hs:aAf ℝ ∞ ((f:M→ℝ)∘ (aBy (aAc m) p).symm)
   (bZ m (aU m (aBy (aAc m) p p))):=by
  change aAf ℝ ∞ _ ((aU m).symm (aU m (aBy (aAc m) p p)))
  rw[hL]
  exact cY f (aBz _ p) hz
 have h3:=eJ hs
 have h4:dV m (leviFormAt (f:M→ℝ) p)=(1/2:ℝ)•aI.aV
   (λx=>((f:M→ℝ)∘ (aBy (aAc m) p).symm) (bZ m x))
   (aU m (aBy (aAc m) p p)):=by
  rw[←h3]
  change dV m (leviFormLocal _ (aBy (aAc m) p p))=dV m (leviFormLocal _ ((aU m).symm (aU m (aBy (aAc m) p p))))
  rw[hL]
 have h5:aF.aE (dV m (leviFormAt (f:M→ℝ) p)) =
   (1/2:ℝ)•aI.aH
    ((f:M→ℝ)∘ (aBy (aF.aA m) p).symm)
    (aBy (aF.aA m) p p):=by
  rw[h4]
  refine aC0 (λA=>(1/2:ℝ)•A) (aI.bE ?_)
  exact hs.comp _ (bZ m).contDiff.contDiffAt
 rw[h1,h2,kahlerLaplacian,qQ,h5,aIf,aIq,aEv]
 ring
end OMA.aG
end
section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def lapC(g:Ku n M)(u:aC n M):C(M,ℝ):=
 ⟨aJ g u.1,aQ g u.2⟩
def smC(u:aC n M):C(M,ℝ):=⟨u.1,u.2.continuous⟩
lemma bB(g:Ku n M)[aB1 g.aB](u:aC n M):cF g.aB u=cL2 g.aB (smC u):=by
 rw[qI]
 rfl
lemma eN(g:Ku n M)[aB1 g.aB](u:aC n M):dA g u=cL2 g.aB (lapC g u):=by
 rw[qI]
 rfl
lemma yA(g g':Ku n M)(u:aC n M) :
  dP g g' u=fT g g'*lapC g' u:=rfl
lemma vR(g:Ku n M)(u:aC n M):dP g g u=lapC g u:=by rw[yA,lO,one_mul]
lemma tF(g g':Ku n M)[aB1 g.aB][aB1 g'.aB](a b:C(M,ℝ)):⟪cL2 g'.aB a,cL2 g'.aB b⟫_ℝ=⟪cL2 g.aB (fT g g'*a),cL2 g.aB b⟫_ℝ:=by
 have hc:aAh λx=>a x*b x:=a.continuous.mul b.continuous
 rw[dT,dT,jY g g' hc]
 refine aDa (aGj λx=>?_)
 change dens g g' x*(a x*b x)=dens g g' x*a x*b x
 ring
lemma yB(g g':Ku n M)[aB1 g.aB][aB1 g'.aB]:∃ C:ℝ,0≤ C∧∀ f:C(M,ℝ),‖cL2 g'.aB f‖≤ C*‖cL2 g.aB f‖:=by
 let K:=‖aS g.aB (fT g g')‖
 have hK:0≤ K:=aEg _
 refine ⟨√K,aJv _,λf=>?_⟩
 refine aDv ?_ (aEa (aJv _) (aEg _))
 rw[aEb,aJt hK,←aEr,tF g g',←dS]
 refine (real_inner_le_norm _ _).trans ?_
 have h1:=(aS g.aB (fT g g')).le_opNorm (cL2 g.aB f)
 nlinarith[aE7 h1 (aEg (cL2 g.aB f))]
lemma yC(P:Cutoffs n M)(g g':Ku n M)[aB1 g.aB][aB1 g'.aB]:∃ C:ℝ,0≤ C∧∀ u:aC n M,‖toW g u‖≤ C*‖toW g' u‖:=by
 obtain ⟨C₁,hC₁,h₁⟩:=yB g' g
 obtain ⟨C₂,hC₂,hop⟩:=gE g' P
 obtain ⟨δ,hδ,hb⟩:=fJ P g g
 obtain ⟨e1,e2⟩:=hop _ δ hδ hb
 refine ⟨C₁*(1+C₂*δ),by positivity,λu=>?_⟩
 have h2:‖cL2 g'.aB (lapC g u)‖≤ C₂*δ*‖toW g' u‖:=by
  rw[←vR,←e1]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
   (aE7 e2 (aEg _))
 have h3:‖cL2 g'.aB (smC u)‖≤ ‖toW g' u‖:=by
  rw[←bB]
  exact aDt _ _
 have h4:0≤ C₂*δ*‖toW g' u‖:=by positivity
 rw[xZ]
 refine max_le ?_ ?_
 ·rw[bB]
  refine (h₁ _).trans ?_
  rw[mul_assoc]
  exact aE6 (by linarith) hC₁
 ·rw[eN]
  refine (h₁ _).trans ?_
  rw[mul_assoc]
  exact aE6 (by linarith[aEg (toW g' u)]) hC₁
def dO(g g':Ku n M)[aB1 g.aB][aB1 g'.aB]:aK g' →L[ℝ] aK g:=
 (toW g).extendOfNorm (toW g')
lemma kF(P:Cutoffs n M)(g g':Ku n M)[aB1 g.aB][aB1 g'.aB](u:aC n M):dO g g' (toW g' u)=toW g u:=by
 obtain ⟨C,-,h⟩:=yC P g g'
 exact aHp (bU g') ⟨C,h⟩ u
lemma nM(g:Ku n M)[aB1 g.aB]:aAl (cL2 g.aB):=by
 obtain ⟨s,-,hd⟩:=lY g
 refine hd.mono ?_
 rintro _ ⟨u,rfl⟩
 refine ⟨lapC g u+s•smC u,?_⟩
 rw[map_add,map_smul,←bB,←eN]
 rfl
lemma vS(P:Cutoffs n M)(g g':Ku n M)[aB1 g.aB][aB1 g'.aB](v:aK g')(f:C(M,ℝ)):⟪opW g (dP g g') (dO g g' v),cL2 g.aB f⟫_ℝ=⟪lapW g' v,cL2 g'.aB f⟫_ℝ:=by
 obtain ⟨C,-,hop⟩:=gE g P
 obtain ⟨δ,hδ,hb⟩:=fJ P g g'
 refine (bU g').induction_on (p:=λv=>⟪opW g (dP g g') (dO g g' v),
  cL2 g.aB f⟫_ℝ=⟪lapW g' v,cL2 g'.aB f⟫_ℝ) v ?_ λu=>?_
 ·exact aDk
   (((opW g (dP g g')).continuous.comp (dO g g').continuous).inner aCa)
   ((lapW g').continuous.inner aCa)
 ·rw[kF P,(hop _ δ hδ hb).1,kZ,eN,tF g g',yA]
lemma qR(P:Cutoffs n M)(g g':Ku n M)[aB1 g.aB][aB1 g'.aB](v:aK g')(f:C(M,ℝ)):⟪aS g.aB (fT g g') (aL g (dO g g' v)),cL2 g.aB f⟫_ℝ=⟪aL g' v,cL2 g'.aB f⟫_ℝ:=by
 refine (bU g').induction_on (p:=λv=>⟪aS g.aB (fT g g')
  (aL g (dO g g' v)),cL2 g.aB f⟫_ℝ=⟪aL g' v,cL2 g'.aB f⟫_ℝ) v ?_
  λu=>?_
 ·exact aDk (((aS g.aB (fT g g')).continuous.comp ((aL g).continuous.comp (dO g g').continuous)).inner aCa)
   ((aL g').continuous.inner aCa)
 ·rw[kF P,cC,cC,bB,bB,dS,tF g g']
lemma uN(P:Cutoffs n M)(g g':Ku n M)[aB1 g.aB][aB1 g'.aB](v w:aK g'):⟪aL g (dO g g' v),aS g.aB (fT g g') (aL g (dO g g' w))⟫_ℝ=⟪aL g' v,aL g' w⟫_ℝ:=by
 refine (bU g').induction_on (p:=λv=>⟪aL g (dO g g' v),
  aS g.aB (fT g g') (aL g (dO g g' w))⟫_ℝ=⟪aL g' v,aL g' w⟫_ℝ) v ?_
  λu=>?_
 ·exact aDk (((aL g).continuous.comp (dO g g').continuous).inner aCa)
   ((aL g').continuous.inner aCa)
 ·have h:=qR P g g' w (smC u)
  rw[kF P,cC,cC,bB,bB,aEq,h,aEq]
lemma mA{ι:Type*}[aAs ι][aAk ι](P:Cutoffs n M)(g g':Ku n M)[aB1 g.aB][aB1 g'.aB]{C:Set (ι→ℝ)}(h:eI (aL g') C (lapW g',aFy ℝ (Lp ℝ 2 g'.aB))):eI (aL g) C (opW g (dP g g'),aS g.aB (fT g g')):=by
 obtain ⟨l,e,hl,he,ho⟩:=h
 refine ⟨l,λi=>dO g g' (e i),hl,λi=>?_,λi j=>?_⟩
 ·refine (nM g).eq_of_inner_right ℝ ?_
  intro f
  have h1:lapW g' (e i)=l i•aL g' (e i):=he i
  change ⟪cL2 g.aB f,opW g (dP g g') (dO g g' (e i))⟫_ℝ=⟪cL2 g.aB f,
   l i•aS g.aB (fT g g') (aL g (dO g g' (e i)))⟫_ℝ
  rw[aEt,aEq,vS P,aEq (aS _ _ _),qR P,h1,aEs]
 ·exact (uN P g g' (e i) (e j)).trans (ho i j)
end OMA.aG
end
section
namespace OMA.aG
lemma pH{X:Type*}[aBi X](T:ℕ→ℝ→ℝ→ Set X)(S:ℝ→ℝ→ Set X)(E:X→ℝ→ Prop)(hT:∀ n a b,aAy (T n a b))(hS:∀ a b,aAy (S a b))(hT0:∀ x a b,x∈T 0 a b)(hfin:∀ x a b,∃ n,x∉T n a b)(hsplit:∀ x n a b l l',l∈Icc a b→ l'∈Icc a b→ E x l→ E x l'→ l< l'→ x∉T (n+1) a b→ x∉T n a ((l+l')/2)∧x∉T n ((l+l')/2) b)(hcov:∀ a b c,S a b⊆S a c∪S c b){a b:ℝ}(h:(interior (S a b)).Nonempty):∃ (a' b':ℝ) (d:ℕ) (V:Set X),a≤ a'∧aB3 V∧V.Nonempty∧V⊆S a' b'∧V⊆T d a' b'∧(∀ x∈V,x∉T (d+1) a' b')∧∀ x∈V,∀ l∈Icc a' b',∀ l'∈Icc a' b',E x l→ E x l'→ l=l':=by
 classical
 let Q:ℕ→ Prop:=λd=>∃ (a₁ b₁:ℝ) (V:Set X),a≤ a₁∧aB3 V∧V.Nonempty ∧
  V⊆S a₁ b₁∧∀ x∈V,x∉T (d+1) a₁ b₁
 have hQ:∃ d,Q d:=by
  obtain ⟨x,hx⟩:=h
  obtain ⟨n,hn⟩:=hfin x a b
  obtain _ | k:=n
  ·exact absurd (hT0 x a b) hn
  ·exact ⟨k,a,b,interior (S a b)∩(T (k+1) a b)ᶜ,aDw,isOpen_interior.inter (hT _ _ _).isOpen_compl,⟨x,hx,hn⟩,λy hy=>interior_subset hy.1,λy hy=>hy.2⟩
 obtain ⟨a',b',V,haa,hV,hne,hVS,hVT⟩:=Nat.find_spec hQ
 have hmin (k:ℕ) (hk:k+1=Nat.find hQ):¬ Q k:=Nat.find_min hQ (by omega)
 have hzs:Nat.find hQ=0∨∃ k,Nat.find hQ=k+1:=by
  cases Nat.find hQ with
  | zero=>exact Or.inl rfl
  | succ k=>exact Or.inr ⟨k,rfl⟩
 refine ⟨a',b',Nat.find hQ,V,haa,hV,hne,hVS,λx hx=>?_,hVT,?_⟩
 ·by_contra hxT
  obtain hd | ⟨k,hd⟩:=hzs
  ·rw[hd] at hxT
   exact hxT (hT0 x a' b')
  ·rw[hd] at hxT
   exact hmin _ hd.symm ⟨a',b',V∩(T _ a' b')ᶜ,haa,hV.inter (hT _ _ _).isOpen_compl,⟨x,hx,hxT⟩,λy hy=>hVS hy.1,λy hy=>hy.2⟩
 ·have key:∀ x∈V,∀ l∈Icc a' b',∀ l'∈Icc a' b',E x l→ E x l'→¬ l< l':=by
   intro x hx l hl l' hl' hE hE' hlt
   obtain ⟨h1,h2⟩:=hsplit x _ a' b' l l' hl hl' hE hE' hlt (hVT x hx)
   set c:=(l+l')/2
   obtain hd | ⟨k,hd⟩:=hzs
   ·rw[hd] at h1
    exact h1 (hT0 x _ _)
   rw[hd] at h1 h2
   have hnQ:=hmin _ hd.symm
   let V₀:=V∩((T (k+1) a' c)ᶜ∩(T (k+1) c b')ᶜ)
   have hV₀:aB3 V₀:=
    hV.inter ((hT _ _ _).isOpen_compl.inter (hT _ _ _).isOpen_compl)
   by_cases hsub:V₀⊆S a' c
   ·exact hnQ ⟨a',c,V₀,haa,hV₀,⟨x,hx,h1,h2⟩,hsub,λy hy=>hy.2.1⟩
   ·obtain ⟨y,hy,hyS⟩:=not_subset.1 hsub
    refine hnQ ⟨c,b',V₀∩(S a' c)ᶜ,by simp only[c];linarith[hl.1,hl'.1],hV₀.inter (hS _ _).isOpen_compl,⟨y,hy,hyS⟩,
     λw hw=>?_,λw hw=>hw.1.2.2⟩
    exact (hcov a' b' c (hVS hw.1.1)).resolve_left hw.2
  intro x hx l hl l' hl' hE hE'
  exact le_antisymm (not_lt.1 (key x hx l' hl' l hl hE' hE)) (not_lt.1 (key x hx l hl l' hl' hE hE'))
end OMA.aG
end
section
namespace OMA.aG
variable {W H:Type*}[aBb W][aBc ℝ W][aBb H][aAw ℝ H]
def FamN(L J:W →L[ℝ] H)(n:ℕ)(a b:ℝ):Prop:=
 eI (ι:=Fin n) J (Set.univ.pi λ_=>Icc a b) (L,aFy ℝ H)
def DblE(L J:W →L[ℝ] H)(a b:ℝ):Prop:=
 eI (ι:=Fin 2) J ((λx _=>x) '' Icc a b) (L,aFy ℝ H)
def lK(L J:W →L[ℝ] H)(l:ℝ):Prop:=∃ v,J v≠0∧L v=l•J v
lemma zL(L J:W →L[ℝ] H)(a b:ℝ):FamN L J 0 a b:=
 ⟨λi=>i.elim0,λi=>i.elim0,λi=>i.elim0,λi=>i.elim0,λi=>i.elim0⟩
lemma nN{L J:W →L[ℝ] H}{n:ℕ}{a b:ℝ}:FamN L J n a b↔∃ (l:Fin n→ℝ) (e:Fin n→ W),(∀ i,l i∈Icc a b)∧(∀ i,L (e i)=l i•J (e i))∧∀ i j,⟪J (e i),J (e j)⟫_ℝ=if i=j then 1 else 0:=
 ⟨λ⟨l,e,h1,h2,h3⟩=>⟨l,e,λi=>h1 i (mem_univ i),h2,h3⟩,
  λ⟨l,e,h1,h2,h3⟩=>⟨l,e,λi _=>h1 i,h2,h3⟩⟩
lemma zU{L J:W →L[ℝ] H}(hs:∀ u v,⟪L u,J v⟫_ℝ=⟪J u,L v⟫_ℝ){u v:W}{l l':ℝ}(hu:L u=l•J u)(hv:L v=l'•J v)(h:l≠l'):⟪J u,J v⟫_ℝ=0:=by
 have h1:=hs u v
 rw[hu,hv,aEs,aEt] at h1
 exact (mul_eq_zero.1 (by linear_combination h1:(l-l')*⟪J u,J v⟫_ℝ=0)).resolve_left
  (sub_ne_zero.2 h)
lemma yD(L J:W →L[ℝ] H)(hJ:aB0 J){s K:ℝ}(hK:0≤ K)(hc:∀ v,‖v‖≤ K*‖L v+s•J v‖)(a b:ℝ):∃ n,¬ FamN L J n a b:=by
 let R:=K*(|a| + |b| + |s|)
 have htb:TotallyBounded (J '' aJ6 0 R):=
  (hJ.isCompact_closure_image_closedBall R).totallyBounded.subset aF5
 obtain ⟨t,ht,hcov⟩:=Metric.totallyBounded_iff.1 htb (1/2) (by norm_num)
 refine ⟨ht.toFinset.card+1,λh=>?_⟩
 obtain ⟨l,e,h1,h2,h3⟩:=nN.1 h
 have hn (i):‖J (e i)‖=1:=by
  have:=h3 i i
  rw[if_pos rfl,aEr] at this
  exact (pow_eq_one_iff_of_nonneg (aEg _) aFa).1 this
 have hR (i):J (e i)∈J '' aJ6 0 R:=by
  refine mem_image_of_mem _ (mem_closedBall_zero_iff.2 ((hc _).trans ?_))
  refine aE6 ?_ hK
  rw[h2,←add_smul,aEh,hn,mul_one,aJp]
  have h4:|l i|≤ |a| + |b| := abs_le.2
   ⟨by linarith[(h1 i).1,neg_abs_le a,aBm b],
    by linarith[(h1 i).2,aDp b,aBm a]⟩
  exact (aBk _ _).trans (by linarith)
 have hy (i):∃ y∈t,dist (J (e i)) y< 1/2:=by simpa using hcov (hR i)
 choose y hyt hyd using hy
 obtain ⟨i,-,j,-,hij,heq⟩:=Finset.exists_ne_map_eq_of_card_lt_of_maps_to
  (s:=(aH4:aAr (Fin (ht.toFinset.card+1)))) (t:=ht.toFinset) (f:=y)
  (by simp) (λi _=>by simpa using hyt i)
 have h5:dist (J (e i)) (J (e j))< 1:=by
  have:=dist_triangle_right (J (e i)) (J (e j)) (y i)
  have h6:=hyd j
  rw[←heq] at h6
  linarith[hyd i]
 have h7:‖J (e i)-J (e j)‖^2=2:=by
  rw[norm_sub_sq_real,hn,hn,h3,if_neg hij]
  norm_num
 rw[aCh] at h5
 nlinarith[aEg (J (e i)-J (e j))]
lemma sK{x:H}(hx:x≠0):⟪‖x‖⁻¹•x,‖x‖⁻¹•x⟫_ℝ=1:=by rw[aEr,aEh,norm_inv,norm_norm,aDi (norm_ne_zero_iff.2 hx),one_pow]
lemma wZ{L J:W →L[ℝ] H}(hs:∀ u v,⟪L u,J v⟫_ℝ=⟪J u,L v⟫_ℝ){n:ℕ}{a b a' b' l':ℝ}(h:FamN L J n a' b')(hsub:Icc a' b'⊆Icc a b)(hl':l'∈Icc a b)(hne:l'∉Icc a' b')(hE:lK L J l'):FamN L J (n+1) a b:=by
 obtain ⟨l,e,h1,h2,h3⟩:=nN.1 h
 obtain ⟨v,hv,hvL⟩:=hE
 have hn:0< ‖J v‖:=norm_pos_iff.2 hv
 let w:=‖J v‖⁻¹•v
 have hw:L w=l'•J w:=by
  simp only[w,map_smul,hvL]
  rw[smul_comm]
 have hw1:⟪J w,J w⟫_ℝ=1:=by
  simp only[w,map_smul]
  exact sK hv
 have ho (i):⟪J (e i),J w⟫_ℝ=0:=zU hs (h2 i) hw λh=>hne (h ▸ h1 i)
 refine nN.2 ⟨Fin.cons l' l,Fin.cons w e,?_,?_,?_⟩
 ·exact Fin.cases hl' λi=>hsub (h1 i)
 ·exact Fin.cases hw h2
 ·refine Fin.cases (Fin.cases ?_ λj=>?_) λi=>Fin.cases ?_ λj=>?_
  ·simpa using hw1
  ·rw[if_neg (Fin.succ_ne_zero j).symm]
   exact (aEq _ _).trans (ho j)
  ·rw[if_neg (Fin.succ_ne_zero i)]
   exact ho i
  ·simpa using h3 i j
lemma yY{L J:W →L[ℝ] H}(hs:∀ u v,⟪L u,J v⟫_ℝ=⟪J u,L v⟫_ℝ){n:ℕ}{a b l l':ℝ}(hl:l∈Icc a b)(hl':l'∈Icc a b)(hE:lK L J l)(hE':lK L J l')(hlt:l< l')(h:¬ FamN L J (n+1) a b):¬ FamN L J n a ((l+l')/2)∧¬ FamN L J n ((l+l')/2) b:=by
 obtain ⟨h1,h2⟩:=hl
 obtain ⟨h3,h4⟩:=hl'
 exact ⟨λhF=>h (wZ hs hF (Icc_subset_Icc_right (by linarith)) ⟨h3,h4⟩
   (λhm=>by linarith[hm.2]) hE'),
  λhF=>h (wZ hs hF (Icc_subset_Icc_left (by linarith)) ⟨h1,h2⟩
   (λhm=>by linarith[hm.1]) hE)⟩
lemma yZ{L J:W →L[ℝ] H}{a b:ℝ}(c:ℝ)(h:DblE L J a b):DblE L J a c∨DblE L J c b:=by
 obtain ⟨l,e,⟨x,hx,rfl⟩,h2,h3⟩:=h
 rcases le_total x c with hc | hc
 ·exact Or.inl ⟨_,e,⟨x,⟨hx.1,hc⟩,rfl⟩,h2,h3⟩
 ·exact Or.inr ⟨_,e,⟨x,⟨hc,hx.2⟩,rfl⟩,h2,h3⟩
lemma yE{L J:W →L[ℝ] H}{a b l:ℝ}(hl:l∈Icc a b){u v:W}(hu:L u=l•J u)(hv:L v=l•J v)(hu0:J u≠0)(hne:∀ c:ℝ,J v≠c•J u):DblE L J a b:=by
 have hn:0< ‖J u‖:=norm_pos_iff.2 hu0
 let p:=‖J u‖⁻¹•u
 have hp1:⟪J p,J p⟫_ℝ=1:=by
  simp only[p,map_smul]
  exact sK hu0
 let q₀:=v-⟪J p,J v⟫_ℝ•p
 have hq₀:J q₀≠0:=by
  intro h
  simp only[q₀,p,map_sub,map_smul,aF2,aEw] at h
  exact hne _ h
 have hn':0< ‖J q₀‖:=norm_pos_iff.2 hq₀
 have ho:⟪J p,J q₀⟫_ℝ=0:=by simp only[q₀,map_sub,map_smul,aD6,aEt,hp1,mul_one,aF3]
 let q:=‖J q₀‖⁻¹•q₀
 have hq1:⟪J q,J q⟫_ℝ=1:=by
  simp only[q,map_smul]
  exact sK hq₀
 have hpq:⟪J p,J q⟫_ℝ=0:=by simp only[q,map_smul,aEt,ho,mul_zero]
 have hLp:L p=l•J p:=by
  simp only[p,map_smul,hu]
  rw[smul_comm]
 have hLq₀:L q₀=l•J q₀:=by
  simp only[q₀,map_sub,map_smul,hv,hLp,smul_sub]
  rw[smul_comm l]
 have hLq:L q=l•J q:=by
  simp only[q,map_smul,hLq₀]
  rw[smul_comm]
 refine ⟨λ_=>l,![p,q],⟨l,hl,rfl⟩,?_,?_⟩
 ·intro i
  fin_cases i
  ·exact hLp
  ·exact hLq
 ·intro i j
  fin_cases i<;>fin_cases j
  ·simpa using hp1
  ·simpa using hpq
  ·simpa using (aEq _ _).trans hpq
  ·simpa using hq1
end OMA.aG
end
section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
variable {X:Type*}[aBi X]
lemma vT(P:Cutoffs n M)(G:X→ Ku n M)[∀ x,aB1 (G x).aB](hG:∀ x₀,eZ P (𝓝 x₀) G (G x₀))(x₀:X):aBh (λx=>(opW (G x₀) (dP (G x₀) (G x)),aS (G x₀).aB (fT (G x₀) (G x)))) (𝓝 x₀) (𝓝 (lapW (G x₀),aFy ℝ (Lp ℝ 2 (G x₀).aB))):=by
 have h1:=wM P (G x₀) (hG x₀)
 rw[vP (G x₀) P] at h1
 have h2:=((aS (G x₀).aB).continuous.tendsto _).comp (wN P (G x₀) (hG x₀))
 have h3:aS (G x₀).aB (fT (G x₀) (G x₀)) =
   aFy ℝ (Lp ℝ 2 (G x₀).aB):=by
  rw[lO]
  exact aFw (tZ (G x₀))
 rw[h3] at h2
 exact h1.prodMk_nhds h2
lemma iY{ι:Type*}[aAs ι][aAk ι](P:Cutoffs n M)(G:X→ Ku n M)[∀ x,aB1 (G x).aB](hG:∀ x₀,eZ P (𝓝 x₀) G (G x₀)){C:Set (ι→ℝ)}(hC:aAz C):aAy {x | eI (aL (G x)) C (lapW (G x),aFy ℝ (Lp ℝ 2 (G x).aB))}:=by
 rw[isClosed_iff_frequently]
 intro x₀ hf
 have h1:=(vT P G hG x₀).frequently
  (hf.mono λx hx=>mA P (G x₀) (G x) hx)
 refine iC (aL (G x₀)) (lT (oE n) (G x₀)) hC
  (s:=1) (K:=max 1 1⁻¹) (c:=1) (by positivity) aEl (jZ (G x₀) aEl)
  (λh=>?_) h1
 rw[one_mul,←aEr]
 rfl
lemma pY(P:Cutoffs n M)(G:X→ Ku n M)[∀ x,aB1 (G x).aB](hG:∀ x₀,eZ P (𝓝 x₀) G (G x₀)){a b:ℝ}(h:(interior {x | DblE (lapW (G x)) (aL (G x)) a b}).Nonempty):∃ (a' b':ℝ) (d:ℕ) (V:Set X),a≤ a'∧aB3 V∧V.Nonempty∧(∀ x∈V,DblE (lapW (G x)) (aL (G x)) a' b')∧(∀ x∈V,FamN (lapW (G x)) (aL (G x)) d a' b')∧(∀ x∈V,¬ FamN (lapW (G x)) (aL (G x)) (d+1) a' b')∧∀ x∈V,∀ l∈Icc a' b',∀ l'∈Icc a' b',lK (lapW (G x)) (aL (G x)) l→ lK (lapW (G x)) (aL (G x)) l'→ l=l':=
 pH (λn a b=>{x | FamN (lapW (G x)) (aL (G x)) n a b})
  (λa b=>{x | DblE (lapW (G x)) (aL (G x)) a b})
  (λx l=>lK (lapW (G x)) (aL (G x)) l)
  (λ_ _ _=>iY P G hG (isCompact_univ_pi λ_=>isCompact_Icc))
  (λ_ _=>iY P G hG
   (isCompact_Icc.image (continuous_pi λ_=>continuous_id)))
  (λ_ a b=>zL _ _ a b)
  (λx a b=>yD _ _ (lT (oE _) (G x)) (by positivity)
   (jZ (G x) aEl) a b)
  (λx _ _ _ _ _ hl hl' hE hE' hlt hn=>yY (rB (G x)) hl hl' hE hE' hlt hn)
  (λ_ _ c _ hx=>yZ c hx) h
end OMA.aG
end
section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
lemma rS(g:Ku n M)[aB1 g.aB]:aH8 (cL2 g.aB):=by
 have:=oQ g
 exact ContinuousMap.toLp_injective g.aB
lemma sL(g:Ku n M)[aB1 g.aB](u:aC n M){l:ℝ}(hu:∀ x,aJ g u.1 x=l*u.1 x):lapW g (toW g u)=l•aL g (toW g u):=by
 rw[kZ,cC,eN,bB,←map_smul]
 exact aC0 _ (aG7 hu)
lemma oF(g:Ku n M)[aB1 g.aB](u:aC n M)(hu:∀ x,aJ g u.1 x=0):∃ a:ℝ,∀ x,u.1 x=a:=by
 have:=oQ g
 obtain ⟨hc,hchart⟩:=kY g u.2
 have h0:∫ x,bF g u.1 x ∂g.aB=0:=by
  rw[mW g u.2]
  simp[hu]
 have hi:aAx (bF g u.1) g.aB:=
  (memLp_one_iff_integrable.1 ((⟨_,hc⟩:C(M,ℝ)).memLp g.aB ℝ))
 have h1:bF g u.1=0:=(Continuous.ae_eq_iff_eq g.aB hc aCa).1
  ((integral_eq_zero_iff_of_nonneg (gW g u.2) hi).1 h0)
 have hd (c:M) (z) (hz:z∈(aBy (aA n) c).target) :
   aCp ℝ (u.1∘ (aBy (aA n) c).symm) z=0:=by
  let e:=aBy (aA n) c
  have hx:=e.map_target hz
  have h2:=hchart c (e.symm z) hx
  rw[h1,e.right_inv hz] at h2
  have hp:=(aN (g.symmetric c _ hz) (g.positive c _ hz)).inv
  have h3:(λi=>aCp ℝ (u.1∘ e.symm) z (aD n i))=0:=by
   by_contra hne
   have h4:=hp.dotProduct_mulVec_pos hne
   rw[star_trivial,←h2] at h4
   exact lt_irrefl _ h4
  exact aFt ((aD n).ext λi=>aC1 h3 i)
 have hl:IsLocallyConstant u.1:=(IsLocallyConstant.iff_exists_open _).2 λx=>by
  let e:=aBy (aA n) x
  have hx:x∈e.source:=aE0 _ x
  have ho:=e.open_target.isOpen_inter_preimage_of_fderiv_eq_zero (𝕜:=ℝ)
   ((u.2 x).differentiableOn (by simp)) (λz hz=>hd x z hz) {u.1 x}
  refine ⟨e.source∩e ⁻¹' (e.target∩(u.1∘ e.symm) ⁻¹' {u.1 x}),e.isOpen_inter_preimage ho,⟨hx,e.map_source hx,aC0 u.1 (e.left_inv hx)⟩,λy hy=>?_⟩
  have:=hy.2.2
  rwa[mem_preimage,aHa,e.left_inv hy.1] at this
 obtain ⟨x₀⟩:=(inferInstance:Nonempty M)
 exact ⟨u.1 x₀,λx=>hl.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)⟩
lemma vU(g:Ku n M)[aB1 g.aB](u v:aC n M){l:ℝ}(hu:∀ x,aJ g u.1 x=l*u.1 x)(hv:∀ x,aJ g v.1 x=l*v.1 x)(hu0:∃ p,u.1 p≠0)(hne:∀ c:ℝ,∃ p,v.1 p≠c*u.1 p):∃ N:ℕ,DblE (lapW g) (aL g) (1/(N+1)) N:=by
 have hJ0:aL g (toW g u)≠0:=by
  rw[cC,bB,←map_zero (cL2 g.aB)]
  intro h
  obtain ⟨p,hp⟩:=hu0
  exact hp (aC0 (λf:C(M,ℝ)=>f p) (rS g h))
 have hl:0≤ l:=by
  have h1:0≤ ⟪cF g.aB u,dA g u⟫_ℝ:=by
   have h2:⟪cF g.aB u,dA g u⟫_ℝ =
     ∫ x,u.1 x*aJ g u.1 x ∂g.aB:=
    iF g.aB (aR u.2.continuous)
     (aR (aQ g u.2))
   rw[h2,←mW g u.2]
   exact aDf (gW g u.2)
  have h3:dA g u=l•cF g.aB u:=sL g u hu
  rw[h3,aEt,aEr] at h1
  have h4:0< ‖cF g.aB u‖^2:=by
   have:0< ‖cF g.aB u‖:=norm_pos_iff.2 hJ0
   positivity
  exact nonneg_of_mul_nonneg_left h1 h4
 have hl0:l≠0:=λh=>by
  obtain ⟨a,ha⟩:=oF g u λx=>by rw[hu,h,zero_mul]
  obtain ⟨b,hb⟩:=oF g v λx=>by rw[hv,h,zero_mul]
  obtain ⟨p,hp⟩:=hu0
  rw[ha] at hp
  obtain ⟨q,hq⟩:=hne (b/a)
  rw[ha,hb,div_mul_cancel₀ _ hp] at hq
  exact hq rfl
 obtain ⟨N₁,hN₁⟩:=exists_nat_ge l
 obtain ⟨N₂,hN₂⟩:=exists_nat_one_div_lt (lt_of_le_of_ne hl hl0.symm)
 let N:=max N₁ N₂
 have hN:l≤ N:=hN₁.trans (by exact_mod_cast aDt N₁ N₂)
 have hN':1/((N:ℝ)+1)≤ l:=(one_div_le_one_div_of_le (by positivity)
  (by have:(N₂:ℝ)≤ N:=by exact_mod_cast aDu N₁ N₂
      linarith)).trans hN₂.le
 refine ⟨N,yE ⟨hN',hN⟩ (sL g u hu) (sL g v hv) hJ0 λc hc=>?_⟩
 obtain ⟨p,hp⟩:=hne c
 rw[cC,cC,bB,bB,←map_smul] at hc
 exact hp (aC0 (λf:C(M,ℝ)=>f p) (rS g hc))
def NoUnsplitCluster.{u}(n:ℕ)(M:Type u)[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]:Prop:=
 ∀ (_:Cutoffs n M) (X:Type u) (V:Set X) (G:X→ Ku n M)
  (γ:X→ aC n M→ℝ→ X) [∀ x,aB1 (G x).aB],
  V.Nonempty→(∀ x∈V,∀ η,γ x η 0=x)→(∀ x∈V,∀ η,∀ᶠ t in 𝓝 (0:ℝ),γ x η t∈V) →
  (∀ x∈V,∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((G (γ x η t)).metric c z)=aE ((G x).metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z)) →
  ∀ (a b:ℝ) (d:ℕ),0< a→(∀ x∈V,DblE (lapW (G x)) (aL (G x)) a b∧FamN (lapW (G x)) (aL (G x)) d a b∧¬ FamN (lapW (G x)) (aL (G x)) (d+1) a b∧∀ l∈Icc a b,∀ l'∈Icc a b,lK (lapW (G x)) (aL (G x)) l→ lK (lapW (G x)) (aL (G x)) l'→ l=l')→ False
end OMA.aG
namespace OMA.aG
open S_mo_32810
variable {m:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aAc m) M][aB2 𝓘(ℂ,aAc m) ∞ M]
lemma oX[aB8 M][aA8 M]
  (g₀:S_mo_32810.KahlerMetric m M) :
  letI:=dB (m:=m) (M:=M)
  ∀ (P:Cutoffs m M) (G:aB5 g₀→ aF.Ku m M),
   (∀ φ,(G φ).metric=bO (cI g₀ φ))→∀ φ₀,
   eZ P (@nhds _ (aDo g₀) φ₀) G (G φ₀):=by
 let:=dB (m:=m) (M:=M)
 intro P G hG φ₀ δ hδ
 refine (aGl P.S).2 λc _=>?_
 have hK:aAz (aBy (aF.aA m) c '' aF9 (P.χ c)):=
  (aDl (P.χ c)).isCompact.image_of_continuousOn
   ((aBy (aF.aA m) c).continuousOn.mono (P.supp c))
 have hKs:∀ z∈aBy (aF.aA m) c '' aF9 (P.χ c),
   (aU m).symm z∈(aBy (aAc m) c).target:=by
  rintro _ ⟨x,hx,rfl⟩
  exact (aBy (aF.aA m) c).map_source (P.supp c hx)
 have h1:=Filter.eventually_all.2 λi=>Filter.eventually_all.2 λj =>
  qO g₀ φ₀ c hK hKs i j hδ
 filter_upwards[h1] with φ hφ x hx
 rw[hG,hG]
 refine (Matrix.norm_lt_iff hδ).2 λi j=>?_
 exact hφ i j _ (mem_image_of_mem _ hx)
lemma zM(g₀:S_mo_32810.KahlerMetric m M)
  (hcore:letI:=dB (m:=m) (M:=M)
   haveI:=fE (m:=m) (M:=M)
   letI:aB8 M:=borel M
   haveI:aA8 M:=⟨rfl⟩
   NoUnsplitCluster m M) :
  {φ:aB5 g₀ | HasSimpleLaplacianSpectrum (aEn g₀ φ.1)} ∈
   @residual (aB5 g₀) (aDo g₀):=by
 let:=dB (m:=m) (M:=M)
 have:=fE (m:=m) (M:=M)
 let:aB8 M:=borel M
 have:aA8 M:=⟨rfl⟩
 let:aBi (aB5 g₀):=aDo g₀
 choose G hG using λφ:aB5 g₀=>qF (cI g₀ φ)
 have hfm:∀ φ,aB1 (G φ).aB:=λφ=>uY (G φ)
 obtain ⟨P⟩:=nH (n:=m) (M:=M)
 have hMT:∀ φ₀,eZ P (𝓝 φ₀) G (G φ₀):=oX g₀ P G hG
 let Bad:ℕ→ Set (aB5 g₀):=λN =>
  {φ | DblE (lapW (G φ)) (aL (G φ)) (1/(N+1)) N}
 have hBadC (N):aAy (Bad N):=iY P G hMT
  (isCompact_Icc.image (continuous_pi λ_=>continuous_id))
 have hBadE (N):interior (Bad N)=∅:=by
  by_contra hne
  obtain ⟨a,b,d,V,hab,hV,⟨φ,hφ⟩,h1,h2,h3,h4⟩:=
   pY P G hMT (nonempty_iff_ne_empty.2 hne)
  classical
  let η' (η:aI.aC m M):aBe m M:=
   ⟨η.1,pX η.2⟩
  let γ (φ:aB5 g₀) (η:aI.aC m M)
    (t:ℝ):aB5 g₀:=
   if h:IsKahlerPotential g₀ (φ.1+t•η' η) then ⟨_,h⟩ else φ
  have hγ0 (φ η):γ φ η 0=φ:=by
   dsimp only[γ]
   split_ifs
   ·refine aK8 ?_
    change φ.1+(0:ℝ)•η' η=φ.1
    rw[aFf,aBu]
   ·rfl
  have hγ (φ η):∀ᶠ t in 𝓝 (0:ℝ),(γ φ η t).1=φ.1+t•η' η:=by
   filter_upwards[pG g₀ φ (η' η)] with t ht
   simp only[γ,dif_pos ht]
  have hγV (φ) (hφ:φ∈V) (η):∀ᶠ t in 𝓝 (0:ℝ),γ φ η t∈V:=by
   have hVn:V∈𝓝 φ:=hV.mem_nhds hφ
   rw[@nhds_induced _ _ (smoothFrechetTopology m M) aK9 φ,mem_comap] at hVn
   obtain ⟨U,hU,hUV⟩:=hVn
   filter_upwards[hγ φ η,(xM φ.1 (η' η)) hU] with t ht htU
   refine hUV ?_
   rw[mem_preimage,ht]
   exact htU
  refine hcore P (aB5 g₀) V G γ ⟨φ,hφ⟩ (λφ _ η=>hγ0 φ η) hγV
   (λφ _ η=>?_) a b d (lt_of_lt_of_le (by positivity) hab) λφ hφ=>⟨h1 _ hφ,h2 _ hφ,h3 _ hφ,h4 _ hφ⟩
  filter_upwards[hγ φ η] with t ht c z hz
  rw[hG,hG]
  exact tD g₀ φ (γ φ η t) (η' η) t ht c hz
 have hres:⋂ N,(Bad N)ᶜ∈residual (aB5 g₀):=
  countable_iInter_mem.2 λN=>residual_of_dense_open (hBadC N).isOpen_compl
   (interior_eq_empty_iff_dense_compl.1 (hBadE N))
 filter_upwards[hres] with φ hφ
 intro lam f h hf hh hf0
 by_contra hne
 push Not at hne
 have e1 (k:aBe m M) (x:M):aI.aJ (G φ) k x =
   kahlerLaplacian (aEn g₀ φ.1) k x:=
  (sJ (cI g₀ φ) k x (G φ) (hG φ)).symm
 obtain ⟨N,hN⟩:=vU (G φ) ⟨f,iM f⟩ ⟨h,iM h⟩
  (l:=lam) (λx=>(e1 f x).trans (hf x)) (λx=>(e1 h x).trans (hh x)) hf0 hne
 exact mem_iInter.1 hφ N hN
end OMA.aG
end
section
namespace OMA.aG
variable {W H:Type*}[aBb W][aBc ℝ W][aBb H][aAw ℝ H]
lemma vC{P₀ P:W →L[ℝ] H}(Q:W →L[ℝ] W)(G:H →L[ℝ] W)(hG:∀ v,G (P₀ v)=v-Q v)(hQ:∀ v,P₀ (Q v)=0)[aAq ℝ (aHq P₀.toLinearMap)](h:‖G‖*‖P-P₀‖≤ 1/2):aAq ℝ (aHq P.toLinearMap):=by
 let T:aHq P.toLinearMap →ₗ[ℝ] aHq P₀.toLinearMap:=
  (Q.toLinearMap.comp (aK6 _)).codRestrict _ λy=>hQ y
 refine aGn T ?_
 rw[←aHr,aHs]
 intro y hy
 have h1:Q (y:W)=0:=aC0 aK9 hy
 have h2:-G ((P-P₀) (y:W))=y:=by
  have h3:(P-P₀) (y:W)=-P₀ y:=by rw[_root_.sub_apply,show P (y:W)=0 from y.2,zero_sub]
  rw[h3,map_neg,neg_neg,hG,h1,aF4]
 have h4:‖(y:W)‖≤ 1/2*‖(y:W)‖:=
  calc
   ‖(y:W)‖=‖G ((P-P₀) (y:W))‖:=by rw[←norm_neg (G _),h2]
   _≤ ‖G‖*(‖P-P₀‖*‖(y:W)‖):=G.le_opNorm_of_le ((P-P₀).le_opNorm _)
   _=‖G‖*‖P-P₀‖*‖(y:W)‖:=by ring
   _≤ _:=aE7 h (aEg _)
 exact aK8 (norm_eq_zero.1 (by linarith[aEg (y:W)]))
lemma vV{P J:W →L[ℝ] H}{β:H →L[ℝ] H}{d:ℕ}[aAq ℝ (aHq P.toLinearMap)](e:Fin d→ W)(he:∀ i,P (e i)=0)(ho:∀ i j,⟪J (e i),β (J (e j))⟫_ℝ=if i=j then 1 else 0):d≤ aJc ℝ (aHq P.toLinearMap):=by
 have h:LinearIndependent ℝ (λi=>(⟨e i,he i⟩:aHq P.toLinearMap)):=by
  rw[Fintype.linearIndependent_iff]
  intro c hc j
  have h1:∑ i,c i•e i=0:=by simpa using aC0 aK9 hc
  have h2:=aC0 (λw=>⟪J w,β (J (e j))⟫_ℝ) h1
  simpa[aDy,sum_inner,aEs,ho] using h2
 simpa using h.fintype_card_le_finrank
lemma vW{L J:W →L[ℝ] H}{l a b:ℝ}(hl:l∈Icc a b){d:ℕ}[aAq ℝ (aHq (L-l•J).toLinearMap)](hJ:∀ v,(L-l•J) v=0→ J v=0→ v=0)(h:¬ FamN L J (d+1) a b):aJc ℝ (aHq (L-l•J).toLinearMap)≤ d:=by
 by_contra hlt
 push Not at hlt
 let f:aHq (L-l•J).toLinearMap →ₗ[ℝ] H:=J.toLinearMap.comp (aK6 _)
 have hf:aH8 f:=by
  rw[←aHr,aHs]
  exact λv hv=>aK8 (hJ v v.2 hv)
 have hr:=LinearMap.finrank_range_of_inj hf
 let B:=stdOrthonormalBasis ℝ (aHv f)
 have hle:d+1≤ aJc ℝ (aHv f):=by omega
 choose e he using λi:Fin (d+1)=>(B (aGm hle i)).2
 refine h (nN.2 ⟨λ_=>l,λi=>e i,λ_=>hl,λi=>?_,λi j=>?_⟩)
 ·exact sub_eq_zero.1 (e i).2
 ·have h1:=orthonormal_iff_ite.1 B.orthonormal (aGm hle i) (aGm hle j)
  have h2:⟪J (e i:W),J (e j:W)⟫_ℝ =
    ⟪(B (aGm hle i):H),(B (aGm hle j):H)⟫_ℝ:=
   congrArg₂ (λx y:H=>⟪x,y⟫_ℝ) (he i) (he j)
  rw[h2]
  refine (Submodule.coe_inner _ _ _).symm.trans (h1.trans ?_)
  simp only[(Fin.castLE_injective hle).eq_iff]
lemma rN[aAb W][aAb H](L J:W →L[ℝ] H)(hJ:aB0 J)(hsym:∀ u v,⟪L u,J v⟫_ℝ=⟪J u,L v⟫_ℝ){s:ℝ}(hT:aH7 (L+s•J)){K:ℝ}(hK:0≤ K)(hc:∀ v,‖v‖≤ K*‖L v+(1:ℝ)•J v‖){A:ℝ→ W →L[ℝ] H}{A':W →L[ℝ] H}{β:ℝ→ H →L[ℝ] H}{β':H →L[ℝ] H}(hA:aAu A A' 0)(hβ:aAu β β' 0)(hA0:A 0=L)(hβ0:β 0=aFy ℝ H){a b:ℝ}{d:ℕ}(hd:d≠0)(hn:¬ FamN L J (d+1) a b)(huniq:∀ l∈Icc a b,∀ l'∈Icc a b,lK L J l→ lK L J l'→ l=l')(hF:∀ᶠ t in 𝓝 (0:ℝ),∃ x∈Icc a b,∃ e:Fin d→ W,(∀ i,A t (e i)=x•β t (J (e i)))∧∀ i j,⟪J (e i),β t (J (e j))⟫_ℝ=if i=j then 1 else 0):∃ (l:ℝ→ℝ) (l':ℝ),l 0∈Icc a b∧lK L J (l 0)∧aAu l l' 0∧(∀ᶠ t in 𝓝 (0:ℝ),l t∈Icc a b)∧∀ u,L u=l 0•J u→⟪A' u-l 0•β' (J u),J u⟫_ℝ=l'*⟪J u,J u⟫_ℝ∧∃ (w:ℝ→ W) (w':W),w 0=u∧aAu w w' 0∧∀ᶠ t in 𝓝 (0:ℝ),A t (w t)=l t•β t (J (w t)):=by
 obtain ⟨l,hl⟩:=hF.choice
 let i₀:Fin d:=⟨0,Nat.pos_of_ne_zero hd⟩
 have hl0:=hl.self_of_nhds
 have hJker:∀ v,(L-l 0•J) v=0→ J v=0→ v=0:=λv h1 h2=>by
  have h3:L v=0:=by
   rw[_root_.sub_apply,_root_.smul_apply,h2,aEx,aF4] at h1
   exact h1
  have h4:=hc v
  rw[h2,h3,aEx,aBu,aEj,mul_zero] at h4
  exact norm_le_zero_iff.1 h4
 have hE0:lK L J (l 0):=by
  obtain ⟨-,e,he,ho⟩:=hl0
  refine ⟨e i₀,λh=>?_,?_⟩
  ·have:=ho i₀ i₀
   rw[h,aD7,if_pos rfl] at this
   exact aFe this
  ·have:=he i₀
   rwa[hA0,hβ0] at this
 have hp:aBh (λt=>(A t,β t)) (𝓝 0) (𝓝 (L,aFy ℝ H)):=by
  have:=hA.continuousAt.tendsto.prodMk_nhds hβ.continuousAt.tendsto
  rwa[hA0,hβ0] at this
 have hlc:aAi l 0:=by
  rw[Metric.continuousAt_iff']
  intro ε hε
  let C:Set (Fin 1→ℝ):=(λx _=>x) '' (Icc a b∩(aJ5 (l 0) ε)ᶜ)
  have hC:aAz C:=(isCompact_Icc.inter_right Metric.isOpen_ball.isClosed_compl).image
   (continuous_pi λ_=>continuous_id)
  have h1:¬ eI J C (L,aFy ℝ H):=by
   rintro ⟨_,e,⟨x,⟨hx,hxb⟩,rfl⟩,he,ho⟩
   have hxE:lK L J x:=⟨e 0,λh=>by
    have h3:=ho 0 0
    rw[h,aD7,if_pos rfl] at h3
    exact aFe h3,he 0⟩
   refine hxb ?_
   rw[huniq x hx _ hl0.1 hxE hE0]
   exact aJ7 hε
  have h2:∀ᶠ p in 𝓝 (L,aFy ℝ H),¬ eI J C p:=by
   by_contra h
   refine h1 (iC J hJ hC (c:=1) hK aEl hc (λh=>?_)
    ((Filter.not_eventually.1 h).mono λ_=>not_not.1))
   rw[one_mul,←aEr]
   rfl
  filter_upwards[hp.eventually h2,hl] with t ht hlt
  by_contra hdist
  obtain ⟨h3,e,he,ho⟩:=hlt
  exact ht ⟨λ_=>l t,λ_=>e i₀,⟨l t,⟨h3,hdist⟩,rfl⟩,λ_=>he i₀,λi j=>by
   rw[if_pos (aK7 i j)]
   exact (ho i₀ i₀).trans (if_pos rfl)⟩
 let B:ℝ→ W →L[ℝ] H:=λt=>(β t).comp J
 have hB:aAu B (β'.comp J) 0:=
  ((aFu ℝ W H H).flip J).hasFDerivAt.comp_hasDerivAt (0:ℝ) hβ
 have hB0:B 0=J:=by
  simp only[B,hβ0]
  rfl
 let Pt:ℝ→ W →L[ℝ] H:=λt=>A t-l t•B t
 have hP0:Pt 0=L-l 0•J:=by simp only[Pt,hA0,hB0]
 have hPc:aAi Pt 0:=hA.continuousAt.sub (hlc.smul hB.continuousAt)
 obtain ⟨hfin,G,Q,hG,hQ⟩:=pO L J hJ hsym hT (l 0)
 rw[←hP0] at hfin hG hQ
 have hdim:∀ᶠ t in 𝓝 (0:ℝ),aJc ℝ (aHq (Pt 0).toLinearMap) ≤
   aJc ℝ (aHq (Pt t).toLinearMap):=by
  have hsmall:∀ᶠ t in 𝓝 (0:ℝ),‖G‖*‖Pt t-Pt 0‖≤ 1/2:=by
   have h:ContinuousAt (λt=>‖G‖*‖Pt t-Pt 0‖) 0:=
    continuousAt_const.mul (hPc.sub aC6).norm
   rw[aAi,aF3,aEj,mul_zero] at h
   exact h.eventually (aCx (by norm_num))
  have h0:aJc ℝ (aHq (Pt 0).toLinearMap)≤ d:=by
   rw[hP0] at hfin ⊢
   exact vW hl0.1 hJker hn
  filter_upwards[hsmall,hl] with t ht hlt
  obtain ⟨-,e,he,ho⟩:=hlt
  have:=vC Q G hG hQ ht
  exact h0.trans (vV (β:=β t) e (λi=>sub_eq_zero.2 (he i)) ho)
 have hlift:=uV hPc Q G hG hQ hdim
 have hbranch (u:W) (hu:L u=l 0•J u):∃ x:ℝ→ W,aBh x (𝓝 0) (𝓝 0) ∧
   ∀ᶠ t in 𝓝 (0:ℝ),Q (x t)=0∧Pt t (u+x t)=0:=by
  have hu0:Pt 0 u=0:=by
   rw[hP0]
   exact sub_eq_zero.2 hu
  obtain ⟨x,hx⟩:=(hlift.mono λt ht=>ht u hu0).choice
  refine ⟨x,?_,hx.mono λt ht=>⟨ht.1,ht.2.1⟩⟩
  have h:aAi (λt=>2*(‖G‖*‖Pt t-Pt 0‖)*‖u‖) 0:=
   (continuousAt_const.mul (continuousAt_const.mul (hPc.sub aC6).norm)).mul aC6
  rw[aAi,aF3,aEj,mul_zero,mul_zero,zero_mul] at h
  exact aF1 (hx.mono λt ht=>ht.2.2) h
 have heig (x:ℝ→ W) (u:W) (hx:∀ᶠ t in 𝓝 (0:ℝ),Pt t (u+x t)=0) :
   ∀ᶠ t in 𝓝 (0:ℝ),A t (u+x t)=l t•B t (u+x t):=
  hx.mono λt ht=>sub_eq_zero.1 ht
 have hder (u:W) (hu:L u=l 0•J u) (hu0:J u≠0) :
   aAu l (⟪A' u-l 0•β' (J u),J u⟫_ℝ/⟪J u,J u⟫_ℝ) 0:=by
  obtain ⟨x,hx0,hx⟩:=hbranch u hu
  have h1:aBh (λt=>u+x t) (𝓝 0) (𝓝 u):=by simpa using hx0.const_add u
  have h2:=pU hA hB (l:=l) (h:=J u) h1
   (heig x u (hx.mono λt ht=>ht.2)) (λv=>by rw[hA0,hB0,aD5,aEs,hsym,hu,aEt,aF3]) (by rw[hB0];exact inner_self_ne_zero.2 hu0)
  rwa[hB0] at h2
 obtain ⟨u₀,hu₀,hu₀L⟩:=id hE0
 refine ⟨l,_,hl0.1,hE0,hder u₀ hu₀L hu₀,hl.mono λ_ h=>h.1,λu hu=>⟨?_,?_⟩⟩
 ·by_cases h:J u=0
  ·rw[h,aD8,aD8,mul_zero]
  ·rw[(hder u₀ hu₀L hu₀).unique (hder u hu h),div_mul_cancel₀ _ (inner_self_ne_zero.2 h)]
 ·obtain ⟨x,hx0,hx⟩:=hbranch u hu
  have hPd:aAu Pt _ 0:=hA.sub ((hder u₀ hu₀L hu₀).smul hB)
  have hu0:Pt 0 u=0:=by
   rw[hP0]
   exact sub_eq_zero.2 hu
  have hxd:=mH hPd G hu0
   (hx.mono λt ht=>by rw[hG,ht.1,aF4]) (hx.mono λt ht=>ht.2)
  have hx00:x 0=0:=aF8 (tendsto_pure_nhds x 0 |>.mono_right aDw)
   (hx0.mono_left (pure_le_nhds 0))
  refine ⟨λt=>u+x t,_,?_,hxd.const_add u,heig x u (hx.mono λt ht=>ht.2)⟩
  simp only[hx00,aBu]
end OMA.aG
end
section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
lemma zN{W H:Type*}[aBb W][aBc ℝ W][aBb H][aAw ℝ H]{L J:W →L[ℝ] H}{k n:ℕ}(hkn:k≤ n){a b:ℝ}(h:FamN L J n a b):FamN L J k a b:=by
 obtain ⟨l,e,h1,h2,h3⟩:=nN.1 h
 refine nN.2 ⟨λi=>l (aGm hkn i),λi=>e (aGm hkn i),
  λi=>h1 _,λi=>h2 _,λi j=>?_⟩
 rw[h3]
 simp only[(Fin.castLE_injective hkn).eq_iff]
lemma vX{W H:Type*}[aBb W][aBc ℝ W][aBb H][aAw ℝ H]{L J:W →L[ℝ] H}{d:ℕ}{a b:ℝ}(h:DblE L J a b)(hn:¬ FamN L J (d+1) a b):2≤ d:=by
 by_contra hlt
 obtain ⟨_,e,⟨x,hx,rfl⟩,h2,h3⟩:=h
 exact hn (zN (by omega:d+1≤ 2) ⟨_,e,λ_ _=>hx,h2,h3⟩)
def gR(g:Ku n M)[aB1 g.aB](a b:ℝ)(d:ℕ):Prop:=
 DblE (lapW g) (aL g) a b∧FamN (lapW g) (aL g) d a b ∧
  ¬ FamN (lapW g) (aL g) (d+1) a b ∧
  ∀ l∈Icc a b,∀ l'∈Icc a b,lK (lapW g) (aL g) l→ lK (lapW g) (aL g) l'→ l=l'
lemma gR.congr{g g':Ku n M}(h:g'=g)[aB1 g.aB][aB1 g'.aB]{a b:ℝ}{d:ℕ}(hc:gR g' a b d):gR g a b d:=by
 subst h
 exact hc
lemma gR.transfer(P:Cutoffs n M)(g g':Ku n M)[aB1 g.aB][aB1 g'.aB]{a b:ℝ}{d:ℕ}(hd:d≠0)(hc:gR g' a b d):∃ x∈Icc a b,∃ e:Fin d→ aK g,(∀ i,opW g (dP g g') (e i)=x•aS g.aB (fT g g') (aL g (e i)))∧∀ i j,⟪aL g (e i),aS g.aB (fT g g') (aL g (e j))⟫_ℝ=if i=j then 1 else 0:=by
 obtain ⟨-,h2,-,h4⟩:=hc
 obtain ⟨l,e,hl,he,ho⟩:=nN.1 h2
 let i₀:Fin d:=⟨0,Nat.pos_of_ne_zero hd⟩
 have hE (i):lK (lapW g') (aL g') (l i):=⟨e i,λh=>by
  have h3:=ho i i
  rw[h,aD7,if_pos rfl] at h3
  exact aFe h3,he i⟩
 have hleq (i):l i=l i₀:=h4 _ (hl i) _ (hl i₀) (hE i) (hE i₀)
 obtain ⟨l₂,e₂,⟨x,hx,rfl⟩,he₂,ho₂⟩:=mA P g g'
  (C:={l:Fin d→ℝ | ∃ x∈Icc a b,l=λ_=>x})
  ⟨λ_=>l i₀,e,⟨l i₀,hl i₀,rfl⟩,λi=>(he i).trans (by rw[hleq i];rfl),ho⟩
 exact ⟨x,hx,e₂,he₂,ho₂⟩
lemma tG(P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](γ:aC n M→ℝ→ Ku n M)[∀ η t,aB1 (γ η t).aB](hγ0:∀ η,γ η 0=g)(hγ:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((γ η t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z)){a b:ℝ}{d:ℕ}(hc:∀ η,∀ᶠ t in 𝓝 (0:ℝ),gR (γ η t) a b d):∃ l₀:ℝ,l₀∈Icc a b∧(∃ u v:aK g,lapW g u=l₀•aL g u∧lapW g v=l₀•aL g v∧⟪aL g u,aL g u⟫_ℝ=1∧⟪aL g v,aL g v⟫_ℝ=1∧⟪aL g u,aL g v⟫_ℝ=0)∧∀ η,∃ (l:ℝ→ℝ) (l':ℝ),l 0=l₀∧aAu l l' 0∧(∀ᶠ t in 𝓝 (0:ℝ),l t∈Icc a b)∧∀ u,lapW g u=l₀•aL g u→⟪opW g (bC g η) u-l₀•aS g.aB (cW g η) (aL g u),aL g u⟫_ℝ=l'*⟪aL g u,aL g u⟫_ℝ∧∃ (w:ℝ→ aK g) (w':aK g),w 0=u∧aAu w w' 0∧∀ᶠ t in 𝓝 (0:ℝ),opW g (dP g (γ η t)) (w t)=l t•aS g.aB (fT g (γ η t)) (aL g (w t)):=by
 have hc0:gR g a b d:=(hc 0).self_of_nhds.congr (hγ0 0)
 have hd:d≠0:=by
  have:=vX hc0.1 hc0.2.2.1
  omega
 obtain ⟨_,e,⟨l₀,hl₀,rfl⟩,he,ho⟩:=hc0.1
 have hE₀:lK (lapW g) (aL g) l₀:=⟨e 0,λh=>by
  have h3:=ho 0 0
  rw[h,aD7,if_pos rfl] at h3
  exact aFe h3,he 0⟩
 refine ⟨l₀,hl₀,⟨e 0,e 1,he 0,he 1,(ho 0 0).trans (if_pos rfl),(ho 1 1).trans (if_pos rfl),(ho 0 1).trans (if_neg (by decide))⟩,λη=>?_⟩
 obtain ⟨s,-,hs⟩:=qN g
 have hA:=iL g P η (γ η) (hγ η)
 have hβ:aAu (λt=>aS g.aB (fT g (γ η t)))
   (aS g.aB (cW g η)) 0:=
  (aS g.aB).hasFDerivAt.comp_hasDerivAt (0:ℝ) (lI g P η (γ η) (hγ η))
 have hA0:opW g (dP g (γ η 0))=lapW g:=by rw[hγ0,vP g P]
 have hβ0:aS g.aB (fT g (γ η 0)) =
   aFy ℝ (Lp ℝ 2 g.aB):=by
  rw[hγ0,lO]
  exact aFw (tZ g)
 obtain ⟨l,l',hl,hlE,hld,hlI,h⟩:=rN (lapW g) (aL g)
  (lT (oE n) g) (rB g) hs (K:=max 1 1⁻¹) (by positivity)
  (jZ g aEl) hA hβ hA0 hβ0 hd hc0.2.2.1 hc0.2.2.2
  ((hc η).mono λt ht=>ht.transfer P g (γ η t) hd)
 have hl0:l 0=l₀:=hc0.2.2.2 _ hl _ hl₀ hlE hE₀
 rw[hl0] at h
 exact ⟨l,l',hl0,hld,hlI,h⟩
lemma vY(P:Cutoffs n M)(g g':Ku n M)[aB1 g.aB][aB1 g'.aB](u v:aK g):⟪opW g (dP g g') u,aL g v⟫_ℝ=⟪aL g u,opW g (dP g g') v⟫_ℝ:=by
 obtain ⟨C,-,hop⟩:=gE g P
 obtain ⟨δ,hδ,hb⟩:=fJ P g g'
 have e:=(hop _ δ hδ hb).1
 refine (bU g).induction_on₂ (p:=λu v=>⟪opW g (dP g g') u,aL g v⟫_ℝ =
  ⟪aL g u,opW g (dP g g') v⟫_ℝ) ?_ (λa b=>?_) u v
 ·exact aDk
   (((opW g (dP g g')).continuous.comp aCb).inner ((aL g).continuous.comp aCe))
   (((aL g).continuous.comp aCb).inner ((opW g (dP g g')).continuous.comp aCe))
 ·rw[e,e,cC,cC,bB,bB,dT,dT]
  exact yW g g' a b (pF g' a b)
lemma gX(P:Cutoffs n M)(g:Ku n M)(η:aC n M):∃ δ:ℝ,0≤ δ∧dF P (bC g η) δ:=by
 obtain ⟨V,hV0,hV⟩:=dR P (B:=λc z=>bX
  (aE (g.metric c z))
  ((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z))
  λc=>gQ (cE g c)
   ((bN η.2 c).const_smul (1/2:ℝ))
 exact ⟨(aH5 (Fin n×Fin 2):ℝ)^2*V,aEa (aEz _) hV0,dQ P (B:=λc z=>bX (aE (g.metric c z))
   ((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z))
   (λv c _ x hx=>dC g η v c x (P.supp c hx)) hV⟩
section Line
variable (P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](γ:aC n M→ℝ→ Ku n M)[∀ η t,aB1 (γ η t).aB](hγ:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((γ η t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z))
include P hγ
lemma mJ(η:aC n M)(u v:aK g):⟪opW g (bC g η) u,aL g v⟫_ℝ=⟪aL g u,opW g (bC g η) v⟫_ℝ:=
 yV (aL g) (iL g P η (γ η) (hγ η))
  (aGj λt=>vY P g (γ η t)) u v
lemma qS(η a b:aC n M):∫ x,bM g η.1 a.1 x*b.1 x ∂g.aB=∫ x,a.1 x*bM g η.1 b.1 x ∂g.aB:=by
 obtain ⟨C,-,hop⟩:=gE g P
 obtain ⟨δ,hδ,hb⟩:=gX P g η
 have e:=(hop _ δ hδ hb).1
 have h:=mJ P g γ hγ η (toW g a) (toW g b)
 rw[e,e,cC,cC,bB,bB,dT,dT] at h
 exact h
lemma iZ(η a b:aC n M):∫ x,bM g η.1 a.1 x*b.1 x ∂g.aB=∫ x,η.1 x*bM g a.1 b.1 x ∂g.aB:=by
 rw[lZ g η.2 a.2]
 exact qS P g γ hγ a η b
end Line
end OMA.aG
end
section
namespace OMA.aG
variable {W H:Type*}[aBb W][aBc ℝ W][aBb H][aAw ℝ H]
lemma gF{X:ℝ→ W →L[ℝ] H}{X':W →L[ℝ] H}(J:W →L[ℝ] H)(hX:aAu X X' 0){p q:ℝ→ W}{p' q':W}(hp:aAu p p' 0)(hq:aAu q q' 0):aAu (λt=>⟪X t (p t),J (q t)⟫_ℝ) (⟪X' (p 0),J (q 0)⟫_ℝ+⟪X 0 p',J (q 0)⟫_ℝ+⟪X 0 (p 0),J q'⟫_ℝ) 0:=by
 have h1:aAu (λt=>X t (p t)) (X' (p 0)+X 0 p') 0:=hX.clm_apply hp
 have h2:aAu (λt=>J (q t)) (J q') 0:=J.hasFDerivAt.comp_hasDerivAt (0:ℝ) hq
 refine (h1.inner ℝ h2).congr_deriv ?_
 rw[aD4]
 ring
lemma pZ{X B:ℝ→ W →L[ℝ] H}{X' B':W →L[ℝ] H}(J:W →L[ℝ] H)(hX:aAu X X' 0)(hB:aAu B B' 0){p q:ℝ→ W}{p' q':W}(hp:aAu p p' 0)(hq:aAu q q' 0){c:ℝ→ℝ}(hpp:∀ᶠ t in 𝓝 (0:ℝ),⟪X t (p t),J (p t)⟫_ℝ=c t*⟪B t (p t),J (p t)⟫_ℝ)(hqq:∀ᶠ t in 𝓝 (0:ℝ),⟪X t (q t),J (q t)⟫_ℝ=c t*⟪B t (q t),J (q t)⟫_ℝ)(hpq:∀ᶠ t in 𝓝 (0:ℝ),⟪X t (p t),J (q t)⟫_ℝ=c t*⟪B t (p t),J (q t)⟫_ℝ)(h1:⟪B 0 (p 0),J (p 0)⟫_ℝ=1)(h2:⟪B 0 (q 0),J (q 0)⟫_ℝ=1)(h3:⟪B 0 (p 0),J (q 0)⟫_ℝ=0):((⟪X' (p 0),J (p 0)⟫_ℝ+⟪X 0 p',J (p 0)⟫_ℝ+⟪X 0 (p 0),J p'⟫_ℝ)-(⟪X' (q 0),J (q 0)⟫_ℝ+⟪X 0 q',J (q 0)⟫_ℝ+⟪X 0 (q 0),J q'⟫_ℝ)=c 0*((⟪B' (p 0),J (p 0)⟫_ℝ+⟪B 0 p',J (p 0)⟫_ℝ+⟪B 0 (p 0),J p'⟫_ℝ)-(⟪B' (q 0),J (q 0)⟫_ℝ+⟪B 0 q',J (q 0)⟫_ℝ+⟪B 0 (q 0),J q'⟫_ℝ)))∧⟪X' (p 0),J (q 0)⟫_ℝ+⟪X 0 p',J (q 0)⟫_ℝ+⟪X 0 (p 0),J q'⟫_ℝ=c 0*(⟪B' (p 0),J (q 0)⟫_ℝ+⟪B 0 p',J (q 0)⟫_ℝ+⟪B 0 (p 0),J q'⟫_ℝ):=by
 have e1:=hpp.self_of_nhds
 have e2:=hqq.self_of_nhds
 have e3:=hpq.self_of_nhds
 rw[h1,mul_one] at e1
 rw[h2,mul_one] at e2
 rw[h3,mul_zero] at e3
 have d1:=gF J hX hp hp
 have d2:=gF J hX hq hq
 have d3:=gF J hX hp hq
 have g1:=gF J hB hp hp
 have g2:=gF J hB hq hq
 have g3:=gF J hB hp hq
 have u1:=(d1.mul g2).unique ((d2.mul g1).congr_of_eventuallyEq (by
  filter_upwards[hpp,hqq] with t a b
  simp only[aJg,a,b]
  ring))
 have u2:=(d3.mul g1).unique ((d1.mul g3).congr_of_eventuallyEq (by
  filter_upwards[hpp,hpq] with t a b
  simp only[aJg,a,b]
  ring))
 rw[e1,e2,h1,h2] at u1
 rw[e1,e3,h1,h3] at u2
 constructor
 ·linear_combination u1
 ·linear_combination u2
end OMA.aG
end
section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
lemma zA(g:Ku n M)(η:aC n M)(a:ℝ)(x:M)(h:aT (n:=n) λ_:M=>a):bM g η.1 (λ_=>a) x=0:=by
 have hx:=aE0 (aA n) x
 have e:=dL g η.2 h x x hx
 refine e.trans ?_
 rw[show (λ_:M=>a)∘ (aBy (aA n) x).symm=λ_=>a from rfl,
  jR,Matrix.mul_zero,aIs]
lemma wP(P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](γ:aC n M→ℝ→ Ku n M)[∀ η t,aB1 (γ η t).aB](hγ:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((γ η t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z)){κ l:ℝ}(hκ:κ≠0)(hl:l≠0)(w:aK g)(hw:lapW g w=l•aL g w)(h:∀ η,opW g (bC g η) w=κ•aS g.aB (cW g η) (aL g w)):aL g w=0:=by
 let o:aC n M:=⟨λ_=>(1:ℝ),λ_=>aC4⟩
 have key (η:aC n M):⟪aL g w,aL g (toW g η)⟫_ℝ=0:=by
  obtain ⟨C,-,hop⟩:=gE g P
  obtain ⟨δ,hδ,hb⟩:=gX P g η
  have e:=(hop _ δ hδ hb).1 o
  have e0:bC g η o=0:=aG7 λx=>zA g η 1 x o.2
  rw[e0,map_zero] at e
  have h1:=mJ P g γ hγ η w (toW g o)
  rw[e,aD8,h η,aEs,nI] at h1
  have h2:=(mul_eq_zero.1 h1).resolve_left hκ
  have h3:aS g.aB (cW g η) (aL g (toW g o)) =
    (-(1/2):ℝ)•lapW g (toW g η):=by
   rw[cC,bB,dS,kZ,eN,←map_smul]
   refine aC0 _ (aG7 λx=>?_)
   change -(1/2:ℝ)*aJ g η.1 x*1=-(1/2:ℝ)*aJ g η.1 x
   rw[mul_one]
  rw[h3,aEt,←rB,hw,aEs] at h2
  have h4:(-(1/2):ℝ)≠0:=by norm_num
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left h4)).resolve_left hl
 have h5:∀ f:C(M,ℝ),True:=λ_=>trivial
 have h6:=(aDk (f:=λy:aK g=>⟪aL g w,aL g y⟫_ℝ) (g:=λ_=>(0:ℝ))
  (by fun_prop) aCa)
 have h7:⟪aL g w,aL g w⟫_ℝ=0:=
  (bU g).induction_on (p:=λy=>⟪aL g w,aL g y⟫_ℝ=0) w h6 key
 exact inner_self_eq_zero.1 h7
def cA(f k:aA n→ℝ)(z:aA n):RMat n:=
 aE (hermitianize ((aCp ℝ f z).smulRight (aCp ℝ k z)+(aCp ℝ k z).smulRight (aCp ℝ f z)))
lemma qT{f:aA n→ℝ}{z:aA n}(hf:aAf ℝ ∞ f z):aAm ℝ (aCp ℝ f) z:=
 (show aAf ℝ ∞ (aCp ℝ f) z from hf.fderiv_right (by simp)).differentiableAt (by simp)
lemma xN{f:aA n→ℝ}{z:aA n}(hf:aAf ℝ ∞ f z):∀ᶠ x in 𝓝 z,aAm ℝ f x:=by
 have h1:aAf ℝ 1 f z:=hf.of_le (by simp)
 filter_upwards[h1.eventually (by simp)] with x hx using hx.differentiableAt aEk
lemma gH{f k:aA n→ℝ}{z:aA n}(hf:aAf ℝ ∞ f z)(hk:aAf ℝ ∞ k z):aH (λx=>f x*k x) z=f z•aH k z+k z•aH f z+cA f k z:=by
 have hev:aCp ℝ (λx=>f x*k x) =ᶠ[𝓝 z]
   λx=>f x•aCp ℝ k x+k x•aCp ℝ f x:=by
  filter_upwards[xN hf,xN hk] with x h1 h2 using aCu h1 h2
 have h0f:=hf.differentiableAt (by simp)
 have h0k:=hk.differentiableAt (by simp)
 have h2:aCp ℝ (aCp ℝ λx=>f x*k x) z =
   (f z•aCp ℝ (aCp ℝ k) z+(aCp ℝ f z).smulRight (aCp ℝ k z)) +
    (k z•aCp ℝ (aCp ℝ f) z+(aCp ℝ k z).smulRight (aCp ℝ f z)):=by
  rw[hev.fderiv_eq]
  exact ((h0f.hasFDerivAt.smul (qT hk).hasFDerivAt).add (h0k.hasFDerivAt.smul (qT hf).hasFDerivAt)).fderiv
 have h3:aV (λx=>f x*k x) z=f z•aV k z+k z•aV f z +
   hermitianize ((aCp ℝ f z).smulRight (aCp ℝ k z)+(aCp ℝ k z).smulRight (aCp ℝ f z)):=by
  simp only[aV,h2,map_add,map_smul]
  abel
 rw[←bE (hf.mul hk),←bE hf,←bE hk,h3]
 rfl
lemma sM{φ:ℝ→ℝ}(hφ:aAe ℝ ∞ φ){f:aA n→ℝ}{z:aA n}(hf:aAf ℝ ∞ f z):aH (λx=>φ (f x)) z=aCf φ (f z)•aH f z+(aCf (aCf φ) (f z)/2)•cA f f z:=by
 have hφ1:Differentiable ℝ φ:=hφ.differentiable (by simp)
 have hφ':aAe ℝ ∞ (aCf φ):=(contDiff_infty_iff_deriv.1 hφ).2
 have hφ2:Differentiable ℝ (aCf φ):=hφ'.differentiable (by simp)
 have hev:aCp ℝ (λx=>φ (f x)) =ᶠ[𝓝 z] λx=>aCf φ (f x)•aCp ℝ f x:=by
  filter_upwards[xN hf] with x h1
  exact ((hφ1 (f x)).hasDerivAt.comp_hasFDerivAt x h1.hasFDerivAt).fderiv
 have h0f:=hf.differentiableAt (by simp)
 have h1:aAv (λx=>aCf φ (f x)) (aCf (aCf φ) (f z)•aCp ℝ f z) z:=
  (hφ2 (f z)).hasDerivAt.comp_hasFDerivAt z h0f.hasFDerivAt
 have h2:aCp ℝ (aCp ℝ λx=>φ (f x)) z=aCf φ (f z)•aCp ℝ (aCp ℝ f) z +
   (aCf (aCf φ) (f z)•aCp ℝ f z).smulRight (aCp ℝ f z):=by
  rw[hev.fderiv_eq]
  exact (h1.smul (qT hf).hasFDerivAt).fderiv
 have h3:(aCf (aCf φ) (f z)•aCp ℝ f z).smulRight (aCp ℝ f z) =
   (aCf (aCf φ) (f z)/2)•((aCp ℝ f z).smulRight (aCp ℝ f z)+(aCp ℝ f z).smulRight (aCp ℝ f z)):=by
  ext u v
  simp only[aG2,_root_.smul_apply,_root_.add_apply,aEv]
  ring
 have h4:aV (λx=>φ (f x)) z=aCf φ (f z)•aV f z +
   (aCf (aCf φ) (f z)/2)•hermitianize ((aCp ℝ f z).smulRight (aCp ℝ f z)+(aCp ℝ f z).smulRight (aCp ℝ f z)):=by
  simp only[aV,h2,h3,map_add,map_smul]
 have h5:aAf ℝ ∞ (λx=>φ (f x)) z:=hφ.contDiffAt.comp z hf
 rw[←bE h5,←bE hf]
 refine (aC0 aE h4).trans ?_
 rfl
lemma uA{φ:ℝ→ℝ}(hφ:aAe ℝ ∞ φ){a f:aA n→ℝ}{z:aA n}(hf:aAf ℝ ∞ f z):cA a (λx=>φ (f x)) z=aCf φ (f z)•cA a f z:=by
 have h0f:=hf.differentiableAt (by simp)
 have hφ1:Differentiable ℝ φ:=hφ.differentiable (by simp)
 have h1:aCp ℝ (λx=>φ (f x)) z=aCf φ (f z)•aCp ℝ f z:=
  ((hφ1 (f z)).hasDerivAt.comp_hasFDerivAt z h0f.hasFDerivAt).fderiv
 have h2:(aCp ℝ a z).smulRight (aCf φ (f z)•aCp ℝ f z) +
   (aCf φ (f z)•aCp ℝ f z).smulRight (aCp ℝ a z)=aCf φ (f z) •
    ((aCp ℝ a z).smulRight (aCp ℝ f z)+(aCp ℝ f z).smulRight (aCp ℝ a z)):=by
  ext u v
  simp only[aG2,_root_.smul_apply,_root_.add_apply,aEv]
  ring
 rw[cA,h1,h2,map_smul]
 rfl
def mulS(a b:aC n M):aC n M:=
 ⟨λx=>a.1 x*b.1 x,λc=>(a.2 c).mul (b.2 c)⟩
def yF{φ:ℝ→ℝ}(hφ:aAe ℝ ∞ φ)(a:aC n M):aC n M:=
 ⟨λx=>φ (a.1 x),λc=>hφ.comp_contDiffOn (a.2 c)⟩
def fM(Φ:aC n M→ M→ℝ):Prop:=
 ∀ x,∃ B:RMat n,∀ v,Φ v x=(B*aH (v.1∘ (aBy (aA n) x).symm) (aBy (aA n) x x)).trace
def bG(Φ:aC n M→ M→ℝ)(a b:aC n M)(x:M):ℝ:=
 Φ (mulS a b) x-a.1 x*Φ b x-b.1 x*Φ a x
lemma kL(v:aC n M)(x:M):aAf ℝ ∞ (v.1∘ (aBy (aA n) x).symm) (aBy (aA n) x x):=
 (v.2 x).contDiffAt ((aBy (aA n) x).open_target.mem_nhds ((aBy (aA n) x).map_source (aE0 (aA n) x)))
lemma fM.chain{Φ:aC n M→ M→ℝ}(h:fM Φ){φ:ℝ→ℝ}(hφ:aAe ℝ ∞ φ)(a θ:aC n M)(x:M):Φ (mulS a (yF hφ θ)) x=φ (θ.1 x)*Φ a x+aCf φ (θ.1 x)*(a.1 x*Φ θ x+bG Φ a θ x)+aCf (aCf φ) (θ.1 x)/2*(a.1 x*bG Φ θ θ x):=by
 obtain ⟨B,hB⟩:=h x
 have hx:(aBy (aA n) x).symm (aBy (aA n) x x)=x:=
  (aBy (aA n) x).left_inv (aE0 (aA n) x)
 have ha:=kL a x
 have hθ:=kL θ x
 let e:=(aBy (aA n) x).symm
 let z:=aBy (aA n) x x
 have hm (p q:aC n M):aH ((mulS p q).1∘ e) z =
   p.1 x•aH (q.1∘ e) z+q.1 x•aH (p.1∘ e) z +
    cA (p.1∘ e) (q.1∘ e) z:=
  (gH (f:=p.1∘ e) (k:=q.1∘ e) (kL p x) (kL q x)).trans
   (by simp only[aHa,e,z,hx])
 have hc:aH ((yF hφ θ).1∘ e) z=aCf φ (θ.1 x)•aH (θ.1∘ e) z +
   (aCf (aCf φ) (θ.1 x)/2)•cA (θ.1∘ e) (θ.1∘ e) z:=
  (sM hφ (f:=θ.1∘ e) hθ).trans (by simp only[aHa,e,z,hx])
 have hcr:cA (a.1∘ e) ((yF hφ θ).1∘ e) z =
   aCf φ (θ.1 x)•cA (a.1∘ e) (θ.1∘ e) z:=
  (uA hφ (a:=a.1∘ e) (f:=θ.1∘ e) hθ).trans
   (by simp only[aHa,e,z,hx])
 have hB' (v:aC n M):Φ v x=(B*aH (v.1∘ e) z).trace:=
  hB v
 have hv:(yF hφ θ).1 x=φ (θ.1 x):=rfl
 simp only[bG,hB',hm,hc,hcr,hv,aI9,aIf,aIo,aIq,aEv]
 ring
lemma jF(g:Ku n M):fM (n:=n) λv:aC n M=>aJ g v.1:=λx =>
 ⟨(-(1/2):ℝ)•(aE (g.metric x (aBy (aA n) x x)))⁻¹,λv=>by
  refine (cM g v.2 x x (aE0 (aA n) x)).trans ?_
  rw[aIl,aIq,aEv]
  ring⟩
lemma vD(g:Ku n M)(η:aC n M) :
  fM (n:=n) λv:aC n M=>bM g η.1 v.1:=λx =>
 ⟨_,λv=>dL g η.2 v.2 x x (aE0 (aA n) x)⟩
lemma mB(g:Ku n M)(v:aC n M) :
  fM (n:=n) λη:aC n M=>bM g η.1 v.1:=λx=>by
 obtain ⟨B,hB⟩:=vD g v x
 exact ⟨B,λη=>(aC1 (lZ g η.2 v.2) x).trans (hB η)⟩
lemma mC{E G α ι:Type*}[aBb E][aBc ℝ E][aBb G][aBc ℝ G]{l:aAp ι}{T:ι→ E →L[ℝ] G}{T₀:E →L[ℝ] G}{K:ℝ}(hT:∀ i,‖T i‖≤ K){j:α→ E}(hj:aAl j)(h:∀ a,aBh (λi=>T i (j a)) l (𝓝 (T₀ (j a))))(x:E):aBh (λi=>T i x) l (𝓝 (T₀ x)):=by
 rw[aJa]
 intro ε hε
 have hS:0< |K| + ‖T₀‖+1:=by positivity
 obtain ⟨a,ha⟩:=hj.exists_dist_lt x (ε:=ε/(2*(|K| + ‖T₀‖+1))) (by positivity)
 filter_upwards[Metric.tendsto_nhds.1 (h a) (ε/2) (by positivity)] with i hi
 have h1:T i x-T₀ x=(T i (x-j a)-T₀ (x-j a))+(T i (j a)-T₀ (j a)):=by
  rw[map_sub,map_sub]
  abel
 rw[aCh] at ha hi ⊢
 rw[h1]
 have h2:‖T i (x-j a)‖≤ |K| * ‖x-j a‖:=
  (T i).le_of_opNorm_le ((hT i).trans (aDp K)) _
 have h3:‖T₀ (x-j a)‖≤ ‖T₀‖*‖x-j a‖:=T₀.le_opNorm _
 have h4:(|K| + ‖T₀‖+1)*‖x-j a‖< ε/2:=by
  calc
   _< (|K| + ‖T₀‖+1)*(ε/(2*(|K| + ‖T₀‖+1))):=by gcongr
   _=ε/2:=by field_simp
 have h5:=aEd (T i (x-j a)-T₀ (x-j a)) (T i (j a)-T₀ (j a))
 have h6:=aEi (T i (x-j a)) (T₀ (x-j a))
 nlinarith[aEg (x-j a)]
lemma gM{X:Type*}[aBi X][aAa X][aB8 X][aA8 X](μ:aB9 X)[aB1 μ](d:C(X,ℝ)):‖aS μ d‖≤ ‖d‖:=by
 have h:‖aS μ‖≤ 1:=LinearMap.mkContinuous₂_norm_le _ aFd _
 calc
  ‖aS μ d‖≤ ‖aS μ‖*‖d‖:=(aS μ).le_opNorm d
  _≤ 1*‖d‖:=by gcongr
  _=_:=one_mul _
def bA(g:Ku n M)(θ:aC n M)(x:M):ℝ:=
 -(1/2)*bG (n:=n) (λv:aC n M=>aJ g v.1) θ θ x
lemma gY{Φ:aC n M→ M→ℝ}(h:∀ v,aAh (Φ v))(a b:aC n M):aAh (bG Φ a b):=
 ((h _).sub (a.2.continuous.mul (h b))).sub (b.2.continuous.mul (h a))
lemma bI(g:Ku n M)(θ:aC n M):aAh (bA g θ):=
 continuous_const.mul (gY (λv=>aQ g v.2) θ θ)
lemma uO(N:ℝ):aAe ℝ ∞ λs:ℝ=>aJl (N*s):=by fun_prop
lemma vZ(N:ℝ):aCf (λs:ℝ=>aJl (N*s))=λs=>-N*aJs (N*s):=by
 funext s
 have h:=((aD0 s).const_mul N).cos
 simp only[id,mul_one] at h
 rw[h.deriv]
 ring
lemma yG(N:ℝ):aCf (aCf λs:ℝ=>aJl (N*s))=λs=>-N^2*aJl (N*s):=by
 rw[vZ]
 funext s
 have h:=(((aD0 s).const_mul N).sin).const_mul (-N)
 simp only[id,mul_one] at h
 rw[h.deriv]
 ring
def osc(a θ:aC n M)(N:ℝ) :
  aC n M:=mulS a (yF (uO N) θ)
lemma fM.osc{Φ:aC n M→ M→ℝ}(h:fM Φ)(a θ:aC n M)(N:ℝ)(x:M):Φ (osc a θ N) x=aJl (N*θ.1 x)*Φ a x-N*(aJs (N*θ.1 x)*(a.1 x*Φ θ x+bG Φ a θ x))-N^2*(aJl (N*θ.1 x)*(a.1 x*bG Φ θ θ x)/2):=by
 refine (h.chain (uO N) a θ x).trans ?_
 rw[yG,vZ]
 ring
lemma mX{μ:aB9 M}[aB1 μ]{k:M→ℝ}(hk:aAh k):∃ C:ℝ,0≤ C∧∀ s:M→ℝ,(∀ x,|s x|≤ 1)→|∫ x,s x*k x ∂μ|≤ C:=by
 obtain ⟨D,hD⟩:=isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
 refine ⟨|D| * μ.real univ,by positivity,λs hs=>?_⟩
 refine norm_integral_le_of_norm_le_const (μ:=μ) (f:=λx=>s x*k x) (C:=|D|)
  (aGj λx=>?_)
 rw[aEf]
 calc
  ‖s x‖*‖k x‖≤ 1*|D|:=
    aE5 (hs x) ((hD x (mem_univ x)).trans (aDp D)) (aEg _) aFd
  _=|D| := one_mul _
lemma zO(g:Ku n M)[aB1 g.aB](f θ:aC n M):aBh (λN:ℝ=>∫ x,f.1 x*(bA g θ x*aJl (N*θ.1 x)) ∂g.aB) aBw (𝓝 0):=by
 have hL (v:aC n M):aAh (aJ g v.1):=
  aQ g v.2
 let r:M→ℝ:=λx=>f.1 x*aJ g θ.1 x+bG (n:=n)
  (λv:aC n M=>aJ g v.1) f θ x
 have hr:aAh r:=(f.2.continuous.mul (hL θ)).add (gY hL f θ)
 obtain ⟨C₁,h1,hC₁⟩:=mX (μ:=g.aB) (hL f)
 obtain ⟨C₂,h2,hC₂⟩:=mX (μ:=g.aB) hr
 have hi {k:M→ℝ} (hk:aAh k):aAx k g.aB:=
  hk.integrable_of_hasCompactSupport (aHf _)
 have hθ:=θ.2.continuous
 have hf:=f.2.continuous
 have hQ:=bI g θ
 have key (N:ℝ):N^2*∫ x,f.1 x*(bA g θ x*aJl (N*θ.1 x)) ∂g.aB =
   N*∫ x,aJs (N*θ.1 x)*r x ∂g.aB -
    ∫ x,aJl (N*θ.1 x)*aJ g f.1 x ∂g.aB:=by
  have e0:=iK g (osc f θ N).2
  have e1:∀ x,aJ g (osc f θ N).1 x=aJl (N*θ.1 x)*aJ g f.1 x -
    N*(aJs (N*θ.1 x)*r x) +
    N^2*(f.1 x*(bA g θ x*aJl (N*θ.1 x))):=λx=>by
   refine ((jF g).osc f θ N x).trans ?_
   simp only[bA,r]
   ring
  have c1:aAh λx=>aJl (N*θ.1 x)*aJ g f.1 x:=
   (Real.continuous_cos.comp (continuous_const.mul hθ)).mul (hL f)
  have c2:aAh λx=>N*(aJs (N*θ.1 x)*r x):=
   continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul hθ)).mul hr)
  have c12:aAh λx=>aJl (N*θ.1 x)*aJ g f.1 x -
    N*(aJs (N*θ.1 x)*r x):=c1.sub c2
  have c3:aAh λx=>N^2*(f.1 x*(bA g θ x*aJl (N*θ.1 x))):=
   continuous_const.mul (hf.mul (hQ.mul (Real.continuous_cos.comp (continuous_const.mul hθ))))
  rw[aDa (aGj e1),aD9 (hi c12) (hi c3),aDg (hi c1) (hi c2),aDb,aDb] at e0
  linarith
 refine aF1 (a:=λN:ℝ=>(C₂+C₁)*N⁻¹) ?_ (by simpa using tendsto_inv_atTop_zero.const_mul (C₂+C₁))
 filter_upwards[aCn (1:ℝ)] with N hN
 have hN0:0< N:=by linarith
 have b1:=hC₁ (λx=>aJl (N*θ.1 x)) λx=>aJj _
 have b2:=hC₂ (λx=>aJs (N*θ.1 x)) λx=>aJk _
 rw[aJp,←div_eq_mul_inv,aDs hN0]
 have h3:N^2*|∫ x,f.1 x*(bA g θ x*aJl (N*θ.1 x)) ∂g.aB| ≤
   N*C₂+C₁:=by
  have h5 (I:ℝ):N^2*|I| = |N^2*I| := by rw[aBl,abs_of_nonneg (aEz N)]
  rw[h5,key]
  refine (aBp _ _).trans (aBr ?_ b1)
  rw[aBl,aBn hN0]
  exact aE6 b2 hN0.le
 have h4:N*C₂+C₁≤ N*(C₂+C₁):=by nlinarith
 exact le_of_mul_le_mul_left (by nlinarith) hN0
def qcos(g:Ku n M)(θ:aC n M)(N:ℝ) :
  C(M,ℝ):=⟨λx=>bA g θ x*aJl (N*θ.1 x),
 (bI g θ).mul (Real.continuous_cos.comp (continuous_const.mul θ.2.continuous))⟩
lemma pI(g:Ku n M)(θ:aC n M)(N:ℝ):‖qcos g θ N‖≤ ‖(⟨bA g θ,bI g θ⟩:C(M,ℝ))‖:=by
 refine (aG9 _ (aEg _)).2 λx=>?_
 change ‖bA g θ x*aJl (N*θ.1 x)‖≤ _
 rw[aEf]
 calc
  _≤ ‖bA g θ x‖*1:=by
    gcongr
    exact aJj _
  _≤ _:=by
    rw[mul_one]
    exact (⟨bA g θ,bI g θ⟩:C(M,ℝ)).norm_coe_le_norm x
lemma sN(f:C(M,ℝ)){ε:ℝ}(hε:0< ε):∃ u:aC n M,∀ x,|u.1 x-f x|< ε:=by
 let I:=𝓘(ℝ,aA n)
 let:aB2 I ∞ M:=gB
 obtain ⟨u,hu⟩:=exists_contMDiffMap_forall_mem_convex_of_local_const (n:=⊤) I
  (t:=λx=>aJ5 (f x) ε) (λx=>convex_ball _ _) λx=>⟨f x,by
   filter_upwards[Metric.tendsto_nhds.1 (f.continuous.tendsto x) ε hε] with y hy
   rwa[Metric.mem_ball,dist_comm]⟩
 refine ⟨⟨u,λc=>?_⟩,λx=>?_⟩
 ·exact ((u.contMDiff).comp_contMDiffOn (aC5 (I:=I) (x:=c))).contDiffOn
 ·have h:=hu x
  rwa[Metric.mem_ball,aJm] at h
lemma lC(g:Ku n M)[aB1 g.aB]:aAl λu:aC n M=>cL2 g.aB (smC u):=by
 have h:aAl (smC:aC n M→ C(M,ℝ)):=by
  intro f
  rw[aJ8]
  intro ε hε
  obtain ⟨u,hu⟩:=sN (n:=n) f (aCy hε)
  refine ⟨smC u,⟨u,rfl⟩,lt_of_le_of_lt ((ContinuousMap.dist_le (aCy hε).le).2 λx=>?_)
   (half_lt_self hε)⟩
  rw[dist_comm,aJm]
  exact (hu x).le
 exact (nM g).comp h (cL2 g.aB).continuous
lemma zV(g:Ku n M)[aB1 g.aB](θ:aC n M)(f k:Lp ℝ 2 g.aB):aBh (λN:ℝ=>⟪aS g.aB (qcos g θ N) f,k⟫_ℝ) aBw (𝓝 0):=by
 let K:=‖(⟨bA g θ,bI g θ⟩:C(M,ℝ))‖
 have hK (N:ℝ) (f:Lp ℝ 2 g.aB) :
   ‖innerSL ℝ (aS g.aB (qcos g θ N) f)‖≤ K*‖f‖:=by
  rw[innerSL_apply_norm]
  exact (aS g.aB _).le_of_opNorm_le
   ((gM g.aB _).trans (pI g θ N)) f
 have h1 (a:aC n M) (k:Lp ℝ 2 g.aB) :
   aBh (λN:ℝ=>⟪aS g.aB (qcos g θ N) (cL2 g.aB (smC a)),k⟫_ℝ) aBw
    (𝓝 0):=by
  refine mC (T:=λN:ℝ=>innerSL ℝ (aS g.aB (qcos g θ N)
   (cL2 g.aB (smC a)))) (T₀:=0) (λN=>hK N _) (lC g) (λb=>?_) k
  refine (zO g (mulS a b) θ).congr λN=>?_
  change _=⟪aS g.aB (qcos g θ N) (cL2 g.aB (smC a)),cL2 g.aB (smC b)⟫_ℝ
  rw[dS,dT]
  refine aDa (aGj λx=>?_)
  change a.1 x*b.1 x*(bA g θ x*_)=bA g θ x*aJl (N*θ.1 x)*a.1 x*b.1 x
  ring
 refine mC (T:=λN:ℝ=>innerSL ℝ (aS g.aB (qcos g θ N) f))
  (T₀:=0) (λN=>hK N _) (lC g) (λb=>?_) k
 refine (h1 b f).congr λN=>?_
 change _=⟪aS g.aB (qcos g θ N) f,cL2 g.aB (smC b)⟫_ℝ
 rw[nI,aEq]
def fvar(g:Ku n M)[aB1 g.aB](l:ℝ)(η:aC n M):aK g →L[ℝ] Lp ℝ 2 g.aB:=
 opW g (bC g η)-l•(aS g.aB (cW g η)).comp (aL g)
def kM(g:Ku n M)(l:ℝ)(η v:aC n M) :
  C(M,ℝ):=bC g η v-l•(cW g η*smC v)
lemma jA(P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](l:ℝ)(η v:aC n M):fvar g l η (toW g v)=cL2 g.aB (kM g l η v):=by
 obtain ⟨C,-,hop⟩:=gE g P
 obtain ⟨δ,hδ,hb⟩:=gX P g η
 have e:=(hop _ δ hδ hb).1 v
 change opW g (bC g η) (toW g v) -
  l•aS g.aB (cW g η) (aL g (toW g v))=_
 rw[e,cC,bB,dS,kM,map_sub,map_smul]
lemma nO(g:Ku n M)(l:ℝ)(v:aC n M) :
  fM (n:=n) λη:aC n M=>kM g l η v:=λx=>by
 obtain ⟨B₁,h₁⟩:=mB g v x
 obtain ⟨B₂,h₂⟩:=jF g x
 refine ⟨B₁+(l/2*v.1 x)•B₂,λη=>?_⟩
 have e₁:=h₁ η
 have e₂:=h₂ η
 rw[aI3,aIl,aIo,aIq,aEv,←e₁,←e₂]
 change bM g η.1 v.1 x-l*(-(1/2:ℝ)*aJ g η.1 x*v.1 x)=_
 ring
def cosC(θ:aC n M)(N:ℝ):C(M,ℝ):=
 ⟨λx=>aJl (N*θ.1 x),Real.continuous_cos.comp (continuous_const.mul θ.2.continuous)⟩
def sinC(θ:aC n M)(N:ℝ):C(M,ℝ):=
 ⟨λx=>aJs (N*θ.1 x),Real.continuous_sin.comp (continuous_const.mul θ.2.continuous)⟩
def symb(g:Ku n M)[aB1 g.aB](l:ℝ)(θ:aC n M):aK g →L[ℝ] Lp ℝ 2 g.aB:=
 fvar g l (mulS θ θ)-(2:ℝ)•(aS g.aB (smC θ)).comp (fvar g l θ)
lemma zW(P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](l:ℝ)(a θ:aC n M)(N:ℝ):fvar g l (osc a θ N)=(aS g.aB (cosC θ N)).comp (fvar g l a)-N•(aS g.aB (sinC θ N)).comp (fvar g l (mulS a θ)-(aS g.aB (smC θ)).comp (fvar g l a))-(N^2/2)•(aS g.aB (cosC θ N*smC a)).comp (symb g l θ):=by
 refine dJ g λv=>?_
 have h (d:C(M,ℝ)) (T:aK g →L[ℝ] Lp ℝ 2 g.aB) (w:aK g) :
  ((aS g.aB d).comp T) w=aS g.aB d (T w):=rfl
 simp only[symb,_root_.sub_apply,_root_.smul_apply,h,jA P,map_sub,map_smul,dS]
 simp only[←map_smul,←map_sub]
 refine aC0 _ (aG7 λx=>?_)
 refine ((nO g l v).osc a θ N x).trans ?_
 change _=aJl (N*θ.1 x)*kM g l a v x -
  N*(aJs (N*θ.1 x)*kM g l (mulS a θ) v x-aJs (N*θ.1 x)*(θ.1 x*kM g l a v x)) -
  N^2/2*(aJl (N*θ.1 x)*a.1 x*kM g l (mulS θ θ) v x-2*(aJl (N*θ.1 x)*a.1 x*(θ.1 x*kM g l θ v x)))
 simp only[bG]
 ring
lemma jG(θ:aC n M)(N:ℝ):‖cosC θ N‖≤ 1:=
 (aG9 _ aFd).2 λx=>aJj _
lemma tH(θ:aC n M)(N:ℝ):‖sinC θ N‖≤ 1:=
 (aG9 _ aFd).2 λx=>aJk _
end OMA.aG
end
section
namespace OMA.aG
variable {W H:Type*}[aBb W][aBc ℝ W][aBb H][aBc ℝ H]
lemma xO{X A B D:W →L[ℝ] H}{a b N:ℝ}(hN:1≤ N)(ha:‖A‖≤ a)(hb:‖B‖≤ b)(h:X=A-N•B-(N^2/2)•D):‖(N^2)⁻¹•X+(1/2:ℝ)•D‖≤ (a+b)/N:=by
 have hN0:0< N:=by linarith
 have e:(N^2)⁻¹•X+(1/2:ℝ)•D=(N^2)⁻¹•A-N⁻¹•B:=by
  rw[h,smul_sub,smul_sub,aEw,aEw,show (N^2)⁻¹*(N^2/2)=1/2 by field_simp,show (N^2)⁻¹*N=N⁻¹ by field_simp]
  abel
 have h2:(N^2)⁻¹≤ N⁻¹:=inv_anti₀ hN0 (by nlinarith)
 rw[e]
 calc
  _≤ ‖(N^2)⁻¹•A‖+‖N⁻¹•B‖:=aEi _ _
  _≤ N⁻¹*a+N⁻¹*b:=by
    rw[aEh,aEh,aJq (by positivity),
     aJq (by positivity)]
    gcongr
  _=_:=by rw[←mul_add,aCi]
end OMA.aG
end
section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
lemma nP(P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](l:ℝ)(a θ:aC n M):∃ C:ℝ,0≤ C∧∀ N:ℝ,1≤ N→‖(N^2)⁻¹•fvar g l (osc a θ N)+(1/2:ℝ)•(aS g.aB (cosC θ N*smC a)).comp (symb g l θ)‖≤ C/N:=by
 have h1 (d:C(M,ℝ)) (hd:‖d‖≤ 1) (T:aK g →L[ℝ] Lp ℝ 2 g.aB) :
   ‖(aS g.aB d).comp T‖≤ ‖T‖:=by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact aE8 (aEg _) ((gM g.aB d).trans hd)
 exact ⟨‖fvar g l a‖+‖fvar g l (mulS a θ)-(aS g.aB (smC θ)).comp (fvar g l a)‖,by positivity,λN hN=>xO (W:=aK g) (H:=Lp ℝ 2 g.aB) hN
   (h1 _ (jG θ N) _) (h1 _ (tH θ N) _) (zW P g l a θ N)⟩
lemma fA(g:Ku n M)(θ:aC n M)(x:M):0≤ bA g θ x:=by
 have hx:=aE0 (aA n) x
 have hz:=(aBy (aA n) x).map_source hx
 let e:=(aBy (aA n) x).symm
 let z:=aBy (aA n) x x
 have hez:e z=x:=(aBy (aA n) x).left_inv hx
 let A:=(aE (g.metric x z))⁻¹
 have hA:A.PosDef:=(aN (g.symmetric x z hz) (g.positive x z hz)).inv
 have hm:aH ((mulS θ θ).1∘ e) z=θ.1 x•aH (θ.1∘ e) z +
   θ.1 x•aH (θ.1∘ e) z+cA (θ.1∘ e) (θ.1∘ e) z:=
  (gH (f:=θ.1∘ e) (k:=θ.1∘ e) (kL θ x) (kL θ x)).trans
   (by rw[show (θ.1∘ e) (aBy (aA n) x x)=θ.1 x from aC0 θ.1 hez])
 have h1:bA g θ x=(1/4)*(A*cA (θ.1∘ e) (θ.1∘ e) z).trace:=by
  have e1:aJ g (mulS θ θ).1 x=-(A*aH ((mulS θ θ).1∘ e) z).trace/2:=
   cM g (mulS θ θ).2 x x hx
  have e2:aJ g θ.1 x=-(A*aH (θ.1∘ e) z).trace/2:=
   cM g θ.2 x x hx
  simp only[bA,bG]
  rw[e1,e2,hm]
  simp only[aI9,aIf,aIo,aIq,aEv]
  ring
 let d:=aCp ℝ (θ.1∘ e) z
 let p:Fin n×Fin 2→ℝ:=λi=>d (aD n i)
 let q:Fin n×Fin 2→ℝ:=λi=>d (mulI (aD n i))
 have h2:cA (θ.1∘ e) (θ.1∘ e) z =
   (2:ℝ)•(aIv p p+aIv q q):=by
  ext i j
  change hermitianize (d.smulRight d+d.smulRight d) (aD n i)
   (aD n j)=2*(p i*p j+q i*q j)
  rw[cD]
  simp only[_root_.add_apply,aG2,_root_.smul_apply,aEv]
  change _=2*(d _*d _+d _*d _)
  ring
 have h3 (r:Fin n×Fin 2→ℝ):0≤ (A*aIv r r).trace:=by
  rw[Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
  have:=hA.posSemidef.dotProduct_mulVec_nonneg r
  simpa using this
 rw[h1,h2,aIf,aI9,aIq,aIo,aEv]
 have:=h3 p
 have:=h3 q
 positivity
lemma qU(g:Ku n M)(u v:aC n M)(x:M):aJ g (u+v).1 x=aJ g u.1 x+aJ g v.1 x:=
 aC1 ((gJ g).map_add u v) x
lemma pJ(g:Ku n M)(a:ℝ)(u:aC n M)(x:M):aJ g (a•u).1 x=a*aJ g u.1 x:=
 aC1 ((gJ g).map_smul a u) x
lemma zP(g:Ku n M)(p q:aC n M)(x:M) :
  |bG (n:=n) (λv:aC n M=>aJ g v.1) p q x| ≤
   bA g p x+bA g q x:=by
 have h (s:ℝ):bA g (p+s•q) x=bA g p x+s^2*bA g q x -
   s*bG (n:=n) (λv:aC n M=>aJ g v.1) p q x:=by
  have e:mulS (p+s•q) (p+s•q) =
    mulS p p+((2*s)•mulS p q+(s^2)•mulS q q):=by
   apply aK8
   funext y
   change (p.1 y+s*q.1 y)*(p.1 y+s*q.1 y) =
    p.1 y*p.1 y+(2*s*(p.1 y*q.1 y)+s^2*(q.1 y*q.1 y))
   ring
  have hv:(p+s•q).1 x=p.1 x+s*q.1 x:=rfl
  simp only[bA,bG,e,qU,pJ,hv]
  ring
 have h1:=fA g (p+(1:ℝ)•q) x
 have h2:=fA g (p+(-1:ℝ)•q) x
 rw[h] at h1 h2
 exact abs_le.2 ⟨by linarith,by linarith⟩
lemma aM{μ:aB9 M}[aB1 μ]{k:M→ℝ}(hk:aAh k):aAx k μ:=
 hk.integrable_of_hasCompactSupport (aHf _)
lemma qV(g:Ku n M)[aB1 g.aB](p:aC n M):∫ x,bA g p x ∂g.aB=∫ x,p.1 x*aJ g p.1 x ∂g.aB:=by
 have c1:aAh λx=>p.1 x*aJ g p.1 x:=
  p.2.continuous.mul (aQ g p.2)
 have c2:aAh λx=>(1/2:ℝ)*aJ g (mulS p p).1 x:=
  continuous_const.mul (aQ g (mulS p p).2)
 have e:∀ x,bA g p x=p.1 x*aJ g p.1 x-1/2*aJ g (mulS p p).1 x:=λx=>by
  simp only[bA,bG]
  ring
 rw[aDa (aGj e),aDg (aM c1) (aM c2),aDb,iK g (mulS p p).2]
 ring
def kC(g:Ku n M)(l:ℝ)(p q:aC n M)
  (x:M):ℝ:=bM g p.1 q.1 x+l/2*aJ g (mulS p q).1 x
lemma sO(g:Ku n M)(l:ℝ)(p q:aC n M):aAh (kC g l p q):=
 (bC g p q).continuous.add (continuous_const.mul (aQ g (mulS p q).2))
lemma zB(g:Ku n M)(l:ℝ)(p q:aC n M)(x:M):|kC g l p q x|≤ (aJ g p.1 x^2+aJ g q.1 x^2)+(aO g (λy=>p.1 y+1*q.1 y) x+aO g (λy=>p.1 y+(-1)*q.1 y) x)+|l| * ((p.1 x^2+aJ g q.1 x^2)+(q.1 x^2+aJ g p.1 x^2)+(bA g p x+bA g q x)):=by
 have h1:=cP g (λy=>p.1 y+1*q.1 y) x
 have h2:=cP g (λy=>p.1 y+(-1)*q.1 y) x
 have h3:=zP g p q x
 have e1:aJ g (mulS p q).1 x=p.1 x*aJ g q.1 x+q.1 x*aJ g p.1 x +
   bG (n:=n) (λv:aC n M=>aJ g v.1) p q x:=by
  simp only[bG]
  ring
 have h4:|bM g p.1 q.1 x|≤ (aJ g p.1 x^2+aJ g q.1 x^2) +
   (aO g (λy=>p.1 y+1*q.1 y) x +
    aO g (λy=>p.1 y+(-1)*q.1 y) x):=by
  simp only[bM,qL]
  rw[abs_le]
  constructor<;>nlinarith[aEz (aJ g p.1 x+aJ g q.1 x),aEz (aJ g p.1 x-aJ g q.1 x)]
 have h5:|aJ g (mulS p q).1 x|≤ 2*((p.1 x^2+aJ g q.1 x^2)+(q.1 x^2+aJ g p.1 x^2)+(bA g p x+bA g q x)):=by
  rw[e1]
  have a1:=abs_le.1 h3
  rw[abs_le]
  constructor<;>nlinarith[aEz (p.1 x+aJ g q.1 x),aEz (p.1 x-aJ g q.1 x),aEz (q.1 x+aJ g p.1 x),aEz (q.1 x-aJ g p.1 x)]
 calc
  |kC g l p q x|≤ |bM g p.1 q.1 x| + |l/2*aJ g (mulS p q).1 x| := aBk _ _
  _=|bM g p.1 q.1 x| + |l| * (|aJ g (mulS p q).1 x| / 2):=by
    rw[aBl,abs_div,abs_two]
    ring
  _≤ _:=by
    refine aBr h4 (aE6 ?_ (aBm l))
    linarith
end OMA.aG
end
section
namespace OMA.aG
variable {W H:Type*}[aBb W][aBc ℝ W][aBb H][aAw ℝ H]
lemma uP(T J:W →L[ℝ] H){K:ℝ}(hK:0≤ K)(h:∀ p q,|⟪T p,J q⟫_ℝ|≤ K*(‖p‖^2+‖q‖^2))(p q:W):|⟪T p,J q⟫_ℝ|≤ 2*K*(‖p‖*‖q‖):=by
 have h1 (ε:ℝ) (hε:0< ε):|⟪T p,J q⟫_ℝ|≤ 2*K*((‖p‖+ε)*(‖q‖+ε)):=by
  have hp:0< ‖p‖+ε:=by positivity
  have hq:0< ‖q‖+ε:=by positivity
  have h2:=h ((‖p‖+ε)⁻¹•p) ((‖q‖+ε)⁻¹•q)
  have n1:‖(‖p‖+ε)⁻¹•p‖≤ 1:=by
   rw[aEh,aJq (by positivity),inv_mul_le_one₀ hp]
   linarith
  have n2:‖(‖q‖+ε)⁻¹•q‖≤ 1:=by
   rw[aEh,aJq (by positivity),inv_mul_le_one₀ hq]
   linarith
  have h3:K*(‖(‖p‖+ε)⁻¹•p‖^2+‖(‖q‖+ε)⁻¹•q‖^2)≤ K*(1+1):=by gcongr<;>exact pow_le_one₀ (aEg _) (by assumption)
  rw[map_smul,map_smul,aEs,aEt,aBl,aBl,aBn (inv_pos.2 hp),aBn (inv_pos.2 hq)] at h2
  have h4:=h2.trans h3
  have h5:|⟪T p,J q⟫_ℝ| = ((‖p‖+ε)*(‖q‖+ε)) *
    ((‖p‖+ε)⁻¹*((‖q‖+ε)⁻¹*|⟪T p,J q⟫_ℝ|)):=by field_simp
  rw[h5]
  calc
   _≤ ((‖p‖+ε)*(‖q‖+ε))*(K*(1+1)):=by gcongr
   _=_:=by ring
 have h6:aBh (λε:ℝ=>2*K*((‖p‖+ε)*(‖q‖+ε))) (𝓝[>] 0)
   (𝓝 (2*K*(‖p‖*‖q‖))):=by
  have:aAh λε:ℝ=>2*K*((‖p‖+ε)*(‖q‖+ε)):=by fun_prop
  have h7:=this.tendsto 0
  simp only[aBu] at h7
  exact h7.mono_left aEc
 exact ge_of_tendsto h6 (by filter_upwards[self_mem_nhdsWithin] with ε hε using h1 ε hε)
lemma wQ{ι α:Type*}{F:aAp ι}{T:ι→ W →L[ℝ] H}{T₀:W →L[ℝ] H}(J:W →L[ℝ] H){K:ℝ}(hK:0≤ K)(h:∀ i p q,|⟪T i p,J q⟫_ℝ|≤ K*(‖p‖*‖q‖))(h₀:∀ p q,|⟪T₀ p,J q⟫_ℝ|≤ K*(‖p‖*‖q‖)){j:α→ W}(hj:aAl j)(hl:∀ a b,aBh (λi=>⟪T i (j a),J (j b)⟫_ℝ) F (𝓝 ⟪T₀ (j a),J (j b)⟫_ℝ))(p q:W):aBh (λi=>⟪T i p,J q⟫_ℝ) F (𝓝 ⟪T₀ p,J q⟫_ℝ):=by
 rw[aJa]
 intro ε hε
 have hS:0< K*(‖p‖+‖q‖+1)+1:=by positivity
 obtain ⟨δ,hδ0,hδ1,hδ⟩:∃ δ:ℝ,0< δ∧δ≤ 1∧K*(‖p‖+‖q‖+1)*δ≤ ε/4:=by
  refine ⟨min 1 (ε/4/(K*(‖p‖+‖q‖+1)+1)),by positivity,min_le_left _ _,?_⟩
  calc
   _≤ (K*(‖p‖+‖q‖+1)+1)*(ε/4/(K*(‖p‖+‖q‖+1)+1)):=by
     gcongr
     ·linarith
     ·exact min_le_right _ _
   _=ε/4:=by field_simp
 obtain ⟨a,ha⟩:=hj.exists_dist_lt p hδ0
 obtain ⟨b,hb⟩:=hj.exists_dist_lt q hδ0
 rw[aCh] at ha hb
 have key (S:W →L[ℝ] H) (hS:∀ p q,|⟪S p,J q⟫_ℝ|≤ K*(‖p‖*‖q‖)) :
   |⟪S p,J q⟫_ℝ-⟪S (j a),J (j b)⟫_ℝ|≤ ε/4:=by
  have e:⟪S p,J q⟫_ℝ-⟪S (j a),J (j b)⟫_ℝ =
    ⟪S (p-j a),J q⟫_ℝ+⟪S (j a),J (q-j b)⟫_ℝ:=by
   simp only[map_sub,aD5,aD6]
   ring
  have hja:‖j a‖≤ ‖p‖+1:=by
   have:=norm_sub_norm_le (j a) p
   rw[norm_sub_rev] at this
   linarith
  rw[e]
  calc
   _≤ K*(‖p-j a‖*‖q‖)+K*(‖j a‖*‖q-j b‖):=
     (aBk _ _).trans (aBr (hS _ _) (hS _ _))
   _≤ K*(δ*‖q‖)+K*((‖p‖+1)*δ):=by gcongr
   _=K*(‖p‖+‖q‖+1)*δ:=by ring
   _≤ _:=hδ
 filter_upwards[Metric.tendsto_nhds.1 (hl a b) (ε/4) (by positivity)] with i hi
 rw[aJm] at hi ⊢
 have k1:=abs_le.1 (key (T i) (h i))
 have k2:=abs_le.1 (key T₀ h₀)
 have k3:=abs_lt.1 hi
 exact abs_lt.2 ⟨by linarith,by linarith⟩
end OMA.aG
end
section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
lemma sP(g:Ku n M)[aB1 g.aB](p:aC n M):∫ x,p.1 x^2 ∂g.aB≤ ‖toW g p‖^2∧∫ x,aJ g p.1 x^2 ∂g.aB≤ ‖toW g p‖^2:=by
 have e1:∫ x,p.1 x^2 ∂g.aB=‖cF g.aB p‖^2:=by
  rw[bB,←aEr,dT]
  exact aDa (aGj λx=>pow_two _)
 have e2:∫ x,aJ g p.1 x^2 ∂g.aB=‖dA g p‖^2:=by
  rw[eN,←aEr,dT]
  exact aDa (aGj λx=>pow_two _)
 rw[e1,e2,xZ]
 exact ⟨aEp (aEg _) (aDt _ _) 2,aEp (aEg _) (aDu _ _) 2⟩
lemma zH(g:Ku n M)[aB1 g.aB](p q:aC n M)(s:ℝ)(hs:s^2=1):∫ x,aO g (λy=>p.1 y+s*q.1 y) x ∂g.aB≤ 4*(∫ x,aJ g p.1 x^2 ∂g.aB+∫ x,aJ g q.1 x^2 ∂g.aB):=by
 have c1:aAh λx=>aJ g p.1 x^2:=(aQ g p.2).pow 2
 have c2:aAh λx=>aJ g q.1 x^2:=(aQ g q.2).pow 2
 have c3:aAh λx=>aJ g (p+s•q).1 x^2:=
  (aQ g (p+s•q).2).pow 2
 have h:=nG g (p+s•q).2
 refine h.le.trans ?_
 have h1:∫ x,aJ g (p+s•q).1 x^2 ∂g.aB ≤
   ∫ x,2*(aJ g p.1 x^2+aJ g q.1 x^2) ∂g.aB:=by
  refine aDd (aM c3)
   (aM (k:=λx=>2*(aJ g p.1 x^2+aJ g q.1 x^2))
    (continuous_const.mul (c1.add c2))) λx=>?_
  change aJ g (p+s•q).1 x^2≤ 2*(aJ g p.1 x^2+aJ g q.1 x^2)
  rw[qU,pJ]
  have h2:(s*aJ g q.1 x)^2=aJ g q.1 x^2:=by rw[aEb,hs,one_mul]
  nlinarith[aEz (aJ g p.1 x-s*aJ g q.1 x)]
 rw[aDb,aD9 (aM c1) (aM c2)] at h1
 linarith
lemma uB(g:Ku n M)[aB1 g.aB](l:ℝ)(χ:C(M,ℝ))(p q:aC n M):|∫ x,χ x*kC g l p q x ∂g.aB|≤ ‖χ‖*(9+3*|l|)*(‖toW g p‖^2+‖toW g q‖^2):=by
 have cp:aAh λx=>p.1 x^2:=p.2.continuous.pow 2
 have cq:aAh λx=>q.1 x^2:=q.2.continuous.pow 2
 have cLp:aAh λx=>aJ g p.1 x^2:=(aQ g p.2).pow 2
 have cLq:aAh λx=>aJ g q.1 x^2:=(aQ g q.2).pow 2
 have ch1:=(dW g (fB p.2 q.2 1)).1
 have ch2:=(dW g (fB p.2 q.2 (-1))).1
 have cg1:=bI g p
 have cg2:=bI g q
 have k1:aAh λx=>aJ g p.1 x^2+aJ g q.1 x^2:=cLp.add cLq
 have k2:aAh λx=>aO g (λy=>p.1 y+1*q.1 y) x +
   aO g (λy=>p.1 y+(-1)*q.1 y) x:=ch1.add ch2
 have k3:aAh λx=>p.1 x^2+aJ g q.1 x^2:=cp.add cLq
 have k4:aAh λx=>q.1 x^2+aJ g p.1 x^2:=cq.add cLp
 have k5:aAh λx=>bA g p x+bA g q x:=cg1.add cg2
 have k6:aAh λx=>(aJ g p.1 x^2+aJ g q.1 x^2) +
   (aO g (λy=>p.1 y+1*q.1 y) x +
    aO g (λy=>p.1 y+(-1)*q.1 y) x):=k1.add k2
 have k7:aAh λx=>(p.1 x^2+aJ g q.1 x^2) +
   (q.1 x^2+aJ g p.1 x^2):=k3.add k4
 have k8:aAh λx=>(p.1 x^2+aJ g q.1 x^2) +
   (q.1 x^2+aJ g p.1 x^2)+(bA g p x+bA g q x):=k7.add k5
 have cR:aAh λx=>|l| * ((p.1 x^2+aJ g q.1 x^2)+(q.1 x^2+aJ g p.1 x^2)+(bA g p x+bA g q x)):=continuous_const.mul k8
 have k9:aAh λx=>(aJ g p.1 x^2+aJ g q.1 x^2) +
   (aO g (λy=>p.1 y+1*q.1 y) x +
    aO g (λy=>p.1 y+(-1)*q.1 y) x) +
   |l| * ((p.1 x^2+aJ g q.1 x^2)+(q.1 x^2+aJ g p.1 x^2)+(bA g p x+bA g q x)):=k6.add cR
 have hG (u:aC n M):∫ x,bA g u x ∂g.aB≤ ‖toW g u‖^2:=by
  obtain ⟨h1,h2⟩:=sP g u
  have c1:aAh λx=>u.1 x^2:=u.2.continuous.pow 2
  have c2:aAh λx=>aJ g u.1 x^2:=(aQ g u.2).pow 2
  rw[qV]
  have h3:∫ x,u.1 x*aJ g u.1 x ∂g.aB ≤
    ∫ x,(1/2:ℝ)*(u.1 x^2+aJ g u.1 x^2) ∂g.aB:=
   aDd (aM (u.2.continuous.mul (aQ g u.2)))
    (aM (continuous_const.mul (c1.add c2))) λx=>by
     change u.1 x*aJ g u.1 x≤ (1/2:ℝ)*(u.1 x^2+aJ g u.1 x^2)
     nlinarith[aEz (u.1 x-aJ g u.1 x)]
  rw[aDb,aD9 (aM c1) (aM c2)] at h3
  linarith
 obtain ⟨p1,p2⟩:=sP g p
 obtain ⟨q1,q2⟩:=sP g q
 have e1:=zH g p q 1 (by norm_num)
 have e2:=zH g p q (-1) (by norm_num)
 have s1:=aD9 (μ:=g.aB) (aM cLp) (aM cLq)
 have s2:=aD9 (μ:=g.aB) (aM ch1) (aM ch2)
 have s3:=aD9 (μ:=g.aB) (aM cp) (aM cLq)
 have s4:=aD9 (μ:=g.aB) (aM cq) (aM cLp)
 have s5:=aD9 (μ:=g.aB) (aM cg1) (aM cg2)
 have t1:=aD9 (μ:=g.aB) (aM k1) (aM k2)
 have t2:=aD9 (μ:=g.aB) (aM k3) (aM k4)
 have t3:=aD9 (μ:=g.aB) (aM k7) (aM k5)
 have t4:=aD9 (μ:=g.aB) (aM k6) (aM cR)
 rw[aDb] at t4
 have h1:|∫ x,χ x*kC g l p q x ∂g.aB|≤ ∫ x,‖χ‖ *
   ((aJ g p.1 x^2+aJ g q.1 x^2)+(aO g (λy=>p.1 y+1*q.1 y) x +
     aO g (λy=>p.1 y+(-1)*q.1 y) x) +
    |l| * ((p.1 x^2+aJ g q.1 x^2)+(q.1 x^2+aJ g p.1 x^2)+(bA g p x+bA g q x))) ∂g.aB:=by
  have k10:aAh λx=>‖χ‖*((aJ g p.1 x^2+aJ g q.1 x^2)+(aO g (λy=>p.1 y+1*q.1 y) x +
     aO g (λy=>p.1 y+(-1)*q.1 y) x) +
    |l| * ((p.1 x^2+aJ g q.1 x^2)+(q.1 x^2+aJ g p.1 x^2)+(bA g p x+bA g q x))):=continuous_const.mul k9
  change ‖∫ x,χ x*kC g l p q x ∂g.aB‖≤ _
  refine norm_integral_le_of_norm_le (aM (μ:=g.aB) k10) (aGj λx=>?_)
  rw[aEf]
  exact aE5 (χ.norm_coe_le_norm x) (zB g l p q x) (aEg _) (aEg _)
 rw[aDb] at h1
 refine h1.trans ?_
 rw[mul_assoc]
 refine aE6 ?_ (aEg _)
 have hl:=aBm l
 have g1:=hG p
 have g2:=hG q
 have m:=aE6 (show ∫ x,((p.1 x^2+aJ g q.1 x^2)+(q.1 x^2+aJ g p.1 x^2)+(bA g p x+bA g q x)) ∂g.aB≤ 3*(‖toW g p‖^2+‖toW g q‖^2) by linarith) hl
 linarith
section Line
variable (P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](γ:aC n M→ℝ→ Ku n M)[∀ η t,aB1 (γ η t).aB](hγ:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((γ η t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z))
include P hγ
lemma yH(l:ℝ)(χ p q:aC n M):⟪fvar g l χ (toW g p),aL g (toW g q)⟫_ℝ=∫ x,χ.1 x*kC g l p q x ∂g.aB:=by
 have c1:aAh λx=>bM g χ.1 p.1 x*q.1 x:=
  (bC g χ p).continuous.mul q.2.continuous
 have c2:aAh λx=>l/2*(aJ g χ.1 x*(mulS p q).1 x):=
  continuous_const.mul ((aQ g χ.2).mul (mulS p q).2.continuous)
 have c3:aAh λx=>χ.1 x*bM g p.1 q.1 x:=
  χ.2.continuous.mul (bC g p q).continuous
 have c4:aAh λx=>l/2*(χ.1 x*aJ g (mulS p q).1 x):=
  continuous_const.mul (χ.2.continuous.mul (aQ g (mulS p q).2))
 rw[jA P,cC,bB,dT]
 have e1:∀ x,kM g l χ p x*smC q x=bM g χ.1 p.1 x*q.1 x +
   l/2*(aJ g χ.1 x*(mulS p q).1 x):=λx=>by
  change (bM g χ.1 p.1 x-l*(-(1/2:ℝ)*aJ g χ.1 x*p.1 x))*q.1 x =
   bM g χ.1 p.1 x*q.1 x+l/2*(aJ g χ.1 x*(p.1 x*q.1 x))
  ring
 have e2:∀ x,χ.1 x*kC g l p q x=χ.1 x*bM g p.1 q.1 x +
   l/2*(χ.1 x*aJ g (mulS p q).1 x):=λx=>by
  rw[kC]
  ring
 rw[aDa (aGj e1),aDa (aGj e2),aD9 (aM c1) (aM c2),aD9 (aM c3) (aM c4),aDb,aDb,iZ P g γ hγ χ p q,pF g χ (mulS p q)]
lemma tI(l:ℝ)(χ:aC n M)(p q:aK g):|⟪fvar g l χ p,aL g q⟫_ℝ|≤ 2*(‖smC χ‖*(9+3*|l|))*(‖p‖*‖q‖):=by
 refine uP (W:=aK g) (H:=Lp ℝ 2 g.aB) (fvar g l χ) (aL g)
  (by positivity) (λp q=>?_) p q
 refine (bU g).induction_on₂ (p:=λp q=>|⟪fvar g l χ p,aL g q⟫_ℝ| ≤
  ‖smC χ‖*(9+3*|l|)*(‖p‖^2+‖q‖^2)) ?_ (λp q=>?_) p q
 ·exact isClosed_le (((fvar g l χ).continuous.comp aCb).inner ((aL g).continuous.comp aCe)).abs
   (continuous_const.mul ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)))
 ·rw[yH P g γ hγ]
  exact uB g l (smC χ) p q
lemma lD(l:ℝ)(a θ:aC n M)(b:C(M,ℝ))(hab:∀ x,a.1 x=b x*bA g θ x)(p q:aK g):aBh (λN:ℝ=>⟪fvar g l (osc a θ N) p,aL g q⟫_ℝ) aBw (𝓝 0):=by
 have hn (N:ℝ):‖smC (osc a θ N)‖≤ ‖smC a‖:=
  (aG9 _ (aEg _)).2 λx=>by
   change ‖a.1 x*aJl (N*θ.1 x)‖≤ _
   rw[aEf]
   exact (mul_le_of_le_one_right (aEg _) (aJj _)).trans
    ((smC a).norm_coe_le_norm x)
 have h:=wQ (W:=aK g) (H:=Lp ℝ 2 g.aB) (F:=(aBw:aAp ℝ))
  (T:=λN=>fvar g l (osc a θ N)) (T₀:=0) (aL g)
  (K:=2*(‖smC a‖*(9+3*|l|))) (by positivity) (λN p q=>by
   refine (tI P g γ hγ l (osc a θ N) p q).trans ?_
   have:=hn N
   gcongr) (λp q=>by
    rw[_root_.zero_apply,aD7,abs_zero]
    positivity) (bU g) (λu v=>?_) p q
 ·rwa[_root_.zero_apply,aD7] at h
 ·rw[_root_.zero_apply,aD7]
  refine (zV g θ (cL2 g.aB b) (cL2 g.aB ⟨kC g l u v,sO g l u v⟩)).congr λN=>?_
  rw[yH P g γ hγ,dS,dT]
  refine aDa (aGj λx=>?_)
  change bA g θ x*aJl (N*θ.1 x)*b x*kC g l u v x =
   a.1 x*aJl (N*θ.1 x)*kC g l u v x
  rw[hab]
  ring
end Line
end OMA.aG
end
section
namespace OMA.aG
lemma aA2{E:Type*}[aBb E][aBc ℝ E]{X A B D:E}{a b N:ℝ}(hN:1≤ N)(ha:‖A‖≤ a)(hb:‖B‖≤ b)(h:X=A-N•B+N^2•D):‖(N^2)⁻¹•X-D‖≤ (a+b)/N:=by
 have hN0:0< N:=by linarith
 have e:(N^2)⁻¹•X-D=(N^2)⁻¹•A-N⁻¹•B:=by
  rw[h,smul_add,smul_sub,aEw,aEw,aDi (by positivity),aEm,
   show (N^2)⁻¹*N=N⁻¹ by field_simp]
  abel
 have h2:(N^2)⁻¹≤ N⁻¹:=inv_anti₀ hN0 (by nlinarith)
 rw[e]
 calc
  _≤ ‖(N^2)⁻¹•A‖+‖N⁻¹•B‖:=aEi _ _
  _≤ N⁻¹*a+N⁻¹*b:=by
    rw[aEh,aEh,aJq (by positivity),
     aJq (by positivity)]
    gcongr
  _=_:=by rw[←mul_add,aCi]
variable {W H:Type*}[aBb W][aBc ℝ W][aBb H][aAw ℝ H]
lemma uC{T:ℝ→ W →L[ℝ] H}(J L₀:W →L[ℝ] H)(R:H →L[ℝ] W)(Q:W →L[ℝ] W)(hR:∀ v,R (L₀ v)=v-Q v){K:ℝ}(hK:0≤ K)(hT:∀ N p q,|⟪T N p,J q⟫_ℝ|≤ K*(‖p‖*‖q‖))(w:W){s:ℝ→ H}{V:ℝ}(happ:∀ ε > 0,∃ (ψ:ℝ→ W) (v:ℝ),|v-V|≤ ε∧(∀ᶠ N in aBw,‖s N-L₀ (ψ N)‖≤ ε)∧aBh (λN=>⟪T N (ψ N),J w⟫_ℝ) aBw (𝓝 v)∧aBh (λN=>⟪T N (Q (ψ N)),J w⟫_ℝ) aBw (𝓝 0)):aBh (λN=>⟪T N (R (s N)),J w⟫_ℝ) aBw (𝓝 V):=by
 rw[aJa]
 intro ε hε
 let S:=K*(‖R‖*‖w‖)+1
 have hS:0< S:=by positivity
 let δ:=ε/(4*S)
 have hδ:0< δ:=by positivity
 have hδ1:K*(‖R‖*δ*‖w‖)≤ ε/4:=by
  calc
   _=(S-1)*δ:=by simp only[S];ring
   _≤ S*δ:=by nlinarith
   _=ε/4:=by simp only[δ];field_simp
 have hδ2:δ≤ ε/4:=by
  simp only[δ]
  rw[div_le_div_iff₀ (by positivity) (by norm_num)]
  have:1≤ S:=aDq (by positivity)
  nlinarith
 obtain ⟨ψ,v,hv,h1,h2,h3⟩:=happ δ hδ
 filter_upwards[h1,Metric.tendsto_nhds.1 h2 (ε/4) (by positivity),
  Metric.tendsto_nhds.1 h3 (ε/4) (by positivity)] with N a1 a2 a3
 have e:R (s N)=R (s N-L₀ (ψ N))+ψ N-Q (ψ N):=by
  rw[map_sub,hR]
  abel
 have b1:|⟪T N (R (s N-L₀ (ψ N))),J w⟫_ℝ|≤ ε/4:=by
  refine (hT N _ _).trans (le_trans ?_ hδ1)
  have:=R.le_of_opNorm_le_of_le aDw a1
  gcongr
 rw[aJm] at a2 a3 ⊢
 rw[e,map_sub,map_add,aD5,aD4]
 have c1:=abs_le.1 b1
 have c2:=abs_lt.1 a2
 have c3:=abs_lt.1 a3
 have c4:=abs_le.1 hv
 exact abs_lt.2 ⟨by linarith,by linarith⟩
end OMA.aG
end
section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
section Line
variable (P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](γ:aC n M→ℝ→ Ku n M)[∀ η t,aB1 (γ η t).aB](hγ:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((γ η t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z))
include P hγ
lemma uD(l:ℝ)(η:aC n M)(u v:aK g):⟪fvar g l η u,aL g v⟫_ℝ=⟪aL g u,fvar g l η v⟫_ℝ:=by
 change ⟪opW g (bC g η) u-l•aS g.aB (cW g η) (aL g u),aL g v⟫_ℝ =
  ⟪aL g u,opW g (bC g η) v-l•aS g.aB (cW g η) (aL g v)⟫_ℝ
 rw[aD5,aD6,mJ P g γ hγ,aEs,aEt,nI]
end Line
lemma qW(g:Ku n M)[aB1 g.aB](β θ:aC n M):∃ C:ℝ,0≤ C∧∀ N:ℝ,1≤ N→‖(N^2)⁻¹•lapW g (toW g (osc β θ N))-aS g.aB (qcos g θ N) (cL2 g.aB (smC β))‖≤ C/N∧‖(N^2)⁻¹•aL g (toW g (osc β θ N))‖≤ C/N:=by
 let r:C(M,ℝ):=lapC g (mulS β θ)-smC θ*lapC g β
 let k:=‖cL2 (X:=M) g.aB‖
 have hk (f:C(M,ℝ)) {c:ℝ} (hf:‖f‖≤ c):‖cL2 g.aB f‖≤ k*c:=
  (cL2 g.aB).le_of_opNorm_le_of_le aDw hf
 have hm (d f:C(M,ℝ)) (hd:‖d‖≤ 1):‖d*f‖≤ ‖f‖:=
  (norm_mul_le _ _).trans (aE8 (aEg _) hd)
 refine ⟨k*‖lapC g β‖+k*‖r‖+k*‖smC β‖,by positivity,λN hN=>⟨?_,?_⟩⟩
 ·have hN0:0< N:=by linarith
  have h:=aA2 (X:=lapW g (toW g (osc β θ N)))
   (A:=cL2 g.aB (cosC θ N*lapC g β)) (B:=cL2 g.aB (sinC θ N*r))
   (D:=aS g.aB (qcos g θ N) (cL2 g.aB (smC β))) hN
   (hk _ (hm _ _ (jG θ N))) (hk _ (hm _ _ (tH θ N))) (by
    rw[kZ,eN,dS,←map_smul,←map_smul,←map_sub,←map_add]
    refine aC0 _ (aG7 λx=>?_)
    refine ((jF g).osc β θ N x).trans ?_
    change _=aJl (N*θ.1 x)*aJ g β.1 x -
     N*(aJs (N*θ.1 x)*(aJ g (mulS β θ).1 x-θ.1 x*aJ g β.1 x)) +
     N^2*(bA g θ x*aJl (N*θ.1 x)*β.1 x)
    simp only[bA,bG]
    ring)
  have h5:0≤ k*‖smC β‖:=by positivity
  exact h.trans (div_le_div_of_nonneg_right (by linarith) hN0.le)
 ·have hN0:0< N:=by linarith
  have h2:(N^2)⁻¹≤ N⁻¹:=inv_anti₀ hN0 (by nlinarith)
  have e:smC (osc β θ N)=cosC θ N*smC β:=aG7 λx=>aE4 _ _
  rw[cC,bB,e,aEh,aJq (by positivity),aCi]
  have h3:=hk _ (hm _ (smC β) (jG θ N))
  have h4:k*‖smC β‖≤ k*‖lapC g β‖+k*‖r‖+k*‖smC β‖:=
   aDq (by positivity)
  exact aE5 h2 (h3.trans h4) (aEg _) (by positivity)
lemma wA(g:Ku n M)[aB1 g.aB](a β θ:aC n M)(b:C(M,ℝ))(hab:∀ x,a.1 x=b x*bA g θ x)(f:Lp ℝ 2 g.aB):aBh (λN:ℝ=>⟪cL2 g.aB (smC (osc β θ N)),aS g.aB (cosC θ N*smC a) f⟫_ℝ) aBw (𝓝 (1/2*⟪aS g.aB (smC a) (cL2 g.aB (smC β)),f⟫_ℝ)):=by
 have h:=((zV g θ (cL2 g.aB (b*smC β)) f).comp (tendsto_id.const_mul_atTop (two_pos:(0:ℝ)< 2))).const_mul (1/2:ℝ)
 have h':=h.const_add (1/2*⟪aS g.aB (smC a) (cL2 g.aB (smC β)),f⟫_ℝ)
 rw[mul_zero,aBu] at h'
 refine h'.congr λN=>?_
 have e:cosC θ N*smC a*smC (osc β θ N)=(1/2:ℝ)•(smC a*smC β) +
   (1/2:ℝ)•(qcos g θ (2*N)*(b*smC β)):=aG7 λx=>by
  change aJl (N*θ.1 x)*a.1 x*(β.1 x*aJl (N*θ.1 x)) =
   1/2*(a.1 x*β.1 x)+1/2*(bA g θ x*aJl (2*N*θ.1 x)*(b x*β.1 x))
  rw[mul_assoc 2 N,Real.cos_two_mul,hab]
  ring
 have e2:=dS g.aB (cosC θ N*smC a) (smC (osc β θ N))
 rw[e,map_add,map_smul,map_smul,←dS,←dS] at e2
 rw[←nI,e2,aD4,aEs,aEs]
 rfl
lemma xA(μ:aB9 M)[aB1 μ](d d':C(M,ℝ))(f:Lp ℝ 2 μ):aS μ (d*d') f=aS μ d (aS μ d' f):=by
 apply Lp.ext
 filter_upwards[gD μ (d*d') f,gD μ d (aS μ d' f),gD μ d' f] with x h1 h2 h3
 rw[h1,h2,h3,aG8,mul_assoc]
lemma gZ(C:ℝ):aBh (λN:ℝ=>C/N) aBw (𝓝 0):=
 tendsto_const_nhds.div_atTop tendsto_id
section Line
variable (P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](γ:aC n M→ℝ→ Ku n M)[∀ η t,aB1 (γ η t).aB](hγ:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((γ η t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z))
include P hγ
lemma wB(l:ℝ)(a β θ:aC n M)(b:C(M,ℝ))(hab:∀ x,a.1 x=b x*bA g θ x)(w:aK g):aBh (λN:ℝ=>⟪fvar g l (osc a θ N) ((N^2)⁻¹•toW g (osc β θ N)),aL g w⟫_ℝ) aBw (𝓝 (-(1/4)*⟪aS g.aB (smC a) (cL2 g.aB (smC β)),symb g l θ w⟫_ℝ)):=by
 obtain ⟨C,hC,h⟩:=nP P g l a θ
 let y:=symb g l θ w
 let o:ℝ→ Lp ℝ 2 g.aB:=λN=>cL2 g.aB (smC (osc β θ N))
 let X:ℝ→ Lp ℝ 2 g.aB:=λN=>(N^2)⁻¹•fvar g l (osc a θ N) w +
  (1/2:ℝ)•aS g.aB (cosC θ N*smC a) y
 let k:=‖cL2 (X:=M) g.aB‖*‖smC β‖
 have ho (N:ℝ):‖o N‖≤ k:=by
  refine (cL2 g.aB).le_of_opNorm_le_of_le aDw ?_
  have e:smC (osc β θ N)=cosC θ N*smC β:=aG7 λx=>aE4 _ _
  rw[e]
  exact (norm_mul_le _ _).trans (aE8 (aEg _) (jG θ N))
 have hX:aBh (λN=>⟪o N,X N⟫_ℝ) aBw (𝓝 0):=by
  refine aF1 (a:=λN=>k*(C*‖w‖)/N) ?_ (gZ _)
  filter_upwards[aCn (1:ℝ)] with N hN
  have h1:‖X N‖≤ C/N*‖w‖:=aFz _ (h N hN) w
  calc
   _≤ ‖o N‖*‖X N‖:=norm_inner_le_norm _ _
   _≤ k*(C/N*‖w‖):=aE5 (ho N) h1 (aEg _) (by positivity)
   _=_:=by ring
 have h2:=hX.sub ((wA g a β θ b hab y).const_mul (1/2:ℝ))
 have e0:(0:ℝ)-1/2*(1/2*⟪aS g.aB (smC a) (cL2 g.aB (smC β)),y⟫_ℝ) =
   -(1/4)*⟪aS g.aB (smC a) (cL2 g.aB (smC β)),y⟫_ℝ:=by ring
 rw[e0] at h2
 refine h2.congr λN=>?_
 rw[uD P g γ hγ,map_smul,aEs,cC,bB]
 simp only[X,o,inner_add_right,aEt]
 ring
lemma wR(l:ℝ)(a β θ:aC n M)(b:C(M,ℝ))(hab:∀ x,a.1 x=b x*bA g θ x)(w:aK g):∃ C:ℝ,0≤ C∧∀ N:ℝ,1≤ N→‖-((N^2)⁻¹•fvar g l (osc a θ N) w)-(lapW g-l•aL g) ((N^2)⁻¹•toW g (osc β θ N))‖≤ C/N+‖(⟨bA g θ,bI g θ⟩:C(M,ℝ))‖*‖(1/2:ℝ)•aS g.aB b (symb g l θ w)-cL2 g.aB (smC β)‖:=by
 obtain ⟨C₁,hC₁,h₁⟩:=nP P g l a θ
 obtain ⟨C₂,hC₂,h₂⟩:=qW g β θ
 refine ⟨C₁*‖w‖+C₂+|l| * C₂,by positivity,λN hN=>?_⟩
 obtain ⟨h3,h4⟩:=h₂ N hN
 let y:=symb g l θ w
 let X:=(N^2)⁻¹•fvar g l (osc a θ N) w+(1/2:ℝ)•aS g.aB (cosC θ N*smC a) y
 let Y:=(N^2)⁻¹•lapW g (toW g (osc β θ N)) -
  aS g.aB (qcos g θ N) (cL2 g.aB (smC β))
 let Z:=(N^2)⁻¹•aL g (toW g (osc β θ N))
 let D:=(1/2:ℝ)•aS g.aB b y-cL2 g.aB (smC β)
 have hX:‖X‖≤ C₁/N*‖w‖:=aFz _ (h₁ N hN) w
 have hD:‖aS g.aB (qcos g θ N) D‖ ≤
   ‖(⟨bA g θ,bI g θ⟩:C(M,ℝ))‖*‖D‖:=
  (aS g.aB _).le_of_opNorm_le ((gM g.aB _).trans (pI g θ N)) D
 have e1:cosC θ N*smC a=qcos g θ N*b:=aG7 λx=>by
  change aJl (N*θ.1 x)*a.1 x=bA g θ x*aJl (N*θ.1 x)*b x
  rw[hab]
  ring
 have e2:aS g.aB (qcos g θ N) D=(1/2:ℝ)•aS g.aB (cosC θ N*smC a) y -
   aS g.aB (qcos g θ N) (cL2 g.aB (smC β)):=by
  rw[e1,xA,map_sub,map_smul]
 have e:-((N^2)⁻¹•fvar g l (osc a θ N) w)-(lapW g-l•aL g)
   ((N^2)⁻¹•toW g (osc β θ N))=-X-Y+l•Z+aS g.aB (qcos g θ N) D:=by
  rw[e2,_root_.sub_apply,_root_.smul_apply,map_smul,map_smul]
  simp only[X,Y,Z]
  abel
 rw[e]
 have hZ:‖l•Z‖≤ |l| * (C₂/N):=by
  rw[aEh,aJp]
  exact aE6 h4 (aBm l)
 have n1:=aEd (-X-Y+l•Z) (aS g.aB (qcos g θ N) D)
 have n2:=aEd (-X-Y) (l•Z)
 have n3:=aEi (-X) Y
 rw[norm_neg] at n3
 have e3:(C₁*‖w‖+C₂+|l| * C₂)/N=C₁/N*‖w‖+C₂/N+|l| * (C₂/N):=by ring
 rw[e3]
 have h3':‖Y‖≤ C₂/N:=h3
 linarith
lemma nQ(l:ℝ)(R:Lp ℝ 2 g.aB →L[ℝ] aK g)(Q:aK g →L[ℝ] aK g)(hR:∀ v,R ((lapW g-l•aL g) v)=v-Q v)(hQ:∀ v,lapW g (Q v)=l•aL g (Q v))(hc:∀ η,∃ c:ℝ,∀ e e',lapW g e=l•aL g e→ lapW g e'=l•aL g e'→⟪fvar g l η e,aL g e'⟫_ℝ=c*⟪aL g e,aL g e'⟫_ℝ)(a θ:aC n M)(b:C(M,ℝ))(hab:∀ x,a.1 x=b x*bA g θ x)(w₁ w₂:aK g)(hw₂:lapW g w₂=l•aL g w₂)(hn:⟪aL g w₂,aL g w₂⟫_ℝ=1):aBh (λN:ℝ=>⟪fvar g l (osc a θ N) (R (-((N^2)⁻¹•fvar g l (osc a θ N) w₁))),aL g w₂⟫_ℝ) aBw (𝓝 (-(1/4)*⟪aS g.aB (smC a) ((1/2:ℝ)•aS g.aB b (symb g l θ w₁)),symb g l θ w₂⟫_ℝ)):=by
 have hna (N:ℝ):‖smC (osc a θ N)‖≤ ‖smC a‖:=by
  have e:smC (osc a θ N)=cosC θ N*smC a:=aG7 λx=>aE4 _ _
  rw[e]
  exact (norm_mul_le _ _).trans (aE8 (aEg _) (jG θ N))
 refine uC (W:=aK g) (H:=Lp ℝ 2 g.aB)
  (T:=λN=>fvar g l (osc a θ N)) (aL g) (lapW g-l•aL g) R Q hR
  (K:=2*(‖smC a‖*(9+3*|l|))) (by positivity) (λN p q=>by
   refine (tI P g γ hγ l (osc a θ N) p q).trans ?_
   have:=hna N
   gcongr) w₂ λε hε=>?_
 let q:=‖(⟨bA g θ,bI g θ⟩:C(M,ℝ))‖
 let S:=q+‖smC a‖*‖symb g l θ w₂‖+1
 have hS:0< S:=by positivity
 obtain ⟨β,hβ⟩:=(lC g).exists_dist_lt
  ((1/2:ℝ)•aS g.aB b (symb g l θ w₁)) (ε:=ε/(2*S)) (by positivity)
 rw[aCh] at hβ
 obtain ⟨C,hC,hd⟩:=wR P g γ hγ l a β θ b hab w₁
 obtain ⟨C₂,hC₂,h₂⟩:=qW g β θ
 refine ⟨λN=>(N^2)⁻¹•toW g (osc β θ N),_,?_,?_,
  wB P g γ hγ l a β θ b hab w₂,?_⟩
 ·rw[←mul_sub,←aD5,←map_sub,aBl]
  have h1:‖aS g.aB (smC a) (cL2 g.aB (smC β)-(1/2:ℝ)•aS g.aB b (symb g l θ w₁))‖≤ ‖smC a‖*(ε/(2*S)):=by
   refine (aS g.aB _).le_of_opNorm_le_of_le (gM _ _) ?_
   rw[norm_sub_rev]
   exact hβ.le
  have h2:=aBo (aS g.aB (smC a) (cL2 g.aB (smC β)-(1/2:ℝ)•aS g.aB b (symb g l θ w₁))) (symb g l θ w₂)
  have h3:|(-(1/4):ℝ)|≤ 1:=by norm_num [abs_le]
  calc
   _≤ 1*(‖smC a‖*(ε/(2*S))*‖symb g l θ w₂‖):=
     aE5 h3 (h2.trans (aE7 h1 (aEg _))) (aBm _)
      aFd
   _=(‖smC a‖*‖symb g l θ w₂‖)*(ε/(2*S)):=by ring
   _≤ S*(ε/(2*S)):=by
     refine aE7 ?_ (by positivity)
     have:0≤ q:=aEg _
     simp only[S]
     linarith
   _=ε/2:=by field_simp
   _≤ ε:=by linarith
 ·filter_upwards[aCn (1:ℝ),(gZ C).eventually (aCx (aCy hε))] with N hN hN2
  refine (hd N hN).trans ?_
  have h1:q*‖(1/2:ℝ)•aS g.aB b (symb g l θ w₁)-cL2 g.aB (smC β)‖ ≤
    ε/2:=by
   calc
    _≤ S*(ε/(2*S)):=by
      refine aE5 ?_ hβ.le (aEg _) hS.le
      have:0≤ ‖smC a‖*‖symb g l θ w₂‖:=by positivity
      simp only[S]
      linarith
    _=ε/2:=by field_simp
  exact (aBr hN2 h1).trans (by linarith)
 ·choose c hc using hc
  have h1:=lD P g γ hγ l a θ b hab w₂ w₂
  have h2 (N:ℝ):⟪fvar g l (osc a θ N) w₂,aL g w₂⟫_ℝ=c (osc a θ N):=by rw[hc _ _ _ hw₂ hw₂,hn,mul_one]
  simp only[h2] at h1
  let B:=‖aL g‖*(‖Q‖*(C₂+(C₂+q*‖cL2 g.aB (smC β)‖)))*‖aL g w₂‖
  have h3:=h1.norm.mul_const B
  rw[aEj,zero_mul] at h3
  refine aF1 ?_ h3
  filter_upwards[aCn (1:ℝ)] with N hN
  rw[hc _ _ _ (hQ _) hw₂,aEf]
  refine aE6 ((norm_inner_le_norm _ _).trans (aE7 ?_ (aEg _))) (aEg _)
  refine (aL g).le_of_opNorm_le_of_le aDw (Q.le_of_opNorm_le_of_le aDw ?_)
  obtain ⟨h4,h5⟩:=h₂ N hN
  have h6:C₂/N≤ C₂:=div_le_self hC₂ hN
  have h7:‖aS g.aB (qcos g θ N) (cL2 g.aB (smC β))‖ ≤
    q*‖cL2 g.aB (smC β)‖:=
   (aS g.aB _).le_of_opNorm_le ((gM g.aB _).trans (pI g θ N)) _
  have h8:‖(N^2)⁻¹•lapW g (toW g (osc β θ N))‖≤ C₂+q*‖cL2 g.aB (smC β)‖:=by
   have:=norm_le_norm_add_norm_sub' ((N^2)⁻¹•lapW g (toW g (osc β θ N)))
    (aS g.aB (qcos g θ N) (cL2 g.aB (smC β)))
   linarith
  have h9:0≤ q*‖cL2 g.aB (smC β)‖:=by positivity
  change max ‖(N^2)⁻¹•aL g (toW g (osc β θ N))‖
   ‖(N^2)⁻¹•lapW g (toW g (osc β θ N))‖≤ _
  exact max_le (by linarith) (by linarith)
end Line
def trL(H:RMat n):RMat n →L[ℝ] ℝ:=
 aHx ((Matrix.traceLinearMap (Fin n×Fin 2) ℝ ℝ).comp (LinearMap.mulRight ℝ H))
lemma lL{Y:Type*}[aBb Y][aBc ℝ Y](g:Ku n M)[aB1 g.aB](P:Cutoffs n M){T:ℝ→ aC n M →ₗ[ℝ] C(M,ℝ)}{U:Set (ℝ×Y)}(hU:aB3 U){Ψ:ℝ×Y→ RMat n}(hΨ:aAg ℝ 1 Ψ U)(y:M→ aA n→ Y)(hy:∀ c,aAj (y c) (aBy (aA n) c).target)(hyU:∀ c,∀ z∈(aBy (aA n) c).target,((0:ℝ),y c z)∈U)(hTc:∀ᶠ t in 𝓝 (0:ℝ),∀ v,∀ c,∀ x∈(aBy (aA n) c).source,T t v x=(Ψ (t,y c (aBy (aA n) c x))*aH (v.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)).trace):∃ T':aC n M →ₗ[ℝ] C(M,ℝ),(∀ v x,aAu (λt=>T t v x) (T' v x) 0)∧(∀ ε > 0,∀ᶠ t in 𝓝 (0:ℝ),dF P (T t-T 0-t•T') (ε*|t|))∧(∃ K:ℝ,0≤ K∧dF P T' K)∧aAu (λt=>opW g (T t)) (opW g T') 0:=by
 let D:Y→ RMat n:=λp=>aCp ℝ Ψ (0,p) (1,0)
 have hF:aAj (λp=>aCp ℝ Ψ p (1,0)) U:=
  (hΨ.continuousOn_fderiv_of_isOpen hU aDw).clm_apply aC8
 have hDc (c:M):aAj (λz=>D (y c z)) (aBy (aA n) c).target:=
  hF.comp (continuousOn_const.prodMk (hy c)) (hyU c)
 have h0c (c:M):aAj (λz=>Ψ (0,y c z)) (aBy (aA n) c).target:=
  hΨ.continuousOn.comp (continuousOn_const.prodMk (hy c)) (hyU c)
 have hd (c:M) (z) (hz:z∈(aBy (aA n) c).target) :
   aAu (λt=>Ψ (t,y c z)) (D (y c z)) 0:=
  ((hΨ.contDiffAt (hU.mem_nhds (hyU c z hz))).differentiableAt aEk).hasFDerivAt.comp_hasDerivAt (0:ℝ)
   ((aD0 (0:ℝ)).prodMk (aCz (0:ℝ) (y c z)))
 have hpt (v:aC n M) (c x:M)
   (hx:x∈(aBy (aA n) c).source):aAu (λt=>T t v x)
    ((D (y c (aBy (aA n) c x))*aH (v.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)).trace) 0:=by
  have h1:=(trL (aH (v.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x))).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (hd c _ ((aBy (aA n) c).map_source hx))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards[hTc] with t ht using ht v c x hx
 have hcont (v:aC n M) :
   aAh λx=>aCf (λt=>T t v x) 0:=by
  rw[aCc]
  intro c
  let e:=aBy (aA n) c
  have hc:c∈e.source:=aE0 (aA n) c
  have h1:aAj (λz=>(D (y c z)*aH (v.1∘ e.symm) z).trace) e.target:=
   (continuous_id.matrix_trace).comp_continuousOn ((hDc c).mul (bN v.2 c))
  have h2:aAi (λx=>(D (y c (e x))*aH (v.1∘ e.symm) (e x)).trace) c:=
   aFp (g:=λz=>(D (y c z)*aH (v.1∘ e.symm) z).trace) (f:=e)
    (h1.continuousAt (e.open_target.mem_nhds (e.map_source hc))) (e.continuousAt hc)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards[e.open_source.mem_nhds hc] with x hx using (hpt v c x hx).deriv
 have hdx (v:aC n M) (x:M) :
   aAu (λt=>T t v x) (aCf (λt=>T t v x) 0) 0:=
  (hpt v x x (aE0 (aA n) x)).differentiableAt.hasDerivAt
 let T':aC n M →ₗ[ℝ] C(M,ℝ):=
  {toFun:=λv=>⟨λx=>aCf (λt=>T t v x) 0,hcont v⟩
   map_add':=λu v=>aG7 λx=>by
    refine HasDerivAt.deriv ?_
    refine ((hdx u x).add (hdx v x)).congr_of_eventuallyEq (aGj λt=>?_)
    change T t (u+v) x=T t u x+T t v x
    rw[map_add,ContinuousMap.add_apply]
   map_smul':=λa v=>aG7 λx=>by
    refine HasDerivAt.deriv ?_
    refine ((hdx v x).const_mul a).congr_of_eventuallyEq (aGj λt=>?_)
    change T t (a•v) x=a*T t v x
    rw[map_smul,aGa,aEv] }
 obtain ⟨V,hV0,hV⟩:=dR P (B:=λc z=>D (y c z)) hDc
 obtain ⟨V₀,hV₀0,hV₀⟩:=dR P (B:=λc z=>Ψ (0,y c z)) h0c
 obtain ⟨N,hN⟩:∃ N:ℝ,N=(aH5 (Fin n×Fin 2):ℝ)^2:=⟨_,rfl⟩
 have hN0:0≤ N:=hN ▸ aEz _
 have hun (ε:ℝ) (hε:0< ε):∀ᶠ t in 𝓝 (0:ℝ),∀ c∈P.S,∀ x∈aF9 (P.χ c),
   ‖Ψ (t,y c (aBy (aA n) c x))-Ψ (0,y c (aBy (aA n) c x)) -
    t•D (y c (aBy (aA n) c x))‖≤ ε*|t| := by
  refine (aGl P.S).2 λc _=>?_
  have hm:MapsTo (aBy (aA n) c) (aF9 (P.χ c))
    (aBy (aA n) c).target:=
   λx hx=>(aBy (aA n) c).map_source (P.supp c hx)
  have hK:=(aDl (P.χ c)).isCompact.image_of_continuousOn
   ((hy c).comp ((aBy (aA n) c).continuousOn.mono (P.supp c)) hm)
  filter_upwards[rR hU hΨ hK (by
   rintro _ ⟨x,hx,rfl⟩
   exact hyU c _ (hm hx)) hε] with t ht x hx
  exact ht _ (mem_image_of_mem (λx=>y c (aBy (aA n) c x)) hx)
 have hE (ε:ℝ) (hε:0< ε) :
   ∀ᶠ t in 𝓝 (0:ℝ),dF P (T t-T 0-t•T') (ε*|t|):=by
  have hδ:0< ε/(N+1):=by positivity
  filter_upwards[hun _ hδ,hTc] with t ht hGt
  have h0:=hTc.self_of_nhds
  have hb:=dQ P (T:=T t-T 0-t•T')
   (B:=λc z=>Ψ (t,y c z)-Ψ (0,y c z)-t•D (y c z)) (λv c _ x hx=>by
    have e1:(T t-T 0-t•T') v x=T t v x-T 0 v x-t*T' v x:=rfl
    have e2:T' v x=_:=(hpt v c x (P.supp c hx)).deriv
    rw[e1,hGt v c x (P.supp c hx),h0 v c x (P.supp c hx),e2]
    exact uM _ _ _ _ _) ht
  refine hb.mono ?_
  rw[←hN]
  have h4:N/(N+1)≤ 1:=by
   rw[aCk (by positivity)]
   linarith
  calc
   N*(ε/(N+1)*|t|)=N/(N+1)*(ε*|t|):=by ring
   _≤ 1*(ε*|t|):=aE7 h4 (by positivity)
   _=_:=one_mul _
 have hb':dF P T' (N*V):=by
  rw[hN]
  exact dQ P (B:=λc z=>D (y c z))
   (λv c _ x hx=>(hpt v c x (P.supp c hx)).deriv) hV
 refine ⟨T',hdx,λε hε=>hE ε hε,⟨_,aEa hN0 hV0,hb'⟩,?_⟩
 refine qJ g P (T:=T) (T':=T') (K:=λt=>N*(V₀+|t| * V+1*|t|)) ?_
  (K':=N*V) (aEa hN0 hV0) ?_ λε hε=>hE ε hε
 ·filter_upwards[hun 1 aEl,hTc] with t ht hGt
  refine ⟨?_,by positivity⟩
  rw[hN]
  refine dQ P (B:=λc z=>Ψ (t,y c z))
   (λv c _ x hx=>hGt v c x (P.supp c hx)) λc hc x hx=>?_
  have e:Ψ (t,y c (aBy (aA n) c x))=(Ψ (t,y c (aBy (aA n) c x))-Ψ (0,y c (aBy (aA n) c x))-t•D (y c (aBy (aA n) c x))) +
    (Ψ (0,y c (aBy (aA n) c x))+t•D (y c (aBy (aA n) c x))):=by
   abel
  have h1:‖t•D (y c (aBy (aA n) c x))‖≤ |t| * V:=by
   rw[aEh,aJp]
   exact aE6 (hV c hc x hx) (aBm t)
  change ‖Ψ (t,y c (aBy (aA n) c x))‖≤ _
  rw[e]
  have h2:=ht c hc x hx
  have h3:=hV₀ c hc x hx
  refine (aEd _ _).trans ?_
  have h4:=aEd (Ψ (0,y c (aBy (aA n) c x)))
   (t•D (y c (aBy (aA n) c x)))
  linarith
 ·exact hb'
lemma kN(P:Cutoffs n M){T:ℝ→ aC n M →ₗ[ℝ] C(M,ℝ)}{T':aC n M →ₗ[ℝ] C(M,ℝ)}(h:∀ ε > 0,∀ᶠ t in 𝓝 (0:ℝ),dF P (T t-T 0-t•T') (ε*|t|))(v:aC n M):aAu (λt=>T t v) (T' v) 0:=by
 obtain ⟨V,hV0,hV⟩:=dR P (B:=λc z =>
  aH (v.1∘ (aBy (aA n) c).symm) z) λc=>bN v.2 c
 refine jQ hV0 λε hε=>?_
 filter_upwards[h ε hε] with t ht
 refine (aG9 _ (by positivity)).2 λx=>?_
 obtain ⟨c,hc,hx⟩:=P.cover x
 have h1:=ht v c hc x hx
 have h2:‖aY (v.1∘ (aBy (aA n) c).symm)
   (aBy (aA n) c x)‖≤ V:=by
  rw[←cJ]
  refine (pi_norm_le_iff_of_nonneg hV0).2 λij=>?_
  exact (aIh (aH (v.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)) (i:=ij.2) (j:=ij.1)).trans
    (hV c hc x hx)
 refine le_trans h1 ?_
 rw[aE4 V]
 exact aE6 h2 (by positivity)
section Mat
variable {E:Type*}[aBb E][aBc ℝ E]
lemma mK{f k:E→ RMat n}{x:E}(hf:aAf ℝ 1 f x)(hk:aAf ℝ 1 k x):aAf ℝ 1 (λy=>f y*k y) x:=by
 refine contDiffAt_pi.2 λi=>contDiffAt_pi.2 λj=>?_
 change aAf ℝ 1 (λy=>∑ l,f y i l*k y l j) x
 exact aFm λl _=>(contDiffAt_pi.1 (contDiffAt_pi.1 hf i) l).mul
  (contDiffAt_pi.1 (contDiffAt_pi.1 hk l) j)
lemma tJ{f:E→ RMat n}{x:E}(hf:aAf ℝ 1 f x):aAf ℝ 1 (λy=>(f y).trace) x:=by
 change aAf ℝ 1 (λy=>∑ l,f y l l) x
 exact aFm λl _=>contDiffAt_pi.1 (contDiffAt_pi.1 hf l) l
lemma lM{f k:E→ RMat n}{x:E}(hf:aAf ℝ 1 f x)(hk:aAf ℝ 1 k x)(hd:(f x).det≠0):aAf ℝ 1 (λy=>bX (f y) (k y)) x:=by
 have hi:aAf ℝ 1 (λy=>(f y)⁻¹) x:=bK hf hd
 exact ((contDiffAt_const.mul (tJ (mK hi hk))).smul hi).add
  ((mK (mK hi hk) hi).const_smul (1/2:ℝ))
end Mat
def cS(g g':Ku n M)(χ:aC n M) :
  aC n M →ₗ[ℝ] C(M,ℝ) where
 toFun v:=fT g g'*bC g' χ v
 map_add' u v:=by rw[map_add,mul_add]
 map_smul' a v:=by
  rw[map_smul,mul_smul_comm]
  rfl
def nR(q:ℝ×(RMat n×RMat n×RMat n)):RMat n:=
 (√(q.2.1+q.1•q.2.2.1).det/√q.2.1.det)•bX (q.2.1+q.1•q.2.2.1) q.2.2.2
def xP(n:ℕ):Set (ℝ×(RMat n×RMat n×RMat n)):=
 {q | 0< q.2.1.det∧0< (q.2.1+q.1•q.2.2.1).det}
lemma gS:aB3 (xP n)∧aAg ℝ 1 (nR (n:=n)) (xP n):=by
 have hc1:aAe ℝ 1 λq:ℝ×(RMat n×RMat n×RMat n)=>q.2.1:=by fun_prop
 have hc2:aAe ℝ 1 λq:ℝ×(RMat n×RMat n×RMat n)=>q.2.1+q.1•q.2.2.1:=by fun_prop
 have hc3:aAe ℝ 1 λq:ℝ×(RMat n×RMat n×RMat n)=>q.2.2.2:=by fun_prop
 have hd1:aAe ℝ 1 λq:ℝ×(RMat n×RMat n×RMat n)=>q.2.1.det:=
  contDiff_iff_contDiffAt.2 λq=>aW hc1.contDiffAt
 have hd2:aAe ℝ 1 λq:ℝ×(RMat n×RMat n×RMat n)=>(q.2.1+q.1•q.2.2.1).det:=
  contDiff_iff_contDiffAt.2 λq=>aW hc2.contDiffAt
 refine ⟨(aDm aCa hd1.continuous).inter (aDm aCa hd2.continuous),λq hq=>?_⟩
 have e1:=(hd1.contDiffAt (x:=q)).sqrt hq.1.ne'
 have e2:=(hd2.contDiffAt (x:=q)).sqrt hq.2.ne'
 exact ((e2.div e1 (Real.sqrt_pos.2 hq.1).ne').smul (lM hc2.contDiffAt hc3.contDiffAt hq.2.ne')).contDiffWithinAt
lemma mP(g:Ku n M)[aB1 g.aB](P:Cutoffs n M)(η χ:aC n M)(G:ℝ→ Ku n M)(hG:∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((G t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z)):∃ T':aC n M →ₗ[ℝ] C(M,ℝ),(∀ v,aAu (λt=>cS g (G t) χ v) (T' v) 0)∧(∀ v,opW g T' (toW g v)=cL2 g.aB (T' v))∧aAu (λt=>opW g (cS g (G t) χ)) (opW g T') 0:=by
 have hp (c:M) (z) (hz:z∈(aBy (aA n) c).target) :
   0< (aE (g.metric c z)).det:=
  (aN (g.symmetric c z hz) (g.positive c z hz)).det_pos
 obtain ⟨T',h1,h2,⟨K,hK,hb⟩,h3⟩:=lL g P (T:=λt=>cS g (G t) χ)
  gS.1 gS.2 (λc z=>(aE (g.metric c z),
   (1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z,
   (1/2:ℝ)•aH (χ.1∘ (aBy (aA n) c).symm) z))
  (λc=>(cT g c).prodMk
   (((bN η.2 c).const_smul (1/2:ℝ)).prodMk ((bN χ.2 c).const_smul (1/2:ℝ))))
  (λc z hz=>⟨hp c z hz,by
   change 0< (aE (g.metric c z)+(0:ℝ)•_).det
   rw[aFf,aBu]
   exact hp c z hz⟩) (by
   filter_upwards[hG] with t ht v c x hx
   have hz:=(aBy (aA n) c).map_source hx
   change dens g (G t) x*bC (G t) χ v x=_
   rw[dC (G t) χ v c x hx,eE g (G t) c x hx,ht c _ hz,nR,aIl,aIq,aEv])
 obtain ⟨C,-,hop⟩:=gE g P
 exact ⟨T',λv=>kN P h2 v,(hop _ K hK hb).1,h3⟩
lemma wS(g:Ku n M)[aB1 g.aB](G:ℝ→ Ku n M)[∀ t,aB1 (G t).aB](χ p q:aC n M)(hmove:∀ᶠ t in 𝓝 (0:ℝ),∫ x,bM (G t) χ.1 p.1 x*q.1 x ∂(G t).aB=∫ x,χ.1 x*bM (G t) p.1 q.1 x ∂(G t).aB){A B:C(M,ℝ)}(hA:aAu (λt=>cS g (G t) χ p) A 0)(hB:aAu (λt=>cS g (G t) p q) B 0):∫ x,A x*q.1 x ∂g.aB=∫ x,χ.1 x*B x ∂g.aB:=by
 have h1:=((cL2 g.aB).hasFDerivAt.comp_hasDerivAt (0:ℝ) hA).inner ℝ
  (aCz (0:ℝ) (cL2 g.aB (smC q)))
 have h2:=(aCz (0:ℝ) (cL2 g.aB (smC χ))).inner ℝ
  ((cL2 g.aB).hasFDerivAt.comp_hasDerivAt (0:ℝ) hB)
 rw[aD8,aFc] at h1
 rw[aD7,aBu] at h2
 have h3:=h1.unique (h2.congr_of_eventuallyEq (by
  filter_upwards[hmove] with t ht
  have c1:aAh λx=>bM (G t) χ.1 p.1 x*q.1 x:=
   (bC (G t) χ p).continuous.mul q.2.continuous
  have c2:aAh λx=>χ.1 x*bM (G t) p.1 q.1 x:=
   χ.2.continuous.mul (bC (G t) p q).continuous
  rw[jY g (G t) c1,jY g (G t) c2] at ht
  refine (dT g.aB (cS g (G t) χ p) (smC q)).trans (aGi ?_ (dT g.aB (smC χ) (cS g (G t) p q)).symm)
  refine (aDa (aGj λx=>?_)).trans
   (ht.trans (aDa (aGj λx=>?_)))
  ·change dens g (G t) x*bM (G t) χ.1 p.1 x*q.1 x=_
   ring
  ·change dens g (G t) x*(χ.1 x*bM (G t) p.1 q.1 x) =
    χ.1 x*(dens g (G t) x*bM (G t) p.1 q.1 x)
   ring))
 exact (dT g.aB A (smC q)).symm.trans (h3.trans (dT g.aB (smC χ) B))
lemma nS:aB3 {q:ℝ×(RMat n×RMat n) | 0< q.2.1.det∧0< (q.2.1+q.1•q.2.2).det}∧aAg ℝ 1 (λq:ℝ×(RMat n×RMat n)=>eM q.2.1 (q.2.1+q.1•q.2.2)) {q | 0< q.2.1.det∧0< (q.2.1+q.1•q.2.2).det}:=by
 have hc1:aAe ℝ 1 λq:ℝ×(RMat n×RMat n)=>q.2.1:=by fun_prop
 have hc2:aAe ℝ 1 λq:ℝ×(RMat n×RMat n)=>q.2.1+q.1•q.2.2:=by fun_prop
 have hd1:aAe ℝ 1 λq:ℝ×(RMat n×RMat n)=>q.2.1.det:=
  contDiff_iff_contDiffAt.2 λq=>aW hc1.contDiffAt
 have hd2:aAe ℝ 1 λq:ℝ×(RMat n×RMat n)=>(q.2.1+q.1•q.2.2).det:=
  contDiff_iff_contDiffAt.2 λq=>aW hc2.contDiffAt
 refine ⟨(aDm aCa hd1.continuous).inter (aDm aCa hd2.continuous),λq hq=>?_⟩
 have e1:=(hd1.contDiffAt (x:=q)).sqrt hq.1.ne'
 have e2:=(hd2.contDiffAt (x:=q)).sqrt hq.2.ne'
 exact (((e2.div e1 (Real.sqrt_pos.2 hq.1).ne').neg.div_const 2).smul (bK hc2.contDiffAt hq.2.ne')).contDiffWithinAt
lemma tK(g:Ku n M)[aB1 g.aB](P:Cutoffs n M)(η χ:aC n M)(G:ℝ→ Ku n M)(hG:∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((G t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z)):aAu (λt=>dP g (G t) χ) (bC g η χ) 0:=by
 have hp (c:M) (z) (hz:z∈(aBy (aA n) c).target) :
   0< (aE (g.metric c z)).det:=
  (aN (g.symmetric c z hz) (g.positive c z hz)).det_pos
 have hc:∀ᶠ t in 𝓝 (0:ℝ),∀ v:aC n M,∀ c,
   ∀ x∈(aBy (aA n) c).source,dP g (G t) v x =
    (eM (aE (g.metric c (aBy (aA n) c x))) (aE (g.metric c (aBy (aA n) c x))+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)))*aH (v.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)).trace:=by
  filter_upwards[hG] with t ht v c x hx
  rw[iX g (G t) v c x hx,ht c _ ((aBy (aA n) c).map_source hx)]
 obtain ⟨T',h1,h2,-,-⟩:=lL g P (T:=λt=>dP g (G t))
  nS.1 nS.2 (λc z=>(aE (g.metric c z),
   (1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z))
  (λc=>(cT g c).prodMk
   ((bN η.2 c).const_smul (1/2:ℝ)))
  (λc z hz=>⟨hp c z hz,by
   change 0< (aE (g.metric c z)+(0:ℝ)•_).det
   rw[aFf,aBu]
   exact hp c z hz⟩) hc
 have e:T' χ=bC g η χ:=aG7 λx=>by
  have hx:=aE0 (aA n) x
  refine (h1 χ x).unique ?_
  rw[dC g η χ x x hx]
  have h4:=(trL (aH (χ.1∘ (aBy (aA n) x).symm) (aBy (aA n) x x))).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (nJ (aE (g.metric x (aBy (aA n) x x))) ((1/2:ℝ)•aH (η.1∘ (aBy (aA n) x).symm) (aBy (aA n) x x)) (hp x _ ((aBy (aA n) x).map_source hx)))
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards[hc] with t ht using ht χ x x hx
 rw[←e]
 exact kN P h2 χ
lemma uE(L:RMat n →ₗ[ℝ] ℝ):∃ B:RMat n,∀ H,L H=(B*H).trace:=by
 refine ⟨λi j=>L (Matrix.single j i 1),λH=>?_⟩
 have h:H=∑ j,∑ i,H j i•Matrix.single j i (1:ℝ):=by
  simp only[Matrix.smul_single,aEv,mul_one]
  exact Matrix.matrix_eq_sum_single H
 conv_lhs=>rw[h]
 simp only[aDy,map_smul,aEv,aIn,aI6,aIa]
 rw[aGv]
 exact aGw rfl λi _=>aGw rfl λj _=>aE4 _ _
lemma sR(g:Ku n M)(γ:aC n M→ℝ→ Ku n M)(hγ:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((γ η t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z))(p q:aC n M)(S:aC n M→ M→ℝ)(hS:∀ η x,aAu (λt=>cS g (γ η t) p q x) (S η x) 0):fM S:=by
 intro x
 have hx:=aE0 (aA n) x
 have hz:=(aBy (aA n) x).map_source hx
 let z:=aBy (aA n) x x
 let A:=aE (g.metric x z)
 have hA:0< A.det:=(aN (g.symmetric x z hz) (g.positive x z hz)).det_pos
 let Kp:=(1/2:ℝ)•aH (p.1∘ (aBy (aA n) x).symm) z
 let Hq:=aH (q.1∘ (aBy (aA n) x).symm) z
 let F:RMat n→ RMat n:=λY=>(√Y.det/√A.det)•bX Y Kp
 have hF:aAm ℝ F A:=by
  have e1:=(aW (r:=1) (contDiffAt_id (x:=A))).sqrt hA.ne'
  exact ((e1.div_const √A.det).smul (lM contDiffAt_id aC2 hA.ne')).differentiableAt aEk
 let L:RMat n →ₗ[ℝ] ℝ:=((trL Hq).comp (aCp ℝ F A)).toLinearMap
 obtain ⟨B,hB⟩:=uE L
 refine ⟨(1/2:ℝ)•B,λη=>(hS η x).unique ?_⟩
 let K:=(1/2:ℝ)•aH (η.1∘ (aBy (aA n) x).symm) z
 have h1:aAu (λt:ℝ=>A+t•K) K 0:=
  (((aD0 (0:ℝ)).smul_const K).const_add A).congr_deriv (aEm ℝ K)
 have h0:A+(0:ℝ)•K=A:=by rw[aFf,aBu]
 have h2:aAu (λt:ℝ=>F (A+t•K)) (aCp ℝ F A K) 0:=by
  have h3:aAv F (aCp ℝ F A) (A+(0:ℝ)•K):=by
   rw[h0]
   exact hF.hasFDerivAt
  exact h3.comp_hasDerivAt (0:ℝ) h1
 have h4:=(trL Hq).hasFDerivAt.comp_hasDerivAt (0:ℝ) h2
 have h5:trL Hq (aCp ℝ F A K)=(((1/2:ℝ)•B)*aH (η.1∘ (aBy (aA n) x).symm) z).trace:=by
  have h6:trL Hq (aCp ℝ F A K)=(B*K).trace:=hB K
  rw[h6,aIl,aIf]
 have h7:=h4.congr_deriv h5
 refine h7.congr_of_eventuallyEq ?_
 filter_upwards[hγ η] with t ht
 change dens g (γ η t) x*bC (γ η t) p q x=(F (A+t•K)*Hq).trace
 rw[dC (γ η t) p q x x hx,eE g (γ η t) x x hx,ht x _ hz,aIl,aIq,aEv]
lemma oN(P:Cutoffs n M)(g g':Ku n M)[aB1 g.aB][aB1 g'.aB](v:aK g):dO g g' (dO g' g v)=v:=by
 have h:(dO g g').comp (dO g' g)=aFy ℝ (aK g):=
  dJ g λu=>by
   change dO g g' (dO g' g (toW g u))=toW g u
   rw[kF P,kF P]
 exact aC0 (λT:aK g →L[ℝ] aK g=>T v) h
lemma oO{f:aA n→ℝ}{s:Set (aA n)}(hs:aB3 s)(hf:aAg ℝ ∞ f s){z:aA n}(hz:z∈s):aAf ℝ ∞ (λx=>aH f x) z:=by
 have h0:aAf ℝ ∞ f z:=hf.contDiffAt (hs.mem_nhds hz)
 have h1:aAf ℝ ∞ (aCp ℝ f) z:=h0.fderiv_right (by simp)
 have h2:aAf ℝ ∞ (aCp ℝ (aCp ℝ f)) z:=h1.fderiv_right (by simp)
 have h4:aAf ℝ ∞ (λx=>aE (aV f x)) z:=
  contDiffAt_pi.2 λi=>contDiffAt_pi.2 λj=>by
   change aAf ℝ ∞ (λx=>hermitianize (aCp ℝ (aCp ℝ f) x)
    (aD n i) (aD n j)) z
   simp only[cD]
   exact ((h2.clm_apply aC2).clm_apply aC2).add
    ((h2.clm_apply aC2).clm_apply aC2)
 refine h4.congr_of_eventuallyEq ?_
 filter_upwards[hs.mem_nhds hz] with x hx
 exact (bE (hf.contDiffAt (hs.mem_nhds hx))).symm
lemma rO(g:Ku n M)(u:aC n M):aT (n:=n) (aJ g u.1):=by
 intro c z hz
 have ho:=(aBy (aA n) c).open_target
 have hm:aAf ℝ ∞ (λx=>aE (g.metric c x)) z:=
  contDiffAt_pi.2 λi=>contDiffAt_pi.2 λj =>
   (((g.smooth c).contDiffAt (ho.mem_nhds hz)).clm_apply aC2).clm_apply
    aC2
 have hd:=(aN (g.symmetric c z hz) (g.positive c z hz)).det_pos
 have h1:=iI (bK hm hd.ne')
  (oO ho (u.2 c) hz)
 have h2:aAf ℝ ∞ (λx=>((aE (g.metric c x))⁻¹ *
   aH (u.1∘ (aBy (aA n) c).symm) x).trace) z:=by
  simp only[aIn,aI6]
  exact aFm λi _=>bJ h1 i i
 refine ContDiffAt.contDiffWithinAt ?_
 refine (h2.neg.div_const 2).congr_of_eventuallyEq ?_
 filter_upwards[ho.mem_nhds hz] with x hx
 have h3:=cM g u.2 c _ ((aBy (aA n) c).map_target hx)
 rw[(aBy (aA n) c).right_inv hx] at h3
 exact h3
def iN(g:Ku n M)(θ:aC n M):aC n M:=
 let L:=λv:aC n M =>
  (⟨aJ g v.1,rO g v⟩:aC n M)
 mulS θ (L θ)-(1/2:ℝ)•L (mulS θ θ)
lemma mY(g:Ku n M)(θ:aC n M)(x:M):(iN g θ).1 x=bA g θ x:=by
 change θ.1 x*aJ g θ.1 x-(1/2:ℝ)*aJ g (mulS θ θ).1 x=_
 simp only[bA,bG]
 ring
end OMA.aG
end
section
namespace OMA.aG
variable {W H:Type*}[aBb W][aBc ℝ W][aBb H][aBc ℝ H]
lemma tL{A:ℝ→ W →L[ℝ] H}{A' L J:W →L[ℝ] H}{β:ℝ→ H →L[ℝ] H}{β':H →L[ℝ] H}{l:ℝ→ℝ}{l':ℝ}{w:ℝ→ W}{w':W}(hA:aAu A A' 0)(hβ:aAu β β' 0)(hA0:A 0=L)(hβ0:β 0=aFy ℝ H)(hl:aAu l l' 0)(hw:aAu w w' 0)(h:∀ᶠ t in 𝓝 (0:ℝ),A t (w t)=l t•β t (J (w t)))(R:H →L[ℝ] W)(Q:W →L[ℝ] W)(hR:∀ v,R ((L-l 0•J) v)=v-Q v):w'=R (-(A' (w 0)-l 0•β' (J (w 0))))+l'•R (J (w 0))+Q w':=by
 have h1:aAu (λt=>A t (w t)) (A' (w 0)+A 0 w') 0:=hA.clm_apply hw
 have h2:aAu (λt=>J (w t)) (J w') 0:=J.hasFDerivAt.comp_hasDerivAt (0:ℝ) hw
 have h3:=hl.smul (hβ.clm_apply h2)
 have h4:=h1.unique (h3.congr_of_eventuallyEq h)
 rw[hA0,hβ0] at h4
 simp only[ContinuousLinearMap.id_apply,smul_add] at h4
 have h5:(L-l 0•J) w'=-(A' (w 0)-l 0•β' (J (w 0)))+l'•J (w 0):=by
  change L w'-l 0•J w'=_
  have h6:L w'=l 0•β' (J (w 0))+l 0•J w'+l'•J (w 0)-A' (w 0):=by
   rw[←h4]
   abel
  rw[h6]
  abel
 have h7:=hR w'
 rw[h5,map_add,map_smul] at h7
 rw[h7]
 abel
end OMA.aG
end
section
namespace OMA.aG
lemma mD{W H K:Type*}[aBb W][aBc ℝ W][aBb H][aBc ℝ H][aBb K][aBc ℝ K]{β:ℝ→ H →L[ℝ] K}{β':H →L[ℝ] K}(J:W →L[ℝ] H)(hβ:aAu β β' 0):aAu (λt=>(β t).comp J) (β'.comp J) 0:=
 ((aFu ℝ W H K).flip J).hasFDerivAt.comp_hasDerivAt (0:ℝ) hβ
lemma oP{W H K:Type*}[aBb W][aBc ℝ W][aBb H][aBc ℝ H][aBb K][aBc ℝ K]{X:ℝ→ W →L[ℝ] K}{X':W →L[ℝ] K}{β:ℝ→ H →L[ℝ] K}{β':H →L[ℝ] K}(J:W →L[ℝ] H){l:ℝ→ℝ}{l':ℝ}(hX:aAu X X' 0)(hβ:aAu β β' 0)(hl:aAu l l' 0):aAu (λt=>X t+(l t/2)•(β t).comp J) (X'+((l 0/2)•β'.comp J+(l'/2)•(β 0).comp J)) 0:=
 hX.add ((hl.div_const 2).smul (mD J hβ))
variable {W H:Type*}[aBb W][aBc ℝ W][aBb H][aAw ℝ H]
def lE(J:W →L[ℝ] H)(X₀ X':W →L[ℝ] H)(β':H →L[ℝ] H)(Y:W→ W)(c₀:ℝ)(p q:W):ℝ:=
 ⟪X' p,J q⟫_ℝ+⟪X₀ (Y p),J q⟫_ℝ+⟪X₀ (Y q),J p⟫_ℝ -
  c₀*(⟪β' (J p),J q⟫_ℝ+⟪J (Y p),J q⟫_ℝ+⟪J p,J (Y q)⟫_ℝ)
lemma vE{A X:ℝ→ W →L[ℝ] H}{A' X' L J:W →L[ℝ] H}{β:ℝ→ H →L[ℝ] H}{β':H →L[ℝ] H}{l:ℝ→ℝ}{l':ℝ}(hA:aAu A A' 0)(hβ:aAu β β' 0)(hA0:A 0=L)(hβ0:β 0=aFy ℝ H)(hl:aAu l l' 0)(hX:aAu X X' 0)(hbr:∀ u,L u=l 0•J u→∃ (w:ℝ→ W) (w':W),w 0=u∧aAu w w' 0∧∀ᶠ t in 𝓝 (0:ℝ),A t (w t)=l t•β t (J (w t)))(hsc:∀ᶠ t in 𝓝 (0:ℝ),∃ c:ℝ,∀ p q,A t p=l t•β t (J p)→ A t q=l t•β t (J q)→⟪X t p,J q⟫_ℝ=c*⟪β t (J p),J q⟫_ℝ)(hs:∀ p q,⟪X 0 p,J q⟫_ℝ=⟪J p,X 0 q⟫_ℝ)(R:H →L[ℝ] W)(Q:W →L[ℝ] W)(hR:∀ v,R ((L-l 0•J) v)=v-Q v)(hQ:∀ v,L (Q v)=l 0•J (Q v)){c₀:ℝ}(hc₀:∀ p q,L p=l 0•J p→ L q=l 0•J q→⟪X 0 p,J q⟫_ℝ=c₀*⟪J p,J q⟫_ℝ){u v:W}(hu:L u=l 0•J u)(hv:L v=l 0•J v)(huu:⟪J u,J u⟫_ℝ=1)(hvv:⟪J v,J v⟫_ℝ=1)(huv:⟪J u,J v⟫_ℝ=0){Y:W→ W}(hY:∀ p,Y p=R (-(A' p-l 0•β' (J p)))+l'•R (J p)):lE J (X 0) X' β' Y c₀ u u=lE J (X 0) X' β' Y c₀ v v∧lE J (X 0) X' β' Y c₀ u v=0:=by
 obtain ⟨p,p',hp0,hp,hpe⟩:=hbr u hu
 obtain ⟨q,q',hq0,hq,hqe⟩:=hbr v hv
 obtain ⟨c,hc⟩:=hsc.choice
 have hB:=mD J hβ
 have b0 (x:W):((β 0).comp J) x=J x:=by rw[hβ0];rfl
 have hc0:c 0=c₀:=by
  have h1:=hc.self_of_nhds u u (by rw[hA0,hβ0];exact hu) (by rw[hA0,hβ0];exact hu)
  rw[hc₀ u u hu hu,hβ0] at h1
  change c₀*⟪J u,J u⟫_ℝ=c 0*⟪J u,J u⟫_ℝ at h1
  rw[huu,mul_one,mul_one] at h1
  exact h1.symm
 have dp:=tL hA hβ hA0 hβ0 hl hp hpe R Q hR
 have dq:=tL hA hβ hA0 hβ0 hl hq hqe R Q hR
 rw[hp0,←hY] at dp
 rw[hq0,←hY] at dq
 obtain ⟨k1,k2⟩:=pZ (X:=X) (B:=λt=>(β t).comp J) J hX hB hp hq (c:=c)
  (by filter_upwards[hc,hpe] with t h1 h2 using h1 _ _ h2 h2)
  (by filter_upwards[hc,hqe] with t h1 h2 using h1 _ _ h2 h2)
  (by filter_upwards[hc,hpe,hqe] with t h1 h2 h3 using h1 _ _ h2 h3)
  (by rw[b0,hp0,huu]) (by rw[b0,hq0,hvv]) (by rw[b0,hp0,hq0,huv])
 simp only[hc0,b0,hp0,hq0,aFv] at k1 k2
 have hX0 (x y:W):⟪X 0 x,J y⟫_ℝ=⟪X 0 y,J x⟫_ℝ:=(hs x y).trans (aEq _ _)
 have m1 (x:W) (hx:L x=l 0•J x):⟪X 0 p',J x⟫_ℝ =
   ⟪X 0 (Y u),J x⟫_ℝ+c₀*⟪J (Q p'),J x⟫_ℝ:=by
  conv_lhs=>rw[dp]
  rw[map_add,aD4,hc₀ _ _ (hQ p') hx]
 have m2 (x:W) (hx:L x=l 0•J x):⟪X 0 q',J x⟫_ℝ =
   ⟪X 0 (Y v),J x⟫_ℝ+c₀*⟪J (Q q'),J x⟫_ℝ:=by
  conv_lhs=>rw[dq]
  rw[map_add,aD4,hc₀ _ _ (hQ q') hx]
 have n1 (x:W):⟪J p',J x⟫_ℝ=⟪J (Y u),J x⟫_ℝ+⟪J (Q p'),J x⟫_ℝ:=by
  conv_lhs=>rw[dp]
  rw[map_add,aD4]
 have n2 (x:W):⟪J q',J x⟫_ℝ=⟪J (Y v),J x⟫_ℝ+⟪J (Q q'),J x⟫_ℝ:=by
  conv_lhs=>rw[dq]
  rw[map_add,aD4]
 rw[hX0 u p',hX0 v q',m1 u hu,m2 v hv,aEq (J p') (J u),aEq (J q') (J v),n1,n2] at k1
 rw[hX0 u q',m1 v hv,m2 u hu,aEq (J q') (J u),n1,n2] at k2
 have s1:=aEq (J (Y u)) (J u)
 have s2:=aEq (J (Y v)) (J v)
 have s3:=aEq (J (Y v)) (J u)
 unfold lE
 constructor
 ·linear_combination k1-c₀*s1+c₀*s2
 ·linear_combination k2-c₀*s3
end OMA.aG
end
section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def secX(g g':Ku n M)[aB1 g.aB](l:ℝ)(χ:aC n M):aK g →L[ℝ] Lp ℝ 2 g.aB:=
 opW g (cS g g' χ)+(l/2)•(aS g.aB (dP g g' χ)).comp (aL g)
lemma sS(P:Cutoffs n M)(g g':Ku n M)(χ:aC n M):∃ δ:ℝ,0≤ δ∧dF P (cS g g' χ) δ:=by
 obtain ⟨δ,hδ,h⟩:=gX P g' χ
 refine ⟨‖fT g g'‖*δ,by positivity,λv c hc x hx=>?_⟩
 change ‖fT g g' x*bC g' χ v x‖≤ _
 rw[aEf,mul_assoc]
 exact aE5 ((fT g g').norm_coe_le_norm x) (h v c hc x hx) (aEg _) (aEg _)
lemma yI(P:Cutoffs n M)(g g':Ku n M)[aB1 g.aB](l:ℝ)(χ v:aC n M):secX g g' l χ (toW g v)=cL2 g.aB (cS g g' χ v+(l/2)•(dP g g' χ*smC v)):=by
 obtain ⟨C,-,hop⟩:=gE g P
 obtain ⟨δ,hδ,hb⟩:=sS P g g' χ
 have e:=(hop _ δ hδ hb).1 v
 change opW g (cS g g' χ) (toW g v) +
  (l/2)•aS g.aB (dP g g' χ) (aL g (toW g v))=_
 rw[e,cC,bB,dS,map_add,map_smul]
lemma yJ(P:Cutoffs n M)(g g':Ku n M)[aB1 g.aB][aB1 g'.aB](l:ℝ)(χ:aC n M)(u v:aK g'):⟪secX g g' l χ (dO g g' u),aL g (dO g g' v)⟫_ℝ=⟪fvar g' l χ u,aL g' v⟫_ℝ:=by
 refine (bU g').induction_on₂ (p:=λu v=>⟪secX g g' l χ (dO g g' u),
  aL g (dO g g' v)⟫_ℝ=⟪fvar g' l χ u,aL g' v⟫_ℝ) ?_ (λa b=>?_) u v
 ·exact aDk
   (((secX g g' l χ).continuous.comp ((dO g g').continuous.comp aCb)).inner ((aL g).continuous.comp ((dO g g').continuous.comp aCe)))
   (((fvar g' l χ).continuous.comp aCb).inner ((aL g').continuous.comp aCe))
 ·rw[kF P,kF P,yI P,jA P,cC,cC,bB,bB,tF g g']
  refine aC0 (λf=>⟪cL2 g.aB f,cL2 g.aB (smC b)⟫_ℝ)
   (aG7 λx=>?_)
  change dens g g' x*bM g' χ.1 a.1 x+l/2*(dens g g' x*aJ g' χ.1 x*a.1 x) =
   dens g g' x*(bM g' χ.1 a.1 x-l*(-(1/2:ℝ)*aJ g' χ.1 x*a.1 x))
  ring
lemma wC(P:Cutoffs n M)(g g':Ku n M)[aB1 g.aB][aB1 g'.aB]{l:ℝ}{w:aK g}(h:opW g (dP g g') w=l•aS g.aB (fT g g') (aL g w)):lapW g' (dO g' g w)=l•aL g' (dO g' g w):=by
 refine (nM g').eq_of_inner_left ℝ λf=>?_
 have h1:=vS P g g' (dO g' g w) f
 have h2:=qR P g g' (dO g' g w) f
 rw[oN P] at h1 h2
 change ⟪lapW g' (dO g' g w),cL2 g'.aB f⟫_ℝ =
  ⟪l•aL g' (dO g' g w),cL2 g'.aB f⟫_ℝ
 rw[←h1,h,aEs,h2,aEs]
lemma qX(P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](γ:aC n M→ℝ→ Ku n M)[∀ η t,aB1 (γ η t).aB](hγ0:∀ η,γ η 0=g)(hγ:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((γ η t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z)){a b:ℝ}{d:ℕ}(hc:∀ η,∀ᶠ t in 𝓝 (0:ℝ),gR (γ η t) a b d){l:ℝ}(hl:l∈Icc a b)(χ:aC n M):∃ c:ℝ,∀ u v:aK g,lapW g u=l•aL g u→ lapW g v=l•aL g v→⟪fvar g l χ u,aL g v⟫_ℝ=c*⟪aL g u,aL g v⟫_ℝ:=by
 by_cases hE:lK (lapW g) (aL g) l
 swap
 ·refine ⟨0,λu v hu _=>?_⟩
  have h0:u=0:=by
   by_contra h
   refine hE ⟨u,λh1=>h ?_,hu⟩
   have h2:lapW g u=0:=by rw[hu,h1,aEx]
   have h3:=jZ g aEl u
   rw[h1,h2,aEx,aBu,aEj,mul_zero] at h3
   exact norm_le_zero_iff.1 h3
  rw[h0,map_zero,map_zero,aD7,zero_mul]
 obtain ⟨l₀,hl₀,⟨e,-,he,-,hee,-,-⟩,h⟩:=tG P g γ hγ0 hγ hc
 have hc0:gR g a b d:=(hc 0).self_of_nhds.congr (hγ0 0)
 have hll:l=l₀:=hc0.2.2.2 _ hl _ hl₀ hE ⟨e,λh1=>by
  rw[h1,aD7] at hee
  exact aFe hee,he⟩
 subst hll
 obtain ⟨l₁,c,-,-,-,hF⟩:=h χ
 have hq (u) (hu:lapW g u=l•aL g u) :
   ⟪fvar g l χ u,aL g u⟫_ℝ=c*⟪aL g u,aL g u⟫_ℝ:=(hF u hu).1
 refine ⟨c,λu v hu hv=>?_⟩
 have h1:=hq u hu
 have h2:=hq v hv
 have h3:=hq (u+v) (by rw[map_add,map_add,hu,hv,smul_add])
 have hs:=(uD P g γ hγ l χ u v).trans (aEq _ _)
 have hs':=aEq (aL g u) (aL g v)
 simp only[map_add,aD4,inner_add_right] at h3
 linear_combination (h3-h1-h2+hs+c*hs')/2
lemma rP(P:Cutoffs n M)(g g':Ku n M)[aB1 g.aB][aB1 g'.aB](γ:aC n M→ℝ→ Ku n M)[∀ η t,aB1 (γ η t).aB](hγ0:∀ η,γ η 0=g')(hγ:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((γ η t).metric c z)=aE (g'.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z)){a b:ℝ}{d:ℕ}(hc:∀ η,∀ᶠ t in 𝓝 (0:ℝ),gR (γ η t) a b d){l:ℝ}(hl:l∈Icc a b)(χ:aC n M):∃ c:ℝ,∀ p q:aK g,opW g (dP g g') p=l•aS g.aB (fT g g') (aL g p)→ opW g (dP g g') q=l•aS g.aB (fT g g') (aL g q)→⟪secX g g' l χ p,aL g q⟫_ℝ=c*⟪aS g.aB (fT g g') (aL g p),aL g q⟫_ℝ:=by
 obtain ⟨c,h⟩:=qX P g' γ hγ0 hγ hc hl χ
 refine ⟨c,λp q hp hq=>?_⟩
 have h1:=h _ _ (wC P g g' hp) (wC P g g' hq)
 rw[←yJ P g g',←uN P g g',oN P,oN P] at h1
 rw[h1,nI]
lemma vF(g:Ku n M)[aB1 g.aB](P:Cutoffs n M)(η χ:aC n M)(G:ℝ→ Ku n M)(hG0:G 0=g)(hG:∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((G t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z)){l:ℝ→ℝ}{l':ℝ}(hl:aAu l l' 0):∃ T':aC n M →ₗ[ℝ] C(M,ℝ),(∀ v,aAu (λt=>cS g (G t) χ v) (T' v) 0)∧(∀ v,opW g T' (toW g v)=cL2 g.aB (T' v))∧aAu (λt=>secX g (G t) (l t) χ) (opW g T'+((l 0/2)•(aS g.aB (bC g η χ)).comp (aL g)+(l'/2)•(aS g.aB (lapC g χ)).comp (aL g))) 0:=by
 obtain ⟨T',h1,h2,h3⟩:=mP g P η χ G hG
 refine ⟨T',h1,h2,?_⟩
 have h4:=oP (W:=aK g) (H:=Lp ℝ 2 g.aB)
  (K:=Lp ℝ 2 g.aB) (aL g) h3 ((aS g.aB).hasFDerivAt.comp_hasDerivAt (0:ℝ) (tK g P η χ G hG)) hl
 have e:(⇑(aS g.aB)∘ λt=>dP g (G t) χ) 0=aS g.aB (lapC g χ):=by
  change aS g.aB (dP g (G 0) χ)=_
  rw[hG0,vR]
 rw[e] at h4
 exact h4
lemma zQ(P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](l:ℝ)(χ:aC n M):secX g g l χ=fvar g l χ:=by
 refine dJ g λv=>?_
 rw[yI P,jA P]
 refine aC0 _ (aG7 λx=>?_)
 have h:dens g g x=1:=aC0 (λf:C(M,ℝ)=>f x) (lO g)
 change dens g g x*bM g χ.1 v.1 x+l/2*(dens g g x*aJ g χ.1 x*v.1 x) =
  bM g χ.1 v.1 x-l*(-(1/2:ℝ)*aJ g χ.1 x*v.1 x)
 rw[h]
 ring
def xDer(g:Ku n M)[aB1 g.aB](l l':ℝ)(η χ:aC n M)(T':aC n M →ₗ[ℝ] C(M,ℝ)):aK g →L[ℝ] Lp ℝ 2 g.aB:=
 opW g T'+((l/2)•(aS g.aB (bC g η χ)).comp (aL g)+(l'/2)•(aS g.aB (lapC g χ)).comp (aL g))
def yCor(g:Ku n M)[aB1 g.aB](l l':ℝ)
  (R:Lp ℝ 2 g.aB →L[ℝ] aK g) (η:aC n M)
  (p:aK g):aK g:=R (-(fvar g l η p))+l'•R (aL g p)
structure tM (g:Ku n M) (a b:ℝ) (d:ℕ)
  (γ:aC n M→ℝ→ Ku n M):Prop where
 fin:∀ η t,aB1 (γ η t).aB
 zero:∀ η,γ η 0=g
 line:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,
  aE ((γ η t).metric c z)=aE (g.metric c z) +
   t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z)
 cl:haveI:=fin
  ∀ η,∀ᶠ t in 𝓝 (0:ℝ),gR (γ η t) a b d
lemma wD(P:Cutoffs n M)(g:Ku n M)[aB1 g.aB]{a b:ℝ}{d:ℕ}(γ:aC n M→ℝ→ Ku n M)(hγ:tM g a b d γ)(hn:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∃ γ₂,tM (γ η t) a b d γ₂):∃ (l:ℝ) (R:Lp ℝ 2 g.aB →L[ℝ] aK g) (Q:aK g →L[ℝ] aK g) (u v:aK g) (c:aC n M→ℝ),l∈Icc a b∧(∀ w,R ((lapW g-l•aL g) w)=w-Q w)∧(∀ w,lapW g (Q w)=l•aL g (Q w))∧lapW g u=l•aL g u∧lapW g v=l•aL g v∧⟪aL g u,aL g u⟫_ℝ=1∧⟪aL g v,aL g v⟫_ℝ=1∧⟪aL g u,aL g v⟫_ℝ=0∧(∀ η p q,lapW g p=l•aL g p→ lapW g q=l•aL g q→⟪fvar g l η p,aL g q⟫_ℝ=c η*⟪aL g p,aL g q⟫_ℝ)∧∀ η χ,∃ T':aC n M →ₗ[ℝ] C(M,ℝ),(∀ w,aAu (λt=>cS g (γ η t) χ w) (T' w) 0)∧(∀ w,opW g T' (toW g w)=cL2 g.aB (T' w))∧lE (aL g) (fvar g l χ) (xDer g l (c η) η χ T') (aS g.aB (cW g η)) (yCor g l (c η) R η) (c χ) u u=lE (aL g) (fvar g l χ) (xDer g l (c η) η χ T') (aS g.aB (cW g η)) (yCor g l (c η) R η) (c χ) v v∧lE (aL g) (fvar g l χ) (xDer g l (c η) η χ T') (aS g.aB (cW g η)) (yCor g l (c η) R η) (c χ) u v=0:=by
 have:=hγ.fin
 obtain ⟨l₀,hl₀,⟨u,v,hu,hv,huu,hvv,huv⟩,h⟩:=tG P g γ hγ.zero hγ.line hγ.cl
 choose c hc using λχ=>qX P g γ hγ.zero hγ.line hγ.cl hl₀ χ
 obtain ⟨s,-,hs⟩:=qN g
 obtain ⟨-,R,Q,hR,hQ⟩:=pO (lapW g) (aL g)
  (lT (oE n) g) (rB g) hs l₀
 have hQ' (w:aK g):lapW g (Q w)=l₀•aL g (Q w):=sub_eq_zero.1 (hQ w)
 refine ⟨l₀,R,Q,u,v,c,hl₀,hR,hQ',hu,hv,huu,hvv,huv,λη p q hp hq=>hc η p q hp hq,
  λη χ=>?_⟩
 obtain ⟨l,l',rfl,hld,hlI,hF⟩:=h η
 have hl':l'=c η:=by
  have h1:=(hF u hu).1
  have h2:=hc η u u hu hu
  rw[huu,mul_one] at h1 h2
  exact h1.symm.trans h2
 obtain ⟨T',t1,t2,t3⟩:=vF g P η χ (γ η) (hγ.zero η) (hγ.line η) hld
 have hA:=iL g P η (γ η) (hγ.line η)
 have hβ:aAu (λt=>aS g.aB (fT g (γ η t)))
   (aS g.aB (cW g η)) 0:=
  (aS g.aB).hasFDerivAt.comp_hasDerivAt (0:ℝ)
   (lI g P η (γ η) (hγ.line η))
 have hA0:opW g (dP g (γ η 0))=lapW g:=by rw[hγ.zero,vP g P]
 have hβ0:aS g.aB (fT g (γ η 0)) =
   aFy ℝ (Lp ℝ 2 g.aB):=by
  rw[hγ.zero,lO]
  exact aFw (tZ g)
 have hX0:secX g (γ η 0) (l 0) χ=fvar g (l 0) χ:=by rw[hγ.zero,zQ P]
 subst hl'
 have key:=vE (W:=aK g) (H:=Lp ℝ 2 g.aB)
  (X:=λt=>secX g (γ η t) (l t) χ) (L:=lapW g) (J:=aL g) hA hβ hA0 hβ0 hld t3
  (λw hw=>(hF w hw).2) (by
   filter_upwards[hn η,hlI] with t ht hlt
   obtain ⟨γ₂,h2⟩:=ht
   have:=h2.fin
   exact rP P g (γ η t) γ₂ h2.zero h2.line h2.cl hlt χ)
  (λp q=>by
   rw[hX0]
   exact uD P g γ hγ.line (l 0) χ p q)
  R Q hR hQ' (c₀:=c χ) (λp q hp hq=>by
   rw[hX0]
   exact hc χ p q hp hq) hu hv huu hvv huv (Y:=yCor g (l 0) (c η) R η) (λp=>rfl)
 rw[hX0] at key
 exact ⟨T',t1,t2,key.1,key.2⟩
lemma uF(g:Ku n M)[aB1 g.aB]
  (Φ:aC n M→ C(M,ℝ)) (hΦ:fM (n:=n) λv=>Φ v)
  (a θ:aC n M) (b:C(M,ℝ))
  (hab:∀ x,a.1 x=b x*bA g θ x) :
  aBh (λN:ℝ=>∫ x,(osc a θ N).1 x*((N^2)⁻¹*Φ (osc a θ N) x) ∂g.aB) aBw
   (𝓝 (-(1/4)*∫ x,a.1 x^2*bG (n:=n) (λv=>Φ v) θ θ x ∂g.aB)):=by
 let κ:C(M,ℝ):=⟨bG (n:=n) (λv=>Φ v) θ θ,
  gY (λv=>(Φ v).continuous) θ θ⟩
 let r:C(M,ℝ):=smC a*Φ θ+⟨bG (n:=n) (λv=>Φ v) a θ,
  gY (λv=>(Φ v).continuous) a θ⟩
 let Z:C(M,ℝ):=smC a*smC a*κ
 obtain ⟨C₁,-,h1⟩:=mX (μ:=g.aB) (smC a*Φ a).continuous
 obtain ⟨C₂,-,h2⟩:=mX (μ:=g.aB) (smC a*r).continuous
 have h3:=((zV g θ (cL2 g.aB (b*smC a*κ)) (cL2 g.aB 1)).comp (tendsto_id.const_mul_atTop (two_pos:(0:ℝ)< 2)))
 have e3 (N:ℝ):⟪aS g.aB (qcos g θ (2*N)) (cL2 g.aB (b*smC a*κ)),
   cL2 g.aB 1⟫_ℝ=∫ x,aJl (2*N*θ.1 x)*Z x ∂g.aB:=by
  rw[dS,dT]
  refine aDa (aGj λx=>?_)
  change bA g θ x*aJl (2*N*θ.1 x)*(b x*a.1 x*κ x)*1 =
   aJl (2*N*θ.1 x)*(a.1 x*a.1 x*κ x)
  rw[hab x]
  ring
 have h3':aBh (λN:ℝ=>∫ x,aJl (2*N*θ.1 x)*Z x ∂g.aB) aBw (𝓝 0):=
  h3.congr λN=>e3 N
 have t2:aBh (λN:ℝ=>|C₁| / N+|C₂| / N) aBw (𝓝 0):=by simpa using (gZ |C₁|).add (gZ |C₂|)
 let I₁:ℝ→ℝ:=λN=>∫ x,aJl (N*θ.1 x)^2*(smC a*Φ a) x ∂g.aB
 let I₂:ℝ→ℝ:=λN =>
  ∫ x,(aJl (N*θ.1 x)*aJs (N*θ.1 x))*(smC a*r) x ∂g.aB
 have hc (N:ℝ):aAh λx=>aJl (N*θ.1 x):=(cosC θ N).continuous
 have hs (N:ℝ):aAh λx=>aJs (N*θ.1 x):=(sinC θ N).continuous
 have t3:aBh (λN:ℝ=>(N^2)⁻¹*I₁ N-N⁻¹*I₂ N) aBw (𝓝 0):=by
  refine aF1 ?_ t2
  filter_upwards[aCn (1:ℝ)] with N hN
  have hN0:0< N:=by linarith
  have b1:|I₁ N|≤ |C₁| := (h1 _ λx=>by
   rw[abs_pow]
   exact pow_le_one₀ (aBm _) (aJj _)).trans (aDp _)
  have b2:|I₂ N|≤ |C₂| := (h2 _ λx=>by
   rw[aBl]
   exact mul_le_one₀ (aJj _) (aBm _) (aJk _)).trans
    (aDp _)
  have b3:(N^2)⁻¹≤ N⁻¹:=inv_anti₀ hN0 (by nlinarith)
  have b4:0< N⁻¹:=inv_pos.2 hN0
  have b5:0< (N^2)⁻¹:=by positivity
  calc
   ‖(N^2)⁻¹*I₁ N-N⁻¹*I₂ N‖≤ ‖(N^2)⁻¹*I₁ N‖+‖N⁻¹*I₂ N‖:=aEi _ _
   _=(N^2)⁻¹*|I₁ N| + N⁻¹*|I₂ N| := by
     rw[aEf,aEf,aJq b5.le,aJq b4.le]
     rfl
   _≤ N⁻¹*|C₁| + N⁻¹*|C₂| := by gcongr
   _=_:=by ring
 have h4:=(t3.sub (h3'.const_mul (1/4:ℝ))).add_const (-(1/4)*∫ x,Z x ∂g.aB)
 rw[mul_zero,aF4,aFc] at h4
 have e0:∫ x,a.1 x^2*bG (n:=n) (λv=>Φ v) θ θ x ∂g.aB =
   ∫ x,Z x ∂g.aB:=aDa (aGj λx=>by
  change a.1 x^2*κ x=a.1 x*a.1 x*κ x
  ring)
 rw[e0]
 refine h4.congr' ?_
 filter_upwards[aCn (1:ℝ)] with N hN
 have hN0:N≠0:=by linarith
 have c1:aAh λx=>aJl (N*θ.1 x)^2*(smC a*Φ a) x:=
  ((hc N).pow 2).mul (smC a*Φ a).continuous
 have c2:aAh λx=>(aJl (N*θ.1 x)*aJs (N*θ.1 x))*(smC a*r) x:=
  ((hc N).mul (hs N)).mul (smC a*r).continuous
 have c3:aAh λx=>aJl (2*N*θ.1 x)*Z x:=(hc (2*N)).mul Z.continuous
 have i1:=(aM (μ:=g.aB) c1).const_mul (N^2)⁻¹
 have i2:=(aM (μ:=g.aB) c2).const_mul N⁻¹
 have i3:=(aM (μ:=g.aB) c3).const_mul (1/4:ℝ)
 have i4:=(aM (μ:=g.aB) Z.continuous).const_mul (-(1/4):ℝ)
 have e1:=aD9 ((i1.sub i2).sub i3) i4
 have e2:=aDg (i1.sub i2) i3
 have e4:=aDg i1 i2
 rw[aDb,aDb] at e4
 simp only[Pi.sub_apply] at e1 e2
 rw[e2,e4,aDb,aDb] at e1
 refine e1.symm.trans (aDa (aGj λx=>?_))
 have ho:=hΦ.osc a θ N x
 change _=a.1 x*aJl (N*θ.1 x)*((N^2)⁻¹*Φ (osc a θ N) x)
 rw[ho]
 change (N^2)⁻¹*(aJl (N*θ.1 x)^2*(a.1 x*Φ a x)) -
   N⁻¹*(aJl (N*θ.1 x)*aJs (N*θ.1 x)*(a.1 x*(a.1 x*Φ θ x+bG (n:=n) (λv=>Φ v) a θ x))) -
   1/4*(aJl (2*N*θ.1 x)*(a.1 x*a.1 x*κ x)) +
   -(1/4)*(a.1 x*a.1 x*κ x)=_
 rw[mul_assoc 2 N,Real.cos_two_mul]
 change _=a.1 x*aJl (N*θ.1 x)*((N^2)⁻¹*(aJl (N*θ.1 x)*Φ a x-N*(aJs (N*θ.1 x)*(a.1 x*Φ θ x+bG (n:=n) (λv=>Φ v) a θ x)) -
  N^2*(aJl (N*θ.1 x)*(a.1 x*κ x)/2)))
 field_simp
 ring
def rT(y:RMat n×RMat n×RMat n):RMat n:=aCp ℝ (nR (n:=n)) (0,y) (1,0)
section Mat
omit [aBi M] [aBg M] [aAa M] [aAd M]
 [aA9 (aA n) M] [aB2 (𝓘(ℂ,aA n)) ∞ M] [aB8 M]
 [aA8 M]
lemma tN{y:RMat n×RMat n×RMat n}(hy:0< y.1.det):((0:ℝ),y)∈xP n:=
 ⟨hy,by
  change 0< (y.1+(0:ℝ)•y.2.1).det
  rw[aFf,aBu]
  exact hy⟩
lemma lP{y:RMat n×RMat n×RMat n}(hy:0< y.1.det):aAu (λt:ℝ=>nR (t,y)) (rT y) 0:=by
 have h:=((gS.2.contDiffAt (gS.1.mem_nhds (tN hy))).differentiableAt aEk).hasFDerivAt
 exact h.comp_hasDerivAt (0:ℝ) ((aD0 (0:ℝ)).prodMk (aCz (0:ℝ) y))
lemma sT:aAj (rT (n:=n)) {y | 0< y.1.det}:=
 ((gS.2.continuousOn_fderiv_of_isOpen gS.1 aDw).clm_apply aC8).comp (continuousOn_const.prodMk continuousOn_id) λ_ hy=>tN hy
lemma vG(A K:RMat n)(s:ℝ):bX A (s•K)=s•bX A K:=by
 simp only[bX,aIf,aIl,aIq,aEv,smul_add,aEw]
 congr 2<;>ring
lemma yK{A:RMat n}(hA:0< A.det)(K L:RMat n)(s r:ℝ):rT (A,s•K,r•L)=(s*r)•rT (A,K,L):=by
 have h1:=lP (y:=(A,s•K,r•L)) hA
 have h2:=lP (y:=(A,K,L)) hA
 have h3:aAu (λt:ℝ=>s*t) s 0:=by simpa using (aD0 (0:ℝ)).const_mul s
 have h2':aAu (λt:ℝ=>nR (t,(A,K,L))) (rT (A,K,L)) (s*0):=by rwa[mul_zero]
 have h4:=(h2'.scomp (0:ℝ) h3).const_smul r
 rw[aEw,aE4 r s] at h4
 refine h1.unique (h4.congr_of_eventuallyEq (aGj λt=>?_))
 change (√(A+t•s•K).det/√A.det)•bX (A+t•s•K) (r•L) =
  r•((√(A+(s*t)•K).det/√A.det)•bX (A+(s*t)•K) L)
 rw[vG,aEw t s,aE4 t s,smul_comm]
lemma yL{S:Set (RMat n)}(hS:aAz S)(hpos:∀ A∈S,0< A.det):∃ C:ℝ,0≤ C∧∀ A∈S,∀ K L:RMat n,‖rT (A,K,L)‖≤ C*(‖K‖*‖L‖):=by
 have hc:aAz (S ×ˢ (aJ6 (0:RMat n) 1 ×ˢ aJ6 (0:RMat n) 1)):=
  hS.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
 obtain ⟨C,hC⟩:=hc.exists_bound_of_continuousOn
  (sT.mono λy hy=>hpos _ hy.1)
 refine ⟨|C|,aBm _,λA hA K L=>?_⟩
 have hu (K:RMat n):∃ K₁∈aJ6 (0:RMat n) 1,K=‖K‖•K₁:=by
  by_cases h:K=0
  ·exact ⟨0,by simp,by rw[h,smul_zero]⟩
  ·have h1:‖K‖≠0:=norm_ne_zero_iff.2 h
   refine ⟨‖K‖⁻¹•K,?_,by rw[aEw,mul_inv_cancel₀ h1,aEm]⟩
   rw[mem_closedBall_zero_iff,aEh,norm_inv,norm_norm,aDi h1]
 obtain ⟨K₁,hK₁,eK⟩:=hu K
 obtain ⟨L₁,hL₁,eL⟩:=hu L
 have h2:=hC (A,K₁,L₁) ⟨hA,hK₁,hL₁⟩
 conv_lhs=>rw[eK,eL,yK (hpos A hA),aEh]
 rw[aJq (by positivity),aE4]
 exact aE7 (h2.trans (aDp _)) (by positivity)
end Mat
end OMA.aG
end
section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
open scoped Kronecker
omit [aBi M] [aBg M] [aAa M] [aAd M]
 [aA9 (aA n) M] [aB2 (𝓘(ℂ,aA n)) ∞ M] [aB8 M]
 [aA8 M] in
lemma pK (B H:RMat n) :
  |(B*H).trace|≤ (aH5 (Fin n×Fin 2):ℝ)^2*‖B‖*‖H‖:=by
 have h (i j):|B i j*H j i|≤ ‖B‖*‖H‖:=by
  rw[aBl]
  exact aE5 (aIh B)
   (aIh H) (aBm _) (aEg _)
 simp only[aIn,aI6,aIa]
 calc
  _≤ ∑ i:Fin n×Fin 2,∑ j:Fin n×Fin 2,‖B‖*‖H‖:=
    (aGo _ _).trans (aH0 λi _ =>
     (aGo _ _).trans (aH0 λj _=>h i j))
  _=_:=by
    simp only[Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
lemma rU(g:Ku n M)(P:Cutoffs n M):∃ A:ℝ,0≤ A∧∀ p:aC n M,∀ c∈P.S,∀ x∈aF9 (P.χ c),‖aH (p.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)‖^2≤ A*aO g p.1 x:=by
 have hloc (c:M):∃ κ:ℝ,0< κ∧∀ x∈aF9 (P.χ c),∀ r,κ*‖r‖^2 ≤
   bT (aE (g.metric c (aBy (aA n) c x))) r:=by
  let e:=aBy (aA n) c
  have hK:aAz (aF9 (P.χ c)):=(aDl _).isCompact
  have hm (x) (hx:x∈aF9 (P.χ c)):e x∈e.target:=e.map_source (P.supp c hx)
  have hc:aAj (λx=>(aE (g.metric c (e x)))⁻¹) (aF9 (P.χ c)):=
   (cE g c).comp (e.continuousOn.mono (P.supp c)) hm
  have hQ:aAh (λB:aB6 (Fin n×Fin 2) (Fin n×Fin 2) ℝ=>B ⊗ₖ B):=by
   apply aCd
   rintro ⟨i,j⟩ ⟨k,l⟩
   exact (continuous_id.matrix_elem i k).mul (continuous_id.matrix_elem j l)
  refine kX hK (hQ.comp_continuousOn hc) λx hx=>?_
  have:=(aN (g.symmetric c _ (hm x hx)) (g.positive c _ (hm x hx))).inv
  exact this.kronecker this
 choose κ hκ hb using hloc
 refine ⟨∑ c∈P.S,(κ c)⁻¹,aH2 λc _=>(inv_pos.2 (hκ c)).le,
  λp c hcS x hx=>?_⟩
 have h2:=hb c x hx (aY (p.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x))
 rw[←(dW g p.2).2 c x (P.supp c hx)] at h2
 have h0:‖aH (p.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)‖ ≤
   ‖aY (p.1∘ (aBy (aA n) c).symm)
    (aBy (aA n) c x)‖:=by
  rw[←cJ]
  refine (Matrix.norm_le_iff (aEg _)).2 λi j=>?_
  exact aEe (Matrix.vec (aH (p.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x))) (j,i)
 have h3:‖aY (p.1∘ (aBy (aA n) c).symm)
   (aBy (aA n) c x)‖^2≤ (κ c)⁻¹*aO g p.1 x:=by
  rw[aDj,aDs (hκ c),aE4]
  exact h2
 have h4:(κ c)⁻¹≤ ∑ c∈P.S,(κ c)⁻¹:=
  aGs (f:=λc=>(κ c)⁻¹) (λc _=>(inv_pos.2 (hκ c)).le) hcS
 exact (aEp (aEg _) h0 2).trans
  (h3.trans (aE7 h4 (cP g p.1 x)))
lemma xQ(g:Ku n M)(P:Cutoffs n M)(η:aC n M)(G:ℝ→ Ku n M)(hG:∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((G t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z)):∃ C:ℝ,0≤ C∧∀ (p q:aC n M) (x:M) (s:ℝ),aAu (λt=>cS g (G t) p q x) s 0→|s|≤ C*(aO g p.1 x+aO g q.1 x):=by
 obtain ⟨A,hA,h1⟩:=rU g P
 have hm (c:M) (x) (hx:x∈aF9 (P.χ c)) :
   aBy (aA n) c x∈(aBy (aA n) c).target:=
  (aBy (aA n) c).map_source (P.supp c hx)
 have hp (c:M) (z) (hz:z∈(aBy (aA n) c).target) :
   0< (aE (g.metric c z)).det:=
  (aN (g.symmetric c z hz) (g.positive c z hz)).det_pos
 have hD (c:M):=yL (S:=(λx=>aE (g.metric c
   (aBy (aA n) c x))) '' aF9 (P.χ c))
  ((aDl (P.χ c)).isCompact.image_of_continuousOn ((cT g c).comp ((aBy (aA n) c).continuousOn.mono (P.supp c)) (hm c))) (by
   rintro _ ⟨x,hx,rfl⟩
   exact hp c _ (hm c x hx))
 choose D hD0 hD using hD
 obtain ⟨V,hV0,hV⟩:=dR P (B:=λc z =>
  aH (η.1∘ (aBy (aA n) c).symm) z) λc=>bN η.2 c
 let k:ℝ:=(aH5 (Fin n×Fin 2):ℝ)^2
 let D':=∑ c∈P.S,D c
 have hD':0≤ D':=aH2 λc _=>hD0 c
 refine ⟨k*D'*V*A,by positivity,λp q x s hs=>?_⟩
 obtain ⟨c,hc,hx⟩:=P.cover x
 let e:=aBy (aA n) c
 let B:=aE (g.metric c (e x))
 let Hη:=aH (η.1∘ e.symm) (e x)
 let Hp:=aH (p.1∘ e.symm) (e x)
 let Hq:=aH (q.1∘ e.symm) (e x)
 have e1:=(trL Hq).hasFDerivAt.comp_hasDerivAt (0:ℝ)
  (lP (y:=(B,(1/2:ℝ)•Hη,(1/2:ℝ)•Hp)) (hp c _ (hm c x hx)))
 have e2:s=(rT (B,(1/2:ℝ)•Hη,(1/2:ℝ)•Hp)*Hq).trace:=by
  refine hs.unique (e1.congr_of_eventuallyEq ?_)
  filter_upwards[hG] with t ht
  change dens g (G t) x*bC (G t) p q x=(nR _*Hq).trace
  rw[dC (G t) p q c x (P.supp c hx),eE g (G t) c x (P.supp c hx),ht c _ (hm c x hx),nR,aIl,aIq,aEv]
 have e3:‖rT (B,(1/2:ℝ)•Hη,(1/2:ℝ)•Hp)‖≤ D'*V*‖Hp‖:=by
  refine (hD c B (mem_image_of_mem _ hx) _ _).trans ?_
  have a1:D c≤ D':=aGs (f:=D) (λc _=>hD0 c) hc
  have a2 (K:RMat n):‖(1/2:ℝ)•K‖≤ ‖K‖:=by
   rw[aEh]
   have:=aEg K
   norm_num
   linarith
  have a3:‖Hη‖≤ V:=hV c hc x hx
  calc
   D c*(‖(1/2:ℝ)•Hη‖*‖(1/2:ℝ)•Hp‖)≤ D'*(V*‖Hp‖):=
     aE5 a1 (aE5 ((a2 _).trans a3) (a2 _) (aEg _) hV0) (by positivity) hD'
   _=_:=by ring
 have e4:|(rT (B,(1/2:ℝ)•Hη,(1/2:ℝ)•Hp)*Hq).trace| ≤
   k*‖rT (B,(1/2:ℝ)•Hη,(1/2:ℝ)•Hp)‖*‖Hq‖:=pK _ _
 have e5:=h1 p c hc x hx
 have e6:=h1 q c hc x hx
 rw[e2]
 refine e4.trans ?_
 have e7:‖Hp‖*‖Hq‖≤ A*(aO g p.1 x+aO g q.1 x):=by
  have:=two_mul_le_add_sq ‖Hp‖ ‖Hq‖
  have:=aEa (aEg Hp) (aEg Hq)
  change ‖Hp‖^2≤ _ at e5
  change ‖Hq‖^2≤ _ at e6
  linarith
 calc
  _≤ k*(D'*V*‖Hp‖)*‖Hq‖:=by gcongr
  _=k*D'*V*(‖Hp‖*‖Hq‖):=by ring
  _≤ k*D'*V*(A*(aO g p.1 x+aO g q.1 x)):=by gcongr
  _=_:=by ring
end OMA.aG
end
section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
lemma rV(g:Ku n M)(P:Cutoffs n M):∃ A:ℝ,0≤ A∧∀ θ:aC n M,∀ c∈P.S,∀ x∈aF9 (P.χ c),‖cA (θ.1∘ (aBy (aA n) c).symm) (θ.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)‖≤ A*bA g θ x:=by
 have hloc (c:M):∃ κ:ℝ,0< κ∧∀ x∈aF9 (P.χ c),∀ r:Fin n×Fin 2→ℝ,
   κ*‖r‖^2≤ r ⬝ᵥ ((aE (g.metric c (aBy (aA n) c x)))⁻¹).mulVec r:=by
  let e:=aBy (aA n) c
  have hK:aAz (aF9 (P.χ c)):=(aDl _).isCompact
  have hm (x) (hx:x∈aF9 (P.χ c)):e x∈e.target:=e.map_source (P.supp c hx)
  have hc:aAj (λx=>(aE (g.metric c (e x)))⁻¹) (aF9 (P.χ c)):=
   (cE g c).comp (e.continuousOn.mono (P.supp c)) hm
  exact kX hK hc λx hx =>
   (aN (g.symmetric c _ (hm x hx)) (g.positive c _ (hm x hx))).inv
 choose κ hκ hb using hloc
 refine ⟨∑ c∈P.S,4*(κ c)⁻¹,aH2 λc _=>by have:=hκ c;positivity,
  λθ c hcS x hx=>?_⟩
 have hs:=P.supp c hx
 have hz:=(aBy (aA n) c).map_source hs
 let e:=(aBy (aA n) c).symm
 let z:=aBy (aA n) c x
 have hez:e z=x:=(aBy (aA n) c).left_inv hs
 have hθ:aAf ℝ ∞ (θ.1∘ e) z:=
  (θ.2 c).contDiffAt ((aBy (aA n) c).open_target.mem_nhds hz)
 let A:=(aE (g.metric c z))⁻¹
 have hm:aH ((mulS θ θ).1∘ e) z=θ.1 x•aH (θ.1∘ e) z +
   θ.1 x•aH (θ.1∘ e) z+cA (θ.1∘ e) (θ.1∘ e) z:=
  (gH (f:=θ.1∘ e) (k:=θ.1∘ e) hθ hθ).trans
   (by rw[show (θ.1∘ e) z=θ.1 x from aC0 θ.1 hez])
 have h1:bA g θ x=(1/4)*(A*cA (θ.1∘ e) (θ.1∘ e) z).trace:=by
  have e1:aJ g (mulS θ θ).1 x=-(A*aH ((mulS θ θ).1∘ e) z).trace/2:=
   cM g (mulS θ θ).2 c x hs
  have e2:aJ g θ.1 x=-(A*aH (θ.1∘ e) z).trace/2:=
   cM g θ.2 c x hs
  simp only[bA,bG]
  rw[e1,e2,hm]
  simp only[aI9,aIf,aIo,aIq,aEv]
  ring
 let d:=aCp ℝ (θ.1∘ e) z
 let p:Fin n×Fin 2→ℝ:=λi=>d (aD n i)
 let q:Fin n×Fin 2→ℝ:=λi=>d (mulI (aD n i))
 have h2:cA (θ.1∘ e) (θ.1∘ e) z =
   (2:ℝ)•(aIv p p+aIv q q):=by
  ext i j
  change hermitianize (d.smulRight d+d.smulRight d) (aD n i)
   (aD n j)=2*(p i*p j+q i*q j)
  rw[cD]
  simp only[_root_.add_apply,aG2,_root_.smul_apply,aEv]
  change _=2*(d _*d _+d _*d _)
  ring
 have h3 (r:Fin n×Fin 2→ℝ):κ c*‖r‖^2≤ (A*aIv r r).trace:=by
  rw[Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
  exact hb c x hx r
 have h4:‖cA (θ.1∘ e) (θ.1∘ e) z‖≤ 2*(‖p‖^2+‖q‖^2):=by
  refine (Matrix.norm_le_iff (by positivity)).2 λi j=>?_
  rw[h2]
  change |2*(p i*p j+q i*q j)|≤ _
  have k1 (r:Fin n×Fin 2→ℝ):|r i*r j|≤ ‖r‖^2:=by
   rw[aBl,sq]
   exact aE5 (aEe r i) (aEe r j) (aBm _) (aEg _)
  rw[aBl,abs_two]
  have:=(aBk (p i*p j) (q i*q j)).trans (aBr (k1 p) (k1 q))
  linarith
 have h5:κ c*(‖p‖^2+‖q‖^2)≤ 2*bA g θ x:=by
  rw[h1,h2,aIf,aI9,aIq,aIo,aEv]
  have:=h3 p
  have:=h3 q
  linarith
 have h6:‖p‖^2+‖q‖^2≤ (κ c)⁻¹*(2*bA g θ x):=by
  rw[aDj,aDs (hκ c),aE4]
  exact h5
 have h7:4*(κ c)⁻¹≤ ∑ c∈P.S,4*(κ c)⁻¹:=
  aGs (f:=λc=>4*(κ c)⁻¹)
   (λc _=>by have:=hκ c;positivity) hcS
 calc
  _≤ 2*(‖p‖^2+‖q‖^2):=h4
  _≤ 4*(κ c)⁻¹*bA g θ x:=by linarith
  _≤ _:=aE7 h7 (fA g θ x)
lemma lU{Φ:aC n M→ M→ℝ}(h:∀ u v (s:ℝ) x,Φ (u+s•v) x=Φ u x+s*Φ v x)(p q:aC n M)(s:ℝ)(x:M):bG Φ (p+s•q) (p+s•q) x=bG Φ p p x+2*s*bG Φ p q x+s^2*bG Φ q q x:=by
 have e:mulS (p+s•q) (p+s•q)=(mulS p p+(2*s)•mulS p q)+(s^2)•mulS q q:=
  aK8 (funext λy=>by
   change (p.1 y+s*q.1 y)*(p.1 y+s*q.1 y) =
    p.1 y*p.1 y+2*s*(p.1 y*q.1 y)+s^2*(q.1 y*q.1 y)
   ring)
 have e2:(p+s•q).1 x=p.1 x+s*q.1 x:=rfl
 simp only[bG]
 rw[e,h,h,h,e2]
 ring
def dX(g:Ku n M)(p q:aC n M)(x:M) :
  ℝ:=(aO g p.1 x+aO g q.1 x)+(p.1 x^2+q.1 x^2) +
   (bA g p x+bA g q x)
lemma wT(g:Ku n M)(P:Cutoffs n M)(η:aC n M):∃ C:ℝ,0≤ C∧∀ (p q:aC n M) (x:M),|bC g η (mulS p q) x|≤ C*dX g p q x:=by
 obtain ⟨A,hA,hH⟩:=rU g P
 obtain ⟨A',hA',hG⟩:=rV g P
 obtain ⟨V,hV0,hV⟩:=dR P (B:=λc z=>bX
  (aE (g.metric c z))
  ((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z))
  λc=>gQ (cE g c)
   ((bN η.2 c).const_smul (1/2:ℝ))
 let k:ℝ:=(aH5 (Fin n×Fin 2):ℝ)^2*V
 have hk:0≤ k:=by positivity
 have h1 (q:aC n M) (x:M) :
   bC g η q x^2≤ k^2*A*aO g q.1 x:=by
  obtain ⟨c,hc,hx⟩:=P.cover x
  have e:=dC g η q c x (P.supp c hx)
  have h2:|bC g η q x|≤ k*‖aH (q.1∘ (aBy (aA n) c).symm)
    (aBy (aA n) c x)‖:=by
   rw[e]
   refine (pK _ _).trans (aE7 ?_ (aEg _))
   exact aE6 (hV c hc x hx) (by positivity)
  rw[←aEy]
  refine (aEp (aBm _) h2 2).trans ?_
  rw[aEb,mul_assoc]
  exact aE6 (hH q c hc x hx) (by positivity)
 let Φ:aC n M→ M→ℝ:=λv=>bC g η v
 have hΦ (u v) (s:ℝ) (x:M):Φ (u+s•v) x=Φ u x+s*Φ v x:=by
  change bC g η (u+s•v) x=_
  rw[map_add,map_smul]
  rfl
 have h2 (p:aC n M) (x:M) :
   |bG Φ p p x|≤ k*A'*bA g p x:=by
  obtain ⟨c,hc,hx⟩:=P.cover x
  have hs:=P.supp c hx
  have hz:=(aBy (aA n) c).map_source hs
  have hp:aAf ℝ ∞ (p.1∘ (aBy (aA n) c).symm)
    (aBy (aA n) c x):=
   (p.2 c).contDiffAt ((aBy (aA n) c).open_target.mem_nhds hz)
  have hm:=gH hp hp
  rw[show (p.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)=p.1 x from aC0 p.1 ((aBy (aA n) c).left_inv hs)] at hm
  let B:=bX (aE (g.metric c (aBy (aA n) c x)))
   ((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x))
  have e:bG Φ p p x=(B*cA (p.1∘ (aBy (aA n) c).symm) (p.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)).trace:=by
   have e1:=dC g η (mulS p p) c x hs
   have e2:=dC g η p c x hs
   change bC g η (mulS p p) x=(B*aH (λy =>
    (p.1∘ (aBy (aA n) c).symm) y*(p.1∘ (aBy (aA n) c).symm) y)
     (aBy (aA n) c x)).trace at e1
   change bC g η p x=(B*_).trace at e2
   rw[hm,aI9,aI9,aIo,aIo,aIf,aIq,aEv,←e2] at e1
   change bC g η (mulS p p) x-p.1 x*bC g η p x-p.1 x*bC g η p x=_
   rw[e1]
   ring
  rw[e]
  refine (pK _ _).trans ?_
  calc
   _≤ k*(A'*bA g p x):=by
     refine aE5 (aE6 (hV c hc x hx) (by positivity))
      (hG p c hc x hx) (aEg _) hk
   _=_:=by ring
 refine ⟨1+k^2*A+k*A',by positivity,λp q x=>?_⟩
 have g1:=fA g p x
 have g2:=fA g q x
 have n1:=cP g p.1 x
 have n2:=cP g q.1 x
 have h3:|bG Φ p q x|≤ k*A'*(bA g p x+bA g q x):=by
  have p1:=lU hΦ p q 1 x
  have p2:=lU hΦ p q (-1) x
  have q1:bA g (p+(1:ℝ)•q) x+bA g (p+(-1:ℝ)•q) x =
    2*(bA g p x+bA g q x):=by
   have hL (u v:aC n M) (s:ℝ) (x:M) :
     aJ g (u+s•v).1 x=aJ g u.1 x+s*aJ g v.1 x:=by
    rw[qU,pJ]
   have r1:=lU (Φ:=λv=>aJ g v.1) hL p q 1 x
   have r2:=lU (Φ:=λv=>aJ g v.1) hL p q (-1) x
   simp only[bA]
   rw[r1,r2]
   ring
  have t1:=abs_le.1 (h2 (p+(1:ℝ)•q) x)
  have t2:=abs_le.1 (h2 (p+(-1:ℝ)•q) x)
  rw[p1] at t1
  rw[p2] at t2
  have q2:k*A'*bA g (p+(1:ℝ)•q) x+k*A'*bA g (p+(-1:ℝ)•q) x =
    2*(k*A'*(bA g p x+bA g q x)):=by rw[←mul_add,q1];ring
  exact abs_le.2 ⟨by linarith[t1.1,t2.2],by linarith[t1.2,t2.1]⟩
 have e:bC g η (mulS p q) x =
   p.1 x*bC g η q x+q.1 x*bC g η p x+bG Φ p q x:=by
  simp only[bG,Φ]
  ring
 have am (a b:ℝ):|a*b|≤ a^2+b^2:=by
  rw[aBl,←aEy a,←aEy b]
  nlinarith[aEz (|a| - |b|),aEz |a|,aEz |b|]
 have w1:=(am (p.1 x) (bC g η q x)).trans (aBr aDw (h1 q x))
 have w2:=(am (q.1 x) (bC g η p x)).trans (aBr aDw (h1 p x))
 have t:=abs_add_three (p.1 x*bC g η q x) (q.1 x*bC g η p x) (bG Φ p q x)
 rw[e]
 refine t.trans ?_
 have a1:0≤ k^2*A:=by positivity
 have a2:0≤ k*A':=by positivity
 have m0:=aBt (aEz (p.1 x)) (aEz (q.1 x))
 have m1:=aEa a1 m0
 have m2:=aEa a1 (aBt g1 g2)
 have m3:=aEa a2 (aBt n1 n2)
 have m4:=aEa a2 m0
 have e9:(1+k^2*A+k*A')*dX g p q x =
   (aO g p.1 x+aO g q.1 x)+(p.1 x^2+q.1 x^2) +
   (bA g p x+bA g q x)+k^2*A*(aO g p.1 x+aO g q.1 x) +
   k^2*A*(p.1 x^2+q.1 x^2)+k^2*A*(bA g p x+bA g q x) +
   k*A'*(aO g p.1 x+aO g q.1 x)+k*A'*(p.1 x^2+q.1 x^2) +
   k*A'*(bA g p x+bA g q x):=by
  simp only[dX]
  ring
 rw[e9]
 linarith
lemma vH(g:Ku n M)(p q:aC n M)(x:M):0≤ dX g p q x:=by
 have:=cP g p.1 x
 have:=cP g q.1 x
 have:=fA g p x
 have:=fA g q x
 unfold dX
 positivity
lemma mQ(g:Ku n M)(p q:aC n M):aAh (dX g p q):=
 (((dW g p.2).1.add (dW g q.2).1).add ((p.2.continuous.pow 2).add (q.2.continuous.pow 2))).add
   ((bI g p).add (bI g q))
lemma oG(g:Ku n M)[aB1 g.aB](p q:aC n M):∫ x,dX g p q x ∂g.aB≤ 4*(‖toW g p‖^2+‖toW g q‖^2):=by
 have h1 (u:aC n M) :
   ∫ x,aO g u.1 x ∂g.aB≤ 2*‖toW g u‖^2:=by
  rw[nG g u.2]
  exact aE6 (sP g u).2 zero_le_two
 have h2 (u:aC n M) :
   ∫ x,bA g u x ∂g.aB≤ ‖toW g u‖^2:=by
  have c1:aAh λx=>u.1 x*aJ g u.1 x:=
   u.2.continuous.mul (aQ g u.2)
  have c2:aAh λx=>(1/2:ℝ)*(u.1 x^2+aJ g u.1 x^2):=
   continuous_const.mul ((u.2.continuous.pow 2).add ((aQ g u.2).pow 2))
  rw[qV]
  refine (aDd (aM c1) (aM c2) λx=>?_).trans ?_
  ·change u.1 x*aJ g u.1 x≤ 1/2*(u.1 x^2+aJ g u.1 x^2)
   nlinarith[aEz (u.1 x-aJ g u.1 x)]
  ·have e:=aD9 (μ:=g.aB) (aM (u.2.continuous.pow 2))
    (aM ((aQ g u.2).pow 2))
   rw[aDb]
   have:=sP g u
   have e':∫ x,(u.1 x^2+aJ g u.1 x^2) ∂g.aB =
    ∫ x,u.1 x^2 ∂g.aB+∫ x,aJ g u.1 x^2 ∂g.aB:=e
   rw[e']
   linarith[this.1,this.2]
 have cH:=(dW g p.2).1
 have cK:=(dW g q.2).1
 have c1:aAh λx=>aO g p.1 x+aO g q.1 x:=cH.add cK
 have c2:aAh λx=>p.1 x^2+q.1 x^2:=
  (p.2.continuous.pow 2).add (q.2.continuous.pow 2)
 have c3:aAh λx=>bA g p x+bA g q x:=
  (bI g p).add (bI g q)
 have c4:aAh λx=>(aO g p.1 x+aO g q.1 x) +
  (p.1 x^2+q.1 x^2):=c1.add c2
 have e1:=aD9 (μ:=g.aB) (aM c4) (aM c3)
 have e2:=aD9 (μ:=g.aB) (aM c1) (aM c2)
 have e3:=aD9 (μ:=g.aB) (aM cH) (aM cK)
 have e4:=aD9 (μ:=g.aB) (aM (p.2.continuous.pow 2))
  (aM (q.2.continuous.pow 2))
 have e5:=aD9 (μ:=g.aB) (aM (bI g p))
  (aM (bI g q))
 have e:∫ x,dX g p q x ∂g.aB=_:=e1
 have e4':∫ x,(p.1 x^2+q.1 x^2) ∂g.aB =
  ∫ x,p.1 x^2 ∂g.aB+∫ x,q.1 x^2 ∂g.aB:=e4
 rw[e,e2,e3,e4',e5]
 linarith[h1 p,h1 q,h2 p,h2 q,(sP g p).1,(sP g q).1]
def phi(g:Ku n M)(l:ℝ)(S:aC n M→ aC n M→ aC n M →ₗ[ℝ] C(M,ℝ))(p q η:aC n M):C(M,ℝ):=
 S η p q+(l/2)•bC g η (mulS p q)
lemma zI{Φ:aC n M→ M→ℝ}(h:fM Φ)(a θ:aC n M){m:ℝ}(ha:∀ x,|a.1 x|≤ m)(hθ:∀ x,|θ.1 x|≤ m){C:ℝ}{x:M}{s:ℝ}(hs:0≤ s)(h1:|Φ a x|≤ C*s)(h2:|Φ θ x|≤ C*s)(h3:|Φ (mulS a θ) x|≤ C*s)(h4:|Φ (mulS θ θ) x|≤ C*s){N:ℝ}(hN:1≤ N):|(N^2)⁻¹*Φ (osc a θ N) x|≤ (2+4*m+2*m^2)*C*s:=by
 have hN0:0< N:=by linarith
 have hm:0≤ m:=(aBm _).trans (ha x)
 have hC:0≤ C*s:=(aBm _).trans h1
 have b1:(N^2)⁻¹≤ 1:=aDh (one_le_pow₀ hN)
 have b2:N⁻¹≤ 1:=aDh hN
 have hc:=aJj (N*θ.1 x)
 have hsn:=aJk (N*θ.1 x)
 have m1:|a.1 x*Φ θ x|≤ m*(C*s):=by
  rw[aBl]
  exact aE5 (ha x) h2 (aBm _) hm
 have m2:|θ.1 x*Φ a x|≤ m*(C*s):=by
  rw[aBl]
  exact aE5 (hθ x) h1 (aBm _) hm
 have m3:|θ.1 x*Φ θ x|≤ m*(C*s):=by
  rw[aBl]
  exact aE5 (hθ x) h2 (aBm _) hm
 have r1:|a.1 x*Φ θ x+bG Φ a θ x|≤ C*s+m*(C*s):=by
  have e:a.1 x*Φ θ x+bG Φ a θ x=Φ (mulS a θ) x-θ.1 x*Φ a x:=by
   simp only[bG]
   ring
  rw[e]
  exact (aBp _ _).trans (aBr h3 m2)
 have r2:|bG Φ θ θ x|≤ C*s+2*(m*(C*s)):=by
  have e:bG Φ θ θ x=Φ (mulS θ θ) x-(θ.1 x*Φ θ x+θ.1 x*Φ θ x):=by
   simp only[bG]
   ring
  rw[e]
  have:=(aBp (Φ (mulS θ θ) x) (θ.1 x*Φ θ x+θ.1 x*Φ θ x)).trans
   (aBr h4 ((aBk _ _).trans (aBr m3 m3)))
  linarith
 have r3:|a.1 x*bG Φ θ θ x|≤ m*(C*s+2*(m*(C*s))):=by
  rw[aBl]
  exact aE5 (ha x) r2 (aBm _) hm
 have t1:|(N^2)⁻¹*(aJl (N*θ.1 x)*Φ a x)|≤ C*s:=by
  rw[aBl,aBl,aBn (by positivity:0< (N^2)⁻¹)]
  calc
   _≤ 1*(1*(C*s)):=by gcongr
   _=_:=by ring
 have t2:|N⁻¹*(aJs (N*θ.1 x)*(a.1 x*Φ θ x+bG Φ a θ x))| ≤
   C*s+m*(C*s):=by
  rw[aBl,aBl,aBn (inv_pos.2 hN0)]
  calc
   _≤ 1*(1*(C*s+m*(C*s))):=by gcongr
   _=_:=by ring
 have t3:|aJl (N*θ.1 x)*(a.1 x*bG Φ θ θ x)/2| ≤
   m*(C*s+2*(m*(C*s))):=by
  rw[abs_div,aBl,abs_two]
  have:0≤ m*(C*s+2*(m*(C*s))):=by positivity
  calc
   _≤ 1*(m*(C*s+2*(m*(C*s))))/2:=by gcongr
   _≤ _:=by linarith
 have e:(N^2)⁻¹*Φ (osc a θ N) x=(N^2)⁻¹*(aJl (N*θ.1 x)*Φ a x) -
   N⁻¹*(aJs (N*θ.1 x)*(a.1 x*Φ θ x+bG Φ a θ x)) -
   aJl (N*θ.1 x)*(a.1 x*bG Φ θ θ x)/2:=by
  rw[h.osc a θ N x]
  field_simp
 rw[e]
 refine ((aBp _ _).trans (aBr ((aBp _ _).trans (aBr t1 t2)) t3)).trans ?_
 have:0≤ m*(C*s):=by positivity
 nlinarith
lemma fM.lin{Φ:aC n M→ M→ℝ}(h:fM Φ)(u v:aC n M)(s:ℝ)(x:M):Φ (u+s•v) x=Φ u x+s*Φ v x:=by
 obtain ⟨B,hB⟩:=h x
 have e:=fR s (kL u x) (kL v x)
 rw[hB,hB u,hB v]
 change (B*aH (λy=>(u.1∘ (aBy (aA n) x).symm) y +
  s*(v.1∘ (aBy (aA n) x).symm) y) (aBy (aA n) x x)).trace=_
 rw[e,aI9,aIf,aIo,aIq,aEv]
lemma fM.smul{Φ:aC n M→ M→ℝ}(h:fM Φ)(v:aC n M)(s:ℝ)(x:M):Φ (s•v) x=s*Φ v x:=by
 have h1:=h.lin 0 0 1 x
 have h2:=h.lin 0 v s x
 rw[aEm,aBu] at h1
 rw[aFc] at h2
 linarith
def mOp(g:Ku n M)[aB1 g.aB](l:ℝ)(T:aC n M →ₗ[ℝ] C(M,ℝ))(η χ:aC n M):aK g →L[ℝ] Lp ℝ 2 g.aB:=
 opW g T+(l/2)•(aS g.aB (bC g η χ)).comp (aL g)
section Line
variable (P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](γ:aC n M→ℝ→ Ku n M)[∀ η t,aB1 (γ η t).aB](hγ:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((γ η t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z))(S:aC n M→ aC n M→ aC n M →ₗ[ℝ] C(M,ℝ))(hS:∀ η p q,aAu (λt=>cS g (γ η t) p q) (S η p q) 0)
include hγ hS
lemma zJ(η p q:aC n M)(x:M):aAu (λt=>cS g (γ η t) p q x) (S η p q x) 0:=by
 have h:=(ContinuousMap.evalCLM ℝ x:C(M,ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ)
  (hS η p q)
 exact h
lemma mZ(l:ℝ)(p q:aC n M) :
  fM (n:=n) λη=>phi g l S p q η:=λx=>by
 obtain ⟨B₁,h₁⟩:=sR g γ hγ p q (λη x=>S η p q x)
  (λη x=>zJ g γ hγ S hS η p q x) x
 obtain ⟨B₂,h₂⟩:=mB g (mulS p q) x
 refine ⟨B₁+(l/2)•B₂,λη=>?_⟩
 have e₁:=h₁ η
 have e₂:=h₂ η
 rw[aI3,aIl,aIo,aIq,aEv,←e₁,←e₂]
 rfl
include P
lemma sU(l:ℝ)(η:aC n M):∃ C:ℝ,0≤ C∧∀ (p q:aC n M) (x:M),|phi g l S p q η x|≤ C*dX g p q x:=by
 obtain ⟨C₁,hC₁,h₁⟩:=xQ g P η (γ η) (hγ η)
 obtain ⟨C₂,hC₂,h₂⟩:=wT g P η
 refine ⟨C₁+|l/2| * C₂,by positivity,λp q x=>?_⟩
 have a1:=h₁ p q x _ (zJ g γ hγ S hS η p q x)
 have a2:=h₂ p q x
 have a3:aO g p.1 x+aO g q.1 x≤ dX g p q x:=by
  have:=fA g p x
  have:=fA g q x
  unfold dX
  linarith[aEz (p.1 x),aEz (q.1 x)]
 change |S η p q x+l/2*bC g η (mulS p q) x|≤ _
 refine (aBk _ _).trans ?_
 rw[aBl,add_mul,mul_assoc]
 exact aBr (a1.trans (aE6 a3 hC₁))
  (aE6 a2 (aBm _))
lemma yM(l:ℝ)(η χ p q:aC n M)(hn:∀ᶠ t in 𝓝 (0:ℝ),∀ a b c:aC n M,∫ x,bM (γ η t) a.1 b.1 x*c.1 x ∂(γ η t).aB=∫ x,a.1 x*bM (γ η t) b.1 c.1 x ∂(γ η t).aB)(hT:∀ w,opW g (S η χ) (toW g w)=cL2 g.aB (S η χ w)):⟪mOp g l (S η χ) η χ (toW g p),aL g (toW g q)⟫_ℝ=∫ x,χ.1 x*phi g l S p q η x ∂g.aB:=by
 have h1:=wS g (γ η) χ p q (hn.mono λt ht=>ht χ p q) (hS η χ p) (hS η p q)
 have h2:=iZ P g γ hγ χ η (mulS p q)
 have e1:⟪mOp g l (S η χ) η χ (toW g p),aL g (toW g q)⟫_ℝ =
   ∫ x,S η χ p x*q.1 x ∂g.aB +
    l/2*∫ x,bM g χ.1 η.1 x*(mulS p q).1 x ∂g.aB:=by
  change ⟪opW g (S η χ) (toW g p)+(l/2)•aS g.aB (bC g η χ)
   (aL g (toW g p)),aL g (toW g q)⟫_ℝ=_
  rw[hT,aD4,aEs,cC,cC,bB,bB,dS,dT,dT]
  congr 2
  refine aDa (aGj λx=>?_)
  change bM g η.1 χ.1 x*p.1 x*q.1 x=bM g χ.1 η.1 x*(p.1 x*q.1 x)
  rw[lZ g η.2 χ.2]
  ring
 have c1:aAh λx=>χ.1 x*S η p q x:=χ.2.continuous.mul (S η p q).continuous
 have c2:aAh λx=>l/2*(χ.1 x*bM g η.1 (mulS p q).1 x):=
  continuous_const.mul (χ.2.continuous.mul (bC g η (mulS p q)).continuous)
 have e2:∀ x,χ.1 x*phi g l S p q η x=χ.1 x*S η p q x +
   l/2*(χ.1 x*bM g η.1 (mulS p q).1 x):=λx=>by
  change χ.1 x*(S η p q x+l/2*bM g η.1 (mulS p q).1 x)=_
  ring
 rw[e1,h1,h2,aDa (aGj e2),aD9 (aM c1) (aM c2),aDb]
lemma zR(l:ℝ)(a θ:aC n M)(hn:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ a b c:aC n M,∫ x,bM (γ η t) a.1 b.1 x*c.1 x ∂(γ η t).aB=∫ x,a.1 x*bM (γ η t) b.1 c.1 x ∂(γ η t).aB)(hT:∀ η χ w,opW g (S η χ) (toW g w)=cL2 g.aB (S η χ w)):∃ K:ℝ,0≤ K∧∀ N:ℝ,1≤ N→∀ p q:aK g,|⟪mOp g l (S ((N^2)⁻¹•osc a θ N) (osc a θ N)) ((N^2)⁻¹•osc a θ N) (osc a θ N) p,aL g q⟫_ℝ|≤ K*(‖p‖*‖q‖):=by
 obtain ⟨C₁,hC₁,h₁⟩:=sU P g γ hγ S hS l a
 obtain ⟨C₂,hC₂,h₂⟩:=sU P g γ hγ S hS l θ
 obtain ⟨C₃,hC₃,h₃⟩:=sU P g γ hγ S hS l (mulS a θ)
 obtain ⟨C₄,hC₄,h₄⟩:=sU P g γ hγ S hS l (mulS θ θ)
 let m:=‖smC a‖+‖smC θ‖
 have hm:0≤ m:=by positivity
 have hma (x):|a.1 x|≤ m:=((smC a).norm_coe_le_norm x).trans
  (aDr (aEg _))
 have hmθ (x):|θ.1 x|≤ m:=((smC θ).norm_coe_le_norm x).trans
  (aDq (aEg _))
 let C:=C₁+C₂+C₃+C₄
 have hC:0≤ C:=by positivity
 let K₀:=(2+4*m+2*m^2)*C
 have hK₀:0≤ K₀:=by positivity
 refine ⟨2*(m*K₀*4),by positivity,λN hN=>?_⟩
 let η:=(N^2)⁻¹•osc a θ N
 let χ:=osc a θ N
 refine uP (W:=aK g) (H:=Lp ℝ 2 g.aB) (mOp g l (S η χ) η χ) (aL g)
  (by positivity) λp q=>?_
 refine (bU g).induction_on₂ (p:=λp q=>|⟪mOp g l (S η χ) η χ p,aL g q⟫_ℝ| ≤
  m*K₀*4*(‖p‖^2+‖q‖^2)) ?_ (λp q=>?_) p q
 ·exact isClosed_le (((mOp g l (S η χ) η χ).continuous.comp aCb).inner ((aL g).continuous.comp aCe)).abs (by fun_prop)
 ·rw[yM P g γ hγ S hS l η χ p q (hn η) (hT η χ)]
  have hpt (x:M):|χ.1 x*phi g l S p q η x|≤ m*K₀*dX g p q x:=by
   have s0:=vH g p q x
   have b (Ci:ℝ) (hi:Ci≤ C):Ci*dX g p q x≤ C*dX g p q x:=
    aE7 hi s0
   have h5:=zI (mZ g γ hγ S hS l p q) a θ hma hmθ (C:=C) (x:=x) s0
    ((h₁ p q x).trans (b _ (by simp only[C];linarith)))
    ((h₂ p q x).trans (b _ (by simp only[C];linarith)))
    ((h₃ p q x).trans (b _ (by simp only[C];linarith)))
    ((h₄ p q x).trans (b _ (by simp only[C];linarith))) hN
   have e:phi g l S p q η x=(N^2)⁻¹*phi g l S p q (osc a θ N) x:=
    (mZ g γ hγ S hS l p q).smul (osc a θ N) _ x
   rw[e,aBl,mul_assoc m]
   refine aE5 ?_ h5 (aBm _) hm
   change |a.1 x*aJl (N*θ.1 x)|≤ m
   rw[aBl]
   exact (mul_le_of_le_one_right (aBm _) (aJj _)).trans (hma x)
  have c1:aAh λx=>χ.1 x*phi g l S p q η x:=
   χ.2.continuous.mul (phi g l S p q η).continuous
  calc
   _≤ ∫ x,|χ.1 x*phi g l S p q η x| ∂g.aB:=abs_integral_le_integral_abs
   _≤ ∫ x,m*K₀*dX g p q x ∂g.aB:=
     aDd (aM c1.abs)
      (aM (continuous_const.mul (mQ g p q))) hpt
   _=m*K₀*∫ x,dX g p q x ∂g.aB:=aDb _ _
   _≤ m*K₀*(4*(‖toW g p‖^2+‖toW g q‖^2)):=
     aE6 (oG g p q) (by positivity)
   _=_:=by ring
end Line
end OMA.aG
end
section
namespace OMA.aG
lemma xR{b K p q:ℝ}(hp:0≤ p)(hq:0≤ q)(hK:0≤ K)(h:∀ t:ℝ,0< t→ b≤ K*((t*p)^2+(t⁻¹*q)^2)):b≤ 2*K*(p*q):=by
 have h1 (ε:ℝ) (hε:0< ε):b≤ 2*K*((p+ε)*(q+ε)):=by
  have hp':0< p+ε:=by positivity
  have hq':0< q+ε:=by positivity
  have ht:0< √((q+ε)/(p+ε)):=Real.sqrt_pos.2 (by positivity)
  have hs:√((q+ε)/(p+ε))^2=(q+ε)/(p+ε):=aJt (by positivity)
  refine (h _ ht).trans ?_
  have e1:(√((q+ε)/(p+ε))*p)^2≤ (q+ε)*(p+ε):=by
   rw[aEb,hs,aCl,aCj hp']
   have:p^2≤ (p+ε)*(p+ε):=by nlinarith
   nlinarith
  have e2:((√((q+ε)/(p+ε)))⁻¹*q)^2≤ (q+ε)*(p+ε):=by
   rw[aEb,inv_pow,hs,inv_div,aCl,aCj hq']
   have:q^2≤ (q+ε)*(q+ε):=by nlinarith
   nlinarith
  calc
   _≤ K*((q+ε)*(p+ε)+(q+ε)*(p+ε)):=by gcongr
   _=_:=by ring
 have h6:aBh (λε:ℝ=>2*K*((p+ε)*(q+ε))) (𝓝[>] 0) (𝓝 (2*K*(p*q))):=by
  have:aAh λε:ℝ=>2*K*((p+ε)*(q+ε)):=by fun_prop
  have h7:=this.tendsto 0
  simp only[aBu] at h7
  exact h7.mono_left aEc
 exact ge_of_tendsto h6 (by filter_upwards[self_mem_nhdsWithin] with ε hε using h1 ε hε)
variable {E W F:Type*}[aA7 E][Module ℝ E][aBb W][aBc ℝ W][aBb F][aBc ℝ F][aAb F]
lemma pL(e:E →ₗ[ℝ] W)(he:aAl e)(B:E →ₗ[ℝ] E →ₗ[ℝ] F){C:ℝ}(hC:0≤ C)(hB:∀ p q,‖B p q‖≤ C*(‖e p‖*‖e q‖)):∃ B':W →L[ℝ] W →L[ℝ] F,∀ p q,B' (e p) (e q)=B p q:=by
 have h1 (p q:E):‖B p q‖≤ C*‖e p‖*‖e q‖:=by
  rw[mul_assoc]
  exact hB p q
 have h2 (p q:E):(B p).extendOfNorm e (e q)=B p q:=
  aHp he ⟨_,h1 p⟩ q
 have hext {S T:W →L[ℝ] F} (h:∀ q,S (e q)=T (e q)):S=T:=
  DFunLike.coe_injective (he.equalizer S.continuous T.continuous (funext h))
 let D:E →ₗ[ℝ] W →L[ℝ] F:=
  {toFun:=λp=>(B p).extendOfNorm e
   map_add':=λp p'=>hext λq=>by rw[h2,aFr,h2,h2,map_add,aHn]
   map_smul':=λs p=>hext λq=>by rw[h2,RingHom.id_apply,aG3,h2,map_smul,aHw] }
 have h3 (p:E):‖D p‖≤ C*‖e p‖:=
  aHu he (by positivity) (h1 p)
 exact ⟨D.extendOfNorm e,λp q=>by
  rw[aHp he ⟨C,h3⟩ p]
  exact h2 p q⟩
lemma xS{α:Type*}{β:ℝ→ W→ W→ℝ}{β₀:W →L[ℝ] W →L[ℝ] ℝ}{K:ℝ}(hK:0≤ K)(h:∀ N,1≤ N→∀ p q,|β N p q|≤ K*(‖p‖*‖q‖))(h1:∀ N p p' q,β N (p-p') q=β N p q-β N p' q)(h2:∀ N p q q',β N p (q-q')=β N p q-β N p q'){j:α→ W}(hj:aAl j)(hl:∀ a b,aBh (λN=>β N (j a) (j b)) aBw (𝓝 (β₀ (j a) (j b))))(p q:W):aBh (λN=>β N p q) aBw (𝓝 (β₀ p q)):=by
 let K':=K+‖β₀‖+1
 have hK':0< K':=by positivity
 have hb (N:ℝ) (hN:1≤ N) (p q:W):|β N p q-β₀ p q|≤ K'*(‖p‖*‖q‖):=by
  have e1:|β₀ p q|≤ ‖β₀‖*(‖p‖*‖q‖):=by
   rw[←mul_assoc]
   exact β₀.le_opNorm₂ p q
  have e2:0≤ ‖p‖*‖q‖:=by positivity
  calc
   _≤ |β N p q| + |β₀ p q| := aBp _ _
   _≤ K*(‖p‖*‖q‖)+‖β₀‖*(‖p‖*‖q‖):=aBr (h N hN p q) e1
   _≤ _:=by simp only[K'];nlinarith
 rw[aJa]
 intro ε hε
 obtain ⟨a,ha⟩:=hj.exists_dist_lt p (ε:=ε/(3*(K'*(‖q‖+1)))) (by positivity)
 obtain ⟨b,hb'⟩:=hj.exists_dist_lt q (ε:=ε/(3*(K'*(‖j a‖+1)))) (by positivity)
 rw[aCh,lt_div_iff₀ (by positivity)] at ha hb'
 filter_upwards[aCn (1:ℝ),Metric.tendsto_nhds.1 (hl a b) (ε/3) (by positivity)] with N hN hi
 rw[aJm] at hi ⊢
 have k1:=hb N hN (p-j a) q
 have k2:=hb N hN (j a) (q-j b)
 have e:β N p q-β₀ p q=(β N (p-j a) q-β₀ (p-j a) q) +
   (β N (j a) (q-j b)-β₀ (j a) (q-j b))+(β N (j a) (j b)-β₀ (j a) (j b)):=by
  rw[h1,h2,map_sub,map_sub,ContinuousLinearMap.sub_apply]
  ring
 have k3:K'*(‖p-j a‖*‖q‖)≤ ε/3:=by
  have:0≤ K'*‖p-j a‖:=by positivity
  nlinarith
 have k4:K'*(‖j a‖*‖q-j b‖)≤ ε/3:=by
  have:0≤ K'*‖q-j b‖:=by positivity
  nlinarith
 rw[e]
 have:=abs_add_three (β N (p-j a) q-β₀ (p-j a) q)
  (β N (j a) (q-j b)-β₀ (j a) (q-j b)) (β N (j a) (j b)-β₀ (j a) (j b))
 linarith
omit [aAb F] in
lemma wU {α:Type*} {β:ℝ→ W→ W→ℝ} (B':W →L[ℝ] W →L[ℝ] F) (φ:F →L[ℝ] ℝ)
  {K:ℝ} (hK:0≤ K) (h:∀ N,1≤ N→∀ p q,|β N p q|≤ K*(‖p‖*‖q‖))
  (h1:∀ N p p' q,β N (p-p') q=β N p q-β N p' q)
  (h2:∀ N p q q',β N p (q-q')=β N p q-β N p q') {j:α→ W} (hj:aAl j)
  (hl:∀ a b,aBh (λN=>β N (j a) (j b)) aBw (𝓝 (φ (B' (j a) (j b))))) (p q:W) :
  aBh (λN=>β N p q) aBw (𝓝 (φ (B' p q))):=
 xS (β₀:=(aFu ℝ W F ℝ φ).comp B') hK h h1 h2 hj hl p q
lemma wE {X : Type*} [aBi X] [aAa X] [aB8 X]
    [aA8 X] (μ : aB9 X) [aB1 μ] (d : C(X, ℝ)) :
    ∃ φ : Lp ℝ 1 μ →L[ℝ] ℝ, ∀ f, φ f = ∫ x, d x * f x ∂μ := by
  have hi (f : Lp ℝ 1 μ) : aAx (fun x => d x * f x) μ :=
    (aHi f).bdd_mul (c := ‖d‖) d.continuous.aestronglyMeasurable
      (aGj fun x => d.norm_coe_le_norm x)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun f => ∫ x, d x * f x ∂μ
      map_add' := fun f k => ?_
      map_smul' := fun s f => ?_ } ‖d‖ fun f => ?_, fun f => rfl⟩
  · rw [← aD9 (hi f) (hi k)]
    refine aDa ?_
    filter_upwards [aHz f k] with x hx
    rw [hx, aJf, mul_add]
  · rw [RingHom.id_apply, aEv, ← aDb]
    refine aDa ?_
    filter_upwards [aI0 s f] with x hx
    rw [hx, aJi, aEv]
    ring
  · change ‖∫ x, d x * f x ∂μ‖ ≤ ‖d‖ * ‖f‖
    rw [L1.norm_eq_integral_norm, ← aDb]
    refine norm_integral_le_of_norm_le ((aHi f).norm.const_mul _)
      (aGj fun x => ?_)
    rw [aEf]
    exact aE7 (d.norm_coe_le_norm x) (aEg _)
end OMA.aG
end
section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def cL1(μ:aB9 M)[aB1 μ]:C(M,ℝ) →L[ℝ] Lp ℝ 1 μ:=
 aGb 1 μ ℝ
lemma zK(μ:aB9 M)[aB1 μ](f:C(M,ℝ)):cL1 μ f =ᵐ[μ] f:=
 ContinuousMap.coeFn_toLp μ f
lemma zX(μ:aB9 M)[aB1 μ](f:C(M,ℝ)):‖cL1 μ f‖=∫ x,|f x| ∂μ:=by
 rw[L1.norm_eq_integral_norm]
 refine aDa ?_
 filter_upwards[zK μ f] with x hx
 rw[hx]
 rfl
def fK(g:Ku n M)(l:ℝ)(S:aC n M→ aC n M→ aC n M →ₗ[ℝ] C(M,ℝ))(θ θ' p q:aC n M):C(M,ℝ):=
 phi g l S p q (mulS θ θ')-smC θ*phi g l S p q θ'-smC θ'*phi g l S p q θ
lemma wV(g g':Ku n M)(p q:aC n M) :
  cS g g' p q=cS g g' q p:=aG7 λx=>by
 change dens g g' x*bM g' p.1 q.1 x=dens g g' x*bM g' q.1 p.1 x
 rw[lZ g' p.2 q.2]
section Line
variable (P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](γ:aC n M→ℝ→ Ku n M)[∀ η t,aB1 (γ η t).aB](hγ:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((γ η t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z))(S:aC n M→ aC n M→ aC n M →ₗ[ℝ] C(M,ℝ))(hS:∀ η p q,aAu (λt=>cS g (γ η t) p q) (S η p q) 0)
include hS
lemma zY(l:ℝ)(p q η:aC n M):phi g l S p q η=phi g l S q p η:=by
 have h1:S η p q=S η q p:=(hS η p q).unique ((hS η q p).congr_of_eventuallyEq (aGj λt=>wV g (γ η t) p q))
 have h2:mulS p q=mulS q p:=aK8 (funext λx=>aE4 _ _)
 rw[phi,phi,h1,h2]
omit hS in
lemma aA3 (l:ℝ) (p q q' η:aC n M) :
  phi g l S p (q+q') η=phi g l S p q η+phi g l S p q' η:=by
 have h2:mulS p (q+q')=mulS p q+mulS p q':=aK8 (funext λx=>mul_add _ _ _)
 rw[phi,phi,phi,h2,map_add,map_add,smul_add]
 abel
omit hS in
lemma zZ (l s:ℝ) (p q η:aC n M) :
  phi g l S p (s•q) η=s•phi g l S p q η:=by
 have h2:mulS p (s•q)=s•mulS p q:=aK8 (funext λx=>mul_left_comm _ _ _)
 rw[phi,phi,h2,map_smul,map_smul,smul_add,smul_comm s]
lemma mE(l:ℝ)(θ θ' p q:aC n M):fK g l S θ θ' p q=fK g l S θ θ' q p:=by simp only[fK,zY g γ S hS l p q]
omit hS in
lemma wF (l:ℝ) (θ θ' p q q':aC n M) :
  fK g l S θ θ' p (q+q')=fK g l S θ θ' p q+fK g l S θ θ' p q':=by
 simp only[fK,aA3]
 ring
omit hS in
lemma qY (l s:ℝ) (θ θ' p q:aC n M) :
  fK g l S θ θ' p (s•q)=s•fK g l S θ θ' p q:=by
 simp only[fK,zZ,smul_sub,mul_smul_comm]
include P hγ
lemma wW(l:ℝ)(θ θ':aC n M):∃ B:aK g →L[ℝ] aK g →L[ℝ] Lp ℝ 1 g.aB,∀ p q,B (toW g p) (toW g q)=cL1 g.aB (fK g l S θ θ' p q):=by
 obtain ⟨C₁,hC₁,h₁⟩:=sU P g γ hγ S hS l (mulS θ θ')
 obtain ⟨C₂,hC₂,h₂⟩:=sU P g γ hγ S hS l θ'
 obtain ⟨C₃,hC₃,h₃⟩:=sU P g γ hγ S hS l θ
 let C:=C₁+‖smC θ‖*C₂+‖smC θ'‖*C₃
 have hC:0≤ C:=by positivity
 have h0 (p q:aC n M) :
   ‖cL1 g.aB (fK g l S θ θ' p q)‖≤ C*4*(‖toW g p‖^2+‖toW g q‖^2):=by
  rw[zX]
  have hpt (x:M):|fK g l S θ θ' p q x|≤ C*dX g p q x:=by
   change |phi g l S p q (mulS θ θ') x-θ.1 x*phi g l S p q θ' x -
    θ'.1 x*phi g l S p q θ x|≤ _
   have b1:|θ.1 x*phi g l S p q θ' x|≤ ‖smC θ‖*(C₂*dX g p q x):=by
    rw[aBl]
    exact aE5 ((smC θ).norm_coe_le_norm x) (h₂ p q x) (aBm _) (aEg _)
   have b2:|θ'.1 x*phi g l S p q θ x|≤ ‖smC θ'‖*(C₃*dX g p q x):=by
    rw[aBl]
    exact aE5 ((smC θ').norm_coe_le_norm x) (h₃ p q x) (aBm _) (aEg _)
   refine ((aBp _ _).trans (aBr ((aBp _ _).trans (aBr (h₁ p q x) b1)) b2)).trans (le_of_eq ?_)
   simp only[C]
   ring
  calc
   _≤ ∫ x,C*dX g p q x ∂g.aB:=
     aDd (aM (fK g l S θ θ' p q).continuous.abs)
      (aM (continuous_const.mul (mQ g p q))) hpt
   _=C*∫ x,dX g p q x ∂g.aB:=aDb _ _
   _≤ C*(4*(‖toW g p‖^2+‖toW g q‖^2)):=
     aE6 (oG g p q) hC
   _=_:=by ring
 have hl (s:ℝ) (p q:aC n M) :
   fK g l S θ θ' (s•p) q=s•fK g l S θ θ' p q:=by
  rw[mE g γ S hS,qY,mE g γ S hS]
 let B:aC n M →ₗ[ℝ] aC n M →ₗ[ℝ]
   Lp ℝ 1 g.aB:=aHt ℝ (λp q=>cL1 g.aB (fK g l S θ θ' p q))
  (λp p' q=>by rw[mE g γ S hS,wF,map_add,mE g γ S hS l θ θ' q p,mE g γ S hS l θ θ' q p'])
  (λs p q=>by rw[hl,map_smul])
  (λp q q'=>by rw[wF,map_add])
  (λs p q=>by rw[qY,map_smul])
 refine pL (W:=aK g) (F:=Lp ℝ 1 g.aB) (toW g)
  (bU g) B (C:=2*(C*4)) (by positivity) λp q=>?_
 refine xR (aEg _) (aEg _) (by positivity) λt ht=>?_
 have h1:=h0 (t•p) (t⁻¹•q)
 rw[hl,qY,aEw,mul_inv_cancel₀ ht.ne',aEm,map_smul,map_smul,aEh,aEh,aJq ht.le,aJq (inv_pos.2 ht).le] at h1
 exact h1
lemma yN(l:ℝ)(a θ:aC n M)(b:C(M,ℝ))(hab:∀ x,a.1 x=b x*bA g θ x)(hn:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ a b c:aC n M,∫ x,bM (γ η t) a.1 b.1 x*c.1 x ∂(γ η t).aB=∫ x,a.1 x*bM (γ η t) b.1 c.1 x ∂(γ η t).aB)(hT:∀ η χ w,opW g (S η χ) (toW g w)=cL2 g.aB (S η χ w))(B:aK g →L[ℝ] aK g →L[ℝ] Lp ℝ 1 g.aB)(hB:∀ p q,B (toW g p) (toW g q)=cL1 g.aB (fK g l S θ θ p q))(p q:aK g):aBh (λN:ℝ=>⟪mOp g l (S ((N^2)⁻¹•osc a θ N) (osc a θ N)) ((N^2)⁻¹•osc a θ N) (osc a θ N) p,aL g q⟫_ℝ) aBw (𝓝 (-(1/4)*∫ x,a.1 x^2*B p q x ∂g.aB)):=by
 obtain ⟨φ,hφ⟩:=wE g.aB ((-(1/4):ℝ)•(smC a*smC a))
 have hφ' (f:Lp ℝ 1 g.aB):φ f=-(1/4)*∫ x,a.1 x^2*f x ∂g.aB:=by
  rw[hφ,←aDb]
  refine aDa (aGj λx=>?_)
  change -(1/4)*(a.1 x*a.1 x)*f x=-(1/4)*(a.1 x^2*f x)
  ring
 rw[←hφ']
 obtain ⟨K,hK,hb⟩:=zR P g γ hγ S hS l a θ hn hT
 refine wU (W:=aK g) (F:=Lp ℝ 1 g.aB) (β:=λN p q =>
  ⟪mOp g l (S ((N^2)⁻¹•osc a θ N) (osc a θ N)) ((N^2)⁻¹•osc a θ N) (osc a θ N) p,
   aL g q⟫_ℝ) B φ hK hb (λN p p' q=>?_) (λN p q q'=>?_) (bU g)
  (λp q=>?_) p q
 ·rw[map_sub,aD5]
 ·rw[map_sub,aD6]
 ·have hH:=mZ g γ hγ S hS l p q
  have h1:=uF g (λη=>phi g l S p q η) hH a θ b hab
  have e:φ (B (toW g p) (toW g q))=-(1/4)*∫ x,a.1 x^2 *
    bG (n:=n) (λη=>phi g l S p q η) θ θ x ∂g.aB:=by
   rw[hφ',hB]
   congr 1
   refine aDa ?_
   filter_upwards[zK g.aB (fK g l S θ θ p q)] with x hx
   rw[hx]
   rfl
  rw[e]
  refine h1.congr λN=>?_
  rw[yM P g γ hγ S hS l _ _ p q (hn _) (hT _ _)]
  refine aDa (aGj λx=>?_)
  exact aC0 (λr=>(osc a θ N).1 x*r) (hH.smul (osc a θ N) _ x).symm
end Line
lemma jB{X z:ℝ→ℝ}(hX:aBh X aBw (𝓝 0)){C:ℝ}(hz:∀ᶠ N in aBw,|z N|≤ C):aBh (λN=>X N*z N) aBw (𝓝 0):=by
 have h1:=hX.norm.mul_const |C|
 rw[aEj,zero_mul] at h1
 refine aF1 ?_ h1
 filter_upwards[hz] with N hN
 rw[aEf]
 exact aE6 (hN.trans (aDp C)) (aEg _)
lemma uG(P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](l s:ℝ)(v:aC n M):fvar g l (s•v)=s•fvar g l v:=by
 refine dJ g λw=>?_
 change _=s•fvar g l v (toW g w)
 rw[jA P,jA P,←map_smul]
 exact aC0 _ (aG7 λx=>(nO g l w).smul v s x)
lemma zS(g:Ku n M)(s:ℝ)(v:aC n M):lapC g (s•v)=s•lapC g v:=
 aG7 λx=>(jF g).smul v s x
lemma zC(g:Ku n M)(v:aC n M) :
  cW g v=(-(1/2):ℝ)•lapC g v:=rfl
lemma xT(g:Ku n M)(a θ:aC n M):∃ D:ℝ,0≤ D∧∀ N:ℝ,1≤ N→‖(N^2)⁻¹•lapC g (osc a θ N)‖≤ D:=by
 let m:=‖smC a‖+‖smC θ‖
 let C:=‖lapC g a‖+‖lapC g θ‖+‖lapC g (mulS a θ)‖+‖lapC g (mulS θ θ)‖
 have hD:0≤ (2+4*m+2*m^2)*C*1:=by positivity
 have k (v) (x:M):|aJ g v.1 x|≤ ‖lapC g v‖:=(lapC g v).norm_coe_le_norm x
 refine ⟨_,hD,λN hN=>(aG9 _ hD).2 λx=>?_⟩
 have n1:=aEg (lapC g a)
 have n2:=aEg (lapC g θ)
 have n3:=aEg (lapC g (mulS a θ))
 have n4:=aEg (lapC g (mulS θ θ))
 exact zI (jF g) a θ
  (λx=>((smC a).norm_coe_le_norm x).trans (aDr (aEg _)))
  (λx=>((smC θ).norm_coe_le_norm x).trans (aDq (aEg _)))
  aFd ((k a x).trans (by simp only[C];linarith))
  ((k θ x).trans (by simp only[C];linarith)) ((k _ x).trans (by simp only[C];linarith))
  ((k _ x).trans (by simp only[C];linarith)) hN
section Line
variable (P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](γ:aC n M→ℝ→ Ku n M)[∀ η t,aB1 (γ η t).aB](hγ:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((γ η t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z))(S:aC n M→ aC n M→ aC n M →ₗ[ℝ] C(M,ℝ))(hS:∀ η p q,aAu (λt=>cS g (γ η t) p q) (S η p q) 0)
include P hγ hS
set_option maxHeartbeats 1600000 in
lemma vI (l:ℝ) (a θ:aC n M) (b:C(M,ℝ))
  (hab:∀ x,a.1 x=b x*bA g θ x)
  (hn:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ a b c:aC n M,∫ x,bM (γ η t) a.1 b.1 x*c.1 x ∂(γ η t).aB=∫ x,a.1 x*bM (γ η t) b.1 c.1 x ∂(γ η t).aB)
  (hT:∀ η χ w,opW g (S η χ) (toW g w)=cL2 g.aB (S η χ w))
  (B:aK g →L[ℝ] aK g →L[ℝ] Lp ℝ 1 g.aB)
  (hB:∀ p q,B (toW g p) (toW g q)=cL1 g.aB (fK g l S θ θ p q))
  (R:Lp ℝ 2 g.aB →L[ℝ] aK g) (Q:aK g →L[ℝ] aK g)
  (hR:∀ v,R ((lapW g-l•aL g) v)=v-Q v)
  (hQ:∀ v,lapW g (Q v)=l•aL g (Q v)) (c:aC n M→ℝ)
  (hc:∀ η e e',lapW g e=l•aL g e→ lapW g e'=l•aL g e'→⟪fvar g l η e,aL g e'⟫_ℝ=c η*⟪aL g e,aL g e'⟫_ℝ)
  (w₁ w₂:aK g) (h₁:lapW g w₁=l•aL g w₁) (h₂:lapW g w₂=l•aL g w₂)
  (n₁:⟪aL g w₁,aL g w₁⟫_ℝ=1) (n₂:⟪aL g w₂,aL g w₂⟫_ℝ=1) :
  aBh (λN:ℝ=>lE (aL g) (fvar g l (osc a θ N))
   (xDer g l (c ((N^2)⁻¹•osc a θ N)) ((N^2)⁻¹•osc a θ N) (osc a θ N) (S ((N^2)⁻¹•osc a θ N) (osc a θ N)))
   (aS g.aB (cW g ((N^2)⁻¹•osc a θ N)))
   (yCor g l (c ((N^2)⁻¹•osc a θ N)) R ((N^2)⁻¹•osc a θ N)) (c (osc a θ N)) w₁ w₂) aBw
   (𝓝 (-(1/4)*∫ x,a.1 x^2*B w₁ w₂ x ∂g.aB+-(1/4)*⟪aS g.aB (smC a) ((1/2:ℝ)•aS g.aB b (symb g l θ w₁)),symb g l θ w₂⟫_ℝ+-(1/4)*⟪aS g.aB (smC a) ((1/2:ℝ)•aS g.aB b (symb g l θ w₂)),symb g l θ w₁⟫_ℝ)):=by
 let χ:ℝ→ aC n M:=λN=>osc a θ N
 let r:ℝ→ℝ:=λN=>(N^2)⁻¹
 let X:ℝ→ℝ:=λN=>c (χ N)
 have hcs (N:ℝ):c (r N•χ N)=r N*X N:=by
  have e1:=hc (r N•χ N) w₁ w₁ h₁ h₁
  have e2:=hc (χ N) w₁ w₁ h₁ h₁
  rw[uG P,_root_.smul_apply,aEs,e2,n₁,mul_one,mul_one] at e1
  exact e1.symm
 have hX:aBh X aBw (𝓝 0):=by
  refine (lD P g γ hγ l a θ b hab w₁ w₁).congr λN=>?_
  rw[hc _ _ _ h₁ h₁,n₁,mul_one]
 have hr (N:ℝ) (hN:1≤ N):|r N|≤ 1:=by
  rw[abs_of_nonneg (by positivity)]
  exact aDh (one_le_pow₀ hN)
 have ev:∀ᶠ N:ℝ in aBw,1≤ N:=aCn 1
 obtain ⟨D,hD,hU⟩:=xT g a θ
 obtain ⟨C,hC,hF⟩:=nP P g l a θ
 have hsc:∀ η,∃ c:ℝ,∀ e e',lapW g e=l•aL g e→ lapW g e'=l•aL g e' →
   ⟪fvar g l η e,aL g e'⟫_ℝ=c*⟪aL g e,aL g e'⟫_ℝ:=
  λη=>⟨c η,λe e'=>hc η e e'⟩
 have t1:=yN P g γ hγ S hS l a θ b hab hn hT B hB w₁ w₂
 have t3:=nQ P g γ hγ l R Q hR hQ hsc a θ b hab w₁ w₂ h₂ n₂
 have t4:=nQ P g γ hγ l R Q hR hQ hsc a θ b hab w₂ w₁ h₁ n₁
 let z2:ℝ→ℝ:=λN=>⟪aS g.aB (r N•lapC g (χ N)) (aL g w₁),aL g w₂⟫_ℝ
 have b2:∀ᶠ N in aBw,|z2 N|≤ D*‖aL g w₁‖*‖aL g w₂‖:=by
  filter_upwards[ev] with N hN
  refine (aBo _ _).trans (aE7 ?_ (aEg _))
  exact (aS g.aB _).le_of_opNorm_le ((gM g.aB _).trans (hU N hN)) _
 have hfb (w:aK g) (N:ℝ) (hN:1≤ N) :
   ‖fvar g l (r N•χ N) w‖≤ C*‖w‖+‖smC a‖*‖symb g l θ w‖:=by
  have e1:=aFz _ (hF N hN) w
  have e2:‖(1/2:ℝ)•aS g.aB (cosC θ N*smC a) (symb g l θ w)‖ ≤
    ‖smC a‖*‖symb g l θ w‖:=by
   rw[aEh]
   have e3:‖aS g.aB (cosC θ N*smC a) (symb g l θ w)‖ ≤
     ‖smC a‖*‖symb g l θ w‖:=by
    refine (aS g.aB _).le_of_opNorm_le ((gM g.aB _).trans ?_) _
    exact (norm_mul_le _ _).trans (aE8 (aEg _) (jG θ N))
   have e4:‖(1/2:ℝ)‖≤ 1:=by norm_num
   exact (aE8 (aEg _) e4).trans e3
  have e5:C/N*‖w‖≤ C*‖w‖:=
   aE7 (div_le_self hC hN) (aEg _)
  have e6:fvar g l (r N•χ N) w=((N^2)⁻¹•fvar g l (osc a θ N)+(1/2:ℝ)•(aS g.aB (cosC θ N*smC a)).comp (symb g l θ)) w -
     (1/2:ℝ)•aS g.aB (cosC θ N*smC a) (symb g l θ w):=by
   rw[uG P]
   exact (add_sub_cancel_right _ _).symm
  rw[e6]
  exact (aEi _ _).trans (aBr (e1.trans e5) e2)
 have hXb:∀ᶠ N in aBw,|X N|≤ 1:=by
  filter_upwards[hX.abs.eventually (aCx (by rw[abs_zero];exact aEl))] with N hN
  exact hN
 let Y:ℝ→ aK g→ aK g:=λN =>
  yCor g l (c (r N•χ N)) R (r N•χ N)
 have hY (w:aK g):∀ᶠ N in aBw,‖aL g (Y N w)‖ ≤
   ‖aL g‖*(‖R‖*(C*‖w‖+‖smC a‖*‖symb g l θ w‖)+‖R (aL g w)‖):=by
  filter_upwards[ev,hXb] with N hN hXN
  refine (aL g).le_of_opNorm_le_of_le aDw ((aEd _ _).trans (aBr ?_ ?_))
  ·refine R.le_of_opNorm_le_of_le aDw ?_
   rw[norm_neg]
   exact hfb w N hN
  ·rw[hcs,aEh]
   refine aE8 (aEg _) ?_
   rw[aJp,aBl]
   exact mul_le_one₀ (hr N hN) (aBm _) hXN
 have z5 (w w':aK g):aBh (λN=>X N*⟪aL g (Y N w),aL g w'⟫_ℝ) aBw
   (𝓝 0):=jB hX (by
  filter_upwards[hY w] with N hN
  exact (aBo _ _).trans (aE7 hN (aEg _)))
 have z3 (w w':aK g):aBh (λN=>X N*(r N *
   ⟪fvar g l (χ N) (R (aL g w)),aL g w'⟫_ℝ)) aBw (𝓝 0):=jB hX (C:=1) (by
  have h:=lD P g γ hγ l a θ b hab (R (aL g w)) w'
  filter_upwards[ev,h.abs.eventually (aCx (by rw[abs_zero];exact aEl))] with N hN h2
  rw[aBl]
  exact mul_le_one₀ (hr N hN) (aBm _) h2)
 have hall:=(((((t1.add t3).add t4).add (jB hX b2)).add (z3 w₁ w₂)).add (z3 w₂ w₁)).sub ((z5 w₁ w₂).add (z5 w₂ w₁))
 simp only[aBu,aF4] at hall
 refine hall.congr λN=>?_
 have eY (w w':aK g):⟪fvar g l (χ N) (Y N w),aL g w'⟫_ℝ =
   ⟪fvar g l (χ N) (R (-((N^2)⁻¹•fvar g l (osc a θ N) w))),aL g w'⟫_ℝ +
    X N*(r N*⟪fvar g l (χ N) (R (aL g w)),aL g w'⟫_ℝ):=by
  change ⟪fvar g l (χ N) (R (-(fvar g l (r N•χ N) w))+c (r N•χ N)•R (aL g w)),
   aL g w'⟫_ℝ=_
  rw[map_add,map_smul,aD4,aEs,hcs,uG P]
  change _+r N*X N*_=_
  rw[aE4 (r N) (X N),mul_assoc]
  rfl
 have eX:⟪xDer g l (c (r N•χ N)) (r N•χ N) (χ N) (S (r N•χ N) (χ N)) w₁,aL g w₂⟫_ℝ =
   ⟪mOp g l (S (r N•χ N) (χ N)) (r N•χ N) (χ N) w₁,aL g w₂⟫_ℝ+X N/2*z2 N:=by
  have e1:xDer g l (c (r N•χ N)) (r N•χ N) (χ N) (S (r N•χ N) (χ N)) w₁ =
    mOp g l (S (r N•χ N) (χ N)) (r N•χ N) (χ N) w₁ +
     (c (r N•χ N)/2)•aS g.aB (lapC g (χ N)) (aL g w₁):=
   (add_assoc _ _ _).symm
  rw[e1,aD4,aEs,hcs]
  simp only[z2]
  rw[map_smul,_root_.smul_apply,aEs]
  ring
 have eD:⟪aS g.aB (cW g (r N•χ N)) (aL g w₁),aL g w₂⟫_ℝ =
   -(1/2)*z2 N:=by
  rw[zC,zS,map_smul,_root_.smul_apply,aEs]
 have e6:⟪aL g w₁,aL g (Y N w₂)⟫_ℝ=⟪aL g (Y N w₂),aL g w₁⟫_ℝ:=
  aEq _ _
 change _=⟪xDer g l (c (r N•χ N)) (r N•χ N) (χ N) (S (r N•χ N) (χ N)) w₁,aL g w₂⟫_ℝ +
  ⟪fvar g l (χ N) (Y N w₁),aL g w₂⟫_ℝ+⟪fvar g l (χ N) (Y N w₂),aL g w₁⟫_ℝ -
  X N*(⟪aS g.aB (cW g (r N•χ N)) (aL g w₁),aL g w₂⟫_ℝ+⟪aL g (Y N w₁),aL g w₂⟫_ℝ+⟪aL g w₁,aL g (Y N w₂)⟫_ℝ)
 rw[eX,eY,eY,eD,e6]
 ring
end Line
lemma rW(μ:aB9 M)[aB1 μ]{h:M→ℝ}(hh:aAx h μ)(h0:∀ b:aC n M,∫ x,b.1 x^2*h x ∂μ=0):∀ᵐ x ∂μ,h x=0:=by
 let I:=𝓘(ℝ,aA n)
 let:aB2 I ∞ M:=gB
 refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hh.locallyIntegrable λk hk _=>?_
 let b:aC n M:=
  ⟨k,λc=>(hk.comp_contMDiffOn (aC5 (I:=I) (x:=c))).contDiffOn⟩
 let o:aC n M:=⟨λ_=>(1:ℝ),λ_=>aC4⟩
 have hi (d:C(M,ℝ)):aAx (λx=>d x*h x) μ:=
  hh.bdd_mul (c:=‖d‖) d.continuous.aestronglyMeasurable
   (aGj λx=>d.norm_coe_le_norm x)
 have e1:=h0 (b+o)
 have e2:=h0 b
 have e3:=h0 o
 have i1:aAx (λx=>b.1 x^2*h x) μ:=hi (smC b^2)
 have i2:aAx (λx=>o.1 x^2*h x) μ:=hi (smC o^2)
 have i3:aAx (λx=>2*(k x*h x)) μ:=(hi (smC b)).const_mul 2
 have e4:∫ x,(b+o).1 x^2*h x ∂μ=∫ x,((b.1 x^2*h x+o.1 x^2*h x)+2*(k x*h x)) ∂μ:=aDa (aGj λx=>by
  change (k x+1)^2*h x=(k x^2*h x+1^2*h x)+2*(k x*h x)
  ring)
 have i4:aAx (λx=>b.1 x^2*h x+o.1 x^2*h x) μ:=i1.add i2
 rw[e4,aD9 i4 i3,aD9 i1 i2,e2,e3,aDb] at e1
 change ∫ x,k x*h x ∂μ=0
 linarith
lemma yO(μ:aB9 M)[aB1 μ](d:C(M,ℝ))(f k:Lp ℝ 2 μ):⟪aS μ d f,k⟫_ℝ=∫ x,d x*(f x*k x) ∂μ:=by
 rw[aHj]
 refine aDa ?_
 filter_upwards[gD μ d f] with x hx
 rw[hx]
 simp only[RCLike.inner_apply,conj_trivial]
 ring
def fY(g:Ku n M)(θ:aC n M)
  (β f k:M→ℝ) (x:M):ℝ:=bA g θ x*(bA g θ x*β x+f x*k x)
lemma hM(g:Ku n M)[aB1 g.aB](θ:aC n M)(β:Lp ℝ 1 g.aB)(f k:Lp ℝ 2 g.aB):aAx (fY g θ β f k) g.aB:=by
 have hi {h:M→ℝ} (hh:aAx h g.aB) :
   aAx (λx=>bA g θ x*h x) g.aB:=
  hh.bdd_mul (c:=‖(⟨bA g θ,bI g θ⟩:C(M,ℝ))‖)
   (bI g θ).aestronglyMeasurable
   (aGj λx =>
    (⟨bA g θ,bI g θ⟩:C(M,ℝ)).norm_coe_le_norm x)
 have h2:aAx (λx=>f x*k x) g.aB:=(Lp.memLp f).integrable_mul (Lp.memLp k)
 exact hi ((hi (aHi β)).add h2)
lemma lQ(g:Ku n M)[aB1 g.aB](b θ:aC n M)(β:Lp ℝ 1 g.aB)(f k:Lp ℝ 2 g.aB):-(1/4)*∫ x,(mulS b (iN g θ)).1 x^2*β x ∂g.aB+-(1/4)*⟪aS g.aB (smC (mulS b (iN g θ))) ((1/2:ℝ)•aS g.aB (smC b) f),k⟫_ℝ+-(1/4)*⟪aS g.aB (smC (mulS b (iN g θ))) ((1/2:ℝ)•aS g.aB (smC b) k),f⟫_ℝ=-(1/4)*∫ x,b.1 x^2*fY g θ β f k x ∂g.aB:=by
 let a:=mulS b (iN g θ)
 have ha (x:M):a.1 x=b.1 x*bA g θ x:=by
  change b.1 x*(iN g θ).1 x=_
  rw[mY]
 have h2:aAx (λx=>f x*k x) g.aB:=(Lp.memLp f).integrable_mul (Lp.memLp k)
 have hi (d:C(M,ℝ)) {h:M→ℝ} (hh:aAx h g.aB) :
   aAx (λx=>d x*h x) g.aB:=
  hh.bdd_mul (c:=‖d‖) d.continuous.aestronglyMeasurable
   (aGj λx=>d.norm_coe_le_norm x)
 have e1 (f k:Lp ℝ 2 g.aB):⟪aS g.aB (smC a)
   ((1/2:ℝ)•aS g.aB (smC b) f),k⟫_ℝ =
    1/2*∫ x,(smC a*smC b) x*(f x*k x) ∂g.aB:=by
  rw[map_smul,aEs,←xA,yO]
 have e2:∫ x,(smC a*smC b) x*(k x*f x) ∂g.aB =
   ∫ x,(smC a*smC b) x*(f x*k x) ∂g.aB:=
  aDa (aGj λx=>by
   change _*(k x*f x)=_*(f x*k x)
   rw[aE4 (k x)])
 have i1:aAx (λx=>a.1 x^2*β x) g.aB:=
  hi (smC a^2) (aHi β)
 have i2:=hi (smC a*smC b) h2
 have e3:∫ x,b.1 x^2*fY g θ β f k x ∂g.aB =
   ∫ x,(a.1 x^2*β x+(smC a*smC b) x*(f x*k x)) ∂g.aB:=
  aDa (aGj λx=>by
   change b.1 x^2*(bA g θ x*(bA g θ x*β x+f x*k x)) =
    a.1 x^2*β x+a.1 x*b.1 x*(f x*k x)
   rw[ha]
   ring)
 rw[e1,e1,e2,e3,aD9 i1 i2]
 ring
set_option maxHeartbeats 1600000 in
lemma uH (P:Cutoffs n M) (g:Ku n M) [aB1 g.aB]
  {a₀ b₀:ℝ} {d:ℕ} (γ:aC n M→ℝ→ Ku n M)
  [∀ η t,aB1 (γ η t).aB] (hγ:tM g a₀ b₀ d γ)
  (hn:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∃ γ₂,tM (γ η t) a₀ b₀ d γ₂) :
  ∃ (l:ℝ) (u v:aK g) (S:aC n M→ aC n M→ aC n M →ₗ[ℝ] C(M,ℝ)),l∈Icc a₀ b₀ ∧
   (∀ η p q,aAu (λt=>cS g (γ η t) p q) (S η p q) 0) ∧
   lapW g u=l•aL g u∧lapW g v=l•aL g v ∧
   ⟪aL g u,aL g u⟫_ℝ=1∧⟪aL g v,aL g v⟫_ℝ=1 ∧
   ⟪aL g u,aL g v⟫_ℝ=0 ∧
   ∀ (θ:aC n M)
    (B:aK g →L[ℝ] aK g →L[ℝ] Lp ℝ 1 g.aB),
    (∀ p q,B (toW g p) (toW g q)=cL1 g.aB (fK g l S θ θ p q)) →
    ∀ᵐ x ∂g.aB,
     fY g θ (B u u) (symb g l θ u) (symb g l θ u) x =
      fY g θ (B v v) (symb g l θ v) (symb g l θ v) x ∧
     fY g θ (B u v) (symb g l θ u) (symb g l θ v) x=0:=by
 obtain ⟨l,R,Q,u,v,c,hl,hR,hQ,hu,hv,huu,hvv,huv,hc,hsec⟩:=wD P g γ hγ hn
 choose S hS hT _ using λη χ=>mP g P η χ (γ η) (hγ.line η)
 have hn':∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ a b c:aC n M,
   ∫ x,bM (γ η t) a.1 b.1 x*c.1 x ∂(γ η t).aB =
    ∫ x,a.1 x*bM (γ η t) b.1 c.1 x ∂(γ η t).aB:=λη=>by
  filter_upwards[hn η] with t ht a b c
  obtain ⟨γ₂,h2⟩:=ht
  have:=h2.fin
  exact iZ P (γ η t) γ₂ h2.line a b c
 refine ⟨l,u,v,S,hl,hS,hu,hv,huu,hvv,huv,λθ B hB=>?_⟩
 have hlim (b:aC n M) (w₁ w₂:aK g)
   (h₁:lapW g w₁=l•aL g w₁) (h₂:lapW g w₂=l•aL g w₂)
   (n₁:⟪aL g w₁,aL g w₁⟫_ℝ=1) (n₂:⟪aL g w₂,aL g w₂⟫_ℝ=1):=
  vI P g γ hγ.line S hS l (mulS b (iN g θ)) θ (smC b) (λx=>by
   change b.1 x*(iN g θ).1 x=_
   rw[mY]
   rfl) hn' hT B hB R Q hR hQ c hc w₁ w₂ h₁ h₂ n₁ n₂
 have hs (η χ:aC n M) :
   lE (aL g) (fvar g l χ) (xDer g l (c η) η χ (S η χ)) (aS g.aB (cW g η))
     (yCor g l (c η) R η) (c χ) u u =
    lE (aL g) (fvar g l χ) (xDer g l (c η) η χ (S η χ)) (aS g.aB (cW g η))
     (yCor g l (c η) R η) (c χ) v v ∧
    lE (aL g) (fvar g l χ) (xDer g l (c η) η χ (S η χ)) (aS g.aB (cW g η))
     (yCor g l (c η) R η) (c χ) u v=0:=by
  obtain ⟨T',t1,-,t3,t4⟩:=hsec η χ
  have e:T'=S η χ:=aHo λw=>(t1 w).unique (hS η χ w)
  rw[e] at t3 t4
  exact And.intro t3 t4
 have i1:=hM g θ (B u u) (symb g l θ u) (symb g l θ u)
 have i2:=hM g θ (B v v) (symb g l θ v) (symb g l θ v)
 have i3:=hM g θ (B u v) (symb g l θ u) (symb g l θ v)
 have z1:=rW (n:=n) g.aB (i1.sub i2) λb=>by
  have k1:=hlim b u u hu hu huu huu
  have k2:=hlim b v v hv hv hvv hvv
  have k3:=aF8 (k1.congr λN=>(hs _ _).1) k2
  rw[lQ,lQ] at k3
  have j (β:Lp ℝ 1 g.aB) (f:Lp ℝ 2 g.aB) :
    aAx (λx=>b.1 x^2*fY g θ β f f x) g.aB:=
   (hM g θ β f f).bdd_mul (c:=‖smC b^2‖)
    (smC b^2).continuous.aestronglyMeasurable
    (aGj λx=>(smC b^2).norm_coe_le_norm x)
  have e:=aDg (j (B u u) (symb g l θ u)) (j (B v v) (symb g l θ v))
  refine (aDa (aGj λx=>?_)).trans (e.trans (by linarith))
  exact mul_sub _ _ _
 have z2:=rW (n:=n) g.aB i3 λb=>by
  have k1:=hlim b u v hu hv huu hvv
  have k3:=aF8 (k1.congr λN=>(hs _ _).2) aF7
  rw[lQ] at k3
  linarith
 filter_upwards[z1,z2] with x h1 h2
 exact ⟨sub_eq_zero.1 h1,h2⟩
end OMA.aG
end
section
namespace OMA.aG
lemma uI{a b c d:ℝ}(r1:a*c-b*d=0)(r2:c^2-d^2-(a^2-b^2)=0)(r3:a*d+b*c=0)(r4:c*d-a*b=0):a=0∧c=0∧b=0∧d=0:=by
 have e1:(a^2+b^2)*(c^2+d^2)=0:=by linear_combination (a*c-b*d)*r1+(a*d+b*c)*r3
 have e2:(a^2+b^2)^2=(c^2+d^2)^2:=by linear_combination -(c^2-d^2+(a^2-b^2))*r2-4*(c*d+a*b)*r4
 have e3:a^2+b^2=c^2+d^2:=
  (pow_left_inj₀ (by positivity) (by positivity) aFa).1 e2
 rw[←e3] at e1
 have e4:a^2+b^2=0:=mul_self_eq_zero.1 e1
 rw[e4] at e3
 have ha:=aEz a
 have hb:=aEz b
 have hc:=aEz c
 have hd:=aEz d
 exact ⟨aEo aFa |>.1 (by linarith),aEo aFa |>.1 (by linarith),
  aEo aFa |>.1 (by linarith),aEo aFa |>.1 (by linarith)⟩
lemma xU{a0 a1 a2 b0 b1 b2 p0 p1 p2 q0 q1 q2:ℝ}(h1:∀ t:ℝ,(1+t^2)*(p0+p1*t+p2*t^2)+(a0+a1*t+a2*t^2)^2=(b0+b1*t+b2*t^2)^2)(h2:∀ t:ℝ,(1+t^2)*(q0+q1*t+q2*t^2)+(a0+a1*t+a2*t^2)*(b0+b1*t+b2*t^2)=0):a0=a2∧a1=0∧b0=b2∧b1=0:=by
 have e0:=h1 0
 have e1:=h1 1
 have e2:=h1 (-1)
 have e3:=h1 2
 have e4:=h1 (-2)
 have k0:=h2 0
 have k1:=h2 1
 have k2:=h2 (-1)
 have k3:=h2 2
 have k4:=h2 (-2)
 ring_nf at e0 e1 e2 e3 e4 k0 k1 k2 k3 k4
 obtain ⟨h3,h4,h5,h6⟩:=uI (a:=a0-a2) (b:=b0-b2) (c:=a1) (d:=b1)
  (by linarith) (by linarith) (by linarith) (by linarith)
 exact ⟨sub_eq_zero.1 h3,h4,sub_eq_zero.1 h5,h6⟩
variable {V:Type*}[aA7 V][Module ℝ V]
lemma tO(Q f h A D:aHk ℝ V)(hQ:∀ x,x≠0→0< Q x x)(sQ:∀ x y,Q x y=Q y x)(sf:∀ x y,f x y=f y x)(sh:∀ x y,h x y=h y x)(h1:∀ x,Q x x*(Q x x*A x x+f x x*f x x)=Q x x*(h x x*h x x))(h2:∀ x,Q x x*(Q x x*D x x+f x x*h x x)=0):∃ α β:ℝ,∀ x,f x x=α*Q x x∧h x x=β*Q x x:=by
 by_cases hV:∃ x:V,x≠0
 swap
 ·push Not at hV
  exact ⟨0,0,λx=>by simp[hV x]⟩
 obtain ⟨e₀,he₀⟩:=hV
 have hq₀:=hQ e₀ he₀
 have key (e r:V) (he:Q e e=1) (hr:Q r r=1) (her:Q e r=0) :
   f e e=f r r∧f e r=0∧h e e=h r r∧h e r=0:=by
  have ex (G:aHk ℝ V) (t:ℝ) :
    G (e+t•r) (e+t•r)=G e e+(G e r+G r e)*t+G r r*t^2:=by
   simp only[map_add,map_smul,aHn,aHw,aEv]
   ring
  have hq (t:ℝ):Q (e+t•r) (e+t•r)=1+t^2:=by
   rw[ex,he,hr,sQ r e,her]
   ring
  have hne (t:ℝ):(1+t^2:ℝ)≠0:=by positivity
  obtain ⟨c1,c2,c3,c4⟩:=xU (a0:=f e e) (a1:=f e r+f r e) (a2:=f r r)
   (b0:=h e e) (b1:=h e r+h r e) (b2:=h r r) (p0:=A e e) (p1:=A e r+A r e)
   (p2:=A r r) (q0:=D e e) (q1:=D e r+D r e) (q2:=D r r) (λt=>by
    have:=aE9 (by rw[hq];exact hne t) (h1 (e+t•r))
    rw[hq,ex,ex,ex] at this
    linear_combination this) (λt=>by
    have:=(mul_eq_zero.1 (h2 (e+t•r))).resolve_left (by rw[hq];exact hne t)
    rw[hq,ex,ex,ex] at this
    linear_combination this)
  rw[sf r e] at c2
  rw[sh r e] at c4
  exact ⟨c1,by linarith,c3,by linarith⟩
 let s₀:=(√(Q e₀ e₀))⁻¹
 have norm1 (x:V) (hx:0< Q x x):Q ((√(Q x x))⁻¹•x) ((√(Q x x))⁻¹•x)=1:=by
  simp only[map_smul,aHw,aEv]
  have h3:=aJo hx.le
  have h4:√(Q x x)≠0:=(Real.sqrt_pos.2 hx).ne'
  field_simp
  rw[sq,h3]
 let e:=s₀•e₀
 have he:Q e e=1:=norm1 e₀ hq₀
 refine ⟨f e e,h e e,λx=>?_⟩
 let r:=x-Q e x•e
 have hx:x=Q e x•e+r:=by simp only[r];abel
 have her:Q e r=0:=by
  simp only[r,map_sub,map_smul,aEv,he]
  ring
 have ex (G:aHk ℝ V) (sG:∀ x y,G x y=G y x) :
   G x x=Q e x^2*G e e+2*Q e x*G e r+G r r:=by
  conv_lhs=>rw[hx]
  simp only[map_add,map_smul,aHn,aHw,aEv,sG r e]
  ring
 by_cases hr0:r=0
 ·rw[ex f sf,ex h sh,ex Q sQ,hr0,he]
  simp only[map_zero,mul_one,mul_zero,aBu]
  constructor<;>ring
 ·have hr:=hQ r hr0
  have hk:(√(Q r r))⁻¹*(√(Q r r))⁻¹*Q r r=1:=by rw[←mul_inv,aJo hr.le,aDi hr.ne']
  have h4:√(Q r r)≠0:=(Real.sqrt_pos.2 hr).ne'
  obtain ⟨c1,c2,c3,c4⟩:=key e ((√(Q r r))⁻¹•r) he (norm1 r hr) (by rw[map_smul,her,aEx])
  simp only[map_smul,aHw,aEv] at c1 c2 c3 c4
  have d2:=(mul_eq_zero.1 c2).resolve_left (inv_ne_zero h4)
  have d4:=(mul_eq_zero.1 c4).resolve_left (inv_ne_zero h4)
  have d1:f r r=f e e*Q r r:=by
   rw[c1]
   linear_combination -(f r r)*hk
  have d3:h r r=h e e*Q r r:=by
   rw[c3]
   linear_combination -(h r r)*hk
  rw[ex f sf,ex h sh,ex Q sQ,d1,d2,d3,d4,her,he]
  constructor<;>ring
end OMA.aG
end
section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
lemma qZ{Φ:aC n M→ M→ℝ}(h:∀ u v (s:ℝ) x,Φ (u+s•v) x=Φ u x+s*Φ v x){ι:Type*}[aAs ι](ϑ:ι→ aC n M)(ξ:ι→ℝ)(x:M):bG Φ (∑ i,ξ i•ϑ i) (∑ i,ξ i•ϑ i) x=∑ i,∑ j,ξ i*ξ j*bG Φ (ϑ i) (ϑ j) x:=by
 have hz:Φ 0 x=0:=by
  have h1:=h 0 0 1 x
  rw[aEm,aBu] at h1
  linarith
 have hs (v) (s:ℝ):Φ (s•v) x=s*Φ v x:=by
  have h1:=h 0 v s x
  rwa[aFc,hz,aFc] at h1
 have ha (u v):Φ (u+v) x=Φ u x+Φ v x:=by
  have h1:=h u v 1 x
  rwa[aEm,one_mul] at h1
 let L:aC n M →ₗ[ℝ] ℝ:=
  {toFun:=λv=>Φ v x
   map_add':=ha
   map_smul':=λs v=>hs v s }
 have hL (v):Φ v x=L v:=rfl
 let E:aC n M →ₗ[ℝ] ℝ:=
  {toFun:=λv=>v.1 x
   map_add':=λ_ _=>rfl
   map_smul':=λ_ _=>rfl }
 have hE (v:aC n M):v.1 x=E v:=rfl
 let D:aC n M →ₗ[ℝ] aC n M →ₗ[ℝ] ℝ:=
  aHt ℝ (λu v=>L (mulS u v)-E u*L v-E v*L u)
   (λu u' v=>by
    have e:mulS (u+u') v=mulS u v+mulS u' v:=
     aK8 (funext λy=>add_mul (u.1 y) (u'.1 y) (v.1 y))
    rw[e,map_add,map_add,map_add]
    ring)
   (λs u v=>by
    have e:mulS (s•u) v=s•mulS u v:=
     aK8 (funext λy=>mul_assoc s (u.1 y) (v.1 y))
    rw[e,map_smul,map_smul,map_smul]
    simp only[aEv]
    ring)
   (λu v v'=>by
    have e:mulS u (v+v')=mulS u v+mulS u v':=
     aK8 (funext λy=>mul_add (u.1 y) (v.1 y) (v'.1 y))
    rw[e,map_add,map_add,map_add]
    ring)
   (λs u v=>by
    have e:mulS u (s•v)=s•mulS u v:=
     aK8 (funext λy=>mul_left_comm (u.1 y) s (v.1 y))
    rw[e,map_smul,map_smul,map_smul]
    simp only[aEv]
    ring)
 have hD (u v):bG Φ u v x=D u v:=rfl
 rw[hD]
 simp only[hD,aDy,map_smul,LinearMap.sum_apply,aHw,aEv,aGr]
 rw[aGv]
 exact aGw rfl λi _=>aGw rfl λj _=>by ring
def pP(g:Ku n M)(θ θ':aC n M)(x:M) :
  ℝ:=-(1/2)*bG (n:=n) (λv:aC n M=>aJ g v.1) θ θ' x
lemma uJ(g:Ku n M){ι:Type*}[aAs ι](ϑ:ι→ aC n M)(ξ:ι→ℝ)(x:M):bA g (∑ i,ξ i•ϑ i) x=∑ i,∑ j,ξ i*ξ j*pP g (ϑ i) (ϑ j) x:=by
 rw[bA,qZ (Φ:=λv=>aJ g v.1) (jF g).lin]
 simp only[pP,aGr]
 exact aGw rfl λi _=>aGw rfl λj _=>by ring
def symP(g:Ku n M)[aB1 g.aB](l:ℝ)(θ θ':aC n M):aK g →L[ℝ] Lp ℝ 2 g.aB:=
 fvar g l (mulS θ θ')-(aS g.aB (smC θ)).comp (fvar g l θ') -
  (aS g.aB (smC θ')).comp (fvar g l θ)
lemma wG(P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](l:ℝ)(θ θ' v:aC n M):symP g l θ θ' (toW g v)=cL2 g.aB (kM g l (mulS θ θ') v-smC θ*kM g l θ' v-smC θ'*kM g l θ v):=by
 change fvar g l (mulS θ θ') (toW g v)-aS g.aB (smC θ) (fvar g l θ' (toW g v)) -
  aS g.aB (smC θ') (fvar g l θ (toW g v))=_
 rw[jA P,jA P,jA P,dS,dS,map_sub,map_sub]
lemma yP(P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](l:ℝ){ι:Type*}[aAs ι](ϑ:ι→ aC n M)(ξ:ι→ℝ)(w:aK g):symb g l (∑ i,ξ i•ϑ i) w=∑ i,∑ j,(ξ i*ξ j)•symP g l (ϑ i) (ϑ j) w:=by
 have h0 (θ:aC n M):symb g l θ=symP g l θ θ:=
  aFw λw=>by
   change fvar g l (mulS θ θ) w-(2:ℝ)•aS g.aB (smC θ) (fvar g l θ w) =
    fvar g l (mulS θ θ) w-aS g.aB (smC θ) (fvar g l θ w) -
     aS g.aB (smC θ) (fvar g l θ w)
   rw[two_smul]
   abel
 have h:symb g l (∑ i,ξ i•ϑ i)=∑ i,∑ j,(ξ i*ξ j)•symP g l (ϑ i) (ϑ j):=by
  refine dJ g λv=>?_
  rw[h0,wG P]
  simp only[_root_.sum_apply,_root_.smul_apply,wG P,←map_smul,←aDy]
  refine aC0 _ (aG7 λx=>?_)
  have e:=qZ (Φ:=λη=>kM g l η v) (nO g l v).lin ϑ ξ x
  refine e.trans ?_
  simp only[aG6,aGu,aGa,aEv]
  rfl
 rw[h]
 simp only[_root_.sum_apply,_root_.smul_apply]
end OMA.aG
end
section
namespace OMA.aG
lemma uK{W F ι:Type*}[aBb W][aBc ℝ W][aBb F][aBc ℝ F][aAs ι](B:ι→ ι→ W →L[ℝ] W →L[ℝ] F)(c:ι→ ι→ℝ):∃ B':W →L[ℝ] W →L[ℝ] F,∀ w w',B' w w'=∑ i,∑ j,c i j•B i j w w':=
 ⟨∑ i,∑ j,c i j•B i j,λw w'=>by simp only[aG4,aG3]⟩
end OMA.aG
end
section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
lemma wH{p:aAn}[Fact (1≤ p)](μ:aB9 M){ι:Type*}(s:aAr ι)(c:ι→ℝ)(f:ι→ Lp ℝ p μ):∀ᵐ x ∂μ,(∑ i∈s,c i•f i:Lp ℝ p μ) x=∑ i∈s,c i*f i x:=by
 classical
 induction s using aGp with
 | empty =>
  filter_upwards[Lp.coeFn_zero ℝ p μ] with x hx
  rw[Finset.sum_empty,Finset.sum_empty,hx]
  rfl
 | insert i s hi ih =>
  rw[aGz hi]
  filter_upwards[ih,aHz (c i•f i) (∑ i∈s,c i•f i),aI0 (c i) (f i)]
   with x h1 h2 h3
  rw[h2,aJf,h1,h3,aGz hi]
  rfl
set_option maxHeartbeats 1600000 in
lemma wX (P:Cutoffs n M) (g:Ku n M) [aB1 g.aB] (l:ℝ)
  (γ:aC n M→ℝ→ Ku n M)
  [∀ η t,aB1 (γ η t).aB]
  (hγ:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((γ η t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z))
  (S:aC n M→ aC n M→ aC n M →ₗ[ℝ] C(M,ℝ))
  (hS:∀ η p q,aAu (λt=>cS g (γ η t) p q) (S η p q) 0) (u v:aK g)
  (hid:∀ (θ:aC n M) (B:aK g →L[ℝ] aK g →L[ℝ] Lp ℝ 1 g.aB),(∀ p q,B (toW g p) (toW g q)=cL1 g.aB (fK g l S θ θ p q))→∀ᵐ x ∂g.aB,fY g θ (B u u) (symb g l θ u) (symb g l θ u) x=fY g θ (B v v) (symb g l θ v) (symb g l θ v) x∧fY g θ (B u v) (symb g l θ u) (symb g l θ v) x=0)
  {ι:Type*} [aAs ι] (ϑ:ι→ aC n M) :
  ∃ B:ι→ ι→ aK g →L[ℝ] aK g →L[ℝ] Lp ℝ 1 g.aB,
   ∀ᵐ x ∂g.aB,∀ ξ:ι→ℚ,
    let q:=∑ i,∑ j,(ξ i*ξ j:ℝ)*pP g (ϑ i) (ϑ j) x
    let s:=λw=>∑ i,∑ j,(ξ i*ξ j:ℝ)*symP g l (ϑ i) (ϑ j) w x
    let β:=λw w'=>∑ i,∑ j,(ξ i*ξ j:ℝ)*B i j w w' x
    q*(q*β u u+s u*s u)=q*(q*β v v+s v*s v)∧q*(q*β u v+s u*s v)=0:=by
 choose B hB using λi j=>wW P g γ hγ S hS l (ϑ i) (ϑ j)
 refine ⟨B,ae_all_iff.2 λξ=>?_⟩
 let θ:=∑ i,(ξ i:ℝ)•ϑ i
 obtain ⟨Bξ,hBξ⟩:=uK (W:=aK g) (F:=Lp ℝ 1 g.aB) B
  (λi j=>(ξ i*ξ j:ℝ))
 have h1:=hid θ Bξ λp q=>by
  rw[hBξ]
  simp only[hB,←map_smul,←aDy]
  refine aC0 _ (aG7 λx=>?_)
  have e:=qZ (Φ:=λη=>phi g l S p q η) (mZ g γ hγ S hS l p q).lin ϑ
   (λi=>(ξ i:ℝ)) x
  refine aGi ?_ (e.symm.trans ?_)
  ·simp only[aG6,aGu,aGa,aEv]
   rfl
  ·rfl
 have h2 {p:aAn} [Fact (1≤ p)] (f:ι→ ι→ Lp ℝ p g.aB) :
   ∀ᵐ x ∂g.aB,(∑ i,∑ j,(ξ i*ξ j:ℝ)•f i j:Lp ℝ p g.aB) x =
    ∑ i,∑ j,(ξ i*ξ j:ℝ)*f i j x:=by
  have h3:=wH g.aB aH4 (λa:ι×ι=>(ξ a.1*ξ a.2:ℝ))
   (λa=>f a.1 a.2)
  filter_upwards[h3] with x hx
  rw[aH6,aH6] at hx
  exact hx
 filter_upwards[h1,h2 (λi j=>B i j u u),h2 (λi j=>B i j v v),h2 (λi j=>B i j u v),
  h2 (λi j=>symP g l (ϑ i) (ϑ j) u),h2 (λi j=>symP g l (ϑ i) (ϑ j) v)]
  with x k1 k2 k3 k4 k5 k6
 rw[hBξ,hBξ,hBξ,yP P,yP P] at k1
 simp only[fY] at k1
 rw[k2,k3,k4,k5,k6,uJ] at k1
 exact k1
end OMA.aG
end
section
namespace OMA.aG
lemma uL{ι:Type*}[aAs ι](q f h A A' D:ι→ ι→ℝ)
  (sq:∀ i j,q i j=q j i) (sf:∀ i j,f i j=f j i) (sh:∀ i j,h i j=h j i)
  (hq:∀ ξ:ι→ℝ,ξ≠0→0< ∑ i,∑ j,ξ i*ξ j*q i j)
  (H:∀ ξ:ι→ℚ,let s:=λB:ι→ ι→ℝ=>∑ i,∑ j,(ξ i*ξ j:ℝ)*B i j
   s q*(s q*s A+s f*s f)=s q*(s q*s A'+s h*s h) ∧
    s q*(s q*s D+s f*s h)=0) :
  ∃ α β:ℝ,∀ i j,f i j=α*q i j∧h i j=β*q i j:=by
 classical
 let s (B:ι→ ι→ℝ) (ξ:ι→ℝ):ℝ:=∑ i,∑ j,(ξ i*ξ j:ℝ)*B i j
 have hs (B):aAh (s B):=by fun_prop
 have hd:aAl fun (ξ:ι→ℚ) i=>(ξ i:ℝ):=
  DenseRange.piMap λ_=>Rat.denseRange_cast
 have h1 (ξ:ι→ℝ):s q ξ*(s q ξ*s A ξ+s f ξ*s f ξ) =
   s q ξ*(s q ξ*s A' ξ+s h ξ*s h ξ):=
  hd.induction_on ξ (aDk ((hs q).mul (((hs q).mul (hs A)).add ((hs f).mul (hs f)))) ((hs q).mul (((hs q).mul (hs A')).add ((hs h).mul (hs h))))) λξ=>(H ξ).1
 have h2 (ξ:ι→ℝ):s q ξ*(s q ξ*s D ξ+s f ξ*s h ξ)=0:=
  hd.induction_on ξ (aDk ((hs q).mul (((hs q).mul (hs D)).add ((hs f).mul (hs h)))) aCa) λξ=>(H ξ).2
 let L (B:ι→ ι→ℝ):aHk ℝ (ι→ℝ):=Matrix.toBilin' (aIi B)
 have hL (B x y):L B x y=∑ i,∑ j,x i*B i j*y j:=Matrix.toBilin'_apply _ _ _
 have hLs (B x):L B x x=s B x:=by
  rw[hL]
  exact aGw rfl λi _=>aGw rfl λj _=>by ring
 have hsym (B:ι→ ι→ℝ) (hB:∀ i j,B i j=B j i) (x y):L B x y=L B y x:=by
  rw[hL,hL,aGv]
  exact aGw rfl λi _=>aGw rfl λj _=>by rw[hB];ring
 have hsub (x):L (λi j=>A i j-A' i j) x x=s A x-s A' x:=by
  rw[hLs]
  simp only[s,mul_sub,aH3]
 obtain ⟨α,β,hab⟩:=tO (L q) (L f) (L h) (L λi j=>A i j-A' i j) (L D)
  (λx hx=>by rw[hLs];exact hq x hx) (hsym q sq) (hsym f sf) (hsym h sh)
  (λx=>by rw[hsub,hLs,hLs,hLs];linear_combination h1 x)
  (λx=>by rw[hLs,hLs,hLs,hLs];exact h2 x)
 have hE (B) (i j):L B (aJh i 1) (aJh j 1)=B i j:=
  Matrix.toBilin'_single _ _ _
 have pol (B C:ι→ ι→ℝ) (hB:∀ i j,B i j=B j i) (hC:∀ i j,C i j=C j i) (a:ℝ)
   (hBC:∀ x,L B x x=a*L C x x) (i j):B i j=a*C i j:=by
  have e (G:ι→ ι→ℝ) (hG:∀ i j,G i j=G j i) :
    L G (aJh i 1+aJh j 1) (aJh i 1+aJh j 1) =
     G i i+G j j+2*G i j:=by
   simp only[map_add,aHn,hE]
   rw[hG j i]
   ring
  have k1:=hBC (aJh i 1+aJh j 1)
  have k2:=hBC (aJh i 1)
  have k3:=hBC (aJh j 1)
  rw[e B hB,e C hC] at k1
  rw[hE,hE] at k2 k3
  linarith
 exact ⟨α,β,λi j=>⟨pol f q sf sq α (λx=>(hab x).1) i j,
  pol h q sh sq β (λx=>(hab x).2) i j⟩⟩
end OMA.aG
end
section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OMA.aG
open OMA.aF OMA.aI
variable {n:ℕ}{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA n) M][aB2 (𝓘(ℂ,aA n)) ∞ M][aB8 M][aA8 M]
def dxi(i:Fin n×Fin 2):aA n →L[ℝ] ℝ:=
 aHx ((aD n).coord i)
lemma xB(i k:Fin n×Fin 2):dxi i (aD n k)=if k=i then 1 else 0:=by
 change (aD n).coord i (aD n k)=_
 rw[Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
def xV(i j:Fin n×Fin 2):RMat n:=
 aE (hermitianize ((dxi i).smulRight (dxi j)+(dxi j).smulRight (dxi i)))
lemma zD(D:aZ n)(hD:∀ u v,D u v=D v u):aE (hermitianize D)=∑ i,∑ j,(1/2*D (aD n i) (aD n j))•xV i j:=by
 let b:=aD n
 let F (i j:Fin n×Fin 2):aZ n:=(dxi i).smulRight (dxi j)+(dxi j).smulRight (dxi i)
 have h1:D=∑ i,∑ j,(1/2*D (b i) (b j))•F i j:=by
  refine aFt (b.ext λk=>?_)
  refine aFt (b.ext λl=>?_)
  change D (b k) (b l)=(∑ i,∑ j,(1/2*D (b i) (b j))•F i j) (b k) (b l)
  simp only[_root_.sum_apply,_root_.smul_apply,F,_root_.add_apply,aG2,aEv]
  simp only[b,xB,mul_add,aGt,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,one_mul,Finset.sum_ite_irrel,aGx,Finset.sum_ite_eq,aGq,if_true]
  rw[hD (aD n l)]
  ring
 have h2:hermitianize D=∑ i,∑ j,(1/2*D (b i) (b j))•hermitianize (F i j):=by
  conv_lhs=>rw[h1]
  simp only[aDy,map_smul]
 ext k l
 change hermitianize D (b k) (b l)=_
 rw[h2]
 simp only[Matrix.sum_apply,aIk,_root_.sum_apply,_root_.smul_apply]
 rfl
lemma tP{f k:aA n→ℝ}{z:aA n}{i j:Fin n×Fin 2}(hf:f =ᶠ[𝓝 z] dxi i)(hk:k =ᶠ[𝓝 z] dxi j):cA f k z=xV i j:=by
 rw[cA,hf.fderiv_eq,hk.fderiv_eq,aFx,aFx]
 rfl
lemma gO{f:aA n→ℝ}{z:aA n}{i:Fin n×Fin 2}(hf:f =ᶠ[𝓝 z] dxi i):aH f z=0:=by
 have h1:aAf ℝ ∞ f z:=(dxi i).contDiff.contDiffAt.congr_of_eventuallyEq hf
 have h2:aCp ℝ (aCp ℝ f) z=0:=by
  have h3:aCp ℝ f =ᶠ[𝓝 z] λ_=>dxi i:=by
   have h4:aCp ℝ f =ᶠ[𝓝 z] aCp ℝ (dxi i):=hf.fderiv
   filter_upwards[h4] with y hy
   rw[hy,aFx]
  rw[h3.fderiv_eq]
  exact (aD1 (dxi i) z).fderiv
 rw[←bE h1,aV,h2,map_zero]
 rfl
def lF(c:M)(S:Set M)(ϑ:Fin n×Fin 2→ aC n M):Prop:=
 ∀ x∈S,∀ i,(ϑ i).1∘ (aBy (aA n) c).symm =ᶠ[𝓝 (aBy (aA n) c x)] dxi i
lemma vJ(c:M){S:Set M}(hS:aAy S)(hc:S⊆(aBy (aA n) c).source):∃ ϑ:Fin n×Fin 2→ aC n M,lF c S ϑ:=by
 let I:=𝓘(ℝ,aA n)
 let:aB2 I ∞ M:=gB
 let e:=aBy (aA n) c
 obtain ⟨U,hU,hSU,hUe⟩:=normal_exists_closure_subset hS e.open_source hc
 obtain ⟨f,h1,h0,-⟩:=exists_contMDiffMap_one_nhds_of_subset_interior (n:=⊤) I hS
  (hSU.trans (interior_maximal aF5 hU))
 have hsm (i:Fin n×Fin 2):ContMDiff I 𝓘(ℝ,ℝ) ∞ λx=>f x*dxi i (e x):=λx=>by
  by_cases hx:x∈closure U
  ·have k1:ContMDiffAt I I ∞ e x:=(contMDiffOn_chart (I:=I) (x:=c)).contMDiffAt
    (e.open_source.mem_nhds (hUe hx))
   have k2:ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (λx=>dxi i (e x)) x:=
    ((dxi i).contDiff.contMDiff.contMDiffAt).comp x k1
   exact (f.contMDiff.contMDiffAt).mul k2
  ·refine (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
   filter_upwards[isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
   rw[h0 y hy,zero_mul]
 refine ⟨λi=>⟨λx=>f x*dxi i (e x),λc' =>
  ((hsm i).comp_contMDiffOn (aC5 (I:=I) (x:=c'))).contDiffOn⟩,
  λx hx i=>?_⟩
 have hxe:=hc hx
 have h2:∀ᶠ y in 𝓝 x,f y=1:=h1.filter_mono (nhds_le_nhdsSet hx)
 have h3:aBh e.symm (𝓝 (e x)) (𝓝 x):=by
  have:=e.symm.continuousAt (e.map_source hxe)
  rwa[aAi,e.left_inv hxe] at this
 filter_upwards[h3.eventually h2,e.open_target.mem_nhds (e.map_source hxe)] with z hz hzt
 change f (e.symm z)*dxi i (e (e.symm z))=dxi i z
 rw[hz,one_mul,e.right_inv hzt]
lemma wY{c x:M}{S:Set M}(hx:x∈S)(hc:S⊆(aBy (aA n) c).source){ϑ:Fin n×Fin 2→ aC n M}(h:lF c S ϑ){Φ:aC n M→ M→ℝ}{K:RMat n}(hΦ:∀ v,Φ v x=(K*aH (v.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)).trace)(i j:Fin n×Fin 2):bG Φ (ϑ i) (ϑ j) x=(K*xV i j).trace:=by
 let e:=(aBy (aA n) c).symm
 let z:=aBy (aA n) c x
 have hz:z∈(aBy (aA n) c).target:=(aBy (aA n) c).map_source (hc hx)
 have hd (k):aAf ℝ ∞ ((ϑ k).1∘ e) z:=
  ((ϑ k).2 c).contDiffAt ((aBy (aA n) c).open_target.mem_nhds hz)
 have h1:aH ((mulS (ϑ i) (ϑ j)).1∘ e) z=xV i j:=by
  refine (gH (f:=(ϑ i).1∘ e) (k:=(ϑ j).1∘ e) (hd i) (hd j)).trans ?_
  rw[gO (h x hx i),gO (h x hx j),tP (h x hx i) (h x hx j),aEx,aEx,aFc,aFc]
 rw[bG,hΦ,hΦ (ϑ i),hΦ (ϑ j),h1,gO (h x hx i),gO (h x hx j),Matrix.mul_zero,aIs,mul_zero,mul_zero,aF4,aF4]
lemma oH{c x:M}{S:Set M}(hx:x∈S)(hc:S⊆(aBy (aA n) c).source){ϑ:Fin n×Fin 2→ aC n M}(h:lF c S ϑ){Φ:aC n M→ M→ℝ}{K:RMat n}(hΦ:∀ v,Φ v x=(K*aH (v.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)).trace)(D:aZ n)(hD:∀ u v,D u v=D v u):∑ i,∑ j,(1/2*D (aD n i) (aD n j))*bG Φ (ϑ i) (ϑ j) x=(K*aE (hermitianize D)).trace:=by
 rw[zD D hD]
 simp only[wY hx hc h hΦ,Matrix.mul_sum,Matrix.trace_sum,aIf,aIq,aEv]
lemma rA(g:Ku n M){c x:M}(hx:x∈(aBy (aA n) c).source):(aE (g.metric c (aBy (aA n) c x)))⁻¹*aE (g.metric c (aBy (aA n) c x))=1:=by
 have hz:=(aBy (aA n) c).map_source hx
 exact aIg _
  (aN (g.symmetric c _ hz) (g.positive c _ hz)).det_pos.ne'.isUnit
lemma nT:(1:RMat n).trace=2*n:=by
 rw[Matrix.trace_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
 push_cast
 ring
lemma yQ(g:Ku n M)(l:ℝ)(v:aC n M){c x:M}(hx:x∈(aBy (aA n) c).source):∃ K:RMat n,(∀ η:aC n M,kM g l η v x=(K*aH (η.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)).trace)∧(K*aE (g.metric c (aBy (aA n) c x))).trace=((n:ℝ)-1)/2*aJ g v.1 x-l*n/2*v.1 x:=by
 let e:=aBy (aA n) c
 let G:=aE (g.metric c (e x))
 let A:=G⁻¹
 let H:=aH (v.1∘ e.symm) (e x)
 have hAG:A*G=1:=rA g hx
 have hv:aJ g v.1 x=-(A*H).trace/2:=cM g v.2 c x hx
 refine ⟨((-(1/8:ℝ)*(A*H).trace)•A+(1/4:ℝ)•(A*H*A))-(l/4*v.1 x)•A,λη=>?_,?_⟩
 ·have e1:bM g η.1 v.1 x=(((-(1/8:ℝ)*(A*H).trace)•A+(1/4:ℝ)•(A*H*A))*aH (η.1∘ e.symm) (e x)).trace:=
   (aC1 (lZ g η.2 v.2) x).trans (dL g v.2 η.2 c x hx)
  have e2:aJ g η.1 x=-(A*aH (η.1∘ e.symm) (e x)).trace/2:=
   cM g η.2 c x hx
  change bM g η.1 v.1 x-l*(-(1/2:ℝ)*aJ g η.1 x*v.1 x)=_
  rw[e1,e2,aIm,aIr,aIl (l/4*v.1 x),aIq,aEv]
  ring
 ·change (_*G).trace=_
  have h3:A*H*A*G=A*H:=by rw[aIb,hAG,aIe]
  rw[aIm,aI3,aIl,aIl,aIl,h3,hAG,aIr,aIo,aIq,aIq,aIq,nT,hv]
  simp only[aEv]
  ring
lemma rX(g:Ku n M){c x:M}(hx:x∈(aBy (aA n) c).source)(η:aC n M):cW g η x=(((1/4:ℝ)•(aE (g.metric c (aBy (aA n) c x)))⁻¹)*aH (η.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)).trace:=by
 change -(1/2:ℝ)*aJ g η.1 x=_
 rw[cM g η.2 c x hx,aIl,aIq,aEv]
 ring
lemma aA0(g:Ku n M)(θ θ':aC n M)(x:M) :
  pP g θ θ' x=bG (n:=n)
   (λv:aC n M=>(cW g v:M→ℝ)) θ θ' x:=by
 change -(1/2)*(aJ g (mulS θ θ').1 x-θ.1 x*aJ g θ'.1 x-θ'.1 x*aJ g θ.1 x)=-(1/2:ℝ)*aJ g (mulS θ θ').1 x -
   θ.1 x*(-(1/2:ℝ)*aJ g θ'.1 x)-θ'.1 x*(-(1/2:ℝ)*aJ g θ.1 x)
 ring
lemma yR(P:Cutoffs n M)(c:M){f:aA n→ℝ}(hf:aAj f (aBy (aA n) c).target):∃ a:C(M,ℝ),∀ x,a x=P.χ c x*f (aBy (aA n) c x):=by
 let e:=aBy (aA n) c
 refine ⟨⟨λx=>P.χ c x*f (e x),continuous_iff_continuousAt.2 λx=>?_⟩,λx=>rfl⟩
 by_cases hx:x∈aF9 (P.χ c)
 ·have hxe:=P.supp c hx
  exact (P.smooth c).continuous.continuousAt.mul (((hf.comp e.continuousOn e.mapsTo).continuousAt (e.open_source.mem_nhds hxe)))
 ·refine (aC6 (y:=(0:ℝ))).congr ?_
  filter_upwards[(aDl _).isOpen_compl.mem_nhds hx] with y hy
  change 0=P.χ c y*_
  rw[aD3 hy,zero_mul]
set_option maxHeartbeats 800000 in
lemma xC (P:Cutoffs n M) (g:Ku n M) [aB1 g.aB] (l:ℝ)
  {c:M} {ϑ:Fin n×Fin 2→ aC n M}
  (h:lF c (aF9 (P.χ c)) ϑ) (D:aA n→ aZ n)
  (hDc:aAj D (aBy (aA n) c).target)
  (hDs:∀ z∈(aBy (aA n) c).target,∀ u v,D z u v=D z v u)
  (T:aK g →L[ℝ] Lp ℝ 2 g.aB) (T₀:aC n M→ C(M,ℝ))
  (hT:∀ v,T (toW g v)=cL2 g.aB (T₀ v))
  (hK:∀ v,∀ x∈aF9 (P.χ c),∀ K:RMat n,(∀ η:aC n M,kM g l η v x=(K*aH (η.1∘ (aBy (aA n) c).symm) (aBy (aA n) c x)).trace)→(K*aE (g.metric c (aBy (aA n) c x))).trace=((n:ℝ)-1)/2*aJ g v.1 x-l*n/2*v.1 x→ T₀ v x=(K*aE (hermitianize (D (aBy (aA n) c x)))).trace)
  (w:aK g):∀ᵐ x ∂g.aB,P.χ c x*T w x=P.χ c x*∑ i,∑ j,
   (1/2*D (aBy (aA n) c x) (aD n i) (aD n j)) *
    symP g l (ϑ i) (ϑ j) w x:=by
 have hc (i j:Fin n×Fin 2):aAj (λz=>1/2*D z (aD n i)
   (aD n j)) (aBy (aA n) c).target:=
  continuousOn_const.mul ((hDc.clm_apply aC8).clm_apply aC8)
 choose a ha using λi j=>yR P c (hc i j)
 let χ:C(M,ℝ):=⟨P.χ c,(P.smooth c).continuous⟩
 have e:(aS g.aB χ).comp T=∑ p:(Fin n×Fin 2)×(Fin n×Fin 2),
   (1:ℝ)•(aS g.aB (a p.1 p.2)).comp (symP g l (ϑ p.1) (ϑ p.2)):=by
  refine dJ g λv=>?_
  have k (d:C(M,ℝ)) (T:aK g →L[ℝ] Lp ℝ 2 g.aB) (w:aK g) :
   ((aS g.aB d).comp T) w=aS g.aB d (T w):=rfl
  simp only[_root_.sum_apply,_root_.smul_apply,k,wG P,hT,dS]
  simp only[←map_smul,←aDy]
  refine aC0 _ (aG7 λx=>?_)
  simp only[aG6,aGu,aGa,aEm,aG8,ha]
  rw[aH6]
  change P.χ c x*T₀ v x=∑ i,∑ j,P.χ c x*_ *
   bG (n:=n) (λη:aC n M=>(kM g l η v:M→ℝ))
    (ϑ i) (ϑ j) x
  by_cases hx:x∈aF9 (P.χ c)
  ·have hxe:=P.supp c hx
   obtain ⟨K,h1,h2⟩:=yQ g l v hxe
   rw[hK v x hx K h1 h2,←oH hx (P.supp c) h h1 _ (hDs _ ((aBy (aA n) c).map_source hxe))]
   simp only[aGr,mul_assoc]
  ·simp only[aD3 hx,zero_mul,aGx]
 have e2:aS g.aB χ (T w)=∑ p:(Fin n×Fin 2)×(Fin n×Fin 2),
   (1:ℝ)•aS g.aB (a p.1 p.2) (symP g l (ϑ p.1) (ϑ p.2) w):=by
  have:=aGc e w
  simp only[_root_.sum_apply,_root_.smul_apply] at this
  exact this
 have e3:=gD g.aB χ (T w)
 rw[e2] at e3
 filter_upwards[e3,wH g.aB aH4 (λ_=>(1:ℝ))
  (λp:(Fin n×Fin 2)×(Fin n×Fin 2) =>
   aS g.aB (a p.1 p.2) (symP g l (ϑ p.1) (ϑ p.2) w)),
  ae_all_iff.2 λp:(Fin n×Fin 2)×(Fin n×Fin 2) =>
   gD g.aB (a p.1 p.2) (symP g l (ϑ p.1) (ϑ p.2) w)] with x k1 k2 k3
 rw[k1] at k2
 refine k2.trans ?_
 rw[aH6,aGr]
 refine aGw rfl λi _=>?_
 rw[aGr]
 refine aGw rfl λj _=>?_
 rw[k3 (i,j),ha,one_mul]
 exact mul_assoc _ _ _
set_option maxHeartbeats 800000 in
lemma xW (P:Cutoffs n M) (g:Ku n M) [aB1 g.aB] {l:ℝ}
  {c:M} {ϑ:Fin n×Fin 2→ aC n M}
  (h:lF c (aF9 (P.χ c)) ϑ) {u:aK g} (hu:lapW g u=l•aL g u)
  (hs:∀ᵐ x ∂g.aB,x∈aF9 (P.χ c)→∃ α:ℝ,∀ i j,symP g l (ϑ i) (ϑ j) u x=α*pP g (ϑ i) (ϑ j) x)
  (η:aC n M):∀ᵐ x ∂g.aB,P.χ c x≠0 →
   n*fvar g l η u x=-(l*(cW g η x*aL g u x)):=by
 let e:=aBy (aA n) c
 have hη (z) (hz:z∈e.target):aAf ℝ ∞ (η.1∘ e.symm) z:=
  (η.2 c).contDiffAt (e.open_target.mem_nhds hz)
 let D:aA n→ aZ n:=λz=>aCp ℝ (aCp ℝ (η.1∘ e.symm)) z
 have hDs:∀ z∈e.target,∀ u v,D z u v=D z v u:=λz hz u v =>
  (hη z hz).isSymmSndFDerivAt (by
   rw[aE1]
   exact WithTop.coe_le_coe.mpr aDx) u v
 have hDc:aAj D e.target:=λz hz=>by
  have h1:aAf ℝ ∞ (aCp ℝ (η.1∘ e.symm)) z:=(hη z hz).fderiv_right (by simp)
  have h2:aAf ℝ 0 (aCp ℝ (aCp ℝ (η.1∘ e.symm))) z:=h1.fderiv_right (by simp)
  exact h2.continuousAt.continuousWithinAt
 have hDm (z) (hz:z∈e.target):aE (hermitianize (D z)) =
   aH (η.1∘ e.symm) z:=bE (hη z hz)
 have hGm (z) (hz:z∈e.target):aE (hermitianize (g.metric c z)) =
   (2:ℝ)•aE (g.metric c z):=by
  ext i j
  change g.metric c z (aD n i) (aD n j) +
   g.metric c z (mulI (aD n i)) (mulI (aD n j)) =
    2*g.metric c z (aD n i) (aD n j)
  rw[g.hermitian c z hz (aD n i) (aD n j)]
  ring
 let T:aK g →L[ℝ] Lp ℝ 2 g.aB:=((n:ℝ)-1)•lapW g-(l*n)•aL g
 have k1:=xC P g l h D hDc hDs (fvar g l η) (kM g l η) (jA P g l η)
  (λv x hx K hK _=>by rw[hK,hDm _ (e.map_source (P.supp c hx))]) u
 have k2:=xC P g l h (g.metric c) (g.smooth c).continuousOn (g.symmetric c) T
  (λv=>((n:ℝ)-1)•lapC g v-(l*n)•smC v) (λv=>by
   change ((n:ℝ)-1)•lapW g (toW g v)-(l*n)•aL g (toW g v)=_
   rw[kZ,cC,bB,eN,map_sub,map_smul,map_smul])
  (λv x hx K _ hK=>by
   rw[hGm _ (e.map_source (P.supp c hx)),aIf,aIq,hK,aEv]
   change ((n:ℝ)-1)*aJ g v.1 x-l*n*v.1 x=_
   ring) u
 have hTu:T u=(-l)•aL g u:=by
  change ((n:ℝ)-1)•lapW g u-(l*n)•aL g u=_
  rw[hu,aEw,←sub_smul]
  congr 1
  ring
 rw[hTu] at k2
 filter_upwards[k1,k2,hs,aI0 (-l) (aL g u)] with x e1 e2 e3 e4 hx
 have hxt:x∈aF9 (P.χ c):=subset_tsupport _ hx
 have hxe:=P.supp c hxt
 obtain ⟨α,hα⟩:=e3 hxt
 have key (D:aZ n) (hD:∀ u v,D u v=D v u):∑ i,∑ j,
   (1/2*D (aD n i) (aD n j)) *
    symP g l (ϑ i) (ϑ j) u x=α*(((1/4:ℝ)•(aE (g.metric c (e x)))⁻¹)*aE (hermitianize D)).trace:=by
  rw[←oH hxt (P.supp c) h (Φ:=λv:aC n M=>(cW g v:M→ℝ))
   (λv=>rX g hxe v) D hD]
  simp only[hα,aA0,aGr]
  exact aGw rfl λi _=>aGw rfl λj _=>by ring
 have f1:=aE9 hx e1
 have f2:=aE9 hx e2
 rw[key _ (hDs _ (e.map_source hxe)),hDm _ (e.map_source hxe),←rX g hxe η] at f1
 rw[key _ (g.symmetric c _ (e.map_source hxe)),hGm _ (e.map_source hxe),aIl,aIf,rA g hxe,aIq,aIq,nT,e4,aJi] at f2
 simp only[aEv] at f2
 rw[f1]
 linear_combination -(cW g η x)*f2
lemma zE(P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](γ:aC n M→ℝ→ Ku n M)[∀ η t,aB1 (γ η t).aB](hγ:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((γ η t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z)){l:ℝ}(hl:l≠0)(hn:2≤ n){u:aK g}(hu:lapW g u=l•aL g u){ϑ:M→ Fin n×Fin 2→ aC n M}(h:∀ c,lF c (aF9 (P.χ c)) (ϑ c))(hs:∀ c∈P.S,∀ᵐ x ∂g.aB,x∈aF9 (P.χ c)→∃ α:ℝ,∀ i j,symP g l (ϑ c i) (ϑ c j) u x=α*pP g (ϑ c i) (ϑ c j) x):aL g u=0:=by
 have hn':(2:ℝ)≤ n:=by exact_mod_cast hn
 have hn0:(n:ℝ)≠0:=by positivity
 refine wP P g γ hγ (κ:=l*(n-1)/n)
  (div_ne_zero (mul_ne_zero hl (by linarith)) hn0) hl u hu λη=>?_
 have h1:fvar g l η u=(-(l/n))•aS g.aB (cW g η) (aL g u):=by
  apply Lp.ext
  have h2:=(ae_ball_iff P.S.countable_toSet).2 λc hc=>xW P g (h c) hu (hs c hc) η
  filter_upwards[h2,aI0 (-(l/n)) (aS g.aB (cW g η) (aL g u)),gD g.aB (cW g η) (aL g u)] with x k1 k2 k3
  obtain ⟨c,hc,hx⟩:∃ c∈P.S,P.χ c x≠0:=by
   by_contra! hcon
   have:=P.sum_sq x
   rw[aGy λc hc=>by rw[hcon c hc];simp] at this
   exact aFe this
  rw[k2,aJi,k3,aEv]
  refine aE9 hn0 ((k1 c hc hx).trans ?_)
  field_simp
 have h3:opW g (bC g η) u=fvar g l η u +
   l•aS g.aB (cW g η) (aL g u):=by
  change _=opW g (bC g η) u-l•aS g.aB (cW g η) (aL g u)+_
  rw[sub_add_cancel]
 rw[h3,h1,←add_smul]
 congr 1
 field_simp
 ring
lemma xD(a b:aC n M):mulS a b=mulS b a:=
 aK8 (funext λx=>aE4 (a.1 x) (b.1 x))
lemma zF(g:Ku n M)(θ θ':aC n M)(x:M):pP g θ θ' x=pP g θ' θ x:=by
 simp only[pP,bG]
 rw[xD]
 ring
lemma xE(g:Ku n M)[aB1 g.aB](l:ℝ)(θ θ':aC n M):symP g l θ θ'=symP g l θ' θ:=by
 rw[symP,symP,xD]
 abel
lemma xF(P:Cutoffs n M)(g:Ku n M){c x:M}(hc:c∈P.S){ϑ:Fin n×Fin 2→ aC n M}(h:lF c (aF9 (P.χ c)) ϑ)(hx:x∈aF9 (P.χ c))(ξ:Fin n×Fin 2→ℝ)(hξ:ξ≠0):0< ∑ i,∑ j,ξ i*ξ j*pP g (ϑ i) (ϑ j) x:=by
 rw[←uJ]
 refine lt_of_le_of_ne (fA g _ x) λh0=>hξ ?_
 obtain ⟨A,-,hG⟩:=rV g P
 let e:=aBy (aA n) c
 let L:aA n →L[ℝ] ℝ:=∑ i,ξ i•dxi i
 have h1:=hG (∑ i,ξ i•ϑ i) c hc x hx
 rw[←h0,mul_zero] at h1
 have h2:(∑ i,ξ i•ϑ i:aC n M).1∘ e.symm =ᶠ[𝓝 (e x)] L:=by
  filter_upwards[eventually_all.2 λi=>h x hx i] with y hy
  have h3:(∑ i,ξ i•ϑ i:aC n M).1 =
    ∑ i,ξ i•(ϑ i).1:=by
   rw[Submodule.coe_sum]
   rfl
  rw[aHa,h3,aGu]
  simp only[L,_root_.sum_apply,_root_.smul_apply,aJi]
  exact aGw rfl λi _=>aC0 (ξ i•·) (hy i)
 have h4:aE (hermitianize (L.smulRight L+L.smulRight L))=0:=by
  have h5:=norm_le_zero_iff.1 h1
  rw[cA,h2.fderiv_eq,aFx] at h5
  exact h5
 funext k
 have h6:hermitianize (L.smulRight L+L.smulRight L) (aD n k)
   (aD n k)=0:=aC1 (aC1 h4 k) k
 have h7:L (aD n k)=ξ k:=by simp only[L,_root_.sum_apply,_root_.smul_apply,xB,aEv,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,aGq,if_true]
 rw[cD] at h6
 simp only[_root_.add_apply,_root_.smul_apply,aG2,aEv,h7] at h6
 have h8:=mul_self_nonneg (L (mulI (aD n k)))
 have h9:=mul_self_nonneg (ξ k)
 exact mul_self_eq_zero.1 (by linarith)
lemma wI(P:Cutoffs n M)(g:Ku n M)[aB1 g.aB](l:ℝ)(γ:aC n M→ℝ→ Ku n M)[∀ η t,aB1 (γ η t).aB](hγ:∀ η,∀ᶠ t in 𝓝 (0:ℝ),∀ c,∀ z∈(aBy (aA n) c).target,aE ((γ η t).metric c z)=aE (g.metric c z)+t•((1/2:ℝ)•aH (η.1∘ (aBy (aA n) c).symm) z))(S:aC n M→ aC n M→ aC n M →ₗ[ℝ] C(M,ℝ))(hS:∀ η p q,aAu (λt=>cS g (γ η t) p q) (S η p q) 0)(u v:aK g)(hid:∀ (θ:aC n M) (B:aK g →L[ℝ] aK g →L[ℝ] Lp ℝ 1 g.aB),(∀ p q,B (toW g p) (toW g q)=cL1 g.aB (fK g l S θ θ p q))→∀ᵐ x ∂g.aB,fY g θ (B u u) (symb g l θ u) (symb g l θ u) x=fY g θ (B v v) (symb g l θ v) (symb g l θ v) x∧fY g θ (B u v) (symb g l θ u) (symb g l θ v) x=0){c:M}(hc:c∈P.S){ϑ:Fin n×Fin 2→ aC n M}(h:lF c (aF9 (P.χ c)) ϑ):∀ᵐ x ∂g.aB,x∈aF9 (P.χ c)→∃ α:ℝ,∀ i j,symP g l (ϑ i) (ϑ j) u x=α*pP g (ϑ i) (ϑ j) x:=by
 obtain ⟨B,hB⟩:=wX P g l γ hγ S hS u v hid ϑ
 filter_upwards[hB] with x hBx hx
 obtain ⟨α,β,hab⟩:=uL (λi j=>pP g (ϑ i) (ϑ j) x)
  (λi j=>symP g l (ϑ i) (ϑ j) u x) (λi j=>symP g l (ϑ i) (ϑ j) v x)
  (λi j=>B i j u u x) (λi j=>B i j v v x) (λi j=>B i j u v x)
  (λi j=>zF g _ _ x) (λi j=>by rw[xE]) (λi j=>by rw[xE])
  (xF P g hc h hx) hBx
 exact ⟨α,λi j=>(hab i j).1⟩
lemma yS(D:aZ 1)(hs:∀ u v,D u v=D v u)(hh:∀ u v,D (mulI u) (mulI v)=D u v):aE D=aE D (0,0) (0,0)•(1:RMat 1):=by
 let b:=aD 1
 have e0:mulI (b (0,0))=b (0,1):=by
  funext i
  simp[b,mulI,aD,Pi.basis_apply,aK7 i 0]
 have e1:mulI (b (0,1))=-b (0,0):=by
  funext i
  simp[b,mulI,aD,Pi.basis_apply,aK7 i 0]
 have k1:D (b (0,1)) (b (0,1))=D (b (0,0)) (b (0,0)):=by rw[←hh (b (0,0)),e0]
 have k2:D (b (0,0)) (b (0,1))=0:=by
  have h1:=hh (b (0,0)) (b (0,1))
  rw[e0,e1,map_neg,hs (b (0,1))] at h1
  linarith
 ext ⟨i,i'⟩ ⟨j,j'⟩
 obtain rfl:=aK7 i 0
 obtain rfl:=aK7 j 0
 rw[aIk,aEv]
 change D (b (0,i')) (b (0,j'))=D (b (0,0)) (b (0,0))*_
 fin_cases i'<;>fin_cases j'
 ·simp
 ·simpa using k2
 ·simpa using (hs _ _).trans k2
 ·simpa using k1
lemma nU{M:Type*}[aBi M][aBg M][aAa M][aAd M][aA9 (aA 1) M][aB2 (𝓘(ℂ,aA 1)) ∞ M][aB8 M][aA8 M](g:Ku 1 M)(η v:aC 1 M)(x:M):bM g η.1 v.1 x=0:=by
 let e:=aBy (aA 1) x
 have hx:x∈e.source:=aE0 _ x
 have hz:=e.map_source hx
 have hη:aAf ℝ ∞ (η.1∘ e.symm) (e x):=(η.2 x).contDiffAt (e.open_target.mem_nhds hz)
 have h1:=yS (g.metric x (e x)) (g.symmetric x _ hz) (g.hermitian x _ hz)
 have hsy:=hη.isSymmSndFDerivAt (by
  rw[aE1]
  exact WithTop.coe_le_coe.mpr aDx)
 have h2:=yS (aV (η.1∘ e.symm) (e x)) (λu v=>by rw[aV,cD,cD,hsy u v,hsy (mulI u) (mulI v)])
  (λu v=>by
   have hI (w:aA 1):mulI (mulI w)=-w:=by
    funext i
    simp only[mulI,Pi.neg_apply,←mul_assoc,aFi,neg_one_mul]
   rw[aV,cD,cD,hI,hI,map_neg,map_neg,_root_.neg_apply,neg_neg,aBq])
 rw[bE hη] at h2
 refine (dL g η.2 v.2 x x hx).trans ?_
 set a:=aE (g.metric x (e x)) (0,0) (0,0)
 set h:=aH (η.1∘ e.symm) (e x) (0,0) (0,0)
 have h3:(aE (g.metric x (e x)))⁻¹=a⁻¹•(1:RMat 1):=by
  have ha:a≠0:=λh0=>by
   have:=(aN (g.symmetric x _ hz) (g.positive x _ hz)).det_pos
   rw[h1,h0,aFf,Matrix.det_zero] at this
   exact lt_irrefl _ this
  refine Matrix.inv_eq_left_inv ?_
  rw[h1,aIl,aIj,aEw,aDi ha,aEm]
 have h4:((-(1/8:ℝ)*((aE (g.metric x (e x)))⁻¹*aH (η.1∘ e.symm) (e x)).trace)•(aE (g.metric x (e x)))⁻¹+(1/4:ℝ)•((aE (g.metric x (e x)))⁻¹*aH (η.1∘ e.symm) (e x)*(aE (g.metric x (e x)))⁻¹))=0:=by
  rw[h3,h2]
  simp only[aIl,aIf,aIj,aIq,aEw,nT,aEv,←add_smul]
  convert aFf ℝ (1:RMat 1) using 2
  push_cast
  ring
 exact (aC0 (λB:RMat 1=>(B*aH (v.1∘ e.symm) (e x)).trace) h4).trans
  (by rw[Matrix.zero_mul,aIs])
set_option maxHeartbeats 3200000 in
lemma yT {M:Type*} [aBi M] [aBg M] [aAa M]
  [aAd M] [aA9 (aA 1) M] [aB2 (𝓘(ℂ,aA 1)) ∞ M]
  [aB8 M] [aA8 M] (P:Cutoffs 1 M) (g:Ku 1 M)
  [aB1 g.aB] {l:ℝ} (hl:l≠0)
  (γ:aC 1 M→ℝ→ Ku 1 M)
  (S:aC 1 M→ aC 1 M→ aC 1 M →ₗ[ℝ] C(M,ℝ))
  (hS:∀ η p q,aAu (λt=>cS g (γ η t) p q) (S η p q) 0) (u v:aK g)
  (hid:∀ (θ:aC 1 M) (B:aK g →L[ℝ] aK g →L[ℝ] Lp ℝ 1 g.aB),(∀ p q,B (toW g p) (toW g q)=cL1 g.aB (fK g l S θ θ p q))→∀ᵐ x ∂g.aB,fY g θ (B u u) (symb g l θ u) (symb g l θ u) x=fY g θ (B v v) (symb g l θ v) (symb g l θ v) x∧fY g θ (B u v) (symb g l θ u) (symb g l θ v) x=0)
  {ϑ:M→ Fin 1×Fin 2→ aC 1 M}
  (h:∀ c,lF c (aF9 (P.χ c)) (ϑ c)):aL g u=0:=by
 have hS0 (η p q):S η p q=0:=(hS η p q).unique (by
  have e:(λt=>cS g (γ η t) p q)=λ_=>0:=funext λt =>
   aG7 λx=>by
    change dens g (γ η t) x*bM (γ η t) p.1 q.1 x=0
    rw[nU,mul_zero]
  rw[e]
  exact aCz _ _)
 have hL0 (η p):bC g η p=0:=aG7 λx=>nU g η p x
 have hphi (p q η):phi g l S p q η=0:=by rw[phi,hS0,hL0,aEx,aBu]
 have hsym (θ:aC 1 M) (w:aK g) :
   symb g l θ w=(-l)•aS g.aB (smC (iN g θ)) (aL g w):=by
  have e:symb g l θ=(-l)•(aS g.aB (smC (iN g θ))).comp (aL g):=by
   refine dJ g λv=>?_
   have k (d:C(M,ℝ)) (T:aK g →L[ℝ] Lp ℝ 2 g.aB) (w:aK g) :
    ((aS g.aB d).comp T) w=aS g.aB d (T w):=rfl
   simp only[symb,_root_.sub_apply,_root_.smul_apply,k,jA P,cC,bB,dS]
   simp only[←map_smul,←map_sub]
   refine aC0 _ (aG7 λx=>?_)
   have hf (η:aC 1 M) :
     kM g l η v x=-(l*(-(1/2:ℝ)*aJ g η.1 x*v.1 x)):=by
    change bM g η.1 v.1 x-l*(-(1/2:ℝ)*aJ g η.1 x*v.1 x)=_
    rw[nU,zero_sub]
   change kM g l (mulS θ θ) v x-2*(θ.1 x*kM g l θ v x) =
    -l*((iN g θ).1 x*v.1 x)
   rw[hf,hf,mY,bA,bG]
   ring
  rw[e]
  rfl
 have h1:=(ae_ball_iff P.S.countable_toSet).2 λc _=>hid (ϑ c (0,0)) 0 λp q=>by
  rw[fK,hphi,hphi,mul_zero,aF4,aF4,map_zero]
  rfl
 apply Lp.ext
 have h2 (w:aK g):=(ae_ball_iff P.S.countable_toSet).2 λc _ =>
  (aI0 (-l) (aS g.aB (smC (iN g (ϑ c (0,0)))) (aL g w))).and
   (gD g.aB (smC (iN g (ϑ c (0,0)))) (aL g w))
 filter_upwards[h1,h2 u,h2 v,Lp.coeFn_zero ℝ 1 g.aB,Lp.coeFn_zero ℝ 2 g.aB]
  with x k1 k2 k3 k4 k5
 obtain ⟨c,hc,hx⟩:=P.cover x
 obtain ⟨m1,m2⟩:=k1 c hc
 have hw (w:aK g)
   (hw:(((-l)•aS g.aB (smC (iN g (ϑ c (0,0)))) (aL g w):Lp ℝ 2 g.aB) x=((-l)•(aS g.aB (smC (iN g (ϑ c (0,0)))) (aL g w):M→ℝ)) x)∧aS g.aB (smC (iN g (ϑ c (0,0)))) (aL g w) x=smC (iN g (ϑ c (0,0))) x*aL g w x) :
   symb g l (ϑ c (0,0)) w x=-l*(bA g (ϑ c (0,0)) x*aL g w x):=by
  rw[hsym,hw.1,aJi,hw.2,aEv]
  change -l*((iN g (ϑ c (0,0))).1 x*_)=_
  rw[mY]
 have hz (w w':aK g):((0:aK g →L[ℝ] aK g →L[ℝ] Lp ℝ 1 g.aB) w w':Lp ℝ 1 g.aB) x=0:=k4
 have hQ:0< bA g (ϑ c (0,0)) x:=by
  have h3:=xF P g hc (h c) hx (aJh (0,0) 1) (by simp)
  rw[←uJ] at h3
  have e:∑ i,(aJh (0,0) 1:Fin 1×Fin 2→ℝ) i•ϑ c i=ϑ c (0,0):=by
   rw[Finset.sum_eq_single (0,0) (λi _ hi=>by rw[Pi.single_eq_of_ne hi,aFf])
    (λhi=>absurd (aGq _) hi),Pi.single_eq_same,aEm]
  rwa[e] at h3
 simp only[fY] at m1 m2
 rw[hz,hz,hw u (k2 c hc),hw v (k3 c hc)] at m1
 rw[hz,hw u (k2 c hc),hw v (k3 c hc)] at m2
 rw[k5]
 set q:=bA g (ϑ c (0,0)) x
 set y:=aL g u x
 set y':=aL g v x
 have hk:q*(l*q)^2≠0:=mul_ne_zero hQ.ne' (pow_ne_zero 2 (mul_ne_zero hl hQ.ne'))
 have n1:y*y=y'*y':=aE9 hk (by linear_combination m1)
 have n2:y*y'=0:=(mul_eq_zero.1 (show q*(l*q)^2*(y*y')=0 by linear_combination m2)).resolve_left hk
 change y=0
 rcases mul_eq_zero.1 n2 with h3 | h3
 ·exact h3
 ·rw[h3,mul_zero] at n1
  exact mul_self_eq_zero.1 n1
lemma zT:NoUnsplitCluster n M:=by
 intro P X V G γ hfin hV hγ0 hγV hline a b d ha hcl
 have hLF (y) (hy:y∈V):tM (G y) a b d λη t=>G (γ y η t):=
  {fin:=λη t=>hfin _
   zero:=λη=>aC0 G (hγ0 y hy η)
   line:=hline y hy
   cl:=λη=>by
    filter_upwards[hγV y hy η] with t ht
    exact hcl _ ht }
 obtain ⟨x,hx⟩:=hV
 obtain ⟨l,u,v,S,hlab,hS,hu,hv,huu,-,-,hid⟩:=
  uH P (G x) (λη t=>G (γ x η t)) (hLF x hx) λη=>by
   filter_upwards[hγV x hx η] with t ht
   exact ⟨_,hLF _ ht⟩
 have hl:l≠0:=(lt_of_lt_of_le ha hlab.1).ne'
 choose ϑ hϑ using λc:M=>vJ c (aDl (P.χ c)) (P.supp c)
 have h0:aL (G x) u=0:=by
  obtain hn | hn | hn:n=0∨n=1∨2≤ n:=by omega
  ·subst hn
   have e:lapW (G x)=0:=dJ (G x) λw=>by
    rw[kZ,eN,_root_.zero_apply,←map_zero (cL2 (G x).aB)]
    refine aC0 _ (aG7 λy=>?_)
    change aJ (G x) w.1 y=0
    rw[cM (G x) w.2 y y (aE0 _ y),aIn]
    simp
   rw[e] at hu
   exact (smul_eq_zero.1 hu.symm).resolve_left hl
  ·subst hn
   exact yT P (G x) hl (λη t=>G (γ x η t)) S hS u v hid hϑ
  ·exact zE P (G x) (λη t=>G (γ x η t)) (hline x hx) hl hn hu hϑ λc hc =>
    wI P (G x) l (λη t=>G (γ x η t)) (hline x hx) S hS u v hid hc (hϑ c)
 rw[h0,aD7] at huu
 exact aFe huu
end OMA.aG
end

theorem OMA.solution : type_of% @OMA.S_mo_32810.main := by
  intro m M _ _ _ _ _ _ g₀
  refine OMA.aG.zM g₀ ?_
  letI := OMA.aG.dB (m := m) (M := M)
  haveI := OMA.aG.fE (m := m) (M := M)
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  exact OMA.aG.zT
