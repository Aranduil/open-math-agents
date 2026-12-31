import OMAStatements.S_mo_499165
import Mathlib
-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/SeveralVariables/Analytic.lean (L149 L172 L184 L227 L246 L293 L303 L310 L90)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2504.03562.R1.H1.lean
open Real renaming exp → Qa
open ContinuousLinearMap renaming apply → Qb
open _root_ renaming DifferentiableAt → Qc
open Finset renaming sum_congr → Qd
open ENNReal renaming ofReal → Qe
open HasCompactSupport renaming of_support_subset_isCompact → Qf
open Complex renaming I → Qg
section
namespace GA.HD
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
abbrev E (n:ℕ):=EuclideanSpace ℂ (Fin n)
abbrev Form (n:ℕ):=Finset (Fin n)→ E n→ ℂ
variable {n:ℕ}
noncomputable def levi (r:E n→ ℝ) (z v:E n):ℝ:=
 fderiv ℝ (fun w=>fderiv ℝ r w v) z v+
  fderiv ℝ (fun w=>fderiv ℝ r w (Qg•v)) z (Qg•v)
def zCv (Ω:Set (E n)) (q:ℕ) (u:Form n):Prop:=
 (∀J,MemLp (u J) 2 (volume.restrict Ω))∧
  ∀J,J.card≠q→ ∀ᵐz ∂volume.restrict Ω,u J z=0
noncomputable def zAa (j:Fin n) (φ:E n→ ℂ) (z:E n):ℂ:=
 (fderiv ℝ φ z (EuclideanSpace.single j 1)+
  Qg*fderiv ℝ φ z (EuclideanSpace.single j Qg))/2
end GA.HD
namespace S12
open Set MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate BigOperators Classical
open GA.HD
lemma zBz:(1:WithTop ℕ∞)≤ ∞:=WithTop.coe_le_coe.mpr le_top
lemma zAx:(2:WithTop ℕ∞)≤ ∞:=WithTop.coe_le_coe.mpr le_top
noncomputable def eVec {n:ℕ} (j:Fin n):E n:=EuclideanSpace.single j (1:ℂ)
noncomputable def fVec {n:ℕ} (j:Fin n):E n:=EuclideanSpace.single j (Qg:ℂ)
noncomputable def zAb {n:ℕ} (j:Fin n) (φ:E n→ ℂ) (z:E n):ℂ:=
 (fderiv ℝ φ z (eVec j)-Qg*fderiv ℝ φ z (fVec j))/2
lemma zAj {n:ℕ}(j:Fin n)(φ:E n→ ℂ)(z:E n) :
 zAa j φ z=(fderiv ℝ φ z (eVec j)+Qg*fderiv ℝ φ z (fVec j))/2:=rfl
lemma zFe {n:ℕ}{φ:E n→ ℂ}{z:E n}(hφ:Qc ℝ φ z)(v:E n) :
 fderiv ℝ (fun x=>conj (φ x)) z v=conj (fderiv ℝ φ z v):=by
 have h:HasFDerivAt (fun x=>(Complex.conjCLE:ℂ→L[ℝ] ℂ) (φ x))
   ((Complex.conjCLE:ℂ→L[ℝ] ℂ).comp (fderiv ℝ φ z)) z:=
  (Complex.conjCLE.hasFDerivAt).comp z hφ.hasFDerivAt
 simpa[ContinuousLinearMap.comp_apply] using congrArg (fun L=>L v) h.fderiv
lemma zGy {n:ℕ}{φ:E n→ ℂ}{z:E n}(j:Fin n)(hφ:Qc ℝ φ z) :
 conj (zAa j φ z)=zAb j (fun x=>conj (φ x)) z:=by
 simp only[zAj,zAb,map_div₀,map_add,map_mul,Complex.conj_I,map_ofNat,
  zFe hφ]
 ring
lemma zKk {n:ℕ}{φ:E n→ ℂ}{z:E n}(j:Fin n)(hφ:Qc ℝ φ z) :
 conj (zAb j φ z)=zAa j (fun x=>conj (φ x)) z:=by
 simp only[zAj,zAb,map_div₀,map_sub,map_mul,Complex.conj_I,map_ofNat,
  zFe hφ]
 ring
lemma zDs {n:ℕ}{g h:E n→ ℂ}{z:E n}(j:Fin n)
 (hg:Qc ℝ g z)(hh:Qc ℝ h z) :
 zAa j (fun x=>g x+h x) z=zAa j g z+zAa j h z:=by
 simp only[zAj,fderiv_fun_add hg hh,FunLike.coe_add,Pi.add_apply]
 ring
lemma zFn {n:ℕ}{g h:E n→ ℂ}{z:E n}(j:Fin n)
 (hg:Qc ℝ g z)(hh:Qc ℝ h z) :
 zAb j (fun x=>g x+h x) z=zAb j g z+zAb j h z:=by
 simp only[zAb,fderiv_fun_add hg hh,FunLike.coe_add,Pi.add_apply]
 ring
lemma zDn {n:ℕ}(c:ℂ){g:E n→ ℂ}{z:E n}
 (hg:Qc ℝ g z)(v:E n) :
 fderiv ℝ (fun x=>c*g x) z v=c*fderiv ℝ g z v:=by
 have h:HasFDerivAt (fun x=>((ContinuousLinearMap.mul ℝ ℂ c) (g x)))
   ((ContinuousLinearMap.mul ℝ ℂ c).comp (fderiv ℝ g z)) z:=
  (ContinuousLinearMap.mul ℝ ℂ c).hasFDerivAt.comp z hg.hasFDerivAt
 simpa[ContinuousLinearMap.comp_apply] using congrArg (fun L=>L v) h.fderiv
lemma zBi {n:ℕ}(c:ℂ){g:E n→ ℂ}{z:E n}(j:Fin n)
 (hg:Qc ℝ g z) :
 zAa j (fun x=>c*g x) z=c*zAa j g z:=by
 simp only[zAj,zDn c hg]
 ring
lemma zEq {n:ℕ}(c:ℂ){g:E n→ ℂ}{z:E n}(j:Fin n)
 (hg:Qc ℝ g z) :
 zAb j (fun x=>c*g x) z=c*zAb j g z:=by
 simp only[zAb,zDn c hg]
 ring
lemma zFq {n:ℕ}{g h:E n→ ℂ}{z:E n}
 (hg:Qc ℝ g z)(hh:Qc ℝ h z)(v:E n) :
 fderiv ℝ (fun x=>g x*h x) z v=g z*fderiv ℝ h z v+h z*fderiv ℝ g z v:=by
 have hm:HasFDerivAt (fun x=>g x*h x) (g z•fderiv ℝ h z+h z•fderiv ℝ g z) z:=
  hg.hasFDerivAt.mul hh.hasFDerivAt
 have he:=congrArg (fun L=>L v) hm.fderiv
 simpa[smul_eq_mul] using he
lemma zBf {n:ℕ}{g h:E n→ ℂ}{z:E n}(j:Fin n)
 (hg:Qc ℝ g z)(hh:Qc ℝ h z) :
 zAa j (fun x=>g x*h x) z=zAa j g z*h z+g z*zAa j h z:=by
 simp only[zAj,zFq hg hh]
 ring
lemma zEa {n:ℕ}{g h:E n→ ℂ}{z:E n}(j:Fin n)
 (hg:Qc ℝ g z)(hh:Qc ℝ h z) :
 zAb j (fun x=>g x*h x) z=zAb j g z*h z+g z*zAb j h z:=by
 simp only[zAb,zFq hg hh]
 ring
lemma zCk {n:ℕ}{φ:E n→ ℝ}{z:E n}(hφ:Qc ℝ φ z)(v:E n) :
 fderiv ℝ (fun x=>(φ x:ℂ)) z v=((fderiv ℝ φ z v:ℝ):ℂ):=by
 have h:HasFDerivAt (fun x=>(Complex.ofRealCLM:ℝ→L[ℝ] ℂ) (φ x))
   ((Complex.ofRealCLM:ℝ→L[ℝ] ℂ).comp (fderiv ℝ φ z)) z:=
  (Complex.ofRealCLM.hasFDerivAt).comp z hφ.hasFDerivAt
 simpa[ContinuousLinearMap.comp_apply] using congrArg (fun L=>L v) h.fderiv
lemma zGx {n:ℕ}{φ:E n→ ℝ}{z:E n}(j:Fin n)
 (hφ:Qc ℝ φ z) :
 zAb j (fun x:E n=>(Qa (-φ x):ℂ)) z=
 -zAb j (fun x:E n=>(φ x:ℂ)) z*(Qa (-φ z):ℂ):=by
 have h1:HasFDerivAt (fun x:E n=>-φ x) (-(fderiv ℝ φ z)) z:=hφ.hasFDerivAt.neg
 have hexp:HasFDerivAt (fun x:E n=>Qa (-φ x))
   ((Qa (-φ z))•(-(fderiv ℝ φ z))) z:=h1.exp
 have hv:∀v:E n,fderiv ℝ (fun x:E n=>(Qa (-φ x):ℂ)) z v=
   -((fderiv ℝ φ z v:ℝ):ℂ)*(Qa (-φ z):ℂ):=by
  intro v
  rw[zCk hexp.differentiableAt v,hexp.fderiv]
  simp[mul_comm]
 simp only[zAb,hv,zCk hφ]
 ring
lemma zBh {n:ℕ}{F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
 {g:E n→ F}{z:E n}(hg:ContDiffAt ℝ 2 g z)(u v:E n) :
 fderiv ℝ (fun x=>fderiv ℝ g x v) z u=fderiv ℝ (fun x=>fderiv ℝ g x u) z v:=by
 have hsym:=hg.isSymmSndFDerivAt (by simp)
 have hfd:Qc ℝ (fderiv ℝ g) z:=
  (hg.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
 have h1:fderiv ℝ (fun x=>fderiv ℝ g x v) z u=fderiv ℝ (fderiv ℝ g) z u v:=by
  have hev:HasFDerivAt (fun x=>(Qb ℝ F v) (fderiv ℝ g x))
    ((Qb ℝ F v).comp (fderiv ℝ (fderiv ℝ g) z)) z:=
   (Qb ℝ F v).hasFDerivAt.comp z hfd.hasFDerivAt
  simpa[ContinuousLinearMap.comp_apply] using congrArg (fun L=>L u) hev.fderiv
 have h2:fderiv ℝ (fun x=>fderiv ℝ g x u) z v=fderiv ℝ (fderiv ℝ g) z v u:=by
  have hev:HasFDerivAt (fun x=>(Qb ℝ F u) (fderiv ℝ g x))
    ((Qb ℝ F u).comp (fderiv ℝ (fderiv ℝ g) z)) z:=
   (Qb ℝ F u).hasFDerivAt.comp z hfd.hasFDerivAt
  simpa[ContinuousLinearMap.comp_apply] using congrArg (fun L=>L v) hev.fderiv
 rw[h1,h2]
 exact hsym.eq u v
lemma zKa {n:ℕ}{g:E n→ ℂ}{z:E n}(hg:ContDiffAt ℝ 2 g z)(j k:Fin n) :
 zAa j (zAa k g) z=zAa k (zAa j g) z:=by
 have hd:Qc ℝ (fderiv ℝ g) z:=
  (hg.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
 have hdv:∀v:E n,Qc ℝ (fun x=>fderiv ℝ g x v) z:=fun v=>
  (Qb ℝ ℂ v).differentiableAt.comp z hd
 have expand:∀a b:Fin n,
   zAa a (zAa b g) z=
    (fderiv ℝ (fun x=>fderiv ℝ g x (eVec b)) z (eVec a)+
     Qg*fderiv ℝ (fun x=>fderiv ℝ g x (fVec b)) z (eVec a)+
     Qg*(fderiv ℝ (fun x=>fderiv ℝ g x (eVec b)) z (fVec a)+
      Qg*fderiv ℝ (fun x=>fderiv ℝ g x (fVec b)) z (fVec a)))/4:=by
  intro a b
  have hadd:Qc ℝ (fun x=>fderiv ℝ g x (eVec b)+Qg*fderiv ℝ g x (fVec b)) z:=
   (hdv (eVec b)).add ((hdv (fVec b)).const_mul Qg)
  have hdb:zAa b g=fun x=>(2:ℂ)⁻¹*(fderiv ℝ g x (eVec b)+Qg*fderiv ℝ g x (fVec b)):=by
   funext x; simp[zAj,div_eq_inv_mul]
  rw[hdb,zBi _ a hadd,zDs a (hdv (eVec b)) ((hdv (fVec b)).const_mul Qg),
   zBi _ a (hdv (fVec b))]
  simp only[zAj]
  ring
 rw[expand j k,expand k j,
  zBh hg (eVec j) (eVec k),
  zBh hg (eVec j) (fVec k),
  zBh hg (fVec j) (eVec k),
  zBh hg (fVec j) (fVec k)]
 ring
lemma zDj {n:ℕ}{g:E n→ ℂ}{z:E n}(hg:ContDiffAt ℝ 2 g z)(j k:Fin n) :
 zAb j (zAa k g) z=zAa k (zAb j g) z:=by
 have hd:Qc ℝ (fderiv ℝ g) z:=
  (hg.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
 have hdv:∀v:E n,Qc ℝ (fun x=>fderiv ℝ g x v) z:=fun v=>
  (Qb ℝ ℂ v).differentiableAt.comp z hd
 have h1:zAb j (zAa k g) z=
   (fderiv ℝ (fun x=>fderiv ℝ g x (eVec k)) z (eVec j)+
    Qg*fderiv ℝ (fun x=>fderiv ℝ g x (fVec k)) z (eVec j) -
    Qg*(fderiv ℝ (fun x=>fderiv ℝ g x (eVec k)) z (fVec j)+
     Qg*fderiv ℝ (fun x=>fderiv ℝ g x (fVec k)) z (fVec j)))/4:=by
  have hdb:zAa k g=fun x=>(2:ℂ)⁻¹*(fderiv ℝ g x (eVec k)+Qg*fderiv ℝ g x (fVec k)):=by
   funext x; simp[zAj,div_eq_inv_mul]
  have hadd:Qc ℝ (fun x=>fderiv ℝ g x (eVec k)+Qg*fderiv ℝ g x (fVec k)) z:=
   (hdv (eVec k)).add ((hdv (fVec k)).const_mul Qg)
  rw[hdb,zEq _ j hadd,zFn j (hdv (eVec k)) ((hdv (fVec k)).const_mul Qg),
   zEq _ j (hdv (fVec k))]
  simp only[zAb]
  ring
 have h2:zAa k (zAb j g) z=
   (fderiv ℝ (fun x=>fderiv ℝ g x (eVec j)) z (eVec k) -
    Qg*fderiv ℝ (fun x=>fderiv ℝ g x (fVec j)) z (eVec k)+
    Qg*(fderiv ℝ (fun x=>fderiv ℝ g x (eVec j)) z (fVec k) -
     Qg*fderiv ℝ (fun x=>fderiv ℝ g x (fVec j)) z (fVec k)))/4:=by
  have hsub:Qc ℝ (fun x=>fderiv ℝ g x (eVec j)+(-Qg)*fderiv ℝ g x (fVec j)) z:=
   (hdv (eVec j)).add ((hdv (fVec j)).const_mul (-Qg))
  have hdl2:zAb j g=fun x=>(2:ℂ)⁻¹*(fderiv ℝ g x (eVec j)+(-Qg)*fderiv ℝ g x (fVec j)):=by
   funext x; simp[zAb,div_eq_inv_mul]; ring
  rw[hdl2,zBi _ k hsub,zDs k (hdv (eVec j)) ((hdv (fVec j)).const_mul (-Qg)),
   zBi _ k (hdv (fVec j))]
  simp only[zAj]
  ring
 rw[h1,h2,
  zBh hg (eVec j) (eVec k),
  zBh hg (eVec j) (fVec k),
  zBh hg (fVec j) (eVec k),
  zBh hg (fVec j) (fVec k)]
 ring
lemma zBk {n:ℕ}{g:E n→ ℂ}
 (hg:ContDiff ℝ 1 g)(hsupp:HasCompactSupport g)(v:E n) :
 ∫z:E n,fderiv ℝ g z v=0:=by
  have hcont_fd:Continuous (fderiv ℝ g):=hg.continuous_fderiv one_ne_zero
  have hsupp_fd:HasCompactSupport (fderiv ℝ g):=hsupp.fderiv ℝ
  obtain⟨M,hM⟩:=hcont_fd.bounded_above_of_compact_support hsupp_fd
  obtain⟨R,hR⟩:=hsupp.isBounded.subset_closedBall (0:E n)
  let B:Set (E n):=Metric.closedBall 0 (R+‖v‖+1)
  have hB_meas:MeasurableSet B:=Metric.isClosed_closedBall.measurableSet
  have hB_fin:volume B< ⊤:=measure_closedBall_lt_top
  let seq:ℕ→ E n→ ℂ:=fun m z=>((m+1:ℝ))•(g (z+((m+1:ℝ)⁻¹)•v)-g z)
  have hseq_int:∀m:ℕ,∫z:E n,seq m z=0:=by
    intro m
    have hint_g:Integrable g:=hg.continuous.integrable_of_hasCompactSupport hsupp
    have hint_tr:Integrable (fun z=>g (z+((m+1:ℝ)⁻¹)•v)):=
      hint_g.comp_add_right _
    simp only[seq,integral_smul,integral_sub hint_tr hint_g,integral_add_right_eq_self,
      sub_self,smul_zero]
  have htend:∀z:E n,Tendsto (fun m:ℕ=>seq m z) atTop (𝓝 (fderiv ℝ g z v)):=by
    intro z
    have hderiv:HasDerivAt (fun t:ℝ=>g (z+t•v)) (fderiv ℝ g z v) 0:=by
      have h1:HasDerivAt (fun t:ℝ=>z+t•v) v 0:=by
        simpa using(hasDerivAt_id (0:ℝ)).smul_const v |>.const_add z
      have h2:HasFDerivAt g (fderiv ℝ g z) (z+(0:ℝ)•v):=by
        simpa using(hg.differentiable one_ne_zero z).hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hlim:=hderiv.tendsto_slope_zero_right
    have hinv:Tendsto (fun m:ℕ=>((m+1:ℝ)⁻¹)) atTop (𝓝[>] (0:ℝ)):=by
      rw[tendsto_nhdsWithin_iff]
      refine⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        Eventually.of_forall fun m=>inv_pos.mpr (by positivity:(0:ℝ)< (m:ℝ)+1)⟩
    have hcomp:=hlim.comp hinv
    refine hcomp.congr fun m=>?_
    simp only[Function.comp_apply,zero_add,zero_smul,add_zero,inv_inv,seq]
  have hbound:∀m:ℕ,∀z:E n,‖seq m z‖≤ B.indicator (fun _=>M*‖v‖) z:=by
    intro m z
    let t:ℝ:=(m+1:ℝ)⁻¹
    have ht_pos:0< t:=by positivity
    have ht_le:t≤ 1:=inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
    by_cases hz:z∈B
    · rw[Set.indicator_of_mem hz]
      have hmv:=Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
        (fun x _=>hg.differentiable one_ne_zero x) (fun x _=>hM x) convex_univ (mem_univ z) (mem_univ (z+t•v))
      have hdiff:z+t•v-z=t•v:=by abel
      rw[hdiff,norm_smul,Real.norm_of_nonneg ht_pos.le]at hmv
      have hm_pos:(0:ℝ)≤ (m:ℝ)+1:=by positivity
      calc ‖seq m z‖=((m:ℝ)+1)*‖g (z+t•v)-g z‖:=by
              rw[show seq m z=((m:ℝ)+1)•(g (z+t•v)-g z) from rfl,
                norm_smul,Real.norm_of_nonneg hm_pos]
        _≤ ((m:ℝ)+1)*(M*(t*‖v‖)):=mul_le_mul_of_nonneg_left hmv hm_pos
        _=M*‖v‖:=by dsimp [t]; field_simp
    · rw[Set.indicator_of_notMem hz]
      have hz_gt:R+‖v‖+1< ‖z‖:=by
        simpa[B,Metric.mem_closedBall,dist_zero_right] using hz
      have hgz:g z=0:=by
        by_contra hne
        have hmem:z∈Metric.closedBall (0:E n) R:=hR (subset_tsupport g hne)
        simp only[Metric.mem_closedBall,dist_zero_right]at hmem
        linarith[norm_nonneg v]
      have hgt:g (z+t•v)=0:=by
        by_contra hne
        have hmem:z+t•v∈Metric.closedBall (0:E n) R:=hR (subset_tsupport g hne)
        simp only[Metric.mem_closedBall,dist_zero_right]at hmem
        have htri:‖z‖-t*‖v‖≤ ‖z+t•v‖:=by
          have h1:‖z‖≤ ‖z+t•v‖+‖-(t•v)‖:=by simpa using norm_add_le (z+t•v) (-(t•v))
          rw[norm_neg,norm_smul,Real.norm_of_nonneg ht_pos.le]at h1
          linarith
        have htv:t*‖v‖≤ ‖v‖:=mul_le_of_le_one_left (norm_nonneg v) ht_le
        linarith
      simp[seq,t,hgz,hgt]
  have hlim_int:Tendsto (fun m:ℕ=>∫z:E n,seq m z) atTop (𝓝 (∫z:E n,fderiv ℝ g z v)):=by
    refine tendsto_integral_of_dominated_convergence (B.indicator (fun _=>M*‖v‖)) ?_ ?_ ?_ ?_
    · intro m
      have hcm:Continuous (seq m):=by
        dsimp [seq]
        exact Continuous.const_smul ((hg.continuous.comp (continuous_id.add continuous_const)).sub hg.continuous) ((m:ℝ)+1)
      exact hcm.aestronglyMeasurable
    · exact(integrableOn_const (C:=M*‖v‖) (hs:=hB_fin.ne)).integrable_indicator hB_meas
    · intro m; exact Eventually.of_forall (hbound m)
    · exact Eventually.of_forall htend
  have h0:Tendsto (fun m:ℕ=>∫z:E n,seq m z) atTop (𝓝 (0:ℂ)):=by
    simp[hseq_int]
  exact tendsto_nhds_unique hlim_int h0
lemma zBj {n:ℕ}{g:E n→ ℂ}
 (hsupp:HasCompactSupport g)(v:E n) :
 HasCompactSupport (fun z=>fderiv ℝ g z v):=by
 refine Qf hsupp fun z hz=>?_
 by_contra hnot
 have hzero:g=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hnot
 have hfd:fderiv ℝ g z=0:=by rw[hzero.fderiv_eq]; simp
 exact hz (by simp[hfd])
lemma zBs {n:ℕ}{g:E n→ ℂ}
 (hg:ContDiff ℝ 1 g)(hsupp:HasCompactSupport g)(j:Fin n) :
 ∫z:E n,zAa j g z=0:=by
 have hsupp_e:HasCompactSupport (fun z=>fderiv ℝ g z (eVec j)):=
  zBj hsupp (eVec j)
 have hsupp_f:HasCompactSupport (fun z=>fderiv ℝ g z (fVec j)):=
  zBj hsupp (fVec j)
 have hint_e:Integrable (fun z=>fderiv ℝ g z (eVec j)):=
  ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport hsupp_e
 have hint_f:Integrable (fun z=>fderiv ℝ g z (fVec j)):=
  ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport hsupp_f
 have hrew:(fun z=>zAa j g z)=fun z=>(2:ℂ)⁻¹*(fderiv ℝ g z (eVec j)+Qg*fderiv ℝ g z (fVec j)):=by
  funext z; simp[zAj,div_eq_inv_mul]
 rw[hrew,integral_const_mul,integral_add hint_e (hint_f.const_mul Qg),
  integral_const_mul,zBk hg hsupp (eVec j),
  zBk hg hsupp (fVec j)]
 simp
lemma zFf {n:ℕ}{g:E n→ ℂ}
 (hg:ContDiff ℝ 1 g)(hsupp:HasCompactSupport g)(j:Fin n) :
 ∫z:E n,zAb j g z=0:=by
 have hsupp_e:HasCompactSupport (fun z=>fderiv ℝ g z (eVec j)):=
  zBj hsupp (eVec j)
 have hsupp_f:HasCompactSupport (fun z=>fderiv ℝ g z (fVec j)):=
  zBj hsupp (fVec j)
 have hint_e:Integrable (fun z=>fderiv ℝ g z (eVec j)):=
  ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport hsupp_e
 have hint_f:Integrable (fun z=>fderiv ℝ g z (fVec j)):=
  ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport hsupp_f
 have hrew:(fun z=>zAb j g z)=fun z=>(2:ℂ)⁻¹*(fderiv ℝ g z (eVec j)-Qg*fderiv ℝ g z (fVec j)):=by
  funext z; simp[zAb,div_eq_inv_mul]
 rw[hrew,integral_const_mul,integral_sub hint_e (hint_f.const_mul Qg),
  integral_const_mul,zBk hg hsupp (eVec j),
  zBk hg hsupp (fVec j)]
 simp
lemma zFy {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 {φ:E n→ ℝ}(hφ:ContDiffOn ℝ 2 φ Ω){z:E n}(hz:z∈Ω)(w:Fin n→ ℂ) :
 ∑j:Fin n,∑k:Fin n,
 zAa k (zAb j (fun x=>(φ x:ℂ))) z*w j*conj (w k)=
 ((levi φ z (∑j:Fin n,w j•eVec j)/4:ℝ):ℂ):=by
 have hφ_at:ContDiffAt ℝ 2 φ z:=hφ.contDiffAt (hΩ.mem_nhds hz)
 have hφc_at:ContDiffAt ℝ 2 (fun x=>(φ x:ℂ)) z:=
  Complex.ofRealCLM.contDiff.contDiffAt.comp z hφ_at
 have hd:Qc ℝ (fderiv ℝ φ) z:=
  (hφ_at.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
 have hdv:∀u:E n,Qc ℝ (fun x=>fderiv ℝ φ x u) z:=fun u=>
  (Qb ℝ ℝ u).differentiableAt.comp z hd
 have h2_eval:∀u v:E n,
   fderiv ℝ (fun x=>fderiv ℝ φ x u) z v=fderiv ℝ (fderiv ℝ φ) z v u:=by
  intro u v
  have hev:HasFDerivAt (fun x=>(Qb ℝ ℝ u) (fderiv ℝ φ x))
    ((Qb ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ φ) z)) z:=
   (Qb ℝ ℝ u).hasFDerivAt.comp z hd.hasFDerivAt
  simpa[ContinuousLinearMap.comp_apply] using congrArg (fun L=>L v) hev.fderiv
 have h2_c:∀u v:E n,
   fderiv ℝ (fun x=>fderiv ℝ (fun y=>(φ y:ℂ)) x u) z v=
    ((fderiv ℝ (fderiv ℝ φ) z v u:ℝ):ℂ):=by
  intro u v
  have heq:(fun x=>fderiv ℝ (fun y=>(φ y:ℂ)) x u)=ᶠ[𝓝 z]
    (fun x=>((fderiv ℝ φ x u:ℝ):ℂ)):=by
   filter_upwards[hΩ.mem_nhds hz]with x hx
   exact zCk ((hφ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by decide)) u
  rw[heq.fderiv_eq,zCk (hdv u) v,h2_eval u v]
 let H:E n→L[ℝ] E n→L[ℝ] ℝ:=fderiv ℝ (fderiv ℝ φ) z
 have hHsym:∀u v:E n,H u v=H v u:=fun u v=>(hφ_at.isSymmSndFDerivAt (by simp)).eq u v
 have hdb_dl:∀j k:Fin n,
   zAa k (zAb j (fun x=>(φ x:ℂ))) z=
    (((H (eVec k) (eVec j)+H (fVec k) (fVec j):ℝ):ℂ)+
     Qg*((H (fVec k) (eVec j)-H (eVec k) (fVec j):ℝ):ℂ))/4:=by
  intro j k
  have hdc:Qc ℝ (fderiv ℝ (fun y=>(φ y:ℂ))) z:=
   (hφc_at.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  have hdvc:∀u:E n,Qc ℝ (fun x=>fderiv ℝ (fun y=>(φ y:ℂ)) x u) z:=fun u=>
   (Qb ℝ ℂ u).differentiableAt.comp z hdc
  have hdl2:zAb j (fun y=>(φ y:ℂ))=
    fun x=>(2:ℂ)⁻¹*(fderiv ℝ (fun y=>(φ y:ℂ)) x (eVec j)+
     (-Qg)*fderiv ℝ (fun y=>(φ y:ℂ)) x (fVec j)):=by
   funext x; simp[zAb,div_eq_inv_mul]; ring
  have hsub:Qc ℝ (fun x=>fderiv ℝ (fun y=>(φ y:ℂ)) x (eVec j)+
    (-Qg)*fderiv ℝ (fun y=>(φ y:ℂ)) x (fVec j)) z:=
   (hdvc (eVec j)).add ((hdvc (fVec j)).const_mul (-Qg))
  rw[hdl2,zBi _ k hsub,
   zDs k (hdvc (eVec j)) ((hdvc (fVec j)).const_mul (-Qg)),
   zBi _ k (hdvc (fVec j))]
  simp only[zAj,h2_c]
  push_cast [H]
  ring_nf
  simp[Complex.I_sq]
  ring
 have hI_e:∀j:Fin n,Qg•eVec j=fVec j:=fun j=>by
  ext i
  simp only[eVec,fVec,PiLp.smul_apply,PiLp.single_apply,smul_eq_mul]
  split_ifs<;> simp
 have hI_f:∀j:Fin n,Qg•fVec j= -(eVec j):=fun j=>by
  ext i
  simp only[eVec,fVec,PiLp.smul_apply,PiLp.neg_apply,PiLp.single_apply,smul_eq_mul]
  split_ifs<;> simp
 let v:E n:=∑j:Fin n,w j•eVec j
 have hv_real:v=∑j:Fin n,((w j).re•eVec j+(w j).im•fVec j):=by
  dsimp [v]
  refine Qd rfl fun j _=>?_
  have hw:w j=((w j).re:ℂ)+((w j).im:ℂ)*Qg:=(Complex.re_add_im (w j)).symm
  conv_lhs=>rw[hw]
  rw[add_smul,mul_smul,hI_e j]
  simp only[Complex.coe_smul]
 have hiv_real:Qg•v=∑j:Fin n,(-(w j).im•eVec j+(w j).re•fVec j):=by
  rw[hv_real,Finset.smul_sum]
  refine Qd rfl fun j _=>?_
  rw[smul_add,smul_comm Qg ((w j).re) (eVec j),smul_comm Qg ((w j).im) (fVec j),
   hI_e j,hI_f j,smul_neg,neg_smul,add_comm]
 have hlevi_H:levi φ z v=H v v+H (Qg•v) (Qg•v):=by
  simp only[levi,h2_eval,H]
 have hH_expand:∀a b:Fin n→ ℝ,
   H (∑j,(a j•eVec j+b j•fVec j)) (∑k,(a k•eVec k+b k•fVec k))=
    ∑j,∑k,(a j*a k*H (eVec j) (eVec k)+a j*b k*H (eVec j) (fVec k)+
     b j*a k*H (fVec j) (eVec k)+b j*b k*H (fVec j) (fVec k)):=by
  intro a b
  simp only[map_sum,map_add,map_smul,sum_apply,FunLike.coe_add,FunLike.coe_smul,
   Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Qd rfl fun j _=>?_
  rw[←Finset.sum_add_distrib]
  refine Qd rfl fun k _=>?_
  rw[hHsym (eVec k) (eVec j),hHsym (fVec k) (eVec j),hHsym (eVec k) (fVec j),hHsym (fVec k) (fVec j)]
  ring
 rw[hlevi_H,hiv_real,hv_real,hH_expand,hH_expand]
 simp_rw[hdb_dl]
 have hpair:∀j k:Fin n,
   ((((H (eVec k) (eVec j)+H (fVec k) (fVec j):ℝ):ℂ)+
    Qg*((H (fVec k) (eVec j)-H (eVec k) (fVec j):ℝ):ℂ))/4)*w j*conj (w k)+
   ((((H (eVec j) (eVec k)+H (fVec j) (fVec k):ℝ):ℂ)+
    Qg*((H (fVec j) (eVec k)-H (eVec j) (fVec k):ℝ):ℂ))/4)*w k*conj (w j)=
   ((((w j).re*(w k).re+(w j).im*(w k).im)*(H (eVec j) (eVec k)+H (fVec j) (fVec k))+
    ((w j).im*(w k).re-(w j).re*(w k).im)*(H (fVec j) (eVec k)-H (eVec j) (fVec k)):ℝ):ℂ)/2:=by
  intro j k
  rw[hHsym (eVec k) (eVec j),hHsym (fVec k) (fVec j),hHsym (fVec k) (eVec j),hHsym (eVec k) (fVec j)]
  apply Complex.ext<;> simp<;> ring
 have htwice:2*(∑j:Fin n,∑k:Fin n,
   ((((H (eVec k) (eVec j)+H (fVec k) (fVec j):ℝ):ℂ)+
    Qg*((H (fVec k) (eVec j)-H (eVec k) (fVec j):ℝ):ℂ))/4)*w j*conj (w k))=
   2*((((∑j,∑k,((w j).re*(w k).re*H (eVec j) (eVec k)+(w j).re*(w k).im*H (eVec j) (fVec k)+
     (w j).im*(w k).re*H (fVec j) (eVec k)+(w j).im*(w k).im*H (fVec j) (fVec k))+
    ∑j,∑k,((-(w j).im)*(-(w k).im)*H (eVec j) (eVec k)+(-(w j).im)*(w k).re*H (eVec j) (fVec k)+
     (w j).re*(-(w k).im)*H (fVec j) (eVec k)+(w j).re*(w k).re*H (fVec j) (fVec k)))/4:ℝ):ℂ)):=by
  have hL:2*(∑j:Fin n,∑k:Fin n,
    ((((H (eVec k) (eVec j)+H (fVec k) (fVec j):ℝ):ℂ)+
     Qg*((H (fVec k) (eVec j)-H (eVec k) (fVec j):ℝ):ℂ))/4)*w j*conj (w k))=
    ∑j:Fin n,∑k:Fin n,
     (((((H (eVec k) (eVec j)+H (fVec k) (fVec j):ℝ):ℂ)+
      Qg*((H (fVec k) (eVec j)-H (eVec k) (fVec j):ℝ):ℂ))/4)*w j*conj (w k)+
     ((((H (eVec j) (eVec k)+H (fVec j) (fVec k):ℝ):ℂ)+
      Qg*((H (fVec j) (eVec k)-H (eVec j) (fVec k):ℝ):ℂ))/4)*w k*conj (w j)):=by
   rw[two_mul]
   conv_lhs=>arg 2; rw[Finset.sum_comm]
   rw[←Finset.sum_add_distrib]
   refine Qd rfl fun j _=>by rw[←Finset.sum_add_distrib]
  rw[hL]
  simp_rw[hpair]
  push_cast
  rw[←Finset.sum_add_distrib]
  simp_rw[←Finset.sum_add_distrib]
  rw[Finset.sum_div,Finset.mul_sum]
  refine Qd rfl fun j _=>?_
  rw[Finset.sum_div,Finset.mul_sum]
  refine Qd rfl fun k _=>?_
  ring
 exact mul_left_cancel₀ (two_ne_zero:(2:ℂ)≠0) htwice
def sgn {n:ℕ} (j:Fin n) (J:Finset (Fin n)):ℂ:=
 (-1:ℂ)^(J.filter (fun k=>k< j)).card
lemma zGs {n:ℕ}(j:Fin n)(J:Finset (Fin n)):sgn j J*sgn j J=1:=by
 simp only[sgn,←pow_add,←two_mul,pow_mul,neg_one_sq,one_pow]
lemma zCi {n:ℕ}(j:Fin n)(J:Finset (Fin n)):conj (sgn j J)=sgn j J:=by
 simp[sgn]
lemma zHa {n:ℕ}{L:Finset (Fin n)}{j k:Fin n}
 (hj:j∈L)(hk:k∈L)(hne:j≠k) :
 sgn j L*sgn k (L.erase j)= -(sgn k L*sgn j (L.erase k)):=by
 have hcard_lt:∀a b:Fin n,a∈L→ b∈L→ a< b→
   ((L.erase b).filter (· < a)).card=(L.filter (· < a)).card∧
   (L.filter (· < b)).card=((L.erase a).filter (· < b)).card+1:=by
  intro a b ha hb hab
  constructor
  ·congr 1; ext x; simp only[Finset.mem_filter,Finset.mem_erase]
   exact⟨fun ⟨⟨_,hx⟩,hxa⟩=>⟨hx,hxa⟩,fun ⟨hx,hxa⟩=>⟨⟨ne_of_lt (lt_trans hxa hab),hx⟩,hxa⟩⟩
  ·have h1:L.filter (· < b)=insert a ((L.erase a).filter (· < b)):=by
    ext x; simp only[Finset.mem_filter,Finset.mem_insert,Finset.mem_erase]
    by_cases hxa:x=a
    ·subst hxa; simp[ha,hab]
    ·simp[hxa]
   rw[h1,Finset.card_insert_of_notMem]
   simp
 rcases lt_or_gt_of_ne hne with hjk | hkj
 ·obtain⟨h1,h2⟩:=hcard_lt j k hj hk hjk
  simp only[sgn,h1,h2,pow_succ]
  ring
 ·obtain⟨h1,h2⟩:=hcard_lt k j hk hj hkj
  simp only[sgn,h1,h2,pow_succ]
  ring
lemma zJp {n:ℕ}{M:Finset (Fin n)}{j k:Fin n}
 (hj:j ∉ M)(hk:k ∉ M)(hne:j≠k) :
 sgn j (insert j (insert k M))*sgn k (insert j (insert k M))=
 -(sgn j (insert j M)*sgn k (insert k M)):=by
  have hL:insert j (insert k M)=insert k (insert j M):=Finset.insert_comm j k M
  have h1:(insert j (insert k M)).erase j=insert k M:=by
    rw[Finset.erase_insert (by simp[hne,hj])]
  have h2:(insert j (insert k M)).erase k=insert j M:=by
    rw[hL,Finset.erase_insert (by simp[hne.symm,hk])]
  have hf:=zHa (L:=insert j (insert k M)) (j:=j) (k:=k)
    (by simp) (by simp) hne
  rw[h1,h2]at hf
  have hmul:sgn j (insert j (insert k M))*sgn k (insert j (insert k M))=
      (sgn j (insert j (insert k M))*sgn k (insert k M))*
      (sgn k (insert j (insert k M))*sgn j (insert j M))*
      (sgn j (insert j M)*sgn k (insert k M)):=by
    calc sgn j (insert j (insert k M))*sgn k (insert j (insert k M))
        = sgn j (insert j (insert k M))*sgn k (insert j (insert k M))*
            (sgn j (insert j M)*sgn j (insert j M))*(sgn k (insert k M)*sgn k (insert k M)):=by
            rw[zGs,zGs]; ring
      _=_:=by ring
  rw[hmul,hf]
  have hsq:(sgn k (insert j (insert k M))*sgn j (insert j M))*
      (sgn k (insert j (insert k M))*sgn j (insert j M))=1:=by
    calc _=(sgn k (insert j (insert k M))*sgn k (insert j (insert k M)))*
              (sgn j (insert j M)*sgn j (insert j M)):=by ring
      _=1:=by rw[zGs,zGs,mul_one]
  calc -(sgn k (insert j (insert k M))*sgn j (insert j M))*
        (sgn k (insert j (insert k M))*sgn j (insert j M))*
        (sgn j (insert j M)*sgn k (insert k M))
      = -((sgn k (insert j (insert k M))*sgn j (insert j M))*
          (sgn k (insert j (insert k M))*sgn j (insert j M)))*
        (sgn j (insert j M)*sgn k (insert k M)):=by ring
    _= -(sgn j (insert j M)*sgn k (insert k M)):=by rw[hsq]; ring
noncomputable def zAn {n:ℕ} (φ:E n→ ℝ) (j:Fin n) (f:E n→ ℂ) (z:E n):ℂ:=
 zAb j f z-zAb j (fun x=>(φ x:ℂ)) z*f z
noncomputable def zAd {n:ℕ} (q:ℕ) (u:Form n):Form n:=
 fun L z=>if L.card=q+1 then ∑j∈L,sgn j L*zAa j (u (L.erase j)) z else 0
noncomputable def zAg {n:ℕ} (φ:E n→ ℝ) (q:ℕ) (u:Form n):Form n:=
 fun M z=>if M.card=q-1 then
  -(∑j∈Finset.univ.filter (fun j=>j ∉ M),sgn j (insert j M)*zAn φ j (u (insert j M)) z)
 else 0
lemma zDb {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 {φ:E n→ ℝ}(hφ:ContDiffOn ℝ 2 φ Ω){A g:E n→ ℂ}
 (hA:ContDiff ℝ ∞ A)(hAsupp:HasCompactSupport A)(hAtsupp:tsupport A⊆Ω)
 (hg:ContDiffOn ℝ 1 g Ω)(j:Fin n) :
 ∫z in Ω,zAn φ j A z*conj (g z)*(Qa (-φ z):ℂ)=
 -(∫z in Ω,A z*conj (zAa j g z)*(Qa (-φ z):ℂ)):=by
 let F:E n→ ℂ:=fun z=>if z∈Ω then A z*conj (g z)*(Qa (-φ z):ℂ) else 0
 have hF_supp:HasCompactSupport F:=
  Qf hAsupp fun z hz=>by
   by_contra hnot
   have hAz:A z=0:=image_eq_zero_of_notMem_tsupport hnot
   exact hz (by simp[F,hAz])
 have hF_smooth:ContDiff ℝ 1 F:=by
  refine contDiff_iff_contDiffAt.mpr fun z=>?_
  by_cases hz:z∈Ω
  ·have heq:F=ᶠ[𝓝 z] fun x=>A x*conj (g x)*(Qa (-φ x):ℂ):=by
    filter_upwards[hΩ.mem_nhds hz]with x hx; simp[F,hx]
   have hφ1:ContDiffAt ℝ 1 φ z:=(hφ.contDiffAt (hΩ.mem_nhds hz)).of_le (by decide)
   have hg1:ContDiffAt ℝ 1 g z:=hg.contDiffAt (hΩ.mem_nhds hz)
   have hA1:ContDiffAt ℝ 1 A z:=(hA.contDiffAt).of_le zBz
   have hexp:ContDiffAt ℝ 1 (fun x=>(Qa (-φ x):ℂ)) z:=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (hφ1.neg.exp)
   exact((hA1.mul (Complex.conjCLE.contDiff.contDiffAt.comp z hg1)).mul hexp).congr_of_eventuallyEq heq
  ·have hnot:z ∉ tsupport A:=fun hm=>hz (hAtsupp hm)
   have hzero:A=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hnot
   have heq:F=ᶠ[𝓝 z] 0:=by
    filter_upwards[hzero]with x hx; simp[F,hx]
   exact contDiffAt_const.congr_of_eventuallyEq heq
 have h0:∫z:E n,zAb j F z=0:=zFf hF_smooth hF_supp j
 have hF_del_eq:∀z:E n,
   zAb j F z=
    (if z∈Ω then zAn φ j A z*conj (g z)*(Qa (-φ z):ℂ) else 0)+
    (if z∈Ω then A z*conj (zAa j g z)*(Qa (-φ z):ℂ) else 0):=by
  intro z
  by_cases hz:z∈Ω
  ·simp only[hz,↓reduceIte]
   have heq:F=ᶠ[𝓝 z] fun x=>(A x*(Qa (-φ x):ℂ))*conj (g x):=by
    filter_upwards[hΩ.mem_nhds hz]with x hx; simp[F,hx]; ring
   have hdel_eq:zAb j F z=zAb j (fun x=>(A x*(Qa (-φ x):ℂ))*conj (g x)) z:=by
    simp only[zAb,heq.fderiv_eq]
   rw[hdel_eq]
   have hAd:Qc ℝ A z:=hA.differentiable (by simp) z
   have hφd:Qc ℝ φ z:=(hφ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by decide)
   have hexpd:Qc ℝ (fun x=>(Qa (-φ x):ℂ)) z:=
    Complex.ofRealCLM.differentiableAt.comp z (hφd.neg.exp)
   have hgd:Qc ℝ g z:=(hg.contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero
   have hgc:Qc ℝ (fun x=>conj (g x)) z:=
    Complex.conjCLE.differentiableAt.comp z hgd
   have hAe:Qc ℝ (fun x=>A x*(Qa (-φ x):ℂ)) z:=hAd.mul hexpd
   rw[zEa j hAe hgc,zEa j hAd hexpd,
    zGx j hφd,←zGy j hgd]
   simp only[zAn]
   ring
  ·simp only[hz,↓reduceIte,add_zero]
   have hnot:z ∉ tsupport A:=fun hm=>hz (hAtsupp hm)
   have hzero:A=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hnot
   have heq:F=ᶠ[𝓝 z] 0:=by
    filter_upwards[hzero]with x hx; simp[F,hx]
   simp[zAb,heq.fderiv_eq]
 have hcont1:Continuous (fun z=>if z∈Ω then zAn φ j A z*conj (g z)*(Qa (-φ z):ℂ) else 0):=by
  refine continuous_iff_continuousAt.mpr fun z=>?_
  by_cases hz:z∈Ω
  ·have heq:(fun x=>if x∈Ω then zAn φ j A x*conj (g x)*(Qa (-φ x):ℂ) else 0)=ᶠ[𝓝 z]
     fun x=>zAn φ j A x*conj (g x)*(Qa (-φ x):ℂ):=by
    filter_upwards[hΩ.mem_nhds hz]with x hx; simp[hx]
   rw[continuousAt_congr heq]
   have hφc:ContinuousAt (zAb j (fun x=>(φ x:ℂ))) z:=by
    have h1:=((Complex.ofRealCLM.contDiff.contDiffAt.comp z (hφ.contDiffAt (hΩ.mem_nhds hz))).fderiv_right (m:=1) (by decide)).continuousAt
    exact(((Qb ℝ ℂ (eVec j)).continuous.continuousAt.comp h1).sub
     (continuousAt_const.mul ((Qb ℝ ℂ (fVec j)).continuous.continuousAt.comp h1))).div_const 2
   have hAc:ContinuousAt (zAb j A) z:=by
    have h1:ContinuousAt (fderiv ℝ A) z:=
     ((hA.contDiffAt (x:=z)).of_le zBz).continuousAt_fderiv one_ne_zero
    exact(((Qb ℝ ℂ (eVec j)).continuous.continuousAt.comp h1).sub
     (continuousAt_const.mul ((Qb ℝ ℂ (fVec j)).continuous.continuousAt.comp h1))).div_const 2
   have hgc:ContinuousAt (fun x=>conj (g x)) z:=
    Complex.conjCLE.continuous.continuousAt.comp (hg.contDiffAt (hΩ.mem_nhds hz)).continuousAt
   have hexpc:ContinuousAt (fun x=>(Qa (-φ x):ℂ)) z:=
    Complex.ofRealCLM.continuous.continuousAt.comp (Real.continuous_exp.continuousAt.comp (hφ.contDiffAt (hΩ.mem_nhds hz)).continuousAt.neg)
   exact((hAc.sub (hφc.mul hA.continuous.continuousAt)).mul hgc).mul hexpc
  ·have hnot:z ∉ tsupport A:=fun hm=>hz (hAtsupp hm)
   have hzero:A=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hnot
   have heq:(fun x=>if x∈Ω then zAn φ j A x*conj (g x)*(Qa (-φ x):ℂ) else 0)=ᶠ[𝓝 z] 0:=by
    filter_upwards[hzero.eventually_nhds]with x hx
    have hxeq:A=ᶠ[𝓝 x] 0:=hx
    have hfd:fderiv ℝ A x=0:=by rw[hxeq.fderiv_eq]; simp
    by_cases hxΩ:x∈Ω
    ·simp[hxΩ,zAn,zAb,hfd,hxeq.self_of_nhds]
    ·simp[hxΩ]
   rw[continuousAt_congr heq]; exact continuousAt_const
 have hcont2:Continuous (fun z=>if z∈Ω then A z*conj (zAa j g z)*(Qa (-φ z):ℂ) else 0):=by
  refine continuous_iff_continuousAt.mpr fun z=>?_
  by_cases hz:z∈Ω
  ·have heq:(fun x=>if x∈Ω then A x*conj (zAa j g x)*(Qa (-φ x):ℂ) else 0)=ᶠ[𝓝 z]
     fun x=>A x*conj (zAa j g x)*(Qa (-φ x):ℂ):=by
    filter_upwards[hΩ.mem_nhds hz]with x hx; simp[hx]
   rw[continuousAt_congr heq]
   have h1:=(hg.contDiffAt (hΩ.mem_nhds hz)).continuousAt_fderiv one_ne_zero
   have hdb:ContinuousAt (zAa j g) z:=
    (((Qb ℝ ℂ (eVec j)).continuous.continuousAt.comp h1).add
     (continuousAt_const.mul ((Qb ℝ ℂ (fVec j)).continuous.continuousAt.comp h1))).div_const 2
   have hexpc:ContinuousAt (fun x=>(Qa (-φ x):ℂ)) z:=
    Complex.ofRealCLM.continuous.continuousAt.comp (Real.continuous_exp.continuousAt.comp (hφ.contDiffAt (hΩ.mem_nhds hz)).continuousAt.neg)
   exact(hA.continuous.continuousAt.mul (Complex.conjCLE.continuous.continuousAt.comp hdb)).mul hexpc
  ·have hnot:z ∉ tsupport A:=fun hm=>hz (hAtsupp hm)
   have hzero:A=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hnot
   have heq:(fun x=>if x∈Ω then A x*conj (zAa j g x)*(Qa (-φ x):ℂ) else 0)=ᶠ[𝓝 z] 0:=by
    filter_upwards[hzero]with x hx; simp[hx]
   rw[continuousAt_congr heq]; exact continuousAt_const
 have hsupp1:HasCompactSupport (fun z=>if z∈Ω then zAn φ j A z*conj (g z)*(Qa (-φ z):ℂ) else 0):=
  Qf hAsupp fun z hz=>by
   by_contra hnot
   have hzero:A=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hnot
   have hfd:fderiv ℝ A z=0:=by rw[hzero.fderiv_eq]; simp
   exact hz (by by_cases h:z∈Ω<;> simp[h,zAn,zAb,hfd,hzero.self_of_nhds])
 have hsupp2:HasCompactSupport (fun z=>if z∈Ω then A z*conj (zAa j g z)*(Qa (-φ z):ℂ) else 0):=
  Qf hAsupp fun z hz=>by
   by_contra hnot
   have hAz:A z=0:=image_eq_zero_of_notMem_tsupport hnot
   exact hz (by simp[hAz])
 have hint1:Integrable _ (volume:Measure (E n)):=hcont1.integrable_of_hasCompactSupport hsupp1
 have hint2:Integrable _ (volume:Measure (E n)):=hcont2.integrable_of_hasCompactSupport hsupp2
 have hsplit:∫z:E n,zAb j F z=
   (∫z in Ω,zAn φ j A z*conj (g z)*(Qa (-φ z):ℂ))+
   (∫z in Ω,A z*conj (zAa j g z)*(Qa (-φ z):ℂ)):=by
  simp_rw[hF_del_eq]
  rw[integral_add hint1 hint2]
  simp only[←integral_indicator hΩ.measurableSet,Set.indicator]
 rw[hsplit]at h0
 exact eq_neg_of_add_eq_zero_left h0
lemma zEt {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 {φ:E n→ ℝ}(hφ:ContDiffOn ℝ 2 φ Ω){A g:E n→ ℂ}
 (hA:ContDiffOn ℝ 1 A Ω)(hg:ContDiff ℝ ∞ g)(hgsupp:HasCompactSupport g)
 (hgtsupp:tsupport g⊆Ω)(k:Fin n) :
 ∫z in Ω,zAa k A z*conj (g z)*(Qa (-φ z):ℂ)=
 -(∫z in Ω,A z*conj (zAn φ k g z)*(Qa (-φ z):ℂ)):=by
 have h1:=zDb hΩ hφ hg hgsupp hgtsupp hA k
 have h2:=congrArg (starRingEnd ℂ) h1
 rw[map_neg,←integral_conj,←integral_conj]at h2
 have hL:(fun z=>conj (zAn φ k g z*conj (A z)*(Qa (-φ z):ℂ)))=
   fun z=>A z*conj (zAn φ k g z)*(Qa (-φ z):ℂ):=by
  funext z; simp only[map_mul,Complex.conj_ofReal,starRingEnd_self_apply]; ring
 have hR:(fun z=>conj (g z*conj (zAa k A z)*(Qa (-φ z):ℂ)))=
   fun z=>zAa k A z*conj (g z)*(Qa (-φ z):ℂ):=by
  funext z; simp only[map_mul,Complex.conj_ofReal,starRingEnd_self_apply]; ring
 rw[hL,hR]at h2
 exact(neg_eq_iff_eq_neg.mpr h2).symm
lemma zGi {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 {φ:E n→ ℝ}(hφ:ContDiffOn ℝ 2 φ Ω){A B:E n→ ℂ}
 (hA:ContDiff ℝ ∞ A)(hAsupp:HasCompactSupport A)(hAtsupp:tsupport A⊆Ω)
 (hB:ContDiff ℝ ∞ B)(hBsupp:HasCompactSupport B)(hBtsupp:tsupport B⊆Ω)
 (j k:Fin n) :
 (∫z in Ω,zAn φ j A z*conj (zAn φ k B z)*(Qa (-φ z):ℂ)) -
 (∫z in Ω,zAa k A z*conj (zAa j B z)*(Qa (-φ z):ℂ))=
 ∫z in Ω,zAa k (zAb j (fun x=>(φ x:ℂ))) z*A z*conj (B z)*(Qa (-φ z):ℂ):=by
  have hdelB_smooth:ContDiffOn ℝ 1 (zAn φ k B) Ω:=by
    have hB1:ContDiffOn ℝ 1 (zAb k B) Ω:=by
      have hfd:ContDiffOn ℝ 1 (fderiv ℝ B) Ω:=
        ((hB.of_le zAx).fderiv_right (m:=1) (by decide)).contDiffOn
      have he:=(Qb ℝ ℂ (eVec k)).contDiff.contDiffOn.comp hfd (mapsTo_univ _ _)
      have hf:=(Qb ℝ ℂ (fVec k)).contDiff.contDiffOn.comp hfd (mapsTo_univ _ _)
      exact(he.sub (contDiffOn_const.mul hf)).div_const 2
    have hφ1:ContDiffOn ℝ 1 (zAb k (fun x=>(φ x:ℂ))) Ω:=by
      have hφc:ContDiffOn ℝ 2 (fun x=>(φ x:ℂ)) Ω:=
        Complex.ofRealCLM.contDiff.contDiffOn.comp hφ (mapsTo_univ _ _)
      have hfd:ContDiffOn ℝ 1 (fderiv ℝ (fun x=>(φ x:ℂ))) Ω:=
        hφc.fderiv_of_isOpen hΩ (m:=1) (by decide)
      have he:=(Qb ℝ ℂ (eVec k)).contDiff.contDiffOn.comp hfd (mapsTo_univ _ _)
      have hf:=(Qb ℝ ℂ (fVec k)).contDiff.contDiffOn.comp hfd (mapsTo_univ _ _)
      exact(he.sub (contDiffOn_const.mul hf)).div_const 2
    exact hB1.sub (hφ1.mul (hB.of_le zBz).contDiffOn)
  have hdbB_smooth:ContDiff ℝ ∞ (zAa j B):=by
    have hfd:ContDiff ℝ ∞ (fderiv ℝ B):=hB.fderiv_right (by simp)
    have he:=(Qb ℝ ℂ (eVec j)).contDiff.comp hfd
    have hf:=(Qb ℝ ℂ (fVec j)).contDiff.comp hfd
    exact(he.add (contDiff_const.mul hf)).div_const 2
  have hdbB_tsupp:tsupport (zAa j B)⊆Ω:=by
    refine subset_trans (closure_minimal (fun z hz=>?_) isClosed_closure) hBtsupp
    by_contra hnot
    have hzero:B=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd:fderiv ℝ B z=0:=by rw[hzero.fderiv_eq]; simp
    exact hz (by simp[zAj,hfd])
  have hdbB_supp:HasCompactSupport (zAa j B):=
    Qf hBsupp fun z hz=>by
      by_contra hnot
      have hzero:B=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hnot
      have hfd:fderiv ℝ B z=0:=by rw[hzero.fderiv_eq]; simp
      exact hz (by simp[zAj,hfd])
  have hI1:=zDb hΩ hφ hA hAsupp hAtsupp hdelB_smooth j
  have hI2:=zEt hΩ hφ (hA.of_le zBz).contDiffOn hdbB_smooth hdbB_supp hdbB_tsupp k
  rw[hI1,hI2,sub_neg_eq_add]
  have hpt:∀z∈Ω,
      zAn φ k (zAa j B) z-zAa j (zAn φ k B) z=
        zAa j (zAb k (fun x=>(φ x:ℂ))) z*B z:=by
    intro z hz
    have hφ2:ContDiffAt ℝ 2 (fun x=>(φ x:ℂ)) z:=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z (hφ.contDiffAt (hΩ.mem_nhds hz))
    have hφ_dl_d:Qc ℝ (zAb k (fun x=>(φ x:ℂ))) z:=by
      have hfd:Qc ℝ (fderiv ℝ (fun x=>(φ x:ℂ))) z:=
        (hφ2.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
      have he:Qc ℝ (fun x=>fderiv ℝ (fun y=>(φ y:ℂ)) x (eVec k)) z:=
        (Qb ℝ ℂ (eVec k)).differentiableAt.comp z hfd
      have hf:Qc ℝ (fun x=>fderiv ℝ (fun y=>(φ y:ℂ)) x (fVec k)) z:=
        (Qb ℝ ℂ (fVec k)).differentiableAt.comp z hfd
      have hrew:zAb k (fun x=>(φ x:ℂ))=
          fun x=>(fderiv ℝ (fun y=>(φ y:ℂ)) x (eVec k)-Qg*fderiv ℝ (fun y=>(φ y:ℂ)) x (fVec k))*(2:ℂ)⁻¹:=by
        funext x; exact div_eq_mul_inv _ _
      rw[hrew]
      exact(he.sub ((differentiableAt_const Qg).mul hf)).mul (differentiableAt_const (2:ℂ)⁻¹)
    have hB_dl_d:Qc ℝ (zAb k B) z:=by
      have hfd:Qc ℝ (fderiv ℝ B) z:=
        ((hB.contDiffAt.of_le zAx).fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
      have he:Qc ℝ (fun x=>fderiv ℝ B x (eVec k)) z:=
        (Qb ℝ ℂ (eVec k)).differentiableAt.comp z hfd
      have hf:Qc ℝ (fun x=>fderiv ℝ B x (fVec k)) z:=
        (Qb ℝ ℂ (fVec k)).differentiableAt.comp z hfd
      have hrew:zAb k B=
          fun x=>(fderiv ℝ B x (eVec k)-Qg*fderiv ℝ B x (fVec k))*(2:ℂ)⁻¹:=by
        funext x; exact div_eq_mul_inv _ _
      rw[hrew]
      exact(he.sub ((differentiableAt_const Qg).mul hf)).mul (differentiableAt_const (2:ℂ)⁻¹)
    have hBd:Qc ℝ B z:=hB.differentiable (by simp) z
    have hsub_d:zAa j (zAn φ k B) z=
        zAa j (zAb k B) z -
          (zAa j (zAb k (fun x=>(φ x:ℂ))) z*B z+
            zAb k (fun x=>(φ x:ℂ)) z*zAa j B z):=by
      have hrew:zAn φ k B=fun x=>zAb k B x+(-1:ℂ)*(zAb k (fun y=>(φ y:ℂ)) x*B x):=by
        funext x; simp[zAn]; ring
      have hmuld:Qc ℝ (fun x=>zAb k (fun y=>(φ y:ℂ)) x*B x) z:=hφ_dl_d.mul hBd
      have hnegd:Qc ℝ (fun x=>(-1:ℂ)*(zAb k (fun y=>(φ y:ℂ)) x*B x)) z:=
        (differentiableAt_const (-1:ℂ)).mul hmuld
      rw[hrew,zDs j hB_dl_d hnegd,zBi (-1) j hmuld,zBf j hφ_dl_d hBd]
      ring
    simp only[zAn,hsub_d,zDj (hB.contDiffAt.of_le zAx) k j]
    ring
  have hconj_hess:∀z∈Ω,
      conj (zAa j (zAb k (fun x=>(φ x:ℂ))) z)=
        zAa k (zAb j (fun x=>(φ x:ℂ))) z:=by
    intro z hz
    have hφ2:ContDiffAt ℝ 2 (fun x=>(φ x:ℂ)) z:=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z (hφ.contDiffAt (hΩ.mem_nhds hz))
    have hφ_dl_d:Qc ℝ (zAb k (fun x=>(φ x:ℂ))) z:=by
      have hfd:Qc ℝ (fderiv ℝ (fun x=>(φ x:ℂ))) z:=
        (hφ2.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
      have he:Qc ℝ (fun x=>fderiv ℝ (fun y=>(φ y:ℂ)) x (eVec k)) z:=
        (Qb ℝ ℂ (eVec k)).differentiableAt.comp z hfd
      have hf:Qc ℝ (fun x=>fderiv ℝ (fun y=>(φ y:ℂ)) x (fVec k)) z:=
        (Qb ℝ ℂ (fVec k)).differentiableAt.comp z hfd
      have hrew:zAb k (fun x=>(φ x:ℂ))=
          fun x=>(fderiv ℝ (fun y=>(φ y:ℂ)) x (eVec k)-Qg*fderiv ℝ (fun y=>(φ y:ℂ)) x (fVec k))*(2:ℂ)⁻¹:=by
        funext x; exact div_eq_mul_inv _ _
      rw[hrew]
      exact(he.sub ((differentiableAt_const Qg).mul hf)).mul (differentiableAt_const (2:ℂ)⁻¹)
    rw[zGy j hφ_dl_d]
    have hce:(fun x=>conj (zAb k (fun y=>(φ y:ℂ)) x))=ᶠ[𝓝 z]
        zAa k (fun y=>(φ y:ℂ)):=by
      filter_upwards[hΩ.mem_nhds hz]with x hx
      have hd:Qc ℝ (fun y=>(φ y:ℂ)) x:=
        Complex.ofRealCLM.differentiableAt.comp x ((hφ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by decide))
      rw[zKk k hd]
      congr 1; funext y; exact Complex.conj_ofReal (φ y)
    have hdel_eq:zAb j (fun x=>conj (zAb k (fun y=>(φ y:ℂ)) x)) z=
        zAb j (zAa k (fun y=>(φ y:ℂ))) z:=by
      rw[zAb,zAb,hce.fderiv_eq]
    rw[hdel_eq,zDj hφ2 j k]
  have hint_fn:∀{F:E n→ ℂ},ContinuousOn F Ω→ (∀z∈Ω,z ∉ tsupport A→ F z=0)→
      IntegrableOn F Ω volume:=by
    intro F hF hzero
    have hK:IsCompact (tsupport A):=hAsupp
    have hF_ext:Continuous (fun z=>if z∈Ω then F z else 0):=by
      refine continuous_iff_continuousAt.mpr fun z=>?_
      by_cases hz:z∈Ω
      · have heq:(fun x=>if x∈Ω then F x else 0)=ᶠ[𝓝 z] F:=by
          filter_upwards[hΩ.mem_nhds hz]with x hx; simp[hx]
        rw[continuousAt_congr heq]; exact hF.continuousAt (hΩ.mem_nhds hz)
      · have hnot:z ∉ tsupport A:=fun hm=>hz (hAtsupp hm)
        have heq:(fun x=>if x∈Ω then F x else 0)=ᶠ[𝓝 z] 0:=by
          filter_upwards[(isClosed_closure.isOpen_compl).mem_nhds hnot]with x hx
          by_cases hxΩ:x∈Ω
          · simp[hxΩ,hzero x hxΩ hx]
          · simp[hxΩ]
        rw[continuousAt_congr heq]; exact continuousAt_const
    have hsuppF:HasCompactSupport (fun z=>if z∈Ω then F z else 0):=
      Qf hK fun z hz=>by
        by_contra hnot
        refine hz ?_
        by_cases hx:z∈Ω
        · simp[hx,hzero z hx hnot]
        · simp[hx]
    exact(hF_ext.integrable_of_hasCompactSupport hsuppF).integrableOn.congr_fun
      (fun z hz=>by simp[hz]) hΩ.measurableSet
  have hcont_exp:ContinuousOn (fun z=>(Qa (-φ z):ℂ)) Ω:=
    Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg)
  have hcont_dbar_delB:ContinuousOn (zAa j (zAn φ k B)) Ω:=by
    have hfd:=hdelB_smooth.continuousOn_fderiv_of_isOpen hΩ le_rfl
    have he:=(Qb ℝ ℂ (eVec j)).continuous.comp_continuousOn hfd
    have hf:=(Qb ℝ ℂ (fVec j)).continuous.comp_continuousOn hfd
    exact(he.add (continuousOn_const.mul hf)).div_const 2
  have hcont_del_dbarB:ContinuousOn (zAn φ k (zAa j B)) Ω:=by
    have hfdB:ContinuousOn (fderiv ℝ (zAa j B)) Ω:=(hdbB_smooth.continuous_fderiv (by simp)).continuousOn
    have h1:ContinuousOn (zAb k (zAa j B)) Ω:=
      (((Qb ℝ ℂ (eVec k)).continuous.comp_continuousOn hfdB).sub
        (continuousOn_const.mul ((Qb ℝ ℂ (fVec k)).continuous.comp_continuousOn hfdB))).div_const 2
    have hφc:ContDiffOn ℝ 2 (fun x=>(φ x:ℂ)) Ω:=
      Complex.ofRealCLM.contDiff.contDiffOn.comp hφ (mapsTo_univ _ _)
    have hfdφ:=hφc.continuousOn_fderiv_of_isOpen hΩ (by decide)
    have h2:ContinuousOn (zAb k (fun x=>(φ x:ℂ))) Ω:=
      (((Qb ℝ ℂ (eVec k)).continuous.comp_continuousOn hfdφ).sub
        (continuousOn_const.mul ((Qb ℝ ℂ (fVec k)).continuous.comp_continuousOn hfdφ))).div_const 2
    exact h1.sub (h2.mul hdbB_smooth.continuous.continuousOn)
  have hi1:IntegrableOn (fun z=>A z*conj (zAa j (zAn φ k B) z)*(Qa (-φ z):ℂ)) Ω volume:=
    hint_fn ((hA.continuous.continuousOn.mul (Complex.conjCLE.continuous.comp_continuousOn hcont_dbar_delB)).mul hcont_exp)
      fun z _ hnot=>by simp[image_eq_zero_of_notMem_tsupport hnot]
  have hi2:IntegrableOn (fun z=>A z*conj (zAn φ k (zAa j B) z)*(Qa (-φ z):ℂ)) Ω volume:=
    hint_fn ((hA.continuous.continuousOn.mul (Complex.conjCLE.continuous.comp_continuousOn hcont_del_dbarB)).mul hcont_exp)
      fun z _ hnot=>by simp[image_eq_zero_of_notMem_tsupport hnot]
  rw[neg_add_eq_sub,←integral_sub hi2 hi1]
  refine setIntegral_congr_fun hΩ.measurableSet fun z hz=>?_
  have hptz:=hpt z hz
  have hcz:=hconj_hess z hz
  calc A z*conj (zAn φ k (zAa j B) z)*(Qa (-φ z):ℂ) -
        A z*conj (zAa j (zAn φ k B) z)*(Qa (-φ z):ℂ)
      = A z*conj (zAn φ k (zAa j B) z-zAa j (zAn φ k B) z)*(Qa (-φ z):ℂ):=by
          rw[map_sub]; ring
    _=A z*conj (zAa j (zAb k (fun x=>(φ x:ℂ))) z*B z)*(Qa (-φ z):ℂ):=by
          rw[hptz]
    _=zAa k (zAb j (fun x=>(φ x:ℂ))) z*A z*conj (B z)*(Qa (-φ z):ℂ):=by
          rw[map_mul,hcz]; ring
noncomputable def zAq {n:ℕ} (u:Form n) (M:Finset (Fin n)) (z:E n):E n:=
 ∑j:Fin n,(if j ∉ M then sgn j (insert j M)*u (insert j M) z else 0)•eVec j
lemma zFc {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 {φ:E n→ ℝ}(hφ:ContDiffOn ℝ 2 φ Ω){q:ℕ}(hq:1≤ q)
 {u:Form n}(hu_smooth:∀J,ContDiff ℝ ∞ (u J))
 (hu_supp:∀J,HasCompactSupport (u J))(hu_tsupp:∀J,tsupport (u J)⊆Ω) :
 (∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=q+1),
 ∫z in Ω,‖zAd q u L z‖^2*Qa (-φ z))+
 (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=q-1),
 ∫z in Ω,‖zAg φ q u M z‖^2*Qa (-φ z))=
 (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=q),
 ∑j:Fin n,∫z in Ω,‖zAa j (u J) z‖^2*Qa (-φ z))+
 (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=q-1),
 ∫z in Ω,(levi φ z (zAq u M z)/4)*Qa (-φ z)):=by
 apply Complex.ofReal_injective
 push_cast
 have hnorm_mul:∀(f:E n→ ℂ),
   (↑(∫z in Ω,‖f z‖^2*Qa (-φ z)):ℂ)=
    ∫z in Ω,f z*conj (f z)*(Qa (-φ z):ℂ):=by
  intro f
  rw[←integral_complex_ofReal]
  refine setIntegral_congr_fun hΩ.measurableSet fun z _=>?_
  rw[Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast; rfl
 simp_rw[hnorm_mul]
 have hU_compact:IsCompact (⋃ J:Finset (Fin n),tsupport (u J)):=
  isCompact_iUnion fun J=>hu_supp J
 have hU_sub:(⋃ J:Finset (Fin n),tsupport (u J))⊆Ω:=
  iUnion_subset hu_tsupp
 have hint_U:∀{F:E n→ ℂ},ContinuousOn F Ω→
   (∀z∈Ω,z ∉ (⋃ J:Finset (Fin n),tsupport (u J))→ F z=0)→
   IntegrableOn F Ω volume:=by
  intro F hF hzero
  have hF_ext:Continuous (fun z=>if z∈Ω then F z else 0):=by
   refine continuous_iff_continuousAt.mpr fun z=>?_
   by_cases hz:z∈Ω
   ·have heq:(fun x=>if x∈Ω then F x else 0)=ᶠ[𝓝 z] F:=by
     filter_upwards[hΩ.mem_nhds hz]with x hx; simp[hx]
    rw[continuousAt_congr heq]; exact hF.continuousAt (hΩ.mem_nhds hz)
   ·have hnot:z ∉ (⋃ J:Finset (Fin n),tsupport (u J)):=fun hm=>hz (hU_sub hm)
    have hopen:IsOpen (⋃ J:Finset (Fin n),tsupport (u J))ᶜ:=
     (isClosed_iUnion_of_finite fun J=>isClosed_closure).isOpen_compl
    have heq:(fun x=>if x∈Ω then F x else 0)=ᶠ[𝓝 z] 0:=by
     filter_upwards[hopen.mem_nhds hnot]with x hx
     by_cases hxΩ:x∈Ω
     ·simp[hxΩ,hzero x hxΩ hx]
     ·simp[hxΩ]
    rw[continuousAt_congr heq]; exact continuousAt_const
  have hsuppF:HasCompactSupport (fun z=>if z∈Ω then F z else 0):=
   Qf hU_compact fun z hz=>by
    by_contra hnot
    refine hz ?_
    by_cases hx:z∈Ω
    ·simp[hx,hzero z hx hnot]
    ·simp[hx]
  exact(hF_ext.integrable_of_hasCompactSupport hsuppF).integrableOn.congr_fun
   (fun z hz=>by simp[hz]) hΩ.measurableSet
 have hcont_exp:ContinuousOn (fun z=>(Qa (-φ z):ℂ)) Ω:=
  Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg)
 have hdb_cont:∀(J:Finset (Fin n)) (j:Fin n),Continuous (zAa j (u J)):=fun J j=>by
  have hfd:=(hu_smooth J).continuous_fderiv (by simp)
  exact(((Qb ℝ ℂ (eVec j)).continuous.comp hfd).add
   (continuous_const.mul ((Qb ℝ ℂ (fVec j)).continuous.comp hfd))).div_const 2
 have hdl_cont:∀(J:Finset (Fin n)) (j:Fin n),ContinuousOn (zAn φ j (u J)) Ω:=fun J j=>by
  have hfd:ContinuousOn (fderiv ℝ (u J)) Ω:=((hu_smooth J).continuous_fderiv (by simp)).continuousOn
  have h1:ContinuousOn (zAb j (u J)) Ω:=
   (((Qb ℝ ℂ (eVec j)).continuous.comp_continuousOn hfd).sub
    (continuousOn_const.mul ((Qb ℝ ℂ (fVec j)).continuous.comp_continuousOn hfd))).div_const 2
  have hφc:ContDiffOn ℝ 2 (fun x=>(φ x:ℂ)) Ω:=
   Complex.ofRealCLM.contDiff.contDiffOn.comp hφ (mapsTo_univ _ _)
  have hfdφ:=hφc.continuousOn_fderiv_of_isOpen hΩ (by decide)
  have h2:ContinuousOn (zAb j (fun x=>(φ x:ℂ))) Ω:=
   (((Qb ℝ ℂ (eVec j)).continuous.comp_continuousOn hfdφ).sub
    (continuousOn_const.mul ((Qb ℝ ℂ (fVec j)).continuous.comp_continuousOn hfdφ))).div_const 2
  exact h1.sub (h2.mul (hu_smooth J).continuous.continuousOn)
 have hdb_zero:∀(J:Finset (Fin n)) (j:Fin n) (z:E n),
   z ∉ (⋃ K:Finset (Fin n),tsupport (u K))→ zAa j (u J) z=0:=by
  intro J j z hnot
  have hnotJ:z ∉ tsupport (u J):=fun hm=>hnot (mem_iUnion.mpr ⟨J,hm⟩)
  have hzero:u J=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hnotJ
  have hfd:fderiv ℝ (u J) z=0:=by rw[hzero.fderiv_eq]; simp
  simp[zAj,hfd]
 have hdl_zero:∀(J:Finset (Fin n)) (j:Fin n) (z:E n),
   z ∉ (⋃ K:Finset (Fin n),tsupport (u K))→ zAn φ j (u J) z=0:=by
  intro J j z hnot
  have hnotJ:z ∉ tsupport (u J):=fun hm=>hnot (mem_iUnion.mpr ⟨J,hm⟩)
  have hzero:u J=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hnotJ
  have hfd:fderiv ℝ (u J) z=0:=by rw[hzero.fderiv_eq]; simp
  simp[zAn,zAb,hfd,hzero.self_of_nhds]
 have hdbar_expand :
   (∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=q+1),
    ∫z in Ω,zAd q u L z*conj (zAd q u L z)*(Qa (-φ z):ℂ))=
   (∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=q+1),
    ∑j∈L,∑k∈L,sgn j L*sgn k L*
     ∫z in Ω,zAa j (u (L.erase j)) z*conj (zAa k (u (L.erase k)) z)*(Qa (-φ z):ℂ)):=by
  refine Qd rfl fun L hL=>?_
  have hcard:L.card=q+1:=(Finset.mem_filter.mp hL).2
  have hpt:∀z:E n,
    zAd q u L z*conj (zAd q u L z)*(Qa (-φ z):ℂ)=
     ∑j∈L,∑k∈L,sgn j L*sgn k L*
      (zAa j (u (L.erase j)) z*conj (zAa k (u (L.erase k)) z)*(Qa (-φ z):ℂ)):=by
   intro z
   simp only[zAd,hcard,↓reduceIte,map_sum,map_mul,zCi]
   rw[Finset.sum_mul,Finset.sum_mul]
   refine Qd rfl fun j _=>?_
   rw[Finset.mul_sum,Finset.sum_mul]
   refine Qd rfl fun k _=>by ring
  simp_rw[hpt]
  rw[integral_finsetSum]
  ·refine Qd rfl fun j _=>?_
   rw[integral_finsetSum]
   ·refine Qd rfl fun k _=>by rw[integral_const_mul]
   ·intro k _
    exact(hint_U (((hdb_cont _ j).continuousOn.mul
     (Complex.conjCLE.continuous.comp_continuousOn (hdb_cont _ k).continuousOn)).mul hcont_exp)
     fun z _ hnot=>by simp[hdb_zero _ j z hnot]).const_mul _
  ·intro j _
   exact integrable_finsetSum L fun k _=>
    (hint_U (((hdb_cont _ j).continuousOn.mul
     (Complex.conjCLE.continuous.comp_continuousOn (hdb_cont _ k).continuousOn)).mul hcont_exp)
     fun z _ hnot=>by simp[hdb_zero _ j z hnot]).const_mul _
 have hdbar_split :
   (∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=q+1),
    ∑j∈L,∑k∈L,sgn j L*sgn k L*
     ∫z in Ω,zAa j (u (L.erase j)) z*conj (zAa k (u (L.erase k)) z)*(Qa (-φ z):ℂ))=
   (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=q),
    ∑j∈Finset.univ.filter (fun j=>j ∉ J),
     ∫z in Ω,zAa j (u J) z*conj (zAa j (u J) z)*(Qa (-φ z):ℂ)) -
   (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=q-1),
    ∑j∈Finset.univ.filter (fun j=>j ∉ M),
     ∑k∈(Finset.univ.filter (fun k=>k ∉ M)).erase j,
      sgn j (insert j M)*sgn k (insert k M)*
       ∫z in Ω,zAa k (u (insert j M)) z*conj (zAa j (u (insert k M)) z)*(Qa (-φ z):ℂ)):=by
  have hsplit_inner:∀L:Finset (Fin n),
    (∑j∈L,∑k∈L,sgn j L*sgn k L*
     ∫z in Ω,zAa j (u (L.erase j)) z*conj (zAa k (u (L.erase k)) z)*(Qa (-φ z):ℂ))=
    (∑j∈L,∫z in Ω,zAa j (u (L.erase j)) z*conj (zAa j (u (L.erase j)) z)*(Qa (-φ z):ℂ))+
    (∑j∈L,∑k∈L.erase j,sgn j L*sgn k L*
     ∫z in Ω,zAa j (u (L.erase j)) z*conj (zAa k (u (L.erase k)) z)*(Qa (-φ z):ℂ)):=by
   intro L
   rw[←Finset.sum_add_distrib]
   refine Qd rfl fun j hj=>?_
   rw[←Finset.add_sum_erase L _ hj,zGs,one_mul]
  simp_rw[hsplit_inner,Finset.sum_add_distrib]
  have hdiag :
    (∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=q+1),
     ∑j∈L,∫z in Ω,zAa j (u (L.erase j)) z*conj (zAa j (u (L.erase j)) z)*(Qa (-φ z):ℂ))=
    ∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=q),
     ∑j∈Finset.univ.filter (fun j=>j ∉ J),
      ∫z in Ω,zAa j (u J) z*conj (zAa j (u J) z)*(Qa (-φ z):ℂ):=by
   rw[Finset.sum_sigma',Finset.sum_sigma']
   refine Finset.sum_nbij (fun p=>⟨p.1.erase p.2,p.2⟩) ?_ ?_ ?_ ?_
   ·intro p hp
    simp only[Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and]at hp ⊢
    exact⟨by rw[Finset.card_erase_of_mem hp.2,hp.1]; omega,Finset.notMem_erase _ _⟩
   ·intro p1 hp1 p2 hp2 heq
    simp only[Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and]at hp1 hp2
    have h2:p1.2=p2.2:=by simpa using congrArg Sigma.snd heq
    have h1e:p1.1.erase p1.2=p2.1.erase p2.2:=by simpa using congrArg Sigma.fst heq
    have h1:p1.1=p2.1:=by
     have:=congrArg (fun S=>insert p1.2 S) h1e
     rw[Finset.insert_erase hp1.2,h2,Finset.insert_erase hp2.2]at this
     exact this
    exact Sigma.ext h1 (heq_of_eq h2)
   ·intro r hr
    simp only[Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and]at hr
    refine⟨⟨insert r.2 r.1,r.2⟩,?_,?_⟩
    ·simp only[Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and]
     exact⟨by rw[Finset.card_insert_of_notMem hr.2,hr.1],Finset.mem_insert_self _ _⟩
    ·exact Sigma.ext (Finset.erase_insert hr.2) (heq_of_eq rfl)
   ·intro _ _; rfl
  have hoff :
    (∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=q+1),
     ∑j∈L,∑k∈L.erase j,sgn j L*sgn k L*
      ∫z in Ω,zAa j (u (L.erase j)) z*conj (zAa k (u (L.erase k)) z)*(Qa (-φ z):ℂ))=
    -(∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=q-1),
     ∑j∈Finset.univ.filter (fun j=>j ∉ M),
      ∑k∈(Finset.univ.filter (fun k=>k ∉ M)).erase j,
       sgn j (insert j M)*sgn k (insert k M)*
        ∫z in Ω,zAa k (u (insert j M)) z*conj (zAa j (u (insert k M)) z)*(Qa (-φ z):ℂ)):=by
   rw[←Finset.sum_neg_distrib]
   simp_rw[←Finset.sum_neg_distrib]
   rw[Finset.sum_sigma',Finset.sum_sigma']
   symm
   rw[Finset.sum_sigma',Finset.sum_sigma']
   symm
   refine Finset.sum_nbij (fun p=>⟨⟨(p.1.1.erase p.1.2).erase p.2,p.2⟩,p.1.2⟩) ?_ ?_ ?_ ?_
   ·intro p hp
    simp only[Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]at hp ⊢
    rcases hp with ⟨⟨hLcard,hkL⟩,⟨hjk,hjL⟩⟩
    have hj_in:p.2∈p.1.1.erase p.1.2:=Finset.mem_erase.mpr ⟨hjk,hjL⟩
    refine⟨⟨?_,by simp⟩,⟨hjk.symm,by simp⟩⟩
    rw[Finset.card_erase_of_mem hj_in,Finset.card_erase_of_mem hkL,hLcard]; omega
   ·intro p1 hp1 p2 hp2 heq
    simp only[Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]at hp1 hp2
    have hk:p1.1.2=p2.1.2:=by simpa using congrArg Sigma.snd heq
    have hf1:(⟨(p1.1.1.erase p1.1.2).erase p1.2,p1.2⟩:Σ _:Finset (Fin n),Fin n)=
      ⟨(p2.1.1.erase p2.1.2).erase p2.2,p2.2⟩:=by simpa using congrArg Sigma.fst heq
    have hj:p1.2=p2.2:=by simpa using congrArg Sigma.snd hf1
    have hM:(p1.1.1.erase p1.1.2).erase p1.2=(p2.1.1.erase p2.1.2).erase p2.2:=by
     simpa using congrArg Sigma.fst hf1
    have hL:p1.1.1=p2.1.1:=by
     have hj1:p1.2∈p1.1.1.erase p1.1.2:=Finset.mem_erase.mpr hp1.2
     have hj2:p2.2∈p2.1.1.erase p2.1.2:=Finset.mem_erase.mpr hp2.2
     have h1:=congrArg (fun S=>insert p1.1.2 (insert p1.2 S)) hM
     rw[Finset.insert_erase hj1,Finset.insert_erase hp1.1.2,hj,Finset.insert_erase hj2,
      hk,Finset.insert_erase hp2.1.2]at h1
     exact h1
    exact Sigma.ext (Sigma.ext hL (heq_of_eq hk)) (heq_of_eq hj)
   ·intro r hr
    simp only[Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]at hr
    rcases hr with ⟨⟨hMcard,hjM⟩,⟨hkj,hkM⟩⟩
    let L:=insert r.1.2 (insert r.2 r.1.1)
    refine⟨⟨⟨L,r.2⟩,r.1.2⟩,?_,?_⟩
    ·simp only[Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
     have hj_not:r.1.2 ∉ insert r.2 r.1.1:=by simp[hkj.symm,hjM]
     refine⟨⟨?_,by simp[L]⟩,⟨hkj.symm,by simp[L]⟩⟩
     rw[Finset.card_insert_of_notMem hj_not,Finset.card_insert_of_notMem hkM,hMcard]; omega
    ·have h1:L.erase r.2=insert r.1.2 r.1.1:=by
      rw[show L=insert r.2 (insert r.1.2 r.1.1) from Finset.insert_comm _ _ _,
       Finset.erase_insert (by simp[hkj,hkM])]
     have h2:(L.erase r.2).erase r.1.2=r.1.1:=by
      rw[h1,Finset.erase_insert hjM]
     exact Sigma.ext (Sigma.ext h2 (heq_of_eq rfl)) (heq_of_eq rfl)
   ·intro p hp
    simp only[Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]at hp
    rcases hp with ⟨⟨_,hkL⟩,⟨hjk,hjL⟩⟩
    set M:=(p.1.1.erase p.1.2).erase p.2
    have hjM:p.2 ∉ M:=Finset.notMem_erase _ _
    have hkM:p.1.2 ∉ M:=by simp[M]
    have h_ins_j:insert p.2 M=p.1.1.erase p.1.2:=
     Finset.insert_erase (Finset.mem_erase.mpr ⟨hjk,hjL⟩)
    have h_ins_k:insert p.1.2 M=p.1.1.erase p.2:=by
     rw[show M=(p.1.1.erase p.2).erase p.1.2 from Finset.erase_right_comm]
     exact Finset.insert_erase (Finset.mem_erase.mpr ⟨hjk.symm,hkL⟩)
    have hL_eq:insert p.2 (insert p.1.2 M)=p.1.1:=by
     rw[h_ins_k,Finset.insert_erase hjL]
    have hflip:=zJp hjM hkM hjk
    rw[hL_eq]at hflip
    rw[h_ins_j,h_ins_k]
    calc sgn p.1.2 p.1.1*sgn p.2 p.1.1*
       ∫z in Ω,zAa p.1.2 (u (p.1.1.erase p.1.2)) z*conj (zAa p.2 (u (p.1.1.erase p.2)) z)*(Qa (-φ z):ℂ)
      = (sgn p.2 p.1.1*sgn p.1.2 p.1.1)*
       ∫z in Ω,zAa p.1.2 (u (p.1.1.erase p.1.2)) z*conj (zAa p.2 (u (p.1.1.erase p.2)) z)*(Qa (-φ z):ℂ):=by ring
     _= -(sgn p.2 (p.1.1.erase p.1.2)*sgn p.1.2 (p.1.1.erase p.2)*
       ∫z in Ω,zAa p.1.2 (u (p.1.1.erase p.1.2)) z*conj (zAa p.2 (u (p.1.1.erase p.2)) z)*(Qa (-φ z):ℂ)):=by
       rw[hflip,h_ins_j,h_ins_k]; ring
  rw[hdiag,hoff,sub_eq_add_neg]
 have hdbarStar_expand :
   (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=q-1),
    ∫z in Ω,zAg φ q u M z*conj (zAg φ q u M z)*(Qa (-φ z):ℂ))=
   ∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=q-1),
    ∑j∈Finset.univ.filter (fun j=>j ∉ M),
     ∑k∈Finset.univ.filter (fun k=>k ∉ M),
      sgn j (insert j M)*sgn k (insert k M)*
       ∫z in Ω,zAn φ j (u (insert j M)) z*conj (zAn φ k (u (insert k M)) z)*(Qa (-φ z):ℂ):=by
  refine Qd rfl fun M hM=>?_
  have hcard:M.card=q-1:=(Finset.mem_filter.mp hM).2
  have hpt:∀z:E n,
    zAg φ q u M z*conj (zAg φ q u M z)*(Qa (-φ z):ℂ)=
     ∑j∈Finset.univ.filter (fun j=>j ∉ M),
      ∑k∈Finset.univ.filter (fun k=>k ∉ M),
       sgn j (insert j M)*sgn k (insert k M)*
        (zAn φ j (u (insert j M)) z*conj (zAn φ k (u (insert k M)) z)*(Qa (-φ z):ℂ)):=by
   intro z
   simp only[zAg,hcard,↓reduceIte,map_neg,neg_mul,mul_neg,neg_neg,
    map_sum,map_mul,zCi]
   rw[Finset.sum_mul,Finset.sum_mul]
   refine Qd rfl fun j _=>?_
   rw[Finset.mul_sum,Finset.sum_mul]
   refine Qd rfl fun k _=>by ring
  simp_rw[hpt]
  rw[integral_finsetSum]
  ·refine Qd rfl fun j _=>?_
   rw[integral_finsetSum]
   ·refine Qd rfl fun k _=>by rw[integral_const_mul]
   ·intro k _
    exact(hint_U (((hdl_cont _ j).mul
     (Complex.conjCLE.continuous.comp_continuousOn (hdl_cont _ k))).mul hcont_exp)
     fun z _ hnot=>by simp[hdl_zero _ j z hnot]).const_mul _
  ·intro j _
   exact integrable_finsetSum _ fun k _=>
    (hint_U (((hdl_cont _ j).mul
     (Complex.conjCLE.continuous.comp_continuousOn (hdl_cont _ k))).mul hcont_exp)
     fun z _ hnot=>by simp[hdl_zero _ j z hnot]).const_mul _
 have hdiag_in :
   (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=q-1),
    ∑j∈Finset.univ.filter (fun j=>j ∉ M),
     ∫z in Ω,zAa j (u (insert j M)) z*conj (zAa j (u (insert j M)) z)*(Qa (-φ z):ℂ))=
   ∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=q),
    ∑j∈J,∫z in Ω,zAa j (u J) z*conj (zAa j (u J) z)*(Qa (-φ z):ℂ):=by
  rw[Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_nbij (fun p=>⟨insert p.2 p.1,p.2⟩) ?_ ?_ ?_ ?_
  ·intro p hp
   simp only[Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and]at hp ⊢
   exact⟨by rw[Finset.card_insert_of_notMem hp.2,hp.1]; omega,Finset.mem_insert_self _ _⟩
  ·intro p1 hp1 p2 hp2 heq
   simp only[Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and]at hp1 hp2
   have h2:p1.2=p2.2:=by simpa using congrArg Sigma.snd heq
   have h1i:insert p1.2 p1.1=insert p2.2 p2.1:=by simpa using congrArg Sigma.fst heq
   have h1:p1.1=p2.1:=by
    have:=congrArg (fun S=>S.erase p1.2) h1i
    rw[Finset.erase_insert hp1.2,h2,Finset.erase_insert hp2.2]at this
    exact this
   exact Sigma.ext h1 (heq_of_eq h2)
  ·intro r hr
   simp only[Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and]at hr
   refine⟨⟨r.1.erase r.2,r.2⟩,?_,?_⟩
   ·simp only[Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and]
    exact⟨by rw[Finset.card_erase_of_mem hr.2,hr.1],Finset.notMem_erase _ _⟩
   ·exact Sigma.ext (Finset.insert_erase hr.2) (heq_of_eq rfl)
  ·intro _ _; rfl
 have hcomm_M:∀M:Finset (Fin n),
   (∑j∈Finset.univ.filter (fun j=>j ∉ M),
    ∑k∈Finset.univ.filter (fun k=>k ∉ M),
     sgn j (insert j M)*sgn k (insert k M)*
      ∫z in Ω,zAn φ j (u (insert j M)) z*conj (zAn φ k (u (insert k M)) z)*(Qa (-φ z):ℂ)) -
   (∑j∈Finset.univ.filter (fun j=>j ∉ M),
    ∑k∈Finset.univ.filter (fun k=>k ∉ M),
     sgn j (insert j M)*sgn k (insert k M)*
      ∫z in Ω,zAa k (u (insert j M)) z*conj (zAa j (u (insert k M)) z)*(Qa (-φ z):ℂ))=
   ∫z in Ω,((levi φ z (zAq u M z)/4:ℝ):ℂ)*(Qa (-φ z):ℂ):=by
  intro M
  rw[←Finset.sum_sub_distrib]
  have hstep:∀j∈Finset.univ.filter (fun j=>j ∉ M),
    (∑k∈Finset.univ.filter (fun k=>k ∉ M),
     sgn j (insert j M)*sgn k (insert k M)*
      ∫z in Ω,zAn φ j (u (insert j M)) z*conj (zAn φ k (u (insert k M)) z)*(Qa (-φ z):ℂ)) -
    (∑k∈Finset.univ.filter (fun k=>k ∉ M),
     sgn j (insert j M)*sgn k (insert k M)*
      ∫z in Ω,zAa k (u (insert j M)) z*conj (zAa j (u (insert k M)) z)*(Qa (-φ z):ℂ))=
    ∑k∈Finset.univ.filter (fun k=>k ∉ M),
     ∫z in Ω,sgn j (insert j M)*sgn k (insert k M)*
      (zAa k (zAb j (fun x=>(φ x:ℂ))) z*u (insert j M) z*
       conj (u (insert k M) z)*(Qa (-φ z):ℂ)):=by
   intro j _
   rw[←Finset.sum_sub_distrib]
   refine Qd rfl fun k _=>?_
   rw[←mul_sub,zGi hΩ hφ (hu_smooth _) (hu_supp _) (hu_tsupp _)
    (hu_smooth _) (hu_supp _) (hu_tsupp _) j k,←integral_const_mul]
  rw[Qd rfl hstep]
  have hcont_hess:∀j k:Fin n,
    ContinuousOn (fun z=>zAa k (zAb j (fun x=>(φ x:ℂ))) z) Ω:=by
   intro j k
   have hφc:ContDiffOn ℝ 2 (fun x=>(φ x:ℂ)) Ω:=
    Complex.ofRealCLM.contDiff.contDiffOn.comp hφ (mapsTo_univ _ _)
   have hdel1:ContDiffOn ℝ 1 (zAb j (fun x=>(φ x:ℂ))) Ω:=by
    have hfd:=hφc.fderiv_of_isOpen hΩ (m:=1) (by decide)
    have he:=(Qb ℝ ℂ (eVec j)).contDiff.contDiffOn.comp hfd (mapsTo_univ _ _)
    have hf:=(Qb ℝ ℂ (fVec j)).contDiff.contDiffOn.comp hfd (mapsTo_univ _ _)
    exact(he.sub (contDiffOn_const.mul hf)).div_const 2
   have hfd2:=hdel1.continuousOn_fderiv_of_isOpen hΩ le_rfl
   exact(((Qb ℝ ℂ (eVec k)).continuous.comp_continuousOn hfd2).add
    (continuousOn_const.mul ((Qb ℝ ℂ (fVec k)).continuous.comp_continuousOn hfd2))).div_const 2
  have hint_term:∀j k:Fin n,
    IntegrableOn (fun z=>sgn j (insert j M)*sgn k (insert k M)*
     (zAa k (zAb j (fun x=>(φ x:ℂ))) z*u (insert j M) z*
      conj (u (insert k M) z)*(Qa (-φ z):ℂ))) Ω volume:=fun j k=>
   (hint_U ((((hcont_hess j k).mul (hu_smooth _).continuous.continuousOn).mul
    (Complex.conjCLE.continuous.comp_continuousOn (hu_smooth _).continuous.continuousOn)).mul hcont_exp)
    fun z _ hnot=>by
     have hnotJ:z ∉ tsupport (u (insert j M)):=fun hm=>hnot (mem_iUnion.mpr ⟨insert j M,hm⟩)
     simp[image_eq_zero_of_notMem_tsupport hnotJ]).const_mul _
  simp_rw[←integral_finsetSum _ fun k _=>hint_term _ k]
  rw[←integral_finsetSum _ fun j _=>integrable_finsetSum _ fun k _=>hint_term j k]
  refine setIntegral_congr_fun hΩ.measurableSet fun z hz=>?_
  let w:Fin n→ ℂ:=fun j=>if j ∉ M then sgn j (insert j M)*u (insert j M) z else 0
  have hdiv:((levi φ z (zAq u M z)/4:ℝ):ℂ)=
    ∑j:Fin n,∑k:Fin n,zAa k (zAb j (fun x=>(φ x:ℂ))) z*w j*conj (w k):=
   (zFy hΩ hφ hz w).symm
  rw[hdiv,Finset.sum_mul]
  rw[←Finset.sum_subset (Finset.filter_subset (fun j=>j ∉ M) Finset.univ)]
  ·refine Qd rfl fun j hj=>?_
   have hjM:j ∉ M:=(Finset.mem_filter.mp hj).2
   rw[Finset.sum_mul]
   rw[←Finset.sum_subset (Finset.filter_subset (fun k=>k ∉ M) Finset.univ)]
   ·refine Qd rfl fun k hk=>?_
    have hkM:k ∉ M:=(Finset.mem_filter.mp hk).2
    simp only[w,if_pos hjM,if_pos hkM,map_mul,zCi]
    ring
   ·intro k _ hk
    have hk':k∈M:=by simpa[Finset.mem_filter] using hk
    simp[w,hk']
  ·intro j _ hj
   have hj':j∈M:=by simpa[Finset.mem_filter] using hj
   simp[w,hj']
 rw[hdbar_expand,hdbar_split,hdbarStar_expand]
 have hsum_full :
   (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=q),
    ∑j:Fin n,∫z in Ω,zAa j (u J) z*conj (zAa j (u J) z)*(Qa (-φ z):ℂ))=
   (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=q),
    ∑j∈Finset.univ.filter (fun j=>j ∉ J),
     ∫z in Ω,zAa j (u J) z*conj (zAa j (u J) z)*(Qa (-φ z):ℂ))+
   (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=q),
    ∑j∈J,∫z in Ω,zAa j (u J) z*conj (zAa j (u J) z)*(Qa (-φ z):ℂ)):=by
  rw[←Finset.sum_add_distrib]
  refine Qd rfl fun J _=>?_
  have hpart:(∑j:Fin n,∫z in Ω,zAa j (u J) z*conj (zAa j (u J) z)*(Qa (-φ z):ℂ))=
    (∑j∈Finset.univ.filter (fun j=>j∈J),∫z in Ω,zAa j (u J) z*conj (zAa j (u J) z)*(Qa (-φ z):ℂ))+
    (∑j∈Finset.univ.filter (fun j=>j ∉ J),∫z in Ω,zAa j (u J) z*conj (zAa j (u J) z)*(Qa (-φ z):ℂ)):=
   (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j=>j∈J) _).symm
  rw[hpart,add_comm]
  congr 1
  refine Qd ?_ fun _ _=>rfl
  ext j; simp
 have hoff_add_diag :
   (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=q-1),
    ∑j∈Finset.univ.filter (fun j=>j ∉ M),
     ∑k∈Finset.univ.filter (fun k=>k ∉ M),
      sgn j (insert j M)*sgn k (insert k M)*
       ∫z in Ω,zAa k (u (insert j M)) z*conj (zAa j (u (insert k M)) z)*(Qa (-φ z):ℂ))=
   (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=q-1),
    ∑j∈Finset.univ.filter (fun j=>j ∉ M),
     ∫z in Ω,zAa j (u (insert j M)) z*conj (zAa j (u (insert j M)) z)*(Qa (-φ z):ℂ))+
   (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=q-1),
    ∑j∈Finset.univ.filter (fun j=>j ∉ M),
     ∑k∈(Finset.univ.filter (fun k=>k ∉ M)).erase j,
      sgn j (insert j M)*sgn k (insert k M)*
       ∫z in Ω,zAa k (u (insert j M)) z*conj (zAa j (u (insert k M)) z)*(Qa (-φ z):ℂ)):=by
  rw[←Finset.sum_add_distrib]
  refine Qd rfl fun M _=>?_
  rw[←Finset.sum_add_distrib]
  refine Qd rfl fun j hj=>?_
  rw[←Finset.add_sum_erase _ _ hj,zGs,one_mul]
 have hR_levi :
   (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=q-1),
    ∫z in Ω,((levi φ z (zAq u M z)/4:ℝ):ℂ)*(Qa (-φ z):ℂ))=
   (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=q-1),
    ∑j∈Finset.univ.filter (fun j=>j ∉ M),
     ∑k∈Finset.univ.filter (fun k=>k ∉ M),
      sgn j (insert j M)*sgn k (insert k M)*
       ∫z in Ω,zAn φ j (u (insert j M)) z*conj (zAn φ k (u (insert k M)) z)*(Qa (-φ z):ℂ)) -
   (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=q-1),
    ∑j∈Finset.univ.filter (fun j=>j ∉ M),
     ∑k∈Finset.univ.filter (fun k=>k ∉ M),
      sgn j (insert j M)*sgn k (insert k M)*
       ∫z in Ω,zAa k (u (insert j M)) z*conj (zAa j (u (insert k M)) z)*(Qa (-φ z):ℂ)):=by
  rw[←Finset.sum_sub_distrib]
  exact Qd rfl fun M _=>(hcomm_M M).symm
 have hcast_levi:∀M:Finset (Fin n),
   (↑(∫z in Ω,levi φ z (zAq u M z)/4*Qa (-φ z)):ℂ)=
    ∫z in Ω,((levi φ z (zAq u M z)/4:ℝ):ℂ)*(Qa (-φ z):ℂ):=by
  intro M; rw[←integral_complex_ofReal]; congr 1; funext z; push_cast; rfl
 simp_rw[hcast_levi]
 rw[hsum_full,←hdiag_in,hR_levi,hoff_add_diag]
 ring
end S12
namespace S3
open Set MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate BigOperators Classical
open GA.HD
noncomputable def eVec {n:ℕ} (j:Fin n):E n:=EuclideanSpace.single j (1:ℂ)
noncomputable def fVec {n:ℕ} (j:Fin n):E n:=EuclideanSpace.single j (Qg:ℂ)
noncomputable def zAb {n:ℕ} (j:Fin n) (φ:E n→ ℂ) (z:E n):ℂ:=
 (fderiv ℝ φ z (eVec j)-Qg*fderiv ℝ φ z (fVec j))/2
lemma zAx:(2:WithTop ℕ∞)≤ ∞:=WithTop.coe_le_coe.mpr le_top
lemma zFp {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 {ψ:E n→ ℝ}(hψ:ContDiffOn ℝ 2 ψ Ω){h:ℝ→ ℝ}
 {z:E n}(hz:z∈Ω)(hh:ContDiffAt ℝ 2 h (ψ z))(v:E n) :
 levi (h∘ ψ) z v=deriv h (ψ z)*levi ψ z v+
 deriv (deriv h) (ψ z)*((fderiv ℝ ψ z v)^2+(fderiv ℝ ψ z (Qg•v))^2):=by
 have hdir:∀u:E n,
   fderiv ℝ (fun w=>fderiv ℝ (h∘ ψ) w u) z u=
    deriv h (ψ z)*fderiv ℝ (fun w=>fderiv ℝ ψ w u) z u+
     deriv (deriv h) (ψ z)*(fderiv ℝ ψ z u)^2:=by
  intro u
  have hψz:ContDiffAt ℝ 2 ψ z:=hψ.contDiffAt (hΩ.mem_nhds hz)
  have hψd:Qc ℝ ψ z:=hψz.differentiableAt (by decide)
  have hhh_ev:∀ᶠy in 𝓝 (ψ z),Qc ℝ h y:=
   hh.eventually (by decide) |>.mono fun y hy=>hy.differentiableAt (by decide)
  have heq:(fun w=>fderiv ℝ (h∘ ψ) w u)=ᶠ[𝓝 z]
    (fun w=>deriv h (ψ w)*fderiv ℝ ψ w u):=by
   filter_upwards[hΩ.mem_nhds hz,hψz.continuousAt.eventually hhh_ev]with w hw hhdw
   have hψw:Qc ℝ ψ w:=(hψ.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by decide)
   have hhc:HasFDerivAt (h∘ ψ) ((deriv h (ψ w))•fderiv ℝ ψ w) w:=
    hhdw.hasDerivAt.comp_hasFDerivAt w hψw.hasFDerivAt
   simpa[smul_eq_mul] using congrArg (fun L=>L u) hhc.fderiv
  rw[heq.fderiv_eq]
  have hdh:Qc ℝ (deriv h) (ψ z):=by
   have hfd:ContDiffAt ℝ 1 (fderiv ℝ h) (ψ z):=hh.fderiv_right (m:=1) (by decide)
   exact(Qb ℝ ℝ (1:ℝ)).differentiableAt.comp (ψ z)
    (hfd.differentiableAt one_ne_zero)
  have h1:HasFDerivAt (fun w=>deriv h (ψ w)) ((deriv (deriv h) (ψ z))•fderiv ℝ ψ z) z:=
   hdh.hasDerivAt.comp_hasFDerivAt z hψd.hasFDerivAt
  have h2:Qc ℝ (fun w=>fderiv ℝ ψ w u) z:=
   (Qb ℝ ℝ u).differentiableAt.comp z
    ((hψz.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero)
  have hm:HasFDerivAt (fun w=>deriv h (ψ w)*fderiv ℝ ψ w u)
    (deriv h (ψ z)•fderiv ℝ (fun w=>fderiv ℝ ψ w u) z+
     fderiv ℝ ψ z u•((deriv (deriv h) (ψ z))•fderiv ℝ ψ z)) z:=
   h1.mul h2.hasFDerivAt
  have hres:=congrArg (fun L=>L u) hm.fderiv
  simp only[FunLike.coe_add,FunLike.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]at hres
  rw[hres]
  ring
 rw[levi,hdir v,hdir (Qg•v),levi]
 ring
lemma zHe {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 {φ₁ φ₂:E n→ ℝ}(h1:ContDiffOn ℝ 2 φ₁ Ω)(h2:ContDiffOn ℝ 2 φ₂ Ω)
 {z:E n}(hz:z∈Ω)(v:E n) :
 levi (fun w=>φ₁ w+φ₂ w) z v=levi φ₁ z v+levi φ₂ z v:=by
 have hdir:∀u:E n,
   fderiv ℝ (fun w=>fderiv ℝ (fun x=>φ₁ x+φ₂ x) w u) z u=
    fderiv ℝ (fun w=>fderiv ℝ φ₁ w u) z u+fderiv ℝ (fun w=>fderiv ℝ φ₂ w u) z u:=by
  intro u
  have heq:(fun w=>fderiv ℝ (fun x=>φ₁ x+φ₂ x) w u)=ᶠ[𝓝 z]
    (fun w=>fderiv ℝ φ₁ w u+fderiv ℝ φ₂ w u):=by
   filter_upwards[hΩ.mem_nhds hz]with w hw
   have hd1:Qc ℝ φ₁ w:=(h1.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by decide)
   have hd2:Qc ℝ φ₂ w:=(h2.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by decide)
   simp[fderiv_fun_add hd1 hd2]
  rw[heq.fderiv_eq]
  have h1u:Qc ℝ (fun w=>fderiv ℝ φ₁ w u) z:=
   (Qb ℝ ℝ u).differentiableAt.comp z
    (((h1.contDiffAt (hΩ.mem_nhds hz)).fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero)
  have h2u:Qc ℝ (fun w=>fderiv ℝ φ₂ w u) z:=
   (Qb ℝ ℝ u).differentiableAt.comp z
    (((h2.contDiffAt (hΩ.mem_nhds hz)).fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero)
  simp[fderiv_fun_add h1u h2u]
 rw[levi,hdir v,hdir (Qg•v),levi,levi]
 ring
lemma zEk {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 (c:ℝ){φ:E n→ ℝ}(hφ:ContDiffOn ℝ 2 φ Ω){z:E n}(hz:z∈Ω)(v:E n) :
 levi (fun w=>c*φ w) z v=c*levi φ z v:=by
 have hdir:∀u:E n,
   fderiv ℝ (fun w=>fderiv ℝ (fun x=>c*φ x) w u) z u=
    c*fderiv ℝ (fun w=>fderiv ℝ φ w u) z u:=by
  intro u
  have heq:(fun w=>fderiv ℝ (fun x=>c*φ x) w u)=ᶠ[𝓝 z]
    (fun w=>c*fderiv ℝ φ w u):=by
   filter_upwards[hΩ.mem_nhds hz]with w hw
   have hd:Qc ℝ φ w:=(hφ.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by decide)
   simpa[smul_eq_mul] using congrArg (fun L=>L u) (hd.hasFDerivAt.const_mul c).fderiv
  rw[heq.fderiv_eq]
  have hu:Qc ℝ (fun w=>fderiv ℝ φ w u) z:=
   (Qb ℝ ℝ u).differentiableAt.comp z
    (((hφ.contDiffAt (hΩ.mem_nhds hz)).fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero)
  simpa[smul_eq_mul] using congrArg (fun L=>L u) (hu.hasFDerivAt.const_mul c).fderiv
 rw[levi,hdir v,hdir (Qg•v),levi]
 ring
noncomputable def zAh (t:ℝ):ℝ:=t^2*expNegInvGlue t
lemma zBn:ContDiff ℝ ∞ zAh:=
 (contDiff_id.pow 2).mul expNegInvGlue.contDiff
lemma zCm {t:ℝ}(ht:t≤ 0):zAh t=0:=by
 simp[zAh,expNegInvGlue.zero_of_nonpos ht]
lemma zGq {t:ℝ}(ht:0< t):zAh t=t^2*Qa (-t⁻¹):=by
 simp[zAh,expNegInvGlue,not_le.mpr ht]
lemma zGr (t:ℝ):0≤ zAh t:=
 mul_nonneg (sq_nonneg t) (expNegInvGlue.nonneg t)
lemma zDm {t:ℝ}(ht:0< t) :
 deriv zAh t=(2*t+1)*Qa (-t⁻¹):=by
 have heq:zAh=ᶠ[𝓝 t] fun s=>s^2*Qa (-s⁻¹):=by
  filter_upwards[Ioi_mem_nhds ht]with s hs
  exact zGq hs
 rw[heq.deriv_eq]
 have h1:HasDerivAt (fun s:ℝ=>s^2) (2*t) t:=by
  simpa using hasDerivAt_pow 2 t
 have h2:HasDerivAt (fun s:ℝ=>Qa (-s⁻¹)) (Qa (-t⁻¹)*(t^2)⁻¹) t:=by
  have hinv:HasDerivAt (fun s:ℝ=>-s⁻¹) (t^2)⁻¹ t:=by
   simpa using(hasDerivAt_inv ht.ne').fun_neg
  exact hinv.exp
 have hm:=h1.fun_mul h2
 rw[hm.deriv]
 have ht2:t^2≠0:=pow_ne_zero 2 ht.ne'
 field_simp [ht2]
lemma zHq {t:ℝ}(ht:0< t) :
 deriv (deriv zAh) t=(2+2*t⁻¹+(t^2)⁻¹)*Qa (-t⁻¹):=by
 have heq:deriv zAh=ᶠ[𝓝 t] fun s=>(2*s+1)*Qa (-s⁻¹):=by
  filter_upwards[Ioi_mem_nhds ht]with s hs
  exact zDm hs
 rw[heq.deriv_eq]
 have h1:HasDerivAt (fun s:ℝ=>2*s+1) 2 t:=by
  simpa using((hasDerivAt_id t).const_mul 2).add_const 1
 have h2:HasDerivAt (fun s:ℝ=>Qa (-s⁻¹)) (Qa (-t⁻¹)*(t^2)⁻¹) t:=by
  have hinv:HasDerivAt (fun s:ℝ=>-s⁻¹) (t^2)⁻¹ t:=by
   simpa using(hasDerivAt_inv ht.ne').fun_neg
  exact hinv.exp
 have hm:=h1.fun_mul h2
 rw[hm.deriv]
 have ht2:t^2≠0:=pow_ne_zero 2 ht.ne'
 field_simp [ht.ne',ht2]
 ring
lemma zCe {t:ℝ}(ht:t≤ 0):deriv zAh t=0:=by
 rcases lt_or_eq_of_le ht with hlt | rfl
 ·have heq:zAh=ᶠ[𝓝 t] 0:=by
   filter_upwards[Iio_mem_nhds hlt]with s hs
   exact zCm hs.le
  rw[heq.deriv_eq]; simp
 ·have hc:Continuous (deriv zAh):=zBn.continuous_deriv (by simp)
  have hlim:Tendsto (deriv zAh) (𝓝[<] (0:ℝ)) (𝓝 (deriv zAh 0)):=
   hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h0:Tendsto (deriv zAh) (𝓝[<] (0:ℝ)) (𝓝 (0:ℝ)):=by
   refine tendsto_const_nhds.congr' ?_
   filter_upwards[self_mem_nhdsWithin]with s hs
   have heq:zAh=ᶠ[𝓝 s] 0:=by
    filter_upwards[Iio_mem_nhds hs]with y hy
    exact zCm hy.le
   rw[heq.deriv_eq]; simp
  exact tendsto_nhds_unique hlim h0
lemma zGv {t:ℝ}(ht:t≤ 0):deriv (deriv zAh) t=0:=by
 rcases lt_or_eq_of_le ht with hlt | rfl
 ·have heq:deriv zAh=ᶠ[𝓝 t] 0:=by
   filter_upwards[Iio_mem_nhds hlt]with s hs
   exact zCe hs.le
  rw[heq.deriv_eq]; simp
 ·have hc:Continuous (deriv (deriv zAh)):=by
   have h1:ContDiff ℝ ∞ (deriv zAh):=
    (Qb ℝ ℝ (1:ℝ)).contDiff.comp (zBn.fderiv_right (by simp))
   exact h1.continuous_deriv (by simp)
  have hlim:Tendsto (deriv (deriv zAh)) (𝓝[<] (0:ℝ)) (𝓝 (deriv (deriv zAh) 0)):=
   hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h0:Tendsto (deriv (deriv zAh)) (𝓝[<] (0:ℝ)) (𝓝 (0:ℝ)):=by
   refine tendsto_const_nhds.congr' ?_
   filter_upwards[self_mem_nhdsWithin]with s hs
   have heq:deriv zAh=ᶠ[𝓝 s] 0:=by
    filter_upwards[Iio_mem_nhds hs]with y hy
    exact zCe hy.le
   rw[heq.deriv_eq]; simp
  exact tendsto_nhds_unique hlim h0
lemma zCu (t:ℝ):0≤ deriv zAh t:=by
 rcases le_or_gt t 0 with ht | ht
 ·rw[zCe ht]
 ·rw[zDm ht]; positivity
lemma zDt (t:ℝ):0≤ deriv (deriv zAh) t:=by
 rcases le_or_gt t 0 with ht | ht
 ·rw[zGv ht]
 ·rw[zHq ht]; positivity
lemma zDx {t:ℝ}(ht:1≤ t):Qa (-1)*t≤ zAh t:=by
 have ht0:0< t:=by linarith
 rw[zGq ht0]
 have hexp:Qa (-1)≤ Qa (-t⁻¹):=by
  apply Real.exp_le_exp.mpr
  have:t⁻¹≤ 1:=inv_le_one_of_one_le₀ ht
  linarith
 have ht2:t≤ t^2:=by nlinarith
 calc Qa (-1)*t≤ Qa (-t⁻¹)*t:=mul_le_mul_of_nonneg_right hexp ht0.le
  _≤ Qa (-t⁻¹)*t^2:=mul_le_mul_of_nonneg_left ht2 (Real.exp_pos _).le
  _=t^2*Qa (-t⁻¹):=mul_comm _ _
lemma zDq {t:ℝ}(ht:1≤ t):Qa (-1)≤ zAh t:=
 calc Qa (-1)=Qa (-1)*1:=(mul_one _).symm
  _≤ Qa (-1)*t:=mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
  _≤ zAh t:=zDx ht
lemma zEp {t:ℝ}(ht:1≤ t):Qa (-1)≤ deriv zAh t:=by
 have ht0:0< t:=by linarith
 rw[zDm ht0]
 have hexp:Qa (-1)≤ Qa (-t⁻¹):=by
  apply Real.exp_le_exp.mpr
  have:t⁻¹≤ 1:=inv_le_one_of_one_le₀ ht
  linarith
 have hfac:1≤ 2*t+1:=by linarith
 calc Qa (-1)=1*Qa (-1):=(one_mul _).symm
  _≤ (2*t+1)*Qa (-t⁻¹):=mul_le_mul hfac hexp (Real.exp_pos _).le (by linarith)
noncomputable def zBp (a:ℝ) (c:ℕ→ ℝ) (t:ℝ):ℝ:=
 ∑j∈Finset.range (Nat.ceil (max 0 (t-a))+1),c j*zAh (t-(a+(j:ℝ)))
lemma zDa (a:ℝ)(c:ℕ→ ℝ){N:ℕ}{t:ℝ}(ht:t≤ a+(N:ℝ)) :
 zBp a c t=∑j∈Finset.range N,c j*zAh (t-(a+(j:ℝ))):=by
 unfold zBp
 set M:=Nat.ceil (max 0 (t-a))+1
 have h1:∀j,N≤ j→ c j*zAh (t-(a+(j:ℝ)))=0:=fun j hj=>by
  have hle:t-(a+(j:ℝ))≤ 0:=by
   have:(N:ℝ)≤ (j:ℝ):=Nat.cast_le.mpr hj
   linarith
  rw[zCm hle,mul_zero]
 have h2:∀j,M≤ j→ c j*zAh (t-(a+(j:ℝ)))=0:=fun j hj=>by
  have hle:t-(a+(j:ℝ))≤ 0:=by
   have hceil:t-a≤ (Nat.ceil (max 0 (t-a)):ℝ):=
    le_trans (le_max_right _ _) (Nat.le_ceil _)
   have:(Nat.ceil (max 0 (t-a)):ℝ)+1≤ (j:ℝ):=by
    exact_mod_cast hj
   linarith
  rw[zCm hle,mul_zero]
 have hsub1:(∑j∈Finset.range M,c j*zAh (t-(a+(j:ℝ))))=
   ∑j∈Finset.range (max M N),c j*zAh (t-(a+(j:ℝ))):=by
  refine Finset.sum_subset (Finset.range_mono (le_max_left M N)) fun j _ hj=>?_
  simp only[Finset.mem_range,not_lt]at hj
  exact h2 j hj
 have hsub2:(∑j∈Finset.range N,c j*zAh (t-(a+(j:ℝ))))=
   ∑j∈Finset.range (max M N),c j*zAh (t-(a+(j:ℝ))):=by
  refine Finset.sum_subset (Finset.range_mono (le_max_right M N)) fun j _ hj=>?_
  simp only[Finset.mem_range,not_lt]at hj
  exact h1 j hj
 rw[hsub1,hsub2]
lemma zCd (a:ℝ)(c:ℕ→ ℝ):ContDiff ℝ ∞ (zBp a c):=by
 refine contDiff_iff_contDiffAt.mpr fun t=>?_
 let N:ℕ:=Nat.ceil (max 0 (t-a))+2
 have htN:t< a+(N:ℝ):=by
  have h1:t-a≤ (Nat.ceil (max 0 (t-a)):ℝ):=le_trans (le_max_right _ _) (Nat.le_ceil _)
  push_cast [N]
  linarith
 have heq:zBp a c=ᶠ[𝓝 t] fun s=>∑j∈Finset.range N,c j*zAh (s-(a+(j:ℝ))):=by
  filter_upwards[Iio_mem_nhds htN]with s hs
  exact zDa a c hs.le
 have hsm:ContDiff ℝ ∞ (fun s=>∑j∈Finset.range N,c j*zAh (s-(a+(j:ℝ)))):=
  ContDiff.sum fun j _=>contDiff_const.mul (zBn.comp (contDiff_id.sub contDiff_const))
 exact hsm.contDiffAt.congr_of_eventuallyEq heq
lemma zFi {a:ℝ}(c:ℕ→ ℝ){t:ℝ}(ht:t≤ a) :
 zBp a c t=0:=by
 rw[zDa a c (N:=0) (by simpa using ht)]
 simp
lemma zGa (a:ℝ){c:ℕ→ ℝ}(hc:∀j,0≤ c j)(t:ℝ) :
 0≤ zBp a c t:=by
 unfold zBp
 exact Finset.sum_nonneg fun j _=>mul_nonneg (hc j) (zGr _)
lemma zFw (a:ℝ){c:ℕ→ ℝ}(hc:∀j,0≤ c j)(j:ℕ){t:ℝ}
 (ht:a+(j:ℝ)+1≤ t):c j*Qa (-1)≤ zBp a c t:=by
 let N:ℕ:=max (j+1) (Nat.ceil (max 0 (t-a))+1)
 have htN:t≤ a+(N:ℝ):=by
  have h1:t-a≤ (Nat.ceil (max 0 (t-a)):ℝ):=le_trans (le_max_right _ _) (Nat.le_ceil _)
  have h2:(Nat.ceil (max 0 (t-a))+1:ℕ)≤ N:=le_max_right _ _
  have h3:((Nat.ceil (max 0 (t-a)):ℝ)+1)≤ (N:ℝ):=by exact_mod_cast h2
  linarith
 rw[zDa a c htN]
 have hjN:j∈Finset.range N:=Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_left _ _))
 calc c j*Qa (-1)
   ≤ c j*zAh (t-(a+(j:ℝ))):=
    mul_le_mul_of_nonneg_left (zDq (by linarith)) (hc j)
  _≤ ∑i∈Finset.range N,c i*zAh (t-(a+(i:ℝ))):=
    Finset.single_le_sum (f:=fun i=>c i*zAh (t-(a+(i:ℝ))))
     (fun i _=>mul_nonneg (hc i) (zGr _)) hjN
lemma zCr (a:ℝ)(c:ℕ→ ℝ){N:ℕ}{t:ℝ}(ht:t< a+(N:ℝ)) :
 deriv (zBp a c) t=∑j∈Finset.range N,c j*deriv zAh (t-(a+(j:ℝ))):=by
 have heq:zBp a c=ᶠ[𝓝 t] fun s=>∑j∈Finset.range N,c j*zAh (s-(a+(j:ℝ))):=by
  filter_upwards[Iio_mem_nhds ht]with s hs
  exact zDa a c hs.le
 rw[heq.deriv_eq]
 have hd:HasDerivAt (fun s=>∑j∈Finset.range N,c j*zAh (s-(a+(j:ℝ))))
   (∑j∈Finset.range N,c j*deriv zAh (t-(a+(j:ℝ)))) t:=by
  have hterm:∀j∈Finset.range N,
    HasDerivAt (fun s=>c j*zAh (s-(a+(j:ℝ))))
     (c j*deriv zAh (t-(a+(j:ℝ)))) t:=fun j _=>by
   have hs:HasDerivAt (fun s=>s-(a+(j:ℝ))) 1 t:=by simpa using(hasDerivAt_id t).sub_const (a+(j:ℝ))
   have hc1:HasDerivAt zAh (deriv zAh (t-(a+(j:ℝ)))) (t-(a+(j:ℝ))):=
    (zBn.differentiable (by simp) _).hasDerivAt
   simpa using(hc1.comp t hs).const_mul (c j)
  simpa using HasDerivAt.fun_sum hterm
 exact hd.deriv
lemma zDv (a:ℝ){c:ℕ→ ℝ}(hc:∀j,0≤ c j)(t:ℝ) :
 0≤ deriv (zBp a c) t:=by
 let N:ℕ:=Nat.ceil (max 0 (t-a))+2
 have htN:t< a+(N:ℝ):=by
  have h1:t-a≤ (Nat.ceil (max 0 (t-a)):ℝ):=le_trans (le_max_right _ _) (Nat.le_ceil _)
  push_cast [N]; linarith
 rw[zCr a c htN]
 exact Finset.sum_nonneg fun j _=>mul_nonneg (hc j) (zCu _)
lemma zGg (a:ℝ){c:ℕ→ ℝ}(hc:∀j,0≤ c j)(j:ℕ){t:ℝ}
 (ht:a+(j:ℝ)+1≤ t):c j*Qa (-1)≤ deriv (zBp a c) t:=by
 let N:ℕ:=max (j+1) (Nat.ceil (max 0 (t-a))+2)
 have htN:t< a+(N:ℝ):=by
  have h1:t-a≤ (Nat.ceil (max 0 (t-a)):ℝ):=le_trans (le_max_right _ _) (Nat.le_ceil _)
  have h2:(Nat.ceil (max 0 (t-a))+2:ℕ)≤ N:=le_max_right _ _
  have h3:((Nat.ceil (max 0 (t-a)):ℝ)+2)≤ (N:ℝ):=by exact_mod_cast h2
  linarith
 rw[zCr a c htN]
 have hjN:j∈Finset.range N:=Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_left _ _))
 calc c j*Qa (-1)
   ≤ c j*deriv zAh (t-(a+(j:ℝ))):=
    mul_le_mul_of_nonneg_left (zEp (by linarith)) (hc j)
  _≤ ∑i∈Finset.range N,c i*deriv zAh (t-(a+(i:ℝ))):=
    Finset.single_le_sum (f:=fun i=>c i*deriv zAh (t-(a+(i:ℝ))))
     (fun i _=>mul_nonneg (hc i) (zCu _)) hjN
lemma zGf (a:ℝ){c:ℕ→ ℝ}(hc:∀j,0≤ c j)(t:ℝ) :
 0≤ deriv (deriv (zBp a c)) t:=by
 let N:ℕ:=Nat.ceil (max 0 (t-a))+2
 have htN:t< a+(N:ℝ):=by
  have h1:t-a≤ (Nat.ceil (max 0 (t-a)):ℝ):=le_trans (le_max_right _ _) (Nat.le_ceil _)
  push_cast [N]; linarith
 have heq:deriv (zBp a c)=ᶠ[𝓝 t] fun s=>∑j∈Finset.range N,c j*deriv zAh (s-(a+(j:ℝ))):=by
  filter_upwards[Iio_mem_nhds htN]with s hs
  exact zCr a c hs
 rw[heq.deriv_eq]
 have hd:HasDerivAt (fun s=>∑j∈Finset.range N,c j*deriv zAh (s-(a+(j:ℝ))))
   (∑j∈Finset.range N,c j*deriv (deriv zAh) (t-(a+(j:ℝ)))) t:=by
  have hdh1:ContDiff ℝ ∞ (deriv zAh):=
   (Qb ℝ ℝ (1:ℝ)).contDiff.comp (zBn.fderiv_right (by simp))
  have hdh:Differentiable ℝ (deriv zAh):=hdh1.differentiable (by simp)
  have hterm:∀j∈Finset.range N,
    HasDerivAt (fun s=>c j*deriv zAh (s-(a+(j:ℝ))))
     (c j*deriv (deriv zAh) (t-(a+(j:ℝ)))) t:=fun j _=>by
   have hs:HasDerivAt (fun s=>s-(a+(j:ℝ))) 1 t:=by simpa using(hasDerivAt_id t).sub_const (a+(j:ℝ))
   simpa using((hdh _).hasDerivAt.comp t hs).const_mul (c j)
  simpa using HasDerivAt.fun_sum hterm
 rw[hd.deriv]
 exact Finset.sum_nonneg fun j _=>mul_nonneg (hc j) (zDt _)
noncomputable def zAy {n:ℕ} (Ω:Set (E n)) (Φ:E n→ ℝ) (k:ℕ) (z:E n):ℝ:=
 if z∈Ω then 1-Real.smoothTransition (Φ z-(k:ℝ)) else 0
lemma zDh {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 {Φ:E n→ ℝ}(hΦ:ContDiffOn ℝ ∞ Φ Ω)(hΦ_cpt:∀M:ℝ,IsCompact {z∈Ω | Φ z≤ M})(k:ℕ) :
 ContDiff ℝ ∞ (zAy Ω Φ k)∧
 HasCompactSupport (zAy Ω Φ k)∧
 tsupport (zAy Ω Φ k)⊆Ω∧
 (∀z,0≤ zAy Ω Φ k z∧zAy Ω Φ k z≤ 1)∧
 (∀z∈Ω,Φ z≤ (k:ℝ)→ zAy Ω Φ k z=1)∧
 (∀z∈Ω,(k:ℝ)+1≤ Φ z→ zAy Ω Φ k z=0):=by
 let K:={z∈Ω | Φ z≤ (k:ℝ)+1}
 have hK_cpt:IsCompact K:=hΦ_cpt ((k:ℝ)+1)
 have hK_closed:IsClosed K:=hK_cpt.isClosed
 have hK_sub:K⊆Ω:=fun _ hz=>hz.1
 have hzero_off:∀z,z ∉ K→ zAy Ω Φ k z=0:=by
  intro z hz
  by_cases hzΩ:z∈Ω
  ·have hgt:(k:ℝ)+1< Φ z:=by
    by_contra hle; push Not at hle; exact hz ⟨hzΩ,hle⟩
   have h1:Real.smoothTransition (Φ z-(k:ℝ))=1:=
    Real.smoothTransition.one_of_one_le (by linarith)
   simp[zAy,hzΩ,h1]
  ·simp[zAy,hzΩ]
 have htsupp:tsupport (zAy Ω Φ k)⊆K:=
  closure_minimal (fun z hz=>by by_contra hnot; exact hz (hzero_off z hnot)) hK_closed
 have hsm:ContDiff ℝ ∞ (zAy Ω Φ k):=by
  refine contDiff_iff_contDiffAt.mpr fun z=>?_
  by_cases hz:z∈Ω
  ·have heq:zAy Ω Φ k=ᶠ[𝓝 z] fun w=>1-Real.smoothTransition (Φ w-(k:ℝ)):=by
    filter_upwards[hΩ.mem_nhds hz]with w hw; simp[zAy,hw]
   have h1:ContDiffAt ℝ ∞ (fun w=>1-Real.smoothTransition (Φ w-(k:ℝ))) z:=
    contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp z
     ((hΦ.contDiffAt (hΩ.mem_nhds hz)).sub contDiffAt_const))
   exact h1.congr_of_eventuallyEq heq
  ·have hnotK:z ∉ K:=fun hm=>hz (hK_sub hm)
   have heq:zAy Ω Φ k=ᶠ[𝓝 z] 0:=by
    filter_upwards[hK_closed.isOpen_compl.mem_nhds hnotK]with w hw
    exact hzero_off w hw
   exact contDiffAt_const.congr_of_eventuallyEq heq
 refine⟨hsm,Qf hK_cpt (subset_trans (subset_tsupport _) htsupp),
  subset_trans htsupp hK_sub,?_,?_,?_⟩
 ·intro z
  by_cases hz:z∈Ω
  ·simp only[zAy,hz,↓reduceIte]
   have h0:=Real.smoothTransition.nonneg (x:=Φ z-(k:ℝ))
   have h1:=Real.smoothTransition.le_one (x:=Φ z-(k:ℝ))
   constructor<;> linarith
  ·simp[zAy,hz]
 ·intro z hz hle
  simp only[zAy,hz,↓reduceIte]
  rw[Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]
 ·intro z hz hge
  simp only[zAy,hz,↓reduceIte]
  rw[Real.smoothTransition.one_of_one_le (by linarith),sub_self]
lemma zCn {n:ℕ}{K:Set (E n)}(hK:IsCompact K)
 {f:E n→ ℝ}(hf:ContinuousOn f K) :
 ∃B:ℝ,0≤ B∧∀z∈K,f z≤ B:=by
 rcases K.eq_empty_or_nonempty with rfl | hne
 ·exact⟨0,le_rfl,fun _ h=>absurd h (notMem_empty _)⟩
 ·obtain⟨z0,_,hmax⟩:=hK.exists_isMaxOn hne hf
  exact⟨max 0 (f z0),le_max_left _ _,fun z hz=>le_trans (hmax hz) (le_max_right _ _)⟩
lemma zFj {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 {R:ℝ}{wt:E n→ ℝ}(hwt:ContDiffOn ℝ ∞ wt Ω)(hwt0:∀z∈Ω,0≤ wt z)
 (hwtR:∀z∈Ω,wt z≤ R^2)(hwtL:∀z∈Ω,∀v:E n,4*‖v‖^2≤ levi wt z v)
 {Φ:E n→ ℝ}(hΦ:ContDiffOn ℝ ∞ Φ Ω)
 (hΦ_levi:∀z∈Ω,∀v:E n,0≤ levi Φ z v)
 (hΦ_cpt:∀M:ℝ,IsCompact {z∈Ω | Φ z≤ M})(m:ℕ) :
 ∃ψ φ:E n→ ℝ,
 ContDiffOn ℝ ∞ ψ Ω∧ContDiffOn ℝ ∞ φ Ω∧
 (∀z∈Ω,0≤ ψ z)∧
 (∀z∈Ω,Φ z≤ (m:ℝ)→ ψ z=0∧φ z=wt z)∧
 (∀z∈Ω,wt z+2*ψ z≤ φ z)∧
 (∀k:ℕ,m+2≤ k→ ∀z∈Ω,
 (∑j:Fin n,‖zAa j (fun w=>(zAy Ω Φ k w:ℂ)) z‖^2)≤ Qa (ψ z))∧
 (∀z∈Ω,∀v:E n,
 (1+2*∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2)*‖v‖^2≤ levi φ z v/4):=by
  have hdbar_cont:∀k:ℕ,Continuous (fun z=>∑j:Fin n,‖zAa j (fun w=>(zAy Ω Φ k w:ℂ)) z‖^2):=by
    intro k
    have hsm:ContDiff ℝ ∞ (fun w=>(zAy Ω Φ k w:ℂ)):=
      Complex.ofRealCLM.contDiff.comp (zDh hΩ hΦ hΦ_cpt k).1
    have hfd:Continuous (fderiv ℝ (fun w=>(zAy Ω Φ k w:ℂ))):=hsm.continuous_fderiv (by simp)
    refine continuous_finsetSum _ fun j _=>?_
    have hj:Continuous (zAa j (fun w=>(zAy Ω Φ k w:ℂ))):=
      (((Qb ℝ ℂ (eVec j)).continuous.comp hfd).add
        (continuous_const.mul ((Qb ℝ ℂ (fVec j)).continuous.comp hfd))).div_const 2
    exact hj.norm.pow 2
  have hBk_ex:∀j:ℕ,∃B:ℝ,0≤ B∧
      ∀z∈{w∈Ω | Φ w≤ (m+2+j:ℕ)+1},
        (∑i:Fin n,‖zAa i (fun w=>(zAy Ω Φ (m+2+j) w:ℂ)) z‖^2)≤ B:=
    fun j=>zCn (hΦ_cpt _) (hdbar_cont _).continuousOn
  choose B hB_nn hB_le using hBk_ex
  let cψ:ℕ→ ℝ:=fun j=>Qa 1*Real.log (B j+1)
  have hcψ_nn:∀j,0≤ cψ j:=fun j=>
    mul_nonneg (Real.exp_pos 1).le (Real.log_nonneg (by linarith[hB_nn j]))
  let μ:ℝ→ ℝ:=zBp ((m:ℝ)+1) cψ
  let ψ:E n→ ℝ:=fun z=>μ (Φ z)
  have hψ_sm:ContDiffOn ℝ ∞ ψ Ω:=(zCd _ _).comp_contDiffOn hΦ
  have hψ_nn:∀z∈Ω,0≤ ψ z:=fun z _=>zGa _ hcψ_nn _
  have hψ_zero:∀z∈Ω,Φ z≤ (m:ℝ)+1→ ψ z=0:=fun z _ hle=>
    zFi cψ hle
  have hψ_dbar:∀k:ℕ,m+2≤ k→ ∀z∈Ω,
      (∑i:Fin n,‖zAa i (fun w=>(zAy Ω Φ k w:ℂ)) z‖^2)≤ Qa (ψ z):=by
    intro k hk z hz
    have hprops:=zDh hΩ hΦ hΦ_cpt k
    by_cases hlt:Φ z< (k:ℝ)
    ·
      have hev:(fun w=>(zAy Ω Φ k w:ℂ))=ᶠ[𝓝 z] fun _=>(1:ℂ):=by
        filter_upwards[hΩ.mem_nhds hz,(hΦ.continuousOn.continuousAt (hΩ.mem_nhds hz)).eventually (Iio_mem_nhds hlt)]with w hw hΦw
        simp[hprops.2.2.2.2.1 w hw hΦw.le]
      have hfd:fderiv ℝ (fun w=>(zAy Ω Φ k w:ℂ)) z=0:=by
        rw[hev.fderiv_eq]; simp
      have hsum0:(∑i:Fin n,‖zAa i (fun w=>(zAy Ω Φ k w:ℂ)) z‖^2)=0:=
        Finset.sum_eq_zero fun i _=>by simp[zAa,hfd]
      rw[hsum0]; exact(Real.exp_pos _).le
    · push Not at hlt
      by_cases hgt:(k:ℝ)+1< Φ z
      · have hev:(fun w=>(zAy Ω Φ k w:ℂ))=ᶠ[𝓝 z] fun _=>(0:ℂ):=by
          filter_upwards[hΩ.mem_nhds hz,(hΦ.continuousOn.continuousAt (hΩ.mem_nhds hz)).eventually (Ioi_mem_nhds hgt)]with w hw hΦw
          simp[hprops.2.2.2.2.2 w hw hΦw.le]
        have hfd:fderiv ℝ (fun w=>(zAy Ω Φ k w:ℂ)) z=0:=by
          rw[hev.fderiv_eq]; simp
        have hsum0:(∑i:Fin n,‖zAa i (fun w=>(zAy Ω Φ k w:ℂ)) z‖^2)=0:=
          Finset.sum_eq_zero fun i _=>by simp[zAa,hfd]
        rw[hsum0]; exact(Real.exp_pos _).le
      · push Not at hgt
        let j:ℕ:=k-(m+2)
        have hkj:k=m+2+j:=by omega
        have hbound:=hB_le j z ⟨hz,by rw[←hkj]; exact hgt⟩
        have hkj_real:((m:ℝ)+1)+(j:ℝ)+1≤ Φ z:=by
          have:((m+2+j:ℕ):ℝ)=(m:ℝ)+1+(j:ℝ)+1:=by push_cast; ring
          rw[←this,←hkj]; exact hlt
        have hμ_ge:Real.log (B j+1)≤ ψ z:=by
          have h1:=zFw ((m:ℝ)+1) hcψ_nn j hkj_real
          have h2:cψ j*Qa (-1)=Real.log (B j+1):=by
            simp only[cψ]
            rw[mul_right_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
          linarith
        have hexp_ge:B j+1≤ Qa (ψ z):=by
          have hpos:0< B j+1:=by linarith[hB_nn j]
          simpa[Real.exp_log hpos] using Real.exp_le_exp.mpr hμ_ge
        rw[hkj]
        linarith
  let aR:ℝ:=R^2+1
  have haR_pos:0< aR:=by positivity
  let Φm:E n→ ℝ:=fun z=>(aR*Qa 1)*zAh (Φ z-(m:ℝ))
  let G:E n→ ℝ:=fun z=>Φm z+wt z
  have hΦm_sm:ContDiffOn ℝ ∞ Φm Ω:=
    contDiffOn_const.mul (zBn.comp_contDiffOn (hΦ.sub contDiffOn_const))
  have hG_sm:ContDiffOn ℝ ∞ G Ω:=hΦm_sm.add hwt
  have hG_le_R2:∀z∈Ω,Φ z≤ (m:ℝ)→ G z≤ R^2:=by
    intro z hz hle
    have h0:zAh (Φ z-(m:ℝ))=0:=zCm (by linarith)
    have hnorm:wt z≤ R^2:=hwtR z hz
    simp only[G,Φm,h0,mul_zero,zero_add]
    exact hnorm
  have hG_ge_aR:∀z∈Ω,(m:ℝ)+1≤ Φ z→ aR≤ G z:=by
    intro z hz hge
    have h1:Qa (-1)≤ zAh (Φ z-(m:ℝ)):=zDq (by linarith)
    have h2:aR≤ Φm z:=by
      calc aR=(aR*Qa 1)*Qa (-1):=by
            rw[mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
        _≤ (aR*Qa 1)*zAh (Φ z-(m:ℝ)):=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3:0≤ wt z:=hwt0 z hz
    dsimp only[G]; linarith
  have hG_cpt:∀T:ℝ,IsCompact {z∈Ω | G z≤ T}:=by
    intro T
    let M:ℝ:=(m:ℝ)+max 1 (max 0 T/aR)
    have hsub:{z∈Ω | G z≤ T}={z∈{w∈Ω | Φ w≤ M} | G z≤ T}:=by
      ext z
      constructor
      · rintro⟨hzΩ,hGT⟩
        refine⟨⟨hzΩ,?_⟩,hGT⟩
        by_cases h1:Φ z-(m:ℝ)≤ 1
        · have:1≤ max 1 (max 0 T/aR):=le_max_left _ _
          linarith
        · push Not at h1
          have hlin:Qa (-1)*(Φ z-(m:ℝ))≤ zAh (Φ z-(m:ℝ)):=
            zDx h1.le
          have hΦm_le:Φm z≤ T:=by dsimp [G]at hGT; linarith[hwt0 z hzΩ]
          have hmul:aR*(Φ z-(m:ℝ))≤ Φm z:=by
            calc aR*(Φ z-(m:ℝ))
                = (aR*Qa 1)*(Qa (-1)*(Φ z-(m:ℝ))):=by
                    rw[←mul_assoc,mul_assoc aR,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
              _≤ (aR*Qa 1)*zAh (Φ z-(m:ℝ)):=
                    mul_le_mul_of_nonneg_left hlin (by positivity)
          have hdiv:Φ z-(m:ℝ)≤ max 0 T/aR:=by
            rw[le_div_iff₀ haR_pos]
            have:T≤ max 0 T:=le_max_right _ _
            linarith
          have:max 0 T/aR≤ max 1 (max 0 T/aR):=le_max_right _ _
          linarith
      · rintro⟨⟨hzΩ,_⟩,hGT⟩; exact⟨hzΩ,hGT⟩
    rw[hsub]
    have hKcpt:=hΦ_cpt M
    refine hKcpt.of_isClosed_subset ?_ (fun _ hz=>hz.1)
    rw[←isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.mpr fun z hz=>?_
    by_cases hzK:z∈{w∈Ω | Φ w≤ M}
    · have hgt:T< G z:=by by_contra hle; push Not at hle; exact hz ⟨hzK,hle⟩
      have hGc:ContinuousAt G z:=hG_sm.continuousOn.continuousAt (hΩ.mem_nhds hzK.1)
      filter_upwards[hGc.eventually (Ioi_mem_nhds hgt)]with w hw hmem
      exact not_le_of_gt hw hmem.2
    · filter_upwards[hKcpt.isClosed.isOpen_compl.mem_nhds hzK]with w hw hmem
      exact hw hmem.1
  have hdelψ_cont:ContinuousOn (fun z=>max (2*ψ z) (2*∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2)) Ω:=by
    have hψc:ContDiffOn ℝ 2 (fun w=>(ψ w:ℂ)) Ω:=
      Complex.ofRealCLM.contDiff.contDiffOn.comp (hψ_sm.of_le zAx) (mapsTo_univ _ _)
    have hfd:=hψc.continuousOn_fderiv_of_isOpen hΩ (by decide)
    have hsum:ContinuousOn (fun z=>∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2) Ω:=by
      refine continuousOn_finsetSum _ fun j _=>?_
      have hj:ContinuousOn (zAb j (fun w=>(ψ w:ℂ))) Ω:=
        (((Qb ℝ ℂ (eVec j)).continuous.comp_continuousOn hfd).sub
          (continuousOn_const.mul ((Qb ℝ ℂ (fVec j)).continuous.comp_continuousOn hfd))).div_const 2
      exact hj.norm.pow 2
    have h1:ContinuousOn (fun z=>2*ψ z) Ω:=continuousOn_const.mul hψ_sm.continuousOn
    have h2:ContinuousOn (fun z=>2*∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2) Ω:=
      continuousOn_const.mul hsum
    exact h1.sup h2
  have hDj_ex:∀j:ℕ,∃D:ℝ,0≤ D∧
      ∀z∈{w∈Ω | G w≤ R^2+(j:ℝ)+2},
        max (2*ψ z) (2*∑i:Fin n,‖zAb i (fun w=>(ψ w:ℂ)) z‖^2)≤ D:=
    fun j=>zCn (hG_cpt _) (hdelψ_cont.mono fun _ hz=>hz.1)
  choose D hD_nn hD_le using hDj_ex
  let cχ:ℕ→ ℝ:=fun j=>Qa 1*D j
  have hcχ_nn:∀j,0≤ cχ j:=fun j=>mul_nonneg (Real.exp_pos 1).le (hD_nn j)
  let χ:ℝ→ ℝ:=zBp (R^2) cχ
  let φ:E n→ ℝ:=fun z=>wt z+χ (G z)
  have hφ_sm:ContDiffOn ℝ ∞ φ Ω:=
    hwt.add ((zCd _ _).comp_contDiffOn hG_sm)
  have hlevi_norm:=hwtL
  have hlevi_G:∀z∈Ω,∀v:E n,4*‖v‖^2≤ levi G z v:=by
    intro z hz v
    have h1:levi G z v=levi Φm z v+levi wt z v:=
      zHe hΩ (hΦm_sm.of_le zAx) (hwt.of_le zAx) hz v
    have h2:levi Φm z v=(aR*Qa 1)*levi (fun w=>zAh (Φ w-(m:ℝ))) z v:=
      zEk hΩ (aR*Qa 1)
        ((zBn.of_le zAx).comp_contDiffOn ((hΦ.of_le zAx).sub contDiffOn_const)) hz v
    have h3:0≤ levi (fun w=>zAh (Φ w-(m:ℝ))) z v:=by
      have hΦsub_sm:ContDiffOn ℝ 2 (fun w=>Φ w-(m:ℝ)) Ω:=
        (hΦ.of_le zAx).sub contDiffOn_const
      have hcomp:=zFp hΩ hΦsub_sm hz
        (zBn.contDiffAt.of_le zAx) v
      have hΦsub_levi:levi (fun w=>Φ w-(m:ℝ)) z v=levi Φ z v:=by
        have hrew:(fun w=>Φ w-(m:ℝ))=fun w=>Φ w+(-(m:ℝ)):=by funext w; ring
        rw[hrew,zHe hΩ (hΦ.of_le zAx) contDiffOn_const hz v]
        have hc0:levi (fun _:E n=>-(m:ℝ)) z v=0:=by simp[levi]
        rw[hc0,add_zero]
      change 0≤ levi (zAh∘ fun w=>Φ w-(m:ℝ)) z v
      rw[hcomp,hΦsub_levi]
      exact add_nonneg (mul_nonneg (zCu _) (hΦ_levi z hz v))
        (mul_nonneg (zDt _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hL:=hlevi_norm z hz v
    rw[h1,h2]
    have hΦm_nn:0≤ (aR*Qa 1)*levi (fun w=>zAh (Φ w-(m:ℝ))) z v:=
      mul_nonneg (by positivity) h3
    linarith
  refine⟨ψ,φ,hψ_sm,hφ_sm,hψ_nn,?_,?_,hψ_dbar,?_⟩
  ·
    intro z hz hle
    refine⟨hψ_zero z hz (by linarith),?_⟩
    have hχ0:χ (G z)=0:=zFi cχ (hG_le_R2 z hz hle)
    simp[φ,hχ0]
  ·
    intro z hz
    dsimp only[φ]
    by_cases hle:Φ z≤ (m:ℝ)+1
    · rw[hψ_zero z hz hle,mul_zero,add_zero]
      linarith[zGa (R^2) hcχ_nn (G z)]
    · push Not at hle
      have hGaR:R^2+1≤ G z:=hG_ge_aR z hz hle.le
      let j:ℕ:=Nat.floor (G z-(R^2+1))
      have hj_le:(j:ℝ)≤ G z-(R^2+1):=Nat.floor_le (by linarith)
      have hj_gt:G z-(R^2+1)< (j:ℝ)+1:=Nat.lt_floor_add_one _
      have hG_bound:G z≤ R^2+(j:ℝ)+2:=by linarith
      have hD_bound:2*ψ z≤ D j:=le_trans (le_max_left _ _) (hD_le j z ⟨hz,hG_bound⟩)
      have hχ_ge:D j≤ χ (G z):=by
        have h1:=zFw (R^2) hcχ_nn j (t:=G z) (by linarith)
        have h2:cχ j*Qa (-1)=D j:=by
          simp only[cχ]
          rw[mul_right_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
        linarith
      linarith
  ·
    intro z hz v
    have h1:levi φ z v=levi wt z v+levi (χ∘ G) z v:=
      zHe hΩ (hwt.of_le zAx)
        (((zCd _ _).of_le zAx).comp_contDiffOn (hG_sm.of_le zAx)) hz v
    have h2:levi (χ∘ G) z v=deriv χ (G z)*levi G z v+
        deriv (deriv χ) (G z)*((fderiv ℝ G z v)^2+(fderiv ℝ G z (Qg•v))^2):=
      zFp hΩ (hG_sm.of_le zAx) hz ((zCd _ _).contDiffAt.of_le zAx) v
    have hlevi_lb:(1+deriv χ (G z))*‖v‖^2≤ levi φ z v/4:=by
      have hL:=hlevi_norm z hz v
      rw[h1,h2]
      have hχ1:0≤ deriv χ (G z):=zDv _ hcχ_nn _
      have hχ2:0≤ deriv (deriv χ) (G z):=zGf _ hcχ_nn _
      have hsq:0≤ (fderiv ℝ G z v)^2+(fderiv ℝ G z (Qg•v))^2:=
        add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hG4:=hlevi_G z hz v
      have hmul:deriv χ (G z)*(4*‖v‖^2)≤ deriv χ (G z)*levi G z v:=
        mul_le_mul_of_nonneg_left hG4 hχ1
      have hterm2:0≤ deriv (deriv χ) (G z)*((fderiv ℝ G z v)^2+(fderiv ℝ G z (Qg•v))^2):=
        mul_nonneg hχ2 hsq
      linarith
    have hderiv_ge:2*∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2≤ deriv χ (G z):=by
      by_cases hle:Φ z≤ (m:ℝ)+1
      ·
        have hμ'_zero:deriv μ (Φ z)=0:=by
          have h1:deriv μ (Φ z)=
              ∑j∈Finset.range 1,cψ j*deriv zAh (Φ z-(((m:ℝ)+1)+(j:ℝ))):=
            zCr ((m:ℝ)+1) cψ (N:=1) (by push_cast; linarith)
          rw[h1]
          simp[zCe (by linarith:Φ z-((m:ℝ)+1)≤ 0)]
        have hψ_fderiv:fderiv ℝ (fun w=>(ψ w:ℂ)) z=0:=by
          have hΦd:Qc ℝ Φ z:=(hΦ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
          have hμd:HasDerivAt μ 0 (Φ z):=by
            rw[←hμ'_zero]
            exact((zCd _ _).differentiable (by simp) _).hasDerivAt
          have hcomp:HasFDerivAt ψ ((0:ℝ)•fderiv ℝ Φ z) z:=hμd.comp_hasFDerivAt z hΦd.hasFDerivAt
          have hcomp0:HasFDerivAt ψ (0:E n→L[ℝ] ℝ) z:=by simpa using hcomp
          have hc:HasFDerivAt (fun w=>(ψ w:ℂ)) (Complex.ofRealCLM.comp (0:E n→L[ℝ] ℝ)) z:=
            Complex.ofRealCLM.hasFDerivAt.comp z hcomp0
          simpa using hc.fderiv
        have hsum0:(∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2)=0:=
          Finset.sum_eq_zero fun j _=>by simp[zAb,hψ_fderiv]
        rw[hsum0,mul_zero]
        exact zDv _ hcχ_nn _
      · push Not at hle
        have hGaR:R^2+1≤ G z:=hG_ge_aR z hz hle.le
        let j:ℕ:=Nat.floor (G z-(R^2+1))
        have hj_le:(j:ℝ)≤ G z-(R^2+1):=Nat.floor_le (by linarith)
        have hj_gt:G z-(R^2+1)< (j:ℝ)+1:=Nat.lt_floor_add_one _
        have hG_bound:G z≤ R^2+(j:ℝ)+2:=by linarith
        have hD_bound:2*∑i:Fin n,‖zAb i (fun w=>(ψ w:ℂ)) z‖^2≤ D j:=
          le_trans (le_max_right _ _) (hD_le j z ⟨hz,hG_bound⟩)
        have hχ'_ge:D j≤ deriv χ (G z):=by
          have h1:=zGg (R^2) hcχ_nn j (t:=G z) (by linarith)
          have h2:cχ j*Qa (-1)=D j:=by
            simp only[cχ]
            rw[mul_right_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
          linarith
        linarith
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖v‖)) hlevi_lb
end S3
namespace S4
open Set MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate BigOperators Classical Convolution Pointwise
open GA.HD
noncomputable def eVec {n:ℕ} (j:Fin n):E n:=EuclideanSpace.single j (1:ℂ)
noncomputable def fVec {n:ℕ} (j:Fin n):E n:=EuclideanSpace.single j (Qg:ℂ)
noncomputable def zAb {n:ℕ} (j:Fin n) (φ:E n→ ℂ) (z:E n):ℂ:=
 (fderiv ℝ φ z (eVec j)-Qg*fderiv ℝ φ z (fVec j))/2
lemma zAj {n:ℕ}(j:Fin n)(φ:E n→ ℂ)(z:E n) :
 zAa j φ z=(fderiv ℝ φ z (eVec j)+Qg*fderiv ℝ φ z (fVec j))/2:=rfl
lemma zBz:(1:WithTop ℕ∞)≤ ∞:=WithTop.coe_le_coe.mpr le_top
noncomputable def zBv {n:ℕ} (ε:ℝ) (x:E n):ℝ:=
 1-Real.smoothTransition (4*‖x‖^2/ε^2-1)
lemma zEf {n:ℕ}:ContDiff ℝ ∞ (fun x:E n=>‖x‖^2):=by
 let _:InnerProductSpace ℝ (E n):=InnerProductSpace.rclikeToReal ℂ (E n)
 have hsq:(fun x:E n=>‖x‖^2)=fun x=>@inner ℝ (E n) _ x x:=by
  funext x; exact(real_inner_self_eq_norm_sq x).symm
 rw[hsq]
 exact contDiff_id.inner ℝ contDiff_id
lemma zFv {n:ℕ}(ε:ℝ):ContDiff ℝ ∞ (zBv (n:=n) ε):=
 contDiff_const.sub (Real.smoothTransition.contDiff.comp
  (((contDiff_const.mul zEf).div_const (ε^2)).sub contDiff_const))
lemma zGw {n:ℕ}(ε:ℝ)(x:E n):0≤ zBv ε x:=by
 dsimp only[zBv]
 linarith[Real.smoothTransition.le_one (x:=4*‖x‖^2/ε^2-1)]
lemma zHc {n:ℕ}{ε:ℝ}(hε:0< ε){x:E n}(hx:‖x‖≤ ε/2) :
 zBv ε x=1:=by
 dsimp only[zBv]
 have h1:4*‖x‖^2≤ ε^2:=by nlinarith[norm_nonneg x]
 have h2:4*‖x‖^2/ε^2≤ 1:=(div_le_one (by positivity)).mpr h1
 rw[Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]
lemma zGp {n:ℕ}{ε:ℝ}(hε:0< ε){x:E n}(hx:ε≤ ‖x‖) :
 zBv ε x=0:=by
 dsimp only[zBv]
 have h1:2*ε^2≤ 4*‖x‖^2:=by nlinarith
 have h2:2≤ 4*‖x‖^2/ε^2:=(le_div_iff₀ (by positivity)).mpr h1
 rw[Real.smoothTransition.one_of_one_le (by linarith),sub_self]
lemma zDi {n:ℕ}{ε:ℝ}(hε:0< ε) :
 tsupport (zBv (n:=n) ε)⊆Metric.closedBall (0:E n) ε:=by
 refine closure_minimal (fun x hx=>?_) Metric.isClosed_closedBall
 simp only[Metric.mem_closedBall,dist_zero_right]
 by_contra hgt
 push Not at hgt
 exact hx (zGp hε hgt.le)
lemma zCz {n:ℕ}{ε:ℝ}(hε:0< ε) :
 HasCompactSupport (zBv (n:=n) ε):=
 Qf (isCompact_closedBall (0:E n) ε)
  (subset_trans (subset_tsupport _) (zDi hε))
lemma zDz {n:ℕ}{ε:ℝ}(hε:0< ε) :
 0< ∫x:E n,zBv ε x:=by
 have hint:Integrable (zBv (n:=n) ε) (volume:Measure (E n)):=
  (zFv ε).continuous.integrable_of_hasCompactSupport (zCz hε)
 let B:Set (E n):=Metric.ball (0:E n) (ε/2)
 have hB_open:IsOpen B:=Metric.isOpen_ball
 have hB_ne:B.Nonempty:=⟨0,Metric.mem_ball_self (half_pos hε)⟩
 have hB_pos:0< volume.real B:=by
  have h1:volume B≠0:=(hB_open.measure_pos volume hB_ne).ne'
  have h2:volume B≠ ⊤:=(lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) measure_closedBall_lt_top).ne
  exact ENNReal.toReal_pos h1 h2
 have hB_int:Integrable (B.indicator (fun _=>(1:ℝ))) (volume:Measure (E n)):=
  (integrableOn_const (C:=(1:ℝ)) (hs:=(lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
   measure_closedBall_lt_top).ne)).integrable_indicator hB_open.measurableSet
 have hle:∀x:E n,B.indicator (fun _=>(1:ℝ)) x≤ zBv ε x:=by
  intro x
  by_cases hx:x∈B
  ·rw[Set.indicator_of_mem hx]
   simp only[B,Metric.mem_ball,dist_zero_right]at hx
   rw[zHc hε hx.le]
  ·rw[Set.indicator_of_notMem hx]; exact zGw ε x
 calc (0:ℝ)< volume.real B:=hB_pos
  _=∫x:E n,B.indicator (fun _=>(1:ℝ)) x:=by
    rw[integral_indicator hB_open.measurableSet,setIntegral_const,smul_eq_mul,mul_one]
  _≤ ∫x:E n,zBv ε x:=integral_mono hB_int hint hle
noncomputable def zAf {n:ℕ} {ε:ℝ} (_hε:0< ε) (x:E n):ℝ:=
 zBv ε x/∫y:E n,zBv ε y
lemma zCc {n:ℕ}{ε:ℝ}(hε:0< ε)(x:E n) :
 0≤ zAf (n:=n) hε x:=
 div_nonneg (zGw ε x) (zDz hε).le
lemma zBq {n:ℕ}{ε:ℝ}(hε:0< ε) :
 ∫x:E n,zAf (n:=n) hε x=1:=by
 simp only[zAf,integral_div]
 exact div_self (zDz hε).ne'
lemma zAm {n:ℕ}{ε:ℝ}(hε:0< ε) :
 ContDiff ℝ ∞ (zAf (n:=n) hε):=
 (zFv ε).div_const _
lemma zAw {n:ℕ}{ε:ℝ}(hε:0< ε) :
 HasCompactSupport (zAf (n:=n) hε):=
 Qf (zCz hε) fun x hx=>
  subset_tsupport _ fun h0=>hx (by simp[zAf,h0])
lemma zEy {n:ℕ}{ε:ℝ}(hε:0< ε) :
 tsupport (zAf (n:=n) hε)⊆Metric.closedBall (0:E n) ε:=by
 refine subset_trans (closure_mono fun x hx=>?_) (zDi hε)
 exact fun h0=>hx (by simp[zAf,h0])
lemma zBc {n:ℕ}{ε:ℝ}(hε:0< ε){x:E n}(hx:ε< ‖x‖) :
 zAf hε x=0:=by
 by_contra hne
 have hmem:x∈Metric.closedBall (0:E n) ε:=
  zEy hε (subset_tsupport _ hne)
 simp only[Metric.mem_closedBall,dist_zero_right]at hmem
 linarith
lemma zCb {n:ℕ}{ε:ℝ}(hε:0< ε) :
 Integrable (zAf hε) (volume:Measure (E n)):=
 (zAm hε).continuous.integrable_of_hasCompactSupport (zAw hε)
noncomputable def zAe {n:ℕ} {ε:ℝ} (hε:0< ε) (f:E n→ ℂ):E n→ ℂ:=
 (zAf hε) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,(volume:Measure (E n))] f
lemma zCx {n:ℕ}{ε:ℝ}(hε:0< ε)(f:E n→ ℂ)(x:E n) :
 zAe hε f x=∫t:E n,(zAf hε t:ℂ)*f (x-t):=by
 simp only[zAe,convolution_def,ContinuousLinearMap.lsmul_apply,Complex.real_smul]
lemma zDf {n:ℕ}{ε:ℝ}(hε:0< ε)(f:E n→ ℂ)(x:E n) :
 zAe hε f x=∫t:E n,(zAf hε (x-t):ℂ)*f t:=by
 simp only[zAe,convolution_eq_swap,ContinuousLinearMap.lsmul_apply,Complex.real_smul]
lemma zJe {n:ℕ}{ε:ℝ}(hε:0< ε){f g:E n→ ℂ}
 (hf:MemLp f 2 (volume:Measure (E n)))(hg:MemLp g 2 (volume:Measure (E n)))(x:E n) :
 zAe hε (fun y=>f y-g y) x=zAe hε f x-zAe hε g x:=by
 have hρL2:MemLp (fun t=>(zAf hε t:ℂ)) 2 (volume:Measure (E n)):=
  (Complex.ofRealCLM.continuous.comp (zAm hε).continuous).memLp_of_hasCompactSupport
   (zAw hε |>.comp_left Complex.ofReal_zero)
 have htr:∀{u:E n→ ℂ},MemLp u 2 (volume:Measure (E n))→
   Integrable (fun t=>(zAf hε t:ℂ)*u (x-t)) (volume:Measure (E n)):=by
  intro u hu
  have hu_shift:MemLp (fun t=>u (x-t)) 2 (volume:Measure (E n)):=
   hu.comp_measurePreserving (Measure.measurePreserving_sub_left (volume:Measure (E n)) x)
  exact hρL2.integrable_mul hu_shift
 simp only[zCx,mul_sub]
 exact integral_sub (htr hf) (htr hg)
lemma zBa {n:ℕ}{ε:ℝ}(hε:0< ε){f:E n→ ℂ}
 (hf:LocallyIntegrable f (volume:Measure (E n))) :
 ContDiff ℝ ∞ (zAe hε f):=
 (zAw hε).contDiff_convolution_left
  (ContinuousLinearMap.lsmul ℝ ℝ) (zAm hε) hf
lemma zCg {n:ℕ}{ε:ℝ}(hε:0< ε){f:E n→ ℂ}
 (hf:LocallyIntegrable f (volume:Measure (E n)))(x v:E n) :
 fderiv ℝ (zAe hε f) x v=
 ∫t:E n,((fderiv ℝ (zAf hε) (x-t) v:ℝ):ℂ)*f t:=by
 have hfd:=(zAw hε).hasFDerivAt_convolution_left
  (ContinuousLinearMap.lsmul ℝ ℝ) ((zAm hε).of_le zBz) hf x
 have hev:=congrArg (fun L=>L v) hfd.fderiv
 unfold zAe
 rw[hev,convolution_eq_swap]
 have hint:Integrable (fun t:E n=>
   ((ContinuousLinearMap.lsmul ℝ ℝ:ℝ→L[ℝ] ℂ→L[ℝ] ℂ).precompL (E n)
    (fderiv ℝ (zAf hε) (x-t))) (f t)) (volume:Measure (E n)):=by
  have hce:ConvolutionExistsAt (fderiv ℝ (zAf hε)) f x
    ((ContinuousLinearMap.lsmul ℝ ℝ:ℝ→L[ℝ] ℂ→L[ℝ] ℂ).precompL (E n)) volume:=by
   have hsupp:HasCompactSupport (fderiv ℝ (zAf (n:=n) hε)):=
    Qf (zAw (n:=n) hε) fun z hz=>by
     by_contra hnot
     have hzero:zAf (n:=n) hε=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hnot
     exact hz (by rw[hzero.fderiv_eq]; simp)
   exact hsupp.convolutionExists_left _ ((zAm hε).continuous_fderiv (by simp)) hf x
  exact hce.integrable_swap
 have hcomm:=(Qb ℝ ℂ v).integral_comp_comm hint
 change (Qb ℝ ℂ v)
  (∫t:E n,((ContinuousLinearMap.lsmul ℝ ℝ:ℝ→L[ℝ] ℂ→L[ℝ] ℂ).precompL (E n)
   (fderiv ℝ (zAf hε) (x-t))) (f t))=_
 rw[←hcomm]
 refine integral_congr_ae (Eventually.of_forall fun t=>?_)
 simp[ContinuousLinearMap.precompL_apply,Complex.real_smul]
lemma zFd {n:ℕ}{ε:ℝ}(hε:0< ε){f:E n→ ℂ}
 (hf:LocallyIntegrable f (volume:Measure (E n)))(j:Fin n)(x:E n) :
 zAa j (zAe hε f) x=
 ∫t:E n,zAa j (fun y=>(zAf hε y:ℂ)) (x-t)*f t:=by
 have hsupp_dir:∀v:E n,HasCompactSupport (fun y=>((fderiv ℝ (zAf hε) y v:ℝ):ℂ)):=fun v=>
  Qf (zAw hε) fun z hz=>by
   by_contra hnot
   have hzero:zAf hε=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hnot
   have hfd:fderiv ℝ (zAf hε) z=0:=by rw[hzero.fderiv_eq]; simp
   exact hz (by simp[hfd])
 have hcont_dir:∀v:E n,Continuous (fun y=>((fderiv ℝ (zAf hε) y v:ℝ):ℂ)):=fun v=>
  Complex.ofRealCLM.continuous.comp
   ((Qb ℝ ℝ v).continuous.comp ((zAm hε).continuous_fderiv (by simp)))
 have hint_dir:∀v:E n,
   Integrable (fun t:E n=>((fderiv ℝ (zAf hε) (x-t) v:ℝ):ℂ)*f t) (volume:Measure (E n)):=fun v=>by
  have hce:=(hsupp_dir v).convolutionExists_left (ContinuousLinearMap.mul ℝ ℂ) (hcont_dir v) hf x
  simpa[ContinuousLinearMap.mul_apply'] using hce.integrable_swap
 have hfderiv_c:∀y v:E n,
   fderiv ℝ (fun z=>(zAf hε z:ℂ)) y v=((fderiv ℝ (zAf hε) y v:ℝ):ℂ):=fun y v=>by
  have h:=Complex.ofRealCLM.hasFDerivAt.comp y ((zAm hε).differentiable (by simp) y).hasFDerivAt
  change fderiv ℝ (⇑Complex.ofRealCLM∘ zAf hε) y v=_
  rw[h.fderiv]; rfl
 rw[zAj,zCg hε hf x (eVec j),zCg hε hf x (fVec j),
  ←integral_const_mul,←integral_add (hint_dir (eVec j)) ((hint_dir (fVec j)).const_mul _),
  ←integral_div]
 refine integral_congr_ae (Eventually.of_forall fun t=>?_)
 simp only[zAj,hfderiv_c]
 ring
lemma zJg {n:ℕ}{ε:ℝ}(hε:0< ε){f:E n→ ℂ}
 (hf:LocallyIntegrable f (volume:Measure (E n)))(j:Fin n)(x:E n) :
 zAb j (zAe hε f) x=
 ∫t:E n,zAb j (fun y=>(zAf hε y:ℂ)) (x-t)*f t:=by
 have hsupp_dir:∀v:E n,HasCompactSupport (fun y=>((fderiv ℝ (zAf hε) y v:ℝ):ℂ)):=fun v=>
  Qf (zAw hε) fun z hz=>by
   by_contra hnot
   have hzero:zAf hε=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hnot
   have hfd:fderiv ℝ (zAf hε) z=0:=by rw[hzero.fderiv_eq]; simp
   exact hz (by simp[hfd])
 have hcont_dir:∀v:E n,Continuous (fun y=>((fderiv ℝ (zAf hε) y v:ℝ):ℂ)):=fun v=>
  Complex.ofRealCLM.continuous.comp
   ((Qb ℝ ℝ v).continuous.comp ((zAm hε).continuous_fderiv (by simp)))
 have hint_dir:∀v:E n,
   Integrable (fun t:E n=>((fderiv ℝ (zAf hε) (x-t) v:ℝ):ℂ)*f t) (volume:Measure (E n)):=fun v=>by
  have hce:=(hsupp_dir v).convolutionExists_left (ContinuousLinearMap.mul ℝ ℂ) (hcont_dir v) hf x
  simpa[ContinuousLinearMap.mul_apply'] using hce.integrable_swap
 have hfderiv_c:∀y v:E n,
   fderiv ℝ (fun z=>(zAf hε z:ℂ)) y v=((fderiv ℝ (zAf hε) y v:ℝ):ℂ):=fun y v=>by
  have h:=Complex.ofRealCLM.hasFDerivAt.comp y ((zAm hε).differentiable (by simp) y).hasFDerivAt
  change fderiv ℝ (⇑Complex.ofRealCLM∘ zAf hε) y v=_
  rw[h.fderiv]; rfl
 rw[zAb,zCg hε hf x (eVec j),zCg hε hf x (fVec j),
  ←integral_const_mul,←integral_sub (hint_dir (eVec j)) ((hint_dir (fVec j)).const_mul _),
  ←integral_div]
 refine integral_congr_ae (Eventually.of_forall fun t=>?_)
 simp only[zAb,hfderiv_c]
 ring
lemma zBw {n:ℕ}{ε:ℝ}(hε:0< ε){f:E n→ ℂ}
 (hf:MemLp f 2 (volume:Measure (E n))) :
 Integrable (fun x:E n=>‖zAe hε f x‖^2) (volume:Measure (E n))∧
 (∫x:E n,‖zAe hε f x‖^2)≤ ∫x:E n,‖f x‖^2:=by
 have hρ_nn:∀t:E n,0≤ zAf hε t:=zCc hε
 have hρ_int:Integrable (zAf hε) (volume:Measure (E n)):=zCb hε
 have hf2_int:Integrable (fun x:E n=>‖f x‖^2) (volume:Measure (E n)):=hf.norm.integrable_sq
 have hpt:∀x:E n,‖zAe hε f x‖^2≤ ∫t:E n,zAf hε t*‖f (x-t)‖^2:=by
  intro x
  have hf_shift:MemLp (fun t=>f (x-t)) 2 (volume:Measure (E n)):=
   hf.comp_measurePreserving (Measure.measurePreserving_sub_left (volume:Measure (E n)) x)
  have hρ_bdd:∃C:ℝ,∀t:E n,zAf (n:=n) hε t≤ C:=by
   obtain⟨C,hC⟩:=(zAm (n:=n) hε).continuous.bounded_above_of_compact_support
    (zAw (n:=n) hε)
   exact⟨C,fun t=>le_trans (le_abs_self _) (by simpa[Real.norm_eq_abs] using hC t)⟩
  obtain⟨C,hC⟩:=hρ_bdd
  have hprod_int:Integrable (fun t=>zAf hε t*‖f (x-t)‖^2) (volume:Measure (E n)):=by
   refine hf_shift.norm.integrable_sq.const_mul (max 0 C) |>.mono'
    ((hρ_int.aestronglyMeasurable).mul hf_shift.norm.integrable_sq.aestronglyMeasurable) ?_
   filter_upwards with t
   rw[Real.norm_of_nonneg (mul_nonneg (hρ_nn t) (sq_nonneg _))]
   exact mul_le_mul_of_nonneg_right (le_trans (hC t) (le_max_right _ _)) (sq_nonneg _)
  have hA_L2:MemLp (fun t:E n=>Real.sqrt (zAf hε t)) 2 (volume:Measure (E n)):=by
   refine⟨(Real.continuous_sqrt.comp (zAm hε).continuous).aestronglyMeasurable,?_⟩
   rw[eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
   have heq:(fun t:E n=>‖Real.sqrt (zAf hε t)‖ₑ^ENNReal.toReal (2:ENNReal))=
     fun t:E n=>Qe (zAf hε t):=by
    funext t
    rw[ENNReal.toReal_ofNat,Real.enorm_eq_ofReal (Real.sqrt_nonneg _),ENNReal.rpow_two,
     ←ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (hρ_nn t)]
   rw[heq]
   simpa[hasFiniteIntegral_iff_ofReal (Eventually.of_forall hρ_nn)] using hρ_int.hasFiniteIntegral
  have hB_L2:MemLp (fun t:E n=>Real.sqrt (zAf hε t)*‖f (x-t)‖) 2 (volume:Measure (E n)):=by
   refine⟨(Real.continuous_sqrt.comp (zAm hε).continuous).aestronglyMeasurable.mul
    hf_shift.aestronglyMeasurable.norm,?_⟩
   rw[eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
   have heq:(fun t:E n=>‖Real.sqrt (zAf hε t)*‖f (x-t)‖‖ₑ^ENNReal.toReal (2:ENNReal))=
     fun t:E n=>Qe (zAf hε t*‖f (x-t)‖^2):=by
    funext t
    have hnn:0≤ Real.sqrt (zAf hε t)*‖f (x-t)‖:=mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    rw[ENNReal.toReal_ofNat,Real.enorm_eq_ofReal hnn,ENNReal.rpow_two,
     ←ENNReal.ofReal_pow hnn,mul_pow,Real.sq_sqrt (hρ_nn t)]
   rw[heq]
   simpa[hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t=>mul_nonneg (hρ_nn t) (sq_nonneg _))]
    using hprod_int.hasFiniteIntegral
  have hcs:(∫t:E n,zAf hε t*‖f (x-t)‖)^2≤
    (∫t:E n,zAf hε t)*(∫t:E n,zAf hε t*‖f (x-t)‖^2):=by
   have hquad:∀s:ℝ,
     0≤ s^2*(∫t:E n,zAf hε t) -
       2*s*(∫t:E n,zAf hε t*‖f (x-t)‖)+
       (∫t:E n,zAf hε t*‖f (x-t)‖^2):=by
    intro s
    have hmid_int:Integrable (fun t=>zAf hε t*‖f (x-t)‖) (volume:Measure (E n)):=by
     have:=hA_L2.integrable_mul hB_L2
     refine this.congr (Eventually.of_forall fun t=>?_)
     dsimp only[Pi.mul_apply]
     rw[←mul_assoc,Real.mul_self_sqrt (hρ_nn t)]
    have hcomb:(fun t=>(s*Real.sqrt (zAf hε t)-Real.sqrt (zAf hε t)*‖f (x-t)‖)^2)=
      fun t=>s^2*zAf hε t-2*s*(zAf hε t*‖f (x-t)‖)+
       zAf hε t*‖f (x-t)‖^2:=by
     funext t
     have hsq:Real.sqrt (zAf hε t)^2=zAf hε t:=Real.sq_sqrt (hρ_nn t)
     calc (s*Real.sqrt (zAf hε t)-Real.sqrt (zAf hε t)*‖f (x-t)‖)^2
       = s^2*Real.sqrt (zAf hε t)^2 -
         2*s*(Real.sqrt (zAf hε t)^2*‖f (x-t)‖)+
         Real.sqrt (zAf hε t)^2*‖f (x-t)‖^2:=by ring
      _=_:=by rw[hsq]
    have hnn:0≤ ∫t:E n,(s*Real.sqrt (zAf hε t)-Real.sqrt (zAf hε t)*‖f (x-t)‖)^2:=
     integral_nonneg fun t=>sq_nonneg _
    have h12:Integrable (fun t:E n=>s^2*zAf hε t-2*s*(zAf hε t*‖f (x-t)‖)) volume:=
     (hρ_int.const_mul (s^2)).sub (hmid_int.const_mul (2*s))
    rw[hcomb,integral_add h12 hprod_int,
     integral_sub (hρ_int.const_mul (s^2)) (hmid_int.const_mul (2*s)),
     integral_const_mul,integral_const_mul]at hnn
    exact hnn
   have h1:=hquad (∫t:E n,zAf hε t*‖f (x-t)‖)
   rw[zBq hε]at h1 ⊢
   nlinarith
  rw[zBq hε,one_mul]at hcs
  have hnorm_le:‖zAe hε f x‖≤ ∫t:E n,zAf hε t*‖f (x-t)‖:=by
   rw[zCx]
   calc ‖∫t:E n,(zAf hε t:ℂ)*f (x-t)‖
     ≤ ∫t:E n,‖(zAf hε t:ℂ)*f (x-t)‖:=norm_integral_le_integral_norm _
    _=∫t:E n,zAf hε t*‖f (x-t)‖:=by
      refine integral_congr_ae (Eventually.of_forall fun t=>?_)
      dsimp only
      rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (hρ_nn t)]
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) hcs
 have hRHS_eq:(fun x:E n=>∫t:E n,zAf hε t*‖f (x-t)‖^2)=
   (zAf hε) ⋆[ContinuousLinearMap.mul ℝ ℝ,(volume:Measure (E n))] (fun y:E n=>‖f y‖^2):=by
  funext x; simp[convolution_def]
 have hRHS_int:Integrable (fun x:E n=>∫t:E n,zAf hε t*‖f (x-t)‖^2) (volume:Measure (E n)):=by
  rw[hRHS_eq]
  exact hρ_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf2_int
 have hLHS_int:Integrable (fun x:E n=>‖zAe hε f x‖^2) (volume:Measure (E n)):=by
  have hcont:Continuous (zAe hε f):=(zBa hε (hf.locallyIntegrable (by norm_num))).continuous
  refine hRHS_int.mono' (hcont.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw[Real.norm_of_nonneg (sq_nonneg _)]
  exact hpt x
 refine⟨hLHS_int,?_⟩
 calc ∫x:E n,‖zAe hε f x‖^2
   ≤ ∫x:E n,∫t:E n,zAf hε t*‖f (x-t)‖^2:=
    integral_mono hLHS_int hRHS_int hpt
  _=∫x:E n,((zAf hε) ⋆[ContinuousLinearMap.mul ℝ ℝ,(volume:Measure (E n))] (fun y:E n=>‖f y‖^2)) x:=by
    rw[hRHS_eq]
  _=(∫t:E n,zAf hε t)*(∫x:E n,‖f x‖^2):=by
    simpa using integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hρ_int hf2_int
  _=∫x:E n,‖f x‖^2:=by rw[zBq hε,one_mul]
lemma zCa {n:ℕ}{f:E n→ ℂ}(hf:MemLp f 2 (volume:Measure (E n)))
 {ε:ℕ→ ℝ}(hε_pos:∀k,0< ε k)(hε_lim:Tendsto ε atTop (𝓝 0)) :
 Tendsto (fun k=>∫x:E n,‖zAe (hε_pos k) f x-f x‖^2) atTop (𝓝 0):=by
  rw[Metric.tendsto_atTop]
  intro δ hδ
  have hf_rpow:MemLp f (Qe (2:ℝ)) (volume:Measure (E n)):=by simpa using hf
  obtain⟨g,hg_supp,hg_dist,hg_cont,hg_mem⟩:=
    hf_rpow.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num:(0:ℝ)< 2) (ε:=δ/18) (by positivity)
  have hg_L2:MemLp g 2 (volume:Measure (E n)):=by simpa using hg_mem
  have hg_sq:(∫x:E n,‖f x-g x‖^2)≤ δ/18:=by
    simpa[Real.rpow_two] using hg_dist
  have hg_uc:UniformContinuous g:=hg_supp.uniformContinuous_of_continuous hg_cont
  obtain⟨R,hR⟩:=hg_supp.isBounded.subset_closedBall (0:E n)
  let B:Set (E n):=Metric.closedBall (0:E n) (R+1)
  have hB_fin:volume B< ⊤:=measure_closedBall_lt_top
  let V:ℝ:=volume.real B
  have hV_nn:0≤ V:=ENNReal.toReal_nonneg
  have hη_pos:0< Real.sqrt (δ/(6*(V+1))):=Real.sqrt_pos.mpr (by positivity)
  obtain⟨r,hr_pos,hr_uc⟩:=Metric.uniformContinuous_iff.mp hg_uc _ hη_pos
  have hmin_pos:0< min 1 r:=lt_min one_pos hr_pos
  obtain⟨N,hN⟩:=Metric.tendsto_atTop.mp hε_lim (min 1 r) hmin_pos
  refine⟨N,fun k hk=>?_⟩
  have hεk_lt:ε k< min 1 r:=by
    have:=hN k hk
    rw[Real.dist_eq,sub_zero,abs_of_pos (hε_pos k)]at this
    exact this
  have hεk_le1:ε k≤ 1:=le_of_lt (lt_of_lt_of_le hεk_lt (min_le_left _ _))
  have hεk_ltr:ε k< r:=lt_of_lt_of_le hεk_lt (min_le_right _ _)
  have hg_moll_pt:∀x:E n,‖zAe (hε_pos k) g x-g x‖≤ Real.sqrt (δ/(6*(V+1))):=by
    intro x
    have hgx:g x=∫t:E n,(zAf (hε_pos k) t:ℂ)*g x:=by
      rw[integral_mul_const,integral_complex_ofReal,zBq (hε_pos k),Complex.ofReal_one,one_mul]
    rw[zCx,hgx,←integral_sub]
    · calc ‖∫t:E n,((zAf (hε_pos k) t:ℂ)*g (x-t)-(zAf (hε_pos k) t:ℂ)*g x)‖
          ≤ ∫t:E n,‖(zAf (hε_pos k) t:ℂ)*(g (x-t)-g x)‖:=by
            simpa[mul_sub] using norm_integral_le_integral_norm
              (fun t=>(zAf (hε_pos k) t:ℂ)*(g (x-t)-g x))
        _≤ ∫t:E n,zAf (hε_pos k) t*Real.sqrt (δ/(6*(V+1))):=by
            refine integral_mono ?_ ((zCb (hε_pos k)).mul_const _) fun t=>?_
            · have hcont_t:Continuous (fun t=>‖(zAf (hε_pos k) t:ℂ)*(g (x-t)-g x)‖):=
                ((Complex.ofRealCLM.continuous.comp (zAm (hε_pos k)).continuous).mul
                  ((hg_cont.comp (continuous_const.sub continuous_id)).sub continuous_const)).norm
              refine hcont_t.integrable_of_hasCompactSupport
                (Qf (zAw (hε_pos k)) fun t ht=>by
                  by_contra hnot; exact ht (by simp[image_eq_zero_of_notMem_tsupport hnot]))
            · rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (zCc (hε_pos k) t)]
              by_cases ht:‖t‖≤ ε k
              · have hd:dist (x-t) x< r:=by
                  rw[dist_eq_norm,sub_sub_cancel_left,norm_neg]; linarith
                have hdist:‖g (x-t)-g x‖≤ Real.sqrt (δ/(6*(V+1))):=by
                  rw[←dist_eq_norm]; exact(hr_uc hd).le
                exact mul_le_mul_of_nonneg_left hdist (zCc (hε_pos k) t)
              · push Not at ht
                rw[zBc (hε_pos k) ht,zero_mul,zero_mul]
        _=Real.sqrt (δ/(6*(V+1))):=by
            rw[integral_mul_const,zBq (hε_pos k),one_mul]
    · have hcont_t:Continuous (fun t=>(zAf (hε_pos k) t:ℂ)*g (x-t)):=
        (Complex.ofRealCLM.continuous.comp (zAm (hε_pos k)).continuous).mul
          (hg_cont.comp (continuous_const.sub continuous_id))
      exact hcont_t.integrable_of_hasCompactSupport
        (Qf (zAw (hε_pos k)) fun t ht=>by
          by_contra hnot; exact ht (by simp[image_eq_zero_of_notMem_tsupport hnot]))
    · exact(Complex.ofRealCLM.integrable_comp (zCb (hε_pos k))).mul_const _
  have hg_moll_zero_off:∀x:E n,x ∉ B→ zAe (hε_pos k) g x-g x=0:=by
    intro x hx
    have hx_gt:R+1< ‖x‖:=by simpa[B,Metric.mem_closedBall,dist_zero_right] using hx
    have hgx:g x=0:=by
      by_contra hne
      have hmem:x∈Metric.closedBall (0:E n) R:=hR (subset_tsupport g hne)
      simp only[Metric.mem_closedBall,dist_zero_right]at hmem; linarith
    have hmg:zAe (hε_pos k) g x=0:=by
      rw[zCx]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun t=>?_)
      by_cases ht:‖t‖≤ ε k
      · have hgxt:g (x-t)=0:=by
          by_contra hne
          have hmem:x-t∈Metric.closedBall (0:E n) R:=hR (subset_tsupport g hne)
          simp only[Metric.mem_closedBall,dist_zero_right]at hmem
          have htri:‖x‖-‖t‖≤ ‖x-t‖:=by
            have:=norm_add_le (x-t) t; simpa using this
          linarith
        simp[hgxt]
      · push Not at ht
        simp[zBc (hε_pos k) ht]
    simp[hgx,hmg]
  have hg_moll_int:(∫x:E n,‖zAe (hε_pos k) g x-g x‖^2)≤ δ/6:=by
    let C0:ℝ:=δ/(6*(V+1))
    have hC0_nn:0≤ C0:=by positivity
    have hdom:Integrable (B.indicator (fun _=>C0)) (volume:Measure (E n)):=
      (integrableOn_const (C:=C0) (hs:=hB_fin.ne)).integrable_indicator Metric.isClosed_closedBall.measurableSet
    have hle:∀x:E n,‖zAe (hε_pos k) g x-g x‖^2≤ B.indicator (fun _=>C0) x:=by
      intro x
      by_cases hx:x∈B
      · rw[Set.indicator_of_mem hx]
        have h1:=hg_moll_pt x
        have h2:=pow_le_pow_left₀ (norm_nonneg _) h1 2
        rwa [Real.sq_sqrt hC0_nn]at h2
      · rw[Set.indicator_of_notMem hx,hg_moll_zero_off x hx,norm_zero,zero_pow (by norm_num)]
    have hcont_mg:Continuous (fun x=>‖zAe (hε_pos k) g x-g x‖^2):=
      (((zBa (hε_pos k) (hg_L2.locallyIntegrable (by norm_num))).continuous.sub hg_cont).norm).pow 2
    have hint_mg:Integrable (fun x=>‖zAe (hε_pos k) g x-g x‖^2) (volume:Measure (E n)):=
      hdom.mono' hcont_mg.aestronglyMeasurable (Eventually.of_forall fun x=>by
        rw[Real.norm_of_nonneg (sq_nonneg _)]; exact hle x)
    calc ∫x:E n,‖zAe (hε_pos k) g x-g x‖^2
        ≤ ∫x:E n,B.indicator (fun _=>C0) x:=integral_mono hint_mg hdom hle
      _=V*C0:=by
          rw[integral_indicator Metric.isClosed_closedBall.measurableSet,setIntegral_const,smul_eq_mul]
      _≤ (V+1)*C0:=mul_le_mul_of_nonneg_right (by linarith) hC0_nn
      _=δ/6:=by dsimp [C0]; field_simp [show V+1≠0 by linarith]
  have hY:=zBw (hε_pos k) (hf.sub hg_L2)
  have h1_int:Integrable (fun x:E n=>‖zAe (hε_pos k) (fun y=>f y-g y) x‖^2) volume:=hY.1
  have h2_int:Integrable (fun x:E n=>‖zAe (hε_pos k) g x-g x‖^2) volume:=by
    have hcont_mg:Continuous (fun x=>‖zAe (hε_pos k) g x-g x‖^2):=
      (((zBa (hε_pos k) (hg_L2.locallyIntegrable (by norm_num))).continuous.sub hg_cont).norm).pow 2
    have hsupp_mg:HasCompactSupport (fun x=>‖zAe (hε_pos k) g x-g x‖^2):=
      Qf (isCompact_closedBall 0 (R+1)) fun x hx=>by
        by_contra hnot; exact hx (by simp[hg_moll_zero_off x hnot])
    exact hcont_mg.integrable_of_hasCompactSupport hsupp_mg
  have h3_int:Integrable (fun x:E n=>‖f x-g x‖^2) volume:=(hf.sub hg_L2).norm.integrable_sq
  have hpt3:∀x:E n,
      ‖zAe (hε_pos k) f x-f x‖^2≤
        3*‖zAe (hε_pos k) (fun y=>f y-g y) x‖^2+
        3*‖zAe (hε_pos k) g x-g x‖^2+
        3*‖f x-g x‖^2:=by
    intro x
    have hdecomp:zAe (hε_pos k) f x-f x=
        zAe (hε_pos k) (fun y=>f y-g y) x+(zAe (hε_pos k) g x-g x)-(f x-g x):=by
      rw[zJe (hε_pos k) hf hg_L2 x]; ring
    rw[hdecomp]
    have htri:‖zAe (hε_pos k) (fun y=>f y-g y) x+(zAe (hε_pos k) g x-g x)-(f x-g x)‖≤
        ‖zAe (hε_pos k) (fun y=>f y-g y) x‖+‖zAe (hε_pos k) g x-g x‖+‖f x-g x‖:=by
      calc _≤ ‖zAe (hε_pos k) (fun y=>f y-g y) x+(zAe (hε_pos k) g x-g x)‖+‖f x-g x‖:=
              norm_sub_le _ _
        _≤ _:=by linarith[norm_add_le (zAe (hε_pos k) (fun y=>f y-g y) x) (zAe (hε_pos k) g x-g x)]
    have hsq:=pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith[sq_nonneg (‖zAe (hε_pos k) (fun y=>f y-g y) x‖-‖zAe (hε_pos k) g x-g x‖),
      sq_nonneg (‖zAe (hε_pos k) (fun y=>f y-g y) x‖-‖f x-g x‖),
      sq_nonneg (‖zAe (hε_pos k) g x-g x‖-‖f x-g x‖)]
  have htot_int:Integrable (fun x:E n=>‖zAe (hε_pos k) f x-f x‖^2) volume:=by
    have hdom:=((h1_int.const_mul 3).add (h2_int.const_mul 3)).add (h3_int.const_mul 3)
    have hmeas:AEStronglyMeasurable (fun x=>‖zAe (hε_pos k) f x-f x‖^2) volume:=
      ((((zBa (hε_pos k) (hf.locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable).sub
        hf.aestronglyMeasurable).norm).pow 2
    exact hdom.mono' hmeas (Eventually.of_forall fun x=>by
      rw[Real.norm_of_nonneg (sq_nonneg _)]; exact hpt3 x)
  have hle_int:(∫x:E n,‖zAe (hε_pos k) f x-f x‖^2)≤
      3*(∫x:E n,‖zAe (hε_pos k) (fun y=>f y-g y) x‖^2)+
      3*(∫x:E n,‖zAe (hε_pos k) g x-g x‖^2)+
      3*(∫x:E n,‖f x-g x‖^2):=by
    have h12_int:Integrable (fun x:E n=>3*‖zAe (hε_pos k) (fun y=>f y-g y) x‖^2+
        3*‖zAe (hε_pos k) g x-g x‖^2) volume:=
      (h1_int.const_mul 3).add (h2_int.const_mul 3)
    have hdom:Integrable (fun x:E n=>3*‖zAe (hε_pos k) (fun y=>f y-g y) x‖^2+
        3*‖zAe (hε_pos k) g x-g x‖^2+3*‖f x-g x‖^2) volume:=
      h12_int.add (h3_int.const_mul 3)
    have hmono:=integral_mono htot_int hdom hpt3
    rw[integral_add h12_int (h3_int.const_mul 3),integral_add (h1_int.const_mul 3) (h2_int.const_mul 3),
      integral_const_mul,integral_const_mul,integral_const_mul]at hmono
    exact hmono
  have hY_bound:(∫x:E n,‖zAe (hε_pos k) (fun y=>f y-g y) x‖^2)≤ δ/18:=
    le_trans hY.2 hg_sq
  have hnn:0≤ ∫x:E n,‖zAe (hε_pos k) f x-f x‖^2:=integral_nonneg fun _=>sq_nonneg _
  rw[Real.dist_eq,sub_zero,abs_of_nonneg hnn]
  linarith
lemma zFn {n:ℕ}{f g:E n→ ℂ}{z:E n}(j:Fin n)
 (hf:Qc ℝ f z)(hg:Qc ℝ g z) :
 zAb j (fun x=>f x+g x) z=zAb j f z+zAb j g z:=by
 simp only[zAb,fderiv_fun_add hf hg,add_apply]; ring
lemma zBf {n:ℕ}{f g:E n→ ℂ}{z:E n}(j:Fin n)
 (hf:Qc ℝ f z)(hg:Qc ℝ g z) :
 zAa j (fun x=>f x*g x) z=zAa j f z*g z+f z*zAa j g z:=by
 have hm:=hf.hasFDerivAt.fun_mul hg.hasFDerivAt
 have hfe:fderiv ℝ (fun x=>f x*g x) z (eVec j)=f z*fderiv ℝ g z (eVec j)+g z*fderiv ℝ f z (eVec j):=by
  simpa[smul_eq_mul] using congrArg (fun L=>L (eVec j)) hm.fderiv
 have hff:fderiv ℝ (fun x=>f x*g x) z (fVec j)=f z*fderiv ℝ g z (fVec j)+g z*fderiv ℝ f z (fVec j):=by
  simpa[smul_eq_mul] using congrArg (fun L=>L (fVec j)) hm.fderiv
 simp only[zAj,hfe,hff]; ring
lemma zEa {n:ℕ}{f g:E n→ ℂ}{z:E n}(j:Fin n)
 (hf:Qc ℝ f z)(hg:Qc ℝ g z) :
 zAb j (fun x=>f x*g x) z=zAb j f z*g z+f z*zAb j g z:=by
 have hm:=hf.hasFDerivAt.fun_mul hg.hasFDerivAt
 have hfe:fderiv ℝ (fun x=>f x*g x) z (eVec j)=f z*fderiv ℝ g z (eVec j)+g z*fderiv ℝ f z (eVec j):=by
  simpa[smul_eq_mul] using congrArg (fun L=>L (eVec j)) hm.fderiv
 have hff:fderiv ℝ (fun x=>f x*g x) z (fVec j)=f z*fderiv ℝ g z (fVec j)+g z*fderiv ℝ f z (fVec j):=by
  simpa[smul_eq_mul] using congrArg (fun L=>L (fVec j)) hm.fderiv
 simp only[zAb,hfe,hff]; ring
lemma zEx {n:ℕ}{φ:E n→ ℝ}{z:E n}(j:Fin n)(hφ:Qc ℝ φ z) :
 zAa j (fun x=>(Qa (φ x):ℂ)) z=
 (Qa (φ z):ℂ)*zAa j (fun x=>(φ x:ℂ)) z:=by
 have h1:HasFDerivAt (fun x=>Qa (φ x)) (Qa (φ z)•fderiv ℝ φ z) z:=
  hφ.hasFDerivAt.exp
 have h2:HasFDerivAt (fun x=>(Qa (φ x):ℂ)) (Complex.ofRealCLM.comp (Qa (φ z)•fderiv ℝ φ z)) z:=
  Complex.ofRealCLM.hasFDerivAt.comp z h1
 have h3:HasFDerivAt (fun x=>(φ x:ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ z)) z:=
  Complex.ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt
 have he:fderiv ℝ (fun x=>(Qa (φ x):ℂ)) z (eVec j)=
   (Qa (φ z):ℂ)*fderiv ℝ (fun x=>(φ x:ℂ)) z (eVec j):=by
  rw[h2.fderiv,h3.fderiv]; simp
 have hf:fderiv ℝ (fun x=>(Qa (φ x):ℂ)) z (fVec j)=
   (Qa (φ z):ℂ)*fderiv ℝ (fun x=>(φ x:ℂ)) z (fVec j):=by
  rw[h2.fderiv,h3.fderiv]; simp
 simp only[zAj,he,hf]; ring
lemma zHx {n:ℕ}{φ:E n→ ℝ}{z:E n}(j:Fin n)(hφ:Qc ℝ φ z) :
 zAb j (fun x=>(Qa (φ x):ℂ)) z=
 (Qa (φ z):ℂ)*zAb j (fun x=>(φ x:ℂ)) z:=by
 have h1:HasFDerivAt (fun x=>Qa (φ x)) (Qa (φ z)•fderiv ℝ φ z) z:=
  hφ.hasFDerivAt.exp
 have h2:HasFDerivAt (fun x=>(Qa (φ x):ℂ)) (Complex.ofRealCLM.comp (Qa (φ z)•fderiv ℝ φ z)) z:=
  Complex.ofRealCLM.hasFDerivAt.comp z h1
 have h3:HasFDerivAt (fun x=>(φ x:ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ z)) z:=
  Complex.ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt
 have he:fderiv ℝ (fun x=>(Qa (φ x):ℂ)) z (eVec j)=
   (Qa (φ z):ℂ)*fderiv ℝ (fun x=>(φ x:ℂ)) z (eVec j):=by
  rw[h2.fderiv,h3.fderiv]; simp
 have hf:fderiv ℝ (fun x=>(Qa (φ x):ℂ)) z (fVec j)=
   (Qa (φ z):ℂ)*fderiv ℝ (fun x=>(φ x:ℂ)) z (fVec j):=by
  rw[h2.fderiv,h3.fderiv]; simp
 simp only[zAb,he,hf]; ring
lemma zCj {n:ℕ}{φ:E n→ ℝ}{z:E n}(j:Fin n)(hφ:Qc ℝ φ z) :
 conj (zAa j (fun x=>(φ x:ℂ)) z)=zAb j (fun x=>(φ x:ℂ)) z:=by
 have hc:∀v:E n,conj (fderiv ℝ (fun x=>(φ x:ℂ)) z v)=fderiv ℝ (fun x=>(φ x:ℂ)) z v:=fun v=>by
  have h:=Complex.ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt
  change conj (fderiv ℝ (⇑Complex.ofRealCLM∘ φ) z v)=fderiv ℝ (⇑Complex.ofRealCLM∘ φ) z v
  rw[h.fderiv]; simp
 simp only[zAj,zAb,map_div₀,map_add,map_mul,Complex.conj_I,map_ofNat,hc]
 ring
lemma zEv {n:ℕ}{g:E n→ ℂ}{x t:E n}(j:Fin n)
 (hg:Qc ℝ g (x-t)) :
 zAa j (fun y=>g (x-y)) t= -(zAa j g (x-t)):=by
 have hsub:HasFDerivAt (fun y:E n=>x-y) (-ContinuousLinearMap.id ℝ (E n)) t:=by
  simpa using(hasFDerivAt_const (𝕜:=ℝ) x t).fun_sub (hasFDerivAt_id (𝕜:=ℝ) t)
 have hcomp:=hg.hasFDerivAt.comp t hsub
 have hev:∀v:E n,fderiv ℝ (fun y=>g (x-y)) t v= -(fderiv ℝ g (x-t) v):=fun v=>by
  change fderiv ℝ (g∘ fun y=>x-y) t v=_
  rw[hcomp.fderiv]; simp
 simp only[zAj,hev]; ring
def sgn {n:ℕ} (j:Fin n) (J:Finset (Fin n)):ℂ:=
 (-1:ℂ)^(J.filter (fun k=>k< j)).card
lemma zCi {n:ℕ}(j:Fin n)(J:Finset (Fin n)):conj (sgn j J)=sgn j J:=by
 simp[sgn]
noncomputable def zAn {n:ℕ} (φ:E n→ ℝ) (j:Fin n) (f:E n→ ℂ) (z:E n):ℂ:=
 zAb j f z-zAb j (fun x=>(φ x:ℂ)) z*f z
noncomputable def zAd {n:ℕ} (q:ℕ) (u:Form n):Form n:=
 fun L z=>if L.card=q+1 then ∑j∈L,sgn j L*zAa j (u (L.erase j)) z else 0
noncomputable def zAg {n:ℕ} (φ:E n→ ℝ) (q:ℕ) (u:Form n):Form n:=
 fun M z=>if M.card=q-1 then
  -(∑j∈Finset.univ.filter (fun j=>j ∉ M),sgn j (insert j M)*zAn φ j (u (insert j M)) z)
 else 0
noncomputable def zAq {n:ℕ} (u:Form n) (M:Finset (Fin n)) (z:E n):E n:=
 ∑j:Fin n,(if j ∉ M then sgn j (insert j M)*u (insert j M) z else 0)•eVec j
lemma zBg {n:ℕ}(u:Form n)(M:Finset (Fin n))(z:E n) :
 ‖zAq u M z‖^2=∑j∈Finset.univ.filter (fun j=>j ∉ M),‖u (insert j M) z‖^2:=by
 let c:Fin n→ ℂ:=fun j=>if j ∉ M then sgn j (insert j M)*u (insert j M) z else 0
 have hcoord:∀i:Fin n,(zAq u M z) i=c i:=by
  intro i
  simp only[zAq,eVec,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,PiLp.single_apply]
  rw[Finset.sum_eq_single i]
  ·simp[c]
  ·intro b _ hbi; simp[hbi.symm]
  ·intro hi; exact absurd (Finset.mem_univ i) hi
 rw[EuclideanSpace.norm_sq_eq]
 simp_rw[hcoord,c]
 have hite:∀j:Fin n,
   ‖if j ∉ M then sgn j (insert j M)*u (insert j M) z else 0‖^2=
    if j ∉ M then ‖u (insert j M) z‖^2 else 0:=by
  intro j
  by_cases hj:j ∉ M
  ·simp only[if_pos hj,norm_mul]
   have hs:‖sgn j (insert j M)‖=1:=by simp[sgn]
   rw[hs,one_mul]
  ·simp only[if_neg hj,norm_zero,zero_pow (by norm_num:2≠0)]
 simp_rw[hite]
 exact(Finset.sum_filter (fun j=>j ∉ M) (fun j=>‖u (insert j M) z‖^2)).symm
lemma zHk {n:ℕ}{q:ℕ}(hq:1≤ q)(u:Form n)(z:E n) :
 ∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=q-1),‖zAq u M z‖^2=
 (q:ℝ)*∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=q),‖u J z‖^2:=by
 simp_rw[zBg]
 have hbij:(∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=q-1),
    ∑j∈Finset.univ.filter (fun j=>j ∉ M),‖u (insert j M) z‖^2)=
   ∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=q),
    ∑j∈J,‖u J z‖^2:=by
  rw[Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_nbij (fun p=>⟨insert p.2 p.1,p.2⟩) ?_ ?_ ?_ ?_
  ·intro p hp
   simp only[Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and]at hp ⊢
   exact⟨by rw[Finset.card_insert_of_notMem hp.2,hp.1]; omega,Finset.mem_insert_self _ _⟩
  ·intro p1 hp1 p2 hp2 heq
   simp only[Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and]at hp1 hp2
   have h2:p1.2=p2.2:=by simpa using congrArg Sigma.snd heq
   have h1_ins:insert p1.2 p1.1=insert p2.2 p2.1:=by simpa using congrArg Sigma.fst heq
   have h1:p1.1=p2.1:=by
    have:=congrArg (fun S=>S.erase p1.2) h1_ins
    rw[Finset.erase_insert hp1.2,h2,Finset.erase_insert hp2.2]at this
    exact this
   exact Sigma.ext h1 (heq_of_eq h2)
  ·intro r hr
   simp only[Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and]at hr
   refine⟨⟨r.1.erase r.2,r.2⟩,?_,?_⟩
   ·simp only[Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and]
    exact⟨by rw[Finset.card_erase_of_mem hr.2,hr.1],Finset.notMem_erase _ _⟩
   ·exact Sigma.ext (Finset.insert_erase hr.2) (heq_of_eq rfl)
  ·intro _ _; rfl
 rw[hbij,Finset.mul_sum]
 refine Qd rfl fun J hJ=>?_
 have hcard:J.card=q:=(Finset.mem_filter.mp hJ).2
 simp[hcard]
def zBr {n:ℕ} (Ω:Set (E n)) (φ:E n→ ℝ) (q:ℕ) (u:Form n):Prop:=
 (∀J,MemLp (fun z=>u J z*(Qa (-φ z/2):ℂ)) 2 (volume.restrict Ω))∧
  ∀J,J.card≠q→ ∀ᵐz ∂volume.restrict Ω,u J z=0
def zBm {n:ℕ} (Ω:Set (E n)) (q:ℕ) (u w:Form n):Prop:=
 ∀J:Finset (Fin n),J.card=q+1→ ∀ϕ:E n→ ℂ,
  ContDiff ℝ ∞ ϕ→ HasCompactSupport ϕ→ tsupport ϕ⊆Ω→
  (∫z in Ω,w J z*ϕ z)=
   -(∑j∈J,sgn j J*∫z in Ω,u (J.erase j) z*zAa j ϕ z)
def zAr {n:ℕ} (Ω:Set (E n)) (φ1 φ2:E n→ ℝ) (r:ℕ) (u a:Form n):Prop:=
 ∀w:Form n,(∀M,ContDiff ℝ ∞ (w M))→ (∀M,HasCompactSupport (w M))→
  (∀M,tsupport (w M)⊆Ω)→ (∀M,M.card≠r-1→ w M=0)→
  (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
   ∫z in Ω,zAd (r-1) w J z*conj (u J z)*(Qa (-φ2 z):ℂ))=
  (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
   ∫z in Ω,w M z*conj (a M z)*(Qa (-φ1 z):ℂ))
lemma zAk {n:ℕ}{Ω K:Set (E n)}
 (hΩ:IsOpen Ω)(hK:IsCompact K)(hKΩ:K⊆Ω){F:E n→ ℝ}
 (hF:ContinuousOn F Ω)(hzero:∀z∈Ω,z ∉ K→ F z=0) :
 IntegrableOn F Ω (volume:Measure (E n)):=by
 have hF_ext:Continuous (fun z=>if z∈Ω then F z else 0):=by
  refine continuous_iff_continuousAt.mpr fun z=>?_
  by_cases hz:z∈Ω
  ·have heq:(fun x=>if x∈Ω then F x else 0)=ᶠ[𝓝 z] F:=by
    filter_upwards[hΩ.mem_nhds hz]with x hx; simp[hx]
   rw[continuousAt_congr heq]; exact hF.continuousAt (hΩ.mem_nhds hz)
  ·have hnot:z ∉ K:=fun hm=>hz (hKΩ hm)
   have heq:(fun x=>if x∈Ω then F x else 0)=ᶠ[𝓝 z] 0:=by
    filter_upwards[hK.isClosed.isOpen_compl.mem_nhds hnot]with x hx
    by_cases hxΩ:x∈Ω
    ·simp[hxΩ,hzero x hxΩ hx]
    ·simp[hxΩ]
   rw[continuousAt_congr heq]; exact continuousAt_const
 have hsupp:HasCompactSupport (fun z=>if z∈Ω then F z else 0):=
  Qf hK fun z hz=>by
   by_contra hnot; refine hz ?_
   by_cases hx:z∈Ω
   ·simp[hx,hzero z hx hnot]
   ·simp[hx]
 exact(hF_ext.integrable_of_hasCompactSupport hsupp).integrableOn.congr_fun
  (fun z hz=>by simp[hz]) hΩ.measurableSet
lemma zFr {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 {ψ φ:E n→ ℝ}(hψ:ContDiffOn ℝ ∞ ψ Ω)(hφ:ContDiffOn ℝ ∞ φ Ω)
 (hlevi_lb:∀z∈Ω,∀v:E n,
 (1+2*∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2)*‖v‖^2≤ levi φ z v/4)
 {r:ℕ}(hr:1≤ r)
 {u:Form n}(hu_smooth:∀J,ContDiff ℝ ∞ (u J))
 (hu_supp:∀J,HasCompactSupport (u J))(hu_tsupp:∀J,tsupport (u J)⊆Ω)
 (hBH :
 (∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=r+1),
 ∫z in Ω,‖zAd r u L z‖^2*Qa (-φ z))+
 (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
 ∫z in Ω,‖zAg φ r u M z‖^2*Qa (-φ z))=
 (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
 ∑j:Fin n,∫z in Ω,‖zAa j (u J) z‖^2*Qa (-φ z))+
 (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
 ∫z in Ω,(levi φ z (zAq u M z)/4)*Qa (-φ z))) :
 (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
 ∫z in Ω,‖u J z‖^2*Qa (-φ z))≤
 (∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=r+1),
 ∫z in Ω,‖zAd r u L z‖^2*Qa (-φ z))+
 2*(∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
 ∫z in Ω,‖zAg (fun z=>φ z-ψ z) r u M z‖^2*Qa (-φ z)):=by
 let φ2:E n→ ℝ:=fun z=>φ z-ψ z
 let K:Set (E n):=⋃ J:Finset (Fin n),tsupport (u J)
 have hK_cpt:IsCompact K:=isCompact_iUnion fun J=>hu_supp J
 have hK_sub:K⊆Ω:=iUnion_subset hu_tsupp
 have hcont_exp:ContinuousOn (fun z=>Qa (-φ z)) Ω:=
  Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg
 have hcont_delψ:∀j:Fin n,ContinuousOn (zAb j (fun w=>(ψ w:ℂ))) Ω:=fun j=>by
  have hψc:ContDiffOn ℝ 2 (fun w=>(ψ w:ℂ)) Ω:=
   Complex.ofRealCLM.contDiff.contDiffOn.comp (hψ.of_le (WithTop.coe_le_coe.mpr le_top)) (mapsTo_univ _ _)
  have hfd:=hψc.continuousOn_fderiv_of_isOpen hΩ (by decide)
  exact(((Qb ℝ ℂ (eVec j)).continuous.comp_continuousOn hfd).sub
   (continuousOn_const.mul ((Qb ℝ ℂ (fVec j)).continuous.comp_continuousOn hfd))).div_const 2
 have hcont_delφ:∀(f:E n→ ℝ),ContDiffOn ℝ ∞ f Ω→ ∀J j,ContinuousOn (zAn f j (u J)) Ω:=by
  intro f hf J j
  have hfd:ContinuousOn (fderiv ℝ (u J)) Ω:=((hu_smooth J).continuous_fderiv (by simp)).continuousOn
  have h1:ContinuousOn (zAb j (u J)) Ω:=
   (((Qb ℝ ℂ (eVec j)).continuous.comp_continuousOn hfd).sub
    (continuousOn_const.mul ((Qb ℝ ℂ (fVec j)).continuous.comp_continuousOn hfd))).div_const 2
  have hfc:ContDiffOn ℝ 2 (fun w=>(f w:ℂ)) Ω:=
   Complex.ofRealCLM.contDiff.contDiffOn.comp (hf.of_le (WithTop.coe_le_coe.mpr le_top)) (mapsTo_univ _ _)
  have hfd_f:=hfc.continuousOn_fderiv_of_isOpen hΩ (by decide)
  have h2:ContinuousOn (zAb j (fun w=>(f w:ℂ))) Ω:=
   (((Qb ℝ ℂ (eVec j)).continuous.comp_continuousOn hfd_f).sub
    (continuousOn_const.mul ((Qb ℝ ℂ (fVec j)).continuous.comp_continuousOn hfd_f))).div_const 2
  exact h1.sub (h2.mul (hu_smooth J).continuous.continuousOn)
 have hu_zero_off:∀J z,z ∉ K→ u J z=0:=fun J z hnot=>
  image_eq_zero_of_notMem_tsupport fun hm=>hnot (mem_iUnion.mpr ⟨J,hm⟩)
 have hdl_zero_off:∀(f:E n→ ℝ) J j z,z ∉ K→ zAn f j (u J) z=0:=by
  intro f J j z hnot
  have hnotJ:z ∉ tsupport (u J):=fun hm=>hnot (mem_iUnion.mpr ⟨J,hm⟩)
  have hzero:u J=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hnotJ
  have hfd:fderiv ℝ (u J) z=0:=by rw[hzero.fderiv_eq]; simp
  simp[zAn,zAb,hfd,hzero.self_of_nhds]
 have hM_bound:∀M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
   (∫z in Ω,‖zAg φ r u M z‖^2*Qa (-φ z))≤
   2*(∫z in Ω,‖zAg φ2 r u M z‖^2*Qa (-φ z))+
   (∫z in Ω,(2*∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2)*
    ‖zAq u M z‖^2*Qa (-φ z)):=by
  intro M hM
  have hcard:M.card=r-1:=(Finset.mem_filter.mp hM).2
  have hpt:∀z∈Ω,
    ‖zAg φ r u M z‖^2*Qa (-φ z)≤
    2*(‖zAg φ2 r u M z‖^2*Qa (-φ z))+
    (2*∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2)*
     ‖zAq u M z‖^2*Qa (-φ z):=by
   intro z hz
   have hφ_diff:Qc ℝ (fun w=>(φ w:ℂ)) z:=
    Complex.ofRealCLM.differentiableAt.comp z ((hφ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))
   have hψ_diff:Qc ℝ (fun w=>(ψ w:ℂ)) z:=
    Complex.ofRealCLM.differentiableAt.comp z ((hψ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))
   have hφ2_diff:Qc ℝ (fun w=>(φ2 w:ℂ)) z:=by
    have hrew:(fun w=>(φ2 w:ℂ))=fun w=>(φ w:ℂ)-(ψ w:ℂ):=by
     funext w; simp[φ2]
    rw[hrew]; exact hφ_diff.sub hψ_diff
   have hdel_split:∀j:Fin n,
     zAb j (fun w=>(φ w:ℂ)) z=
      zAb j (fun w=>(φ2 w:ℂ)) z+zAb j (fun w=>(ψ w:ℂ)) z:=fun j=>by
    have hrew:(fun w=>(φ w:ℂ))=fun w=>(φ2 w:ℂ)+(ψ w:ℂ):=by
     funext w; simp[φ2]
    rw[hrew,zFn j hφ2_diff hψ_diff]
   have hstar_split:zAg φ r u M z=
     zAg φ2 r u M z+
     ∑j∈Finset.univ.filter (fun j=>j ∉ M),
      sgn j (insert j M)*zAb j (fun w=>(ψ w:ℂ)) z*u (insert j M) z:=by
    simp only[zAg,hcard,↓reduceIte,zAn,hdel_split]
    rw[←sub_eq_iff_eq_add',sub_neg_eq_add,←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
    refine Qd rfl fun j _=>by ring
   set Bsum:ℂ:=∑j∈Finset.univ.filter (fun j=>j ∉ M),
    sgn j (insert j M)*zAb j (fun w=>(ψ w:ℂ)) z*u (insert j M) z
   have hnorm_ab:‖zAg φ r u M z‖^2≤
     2*‖zAg φ2 r u M z‖^2+2*‖Bsum‖^2:=by
    rw[hstar_split]
    have htri:=norm_add_le (zAg φ2 r u M z) Bsum
    have hsq:=pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith[sq_nonneg (‖zAg φ2 r u M z‖-‖Bsum‖)]
   have hB_le:‖Bsum‖^2≤
     (∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2)*‖zAq u M z‖^2:=by
    have h1:‖Bsum‖≤ ∑j∈Finset.univ.filter (fun j=>j ∉ M),
      ‖zAb j (fun w=>(ψ w:ℂ)) z‖*‖u (insert j M) z‖:=by
     calc ‖Bsum‖≤ ∑j∈Finset.univ.filter (fun j=>j ∉ M),
        ‖sgn j (insert j M)*zAb j (fun w=>(ψ w:ℂ)) z*u (insert j M) z‖:=
        norm_sum_le _ _
      _=_:=by
        refine Qd rfl fun j _=>?_
        have hs:‖sgn j (insert j M)‖=1:=by simp[sgn]
        rw[norm_mul,norm_mul,hs,one_mul]
    have h2:‖Bsum‖^2≤
      (∑j∈Finset.univ.filter (fun j=>j ∉ M),‖zAb j (fun w=>(ψ w:ℂ)) z‖^2)*
      (∑j∈Finset.univ.filter (fun j=>j ∉ M),‖u (insert j M) z‖^2):=
     le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    rw[←zBg]at h2
    have hsub:(∑j∈Finset.univ.filter (fun j=>j ∉ M),‖zAb j (fun w=>(ψ w:ℂ)) z‖^2)≤
      ∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2:=
     Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _=>sq_nonneg _
    exact le_trans h2 (mul_le_mul_of_nonneg_right hsub (sq_nonneg _))
   have hexp_nn:0≤ Qa (-φ z):=(Real.exp_pos _).le
   nlinarith
  have hintL:IntegrableOn (fun z=>‖zAg φ r u M z‖^2*Qa (-φ z)) Ω volume:=by
   refine zAk hΩ hK_cpt hK_sub ?_ ?_
   ·have hcs:ContinuousOn (zAg φ r u M) Ω:=by
     have:zAg φ r u M=fun z=>
       -(∑j∈Finset.univ.filter (fun j=>j ∉ M),sgn j (insert j M)*zAn φ j (u (insert j M)) z):=by
      funext z; simp[zAg,hcard]
     rw[this]
     exact(continuousOn_finsetSum _ fun j _=>continuousOn_const.mul (hcont_delφ φ hφ _ j)).neg
    exact(hcs.norm.pow 2).mul hcont_exp
   ·intro z _ hnot
    have h0:zAg φ r u M z=0:=by
     simp only[zAg,hcard,↓reduceIte,neg_eq_zero]
     exact Finset.sum_eq_zero fun j _=>by simp[hdl_zero_off φ _ j z hnot]
    simp[h0]
  have hintR1:IntegrableOn (fun z=>‖zAg φ2 r u M z‖^2*Qa (-φ z)) Ω volume:=by
   refine zAk hΩ hK_cpt hK_sub ?_ ?_
   ·have hcs:ContinuousOn (zAg φ2 r u M) Ω:=by
     have:zAg φ2 r u M=fun z=>
       -(∑j∈Finset.univ.filter (fun j=>j ∉ M),sgn j (insert j M)*zAn φ2 j (u (insert j M)) z):=by
      funext z; simp[zAg,hcard]
     rw[this]
     exact(continuousOn_finsetSum _ fun j _=>continuousOn_const.mul (hcont_delφ φ2 (hφ.sub hψ) _ j)).neg
    exact(hcs.norm.pow 2).mul hcont_exp
   ·intro z _ hnot
    have h0:zAg φ2 r u M z=0:=by
     simp only[zAg,hcard,↓reduceIte,neg_eq_zero]
     exact Finset.sum_eq_zero fun j _=>by simp[hdl_zero_off φ2 _ j z hnot]
    simp[h0]
  have hintR2:IntegrableOn (fun z=>(2*∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2)*
    ‖zAq u M z‖^2*Qa (-φ z)) Ω volume:=by
   refine zAk hΩ hK_cpt hK_sub ?_ ?_
   ·have hc1:ContinuousOn (fun z=>2*∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2) Ω:=
     continuousOn_const.mul (continuousOn_finsetSum _ fun j _=>(hcont_delψ j).norm.pow 2)
    have hc2:ContinuousOn (fun z=>‖zAq u M z‖^2) Ω:=by
     have:(fun z=>‖zAq u M z‖^2)=fun z=>∑j∈Finset.univ.filter (fun j=>j ∉ M),‖u (insert j M) z‖^2:=
      funext fun z=>zBg u M z
     rw[this]
     exact continuousOn_finsetSum _ fun j _=>((hu_smooth _).continuous.continuousOn.norm).pow 2
    exact(hc1.mul hc2).mul hcont_exp
   ·intro z _ hnot
    have h0:‖zAq u M z‖^2=0:=by
     rw[zBg]
     exact Finset.sum_eq_zero fun j _=>by simp[hu_zero_off _ z hnot]
    simp[h0]
  have hsum_R:IntegrableOn (fun z=>2*(‖zAg φ2 r u M z‖^2*Qa (-φ z))+
    (2*∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2)*‖zAq u M z‖^2*Qa (-φ z)) Ω volume:=
   (hintR1.const_mul 2).add hintR2
  calc ∫z in Ω,‖zAg φ r u M z‖^2*Qa (-φ z)
    ≤ ∫z in Ω,(2*(‖zAg φ2 r u M z‖^2*Qa (-φ z))+
      (2*∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2)*‖zAq u M z‖^2*Qa (-φ z)):=
     setIntegral_mono_on hintL hsum_R hΩ.measurableSet hpt
   _=2*(∫z in Ω,‖zAg φ2 r u M z‖^2*Qa (-φ z))+
     (∫z in Ω,(2*∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2)*‖zAq u M z‖^2*Qa (-φ z)):=by
     rw[integral_add (hintR1.const_mul 2) hintR2,integral_const_mul]
 have hM_levi:∀M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
   (∫z in Ω,‖zAq u M z‖^2*Qa (-φ z))+
   (∫z in Ω,(2*∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2)*‖zAq u M z‖^2*Qa (-φ z))≤
   ∫z in Ω,(levi φ z (zAq u M z)/4)*Qa (-φ z):=by
  intro M _
  have hint1:IntegrableOn (fun z=>‖zAq u M z‖^2*Qa (-φ z)) Ω volume:=by
   refine zAk hΩ hK_cpt hK_sub ?_ ?_
   ·simp_rw[zBg]
    exact(continuousOn_finsetSum _ fun j _=>((hu_smooth _).continuous.continuousOn.norm).pow 2).mul hcont_exp
   ·intro z _ hnot
    have h0:‖zAq u M z‖^2=0:=by
     rw[zBg]; exact Finset.sum_eq_zero fun j _=>by simp[hu_zero_off _ z hnot]
    simp[h0]
  have hint2:IntegrableOn (fun z=>(2*∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2)*
    ‖zAq u M z‖^2*Qa (-φ z)) Ω volume:=by
   refine zAk hΩ hK_cpt hK_sub ?_ ?_
   ·have hc1:ContinuousOn (fun z=>2*∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2) Ω:=
     continuousOn_const.mul (continuousOn_finsetSum _ fun j _=>(hcont_delψ j).norm.pow 2)
    have hc2:ContinuousOn (fun z=>‖zAq u M z‖^2) Ω:=by
     have:(fun z=>‖zAq u M z‖^2)=fun z=>∑j∈Finset.univ.filter (fun j=>j ∉ M),‖u (insert j M) z‖^2:=
      funext fun z=>zBg u M z
     rw[this]
     exact continuousOn_finsetSum _ fun j _=>((hu_smooth _).continuous.continuousOn.norm).pow 2
    exact(hc1.mul hc2).mul hcont_exp
   ·intro z _ hnot
    have h0:‖zAq u M z‖^2=0:=by
     rw[zBg]; exact Finset.sum_eq_zero fun j _=>by simp[hu_zero_off _ z hnot]
    simp[h0]
  have hint3:IntegrableOn (fun z=>(levi φ z (zAq u M z)/4)*Qa (-φ z)) Ω volume:=by
   refine zAk hΩ hK_cpt hK_sub ?_ ?_
   ·have hlv_cont:ContinuousOn (fun z=>levi φ z (zAq u M z)) Ω:=by
     have hH_cont:ContinuousOn (fderiv ℝ (fderiv ℝ φ)) Ω:=by
      have h1:ContDiffOn ℝ 2 (fderiv ℝ φ) Ω:=hφ.fderiv_of_isOpen hΩ (m:=2) (WithTop.coe_le_coe.mpr le_top)
      exact h1.continuousOn_fderiv_of_isOpen hΩ (by decide)
     have hvec_cont:Continuous (fun z=>zAq u M z):=
      continuous_finsetSum _ fun j _=>by
       by_cases hj:j ∉ M
       ·simp only[if_pos hj]
        exact(continuous_const.mul (hu_smooth _).continuous).smul continuous_const
       ·simp only[if_neg hj]; exact continuous_const
     have heq:EqOn (fun z=>levi φ z (zAq u M z))
       (fun z=>(fderiv ℝ (fderiv ℝ φ) z (zAq u M z)) (zAq u M z)+
        (fderiv ℝ (fderiv ℝ φ) z (Qg•zAq u M z)) (Qg•zAq u M z)) Ω:=by
      intro z hz
      have h2ev:∀v:E n,fderiv ℝ (fun w=>fderiv ℝ φ w v) z v=(fderiv ℝ (fderiv ℝ φ) z v) v:=fun v=>by
       have hfd:Qc ℝ (fderiv ℝ φ) z:=
        ((hφ.contDiffAt (hΩ.mem_nhds hz)).fderiv_right (m:=1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
       have hcomp:=(Qb ℝ ℝ v).hasFDerivAt.comp z hfd.hasFDerivAt
       change fderiv ℝ ((Qb ℝ ℝ v)∘ fderiv ℝ φ) z v=_
       rw[hcomp.fderiv]; rfl
      dsimp only
      rw[levi,h2ev,h2ev]
     have hc_eval:ContinuousOn (fun z=>(fderiv ℝ (fderiv ℝ φ) z (zAq u M z)) (zAq u M z)+
       (fderiv ℝ (fderiv ℝ φ) z (Qg•zAq u M z)) (Qg•zAq u M z)) Ω:=by
      have hclm:∀(g:E n→ E n),Continuous g→
        ContinuousOn (fun z=>(fderiv ℝ (fderiv ℝ φ) z (g z)) (g z)) Ω:=fun g hg=>by
       have h1:ContinuousOn (fun z=>fderiv ℝ (fderiv ℝ φ) z (g z)) Ω:=
        isBoundedBilinearMap_apply.continuous.comp_continuousOn (hH_cont.prodMk hg.continuousOn)
       exact isBoundedBilinearMap_apply.continuous.comp_continuousOn (h1.prodMk hg.continuousOn)
      exact(hclm _ hvec_cont).add (hclm _ (hvec_cont.const_smul Qg))
     exact hc_eval.congr heq
    exact(hlv_cont.div_const 4).mul hcont_exp
   ·intro z _ hnot
    have h0:zAq u M z=0:=by
     dsimp only[zAq]
     refine Finset.sum_eq_zero fun j _=>?_
     by_cases hj:j ∉ M
     ·simp[hj,hu_zero_off _ z hnot]
     ·simp[hj]
    have hl0:levi φ z 0=0:=by simp[levi]
    simp[h0,hl0]
  rw[←integral_add hint1 hint2]
  refine setIntegral_mono_on (hint1.add hint2) hint3 hΩ.measurableSet fun z hz=>?_
  have hlb:=hlevi_lb z hz (zAq u M z)
  have hexp_nn:0≤ Qa (-φ z):=(Real.exp_pos _).le
  have h1:=mul_le_mul_of_nonneg_right hlb hexp_nn
  linarith
 have hsum_dbar_nn:0≤ ∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
   ∑j:Fin n,∫z in Ω,‖zAa j (u J) z‖^2*Qa (-φ z):=
  Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>
   setIntegral_nonneg hΩ.measurableSet fun _ _=>mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
 have hsum_M_bound:=Finset.sum_le_sum hM_bound
 rw[Finset.sum_add_distrib,←Finset.mul_sum]at hsum_M_bound
 have hsum_M_levi:=Finset.sum_le_sum hM_levi
 rw[Finset.sum_add_distrib]at hsum_M_levi
 have hsum_norm_eq :
   (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
    ∫z in Ω,‖zAq u M z‖^2*Qa (-φ z))=
   (r:ℝ)*∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
    ∫z in Ω,‖u J z‖^2*Qa (-φ z):=by
  have hint_J:∀J:Finset (Fin n),IntegrableOn (fun z=>‖u J z‖^2*Qa (-φ z)) Ω volume:=fun J=>
   zAk hΩ hK_cpt hK_sub
    (((hu_smooth J).continuous.continuousOn.norm.pow 2).mul hcont_exp)
    fun z _ hnot=>by simp[hu_zero_off J z hnot]
  have hint_M:∀M:Finset (Fin n),IntegrableOn (fun z=>‖zAq u M z‖^2*Qa (-φ z)) Ω volume:=fun M=>
   zAk hΩ hK_cpt hK_sub
    (by
     simp_rw[zBg]
     exact(continuousOn_finsetSum _ fun j _=>((hu_smooth _).continuous.continuousOn.norm).pow 2).mul hcont_exp)
    fun z _ hnot=>by
     have h0:‖zAq u M z‖^2=0:=by
      rw[zBg]; exact Finset.sum_eq_zero fun j _=>by simp[hu_zero_off _ z hnot]
     simp[h0]
  rw[←integral_finsetSum _ fun M _=>hint_M M,←integral_finsetSum _ fun J _=>hint_J J,←integral_const_mul]
  refine setIntegral_congr_fun hΩ.measurableSet fun z _=>?_
  rw[←Finset.sum_mul,zHk hr u z,←Finset.sum_mul]
  ring
 have hsum_J_nn:0≤ ∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
   ∫z in Ω,‖u J z‖^2*Qa (-φ z):=
  Finset.sum_nonneg fun _ _=>setIntegral_nonneg hΩ.measurableSet fun _ _=>
   mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
 have hr1:(1:ℝ)≤ (r:ℝ):=by exact_mod_cast hr
 have h1r:(∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
   ∫z in Ω,‖u J z‖^2*Qa (-φ z))≤
   (r:ℝ)*∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
    ∫z in Ω,‖u J z‖^2*Qa (-φ z):=
  le_mul_of_one_le_left hsum_J_nn hr1
 linarith
lemma zFu {n:ℕ}{Ω K:Set (E n)}
 (hΩ:IsOpen Ω)(hK:IsCompact K)(hKΩ:K⊆Ω) :
 ∃δ:ℝ,0< δ∧∀z∈K,∀y:E n,‖y‖≤ 2*δ→ z+y∈Ω:=by
 rcases K.eq_empty_or_nonempty with rfl | hKne
 ·exact⟨1,one_pos,fun _ h=>absurd h (notMem_empty _)⟩
 rcases Ωᶜ.eq_empty_or_nonempty with hOc | hOc_ne
 ·refine⟨1,one_pos,fun z _ y _=>?_⟩
  by_contra hnot; exact(Set.eq_empty_iff_forall_notMem.mp hOc) (z+y) hnot
 have hpos:∀z∈K,0< Metric.infDist z Ωᶜ:=fun z hz=>
  (hΩ.isClosed_compl.notMem_iff_infDist_pos hOc_ne).mp fun h=>h (hKΩ hz)
 obtain⟨z0,hz0K,hmin⟩:=hK.exists_isMinOn hKne (Metric.continuous_infDist_pt Ωᶜ).continuousOn
 have hd_pos:0< Metric.infDist z0 Ωᶜ:=hpos z0 hz0K
 refine⟨Metric.infDist z0 Ωᶜ/3,by positivity,fun z hz y hy=>?_⟩
 by_contra hnot
 have hle:Metric.infDist z Ωᶜ≤ dist z (z+y):=Metric.infDist_le_dist_of_mem hnot
 have hdist:dist z (z+y)=‖y‖:=by rw[dist_eq_norm,sub_add_cancel_left,norm_neg]
 have hz_ge:Metric.infDist z0 Ωᶜ≤ Metric.infDist z Ωᶜ:=hmin hz
 linarith
lemma zAz {n:ℕ}{ε:ℝ}(hε:0< ε){K:Set (E n)}
 {f:E n→ ℂ}(hzero:∀z,z ∉ K→ f z=0){x:E n}
 (hx:x ∉ (K+Metric.closedBall (0:E n) ε)) :
 zAe hε f x=0:=by
 rw[zDf]
 refine integral_eq_zero_of_ae (Eventually.of_forall fun t=>?_)
 by_cases htK:t∈K
 ·have hgt:ε< ‖x-t‖:=by
   by_contra hle
   push Not at hle
   exact hx (Set.add_mem_add htK (by simpa[Metric.mem_closedBall,dist_zero_right] using hle:x-t∈Metric.closedBall (0:E n) ε) |>
    fun h=>by rwa [add_sub_cancel]at h)
  simp[zBc hε hgt]
 ·simp[hzero t htK]
lemma zHs {n:ℕ}{Ω K:Set (E n)}(hΩ:IsOpen Ω)
 (hK:IsCompact K){δ:ℝ}(hδ:0< δ)
 (hδ_sub:∀z∈K,∀y:E n,‖y‖≤ 2*δ→ z+y∈Ω)
 {ε:ℝ}(hε:0< ε)(hεδ:ε≤ δ){r:ℕ}{v h:Form n}
 (hv_L2:∀J,MemLp (v J) 2 (volume:Measure (E n)))
 (hv_zero:∀J z,z ∉ K→ v J z=0)
 (_hh_L2:∀L,MemLp (h L) 2 (volume:Measure (E n)))
 (hh_zero:∀L z,z ∉ K→ h L z=0)
 (hdbar:zBm Ω r v h)
 {L:Finset (Fin n)}(hL:L.card=r+1)(x:E n) :
 zAd r (fun J=>zAe hε (v J)) L x=zAe hε (h L) x:=by
 let K1:Set (E n):=K+Metric.closedBall (0:E n) ε
 have hK1_cpt:IsCompact K1:=hK.add (isCompact_closedBall 0 ε)
 have hK_sub:K⊆Ω:=fun z hz=>by simpa using hδ_sub z hz 0 (by simp; linarith)
 by_cases hx:x∈K1
 ·rcases hx with ⟨k0,hk0K,y0,hy0,rfl⟩
  simp only[Metric.mem_closedBall,dist_zero_right]at hy0
  let ϕ:E n→ ℂ:=fun t=>(zAf hε (k0+y0-t):ℂ)
  have hϕ_sm:ContDiff ℝ ∞ ϕ:=
   Complex.ofRealCLM.contDiff.comp ((zAm hε).comp (contDiff_const.sub contDiff_id))
  have hϕ_tsupp:tsupport ϕ⊆Metric.closedBall (k0+y0) ε:=by
   refine closure_minimal (fun t ht=>?_) Metric.isClosed_closedBall
   simp only[Metric.mem_closedBall,dist_eq_norm]
   by_contra hgt; push Not at hgt
   have hgt':ε< ‖k0+y0-t‖:=by rwa [norm_sub_rev]at hgt
   exact ht (by simp[ϕ,zBc hε hgt'])
  have hϕ_supp:HasCompactSupport ϕ:=
   Qf (isCompact_closedBall _ ε)
    (subset_trans (subset_tsupport _) hϕ_tsupp)
  have hϕ_Ω:tsupport ϕ⊆Ω:=fun t ht=>by
   have hmem:=hϕ_tsupp ht
   simp only[Metric.mem_closedBall,dist_eq_norm]at hmem
   have hnorm:‖y0+(t-(k0+y0))‖≤ 2*δ:=by
    calc ‖y0+(t-(k0+y0))‖≤ ‖y0‖+‖t-(k0+y0)‖:=norm_add_le _ _
     _≤ ε+ε:=add_le_add hy0 hmem
     _≤ 2*δ:=by linarith
   have heq:k0+(y0+(t-(k0+y0)))=t:=by abel
   rw[←heq]
   exact hδ_sub k0 hk0K _ hnorm
  have hdist:=hdbar L hL ϕ hϕ_sm hϕ_supp hϕ_Ω
  have hint_eq:∀{F:E n→ ℂ} (hF:∀z,z ∉ K→ F z=0) (G:E n→ ℂ),
    (∫z in Ω,F z*G z)=∫z:E n,F z*G z:=by
   intro F hF G
   rw[←integral_indicator hΩ.measurableSet]
   refine integral_congr_ae (Eventually.of_forall fun z=>?_)
   by_cases hz:z∈Ω
   ·simp[Set.indicator_of_mem hz]
   ·have hnotK:z ∉ K:=fun hm=>hz (hK_sub hm)
    simp[Set.indicator_of_notMem hz,hF z hnotK]
  have hLHS:zAe hε (h L) (k0+y0)=∫z in Ω,h L z*ϕ z:=by
   rw[zDf,hint_eq (hh_zero L)]
   refine integral_congr_ae (Eventually.of_forall fun t=>by simp[ϕ,mul_comm])
  rw[hLHS,hdist]
  simp only[zAd,hL,↓reduceIte,←Finset.sum_neg_distrib]
  refine Qd rfl fun j _=>?_
  rw[zFd hε ((hv_L2 _).locallyIntegrable (by norm_num)),hint_eq (hv_zero _)]
  have hneg:∀t:E n,v (L.erase j) t*zAa j ϕ t=
    -(zAa j (fun y=>(zAf hε y:ℂ)) (k0+y0-t)*v (L.erase j) t):=fun t=>by
   have hd:Qc ℝ (fun y=>(zAf hε y:ℂ)) (k0+y0-t):=
    Complex.ofRealCLM.differentiableAt.comp _ ((zAm hε).differentiable (by simp) _)
   rw[show zAa j ϕ t= -(zAa j (fun y=>(zAf hε y:ℂ)) (k0+y0-t)) from
    zEv j hd]
   ring
  simp_rw[hneg,integral_neg]
  ring
 ·
  have hRHS0:zAe hε (h L) x=0:=zAz hε (hh_zero L) hx
  have hLHS0:zAd r (fun J=>zAe hε (v J)) L x=0:=by
   simp only[zAd,hL,↓reduceIte]
   refine Finset.sum_eq_zero fun j _=>?_
   have hev:zAe hε (v (L.erase j))=ᶠ[𝓝 x] 0:=by
    filter_upwards[hK1_cpt.isClosed.isOpen_compl.mem_nhds hx]with y hy
    exact zAz hε (hv_zero _) hy
   have hfd:fderiv ℝ (zAe hε (v (L.erase j))) x=0:=by rw[hev.fderiv_eq]; simp
   simp[zAj,hfd]
  rw[hLHS0,hRHS0]
lemma zEr {n:ℕ}{Ω K:Set (E n)}(hΩ:IsOpen Ω)
 (hK:IsCompact K){δ:ℝ}(hδ:0< δ)
 (hδ_sub:∀z∈K,∀y:E n,‖y‖≤ 2*δ→ z+y∈Ω)
 {ε:ℝ}(hε:0< ε)(hεδ:ε≤ δ){r:ℕ}(hr:1≤ r){v b:Form n}
 (hv_L2:∀J,MemLp (v J) 2 (volume:Measure (E n)))
 (hv_zero:∀J z,z ∉ K→ v J z=0)
 (hb_zero:∀M z,z ∉ K→ b M z=0)
 (hadj:zAr Ω (fun _=>0) (fun _=>0) r v b)
 {M:Finset (Fin n)}(hM:M.card=r-1)(x:E n) :
 zAg (fun _=>0) r (fun J=>zAe hε (v J)) M x=zAe hε (b M) x:=by
 let K1:Set (E n):=K+Metric.closedBall (0:E n) ε
 have hK1_cpt:IsCompact K1:=hK.add (isCompact_closedBall 0 ε)
 have hK_sub:K⊆Ω:=fun z hz=>by simpa using hδ_sub z hz 0 (by simp; linarith)
 by_cases hx:x∈K1
 ·rcases hx with ⟨k0,hk0K,y0,hy0,rfl⟩
  simp only[Metric.mem_closedBall,dist_zero_right]at hy0
  let ϕ:E n→ ℂ:=fun t=>(zAf hε (k0+y0-t):ℂ)
  have hϕ_sm:ContDiff ℝ ∞ ϕ:=
   Complex.ofRealCLM.contDiff.comp ((zAm hε).comp (contDiff_const.sub contDiff_id))
  have hϕ_tsupp:tsupport ϕ⊆Metric.closedBall (k0+y0) ε:=by
   refine closure_minimal (fun t ht=>?_) Metric.isClosed_closedBall
   simp only[Metric.mem_closedBall,dist_eq_norm]
   by_contra hgt; push Not at hgt
   have hgt':ε< ‖k0+y0-t‖:=by rwa [norm_sub_rev]at hgt
   exact ht (by simp[ϕ,zBc hε hgt'])
  have hϕ_supp:HasCompactSupport ϕ:=
   Qf (isCompact_closedBall _ ε)
    (subset_trans (subset_tsupport _) hϕ_tsupp)
  have hϕ_Ω:tsupport ϕ⊆Ω:=fun t ht=>by
   have hmem:=hϕ_tsupp ht
   simp only[Metric.mem_closedBall,dist_eq_norm]at hmem
   have hnorm:‖y0+(t-(k0+y0))‖≤ 2*δ:=by
    calc ‖y0+(t-(k0+y0))‖≤ ‖y0‖+‖t-(k0+y0)‖:=norm_add_le _ _
     _≤ ε+ε:=add_le_add hy0 hmem
     _≤ 2*δ:=by linarith
   have heq:k0+(y0+(t-(k0+y0)))=t:=by abel
   rw[←heq]; exact hδ_sub k0 hk0K _ hnorm
  let w:Form n:=fun M'=>if M'=M then ϕ else 0
  have hw_sm:∀M',ContDiff ℝ ∞ (w M'):=fun M'=>by
   by_cases h:M'=M
   ·simp only[w,if_pos h]; exact hϕ_sm
   ·simp only[w,if_neg h]; exact contDiff_const
  have hw_supp:∀M',HasCompactSupport (w M'):=fun M'=>by
   by_cases h:M'=M
   ·simp[w,h,hϕ_supp]
   ·simp[w,h,HasCompactSupport.zero]
  have hw_tsupp:∀M',tsupport (w M')⊆Ω:=fun M'=>by
   by_cases h:M'=M
   ·simp[w,h,hϕ_Ω]
   ·simp[w,h,tsupport_zero]
  have hw_deg:∀M',M'.card≠r-1→ w M'=0:=fun M' hne=>by
   have:M' ≠M:=fun h=>hne (h ▸ hM)
   simp[w,this]
  have hrel:=hadj w hw_sm hw_supp hw_tsupp hw_deg
  have hRHS_rel :
    (∑M'∈Finset.univ.filter (fun M':Finset (Fin n)=>M'.card=r-1),
     ∫z in Ω,w M' z*conj (b M' z)*(Qa (-(0:ℝ)):ℂ))=
    conj (zAe hε (b M) (k0+y0)):=by
   rw[Finset.sum_eq_single M]
   ·simp only[w,↓reduceIte,neg_zero,Real.exp_zero,Complex.ofReal_one,mul_one]
    rw[zDf,←integral_conj,←integral_indicator hΩ.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun t=>?_)
    by_cases htΩ:t∈Ω
    ·simp only[Set.indicator_of_mem htΩ,ϕ,map_mul,Complex.conj_ofReal]
    ·have hnotK:t ∉ K:=fun hm=>htΩ (hK_sub hm)
     simp[Set.indicator_of_notMem htΩ,hb_zero M t hnotK]
   ·intro M' _ hne; simp[w,hne]
   ·intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ M,hM⟩) hnot
  have hdb_w:∀J:Finset (Fin n),J.card=r→ ∀t:E n,
    zAd (r-1) w J t=
     if h:M⊆J then
      ∑j∈Finset.univ.filter (fun j=>j ∉ M∧J=insert j M),sgn j J*zAa j ϕ t
     else 0:=by
   intro J hJ t
   have hcard':J.card=r-1+1:=by omega
   simp only[zAd,hcard',↓reduceIte]
   by_cases hsub:M⊆J
   ·rw[dif_pos hsub]
    have honly:∀j∈J,
      sgn j J*zAa j (w (J.erase j)) t=
       if j ∉ M∧J=insert j M then sgn j J*zAa j ϕ t else 0:=by
     intro j hjJ
     by_cases heq:J.erase j=M
     ·have hjM:j ∉ M:=heq ▸ Finset.notMem_erase j J
      have hJins:J=insert j M:=by rw[←heq,Finset.insert_erase hjJ]
      simp[w,hjM,hJins]
     ·have hnot:¬(j ∉ M∧J=insert j M):=fun ⟨hjM,hJins⟩=>
       heq (by rw[hJins,Finset.erase_insert hjM])
      have h0:zAa j (0:E n→ ℂ) t=0:=by simp[zAj]
      simp[w,heq,hnot,h0]
    rw[Qd rfl honly,←Finset.sum_filter]
    refine Qd ?_ fun _ _=>rfl
    ext j; simp only[Finset.mem_filter,Finset.mem_univ,true_and]
    exact⟨fun ⟨_,h⟩=>h,fun ⟨hjM,hJins⟩=>⟨by rw[hJins]; exact Finset.mem_insert_self j M,hjM,hJins⟩⟩
   ·rw[dif_neg hsub]
    refine Finset.sum_eq_zero fun j _=>?_
    have hne:J.erase j≠M:=fun heq=>hsub (heq ▸ Finset.erase_subset j J)
    have h0:zAa j (0:E n→ ℂ) t=0:=by simp[zAj]
    simp[w,hne,h0]
  have hLHS_rel :
    (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
     ∫z in Ω,zAd (r-1) w J z*conj (v J z)*(Qa (-(0:ℝ)):ℂ))=
    ∑j∈Finset.univ.filter (fun j=>j ∉ M),
     ∫z in Ω,sgn j (insert j M)*zAa j ϕ z*conj (v (insert j M) z):=by
   simp only[neg_zero,Real.exp_zero,Complex.ofReal_one,mul_one]
   have hterm_eq:∀J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
     (∫z in Ω,zAd (r-1) w J z*conj (v J z))=
     if ∃j,j ∉ M∧J=insert j M then
      ∫z in Ω,zAd (r-1) w J z*conj (v J z)
     else 0:=by
    intro J hJ
    have hcard:J.card=r:=(Finset.mem_filter.mp hJ).2
    by_cases hex:∃j,j ∉ M∧J=insert j M
    ·simp[hex]
    ·simp only[if_neg hex]
     refine integral_eq_zero_of_ae (Eventually.of_forall fun z=>?_)
     dsimp only
     rw[hdb_w J hcard z]
     split_ifs with hsub
     ·have hemp:Finset.univ.filter (fun j=>j ∉ M∧J=insert j M)= ∅:=by
       rw[Finset.filter_eq_empty_iff]; intro j _; exact fun h=>hex ⟨j,h⟩
      simp[hemp]
     ·simp
   rw[Qd rfl hterm_eq,←Finset.sum_filter]
   symm
   refine Finset.sum_nbij (fun j=>insert j M) ?_ ?_ ?_ ?_
   ·intro j hj
    have hjM:j ∉ M:=(Finset.mem_filter.mp hj).2
    simp only[Finset.mem_filter,Finset.mem_univ,true_and]
    exact⟨by rw[Finset.card_insert_of_notMem hjM,hM]; omega,⟨j,hjM,rfl⟩⟩
   ·intro j1 hj1 j2 hj2 heq
    simp only[Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]at hj1 hj2
    have heq':insert j1 M=insert j2 M:=heq
    have hmem:j1∈insert j2 M:=heq' ▸ Finset.mem_insert_self j1 M
    rcases Finset.mem_insert.mp hmem with rfl | hm
    ·rfl
    ·exact absurd hm hj1
   ·intro J hJ
    simp only[Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]at hJ
    rcases hJ.2 with ⟨j,hjM,rfl⟩
    exact⟨j,by simp[hjM],rfl⟩
   ·intro j hj
    have hjM:j ∉ M:=(Finset.mem_filter.mp hj).2
    refine setIntegral_congr_fun hΩ.measurableSet fun z _=>?_
    have hcard':(insert j M).card=r-1+1:=by rw[Finset.card_insert_of_notMem hjM,hM]
    simp only[zAd,hcard',↓reduceIte]
    rw[Finset.sum_eq_single j]
    ·simp[w,Finset.erase_insert hjM]
    ·intro i hi hne
     have hneM:(insert j M).erase i≠M:=fun heq=>
      hjM (heq ▸ Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_insert_self j M⟩)
     have h0:zAa i (0:E n→ ℂ) z=0:=by simp[zAj]
     simp[w,hneM,h0]
    ·intro hnot; exact absurd (Finset.mem_insert_self j M) hnot
  rw[hLHS_rel,hRHS_rel]at hrel
  have hconj:=congrArg (starRingEnd ℂ) hrel
  rw[starRingEnd_self_apply,map_sum]at hconj
  rw[←hconj]
  simp only[zAg,hM,↓reduceIte,←Finset.sum_neg_distrib]
  refine Qd rfl fun j _=>?_
  have hdelta0:zAn (fun _=>0) j (zAe hε (v (insert j M))) (k0+y0)=
    zAb j (zAe hε (v (insert j M))) (k0+y0):=by
   have h0:zAb j (fun _:E n=>((0:ℝ):ℂ)) (k0+y0)=0:=by simp[zAb]
   change zAb j (zAe hε (v (insert j M))) (k0+y0) -
    zAb j (fun _:E n=>((0:ℝ):ℂ)) (k0+y0)*zAe hε (v (insert j M)) (k0+y0)=_
   rw[h0,zero_mul,sub_zero]
  rw[hdelta0,zJg hε ((hv_L2 _).locallyIntegrable (by norm_num)),
   ←integral_conj,←integral_const_mul,←integral_neg,←integral_indicator hΩ.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun t=>?_)
  by_cases htΩ:t∈Ω
  ·simp only[Set.indicator_of_mem htΩ,map_mul,zCi,starRingEnd_self_apply]
   have hd_r:Qc ℝ (zAf hε) (k0+y0-t):=
    (zAm hε).differentiable (by simp) _
   have hd_c:Qc ℝ (fun y=>(zAf hε y:ℂ)) (k0+y0-t):=
    Complex.ofRealCLM.differentiableAt.comp _ hd_r
   have hsub:=zEv (x:=k0+y0) (t:=t) j hd_c
   have hcd:=zCj j hd_r
   change -(sgn j (insert j M)*(zAb j (fun y=>(zAf hε y:ℂ)) (k0+y0-t)*v (insert j M) t))=
    sgn j (insert j M)*conj (zAa j ϕ t)*v (insert j M) t
   rw[show zAa j ϕ t= -(zAa j (fun y=>(zAf hε y:ℂ)) (k0+y0-t)) from hsub,
    map_neg,hcd]
   ring
  ·have hnotK:t ∉ K:=fun hm=>htΩ (hK_sub hm)
   simp[Set.indicator_of_notMem htΩ,hv_zero _ t hnotK]
 ·
  have hRHS0:zAe hε (b M) x=0:=zAz hε (hb_zero M) hx
  have hLHS0:zAg (fun _=>0) r (fun J=>zAe hε (v J)) M x=0:=by
   simp only[zAg,hM,↓reduceIte,neg_eq_zero]
   refine Finset.sum_eq_zero fun j _=>?_
   have hev:zAe hε (v (insert j M))=ᶠ[𝓝 x] 0:=by
    filter_upwards[hK1_cpt.isClosed.isOpen_compl.mem_nhds hx]with y hy
    exact zAz hε (hv_zero _) hy
   have hfd:fderiv ℝ (zAe hε (v (insert j M))) x=0:=by rw[hev.fderiv_eq]; simp
   simp[zAn,zAb,hfd,hev.self_of_nhds]
  rw[hLHS0,hRHS0]
lemma zCf {n : ℕ} {Ω K1 : Set (E n)}
    (hΩ : IsOpen Ω) (hK1 : IsCompact K1) (hK1Ω : K1 ⊆ Ω)
    {w : E n → ℝ} (hw_cont : ContinuousOn w Ω) (hw_nn : ∀ z ∈ Ω, 0 ≤ w z)
    {F_seq : ℕ → E n → ℂ} {F : E n → ℂ}
    (hF_L2 : MemLp F 2 (volume : Measure (E n)))
    (hFk_L2 : ∀ k, MemLp (F_seq k) 2 (volume : Measure (E n)))
    (hF_zero : ∀ z, z ∉ K1 → F z = 0)
    (hFk_zero : ∀ k z, z ∉ K1 → F_seq k z = 0)
    (hlim : Tendsto (fun k => ∫ z : E n, ‖F_seq k z - F z‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z in Ω, ‖F_seq k z‖ ^ 2 * w z) atTop
      (𝓝 (∫ z in Ω, ‖F z‖ ^ 2 * w z)) := by
  obtain ⟨C, hC_nn, hC_le⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K1, w z ≤ C := by
    rcases K1.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, fun _ h => absurd h (notMem_empty _)⟩
    · obtain ⟨z0, _, hmax⟩ := hK1.exists_isMaxOn hne (hw_cont.mono hK1Ω)
      exact ⟨max 0 (w z0), le_max_left _ _, fun z hz => le_trans (hmax hz) (le_max_right _ _)⟩
  have hw_meas : AEStronglyMeasurable w (volume.restrict Ω) := hw_cont.aestronglyMeasurable hΩ.measurableSet
  have hint_w : ∀ {G : E n → ℂ}, MemLp G 2 (volume : Measure (E n)) → (∀ z, z ∉ K1 → G z = 0) →
      IntegrableOn (fun z => ‖G z‖ ^ 2 * w z) Ω (volume : Measure (E n)) := by
    intro G hG hG0
    refine (hG.norm.integrable_sq.integrableOn.const_mul C).mono'
      ((hG.norm.integrable_sq.integrableOn.aestronglyMeasurable).mul hw_meas) ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn z hz))]
    by_cases hzK : z ∈ K1
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hC_le z hzK) (sq_nonneg _)
    · simp [hG0 z hzK]
  have hF_wint := hint_w hF_L2 hF_zero
  have hbound : ∀ k : ℕ,
      |(∫ z in Ω, ‖F_seq k z‖ ^ 2 * w z) - (∫ z in Ω, ‖F z‖ ^ 2 * w z)| ≤
        C * ((∫ z : E n, ‖F_seq k z - F z‖ ^ 2) +
          2 * Real.sqrt (∫ z : E n, ‖F_seq k z - F z‖ ^ 2) * Real.sqrt (∫ z : E n, ‖F z‖ ^ 2)) := by
    intro k
    have hFk_wint := hint_w (hFk_L2 k) (hFk_zero k)
    have hdiff_L2 : MemLp (fun z => F_seq k z - F z) 2 (volume : Measure (E n)) := (hFk_L2 k).sub hF_L2
    have hprod_int : Integrable (fun z : E n => ‖F_seq k z - F z‖ * ‖F z‖) (volume : Measure (E n)) :=
      hdiff_L2.norm.integrable_mul hF_L2.norm
    have hcs : ∫ z : E n, ‖F_seq k z - F z‖ * ‖F z‖ ≤
        Real.sqrt (∫ z : E n, ‖F_seq k z - F z‖ ^ 2) * Real.sqrt (∫ z : E n, ‖F z‖ ^ 2) := by
      have hquad : ∀ s : ℝ,
          0 ≤ s ^ 2 * (∫ z : E n, ‖F_seq k z - F z‖ ^ 2) -
              2 * s * (∫ z : E n, ‖F_seq k z - F z‖ * ‖F z‖) +
              (∫ z : E n, ‖F z‖ ^ 2) := by
        intro s
        have hnn : 0 ≤ ∫ z : E n, (s * ‖F_seq k z - F z‖ - ‖F z‖) ^ 2 := integral_nonneg fun _ => sq_nonneg _
        have hcomb : (fun z : E n => (s * ‖F_seq k z - F z‖ - ‖F z‖) ^ 2) =
            fun z => s ^ 2 * ‖F_seq k z - F z‖ ^ 2 - 2 * s * (‖F_seq k z - F z‖ * ‖F z‖) + ‖F z‖ ^ 2 := by
          funext z; ring
        have h12 : Integrable (fun z : E n => s ^ 2 * ‖F_seq k z - F z‖ ^ 2 -
            2 * s * (‖F_seq k z - F z‖ * ‖F z‖)) volume :=
          (hdiff_L2.norm.integrable_sq.const_mul (s ^ 2)).sub (hprod_int.const_mul (2 * s))
        rw [hcomb, integral_add h12 hF_L2.norm.integrable_sq,
          integral_sub (hdiff_L2.norm.integrable_sq.const_mul (s ^ 2)) (hprod_int.const_mul (2 * s)),
          integral_const_mul, integral_const_mul] at hnn
        exact hnn
      set A := ∫ z : E n, ‖F_seq k z - F z‖ ^ 2
      set B := ∫ z : E n, ‖F_seq k z - F z‖ * ‖F z‖
      set D := ∫ z : E n, ‖F z‖ ^ 2
      have hA_nn : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
      have hB_nn : 0 ≤ B := integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hD_nn : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
      have hsq_le : B ^ 2 ≤ A * D := by
        by_cases hA0 : A = 0
        · by_contra hgt; push Not at hgt
          rw [hA0, zero_mul] at hgt
          have hBpos : 0 < B := by nlinarith
          have hq := hquad ((D + 1) / (2 * B))
          rw [hA0, mul_zero, zero_sub] at hq
          have h2B : 2 * B ≠ 0 := by linarith
          have hsimp : 2 * ((D + 1) / (2 * B)) * B = D + 1 := by field_simp [h2B]
          linarith
        · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
          have hq := hquad (B / A)
          have hmul : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + D) = A * D - B ^ 2 := by
            field_simp [hApos.ne']; ring
          have h0 : 0 ≤ A * ((B / A) ^ 2 * A - 2 * (B / A) * B + D) := mul_nonneg hApos.le hq
          linarith
      calc B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB_nn).symm
        _ ≤ Real.sqrt (A * D) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt A * Real.sqrt D := Real.sqrt_mul hA_nn D
    rw [← integral_sub hFk_wint hF_wint]
    have hpt_abs : ∀ z ∈ Ω,
        |‖F_seq k z‖ ^ 2 * w z - ‖F z‖ ^ 2 * w z| ≤
          C * (‖F_seq k z - F z‖ ^ 2 + 2 * (‖F_seq k z - F z‖ * ‖F z‖)) := by
      intro z hz
      by_cases hzK : z ∈ K1
      · have hwz_nn : 0 ≤ w z := hw_nn z hz
        have hwz_le : w z ≤ C := hC_le z hzK
        have hdiff_norm : |‖F_seq k z‖ - ‖F z‖| ≤ ‖F_seq k z - F z‖ := abs_norm_sub_norm_le _ _
        have hsum_norm : ‖F_seq k z‖ + ‖F z‖ ≤ ‖F_seq k z - F z‖ + 2 * ‖F z‖ := by
          have := norm_add_le (F_seq k z - F z) (F z)
          simp only [sub_add_cancel] at this; linarith
        have h1 : |‖F_seq k z‖ ^ 2 - ‖F z‖ ^ 2| ≤
            ‖F_seq k z - F z‖ ^ 2 + 2 * (‖F_seq k z - F z‖ * ‖F z‖) := by
          have hfac : ‖F_seq k z‖ ^ 2 - ‖F z‖ ^ 2 = (‖F_seq k z‖ - ‖F z‖) * (‖F_seq k z‖ + ‖F z‖) := by ring
          rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          calc |‖F_seq k z‖ - ‖F z‖| * (‖F_seq k z‖ + ‖F z‖)
              ≤ ‖F_seq k z - F z‖ * (‖F_seq k z - F z‖ + 2 * ‖F z‖) :=
                mul_le_mul hdiff_norm hsum_norm (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
            _ = _ := by ring
        calc |‖F_seq k z‖ ^ 2 * w z - ‖F z‖ ^ 2 * w z|
            = |‖F_seq k z‖ ^ 2 - ‖F z‖ ^ 2| * w z := by
                rw [← sub_mul, abs_mul, abs_of_nonneg hwz_nn]
          _ ≤ (‖F_seq k z - F z‖ ^ 2 + 2 * (‖F_seq k z - F z‖ * ‖F z‖)) * C :=
                mul_le_mul h1 hwz_le hwz_nn (by positivity)
          _ = C * (‖F_seq k z - F z‖ ^ 2 + 2 * (‖F_seq k z - F z‖ * ‖F z‖)) := mul_comm _ _
      · simp [hFk_zero k z hzK, hF_zero z hzK]
    have hdom_int : Integrable (fun z : E n => C * (‖F_seq k z - F z‖ ^ 2 + 2 * (‖F_seq k z - F z‖ * ‖F z‖))) volume :=
      (hdiff_L2.norm.integrable_sq.add (hprod_int.const_mul 2)).const_mul C
    have hsub_wint : IntegrableOn (fun z => ‖F_seq k z‖ ^ 2 * w z - ‖F z‖ ^ 2 * w z) Ω volume :=
      hFk_wint.sub hF_wint
    calc |∫ z in Ω, (‖F_seq k z‖ ^ 2 * w z - ‖F z‖ ^ 2 * w z)|
        ≤ ∫ z in Ω, |‖F_seq k z‖ ^ 2 * w z - ‖F z‖ ^ 2 * w z| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun z => ‖F_seq k z‖ ^ 2 * w z - ‖F z‖ ^ 2 * w z)
      _ ≤ ∫ z in Ω, C * (‖F_seq k z - F z‖ ^ 2 + 2 * (‖F_seq k z - F z‖ * ‖F z‖)) :=
            setIntegral_mono_on hsub_wint.abs hdom_int.integrableOn hΩ.measurableSet hpt_abs
      _ ≤ ∫ z : E n, C * (‖F_seq k z - F z‖ ^ 2 + 2 * (‖F_seq k z - F z‖ * ‖F z‖)) :=
            setIntegral_le_integral hdom_int (Eventually.of_forall fun z => mul_nonneg hC_nn (by positivity))
      _ = C * ((∫ z : E n, ‖F_seq k z - F z‖ ^ 2) + 2 * ∫ z : E n, ‖F_seq k z - F z‖ * ‖F z‖) := by
            rw [integral_const_mul, integral_add hdiff_L2.norm.integrable_sq (hprod_int.const_mul 2), integral_const_mul]
      _ ≤ C * ((∫ z : E n, ‖F_seq k z - F z‖ ^ 2) +
            2 * Real.sqrt (∫ z : E n, ‖F_seq k z - F z‖ ^ 2) * Real.sqrt (∫ z : E n, ‖F z‖ ^ 2)) := by
            have h2 := mul_le_mul_of_nonneg_left hcs (by norm_num : (0 : ℝ) ≤ 2)
            exact mul_le_mul_of_nonneg_left (by linarith) hC_nn
  have hRHS_lim : Tendsto (fun k => C * ((∫ z : E n, ‖F_seq k z - F z‖ ^ 2) +
      2 * Real.sqrt (∫ z : E n, ‖F_seq k z - F z‖ ^ 2) * Real.sqrt (∫ z : E n, ‖F z‖ ^ 2))) atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun k => Real.sqrt (∫ z : E n, ‖F_seq k z - F z‖ ^ 2)) atTop (𝓝 0) := by
      change Tendsto (Real.sqrt ∘ fun k => ∫ z : E n, ‖F_seq k z - F z‖ ^ 2) atTop (𝓝 0)
      simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hlim
    have h0 : C * (0 + 2 * 0 * Real.sqrt (∫ z : E n, ‖F z‖ ^ 2)) = 0 := by ring
    rw [← h0]
    exact tendsto_const_nhds.mul (hlim.add ((tendsto_const_nhds.mul hsq0).mul tendsto_const_nhds))
  have h0_lim : Tendsto (fun k => (∫ z in Ω, ‖F_seq k z‖ ^ 2 * w z) - (∫ z in Ω, ‖F z‖ ^ 2 * w z)) atTop (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall fun k => by simpa [Real.norm_eq_abs] using hbound k) hRHS_lim
  have hadd := h0_lim.add_const (∫ z in Ω, ‖F z‖ ^ 2 * w z)
  rw [zero_add] at hadd
  exact hadd.congr fun k => sub_add_cancel _ _
lemma zFg {n:ℕ}{Ω K:Set (E n)}(hΩ:IsOpen Ω)
 (hK:IsCompact K)(hKΩ:K⊆Ω)
 {ψ φ:E n→ ℝ}(hψ:ContDiffOn ℝ ∞ ψ Ω)(hφ:ContDiffOn ℝ ∞ φ Ω)
 (hlevi_lb:∀z∈Ω,∀v:E n,
 (1+2*∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2)*‖v‖^2≤ levi φ z v/4)
 {r:ℕ}(hr:1≤ r)
 (hBH:∀(u:Form n),(∀J,ContDiff ℝ ∞ (u J))→ (∀J,HasCompactSupport (u J))→
 (∀J,tsupport (u J)⊆Ω)→
 (∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=r+1),
 ∫z in Ω,‖zAd r u L z‖^2*Qa (-φ z))+
 (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
 ∫z in Ω,‖zAg φ r u M z‖^2*Qa (-φ z))=
 (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
 ∑j:Fin n,∫z in Ω,‖zAa j (u J) z‖^2*Qa (-φ z))+
 (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
 ∫z in Ω,(levi φ z (zAq u M z)/4)*Qa (-φ z)))
 {u g a:Form n}
 (hu_L2:∀J,MemLp (u J) 2 (volume.restrict Ω))(hu_zero:∀J z,z ∉ K→ u J z=0)
 (hg_L2:∀L,MemLp (g L) 2 (volume.restrict Ω))(hg_zero:∀L z,z ∉ K→ g L z=0)
 (ha_L2:∀M,MemLp (a M) 2 (volume.restrict Ω))(ha_zero:∀M z,z ∉ K→ a M z=0)
 (hdbar:zBm Ω r u g)
 (hadj:zAr Ω (fun z=>φ z-2*ψ z) (fun z=>φ z-ψ z) r u a) :
 (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
 ∫z in Ω,‖u J z‖^2*Qa (-φ z))≤
 (∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=r+1),
 ∫z in Ω,‖g L z‖^2*Qa (-φ z))+
 2*(∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
 ∫z in Ω,‖a M z‖^2*Qa (-(φ z-2*ψ z))):=by
 let φ1:E n→ ℝ:=fun z=>φ z-2*ψ z
 let φ2:E n→ ℝ:=fun z=>φ z-ψ z
 have hφ1_sm:ContDiffOn ℝ ∞ φ1 Ω:=hφ.sub (contDiffOn_const.mul hψ)
 have hφ2_sm:ContDiffOn ℝ ∞ φ2 Ω:=hφ.sub hψ
 have hmul_L2:∀{F:E n→ ℂ} {c:E n→ ℂ},
   MemLp F 2 (volume.restrict Ω)→ (∀z,z ∉ K→ F z=0)→ ContinuousOn c Ω→
   MemLp (fun z=>if z∈Ω then c z*F z else 0) 2 (volume:Measure (E n)):=by
  intro F c hF hF0 hc
  obtain⟨B,hB_nn,hB_le⟩:∃B:ℝ,0≤ B∧∀z∈K,‖c z‖≤ B:=by
   rcases K.eq_empty_or_nonempty with rfl | hne
   ·exact⟨0,le_rfl,fun _ h=>absurd h (notMem_empty _)⟩
   ·obtain⟨z0,_,hmax⟩:=hK.exists_isMaxOn hne (hc.norm.mono hKΩ)
    exact⟨max 0 ‖c z0‖,le_max_left _ _,fun z hz=>le_trans (hmax hz) (le_max_right _ _)⟩
  have hF_ext:MemLp (Ω.indicator F) 2 (volume:Measure (E n)):=
   ⟨(aestronglyMeasurable_indicator_iff hΩ.measurableSet).mpr hF.aestronglyMeasurable,by
    rw[eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet]; exact hF.2⟩
  have hc_meas:AEStronglyMeasurable (Ω.indicator c) (volume:Measure (E n)):=
   (aestronglyMeasurable_indicator_iff hΩ.measurableSet).mpr (hc.aestronglyMeasurable hΩ.measurableSet)
  have heq_fn:(fun z=>if z∈Ω then c z*F z else 0)=fun z=>Ω.indicator c z*Ω.indicator F z:=by
   funext z; by_cases hz:z∈Ω<;> simp[Set.indicator,hz]
  rw[heq_fn]
  refine(hF_ext.const_smul B).mono (hc_meas.mul hF_ext.aestronglyMeasurable) ?_
  filter_upwards with z
  by_cases hz:z∈Ω
  ·simp only[Pi.smul_apply,Set.indicator_of_mem hz,norm_mul,norm_smul,Real.norm_of_nonneg hB_nn]
   by_cases hzK:z∈K
   ·exact mul_le_mul_of_nonneg_right (hB_le z hzK) (norm_nonneg _)
   ·simp[hF0 z hzK]
  ·simp[Pi.smul_apply,Set.indicator_of_notMem hz]
 let v:Form n:=fun J z=>if z∈Ω then (Qa (-φ2 z):ℂ)*u J z else 0
 let b:Form n:=fun M z=>if z∈Ω then (Qa (-φ1 z):ℂ)*a M z else 0
 let h:Form n:=fun L z=>
  if z∈Ω then (Qa (-φ2 z):ℂ)*
   (g L z-∑j∈L,sgn j L*zAa j (fun w=>(φ2 w:ℂ)) z*u (L.erase j) z)
  else 0
 have hcont_dbarφ2:∀j:Fin n,ContinuousOn (zAa j (fun w=>(φ2 w:ℂ))) Ω:=fun j=>by
  have hφ2c:ContDiffOn ℝ 2 (fun w=>(φ2 w:ℂ)) Ω:=
   Complex.ofRealCLM.contDiff.contDiffOn.comp (hφ2_sm.of_le (WithTop.coe_le_coe.mpr le_top)) (mapsTo_univ _ _)
  have hfd:=hφ2c.continuousOn_fderiv_of_isOpen hΩ (by decide)
  exact(((Qb ℝ ℂ (eVec j)).continuous.comp_continuousOn hfd).add
   (continuousOn_const.mul ((Qb ℝ ℂ (fVec j)).continuous.comp_continuousOn hfd))).div_const 2
 have hv_L2:∀J,MemLp (v J) 2 (volume:Measure (E n)):=fun J=>
  hmul_L2 (hu_L2 J) (hu_zero J)
   (Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ2_sm.continuousOn.neg))
 have hv_zero:∀J z,z ∉ K→ v J z=0:=fun J z hnot=>by simp[v,hu_zero J z hnot]
 have hb_L2:∀M,MemLp (b M) 2 (volume:Measure (E n)):=fun M=>
  hmul_L2 (ha_L2 M) (ha_zero M)
   (Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ1_sm.continuousOn.neg))
 have hb_zero:∀M z,z ∉ K→ b M z=0:=fun M z hnot=>by simp[b,ha_zero M z hnot]
 have hh_L2:∀L,MemLp (h L) 2 (volume:Measure (E n)):=fun L=>by
  have hterm1:MemLp (fun z=>if z∈Ω then (Qa (-φ2 z):ℂ)*g L z else 0) 2 volume:=
   hmul_L2 (hg_L2 L) (hg_zero L)
    (Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ2_sm.continuousOn.neg))
  have hterm2:MemLp (fun z=>∑j∈L,if z∈Ω then
    ((Qa (-φ2 z):ℂ)*sgn j L*zAa j (fun w=>(φ2 w:ℂ)) z)*u (L.erase j) z else 0) 2 volume:=by
   refine memLp_finsetSum L fun j _=>?_
   exact hmul_L2 (hu_L2 _) (hu_zero _)
    (((Complex.ofRealCLM.continuous.comp_continuousOn
     (Real.continuous_exp.comp_continuousOn hφ2_sm.continuousOn.neg)).mul continuousOn_const).mul (hcont_dbarφ2 j))
  have heq:h L=fun z=>(if z∈Ω then (Qa (-φ2 z):ℂ)*g L z else 0) -
    ∑j∈L,if z∈Ω then
     ((Qa (-φ2 z):ℂ)*sgn j L*zAa j (fun w=>(φ2 w:ℂ)) z)*u (L.erase j) z else 0:=by
   funext z
   by_cases hz:z∈Ω
   ·simp only[h,hz,↓reduceIte,mul_sub,Finset.mul_sum]
    congr 1; refine Qd rfl fun j _=>by ring
   ·simp[h,hz]
  rw[heq]; exact hterm1.sub hterm2
 have hh_zero:∀L z,z ∉ K→ h L z=0:=fun L z hnot=>by
  have hsum0:∑j∈L,sgn j L*zAa j (fun w=>(φ2 w:ℂ)) z*u (L.erase j) z=0:=
   Finset.sum_eq_zero fun j _=>by simp[hu_zero _ z hnot]
  simp[h,hg_zero L z hnot,hsum0]
 have hdbar_vh:zBm Ω r v h:=by
  intro L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
  let ϕ':E n→ ℂ:=fun z=>if z∈Ω then (Qa (-φ2 z):ℂ)*ϕ z else 0
  have hϕ'_sm:ContDiff ℝ ∞ ϕ':=by
   refine contDiff_iff_contDiffAt.mpr fun z=>?_
   by_cases hz:z∈Ω
   ·have heq:ϕ' =ᶠ[𝓝 z] fun w=>(Qa (-φ2 w):ℂ)*ϕ w:=by
     filter_upwards[hΩ.mem_nhds hz]with w hw; simp[ϕ',hw]
    have h1:ContDiffAt ℝ ∞ (fun w=>(Qa (-φ2 w):ℂ)*ϕ w) z:=
     (Complex.ofRealCLM.contDiff.contDiffAt.comp z (hφ2_sm.contDiffAt (hΩ.mem_nhds hz)).neg.exp).mul hϕ_sm.contDiffAt
    exact h1.congr_of_eventuallyEq heq
   ·have hnot:z ∉ tsupport ϕ:=fun hm=>hz (hϕ_tsupp hm)
    have hzero:ϕ=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hnot
    have heq:ϕ' =ᶠ[𝓝 z] 0:=by filter_upwards[hzero]with w hw; simp[ϕ',hw]
    exact contDiffAt_const.congr_of_eventuallyEq heq
  have hϕ'_tsupp:tsupport ϕ' ⊆tsupport ϕ:=
   closure_minimal (fun z hz=>by by_contra hnot; exact hz (by simp[ϕ',image_eq_zero_of_notMem_tsupport hnot])) isClosed_closure
  have hϕ'_supp:HasCompactSupport ϕ':=
   Qf hϕ_supp (subset_trans (subset_tsupport _) hϕ'_tsupp)
  have hdist:=hdbar L hL ϕ' hϕ'_sm hϕ'_supp (subset_trans hϕ'_tsupp hϕ_tsupp)
  have hdbar_ϕ':∀j:Fin n,∀z∈Ω,
    zAa j ϕ' z=(Qa (-φ2 z):ℂ)*(zAa j ϕ z-zAa j (fun w=>(φ2 w:ℂ)) z*ϕ z):=by
   intro j z hz
   have heq:ϕ' =ᶠ[𝓝 z] fun w=>(Qa (-φ2 w):ℂ)*ϕ w:=by
    filter_upwards[hΩ.mem_nhds hz]with w hw; simp[ϕ',hw]
   have h1:zAa j ϕ' z=zAa j (fun w=>(Qa (-φ2 w):ℂ)*ϕ w) z:=by
    simp only[zAj,heq.fderiv_eq]
   rw[h1]
   have hφ2d:Qc ℝ φ2 z:=(hφ2_sm.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
   have hexpd:Qc ℝ (fun w=>(Qa (-φ2 w):ℂ)) z:=
    Complex.ofRealCLM.differentiableAt.comp z hφ2d.neg.exp
   have hϕd:Qc ℝ ϕ z:=hϕ_sm.differentiable (by simp) z
   rw[zBf j hexpd hϕd,zEx j hφ2d.fun_neg]
   have hneg:zAa j (fun w=>((-φ2 w:ℝ):ℂ)) z= -(zAa j (fun w=>(φ2 w:ℂ)) z):=by
    have hrw:(fun w=>((-φ2 w:ℝ):ℂ))=fun w=>-(φ2 w:ℂ):=by funext w; simp
    rw[hrw]
    simp only[zAj,fderiv_fun_neg,neg_apply]; ring
   rw[hneg]; ring
  have hint_part:∀(F:E n→ ℂ) (c:E n→ ℂ),
    MemLp F 2 (volume.restrict Ω)→ (∀z,z ∉ K→ F z=0)→ ContinuousOn c Ω→
    IntegrableOn (fun z=>c z*F z) Ω volume:=by
   intro F c hF hF0 hc
   have hL2:=hmul_L2 hF hF0 hc
   have hK_fin:volume K< ⊤:=hK.measure_lt_top
   have h1:IntegrableOn (fun z=>if z∈Ω then c z*F z else 0) K volume:=
    (hL2.integrable_mul (memLp_indicator_const 2 hK.measurableSet (1:ℂ) (Or.inr hK_fin.ne))).integrableOn.congr_fun
     (fun z hz=>by simp[Set.indicator_of_mem hz]) hK.measurableSet
   have h_int_full:Integrable (fun z=>if z∈Ω then c z*F z else 0) volume:=by
    have h_ind:(fun z=>if z∈Ω then c z*F z else 0)=
      K.indicator (fun z=>if z∈Ω then c z*F z else 0):=by
     funext z; by_cases hzK:z∈K
     ·simp[Set.indicator_of_mem hzK]
     ·simp[Set.indicator_of_notMem hzK,hF0 z hzK]
    rw[h_ind]; exact h1.integrable_indicator hK.measurableSet
   exact h_int_full.integrableOn.congr_fun (fun z hz=>by simp[hz]) hΩ.measurableSet
  have hL_split:(∫z in Ω,h L z*ϕ z)=
    (∫z in Ω,g L z*ϕ' z) -
    ∑j∈L,sgn j L*∫z in Ω,u (L.erase j) z*((Qa (-φ2 z):ℂ)*zAa j (fun w=>(φ2 w:ℂ)) z*ϕ z):=by
   have hi1:IntegrableOn (fun z=>g L z*ϕ' z) Ω volume:=
    (hint_part (g L) (fun z=>(Qa (-φ2 z):ℂ)*ϕ z) (hg_L2 L) (hg_zero L)
     ((Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ2_sm.continuousOn.neg)).mul
      hϕ_sm.continuous.continuousOn)).congr_fun (fun z hz=>by simp[ϕ',hz]; ring) hΩ.measurableSet
   have hi2:∀j∈L,IntegrableOn (fun z=>sgn j L*(u (L.erase j) z*
     ((Qa (-φ2 z):ℂ)*zAa j (fun w=>(φ2 w:ℂ)) z*ϕ z))) Ω volume:=fun j _=>
    ((hint_part (u (L.erase j)) (fun z=>(Qa (-φ2 z):ℂ)*zAa j (fun w=>(φ2 w:ℂ)) z*ϕ z)
     (hu_L2 _) (hu_zero _)
     (((Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ2_sm.continuousOn.neg)).mul
      (hcont_dbarφ2 j)).mul hϕ_sm.continuous.continuousOn)).congr_fun
     (fun z _=>by ring) hΩ.measurableSet).const_mul _
   have heq_sub:EqOn (fun z=>h L z*ϕ z)
     (fun z=>g L z*ϕ' z-∑j∈L,sgn j L*(u (L.erase j) z*
      ((Qa (-φ2 z):ℂ)*zAa j (fun w=>(φ2 w:ℂ)) z*ϕ z))) Ω:=by
    intro z hz
    dsimp only
    simp only[h,ϕ',hz,↓reduceIte,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul]
    congr 1; · ring
    ·refine Qd rfl fun j _=>by ring
   rw[setIntegral_congr_fun hΩ.measurableSet heq_sub,integral_sub hi1 (integrable_finsetSum L hi2),
    integral_finsetSum L hi2]
   congr 1; refine Qd rfl fun j _=>by rw[integral_const_mul]
  rw[hL_split,hdist]
  have hR_split:∀j∈L,
    (∫z in Ω,u (L.erase j) z*zAa j ϕ' z)=
    (∫z in Ω,v (L.erase j) z*zAa j ϕ z) -
    (∫z in Ω,u (L.erase j) z*((Qa (-φ2 z):ℂ)*zAa j (fun w=>(φ2 w:ℂ)) z*ϕ z)):=by
   intro j _
   have hiA:IntegrableOn (fun z=>v (L.erase j) z*zAa j ϕ z) Ω volume:=
    (hint_part (u (L.erase j)) (fun z=>(Qa (-φ2 z):ℂ)*zAa j ϕ z) (hu_L2 _) (hu_zero _)
     ((Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ2_sm.continuousOn.neg)).mul
      ((((Qb ℝ ℂ (eVec j)).continuous.comp (hϕ_sm.continuous_fderiv (by simp))).add
       (continuous_const.mul ((Qb ℝ ℂ (fVec j)).continuous.comp
        (hϕ_sm.continuous_fderiv (by simp))))).div_const 2).continuousOn)).congr_fun
     (fun z hz=>by simp[v,hz]; ring) hΩ.measurableSet
   have hiB:IntegrableOn (fun z=>u (L.erase j) z*
     ((Qa (-φ2 z):ℂ)*zAa j (fun w=>(φ2 w:ℂ)) z*ϕ z)) Ω volume:=
    (hint_part (u (L.erase j)) (fun z=>(Qa (-φ2 z):ℂ)*zAa j (fun w=>(φ2 w:ℂ)) z*ϕ z)
     (hu_L2 _) (hu_zero _)
     (((Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ2_sm.continuousOn.neg)).mul
      (hcont_dbarφ2 j)).mul hϕ_sm.continuous.continuousOn)).congr_fun
     (fun z _=>by ring) hΩ.measurableSet
   rw[←integral_sub hiA hiB]
   refine setIntegral_congr_fun hΩ.measurableSet fun z hz=>?_
   rw[hdbar_ϕ' j z hz]; simp only[v,hz,↓reduceIte]; ring
  rw[Qd rfl fun j hj=>by rw[hR_split j hj,mul_sub]]
  rw[Finset.sum_sub_distrib]
  ring
 have hadj_vb:zAr Ω (fun _=>0) (fun _=>0) r v b:=by
  intro w hw_sm hw_supp hw_tsupp hw_deg
  have hrel:=hadj w hw_sm hw_supp hw_tsupp hw_deg
  have hL:∀J:Finset (Fin n),
    (∫z in Ω,zAd (r-1) w J z*conj (v J z)*(Qa (-(0:ℝ)):ℂ))=
    ∫z in Ω,zAd (r-1) w J z*conj (u J z)*(Qa (-φ2 z):ℂ):=fun J=>
   setIntegral_congr_fun hΩ.measurableSet fun z hz=>by
    simp only[v,hz,↓reduceIte,neg_zero,Real.exp_zero,Complex.ofReal_one,mul_one,
     map_mul,Complex.conj_ofReal]; ring
  have hR:∀M:Finset (Fin n),
    (∫z in Ω,w M z*conj (b M z)*(Qa (-(0:ℝ)):ℂ))=
    ∫z in Ω,w M z*conj (a M z)*(Qa (-φ1 z):ℂ):=fun M=>
   setIntegral_congr_fun hΩ.measurableSet fun z hz=>by
    simp only[b,hz,↓reduceIte,neg_zero,Real.exp_zero,Complex.ofReal_one,mul_one,
     map_mul,Complex.conj_ofReal]; ring
  simp_rw[hL,hR]
  exact hrel
 obtain⟨δ,hδ_pos,hδ_sub⟩:=zFu hΩ hK hKΩ
 let K1:Set (E n):=K+Metric.closedBall (0:E n) δ
 have hK1_cpt:IsCompact K1:=hK.add (isCompact_closedBall 0 δ)
 have hK1_sub:K1⊆Ω:=by
  rintro x ⟨k0,hk0K,y0,hy0,rfl⟩
  simp only[Metric.mem_closedBall,dist_zero_right]at hy0
  exact hδ_sub k0 hk0K y0 (by linarith)
 let ε:ℕ→ ℝ:=fun k=>δ/((k:ℝ)+1)
 have hε_pos:∀k,0< ε k:=fun k=>by positivity
 have hε_le:∀k,ε k≤ δ:=fun k=>div_le_self hδ_pos.le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
 have hε_lim:Tendsto ε atTop (𝓝 0):=by
  simpa using tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
 let u_seq:ℕ→ Form n:=fun k J z=>
  if z∈Ω then (Qa (φ2 z):ℂ)*zAe (hε_pos k) (v J) z else 0
 have hu_seq_zero:∀k J z,z ∉ K1→ u_seq k J z=0:=by
  intro k J z hz
  have hnot:z ∉ K+Metric.closedBall (0:E n) (ε k):=fun ⟨k0,hk0,y0,hy0,heq⟩=>by
   refine hz ⟨k0,hk0,y0,?_,heq⟩
   simp only[Metric.mem_closedBall,dist_zero_right]at hy0 ⊢
   exact le_trans hy0 (hε_le k)
  simp[u_seq,zAz (hε_pos k) (hv_zero J) hnot]
 have hu_seq_sm:∀k J,ContDiff ℝ ∞ (u_seq k J):=by
  intro k J
  refine contDiff_iff_contDiffAt.mpr fun z=>?_
  by_cases hz:z∈Ω
  ·have heq:u_seq k J=ᶠ[𝓝 z] fun w=>(Qa (φ2 w):ℂ)*zAe (hε_pos k) (v J) w:=by
    filter_upwards[hΩ.mem_nhds hz]with w hw; simp[u_seq,hw]
   have h1:ContDiffAt ℝ ∞ (fun w=>(Qa (φ2 w):ℂ)*zAe (hε_pos k) (v J) w) z:=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z (hφ2_sm.contDiffAt (hΩ.mem_nhds hz)).exp).mul
     (zBa (hε_pos k) ((hv_L2 J).locallyIntegrable (by norm_num))).contDiffAt
   exact h1.congr_of_eventuallyEq heq
  ·have hnot:z ∉ K1:=fun hm=>hz (hK1_sub hm)
   have heq:u_seq k J=ᶠ[𝓝 z] 0:=by
    filter_upwards[hK1_cpt.isClosed.isOpen_compl.mem_nhds hnot]with w hw
    exact hu_seq_zero k J w hw
   exact contDiffAt_const.congr_of_eventuallyEq heq
 have hu_seq_tsupp:∀k J,tsupport (u_seq k J)⊆K1:=fun k J=>
  closure_minimal (fun z hz=>by by_contra hnot; exact hz (hu_seq_zero k J z hnot)) hK1_cpt.isClosed
 have hu_seq_supp:∀k J,HasCompactSupport (u_seq k J):=fun k J=>
  Qf hK1_cpt (subset_trans (subset_tsupport _) (hu_seq_tsupp k J))
 have hest_k:∀k:ℕ,
   (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
     ∫z in Ω,‖u_seq k J z‖^2*Qa (-φ z))≤
   (∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=r+1),
     ∫z in Ω,‖zAd r (u_seq k) L z‖^2*Qa (-φ z))+
   2*(∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
     ∫z in Ω,‖zAg φ2 r (u_seq k) M z‖^2*Qa (-φ z)):=fun k=>
  zFr hΩ hψ hφ hlevi_lb hr (hu_seq_sm k) (hu_seq_supp k)
   (fun J=>subset_trans (hu_seq_tsupp k J) hK1_sub)
   (hBH (u_seq k) (hu_seq_sm k) (hu_seq_supp k) (fun J=>subset_trans (hu_seq_tsupp k J) hK1_sub))
 have hdbar_uk:∀k L,L.card=r+1→ ∀z∈Ω,
   zAd r (u_seq k) L z=(Qa (φ2 z):ℂ)*
    (zAe (hε_pos k) (h L) z+
     ∑j∈L,sgn j L*zAa j (fun w=>(φ2 w:ℂ)) z*zAe (hε_pos k) (v (L.erase j)) z):=by
  intro k L hL z hz
  have hcomm:=zHs hΩ hK hδ_pos hδ_sub (hε_pos k) (hε_le k) hv_L2 hv_zero hh_L2 hh_zero hdbar_vh hL z
  simp only[zAd,hL,↓reduceIte]at hcomm ⊢
  rw[←hcomm,mul_add,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Qd rfl fun j _=>?_
  have heq:u_seq k (L.erase j)=ᶠ[𝓝 z] fun w=>(Qa (φ2 w):ℂ)*zAe (hε_pos k) (v (L.erase j)) w:=by
   filter_upwards[hΩ.mem_nhds hz]with w hw; simp[u_seq,hw]
  have hdb:zAa j (u_seq k (L.erase j)) z=
    zAa j (fun w=>(Qa (φ2 w):ℂ)*zAe (hε_pos k) (v (L.erase j)) w) z:=by
   simp only[zAj,heq.fderiv_eq]
  have hφ2d:Qc ℝ φ2 z:=(hφ2_sm.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hexpd:Qc ℝ (fun w=>(Qa (φ2 w):ℂ)) z:=
   Complex.ofRealCLM.differentiableAt.comp z hφ2d.exp
  have hmd:Qc ℝ (zAe (hε_pos k) (v (L.erase j))) z:=
   (zBa (hε_pos k) ((hv_L2 _).locallyIntegrable (by norm_num))).differentiable (by simp) z
  rw[hdb,zBf j hexpd hmd,zEx j hφ2d]
  ring
 have hdbarStar_uk:∀k M,M.card=r-1→ ∀z∈Ω,
   zAg φ2 r (u_seq k) M z=(Qa (φ2 z):ℂ)*zAe (hε_pos k) (b M) z:=by
  intro k M hM z hz
  have hcomm:=zEr hΩ hK hδ_pos hδ_sub (hε_pos k) (hε_le k) hr hv_L2 hv_zero hb_zero hadj_vb hM z
  simp only[zAg,hM,↓reduceIte]at hcomm ⊢
  rw[←hcomm,mul_neg,Finset.mul_sum]
  congr 1
  refine Qd rfl fun j _=>?_
  have heq:u_seq k (insert j M)=ᶠ[𝓝 z] fun w=>(Qa (φ2 w):ℂ)*zAe (hε_pos k) (v (insert j M)) w:=by
   filter_upwards[hΩ.mem_nhds hz]with w hw; simp[u_seq,hw]
  have hdl:zAb j (u_seq k (insert j M)) z=
    zAb j (fun w=>(Qa (φ2 w):ℂ)*zAe (hε_pos k) (v (insert j M)) w) z:=by
   simp only[zAb,heq.fderiv_eq]
  have hφ2d:Qc ℝ φ2 z:=(hφ2_sm.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hexpd:Qc ℝ (fun w=>(Qa (φ2 w):ℂ)) z:=
   Complex.ofRealCLM.differentiableAt.comp z hφ2d.exp
  have hmd:Qc ℝ (zAe (hε_pos k) (v (insert j M))) z:=
   (zBa (hε_pos k) ((hv_L2 _).locallyIntegrable (by norm_num))).differentiable (by simp) z
  have h0:zAb j (fun _:E n=>((0:ℝ):ℂ)) z=0:=by simp[zAb]
  simp only[zAn,hdl,h0,zero_mul,sub_zero,u_seq,hz,↓reduceIte]
  rw[zEa j hexpd hmd,zHx j hφ2d]
  ring
 have hlim_LHS :
   Tendsto (fun k=>∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
     ∫z in Ω,‖u_seq k J z‖^2*Qa (-φ z)) atTop
    (𝓝 (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
     ∫z in Ω,‖u J z‖^2*Qa (-φ z))):=by
  refine tendsto_finsetSum _ fun J _=>?_
  have hrew_k:∀k,(∫z in Ω,‖u_seq k J z‖^2*Qa (-φ z))=
    ∫z in Ω,‖zAe (hε_pos k) (v J) z‖^2*Qa (2*φ2 z-φ z):=fun k=>
   setIntegral_congr_fun hΩ.measurableSet fun z hz=>by
    simp only[u_seq,hz,↓reduceIte,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow]
    have hexp:Qa (φ2 z)^2*Qa (-φ z)=Qa (2*φ2 z-φ z):=by
     rw[←Real.exp_nat_mul,←Real.exp_add]; congr 1
    rw[←hexp]; ring
  have hrew_lim:(∫z in Ω,‖u J z‖^2*Qa (-φ z))=
    ∫z in Ω,‖v J z‖^2*Qa (2*φ2 z-φ z):=
   setIntegral_congr_fun hΩ.measurableSet fun z hz=>by
    simp only[v,hz,↓reduceIte,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow]
    have hexp:Qa (-φ2 z)^2*Qa (2*φ2 z-φ z)=Qa (-φ z):=by
     rw[←Real.exp_nat_mul,←Real.exp_add]; congr 1; simp only[Nat.cast_ofNat]; ring
    rw[←hexp]; ring
  simp_rw[hrew_k]; rw[hrew_lim]
  refine zCf hΩ hK1_cpt hK1_sub
   (Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul hφ2_sm.continuousOn).sub hφ.continuousOn))
   (fun z _=>(Real.exp_pos _).le) (hv_L2 J)
   (fun k=>by
    have hY:=zBw (hε_pos k) (hv_L2 J)
    exact⟨(zBa (hε_pos k) ((hv_L2 J).locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable,by
     rw[eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
     have heq:(fun x:E n=>‖zAe (hε_pos k) (v J) x‖ₑ^ENNReal.toReal (2:ENNReal))=
       fun x:E n=>Qe (‖zAe (hε_pos k) (v J) x‖^2):=by
      funext x; rw[ENNReal.toReal_ofNat,ENNReal.rpow_two,←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _)]
     rw[heq]
     simpa[hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _=>sq_nonneg _)] using hY.1.hasFiniteIntegral⟩)
   (fun z hz=>hv_zero J z fun hm=>hz ⟨z,hm,0,Metric.mem_closedBall_self hδ_pos.le,by simp⟩)
   (fun k z hz=>zAz (hε_pos k) (hv_zero J) fun ⟨k0,hk0,y0,hy0,heq⟩=>
    hz ⟨k0,hk0,y0,by simp only[Metric.mem_closedBall,dist_zero_right]at hy0 ⊢; exact le_trans hy0 (hε_le k),heq⟩)
   (zCa (hv_L2 J) hε_pos hε_lim)
 have hlim_RHS2 :
   Tendsto (fun k=>∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
     ∫z in Ω,‖zAg φ2 r (u_seq k) M z‖^2*Qa (-φ z)) atTop
    (𝓝 (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
     ∫z in Ω,‖a M z‖^2*Qa (-φ1 z))):=by
  refine tendsto_finsetSum _ fun M hM=>?_
  have hcard:M.card=r-1:=(Finset.mem_filter.mp hM).2
  have hrew_k:∀k,(∫z in Ω,‖zAg φ2 r (u_seq k) M z‖^2*Qa (-φ z))=
    ∫z in Ω,‖zAe (hε_pos k) (b M) z‖^2*Qa (2*φ2 z-φ z):=fun k=>
   setIntegral_congr_fun hΩ.measurableSet fun z hz=>by
    rw[hdbarStar_uk k M hcard z hz,norm_mul,Complex.norm_real,
     Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow]
    have hexp:Qa (φ2 z)^2*Qa (-φ z)=Qa (2*φ2 z-φ z):=by
     rw[←Real.exp_nat_mul,←Real.exp_add]; congr 1
    rw[←hexp]; ring
  have hrew_lim:(∫z in Ω,‖a M z‖^2*Qa (-φ1 z))=
    ∫z in Ω,‖b M z‖^2*Qa (2*φ2 z-φ z):=
   setIntegral_congr_fun hΩ.measurableSet fun z hz=>by
    simp only[b,hz,↓reduceIte,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow]
    have hexp:Qa (-φ1 z)^2*Qa (2*φ2 z-φ z)=Qa (-φ1 z):=by
     rw[←Real.exp_nat_mul,←Real.exp_add]; congr 1; simp only[φ1,φ2,Nat.cast_ofNat]; ring
    calc ‖a M z‖^2*Qa (-φ1 z)
      = ‖a M z‖^2*(Qa (-φ1 z)^2*Qa (2*φ2 z-φ z)):=by rw[hexp]
     _=Qa (-φ1 z)^2*‖a M z‖^2*Qa (2*φ2 z-φ z):=by ring
  simp_rw[hrew_k]; rw[hrew_lim]
  refine zCf hΩ hK1_cpt hK1_sub
   (Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul hφ2_sm.continuousOn).sub hφ.continuousOn))
   (fun z _=>(Real.exp_pos _).le) (hb_L2 M)
   (fun k=>by
    have hY:=zBw (hε_pos k) (hb_L2 M)
    exact⟨(zBa (hε_pos k) ((hb_L2 M).locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable,by
     rw[eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
     have heq:(fun x:E n=>‖zAe (hε_pos k) (b M) x‖ₑ^ENNReal.toReal (2:ENNReal))=
       fun x:E n=>Qe (‖zAe (hε_pos k) (b M) x‖^2):=by
      funext x; rw[ENNReal.toReal_ofNat,ENNReal.rpow_two,←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _)]
     rw[heq]
     simpa[hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _=>sq_nonneg _)] using hY.1.hasFiniteIntegral⟩)
   (fun z hz=>hb_zero M z fun hm=>hz ⟨z,hm,0,Metric.mem_closedBall_self hδ_pos.le,by simp⟩)
   (fun k z hz=>zAz (hε_pos k) (hb_zero M) fun ⟨k0,hk0,y0,hy0,heq⟩=>
    hz ⟨k0,hk0,y0,by simp only[Metric.mem_closedBall,dist_zero_right]at hy0 ⊢; exact le_trans hy0 (hε_le k),heq⟩)
   (zCa (hb_L2 M) hε_pos hε_lim)
 have hlim_RHS1 :
   Tendsto (fun k=>∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=r+1),
     ∫z in Ω,‖zAd r (u_seq k) L z‖^2*Qa (-φ z)) atTop
    (𝓝 (∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=r+1),
     ∫z in Ω,‖g L z‖^2*Qa (-φ z))):=by
  refine tendsto_finsetSum _ fun L hL=>?_
  have hcard:L.card=r+1:=(Finset.mem_filter.mp hL).2
  let F_seq:ℕ→ E n→ ℂ:=fun k z=>
   if z∈Ω then zAe (hε_pos k) (h L) z+
    ∑j∈L,sgn j L*zAa j (fun w=>(φ2 w:ℂ)) z*zAe (hε_pos k) (v (L.erase j)) z
   else 0
  let F_lim:E n→ ℂ:=fun z=>
   if z∈Ω then (Qa (-φ2 z):ℂ)*g L z else 0
  have hF_lim_eq:∀z∈Ω,F_lim z=h L z+
    ∑j∈L,sgn j L*zAa j (fun w=>(φ2 w:ℂ)) z*v (L.erase j) z:=by
   intro z hz
   simp only[F_lim,h,v,hz,↓reduceIte,mul_sub,Finset.mul_sum]
   have hsum_eq:(∑j∈L,(Qa (-φ2 z):ℂ)*(sgn j L*zAa j (fun w=>(φ2 w:ℂ)) z*u (L.erase j) z))=
     ∑j∈L,sgn j L*zAa j (fun w=>(φ2 w:ℂ)) z*((Qa (-φ2 z):ℂ)*u (L.erase j) z):=
    Qd rfl fun j _=>by ring
   rw[hsum_eq]; ring
  have hrew_k:∀k,(∫z in Ω,‖zAd r (u_seq k) L z‖^2*Qa (-φ z))=
    ∫z in Ω,‖F_seq k z‖^2*Qa (2*φ2 z-φ z):=fun k=>
   setIntegral_congr_fun hΩ.measurableSet fun z hz=>by
    rw[hdbar_uk k L hcard z hz,norm_mul,Complex.norm_real,
     Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow]
    simp only[F_seq,hz,↓reduceIte]
    have hexp:Qa (φ2 z)^2*Qa (-φ z)=Qa (2*φ2 z-φ z):=by
     rw[←Real.exp_nat_mul,←Real.exp_add]; congr 1
    rw[←hexp]; ring
  have hrew_lim:(∫z in Ω,‖g L z‖^2*Qa (-φ z))=
    ∫z in Ω,‖F_lim z‖^2*Qa (2*φ2 z-φ z):=
   setIntegral_congr_fun hΩ.measurableSet fun z hz=>by
    simp only[F_lim,hz,↓reduceIte,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow]
    have hexp:Qa (-φ2 z)^2*Qa (2*φ2 z-φ z)=Qa (-φ z):=by
     rw[←Real.exp_nat_mul,←Real.exp_add]; congr 1; simp only[Nat.cast_ofNat]; ring
    rw[←hexp]; ring
  simp_rw[hrew_k]; rw[hrew_lim]
  obtain⟨M0,hM0_nn,hM0_le⟩:∃M0:ℝ,0≤ M0∧∀j:Fin n,∀z∈K1,
    ‖zAa j (fun w=>(φ2 w:ℂ)) z‖≤ M0:=by
   have hsup:ContinuousOn (fun z=>∑j:Fin n,‖zAa j (fun w=>(φ2 w:ℂ)) z‖) K1:=
    continuousOn_finsetSum _ fun j _=>(hcont_dbarφ2 j).norm.mono hK1_sub
   rcases K1.eq_empty_or_nonempty with hKe | hne
   ·exact⟨0,le_rfl,fun _ z hz=>absurd (hKe ▸ hz) (notMem_empty _)⟩
   ·obtain⟨z0,_,hmax⟩:=hK1_cpt.exists_isMaxOn hne hsup
    refine⟨max 0 (∑j:Fin n,‖zAa j (fun w=>(φ2 w:ℂ)) z0‖),le_max_left _ _,fun j z hz=>?_⟩
    exact le_trans (Finset.single_le_sum (f:=fun i=>‖zAa i (fun w=>(φ2 w:ℂ)) z‖)
     (fun _ _=>norm_nonneg _) (Finset.mem_univ j)) (le_trans (hmax hz) (le_max_right _ _))
  have hFk_zero:∀k z,z ∉ K1→ F_seq k z=0:=fun k z hz=>by
   have hnot:z ∉ K+Metric.closedBall (0:E n) (ε k):=fun ⟨k0,hk0,y0,hy0,heq⟩=>
    hz ⟨k0,hk0,y0,by simp only[Metric.mem_closedBall,dist_zero_right]at hy0 ⊢; exact le_trans hy0 (hε_le k),heq⟩
   have h0:zAe (hε_pos k) (h L) z=0:=zAz (hε_pos k) (hh_zero L) hnot
   have h1:∀j,zAe (hε_pos k) (v (L.erase j)) z=0:=fun j=>
    zAz (hε_pos k) (hv_zero _) hnot
   simp[F_seq,h0,h1]
  have hF_lim_zero:∀z,z ∉ K1→ F_lim z=0:=fun z hz=>by
   have hnotK:z ∉ K:=fun hm=>hz ⟨z,hm,0,Metric.mem_closedBall_self hδ_pos.le,by simp⟩
   simp[F_lim,hg_zero L z hnotK]
  have hF_lim_L2:MemLp F_lim 2 (volume:Measure (E n)):=
   hmul_L2 (hg_L2 L) (hg_zero L)
    (Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ2_sm.continuousOn.neg))
  have hFk_L2:∀k,MemLp (F_seq k) 2 (volume:Measure (E n)):=fun k=>by
   have hcont:Continuous (F_seq k):=by
    refine continuous_iff_continuousAt.mpr fun z=>?_
    by_cases hz:z∈Ω
    ·have heq:F_seq k=ᶠ[𝓝 z] fun w=>zAe (hε_pos k) (h L) w+
       ∑j∈L,sgn j L*zAa j (fun y=>(φ2 y:ℂ)) w*zAe (hε_pos k) (v (L.erase j)) w:=by
      filter_upwards[hΩ.mem_nhds hz]with w hw; simp[F_seq,hw]
     rw[continuousAt_congr heq]
     refine(zBa (hε_pos k) ((hh_L2 L).locallyIntegrable (by norm_num))).continuous.continuousAt.add ?_
     exact(continuousOn_finsetSum L fun j _=>
      (continuousOn_const.mul (hcont_dbarφ2 j)).mul
       (zBa (hε_pos k) ((hv_L2 _).locallyIntegrable (by norm_num))).continuous.continuousOn).continuousAt
       (hΩ.mem_nhds hz)
    ·have hnot:z ∉ K1:=fun hm=>hz (hK1_sub hm)
     have heq:F_seq k=ᶠ[𝓝 z] 0:=by
      filter_upwards[hK1_cpt.isClosed.isOpen_compl.mem_nhds hnot]with w hw; exact hFk_zero k w hw
     rw[continuousAt_congr heq]; exact continuousAt_const
   have hsupp:HasCompactSupport (F_seq k):=
    Qf hK1_cpt fun z hz=>by
     by_contra hnot; exact hz (hFk_zero k z hnot)
   exact hcont.memLp_of_hasCompactSupport hsupp
  have hL2_lim:Tendsto (fun k=>∫z:E n,‖F_seq k z-F_lim z‖^2) atTop (𝓝 0):=by
   have hpt_L2:∀k z,
     ‖F_seq k z-F_lim z‖^2≤
      2*‖zAe (hε_pos k) (h L) z-h L z‖^2+
      (2*((L.card:ℝ)*M0^2))*∑j∈L,‖zAe (hε_pos k) (v (L.erase j)) z-v (L.erase j) z‖^2:=by
    intro k z
    by_cases hzK:z∈K1
    ·have hzΩ:z∈Ω:=hK1_sub hzK
     have hsub_eq:F_seq k z-F_lim z=(zAe (hε_pos k) (h L) z-h L z)+
       ∑j∈L,sgn j L*zAa j (fun w=>(φ2 w:ℂ)) z*
        (zAe (hε_pos k) (v (L.erase j)) z-v (L.erase j) z):=by
      rw[hF_lim_eq z hzΩ]
      simp only[F_seq,hzΩ,↓reduceIte]
      rw[show (zAe (hε_pos k) (h L) z+
         ∑j∈L,sgn j L*zAa j (fun w=>(φ2 w:ℂ)) z*zAe (hε_pos k) (v (L.erase j)) z) -
        (h L z+∑j∈L,sgn j L*zAa j (fun w=>(φ2 w:ℂ)) z*v (L.erase j) z)=
        (zAe (hε_pos k) (h L) z-h L z)+
        ((∑j∈L,sgn j L*zAa j (fun w=>(φ2 w:ℂ)) z*zAe (hε_pos k) (v (L.erase j)) z) -
         ∑j∈L,sgn j L*zAa j (fun w=>(φ2 w:ℂ)) z*v (L.erase j) z) by ring]
      congr 1
      rw[←Finset.sum_sub_distrib]
      refine Qd rfl fun j _=>by ring
     rw[hsub_eq]
     set A:=zAe (hε_pos k) (h L) z-h L z
     set B:=∑j∈L,sgn j L*zAa j (fun w=>(φ2 w:ℂ)) z*
      (zAe (hε_pos k) (v (L.erase j)) z-v (L.erase j) z)
     have hAB:‖A+B‖^2≤ 2*‖A‖^2+2*‖B‖^2:=by
      have:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A B) 2
      nlinarith[sq_nonneg (‖A‖-‖B‖)]
     have hB_le:‖B‖^2≤ ((L.card:ℝ)*M0^2)*
       ∑j∈L,‖zAe (hε_pos k) (v (L.erase j)) z-v (L.erase j) z‖^2:=by
      have hB1:‖B‖≤ ∑j∈L,M0*‖zAe (hε_pos k) (v (L.erase j)) z-v (L.erase j) z‖:=by
       calc ‖B‖≤ ∑j∈L,‖sgn j L*zAa j (fun w=>(φ2 w:ℂ)) z*
          (zAe (hε_pos k) (v (L.erase j)) z-v (L.erase j) z)‖:=norm_sum_le _ _
        _≤ _:=Finset.sum_le_sum fun j _=>by
          have hs:‖sgn j L‖=1:=by simp[sgn]
          rw[norm_mul,norm_mul,hs,one_mul]
          exact mul_le_mul_of_nonneg_right (hM0_le j z hzK) (norm_nonneg _)
      have hcs:=Finset.sum_mul_sq_le_sq_mul_sq L (fun _=>M0)
       (fun j=>‖zAe (hε_pos k) (v (L.erase j)) z-v (L.erase j) z‖)
      have hsq:=le_trans (pow_le_pow_left₀ (norm_nonneg _) hB1 2) hcs
      simpa[Finset.sum_const,nsmul_eq_mul] using hsq
     nlinarith
    ·rw[hFk_zero k z hzK,hF_lim_zero z hzK,sub_self,norm_zero,zero_pow (by norm_num)]
     exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _=>sq_nonneg _))
   have hint_m:∀{G:E n→ ℂ},MemLp G 2 (volume:Measure (E n))→ ∀k,
     Integrable (fun z:E n=>‖zAe (hε_pos k) G z-G z‖^2) volume:=by
    intro G hG k
    have hY:=zBw (hε_pos k) hG
    have hm_L2:MemLp (zAe (hε_pos k) G) 2 volume:=
     ⟨(zBa (hε_pos k) (hG.locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable,by
      rw[eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
      have heq:(fun x:E n=>‖zAe (hε_pos k) G x‖ₑ^ENNReal.toReal (2:ENNReal))=
        fun x:E n=>Qe (‖zAe (hε_pos k) G x‖^2):=by
       funext x; rw[ENNReal.toReal_ofNat,ENNReal.rpow_two,←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _)]
      rw[heq]
      simpa[hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _=>sq_nonneg _)] using hY.1.hasFiniteIntegral⟩
    exact(hm_L2.sub hG).norm.integrable_sq
   refine squeeze_zero (g:=fun k=>
     2*(∫z:E n,‖zAe (hε_pos k) (h L) z-h L z‖^2)+
     2*((L.card:ℝ)*M0^2)*
      ∑j∈L,∫z:E n,‖zAe (hε_pos k) (v (L.erase j)) z-v (L.erase j) z‖^2)
    (fun k=>integral_nonneg fun _=>sq_nonneg _) (fun k=>?_) ?_
   ·have h1:=(hint_m (hh_L2 L) k).const_mul 2
    have h2:=(integrable_finsetSum L fun j _=>hint_m (hv_L2 (L.erase j)) k).const_mul (2*((L.card:ℝ)*M0^2))
    have hmono:=integral_mono ((hFk_L2 k).sub hF_lim_L2).norm.integrable_sq (h1.add h2) (hpt_L2 k)
    simp only[Pi.add_apply,Pi.sub_apply]at hmono
    rw[integral_add h1 h2,integral_const_mul,integral_const_mul,
     integral_finsetSum L fun j _=>hint_m (hv_L2 (L.erase j)) k]at hmono
    exact hmono
   ·have hlim_h:=zCa (hh_L2 L) hε_pos hε_lim
    have hlim_v:Tendsto (fun k=>∑j∈L,∫z:E n,‖zAe (hε_pos k) (v (L.erase j)) z-v (L.erase j) z‖^2) atTop (𝓝 0):=by
     simpa using tendsto_finsetSum L fun j _=>zCa (hv_L2 (L.erase j)) hε_pos hε_lim
    have h0:2*(0:ℝ)+2*((L.card:ℝ)*M0^2)*0=0:=by ring
    rw[←h0]
    exact(tendsto_const_nhds.mul hlim_h).add (tendsto_const_nhds.mul hlim_v)
  exact zCf hΩ hK1_cpt hK1_sub
   (Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul hφ2_sm.continuousOn).sub hφ.continuousOn))
   (fun z _=>(Real.exp_pos _).le) hF_lim_L2 hFk_L2 hF_lim_zero hFk_zero hL2_lim
 exact le_of_tendsto_of_tendsto' hlim_LHS (hlim_RHS1.add (tendsto_const_nhds.mul hlim_RHS2)) hest_k
lemma zEu {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 {Φ ψ φ:E n→ ℝ}(hΦ:ContDiffOn ℝ ∞ Φ Ω)(hψ:ContDiffOn ℝ ∞ ψ Ω)(hφ:ContDiffOn ℝ ∞ φ Ω)
 (hψ_nn:∀z∈Ω,0≤ ψ z)
 (hlevi_lb:∀z∈Ω,∀v:E n,
 (1+2*∑j:Fin n,‖zAb j (fun w=>(ψ w:ℂ)) z‖^2)*‖v‖^2≤ levi φ z v/4)
 {m:ℕ}
 {η:ℕ→ E n→ ℝ}
 (hη_props:∀k:ℕ,ContDiff ℝ ∞ (η k)∧HasCompactSupport (η k)∧tsupport (η k)⊆Ω∧
 (∀z,0≤ η k z∧η k z≤ 1)∧
 (∀z∈Ω,Φ z≤ (k:ℝ)→ η k z=1)∧
 (∀z∈Ω,(k:ℝ)+1≤ Φ z→ η k z=0))
 (hη_dbar:∀k:ℕ,m+2≤ k→ ∀z∈Ω,
 (∑j:Fin n,‖zAa j (fun w=>(η k w:ℂ)) z‖^2)≤ Qa (ψ z))
 {r:ℕ}(hr:1≤ r)
 (hBH:∀(u:Form n),(∀J,ContDiff ℝ ∞ (u J))→ (∀J,HasCompactSupport (u J))→
 (∀J,tsupport (u J)⊆Ω)→
 (∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=r+1),
 ∫z in Ω,‖zAd r u L z‖^2*Qa (-φ z))+
 (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
 ∫z in Ω,‖zAg φ r u M z‖^2*Qa (-φ z))=
 (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
 ∑j:Fin n,∫z in Ω,‖zAa j (u J) z‖^2*Qa (-φ z))+
 (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
 ∫z in Ω,(levi φ z (zAq u M z)/4)*Qa (-φ z)))
 {u g a:Form n}
 (hu_L2:zBr Ω (fun z=>φ z-ψ z) r u)
 (hg_L2:zBr Ω φ (r+1) g)
 (ha_L2:zBr Ω (fun z=>φ z-2*ψ z) (r-1) a)
 (hdbar:zBm Ω r u g)
 (hadj:zAr Ω (fun z=>φ z-2*ψ z) (fun z=>φ z-ψ z) r u a) :
 (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
 ∫z in Ω,‖u J z‖^2*Qa (-φ z))≤
 (∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=r+1),
 ∫z in Ω,‖g L z‖^2*Qa (-φ z))+
 2*(∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
 ∫z in Ω,‖a M z‖^2*Qa (-(φ z-2*ψ z))):=by
 let φ1:E n→ ℝ:=fun z=>φ z-2*ψ z
 let φ2:E n→ ℝ:=fun z=>φ z-ψ z
 have hφ1_sm:ContDiffOn ℝ ∞ φ1 Ω:=hφ.sub (contDiffOn_const.mul hψ)
 have hφ2_sm:ContDiffOn ℝ ∞ φ2 Ω:=hφ.sub hψ
 let idx:ℕ→ ℕ:=fun k=>m+2+k
 let u_k:ℕ→ Form n:=fun k J z=>(η (idx k) z:ℂ)*u J z
 let g_k:ℕ→ Form n:=fun k L z=>
  if L.card=r+1 then
   (η (idx k) z:ℂ)*g L z+
    ∑j∈L,sgn j L*zAa j (fun w=>(η (idx k) w:ℂ)) z*u (L.erase j) z
  else 0
 let a_k:ℕ→ Form n:=fun k M z=>
  if M.card=r-1 then
   (η (idx k) z:ℂ)*a M z -
    (Qa (-ψ z):ℂ)*
     ∑j∈Finset.univ.filter (fun j=>j ∉ M),
      sgn j (insert j M)*zAb j (fun w=>(η (idx k) w:ℂ)) z*u (insert j M) z
  else 0
 have hcut_L2:∀{w_fn:E n→ ℝ} {F:E n→ ℂ} {c:E n→ ℂ} {K:Set (E n)},
   ContinuousOn w_fn Ω→ IsCompact K→ K⊆Ω→
   MemLp (fun z=>F z*(Qa (-w_fn z/2):ℂ)) 2 (volume.restrict Ω)→
   Continuous c→ (∀z,z ∉ K→ c z=0)→
   MemLp (fun z=>c z*F z) 2 (volume.restrict Ω):=by
  intro w_fn F c K hw hK hKΩ hF hc hc0
  obtain⟨B,hB_nn,hB_le⟩:∃B:ℝ,0≤ B∧∀z∈K,‖c z*(Qa (w_fn z/2):ℂ)‖≤ B:=by
   rcases K.eq_empty_or_nonempty with rfl | hne
   ·exact⟨0,le_rfl,fun _ h=>absurd h (notMem_empty _)⟩
   ·have hcont:ContinuousOn (fun z=>‖c z*(Qa (w_fn z/2):ℂ)‖) K:=
     ((hc.continuousOn.mono hKΩ).mul
      (Complex.ofRealCLM.continuous.comp_continuousOn
       (Real.continuous_exp.comp_continuousOn ((hw.mono hKΩ).div_const 2)))).norm
    obtain⟨z0,_,hmax⟩:=hK.exists_isMaxOn hne hcont
    exact⟨max 0 ‖c z0*(Qa (w_fn z0/2):ℂ)‖,le_max_left _ _,
     fun z hz=>le_trans (hmax hz) (le_max_right _ _)⟩
  have hmeas:AEStronglyMeasurable (fun z=>c z*F z) (volume.restrict Ω):=by
   have hfactor:EqOn (fun z=>c z*F z)
     (fun z=>(c z*(Qa (w_fn z/2):ℂ))*(F z*(Qa (-w_fn z/2):ℂ))) Ω:=by
    intro z _
    dsimp only
    rw[show (c z*(Qa (w_fn z/2):ℂ))*(F z*(Qa (-w_fn z/2):ℂ))=
     c z*F z*((Qa (w_fn z/2):ℂ)*(Qa (-w_fn z/2):ℂ)) by ring]
    rw[←Complex.ofReal_mul,←Real.exp_add,show w_fn z/2+ -w_fn z/2=0 by ring,
     Real.exp_zero,Complex.ofReal_one,mul_one]
   have hc_m:AEStronglyMeasurable (fun z=>c z*(Qa (w_fn z/2):ℂ)) (volume.restrict Ω):=
    (hc.continuousOn.mul (Complex.ofRealCLM.continuous.comp_continuousOn
     (Real.continuous_exp.comp_continuousOn (hw.div_const 2)))).aestronglyMeasurable hΩ.measurableSet
   exact(hc_m.mul hF.aestronglyMeasurable).congr (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz=>(hfactor hz).symm)
  refine(hF.const_smul B).mono hmeas ?_
  filter_upwards[ae_restrict_mem hΩ.measurableSet]with z hz
  by_cases hzK:z∈K
  ·have hfac:c z*F z=(c z*(Qa (w_fn z/2):ℂ))*(F z*(Qa (-w_fn z/2):ℂ)):=by
    rw[show (c z*(Qa (w_fn z/2):ℂ))*(F z*(Qa (-w_fn z/2):ℂ))=
     c z*F z*((Qa (w_fn z/2):ℂ)*(Qa (-w_fn z/2):ℂ)) by ring]
    rw[←Complex.ofReal_mul,←Real.exp_add,show w_fn z/2+ -w_fn z/2=0 by ring,
     Real.exp_zero,Complex.ofReal_one,mul_one]
   rw[Pi.smul_apply,hfac,norm_mul,norm_smul,Real.norm_of_nonneg hB_nn]
   exact mul_le_mul_of_nonneg_right (hB_le z hzK) (norm_nonneg _)
  ·simp[Pi.smul_apply,hc0 z hzK]; positivity
 have hest_k:∀k:ℕ,
   (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
     ∫z in Ω,‖u_k k J z‖^2*Qa (-φ z))≤
   (∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=r+1),
     ∫z in Ω,‖g_k k L z‖^2*Qa (-φ z))+
   2*(∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
     ∫z in Ω,‖a_k k M z‖^2*Qa (-φ1 z)):=by
  intro k
  have hp:=hη_props (idx k)
  let Kk:Set (E n):=tsupport (η (idx k))
  have hKk_cpt:IsCompact Kk:=hp.2.1
  have hKk_sub:Kk⊆Ω:=hp.2.2.1
  have hη_zero:∀z,z ∉ Kk→ η (idx k) z=0:=fun z hz=>image_eq_zero_of_notMem_tsupport hz
  have hηc_sm:ContDiff ℝ ∞ (fun w=>(η (idx k) w:ℂ)):=Complex.ofRealCLM.contDiff.comp hp.1
  have hdbar_η_cont:∀j:Fin n,Continuous (zAa j (fun w=>(η (idx k) w:ℂ))):=fun j=>
   (((Qb ℝ ℂ (eVec j)).continuous.comp (hηc_sm.continuous_fderiv (by simp))).add
    (continuous_const.mul ((Qb ℝ ℂ (fVec j)).continuous.comp
     (hηc_sm.continuous_fderiv (by simp))))).div_const 2
  have hdel_η_cont:∀j:Fin n,Continuous (zAb j (fun w=>(η (idx k) w:ℂ))):=fun j=>
   (((Qb ℝ ℂ (eVec j)).continuous.comp (hηc_sm.continuous_fderiv (by simp))).sub
    (continuous_const.mul ((Qb ℝ ℂ (fVec j)).continuous.comp
     (hηc_sm.continuous_fderiv (by simp))))).div_const 2
  have hdbar_η_zero:∀j z,z ∉ Kk→ zAa j (fun w=>(η (idx k) w:ℂ)) z=0:=by
   intro j z hz
   have hzero:η (idx k)=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hz
   have hczero:(fun w=>(η (idx k) w:ℂ))=ᶠ[𝓝 z] 0:=hzero.mono fun w hw=>by simp[hw]
   have hfd:fderiv ℝ (fun w=>(η (idx k) w:ℂ)) z=0:=by rw[hczero.fderiv_eq]; simp
   simp[zAj,hfd]
  have hdel_η_zero:∀j z,z ∉ Kk→ zAb j (fun w=>(η (idx k) w:ℂ)) z=0:=by
   intro j z hz
   have hzero:η (idx k)=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hz
   have hczero:(fun w=>(η (idx k) w:ℂ))=ᶠ[𝓝 z] 0:=hzero.mono fun w hw=>by simp[hw]
   have hfd:fderiv ℝ (fun w=>(η (idx k) w:ℂ)) z=0:=by rw[hczero.fderiv_eq]; simp
   simp[zAb,hfd]
  have huk_L2:∀J,MemLp (u_k k J) 2 (volume.restrict Ω):=fun J=>
   hcut_L2 hφ2_sm.continuousOn hKk_cpt hKk_sub (hu_L2.1 J) hηc_sm.continuous fun z hz=>by simp[hη_zero z hz]
  have huk_zero:∀J z,z ∉ Kk→ u_k k J z=0:=fun J z hz=>by simp[u_k,hη_zero z hz]
  have hgk_L2:∀L,MemLp (g_k k L) 2 (volume.restrict Ω):=fun L=>by
   by_cases hL:L.card=r+1
   ·simp only[g_k,hL,↓reduceIte]
    refine(hcut_L2 hφ.continuousOn hKk_cpt hKk_sub (hg_L2.1 L) hηc_sm.continuous
     fun z hz=>by simp[hη_zero z hz]).add ?_
    refine memLp_finsetSum L fun j _=>?_
    exact hcut_L2 hφ2_sm.continuousOn hKk_cpt hKk_sub (hu_L2.1 _)
     (continuous_const.mul (hdbar_η_cont j)) fun z hz=>by simp[hdbar_η_zero j z hz]
   ·simp[g_k,hL]
  have hgk_zero:∀L z,z ∉ Kk→ g_k k L z=0:=fun L z hz=>by
   by_cases hL:L.card=r+1
   ·simp only[g_k,hL,↓reduceIte,hη_zero z hz,Complex.ofReal_zero,zero_mul,zero_add]
    exact Finset.sum_eq_zero fun j _=>by simp[hdbar_η_zero j z hz]
   ·simp[g_k,hL]
  have hak_L2:∀M,MemLp (a_k k M) 2 (volume.restrict Ω):=fun M=>by
   by_cases hM:M.card=r-1
   ·simp only[a_k,hM,↓reduceIte]
    have h1:=hcut_L2 hφ1_sm.continuousOn hKk_cpt hKk_sub (ha_L2.1 M) hηc_sm.continuous
     fun z hz=>by simp[hη_zero z hz]
    have h2:MemLp (fun z=>(Qa (-ψ z):ℂ)*∑j∈Finset.univ.filter (fun j=>j ∉ M),
      sgn j (insert j M)*zAb j (fun w=>(η (idx k) w:ℂ)) z*u (insert j M) z) 2 (volume.restrict Ω):=by
     have heq:(fun z=>(Qa (-ψ z):ℂ)*∑j∈Finset.univ.filter (fun j=>j ∉ M),
       sgn j (insert j M)*zAb j (fun w=>(η (idx k) w:ℂ)) z*u (insert j M) z)=
       fun z=>∑j∈Finset.univ.filter (fun j=>j ∉ M),
        (if z∈Ω then (Qa (-ψ z):ℂ)*sgn j (insert j M)*zAb j (fun w=>(η (idx k) w:ℂ)) z else 0)*
        u (insert j M) z:=by
      funext z; simp only[Finset.mul_sum]
      refine Qd rfl fun j _=>?_
      by_cases hz:z∈Ω
      ·simp[hz]; ring
      ·simp[hz,hdel_η_zero j z (fun hm=>hz (hKk_sub hm))]
     rw[heq]
     refine memLp_finsetSum _ fun j _=>?_
     have hc_cont:Continuous (fun z=>if z∈Ω then (Qa (-ψ z):ℂ)*sgn j (insert j M)*
       zAb j (fun w=>(η (idx k) w:ℂ)) z else 0):=by
      refine continuous_iff_continuousAt.mpr fun z=>?_
      by_cases hz:z∈Ω
      ·have hev:(fun w=>if w∈Ω then (Qa (-ψ w):ℂ)*sgn j (insert j M)*
         zAb j (fun y=>(η (idx k) y:ℂ)) w else 0)=ᶠ[𝓝 z]
         fun w=>(Qa (-ψ w):ℂ)*sgn j (insert j M)*zAb j (fun y=>(η (idx k) y:ℂ)) w:=by
        filter_upwards[hΩ.mem_nhds hz]with w hw; simp[hw]
       rw[continuousAt_congr hev]
       exact(((Complex.ofRealCLM.continuous.continuousAt.comp
        (Real.continuous_exp.continuousAt.comp (hψ.contDiffAt (hΩ.mem_nhds hz)).continuousAt.neg)).mul
        continuousAt_const).mul (hdel_η_cont j).continuousAt)
      ·have hnot:z ∉ Kk:=fun hm=>hz (hKk_sub hm)
       have hev:(fun w=>if w∈Ω then (Qa (-ψ w):ℂ)*sgn j (insert j M)*
         zAb j (fun y=>(η (idx k) y:ℂ)) w else 0)=ᶠ[𝓝 z] 0:=by
        filter_upwards[hKk_cpt.isClosed.isOpen_compl.mem_nhds hnot]with w hw
        by_cases hwΩ:w∈Ω<;> simp[hwΩ,hdel_η_zero j w hw]
       rw[continuousAt_congr hev]; exact continuousAt_const
     exact hcut_L2 hφ2_sm.continuousOn hKk_cpt hKk_sub (hu_L2.1 _) hc_cont
      fun z hz=>by by_cases hzΩ:z∈Ω<;> simp[hzΩ,hdel_η_zero j z hz]
    exact h1.sub h2
   ·simp[a_k,hM]
  have hak_zero:∀M z,z ∉ Kk→ a_k k M z=0:=fun M z hz=>by
   by_cases hM:M.card=r-1
   ·simp only[a_k,hM,↓reduceIte,hη_zero z hz,Complex.ofReal_zero,zero_mul,zero_sub,neg_eq_zero]
    rw[Finset.sum_eq_zero fun j _=>by simp[hdel_η_zero j z hz],mul_zero]
   ·simp[a_k,hM]
  have hdbar_k:zBm Ω r (u_k k) (g_k k):=by
   intro L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
   let ϕ':E n→ ℂ:=fun z=>(η (idx k) z:ℂ)*ϕ z
   have hϕ'_sm:ContDiff ℝ ∞ ϕ':=hηc_sm.mul hϕ_sm
   have hϕ'_supp:HasCompactSupport ϕ':=hϕ_supp.mul_left
   have hϕ'_tsupp:tsupport ϕ' ⊆Ω:=subset_trans tsupport_mul_subset_right hϕ_tsupp
   have hdist:=hdbar L hL ϕ' hϕ'_sm hϕ'_supp hϕ'_tsupp
   have hprod:∀j z,zAa j ϕ' z=
     zAa j (fun w=>(η (idx k) w:ℂ)) z*ϕ z+(η (idx k) z:ℂ)*zAa j ϕ z:=fun j z=>
    zBf j (hηc_sm.differentiable (by simp) z) (hϕ_sm.differentiable (by simp) z)
   have hint_u:∀(F:E n→ ℂ) (c:E n→ ℂ),
     MemLp F 2 (volume.restrict Ω)→ Continuous c→ HasCompactSupport c→ tsupport c⊆Ω→
     IntegrableOn (fun z=>F z*c z) Ω volume:=by
    intro F c hF hc hcsupp hctsupp
    have hcL2:MemLp c 2 (volume.restrict Ω):=
     (hc.memLp_of_hasCompactSupport hcsupp).restrict Ω
    exact hF.integrable_mul hcL2
   have hL_eq:(∫z in Ω,g_k k L z*ϕ z)=
     (∫z in Ω,g L z*ϕ' z)+
     ∑j∈L,sgn j L*∫z in Ω,u (L.erase j) z*(zAa j (fun w=>(η (idx k) w:ℂ)) z*ϕ z):=by
    have hi1:IntegrableOn (fun z=>g L z*ϕ' z) Ω volume:=by
     have hg_cut:MemLp (fun z=>(η (idx k) z:ℂ)*g L z) 2 (volume.restrict Ω):=
      hcut_L2 hφ.continuousOn hKk_cpt hKk_sub (hg_L2.1 L) hηc_sm.continuous fun z hz=>by simp[hη_zero z hz]
     exact(hint_u _ ϕ hg_cut hϕ_sm.continuous hϕ_supp hϕ_tsupp).congr_fun
      (fun z _=>by simp[ϕ']; ring) hΩ.measurableSet
    have hi2:∀j∈L,IntegrableOn (fun z=>sgn j L*(u (L.erase j) z*
      (zAa j (fun w=>(η (idx k) w:ℂ)) z*ϕ z))) Ω volume:=fun j _=>by
     have hu_cut:MemLp (fun z=>zAa j (fun w=>(η (idx k) w:ℂ)) z*u (L.erase j) z) 2 (volume.restrict Ω):=
      hcut_L2 hφ2_sm.continuousOn hKk_cpt hKk_sub (hu_L2.1 _) (hdbar_η_cont j) (hdbar_η_zero j)
     exact((hint_u _ ϕ hu_cut hϕ_sm.continuous hϕ_supp hϕ_tsupp).congr_fun
      (fun z _=>by ring) hΩ.measurableSet).const_mul _
    have heq_f:EqOn (fun z=>g_k k L z*ϕ z)
      (fun z=>g L z*ϕ' z+∑j∈L,sgn j L*(u (L.erase j) z*
       (zAa j (fun w=>(η (idx k) w:ℂ)) z*ϕ z))) Ω:=by
     intro z _
     simp only[g_k,hL,↓reduceIte,add_mul,Finset.sum_mul,ϕ']
     congr 1; · ring
     ·refine Qd rfl fun j _=>by ring
    rw[setIntegral_congr_fun hΩ.measurableSet heq_f,integral_add hi1 (integrable_finsetSum L hi2),
     integral_finsetSum L hi2]
    congr 1; refine Qd rfl fun j _=>by rw[integral_const_mul]
   have hR_eq:∀j∈L,
     (∫z in Ω,u (L.erase j) z*zAa j ϕ' z)=
     (∫z in Ω,u (L.erase j) z*(zAa j (fun w=>(η (idx k) w:ℂ)) z*ϕ z))+
     (∫z in Ω,u_k k (L.erase j) z*zAa j ϕ z):=fun j _=>by
    have hiA:IntegrableOn (fun z=>u (L.erase j) z*(zAa j (fun w=>(η (idx k) w:ℂ)) z*ϕ z)) Ω volume:=by
     have hu_cut:=hcut_L2 hφ2_sm.continuousOn hKk_cpt hKk_sub (hu_L2.1 (L.erase j)) (hdbar_η_cont j) (hdbar_η_zero j)
     exact(hint_u _ ϕ hu_cut hϕ_sm.continuous hϕ_supp hϕ_tsupp).congr_fun (fun z _=>by ring) hΩ.measurableSet
    have hdbϕ_cont:Continuous (zAa j ϕ):=
     (((Qb ℝ ℂ (eVec j)).continuous.comp (hϕ_sm.continuous_fderiv (by simp))).add
      (continuous_const.mul ((Qb ℝ ℂ (fVec j)).continuous.comp
       (hϕ_sm.continuous_fderiv (by simp))))).div_const 2
    have hdbϕ_tsupp:tsupport (zAa j ϕ)⊆tsupport ϕ:=
     closure_minimal (fun z hz=>by
      by_contra hnot
      have hz0:ϕ=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hnot
      have hfd:fderiv ℝ ϕ z=0:=by rw[hz0.fderiv_eq]; simp
      exact hz (by simp[zAj,hfd])) isClosed_closure
    have hdbϕ_supp:HasCompactSupport (zAa j ϕ):=
     Qf hϕ_supp (subset_trans (subset_tsupport _) hdbϕ_tsupp)
    have hiB:IntegrableOn (fun z=>u_k k (L.erase j) z*zAa j ϕ z) Ω volume:=
     hint_u _ _ (huk_L2 _) hdbϕ_cont hdbϕ_supp (subset_trans hdbϕ_tsupp hϕ_tsupp)
    rw[←integral_add hiA hiB]
    refine setIntegral_congr_fun hΩ.measurableSet fun z _=>by rw[hprod j z]; simp only[u_k]; ring
   rw[hL_eq,hdist,Qd rfl fun j hj=>by rw[hR_eq j hj,mul_add],Finset.sum_add_distrib]
   ring
  have hadj_k:zAr Ω φ1 φ2 r (u_k k) (a_k k):=by
   intro w hw_sm hw_supp hw_tsupp hw_deg
   let w':Form n:=fun M z=>(η (idx k) z:ℂ)*w M z
   have hw'_sm:∀M,ContDiff ℝ ∞ (w' M):=fun M=>hηc_sm.mul (hw_sm M)
   have hw'_supp:∀M,HasCompactSupport (w' M):=fun M=>(hw_supp M).mul_left
   have hw'_tsupp:∀M,tsupport (w' M)⊆Ω:=fun M=>subset_trans tsupport_mul_subset_right (hw_tsupp M)
   have hw'_deg:∀M,M.card≠r-1→ w' M=0:=fun M hne=>by funext z; simp[w',hw_deg M hne]
   have hrel:=hadj w' hw'_sm hw'_supp hw'_tsupp hw'_deg
   have hdbar_w':∀J:Finset (Fin n),J.card=r→ ∀z:E n,
     zAd (r-1) w' J z=(η (idx k) z:ℂ)*zAd (r-1) w J z+
      ∑j∈J,sgn j J*zAa j (fun y=>(η (idx k) y:ℂ)) z*w (J.erase j) z:=by
    intro J hJ z
    have hcard':J.card=r-1+1:=by omega
    simp only[zAd,hcard',↓reduceIte,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Qd rfl fun j _=>?_
    rw[show zAa j (w' (J.erase j)) z=
     zAa j (fun y=>(η (idx k) y:ℂ)) z*w (J.erase j) z+
      (η (idx k) z:ℂ)*zAa j (w (J.erase j)) z from
     zBf j (hηc_sm.differentiable (by simp) z) ((hw_sm _).differentiable (by simp) z)]
    ring
   have hint_cw:∀{F:E n→ ℂ} {c:E n→ ℂ} {wt:E n→ ℝ} {Kc:Set (E n)},
     ContinuousOn wt Ω→ IsCompact Kc→ Kc⊆Ω→
     MemLp (fun z=>F z*(Qa (-wt z/2):ℂ)) 2 (volume.restrict Ω)→
     ContinuousOn c Ω→ (∀z,z ∉ Kc→ c z=0)→
     IntegrableOn (fun z=>c z*conj (F z)*(Qa (-wt z):ℂ)) Ω volume:=by
    intro F c wt Kc hwt hKc hKcΩ hF hc hc0
    have hc_L2:MemLp (fun z=>c z*(Qa (-wt z/2):ℂ)) 2 (volume.restrict Ω):=by
     have hc_ext:Continuous (fun z=>if z∈Ω then c z*(Qa (-wt z/2):ℂ) else 0):=by
      refine continuous_iff_continuousAt.mpr fun z=>?_
      by_cases hz:z∈Ω
      ·have hev:(fun y=>if y∈Ω then c y*(Qa (-wt y/2):ℂ) else 0)=ᶠ[𝓝 z]
         fun y=>c y*(Qa (-wt y/2):ℂ):=by
        filter_upwards[hΩ.mem_nhds hz]with y hy; simp[hy]
       rw[continuousAt_congr hev]
       exact(hc.continuousAt (hΩ.mem_nhds hz)).mul (Complex.ofRealCLM.continuous.continuousAt.comp
        (Real.continuous_exp.continuousAt.comp ((hwt.continuousAt (hΩ.mem_nhds hz)).neg.div_const 2)))
      ·have hnot:z ∉ Kc:=fun hm=>hz (hKcΩ hm)
       have hev:(fun y=>if y∈Ω then c y*(Qa (-wt y/2):ℂ) else 0)=ᶠ[𝓝 z] 0:=by
        filter_upwards[hKc.isClosed.isOpen_compl.mem_nhds hnot]with y hy
        by_cases hyΩ:y∈Ω<;> simp[hyΩ,hc0 y hy]
       rw[continuousAt_congr hev]; exact continuousAt_const
     have hc_supp:HasCompactSupport (fun z=>if z∈Ω then c z*(Qa (-wt z/2):ℂ) else 0):=
      Qf hKc fun z hz=>by
       by_contra hnot; refine hz ?_; by_cases hzΩ:z∈Ω<;> simp[hzΩ,hc0 z hnot]
     exact((hc_ext.memLp_of_hasCompactSupport hc_supp).restrict Ω).ae_eq
      (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz=>by simp[hz])
    have hF_conj:MemLp (fun z=>conj (F z)*(Qa (-wt z/2):ℂ)) 2 (volume.restrict Ω):=by
     have hm:AEStronglyMeasurable (fun z=>conj (F z)*(Qa (-wt z/2):ℂ)) (volume.restrict Ω):=
      (Complex.continuous_conj.comp_aestronglyMeasurable hF.aestronglyMeasurable).congr
       (Eventually.of_forall fun z=>by
        change conj (F z*(Qa (-wt z/2):ℂ))=conj (F z)*(Qa (-wt z/2):ℂ)
        rw[map_mul,Complex.conj_ofReal])
     refine hF.mono hm (Eventually.of_forall fun z=>?_)
     simp
    refine(hc_L2.integrable_mul hF_conj).congr (ae_restrict_of_forall_mem hΩ.measurableSet fun z _=>?_)
    change (c z*(Qa (-wt z/2):ℂ))*(conj (F z)*(Qa (-wt z/2):ℂ))=
     c z*conj (F z)*(Qa (-wt z):ℂ)
    rw[show (c z*(Qa (-wt z/2):ℂ))*(conj (F z)*(Qa (-wt z/2):ℂ))=
     c z*conj (F z)*((Qa (-wt z/2):ℂ)*(Qa (-wt z/2):ℂ)) by ring]
    rw[←Complex.ofReal_mul,←Real.exp_add,show -wt z/2+ -wt z/2= -wt z by ring]
   have hLHS_rel_eq :
     (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
      ∫z in Ω,zAd (r-1) w' J z*conj (u J z)*(Qa (-φ2 z):ℂ))=
     (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
      ∫z in Ω,zAd (r-1) w J z*conj (u_k k J z)*(Qa (-φ2 z):ℂ))+
     (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
      ∑j∈J,∫z in Ω,sgn j J*zAa j (fun y=>(η (idx k) y:ℂ)) z*
       w (J.erase j) z*conj (u J z)*(Qa (-φ2 z):ℂ)):=by
    rw[←Finset.sum_add_distrib]
    refine Qd rfl fun J hJ=>?_
    have hcard:J.card=r:=(Finset.mem_filter.mp hJ).2
    have hdbw_cont:Continuous (zAd (r-1) w J):=by
     have hcard':J.card=r-1+1:=by omega
     have heq:zAd (r-1) w J=fun z=>∑j∈J,sgn j J*zAa j (w (J.erase j)) z:=by
      funext z; simp[zAd,hcard']
     rw[heq]
     refine continuous_finsetSum J fun j _=>continuous_const.mul ?_
     exact(((Qb ℝ ℂ (eVec j)).continuous.comp ((hw_sm _).continuous_fderiv (by simp))).add
      (continuous_const.mul ((Qb ℝ ℂ (fVec j)).continuous.comp
       ((hw_sm _).continuous_fderiv (by simp))))).div_const 2
    have hi1:IntegrableOn (fun z=>zAd (r-1) w J z*conj (u_k k J z)*(Qa (-φ2 z):ℂ)) Ω volume:=by
     have h0:=hint_cw hφ2_sm.continuousOn hKk_cpt hKk_sub (hu_L2.1 J) (hηc_sm.continuous.mul hdbw_cont).continuousOn
      fun z hz=>by simp[hη_zero z hz]
     refine h0.congr (ae_restrict_of_forall_mem hΩ.measurableSet fun z _=>?_)
     change ((η (idx k) z:ℂ)*zAd (r-1) w J z)*conj (u J z)*(Qa (-φ2 z):ℂ)=
      zAd (r-1) w J z*conj ((η (idx k) z:ℂ)*u J z)*(Qa (-φ2 z):ℂ)
     rw[map_mul,Complex.conj_ofReal]; ring
    have hi2:∀j∈J,IntegrableOn (fun z=>sgn j J*zAa j (fun y=>(η (idx k) y:ℂ)) z*
      w (J.erase j) z*conj (u J z)*(Qa (-φ2 z):ℂ)) Ω volume:=fun j _=>
     hint_cw hφ2_sm.continuousOn hKk_cpt hKk_sub (hu_L2.1 J)
      (((continuous_const.mul (hdbar_η_cont j)).mul (hw_sm _).continuous).continuousOn)
      fun z hz=>by simp[hdbar_η_zero j z hz]
    rw[←integral_finsetSum J hi2,←integral_add hi1 (integrable_finsetSum J hi2)]
    refine setIntegral_congr_fun hΩ.measurableSet fun z _=>?_
    rw[hdbar_w' J hcard z]
    simp only[u_k,map_mul,Complex.conj_ofReal,add_mul,Finset.sum_mul]
    congr 1; ring
   have hcross_bij :
     (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
      ∑j∈J,∫z in Ω,sgn j J*zAa j (fun y=>(η (idx k) y:ℂ)) z*
       w (J.erase j) z*conj (u J z)*(Qa (-φ2 z):ℂ))=
     ∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
      ∑j∈Finset.univ.filter (fun j=>j ∉ M),
       ∫z in Ω,sgn j (insert j M)*zAa j (fun y=>(η (idx k) y:ℂ)) z*
        w M z*conj (u (insert j M) z)*(Qa (-φ2 z):ℂ):=by
    rw[Finset.sum_sigma',Finset.sum_sigma']
    refine Finset.sum_nbij (fun p=>⟨p.1.erase p.2,p.2⟩) ?_ ?_ ?_ ?_
    ·intro p hp
     simp only[Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and]at hp ⊢
     exact⟨by rw[Finset.card_erase_of_mem hp.2,hp.1],Finset.notMem_erase _ _⟩
    ·intro p1 hp1 p2 hp2 heq
     simp only[Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and]at hp1 hp2
     have h2:p1.2=p2.2:=by simpa using congrArg Sigma.snd heq
     have h1e:p1.1.erase p1.2=p2.1.erase p2.2:=by simpa using congrArg Sigma.fst heq
     have h1:p1.1=p2.1:=by
      have:=congrArg (fun S=>insert p1.2 S) h1e
      rw[Finset.insert_erase hp1.2,h2,Finset.insert_erase hp2.2]at this; exact this
     exact Sigma.ext h1 (heq_of_eq h2)
    ·intro q hq
     simp only[Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and]at hq
     refine⟨⟨insert q.2 q.1,q.2⟩,?_,?_⟩
     ·simp only[Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and]
      exact⟨by rw[Finset.card_insert_of_notMem hq.2,hq.1]; omega,Finset.mem_insert_self _ _⟩
     ·exact Sigma.ext (Finset.erase_insert hq.2) (heq_of_eq rfl)
    ·intro p hp
     simp only[Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and]at hp
     rw[Finset.insert_erase hp.2]
   have hRHS_goal :
     (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
      ∫z in Ω,w M z*conj (a_k k M z)*(Qa (-φ1 z):ℂ))=
     (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
      ∫z in Ω,w' M z*conj (a M z)*(Qa (-φ1 z):ℂ)) -
     (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
      ∑j∈Finset.univ.filter (fun j=>j ∉ M),
       ∫z in Ω,sgn j (insert j M)*zAa j (fun y=>(η (idx k) y:ℂ)) z*
        w M z*conj (u (insert j M) z)*(Qa (-φ2 z):ℂ)):=by
    rw[←Finset.sum_sub_distrib]
    refine Qd rfl fun M hM=>?_
    have hcard:M.card=r-1:=(Finset.mem_filter.mp hM).2
    have hi1:IntegrableOn (fun z=>w' M z*conj (a M z)*(Qa (-φ1 z):ℂ)) Ω volume:=
     hint_cw hφ1_sm.continuousOn hKk_cpt hKk_sub (ha_L2.1 M) (hw'_sm M).continuous.continuousOn
      fun z hz=>by simp[w',hη_zero z hz]
    have hi2:∀j∈Finset.univ.filter (fun j=>j ∉ M),
      IntegrableOn (fun z=>sgn j (insert j M)*zAa j (fun y=>(η (idx k) y:ℂ)) z*
       w M z*conj (u (insert j M) z)*(Qa (-φ2 z):ℂ)) Ω volume:=fun j _=>
     hint_cw hφ2_sm.continuousOn hKk_cpt hKk_sub (hu_L2.1 _)
      (((continuous_const.mul (hdbar_η_cont j)).mul (hw_sm M).continuous).continuousOn)
      fun z hz=>by simp[hdbar_η_zero j z hz]
    rw[←integral_finsetSum _ hi2,←integral_sub hi1 (integrable_finsetSum _ hi2)]
    refine setIntegral_congr_fun hΩ.measurableSet fun z _=>?_
    simp only[a_k,hcard,↓reduceIte,w',map_sub,map_mul,map_sum,Complex.conj_ofReal,zCi,
     sub_mul,mul_sub,Finset.mul_sum,Finset.sum_mul]
    congr 1; · ring
    ·refine Qd rfl fun j _=>?_
     have hcd:conj (zAb j (fun y=>(η (idx k) y:ℂ)) z)=zAa j (fun y=>(η (idx k) y:ℂ)) z:=by
      have:=congrArg (starRingEnd ℂ) (zCj j (hp.1.differentiable (by simp) z))
      simpa[starRingEnd_self_apply] using this.symm
     rw[hcd]
     have hexp:(Qa (-ψ z):ℂ)*(Qa (-φ1 z):ℂ)=(Qa (-φ2 z):ℂ):=by
      rw[←Complex.ofReal_mul,←Real.exp_add]; congr 2; dsimp only[φ1,φ2]; ring
     calc w M z*((Qa (-ψ z):ℂ)*(sgn j (insert j M)*zAa j (fun y=>(η (idx k) y:ℂ)) z*
        conj (u (insert j M) z)))*(Qa (-φ1 z):ℂ)
       = sgn j (insert j M)*zAa j (fun y=>(η (idx k) y:ℂ)) z*w M z*
        conj (u (insert j M) z)*((Qa (-ψ z):ℂ)*(Qa (-φ1 z):ℂ)):=by ring
      _=_:=by rw[hexp]
   rw[hRHS_goal,←hrel,hLHS_rel_eq,hcross_bij]
   ring
  exact zFg hΩ hKk_cpt hKk_sub hψ hφ hlevi_lb hr hBH
   huk_L2 huk_zero hgk_L2 hgk_zero hak_L2 hak_zero hdbar_k hadj_k
 have hwt_sq_int:∀{wt:E n→ ℝ} {F:E n→ ℂ},
   MemLp (fun z=>F z*(Qa (-wt z/2):ℂ)) 2 (volume.restrict Ω)→
   IntegrableOn (fun z=>‖F z‖^2*Qa (-wt z)) Ω volume:=by
  intro wt F hF
  refine hF.norm.integrable_sq.congr (ae_restrict_of_forall_mem hΩ.measurableSet fun z _=>?_)
  change ‖F z*(Qa (-wt z/2):ℂ)‖^2=‖F z‖^2*Qa (-wt z)
  rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow,
   ←Real.exp_nat_mul]
  congr 2; simp only[Nat.cast_ofNat]; ring
 have hu_φ3_int:∀J,IntegrableOn (fun z=>‖u J z‖^2*Qa (-φ z)) Ω volume:=fun J=>by
  have hmeas_φ3:AEStronglyMeasurable (fun z=>‖u J z‖^2*Qa (-φ z)) (volume.restrict Ω):=by
   have hm:=(hwt_sq_int (hu_L2.1 J)).aestronglyMeasurable.mul
    ((Real.continuous_exp.comp_continuousOn hψ.continuousOn.neg).aestronglyMeasurable hΩ.measurableSet)
   refine hm.congr (ae_restrict_of_forall_mem hΩ.measurableSet fun z _=>?_)
   change (‖u J z‖^2*Qa (-(φ z-ψ z)))*Qa (-ψ z)=‖u J z‖^2*Qa (-φ z)
   rw[mul_assoc,←Real.exp_add]; congr 2; ring
  refine(hwt_sq_int (hu_L2.1 J)).mono' hmeas_φ3 ?_
  filter_upwards[ae_restrict_mem hΩ.measurableSet]with z hz
  rw[Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith[hψ_nn z hz])) (sq_nonneg _)
 have hη_ev1:∀z∈Ω,∀ᶠk in atTop,η (idx k) z=1:=fun z hz=>by
  obtain⟨K,hK⟩:=exists_nat_gt (Φ z)
  refine Filter.eventually_atTop.mpr ⟨K,fun k hk=>?_⟩
  have hle:Φ z≤ (idx k:ℝ):=by
   have:(K:ℝ)≤ (idx k:ℝ):=by exact_mod_cast (show K≤ m+2+k by omega)
   linarith
  exact(hη_props (idx k)).2.2.2.2.1 z hz hle
 have hη_ev_dbar0:∀z∈Ω,∀j:Fin n,∀ᶠk in atTop,
   zAa j (fun w=>(η (idx k) w:ℂ)) z=0:=fun z hz j=>by
  obtain⟨K,hK⟩:=exists_nat_gt (Φ z)
  refine Filter.eventually_atTop.mpr ⟨K,fun k hk=>?_⟩
  have hlt:Φ z< (idx k:ℝ):=by
   have:(K:ℝ)≤ (idx k:ℝ):=by exact_mod_cast (show K≤ m+2+k by omega)
   linarith
  have hev:(fun w=>(η (idx k) w:ℂ))=ᶠ[𝓝 z] fun _=>(1:ℂ):=by
   filter_upwards[hΩ.mem_nhds hz,(hΦ.continuousOn.continuousAt (hΩ.mem_nhds hz)).eventually (Iio_mem_nhds hlt)]with w hw hΦw
   simp[(hη_props (idx k)).2.2.2.2.1 w hw hΦw.le]
  have hfd:fderiv ℝ (fun w=>(η (idx k) w:ℂ)) z=0:=by rw[hev.fderiv_eq]; simp
  simp[zAj,hfd]
 have hη_ev_del0:∀z∈Ω,∀j:Fin n,∀ᶠk in atTop,
   zAb j (fun w=>(η (idx k) w:ℂ)) z=0:=fun z hz j=>by
  filter_upwards[hη_ev_dbar0 z hz j]with k hk
  rw[←zCj j ((hη_props (idx k)).1.differentiable (by simp) z),hk,map_zero]
 have hDCT_LHS :
   Tendsto (fun k=>∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
     ∫z in Ω,‖u_k k J z‖^2*Qa (-φ z)) atTop
    (𝓝 (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
     ∫z in Ω,‖u J z‖^2*Qa (-φ z))):=by
  refine tendsto_finsetSum _ fun J _=>?_
  refine tendsto_integral_of_dominated_convergence (fun z=>‖u J z‖^2*Qa (-φ z)) ?_
   (hu_φ3_int J) ?_ ?_
  ·intro k
   have hm:AEStronglyMeasurable (fun z=>(η (idx k) z)^2*(‖u J z‖^2*Qa (-φ z))) (volume.restrict Ω):=
    (((hη_props (idx k)).1.continuous.pow 2).aestronglyMeasurable).mul (hu_φ3_int J).aestronglyMeasurable
   refine hm.congr (Eventually.of_forall fun z=>?_)
   simp only[u_k,norm_mul,Complex.norm_real,Real.norm_of_nonneg ((hη_props (idx k)).2.2.2.1 z).1,mul_pow]
   ring
  ·intro k
   filter_upwards[ae_restrict_mem hΩ.measurableSet]with z _
   rw[Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
   simp only[u_k,norm_mul,Complex.norm_real,Real.norm_of_nonneg ((hη_props (idx k)).2.2.2.1 z).1,mul_pow]
   have hle1:η (idx k) z^2≤ 1:=by
    have h01:=(hη_props (idx k)).2.2.2.1 z; nlinarith
   calc η (idx k) z^2*‖u J z‖^2*Qa (-φ z)
     = η (idx k) z^2*(‖u J z‖^2*Qa (-φ z)):=by ring
    _≤ 1*(‖u J z‖^2*Qa (-φ z)):=
      mul_le_mul_of_nonneg_right hle1 (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    _=‖u J z‖^2*Qa (-φ z):=one_mul _
  ·filter_upwards[ae_restrict_mem hΩ.measurableSet]with z hz
   refine tendsto_const_nhds.congr' ?_
   filter_upwards[hη_ev1 z hz]with k hk
   simp[u_k,hk]
 have hDCT_RHS1 :
   Tendsto (fun k=>∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=r+1),
     ∫z in Ω,‖g_k k L z‖^2*Qa (-φ z)) atTop
    (𝓝 (∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=r+1),
     ∫z in Ω,‖g L z‖^2*Qa (-φ z))):=by
  refine tendsto_finsetSum _ fun L hL=>?_
  have hcard:L.card=r+1:=(Finset.mem_filter.mp hL).2
  let dom:E n→ ℝ:=fun z=>
   2*(‖g L z‖^2*Qa (-φ z))+
   2*∑j∈L,‖u (L.erase j) z‖^2*Qa (-φ2 z)
  have hdom_int:IntegrableOn dom Ω volume:=
   ((hwt_sq_int (hg_L2.1 L)).const_mul 2).add
    ((integrable_finsetSum L fun j _=>hwt_sq_int (hu_L2.1 (L.erase j))).const_mul 2)
  refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
  ·intro k
   have hgk_m:AEStronglyMeasurable (fun z=>g_k k L z*(Qa (-φ z/2):ℂ)) (volume.restrict Ω):=by
    have h1:AEStronglyMeasurable (fun z=>(η (idx k) z:ℂ)*(g L z*(Qa (-φ z/2):ℂ))) (volume.restrict Ω):=
     (Complex.ofRealCLM.continuous.comp (hη_props (idx k)).1.continuous).aestronglyMeasurable.mul (hg_L2.1 L).aestronglyMeasurable
    have h2:AEStronglyMeasurable (fun z=>∑j∈L,
      (sgn j L*zAa j (fun w=>(η (idx k) w:ℂ)) z*(Qa (-ψ z/2):ℂ))*
       (u (L.erase j) z*(Qa (-φ2 z/2):ℂ))) (volume.restrict Ω):=by
     refine Finset.aestronglyMeasurable_fun_sum L fun j _=>?_
     have hc:ContinuousOn (fun z=>sgn j L*zAa j (fun w=>(η (idx k) w:ℂ)) z*(Qa (-ψ z/2):ℂ)) Ω:=by
      have hηc:ContDiff ℝ ∞ (fun w=>(η (idx k) w:ℂ)):=Complex.ofRealCLM.contDiff.comp (hη_props (idx k)).1
      have hdb:Continuous (zAa j (fun w=>(η (idx k) w:ℂ))):=
       (((Qb ℝ ℂ (eVec j)).continuous.comp (hηc.continuous_fderiv (by simp))).add
        (continuous_const.mul ((Qb ℝ ℂ (fVec j)).continuous.comp
         (hηc.continuous_fderiv (by simp))))).div_const 2
      exact(continuousOn_const.mul hdb.continuousOn).mul
       (Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn (hψ.continuousOn.neg.div_const 2)))
     exact(hc.aestronglyMeasurable hΩ.measurableSet).mul (hu_L2.1 _).aestronglyMeasurable
    refine(h1.add h2).congr (ae_restrict_of_forall_mem hΩ.measurableSet fun z _=>?_)
    change (η (idx k) z:ℂ)*(g L z*(Qa (-φ z/2):ℂ))+
      (∑j∈L,sgn j L*zAa j (fun w=>(η (idx k) w:ℂ)) z*(Qa (-ψ z/2):ℂ)*
       (u (L.erase j) z*(Qa (-φ2 z/2):ℂ)))=
      g_k k L z*(Qa (-φ z/2):ℂ)
    dsimp only[g_k]
    rw[if_pos hcard,add_mul,Finset.sum_mul]
    congr 1
    ·ring
    ·refine Qd rfl fun j _=>?_
     have hexp:(Qa (-ψ z/2):ℂ)*(Qa (-φ2 z/2):ℂ)=(Qa (-φ z/2):ℂ):=by
      rw[←Complex.ofReal_mul,←Real.exp_add]; congr 2; dsimp [φ2]; ring
     calc sgn j L*zAa j (fun w=>(η (idx k) w:ℂ)) z*(Qa (-ψ z/2):ℂ)*
        (u (L.erase j) z*(Qa (-φ2 z/2):ℂ))
       = sgn j L*zAa j (fun w=>(η (idx k) w:ℂ)) z*u (L.erase j) z*
        ((Qa (-ψ z/2):ℂ)*(Qa (-φ2 z/2):ℂ)):=by ring
      _=_:=by rw[hexp]
   refine(hgk_m.norm.pow 2).congr (Eventually.of_forall fun z=>?_)
   change ‖g_k k L z*(Qa (-φ z/2):ℂ)‖^2=‖g_k k L z‖^2*Qa (-φ z)
   rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow,←Real.exp_nat_mul]
   congr 2; simp only[Nat.cast_ofNat]; ring
  ·intro k
   filter_upwards[ae_restrict_mem hΩ.measurableSet]with z hz
   rw[Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
   simp only[g_k,hcard,↓reduceIte]
   set A:=(η (idx k) z:ℂ)*g L z
   set B:=∑j∈L,sgn j L*zAa j (fun w=>(η (idx k) w:ℂ)) z*u (L.erase j) z
   have hAB:‖A+B‖^2≤ 2*‖A‖^2+2*‖B‖^2:=by
    have:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A B) 2
    nlinarith[sq_nonneg (‖A‖-‖B‖)]
   have hA_le:‖A‖^2≤ ‖g L z‖^2:=by
    have h01:=(hη_props (idx k)).2.2.2.1 z
    simp only[A,norm_mul,Complex.norm_real,Real.norm_of_nonneg h01.1,mul_pow]
    have hle1:η (idx k) z^2≤ 1:=by nlinarith[h01.1,h01.2]
    nlinarith[sq_nonneg ‖g L z‖]
   have hB_le:‖B‖^2≤ Qa (ψ z)*∑j∈L,‖u (L.erase j) z‖^2:=by
    have hB1:‖B‖≤ ∑j∈L,‖zAa j (fun w=>(η (idx k) w:ℂ)) z‖*‖u (L.erase j) z‖:=by
     calc ‖B‖≤ ∑j∈L,‖sgn j L*zAa j (fun w=>(η (idx k) w:ℂ)) z*u (L.erase j) z‖:=norm_sum_le _ _
      _=_:=Qd rfl fun j _=>by
        have hs:‖sgn j L‖=1:=by simp[sgn]
        rw[norm_mul,norm_mul,hs,one_mul]
    have hcs:=le_trans (pow_le_pow_left₀ (norm_nonneg _) hB1 2) (Finset.sum_mul_sq_le_sq_mul_sq L _ _)
    have hsub:(∑j∈L,‖zAa j (fun w=>(η (idx k) w:ℂ)) z‖^2)≤ Qa (ψ z):=
     le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L) fun _ _ _=>sq_nonneg _)
      (hη_dbar (idx k) (by dsimp [idx]; omega) z hz)
    exact le_trans hcs (mul_le_mul_of_nonneg_right hsub (Finset.sum_nonneg fun _ _=>sq_nonneg _))
   have hexp_eq:Qa (ψ z)*(∑j∈L,‖u (L.erase j) z‖^2)*Qa (-φ z)=
     ∑j∈L,‖u (L.erase j) z‖^2*Qa (-φ2 z):=by
    rw[mul_right_comm,←Real.exp_add,Finset.mul_sum]
    refine Qd rfl fun j _=>by
     rw[mul_comm]; congr 2; dsimp [φ2]; ring
   have hexp_nn:0≤ Qa (-φ z):=(Real.exp_pos _).le
   dsimp only[dom]
   nlinarith
  ·filter_upwards[ae_restrict_mem hΩ.measurableSet]with z hz
   refine tendsto_const_nhds.congr' ?_
   have hev_all:∀ᶠk in atTop,η (idx k) z=1∧∀j∈L,zAa j (fun w=>(η (idx k) w:ℂ)) z=0:=
    (hη_ev1 z hz).and ((Filter.eventually_all_finset L).mpr fun j _=>hη_ev_dbar0 z hz j)
   filter_upwards[hev_all]with k ⟨hk1,hk0⟩
   have hsum0:∑j∈L,sgn j L*zAa j (fun w=>(η (idx k) w:ℂ)) z*u (L.erase j) z=0:=
    Finset.sum_eq_zero fun j hj=>by simp[hk0 j hj]
   simp[g_k,hcard,hk1,hsum0]
 have hDCT_RHS2 :
   Tendsto (fun k=>∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
     ∫z in Ω,‖a_k k M z‖^2*Qa (-φ1 z)) atTop
    (𝓝 (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
     ∫z in Ω,‖a M z‖^2*Qa (-φ1 z))):=by
  refine tendsto_finsetSum _ fun M hM=>?_
  have hcard:M.card=r-1:=(Finset.mem_filter.mp hM).2
  let dom:E n→ ℝ:=fun z=>
   2*(‖a M z‖^2*Qa (-φ1 z))+
   2*∑j∈Finset.univ.filter (fun j=>j ∉ M),‖u (insert j M) z‖^2*Qa (-φ2 z)
  have hdom_int:IntegrableOn dom Ω volume:=
   ((hwt_sq_int (ha_L2.1 M)).const_mul 2).add
    ((integrable_finsetSum _ fun j _=>hwt_sq_int (hu_L2.1 (insert j M))).const_mul 2)
  refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
  ·intro k
   have hak_m:AEStronglyMeasurable (fun z=>a_k k M z*(Qa (-φ1 z/2):ℂ)) (volume.restrict Ω):=by
    have h1:AEStronglyMeasurable (fun z=>(η (idx k) z:ℂ)*(a M z*(Qa (-φ1 z/2):ℂ))) (volume.restrict Ω):=
     (Complex.ofRealCLM.continuous.comp (hη_props (idx k)).1.continuous).aestronglyMeasurable.mul (ha_L2.1 M).aestronglyMeasurable
    have h2:AEStronglyMeasurable (fun z=>∑j∈Finset.univ.filter (fun j=>j ∉ M),
      (sgn j (insert j M)*zAb j (fun w=>(η (idx k) w:ℂ)) z*(Qa (-ψ z/2):ℂ))*
       (u (insert j M) z*(Qa (-φ2 z/2):ℂ))) (volume.restrict Ω):=by
     refine Finset.aestronglyMeasurable_fun_sum _ fun j _=>?_
     have hc:ContinuousOn (fun z=>sgn j (insert j M)*zAb j (fun w=>(η (idx k) w:ℂ)) z*
       (Qa (-ψ z/2):ℂ)) Ω:=by
      have hηc:ContDiff ℝ ∞ (fun w=>(η (idx k) w:ℂ)):=Complex.ofRealCLM.contDiff.comp (hη_props (idx k)).1
      have hdl:Continuous (zAb j (fun w=>(η (idx k) w:ℂ))):=
       (((Qb ℝ ℂ (eVec j)).continuous.comp (hηc.continuous_fderiv (by simp))).sub
        (continuous_const.mul ((Qb ℝ ℂ (fVec j)).continuous.comp
         (hηc.continuous_fderiv (by simp))))).div_const 2
      exact(continuousOn_const.mul hdl.continuousOn).mul
       (Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn (hψ.continuousOn.neg.div_const 2)))
     exact(hc.aestronglyMeasurable hΩ.measurableSet).mul (hu_L2.1 _).aestronglyMeasurable
    refine(h1.sub h2).congr (ae_restrict_of_forall_mem hΩ.measurableSet fun z _=>?_)
    change (η (idx k) z:ℂ)*(a M z*(Qa (-φ1 z/2):ℂ)) -
      (∑j∈Finset.univ.filter (fun j=>j ∉ M),
       sgn j (insert j M)*zAb j (fun w=>(η (idx k) w:ℂ)) z*(Qa (-ψ z/2):ℂ)*
        (u (insert j M) z*(Qa (-φ2 z/2):ℂ)))=
      a_k k M z*(Qa (-φ1 z/2):ℂ)
    dsimp only[a_k]
    rw[if_pos hcard,sub_mul,Finset.mul_sum,Finset.sum_mul]
    congr 1
    ·ring
    ·refine Qd rfl fun j _=>?_
     have hexp:(Qa (-ψ z/2):ℂ)*(Qa (-φ2 z/2):ℂ)=
       (Qa (-ψ z):ℂ)*(Qa (-φ1 z/2):ℂ):=by
      rw[←Complex.ofReal_mul,←Complex.ofReal_mul,←Real.exp_add,←Real.exp_add]
      congr 2; dsimp [φ1,φ2]; ring
     calc sgn j (insert j M)*zAb j (fun w=>(η (idx k) w:ℂ)) z*(Qa (-ψ z/2):ℂ)*
        (u (insert j M) z*(Qa (-φ2 z/2):ℂ))
       = sgn j (insert j M)*zAb j (fun w=>(η (idx k) w:ℂ)) z*u (insert j M) z*
        ((Qa (-ψ z/2):ℂ)*(Qa (-φ2 z/2):ℂ)):=by ring
      _=_:=by rw[hexp]; ring
   refine(hak_m.norm.pow 2).congr (Eventually.of_forall fun z=>?_)
   change ‖a_k k M z*(Qa (-φ1 z/2):ℂ)‖^2=‖a_k k M z‖^2*Qa (-φ1 z)
   rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow,←Real.exp_nat_mul]
   congr 2; simp only[Nat.cast_ofNat]; ring
  ·intro k
   filter_upwards[ae_restrict_mem hΩ.measurableSet]with z hz
   rw[Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
   simp only[a_k,hcard,↓reduceIte]
   set A:=(η (idx k) z:ℂ)*a M z
   set B:=(Qa (-ψ z):ℂ)*∑j∈Finset.univ.filter (fun j=>j ∉ M),
    sgn j (insert j M)*zAb j (fun w=>(η (idx k) w:ℂ)) z*u (insert j M) z
   have hAB:‖A-B‖^2≤ 2*‖A‖^2+2*‖B‖^2:=by
    have:=pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le A B) 2
    nlinarith[sq_nonneg (‖A‖-‖B‖)]
   have hA_le:‖A‖^2≤ ‖a M z‖^2:=by
    have h01:=(hη_props (idx k)).2.2.2.1 z
    simp only[A,norm_mul,Complex.norm_real,Real.norm_of_nonneg h01.1,mul_pow]
    have hle1:η (idx k) z^2≤ 1:=by nlinarith[h01.1,h01.2]
    nlinarith[sq_nonneg ‖a M z‖]
   have hB_le:‖B‖^2≤ Qa (-2*ψ z)*(Qa (ψ z)*
     ∑j∈Finset.univ.filter (fun j=>j ∉ M),‖u (insert j M) z‖^2):=by
    rw[show ‖B‖^2=Qa (-2*ψ z)*‖∑j∈Finset.univ.filter (fun j=>j ∉ M),
      sgn j (insert j M)*zAb j (fun w=>(η (idx k) w:ℂ)) z*u (insert j M) z‖^2 by
     simp only[B,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow,←Real.exp_nat_mul]
     congr 2; simp only[Nat.cast_ofNat]; ring]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hB1:‖∑j∈Finset.univ.filter (fun j=>j ∉ M),
      sgn j (insert j M)*zAb j (fun w=>(η (idx k) w:ℂ)) z*u (insert j M) z‖≤
      ∑j∈Finset.univ.filter (fun j=>j ∉ M),
       ‖zAa j (fun w=>(η (idx k) w:ℂ)) z‖*‖u (insert j M) z‖:=by
     calc _≤ ∑j∈Finset.univ.filter (fun j=>j ∉ M),
        ‖sgn j (insert j M)*zAb j (fun w=>(η (idx k) w:ℂ)) z*u (insert j M) z‖:=norm_sum_le _ _
      _=_:=Qd rfl fun j _=>by
        have hs:‖sgn j (insert j M)‖=1:=by simp[sgn]
        have hcd:‖zAb j (fun w=>(η (idx k) w:ℂ)) z‖=
          ‖zAa j (fun w=>(η (idx k) w:ℂ)) z‖:=by
         rw[←zCj j ((hη_props (idx k)).1.differentiable (by simp) z),Complex.norm_conj]
        rw[norm_mul,norm_mul,hs,one_mul,hcd]
    have hcs:=le_trans (pow_le_pow_left₀ (norm_nonneg _) hB1 2) (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have hsub:(∑j∈Finset.univ.filter (fun j=>j ∉ M),‖zAa j (fun w=>(η (idx k) w:ℂ)) z‖^2)≤
      Qa (ψ z):=
     le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _=>sq_nonneg _)
      (hη_dbar (idx k) (by dsimp [idx]; omega) z hz)
    exact le_trans hcs (mul_le_mul_of_nonneg_right hsub (Finset.sum_nonneg fun _ _=>sq_nonneg _))
   have hexp_eq:Qa (-2*ψ z)*(Qa (ψ z)*
     ∑j∈Finset.univ.filter (fun j=>j ∉ M),‖u (insert j M) z‖^2)*Qa (-φ1 z)=
     ∑j∈Finset.univ.filter (fun j=>j ∉ M),‖u (insert j M) z‖^2*Qa (-φ2 z):=by
    rw[←mul_assoc,←Real.exp_add,mul_right_comm,←Real.exp_add,Finset.mul_sum]
    refine Qd rfl fun j _=>by
     rw[mul_comm]; congr 2; dsimp [φ1,φ2]; ring
   have hexp_nn:0≤ Qa (-φ1 z):=(Real.exp_pos _).le
   dsimp only[dom]
   nlinarith
  ·filter_upwards[ae_restrict_mem hΩ.measurableSet]with z hz
   refine tendsto_const_nhds.congr' ?_
   have hev_all:∀ᶠk in atTop,η (idx k) z=1∧
     ∀j∈Finset.univ.filter (fun j=>j ∉ M),zAb j (fun w=>(η (idx k) w:ℂ)) z=0:=
    (hη_ev1 z hz).and ((Filter.eventually_all_finset _).mpr fun j _=>hη_ev_del0 z hz j)
   filter_upwards[hev_all]with k ⟨hk1,hk0⟩
   have hsum0:∑j∈Finset.univ.filter (fun j=>j ∉ M),
     sgn j (insert j M)*zAb j (fun w=>(η (idx k) w:ℂ)) z*u (insert j M) z=0:=
    Finset.sum_eq_zero fun j hj=>by simp[hk0 j hj]
   simp[a_k,hcard,hk1,hsum0]
 exact le_of_tendsto_of_tendsto' hDCT_LHS (hDCT_RHS1.add (tendsto_const_nhds.mul hDCT_RHS2)) hest_k
end S4
namespace S5
open Set MeasureTheory Filter Topology ContinuousLinearMap GA.HD
open scoped ContDiff ComplexConjugate BigOperators InnerProductSpace Classical
open Set MeasureTheory Filter Topology ContinuousLinearMap GA.HD
open scoped ContDiff ComplexConjugate BigOperators InnerProductSpace Classical
noncomputable abbrev eVec {n:ℕ} (j:Fin n):E n:=EuclideanSpace.single j (1:ℂ)
noncomputable abbrev fVec {n:ℕ} (j:Fin n):E n:=EuclideanSpace.single j Qg
lemma zAj {n:ℕ}(j:Fin n)(φ:E n→ ℂ)(z:E n) :
 zAa j φ z=(fderiv ℝ φ z (eVec j)+Qg*fderiv ℝ φ z (fVec j))/2:=rfl
noncomputable def sgn {n:ℕ} (j:Fin n) (J:Finset (Fin n)):ℂ:=
 (-1:ℂ)^(J.filter (fun k=>k< j)).card
lemma zCi {n:ℕ}(j:Fin n)(J:Finset (Fin n)) :
 conj (sgn j J)=sgn j J:=by
 simp[sgn]
noncomputable def zAd {n:ℕ} (q:ℕ) (u:Form n):Form n:=
 fun J z=>if J.card=q+1 then ∑j∈J,sgn j J*zAa j (u (J.erase j)) z else 0
def zBr {n:ℕ} (Ω:Set (E n)) (wt:E n→ ℝ) (q:ℕ) (u:Form n):Prop:=
 (∀J,MemLp (fun z=>u J z*(Qa (-wt z/2):ℂ)) 2 (volume.restrict Ω))∧
  ∀J,J.card≠q→ ∀ᵐz ∂volume.restrict Ω,u J z=0
def zBm {n:ℕ} (Ω:Set (E n)) (q:ℕ) (u w:Form n):Prop:=
 ∀J:Finset (Fin n),J.card=q+1→ ∀φ:E n→ ℂ,
  ContDiff ℝ ∞ φ→ HasCompactSupport φ→ tsupport φ⊆Ω→
  (∫z in Ω,w J z*φ z)=
   -(∑j∈J,sgn j J*∫z in Ω,u (J.erase j) z*zAa j φ z)
def zAr {n:ℕ} (Ω:Set (E n)) (φ1 φ2:E n→ ℝ) (r:ℕ) (u a:Form n):Prop:=
 ∀w:Form n,
  (∀M,ContDiff ℝ ∞ (w M))→ (∀M,HasCompactSupport (w M))→ (∀M,tsupport (w M)⊆Ω)→
  (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
    ∫z in Ω,zAd (r-1) w J z*conj (u J z)*(Qa (-φ2 z):ℂ))=
   ∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
    ∫z in Ω,w M z*conj (a M z)*(Qa (-φ1 z):ℂ)
lemma zBf {n:ℕ}{f g:E n→ ℂ}{z:E n}(j:Fin n)
 (hf:Qc ℝ f z)(hg:Qc ℝ g z) :
 zAa j (fun x=>f x*g x) z=zAa j f z*g z+f z*zAa j g z:=by
 have hm:=hf.hasFDerivAt.fun_mul hg.hasFDerivAt
 have hfe:fderiv ℝ (fun x=>f x*g x) z (eVec j)=f z*fderiv ℝ g z (eVec j)+g z*fderiv ℝ f z (eVec j):=by
  simpa[smul_eq_mul] using congrArg (fun L=>L (eVec j)) hm.fderiv
 have hff:fderiv ℝ (fun x=>f x*g x) z (fVec j)=f z*fderiv ℝ g z (fVec j)+g z*fderiv ℝ f z (fVec j):=by
  simpa[smul_eq_mul] using congrArg (fun L=>L (fVec j)) hm.fderiv
 simp only[zAj,hfe,hff]; ring
lemma zAs {n:ℕ}{f:E n→ ℂ}(j:Fin n)(hf:ContDiff ℝ ∞ f) :
 ContDiff ℝ ∞ (zAa j f):=by
 have h1:ContDiff ℝ ∞ (fun z=>fderiv ℝ f z (eVec j)):=
  (Qb ℝ ℂ (eVec j)).contDiff.comp (hf.fderiv_right (by simp))
 have h2:ContDiff ℝ ∞ (fun z=>fderiv ℝ f z (fVec j)):=
  (Qb ℝ ℂ (fVec j)).contDiff.comp (hf.fderiv_right (by simp))
 exact(h1.add (contDiff_const.mul h2)).div_const 2
lemma zAi {n:ℕ}{f:E n→ ℂ}(j:Fin n) :
 tsupport (zAa j f)⊆tsupport f:=
 closure_minimal (fun z hz=>by
  by_contra hnot
  have h0:f=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.mp hnot
  have hfd:fderiv ℝ f z=0:=by rw[h0.fderiv_eq]; simp
  exact hz (by simp[zAj,hfd])) isClosed_closure
lemma zFm {n:ℕ}{Ω:Set (E n)}{q:ℕ}{w:Form n}
 (hw_sm:∀M,ContDiff ℝ ∞ (w M))(hw_supp:∀M,HasCompactSupport (w M))
 (hw_tsupp:∀M,tsupport (w M)⊆Ω) :
 (∀J,ContDiff ℝ ∞ (zAd q w J))∧
 (∀J,HasCompactSupport (zAd q w J))∧
 (∀J,tsupport (zAd q w J)⊆Ω):=by
 have hsm:∀J,ContDiff ℝ ∞ (zAd q w J):=fun J=>by
  by_cases hJ:J.card=q+1
  ·have heq:zAd q w J=fun z=>∑j∈J,sgn j J*zAa j (w (J.erase j)) z:=by
    funext z; simp[zAd,hJ]
   rw[heq]
   exact ContDiff.sum fun j _=>contDiff_const.mul (zAs j (hw_sm _))
  ·have heq:zAd q w J=0:=by funext z; simp[zAd,hJ]
   rw[heq]; exact contDiff_const
 have htsupp:∀J,tsupport (zAd q w J)⊆ ⋃ j∈J,tsupport (w (J.erase j)):=fun J=>by
  have hcl:IsClosed (⋃ j∈J,tsupport (w (J.erase j))):=
   isClosed_biUnion_finset fun j _=>isClosed_closure
  refine closure_minimal (fun z hz=>?_) hcl
  by_contra hnot
  refine hz ?_
  by_cases hJ:J.card=q+1
  ·simp only[zAd,hJ,↓reduceIte]
   refine Finset.sum_eq_zero fun j hj=>?_
   have hnj:z ∉ tsupport (w (J.erase j)):=fun hm=>hnot (mem_biUnion hj hm)
   have h0:zAa j (w (J.erase j)) z=0:=
    image_eq_zero_of_notMem_tsupport fun hm=>hnj (zAi j hm)
   simp[h0]
  ·simp[zAd,hJ]
 have hsupp:∀J,HasCompactSupport (zAd q w J):=fun J=>by
  have hcpt:IsCompact (⋃ j∈J,tsupport (w (J.erase j))):=
   J.isCompact_biUnion fun j _=>hw_supp _
  exact Qf hcpt (subset_trans (subset_tsupport _) (htsupp J))
 have hsub:∀J,tsupport (zAd q w J)⊆Ω:=fun J=>
  subset_trans (htsupp J) (iUnion₂_subset fun j _=>hw_tsupp _)
 exact⟨hsm,hsupp,hsub⟩
abbrev zAu {n:ℕ} (Ω:Set (E n)):=
 PiLp 2 (fun _:Finset (Fin n)=>Lp ℂ 2 (volume.restrict Ω))
noncomputable def zBb {n:ℕ} {Ω:Set (E n)} (u:Form n)
  (hu:∀J,MemLp (u J) 2 (volume.restrict Ω)):zAu Ω:=
 WithLp.toLp 2 (fun J=>(hu J).toLp (u J))
noncomputable def zAc {n:ℕ} {Ω:Set (E n)} (wt:E n→ ℝ) (x:zAu Ω):Form n:=
 fun J z=>(x J:E n→ ℂ) z*(Qa (wt z/2):ℂ)
lemma zBu {n:ℕ}{Ω:Set (E n)}(x y:zAu Ω) :
 ⟪x,y⟫_ℂ=∑J:Finset (Fin n),∫z in Ω,conj (x J z)*y J z:=by
 rw[PiLp.inner_apply]
 refine Qd rfl fun J _=>?_
 rw[L2.inner_def]
 refine integral_congr_ae (Eventually.of_forall fun z=>?_)
 simp only[RCLike.inner_apply,mul_comm]
lemma zDg {n:ℕ}{Ω:Set (E n)}(x:zAu Ω) :
 ‖x‖^2=∑J:Finset (Fin n),∫z in Ω,‖(x J:E n→ ℂ) z‖^2:=by
 have h1:((‖x‖^2:ℝ):ℂ)=⟪x,x⟫_ℂ:=by
  rw[inner_self_eq_norm_sq_to_K]; simp
 have h2:⟪x,x⟫_ℂ=((∑J:Finset (Fin n),∫z in Ω,‖(x J:E n→ ℂ) z‖^2:ℝ):ℂ):=by
  rw[zBu,Complex.ofReal_sum]
  refine Qd rfl fun J _=>?_
  rw[←integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun z=>?_)
  dsimp only
  rw[Complex.conj_mul']; norm_cast
 have h3:=congrArg Complex.re (h1.trans h2)
 rw[Complex.ofReal_re,Complex.ofReal_re]at h3
 exact h3
lemma zBt {n:ℕ}{Ω:Set (E n)}{f:E n→ ℂ}
 (hf:MemLp f 2 (volume.restrict Ω))(h0:f=ᵐ[volume.restrict Ω] 0) :
 hf.toLp f=0:=
 Lp.ext ((hf.coeFn_toLp.trans h0).trans (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).symm)
lemma zDe {n:ℕ}{Ω:Set (E n)}{q:ℕ}(x:zAu Ω)
 (hx:∀J:Finset (Fin n),J.card≠q→ x J=0) :
 ‖x‖^2=∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=q),
 ∫z in Ω,‖(x J:E n→ ℂ) z‖^2:=by
 rw[zDg]
 symm
 refine Finset.sum_subset (Finset.filter_subset _ _) fun J _ hnot=>?_
 have hne:J.card≠q:=by simpa using hnot
 have h0:(x J:E n→ ℂ)=ᵐ[volume.restrict Ω] 0:=by
  rw[hx J hne]; exact Lp.coeFn_zero _ _ _
 exact integral_eq_zero_of_ae (h0.mono fun z hz=>by simp[hz])
lemma zAv {n:ℕ}{Ω:Set (E n)}(u:Form n)
 (hu:∀J,MemLp (u J) 2 (volume.restrict Ω))(J:Finset (Fin n)) :
 (zBb u hu J:E n→ ℂ)=ᵐ[volume.restrict Ω] u J:=
 (hu J).coeFn_toLp
lemma zCw {n:ℕ}{Ω:Set (E n)}(u:Form n)
 (hu:∀J,MemLp (u J) 2 (volume.restrict Ω)) :
 ‖zBb u hu‖^2=∑J:Finset (Fin n),∫z in Ω,‖u J z‖^2:=by
 rw[zDg]
 refine Qd rfl fun J _=>
  integral_congr_ae ((zAv u hu J).mono fun z hz=>by simp[hz])
lemma zCp {n:ℕ}{Ω:Set (E n)}{wt:E n→ ℝ}{q:ℕ}
 (x:zAu Ω)(hx:∀J:Finset (Fin n),J.card≠q→ x J=0) :
 zBr Ω wt q (zAc wt x):=by
 refine⟨fun J=>?_,fun J hne=>?_⟩
 ·refine(Lp.memLp (x J)).ae_eq (Eventually.of_forall fun z=>?_)
  dsimp only[zAc]
  rw[mul_assoc,←Complex.ofReal_mul,←Real.exp_add,
   show wt z/2+ -wt z/2=0 by ring,Real.exp_zero,Complex.ofReal_one,mul_one]
 ·have h0:(x J:E n→ ℂ)=ᵐ[volume.restrict Ω] 0:=by
   rw[hx J hne]; exact Lp.coeFn_zero _ _ _
  exact h0.mono fun z hz=>by simp[zAc,hz]
lemma zFa {n:ℕ}{Ω:Set (E n)}{wt:E n→ ℝ}{q:ℕ}
 (x:zAu Ω)(hx:∀J:Finset (Fin n),J.card≠q→ x J=0) :
 (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=q),
 ∫z in Ω,‖zAc wt x J z‖^2*Qa (-wt z))=‖x‖^2:=by
 rw[zDe x hx]
 refine Qd rfl fun J _=>integral_congr_ae (Eventually.of_forall fun z=>?_)
 dsimp only[zAc]
 rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow,
  ←Real.exp_nat_mul,mul_assoc,←Real.exp_add,
  show (2:ℕ)*(wt z/2)+ -wt z=0 by push_cast; ring,Real.exp_zero,mul_one]
lemma zAp {n:ℕ}{Ω K:Set (E n)}(hΩ:IsOpen Ω)
 (hK:IsCompact K)(hKΩ:K⊆Ω){f:E n→ ℂ}(hf:ContinuousOn f Ω)(hf0:∀z,z ∉ K→ f z=0) :
 MemLp f 2 (volume.restrict Ω):=by
 have hext:Continuous (fun z=>if z∈Ω then f z else 0):=by
  refine continuous_iff_continuousAt.mpr fun z=>?_
  by_cases hz:z∈Ω
  ·have hev:(fun w=>if w∈Ω then f w else 0)=ᶠ[𝓝 z] f:=by
    filter_upwards[hΩ.mem_nhds hz]with w hw; simp[hw]
   rw[continuousAt_congr hev]; exact hf.continuousAt (hΩ.mem_nhds hz)
  ·have hnot:z ∉ K:=fun hm=>hz (hKΩ hm)
   have hev:(fun w=>if w∈Ω then f w else 0)=ᶠ[𝓝 z] 0:=by
    filter_upwards[hK.isClosed.isOpen_compl.mem_nhds hnot]with w hw
    by_cases hwΩ:w∈Ω<;> simp[hwΩ,hf0 w hw]
   rw[continuousAt_congr hev]; exact continuousAt_const
 have hsupp:HasCompactSupport (fun z=>if z∈Ω then f z else 0):=
  Qf hK fun z hz=>by
   by_contra hnot; refine hz ?_; by_cases hzΩ:z∈Ω<;> simp[hzΩ,hf0 z hnot]
 exact((hext.memLp_of_hasCompactSupport hsupp).restrict Ω).ae_eq
  (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz=>by simp[hz])
lemma zDd {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 (hint_dbar0:∀(j:Fin n)(f:E n→ ℂ),ContDiff ℝ ∞ f→ HasCompactSupport f→
 (∫z:E n,zAa j f z)=0)
 (hdbar_sq:∀(q:ℕ)(w:Form n),(∀M,ContDiff ℝ ∞ (w M))→
 ∀L z,zAd (q+1) (zAd q w) L z=0)
 {r:ℕ}(hr:1≤ r){w:Form n}
 (hw_sm:∀M,ContDiff ℝ ∞ (w M))(hw_supp:∀M,HasCompactSupport (w M))
 (hw_tsupp:∀M,tsupport (w M)⊆Ω) :
 zBm Ω r (zAd (r-1) w) (fun _ _=>0):=by
  intro L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
  have hdb_props:=zFm (q:=r-1) hw_sm hw_supp hw_tsupp
  have hLHS:(∫z in Ω,(0:ℂ)*ϕ z)=0:=by simp
  rw[hLHS]
  have hibp:∀j∈L,(∫z in Ω,zAd (r-1) w (L.erase j) z*zAa j ϕ z)=
      -(∫z in Ω,zAa j (zAd (r-1) w (L.erase j)) z*ϕ z):=by
    intro j _
    let F:E n→ ℂ:=fun z=>zAd (r-1) w (L.erase j) z*ϕ z
    have hF_sm:ContDiff ℝ ∞ F:=(hdb_props.1 _).mul hϕ_sm
    have hF_supp:HasCompactSupport F:=hϕ_supp.mul_left
    have hF_tsupp:tsupport F⊆Ω:=subset_trans tsupport_mul_subset_right hϕ_tsupp
    have h0:=hint_dbar0 j F hF_sm hF_supp
    have hprod:∀z,zAa j F z=
        zAa j (zAd (r-1) w (L.erase j)) z*ϕ z+
        zAd (r-1) w (L.erase j) z*zAa j ϕ z:=fun z=>
      zBf j ((hdb_props.1 _).differentiable (by simp) z) (hϕ_sm.differentiable (by simp) z)
    have hi1:Integrable (fun z=>zAa j (zAd (r-1) w (L.erase j)) z*ϕ z) volume:=
      ((zAs j (hdb_props.1 _)).continuous.mul hϕ_sm.continuous).integrable_of_hasCompactSupport
        hϕ_supp.mul_left
    have hi2:Integrable (fun z=>zAd (r-1) w (L.erase j) z*zAa j ϕ z) volume:=
      ((hdb_props.1 _).continuous.mul (zAs j hϕ_sm).continuous).integrable_of_hasCompactSupport
        ((Qf hϕ_supp
          (subset_trans (subset_tsupport _) (zAi j))).mul_left)
    have hset1:(∫z in Ω,zAa j (zAd (r-1) w (L.erase j)) z*ϕ z)=
        ∫z:E n,zAa j (zAd (r-1) w (L.erase j)) z*ϕ z:=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz=>by
        have hnz:z ∉ tsupport ϕ:=fun hm=>hz (hϕ_tsupp hm)
        simp[image_eq_zero_of_notMem_tsupport hnz]
    have hset2:(∫z in Ω,zAd (r-1) w (L.erase j) z*zAa j ϕ z)=
        ∫z:E n,zAd (r-1) w (L.erase j) z*zAa j ϕ z:=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz=>by
        have hnz:z ∉ tsupport (zAa j ϕ):=fun hm=>hz (hϕ_tsupp (zAi j hm))
        simp[image_eq_zero_of_notMem_tsupport hnz]
    rw[hset1,hset2]
    have hsum0:(∫z:E n,zAa j (zAd (r-1) w (L.erase j)) z*ϕ z)+
        (∫z:E n,zAd (r-1) w (L.erase j) z*zAa j ϕ z)=0:=by
      rw[←integral_add hi1 hi2]
      simpa[hprod] using h0
    exact eq_neg_of_add_eq_zero_right hsum0
  have hRHS_eq:-(∑j∈L,sgn j L*∫z in Ω,zAd (r-1) w (L.erase j) z*zAa j ϕ z)=
      ∫z in Ω,zAd r (zAd (r-1) w) L z*ϕ z:=by
    have hi:∀j∈L,IntegrableOn (fun z=>sgn j L*zAa j (zAd (r-1) w (L.erase j)) z*ϕ z) Ω volume:=
      fun j _=>
        ((continuous_const.mul (zAs j (hdb_props.1 _)).continuous).mul hϕ_sm.continuous).integrable_of_hasCompactSupport
          hϕ_supp.mul_left |>.integrableOn
    calc -(∑j∈L,sgn j L*∫z in Ω,zAd (r-1) w (L.erase j) z*zAa j ϕ z)
        = -(∑j∈L,sgn j L* -(∫z in Ω,zAa j (zAd (r-1) w (L.erase j)) z*ϕ z)):=by
            congr 1; exact Qd rfl fun j hj=>by rw[hibp j hj]
      _=∑j∈L,∫z in Ω,sgn j L*zAa j (zAd (r-1) w (L.erase j)) z*ϕ z:=by
            rw[←Finset.sum_neg_distrib]
            refine Qd rfl fun j _=>?_
            rw[mul_neg,neg_neg,←integral_const_mul]
            exact setIntegral_congr_fun hΩ.measurableSet fun z _=>by ring
      _=∫z in Ω,∑j∈L,sgn j L*zAa j (zAd (r-1) w (L.erase j)) z*ϕ z:=
            (integral_finsetSum L hi).symm
      _=∫z in Ω,zAd r (zAd (r-1) w) L z*ϕ z:=
            setIntegral_congr_fun hΩ.measurableSet fun z _=>by
              simp only[zAd,hL,↓reduceIte,Finset.sum_mul]
  rw[hRHS_eq]
  have hsq0:∀z,zAd r (zAd (r-1) w) L z=0:=fun z=>by
    have hr1:r=(r-1)+1:=by omega
    rw[hr1]; exact hdbar_sq (r-1) w hw_sm L z
  simp[hsq0]
lemma zEj {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 (hint_dbar0:∀(j:Fin n)(f:E n→ ℂ),ContDiff ℝ ∞ f→ HasCompactSupport f→
 (∫z:E n,zAa j f z)=0)
 {φ1 φ2:E n→ ℝ}(hφ1_sm:ContDiffOn ℝ ∞ φ1 Ω)(hφ2_sm:ContDiffOn ℝ ∞ φ2 Ω)
 {r:ℕ}(hr:1≤ r)
 {g:Form n}{g_vec w_vec:zAu Ω}
 (hg_vec_ae:∀J,(g_vec J:E n→ ℂ)=ᵐ[volume.restrict Ω] fun z=>g J z*(Qa (-φ2 z/2):ℂ))
 (hw_pair:∀(x y:zAu Ω),
 (∀J,J.card≠r→ x J=0)→ (∀M,M.card≠r-1→ y M=0)→
 zAr Ω φ1 φ2 r (zAc φ2 x) (zAc φ1 y)→
 ⟪w_vec,y⟫_ℂ=⟪g_vec,x⟫_ℂ) :
 zBm Ω (r-1) (zAc φ1 w_vec) g:=by
 intro J hJ ϕ hϕ_sm hϕ_supp hϕ_tsupp
 have hJr:J.card=r:=by omega
 let x_fn:Form n:=fun J' z=>
  if J'=J then conj (ϕ z)*(Qa (φ2 z/2):ℂ) else 0
 let y_fn:Form n:=fun M z=>
  -(∑j∈J,if M=J.erase j then
   sgn j J*(Qa (φ1 z/2):ℂ)*conj (zAa j ϕ z) else 0)
 have hx_L2:∀J',MemLp (x_fn J') 2 (volume.restrict Ω):=fun J'=>by
  by_cases h:J'=J
  ·simp only[x_fn,h,↓reduceIte]
   exact zAp hΩ hϕ_supp hϕ_tsupp
    ((Complex.continuous_conj.comp hϕ_sm.continuous).continuousOn.mul
     (Complex.ofRealCLM.continuous.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ2_sm.continuousOn.div_const 2))))
    fun z hz=>by simp[image_eq_zero_of_notMem_tsupport hz]
  ·simp[x_fn,h]
 have hy_L2:∀M,MemLp (y_fn M) 2 (volume.restrict Ω):=fun M=>by
  have hsum:MemLp (fun z=>∑j∈J,if M=J.erase j then
    sgn j J*(Qa (φ1 z/2):ℂ)*conj (zAa j ϕ z) else 0) 2 (volume.restrict Ω):=by
   refine memLp_finsetSum J fun j _=>?_
   by_cases h:M=J.erase j
   ·simp only[h,↓reduceIte]
    exact zAp hΩ hϕ_supp hϕ_tsupp
     ((continuousOn_const.mul (Complex.ofRealCLM.continuous.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ1_sm.continuousOn.div_const 2)))).mul
      (Complex.continuous_conj.comp (zAs j hϕ_sm).continuous).continuousOn)
     fun z hz=>by
      have h0:zAa j ϕ z=0:=
       image_eq_zero_of_notMem_tsupport fun hm=>hz (zAi j hm)
      simp[h0]
   ·simp[h]
  exact hsum.neg
 let x_test:zAu Ω:=zBb x_fn hx_L2
 let y_test:zAu Ω:=zBb y_fn hy_L2
 have hx_deg:∀J',J'.card≠r→ x_test J'=0:=fun J' hne=>by
  have hneq:J' ≠J:=fun heq=>hne (heq ▸ hJr)
  exact zBt (hx_L2 J') (Eventually.of_forall fun z=>by simp[x_fn,hneq])
 have hy_deg:∀M,M.card≠r-1→ y_test M=0:=fun M hne=>by
  refine zBt (hy_L2 M) (Eventually.of_forall fun z=>?_)
  dsimp only[y_fn]
  rw[Finset.sum_eq_zero fun j hj=>by
   have hneq:M≠J.erase j:=fun heq=>by
    rw[heq,Finset.card_erase_of_mem hj,hJr]at hne; exact hne rfl
   simp[hneq],neg_zero]; rfl
 have htest_adj:zAr Ω φ1 φ2 r (zAc φ2 x_test) (zAc φ1 y_test):=by
  intro w hw_sm hw_supp hw_tsupp
  have hL:(∑J'∈Finset.univ.filter (fun J':Finset (Fin n)=>J'.card=r),
    ∫z in Ω,zAd (r-1) w J' z*conj (zAc φ2 x_test J' z)*(Qa (-φ2 z):ℂ))=
    ∫z in Ω,zAd (r-1) w J z*ϕ z:=by
   rw[Finset.sum_eq_single J]
   ·refine integral_congr_ae ?_
    filter_upwards[zAv x_fn hx_L2 J]with z hz
    dsimp only[zAc]
    rw[hz]; simp only[x_fn,↓reduceIte,map_mul,Complex.conj_conj,Complex.conj_ofReal]
    have hexp:(Qa (φ2 z/2):ℂ)*(Qa (φ2 z/2):ℂ)*(Qa (-φ2 z):ℂ)=1:=by
     rw[←Complex.ofReal_mul,←Complex.ofReal_mul,←Real.exp_add,←Real.exp_add,
      show φ2 z/2+φ2 z/2+ -φ2 z=0 by ring,Real.exp_zero,Complex.ofReal_one]
    calc zAd (r-1) w J z*(ϕ z*(Qa (φ2 z/2):ℂ)*(Qa (φ2 z/2):ℂ))*(Qa (-φ2 z):ℂ)
      = zAd (r-1) w J z*ϕ z*
       ((Qa (φ2 z/2):ℂ)*(Qa (φ2 z/2):ℂ)*(Qa (-φ2 z):ℂ)):=by ring
     _=zAd (r-1) w J z*ϕ z:=by rw[hexp,mul_one]
   ·intro J' _ hneq
    refine integral_eq_zero_of_ae ?_
    filter_upwards[zAv x_fn hx_L2 J']with z hz
    dsimp only[zAc,x_test]
    rw[hz]; simp[x_fn,hneq]
   ·intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ J,hJr⟩) hnot
  have hR:(∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
    ∫z in Ω,w M z*conj (zAc φ1 y_test M z)*(Qa (-φ1 z):ℂ))=
    -(∑j∈J,sgn j J*∫z in Ω,w (J.erase j) z*zAa j ϕ z):=by
   have hterm:∀M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
     (∫z in Ω,w M z*conj (zAc φ1 y_test M z)*(Qa (-φ1 z):ℂ))=
     -(∑j∈J,if M=J.erase j then sgn j J*∫z in Ω,w (J.erase j) z*zAa j ϕ z else 0):=by
    intro M _
    have hae:(fun z=>w M z*conj (zAc φ1 y_test M z)*(Qa (-φ1 z):ℂ))=ᵐ[volume.restrict Ω]
      fun z=>-(∑j∈J,if M=J.erase j then sgn j J*(w (J.erase j) z*zAa j ϕ z) else 0):=by
     filter_upwards[zAv y_fn hy_L2 M]with z hz
     dsimp only[zAc]
     rw[hz]; dsimp only[y_fn]
     rw[map_mul,map_neg,map_sum,Complex.conj_ofReal,neg_mul,mul_neg,neg_mul,
      Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
     congr 1; refine Qd rfl fun j _=>?_
     by_cases hM:M=J.erase j
     ·subst hM
      simp only[↓reduceIte,map_mul,zCi,Complex.conj_ofReal,Complex.conj_conj]
      have hexp:(Qa (φ1 z/2):ℂ)*(Qa (φ1 z/2):ℂ)*(Qa (-φ1 z):ℂ)=1:=by
       rw[←Complex.ofReal_mul,←Complex.ofReal_mul,←Real.exp_add,←Real.exp_add,
        show φ1 z/2+φ1 z/2+ -φ1 z=0 by ring,Real.exp_zero,Complex.ofReal_one]
      calc w (J.erase j) z*(sgn j J*(Qa (φ1 z/2):ℂ)*zAa j ϕ z*(Qa (φ1 z/2):ℂ))*
         (Qa (-φ1 z):ℂ)
        = sgn j J*(w (J.erase j) z*zAa j ϕ z)*
         ((Qa (φ1 z/2):ℂ)*(Qa (φ1 z/2):ℂ)*(Qa (-φ1 z):ℂ)):=by ring
       _=sgn j J*(w (J.erase j) z*zAa j ϕ z):=by rw[hexp,mul_one]
     ·simp[hM]
    rw[integral_congr_ae hae,integral_neg]
    congr 1
    have hi:∀j∈J,IntegrableOn (fun z=>if M=J.erase j then
      sgn j J*(w (J.erase j) z*zAa j ϕ z) else 0) Ω volume:=fun j _=>by
     by_cases hM:M=J.erase j
     ·simp only[hM,↓reduceIte]
      exact((continuous_const.mul ((hw_sm _).continuous.mul
       (zAs j hϕ_sm).continuous)).integrable_of_hasCompactSupport
       ((Qf hϕ_supp
        (subset_trans (subset_tsupport _) (zAi j))).mul_left.mul_left)).integrableOn
     ·simp[hM]
    rw[integral_finsetSum J hi]
    refine Qd rfl fun j _=>?_
    by_cases hM:M=J.erase j
    ·simp only[hM,↓reduceIte,integral_const_mul]
    ·simp[hM]
   rw[Qd rfl hterm,Finset.sum_neg_distrib,Finset.sum_comm]
   congr 1; refine Qd rfl fun j hj=>?_
   simp[Finset.card_erase_of_mem hj,hJr]
  rw[hL,hR]
  have hdb_eq:∀z,zAd (r-1) w J z*ϕ z=
    ∑j∈J,sgn j J*(zAa j (w (J.erase j)) z*ϕ z):=fun z=>by
   simp only[zAd,hJ,↓reduceIte,Finset.sum_mul]
   refine Qd rfl fun j _=>by ring
  have hi_db:∀j∈J,IntegrableOn (fun z=>sgn j J*(zAa j (w (J.erase j)) z*ϕ z)) Ω volume:=
   fun j _=>
    ((continuous_const.mul ((zAs j (hw_sm _)).continuous.mul
     hϕ_sm.continuous)).integrable_of_hasCompactSupport hϕ_supp.mul_left.mul_left).integrableOn
  rw[setIntegral_congr_fun hΩ.measurableSet fun z _=>hdb_eq z,integral_finsetSum J hi_db,
   ←Finset.sum_neg_distrib]
  refine Qd rfl fun j _=>?_
  rw[integral_const_mul,←mul_neg]
  congr 1
  let F:E n→ ℂ:=fun z=>w (J.erase j) z*ϕ z
  have h0:=hint_dbar0 j F ((hw_sm _).mul hϕ_sm) hϕ_supp.mul_left
  have hprod:∀z,zAa j F z=
    zAa j (w (J.erase j)) z*ϕ z+w (J.erase j) z*zAa j ϕ z:=fun z=>
   zBf j ((hw_sm _).differentiable (by simp) z) (hϕ_sm.differentiable (by simp) z)
  have hi1:Integrable (fun z=>zAa j (w (J.erase j)) z*ϕ z) volume:=
   ((zAs j (hw_sm _)).continuous.mul hϕ_sm.continuous).integrable_of_hasCompactSupport hϕ_supp.mul_left
  have hi2:Integrable (fun z=>w (J.erase j) z*zAa j ϕ z) volume:=
   ((hw_sm _).continuous.mul (zAs j hϕ_sm).continuous).integrable_of_hasCompactSupport
    ((Qf hϕ_supp
     (subset_trans (subset_tsupport _) (zAi j))).mul_left)
  have hset1:(∫z in Ω,zAa j (w (J.erase j)) z*ϕ z)=
    ∫z:E n,zAa j (w (J.erase j)) z*ϕ z:=
   setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz=>by
    simp[image_eq_zero_of_notMem_tsupport (fun hm=>hz (hϕ_tsupp hm))]
  have hset2:(∫z in Ω,w (J.erase j) z*zAa j ϕ z)=
    ∫z:E n,w (J.erase j) z*zAa j ϕ z:=
   setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz=>by
    simp[image_eq_zero_of_notMem_tsupport (fun hm=>hz (hϕ_tsupp (zAi j hm)))]
  rw[hset1,hset2]
  have hsum0:(∫z:E n,zAa j (w (J.erase j)) z*ϕ z)+
    (∫z:E n,w (J.erase j) z*zAa j ϕ z)=0:=by
   rw[←integral_add hi1 hi2]; simpa[hprod] using h0
  exact eq_neg_of_add_eq_zero_left hsum0
 have hpair:=hw_pair x_test y_test hx_deg hy_deg htest_adj
 have hRHS_pair:⟪g_vec,x_test⟫_ℂ=conj (∫z in Ω,g J z*ϕ z):=by
  rw[zBu,Finset.sum_eq_single J]
  ·rw[←integral_conj]
   refine integral_congr_ae ?_
   filter_upwards[hg_vec_ae J,zAv x_fn hx_L2 J]with z h1 h2
   rw[h1,h2]; simp only[x_fn,↓reduceIte,map_mul,Complex.conj_ofReal]
   have hexp:(Qa (-φ2 z/2):ℂ)*(Qa (φ2 z/2):ℂ)=1:=by
    rw[←Complex.ofReal_mul,←Real.exp_add,show -φ2 z/2+φ2 z/2=0 by ring,
     Real.exp_zero,Complex.ofReal_one]
   calc conj (g J z)*(Qa (-φ2 z/2):ℂ)*(conj (ϕ z)*(Qa (φ2 z/2):ℂ))
     = conj (g J z)*conj (ϕ z)*((Qa (-φ2 z/2):ℂ)*(Qa (φ2 z/2):ℂ)):=by ring
    _=conj (g J z)*conj (ϕ z):=by rw[hexp,mul_one]
  ·intro J' _ hneq
   refine integral_eq_zero_of_ae ?_
   filter_upwards[zAv x_fn hx_L2 J']with z hz
   dsimp only[x_test]
   rw[hz]; simp[x_fn,hneq]
  ·intro hnot; exact absurd (Finset.mem_univ J) hnot
 have hLHS_pair:⟪w_vec,y_test⟫_ℂ=
   conj (-(∑j∈J,sgn j J*∫z in Ω,zAc φ1 w_vec (J.erase j) z*zAa j ϕ z)):=by
  rw[zBu,map_neg,map_sum]
  have hterm:∀M:Finset (Fin n),
    (∫z in Ω,conj ((w_vec M:E n→ ℂ) z)*(y_test M:E n→ ℂ) z)=
    -(∑j∈J,if M=J.erase j then
     sgn j J*conj (∫z in Ω,zAc φ1 w_vec (J.erase j) z*zAa j ϕ z) else 0):=fun M=>by
   have hae:(fun z=>conj ((w_vec M:E n→ ℂ) z)*(y_test M:E n→ ℂ) z)=ᵐ[volume.restrict Ω]
     fun z=>-(∑j∈J,if M=J.erase j then
      sgn j J*conj (zAc φ1 w_vec (J.erase j) z*zAa j ϕ z) else 0):=by
    filter_upwards[zAv y_fn hy_L2 M]with z hz
    rw[hz]; dsimp only[y_fn]
    rw[mul_neg,Finset.mul_sum]
    congr 1; refine Qd rfl fun j _=>?_
    by_cases hM:M=J.erase j
    ·subst hM
     simp only[↓reduceIte,zAc,map_mul,Complex.conj_ofReal]
     ring
    ·simp[hM]
   rw[integral_congr_ae hae,integral_neg]
   congr 1
   have hi:∀j∈J,IntegrableOn (fun z=>if M=J.erase j then
     sgn j J*conj (zAc φ1 w_vec (J.erase j) z*zAa j ϕ z) else 0) Ω volume:=fun j _=>by
    by_cases hM:M=J.erase j
    ·subst hM
     simp only[↓reduceIte]
     have hc:MemLp (fun z=>sgn j J*(Qa (φ1 z/2):ℂ)*conj (zAa j ϕ z)) 2 (volume.restrict Ω):=
      zAp hΩ hϕ_supp hϕ_tsupp
       ((continuousOn_const.mul (Complex.ofRealCLM.continuous.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hφ1_sm.continuousOn.div_const 2)))).mul
        (Complex.continuous_conj.comp (zAs j hϕ_sm).continuous).continuousOn)
       fun z hz=>by
        have h0:zAa j ϕ z=0:=
         image_eq_zero_of_notMem_tsupport fun hm=>hz (zAi j hm)
        simp[h0]
     have hw_conj:MemLp (fun z=>conj ((w_vec (J.erase j):E n→ ℂ) z)) 2 (volume.restrict Ω):=
      (Lp.memLp (w_vec (J.erase j))).mono
       (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.memLp _).aestronglyMeasurable)
       (Eventually.of_forall fun z=>by simp)
     refine(hc.integrable_mul hw_conj).congr (Eventually.of_forall fun z=>?_)
     change (sgn j J*(Qa (φ1 z/2):ℂ)*conj (zAa j ϕ z))*conj ((w_vec (J.erase j):E n→ ℂ) z)=
      sgn j J*conj ((w_vec (J.erase j):E n→ ℂ) z*(Qa (φ1 z/2):ℂ)*zAa j ϕ z)
     rw[map_mul,map_mul,Complex.conj_ofReal]; ring
    ·simp[hM]
   rw[integral_finsetSum J hi]
   refine Qd rfl fun j _=>?_
   by_cases hM:M=J.erase j
   ·simp only[hM,↓reduceIte,integral_const_mul,integral_conj]
   ·simp[hM]
  simp_rw[hterm]
  rw[Finset.sum_neg_distrib,Finset.sum_comm]
  congr 1; refine Qd rfl fun j _=>?_
  simp[map_mul,zCi]
 have hconj:=congrArg conj (hLHS_pair.symm.trans (hpair.trans hRHS_pair))
 simpa using hconj.symm
lemma zEe {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 (hint_dbar0:∀(j:Fin n)(f:E n→ ℂ),ContDiff ℝ ∞ f→ HasCompactSupport f→
 (∫z:E n,zAa j f z)=0)
 (hdbar_sq:∀(q:ℕ)(w:Form n),(∀M,ContDiff ℝ ∞ (w M))→
 ∀L z,zAd (q+1) (zAd q w) L z=0)
 {ψ φ:E n→ ℝ}(hψ:ContDiffOn ℝ ∞ ψ Ω)(hφ:ContDiffOn ℝ ∞ φ Ω)
 (hψ_nn:∀z∈Ω,0≤ ψ z)
 {lam:E n→ ℝ}(hlam0:∀z∈Ω,0≤ lam z)
 (hφ_ge:∀z∈Ω,lam z+2*ψ z≤ φ z)
 {r:ℕ}(hr:1≤ r)
 (hest:∀(u g a:Form n),
 zBr Ω (fun z=>φ z-ψ z) r u→
 zBr Ω φ (r+1) g→
 zBr Ω (fun z=>φ z-2*ψ z) (r-1) a→
 zBm Ω r u g→
 zAr Ω (fun z=>φ z-2*ψ z) (fun z=>φ z-ψ z) r u a→
 (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
 ∫z in Ω,‖u J z‖^2*Qa (-φ z))≤
 (∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=r+1),
 ∫z in Ω,‖g L z‖^2*Qa (-φ z))+
 2*(∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
 ∫z in Ω,‖a M z‖^2*Qa (-(φ z-2*ψ z))))
 {g:Form n}(hg:zCv Ω r g)(hg_closed:zBm Ω r g (fun _ _=>0))
 (hgw:∀J,MemLp (fun z=>g J z*(Qa (-lam z/2):ℂ)) 2 (volume.restrict Ω)) :
 ∃w_vec:zAu Ω,
 ‖w_vec‖≤ Real.sqrt 2*‖zBb (fun J z=>g J z*(Qa (-lam z/2):ℂ)) hgw‖∧
 zBm Ω (r-1) (zAc (fun z=>φ z-2*ψ z) w_vec) g:=by
  let φ1:E n→ ℝ:=fun z=>φ z-2*ψ z
  let φ2:E n→ ℝ:=fun z=>φ z-ψ z
  have hφ1_sm:ContDiffOn ℝ ∞ φ1 Ω:=hφ.sub (contDiffOn_const.mul hψ)
  have hφ2_sm:ContDiffOn ℝ ∞ φ2 Ω:=hφ.sub hψ
  have hφ1_nn:∀z∈Ω,0≤ φ1 z:=fun z hz=>by
    dsimp [φ1]; linarith[hφ_ge z hz,hlam0 z hz]
  have hφ2_nn:∀z∈Ω,0≤ φ2 z:=fun z hz=>by
    dsimp [φ2]; linarith[hφ_ge z hz,hψ_nn z hz,hlam0 z hz]
  have htest_vec:∀(L:Finset (Fin n)) (_:L.card=r+1) (ϕ:E n→ ℂ),
      ContDiff ℝ ∞ ϕ→ HasCompactSupport ϕ→ tsupport ϕ⊆Ω→
      ∃v:zAu Ω,∀x:zAu Ω,
        ⟪v,x⟫_ℂ=∑j∈L,sgn j L*
          ∫z in Ω,zAc φ2 x (L.erase j) z*zAa j ϕ z:=by
    intro L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
    let tf:Form n:=fun J z=>
      ∑j∈L,if J=L.erase j then
        sgn j L*(Qa (φ2 z/2):ℂ)*conj (zAa j ϕ z)
      else 0
    have htf_L2:∀J,MemLp (tf J) 2 (volume.restrict Ω):=fun J=>by
      refine memLp_finsetSum L fun j _=>?_
      by_cases hJ:J=L.erase j
      · simp only[hJ,↓reduceIte]
        have hc:ContinuousOn (fun z=>sgn j L*(Qa (φ2 z/2):ℂ)*conj (zAa j ϕ z)) Ω:=
          (continuousOn_const.mul (Complex.ofRealCLM.continuous.comp_continuousOn
            (Real.continuous_exp.comp_continuousOn (hφ2_sm.continuousOn.div_const 2)))).mul
            (Complex.continuous_conj.comp (zAs j hϕ_sm).continuous).continuousOn
        exact zAp hΩ hϕ_supp hϕ_tsupp hc fun z hz=>by
          have h0:zAa j ϕ z=0:=
            image_eq_zero_of_notMem_tsupport fun hm=>hz (zAi j hm)
          simp[h0]
      · simp[hJ]
    refine⟨zBb tf htf_L2,fun x=>?_⟩
    rw[zBu]
    have h1:∀J,(∫z in Ω,conj ((zBb tf htf_L2 J:E n→ ℂ) z)*(x J:E n→ ℂ) z)=
        ∑j∈L,if J=L.erase j then
          sgn j L*∫z in Ω,zAc φ2 x (L.erase j) z*zAa j ϕ z
        else 0:=fun J=>by
      have hae:(fun z=>conj ((zBb tf htf_L2 J:E n→ ℂ) z)*(x J:E n→ ℂ) z)=ᵐ[volume.restrict Ω]
          fun z=>∑j∈L,if J=L.erase j then
            sgn j L*(zAc φ2 x (L.erase j) z*zAa j ϕ z)
          else 0:=by
        filter_upwards[zAv tf htf_L2 J]with z hz
        rw[hz]
        dsimp only[tf]
        rw[map_sum,Finset.sum_mul]
        refine Qd rfl fun j _=>?_
        by_cases hJ:J=L.erase j
        · subst hJ
          simp only[↓reduceIte,map_mul,zCi,Complex.conj_ofReal,Complex.conj_conj,zAc]
          ring
        · simp[hJ]
      rw[integral_congr_ae hae]
      have hi:∀j∈L,IntegrableOn (fun z=>if J=L.erase j then
          sgn j L*(zAc φ2 x (L.erase j) z*zAa j ϕ z) else 0) Ω volume:=fun j _=>by
        by_cases hJ:J=L.erase j
        · subst hJ
          simp only[↓reduceIte]
          have hc:MemLp (fun z=>sgn j L*(Qa (φ2 z/2):ℂ)*zAa j ϕ z) 2 (volume.restrict Ω):=
            zAp hΩ hϕ_supp hϕ_tsupp
              ((continuousOn_const.mul (Complex.ofRealCLM.continuous.comp_continuousOn
                (Real.continuous_exp.comp_continuousOn (hφ2_sm.continuousOn.div_const 2)))).mul
                (zAs j hϕ_sm).continuous.continuousOn) fun z hz=>by
                  have h0:zAa j ϕ z=0:=
                    image_eq_zero_of_notMem_tsupport fun hm=>hz (zAi j hm)
                  simp[h0]
          refine(hc.integrable_mul (Lp.memLp (x (L.erase j)))).congr (Eventually.of_forall fun z=>?_)
          change (sgn j L*(Qa (φ2 z/2):ℂ)*zAa j ϕ z)*(x (L.erase j):E n→ ℂ) z=
            sgn j L*((x (L.erase j):E n→ ℂ) z*(Qa (φ2 z/2):ℂ)*zAa j ϕ z)
          ring
        · simp[hJ]
      rw[integral_finsetSum L hi]
      refine Qd rfl fun j _=>?_
      by_cases hJ:J=L.erase j
      · simp only[hJ,↓reduceIte,integral_const_mul]
      · simp[hJ]
    simp_rw[h1]
    rw[Finset.sum_comm]
    refine Qd rfl fun j _=>by simp
  let K:Submodule ℂ (zAu Ω):=
    { carrier:={x:zAu Ω | (∀J:Finset (Fin n),J.card≠r→ x J=0)∧
        zBm Ω r (zAc φ2 x) (fun _ _=>0)}
      zero_mem':=⟨fun _ _=>rfl,fun L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp=>by
        obtain⟨v,hv⟩:=htest_vec L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
        have h0:=hv 0
        simp only[inner_zero_right]at h0
        simp[←h0]⟩
      add_mem':=fun {x y} hx hy=>⟨fun J hJ=>by simp[hx.1 J hJ,hy.1 J hJ],
        fun L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp=>by
          obtain⟨v,hv⟩:=htest_vec L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
          have hx0:⟪v,x⟫_ℂ=0:=by
            have:=hx.2 L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp; simp only[zero_mul,integral_zero]at this
            rw[hv x]; exact neg_eq_zero.mp this.symm
          have hy0:⟪v,y⟫_ℂ=0:=by
            have:=hy.2 L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp; simp only[zero_mul,integral_zero]at this
            rw[hv y]; exact neg_eq_zero.mp this.symm
          have hxy:⟪v,x+y⟫_ℂ=0:=by rw[inner_add_right,hx0,hy0,add_zero]
          rw[←hv (x+y),hxy,neg_zero]; simp⟩
      smul_mem':=fun c {x} hx=>⟨fun J hJ=>by simp[hx.1 J hJ],
        fun L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp=>by
          obtain⟨v,hv⟩:=htest_vec L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
          have hx0:⟪v,x⟫_ℂ=0:=by
            have:=hx.2 L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp; simp only[zero_mul,integral_zero]at this
            rw[hv x]; exact neg_eq_zero.mp this.symm
          have hcx:⟪v,c•x⟫_ℂ=0:=by rw[inner_smul_right,hx0,mul_zero]
          rw[←hv (c•x),hcx,neg_zero]; simp⟩ }
  have hK_closed:IsClosed (K:Set (zAu Ω)):=by
    have heq:(K:Set (zAu Ω))=
        (⋂ J:Finset (Fin n),⋂ (_:J.card≠r),{x:zAu Ω | x J=0})∩
        (⋂ L:Finset (Fin n),⋂ (hL:L.card=r+1),⋂ ϕ:E n→ ℂ,
          ⋂ (hϕ_sm:ContDiff ℝ ∞ ϕ),⋂ (hϕ_supp:HasCompactSupport ϕ),⋂ (hϕ_tsupp:tsupport ϕ⊆Ω),
            {x:zAu Ω | (∫z in Ω,(0:ℂ)*ϕ z)=
              -(∑j∈L,sgn j L*∫z in Ω,zAc φ2 x (L.erase j) z*zAa j ϕ z)}):=by
      ext x; simp[K,zBm]
    rw[heq]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun J=>isClosed_iInter fun _=>?_
      exact isClosed_eq (PiLp.continuous_apply 2 _ J) continuous_const
    · refine isClosed_iInter fun L=>isClosed_iInter fun hL=>isClosed_iInter fun ϕ=>
        isClosed_iInter fun hϕ_sm=>isClosed_iInter fun hϕ_supp=>isClosed_iInter fun hϕ_tsupp=>?_
      obtain⟨v,hv⟩:=htest_vec L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
      have hset:{x:zAu Ω | (∫z in Ω,(0:ℂ)*ϕ z)=
          -(∑j∈L,sgn j L*∫z in Ω,zAc φ2 x (L.erase j) z*zAa j ϕ z)}=
          {x:zAu Ω | ⟪v,x⟫_ℂ=0}:=by
        ext x; simp only[Set.mem_ofPred_eq,zero_mul,integral_zero,←hv x,eq_comm (a:=(0:ℂ)),neg_eq_zero]
      rw[hset]
      exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have:CompleteSpace K:=hK_closed.completeSpace_coe
  have hg_wt:∀(wt:E n→ ℝ),ContinuousOn wt Ω→ (∀z∈Ω,0≤ wt z)→
      ∀J,MemLp (fun z=>g J z*(Qa (-wt z/2):ℂ)) 2 (volume.restrict Ω):=by
    intro wt hwt hwt_nn J
    have hm:AEStronglyMeasurable (fun z=>g J z*(Qa (-wt z/2):ℂ)) (volume.restrict Ω):=
      (hg.1 J).aestronglyMeasurable.mul
        ((Complex.ofRealCLM.continuous.comp_continuousOn
          (Real.continuous_exp.comp_continuousOn (hwt.neg.div_const 2))).aestronglyMeasurable hΩ.measurableSet)
    refine(hg.1 J).mono hm (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz=>?_)
    rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle1:Qa (-wt z/2)≤ 1:=Real.exp_le_one_iff.mpr (by linarith[hwt_nn z hz])
    exact mul_le_of_le_one_right (norm_nonneg _) hle1
  let g_vec:zAu Ω:=zBb (fun J z=>g J z*(Qa (-φ2 z/2):ℂ))
    (hg_wt φ2 hφ2_sm.continuousOn hφ2_nn)
  have hg_from_ae:∀J,zAc φ2 g_vec J=ᵐ[volume.restrict Ω] g J:=fun J=>by
    filter_upwards[zAv _ (hg_wt φ2 hφ2_sm.continuousOn hφ2_nn) J]with z hz
    dsimp only[zAc]
    rw[hz,mul_assoc,←Complex.ofReal_mul,←Real.exp_add,
      show -φ2 z/2+φ2 z/2=0 by ring,Real.exp_zero,Complex.ofReal_one,mul_one]
  have hg_mem_K:g_vec∈K:=by
    refine⟨fun J hJ=>?_,fun L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp=>?_⟩
    · have h0:(fun z=>g J z*(Qa (-φ2 z/2):ℂ))=ᵐ[volume.restrict Ω] 0:=
        (hg.2 J hJ).mono fun z hz=>by simp[hz]
      exact zBt (hg_wt φ2 hφ2_sm.continuousOn hφ2_nn J) h0
    · rw[hg_closed L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp]
      congr 1; refine Qd rfl fun j _=>congrArg (sgn j L* ·) ?_
      exact integral_congr_ae ((hg_from_ae (L.erase j)).mono fun z hz=>by simp[hz])
  have hadj_test_inner:∀(w:Form n),
      (∀M,ContDiff ℝ ∞ (w M))→ (∀M,HasCompactSupport (w M))→ (∀M,tsupport (w M)⊆Ω)→
      ∃(v_lhs v_rhs:zAu Ω),
        v_lhs∈K∧
        (∀x:zAu Ω,(∀J,J.card≠r→ x J=0)→
          (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
            ∫z in Ω,zAd (r-1) w J z*conj (zAc φ2 x J z)*(Qa (-φ2 z):ℂ))=
          ⟪x,v_lhs⟫_ℂ)∧
        (∀y:zAu Ω,(∀M,M.card≠r-1→ y M=0)→
          (∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
            ∫z in Ω,w M z*conj (zAc φ1 y M z)*(Qa (-φ1 z):ℂ))=
          ⟪y,v_rhs⟫_ℂ):=by
    intro w hw_sm hw_supp hw_tsupp
    have hdb:=zFm (q:=r-1) hw_sm hw_supp hw_tsupp
    have hlhs_L2:∀J,MemLp (fun z=>zAd (r-1) w J z*(Qa (-φ2 z/2):ℂ)) 2 (volume.restrict Ω):=
      fun J=>zAp hΩ (hdb.2.1 J) (hdb.2.2 J)
        ((hdb.1 J).continuous.continuousOn.mul (Complex.ofRealCLM.continuous.comp_continuousOn
          (Real.continuous_exp.comp_continuousOn (hφ2_sm.continuousOn.neg.div_const 2))))
        fun z hz=>by simp[image_eq_zero_of_notMem_tsupport hz]
    have hrhs_L2:∀M,MemLp (fun z=>if M.card=r-1 then w M z*(Qa (-φ1 z/2):ℂ) else 0) 2 (volume.restrict Ω):=
      fun M=>by
        by_cases hM:M.card=r-1
        · simp only[hM,↓reduceIte]
          exact zAp hΩ (hw_supp M) (hw_tsupp M)
            ((hw_sm M).continuous.continuousOn.mul (Complex.ofRealCLM.continuous.comp_continuousOn
              (Real.continuous_exp.comp_continuousOn (hφ1_sm.continuousOn.neg.div_const 2))))
            fun z hz=>by simp[image_eq_zero_of_notMem_tsupport hz]
        · simp[hM]
    let v_lhs:zAu Ω:=zBb (fun J z=>zAd (r-1) w J z*(Qa (-φ2 z/2):ℂ)) hlhs_L2
    let v_rhs:zAu Ω:=zBb (fun M z=>if M.card=r-1 then w M z*(Qa (-φ1 z/2):ℂ) else 0) hrhs_L2
    have hv_lhs_K:v_lhs∈K:=by
      refine⟨fun J hJ=>?_,fun L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp=>?_⟩
      · have h0:(fun z=>zAd (r-1) w J z*(Qa (-φ2 z/2):ℂ))=ᵐ[volume.restrict Ω] 0:=
          Eventually.of_forall fun z=>by
            have hne:J.card≠r-1+1:=by omega
            simp[zAd,hne]
        exact zBt (hlhs_L2 J) h0
      · have hdist:=zDd hΩ hint_dbar0 hdbar_sq hr hw_sm hw_supp hw_tsupp
          L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
        rw[hdist]
        congr 1; refine Qd rfl fun j _=>congrArg (sgn j L* ·) ?_
        refine integral_congr_ae ?_
        filter_upwards[zAv _ hlhs_L2 (L.erase j)]with z hz
        dsimp only[zAc]
        rw[hz]
        congr 1
        rw[mul_assoc,←Complex.ofReal_mul,←Real.exp_add,
          show -φ2 z/2+φ2 z/2=0 by ring,Real.exp_zero,Complex.ofReal_one,mul_one]
    refine⟨v_lhs,v_rhs,hv_lhs_K,fun x hx=>?_,fun y hy=>?_⟩
    · rw[zBu]
      have hsub:(∑J:Finset (Fin n),∫z in Ω,conj ((x J:E n→ ℂ) z)*(v_lhs J:E n→ ℂ) z)=
          ∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
            ∫z in Ω,conj ((x J:E n→ ℂ) z)*(v_lhs J:E n→ ℂ) z:=by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun J _ hnot=>?_
        have hne:J.card≠r:=by simpa using hnot
        have h0:(x J:E n→ ℂ)=ᵐ[volume.restrict Ω] 0:=by
          rw[hx J hne]; exact Lp.coeFn_zero _ _ _
        exact integral_eq_zero_of_ae (h0.mono fun z hz=>by simp[hz])
      rw[hsub]
      refine Qd rfl fun J _=>integral_congr_ae ?_
      filter_upwards[zAv _ hlhs_L2 J]with z hz
      rw[hz]; dsimp only[zAc]
      rw[map_mul,Complex.conj_ofReal]
      have hexp:(Qa (φ2 z/2):ℂ)*(Qa (-φ2 z):ℂ)=(Qa (-φ2 z/2):ℂ):=by
        rw[←Complex.ofReal_mul,←Real.exp_add]; congr 2; ring
      calc zAd (r-1) w J z*(conj ((x J:E n→ ℂ) z)*(Qa (φ2 z/2):ℂ))*(Qa (-φ2 z):ℂ)
          = conj ((x J:E n→ ℂ) z)*(zAd (r-1) w J z*((Qa (φ2 z/2):ℂ)*(Qa (-φ2 z):ℂ))):=by ring
        _=conj ((x J:E n→ ℂ) z)*(zAd (r-1) w J z*(Qa (-φ2 z/2):ℂ)):=by rw[hexp]
    · rw[zBu]
      have hsub:(∑M:Finset (Fin n),∫z in Ω,conj ((y M:E n→ ℂ) z)*(v_rhs M:E n→ ℂ) z)=
          ∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
            ∫z in Ω,conj ((y M:E n→ ℂ) z)*(v_rhs M:E n→ ℂ) z:=by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun M _ hnot=>?_
        have hne:M.card≠r-1:=by simpa using hnot
        have h0:(y M:E n→ ℂ)=ᵐ[volume.restrict Ω] 0:=by
          rw[hy M hne]; exact Lp.coeFn_zero _ _ _
        exact integral_eq_zero_of_ae (h0.mono fun z hz=>by simp[hz])
      rw[hsub]
      refine Qd rfl fun M hM=>integral_congr_ae ?_
      have hcard:M.card=r-1:=(Finset.mem_filter.mp hM).2
      filter_upwards[zAv _ hrhs_L2 M]with z hz
      rw[hz]; simp only[hcard,↓reduceIte,zAc,map_mul,Complex.conj_ofReal]
      have hexp:(Qa (φ1 z/2):ℂ)*(Qa (-φ1 z):ℂ)=(Qa (-φ1 z/2):ℂ):=by
        rw[←Complex.ofReal_mul,←Real.exp_add]; congr 2; ring
      calc w M z*(conj ((y M:E n→ ℂ) z)*(Qa (φ1 z/2):ℂ))*(Qa (-φ1 z):ℂ)
          = conj ((y M:E n→ ℂ) z)*(w M z*((Qa (φ1 z/2):ℂ)*(Qa (-φ1 z):ℂ))):=by ring
        _=conj ((y M:E n→ ℂ) z)*(w M z*(Qa (-φ1 z/2):ℂ)):=by rw[hexp]
  have hbound:∀(x y:zAu Ω),
      (∀J,J.card≠r→ x J=0)→
      (∀M,M.card≠r-1→ y M=0)→
      zAr Ω φ1 φ2 r (zAc φ2 x) (zAc φ1 y)→
      ‖⟪g_vec,x⟫_ℂ‖≤ Real.sqrt 2*‖zBb (fun J z=>g J z*(Qa (-lam z/2):ℂ)) hgw‖*‖y‖:=by
    intro x y hx hy hadj
    let x1:zAu Ω:=K.starProjection x
    let x2:zAu Ω:=Kᗮ.starProjection x
    have hx1_K:x1∈K:=K.starProjection_apply_mem x
    have hx2_ort:x2∈Kᗮ:=Kᗮ.starProjection_apply_mem x
    have hx_split:x1+x2=x:=K.starProjection_add_starProjection_orthogonal x
    have hx2_deg:∀J,J.card≠r→ x2 J=0:=fun J hJ=>by
      have:x2=x-x1:=eq_sub_of_add_eq' hx_split
      rw[this]; simp[hx J hJ,hx1_K.1 J hJ]
    have hadj_x1:zAr Ω φ1 φ2 r (zAc φ2 x1) (zAc φ1 y):=by
      intro w hw_sm hw_supp hw_tsupp
      obtain⟨v_lhs,v_rhs,hv_lhs_K,hL_eq,hR_eq⟩:=hadj_test_inner w hw_sm hw_supp hw_tsupp
      rw[hL_eq x1 hx1_K.1,hR_eq y hy]
      have htot:=hadj w hw_sm hw_supp hw_tsupp
      rw[hL_eq x hx,hR_eq y hy]at htot
      have hx2_zero:⟪x2,v_lhs⟫_ℂ=0:=by
        rw[←inner_conj_symm,hx2_ort v_lhs hv_lhs_K,map_zero]
      rw[←htot,←hx_split,inner_add_left,hx2_zero,add_zero]
    have h0_L2:zBr Ω φ (r+1) (fun _ _=>0):=
      ⟨fun _=>by simp,
       fun _ _=>Eventually.of_forall fun _=>rfl⟩
    have hest_x1:=hest (zAc φ2 x1) (fun _ _=>0) (zAc φ1 y)
      (zCp x1 hx1_K.1) h0_L2 (zCp y hy)
      hx1_K.2 hadj_x1
    have hRHS_eq:(∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=r+1),
          ∫z in Ω,‖(0:ℂ)‖^2*Qa (-φ z))+
        2*(∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
          ∫z in Ω,‖zAc φ1 y M z‖^2*Qa (-φ1 z))=2*‖y‖^2:=by
      simp only[norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,
        integral_zero,Finset.sum_const_zero,zero_add]
      rw[zFa y hy]
    have h_u1_le:(∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
        ∫z in Ω,‖zAc φ2 x1 J z‖^2*Qa (-φ z))≤ 2*‖y‖^2:=by
      linarith[hest_x1,hRHS_eq]
    have hinner_eq:⟪g_vec,x⟫_ℂ=⟪g_vec,x1⟫_ℂ:=by
      rw[←hx_split,inner_add_right,hx2_ort g_vec hg_mem_K,add_zero]
    let a_vec:zAu Ω:=zBb (fun J z=>g J z*(Qa (-φ1 z/2):ℂ))
      (hg_wt φ1 hφ1_sm.continuousOn hφ1_nn)
    have hb_L2:∀J,MemLp (fun z=>(x1 J:E n→ ℂ) z*(Qa (-ψ z/2):ℂ)) 2 (volume.restrict Ω):=fun J=>by
      have hm:AEStronglyMeasurable (fun z=>(x1 J:E n→ ℂ) z*(Qa (-ψ z/2):ℂ)) (volume.restrict Ω):=
        (Lp.memLp (x1 J)).aestronglyMeasurable.mul
          ((Complex.ofRealCLM.continuous.comp_continuousOn
            (Real.continuous_exp.comp_continuousOn (hψ.continuousOn.neg.div_const 2))).aestronglyMeasurable hΩ.measurableSet)
      refine(Lp.memLp (x1 J)).mono hm (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz=>?_)
      rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith[hψ_nn z hz]))
    let b_vec:zAu Ω:=zBb (fun J z=>(x1 J:E n→ ℂ) z*(Qa (-ψ z/2):ℂ)) hb_L2
    have h_ab:⟪g_vec,x1⟫_ℂ=⟪a_vec,b_vec⟫_ℂ:=by
      rw[zBu,zBu]
      refine Qd rfl fun J _=>integral_congr_ae ?_
      filter_upwards[zAv _ (hg_wt φ2 hφ2_sm.continuousOn hφ2_nn) J,
        zAv _ (hg_wt φ1 hφ1_sm.continuousOn hφ1_nn) J,
        zAv _ hb_L2 J]with z h1 h2 h3
      rw[h1,h2,h3,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
      have hexp:(Qa (-φ1 z/2):ℂ)*(Qa (-ψ z/2):ℂ)=(Qa (-φ2 z/2):ℂ):=by
        rw[←Complex.ofReal_mul,←Real.exp_add]; congr 2; dsimp [φ1,φ2]; ring
      calc conj (g J z)*(Qa (-φ2 z/2):ℂ)*(x1 J:E n→ ℂ) z
          = conj (g J z)*((Qa (-φ1 z/2):ℂ)*(Qa (-ψ z/2):ℂ))*(x1 J:E n→ ℂ) z:=by rw[hexp]
        _=conj (g J z)*(Qa (-φ1 z/2):ℂ)*((x1 J:E n→ ℂ) z*(Qa (-ψ z/2):ℂ)):=by ring
    have ha_norm:‖a_vec‖≤ ‖zBb (fun J z=>g J z*(Qa (-lam z/2):ℂ)) hgw‖:=by
      have hsq:‖a_vec‖^2≤ ‖zBb (fun J z=>g J z*(Qa (-lam z/2):ℂ)) hgw‖^2:=by
        rw[zCw,zCw]
        refine Finset.sum_le_sum fun J _=>?_
        refine integral_mono_ae ((hg_wt φ1 hφ1_sm.continuousOn hφ1_nn J).norm.integrable_sq)
          ((hgw J).norm.integrable_sq) (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz=>?_)
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw[norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by dsimp [φ1]; linarith[hφ_ge z hz])) (norm_nonneg _)
      nlinarith[norm_nonneg a_vec,norm_nonneg (zBb (fun J z=>g J z*(Qa (-lam z/2):ℂ)) hgw)]
    have hb_norm:‖b_vec‖≤ Real.sqrt 2*‖y‖:=by
      have hb_deg:∀J,J.card≠r→ b_vec J=0:=fun J hJ=>by
        have h0:(fun z=>(x1 J:E n→ ℂ) z*(Qa (-ψ z/2):ℂ))=ᵐ[volume.restrict Ω] 0:=by
          have hx0:(x1 J:E n→ ℂ)=ᵐ[volume.restrict Ω] 0:=by
            rw[hx1_K.1 J hJ]; exact Lp.coeFn_zero _ _ _
          exact hx0.mono fun z hz=>by simp[hz]
        exact zBt (hb_L2 J) h0
      have hb_sq:‖b_vec‖^2=∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
          ∫z in Ω,‖zAc φ2 x1 J z‖^2*Qa (-φ z):=by
        rw[zDe b_vec hb_deg]
        refine Qd rfl fun J _=>integral_congr_ae ?_
        filter_upwards[zAv _ hb_L2 J]with z hz
        rw[hz]; dsimp only[zAc]
        rw[norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le,
          mul_pow,mul_pow,←Real.exp_nat_mul,←Real.exp_nat_mul,mul_assoc,←Real.exp_add]
        congr 2; dsimp [φ2]; ring
      have hsq:‖b_vec‖^2≤ (Real.sqrt 2*‖y‖)^2:=by
        rw[hb_sq,mul_pow,Real.sq_sqrt (by norm_num)]; exact h_u1_le
      nlinarith[norm_nonneg b_vec,mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg y)]
    calc ‖⟪g_vec,x⟫_ℂ‖=‖⟪a_vec,b_vec⟫_ℂ‖:=by rw[hinner_eq,h_ab]
      _≤ ‖a_vec‖*‖b_vec‖:=norm_inner_le_norm a_vec b_vec
      _≤ ‖zBb (fun J z=>g J z*(Qa (-lam z/2):ℂ)) hgw‖*(Real.sqrt 2*‖y‖):=
          mul_le_mul ha_norm hb_norm (norm_nonneg _) (norm_nonneg _)
      _=Real.sqrt 2*‖zBb (fun J z=>g J z*(Qa (-lam z/2):ℂ)) hgw‖*‖y‖:=by ring
  let W:Submodule ℂ (zAu Ω):=
    { carrier:={y:zAu Ω | (∀M,M.card≠r-1→ y M=0)∧
        ∃x:zAu Ω,(∀J,J.card≠r→ x J=0)∧
          zAr Ω φ1 φ2 r (zAc φ2 x) (zAc φ1 y)}
      zero_mem':=⟨fun _ _=>rfl,0,fun _ _=>rfl,fun w hw_sm hw_supp hw_tsupp=>by
        obtain⟨v_lhs,v_rhs,_,hL_eq,hR_eq⟩:=hadj_test_inner w hw_sm hw_supp hw_tsupp
        rw[hL_eq 0 (fun _ _=>rfl),hR_eq 0 (fun _ _=>rfl),inner_zero_left,inner_zero_left]⟩
      add_mem':=fun {y1 y2} hy1 hy2=>by
        obtain⟨x1,hx1_deg,hx1_adj⟩:=hy1.2
        obtain⟨x2,hx2_deg,hx2_adj⟩:=hy2.2
        refine⟨fun M hM=>by simp[hy1.1 M hM,hy2.1 M hM],x1+x2,
          fun J hJ=>by simp[hx1_deg J hJ,hx2_deg J hJ],fun w hw_sm hw_supp hw_tsupp=>?_⟩
        obtain⟨v_lhs,v_rhs,_,hL_eq,hR_eq⟩:=hadj_test_inner w hw_sm hw_supp hw_tsupp
        have h1:=hx1_adj w hw_sm hw_supp hw_tsupp
        have h2:=hx2_adj w hw_sm hw_supp hw_tsupp
        rw[hL_eq x1 hx1_deg,hR_eq y1 hy1.1]at h1
        rw[hL_eq x2 hx2_deg,hR_eq y2 hy2.1]at h2
        rw[hL_eq (x1+x2) (fun J hJ=>by simp[hx1_deg J hJ,hx2_deg J hJ]),
          hR_eq (y1+y2) (fun M hM=>by simp[hy1.1 M hM,hy2.1 M hM]),
          inner_add_left,inner_add_left,h1,h2]
      smul_mem':=fun c {y} hy=>by
        obtain⟨x,hx_deg,hx_adj⟩:=hy.2
        refine⟨fun M hM=>by simp[hy.1 M hM],c•x,
          fun J hJ=>by simp[hx_deg J hJ],fun w hw_sm hw_supp hw_tsupp=>?_⟩
        obtain⟨v_lhs,v_rhs,_,hL_eq,hR_eq⟩:=hadj_test_inner w hw_sm hw_supp hw_tsupp
        have h1:=hx_adj w hw_sm hw_supp hw_tsupp
        rw[hL_eq x hx_deg,hR_eq y hy.1]at h1
        rw[hL_eq (c•x) (fun J hJ=>by simp[hx_deg J hJ]),
          hR_eq (c•y) (fun M hM=>by simp[hy.1 M hM]),
          inner_smul_left,inner_smul_left,h1] }
  have huniq:∀(y:zAu Ω) (x x':zAu Ω),
      (∀M,M.card≠r-1→ y M=0)→
      (∀J,J.card≠r→ x J=0)→ (∀J,J.card≠r→ x' J=0)→
      zAr Ω φ1 φ2 r (zAc φ2 x) (zAc φ1 y)→
      zAr Ω φ1 φ2 r (zAc φ2 x') (zAc φ1 y)→
      ⟪g_vec,x⟫_ℂ=⟪g_vec,x'⟫_ℂ:=by
    intro y x x' hy hx hx' hadj hadj'
    have hdiff_adj:zAr Ω φ1 φ2 r (zAc φ2 (x-x')) (zAc φ1 (0:zAu Ω)):=by
      intro w hw_sm hw_supp hw_tsupp
      obtain⟨v_lhs,v_rhs,_,hL_eq,hR_eq⟩:=hadj_test_inner w hw_sm hw_supp hw_tsupp
      have h1:=hadj w hw_sm hw_supp hw_tsupp
      have h2:=hadj' w hw_sm hw_supp hw_tsupp
      rw[hL_eq x hx,hR_eq y hy]at h1
      rw[hL_eq x' hx',hR_eq y hy]at h2
      rw[hL_eq (x-x') (fun J hJ=>by simp[hx J hJ,hx' J hJ]),
        hR_eq 0 (fun _ _=>rfl),inner_sub_left,inner_zero_left,h1,h2,sub_self]
    have hle:=hbound (x-x') 0 (fun J hJ=>by simp[hx J hJ,hx' J hJ]) (fun _ _=>rfl) hdiff_adj
    simp only[norm_zero,mul_zero]at hle
    have h0:⟪g_vec,x-x'⟫_ℂ=0:=norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    rw[inner_sub_right]at h0
    exact sub_eq_zero.mp h0
  let pickX:W→ zAu Ω:=fun y=>y.2.2.choose
  have hpickX:∀y:W,(∀J,J.card≠r→ pickX y J=0)∧
      zAr Ω φ1 φ2 r (zAc φ2 (pickX y)) (zAc φ1 y.1):=
    fun y=>y.2.2.choose_spec
  let Λ_lin:W→ₗ[ℂ] ℂ:=
    { toFun:=fun y=>⟪g_vec,pickX y⟫_ℂ
      map_add':=fun y1 y2=>by
        rw[←inner_add_right]
        refine huniq (y1.1+y2.1) (pickX (y1+y2)) (pickX y1+pickX y2)
          (y1+y2).2.1 (hpickX (y1+y2)).1
          (fun J hJ=>by simp[(hpickX y1).1 J hJ,(hpickX y2).1 J hJ])
          (hpickX (y1+y2)).2 (fun w hw_sm hw_supp hw_tsupp=>?_)
        obtain⟨v_lhs,v_rhs,_,hL_eq,hR_eq⟩:=hadj_test_inner w hw_sm hw_supp hw_tsupp
        have h1:=(hpickX y1).2 w hw_sm hw_supp hw_tsupp
        have h2:=(hpickX y2).2 w hw_sm hw_supp hw_tsupp
        rw[hL_eq (pickX y1) (hpickX y1).1,hR_eq y1.1 y1.2.1]at h1
        rw[hL_eq (pickX y2) (hpickX y2).1,hR_eq y2.1 y2.2.1]at h2
        rw[hL_eq (pickX y1+pickX y2) (fun J hJ=>by simp[(hpickX y1).1 J hJ,(hpickX y2).1 J hJ]),
          hR_eq (y1.1+y2.1) (y1+y2).2.1,inner_add_left,inner_add_left,h1,h2]
      map_smul':=fun c y=>by
        simp only[RingHom.id_apply,smul_eq_mul,←inner_smul_right]
        refine huniq (c•y.1) (pickX (c•y)) (c•pickX y)
          (c•y).2.1 (hpickX (c•y)).1 (fun J hJ=>by simp[(hpickX y).1 J hJ])
          (hpickX (c•y)).2 (fun w hw_sm hw_supp hw_tsupp=>?_)
        obtain⟨v_lhs,v_rhs,_,hL_eq,hR_eq⟩:=hadj_test_inner w hw_sm hw_supp hw_tsupp
        have h1:=(hpickX y).2 w hw_sm hw_supp hw_tsupp
        rw[hL_eq (pickX y) (hpickX y).1,hR_eq y.1 y.2.1]at h1
        rw[hL_eq (c•pickX y) (fun J hJ=>by simp[(hpickX y).1 J hJ]),
          hR_eq (c•y.1) (c•y).2.1,inner_smul_left,inner_smul_left,h1] }
  let Λ:StrongDual ℂ W:=
    Λ_lin.mkContinuous (Real.sqrt 2*‖zBb (fun J z=>g J z*(Qa (-lam z/2):ℂ)) hgw‖) fun y=>
      hbound (pickX y) y.1 (hpickX y).1 y.2.1 (hpickX y).2
  have hΛ_norm_le:‖Λ‖≤ Real.sqrt 2*‖zBb (fun J z=>g J z*(Qa (-lam z/2):ℂ)) hgw‖:=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  obtain⟨Λ_ext,hΛ_ext,hΛ_ext_norm⟩:=exists_extension_norm_eq W Λ
  let w_vec:zAu Ω:=(InnerProductSpace.toDual ℂ (zAu Ω)).symm Λ_ext
  have hw_norm:‖w_vec‖≤ Real.sqrt 2*‖zBb (fun J z=>g J z*(Qa (-lam z/2):ℂ)) hgw‖:=by
    rw[show ‖w_vec‖=‖Λ_ext‖ from LinearIsometryEquiv.norm_map _ Λ_ext,hΛ_ext_norm]
    exact hΛ_norm_le
  have hw_pair:∀(x y:zAu Ω),
      (∀J,J.card≠r→ x J=0)→ (∀M,M.card≠r-1→ y M=0)→
      zAr Ω φ1 φ2 r (zAc φ2 x) (zAc φ1 y)→
      ⟪w_vec,y⟫_ℂ=⟪g_vec,x⟫_ℂ:=by
    intro x y hx hy hadj
    have hyW:y∈W:=⟨hy,x,hx,hadj⟩
    have h1:⟪w_vec,y⟫_ℂ=Λ ⟨y,hyW⟩:=by
      have:=InnerProductSpace.toDual_symm_apply (𝕜:=ℂ) (x:=y) (y:=Λ_ext)
      rw[this,hΛ_ext ⟨y,hyW⟩]
    rw[h1]
    exact huniq y (pickX ⟨y,hyW⟩) x hy (hpickX ⟨y,hyW⟩).1 hx (hpickX ⟨y,hyW⟩).2 hadj
  exact⟨w_vec,hw_norm,zEj hΩ hint_dbar0 hφ1_sm hφ2_sm hr
    (fun J=>zAv _ (hg_wt φ2 hφ2_sm.continuousOn hφ2_nn) J) hw_pair⟩
end S5
open MeasureTheory Filter Topology Metric
open scoped ENNReal
namespace GA
noncomputable def glue {I V:Type*} (N:I→ Finset I) (χ:I→ I→ V→ ℝ) (τ:I→ I→ V→ V)
  (g:I→ V→ ℂ) (k:I) (z:V):ℂ:=∑i∈N k,(χ k i z:ℂ)*g i (τ k i z)
section
variable {I V:Type*} [MeasurableSpace V] {μ:I→ Measure V} {S:I→ I→ Set V}
 {τ:I→ I→ V→ V} {N:I→ Finset I} {χ:I→ I→ V→ ℝ} {Hol:I→ Set (V→ ℂ)}
 {c:I→ ℝ≥0∞} {J:I→ I→ ℝ≥0∞}
noncomputable def dfct (S:I→ I→ Set V) (τ:I→ I→ V→ V) (g:I→ V→ ℂ) (k i:I):V→ ℂ:=
 (S k i).indicator (fun z=>g i (τ k i z)-g k z)
lemma zJf
 (hHolm:∀k,∀f∈Hol k,AEStronglyMeasurable f (μ k))
 (hSm:∀k i,MeasurableSet (S k i))
 (hτm:∀k,∀i∈N k,∀f:V→ ℂ,AEStronglyMeasurable f (μ i)→
 AEStronglyMeasurable ((S k i).indicator (fun z=>f (τ k i z))) (μ k))
 (hχm:∀k,∀i∈N k,AEStronglyMeasurable (χ k i) (μ k))
 (hχ1:∀k i z,|χ k i z| ≤ 1)(hχS:∀k i z,χ k i z≠0→ z∈S k i)
 (hsum:∀k,∀ᵐz ∂μ k,∑i∈N k,χ k i z=1)
 {g:I→ V→ ℂ}(hg:∀k,g k∈Hol k){δ:ℝ≥0∞}(k:I)
 (hδ:∀i∈N k,eLpNorm (dfct S τ g k i) 2 (μ k)≤ δ) :
 AEStronglyMeasurable (glue N χ τ g k) (μ k)∧
 eLpNorm (glue N χ τ g k-g k) 2 (μ k)≤ (N k).card*δ:=by
  have hdm:∀i∈N k,AEStronglyMeasurable (dfct S τ g k i) (μ k):=by
    intro i hi
    have h1:=hτm k i hi (g i) (hHolm i _ (hg i))
    have h2:=(hHolm k _ (hg k)).indicator (hSm k i)
    refine(h1.sub h2).congr (ae_of_all _ fun z=>?_)
    by_cases hz:z∈S k i<;> simp[dfct,hz]
  have hterm:∀i∈N k,AEStronglyMeasurable (fun z=>(χ k i z:ℂ)*dfct S τ g k i z) (μ k):=
    fun i hi=>(Complex.continuous_ofReal.comp_aestronglyMeasurable (hχm k i hi)).mul (hdm i hi)
  have hae:(glue N χ τ g k-g k)=ᵐ[μ k] ∑i∈N k,fun z=>(χ k i z:ℂ)*dfct S τ g k i z:=by
    filter_upwards[hsum k]with z hz
    have hz':(∑i∈N k,(χ k i z:ℂ))=1:=by exact_mod_cast hz
    simp only[Pi.sub_apply,glue,Finset.sum_apply]
    calc _=(∑i∈N k,(χ k i z:ℂ)*g i (τ k i z))-(∑i∈N k,(χ k i z:ℂ))*g k z:=by
          rw[hz',one_mul]
      _=_:=by
          rw[Finset.sum_mul,←Finset.sum_sub_distrib]
          refine Qd rfl fun i _=>?_
          by_cases h0:χ k i z=0
          · simp[h0]
          · simp[dfct,hχS k i z h0,mul_sub]
  have hm:=(Finset.aestronglyMeasurable_sum (N k) hterm).congr hae.symm
  refine⟨by simpa using hm.add (hHolm k _ (hg k)),?_⟩
  rw[eLpNorm_congr_ae hae]
  refine(eLpNorm_sum_le hterm (by norm_num)).trans ?_
  rw[←nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun i hi=>?_
  refine(eLpNorm_mono fun z=>?_).trans (hδ i hi)
  rw[norm_mul,Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 k i z)
lemma zLw
 (hHolm:∀k,∀f∈Hol k,AEStronglyMeasurable f (μ k))
 (hSm:∀k i,MeasurableSet (S k i))
 (hτm:∀k,∀i∈N k,∀f:V→ ℂ,AEStronglyMeasurable f (μ i)→
 AEStronglyMeasurable ((S k i).indicator (fun z=>f (τ k i z))) (μ k))
 (hJ:∀k,∀i∈N k,∀f:V→ ℂ,AEStronglyMeasurable f (μ i)→
 eLpNorm ((S k i).indicator (fun z=>f (τ k i z))) 2 (μ k)≤ J k i*eLpNorm f 2 (μ i))
 (hχm:∀k,∀i∈N k,AEStronglyMeasurable (χ k i) (μ k))
 (hχ1:∀k i z,|χ k i z| ≤ 1)(hχS:∀k i z,χ k i z≠0→ z∈S k i)
 (hsum:∀k,∀ᵐz ∂μ k,∑i∈N k,χ k i z=1)
 (hcomp:∀k,∀i∈N k,∀z∈S k i,∀g:I→ V→ ℂ,
 glue N χ τ g i (τ k i z)=glue N χ τ g k z)
 (hBB:∀k,∀g:I→ V→ ℂ,(∀i,g i∈Hol i)→ ∀δ:ℝ≥0∞,
 (∀i∈N k,eLpNorm (dfct S τ g k i) 2 (μ k)≤ δ)→
 ∃h∈Hol k,eLpNorm (glue N χ τ g k-h) 2 (μ k)≤ c k*δ)
 (hc:∀k,c k≤ 4⁻¹)(hJc:∀k,∀i∈N k,J k i*c i≤ 4⁻¹)
 {g:I→ V→ ℂ}(hg:∀k,g k∈Hol k){δ:ℝ≥0∞}
 (hδ:∀k,∀i∈N k,eLpNorm (dfct S τ g k i) 2 (μ k)≤ δ) :
 ∃g':I→ V→ ℂ,(∀k,g' k∈Hol k)∧
 (∀k,∀i∈N k,eLpNorm (dfct S τ g' k i) 2 (μ k)≤ δ*2⁻¹)∧
 ∀k,eLpNorm (g' k-g k) 2 (μ k)≤ ((N k).card+1)*δ:=by
  choose g' hg' hle using fun k=>hBB k g hg δ (hδ k)
  have hG:=fun k=>zJf hHolm hSm hτm hχm hχ1 hχS hsum hg k (hδ k)
  have hvm:∀k,AEStronglyMeasurable (glue N χ τ g k-g' k) (μ k):=
    fun k=>(hG k).1.sub (hHolm k _ (hg' k))
  have h4:(4⁻¹:ℝ≥0∞)+4⁻¹=2⁻¹:=by
    rw[←ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),ENNReal.toReal_add (by simp) (by simp)]
    simp; norm_num
  refine⟨g',hg',fun k i hi=>?_,fun k=>?_⟩
  · have heq:dfct S τ g' k i=(S k i).indicator (glue N χ τ g k-g' k) -
        (S k i).indicator (fun z=>(glue N χ τ g i-g' i) (τ k i z)):=by
      ext z
      by_cases hz:z∈S k i
      · simp[dfct,hz,hcomp k i hi z hz g]
      · simp[dfct,hz]
    rw[heq]
    refine(eLpNorm_sub_le ((hvm k).indicator (hSm k i)) (hτm k i hi _ (hvm i)) (by norm_num)).trans ?_
    calc _≤ c k*δ+J k i*(c i*δ):=
          add_le_add ((eLpNorm_indicator_le _).trans (hle k))
            ((hJ k i hi _ (hvm i)).trans (by gcongr; exact hle i))
      _≤ 4⁻¹*δ+4⁻¹*δ:=by
          rw[←mul_assoc]; gcongr
          · exact hc k
          · exact hJc k i hi
      _=δ*2⁻¹:=by rw[←add_mul,h4,mul_comm]
  · have heq:g' k-g k=(glue N χ τ g k-g k)-(glue N χ τ g k-g' k):=by
      ext z; simp
    rw[heq]
    refine(eLpNorm_sub_le ((hG k).1.sub (hHolm k _ (hg k))) (hvm k) (by norm_num)).trans ?_
    rw[add_mul,one_mul]
    refine add_le_add (hG k).2 ((hle k).trans ?_)
    exact mul_le_of_le_one_left zero_le ((hc k).trans (by simp))
lemma zJw
 (hHolm:∀k,∀f∈Hol k,AEStronglyMeasurable f (μ k))
 (hSm:∀k i,MeasurableSet (S k i))
 (hτm:∀k,∀i∈N k,∀f:V→ ℂ,AEStronglyMeasurable f (μ i)→
 AEStronglyMeasurable ((S k i).indicator (fun z=>f (τ k i z))) (μ k))
 (hJ:∀k,∀i∈N k,∀f:V→ ℂ,AEStronglyMeasurable f (μ i)→
 eLpNorm ((S k i).indicator (fun z=>f (τ k i z))) 2 (μ k)≤ J k i*eLpNorm f 2 (μ i))
 (hJt:∀k i,J k i≠ ∞)
 (hχm:∀k,∀i∈N k,AEStronglyMeasurable (χ k i) (μ k))
 (hχ1:∀k i z,|χ k i z| ≤ 1)(hχS:∀k i z,χ k i z≠0→ z∈S k i)
 (hsum:∀k,∀ᵐz ∂μ k,∑i∈N k,χ k i z=1)
 (hcomp:∀k,∀i∈N k,∀z∈S k i,∀g:I→ V→ ℂ,
 glue N χ τ g i (τ k i z)=glue N χ τ g k z)
 (hBB:∀k,∀g:I→ V→ ℂ,(∀i,g i∈Hol i)→ ∀δ:ℝ≥0∞,
 (∀i∈N k,eLpNorm (dfct S τ g k i) 2 (μ k)≤ δ)→
 ∃h∈Hol k,eLpNorm (glue N χ τ g k-h) 2 (μ k)≤ c k*δ)
 (hc:∀k,c k≤ 4⁻¹)(hJc:∀k,∀i∈N k,J k i*c i≤ 4⁻¹)
 (hcl:∀k,∀h:ℕ→ V→ ℂ,(∀m,h m∈Hol k)→ ∀A:ℝ≥0∞,A≠ ∞ →
 (∀m,eLpNorm (h (m+1)-h m) 2 (μ k)≤ A*2⁻¹^m)→
 ∃h'∈Hol k,∀m,eLpNorm (h' - h m) 2 (μ k)≤ 2*A*2⁻¹^m)
 {g:I→ V→ ℂ}(hg:∀k,g k∈Hol k){δ:ℝ≥0∞}(hδt:δ≠ ∞)
 (hδ:∀k,∀i∈N k,eLpNorm (dfct S τ g k i) 2 (μ k)≤ δ) :
 ∃θ:I→ V→ ℂ,(∀k,θ k∈Hol k)∧
 (∀k,∀i∈N k,∀ᵐz ∂μ k,z∈S k i→ θ i (τ k i z)=θ k z)∧
 ∀k,eLpNorm (θ k-g k) 2 (μ k)≤ 2*(((N k).card+1)*δ):=by
 let P:ℕ→ (I→ V→ ℂ)→ Prop:=fun m g=>(∀k,g k∈Hol k)∧
  ∀k,∀i∈N k,eLpNorm (dfct S τ g k i) 2 (μ k)≤ δ*2⁻¹^m
 have hstep:∀m (x:{g// P m g}),∃y:{g// P (m+1) g},
   ∀k,eLpNorm (y.1 k-x.1 k) 2 (μ k)≤ ((N k).card+1)*(δ*2⁻¹^m):=by
  intro m x
  obtain⟨g',h1,h2,h3⟩:=zLw hHolm hSm hτm hJ hχm hχ1 hχS hsum hcomp hBB hc hJc x.2.1 x.2.2
  exact⟨⟨g',h1,fun k i hi=>by rw[pow_succ,←mul_assoc]; exact h2 k i hi⟩,h3⟩
 choose nxt hnxt using hstep
 let s:∀m,{g// P m g}:=fun m=>Nat.rec ⟨g,hg,by simpa using hδ⟩ (fun m x=>nxt m x) m
 have hs:∀m k,eLpNorm ((s (m+1)).1 k-(s m).1 k) 2 (μ k)≤
   (((N k).card+1)*δ)*2⁻¹^m:=fun m k=>by
  rw[mul_assoc]; exact hnxt m (s m) k
 have hAt:∀k,(((N k).card:ℝ≥0∞)+1)*δ≠ ∞:=fun k=>
  ENNReal.mul_ne_top (by simp) hδt
 choose θ hθ hθle using fun k=>hcl k (fun m=>(s m).1 k) (fun m=>(s m).2.1 k) _ (hAt k)
  (fun m=>hs m k)
 refine⟨θ,hθ,fun k i hi=>?_,fun k=>by simpa[s] using hθle k 0⟩
 have hdm:∀f:I→ V→ ℂ,(∀k,AEStronglyMeasurable (f k) (μ k))→
   AEStronglyMeasurable (dfct S τ f k i) (μ k):=by
  intro f hf
  refine((hτm k i hi _ (hf i)).sub ((hf k).indicator (hSm k i))).congr (ae_of_all _ fun z=>?_)
  by_cases hz:z∈S k i<;> simp[dfct,hz]
 have hθm:=fun k=>hHolm k _ (hθ k)
 have hsm:=fun m k=>hHolm k _ ((s m).2.1 k)
 have hb:∀m,eLpNorm (dfct S τ θ k i) 2 (μ k)≤
   (J k i*(2*(((N i).card+1)*δ))+δ+2*(((N k).card+1)*δ))*2⁻¹^m:=by
  intro m
  have heq:dfct S τ θ k i=((S k i).indicator (fun z=>(θ i-(s m).1 i) (τ k i z))+
    dfct S τ (s m).1 k i)-(S k i).indicator (θ k-(s m).1 k):=by
   ext z
   by_cases hz:z∈S k i
   ·simp[dfct,hz]
   ·simp[dfct,hz]
  have ha:=(hθm i).sub (hsm m i)
  have hb:=(hθm k).sub (hsm m k)
  rw[heq]
  refine(eLpNorm_sub_le ((hτm k i hi _ ha).add (hdm _ (hsm m)))
   (hb.indicator (hSm k i)) (by norm_num)).trans ?_
  rw[add_mul,add_mul]
  refine add_le_add ((eLpNorm_add_le (hτm k i hi _ ha) (hdm _ (hsm m)) (by norm_num)).trans
   (add_le_add ?_ ((s m).2.2 k i hi))) ((eLpNorm_indicator_le _).trans (hθle k m))
  refine(hJ k i hi _ ha).trans ?_
  rw[mul_assoc]; gcongr; exact hθle i m
 have hz:eLpNorm (dfct S τ θ k i) 2 (μ k)=0:=by
  refine le_antisymm (ge_of_tendsto' (x:=atTop) ?_ hb) zero_le
  have h1:=ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r:=2⁻¹) (by simp)
  have h2:=ENNReal.Tendsto.const_mul (a:=J k i*(2*(((N i).card+1)*δ))+δ+
   2*(((N k).card+1)*δ)) h1 (Or.inr ?_)
  ·simpa using h2
  ·exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (hJt k i)
    (ENNReal.mul_ne_top (by simp) (hAt i)),hδt⟩,ENNReal.mul_ne_top (by simp) (hAt k)⟩
 rw[eLpNorm_eq_zero_iff (hdm _ hθm) (by norm_num)]at hz
 filter_upwards[hz]with z hz hS
 simpa[dfct,hS,sub_eq_zero] using hz
end
end GA
namespace GA
lemma zLg {V:Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]{h:V→ ℂ}{r:ℝ}
 (hh:DifferentiableOn ℂ h (ball 0 r)){z:V}(hz:z∈ball (0:V) r) :
 ∫t in (0:ℝ)..2*Real.pi,h (Complex.exp (t*Qg)•z)*Complex.exp (-(t*Qg))
 = 2*Real.pi*fderiv ℂ h 0 z:=by
 have hr:0< r:=(norm_nonneg z).trans_lt (by simpa using hz)
 have hopen:IsOpen ((fun w:ℂ=>w•z) ⁻¹' ball (0:V) r):=
  isOpen_ball.preimage (continuous_id.smul continuous_const)
 have hd:DifferentiableOn ℂ (fun w:ℂ=>h (w•z)) ((fun w:ℂ=>w•z) ⁻¹' ball (0:V) r):=
  hh.comp (differentiable_id.smul_const z).differentiableOn fun w hw=>hw
 have hsub:closedBall (0:ℂ) 1⊆(fun w:ℂ=>w•z) ⁻¹' ball (0:V) r:=by
  intro w hw
  simp only[Set.mem_preimage,mem_ball_zero_iff,norm_smul]at hz ⊢
  have:‖w‖≤ 1:=by simpa using hw
  nlinarith[norm_nonneg z]
 have hc:=Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
  hopen hsub hd (mem_ball_self (zero_lt_one' ℝ))
 have hder:deriv (fun w:ℂ=>h (w•z)) 0=fderiv ℂ h 0 z:=by
  have h1:HasFDerivAt h (fderiv ℂ h 0) ((0:ℂ)•z):=by
   rw[zero_smul]
   exact(hh.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasFDerivAt
  have h2:HasDerivAt (fun w:ℂ=>w•z) z 0:=by
   simpa using(hasDerivAt_id (0:ℂ)).smul_const z
  exact(h1.comp_hasDerivAt (0:ℂ) h2).deriv
 rw[hder,circleIntegral]at hc
 have hpi:(2*Real.pi*Qg:ℂ)≠0:=by simp[Real.pi_ne_zero]
 rw[inv_smul_eq_iff₀ hpi]at hc
 have hI:(∫t in (0:ℝ)..2*Real.pi,h (Complex.exp (t*Qg)•z)*
   Complex.exp (-(t*Qg)))*Qg=2*Real.pi*Qg*fderiv ℂ h 0 z:=by
  rw[←smul_eq_mul (a:=2*Real.pi*Qg),←hc,←intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun t _=>?_
  have he:Complex.exp (t*Qg)≠0:=Complex.exp_ne_zero _
  simp only[deriv_circleMap,circleMap,Complex.ofReal_one,one_mul,zero_add,sub_zero,
   smul_eq_mul,Complex.exp_neg]
  field_simp
 exact mul_right_cancel₀ Complex.I_ne_zero (by rw[hI]; ring)
end GA
end
section
namespace S5
open Set MeasureTheory Filter Topology ContinuousLinearMap GA.HD
open scoped ContDiff ComplexConjugate BigOperators InnerProductSpace Classical
lemma zGu {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 {lam:E n→ ℝ}(hlam:ContinuousOn lam Ω)(hlam0:∀z∈Ω,0≤ lam z)
 {Φ:E n→ ℝ}(hΦ:ContDiffOn ℝ ∞ Φ Ω)
 (hΦ_cpt:∀M:ℝ,IsCompact {z∈Ω | Φ z≤ M})
 (hint_dbar0:∀(j:Fin n)(f:E n→ ℂ),ContDiff ℝ ∞ f→ HasCompactSupport f→
 (∫z:E n,zAa j f z)=0)
 (hdbar_sq:∀(q:ℕ)(w:Form n),(∀M,ContDiff ℝ ∞ (w M))→
 ∀L z,zAd (q+1) (zAd q w) L z=0)
 {r:ℕ}(hr:1≤ r)
 (hwt_ex:∀m:ℕ,∃ψ φ:E n→ ℝ,
 ContDiffOn ℝ ∞ ψ Ω∧ContDiffOn ℝ ∞ φ Ω∧
 (∀z∈Ω,0≤ ψ z)∧
 (∀z∈Ω,Φ z≤ (m:ℝ)→ ψ z=0∧φ z=lam z)∧
 (∀z∈Ω,lam z+2*ψ z≤ φ z)∧
 (∀(u g a:Form n),
 zBr Ω (fun z=>φ z-ψ z) r u→
 zBr Ω φ (r+1) g→
 zBr Ω (fun z=>φ z-2*ψ z) (r-1) a→
 zBm Ω r u g→
 zAr Ω (fun z=>φ z-2*ψ z) (fun z=>φ z-ψ z) r u a→
 (∑J∈Finset.univ.filter (fun J:Finset (Fin n)=>J.card=r),
 ∫z in Ω,‖u J z‖^2*Qa (-φ z))≤
 (∑L∈Finset.univ.filter (fun L:Finset (Fin n)=>L.card=r+1),
 ∫z in Ω,‖g L z‖^2*Qa (-φ z))+
 2*(∑M∈Finset.univ.filter (fun M:Finset (Fin n)=>M.card=r-1),
 ∫z in Ω,‖a M z‖^2*Qa (-(φ z-2*ψ z)))))
 {g:Form n}(hg:zCv Ω r g)(hg_closed:zBm Ω r g (fun _ _=>0))
 (hgw:∀J,MemLp (fun z=>g J z*(Qa (-lam z/2):ℂ)) 2 (volume.restrict Ω)) :
 ∃w:zAu Ω,(∀M:Finset (Fin n),M.card≠r-1→ w M=0)∧
 ‖w‖≤ Real.sqrt 2*‖zBb (fun J z=>g J z*(Qa (-lam z/2):ℂ)) hgw‖∧
 zBm Ω (r-1) (zAc lam w) g:=by
 let B:ℝ:=Real.sqrt 2*‖zBb (fun J z=>g J z*(Qa (-lam z/2):ℂ)) hgw‖
 have hB_nn:0≤ B:=by positivity
 have hexpc:ContinuousOn (fun z=>(Qa (lam z/2):ℂ)) Ω:=
  Complex.ofRealCLM.continuous.comp_continuousOn
   (Real.continuous_exp.comp_continuousOn (hlam.div_const 2))
 have hv_ex:∀m:ℕ,∃v:zAu Ω,
   ‖v‖≤ B∧
   (∀M,M.card≠r-1→ v M=0)∧
   (∀J:Finset (Fin n),J.card=(r-1)+1→ ∀ϕ:E n→ ℂ,
    ContDiff ℝ ∞ ϕ→ HasCompactSupport ϕ→ tsupport ϕ⊆Ω→
    (∀z∈tsupport ϕ,Φ z≤ (m:ℝ))→
    (∫z in Ω,g J z*ϕ z)=
     -(∑j∈J,sgn j J*∫z in Ω,zAc lam v (J.erase j) z*zAa j ϕ z)):=by
  intro m
  obtain⟨ψ,φ,hψ,hφ,hψ_nn,hΦ_eq,hφ_ge,hest⟩:=hwt_ex m
  obtain⟨w_vec,hw_norm,hw_dbar⟩:=
   zEe hΩ hint_dbar0 hdbar_sq hψ hφ hψ_nn hlam0 hφ_ge hr hest hg hg_closed hgw
  let Km:Set (E n):={z∈Ω | Φ z≤ (m:ℝ)}
  have hKm_meas:MeasurableSet Km:=(hΦ_cpt (m:ℝ)).measurableSet
  have hv_fn_L2:∀M:Finset (Fin n),MemLp (fun z=>if M.card=r-1 then
    Km.indicator (w_vec M:E n→ ℂ) z else 0) 2 (volume.restrict Ω):=fun M=>by
   by_cases hM:M.card=r-1
   ·simp only[hM,↓reduceIte]
    exact(Lp.memLp (w_vec M)).indicator hKm_meas
   ·simp[hM]
  let v:zAu Ω:=zBb (fun M z=>if M.card=r-1 then
    Km.indicator (w_vec M:E n→ ℂ) z else 0) hv_fn_L2
  refine⟨v,?_,?_,?_⟩
  ·refine le_trans ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_) hw_norm
   rw[zCw,zDg]
   refine Finset.sum_le_sum fun M _=>?_
   refine integral_mono_ae ((hv_fn_L2 M).norm.integrable_sq) ((Lp.memLp (w_vec M)).norm.integrable_sq)
    (Eventually.of_forall fun z=>?_)
   by_cases hM:M.card=r-1
   ·by_cases hzK:z∈Km<;> simp[hM,hzK]
   ·simp[hM]
  ·intro M hM
   exact zBt (hv_fn_L2 M) (Eventually.of_forall fun z=>by simp[hM])
  ·intro J hJ ϕ hϕ_sm hϕ_supp hϕ_tsupp hϕ_le
   rw[hw_dbar J hJ ϕ hϕ_sm hϕ_supp hϕ_tsupp]
   congr 1; refine Qd rfl fun j hj=>congrArg (sgn j J* ·) ?_
   have hcard:(J.erase j).card=r-1:=by
    rw[Finset.card_erase_of_mem hj]; omega
   refine integral_congr_ae ?_
   filter_upwards[ae_restrict_mem hΩ.measurableSet,zAv _ hv_fn_L2 (J.erase j)]with z hz hvz
   dsimp only[zAc]
   rw[hvz]; simp only[hcard,↓reduceIte]
   by_cases hsupp:z∈tsupport ϕ
   ·have hzK:z∈Km:=⟨hz,hϕ_le z hsupp⟩
    have h0:=hΦ_eq z hz hzK.2
    rw[Set.indicator_of_mem hzK,h0.1,h0.2]; simp
   ·have h0:zAa j ϕ z=0:=
     image_eq_zero_of_notMem_tsupport fun hm=>hsupp (zAi j hm)
    simp[h0]
 choose v hv_norm hv_deg hv_dbar using hv_ex
 let L:ℕ→ WeakDual ℂ (zAu Ω):=fun m=>
  StrongDual.toWeakDual (InnerProductSpace.toDual ℂ (zAu Ω) (v m))
 have hcpt:IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0:StrongDual ℂ (zAu Ω)) B):=
  WeakDual.isCompact_closedBall 0 B
 have hL_mem:∀m:ℕ,L m∈WeakDual.toStrongDual ⁻¹' Metric.closedBall (0:StrongDual ℂ (zAu Ω)) B:=fun m=>by
  simp only[mem_preimage,Metric.mem_closedBall,dist_zero_right,L,
   StrongDual.toStrongDual_toWeakDual,LinearIsometryEquiv.norm_map]
  exact hv_norm m
 obtain⟨L_lim,hL_lim_mem,hL_cl⟩:=
  hcpt.exists_mapClusterPt (f:=atTop) (u:=L) (Filter.tendsto_principal.mpr (Eventually.of_forall hL_mem))
 let w_lim:zAu Ω:=(InnerProductSpace.toDual ℂ (zAu Ω)).symm (WeakDual.toStrongDual L_lim)
 have hlim_eval:∀(y:zAu Ω) (c:ℂ),(∀ᶠm in atTop,⟪v m,y⟫_ℂ=c)→ ⟪w_lim,y⟫_ℂ=c:=by
  intro y c hev
  have hcl_y:ClusterPt (L_lim y) (Filter.map (fun m=>L m y) atTop):=by
   have hcont:ContinuousAt (fun f:WeakDual ℂ (zAu Ω)=>f y) L_lim:=
    (WeakDual.eval_continuous y).continuousAt
   have h:=hL_cl.map hcont tendsto_map
   rwa [Filter.map_map]at h
  have htend:Tendsto (fun m=>L m y) atTop (𝓝 c):=
   tendsto_const_nhds.congr' (hev.mono fun m hm=>hm.symm)
  have heq:L_lim y=c:=by
   have:NeBot (𝓝 (L_lim y) ⊓ Filter.map (fun m=>L m y) atTop):=hcl_y
   exact tendsto_nhds_unique (f:=id) (l:=𝓝 (L_lim y) ⊓ Filter.map (fun m=>L m y) atTop)
    inf_le_left (inf_le_right.trans htend)
  have hw_apply:⟪w_lim,y⟫_ℂ=L_lim y:=by
   exact InnerProductSpace.toDual_symm_apply (𝕜:=ℂ) (x:=y) (y:=WeakDual.toStrongDual L_lim)
  rw[hw_apply,heq]
 have hw_deg:∀M:Finset (Fin n),M.card≠r-1→ w_lim M=0:=by
  intro M hM
  let yM:zAu Ω:=WithLp.toLp 2 (fun M'=>if M'=M then w_lim M else 0)
  have h0:⟪w_lim,yM⟫_ℂ=0:=by
   refine hlim_eval yM 0 (Eventually.of_forall fun m=>?_)
   rw[PiLp.inner_apply,Finset.sum_eq_single M]
   ·simp[yM,hv_deg m M hM]
   ·intro M' _ hneq; simp[yM,hneq]
   ·intro hnot; exact absurd (Finset.mem_univ M) hnot
  have hself:⟪w_lim,yM⟫_ℂ=⟪w_lim M,w_lim M⟫_ℂ:=by
   rw[PiLp.inner_apply,Finset.sum_eq_single M]
   ·simp[yM]
   ·intro M' _ hneq; simp[yM,hneq]
   ·intro hnot; exact absurd (Finset.mem_univ M) hnot
  rw[hself]at h0
  exact inner_self_eq_zero.mp h0
 refine⟨w_lim,hw_deg,?_,fun J hJ ϕ hϕ_sm hϕ_supp hϕ_tsupp=>?_⟩
 ·change ‖w_lim‖≤ B
  have hm:‖WeakDual.toStrongDual L_lim‖≤ B:=by
   simpa[Metric.mem_closedBall,dist_zero_right] using hL_lim_mem
  simpa[w_lim,LinearIsometryEquiv.norm_map] using hm
 ·obtain⟨M0,hM0⟩:∃M0:ℕ,∀z∈tsupport ϕ,Φ z≤ (M0:ℝ):=by
   rcases (tsupport ϕ).eq_empty_or_nonempty with hempty | hne
   ·exact⟨0,fun z hz=>by simp[hempty]at hz⟩
   ·obtain⟨z0,_,hmax⟩:=hϕ_supp.exists_isMaxOn hne (hΦ.continuousOn.mono hϕ_tsupp)
    obtain⟨M0,hgt⟩:=exists_nat_gt (Φ z0)
    exact⟨M0,fun z hz=>le_trans (hmax hz) hgt.le⟩
  let yf:Form n:=fun M z=>
   ∑j∈J,if M=J.erase j then sgn j J*(Qa (lam z/2):ℂ)*conj (zAa j ϕ z) else 0
  have hyf_L2:∀M,MemLp (yf M) 2 (volume.restrict Ω):=fun M=>by
   refine memLp_finsetSum J fun j _=>?_
   by_cases hM:M=J.erase j
   ·simp only[hM,↓reduceIte]
    exact zAp hΩ hϕ_supp hϕ_tsupp
     ((continuousOn_const.mul hexpc).mul (Complex.continuous_conj.comp (zAs j hϕ_sm).continuous).continuousOn)
     fun z hz=>by
      have h0:zAa j ϕ z=0:=
       image_eq_zero_of_notMem_tsupport fun hm=>hz (zAi j hm)
      simp[h0]
   ·simp[hM]
  let y_test:zAu Ω:=zBb yf hyf_L2
  have hpair_any:∀x:zAu Ω,⟪x,y_test⟫_ℂ=
    conj (∑j∈J,sgn j J*∫z in Ω,zAc lam x (J.erase j) z*zAa j ϕ z):=fun x=>by
   rw[zBu,map_sum]
   have hterm:∀M:Finset (Fin n),
     (∫z in Ω,conj ((x M:E n→ ℂ) z)*(y_test M:E n→ ℂ) z)=
     ∑j∈J,if M=J.erase j then
      sgn j J*conj (∫z in Ω,zAc lam x (J.erase j) z*zAa j ϕ z) else 0:=fun M=>by
    have hae:(fun z=>conj ((x M:E n→ ℂ) z)*(y_test M:E n→ ℂ) z)=ᵐ[volume.restrict Ω]
      fun z=>∑j∈J,if M=J.erase j then
       sgn j J*conj (zAc lam x (J.erase j) z*zAa j ϕ z) else 0:=by
     filter_upwards[zAv yf hyf_L2 M]with z hz
     rw[hz]; dsimp only[yf]; rw[Finset.mul_sum]
     refine Qd rfl fun j _=>?_
     by_cases hM:M=J.erase j
     ·subst hM; simp only[↓reduceIte,zAc,map_mul,Complex.conj_ofReal]; ring
     ·simp[hM]
    rw[integral_congr_ae hae]
    have hi:∀j∈J,IntegrableOn (fun z=>if M=J.erase j then
      sgn j J*conj (zAc lam x (J.erase j) z*zAa j ϕ z) else 0) Ω volume:=fun j _=>by
     by_cases hM:M=J.erase j
     ·subst hM; simp only[↓reduceIte]
      have hc:MemLp (fun z=>sgn j J*(Qa (lam z/2):ℂ)*conj (zAa j ϕ z)) 2 (volume.restrict Ω):=
       zAp hΩ hϕ_supp hϕ_tsupp
        ((continuousOn_const.mul hexpc).mul (Complex.continuous_conj.comp (zAs j hϕ_sm).continuous).continuousOn)
        fun z hz=>by
         have h0:zAa j ϕ z=0:=
          image_eq_zero_of_notMem_tsupport fun hm=>hz (zAi j hm)
         simp[h0]
      have hx_conj:MemLp (fun z=>conj ((x (J.erase j):E n→ ℂ) z)) 2 (volume.restrict Ω):=
       (Lp.memLp (x (J.erase j))).mono
        (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.memLp _).aestronglyMeasurable)
        (Eventually.of_forall fun z=>by simp)
      refine(hc.integrable_mul hx_conj).congr (Eventually.of_forall fun z=>?_)
      change (sgn j J*(Qa (lam z/2):ℂ)*conj (zAa j ϕ z))*conj ((x (J.erase j):E n→ ℂ) z)=
       sgn j J*conj ((x (J.erase j):E n→ ℂ) z*(Qa (lam z/2):ℂ)*zAa j ϕ z)
      rw[map_mul,map_mul,Complex.conj_ofReal]; ring
     ·simp[hM]
    rw[integral_finsetSum J hi]
    refine Qd rfl fun j _=>?_
    by_cases hM:M=J.erase j
    ·simp only[hM,↓reduceIte,integral_const_mul,integral_conj]
    ·simp[hM]
   simp_rw[hterm]
   rw[Finset.sum_comm]
   refine Qd rfl fun j _=>by simp[map_mul,zCi]
  have hev:∀ᶠm in atTop,⟪v m,y_test⟫_ℂ=conj (-(∫z in Ω,g J z*ϕ z)):=by
   refine Filter.eventually_atTop.mpr ⟨M0,fun m hm=>?_⟩
   rw[hpair_any (v m)]
   have hm_le:∀z∈tsupport ϕ,Φ z≤ (m:ℝ):=fun z hz=>
    le_trans (hM0 z hz) (by exact_mod_cast hm)
   have hd:=hv_dbar m J hJ ϕ hϕ_sm hϕ_supp hϕ_tsupp hm_le
   congr 1; rw[hd,neg_neg]
  have hlim_eq:=hlim_eval y_test (conj (-(∫z in Ω,g J z*ϕ z))) hev
  rw[hpair_any w_lim]at hlim_eq
  have hconj:=congrArg conj hlim_eq
  simp only[Complex.conj_conj]at hconj
  calc ∫z in Ω,g J z*ϕ z= -(-(∫z in Ω,g J z*ϕ z)):=(neg_neg _).symm
   _= -(∑j∈J,sgn j J*∫z in Ω,zAc lam w_lim (J.erase j) z*zAa j ϕ z):=by rw[←hconj]
end S5
namespace GA
open Set MeasureTheory Filter Topology GA.HD
open scoped ContDiff ComplexConjugate BigOperators Classical
lemma zEw {n:ℕ}(k:ℕ)(w:Form n)(hw:∀M,ContDiff ℝ ∞ (w M))
 (L:Finset (Fin n))(z:E n) :
 S5.zAd (k+1) (S5.zAd k w) L z=0:=by
 by_cases hL:L.card=k+1+1
 ·simp only[S5.zAd,hL,↓reduceIte]
  have hinner:∀j∈L,zAa j (fun x=>S5.zAd k w (L.erase j) x) z=
    ∑i∈L.erase j,S5.sgn i (L.erase j)*zAa j (zAa i (w ((L.erase j).erase i))) z:=by
   intro j hj
   have hcard:(L.erase j).card=k+1:=by rw[Finset.card_erase_of_mem hj,hL]; omega
   have heq:(fun x=>S5.zAd k w (L.erase j) x)=
     fun x=>∑i∈L.erase j,S5.sgn i (L.erase j)*zAa i (w ((L.erase j).erase i)) x:=by
    funext x; simp[S5.zAd,hcard]
   rw[heq]
   have hd:∀i∈L.erase j,Qc ℝ (fun x=>S5.sgn i (L.erase j)*zAa i (w ((L.erase j).erase i)) x) z:=
    fun i _=>((S5.zAs i (hw _)).differentiable (by simp) z).const_mul _
   have hfd:fderiv ℝ (fun x=>∑i∈L.erase j,S5.sgn i (L.erase j)*zAa i (w ((L.erase j).erase i)) x) z=
     ∑i∈L.erase j,fderiv ℝ (fun x=>S5.sgn i (L.erase j)*zAa i (w ((L.erase j).erase i)) x) z:=
    fderiv_fun_sum hd
   have hconst:∀i∈L.erase j,∀v:E n,
     fderiv ℝ (fun x=>S5.sgn i (L.erase j)*zAa i (w ((L.erase j).erase i)) x) z v=
      S5.sgn i (L.erase j)*fderiv ℝ (zAa i (w ((L.erase j).erase i))) z v:=fun i _ v=>by
    have h:=((S5.zAs i (hw ((L.erase j).erase i))).differentiable (by simp) z).hasFDerivAt.const_mul (S5.sgn i (L.erase j))
    simpa[smul_eq_mul] using congrArg (fun T=>T v) h.fderiv
   rw[S5.zAj,hfd]
   simp only[ContinuousLinearMap.coe_sum',Finset.sum_apply,Finset.mul_sum,Finset.sum_div,←Finset.sum_add_distrib]
   refine Qd rfl fun i hi=>?_
   rw[hconst i hi,hconst i hi,S5.zAj]; ring
  let F:Fin n× Fin n→ ℂ:=fun p=>
   S5.sgn p.1 L*S5.sgn p.2 (L.erase p.1)*zAa p.1 (zAa p.2 (w ((L.erase p.1).erase p.2))) z
  let P:Finset (Fin n× Fin n):=(L×ˢ L).filter (fun p=>p.1≠p.2)
  have hsum_eq:(∑j∈L,S5.sgn j L*zAa j (S5.zAd k w (L.erase j)) z)=∑p∈P,F p:=by
   have h1:(∑j∈L,S5.sgn j L*zAa j (S5.zAd k w (L.erase j)) z)=
     ∑j∈L,∑i∈L.erase j,F (j,i):=by
    refine Qd rfl fun j hj=>?_
    rw[hinner j hj,Finset.mul_sum]
    refine Qd rfl fun i _=>by dsimp only[F]; ring
   rw[h1,Finset.sum_sigma']
   refine Finset.sum_nbij (fun s=>(s.1,s.2)) ?_ ?_ ?_ ?_
   ·intro s hs
    simp only[Finset.mem_sigma,Finset.mem_erase]at hs
    simp only[P,Finset.mem_filter,Finset.mem_product]
    exact⟨⟨hs.1,hs.2.2⟩,hs.2.1.symm⟩
   ·intro s1 _ s2 _ heq
    cases s1; cases s2; simp only[Prod.mk.injEq]at heq; rcases heq with ⟨rfl,rfl⟩; rfl
   ·intro p hp
    simp only[P,Finset.mem_coe,Finset.mem_filter,Finset.mem_product]at hp
    exact⟨⟨p.1,p.2⟩,by simp[hp.1.1,hp.1.2,hp.2.symm],rfl⟩
   ·intro _ _; rfl
  have hS_neg:(∑p∈P,F p)= -(∑p∈P,F p):=by
   rw[←Finset.sum_neg_distrib]
   refine Finset.sum_nbij (fun p=>(p.2,p.1)) ?_ ?_ ?_ ?_
   ·intro p hp
    simp only[P,Finset.mem_filter,Finset.mem_product]at hp ⊢
    exact⟨⟨hp.1.2,hp.1.1⟩,hp.2.symm⟩
   ·intro p1 _ p2 _ heq
    cases p1; cases p2; simp only[Prod.mk.injEq]at heq; rcases heq with ⟨rfl,rfl⟩; rfl
   ·intro p hp
    simp only[P,Finset.mem_coe,Finset.mem_filter,Finset.mem_product]at hp
    exact⟨(p.2,p.1),by simp[P,hp.1.1,hp.1.2,hp.2.symm],rfl⟩
   ·intro p hp
    simp only[P,Finset.mem_filter,Finset.mem_product]at hp
    dsimp only[F]
    have hflip:S5.sgn p.2 L*S5.sgn p.1 (L.erase p.2)= -(S5.sgn p.1 L*S5.sgn p.2 (L.erase p.1)):=
     S12.zHa hp.1.2 hp.1.1 hp.2.symm
    rw[hflip,Finset.erase_right_comm,
     S12.zKa ((hw _).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) p.2 p.1]
    ring
  rw[hsum_eq]
  have h2:(2:ℂ)*(∑p∈P,F p)=0:=by
   have:(∑p∈P,F p)+(∑p∈P,F p)=0:=eq_neg_iff_add_eq_zero.mp hS_neg
   linear_combination this
  exact(mul_eq_zero.mp h2).resolve_left (by norm_num)
 ·simp[S5.zAd,hL]
end GA
end
section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
namespace GA
open GA.HD
lemma zHi {n:ℕ}(v:E n):v=∑j,((v j).re•EuclideanSpace.single j (1:ℂ)+
 (v j).im•EuclideanSpace.single j Qg):=by
 ext i
 simp[Pi.single_apply,Finset.sum_add_distrib,Complex.re_add_im]
lemma clm_I {n:ℕ}(L:E n→L[ℝ] ℂ)
 (h:∀j,L (EuclideanSpace.single j Qg)=Qg*L (EuclideanSpace.single j 1))
 (v:E n):L (Qg•v)=Qg*L v:=by
 conv_rhs=>rw[zHi v]
 rw[zHi (Qg•v)]
 simp only[map_sum,map_add,map_smul,h,Finset.mul_sum]
 refine Qd rfl fun j _=>?_
 simp[Complex.real_smul]
 linear_combination (-(v j).im*L (EuclideanSpace.single j 1))*Complex.I_sq
lemma zFt {n:ℕ}{f:E n→ ℂ}{x:E n}(hf:Qc ℝ f x)
 (h:∀j,zAa j f x=0):Qc ℂ f x:=by
 have hI:=clm_I (fderiv ℝ f x) fun j=>by
  have:=h j
  unfold zAa at this
  linear_combination (-2*Qg)*this+fderiv ℝ f x (EuclideanSpace.single j Qg)*
   Complex.I_sq
 rw[differentiableAt_iff_restrictScalars ℝ hf]
 refine⟨⟨⟨⟨fderiv ℝ f x,map_add _⟩,fun c v=>?_⟩,(fderiv ℝ f x).continuous⟩,rfl⟩
 have hc:c•v=c.re•v+c.im•(Qg•v):=by
  conv_lhs=>rw[←Complex.re_add_im c]
  rw[add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
 simp only[RingHom.id_apply,hc,map_add,map_smul,hI,Complex.real_smul,smul_eq_mul]
 conv_rhs=>rw[←Complex.re_add_im c]
 ring
lemma zJs {n:ℕ}{ε:ℝ}(hε:0< ε){c:ℂ}(hc:‖c‖=1)(t:E n) :
 S4.zAf hε (c•t)=S4.zAf hε t:=by
 simp[S4.zAf,S4.zBv,norm_smul,hc]
lemma zMx {n:ℕ}{c:ℂ}(hc:‖c‖=1) :
 MeasurePreserving (fun z:E n=>c•z) volume volume:=by
 have hc0:c≠0:=fun h=>by simp[h]at hc
 let e:E n ≃ₗᵢ[ℝ] E n:=
  ⟨(LinearEquiv.smulOfNeZero ℂ (E n) c hc0).restrictScalars ℝ,fun z=>by
   change ‖c•z‖=‖z‖
   rw[norm_smul,hc,one_mul]⟩
 exact e.measurePreserving
lemma zJu {n:ℕ}{f:E n→ ℂ}{x:E n}{R ε:ℝ}(hε:0< ε)(hR:ε< R)
 (hf:DifferentiableOn ℂ f (Metric.ball x R)):S4.zAe hε f x=f x:=by
 classical
 let H:E n→ ℂ:=(Metric.ball x R).piecewise f 0
 have hH:Measurable H:=hf.continuousOn.measurable_piecewise continuousOn_const measurableSet_ball
 have hsub:Metric.closedBall x ε⊆Metric.ball x R:=Metric.closedBall_subset_ball hR
 obtain⟨M,hM⟩:=(isCompact_closedBall x ε).exists_bound_of_continuousOn
  (hf.continuousOn.mono hsub)
 let e:ℝ→ ℂ:=fun θ=>Complex.exp (θ*Qg)
 have he:Continuous e:=by fun_prop
 have hen:∀θ,‖e θ‖=1:=fun θ=>Complex.norm_exp_ofReal_mul_I θ
 let ν:Measure ℝ:=volume.restrict (Set.Ioc 0 (2*Real.pi))
 let ρ:E n→ ℂ:=fun t=>(S4.zAf hε t:ℂ)
 have hρc:Continuous ρ:=Complex.continuous_ofReal.comp (S4.zAm hε).continuous
 have hmem:∀(θ:ℝ) (t:E n),‖t‖≤ ε→ x-e θ•t∈Metric.closedBall x ε:=fun θ t ht=>by
  simpa[dist_eq_norm,norm_smul,hen] using ht
 have hρ0:∀t:E n,¬ ‖t‖≤ ε→ ρ t=0:=fun t ht=>by
  simp[ρ,S4.zBc hε (not_le.1 ht)]
 have hGm:Measurable fun p:ℝ× E n=>ρ p.2*H (x-e p.1•p.2):=
  (hρc.measurable.comp measurable_snd).mul (hH.comp (by fun_prop))
 have hint:Integrable (Function.uncurry fun (θ:ℝ) (t:E n)=>ρ t*H (x-e θ•t))
   (ν.prod volume):=by
  have h1:Integrable (fun p:ℝ× E n=>S4.zAf hε p.2*M) (ν.prod volume):=
   ((S4.zCb hε).mul_const M).comp_snd ν
  refine h1.mono' hGm.aestronglyMeasurable (Eventually.of_forall fun p=>?_)
  simp only[Function.uncurry]
  by_cases hp:‖p.2‖≤ ε
  ·have h2:=hmem p.1 p.2 hp
   rw[norm_mul]
   have h3:H (x-e p.1•p.2)=f (x-e p.1•p.2):=piecewise_eq_of_mem _ _ _ (hsub h2)
   rw[h3]
   have h4:‖ρ p.2‖=S4.zAf hε p.2:=by
    simp[ρ,abs_of_nonneg (S4.zCc hε p.2)]
   rw[h4]
   exact mul_le_mul_of_nonneg_left (hM _ h2) (S4.zCc hε _)
  ·rw[hρ0 _ hp,S4.zBc hε (not_le.1 hp)]; simp
 have hswap:=integral_integral_swap hint
 have hL:∀θ:ℝ,∫t,ρ t*H (x-e θ•t)=S4.zAe hε f x:=by
  intro θ
  have hne:e θ≠0:=Complex.exp_ne_zero _
  have h2:=(zMx (n:=n) (hen θ)).integral_comp
   (Homeomorph.smulOfNeZero (e θ) hne).measurableEmbedding (fun t=>ρ t*f (x-t))
  rw[S4.zCx,←h2]
  refine integral_congr_ae (Eventually.of_forall fun t=>?_)
  simp only[ρ,zJs hε (hen θ)]
  by_cases ht:‖t‖≤ ε
  ·have h3:H (x-e θ•t)=f (x-e θ•t):=piecewise_eq_of_mem _ _ _ (hsub (hmem θ t ht))
   rw[h3]
  ·have:=hρ0 t ht
   simp only[ρ]at this
   rw[this]; simp
 have hRt:∀t:E n,∫θ,ρ t*H (x-e θ•t) ∂ν=ρ t*(2*Real.pi*f x):=by
  intro t
  by_cases ht:‖t‖≤ ε
  ·rw[integral_const_mul]
   congr 1
   have h1:∀θ,H (x-e θ•t)=f (x-e θ•t):=fun θ=>
    piecewise_eq_of_mem _ _ _ (hsub (hmem θ t ht))
   simp only[h1]
   have hd:DiffContOnCl ℂ (fun w:ℂ=>f (x-w•t)) (Metric.ball 0 |(1:ℝ)|):=by
    apply DifferentiableOn.diffContOnCl
    intro w hw
    have hw1:‖w‖≤ 1:=by
     rw[abs_one,closure_ball _ one_ne_zero]at hw; simpa using hw
    have h5:x-w•t∈Metric.ball x R:=by
     simp only[Metric.mem_ball,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul]
     nlinarith[norm_nonneg t,norm_nonneg w]
    exact((hf.differentiableAt (Metric.isOpen_ball.mem_nhds h5)).comp w
     (by fun_prop:Qc ℂ (fun w:ℂ=>x-w•t) w)).differentiableWithinAt
   have h6:=hd.circleAverage
   rw[Real.circleAverage,intervalIntegral.integral_of_le (by positivity)]at h6
   simp only[zero_smul,sub_zero,circleMap,Complex.ofReal_one,one_mul,zero_add]at h6
   rw[←h6,Complex.real_smul]
   have:(Real.pi:ℂ)≠0:=by simp[Real.pi_ne_zero]
   push_cast
   field_simp
   rfl
  ·simp[hρ0 t ht]
 simp only[hL,hRt]at hswap
 rw[integral_mul_const,integral_const]at hswap
 have h7:∫t:E n,ρ t=1:=by
  simp only[ρ]
  rw[integral_complex_ofReal,S4.zBq hε]; simp
 rw[h7,one_mul]at hswap
 have h8:ν.real Set.univ=2*Real.pi:=by
  simp[ν,Real.pi_pos.le]
 rw[h8,Complex.real_smul]at hswap
 have:(Real.pi:ℂ)≠0:=by simp[Real.pi_ne_zero]
 push_cast at hswap
 exact mul_left_cancel₀ (mul_ne_zero two_ne_zero this) hswap
lemma zJc {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω){u:E n→ ℂ}
 (hu:MemLp (Ω.indicator u) 2 volume)
 (h:∀j:Fin n,∀φ:E n→ ℂ,ContDiff ℝ ∞ φ→ HasCompactSupport φ→ tsupport φ⊆Ω→
 ∫z in Ω,u z*zAa j φ z=0){ε:ℝ}(hε:0< ε){x:E n}
 (hx:Metric.closedBall x ε⊆Ω)(j:Fin n) :
 zAa j (S4.zAe hε (Ω.indicator u)) x=0:=by
 rw[S4.zFd hε (hu.locallyIntegrable (by norm_num)) j x]
 let ρ:E n→ ℂ:=fun t=>(S4.zAf hε t:ℂ)
 have hρ:ContDiff ℝ ∞ ρ:=Complex.ofRealCLM.contDiff.comp (S4.zAm hε)
 let φ:E n→ ℂ:=fun t=>ρ (x-t)
 have hφ:ContDiff ℝ ∞ φ:=hρ.comp (contDiff_const.sub contDiff_id)
 have hsupp:tsupport φ⊆Metric.closedBall x ε:=by
  refine closure_minimal (fun t ht=>?_) Metric.isClosed_closedBall
  by_contra hn
  refine ht ?_
  simp only[Metric.mem_closedBall,not_le,dist_comm t x,dist_eq_norm]at hn
  simp[φ,ρ,S4.zBc hε hn]
 have h1:=h j φ hφ (Qf (isCompact_closedBall x ε)
  ((subset_tsupport _).trans hsupp)) (hsupp.trans hx)
 have h2:∀t,zAa j φ t= - zAa j ρ (x-t):=by
  intro t
  have h3:HasFDerivAt φ ((fderiv ℝ ρ (x-t)).comp (-(ContinuousLinearMap.id ℝ (E n)))) t:=by
   have h4:=((hρ.differentiable (by simp)) (x-t)).hasFDerivAt
   have h5:HasFDerivAt (fun s:E n=>x-s) (-(ContinuousLinearMap.id ℝ (E n))) t:=
    (hasFDerivAt_id t).const_sub x
   exact HasFDerivAt.comp t h4 h5
  unfold zAa
  rw[h3.fderiv]
  simp
  ring
 rw[←integral_indicator hΩ.measurableSet]at h1
 rw[←neg_eq_zero,←integral_neg,←h1]
 refine integral_congr_ae (Eventually.of_forall fun t=>?_)
 by_cases ht:t∈Ω
 ·simp only[indicator_of_mem ht,h2]
  ring
 ·simp[indicator_of_notMem ht]
lemma zHf {n:ℕ}{ε:ℝ}(hε:0< ε){f:E n→ ℂ}(hf:MemLp f 2 volume) :
 MemLp (S4.zAe hε f) 2 volume:=
 (memLp_two_iff_integrable_sq_norm
  (S4.zBa hε (hf.locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable).2
  (S4.zBw hε hf).1
lemma zLv {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω){u:E n→ ℂ}
 (hu:MemLp (Ω.indicator u) 2 volume)
 (h:∀j:Fin n,∀φ:E n→ ℂ,ContDiff ℝ ∞ φ→ HasCompactSupport φ→ tsupport φ⊆Ω→
 ∫z in Ω,u z*zAa j φ z=0){x₀:E n}(hx₀:x₀∈Ω) :
 ∃r> 0,∃g:E n→ ℂ,Metric.ball x₀ r⊆Ω∧DifferentiableOn ℂ g (Metric.ball x₀ r)∧
 u=ᵐ[volume.restrict (Metric.ball x₀ r)] g:=by
  obtain⟨R,hR,hball⟩:=Metric.isOpen_iff.1 hΩ x₀ hx₀
  have hε:0< R/4:=by positivity
  set U:=Ω.indicator u with hU
  have hdiff:∀{δ:ℝ} (hδ:0< δ) (y:E n),dist y x₀+δ< R→
      Qc ℂ (S4.zAe hδ U) y:=fun {δ} hδ y hy=>
    zFt ((S4.zBa hδ (hu.locallyIntegrable (by norm_num))).differentiable
      (by simp) y) fun j=>zJc hΩ hu h hδ (fun z hz=>hball (by
        rw[Metric.mem_ball]; rw[Metric.mem_closedBall]at hz
        linarith[dist_triangle z y x₀])) j
  have hBΩ:Metric.ball x₀ (R/4)⊆Ω:=(Metric.ball_subset_ball (by linarith)).trans hball
  refine⟨R/4,hε,S4.zAe hε U,hBΩ,fun y hy=>(hdiff hε y (by
    rw[Metric.mem_ball]at hy; linarith)).differentiableWithinAt,?_⟩
  let δ:ℕ→ ℝ:=fun k=>R/4/(k+1)
  have hδ:∀k,0< δ k:=fun k=>by positivity
  have hδ4:∀k,δ k≤ R/4:=fun k=>div_le_self hε.le (by simp)
  have hδ0:Tendsto δ atTop (𝓝 0):=by
    simpa[δ,div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (R/4)
  have hlim:=S4.zCa hu hδ hδ0
  have hgL:=zHf hε hu
  have hDi:Integrable (fun x=>‖U x-S4.zAe hε U x‖^2) volume:=
    (memLp_two_iff_integrable_sq_norm (hu.sub hgL).1).1 (hu.sub hgL)
  have key:∀k,∫x in Metric.ball x₀ (R/4),‖U x-S4.zAe hε U x‖^2≤
      4*∫x,‖S4.zAe (hδ k) U x-U x‖^2:=by
    intro k
    have hw:=zHf (hδ k) hu
    have hy:=S4.zBw hε (hw.sub hu)
    have hi2:Integrable (fun x=>‖S4.zAe (hδ k) U x-U x‖^2) volume:=
      (memLp_two_iff_integrable_sq_norm (hw.sub hu).1).1 (hw.sub hu)
    have hi1:=hy.1
    have hpt:∀x∈Metric.ball x₀ (R/4),‖U x-S4.zAe hε U x‖^2≤
        2*‖S4.zAe (hδ k) U x-U x‖^2+
        2*‖S4.zAe hε (S4.zAe (hδ k) U-U) x‖^2:=by
      intro x hx
      rw[Metric.mem_ball]at hx
      have hmv:S4.zAe hε (S4.zAe (hδ k) U) x=S4.zAe (hδ k) U x:=
        zJu (R:=3*R/8) hε (by linarith) fun y hy=>
          (hdiff (hδ k) y (by
            rw[Metric.mem_ball]at hy
            linarith[dist_triangle y x x₀,hδ4 k])).differentiableWithinAt
      have hs:S4.zAe hε (S4.zAe (hδ k) U-U) x=
          S4.zAe (hδ k) U x-S4.zAe hε U x:=by
        rw[←hmv]; exact S4.zJe hε hw hu x
      rw[hs]
      have:U x-S4.zAe hε U x=
        (S4.zAe (hδ k) U x-S4.zAe hε U x)-(S4.zAe (hδ k) U x-U x):=by ring
      rw[this]
      have h1:=norm_sub_le (S4.zAe (hδ k) U x-S4.zAe hε U x) (S4.zAe (hδ k) U x-U x)
      nlinarith[norm_nonneg ((S4.zAe (hδ k) U x-S4.zAe hε U x) -
        (S4.zAe (hδ k) U x-U x)),sq_nonneg (‖S4.zAe (hδ k) U x-S4.zAe hε U x‖ -
        ‖S4.zAe (hδ k) U x-U x‖)]
    calc _≤ ∫x in Metric.ball x₀ (R/4),(2*‖S4.zAe (hδ k) U x-U x‖^2+
          2*‖S4.zAe hε (S4.zAe (hδ k) U-U) x‖^2):=
          setIntegral_mono_on hDi.integrableOn
            ((hi2.const_mul 2).add (hi1.const_mul 2)).integrableOn measurableSet_ball hpt
      _≤ ∫x,(2*‖S4.zAe (hδ k) U x-U x‖^2+
          2*‖S4.zAe hε (S4.zAe (hδ k) U-U) x‖^2):=
          setIntegral_le_integral ((hi2.const_mul 2).add (hi1.const_mul 2))
            (Eventually.of_forall fun x=>by positivity)
      _=2*(∫x,‖S4.zAe (hδ k) U x-U x‖^2)+
          2*∫x,‖S4.zAe hε (S4.zAe (hδ k) U-U) x‖^2:=by
          rw[integral_add (hi2.const_mul 2) (hi1.const_mul 2),integral_const_mul,integral_const_mul]
      _≤ _:=by
          have:=hy.2
          simp only[Pi.sub_apply]at this
          linarith
  have h0:∫x in Metric.ball x₀ (R/4),‖U x-S4.zAe hε U x‖^2=0:=by
    refine le_antisymm ?_ (integral_nonneg fun x=>by positivity)
    have:=hlim.const_mul 4
    rw[mul_zero]at this
    exact ge_of_tendsto' this key
  rw[integral_eq_zero_iff_of_nonneg (fun x=>by positivity) hDi.integrableOn]at h0
  filter_upwards[h0,ae_restrict_mem measurableSet_ball]with x hx hxB
  have h1:U x=u x:=indicator_of_mem (hBΩ hxB) u
  have h2:‖U x-S4.zAe hε U x‖^2=0:=hx
  rw[←h1]
  simpa[sub_eq_zero] using h2
lemma weyl {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω){u:E n→ ℂ}
 (hu:MemLp u 2 (volume.restrict Ω))
 (h:∀j:Fin n,∀φ:E n→ ℂ,ContDiff ℝ ∞ φ→ HasCompactSupport φ→ tsupport φ⊆Ω→
 ∫z in Ω,u z*zAa j φ z=0) :
 ∃h:E n→ ℂ,DifferentiableOn ℂ h Ω∧u=ᵐ[volume.restrict Ω] h:=by
 have hu':MemLp (Ω.indicator u) 2 volume:=(memLp_indicator_iff_restrict hΩ.measurableSet).2 hu
 choose! r hr g hrΩ hg hug using fun x (hx:x∈Ω)=>zLv hΩ hu' h hx
 have heq:∀x∈Ω,∀y∈Metric.ball x (r x),g y y=g x y:=by
  intro x hx y hy
  have hyΩ:=hrΩ x hx hy
  have hopen:IsOpen (Metric.ball y (r y)∩Metric.ball x (r x)):=
   Metric.isOpen_ball.inter Metric.isOpen_ball
  have h1:g y=ᵐ[volume.restrict (Metric.ball y (r y)∩Metric.ball x (r x))] g x:=by
   filter_upwards[ae_restrict_of_ae_restrict_of_subset inter_subset_left (hug y hyΩ),
    ae_restrict_of_ae_restrict_of_subset inter_subset_right (hug x hx)]with z h1 h2
   exact h1.symm.trans h2
  exact Measure.eqOn_open_of_ae_eq h1 hopen ((hg y hyΩ).continuousOn.mono inter_subset_left)
   ((hg x hx).continuousOn.mono inter_subset_right) ⟨Metric.mem_ball_self (hr y hyΩ),hy⟩
 refine⟨fun x=>g x x,fun x hx=>?_,?_⟩
 ·have hb:=Metric.ball_mem_nhds x (hr x hx)
  refine(((hg x hx).differentiableAt hb).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards[hb]with y hy using heq x hx y hy
 ·rw[Filter.EventuallyEq,ae_restrict_iff' hΩ.measurableSet,ae_iff]
  refine measure_null_of_locally_null _ fun x hx=>?_
  simp only[mem_ofPred_eq,Classical.not_imp]at hx
  refine⟨_,inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x (hr x hx.1)),?_⟩
  have h1:=hug x hx.1
  rw[Filter.EventuallyEq,ae_restrict_iff' measurableSet_ball,ae_iff]at h1
  refine measure_mono_null (fun y hy=>?_) h1
  simp only[mem_inter_iff,mem_ofPred_eq,Classical.not_imp]at hy ⊢
  exact⟨hy.2,fun h2=>hy.1.2 (h2.trans (heq x hx.1 y hy.2).symm)⟩
lemma zJa {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω){f:E n→ ℂ}
 (hf:DifferentiableOn ℂ f Ω){x:E n}(hx:x∈Ω):ContDiffAt ℝ ∞ f x:=by
 obtain⟨R,hR,hball⟩:=Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hx)
 have hε:0< R/4:=by positivity
 let F:=(Metric.ball x R).indicator f
 have hF:Integrable F volume:=(((hf.continuousOn.mono hball).integrableOn_compact
  (isCompact_closedBall x R)).mono_set Metric.ball_subset_closedBall).integrable_indicator
   measurableSet_ball
 refine(S4.zBa hε hF.locallyIntegrable).contDiffAt.congr_of_eventuallyEq ?_
 filter_upwards[Metric.ball_mem_nhds x (half_pos hR)]with y hy
 have hsub:Metric.ball y (R/2)⊆Metric.ball x R:=fun z hz=>by
  rw[Metric.mem_ball]at*
  linarith[dist_triangle z y x]
 have h1:DifferentiableOn ℂ F (Metric.ball y (R/2)):=
  (hf.mono (hsub.trans (Metric.ball_subset_closedBall.trans hball))).congr fun z hz=>
   indicator_of_mem (hsub hz) f
 rw[zJu hε (by linarith) h1]
 exact(indicator_of_mem (hsub (Metric.mem_ball_self (half_pos hR))) f).symm
lemma zLe {n:ℕ}{f:E n→ ℂ}{x:E n}(hf:Qc ℂ f x)(j:Fin n) :
 zAa j f x=0:=by
 have h1:(EuclideanSpace.single j Qg:E n)=
   Qg•EuclideanSpace.single j (1:ℂ):=by
  ext i; simp
 unfold zAa
 rw[hf.fderiv_restrictScalars ℝ,h1]
 simp only[ContinuousLinearMap.coe_restrictScalars',map_smul,smul_eq_mul]
 linear_combination (fderiv ℂ f x (EuclideanSpace.single j 1)/2)*Complex.I_mul_I
lemma zMv {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω){f:E n→ ℂ}
 (hf:DifferentiableOn ℂ f Ω)(j:Fin n){φ:E n→ ℂ}(hφ:ContDiff ℝ ∞ φ)
 (hc:HasCompactSupport φ)(hs:tsupport φ⊆Ω):∫z in Ω,f z*zAa j φ z=0:=by
 have hφ0:∀z ∉ tsupport φ,(fun z=>f z*φ z)=ᶠ[𝓝 z] 0:=fun z hz=>by
  filter_upwards[notMem_tsupport_iff_eventuallyEq.1 hz]with y hy
  simp[hy]
 have hg:ContDiff ℝ 1 fun z=>f z*φ z:=by
  rw[contDiff_iff_contDiffAt]
  intro z
  by_cases hz:z∈tsupport φ
  ·exact((zJa hΩ hf (hs hz)).of_le S4.zBz).mul
    (hφ.contDiffAt.of_le S4.zBz)
  ·exact contDiffAt_const.congr_of_eventuallyEq (hφ0 z hz)
 rw[←S12.zBs hg hc.mul_left j,←integral_indicator hΩ.measurableSet]
 refine integral_congr_ae (Eventually.of_forall fun z=>?_)
 by_cases hz:z∈Ω
 ·have h1:=hf.differentiableAt (hΩ.mem_nhds hz)
  simp only[indicator_of_mem hz]
  rw[S12.zBf j (h1.restrictScalars ℝ) (hφ.differentiable (by simp) z),
   zLe h1]
  ring
 ·simp only[indicator_of_notMem hz,zAa,(hφ0 z fun h=>hz (hs h)).fderiv_eq]
  simp
lemma zJm {α:Type*} [MeasurableSpace α]{μ:Measure α}{h:ℕ→ α→ ℂ}
 (hm:∀m,AEStronglyMeasurable (h m) μ){A:ℝ≥0∞}
 (hle:∀m,eLpNorm (h (m+1)-h m) 2 μ≤ A*2⁻¹^m){m k:ℕ}(hmk:m≤ k) :
 eLpNorm (h k-h m) 2 μ≤ 2*A*2⁻¹^m:=by
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le hmk
 have h1:∀k,eLpNorm (h (m+k)-h m) 2 μ≤ A*2⁻¹^m*∑i∈Finset.range k,2⁻¹^i:=by
  intro k
  induction k with
  | zero=>simp
  | succ k ih=>
   have h2:h (m+(k+1))-h m=(h (m+k+1)-h (m+k))+(h (m+k)-h m):=by
    rw[sub_add_sub_cancel]; rfl
   rw[h2,Finset.sum_range_succ,mul_add,add_comm (A*2⁻¹^m*_)]
   refine(eLpNorm_add_le ((hm _).sub (hm _)) ((hm _).sub (hm _)) (by norm_num)).trans ?_
   refine add_le_add ((hle _).trans ?_) ih
   rw[pow_add,mul_assoc]
 refine(h1 k).trans ?_
 have h3:∑i∈Finset.range k,(2⁻¹:ℝ≥0∞)^i≤ 2:=by
  refine(ENNReal.sum_le_tsum _).trans ?_
  rw[ENNReal.tsum_geometric,ENNReal.one_sub_inv_two,inv_inv]
 calc _≤ A*2⁻¹^m*2:=by gcongr
  _=_:=by ring
lemma zGz {α:Type*} [MeasurableSpace α]{μ:Measure α}{a b:α→ ℂ}
 (ha:AEStronglyMeasurable a μ)(hb:AEStronglyMeasurable b μ) :
 ‖∫z,a z*b z ∂μ‖ₑ≤ eLpNorm a 2 μ*eLpNorm b 2 μ:=by
 have h:=eLpNorm_smul_le_mul_eLpNorm (p:=2) (q:=2) (r:=1) hb ha
 rw[eLpNorm_one_eq_lintegral_enorm]at h
 exact(enorm_integral_le_lintegral_enorm _).trans h
lemma zLx {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω){μ:Measure (E n)}
 (hμ:μ≪ volume.restrict Ω){c C:ℝ≥0∞}(hc:c≠0)(hC:C≠ ⊤)
 (hcμ:c•volume.restrict Ω≤ μ)(hμC:μ≤ C•volume.restrict Ω)
 {h:ℕ→ E n→ ℂ}(hh:∀m,DifferentiableOn ℂ (h m) Ω){A:ℝ≥0∞}(hA:A≠ ⊤)
 (hle:∀m,eLpNorm (h (m+1)-h m) 2 μ≤ A*2⁻¹^m) :
 ∃h':E n→ ℂ,DifferentiableOn ℂ h' Ω∧∀m,eLpNorm (h' - h m) 2 μ≤ 2*A*2⁻¹^m:=by
  set ν:=volume.restrict Ω with hν
  have hmν:∀m,AEStronglyMeasurable (h m) ν:=fun m=>
    (hh m).continuousOn.aestronglyMeasurable hΩ.measurableSet
  have hmμ:∀m,AEStronglyMeasurable (h m) μ:=fun m=>(hmν m).mono_ac hμ
  obtain⟨K,hK,hKν⟩:∃K:ℝ≥0∞,K≠ ⊤∧∀g:E n→ ℂ,eLpNorm g 2 ν≤ K*eLpNorm g 2 μ:=by
    have hc0:min c 1≠0:=by simp[hc]
    have hc1:min c 1≠ ⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hi:(min c 1)⁻¹≠ ⊤:=ENNReal.inv_ne_top.2 hc0
    have h1:ν≤ (min c 1)⁻¹•μ:=by
      calc ν=(min c 1)⁻¹•(min c 1)•ν:=by
            rw[smul_smul,ENNReal.inv_mul_cancel hc0 hc1,one_smul]
        _≤ (min c 1)⁻¹•c•ν:=by gcongr; exact min_le_left _ _
        _≤ _:=by gcongr
    refine⟨(min c 1)⁻¹^(1/(2:ℝ≥0∞)).toReal,ENNReal.rpow_ne_top_of_nonneg (by simp) hi,
      fun g=>?_⟩
    rw[←smul_eq_mul,←eLpNorm_smul_measure_of_ne_top (by simp)]
    exact eLpNorm_mono_measure g h1
  obtain⟨L,hL,hLμ⟩:∃L:ℝ≥0∞,L≠ ⊤∧∀g:E n→ ℂ,eLpNorm g 2 μ≤ L*eLpNorm g 2 ν:=by
    refine⟨C^(1/(2:ℝ≥0∞)).toReal,ENNReal.rpow_ne_top_of_nonneg (by simp) hC,fun g=>?_⟩
    rw[←smul_eq_mul,←eLpNorm_smul_measure_of_ne_top (by simp)]
    exact eLpNorm_mono_measure g hμC
  have hgν:∀{m k:ℕ},m≤ k→ eLpNorm (h k-h m) 2 ν≤ K*(2*A)*2⁻¹^m:=fun hmk=>
    (hKν _).trans (by rw[mul_assoc]; gcongr; exact zJm hmμ hle hmk)
  let f:ℕ→ E n→ ℂ:=fun m=>h m-h 0
  have hD:K*(2*A)≠ ⊤:=ENNReal.mul_ne_top hK (ENNReal.mul_ne_top (by simp) hA)
  have hf:∀m,MemLp (f m) 2 ν:=fun m=>⟨(hmν m).sub (hmν 0),
    (hgν (Nat.zero_le m)).trans_lt (by simpa using hD.lt_top)⟩
  let D:=K*(2*A)+K*(2*A)
  have hDt:D≠ ⊤:=ENNReal.add_ne_top.2 ⟨hD,hD⟩
  obtain⟨u,hu,hlim⟩:=Lp.cauchy_complete_eLpNorm (μ:=ν) (p:=2) (by norm_num) hf
    (B:=fun N=>(D+1)*2⁻¹^N) (by
      rw[ENNReal.tsum_mul_left,ENNReal.tsum_geometric,ENNReal.one_sub_inv_two,inv_inv]
      exact ENNReal.mul_ne_top (by simp[hDt]) (by simp)) fun N n m hn hm=>by
        have h1:f n-f m=(h n-h N)-(h m-h N):=by simp[f]
        rw[h1]
        refine(eLpNorm_sub_le ((hmν _).sub (hmν _)) ((hmν _).sub (hmν _)) (by norm_num)).trans_lt ?_
        refine(add_le_add (hgν hn) (hgν hm)).trans_lt ?_
        rw[←add_mul]
        exact ENNReal.mul_lt_mul_left (by simp) (by simp) (ENNReal.lt_add_right hDt one_ne_zero)
  have hweak:∀j:Fin n,∀φ:E n→ ℂ,ContDiff ℝ ∞ φ→ HasCompactSupport φ→ tsupport φ⊆Ω→
      ∫z in Ω,u z*zAa j φ z=0:=by
    intro j φ hφ hφc hφs
    have hψ:MemLp (zAa j φ) 2 ν:=by
      have h1:Continuous (zAa j φ):=by
        have h2:=hφ.continuous_fderiv (by simp)
        unfold zAa
        fun_prop
      refine(h1.memLp_of_hasCompactSupport ?_).restrict Ω
      refine Qf hφc fun z hz=>?_
      by_contra hn
      have h3:φ=ᶠ[𝓝 z] 0:=notMem_tsupport_iff_eventuallyEq.1 hn
      exact hz (by simp[zAa,h3.fderiv_eq])
    have hb:∀m,‖∫z in Ω,u z*zAa j φ z‖ₑ≤
        eLpNorm (f m-u) 2 ν*eLpNorm (zAa j φ) 2 ν:=by
      intro m
      have h0:∫z in Ω,f m z*zAa j φ z=0:=
        zMv hΩ ((hh m).sub (hh 0)) j hφ hφc hφs
      have h1:∫z in Ω,(f m-u) z*zAa j φ z= -∫z in Ω,u z*zAa j φ z:=by
        have h2:=integral_sub ((hf m).integrable_mul hψ) (hu.integrable_mul hψ)
        simp only[Pi.mul_apply]at h2
        rw[←zero_sub,←h0,←hν,←h2]
        simp only[Pi.sub_apply,sub_mul]
      rw[←enorm_neg,←h1]
      exact zGz ((hf m).sub hu).1 hψ.1
    have h2:=ENNReal.Tendsto.mul_const hlim (Or.inr hψ.2.ne) (b:=eLpNorm (zAa j φ) 2 ν)
    rw[zero_mul]at h2
    exact enorm_eq_zero.1 (le_antisymm (ge_of_tendsto' h2 hb) bot_le)
  obtain⟨g,hg,hug⟩:=weyl hΩ hu hweak
  refine⟨h 0+g,(hh 0).add hg,fun m=>?_⟩
  have h1:(h 0+g)-h m=ᵐ[μ] u-f m:=by
    filter_upwards[hμ.ae_le hug]with z hz
    simp only[f,Pi.sub_apply,Pi.add_apply,hz]
    ring
  rw[eLpNorm_congr_ae h1]
  have h2:Tendsto (fun k=>L*eLpNorm (f k-u) 2 ν+2*A*2⁻¹^m) atTop
      (𝓝 (2*A*2⁻¹^m)):=by
    simpa using(ENNReal.Tendsto.const_mul hlim (Or.inr hL)).add_const (2*A*2⁻¹^m)
  refine ge_of_tendsto h2 ?_
  filter_upwards[eventually_ge_atTop m]with k hk
  have h3:u-f m=(h k-h m)-(f k-u):=by simp only[f]; abel
  rw[h3,add_comm]
  have huμ:AEStronglyMeasurable u μ:=hu.1.mono_ac hμ
  refine(eLpNorm_sub_le ((hmμ _).sub (hmμ _)) (((hmμ _).sub (hmμ _)).sub huμ) (by norm_num)).trans ?_
  exact add_le_add (zJm hmμ hle hk) (hLμ _)
end GA
end
section
noncomputable section
namespace MathlibExt.SeveralComplexVariables
open Filter Metric Set Topology
open scoped ContDiff Nat NNReal ENNReal
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
lemma zBe {g:E→ F}{x:E}{r M:ℝ}
 (hr:0< r)(hd:∀y∈closedBall x r,Qc ℂ g y)
 (hM:∀y∈closedBall x r,‖g y‖≤ M) :
 ‖fderiv ℂ g x‖≤ M/r:=by
 have hM0:0≤ M:=(norm_nonneg _).trans (hM x (mem_closedBall_self hr.le))
 refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM0 hr.le) fun v=>?_
 rcases eq_or_ne v 0 with rfl | hv
 ·simp
 have hv':0< ‖v‖:=norm_pos_iff.2 hv
 set R:=r/‖v‖ with hR
 have hR0:0< R:=div_pos hr hv'
 have hmem:∀t∈closedBall (0:ℂ) R,x+t•v∈closedBall x r:=by
  intro t ht
  rw[mem_closedBall,dist_zero_right]at ht
  rw[mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul]
  calc ‖t‖*‖v‖≤ R*‖v‖:=by gcongr
   _=r:=by rw[hR]; field_simp
 have hhd:∀t∈closedBall (0:ℂ) R,
   HasDerivAt (fun t:ℂ=>g (x+t•v)) (fderiv ℂ g (x+t•v) v) t:=by
  intro t ht
  have hl:HasDerivAt (fun t:ℂ=>x+t•v) v t:=by
   simpa using((hasDerivAt_id t).smul_const v).const_add x
  exact(hd _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t hl
 have hdc:DiffContOnCl ℂ (fun t:ℂ=>g (x+t•v)) (ball 0 R):=by
  refine DifferentiableOn.diffContOnCl ?_
  rw[closure_ball _ hR0.ne']
  exact fun t ht=>(hhd t ht).differentiableAt.differentiableWithinAt
 have hb:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0 hdc
  (fun t ht=>hM _ (hmem t (sphere_subset_closedBall ht)))
 rw[(hhd 0 (mem_closedBall_self hR0.le)).deriv,zero_smul,add_zero]at hb
 calc ‖fderiv ℂ g x v‖≤ M/R:=hb
  _=M/r*‖v‖:=by rw[hR]; field_simp
end MathlibExt.SeveralComplexVariables
end
noncomputable section
namespace MathlibExt.SeveralComplexVariables
open Filter Metric Set Topology
open scoped ContDiff Nat NNReal ENNReal
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [FiniteDimensional ℂ E] [CompleteSpace F] {f:E→ F} {s:Set E}
omit [CompleteSpace F] in
theorem zCy (hs:IsOpen s) (hf:DifferentiableOn ℂ f s) :
  ContinuousOn (fderiv ℂ f) s:=by
 have:ProperSpace E:=FiniteDimensional.proper ℂ E
 intro x₀ hx₀
 obtain⟨r,hr,hsub⟩:=Metric.nhds_basis_closedBall.mem_iff.1 (hs.mem_nhds hx₀)
 have huc:=(isCompact_closedBall x₀ r).uniformContinuousOn_of_continuous
  (hf.continuousOn.mono hsub)
 refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.2 fun ε hε=>?_)
 obtain⟨δ,hδ,hd⟩:=Metric.uniformContinuousOn_iff.1 huc (ε*(r/2)/2) (by positivity)
 refine⟨min δ (r/2),by positivity,fun {x} hx=>?_⟩
 have hx1:=hx.trans_le (min_le_left _ _)
 have hx2:=hx.trans_le (min_le_right _ _)
 rw[dist_eq_norm]at hx1 hx2
 have hm1:∀y∈closedBall x₀ (r/2),y∈closedBall x₀ r:=fun y hy=>
  closedBall_subset_closedBall (by linarith) hy
 have hm2:∀y∈closedBall x₀ (r/2),y+(x-x₀)∈closedBall x₀ r:=by
  intro y hy
  rw[mem_closedBall,dist_eq_norm]at hy ⊢
  calc ‖y+(x-x₀)-x₀‖=‖(y-x₀)+(x-x₀)‖:=by congr 1; abel
   _≤ ‖y-x₀‖+‖x-x₀‖:=norm_add_le _ _
   _≤ r:=by linarith
 have hda:∀y∈closedBall x₀ r,Qc ℂ f y:=fun y hy=>
  (hf y (hsub hy)).differentiableAt (hs.mem_nhds (hsub hy))
 have hda2:∀y∈closedBall x₀ (r/2),
   HasFDerivAt (fun w=>f (w+(x-x₀))) (fderiv ℂ f (y+(x-x₀))) y:=by
  intro y hy
  exact(hasFDerivAt_comp_add_right (x-x₀)).2 (hda _ (hm2 y hy)).hasFDerivAt
 have hb:=zBe
  (g:=fun w=>f (w+(x-x₀))-f w) (x:=x₀) (r:=r/2) (M:=ε*(r/2)/2)
  (by positivity) (fun y hy=>(hda2 y hy).differentiableAt.sub (hda y (hm1 y hy)))
  (fun y hy=>by
   rw[←dist_eq_norm]
   exact(hd _ (hm2 y hy) _ (hm1 y hy) (by simpa[dist_eq_norm] using hx1)).le)
 have hx₀':x₀∈closedBall x₀ (r/2):=mem_closedBall_self (by positivity)
 rw[((hda2 x₀ hx₀').fun_sub (hda x₀ (hm1 _ hx₀')).hasFDerivAt).fderiv,add_sub_cancel]at hb
 rw[dist_eq_norm]
 calc _≤ ε*(r/2)/2/(r/2):=hb
  _=ε/2:=by field_simp
  _< ε:=half_lt_self hε
lemma zEd (hs:IsOpen s)(hf:DifferentiableOn ℂ f s)(v:E) :
 DifferentiableOn ℂ (fun x=>fderiv ℂ f x v) s:=by
 have:ProperSpace E:=FiniteDimensional.proper ℂ E
 intro x₀ hx₀
 obtain⟨r,hr,hsub⟩:=Metric.nhds_basis_closedBall.mem_iff.1 (hs.mem_nhds hx₀)
 have hfc:=zCy hs hf
 obtain⟨M,hM⟩:=(isCompact_closedBall x₀ r).exists_bound_of_continuousOn (hfc.mono hsub)
 set R:ℝ:=r/(2*(‖v‖+1)) with hR
 have hR0:0< R:=by positivity
 have hRv:R*‖v‖≤ r/2:=by
  rw[hR,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) two_pos]
  nlinarith[norm_nonneg v]
 have hmem:∀x∈ball x₀ (r/2),∀t∈closedBall (0:ℂ) R,x+t•v∈closedBall x₀ r:=by
  intro x hx t ht
  rw[mem_ball,dist_eq_norm]at hx
  rw[mem_closedBall,dist_zero_right]at ht
  rw[mem_closedBall,dist_eq_norm]
  calc ‖x+t•v-x₀‖=‖(x-x₀)+t•v‖:=by congr 1; abel
   _≤ ‖x-x₀‖+‖t‖*‖v‖:=by rw[←norm_smul]; exact norm_add_le _ _
   _≤ r/2+R*‖v‖:=by gcongr
   _≤ r:=by linarith
 have hda:∀y∈closedBall x₀ r,HasFDerivAt f (fderiv ℂ f y) y:=fun y hy=>
  ((hf y (hsub hy)).differentiableAt (hs.mem_nhds (hsub hy))).hasFDerivAt
 have hγ:∀θ,circleMap (0:ℂ) R θ∈closedBall (0:ℂ) R:=circleMap_mem_closedBall 0 hR0.le
 have hγc:Continuous (circleMap (0:ℂ) R):=continuous_circleMap 0 R
 set c:ℝ→ ℂ:=fun θ=>circleMap 0 R θ*Qg*((circleMap 0 R θ-0)^2)⁻¹ with hc
 have hcc:Continuous c:=by
  refine(hγc.mul continuous_const).mul (Continuous.inv₀ (by fun_prop) fun θ=>?_)
  rw[sub_zero]
  exact pow_ne_zero 2 (circleMap_ne_center hR0.ne')
 have hx₀b:x₀∈ball x₀ (r/2):=mem_ball_self (by positivity)
 have hcf:∀x∈ball x₀ (r/2),Continuous fun θ=>c θ•f (x+circleMap 0 R θ•v):=by
  intro x hx
  refine hcc.smul (continuous_iff_continuousAt.2 fun θ=>?_)
  exact ContinuousAt.comp (f:=fun θ=>x+circleMap 0 R θ•v)
   (hda _ (hmem x hx _ (hγ θ))).continuousAt (by fun_prop)
 have hcf':Continuous fun θ=>c θ•fderiv ℂ f (x₀+circleMap 0 R θ•v):=by
  refine hcc.smul (continuous_iff_continuousAt.2 fun θ=>?_)
  exact ContinuousAt.comp (f:=fun θ=>x₀+circleMap 0 R θ•v)
   (hfc.continuousAt (hs.mem_nhds (hsub (hmem x₀ hx₀b _ (hγ θ))))) (by fun_prop)
 have hD:=intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜:=ℂ)
  (μ:=MeasureTheory.volume) (a:=0) (b:=2*Real.pi)
  (F:=fun x θ=>c θ•f (x+circleMap 0 R θ•v))
  (F':=fun x θ=>c θ•fderiv ℂ f (x+circleMap 0 R θ•v))
  (bound:=fun θ=>‖c θ‖*M) (isOpen_ball.mem_nhds hx₀b)
  (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx₀b)
   fun x hx=>(hcf x hx).aestronglyMeasurable)
  ((hcf x₀ hx₀b).intervalIntegrable _ _) hcf'.aestronglyMeasurable
  (.of_forall fun θ _ x hx=>by
   rw[norm_smul]
   exact mul_le_mul_of_nonneg_left (hM _ (hmem x hx _ (hγ θ))) (norm_nonneg _))
  ((hcc.norm.mul continuous_const).intervalIntegrable _ _)
  (.of_forall fun θ _ x hx=>by
   have:=(hasFDerivAt_comp_add_right (circleMap 0 R θ•v)).2 (hda _ (hmem x hx _ (hγ θ)))
   exact this.const_smul (c θ))
 refine DifferentiableAt.differentiableWithinAt ?_
 refine(hD.differentiableAt.const_smul ((2*Real.pi*Qg:ℂ)⁻¹)).congr_of_eventuallyEq ?_
 filter_upwards[isOpen_ball.mem_nhds hx₀b]with x hx
 have hlin:∀t:ℂ,HasDerivAt (fun t:ℂ=>x+t•v) v t:=fun t=>by
  simpa using((hasDerivAt_id t).smul_const v).const_add x
 have hU:IsOpen ((fun t:ℂ=>x+t•v) ⁻¹' s):=
  hs.preimage (by fun_prop)
 have h1:=Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
  (f:=fun t:ℂ=>f (x+t•v)) hU (c:=0) (w₀:=0) (R:=R)
  (fun t ht=>hsub (hmem x hx t ht))
  (hf.comp (fun t _=>(hlin t).differentiableAt.differentiableWithinAt) fun t ht=>ht)
  (mem_ball_self hR0)
 have h2:HasDerivAt (fun t:ℂ=>f (x+t•v)) (fderiv ℂ f x v) 0:=by
  have h0:=hda (x+(0:ℂ)•v) (hmem x hx 0 (mem_closedBall_self hR0.le))
  have:=h0.comp_hasDerivAt (0:ℂ) (hlin 0)
  simpa[Function.comp_def] using this
 rw[h2.deriv]at h1
 rw[←h1]
 simp only[circleIntegral,deriv_circleMap,hc,mul_smul,Pi.smul_apply]
lemma contDiffOn_infty (hs:IsOpen s)(hf:DifferentiableOn ℂ f s):ContDiffOn ℂ ∞ f s:=by
 refine _root_.contDiffOn_infty.2 fun n=>?_
 induction n generalizing f with
 | zero=>exact contDiffOn_zero.2 hf.continuousOn
 | succ n ih=>
  push_cast
  refine(contDiffOn_succ_iff_fderiv_of_isOpen hs).2 ⟨hf,fun h=>by simp at h,?_⟩
  exact contDiffOn_clm_apply.2 fun v=>ih (zEd hs hf v)
end MathlibExt.SeveralComplexVariables
end
noncomputable section
namespace MathlibExt.SeveralComplexVariables
open Filter Metric Set Topology
open scoped ContDiff Nat NNReal ENNReal
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [FiniteDimensional ℂ E] [CompleteSpace F] {f:E→ F} {s:Set E}
lemma zBy (hs:IsOpen s)
 (hf:DifferentiableOn ℂ f s){x:E}{R M:ℝ}(hR:0< R)(hsub:closedBall x R⊆s)
 (hM:∀y∈closedBall x R,‖f y‖≤ M)(k:ℕ) :
 ‖iteratedFDeriv ℂ k f x‖≤ M*(k/R)^k:=by
 have hcd:=contDiffOn_infty hs hf
 have hdiff:∀m:ℕ,∀y∈s,Qc ℂ (iteratedFDeriv ℂ m f) y:=fun m y hy=>
  (hcd.contDiffAt (hs.mem_nhds hy)).differentiableAt_iteratedFDeriv
   (by exact_mod_cast ENat.natCast_lt_top m)
 induction k generalizing x R M with
 | zero=>simpa using hM x (mem_closedBall_self hR.le)
 | succ k ih=>
  rw[←norm_fderiv_iteratedFDeriv]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  ·have h:=zBe hR
    (fun y hy=>hdiff 0 y (hsub hy)) (fun y hy=>by simpa using hM y hy)
   simpa[div_eq_mul_inv] using h
  have hk':(0:ℝ)< k:=by exact_mod_cast hk
  have hkne:(k:ℝ)≠0:=hk'.ne'
  have hRne:R≠0:=hR.ne'
  set r:=R/(k+1) with hr
  have hr0:0< r:=by positivity
  have hrR:r< R:=div_lt_self hR (by linarith)
  have hbound:∀y∈closedBall x r,‖iteratedFDeriv ℂ k f y‖≤ M*((k+1)/R)^k:=by
   intro y hy
   rw[mem_closedBall]at hy
   have hsub':closedBall y (R-r)⊆closedBall x R:=
    closedBall_subset_closedBall' (by linarith)
   have h:=ih (sub_pos.2 hrR) (hsub'.trans hsub) (fun z hz=>hM z (hsub' hz))
   have he:(k:ℝ)/(R-r)=(k+1)/R:=by
    rw[div_eq_div_iff (sub_pos.2 hrR).ne' hR.ne',hr]
    field_simp
    ring
   rwa [he]at h
  have h:=zBe hr0
   (fun y hy=>hdiff k y (hsub (closedBall_subset_closedBall hrR.le hy))) hbound
  calc ‖fderiv ℂ (iteratedFDeriv ℂ k f) x‖≤ M*((k+1)/R)^k/r:=h
   _=M*(((k:ℝ)+1)/R)^(k+1):=by rw[hr,pow_succ]; field_simp
   _=M*(((k+1:ℕ):ℝ)/R)^(k+1):=by push_cast; rfl
end MathlibExt.SeveralComplexVariables
end
noncomputable section
namespace MathlibExt.SeveralComplexVariables
open Filter Metric Set Topology
open scoped ContDiff Nat NNReal ENNReal
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [FiniteDimensional ℂ E] [CompleteSpace F] {f:E→ F} {s:Set E}
lemma zDc (hs:IsOpen s)(hf:DifferentiableOn ℂ f s)
 {x:E}{R M:ℝ}(hR:0< R)(hsub:closedBall x R⊆s)
 (hM:∀y∈closedBall x R,‖f y‖≤ M)(k:ℕ) :
 ‖iteratedFDeriv ℂ k f x‖/k ! ≤ M*(Qa 1/R)^k:=by
 have h1:=zBy hs hf hR hsub hM k
 have h2:(k:ℝ)^k/k ! ≤ Qa 1^k:=by
  rw[←Real.exp_nat_mul,mul_one]
  exact Real.pow_div_factorial_le_exp (k:ℝ) (Nat.cast_nonneg k) k
 have hM0:0≤ M:=(norm_nonneg _).trans (hM x (mem_closedBall_self hR.le))
 calc ‖iteratedFDeriv ℂ k f x‖/k ! ≤ M*(k/R)^k/k !:=by gcongr
  _=M*((k:ℝ)^k/k !)/R^k:=by rw[div_pow]; ring
  _≤ M*Qa 1^k/R^k:=by gcongr
  _=M*(Qa 1/R)^k:=by rw[div_pow]; ring
end MathlibExt.SeveralComplexVariables
end
noncomputable section
namespace MathlibExt.SeveralComplexVariables
open Filter Metric Set Topology
open scoped ContDiff Nat NNReal ENNReal
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [FiniteDimensional ℂ E] [CompleteSpace F] {f:E→ F} {s:Set E}
lemma zCq {G:Type*} [NormedAddCommGroup G]
 [NormedSpace ℂ G](hs:IsOpen s)(hf:DifferentiableOn ℂ f s){x:E}(hx:x∈s)
 (A:G→L[ℂ] E)(k:ℕ) :
 iteratedFDeriv ℂ k (fun z=>f (x+A z)) 0=
 (iteratedFDeriv ℂ k f x).compContinuousLinearMap fun _=>A:=by
 set s':Set E:=(fun z=>x+z) ⁻¹' s with hs'def
 have hs':IsOpen s':=hs.preimage (continuous_const.add continuous_id)
 have h0:(0:E)∈s':=by simpa[hs'def] using hx
 have hh:ContDiffOn ℂ ∞ (fun z=>f (x+z)) s':=
  (contDiffOn_infty hs hf).comp (contDiff_const.add contDiff_id).contDiffOn fun _ hz=>hz
 have hA:IsOpen (A ⁻¹' s'):=hs'.preimage A.continuous
 have hA0:A 0∈s':=by simpa using h0
 have key:=A.iteratedFDerivWithin_comp_right hh hs'.uniqueDiffOn hA.uniqueDiffOn hA0
  (i:=k) (by exact_mod_cast le_top)
 rw[iteratedFDerivWithin_of_isOpen k hA (by simpa using h0),
  iteratedFDerivWithin_of_isOpen k hs' hA0,map_zero,iteratedFDeriv_comp_add_left,
  add_zero]at key
 exact key
end MathlibExt.SeveralComplexVariables
end
noncomputable section
namespace MathlibExt.SeveralComplexVariables
open Filter Metric Set Topology
open scoped ContDiff Nat NNReal ENNReal
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [FiniteDimensional ℂ E] [CompleteSpace F] {f:E→ F} {s:Set E}
lemma zFz (hs:IsOpen s)(hf:DifferentiableOn ℂ f s){x:E}
 (hx:x∈s)(y:E)(k:ℕ) :
 iteratedDeriv k (fun t:ℂ=>f (x+t•y)) 0=iteratedFDeriv ℂ k f x fun _=>y:=by
 have h:=zCq hs hf hx
  ((ContinuousLinearMap.id ℂ ℂ).smulRight y) k
 simp only[ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply]at h
 rw[iteratedDeriv_eq_iteratedFDeriv,h]
 simp
end MathlibExt.SeveralComplexVariables
end
noncomputable section
namespace MathlibExt.SeveralComplexVariables
open Filter Metric Set Topology
open scoped ContDiff Nat NNReal ENNReal
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [FiniteDimensional ℂ E] [CompleteSpace F] {f:E→ F} {s:Set E}
lemma zCt (hs:IsOpen s)(hf:DifferentiableOn ℂ f s)
 {x:E}{R:ℝ}(hR:0< R)(hsub:closedBall x R⊆s) :
 HasFPowerSeriesOnBall f (fun k=>(k !:ℂ)⁻¹•iteratedFDeriv ℂ k f x) x
 (Qe (R/Qa 1)):=by
  set p:FormalMultilinearSeries ℂ E F:=fun k=>(k !:ℂ)⁻¹•iteratedFDeriv ℂ k f x
    with hp
  have hdiffAt:∀y∈closedBall x R,Qc ℂ f y:=
    fun y hy=>(hf y (hsub hy)).differentiableAt (hs.mem_nhds (hsub hy))
  have:ProperSpace E:=FiniteDimensional.proper ℂ E
  obtain⟨M,hM⟩:=(isCompact_closedBall x R).exists_bound_of_continuousOn
    fun y hy=>(hdiffAt y hy).continuousAt.continuousWithinAt
  have he0:0< Qa 1:=Real.exp_pos 1
  have he2:2< Qa 1:=by linarith[Real.add_one_lt_exp (one_ne_zero (α:=ℝ))]
  have hρ0:0< R/Qa 1:=div_pos hR he0
  have hρ:((R/Qa 1).toNNReal:ℝ)=R/Qa 1:=Real.coe_toNNReal _ hρ0.le
  have hrad:Qe (R/Qa 1)≤ p.radius:=by
    refine p.le_radius_of_bound M fun k=>?_
    rw[hρ,hp,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_eq_div]
    calc ‖iteratedFDeriv ℂ k f x‖/k !*(R/Qa 1)^k
        ≤ M*(Qa 1/R)^k*(R/Qa 1)^k:=by
          gcongr; exact zDc hs hf hR hsub hM k
      _=M:=by
          rw[mul_assoc,←mul_pow,div_mul_div_comm,mul_comm (Qa 1) R,
            div_self (mul_pos hR he0).ne',one_pow,mul_one]
  refine⟨hrad,ENNReal.ofReal_pos.2 hρ0,fun {y} hy=>?_⟩
  rw[mem_eball,edist_zero_right,←ofReal_norm,
    ENNReal.ofReal_lt_ofReal_iff hρ0]at hy
  have hy2:2*‖y‖≤ R:=by
    have:R/Qa 1≤ R/2:=div_le_div_of_nonneg_left hR.le two_pos he2.le
    linarith
  have hgd:DifferentiableOn ℂ (fun t:ℂ=>f (x+t•y)) (closedBall 0 ((2:ℝ≥0):ℝ)):=by
    intro t ht
    rw[mem_closedBall,dist_zero_right,NNReal.coe_ofNat]at ht
    have hmem:x+t•y∈closedBall x R:=by
      rw[mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul]
      nlinarith[norm_nonneg y]
    exact((hdiffAt _ hmem).comp t (by fun_prop)).differentiableWithinAt
  have hsum:=(hgd.hasFPowerSeriesOnBall two_pos).hasSum_iteratedFDeriv
    (y:=(1:ℂ)) (by simp[mem_eball,edist_zero_right])
  have hx:x∈s:=hsub (mem_closedBall_self hR.le)
  simp only[zero_add,one_smul]at hsum
  refine hsum.congr_fun fun k=>?_
  rw[←iteratedDeriv_eq_iteratedFDeriv,zFz hs hf hx y k]
  simp[hp]
end MathlibExt.SeveralComplexVariables
end
noncomputable section
namespace MathlibExt.SeveralComplexVariables
open Filter Metric Set Topology
open scoped ContDiff Nat NNReal ENNReal
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [FiniteDimensional ℂ E] [CompleteSpace F] {f:E→ F} {s:Set E}
lemma zCs (hf:DifferentiableOn ℂ f s){x:E}
 (hs:s∈𝓝 x):AnalyticAt ℂ f x:=by
 obtain⟨R,hR,hball⟩:=Metric.mem_nhds_iff.1 hs
 exact⟨_,_,zCt isOpen_ball (hf.mono hball)
  (half_pos hR) (closedBall_subset_ball (half_lt_self hR))⟩
end MathlibExt.SeveralComplexVariables
end
noncomputable section
namespace MathlibExt.SeveralComplexVariables
open Filter Metric Set Topology
open scoped ContDiff Nat NNReal ENNReal
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [FiniteDimensional ℂ E] [CompleteSpace F] {f:E→ F} {s:Set E}
lemma zDw (hs:IsOpen s)(hf:DifferentiableOn ℂ f s){x:E}
 (hx:x∈s):AnalyticAt ℂ f x:=
 zCs hf (hs.mem_nhds hx)
end MathlibExt.SeveralComplexVariables
end
noncomputable section
namespace MathlibExt.SeveralComplexVariables
open Filter Metric Set Topology
open scoped ContDiff Nat NNReal ENNReal
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [FiniteDimensional ℂ E] [CompleteSpace F] {f:E→ F} {s:Set E}
lemma zDp (hs:IsOpen s)(hf:DifferentiableOn ℂ f s) :
 AnalyticOnNhd ℂ f s:=
 fun _ hx=>zDw hs hf hx
end MathlibExt.SeveralComplexVariables
end
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
namespace GA
open GA.HD
noncomputable def io (n:ℕ):EuclideanSpace ℝ (Fin n)→L[ℝ] E n:=
  LinearMap.toContinuousLinearMap
    { toFun:=fun x=>WithLp.toLp 2 fun i=>(x i:ℂ)
      map_add':=fun x y=>by ext i; simp
      map_smul':=fun c x=>by ext i; simp }
noncomputable def rp (n:ℕ):E n→L[ℝ] EuclideanSpace ℝ (Fin n):=
  LinearMap.toContinuousLinearMap
    { toFun:=fun z=>WithLp.toLp 2 fun i=>(z i).re
      map_add':=fun x y=>by ext i; simp
      map_smul':=fun c x=>by ext i; simp }
noncomputable def ip (n:ℕ):E n→L[ℝ] EuclideanSpace ℝ (Fin n):=
  LinearMap.toContinuousLinearMap
    { toFun:=fun z=>WithLp.toLp 2 fun i=>(z i).im
      map_add':=fun x y=>by ext i; simp
      map_smul':=fun c x=>by ext i; simp }
lemma zGk {n:ℕ}(z:E n):z=io n (rp n z)+Qg•io n (ip n z):=by
 ext i
 simp[io,rp,ip,mul_comm Qg,Complex.re_add_im]
lemma zKs {n:ℕ}(x:EuclideanSpace ℝ (Fin n))(i:Fin n):io n x i=(x i:ℂ):=rfl
@[simp] theorem rp_io {n:ℕ}(x:EuclideanSpace ℝ (Fin n)):rp n (io n x)=x:=by ext i; simp[rp,io]
@[simp] theorem ip_io {n:ℕ}(x:EuclideanSpace ℝ (Fin n)):ip n (io n x)=0:=by ext i; simp[ip,io]
lemma zKd {n:ℕ}(x:EuclideanSpace ℝ (Fin n)):‖io n x‖=‖x‖:=by
 simp[EuclideanSpace.norm_eq,zKs]
lemma zLt {n:ℕ}(z:E n):‖rp n z‖≤ ‖z‖:=by
 rw[EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
 refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _=>?_)
 exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm (z i)) 2
lemma zFx {n:ℕ}{F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
 [CompleteSpace F]
 {f g:E n→ F}{x:EuclideanSpace ℝ (Fin n)}
 (hf:AnalyticAt ℂ f (io n x))(hg:AnalyticAt ℂ g (io n x))
 (h:∀ᶠy in 𝓝 x,f (io n y)=g (io n y)):f=ᶠ[𝓝 (io n x)] g:=by
 obtain⟨r,hr,hd⟩:=(hf.sub hg).exists_ball_analyticOnNhd
 obtain⟨ρ,hρ,hy⟩:=Metric.eventually_nhds_iff_ball.1 h
 have h1:∀ᶠz in 𝓝 (io n x),dist (io n (rp n z)) (io n x)< r/2:=by
  have:Tendsto (fun z=>dist (io n (rp n z)) (io n x)) (𝓝 (io n x)) (𝓝 0):=by
   have:=(((io n).continuous.comp (rp n).continuous).dist
    (continuous_const (y:=io n x))).tendsto (io n x)
   simpa[rp_io] using this
  exact this.eventually (gt_mem_nhds (half_pos hr))
 have h2:∀ᶠz in 𝓝 (io n x),‖io n (ip n z)‖< r/4:=by
  have:Tendsto (fun z=>‖io n (ip n z)‖) (𝓝 (io n x)) (𝓝 0):=by
   have:=(((io n).continuous.comp (ip n).continuous).norm).tendsto (io n x)
   simpa[ip_io] using this
  exact this.eventually (gt_mem_nhds (by positivity))
 have h3:∀ᶠz in 𝓝 (io n x),rp n z∈Metric.ball x ρ:=by
  have:=(rp n).continuous.tendsto (io n x)
  rw[rp_io]at this
  exact this.eventually (Metric.ball_mem_nhds x hρ)
 filter_upwards[h1,h2,h3]with z h1 h2 h3
 have hmem:∀t∈Metric.ball (0:ℂ) 2,
   io n (rp n z)+t•io n (ip n z)∈Metric.ball (io n x) r:=by
  intro t ht
  rw[mem_ball_zero_iff]at ht
  rw[mem_ball_iff_norm]
  rw[dist_eq_norm]at h1
  calc ‖io n (rp n z)+t•io n (ip n z)-io n x‖
    = ‖(io n (rp n z)-io n x)+t•io n (ip n z)‖:=by congr 1; abel
   _≤ ‖io n (rp n z)-io n x‖+‖t‖*‖io n (ip n z)‖:=by
     rw[←norm_smul]; exact norm_add_le _ _
   _< r:=by nlinarith[norm_nonneg t,norm_nonneg (io n (ip n z))]
 have han:AnalyticOnNhd ℂ (fun t:ℂ=>(f-g) (io n (rp n z)+t•io n (ip n z)))
   (Metric.ball 0 2):=fun t ht=>
  (hd _ (hmem t ht)).fun_comp (f:=fun t:ℂ=>io n (rp n z)+t•io n (ip n z))
   (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
 have hreal:∀ᶠs:ℝ in 𝓝 0,(f-g) (io n (rp n z)+(s:ℂ)•io n (ip n z))=0:=by
  have hc:Tendsto (fun s:ℝ=>rp n z+s•ip n z) (𝓝 0) (𝓝 (rp n z)):=by
   have:Continuous fun s:ℝ=>rp n z+s•ip n z:=by fun_prop
   simpa using this.tendsto 0
  filter_upwards[hc.eventually (Metric.isOpen_ball.mem_nhds h3)]with s hs
  have:=hy _ hs
  simp only[map_add,map_smul]at this
  simp only[Pi.sub_apply,Complex.coe_smul,this,sub_self]
 have hfr:∃ᶠ t in 𝓝[≠] (0:ℂ),(f-g) (io n (rp n z)+t•io n (ip n z))=0:=by
  have ht:Tendsto (fun s:ℝ=>(s:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0):=by
   refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
   ·exact(Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
   ·filter_upwards[self_mem_nhdsWithin]with s hs
    simpa using hs
  exact ht.frequently (hreal.filter_mono nhdsWithin_le_nhds).frequently
 have:=han.eqOn_zero_of_preconnected_of_frequently_eq_zero
  (convex_ball _ _).isPreconnected (by simp) hfr (show Qg∈Metric.ball (0:ℂ) 2 by simp)
 simp only[←zGk,Pi.sub_apply,Pi.zero_apply]at this
 exact sub_eq_zero.1 this
lemma zEm {n:ℕ}{F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
 {f g:E n→ F}{x:EuclideanSpace ℝ (Fin n)}
 (hf:AnalyticAt ℂ f (io n x))(hg:AnalyticAt ℂ g (io n x))
 (h:∀ᶠy in 𝓝 x,f (io n y)=g (io n y)):f=ᶠ[𝓝 (io n x)] g:=by
 let L:F→L[ℂ] UniformSpace.Completion F:=UniformSpace.Completion.toComplL
 have:=zFx ((L.analyticAt _).comp hf) ((L.analyticAt _).comp hg)
  (h.mono fun y hy=>congrArg L hy)
 exact this.mono fun z hz=>UniformSpace.Completion.coe_injective F hz
noncomputable def cq {n m:ℕ}
  (p:FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) :
  FormalMultilinearSeries ℂ (E n) (E m):=fun k=>
 ∑i:Fin k→ Fin n,((ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compContinuousLinearMap
  (fun j=>(EuclideanSpace.proj (i j):E n→L[ℂ] ℂ))).smulRight
   (io m (p k fun j=>EuclideanSpace.single (i j) 1))
lemma zNd {n m:ℕ}
 (p:FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))(k:ℕ)
 (y:EuclideanSpace ℝ (Fin n)):cq p k (fun _=>io n y)=io m (p k fun _=>y):=by
 have hy:y=∑i,y i•EuclideanSpace.single i (1:ℝ):=by
  ext j; simp[Finset.sum_apply,Pi.single_apply]
 conv_rhs=>rw[hy]
 rw[ContinuousMultilinearMap.map_sum,map_sum,cq,_root_.sum_apply]
 refine Qd rfl fun i _=>?_
 rw[ContinuousMultilinearMap.map_smul_univ,map_smul]
 simp[zKs,←Complex.ofReal_prod]
lemma zLp {n m:ℕ}
 (p:FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))(k:ℕ) :
 ‖cq p k‖≤ (n:ℝ)^k*‖p k‖:=by
 have:∀i∈(Finset.univ:Finset (Fin k→ Fin n)),
   ‖((ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compContinuousLinearMap
    (fun j=>(EuclideanSpace.proj (i j):E n→L[ℂ] ℂ))).smulRight
    (io m (p k fun j=>EuclideanSpace.single (i j) 1))‖≤ ‖p k‖:=by
  intro i _
  rw[ContinuousMultilinearMap.norm_smulRight,zKd]
  have h1:‖(ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compContinuousLinearMap
    (fun j=>(EuclideanSpace.proj (i j):E n→L[ℂ] ℂ))‖≤ 1:=by
   refine(ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
   rw[ContinuousMultilinearMap.norm_mkPiAlgebra,one_mul]
   refine Finset.prod_le_one (fun _ _=>norm_nonneg _) fun j _=>?_
   refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z=>?_
   simpa using PiLp.norm_apply_le z (i j)
  have h2:‖p k fun j=>EuclideanSpace.single (i j) (1:ℝ)‖≤ ‖p k‖:=by
   simpa using(p k).le_opNorm fun j=>EuclideanSpace.single (i j) (1:ℝ)
  calc _≤ 1*‖p k‖:=mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
   _=_:=one_mul _
 refine(norm_sum_le_of_le _ this).trans ?_
 simp
lemma zMr {n m:ℕ}
 (p:FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
 (hp:0< p.radius):0< (cq p).radius:=by
  obtain⟨C,r,hC,hr,h⟩:=p.le_mul_pow_of_radius_pos hp
  have hs:(0:ℝ)< n*r+1:=by positivity
  refine lt_of_lt_of_le ?_ ((cq p).le_radius_of_bound C (r:=(⟨(n*r+1)⁻¹,by positivity⟩:NNReal))
    fun k=>?_)
  · exact ENNReal.coe_pos.2 (NNReal.coe_pos.1 (inv_pos.2 hs))
  · calc ‖cq p k‖*((n*r+1)⁻¹)^k≤ ((n:ℝ)^k*(C*r^k))*((n*r+1)⁻¹)^k:=by
          gcongr
          exact(zLp p k).trans (by gcongr; exact h k)
      _=C*((n*r)/(n*r+1))^k:=by rw[div_eq_mul_inv,mul_pow,mul_pow]; ring
      _≤ C*1:=by
          gcongr
          exact pow_le_one₀ (by positivity) ((div_le_one hs).2 (by linarith))
      _=C:=mul_one C
lemma zNb {n m:ℕ}{f:EuclideanSpace ℝ (Fin n)→ EuclideanSpace ℝ (Fin m)}
 {x:EuclideanSpace ℝ (Fin n)}(hf:AnalyticAt ℝ f x) :
 ∃(G:E n→ E m)(r:ℝ),0< r∧AnalyticOnNhd ℂ G (Metric.ball (io n x) r)∧
 ∀y,io n y∈Metric.ball (io n x) r→ G (io n y)=io m (f y):=by
 obtain⟨p,r,hp⟩:=hf
 have hq:=(cq p).hasFPowerSeriesOnBall (zMr p (hp.r_pos.trans_le hp.r_le))
 have hG:AnalyticAt ℂ (fun z=>(cq p).sum (z-io n x)) (io n x):=
  AnalyticAt.fun_comp_of_eq hq.analyticAt (analyticAt_id.sub analyticAt_const) (by simp)
 obtain⟨r1,hr1,h1⟩:=hG.exists_ball_analyticOnNhd
 obtain⟨r2,hr2,h2⟩:=Metric.eventually_nhds_iff_ball.1
  (Metric.eball_mem_nhds (0:EuclideanSpace ℝ (Fin n)) hp.r_pos)
 refine⟨_,min r1 r2,lt_min hr1 hr2,h1.mono (Metric.ball_subset_ball (min_le_left _ _)),?_⟩
 intro y hy
 rw[mem_ball_iff_norm,←map_sub,zKd]at hy
 have h3:=hp.hasSum (h2 (y-x) (by simpa using hy.trans_le (min_le_right _ _)))
 have h4:=(io m).hasSum h3
 simp only[add_sub_cancel,←zNd]at h4
 simp only[←map_sub]
 exact h4.tsum_eq
lemma zJz {n m:ℕ}{U:Set (EuclideanSpace ℝ (Fin n))}(hU:IsOpen U)
 {f:EuclideanSpace ℝ (Fin n)→ EuclideanSpace ℝ (Fin m)}(hf:AnalyticOnNhd ℝ f U) :
 ∃F:E n→ E m,∀x∈U,F (io n x)=io m (f x)∧AnalyticAt ℂ F (io n x):=by
  classical
  choose! G r hr hG hGr using fun x (hx:x∈U)=>zNb (hf x hx)
  have key:∀x∈U,∀x'∈U,∀z∈Metric.ball (io n x) (r x)∩Metric.ball (io n x') (r x'),
      G x z=G x' z:=by
    intro x hx x' hx' z hz
    have hre:∀w s,z∈Metric.ball (io n w) s→ io n (rp n z)∈Metric.ball (io n w) s:=by
      intro w s h
      rw[mem_ball_iff_norm]at h ⊢
      calc ‖io n (rp n z)-io n w‖=‖rp n (z-io n w)‖:=by
            rw[←map_sub,zKd,map_sub,rp_io]
        _≤ ‖z-io n w‖:=zLt _
        _< s:=h
    have ho:=Metric.isOpen_ball.inter Metric.isOpen_ball (s:=Metric.ball (io n x) (r x))
      (t:=Metric.ball (io n x') (r x'))
    have hm:io n (rp n z)∈Metric.ball (io n x) (r x)∩Metric.ball (io n x') (r x'):=
      ⟨hre _ _ hz.1,hre _ _ hz.2⟩
    refine((hG x hx).mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      ((hG x' hx').mono inter_subset_right)
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected hm ?_ hz
    refine zEm (hG x hx _ hm.1) (hG x' hx' _ hm.2) ?_
    filter_upwards[(io n).continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds hm)]with y hy
    rw[hGr x hx y hy.1,hGr x' hx' y hy.2]
  let F:E n→ E m:=fun z=>
    if h:∃x∈U,z∈Metric.ball (io n x) (r x) then G h.choose z else 0
  have hF:∀x∈U,∀z∈Metric.ball (io n x) (r x),F z=G x z:=by
    intro x hx z hz
    have h:∃x∈U,z∈Metric.ball (io n x) (r x):=⟨x,hx,hz⟩
    simp only[F,dif_pos h]
    exact key _ h.choose_spec.1 _ hx _ ⟨h.choose_spec.2,hz⟩
  refine⟨F,fun x hx=>?_⟩
  have hx0:=Metric.mem_ball_self (x:=io n x) (hr x hx)
  refine⟨by rw[hF x hx _ hx0,hGr x hx _ hx0],(hG x hx _ hx0).congr ?_⟩
  filter_upwards[Metric.isOpen_ball.mem_nhds hx0]with z hz
  exact(hF x hx z hz).symm
lemma zHn {n:ℕ}{F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
 {f:E n→ F}{s:Set (E n)}(hs:IsOpen s)(hf:DifferentiableOn ℂ f s) :
 AnalyticOnNhd ℂ f s:=
 MathlibExt.SeveralComplexVariables.zDp hs hf
end GA
end
section
namespace GA
open Set MeasureTheory Filter Topology GA.HD
open scoped ContDiff ENNReal
lemma zJv {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 {Φ:E n→ ℝ}(hΦ:ContDiffOn ℝ ∞ Φ Ω)(hΦc:∀M:ℝ,IsCompact {z∈Ω | Φ z≤ M})
 {G:E n→ ℂ}(hG:ContDiffOn ℝ ∞ G Ω){K:Set (E n)}(hK:IsCompact K)(hKΩ:K⊆Ω) :
 ∃G':E n→ ℂ,ContDiff ℝ ∞ G'∧HasCompactSupport G'∧tsupport G' ⊆Ω∧
 ∀z∈K,G' =ᶠ[𝓝 z] G:=by
 obtain⟨k,hk⟩:∃k:ℕ,∀z∈K,Φ z< k:=by
  obtain⟨B,hB⟩:=(hK.image_of_continuousOn (hΦ.continuousOn.mono hKΩ)).bddAbove
  obtain⟨k,hk⟩:=exists_nat_gt B
  exact⟨k,fun z hz=>(hB (mem_image_of_mem _ hz)).trans_lt hk⟩
 obtain⟨h1,h2,h3,-,h5,-⟩:=S3.zDh hΩ hΦ hΦc k
 set χ:=S3.zAy Ω Φ k
 have hsupp:Function.support (fun z=>(χ z:ℂ)*G z)⊆Function.support χ:=by
  intro z hz h0; exact hz (by simp[h0])
 have hts:tsupport (fun z=>(χ z:ℂ)*G z)⊆tsupport χ:=closure_mono hsupp
 refine⟨fun z=>(χ z:ℂ)*G z,?_,h2.mono hsupp,hts.trans h3,fun z hz=>?_⟩
 ·refine contDiff_iff_contDiffAt.2 fun z=>?_
  by_cases hz:z∈tsupport χ
  ·exact(Complex.ofRealCLM.contDiff.comp h1).contDiffAt.mul
    (hG.contDiffAt (hΩ.mem_nhds (h3 hz)))
  ·have h0:(fun z=>(χ z:ℂ)*G z)=ᶠ[𝓝 z] fun _=>0:=by
    filter_upwards[notMem_tsupport_iff_eventuallyEq.1 hz]with y hy
    simp[hy]
   exact contDiffAt_const.congr_of_eventuallyEq h0
 ·have hc:=(hΦ.continuousOn.continuousAt (hΩ.mem_nhds (hKΩ hz))).eventually (gt_mem_nhds (hk z hz))
  filter_upwards[hc,hΩ.mem_nhds (hKΩ hz)]with y hy hyΩ
  simp[χ,h5 y hyΩ hy.le]
lemma zGb {n:ℕ}{f g:E n→ ℂ}{z:E n}(h:f=ᶠ[𝓝 z] g)(j:Fin n) :
 zAa j f z=zAa j g z:=by
 simp only[zAa,h.fderiv_eq]
lemma zJb {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 {Φ:E n→ ℝ}(hΦ:ContDiffOn ℝ ∞ Φ Ω)(hΦc:∀M:ℝ,IsCompact {z∈Ω | Φ z≤ M})
 {G:E n→ ℂ}(hG:ContDiffOn ℝ ∞ G Ω)(j:Fin n){φ:E n→ ℂ}
 (h1:ContDiff ℝ ∞ φ)(h2:HasCompactSupport φ)(h3:tsupport φ⊆Ω) :
 ∫z in Ω,zAa j G z*φ z= -∫z in Ω,G z*zAa j φ z:=by
 obtain⟨G',g1,g2,g3,g4⟩:=zJv hΩ hΦ hΦc hG h2 h3
 have h0:=S12.zBs
  ((g1.mul h1).of_le (m:=1) (by simp)) (h2.mul_left (f:=G')) j
 have hdφ:=S5.zAs j h1
 have hdG:=S5.zAs j g1
 have hdφs:HasCompactSupport (zAa j φ):=
  h2.of_isClosed_subset isClosed_closure (S5.zAi j)
 have hm:∀z,zAa j (fun x=>G' x*φ x) z=zAa j G' z*φ z+G' z*zAa j φ z:=
  fun z=>S5.zBf j (g1.differentiable (by simp) z) (h1.differentiable (by simp) z)
 have i1:Integrable (fun z=>zAa j G' z*φ z):=
  (hdG.continuous.mul h1.continuous).integrable_of_hasCompactSupport h2.mul_left
 have i2:Integrable (fun z=>G' z*zAa j φ z):=
  (g1.continuous.mul hdφ.continuous).integrable_of_hasCompactSupport hdφs.mul_left
 have h0':∫z,(zAa j G' z*φ z+G' z*zAa j φ z)=0:=by
  rw[←h0]; exact integral_congr_ae (ae_of_all _ fun z=>(hm z).symm)
 rw[integral_add i1 i2]at h0'
 have e1:∫z in Ω,zAa j G z*φ z=∫z,zAa j G' z*φ z:=by
  refine Eq.trans (setIntegral_congr_fun hΩ.measurableSet fun z _=>?_)
   (setIntegral_eq_integral_of_forall_compl_eq_zero ?_)
  ·show _=_
   by_cases hz:z∈tsupport φ
   ·simp only[zGb (g4 z hz) j]
   ·simp[image_eq_zero_of_notMem_tsupport hz]
  ·intro z hz; simp[image_eq_zero_of_notMem_tsupport fun h=>hz (h3 h)]
 have e2:∫z in Ω,G z*zAa j φ z=∫z,G' z*zAa j φ z:=by
  refine Eq.trans (setIntegral_congr_fun hΩ.measurableSet fun z _=>?_)
   (setIntegral_eq_integral_of_forall_compl_eq_zero ?_)
  ·show _=_
   by_cases hz:z∈tsupport φ
   ·simp only[(g4 z hz).eq_of_nhds]
   ·simp[image_eq_zero_of_notMem_tsupport fun h=>hz (S5.zAi j h)]
  ·intro z hz
   simp[image_eq_zero_of_notMem_tsupport fun h=>hz (h3 (S5.zAi j h))]
 rw[e1,e2]
 exact eq_neg_of_add_eq_zero_left h0'
lemma zLc {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 {Φ:E n→ ℝ}(hΦ:ContDiffOn ℝ ∞ Φ Ω)(hΦc:∀M:ℝ,IsCompact {z∈Ω | Φ z≤ M})
 {G:E n→ ℂ}(hG:ContDiffOn ℝ ∞ G Ω) :
 S5.zBm Ω 1 (S5.zAd 0 fun _=>G) (fun _ _=>0):=by
 intro L hL φ h1 h2 h3
 obtain⟨G',g1,g2,g3,g4⟩:=zJv hΩ hΦ hΦc hG h2 h3
 have h:=S5.zDd hΩ
  (fun j f hf hs=>S12.zBs (hf.of_le (by simp)) hs j)
  (fun k w hw L z=>zEw k w hw L z) le_rfl (w:=fun _=>G')
  (fun _=>g1) (fun _=>g2) (fun _=>g3) L hL φ h1 h2 h3
 rw[h]
 congr 1
 refine Qd rfl fun j _=>?_
 congr 1
 refine setIntegral_congr_fun hΩ.measurableSet fun z _=>?_
 by_cases hz:z∈tsupport φ
 ·simp only[S5.zAd,zGb (g4 z hz)]
 ·simp[image_eq_zero_of_notMem_tsupport fun h=>hz (S5.zAi j h)]
lemma zDk {n:ℕ}(G:E n→ ℂ)(j:Fin n)(z:E n) :
 S5.zAd 0 (fun _=>G) {j} z=zAa j G z:=by
 simp[S5.zAd,S5.sgn,Finset.filter_singleton]
lemma zGd {α:Type*} [MeasurableSpace α]{μ:Measure α}{f:α→ ℂ}(hf:MemLp f 2 μ) :
 Qe (∫z,‖f z‖^2 ∂μ)=∫⁻z,‖f z‖ₑ^2 ∂μ:=by
 rw[ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq (ae_of_all _ fun z=>by positivity)]
 refine lintegral_congr fun z=>?_
 rw[ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
lemma zHm (a:ℂ)(t:ℝ) :
 ‖a*(Qa (-t/2):ℂ)‖ₑ^2=‖a‖ₑ^2*Qe (Qa (-t)):=by
 rw[enorm_mul,mul_pow,←ofReal_norm (Qa (-t/2):ℂ),Complex.norm_real,
  Real.norm_of_nonneg (Real.exp_pos _).le,←ENNReal.ofReal_pow (Real.exp_pos _).le,←Real.exp_nat_mul]
 congr 3; push_cast; ring
lemma zHz {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 {Φ:E n→ ℝ}(hΦ:ContDiffOn ℝ ∞ Φ Ω)(hΦL:∀z∈Ω,∀v:E n,0≤ levi Φ z v)
 (hΦc:∀M:ℝ,IsCompact {z∈Ω | Φ z≤ M})
 {lam:E n→ ℝ}(hlam:ContDiffOn ℝ ∞ lam Ω){R:ℝ}
 (hlam0:∀z∈Ω,0≤ lam z)(hlamR:∀z∈Ω,lam z≤ R^2)
 (hlamL:∀z∈Ω,∀v:E n,4*‖v‖^2≤ levi lam z v)
 {G:E n→ ℂ}(hG:ContDiffOn ℝ ∞ G Ω)(hG2:MemLp G 2 (volume.restrict Ω))
 (hdG:∀j,MemLp (zAa j G) 2 (volume.restrict Ω)) :
 ∃h:E n→ ℂ,DifferentiableOn ℂ h Ω∧
 ∫⁻z in Ω,‖G z-h z‖ₑ^2*Qe (Qa (-lam z))≤
 2*∑j,∫⁻z in Ω,‖zAa j G z‖ₑ^2*Qe (Qa (-lam z)):=by
 have hexp:∀c:ℝ,AEStronglyMeasurable (fun z=>(Qa (c*lam z):ℂ)) (volume.restrict Ω):=
  fun c=>(Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
   (continuousOn_const.mul hlam.continuousOn))).aestronglyMeasurable hΩ.measurableSet
 have hgL:∀J,MemLp (S5.zAd 0 (fun _=>G) J) 2 (volume.restrict Ω):=by
  intro J
  by_cases hJ:J.card=0+1
  ·obtain⟨j,rfl⟩:=Finset.card_eq_one.1 hJ
   exact(hdG j).ae_eq (ae_of_all _ fun z=>(zDk G j z).symm)
  ·have:S5.zAd 0 (fun _=>G) J=0:=by ext z; simp only[S5.zAd,hJ,if_false]; rfl
   rw[this]; exact MemLp.zero
 have hg:zCv Ω 1 (S5.zAd 0 fun _=>G):=
  ⟨hgL,fun J hJ=>ae_of_all _ fun z=>by simp only[S5.zAd]; exact if_neg hJ⟩
 have hgw:∀J,MemLp (fun z=>S5.zAd 0 (fun _=>G) J z*(Qa (-lam z/2):ℂ)) 2
   (volume.restrict Ω):=by
  intro J
  refine(hgL J).mono ((hgL J).1.mul ((hexp (-1/2)).congr (ae_of_all _ fun z=>?_))) ?_
  ·beta_reduce; rw[show -1/2*lam z= -lam z/2 by ring]
  ·refine ae_restrict_of_forall_mem hΩ.measurableSet fun z hz=>?_
   rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
   exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith[hlam0 z hz]))
 obtain⟨w,hw0,hwn,hwd⟩:=S5.zGu hΩ hlam.continuousOn hlam0 hΦ hΦc
  (fun j f hf hs=>S12.zBs (hf.of_le (by simp)) hs j)
  (fun k w hw L z=>zEw k w hw L z) (r:=1) le_rfl (fun m=>by
   obtain⟨ψ,φ,hψ_sm,hφ_sm,hψ_nn,hΦ_eq,hφ_ge,hη_dbar,hlevi_lb⟩:=
    S3.zFj hΩ hlam hlam0 hlamR hlamL hΦ hΦL hΦc m
   refine⟨ψ,φ,hψ_sm,hφ_sm,hψ_nn,hΦ_eq,hφ_ge,fun u g' a hu hg' ha hd hadj=>?_⟩
   exact S4.zEu hΩ hΦ hψ_sm hφ_sm hψ_nn hlevi_lb
    (fun k=>S3.zDh hΩ hΦ hΦc k) hη_dbar le_rfl
    (fun u' h1 h2 h3=>S12.zFc hΩ
     (hφ_sm.of_le (WithTop.coe_le_coe.mpr le_top)) le_rfl h1 h2 h3)
    hu hg' ha hd (fun w h1 h2 h3 _=>hadj w h1 h2 h3)) hg (zLc hΩ hΦ hΦc hG) hgw
 set wf:E n→ ℂ:=S5.zAc lam w ∅ with hwf
 have hwfL:MemLp wf 2 (volume.restrict Ω):=by
  refine((Lp.memLp (w ∅)).const_smul (Qa (R^2/2))).mono
   ((Lp.memLp (w ∅)).1.mul ((hexp (1/2)).congr (ae_of_all _ fun z=>?_))) ?_
  ·beta_reduce; rw[show 1/2*lam z=lam z/2 by ring]
  ·refine ae_restrict_of_forall_mem hΩ.measurableSet fun z hz=>?_
   simp only[hwf,S5.zAc,Pi.smul_apply]
   rw[norm_mul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le,mul_comm]
   exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith[hlamR z hz])) (norm_nonneg _)
 obtain⟨h,hh,hae⟩:=weyl hΩ (hG2.sub hwfL) (fun j φ h1 h2 h3=>by
  have hd:=hwd {j} (by simp) φ h1 h2 h3
  simp only[Finset.sum_singleton,Finset.erase_singleton]at hd
  have hs:S5.sgn j {j}=1:=by simp[S5.sgn,Finset.filter_singleton]
  rw[hs,one_mul]at hd
  have hd':∫z in Ω,zAa j G z*φ z= -∫z in Ω,wf z*zAa j φ z:=by
   rw[←hd]; exact integral_congr_ae (ae_of_all _ fun z=>by simp only[zDk])
  rw[zJb hΩ hΦ hΦc hG j h1 h2 h3,neg_inj]at hd'
  have hdφ:MemLp (zAa j φ) 2 (volume.restrict Ω):=
   ((S5.zAs j h1).continuous.memLp_of_hasCompactSupport
    (h2.of_isClosed_subset isClosed_closure (S5.zAi j))).restrict _
  simp only[Pi.sub_apply,sub_mul]
  exact(integral_sub (hG2.integrable_mul hdφ) (hwfL.integrable_mul hdφ)).trans (sub_eq_zero.2 hd'))
 refine⟨h,hh,?_⟩
 have e1:∫⁻z in Ω,‖G z-h z‖ₑ^2*Qe (Qa (-lam z))=
   ∫⁻z in Ω,‖(w ∅:E n→ ℂ) z‖ₑ^2:=by
  refine lintegral_congr_ae (hae.mono fun z hz=>?_)
  have:G z-h z=wf z:=by rw[←hz]; simp
  simp only[this,←zHm,hwf,S5.zAc]
  rw[mul_assoc,←Complex.ofReal_mul,←Real.exp_add]
  simp[show lam z/2+ -lam z/2=0 by ring]
 have e2:∫⁻z in Ω,‖(w ∅:E n→ ℂ) z‖ₑ^2≤ Qe (‖w‖^2):=by
  rw[←zGd (Lp.memLp _),S5.zDg]
  refine ENNReal.ofReal_le_ofReal ?_
  exact Finset.single_le_sum (f:=fun J:Finset (Fin n)=>∫z in Ω,‖(w J:E n→ ℂ) z‖^2)
   (fun J _=>integral_nonneg fun z=>by positivity) (Finset.mem_univ ∅)
 have e3:Qe (‖S5.zBb _ hgw‖^2)=
   ∑j,∫⁻z in Ω,‖zAa j G z‖ₑ^2*Qe (Qa (-lam z)):=by
  rw[S5.zCw,ENNReal.ofReal_sum_of_nonneg fun J _=>integral_nonneg fun z=>by positivity]
  have:∀J:Finset (Fin n),J ∉ Finset.univ.map ⟨fun j:Fin n=>({j}:Finset (Fin n)),Finset.singleton_injective⟩→
    Qe (∫z in Ω,‖S5.zAd 0 (fun _=>G) J z*(Qa (-lam z/2):ℂ)‖^2)=0:=by
   intro J hJ
   have hJ1:¬ J.card=0+1:=fun h=>hJ (by
    obtain⟨j,rfl⟩:=Finset.card_eq_one.1 h; simp)
   simp[S5.zAd,hJ1]
  rw[←Finset.sum_subset (Finset.subset_univ _) fun J _ hJ=>this J hJ,Finset.sum_map]
  refine Qd rfl fun j _=>?_
  rw[zGd (hgw _)]
  refine lintegral_congr fun z=>?_
  rw[zHm]
  simp only[Function.Embedding.coeFn_mk,zDk]
 rw[e1,←e3]
 refine e2.trans ?_
 have:‖w‖^2≤ 2*‖S5.zBb _ hgw‖^2:=by
  refine(pow_le_pow_left₀ (norm_nonneg _) hwn 2).trans_eq ?_
  rw[mul_pow,Real.sq_sqrt (by norm_num)]
 refine(ENNReal.ofReal_le_ofReal this).trans_eq ?_
 rw[ENNReal.ofReal_mul (by norm_num)]; simp
lemma zHd {n:ℕ}{F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F](c:ℝ)
 (f:E n→ F)(z v:E n) :
 fderiv ℝ (fun x=>f (c•x)) z v=c•fderiv ℝ f (c•z) v:=by
 rw[fderiv_comp_smul]; rfl
lemma zKx {n:ℕ}(c:ℝ)(f:E n→ ℝ)(z v:E n) :
 levi (fun x=>f (c•x)) z v=c^2*levi f (c•z) v:=by
 have h:∀u:E n,fderiv ℝ (fun w=>fderiv ℝ (fun x=>f (c•x)) w u) z u=
   c^2*fderiv ℝ (fun w=>fderiv ℝ f w u) (c•z) u:=by
  intro u
  simp only[zHd]
  rw[show (fun w=>c•fderiv ℝ f (c•w) u)=c•fun w=>fderiv ℝ f (c•w) u from rfl,
   fderiv_const_smul_field,Pi.smul_apply,FunLike.coe_smul,Pi.smul_apply,zHd c (fun w=>fderiv ℝ f w u)]
  simp only[smul_eq_mul]; ring
 rw[levi,levi,h,h]; ring
lemma zHg {n:ℕ}(c:ℝ)(f:E n→ ℂ)(j:Fin n)(z:E n) :
 zAa j (fun x=>f (c•x)) z=c*zAa j f (c•z):=by
 simp only[zAa,zHd,Complex.real_smul]; ring
lemma zKn {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω)
 {Φ:E n→ ℝ}(hΦ:ContDiffOn ℝ ∞ Φ Ω)(hΦL:∀z∈Ω,∀v:E n,0≤ levi Φ z v)
 (hΦc:∀M:ℝ,IsCompact {z∈Ω | Φ z≤ M})
 {lam:E n→ ℝ}(hlam:ContDiffOn ℝ ∞ lam Ω){R K:ℝ}(hK:0< K)
 (hlam0:∀z∈Ω,0≤ lam z)(hlamR:∀z∈Ω,lam z≤ R^2)
 (hlamL:∀z∈Ω,∀v:E n,4*K*‖v‖^2≤ levi lam z v)
 {G:E n→ ℂ}(hG:ContDiffOn ℝ ∞ G Ω)(hG2:MemLp G 2 (volume.restrict Ω))
 (hdG:∀j,MemLp (zAa j G) 2 (volume.restrict Ω)) :
 ∃h:E n→ ℂ,DifferentiableOn ℂ h Ω∧
 ∫⁻z in Ω,‖G z-h z‖ₑ^2*Qe (Qa (-lam z))≤
 Qe (2/K)*
 ∑j,∫⁻z in Ω,‖zAa j G z‖ₑ^2*Qe (Qa (-lam z)):=by
 obtain⟨c,hc0,hcK⟩:∃c:ℝ,0< c∧c^2*K=1:=
  ⟨(Real.sqrt K)⁻¹,by positivity,by rw[inv_pow,Real.sq_sqrt hK.le,inv_mul_cancel₀ hK.ne']⟩
 let e:E n ≃ₜ E n:=Homeomorph.smulOfNeZero c hc0.ne'
 have he:∀z,e z=c•z:=fun _=>rfl
 obtain⟨C,hC0,hCt,hC⟩:∃C:ℝ≥0∞,C≠0∧C≠ ⊤ ∧
   (volume.restrict (e ⁻¹' Ω)).map e=C•volume.restrict Ω:=by
  refine⟨Qe |(c^Module.finrank ℝ (E n))⁻¹|,?_,ENNReal.ofReal_ne_top,?_⟩
  ·have:0< |(c^Module.finrank ℝ (E n))⁻¹|:=abs_pos.2 (by positivity)
   simpa using this
  ·rw[←Measure.restrict_smul,←Measure.map_addHaar_smul volume hc0.ne']
   exact(Measure.restrict_map e.continuous.measurable hΩ.measurableSet).symm
 have hint:∀F:E n→ ℝ≥0∞,∫⁻z in e ⁻¹' Ω,F (c•z)=C*∫⁻z in Ω,F z:=by
  intro F
  rw[←smul_eq_mul,←lintegral_smul_measure,←hC]
  exact(lintegral_map_equiv F e.toMeasurableEquiv).symm
 have hL2:∀{f:E n→ ℂ},MemLp f 2 (volume.restrict Ω)→
   MemLp (fun z=>f (c•z)) 2 (volume.restrict (e ⁻¹' Ω)):=by
  intro f hf
  have h1:MemLp f 2 ((volume.restrict (e ⁻¹' Ω)).map e.toMeasurableEquiv):=by
   have:=hf.smul_measure hCt
   rwa [←hC]at this
  exact(e.toMeasurableEquiv.memLp_map_measure_iff).1 h1
 have hes:ContDiff ℝ ∞ (fun z:E n=>c•z):=contDiff_const_smul c
 have hmaps:MapsTo (fun z:E n=>c•z) (e ⁻¹' Ω) Ω:=fun z hz=>hz
 obtain⟨h,hh,hle⟩:=zHz (Ω:=e ⁻¹' Ω) (hΩ.preimage e.continuous)
  (Φ:=fun z=>Φ (c•z)) (hΦ.comp hes.contDiffOn hmaps)
  (fun z hz v=>by rw[zKx]; exact mul_nonneg (sq_nonneg _) (hΦL _ hz v))
  (fun M=>by
   have:=(hΦc M).image e.symm.continuous
   rwa [e.symm.image_eq_preimage_symm]at this)
  (lam:=fun z=>lam (c•z)) (hlam.comp hes.contDiffOn hmaps) (R:=R)
  (fun z hz=>hlam0 _ hz) (fun z hz=>hlamR _ hz)
  (fun z hz v=>by
   rw[zKx]
   calc 4*‖v‖^2=c^2*(4*K*‖v‖^2):=by linear_combination (-4*‖v‖^2)*hcK
    _≤ _:=mul_le_mul_of_nonneg_left (hlamL _ hz v) (sq_nonneg _))
  (G:=fun z=>G (c•z)) (hG.comp hes.contDiffOn hmaps) (hL2 hG2)
  (fun j=>by
   rw[show zAa j (fun z=>G (c•z))=fun z=>(c:ℂ)*zAa j G (c•z) from
    funext fun z=>zHg c G j z]
   exact(hL2 (hdG j)).const_mul _)
 refine⟨fun z=>h (c⁻¹•z),hh.comp (differentiable_id.const_smul c⁻¹).differentiableOn
  fun z hz=>?_,?_⟩
 ·show c•c⁻¹•z∈Ω
  rwa [smul_inv_smul₀ hc0.ne']
 ·have h1:=hint fun z=>‖G z-h (c⁻¹•z)‖ₑ^2*Qe (Qa (-lam z))
  simp only[inv_smul_smul₀ hc0.ne']at h1
  have h2:∀j,∫⁻z in e ⁻¹' Ω,‖zAa j (fun z=>G (c•z)) z‖ₑ^2*
    Qe (Qa (-lam (c•z)))=Qe (1/K)*(C*
     ∫⁻z in Ω,‖zAa j G z‖ₑ^2*Qe (Qa (-lam z))):=by
   intro j
   rw[←hint,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
   refine lintegral_congr fun z=>?_
   rw[zHg,enorm_mul,mul_pow,mul_assoc,←ofReal_norm (c:ℂ),Complex.norm_real,
    Real.norm_of_nonneg hc0.le,←ENNReal.ofReal_pow hc0.le,eq_div_of_mul_eq hK.ne' hcK]
  rw[h1,Qd rfl fun j _=>h2 j,←Finset.mul_sum,←Finset.mul_sum]at hle
  refine(ENNReal.mul_le_mul_iff_right hC0 hCt).1 (hle.trans_eq ?_)
  rw[show (2:ℝ)/K=2*(1/K) by ring,ENNReal.ofReal_mul (by norm_num)]
  simp only[ENNReal.ofReal_ofNat]; ring
end GA
end
section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace
namespace GA
open GA.HD
noncomputable def wlog (n:ℕ) (s:ℝ) (z:E n):ℝ:=
 (n+2)*(Real.log (‖z‖^2+s)-Real.log s)
lemma zHh {n:ℕ}{s:ℝ}(hs:0< s):ContDiff ℝ ∞ (wlog n s):=
 contDiff_const.mul (((S4.zEf.add contDiff_const).log
  fun z=>by positivity).sub contDiff_const)
lemma zLb {n:ℕ}{s:ℝ}(hs:0< s)(z:E n):0≤ wlog n s z:=by
 have:=Real.log_le_log hs (show s≤ ‖z‖^2+s by nlinarith[sq_nonneg ‖z‖])
 exact mul_nonneg (by positivity) (by linarith)
lemma zNc {n:ℕ}{s R:ℝ}(hs:0< s){z:E n}(hz:‖z‖≤ R) :
 wlog n s z≤ (n+2)*(Real.log (R^2+s)-Real.log s):=by
 unfold wlog
 have h1:‖z‖^2≤ R^2:=pow_le_pow_left₀ (norm_nonneg _) hz 2
 have:=Real.log_le_log (show 0< ‖z‖^2+s by positivity) (show ‖z‖^2+s≤ R^2+s by linarith)
 gcongr
lemma zHv {n:ℕ}{s:ℝ}(hs:0< s)(z:E n) :
 Qa (-wlog n s z)=(s/(‖z‖^2+s))^(n+2):=by
 have h1:0< ‖z‖^2+s:=by positivity
 rw[←Real.exp_log (show 0< s/(‖z‖^2+s) by positivity),←Real.exp_nat_mul,
  Real.log_div hs.ne' h1.ne',wlog]
 congr 1; push_cast; ring
lemma zJk {n:ℕ}(z v:E n) :
 ⟪z,v⟫_ℝ^2+⟪z,Qg•v⟫_ℝ^2≤ ‖z‖^2*‖v‖^2:=by
 set a:=⟪z,v⟫_ℝ
 set b:=⟪z,Qg•v⟫_ℝ
 have h1:⟪z,a•v+b•(Qg•v)⟫_ℝ=a^2+b^2:=by
  rw[inner_add_right,real_inner_smul_right,real_inner_smul_right]; ring
 have h2:a•v+b•(Qg•v)=((a:ℂ)+b*Qg)•v:=by
  ext i; simp; ring
 have h3:‖a•v+b•(Qg•v)‖^2=(a^2+b^2)*‖v‖^2:=by
  rw[h2,norm_smul,mul_pow,Complex.sq_norm,Complex.normSq_add_mul_I]
 have h4:=abs_real_inner_le_norm z (a•v+b•(Qg•v))
 rw[h1]at h4
 have h5:(a^2+b^2)^2≤ ‖z‖^2*((a^2+b^2)*‖v‖^2):=by
  rw[←h3,←mul_pow,←sq_abs (a^2+b^2)]
  exact pow_le_pow_left₀ (abs_nonneg _) h4 2
 rcases (show 0≤ a^2+b^2 by positivity).eq_or_lt with h0 | h0
 ·rw[←h0]; positivity
 ·nlinarith
lemma zMb {n:ℕ}{s:ℝ}(hs:0< s)(z v:E n):0≤ levi (wlog n s) z v:=by
 have hpos:∀y:E n,0< ‖y‖^2+s:=fun y=>by positivity
 have h1:∀y w:E n,fderiv ℝ (wlog n s) y w=(n+2)*((‖y‖^2+s)⁻¹*(2*⟪y,w⟫_ℝ)):=by
  intro y w
  have h:HasFDerivAt (wlog n s) _ y:=
   ((((hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const s).log (hpos y).ne').sub_const
    (Real.log s)).const_mul ((n:ℝ)+2)
  rw[h.fderiv]; simp
 have key:∀w:E n,fderiv ℝ (fun y=>fderiv ℝ (wlog n s) y w) z w=
   (n+2)*((‖z‖^2+s)⁻¹*(2*‖w‖^2)-((‖z‖^2+s)^2)⁻¹*(4*⟪z,w⟫_ℝ^2)):=by
  intro w
  simp only[h1]
  have a1:HasFDerivAt (fun y:E n=>(‖y‖^2+s)⁻¹) _ z:=
   (hasDerivAt_inv (hpos z).ne').comp_hasFDerivAt z ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const s)
  have a2:HasFDerivAt (fun y:E n=>2*⟪y,w⟫_ℝ) _ z:=
   ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_const w z)).const_mul 2
  have h:HasFDerivAt (fun y:E n=>((n:ℝ)+2)*((‖y‖^2+s)⁻¹*(2*⟪y,w⟫_ℝ))) _ z:=
   (a1.mul a2).const_mul ((n:ℝ)+2)
  rw[h.fderiv]
  simp[fderivInnerCLM_apply]
  ring
 unfold levi
 rw[key,key,←mul_add]
 refine mul_nonneg (by positivity) ?_
 have h2:=zJk z v
 have hu:=hpos z
 set u:=‖z‖^2+s with hudef
 have h3:‖Qg•v‖=‖v‖:=by simp[norm_smul]
 rw[h3]
 have e:u⁻¹*(2*‖v‖^2)-(u^2)⁻¹*(4*⟪z,v⟫_ℝ^2)+
   (u⁻¹*(2*‖v‖^2)-(u^2)⁻¹*(4*⟪z,Qg•v⟫_ℝ^2))=
   (u^2)⁻¹*(4*(u*‖v‖^2-(⟪z,v⟫_ℝ^2+⟪z,Qg•v⟫_ℝ^2))):=by
  field_simp; ring
 rw[e]
 refine mul_nonneg (by positivity) ?_
 have:‖z‖^2*‖v‖^2≤ u*‖v‖^2:=by gcongr; linarith
 linarith
noncomputable def mw {n:ℕ} (D:Set (E n)) (w:E n→ ℝ):Measure (E n):=
 (volume.restrict D).withDensity fun z=>Qe (Qa (-w z))
section
variable {n:ℕ} {D:Set (E n)} {w:E n→ ℝ}
lemma mw_ac:mw D w≪ volume.restrict D:=withDensity_absolutelyContinuous _ _
lemma zLn (hD:IsOpen D)(hw:ContinuousOn w D) :
 AEMeasurable (fun z=>Qe (Qa (-w z))) (volume.restrict D):=
 ((Real.continuous_exp.comp_continuousOn hw.neg).aemeasurable hD.measurableSet).ennreal_ofReal
lemma le_mw (hD:IsOpen D){R:ℝ}(hR:∀z∈D,w z≤ R) :
 Qe (Qa (-R))•volume.restrict D≤ mw D w:=by
 rw[←withDensity_const]
 refine withDensity_mono ((ae_restrict_mem hD.measurableSet).mono fun z hz=>?_)
 exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith[hR z hz]))
lemma mw_le (hD:IsOpen D)(h0:∀z∈D,0≤ w z) :
 mw D w≤ (1:ℝ≥0∞)•volume.restrict D:=by
 rw[←withDensity_const]
 refine withDensity_mono ((ae_restrict_mem hD.measurableSet).mono fun z hz=>?_)
 exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by linarith[h0 z hz]))
lemma zKg (hD:IsOpen D){R:ℝ}(hR:∀z∈D,w z≤ R){f:E n→ ℂ}
 (hf:MemLp f 2 (mw D w)):MemLp f 2 (volume.restrict D):=by
  refine hf.of_measure_le_smul (c:=Qe (Qa R)) ENNReal.ofReal_ne_top ?_
  calc volume.restrict D
      = Qe (Qa R)•(Qe (Qa (-R))•volume.restrict D):=by
        rw[smul_smul,←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]; simp
    _≤ _:=by gcongr; exact le_mw hD hR
lemma zGn (hD:IsOpen D)(hw:ContinuousOn w D)(f:E n→ ℂ) :
 eLpNorm f 2 (mw D w)^2=∫⁻z in D,‖f z‖ₑ^2*Qe (Qa (-w z)):=by
 have h:=eLpNorm_nnreal_pow_eq_lintegral (f:=f) (μ:=mw D w) (p:=2) two_ne_zero
 have h':eLpNorm f 2 (mw D w)^2=∫⁻z,‖f z‖ₑ^2 ∂mw D w:=by
  simpa only[NNReal.coe_ofNat,ENNReal.coe_ofNat,ENNReal.rpow_ofNat] using h
 rw[h',mw,lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ (zLn hD hw)
  (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
 simp only[Pi.mul_apply,mul_comm]
lemma zJh {a b:ℝ≥0∞}(h:a^2≤ b^2):a≤ b:=
 le_of_not_gt fun h'=>(ENNReal.pow_lt_pow_left two_ne_zero h').not_ge h
lemma zEh {x:ℝ}(hx:0≤ x):Qe (Real.sqrt x)^2=Qe x:=by
 rw[←ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt hx]
end
theorem cov {n : ℕ} {S D1 D2 : Set (E n)} (hS : MeasurableSet S) (hSD : S ⊆ D1) (hD1 : IsOpen D1)
    (hD2 : IsOpen D2) {t : E n → E n} (ht : ∀ z ∈ S, Qc ℝ t z) (hinj : InjOn t S)
    (hmaps : MapsTo t S D2) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hdet : ∀ z ∈ S, c ≤ |(fderiv ℝ t z).det|)
    {w1 w2 : E n → ℝ} (hw1 : ContinuousOn w1 D1) (hw2 : ContinuousOn w2 D2)
    (hw : ∀ z ∈ S, Qa (-w1 z) ≤ C * Qa (-w2 (t z)))
    {f : E n → ℂ} (hf : AEStronglyMeasurable f (mw D2 w2)) :
    AEStronglyMeasurable (S.indicator fun z => f (t z)) (mw D1 w1) ∧
      eLpNorm (S.indicator fun z => f (t z)) 2 (mw D1 w1) ≤
        Qe (Real.sqrt (C / c)) * eLpNorm f 2 (mw D2 w2) := by
  classical
  have hd : ∀ z ∈ S, HasFDerivWithinAt t (fderiv ℝ t z) S z :=
    fun z hz => (ht z hz).hasFDerivAt.hasFDerivWithinAt
  constructor
  · let t' : E n → E n := S.piecewise t fun _ => 0
    have ht'm : Measurable t' :=
      ContinuousOn.measurable_piecewise (fun z hz => (ht z hz).continuousAt.continuousWithinAt)
        continuousOn_const hS
    have hte : EqOn t' t S := piecewise_eqOn _ _ _
    have hd' : ∀ z ∈ S, HasFDerivWithinAt t' (fderiv ℝ t z) S z :=
      fun z hz => (hd z hz).congr hte (hte hz)
    have hmap := map_withDensity_abs_det_fderiv_eq_addHaar volume hS.nullMeasurableSet hd' (hinj.congr hte.symm)
    have hdm : AEMeasurable (fun z => Qe |(fderiv ℝ t z).det|) (volume.restrict S) :=
      aemeasurable_ofReal_abs_det_fderivWithin volume hS hd
    have hf0 : AEStronglyMeasurable f (volume.restrict D2) :=
      hf.mono_ac (withDensity_absolutelyContinuous' (zLn hD2 hw2)
        (ae_of_all _ fun z => by simp [Real.exp_pos]))
    have h1 : AEStronglyMeasurable f (volume.restrict (t' '' S)) := by
      refine hf0.mono_measure (Measure.restrict_mono ?_ le_rfl)
      rw [hte.image_eq]; exact hmaps.image_subset
    rw [← hmap] at h1
    have h2 : AEStronglyMeasurable (f ∘ t') (volume.restrict S) :=
      (h1.comp_measurable ht'm).mono_ac (withDensity_absolutelyContinuous' hdm
        ((ae_restrict_mem hS).mono fun z hz => by
          simpa using lt_of_lt_of_le hc (hdet z hz)))
    have h3 : AEStronglyMeasurable (S.indicator fun z => f (t z)) volume := by
      rw [aestronglyMeasurable_indicator_iff hS]
      exact h2.congr ((ae_restrict_mem hS).mono fun z hz => by simp [hte hz])
    exact h3.restrict.mono_ac mw_ac
  · refine zJh ?_
    rw [mul_pow, zEh (by positivity), zGn hD1 hw1, zGn hD2 hw2]
    have e1 : ∫⁻ z in D1, ‖S.indicator (fun z => f (t z)) z‖ₑ ^ 2 * Qe (Qa (-w1 z)) =
        ∫⁻ z in S, ‖f (t z)‖ₑ ^ 2 * Qe (Qa (-w1 z)) := by
      have : (fun z => ‖S.indicator (fun z => f (t z)) z‖ₑ ^ 2 * Qe (Qa (-w1 z))) =
          S.indicator fun z => ‖f (t z)‖ₑ ^ 2 * Qe (Qa (-w1 z)) := by
        ext z; by_cases hz : z ∈ S <;> simp [hz]
      rw [this, lintegral_indicator hS, Measure.restrict_restrict hS, inter_eq_left.2 hSD]
    rw [e1]
    calc _ ≤ ∫⁻ z in S, Qe (C / c) * (Qe |(fderiv ℝ t z).det| *
            (‖f (t z)‖ₑ ^ 2 * Qe (Qa (-w2 (t z))))) := by
          refine setLIntegral_mono' hS fun z hz => ?_
          have h1 : Qa (-w1 z) ≤ C / c * (|(fderiv ℝ t z).det| * Qa (-w2 (t z))) := by
            refine (hw z hz).trans ?_
            have h2 := hdet z hz
            have h3 : 0 ≤ C * Qa (-w2 (t z)) := by positivity
            rw [div_mul_eq_mul_div, le_div_iff₀ hc]
            nlinarith
          calc _ ≤ ‖f (t z)‖ₑ ^ 2 * Qe
                (C / c * (|(fderiv ℝ t z).det| * Qa (-w2 (t z)))) := by gcongr
            _ = _ := by
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (abs_nonneg _)]; ring
      _ = Qe (C / c) * ∫⁻ z in t '' S, ‖f z‖ₑ ^ 2 * Qe (Qa (-w2 z)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hd hinj]
      _ ≤ _ := by
          gcongr
          exact hmaps.image_subset
lemma BB {n:ℕ}{D:Set (E n)}(hD:IsOpen D)
 {Φ:E n→ ℝ}(hΦ:ContDiffOn ℝ ∞ Φ D)(hΦL:∀z∈D,∀v:E n,0≤ levi Φ z v)
 (hΦc:∀M:ℝ,IsCompact {z∈D | Φ z≤ M})
 {w:E n→ ℝ}{R:ℝ}(hw:ContDiffOn ℝ ∞ w D)(hw0:∀z∈D,0≤ w z)(hwR:∀z∈D,w z≤ R)
 (hwL:∀z∈D,∀v:E n,0≤ levi w z v)
 {q:E n→ ℝ}{ε c:ℝ}(hε:0< ε)(hc:0< c)(hq:ContDiffOn ℝ ∞ q D)
 (hq0:∀z∈D,0≤ q z)(hqε:∀z∈D,q z≤ ε)
 (hqL:∀z∈D,∀v:E n,c*‖v‖^2≤ levi q z v)
 {G:E n→ ℂ}(hG:ContDiffOn ℝ ∞ G D)(hG2:MemLp G 2 (mw D w))
 (hdG:∀j,MemLp (zAa j G) 2 (mw D w)){B:ℝ≥0∞}
 (hB:∀j,eLpNorm (zAa j G) 2 (mw D w)≤ B) :
 ∃h:E n→ ℂ,DifferentiableOn ℂ h D∧
 eLpNorm (G-h) 2 (mw D w)≤ Qe (Real.sqrt (8*Qa 1*n*ε/c))*B:=by
  have hqs:ContDiffOn ℝ ∞ (fun z=>ε⁻¹*q z) D:=contDiffOn_const.mul hq
  have hq1:∀z∈D,ε⁻¹*q z≤ 1:=fun z hz=>by
    rw[inv_mul_le_iff₀ hε,mul_one]; exact hqε z hz
  have hq2:∀z∈D,0≤ ε⁻¹*q z:=fun z hz=>mul_nonneg (by positivity) (hq0 z hz)
  obtain⟨h,hh,hle⟩:=zKn hD hΦ hΦL hΦc (lam:=fun z=>w z+ε⁻¹*q z) (hw.add hqs)
    (R:=|R|+1) (K:=c/(4*ε)) (by positivity)
    (fun z hz=>add_nonneg (hw0 z hz) (hq2 z hz))
    (fun z hz=>by nlinarith[hwR z hz,hq1 z hz,le_abs_self R,abs_nonneg R])
    (fun z hz v=>by
      rw[S3.zHe hD (hw.of_le S12.zAx) (hqs.of_le S12.zAx) hz,
        S3.zEk hD _ (hq.of_le S12.zAx) hz]
      have h1:=hwL z hz v
      have h2:=mul_le_mul_of_nonneg_left (hqL z hz v) (inv_nonneg.2 hε.le)
      have h3:4*(c/(4*ε))*‖v‖^2=ε⁻¹*(c*‖v‖^2):=by field_simp
      rw[h3]; linarith)
    hG (zKg hD hwR hG2) (fun j=>zKg hD hwR (hdG j))
  refine⟨h,hh,zJh ?_⟩
  rw[mul_pow,zEh (by positivity),zGn hD hw.continuousOn]
  have he:Qe (Qa 1)≠ ⊤:=ENNReal.ofReal_ne_top
  calc ∫⁻z in D,‖(G-h) z‖ₑ^2*Qe (Qa (-w z))
      ≤ ∫⁻z in D,Qe (Qa 1)*
          (‖G z-h z‖ₑ^2*Qe (Qa (-(w z+ε⁻¹*q z)))):=by
        refine setLIntegral_mono' hD.measurableSet fun z hz=>?_
        rw[mul_left_comm,←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add,Pi.sub_apply]
        gcongr
        linarith[hq1 z hz]
    _=Qe (Qa 1)*∫⁻z in D,
          ‖G z-h z‖ₑ^2*Qe (Qa (-(w z+ε⁻¹*q z))):=
        lintegral_const_mul' _ _ he
    _≤ Qe (Qa 1)*(Qe (2/(c/(4*ε)))*∑_j:Fin n,B^2):=by
        gcongr
        refine hle.trans ?_
        gcongr with j _
        refine le_trans ?_ (pow_le_pow_left' (hB j) 2)
        rw[zGn hD hw.continuousOn]
        refine setLIntegral_mono' hD.measurableSet fun z hz=>?_
        gcongr
        linarith[hq2 z hz]
    _=_:=by
        rw[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,←mul_assoc,
          ←ENNReal.ofReal_mul (Real.exp_pos _).le,←ENNReal.ofReal_natCast,
          ←ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp; ring
end GA
end
section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
namespace GA
open GA.HD
abbrev X (n:ℕ):=EuclideanSpace ℝ (Fin n)
lemma tube {n:ℕ}{P:ℝ→ E n→ Prop}(hP:∀a b z,0< a→ a≤ b→ P b z→ P a z)
 (h:∀x:X n,‖x‖≤ 2→ ∃j> 0,∀ᶠz in 𝓝 (io n x),P j z) :
 ∃η> 0,∀z:E n,‖rp n z‖≤ 2→ ‖ip n z‖≤ η→ P η z:=by
 have hK:IsCompact (closedBall (0:X n) 2):=isCompact_closedBall _ _
 suffices H:∀s⊆closedBall (0:X n) 2,IsCompact s→ ∃η> 0,∀ᶠy in 𝓝 (0:X n),
   ∀x∈s,P η (io n x+Qg•io n y) by
  obtain⟨η,hη,h1⟩:=H _ subset_rfl hK
  obtain⟨r,hr,h2⟩:=Metric.eventually_nhds_iff.1 h1
  refine⟨min η (r/2),by positivity,fun z hz hz'=>?_⟩
  rw[zGk z]
  refine hP _ η _ (by positivity) (min_le_left _ _) (h2 ?_ _ (by simpa using hz))
  rw[dist_zero_right]
  exact(hz'.trans (min_le_right _ _)).trans_lt (by linarith)
 intro s hs hsc
 have key:∃η> 0,∀ᶠq in 𝓝ˢ s×ˢ 𝓝 (0:X n),P η (io n q.1+Qg•io n q.2):=by
  refine hsc.induction_on (p:=fun s=>∃η> 0,∀ᶠq in 𝓝ˢ s×ˢ 𝓝 (0:X n),
   P η (io n q.1+Qg•io n q.2)) ?_ ?_ ?_ ?_
  ·exact⟨1,one_pos,by simp⟩
  ·rintro s t hst ⟨η,hη,h1⟩
   exact⟨η,hη,h1.filter_mono (prod_mono_left _ (nhdsSet_mono hst))⟩
  ·rintro s t ⟨a,ha,h1⟩ ⟨b,hb,h2⟩
   refine⟨min a b,by positivity,?_⟩
   rw[nhdsSet_union,sup_prod,eventually_sup]
   exact⟨h1.mono fun q hq=>hP _ a _ (by positivity) (min_le_left _ _) hq,
    h2.mono fun q hq=>hP _ b _ (by positivity) (min_le_right _ _) hq⟩
  ·intro x hx
   obtain⟨j,hj,h1⟩:=h x (by simpa using hs hx)
   have hc:Tendsto (fun q:X n× X n=>io n q.1+Qg•io n q.2) (𝓝 (x,0)) (𝓝 (io n x)):=by
    have:Continuous (fun q:X n× X n=>io n q.1+Qg•io n q.2):=by fun_prop
    simpa using this.tendsto (x,0)
   have h2:=hc.eventually h1
   rw[nhds_prod_eq]at h2
   obtain⟨pa,hpa,pb,hpb,hab⟩:=eventually_prod_iff.1 h2
   obtain⟨t,ht,hto,hxt⟩:=_root_.eventually_nhds_iff.1 hpa
   refine⟨t,mem_nhdsWithin_of_mem_nhds (hto.mem_nhds hxt),j,hj,?_⟩
   exact eventually_prod_iff.2 ⟨pa,(hto.mem_nhdsSet.2 subset_rfl) |> fun hh=>mem_of_superset hh ht,pb,hpb,hab⟩
 obtain⟨η,hη,h1⟩:=key
 refine⟨η,hη,?_⟩
 obtain⟨pa,hpa,pb,hpb,hab⟩:=eventually_prod_iff.1 h1
 exact hpb.mono fun y hy x hx=>hab (subset_of_mem_nhdsSet hpa hx) hy
noncomputable def cut (n:ℕ):ContDiffBump (0:X n):=⟨1,2,one_pos,one_lt_two⟩
structure zAt (n:ℕ) (M:Type*) [TopologicalSpace M] where
 I:Type*
 ψ:I→ OpenPartialHomeomorph M (X n)
 tgt:∀k,closedBall 0 3⊆(ψ k).target
 N:I→ Finset I
 hN:∀k i,((ψ k).symm '' closedBall 0 3∩(ψ i).symm '' closedBall 0 3).Nonempty→ i∈N k
 hN':∀k i,i∈N k→ k∈N i
 cover:∀p,∃k,p∈(ψ k).source∧‖ψ k p‖< 1
 τ:I→ I→ E n→ E n
 τ_real:∀k i,∀p∈(ψ k).source,p∈(ψ i).source→ τ k i (io n (ψ k p))=io n (ψ i p)
 τ_an:∀k i,∀p∈(ψ k).source,p∈(ψ i).source→ AnalyticAt ℂ (τ k i) (io n (ψ k p))
namespace zAt
variable {n:ℕ} {M:Type*} [TopologicalSpace M] (A:zAt n M)
open Classical in
noncomputable def L (k a:A.I) (z:E n):ℝ:=
 if rp n z∈(A.ψ k).target∧(A.ψ k).symm (rp n z)∈(A.ψ a).source∧
  ‖A.ψ a ((A.ψ k).symm (rp n z))‖< 3 then cut n (rp n (A.τ k a z)) else 0
variable {A}
lemma zJi (k a:A.I)(z:E n):0≤ A.L k a z:=by
 unfold L; split_ifs
 exacts [(cut n).nonneg,le_rfl]
lemma zKq (k a:A.I)(z:E n):A.L k a z≤ 1:=by
 unfold L; split_ifs
 exacts [(cut n).le_one,zero_le_one]
lemma L_ne {k a:A.I}{z:E n}(h:A.L k a z≠0) :
 rp n z∈(A.ψ k).target∧(A.ψ k).symm (rp n z)∈(A.ψ a).source∧
 ‖A.ψ a ((A.ψ k).symm (rp n z))‖< 3∧‖rp n (A.τ k a z)‖< 2:=by
 unfold L at h
 split_ifs at h with h1
 ·refine⟨h1.1,h1.2.1,h1.2.2,?_⟩
  have:rp n (A.τ k a z)∈Function.support (cut n):=h
  rw[(cut n).support_eq]at this
  simpa[cut] using this
 ·exact absurd rfl h
lemma zLj {k a:A.I}{z:E n}(hz:‖rp n z‖≤ 3)(h:A.L k a z≠0):a∈A.N k:=by
 obtain⟨h1,h2,h3,-⟩:=L_ne h
 exact A.hN k a ⟨(A.ψ k).symm (rp n z),⟨_,by simpa using hz,rfl⟩,
  ⟨_,by simpa using h3.le,(A.ψ a).left_inv h2⟩⟩
lemma zFk {k:A.I}{p:M}(hp:p∈(A.ψ k).source) :
 Tendsto (fun z=>(A.ψ k).symm (rp n z)) (𝓝 (io n (A.ψ k p))) (𝓝 p):=by
 have h1:=(A.ψ k).continuousAt_symm ((A.ψ k).map_source hp)
 have h2:Tendsto (rp n) (𝓝 (io n (A.ψ k p))) (𝓝 (A.ψ k p)):=by
  simpa using(rp n).continuous.tendsto (io n (A.ψ k p))
 have h3:=h1.tendsto.comp h2
 rwa [(A.ψ k).left_inv hp]at h3
lemma zMa {k:A.I}{p:M}(hp:p∈(A.ψ k).source) :
 ∀ᶠz in 𝓝 (io n (A.ψ k p)),rp n z∈(A.ψ k).target:=by
 have h2:Tendsto (rp n) (𝓝 (io n (A.ψ k p))) (𝓝 (A.ψ k p)):=by
  simpa using(rp n).continuous.tendsto (io n (A.ψ k p))
 exact h2.eventually ((A.ψ k).open_target.mem_nhds ((A.ψ k).map_source hp))
lemma zDu {k a:A.I}{p:M}(hp:p∈(A.ψ k).source)(ha:p∈(A.ψ a).source) :
 Tendsto (A.τ k a) (𝓝 (io n (A.ψ k p))) (𝓝 (io n (A.ψ a p))):=by
 have:=(A.τ_an k a p hp ha).continuousAt.tendsto
 rwa [A.τ_real k a p hp ha]at this
lemma zGt {k a:A.I}{p:M}(hp:p∈(A.ψ k).source)(ha:p∈(A.ψ a).source)
 (h3:‖A.ψ a p‖< 3) :
 A.L k a=ᶠ[𝓝 (io n (A.ψ k p))] fun z=>cut n (rp n (A.τ k a z)):=by
 have h1:=(zFk hp).eventually ((A.ψ a).open_source.mem_nhds ha)
 have h2:=((((A.ψ a).continuousAt ha).tendsto.comp (zFk hp)).norm).eventually
  (gt_mem_nhds h3)
 filter_upwards[zMa hp,h1,h2]with z a1 a2 a3
 exact if_pos ⟨a1,a2,a3⟩
lemma L_far [T2Space M]{k a:A.I}{p:M}(hp:p∈(A.ψ k).source)
 (ha:p∈(A.ψ a).source→ 2< ‖A.ψ a p‖) :
 A.L k a=ᶠ[𝓝 (io n (A.ψ k p))] 0:=by
 by_cases hs:p∈(A.ψ a).source
 ·have h1:Tendsto (fun z=>‖rp n (A.τ k a z)‖) (𝓝 (io n (A.ψ k p))) (𝓝 ‖A.ψ a p‖):=by
   have:=((rp n).continuous.tendsto _).comp (zDu hp hs)
   simpa using this.norm
  filter_upwards[h1.eventually (lt_mem_nhds (ha hs))]with z hz
  by_contra h
  exact absurd (L_ne h).2.2.2 (not_lt.2 hz.le)
 ·have hc:IsCompact ((A.ψ a).symm '' closedBall 0 3):=
   (isCompact_closedBall _ _).image_of_continuousOn
    ((A.ψ a).continuousOn_symm.mono (A.tgt a))
  have hn:p ∉ (A.ψ a).symm '' closedBall 0 3:=by
   rintro⟨x,hx,rfl⟩
   exact hs ((A.ψ a).map_target (A.tgt a hx))
  filter_upwards[(zFk hp).eventually (hc.isClosed.isOpen_compl.mem_nhds hn)]with z hz
  by_contra h
  obtain⟨-,h2,h3,-⟩:=L_ne h
  exact hz ⟨_,by simpa using h3.le,(A.ψ a).left_inv h2⟩
lemma zMe {k i a:A.I}{p:M}(hk:p∈(A.ψ k).source)(hi:p∈(A.ψ i).source)
 (ha:p∈(A.ψ a).source) :
 (fun z=>A.τ i a (A.τ k i z))=ᶠ[𝓝 (io n (A.ψ k p))] A.τ k a:=by
 refine zEm ?_ (A.τ_an k a p hk ha) ?_
 ·refine AnalyticAt.fun_comp ?_ (A.τ_an k i p hk hi)
  rw[A.τ_real k i p hk hi]; exact A.τ_an i a p hi ha
 ·have h0:=(A.ψ k).continuousAt_symm ((A.ψ k).map_source hk)
  have h0':Tendsto (A.ψ k).symm (𝓝 (A.ψ k p)) (𝓝 p):=by
   have:=h0.tendsto; rwa [(A.ψ k).left_inv hk]at this
  filter_upwards[(A.ψ k).open_target.mem_nhds ((A.ψ k).map_source hk),
   h0'.eventually ((A.ψ i).open_source.mem_nhds hi),
   h0'.eventually ((A.ψ a).open_source.mem_nhds ha)]with y h1 h2 h3
  have hy:=(A.ψ k).map_target h1
  have e:y=A.ψ k ((A.ψ k).symm y):=((A.ψ k).right_inv h1).symm
  rw[e,A.τ_real k i _ hy h2,A.τ_real i a _ h2 h3,A.τ_real k a _ hy h3]
lemma zNi {k:A.I}{p:M}(hk:p∈(A.ψ k).source) :
 A.τ k k=ᶠ[𝓝 (io n (A.ψ k p))] id:=by
 refine zEm (A.τ_an k k p hk hk) analyticAt_id ?_
 filter_upwards[(A.ψ k).open_target.mem_nhds ((A.ψ k).map_source hk)]with y h1
 have hy:=(A.ψ k).map_target h1
 have e:y=A.ψ k ((A.ψ k).symm y):=((A.ψ k).right_inv h1).symm
 rw[e,A.τ_real k k _ hy hy]; rfl
lemma τ_inv {k i:A.I}{p:M}(hk:p∈(A.ψ k).source)(hi:p∈(A.ψ i).source) :
 ∀ᶠz in 𝓝 (io n (A.ψ k p)),A.τ i k (A.τ k i z)=z:=by
 filter_upwards[zMe hk hi hk,zNi hk]with z h1 h2
 rw[h1,h2]; rfl
lemma zMf [T2Space M]{k i a:A.I}{p:M}(hk:p∈(A.ψ k).source)(hi:p∈(A.ψ i).source) :
 ∀ᶠz in 𝓝 (io n (A.ψ k p)),A.L i a (A.τ k i z)=A.L k a z∧
 (A.L k a z≠0→ A.τ i a (A.τ k i z)=A.τ k a z):=by
 by_cases ha:p∈(A.ψ a).source∧‖A.ψ a p‖< 3
 ·filter_upwards[zMe hk hi ha.1,zGt hk ha.1 ha.2,
   (zDu hk hi).eventually (zGt hi ha.1 ha.2)]with z h1 h2 h3
  exact⟨by rw[h3,h2,h1],fun _=>h1⟩
 ·have ha':p∈(A.ψ a).source→ 2< ‖A.ψ a p‖:=fun h=>by
   have:=not_lt.1 fun h3=>ha ⟨h,h3⟩
   linarith
  filter_upwards[L_far hk ha',(zDu hk hi).eventually (L_far hi ha')]with z h1 h2
  exact⟨by rw[h1,h2]; rfl,fun h=>absurd h1 h⟩
lemma zEb [T2Space M]{k i:A.I}{p:M}(hk:p∈(A.ψ k).source){P:E n→ Prop}
 (h:p∈(A.ψ i).source→ ‖A.ψ i p‖≤ 2→ ∀ᶠz in 𝓝 (io n (A.ψ k p)),P z) :
 ∀ᶠz in 𝓝 (io n (A.ψ k p)),A.L k i z≠0→ P z:=by
 by_cases hi:p∈(A.ψ i).source∧‖A.ψ i p‖≤ 2
 ·exact(h hi.1 hi.2).mono fun z hz _=>hz
 ·exact(L_far (a:=i) hk fun h1=>not_le.1 fun h2=>hi ⟨h1,h2⟩).mono fun z hz h0=>absurd hz h0
end zAt
end GA
end
section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff InnerProductSpace
namespace GA
open GA.HD
lemma zBx {ι:Type*}{n:ℕ}(s:Finset ι){P:ι→ ℝ→ E n→ Prop}
 (hP:∀i∈s,∀a b z,0< a→ a≤ b→ P i b z→ P i a z)
 (h:∀i∈s,∃η> 0,∀z:E n,‖rp n z‖≤ 2→ ‖ip n z‖≤ η→ P i η z) :
 ∃η> 0,∀z:E n,‖rp n z‖≤ 2→ ‖ip n z‖≤ η→ ∀i∈s,P i η z:=by
 classical
 induction s using Finset.induction_on with
 | empty=>exact⟨1,one_pos,by simp⟩
 | insert a s _ ih=>
  obtain⟨η,hη,h1⟩:=ih (fun i hi=>hP i (Finset.mem_insert_of_mem hi))
   (fun i hi=>h i (Finset.mem_insert_of_mem hi))
  obtain⟨η',hη',h2⟩:=h a (Finset.mem_insert_self _ _)
  refine⟨min η η',by positivity,fun z hz hz' i hi=>?_⟩
  rcases Finset.mem_insert.1 hi with rfl | hi'
  ·exact hP _ hi _ _ _ (by positivity) (min_le_right _ _) (h2 z hz (hz'.trans (min_le_right _ _)))
  ·exact hP _ hi _ _ _ (by positivity) (min_le_left _ _) (h1 z hz (hz'.trans (min_le_left _ _)) i hi')
lemma zJx {n:ℕ}{f:E n→ ℝ}{z:E n}(hf:ContDiffAt ℝ 2 f z)(v:E n) :
 levi f z v=fderiv ℝ (fderiv ℝ f) z v v+
 fderiv ℝ (fderiv ℝ f) z (Qg•v) (Qg•v):=by
 have hd:Qc ℝ (fderiv ℝ f) z:=
  (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
 have h:∀w:E n,fderiv ℝ (fun y=>fderiv ℝ f y w) z w=fderiv ℝ (fderiv ℝ f) z w w:=by
  intro w
  have:=(hd.hasFDerivAt.clm_apply (hasFDerivAt_const w z)).fderiv
  rw[this]; simp
 unfold levi
 rw[h,h]
lemma zFs {n:ℕ}{F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]{f:E n→ F}{z:E n}
 (hf:ContDiffAt ℝ ∞ f z):∀ᶠy in 𝓝 z,ContDiffAt ℝ 2 f y:=
 (hf.of_le S12.zAx).eventually (by simp)
lemma zLa {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]{f:V→ ℝ}{z:V}
 (hf:ContDiffAt ℝ ∞ f z){ε:ℝ}(hε:0< ε) :
 ∀ᶠy in 𝓝 z,‖fderiv ℝ (fderiv ℝ f) y-fderiv ℝ (fderiv ℝ f) z‖< ε:=by
 have hc:=((hf.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).continuousAt
 filter_upwards[hc.preimage_mem_nhds (ball_mem_nhds _ hε)]with y hy
 exact mem_ball_iff_norm.1 hy
lemma zLk {n:ℕ}{f:E n→ ℝ}{z:E n}(hf:ContDiffAt ℝ ∞ f z){ε:ℝ}(hε:0< ε) :
 ∀ᶠy in 𝓝 z,‖fderiv ℝ (fderiv ℝ f) y-fderiv ℝ (fderiv ℝ f) z‖< ε:=
 zLa hf hε
lemma zLf {n:ℕ}(v:E n):‖Qg•v‖=‖v‖:=by simp[norm_smul]
lemma zMn {n:ℕ}(B:E n→L[ℝ] E n→L[ℝ] ℝ)(v:E n) :
 |B v v+B (Qg•v) (Qg•v)| ≤ 2*‖B‖*‖v‖^2:=by
 have h1:=B.le_opNorm₂ v v
 have h2:=B.le_opNorm₂ (Qg•v) (Qg•v)
 rw[zLf]at h2
 rw[Real.norm_eq_abs]at h1 h2
 refine(abs_add_le _ _).trans ?_
 nlinarith
lemma zLr {n:ℕ}{f:E n→ ℝ}{z:E n}(hf:ContDiffAt ℝ ∞ f z){c:ℝ}(hc:0< c)
 (h:∀v,c*‖v‖^2≤ levi f z v):∀ᶠy in 𝓝 z,∀v,c/2*‖v‖^2≤ levi f y v:=by
 have h1:=zLk hf (show (0:ℝ)< c/4 by positivity)
 filter_upwards[h1,zFs hf]with y hy h2 v
 have h3:=h v
 rw[zJx (zFs hf).self_of_nhds]at h3
 rw[zJx h2]
 have h4:=(abs_le.1 (zMn (fderiv ℝ (fderiv ℝ f) y-fderiv ℝ (fderiv ℝ f) z) v)).1
 simp only[ContinuousLinearMap.sub_apply]at h4
 nlinarith[sq_nonneg ‖v‖]
lemma zLs {n:ℕ}{f:E n→ ℝ}{z:E n}(hf:ContDiffAt ℝ ∞ f z) :
 ∃C> 0,∀ᶠy in 𝓝 z,∀v,|levi f y v| ≤ C*‖v‖^2:=by
 refine⟨2*(‖fderiv ℝ (fderiv ℝ f) z‖+1),by positivity,?_⟩
 have h1:=zLk hf one_pos
 filter_upwards[h1,zFs hf]with y hy h2 v
 rw[zJx h2]
 refine(zMn _ v).trans ?_
 have h3:=norm_sub_norm_le (fderiv ℝ (fderiv ℝ f) y) (fderiv ℝ (fderiv ℝ f) z)
 have h4:‖fderiv ℝ (fderiv ℝ f) y‖≤ ‖fderiv ℝ (fderiv ℝ f) z‖+1:=by linarith
 gcongr
lemma zLu {n:ℕ}{f:E n→ ℂ}{z:E n}(hf:ContDiffAt ℝ ∞ f z) :
 ∃C> 0,∀ᶠy in 𝓝 z,∀j,‖zAa j f y‖≤ C:=by
 refine⟨‖fderiv ℝ f z‖+1,by positivity,?_⟩
 have h1:=(hf.fderiv_right (m:=∞) (by simp)).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
 filter_upwards[h1]with y hy j
 have a1:=(fderiv ℝ f y).le_opNorm (EuclideanSpace.single j 1)
 have a2:=(fderiv ℝ f y).le_opNorm (EuclideanSpace.single j Qg)
 simp only[EuclideanSpace.norm_single,norm_one,Complex.norm_I,mul_one]at a1 a2
 unfold zAa
 rw[norm_div,Complex.norm_two,div_le_iff₀ two_pos]
 refine(norm_add_le _ _).trans ?_
 rw[norm_mul,Complex.norm_I,one_mul]
 linarith
lemma zKz {n:ℕ}{F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 {l:E n→ ℝ}{u:E n→ F}{z:E n}(hl:ContDiffAt ℝ ∞ l z)
 (hu:ContDiffAt ℝ ∞ u z)(h0:u z=0)(v:E n) :
 levi (fun y=>l y*‖u y‖^2) z v=
 2*l z*(‖fderiv ℝ u z v‖^2+‖fderiv ℝ u z (Qg•v)‖^2):=by
 have key:∀w,fderiv ℝ (fun y=>fderiv ℝ (fun y=>l y*‖u y‖^2) y w) z w=
   2*l z*‖fderiv ℝ u z w‖^2:=by
  intro w
  have hev:(fun y=>fderiv ℝ (fun y=>l y*‖u y‖^2) y w)=ᶠ[𝓝 z]
    fun y=>l y*(2*⟪u y,fderiv ℝ u y w⟫_ℝ)+‖u y‖^2*fderiv ℝ l y w:=by
   filter_upwards[zFs hl,zFs hu]with y h1 h2
   have d1:=(h1.differentiableAt (by norm_num)).hasFDerivAt
   have d2:=(h2.differentiableAt (by norm_num)).hasFDerivAt
   have h:HasFDerivAt (fun y=>l y*‖u y‖^2) _ y:=d1.mul d2.norm_sq
   rw[h.fderiv]
   simp
  have d1:=(hl.differentiableAt (by simp)).hasFDerivAt
  have d2:=(hu.differentiableAt (by simp)).hasFDerivAt
  have d3:HasFDerivAt (fun y=>fderiv ℝ u y w) _ z:=
   (((hu.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const w z))
  have d4:HasFDerivAt (fun y=>fderiv ℝ l y w) _ z:=
   (((hl.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const w z))
  have h:HasFDerivAt (fun y=>l y*(2*⟪u y,fderiv ℝ u y w⟫_ℝ)+‖u y‖^2*fderiv ℝ l y w) _ z:=
   (d1.mul ((d2.inner ℝ d3).const_mul 2)).add (d2.norm_sq.mul d4)
  rw[hev.fderiv_eq,h.fderiv]
  simp[h0,fderivInnerCLM_apply,real_inner_self_eq_norm_sq]
  ring
 unfold levi
 rw[key,key]; ring
lemma zLq {n:ℕ}{f g:E n→ ℝ}{z:E n}(h:f=ᶠ[𝓝 z] g)(v:E n) :
 levi f z v=levi g z v:=by
 have h2:fderiv ℝ f=ᶠ[𝓝 z] fderiv ℝ g:=h.fderiv
 have h1:∀w,(fun y=>fderiv ℝ f y w)=ᶠ[𝓝 z] fun y=>fderiv ℝ g y w:=fun w=>
  h2.mono fun y hy=>congrArg (fun T=>T w) hy
 unfold levi
 rw[(h1 v).fderiv_eq,(h1 (Qg•v)).fderiv_eq]
lemma zKf {n:ℕ}(z v:E n):levi (fun _=>0) z v=0:=by simp[levi]
lemma zGm {n:ℕ}{f g:E n→ ℝ}{z:E n}(hf:ContDiffAt ℝ ∞ f z)
 (hg:ContDiffAt ℝ ∞ g z)(v:E n) :
 levi (fun y=>f y+g y) z v=levi f z v+levi g z v:=by
 have key:∀w,fderiv ℝ (fun y=>fderiv ℝ (fun y=>f y+g y) y w) z w=
   fderiv ℝ (fun y=>fderiv ℝ f y w) z w+fderiv ℝ (fun y=>fderiv ℝ g y w) z w:=by
  intro w
  have hev:(fun y=>fderiv ℝ (fun y=>f y+g y) y w)=ᶠ[𝓝 z]
    fun y=>fderiv ℝ f y w+fderiv ℝ g y w:=by
   filter_upwards[zFs hf,zFs hg]with y h1 h2
   rw[fderiv_fun_add (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))]
   rfl
  have d:∀{f:E n→ ℝ},ContDiffAt ℝ ∞ f z→ Qc ℝ (fun y=>fderiv ℝ f y w) z:=
   fun h=>(((h.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).clm_apply
    (differentiableAt_const w))
  rw[hev.fderiv_eq,fderiv_fun_add (d hf) (d hg)]
  rfl
 unfold levi
 rw[key,key]; ring
lemma zJd {ι:Type*}{n:ℕ}(s:Finset ι){f:ι→ E n→ ℝ}{z:E n}
 (hf:∀i∈s,ContDiffAt ℝ ∞ (f i) z)(v:E n) :
 levi (fun y=>∑i∈s,f i y) z v=∑i∈s,levi (f i) z v:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using zKf z v
 | insert a s ha ih=>
  simp only[Finset.sum_insert ha]
  rw[zGm (hf a (Finset.mem_insert_self _ _))
   (ContDiffAt.sum fun i hi=>hf i (Finset.mem_insert_of_mem hi)),
   ih fun i hi=>hf i (Finset.mem_insert_of_mem hi)]
lemma ip_I {n:ℕ}(w:E n):ip n (Qg•w)=rp n w:=by ext i; simp[ip,rp]
lemma zDr {n:ℕ}(w:E n):‖ip n w‖^2+‖rp n w‖^2=‖w‖^2:=by
 rw[EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
  ←Finset.sum_add_distrib]
 refine Qd rfl fun i _=>?_
 rw[Complex.sq_norm,Complex.normSq_apply]
 simp[ip,rp]; ring
namespace zAt
variable {n:ℕ} {M:Type*} [TopologicalSpace M] {A:zAt n M}
lemma zCh {k a:A.I}{p:M}(hp:p∈(A.ψ k).source)(ha:p∈(A.ψ a).source) :
 ContDiffAt ℝ ∞ (A.τ k a) (io n (A.ψ k p)):=
 ((A.τ_an k a p hp ha).contDiffAt (n:=∞)).restrict_scalars ℝ
lemma zDy [T2Space M]{k a:A.I}{p:M}(hp:p∈(A.ψ k).source) :
 ContDiffAt ℝ ∞ (A.L k a) (io n (A.ψ k p)):=by
 by_cases ha:p∈(A.ψ a).source∧‖A.ψ a p‖< 3
 ·refine ContDiffAt.congr_of_eventuallyEq ?_ (zGt hp ha.1 ha.2)
  exact(cut n).contDiff.contDiffAt.comp _
   ((rp n).contDiff.contDiffAt.comp _ (zCh hp ha.1))
 ·refine contDiffAt_const.congr_of_eventuallyEq (L_far hp fun h=>?_)
  have:=not_lt.1 fun h3=>ha ⟨h,h3⟩
  linarith
noncomputable def Q (A:zAt n M) (k a:A.I) (z:E n):ℝ:=A.L k a z*‖ip n (A.τ k a z)‖^2
noncomputable def s (A:zAt n M) (k:A.I) (z:E n):ℝ:=∑a∈A.N k,A.L k a z
noncomputable def q (A:zAt n M) (k:A.I) (z:E n):ℝ:=∑a∈A.N k,A.Q k a z
lemma zHu [T2Space M]{k a:A.I}{p:M}(hp:p∈(A.ψ k).source) :
 ContDiffAt ℝ ∞ (A.Q k a) (io n (A.ψ k p)):=by
 by_cases ha:p∈(A.ψ a).source∧‖A.ψ a p‖< 3
 ·exact(zDy hp).mul (((ip n).contDiff.contDiffAt.comp _ (zCh hp ha.1)).norm_sq ℝ)
 ·refine(contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
   ((L_far (a:=a) hp fun h=>?_).mono fun z hz=>by simp[Q,show A.L k a z=0 from hz])
  have:=not_lt.1 fun h3=>ha ⟨h,h3⟩
  linarith
lemma zKw (k a:A.I)(z:E n):0≤ A.Q k a z:=mul_nonneg (zJi _ _ _) (sq_nonneg _)
lemma zKy [T2Space M]{k:A.I}{p:M}(hp:p∈(A.ψ k).source) :
 ContDiffAt ℝ ∞ (A.q k) (io n (A.ψ k p)):=ContDiffAt.sum fun _ _=>zHu hp
lemma zGh {k:A.I}{p:M}(hp:p∈(A.ψ k).source)(h2:‖A.ψ k p‖≤ 2) :
 ∃a∈A.N k,p∈(A.ψ a).source∧‖A.ψ a p‖< 1:=by
 obtain⟨a,ha,h1⟩:=A.cover p
 refine⟨a,A.hN k a ⟨p,⟨_,?_,(A.ψ k).left_inv hp⟩,⟨_,?_,(A.ψ a).left_inv ha⟩⟩,ha,h1⟩
 ·simpa using h2.trans (by norm_num)
 ·simpa using h1.le.trans (by norm_num)
lemma L_one {k a:A.I}{p:M}(hp:p∈(A.ψ k).source)(ha:p∈(A.ψ a).source)
 (h1:‖A.ψ a p‖< 1):∀ᶠz in 𝓝 (io n (A.ψ k p)),A.L k a z=1:=by
 have h2:Tendsto (fun z=>‖rp n (A.τ k a z)‖) (𝓝 (io n (A.ψ k p))) (𝓝 ‖A.ψ a p‖):=by
  have:=((rp n).continuous.tendsto _).comp (zDu hp ha)
  simpa using this.norm
 filter_upwards[zGt hp ha (h1.trans (by norm_num)),h2.eventually (gt_mem_nhds h1)]with z a1 a2
 rw[a1]
 exact(cut n).one_of_mem_closedBall (by simpa[cut] using a2.le)
lemma zJn {k i:A.I}{p:M}(hk:p∈(A.ψ k).source)(hi:p∈(A.ψ i).source)(v:E n) :
 fderiv ℝ (A.τ i k) (io n (A.ψ i p)) (fderiv ℝ (A.τ k i) (io n (A.ψ k p)) v)=v:=by
 have d1:=((zCh hk hi).differentiableAt (by simp)).hasFDerivAt
 have d2:=((zCh hi hk).differentiableAt (by simp)).hasFDerivAt
 rw[←A.τ_real k i p hk hi]at d2 ⊢
 have h:=(d2.comp _ d1).congr_of_eventuallyEq
  (f₁:=id) ((τ_inv hk hi).mono fun z hz=>hz.symm)
 have:=h.unique (hasFDerivAt_id _)
 exact congrArg (fun T=>T v) this
lemma zMt {k a:A.I}{p:M}(hp:p∈(A.ψ k).source)(ha:p∈(A.ψ a).source)(v:E n) :
 fderiv ℝ (A.τ k a) (io n (A.ψ k p)) (Qg•v)=
 Qg•fderiv ℝ (A.τ k a) (io n (A.ψ k p)) v:=by
 have h:=((A.τ_an k a p hp ha).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
 rw[h]; simp
lemma zMc [T2Space M]{k a:A.I}{p:M}(hp:p∈(A.ψ k).source)(ha:p∈(A.ψ a).source)
 (v:E n):levi (A.Q k a) (io n (A.ψ k p)) v=
 2*A.L k a (io n (A.ψ k p))*‖fderiv ℝ (A.τ k a) (io n (A.ψ k p)) v‖^2:=by
 have hu:ContDiffAt ℝ ∞ (fun z=>ip n (A.τ k a z)) (io n (A.ψ k p)):=
  (ip n).contDiff.contDiffAt.comp _ (zCh hp ha)
 have hd:∀w,fderiv ℝ (fun z=>ip n (A.τ k a z)) (io n (A.ψ k p)) w=
   ip n (fderiv ℝ (A.τ k a) (io n (A.ψ k p)) w):=fun w=>by
  have h:HasFDerivAt (fun z=>ip n (A.τ k a z)) _ (io n (A.ψ k p)):=
   (ip n).hasFDerivAt.comp _ ((zCh hp ha).differentiableAt (by simp)).hasFDerivAt
  rw[h.fderiv]; rfl
 have h:=zKz (zDy (a:=a) hp) hu (by rw[A.τ_real k a p hp ha,ip_io]) v
 rw[hd,hd,zMt hp ha,ip_I,zDr]at h
 exact h
lemma zKp [T2Space M]{k a:A.I}{p:M}(hp:p∈(A.ψ k).source)(v:E n) :
 0≤ levi (A.Q k a) (io n (A.ψ k p)) v:=by
 by_cases ha:p∈(A.ψ a).source
 ·rw[zMc hp ha]
  have:=zJi k a (io n (A.ψ k p))
  positivity
 ·rw[zLq (g:=fun _=>0) ((L_far (a:=a) hp fun h=>absurd h ha).mono
   fun z hz=>by simp[Q,show A.L k a z=0 from hz]),zKf]
lemma zMh [T2Space M]{k:A.I}{p:M}(hp:p∈(A.ψ k).source)(h2:‖A.ψ k p‖≤ 2) :
 ∃c> 0,∀ᶠz in 𝓝 (io n (A.ψ k p)),∀v,c*‖v‖^2≤ levi (A.q k) z v:=by
 obtain⟨a,haN,ha,h1⟩:=zGh hp h2
 set T:=fderiv ℝ (A.τ a k) (io n (A.ψ a p))
 have hC:0< ‖T‖+1:=by positivity
 refine⟨2/(‖T‖+1)^2/2,by positivity,zLr (zKy hp) (by positivity) fun v=>?_⟩
 have e:levi (A.q k) (io n (A.ψ k p)) v=∑a∈A.N k,levi (A.Q k a) (io n (A.ψ k p)) v:=
  zJd _ (fun _ _=>zHu hp) v
 rw[e]
 refine le_trans ?_ (Finset.single_le_sum (fun i _=>zKp (a:=i) hp v) haN)
 rw[zMc hp ha,(L_one hp ha h1).self_of_nhds]
 have h3:=T.le_opNorm (fderiv ℝ (A.τ k a) (io n (A.ψ k p)) v)
 rw[zJn hp ha]at h3
 set w:=fderiv ℝ (A.τ k a) (io n (A.ψ k p)) v
 have h4:‖v‖≤ (‖T‖+1)*‖w‖:=h3.trans (by gcongr; linarith)
 have h5:‖v‖^2≤ ((‖T‖+1)*‖w‖)^2:=by gcongr
 rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 nlinarith
lemma zMi [T2Space M]{k:A.I}{p:M}(hp:p∈(A.ψ k).source)(h2:‖A.ψ k p‖≤ 2) :
 ∀ᶠz in 𝓝 (io n (A.ψ k p)),A.q k z=0→ ip n z=0:=by
 obtain⟨a,haN,ha,h1⟩:=zGh hp h2
 have h3:∀ᶠy in 𝓝 (A.ψ a p),ip n (A.τ a k (io n y))=0:=by
  have h0':Tendsto (A.ψ a).symm (𝓝 (A.ψ a p)) (𝓝 p):=by
   have:=((A.ψ a).continuousAt_symm ((A.ψ a).map_source ha)).tendsto
   rwa [(A.ψ a).left_inv ha]at this
  filter_upwards[(A.ψ a).open_target.mem_nhds ((A.ψ a).map_source ha),
   h0'.eventually ((A.ψ k).open_source.mem_nhds hp)]with y a1 a2
  have:=A.τ_real a k _ ((A.ψ a).map_target a1) a2
  rw[(A.ψ a).right_inv a1]at this
  rw[this,ip_io]
 have h4:Tendsto (fun z=>rp n (A.τ k a z)) (𝓝 (io n (A.ψ k p))) (𝓝 (A.ψ a p)):=by
  have:Tendsto (fun z=>rp n (A.τ k a z)) _ (𝓝 (rp n (io n (A.ψ a p)))):=
   ((rp n).continuous.tendsto _).comp (zDu hp ha)
  rwa [rp_io]at this
 filter_upwards[L_one hp ha h1,h4.eventually h3,τ_inv hp ha]with z a1 a2 a3 hq
 have h5:A.Q k a z=0:=(Finset.sum_eq_zero_iff_of_nonneg fun i _=>zKw _ _ _).1 hq a haN
 have h6:ip n (A.τ k a z)=0:=by simpa[Q,a1] using h5
 have h7:=zGk (A.τ k a z)
 rw[h6,map_zero,smul_zero,add_zero]at h7
 rw[←a3,h7]; exact a2
lemma zNh {k i:A.I}{p:M}(hk:p∈(A.ψ k).source)(hi:p∈(A.ψ i).source) :
 ∃c> 0,∀ᶠz in 𝓝 (io n (A.ψ k p)),c≤ |(fderiv ℝ (A.τ k i) z).det|:=by
 have hne:(fderiv ℝ (A.τ k i) (io n (A.ψ k p))).det≠0:=by
  have h:(fderiv ℝ (A.τ i k) (io n (A.ψ i p))).comp (fderiv ℝ (A.τ k i) (io n (A.ψ k p)))=
    ContinuousLinearMap.id ℝ _:=by ext1 v; exact zJn hk hi v
  have h':=congrArg (fun T:E n→L[ℝ] E n=>LinearMap.det (T:E n→ₗ[ℝ] E n)) h
  simp only[ContinuousLinearMap.toLinearMap_comp,LinearMap.det_comp,ContinuousLinearMap.coe_id,LinearMap.det_id]at h'
  exact right_ne_zero_of_mul (h'.trans_ne one_ne_zero)
 have hc:ContinuousAt (fun z=>|(fderiv ℝ (A.τ k i) z).det|) (io n (A.ψ k p)):=
  (ContinuousLinearMap.continuous_det.continuousAt.comp
   ((zCh hk hi).fderiv_right (m:=∞) (by simp)).continuousAt).abs
 exact⟨_,half_pos (abs_pos.2 hne),(hc.eventually (lt_mem_nhds (half_lt_self (abs_pos.2 hne)))).mono
  fun z hz=>hz.le⟩
end zAt
end GA
end
section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff InnerProductSpace
namespace GA
open GA.HD
namespace zAt
variable {n:ℕ} {M:Type*} [TopologicalSpace M] {A:zAt n M}
lemma tubeA (k:A.I){P:ℝ→ E n→ Prop}(hP:∀a b z,0< a→ a≤ b→ P b z→ P a z)
 (h:∀p∈(A.ψ k).source,‖A.ψ k p‖≤ 2→ ∃c> 0,∀ᶠz in 𝓝 (io n (A.ψ k p)),P c z) :
 ∃η> 0,∀z:E n,‖rp n z‖≤ 2→ ‖ip n z‖≤ η→ P η z:=by
 refine tube hP fun x hx=>?_
 have hx':x∈(A.ψ k).target:=A.tgt k (by simpa using hx.trans (by norm_num))
 have:=h _ ((A.ψ k).map_target hx') (by rwa [(A.ψ k).right_inv hx'])
 rwa [(A.ψ k).right_inv hx']at this
noncomputable def L' (A:zAt n M) (k a:A.I) (z:E n):ℝ:=Real.smoothTransition (2*A.L k a z-1)
noncomputable def s' (A:zAt n M) (k:A.I) (z:E n):ℝ:=∑a∈A.N k,A.L' k a z
noncomputable def ch (A:zAt n M) (k a:A.I) (z:E n):ℝ:=A.L' k a z/A.s' k z
lemma zHr (k a:A.I)(z:E n):0≤ A.L' k a z:=Real.smoothTransition.nonneg _
lemma L'_ne {k a:A.I}{z:E n}(h:A.L' k a z≠0):1/2< A.L k a z:=by
 by_contra hh
 exact h (Real.smoothTransition.zero_of_nonpos (by linarith[not_lt.1 hh]))
lemma zHj {k a:A.I}{z:E n}(h:ContDiffAt ℝ ∞ (A.L k a) z) :
 ContDiffAt ℝ ∞ (A.L' k a) z:=
 Real.smoothTransition.contDiffAt.comp z ((contDiffAt_const.mul h).sub contDiffAt_const)
lemma zFb {k a:A.I}{z:E n}(h:∀a∈A.N k,ContDiffAt ℝ ∞ (A.L k a) z)
 (ha:a∈A.N k)(hs:1≤ A.s' k z):ContDiffAt ℝ ∞ (A.ch k a) z:=
 (zHj (h a ha)).div (ContDiffAt.sum fun i hi=>zHj (h i hi)) (by positivity)
lemma ev_s' [T2Space M]{k:A.I}{p:M}(hp:p∈(A.ψ k).source)(h2:‖A.ψ k p‖≤ 2) :
 ∀ᶠz in 𝓝 (io n (A.ψ k p)),1≤ A.s' k z:=by
 obtain⟨a,haN,ha,h1⟩:=zGh hp h2
 filter_upwards[L_one hp ha h1]with z hz
 have:A.L' k a z=1:=by
  unfold L'; rw[hz]; exact Real.smoothTransition.one_of_one_le (by norm_num)
 rw[←this]
 exact Finset.single_le_sum (f:=fun a=>A.L' k a z) (fun i _=>zHr _ _ _) haN
lemma zGe [T2Space M]{k a:A.I}{p:M}(hp:p∈(A.ψ k).source) :
 ∀ᶠz in 𝓝 (io n (A.ψ k p)),ContDiffAt ℝ ∞ (A.L k a) z:=by
 by_cases ha:p∈(A.ψ a).source∧‖A.ψ a p‖< 3
 ·filter_upwards[(zGt hp ha.1 ha.2).eventually_nhds,(A.τ_an k a p hp ha.1).eventually_analyticAt]
   with z h1 h2
  refine ContDiffAt.congr_of_eventuallyEq ?_ h1
  exact(cut n).contDiff.contDiffAt.comp _
   ((rp n).contDiff.contDiffAt.comp _ ((h2.contDiffAt (n:=∞)).restrict_scalars ℝ))
 ·have hf:p∈(A.ψ a).source→ 2< ‖A.ψ a p‖:=fun h=>by
   have:=not_lt.1 fun h3=>ha ⟨h,h3⟩
   linarith
  filter_upwards[(L_far hp hf).eventually_nhds]with z h1
  exact contDiffAt_const.congr_of_eventuallyEq h1
lemma zJq [T2Space M]{k a:A.I}{p:M}(hp:p∈(A.ψ k).source) :
 ∀ᶠz in 𝓝 (io n (A.ψ k p)),ContDiffAt ℝ ∞ (A.Q k a) z:=by
 by_cases ha:p∈(A.ψ a).source∧‖A.ψ a p‖< 3
 ·filter_upwards[zGe (a:=a) hp,(A.τ_an k a p hp ha.1).eventually_analyticAt]
   with z h1 h2
  exact h1.mul (((ip n).contDiff.contDiffAt.comp _
   ((h2.contDiffAt (n:=∞)).restrict_scalars ℝ)).norm_sq ℝ)
 ·have hf:p∈(A.ψ a).source→ 2< ‖A.ψ a p‖:=fun h=>by
   have:=not_lt.1 fun h3=>ha ⟨h,h3⟩
   linarith
  filter_upwards[(L_far hp hf).eventually_nhds]with z h1
  exact(contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
   (h1.mono fun y hy=>by simp[Q,show A.L k a y=0 from hy])
structure Good (A:zAt n M) (k:A.I) (η:ℝ) (z:E n):Prop where
 cL:∀a∈A.N k,ContDiffAt ℝ ∞ (A.L k a) z
 cQ:∀a∈A.N k,ContDiffAt ℝ ∞ (A.Q k a) z
 s1:1≤ A.s' k z
 lq:∀v,η*‖v‖^2≤ levi (A.q k) z v
 q0:A.q k z=0→ ip n z=0
 lL:∀a∈A.N k,∀v,|levi (A.L k a) z v| ≤ η⁻¹*‖v‖^2
 dch:∀i∈A.N k,∀j,‖zAa j (fun y=>(A.ch k i y:ℂ)) z‖≤ η⁻¹
 an:∀i∈A.N k,A.L k i z≠0→ AnalyticAt ℂ (A.τ k i) z
 inv:∀i∈A.N k,A.L k i z≠0→ A.τ i k (A.τ k i z)=z
 comp:∀i∈A.N k,A.L k i z≠0→ ∀a,a∈A.N k∨ a∈A.N i→ A.L i a (A.τ k i z)=A.L k a z∧
  (A.L k a z≠0→ A.τ i a (A.τ k i z)=A.τ k a z)
 det:∀i∈A.N k,A.L k i z≠0→ η≤ |(fderiv ℝ (A.τ k i) z).det|
lemma zLi [T2Space M](k:A.I) :
 ∃η> 0,∀z:E n,‖rp n z‖≤ 2→ ‖ip n z‖≤ η→ A.Good k η z:=by
 classical
 have c0:∀{R:E n→ Prop} {x:E n},(∀ᶠz in 𝓝 x,R z)→ ∃c> (0:ℝ),∀ᶠz in 𝓝 x,R z:=
  fun h=>⟨1,one_pos,h⟩
 have h1:=zBx (A.N k) (P:=fun a _ z=>ContDiffAt ℝ ∞ (A.L k a) z) (by tauto)
  fun a _=>tubeA k (by tauto) fun p hp _=>c0 (zGe hp)
 have h2:=zBx (A.N k) (P:=fun a _ z=>ContDiffAt ℝ ∞ (A.Q k a) z) (by tauto)
  fun a _=>tubeA k (by tauto) fun p hp _=>c0 (zJq hp)
 have h3:=tubeA k (P:=fun _ z=>1≤ A.s' k z) (by tauto) fun p hp h=>c0 (ev_s' hp h)
 have m4:∀a b z,0< a→ a≤ b→ (∀v,b*‖v‖^2≤ levi (A.q k) z v)→
   ∀v,a*‖v‖^2≤ levi (A.q k) z v:=fun a b z _ hab h v=>
  (mul_le_mul_of_nonneg_right hab (sq_nonneg _)).trans (h v)
 have h4:=tubeA k (P:=fun η z=>∀v,η*‖v‖^2≤ levi (A.q k) z v) m4
  fun p hp h=>zMh hp h
 have h5:=tubeA k (P:=fun _ z=>A.q k z=0→ ip n z=0) (by tauto)
  fun p hp h=>c0 (zMi hp h)
 have m6:∀a':A.I,∀a b z,0< a→ a≤ b→ (∀v,|levi (A.L k a') z v| ≤ b⁻¹*‖v‖^2)→
   ∀v,|levi (A.L k a') z v| ≤ a⁻¹*‖v‖^2:=fun a' a b z ha hab h v=>
  (h v).trans (mul_le_mul_of_nonneg_right (inv_anti₀ ha hab) (sq_nonneg _))
 have h6:=zBx (A.N k) (P:=fun a η z=>∀v,|levi (A.L k a) z v| ≤ η⁻¹*‖v‖^2)
  (fun a _=>m6 a) fun a _=>tubeA k (m6 a) fun p hp _=>by
   obtain⟨C,hC,h⟩:=zLs (zDy (a:=a) hp)
   exact⟨C⁻¹,by positivity,by simpa using h⟩
 have m7:∀i:A.I,∀a b z,0< a→ a≤ b→
   (∀j,‖zAa j (fun y=>(A.ch k i y:ℂ)) z‖≤ b⁻¹)→
   ∀j,‖zAa j (fun y=>(A.ch k i y:ℂ)) z‖≤ a⁻¹:=fun i a b z ha hab h j=>
  (h j).trans (inv_anti₀ ha hab)
 have h7:=zBx (A.N k)
  (P:=fun i η z=>∀j,‖zAa j (fun y=>(A.ch k i y:ℂ)) z‖≤ η⁻¹)
  (fun a _=>m7 a) fun i hi=>tubeA k (m7 i) fun p hp h=>by
   have hc:ContDiffAt ℝ ∞ (fun y=>(A.ch k i y:ℂ)) (io n (A.ψ k p)):=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _
     (zFb (fun a _=>zDy hp) hi (ev_s' hp h).self_of_nhds)
   obtain⟨C,hC,h⟩:=zLu hc
   exact⟨C⁻¹,by positivity,by simpa using h⟩
 have h8:=zBx (A.N k) (P:=fun i _ z=>A.L k i z≠0→ AnalyticAt ℂ (A.τ k i) z)
  (by tauto) fun i _=>tubeA k (by tauto) fun p hp _=>
   c0 (zEb hp fun hi _=>(A.τ_an k i p hp hi).eventually_analyticAt)
 have h9:=zBx (A.N k) (P:=fun i _ z=>A.L k i z≠0→ A.τ i k (A.τ k i z)=z)
  (by tauto) fun i _=>tubeA k (by tauto) fun p hp _=>
   c0 (zEb hp fun hi _=>τ_inv hp hi)
 have h10:=zBx (A.N k) (P:=fun i _ z=>A.L k i z≠0→ ∀a,a∈A.N k∨ a∈A.N i→
   A.L i a (A.τ k i z)=A.L k a z∧(A.L k a z≠0→ A.τ i a (A.τ k i z)=A.τ k a z))
  (by tauto) fun i _=>tubeA k (by tauto) fun p hp _=>
   c0 (zEb hp fun hi _=>by
    filter_upwards[(Finset.eventually_all (A.N k)).2 fun a _=>zMf (a:=a) hp hi,
     (Finset.eventually_all (A.N i)).2 fun a _=>zMf (a:=a) hp hi]with z g1 g2 a ha
    exact ha.elim (g1 a) (g2 a))
 have m11:∀i:A.I,∀a b z,0< a→ a≤ b→
   (A.L k i z≠0→ b≤ |(fderiv ℝ (A.τ k i) z).det|)→
   A.L k i z≠0→ a≤ |(fderiv ℝ (A.τ k i) z).det|:=fun i a b z _ hab h h'=>hab.trans (h h')
 have h11:=zBx (A.N k) (P:=fun i η z=>A.L k i z≠0→ η≤ |(fderiv ℝ (A.τ k i) z).det|)
  (fun i _=>m11 i) fun i _=>tubeA k (m11 i) fun p hp _=>by
   by_cases hi:p∈(A.ψ i).source
   ·obtain⟨c,hc,h⟩:=zNh hp hi
    exact⟨c,hc,h.mono fun z hz _=>hz⟩
   ·exact⟨1,one_pos,zEb hp fun h=>absurd h hi⟩
 obtain⟨η1,p1,h1⟩:=h1
 obtain⟨η2,p2,h2⟩:=h2
 obtain⟨η3,p3,h3⟩:=h3
 obtain⟨η4,p4,h4⟩:=h4
 obtain⟨η5,p5,h5⟩:=h5
 obtain⟨η6,p6,h6⟩:=h6
 obtain⟨η7,p7,h7⟩:=h7
 obtain⟨η8,p8,h8⟩:=h8
 obtain⟨η9,p9,h9⟩:=h9
 obtain⟨η10,p10,h10⟩:=h10
 obtain⟨η11,p11,h11⟩:=h11
 obtain⟨η,hη,hle⟩:∃η> 0,η≤ η1∧η≤ η2∧η≤ η3∧η≤ η4∧η≤ η5∧η≤ η6∧η≤ η7∧
   η≤ η8∧η≤ η9∧η≤ η10∧η≤ η11:=
  ⟨min η1 (min η2 (min η3 (min η4 (min η5 (min η6 (min η7 (min η8 (min η9 (min η10 η11))))))))),
   by positivity,by simp only[min_le_iff,le_refl,true_or,or_true,and_self]⟩
 obtain⟨l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11⟩:=hle
 refine⟨η,hη,fun z hz hz'=>⟨h1 z hz (hz'.trans l1),h2 z hz (hz'.trans l2),h3 z hz (hz'.trans l3),
  m4 _ _ z hη l4 (h4 z hz (hz'.trans l4)),h5 z hz (hz'.trans l5),
  fun a ha=>m6 a _ _ z hη l6 (h6 z hz (hz'.trans l6) a ha),
  fun a ha=>m7 a _ _ z hη l7 (h7 z hz (hz'.trans l7) a ha),
  h8 z hz (hz'.trans l8),h9 z hz (hz'.trans l9),h10 z hz (hz'.trans l10),
  fun i hi=>m11 i _ _ z hη l11 (h11 z hz (hz'.trans l11) i hi)⟩⟩
end zAt
end GA
end
section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff InnerProductSpace
namespace GA
open GA.HD
namespace zAt
variable {n:ℕ} {M:Type*} [TopologicalSpace M] {A:zAt n M}
def D (A:zAt n M) (η e:A.I→ ℝ) (k:A.I):Set (E n):=
 {z | ‖rp n z‖< 2∧‖ip n z‖< η k∧A.q k z< ∑a∈A.N k,A.L k a z*e a}
structure Tubes (A:zAt n M) (η e:A.I→ ℝ):Prop where
 ηp:∀k,0< η k
 ep:∀k,0< e k
 good:∀k z,‖rp n z‖≤ 2→ ‖ip n z‖≤ η k→ A.Good k (η k) z
 small:∀k z,‖rp n z‖≤ 2→ ‖ip n z‖≤ η k→ A.q k z≤ ∑a∈A.N k,A.L k a z*e a→
  ‖ip n z‖< η k∧∀i∈A.N k,A.L k i z≠0→ ‖ip n (A.τ k i z)‖< η i
 bar:∀k,∑a∈A.N k,e a≤ η k^2
variable {η e:A.I→ ℝ}
lemma zEg (k:A.I):k∈A.N k:=
 A.hN k k ⟨(A.ψ k).symm 0,⟨0,by simp,rfl⟩,⟨0,by simp,rfl⟩⟩
lemma zKt (k:A.I)(z:E n):0≤ A.q k z:=Finset.sum_nonneg fun _ _=>zKw _ _ _
lemma zLy (T:A.Tubes η e)(k:A.I)(z:E n) :
 ∑a∈A.N k,A.L k a z*e a≤ ∑a∈A.N k,e a:=
 Finset.sum_le_sum fun a _=>mul_le_of_le_one_left (T.ep a).le (zKq _ _ _)
lemma Tubes.goodD (T:A.Tubes η e){k:A.I}{z:E n}(hz:z∈A.D η e k) :
 A.Good k (η k) z:=T.good k z hz.1.le hz.2.1.le
lemma zBd (T:A.Tubes η e)(k:A.I):IsOpen (A.D η e k):=by
 refine isOpen_iff_mem_nhds.2 fun z hz=>?_
 have hg:=T.goodD hz
 have h1:ContinuousAt (A.q k) z:=tendsto_finsetSum _ fun a ha=>(hg.cQ a ha).continuousAt
 have h2:ContinuousAt (fun z=>∑a∈A.N k,A.L k a z*e a) z:=
  tendsto_finsetSum _ fun a ha=>(hg.cL a ha).continuousAt.mul continuousAt_const
 filter_upwards[(rp n).continuous.norm.continuousAt.eventually (gt_mem_nhds hz.1),
  (ip n).continuous.norm.continuousAt.eventually (gt_mem_nhds hz.2.1),h1.eventually_lt h2 hz.2.2]
  with y a b c using⟨a,b,c⟩
lemma zEc (T:A.Tubes η e){k i:A.I}{z:E n}(hz:z∈A.D η e k)(hi:i∈A.N k)
 (hL:A.L k i z≠0){B:Type*} [AddCommMonoid B]{F F':A.I→ B}
 (h0:∀a,A.L k a z=0→ F a=0)(h0':∀a,A.L i a (A.τ k i z)=0→ F' a=0)
 (h:∀a∈A.N k,a∈A.N i→ A.L k a z≠0→ F' a=F a) :
 ∑a∈A.N i,F' a=∑a∈A.N k,F a:=by
 classical
 have hg:=T.goodD hz
 have hc:=hg.comp i hi hL
 have hz3:‖rp n z‖≤ 3:=by linarith[hz.1]
 have ht3:‖rp n (A.τ k i z)‖≤ 3:=by linarith[(L_ne hL).2.2.2]
 have e1:∀a∈A.N i,a ∉ A.N i∩A.N k→ F' a=0:=fun a ha hn=>by
  refine h0' a ?_
  rw[(hc a (Or.inr ha)).1]
  by_contra hh
  exact hn (Finset.mem_inter.2 ⟨ha,zLj hz3 hh⟩)
 have e2:∀a∈A.N k,a ∉ A.N i∩A.N k→ F a=0:=fun a ha hn=>by
  refine h0 a ?_
  by_contra hh
  rw[←(hc a (Or.inl ha)).1]at hh
  exact hn (Finset.mem_inter.2 ⟨zLj ht3 hh,ha⟩)
 rw[←Finset.sum_subset Finset.inter_subset_left e1,←Finset.sum_subset Finset.inter_subset_right e2]
 refine Qd rfl fun a ha=>?_
 obtain⟨ha1,ha2⟩:=Finset.mem_inter.1 ha
 by_cases hh:A.L k a z=0
 ·rw[h0 a hh,h0' a (by rw[(hc a (Or.inr ha1)).1,hh])]
 ·exact h a ha2 ha1 hh
lemma zFh (T:A.Tubes η e){k i:A.I}{z:E n}(hz:z∈A.D η e k)(hi:i∈A.N k)
 (hL:A.L k i z≠0):A.τ k i z∈A.D η e i:=by
 have hg:=T.goodD hz
 have hc:=hg.comp i hi hL
 refine⟨(L_ne hL).2.2.2,(T.small k z hz.1.le hz.2.1.le hz.2.2.le).2 i hi hL,?_⟩
 have h1:A.q i (A.τ k i z)=A.q k z:=by
  refine zEc T hz hi hL (fun a h=>by simp[Q,h]) (fun a h=>by simp[Q,h])
   fun a ha _ h=>?_
  unfold Q; rw[(hc a (Or.inl ha)).1,(hc a (Or.inl ha)).2 h]
 have h2:∑a∈A.N i,A.L i a (A.τ k i z)*e a=∑a∈A.N k,A.L k a z*e a:=
  zEc T hz hi hL (fun a h=>by simp[h]) (fun a h=>by simp[h])
   fun a ha _ h=>by rw[(hc a (Or.inl ha)).1]
 rw[h1,h2]; exact hz.2.2
lemma zHb (T:A.Tubes η e){k:A.I}{x:X n}(hx:‖x‖< 2):io n x∈A.D η e k:=by
 have hg:=T.good k (io n x) (by simpa using hx.le) (by simpa using(T.ηp k).le)
 refine⟨by simpa using hx,by simpa using T.ηp k,?_⟩
 have hxt:x∈(A.ψ k).target:=A.tgt k (by simpa using hx.le.trans (by norm_num))
 have hq:A.q k (io n x)=0:=Finset.sum_eq_zero fun a _=>by
  by_cases h:A.L k a (io n x)=0
  ·simp[Q,h]
  ·obtain⟨-,h2,-,-⟩:=L_ne h
   rw[rp_io]at h2
   have:=A.τ_real k a _ ((A.ψ k).map_target hxt) h2
   rw[(A.ψ k).right_inv hxt]at this
   simp[Q,this]
 rw[hq]
 have hs:0< A.s' k (io n x):=by linarith[hg.s1]
 obtain⟨a,ha,h⟩:=Finset.exists_ne_zero_of_sum_ne_zero hs.ne'
 exact Finset.sum_pos' (fun a _=>mul_nonneg (zJi _ _ _) (T.ep a).le)
  ⟨a,ha,mul_pos (by linarith[L'_ne h]) (T.ep a)⟩
def Adm (A:zAt n M) (θ:A.I→ E n→ ℂ):Prop:=
 (∀k x,‖x‖< 2→ AnalyticAt ℂ (θ k) (io n x))∧
 ∀k i p,p∈(A.ψ k).source→ p∈(A.ψ i).source→ ‖A.ψ k p‖< 2→ ‖A.ψ i p‖< 2→
  θ i (io n (A.ψ i p))=θ k (io n (A.ψ k p))
end zAt
end GA
end
section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff InnerProductSpace
namespace GA
open GA.HD
lemma zHp {n:ℕ}{Ω:Set (E n)}(hΩ:IsOpen Ω){σ:E n→ ℝ}
 (hσ:ContDiffOn ℝ 2 σ Ω){z:E n}(hz:z∈Ω)(h0:σ z< 0)(v:E n)
 (hL:0≤ levi σ z v):0≤ levi (fun y=>-(σ y)⁻¹) z v:=by
 have h1:deriv (fun t:ℝ=>-t⁻¹)=fun t=>(t^2)⁻¹:=by
  funext t; simp
 have h2:deriv (deriv fun t:ℝ=>-t⁻¹) (σ z)= -(2*σ z)/((σ z)^2)^2:=by
  rw[h1]
  have h:HasDerivAt (fun t:ℝ=>(t^2)⁻¹) _ (σ z):=
   (hasDerivAt_pow 2 (σ z)).inv (pow_ne_zero 2 h0.ne)
  rw[h.deriv]; simp
 have hc:ContDiffAt ℝ 2 (fun t:ℝ=>-t⁻¹) (σ z):=(contDiffAt_inv ℝ h0.ne).neg
 have h:=S3.zFp hΩ hσ hz hc v
 rw[h1]at h2
 rw[h1,h2]at h
 change 0≤ levi ((fun t:ℝ=>-t⁻¹)∘ σ) z v
 rw[h]
 have h3:0≤ -(2*σ z)/((σ z)^2)^2:=div_nonneg (by linarith) (by positivity)
 positivity
lemma zNf {n:ℕ}(z v:E n):0≤ levi (fun y=>‖rp n y‖^2-4) z v:=by
 have h1:∀y w:E n,fderiv ℝ (fun y=>‖rp n y‖^2-4) y w=2*⟪rp n y,rp n w⟫_ℝ:=by
  intro y w
  have h:HasFDerivAt (fun y=>‖rp n y‖^2-4) _ y:=((rp n).hasFDerivAt.norm_sq).sub_const 4
  rw[h.fderiv]; simp
 have h2:∀w:E n,fderiv ℝ (fun y=>fderiv ℝ (fun y=>‖rp n y‖^2-4) y w) z w=
   2*‖rp n w‖^2:=by
  intro w
  simp only[h1]
  have h:HasFDerivAt (fun y=>2*⟪rp n y,rp n w⟫_ℝ) _ z:=
   ((rp n).hasFDerivAt.inner ℝ (hasFDerivAt_const (rp n w) z)).const_mul 2
  rw[h.fderiv]; simp[fderivInnerCLM_apply]
 unfold levi
 rw[h2,h2]; positivity
lemma zEn {n:ℕ}(r:ℝ):IsCompact {z:E n | ‖rp n z‖≤ 2∧‖ip n z‖≤ r}:=by
 refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
 ·exact(isClosed_le (rp n).continuous.norm continuous_const).inter
   (isClosed_le (ip n).continuous.norm continuous_const)
 ·refine(isBounded_closedBall (x:=(0:E n)) (r:=2+|r|)).subset fun z hz=>?_
  rw[mem_closedBall_zero_iff]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw[←zDr]
  nlinarith[hz.1,hz.2,le_abs_self r,norm_nonneg (rp n z),norm_nonneg (ip n z),abs_nonneg r]
namespace zAt
variable {n:ℕ} {M:Type*} [TopologicalSpace M] {A:zAt n M} {η e:A.I→ ℝ}
noncomputable def sg (A:zAt n M) (e:A.I→ ℝ) (k:A.I) (z:E n):ℝ:=
 A.q k z+∑a∈A.N k,-e a*A.L k a z
lemma sg_eq (k:A.I)(z:E n):A.sg e k z=A.q k z-∑a∈A.N k,A.L k a z*e a:=by
 unfold sg
 rw[sub_eq_add_neg,←Finset.sum_neg_distrib]
 congr 1; exact Qd rfl fun a _=>by ring
lemma Good.zEz {k:A.I}{r:ℝ}{z:E n}(hg:A.Good k r z) :
 ContDiffAt ℝ ∞ (A.sg e k) z:=
 (ContDiffAt.sum fun a ha=>hg.cQ a ha).add
  (ContDiffAt.sum fun a ha=>contDiffAt_const.mul (hg.cL a ha))
lemma zNe (T:A.Tubes η e){k:A.I}{z:E n}(hz:z∈A.D η e k)(v:E n) :
 0≤ levi (A.sg e k) z v:=by
 have hg:=T.goodD hz
 have hL:∀a∈A.N k,ContDiffAt ℝ ∞ (fun y=>-e a*A.L k a y) z:=fun a ha=>
  contDiffAt_const.mul (hg.cL a ha)
 have h1:levi (A.sg e k) z v=levi (A.q k) z v+∑a∈A.N k,levi (fun y=>-e a*A.L k a y) z v:=by
  rw[←zJd _ hL]
  exact zGm (ContDiffAt.sum fun a ha=>hg.cQ a ha) (ContDiffAt.sum hL) v
 have h2:∀a∈A.N k,levi (fun y=>-e a*A.L k a y) z v= -e a*levi (A.L k a) z v:=fun a ha=>
  S3.zEk (zBd T k) _ (fun y hy=>
   (((T.goodD hy).cL a ha).of_le S12.zAx).contDiffWithinAt) hz v
 rw[h1,Qd rfl h2]
 have h3:∑a∈A.N k,-e a*((η k)⁻¹*‖v‖^2)≤ ∑a∈A.N k,-e a*levi (A.L k a) z v:=
  Finset.sum_le_sum fun a ha=>by
   nlinarith[(abs_le.1 (hg.lL a ha v)).2,T.ep a]
 rw[←Finset.sum_mul,Finset.sum_neg_distrib]at h3
 have h4:=hg.lq v
 have hη:=T.ηp k
 have h5:(∑a∈A.N k,e a)*((η k)⁻¹*‖v‖^2)≤ η k^2*((η k)⁻¹*‖v‖^2):=
  mul_le_mul_of_nonneg_right (T.bar k) (by positivity)
 have h6:η k^2*((η k)⁻¹*‖v‖^2)=η k*‖v‖^2:=by field_simp
 linarith
lemma zHy (T:A.Tubes η e)(k:A.I):∃Φ:E n→ ℝ,
 ContDiffOn ℝ ∞ Φ (A.D η e k)∧(∀z∈A.D η e k,∀v,0≤ levi Φ z v)∧
 ∀m:ℝ,IsCompact {z∈A.D η e k | Φ z≤ m}:=by
 have hD:=zBd T k
 have s0:∀z∈A.D η e k,A.sg e k z< 0:=fun z hz=>by rw[sg_eq]; linarith[hz.2.2]
 have r0:∀z∈A.D η e k,‖rp n z‖^2-4< 0:=fun z hz=>by
  nlinarith[hz.1,norm_nonneg (rp n z)]
 have rc:∀z:E n,ContDiffAt ℝ ∞ (fun y=>‖rp n y‖^2-4) z:=fun z=>
  ((rp n).contDiff.contDiffAt.norm_sq ℝ).sub contDiffAt_const
 have cs:∀z∈A.D η e k,ContDiffAt ℝ ∞ (fun y=>-(A.sg e k y)⁻¹) z:=fun z hz=>
  ((T.goodD hz).zEz.inv (s0 z hz).ne).neg
 have cr:∀z∈A.D η e k,ContDiffAt ℝ ∞ (fun y=>-(‖rp n y‖^2-4)⁻¹) z:=fun z hz=>
  ((rc z).inv (r0 z hz).ne).neg
 refine⟨fun z=>-(A.sg e k z)⁻¹+ -(‖rp n z‖^2-4)⁻¹,
  fun z hz=>((cs z hz).add (cr z hz)).contDiffWithinAt,fun z hz v=>?_,fun m=>?_⟩
 ·rw[zGm (cs z hz) (cr z hz)]
  refine add_nonneg (zHp hD (fun y hy=>
    ((T.goodD hy).zEz.of_le S12.zAx).contDiffWithinAt) hz (s0 z hz) v
    (zNe T hz v))
   (zHp hD (fun y _=>((rc y).of_le S12.zAx).contDiffWithinAt) hz (r0 z hz) v
    (zNf z v))
 ·set m':=max m 1
  have hm':0< m':=lt_of_lt_of_le one_pos (le_max_right _ _)
  set S:={z∈A.D η e k | -(A.sg e k z)⁻¹+ -(‖rp n z‖^2-4)⁻¹≤ m}
  have key:∀a b:ℝ,a< 0→ b< 0→ -a⁻¹+ -b⁻¹≤ m→ a≤ -m'⁻¹:=fun a b ha hb h=>by
   have h1:0< -b⁻¹:=by have:=inv_lt_zero.2 hb; linarith
   have h2:(-a)⁻¹≤ m':=by rw[inv_neg]; linarith[le_max_left m 1]
   have:=inv_le_of_inv_le₀ (by linarith) h2
   linarith
  have hSK:S⊆ {z:E n | ‖rp n z‖≤ 2∧‖ip n z‖≤ η k}:=fun z hz=>⟨hz.1.1.le,hz.1.2.1.le⟩
  refine(zEn (η k)).of_isClosed_subset (isClosed_of_closure_subset fun z hz=>?_) hSK
  have hzK:=closure_minimal hSK (zEn (η k)).isClosed hz
  have hg:=T.good k z hzK.1 hzK.2
  have c1:ContinuousAt (A.sg e k) z:=hg.zEz.continuousAt
  have c2:ContinuousAt (fun y=>‖rp n y‖^2-4) z:=(rc z).continuousAt
  have l1:A.sg e k z≤ -m'⁻¹:=c1.continuousWithinAt.closure_le hz continuousWithinAt_const
   fun y hy=>key _ _ (s0 y hy.1) (r0 y hy.1) hy.2
  have l2:‖rp n z‖^2-4≤ -m'⁻¹:=c2.continuousWithinAt.closure_le hz continuousWithinAt_const
   fun y hy=>key _ _ (r0 y hy.1) (s0 y hy.1) (by linarith[hy.2])
  have hp:0< m'⁻¹:=inv_pos.2 hm'
  have n1:A.sg e k z< 0:=by linarith
  have n2:‖rp n z‖^2-4< 0:=by linarith
  have hq:A.q k z< ∑a∈A.N k,A.L k a z*e a:=by rw[sg_eq]at n1; linarith
  refine⟨⟨by nlinarith[norm_nonneg (rp n z)],(T.small k z hzK.1 hzK.2 hq.le).1,hq⟩,?_⟩
  exact((c1.inv₀ n1.ne).neg.add (c2.inv₀ n2.ne).neg).continuousWithinAt.closure_le hz
   continuousWithinAt_const fun y hy=>hy.2
lemma zKu [T2Space M](A:zAt n M)(δ:(A.I→ ℝ)→ A.I→ ℝ)
 (hδ:∀η:A.I→ ℝ,(∀k,0< η k)→ ∀k,0< δ η k) :
 ∃η e,A.Tubes η e∧∀k,∑a∈A.N k,e a≤ δ η k:=by
 choose η hη hgood using zLi (A:=A)
 have h2:∀k,∃ζ> 0,∀z:E n,‖rp n z‖≤ 2→ ‖ip n z‖≤ ζ→ ∀i∈A.N k,
   A.L k i z≠0→ ‖ip n (A.τ k i z)‖< η i:=fun k=>
  zBx (A.N k) (P:=fun i _ z=>A.L k i z≠0→ ‖ip n (A.τ k i z)‖< η i)
   (by tauto) fun i _=>tubeA k (by tauto) fun p hp _=>⟨1,one_pos,zEb hp fun hi _=>by
    have h:Tendsto (fun z=>‖ip n (A.τ k i z)‖) (𝓝 (io n (A.ψ k p))) (𝓝 ‖ip n (io n (A.ψ i p))‖):=
     (((ip n).continuous.tendsto _).comp (zDu hp hi)).norm
    rw[ip_io,norm_zero]at h
    exact h.eventually (gt_mem_nhds (hη i))⟩
 choose ζ hζ hsm using h2
 have h3:∀k,∃m> 0,∀z:E n,‖rp n z‖≤ 2→ ‖ip n z‖≤ η k→ A.q k z< m→
   ‖ip n z‖< min (ζ k) (η k):=by
  intro k
  have hC:IsCompact ({z:E n | ‖rp n z‖≤ 2∧‖ip n z‖≤ η k}∩ {z | min (ζ k) (η k)≤ ‖ip n z‖}):=
   (zEn _).inter_right (isClosed_le continuous_const (ip n).continuous.norm)
  rcases Set.eq_empty_or_nonempty ({z:E n | ‖rp n z‖≤ 2∧‖ip n z‖≤ η k}∩
   {z | min (ζ k) (η k)≤ ‖ip n z‖}) with h0 | h0
  ·refine⟨1,one_pos,fun z hz hz' _=>not_le.1 fun h=>?_⟩
   exact(h0 ▸ (⟨⟨hz,hz'⟩,h⟩:z∈{z:E n | ‖rp n z‖≤ 2∧‖ip n z‖≤ η k}∩
    {z | min (ζ k) (η k)≤ ‖ip n z‖}):z∈(∅:Set (E n)))
  ·obtain⟨y,hy,hmin⟩:=hC.exists_isMinOn h0 (f:=A.q k) fun z hz=>by
    have hc:ContinuousAt (A.q k) z:=tendsto_finsetSum _ fun a ha=>
     ((hgood k z hz.1.1 hz.1.2).cQ a ha).continuousAt
    exact hc.continuousWithinAt
   have hpos:0< A.q k y:=(zKt k y).lt_of_ne' fun h=>by
    have h1:=(hgood k y hy.1.1 hy.1.2).q0 h
    have h2:min (ζ k) (η k)≤ ‖ip n y‖:=hy.2
    rw[h1,norm_zero]at h2
    exact absurd (lt_min (hζ k) (hη k)) (not_lt.2 h2)
   exact⟨_,hpos,fun z hz hz' hq=>not_le.1 fun h=>not_le.2 hq (hmin ⟨⟨hz,hz'⟩,h⟩)⟩
 choose m hm hmz using h3
 let ε:A.I→ ℝ:=fun k=>min (m k/2) (min (η k^2) (δ η k))
 have hε:∀k,0< ε k:=fun k=>
  lt_min (half_pos (hm k)) (lt_min (pow_pos (hη k) 2) (hδ η hη k))
 have hcard:∀k,0< ((A.N k).card:ℝ):=fun k=>by
  exact_mod_cast Finset.card_pos.2 ⟨k,zEg k⟩
 let e:A.I→ ℝ:=fun a=>(A.N a).inf' ⟨a,zEg a⟩ fun k=>ε k/(A.N k).card
 have he:∀a,0< e a:=fun a=>
  (Finset.lt_inf'_iff _).2 fun k _=>div_pos (hε k) (hcard k)
 have hsum:∀k,∑a∈A.N k,e a≤ ε k:=fun k=>
  calc ∑a∈A.N k,e a≤ ∑_a∈A.N k,ε k/(A.N k).card:=
     Finset.sum_le_sum fun a ha=>Finset.inf'_le _ (A.hN' k a ha)
   _=ε k:=by
     rw[Finset.sum_const,nsmul_eq_mul]; field_simp [(hcard k).ne']
 refine⟨η,e,⟨hη,he,hgood,fun k z hz hz' hq=>?_,fun k=>(hsum k).trans
  ((min_le_right _ _).trans (min_le_left _ _))⟩,fun k=>(hsum k).trans
  ((min_le_right _ _).trans (min_le_right _ _))⟩
 have h4:∑a∈A.N k,A.L k a z*e a≤ ∑a∈A.N k,e a:=
  Finset.sum_le_sum fun a _=>mul_le_of_le_one_left (he a).le (zKq _ _ _)
 have h5:A.q k z< m k:=by
  linarith[hsum k,min_le_left (m k/2) (min (η k^2) (δ η k)),hm k,
   show ε k=min (m k/2) (min (η k^2) (δ η k)) from rfl]
 have h6:=hmz k z hz hz' h5
 exact⟨h6.trans_le (min_le_right _ _),hsm k z hz (h6.le.trans (min_le_left _ _))⟩
end zAt
end GA
end
section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal
namespace GA
open GA.HD
lemma zMy {n:ℕ}{c:ℂ}(hc:‖c‖=1):MeasurePreserving (fun z:E n=>c•z) volume volume:=by
 let e:E n ≃ₗᵢ[ℝ] E n:=
  { LinearEquiv.smulOfNeZero ℂ (E n) c (by rintro rfl; simp at hc) |>.restrictScalars ℝ with
   norm_map':=fun z=>by
    change ‖c•z‖=‖z‖
    rw[norm_smul,hc,one_mul] }
 exact e.measurePreserving
lemma zJj {n:ℕ}{h:(E n)→ ℂ}{r:ℝ}
 (hh:DifferentiableOn ℂ h (ball 0 r)){W:(E n)→ ℝ≥0∞}(hW:Measurable W)
 (hWi:∀(c:ℂ) z,‖c‖=1→ W (c•z)=W z) :
 ∫⁻z in ball (0:E n) r,‖fderiv ℂ h 0 z‖ₑ^2*W z≤
 ∫⁻z in ball (0:E n) r,‖h z‖ₑ^2*W z:=by
  classical
  set B:=ball (0:E n) r with hB
  have hBm:MeasurableSet B:=measurableSet_ball
  let H:(E n)→ ℂ:=B.piecewise h 0
  have hH:Measurable H:=hh.continuousOn.measurable_piecewise continuousOn_const hBm
  let e:ℝ→ ℂ:=fun t=>Complex.exp (t*Qg)
  have he:Continuous e:=by fun_prop
  have hen:∀t,‖e t‖=1:=fun t=>Complex.norm_exp_ofReal_mul_I t
  have hBi:∀(c:ℂ) z,‖c‖=1→ (c•z∈B↔ z∈B):=fun c z hc=>by
    simp[hB,norm_smul,hc]
  let ν:Measure ℝ:=volume.restrict (Set.Ioc 0 (2*Real.pi))
  have hν:ν Set.univ=Qe (2*Real.pi):=by simp[ν]
  have hp0:Qe (2*Real.pi)≠0:=by simp[Real.pi_pos]
  have hpt:∀z∈B,Qe (2*Real.pi)*‖fderiv ℂ h 0 z‖ₑ^2≤
      ∫⁻t,‖H (e t•z)‖ₑ^2 ∂ν:=by
    intro z hz
    have h1:Qe (2*Real.pi)*‖fderiv ℂ h 0 z‖ₑ≤ ∫⁻t,‖H (e t•z)‖ₑ ∂ν:=by
      have h2:=zLg hh hz
      rw[intervalIntegral.integral_of_le (by positivity)]at h2
      have h3:=enorm_integral_le_lintegral_enorm (μ:=ν)
        (fun t:ℝ=>h (Complex.exp (t*Qg)•z)*Complex.exp (-(t*Qg)))
      rw[h2]at h3
      have h4:‖(2*Real.pi*fderiv ℂ h 0 z:ℂ)‖ₑ=
          Qe (2*Real.pi)*‖fderiv ℂ h 0 z‖ₑ:=by
        rw[show (2*Real.pi*fderiv ℂ h 0 z:ℂ)=((2*Real.pi:ℝ):ℂ)*fderiv ℂ h 0 z by
          push_cast; ring,enorm_mul,←ofReal_norm ((2*Real.pi:ℝ):ℂ),
          Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      rw[h4]at h3
      refine h3.trans (le_of_eq (lintegral_congr fun t=>?_))
      have h5:‖Complex.exp (-(t*Qg))‖ₑ=1:=by
        rw[←ofReal_norm,show (-(t*Qg):ℂ)=((-t:ℝ):ℂ)*Qg by
          push_cast; ring,Complex.norm_exp_ofReal_mul_I]; simp
      rw[enorm_mul,h5,mul_one]
      simp[H,Set.piecewise,(hBi (e t) z (hen t)).2 hz,e]
    have h6:(∫⁻t,‖H (e t•z)‖ₑ ∂ν)^2≤
        Qe (2*Real.pi)*∫⁻t,‖H (e t•z)‖ₑ^2 ∂ν:=by
      have hm:Measurable fun t=>‖H (e t•z)‖ₑ:=
        (hH.comp (by fun_prop:Measurable fun t=>e t•z)).enorm
      have h7:=ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
        (f:=fun _=>1) (g:=fun t=>‖H (e t•z)‖ₑ) aemeasurable_const hm.aemeasurable
      simp only[Pi.mul_apply,one_mul,ENNReal.one_rpow,lintegral_const,hν]at h7
      calc _≤ _:=pow_le_pow_left' h7 2
        _=_:=by
          rw[mul_pow,←ENNReal.rpow_natCast,←ENNReal.rpow_natCast,←ENNReal.rpow_mul,
            ←ENNReal.rpow_mul]
          norm_num
    have h8:=(pow_le_pow_left' h1 2).trans h6
    rw[mul_pow,sq (Qe _),mul_assoc]at h8
    exact(ENNReal.mul_le_mul_iff_right hp0 ENNReal.ofReal_ne_top).1 h8
  have hrot:∀t,∫⁻z in B,‖H (e t•z)‖ₑ^2*W z=∫⁻z in B,‖h z‖ₑ^2*W z:=by
    intro t
    have hmp:MeasurePreserving (fun z:E n=>e t•z) volume volume:=by
      exact zMy (hen t)
    have h1:∫⁻z in B,‖H (e t•z)‖ₑ^2*W z=
        ∫⁻z,B.indicator (fun z=>‖H z‖ₑ^2*W z) (e t•z):=by
      rw[←lintegral_indicator hBm]
      refine lintegral_congr fun z=>?_
      by_cases hz:z∈B
      · simp[hz,(hBi (e t) z (hen t)).2 hz,hWi _ z (hen t)]
      · simp[hz,mt (hBi (e t) z (hen t)).1 hz]
    have hm:Measurable (B.indicator fun z=>‖H z‖ₑ^2*W z):=
      ((hH.enorm.pow_const 2).mul hW).indicator hBm
    rw[h1,hmp.lintegral_comp hm,lintegral_indicator hBm]
    refine setLIntegral_congr_fun hBm fun z hz=>?_
    simp[H,Set.piecewise,hz]
  have hfin:Qe (2*Real.pi)*∫⁻z in B,‖fderiv ℂ h 0 z‖ₑ^2*W z≤
      Qe (2*Real.pi)*∫⁻z in B,‖h z‖ₑ^2*W z:=by
    calc _=∫⁻z in B,Qe (2*Real.pi)*(‖fderiv ℂ h 0 z‖ₑ^2*W z):=by
          rw[lintegral_const_mul]
          exact((fderiv ℂ h 0).continuous.measurable.enorm.pow_const 2).mul hW
      _≤ ∫⁻z in B,∫⁻t,‖H (e t•z)‖ₑ^2*W z ∂ν:=by
          refine setLIntegral_mono' hBm fun z hz=>?_
          have hm:Measurable fun t=>‖H (e t•z)‖ₑ^2:=
            (hH.comp (by fun_prop:Measurable fun t=>e t•z)).enorm.pow_const 2
          rw[lintegral_mul_const _ hm,←mul_assoc]
          gcongr
          exact hpt z hz
      _=∫⁻t,(∫⁻z in B,‖H (e t•z)‖ₑ^2*W z) ∂ν:=by
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          have:Measurable fun p:(E n)× ℝ=>e p.2•p.1:=by fun_prop
          exact((hH.comp this).enorm.pow_const 2).mul (hW.comp measurable_fst)
      _=_:=by simp_rw[hrot]; rw[lintegral_const,hν,mul_comm]
  exact(ENNReal.mul_le_mul_iff_right hp0 ENNReal.ofReal_ne_top).1 hfin
lemma zKm {n:ℕ}(T:(E n)→L[ℂ] ℂ){s r:ℝ}(hs:0< s)(hr:0< r)
 (hsr:Real.sqrt s≤ r) :
 Qe (s⁻¹)*∫⁻z in ball (0:E n) 1,‖T z‖ₑ^2*Qe ((2:ℝ)⁻¹^(n+2))
 ≤ ∫⁻z in ball (0:E n) r,‖T z‖ₑ^2*Qe ((‖z‖^2+s)⁻¹^(n+2)):=by
 have hq:0< Real.sqrt s:=Real.sqrt_pos.2 hs
 have hq2:Real.sqrt s^2=s:=Real.sq_sqrt hs.le
 let g:(E n)→ ℝ≥0∞:=(ball (0:E n) (Real.sqrt s)).indicator fun z=>
  ‖T z‖ₑ^2*Qe ((‖z‖^2+s)⁻¹^(n+2))
 have hgm:Measurable g:=by
  refine Measurable.indicator ?_ measurableSet_ball
  exact(T.continuous.measurable.enorm.pow_const 2).mul (by fun_prop)
 have hfr:Module.finrank ℝ (E n)=2*n:=by
  rw[finrank_real_of_complex,finrank_euclideanSpace_fin]
 have hmap:∫⁻w,g (Real.sqrt s•w)=Qe ((s^n)⁻¹)*∫⁻z,g z:=by
  rw[←lintegral_map hgm (measurable_const_smul _),
   Measure.map_addHaar_smul volume hq.ne',lintegral_smul_measure,hfr,pow_mul,hq2,
   abs_of_pos (by positivity),smul_eq_mul]
 have hlow:Qe (s*(2*s)⁻¹^(n+2))*∫⁻z in ball (0:E n) 1,‖T z‖ₑ^2≤
   ∫⁻w,g (Real.sqrt s•w):=by
  rw[←lintegral_indicator measurableSet_ball,←lintegral_const_mul _
   ((T.continuous.measurable.enorm.pow_const 2).indicator measurableSet_ball)]
  refine lintegral_mono fun w=>?_
  by_cases hw:w∈ball (0:E n) 1
  ·have hw1:‖w‖< 1:=by simpa using hw
   have hn:‖Real.sqrt s•w‖=Real.sqrt s*‖w‖:=by
    rw[norm_smul,Real.norm_of_nonneg hq.le]
   have hmem:Real.sqrt s•w∈ball (0:E n) (Real.sqrt s):=by
    rw[mem_ball_zero_iff,hn]; nlinarith
   have hT:‖T (Real.sqrt s•w)‖ₑ^2=Qe s*‖T w‖ₑ^2:=by
    rw[T.map_smul_of_tower,enorm_smul,mul_pow,←ofReal_norm (Real.sqrt s),
     Real.norm_of_nonneg hq.le,←ENNReal.ofReal_pow hq.le,hq2]
   simp only[g,Set.indicator_of_mem hw,Set.indicator_of_mem hmem]
   rw[hT,ENNReal.ofReal_mul hs.le,mul_assoc,mul_assoc,mul_comm (Qe (_^_))]
   gcongr
   rw[hn,mul_pow,hq2]
   have:‖w‖^2≤ 1:=pow_le_one₀ (norm_nonneg _) hw1.le
   nlinarith
  ·simp[Set.indicator_of_notMem hw]
 have hsub:∫⁻z,g z≤ ∫⁻z in ball (0:E n) r,
   ‖T z‖ₑ^2*Qe ((‖z‖^2+s)⁻¹^(n+2)):=by
  rw[lintegral_indicator measurableSet_ball]
  exact lintegral_mono_set (ball_subset_ball hsr)
 refine le_trans ?_ hsub
 rw[hmap]at hlow
 have hmul:=mul_le_mul_right hlow (Qe (s^n))
 rw[←mul_assoc,←mul_assoc,←ENNReal.ofReal_mul (by positivity),
  ←ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one,
  one_mul]at hmul
 refine le_trans (le_of_eq ?_) hmul
 rw[lintegral_mul_const _ (T.continuous.measurable.enorm.pow_const 2),mul_comm (∫⁻_ in _,_),
  ←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
 congr 2
 rw[mul_inv,mul_pow,pow_add s⁻¹]
 field_simp
 rw[←mul_pow,mul_one_div_cancel hs.ne',one_pow]
lemma zLz {n:ℕ}(T:E n→L[ℂ] ℂ) :
 volume (ball (0:E n) (1/4))*Qe (‖T‖^2/64)≤ ∫⁻z in ball (0:E n) 1,‖T z‖ₑ^2:=by
  rcases eq_or_ne ‖T‖ 0 with h0 | h0
  · simp[h0]
  have hT:0< ‖T‖:=lt_of_le_of_ne (norm_nonneg _) h0.symm
  obtain⟨u,hu,hTu⟩:=T.exists_lt_apply_of_lt_opNorm (show 3/4*‖T‖< ‖T‖ by linarith)
  have hn:‖(1/2:ℂ)•u‖=1/2*‖u‖:=by rw[norm_smul]; norm_num
  have hTn:‖T ((1/2:ℂ)•u)‖=1/2*‖T u‖:=by rw[map_smul,norm_smul]; norm_num
  have hsub:ball ((1/2:ℂ)•u) (1/4)⊆ball (0:E n) 1:=by
    intro z hz
    rw[mem_ball_iff_norm]at hz
    rw[mem_ball_zero_iff]
    have:=norm_le_norm_add_norm_sub' z ((1/2:ℂ)•u)
    linarith
  calc _=∫⁻_ in ball ((1/2:ℂ)•u) (1/4),Qe (‖T‖^2/64):=by
        rw[setLIntegral_const,Measure.addHaar_ball_center volume ((1/2:ℂ)•u),mul_comm]
    _≤ ∫⁻z in ball ((1/2:ℂ)•u) (1/4),‖T z‖ₑ^2:=by
        refine setLIntegral_mono' measurableSet_ball fun z hz=>?_
        rw[mem_ball_iff_norm]at hz
        have h1:=T.le_opNorm (z-(1/2:ℂ)•u)
        rw[map_sub]at h1
        have h2:=norm_le_norm_add_norm_sub (T z) (T ((1/2:ℂ)•u))
        have h3:‖T‖*‖z-(1/2:ℂ)•u‖≤ ‖T‖*(1/4):=by gcongr
        have h4:‖T‖/8≤ ‖T z‖:=by linarith
        rw[←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖T‖^2/64=(‖T‖/8)^2:=by ring
          _≤ _:=pow_le_pow_left₀ (by positivity) h4 2
    _≤ _:=lintegral_mono_set hsub
lemma zLd {n:ℕ}{ρ:ℝ}(hρ:0< ρ):∃C> 0,∀s,0< s→ s≤ ρ^2→ ∀h:E n→ ℂ,
 DifferentiableOn ℂ h (ball 0 ρ)→ ∀B:ℝ,0≤ B→
 ∫⁻z in ball (0:E n) ρ,‖h z‖ₑ^2*Qe (Qa (-wlog n s z))≤
 Qe (B*s^(n+2))→ ‖fderiv ℂ h 0‖^2≤ C*B*s:=by
 set V:=volume (ball (0:E n) (1/4)) with hV
 have hVt:V≠ ⊤:=measure_ball_lt_top.ne
 have hv:0< V.toReal:=ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' hVt
 refine⟨64*2^(n+2)/V.toReal,by positivity,fun s hs hsρ h hh B hB hle=>?_⟩
 set T:=fderiv ℂ h 0
 have hsp:0< s^(n+2):=by positivity
 have h1:=(zJj hh (W:=fun z=>Qe (Qa (-wlog n s z)))
  ((Real.continuous_exp.comp (zHh hs).continuous.neg).measurable.ennreal_ofReal)
  (fun c z hc=>by simp[wlog,norm_smul,hc])).trans hle
 have h2:∫⁻z in ball (0:E n) ρ,‖T z‖ₑ^2*Qe (Qa (-wlog n s z))=
   Qe (s^(n+2))*∫⁻z in ball (0:E n) ρ,
    ‖T z‖ₑ^2*Qe ((‖z‖^2+s)⁻¹^(n+2)):=by
  rw[←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z=>?_
  rw[zHv hs,div_eq_mul_inv,mul_pow,ENNReal.ofReal_mul hsp.le]
  ring
 rw[h2,mul_comm B,ENNReal.ofReal_mul hsp.le,
  ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hsp).ne' ENNReal.ofReal_ne_top]at h1
 have h3:=(zKm T hs hρ (Real.sqrt_le_iff.2 ⟨hρ.le,hsρ⟩)).trans h1
 rw[lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]at h3
 have h4:Qe s⁻¹*((V*Qe (‖T‖^2/64))*
   Qe ((2:ℝ)⁻¹^(n+2)))≤ Qe B:=by
  refine le_trans ?_ h3
  gcongr
  exact zLz T
 rw[←ENNReal.ofReal_toReal hVt,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
  ←ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_ofReal_iff hB,inv_pow]at h4
 have h5:s⁻¹*(V.toReal*(‖T‖^2/64)*(2^(n+2))⁻¹)=‖T‖^2/(64*2^(n+2)/V.toReal*s):=by
  field_simp
 rw[h5,div_le_iff₀ (by positivity)]at h4
 linarith
end GA
end
section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff InnerProductSpace ENNReal
namespace GA
open GA.HD
lemma zKr {n:ℕ}{f:E n→ ℂ}{z:E n}(hf:Qc ℂ f z)(j:Fin n) :
 zAa j f z=0:=by
 have h:=(hf.hasFDerivAt.restrictScalars ℝ).fderiv
 unfold zAa
 have e:(EuclideanSpace.single j Qg:E n)=Qg•EuclideanSpace.single j 1:=by
  ext i; by_cases hi:i=j<;> simp[hi]
 rw[h,e]
 simp only[ContinuousLinearMap.coe_restrictScalars',map_smul,smul_eq_mul,←mul_assoc,Complex.I_mul_I]
 ring
lemma zJr {n:ℕ}{f g:E n→ ℂ}{z:E n}(h:f=ᶠ[𝓝 z] g)(j:Fin n) :
 zAa j f z=zAa j g z:=by
 have h1:fderiv ℝ f z=fderiv ℝ g z:=h.fderiv_eq
 unfold zAa; rw[h1]
lemma zMu {ι:Type*}{n:ℕ}(s:Finset ι){f:ι→ E n→ ℂ}{z:E n}
 (hf:∀i∈s,Qc ℝ (f i) z)(j:Fin n) :
 zAa j (fun y=>∑i∈s,f i y) z=∑i∈s,zAa j (f i) z:=by
 unfold zAa
 rw[fderiv_fun_sum hf]
 simp only[ContinuousLinearMap.sum_apply,Finset.mul_sum,←Finset.sum_add_distrib,Finset.sum_div]
namespace zAt
variable {n:ℕ} {M:Type*} [TopologicalSpace M] {A:zAt n M} {η e:A.I→ ℝ}
def Hol (A:zAt n M) (η e:A.I→ ℝ) (k:A.I):Set (E n→ ℂ):={f | DifferentiableOn ℂ f (A.D η e k)}
def S (A:zAt n M) (η e:A.I→ ℝ) (k i:A.I):Set (E n):=
 {z | z∈A.D η e k∧i∈A.N k∧A.L k i z≠0}
open Classical in
noncomputable def cx (A:zAt n M) (η e:A.I→ ℝ) (k i:A.I) (z:E n):ℝ:=
 if z∈A.D η e k∧i∈A.N k then A.ch k i z else 0
lemma zKb {k a:A.I}{z:E n}(h:A.L k a z=0):A.L' k a z=0:=by
 by_contra hh; linarith[L'_ne hh]
lemma zEi (T:A.Tubes η e)(k i:A.I):IsOpen (A.S η e k i):=by
 refine isOpen_iff_mem_nhds.2 fun z hz=>?_
 filter_upwards[(zBd T k).mem_nhds hz.1,
  ((T.goodD hz.1).cL i hz.2.1).continuousAt.eventually_ne hz.2.2]with y h1 h2 using⟨h1,hz.2.1,h2⟩
lemma zMj (T:A.Tubes η e){k:A.I}{z:E n}(hz:z∈A.D η e k):0< A.s' k z:=by
 linarith[(T.goodD hz).s1]
lemma cx_ne {k i:A.I}{z:E n}(h:A.cx η e k i z≠0):z∈A.S η e k i:=by
 unfold cx at h
 split_ifs at h with h1
 ·refine⟨h1.1,h1.2,fun h0=>h ?_⟩
  unfold ch; rw[zKb h0,zero_div]
 ·exact absurd rfl h
lemma zMg (T:A.Tubes η e)(k i:A.I)(z:E n):|A.cx η e k i z| ≤ 1:=by
 unfold cx
 split_ifs with h
 ·have hs:=zMj T h.1
  unfold ch
  rw[abs_of_nonneg (div_nonneg (zHr _ _ _) hs.le),div_le_one hs]
  exact Finset.single_le_sum (f:=fun a=>A.L' k a z) (fun i _=>zHr _ _ _) h.2
 ·simp
lemma zMp (T:A.Tubes η e){k:A.I}{z:E n}(hz:z∈A.D η e k) :
 ∑i∈A.N k,A.ch k i z=1:=by
 unfold ch
 rw[←Finset.sum_div]; exact div_self (zMj T hz).ne'
lemma cx_eq {k i:A.I}{z:E n}(hz:z∈A.D η e k)(hi:i∈A.N k) :
 A.cx η e k i z=A.ch k i z:=if_pos ⟨hz,hi⟩
lemma zMd (T:A.Tubes η e){k:A.I}{z:E n}(hz:z∈A.D η e k) :
 ∑i∈A.N k,A.cx η e k i z=1:=by
 rw[←zMp T hz]; exact Qd rfl fun i hi=>cx_eq hz hi
lemma zMq (T:A.Tubes η e){k i:A.I}(hi:i∈A.N k){z:E n}(hz:z∈A.S η e k i)
 (g:A.I→ E n→ ℂ) :
 glue A.N (A.cx η e) A.τ g i (A.τ k i z)=glue A.N (A.cx η e) A.τ g k z:=by
 have hc:=(T.goodD hz.1).comp i hi hz.2.2
 have hτ:=zFh T hz.1 hi hz.2.2
 have hs:A.s' i (A.τ k i z)=A.s' k z:=
  zEc T hz.1 hi hz.2.2 (fun a h=>zKb h) (fun a h=>zKb h)
   fun a ha _ h=>by unfold L'; rw[(hc a (Or.inl ha)).1]
 have hz0:∀{k a:A.I} {z:E n},A.L k a z=0→ A.cx η e k a z=0:=fun h=>by
  by_contra hh; exact(cx_ne hh).2.2 h
 refine zEc T hz.1 hi hz.2.2 (fun a h=>by simp[hz0 h]) (fun a h=>by simp[hz0 h])
  fun a ha hai h=>?_
 rw[(hc a (Or.inl ha)).2 h,cx_eq hτ hai,cx_eq hz.1 ha]
 unfold ch L'
 rw[hs,(hc a (Or.inl ha)).1]
lemma zJt (T:A.Tubes η e){k:A.I}{f:E n→ ℂ}(hf:f∈A.Hol η e k){z:E n}
 (hz:z∈A.D η e k):ContDiffAt ℝ ∞ f z:=
 ((zHn (zBd T k) hf z hz).contDiffAt (n:=∞)).restrict_scalars ℝ
lemma term (T:A.Tubes η e){k a:A.I}(ha:a∈A.N k){g:A.I→ E n→ ℂ}
 (hg:∀i,g i∈A.Hol η e i){z:E n}(hz:z∈A.D η e k) :
 ContDiffAt ℝ ∞ (fun y=>(A.ch k a y:ℂ)*(g a (A.τ k a y)-g k y)) z∧
 ∀j,zAa j (fun y=>(A.ch k a y:ℂ)*(g a (A.τ k a y)-g k y)) z=
 zAa j (fun y=>(A.ch k a y:ℂ)) z*dfct (A.S η e) A.τ g k a z:=by
 have hG:=T.goodD hz
 by_cases h:A.L k a z=0
 ·have h1:∀ᶠy in 𝓝 z,A.ch k a y=0:=by
   filter_upwards[(hG.cL a ha).continuousAt.eventually (gt_mem_nhds
    (show A.L k a z< 1/2 by rw[h]; norm_num))]with y hy
   have:A.L' k a y=0:=by by_contra hh; linarith[L'_ne hh]
   unfold ch; rw[this,zero_div]
  have h2:(fun y=>(A.ch k a y:ℂ)*(g a (A.τ k a y)-g k y))=ᶠ[𝓝 z] fun _=>0:=
   h1.mono fun y hy=>by simp[hy]
  refine⟨contDiffAt_const.congr_of_eventuallyEq h2,fun j=>?_⟩
  have h3:dfct (A.S η e) A.τ g k a z=0:=by
   unfold dfct; exact indicator_of_notMem (fun hh=>hh.2.2 h) _
  rw[zJr h2,h3,mul_zero,zKr (differentiableAt_const _)]
 ·have h1:ContDiffAt ℝ ∞ (fun y=>(A.ch k a y:ℂ)) z:=
   Complex.ofRealCLM.contDiff.contDiffAt.comp _ (zFb hG.cL ha hG.s1)
  have hτ:=zFh T hz ha h
  have h2:Qc ℂ (fun y=>g a (A.τ k a y)-g k y) z:=
   (((hg a).differentiableAt ((zBd T a).mem_nhds hτ)).comp z (hG.an a ha h).differentiableAt).sub
    ((hg k).differentiableAt ((zBd T k).mem_nhds hz))
  have h3:ContDiffAt ℝ ∞ (fun y=>g a (A.τ k a y)-g k y) z:=
   ((zJt T (hg a) hτ).comp z (((hG.an a ha h).contDiffAt (n:=∞)).restrict_scalars ℝ)).sub
    (zJt T (hg k) hz)
  refine⟨h1.mul h3,fun j=>?_⟩
  rw[S12.zBf j (h1.differentiableAt (by simp)) (h3.differentiableAt (by simp)),
   zKr h2,mul_zero,add_zero]
  congr 1
  unfold dfct; rw[indicator_of_mem (show z∈A.S η e k a from ⟨hz,ha,h⟩)]
lemma zKi (T:A.Tubes η e){k:A.I}(g:A.I→ E n→ ℂ){z:E n}(hz:z∈A.D η e k) :
 (glue A.N (A.cx η e) A.τ g k-g k)=ᶠ[𝓝 z]
 fun y=>∑a∈A.N k,(A.ch k a y:ℂ)*(g a (A.τ k a y)-g k y):=by
 filter_upwards[(zBd T k).mem_nhds hz]with y hy
 have h1:(∑i∈A.N k,(A.ch k i y:ℂ))=1:=by exact_mod_cast zMp T hy
 simp only[Pi.sub_apply,glue,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,h1,one_mul]
 congr 1
 exact Qd rfl fun a ha=>by rw[cx_eq hy ha]
section iter
variable {w:A.I→ E n→ ℝ}
lemma holm (T:A.Tubes η e)(k:A.I){f:E n→ ℂ}(hf:f∈A.Hol η e k) :
 AEStronglyMeasurable f (mw (A.D η e k) (w k)):=
 (hf.continuousOn.aestronglyMeasurable (zBd T k).measurableSet).mono_ac mw_ac
lemma cxm (T:A.Tubes η e)(k:A.I){i:A.I}(hi:i∈A.N k) :
 AEStronglyMeasurable (A.cx η e k i) (mw (A.D η e k) (w k)):=by
 refine(ContinuousOn.aestronglyMeasurable ?_ (zBd T k).measurableSet).mono_ac mw_ac
 refine ContinuousOn.congr (f:=A.ch k i) (fun z hz=>?_) fun z hz=>cx_eq hz hi
 exact(zFb (T.goodD hz).cL hi (T.goodD hz).s1).continuousAt.continuousWithinAt
lemma ae_D (T:A.Tubes η e)(k:A.I):∀ᵐz ∂mw (A.D η e k) (w k),z∈A.D η e k:=
 mw_ac.ae_le (ae_restrict_mem (zBd T k).measurableSet)
noncomputable def cst (A:zAt n M) (η e:A.I→ ℝ) (k:A.I):ℝ:=
 Real.sqrt (8*Qa 1*(n+1)*(∑a∈A.N k,e a)/η k)*((A.N k).card/η k)
lemma e_pos (T:A.Tubes η e)(k:A.I):0< ∑a∈A.N k,e a:=
 Finset.sum_pos (fun a _=>T.ep a) ⟨k,zEg k⟩
lemma zKe (T:A.Tubes η e)(k:A.I):0< A.cst η e k:=by
 have h1:=e_pos T k
 have h2:=T.ηp k
 have h3:0< (A.N k).card:=Finset.card_pos.2 ⟨k,zEg k⟩
 unfold cst; positivity
lemma zLh (T:A.Tubes η e)(k:A.I){R:ℝ}(hw:ContDiff ℝ ∞ (w k))
 (hw0:∀z∈A.D η e k,0≤ w k z)(hwR:∀z∈A.D η e k,w k z≤ R)
 (hwL:∀z v,0≤ levi (w k) z v)
 (hτm:∀k,∀i∈A.N k,∀f:E n→ ℂ,AEStronglyMeasurable f (mw (A.D η e i) (w i))→
 AEStronglyMeasurable ((A.S η e k i).indicator (fun z=>f (A.τ k i z))) (mw (A.D η e k) (w k)))
 {g:A.I→ E n→ ℂ}(hg:∀i,g i∈A.Hol η e i){δ:ℝ≥0∞}
 (hδ:∀i∈A.N k,eLpNorm (dfct (A.S η e) A.τ g k i) 2 (mw (A.D η e k) (w k))≤ δ) :
 ∃h∈A.Hol η e k,eLpNorm (glue A.N (A.cx η e) A.τ g k-h) 2 (mw (A.D η e k) (w k))≤
 Qe (A.cst η e k)*δ:=by
 have hD:=zBd T k
 have hη:=T.ηp k
 rcases eq_or_ne δ ⊤ with rfl | hδt
 ·refine⟨0,fun z _=>(differentiableAt_const (0:ℂ)).differentiableWithinAt,?_⟩
  rw[ENNReal.mul_top (by simpa using zKe T k)]; exact le_top
 obtain⟨Φ,hΦ,hΦL,hΦc⟩:=zHy T k
 set G:=glue A.N (A.cx η e) A.τ g k-g k with hGdef
 have hsm:∀z∈A.D η e k,ContDiffAt ℝ ∞ G z:=fun z hz=>
  (ContDiffAt.sum fun a ha=>(term T ha hg hz).1).congr_of_eventuallyEq (zKi T g hz)
 have hG:ContDiffOn ℝ ∞ G (A.D η e k):=fun z hz=>(hsm z hz).contDiffWithinAt
 have hdb:∀z∈A.D η e k,∀j,zAa j G z=
   ∑a∈A.N k,zAa j (fun y=>(A.ch k a y:ℂ)) z*dfct (A.S η e) A.τ g k a z:=by
  intro z hz j
  rw[zJr (zKi T g hz),zMu _ fun a ha=>(term T ha hg hz).1.differentiableAt (by simp)]
  exact Qd rfl fun a ha=>(term T ha hg hz).2 j
 have hgl:=zJf (μ:=fun k=>mw (A.D η e k) (w k)) (Hol:=A.Hol η e) (χ:=A.cx η e)
  (fun k f hf=>holm T k hf) (fun k i=>(zEi T k i).measurableSet) hτm
  (fun k i hi=>cxm T k hi) (zMg T) (fun k i z=>cx_ne)
  (fun k=>(ae_D T k).mono fun z hz=>zMd T hz) hg k hδ
 have hG2:MemLp G 2 (mw (A.D η e k) (w k)):=
  ⟨hgl.1.sub (holm T k (hg k)),hgl.2.trans_lt (ENNReal.mul_lt_top (by simp) hδt.lt_top)⟩
 have hdm:∀i∈A.N k,AEStronglyMeasurable (dfct (A.S η e) A.τ g k i) (mw (A.D η e k) (w k)):=by
  intro i hi
  refine((hτm k i hi (g i) (holm T i (hg i))).sub
   ((holm T k (hg k)).indicator (zEi T k i).measurableSet)).congr (ae_of_all _ fun z=>?_)
  by_cases hz:z∈A.S η e k i<;> simp[dfct,hz]
 have hB:∀j,eLpNorm (zAa j G) 2 (mw (A.D η e k) (w k))≤
   Qe ((A.N k).card/η k)*δ:=by
  intro j
  have h1:eLpNorm (zAa j G) 2 (mw (A.D η e k) (w k))≤
    eLpNorm (∑a∈A.N k,fun z=>(η k)⁻¹• ‖dfct (A.S η e) A.τ g k a z‖) 2 (mw (A.D η e k) (w k)):=by
   refine eLpNorm_mono_ae ((ae_D T k).mono fun z hz=>?_)
   rw[hdb z hz j,Finset.sum_apply]
   refine(norm_sum_le _ _).trans ((Finset.sum_le_sum fun a ha=>?_).trans (le_abs_self _))
   rw[norm_mul]
   exact mul_le_mul_of_nonneg_right ((T.goodD hz).dch a ha j) (norm_nonneg _)
  have hm:∀a∈A.N k,AEStronglyMeasurable (fun z=>(η k)⁻¹• ‖dfct (A.S η e) A.τ g k a z‖)
    (mw (A.D η e k) (w k)):=fun a ha=>(hdm a ha).norm.const_smul (η k)⁻¹
  have h4:=eLpNorm_sum_le (p:=2) hm (by norm_num)
  refine h1.trans (h4.trans ?_)
  have h2:∀a∈A.N k,eLpNorm (fun z=>(η k)⁻¹• ‖dfct (A.S η e) A.τ g k a z‖) 2
    (mw (A.D η e k) (w k))≤ Qe (η k)⁻¹*δ:=by
   intro a ha
   refine(eLpNorm_const_smul_le (c:=(η k)⁻¹)
    (f:=fun z=>‖dfct (A.S η e) A.τ g k a z‖)).trans ?_
   rw[eLpNorm_norm,Real.enorm_of_nonneg (by positivity)]
   gcongr; exact hδ a ha
  refine(Finset.sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)
  rw[nsmul_eq_mul,←mul_assoc,div_eq_mul_inv,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
 have hdG:∀j,MemLp (zAa j G) 2 (mw (A.D η e k) (w k)):=fun j=>by
  refine⟨?_,(hB j).trans_lt (ENNReal.mul_lt_top (by simp) hδt.lt_top)⟩
  refine(ContinuousOn.aestronglyMeasurable (fun z hz=>?_) hD.measurableSet).mono_ac mw_ac
  have h1:ContinuousAt (fderiv ℝ G) z:=((hsm z hz).fderiv_right (m:=∞) (by simp)).continuousAt
  exact(((h1.clm_apply continuousAt_const).add
   (continuousAt_const.mul (h1.clm_apply continuousAt_const))).div_const 2).continuousWithinAt
 have hqs:ContDiffOn ℝ ∞ (A.q k) (A.D η e k):=fun z hz=>
  (ContDiffAt.sum fun a ha=>(T.goodD hz).cQ a ha).contDiffWithinAt
 obtain⟨h,hh,hle⟩:=BB hD hΦ hΦL hΦc hw.contDiffOn hw0 hwR (fun z _ v=>hwL z v) (e_pos T k) hη
  hqs (fun z _=>zKt k z) (fun z hz=>hz.2.2.le.trans (zLy T k z))
  (fun z hz v=>(T.goodD hz).lq v) hG hG2 hdG hB
 refine⟨h+g k,hh.add (hg k),?_⟩
 have h3:glue A.N (A.cx η e) A.τ g k-(h+g k)=G-h:=by rw[hGdef]; abel
 rw[h3]
 refine hle.trans ?_
 rw[←mul_assoc,←ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
 gcongr
 unfold cst
 have:=e_pos T k
 gcongr
 linarith
end iter
end zAt
end GA
end
section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff InnerProductSpace ENNReal
namespace GA
open GA.HD
namespace zAt
variable {n:ℕ} {M:Type*} [TopologicalSpace M] {A:zAt n M} {η e:A.I→ ℝ}
lemma zHw {k:A.I}{z:E n}(hz:z∈A.D η e k):‖z‖≤ 2+η k:=by
 have h1:‖z‖^2≤ (2+η k)^2:=by
  rw[←zDr z]
  nlinarith[hz.1,hz.2.1,norm_nonneg (rp n z),norm_nonneg (ip n z)]
 exact le_of_sq_le_sq h1 (by linarith[hz.2.1,norm_nonneg (ip n z)])
lemma vol_D (k:A.I):volume (A.D η e k)≠ ⊤:=
 ((measure_mono fun z hz=>by simpa using zHw hz).trans_lt
  (measure_closedBall_lt_top (x:=(0:E n)) (r:=2+η k))).ne
open Classical in
noncomputable def wt (A:zAt n M) (k0:A.I) (s:ℝ) (k:A.I):E n→ ℝ:=
 if k=k0 then wlog n s else fun _=>(n+2)*(-Real.log s)
lemma zEs (k0 k:A.I){s:ℝ}(hs:0< s):ContDiff ℝ ∞ (A.wt k0 s k):=by
 unfold wt; split_ifs
 exacts [zHh hs,contDiff_const]
lemma zKh (k0 k:A.I){s:ℝ}(hs:0< s)(h1:s≤ 1)(z:E n):0≤ A.wt k0 s k z:=by
 unfold wt; split_ifs
 ·exact zLb hs z
 ·exact mul_nonneg (by positivity) (neg_nonneg.2 (Real.log_nonpos hs.le h1))
lemma zMz (k0 k:A.I){s:ℝ}(hs:0< s)(z v:E n):0≤ levi (A.wt k0 s k) z v:=by
 unfold wt; split_ifs
 ·exact zMb hs z v
 ·simp[levi]
lemma zMs (k0 k:A.I){s:ℝ}(hs:0< s):∃R,∀z∈A.D η e k,A.wt k0 s k z≤ R:=by
 unfold wt; split_ifs
 ·exact⟨_,fun z hz=>zNc hs (zHw hz)⟩
 ·exact⟨_,fun z _=>le_rfl⟩
lemma zGj (k0:A.I){s:ℝ}(hs:0< s)(z:E n) :
 Qa (-A.wt k0 s k0 z)=(s/(‖z‖^2+s))^(n+2):=by
 unfold wt; rw[if_pos rfl,zHv hs]
lemma zGc {k0 k:A.I}(hk:k≠k0){s:ℝ}(hs:0< s)(z:E n) :
 Qa (-A.wt k0 s k z)=s^(n+2):=by
 unfold wt; rw[if_neg hk]
 rw[show -((n+2:ℝ)*(-Real.log s))=((n+2:ℕ):ℝ)*Real.log s by push_cast; ring,
  Real.exp_nat_mul,Real.exp_log hs]
lemma zKv (T:A.Tubes η e){k:A.I}{z:E n}(hz:z∈A.S η e k k):A.τ k k z=z:=by
 have h1:=(T.goodD hz.1).inv k hz.2.1 hz.2.2
 have h2:=((T.goodD hz.1).comp k hz.2.1 hz.2.2 k (Or.inl hz.2.1)).2 hz.2.2
 rw[←h2,h1]
noncomputable def Cw (A:zAt n M) (r0:ℝ) (η:A.I→ ℝ) (i:A.I):ℝ:=
 1+(r0^2)⁻¹^(n+2)+(5+η i^2)^(n+2)
lemma Cw_ge (r0:ℝ)(η:A.I→ ℝ)(i:A.I):1≤ A.Cw r0 η i∧(r0^2)⁻¹^(n+2)≤ A.Cw r0 η i∧
 (5+η i^2)^(n+2)≤ A.Cw r0 η i:=by
 have h1:0≤ (r0^2)⁻¹^(n+2):=by positivity
 have h2:0≤ (5+η i^2)^(n+2):=by positivity
 unfold Cw; refine⟨?_,?_,?_⟩<;> linarith
lemma zLm {r0 s:ℝ}(hr0:0< r0)(hs:0< s){z:E n}(hz:r0≤ ‖z‖) :
 (s/(‖z‖^2+s))^(n+2)≤ (r0^2)⁻¹^(n+2)*s^(n+2):=by
 rw[←mul_pow]
 refine pow_le_pow_left₀ (by positivity) ?_ _
 rw[div_eq_mul_inv,mul_comm]
 have:r0^2≤ ‖z‖^2+s:=by nlinarith
 gcongr
lemma zMw (T:A.Tubes η e){k0:A.I}{r0:ℝ}(hr0:0< r0)
 (hiso:∀z:E n,‖z‖< r0→ ∀i∈A.N k0,i≠k0→ A.L k0 i z=0){s:ℝ}(hs:0< s)(h1:s≤ 1)
 {k i:A.I}{z:E n}(hz:z∈A.S η e k i) :
 Qa (-A.wt k0 s k z)≤ A.Cw r0 η i*Qa (-A.wt k0 s i (A.τ k i z)):=by
  obtain⟨g1,g2,g3⟩:=Cw_ge (A:=A) r0 η i
  have hsN:0< s^(n+2):=by positivity
  by_cases hk:k=k0
  · subst hk
    by_cases hi:i=k
    · subst hi
      rw[zKv T hz]
      exact le_mul_of_one_le_left (Real.exp_pos _).le g1
    · rw[zGj k hs,zGc hi hs]
      have:r0≤ ‖z‖:=by
        by_contra hh
        exact hz.2.2 (hiso z (not_le.1 hh) i hz.2.1 hi)
      exact(zLm hr0 hs this).trans (by gcongr)
  · rw[zGc hk hs]
    by_cases hi:i=k0
    · subst hi
      rw[zGj i hs]
      set y:=A.τ k i z
      have hy:‖y‖^2+s≤ 5+η i^2:=by
        have hD:=zFh T hz.1 hz.2.1 hz.2.2
        have:=zDr y
        nlinarith[hD.1,hD.2.1,norm_nonneg (rp n y),norm_nonneg (ip n y)]
      have hp:0< ‖y‖^2+s:=by positivity
      calc s^(n+2)=(‖y‖^2+s)^(n+2)*(s/(‖y‖^2+s))^(n+2):=by
            rw[←mul_pow,mul_div_cancel₀ _ hp.ne']
        _≤ _:=by
            refine mul_le_mul_of_nonneg_right (le_trans ?_ g3) (by positivity)
            exact pow_le_pow_left₀ hp.le hy _
    · rw[zGc hi hs]
      exact le_mul_of_one_le_left hsN.le g1
lemma zNa (T:A.Tubes η e){k0:A.I}{r0:ℝ}(hr0:0< r0)
 (hiso:∀z:E n,‖z‖< r0→ ∀i∈A.N k0,i≠k0→ A.L k0 i z=0)
 (hc:∀i,A.cst η e i≤ 1/4)
 (hJc:∀k,∀i∈A.N k,Real.sqrt (A.Cw r0 η i/η k)*A.cst η e i≤ 1/4)
 {s:ℝ}(hs:0< s)(h1:s≤ 1){g:A.I→ E n→ ℂ}(hg:∀k,g k∈A.Hol η e k)
 {δ:ℝ≥0∞}(hδt:δ≠ ⊤)
 (hδ:∀k,∀i∈A.N k,eLpNorm (dfct (A.S η e) A.τ g k i) 2 (mw (A.D η e k) (A.wt k0 s k))≤ δ) :
 ∃θ:A.I→ E n→ ℂ,(∀k,θ k∈A.Hol η e k)∧
 (∀k,∀i∈A.N k,∀ᵐz ∂mw (A.D η e k) (A.wt k0 s k),z∈A.S η e k i→ θ i (A.τ k i z)=θ k z)∧
 ∀k,eLpNorm (θ k-g k) 2 (mw (A.D η e k) (A.wt k0 s k))≤ 2*(((A.N k).card+1)*δ):=by
 have hcov:∀k,∀i∈A.N k,∀f:E n→ ℂ,AEStronglyMeasurable f (mw (A.D η e i) (A.wt k0 s i))→
   AEStronglyMeasurable ((A.S η e k i).indicator (fun z=>f (A.τ k i z))) (mw (A.D η e k) (A.wt k0 s k))∧
   eLpNorm ((A.S η e k i).indicator (fun z=>f (A.τ k i z))) 2 (mw (A.D η e k) (A.wt k0 s k))≤
    Qe (Real.sqrt (A.Cw r0 η i/η k))*eLpNorm f 2 (mw (A.D η e i) (A.wt k0 s i)):=by
  intro k i hi f hf
  refine cov (zEi T k i).measurableSet (fun z hz=>hz.1) (zBd T k) (zBd T i)
   (fun z hz=>(((T.goodD hz.1).an i hi hz.2.2).differentiableAt.restrictScalars ℝ)) ?_
   (fun z hz=>zFh T hz.1 hi hz.2.2) (T.ηp k) (by linarith[(Cw_ge (A:=A) r0 η i).1])
   (fun z hz=>(T.goodD hz.1).det i hi hz.2.2) (zEs k0 k hs).continuous.continuousOn
   (zEs k0 i hs).continuous.continuousOn (fun z hz=>zMw T hr0 hiso hs h1 hz) hf
  intro y hy z hz hyz
  have a1:=(T.goodD hy.1).inv i hi hy.2.2
  have a2:=(T.goodD hz.1).inv i hi hz.2.2
  have hyz':A.τ k i y=A.τ k i z:=hyz
  rw[←a1,←a2,hyz']
 have h4:Qe (1/4)=4⁻¹:=by
  rw[one_div,ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
 choose R hR using fun k=>zMs (η:=η) (e:=e) k0 k hs
 refine zJw (μ:=fun k=>mw (A.D η e k) (A.wt k0 s k)) (S:=A.S η e) (τ:=A.τ) (N:=A.N)
  (χ:=A.cx η e) (Hol:=A.Hol η e) (c:=fun k=>Qe (A.cst η e k))
  (J:=fun k i=>Qe (Real.sqrt (A.Cw r0 η i/η k)))
  (fun k f hf=>holm T k hf) (fun k i=>(zEi T k i).measurableSet)
  (fun k i hi f hf=>(hcov k i hi f hf).1) (fun k i hi f hf=>(hcov k i hi f hf).2)
  (fun _ _=>ENNReal.ofReal_ne_top) (fun k i hi=>cxm T k hi) (zMg T) (fun k i z=>cx_ne)
  (fun k=>(ae_D T k).mono fun z hz=>zMd T hz) (fun k i hi z hz g=>zMq T hi hz g)
  (fun k g hg δ hδ=>zLh T k (zEs k0 k hs) (fun z _=>zKh k0 k hs h1 z) (hR k)
   (zMz k0 k hs) (fun k i hi f hf=>(hcov k i hi f hf).1) hg hδ)
  (fun k=>?_) (fun k i hi=>?_) (fun k h hh C hC hle=>?_) hg hδt hδ
 ·rw[←h4]; exact ENNReal.ofReal_le_ofReal (hc k)
 ·rw[←h4,←ENNReal.ofReal_mul (Real.sqrt_nonneg _)]; exact ENNReal.ofReal_le_ofReal (hJc k i hi)
 ·exact zLx (zBd T k) mw_ac (c:=Qe (Qa (-R k))) (C:=1)
   (by simpa using Real.exp_pos _) (by simp) (le_mw (zBd T k) (hR k))
   (mw_le (zBd T k) fun z _=>zKh k0 k hs h1 z) hh hC hle
lemma zMm (T:A.Tubes η e){w:A.I→ E n→ ℝ}(hw:∀k,∃R,∀z∈A.D η e k,w k z≤ R)
 {θ:A.I→ E n→ ℂ}(hθ:∀k,θ k∈A.Hol η e k)
 (hae:∀k,∀i∈A.N k,∀ᵐz ∂mw (A.D η e k) (w k),z∈A.S η e k i→ θ i (A.τ k i z)=θ k z) :
 A.Adm θ:=by
 refine⟨fun k x hx=>zHn (zBd T k) (hθ k) _ (zHb T hx),fun k i p hk hi h1 h2=>?_⟩
 have hiN:i∈A.N k:=A.hN k i ⟨p,⟨_,by simpa using h1.le.trans (by norm_num),(A.ψ k).left_inv hk⟩,
  ⟨_,by simpa using h2.le.trans (by norm_num),(A.ψ i).left_inv hi⟩⟩
 set z0:=io n (A.ψ k p)
 have hD:z0∈A.D η e k:=zHb T h1
 have hτ0:A.τ k i z0=io n (A.ψ i p):=A.τ_real k i p hk hi
 have hL:A.L k i z0≠0:=by
  rw[(zGt hk hi (h2.trans (by norm_num))).self_of_nhds]
  change cut n (rp n (A.τ k i z0))≠0
  rw[hτ0,rp_io]
  exact((cut n).pos_of_mem_ball (by simpa[cut] using h2)).ne'
 have hS:z0∈A.S η e k i:=⟨hD,hiN,hL⟩
 have hDi:A.τ k i z0∈A.D η e i:=zFh T hD hiN hL
 rw[←hτ0]
 by_contra hne
 have c1:ContinuousAt (fun z=>θ i (A.τ k i z)) z0:=
  ((hθ i).differentiableAt ((zBd T i).mem_nhds hDi)).continuousAt.comp
   ((T.goodD hD).an i hiN hL).continuousAt
 have c2:ContinuousAt (θ k) z0:=((hθ k).differentiableAt ((zBd T k).mem_nhds hD)).continuousAt
 have hev:{z | z∈A.S η e k i∧θ i (A.τ k i z)≠θ k z}∈𝓝 z0:=
  ((zEi T k i).mem_nhds hS |> fun h=>(c1.ne_iff_eventually_ne c2).1 hne |>.mono fun z hz=>hz) |>
   fun h=>Filter.inter_mem ((zEi T k i).mem_nhds hS) h
 obtain⟨R,hR⟩:=hw k
 have hac:volume.restrict (A.D η e k)≪ mw (A.D η e k) (w k):=
  (Measure.absolutelyContinuous_smul (c:=Qe (Qa (-R)))
   (by simpa using Real.exp_pos _)).trans
   (Measure.absolutelyContinuous_of_le (le_mw (zBd T k) hR))
 have h3:=(ae_restrict_iff' (zBd T k).measurableSet).1 (hac.ae_le (hae k i hiN))
 refine(Measure.measure_pos_of_mem_nhds volume hev).ne' (measure_mono_null (fun z hz=>?_) (ae_iff.1 h3))
 exact fun h=>hz.2 (h hz.1.1 hz.1)
end zAt
end GA
end
section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff InnerProductSpace ENNReal
namespace GA
open GA.HD
namespace zAt
variable {n:ℕ} {M:Type*} [TopologicalSpace M] {A:zAt n M} {η e:A.I→ ℝ}
lemma zNg (T:A.Tubes η e)(k:A.I){w:E n→ ℝ}(hw:Continuous w){f:E n→ ℂ}{b:ℝ}
 (h:∀z∈A.D η e k,‖f z‖^2*Qa (-w z)≤ b) :
 eLpNorm f 2 (mw (A.D η e k) w)^2≤ Qe b*volume (A.D η e k):=by
  rw[zGn (zBd T k) hw.continuousOn]
  calc _≤ ∫⁻_ in A.D η e k,Qe b:=by
        refine setLIntegral_mono' (zBd T k).measurableSet fun z hz=>?_
        rw[←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _),
          ←ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (h z hz)
    _=_:=by simp
lemma zKj [T2Space M](A:zAt n M)(r0:ℝ):∃η e,A.Tubes η e∧
 (∀i,A.cst η e i≤ 1/4)∧
 ∀k,∀i∈A.N k,Real.sqrt (A.Cw r0 η i/η k)*A.cst η e i≤ 1/4:=by
 let P:(A.I→ ℝ)→ A.I→ ℝ:=fun η i=>1+∑k∈A.N i,Real.sqrt (A.Cw r0 η i/η k)
 have hP1:∀η i,1≤ P η i:=fun η i=>by
  have:=Finset.sum_nonneg (s:=A.N i) fun k _=>Real.sqrt_nonneg (A.Cw r0 η i/η k)
  simp only[P]; linarith
 have hcard:∀i,(0:ℝ)< (A.N i).card:=fun i=>by
  exact_mod_cast Finset.card_pos.2 ⟨i,zEg i⟩
 have hx:(0:ℝ)< 8*Qa 1*(n+1):=by positivity
 obtain⟨η,e,T,hb⟩:=zKu A
  (fun η i=>η i/(8*Qa 1*(n+1))*(1/(4*(P η i*((A.N i).card/η i))))^2)
  (fun η hη i=>by
   have:=hη i; have:=hcard i; have:=hP1 η i
   have:0< P η i:=by linarith
   positivity)
 have key:∀i,P η i*A.cst η e i≤ 1/4:=by
  intro i
  have h1:=T.ηp i
  have h2:=hcard i
  have h3:0< P η i:=by linarith[hP1 η i]
  set c:=((A.N i).card:ℝ)/η i with hc
  have hc0:0< c:=by positivity
  have h4:Real.sqrt (8*Qa 1*(n+1)*(∑a∈A.N i,e a)/η i)≤ 1/(4*(P η i*c)):=by
   refine Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
   rw[div_le_iff₀ h1]
   refine(mul_le_mul_of_nonneg_left (hb i) hx.le).trans (le_of_eq ?_)
   simp only[←hc]
   field_simp
  unfold cst
  calc _≤ P η i*(1/(4*(P η i*c))*c):=by gcongr
   _=1/4:=by field_simp
 refine⟨η,e,T,fun i=>?_,fun k i hi=>?_⟩
 ·exact(le_mul_of_one_le_left (zKe T i).le (hP1 η i)).trans (key i)
 ·refine(mul_le_mul_of_nonneg_right ?_ (zKe T i).le).trans (key i)
  have:=Finset.single_le_sum (f:=fun k=>Real.sqrt (A.Cw r0 η i/η k))
   (fun k _=>Real.sqrt_nonneg _) (A.hN' k i hi)
  simp only[P]; linarith
lemma zMk (T:A.Tubes η e){k0:A.I}{r0:ℝ}(hr0:0< r0)
 (hiso:∀z:E n,‖z‖< r0→ ∀i∈A.N k0,i≠k0→ A.L k0 i z=0){s:ℝ}(hs:0< s)
 {g:A.I→ E n→ ℂ}{ξ:E n→L[ℂ] ℂ}(hg0:g k0=ξ)(hgn:∀k,k≠k0→ g k=0)
 {H2 C1 V:ℝ}(hξ:∀z∈A.D η e k0,‖ξ z‖^2≤ H2)(hH:0≤ H2)(hC1:1≤ C1)
 (hC1':(r0^2)⁻¹^(n+2)≤ C1)(hV:∀k∈A.N k0,volume (A.D η e k)≤ Qe V)
 {k i:A.I}(hi:i∈A.N k) :
 eLpNorm (dfct (A.S η e) A.τ g k i) 2 (mw (A.D η e k) (A.wt k0 s k))^2≤
 Qe (H2*C1*s^(n+2)*V):=by
 have hsN:0< s^(n+2):=by positivity
 have hb:0≤ H2*C1*s^(n+2):=by positivity
 have fin:k∈A.N k0→ (∀z∈A.S η e k i,‖g i (A.τ k i z)-g k z‖^2*
   Qa (-A.wt k0 s k z)≤ H2*C1*s^(n+2))→
   eLpNorm (dfct (A.S η e) A.τ g k i) 2 (mw (A.D η e k) (A.wt k0 s k))^2≤
    Qe (H2*C1*s^(n+2)*V):=by
  intro hk h
  refine(zNg T k (zEs k0 k hs).continuous (b:=H2*C1*s^(n+2))
   fun z _=>?_).trans ?_
  ·by_cases hz:z∈A.S η e k i
   ·unfold dfct; rw[indicator_of_mem hz]; exact h z hz
   ·unfold dfct; rw[indicator_of_notMem hz,norm_zero,zero_pow two_ne_zero,zero_mul]; exact hb
  ·rw[ENNReal.ofReal_mul hb]
   exact mul_le_mul' le_rfl (hV k hk)
 by_cases hk:k=k0
 ·subst hk
  refine fin (zEg k) fun z hz=>?_
  by_cases hik:i=k
  ·subst hik
   rw[zKv T hz,sub_self,norm_zero,zero_pow two_ne_zero,zero_mul]; exact hb
  ·rw[hgn i hik,hg0,zGj k hs,Pi.zero_apply,zero_sub,norm_neg,mul_assoc]
   have hz0:r0≤ ‖z‖:=by
    by_contra hh
    exact hz.2.2 (hiso z (not_le.1 hh) i hi hik)
   exact mul_le_mul (hξ z hz.1) ((zLm hr0 hs hz0).trans
    (mul_le_mul_of_nonneg_right hC1' hsN.le)) (by positivity) hH
 ·by_cases hik:i=k0
  ·subst hik
   refine fin (A.hN' k i hi) fun z hz=>?_
   rw[hgn k hk,hg0,zGc hk hs,Pi.zero_apply,sub_zero]
   refine mul_le_mul_of_nonneg_right ((hξ _ (zFh T hz.1 hi hz.2.2)).trans ?_) hsN.le
   exact le_mul_of_one_le_right hH hC1
  ·have h0:dfct (A.S η e) A.τ g k i=0:=by
    unfold dfct
    rw[hgn k hk,hgn i hik]
    simp only[Pi.zero_apply,sub_self]
    exact indicator_zero _ _
   rw[h0,eLpNorm_zero,zero_pow two_ne_zero]; exact zero_le
lemma zNj [T2Space M](A:zAt n M)(k0:A.I){p0:M}(hp0:p0∈(A.ψ k0).source)
 (h0:A.ψ k0 p0=0)
 (hiso:∃r> 0,∀i≠k0,∀p∈(A.ψ k0).source,‖A.ψ k0 p‖< r→ p∈(A.ψ i).source→
 2< ‖A.ψ i p‖)
 (ξ:E n→L[ℂ] ℂ){ε:ℝ}(hε:0< ε):∃θ,A.Adm θ∧‖fderiv ℂ (θ k0) 0-ξ‖≤ ε:=by
 classical
 obtain⟨r,hr,hiso⟩:=hiso
 obtain⟨r0,hr0,hiso0⟩:∃r0> 0,∀z:E n,‖z‖< r0→ ∀i∈A.N k0,i≠k0→ A.L k0 i z=0:=by
  have h:∀ᶠz in 𝓝 (io n (A.ψ k0 p0)),∀i∈A.N k0,i≠k0→ A.L k0 i z=0:=by
   refine(Finset.eventually_all _).2 fun i _=>?_
   by_cases hi:i=k0
   ·exact Eventually.of_forall fun _ h'=>absurd hi h'
   ·exact(L_far hp0 fun hs=>hiso i hi p0 hp0 (by rw[h0]; simpa using hr) hs).mono
     fun z hz _=>hz
  rw[h0,map_zero]at h
  obtain⟨r0,h1,h2⟩:=Metric.eventually_nhds_iff.1 h
  exact⟨r0,h1,fun z hz=>h2 (by simpa using hz)⟩
 obtain⟨η,e,T,hc,hJc⟩:=zKj A r0
 have h0D:(0:E n)∈A.D η e k0:=by simpa using zHb T (k:=k0) (x:=0) (by simp)
 obtain⟨ρ,hρ,hball⟩:=Metric.isOpen_iff.1 (zBd T k0) 0 h0D
 obtain⟨C,hC,hsmall⟩:=zLd (n:=n) hρ
 set H:=‖ξ‖*(2+η k0)
 have hηk:=T.ηp k0
 have hH:0≤ H:=by positivity
 set V:=(∑k∈A.N k0,volume (A.D η e k)).toReal
 have hVt:∑k∈A.N k0,volume (A.D η e k)≠ ⊤:=ENNReal.sum_ne_top.2 fun k _=>vol_D k
 have hV:∀k∈A.N k0,volume (A.D η e k)≤ Qe V:=fun k hk=>by
  rw[ENNReal.ofReal_toReal hVt]
  exact Finset.single_le_sum (f:=fun k=>volume (A.D η e k)) (fun _ _=>zero_le) hk
 have hV0:0≤ V:=ENNReal.toReal_nonneg
 set C1:=1+(r0^2)⁻¹^(n+2)
 have hC1:1≤ C1:=by simp only[C1]; linarith[show 0≤ (r0^2)⁻¹^(n+2) by positivity]
 set c0:=2*(((A.N k0).card:ℝ)+1)
 set B:=c0^2*(H^2*C1*V)
 have hB:0≤ B:=by positivity
 set s:=min (min 1 (ρ^2)) (ε^2/(C*B+1))
 have hs:0< s:=by positivity
 have hs1:s≤ 1:=(min_le_left _ _).trans (min_le_left _ _)
 have hsρ:s≤ ρ^2:=(min_le_left _ _).trans (min_le_right _ _)
 have hsε:s≤ ε^2/(C*B+1):=min_le_right _ _
 have hsN:0< s^(n+2):=by positivity
 let g:A.I→ E n→ ℂ:=fun k=>if k=k0 then ξ else 0
 have hg0:g k0=ξ:=if_pos rfl
 have hgn:∀{k},k≠k0→ g k=0:=fun h=>if_neg h
 have hg:∀k,g k∈A.Hol η e k:=fun k=>by
  by_cases hk:k=k0
  ·subst hk; rw[hg0]; exact ξ.differentiable.differentiableOn
  ·rw[hgn hk]; exact(differentiable_const (0:ℂ)).differentiableOn
 have hξ:∀z∈A.D η e k0,‖ξ z‖^2≤ H^2:=fun z hz=>by
  refine pow_le_pow_left₀ (norm_nonneg _) ((ξ.le_opNorm z).trans ?_) 2
  exact mul_le_mul_of_nonneg_left (zHw hz) (norm_nonneg _)
 set d:=Real.sqrt (H^2*C1*s^(n+2)*V)
 have hd2:Qe d^2=Qe (H^2*C1*s^(n+2)*V):=
  zEh (by positivity)
 have hC1':(r0^2)⁻¹^(n+2)≤ C1:=by simp only[C1]; linarith
 have hδ:∀k,∀i∈A.N k,eLpNorm (dfct (A.S η e) A.τ g k i) 2 (mw (A.D η e k) (A.wt k0 s k))≤
   Qe d:=fun k i hi=>zJh
  ((zMk T hr0 hiso0 hs hg0 (fun k h=>hgn h) hξ (sq_nonneg H) hC1 hC1' hV hi).trans hd2.ge)
 obtain⟨θ,hθ,hae,hle⟩:=zNa T hr0 hiso0 hc hJc hs hs1 hg ENNReal.ofReal_ne_top hδ
 refine⟨θ,zMm T (fun k=>zMs k0 k hs) hθ hae,?_⟩
 have hdiff:DifferentiableOn ℂ (θ k0-g k0) (ball 0 ρ):=
  ((hθ k0).mono hball).sub ((hg k0).mono hball)
 have h5:eLpNorm (θ k0-g k0) 2 (mw (A.D η e k0) (A.wt k0 s k0))^2≤
   Qe (B*s^(n+2)):=by
  have h6:=hle k0
  have h7:(2*(((A.N k0).card+1)*Qe d):ℝ≥0∞)=Qe c0*Qe d:=by
   rw[←mul_assoc,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (by positivity) (by norm_num)]
   simp
  rw[h7]at h6
  calc _≤ (Qe c0*Qe d)^2:=by gcongr
   _=_:=by
    rw[mul_pow,hd2,←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only[B]; ring
 have h8:=hsmall s hs hsρ _ hdiff B hB (by
  refine le_trans ?_ h5
  have hw:A.wt k0 s k0=wlog n s:=if_pos rfl
  rw[zGn (zBd T k0) (zEs k0 k0 hs).continuous.continuousOn,hw]
  exact lintegral_mono_set hball)
 have hnk:=(zBd T k0).mem_nhds h0D
 have h9:fderiv ℂ (θ k0-g k0) 0=fderiv ℂ (θ k0) 0-ξ:=by
  rw[fderiv_sub ((hθ k0).differentiableAt hnk) ((hg k0).differentiableAt hnk),hg0,ξ.fderiv]
 rw[h9]at h8
 refine le_of_sq_le_sq (h8.trans ?_) hε.le
 have hp:0< C*B+1:=by positivity
 rw[le_div_iff₀ hp]at hsε
 nlinarith
end zAt
end GA
end
section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff InnerProductSpace
namespace GA
open GA.HD
namespace zAt
variable {n:ℕ} {M:Type*} [TopologicalSpace M]
lemma zJy (A:zAt n M)(k0:A.I)
 (happ:∀(ξ:E n→L[ℂ] ℂ),∀ε> 0,∃θ,A.Adm θ∧‖fderiv ℂ (θ k0) 0-ξ‖≤ ε)
 (ξ:X n→L[ℝ] ℝ):∃θ,A.Adm θ∧∀v,(fderiv ℂ (θ k0) 0 (io n v)).re=ξ v:=by
  have hd:∀θ,A.Adm θ→ Qc ℂ (θ k0) 0:=fun θ h=>by
    have:=(h.1 k0 0 (by simp)).differentiableAt
    rwa [map_zero]at this
  let V:Submodule ℂ (E n→L[ℂ] ℂ):=
    { carrier:={T | ∃θ,A.Adm θ∧fderiv ℂ (θ k0) 0=T}
      zero_mem':=⟨fun _ _=>0,⟨fun _ _ _=>analyticAt_const,fun _ _ _ _ _ _ _=>rfl⟩,by simp⟩
      add_mem':=by
        rintro _ _ ⟨θ,h,rfl⟩ ⟨θ',h',rfl⟩
        exact⟨fun k z=>θ k z+θ' k z,⟨fun k x hx=>(h.1 k x hx).add (h'.1 k x hx),
          fun k i p a b c d=>by simp only[h.2 k i p a b c d,h'.2 k i p a b c d]⟩,
          fderiv_fun_add (hd _ h) (hd _ h')⟩
      smul_mem':=by
        rintro c _ ⟨θ,h,rfl⟩
        exact⟨fun k z=>c•θ k z,⟨fun k x hx=>(analyticAt_const (v:=c)).smul (h.1 k x hx),
          fun k i p a b c d=>by simp only[h.2 k i p a b c d]⟩,fderiv_fun_const_smul (hd _ h) c⟩ }
  have hV:∀T,T∈V:=fun T=>by
    have hc:IsClosed (V:Set (E n→L[ℂ] ℂ)):=V.closed_of_finiteDimensional
    refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε=>?_)
    obtain⟨θ,h,h1⟩:=happ T (ε/2) (by positivity)
    exact⟨_,⟨θ,h,rfl⟩,by rw[dist_comm,dist_eq_norm]; linarith⟩
  obtain⟨θ,h,h1⟩:=hV (∑i,(ξ (EuclideanSpace.single i 1):ℂ)•EuclideanSpace.proj i)
  refine⟨θ,h,fun v=>?_⟩
  have h2:=congrArg ξ ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v)
  rw[map_sum]at h2
  rw[h1,←h2,sum_apply,Complex.re_sum]
  refine Qd rfl fun i _=>?_
  simp[io,mul_comm]
lemma main [T2Space M](A:zAt n M)(k0:A.I){p0:M}(hp0:p0∈(A.ψ k0).source)
 (h0:A.ψ k0 p0=0)(hiso:∃r> 0,∀i≠k0,∀p∈(A.ψ k0).source,‖A.ψ k0 p‖< r→
 p∈(A.ψ i).source→ 2< ‖A.ψ i p‖)(ξ:X n→L[ℝ] ℝ) :
 ∃θ:A.I→ E n→ ℂ,(∀k x,‖x‖< 2→ AnalyticAt ℂ (θ k) (io n x))∧
 (∀k i p,p∈(A.ψ k).source→ p∈(A.ψ i).source→ ‖A.ψ k p‖< 2→ ‖A.ψ i p‖< 2→
 θ i (io n (A.ψ i p))=θ k (io n (A.ψ k p)))∧
 ∀v,(fderiv ℂ (θ k0) 0 (io n v)).re=ξ v:=by
 obtain⟨θ,h,h1⟩:=zJy A k0
  (fun ξ ε hε=>zNj A k0 hp0 h0 hiso ξ hε) ξ
 exact⟨θ,h.1,h.2,h1⟩
end zAt
end GA
end
section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Manifold
namespace GA
open GA.HD
universe u
section
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
 {M:Type u} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ω M]
lemma zHt (p:M){V:Set M}(hV:V∈𝓝 p) :
 ∃ψ:OpenPartialHomeomorph M (X (Module.finrank ℝ F)),p∈ψ.source∧ψ p=0∧
 closedBall 0 3⊆ψ.target∧ψ.symm '' closedBall 0 3⊆V∧
 ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,X (Module.finrank ℝ F)) ω ψ ψ.source∧
 ContMDiffOn 𝓘(ℝ,X (Module.finrank ℝ F)) 𝓘(ℝ,F) ω ψ.symm ψ.target:=by
 let e:=chartAt F p
 let T:F ≃L[ℝ] X (Module.finrank ℝ F):=toEuclidean
 let c:=T (e p)
 have hp:p∈e.source:=mem_chart_source F p
 have hW:e.target∩e.symm ⁻¹' V∈𝓝 (e p):=by
  refine inter_mem (e.open_target.mem_nhds (e.map_source hp)) ?_
  refine(e.continuousAt_symm (e.map_source hp)).preimage_mem_nhds ?_
  rwa [e.left_inv hp]
 have hW':T.symm ⁻¹' (e.target∩e.symm ⁻¹' V)∈𝓝 c:=
  T.symm.continuous.continuousAt.preimage_mem_nhds (by simpa[c] using hW)
 obtain⟨ε,hε,hb⟩:=Metric.mem_nhds_iff.1 hW'
 have hr:ε/4≠0:=by positivity
 let h:F ≃ₜ X (Module.finrank ℝ F):=
  (T.toHomeomorph.trans (Homeomorph.subRight c)).trans (Homeomorph.smulOfNeZero (ε/4)⁻¹ (inv_ne_zero hr))
 have hh:∀x,h x=(ε/4)⁻¹•(T x-c):=fun x=>rfl
 have hhs:∀y,h.symm y=T.symm ((ε/4)•y+c):=fun y=>by
  apply h.injective
  rw[h.apply_symm_apply,hh,T.apply_symm_apply,add_sub_cancel_right,smul_smul,
   inv_mul_cancel₀ hr,one_smul]
 have hin:∀y∈closedBall (0:X (Module.finrank ℝ F)) 3,h.symm y∈e.target∩e.symm ⁻¹' V:=by
  intro y hy
  rw[hhs]
  refine hb ?_
  rw[mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (by positivity)]
  have:‖y‖≤ 3:=by simpa using hy
  nlinarith
 refine⟨e.transHomeomorph h,hp,?_,fun y hy=>(hin y hy).1,?_,?_,?_⟩
 ·show h (e p)=0
  rw[hh,sub_self,smul_zero]
 ·rintro _ ⟨y,hy,rfl⟩
  exact(hin y hy).2
 ·have h1:ContDiff ℝ ω h:=by
   have:(h:F→ _)=fun x=>(ε/4)⁻¹•(T x-c):=funext hh
   rw[this]
   exact(T.contDiff.sub contDiff_const).const_smul _
  exact h1.contMDiff.comp_contMDiffOn (contMDiffOn_chart (x:=p))
 ·have h1:ContDiff ℝ ω h.symm:=by
   have:(h.symm:_→ F)=fun y=>T.symm ((ε/4)•y+c):=funext hhs
   rw[this]
   exact T.symm.contDiff.comp ((contDiff_id.const_smul _).add contDiff_const)
  exact(contMDiffOn_chart_symm (x:=p)).comp h1.contMDiff.contMDiffOn fun y hy=>hy
lemma zKc [T2Space M] [SecondCountableTopology M](m₀:M) :
 ∃(n:ℕ)(A:zAt.{u,u} n M)(k0:A.I),m₀∈(A.ψ k0).source∧A.ψ k0 m₀=0∧
 (∃r> 0,∀i≠k0,∀p∈(A.ψ k0).source,‖A.ψ k0 p‖< r→ p∈(A.ψ i).source→
 2< ‖A.ψ i p‖)∧
 ∀k,ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,X n) ω (A.ψ k) (A.ψ k).source∧
 ContMDiffOn 𝓘(ℝ,X n) 𝓘(ℝ,F) ω (A.ψ k).symm (A.ψ k).target:=by
  classical
  have:LocallyCompactSpace M:=Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ,F)
  choose K hKc hKp using fun p:M=>exists_compact_mem_nhds p
  obtain⟨W,hWo,hWu,hWf,hWK⟩:=precise_refinement (fun p=>interior (K p))
    (fun p=>isOpen_interior) (iUnion_eq_univ_iff.2 fun p=>⟨p,mem_interior_iff_mem_nhds.2 (hKp p)⟩)
  obtain⟨C,hCu,hCc,hCW⟩:=exists_iUnion_eq_closed_subset hWo (fun x=>hWf.point_finite x) hWu
  have hCK:∀a,IsCompact (C a):=fun a=>
    (hKc a).of_isClosed_subset (hCc a) ((hCW a).trans ((hWK a).trans interior_subset))
  obtain⟨ψ0,a1,a2,a3,-,a5,a6⟩:=zHt (F:=F) m₀ (V:=univ) univ_mem
  let S:Set M:=ψ0.symm '' closedBall 0 (1/2)
  have hsub:closedBall (0:X (Module.finrank ℝ F)) (1/2)⊆ψ0.target:=
    (closedBall_subset_closedBall (by norm_num)).trans a3
  have hS:IsClosed S:=((isCompact_closedBall _ _).image_of_continuousOn
    (ψ0.continuousOn_symm.mono hsub)).isClosed
  let U1:Set M:=ψ0.source∩ψ0 ⁻¹' ball 0 1
  have hU1:IsOpen U1:=ψ0.isOpen_inter_preimage isOpen_ball
  have hSU:S⊆U1:=by
    rintro _ ⟨x,hx,rfl⟩
    refine⟨ψ0.map_target (hsub hx),?_⟩
    show ψ0 (ψ0.symm x)∈ball 0 1
    rw[ψ0.right_inv (hsub hx)]
    exact closedBall_subset_ball (by norm_num) hx
  have hV:∀(a:M) (x:↥(C a \ U1)),W a∩Sᶜ∈𝓝 (x:M):=fun a x=>
    ((hWo a).inter hS.isOpen_compl).mem_nhds ⟨hCW a x.2.1,fun h=>x.2.2 (hSU h)⟩
  choose ψ1 b1 b2 b3 b4 b5 b6 using fun (a:M) (x:↥(C a \ U1))=>zHt (F:=F) (x:M) (hV a x)
  have hfin:∀a,∃t:Finset ↥(C a \ U1),
      C a \ U1⊆ ⋃ x∈t,(ψ1 a x).source∩ψ1 a x ⁻¹' ball 0 1:=by
    intro a
    refine((hCK a).diff hU1).elim_nhds_subcover' (fun x hx=>(ψ1 a ⟨x,hx⟩).source∩ψ1 a ⟨x,hx⟩ ⁻¹' ball 0 1)
      fun x hx=>?_
    refine((ψ1 a ⟨x,hx⟩).isOpen_inter_preimage isOpen_ball).mem_nhds ⟨b1 a ⟨x,hx⟩,?_⟩
    show ψ1 a ⟨x,hx⟩ x∈ball 0 1
    rw[show ψ1 a ⟨x,hx⟩ x=0 from b2 a ⟨x,hx⟩]
    exact mem_ball_self one_pos
  choose t ht using hfin
  let I:=Option (Σ a:M,{x// x∈t a})
  let ψ:I→ OpenPartialHomeomorph M (X (Module.finrank ℝ F)):=fun i=>i.elim ψ0 fun j=>ψ1 j.1 j.2
  have c3:∀i,closedBall 0 3⊆(ψ i).target:=by
    rintro(_ | j)
    exacts [a3,b3 _ _]
  have c5:∀i,ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,X (Module.finrank ℝ F)) ω (ψ i) (ψ i).source:=by
    rintro(_ | j)
    exacts [a5,b5 _ _]
  have c6:∀i,ContMDiffOn 𝓘(ℝ,X (Module.finrank ℝ F)) 𝓘(ℝ,F) ω (ψ i).symm (ψ i).target:=by
    rintro(_ | j)
    exacts [a6,b6 _ _]
  have hN:∀k,{i | ((ψ k).symm '' closedBall 0 3∩(ψ i).symm '' closedBall 0 3).Nonempty}.Finite:=by
    intro k
    have hc:IsCompact ((ψ k).symm '' closedBall 0 3):=
      (isCompact_closedBall _ _).image_of_continuousOn ((ψ k).continuousOn_symm.mono (c3 k))
    have hf:=hWf.finite_nonempty_inter_compact hc
    have hf2:(⋃ a∈{a | (W a∩(ψ k).symm '' closedBall 0 3).Nonempty},
        range fun x:{x// x∈t a}=>(some ⟨a,x⟩:I)).Finite:=
      hf.biUnion fun a _=>finite_range _
    refine(hf2.insert none).subset ?_
    rintro(_ | ⟨a,x⟩) hi
    · exact mem_insert _ _
    · refine mem_insert_of_mem _ (mem_iUnion₂.2 ⟨a,?_,⟨x,rfl⟩⟩)
      obtain⟨p,hp1,hp2⟩:=hi
      exact⟨p,(b4 a x hp2).1,hp1⟩
  have hτ:∀k i,∃G:E (Module.finrank ℝ F)→ E (Module.finrank ℝ F),
      ∀x∈(ψ k).target∩(ψ k).symm ⁻¹' (ψ i).source,
        G (io _ x)=io _ (ψ i ((ψ k).symm x))∧AnalyticAt ℂ G (io _ x):=by
    intro k i
    have ho:=(ψ k).isOpen_inter_preimage_symm (ψ i).open_source
    refine zJz ho (f:=fun x=>ψ i ((ψ k).symm x)) ?_
    rw[←ho.analyticOn_iff_analyticOnNhd]
    refine ContDiffOn.analyticOn (contMDiffOn_iff_contDiffOn.1 ?_)
    exact(c5 i).comp ((c6 k).mono inter_subset_left) inter_subset_right
  choose τ hτ using hτ
  have hmem:∀k i p,p∈(ψ k).source→ p∈(ψ i).source→
      ψ k p∈(ψ k).target∩(ψ k).symm ⁻¹' (ψ i).source:=fun k i p hk hi=>
    ⟨(ψ k).map_source hk,by simpa[(ψ k).left_inv hk] using hi⟩
  let A:zAt (Module.finrank ℝ F) M:=
    { I:=I
      ψ:=ψ
      tgt:=c3
      N:=fun k=>(hN k).toFinset
      hN:=fun k i h=>(hN k).mem_toFinset.2 h
      hN':=fun k i h=>(hN i).mem_toFinset.2 (by
        have:=(hN k).mem_toFinset.1 h
        rwa [mem_ofPred_eq,inter_comm]at this)
      cover:=fun p=>by
        by_cases hp:p∈U1
        · exact⟨none,hp.1,mem_ball_zero_iff.1 hp.2⟩
        · obtain⟨a,ha⟩:=mem_iUnion.1 (hCu.symm ▸ mem_univ p:p∈iUnion C)
          obtain⟨x,hx,h1,h2⟩:=mem_iUnion₂.1 (ht a ⟨ha,hp⟩)
          exact⟨some ⟨a,x,hx⟩,h1,mem_ball_zero_iff.1 h2⟩
      τ:=τ
      τ_real:=fun k i p hk hi=>by
        rw[(hτ k i _ (hmem k i p hk hi)).1,(ψ k).left_inv hk]
      τ_an:=fun k i p hk hi=>(hτ k i _ (hmem k i p hk hi)).2 }
  refine⟨_,A,none,a1,a2,⟨1/2,by norm_num,?_⟩,fun k=>⟨c5 k,c6 k⟩⟩
  rintro(_ | ⟨a,x⟩) hi p hp hp2 hpi
  · exact absurd rfl hi
  · by_contra hle
    refine(b4 a x ⟨ψ1 a x p,?_,(ψ1 a x).left_inv hpi⟩).2 ⟨ψ0 p,?_,ψ0.left_inv hp⟩
    · have:‖ψ1 a x p‖≤ 2:=not_lt.1 hle
      simpa using this.trans (by norm_num)
    · have:‖ψ0 p‖< 1/2:=hp2
      simpa using this.le
end
lemma target :
 ∀(E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 (M:Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ω M]
 (m₀:M)(ξ:TangentSpace 𝓘(ℝ,E) m₀→L[ℝ] ℝ),
 ∃θ:M→ ℝ,ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ω θ∧mvfderiv 𝓘(ℝ,E) θ m₀=ξ:=by
 intro F _ _ _ M _ _ _ _ _ m₀ ξ
 obtain⟨n,A,k0,hm,h0,hiso,hsm⟩:=zKc (F:=F) m₀
 have hD:(A.ψ k0).MDifferentiable 𝓘(ℝ,F) 𝓘(ℝ,X n):=
  ⟨(hsm k0).1.mdifferentiableOn (by simp),(hsm k0).2.mdifferentiableOn (by simp)⟩
 let T':X n→L[ℝ] F:=mfderiv 𝓘(ℝ,X n) 𝓘(ℝ,F) (A.ψ k0).symm (A.ψ k0 m₀)
 let ξ':F→L[ℝ] ℝ:=ξ
 obtain⟨θ,h1,h2,h3⟩:=A.main k0 hm h0 hiso (ξ'.comp T')
 choose κ hκ hκ1 using A.cover
 let θ':M→ ℝ:=fun p=>(θ (κ p) (io n (A.ψ (κ p) p))).re
 let g:A.I→ X n→ ℝ:=fun k x=>(θ k (io n x)).re
 have hg:∀k x,‖x‖< 2→ HasFDerivAt (g k)
   (Complex.reCLM.comp (((fderiv ℂ (θ k) (io n x)).restrictScalars ℝ).comp (io n))) x∧
   ContDiffAt ℝ ω (g k) x:=by
  intro k x hx
  refine⟨Complex.reCLM.hasFDerivAt.comp x
   (((h1 k x hx).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x (io n).hasFDerivAt),?_⟩
  exact Complex.reCLM.contDiff.contDiffAt.comp x
   ((((h1 k x hx).contDiffAt (n:=ω)).restrict_scalars ℝ).comp x (io n).contDiff.contDiffAt)
 have hev:∀k p,p∈(A.ψ k).source→ ‖A.ψ k p‖< 2→ θ' =ᶠ[𝓝 p] fun p'=>g k (A.ψ k p'):=by
  intro k p hp hp2
  filter_upwards[(A.ψ k).open_source.mem_nhds hp,
   ((A.ψ k).continuousAt hp).norm.eventually (gt_mem_nhds hp2)]with p' a1 a2
  exact congrArg Complex.re (h2 k (κ p') p' a1 (hκ p') a2 ((hκ1 p').trans one_lt_two))
 refine⟨θ',fun p=>?_,?_⟩
 ·have hp2:=(hκ1 p).trans one_lt_two
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (hev _ p (hκ p) hp2)
  exact(hg _ _ hp2).2.contMDiffAt.comp p
   ((hsm (κ p)).1.contMDiffAt ((A.ψ (κ p)).open_source.mem_nhds (hκ p)))
 ·have h02:‖A.ψ k0 m₀‖< 2:=by rw[h0]; simp
  have hd1:MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,X n) (A.ψ k0) m₀:=hD.mdifferentiableAt hm
  have hd2:=(hg k0 _ h02).1.hasMFDerivAt.comp m₀ hd1.hasMFDerivAt
  have hd3:=(hd2.congr_of_eventuallyEq (hev k0 m₀ hm h02)).mfderiv
  have hs:=hD.symm_comp_deriv hm
  ext v
  have hs':=congrArg (fun T:TangentSpace 𝓘(ℝ,F) m₀→L[ℝ] TangentSpace 𝓘(ℝ,F) m₀=>T v) hs
  have h4:=h3 (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,X n) (A.ψ k0) m₀ v)
  have h5:T' (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,X n) (A.ψ k0) m₀ v)=v:=hs'
  have h6:(ξ'.comp T') (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,X n) (A.ψ k0) m₀ v)=ξ v:=congrArg ξ' h5
  have h7:fderiv ℂ (θ k0) 0=fderiv ℂ (θ k0) (io n (A.ψ k0 m₀)):=by rw[h0,map_zero]
  rw[h7]at h4
  refine Eq.trans ?_ (h4.trans h6)
  unfold mvfderiv
  rw[hd3]
  rfl
end GA
end
theorem OMA.solution : type_of% @OMA.S_mo_499165.main := @GA.target
