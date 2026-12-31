import OMAReductions.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

section
open Set Filter Topology Metric OMA.S_mo_395834
open scoped NNReal
namespace Astra3OriginalPlaneAperture
noncomputable section
/- Reused from @damred's exact already merged f49f985db83a68105041315620e5f404415589dc geometric reduction, only the seven genuine supporting planar open-embedding lemmas. Local namespace avoids any sibling import dependency. -/
theorem realStockTurn_full_coordinate :
  let realStockTurn(s:ℝ):Plane:=Complex.orthonormalBasisOneI.repr (circleMap 0 1 (2*Real.pi*s-Real.pi))
  Continuous realStockTurn ∧ Function.Periodic realStockTurn 1 ∧
    (∀s,‖ realStockTurn s‖=1) ∧ (∀u:Plane,‖u‖=1  →  ∃s∈Icc (0:ℝ) 1,realStockTurn s=u) ∧
    ∀s t:ℝ,|s-t|<1 → realStockTurn s= realStockTurn t → s=t := by
  classical
  dsimp only
  let realStockTurn(s:ℝ):Plane:=Complex.orthonormalBasisOneI.repr (circleMap 0 1 (2*Real.pi*s-Real.pi))
  change Continuous realStockTurn ∧ Function.Periodic realStockTurn 1 ∧
        (∀s,‖ realStockTurn s‖=1) ∧ (∀u:Plane,‖u‖=1  →  ∃s∈Icc (0:ℝ) 1,realStockTurn s=u) ∧
        ∀s t:ℝ,|s-t|<1 → realStockTurn s= realStockTurn t → s=t
  let e:=Complex.orthonormalBasisOneI.repr
  have pp:0<2*Real.pi:=by positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold realStockTurn;apply e.continuous.comp;unfold circleMap;fun_prop
  · intro s;unfold realStockTurn
    rw [show 2*Real.pi*(s+1)-Real.pi=(2*Real.pi*s-Real.pi)+2*Real.pi by ring,periodic_circleMap]
  · intro s;unfold realStockTurn;rw [e.norm_map]
    have q:=circleMap_mem_sphere (0:ℂ) (show (0:ℝ)≤1 by norm_num) (2*Real.pi*s-Real.pi)
    simpa [Metric.mem_sphere,dist_zero_right] using q
  · intro u n;let z:=e.symm u
    have zu:e z=u:=e.apply_symm_apply _
    have zn:‖z‖=1:=by rw [←e.norm_map z,zu];exact n
    let s:ℝ:=(z.arg+Real.pi)/(2*Real.pi)
    have sn:s∈Icc (0:ℝ) 1:=⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg z]) pp.le,
      (div_le_one pp).mpr (by linarith [Complex.arg_le_pi z])⟩
    have ang:2*Real.pi*s-Real.pi=z.arg:=by dsimp [s];field_simp;ring
    have ez:=Complex.norm_mul_exp_arg_mul_I z
    rw [zn,Complex.ofReal_one,one_mul] at ez
    refine ⟨s,sn,?_⟩;change e (circleMap 0 1 (2*Real.pi*s-Real.pi))=u
    rw [ang,←zu];apply congrArg e;simpa only [circleMap,Complex.ofReal_one,zero_add,one_mul] using ez
  · intro s t st same
    have old:=e.injective same
    have dif: |(2*Real.pi*s-Real.pi)-(2*Real.pi*t-Real.pi)|<2*Real.pi:=by
      rw [show (2*Real.pi*s-Real.pi)-(2*Real.pi*t-Real.pi)=2*Real.pi*(s-t) by ring,abs_mul,abs_of_pos pp]
      nlinarith only [mul_lt_mul_of_pos_left st pp]
    have ang:=eq_of_circleMap_eq (by norm_num : (1:ℝ)≠0) dif old
    have zz:(2*Real.pi)*(s-t)=0:=by linarith only [ang]
    exact sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_left pp.ne')

theorem a_nonzero_material_vector_homotopy_transports_its_logarithm
    {X:Type*}[TopologicalSpace X](H:C(Time×X,ℂ))(nz:∀z,H z≠0)
    (A:C(X,ℂ))(first:∀x,Complex.exp (A x)=H (0,x)) : ∃B:C(X,ℂ),∀x,Complex.exp (B x)=H (1,x) := by
  classical
  let G:C(Time×X,{z:ℂ // z≠0}):=⟨fun u=>⟨H u,nz u⟩,H.continuous.subtype_mk _⟩
  let cov:=Complex.isCoveringMap_exp
  have base(x:X):G (0,x)=(⟨Complex.exp (A x),Complex.exp_ne_zero _⟩:{z:ℂ // z≠0}):=Subtype.ext (first x).symm
  let L:=cov.liftHomotopy G A base
  let B:=fun x:X=>L (1,x)
  have bc:Continuous B:=L.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨⟨B,bc⟩,?_⟩;intro x
  have eq:=congrFun (cov.liftHomotopy_lifts G A base) (1,x)
  exact congrArg Subtype.val eq

theorem round_material_disk_rim_and_outside_are_connected : IsPreconnected (closedBall (0:Plane) 1) ∧ IsConnected (sphere (0:Plane) 1)
      ∧ IsPreconnected (closedBall (0:Plane) 1)ᶜ := by
  classical
  let realStockTurn(s:ℝ):Plane:=Complex.orthonormalBasisOneI.repr (circleMap 0 1 (2*Real.pi*s-Real.pi))
  obtain ⟨turn,_,norms,sur,_⟩:=realStockTurn_full_coordinate
  let c:Time→Plane:=fun t=>realStockTurn t.val
  have cc:Continuous c:=turn.comp continuous_subtype_val
  have cr:range c=sphere (0:Plane) 1:=by
    ext x;constructor
    · rintro ⟨t,rfl⟩;exact mem_sphere.mpr (by rw [dist_zero_right];exact norms t.val)
    · intro h;obtain ⟨t,tm,eq⟩:=sur x (by simpa using mem_sphere.mp h)
      exact ⟨⟨t,tm⟩,eq⟩
  let g:Time×↥(Ioi (1:ℝ))→Plane:=fun z=>z.2.val • c z.1
  have gc:Continuous g:=(continuous_subtype_val.comp continuous_snd).smul (cc.comp continuous_fst)
  have gr:range g=(closedBall (0:Plane) 1)ᶜ:=by
    ext x;constructor
    · rintro ⟨⟨t,r⟩,rfl⟩;change ¬dist (r.val • c t) 0≤1
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (lt_trans zero_lt_one r.property)]
      change ¬r.val*‖realStockTurn t.val‖≤1
      rw [norms,mul_one];exact not_le.mpr r.property
    · intro h
      have n:1<‖x‖:=by have hh:=not_le.mp (show ¬dist x 0≤1 from h);simpa using hh
      have nz:‖x‖≠0:=(lt_trans zero_lt_one n).ne'
      let u:Plane:=‖x‖⁻¹ • x
      have un:‖u‖=1:=by simp [u,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),nz]
      obtain ⟨t,tm,eq⟩:=sur u un
      refine ⟨(⟨t,tm⟩,⟨‖x‖,n⟩),?_⟩
      change ‖x‖ • realStockTurn t=x
      have h:realStockTurn t=u:=eq
      rw [h];simp [u,smul_smul,nz]
  refine ⟨isPreconnected_closedBall,cr ▸ isConnected_range cc,?_⟩
  letI : PreconnectedSpace (Ioi (1:ℝ)):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  rw [←gr];exact isPreconnected_range gc

theorem stockMarkAntipode_twice :
  let stockPlaneUnitRim:=↥(sphere (0:Plane) 1)
  let stockMarkAntipode:C(stockPlaneUnitRim,stockPlaneUnitRim):=
    ⟨fun z=>⟨-z.val,by simpa only [mem_sphere,dist_zero_right,norm_neg] using z.property⟩,
      by apply Continuous.subtype_mk;exact continuous_subtype_val.neg⟩
  ∀ (z:stockPlaneUnitRim), stockMarkAntipode (stockMarkAntipode z)=z := by
  classical
  dsimp only
  intro z
  let stockPlaneUnitRim:=↥(sphere (0:Plane) 1)
  let stockMarkAntipode:C(stockPlaneUnitRim,stockPlaneUnitRim):=
    ⟨fun z=>⟨-z.val,by simpa only [mem_sphere,dist_zero_right,norm_neg] using z.property⟩,
      by apply Continuous.subtype_mk;exact continuous_subtype_val.neg⟩
  change stockMarkAntipode (stockMarkAntipode z)=z
  apply Subtype.ext;exact neg_neg z.val

theorem an_odd_nowhere_vanishing_true_material_circle_reading_has_no_continuous_logarithm :
  let stockPlaneUnitRim:=↥(sphere (0:Plane) 1)
  let stockMarkAntipode:C(stockPlaneUnitRim,stockPlaneUnitRim):=
    ⟨fun z=>⟨-z.val,by simpa only [mem_sphere,dist_zero_right,norm_neg] using z.property⟩,
      by apply Continuous.subtype_mk;exact continuous_subtype_val.neg⟩
  ∀ (F:stockPlaneUnitRim→ℂ)(non:∀z,F z≠0)(odd:∀z,F (stockMarkAntipode z) = -F z), ¬∃L:C(stockPlaneUnitRim,ℂ),∀z,Complex.exp (L z)=F z := by
  classical
  dsimp only
  intro F non odd
  let stockPlaneUnitRim:=↥(sphere (0:Plane) 1)
  let stockMarkAntipode:C(stockPlaneUnitRim,stockPlaneUnitRim):=
    ⟨fun z=>⟨-z.val,by simpa only [mem_sphere,dist_zero_right,norm_neg] using z.property⟩,
      by apply Continuous.subtype_mk;exact continuous_subtype_val.neg⟩
  change ¬∃L:C(stockPlaneUnitRim,ℂ),∀z,Complex.exp (L z)=F z
  rintro ⟨L,ex⟩
  let d(z:stockPlaneUnitRim):ℝ:=(L z).im-(L (stockMarkAntipode z)).im
  have ct:Continuous d:=(Complex.continuous_im.comp L.continuous).sub
    (Complex.continuous_im.comp (L.continuous.comp stockMarkAntipode.continuous))
  have neg(z:stockPlaneUnitRim):d (stockMarkAntipode z) = -d z:=by dsimp only [d];rw [stockMarkAntipode_twice];ring
  obtain ⟨w,wm⟩:=round_material_disk_rim_and_outside_are_connected.2.1.nonempty
  let p:stockPlaneUnitRim:=⟨w,wm⟩
  letI:PreconnectedSpace stockPlaneUnitRim:=Subtype.preconnectedSpace round_material_disk_rim_and_outside_are_connected.2.1.isPreconnected
  have z0:(0:ℝ)∈range d:=by
    rcases le_total (d p) 0 with l|r
    · exact intermediate_value_univ p (stockMarkAntipode p) ct ⟨l,by rw [neg];linarith⟩
    · exact intermediate_value_univ (stockMarkAntipode p) p ct ⟨by rw [neg];linarith,r⟩
  obtain ⟨z,eq⟩:=z0
  let a:=L z-L (stockMarkAntipode z)
  have im:a.im=0:=eq
  have ar:a=(a.re:ℂ):=by apply Complex.ext <;>simp [im]
  have val:Complex.exp a=-1:=by
    rw [show a=L z-L (stockMarkAntipode z) by rfl,Complex.exp_sub,ex,ex,odd]
    field_simp [non z]
  have re:=congrArg Complex.re val
  rw [ar,Complex.exp_ofReal_re] at re
  norm_num at re
  linarith [Real.exp_pos a.re]

theorem an_actual_injective_planar_stock_disk_has_a_positive_separation_between_every_rim_mark_and_its_whole_opposite_radius :
  let stockPlaneUnitDisk:=↥(closedBall (0:Plane) 1)
  let stockPlaneUnitRim:=↥(sphere (0:Plane) 1)
  let stockRimToModelDisk:C(stockPlaneUnitRim,stockPlaneUnitDisk):=
    ⟨fun x=>⟨x.val,sphere_subset_closedBall x.property⟩,continuous_subtype_val.subtype_mk _⟩
  let genuineNegativeRadialDiskRay:C(Time×stockPlaneUnitRim,stockPlaneUnitDisk):=
    ⟨fun u=>⟨-(u.1.val • u.2.val),by
      apply mem_closedBall.mpr;rw [dist_zero_right,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg u.1.property.1]
      have hz:‖u.2.val‖=1:=by simpa only [dist_zero_right] using mem_sphere.mp u.2.property
      rw [hz,mul_one];exact u.1.property.2⟩,
      by apply Continuous.subtype_mk;exact ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).neg⟩
  ∀ (f:C(stockPlaneUnitDisk,Plane))(inj:Function.Injective f), ∃δ:ℝ,0<δ ∧ ∀u:Time×stockPlaneUnitRim,δ≤dist (f (stockRimToModelDisk u.2)) (f (genuineNegativeRadialDiskRay u)) := by
  classical
  dsimp only
  intro f inj
  let stockPlaneUnitDisk:=↥(closedBall (0:Plane) 1)
  let stockPlaneUnitRim:=↥(sphere (0:Plane) 1)
  let stockRimToModelDisk:C(stockPlaneUnitRim,stockPlaneUnitDisk):=
    ⟨fun x=>⟨x.val,sphere_subset_closedBall x.property⟩,continuous_subtype_val.subtype_mk _⟩
  let genuineNegativeRadialDiskRay:C(Time×stockPlaneUnitRim,stockPlaneUnitDisk):=
    ⟨fun u=>⟨-(u.1.val • u.2.val),by
      apply mem_closedBall.mpr;rw [dist_zero_right,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg u.1.property.1]
      have hz:‖u.2.val‖=1:=by simpa only [dist_zero_right] using mem_sphere.mp u.2.property
      rw [hz,mul_one];exact u.1.property.2⟩,
      by apply Continuous.subtype_mk;exact ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).neg⟩
  change ∃δ:ℝ,0<δ ∧ ∀u:Time×stockPlaneUnitRim,δ≤dist (f (stockRimToModelDisk u.2)) (f (genuineNegativeRadialDiskRay u))
  let z(u:Time×stockPlaneUnitRim):=dist (f (stockRimToModelDisk u.2)) (f (genuineNegativeRadialDiskRay u))
  have ct:Continuous z:=(f.continuous.comp (stockRimToModelDisk.continuous.comp continuous_snd)).dist (f.continuous.comp genuineNegativeRadialDiskRay.continuous)
  have pos(u:Time×stockPlaneUnitRim):0<z u:=by
    apply dist_pos.mpr;intro same
    have e:=congrArg Subtype.val (inj same)
    change u.2.val = -(u.1.val • u.2.val) at e
    have zero:(1+u.1.val) • u.2.val=0:=by rw [add_smul,one_smul];exact eq_neg_iff_add_eq_zero.mp e
    have non:1+u.1.val≠0:=by linarith [u.1.property.1]
    have bad:u.2.val=0:=(smul_eq_zero.mp zero).resolve_left non
    have hz:=mem_sphere.mp u.2.property
    rw [bad,dist_self] at hz;norm_num at hz
  obtain ⟨w,wm⟩:=round_material_disk_rim_and_outside_are_connected.2.1.nonempty
  letI:CompactSpace stockPlaneUnitRim:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have ne:(univ:Set (Time×stockPlaneUnitRim)).Nonempty:=⟨(0,⟨w,wm⟩),mem_univ _⟩
  obtain ⟨u,_,low⟩:=isCompact_univ.exists_isMinOn ne ct.continuousOn
  exact ⟨z u,pos u,fun v=>low (mem_univ v)⟩

theorem the_whole_aperture_of_an_arbitrary_genuinely_embedded_planar_material_disk_contains_a_positive_open_ball_about_its_marked_center :
  let stockPlaneUnitDisk:=↥(closedBall (0:Plane) 1)
  ∀ (f:C(stockPlaneUnitDisk,Plane))(inj:Function.Injective f), ∃δ:ℝ,0<δ ∧ ball (f (⟨0,mem_closedBall_self zero_le_one⟩:stockPlaneUnitDisk)) δ⊆range f := by
  classical
  dsimp only
  intro f inj
  let stockPlaneUnitDisk:=↥(closedBall (0:Plane) 1)
  let stockPlaneUnitRim:=↥(sphere (0:Plane) 1)
  let stockRimToModelDisk:C(stockPlaneUnitRim,stockPlaneUnitDisk):=
    ⟨fun x=>⟨x.val,sphere_subset_closedBall x.property⟩,continuous_subtype_val.subtype_mk _⟩
  let stockMarkAntipode:C(stockPlaneUnitRim,stockPlaneUnitRim):=
    ⟨fun z=>⟨-z.val,by simpa only [mem_sphere,dist_zero_right,norm_neg] using z.property⟩,
      by apply Continuous.subtype_mk;exact continuous_subtype_val.neg⟩
  let genuineNegativeRadialDiskRay:C(Time×stockPlaneUnitRim,stockPlaneUnitDisk):=
    ⟨fun u=>⟨-(u.1.val • u.2.val),by
      apply mem_closedBall.mpr;rw [dist_zero_right,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg u.1.property.1]
      have hz:‖u.2.val‖=1:=by simpa only [dist_zero_right] using mem_sphere.mp u.2.property
      rw [hz,mul_one];exact u.1.property.2⟩,
      by apply Continuous.subtype_mk;exact ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).neg⟩
  change ∃δ:ℝ,0<δ ∧ ball (f (⟨0,mem_closedBall_self zero_le_one⟩:stockPlaneUnitDisk)) δ⊆range f
  let c:stockPlaneUnitDisk:=⟨0,mem_closedBall_self zero_le_one⟩
  let E:=Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨δ,dp,sep⟩:=an_actual_injective_planar_stock_disk_has_a_positive_separation_between_every_rim_mark_and_its_whole_opposite_radius f inj
  refine ⟨δ,dp,?_⟩;intro y close
  by_contra miss
  let K:=closedBall (0:Plane) 1
  letI:ContractibleSpace K:=(convex_closedBall (0:Plane) (1:ℝ)).contractibleSpace ⟨0,c.property⟩
  letI:LocallyPathConnectedSpace K:=(convex_closedBall (0:Plane) (1:ℝ)).locallyPathConnectedSpace
  let F:C(stockPlaneUnitDisk,ℂ):=⟨fun p=>E (f p-y),E.continuous.comp (f.continuous.sub continuous_const)⟩
  have nz(p:stockPlaneUnitDisk):F p≠0:=by
    intro eq;exact miss ⟨p,sub_eq_zero.mp (E.injective (eq.trans (map_zero E).symm))⟩
  obtain ⟨V,⟨_,lift⟩,_⟩:=Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F (Complex.exp_log (nz c)) (fun p=>nz p)
  let d(u:Time×stockPlaneUnitRim):Plane:=f (stockRimToModelDisk u.2)-f (genuineNegativeRadialDiskRay u)
  have cd:Continuous d:=(f.continuous.comp (stockRimToModelDisk.continuous.comp continuous_snd)).sub (f.continuous.comp genuineNegativeRadialDiskRay.continuous)
  let Z:C(Time×stockPlaneUnitRim,ℂ):=⟨fun u=>E (d u+(1-u.1.val) • (f c-y)),
    E.continuous.comp (cd.add ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const))⟩
  have non(u:Time×stockPlaneUnitRim):Z u≠0:=by
    intro eq
    have zero:d u+(1-u.1.val)•(f c-y)=0:=E.injective (eq.trans (map_zero E).symm)
    have de:d u= -((1-u.1.val)•(f c-y)):=eq_neg_iff_add_eq_zero.mpr zero
    have lo:=sep u
    rw [dist_eq_norm] at lo;change δ≤‖d u‖ at lo
    rw [de,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [u.1.property.2])] at lo
    have yc:‖f c-y‖<δ:=by rw [←dist_eq_norm,dist_comm];exact close
    exact (not_le_of_gt yc) (lo.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith [u.1.property.1])))
  have r0(z:stockPlaneUnitRim):genuineNegativeRadialDiskRay (0,z)=c:=by apply Subtype.ext;change -((0:ℝ) • z.val)=0;simp
  have r1(z:stockPlaneUnitRim):genuineNegativeRadialDiskRay (1,z)=stockRimToModelDisk (stockMarkAntipode z):=by
    apply Subtype.ext;change -((1:ℝ) • z.val)= -z.val;simp
  let A:=V.comp stockRimToModelDisk
  have start(z:stockPlaneUnitRim):Complex.exp (A z)=Z (0,z):=by
    have e:=congrFun lift (stockRimToModelDisk z)
    change Complex.exp (V (stockRimToModelDisk z))=E (f (stockRimToModelDisk z)-y) at e
    change Complex.exp (V (stockRimToModelDisk z))=E ((f (stockRimToModelDisk z)-f (genuineNegativeRadialDiskRay (0,z)))+(1-(0:ℝ)) • (f c-y))
    rw [r0,sub_zero,one_smul];convert e using 2 <;>abel
  let B(z:stockPlaneUnitRim):ℂ:=E (f (stockRimToModelDisk z)-f (stockRimToModelDisk (stockMarkAntipode z)))
  have final(z:stockPlaneUnitRim):Z (1,z)=B z:=by
    change E ((f (stockRimToModelDisk z)-f (genuineNegativeRadialDiskRay (1,z)))+(1-(1:ℝ)) • (f c-y))=_
    rw [r1,sub_self,zero_smul,add_zero]
  have od(z:stockPlaneUnitRim):B (stockMarkAntipode z) = -B z:=by
    dsimp only [B];rw [stockMarkAntipode_twice,←map_neg,neg_sub]
  obtain ⟨L,exactOn⟩:=a_nonzero_material_vector_homotopy_transports_its_logarithm Z non A start
  exact an_odd_nowhere_vanishing_true_material_circle_reading_has_no_continuous_logarithm B
    (fun z=>final z ▸ non (1,z)) od ⟨L,fun z=>(exactOn z).trans (final z)⟩

theorem every_injective_continuous_drawing_of_an_open_original_planar_material_set_into_the_plane_is_a_genuine_open_embedding
    {U:Set Plane}(uo:IsOpen U)(f:C(↥U,Plane))(inj:Function.Injective f) : Topology.IsOpenEmbedding f := by
  classical
  let stockPlaneUnitDisk:=↥(closedBall (0:Plane) 1)
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap f.continuous inj
  intro S so;apply Metric.isOpen_iff.mpr
  rintro _ ⟨p,hp,rfl⟩
  let T: Set Plane:=Subtype.val '' S
  have top:IsOpen T:=uo.isOpenMap_subtype_val _ so
  have pin:p.val∈T:=⟨p,hp,rfl⟩
  obtain ⟨r,rp,room⟩:=Metric.isOpen_iff.mp top p.val pin
  let t:=r/2;have tp:0<t:=half_pos rp
  let a(q:stockPlaneUnitDisk):Plane:=p.val+t • q.val
  have arc(q:stockPlaneUnitDisk):a q∈T:=by
    apply room;change dist (p.val+t • q.val) p.val<r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos tp]
    have b:‖q.val‖≤1:=by simpa only [dist_zero_right] using mem_closedBall.mp q.property
    exact (mul_le_of_le_one_right tp.le b).trans_lt (by dsimp [t];linarith)
  have incl:T⊆U:=by rintro x ⟨q,hq,rfl⟩;exact q.property
  let A:C(stockPlaneUnitDisk,↥U):=⟨fun q=>⟨a q,incl (arc q)⟩,
    by apply Continuous.subtype_mk; change Continuous (fun q:stockPlaneUnitDisk=>p.val+t • q.val);fun_prop⟩
  have src:Function.Injective A:=by
    intro x y eq;have val:=congrArg Subtype.val eq
    change p.val+t • x.val=p.val+t • y.val at val
    have d:=add_left_cancel val
    exact Subtype.ext ((smul_right_injective _ tp.ne') d)
  let F:=f.comp A
  obtain ⟨δ,dp,ins⟩:=the_whole_aperture_of_an_arbitrary_genuinely_embedded_planar_material_disk_contains_a_positive_open_ball_about_its_marked_center F (inj.comp src)
  have center:A (⟨0,mem_closedBall_self zero_le_one⟩:stockPlaneUnitDisk)=p:=by apply Subtype.ext;change p.val+t • 0=p.val;simp
  refine ⟨δ,dp,?_⟩;intro z hz
  obtain ⟨w,zw⟩:=ins (by change z∈ball (f (A _)) δ;rw [center];exact hz)
  obtain ⟨q,qs,eq⟩:=arc w
  refine ⟨q,qs,?_⟩
  have id:q=A w:=Subtype.ext eq
  rw [id];exact zw

end
end Astra3OriginalPlaneAperture
end

/-! Faithful finite-affine original-label replacement inside an already charted spatial target disk. For the folded-vessel problem of Nandakumar R, formalized by Vol Case. Credit: @damred. All local components verified privately; this assembled file awaits its exact registered parent merge and ordinary standalone check. -/

/- Source component Dec30CenteredCubeNarrowExactJoinedPage00V1; verified SHA256 ddda44998b63c03d77439292002c007116dc5ab3f515774cca1fd6c581c00a53. -/
section
section
open Set Metric Topology Polynomial 
namespace GenuineControlledDiskTaming
noncomputable section

abbrev RawCoordinatePair := ℝ×ℝ
abbrev SpatialCoordinateTriple := (ℝ×ℝ)×ℝ

def rawStockFirst:RawCoordinatePair:=(1,0)
def rawStockSecond:RawCoordinatePair:=(0,1)
def physicalStockVertical:SpatialCoordinateTriple:=((0,0),1)

def stockTripleDet {R:Type*}[CommRing R] (u v w:(R×R)×R):R:=
 u.1.1*(v.1.2*w.2-v.2*w.1.2)-u.1.2*(v.1.1*w.2-v.2*w.1.1)+u.2*(v.1.1*w.1.2-v.1.2*w.1.1)

def stockGraphTilt(s:ℝ):RawCoordinatePair→ₗ[ℝ]SpatialCoordinateTriple:=
 (LinearMap.id).prod (s • (LinearMap.fst ℝ ℝ ℝ)+s^2 • (LinearMap.snd ℝ ℝ ℝ))

theorem graphTilt_read(s:ℝ)(x:RawCoordinatePair):
 stockGraphTilt s x=(x,s*x.1+s^2*x.2):=rfl

theorem raw_coordinate_pair_expansion(x:RawCoordinatePair):
 x=x.1 • rawStockFirst+x.2 • rawStockSecond:=by
 ext <;>simp [rawStockFirst,rawStockSecond]

theorem original_raw_linear_map_expansion(L:RawCoordinatePair→ₗ[ℝ]SpatialCoordinateTriple)(x:RawCoordinatePair):
 L x=x.1 • L rawStockFirst+x.2 • L rawStockSecond:=by
 calc L x=L (x.1 • rawStockFirst+x.2 • rawStockSecond):=congrArg L (raw_coordinate_pair_expansion x)
   _=_:=by rw [map_add,map_smul,map_smul]

theorem graphTilt_det(s:ℝ)(d:SpatialCoordinateTriple):
 stockTripleDet (stockGraphTilt s rawStockFirst) (stockGraphTilt s rawStockSecond) d=
 d.2-s*d.1.1-s^2*d.1.2:=by
 rw [graphTilt_read,graphTilt_read]
 simp [stockTripleDet,rawStockFirst,rawStockSecond];ring

/-- Nongeneric normal planes for any one nonzero physical direction form
a finite subset of this one-parameter family of graph planes. -/
theorem finite_exceptional_graph_planes_of_a_nonzero_spatial_direction (d:SpatialCoordinateTriple)(dn:d≠0):
 {s:ℝ|stockTripleDet (stockGraphTilt s rawStockFirst) (stockGraphTilt s rawStockSecond) d=0}.Finite:=by
 let P:ℝ[X]:=C d.2-X*C d.1.1-X^2*C d.1.2
 have pe(s:ℝ):P.eval s=stockTripleDet (stockGraphTilt s rawStockFirst) (stockGraphTilt s rawStockSecond) d:=by
   rw [graphTilt_det];simp [P];ring
 have nz:P≠0:=by
   intro eq
   have e(s:ℝ):d.2-s*d.1.1-s^2*d.1.2=0:=by
     rw [←graphTilt_det,←pe,eq,eval_zero]
   have z1:d.1.1=0:=by nlinarith only [e 0,e 1,e (-1)]
   have z2:d.1.2=0:=by nlinarith only [e 0,e 1,e (-1)]
   have z3:d.2=0:=by nlinarith only [e 0]
   exact dn (Prod.ext (Prod.ext z1 z2) z3)
 exact (Polynomial.finite_setOfPred_isRoot nz).subset (fun s h=>by change P.eval s=0;exact (pe s).trans h)

def stockCoordinateLinePolynomial (u v:SpatialCoordinateTriple):((ℝ[X]×ℝ[X])×ℝ[X]):=
 ((C u.1.1+X*C v.1.1,C u.1.2+X*C v.1.2),C u.2+X*C v.2)

theorem stockTripleDet_quadratic_leading (u v a b d:SpatialCoordinateTriple):
 stockTripleDet (u+a) (v+b) d+stockTripleDet (u-a) (v-b) d-
 2*stockTripleDet u v d=2*stockTripleDet a b d:=by
 simp [stockTripleDet];ring

/-- Once a graph plane is transverse to a prescribed direction, adding
a scalar multiple of its two columns to any original spatial linear
drawing fails that transversality for only finitely many scalars. -/
theorem finite_exceptional_scales_of_a_linear_graph_plane_perturbation_against_a_transverse_spatial_direction
 (u v a b d:SpatialCoordinateTriple)(nonzero:stockTripleDet a b d≠0):
 {t:ℝ|stockTripleDet (u+t • a) (v+t • b) d=0}.Finite:=by
 let P:ℝ[X]:=stockTripleDet (stockCoordinateLinePolynomial u a)
   (stockCoordinateLinePolynomial v b) (stockCoordinateLinePolynomial d 0)
 have ev(t:ℝ):P.eval t=stockTripleDet (u+t • a) (v+t • b) d:=by
   simp [P,stockTripleDet,stockCoordinateLinePolynomial];ring
 have nz:P≠0:=by
   intro z
   have eq(t:ℝ):stockTripleDet (u+t • a) (v+t • b) d=0:=by rw [←ev,z,eval_zero]
   have e0:stockTripleDet u v d=0:=by simpa using eq 0
   have e1:stockTripleDet (u+a) (v+b) d=0:=by simpa using eq 1
   have en:stockTripleDet (u-a) (v-b) d=0:=by simpa [sub_eq_add_neg] using eq (-1)
   have h:=stockTripleDet_quadratic_leading u v a b d
   rw [e0,e1,en] at h
   exact nonzero (by linarith)
 exact (Polynomial.finite_setOfPred_isRoot nz).subset (fun t h=>by change P.eval t=0;exact (ev t).trans h)

/-- A single arbitrarily small affine tilt simultaneously puts every
original finite affine linear carrier plane transverse to every
prescribed nonzero spatial direction. No separate perturbation of
each material piece, and no discontinuity at its seams. -/
theorem one_common_arbitrarily_small_graph_tilt_puts_every_original_finite_linear_bank_transverse_to_every_finite_nonzero_direction
 {I J:Type*}[Finite I][Finite J](A:I→RawCoordinatePair→ₗ[ℝ]SpatialCoordinateTriple)
 (d:J→SpatialCoordinateTriple)(dn:∀j,d j≠0)(ε:ℝ)(ep:0<ε):
 ∃s t:ℝ,0<s∧s<1∧0<t∧t<ε∧
 ∀i j,stockTripleDet ((A i+t • stockGraphTilt s) rawStockFirst)
  ((A i+t • stockGraphTilt s) rawStockSecond) (d j)≠0:=by
 classical
 let bad(j:J):Set ℝ:={s|stockTripleDet (stockGraphTilt s rawStockFirst) (stockGraphTilt s rawStockSecond) (d j)=0}
 have bf:(⋃j:J,bad j).Finite:=Set.finite_iUnion (fun j=>finite_exceptional_graph_planes_of_a_nonzero_spatial_direction _ (dn j))
 obtain ⟨s,sin,safe⟩:=Set.not_subset.mp (show ¬(Ioo (0:ℝ) 1)⊆⋃j:J,bad j from fun sub=>Set.Ioo_infinite (by norm_num: (0:ℝ)<1) (bf.subset sub))
 have good(j:J):stockTripleDet (stockGraphTilt s rawStockFirst) (stockGraphTilt s rawStockSecond) (d j)≠0:=by
   intro e;exact safe (Set.mem_iUnion.mpr ⟨j,e⟩)
 let badscale(k:I×J):Set ℝ:={t|stockTripleDet
   (A k.1 rawStockFirst+t • stockGraphTilt s rawStockFirst)
   (A k.1 rawStockSecond+t • stockGraphTilt s rawStockSecond) (d k.2)=0}
 have bsf:(⋃k:I×J,badscale k).Finite:=Set.finite_iUnion (fun k=>
   finite_exceptional_scales_of_a_linear_graph_plane_perturbation_against_a_transverse_spatial_direction _ _ _ _ _ (good k.2))
 obtain ⟨t,tin,guard⟩:=Set.not_subset.mp (show ¬(Ioo (0:ℝ) ε)⊆⋃k:I×J,badscale k from fun sub=>Set.Ioo_infinite ep (bsf.subset sub))
 refine ⟨s,t,sin.1,sin.2,tin.1,tin.2,?_⟩
 intro i j h
 exact guard (Set.mem_iUnion.mpr ⟨(i,j),h⟩)
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology Polynomial
namespace GenuineControlledDiskTaming
noncomputable section

def originalRawLine (v:RawCoordinatePair×ℝ):Set RawCoordinatePair:=
 {x|v.1.1*x.1+v.1.2*x.2=v.2}
def originalRawLineBook(S:Finset (RawCoordinatePair×ℝ)):Set RawCoordinatePair:=
 ⋃v:↥S,originalRawLine v.val

theorem finite_exceptional_parabolic_moves_through_a_proper_raw_line
 (v:RawCoordinatePair×ℝ)(nz:v.1≠0)(x:RawCoordinatePair):
 {t:ℝ|x+(t,t^2)∈originalRawLine v}.Finite:=by
 let P:ℝ[X]:=C (v.1.1*x.1+v.1.2*x.2-v.2)+X*C v.1.1+X^2*C v.1.2
 have ev(t:ℝ):P.eval t=v.1.1*(x.1+t)+v.1.2*(x.2+t^2)-v.2:=by
   simp [P];ring
 have ne:P≠0:=by
   intro z
   have e(t:ℝ):v.1.1*(x.1+t)+v.1.2*(x.2+t^2)-v.2=0:=by rw [←ev,z,eval_zero]
   have a:v.1.1=0:=by nlinarith only [e 0,e 1,e (-1)]
   have b:v.1.2=0:=by nlinarith only [e 0,e 1,e (-1)]
   exact nz (Prod.ext a b)
 exact (Polynomial.finite_setOfPred_isRoot ne).subset (fun t h=>by
   change P.eval t=0
   rw [ev]
   exact sub_eq_zero.mpr h)

/-- The finite line skeleton is closed with dense open complement.
Density is a direct finite-polynomial argument on arbitrarily small
parabolic raw shifts; it does not depend on a triangulation. -/
theorem every_finite_book_of_proper_original_raw_lines_is_closed_and_has_dense_open_complement
 (S:Finset (RawCoordinatePair×ℝ))(nz:∀v∈S,v.1≠0):
 IsClosed (originalRawLineBook S)∧Dense (originalRawLineBook S)ᶜ:=by
 classical
 constructor
 · apply isClosed_iUnion_of_finite
   intro v
   exact isClosed_eq (by fun_prop) continuous_const
 · apply Metric.dense_iff.mpr
   intro x r rp
   let bad(v:↥S):Set ℝ:={t|x+(t,t^2)∈originalRawLine v.val}
   have fin:(⋃v:↥S,bad v).Finite:=Set.finite_iUnion (fun v=>
     finite_exceptional_parabolic_moves_through_a_proper_raw_line _ (nz v.val v.property) x)
   let δ:=min (r/2) 1
   have dp:0<δ:=lt_min (by positivity) zero_lt_one
   obtain ⟨t,tin,guard⟩:=Set.not_subset.mp (show ¬Ioo (0:ℝ) δ⊆⋃v:↥S,bad v from fun h=>Set.Ioo_infinite dp (fin.subset h))
   refine ⟨x+(t,t^2),?_,?_⟩
   · rw [mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
     change |x.1+t-x.1|<r∧|x.2+t^2-x.2|<r
     rw [add_sub_cancel_left,add_sub_cancel_left,abs_of_pos tin.1,abs_of_nonneg (sq_nonneg _)]
     have t1:t<1:=tin.2.trans_le (min_le_right _ _)
     exact ⟨by linarith [tin.2,min_le_left (r/2) (1:ℝ)],
       by nlinarith [mul_le_of_le_one_left tin.1.le t1.le,tin.2,min_le_left (r/2) (1:ℝ)]⟩
   · intro h
     obtain ⟨v,hv⟩:=Set.mem_iUnion.mp h
     exact guard (Set.mem_iUnion.mpr ⟨v,hv⟩)

/-- If a compact continuous photograph has no multiple fibers over
a prescribed open raw subset, the restriction is exactly a
homeomorphism onto a relatively open portion of the entire image.
This includes the inverse continuity, not only one-to-one labels. -/
theorem an_open_collection_of_singleton_fibers_of_any_compact_continuous_drawing_maps_homeomorphically_onto_a_relatively_open_part_of_its_entire_image
 {X Y:Type*}[TopologicalSpace X][CompactSpace X][TopologicalSpace Y][T2Space Y]
 (f:C(X,Y))(U:Set X)(uo:IsOpen U)
 (unique:∀x∈U,∀z:X,f x=f z→x=z):
 ∃W V:Set Y,IsOpen V∧W=range f∩V∧
 ∃H:U≃ₜW,∀p:U,(H p).val=f p.val:=by
 classical
 let V: Set Y:=(f '' Uᶜ)ᶜ
 have vo:IsOpen V:=(f.continuous.isClosedMap Uᶜ uo.isClosed_compl).isOpen_compl
 let W:=range f∩V
 have pre:f ⁻¹' W=U:=by
   ext x
   constructor
   · intro h
     by_contra n
     exact h.2 ⟨x,n,rfl⟩
   · intro hx
     refine ⟨mem_range_self x,?_⟩
     rintro ⟨z,zn,eq⟩
     exact zn ((unique x hx z eq.symm) ▸ hx)
 let m:=W.restrictPreimage f
 have mi:Function.Injective m:=by
   intro x z eq
   apply Subtype.ext
   exact unique x.val (by rw [←pre];exact x.property) z.val (congrArg Subtype.val eq)
 have ms:Function.Surjective m:=by
   intro y
   obtain ⟨x,hx⟩:=y.property.1
   have xm:f x∈W:=by rw [hx];exact y.property
   refine ⟨⟨x,xm⟩,Subtype.ext hx⟩
 let H:= (Equiv.ofBijective m ⟨mi,ms⟩).toHomeomorphOfContinuousClosed
   (f.continuous.restrictPreimage) (f.continuous.isClosedMap.restrictPreimage W)
 refine ⟨W,V,vo,rfl,(Homeomorph.setCongr pre.symm).trans H,?_⟩
 intro p;rfl
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A nonempty compact convex set whose one real linear coordinate is
injective is an actual closed segment, including the degenerate
singleton case. The segment endpoints are its true extrema. -/
theorem every_nonempty_compact_convex_set_with_one_faithful_real_linear_coordinate_is_an_actual_closed_segment
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (Q:Set E)(qc:IsCompact Q)(qn:Q.Nonempty)(cv:Convex ℝ Q)
 (L:E→L[ℝ]ℝ)(inj:InjOn L Q):
 ∃p∈Q,∃q∈Q,Q=segment ℝ p q:=by
 obtain ⟨p,pm,plo⟩:=qc.exists_isMinOn qn L.continuous.continuousOn
 obtain ⟨q,qm,qhi⟩:=qc.exists_isMaxOn qn L.continuous.continuousOn
 refine ⟨p,pm,q,qm,Set.Subset.antisymm ?_ (cv.segment_subset pm qm)⟩
 intro x xm
 have lo:=plo xm
 have hi:=qhi xm
 have pq:=plo qm
 change L p≤L x at lo
 change L x≤L q at hi
 change L p≤L q at pq
 by_cases eq:L p=L q
 · have xp:x=p:=inj xm pm (by linarith)
   rw [xp]
   exact left_mem_segment ℝ p q
 · let t:ℝ:=(L x-L p)/(L q-L p)
   have dp:0<L q-L p:=sub_pos.mpr (lt_of_le_of_ne pq eq)
   have tn:0≤t:=div_nonneg (sub_nonneg.mpr lo) dp.le
   have t1:t≤1:= (div_le_one dp).mpr (by linarith)
   let y: E:=(1-t) • p+t • q
   have ym:y∈segment ℝ p q:=by
     rw [segment_eq_image]
     exact ⟨t,⟨tn,t1⟩,rfl⟩
   have ly:L y=L x:=by
     change L ((1-t) • p+t • q)=L x
     rw [map_add,map_smul,map_smul]
     change (1-t)*L p+t*L q=L x
     have e:t*(L q-L p)=L x-L p:=div_mul_cancel₀ _ dp.ne'
     nlinarith
   exact (inj (cv.segment_subset pm qm ym) xm ly) ▸ ym

/-- Each actual compact convex subwindow of a proper raw straight line
is exactly one actual closed segment (or empty). -/
theorem every_nonempty_compact_convex_raw_stock_piece_intersected_with_a_proper_raw_line_is_a_closed_segment
 (Q:Set RawCoordinatePair)(qc:IsCompact Q)(cv:Convex ℝ Q)
 (v:RawCoordinatePair×ℝ)(nz:v.1≠0)(qn:(Q∩originalRawLine v).Nonempty):
 ∃p∈Q∩originalRawLine v,∃q∈Q∩originalRawLine v,Q∩originalRawLine v=segment ℝ p q:=by
 let φ:RawCoordinatePair→L[ℝ]ℝ:=v.1.1 • ContinuousLinearMap.fst ℝ ℝ ℝ+v.1.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
 have cl:IsClosed (originalRawLine v):=isClosed_eq (by fun_prop) continuous_const
 have cp:Convex ℝ (originalRawLine v):=by
   intro x hx y hy a b an bn ab
   have hx':φ x=v.2:=hx
   have hy':φ y=v.2:=hy
   change φ (a • x+b • y)=v.2
   rw [map_add,map_smul,map_smul,hx',hy']
   change a*v.2+b*v.2=v.2
   rw [←add_mul,ab,one_mul]
 have kc:IsCompact (Q∩originalRawLine v):=qc.inter_right cl
 have cc:Convex ℝ (Q∩originalRawLine v):=cv.inter cp
 by_cases b:v.1.2=0
 · have a:v.1.1≠0:=fun az=>nz (Prod.ext az b)
   apply every_nonempty_compact_convex_set_with_one_faithful_real_linear_coordinate_is_an_actual_closed_segment _ kc qn cc (ContinuousLinearMap.snd ℝ ℝ ℝ)
   intro x hx y hy e
   have ex:v.1.1*x.1+v.1.2*x.2=v.2:=hx.2
   have ey:v.1.1*y.1+v.1.2*y.2=v.2:=hy.2
   change x.2=y.2 at e
   rw [b,zero_mul,add_zero] at ex ey
   exact Prod.ext (mul_left_cancel₀ a (ex.trans ey.symm)) e
 · apply every_nonempty_compact_convex_set_with_one_faithful_real_linear_coordinate_is_an_actual_closed_segment _ kc qn cc (ContinuousLinearMap.fst ℝ ℝ ℝ)
   intro x hx y hy e
   have ex:v.1.1*x.1+v.1.2*x.2=v.2:=hx.2
   have ey:v.1.1*y.1+v.1.2*y.2=v.2:=hy.2
   change x.1=y.1 at e
   exact Prod.ext e (mul_left_cancel₀ b (by linarith only [ex,ey,congrArg (fun z=>v.1.1*z) e]))

/-- The actual finite collision-line book restricted to a compact
stock with a finite closed convex cover is itself a finite union of
literal compact straight segments. No triangulation or polygon
regularity is presumed. -/
theorem every_finite_proper_raw_line_skeleton_on_a_compact_finitely_closed_convex_covered_stock_is_a_finite_union_of_true_material_closed_segments
 {I:Type*}[Finite I](K:Set RawCoordinatePair)(kc:IsCompact K)
 (Q:I→Set RawCoordinatePair)(cover:K=⋃i,Q i)
 (qc:∀i,IsClosed (Q i)∧Convex ℝ (Q i))
 (S:Finset (RawCoordinatePair×ℝ))(nz:∀v∈S,v.1≠0):
 ∃T:Finset (RawCoordinatePair×RawCoordinatePair),
   (∀u∈T,u.1∈K∧u.2∈K)∧
   K∩originalRawLineBook S=⋃u:↥T,segment ℝ u.val.1 u.val.2:=by
 classical
 have sub(i:I):Q i⊆K:=by rw [cover];exact Set.subset_iUnion _ i
 have cmp(i:I):IsCompact (Q i):=kc.of_isClosed_subset (qc i).1 (sub i)
 let J:={k:I×↥S // (Q k.1∩originalRawLine k.2.val).Nonempty}
 letI:Fintype J:=Fintype.ofFinite J
 have each(j:J):∃p∈Q j.val.1∩originalRawLine j.val.2.val,
   ∃q∈Q j.val.1∩originalRawLine j.val.2.val,
    Q j.val.1∩originalRawLine j.val.2.val=segment ℝ p q:=
   every_nonempty_compact_convex_raw_stock_piece_intersected_with_a_proper_raw_line_is_a_closed_segment _ (cmp _) (qc _).2 _ (nz _ j.val.2.property) j.property
 choose a am b bm eq using each
 let T:=Finset.univ.image (fun j:J=>(a j,b j))
 refine ⟨T,?_,?_⟩
 · intro u hm
   obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hm
   exact ⟨sub _ (am j).1,sub _ (bm j).1⟩
 · ext x
   constructor
   · rintro ⟨xk,xb⟩
     obtain ⟨i,xi⟩:=Set.mem_iUnion.mp (cover ▸ xk)
     obtain ⟨v,xv⟩:=Set.mem_iUnion.mp xb
     let j:J:=⟨(i,v),⟨x,xi,xv⟩⟩
     have xm:x∈segment ℝ (a j) (b j):=eq j ▸ ⟨xi,xv⟩
     exact Set.mem_iUnion.mpr ⟨⟨(a j,b j),Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩,xm⟩
   · intro h
     obtain ⟨u,xu⟩:=Set.mem_iUnion.mp h
     obtain ⟨j,_,ej⟩:=Finset.mem_image.mp u.property
     have xm:x∈segment ℝ (a j) (b j):=by rw [←ej] at xu;exact xu
     have w:x∈Q j.val.1∩originalRawLine j.val.2.val:=by rw [eq j];exact xm
     exact ⟨sub _ w.1,Set.mem_iUnion.mpr ⟨j.val.2,w.2⟩⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A nonempty compact segment with a faithful real coordinate can be
split at any prescribed finite vertex book containing its endpoints.
The new true closed segments have endpoints from that exact book and
every nondegenerate segment has its relative interior disjoint from
the entire original vertex book. Singleton vertices are retained. -/
theorem every_actual_material_segment_with_one_faithful_real_linear_coordinate_subdivides_at_its_arbitrary_finite_vertex_book
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (a b:E)(V:Finset E)(av:a∈V)(bv:b∈V)(L:E→L[ℝ]ℝ)
 (inj:InjOn L (segment ℝ a b)):
 ∃T:Finset (E×E),
  (∀u∈T,u.1∈V∧u.2∈V∧segment ℝ u.1 u.2⊆segment ℝ a b∧
    (u.1=u.2∨Disjoint (openSegment ℝ u.1 u.2) (V:Set E)))∧
  segment ℝ a b=⋃u:↥T,segment ℝ u.val.1 u.val.2:=by
 classical
 let A:=segment ℝ a b
 let T:=(V×ˢV).filter (fun u:E×E=>u.1∈A∧u.2∈A∧(u.1=u.2∨Disjoint (openSegment ℝ u.1 u.2) (V:Set E)))
 have belongs(u:E×E)(um:u∈T):
   u.1∈V∧u.2∈V∧segment ℝ u.1 u.2⊆A∧(u.1=u.2∨Disjoint (openSegment ℝ u.1 u.2) (V:Set E)):=by
   obtain ⟨prod,ha,hb,h⟩:=Finset.mem_filter.mp um
   obtain ⟨m1,m2⟩:=Finset.mem_product.mp prod
   exact ⟨m1,m2,(convex_segment (𝕜:=ℝ) a b).segment_subset ha hb,h⟩
 refine ⟨T,belongs,Set.Subset.antisymm ?_ ?_⟩
 · intro x xm
   by_cases xv:x∈V
   · have xx:(x,x)∈T:=Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨xv,xv⟩,xm,xm,Or.inl rfl⟩
     exact mem_iUnion.mpr ⟨⟨(x,x),xx⟩,left_mem_segment ℝ x x⟩
   have xval:L x∈uIcc (L a) (L b):=by
     rw [←segment_eq_uIcc]
     have h:L.toLinearMap.toAffineMap x∈L.toLinearMap.toAffineMap '' segment ℝ a b:=mem_image_of_mem _ xm
     rw [image_segment ℝ] at h
     exact h
   let VH:=V.filter (fun v=>v∈A∧L v≤L x)
   let VK:=V.filter (fun v=>v∈A∧L x≤L v)
   have hn:VH.Nonempty:=by
     by_cases h:L a≤L b
     · exact ⟨a,Finset.mem_filter.mpr ⟨av,left_mem_segment ℝ a b,by
          have z:=xval.1
          simpa [min_eq_left h] using z⟩⟩
     · exact ⟨b,Finset.mem_filter.mpr ⟨bv,right_mem_segment ℝ a b,by
          have z:=xval.1;simpa [min_eq_right (le_of_not_ge h)] using z⟩⟩
   have kn:VK.Nonempty:=by
     by_cases h:L a≤L b
     · exact ⟨b,Finset.mem_filter.mpr ⟨bv,right_mem_segment ℝ a b,by
          have z:=xval.2;simpa [max_eq_right h] using z⟩⟩
     · exact ⟨a,Finset.mem_filter.mpr ⟨av,left_mem_segment ℝ a b,by
          have z:=xval.2;simpa [max_eq_left (le_of_not_ge h)] using z⟩⟩
   obtain ⟨p,pm,plo⟩:=VH.exists_max_image (fun x=>L x) hn
   obtain ⟨q,qm,qhi⟩:=VK.exists_min_image (fun x=>L x) kn
   obtain ⟨pv,pa,pl⟩:=Finset.mem_filter.mp pm
   obtain ⟨qv,qa,ql⟩:=Finset.mem_filter.mp qm
   have pp:L p<L x:=lt_of_le_of_ne pl (fun eq=>xv (inj pa xm eq ▸ pv))
   have qq:L x<L q:=lt_of_le_of_ne ql (fun eq=>xv ((inj xm qa eq).symm ▸ qv))
   have pq:L p<L q:=pp.trans qq
   have xseg:x∈segment ℝ p q:=by
     have h:L x∈L '' segment ℝ p q:=by
       change L x∈L.toLinearMap.toAffineMap '' segment ℝ p q
       rw [image_segment ℝ]
       change L x∈segment ℝ (L p) (L q)
       rw [segment_eq_Icc pq.le]
       exact ⟨pp.le,qq.le⟩
     obtain ⟨z,zm,zx⟩:=h
     exact (inj ((convex_segment (𝕜:=ℝ) a b).segment_subset pa qa zm) xm zx) ▸ zm
   have avoid:Disjoint (openSegment ℝ p q) (V:Set E):=by
     apply Set.disjoint_left.mpr
     intro z zm zv
     have zval:L z∈Ioo (L p) (L q):=by
       rw [←openSegment_eq_Ioo pq]
       have h:L.toLinearMap.toAffineMap z∈L.toLinearMap.toAffineMap '' openSegment ℝ p q:=mem_image_of_mem _ zm
       rw [image_openSegment ℝ] at h
       exact h
     have za:z∈A:= (convex_segment (𝕜:=ℝ) a b).segment_subset pa qa (openSegment_subset_segment ℝ p q zm)
     by_cases zle:L z≤L x
     · have zH:z∈VH:=Finset.mem_filter.mpr ⟨zv,za,zle⟩
       exact (not_lt_of_ge (plo z zH)) zval.1
     · have zK:z∈VK:=Finset.mem_filter.mpr ⟨zv,za,le_of_not_ge zle⟩
       exact (not_lt_of_ge (qhi z zK)) zval.2
   have em:(p,q)∈T:=Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨pv,qv⟩,pa,qa,Or.inr avoid⟩
   exact mem_iUnion.mpr ⟨⟨(p,q),em⟩,xseg⟩
 · intro x h
   obtain ⟨u,xu⟩:=mem_iUnion.mp h
   exact (belongs u.val u.property).2.2.1 xu

/-- Every actual Euclidean coordinate-pair line segment admits at least
one faithful continuous real linear coordinate, including a degenerate
singleton. -/
theorem every_actual_raw_pair_segment_has_one_faithful_real_linear_coordinate
 (a b:RawCoordinatePair):
 ∃L:RawCoordinatePair→L[ℝ]ℝ,InjOn L (segment ℝ a b):=by
 classical
 by_cases eq:a=b
 · subst b
   refine ⟨ContinuousLinearMap.fst ℝ ℝ ℝ,?_⟩
   intro x hx y hy _
   rw [segment_same] at hx hy
   exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
 · have chooseL:∃L:RawCoordinatePair→L[ℝ]ℝ,L a≠L b:=by
     by_cases h:a.1=b.1
     · exact ⟨ContinuousLinearMap.snd ℝ ℝ ℝ,fun e=>eq (Prod.ext h e)⟩
     · exact ⟨ContinuousLinearMap.fst ℝ ℝ ℝ,h⟩
   obtain ⟨L,ne⟩:=chooseL
   refine ⟨L,?_⟩
   intro x hx y hy e
   rw [segment_eq_image'] at hx hy
   obtain ⟨s,_,sx⟩:=hx
   obtain ⟨t,_,ty⟩:=hy
   have st:s=t:=by
     rw [←sx,←ty] at e
     simp only [map_add,map_smul,map_sub] at e
     change L a+s*(L b-L a)=L a+t*(L b-L a) at e
     exact mul_right_cancel₀ (sub_ne_zero.mpr ne.symm) (by linarith)
   rw [←sx,←ty,st]
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

def stockRawLineThrough(p q:RawCoordinatePair):RawCoordinatePair×ℝ:=
 ((q.2-p.2,p.1-q.1),(q.2-p.2)*p.1+(p.1-q.1)*p.2)

theorem stockRawLineThrough_proper(p q:RawCoordinatePair)(ne:p≠q):
 (stockRawLineThrough p q).1≠0:=by
 intro e
 have h1:=congrArg Prod.fst e
 have h2:=congrArg Prod.snd e
 change q.2-p.2=0 at h1
 change p.1-q.1=0 at h2
 exact ne (Prod.ext (sub_eq_zero.mp h2) (sub_eq_zero.mp h1).symm)

theorem stockRawLineThrough_left(p q:RawCoordinatePair):
 p∈originalRawLine (stockRawLineThrough p q):=rfl

theorem stockRawLineThrough_right(p q:RawCoordinatePair):
 q∈originalRawLine (stockRawLineThrough p q):=by
 change (q.2-p.2)*q.1+(p.1-q.1)*q.2=(q.2-p.2)*p.1+(p.1-q.1)*p.2
 ring

/-- Two distinct points of one segment determine the supporting line
of its ENTIRE closed segment. This includes lines coinciding with
other original material segment carriers. -/
theorem every_closed_raw_segment_containing_two_distinct_points_lies_on_their_genuine_common_supporting_line
 (a b p q:RawCoordinatePair)(pm:p∈segment ℝ a b)(qm:q∈segment ℝ a b)(ne:p≠q):
 segment ℝ a b⊆originalRawLine (stockRawLineThrough p q):=by
 let v:=stockRawLineThrough p q
 let φ:RawCoordinatePair→L[ℝ]ℝ:=v.1.1 • ContinuousLinearMap.fst ℝ ℝ ℝ+v.1.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
 have hp:φ p=v.2:=stockRawLineThrough_left p q
 have hq:φ q=v.2:=stockRawLineThrough_right p q
 rw [segment_eq_image'] at pm qm
 obtain ⟨s,_,ps⟩:=pm
 obtain ⟨t,_,qt⟩:=qm
 have st:s≠t:=by intro e;apply ne;rw [←ps,←qt,e]
 rw [←ps,map_add,map_smul,map_sub] at hp
 rw [←qt,map_add,map_smul,map_sub] at hq
 change φ a+s*(φ b-φ a)=v.2 at hp
 change φ a+t*(φ b-φ a)=v.2 at hq
 have e:(s-t)*(φ b-φ a)=0:=by nlinarith only [hp,hq]
 have ze:φ b-φ a=0:=(mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr st)
 have ac:φ a=v.2:=by rw [ze,mul_zero,add_zero] at hp;exact hp
 intro x xm
 rw [segment_eq_image'] at xm
 obtain ⟨u,_,xu⟩:=xm
 change φ x=v.2
 rw [←xu,map_add,map_smul,map_sub,ze,smul_zero,add_zero,ac]

theorem every_proper_raw_supporting_line_has_a_globally_faithful_real_linear_coordinate
 (v:RawCoordinatePair×ℝ)(nz:v.1≠0):
 ∃L:RawCoordinatePair→L[ℝ]ℝ,InjOn L (originalRawLine v):=by
 by_cases b:v.1.2=0
 · have a:v.1.1≠0:=fun az=>nz (Prod.ext az b)
   refine ⟨ContinuousLinearMap.snd ℝ ℝ ℝ,?_⟩
   intro x hx y hy e
   have ex:v.1.1*x.1+v.1.2*x.2=v.2:=hx
   have ey:v.1.1*y.1+v.1.2*y.2=v.2:=hy
   change x.2=y.2 at e
   rw [b,zero_mul,add_zero] at ex ey
   exact Prod.ext (mul_left_cancel₀ a (ex.trans ey.symm)) e
 · refine ⟨ContinuousLinearMap.fst ℝ ℝ ℝ,?_⟩
   intro x hx y hy e
   have ex:v.1.1*x.1+v.1.2*x.2=v.2:=hx
   have ey:v.1.1*y.1+v.1.2*y.2=v.2:=hy
   change x.1=y.1 at e
   exact Prod.ext e (mul_left_cancel₀ b (by linarith only [ex,ey,congrArg (fun z=>v.1.1*z) e]))

/-- An original closed segment is the union of its open segment and its
two named endpoints. No point of a degenerate segment is mistakenly
declared a nonendpoint. -/
theorem every_true_closed_segment_nonendpoint_lies_in_its_actual_open_segment
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (a b x:E)(xm:x∈segment ℝ a b)(an:x≠a)(bn:x≠b):x∈openSegment ℝ a b:=by
 rw [segment_eq_image'] at xm
 obtain ⟨t,tm,eq⟩:=xm
 have t0:t≠0:=by intro h;apply an;rw [←eq,h];change a+(0:ℝ) • (b-a)=a;rw [zero_smul,add_zero]
 have t1:t≠1:=by intro h;apply bn;rw [←eq,h];change a+(1:ℝ) • (b-a)=b;rw [one_smul,add_sub_cancel]
 rw [openSegment_eq_image']
 exact ⟨t,⟨lt_of_le_of_ne tm.1 t0.symm,lt_of_le_of_ne tm.2 t1⟩,eq⟩

/-- On one common faithfully coordinated raw supporting line, two
genuine nondegenerate closed elementary segments with endpoints in
one finite vertex book and no book vertex in either relative
interior cannot overlap in their open interiors unless they are
exactly the same closed segment. -/
theorem two_vertex_book_avoiding_open_segments_on_one_common_faithful_line_with_an_open_overlap_have_equal_closed_segments
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (V:Set E)(K:Set E)(L:E→L[ℝ]ℝ)(inj:InjOn L K)(a b c d:E)
 (ab:a≠b)(cd:c≠d)
 (ak:segment ℝ a b⊆K)(ck:segment ℝ c d⊆K)
 (av:a∈V)(bv:b∈V)(cv:c∈V)(dv:d∈V)
 (an:Disjoint (openSegment ℝ a b) V)(cn:Disjoint (openSegment ℝ c d) V)
 (x:E)(xa:x∈openSegment ℝ a b)(xc:x∈openSegment ℝ c d):
 segment ℝ a b=segment ℝ c d:=by
 let w:=L.toLinearMap.toAffineMap
 have lab:L a≠L b:=fun eq=>ab (inj (ak (left_mem_segment ℝ a b)) (ak (right_mem_segment ℝ a b)) eq)
 have lcd:L c≠L d:=fun eq=>cd (inj (ck (left_mem_segment ℝ c d)) (ck (right_mem_segment ℝ c d)) eq)
 have va:L x∈Ioo (min (L a) (L b)) (max (L a) (L b)):=by
   have h:w x∈w '' openSegment ℝ a b:=mem_image_of_mem _ xa
   rw [image_openSegment ℝ] at h
   change L x∈openSegment ℝ (L a) (L b) at h
   rwa [openSegment_eq_Ioo' lab] at h
 have vc:L x∈Ioo (min (L c) (L d)) (max (L c) (L d)):=by
   have h:w x∈w '' openSegment ℝ c d:=mem_image_of_mem _ xc
   rw [image_openSegment ℝ] at h
   change L x∈openSegment ℝ (L c) (L d) at h
   rwa [openSegment_eq_Ioo' lcd] at h
 have aNo(z:E)(zk:z∈K)(zv:z∈V)(val:L z∈Ioo (min (L a) (L b)) (max (L a) (L b))):False:=by
   have h:w z∈openSegment ℝ (w a) (w b):=by
     change L z∈openSegment ℝ (L a) (L b)
     rw [openSegment_eq_Ioo' lab];exact val
   rw [←image_openSegment ℝ w] at h
   obtain ⟨y,ym,eq⟩:=h
   have yz:y=z:=inj (ak (openSegment_subset_segment ℝ a b ym)) zk eq
   exact (Set.disjoint_left.mp an) ym (yz.symm ▸ zv)
 have cNo(z:E)(zk:z∈K)(zv:z∈V)(val:L z∈Ioo (min (L c) (L d)) (max (L c) (L d))):False:=by
   have h:w z∈openSegment ℝ (w c) (w d):=by
     change L z∈openSegment ℝ (L c) (L d)
     rw [openSegment_eq_Ioo' lcd];exact val
   rw [←image_openSegment ℝ w] at h
   obtain ⟨y,ym,eq⟩:=h
   have yz:y=z:=inj (ck (openSegment_subset_segment ℝ c d ym)) zk eq
   exact (Set.disjoint_left.mp cn) ym (yz.symm ▸ zv)
 have low:min (L a) (L b)=min (L c) (L d):=by
   apply le_antisymm
   · by_contra h
     have hh:min (L c) (L d)< min (L a) (L b):=lt_of_not_ge h
     have v:min (L a) (L b)∈Ioo (min (L c) (L d)) (max (L c) (L d)):=⟨hh,va.1.trans vc.2⟩
     by_cases h':L a≤L b
     · rw [min_eq_left h'] at v
       exact cNo a (ak (left_mem_segment ℝ a b)) av v
     · rw [min_eq_right (le_of_not_ge h')] at v
       exact cNo b (ak (right_mem_segment ℝ a b)) bv v
   · by_contra h
     have hh:min (L a) (L b)< min (L c) (L d):=lt_of_not_ge h
     have v:min (L c) (L d)∈Ioo (min (L a) (L b)) (max (L a) (L b)):=⟨hh,vc.1.trans va.2⟩
     by_cases h':L c≤L d
     · rw [min_eq_left h'] at v
       exact aNo c (ck (left_mem_segment ℝ c d)) cv v
     · rw [min_eq_right (le_of_not_ge h')] at v
       exact aNo d (ck (right_mem_segment ℝ c d)) dv v
 have high:max (L a) (L b)=max (L c) (L d):=by
   apply le_antisymm
   · by_contra h
     have hh:max (L c) (L d)< max (L a) (L b):=lt_of_not_ge h
     have v:max (L c) (L d)∈Ioo (min (L a) (L b)) (max (L a) (L b)):=⟨va.1.trans vc.2,hh⟩
     by_cases h':L c≤L d
     · rw [max_eq_right h'] at v
       exact aNo d (ck (right_mem_segment ℝ c d)) dv v
     · rw [max_eq_left (le_of_not_ge h')] at v
       exact aNo c (ck (left_mem_segment ℝ c d)) cv v
   · by_contra h
     have hh:max (L a) (L b)< max (L c) (L d):=lt_of_not_ge h
     have v:max (L a) (L b)∈Ioo (min (L c) (L d)) (max (L c) (L d)):=⟨vc.1.trans va.2,hh⟩
     by_cases h':L a≤L b
     · rw [max_eq_right h'] at v
       exact cNo b (ak (right_mem_segment ℝ a b)) bv v
     · rw [max_eq_left (le_of_not_ge h')] at v
       exact cNo a (ak (left_mem_segment ℝ a b)) av v
 have image:w '' segment ℝ a b=w '' segment ℝ c d:=by
   rw [image_segment ℝ,image_segment ℝ]
   change segment ℝ (L a) (L b)=segment ℝ (L c) (L d)
   rw [segment_eq_uIcc,segment_eq_uIcc]
   change Icc (min (L a) (L b)) (max (L a) (L b))=Icc (min (L c) (L d)) (max (L c) (L d))
   rw [low,high]
 exact (inj.image_eq_image_iff ak ck).mp image
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

def stockRawSegmentBook(S:Finset (RawCoordinatePair×RawCoordinatePair)):Set RawCoordinatePair:=
 ⋃u:↥S,segment ℝ u.val.1 u.val.2

/-- A finite family of actual closed raw straight segments, with
arbitrary crossings, overlaps, degeneracies and repeated endpoints,
has a genuine finite embedded straight-graph subdivision. Its
vertices are actual points of the original segment book, every
subedge belongs to a true original segment, and two distinct
geometric final subedges can meet only at a named endpoint of both.
The finite vertex book includes the endpoints of every original
pairwise intersection, including collinear overlaps. -/
theorem every_finite_original_raw_segment_book_has_an_exact_genuine_straight_graph_subdivision_with_only_common_endpoint_intersections
 (S:Finset (RawCoordinatePair×RawCoordinatePair))(W:Finset RawCoordinatePair)
 (wAll:∀w∈W,w∈stockRawSegmentBook S):
 ∃V:Finset RawCoordinatePair,W⊆V∧(∀v∈V,v∈stockRawSegmentBook S)∧
 ∃T:Finset (RawCoordinatePair×RawCoordinatePair),
 (∀u∈T,u.1∈V∧u.2∈V∧∃v∈S,segment ℝ u.1 u.2⊆segment ℝ v.1 v.2)∧
 stockRawSegmentBook S=stockRawSegmentBook T∧
 (∀u∈T,u.1≠u.2→Disjoint (openSegment ℝ u.1 u.2) (V:Set RawCoordinatePair))∧
 ∀u∈T,∀v∈T,segment ℝ u.1 u.2=segment ℝ v.1 v.2∨
  segment ℝ u.1 u.2∩segment ℝ v.1 v.2⊆({u.1,u.2}:Set RawCoordinatePair)∩{v.1,v.2}:=by
 classical
 let I:=↥S
 let seg(i:I):Set RawCoordinatePair:=segment ℝ i.val.1 i.val.2
 let J:={k:I×I // (seg k.1∩seg k.2).Nonempty}
 letI:Fintype I:=Fintype.ofFinite I
 letI:Fintype J:=Fintype.ofFinite J
 have comp(i:I):IsCompact (seg i):=by
   change IsCompact (segment ℝ i.val.1 i.val.2)
   rw [segment_eq_image_lineMap]
   have cm:Continuous (AffineMap.lineMap (k:=ℝ) i.val.1 i.val.2):=by
     change Continuous (fun t:ℝ=>t • (i.val.2-i.val.1)+i.val.1)
     fun_prop
   exact isCompact_Icc.image cm
 have each(j:J):∃a∈seg j.val.1∩seg j.val.2,∃b∈seg j.val.1∩seg j.val.2,
   seg j.val.1∩seg j.val.2=segment ℝ a b:=by
   obtain ⟨L,inj⟩:=every_actual_raw_pair_segment_has_one_faithful_real_linear_coordinate j.val.1.val.1 j.val.1.val.2
   have kc:IsCompact (seg j.val.1∩seg j.val.2):=(comp j.val.1).inter_right (comp j.val.2).isClosed
   have cc:Convex ℝ (seg j.val.1∩seg j.val.2):=(convex_segment (𝕜:=ℝ) _ _).inter (convex_segment (𝕜:=ℝ) _ _)
   exact every_nonempty_compact_convex_set_with_one_faithful_real_linear_coordinate_is_an_actual_closed_segment _ kc j.property cc L (inj.mono (Set.inter_subset_left))
 choose a am b bm eq using each
 let V0:=S.biUnion (fun u=>{u.1,u.2})
 let V1:=Finset.univ.image a
 let V2:=Finset.univ.image b
 let V:=W∪V0∪V1∪V2
 have wSub:W⊆V:=fun x h=>Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h)))))
 have ends(i:I):i.val.1∈V∧i.val.2∈V:=by
   constructor <;> apply Finset.mem_union.mpr <;>left <;>apply Finset.mem_union.mpr <;>left <;>apply Finset.mem_union.mpr <;>right <;>apply Finset.mem_biUnion.mpr
   · exact ⟨i.val,i.property,by simp⟩
   · exact ⟨i.val,i.property,by simp⟩
 have ae(j:J):a j∈V:=Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))))
 have be(j:J):b j∈V:=Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
 have allContained(v:RawCoordinatePair)(vm:v∈V):v∈stockRawSegmentBook S:=by
   rcases Finset.mem_union.mp vm with h|h
   · rcases Finset.mem_union.mp h with h|h
     · rcases Finset.mem_union.mp h with wm|vm
       · exact wAll v wm
       · obtain ⟨u,um,vu⟩:=Finset.mem_biUnion.mp vm
         rcases Finset.mem_insert.mp vu with e|e
         · subst v;exact mem_iUnion.mpr ⟨⟨u,um⟩,left_mem_segment ℝ u.1 u.2⟩
         · have r:v=u.2:=Finset.mem_singleton.mp e
           subst v;exact mem_iUnion.mpr ⟨⟨u,um⟩,right_mem_segment ℝ u.1 u.2⟩
     · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
       exact mem_iUnion.mpr ⟨j.val.1,(am j).1⟩
   · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
     exact mem_iUnion.mpr ⟨j.val.1,(bm j).1⟩
 have split(i:I):∃T:Finset (RawCoordinatePair×RawCoordinatePair),
  (∀u∈T,u.1∈V∧u.2∈V∧segment ℝ u.1 u.2⊆seg i∧
    (u.1=u.2∨Disjoint (openSegment ℝ u.1 u.2) (V:Set RawCoordinatePair)))∧
  seg i=stockRawSegmentBook T:=by
   obtain ⟨L,inj⟩:=every_actual_raw_pair_segment_has_one_faithful_real_linear_coordinate i.val.1 i.val.2
   exact every_actual_material_segment_with_one_faithful_real_linear_coordinate_subdivides_at_its_arbitrary_finite_vertex_book _ _ V (ends i).1 (ends i).2 L inj
 choose Sub sb sc using split
 let T:=Finset.univ.biUnion Sub
 have every(u:RawCoordinatePair×RawCoordinatePair)(um:u∈T):
   ∃i:I,u∈Sub i∧u.1∈V∧u.2∈V∧segment ℝ u.1 u.2⊆seg i∧
    (u.1=u.2∨Disjoint (openSegment ℝ u.1 u.2) (V:Set RawCoordinatePair)):=by
   obtain ⟨i,_,m⟩:=Finset.mem_biUnion.mp um
   exact ⟨i,m,(sb i u m).1,(sb i u m).2.1,(sb i u m).2.2.1,(sb i u m).2.2.2⟩
 refine ⟨V,wSub,allContained,T,?_,?_,?_,?_⟩
 · intro u um;obtain ⟨i,m,uv1,uv2,us,_⟩:=every u um
   exact ⟨uv1,uv2,i.val,i.property,us⟩
 · ext x;constructor
   · intro h
     obtain ⟨i,xi⟩:=mem_iUnion.mp h
     change x∈seg i at xi
     rw [sc i] at xi
     obtain ⟨u,xu⟩:=mem_iUnion.mp xi
     exact mem_iUnion.mpr ⟨⟨u.val,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,u.property⟩⟩,xu⟩
   · intro h
     obtain ⟨u,xu⟩:=mem_iUnion.mp h
     obtain ⟨i,_,_,_,su,_⟩:=every u.val u.property
     exact mem_iUnion.mpr ⟨i,su xu⟩
 · intro u um ne
   obtain ⟨_,_,_,_,_,avoid⟩:=every u um
   exact avoid.resolve_left ne
 · intro u um v vm
   obtain ⟨i,_,uv1,uv2,us,ua⟩:=every u um
   obtain ⟨j,_,vv1,vv2,vs,va⟩:=every v vm
   by_cases same:segment ℝ u.1 u.2=segment ℝ v.1 v.2
   · exact Or.inl same
   refine Or.inr ?_
   intro x hx
   have uend:x∈({u.1,u.2}:Set RawCoordinatePair)→x∈V:=by
     intro e;rcases Set.mem_insert_iff.mp e with h|h
     · simpa [h] using uv1
     · have e':x=u.2:=Set.mem_singleton_iff.mp h;simpa [e'] using uv2
   have vend:x∈({v.1,v.2}:Set RawCoordinatePair)→x∈V:=by
     intro e;rcases Set.mem_insert_iff.mp e with h|h
     · simpa [h] using vv1
     · have e':x=v.2:=Set.mem_singleton_iff.mp h;simpa [e'] using vv2
   have both(xv:x∈V):x∈({u.1,u.2}:Set RawCoordinatePair)∩{v.1,v.2}:=by
     constructor
     · by_contra ne
       have n1:x≠u.1:=fun e=>ne (by simp [e])
       have n2:x≠u.2:=fun e=>ne (by simp [e])
       have u12:u.1≠u.2:=by
         intro e;have h:=hx.1;rw [e,segment_same] at h;exact n2 (mem_singleton_iff.mp h)
       exact (Set.disjoint_left.mp (ua.resolve_left u12))
         (every_true_closed_segment_nonendpoint_lies_in_its_actual_open_segment _ _ _ hx.1 n1 n2) xv
     · by_contra ne
       have n1:x≠v.1:=fun e=>ne (by simp [e])
       have n2:x≠v.2:=fun e=>ne (by simp [e])
       have v12:v.1≠v.2:=by
         intro e;have h:=hx.2;rw [e,segment_same] at h;exact n2 (mem_singleton_iff.mp h)
       exact (Set.disjoint_left.mp (va.resolve_left v12))
         (every_true_closed_segment_nonendpoint_lies_in_its_actual_open_segment _ _ _ hx.2 n1 n2) xv
   by_cases xv:x∈V
   · exact both xv
   exfalso
   have xua:x≠u.1:=fun e=>xv (e.symm ▸ uv1)
   have xub:x≠u.2:=fun e=>xv (e.symm ▸ uv2)
   have xva:x≠v.1:=fun e=>xv (e.symm ▸ vv1)
   have xvb:x≠v.2:=fun e=>xv (e.symm ▸ vv2)
   have xu: x∈openSegment ℝ u.1 u.2:=every_true_closed_segment_nonendpoint_lies_in_its_actual_open_segment _ _ _ hx.1 xua xub
   have xv':x∈openSegment ℝ v.1 v.2:=every_true_closed_segment_nonendpoint_lies_in_its_actual_open_segment _ _ _ hx.2 xva xvb
   have u12:u.1≠u.2:=by
     intro e;have h:=hx.1;rw [e,segment_same] at h;exact xub (mem_singleton_iff.mp h)
   have v12:v.1≠v.2:=by
     intro e;have h:=hx.2;rw [e,segment_same] at h;exact xvb (mem_singleton_iff.mp h)
   let k:J:=⟨(i,j),⟨x,us hx.1,vs hx.2⟩⟩
   have ne:a k≠b k:=by
     intro e
     have h:x∈segment ℝ (a k) (b k):=eq k ▸ ⟨us hx.1,vs hx.2⟩
     rw [e,segment_same] at h
     exact xv ((mem_singleton_iff.mp h).symm ▸ be k)
   let K:=originalRawLine (stockRawLineThrough (a k) (b k))
   have ik:seg i⊆K:=every_closed_raw_segment_containing_two_distinct_points_lies_on_their_genuine_common_supporting_line _ _ _ _ (am k).1 (bm k).1 ne
   have jk:seg j⊆K:=every_closed_raw_segment_containing_two_distinct_points_lies_on_their_genuine_common_supporting_line _ _ _ _ (am k).2 (bm k).2 ne
   obtain ⟨L,Li⟩:=every_proper_raw_supporting_line_has_a_globally_faithful_real_linear_coordinate _ (stockRawLineThrough_proper _ _ ne)
   exact same (two_vertex_book_avoiding_open_segments_on_one_common_faithful_line_with_an_open_overlap_have_equal_closed_segments
     (V:Set RawCoordinatePair) K L Li _ _ _ _ u12 v12 (us.trans ik) (vs.trans jk) uv1 uv2 vv1 vv2
     (ua.resolve_left u12) (va.resolve_left v12) x xu xv')
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Faithful continuous scalar coordinate on an entire genuine real
affine line in an arbitrary normed vector space, not merely a raw
two-dimensional coordinate plane. -/
theorem every_nondegenerate_real_affine_line_has_one_faithful_continuous_real_linear_coordinate
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](a b:E)(ne:a≠b):
 ∃L:E→L[ℝ]ℝ,InjOn L (range (fun t:ℝ=>a+t • (b-a))):=by
 have d:b-a≠0:=sub_ne_zero.mpr (fun e=>ne e.symm)
 obtain ⟨L,_,e⟩:=exists_dual_vector ℝ (b-a) (norm_ne_zero_iff.mpr d)
 refine ⟨L,?_⟩
 rintro x ⟨s,rfl⟩ y ⟨t,rfl⟩ hit
 rw [map_add,map_add,map_smul,map_smul] at hit
 have st:s=t:=mul_right_cancel₀ (show L (b-a)≠0 by rw [e];exact norm_ne_zero_iff.mpr d) (add_left_cancel hit)
 rw [st]

/-- Every closed material segment in a real normed vector space,
including singleton, has a faithful continuous real linear
coordinate. -/
theorem every_actual_real_normed_space_segment_has_one_faithful_continuous_real_linear_coordinate
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](a b:E):
 ∃L:E→L[ℝ]ℝ,InjOn L (segment ℝ a b):=by
 by_cases e:a=b
 · subst b
   refine ⟨0,?_⟩
   intro x xm y ym _
   rw [segment_same] at xm ym
   exact (mem_singleton_iff.mp xm).trans (mem_singleton_iff.mp ym).symm
 · obtain ⟨L,inj⟩:=every_nondegenerate_real_affine_line_has_one_faithful_continuous_real_linear_coordinate a b e
   refine ⟨L,inj.mono ?_⟩
   intro x xm
   rw [segment_eq_image'] at xm
   obtain ⟨t,tm,h⟩:=xm
   exact ⟨t,h⟩

/-- Any segment containing two distinct labels of a common affine
line segment lies altogether in their actual full affine line.
This dimension-free algebraic identity permits exact embedded graph
subdivision in the spatial image as well as in the raw plane. -/
theorem every_closed_real_normed_space_segment_containing_two_distinct_points_lies_on_their_genuine_common_affine_line
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](p q a b:E)
 (am:a∈segment ℝ p q)(bm:b∈segment ℝ p q)(ne:a≠b):
 segment ℝ p q⊆range (fun t:ℝ=>a+t • (b-a)):=by
 intro x xm
 rw [segment_eq_image'] at am bm xm
 obtain ⟨s,sm,se⟩:=am
 obtain ⟨t,tm,te⟩:=bm
 obtain ⟨r,rm,re⟩:=xm
 have st:t-s≠0:=by
   intro z
   have e:=sub_eq_zero.mp z
   exact ne (by rw [←se,←te,e])
 let D:=q-p
 have ba:b-a=(t-s) • D:=by
   rw [←se,←te,sub_smul]
   change p+t • (q-p)-(p+s • (q-p))=t • (q-p)-s • (q-p)
   abel
 have xa:x-a=(r-s) • D:=by
   rw [←se,←re,sub_smul]
   change p+r • (q-p)-(p+s • (q-p))=r • (q-p)-s • (q-p)
   abel
 refine ⟨(r-s)/(t-s),?_⟩
 change a+((r-s)/(t-s)) • (b-a)=x
 rw [ba,smul_smul,div_mul_cancel₀ _ st,←xa]
 abel
end
end GenuineControlledDiskTaming
end


end

/- Source component Dec30CenteredCubeNarrowExactJoinedPage01V1; verified SHA256 94ea518ed88bf4e60e0124f0116036e79d9a3baaaa67fa0a1aacccebb4a5629d. -/
section
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

def normedMaterialSegmentBook {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](S:Finset (E×E)):Set E:=
 ⋃u:↥S,segment ℝ u.val.1 u.val.2

/-- A finite family of actual closed raw straight segments, with
arbitrary crossings, overlaps, degeneracies and repeated endpoints,
has a genuine finite embedded straight-graph subdivision. Its
vertices are actual points of the original segment book, every
subedge belongs to a true original segment, and two distinct
geometric final subedges can meet only at a named endpoint of both.
The finite vertex book includes the endpoints of every original
pairwise intersection, including collinear overlaps. -/
theorem every_finite_real_normed_space_segment_book_has_an_exact_embedded_straight_graph_subdivision_with_only_common_endpoint_intersections
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (S:Finset (E×E))(W:Finset E)
 (wAll:∀w∈W,w∈normedMaterialSegmentBook S):
 ∃V:Finset E,W⊆V∧(∀v∈V,v∈normedMaterialSegmentBook S)∧
 ∃T:Finset (E×E),
 (∀u∈T,u.1∈V∧u.2∈V∧∃v∈S,segment ℝ u.1 u.2⊆segment ℝ v.1 v.2)∧
 normedMaterialSegmentBook S=normedMaterialSegmentBook T∧
 (∀s∈S,∀x∈segment ℝ s.1 s.2,∃u∈T,x∈segment ℝ u.1 u.2∧segment ℝ u.1 u.2⊆segment ℝ s.1 s.2)∧
 (∀u∈T,u.1≠u.2→Disjoint (openSegment ℝ u.1 u.2) (V:Set E))∧
 ∀u∈T,∀v∈T,segment ℝ u.1 u.2=segment ℝ v.1 v.2∨
  segment ℝ u.1 u.2∩segment ℝ v.1 v.2⊆({u.1,u.2}:Set E)∩{v.1,v.2}:=by
 classical
 let I:=↥S
 let seg(i:I):Set E:=segment ℝ i.val.1 i.val.2
 let J:={k:I×I // (seg k.1∩seg k.2).Nonempty}
 letI:Fintype I:=Fintype.ofFinite I
 letI:Fintype J:=Fintype.ofFinite J
 have comp(i:I):IsCompact (seg i):=by
   change IsCompact (segment ℝ i.val.1 i.val.2)
   rw [segment_eq_image_lineMap]
   have cm:Continuous (AffineMap.lineMap (k:=ℝ) i.val.1 i.val.2):=by
     change Continuous (fun t:ℝ=>t • (i.val.2-i.val.1)+i.val.1)
     fun_prop
   exact isCompact_Icc.image cm
 have each(j:J):∃a∈seg j.val.1∩seg j.val.2,∃b∈seg j.val.1∩seg j.val.2,
   seg j.val.1∩seg j.val.2=segment ℝ a b:=by
   obtain ⟨L,inj⟩:=every_actual_real_normed_space_segment_has_one_faithful_continuous_real_linear_coordinate j.val.1.val.1 j.val.1.val.2
   have kc:IsCompact (seg j.val.1∩seg j.val.2):=(comp j.val.1).inter_right (comp j.val.2).isClosed
   have cc:Convex ℝ (seg j.val.1∩seg j.val.2):=(convex_segment (𝕜:=ℝ) _ _).inter (convex_segment (𝕜:=ℝ) _ _)
   exact every_nonempty_compact_convex_set_with_one_faithful_real_linear_coordinate_is_an_actual_closed_segment _ kc j.property cc L (inj.mono (Set.inter_subset_left))
 choose a am b bm eq using each
 let V0:=S.biUnion (fun u=>{u.1,u.2})
 let V1:=Finset.univ.image a
 let V2:=Finset.univ.image b
 let V:=W∪V0∪V1∪V2
 have wSub:W⊆V:=fun x h=>Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h)))))
 have ends(i:I):i.val.1∈V∧i.val.2∈V:=by
   constructor <;> apply Finset.mem_union.mpr <;>left <;>apply Finset.mem_union.mpr <;>left <;>apply Finset.mem_union.mpr <;>right <;>apply Finset.mem_biUnion.mpr
   · exact ⟨i.val,i.property,by simp⟩
   · exact ⟨i.val,i.property,by simp⟩
 have ae(j:J):a j∈V:=Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))))
 have be(j:J):b j∈V:=Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
 have allContained(v:E)(vm:v∈V):v∈normedMaterialSegmentBook S:=by
   rcases Finset.mem_union.mp vm with h|h
   · rcases Finset.mem_union.mp h with h|h
     · rcases Finset.mem_union.mp h with wm|vm
       · exact wAll v wm
       · obtain ⟨u,um,vu⟩:=Finset.mem_biUnion.mp vm
         rcases Finset.mem_insert.mp vu with e|e
         · subst v;exact mem_iUnion.mpr ⟨⟨u,um⟩,left_mem_segment ℝ u.1 u.2⟩
         · have r:v=u.2:=Finset.mem_singleton.mp e
           subst v;exact mem_iUnion.mpr ⟨⟨u,um⟩,right_mem_segment ℝ u.1 u.2⟩
     · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
       exact mem_iUnion.mpr ⟨j.val.1,(am j).1⟩
   · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
     exact mem_iUnion.mpr ⟨j.val.1,(bm j).1⟩
 have split(i:I):∃T:Finset (E×E),
  (∀u∈T,u.1∈V∧u.2∈V∧segment ℝ u.1 u.2⊆seg i∧
    (u.1=u.2∨Disjoint (openSegment ℝ u.1 u.2) (V:Set E)))∧
  seg i=normedMaterialSegmentBook T:=by
   obtain ⟨L,inj⟩:=every_actual_real_normed_space_segment_has_one_faithful_continuous_real_linear_coordinate i.val.1 i.val.2
   exact every_actual_material_segment_with_one_faithful_real_linear_coordinate_subdivides_at_its_arbitrary_finite_vertex_book _ _ V (ends i).1 (ends i).2 L inj
 choose Sub sb sc using split
 let T:=Finset.univ.biUnion Sub
 have every(u:E×E)(um:u∈T):
   ∃i:I,u∈Sub i∧u.1∈V∧u.2∈V∧segment ℝ u.1 u.2⊆seg i∧
    (u.1=u.2∨Disjoint (openSegment ℝ u.1 u.2) (V:Set E)):=by
   obtain ⟨i,_,m⟩:=Finset.mem_biUnion.mp um
   exact ⟨i,m,(sb i u m).1,(sb i u m).2.1,(sb i u m).2.2.1,(sb i u m).2.2.2⟩
 refine ⟨V,wSub,allContained,T,?_,?_,?_,?_,?_⟩
 · intro u um;obtain ⟨i,m,uv1,uv2,us,_⟩:=every u um
   exact ⟨uv1,uv2,i.val,i.property,us⟩
 · ext x;constructor
   · intro h
     obtain ⟨i,xi⟩:=mem_iUnion.mp h
     change x∈seg i at xi
     rw [sc i] at xi
     obtain ⟨u,xu⟩:=mem_iUnion.mp xi
     exact mem_iUnion.mpr ⟨⟨u.val,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,u.property⟩⟩,xu⟩
   · intro h
     obtain ⟨u,xu⟩:=mem_iUnion.mp h
     obtain ⟨i,_,_,_,su,_⟩:=every u.val u.property
     exact mem_iUnion.mpr ⟨i,su xu⟩
 · intro s sm x xm
   let i:I:=⟨s,sm⟩
   have xi:x∈seg i:=xm
   rw [sc i] at xi
   obtain ⟨u,ux⟩:=mem_iUnion.mp xi
   refine ⟨u.val,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,u.property⟩,ux,(sb i u.val u.property).2.2.1⟩
 · intro u um ne
   obtain ⟨_,_,_,_,_,avoid⟩:=every u um
   exact avoid.resolve_left ne
 · intro u um v vm
   obtain ⟨i,_,uv1,uv2,us,ua⟩:=every u um
   obtain ⟨j,_,vv1,vv2,vs,va⟩:=every v vm
   by_cases same:segment ℝ u.1 u.2=segment ℝ v.1 v.2
   · exact Or.inl same
   refine Or.inr ?_
   intro x hx
   have uend:x∈({u.1,u.2}:Set E)→x∈V:=by
     intro e;rcases Set.mem_insert_iff.mp e with h|h
     · simpa [h] using uv1
     · have e':x=u.2:=Set.mem_singleton_iff.mp h;simpa [e'] using uv2
   have vend:x∈({v.1,v.2}:Set E)→x∈V:=by
     intro e;rcases Set.mem_insert_iff.mp e with h|h
     · simpa [h] using vv1
     · have e':x=v.2:=Set.mem_singleton_iff.mp h;simpa [e'] using vv2
   have both(xv:x∈V):x∈({u.1,u.2}:Set E)∩{v.1,v.2}:=by
     constructor
     · by_contra ne
       have n1:x≠u.1:=fun e=>ne (by simp [e])
       have n2:x≠u.2:=fun e=>ne (by simp [e])
       have u12:u.1≠u.2:=by
         intro e;have h:=hx.1;rw [e,segment_same] at h;exact n2 (mem_singleton_iff.mp h)
       exact (Set.disjoint_left.mp (ua.resolve_left u12))
         (every_true_closed_segment_nonendpoint_lies_in_its_actual_open_segment _ _ _ hx.1 n1 n2) xv
     · by_contra ne
       have n1:x≠v.1:=fun e=>ne (by simp [e])
       have n2:x≠v.2:=fun e=>ne (by simp [e])
       have v12:v.1≠v.2:=by
         intro e;have h:=hx.2;rw [e,segment_same] at h;exact n2 (mem_singleton_iff.mp h)
       exact (Set.disjoint_left.mp (va.resolve_left v12))
         (every_true_closed_segment_nonendpoint_lies_in_its_actual_open_segment _ _ _ hx.2 n1 n2) xv
   by_cases xv:x∈V
   · exact both xv
   exfalso
   have xua:x≠u.1:=fun e=>xv (e.symm ▸ uv1)
   have xub:x≠u.2:=fun e=>xv (e.symm ▸ uv2)
   have xva:x≠v.1:=fun e=>xv (e.symm ▸ vv1)
   have xvb:x≠v.2:=fun e=>xv (e.symm ▸ vv2)
   have xu: x∈openSegment ℝ u.1 u.2:=every_true_closed_segment_nonendpoint_lies_in_its_actual_open_segment _ _ _ hx.1 xua xub
   have xv':x∈openSegment ℝ v.1 v.2:=every_true_closed_segment_nonendpoint_lies_in_its_actual_open_segment _ _ _ hx.2 xva xvb
   have u12:u.1≠u.2:=by
     intro e;have h:=hx.1;rw [e,segment_same] at h;exact xub (mem_singleton_iff.mp h)
   have v12:v.1≠v.2:=by
     intro e;have h:=hx.2;rw [e,segment_same] at h;exact xvb (mem_singleton_iff.mp h)
   let k:J:=⟨(i,j),⟨x,us hx.1,vs hx.2⟩⟩
   have ne:a k≠b k:=by
     intro e
     have h:x∈segment ℝ (a k) (b k):=eq k ▸ ⟨us hx.1,vs hx.2⟩
     rw [e,segment_same] at h
     exact xv ((mem_singleton_iff.mp h).symm ▸ be k)
   let K:=range (fun t:ℝ=>a k+t • (b k-a k))
   have ik:seg i⊆K:=every_closed_real_normed_space_segment_containing_two_distinct_points_lies_on_their_genuine_common_affine_line _ _ _ _ (am k).1 (bm k).1 ne
   have jk:seg j⊆K:=every_closed_real_normed_space_segment_containing_two_distinct_points_lies_on_their_genuine_common_affine_line _ _ _ _ (am k).2 (bm k).2 ne
   obtain ⟨L,Li⟩:=every_nondegenerate_real_affine_line_has_one_faithful_continuous_real_linear_coordinate _ _ ne
   exact same (two_vertex_book_avoiding_open_segments_on_one_common_faithful_line_with_an_open_overlap_have_equal_closed_segments
     (V:Set E) K L Li _ _ _ _ u12 v12 (us.trans ik) (vs.trans jk) uv1 uv2 vv1 vv2
     (ua.resolve_left u12) (va.resolve_left v12) x xu xv')
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Two equal nondegenerate geometric edges of a true vertex-avoiding
closed segment graph have exactly the same endpoint pair, possibly
reversed. The ambient real normed vector space is arbitrary. -/
theorem every_equal_nondegenerate_closed_segment_with_vertex_avoiding_interior_and_named_endpoints_has_exact_same_or_reversed_endpoints
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (V:Set E)(a b c d:E)(ap:a∈V)(bp:b∈V)(ne:a≠b)
 (e:segment ℝ a b=segment ℝ c d)
 (dis:Disjoint (openSegment ℝ c d) V):
 (a=c∧b=d)∨(a=d∧b=c):=by
 have ep(x:E)(xm:x∈segment ℝ c d)(xv:x∈V):x=c∨x=d:=by
   by_contra h
   push_neg at h
   exact (Set.disjoint_left.mp dis)
     (every_true_closed_segment_nonendpoint_lies_in_its_actual_open_segment _ _ _ xm h.1 h.2) xv
 have ae:=ep a (e ▸ left_mem_segment ℝ a b) ap
 have be:=ep b (e ▸ right_mem_segment ℝ a b) bp
 rcases ae with ac|ad <;> rcases be with bc|bd
 · exact False.elim (ne (ac.trans bc.symm))
 · exact Or.inl ⟨ac,bd⟩
 · exact Or.inr ⟨ad,bc⟩
 · exact False.elim (ne (ad.trans bd.symm))
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Positive linear projective normalization on a real vector space
preserves the ENTIRE closed geometric segment, with the exact
fractional-linear change of its barycentric coordinate. On a
fixed signed cube face, this is normalization of material rays
to that face. -/
theorem every_positive_linear_projective_normalization_maps_an_actual_closed_segment_exactly_onto_the_normalized_endpoint_segment
 {E:Type*}[AddCommGroup E][Module ℝ E]
 (L:E→ₗ[ℝ]ℝ)(a b:E)(ap:0<L a)(bp:0<L b):
 let F:E→E:=fun x=>(L x)⁻¹ • x
 F '' segment ℝ a b=segment ℝ (F a) (F b):=by
 classical
 dsimp only
 let F:E→E:=fun x=>(L x)⁻¹ • x
 let A:=L a
 let B:=L b
 have form(t:ℝ)(tm:t∈Icc (0:ℝ) 1):
   ∃s∈Icc (0:ℝ) 1,s=t*B/((1-t)*A+t*B)∧
   F (AffineMap.lineMap a b t)=AffineMap.lineMap (F a) (F b) s:=by
   let D:ℝ:=(1-t)*A+t*B
   have p:0<D:=by
     dsimp only [D,A,B]
     by_cases h:t=0
     · rw [h];simp [ap]
     · have tpos:0<t:=lt_of_le_of_ne tm.1 (fun e=>h e.symm)
       exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [tm.2]) ap.le) (mul_pos tpos bp)
   let s:=t*B/D
   have sm:s∈Icc (0:ℝ) 1:=⟨div_nonneg (mul_nonneg tm.1 bp.le) p.le,(div_le_one p).mpr (by dsimp only [D];nlinarith [mul_nonneg (show 0≤1-t by linarith [tm.2]) ap.le])⟩
   have ld:L (AffineMap.lineMap a b t)=D:=by
     rw [AffineMap.lineMap_apply_module,map_add,map_smul,map_smul]
     rfl
   have c1:D⁻¹*(1-t)=(1-s)*A⁻¹:=by
     have an:A≠0:=ap.ne'
     have sd:s*D=t*B:=div_mul_cancel₀ _ p.ne'
     apply mul_left_cancel₀ (mul_ne_zero p.ne' an)
     calc
       D*A*(D⁻¹*(1-t))=(D*D⁻¹)*A*(1-t):=by ring
       _=A*(1-t):=by rw [mul_inv_cancel₀ p.ne',one_mul]
       _=D-s*D:=by rw [sd];dsimp only [D];ring
       _=D*(1-s)*(A*A⁻¹):=by rw [mul_inv_cancel₀ an,mul_one];ring
       _=D*A*((1-s)*A⁻¹):=by ring
   have c2:D⁻¹*t=s*B⁻¹:=by
     dsimp only [s,D,A,B]
     field_simp [p.ne',ap.ne',bp.ne']
     <;> ring
   refine ⟨s,sm,rfl,?_⟩
   change (L (AffineMap.lineMap a b t))⁻¹ • AffineMap.lineMap a b t=AffineMap.lineMap (A⁻¹ • a) (B⁻¹ • b) s
   rw [ld,AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,c1,c2]
 change F '' segment ℝ a b=segment ℝ (F a) (F b)
 rw [segment_eq_image_lineMap,segment_eq_image_lineMap]
 ext x;constructor
 · rintro ⟨z,⟨t,tm,rfl⟩,eq⟩
   obtain ⟨s,sm,_,read⟩:=form t tm
   exact ⟨s,sm,read.symm.trans eq⟩
 · rintro ⟨s,sm,rfl⟩
   let E0:ℝ:=(1-s)*B+s*A
   have epos:0<E0:=by
     dsimp only [E0,B,A]
     by_cases e:s=0
     · rw [e];simp [bp]
     · have sp:0<s:=lt_of_le_of_ne sm.1 (fun v=>e v.symm)
       exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [sm.2]) bp.le) (mul_pos sp ap)
   let t:=s*A/E0
   have tm:t∈Icc (0:ℝ) 1:=⟨div_nonneg (mul_nonneg sm.1 ap.le) epos.le,(div_le_one epos).mpr (by dsimp only [E0];nlinarith [mul_nonneg (show 0≤1-s by linarith [sm.2]) bp.le])⟩
   obtain ⟨u,um,ue,read⟩:=form t tm
   have ut:u=s:=by
     rw [ue]
     have Dp:0<(1-t)*A+t*B:=by
       by_cases h:t=0
       · rw [h];simp [A,ap]
       · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [tm.2]) ap.le) (mul_pos (lt_of_le_of_ne tm.1 (fun x=>h x.symm)) bp)
     apply (div_eq_iff Dp.ne').mpr
     have te:t*E0=s*A:=div_mul_cancel₀ _ epos.ne'
     apply mul_right_cancel₀ epos.ne'
     calc
       t*B*E0=(t*E0)*B:=by ring
       _=s*A*B:=by rw [te]
       _=s*(A*E0-(s*A)*A+(s*A)*B):=by dsimp only [E0];ring
       _=s*(A*E0-(t*E0)*A+(t*E0)*B):=by rw [te]
       _=s*((1-t)*A+t*B)*E0:=by ring
   refine ⟨AffineMap.lineMap a b t,⟨t,tm,rfl⟩,?_⟩
   rw [read,ut]
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A polyhedral norm represented by finitely many actual linear
readings makes radial unit normalization of an origin-avoiding
closed segment an EXACT finite polygonal path. Split only where
the maximal signed linear reading changes; each true closed
convex piece maps by a single positive projective clock to one
whole straight segment of the unit polyhedral surface. -/
theorem every_origin_avoiding_closed_segment_in_a_normed_space_with_a_finite_linear_norm_shelf_has_an_exact_finite_straight_segment_normalized_direction_image
 {E I:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][Finite I]
 (L:I→E→L[ℝ]ℝ)
 (lower:∀x i,L i x≤‖x‖)
 (attain:∀x:E,∃i,L i x=‖x‖)
 (a b:E)(away:(0:E)∉segment ℝ a b):
 let F:E→E:=fun x=>‖x‖⁻¹ • x
 ∃T:Finset (E×E),F '' segment ℝ a b=normedMaterialSegmentBook T∧
  ∀u∈T,segment ℝ u.1 u.2⊆sphere (0:E) 1:=by
 classical
 dsimp only
 letI:Fintype I:=Fintype.ofFinite I
 let F:E→E:=fun x=>‖x‖⁻¹ • x
 let S:=segment ℝ a b
 have sc:IsCompact S:=by
   change IsCompact (segment ℝ a b)
   rw [segment_eq_image_lineMap]
   have cm:Continuous (AffineMap.lineMap (k:=ℝ) a b):=by
     change Continuous (fun t:ℝ=>t • (b-a)+a)
     fun_prop
   exact isCompact_Icc.image cm
 let Cell(i:I):Set E:=S∩{x|∀j,L j x≤L i x}
 have cclosed(i:I):IsClosed (Cell i):=by
   have e:{x:E|∀j,L j x≤L i x}=⋂j,{x:E|L j x≤L i x}:=by ext x;simp
   change IsClosed (S∩{x:E|∀j,L j x≤L i x})
   rw [e]
   exact sc.isClosed.inter (isClosed_iInter (fun j=>isClosed_le (L j).continuous (L i).continuous))
 have cc(i:I):IsCompact (Cell i):=sc.of_isClosed_subset (cclosed i) inter_subset_left
 have cv(i:I):Convex ℝ (Cell i):=by
   intro x xm y ym s t sn tn tot
   refine ⟨(convex_segment (𝕜:=ℝ) a b) xm.1 ym.1 sn tn tot,?_⟩
   intro j
   change L j (s • x+t • y)≤L i (s • x+t • y)
   rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul]
   exact add_le_add (mul_le_mul_of_nonneg_left (xm.2 j) sn) (mul_le_mul_of_nonneg_left (ym.2 j) tn)
 have ne0(x:E)(xm:x∈S):x≠0:=fun e=>away (e ▸ xm)
 have read(i:I)(x:E)(xm:x∈Cell i):L i x=‖x‖:=by
   obtain ⟨j,hj⟩:=attain x
   exact le_antisymm (lower x i) (hj ▸ xm.2 j)
 have imageUnit(x:E)(xm:x∈S):F x∈sphere (0:E) 1:=by
   rw [mem_sphere,dist_zero_right]
   dsimp only [F]
   have h:0<‖x‖:=norm_pos_iff.mpr (ne0 x xm)
   rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le),inv_mul_cancel₀ h.ne']
 obtain ⟨P,Pinj⟩:=every_actual_real_normed_space_segment_has_one_faithful_continuous_real_linear_coordinate a b
 have each(i:I):∃T:Finset (E×E),F '' Cell i=normedMaterialSegmentBook T∧
   ∀u∈T,segment ℝ u.1 u.2⊆sphere (0:E) 1:=by
   by_cases e:(Cell i).Nonempty
   · obtain ⟨p,pm,q,qm,pq⟩:=every_nonempty_compact_convex_set_with_one_faithful_real_linear_coordinate_is_an_actual_closed_segment (Cell i) (cc i) e (cv i) P (Pinj.mono inter_subset_left)
     let G:E→E:=fun x=>(L i x)⁻¹ • x
     have pp:0<L i p:=by rw [read i p pm];exact norm_pos_iff.mpr (ne0 p pm.1)
     have qp:0<L i q:=by rw [read i q qm];exact norm_pos_iff.mpr (ne0 q qm.1)
     have eq:F '' Cell i=G '' Cell i:=by
       apply image_congr
       intro x xm
       change ‖x‖⁻¹ • x=(L i x)⁻¹ • x
       rw [read i x xm]
     have h:=every_positive_linear_projective_normalization_maps_an_actual_closed_segment_exactly_onto_the_normalized_endpoint_segment (L i).toLinearMap p q pp qp
     change G '' segment ℝ p q=segment ℝ (G p) (G q) at h
     have img:F '' Cell i=segment ℝ (G p) (G q):=by rw [eq,pq,h]
     refine ⟨{(G p,G q)},?_,?_⟩
     · rw [img]
       ext x
       simp [normedMaterialSegmentBook]
     · intro u um x xm
       have z:u=(G p,G q):=Finset.mem_singleton.mp um
       rw [z] at xm
       rw [←img] at xm
       obtain ⟨x0,hx,rfl⟩:=xm
       exact imageUnit x0 hx.1
   · refine ⟨∅,?_,?_⟩
     · rw [Set.not_nonempty_iff_eq_empty.mp e,image_empty]
       simp [normedMaterialSegmentBook]
     · intro u um;exact False.elim (Finset.notMem_empty _ um)
 choose T ti unit using each
 let Out:=Finset.univ.biUnion T
 refine ⟨Out,?_,?_⟩
 · ext x;constructor
   · rintro ⟨z,zm,rfl⟩
     obtain ⟨i,hi⟩:=attain z
     have zc:z∈Cell i:=⟨zm,fun j=>by rw [hi];exact lower z j⟩
     have q:F z∈normedMaterialSegmentBook (T i):=(ti i) ▸ mem_image_of_mem F zc
     obtain ⟨u,um⟩:=mem_iUnion.mp q
     exact mem_iUnion.mpr ⟨⟨u.val,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,u.property⟩⟩,um⟩
   · intro xm
     obtain ⟨u,um⟩:=mem_iUnion.mp xm
     obtain ⟨i,_,ui⟩:=Finset.mem_biUnion.mp u.property
     have h:x∈normedMaterialSegmentBook (T i):=mem_iUnion.mpr ⟨⟨u.val,ui⟩,um⟩
     rw [←ti i] at h
     obtain ⟨z,zm,eq⟩:=h
     exact ⟨z,zm.1,eq⟩
 · intro u um
   obtain ⟨i,_,ui⟩:=Finset.mem_biUnion.mp um
   exact unit i u ui
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

def stockTripleCoordinateReading (j:Fin 3):SpatialCoordinateTriple→L[ℝ]ℝ:=
  if j=0 then (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) ℝ)
  else if j=1 then (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) ℝ)
  else ContinuousLinearMap.snd ℝ (ℝ×ℝ) ℝ

def stockTripleSignedCoordinateReading (i:Fin 3×Bool):SpatialCoordinateTriple→L[ℝ]ℝ:=
 if i.2 then stockTripleCoordinateReading i.1 else -stockTripleCoordinateReading i.1

theorem actual_spatial_triple_max_norm_is_exactly_the_maximum_of_its_six_signed_linear_coordinate_readings :
 (∀x i,stockTripleSignedCoordinateReading i x≤‖x‖)∧
 ∀x:SpatialCoordinateTriple,∃i,stockTripleSignedCoordinateReading i x=‖x‖:=by
 have read0(x:SpatialCoordinateTriple):stockTripleCoordinateReading 0 x=x.1.1:=by simp [stockTripleCoordinateReading]
 have read1(x:SpatialCoordinateTriple):stockTripleCoordinateReading 1 x=x.1.2:=by simp [stockTripleCoordinateReading]
 have read2(x:SpatialCoordinateTriple):stockTripleCoordinateReading 2 x=x.2:=by simp [stockTripleCoordinateReading]
 have norm(x:SpatialCoordinateTriple):‖x‖=max (max |x.1.1| |x.1.2|) |x.2|:=by
   rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
 constructor
 · intro x i
   have b1:|x.1.1|≤‖x‖:=by rw [norm];exact (le_max_left _ _).trans (le_max_left _ _)
   have b2:|x.1.2|≤‖x‖:=by rw [norm];exact (le_max_right _ _).trans (le_max_left _ _)
   have b3:|x.2|≤‖x‖:=by rw [norm];exact le_max_right _ _
   rcases i with ⟨j,c⟩
   fin_cases j <;> cases c <;> simp [stockTripleSignedCoordinateReading,read0,read1,read2]
   · exact (neg_le_abs _).trans b1
   · exact (le_abs_self _).trans b1
   · exact (neg_le_abs _).trans b2
   · exact (le_abs_self _).trans b2
   · exact (neg_le_abs _).trans b3
   · exact (le_abs_self _).trans b3
 · intro x
   have pick:∃j:Fin 3,|stockTripleCoordinateReading j x|=‖x‖:=by
     rw [norm]
     by_cases h:|x.1.1|≤|x.1.2|
     · rw [max_eq_right h]
       by_cases e:|x.1.2|≤|x.2|
       · exact ⟨2,by rw [read2,max_eq_right e]⟩
       · exact ⟨1,by rw [read1,max_eq_left (le_of_not_ge e)]⟩
     · rw [max_eq_left (le_of_not_ge h)]
       by_cases e:|x.1.1|≤|x.2|
       · exact ⟨2,by rw [read2,max_eq_right e]⟩
       · exact ⟨0,by rw [read0,max_eq_left (le_of_not_ge e)]⟩
   obtain ⟨j,hj⟩:=pick
   by_cases e:0 ≤ stockTripleCoordinateReading j x
   · exact ⟨(j,true),by simpa [stockTripleSignedCoordinateReading,abs_of_nonneg e] using hj⟩
   · exact ⟨(j,false),by simpa [stockTripleSignedCoordinateReading,abs_of_neg (lt_of_not_ge e)] using hj⟩

/-- Normalized directions along any nonzero spatial affine segment
form an exact finite closed-segment book on the actual max-norm
unit cube surface. This enables polygonal link constructions
without converting spherical great circles into unproved planar
polygons under stereographic projection. -/
theorem every_origin_avoiding_spatial_triple_segment_has_an_exact_finite_polygonal_normalized_direction_path_on_the_unit_cube_surface
 (a b:SpatialCoordinateTriple)(away:(0:SpatialCoordinateTriple)∉segment ℝ a b):
 let F:SpatialCoordinateTriple→SpatialCoordinateTriple:=fun x=>‖x‖⁻¹ • x
 ∃T:Finset (SpatialCoordinateTriple×SpatialCoordinateTriple),
 F '' segment ℝ a b=normedMaterialSegmentBook T∧
  ∀u∈T,segment ℝ u.1 u.2⊆sphere (0:SpatialCoordinateTriple) 1:=by
 exact every_origin_avoiding_closed_segment_in_a_normed_space_with_a_finite_linear_norm_shelf_has_an_exact_finite_straight_segment_normalized_direction_image stockTripleSignedCoordinateReading actual_spatial_triple_max_norm_is_exactly_the_maximum_of_its_six_signed_linear_coordinate_readings.1 actual_spatial_triple_max_norm_is_exactly_the_maximum_of_its_six_signed_linear_coordinate_readings.2 a b away
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- All six faces of the actual spatial max-norm cube have exact
affine raw pair charts, not a spherical stereographic substitute. -/
def stockCubeFaceInsert(i:Fin 3×Bool):RawCoordinatePair→ᵃ[ℝ]SpatialCoordinateTriple:=
 let s:ℝ:=if i.2 then 1 else -1
 let X:RawCoordinatePair→ᵃ[ℝ]ℝ:=(LinearMap.fst ℝ ℝ ℝ).toAffineMap
 let Y:RawCoordinatePair→ᵃ[ℝ]ℝ:=(LinearMap.snd ℝ ℝ ℝ).toAffineMap
 let Z:RawCoordinatePair→ᵃ[ℝ]ℝ:=AffineMap.const ℝ RawCoordinatePair s
 if i.1=0 then (Z.prod X).prod Y
 else if i.1=1 then (X.prod Z).prod Y
 else (X.prod Y).prod Z

def stockCubeFaceRead(i:Fin 3×Bool):SpatialCoordinateTriple→L[ℝ]RawCoordinatePair:=
 let X:=stockTripleCoordinateReading 0
 let Y:=stockTripleCoordinateReading 1
 let Z:=stockTripleCoordinateReading 2
 if i.1=0 then Y.prod Z else if i.1=1 then X.prod Z else X.prod Y

theorem each_actual_unit_cube_face_has_exact_affine_raw_pair_coordinates_with_two_sided_inverse_and_true_max_norm_geometry:
 (∀i x,stockCubeFaceRead i (stockCubeFaceInsert i x)=x)∧
 (∀i x,stockTripleSignedCoordinateReading i (stockCubeFaceInsert i x)=1)∧
 (∀i z,stockTripleSignedCoordinateReading i z=1→stockCubeFaceInsert i (stockCubeFaceRead i z)=z)∧
 (∀i x,‖stockCubeFaceInsert i x‖=max 1 ‖x‖)∧
 ∀i x z,dist (stockCubeFaceInsert i x) (stockCubeFaceInsert i z)=dist x z:=by
 constructor
 · rintro ⟨i,s⟩ x
   fin_cases i <;> cases s <;>simp [stockCubeFaceInsert,stockCubeFaceRead,stockTripleCoordinateReading]
 constructor
 · rintro ⟨i,s⟩ x
   fin_cases i <;> cases s <;>simp [stockCubeFaceInsert,stockTripleSignedCoordinateReading,stockTripleCoordinateReading]
 constructor
 · rintro ⟨i,s⟩ z h
   rcases z with ⟨⟨a,b⟩,c⟩
   fin_cases i <;>cases s <;>simp [stockCubeFaceInsert,stockCubeFaceRead,stockTripleSignedCoordinateReading,stockTripleCoordinateReading] at h ⊢
   all_goals linarith
 constructor
 · rintro ⟨i,s⟩ x
   rcases x with ⟨a,b⟩
   fin_cases i <;>cases s <;>simp [stockCubeFaceInsert,Prod.norm_def,Real.norm_eq_abs,max_assoc,max_comm,max_left_comm]
 · rintro ⟨i,s⟩ x z
   rcases x with ⟨a,b⟩
   rcases z with ⟨c,d⟩
   fin_cases i <;>cases s <;>simp [stockCubeFaceInsert,Prod.dist_eq,max_assoc,max_comm,max_left_comm,dist_nonneg]
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

def stockPuncturedCubeRegion(r:ℝ):Set SpatialCoordinateTriple:=
 {z|‖z‖=1∧(z.2≠1∨r≤‖z.1‖)}

def stockCubeChartSlope(r:ℝ):ℝ:=(2-r)/(2*(1-r))
def stockCubeChartIntercept(r:ℝ):ℝ:=stockCubeChartSlope r-1
def stockCubeChartClearance(r:ℝ):ℝ:=2+stockCubeChartIntercept r

def stockCubeChartHeight(r:ℝ)(z:SpatialCoordinateTriple):ℝ:=
 min (2-z.2) (stockCubeChartSlope r*‖z.1‖-stockCubeChartIntercept r+stockCubeChartClearance r*(1-z.2))

def stockPuncturedCubeCamera(r:ℝ)(z:SpatialCoordinateTriple):RawCoordinatePair:=
 (stockCubeChartHeight r z)⁻¹ • z.1

/-- Explicit positive projective chart heights on the actual cube
minus a small open square centered on its top face. The bottom,
side and top annulus branches are respectively compressed toward
radius 1/3, mapped to radii 1/3 through 1, and expanded/reversed
to radii 1 through 2 by a positive affine reciprocal height. This
is the analytic geometry of an exact planar chart, not a prior
claim of its injectivity/surjectivity or finite-affine realization. -/
theorem a_truncated_actual_cube_with_a_small_open_top_square_removed_has_one_positive_piecewise_affine_projective_chart_height_with_exact_three_physical_norm_branches
 (r:ℝ)(rp:0<r)(r1:r<1):
 let a:=stockCubeChartSlope r
 let b:=stockCubeChartIntercept r
 let k:=stockCubeChartClearance r
 1<a∧0<b∧b=a-1∧a*r-b=r/2∧1≤k∧
 ∀z∈stockPuncturedCubeRegion r,
  ‖z.1‖≤1∧-1≤z.2∧z.2≤1∧0<stockCubeChartHeight r z∧
  (z.2= -1→stockCubeChartHeight r z=3)∧
  (z.2=1→ r≤‖z.1‖∧stockCubeChartHeight r z=a*‖z.1‖-b)∧
  (z.2≠ -1→z.2≠1→‖z.1‖=1∧stockCubeChartHeight r z=2-z.2)∧
  ‖stockPuncturedCubeCamera r z‖=‖z.1‖/stockCubeChartHeight r z:=by
 dsimp only
 let a:=stockCubeChartSlope r
 let b:=stockCubeChartIntercept r
 let k:=stockCubeChartClearance r
 have den:0<2*(1-r):=mul_pos (by norm_num) (sub_pos.mpr r1)
 have ap:1<a:=by
   change 1<(2-r)/(2*(1-r))
   exact (lt_div_iff₀ den).mpr (by linarith)
 have ap0:0≤a:=by linarith
 have be:b=a-1:=rfl
 have bp:0<b:=by rw [be];linarith
 have bpHalf:a*r-b=r/2:=by
   dsimp [a,b,stockCubeChartSlope,stockCubeChartIntercept]
   field_simp [show 1-r≠0 by linarith]
   <;>ring
 have ke:k=2+b:=rfl
 have k1:1≤k:=by rw [ke];linarith
 refine ⟨ap,bp,be,bpHalf,k1,?_⟩
 intro z zm
 have maxnorm:max ‖z.1‖ |z.2|=1:=by
   rw [←Real.norm_eq_abs,←Prod.norm_def]
   exact zm.1
 have xy:‖z.1‖≤1:=(le_max_left _ _).trans_eq maxnorm
 have zz:|z.2|≤1:=(le_max_right _ _).trans_eq maxnorm
 obtain ⟨zl,zu⟩:=abs_le.mp zz
 have top(z1:z.2=1):r≤‖z.1‖∧stockCubeChartHeight r z=a*‖z.1‖-b:=by
   have rlo: r≤‖z.1‖:=zm.2.resolve_left (fun h=>h z1)
   have hi:a*‖z.1‖-b≤1:=by nlinarith [mul_le_mul_of_nonneg_left xy ap0]
   refine ⟨rlo,?_⟩
   change min (2-z.2) (a*‖z.1‖-b+k*(1-z.2))=_
   rw [z1]
   norm_num
   linarith
 have bottom(z0:z.2= -1):stockCubeChartHeight r z=3:=by
   have lo:3≤a*‖z.1‖-b+k*2:=by nlinarith [mul_nonneg ap0 (norm_nonneg z.1)]
   change min (2-z.2) (a*‖z.1‖-b+k*(1-z.2))=_
   rw [z0]
   norm_num
   exact lo
 have side(zl0:z.2≠ -1)(zu0:z.2≠1):‖z.1‖=1∧stockCubeChartHeight r z=2-z.2:=by
   have lt:|z.2|<1:=abs_lt.mpr ⟨lt_of_le_of_ne zl (fun e=>zl0 e.symm),lt_of_le_of_ne zu zu0⟩
   have nr:‖z.1‖=1:=by
     rcases le_total ‖z.1‖ |z.2| with h|h
     · rw [max_eq_right h] at maxnorm
       exact False.elim (lt.ne maxnorm)
     · rwa [max_eq_left h] at maxnorm
   have lo:2-z.2≤a*‖z.1‖-b+k*(1-z.2):=by
     rw [nr,mul_one,be]
     nlinarith [mul_le_mul_of_nonneg_right k1 (sub_nonneg.mpr zu)]
   exact ⟨nr,min_eq_left lo⟩
 have pos:0<stockCubeChartHeight r z:=by
   by_cases e:z.2=1
   · obtain ⟨rlo,eq⟩:=top e
     rw [eq]
     have h:a*r-b≤a*‖z.1‖-b:=sub_le_sub_right (mul_le_mul_of_nonneg_left rlo ap0) _
     rw [bpHalf] at h
     exact (half_pos rp).trans_le h
   · by_cases d0:z.2= -1
     · rw [bottom d0];norm_num
     · rw [(side d0 e).2];linarith
 refine ⟨xy,zl,zu,pos,bottom,top,side,?_⟩
 change ‖(stockCubeChartHeight r z)⁻¹ • z.1‖=_
 rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),div_eq_mul_inv,mul_comm]
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact raw sphere geometry in the max metric actually used on the raw
coordinate pair. Obtain all four closed straight sides, without a change
to Euclidean norm or a circular parametrization. -/
theorem every_actual_raw_max_norm_sphere_has_an_exact_finite_closed_segment_book
 (c:RawCoordinatePair)(a:ℝ)(ap:0≤a):
 ∃S:Finset (RawCoordinatePair×RawCoordinatePair),sphere c a=stockRawSegmentBook S:=by
 classical
 let I:=Bool×Bool
 let L(i:I):RawCoordinatePair→L[ℝ]ℝ:=if i.1 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
 let R(i:I):RawCoordinatePair→L[ℝ]ℝ:=if i.1 then ContinuousLinearMap.snd ℝ ℝ ℝ else ContinuousLinearMap.fst ℝ ℝ ℝ
 let d(b:Bool):ℝ:=if b then a else -a
 have da(b:Bool):|d b|=a:=by cases b <;>simp [d,abs_of_nonneg ap]
 let Cell(i:I):Set RawCoordinatePair:=closedBall c a∩(L i) ⁻¹' ({L i c+d i.2}:Set ℝ)
 have cl(i:I):IsClosed ((L i) ⁻¹' ({L i c+d i.2}:Set ℝ)):=isClosed_singleton.preimage (L i).continuous
 have cp(i:I):IsCompact (Cell i):=(isCompact_closedBall c a).inter_right (cl i)
 have cv(i:I):Convex ℝ (Cell i):=(convex_closedBall c a).inter ((convex_singleton _).linear_preimage (L i).toLinearMap)
 have face(i:I)(x:RawCoordinatePair)(h:x∈Cell i):L i x=L i c+d i.2:=h.2
 have inj(i:I):InjOn (R i) (Cell i):=by
   intro x hx y hy e
   have e1:L i x=L i y:=(face i x hx).trans (face i y hy).symm
   rcases i with ⟨b,z⟩
   cases b
   · exact Prod.ext (by simpa [R] using e) (by simpa [L] using e1)
   · exact Prod.ext (by simpa [L] using e1) (by simpa [R] using e)
 have metric(x:RawCoordinatePair):dist x c=max |x.1-c.1| |x.2-c.2|:=by
   rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
 have sideBound(i:I)(x:RawCoordinatePair)(h:x∈Cell i):dist x c=a:=by
   have upper:=mem_closedBall.mp h.1
   have side:|L i x-L i c|=a:=by rw [face i x h];convert da i.2 using 2;ring
   have le:a≤dist x c:=by
     rw [←side,metric]
     rcases i with ⟨b,z⟩
     cases b
     · exact le_max_right _ _
     · exact le_max_left _ _
   exact le_antisymm upper le
 have cover:sphere c a=⋃i,Cell i:=by
   ext x;constructor
   · intro hx
     have h:=mem_sphere.mp hx
     have both:max |x.1-c.1| |x.2-c.2|=a:=(metric x).symm.trans h
     have one:|x.1-c.1|=a∨|x.2-c.2|=a:=by
       by_cases e:|x.1-c.1|≤|x.2-c.2|
       · exact Or.inr ((max_eq_right e).symm.trans both)
       · exact Or.inl ((max_eq_left (le_of_not_ge e)).symm.trans both)
     have first:x∈closedBall c a:=mem_closedBall.mpr h.le
     rcases one with e|e
     · by_cases s:0≤x.1-c.1
       · have v:x.1=c.1+a:=by rw [abs_of_nonneg s] at e;linarith
         exact mem_iUnion.mpr ⟨(true,true),first,by simpa [L,d] using v⟩
       · have v:x.1=c.1-a:=by rw [abs_of_neg (lt_of_not_ge s)] at e;linarith
         exact mem_iUnion.mpr ⟨(true,false),first,by simpa [L,d,sub_eq_add_neg] using v⟩
     · by_cases s:0≤x.2-c.2
       · have v:x.2=c.2+a:=by rw [abs_of_nonneg s] at e;linarith
         exact mem_iUnion.mpr ⟨(false,true),first,by simpa [L,d] using v⟩
       · have v:x.2=c.2-a:=by rw [abs_of_neg (lt_of_not_ge s)] at e;linarith
         exact mem_iUnion.mpr ⟨(false,false),first,by simpa [L,d,sub_eq_add_neg] using v⟩
   · intro h
     obtain ⟨i,hi⟩:=mem_iUnion.mp h
     exact mem_sphere.mpr (sideBound i x hi)
 let J:={i:I//(Cell i).Nonempty}
 letI:Fintype J:=Fintype.ofFinite J
 have each(j:J):∃p∈Cell j.val,∃q∈Cell j.val,Cell j.val=segment ℝ p q:=
   every_nonempty_compact_convex_set_with_one_faithful_real_linear_coordinate_is_an_actual_closed_segment _ (cp j.val) j.property (cv j.val) (R j.val) (inj j.val)
 choose p pm q qm eq using each
 let S:=Finset.univ.image (fun j:J=>(p j,q j))
 refine ⟨S,?_⟩
 rw [cover]
 ext x;constructor
 · intro h
   obtain ⟨i,hi⟩:=mem_iUnion.mp h
   let j:J:=⟨i,⟨x,hi⟩⟩
   have m:x∈segment ℝ (p j) (q j):=eq j ▸ hi
   exact mem_iUnion.mpr ⟨⟨(p j,q j),Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩,m⟩
 · intro h
   obtain ⟨u,um⟩:=mem_iUnion.mp h
   obtain ⟨j,_,e⟩:=Finset.mem_image.mp u.property
   rw [←e] at um
   change x∈segment ℝ (p j) (q j) at um
   exact mem_iUnion.mpr ⟨j.val,(eq j).symm ▸ um⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Entire finite segment-book image under any genuine affine map.
The endpoint image book includes degenerate segments, so no
surjectivity or injection premise is needed for this exact
combinatorial transport. In particular it applies in both
directions of the genuine raw/spatial cube face coordinates. -/
theorem every_actual_affine_map_takes_an_entire_finite_closed_segment_book_exactly_onto_its_finite_endpoint_image_book_including_degeneracies
 {E V:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup V][NormedSpace ℝ V][DecidableEq V]
 (A:E→ᵃ[ℝ]V)(S:Finset (E×E)):
 A '' normedMaterialSegmentBook S=normedMaterialSegmentBook (S.image (fun u=>(A u.1,A u.2))) :=by
 classical
 ext z;constructor
 · rintro ⟨x,xm,rfl⟩
   obtain ⟨u,ux⟩:=mem_iUnion.mp xm
   have e:A '' segment ℝ u.val.1 u.val.2=segment ℝ (A u.val.1) (A u.val.2):=image_segment ℝ A _ _
   exact mem_iUnion.mpr ⟨⟨(A u.val.1,A u.val.2),Finset.mem_image.mpr ⟨u.val,u.property,rfl⟩⟩,e ▸ mem_image_of_mem A ux⟩
 · intro h
   obtain ⟨u,uz⟩:=mem_iUnion.mp h
   obtain ⟨p,pm,eq⟩:=Finset.mem_image.mp u.property
   have e:A '' segment ℝ p.1 p.2=segment ℝ (A p.1) (A p.2):=image_segment ℝ A _ _
   have zm:z∈segment ℝ (A p.1) (A p.2):=by
     change z∈segment ℝ ((A p.1,A p.2):V×V).1 ((A p.1,A p.2):V×V).2
     rw [eq]
     exact uz
   rw [←e] at zm
   obtain ⟨x,xm,rfl⟩:=zm
   exact ⟨x,mem_iUnion.mpr ⟨⟨p,pm⟩,xm⟩,rfl⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- The actual cube with an open central square removed from its
top face is a regular closed relative region. Its entire relative
frontier is contained in the original four straight rim segments,
including every corner. The sphere and square are in the genuine
max-norm spatial and raw coordinate metrics. -/
theorem the_actual_cube_minus_an_open_top_square_is_a_regular_closed_relative_region_with_its_entire_frontier_in_its_four_straight_rim_segments
 (r:ℝ)(rp:0<r)(r1:r<1):
 let K:=stockPuncturedCubeRegion r
 let D:Set (sphere (0:SpatialCoordinateTriple) 1):=Subtype.val ⁻¹' K
 closure (interior D)=D∧Subtype.val '' D=K∧
 ∃T:Finset (SpatialCoordinateTriple×SpatialCoordinateTriple),
   Subtype.val '' frontier D⊆normedMaterialSegmentBook T:=by
 classical
 dsimp only
 let X:=sphere (0:SpatialCoordinateTriple) 1
 let K:=stockPuncturedCubeRegion r
 let D:Set X:=Subtype.val ⁻¹' K
 have unit(z:X):‖z.val‖=1:=mem_sphere_zero_iff_norm.mp z.property
 have maxnorm(z:X):max ‖z.val.1‖ |z.val.2|=1:=by
   rw [←Real.norm_eq_abs,←Prod.norm_def]
   exact unit z
 have cm:Continuous (fun z:X=>z.val.2):=continuous_snd.comp continuous_subtype_val
 have nm:Continuous (fun z:X=>‖z.val.1‖):=continuous_norm.comp (continuous_fst.comp continuous_subtype_val)
 have closedForm:D={z:X|z.val.2≤0}∪{z:X|r≤‖z.val.1‖}:=by
   ext z;constructor
   · intro m
     by_cases h:r≤‖z.val.1‖
     · exact Or.inr h
     · have low:‖z.val.1‖<1:=(lt_of_not_ge h).trans r1
       have z1:|z.val.2|=1:=by
         rcases le_total ‖z.val.1‖ |z.val.2| with e|e
         · simpa only [max_eq_right e] using maxnorm z
         · have a:=maxnorm z
           rw [max_eq_left e] at a
           exact False.elim (low.ne a)
       have nz:z.val.2≠1:=m.2.resolve_right h
       have zneg:z.val.2= -1:=by
         rcases le_total 0 z.val.2 with pos|neg
         · rw [abs_of_nonneg pos] at z1
           exact False.elim (nz z1)
         · rw [abs_of_nonpos neg] at z1
           linarith
       exact Or.inl (by change z.val.2≤0;rw [zneg];norm_num)
   · rintro (lo|hi)
     · exact ⟨unit z,Or.inl (by intro e;change z.val.2≤0 at lo;rw [e] at lo;norm_num at lo)⟩
     · exact ⟨unit z,Or.inr hi⟩
 have dc:IsClosed D:=by
   rw [closedForm]
   exact (isClosed_le cm continuous_const).union (isClosed_le continuous_const nm)
 have rawUpper(z:X):z.val.2≤1:=by
   have e:|z.val.2|≤1:=(le_max_right _ _).trans_eq (maxnorm z)
   exact (abs_le.mp e).2
 let U:Set X:={z:X|z.val.2<1}∪{z:X|r<‖z.val.1‖}
 have uo:IsOpen U:=(isOpen_lt cm continuous_const).union (isOpen_lt continuous_const nm)
 have ud:U⊆D:=by
   rintro z (e|e)
   · exact ⟨unit z,Or.inl (ne_of_lt e)⟩
   · exact ⟨unit z,Or.inr (le_of_lt e)⟩
 have ui:U⊆interior D:=interior_maximal ud uo
 have rim(z:X)(zm:z∈D)(zu:z∉U):z.val.2=1∧‖z.val.1‖=r:=by
   have z1:z.val.2=1:=le_antisymm (rawUpper z) (le_of_not_gt (fun e=>zu (Or.inl e)))
   have lo:r≤‖z.val.1‖:=zm.2.resolve_left (fun e=>e z1)
   have hi:‖z.val.1‖≤r:=le_of_not_gt (fun e=>zu (Or.inr e))
   exact ⟨z1,le_antisymm hi lo⟩
 have dense:D⊆closure (interior D):=by
   intro z zm
   by_cases e:z∈U
   · exact subset_closure (ui e)
   · obtain ⟨z1,zr⟩:=rim z zm e
     apply Metric.mem_closure_iff.mpr
     intro ε ep
     let δ:ℝ:=min (ε/2) ((1-r)/2)
     have dp:0<δ:=lt_min (half_pos ep) (half_pos (sub_pos.mpr r1))
     have de:δ<ε:=(min_le_left _ _).trans_lt (by linarith)
     have dr:δ≤(1-r)/2:=min_le_right _ _
     let s:ℝ:=(r+δ)/r
     have sp:0<s:=div_pos (by linarith) rp
     let v:SpatialCoordinateTriple:=(s • z.val.1,1)
     have nv:‖v.1‖=r+δ:=by
       change ‖s • z.val.1‖=r+δ
       rw [norm_smul,Real.norm_of_nonneg sp.le,zr]
       change (r+δ)/r*r=r+δ
       field_simp [rp.ne']
     have nv1:‖v‖=1:=by
       rw [Prod.norm_def,nv]
       change max (r+δ) ‖(1:ℝ)‖=1
       rw [norm_one,max_eq_right (by linarith)]
     let w:X:=⟨v,mem_sphere_zero_iff_norm.mpr nv1⟩
     have wi:w∈interior D:=ui (Or.inr (by change r<‖v.1‖;rw [nv];linarith))
     have distv:dist w z=δ:=by
       change dist v z.val=δ
       rw [Prod.dist_eq]
       change max (dist (s • z.val.1) z.val.1) (dist (1:ℝ) z.val.2)=δ
       rw [z1,dist_self,max_eq_left dist_nonneg,dist_eq_norm]
       have vec:s • z.val.1-z.val.1=(s-1) • z.val.1:=by rw [sub_smul,one_smul]
       rw [vec]
       rw [norm_smul,Real.norm_eq_abs,zr]
       have q:s-1=δ/r:=by dsimp [s];field_simp [rp.ne'] <;>ring
       rw [q,abs_of_nonneg (div_nonneg dp.le rp.le)]
       field_simp [rp.ne']
     exact ⟨w,wi,by rw [dist_comm,distv];exact de⟩
 have reg:closure (interior D)=D:=subset_antisymm (closure_minimal interior_subset dc) dense
 have eqK:Subtype.val '' D=K:=by
   ext z;constructor
   · rintro ⟨w,wm,rfl⟩;exact wm
   · intro m
     exact ⟨⟨z,mem_sphere_zero_iff_norm.mpr m.1⟩,m,rfl⟩
 obtain ⟨S,eq⟩:=every_actual_raw_max_norm_sphere_has_an_exact_finite_closed_segment_book (0:RawCoordinatePair) r rp.le
 let A:=stockCubeFaceInsert ((2:Fin 3),true)
 let T:=S.image (fun u=>(A u.1,A u.2))
 refine ⟨reg,eqK,T,?_⟩
 intro z h
 obtain ⟨w,wm,rfl⟩:=h
 have wd:w∈D:=by
   have a:w∈closure D:=wm.1
   simpa only [dc.closure_eq] using a
 obtain ⟨top,rad⟩:=rim w wd (fun e=>wm.2 (ui e))
 have q:sphere (0:RawCoordinatePair) r=normedMaterialSegmentBook S:=eq
 have raw:w.val.1∈sphere (0:RawCoordinatePair) r:=mem_sphere_zero_iff_norm.mpr rad
 have label:A w.val.1=w.val:=by
   change (w.val.1,(1:ℝ))=w.val
   exact Prod.ext rfl top.symm
 have im:=every_actual_affine_map_takes_an_entire_finite_closed_segment_book_exactly_onto_its_finite_endpoint_image_book_including_degeneracies A S
 change w.val∈normedMaterialSegmentBook T
 rw [←im]
 exact ⟨w.val.1,q ▸ raw,label⟩
end
end GenuineControlledDiskTaming
end


end

/- Source component Dec30ActualUnitGridVerticesEdgesAndClosedFaceCoversJoinedV5; verified SHA256 f80adaa02ebf6cffde847f1a0d9a682e1ef16b566f4baf66a6197d31af60c4bf. -/
section

/- Exact independent source component draft-dec30-actual-finite-unit-raw-grid-faithful-vertices-and-open-edge-incidences-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Finite rectangular grid vertices and three true edge types
(horizontal, vertical and the same anti-diagonal in every unit cell). -/
abbrev RawGridVertex (N:ℕ):=Fin (N+1)×Fin (N+1)
abbrev RawGridEdge (N:ℕ):=(Fin N×Fin (N+1))⊕((Fin (N+1)×Fin N)⊕(Fin N×Fin N))

def rawGridVertexPoint {N:ℕ}(v:RawGridVertex N):RawCoordinatePair:=(v.1.val,v.2.val)

def rawGridEdgeStart {N:ℕ}:RawGridEdge N → RawGridVertex N
 | .inl v => (v.1.castSucc,v.2)
 | .inr (.inl v) => (v.1,v.2.castSucc)
 | .inr (.inr v) => (v.1.succ,v.2.castSucc)

def rawGridEdgeFinish {N:ℕ}:RawGridEdge N → RawGridVertex N
 | .inl v => (v.1.succ,v.2)
 | .inr (.inl v) => (v.1,v.2.succ)
 | .inr (.inr v) => (v.1.castSucc,v.2.succ)

def rawGridEdgeDrawing {N:ℕ}(e:RawGridEdge N):C(ℝ,RawCoordinatePair):=
 ⟨AffineMap.lineMap (k:=ℝ) (rawGridVertexPoint (rawGridEdgeStart e)) (rawGridVertexPoint (rawGridEdgeFinish e)),
   (AffineMap.lineMap (k:=ℝ) (rawGridVertexPoint (rawGridEdgeStart e)) (rawGridVertexPoint (rawGridEdgeFinish e))).continuous_of_finiteDimensional⟩

/-- The actual finite unit grid edge book is globally embedded: its
distinct vertices have distinct positions; each whole linear edge
is faithful, and its only original vertex hits are its exact two
endpoints at time 0 and 1. Distinct open edges are disjoint, including
the anti-diagonal edges, by exact integer coordinate intervals. -/
theorem the_actual_finite_unit_raw_grid_has_faithful_original_vertex_and_edge_marks_and_pairwise_disjoint_open_edges
 (N:ℕ):
 Function.Injective (@rawGridVertexPoint N) ∧ 
 (∀e:RawGridEdge N,rawGridEdgeStart e ≠ rawGridEdgeFinish e) ∧ 
 (∀e:RawGridEdge N,rawGridEdgeDrawing e 0=rawGridVertexPoint (rawGridEdgeStart e) ∧ rawGridEdgeDrawing e 1=rawGridVertexPoint (rawGridEdgeFinish e)) ∧ 
 (∀e:RawGridEdge N,Function.Injective (rawGridEdgeDrawing e)) ∧ 
 (∀(e:RawGridEdge N)(v:RawGridVertex N)t,t ∈ Icc (0:ℝ) 1 → rawGridEdgeDrawing e t=rawGridVertexPoint v → 
  (t=0 ∧ rawGridEdgeStart e=v) ∨ (t=1 ∧ rawGridEdgeFinish e=v)) ∧ 
 ∀e d:RawGridEdge N,e ≠ d → ∀s t,s ∈ Ioo (0:ℝ) 1 → t ∈ Ioo (0:ℝ) 1 → rawGridEdgeDrawing e s ≠ rawGridEdgeDrawing d t:=by
 classical
 have pi:Function.Injective (@rawGridVertexPoint N):=by
   intro a b eq
   have h:((a.1.val:ℝ), (a.2.val:ℝ))=((b.1.val:ℝ),(b.2.val:ℝ)):=eq
   apply Prod.ext
   · apply Fin.ext
     have k:(a.1.val:ℝ)=(b.1.val:ℝ):=congrArg Prod.fst h
     exact_mod_cast k
   · apply Fin.ext
     have k:(a.2.val:ℝ)=(b.2.val:ℝ):=congrArg Prod.snd h
     exact_mod_cast k
 have ne(e:RawGridEdge N):rawGridEdgeStart e ≠ rawGridEdgeFinish e:=by
   intro eq
   rcases e with h|v|d
   · have k:=congrArg (fun q:RawGridVertex N=>q.1.val) eq
     simp [rawGridEdgeStart,rawGridEdgeFinish] at k
   · have k:=congrArg (fun q:RawGridVertex N=>q.2.val) eq
     simp [rawGridEdgeStart,rawGridEdgeFinish] at k
   · have k:=congrArg (fun q:RawGridVertex N=>q.1.val) eq
     simp [rawGridEdgeStart,rawGridEdgeFinish] at k
 have marked(e:RawGridEdge N):rawGridEdgeDrawing e 0=rawGridVertexPoint (rawGridEdgeStart e) ∧ rawGridEdgeDrawing e 1=rawGridVertexPoint (rawGridEdgeFinish e):=by
   constructor <;> simp [rawGridEdgeDrawing]
 have faith(e:RawGridEdge N):Function.Injective (rawGridEdgeDrawing e):=
   AffineMap.lineMap_injective ℝ (fun h=>ne e (pi h))
 have H(v:Fin N×Fin (N+1))(t:ℝ):
   rawGridEdgeDrawing (Sum.inl v:RawGridEdge N) t=((v.1.val:ℝ)+t,(v.2.val:ℝ)):=by
   change AffineMap.lineMap (k:=ℝ) ((v.1.val:ℝ),(v.2.val:ℝ)) (((v.1.val+1:ℕ):ℝ),(v.2.val:ℝ)) t=_
   rw [AffineMap.lineMap_apply_module']
   apply Prod.ext <;> simp [smul_eq_mul] <;> ring
 have V(v:Fin (N+1)×Fin N)(t:ℝ):
   rawGridEdgeDrawing (Sum.inr (Sum.inl v):RawGridEdge N) t=((v.1.val:ℝ),(v.2.val:ℝ)+t):=by
   change AffineMap.lineMap (k:=ℝ) ((v.1.val:ℝ),(v.2.val:ℝ)) ((v.1.val:ℝ),((v.2.val+1:ℕ):ℝ)) t=_
   rw [AffineMap.lineMap_apply_module']
   apply Prod.ext <;> simp [smul_eq_mul] <;> ring
 have D(v:Fin N×Fin N)(t:ℝ):
   rawGridEdgeDrawing (Sum.inr (Sum.inr v):RawGridEdge N) t=((v.1.val:ℝ)+1-t,(v.2.val:ℝ)+t):=by
   change AffineMap.lineMap (k:=ℝ) (((v.1.val+1:ℕ):ℝ),(v.2.val:ℝ)) ((v.1.val:ℝ),((v.2.val+1:ℕ):ℝ)) t=_
   rw [AffineMap.lineMap_apply_module']
   apply Prod.ext <;> simp [smul_eq_mul] <;> ring
 have frac(i k:ℕ)(t:ℝ)(tm:t ∈ Ioo (0:ℝ) 1):(i:ℝ)+t ≠ k:=by
   intro eq
   have a:(i:ℝ) < k:=by linarith [tm.1]
   have b:(k:ℝ) < i+1:=by linarith [tm.2]
   have an:i < k:=by exact_mod_cast a
   have bn:k < i+1:=by exact_mod_cast b
   omega
 have unit(i j:ℕ)(s t:ℝ)(sm:s ∈ Ioo (0:ℝ) 1)(tm:t ∈ Ioo (0:ℝ) 1)
   (eq:(i:ℝ)+s=(j:ℝ)+t):i=j:=by
   by_contra ne
   rcases lt_or_gt_of_ne ne with a|a
   · have h:(i:ℝ)+1 ≤ j:=by exact_mod_cast (show i+1 ≤ j by omega)
     linarith [sm.2,tm.1]
   · have h:(j:ℝ)+1 ≤ i:=by exact_mod_cast (show j+1 ≤ i by omega)
     linarith [sm.1,tm.2]
 have nonvertex(e:RawGridEdge N)(t:ℝ)(tm:t ∈ Ioo (0:ℝ) 1)(v:RawGridVertex N):
    rawGridEdgeDrawing e t ≠ rawGridVertexPoint v:=by
   intro h
   rcases e with e|e|e
   · rw [H] at h
     exact frac e.1.val v.1.val t tm (congrArg Prod.fst h)
   · rw [V] at h
     exact frac e.2.val v.2.val t tm (congrArg Prod.snd h)
   · rw [D] at h
     exact frac e.2.val v.2.val t tm (congrArg Prod.snd h)
 refine ⟨pi,ne,marked,faith,?_,?_⟩
 · intro e v t tm eq
   by_cases zero:t=0
   · subst t
     exact Or.inl ⟨rfl,pi ((marked e).1.symm.trans eq)⟩
   · by_cases one:t=1
     · subst t
       exact Or.inr ⟨rfl,pi ((marked e).2.symm.trans eq)⟩
     · exact (nonvertex e t ⟨lt_of_le_of_ne tm.1 (fun e=>zero e.symm),lt_of_le_of_ne tm.2 one⟩ v eq).elim
 · intro e d ed s t sm tm eq
   rcases e with he|ve|de <;> rcases d with hd|vd|dd
   · rw [H,H] at eq
     have a:he.1=hd.1:=Fin.ext (unit _ _ s t sm tm (congrArg Prod.fst eq))
     have b:he.2=hd.2:=Fin.ext (by
       have k:(he.2.val:ℝ)=(hd.2.val:ℝ):=congrArg Prod.snd eq
       exact_mod_cast k)
     exact ed (congrArg Sum.inl (Prod.ext a b))
   · rw [H,V] at eq
     exact frac he.1.val vd.1.val s sm (congrArg Prod.fst eq)
   · rw [H,D] at eq
     exact frac dd.2.val he.2.val t tm (congrArg Prod.snd eq).symm
   · rw [V,H] at eq
     exact frac hd.1.val ve.1.val t tm (congrArg Prod.fst eq).symm
   · rw [V,V] at eq
     have a:ve.1=vd.1:=Fin.ext (by
       have k:(ve.1.val:ℝ)=(vd.1.val:ℝ):=congrArg Prod.fst eq
       exact_mod_cast k)
     have b:ve.2=vd.2:=Fin.ext (unit _ _ s t sm tm (congrArg Prod.snd eq))
     exact ed (congrArg (fun v=>Sum.inr (Sum.inl v)) (Prod.ext a b))
   · rw [V,D] at eq
     have k:(dd.1.val:ℝ)+(1-t)=ve.1.val:=by have h:=congrArg Prod.fst eq;linarith
     exact frac dd.1.val ve.1.val (1-t) ⟨by linarith [tm.2],by linarith [tm.1]⟩ k
   · rw [D,H] at eq
     exact frac de.2.val hd.2.val s sm (congrArg Prod.snd eq)
   · rw [D,V] at eq
     have k:(de.1.val:ℝ)+(1-s)=vd.1.val:=by have h:=congrArg Prod.fst eq;linarith
     exact frac de.1.val vd.1.val (1-s) ⟨by linarith [sm.2],by linarith [sm.1]⟩ k
   · rw [D,D] at eq
     have k:(de.1.val:ℝ)+(1-s)=dd.1.val+(1-t):=by have h:=congrArg Prod.fst eq;linarith
     have a:de.1=dd.1:=Fin.ext (unit _ _ (1-s) (1-t) ⟨by linarith [sm.2],by linarith [sm.1]⟩ ⟨by linarith [tm.2],by linarith [tm.1]⟩ k)
     have b:de.2=dd.2:=Fin.ext (unit _ _ s t sm tm (congrArg Prod.snd eq))
     exact ed (congrArg (fun v=>Sum.inr (Sum.inr v)) (Prod.ext a b))
end
end GenuineControlledDiskTaming


end

/- Exact independent source component draft-dec30-actual-closed-grid-triangular-face-covers-and-exact-frontier-intersections-v2.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Two closed triangular cells of each actual unit grid square,
with the same anti-diagonal as the true edge book. -/
abbrev RawGridFace (N:ℕ):=(Fin N×Fin N)×Bool

def rawGridFaceRegion {N:ℕ}(f:RawGridFace N):Set RawCoordinatePair:=
 {x | (f.1.1.val:ℝ) ≤ x.1 ∧ x.1 ≤ (f.1.1.val:ℝ)+1 ∧ 
      (f.1.2.val:ℝ) ≤ x.2 ∧ x.2 ≤ (f.1.2.val:ℝ)+1 ∧ 
      if f.2 then x.1+x.2 ≤ (f.1.1.val:ℝ)+(f.1.2.val:ℝ)+1 else
        (f.1.1.val:ℝ)+(f.1.2.val:ℝ)+1 ≤ x.1+x.2}

theorem actual_integer_unit_subintervals_exactly_cover_every_nontrivial_integer_bounded_interval
 (N l h:ℕ)(lh:l < h)(hn:h ≤ N)(x:ℝ)(xm:x ∈ Icc (l:ℝ) (h:ℝ)):
 ∃i:Fin N,l ≤ i.val ∧ i.val < h ∧ x ∈ Icc (i.val:ℝ) ((i.val:ℝ)+1):=by
 have xn:0 ≤ x:=(Nat.cast_nonneg _).trans xm.1
 by_cases eq:x=(h:ℝ)
 · let i:Fin N:=⟨h-1,by omega⟩
   have e:i.val+1=h:=by dsimp [i];omega
   have er:(i.val:ℝ)+1=h:=by exact_mod_cast e
   exact ⟨i,by dsimp [i];omega,by dsimp [i];omega,by rw [eq,←er];exact ⟨by linarith,le_rfl⟩⟩
 · have lt:x < (h:ℝ):=lt_of_le_of_ne xm.2 eq
   have ih:⌊x⌋₊ < h:=(Nat.floor_lt xn).mpr lt
   let i:Fin N:=⟨⌊x⌋₊,ih.trans_le hn⟩
   exact ⟨i,(Nat.le_floor_iff xn).mpr xm.1,ih,⟨Nat.floor_le xn,(Nat.lt_floor_add_one x).le⟩⟩

/-- The selected true triangular grid faces in any actual integer
subrectangle give precisely that closed subrectangle, all boundary
labels retained. Choosing the central third of a larger grid leaves
a positive genuine surrounding cell margin. -/
theorem actual_selected_closed_unit_grid_triangular_faces_exactly_cover_every_integer_subrectangle
 (N l h u v:ℕ)(lh:l < h)(uv:u < v)(hn:h ≤ N)(vn:v ≤ N):
 {x:RawCoordinatePair| (l:ℝ) ≤ x.1 ∧ x.1 ≤ (h:ℝ) ∧ (u:ℝ) ≤ x.2 ∧ x.2 ≤ (v:ℝ)}=
 ⋃f:{f:RawGridFace N//l ≤ f.1.1.val ∧ f.1.1.val < h ∧ u ≤ f.1.2.val ∧ f.1.2.val < v},rawGridFaceRegion f.val:=by
 classical
 ext x;constructor
 · intro hx
   obtain ⟨i,il,ih,im⟩:=actual_integer_unit_subintervals_exactly_cover_every_nontrivial_integer_bounded_interval N l h lh hn x.1 ⟨hx.1,hx.2.1⟩
   obtain ⟨j,ju,jv,jm⟩:=actual_integer_unit_subintervals_exactly_cover_every_nontrivial_integer_bounded_interval N u v uv vn x.2 ⟨hx.2.2.1,hx.2.2.2⟩
   by_cases e:x.1+x.2 ≤ (i.val:ℝ)+(j.val:ℝ)+1
   · exact mem_iUnion.mpr ⟨⟨((i,j),true),il,ih,ju,jv⟩,im.1,im.2,jm.1,jm.2,e⟩
   · exact mem_iUnion.mpr ⟨⟨((i,j),false),il,ih,ju,jv⟩,im.1,im.2,jm.1,jm.2,le_of_lt (lt_of_not_ge e)⟩
 · intro xm
   obtain ⟨f,fm⟩:=mem_iUnion.mp xm
   have il:(l:ℝ) ≤ f.val.1.1.val:=by exact_mod_cast f.property.1
   have ih:(f.val.1.1.val:ℝ)+1 ≤ h:=by exact_mod_cast (show f.val.1.1.val+1 ≤ h by omega)
   have ju:(u:ℝ) ≤ f.val.1.2.val:=by exact_mod_cast f.property.2.2.1
   have jv:(f.val.1.2.val:ℝ)+1 ≤ v:=by exact_mod_cast (show f.val.1.2.val+1 ≤ v by omega)
   exact ⟨il.trans fm.1,fm.2.1.trans ih,ju.trans fm.2.2.1,fm.2.2.2.1.trans jv⟩

/-- Each selected actual triangular grid carrier is closed convex;
strict interior coordinates satisfy the exact strict cell box and
diagonal inequalities, by arbitrarily small genuine raw coordinate
perturbations. -/
theorem actual_closed_grid_face_is_closed_convex_and_its_interior_has_strict_grid_box_and_diagonal_inequalities
 {N:ℕ}(f:RawGridFace N):
 IsClosed (rawGridFaceRegion f) ∧ Convex ℝ (rawGridFaceRegion f) ∧ 
 ∀x ∈ interior (rawGridFaceRegion f),
  (f.1.1.val:ℝ) < x.1 ∧ x.1 < (f.1.1.val:ℝ)+1 ∧ 
  (f.1.2.val:ℝ) < x.2 ∧ x.2 < (f.1.2.val:ℝ)+1 ∧ 
  if f.2 then x.1+x.2 < (f.1.1.val:ℝ)+(f.1.2.val:ℝ)+1 else
    (f.1.1.val:ℝ)+(f.1.2.val:ℝ)+1 < x.1+x.2:=by
 classical
 let P:RawCoordinatePair→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ ℝ
 let Q:RawCoordinatePair→L[ℝ]ℝ:=ContinuousLinearMap.snd ℝ ℝ ℝ
 let S:=P+Q
 let B:=(P ⁻¹' Icc (f.1.1.val:ℝ) ((f.1.1.val:ℝ)+1))∩(Q ⁻¹' Icc (f.1.2.val:ℝ) ((f.1.2.val:ℝ)+1))
 let T:=if f.2 then S ⁻¹' Iic ((f.1.1.val:ℝ)+(f.1.2.val:ℝ)+1) else S ⁻¹' Ici ((f.1.1.val:ℝ)+(f.1.2.val:ℝ)+1)
 have eq:rawGridFaceRegion f=B∩T:=by
   ext x
   cases h:f.2 <;> simp [rawGridFaceRegion,B,T,P,Q,S,h,and_assoc]
 have bc:IsClosed B:=(isClosed_Icc.preimage P.continuous).inter (isClosed_Icc.preimage Q.continuous)
 have bv:Convex ℝ B:=((convex_Icc _ _).linear_preimage P.toLinearMap).inter ((convex_Icc _ _).linear_preimage Q.toLinearMap)
 have tc:IsClosed T:=by dsimp [T];split_ifs;exact isClosed_Iic.preimage S.continuous;exact isClosed_Ici.preimage S.continuous
 have tv:Convex ℝ T:=by dsimp [T];split_ifs;exact (convex_Iic _).linear_preimage S.toLinearMap;exact (convex_Ici _).linear_preimage S.toLinearMap
 refine ⟨eq.symm ▸ bc.inter tc,eq.symm ▸ bv.inter tv,?_⟩
 intro x xm
 obtain ⟨r,rp,room⟩:=Metric.isOpen_iff.mp isOpen_interior x xm
 let d:=r/2
 have dp:0 < d:=by dsimp [d];positivity
 have small(y:ℝ×ℝ)(yb:‖y‖=d):x+y ∈ rawGridFaceRegion f:=by
   apply interior_subset
   apply room
   rw [mem_ball,dist_eq_norm,add_sub_cancel_left,yb]
   dsimp [d];linarith
 have lowX:=small (-d,0) (by rw [Prod.norm_def,Real.norm_eq_abs,abs_neg,abs_of_pos dp,norm_zero,max_eq_left dp.le])
 have highX:=small (d,0) (by rw [Prod.norm_def,Real.norm_eq_abs,abs_of_pos dp,norm_zero,max_eq_left dp.le])
 have lowY:=small (0,-d) (by rw [Prod.norm_def,norm_zero,Real.norm_eq_abs,abs_neg,abs_of_pos dp,max_eq_right dp.le])
 have highY:=small (0,d) (by rw [Prod.norm_def,norm_zero,Real.norm_eq_abs,abs_of_pos dp,max_eq_right dp.le])
 have a:(f.1.1.val:ℝ) < x.1:=by
   have z:(f.1.1.val:ℝ) ≤ x.1-d:=by simpa [rawGridFaceRegion,sub_eq_add_neg] using lowX.1
   linarith
 have b:x.1 < (f.1.1.val:ℝ)+1:=by have z:x.1+d ≤ (f.1.1.val:ℝ)+1:=highX.2.1;linarith
 have c:(f.1.2.val:ℝ) < x.2:=by
   have z:(f.1.2.val:ℝ) ≤ x.2-d:=by simpa [sub_eq_add_neg] using lowY.2.2.1
   linarith
 have e:x.2 < (f.1.2.val:ℝ)+1:=by have z:x.2+d ≤ (f.1.2.val:ℝ)+1:=highY.2.2.2.1;linarith
 refine ⟨a,b,c,e,?_⟩
 cases h:f.2
 · have k: (f.1.1.val:ℝ)+(f.1.2.val:ℝ)+1 ≤ x.1-d+x.2:=by simpa [h,sub_eq_add_neg] using lowX.2.2.2.2
   simpa [h] using (show (f.1.1.val:ℝ)+(f.1.2.val:ℝ)+1 < x.1+x.2 by linarith)
 · have k:x.1+d+x.2 ≤ (f.1.1.val:ℝ)+(f.1.2.val:ℝ)+1:=by simpa [h] using highX.2.2.2.2
   simpa [h] using (show x.1+x.2 < (f.1.1.val:ℝ)+(f.1.2.val:ℝ)+1 by linarith)

/-- Two distinct original grid triangular faces meet ONLY on the
actual frontier of each face, including diagonal and vertex contacts. -/
theorem any_two_distinct_actual_closed_grid_triangular_faces_can_meet_only_on_their_both_actual_material_frontiers
 {N:ℕ}(f g:RawGridFace N)(ne:f ≠ g):
 rawGridFaceRegion f∩rawGridFaceRegion g=frontier (rawGridFaceRegion f)∩frontier (rawGridFaceRegion g):=by
 have miss(u v:RawGridFace N)(uv:u ≠ v):Disjoint (interior (rawGridFaceRegion u)) (rawGridFaceRegion v):=by
   apply disjoint_left.mpr
   intro x xu xv
   have h:=(actual_closed_grid_face_is_closed_convex_and_its_interior_has_strict_grid_box_and_diagonal_inequalities u).2.2 x xu
   have fst:u.1.1=v.1.1:=by
     apply Fin.ext
     by_contra neq
     rcases lt_or_gt_of_ne neq with l|r
     · have b:(u.1.1.val:ℝ)+1 ≤ v.1.1.val:=by exact_mod_cast (show u.1.1.val+1 ≤ v.1.1.val by omega)
       linarith [h.2.1,xv.1]
     · have b:(v.1.1.val:ℝ)+1 ≤ u.1.1.val:=by exact_mod_cast (show v.1.1.val+1 ≤ u.1.1.val by omega)
       linarith [h.1,xv.2.1]
   have snd:u.1.2=v.1.2:=by
     apply Fin.ext
     by_contra neq
     rcases lt_or_gt_of_ne neq with l|r
     · have b:(u.1.2.val:ℝ)+1 ≤ v.1.2.val:=by exact_mod_cast (show u.1.2.val+1 ≤ v.1.2.val by omega)
       linarith [h.2.2.2.1,xv.2.2.1]
     · have b:(v.1.2.val:ℝ)+1 ≤ u.1.2.val:=by exact_mod_cast (show v.1.2.val+1 ≤ u.1.2.val by omega)
       linarith [h.2.2.1,xv.2.2.2.1]
   have side:u.2 ≠ v.2:=fun eq=>uv (Prod.ext (Prod.ext fst snd) eq)
   have hu:=h.2.2.2.2
   have hv:=xv.2.2.2.2
   rw [fst,snd] at hu
   cases su:u.2 <;> cases sv:v.2
   · exact side (su.trans sv.symm)
   · simp [su,sv] at hu hv;linarith
   · simp [su,sv] at hu hv;linarith
   · exact side (su.trans sv.symm)
 have fc: IsClosed (rawGridFaceRegion f):=(actual_closed_grid_face_is_closed_convex_and_its_interior_has_strict_grid_box_and_diagonal_inequalities f).1
 have gc: IsClosed (rawGridFaceRegion g):=(actual_closed_grid_face_is_closed_convex_and_its_interior_has_strict_grid_box_and_diagonal_inequalities g).1
 rw [frontier,frontier,fc.closure_eq,gc.closure_eq]
 ext x;constructor
 · rintro ⟨xf,xg⟩
   exact ⟨⟨xf,fun hi=>disjoint_left.mp (miss f g ne) hi xg⟩,⟨xg,fun hi=>disjoint_left.mp (miss g f ne.symm) hi xf⟩⟩
 · intro h;exact ⟨h.1.1,h.2.1⟩
end
end GenuineControlledDiskTaming



end






end

/- Source component Dec30CenteredCubeNarrowExactJoinedPage02V1; verified SHA256 e4104026088c25f8785c4c6805879968882a2a251b91446bdb0b7be1b4b8b47e. -/
section
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- The explicit punctured-cube projective chart height is
literally a min of a singleton affine branch and a maximum of
four true affine signed-coordinate branches, valid on the whole
ambient spatial triple, not only on its cube. -/
theorem the_explicit_truncated_cube_positive_projective_height_is_exactly_a_two_branch_finite_min_max_affine_formula_on_the_entire_spatial_triple
 (r:ℝ)(rp:0<r)(r1:r<1):
 ∃A:Bool→Finset (SpatialCoordinateTriple→ᵃ[ℝ]ℝ),
  (∀i,(A i).Nonempty)∧
  ∀z:SpatialCoordinateTriple,∀t:ℝ,
   stockCubeChartHeight r z≤t↔∃i,∀q∈A i,q z≤t:=by
 classical
 obtain ⟨ap,_,_,_,_,_⟩:=a_truncated_actual_cube_with_a_small_open_top_square_removed_has_one_positive_piecewise_affine_projective_chart_height_with_exact_three_physical_norm_branches r rp r1
 let a:=stockCubeChartSlope r
 let b:=stockCubeChartIntercept r
 let k:=stockCubeChartClearance r
 have aa:0<a:=by change 1<a at ap;linarith
 let Const(c:ℝ):SpatialCoordinateTriple→ᵃ[ℝ]ℝ:=AffineMap.const ℝ SpatialCoordinateTriple c
 let Z:SpatialCoordinateTriple→ᵃ[ℝ]ℝ:=(stockTripleCoordinateReading 2).toLinearMap.toAffineMap
 let X:SpatialCoordinateTriple→ᵃ[ℝ]ℝ:=(stockTripleCoordinateReading 0).toLinearMap.toAffineMap
 let Y:SpatialCoordinateTriple→ᵃ[ℝ]ℝ:=(stockTripleCoordinateReading 1).toLinearMap.toAffineMap
 let P:Bool×Bool→SpatialCoordinateTriple→ᵃ[ℝ]ℝ:=fun i=>(if i.2 then 1 else (-1:ℝ)) • (if i.1 then X else Y)
 let Q:Bool×Bool→SpatialCoordinateTriple→ᵃ[ℝ]ℝ:=fun i=>a • P i-Const b+k • (Const 1-Z)
 let A:Bool→Finset (SpatialCoordinateTriple→ᵃ[ℝ]ℝ):=fun i=>if i then Finset.univ.image Q else {Const 2-Z}
 have pz(z:SpatialCoordinateTriple)(i:Bool×Bool):
   P i z=(if i.2 then 1 else (-1:ℝ))*(if i.1 then z.1.1 else z.1.2):=by
   rcases i with ⟨u,v⟩
   cases u <;> cases v <;>simp [P,X,Y,stockTripleCoordinateReading]
 have qz(z:SpatialCoordinateTriple)(i:Bool×Bool):
   Q i z=a*P i z-b+k*(1-z.2):=by simp [Q,Const,Z,stockTripleCoordinateReading]
 have low(z:SpatialCoordinateTriple)(i:Bool×Bool):P i z≤‖z.1‖:=by
   rw [pz,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
   rcases i with ⟨u,v⟩
   cases u <;> cases v <;>simp only [Bool.false_eq_true,if_false,if_true,neg_one_mul,one_mul]
   · exact (neg_le_abs _).trans (le_max_right _ _)
   · exact (le_abs_self _).trans (le_max_right _ _)
   · exact (neg_le_abs _).trans (le_max_left _ _)
   · exact (le_abs_self _).trans (le_max_left _ _)
 have attain(z:SpatialCoordinateTriple):∃i,P i z=‖z.1‖:=by
   rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
   rcases le_total |z.1.1| |z.1.2| with h|h
   · rw [max_eq_right h]
     by_cases e:0≤z.1.2
     · exact ⟨(false,true),by simp [pz,abs_of_nonneg e]⟩
     · exact ⟨(false,false),by simp [pz,abs_of_neg (lt_of_not_ge e)]⟩
   · rw [max_eq_left h]
     by_cases e:0≤z.1.1
     · exact ⟨(true,true),by simp [pz,abs_of_nonneg e]⟩
     · exact ⟨(true,false),by simp [pz,abs_of_neg (lt_of_not_ge e)]⟩
 have second(z:SpatialCoordinateTriple)(t:ℝ):
   a*‖z.1‖-b+k*(1-z.2)≤t↔∀q∈A true,q z≤t:=by
   constructor
   · intro h q qm
     change q∈Finset.univ.image Q at qm
     obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp qm
     rw [qz]
     have le:=mul_le_mul_of_nonneg_left (low z i) aa.le
     linarith
   · intro h
     obtain ⟨i,eq⟩:=attain z
     have m:Q i∈A true:=Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
     have e:=h (Q i) m
     rwa [qz,eq] at e
 have first(z:SpatialCoordinateTriple)(t:ℝ):2-z.2≤t↔∀q∈A false,q z≤t:=by
   constructor
   · intro h q qm
     change q∈({Const 2-Z}:Finset _) at qm
     rw [Finset.mem_singleton.mp qm]
     simpa [Const,Z,stockTripleCoordinateReading] using h
   · intro h
     have e:=h (Const 2-Z) (Finset.mem_singleton_self _)
     simpa [Const,Z,stockTripleCoordinateReading] using e
 refine ⟨A,?_,?_⟩
 · intro i
   cases i
   · exact ⟨Const 2-Z,Finset.mem_singleton_self _⟩
   · exact ⟨Q (false,false),Finset.mem_image.mpr ⟨(false,false),Finset.mem_univ _,rfl⟩⟩
 · intro z t
   change min (2-z.2) (a*‖z.1‖-b+k*(1-z.2))≤t↔_
   rw [min_le_iff,first,second]
   constructor
   · rintro (h|h)
     · exact ⟨false,h⟩
     · exact ⟨true,h⟩
   · rintro ⟨i,h⟩
     cases i
     · exact Or.inl h
     · exact Or.inr h
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- All three actual physical portions of the truncated cube have
disjoint planar radial ranges, with only the intended shared seams.
Within the reversed top annulus the projective radial norm
r/(a*r-b) is strictly decreasing because b>0. This proves true
injectivity of the chart without an exterior topology theorem. -/
theorem the_explicit_positive_projective_camera_of_the_actual_cube_minus_an_open_top_square_is_injective_and_has_exact_disjoint_bottom_side_top_radial_ranges
 (r:ℝ)(rp:0<r)(r1:r<1):
 InjOn (stockPuncturedCubeCamera r) (stockPuncturedCubeRegion r)∧
 ∀z∈stockPuncturedCubeRegion r,
  (z.2= -1→‖stockPuncturedCubeCamera r z‖≤1/3)∧
  (z.2≠ -1→z.2≠1→1/3<‖stockPuncturedCubeCamera r z‖∧‖stockPuncturedCubeCamera r z‖<1)∧
  (z.2=1→1≤‖stockPuncturedCubeCamera r z‖∧‖stockPuncturedCubeCamera r z‖≤2):=by
 obtain ⟨ap,bp,be,ar,k1,law⟩:=a_truncated_actual_cube_with_a_small_open_top_square_removed_has_one_positive_piecewise_affine_projective_chart_height_with_exact_three_physical_norm_branches r rp r1
 let a:=stockCubeChartSlope r
 let b:=stockCubeChartIntercept r
 let f:=stockCubeChartHeight r
 let F:=stockPuncturedCubeCamera r
 let K:=stockPuncturedCubeRegion r
 have ranges(z:SpatialCoordinateTriple)(zm:z∈K):
   (z.2= -1→‖F z‖≤1/3)∧
   (z.2≠ -1→z.2≠1→1/3<‖F z‖∧‖F z‖<1)∧
   (z.2=1→1≤‖F z‖∧‖F z‖≤2):=by
   obtain ⟨xy,zl,zu,pos,bottom,top,side,normc⟩:=law z zm
   refine ⟨?_,?_,?_⟩
   · intro e
     change ‖stockPuncturedCubeCamera r z‖≤1/3
     rw [normc,bottom e]
     exact (div_le_div_iff_of_pos_right (by norm_num:0<(3:ℝ))).mpr xy
   · intro low high
     obtain ⟨xy1,eq⟩:=side low high
     have zlo:-1<z.2:=lt_of_le_of_ne zl (fun e=>low e.symm)
     have zhi:z.2<1:=lt_of_le_of_ne zu high
     have den:0<2-z.2:=by linarith
     change 1/3<‖stockPuncturedCubeCamera r z‖∧‖stockPuncturedCubeCamera r z‖<1
     rw [normc,eq,xy1]
     refine ⟨(lt_div_iff₀ den).mpr (by linarith), (div_lt_iff₀ den).mpr (by linarith)⟩
   · intro e
     obtain ⟨lo,eq⟩:=top e
     change 1≤‖stockPuncturedCubeCamera r z‖∧‖stockPuncturedCubeCamera r z‖≤2
     rw [normc,eq]
     have den:0<a*‖z.1‖-b:=eq ▸ pos
     refine ⟨(le_div_iff₀ den).mpr ?_,(div_le_iff₀ den).mpr ?_⟩
     · have p:0≤b*(1-‖z.1‖):=mul_nonneg bp.le (sub_nonneg.mpr xy)
       change b= a-1 at be
       nlinarith [congrArg (fun t:ℝ=>t*‖z.1‖) be]
     · have p:0≤(2*a-1)*(‖z.1‖-r):=mul_nonneg (by dsimp only [a];linarith) (sub_nonneg.mpr lo)
       change a*r-b=r/2 at ar
       nlinarith
 refine ⟨?_,ranges⟩
 intro x xm y ym eq
 have ne:=congrArg norm eq
 have xr:=ranges x xm
 have yr:=ranges y ym
 have bot(x y:SpatialCoordinateTriple)(xm:x∈K)(ym:y∈K)(e:F x=F y)(xb:x.2= -1):y.2= -1:=by
   have h:=congrArg norm e
   have a1:‖F x‖≤1/3:=(ranges x xm).1 xb
   by_contra no
   by_cases e1:y.2=1
   · have b1:1≤‖F y‖:=((ranges y ym).2.2 e1).1
     linarith
   · have b1:1/3<‖F y‖:=((ranges y ym).2.1 no e1).1
     linarith
 have top(x y:SpatialCoordinateTriple)(xm:x∈K)(ym:y∈K)(e:F x=F y)(xt:x.2=1):y.2=1:=by
   have h:=congrArg norm e
   have a1:1≤‖F x‖:=((ranges x xm).2.2 xt).1
   by_contra no
   by_cases e0:y.2= -1
   · have b1:‖F y‖≤1/3:=(ranges y ym).1 e0
     linarith
   · have b1:‖F y‖<1:=((ranges y ym).2.1 e0 no).2
     linarith
 have recover(he:f x=f y)(ze:x.2=y.2):x=y:=by
   have p:0<f x:=(law x xm).2.2.2.1
   change (f x)⁻¹ • x.1=(f y)⁻¹ • y.1 at eq
   rw [←he] at eq
   exact Prod.ext ((smul_right_injective RawCoordinatePair (inv_ne_zero p.ne')) eq) ze
 obtain ⟨xx,xl,xu,xp,xb,xt,xs,xnorm⟩:=law x xm
 obtain ⟨yy,yl,yu,yp,yb,yt,ys,ynorm⟩:=law y ym
 by_cases e0:x.2= -1
 · have e1:=bot x y xm ym eq e0
   exact recover ((xb e0).trans (yb e1).symm) (e0.trans e1.symm)
 · by_cases e1:x.2=1
   · have e2:=top x y xm ym eq e1
     obtain ⟨_,hx⟩:=xt e1
     obtain ⟨_,hy⟩:=yt e2
     change ‖stockPuncturedCubeCamera r x‖=‖stockPuncturedCubeCamera r y‖ at ne
     rw [xnorm,ynorm,hx,hy] at ne
     have xp0:a*‖x.1‖-b≠0:=hx ▸ xp.ne'
     have yp0:a*‖y.1‖-b≠0:=hy ▸ yp.ne'
     have cross:‖x.1‖*(a*‖y.1‖-b)=‖y.1‖*(a*‖x.1‖-b):=(div_eq_div_iff xp0 yp0).mp ne
     have e: b*(‖x.1‖-‖y.1‖)=0:=by linear_combination -cross
     have nr:‖x.1‖=‖y.1‖:=sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left bp.ne')
     exact recover (by change stockCubeChartHeight r x=stockCubeChartHeight r y;rw [hx,hy,nr]) (e1.trans e2.symm)
   · have y0:y.2≠ -1:=fun e=>e0 (bot y x ym xm eq.symm e)
     have y1:y.2≠1:=fun e=>e1 (top y x ym xm eq.symm e)
     obtain ⟨xone,hx⟩:=xs e0 e1
     obtain ⟨yone,hy⟩:=ys y0 y1
     change ‖stockPuncturedCubeCamera r x‖=‖stockPuncturedCubeCamera r y‖ at ne
     rw [xnorm,ynorm,xone,yone,one_div,one_div] at ne
     have h:=inv_injective ne
     have zEq:x.2=y.2:=by
       change stockCubeChartHeight r x=stockCubeChartHeight r y at h
       rw [hx,hy] at h
       linarith
     exact recover h zEq
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- The projective camera of the actual cube with a small open
top square removed fills the EXACT whole planar max-norm closed
square of radius two. Its genuine inverse is explicit on the
bottom disk, middle side annulus and reversed top annulus. This
is a constructive chart image theorem with no exterior
Schoenflies or implicit planar surjectivity. -/
theorem the_explicit_positive_projective_camera_of_the_actual_cube_minus_an_open_top_square_has_exact_entire_planar_closed_square_image_and_an_explicit_three_branch_inverse
 (r:ℝ)(rp:0<r)(r1:r<1):
 stockPuncturedCubeCamera r '' stockPuncturedCubeRegion r=closedBall (0:RawCoordinatePair) 2:=by
 obtain ⟨ap,bp,be,ar,k1,law⟩:=a_truncated_actual_cube_with_a_small_open_top_square_removed_has_one_positive_piecewise_affine_projective_chart_height_with_exact_three_physical_norm_branches r rp r1
 obtain ⟨_,ranges⟩:=the_explicit_positive_projective_camera_of_the_actual_cube_minus_an_open_top_square_is_injective_and_has_exact_disjoint_bottom_side_top_radial_ranges r rp r1
 let a:=stockCubeChartSlope r
 let b:=stockCubeChartIntercept r
 let f:=stockCubeChartHeight r
 let F:=stockPuncturedCubeCamera r
 let K:=stockPuncturedCubeRegion r
 ext y;constructor
 · rintro ⟨z,zm,rfl⟩
   rw [mem_closedBall,dist_zero_right]
   obtain ⟨bot,side,top⟩:=ranges z zm
   by_cases e:z.2= -1
   · exact (bot e).trans (by norm_num)
   · by_cases h:z.2=1
     · exact (top h).2
     · exact ((side e h).2.le).trans (by norm_num)
 · intro ym
   let n:=‖y‖
   have n2:n≤2:=by simpa only [n,mem_closedBall,dist_zero_right] using ym
   by_cases e:n≤1/3
   · let z:SpatialCoordinateTriple:=((3:ℝ) • y,-1)
     have nr:‖z.1‖≤1:=by
       change ‖(3:ℝ) • y‖≤1
       rw [norm_smul,Real.norm_of_nonneg (by norm_num:0≤(3:ℝ))]
       exact (show 3*n≤1 by linarith)
     have normz:‖z‖=1:=by rw [Prod.norm_def,show ‖z.2‖=1 from by norm_num [z],max_eq_right nr]
     have zm:z∈K:=⟨normz,Or.inl (by norm_num [z])⟩
     have bot: f z=3:=(law z zm).2.2.2.2.1 (by rfl)
     refine ⟨z,zm,?_⟩
     change (f z)⁻¹ • ((3:ℝ) • y)=y
     rw [bot,smul_smul]
     norm_num
   · have np:0<n:=lt_trans (by norm_num) (lt_of_not_ge e)
     by_cases h:n≤1
     · let z:SpatialCoordinateTriple:=(n⁻¹ • y,2-n⁻¹)
       have nr:‖z.1‖=1:=by
         change ‖n⁻¹ • y‖=1
         rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr np.le)]
         change n⁻¹*n=1
         exact inv_mul_cancel₀ np.ne'
       have ilo:1≤n⁻¹:=by
         exact one_le_inv_iff₀.mpr ⟨np,h⟩
       have ihi:n⁻¹<3:=by
         rw [inv_lt_iff_one_lt_mul₀ np]
         linarith [lt_of_not_ge e]
       have zl:-1≤z.2:=by change -1≤2-n⁻¹;linarith
       have zu:z.2≤1:=by change 2-n⁻¹≤1;linarith
       have zne:z.2≠ -1:=by change 2-n⁻¹≠ -1;intro q;linarith
       have normz:‖z‖=1:=by
         rw [Prod.norm_def,nr,Real.norm_eq_abs,max_eq_left (abs_le.mpr ⟨zl,zu⟩)]
       have zm:z∈K:=⟨normz,Or.inr (nr ▸ r1.le)⟩
       have ht:f z=n⁻¹:=by
         change stockCubeChartHeight r z=n⁻¹
         by_cases z1:z.2=1
         · have hz:2-n⁻¹=1:=z1
           have eq:=((law z zm).2.2.2.2.2.1 z1).2
           rw [eq,nr,mul_one,be]
           linarith
         · have eq:=((law z zm).2.2.2.2.2.2.1 zne z1).2
           rw [eq]
           change 2-(2-n⁻¹)=n⁻¹
           ring
       refine ⟨z,zm,?_⟩
       change (f z)⁻¹ • (n⁻¹ • y)=y
       rw [ht,inv_inv,smul_smul,mul_inv_cancel₀ np.ne',one_smul]
     · have n1:1<n:=lt_of_not_ge h
       have den:0<a*n-1:=by dsimp only [a];nlinarith
       let s:=b*n/(a*n-1)
       have sp:0<s:=div_pos (mul_pos bp np) den
       have sr:r≤ s:=by
         apply (le_div_iff₀ den).mpr
         have identity:a*r-b=r/2:=ar
         have e:=congrArg (fun z:ℝ=>z*n) identity
         nlinarith
       have s1:s≤1:=by
         apply (div_le_iff₀ den).mpr
         change b=a-1 at be
         nlinarith [congrArg (fun z:ℝ=>z*n) be]
       let z:SpatialCoordinateTriple:=((s/n) • y,1)
       have nr:‖z.1‖=s:=by
         change ‖(s/n) • y‖=s
         rw [norm_smul,Real.norm_of_nonneg (div_nonneg sp.le np.le)]
         change s/n*n=s
         exact div_mul_cancel₀ _ np.ne'
       have normz:‖z‖=1:=by
         rw [Prod.norm_def,nr,show ‖z.2‖=1 from by norm_num [z],max_eq_right s1]
       have zm:z∈K:=⟨normz,Or.inr (nr.symm ▸ sr)⟩
       have ht:f z=s/n:=by
         change stockCubeChartHeight r z=s/n
         have eq:=((law z zm).2.2.2.2.2.1 (by rfl)).2
         rw [eq,nr]
         apply (eq_div_iff np.ne').mpr
         have formulaS:s*(a*n-1)=b*n:=div_mul_cancel₀ _ den.ne'
         nlinarith
       refine ⟨z,zm,?_⟩
       change (f z)⁻¹ • ((s/n) • y)=y
       rw [ht,smul_smul,inv_mul_cancel₀ (div_pos sp np).ne',one_smul]
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- All six face line skeletons can be simultaneously removed while
retaining a dense subset of the entire actual unit cube surface.
Even at physical cube edges and vertices there are arbitrarily close
strict face labels outside the finite prescribed supporting lines. -/
theorem every_finite_book_of_proper_raw_lines_on_each_actual_unit_cube_face_leaves_a_dense_collection_of_strict_face_labels
 (S:(Fin 3×Bool)→Finset (RawCoordinatePair×ℝ))(nz:∀i,∀u∈S i,u.1≠0):
 Dense (⋃i:Fin 3×Bool,{z:sphere (0:SpatialCoordinateTriple) 1|
   ∃q:RawCoordinatePair,‖q‖<1∧q∉originalRawLineBook (S i)∧z.val=stockCubeFaceInsert i q}):=by
 classical
 obtain ⟨read,face,inv,norm,iso⟩:=each_actual_unit_cube_face_has_exact_affine_raw_pair_coordinates_with_two_sided_inverse_and_true_max_norm_geometry
 apply Metric.dense_iff.mpr
 intro z ε ep
 have zn:‖z.val‖=1:=mem_sphere_zero_iff_norm.mp z.property
 obtain ⟨i,hi⟩:=actual_spatial_triple_max_norm_is_exactly_the_maximum_of_its_six_signed_linear_coordinate_readings.2 z.val
 have hg:stockTripleSignedCoordinateReading i z.val=1:=hi.trans zn
 let q:=stockCubeFaceRead i z.val
 have eq:stockCubeFaceInsert i q=z.val:=inv i z.val hg
 have qn:‖q‖≤1:=by
   have h:=norm i q
   rw [eq,zn] at h
   exact (le_max_right _ _).trans_eq h.symm
 let t:=min (ε/4) (1/2)
 have tp:0<t:=lt_min (by positivity) (by norm_num)
 have t1:t≤1:=by linarith [min_le_right (ε/4) (1/2:ℝ)]
 let p:RawCoordinatePair:=(1-t) • q
 have pn:‖p‖<1:=by
   dsimp only [p]
   rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t1)]
   exact (mul_le_of_le_one_right (sub_nonneg.mpr t1) qn).trans_lt (by linarith)
 have pq:dist p q≤t:=by
   rw [dist_eq_norm]
   have e:p-q=(-t) • q:=by dsimp only [p];rw [sub_smul,one_smul,neg_smul];abel
   rw [e,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos tp]
   exact mul_le_of_le_one_right tp.le qn
 let δ:=min (ε/4) ((1-‖p‖)/2)
 have dp:0<δ:=lt_min (by positivity) (half_pos (sub_pos.mpr pn))
 have dense:= (every_finite_book_of_proper_original_raw_lines_is_closed_and_has_dense_open_complement (S i) (nz i)).2
 obtain ⟨r,rp,rm⟩:=Metric.dense_iff.mp dense p δ dp
 have rp0:dist r p<δ:=mem_ball.mp rp
 have rn:‖r‖<1:=by
   have a:‖r‖≤‖r-p‖+‖p‖:=by calc ‖r‖=‖r-p+p‖:=by rw [sub_add_cancel]
        _≤‖r-p‖+‖p‖:=norm_add_le _ _
   rw [←dist_eq_norm] at a
   linarith [rp0,min_le_right (ε/4) ((1-‖p‖)/2)]
 have sz:stockCubeFaceInsert i r∈sphere (0:SpatialCoordinateTriple) 1:=mem_sphere_zero_iff_norm.mpr (by rw [norm,max_eq_left rn.le])
 let w:sphere (0:SpatialCoordinateTriple) 1:=⟨stockCubeFaceInsert i r,sz⟩
 refine ⟨w,?_,mem_iUnion.mpr ⟨i,r,rn,rm,rfl⟩⟩
 change dist (stockCubeFaceInsert i r) z.val<ε
 rw [←eq,iso]
 exact (dist_triangle r p q).trans_lt (by linarith [rp0,pq,min_le_left (ε/4) ((1-‖p‖)/2),min_le_left (ε/4) (1/2:ℝ)])
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

theorem every_closed_raw_segment_including_a_singleton_has_one_proper_original_supporting_line
 (a b:RawCoordinatePair):
 ∃v:RawCoordinatePair×ℝ,v.1≠0∧segment ℝ a b⊆originalRawLine v:=by
 classical
 let n:RawCoordinatePair:=if a=b then (1,0) else (b.2-a.2,a.1-b.1)
 let v:RawCoordinatePair×ℝ:=(n,n.1*a.1+n.2*a.2)
 have nz:n≠0:=by
   by_cases e:a=b
   · simp [n,e]
   · intro h
     have h1:b.2-a.2=0:=by simpa [n,e] using congrArg Prod.fst h
     have h2:a.1-b.1=0:=by simpa [n,e] using congrArg Prod.snd h
     exact e (Prod.ext (sub_eq_zero.mp h2) (sub_eq_zero.mp h1).symm)
 have endeq:n.1*b.1+n.2*b.2=n.1*a.1+n.2*a.2:=by
   by_cases e:a=b
   · rw [e]
   · simp [n,e];ring
 let L:RawCoordinatePair→L[ℝ]ℝ:=n.1 • ContinuousLinearMap.fst ℝ ℝ ℝ+n.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
 have eq(x:RawCoordinatePair):L x=n.1*x.1+n.2*x.2:=rfl
 refine ⟨v,nz,?_⟩
 intro x xm
 change L x=L a
 rw [segment_eq_image_lineMap] at xm
 obtain ⟨t,tm,rfl⟩:=xm
 have h:L b=L a:=endeq
 rw [AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,h]
 change (1-t)*L a+t*L a=L a
 ring

/-- Each face-coordinate projection of the ENTIRE spatial segment book
is contained in a finite proper raw straight-line book, including every
degenerate projected segment and every physical cube-edge segment. -/
theorem every_finite_spatial_segment_book_has_exact_finite_proper_supporting_raw_line_books_under_all_six_actual_cube_face_coordinates
 (T:Finset (SpatialCoordinateTriple×SpatialCoordinateTriple)):
 ∃S:(Fin 3×Bool)→Finset (RawCoordinatePair×ℝ),(∀i,∀u∈S i,u.1≠0)∧
 ∀i z,z∈normedMaterialSegmentBook T→stockCubeFaceRead i z∈originalRawLineBook (S i):=by
 classical
 let I:=Fin 3×Bool
 let U:=↥T
 letI:Fintype U:=Fintype.ofFinite U
 have each(i:I)(u:U):∃v:RawCoordinatePair×ℝ,v.1≠0∧
     segment ℝ (stockCubeFaceRead i u.val.1) (stockCubeFaceRead i u.val.2)⊆originalRawLine v:=
   every_closed_raw_segment_including_a_singleton_has_one_proper_original_supporting_line _ _
 choose v nz sub using each
 let S(i:I):Finset (RawCoordinatePair×ℝ):=Finset.univ.image (v i)
 refine ⟨S,?_,?_⟩
 · intro i u um
   obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp um
   exact nz i j
 · intro i z zm
   obtain ⟨u,um⟩:=mem_iUnion.mp zm
   have e:(stockCubeFaceRead i) '' segment ℝ u.val.1 u.val.2=
      segment ℝ (stockCubeFaceRead i u.val.1) (stockCubeFaceRead i u.val.2):=image_segment ℝ (stockCubeFaceRead i).toLinearMap.toAffineMap _ _
   have m:stockCubeFaceRead i z∈segment ℝ (stockCubeFaceRead i u.val.1) (stockCubeFaceRead i u.val.2):=e ▸ mem_image_of_mem _ um
   have h:stockCubeFaceRead i z∈originalRawLine (v i u):=sub i u m
   exact mem_iUnion.mpr ⟨⟨v i u,Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩⟩,h⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

def stockRawLineAffineRead(v:RawCoordinatePair×ℝ):RawCoordinatePair→ᵃ[ℝ]ℝ:=
 (v.1.1 • LinearMap.fst ℝ ℝ ℝ+v.1.2 • LinearMap.snd ℝ ℝ ℝ).toAffineMap-AffineMap.const ℝ RawCoordinatePair v.2

def stockRawLineSignedRead {S:Finset (RawCoordinatePair×ℝ)}(w:↥S→Bool)(v:↥S):RawCoordinatePair→ᵃ[ℝ]ℝ:=
 if w v then stockRawLineAffineRead v.val else -stockRawLineAffineRead v.val

def stockRawOpenSquareChamber {S:Finset (RawCoordinatePair×ℝ)}(w:↥S→Bool):Set RawCoordinatePair:=
 ball 0 1∩⋂v,stockRawLineSignedRead w v ⁻¹' Ioi 0

def stockRawClosedSquareChamber {S:Finset (RawCoordinatePair×ℝ)}(w:↥S→Bool):Set RawCoordinatePair:=
 closedBall 0 1∩⋂v,stockRawLineSignedRead w v ⁻¹' Ici 0

theorem stock_raw_line_zero_read_is_exact(v:RawCoordinatePair×ℝ)(x:RawCoordinatePair):
 stockRawLineAffineRead v x=0↔x∈originalRawLine v:=by
 change v.1.1*x.1+v.1.2*x.2-v.2=0↔_
 exact sub_eq_zero

theorem every_point_in_the_open_raw_square_off_the_finite_line_book_belongs_to_a_strict_sign_chamber
 (S:Finset (RawCoordinatePair×ℝ))(x:RawCoordinatePair)(xm:x∈ball 0 1)
 (away:x∉originalRawLineBook S):
 ∃w:↥S→Bool,x∈stockRawOpenSquareChamber w:=by
 classical
 let w(v:↥S):Bool:=decide (0<stockRawLineAffineRead v.val x)
 refine ⟨w,xm,mem_iInter.mpr fun v=>?_⟩
 have off:stockRawLineAffineRead v.val x≠0:=fun e=>away (mem_iUnion.mpr ⟨v,(stock_raw_line_zero_read_is_exact _ _).mp e⟩)
 change 0<stockRawLineSignedRead w v x
 rcases lt_or_gt_of_ne off with neg|pos
 · simp [stockRawLineSignedRead,w,neg.not_gt,neg]
 · simp [stockRawLineSignedRead,w,pos]

theorem every_strict_raw_square_line_chamber_is_convex_and_avoids_the_whole_original_line_book
 {S:Finset (RawCoordinatePair×ℝ)}(w:↥S→Bool):
 Convex ℝ (stockRawOpenSquareChamber w)∧Disjoint (stockRawOpenSquareChamber w) (originalRawLineBook S):=by
 refine ⟨(convex_ball 0 1).inter (convex_iInter fun v=>(convex_Ioi 0).affine_preimage (stockRawLineSignedRead w v)),?_⟩
 apply Set.disjoint_left.mpr
 intro x xm h
 obtain ⟨v,vm⟩:=mem_iUnion.mp h
 have z:stockRawLineAffineRead v.val x=0:=(stock_raw_line_zero_read_is_exact _ _).mpr vm
 have e:0<stockRawLineSignedRead w v x:=mem_iInter.mp xm.2 v
 by_cases h:w v <;>simp [stockRawLineSignedRead,h,z] at e

/-- Relax exactly the signs of one nonempty strict chamber and close
the true raw max-norm square. Every retained weak face and corner is
in its actual closure, by one genuine line segment to a strict witness. -/
theorem every_nonempty_strict_raw_square_line_arrangement_chamber_has_exact_closed_weak_affine_halfspace_closure
 {S:Finset (RawCoordinatePair×ℝ)}(w:↥S→Bool)
 (ne:(stockRawOpenSquareChamber w).Nonempty):
 closure (stockRawOpenSquareChamber w)=stockRawClosedSquareChamber w:=by
 have sub:stockRawOpenSquareChamber w⊆stockRawClosedSquareChamber w:=by
   intro x xm
   exact ⟨ball_subset_closedBall xm.1,mem_iInter.mpr fun v=>(show 0<stockRawLineSignedRead w v x from mem_iInter.mp xm.2 v).le⟩
 have closed:IsClosed (stockRawClosedSquareChamber w):=isClosed_closedBall.inter
   (isClosed_iInter fun v=>isClosed_Ici.preimage (stockRawLineSignedRead w v).continuous_of_finiteDimensional)
 refine subset_antisymm (closure_minimal sub closed) ?_
 obtain ⟨p,pm⟩:=ne
 intro x xm
 have via:openSegment ℝ x p⊆stockRawOpenSquareChamber w:=by
   intro z zm
   rw [openSegment_eq_image_lineMap] at zm
   obtain ⟨t,tm,rfl⟩:=zm
   have xn:‖x‖≤1:=by simpa only [mem_closedBall,dist_zero_right] using xm.1
   have pn:‖p‖<1:=by simpa only [mem_ball,dist_zero_right] using pm.1
   refine ⟨?_,mem_iInter.mpr fun v=>?_⟩
   · rw [mem_ball,dist_zero_right,AffineMap.lineMap_apply_module]
     calc
       ‖(1-t) • x+t • p‖≤‖(1-t) • x‖+‖t • p‖:=norm_add_le _ _
       _=(1-t)*‖x‖+t*‖p‖:=by rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr tm.2.le),Real.norm_of_nonneg tm.1.le]
       _<(1-t)*1+t*1:=add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left xn (sub_nonneg.mpr tm.2.le)) (mul_lt_mul_of_pos_left pn tm.1)
       _=1:=by ring
   · change 0<stockRawLineSignedRead w v (AffineMap.lineMap (k:=ℝ) x p t)
     have a:0≤ stockRawLineSignedRead w v x:=mem_iInter.mp xm.2 v
     have b:0<stockRawLineSignedRead w v p:=mem_iInter.mp pm.2 v
     rw [(stockRawLineSignedRead w v).apply_lineMap,AffineMap.lineMap_apply_ring]
     exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr tm.2.le) a) (mul_pos tm.1 b)
 exact closure_mono via (segment_subset_closure_openSegment (left_mem_segment ℝ x p))
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

def stockCubeSurfaceChamber {S:Finset (RawCoordinatePair×ℝ)}(i:Fin 3×Bool)(w:↥S→Bool):Set (sphere (0:SpatialCoordinateTriple) 1):=
 {z|∃x∈stockRawOpenSquareChamber w,z.val=stockCubeFaceInsert i x}

def stockRawSquareFaceBound(i:Fin 4):RawCoordinatePair→ᵃ[ℝ]ℝ:=
 let X:RawCoordinatePair→ᵃ[ℝ]ℝ:=(LinearMap.fst ℝ ℝ ℝ).toAffineMap
 let Y:RawCoordinatePair→ᵃ[ℝ]ℝ:=(LinearMap.snd ℝ ℝ ℝ).toAffineMap
 let C0:RawCoordinatePair→ᵃ[ℝ]ℝ:=AffineMap.const ℝ RawCoordinatePair 1
 ![C0-X,C0+X,C0-Y,C0+Y] i

theorem actual_closed_raw_square_is_exactly_its_four_affine_side_bounds(x:RawCoordinatePair):
 x∈closedBall (0:RawCoordinatePair) 1↔∀i,0≤ stockRawSquareFaceBound i x:=by
 rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
 constructor
 · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ i
   fin_cases i <;> change 0≤_ <;>simp [stockRawSquareFaceBound] <;>linarith
 · intro h
   have h0:=h 0;have h1:=h 1;have h2:=h 2;have h3:=h 3
   change 0≤1-x.1 at h0
   change 0≤1+x.1 at h1
   change 0≤1-x.2 at h2
   change 0≤1+x.2 at h3
   exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- Each strict chamber on the true unit cube has a connected image,
and its exact closure in the cube surface is the corresponding
closed affine-halfspace face patch in actual spatial coordinates.
This holds across actual cube corners without relying on a planar
projection preserving spherical line shapes. -/
theorem every_nonempty_strict_raw_face_chamber_has_connected_cube_image_and_exact_closed_polyhedral_face_closure
 {S:Finset (RawCoordinatePair×ℝ)}(i:Fin 3×Bool)(w:↥S→Bool)
 (ne:(stockRawOpenSquareChamber w).Nonempty):
 IsPreconnected (stockCubeSurfaceChamber i w)∧
 ∃B:(Fin 4⊕↥S)→SpatialCoordinateTriple→ᵃ[ℝ]ℝ,
 Subtype.val '' closure (stockCubeSurfaceChamber i w)=
 {z|stockTripleSignedCoordinateReading i z=1∧∀j,0≤B j z}:=by
 classical
 obtain ⟨read,face,inv,norm,iso⟩:=each_actual_unit_cube_face_has_exact_affine_raw_pair_coordinates_with_two_sided_inverse_and_true_max_norm_geometry
 let U:=stockRawOpenSquareChamber w
 let D:=stockRawClosedSquareChamber w
 let V:=stockCubeSurfaceChamber i w
 have e:closure U=D:=every_nonempty_strict_raw_square_line_arrangement_chamber_has_exact_closed_weak_affine_halfspace_closure w ne
 have dn:D⊆closedBall (0:RawCoordinatePair) 1:=inter_subset_left
 have cmp:IsCompact D:=isCompact_closedBall _ _ |>.inter_right (isClosed_iInter fun v=>isClosed_Ici.preimage (stockRawLineSignedRead w v).continuous_of_finiteDimensional)
 have us:U⊆D:=e ▸ subset_closure
 have inSphere(x:RawCoordinatePair)(xm:x∈D):stockCubeFaceInsert i x∈sphere (0:SpatialCoordinateTriple) 1:=by
   have a:‖x‖≤1:=by simpa only [mem_closedBall,dist_zero_right] using dn xm
   exact mem_sphere_zero_iff_norm.mpr (by rw [norm,max_eq_left a])
 let f:C(D,sphere (0:SpatialCoordinateTriple) 1):=⟨fun x=>⟨stockCubeFaceInsert i x.val,inSphere x.val x.property⟩,
    ((stockCubeFaceInsert i).continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _⟩
 let c:C(U,sphere (0:SpatialCoordinateTriple) 1):=⟨fun x=>⟨stockCubeFaceInsert i x.val,inSphere x.val (us x.property)⟩,
    ((stockCubeFaceInsert i).continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _⟩
 have cv:range c=V:=by
   ext z;constructor
   · rintro ⟨x,rfl⟩;exact ⟨x.val,x.property,rfl⟩
   · rintro ⟨x,xm,eq⟩;exact ⟨⟨x,xm⟩,Subtype.ext eq.symm⟩
 have con:IsPreconnected V:=by
   rw [←cv]
   letI:PreconnectedSpace U:=isPreconnected_iff_preconnectedSpace.mp ((every_strict_raw_square_line_chamber_is_convex_and_avoids_the_whole_original_line_book w).1.isPreconnected)
   exact isPreconnected_range c.continuous
 letI:CompactSpace D:=isCompact_iff_compactSpace.mp cmp
 have fr:IsClosed (range f):=(isCompact_range f.continuous).isClosed
 have vr:V⊆range f:=by
   rintro z ⟨x,xm,eq⟩
   exact ⟨⟨x,us xm⟩,Subtype.ext eq.symm⟩
 have rr:closure V=range f:=by
   refine subset_antisymm (closure_minimal vr fr) ?_
   rintro z ⟨x,rfl⟩
   apply closure_subtype.mpr
   have vi:Subtype.val '' V=(stockCubeFaceInsert i) '' U:=by
     ext q;constructor
     · rintro ⟨z,⟨p,pm,eq⟩,rfl⟩;exact ⟨p,pm,eq.symm⟩
     · rintro ⟨p,pm,rfl⟩
       exact ⟨c ⟨p,pm⟩,⟨p,pm,rfl⟩,rfl⟩
   rw [vi]
   exact image_closure_subset_closure_image (stockCubeFaceInsert i).continuous_of_finiteDimensional ⟨x.val,e.symm ▸ x.property,rfl⟩
 let B:(Fin 4⊕↥S)→SpatialCoordinateTriple→ᵃ[ℝ]ℝ:=fun j=>
   (Sum.elim stockRawSquareFaceBound (stockRawLineSignedRead w) j).comp (stockCubeFaceRead i).toLinearMap.toAffineMap
 refine ⟨con,B,?_⟩
 rw [rr]
 ext z;constructor
 · rintro ⟨x,⟨p,rfl⟩,rfl⟩
   refine ⟨face i p.val,?_⟩
   intro j
   change 0≤(Sum.elim stockRawSquareFaceBound (stockRawLineSignedRead w) j) (stockCubeFaceRead i (stockCubeFaceInsert i p.val))
   rw [read]
   rcases j with u|v
   · exact (actual_closed_raw_square_is_exactly_its_four_affine_side_bounds p.val).mp p.property.1 u
   · exact mem_iInter.mp p.property.2 v
 · rintro ⟨hz,hB⟩
   let x:=stockCubeFaceRead i z
   have xm:x∈D:=by
     refine ⟨(actual_closed_raw_square_is_exactly_its_four_affine_side_bounds x).mpr (fun u=>hB (.inl u)),mem_iInter.mpr fun v=>hB (.inr v)⟩
   exact ⟨f ⟨x,xm⟩,⟨⟨x,xm⟩,rfl⟩,inv i z hz⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact region recovery from a dense finite chamber book. This applies
to a Jordan disk on a polygonal sphere: once the original polygonal
rim lies in the removed arrangement skeleton, each connected full
chamber is entirely inside or outside. Its finite selected closed
chamber union is precisely the entire disk including all face seams,
not just a dense interior subset. -/
theorem every_regular_closed_region_whose_frontier_misses_dense_finite_connected_chambers_is_exactly_their_selected_closed_chamber_book
 {X I:Type*}[TopologicalSpace X][Finite I]
 (D:Set X)(regular:closure (interior D)=D)
 (U:I→Set X)(connected:∀i,IsPreconnected (U i))
 (miss:∀i,Disjoint (U i) (frontier D))
 (dense:Dense (⋃i,U i)):
 D=⋃i:↥{i:I|(U i∩D).Nonempty},closure (U i.val):=by
 classical
 have dc:IsClosed D:=regular ▸ isClosed_closure
 let J:={i:I|(U i∩D).Nonempty}
 let W:Set X:=⋃i:J,closure (U i.val)
 have closed:IsClosed W:=isClosed_iUnion_of_finite (fun _=>isClosed_closure)
 have selected(i:J):U i.val⊆D:=by
   let K:=↥(U i.val)
   let E:Set K:=Subtype.val ⁻¹' D
   have ec:IsClosed E:=dc.preimage continuous_subtype_val
   have eq:E=Subtype.val ⁻¹' interior D:=by
     ext x;constructor
     · intro h
       have t:x.val∉frontier D:=fun q=>(Set.disjoint_left.mp (miss i.val)) x.property q
       by_contra no
       exact t ⟨subset_closure h,no⟩
     · intro h
       change x.val∈D
       exact interior_subset (show x.val∈interior D from h)
   have eo:IsOpen E:=by rw [eq];exact isOpen_interior.preimage continuous_subtype_val
   letI:PreconnectedSpace K:=isPreconnected_iff_preconnectedSpace.mp (connected i.val)
   obtain ⟨p,pm⟩:=i.property
   have full:E=univ:=IsClopen.eq_univ ⟨ec,eo⟩ ⟨⟨p,pm.1⟩,pm.2⟩
   intro x xm
   have m:(⟨x,xm⟩:K)∈E:=by rw [full];trivial
   exact m
 have wd:W⊆D:=by
   intro x xm
   obtain ⟨i,im⟩:=mem_iUnion.mp xm
   exact closure_minimal (selected i) dc im
 have iw:interior D⊆W:=by
   intro x xm
   by_contra no
   have o:IsOpen (interior D∩Wᶜ):=isOpen_interior.inter closed.isOpen_compl
   have ne:(interior D∩Wᶜ).Nonempty:=⟨x,xm,no⟩
   obtain ⟨p,pm,dm⟩:=dense.inter_open_nonempty _ o ne
   obtain ⟨i,im⟩:=mem_iUnion.mp dm
   let j:J:=⟨i,⟨p,im,interior_subset pm.1⟩⟩
   exact pm.2 (mem_iUnion.mpr ⟨j,subset_closure im⟩)
 exact (regular ▸ closure_minimal iw closed).antisymm wd
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A true regular closed disk region of the spatial unit cube whose
entire relative frontier is a finite polygonal segment book has an
EXACT finite closed affine-halfspace face cover. Construct the actual
line arrangement of all projected rim segments on the six real cube
faces; select each full chamber meeting the region. All original
cube seams, line boundaries and vertices follow from regular closure.
No polygonal approximation, planar projection preserving curves,
or external triangulation theorem is required. -/
theorem every_regular_closed_region_of_the_actual_unit_cube_with_finite_polygonal_frontier_has_exact_finite_closed_affine_halfspace_face_book
 (D:Set (sphere (0:SpatialCoordinateTriple) 1))(reg:closure (interior D)=D)
 (T:Finset (SpatialCoordinateTriple×SpatialCoordinateTriple))
 (rim:Subtype.val '' frontier D⊆normedMaterialSegmentBook T):
 ∃(n m:ℕ)(G:Fin n→SpatialCoordinateTriple→L[ℝ]ℝ)(B:Fin n→Fin m→SpatialCoordinateTriple→ᵃ[ℝ]ℝ),
 Subtype.val '' D=⋃i,{z|G i z=1∧∀j,0≤B i j z}:=by
 classical
 obtain ⟨S,nz,support⟩:=every_finite_spatial_segment_book_has_exact_finite_proper_supporting_raw_line_books_under_all_six_actual_cube_face_coordinates T
 let I:=Fin 3×Bool
 let J:={k:(Σ i:I,↥(S i)→Bool)//(stockRawOpenSquareChamber k.2).Nonempty}
 letI:Fintype J:=Fintype.ofFinite J
 let U(j:J):Set (sphere (0:SpatialCoordinateTriple) 1):=stockCubeSurfaceChamber j.val.1 j.val.2
 have conn(j:J):IsPreconnected (U j):=(every_nonempty_strict_raw_face_chamber_has_connected_cube_image_and_exact_closed_polyhedral_face_closure j.val.1 j.val.2 j.property).1
 have miss(j:J):Disjoint (U j) (frontier D):=by
   apply Set.disjoint_left.mpr
   rintro z ⟨x,xm,eq⟩ zf
   have h:stockCubeFaceRead j.val.1 z.val∈originalRawLineBook (S j.val.1):=support j.val.1 z.val (rim ⟨z,zf,rfl⟩)
   rw [eq,each_actual_unit_cube_face_has_exact_affine_raw_pair_coordinates_with_two_sided_inverse_and_true_max_norm_geometry.1] at h
   exact (Set.disjoint_left.mp (every_strict_raw_square_line_chamber_is_convex_and_avoids_the_whole_original_line_book j.val.2).2) xm h
 have dens:Dense (⋃j,U j):=by
   apply (every_finite_book_of_proper_raw_lines_on_each_actual_unit_cube_face_leaves_a_dense_collection_of_strict_face_labels S nz).mono
   intro z zm
   obtain ⟨i,x,xn,xoff,eq⟩:=mem_iUnion.mp zm
   have xb:x∈ball (0:RawCoordinatePair) 1:=mem_ball.mpr (by rw [dist_zero_right];exact xn)
   obtain ⟨w,wm⟩:=every_point_in_the_open_raw_square_off_the_finite_line_book_belongs_to_a_strict_sign_chamber (S i) x xb xoff
   let j:J:=⟨⟨i,w⟩,⟨x,wm⟩⟩
   exact mem_iUnion.mpr ⟨j,x,wm,eq⟩
 have cells:=every_regular_closed_region_whose_frontier_misses_dense_finite_connected_chambers_is_exactly_their_selected_closed_chamber_book D reg U conn miss dens
 let K:={j:J//(U j∩D).Nonempty}
 letI:Fintype K:=Fintype.ofFinite K
 have each(k:K):∃B:(Fin 4⊕↥(S k.val.val.1))→SpatialCoordinateTriple→ᵃ[ℝ]ℝ,
   Subtype.val '' closure (U k.val)={z|stockTripleSignedCoordinateReading k.val.val.1 z=1∧∀j,0≤B j z}:=
   (every_nonempty_strict_raw_face_chamber_has_connected_cube_image_and_exact_closed_polyhedral_face_closure k.val.val.1 k.val.val.2 k.val.property).2
 choose B same using each
 let All:Finset (RawCoordinatePair×ℝ):=Finset.univ.biUnion S
 let R:=Fin 4⊕↥All
 letI:Fintype R:=Fintype.ofFinite R
 let W(k:K):R→SpatialCoordinateTriple→ᵃ[ℝ]ℝ
   | .inl j=>B k (.inl j)
   | .inr v=>if h:v.val∈S k.val.val.1 then B k (.inr ⟨v.val,h⟩) else AffineMap.const ℝ SpatialCoordinateTriple 0
 have uniform(k:K):Subtype.val '' closure (U k.val)=
    {z|stockTripleSignedCoordinateReading k.val.val.1 z=1∧∀j,0≤W k j z}:=by
   rw [same k]
   ext z;constructor
   · rintro ⟨face,h⟩
     refine ⟨face,?_⟩
     intro u
     rcases u with j|v
     · exact h (.inl j)
     · dsimp only [W]
       split
       · exact h _
       · simp
   · rintro ⟨face,h⟩
     refine ⟨face,?_⟩
     intro u
     rcases u with j|v
     · exact h (.inl j)
     · have vm:v.val∈All:=Finset.mem_biUnion.mpr ⟨k.val.val.1,Finset.mem_univ _,v.property⟩
       have hm:=h (.inr ⟨v.val,vm⟩)
       simpa only [W,dif_pos v.property] using hm
 let eK:=Fintype.equivFin K
 let eR:=Fintype.equivFin R
 let G(k:Fin (Fintype.card K)):=stockTripleSignedCoordinateReading (eK.symm k).val.val.1
 let B0(k:Fin (Fintype.card K))(u:Fin (Fintype.card R)):=W (eK.symm k) (eR.symm u)
 refine ⟨Fintype.card K,Fintype.card R,G,B0,?_⟩
 rw [cells,image_iUnion]
 ext z;constructor
 · intro h
   obtain ⟨k,km⟩:=mem_iUnion.mp h
   rw [uniform k] at km
   refine mem_iUnion.mpr ⟨eK k,?_,?_⟩
   · change stockTripleSignedCoordinateReading (eK.symm (eK k)).val.val.1 z=1
     rw [eK.symm_apply_apply]
     exact km.1
   · intro j
     change 0≤W (eK.symm (eK k)) (eR.symm j) z
     rw [eK.symm_apply_apply]
     exact km.2 _
 · intro h
   obtain ⟨k,⟨face,h⟩⟩:=mem_iUnion.mp h
   let j:=eK.symm k
   have m:z∈Subtype.val '' closure (U j.val):=by
     rw [uniform j]
     refine ⟨face,?_⟩
     intro v
     have e:=h (eR v)
     change 0≤W j (eR.symm (eR v)) z at e
     rw [eR.symm_apply_apply] at e
     exact e
   exact mem_iUnion.mpr ⟨j,m⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A nonconstant real affine reading on the raw coordinate pair has
actual straight-line level sets, even when clipped by arbitrary compact
convex material banks. No polygonal regularity of the bank is needed. -/
theorem every_nonconstant_real_affine_raw_pair_level_has_exact_faithful_coordinate_and_compact_convex_clips_are_closed_segments
 (B:RawCoordinatePair→ᵃ[ℝ]ℝ)(bn:∃x y,B x≠B y)(s:ℝ):
 ∃v:RawCoordinatePair×ℝ,v.1≠0∧(∀x,B x=s↔x∈originalRawLine v)∧
 ∀(K:Set RawCoordinatePair),IsCompact K→ Convex ℝ K→
 (K∩{x|B x=s}).Nonempty→∃a b:RawCoordinatePair,K∩{x|B x=s}=segment ℝ a b:=by
 classical
 let l:=B.linear
 let v:RawCoordinatePair×ℝ:=((l (1,0),l (0,1)),s-B 0)
 have linear(x:RawCoordinatePair):l x=x.1*l (1,0)+x.2*l (0,1):=by
   have e:x=x.1 • ((1,0):RawCoordinatePair)+x.2 • ((0,1):RawCoordinatePair):=by ext <;>simp
   conv_lhs=>rw [e]
   rw [map_add,map_smul,map_smul]
   rfl
 have form(x:RawCoordinatePair):B x=B 0+x.1*l (1,0)+x.2*l (0,1):=by
   have h:l (x-0)=B x-B 0:=B.linearMap_vsub x 0
   rw [sub_zero,linear] at h
   linarith
 have nz:v.1≠0:=by
   intro e
   have e1:l (1,0)=0:=congrArg Prod.fst e
   have e2:l (0,1)=0:=congrArg Prod.snd e
   obtain ⟨x,y,ne⟩:=bn
   apply ne
   rw [form x,form y,e1,e2]
   ring
 have eq(x:RawCoordinatePair):B x=s↔x∈originalRawLine v:=by
   change B x=s↔l (1,0)*x.1+l (0,1)*x.2=s-B 0
   rw [form]
   constructor <;>intro h <;>linarith
 refine ⟨v,nz,eq,?_⟩
 intro K kc kv kn
 have same:{x:RawCoordinatePair|B x=s}=originalRawLine v:=by ext x;exact eq x
 rw [same] at kn ⊢
 obtain ⟨a,am,b,bm,e⟩:=every_nonempty_compact_convex_raw_stock_piece_intersected_with_a_proper_raw_line_is_a_closed_segment K kc kv v nz kn
 exact ⟨a,b,e⟩
end
end GenuineControlledDiskTaming
end


end

/- Source component Dec30CenteredCubeNarrowExactJoinedPage03V1; verified SHA256 b8f94f2807f24b4970408d3314a9c4ad5467ccfa506d51ff01dc425f764f5385. -/
section
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Add all actual nonconstant affine test zero-lines to a finite
raw arrangement. On each nonempty strict chamber and its entire
closure, every affine halfspace inequality holding at one strict
point holds everywhere. Constant rows are handled exactly without
adding a fake supporting line. -/
theorem any_finite_family_of_affine_halfspace_tests_has_one_finite_proper_raw_line_refinement_whose_strict_chambers_and_closures_respect_every_satisfied_row
 {I:Type*}[Finite I](B:I→RawCoordinatePair→ᵃ[ℝ]ℝ)
 (S:Finset (RawCoordinatePair×ℝ))(nz:∀v∈S,v.1≠0):
 ∃T:Finset (RawCoordinatePair×ℝ),S⊆T∧(∀v∈T,v.1≠0)∧
  ∀w:↥T→Bool,∀i:I,∀y∈stockRawOpenSquareChamber w,0≤B i y→
    ∀x∈stockRawClosedSquareChamber w,0≤B i x:=by
 classical
 let J:={i:I//∃x y,B i x≠B i y}
 letI:Fintype J:=Fintype.ofFinite J
 have each(j:J):∃v:RawCoordinatePair×ℝ,v.1≠0∧(∀x,B j.val x=0↔x∈originalRawLine v):=by
   obtain ⟨v,p,e,_⟩:=every_nonconstant_real_affine_raw_pair_level_has_exact_faithful_coordinate_and_compact_convex_clips_are_closed_segments (B j.val) j.property 0
   exact ⟨v,p,e⟩
 choose v vp ve using each
 let T:=S∪Finset.univ.image v
 refine ⟨T,Finset.subset_union_left,?_,?_⟩
 · intro u um
   rcases Finset.mem_union.mp um with h|h
   · exact nz u h
   · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
     exact vp j
 · intro w i y ym yb x xm
   let U:=stockRawOpenSquareChamber w
   let D:=stockRawClosedSquareChamber w
   have e:closure U=D:=every_nonempty_strict_raw_square_line_arrangement_chamber_has_exact_closed_weak_affine_halfspace_closure w ⟨y,ym⟩
   by_cases varying:∃a b,B i a≠B i b
   · let j:J:=⟨i,varying⟩
     have m:v j∈T:=Finset.mem_union_right S (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
     have off:∀z∈U,B i z≠0:=by
       intro z zm z0
       have h: z∈originalRawLineBook T:=mem_iUnion.mpr ⟨⟨v j,m⟩,(ve j z).mp z0⟩
       exact Set.disjoint_left.mp (every_strict_raw_square_line_chamber_is_convex_and_avoids_the_whole_original_line_book w).2 zm h
     let Ap:Set RawCoordinatePair:=(B i) ⁻¹' Ioi 0
     let An:Set RawCoordinatePair:=(B i) ⁻¹' Iio 0
     have ct:Continuous (B i):=(B i).continuous_of_finiteDimensional
     have pa:IsOpen Ap:=isOpen_Ioi.preimage ct
     have na:IsOpen An:=isOpen_Iio.preimage ct
     have dis:Disjoint Ap An:=by
       apply Set.disjoint_left.mpr
       intro z zp zn
       exact (not_lt_of_ge (show 0≤B i z from le_of_lt zp)) zn
     have cov:U⊆Ap∪An:=by
       intro z zm
       rcases lt_or_gt_of_ne (off z zm) with h|h
       · exact Or.inr h
       · exact Or.inl h
     have co:IsPreconnected U:=(every_strict_raw_square_line_chamber_is_convex_and_avoids_the_whole_original_line_book w).1.isPreconnected
     rcases IsPreconnected.subset_or_subset pa na dis cov co with all|all
     · have closed:IsClosed ((B i) ⁻¹' Ici 0):=isClosed_Ici.preimage ct
       have included:closure U⊆(B i) ⁻¹' Ici 0:=closure_minimal (fun z zm=>(show 0<B i z from all zm).le) closed
       exact included (e.symm ▸ xm)
     · exact False.elim ((not_lt_of_ge yb) (all ym))
   · push_neg at varying
     rw [varying x y]
     exact yb
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Compatibility between the exact cube surface closure and its
literal raw closed-square coordinates. Both inclusion of the cube
and the actual affine face insertion are closed embeddings; hence
we retain all original chamber boundary labels, not just its
spatial halfspace description. -/
theorem every_nonempty_strict_cube_face_chamber_has_exact_closure_equal_to_its_raw_closed_chamber_image_under_the_actual_affine_face_coordinates
 {S:Finset (RawCoordinatePair×ℝ)}(i:Fin 3×Bool)(w:↥S→Bool)
 (ne:(stockRawOpenSquareChamber w).Nonempty):
 Subtype.val '' closure (stockCubeSurfaceChamber i w)=
  stockCubeFaceInsert i '' stockRawClosedSquareChamber w:=by
 obtain ⟨read,face,inv,norm,iso⟩:=each_actual_unit_cube_face_has_exact_affine_raw_pair_coordinates_with_two_sided_inverse_and_true_max_norm_geometry
 let U:=stockRawOpenSquareChamber w
 let D:=stockRawClosedSquareChamber w
 have e:closure U=D:=every_nonempty_strict_raw_square_line_arrangement_chamber_has_exact_closed_weak_affine_halfspace_closure w ne
 let V:=stockCubeSurfaceChamber i w
 have insertIsometry:Isometry (stockCubeFaceInsert i):=isometry_iff_dist_eq.mpr (iso i)
 have closedFace:Topology.IsClosedEmbedding (stockCubeFaceInsert i):=insertIsometry.isClosedEmbedding
 have closedCube:Topology.IsClosedEmbedding (Subtype.val:sphere (0:SpatialCoordinateTriple) 1→SpatialCoordinateTriple):=isClosed_sphere.isClosedEmbedding_subtypeVal
 have images:Subtype.val '' V=(stockCubeFaceInsert i) '' U:=by
   ext z;constructor
   · rintro ⟨q,⟨x,xm,eq⟩,rfl⟩
     exact ⟨x,xm,eq.symm⟩
   · rintro ⟨x,xm,rfl⟩
     have xn:‖x‖<1:=by simpa only [mem_ball,dist_zero_right] using xm.1
     have m:stockCubeFaceInsert i x∈sphere (0:SpatialCoordinateTriple) 1:=mem_sphere_zero_iff_norm.mpr (by rw [norm,max_eq_left xn.le])
     exact ⟨⟨stockCubeFaceInsert i x,m⟩,⟨x,xm,rfl⟩,rfl⟩
 change Subtype.val '' closure V=(stockCubeFaceInsert i) '' D
 rw [←closedCube.closure_image_eq,images,closedFace.closure_image_eq,e]
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

def stockSelectedCubeChamberIndex
 (D:Set (sphere (0:SpatialCoordinateTriple) 1))
 (S:(Fin 3×Bool)→Finset (RawCoordinatePair×ℝ)):Type:=
 {k:(Σ i:Fin 3×Bool,↥(S i)→Bool)//(stockCubeSurfaceChamber k.1 k.2∩D).Nonempty}

/-- A common exact line arrangement simultaneously refines the
original polygonal cube boundary and every actual affine height
test on each of all six faces. In each selected nonempty strict raw
chamber, one genuine original height branch works on its ENTIRE
closed chamber, not only dense interior samples. The exact raw
closed chamber union retains all true spatial cube seams, while
the chosen strict chamber geometry remains available for a
conforming triangular fan mesh. -/
theorem every_regular_closed_polygonal_cube_region_and_finite_affine_height_atlas_have_one_exact_common_six_face_chamber_refinement_retaining_the_full_closed_raw_coordinates
 {J V:Type*}[Finite J][Finite V]
 (D:Set (sphere (0:SpatialCoordinateTriple) 1))(reg:closure (interior D)=D)
 (T:Finset (SpatialCoordinateTriple×SpatialCoordinateTriple))
 (rim:Subtype.val '' frontier D⊆normedMaterialSegmentBook T)
 (f:SpatialCoordinateTriple→ℝ)(B:J→SpatialCoordinateTriple→ᵃ[ℝ]ℝ)
 (L:J→V→SpatialCoordinateTriple→ᵃ[ℝ]ℝ)
 (atlas:∀z:SpatialCoordinateTriple,∃j,∀v,0≤L j v z)
 (read:∀j z,(∀v,0≤L j v z)→f z=B j z):
 ∃S:(Fin 3×Bool)→Finset (RawCoordinatePair×ℝ),(∀i,∀u∈S i,u.1≠0)∧
 let C:=stockSelectedCubeChamberIndex D S
 ∃pick:C→J,
  (Subtype.val '' D=⋃k:C,stockCubeFaceInsert k.val.1 '' stockRawClosedSquareChamber k.val.2)∧
  (∀k:C,(stockRawOpenSquareChamber k.val.2).Nonempty)∧
  ∀k:C,∀x∈stockRawClosedSquareChamber k.val.2,
    f (stockCubeFaceInsert k.val.1 x)=B (pick k) (stockCubeFaceInsert k.val.1 x):=by
 classical
 obtain ⟨S0,nz0,support⟩:=every_finite_spatial_segment_book_has_exact_finite_proper_supporting_raw_line_books_under_all_six_actual_cube_face_coordinates T
 let I:=Fin 3×Bool
 have refinement(i:I):∃S:Finset (RawCoordinatePair×ℝ),S0 i⊆S∧(∀u∈S,u.1≠0)∧
  ∀w:↥S→Bool,∀j:J×V,∀y∈stockRawOpenSquareChamber w,0≤L j.1 j.2 (stockCubeFaceInsert i y)→
        ∀x∈stockRawClosedSquareChamber w,0≤L j.1 j.2 (stockCubeFaceInsert i x):=
  any_finite_family_of_affine_halfspace_tests_has_one_finite_proper_raw_line_refinement_whose_strict_chambers_and_closures_respect_every_satisfied_row
    (fun j:J×V=>(L j.1 j.2).comp (stockCubeFaceInsert i)) (S0 i) (nz0 i)
 choose S sub nz respects using refinement
 let Q:={k:(Σ i:I,↥(S i)→Bool)//(stockRawOpenSquareChamber k.2).Nonempty}
 let U(q:Q):Set (sphere (0:SpatialCoordinateTriple) 1):=stockCubeSurfaceChamber q.val.1 q.val.2
 have conn(q:Q):IsPreconnected (U q):=(every_nonempty_strict_raw_face_chamber_has_connected_cube_image_and_exact_closed_polyhedral_face_closure q.val.1 q.val.2 q.property).1
 have miss(q:Q):Disjoint (U q) (frontier D):=by
   apply Set.disjoint_left.mpr
   rintro z ⟨x,xm,eq⟩ zf
   have h:stockCubeFaceRead q.val.1 z.val∈originalRawLineBook (S0 q.val.1):=support q.val.1 z.val (rim ⟨z,zf,rfl⟩)
   rw [eq,each_actual_unit_cube_face_has_exact_affine_raw_pair_coordinates_with_two_sided_inverse_and_true_max_norm_geometry.1] at h
   obtain ⟨u,ux⟩:=mem_iUnion.mp h
   have hm:x∈originalRawLineBook (S q.val.1):=mem_iUnion.mpr ⟨⟨u.val,sub q.val.1 u.property⟩,ux⟩
   exact Set.disjoint_left.mp (every_strict_raw_square_line_chamber_is_convex_and_avoids_the_whole_original_line_book q.val.2).2 xm hm
 have dens:Dense (⋃q,U q):=by
   apply (every_finite_book_of_proper_raw_lines_on_each_actual_unit_cube_face_leaves_a_dense_collection_of_strict_face_labels S nz).mono
   intro z zm
   obtain ⟨i,x,xn,xoff,eq⟩:=mem_iUnion.mp zm
   have xb:x∈ball (0:RawCoordinatePair) 1:=mem_ball.mpr (by rw [dist_zero_right];exact xn)
   obtain ⟨w,wm⟩:=every_point_in_the_open_raw_square_off_the_finite_line_book_belongs_to_a_strict_sign_chamber (S i) x xb xoff
   let q:Q:=⟨⟨i,w⟩,⟨x,wm⟩⟩
   exact mem_iUnion.mpr ⟨q,x,wm,eq⟩
 have cells:=every_regular_closed_region_whose_frontier_misses_dense_finite_connected_chambers_is_exactly_their_selected_closed_chamber_book D reg U conn miss dens
 let C:=stockSelectedCubeChamberIndex D S
 have cne(k:C):(stockRawOpenSquareChamber k.val.2).Nonempty:=by
   obtain ⟨z,⟨x,xm,eq⟩,_⟩:=k.property
   exact ⟨x,xm⟩
 have comp(k:C):∃j:J,∀x∈stockRawClosedSquareChamber k.val.2,
   f (stockCubeFaceInsert k.val.1 x)=B j (stockCubeFaceInsert k.val.1 x):=by
   obtain ⟨x,xm⟩:=cne k
   obtain ⟨j,jm⟩:=atlas (stockCubeFaceInsert k.val.1 x)
   exact ⟨j,fun y ym=>read j _ (fun v=>respects k.val.1 k.val.2 (j,v) x xm (jm v) y ym)⟩
 choose pick picked using comp
 refine ⟨S,nz,pick,?_,cne,picked⟩
 have left:=congrArg (fun A:Set (sphere (0:SpatialCoordinateTriple) 1)=>Subtype.val '' A) cells
 rw [image_iUnion] at left
 change Subtype.val '' D=⋃k:C,stockCubeFaceInsert k.val.1 '' stockRawClosedSquareChamber k.val.2
 rw [left]
 ext z;constructor
 · intro h
   obtain ⟨q,qm⟩:=mem_iUnion.mp h
   let k:C:=⟨q.val.val,q.property⟩
   have e:=every_nonempty_strict_cube_face_chamber_has_exact_closure_equal_to_its_raw_closed_chamber_image_under_the_actual_affine_face_coordinates q.val.val.1 q.val.val.2 q.val.property
   change z∈Subtype.val '' closure (stockCubeSurfaceChamber q.val.val.1 q.val.val.2) at qm
   rw [e] at qm
   exact mem_iUnion.mpr ⟨k,qm⟩
 · intro h
   obtain ⟨k,km⟩:=mem_iUnion.mp h
   let q:Q:=⟨k.val,cne k⟩
   have e:=every_nonempty_strict_cube_face_chamber_has_exact_closure_equal_to_its_raw_closed_chamber_image_under_the_actual_affine_face_coordinates k.val.1 k.val.2 (cne k)
   rw [←e] at km
   exact mem_iUnion.mpr ⟨⟨q,k.property⟩,km⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Entire frontier of a compact raw intersection of finitely many
closed affine halfspaces is an exact finite closed segment book.
Only nonconstant active rows matter: identically-zero redundant
constraints must never be treated as true polygon sides. The result
also includes degenerate material windows and isolated vertices. -/
theorem every_compact_finite_closed_affine_halfspace_raw_polygon_has_exact_finite_whole_frontier_segment_book_from_its_nonconstant_active_rows
 {I:Type*}[Finite I](A:I→RawCoordinatePair→ᵃ[ℝ]ℝ):
 let K:Set RawCoordinatePair:={x|∀i,0≤A i x}
 IsCompact K→∃S:Finset (RawCoordinatePair×RawCoordinatePair),frontier K=stockRawSegmentBook S:=by
 classical
 dsimp only
 let K:Set RawCoordinatePair:={x|∀i,0≤A i x}
 intro compact
 have conv:Convex ℝ K:=by
   have e:K=⋂i,(A i) ⁻¹' Ici 0:=by ext x;simp [K]
   rw [e]
   exact convex_iInter fun i=>(convex_Ici 0).affine_preimage (A i)
 let J:={i:I//∃x y:RawCoordinatePair,A i x≠A i y}
 let D(j:J):Set RawCoordinatePair:=K∩{x|A j.val x=0}
 have frontierEq:frontier K=⋃j,D j:=by
   ext x;constructor
   · intro xm
     have cK:IsClosed K:=compact.isClosed
     have kin:x∈K:=cK.frontier_subset xm
     by_contra no
     have strict(j:J):0<A j.val x:=by
       apply lt_of_le_of_ne (kin j.val)
       intro eq
       exact no (mem_iUnion.mpr ⟨j,kin,eq.symm⟩)
     let W:Set RawCoordinatePair:=⋂j:J,(A j.val) ⁻¹' Ioi 0
     have wo:IsOpen W:=isOpen_iInter_of_finite fun j=>isOpen_Ioi.preimage (A j.val).continuous_of_finiteDimensional
     have wx:x∈W:=mem_iInter.mpr strict
     have wk:W⊆K:=by
       intro y ym i
       by_cases h:∃u v:RawCoordinatePair,A i u≠A i v
       · exact (show 0<A i y from mem_iInter.mp ym (⟨i,h⟩:J)).le
       · push_neg at h
         exact (h x y) ▸ kin i
     exact xm.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (wo.mem_nhds wx) wk))
   · intro h
     obtain ⟨j,⟨xm,eq⟩⟩:=mem_iUnion.mp h
     obtain ⟨p,q,ne⟩:=j.property
     let v:=p-q
     have a:(A j.val).linear v=A j.val p-A j.val q:=(A j.val).linearMap_vsub p q
     have an:(A j.val).linear v≠0:=by rw [a];exact sub_ne_zero.mpr ne
     let y:=x+((-1:ℝ)/(A j.val).linear v) • v
     have ey:A j.val y= -1:=by
       have b:(A j.val).linear (y-x)=A j.val y-A j.val x:=(A j.val).linearMap_vsub y x
       dsimp only [y] at b
       rw [add_sub_cancel_left,map_smul,smul_eq_mul,div_mul_cancel₀ _ an,eq,sub_zero] at b
       exact b.symm
     have off:openSegment ℝ x y⊆Kᶜ:=by
       intro z zm zK
       rw [openSegment_eq_image_lineMap] at zm
       obtain ⟨t,tm,rfl⟩:=zm
       have b:0≤A j.val (AffineMap.lineMap (k:=ℝ) x y t):=zK j.val
       rw [(A j.val).apply_lineMap,AffineMap.lineMap_apply_ring,eq,ey] at b
       linarith [tm.1]
     have cl:x∈closure Kᶜ:=closure_mono off (segment_subset_closure_openSegment (left_mem_segment ℝ x y))
     exact ⟨subset_closure xm,by rwa [closure_compl] at cl⟩
 let Z:={j:J//(D j).Nonempty}
 letI:Fintype Z:=Fintype.ofFinite Z
 have each(j:Z):∃a b:RawCoordinatePair,D j.val=segment ℝ a b:=by
   obtain ⟨_,_,_,clip⟩:=every_nonconstant_real_affine_raw_pair_level_has_exact_faithful_coordinate_and_compact_convex_clips_are_closed_segments (A j.val.val) j.val.property 0
   exact clip K compact conv j.property
 choose a b same using each
 let S:=Finset.univ.image (fun j:Z=>(a j,b j))
 refine ⟨S,?_⟩
 rw [frontierEq]
 ext x;constructor
 · intro h
   obtain ⟨j,jm⟩:=mem_iUnion.mp h
   let k:Z:=⟨j,⟨x,jm⟩⟩
   have m:x∈segment ℝ (a k) (b k):=same k ▸ jm
   exact mem_iUnion.mpr ⟨⟨(a k,b k),Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩,m⟩
 · intro h
   obtain ⟨u,um⟩:=mem_iUnion.mp h
   obtain ⟨j,_,e⟩:=Finset.mem_image.mp u.property
   rw [←e] at um
   exact mem_iUnion.mpr ⟨j.val,(same j).symm ▸ um⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Label-preserving simultaneous straight graph refinement for a
finite family of segment books in an arbitrary real normed vector
space. One common spatial graph refines projected polyhedral face
boundaries, including seams between different coordinate planes.
All individual books are recovered by their selected whole edges,
not merely the union. Every prescribed point appears as a named
global vertex. -/
theorem every_finite_labelled_family_of_segment_books_in_a_real_normed_space_has_one_exact_compatible_straight_graph_refinement_preserving_all_individual_book_incidences
 {E I:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][Finite I]
 (S:I→Finset (E×E))(W:Finset E)
 (prescribed:∀x∈W,∃i,x∈normedMaterialSegmentBook (S i)):
 ∃V:Finset E,W⊆V∧(∀v∈V,∃i,v∈normedMaterialSegmentBook (S i))∧
 ∃T:Finset (E×E),∃U:I→Finset (E×E),
  (∀i,U i⊆T∧normedMaterialSegmentBook (S i)=normedMaterialSegmentBook (U i))∧
  (∀u∈T,u.1∈V∧u.2∈V)∧
  (∀u∈T,u.1≠u.2→Disjoint (openSegment ℝ u.1 u.2) (V:Set E))∧
  ∀u∈T,∀v∈T,segment ℝ u.1 u.2=segment ℝ v.1 v.2∨
    segment ℝ u.1 u.2∩segment ℝ v.1 v.2⊆({u.1,u.2}:Set E)∩{v.1,v.2}:=by
 classical
 letI:Fintype I:=Fintype.ofFinite I
 let All:=Finset.univ.biUnion S
 have eq:normedMaterialSegmentBook All=⋃i,normedMaterialSegmentBook (S i):=by
   ext x;constructor
   · intro h
     obtain ⟨u,ux⟩:=mem_iUnion.mp h
     obtain ⟨i,_,um⟩:=Finset.mem_biUnion.mp u.property
     exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨u.val,um⟩,ux⟩⟩
   · intro h
     obtain ⟨i,im⟩:=mem_iUnion.mp h
     obtain ⟨u,ux⟩:=mem_iUnion.mp im
     exact mem_iUnion.mpr ⟨⟨u.val,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,u.property⟩⟩,ux⟩
 have wb:∀x∈W,x∈normedMaterialSegmentBook All:=by
   intro x xm
   rw [eq]
   exact mem_iUnion.mpr (prescribed x xm)
 obtain ⟨V,wv,vall,T,ends,full,eachSeg,avoid,inter⟩:=every_finite_real_normed_space_segment_book_has_an_exact_embedded_straight_graph_subdivision_with_only_common_endpoint_intersections All W wb
 let U(i:I):Finset (E×E):=T.filter (fun u=>segment ℝ u.1 u.2⊆normedMaterialSegmentBook (S i))
 refine ⟨V,wv,?_,T,U,?_,fun u um=>⟨(ends u um).1,(ends u um).2.1⟩,avoid,inter⟩
 · intro v vm
   have h:=vall v vm
   rw [eq] at h
   exact mem_iUnion.mp h
 · intro i
   refine ⟨Finset.filter_subset _ _,?_⟩
   ext x;constructor
   · intro h
     obtain ⟨u,ux⟩:=mem_iUnion.mp h
     have ua:u.val∈All:=Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,u.property⟩
     obtain ⟨r,rm,rx,sub⟩:=eachSeg u.val ua x ux
     have rbook:segment ℝ r.1 r.2⊆normedMaterialSegmentBook (S i):=fun z zm=>mem_iUnion.mpr ⟨u,sub zm⟩
     exact mem_iUnion.mpr ⟨⟨r,Finset.mem_filter.mpr ⟨rm,rbook⟩⟩,rx⟩
   · intro h
     obtain ⟨u,ux⟩:=mem_iUnion.mp h
     exact (Finset.mem_filter.mp u.property).2 ux
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- For a compact convex raw polygon with genuine nonempty interior,
the exact boundary segment graph needs no singleton edges. If a
boundary point were covered only by such an edge, every other
potential isolated vertex would lie in a finite set and the union
of the positive-length edges would be closed. This would give a
nontrivial clopen singleton of the actual connected whole frontier.
The ambient convex gauge homeomorphism transfers the true unit
sphere, not a purported graph cycle. -/
theorem every_finite_segment_book_cover_of_the_frontier_of_a_nonempty_interior_compact_convex_raw_polygon_can_discard_all_singleton_edges_exactly
 (K:Set RawCoordinatePair)(kc:IsCompact K)(kv:Convex ℝ K)
 (ci:(interior K).Nonempty)(S:Finset (RawCoordinatePair×RawCoordinatePair))
 (rim:frontier K=normedMaterialSegmentBook S):
 frontier K=normedMaterialSegmentBook (S.filter (fun u=>u.1≠u.2)):=by
 classical
 let T:=S.filter (fun u=>u.1≠u.2)
 let F:Set RawCoordinatePair:=normedMaterialSegmentBook T
 have fc:IsClosed F:=by
   apply IsCompact.isClosed
   apply isCompact_iUnion
   intro u
   rw [segment_eq_image_lineMap]
   have cm:Continuous (AffineMap.lineMap (k:=ℝ) u.val.1 u.val.2):=by
     change Continuous (fun t:ℝ=>t • (u.val.2-u.val.1)+u.val.1)
     fun_prop
   exact isCompact_Icc.image cm
 have sub:F⊆frontier K:=by
   intro x xm
   obtain ⟨u,ux⟩:=mem_iUnion.mp xm
   rw [rim]
   exact mem_iUnion.mpr ⟨⟨u.val,(Finset.mem_filter.mp u.property).1⟩,ux⟩
 let V:Finset RawCoordinatePair:=S.image Prod.fst
 have cover:frontier K⊆F∪(V:Set RawCoordinatePair):=by
   intro x xm
   rw [rim] at xm
   obtain ⟨u,ux⟩:=mem_iUnion.mp xm
   by_cases e:u.val.1=u.val.2
   · right
     rw [←e,segment_same] at ux
     exact Finset.mem_image.mpr ⟨u.val,u.property,(Set.mem_singleton_iff.mp ux).symm⟩
   · left
     exact mem_iUnion.mpr ⟨⟨u.val,Finset.mem_filter.mpr ⟨u.property,e⟩⟩,ux⟩
 obtain ⟨H,_,_,hr⟩:=exists_homeomorph_image_interior_closure_frontier_eq_unitBall kv ci kc.isBounded
 have front:H.symm '' sphere (0:RawCoordinatePair) 1=frontier K:=by
   rw [←hr,←image_comp]
   ext x;constructor
   · rintro ⟨p,pm,e⟩
     have pe:p=x:=by simpa only [Function.comp_apply,H.symm_apply_apply] using e
     exact pe ▸ pm
   · intro m
     exact ⟨x,m,H.symm_apply_apply x⟩
 have rank:1<Module.rank ℝ RawCoordinatePair:=by
   rw [←Module.finrank_eq_rank]
   norm_cast
   simp [RawCoordinatePair,Module.finrank_prod]
 have conn:IsPreconnected (frontier K):=by
   rw [←front]
   exact (isPreconnected_sphere rank (0:RawCoordinatePair) 1).image H.symm H.symm.continuous.continuousOn
 have notOne:∃a∈frontier K,∃b∈frontier K,a≠b:=by
   have a:((1,0):RawCoordinatePair)∈sphere (0:RawCoordinatePair) 1:=by simp [mem_sphere_zero_iff_norm,Prod.norm_def]
   have b:((-1,0):RawCoordinatePair)∈sphere (0:RawCoordinatePair) 1:=by simp [mem_sphere_zero_iff_norm,Prod.norm_def]
   refine ⟨H.symm (1,0),front ▸ mem_image_of_mem H.symm a,H.symm (-1,0),front ▸ mem_image_of_mem H.symm b,?_⟩
   intro e
   have h:=congrArg Prod.fst (H.symm.injective e)
   norm_num at h
 refine subset_antisymm ?_ sub
 intro x xm
 by_contra off
 let R:=frontier K
 let J:=F∪((V:Set RawCoordinatePair)\{x})
 have jc:IsClosed J:=fc.union ((show ((V:Set RawCoordinatePair)\{x}).Finite from V.finite_toSet.sdiff).isClosed)
 let X:=↥R
 let p:X:=⟨x,xm⟩
 have eq:({p}:Set X)ᶜ=Subtype.val ⁻¹' J:=by
   ext y;constructor
   · intro ym
     rcases cover y.property with f|v
     · exact Or.inl f
     · refine Or.inr ⟨v,?_⟩
       intro h
       exact ym (Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp h)))
   · intro ym z
     have e: y=p:=Set.mem_singleton_iff.mp z
     subst y
     rcases ym with h|h
     · exact off h
     · exact h.2 (Set.mem_singleton p.val)
 have op:IsOpen ({p}:Set X):=by
   rw [←isClosed_compl_iff,eq]
   exact jc.preimage continuous_subtype_val
 letI:PreconnectedSpace X:=isPreconnected_iff_preconnectedSpace.mp conn
 have all:({p}:Set X)=univ:=IsClopen.eq_univ ⟨isClosed_singleton,op⟩ ⟨p,Set.mem_singleton _⟩
 obtain ⟨a,am,b,bm,ne⟩:=notOne
 have ae:(⟨a,am⟩:X)=p:=Set.mem_singleton_iff.mp (by rw [all];trivial)
 have be:(⟨b,bm⟩:X)=p:=Set.mem_singleton_iff.mp (by rw [all];trivial)
 exact ne (congrArg Subtype.val (ae.trans be.symm))
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A common spatial boundary graph assigned to an actual full
dimensional raw face chamber keeps the exact whole frontier after
discarding singleton edges. Both original face projection and
insertion preserve every proper boundary edge and its labels; the
resulting raw edge book comes from the same spatial graph rather
than an independent subdivision. -/
theorem every_exact_spatial_boundary_segment_book_of_a_full_dimensional_compact_convex_raw_cube_face_cell_keeps_its_whole_raw_and_spatial_frontiers_after_removing_singleton_edges
 (i:Fin 3×Bool)(K:Set RawCoordinatePair)(kc:IsCompact K)(kv:Convex ℝ K)
 (ci:(interior K).Nonempty)(U:Finset (SpatialCoordinateTriple×SpatialCoordinateTriple))
 (rim:stockCubeFaceInsert i '' frontier K=normedMaterialSegmentBook U):
 let T:=U.filter (fun u=>u.1≠u.2)
 let S:=T.image (fun u=>(stockCubeFaceRead i u.1,stockCubeFaceRead i u.2))
 (frontier K=normedMaterialSegmentBook S)∧
 (stockCubeFaceInsert i '' frontier K=normedMaterialSegmentBook T)∧
 ∀u∈T,(stockCubeFaceRead i u.1≠stockCubeFaceRead i u.2)∧
  stockCubeFaceInsert i (stockCubeFaceRead i u.1)=u.1∧stockCubeFaceInsert i (stockCubeFaceRead i u.2)=u.2:=by
 classical
 dsimp only
 obtain ⟨read,face,inv,norm,iso⟩:=each_actual_unit_cube_face_has_exact_affine_raw_pair_coordinates_with_two_sided_inverse_and_true_max_norm_geometry
 let T:=U.filter (fun u=>u.1≠u.2)
 let A:SpatialCoordinateTriple→ᵃ[ℝ]RawCoordinatePair:=(stockCubeFaceRead i).toLinearMap.toAffineMap
 let S:=T.image (fun u=>(A u.1,A u.2))
 let Q:=U.image (fun u=>(A u.1,A u.2))
 have endpoint(u:SpatialCoordinateTriple×SpatialCoordinateTriple)(um:u∈U):
    stockCubeFaceInsert i (A u.1)=u.1∧stockCubeFaceInsert i (A u.2)=u.2:=by
   have p:u.1∈stockCubeFaceInsert i '' frontier K:=rim.symm ▸ mem_iUnion.mpr ⟨⟨u,um⟩,left_mem_segment ℝ u.1 u.2⟩
   have q:u.2∈stockCubeFaceInsert i '' frontier K:=rim.symm ▸ mem_iUnion.mpr ⟨⟨u,um⟩,right_mem_segment ℝ u.1 u.2⟩
   obtain ⟨x,_,e⟩:=p
   obtain ⟨y,_,f⟩:=q
   constructor
   · rw [←e]
     change stockCubeFaceInsert i (stockCubeFaceRead i (stockCubeFaceInsert i x))=stockCubeFaceInsert i x
     rw [read]
   · rw [←f]
     change stockCubeFaceInsert i (stockCubeFaceRead i (stockCubeFaceInsert i y))=stockCubeFaceInsert i y
     rw [read]
 have proper(u:SpatialCoordinateTriple×SpatialCoordinateTriple)(um:u∈U):u.1≠u.2↔A u.1≠A u.2:=by
   constructor
   · intro ne e
     exact ne ((endpoint u um).1.symm.trans ((congrArg (stockCubeFaceInsert i) e).trans (endpoint u um).2))
   · intro ne e;exact ne (congrArg A e)
 have allRaw:A '' (stockCubeFaceInsert i '' frontier K)=frontier K:=by
   rw [image_image]
   ext x;constructor
   · rintro ⟨y,ym,e⟩
     have h:A (stockCubeFaceInsert i y)=y:=read i y
     exact (h.symm.trans e) ▸ ym
   · intro xm
     exact ⟨x,xm,read i x⟩
 have book:frontier K=normedMaterialSegmentBook Q:=by
   rw [←allRaw,rim]
   exact every_actual_affine_map_takes_an_entire_finite_closed_segment_book_exactly_onto_its_finite_endpoint_image_book_including_degeneracies A U
 have sel:Q.filter (fun u=>u.1≠u.2)=S:=by
   ext u;constructor
   · intro m
     obtain ⟨q,qm,eq⟩:=Finset.mem_image.mp (Finset.mem_filter.mp m).1
     have qne:A q.1≠A q.2:=by
       change ((A q.1,A q.2):RawCoordinatePair×RawCoordinatePair).1≠((A q.1,A q.2):RawCoordinatePair×RawCoordinatePair).2
       rw [eq]
       exact (Finset.mem_filter.mp m).2
     exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨qm,(proper q qm).mpr qne⟩,eq⟩
   · intro m
     obtain ⟨q,qm,eq⟩:=Finset.mem_image.mp m
     have qU: q∈U:=(Finset.mem_filter.mp qm).1
     have qne:A q.1≠A q.2:=(proper q qU).mp (Finset.mem_filter.mp qm).2
     refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q,qU,eq⟩,?_⟩
     simpa only [←eq] using qne
 have raw:frontier K=normedMaterialSegmentBook S:=by
   have h:=every_finite_segment_book_cover_of_the_frontier_of_a_nonempty_interior_compact_convex_raw_polygon_can_discard_all_singleton_edges_exactly K kc kv ci Q book
   rw [sel] at h
   exact h
 have space:stockCubeFaceInsert i '' frontier K=normedMaterialSegmentBook T:=by
   rw [raw,every_actual_affine_map_takes_an_entire_finite_closed_segment_book_exactly_onto_its_finite_endpoint_image_book_including_degeneracies]
   have e:S.image (fun u=>(stockCubeFaceInsert i u.1,stockCubeFaceInsert i u.2))=T:=by
     dsimp only [S]
     rw [Finset.image_image]
     calc
       T.image (fun u=>(stockCubeFaceInsert i (A u.1),stockCubeFaceInsert i (A u.2)))=T.image id:=by
         apply Finset.image_congr
         intro u um
         have p:=endpoint u (Finset.mem_filter.mp um).1
         exact Prod.ext p.1 p.2
       _=T:=Finset.image_id
   rw [e]
 refine ⟨raw,space,?_⟩
 intro u um
 have uU: u∈U:=(Finset.mem_filter.mp um).1
 exact ⟨(proper u uU).mp (Finset.mem_filter.mp um).2,endpoint u uU⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
open scoped BigOperators
namespace GenuineControlledDiskTaming
noncomputable section

/-- An entire true boundary segment of a finite closed affine
halfspace region lies in at least one of its own nonconstant active
rows. This row vanishes at both endpoints, and it is strictly
positive at every interior center. Consequently each nondegenerate
base generates an actual affine basis triangle. -/
theorem every_nondegenerate_boundary_segment_of_a_compact_raw_polyhedral_cell_has_one_actual_active_affine_supporting_row_and_an_affine_basis_with_any_interior_center
 {I:Type*}[Finite I](A:I→RawCoordinatePair→ᵃ[ℝ]ℝ):
 let K:Set RawCoordinatePair:={x|∀i,0≤A i x}
 ∀c a b:RawCoordinatePair,c∈interior K→a≠b→segment ℝ a b⊆frontier K→
 ∃i:I,(∃x y,A i x≠A i y)∧A i a=0∧A i b=0∧0<A i c∧
  ∃B:AffineBasis (Fin 3) ℝ RawCoordinatePair,B 0=c∧B 1=a∧B 2=b:=by
 classical
 dsimp only
 let K:Set RawCoordinatePair:={x|∀i,0≤A i x}
 intro c a b ci ab edge
 have closed:IsClosed K:=by
   have e:K=⋂i,(A i) ⁻¹' Ici 0:=by ext x;simp [K]
   rw [e]
   exact isClosed_iInter fun i=>isClosed_Ici.preimage (A i).continuous_of_finiteDimensional
 have ca:a∈K:=closed.frontier_subset (edge (left_mem_segment ℝ a b))
 have cb:b∈K:=closed.frontier_subset (edge (right_mem_segment ℝ a b))
 let p:=AffineMap.lineMap (k:=ℝ) a b (1/2)
 have pf:p∈frontier K:=edge (by rw [segment_eq_image_lineMap];exact ⟨1/2,by norm_num,rfl⟩)
 have pk:p∈K:=closed.frontier_subset pf
 have active:∃i:I,(∃x y,A i x≠A i y)∧A i p=0:=by
   by_contra no
   let J:={i:I//∃x y,A i x≠A i y}
   have strict(j:J):0<A j.val p:=lt_of_le_of_ne (pk j.val) (fun h=>no ⟨j.val,j.property,h.symm⟩)
   let U:Set RawCoordinatePair:=⋂j:J,(A j.val) ⁻¹' Ioi 0
   have op:IsOpen U:=isOpen_iInter_of_finite fun j=>isOpen_Ioi.preimage (A j.val).continuous_of_finiteDimensional
   have up:p∈U:=mem_iInter.mpr strict
   have uk:U⊆K:=by
     intro z zm i
     by_cases h:∃x y,A i x≠A i y
     · exact (show 0<A i z from mem_iInter.mp zm (⟨i,h⟩:J)).le
     · push_neg at h
       exact h p z ▸ pk i
   exact pf.2 (interior_maximal uk op up)
 obtain ⟨i,nonconstant,atMid⟩:=active
 have ap:A i a=0:=by
   change A i (AffineMap.lineMap (k:=ℝ) a b (1/2))=0 at atMid
   rw [(A i).apply_lineMap,AffineMap.lineMap_apply_ring] at atMid
   linarith [ca i,cb i]
 have bp:A i b=0:=by
   change A i (AffineMap.lineMap (k:=ℝ) a b (1/2))=0 at atMid
   rw [(A i).apply_lineMap,AffineMap.lineMap_apply_ring] at atMid
   linarith [ca i,cb i]
 have cp:0<A i c:=by
   have cn:0≤A i c:=(interior_subset ci) i
   by_contra no
   have cz:A i c=0:=le_antisymm (le_of_not_gt no) cn
   obtain ⟨x,y,ne⟩:=nonconstant
   let v:=x-y
   have vv:(A i).linear v=A i x-A i y:=(A i).linearMap_vsub x y
   have vn:(A i).linear v≠0:=by rw [vv];exact sub_ne_zero.mpr ne
   let q:=c+((-1:ℝ)/(A i).linear v) • v
   have qn:A i q= -1:=by
     have e:(A i).linear (q-c)=A i q-A i c:=(A i).linearMap_vsub q c
     dsimp only [q] at e
     rw [add_sub_cancel_left,map_smul,smul_eq_mul,div_mul_cancel₀ _ vn,cz,sub_zero] at e
     exact e.symm
   obtain ⟨ε,ep,eb⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ci)
   let t:=min (1/2:ℝ) (ε/(2*(‖q-c‖+1)))
   have tp:0<t:=lt_min (by norm_num) (div_pos ep (mul_pos (by norm_num) (by positivity)))
   let z:=AffineMap.lineMap (k:=ℝ) c q t
   have zd:dist z c=t*‖q-c‖:=by
     change dist (AffineMap.lineMap (k:=ℝ) c q t) c=_
     rw [dist_eq_norm,AffineMap.lineMap_apply_module',add_sub_cancel_right,norm_smul,Real.norm_of_nonneg tp.le]
   have zb:z∈ball c ε:=by
     rw [mem_ball,zd]
     have upper:t≤ε/(2*(‖q-c‖+1)):=min_le_right _ _
     apply (mul_le_mul_of_nonneg_right upper (norm_nonneg _)).trans_lt
     rw [div_mul_eq_mul_div]
     exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg (q-c)])
   have za:0≤A i z:=(eb zb) i
   change 0≤A i (AffineMap.lineMap (k:=ℝ) c q t) at za
   rw [(A i).apply_lineMap,AffineMap.lineMap_apply_ring,cz,qn,mul_zero,zero_add] at za
   linarith
 let V:Fin 3→RawCoordinatePair:=![c,a,b]
 have independent:AffineIndependent ℝ V:=by
   rw [affineIndependent_iff_of_fintype]
   intro w sw hv
   rw [Finset.weightedVSub_eq_linear_combination _ sw] at hv
   have zero:w 0+w 1+w 2=0:=by simpa only [Fin.sum_univ_three] using sw
   have pair:w 0 • c+w 1 • a+w 2 • b=0:=by simpa [V,Fin.sum_univ_three] using hv
   have linear:∀x:RawCoordinatePair,(A i).linear x=A i x-A i 0:=by
     intro x
     have e:(A i).linear (x-0)=A i x-A i 0:=(A i).linearMap_vsub x 0
     simpa only [sub_zero] using e
   have he:=congrArg (A i).linear pair
   rw [map_add,map_add,map_smul,map_smul,map_smul,map_zero,linear,linear,linear,ap,bp,smul_eq_mul,smul_eq_mul,smul_eq_mul] at he
   have cz:w 0=0:=by
     have e:w 0*A i c=0:=by nlinarith [congrArg (fun z:ℝ=>z*A i 0) zero]
     exact (mul_eq_zero.mp e).resolve_right cp.ne'
   have w2:w 2= -w 1:=by linarith
   have eq:w 1 • (a-b)=0:=by
     rw [cz,zero_smul,zero_add,w2,neg_smul] at pair
     rwa [smul_sub,sub_eq_add_neg]
   have w1:w 1=0:=(smul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr ab)
   change ∀j,w j=0
   intro j
   fin_cases j <;>simp [cz,w1,w2]
 have top:affineSpan ℝ (range V)=⊤:=(independent.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp [RawCoordinatePair,Module.finrank_prod])
 let B:AffineBasis (Fin 3) ℝ RawCoordinatePair:=⟨V,independent,top⟩
 exact ⟨i,nonconstant,ap,bp,cp,B,rfl,rfl,rfl⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Distinct actual strict square chambers are the full interiors
of their own closed convex weak-sign chambers. The same convex
extrapolation witnesses every excluded active boundary row. Hence
two different selected chambers can share only actual boundary
points, which is the prerequisite for a common conforming fan. -/
theorem every_nonempty_strict_raw_square_chamber_is_exactly_the_interior_of_its_weak_closure
 {S:Finset (RawCoordinatePair×ℝ)}(w:↥S→Bool)
 (ne:(stockRawOpenSquareChamber w).Nonempty):
 interior (stockRawClosedSquareChamber w)=stockRawOpenSquareChamber w:=by
 classical
 let U:=stockRawOpenSquareChamber w
 let D:=stockRawClosedSquareChamber w
 have op:IsOpen U:=isOpen_ball.inter (isOpen_iInter_of_finite fun v=>isOpen_Ioi.preimage (stockRawLineSignedRead w v).continuous_of_finiteDimensional)
 have eq:closure U=D:=every_nonempty_strict_raw_square_line_arrangement_chamber_has_exact_closed_weak_affine_halfspace_closure w ne
 refine subset_antisymm ?_ (interior_maximal (show U⊆D from eq ▸ subset_closure) op)
 intro x xm
 have xb:x∈ball (0:RawCoordinatePair) 1:=by
   have h:=interior_mono (show D⊆closedBall (0:RawCoordinatePair) 1 from inter_subset_left) xm
   rwa [interior_closedBall'] at h
 refine ⟨xb,mem_iInter.mpr fun v=>?_⟩
 change 0<stockRawLineSignedRead w v x
 let A:=stockRawLineSignedRead w v
 have ax:0≤A x:=mem_iInter.mp (interior_subset xm).2 v
 by_contra no
 have zero:A x=0:=le_antisymm (le_of_not_gt no) ax
 obtain ⟨y,ym⟩:=ne
 have ay:0<A y:=mem_iInter.mp ym.2 v
 have openx:D∈𝓝 x:=mem_interior_iff_mem_nhds.mp xm
 obtain ⟨ε,ep,eb⟩:=Metric.mem_nhds_iff.mp openx
 let t:ℝ:=ε/(2*(‖x-y‖+1))
 have tp:0<t:=div_pos ep (mul_pos (by norm_num) (by positivity))
 let z:=AffineMap.lineMap (k:=ℝ) x y (-t)
 have zd:dist z x=t*‖x-y‖:=by
   change dist (AffineMap.lineMap (k:=ℝ) x y (-t)) x=_
   rw [dist_eq_norm,AffineMap.lineMap_apply_module',add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos tp,norm_sub_rev]
 have zb:z∈ball x ε:=by
   rw [mem_ball,zd]
   dsimp only [t]
   have den:0<2*(‖x-y‖+1):=by positivity
   rw [div_mul_eq_mul_div]
   exact (div_lt_iff₀ den).mpr (by nlinarith [norm_nonneg (x-y)])
 have za:0≤A z:=mem_iInter.mp (eb zb).2 v
 have wrong:A z=(-t)*A y:=by
   change A (AffineMap.lineMap (k:=ℝ) x y (-t))=_
   rw [A.apply_lineMap,AffineMap.lineMap_apply_ring,zero,mul_zero,zero_add]
 rw [wrong] at za
 exact (not_le_of_gt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr tp) ay)) za

theorem distinct_nonempty_strict_raw_square_chambers_have_exactly_common_frontier_intersections
 {S:Finset (RawCoordinatePair×ℝ)}{w v:↥S→Bool}(ne:w≠v)
 (wn:(stockRawOpenSquareChamber w).Nonempty)(vn:(stockRawOpenSquareChamber v).Nonempty):
 stockRawClosedSquareChamber w∩stockRawClosedSquareChamber v=
 frontier (stockRawClosedSquareChamber w)∩frontier (stockRawClosedSquareChamber v):=by
 classical
 let D:=stockRawClosedSquareChamber w
 let E:=stockRawClosedSquareChamber v
 have dc:IsClosed D:=by
   change IsClosed (stockRawClosedSquareChamber w)
   rw [←every_nonempty_strict_raw_square_line_arrangement_chamber_has_exact_closed_weak_affine_halfspace_closure w wn]
   exact isClosed_closure
 have ec:IsClosed E:=by
   change IsClosed (stockRawClosedSquareChamber v)
   rw [←every_nonempty_strict_raw_square_line_arrangement_chamber_has_exact_closed_weak_affine_halfspace_closure v vn]
   exact isClosed_closure
 have differ:∃j,w j≠v j:=by
   by_contra no
   push_neg at no
   exact ne (funext no)
 obtain ⟨j,jne⟩:=differ
 have opposites(x:RawCoordinatePair):stockRawLineSignedRead w j x=-(stockRawLineSignedRead v j x):=by
   cases hw:w j <;> cases hv:v j <;>simp [hw,hv,stockRawLineSignedRead] at jne ⊢
 have wd:Disjoint (stockRawOpenSquareChamber w) E:=by
   apply Set.disjoint_left.mpr
   intro x xm ym
   have a:0<stockRawLineSignedRead w j x:=mem_iInter.mp xm.2 j
   have b:0≤ stockRawLineSignedRead v j x:=mem_iInter.mp ym.2 j
   rw [opposites] at a
   linarith
 have vd:Disjoint (stockRawOpenSquareChamber v) D:=by
   apply Set.disjoint_left.mpr
   intro x xm ym
   have a:0<stockRawLineSignedRead v j x:=mem_iInter.mp xm.2 j
   have b:0≤ stockRawLineSignedRead w j x:=mem_iInter.mp ym.2 j
   rw [opposites] at b
   linarith
 have wu:interior D=stockRawOpenSquareChamber w:=every_nonempty_strict_raw_square_chamber_is_exactly_the_interior_of_its_weak_closure w wn
 have vu:interior E=stockRawOpenSquareChamber v:=every_nonempty_strict_raw_square_chamber_is_exactly_the_interior_of_its_weak_closure v vn
 refine subset_antisymm ?_ (inter_subset_inter dc.frontier_subset ec.frontier_subset)
 rintro x ⟨xm,ym⟩
 refine ⟨⟨subset_closure xm,?_⟩,⟨subset_closure ym,?_⟩⟩
 · intro h
   rw [wu] at h
   exact Set.disjoint_left.mp wd h ym
 · intro h
   rw [vu] at h
   exact Set.disjoint_left.mp vd h xm
end
end GenuineControlledDiskTaming
end


end

/- Source component Dec30CenteredCubeNarrowExactJoinedPage04V1; verified SHA256 2a540463cc162a72936f27907afe194f53d463205a5fb9409f523b247a2f3f28. -/
section
section
open Set Metric Topology 
open scoped Pointwise Topology
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact triangular fan of any compact convex raw polygon with its
actual frontier segment book. The convex gauge supplies every true
boundary ray with its original positive parameter. A spoke-preserving
center relocation is then exactly affine on each such fan triangle
whenever the three vertex interpolants are supplied. This is the
finite-affine enhancement of the earlier qualitative ear-spoke moves. -/
theorem every_compact_convex_raw_polygon_with_exact_frontier_segment_book_has_exact_finite_triangle_fan_and_every_compatible_spoke_map_is_affine_on_it
 {V:Type*}[AddCommGroup V][Module ℝ V]
 (K:Set RawCoordinatePair)(kc:IsCompact K)(kv:Convex ℝ K)
 (c:RawCoordinatePair)(ci:c∈interior K)(S:Finset (RawCoordinatePair×RawCoordinatePair))(sn:S.Nonempty)
 (rim:frontier K=stockRawSegmentBook S)
 (f:RawCoordinatePair→V)(d:V)
 (spoke:∀q∈frontier K,∀t∈Icc (0:ℝ) 1,f (AffineMap.lineMap (k:=ℝ) c q t)=AffineMap.lineMap (k:=ℝ) d (f q) t)
 (A:↥S→RawCoordinatePair→ᵃ[ℝ]V)
 (vertex:∀u,A u c=d∧A u u.val.1=f u.val.1∧A u u.val.2=f u.val.2)
 (edge:∀u,∀q∈segment ℝ u.val.1 u.val.2,A u q=f q):
 let P:↥S→Set RawCoordinatePair:=fun u=>convexHull ℝ ({c,u.val.1,u.val.2}:Set RawCoordinatePair)
 K=⋃u,P u∧(∀u,IsCompact (P u)∧Convex ℝ (P u))∧
 ∀u x,x∈P u→f x=A u x:=by
 classical
 dsimp only
 let D:=(-c) +ᵥ K
 have cv:Convex ℝ D:=kv.vadd _
 have near:D∈𝓝 (0:RawCoordinatePair):=by
   rw [←mem_interior_iff_mem_nhds];dsimp [D];rw [interior_vadd];simpa [mem_vadd_set_iff_neg_vadd_mem,vadd_eq_add] using ci
 have bd:Bornology.IsVonNBounded ℝ D:=by dsimp [D];simpa using (NormedSpace.isVonNBounded_of_isBounded ℝ kc.isBounded)
 have gaugeFront(x:RawCoordinatePair):gauge D (x-c)=1↔x∈frontier K:=by
   rw [gauge_eq_one_iff_mem_frontier cv near]
   have e:D=(Homeomorph.addLeft (-c)) '' K:=rfl
   rw [e,←Homeomorph.image_frontier]
   change x-c∈(-c)+ᵥ frontier K↔_
   rw [mem_vadd_set_iff_neg_vadd_mem]
   simp [vadd_eq_add,add_comm]
 have gaugeMem(x:RawCoordinatePair)(xm:x∈K):gauge D (x-c)≤1:=by
   apply (gauge_le_one_iff_mem_closure cv near).mpr
   apply subset_closure
   dsimp only [D]
   rw [mem_vadd_set_iff_neg_vadd_mem]
   simpa [vadd_eq_add,add_comm] using xm
 have ray(x:RawCoordinatePair)(xm:x∈K):∃q∈frontier K,x∈segment ℝ c q:=by
   by_cases e:x=c
   · obtain ⟨u,um⟩:=sn
     have q:u.1∈frontier K:=rim.symm ▸ (mem_iUnion.mpr ⟨⟨u,um⟩,left_mem_segment ℝ u.1 u.2⟩)
     exact ⟨u.1,q,e.symm ▸ left_mem_segment ℝ c u.1⟩
   · let r:=gauge D (x-c)
     have rp:0<r:=(gauge_pos (absorbent_nhds_zero near) bd).mpr (sub_ne_zero.mpr e)
     have r1:r≤1:=gaugeMem x xm
     let q:=c+r⁻¹ • (x-c)
     have front:q∈frontier K:=(gaugeFront q).mp (by dsimp only [q];rw [add_sub_cancel_left,gauge_smul_of_nonneg (inv_nonneg.mpr rp.le),smul_eq_mul,inv_mul_cancel₀ rp.ne'])
     refine ⟨q,front,?_⟩
     rw [segment_eq_image_lineMap]
     refine ⟨r,⟨rp.le,r1⟩,?_⟩
     rw [AffineMap.lineMap_apply_module']
     dsimp only [q]
     rw [add_sub_cancel_left,smul_smul,mul_inv_cancel₀ rp.ne',one_smul,sub_add_cancel]
 let P(u:↥S):Set RawCoordinatePair:=convexHull ℝ ({c,u.val.1,u.val.2}:Set RawCoordinatePair)
 have fan(u:↥S):P u=⋃q∈segment ℝ u.val.1 u.val.2,segment ℝ c q:=by
   change convexHull ℝ (insert c ({u.val.1,u.val.2}:Set RawCoordinatePair))=_
   rw [convexHull_insert (insert_nonempty _ _),convexHull_pair,convexJoin_singleton_left]
 have covers:K=⋃u,P u:=by
   ext x;constructor
   · intro xm
     obtain ⟨q,qm,xx⟩:=ray x xm
     rw [rim] at qm
     obtain ⟨u,um⟩:=mem_iUnion.mp qm
     refine mem_iUnion.mpr ⟨u,?_⟩
     rw [fan]
     exact mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨um,xx⟩⟩
   · intro xm
     obtain ⟨u,um⟩:=mem_iUnion.mp xm
     rw [fan] at um
     obtain ⟨q,qm⟩:=mem_iUnion.mp um
     obtain ⟨qseg,xx⟩:=mem_iUnion.mp qm
     have qf:q∈frontier K:=rim.symm ▸ (mem_iUnion.mpr ⟨u,qseg⟩)
     exact kv.segment_subset (interior_subset ci) (kc.isClosed.frontier_subset qf) xx
 refine ⟨covers,?_,?_⟩
 · intro u;exact ⟨(show ({c,u.val.1,u.val.2}:Set RawCoordinatePair).Finite from by simp).isCompact_convexHull ℝ,convex_convexHull ℝ _⟩
 · intro u x xm
   change x∈P u at xm
   rw [fan] at xm
   obtain ⟨q,qm⟩:=mem_iUnion.mp xm
   obtain ⟨qseg,xx⟩:=mem_iUnion.mp qm
   have qf:q∈frontier K:=rim.symm ▸ (mem_iUnion.mpr ⟨u,qseg⟩)
   rw [segment_eq_image_lineMap] at xx
   obtain ⟨t,tm,rfl⟩:=xx
   rw [spoke q qf t tm,(A u).apply_lineMap,(vertex u).1,edge u q qseg]
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Each selected full-dimensional actual cube face chamber is
triangulated by a single center fan over its OWN selected proper
edges of the common spatial graph. Actual raw affine bases are
provided on every nondegenerate triangle, with all original
physical edge endpoints exactly retained. This is a genuine
whole labeled face cover, before the global common-face check. -/
theorem every_selected_full_dimensional_cube_face_chamber_with_its_common_spatial_boundary_graph_has_a_whole_nondegenerate_raw_affine_basis_triangle_fan_cover_synchronized_to_true_spatial_edges
 (D:Set (sphere (0:SpatialCoordinateTriple) 1))
 (S:(Fin 3×Bool)→Finset (RawCoordinatePair×ℝ)):
 let C:=stockSelectedCubeChamberIndex D S
 ∀U:C→Finset (SpatialCoordinateTriple×SpatialCoordinateTriple),
 (∀k:C,stockCubeFaceInsert k.val.1 '' frontier (stockRawClosedSquareChamber k.val.2)=normedMaterialSegmentBook (U k))→
 ∃center:C→RawCoordinatePair,∃E:C→Finset (SpatialCoordinateTriple×SpatialCoordinateTriple),
 ∃B:∀k:C,↥(E k)→AffineBasis (Fin 3) ℝ RawCoordinatePair,
  (∀k:C,center k∈interior (stockRawClosedSquareChamber k.val.2)∧E k⊆U k)∧
  (∀k:C,∀u:↥(E k),u.val.1≠u.val.2∧
    B k u 0=center k∧B k u 1=stockCubeFaceRead k.val.1 u.val.1∧B k u 2=stockCubeFaceRead k.val.1 u.val.2∧
    stockCubeFaceInsert k.val.1 (B k u 1)=u.val.1∧stockCubeFaceInsert k.val.1 (B k u 2)=u.val.2∧
    segment ℝ (B k u 1) (B k u 2)⊆frontier (stockRawClosedSquareChamber k.val.2))∧
  ∀k:C,stockCubeFaceInsert k.val.1 '' stockRawClosedSquareChamber k.val.2=
    ⋃u:↥(E k),convexHull ℝ (range (fun j:Fin 3=>stockCubeFaceInsert k.val.1 (B k u j))):=by
 classical
 dsimp only
 let C:=stockSelectedCubeChamberIndex D S
 intro U rim
 let K(k:C):Set RawCoordinatePair:=stockRawClosedSquareChamber k.val.2
 have nonempty(k:C):(stockRawOpenSquareChamber k.val.2).Nonempty:=by
   obtain ⟨z,⟨x,xm,eq⟩,_⟩:=k.property
   exact ⟨x,xm⟩
 choose center centerOpen using nonempty
 have ci(k:C):center k∈interior (K k):=by
   change center k∈interior (stockRawClosedSquareChamber k.val.2)
   rw [every_nonempty_strict_raw_square_chamber_is_exactly_the_interior_of_its_weak_closure k.val.2 ⟨center k,centerOpen k⟩]
   exact centerOpen k
 have kc(k:C):IsCompact (K k):=isCompact_closedBall _ _ |>.inter_right
    (isClosed_iInter fun v=>isClosed_Ici.preimage (stockRawLineSignedRead k.val.2 v).continuous_of_finiteDimensional)
 have kv(k:C):Convex ℝ (K k):=(convex_closedBall 0 1).inter
    (convex_iInter fun v=>(convex_Ici 0).affine_preimage (stockRawLineSignedRead k.val.2 v))
 let E(k:C):Finset (SpatialCoordinateTriple×SpatialCoordinateTriple):=(U k).filter (fun u=>u.1≠u.2)
 let R(k:C):Finset (RawCoordinatePair×RawCoordinatePair):=(E k).image (fun u=>(stockCubeFaceRead k.val.1 u.1,stockCubeFaceRead k.val.1 u.2))
 have proper(k:C):
    frontier (K k)=normedMaterialSegmentBook (R k)∧
    stockCubeFaceInsert k.val.1 '' frontier (K k)=normedMaterialSegmentBook (E k)∧
    ∀u∈E k,stockCubeFaceRead k.val.1 u.1≠stockCubeFaceRead k.val.1 u.2∧
       stockCubeFaceInsert k.val.1 (stockCubeFaceRead k.val.1 u.1)=u.1∧stockCubeFaceInsert k.val.1 (stockCubeFaceRead k.val.1 u.2)=u.2:=
    every_exact_spatial_boundary_segment_book_of_a_full_dimensional_compact_convex_raw_cube_face_cell_keeps_its_whole_raw_and_spatial_frontiers_after_removing_singleton_edges k.val.1 (K k) (kc k) (kv k) ⟨center k,ci k⟩ (U k) (rim k)
 let a(k:C)(u:↥(E k)):=stockCubeFaceRead k.val.1 u.val.1
 let b(k:C)(u:↥(E k)):=stockCubeFaceRead k.val.1 u.val.2
 have edge(k:C)(u:↥(E k)):segment ℝ (a k u) (b k u)⊆frontier (K k):=by
   intro x xm
   rw [(proper k).1]
   exact mem_iUnion.mpr ⟨⟨(a k u,b k u),Finset.mem_image.mpr ⟨u.val,u.property,rfl⟩⟩,xm⟩
 let A(k:C):(Fin 4⊕↥(S k.val.1))→RawCoordinatePair→ᵃ[ℝ]ℝ:=Sum.elim stockRawSquareFaceBound (stockRawLineSignedRead k.val.2)
 have rows(k:C):K k={x|∀j,0≤A k j x}:=by
   ext x;constructor
   · intro m j
     rcases j with u|v
     · exact (actual_closed_raw_square_is_exactly_its_four_affine_side_bounds x).mp m.1 u
     · exact mem_iInter.mp m.2 v
   · intro m
     exact ⟨(actual_closed_raw_square_is_exactly_its_four_affine_side_bounds x).mpr (fun u=>m (.inl u)),mem_iInter.mpr fun v=>m (.inr v)⟩
 have basis(k:C)(u:↥(E k)):∃B:AffineBasis (Fin 3) ℝ RawCoordinatePair,
      B 0=center k∧B 1=a k u∧B 2=b k u:=by
   have h:=every_nondegenerate_boundary_segment_of_a_compact_raw_polyhedral_cell_has_one_actual_active_affine_supporting_row_and_an_affine_basis_with_any_interior_center (A k) (center k) (a k u) (b k u) (rows k ▸ ci k) ((proper k).2.2 u.val u.property).1 (rows k ▸ edge k u)
   obtain ⟨j,_,_,_,_,B,h⟩:=h
   exact ⟨B,h⟩
 choose B bb using basis
 refine ⟨center,E,B,fun k=>⟨ci k,Finset.filter_subset _ _⟩,?_,?_⟩
 · intro k u
   have p:=(proper k).2.2 u.val u.property
   have q:=bb k u
   refine ⟨(Finset.mem_filter.mp u.property).2,q.1,q.2.1,q.2.2,?_,?_,?_⟩
   · rw [q.2.1];exact p.2.1
   · rw [q.2.2];exact p.2.2
   · rw [q.2.1,q.2.2];exact edge k u
 · intro k
   have rn:(R k).Nonempty:=by
     obtain ⟨H,_,_,hr⟩:=exists_homeomorph_image_interior_closure_frontier_eq_unitBall (kv k) ⟨center k,ci k⟩ (kc k).isBounded
     have oneS:((1,0):RawCoordinatePair)∈sphere (0:RawCoordinatePair) 1:=by simp [Prod.norm_def]
     have h:((1,0):RawCoordinatePair)∈H '' frontier (K k):=hr.symm ▸ oneS
     obtain ⟨x,xm,_⟩:=h
     rw [(proper k).1] at xm
     obtain ⟨u,_⟩:=mem_iUnion.mp xm
     exact ⟨u.val,u.property⟩
   have fan:K k=⋃r:↥(R k),convexHull ℝ ({center k,r.val.1,r.val.2}:Set RawCoordinatePair):=
     (every_compact_convex_raw_polygon_with_exact_frontier_segment_book_has_exact_finite_triangle_fan_and_every_compatible_spoke_map_is_affine_on_it
        (V:=ℝ) (K k) (kc k) (kv k) (center k) (ci k) (R k) rn (proper k).1 (fun _=>0) 0
        (by intros;simp [AffineMap.lineMap_apply_ring]) (fun _=>AffineMap.const ℝ RawCoordinatePair 0)
        (by intro;simp) (by intros;rfl)).1
   let F:=stockCubeFaceInsert k.val.1
   have geom(u:↥(E k)):F '' convexHull ℝ ({center k,a k u,b k u}:Set RawCoordinatePair)=
      convexHull ℝ (range (fun j:Fin 3=>F (B k u j))):=by
     have bv:range (B k u)={center k,a k u,b k u}:=by
       ext x;constructor
       · rintro ⟨j,rfl⟩
         fin_cases j <;>simp [bb k u]
       · simp only [mem_insert_iff,mem_singleton_iff]
         rintro (r|r|r)
         · exact ⟨0,(bb k u).1.trans r.symm⟩
         · exact ⟨1,(bb k u).2.1.trans r.symm⟩
         · exact ⟨2,(bb k u).2.2.trans r.symm⟩
     rw [F.image_convexHull,←bv,←range_comp']
   change F '' K k=⋃u:↥(E k),convexHull ℝ (range (fun j:Fin 3=>F (B k u j)))
   ext z;constructor
   · rintro ⟨x,xm,rfl⟩
     rw [fan] at xm
     obtain ⟨r,rm⟩:=mem_iUnion.mp xm
     obtain ⟨u,um,eq⟩:=Finset.mem_image.mp r.property
     let t:↥(E k):=⟨u,um⟩
     have mem:x∈convexHull ℝ ({center k,a k t,b k t}:Set RawCoordinatePair):=by
       change x∈convexHull ℝ ({center k,((a k t,b k t):RawCoordinatePair×RawCoordinatePair).1,((a k t,b k t):RawCoordinatePair×RawCoordinatePair).2}:Set RawCoordinatePair)
       rw [show (a k t,b k t)=r.val from eq]
       exact rm
     exact mem_iUnion.mpr ⟨t,geom t ▸ mem_image_of_mem F mem⟩
   · intro m
     obtain ⟨u,um⟩:=mem_iUnion.mp m
     rw [←geom u] at um
     obtain ⟨x,xm,rfl⟩:=um
     refine ⟨x,?_ ,rfl⟩
     rw [fan]
     exact mem_iUnion.mpr ⟨⟨(a k u,b k u),Finset.mem_image.mpr ⟨u.val,u.property,rfl⟩⟩,xm⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- All boundary segments of the selected closed raw chambers of
all six actual cube faces admit a single exact compatible spatial
straight graph; individual face frontier labels are retained across
cube edges. This construction keeps actual embedded 3D straight
segments, not independently refined planar books. -/
theorem every_selected_family_of_strict_cube_face_chambers_has_one_exact_compatible_spatial_frontier_graph_preserving_all_individual_raw_face_boundary_labels
 (D:Set (sphere (0:SpatialCoordinateTriple) 1))
 (S:(Fin 3×Bool)→Finset (RawCoordinatePair×ℝ)):
 let I:=stockSelectedCubeChamberIndex D S
 let R(k:I):Set SpatialCoordinateTriple:=stockCubeFaceInsert k.val.1 '' frontier (stockRawClosedSquareChamber k.val.2)
 ∃V:Finset SpatialCoordinateTriple,∃T:Finset (SpatialCoordinateTriple×SpatialCoordinateTriple),
 ∃U:I→Finset (SpatialCoordinateTriple×SpatialCoordinateTriple),
  (∀k:I,U k⊆T∧R k=normedMaterialSegmentBook (U k))∧
  (∀u∈T,u.1∈V∧u.2∈V)∧
  (∀u∈T,u.1≠u.2→Disjoint (openSegment ℝ u.1 u.2) (V:Set SpatialCoordinateTriple))∧
  ∀u∈T,∀v∈T,segment ℝ u.1 u.2=segment ℝ v.1 v.2∨
    segment ℝ u.1 u.2∩segment ℝ v.1 v.2⊆({u.1,u.2}:Set SpatialCoordinateTriple)∩{v.1,v.2}:=by
 classical
 dsimp only
 let I:=stockSelectedCubeChamberIndex D S
 letI : Finite I:=by dsimp [I,stockSelectedCubeChamberIndex];infer_instance
 let R(k:I):Set SpatialCoordinateTriple:=stockCubeFaceInsert k.val.1 '' frontier (stockRawClosedSquareChamber k.val.2)
 have each(k:I):∃U:Finset (SpatialCoordinateTriple×SpatialCoordinateTriple),R k=normedMaterialSegmentBook U:=by
   let K:=stockRawClosedSquareChamber k.val.2
   have cmp:IsCompact K:=isCompact_closedBall _ _ |>.inter_right
     (isClosed_iInter fun v=>isClosed_Ici.preimage (stockRawLineSignedRead k.val.2 v).continuous_of_finiteDimensional)
   let B:(Fin 4⊕↥(S k.val.1))→RawCoordinatePair→ᵃ[ℝ]ℝ:=Sum.elim stockRawSquareFaceBound (stockRawLineSignedRead k.val.2)
   have eq:K={x|∀j,0≤B j x}:=by
     ext x;constructor
     · intro m j
       rcases j with u|v
       · exact (actual_closed_raw_square_is_exactly_its_four_affine_side_bounds x).mp m.1 u
       · exact mem_iInter.mp m.2 v
     · intro m
       exact ⟨(actual_closed_raw_square_is_exactly_its_four_affine_side_bounds x).mpr (fun u=>m (.inl u)),mem_iInter.mpr fun v=>m (.inr v)⟩
   obtain ⟨Q,qe⟩:=every_compact_finite_closed_affine_halfspace_raw_polygon_has_exact_finite_whole_frontier_segment_book_from_its_nonconstant_active_rows B (eq ▸ cmp)
   change frontier {x|∀j,0≤B j x}=normedMaterialSegmentBook Q at qe
   rw [←eq] at qe
   refine ⟨Q.image (fun u=>(stockCubeFaceInsert k.val.1 u.1,stockCubeFaceInsert k.val.1 u.2)),?_⟩
   change stockCubeFaceInsert k.val.1 '' frontier K=_
   rw [qe]
   exact every_actual_affine_map_takes_an_entire_finite_closed_segment_book_exactly_onto_its_finite_endpoint_image_book_including_degeneracies (stockCubeFaceInsert k.val.1) Q
 choose Q qe using each
 obtain ⟨V,_,_,T,U,keep,ends,avoid,inter⟩:=
   every_finite_labelled_family_of_segment_books_in_a_real_normed_space_has_one_exact_compatible_straight_graph_refinement_preserving_all_individual_book_incidences Q (∅:Finset SpatialCoordinateTriple) (by simp)
 refine ⟨V,T,U,?_,ends,avoid,inter⟩
 intro k
 exact ⟨(keep k).1,(qe k).trans (keep k).2⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A strict point of a true cube face has every *other* signed
supporting coordinate strictly less than one. Opposite faces and
physical seam-adjacent faces are both included. -/
theorem every_strict_raw_coordinate_of_one_actual_cube_face_has_all_other_signed_face_readings_strictly_less_than_one
 (i j:Fin 3×Bool)(ne:i≠j)(x:RawCoordinatePair)(xm:x∈ball (0:RawCoordinatePair) 1):
 stockTripleSignedCoordinateReading j (stockCubeFaceInsert i x)<1:=by
 have xn:‖x‖<1:=by simpa only [mem_ball,dist_zero_right] using xm
 rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff,abs_lt,abs_lt] at xn
 rcases xn with ⟨⟨a,b⟩,⟨c,d⟩⟩
 rcases i with ⟨i,s⟩
 rcases j with ⟨j,t⟩
 fin_cases i <;>fin_cases j <;>cases s <;>cases t <;>
   simp [stockCubeFaceInsert,stockTripleSignedCoordinateReading,stockTripleCoordinateReading] at ne ⊢ <;>linarith

/-- Across one common six-face raw line arrangement, the relative
strict interior of any selected nonempty chamber is disjoint from
the entire closed image of every different selected nonempty
chamber. This exact owner-incidence fact will give conforming fan
proper-face intersections even across actual cube seams. -/
theorem distinct_actual_cube_face_chambers_have_strict_spatial_interiors_disjoint_from_every_other_entire_closed_chamber_including_across_physical_cube_edges
 (S:(Fin 3×Bool)→Finset (RawCoordinatePair×ℝ))
 (i j:Fin 3×Bool)(w:↥(S i)→Bool)(v:↥(S j)→Bool)
 (wn:(stockRawOpenSquareChamber w).Nonempty)(vn:(stockRawOpenSquareChamber v).Nonempty)
 (ne:(⟨i,w⟩:(Σ k:Fin 3×Bool,↥(S k)→Bool))≠⟨j,v⟩):
 Disjoint (stockCubeFaceInsert i '' stockRawOpenSquareChamber w)
   (stockCubeFaceInsert j '' stockRawClosedSquareChamber v):=by
 obtain ⟨read,face,inv,norm,iso⟩:=each_actual_unit_cube_face_has_exact_affine_raw_pair_coordinates_with_two_sided_inverse_and_true_max_norm_geometry
 apply Set.disjoint_left.mpr
 rintro z ⟨x,xm,rfl⟩ ⟨y,ym,eq⟩
 by_cases same:i=j
 · subst j
   have xy:y=x:=by
     have h:=congrArg (stockCubeFaceRead i) eq
     simpa only [read] using h
   subst y
   have sep:w≠v:=fun h=>ne (by subst v;rfl)
   have cl:closure (stockRawOpenSquareChamber w)=stockRawClosedSquareChamber w:=every_nonempty_strict_raw_square_line_arrangement_chamber_has_exact_closed_weak_affine_halfspace_closure w wn
   have xw:x∈stockRawClosedSquareChamber w:=cl ▸ subset_closure xm
   have m:x∈stockRawClosedSquareChamber w∩stockRawClosedSquareChamber v:=⟨xw,ym⟩
   rw [distinct_nonempty_strict_raw_square_chambers_have_exactly_common_frontier_intersections sep wn vn] at m
   have xi:x∈interior (stockRawClosedSquareChamber w):=by
     rw [every_nonempty_strict_raw_square_chamber_is_exactly_the_interior_of_its_weak_closure w wn]
     exact xm
   exact m.1.2 xi
 · have e:stockTripleSignedCoordinateReading j (stockCubeFaceInsert i x)=1:=eq ▸ face j y
   have h:=every_strict_raw_coordinate_of_one_actual_cube_face_has_all_other_signed_face_readings_strictly_less_than_one i j same x xm.1
   linarith
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Turn the exact same-center radial fan and cross-cell base
intersection rules into literal simplicial common faces. Equal
whole geometric edges have the exact same endpoint set by the
global vertex-avoiding straight graph, while distinct edges meet
only at common named vertices. No generic-position approximation
or assumed simplicial compatibility. Works in genuine spatial
coordinates as well as a raw plane. -/
theorem every_pair_of_actual_conforming_fan_triangles_with_same_center_or_cross_cell_base_intersection_has_exact_common_face_convex_hull_of_its_common_named_vertices
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (V:Set E)(c d a b u v:E)(ab:a≠b)(uv:u≠v)
 (av:a∈V)(bv:b∈V)(off:Disjoint (openSegment ℝ u v) V)
 (graph:segment ℝ a b=segment ℝ u v∨
   segment ℝ a b∩segment ℝ u v⊆({a,b}:Set E)∩{u,v}):
 let A:Set E:={c,a,b}
 let B:Set E:={d,u,v}
 let P:=convexHull ℝ A
 let Q:=convexHull ℝ B
 ((c=d∧P∩Q={c}∪⋃q∈(segment ℝ a b∩segment ℝ u v),segment ℝ c q)∨
   P∩Q=segment ℝ a b∩segment ℝ u v)→
 P∩Q=convexHull ℝ (A∩B):=by
 classical
 dsimp only
 let A:Set E:={c,a,b}
 let B:Set E:={d,u,v}
 let P:=convexHull ℝ A
 let Q:=convexHull ℝ B
 intro shape
 change P∩Q=convexHull ℝ (A∩B)
 have hsub:convexHull ℝ (A∩B)⊆P∩Q:=convexHull_min (fun x xm=>⟨subset_convexHull ℝ A xm.1,subset_convexHull ℝ B xm.2⟩) ((convex_convexHull ℝ A).inter (convex_convexHull ℝ B))
 have inherited(x:E)(xm:x∈({a,b}:Set E)∩{u,v}):x∈A∩B:=by
   exact ⟨Or.inr xm.1,Or.inr xm.2⟩
 refine subset_antisymm ?_ hsub
 intro x xm
 rcases graph with eq|other
 · have endpoints:({a,b}:Set E)={u,v}:=by
     rcases every_equal_nondegenerate_closed_segment_with_vertex_avoiding_interior_and_named_endpoints_has_exact_same_or_reversed_endpoints V a b u v av bv ab eq off with h|h
     · rw [h.1,h.2]
     · rw [h.1,h.2,pair_comm]
   rcases shape with ⟨centers,hr⟩|hr
   · have same:A=B:=by
       change insert c ({a,b}:Set E)=insert d {u,v}
       rw [centers,endpoints]
     have z:x∈P:=xm.1
     change x∈convexHull ℝ A at z
     rw [←same,inter_self]
     exact z
   · change x∈P∩Q at xm
     rw [hr] at xm
     have inc:({a,b}:Set E)⊆A∩B:=by
       intro y ym
       exact inherited y ⟨ym,endpoints ▸ ym⟩
     have m:x∈convexHull ℝ ({a,b}:Set E):=by rw [convexHull_pair];exact xm.1
     exact convexHull_mono inc m
 · rcases shape with ⟨centers,hr⟩|hr
   · have cc:c∈A∩B:=⟨by simp [A],by simp [B,centers]⟩
     change x∈P∩Q at xm
     rw [hr] at xm
     rcases xm with c0|r
     · exact subset_convexHull ℝ _ ((Set.mem_singleton_iff.mp c0) ▸ cc)
     · obtain ⟨q,qm⟩:=mem_iUnion.mp r
       obtain ⟨qv,qx⟩:=mem_iUnion.mp qm
       exact (convex_convexHull ℝ (A∩B)).segment_subset (subset_convexHull ℝ _ cc) (subset_convexHull ℝ _ (inherited q (other qv))) qx
   · change x∈P∩Q at xm
     rw [hr] at xm
     exact subset_convexHull ℝ _ (inherited x (other xm))
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A convex polygon's actual boundary-base fan triangle meets the
region's frontier precisely in its base segment. All inner radial
spokes and the center belong to the true ambient interior. -/
theorem actual_convex_frontier_fan_triangle_meets_its_parent_frontier_exactly_in_its_base_segment
 (K:Set RawCoordinatePair)(kc:IsClosed K)(kv:Convex ℝ K)
 (c a b:RawCoordinatePair)(ci:c∈interior K)
 (bound:segment ℝ a b⊆frontier K):
 convexHull ℝ ({c,a,b}:Set RawCoordinatePair)⊆K∧
 convexHull ℝ ({c,a,b}:Set RawCoordinatePair)∩frontier K=segment ℝ a b:=by
 classical
 let P:=convexHull ℝ ({c,a,b}:Set RawCoordinatePair)
 have fan:P=⋃q∈segment ℝ a b,segment ℝ c q:=by
   change convexHull ℝ (insert c ({a,b}:Set RawCoordinatePair))=_
   rw [convexHull_insert (insert_nonempty _ _),convexHull_pair,convexJoin_singleton_left]
 have pk:P⊆K:=by
   intro x xm
   rw [fan] at xm
   obtain ⟨q,qm⟩:=mem_iUnion.mp xm
   obtain ⟨qb,qs⟩:=mem_iUnion.mp qm
   exact kv.segment_subset (interior_subset ci) (kc.frontier_subset (bound qb)) qs
 refine ⟨pk,?_⟩
 ext x;constructor
 · rintro ⟨xm,xf⟩
   change x∈P at xm
   rw [fan] at xm
   obtain ⟨q,qm⟩:=mem_iUnion.mp xm
   obtain ⟨qb,qs⟩:=mem_iUnion.mp qm
   rw [segment_eq_image_lineMap] at qs
   obtain ⟨t,tm,rfl⟩:=qs
   by_cases e:t=1
   · rw [e,AffineMap.lineMap_apply_one]
     exact qb
   · by_cases z:t=0
     · rw [z,AffineMap.lineMap_apply_zero] at xf
       exact False.elim (xf.2 ci)
     · have tmid:AffineMap.lineMap (k:=ℝ) c q t∈openSegment ℝ c q:=by
         rw [openSegment_eq_image_lineMap]
         exact ⟨t,⟨lt_of_le_of_ne tm.1 (fun h=>z h.symm),lt_of_le_of_ne tm.2 e⟩,rfl⟩
       exact False.elim (xf.2 (kv.openSegment_interior_self_subset_interior ci (kc.frontier_subset (bound qb)) tmid))
 · intro xm
   refine ⟨?_,bound xm⟩
   change x∈P
   rw [fan]
   exact mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨xm,right_mem_segment ℝ c x⟩⟩

/-- Cross-cell compatibility of the exact fans. If two closed convex
cells meet only on their true frontiers, every pair of their fan
triangles meets exactly in the intersection of its two original
boundary base segments. -/
theorem triangle_fans_inside_two_convex_closed_raw_cells_meeting_only_at_their_frontiers_intersect_exactly_in_their_common_base_boundary_segments
 (K L:Set RawCoordinatePair)(kc:IsClosed K)(lc:IsClosed L)
 (kv:Convex ℝ K)(lv:Convex ℝ L)
 (c d a b u v:RawCoordinatePair)(ci:c∈interior K)(di:d∈interior L)
 (ab:segment ℝ a b⊆frontier K)(uv:segment ℝ u v⊆frontier L)
 (common:K∩L⊆frontier K∩frontier L):
 convexHull ℝ ({c,a,b}:Set RawCoordinatePair)∩convexHull ℝ ({d,u,v}:Set RawCoordinatePair)=
   segment ℝ a b∩segment ℝ u v:=by
 obtain ⟨pk,pf⟩:=actual_convex_frontier_fan_triangle_meets_its_parent_frontier_exactly_in_its_base_segment K kc kv c a b ci ab
 obtain ⟨ql,qf⟩:=actual_convex_frontier_fan_triangle_meets_its_parent_frontier_exactly_in_its_base_segment L lc lv d u v di uv
 ext x;constructor
 · rintro ⟨p,q⟩
   have h:=common ⟨pk p,ql q⟩
   exact ⟨pf ▸ (show x∈convexHull ℝ ({c,a,b}:Set RawCoordinatePair)∩frontier K from ⟨p,h.1⟩),
     qf ▸ (show x∈convexHull ℝ ({d,u,v}:Set RawCoordinatePair)∩frontier L from ⟨q,h.2⟩)⟩
 · rintro ⟨p,q⟩
   exact ⟨(show x∈convexHull ℝ ({c,a,b}:Set RawCoordinatePair)∩frontier K from pf.symm ▸ p).1,
     (show x∈convexHull ℝ ({d,u,v}:Set RawCoordinatePair)∩frontier L from qf.symm ▸ q).1⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
open scoped Pointwise Topology
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact intersection rule for every triangle fan over the actual
boundary segments of a bounded convex region. Any noncentral shared
point has one unique positive radial boundary direction. Hence a
straight graph subdivision of the boundary produces compatible fan
triangles with precisely their original common faces. -/
theorem every_exact_convex_polygon_triangle_fan_has_only_its_actual_common_frontier_radial_segments_as_intersections
 (K:Set RawCoordinatePair)(kc:IsCompact K)(kv:Convex ℝ K)
 (c:RawCoordinatePair)(ci:c∈interior K)(a b d e:RawCoordinatePair)
 (s:segment ℝ a b⊆frontier K)(t:segment ℝ d e⊆frontier K):
 convexHull ℝ ({c,a,b}:Set RawCoordinatePair)∩convexHull ℝ ({c,d,e}:Set RawCoordinatePair)=
 {c}∪⋃q∈(segment ℝ a b∩segment ℝ d e),segment ℝ c q:=by
 classical
 let D:=(-c) +ᵥ K
 have cv:Convex ℝ D:=kv.vadd _
 have near:D∈𝓝 (0:RawCoordinatePair):=by
   rw [←mem_interior_iff_mem_nhds];dsimp [D];rw [interior_vadd];simpa [mem_vadd_set_iff_neg_vadd_mem,vadd_eq_add] using ci
 have front(x:RawCoordinatePair)(xm:x∈frontier K):gauge D (x-c)=1:=by
   apply (gauge_eq_one_iff_mem_frontier cv near).mpr
   have e:D=(Homeomorph.addLeft (-c)) '' K:=rfl
   rw [e,←Homeomorph.image_frontier]
   change x-c∈(-c) +ᵥ frontier K
   rw [mem_vadd_set_iff_neg_vadd_mem]
   simpa [vadd_eq_add,add_comm] using xm
 have ray(x y:RawCoordinatePair)(u:ℝ)(up:0≤u)
   (xm:x=AffineMap.lineMap (k:=ℝ) c y u)(ym:y∈frontier K):
   gauge D (x-c)=u:=by
   rw [xm,AffineMap.lineMap_apply_module',add_sub_cancel_right,gauge_smul_of_nonneg up,smul_eq_mul,front y ym,mul_one]
 have fan(p q:RawCoordinatePair):convexHull ℝ ({c,p,q}:Set RawCoordinatePair)=
    ⋃x∈segment ℝ p q,segment ℝ c x:=by
   change convexHull ℝ (insert c ({p,q}:Set RawCoordinatePair))=_
   rw [convexHull_insert (insert_nonempty _ _),convexHull_pair,convexJoin_singleton_left]
 rw [fan a b,fan d e]
 ext x;constructor
 · rintro ⟨xm,ym⟩
   by_cases e:x=c
   · exact Or.inl e
   · obtain ⟨p,pm⟩:=mem_iUnion.mp xm
     obtain ⟨ps,px⟩:=mem_iUnion.mp pm
     obtain ⟨q,qm⟩:=mem_iUnion.mp ym
     obtain ⟨qt,qx⟩:=mem_iUnion.mp qm
     rw [segment_eq_image_lineMap] at px qx
     obtain ⟨u,um,eu⟩:=px
     obtain ⟨v,vm,ev⟩:=qx
     have up:0<u:=lt_of_le_of_ne um.1 (fun h=>e (by rw [←eu,←h,AffineMap.lineMap_apply_zero]))
     have uv:u=v:=(ray x p u um.1 eu.symm (s ps)).symm.trans (ray x q v vm.1 ev.symm (t qt))
     subst v
     have h:=eu.trans ev.symm
     rw [AffineMap.lineMap_apply_module',AffineMap.lineMap_apply_module'] at h
     have h1:u • (p-c)=u • (q-c):=add_right_cancel h
     have h2:p-c=q-c:=(smul_right_injective RawCoordinatePair up.ne') h1
     have pq:p=q:=by simpa only [sub_add_cancel] using congrArg (fun z=>z+c) h2
     rw [←pq] at qt
     refine Or.inr (mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨⟨ps,qt⟩,?_⟩⟩)
     rw [segment_eq_image_lineMap]
     exact ⟨u,um,eu⟩
 · rintro (eq|h)
   · subst x
     exact ⟨mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨left_mem_segment ℝ a b,left_mem_segment ℝ c a⟩⟩,
       mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨left_mem_segment ℝ d e,left_mem_segment ℝ c d⟩⟩⟩
   · obtain ⟨q,qm⟩:=mem_iUnion.mp h
     obtain ⟨m,seg⟩:=mem_iUnion.mp qm
     exact ⟨mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨m.1,seg⟩⟩,mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨m.2,seg⟩⟩⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact affine transport of the genuine raw triangle fan to its
actual physical cube face. The full common-center intersection
formula is retained on the spatial segment geometry, not only
on the raw coordinates. -/
theorem actual_affine_cube_face_insertion_transports_exact_raw_triangle_fan_cover_and_all_common_center_intersections_to_their_identical_spatial_geometry
 (i:Fin 3×Bool)(K:Set RawCoordinatePair)(kc:IsCompact K)(kv:Convex ℝ K)
 (c a b u v:RawCoordinatePair)(ci:c∈interior K)
 (ab:segment ℝ a b⊆frontier K)(uv:segment ℝ u v⊆frontier K):
 let F:=stockCubeFaceInsert i
 let P:=convexHull ℝ ({F c,F a,F b}:Set SpatialCoordinateTriple)
 let Q:=convexHull ℝ ({F c,F u,F v}:Set SpatialCoordinateTriple)
 P∩Q={F c}∪⋃q∈(segment ℝ (F a) (F b)∩segment ℝ (F u) (F v)),segment ℝ (F c) q:=by
 classical
 dsimp only
 let F:=stockCubeFaceInsert i
 obtain ⟨read,face,inv,norm,iso⟩:=each_actual_unit_cube_face_has_exact_affine_raw_pair_coordinates_with_two_sided_inverse_and_true_max_norm_geometry
 have inj:Function.Injective F:=by
   intro x y e
   have h:=congrArg (stockCubeFaceRead i) e
   simpa only [F,read] using h
 have hull(x y:RawCoordinatePair):F '' convexHull ℝ ({c,x,y}:Set RawCoordinatePair)=
    convexHull ℝ ({F c,F x,F y}:Set SpatialCoordinateTriple):=by
   rw [F.image_convexHull,image_insert_eq,image_pair]
 have e:=every_exact_convex_polygon_triangle_fan_has_only_its_actual_common_frontier_radial_segments_as_intersections K kc kv c ci a b u v ab uv
 change convexHull ℝ ({F c,F a,F b}:Set SpatialCoordinateTriple)∩convexHull ℝ ({F c,F u,F v}:Set SpatialCoordinateTriple)=_
 rw [←hull a b,←hull u v,←image_inter inj,e,image_union,image_singleton,image_iUnion]
 ext z;constructor
 · rintro (eq|h)
   · exact Or.inl eq
   · right
     obtain ⟨q,qm⟩:=mem_iUnion.mp h
     rw [image_iUnion] at qm
     obtain ⟨r,rm⟩:=mem_iUnion.mp qm
     have q1:F q∈segment ℝ (F a) (F b):=image_segment ℝ F _ _ ▸ mem_image_of_mem F r.1
     have q2:F q∈segment ℝ (F u) (F v):=image_segment ℝ F _ _ ▸ mem_image_of_mem F r.2
     rw [image_segment] at rm
     exact mem_iUnion.mpr ⟨F q,mem_iUnion.mpr ⟨⟨q1,q2⟩,rm⟩⟩
 · rintro (eq|h)
   · exact Or.inl eq
   · right
     obtain ⟨q,qm⟩:=mem_iUnion.mp h
     obtain ⟨qb,qs⟩:=mem_iUnion.mp qm
     have e:segment ℝ (F a) (F b)∩segment ℝ (F u) (F v)=F '' (segment ℝ a b∩segment ℝ u v):=by
       rw [image_inter inj,image_segment,image_segment]
     rw [e] at qb
     obtain ⟨p,pm,rfl⟩:=qb
     refine mem_iUnion.mpr ⟨p,?_⟩
     rw [image_iUnion]
     refine mem_iUnion.mpr ⟨pm,?_⟩
     rw [image_segment]
     exact qs
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact whole conforming simplicial mesh of the actual selected
closed cube face chambers. Each spatial triangle has an honest raw
affine basis on one named face and one named owner chamber. All
pairwise actual intersections are exactly the convex hull of their
common named vertices, across both shared raw line boundaries and
actual physical cube edges. Thus no independent triangulation or
generic-position assumption is used. -/
theorem every_regular_closed_polygonal_cube_region_with_its_selected_common_face_chambers_has_one_exact_nondegenerate_conforming_spatial_triangle_mesh_with_true_raw_affine_bases_and_owner_chambers
 (D:Set (sphere (0:SpatialCoordinateTriple) 1))
 (S:(Fin 3×Bool)→Finset (RawCoordinatePair×ℝ)):
 let C:=stockSelectedCubeChamberIndex D S
 (Subtype.val '' D=⋃k:C,stockCubeFaceInsert k.val.1 '' stockRawClosedSquareChamber k.val.2)→
 ∃(n:ℕ)(owner:Fin n→C)(B:Fin n→AffineBasis (Fin 3) ℝ RawCoordinatePair),
 let v(i:Fin n)(j:Fin 3):=stockCubeFaceInsert (owner i).val.1 (B i j)
 let Q(i:Fin n):Set SpatialCoordinateTriple:=convexHull ℝ (range (v i))
 (Subtype.val '' D=⋃i,Q i)∧
 (∀i,Q i⊆stockCubeFaceInsert (owner i).val.1 '' stockRawClosedSquareChamber (owner i).val.2)∧
 ∀i j,Q i∩Q j=convexHull ℝ (range (v i)∩range (v j)):=by
 classical
 dsimp only
 let C:=stockSelectedCubeChamberIndex D S
 letI:Finite C:=by dsimp [C,stockSelectedCubeChamberIndex];infer_instance
 intro cover
 obtain ⟨V,T,U,keep,ends,avoid,inter⟩:=every_selected_family_of_strict_cube_face_chambers_has_one_exact_compatible_spatial_frontier_graph_preserving_all_individual_raw_face_boundary_labels D S
 obtain ⟨center,E,B,own,vertices,fans⟩:=
   every_selected_full_dimensional_cube_face_chamber_with_its_common_spatial_boundary_graph_has_a_whole_nondegenerate_raw_affine_basis_triangle_fan_cover_synchronized_to_true_spatial_edges D S U (fun k=>(keep k).2)
 let M:=Σ k:C,↥(E k)
 letI:Fintype M:=Fintype.ofFinite M
 let K(k:C):Set RawCoordinatePair:=stockRawClosedSquareChamber k.val.2
 let cell(k:C):Set SpatialCoordinateTriple:=stockCubeFaceInsert k.val.1 '' K k
 let F(k:C):RawCoordinatePair→ᵃ[ℝ]SpatialCoordinateTriple:=stockCubeFaceInsert k.val.1
 let v(t:M)(j:Fin 3):SpatialCoordinateTriple:=F t.1 (B t.1 t.2 j)
 let Q(t:M):Set SpatialCoordinateTriple:=convexHull ℝ (range (v t))
 let c(t:M):SpatialCoordinateTriple:=F t.1 (center t.1)
 let a(t:M):SpatialCoordinateTriple:=t.2.val.1
 let b(t:M):SpatialCoordinateTriple:=t.2.val.2
 have nonempty(k:C):(stockRawOpenSquareChamber k.val.2).Nonempty:=by
   obtain ⟨z,⟨x,xm,eq⟩,_⟩:=k.property
   exact ⟨x,xm⟩
 have kc(k:C):IsCompact (K k):=isCompact_closedBall _ _ |>.inter_right
    (isClosed_iInter fun r=>isClosed_Ici.preimage (stockRawLineSignedRead k.val.2 r).continuous_of_finiteDimensional)
 have kv(k:C):Convex ℝ (K k):=(convex_closedBall 0 1).inter
    (convex_iInter fun r=>(convex_Ici 0).affine_preimage (stockRawLineSignedRead k.val.2 r))
 have v0(t:M):v t 0=c t:=congrArg (F t.1) (vertices t.1 t.2).2.1
 have v1(t:M):v t 1=a t:=(vertices t.1 t.2).2.2.2.2.1
 have v2(t:M):v t 2=b t:=(vertices t.1 t.2).2.2.2.2.2.1
 have shape(t:M):range (v t)={c t,a t,b t}:=by
   ext z;constructor
   · rintro ⟨j,rfl⟩
     fin_cases j <;>simp [v0,v1,v2]
   · simp only [mem_insert_iff,mem_singleton_iff]
     rintro (eq|eq|eq)
     · exact ⟨0,(v0 t).trans eq.symm⟩
     · exact ⟨1,(v1 t).trans eq.symm⟩
     · exact ⟨2,(v2 t).trans eq.symm⟩
 have raw(t:M):range (B t.1 t.2)={center t.1,B t.1 t.2 1,B t.1 t.2 2}:=by
   ext x;constructor
   · rintro ⟨j,rfl⟩
     fin_cases j <;>simp [(vertices t.1 t.2).2.1]
   · simp only [mem_insert_iff,mem_singleton_iff]
     rintro (eq|eq|eq)
     · exact ⟨0,(vertices t.1 t.2).2.1.trans eq.symm⟩
     · exact ⟨1,eq.symm⟩
     · exact ⟨2,eq.symm⟩
 have qimage(t:M):Q t=F t.1 '' convexHull ℝ ({center t.1,B t.1 t.2 1,B t.1 t.2 2}:Set RawCoordinatePair):=by
   rw [(F t.1).image_convexHull,←raw t,←range_comp']
 have qsub(t:M):Q t⊆cell t.1:=by
   intro z zm
   change z∈stockCubeFaceInsert t.1.val.1 '' stockRawClosedSquareChamber t.1.val.2
   rw [fans t.1]
   exact mem_iUnion.mpr ⟨t.2,zm⟩
 have cov:Subtype.val '' D=⋃t:M,Q t:=by
   rw [cover]
   ext z;constructor
   · intro h
     obtain ⟨k,km⟩:=mem_iUnion.mp h
     rw [fans k] at km
     obtain ⟨u,um⟩:=mem_iUnion.mp km
     exact mem_iUnion.mpr ⟨⟨k,u⟩,um⟩
   · intro h
     obtain ⟨t,tm⟩:=mem_iUnion.mp h
     exact mem_iUnion.mpr ⟨t.1,qsub t tm⟩
 have toGraph(t:M):t.2.val∈T:=(keep t.1).1 ((own t.1).2 t.2.property)
 have strictOff(k l:C)(ne:k≠l):Disjoint
    (F k '' stockRawOpenSquareChamber k.val.2) (cell l):=
   distinct_actual_cube_face_chambers_have_strict_spatial_interiors_disjoint_from_every_other_entire_closed_chamber_including_across_physical_cube_edges
      S k.val.1 l.val.1 k.val.2 l.val.2 (nonempty k) (nonempty l) (fun e=>ne (Subtype.ext e))
 have otherBase(t:M)(l:C)(ne:t.1≠l)(z:SpatialCoordinateTriple)(zm:z∈Q t)(other:z∈cell l):
    z∈segment ℝ (a t) (b t):=by
   rw [qimage] at zm
   obtain ⟨x,xm,rfl⟩:=zm
   have h:=actual_convex_frontier_fan_triangle_meets_its_parent_frontier_exactly_in_its_base_segment
      (K t.1) (kc t.1).isClosed (kv t.1) (center t.1) (B t.1 t.2 1) (B t.1 t.2 2) (own t.1).1 (vertices t.1 t.2).2.2.2.2.2.2
   have xk:x∈K t.1:=h.1 xm
   have notInterior:x∉interior (K t.1):=by
     intro interiorX
     have m:x∈stockRawOpenSquareChamber t.1.val.2:=by
       change x∈interior (stockRawClosedSquareChamber t.1.val.2) at interiorX
       rw [every_nonempty_strict_raw_square_chamber_is_exactly_the_interior_of_its_weak_closure t.1.val.2 (nonempty t.1)] at interiorX
       exact interiorX
     exact Set.disjoint_left.mp (strictOff t.1 l ne) ⟨x,m,rfl⟩ other
   have base:x∈segment ℝ (B t.1 t.2 1) (B t.1 t.2 2):=h.2 ▸ (show x∈convexHull ℝ ({center t.1,B t.1 t.2 1,B t.1 t.2 2}:Set RawCoordinatePair)∩frontier (K t.1) from ⟨xm,subset_closure xk,notInterior⟩)
   have m:F t.1 x∈F t.1 '' segment ℝ (B t.1 t.2 1) (B t.1 t.2 2):=mem_image_of_mem _ base
   rw [image_segment,(vertices t.1 t.2).2.2.2.2.1,(vertices t.1 t.2).2.2.2.2.2.1] at m
   exact m
 have baseSub(t:M):segment ℝ (a t) (b t)⊆Q t:=by
   rw [←convexHull_pair]
   apply convexHull_mono
   rw [shape]
   intro x xm
   exact Or.inr xm
 have common(t s:M):Q t∩Q s=convexHull ℝ (range (v t)∩range (v s)):=by
   have ab:a t≠b t:=(vertices t.1 t.2).1
   have uv:a s≠b s:=(vertices s.1 s.2).1
   have ta:a t∈V:=(ends _ (toGraph t)).1
   have tb:b t∈V:=(ends _ (toGraph t)).2
   have graph:=inter _ (toGraph t) _ (toGraph s)
   have mode:(c t=c s∧Q t∩Q s={c t}∪⋃q∈(segment ℝ (a t) (b t)∩segment ℝ (a s) (b s)),segment ℝ (c t) q)∨
      Q t∩Q s=segment ℝ (a t) (b t)∩segment ℝ (a s) (b s):=by
     rcases t with ⟨k,u⟩
     rcases s with ⟨l,w⟩
     by_cases eq:k=l
     · subst l
       left
       refine ⟨rfl,?_⟩
       have h:=actual_affine_cube_face_insertion_transports_exact_raw_triangle_fan_cover_and_all_common_center_intersections_to_their_identical_spatial_geometry
          k.val.1 (K k) (kc k) (kv k) (center k) (B k u 1) (B k u 2) (B k w 1) (B k w 2) (own k).1
           (vertices k u).2.2.2.2.2.2 (vertices k w).2.2.2.2.2.2
       dsimp only at h
       rw [(vertices k u).2.2.2.2.1,(vertices k u).2.2.2.2.2.1,(vertices k w).2.2.2.2.1,(vertices k w).2.2.2.2.2.1] at h
       change Q ⟨k,u⟩∩Q ⟨k,w⟩=_
       simp only [Q,shape]
       exact h
     · right
       refine subset_antisymm ?_ (inter_subset_inter (baseSub ⟨k,u⟩) (baseSub ⟨l,w⟩))
       intro z zm
       exact ⟨otherBase ⟨k,u⟩ l eq z zm.1 (qsub ⟨l,w⟩ zm.2),otherBase ⟨l,w⟩ k (fun e=>eq e.symm) z zm.2 (qsub ⟨k,u⟩ zm.1)⟩
   have h:=every_pair_of_actual_conforming_fan_triangles_with_same_center_or_cross_cell_base_intersection_has_exact_common_face_convex_hull_of_its_common_named_vertices
       (V:Set SpatialCoordinateTriple) (c t) (c s) (a t) (b t) (a s) (b s) ab uv ta tb (avoid _ (toGraph s) uv) graph (by simpa only [Q,shape] using mode)
   simpa only [Q,shape] using h
 let e:=Fintype.equivFin M
 refine ⟨Fintype.card M,fun i=>(e.symm i).1,fun i=>B (e.symm i).1 (e.symm i).2,?_,fun i=>qsub (e.symm i),fun i j=>common (e.symm i) (e.symm j)⟩
 change Subtype.val '' D=⋃i:Fin (Fintype.card M),Q (e.symm i)
 rw [cov]
 ext z;constructor
 · intro h
   obtain ⟨t,tm⟩:=mem_iUnion.mp h
   exact mem_iUnion.mpr ⟨e t,by rwa [e.symm_apply_apply]⟩
 · intro h
   obtain ⟨i,im⟩:=mem_iUnion.mp h
   exact mem_iUnion.mpr ⟨e.symm i,im⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
open scoped BigOperators
namespace GenuineControlledDiskTaming
noncomputable section

/-- A projective cap's genuine face vertices retain affine independence.
On a supporting plane G=1 affine independence becomes linear
independence, and the actual nonzero reciprocal radial clocks scale
these vectors independently. This gives nondegenerate target simplices
for exact affine vertex interpolation of the projective image. -/
theorem positive_projective_height_normalization_preserves_affine_independence_of_vertices_on_a_supporting_face
 {E I:Type*}[AddCommGroup E][Module ℝ E][Fintype I]
 (v:I→E)(vi:AffineIndependent ℝ v)(G H:E→ₗ[ℝ]ℝ)
 (face:∀i,G (v i)=1)(hn:∀i,H (v i)≠0):
 LinearIndependent ℝ (fun i=>(H (v i))⁻¹ • v i)∧
 AffineIndependent ℝ (fun i=>(H (v i))⁻¹ • v i):=by
 classical
 have linear:LinearIndependent ℝ v:=by
   rw [Fintype.linearIndependent_iff]
   intro w h
   have e:=congrArg G h
   rw [map_sum,map_zero] at e
   simp only [map_smul,face,smul_eq_mul,mul_one] at e
   apply (affineIndependent_iff_of_fintype ℝ v).mp vi w e
   rw [Finset.weightedVSub_eq_linear_combination _ e]
   exact h
 have new:LinearIndependent ℝ (fun i=>(H (v i))⁻¹ • v i):=by
   rw [Fintype.linearIndependent_iff]
   intro w h i
   have e:∑j,(w j*(H (v j))⁻¹) • v j=0:=by simpa only [smul_smul] using h
   have z: w i*(H (v i))⁻¹=0:=(Fintype.linearIndependent_iff.mp linear) _ e i
   exact (mul_eq_zero.mp z).resolve_right (inv_ne_zero (hn i))
 exact ⟨new,new.affineIndependent⟩
end
end GenuineControlledDiskTaming
end


end

/- Source component Dec30CenteredCubeNarrowExactJoinedPage05V1; verified SHA256 65262f05839e265fbf8ad51dd4e2e5e0d61ef8594006626c0ede13367d0d4cd2. -/
section
section
open Set Metric Topology 
open scoped BigOperators
namespace GenuineControlledDiskTaming
noncomputable section

/-- Direct exact affine interpolation on three original simplex
vertices. The affine basis coordinates give a whole-space affine
map for arbitrary assigned vertex values; affine independence of
the target values implies global injectivity. -/
theorem every_actual_affine_triangle_basis_admits_exact_affine_vertex_interpolation_and_is_injective_for_affine_independent_target_vertices
 {E V:Type*}[AddCommGroup E][Module ℝ E][AddCommGroup V][Module ℝ V]
 (B:AffineBasis (Fin 3) ℝ E)(w:Fin 3→V):
 ∃A:E→ᵃ[ℝ]V,(∀i,A (B i)=w i)∧
  (∀x,A x=∑i,B.coord i x • w i)∧
  (AffineIndependent ℝ w→Function.Injective A):=by
 classical
 let C : Fin 3→E→ᵃ[ℝ]V:=fun i=>((LinearMap.id : ℝ→ₗ[ℝ]ℝ).smulRight (w i)).toAffineMap.comp (B.coord i)
 let A:E→ᵃ[ℝ]V:=C 0+C 1+C 2
 have read(i:Fin 3)(x:E):C i x=B.coord i x • w i:=rfl
 have form(x:E):A x=∑i,B.coord i x • w i:=by
   change C 0 x+C 1 x+C 2 x=_
   rw [read,read,read,Fin.sum_univ_three]
 have vertices(i:Fin 3):A (B i)=w i:=by
   rw [form]
   simp [B.coord_apply]
 refine ⟨A,vertices,form,?_⟩
 intro hi x y eq
 let v(i:Fin 3):ℝ:=B.coord i x-B.coord i y
 have zero:∑i,v i=0:=by
   dsimp only [v]
   rw [Finset.sum_sub_distrib,B.sum_coord_apply_eq_one,B.sum_coord_apply_eq_one,sub_self]
 have sum:∑i,v i • w i=0:=by
   dsimp only [v]
   simp only [sub_smul,Finset.sum_sub_distrib,←form,eq,sub_self]
 have hv:= (affineIndependent_iff_of_fintype ℝ w).mp hi v zero (by rw [Finset.weightedVSub_eq_linear_combination _ zero];exact sum)
 exact B.ext_elem (fun i=>sub_eq_zero.mp (hv i))
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Positive projective reading commutes with the entire convex hull, not
just the enclosing line segment; thus a reciprocal affine radial graph
over an individual planar triangular face is exactly one spatial triangle.
No simplicial approximation or approximate barycentric coordinates. -/
theorem positive_linear_projective_normalization_maps_every_convex_hull_exactly_onto_the_convex_hull_of_its_normalized_generators
 {E:Type*}[AddCommGroup E][Module ℝ E]
 (L:E→ₗ[ℝ]ℝ)(S:Set E)(pos:∀x∈S,0<L x):
 let F:E→E:=fun x=>(L x)⁻¹ • x
 F '' convexHull ℝ S=convexHull ℝ (F '' S):=by
 classical
 dsimp only
 let F:E→E:=fun x=>(L x)⁻¹ • x
 let P:Set E:={x|0<L x}
 have pc:Convex ℝ P:=(convex_Ioi (0:ℝ)).linear_preimage L
 have hp:convexHull ℝ S⊆P:=convexHull_min pos pc
 let T:=convexHull ℝ (F '' S)
 let W:Set E:=P∩F ⁻¹' T
 have wc:Convex ℝ W:=by
   rw [convex_iff_segment_subset]
   intro a ha b hb x hx
   have hxp:x∈P:=pc.segment_subset ha.1 hb.1 hx
   have s:=every_positive_linear_projective_normalization_maps_an_actual_closed_segment_exactly_onto_the_normalized_endpoint_segment L a b ha.1 hb.1
   have f:F x∈F '' segment ℝ a b:=⟨x,hx,rfl⟩
   rw [s] at f
   exact ⟨hxp,(convex_convexHull ℝ (F '' S)).segment_subset ha.2 hb.2 f⟩
 have sw:S⊆W:=by
   intro x hx
   exact ⟨pos x hx,subset_convexHull ℝ (F '' S) ⟨x,hx,rfl⟩⟩
 have hw:=convexHull_min sw wc
 have fc:Convex ℝ (F '' convexHull ℝ S):=by
   rw [convex_iff_segment_subset]
   rintro a ⟨x,xm,rfl⟩ b ⟨z,zm,rfl⟩ q qm
   have e:=every_positive_linear_projective_normalization_maps_an_actual_closed_segment_exactly_onto_the_normalized_endpoint_segment L x z (hp xm) (hp zm)
   rw [←e] at qm
   obtain ⟨p,pm,rfl⟩:=qm
   exact ⟨p,(convex_convexHull ℝ S).segment_subset xm zm pm,rfl⟩
 apply Set.Subset.antisymm
 · rintro y ⟨x,xm,rfl⟩
   exact (hw xm).2
 · apply convexHull_min _ fc
   exact image_mono (subset_convexHull ℝ S)
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- An actual face triangle with positive linear reciprocal height
admits one honest affine interpolant of the projective vertex labels.
It is injective, and its complete image, including EVERY actual
subface, agrees exactly with the corresponding original projective
triangle image. This is the local finite-affine cap reparametrization
on a genuine compatible simplicial subdivision. -/
theorem every_positive_projective_height_on_an_actual_cube_face_simplex_has_injective_affine_vertex_interpolant_with_exactly_same_images_on_all_its_subfaces
 (i:Fin 3×Bool)(B:AffineBasis (Fin 3) ℝ RawCoordinatePair)
 (H:SpatialCoordinateTriple→ₗ[ℝ]ℝ)
 (pos:∀j,0<H (stockCubeFaceInsert i (B j))):
 let F:SpatialCoordinateTriple→SpatialCoordinateTriple:=fun z=>(H z)⁻¹ • z
 ∃A:RawCoordinatePair→ᵃ[ℝ]SpatialCoordinateTriple,Function.Injective A∧
  (∀j,A (B j)=F (stockCubeFaceInsert i (B j)))∧
  ∀S:Set (Fin 3),A '' convexHull ℝ (B '' S)=
    F '' (stockCubeFaceInsert i '' convexHull ℝ (B '' S)):=by
 classical
 dsimp only
 let F:SpatialCoordinateTriple→SpatialCoordinateTriple:=fun z=>(H z)⁻¹ • z
 let v:Fin 3→SpatialCoordinateTriple:=fun j=>stockCubeFaceInsert i (B j)
 have fi:Function.Injective (stockCubeFaceInsert i):=by
   intro x y e
   have h:=congrArg (stockCubeFaceRead i) e
   simpa only [each_actual_unit_cube_face_has_exact_affine_raw_pair_coordinates_with_two_sided_inverse_and_true_max_norm_geometry.1] using h
 have vi:AffineIndependent ℝ v:=B.ind.map' (stockCubeFaceInsert i) fi
 have face(j:Fin 3):(stockTripleSignedCoordinateReading i).toLinearMap (v j)=1:=each_actual_unit_cube_face_has_exact_affine_raw_pair_coordinates_with_two_sided_inverse_and_true_max_norm_geometry.2.1 i (B j)
 have hj:∀j,H (v j)≠0:=fun j=>(pos j).ne'
 obtain ⟨_,wi⟩:=positive_projective_height_normalization_preserves_affine_independence_of_vertices_on_a_supporting_face v vi (stockTripleSignedCoordinateReading i).toLinearMap H face hj
 let w:Fin 3→SpatialCoordinateTriple:=fun j=>F (v j)
 obtain ⟨A,vertices,_,inj⟩:=every_actual_affine_triangle_basis_admits_exact_affine_vertex_interpolation_and_is_injective_for_affine_independent_target_vertices B w
 refine ⟨A,inj wi,vertices,?_⟩
 intro S
 have geom:(stockCubeFaceInsert i) '' (B '' S)=v '' S:=by rw [Set.image_image]
 have source:(stockCubeFaceInsert i) '' convexHull ℝ (B '' S)=convexHull ℝ (v '' S):=by
   rw [(stockCubeFaceInsert i).image_convexHull,geom]
 have p:∀z∈v '' S,0<H z:=by rintro z ⟨j,_,rfl⟩;exact pos j
 have h:=positive_linear_projective_normalization_maps_every_convex_hull_exactly_onto_the_convex_hull_of_its_normalized_generators H (v '' S) p
 have e:A '' (B '' S)=F '' (v '' S):=by
   rw [Set.image_image,Set.image_image]
   apply image_congr
   intro j _
   exact vertices j
 rw [source,h,A.image_convexHull,e]
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact image-preserving affine replacement of an already embedded
piecewise projective drawing. On a conforming simplicial subdivision one
can take each true affine vertex interpolant whenever the original
projective maps have the same complete face-convex-hull images.
The finite-bank agreement and exact common-face image tests suffice
for global injectivity, not merely pointwise close interpolation.
No local approximation margin or derivative estimate is required. -/
theorem every_finite_compatible_closed_affine_image_preserving_replacement_of_an_embedded_drawing_on_all_cells_and_their_intersections_gives_global_finite_affine_embedding
 {E V I:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ E][Finite I]
 (K:Set E)(Q:I→Set E)(cover:K=⋃i,Q i)(qc:∀i,IsClosed (Q i)∧Convex ℝ (Q i))
 (g:K→V)(gi:Function.Injective g)
 (A:I→E→ᵃ[ℝ]V)(ai:∀i,InjOn (A i) (Q i))
 (agree:∀i j x,x∈Q i→x∈Q j→A i x=A j x)
 (whole:∀i,A i '' Q i=g '' (Subtype.val ⁻¹' Q i))
 (shared:∀i j,A i '' (Q i∩Q j)=g '' (Subtype.val ⁻¹' (Q i∩Q j))):
 ∃H:C(K,V),Function.Injective H∧range H=range g∧
  (∀i(x:K),x.val∈Q i→H x=A i x.val)∧
  ∀i j,H '' (Subtype.val ⁻¹' (Q i∩Q j))=g '' (Subtype.val ⁻¹' (Q i∩Q j)):=by
 classical
 have pick(x:K):∃i,x.val∈Q i:=mem_iUnion.mp (cover ▸ x.property)
 let F(x:K):V:=A (pick x).choose x.val
 have exactOn(i:I)(x:K)(xm:x.val∈Q i):F x=A i x.val:=agree _ i _ (pick x).choose_spec xm
 let P(i:I):Set K:=Subtype.val ⁻¹' Q i
 have full:(⋃i,P i)=univ:=by
   apply Set.eq_univ_of_forall
   intro x;obtain ⟨i,im⟩:=pick x;exact mem_iUnion.mpr ⟨i,im⟩
 have pc(i:I):IsClosed (P i):=(qc i).1.preimage continuous_subtype_val
 have fc(i:I):ContinuousOn F (P i):=((A i).continuous_of_finiteDimensional.comp continuous_subtype_val).continuousOn.congr (fun x xm=>exactOn i x xm)
 have cont:Continuous F:=(locallyFinite_of_finite P).continuous full pc fc
 let H:C(K,V):=⟨F,cont⟩
 have sub(i:I):Q i⊆K:=fun x xm=>cover.symm ▸ mem_iUnion.mpr ⟨i,xm⟩
 have img(i:I):H '' P i=A i '' Q i:=by
   ext y;constructor
   · rintro ⟨x,xm,rfl⟩
     exact ⟨x.val,xm,(exactOn i x xm).symm⟩
   · rintro ⟨x,xm,rfl⟩
     let z:K:=⟨x,sub i xm⟩
     exact ⟨z,xm,exactOn i z xm⟩
 refine ⟨H,?_,?_,exactOn,?_⟩
 · intro x z eq
   obtain ⟨i,im⟩:=pick x
   obtain ⟨j,jm⟩:=pick z
   have e:A i x.val=A j z.val:=(exactOn i x im).symm.trans (eq.trans (exactOn j z jm))
   have ix:A i x.val∈g '' P i:=whole i ▸ ⟨x.val,im,rfl⟩
   have jx:A i x.val∈g '' P j:=whole j ▸ ⟨z.val,jm,e.symm⟩
   obtain ⟨p,pm,pe⟩:=ix
   obtain ⟨q,qm,qe⟩:=jx
   have pq:p=q:=gi (pe.trans qe.symm)
   have both:p.val∈Q i∩Q j:=⟨pm,pq.symm ▸ qm⟩
   have gr:A i x.val∈g '' (Subtype.val ⁻¹' (Q i∩Q j)):=⟨p,both,pe⟩
   rw [←shared i j] at gr
   obtain ⟨w,wm,we⟩:=gr
   have xw:x.val=w:=ai i im wm.1 we.symm
   have zw:z.val=w:=ai j jm wm.2 (e.symm.trans (we.symm.trans (agree i j w wm.1 wm.2)))
   exact Subtype.ext (xw.trans zw.symm)
 · ext z;constructor
   · rintro ⟨x,rfl⟩
     obtain ⟨i,im⟩:=pick x
     have m:H x∈H '' P i:=⟨x,im,rfl⟩
     rw [img,whole i] at m
     obtain ⟨p,_,e⟩:=m
     exact ⟨p,e⟩
   · rintro ⟨x,rfl⟩
     obtain ⟨i,im⟩:=pick x
     have m:g x∈g '' P i:=⟨x,im,rfl⟩
     rw [←whole i,←img i] at m
     obtain ⟨p,_,e⟩:=m
     exact ⟨p,e⟩
 · intro i j
   rw [←shared i j]
   ext z;constructor
   · rintro ⟨x,xm,rfl⟩
     exact ⟨x.val,xm,(exactOn i x xm.1).symm⟩
   · rintro ⟨x,xm,rfl⟩
     let p:K:=⟨x,sub i xm.1⟩
     exact ⟨p,xm,exactOn i p xm.1⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- On an exact conforming spatial cube-face simplex mesh, replace
a genuinely injective piecewise positive projective drawing by one
globally continuous faithful finite affine embedding. Every
original vertex label is fixed to its projective image, and every
whole triangle and all common faces retain their exact image.
No approximate perturbation or transversality hypothesis is used. -/
theorem every_injective_piecewise_projective_drawing_on_an_exact_conforming_cube_face_triangle_mesh_has_one_global_image_preserving_finite_affine_embedding_with_all_vertex_and_subface_images_exact
 {I:Type*}[Finite I](K:Set SpatialCoordinateTriple)
 (face:I→Fin 3×Bool)(B:I→AffineBasis (Fin 3) ℝ RawCoordinatePair):
 let v(i:I)(j:Fin 3):=stockCubeFaceInsert (face i) (B i j)
 let Q(i:I):Set SpatialCoordinateTriple:=convexHull ℝ (range (v i))
 K=⋃i,Q i→
 (∀i j,Q i∩Q j=convexHull ℝ (range (v i)∩range (v j)))→
 ∀g:K→SpatialCoordinateTriple,Function.Injective g→
 ∀H:I→SpatialCoordinateTriple→ₗ[ℝ]ℝ,
 (∀i,∀z∈Q i,0<H i z)→
 (∀i,∀z:K,z.val∈Q i→ g z=(H i z.val)⁻¹ • z.val)→
 ∃F:C(K,SpatialCoordinateTriple),Function.Injective F∧range F=range g∧
  ∃A:I→SpatialCoordinateTriple→ᵃ[ℝ]SpatialCoordinateTriple,
    (∀i,∀z:K,z.val∈Q i→F z=A i z.val)∧
    (∀z:K,(∃i j,z.val=v i j)→F z=g z)∧
    ∀i j,F '' (Subtype.val ⁻¹' (Q i∩Q j))=g '' (Subtype.val ⁻¹' (Q i∩Q j)):=by
 classical
 dsimp only
 let v(i:I)(j:Fin 3):=stockCubeFaceInsert (face i) (B i j)
 let Q(i:I):Set SpatialCoordinateTriple:=convexHull ℝ (range (v i))
 intro cover common g gi H pos form
 let F(i:I):SpatialCoordinateTriple→SpatialCoordinateTriple:=fun z=>(H i z)⁻¹ • z
 let P(i:I):RawCoordinatePair→ᵃ[ℝ]SpatialCoordinateTriple:=stockCubeFaceInsert (face i)
 let read(i:I):SpatialCoordinateTriple→ᵃ[ℝ]RawCoordinatePair:=(stockCubeFaceRead (face i)).toLinearMap.toAffineMap
 have readP(i:I)(x:RawCoordinatePair):read i (P i x)=x:=each_actual_unit_cube_face_has_exact_affine_raw_pair_coordinates_with_two_sided_inverse_and_true_max_norm_geometry.1 _ _
 have sub(i:I):Q i⊆K:=by intro x xm;rw [cover];exact mem_iUnion.mpr ⟨i,xm⟩
 have vm(i:I)(j:Fin 3):v i j∈Q i:=subset_convexHull ℝ _ (mem_range_self j)
 have each(i:I):∃A:RawCoordinatePair→ᵃ[ℝ]SpatialCoordinateTriple,Function.Injective A∧
  (∀j,A (B i j)=F i (v i j))∧
  ∀S:Set (Fin 3),A '' convexHull ℝ (B i '' S)=F i '' (P i '' convexHull ℝ (B i '' S)):=
  every_positive_projective_height_on_an_actual_cube_face_simplex_has_injective_affine_vertex_interpolant_with_exactly_same_images_on_all_its_subfaces
    (face i) (B i) (H i) (fun j=>pos i (v i j) (vm i j))
 choose R ri rv rs using each
 let A(i:I):SpatialCoordinateTriple→ᵃ[ℝ]SpatialCoordinateTriple:=(R i).comp (read i)
 have geom(i:I)(S:Set (Fin 3)):P i '' convexHull ℝ (B i '' S)=convexHull ℝ (v i '' S):=by
   rw [(P i).image_convexHull,Set.image_image]
 have allQ(i:I):Q i=P i '' convexHull ℝ (range (B i)):=by
   have h:=geom i (univ:Set (Fin 3))
   simpa only [image_univ,Q] using h.symm
 have ae(i:I)(x:RawCoordinatePair):A i (P i x)=R i x:=by
   change R i (read i (P i x))=R i x
   rw [readP]
 have ai(i:I):InjOn (A i) (Q i):=by
   intro x xm y ym eq
   rw [allQ] at xm ym
   obtain ⟨r,rm,rfl⟩:=xm
   obtain ⟨s,sm,rfl⟩:=ym
   rw [ae,ae] at eq
   rw [ri i eq]
 have vg(i:I)(j:Fin 3):A i (v i j)=g ⟨v i j,sub i (vm i j)⟩:=by
   change A i (P i (B i j))=_
   rw [ae,rv]
   exact (form i ⟨v i j,sub i (vm i j)⟩ (vm i j)).symm
 have agree(i j:I)(z:SpatialCoordinateTriple)(zi:z∈Q i)(zj:z∈Q j):A i z=A j z:=by
   have e:EqOn (A i) (A j) (range (v i)∩range (v j)):=by
     rintro x ⟨⟨a,rfl⟩,⟨b,eq⟩⟩
     have h1:=vg i a
     have h2:=vg j b
     have ze:(⟨v j b,sub j (vm j b)⟩:K)=⟨v i a,sub i (vm i a)⟩:=Subtype.ext eq
     exact h1.trans ((congrArg g ze).symm.trans (h2.symm.trans (congrArg (A j) eq)))
   have m:z∈Q i∩Q j:=⟨zi,zj⟩
   rw [common] at m
   exact (AffineMap.eqOn_affineSpan e) (convexHull_subset_affineSpan (𝕜:=ℝ) _ m)
 have images(i:I)(S:Set (Fin 3)):A i '' convexHull ℝ (v i '' S)=F i '' convexHull ℝ (v i '' S):=by
   rw [←geom i S,Set.image_image]
   have e:(fun x=>A i (P i x)) '' convexHull ℝ (B i '' S)=R i '' convexHull ℝ (B i '' S):=
      image_congr (fun x _=>ae i x)
   rw [e,rs i S]
 have realImage(i:I)(X:Set SpatialCoordinateTriple)(inc:X⊆Q i):
    F i '' X=g '' (Subtype.val ⁻¹' X):=by
   ext y;constructor
   · rintro ⟨x,xm,rfl⟩
     let z:K:=⟨x,sub i (inc xm)⟩
     exact ⟨z,xm,form i z (inc xm)⟩
   · rintro ⟨z,zm,rfl⟩
     exact ⟨z.val,zm,(form i z (inc zm)).symm⟩
 have whole(i:I):A i '' Q i=g '' (Subtype.val ⁻¹' Q i):=by
   have e:=images i (univ:Set (Fin 3))
   simp only [image_univ] at e
   change A i '' Q i=F i '' Q i at e
   exact e.trans (realImage i (Q i) Subset.rfl)
 have shared(i j:I):A i '' (Q i∩Q j)=g '' (Subtype.val ⁻¹' (Q i∩Q j)):=by
   let S:Set (Fin 3):={p|v i p∈range (v j)}
   have e:v i '' S=range (v i)∩range (v j):=by
     ext z;constructor
     · rintro ⟨p,pm,rfl⟩
       exact ⟨mem_range_self _,pm⟩
     · rintro ⟨⟨p,rfl⟩,pm⟩
       exact ⟨p,pm,rfl⟩
   have h:=images i S
   rw [e,←common] at h
   exact h.trans (realImage i _ inter_subset_left)
 have qc(i:I):IsClosed (Q i)∧Convex ℝ (Q i):=
    ⟨((finite_range (v i)).isCompact_convexHull ℝ).isClosed,convex_convexHull ℝ _⟩
 obtain ⟨f,fi,rangeeq,on,comm⟩:=
   every_finite_compatible_closed_affine_image_preserving_replacement_of_an_embedded_drawing_on_all_cells_and_their_intersections_gives_global_finite_affine_embedding K Q cover qc g gi A ai agree whole shared
 refine ⟨f,fi,rangeeq,A,on,?_,comm⟩
 rintro z ⟨i,j,eq⟩
 have zm:z.val∈Q i:=eq.symm ▸ vm i j
 rw [on i z zm]
 change A i z.val=g z
 have e:z=(⟨v i j,sub i (vm i j)⟩:K):=Subtype.ext eq
 rw [e]
 exact vg i j
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
open scoped BigOperators
namespace GenuineControlledDiskTaming
noncomputable section

/-- An affine replacement of positive projective normalization
preserves the full preimages of every extremal linear reading
whose flat bound holds on all generators. Unlike the basic
height-one fixation theorem, this covers an arbitrary exposed
target supporting hyperplane. Exact entire extremal fibers are
preserved, with no triangulation aligned to them required. -/
theorem every_affine_simplex_replacement_of_a_positive_projective_normalization_preserves_every_whole_extremal_linear_readout_fiber_exactly
 {E:Type*}[AddCommGroup E][Module ℝ E]
 (S:Set E)(H:E→ₗ[ℝ]ℝ)(A:E→ᵃ[ℝ]E)(L:E→ₗ[ℝ]ℝ)(c:ℝ)
 (pos:∀z∈convexHull ℝ S,0<H z)
 (vertices:∀z∈S,A z=(H z)⁻¹ • z)
 (upper:∀z∈S,L (A z)≤c):
 ∀x∈convexHull ℝ S,L (A x)=c↔L ((H x)⁻¹ • x)=c:=by
 classical
 intro x xm
 obtain ⟨J,inst,w,z,wp,ws,zm,eq⟩:=mem_convexHull_iff_exists_fintype.mp xm
 letI:Fintype J:=inst
 have hj(j:J):0<H (z j):=pos _ (subset_convexHull ℝ _ (zm j))
 have af(y:E):A y=A.linear y+A 0:=by
   have e:A.linear (y-0)=A y-A 0:=A.linearMap_vsub y 0
   rw [sub_zero] at e
   rw [e,sub_add_cancel]
 have image:A x=∑j,w j • A (z j):=by
   calc
     A x=A.linear x+A 0:=af x
     _=(∑j,w j • A.linear (z j))+A 0:=by rw [←eq,map_sum];simp only [map_smul]
     _=∑j,w j • A (z j):=by
       have e:∑j,w j • A (z j)=∑j,w j • (A.linear (z j)+A 0):=Finset.sum_congr rfl (fun j _=>congrArg (fun y=>w j • y) (af (z j)))
       rw [e]
       simp only [smul_add,Finset.sum_add_distrib,←Finset.sum_smul,ws,one_smul]
 let d(j:J):ℝ:=c-L (A (z j))
 have dn(j:J):0≤d j:=sub_nonneg.mpr (upper _ (zm j))
 have dsum:c-L (A x)=∑j,w j*d j:=by
   rw [image,map_sum]
   dsimp only [d]
   simp only [map_smul,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,ws,one_mul]
 have read(j:J):L (z j)=H (z j)*L (A (z j)):=by
   rw [vertices _ (zm j),map_smul,smul_eq_mul]
   field_simp [(hj j).ne']
 have weighted:c*H x-L x=∑j,w j*(H (z j)*d j):=by
   conv_lhs=>rw [←eq,map_sum,map_sum]
   simp only [map_smul,smul_eq_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
   apply Finset.sum_congr rfl
   intro j _
   rw [read j]
   dsimp [d]
   ring
 have baseNonneg(j:J):0≤w j*d j:=mul_nonneg (wp j) (dn j)
 have weightedNonneg(j:J):0≤w j*(H (z j)*d j):=mul_nonneg (wp j) (mul_nonneg (hj j).le (dn j))
 have weightzero:(∑j,w j*d j)=0↔(∑j,w j*(H (z j)*d j))=0:=by
   constructor
   · intro h
     apply (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>weightedNonneg j)).mpr
     intro j jm
     have e: w j*d j=0:=(Finset.sum_eq_zero_iff_of_nonneg (fun j _=>baseNonneg j)).mp h j jm
     rw [show w j*(H (z j)*d j)=H (z j)*(w j*d j) by ring,e,mul_zero]
   · intro h
     apply (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>baseNonneg j)).mpr
     intro j jm
     have e:w j*(H (z j)*d j)=0:=(Finset.sum_eq_zero_iff_of_nonneg (fun j _=>weightedNonneg j)).mp h j jm
     have q:H (z j)*(w j*d j)=0:=by rw [←show w j*(H (z j)*d j)=H (z j)*(w j*d j) by ring,e]
     exact (mul_eq_zero.mp q).resolve_left (hj j).ne'
 have xh:0<H x:=pos x xm
 constructor
 · intro e
   have q:c-L (A x)=0:=by rw [e,sub_self]
   have p:c*H x-L x=0:=by rw [weighted];apply weightzero.mp;rw [←dsum,q]
   have lx:L x= c*H x:= (sub_eq_zero.mp p).symm
   rw [map_smul,smul_eq_mul,lx]
   field_simp [xh.ne']
 · intro e
   rw [map_smul,smul_eq_mul] at e
   have p:c*H x-L x=0:=by
     have l:=congrArg (fun z:ℝ=>H x*z) e
     rw [←mul_assoc,mul_inv_cancel₀ xh.ne',one_mul] at l
     nlinarith
   have q:c-L (A x)=0:=by rw [dsum];apply weightzero.mpr;rw [←weighted,p]
   exact (sub_eq_zero.mp q).symm
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact whole image and all bounded linear extremal readout fibers are
preserved by one finite-affine replacement on a genuine polygonal cube region.
This upgrades the any-positive projective result without assuming meshes
aligned to prescribed extremal target rim hyperplanes. -/
theorem every_regular_closed_polygonal_cube_region_with_positive_height_and_bounded_linear_readouts_has_one_exact_image_preserving_finite_affine_embedding_preserving_all_exposed_readout_fibers
 {J V M:Type*}[Finite J][Finite V]
 (D:Set (sphere (0:SpatialCoordinateTriple) 1))(reg:closure (interior D)=D)
 (T:Finset (SpatialCoordinateTriple×SpatialCoordinateTriple))
 (rim:Subtype.val '' frontier D⊆normedMaterialSegmentBook T)
 (f:SpatialCoordinateTriple→ℝ)(B:J→SpatialCoordinateTriple→ᵃ[ℝ]ℝ)
 (L:J→V→SpatialCoordinateTriple→ᵃ[ℝ]ℝ)
 (atlas:∀z:SpatialCoordinateTriple,∃j,∀v,0≤L j v z)
 (read:∀j z,(∀v,0≤L j v z)→ f z=B j z)
 (Read:M→SpatialCoordinateTriple→ₗ[ℝ]ℝ)(c:M→ℝ):
 let K:Set SpatialCoordinateTriple:=Subtype.val '' D
 (∀x∈K,0< f x)→
 (∀j,∀x∈K,Read j ((f x)⁻¹ • x)≤c j)→
 ∃F:C(K,SpatialCoordinateTriple),Function.Injective F∧
  range F=(fun z=>(f z)⁻¹ • z) '' K∧
  (∀j,∀x:K,Read j (F x)=c j↔Read j ((f x.val)⁻¹ • x.val)=c j)∧
  ∃n:ℕ,∃Q:Fin n→Set SpatialCoordinateTriple,∃A:Fin n→SpatialCoordinateTriple→ᵃ[ℝ]SpatialCoordinateTriple,
    K=⋃i,Q i∧(∀i,IsClosed (Q i)∧Convex ℝ (Q i))∧
    ∀i,∀x:K,x.val∈Q i→F x=A i x.val:=by
 classical
 dsimp only
 let K:Set SpatialCoordinateTriple:=Subtype.val '' D
 intro lower upper
 obtain ⟨S,_,pick,cover,_,valid⟩:=
   every_regular_closed_polygonal_cube_region_and_finite_affine_height_atlas_have_one_exact_common_six_face_chamber_refinement_retaining_the_full_closed_raw_coordinates D reg T rim f B L atlas read
 obtain ⟨n,owner,R,cov,subcell,common⟩:=
   every_regular_closed_polygonal_cube_region_with_its_selected_common_face_chambers_has_one_exact_nondegenerate_conforming_spatial_triangle_mesh_with_true_raw_affine_bases_and_owner_chambers D S cover
 let face(i:Fin n):Fin 3×Bool:=(owner i).val.1
 let v(i:Fin n)(j:Fin 3):SpatialCoordinateTriple:=stockCubeFaceInsert (face i) (R i j)
 let Q(i:Fin n):Set SpatialCoordinateTriple:=convexHull ℝ (range (v i))
 let G(i:Fin n):SpatialCoordinateTriple→ₗ[ℝ]ℝ:=(stockTripleSignedCoordinateReading (face i)).toLinearMap
 let H(i:Fin n):SpatialCoordinateTriple→ₗ[ℝ]ℝ:=(B (pick (owner i))).linear+B (pick (owner i)) 0 • G i
 have full:K=⋃i,Q i:=cov
 have sub(i:Fin n):Q i⊆K:=by intro x xm;rw [full];exact mem_iUnion.mpr ⟨i,xm⟩
 have unit(x:K):‖x.val‖=1:=by obtain ⟨z,_,e⟩:=x.property;exact e ▸ mem_sphere_zero_iff_norm.mp z.property
 have positive(x:K):0< f x.val:=lower x.val x.property
 let g(x:K):SpatialCoordinateTriple:=(f x.val)⁻¹ • x.val
 have normg(x:K):‖g x‖=(f x.val)⁻¹:=by
   change ‖(f x.val)⁻¹ • x.val‖=_
   rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (positive x).le),unit x,mul_one]
 have gi:Function.Injective g:=by
   intro x y e
   have h:=congrArg norm e
   rw [normg,normg] at h
   have same:=inv_injective h
   change (f x.val)⁻¹ • x.val=(f y.val)⁻¹ • y.val at e
   rw [←same] at e
   exact Subtype.ext ((smul_right_injective SpatialCoordinateTriple (inv_ne_zero (positive x).ne')) e)
 have hread(i:Fin n)(x:SpatialCoordinateTriple)(xm:x∈Q i):H i x=f x:=by
   obtain ⟨y,ym,rfl⟩:=subcell i xm
   have eq:G i (stockCubeFaceInsert (face i) y)=1:=each_actual_unit_cube_face_has_exact_affine_raw_pair_coordinates_with_two_sided_inverse_and_true_max_norm_geometry.2.1 _ _
   have e:=valid (owner i) y ym
   let z:=stockCubeFaceInsert (face i) y
   have lin:(B (pick (owner i))).linear (z-0)=B (pick (owner i)) z-B (pick (owner i)) 0:=(B (pick (owner i))).linearMap_vsub z 0
   rw [sub_zero] at lin
   change (B (pick (owner i))).linear z+B (pick (owner i)) 0*G i z=f z
   rw [show G i z=1 from eq,mul_one,show f z=B (pick (owner i)) z from e]
   linarith
 have hp(i:Fin n)(x:SpatialCoordinateTriple)(xm:x∈Q i):0<H i x:=by
   rw [hread i x xm]
   exact lower x (sub i xm)
 have form(i:Fin n)(z:K)(zm:z.val∈Q i):g z=(H i z.val)⁻¹ • z.val:=by
   change (f z.val)⁻¹ • z.val=_
   rw [hread i z.val zm]
 obtain ⟨F,fi,rangeeq,A,on,vertices,_⟩:=
   every_injective_piecewise_projective_drawing_on_an_exact_conforming_cube_face_triangle_mesh_has_one_global_image_preserving_finite_affine_embedding_with_all_vertex_and_subface_images_exact
      K face R full common g gi H hp form
 have range0:range g=(fun z:SpatialCoordinateTriple=>(f z)⁻¹ • z) '' K:=by
   ext y;constructor
   · rintro ⟨z,rfl⟩;exact ⟨z.val,z.property,rfl⟩
   · rintro ⟨z,zm,rfl⟩;exact ⟨⟨z,zm⟩,rfl⟩
 refine ⟨F,fi,rangeeq.trans range0,?_,n,Q,A,full,?_,on⟩
 · intro j x
   have xx:x.val∈K:=x.property
   obtain ⟨i,xm⟩:=mem_iUnion.mp (full ▸ xx)
   have hp0:∀z∈convexHull ℝ (range (v i)),0<H i z:=hp i
   have vread:∀z∈range (v i),A i z=(H i z)⁻¹ • z:=by
     rintro z ⟨u,rfl⟩
     have zm:v i u∈Q i:=subset_convexHull ℝ _ (mem_range_self u)
     let x0:K:=⟨v i u,sub i zm⟩
     have h:F x0=g x0:=vertices x0 ⟨i,u,rfl⟩
     exact (on i x0 zm).symm.trans (h.trans (form i x0 zm))
   have up:∀z∈range (v i),Read j (A i z)≤c j:=by
     intro z zm
     have zq:z∈Q i:=subset_convexHull ℝ _ zm
     rw [vread z zm,hread i z zq]
     exact upper j z (sub i zq)
   have h:=every_affine_simplex_replacement_of_a_positive_projective_normalization_preserves_every_whole_extremal_linear_readout_fiber_exactly (range (v i)) (H i) (A i) (Read j) (c j) hp0 vread up x.val xm
   rw [hread i x.val xm] at h
   rw [on i x xm]
   exact h
 · intro i
   exact ⟨((finite_range (v i)).isCompact_convexHull ℝ).isClosed,convex_convexHull ℝ _⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- An exact finite minimum of finite affine maxima admits one complete
closed affine-halfspace arrangement with a named original affine reading
on each whole cell, including every simultaneous tie. No selector
regularity, triangulation or unknown continuity premise is required.
This is the explicit cell atlas for distance to a finite segment book. -/
theorem every_finite_min_max_affine_sublevel_formula_has_exact_finite_closed_affine_halfspace_cells_and_one_original_reading_on_each
 {E I:Type*}[AddCommGroup E][Module ℝ E][Finite I][Nonempty I]
 (A:I→Finset (E→ᵃ[ℝ]ℝ))(ne:∀i,(A i).Nonempty)(f:E→ℝ)
 (read:∀x:E,∀r:ℝ,f x≤r↔∃i,∀a∈A i,a x≤r):
 let J:=I×(∀i,↥(A i))
 let U:=(Σ i,↥(A i))⊕I
 ∃B:J→E→ᵃ[ℝ]ℝ,∃L:J→U→E→ᵃ[ℝ]ℝ,
   (∀x:E,∃j:J,∀u:U,0≤L j u x)∧
   ∀j:J,∀x:E,(∀u:U,0≤L j u x)→f x=B j x:=by
 classical
 dsimp only
 letI:Fintype I:=Fintype.ofFinite I
 let J:=I×(∀i,↥(A i))
 let U:=(Σ i,↥(A i))⊕I
 let B(j:J):E→ᵃ[ℝ]ℝ:=(j.2 j.1).val
 let L(j:J):U→E→ᵃ[ℝ]ℝ
   | .inl u=>(j.2 u.1).val-u.2.val
   | .inr i=>(j.2 i).val-B j
 have lread(j:J)(x:E):
  (∀u:U,0≤L j u x)↔
  (∀i,∀a∈A i,a x≤(j.2 i).val x)∧(∀i,B j x≤(j.2 i).val x):=by
   constructor
   · intro h
     refine ⟨?_,?_⟩
     · intro i a am
       have e:=h (.inl ⟨i,⟨a,am⟩⟩)
       change 0≤(j.2 i).val x-a x at e
       exact sub_nonneg.mp e
     · intro i
       have e:=h (.inr i)
       change 0≤(j.2 i).val x-B j x at e
       exact sub_nonneg.mp e
   · rintro ⟨maxi,mini⟩ u
     rcases u with ⟨i,a⟩|i
     · exact sub_nonneg.mpr (maxi i a.val a.property)
     · exact sub_nonneg.mpr (mini i)
 refine ⟨B,L,?_,?_⟩
 · intro x
   have m(i:I):∃a:↥(A i),∀b∈A i,b x≤a.val x:=by
     obtain ⟨a,am,h⟩:=Finset.exists_max_image (A i) (fun a=>a x) (ne i)
     exact ⟨⟨a,am⟩,h⟩
   choose a amax using m
   obtain ⟨i,_,h⟩:=Finset.exists_min_image (Finset.univ:Finset I) (fun i=>(a i).val x) Finset.univ_nonempty
   let j:J:=⟨i,a⟩
   exact ⟨j,(lread j x).mpr ⟨amax,fun k=>h k (Finset.mem_univ _)⟩⟩
 · intro j x h
   obtain ⟨maxi,mini⟩:=(lread j x).mp h
   have upper:f x≤B j x:=(read x _).mpr ⟨j.1,maxi j.1⟩
   obtain ⟨i,ii⟩:=(read x (f x)).mp le_rfl
   have lo:B j x≤f x:=(mini i).trans (ii (j.2 i).val (j.2 i).property)
   exact le_antisymm upper lo
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact preimage of the outer planar square boundary under
the original projective punctured-cube camera. No reliance on
topological manifold-boundary invariance. -/
theorem the_explicit_punctured_cube_camera_has_norm_two_exactly_on_the_original_top_square_rim
 (r:ℝ)(rp:0<r)(r1:r<1):
 ∀z∈stockPuncturedCubeRegion r,
  ‖stockPuncturedCubeCamera r z‖≤2∧
  (‖stockPuncturedCubeCamera r z‖=2↔z.2=1∧‖z.1‖=r):=by
 obtain ⟨_,ranges⟩:=the_explicit_positive_projective_camera_of_the_actual_cube_minus_an_open_top_square_is_injective_and_has_exact_disjoint_bottom_side_top_radial_ranges r rp r1
 obtain ⟨ap,_,_,ar,_,law⟩:=a_truncated_actual_cube_with_a_small_open_top_square_removed_has_one_positive_piecewise_affine_projective_chart_height_with_exact_three_physical_norm_branches r rp r1
 intro z zm
 obtain ⟨_,_,_,pos,_,top,_,normc⟩:=law z zm
 obtain ⟨bot,side,t⟩:=ranges z zm
 by_cases e0:z.2= -1
 · have h:‖stockPuncturedCubeCamera r z‖<2:=(bot e0).trans_lt (by norm_num)
   refine ⟨h.le,?_⟩
   constructor
   · exact fun eq=>False.elim (h.ne eq)
   · rintro ⟨e,_⟩
     linarith
 · by_cases e1:z.2=1
   · obtain ⟨_,fEq⟩:=top e1
     refine ⟨(t e1).2,?_⟩
     rw [normc,fEq]
     have den:0<stockCubeChartSlope r*‖z.1‖-stockCubeChartIntercept r:=fEq ▸ pos
     rw [div_eq_iff den.ne']
     constructor
     · intro h
       have q:(2*stockCubeChartSlope r-1)*(‖z.1‖-r)=0:=by nlinarith
       have p:2*stockCubeChartSlope r-1≠0:=by linarith
       exact ⟨e1,sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left p)⟩
     · rintro ⟨_,h⟩
       rw [h,ar]
       ring
   · have h:‖stockPuncturedCubeCamera r z‖<2:=((side e0 e1).2).trans (by norm_num)
     refine ⟨h.le,?_⟩
     constructor
     · exact fun eq=>False.elim (h.ne eq)
     · exact fun e=>False.elim (e1 e.1)
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

def stockRawSignedSpatialReading(i:Bool×Bool):SpatialCoordinateTriple→ₗ[ℝ]ℝ:=
 (if i.2 then 1 else (-1:ℝ)) • (if i.1 then (stockTripleCoordinateReading 0).toLinearMap else (stockTripleCoordinateReading 1).toLinearMap)

/-- Four true signed planar raw readings, applied to the first
two coordinates of an actual spatial triple, recover the actual
raw max norm, including every tied corner. -/
theorem the_actual_raw_pair_max_norm_is_exactly_the_maximum_of_its_four_signed_spatial_linear_coordinate_readings:
 (∀z:SpatialCoordinateTriple,∀i,stockRawSignedSpatialReading i z≤‖z.1‖)∧
 (∀z:SpatialCoordinateTriple,∃i,stockRawSignedSpatialReading i z=‖z.1‖)∧
 ∀z:SpatialCoordinateTriple,∀c:ℝ,‖z.1‖≤c→
   (‖z.1‖=c↔∃i,stockRawSignedSpatialReading i z=c):=by
 have pz(z:SpatialCoordinateTriple)(i:Bool×Bool):
   stockRawSignedSpatialReading i z=(if i.2 then 1 else (-1:ℝ))*(if i.1 then z.1.1 else z.1.2):=by
   rcases i with ⟨u,v⟩
   cases u <;> cases v <;>simp [stockRawSignedSpatialReading,stockTripleCoordinateReading]
 have low(z:SpatialCoordinateTriple)(i:Bool×Bool):stockRawSignedSpatialReading i z≤‖z.1‖:=by
   rw [pz,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
   rcases i with ⟨u,v⟩
   cases u <;> cases v <;>simp only [Bool.false_eq_true,if_false,if_true,neg_one_mul,one_mul]
   · exact (neg_le_abs _).trans (le_max_right _ _)
   · exact (le_abs_self _).trans (le_max_right _ _)
   · exact (neg_le_abs _).trans (le_max_left _ _)
   · exact (le_abs_self _).trans (le_max_left _ _)
 have attain(z:SpatialCoordinateTriple):∃i,stockRawSignedSpatialReading i z=‖z.1‖:=by
   rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
   rcases le_total |z.1.1| |z.1.2| with h|h
   · rw [max_eq_right h]
     by_cases e:0≤z.1.2
     · exact ⟨(false,true),by simp [pz,abs_of_nonneg e]⟩
     · exact ⟨(false,false),by simp [pz,abs_of_neg (lt_of_not_ge e)]⟩
   · rw [max_eq_left h]
     by_cases e:0≤z.1.1
     · exact ⟨(true,true),by simp [pz,abs_of_nonneg e]⟩
     · exact ⟨(true,false),by simp [pz,abs_of_neg (lt_of_not_ge e)]⟩
 refine ⟨low,attain,?_⟩
 intro z c upper
 constructor
 · intro h
   obtain ⟨i,e⟩:=attain z
   exact ⟨i,e.trans h⟩
 · rintro ⟨i,h⟩
   exact le_antisymm upper (h ▸ low z i)
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- An explicit finite-affine planar chart of the entire actual cube
minus a centered open top square. The underlying continuous camera
has explicit bottom/side/top inverses; its exact whole spatial
projective image is retained by a conforming finite affine mesh
replacement. Projection of the retained image is faithful, giving
one genuine continuous injective finite affine chart all the way
through every actual cube edge and vertex. Exact entire outer planar
rim preimage remains the true original top square rim. This uses no prior
ambient piecewise-linear Schoenflies theorem. -/
theorem the_actual_cube_minus_any_small_central_open_top_square_admits_one_exactly_rim_marked_planar_finite_affine_closed_square_chart_on_its_true_spatial_labels
 (r:ℝ)(rp:0<r)(r1:r<1):
 let K:=stockPuncturedCubeRegion r
 ∃F:C(K,RawCoordinatePair),Function.Injective F∧
  range F=closedBall (0:RawCoordinatePair) 2∧
  (∀x:K,‖F x‖=2↔x.val.2=1∧‖x.val.1‖=r)∧
  ∃n:ℕ,∃Q:Fin n→Set SpatialCoordinateTriple,∃A:Fin n→SpatialCoordinateTriple→ᵃ[ℝ]RawCoordinatePair,
    K=⋃i,Q i∧(∀i,IsClosed (Q i)∧Convex ℝ (Q i))∧
    ∀i,∀x:K,x.val∈Q i→F x=A i x.val:=by
 classical
 dsimp only
 let K:=stockPuncturedCubeRegion r
 let D:Set (sphere (0:SpatialCoordinateTriple) 1):=Subtype.val ⁻¹' K
 let f:=stockCubeChartHeight r
 let C:=stockPuncturedCubeCamera r
 obtain ⟨reg,eqK,T,rim⟩:=the_actual_cube_minus_an_open_top_square_is_a_regular_closed_relative_region_with_its_entire_frontier_in_its_four_straight_rim_segments r rp r1
 have eqK0:Subtype.val '' D=K:=eqK
 obtain ⟨S,ne,read⟩:=the_explicit_truncated_cube_positive_projective_height_is_exactly_a_two_branch_finite_min_max_affine_formula_on_the_entire_spatial_triple r rp r1
 let J:=Bool×(∀i,↥(S i))
 let U:=(Σ i,↥(S i))⊕Bool
 letI:Finite J:=by dsimp [J];infer_instance
 letI:Finite U:=by dsimp [U];infer_instance
 obtain ⟨B,L,atlas,law⟩:=every_finite_min_max_affine_sublevel_formula_has_exact_finite_closed_affine_halfspace_cells_and_one_original_reading_on_each S ne f read
 have hp:∀z∈K,0<f z:=by
   obtain ⟨_,_,_,_,_,h⟩:=a_truncated_actual_cube_with_a_small_open_top_square_removed_has_one_positive_piecewise_affine_projective_chart_height_with_exact_three_physical_norm_branches r rp r1
   intro z zm
   exact (h z zm).2.2.2.1
 have pos:∀z∈Subtype.val '' D,0<f z:=by
   intro z zm
   exact hp z (eqK0 ▸ zm)
 have ru:∀i:Bool×Bool,∀z∈Subtype.val '' D,stockRawSignedSpatialReading i ((f z)⁻¹ • z)≤2:=by
   intro i z zm
   have zm0:z∈K:=eqK0 ▸ zm
   have b:‖C z‖≤2:=(the_explicit_punctured_cube_camera_has_norm_two_exactly_on_the_original_top_square_rim r rp r1 z zm0).1
   exact (the_actual_raw_pair_max_norm_is_exactly_the_maximum_of_its_four_signed_spatial_linear_coordinate_readings.1 _ i).trans b
 obtain ⟨G,gi,rg,marked,n,Q,A,cov,closedconv,on⟩:=
   every_regular_closed_polygonal_cube_region_with_positive_height_and_bounded_linear_readouts_has_one_exact_image_preserving_finite_affine_embedding_preserving_all_exposed_readout_fibers
     D reg T rim f B L atlas law stockRawSignedSpatialReading (fun _=>2) pos ru
 let M:K→Subtype.val '' D:=fun x=>⟨x.val,by rw [eqK0];exact x.property⟩
 have mi:Function.Injective M:=fun x y e=>Subtype.ext (congrArg (fun w:Subtype.val '' D=>w.val) e)
 have ms:Function.Surjective M:=by
   intro x
   exact ⟨⟨x.val,by rw [←eqK0];exact x.property⟩,Subtype.ext rfl⟩
 have mc:Continuous M:=by
   exact continuous_subtype_val.subtype_mk _
 let P:SpatialCoordinateTriple→ᵃ[ℝ]RawCoordinatePair:=(LinearMap.fst ℝ RawCoordinatePair ℝ).toAffineMap
 let F:C(K,RawCoordinatePair):=⟨fun x=>(G (M x)).1,continuous_fst.comp (G.continuous.comp mc)⟩
 have rangeG:range G=(fun z:SpatialCoordinateTriple=>(f z)⁻¹ • z) '' K:=by
   change range G=(fun z:SpatialCoordinateTriple=>(f z)⁻¹ • z) '' K
   rw [rg]
   exact congrArg (fun S:Set SpatialCoordinateTriple=>(fun z=>(f z)⁻¹ • z) '' S) eqK
 obtain ⟨cinj,_⟩:=the_explicit_positive_projective_camera_of_the_actual_cube_minus_an_open_top_square_is_injective_and_has_exact_disjoint_bottom_side_top_radial_ranges r rp r1
 have projinj:InjOn (fun z:SpatialCoordinateTriple=>z.1) (range G):=by
   intro x xm y ym e
   obtain ⟨u,um,rfl⟩:=rangeG ▸ xm
   obtain ⟨v,vm,rfl⟩:=rangeG ▸ ym
   have h:C u=C v:=e
   rw [cinj um vm h]
 have fi:Function.Injective F:=by
   intro x y e
   apply mi
   apply gi
   exact projinj (mem_range_self (M x)) (mem_range_self (M y)) e
 have rf:range F=C '' K:=by
   ext y;constructor
   · rintro ⟨z,rfl⟩
     obtain ⟨u,um,e⟩:=rangeG ▸ mem_range_self (M z)
     exact ⟨u,um,congrArg Prod.fst e⟩
   · rintro ⟨z,zm,rfl⟩
     have h:(f z)⁻¹ • z∈range G:=rangeG.symm ▸ mem_image_of_mem _ zm
     obtain ⟨u,e⟩:=h
     obtain ⟨v,rfl⟩:=ms u
     exact ⟨v,congrArg Prod.fst e⟩
 have rk:=the_explicit_positive_projective_camera_of_the_actual_cube_minus_an_open_top_square_has_exact_entire_planar_closed_square_image_and_an_explicit_three_branch_inverse r rp r1
 refine ⟨F,fi,rf.trans rk,?_,n,Q,fun i=>P.comp (A i),eqK0.symm.trans cov,closedconv,?_⟩
 · intro x
   have normG:‖(G (M x)).1‖≤2:=by
     have m:F x∈closedBall (0:RawCoordinatePair) 2:=(rf.trans rk) ▸ mem_range_self x
     change ‖F x‖≤2
     simpa only [mem_closedBall,dist_zero_right] using m
   have normC:‖((f x.val)⁻¹ • x.val).1‖≤2:=(the_explicit_punctured_cube_camera_has_norm_two_exactly_on_the_original_top_square_rim r rp r1 x.val x.property).1
   change ‖(G (M x)).1‖=2↔_
   rw [the_actual_raw_pair_max_norm_is_exactly_the_maximum_of_its_four_signed_spatial_linear_coordinate_readings.2.2 _ _ normG]
   have h: (∃i,stockRawSignedSpatialReading i (G (M x))=2)↔
      ∃i,stockRawSignedSpatialReading i ((f x.val)⁻¹ • x.val)=2:=by
     constructor
     · rintro ⟨i,e⟩
       exact ⟨i,(marked i (M x)).mp e⟩
     · rintro ⟨i,e⟩
       exact ⟨i,(marked i (M x)).mpr e⟩
   rw [h,←the_actual_raw_pair_max_norm_is_exactly_the_maximum_of_its_four_signed_spatial_linear_coordinate_readings.2.2 _ _ normC]
   exact (the_explicit_punctured_cube_camera_has_norm_two_exactly_on_the_original_top_square_rim r rp r1 x.val x.property).2
 · intro i x xm
   have h:=on i (M x) xm
   change (G (M x)).1=(A i x.val).1
   exact congrArg Prod.fst h
end
end GenuineControlledDiskTaming
end


end

/- Source component Dec30CenteredCubeNarrowExactJoinedPage06V1; verified SHA256 dc63385adf798a128cd436abb2da7b3603a363ad2145be3694413bb1b3404c02. -/
section
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- At each true inner square rim point, arbitrarily close
top-face labels lie in the omitted square. Every other retained
cube point is a relative interior label by strict norm or height
inequality. This reads the actual relative boundary without a
topological manifold-boundary theorem. -/
theorem the_actual_relative_interior_of_a_cube_with_a_central_open_top_square_removed_excludes_exactly_its_genuine_square_rim
 (r:ℝ)(rp:0<r)(r1:r<1):
 let C:=sphere (0:SpatialCoordinateTriple) 1
 let D:Set C:=Subtype.val ⁻¹' stockPuncturedCubeRegion r
 ∀x:C,x∈D→(x∈interior D↔x.val.2≠1∨r<‖x.val.1‖):=by
 dsimp only
 let C:=sphere (0:SpatialCoordinateTriple) 1
 let D:Set C:=Subtype.val ⁻¹' stockPuncturedCubeRegion r
 have unit(x:C):‖x.val‖=1:=mem_sphere_zero_iff_norm.mp x.property
 have cm:Continuous (fun x:C=>x.val.2):=continuous_snd.comp continuous_subtype_val
 have nm:Continuous (fun x:C=>‖x.val.1‖):=continuous_norm.comp (continuous_fst.comp continuous_subtype_val)
 let W:Set C:={x|x.val.2≠1}∪{x|r<‖x.val.1‖}
 have op:IsOpen W:=(isOpen_ne_fun cm continuous_const).union (isOpen_lt continuous_const nm)
 have sub:W⊆D:=by
   rintro x (e|e)
   · exact ⟨unit x,Or.inl e⟩
   · exact ⟨unit x,Or.inr e.le⟩
 have wi:W⊆interior D:=interior_maximal sub op
 intro x xm
 constructor
 · intro h
   by_contra no
   have xt:x.val.2=1:=by by_contra e;exact no (Or.inl e)
   have nr:‖x.val.1‖=r:=le_antisymm (le_of_not_gt (fun e=>no (Or.inr e))) (xm.2.resolve_left (fun e=>e xt))
   obtain ⟨ε,ep,eb⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
   let δ:=min (ε/2) (r/2)
   have dp:0<δ:=lt_min (half_pos ep) (half_pos rp)
   have dr:δ<r:=(min_le_right _ _).trans_lt (by linarith)
   have de:δ<ε:=(min_le_left _ _).trans_lt (by linarith)
   let a:ℝ:=(r-δ)/r
   have ap:0<a:=div_pos (sub_pos.mpr dr) rp
   let y:SpatialCoordinateTriple:=(a • x.val.1,1)
   have yn:‖y.1‖=r-δ:=by
     change ‖a • x.val.1‖=r-δ
     rw [norm_smul,Real.norm_of_nonneg ap.le,nr]
     change (r-δ)/r*r=r-δ
     field_simp [rp.ne']
   have yu:‖y‖=1:=by
     rw [Prod.norm_def,yn,show ‖y.2‖=1 from by norm_num [y],max_eq_right (by linarith)]
   let z:C:=⟨y,mem_sphere_zero_iff_norm.mpr yu⟩
   have zd:dist z x=δ:=by
     change dist y x.val=δ
     rw [Prod.dist_eq]
     change max (dist (a • x.val.1) x.val.1) (dist (1:ℝ) x.val.2)=δ
     rw [xt,dist_self,max_eq_left dist_nonneg,dist_eq_norm]
     have vec:a • x.val.1-x.val.1=(a-1) • x.val.1:=by rw [sub_smul,one_smul]
     rw [vec,norm_smul,Real.norm_eq_abs,nr]
     have value:a-1= -δ/r:=by dsimp [a];field_simp [rp.ne'] <;>ring
     rw [value,neg_div,abs_neg,abs_of_nonneg (div_nonneg dp.le rp.le)]
     field_simp [rp.ne']
   have zb:z∈ball x ε:=mem_ball.mpr (zd.symm ▸ de)
   have zm:z∈D:=eb zb
   have zy:z.val.2=1:=rfl
   have zr:r≤‖z.val.1‖:=zm.2.resolve_left (fun e=>e zy)
   change r≤‖y.1‖ at zr
   rw [yn] at zr
   linarith
 · intro e;exact wi (show x∈W from e)
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A closed subset lying wholly inside the interior of a stock
has exactly the same frontier in the stock and the surrounding
ambient space. No openness of the entire stock, manifold
boundary theorem, or exterior chart is assumed. -/
theorem the_full_ambient_frontier_of_a_closed_subset_strictly_inside_any_stock_is_exactly_the_image_of_its_relative_frontier_in_that_stock
 {X:Type*}[TopologicalSpace X](K D:Set X)(dc:IsClosed D)(inc:D⊆interior K):
 Subtype.val '' frontier ((Subtype.val:K→X) ⁻¹' D)=frontier D:=by
 let T:Set K:=Subtype.val ⁻¹' D
 have tc:IsClosed T:=dc.preimage continuous_subtype_val
 have interiors(x:K)(xm:x.val∈D):x∈interior T↔x.val∈interior D:=by
   constructor
   · intro h
     obtain ⟨O,oo,eq⟩:=IsOpen.image_val (s:=K) (t:=interior T) isOpen_interior
     have xO:x.val∈O∩K:=eq ▸ mem_image_of_mem Subtype.val h
     have sub:O∩interior K⊆D:=by
       intro y ym
       have h:y∈O∩K:=⟨ym.1,interior_subset ym.2⟩
       rw [←eq] at h
       obtain ⟨z,zm,rfl⟩:=h
       exact (show z∈T from interior_subset zm)
     exact interior_maximal sub (oo.inter isOpen_interior) ⟨xO.1,inc xm⟩
   · intro h
     exact interior_maximal (show (Subtype.val:K→X) ⁻¹' interior D⊆T from fun z hz=>(show z.val∈D from interior_subset (show z.val∈interior D from hz)))
       (isOpen_interior.preimage continuous_subtype_val) h
 ext x;constructor
 · rintro ⟨z,zm,rfl⟩
   have e:z∈T:=tc.frontier_subset zm
   refine ⟨subset_closure e,?_⟩
   exact fun h=>zm.2 ((interiors z e).mpr h)
 · intro xm
   have e:x∈D:=dc.frontier_subset xm
   let z:K:=⟨x,interior_subset (inc e)⟩
   refine ⟨z,?_,rfl⟩
   change z∈closure T∧z∉interior T
   exact ⟨subset_closure e,fun h=>xm.2 ((interiors z e).mp h)⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A chart between closed stocks which sends strict interior
labels to strict interior labels transports the complete ambient
frontier of every closed subset lying wholly in the first
interior. This is a relative neighborhood argument, not an
invariance-of-domain assumption about an arbitrary chart. -/
theorem a_homeomorphism_between_two_stocks_that_reads_their_interiors_exactly_transports_the_full_ambient_frontier_of_every_closed_strict_subset
 {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
 (K:Set X)(L:Set Y)(lc:IsClosed L)(h:K≃ₜL)
 (inside:∀x:K,x.val∈interior K→(h x).val∈interior L)
 (D:Set X)(dc:IsClosed D)(inc:D⊆interior K):
 let f:K→Y:=fun x=>(h x).val
 let E:=f '' ((Subtype.val:K→X) ⁻¹' D)
 IsClosed E∧E⊆interior L∧
 frontier E=f '' ((Subtype.val:K→X) ⁻¹' frontier D):=by
 dsimp only
 let A:Set K:=Subtype.val ⁻¹' D
 let B:Set L:=h '' A
 let f:K→Y:=fun x=>(h x).val
 let E:=Subtype.val '' B
 have eqE:E=f '' A:=image_image _ _ _
 have ac:IsClosed A:=dc.preimage continuous_subtype_val
 have bc:IsClosed B:=h.isClosedMap A ac
 have ec:IsClosed E:=lc.isClosedEmbedding_subtypeVal.isClosedMap B bc
 have ei:E⊆interior L:=by
   rintro y ⟨z,⟨x,xm,rfl⟩,rfl⟩
   exact inside x (inc xm)
 have qa:Subtype.val '' frontier A=frontier D:=
   the_full_ambient_frontier_of_a_closed_subset_strictly_inside_any_stock_is_exactly_the_image_of_its_relative_frontier_in_that_stock K D dc inc
 have qb:Subtype.val '' frontier ((Subtype.val:L→Y) ⁻¹' E)=frontier E:=
   the_full_ambient_frontier_of_a_closed_subset_strictly_inside_any_stock_is_exactly_the_image_of_its_relative_frontier_in_that_stock L E ec ei
 have eb:(Subtype.val:L→Y) ⁻¹' E=B:=preimage_image_eq _ Subtype.val_injective
 rw [eb] at qb
 have af:frontier A=(Subtype.val:K→X) ⁻¹' frontier D:=by rw [←qa,preimage_image_eq _ Subtype.val_injective]
 refine ⟨eqE ▸ ec,eqE ▸ ei,?_⟩
 rw [←eqE,←qb,←h.image_frontier,af]
 exact image_image _ _ _
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Generic closed convex clipping of a true segment. Works also
for spatial cube edges, not only raw coordinate pairs. The
line parameter is restricted to its original closed unit interval,
so singleton and degenerate segments are retained exactly. -/
theorem every_nonempty_intersection_of_an_actual_closed_segment_with_a_closed_convex_carrier_in_any_real_normed_space_is_an_exact_closed_subsegment
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (a b:E)(K:Set E)(kc:IsClosed K)(cv:Convex ℝ K)
 (ne:(segment ℝ a b∩K).Nonempty):
 ∃p∈segment ℝ a b∩K,∃q∈segment ℝ a b∩K,segment ℝ a b∩K=segment ℝ p q:=by
 let A:=AffineMap.lineMap (k:=ℝ) a b
 let C:=Icc (0:ℝ) 1∩A ⁻¹' K
 have ca:Continuous A:=by change Continuous (fun t:ℝ=>t • (b-a)+a);fun_prop
 have comp:IsCompact C:=isCompact_Icc.inter_right (kc.preimage ca)
 have conv:Convex ℝ C:=(convex_Icc 0 1).inter (cv.affine_preimage A)
 have full:A '' C=segment ℝ a b∩K:=by
   rw [segment_eq_image_lineMap]
   ext z;constructor
   · rintro ⟨t,tm,rfl⟩
     exact ⟨⟨t,tm.1,rfl⟩,tm.2⟩
   · rintro ⟨⟨t,tm,rfl⟩,tk⟩
     exact ⟨t,⟨tm,tk⟩,rfl⟩
 have cn:C.Nonempty:=by
   obtain ⟨z,zm⟩:=ne
   rw [←full] at zm
   obtain ⟨t,tm,_⟩:=zm
   exact ⟨t,tm⟩
 obtain ⟨l,ll⟩:=comp.exists_isLeast cn
 obtain ⟨u,uu⟩:=comp.exists_isGreatest cn
 have lu:l≤u:=ll.2 uu.1
 have eq:C=Icc l u:=by
   refine subset_antisymm (fun t tm=>⟨ll.2 tm,uu.2 tm⟩) ?_
   rw [←segment_eq_Icc lu]
   exact conv.segment_subset ll.1 uu.1
 refine ⟨A l,full ▸ mem_image_of_mem A ll.1,A u,full ▸ mem_image_of_mem A uu.1,?_⟩
 rw [←full,eq,←segment_eq_Icc lu,image_segment]
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact whole polygonal book image of a genuinely finite
closed convex affine drawing, with each original segment
clipped against every bank. No assumption that its endpoints
already lie in one common affine cell. Retains singleton
contacts and all cross-cell seams. -/
theorem every_finite_affine_drawing_of_a_stock_with_a_finite_closed_convex_cover_takes_every_contained_finite_geometric_segment_book_to_an_exact_finite_segment_book
 {E V:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup V][NormedSpace ℝ V]
 {J:Type*}[Finite J](K:Set E)(F:K→V)
 (Q:J→Set E)(A:J→E→ᵃ[ℝ]V)(cov:K=⋃j,Q j)
 (qc:∀j,IsClosed (Q j)∧Convex ℝ (Q j))
 (law:∀j,∀x:K,x.val∈Q j→F x=A j x.val)
 (S:Finset (E×E))(sub:normedMaterialSegmentBook S⊆K):
 ∃T:Finset (V×V),F '' ((Subtype.val:K→E) ⁻¹' normedMaterialSegmentBook S)=normedMaterialSegmentBook T:=by
 classical
 let I:=↥S
 let seg(i:I):Set E:=segment ℝ i.val.1 i.val.2
 let C:={k:I×J//(seg k.1∩Q k.2).Nonempty}
 letI:Fintype C:=Fintype.ofFinite C
 have each(c:C):∃a∈seg c.val.1∩Q c.val.2,∃b∈seg c.val.1∩Q c.val.2,seg c.val.1∩Q c.val.2=segment ℝ a b:=
   every_nonempty_intersection_of_an_actual_closed_segment_with_a_closed_convex_carrier_in_any_real_normed_space_is_an_exact_closed_subsegment c.val.1.val.1 c.val.1.val.2 (Q c.val.2) (qc c.val.2).1 (qc c.val.2).2 c.property
 choose a am b bm eq using each
 let T:=Finset.univ.image (fun c:C=>(A c.val.2 (a c),A c.val.2 (b c)))
 have clips(c:C):A c.val.2 '' (seg c.val.1∩Q c.val.2)=segment ℝ (A c.val.2 (a c)) (A c.val.2 (b c)):=by
   rw [eq c,image_segment]
 refine ⟨T,?_⟩
 ext y;constructor
 · rintro ⟨x,xm,rfl⟩
   obtain ⟨i,im⟩:=mem_iUnion.mp xm
   have h0:x.val∈⋃j,Q j:=by rw [←cov];exact x.property
   obtain ⟨j,jm⟩:=mem_iUnion.mp h0
   let k:C:=⟨(i,j),⟨x.val,im,jm⟩⟩
   have h:F x∈A j '' (seg i∩Q j):=⟨x.val,⟨im,jm⟩,(law j x jm).symm⟩
   change F x∈A k.val.2 '' (seg k.val.1∩Q k.val.2) at h
   rw [clips k] at h
   exact mem_iUnion.mpr ⟨⟨(A k.val.2 (a k),A k.val.2 (b k)),Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩,h⟩
 · intro h
   obtain ⟨u,um⟩:=mem_iUnion.mp h
   obtain ⟨k,_,e⟩:=Finset.mem_image.mp u.property
   rw [←e] at um
   change y∈segment ℝ (A k.val.2 (a k)) (A k.val.2 (b k)) at um
   rw [←clips k] at um
   obtain ⟨x,xm,rfl⟩:=um
   have m:x∈normedMaterialSegmentBook S:=mem_iUnion.mpr ⟨k.val.1,xm.1⟩
   let z:K:=⟨x,sub m⟩
   exact ⟨z,m,law k.val.2 z xm.2⟩
end
end GenuineControlledDiskTaming
end


end

/- Source component Dec30ActualMarkedNondegenerateTriangleDiskChartJoinedV2; verified SHA256 85da5b82cc0b4ca6feb225a35333c0629e3e9ff5ddb889f81e3ea192aeecf619. -/
section
section
open Set Metric Topology
namespace GenuineControlledDiskTaming
noncomputable section

/-- Explicit standard closed planar triangle, retaining all three original
edges and three corners. -/
def stockStandardClosedTriangle:Set (ℝ×ℝ):=
 {z | 0≤z.1 ∧ 0≤z.2 ∧ z.1+z.2≤1}

def stockUnitPositiveSquare:Set (ℝ×ℝ):=
 {z | 0≤z.1 ∧ z.1≤1 ∧ 0≤z.2 ∧ z.2≤1}

def stockSquareToTriangle(z:ℝ×ℝ):ℝ×ℝ:=
 (min z.1 (1-z.2),z.2/2+max 0 ((z.1+z.2-1)/2))

theorem stockSquareToTriangle_lower(z:ℝ×ℝ)(h:z.1+z.2≤1):
 stockSquareToTriangle z=(z.1,z.2/2):=by
 unfold stockSquareToTriangle
 rw [min_eq_left (by linarith),max_eq_left (by linarith),add_zero]

theorem stockSquareToTriangle_upper(z:ℝ×ℝ)(h:1≤z.1+z.2):
 stockSquareToTriangle z=(1-z.2,z.1/2+z.2-1/2):=by
 unfold stockSquareToTriangle
 rw [min_eq_right (by linarith),max_eq_right (by linarith)]
 congr 1;ring

theorem stock_square_to_triangle_continuous:Continuous stockSquareToTriangle:=by
 unfold stockSquareToTriangle;fun_prop

theorem stock_square_to_triangle_maps_square:
 MapsTo stockSquareToTriangle stockUnitPositiveSquare stockStandardClosedTriangle:=by
 intro z zm
 change 0≤z.1∧z.1≤1∧0≤z.2∧z.2≤1 at zm
 by_cases h:z.1+z.2≤1
 · rw [stockSquareToTriangle_lower z h]
   change 0≤z.1∧0≤z.2/2∧z.1+z.2/2≤1
   exact ⟨zm.1,by linarith [zm.2.2.1],by linarith [zm.2.2.1]⟩
 · have g:1≤z.1+z.2:=le_of_lt (lt_of_not_ge h)
   rw [stockSquareToTriangle_upper z g]
   change 0≤1-z.2∧0≤z.1/2+z.2-1/2∧(1-z.2)+(z.1/2+z.2-1/2)≤1
   exact ⟨by linarith [zm.2.2.2],by linarith [zm.2.2.1],by linarith [zm.2.1]⟩

theorem stock_square_to_triangle_injective_on_square:
 InjOn stockSquareToTriangle stockUnitPositiveSquare:=by
 intro z zm w wm eq
 change 0≤z.1∧z.1≤1∧0≤z.2∧z.2≤1 at zm
 change 0≤w.1∧w.1≤1∧0≤w.2∧w.2≤1 at wm
 by_cases hz:z.1+z.2≤1 <;> by_cases hw:w.1+w.2≤1
 · rw [stockSquareToTriangle_lower z hz,stockSquareToTriangle_lower w hw,Prod.mk.injEq] at eq
   exact Prod.ext eq.1 (by linarith [eq.2])
 · have hw':1≤w.1+w.2:=le_of_lt (lt_of_not_ge hw)
   rw [stockSquareToTriangle_lower z hz,stockSquareToTriangle_upper w hw',Prod.mk.injEq] at eq
   have e:w.1+w.2=1:=by linarith [eq.1,eq.2]
   exact False.elim (hw (by linarith [e]))
 · have hz':1≤z.1+z.2:=le_of_lt (lt_of_not_ge hz)
   rw [stockSquareToTriangle_upper z hz',stockSquareToTriangle_lower w hw,Prod.mk.injEq] at eq
   have e:z.1+z.2=1:=by linarith [eq.1,eq.2]
   exact False.elim (hz (by linarith [e]))
 · have hz':1≤z.1+z.2:=le_of_lt (lt_of_not_ge hz)
   have hw':1≤w.1+w.2:=le_of_lt (lt_of_not_ge hw)
   rw [stockSquareToTriangle_upper z hz',stockSquareToTriangle_upper w hw',Prod.mk.injEq] at eq
   exact Prod.ext (by linarith [eq.1,eq.2]) (by linarith [eq.1])

theorem stock_square_to_triangle_exact_image:
 stockSquareToTriangle '' stockUnitPositiveSquare=stockStandardClosedTriangle:=by
 apply subset_antisymm (image_subset_iff.mpr stock_square_to_triangle_maps_square)
 intro z zm
 change 0≤z.1∧0≤z.2∧z.1+z.2≤1 at zm
 by_cases h:z.1+2*z.2≤1
 · let w:ℝ×ℝ:=(z.1,2*z.2)
   have wm:w∈stockUnitPositiveSquare:=by
     change 0≤z.1∧z.1≤1∧0≤2*z.2∧2*z.2≤1
     exact ⟨zm.1,by linarith [zm.2.1,zm.2.2],by linarith [zm.2.1],by linarith [zm.1]⟩
   refine ⟨w,wm,?_⟩
   rw [stockSquareToTriangle_lower w (by exact h)]
   apply Prod.ext <;> dsimp [w] <;> ring
 · have h':1≤z.1+2*z.2:=le_of_lt (lt_of_not_ge h)
   let w:ℝ×ℝ:=(2*z.1+2*z.2-1,1-z.1)
   have wm:w∈stockUnitPositiveSquare:=by
     change 0≤2*z.1+2*z.2-1∧2*z.1+2*z.2-1≤1∧0≤1-z.1∧1-z.1≤1
     exact ⟨by linarith [zm.1],by linarith [zm.2.2],by linarith [zm.2.1,zm.2.2],by linarith [zm.1]⟩
   refine ⟨w,wm,?_⟩
   rw [stockSquareToTriangle_upper w (by dsimp [w];linarith)]
   apply Prod.ext <;> dsimp [w] <;> ring

theorem stock_square_to_triangle_exact_boundary_label(z:ℝ×ℝ)(zm:z∈stockUnitPositiveSquare):
 let w:=stockSquareToTriangle z
 (w.1=0∨w.2=0∨w.1+w.2=1) ↔ (z.1=0∨z.1=1∨z.2=0∨z.2=1):=by
 dsimp only
 change 0≤z.1∧z.1≤1∧0≤z.2∧z.2≤1 at zm
 by_cases h:z.1+z.2≤1
 · rw [stockSquareToTriangle_lower z h]
   constructor
   · rintro (a|a|a)
     · exact Or.inl a
     · exact Or.inr (Or.inr (Or.inl (by linarith)))
     · exact Or.inr (Or.inl (by linarith [zm.2.2.1]))
   · rintro (a|a|a|a)
     · exact Or.inl a
     · right;left;linarith [zm.2.2.1]
     · right;left;linarith
     · left;linarith [zm.1]
 · have h':1≤z.1+z.2:=le_of_lt (lt_of_not_ge h)
   rw [stockSquareToTriangle_upper z h']
   constructor
   · rintro (a|a|a)
     · right;right;right;linarith
     · right;right;left;linarith [zm.2.2.1]
     · right;left;linarith
   · rintro (a|a|a|a)
     · left;linarith [zm.2.2.2]
     · right;right;linarith
     · right;left;linarith [zm.2.1]
     · left;linarith

theorem stock_standard_triangle_and_positive_square_are_closed_convex:
 (IsClosed stockStandardClosedTriangle ∧ Convex ℝ stockStandardClosedTriangle) ∧
 (IsClosed stockUnitPositiveSquare ∧ Convex ℝ stockUnitPositiveSquare):=by
 have first:Continuous (fun z:ℝ×ℝ=>z.1):=continuous_fst
 have second:Continuous (fun z:ℝ×ℝ=>z.2):=continuous_snd
 have total:Continuous (fun z:ℝ×ℝ=>z.1+z.2):=first.add second
 constructor
 · refine ⟨?_,?_⟩
   · show IsClosed ({z:ℝ×ℝ|0≤z.1}∩({z|0≤z.2}∩{z|z.1+z.2≤1}))
     exact (isClosed_le continuous_const first).inter ((isClosed_le continuous_const second).inter (isClosed_le total continuous_const))
   · intro a ha b hb s t hs ht sum
     change 0≤a.1∧0≤a.2∧a.1+a.2≤1 at ha
     change 0≤b.1∧0≤b.2∧b.1+b.2≤1 at hb
     change 0≤ s*a.1+t*b.1∧0≤ s*a.2+t*b.2∧s*a.1+t*b.1+(s*a.2+t*b.2)≤1
     refine ⟨add_nonneg (mul_nonneg hs ha.1) (mul_nonneg ht hb.1),add_nonneg (mul_nonneg hs ha.2.1) (mul_nonneg ht hb.2.1),?_⟩
     nlinarith only [mul_le_mul_of_nonneg_left ha.2.2 hs,mul_le_mul_of_nonneg_left hb.2.2 ht,sum]
 · refine ⟨?_,?_⟩
   · show IsClosed ({z:ℝ×ℝ|0≤z.1}∩({z|z.1≤1}∩({z|0≤z.2}∩{z|z.2≤1})))
     exact (isClosed_le continuous_const first).inter ((isClosed_le first continuous_const).inter ((isClosed_le continuous_const second).inter (isClosed_le second continuous_const)))
   · intro a ha b hb s t hs ht sum
     change 0≤a.1∧a.1≤1∧0≤a.2∧a.2≤1 at ha
     change 0≤b.1∧b.1≤1∧0≤b.2∧b.2≤1 at hb
     change 0≤ s*a.1+t*b.1∧s*a.1+t*b.1≤1∧0≤ s*a.2+t*b.2∧s*a.2+t*b.2≤1
     refine ⟨add_nonneg (mul_nonneg hs ha.1) (mul_nonneg ht hb.1),?_,add_nonneg (mul_nonneg hs ha.2.2.1) (mul_nonneg ht hb.2.2.1),?_⟩
     · nlinarith only [mul_le_mul_of_nonneg_left ha.2.1 hs,mul_le_mul_of_nonneg_left hb.2.1 ht,sum]
     · nlinarith only [mul_le_mul_of_nonneg_left ha.2.2.2 hs,mul_le_mul_of_nonneg_left hb.2.2.2 ht,sum]

end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Every actual interior point allows the same open scalar perturbation
of either raw coordinate, with the other coordinate held exactly fixed. -/
theorem stock_raw_coordinate_perturbation_preserves_membership_in_any_region_from_its_actual_interior
 (S:Set (ℝ×ℝ))(z:ℝ×ℝ)(zi:z∈interior S):
 ∃r:ℝ,0<r ∧ ∀t:ℝ,|t|<r→
   (z.1+t,z.2)∈S ∧ (z.1,z.2+t)∈S:=by
 obtain ⟨r,rp,sub⟩:=Metric.isOpen_iff.mp isOpen_interior z zi
 refine ⟨r,rp,?_⟩
 intro t ht
 constructor
 · apply interior_subset (sub _)
   rw [mem_ball,dist_eq_norm]
   change max ‖z.1+t-z.1‖ ‖z.2-z.2‖<r
   rw [show z.1+t-z.1=t by ring,sub_self,norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs]
   exact ht
 · apply interior_subset (sub _)
   rw [mem_ball,dist_eq_norm]
   change max ‖z.1-z.1‖ ‖z.2+t-z.2‖<r
   rw [show z.2+t-z.2=t by ring,sub_self,norm_zero,max_eq_right (norm_nonneg _),Real.norm_eq_abs]
   exact ht

theorem stock_standard_triangle_interior_exact:
 interior stockStandardClosedTriangle={z|0<z.1∧0<z.2∧z.1+z.2<1}:=by
 ext z;constructor
 · intro h
   obtain ⟨r,rp,act⟩:=stock_raw_coordinate_perturbation_preserves_membership_in_any_region_from_its_actual_interior stockStandardClosedTriangle z h
   have hn:|-(r/2)|<r:=by rw [abs_neg,abs_of_pos (by linarith:0<r/2)];linarith
   have hp:|r/2|<r:=by rw [abs_of_pos (by linarith:0<r/2)];linarith
   have a:0≤z.1-r/2:=by simpa [sub_eq_add_neg] using (act (-(r/2)) hn).1.1
   have b:0≤z.2-r/2:=by simpa [sub_eq_add_neg] using (act (-(r/2)) hn).2.2.1
   have c:z.1+r/2+z.2≤1:=(act (r/2) hp).1.2.2
   exact ⟨by linarith,by linarith,by linarith⟩
 · intro h
   let U:Set (ℝ×ℝ):={z|0<z.1∧0<z.2∧z.1+z.2<1}
   have op:IsOpen U:=by
     show IsOpen ({z:ℝ×ℝ|0<z.1}∩({z|0<z.2}∩{z|z.1+z.2<1}))
     exact (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
   have sub:U⊆stockStandardClosedTriangle:=fun _ h=>⟨h.1.le,h.2.1.le,h.2.2.le⟩
   exact interior_maximal sub op h

theorem stock_positive_square_interior_exact:
 interior stockUnitPositiveSquare={z|0<z.1∧z.1<1∧0<z.2∧z.2<1}:=by
 ext z;constructor
 · intro h
   obtain ⟨r,rp,act⟩:=stock_raw_coordinate_perturbation_preserves_membership_in_any_region_from_its_actual_interior stockUnitPositiveSquare z h
   have hn:|-(r/2)|<r:=by rw [abs_neg,abs_of_pos (by linarith:0<r/2)];linarith
   have hp:|r/2|<r:=by rw [abs_of_pos (by linarith:0<r/2)];linarith
   have a:0≤z.1-r/2:=by simpa [sub_eq_add_neg] using (act (-(r/2)) hn).1.1
   have b:0≤z.2-r/2:=by simpa [sub_eq_add_neg] using (act (-(r/2)) hn).2.2.2.1
   have c:z.1+r/2≤1:=(act (r/2) hp).1.2.1
   have d:z.2+r/2≤1:=(act (r/2) hp).2.2.2.2
   exact ⟨by linarith,by linarith,by linarith,by linarith⟩
 · intro h
   let U:Set (ℝ×ℝ):={z|0<z.1∧z.1<1∧0<z.2∧z.2<1}
   have op:IsOpen U:=by
     show IsOpen ({z:ℝ×ℝ|0<z.1}∩({z|z.1<1}∩({z|0<z.2}∩{z|z.2<1})))
     exact (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_fst continuous_const).inter ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)))
   have sub:U⊆stockUnitPositiveSquare:=fun _ h=>⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩
   exact interior_maximal sub op h

theorem stock_standard_triangle_frontier_exact_on_its_actual_points
 (z:ℝ×ℝ)(zm:z∈stockStandardClosedTriangle):
 z∈frontier stockStandardClosedTriangle ↔ z.1=0∨z.2=0∨z.1+z.2=1:=by
 rw [frontier,stock_standard_triangle_and_positive_square_are_closed_convex.1.1.closure_eq,stock_standard_triangle_interior_exact]
 change (z∈stockStandardClosedTriangle∧¬(0<z.1∧0<z.2∧z.1+z.2<1)) ↔ _
 rw [and_iff_right zm]
 change 0≤z.1∧0≤z.2∧z.1+z.2≤1 at zm
 constructor
 · intro h
   by_cases a:z.1=0
   · exact Or.inl a
   by_cases b:z.2=0
   · exact Or.inr (Or.inl b)
   by_cases c:z.1+z.2=1
   · exact Or.inr (Or.inr c)
   exact False.elim (h ⟨lt_of_le_of_ne zm.1 (fun e=>a e.symm),lt_of_le_of_ne zm.2.1 (fun e=>b e.symm),lt_of_le_of_ne zm.2.2 c⟩)
 · rintro (a|a|a) h
   · linarith [h.1]
   · linarith [h.2.1]
   · linarith [h.2.2]

theorem stock_positive_square_frontier_exact_on_its_actual_points
 (z:ℝ×ℝ)(zm:z∈stockUnitPositiveSquare):
 z∈frontier stockUnitPositiveSquare ↔ z.1=0∨z.1=1∨z.2=0∨z.2=1:=by
 rw [frontier,stock_standard_triangle_and_positive_square_are_closed_convex.2.1.closure_eq,stock_positive_square_interior_exact]
 change (z∈stockUnitPositiveSquare∧¬(0<z.1∧z.1<1∧0<z.2∧z.2<1)) ↔ _
 rw [and_iff_right zm]
 change 0≤z.1∧z.1≤1∧0≤z.2∧z.2≤1 at zm
 constructor
 · intro h
   by_cases a:z.1=0
   · exact Or.inl a
   by_cases b:z.1=1
   · exact Or.inr (Or.inl b)
   by_cases c:z.2=0
   · exact Or.inr (Or.inr (Or.inl c))
   by_cases d:z.2=1
   · exact Or.inr (Or.inr (Or.inr d))
   exact False.elim (h ⟨lt_of_le_of_ne zm.1 (fun e=>a e.symm),lt_of_le_of_ne zm.2.1 b,lt_of_le_of_ne zm.2.2.1 (fun e=>c e.symm),lt_of_le_of_ne zm.2.2.2 d⟩)
 · rintro (a|a|a|a) h
   · linarith [h.1]
   · linarith [h.2.1]
   · linarith [h.2.2.1]
   · linarith [h.2.2.2]

/-- The actual closed positive square is exactly mapped onto the
closed triangle, with faithful whole boundary labels and two
explicit genuine closed convex affine branches. -/
theorem stock_positive_square_has_exact_marked_finite_affine_chart_onto_standard_triangle:
 let K:=stockUnitPositiveSquare
 ∃F:C(K,ℝ×ℝ),Function.Injective F∧range F=stockStandardClosedTriangle∧
  (∀z:K,F z∈frontier stockStandardClosedTriangle↔z.val∈frontier K)∧
  ∃n:ℕ,∃Q:Fin n→Set (ℝ×ℝ),∃A:Fin n→(ℝ×ℝ)→ᵃ[ℝ](ℝ×ℝ),
    K=⋃i,Q i∧(∀i,IsClosed (Q i)∧Convex ℝ (Q i))∧
    ∀i,∀z:K,z.val∈Q i→F z=A i z.val:=by
 classical
 dsimp only
 let K:=stockUnitPositiveSquare
 let F:C(K,ℝ×ℝ):=⟨fun z=>stockSquareToTriangle z.val,stock_square_to_triangle_continuous.comp continuous_subtype_val⟩
 have fi:Function.Injective F:=by intro x y e;exact Subtype.ext (stock_square_to_triangle_injective_on_square x.property y.property e)
 have fr:range F=stockStandardClosedTriangle:=by
   rw [←stock_square_to_triangle_exact_image]
   ext z;constructor
   · rintro ⟨x,rfl⟩;exact ⟨x.val,x.property,rfl⟩
   · rintro ⟨x,xm,rfl⟩;exact ⟨⟨x,xm⟩,rfl⟩
 have rim(z:K):F z∈frontier stockStandardClosedTriangle↔z.val∈frontier K:=by
   change stockSquareToTriangle z.val∈frontier stockStandardClosedTriangle↔z.val∈frontier K
   rw [stock_standard_triangle_frontier_exact_on_its_actual_points _ (stock_square_to_triangle_maps_square z.property),stock_positive_square_frontier_exact_on_its_actual_points _ z.property]
   exact stock_square_to_triangle_exact_boundary_label z.val z.property
 let X:(ℝ×ℝ)→ᵃ[ℝ]ℝ:=(LinearMap.fst ℝ ℝ ℝ).toAffineMap
 let Y:(ℝ×ℝ)→ᵃ[ℝ]ℝ:=(LinearMap.snd ℝ ℝ ℝ).toAffineMap
 let Const(c:ℝ):(ℝ×ℝ)→ᵃ[ℝ]ℝ:=AffineMap.const ℝ (ℝ×ℝ) c
 let Q:Fin 2→Set (ℝ×ℝ):=![K∩{z|z.1+z.2≤1},K∩{z|1≤z.1+z.2}]
 let A:Fin 2→(ℝ×ℝ)→ᵃ[ℝ](ℝ×ℝ):=![X.prod ((1/2:ℝ) • Y),(Const 1-Y).prod ((1/2:ℝ) • X+Y-Const (1/2))]
 refine ⟨F,fi,fr,rim,2,Q,A,?_,?_,?_⟩
 · ext z;constructor
   · intro zm;by_cases g:z.1+z.2≤1
     · exact mem_iUnion.mpr ⟨0,zm,g⟩
     · exact mem_iUnion.mpr ⟨1,zm,le_of_lt (lt_of_not_ge g)⟩
   · rintro h
     obtain ⟨i,im⟩:=mem_iUnion.mp h
     fin_cases i <;> exact im.1
 · intro i
   have kc:=stock_standard_triangle_and_positive_square_are_closed_convex.2
   have lin:(IsLinearMap ℝ (fun z:ℝ×ℝ=>z.1+z.2)):=(LinearMap.fst ℝ ℝ ℝ+LinearMap.snd ℝ ℝ ℝ).isLinear
   have c:Continuous (fun z:ℝ×ℝ=>z.1+z.2):=continuous_fst.add continuous_snd
   fin_cases i
   · exact ⟨kc.1.inter (isClosed_le c continuous_const),kc.2.inter (convex_halfSpace_le lin _)⟩
   · exact ⟨kc.1.inter (isClosed_le continuous_const c),kc.2.inter (convex_halfSpace_ge lin _)⟩
 · intro i z zm
   fin_cases i
   · change stockSquareToTriangle z.val=(A 0) z.val
     rw [stockSquareToTriangle_lower _ zm.2]
     ext <;> simp [A,X,Y,Const] <;> ring
   · change stockSquareToTriangle z.val=(A 1) z.val
     rw [stockSquareToTriangle_upper _ zm.2]
     ext <;> simp [A,X,Y,Const] <;> ring
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact finite-affine charts with marked actual ambient frontier
are invariant under arbitrary affine coordinate changes of their
whole finite-dimensional source and target spaces. Both closed
convex chart banks and their genuine affine readings are transported. -/
theorem every_exact_finite_affine_marked_stock_chart_transports_under_independent_genuine_ambient_affine_coordinate_equivalences
 {E V E' V':Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
 [NormedAddCommGroup E'][NormedSpace ℝ E'][FiniteDimensional ℝ E']
 [NormedAddCommGroup V'][NormedSpace ℝ V'][FiniteDimensional ℝ V']
 (K:Set E)(L:Set V)(S:E'≃ᵃ[ℝ]E)(T:V≃ᵃ[ℝ]V')
 (F:C(K,V))(fi:Function.Injective F)(fr:range F=L)
 (rim:∀x:K,F x∈frontier L↔x.val∈frontier K)
 (n:ℕ)(Q:Fin n→Set E)(A:Fin n→E→ᵃ[ℝ]V)
 (cover:K=⋃i,Q i)(banks:∀i,IsClosed (Q i)∧Convex ℝ (Q i))
 (read:∀i,∀x:K,x.val∈Q i→F x=A i x.val):
 let K':Set E':=S ⁻¹'K
 let L':Set V':=T '' L
 ∃G:C(K',V'),Function.Injective G∧range G=L'∧
  (∀x:K',G x∈frontier L'↔x.val∈frontier K')∧
  ∃Q':Fin n→Set E',∃A':Fin n→E'→ᵃ[ℝ]V',
    K'=⋃i,Q' i∧(∀i,IsClosed (Q' i)∧Convex ℝ (Q' i))∧
    ∀i,∀x:K',x.val∈Q' i→G x=A' i x.val:=by
 classical
 dsimp only
 let K':Set E':=S ⁻¹'K
 let L':Set V':=T '' L
 let s:E'≃ₜE:={toEquiv:=S.toEquiv,continuous_toFun:=S.continuous_of_finiteDimensional,continuous_invFun:=S.symm.continuous_of_finiteDimensional}
 let t:V≃ₜV':={toEquiv:=T.toEquiv,continuous_toFun:=T.continuous_of_finiteDimensional,continuous_invFun:=T.symm.continuous_of_finiteDimensional}
 let U:K'→K:=fun x=>⟨S x.val,x.property⟩
 have Ut:Continuous U:=(S.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
 have Ui:Function.Injective U:=by
   intro a b e;exact Subtype.ext (S.injective (congrArg Subtype.val e))
 have Us:Function.Surjective U:=by
   intro a
   have h:S (S.symm a.val)∈K:=by rw [S.apply_symm_apply];exact a.property
   refine ⟨⟨S.symm a.val,h⟩,Subtype.ext ?_⟩
   exact S.apply_symm_apply _
 let G:C(K',V'):=⟨fun x=>T (F (U x)),T.continuous_of_finiteDimensional.comp (F.continuous.comp Ut)⟩
 have Gi:Function.Injective G:=T.injective.comp (fi.comp Ui)
 have Gr:range G=L':=by
   ext z;constructor
   · rintro ⟨x,rfl⟩;exact ⟨F (U x),fr ▸ mem_range_self (U x),rfl⟩
   · rintro ⟨y,ym,rfl⟩
     obtain ⟨a,ae⟩:=show y∈range F by rwa [fr]
     obtain ⟨b,be⟩:=Us a
     refine ⟨b,?_⟩;change T (F (U b))=T y;rw [be,ae]
 have dom:K'=s.symm '' K:=by
   ext z;constructor
   · intro h;exact ⟨S z,h,S.symm_apply_apply _⟩
   · rintro ⟨y,ym,rfl⟩;change S (S.symm y)∈K;rw [S.apply_symm_apply];exact ym
 have rimDom(x:E'):x∈frontier K'↔S x∈frontier K:=by
   rw [dom,←s.symm.image_frontier]
   constructor
   · rintro ⟨y,ym,eq⟩
     have e:S x=y:=by rw [←eq];exact S.apply_symm_apply _
     rwa [e]
   · intro h;exact ⟨S x,h,S.symm_apply_apply _⟩
 have rimCod(y:V):T y∈frontier L'↔y∈frontier L:=by
   change t y∈frontier (t '' L) ↔ _
   rw [←t.image_frontier]
   constructor
   · rintro ⟨z,zm,e⟩;exact t.injective e ▸ zm
   · intro h;exact ⟨y,h,rfl⟩
 refine ⟨G,Gi,Gr,?_,fun i=>S ⁻¹'Q i,fun i=>T.toAffineMap.comp ((A i).comp S.toAffineMap),?_,?_,?_⟩
 · intro x
   change T (F (U x))∈frontier L'↔x.val∈frontier K'
   exact (rimCod (F (U x))).trans ((rim (U x)).trans (rimDom x.val).symm)
 · have q:=congrArg (fun C:Set E=>S ⁻¹'C) cover
   rw [preimage_iUnion] at q
   exact q
 · intro i
   exact ⟨(banks i).1.preimage S.continuous_of_finiteDimensional,(banks i).2.affine_preimage S.toAffineMap⟩
 · intro i x xm
   change T (F (U x))=T (A i (S x.val))
   rw [read i (U x) xm]
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

def stockStandardTriangleVertices:Fin 3→(ℝ×ℝ):=![(0,0),(1,0),(0,1)]

theorem stock_standard_closed_triangle_is_exact_convex_hull_of_its_three_actual_named_vertices:
 stockStandardClosedTriangle=convexHull ℝ (range stockStandardTriangleVertices):=by
 apply subset_antisymm ?_ (convexHull_min ?_ stock_standard_triangle_and_positive_square_are_closed_convex.1.2)
 · intro z zm
   change 0≤z.1∧0≤z.2∧z.1+z.2≤1 at zm
   let w:Fin 3→ℝ:=![1-z.1-z.2,z.1,z.2]
   have sum:∑ i:Fin 3,w i=1:=by rw [Fin.sum_univ_three];simp [w] <;> ring
   have nonneg:∀i∈(Finset.univ:Finset (Fin 3)),0≤w i:=by
     intro i _
     fin_cases i <;> simp [w] <;> linarith [zm.1,zm.2.1,zm.2.2]
   have h:∑ i:Fin 3,w i • stockStandardTriangleVertices i∈convexHull ℝ (range stockStandardTriangleVertices):=
     (convex_convexHull ℝ _).sum_mem nonneg sum (fun i _=>subset_convexHull ℝ _ ⟨i,rfl⟩)
   have eq:(∑ i:Fin 3,w i • stockStandardTriangleVertices i)=z:=by
     rw [Fin.sum_univ_three]
     apply Prod.ext <;> simp [w,stockStandardTriangleVertices]
   rwa [eq] at h
 · rintro z ⟨i,rfl⟩
   fin_cases i <;> norm_num [stockStandardTriangleVertices,stockStandardClosedTriangle]

/-- Every actual affine basis of three points has the canonical
ambient affine equivalence carrying the three standard coordinate
vertices onto its own named vertices, and the entire convex hull
onto its actual closed triangle. -/
theorem every_real_affine_basis_triangle_has_one_exact_ambient_affine_coordinate_equivalence_from_the_standard_closed_triangle
 {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
 (B:AffineBasis (Fin 3) ℝ V):
 ∃T:(ℝ×ℝ)≃ᵃ[ℝ]V,
   (∀i,T (stockStandardTriangleVertices i)=B i)∧
   T '' stockStandardClosedTriangle=convexHull ℝ (range B):=by
 classical
 let Z:V→ᵃ[ℝ](ℝ×ℝ):=(B.coord 1).prod (B.coord 2)
 have zi:Function.Injective Z:=by
   intro x y e
   have e1:B.coord 1 x=B.coord 1 y:=congrArg Prod.fst e
   have e2:B.coord 2 x=B.coord 2 y:=congrArg Prod.snd e
   have sx:=B.sum_coord_apply_eq_one x
   have sy:=B.sum_coord_apply_eq_one y
   rw [Fin.sum_univ_three] at sx sy
   apply B.ext_elem
   intro i
   fin_cases i
   · change B.coord 0 x=B.coord 0 y
     linarith
   · exact e1
   · exact e2
 have zs:Function.Surjective Z:=by
   intro z
   let w:Fin 3→ℝ:=![1-z.1-z.2,z.1,z.2]
   have sum:∑ i:Fin 3,w i=1:=by rw [Fin.sum_univ_three];simp [w] <;>ring
   let y:V:=Finset.univ.affineCombination ℝ B w
   refine ⟨y,Prod.ext ?_ ?_⟩
   · change B.coord 1 y=z.1
     simpa [y,w] using B.coord_apply_combination_of_mem (i:=1) (Finset.mem_univ (1:Fin 3)) sum
   · change B.coord 2 y=z.2
     simpa [y,w] using B.coord_apply_combination_of_mem (i:=2) (Finset.mem_univ (2:Fin 3)) sum
 let U:V≃ᵃ[ℝ](ℝ×ℝ):=AffineEquiv.ofBijective ⟨zi,zs⟩
 let T:=U.symm
 have named(i:Fin 3):T (stockStandardTriangleVertices i)=B i:=by
   apply U.injective
   rw [U.apply_symm_apply]
   change stockStandardTriangleVertices i=Z (B i)
   fin_cases i <;> simp [stockStandardTriangleVertices,Z,AffineBasis.coord_apply]
 refine ⟨T,named,?_⟩
 rw [stock_standard_closed_triangle_is_exact_convex_hull_of_its_three_actual_named_vertices]
 change T.toAffineMap '' convexHull ℝ (range stockStandardTriangleVertices)=convexHull ℝ (range B)
 rw [T.toAffineMap.image_convexHull]
 congr 1
 ext z;constructor
 · rintro ⟨_,⟨i,rfl⟩,rfl⟩;exact ⟨i,(named i).symm⟩
 · rintro ⟨i,rfl⟩;exact ⟨stockStandardTriangleVertices i,⟨i,rfl⟩,named i⟩

theorem actual_centered_raw_max_norm_unit_square_has_exact_affine_coordinate_equivalence_to_the_positive_square:
 ∃S:(ℝ×ℝ)≃ᵃ[ℝ](ℝ×ℝ),
  (∀z,S z=((z.1+1)/2,(z.2+1)/2))∧
  S ⁻¹' stockUnitPositiveSquare=closedBall (0:ℝ×ℝ) 1:=by
 let X:(ℝ×ℝ)→ᵃ[ℝ]ℝ:=(LinearMap.fst ℝ ℝ ℝ).toAffineMap
 let Y:(ℝ×ℝ)→ᵃ[ℝ]ℝ:=(LinearMap.snd ℝ ℝ ℝ).toAffineMap
 let C₀:(ℝ×ℝ)→ᵃ[ℝ]ℝ:=AffineMap.const ℝ (ℝ×ℝ) (1/2)
 let S₀:=((1/2:ℝ) • X+C₀).prod ((1/2:ℝ) • Y+C₀)
 have form(z:ℝ×ℝ):S₀ z=((z.1+1)/2,(z.2+1)/2):=by
   apply Prod.ext <;> simp [S₀,X,Y,C₀] <;>ring
 have bi:Function.Bijective S₀:=by
   constructor
   · intro x y e
     rw [form,form,Prod.mk.injEq] at e
     exact Prod.ext (by linarith [e.1]) (by linarith [e.2])
   · intro y
     refine ⟨(2*y.1-1,2*y.2-1),?_⟩
     rw [form];apply Prod.ext <;> dsimp <;>ring
 let S:(ℝ×ℝ)≃ᵃ[ℝ](ℝ×ℝ):=AffineEquiv.ofBijective bi
 refine ⟨S,form,?_⟩
 ext z
 change S₀ z∈stockUnitPositiveSquare↔z∈closedBall (0:ℝ×ℝ) 1
 rw [form,mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
 change (0≤(z.1+1)/2∧(z.1+1)/2≤1∧0≤(z.2+1)/2∧(z.2+1)/2≤1)↔
   ((-1≤z.1∧z.1≤1)∧(-1≤z.2∧z.2≤1))
 constructor
 · rintro ⟨a,b,c,d⟩;exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
 · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩;exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- In particular every actual nondegenerate affine-basis triangle
has a continuous faithful finite affine disk chart from the entire
centered raw closed unit square, with its exact entire triangle
frontier recognized by the square's actual outer frontier. -/
theorem every_real_affine_basis_triangle_has_one_exact_marked_finite_affine_centered_square_disk_chart
 {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
 (B:AffineBasis (Fin 3) ℝ V):
 let K:=closedBall (0:ℝ×ℝ) 1
 let L:=convexHull ℝ (range B)
 ∃G:C(K,V),Function.Injective G∧range G=L∧
  (∀x:K,G x∈frontier L↔x.val∈frontier K)∧
  ∃n:ℕ,∃Q:Fin n→Set (ℝ×ℝ),∃A:Fin n→(ℝ×ℝ)→ᵃ[ℝ]V,
    K=⋃i,Q i∧(∀i,IsClosed (Q i)∧Convex ℝ (Q i))∧
    ∀i,∀x:K,x.val∈Q i→G x=A i x.val:=by
 obtain ⟨S,_,dom⟩:=actual_centered_raw_max_norm_unit_square_has_exact_affine_coordinate_equivalence_to_the_positive_square
 obtain ⟨T,_,cod⟩:=every_real_affine_basis_triangle_has_one_exact_ambient_affine_coordinate_equivalence_from_the_standard_closed_triangle B
 obtain ⟨F,fi,fr,rim,n,Q,A,cov,banks,law⟩:=stock_positive_square_has_exact_marked_finite_affine_chart_onto_standard_triangle
 have h:=every_exact_finite_affine_marked_stock_chart_transports_under_independent_genuine_ambient_affine_coordinate_equivalences
   stockUnitPositiveSquare stockStandardClosedTriangle S T F fi fr rim n Q A cov banks law
 obtain ⟨G,gi,gr,gb,Q',A',qcov,qbanks,qread⟩:=h
 have z:∃G:C(S ⁻¹' stockUnitPositiveSquare,V),Function.Injective G∧range G=T '' stockStandardClosedTriangle∧
   (∀x:S ⁻¹' stockUnitPositiveSquare,G x∈frontier (T '' stockStandardClosedTriangle)↔x.val∈frontier (S ⁻¹' stockUnitPositiveSquare))∧
   ∃n:ℕ,∃Q:Fin n→Set (ℝ×ℝ),∃A:Fin n→(ℝ×ℝ)→ᵃ[ℝ]V,
    S ⁻¹' stockUnitPositiveSquare=⋃i,Q i∧(∀i,IsClosed (Q i)∧Convex ℝ (Q i))∧
    ∀i,∀x:S ⁻¹' stockUnitPositiveSquare,x.val∈Q i→G x=A i x.val:=
   ⟨G,gi,gr,gb,n,Q',A',qcov,qbanks,qread⟩
 dsimp only
 rw [←dom,←cod]
 exact z
end
end GenuineControlledDiskTaming
end

end

/- Source component Dec30GeneralFiniteAffineInverseAndCompositionJoinedV2; verified SHA256 8dd61669abababb8fe4928b9c9a289e7a06cb7b502212f39ddb9a711706ece7e. -/
section
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Faithfulness on a convex carrier alone is sufficient for an
affine left inverse on that entire carrier, even when the carrier
is lower-dimensional and the original ambient affine map is not
injective. The exact vector submodule consists of nonnegative
multiples of differences of two actual carrier points. No
relative interior or dimension assertion is required. -/
theorem every_affine_map_injective_on_a_nonempty_convex_set_has_one_global_affine_left_inverse_on_its_entire_original_set
 {E V:Type*}[AddCommGroup E][Module ℝ E][AddCommGroup V][Module ℝ V]
 (S:Set E)(sn:S.Nonempty)(cv:Convex ℝ S)(A:E→ᵃ[ℝ]V)(inj:InjOn A S):
 ∃B:V→ᵃ[ℝ]E,∀x∈S,B (A x)=x:=by
 classical
 obtain ⟨p,pm⟩:=sn
 let T:Set E:={z|∃t:ℝ,0≤t∧∃x∈S,∃y∈S,z=t • (x-y)}
 have tz:(0:E)∈T:=⟨0,le_rfl,p,pm,p,pm,by simp⟩
 have ta:∀x∈T,∀y∈T,x+y∈T:=by
   intro x xm y ym
   obtain ⟨s,sp,a,am,b,bm,rfl⟩:=xm
   obtain ⟨t,tp,c,cm,d,dm,rfl⟩:=ym
   by_cases zero:s+t=0
   · have sz:s=0:=by linarith
     have tz0:t=0:=by linarith
     simpa [sz,tz0] using tz
   have e:0<s+t:=lt_of_le_of_ne (add_nonneg sp tp) (fun h=>zero h.symm)
   let u:=s/(s+t)
   let v:=t/(s+t)
   have up:0≤u:=div_nonneg sp e.le
   have vp:0≤v:=div_nonneg tp e.le
   have uv:u+v=1:=by dsimp [u,v];rw [←add_div,div_self e.ne']
   have ac:u • a+v • c∈S:=cv am cm up vp uv
   have bd:u • b+v • d∈S:=cv bm dm up vp uv
   refine ⟨s+t,e.le,u • a+v • c,ac,u • b+v • d,bd,?_⟩
   have su:(s+t)*u=s:=by dsimp [u];field_simp [e.ne'] <;>ring
   have tv:(s+t)*v=t:=by dsimp [v];field_simp [e.ne'] <;>ring
   simp only [smul_sub,smul_add,smul_smul,su,tv]
   abel
 have ts:∀(c:ℝ),∀x∈T,c • x∈T:=by
   intro c x xm
   obtain ⟨t,tp,a,am,b,bm,rfl⟩:=xm
   by_cases cp:0≤c
   · exact ⟨c*t,mul_nonneg cp tp,a,am,b,bm,smul_smul c t _⟩
   · refine ⟨-(c*t),neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge cp) tp),b,bm,a,am,?_⟩
     rw [smul_smul,neg_smul,←smul_neg,neg_sub]
 let U:Submodule ℝ E:={carrier:=T,zero_mem':=tz,add_mem':=fun hx hy=>ta _ hx _ hy,smul_mem':=fun c _ hx=>ts c _ hx}
 let L:U→ₗ[ℝ]V:=A.linear.comp U.subtype
 have lk:LinearMap.ker L=⊥:=by
   apply LinearMap.ker_eq_bot.mpr
   intro x y e
   have z:L (x-y)=0:=by rw [map_sub,e,sub_self]
   have Tm:(x-y).val∈T:=(x-y).property
   obtain ⟨t,tp,a,am,b,bm,eq⟩:=Tm
   change A.linear (x-y).val=0 at z
   rw [eq,map_smul] at z
   have one:t=0∨A.linear (a-b)=0:=smul_eq_zero.mp z
   have zz:(x-y).val=0:=by
     rcases one with e0|e0
     · rw [eq,e0,zero_smul]
     · have h:A.linear (a-b)=A a-A b:=A.linearMap_vsub a b
       rw [e0] at h
       have e1:A a=A b:=sub_eq_zero.mp h.symm
       rw [eq,inj am bm e1,sub_self,smul_zero]
   have zz0:x-y=0:=Subtype.ext zz
   exact sub_eq_zero.mp zz0
 obtain ⟨M,lef⟩:=LinearMap.exists_leftInverse_of_injective L lk
 let P:V→ₗ[ℝ]E:=U.subtype.comp M
 let B:V→ᵃ[ℝ]E:=P.toAffineMap+AffineMap.const ℝ V (p-P (A p))
 refine ⟨B,?_⟩
 intro x xm
 have dx:x-p∈U:=⟨1,zero_le_one,x,xm,p,pm,by simp⟩
 let w:U:=⟨x-p,dx⟩
 have e:L w=A x-A p:=A.linearMap_vsub x p
 have left:M (L w)=w:=by
   exact congrArg (fun R:U→ₗ[ℝ]U=>R w) lef
 have out:P (A x-A p)=x-p:=by
   rw [←e]
   exact congrArg Subtype.val left
 change P (A x)+(p-P (A p))=x
 rw [map_sub] at out
 calc
   P (A x)+(p-P (A p))=(P (A x)-P (A p))+p:=by abel
   _=(x-p)+p:=by rw [out]
   _=x:=sub_add_cancel _ _
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A faithful finite closed convex affine drawing of a compact
set has a genuine continuous inverse admitting one finite closed
convex affine cover of the entire exact image. The original affine
maps need not be injective outside their own carriers. This
supports arbitrary-dimensional face changes and disk charts. -/
theorem every_faithful_finite_closed_convex_affine_drawing_of_a_compact_set_has_a_continuous_finite_affine_inverse_on_its_exact_whole_image
 {E V:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
 (K:Set E)(kc:IsCompact K)(F:C(K,V))(fi:Function.Injective F)
 (n:ℕ)(Q:Fin n→Set E)(A:Fin n→E→ᵃ[ℝ]V)(cov:K=⋃i,Q i)
 (closedconv:∀i,IsClosed (Q i)∧Convex ℝ (Q i))
 (on:∀i,∀x:K,x.val∈Q i→F x=A i x.val):
 let L:=range F
 ∃G:C(L,E),Function.Injective G∧range G=K∧
  (∀x:K,G ⟨F x,mem_range_self x⟩=x.val)∧
  (∀y:L,∃x:K,G y=x.val∧F x=y.val)∧
  ∃B:Fin n→V→ᵃ[ℝ]E,
    L=⋃i,A i '' Q i∧(∀i,IsClosed (A i '' Q i)∧Convex ℝ (A i '' Q i))∧
    ∀i,∀y:L,y.val∈A i '' Q i→G y=B i y.val:=by
 classical
 dsimp only
 let L:=range F
 let R(i:Fin n):Set V:=A i '' Q i
 have sub(i:Fin n):Q i⊆K:=by intro x xm;rw [cov];exact mem_iUnion.mpr ⟨i,xm⟩
 have cp(i:Fin n):IsCompact (Q i):=kc.of_isClosed_subset (closedconv i).1 (sub i)
 have ainj(i:Fin n):InjOn (A i) (Q i):=by
   intro x xm y ym e
   let u:K:=⟨x,sub i xm⟩
   let v:K:=⟨y,sub i ym⟩
   exact congrArg Subtype.val (fi ((on i u xm).trans (e.trans (on i v ym).symm)))
 have rc(i:Fin n):IsClosed (R i)∧Convex ℝ (R i):=
    ⟨((cp i).image (A i).continuous_of_finiteDimensional).isClosed,(closedconv i).2.affine_image (A i)⟩
 have rcov:L=⋃i,R i:=by
   ext y;constructor
   · rintro ⟨x,rfl⟩
     obtain ⟨i,im⟩:=mem_iUnion.mp (cov.le x.property)
     exact mem_iUnion.mpr ⟨i,x.val,im,(on i x im).symm⟩
   · intro h
     obtain ⟨i,x,xm,rfl⟩:=mem_iUnion.mp h
     exact ⟨⟨x,sub i xm⟩,on i ⟨x,sub i xm⟩ xm⟩
 have each(i:Fin n):∃B:V→ᵃ[ℝ]E,∀x∈Q i,B (A i x)=x:=by
   by_cases e:(Q i).Nonempty
   · exact every_affine_map_injective_on_a_nonempty_convex_set_has_one_global_affine_left_inverse_on_its_entire_original_set (Q i) e (closedconv i).2 (A i) (ainj i)
   · exact ⟨AffineMap.const ℝ V 0,fun x xm=>False.elim (e ⟨x,xm⟩)⟩
 choose B b using each
 let pre(y:L):K:=y.property.choose
 have pres(y:L):F (pre y)=y.val:=y.property.choose_spec
 let H(y:L):E:=(pre y).val
 have hon(i:Fin n)(y:L)(ym:y.val∈R i):H y=B i y.val:=by
   obtain ⟨x,xm,eq⟩:=ym
   let u:K:=⟨x,sub i xm⟩
   have e:pre y=u:=fi ((pres y).trans (eq.symm.trans (on i u xm).symm))
   change (pre y).val=B i y.val
   rw [e,←eq,b i x xm]
 have full:(⋃i,(Subtype.val:L→V) ⁻¹' R i)=univ:=by
   apply Set.eq_univ_of_forall
   intro y
   obtain ⟨i,ym⟩:=mem_iUnion.mp (rcov.le y.property)
   exact mem_iUnion.mpr ⟨i,ym⟩
 have hc:Continuous H:=(locallyFinite_of_finite (fun i=>(Subtype.val:L→V) ⁻¹' R i)).continuous full
   (fun i=>(rc i).1.preimage continuous_subtype_val)
   (fun i=>((B i).continuous_of_finiteDimensional.comp continuous_subtype_val).continuousOn.congr (fun y ym=>hon i y ym))
 let G:C(L,E):=⟨H,hc⟩
 have left(x:K):G ⟨F x,mem_range_self x⟩=x.val:=by
   change (pre ⟨F x,mem_range_self x⟩).val=x.val
   exact congrArg Subtype.val (fi (pres ⟨F x,mem_range_self x⟩))
 have rangeG:range G=K:=by
   ext x;constructor
   · rintro ⟨y,rfl⟩
     exact (pre y).property
   · intro xm
     let u:K:=⟨x,xm⟩
     exact ⟨⟨F u,mem_range_self u⟩,left u⟩
 have gi:Function.Injective G:=by
   intro x y e
   have h:pre x=pre y:=Subtype.ext e
   exact Subtype.ext ((pres x).symm.trans ((congrArg F h).trans (pres y)))
 exact ⟨G,gi,rangeG,left,fun y=>⟨pre y,rfl,pres y⟩,B,rcov,rc,hon⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact composition of finite closed convex affine drawings.
Refine each first-domain bank by the actual affine inverse images
of the second bank, including every lower-dimensional seam. This
is the genuine transfer of a spatial polygonal cap parametrization
to any separately supplied finite-affine material chart, rather
than an assertion of general existence of such charts. -/
theorem composing_two_genuine_finite_closed_convex_affine_drawings_with_image_in_the_second_stock_preserves_exact_finite_closed_convex_affine_cover
 {E V W I J:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
 [NormedAddCommGroup W][NormedSpace ℝ W][Finite I][Finite J]
 (K:Set E)(L:Set V)(Q:I→Set E)(R:J→Set V)
 (cover:K=⋃i,Q i)(coverL:L=⋃j,R j)
 (qc:∀i,IsClosed (Q i)∧Convex ℝ (Q i))(rc:∀j,IsClosed (R j)∧Convex ℝ (R j))
 (g:C(K,V))(maps:∀x:K,g x∈L)(A:I→E→ᵃ[ℝ]V)(ag:∀i,∀x:K,x.val∈Q i→ g x=A i x.val)
 (h:C(L,W))(B:J→V→ᵃ[ℝ]W)(bh:∀j,∀y:L,y.val∈R j→ h y=B j y.val):
 let F:C(K,W):=h.comp ⟨fun x=>⟨g x,maps x⟩,g.continuous.subtype_mk _⟩
 ∃S:(I×J)→Set E,∃C:(I×J)→E→ᵃ[ℝ]W,
   K=⋃i,S i∧(∀i,IsClosed (S i)∧Convex ℝ (S i))∧
   (∀i,∀x:K,x.val∈S i→F x=C i x.val)∧
   (Function.Injective g→Function.Injective h→Function.Injective F):=by
 classical
 dsimp only
 let F:C(K,W):=h.comp ⟨fun x=>⟨g x,maps x⟩,g.continuous.subtype_mk _⟩
 let S(k:I×J):Set E:=Q k.1∩(A k.1) ⁻¹' R k.2
 let C:(I×J)→E→ᵃ[ℝ]W:=fun k=>(B k.2).comp (A k.1)
 have book:K=⋃k,S k:=by
   ext x;constructor
   · intro xm
     obtain ⟨i,im⟩:=mem_iUnion.mp (cover ▸ xm)
     let y:K:=⟨x,xm⟩
     obtain ⟨j,jm⟩:=mem_iUnion.mp (coverL ▸ maps y)
     have eq:g y=A i x:=ag i y im
     have jm':A i x∈R j:=eq ▸ jm
     exact mem_iUnion.mpr ⟨(i,j),im,jm'⟩
   · intro m
     obtain ⟨k,km⟩:=mem_iUnion.mp m
     exact cover.symm ▸ mem_iUnion.mpr ⟨k.1,km.1⟩
 have cells(k:I×J):IsClosed (S k)∧Convex ℝ (S k):=
   ⟨(qc k.1).1.inter ((rc k.2).1.preimage (A k.1).continuous_of_finiteDimensional),
    (qc k.1).2.inter ((rc k.2).2.affine_preimage (A k.1))⟩
 refine ⟨S,C,book,cells,?_,?_⟩
 · intro k x xm
   have e:g x=A k.1 x.val:=ag k.1 x xm.1
   let y:L:=⟨g x,maps x⟩
   have h0:A k.1 x.val∈R k.2:=xm.2
   have ym0:g x∈R k.2:=e.symm ▸ h0
   have ym:y.val∈R k.2:=ym0
   change h y=B k.2 (A k.1 x.val)
   rw [bh k.2 y ym]
   exact congrArg (B k.2) e
 · intro gi hi x y eq
   exact gi (congrArg Subtype.val (hi eq))
end
end GenuineControlledDiskTaming
end

end

/- Source component Dec30ExactFiniteAffineReadingPredicateClosureV2; verified SHA256 fe86e9eb898aec244da274fd9de00b2be8af2c1bea7e5864941846efe4d3c966. -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact finite real affine readings on a given whole source region,
with every source carrier actually closed and convex. -/
def HasFiniteAffineReadings
 {E V:Type*}[TopologicalSpace E][AddCommGroup E][Module ℝ E]
 [TopologicalSpace V][AddCommGroup V][Module ℝ V]
 (K:Set E)(F:C(K,V)):Prop:=
 ∃n:ℕ,∃Q:Fin n→Set E,∃A:Fin n→E→ᵃ[ℝ]V,
   K=⋃i,Q i∧(∀i,IsClosed (Q i)∧Convex ℝ (Q i))∧
   ∀i,∀x:K,x.val∈Q i→F x=A i x.val

theorem finite_affine_readings_compose_on_their_exact_contained_whole_range
 {E V W:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
 [NormedAddCommGroup W][NormedSpace ℝ W]
 (K:Set E)(L:Set V)(F:C(K,V))(G:C(L,W))(maps:∀x:K,F x∈L)
 (f:HasFiniteAffineReadings K F)(g:HasFiniteAffineReadings L G):
 HasFiniteAffineReadings K (G.comp ⟨fun x=>⟨F x,maps x⟩,F.continuous.subtype_mk _⟩):=by
 obtain ⟨n,Q,A,cov,qc,on⟩:=f
 obtain ⟨m,R,B,book,rc,law⟩:=g
 obtain ⟨S,D,cover,sc,read,_⟩:=
   composing_two_genuine_finite_closed_convex_affine_drawings_with_image_in_the_second_stock_preserves_exact_finite_closed_convex_affine_cover
     K L Q R cov book qc rc F maps A on G B law
 let J:=Fin n×Fin m
 let k:=Fintype.card J
 let e:Fin k≃J:=(Fintype.equivFin J).symm
 refine ⟨k,fun i=>S (e i),fun i=>D (e i),?_,fun i=>sc (e i),fun i x xm=>read (e i) x xm⟩
 rw [cover]
 ext x;constructor
 · intro h
   obtain ⟨i,im⟩:=mem_iUnion.mp h
   obtain ⟨j,rfl⟩:=e.surjective i
   exact mem_iUnion.mpr ⟨j,im⟩
 · intro h
   obtain ⟨j,jm⟩:=mem_iUnion.mp h
   exact mem_iUnion.mpr ⟨e j,jm⟩

theorem finite_affine_readings_restrict_to_any_actual_finite_closed_convex_subregion_book
 {E V:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V]
 (K L:Set E)(sub:L⊆K)(F:C(K,V))(fin:HasFiniteAffineReadings K F)
 (m:ℕ)(R:Fin m→Set E)(book:L=⋃j,R j)(rc:∀j,IsClosed (R j)∧Convex ℝ (R j)):
 HasFiniteAffineReadings L ⟨fun x=>F ⟨x.val,sub x.property⟩,F.continuous.comp (continuous_subtype_val.subtype_mk _)⟩:=by
 obtain ⟨n,Q,A,cov,qc,on⟩:=fin
 let J:=Fin m×Fin n
 let S(j:J):Set E:=R j.1∩Q j.2
 let vals (j:J):E→ᵃ[ℝ]V:=A j.2
 have cover:L=⋃j,S j:=by
   ext x;constructor
   · intro xm
     obtain ⟨j,jm⟩:=mem_iUnion.mp (book.le xm)
     obtain ⟨i,im⟩:=mem_iUnion.mp (cov.le (sub xm))
     exact mem_iUnion.mpr ⟨(j,i),jm,im⟩
   · intro xm
     obtain ⟨j,jm⟩:=mem_iUnion.mp xm
     exact book.symm.le (mem_iUnion.mpr ⟨j.1,jm.1⟩)
 let k:=Fintype.card J
 let e:Fin k≃J:=(Fintype.equivFin J).symm
 refine ⟨k,fun i=>S (e i),fun i=>vals (e i),?_,fun i=>⟨(rc _).1.inter (qc _).1,(rc _).2.inter (qc _).2⟩,fun i x xm=>on (e i).2 ⟨x.val,sub x.property⟩ xm.2⟩
 rw [cover]
 ext x;constructor
 · intro h
   obtain ⟨i,im⟩:=mem_iUnion.mp h
   obtain ⟨j,rfl⟩:=e.surjective i
   exact mem_iUnion.mpr ⟨j,im⟩
 · intro h
   obtain ⟨j,jm⟩:=mem_iUnion.mp h
   exact mem_iUnion.mpr ⟨e j,jm⟩

/-- Full image inverse, preserving exact readouts and the old labels
without writing any extra coordinate convention into the target. -/
theorem finite_affine_readings_faithful_compact_inverse_on_exact_named_range
 {E V:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
 (K:Set E)(L:Set V)(kc:IsCompact K)(F:C(K,V))(fi:Function.Injective F)(rf:range F=L)
 (fin:HasFiniteAffineReadings K F):
 ∃G:C(L,E),Function.Injective G∧range G=K∧HasFiniteAffineReadings L G∧
  (∀x:K,∀y:L,y.val=F x→G y=x.val)∧(∀y:L,∃x:K,G y=x.val∧F x=y.val):=by
 obtain ⟨n,Q,A,cov,qc,on⟩:=fin
 obtain ⟨G,gi,rg,gle,ginv,B,bcov,bc,bon⟩:=
   every_faithful_finite_closed_convex_affine_drawing_of_a_compact_set_has_a_continuous_finite_affine_inverse_on_its_exact_whole_image K kc F fi n Q A cov qc on
 let L0:=range F
 let S:L→L0:=fun y=>⟨y.val,rf.symm.le y.property⟩
 have Sc:Continuous S:=continuous_subtype_val.subtype_mk _
 have si:Function.Injective S:=fun x y eq=>Subtype.ext (congrArg (fun z:L0=>z.val) eq)
 have ss:Function.Surjective S:=by intro y;exact ⟨⟨y.val,rf.le y.property⟩,Subtype.ext rfl⟩
 let H:C(L,E):=⟨fun y=>G (S y),G.continuous.comp Sc⟩
 have hrg:range H=K:=by
   change range (G ∘ S)=K
   rw [ss.range_comp G,rg]
 refine ⟨H,gi.comp si,hrg,⟨n,fun i=>A i '' Q i,B,rf.symm.trans bcov,bc,fun i y ym=>bon i (S y) ym⟩,?_,fun y=>ginv (S y)⟩
 intro x y eq
 have sy:S y=⟨F x,mem_range_self x⟩:=Subtype.ext eq
 exact (congrArg G sy).trans (gle x)
end
end GenuineControlledDiskTaming


end

/- Source component Dec30ExactRadialSpokeAndSurvivingGraphConnectivityFoundationsJoinedV3; verified SHA256 cc92c458466523c513603dfb114458c00c622e9c64ecc03e1b9eac121e30467f. -/
section

/- Exact independent source component draft-dec30-distinct-spherical-marks-exact-radial-spokes-intersections-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Distinct actual spherical marks at one positive radius give
genuine radial segments meeting only at the common center. Every
strictly intermediate label of a spoke is strictly inside the
original closed ball, and the sole sphere point on a spoke is its
original marked endpoint. -/
theorem every_two_distinct_marks_on_one_positive_norm_sphere_give_exact_radial_segments_meeting_only_at_the_common_center
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (c a b:E)(r:ℝ)(rp:0<r)(ar:dist a c=r)(br:dist b c=r)(ab:a≠b):
 segment ℝ c a∩segment ℝ c b=({c}:Set E)∧
 (∀x∈(segment ℝ c a),dist x c≤r)∧
 (∀x∈(segment ℝ c a),x≠a→dist x c<r):=by
 have read(z:E)(zr:dist z c=r)(t:ℝ)(tn:0≤t):
    dist (AffineMap.lineMap (k:=ℝ) c z t) c=t*r:=by
   rw [dist_eq_norm,AffineMap.lineMap_apply_module',add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg tn,←dist_eq_norm,zr]
 refine ⟨?_,?_,?_⟩
 · ext x;constructor
   · rintro ⟨xa,xb⟩
     rw [segment_eq_image_lineMap] at xa xb
     obtain ⟨s,sm,se⟩:=xa
     obtain ⟨t,tm,te⟩:=xb
     have equal:(s:ℝ)*r=t*r:=by rw [←read a ar s sm.1,←read b br t tm.1,se,te]
     have st:s=t:=mul_right_cancel₀ rp.ne' equal
     have e:AffineMap.lineMap (k:=ℝ) c a s=AffineMap.lineMap (k:=ℝ) c b s:=by rw [se,st,te]
     rw [mem_singleton_iff]
     by_cases z:s=0
     · rw [z,AffineMap.lineMap_apply_zero] at se
       exact se.symm
     · rw [AffineMap.lineMap_apply_module',AffineMap.lineMap_apply_module',add_right_cancel_iff] at e
       have q:a-c=b-c:=(smul_right_injective E z) e
       exact (ab (sub_left_injective q)).elim
   · rintro rfl
     exact ⟨left_mem_segment ℝ _ _,left_mem_segment ℝ _ _⟩
 · intro x xm
   rw [segment_eq_image_lineMap] at xm
   obtain ⟨t,tm,rfl⟩:=xm
   rw [read a ar t tm.1]
   exact mul_le_of_le_one_left rp.le tm.2
 · intro x xm ne
   rw [segment_eq_image_lineMap] at xm
   obtain ⟨t,tm,rfl⟩:=xm
   have lt:t<1:=lt_of_le_of_ne tm.2 (fun h=>ne (by rw [h,AffineMap.lineMap_apply_one]))
   rw [read a ar t tm.1]
   exact mul_lt_of_lt_one_left rp lt
end
end GenuineControlledDiskTaming


end

/- Exact independent source component draft-dec30-surviving-discrete-vertex-connectivity-gives-geometric-network-preconnected-v1.lean -/
section
open Set Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Connectivity of a surviving geometric graph is reduced to its
actual discrete surviving vertex reachability. Every exposed arc
piece must be preconnected and carry at least one surviving vertex;
every discrete adjacency must be witnessed by a true preconnected
piece carrying its two endpoint labels. The ambient space may be
arbitrary, and no common-point assumption across all pieces is used. -/
theorem every_geometric_network_covered_by_preconnected_pieces_attached_to_a_discretely_connected_family_of_genuine_surviving_vertex_labels_is_preconnected
 {X V I:Type*}[TopologicalSpace X]
 (K:Set X)(p:V→X)(P:I→Set X)
 (sub:∀i,P i⊆K)(conn:∀i,IsPreconnected (P i))
 (pm:∀v,p v∈K)(cover:∀x∈K,∃i v,x∈P i∧p v∈P i)
 (r:V→V→Prop)(join:∀v w,r v w→∃i,p v∈P i∧p w∈P i)
 (reach:∀v w,Relation.ReflTransGen r v w):
 IsPreconnected K:=by
 classical
 by_cases non:K.Nonempty
 · obtain ⟨x,xm⟩:=non
   obtain ⟨i,v,xp,vp⟩:=cover x xm
   let C:=connectedComponentIn K (p v)
   have vc:p v∈C:=mem_connectedComponentIn (pm v)
   have piece(i:I)(y:X)(yc:y∈C)(yp:y∈P i):P i⊆C:=by
     have eq:connectedComponentIn K y=C:=(connectedComponentIn_eq yc).symm
     exact eq ▸ (conn i).subset_connectedComponentIn yp (sub i)
   have all(v':V):p v'∈C:=by
     have h:=reach v v'
     induction h with
     | refl => exact vc
     | tail h hr ih =>
       obtain ⟨i,am,bm⟩:=join _ _ hr
       exact piece i _ ih am bm
   have whole:K⊆C:=by
     intro y ym
     obtain ⟨i,w,yp,wp⟩:=cover y ym
     exact piece i _ (all w) wp yp
   have eq:C=K:=subset_antisymm (connectedComponentIn_subset K (p v)) whole
   have cc:IsPreconnected C:=isPreconnected_connectedComponentIn
   exact eq ▸ cc
 · have eq:K=∅:=not_nonempty_iff_eq_empty.mp non
   rw [eq]
   exact isPreconnected_empty
end
end GenuineControlledDiskTaming


end

/- Exact independent source component draft-dec30-finite-unit-grid-survives-deletion-interior-cell-vertices-v1.lean -/
section
open Set 
namespace GenuineControlledDiskTaming
noncomputable section

/-- The actual horizontal/vertical grid remains discretely connected
after deleting ANY subset of the four vertices of one strictly
interior unit cell. Thus deleting the three vertices of a selected
triangular face cannot disconnect the surrounding graph. The whole
outer ring is retained and no unproved finite search is used. -/
theorem every_finite_rectangular_unit_grid_remains_discretely_connected_after_deleting_any_subset_of_one_strictly_interior_unit_cells_four_vertices
 (N i j : ℕ) (ip : 0 < i) (jp : 0 < j) (inb : i + 1 < N) (jnb : j + 1 < N)
 (Q:Set (ℕ×ℕ))(sub:∀q∈Q,(q.1=i∨q.1=i+1)∧(q.2=j∨q.2=j+1)):
 let V:={q:ℕ×ℕ//q.1≤N∧q.2≤N∧q∉Q}
 let r:V→V→Prop:=fun u v=>
  (u.val.2=v.val.2∧(u.val.1+1=v.val.1∨v.val.1+1=u.val.1))∨
  (u.val.1=v.val.1∧(u.val.2+1=v.val.2∨v.val.2+1=u.val.2))
 ∀u v:V,Relation.ReflTransGen r u v:=by
 classical
 dsimp only
 let V:={q:ℕ×ℕ//q.1≤N∧q.2≤N∧q∉Q}
 let r:V→V→Prop:=fun u v=>
  (u.val.2=v.val.2∧(u.val.1+1=v.val.1∨v.val.1+1=u.val.1))∨
  (u.val.1=v.val.1∧(u.val.2+1=v.val.2∨v.val.2+1=u.val.2))
 let safeX(x:ℕ):Prop:=x≠i∧x≠i+1
 let safeY(y:ℕ):Prop:=y≠j∧y≠j+1
 have x0:safeX 0:=⟨by omega,by omega⟩
 have y0:safeY 0:=⟨by omega,by omega⟩
 have notX(x y:ℕ)(h:safeX x):(x,y)∉Q:=by
   intro q;rcases (sub (x,y) q).1 with l|m
   · exact h.1 l
   · exact h.2 m
 have notY(x y:ℕ)(h:safeY y):(x,y)∉Q:=by
   intro q;rcases (sub (x,y) q).2 with l|m
   · exact h.1 l
   · exact h.2 m
 let vX(x y:ℕ)(hx:x≤N)(hy:y≤N)(s:safeX x):V:=⟨(x,y),hx,hy,notX x y s⟩
 let vY(x y:ℕ)(hx:x≤N)(hy:y≤N)(s:safeY y):V:=⟨(x,y),hx,hy,notY x y s⟩
 let o:V:=vX 0 0 (Nat.zero_le _) (Nat.zero_le _) x0
 have hor(y:ℕ)(hy:y≤N)(s:safeY y)(x:ℕ)(hx:x≤N):
   Relation.ReflTransGen r (vY x y hx hy s) (vY 0 y (Nat.zero_le _) hy s):=by
   induction x with
   | zero => exact Relation.ReflTransGen.refl
   | succ x ih =>
     have hx':x≤N:=by omega
     have adj:r (vY (x+1) y hx hy s) (vY x y hx' hy s):=Or.inl ⟨rfl,Or.inr rfl⟩
     exact (Relation.ReflTransGen.single adj).trans (ih hx')
 have ver(x:ℕ)(hx:x≤N)(s:safeX x)(y:ℕ)(hy:y≤N):
    Relation.ReflTransGen r (vX x y hx hy s) (vX x 0 hx (Nat.zero_le _) s):=by
   induction y with
   | zero => exact Relation.ReflTransGen.refl
   | succ y ih =>
     have hy':y≤N:=by omega
     have adj:r (vX x (y+1) hx hy s) (vX x y hx hy' s):=Or.inr ⟨rfl,Or.inr rfl⟩
     exact (Relation.ReflTransGen.single adj).trans (ih hy')
 have safeRow(x y:ℕ)(hx:x≤N)(hy:y≤N)(s:safeY y):Relation.ReflTransGen r (vY x y hx hy s) o:=
   (hor y hy s x hx).trans (ver 0 (Nat.zero_le _) x0 y hy)
 have safeCol(x y:ℕ)(hx:x≤N)(hy:y≤N)(s:safeX x):Relation.ReflTransGen r (vX x y hx hy s) o:=
   (ver x hx s y hy).trans (hor 0 (Nat.zero_le _) y0 x hx)
 have toOrigin(u:V):Relation.ReflTransGen r u o:=by
   rcases u with ⟨⟨x,y⟩,hx,hy,hQ⟩
   by_cases ys:safeY y
   · exact safeRow x y hx hy ys
   · by_cases xs:safeX x
     · exact safeCol x y hx hy xs
     · have leftOrRight:x=i∨x=i+1:=by simpa only [safeX,not_and_or,not_not] using xs
       rcases leftOrRight with l|k
       · have s:safeX (i-1):=⟨by omega,by omega⟩
         have le:i-1≤N:=by omega
         let w:=vX (i-1) y le hy s
         have adj:r (⟨(x,y),hx,hy,hQ⟩:V) w:=Or.inl ⟨rfl,Or.inr (by dsimp [w,vX];omega)⟩
         exact (Relation.ReflTransGen.single adj).trans (safeCol (i-1) y le hy s)
       · have s:safeX (i+2):=⟨by omega,by omega⟩
         have le:i+2≤N:=by omega
         let w:=vX (i+2) y le hy s
         have adj:r (⟨(x,y),hx,hy,hQ⟩:V) w:=Or.inl ⟨rfl,Or.inl (by dsimp [w,vX];omega)⟩
         exact (Relation.ReflTransGen.single adj).trans (safeCol (i+2) y le hy s)
 have symm(u v:V)(h:r u v):r v u:=by
   rcases h with a|b
   · exact Or.inl ⟨a.1.symm,a.2.symm⟩
   · exact Or.inr ⟨b.1.symm,b.2.symm⟩
 have rev(u v:V)(h:Relation.ReflTransGen r u v):Relation.ReflTransGen r v u:=by
   induction h with
   | refl=>exact Relation.ReflTransGen.refl
   | tail _ h ih=>exact (Relation.ReflTransGen.single (symm _ _ h)).trans ih
 intro u v
 exact (toOrigin u).trans (rev v o (toOrigin v))
end
end GenuineControlledDiskTaming


end

/- Exact independent source component draft-dec30-actual-raw-pair-exact-finite-signed-linear-norm-shelf-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- The actual raw coordinate pair has a finite signed linear norm
shelf, directly by the already verified spatial triple restricted to
its physical zero-height slice. No alternative norm or approximation. -/
def stockRawPairIntoSpatialTriple:RawCoordinatePair→L[ℝ]SpatialCoordinateTriple:=
 (ContinuousLinearMap.id ℝ RawCoordinatePair).prod (0:RawCoordinatePair→L[ℝ]ℝ)

def stockRawPairSignedNormReading(i:Fin 3×Bool):RawCoordinatePair→L[ℝ]ℝ:=
 (stockTripleSignedCoordinateReading i).comp stockRawPairIntoSpatialTriple

theorem actual_raw_coordinate_pair_max_norm_is_exactly_realized_by_the_finite_signed_linear_norm_shelf :
 (∀x i,stockRawPairSignedNormReading i x≤‖x‖)∧
 ∀x:RawCoordinatePair,∃i,stockRawPairSignedNormReading i x=‖x‖:=by
 have norm(x:RawCoordinatePair):‖stockRawPairIntoSpatialTriple x‖=‖x‖:=by
   change ‖(x,(0:ℝ))‖=‖x‖
   rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
 constructor
 · intro x i
   exact (actual_spatial_triple_max_norm_is_exactly_the_maximum_of_its_six_signed_linear_coordinate_readings.1 (stockRawPairIntoSpatialTriple x) i).trans (norm x).le
 · intro x
   obtain ⟨i,eq⟩:=actual_spatial_triple_max_norm_is_exactly_the_maximum_of_its_six_signed_linear_coordinate_readings.2 (stockRawPairIntoSpatialTriple x)
   exact ⟨i,eq.trans (norm x)⟩
end
end GenuineControlledDiskTaming


end




end

/- Source component Dec30ExactOpenSegmentAndEmbeddedBookPolygonalPathFoundationsJoinedV4; verified SHA256 100dd55db3641d12524fd2f8b4814f06603b771905dce0033186de66152ca08a. -/
section

/- Exact independent source component draft-dec30-open-preconnected-set-exact-finite-segment-chain-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Polylines are available inside every open ambient neighborhood of a
preconnected subset of a real normed vector space. The endpoint labels
are exact. No finite-dimensional assumption, polygon or affine input
path is supplied. This is the first purely planar graph-approximation
ingredient, independent of the earlier finite-contact cleanup. -/
theorem every_two_points_of_a_preconnected_set_inside_an_open_real_normed_neighborhood_can_be_joined_by_an_exact_finite_nondegenerate_segment_chain_inside_that_neighborhood
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (R U:Set E)(rc:IsPreconnected R)(uo:IsOpen U)(sub:R⊆U)
 (a b:E)(ar:a∈R)(br:b∈R)(ab:a≠b):
 ∃(n:ℕ),0<n∧∃v:Fin (n+1)→E,
  v 0=a∧v (Fin.last n)=b∧(∀i,v i∈U)∧
  ∀i:Fin n,v i.castSucc≠v i.succ∧segment ℝ (v i.castSucc) (v i.succ)⊆U:=by
 classical
 let G:SimpleGraph U:=
  {Adj:=fun x y=>x≠y∧segment ℝ x.val y.val⊆U
   symm:=⟨by intro x y h;exact ⟨h.1.symm,by rw [segment_symm];exact h.2⟩⟩
   loopless:=⟨fun x h=>h.1 rfl⟩}
 let A:Set E:={x|∃hx:x∈U,G.Reachable ⟨a,sub ar⟩ ⟨x,hx⟩}
 let B:Set E:={x|∃hx:x∈U,¬G.Reachable ⟨a,sub ar⟩ ⟨x,hx⟩}
 have step(x:E)(xu:x∈U)(r:ℝ)(rp:0<r)(rb:ball x r⊆U)(y:E)(ym:y∈ball x r):
      G.Reachable ⟨x,xu⟩ ⟨y,rb ym⟩:=by
   by_cases e:x=y
   · have k:(⟨x,xu⟩:U)=⟨y,rb ym⟩:=Subtype.ext e
     rw [k]
   · apply SimpleGraph.Adj.reachable
     refine ⟨fun h=>e (congrArg (fun z:U=>z.val) h),?_⟩
     exact ((convex_ball x r).segment_subset (mem_ball_self rp) ym).trans rb
 have ao:IsOpen A:=by
   apply Metric.isOpen_iff.mpr
   intro x xm
   obtain ⟨xu,ax⟩:=xm
   obtain ⟨r,rp,rb⟩:=Metric.isOpen_iff.mp uo x xu
   exact ⟨r,rp,fun y ym=>⟨rb ym,ax.trans (step x xu r rp rb y ym)⟩⟩
 have bo:IsOpen B:=by
   apply Metric.isOpen_iff.mpr
   intro x xm
   obtain ⟨xu,ax⟩:=xm
   obtain ⟨r,rp,rb⟩:=Metric.isOpen_iff.mp uo x xu
   exact ⟨r,rp,fun y ym=>⟨rb ym,fun ay=>ax (ay.trans (step x xu r rp rb y ym).symm)⟩⟩
 have cover:R⊆A∪B:=by
   intro x xm
   by_cases h:G.Reachable ⟨a,sub ar⟩ ⟨x,sub xm⟩
   · exact Or.inl ⟨sub xm,h⟩
   · exact Or.inr ⟨sub xm,h⟩
 have reach:G.Reachable ⟨a,sub ar⟩ ⟨b,sub br⟩:=by
   by_contra no
   have aa:a∈A:=⟨sub ar,SimpleGraph.Reachable.refl _⟩
   have bb:b∈B:=⟨sub br,no⟩
   obtain ⟨z,zr,zw⟩:=rc A B ao bo cover ⟨a,ar,aa⟩ ⟨b,br,bb⟩
   obtain ⟨az,bz⟩:=zw
   obtain ⟨zu,h⟩:=az
   obtain ⟨_,bad⟩:=bz
   exact bad h
 obtain ⟨w⟩:=reach
 have wp:0<w.length:=by
   by_contra! h
   have zero:w.length=0:=Nat.eq_zero_of_le_zero h
   have ze:w.getVert 0=⟨b,sub br⟩:=by rw [←zero];exact w.getVert_length
   exact ab (congrArg (fun z:U=>z.val) (w.getVert_zero.symm.trans ze))
 let v(i:Fin (w.length+1)):E:=(w.getVert i.val).val
 refine ⟨w.length,wp,v,?_,?_,fun i=>(w.getVert i.val).property,?_⟩
 · exact congrArg (fun z:U=>z.val) w.getVert_zero
 · exact congrArg (fun z:U=>z.val) w.getVert_length
 · intro i
   have adj:=w.adj_getVert_succ i.isLt
   exact ⟨fun eq=>adj.1 (Subtype.ext eq),adj.2⟩
end
end GenuineControlledDiskTaming


end

/- Exact independent source component draft-dec30-finite-embedded-segment-book-simple-discrete-route-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A preconnected route through a finite embedded straight segment
graph joins its named endpoint vertices by one genuine simple discrete
edge path. This replaces all possible loops without changing endpoint
labels or leaving the original segment book. -/
theorem every_preconnected_route_in_a_finite_embedded_segment_graph_between_two_distinct_named_vertices_contains_a_genuine_simple_discrete_edge_path_between_them
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (T:Finset (E×E))(V:Finset E)
 (ends:∀u∈T,u.1∈V∧u.2∈V)
 (off:∀u∈T,u.1≠u.2→Disjoint (openSegment ℝ u.1 u.2) (V:Set E))
 (cross:∀u∈T,∀v∈T,segment ℝ u.1 u.2=segment ℝ v.1 v.2∨
  segment ℝ u.1 u.2∩segment ℝ v.1 v.2⊆({u.1,u.2}:Set E)∩{v.1,v.2})
 (R:Set E)(rc:IsPreconnected R)(sub:R⊆normedMaterialSegmentBook T)
 (a b:E)(ar:a∈R)(br:b∈R)(av:a∈V)(bv:b∈V)(ab:a≠b):
 ∃(n:ℕ),0<n∧∃v:Fin (n+1)→E,
  v 0=a∧v (Fin.last n)=b∧Function.Injective v∧(∀i,v i∈V)∧
  ∀i:Fin n,(v i.castSucc,v i.succ)∈T∨(v i.succ,v i.castSucc)∈T:=by
 classical
 let G:SimpleGraph ↥V:=
  {Adj:=fun x y=>x≠y∧((x.val,y.val)∈T∨(y.val,x.val)∈T)
   symm:=⟨by intro x y h;exact ⟨h.1.symm,h.2.symm⟩⟩
   loopless:=⟨fun x h=>h.1 rfl⟩}
 let first:↥V:=⟨a,av⟩
 let last:↥V:=⟨b,bv⟩
 let L(u:↥T):↥V:=⟨u.val.1,(ends u.val u.property).1⟩
 let H(u:↥T):↥V:=⟨u.val.2,(ends u.val u.property).2⟩
 let seg(u:↥T):Set E:=segment ℝ u.val.1 u.val.2
 let good(u:↥T):Prop:=G.Reachable first (L u)
 let A:Set E:=⋃u:{u:↥T//good u},seg u.val
 let B:Set E:=⋃u:{u:↥T//¬good u},seg u.val
 have center(u:↥T):G.Reachable (L u) (H u):=by
   by_cases e:L u=H u
   · rw [e]
   · exact SimpleGraph.Adj.reachable (show G.Adj (L u) (H u) from ⟨e,Or.inl (show (u.val.1,u.val.2)∈T from u.property)⟩)
 have both(u:↥T):good u↔G.Reachable first (H u):=
   ⟨fun h=>h.trans (center u),fun h=>h.trans (center u).symm⟩
 have atEnd(u:↥T)(x:E)(xv:x∈V)(xs:x∈seg u):x=u.val.1∨x=u.val.2:=by
   by_contra! h
   by_cases eq:u.val.1=u.val.2
   · have k:x=u.val.1:=by simpa [seg,eq] using xs
     exact h.1 k
   · have xm:x∈openSegment ℝ u.val.1 u.val.2:=
       mem_openSegment_of_ne_left_right (fun k=>h.1 k.symm) (fun k=>h.2 k.symm) xs
     exact disjoint_left.mp (off u.val u.property eq) xm xv
 have vertex(u:↥T)(x:↥V)(xm:x.val∈seg u):good u↔G.Reachable first x:=by
   rcases atEnd u x.val x.property xm with e|e
   · have eq:x=L u:=Subtype.ext e
     rw [eq]
   · have eq:x=H u:=Subtype.ext e
     rw [eq]
     exact both u
 have comp(u:↥T):IsCompact (seg u):=by
   change IsCompact (segment ℝ u.val.1 u.val.2)
   rw [segment_eq_image_lineMap]
   have cm:Continuous (AffineMap.lineMap (k:=ℝ) u.val.1 u.val.2):=by
     change Continuous (fun t:ℝ=>t • (u.val.2-u.val.1)+u.val.1)
     fun_prop
   exact isCompact_Icc.image cm
 have ac:IsClosed A:=isClosed_iUnion_of_finite (fun u=>(comp u.val).isClosed)
 have bc:IsClosed B:=isClosed_iUnion_of_finite (fun u=>(comp u.val).isClosed)
 have separate:Disjoint A B:=by
   apply disjoint_left.mpr
   intro z za zb
   obtain ⟨u,zu⟩:=mem_iUnion.mp za
   obtain ⟨w,zw⟩:=mem_iUnion.mp zb
   have common:∃x:↥V,x.val∈seg u.val∧x.val∈seg w.val:=by
     rcases cross u.val.val u.val.property w.val.val w.val.property with same|meet
     · exact ⟨L u.val,left_mem_segment ℝ _ _,by change u.val.val.1∈segment ℝ w.val.val.1 w.val.val.2;rw [←same];exact left_mem_segment ℝ _ _⟩
     · have h:=meet ⟨zu,zw⟩
       have zv:z∈V:=by
         rcases mem_insert_iff.mp h.1 with e|e
         · rw [e];exact (ends u.val.val u.val.property).1
         · have eq:z=u.val.val.2:=mem_singleton_iff.mp e
           rw [eq];exact (ends u.val.val u.val.property).2
       exact ⟨⟨z,zv⟩,zu,zw⟩
   obtain ⟨x,xu,xw⟩:=common
   exact w.property ((vertex w.val x xw).mpr ((vertex u.val x xu).mp u.property))
 have cover:R⊆A∪B:=by
   intro x xm
   obtain ⟨u,xu⟩:=mem_iUnion.mp (sub xm)
   by_cases h:good u
   · exact Or.inl (mem_iUnion.mpr ⟨⟨u,h⟩,xu⟩)
   · exact Or.inr (mem_iUnion.mpr ⟨⟨u,h⟩,xu⟩)
 have aa:a∈A:=by
   obtain ⟨u,au⟩:=mem_iUnion.mp (sub ar)
   have gu:good u:=(vertex u first au).mpr (SimpleGraph.Reachable.refl _)
   exact mem_iUnion.mpr ⟨⟨u,gu⟩,au⟩
 have reach:G.Reachable first last:=by
   by_contra no
   obtain ⟨u,bu⟩:=mem_iUnion.mp (sub br)
   have ng:¬good u:=fun h=>no ((vertex u last bu).mp h)
   have bb:b∈B:=mem_iUnion.mpr ⟨⟨u,ng⟩,bu⟩
   have av':a∈Bᶜ:=fun h=>disjoint_left.mp separate aa h
   have bv':b∈Aᶜ:=fun h=>disjoint_left.mp separate h bb
   have cov':R⊆Aᶜ∪Bᶜ:=by
     intro z zr
     by_cases h:z∈A
     · exact Or.inr (fun hb=>disjoint_left.mp separate h hb)
     · exact Or.inl h
   obtain ⟨z,zr,zw⟩:=rc Aᶜ Bᶜ ac.isOpen_compl bc.isOpen_compl cov' ⟨b,br,bv'⟩ ⟨a,ar,av'⟩
   rcases cover zr with h|h
   · exact zw.1 h
   · exact zw.2 h
 obtain ⟨path⟩:=reach
 let w:=path.bypass
 have wp:w.IsPath:=path.bypass_isPath
 have pos:0<w.length:=by
   by_contra! h
   have zero:w.length=0:=Nat.eq_zero_of_le_zero h
   have e:w.getVert 0=last:=by rw [←zero];exact w.getVert_length
   exact ab (congrArg (fun z:↥V=>z.val) (w.getVert_zero.symm.trans e))
 let v(i:Fin (w.length+1)):E:=(w.getVert i.val).val
 refine ⟨w.length,pos,v,congrArg (fun z:↥V=>z.val) w.getVert_zero,congrArg (fun z:↥V=>z.val) w.getVert_length,?_,fun i=>(w.getVert i.val).property,?_⟩
 · intro i j eq
   apply Fin.ext
   exact wp.getVert_injOn (by omega : i.val≤w.length) (by omega : j.val≤w.length) (Subtype.ext eq)
 · intro i
   exact (w.adj_getVert_succ i.isLt).2
end
end GenuineControlledDiskTaming


end

/- Exact independent source component draft-dec30-finite-chain-preconnected-exact-segment-book-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- The actual closed segments of any finite consecutive vertex chain
form one preconnected geometric book. No nondegeneracy or crossing
restriction is used. -/
theorem every_finite_consecutive_segment_chain_has_one_preconnected_exact_finite_geometric_segment_book
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (n:ℕ)(v:Fin (n+1)→E):
 let S:=by classical exact Finset.univ.image (fun i:Fin n=>(v i.castSucc,v i.succ))
 normedMaterialSegmentBook S=⋃i:Fin n,segment ℝ (v i.castSucc) (v i.succ)∧
 IsPreconnected (normedMaterialSegmentBook S):=by
 classical
 dsimp only
 let S:=by classical exact Finset.univ.image (fun i:Fin n=>(v i.castSucc,v i.succ))
 let sg(i:Fin n):Set E:=segment ℝ (v i.castSucc) (v i.succ)
 have eq:normedMaterialSegmentBook S=⋃i,sg i:=by
   ext x;constructor
   · intro xm
     obtain ⟨u,xu⟩:=mem_iUnion.mp xm
     obtain ⟨i,_,ie⟩:=Finset.mem_image.mp u.property
     refine mem_iUnion.mpr ⟨i,?_⟩
     change x∈segment ℝ (v i.castSucc) (v i.succ)
     rw [←show (v i.castSucc,v i.succ).1=u.val.1 from congrArg Prod.fst ie,
         ←show (v i.castSucc,v i.succ).2=u.val.2 from congrArg Prod.snd ie] at xu
     exact xu
   · intro xm
     obtain ⟨i,xi⟩:=mem_iUnion.mp xm
     exact mem_iUnion.mpr ⟨⟨(v i.castSucc,v i.succ),Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩,xi⟩
 refine ⟨eq,?_⟩
 rw [eq]
 let F(k:ℕ):Set E:=⋃i:Fin n,if i.val<k then sg i else ∅
 have step(k:ℕ)(kn:k<n):F (k+1)=F k∪sg ⟨k,kn⟩:=by
   ext x;constructor
   · intro xm
     obtain ⟨i,xi⟩:=mem_iUnion.mp xm
     by_cases h:i.val<k
     · have hi:i.val<k+1:=by omega
       have xg:x∈sg i:=by simpa [hi] using xi
       exact Or.inl (mem_iUnion.mpr ⟨i,by simpa [h] using xg⟩)
     · by_cases hi:i.val<k+1
       · have e:i=⟨k,kn⟩:=Fin.ext (by change i.val=k;omega)
         have xg:x∈sg i:=by simpa [hi] using xi
         exact Or.inr (e ▸ xg)
       · simp [hi] at xi
   · rintro (xm|xm)
     · obtain ⟨i,xi⟩:=mem_iUnion.mp xm
       by_cases h:i.val<k
       · refine mem_iUnion.mpr ⟨i,?_⟩
         exact by simpa [show i.val<k+1 by omega] using (show x∈sg i from by simpa [h] using xi)
       · simp [h] at xi
     · exact mem_iUnion.mpr ⟨⟨k,kn⟩,by simpa using xm⟩
 have cp(k:ℕ)(kn:k≤n):IsPreconnected (F k):=by
   induction k with
   | zero =>
     have e:F 0=∅:=by simp [F]
     rw [e];exact isPreconnected_empty
   | succ k ih =>
     have hk:k<n:=by omega
     rw [step k hk]
     by_cases z:k=0
     · subst k
       have e:F 0=∅:=by simp [F]
       rw [e,empty_union]
       exact (convex_segment (𝕜:=ℝ) _ _).isPreconnected
     · apply IsPreconnected.union' ?_ (ih (by omega)) ((convex_segment (𝕜:=ℝ) _ _).isPreconnected)
       let j:Fin n:=⟨k-1,by omega⟩
       let i:Fin n:=⟨k,hk⟩
       have e:j.succ=i.castSucc:=Fin.ext (by simp [j,i];omega)
       refine ⟨v i.castSucc,?_,left_mem_segment ℝ _ _⟩
       refine mem_iUnion.mpr ⟨j,?_⟩
       have h:j.val<k:=by dsimp [j];omega
       simp only [if_pos h]
       rw [←e]
       exact right_mem_segment ℝ _ _
 have full:F n=⋃i,sg i:=by simp [F,Fin.is_lt]
 rw [←full]
 exact cp n le_rfl

end
end GenuineControlledDiskTaming


end

/- Exact independent source component draft-dec30-preconnected-finite-segment-book-exact-simple-geometric-arc-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Every preconnected actual finite straight segment book contains a
geometrically simple finite polygonal arc between any two of its
distinct original named points. This includes arbitrary loops,
overlaps, and crossings in the original book. The two endpoint marks
are exact. -/
theorem every_preconnected_actual_finite_straight_segment_book_contains_one_geometrically_simple_polygonal_arc_between_any_two_distinct_original_named_points
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (S:Finset (E×E))(conn:IsPreconnected (normedMaterialSegmentBook S))
 (a b:E)(am:a∈normedMaterialSegmentBook S)(bm:b∈normedMaterialSegmentBook S)(ab:a≠b):
 ∃(n:ℕ),0<n∧∃v:Fin (n+1)→E,
  v 0=a∧v (Fin.last n)=b∧Function.Injective v∧(∀i,v i∈normedMaterialSegmentBook S)∧
  (∀i:Fin n,segment ℝ (v i.castSucc) (v i.succ)⊆normedMaterialSegmentBook S)∧
  (∀i:Fin n,Disjoint (openSegment ℝ (v i.castSucc) (v i.succ)) (range v))∧
  ∀i j:Fin n,i≠j →
  segment ℝ (v i.castSucc) (v i.succ)∩segment ℝ (v j.castSucc) (v j.succ)⊆
  ({v i.castSucc,v i.succ}:Set E)∩{v j.castSucc,v j.succ}:=by
 classical
 let W:Finset E:={a,b}
 have wAll:∀x∈W,x∈normedMaterialSegmentBook S:=by
   intro x xm
   rcases Finset.mem_insert.mp xm with rfl|e
   · exact am
   · have h:x=b:=Finset.mem_singleton.mp e
     rw [h];exact bm
 obtain ⟨V,wv,vIn,T,ends,teq,_,off,cross⟩:=
   every_finite_real_normed_space_segment_book_has_an_exact_embedded_straight_graph_subdivision_with_only_common_endpoint_intersections S W wAll
 have av:a∈V:=wv (by simp [W])
 have bv:b∈V:=wv (by simp [W])
 obtain ⟨n,np,v,va,vb,vi,vV,adj⟩:=
   every_preconnected_route_in_a_finite_embedded_segment_graph_between_two_distinct_named_vertices_contains_a_genuine_simple_discrete_edge_path_between_them
     T V (fun u um=>⟨(ends u um).1,(ends u um).2.1⟩) off cross (normedMaterialSegmentBook S) conn teq.le a b am bm av bv ab
 let sg(i:Fin n):Set E:=segment ℝ (v i.castSucc) (v i.succ)
 let ep(i:Fin n):Set E:={v i.castSucc,v i.succ}
 have edges(i:Fin n):∃u∈T,sg i=segment ℝ u.1 u.2∧ep i=({u.1,u.2}:Set E):=by
   rcases adj i with h|h
   · exact ⟨(v i.castSucc,v i.succ),h,rfl,rfl⟩
   · refine ⟨(v i.succ,v i.castSucc),h,?_,?_⟩
     · exact segment_symm ℝ _ _
     · exact Set.pair_comm _ _
 have ne(i:Fin n):v i.castSucc≠v i.succ:=by
   intro e
   have k:=congrArg Fin.val (vi e)
   simp at k
 have noV(i:Fin n):Disjoint (openSegment ℝ (v i.castSucc) (v i.succ)) (V:Set E):=by
   rcases adj i with h|h
   · exact off _ h (ne i)
   · rw [openSegment_symm]
     exact off _ h (ne i).symm
 have forallSub(i:Fin n):sg i⊆normedMaterialSegmentBook S:=by
   obtain ⟨u,um,eq,_⟩:=edges i
   intro x xm
   exact (teq.symm.le (mem_iUnion.mpr ⟨⟨u,um⟩,eq.le xm⟩))
 have asEnd(i:Fin n)(x:E)(xV:x∈V)(xm:x∈sg i):x=v i.castSucc∨x=v i.succ:=by
   by_contra! h
   have op:x∈openSegment ℝ (v i.castSucc) (v i.succ):=
     mem_openSegment_of_ne_left_right (fun k=>h.1 k.symm) (fun k=>h.2 k.symm) xm
   exact disjoint_left.mp (noV i) op xV
 have distinct(i j:Fin n)(ne: i≠j):sg i≠sg j:=by
   intro eq
   have l:v i.castSucc∈sg j:=eq.le (left_mem_segment ℝ _ _)
   have r:v i.succ∈sg j:=eq.le (right_mem_segment ℝ _ _)
   rcases asEnd j _ (vV _) l with ll|lr <;>rcases asEnd j _ (vV _) r with rl|rr
   · have p:=congrArg Fin.val (vi ll)
     have q:=congrArg Fin.val (vi rl)
     simp at p q
     omega
   · have p:=congrArg Fin.val (vi ll)
     exact ne (Fin.ext p)
   · have p:=congrArg Fin.val (vi lr)
     have q:=congrArg Fin.val (vi rl)
     simp at p q
     omega
   · have p:=congrArg Fin.val (vi lr)
     have q:=congrArg Fin.val (vi rr)
     simp at p q
     omega
 refine ⟨n,np,v,va,vb,vi,fun i=>vIn _ (vV i),forallSub,?_,?_⟩
 · intro i
   exact (noV i).mono_right (range_subset_iff.mpr vV)
 · intro i j ij
   obtain ⟨u,um,ui,ue⟩:=edges i
   obtain ⟨w,wm,wj,we⟩:=edges j
   change sg i∩sg j⊆ep i∩ep j
   rw [ui,wj,ue,we]
   rcases cross u um w wm with same|meet
   · exact (distinct i j ij (ui.trans (same.trans wj.symm))).elim
   · exact meet
end
end GenuineControlledDiskTaming


end





end

/- Source component Dec30ExactSphericalArcExitAndPolyhedralOutwardConnectorFoundationsJoinedV5; verified SHA256 c047deea66b9793cd94f9629661d2f31520925db8cf8e3b46d3461b9e3021a1f. -/
section

/- Exact independent source component draft-dec30-continuous-arc-last-first-exact-spherical-exit-entry-v2.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Last exit from an actual marked positive closed ball by a
continuous timed arc. The exit time is strictly inside the prescribed
initial time window, the marked exit point lies exactly on the sphere,
and ALL later arc points strictly avoid the closed ball. The curve
need not be polygonal, differentiable, monotone or injective. -/
theorem every_continuous_arc_starting_at_a_marked_center_and_already_outside_its_closed_ball_after_a_positive_initial_time_window_has_an_exact_last_spherical_exit_strictly_inside_that_window
 {E:Type*}[MetricSpace E]
 (f:C(ℝ,E))(c:E)(r θ:ℝ)(rp:0<r)(tp:0<θ)(thetaOne:θ<1)
 (start:f 0=c)(outside:∀t∈Icc θ 1,r<dist (f t) c):
 ∃s∈Ioo (0:ℝ) θ,dist (f s) c=r∧∀t∈Icc (0:ℝ) 1,s<t → r<dist (f t) c:=by
 classical
 let A:Set ℝ:=Icc 0 1∩(fun t:ℝ=>dist (f t) c) ⁻¹' Iic r
 have ac:IsCompact A:=isCompact_Icc.inter_right (isClosed_Iic.preimage (f.continuous.dist continuous_const))
 have az:(0:ℝ)∈A:=by refine ⟨⟨le_rfl,by norm_num⟩,?_⟩;change dist (f 0) c≤r;rw [start,dist_self];exact rp.le
 have non:A.Nonempty:=⟨0,az⟩
 let s:=sSup A
 have si:s∈A:=ac.sSup_mem non
 have top:∀t∈A,t ≤ s:=fun t tm=>le_csSup ⟨1,fun x xm=>xm.1.2⟩ tm
 have ltθ:s<θ:=by
   by_contra! h
   exact (not_lt_of_ge si.2) (outside s ⟨h,si.1.2⟩)
 have smallTime:∃t∈A,0<t:=by
   let W:Set ℝ:=(fun t:ℝ=>dist (f t) c) ⁻¹' Iio r
   have wo:IsOpen W:=isOpen_Iio.preimage (f.continuous.dist continuous_const)
   have zw:(0:ℝ)∈W:=by change dist (f 0) c<r;rw [start,dist_self];exact rp
   obtain ⟨d,dp,room⟩:=Metric.isOpen_iff.mp wo 0 zw
   let t:=min (d/2) (θ/2)
   have tp':0<t:=lt_min (by positivity) (by positivity)
   have tr:dist t 0<d:=by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos tp'];exact (min_le_left _ _).trans_lt (by linarith)
   have lt:dist (f t) c<r:=room tr
   have tm:t∈A:=⟨⟨tp'.le,(min_le_right _ _).trans (by linarith)⟩,lt.le⟩
   exact ⟨t,tm,tp'⟩
 obtain ⟨t,tm,tpos⟩:=smallTime
 have spos:0<s:=tpos.trans_le (top t tm)
 have level:dist (f s) c=r:=by
   have le0:dist (f s) c≤r:=si.2
   by_contra ne
   have lt:dist (f s) c<r:=lt_of_le_of_ne le0 ne
   let W:Set ℝ:=(fun t:ℝ=>dist (f t) c) ⁻¹' Iio r
   have wo:IsOpen W:=isOpen_Iio.preimage (f.continuous.dist continuous_const)
   obtain ⟨d,dp,room⟩:=Metric.isOpen_iff.mp wo s lt
   let u:=min (d/2) ((1-s)/2)
   have up:0<u:=lt_min (by positivity) (by linarith)
   let x:=s+u
   have xb:dist x s<d:=by
     rw [Real.dist_eq]
     change |s+u-s|<d
     rw [add_sub_cancel_left,abs_of_pos up]
     exact (min_le_left _ _).trans_lt (by linarith)
   have xm:x∈A:=by
     have hx:dist (f x) c<r:=room xb
     refine ⟨⟨by dsimp [x];linarith,?_⟩,hx.le⟩
     dsimp [x]
     have bound:u≤(1-s)/2:=min_le_right _ _
     linarith
   have h:=top x xm
   dsimp [x] at h
   linarith
 refine ⟨s,⟨spos,ltθ⟩,level,?_⟩
 intro t tm st
 by_contra! le0
 exact (not_lt_of_ge (top t ⟨tm,le0⟩)) st

/-- With disjoint small endpoint time windows, a continuous compact
arc has exact last-exit and first-entry original spherical marks,
with the entire open middle strictly outside both actual closed
endpoint balls. -/
theorem every_continuous_arc_with_two_separated_endpoint_ball_time_windows_has_exact_last_exit_first_entry_spherical_marks_and_strictly_exterior_middle
 {E:Type*}[MetricSpace E]
 (f:C(ℝ,E))(a b:E)(r θ:ℝ)(rp:0<r)(tp:0<θ)(th:θ<1/2)
 (fa:f 0=a)(fb:f 1=b)
 (left:∀t∈Icc θ 1,r<dist (f t) a)
 (right:∀t∈Icc 0 (1-θ),r<dist (f t) b):
 ∃s t:ℝ,0<s∧s<θ∧1-θ<t∧t<1∧s<t∧
  dist (f s) a=r∧dist (f t) b=r∧
  (∀x∈Ioc s t,r<dist (f x) a)∧
  ∀x∈Ico s t,r<dist (f x) b:=by
 obtain ⟨s,st,sl,so⟩:=
   every_continuous_arc_starting_at_a_marked_center_and_already_outside_its_closed_ball_after_a_positive_initial_time_window_has_an_exact_last_spherical_exit_strictly_inside_that_window
     f a r θ rp tp (by linarith) fa left
 let g:C(ℝ,E):=⟨fun x=>f (1-x),f.continuous.comp (continuous_const.sub continuous_id)⟩
 have gb:g 0=b:=by change f (1-0)=b;rw [sub_zero,fb]
 have gr:∀x∈Icc θ 1,r<dist (g x) b:=by
   intro x xm
   exact right (1-x) ⟨by linarith [xm.2],by linarith [xm.1]⟩
 obtain ⟨u,ut,ul,uo⟩:=
   every_continuous_arc_starting_at_a_marked_center_and_already_outside_its_closed_ball_after_a_positive_initial_time_window_has_an_exact_last_spherical_exit_strictly_inside_that_window
     g b r θ rp tp (by linarith) gb gr
 let t:=1-u
 have ts:1-θ<t:=by dsimp [t];linarith [ut.2]
 have tOne:t<1:=by dsimp [t];linarith [ut.1]
 have sep:s<t:=by linarith [st.2,ts,th]
 refine ⟨s,t,st.1,st.2,ts,tOne,sep,sl,ul,?_ ,?_⟩
 · intro x xm
   exact so x ⟨st.1.le.trans xm.1.le,xm.2.trans tOne.le⟩ xm.1
 · intro x xm
   have h:=uo (1-x) ⟨by linarith [xm.2,tOne],by linarith [xm.1,st.1]⟩ (by dsimp [t] at xm;linarith [xm.2])
   change r<dist (f (1-(1-x))) b at h
   simpa using h
end
end GenuineControlledDiskTaming



end

/- Exact independent source component draft-dec30-finite-polyhedral-norm-boundary-outward-visible-radial-connector-v2.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- At every true boundary point of a ball for any finite polyhedral
norm, a tiny outward radial connector sees every sufficiently nearby
strict exterior point by a segment lying strictly outside the ball.
The connector itself meets the closed ball only at its original
endpoint. This holds in corners with several active norm faces and
without a differentiability assumption. -/
theorem every_true_boundary_point_of_a_finite_polyhedral_norm_ball_has_arbitrarily_small_outward_radial_connectors_seeing_all_sufficiently_nearby_strict_exterior_points
 {E J:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][Finite J]
 (L:J→E→L[ℝ]ℝ)(lower:∀x j,L j x≤‖x‖)(attain:∀x: E,∃j,L j x=‖x‖)
 (c z:E)(r:ℝ)(rp:0<r)(zr:dist z c=r):
 ∃d:ℝ,0<d∧∀ε:ℝ,0<ε→∃w:E,
  dist w z<ε∧r<dist w c∧
  (∀x∈openSegment ℝ z w,r<dist x c)∧
  ∀x:E,dist x z<d → r<dist x c→∀u∈segment ℝ x w,r<dist u c:=by
 classical
 let I:={j:J//L j (z-c)<r}
 let U:Set E:=⋂j:I,(fun x:E=>L j.val (x-c)) ⁻¹' Iio r
 have o:IsOpen U:=isOpen_iInter_of_finite (fun j=>isOpen_Iio.preimage ((L j.val).continuous.comp (continuous_id.sub continuous_const)))
 have zu:z∈U:=mem_iInter.mpr (fun j=>j.property)
 obtain ⟨d,dp,room⟩:=Metric.isOpen_iff.mp o z zu
 have active(x:E)(xz:dist x z<d)(j:J)(out:r<L j (x-c)):L j (z-c)=r:=by
   have le0:L j (z-c)≤r:=by rw [←zr,dist_eq_norm];exact lower _ _
   by_contra ne
   have lt:L j (z-c)<r:=lt_of_le_of_ne le0 ne
   have entry:=mem_iInter.mp (room xz) (⟨j,lt⟩:I)
   exact (not_lt_of_ge out.le) entry
 refine ⟨d,dp,?_⟩
 intro ε ep
 let s:=ε/(2*r)
 have sp:0<s:=div_pos ep (mul_pos (by norm_num) rp)
 let w:=c+(1+s) • (z-c)
 have wz:dist w z=s*r:=by
   rw [dist_eq_norm]
   change ‖c+(1+s) • (z-c)-z‖=s*r
   have e:c+(1+s) • (z-c)-z=s • (z-c):=by rw [add_smul,one_smul];abel
   rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos sp,←dist_eq_norm,zr]
 have wc:dist w c=(1+s)*r:=by
   rw [dist_eq_norm]
   change ‖c+(1+s) • (z-c)-c‖=(1+s)*r
   rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith),←dist_eq_norm,zr]
 have small:s*r<ε:=by
   change ε/(2*r)*r<ε
   field_simp
   nlinarith
 have strictly:r<(1+s)*r:=by nlinarith
 have readW(j:J)(h:L j (z-c)=r):L j (w-c)=(1+s)*r:=by
   change L j (c+(1+s) • (z-c)-c)=(1+s)*r
   rw [add_sub_cancel_left,map_smul,h]
   exact smul_eq_mul _ _
 have readLine(j:J)(a b:E)(t:ℝ):
    L j (AffineMap.lineMap (k:=ℝ) a b t-c)=(1-t)*L j (a-c)+t*L j (b-c):=by
   rw [AffineMap.lineMap_apply_module']
   simp only [map_sub,map_add,map_smul,smul_eq_mul]
   ring
 obtain ⟨j,jr⟩:=attain (z-c)
 have ja:L j (z-c)=r:=by rw [jr,←dist_eq_norm,zr]
 refine ⟨w,wz.symm ▸ small,wc.symm ▸ strictly,?_,?_⟩
 · intro u um
   rw [openSegment_eq_image_lineMap] at um
   obtain ⟨t,tm,rfl⟩:=um
   have b:=lower (AffineMap.lineMap (k:=ℝ) z w t-c) j
   rw [readLine,ja,readW j ja] at b
   rw [dist_eq_norm]
   have p:0<t*(s*r):=mul_pos tm.1 (mul_pos sp rp)
   nlinarith
 · intro x xz out u um
   obtain ⟨j,e⟩:=attain (x-c)
   have large:r<L j (x-c):=by rw [e,←dist_eq_norm];exact out
   have act:=active x xz j large
   have wlarge:r<L j (w-c):=by rw [readW j act];exact strictly
   rw [segment_eq_image_lineMap] at um
   obtain ⟨t,tm,rfl⟩:=um
   have b:=lower (AffineMap.lineMap (k:=ℝ) x w t-c) j
   rw [readLine] at b
   rw [dist_eq_norm]
   have pos1:0 < min (L j (x-c)-r) (L j (w-c)-r):=lt_min (by linarith) (by linarith)
   let h:=min (L j (x-c)-r) (L j (w-c)-r)
   have a1:(1-t)*h≤(1-t)*(L j (x-c)-r):=mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith [tm.2])
   have a2:t*h≤t*(L j (w-c)-r):=mul_le_mul_of_nonneg_left (min_le_right _ _) tm.1
   dsimp [h] at a1 a2
   nlinarith only [b,pos1,a1,a2]
end
end GenuineControlledDiskTaming



end

/- Exact independent source component draft-dec30-whole-homogeneous-radial-extension-of-arbitrary-unit-norm-ball-homeomorphism-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Entire homogeneous radial extension of every actual closed unit
norm ball homeomorphism that preserves the true marked sphere.
The formula uses the continuous clipping scale max(1,‖x‖), so no
geometric angular parametrization or local regularity is needed.
In particular arbitrary square self-homeomorphisms with their exact
rim law extend to the whole raw plane, furnishing the outer grid
margin for finite planar cell approximation. -/
theorem every_closed_unit_norm_ball_homeomorphism_with_its_actual_sphere_equivalence_has_one_whole_ambient_homeomorphism_by_homogeneous_radial_extension
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]:
 let D:=closedBall (0:E) 1
 ∀h:D≃ₜD,(∀x:D,‖(h x).val‖=1↔‖x.val‖=1)→
 ∃H:E≃ₜE,(∀x:D,H x.val=(h x).val)∧
  ∀x:E,1≤‖x‖→‖H x‖=‖x‖:=by
 classical
 dsimp only
 let D:=closedBall (0:E) 1
 intro h rim
 let scale(x:E):ℝ:=max 1 ‖x‖
 have sp(x:E):0<scale x:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
 have sc:Continuous scale:=continuous_const.max continuous_norm
 let read(x:E):D:=⟨(scale x)⁻¹ • x,by
   rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sp x))]
   exact (inv_mul_le_iff₀ (sp x)).mpr (by rw [mul_one];exact le_max_right _ _)⟩
 have readc:Continuous read:=by
   exact ((sc.inv₀ (fun x=>(sp x).ne')).smul continuous_id).subtype_mk _
 have scaleRead(x:E):scale x • (read x).val=x:=by
   change scale x • ((scale x)⁻¹ • x)=x
   rw [smul_smul,mul_inv_cancel₀ (sp x).ne',one_smul]
 have revRim(x:D):‖(h.symm x).val‖=1↔‖x.val‖=1:=by
   have q:=rim (h.symm x)
   rw [h.apply_symm_apply] at q
   exact q.symm
 let ext(k:D≃ₜD)(x:E):E:=scale x • (k (read x)).val
 have extc(k:D≃ₜD):Continuous (ext k):=
   sc.smul (continuous_subtype_val.comp (k.continuous.comp readc))
 have scaleExt(k:D≃ₜD)(krim:∀u:D,‖(k u).val‖=1↔‖u.val‖=1)(x:E):
    scale (ext k x)=scale x:=by
   by_cases inside:‖x‖≤1
   · have old:scale x=1:=max_eq_left inside
     have bound:‖(k (read x)).val‖≤1:=mem_closedBall_zero_iff.mp (k (read x)).property
     change max 1 ‖scale x • (k (read x)).val‖=scale x
     rw [old,one_smul,max_eq_left bound]
   · have gt:1<‖x‖:=lt_of_not_ge inside
     have old:scale x=‖x‖:=max_eq_right gt.le
     have readNorm:‖(read x).val‖=1:=by
       change ‖(scale x)⁻¹ • x‖=1
       rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sp x)),old,inv_mul_cancel₀ (by linarith:‖x‖≠0)]
     have kn:‖(k (read x)).val‖=1:=(krim _).mpr readNorm
     change max 1 ‖scale x • (k (read x)).val‖=scale x
     rw [norm_smul,Real.norm_eq_abs,abs_of_pos (sp x),kn,mul_one,old,max_eq_right gt.le]
 have readExt(k:D≃ₜD)(krim:∀u:D,‖(k u).val‖=1↔‖u.val‖=1)(x:E):
    read (ext k x)=k (read x):=by
   apply Subtype.ext
   change (scale (ext k x))⁻¹ • (scale x • (k (read x)).val)=(k (read x)).val
   rw [scaleExt k krim x,smul_smul,inv_mul_cancel₀ (sp x).ne',one_smul]
 have left(x:E):ext h.symm (ext h x)=x:=by
   change scale (ext h x) • (h.symm (read (ext h x))).val=x
   rw [scaleExt h rim x,readExt h rim x,h.symm_apply_apply,scaleRead]
 have right(x:E):ext h (ext h.symm x)=x:=by
   change scale (ext h.symm x) • (h (read (ext h.symm x))).val=x
   rw [scaleExt h.symm revRim x,readExt h.symm revRim x,h.apply_symm_apply,scaleRead]
 let H:E≃ₜE:=⟨⟨ext h,ext h.symm,left,right⟩,extc h,extc h.symm⟩
 refine ⟨H,?_,?_⟩
 · intro x
   have bound:‖x.val‖≤1:=mem_closedBall_zero_iff.mp x.property
   have sx:scale x.val=1:=max_eq_left bound
   have rx:read x.val=x:=by apply Subtype.ext;change (scale x.val)⁻¹ • x.val=x.val;rw [sx,inv_one,one_smul]
   change scale x.val • (h (read x.val)).val=(h x).val
   rw [sx,rx,one_smul]
 · intro x xb
   have sx:scale x=‖x‖:=max_eq_right xb
   have readNorm:‖(read x).val‖=1:=by
     change ‖(scale x)⁻¹ • x‖=1
     rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sp x)),sx,inv_mul_cancel₀ (by linarith:‖x‖≠0)]
   have hn:‖(h (read x)).val‖=1:=(rim _).mpr readNorm
   change ‖scale x • (h (read x)).val‖=‖x‖
   rw [norm_smul,Real.norm_eq_abs,abs_of_pos (sp x),hn,mul_one,sx]
end
end GenuineControlledDiskTaming


end






end

/- Source component Dec30ActualFiniteAffineDrawingLocalRadialHomogeneityV2; verified SHA256 9c24391ee57598eec3750c3a266a4206c5f500f5d55f1c2684de60707068f002. -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- At every genuinely interior material label, a continuous drawing read
by finitely many closed piecewise-affine carriers is exactly homogeneous
along all sufficiently short material rays. The carriers do not have to
be polyhedral, and no mesh or genericity hypothesis is imposed. All affine
banks read near the label also exactly read that label, and the continuous
difference quotient along each positive ray takes only finitely many values. -/
theorem every_continuous_finite_affine_drawing_is_exactly_positively_radial_homogeneous_near_every_true_interior_material_label
 {E V I:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V][Finite I]
 (K:Set E)(Q:I→Set E)(cov:K=⋃i,Q i)(qc:∀i,IsClosed (Q i))
 (g:C(K,V))(A:I→E→ᵃ[ℝ]V)(on:∀i,∀x:K,x.val∈Q i → g x=A i x.val)
 (p:K)(inter:p.val∈interior K):
 ∃r:ℝ,0<r∧closedBall p.val r⊆K∧
  (∀x:K,x.val∈closedBall p.val r→∀i,x.val∈Q i→p.val∈Q i)∧
  ∀x:K,x.val∈closedBall p.val r→∀t:ℝ, t∈Icc 0 1 →
    ∃y:K,y.val=p.val+t • (x.val-p.val)∧g y=g p+t • (g x-g p):=by
 classical
 let J:={i:I//p.val∉Q i}
 let U:=(interior K)∩ ⋂j:J,(Q j.val)ᶜ
 have uo:IsOpen U:=isOpen_interior.inter (isOpen_iInter_of_finite fun j=>(qc j.val).isOpen_compl)
 have pu:p.val∈U:=⟨inter,mem_iInter.mpr fun j=>j.property⟩
 obtain ⟨b,bp,inside⟩:=Metric.isOpen_iff.mp uo p.val pu
 let r:=b/2
 have rp:0<r:=by dsimp [r];positivity
 have small:closedBall p.val r⊆U:=fun z zm=>inside (mem_ball.mpr ((mem_closedBall.mp zm).trans_lt (by dsimp [r];linarith)))
 have ksub:closedBall p.val r⊆K:=fun z zm=>interior_subset (small zm).1
 have active(x:K)(xm:x.val∈closedBall p.val r)(i:I)(xi:x.val∈Q i):p.val∈Q i:=by
   by_contra no
   have h:=mem_iInter.mp (small xm).2 ⟨i,no⟩
   exact h xi
 refine ⟨r,rp,ksub,active,?_⟩
 intro x xm t tm
 let u(a:ℝ):E:=p.val+a • (x.val-p.val)
 have within(a:ℝ)(am:a∈Icc (0:ℝ) 1):u a∈closedBall p.val r:=by
   rw [mem_closedBall,dist_eq_norm]
   change ‖p.val+a • (x.val-p.val)-p.val‖≤r
   rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg am.1]
   exact (mul_le_of_le_one_left (norm_nonneg _) am.2).trans (by simpa only [mem_closedBall,dist_eq_norm] using xm)
 let Z:={a:ℝ//a∈Ioc (0:ℝ) 1}
 let v(a:Z):K:=⟨u a.val,ksub (within a.val ⟨a.property.1.le,a.property.2⟩)⟩
 have vc:Continuous v:=by
   apply Continuous.subtype_mk
   change Continuous (fun a:Z=>p.val+a.val • (x.val-p.val))
   fun_prop
 let h(a:Z):V:=a.val⁻¹ • (g (v a)-g p)
 have hc:Continuous h:=((continuous_subtype_val.inv₀ (fun a=>a.property.1.ne'))).smul ((g.continuous.comp vc).sub continuous_const)
 let T:Set V:=range (fun i:I=>(A i).linear (x.val-p.val))
 have fin:T.Finite:=finite_range _
 have reads:MapsTo h univ T:=by
   intro a _
   obtain ⟨i,im⟩:=mem_iUnion.mp (cov.le (v a).property)
   have ip:=active (v a) (within a.val ⟨a.property.1.le,a.property.2⟩) i im
   refine ⟨i,?_⟩
   change (A i).linear (x.val-p.val)=a.val⁻¹ • (g (v a)-g p)
   rw [on i (v a) im,on i p ip]
   have eq:(A i).linear (u a.val-p.val)=A i (u a.val)-A i p.val:=(A i).linearMap_vsub _ _
   change (A i).linear (u a.val-p.val)=A i (v a).val-A i p.val at eq
   rw [←eq]
   change _=a.val⁻¹ • (A i).linear (p.val+a.val • (x.val-p.val)-p.val)
   rw [add_sub_cancel_left,map_smul,smul_smul,inv_mul_cancel₀ a.property.1.ne',one_smul]
 letI:PreconnectedSpace Z:=isPreconnected_iff_preconnectedSpace.mp (convex_Ioc (0:ℝ) 1).isPreconnected
 let a1:Z:=⟨1,zero_lt_one,le_rfl⟩
 have v1:v a1=x:=by apply Subtype.ext;change p.val+1 • (x.val-p.val)=x.val;rw [one_smul];abel
 by_cases z:t=0
 · refine ⟨p,?_,?_⟩ <;> simp [z]
 · have tp:0<t:=lt_of_le_of_ne tm.1 (Ne.symm z)
   let a:Z:=⟨t,tp,tm.2⟩
   refine ⟨v a,rfl,?_⟩
   have eq:=isPreconnected_univ.constant_of_mapsTo fin.isDiscrete hc.continuousOn reads (mem_univ a) (mem_univ a1)
   change t⁻¹ • (g (v a)-g p)=(1:ℝ)⁻¹ • (g (v a1)-g p) at eq
   rw [v1,inv_one,one_smul] at eq
   have scale:=congrArg (fun w:V=>t • w) eq
   change t • (t⁻¹ • (g (v a)-g p))=t • (g x-g p) at scale
   rw [smul_smul,mul_inv_cancel₀ z,one_smul] at scale
   rw [←scale]
   abel
end
end GenuineControlledDiskTaming



end

/- Source component Dec30ActualFullFiniteContactGeometryPreparationJoinedV4; verified SHA256 514c1511c3786caa14c7b2de4d4a24a03794b8d5119af46da86021a0da85b3d5. -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A common positive radius strictly below all members of any finite
family of strictly positive bounds. Empty families are permitted. -/
theorem every_finite_positive_real_bound_book_has_one_common_strictly_smaller_positive_radius
 {I:Type*}[Finite I](b:I→ℝ)(bp:∀i,0<b i):
 ∃δ:ℝ,0<δ∧∀i,δ<b i:=by
 let W:=⋂i,Iio (b i)
 have wo:IsOpen W:=isOpen_iInter_of_finite (fun i=>isOpen_Iio)
 have z:(0:ℝ)∈W:=mem_iInter.mpr bp
 obtain ⟨d,dp,room⟩:=Metric.isOpen_iff.mp wo 0 z
 refine ⟨d/2,by positivity,?_⟩
 intro i
 have h:d/2∈ball (0:ℝ) d:=by rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (by positivity:0<d/2)];linarith
 exact mem_iInter.mp (room h) i

/-- Exact genuinely disjoint closed neighborhoods of any finite collection
of distinct metric points, with all prescribed positive radius caps.
No uniform separation gap has to be provided. -/
theorem every_finite_family_of_distinct_metric_points_has_pairwise_disjoint_closed_balls_with_strictly_positive_prescribed_radius_bounds
 {E I:Type*}[MetricSpace E][Finite I](p:I→E)(pi:Function.Injective p)
 (b:I→ℝ)(bp:∀i,0<b i):
 ∃r:I→ℝ,(∀i,0<r i∧r i<b i)∧
  ∀i j,i≠j→Disjoint (closedBall (p i) (r i)) (closedBall (p j) (r j)):=by
 classical
 let D(i:I):Set E:=range p\{p i}
 have closed(i:I):IsClosed (D i):=((finite_range p).subset sdiff_subset).isClosed
 have own(i:I):p i∉D i:=by simp [D]
 have gap(i:I):∃d:ℝ,0<d∧∀j,i≠j→d≤dist (p j) (p i):=by
   obtain ⟨d,dp,room⟩:=Metric.isOpen_iff.mp (closed i).isOpen_compl (p i) (own i)
   refine ⟨d,dp,?_⟩
   intro j ne
   by_contra! h
   exact room (mem_ball.mpr h) ⟨mem_range_self j,by intro eq;exact ne (pi eq).symm⟩
 choose d dp separate using gap
 let r(i:I):ℝ:=min (b i/2) (d i/3)
 have rp(i:I):0<r i:=lt_min (div_pos (bp i) (by norm_num)) (div_pos (dp i) (by norm_num))
 have bd(i:I):r i<b i:=(min_le_left _ _).trans_lt (by linarith [bp i])
 refine ⟨r,fun i=>⟨rp i,bd i⟩,?_⟩
 intro i j ne
 apply disjoint_left.mpr
 intro z zi zj
 have ij:0<dist (p i) (p j):=dist_pos.mpr (fun e=>ne (pi e))
 have ri:r i≤dist (p i) (p j)/3:=(min_le_right _ _).trans (by rw [dist_comm];linarith [separate i j ne])
 have rj:r j≤dist (p i) (p j)/3:=(min_le_right _ _).trans (by linarith [separate j i ne.symm])
 have a:=mem_closedBall.mp zi
 have b:=mem_closedBall.mp zj
 rw [dist_comm z (p i)] at a
 linarith [dist_triangle (p i) z (p j)]

/-- Genuine compact-stock isolation of a full physical fiber: if the
entire fiber of y lies in a supplied open original material neighborhood,
some positive closed physical ball about y has its full inverse image in
that neighborhood. The original drawing need not be injective. -/
theorem every_continuous_drawing_of_compact_stock_has_a_positive_physical_fiber_isolation_radius_for_any_open_material_neighborhood_of_the_entire_fiber
 {E V:Type*}[TopologicalSpace E][MetricSpace V]
 (K:Set E)(kc:IsCompact K)(g:C(K,V))(y:V)(W:Set E)(wo:IsOpen W)
 (fiber:∀x:K,g x=y→x.val∈W):
 ∃δ:ℝ,0<δ∧∀x:K,dist (g x) y≤δ→x.val∈W:=by
 letI:CompactSpace K:=isCompact_iff_compactSpace.mp kc
 let O:Set K:=Subtype.val ⁻¹' Wᶜ
 have oc:IsClosed O:=wo.isClosed_compl.preimage continuous_subtype_val
 have closed:IsClosed (g '' O):=(oc.isCompact.image g.continuous).isClosed
 have away:y∉g '' O:=by
   rintro ⟨x,xo,xy⟩
   exact xo (fiber x xy)
 obtain ⟨d,dp,room⟩:=Metric.isOpen_iff.mp closed.isOpen_compl y away
 refine ⟨d/2,by positivity,?_⟩
 intro x close
 by_contra no
 exact room (mem_ball.mpr (close.trans_lt (by linarith))) ⟨x,no,rfl⟩
end
end GenuineControlledDiskTaming

open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- The actual norm-one direction of a nonzero vector, in any real normed
space. No Euclidean inner product convention. -/
def stockAnyUnitRay {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (x:E)(nz:x≠0):sphere (0:E) 1:=
 ⟨‖x‖⁻¹ • x,by
   rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr nz)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]⟩

theorem stockAnyUnitRay_positive_scaling {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (x:E)(nz:x≠0)(t:ℝ)(tp:0<t):
 stockAnyUnitRay (t • x) (smul_ne_zero tp.ne' nz)=stockAnyUnitRay x nz:=by
 apply Subtype.ext
 change ‖t • x‖⁻¹ • (t • x)=‖x‖⁻¹ • x
 rw [norm_smul,Real.norm_eq_abs,abs_of_pos tp,smul_smul]
 congr 1
 field_simp [tp.ne',norm_ne_zero_iff.mpr nz]

def stockAnyDirectionalScale {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (R:C(sphere (0:E) 1,ℝ))(x:E):E:=by
 classical
 exact if h:x=0 then 0 else R (stockAnyUnitRay x h) • x

theorem stockAnyDirectionalScale_zero {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (R:C(sphere (0:E) 1,ℝ)):stockAnyDirectionalScale R 0=0:=by simp [stockAnyDirectionalScale]

/-- Every continuous direction profile on a compact real normed-space
sphere gives a continuous spatial scaling, including at the origin. -/
theorem every_continuous_direction_profile_on_a_compact_real_normed_space_sphere_has_a_continuous_whole_directional_scaling
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 (R:C(sphere (0:E) 1,ℝ)):Continuous (stockAnyDirectionalScale R):=by
 classical
 let U:=({(0:E)}ᶜ:Set E)
 have nz(x:U):x.val≠0:=x.property
 let D(x:U):sphere (0:E) 1:=stockAnyUnitRay x.val (nz x)
 have dc:Continuous D:=by
   apply Continuous.subtype_mk
   change Continuous (fun x:U=>‖x.val‖⁻¹ • x.val)
   exact (continuous_subtype_val.norm.inv₀ (fun x=>norm_ne_zero_iff.mpr (nz x))).smul continuous_subtype_val
 have within:ContinuousOn (stockAnyDirectionalScale R) U:=by
   apply continuousOn_iff_continuous_restrict.mpr
   change Continuous (fun x:U=>stockAnyDirectionalScale R x.val)
   have eq:(fun x:U=>stockAnyDirectionalScale R x.val)=fun x:U=>R (D x) • x.val:=by
     funext x;simp only [stockAnyDirectionalScale,dif_neg (nz x)];rfl
   rw [eq]
   exact (R.continuous.comp dc).smul continuous_subtype_val
 letI:CompactSpace (sphere (0:E) 1):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
 obtain ⟨k,bound⟩:=(isCompact_range R.continuous.norm).bddAbove
 let M:=|k|+1
 have mp:0<M:=by dsimp [M];positivity
 have normBound(x:E):‖stockAnyDirectionalScale R x‖≤M*‖x‖:=by
   by_cases zero:x=0
   · subst x;simp [stockAnyDirectionalScale]
   · rw [stockAnyDirectionalScale,dif_neg zero,norm_smul]
     apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
     exact (bound (mem_range_self (f:=fun u=>‖R u‖) (stockAnyUnitRay x zero))).trans ((le_abs_self k).trans (by dsimp [M];linarith))
 apply continuous_iff_continuousAt.mpr
 intro x
 by_cases zero:x=0
 · subst x;apply Metric.continuousAt_iff.mpr;intro ε ep
   refine ⟨ε/M,div_pos ep mp,?_⟩
   intro q hq;rw [stockAnyDirectionalScale_zero,dist_zero_right];rw [dist_zero_right] at hq
   exact (normBound q).trans_lt ((mul_comm M ‖q‖).trans_lt ((lt_div_iff₀ mp).mp hq))
 · exact within.continuousAt (isOpen_compl_singleton.mem_nhds zero)

theorem stockAnyDirectionalScale_cancel_reciprocal
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (R S:C(sphere (0:E) 1,ℝ))(rp:∀u,0<R u)(recip:∀u,S u*R u=1)(x:E):
 stockAnyDirectionalScale S (stockAnyDirectionalScale R x)=x:=by
 classical
 by_cases zero:x=0
 · subst x;simp [stockAnyDirectionalScale]
 · have nz:R (stockAnyUnitRay x zero) • x≠0:=smul_ne_zero (rp _).ne' zero
   rw [show stockAnyDirectionalScale R x= _ from dif_neg zero,show stockAnyDirectionalScale S (R (stockAnyUnitRay x zero) • x)= _ from dif_neg nz]
   rw [stockAnyUnitRay_positive_scaling x zero _ (rp _),smul_smul,recip,one_smul]

/-- Every positive continuous norm-one profile gives one exact whole-space
radial homeomorphism, with its pointwise radial formula and exact unit
sphere marks. This generalizes the previous planar Euclidean-circle
version to arbitrary finite-dimensional real norms. -/
theorem every_positive_continuous_directional_radius_profile_in_any_finite_dimensional_real_normed_space_has_one_exact_radial_ambient_homeomorphism
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 (R:C(sphere (0:E) 1,ℝ))(rp:∀u,0<R u):
 ∃H:E≃ₜE,H 0=0∧(∀x:E,∀nz:x≠0,H x=R (stockAnyUnitRay x nz) • x)∧
  ∀u:sphere (0:E) 1,H u.val=R u • u.val:=by
 let S:C(sphere (0:E) 1,ℝ):=⟨fun u=>(R u)⁻¹,R.continuous.inv₀ (fun u=>(rp u).ne')⟩
 let H:E≃ₜE:={
  toFun:=stockAnyDirectionalScale R
  invFun:=stockAnyDirectionalScale S
  left_inv:=stockAnyDirectionalScale_cancel_reciprocal R S rp (fun u=>inv_mul_cancel₀ (rp u).ne')
  right_inv:=stockAnyDirectionalScale_cancel_reciprocal S R (fun u=>inv_pos.mpr (rp u)) (fun u=>mul_inv_cancel₀ (rp u).ne')
  continuous_toFun:=every_continuous_direction_profile_on_a_compact_real_normed_space_sphere_has_a_continuous_whole_directional_scaling R
  continuous_invFun:=every_continuous_direction_profile_on_a_compact_real_normed_space_sphere_has_a_continuous_whole_directional_scaling S}
 refine ⟨H,stockAnyDirectionalScale_zero R,?_,?_⟩
 · intro x nz;change stockAnyDirectionalScale R x=_;simp only [stockAnyDirectionalScale,dif_neg nz]
 · intro u
   have nz:u.val≠0:=ne_of_mem_sphere u.property one_ne_zero
   have dir:stockAnyUnitRay u.val nz=u:=by
     apply Subtype.ext
     change ‖u.val‖⁻¹ • u.val=u.val
     rw [mem_sphere_zero_iff_norm.mp u.property,inv_one,one_smul]
   change stockAnyDirectionalScale R u.val=_
   rw [stockAnyDirectionalScale,dif_neg nz,dir]
end
end GenuineControlledDiskTaming

open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- At every original label where the drawing is genuinely radially
homogeneous and nonsingular on a full material shell, every sufficiently
small PHYSICAL norm level is literally the frontier of an exact material
star disk. The entire disk is marked by one ambient radial homeomorphism;
no polyhedral assumption, mesh, finite angles or ambient image injectivity
is used. Later finite segment-book calculus applies to its actual frontier. -/
theorem every_exact_local_radially_homogeneous_drawing_with_a_nonsingular_material_shell_has_small_actual_physical_norm_sublevel_disks
 {E V:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][Nontrivial E]
 [NormedAddCommGroup V][NormedSpace ℝ V]
 (K:Set E)(g:C(K,V))(p:K)(r:ℝ)(rp:0<r)(whole:closedBall p.val r⊆K)
 (radial:∀x:K,x.val∈closedBall p.val r→∀t:ℝ,t∈Icc 0 1→
    ∃y:K,y.val=p.val+t • (x.val-p.val)∧g y=g p+t • (g x-g p))
 (shell:∀x:K,x.val∈sphere p.val r → g x≠g p):
 ∃ m : ℝ, 0 < m ∧ ∀ ρ : ℝ, 0 < ρ → ρ < m →
 let P:Set E:=Subtype.val '' {x:K|x.val∈closedBall p.val r∧dist (g x) (g p)≤ρ}
 ∃H:E≃ₜE,H 0=p.val∧H '' closedBall (0:E) 1=P∧
  H '' sphere (0:E) 1=frontier P∧
  frontier P=Subtype.val '' {x:K|x.val∈closedBall p.val r∧dist (g x) (g p)=ρ}∧
  IsCompact P∧closure (interior P)=P∧P⊆ball p.val r:=by
 classical
 let U:=sphere (0:E) 1
 have ue:U.Nonempty:=NormedSpace.sphere_nonempty.mpr zero_le_one
 let v(u:U):K:=⟨p.val+r • u.val,whole (by
   rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos rp,mem_sphere_zero_iff_norm.mp u.property,mul_one])⟩
 have vc:Continuous v:=by
   apply Continuous.subtype_mk
   change Continuous (fun u:U=>p.val+r • u.val)
   fun_prop
 have vs(u:U):(v u).val∈sphere p.val r:=by
   rw [mem_sphere,dist_eq_norm]
   change ‖p.val+r • u.val-p.val‖=r
   rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos rp,mem_sphere_zero_iff_norm.mp u.property,mul_one]
 let d:C(U,ℝ):=⟨fun u=>dist (g (v u)) (g p),(g.continuous.comp vc).dist continuous_const⟩
 have dp(u:U):0<d u:=dist_pos.mpr (shell (v u) (vs u))
 letI:CompactSpace U:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
 have un:(univ:Set U).Nonempty:=by obtain ⟨x,xm⟩:=ue;exact ⟨⟨x,xm⟩,mem_univ _⟩
 obtain ⟨u0,_,opt⟩:=isCompact_univ.exists_isMinOn un d.continuous.continuousOn
 let m:=d u0
 have mp:0 < m:=dp u0
 have lower(u:U):m≤d u:=opt (mem_univ u)
 refine ⟨m,mp,?_⟩
 intro ρ ρp ρm
 let R:C(U,ℝ):=⟨fun u=>ρ*r/d u,continuous_const.div d.continuous (fun u=>(dp u).ne')⟩
 have Rpos(u:U):0<R u:=div_pos (mul_pos ρp rp) (dp u)
 have Rsmall(u:U):R u<r:=by
   change ρ*r/d u<r
   exact (div_lt_iff₀ (dp u)).mpr (by nlinarith [show ρ<d u from ρm.trans_le (lower u)])
 obtain ⟨J,jzero,jform,jrim⟩:=every_positive_continuous_directional_radius_profile_in_any_finite_dimensional_real_normed_space_has_one_exact_radial_ambient_homeomorphism R Rpos
 let H:E≃ₜE:=J.trans (Homeomorph.addLeft p.val)
 have formula(x:E):H x=p.val+J x:=rfl
 have center:H 0=p.val:=by rw [formula,jzero,add_zero]
 have length(x:E)(nz:x≠0):dist (H x) p.val=R (stockAnyUnitRay x nz)*‖x‖:=by
   rw [formula,jform x nz,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (Rpos _)]
 have inside(x:E)(xm:x∈closedBall (0:E) 1):H x∈ball p.val r:=by
   by_cases z:x=0
   · subst x;rw [center];exact mem_ball_self rp
   · rw [mem_ball,length x z]
     exact (mul_le_of_le_one_right (Rpos _).le (mem_closedBall_zero_iff.mp xm)).trans_lt (Rsmall _)
 have exactRead(x:E)(y:K)(yx:y.val=H x)(yb:y.val∈closedBall p.val r):
      dist (g y) (g p)=ρ*‖x‖:=by
   by_cases z:x=0
   · subst x
     have eq:y=p:=Subtype.ext (yx.trans center)
     subst y;simp
   let u:U:=stockAnyUnitRay x z
   have xp:0<‖x‖:=norm_pos_iff.mpr z
   have repr:‖x‖ • u.val=x:=by
     change ‖x‖ • (‖x‖⁻¹ • x)=x
     rw [smul_smul,mul_inv_cancel₀ xp.ne',one_smul]
   let t:=R u*‖x‖/r
   have tp:0≤t:=div_nonneg (mul_nonneg (Rpos u).le (norm_nonneg _)) rp.le
   have tu:t≤1:=by
     change R u*‖x‖/r≤1
     rw [div_le_iff₀ rp,one_mul]
     rw [yx,mem_closedBall,length x z] at yb
     exact yb
   have vb:(v u).val∈closedBall p.val r:=sphere_subset_closedBall (vs u)
   obtain ⟨q,qr,qg⟩:=radial (v u) vb t ⟨tp,tu⟩
   have qy:q=y:=by
     apply Subtype.ext
     rw [qr,yx,formula,jform x z]
     change p.val+t • (p.val+r • u.val-p.val)=p.val+R u • x
     rw [add_sub_cancel_left,smul_smul]
     have coeff:t*r=R u*‖x‖:=by dsimp [t];field_simp [rp.ne']
     rw [coeff,←smul_smul,repr]
   rw [←qy,qg,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg tp,←dist_eq_norm]
   change t*d u=ρ*‖x‖
   dsimp [t,R]
   field_simp [rp.ne',(dp u).ne']
 let P:Set E:=Subtype.val '' {x:K|x.val∈closedBall p.val r∧dist (g x) (g p)≤ρ}
 have image:H '' closedBall (0:E) 1=P:=by
   ext y;constructor
   · rintro ⟨x,xm,rfl⟩
     have b: H x∈closedBall p.val r:=ball_subset_closedBall (inside x xm)
     let z:K:=⟨H x,whole b⟩
     refine ⟨z,⟨b,?_⟩,rfl⟩
     rw [exactRead x z rfl b]
     simpa using mul_le_of_le_one_right ρp.le (mem_closedBall_zero_iff.mp xm)
   · rintro ⟨y,⟨yb,yd⟩,rfl⟩
     let x:=H.symm y.val
     have hx:H x=y.val:=H.apply_symm_apply _
     refine ⟨x,mem_closedBall_zero_iff.mpr ?_,hx⟩
     have rd:=exactRead x y hx.symm yb
     have hi:ρ*‖x‖≤ρ:=rd ▸ yd
     by_contra! bad
     have strict:=mul_lt_mul_of_pos_left bad ρp
     linarith
 have front:H '' sphere (0:E) 1=frontier P:=by
   rw [←image,←H.image_frontier,frontier_closedBall _ one_ne_zero]
 have level:frontier P=Subtype.val '' {x:K|x.val∈closedBall p.val r∧dist (g x) (g p)=ρ}:=by
   rw [←front]
   ext y;constructor
   · rintro ⟨x,xm,rfl⟩
     have b:H x∈closedBall p.val r:=ball_subset_closedBall (inside x (sphere_subset_closedBall xm))
     let z:K:=⟨H x,whole b⟩
     refine ⟨z,⟨b,?_⟩,rfl⟩
     rw [exactRead x z rfl b,mem_sphere_zero_iff_norm.mp xm,mul_one]
   · rintro ⟨y,⟨yb,yd⟩,rfl⟩
     let x:=H.symm y.val
     have hx:H x=y.val:=H.apply_symm_apply _
     refine ⟨x,mem_sphere_zero_iff_norm.mpr ?_,hx⟩
     have rd:=exactRead x y hx.symm yb
     exact mul_left_cancel₀ ρp.ne' (by rw [mul_one,←rd,yd])
 have compact:IsCompact P:=image ▸ (isCompact_closedBall _ _).image H.continuous
 have reg:closure (interior P)=P:=by
   rw [←image,←H.image_interior,←H.image_closure,interior_closedBall _ one_ne_zero,closure_ball _ one_ne_zero]
 refine ⟨H,center,image,front,level,compact,reg,?_⟩
 intro y ym
 obtain ⟨x,xm,rfl⟩:=image.symm.le ym
 exact inside x xm
end
end GenuineControlledDiskTaming

open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Entire inverse physical sphere in a finite affine raw stock is an
exact finite raw polygonal segment book at all sufficiently small
positive radial levels, even with arbitrary layer coincidences and
nonrigid carriers. A compact bank missing the physical center has a
uniform positive gap. Every bank that can meet the nearby physical
sphere therefore contains a true preimage of that center, so each
active signed affine norm-face reading is necessarily nonconstant.
All labeled material seams and boundary endpoints are retained. -/
theorem every_finite_affine_raw_stock_has_exact_finite_whole_material_segment_books_for_all_sufficiently_small_physical_polyhedral_norm_level_spheres
 {E I J:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][Finite I][Finite J]
 (K:Set RawCoordinatePair)(Q:I→Set RawCoordinatePair)(cover:K=⋃i,Q i)
 (qc:∀i,IsCompact (Q i)∧Convex ℝ (Q i))
 (g:K→E)(A:I→RawCoordinatePair→ᵃ[ℝ]E)(form:∀i(x:K),x.val∈Q i→ g x=A i x.val)
 (L:J→E→L[ℝ]ℝ)(lower:∀x j,L j x≤‖x‖)(attain:∀x:E,∃j,L j x=‖x‖)
 (y:E):
 ∃d:ℝ,0<d∧∀ρ:ℝ,0<ρ→ρ<d→
  ∃S:Finset (RawCoordinatePair×RawCoordinatePair),
   Subtype.val '' {x:K|dist (g x) y=ρ}=stockRawSegmentBook S∧
   ∀u∈S,∃i,segment ℝ u.1 u.2⊆Q i:=by
 classical
 let P(i:I):Set E:=(A i) '' Q i
 let D(i:I):Set E:=if y∈P i then ∅ else P i
 have cc(i:I):IsClosed (D i):=by
   dsimp only [D]
   split
   · exact isClosed_empty
   · exact ((qc i).1.image (A i).continuous_of_finiteDimensional).isClosed
 have closed:IsClosed (⋃i,D i):=isClosed_iUnion_of_finite cc
 have notmem:y∉⋃i,D i:=by
   intro h
   obtain ⟨i,im⟩:=mem_iUnion.mp h
   by_cases e:y∈P i <;>simp [D,e] at im
 obtain ⟨d,dp,room⟩:=Metric.isOpen_iff.mp closed.isOpen_compl y notmem
 have active(i:I)(x:RawCoordinatePair)(xm:x∈Q i)(near:dist (A i x) y<d):y∈P i:=by
   by_contra off
   have h:A i x∈D i:=by
     dsimp only [D]
     rw [if_neg off]
     exact ⟨x,xm,rfl⟩
   exact room (mem_ball.mpr near) (mem_iUnion.mpr ⟨i,h⟩)
 refine ⟨d,dp,?_⟩
 intro ρ rp rd
 let R(i:I)(j:J):RawCoordinatePair→ᵃ[ℝ]ℝ:=(L j).toLinearMap.toAffineMap.comp (A i)-AffineMap.const ℝ RawCoordinatePair (L j y)
 have read(i:I)(j:J)(x:RawCoordinatePair):R i j x=L j (A i x-y):=by simp [R,map_sub]
 let B(i:I):Set RawCoordinatePair:=Q i∩⋂j,(R i j) ⁻¹' Iic ρ
 have bc(i:I):IsCompact (B i):=(qc i).1.inter_right (isClosed_iInter (fun j=>isClosed_Iic.preimage (R i j).continuous_of_finiteDimensional))
 have bv(i:I):Convex ℝ (B i):=(qc i).2.inter (convex_iInter fun j=>(convex_Iic ρ).affine_preimage (R i j))
 have normtest(x:E):‖x‖≤ρ↔∀j,L j x≤ρ:=by
   constructor
   · exact fun h j=>(lower x j).trans h
   · intro h
     obtain ⟨j,e⟩:=attain x
     exact e ▸ h j
 let W(k:I×J):Set RawCoordinatePair:=B k.1∩{x|R k.1 k.2 x=ρ}
 have level(x:RawCoordinatePair)(i:I):
    x∈Q i ∧ dist (A i x) y=ρ ↔ ∃j,x∈W (i,j):=by
   constructor
   · rintro ⟨xm,e⟩
     have en:‖A i x-y‖=ρ:=by simpa only [dist_eq_norm] using e
     obtain ⟨j,jm⟩:=attain (A i x-y)
     refine ⟨j,⟨xm,mem_iInter.mpr fun k=>?_⟩,?_⟩
     · change R i k x≤ρ
       rw [read,←en]
       exact lower _ _
     · change R i j x=ρ
       rw [read,jm,en]
   · rintro ⟨j,⟨xm,all⟩,e⟩
     have upper:‖A i x-y‖≤ρ:=(normtest _).mpr (fun k=>by rw [←read];exact mem_iInter.mp all k)
     have lo:ρ≤‖A i x-y‖:=by have z:=lower (A i x-y) j;rw [←read,e] at z;exact z
     exact ⟨xm,by rw [dist_eq_norm];exact le_antisymm upper lo⟩
 let Z:={k:I×J//(W k).Nonempty}
 letI:Fintype Z:=Fintype.ofFinite Z
 have each(k:Z):∃a b:RawCoordinatePair,W k.val=segment ℝ a b:=by
   obtain ⟨x,xm⟩:=k.property
   obtain ⟨qi,xlev⟩:=(level x k.val.1).mpr ⟨k.val.2,xm⟩
   obtain ⟨p,pm,ep⟩:=active k.val.1 x qi (xlev.trans_lt rd)
   have zero:R k.val.1 k.val.2 p=0:=by rw [read,ep,sub_self,map_zero]
   have nz:∃u v,R k.val.1 k.val.2 u≠R k.val.1 k.val.2 v:=⟨x,p,by rw [xm.2,zero];exact rp.ne'⟩
   obtain ⟨_,_,_,clip⟩:=every_nonconstant_real_affine_raw_pair_level_has_exact_faithful_coordinate_and_compact_convex_clips_are_closed_segments (R k.val.1 k.val.2) nz ρ
   exact clip (B k.val.1) (bc k.val.1) (bv k.val.1) k.property
 choose a b eq using each
 let S:=Finset.univ.image (fun k:Z=>(a k,b k))
 have sub(i:I):Q i⊆K:=by intro x xm;rw [cover];exact mem_iUnion.mpr ⟨i,xm⟩
 refine ⟨S,?_,?_⟩
 · ext x;constructor
   · rintro ⟨p,pm,rfl⟩
     have h:p.val∈⋃i,Q i:=by rw [←cover];exact p.property
     obtain ⟨i,im⟩:=mem_iUnion.mp h
     have e:dist (A i p.val) y=ρ:=by rw [←form i p im];exact pm
     obtain ⟨j,jm⟩:=(level p.val i).mp ⟨im,e⟩
     let k:Z:=⟨(i,j),⟨p.val,jm⟩⟩
     have m:p.val∈segment ℝ (a k) (b k):=eq k ▸ jm
     exact mem_iUnion.mpr ⟨⟨(a k,b k),Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩,m⟩
   · intro h
     obtain ⟨u,um⟩:=mem_iUnion.mp h
     obtain ⟨k,_,e⟩:=Finset.mem_image.mp u.property
     rw [←e] at um
     have w:x∈W k.val:=(eq k).symm ▸ um
     obtain ⟨xm,lev⟩:=(level x k.val.1).mpr ⟨k.val.2,w⟩
     let p:K:=⟨x,sub k.val.1 xm⟩
     exact ⟨p,by change dist (g p) y=ρ;rw [form k.val.1 p xm];exact lev,rfl⟩
 · intro u um
   obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp um
   refine ⟨k.val.1,?_⟩
   intro z zm
   have h:z∈W k.val:=(eq k).symm ▸ zm
   exact h.1.1
end
end GenuineControlledDiskTaming

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact whole-stock material bank for any simultaneous list of physical
closed polyhedral-norm sublevels, including an independently specified
convex material window. No preexisting triangulation is required. -/
theorem every_finite_affine_polygonal_stock_physical_norm_sublevel_clipped_to_a_closed_convex_window_has_an_exact_finite_closed_convex_material_cover
 {E V I J:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V][Finite I][Finite J]
 (K:Set E)(Q:I→Set E)(cov:K=⋃i,Q i)(qc:∀i,IsClosed (Q i)∧Convex ℝ (Q i))
 (g:K→V)(A:I→E→ᵃ[ℝ]V)(form:∀i,∀x:K,x.val∈Q i → g x=A i x.val)
 (L:J→V →L[ℝ]ℝ)(lower:∀x j,L j x≤‖x‖)(attain:∀x:V,∃j,L j x=‖x‖)
 (y:V)(ρ:ℝ)(W:Set E)(wc:IsClosed W)(wv:Convex ℝ W):
 let P:Set E:=Subtype.val '' {x:K|x.val∈W∧dist (g x) y≤ρ}
 ∃B:I→Set E,P=⋃i,B i∧(∀i,IsClosed (B i)∧Convex ℝ (B i))∧∀i,B i⊆Q i:=by
 classical
 dsimp only
 let B(i:I):Set E:=Q i∩W∩⋂j, ((L j).toLinearMap.toAffineMap.comp (A i)-AffineMap.const ℝ E (L j y)) ⁻¹' Iic ρ
 have test(i:I)(x:E):x∈B i↔x∈Q i∧x∈W∧dist (A i x) y≤ρ:=by
   change x∈Q i∩W∩ (⋂j, ((L j).toLinearMap.toAffineMap.comp (A i)-AffineMap.const ℝ E (L j y)) ⁻¹' Iic ρ)↔_
   simp only [mem_inter_iff,mem_iInter,mem_preimage,mem_Iic]
   have read(j:J):((L j).toLinearMap.toAffineMap.comp (A i)-AffineMap.const ℝ E (L j y)) x=L j (A i x-y):=by simp [map_sub]
   simp only [read,dist_eq_norm]
   constructor
   · rintro ⟨⟨a,b⟩,h⟩
     obtain ⟨j,jm⟩:=attain (A i x-y)
     exact ⟨a,b,jm ▸ h j⟩
   · rintro ⟨a,b,h⟩
     exact ⟨⟨a,b⟩,fun j=>(lower _ j).trans h⟩
 have sub(i:I):Q i⊆K:=fun x xm=>cov.symm.le (mem_iUnion.mpr ⟨i,xm⟩)
 refine ⟨B,?_,?_,fun i x xm=>(test i x).mp xm |>.1⟩
 · ext x;constructor
   · rintro ⟨z,⟨zw,zd⟩,rfl⟩
     obtain ⟨i,im⟩:=mem_iUnion.mp (cov.le z.property)
     exact mem_iUnion.mpr ⟨i,(test i z.val).mpr ⟨im,zw,by rw [←form i z im];exact zd⟩⟩
   · intro xm
     obtain ⟨i,im⟩:=mem_iUnion.mp xm
     obtain ⟨iq,iw,id⟩:=(test i x).mp im
     let z:K:=⟨x,sub i iq⟩
     exact ⟨z,⟨iw,by rw [form i z iq];exact id⟩,rfl⟩
 · intro i
   exact ⟨((qc i).1.inter wc).inter (isClosed_iInter fun j=>isClosed_Iic.preimage (((L j).toLinearMap.toAffineMap.comp (A i)-AffineMap.const ℝ E (L j y))).continuous_of_finiteDimensional),
    ((qc i).2.inter wv).inter (convex_iInter fun j=>(convex_Iic ρ).affine_preimage _)⟩

/-- Outside every finite set of genuine open physical polyhedral norm
balls is an exact finite closed convex material cover on the original
finite-affine stock. Each original signed norm face supplies one possible
nonnegative witness per center, so the cover involves only a finite
cartesian product and retains all original boundary level labels. -/
theorem every_finite_affine_stock_outside_finitely_many_actual_open_physical_polyhedral_norm_balls_has_an_exact_finite_closed_convex_original_material_cover
 {E V I J M:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V][Finite I][Finite J][Finite M]
 (K:Set E)(Q:I→Set E)(cov:K=⋃i,Q i)(qc:∀i,IsClosed (Q i)∧Convex ℝ (Q i))
 (g:K→V)(A:I→E→ᵃ[ℝ]V)(form:∀i,∀x:K,x.val∈Q i → g x=A i x.val)
 (L:J→V →L[ℝ]ℝ)(lower:∀x j,L j x≤‖x‖)(attain:∀x:V,∃j,L j x=‖x‖)
 (y:M→V)(ρ:M→ℝ):
 let O:Set E:=Subtype.val '' {x:K|∀a:M,ρ a≤dist (g x) (y a)}
 ∃B:(I×(M→J))→Set E,O=⋃j,B j∧(∀j,IsClosed (B j)∧Convex ℝ (B j))∧∀j,B j⊆Q j.1:=by
 classical
 dsimp only
 let B(j:I×(M→J)):Set E:=Q j.1∩⋂a:M,((L (j.2 a)).toLinearMap.toAffineMap.comp (A j.1)-AffineMap.const ℝ E (L (j.2 a) (y a))) ⁻¹' Ici (ρ a)
 have read(i:I)(j:J)(a:M)(x:E):((L j).toLinearMap.toAffineMap.comp (A i)-AffineMap.const ℝ E (L j (y a))) x=L j (A i x-y a):=by simp [map_sub]
 have test(x:E)(i:I):x∈Q i∧(∀a:M,ρ a≤dist (A i x) (y a))↔∃f:M→J,x∈B (i,f):=by
   constructor
   · rintro ⟨xm,h⟩
     have witness(a:M):∃j:J,ρ a≤L j (A i x-y a):=by
       obtain ⟨j,jm⟩:=attain (A i x-y a)
       exact ⟨j,jm ▸ (by simpa only [dist_eq_norm] using h a)⟩
     choose f below using witness
     refine ⟨f,xm,mem_iInter.mpr fun a=>?_⟩
     change ρ a≤((L (f a)).toLinearMap.toAffineMap.comp (A i)-AffineMap.const ℝ E (L (f a) (y a))) x
     rw [read];exact below a
   · rintro ⟨f,xm,h⟩
     refine ⟨xm,fun a=>?_⟩
     have hi:=mem_iInter.mp h a
     change ρ a≤((L (f a)).toLinearMap.toAffineMap.comp (A i)-AffineMap.const ℝ E (L (f a) (y a))) x at hi
     rw [read] at hi
     rw [dist_eq_norm]
     exact hi.trans (lower _ _)
 have sub(i:I):Q i⊆K:=fun x xm=>cov.symm.le (mem_iUnion.mpr ⟨i,xm⟩)
 refine ⟨B,?_,?_,fun j x xm=>xm.1⟩
 · ext x;constructor
   · rintro ⟨z,zd,rfl⟩
     obtain ⟨i,im⟩:=mem_iUnion.mp (cov.le z.property)
     obtain ⟨f,fm⟩:=(test z.val i).mp ⟨im,fun a=>by rw [←form i z im];exact zd a⟩
     exact mem_iUnion.mpr ⟨(i,f),fm⟩
   · intro xm
     obtain ⟨⟨i,f⟩,im⟩:=mem_iUnion.mp xm
     obtain ⟨iq,id⟩:=(test x i).mpr ⟨f,im⟩
     let z:K:=⟨x,sub i iq⟩
     exact ⟨z,fun a=>by rw [form i z iq];exact id a,rfl⟩
 · intro j
   exact ⟨(qc j.1).1.inter (isClosed_iInter fun a=>isClosed_Ici.preimage (((L (j.2 a)).toLinearMap.toAffineMap.comp (A j.1)-AffineMap.const ℝ E (L (j.2 a) (y a)))).continuous_of_finiteDimensional),
    (qc j.1).2.inter (convex_iInter fun a=>(convex_Ici (ρ a)).affine_preimage _)⟩
end
end GenuineControlledDiskTaming
end

open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- All actual interior finite contact owners of a genuinely finite-affine
material drawing can simultaneously be isolated by disjoint material
balls and one positive physical level radius. The resulting EXACT physical
sublevel regions are compact regular marked topological disks, have the
actual physical level as their entire frontier, and cover precisely the
original stock omitted by the closed physical exterior. Every original
label on the outside (including every physical level) is globally
singleton. Old singular sheets need not be injective within any one
contact cluster. -/
theorem every_finite_interior_collision_family_of_a_finite_affine_raw_stock_has_exact_disjoint_marked_physical_level_owner_disks_and_a_faithful_closed_original_outside
 {I J B:Type*}[Finite I][Finite J][Finite B]
 (K:Set RawCoordinatePair)(kc:IsCompact K)(Q:B→Set RawCoordinatePair)
 (cov:K=⋃b,Q b)(qc:∀b,IsCompact (Q b)∧Convex ℝ (Q b))
 (g:C(K,SpatialCoordinateTriple))(A:B→RawCoordinatePair→ᵃ[ℝ]SpatialCoordinateTriple)
 (form:∀b,∀x:K,x.val∈Q b → g x=A b x.val)(ai:∀b,Function.Injective (A b).linear)
 (p:I→K)(pi:Function.Injective p)(inside:∀i,(p i).val∈interior K)
 (y:J→SpatialCoordinateTriple)(yi:Function.Injective y)(owner:I→J)
 (own:∀i,g (p i)=y (owner i))
 (allFiber:∀j,∀x:K,g x=y j→∃i,owner i=j∧p i=x)
 (collisions:∀x z:K,x≠z → g x=g z → ∃i,p i=x)
 (ε:ℝ)(ep:0<ε):
 ∃r:I→ℝ,(∀i,0<r i)∧(∀i,closedBall (p i).val (r i)⊆K)∧(∀i j,i≠j→Disjoint (closedBall (p i).val (r i)) (closedBall (p j).val (r j)))∧
 ∃ρ:ℝ,0<ρ∧2*ρ<ε∧
  (∀j k,j≠k→Disjoint (closedBall (y j) ρ) (closedBall (y k) ρ))∧
 let P(i:I):Set RawCoordinatePair:=Subtype.val '' {x:K|x.val∈closedBall (p i).val (r i)∧dist (g x) (y (owner i))≤ρ}
 let O:Set RawCoordinatePair:=Subtype.val '' {x:K|∀j:J,ρ≤dist (g x) (y j)}
 (∀i,∃H:RawCoordinatePair≃ₜRawCoordinatePair,H 0=(p i).val∧
   H '' closedBall (0:RawCoordinatePair) 1=P i∧H '' sphere (0:RawCoordinatePair) 1=frontier (P i))∧
 (∀i,IsCompact (P i)∧closure (interior (P i))=P i∧P i⊆ball (p i).val (r i))∧
 (∀i,frontier (P i)=Subtype.val '' {x:K|x.val∈closedBall (p i).val (r i)∧dist (g x) (y (owner i))=ρ})∧
 (∀j,∃S:Finset (RawCoordinatePair×RawCoordinatePair),
   Subtype.val '' {x:K|dist (g x) (y j)=ρ}=stockRawSegmentBook S)∧
 K=O∪⋃i,P i∧(∀i,O∩P i=frontier (P i))∧
 (∀x:K,x.val∈O→∀z:K,g x=g z→x=z):=by
 classical
 have activeLocal(i:I):∃b:ℝ,0<b∧closedBall (p i).val b⊆K∧
    (∀x:K,x.val∈closedBall (p i).val b→∀j,x.val∈Q j→(p i).val∈Q j)∧
    ∀x:K,x.val∈closedBall (p i).val b→∀t:ℝ,t∈Icc 0 1→∃z:K,
      z.val=(p i).val+t • (x.val-(p i).val)∧g z=g (p i)+t • (g x-g (p i)):=
   every_continuous_finite_affine_drawing_is_exactly_positively_radial_homogeneous_near_every_true_interior_material_label
     K Q cov (fun j=>(qc j).1.isClosed) g A form (p i) (inside i)
 choose b bp bk active radial using activeLocal
 have inject:Function.Injective (fun i:I=>(p i).val):=fun a b eq=>pi (Subtype.ext eq)
 obtain ⟨r,rr,dis⟩:=every_finite_family_of_distinct_metric_points_has_pairwise_disjoint_closed_balls_with_strictly_positive_prescribed_radius_bounds
   (fun i:I=>(p i).val) inject b bp
 have small(i:I):closedBall (p i).val (r i)⊆closedBall (p i).val (b i):=closedBall_subset_closedBall (rr i).2.le
 have rk(i:I):closedBall (p i).val (r i)⊆K:=(small i).trans (bk i)
 have shell(i:I)(x:K)(xs:x.val∈sphere (p i).val (r i)):g x≠g (p i):=by
   intro eq
   obtain ⟨j,jm⟩:=mem_iUnion.mp (cov.le x.property)
   have pm:=active i x (small i (sphere_subset_closedBall xs)) j jm
   have e:A j x.val=A j (p i).val:=(form j x jm).symm.trans (eq.trans (form j (p i) pm))
   have lin:(A j).linear (x.val-(p i).val)=0:=by
     rw [show (A j).linear (x.val-(p i).val)=A j x.val-A j (p i).val from (A j).linearMap_vsub _ _,e,sub_self]
   have same:x.val=(p i).val:=sub_eq_zero.mp (ai j (lin.trans (map_zero _).symm))
   have h:=mem_sphere.mp xs
   rw [same,dist_self] at h
   exact (rr i).1.ne' h.symm
 have star(i:I):∃ m : ℝ, 0 < m ∧ ∀ ρ : ℝ, 0 < ρ → ρ < m →
    let P:Set RawCoordinatePair:=Subtype.val '' {x:K|x.val∈closedBall (p i).val (r i)∧dist (g x) (g (p i))≤ρ}
    ∃H:RawCoordinatePair≃ₜRawCoordinatePair,H 0=(p i).val∧H '' closedBall (0:RawCoordinatePair) 1=P∧
      H '' sphere (0:RawCoordinatePair) 1=frontier P∧
      frontier P=Subtype.val '' {x:K|x.val∈closedBall (p i).val (r i)∧dist (g x) (g (p i))=ρ}∧
      IsCompact P∧closure (interior P)=P∧P⊆ball (p i).val (r i):=
    every_exact_local_radially_homogeneous_drawing_with_a_nonsingular_material_shell_has_small_actual_physical_norm_sublevel_disks
      K g (p i) (r i) (rr i).1 (rk i) (fun x xm=>radial i x (small i xm)) (shell i)
 choose m mp astar using star
 let W(j:J):Set RawCoordinatePair:=⋃i:{i:I//owner i=j},ball (p i.val).val (r i.val)
 have wo(j:J):IsOpen (W j):=isOpen_iUnion (fun _=>isOpen_ball)
 have fiber(j:J)(x:K)(eq:g x=y j):x.val∈W j:=by
   obtain ⟨i,ij,rfl⟩:=allFiber j x eq
   exact mem_iUnion.mpr ⟨⟨i,ij⟩,mem_ball_self (rr i).1⟩
 have phys(j:J):∃d:ℝ,0<d∧∀x:K,dist (g x) (y j)≤d→x.val∈W j:=
   every_continuous_drawing_of_compact_stock_has_a_positive_physical_fiber_isolation_radius_for_any_open_material_neighborhood_of_the_entire_fiber K kc g (y j) (W j) (wo j) (fiber j)
 choose d dp isolevel using phys
 have books(j:J):∃d':ℝ,0<d'∧∀ρ:ℝ,0<ρ→ρ<d'→
   ∃S:Finset (RawCoordinatePair×RawCoordinatePair),
   Subtype.val '' {x:K|dist (g x) (y j)=ρ}=stockRawSegmentBook S∧
   ∀u∈S,∃b,segment ℝ u.1 u.2⊆Q b:=
   every_finite_affine_raw_stock_has_exact_finite_whole_material_segment_books_for_all_sufficiently_small_physical_polyhedral_norm_level_spheres
    K Q cov qc g A form stockTripleSignedCoordinateReading actual_spatial_triple_max_norm_is_exactly_the_maximum_of_its_six_signed_linear_coordinate_readings.1 actual_spatial_triple_max_norm_is_exactly_the_maximum_of_its_six_signed_linear_coordinate_readings.2 (y j)
 choose e ep' levels using books
 obtain ⟨s,sb,pdis⟩:=every_finite_family_of_distinct_metric_points_has_pairwise_disjoint_closed_balls_with_strictly_positive_prescribed_radius_bounds y yi (fun _=>ε/3) (fun _=>by positivity)
 obtain ⟨δ,δp,δm⟩:=every_finite_positive_real_bound_book_has_one_common_strictly_smaller_positive_radius m mp
 obtain ⟨α,αp,αj⟩:=every_finite_positive_real_bound_book_has_one_common_strictly_smaller_positive_radius
   (fun j=>min (d j) (min (e j) (s j))) (fun j=>lt_min (dp j) (lt_min (ep' j) (sb j).1))
 let ρ:=min (ε/3) (min δ α)
 have ρp:0<ρ:=lt_min (by positivity) (lt_min δp αp)
 have err:2*ρ<ε:=by linarith [min_le_left (ε/3) (min δ α)]
 have ρm(i:I):ρ < m i:=(min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (δm i))
 have ρa:ρ≤α:=(min_le_right _ _).trans (min_le_right _ _)
 have ρd(j:J):ρ<d j:=(ρa.trans_lt (αj j)).trans_le (min_le_left _ _)
 have ρe(j:J):ρ<e j:=(ρa.trans_lt (αj j)).trans_le ((min_le_right _ _).trans (min_le_left _ _))
 have ρs(j:J):ρ<s j:=(ρa.trans_lt (αj j)).trans_le ((min_le_right _ _).trans (min_le_right _ _))
 have disphys(j k:J)(ne:j≠k):Disjoint (closedBall (y j) ρ) (closedBall (y k) ρ):=
   (pdis j k ne).mono (closedBall_subset_closedBall (ρs j).le) (closedBall_subset_closedBall (ρs k).le)
 let P(i:I):Set RawCoordinatePair:=Subtype.val '' {x:K|x.val∈closedBall (p i).val (r i)∧dist (g x) (y (owner i))≤ρ}
 let O:Set RawCoordinatePair:=Subtype.val '' {x:K|∀j:J,ρ≤dist (g x) (y j)}
 have patch(i:I):∃H:RawCoordinatePair≃ₜRawCoordinatePair,H 0=(p i).val∧
   H '' closedBall (0:RawCoordinatePair) 1=P i∧H '' sphere (0:RawCoordinatePair) 1=frontier (P i)∧
   frontier (P i)=Subtype.val '' {x:K|x.val∈closedBall (p i).val (r i)∧dist (g x) (y (owner i))=ρ}∧
   IsCompact (P i)∧closure (interior (P i))=P i∧P i⊆ball (p i).val (r i):=by
   simpa only [own i,P] using astar i ρ ρp (ρm i)
 choose H center chart rimchart border pc reg ps using patch
 refine ⟨r,fun i=>(rr i).1,rk,dis,ρ,ρp,err,disphys,
   fun i=>⟨H i,center i,chart i,rimchart i⟩,fun i=>⟨pc i,reg i,ps i⟩,border,?_,?_,?_,?_⟩
 · intro j
   obtain ⟨S,eq,_⟩:=levels j ρ ρp (ρe j)
   exact ⟨S,eq⟩
 · ext x;constructor
   · intro xm
     let z:K:=⟨x,xm⟩
     by_cases out:∀j:J,ρ≤dist (g z) (y j)
     · exact Or.inl ⟨z,out,rfl⟩
     · push_neg at out
       obtain ⟨j,below⟩:=out
       have h:=isolevel j z (below.le.trans (ρd j).le)
       obtain ⟨i,im⟩:=mem_iUnion.mp h
       exact Or.inr (mem_iUnion.mpr ⟨i.val,⟨z,⟨ball_subset_closedBall im,by rw [i.property];exact below.le⟩,rfl⟩⟩)
   · rintro (⟨z,_,rfl⟩|h)
     · exact z.property
     · obtain ⟨i,z,_,rfl⟩:=mem_iUnion.mp h
       exact z.property
 · intro i
   rw [border i]
   ext x;constructor
   · rintro ⟨⟨z,zo,rfl⟩,⟨w,⟨wb,wd⟩,we⟩⟩
     have e':w=z:=Subtype.ext we
     subst w
     exact ⟨z,⟨wb,le_antisymm wd (zo (owner i))⟩,rfl⟩
   · rintro ⟨z,⟨zb,zd⟩,rfl⟩
     refine ⟨⟨z,?_,rfl⟩,⟨z,⟨zb,zd.le⟩,rfl⟩⟩
     intro j
     by_cases same:j=owner i
     · rw [same,zd]
     · by_contra! h
       exact disjoint_left.mp (disphys j (owner i) same) (mem_closedBall.mpr h.le) (mem_closedBall.mpr zd.le)
 · intro x xo z eq
   by_contra ne
   obtain ⟨i,ip⟩:=collisions x z ne eq
   obtain ⟨w,wo,we⟩:=xo
   have wx:w=x:=Subtype.ext we
   subst w
   have h:=wo (owner i)
   rw [←ip,own i,dist_self] at h
   exact ρp.not_ge h
end
end GenuineControlledDiskTaming







end

/- Source component Dec30ExactEndpointAndWholeGraphTubesSpokesAndDeletionFoundationsJoinedV3; verified SHA256 11dfa251cb9b8dc244ff6f40693f5a13f29fc798ea94b3ad5435a583d2877424. -/
section
/- Exact source component draft-dec30-open-preconnected-route-two-exact-endpoint-connectors-simple-arc-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact geometric union law for finite segment books. -/
theorem normed_material_segment_book_of_a_finite_union_is_exact_geometric_union
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][DecidableEq E]
 (S T:Finset (E×E)):
 normedMaterialSegmentBook (S∪T)=normedMaterialSegmentBook S∪normedMaterialSegmentBook T:=by
 classical
 ext x;constructor
 · intro h
   obtain ⟨u,ux⟩:=mem_iUnion.mp h
   rcases Finset.mem_union.mp u.property with a|b
   · exact Or.inl (mem_iUnion.mpr ⟨⟨u.val,a⟩,ux⟩)
   · exact Or.inr (mem_iUnion.mpr ⟨⟨u.val,b⟩,ux⟩)
 · rintro (h|h)
   · obtain ⟨u,ux⟩:=mem_iUnion.mp h
     exact mem_iUnion.mpr ⟨⟨u.val,Finset.mem_union.mpr (Or.inl u.property)⟩,ux⟩
   · obtain ⟨u,ux⟩:=mem_iUnion.mp h
     exact mem_iUnion.mpr ⟨⟨u.val,Finset.mem_union.mpr (Or.inr u.property)⟩,ux⟩

theorem normed_material_segment_book_of_a_singleton_is_the_exact_closed_segment
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](a b:E):
 normedMaterialSegmentBook ({(a,b)}:Finset (E×E))=segment ℝ a b:=by
 classical
 ext x;constructor
 · intro h
   obtain ⟨u,ux⟩:=mem_iUnion.mp h
   have e:u.val=(a,b):=Finset.mem_singleton.mp u.property
   change x ∈ segment ℝ u.val.1 u.val.2 at ux
   rw [e] at ux;exact ux
 · intro h
   exact mem_iUnion.mpr ⟨⟨(a,b),by simp⟩,h⟩

/-- A preconnected route inside an open normed neighborhood, with two
exact exterior endpoint connectors into that route, admits one genuine
simple polygonal arc between those original exterior labels. The
entire new arc lies in the open neighborhood except possibly the two
prescribed endpoints, even if the connector paths or middle route
intersected themselves. -/
theorem every_preconnected_route_inside_an_open_neighborhood_with_two_exact_endpoint_connectors_into_it_has_one_simple_polygonal_arc_between_the_original_endpoint_marks_lying_inside_except_those_marks
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (R U:Set E)(rc:IsPreconnected R)(uo:IsOpen U)(sub:R ⊆ U)
 (a b p q:E)(ab:a ≠ b)(pr:p ∈ R)(qr:q ∈ R)
 (ap:segment ℝ a p ⊆ U∪{a})(qb:segment ℝ q b ⊆ U∪{b}):
 ∃(n:ℕ),0 < n ∧ ∃v:Fin (n+1) → E,
  v 0=a ∧ v (Fin.last n)=b ∧ Function.Injective v ∧ 
  (∀i:Fin n,segment ℝ (v i.castSucc) (v i.succ) ⊆ U∪({a,b}:Set E)) ∧ 
  (∀i:Fin n,Disjoint (openSegment ℝ (v i.castSucc) (v i.succ)) (range v)) ∧ 
  ∀i j:Fin n,i ≠ j  → 
  segment ℝ (v i.castSucc) (v i.succ)∩segment ℝ (v j.castSucc) (v j.succ) ⊆ 
  ({v i.castSucc,v i.succ}:Set E)∩{v j.castSucc,v j.succ}:=by
 classical
 have mid:∃S:Finset (E×E),IsPreconnected (normedMaterialSegmentBook S) ∧ 
    p ∈ normedMaterialSegmentBook S ∧ q ∈ normedMaterialSegmentBook S ∧ normedMaterialSegmentBook S ⊆ U:=by
   by_cases e:p=q
   · refine ⟨{(p,q)},?_⟩
     rw [normed_material_segment_book_of_a_singleton_is_the_exact_closed_segment]
     refine ⟨(convex_segment (𝕜:=ℝ) _ _).isPreconnected,left_mem_segment ℝ _ _,right_mem_segment ℝ _ _,?_⟩
     rw [←e,segment_same]
     intro x xm
     rw [mem_singleton_iff.mp xm];exact sub pr
   · obtain ⟨m,mp,w,wa,wb,wu,ws⟩:=
       every_two_points_of_a_preconnected_set_inside_an_open_real_normed_neighborhood_can_be_joined_by_an_exact_finite_nondegenerate_segment_chain_inside_that_neighborhood
         R U rc uo sub p q pr qr e
     let S:=Finset.univ.image (fun i:Fin m=>(w i.castSucc,w i.succ))
     obtain ⟨eq,conn⟩:=every_finite_consecutive_segment_chain_has_one_preconnected_exact_finite_geometric_segment_book m w
     refine ⟨S,conn,?_,?_,?_⟩
     · apply eq.symm.le
       let i:Fin m:=⟨0,mp⟩
       exact mem_iUnion.mpr ⟨i,by change p ∈ segment ℝ (w 0) (w i.succ);rw [wa];exact left_mem_segment ℝ _ _⟩
     · apply eq.symm.le
       let i:Fin m:=⟨m-1,by omega⟩
       have ei:i.succ=Fin.last m:=Fin.ext (by simp [i];omega)
       exact mem_iUnion.mpr ⟨i,by rw [ei,wb];exact right_mem_segment ℝ _ _⟩
     · intro x xm
       obtain ⟨i,xi⟩:=mem_iUnion.mp (eq.le xm)
       exact (ws i).2 xi
 obtain ⟨S,conn,pm,qm,su⟩:=mid
 let T:=S∪({(a,p)}:Finset (E×E))∪{(q,b)}
 have eq:normedMaterialSegmentBook T=(normedMaterialSegmentBook S∪segment ℝ a p)∪segment ℝ q b:=by
   dsimp [T]
   rw [normed_material_segment_book_of_a_finite_union_is_exact_geometric_union,normed_material_segment_book_of_a_finite_union_is_exact_geometric_union]
   rw [normed_material_segment_book_of_a_singleton_is_the_exact_closed_segment,normed_material_segment_book_of_a_singleton_is_the_exact_closed_segment]
 have allConn:IsPreconnected (normedMaterialSegmentBook T):=by
   rw [eq]
   have left:IsPreconnected (normedMaterialSegmentBook S∪segment ℝ a p):=
     IsPreconnected.union' ⟨p,pm,right_mem_segment ℝ _ _⟩ conn (convex_segment (𝕜:=ℝ) _ _).isPreconnected
   exact IsPreconnected.union' ⟨q,Or.inl qm,left_mem_segment ℝ _ _⟩ left (convex_segment (𝕜:=ℝ) _ _).isPreconnected
 have am:a ∈ normedMaterialSegmentBook T:=eq.symm.le (Or.inl (Or.inr (left_mem_segment ℝ _ _)))
 have bm:b ∈ normedMaterialSegmentBook T:=eq.symm.le (Or.inr (right_mem_segment ℝ _ _))
 have allSub:normedMaterialSegmentBook T ⊆ U∪({a,b}:Set E):=by
   intro x xm
   rcases eq.le xm with (h|h)|h
   · exact Or.inl (su h)
   · rcases ap h with h|h
     · exact Or.inl h
     · exact Or.inr (by simp only [mem_insert_iff,mem_singleton_iff] at h ⊢;exact Or.inl h)
   · rcases qb h with h|h
     · exact Or.inl h
     · exact Or.inr (by simp only [mem_insert_iff,mem_singleton_iff] at h ⊢;exact Or.inr h)
 obtain ⟨n,np,v,va,vb,vi,_,vs,off,cross⟩:=
   every_preconnected_actual_finite_straight_segment_book_contains_one_geometrically_simple_polygonal_arc_between_any_two_distinct_original_named_points
     T allConn a b am bm ab
 exact ⟨n,np,v,va,vb,vi,fun i=>(vs i).trans allSub,off,cross⟩
end
end GenuineControlledDiskTaming


end

/- Exact source component draft-dec30-finite-ball-family-exact-visible-endpoint-connector-in-open-tube-v2.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A boundary mark of exactly one ball, strictly exterior to all the
other finitely many balls, admits one exact outward connector in any
prescribed open neighborhood. The connector enters the strict common
exterior and every sufficiently nearby point of that exterior is
visible from its outer endpoint by a true straight segment lying
inside that same open neighborhood and common exterior. -/
theorem every_exact_boundary_mark_of_one_finite_polyhedral_norm_ball_in_an_open_tube_strictly_exterior_to_all_the_other_finitely_many_balls_has_one_visible_exact_endpoint_connector_into_the_common_open_exterior
 {E J I:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][Finite J][Finite I]
 (L:J → E→L[ℝ]ℝ)(lower:∀x j,L j x ≤ ‖x‖)(attain:∀x:E,∃j,L j x=‖x‖)
 (p:I → E)(r:ℝ)(rp:0 < r)(i:I)(z:E)(W:Set E)(wo:IsOpen W)(zw:z ∈ W)
 (mark:dist z (p i)=r)(others:∀j,j ≠ i  →  r < dist z (p j)):
 let U:=W∩⋂j:I,(fun x:E=>dist x (p j)) ⁻¹' Ioi r
 ∃d:ℝ,0 < d ∧ ∃w ∈ U,
  segment ℝ z w ⊆ U∪{z} ∧ ∀x ∈ U,dist x z < d  →  segment ℝ x w ⊆ U:=by
 classical
 dsimp only
 let K:={j:I//j ≠ i}
 let V:Set E:=W∩⋂j:K,(fun x:E=>dist x (p j.val)) ⁻¹' Ioi r
 have vo:IsOpen V:=wo.inter (isOpen_iInter_of_finite (fun j=>isOpen_Ioi.preimage (continuous_id.dist continuous_const)))
 have zv:z ∈ V:=⟨zw,mem_iInter.mpr (fun j=>others j.val j.property)⟩
 obtain ⟨η,ηp,room⟩:=Metric.isOpen_iff.mp vo z zv
 let U:Set E:=W∩⋂j:I,(fun x:E=>dist x (p j)) ⁻¹' Ioi r
 have read(x:E)(xm:x ∈ ball z η)(own:r < dist x (p i)):x ∈ U:=by
   have h:=room xm
   refine ⟨h.1,mem_iInter.mpr ?_⟩
   intro j
   by_cases e:j=i
   · exact e.symm ▸ own
   · exact mem_iInter.mp h.2 ⟨j,e⟩
 obtain ⟨d,dp,act⟩:=
   every_true_boundary_point_of_a_finite_polyhedral_norm_ball_has_arbitrarily_small_outward_radial_connectors_seeing_all_sufficiently_nearby_strict_exterior_points
     L lower attain (p i) z r rp mark
 obtain ⟨w,ws,wo',segOpen,visible⟩:=act (η/2) (by positivity)
 have wb:w ∈ ball z η:=ws.trans (by linarith)
 have wu:w ∈ U:=read w wb wo'
 refine ⟨min d η,lt_min dp ηp,w,wu,?_,?_⟩
 · intro x xm
   have around:x ∈ ball z η:=(convex_ball z η).segment_subset (mem_ball_self ηp) wb xm
   by_cases e:x=z
   · exact Or.inr (by simpa using e)
   · apply Or.inl
     apply read x around
     by_cases h:x=w
     · exact h.symm ▸ wo'
     · exact segOpen x (mem_openSegment_of_ne_left_right (fun k=>e k.symm) (fun k=>h k.symm) xm)
 · intro x xu xz y ym
   have xb:x ∈ ball z η:=xz.trans_le (min_le_right _ _)
   have around:y ∈ ball z η:=(convex_ball z η).segment_subset xb wb ym
   have own:r < dist x (p i):=mem_iInter.mp xu.2 i
   exact read y around (visible x (xz.trans_le (min_le_left _ _)) own y ym)
end
end GenuineControlledDiskTaming



end

/- Exact source component draft-dec30-finite-embedded-marked-arc-graph-exact-disjoint-vertex-balls-middle-tubes-v2.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- All edge arcs of a genuine embedded finite marked graph admit
simultaneously chosen positive disjoint vertex balls, exact spherical
last-exit/first-entry marks and pairwise disjoint open middle-arc
tubes. Every middle arc point strictly avoids every closed vertex
ball except the two exact spherical endpoint marks. No polygonal
assumption, regularity, or prior radius/tube selection is supplied.
This is the actual compact separation data for whole planar graph
polygonalization with all original vertex labels exact. -/
theorem every_finite_embedded_marked_arc_graph_has_one_exact_simultaneous_disjoint_vertex_ball_and_middle_arc_tube_system_with_arbitrarily_small_radius
 {V A X:Type*}[Finite V][Finite A][MetricSpace X]
 (p:V → X)(pi:Function.Injective p)(a b:A → V)(ab:∀e,a e ≠ b e)
 (f:A → C(ℝ,X))(fa:∀e,f e 0=p (a e))(fb:∀e,f e 1=p (b e))
 (vertex:∀e v t,t ∈ Icc (0:ℝ) 1 → f e t=p v → (t=0 ∧ a e=v) ∨ (t=1 ∧ b e=v))
 (edge:∀e d,e ≠ d → ∀s t,s ∈ Ioo (0:ℝ) 1 → t ∈ Ioo (0:ℝ) 1 → f e s ≠ f d t)
 (ε:ℝ)(ep:0 < ε):
 ∃r:ℝ,0 < r ∧ r < ε ∧ 
  (∀v w,v ≠ w → Disjoint (closedBall (p v) r) (closedBall (p w) r)) ∧ 
 ∃s t:A → ℝ,
  (∀e,0 < s e ∧ s e < t e ∧ t e < 1) ∧ 
  (∀e,dist (f e (s e)) (p (a e))=r ∧ dist (f e (t e)) (p (b e))=r) ∧ 
  (∀e,∀v,v ≠ a e  →  r < dist (f e (s e)) (p v)) ∧ 
  (∀e,∀v,v ≠ b e  →  r < dist (f e (t e)) (p v)) ∧ 
  (∀e x,x ∈ Ioo (s e) (t e) → ∀v,r < dist (f e x) (p v)) ∧ 
 ∃W:A → Set X,(∀e,IsOpen (W e)) ∧ 
  (∀e,∀x ∈ Icc (s e) (t e),f e x ∈ W e) ∧ 
  (∀e d,e ≠ d → Disjoint (W e) (W d)) ∧ 
  ∀e,∀z ∈ W e,∃x ∈ Icc (s e) (t e),dist z (f e x) < ε:=by
 classical
 let θ:ℝ:=1/3
 have tp:0 < θ:=by norm_num [θ]
 have th:θ < 1/2:=by norm_num [θ]
 have thetaOne:θ < 1:=by norm_num [θ]
 let K(e:A)(v:V):Set ℝ:=
    if v=a e then Icc θ 1 else if v=b e then Icc 0 (1-θ) else Icc 0 1
 have kc(e:A)(v:V):IsCompact (K e v):=by
   dsimp only [K];split_ifs <;>exact isCompact_Icc
 have avoid(e:A)(v:V):p v ∉ f e '' K e v:=by
   rintro ⟨x,xm,eq⟩
   have h:=vertex e v x
   by_cases va:v=a e
   · have room:x ∈ Icc θ 1:=by simpa [K,va] using xm
     have full:x ∈ Icc (0:ℝ) 1:=⟨tp.le.trans room.1,room.2⟩
     rcases h full eq with z|o
     · linarith [z.1,room.1,tp]
     · exact ab e (va.symm.trans o.2.symm)
   · by_cases vb:v=b e
     · have room:x ∈ Icc (0:ℝ) (1-θ):=by simpa [K,va,vb,(ab e).symm] using xm
       have full:x ∈ Icc (0:ℝ) 1:=⟨room.1,room.2.trans (by linarith)⟩
       rcases h full eq with z|o
       · exact va z.2.symm
       · linarith [o.1,room.2,tp]
     · have room:x ∈ Icc (0:ℝ) 1:=by simpa [K,va,vb] using xm
       rcases h room eq with z|o
       · exact va z.2.symm
       · exact vb o.2.symm
 have bound(e:A)(v:V):∃δ:ℝ,0 < δ ∧ ∀x ∈ K e v,δ < dist (f e x) (p v):=by
   have co:IsOpen ((f e '' K e v)ᶜ):=((kc e v).image (f e).continuous).isClosed.isOpen_compl
   obtain ⟨d,dp,room⟩:=Metric.isOpen_iff.mp co (p v) (avoid e v)
   refine ⟨d/2,by positivity,?_⟩
   intro x xm
   have h:d ≤ dist (f e x) (p v):=by
     by_contra! h
     exact (room h) ⟨x,xm,rfl⟩
   linarith
 choose δ dp δb using bound
 obtain ⟨rv,rvb,rvdis⟩:=
   every_finite_family_of_distinct_metric_points_has_pairwise_disjoint_closed_balls_with_strictly_positive_prescribed_radius_bounds p pi (fun _=>ε) (fun _=>ep)
 obtain ⟨d,dp',below⟩:=every_finite_positive_real_bound_book_has_one_common_strictly_smaller_positive_radius (fun z:A×V=>δ z.1 z.2) (fun z=>dp z.1 z.2)
 obtain ⟨h,hp,hb⟩:=every_finite_positive_real_bound_book_has_one_common_strictly_smaller_positive_radius rv (fun v=>(rvb v).1)
 let r:=min (ε/2) (min d h)
 have rp:0 < r:=lt_min (by positivity) (lt_min dp' hp)
 have re:r < ε:=(min_le_left _ _).trans_lt (by linarith)
 have rd:r ≤ d:=(min_le_right _ _).trans (min_le_left _ _)
 have rh:r ≤ h:=(min_le_right _ _).trans (min_le_right _ _)
 have dis(v w:V)(ne:v ≠ w):Disjoint (closedBall (p v) r) (closedBall (p w) r):=
   (rvdis v w ne).mono (closedBall_subset_closedBall (rh.trans (hb v).le)) (closedBall_subset_closedBall (rh.trans (hb w).le))
 have clear(e:A)(v:V)(x:ℝ)(xm:x ∈ K e v):r < dist (f e x) (p v):=
   (rd.trans (below (e,v)).le).trans_lt (δb e v x xm)
 have left(e:A):∀x ∈ Icc θ 1,r < dist (f e x) (p (a e)):=by
   intro x xm;exact clear e (a e) x (by simpa [K] using xm)
 have right(e:A):∀x ∈ Icc (0:ℝ) (1-θ),r < dist (f e x) (p (b e)):=by
   intro x xm;exact clear e (b e) x (by simpa [K,(ab e).symm] using xm)
 have times(e:A):∃s t:ℝ,0 < s ∧ s < θ ∧ 1-θ < t ∧ t < 1 ∧ s < t ∧ 
    dist (f e s) (p (a e))=r ∧ dist (f e t) (p (b e))=r ∧ 
    (∀x ∈ Ioc s t,r < dist (f e x) (p (a e))) ∧ 
    ∀x ∈ Ico s t,r < dist (f e x) (p (b e)):=
   every_continuous_arc_with_two_separated_endpoint_ball_time_windows_has_exact_last_exit_first_entry_spherical_marks_and_strictly_exterior_middle
     (f e) (p (a e)) (p (b e)) r θ rp tp th (fa e) (fb e) (left e) (right e)
 choose s t sp sl tr tl st sm tm so too using times
 have alwaysS(e:A)(v:V)(ne:v ≠ a e):r < dist (f e (s e)) (p v):=by
   by_contra! h
   exact disjoint_left.mp (dis (a e) v ne.symm) (show f e (s e) ∈ closedBall (p (a e)) r from (sm e).le) h
 have alwaysT(e:A)(v:V)(ne:v ≠ b e):r < dist (f e (t e)) (p v):=by
   by_contra! h
   exact disjoint_left.mp (dis (b e) v ne.symm) (show f e (t e) ∈ closedBall (p (b e)) r from (tm e).le) h
 have middle(e:A)(x:ℝ)(xm:x ∈ Ioo (s e) (t e))(v:V):r < dist (f e x) (p v):=by
   by_cases e1:v=a e
   · rw [e1];exact so e x ⟨xm.1,xm.2.le⟩
   · by_cases e2:v=b e
     · rw [e2];exact too e x ⟨xm.1.le,xm.2⟩
     · exact clear e v x (by simp only [K,if_neg e1,if_neg e2];exact ⟨(sp e).le.trans xm.1.le,xm.2.le.trans (tl e).le⟩)
 let M(e:A):Set X:=f e '' Icc (s e) (t e)
 have mc(e:A):IsCompact (M e):=isCompact_Icc.image (f e).continuous
 have md(e d:A)(ne:e ≠ d):Disjoint (M e) (M d):=by
   apply disjoint_left.mpr
   rintro _ ⟨x,xm,rfl⟩ ⟨y,ym,eq⟩
   exact edge e d ne x y ⟨(sp e).trans_le xm.1,xm.2.trans_lt (tl e)⟩ ⟨(sp d).trans_le ym.1,ym.2.trans_lt (tl d)⟩ eq.symm
 have tubeR(e d:A):∃ρ:ℝ,0 < ρ ∧ (e ≠ d → Disjoint (Metric.thickening ρ (M e)) (Metric.thickening ρ (M d))) :=by
   by_cases h:e=d
   · exact ⟨ε,ep,fun ne=>(ne h).elim⟩
   · obtain ⟨ρ,ρp,disj⟩:=(md e d h).exists_thickenings (mc e) (mc d).isClosed
     exact ⟨ρ,ρp,fun _=>disj⟩
 choose ρ ρp ρdis using tubeR
 obtain ⟨k,kp,kb⟩:=every_finite_positive_real_bound_book_has_one_common_strictly_smaller_positive_radius (fun z:A×A=>ρ z.1 z.2) (fun z=>ρp z.1 z.2)
 let k':=min (ε/2) k
 have kp':0 < k':=lt_min (by positivity) kp
 have ksmall:k' < ε:=(min_le_left _ _).trans_lt (by linarith)
 let W(e:A):Set X:=Metric.thickening k' (M e)
 refine ⟨r,rp,re,dis,s,t,fun e=>⟨sp e,st e,tl e⟩,fun e=>⟨sm e,tm e⟩,alwaysS,alwaysT,middle,W,fun _=>Metric.isOpen_thickening,?_,?_,?_⟩
 · intro e x xm
   exact Metric.self_subset_thickening kp' _ ⟨x,xm,rfl⟩
 · intro e d ne
   have bound:k' ≤ ρ e d:=(min_le_right _ _).trans (kb (e,d)).le
   exact (ρdis e d ne).mono (Metric.thickening_mono bound _) (Metric.thickening_mono bound _)
 · intro e z zm
   obtain ⟨w,⟨x,xm,rfl⟩,d⟩:=Metric.mem_thickening_iff.mp zm
   exact ⟨x,xm,d.trans ksmall⟩
end
end GenuineControlledDiskTaming



end

/- Exact source component draft-dec30-middle-arc-family-actual-radial-spokes-exact-shared-vertex-incidence-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact radial distance bound on the entire marked segment from a
center to an actual positive spherical mark, strict except at that
specific marked sphere endpoint. -/
theorem every_exact_radial_segment_to_a_positive_spherical_mark_lies_in_the_original_closed_ball_and_only_its_mark_can_lie_on_the_sphere
 {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
 (c z:X)(r:ℝ)(rp:0 < r)(zr:dist z c=r):
 (∀x ∈ segment ℝ c z,dist x c ≤ r) ∧ 
 ∀x ∈ segment ℝ c z,x ≠ z → dist x c < r:=by
 have read(t:ℝ)(tn:0 ≤ t):
    dist (AffineMap.lineMap (k:=ℝ) c z t) c=t*r:=by
   rw [dist_eq_norm,AffineMap.lineMap_apply_module',add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg tn,←dist_eq_norm,zr]
 constructor
 · intro x xm
   rw [segment_eq_image_lineMap] at xm
   obtain ⟨t,tm,rfl⟩:=xm
   rw [read t tm.1]
   exact mul_le_of_le_one_left rp.le tm.2
 · intro x xm ne
   rw [segment_eq_image_lineMap] at xm
   obtain ⟨t,tm,rfl⟩:=xm
   have lt:t < 1:=lt_of_le_of_ne tm.2 (fun h=>ne (by rw [h,AffineMap.lineMap_apply_one]))
   rw [read t tm.1]
   exact mul_lt_of_lt_one_left rp lt

/-- For disjoint original marked vertex balls and pairwise disjoint
middle arc sets, whose only nonexterior points are their exact
spherical endpoint marks, adding all inner radial spokes gives
precisely the original cross-edge vertex incidences. No other
middle/spoke, spoke/spoke or original vertex collision can arise.
The index of the endpoints may be any finite type (in particular
the two ends of each actual graph edge). -/
theorem every_disjoint_middle_arc_family_with_exact_exterior_and_spherical_end_marks_has_only_the_original_shared_vertex_incidence_after_attaching_the_actual_radial_spokes
 {V A B X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
 (p:V → X)(r:ℝ)(rp:0 < r)
 (balls:∀v w,v ≠ w → Disjoint (closedBall (p v) r) (closedBall (p w) r))
 (root:A → B → V)(z:A → B → X)(M:A → Set X)
 (mark:∀e k,dist (z e k) (p (root e k))=r)(zm:∀e k,z e k ∈ M e)
 (middle:∀e,∀x ∈ M e,(∀k:B,x ≠ z e k) → ∀v:V,r < dist x (p v))
 (md:∀e d,e ≠ d → Disjoint (M e) (M d)):
 let F(e:A):Set X:=M e∪⋃k:B,segment ℝ (p (root e k)) (z e k)
 (∀e d,e ≠ d → Disjoint (M e) (⋃k:B,segment ℝ (p (root d k)) (z d k))) ∧ 
 (∀e d,e ≠ d → F e∩F d ⊆ range (fun k:B=>p (root e k))∩range (fun k:B=>p (root d k))) ∧ 
 (∀e v,p v ∈ F e ↔ ∃k:B,root e k=v):=by
 classical
 dsimp only
 let S(e:A)(k:B):Set X:=segment ℝ (p (root e k)) (z e k)
 let F(e:A):Set X:=M e∪⋃k:B,S e k
 have bounds(e:A)(k:B): (∀x ∈ S e k,dist x (p (root e k)) ≤ r) ∧ 
   ∀x ∈ S e k,x ≠ z e k → dist x (p (root e k)) < r:=
   every_exact_radial_segment_to_a_positive_spherical_mark_lies_in_the_original_closed_ball_and_only_its_mark_can_lie_on_the_sphere (p (root e k)) (z e k) r rp (mark e k)
 have pair(e d:A)(ne:e ≠ d)(k l:B):z e k ≠ z d l:=by
   intro eq
   exact disjoint_left.mp (md e d ne) (zm e k) (eq.symm ▸ zm d l)
 have noMS(e d:A)(ne:e ≠ d)(k:B)(x:X)(xe:x ∈ M e)(xs:x ∈ S d k):False:=by
   have xb:= (bounds d k).1 x xs
   by_cases hh:∀l:B,x ≠ z e l
   · exact (not_lt_of_ge xb) (middle e x xe hh (root d k))
   · push_neg at hh
     obtain ⟨l,eq⟩:=hh
     have sph:dist x (p (root e l))=r:=eq.symm ▸ mark e l
     by_cases same:root e l=root d k
     · have sr:dist x (p (root d k))=r:=by rw [←same,sph]
       by_cases h:x=z d k
       · exact pair e d ne l k (eq.symm.trans h)
       · exact (not_lt_of_ge sr.ge) ((bounds d k).2 x xs h)
     · exact disjoint_left.mp (balls (root e l) (root d k) same) sph.le xb
 have spoke(e d:A)(ne:e ≠ d)(k l:B)(x:X)(xe:x ∈ S e k)(xd:x ∈ S d l):
   x=p (root e k) ∧ x=p (root d l):=by
   by_cases same:root e k=root d l
   · have sm:dist (z d l) (p (root e k))=r:=by rw [same,mark]
     have h:=every_two_distinct_marks_on_one_positive_norm_sphere_give_exact_radial_segments_meeting_only_at_the_common_center
       (p (root e k)) (z e k) (z d l) r rp (mark e k) sm (pair e d ne k l)
     have z':x ∈ segment ℝ (p (root e k)) (z d l):=by rw [same];exact xd
     have m: x ∈ ({p (root e k)}:Set X):=h.1.le ⟨xe,z'⟩
     have eq:=mem_singleton_iff.mp m
     exact ⟨eq,eq.trans (congrArg p same)⟩
   · exact (disjoint_left.mp (balls (root e k) (root d l) same) ((bounds e k).1 x xe) ((bounds d l).1 x xd)).elim
 have mdis:∀e d,e ≠ d → Disjoint (M e) (⋃k:B,S d k):=by
   intro e d ne;apply disjoint_left.mpr
   intro x xe xs
   obtain ⟨k,xk⟩:=mem_iUnion.mp xs
   exact noMS e d ne k x xe xk
 refine ⟨mdis,?_,?_⟩
 · intro e d ne x xm
   rcases xm.1 with h|h <;>rcases xm.2 with j|j
   · exact (disjoint_left.mp (md e d ne) h j).elim
   · exact (disjoint_left.mp (mdis e d ne) h j).elim
   · exact (disjoint_left.mp (mdis d e ne.symm) j h).elim
   · obtain ⟨k,xk⟩:=mem_iUnion.mp h
     obtain ⟨l,xl⟩:=mem_iUnion.mp j
     obtain ⟨xe,xd⟩:=spoke e d ne k l x xk xl
     exact ⟨⟨k,xe.symm⟩,⟨l,xd.symm⟩⟩
 · intro e v
   constructor
   · intro h
     rcases h with m|s
     · by_cases hh:∀k:B,p v ≠ z e k
       · have v0:=middle e (p v) m hh v
         rw [dist_self] at v0
         linarith
       · push_neg at hh
         obtain ⟨k,eq⟩:=hh
         by_cases same:v=root e k
         · have sr:=mark e k
           rw [←same,←eq,dist_self] at sr
           linarith
         · have one:p v ∈ closedBall (p v) r:=mem_closedBall_self rp.le
           have two:p v ∈ closedBall (p (root e k)) r:=eq.symm ▸ (mark e k).le
           exact (disjoint_left.mp (balls v (root e k) same) one two).elim
     · obtain ⟨k,xk⟩:=mem_iUnion.mp s
       by_cases same:root e k=v
       · exact ⟨k,same⟩
       · exact (disjoint_left.mp (balls (root e k) v same) ((bounds e k).1 _ xk) (mem_closedBall_self rp.le)).elim
   · rintro ⟨k,rfl⟩
     exact Or.inr (mem_iUnion.mpr ⟨k,left_mem_segment ℝ _ _⟩)
end
end GenuineControlledDiskTaming


end

/- Exact source component draft-dec30-vertex-induced-subgraph-deletion-preconnected-geometric-remainder-v2.lean -/
section
open Set Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Deletion of a whole vertex-induced subgraph from a genuinely
embedded finite marked arc graph preserves preconnectedness whenever
the surviving discrete vertex graph is connected. This is the actual
geometric exposed-rim deletion criterion, retaining all open or
half-open incident edge arcs and excluding their deleted endpoints. -/
theorem every_vertex_induced_subgraph_deletion_from_a_genuine_embedded_marked_arc_graph_has_preconnected_geometric_remainder_if_its_surviving_discrete_vertices_are_connected
 {V A X:Type*}[TopologicalSpace X]
 (p:V → X)(pi:Function.Injective p)(a b:A → V)
 (f:A → C(ℝ,X))(fa:∀e,f e 0=p (a e))(fb:∀e,f e 1=p (b e))
 (vertex:∀e v t,t ∈ Icc (0:ℝ) 1 → f e t=p v → (t=0 ∧ a e=v) ∨ (t=1 ∧ b e=v))
 (cross:∀e d,e ≠ d → 
   (f e '' Icc (0:ℝ) 1)∩(f d '' Icc (0:ℝ) 1) ⊆ ({p (a e),p (b e)}:Set X)∩{p (a d),p (b d)})
 (Q:Set V):
 let S:={v:V//v ∉ Q}
 let r:S → S → Prop:=fun u v=>∃e,(a e=u.val ∧ b e=v.val) ∨ (b e=u.val ∧ a e=v.val)
 (∀u v:S,Relation.ReflTransGen r u v) → 
 let N:=range p∪⋃e:A,f e '' Icc (0:ℝ) 1
 let B:=p '' Q∪⋃e:{e:A//a e ∈ Q ∧ b e ∈ Q},f e.val '' Icc (0:ℝ) 1
 IsPreconnected (N\B):=by
 classical
 dsimp only
 let S:={v:V//v ∉ Q}
 let r:S → S → Prop:=fun u v=>∃e,(a e=u.val ∧ b e=v.val) ∨ (b e=u.val ∧ a e=v.val)
 intro reach
 let I:=Icc (0:ℝ) 1
 let E(e:A):Set X:=f e '' I
 let N:Set X:=range p∪⋃e:A,E e
 let B:Set X:=p '' Q∪⋃e:{e:A//a e ∈ Q ∧ b e ∈ Q},E e.val
 let K:=N\B
 let P(e:A):Set X:=E e\B
 have vLive(v:V)(vn:v ∉ Q):p v ∈ K:=by
   refine ⟨Or.inl (mem_range_self v),?_⟩
   rintro (h|h)
   · obtain ⟨w,wq,eq⟩:=h
     exact vn (pi eq ▸ wq)
   · obtain ⟨e,⟨t,tm,te⟩⟩:=mem_iUnion.mp h
     rcases vertex e.val v t tm te with x|x
     · exact vn (x.2 ▸ e.property.1)
     · exact vn (x.2 ▸ e.property.2)
 have subP(e:A):P e ⊆ K:=by
   intro x xm
   exact ⟨Or.inr (mem_iUnion.mpr ⟨e,xm.1⟩),xm.2⟩
 have dead(e:A)(ea:a e ∈ Q)(eb:b e ∈ Q):P e=∅:=by
   apply subset_antisymm _ (empty_subset _)
   intro x xm
   exact (xm.2 (Or.inr (mem_iUnion.mpr ⟨⟨e,ea,eb⟩,xm.1⟩))).elim
 have timeTest(e:A)(live:¬(a e ∈ Q ∧ b e ∈ Q))(t:ℝ)(tm:t ∈ I):
    f e t ∉ B  ↔  (t=0 → a e ∉ Q) ∧ (t=1 → b e ∉ Q):=by
   constructor
   · intro h
     constructor
     · intro te aq
       exact h (Or.inl ⟨a e,aq,by rw [te,fa]⟩)
     · intro te bq
       exact h (Or.inl ⟨b e,bq,by rw [te,fb]⟩)
   · rintro ⟨l,h⟩ (m|m)
     · obtain ⟨v,vq,eq⟩:=m
       rcases vertex e v t tm eq.symm with a|b
       · exact l a.1 (a.2.symm ▸ vq)
       · exact h b.1 (b.2.symm ▸ vq)
     · obtain ⟨d,xm⟩:=mem_iUnion.mp m
       have ne:e ≠ d.val:=fun eq=>live (by rw [eq];exact d.property)
       have ex:f e t ∈ E e:=⟨t,tm,rfl⟩
       have pair:=cross e d.val ne ⟨ex,xm⟩
       have old:∃v ∈ Q,f e t=p v:=by
         rcases mem_insert_iff.mp pair.2 with eq|eq
         · exact ⟨a d.val,d.property.1,eq⟩
         · exact ⟨b d.val,d.property.2,mem_singleton_iff.mp eq⟩
       obtain ⟨v,vq,eq⟩:=old
       rcases vertex e v t tm eq with a|b
       · exact l a.1 (a.2.symm ▸ vq)
       · exact h b.1 (b.2.symm ▸ vq)
 have image(e:A)(live:¬(a e ∈ Q ∧ b e ∈ Q)):
   P e=f e '' {t|t ∈ I ∧ (t=0 → a e ∉ Q) ∧ (t=1 → b e ∉ Q)}:=by
   ext x;constructor
   · rintro ⟨⟨t,tm,rfl⟩,notB⟩
     exact ⟨t,⟨tm,(timeTest e live t tm).mp notB⟩,rfl⟩
   · rintro ⟨t,⟨tm,ok⟩,rfl⟩
     exact ⟨⟨t,tm,rfl⟩,(timeTest e live t tm).mpr ok⟩
 have connected(e:A):IsPreconnected (P e):=by
   by_cases live:a e ∈ Q ∧ b e ∈ Q
   · rw [dead e live.1 live.2];exact isPreconnected_empty
   · rw [image e live]
     apply IsPreconnected.image _ (f e) (f e).continuous.continuousOn
     by_cases aq:a e ∈ Q
     · have bn:b e ∉ Q:=fun h=>live ⟨aq,h⟩
       have eq:{t:ℝ|t ∈ I ∧ (t=0 → a e ∉ Q) ∧ (t=1 → b e ∉ Q)}=Ioc 0 1:=by
         ext t;simp only [Set.mem_ofPred_eq,I,mem_Icc,mem_Ioc]
         constructor
         · rintro ⟨⟨tn,tb⟩,h,_⟩
           exact ⟨lt_of_le_of_ne tn (fun eq=>h eq.symm aq),tb⟩
         · intro tm
           exact ⟨⟨tm.1.le,tm.2⟩,fun eq=>(tm.1.ne eq.symm).elim,fun _=>bn⟩
       rw [eq];exact isPreconnected_Ioc
     · by_cases bq:b e ∈ Q
       · have eq:{t:ℝ|t ∈ I ∧ (t=0 → a e ∉ Q) ∧ (t=1 → b e ∉ Q)}=Ico 0 1:=by
           ext t;simp only [Set.mem_ofPred_eq,I,mem_Icc,mem_Ico]
           constructor
           · rintro ⟨⟨tn,tb⟩,_,h⟩
             exact ⟨tn,lt_of_le_of_ne tb (fun eq=>h eq bq)⟩
           · intro tm
             exact ⟨⟨tm.1,tm.2.le⟩,fun _=>aq,fun eq=>(tm.2.ne eq).elim⟩
         rw [eq];exact isPreconnected_Ico
       · have eq:{t:ℝ|t ∈ I ∧ (t=0 → a e ∉ Q) ∧ (t=1 → b e ∉ Q)}=Icc 0 1:=by ext t;simp [I,aq,bq]
         rw [eq];exact isPreconnected_Icc
 have aIn(e:A)(h:a e ∉ Q):p (a e) ∈ P e:=by
   exact ⟨⟨0,⟨le_rfl,by norm_num⟩,fa e⟩,(vLive (a e) h).2⟩
 have bIn(e:A)(h:b e ∉ Q):p (b e) ∈ P e:=by
   exact ⟨⟨1,⟨by norm_num,le_rfl⟩,fb e⟩,(vLive (b e) h).2⟩
 let Pieces:Sum S A → Set X:=fun k=>k.elim (fun v=>{p v.val}) P
 have ps(i:Sum S A):Pieces i ⊆ K:=by
   cases i with
   | inl v => intro x xm;rw [show x=p v.val from mem_singleton_iff.mp xm];exact vLive _ v.property
   | inr e => exact subP e
 have pc(i:Sum S A):IsPreconnected (Pieces i):=by
   cases i with
   | inl v => exact isPreconnected_singleton
   | inr e => exact connected e
 have cover(x:X)(xm:x ∈ K):∃(i:Sum S A)(v:S),x ∈ Pieces i ∧ p v.val ∈ Pieces i:=by
   rcases xm.1 with h|h
   · obtain ⟨v,rfl⟩:=h
     have vn:v ∉ Q:=fun q=>xm.2 (Or.inl ⟨v,q,rfl⟩)
     exact ⟨Sum.inl ⟨v,vn⟩,⟨v,vn⟩,mem_singleton _,mem_singleton _⟩
   · obtain ⟨e,xe⟩:=mem_iUnion.mp h
     have xp:x ∈ P e:=⟨xe,xm.2⟩
     by_cases an:a e ∉ Q
     · exact ⟨Sum.inr e,⟨a e,an⟩,xp,aIn e an⟩
     · have bn:b e ∉ Q:=by
         intro q
         have eq:=dead e (not_not.mp an) q
         exact notMem_empty _ (eq ▸ xp)
       exact ⟨Sum.inr e,⟨b e,bn⟩,xp,bIn e bn⟩
 have joined(u v:S)(h:r u v):∃i,p u.val ∈ Pieces i ∧ p v.val ∈ Pieces i:=by
   obtain ⟨e,eq|eq⟩:=h
   · refine ⟨Sum.inr e,?_,?_⟩
     · exact eq.1 ▸ aIn e (eq.1.symm ▸ u.property)
     · exact eq.2 ▸ bIn e (eq.2.symm ▸ v.property)
   · refine ⟨Sum.inr e,?_,?_⟩
     · exact eq.1 ▸ bIn e (eq.1.symm ▸ u.property)
     · exact eq.2 ▸ aIn e (eq.2.symm ▸ v.property)
 exact every_geometric_network_covered_by_preconnected_pieces_attached_to_a_discretely_connected_family_of_genuine_surviving_vertex_labels_is_preconnected
   K (fun v:S=>p v.val) Pieces ps pc (fun v=>vLive _ v.property) cover r joined reach
end
end GenuineControlledDiskTaming



end




end

/- Source component Dec30ExactActualGridTriangleChartsInducedRimsAndConnectedSurvivingNetworkJoinedV3; verified SHA256 6ed5ebd5ad15e69d84ce7d4b896817d520c366ae9e10de4b08123aa54e47b2e5. -/
section
/- Exact source component draft-dec30-actual-raw-grid-triangle-three-edge-frontier-and-marked-square-chart-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact whole three-edge frontier book of the true standard triangle. -/
theorem the_actual_standard_raw_triangle_frontier_is_exactly_its_three_closed_geometric_segments :
 frontier stockStandardClosedTriangle=
 (segment ℝ ((0:ℝ),(0:ℝ)) (1,0)∪segment ℝ ((0:ℝ),(0:ℝ)) (0,1))∪
 segment ℝ ((1:ℝ),(0:ℝ)) (0,1):=by
 have hc:=stock_standard_triangle_and_positive_square_are_closed_convex.1.1
 have sub:frontier stockStandardClosedTriangle ⊆ stockStandardClosedTriangle:=hc.frontier_subset
 have H(t:ℝ):AffineMap.lineMap (k:=ℝ) ((0:ℝ),(0:ℝ)) (1,0) t=(t,0):=by
   rw [AffineMap.lineMap_apply_module']
   apply Prod.ext <;>simp [smul_eq_mul]
 have V(t:ℝ):AffineMap.lineMap (k:=ℝ) ((0:ℝ),(0:ℝ)) (0,1) t=(0,t):=by
   rw [AffineMap.lineMap_apply_module']
   apply Prod.ext <;>simp [smul_eq_mul]
 have D(t:ℝ):AffineMap.lineMap (k:=ℝ) ((1:ℝ),(0:ℝ)) (0,1) t=(1-t,t):=by
   rw [AffineMap.lineMap_apply_module']
   apply Prod.ext <;>simp [smul_eq_mul] <;>ring
 ext x;constructor
 · intro xm
   have h:=sub xm
   have on: x.1=0 ∨ x.2=0 ∨ x.1+x.2=1:=(stock_standard_triangle_frontier_exact_on_its_actual_points x h).mp xm
   rcases on with a|b|c
   · apply Or.inl;apply Or.inr
     rw [segment_eq_image_lineMap]
     exact ⟨x.2,⟨h.2.1,by linarith [h.1,h.2.2]⟩,by rw [V];exact Prod.ext a.symm rfl⟩
   · apply Or.inl;apply Or.inl
     rw [segment_eq_image_lineMap]
     exact ⟨x.1,⟨h.1,by linarith [h.2.1,h.2.2]⟩,by rw [H];exact Prod.ext rfl b.symm⟩
   · apply Or.inr
     rw [segment_eq_image_lineMap]
     exact ⟨x.2,⟨h.2.1,by linarith [h.1,h.2.2]⟩,by rw [D];exact Prod.ext (by linarith) rfl⟩
 · rintro ((h|h)|h)
   · rw [segment_eq_image_lineMap] at h
     obtain ⟨t,tm,rfl⟩:=h
     rw [H]
     exact (stock_standard_triangle_frontier_exact_on_its_actual_points _ ⟨tm.1,le_rfl,by simpa using tm.2⟩).mpr (Or.inr (Or.inl rfl))
   · rw [segment_eq_image_lineMap] at h
     obtain ⟨t,tm,rfl⟩:=h
     rw [V]
     exact (stock_standard_triangle_frontier_exact_on_its_actual_points _ ⟨le_rfl,tm.1,by simpa using tm.2⟩).mpr (Or.inl rfl)
   · rw [segment_eq_image_lineMap] at h
     obtain ⟨t,tm,rfl⟩:=h
     rw [D]
     exact (stock_standard_triangle_frontier_exact_on_its_actual_points _ ⟨by linarith [tm.2],tm.1,by linarith⟩).mpr (Or.inr (Or.inr (by ring)))

/-- The actual three edge indices of each closed triangular unit
cell, using the original global edge book. -/
def rawGridFaceEdge {N:ℕ}(f:RawGridFace N):Fin 3 → RawGridEdge N:=
 if f.2 then
  ![Sum.inl (f.1.1,f.1.2.castSucc),Sum.inr (Sum.inl (f.1.1.castSucc,f.1.2)),Sum.inr (Sum.inr f.1)]
 else
  ![Sum.inl (f.1.1,f.1.2.succ),Sum.inr (Sum.inl (f.1.1.succ,f.1.2)),Sum.inr (Sum.inr f.1)]

/-- Every actual finite grid triangle has an exact affine standard
triangle chart, whose complete frontier is its own three named
original edges and whose whole disk admits an exact marked
finite-affine centered-square chart. -/
theorem every_actual_raw_grid_triangular_face_has_an_exact_three_edge_frontier_and_one_faithful_marked_finite_affine_centered_square_disk_chart
 {N:ℕ}(f:RawGridFace N):
 let K:=rawGridFaceRegion f
 let D:=closedBall (0:RawCoordinatePair) 1
 frontier K=⋃k:Fin 3,segment ℝ (rawGridVertexPoint (rawGridEdgeStart (rawGridFaceEdge f k))) (rawGridVertexPoint (rawGridEdgeFinish (rawGridFaceEdge f k))) ∧ 
 ∃F:C(D,RawCoordinatePair),Function.Injective F ∧ range F=K ∧ 
  (∀x:D,F x ∈ frontier K ↔ x.val ∈ frontier D) ∧ HasFiniteAffineReadings D F:=by
 classical
 dsimp only
 let K:=rawGridFaceRegion f
 let i:ℝ:=f.1.1.val
 let j:ℝ:=f.1.2.val
 let c:RawCoordinatePair:=if f.2 then (i,j) else (i+1,j+1)
 let s:ℝ:=if f.2 then 1 else -1
 let A:RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair:=AffineMap.const ℝ RawCoordinatePair c+s • AffineMap.id ℝ RawCoordinatePair
 have lo(x:RawCoordinatePair)(h:f.2=true):A x=(i+x.1,j+x.2):=by apply Prod.ext <;>simp [A,c,s,h,smul_eq_mul]
 have hi(x:RawCoordinatePair)(h:f.2=false):A x=(i+1-x.1,j+1-x.2):=by apply Prod.ext <;>simp [A,c,s,h,smul_eq_mul,sub_eq_add_neg]
 have ai:Function.Injective A:=by
   intro x y he
   cases h:f.2
   · rw [hi x h,hi y h,Prod.mk.injEq] at he
     exact Prod.ext (by linarith [he.1]) (by linarith [he.2])
   · rw [lo x h,lo y h,Prod.mk.injEq] at he
     exact Prod.ext (by linarith [he.1]) (by linarith [he.2])
 have as':Function.Surjective A:=by
   intro x
   cases h:f.2
   · exact ⟨(i+1-x.1,j+1-x.2),by rw [hi _ h];apply Prod.ext <;>dsimp <;>ring⟩
   · exact ⟨(x.1-i,x.2-j),by rw [lo _ h];apply Prod.ext <;>dsimp <;>ring⟩
 let T:RawCoordinatePair≃ᵃ[ℝ]RawCoordinatePair:=AffineEquiv.ofBijective ⟨ai,as'⟩
 let U:RawCoordinatePair≃ₜRawCoordinatePair:={toEquiv:=T.toEquiv,continuous_toFun:=T.continuous_of_finiteDimensional,continuous_invFun:=T.symm.continuous_of_finiteDimensional}
 have image:T '' stockStandardClosedTriangle=K:=by
   ext x;constructor
   · rintro ⟨y,ym,rfl⟩
     change A y ∈ rawGridFaceRegion f
     change 0 ≤ y.1 ∧ 0 ≤ y.2 ∧ y.1+y.2 ≤ 1 at ym
     cases h:f.2
     · rw [hi y h]
       change i ≤ i+1-y.1 ∧ i+1-y.1 ≤ i+1 ∧ j ≤ j+1-y.2 ∧ j+1-y.2 ≤ j+1 ∧ 
         (if f.2 then (i+1-y.1)+(j+1-y.2) ≤ i+j+1 else i+j+1 ≤ (i+1-y.1)+(j+1-y.2))
       simp only [h,Bool.false_eq_true,if_false]
       exact ⟨by linarith [ym.2.1,ym.2.2],by linarith [ym.1],by linarith [ym.1,ym.2.2],by linarith [ym.2.1],by linarith [ym.2.2]⟩
     · rw [lo y h]
       change i ≤ i+y.1 ∧ i+y.1 ≤ i+1 ∧ j ≤ j+y.2 ∧ j+y.2 ≤ j+1 ∧ 
         (if f.2 then (i+y.1)+(j+y.2) ≤ i+j+1 else i+j+1 ≤ (i+y.1)+(j+y.2))
       simp only [h]
       change i ≤ i+y.1 ∧ i+y.1 ≤ i+1 ∧ j ≤ j+y.2 ∧ j+y.2 ≤ j+1 ∧ (i+y.1)+(j+y.2) ≤ i+j+1
       exact ⟨by linarith [ym.1],by linarith [ym.2.1,ym.2.2],by linarith [ym.2.1],by linarith [ym.1,ym.2.2],by linarith [ym.2.2]⟩
   · intro xm
     change i ≤ x.1 ∧ x.1 ≤ i+1 ∧ j ≤ x.2 ∧ x.2 ≤ j+1 ∧ (if f.2 then x.1+x.2 ≤ i+j+1 else i+j+1 ≤ x.1+x.2) at xm
     cases h:f.2
     · simp only [h,Bool.false_eq_true,if_false] at xm
       refine ⟨(i+1-x.1,j+1-x.2),⟨by dsimp;linarith [xm.2.1],by dsimp;linarith [xm.2.2.2.1],by dsimp;linarith [xm.2.2.2.2]⟩,?_⟩
       change A (i+1-x.1,j+1-x.2)=x
       rw [hi _ h];apply Prod.ext <;>dsimp <;>ring
     · simp only [h] at xm
       change i ≤ x.1 ∧ x.1 ≤ i+1 ∧ j ≤ x.2 ∧ x.2 ≤ j+1 ∧ x.1+x.2 ≤ i+j+1 at xm
       refine ⟨(x.1-i,x.2-j),⟨by dsimp;linarith [xm.1],by dsimp;linarith [xm.2.2.1],by dsimp;linarith [xm.2.2.2.2]⟩,?_⟩
       change A (x.1-i,x.2-j)=x
       rw [lo _ h];apply Prod.ext <;>dsimp <;>ring
 have front:frontier K=⋃k:Fin 3,segment ℝ (rawGridVertexPoint (rawGridEdgeStart (rawGridFaceEdge f k))) (rawGridVertexPoint (rawGridEdgeFinish (rawGridFaceEdge f k))):=by
   rw [←image]
   change frontier (U '' stockStandardClosedTriangle)=_
   rw [←U.image_frontier,the_actual_standard_raw_triangle_frontier_is_exactly_its_three_closed_geometric_segments,image_union,image_union]
   change (T.toAffineMap '' segment ℝ ((0:ℝ),(0:ℝ)) (1,0)∪T.toAffineMap '' segment ℝ ((0:ℝ),(0:ℝ)) (0,1))∪
     T.toAffineMap '' segment ℝ ((1:ℝ),(0:ℝ)) (0,1)=_
   rw [image_segment,image_segment,image_segment]
   change (segment ℝ (A (0,0)) (A (1,0))∪segment ℝ (A (0,0)) (A (0,1)))∪segment ℝ (A (1,0)) (A (0,1))=_
   have union3:(⋃k:Fin 3,segment ℝ (rawGridVertexPoint (rawGridEdgeStart (rawGridFaceEdge f k))) (rawGridVertexPoint (rawGridEdgeFinish (rawGridFaceEdge f k))))=
     (segment ℝ (rawGridVertexPoint (rawGridEdgeStart (rawGridFaceEdge f 0))) (rawGridVertexPoint (rawGridEdgeFinish (rawGridFaceEdge f 0))) ∪
      segment ℝ (rawGridVertexPoint (rawGridEdgeStart (rawGridFaceEdge f 1))) (rawGridVertexPoint (rawGridEdgeFinish (rawGridFaceEdge f 1)))) ∪
      segment ℝ (rawGridVertexPoint (rawGridEdgeStart (rawGridFaceEdge f 2))) (rawGridVertexPoint (rawGridEdgeFinish (rawGridFaceEdge f 2))):=by
     ext x;constructor
     · intro h
       obtain ⟨k,km⟩:=mem_iUnion.mp h
       fin_cases k
       · exact Or.inl (Or.inl km)
       · exact Or.inl (Or.inr km)
       · exact Or.inr km
     · rintro ((h|h)|h)
       · exact mem_iUnion.mpr ⟨0,h⟩
       · exact mem_iUnion.mpr ⟨1,h⟩
       · exact mem_iUnion.mpr ⟨2,h⟩
   rw [union3]
   cases h:f.2
   · rw [hi _ h,hi _ h,hi _ h]
     simp [rawGridFaceEdge,h,rawGridVertexPoint,rawGridEdgeStart,rawGridEdgeFinish,i,j]
     rw [segment_symm ℝ ((f.1.1.val:ℝ)+1,(f.1.2.val:ℝ)+1) ((f.1.1.val:ℝ),(f.1.2.val:ℝ)+1),
       segment_symm ℝ ((f.1.1.val:ℝ)+1,(f.1.2.val:ℝ)+1) ((f.1.1.val:ℝ)+1,(f.1.2.val:ℝ))]
     rw [segment_symm ℝ ((f.1.1.val:ℝ),(f.1.2.val:ℝ)+1) ((f.1.1.val:ℝ)+1,(f.1.2.val:ℝ))]
   · rw [lo _ h,lo _ h,lo _ h]
     simp [rawGridFaceEdge,h,rawGridVertexPoint,rawGridEdgeStart,rawGridEdgeFinish,i,j]
 obtain ⟨S,_,dom⟩:=actual_centered_raw_max_norm_unit_square_has_exact_affine_coordinate_equivalence_to_the_positive_square
 obtain ⟨G,gi,gr,gb,n,Q,B,cov,closedconv,read⟩:=stock_positive_square_has_exact_marked_finite_affine_chart_onto_standard_triangle
 have moved:=every_exact_finite_affine_marked_stock_chart_transports_under_independent_genuine_ambient_affine_coordinate_equivalences
    stockUnitPositiveSquare stockStandardClosedTriangle S T G gi gr gb n Q B cov closedconv read
 obtain ⟨F,fi,fr,fb,Q',B',cover,banks,law⟩:=moved
 refine ⟨front,?_⟩
 have chart:∃F:C(S ⁻¹' stockUnitPositiveSquare,RawCoordinatePair),Function.Injective F ∧ range F=T '' stockStandardClosedTriangle ∧ 
   (∀x:S ⁻¹' stockUnitPositiveSquare,F x ∈ frontier (T '' stockStandardClosedTriangle) ↔ x.val ∈ frontier (S ⁻¹' stockUnitPositiveSquare)) ∧ 
   HasFiniteAffineReadings (S ⁻¹' stockUnitPositiveSquare) F:=
   ⟨F,fi,fr,fb,n,Q',B',cover,banks,law⟩
 rw [dom,image] at chart
 exact chart
end
end GenuineControlledDiskTaming


end

/- Exact source component draft-dec30-actual-grid-face-induced-three-edge-vertex-incidence-and-unique-witness-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- The three precise vertex labels of one actual closed grid face,
written in natural coordinates so that the connected deletion
criterion applies without any floating-point or geometric guess. -/
def rawGridFaceVertexLabels {N:ℕ}(f:RawGridFace N):Set (RawGridVertex N):=
 {v|(v.1.val=f.1.1.val ∨ v.1.val=f.1.1.val+1) ∧ 
    (v.2.val=f.1.2.val ∨ v.2.val=f.1.2.val+1) ∧ 
    if f.2 then v.1.val+v.2.val ≤ f.1.1.val+f.1.2.val+1
    else f.1.1.val+f.1.2.val+1 ≤ v.1.val+v.2.val}

/-- Every edge whose two original vertex labels belong to one face
is one of its exact three original edges, and conversely. This is
the crucial induced-subgraph condition, not just a cyclic rim. -/
theorem every_actual_raw_grid_triangular_face_is_its_exact_vertex_induced_three_edge_subgraph
 {N:ℕ}(f:RawGridFace N)(e:RawGridEdge N):
 rawGridEdgeStart e ∈ rawGridFaceVertexLabels f ∧ rawGridEdgeFinish e ∈ rawGridFaceVertexLabels f ↔ 
 ∃k:Fin 3,rawGridFaceEdge f k=e:=by
 constructor
 · intro h
   rcases e with u|u|u
   · cases t:f.2
     · simp [rawGridFaceVertexLabels,rawGridEdgeStart,rawGridEdgeFinish,t] at h
       have x:u.1.val=f.1.1.val:=by omega
       have y:u.2.val=f.1.2.val+1:=by omega
       refine ⟨0,?_⟩
       simp [rawGridFaceEdge,t]
       exact Prod.ext (Fin.ext x.symm) (Fin.ext y.symm)
     · simp [rawGridFaceVertexLabels,rawGridEdgeStart,rawGridEdgeFinish,t] at h
       have x:u.1.val=f.1.1.val:=by omega
       have y:u.2.val=f.1.2.val:=by omega
       refine ⟨0,?_⟩
       simp [rawGridFaceEdge,t]
       exact Prod.ext (Fin.ext x.symm) (Fin.ext y.symm)
   · cases t:f.2
     · simp [rawGridFaceVertexLabels,rawGridEdgeStart,rawGridEdgeFinish,t] at h
       have x:u.1.val=f.1.1.val+1:=by omega
       have y:u.2.val=f.1.2.val:=by omega
       refine ⟨1,?_⟩
       simp [rawGridFaceEdge,t]
       exact Prod.ext (Fin.ext x.symm) (Fin.ext y.symm)
     · simp [rawGridFaceVertexLabels,rawGridEdgeStart,rawGridEdgeFinish,t] at h
       have x:u.1.val=f.1.1.val:=by omega
       have y:u.2.val=f.1.2.val:=by omega
       refine ⟨1,?_⟩
       simp [rawGridFaceEdge,t]
       exact Prod.ext (Fin.ext x.symm) (Fin.ext y.symm)
   · cases t:f.2
     · simp [rawGridFaceVertexLabels,rawGridEdgeStart,rawGridEdgeFinish,t] at h
       have x:u.1.val=f.1.1.val:=by omega
       have y:u.2.val=f.1.2.val:=by omega
       refine ⟨2,?_⟩
       simp [rawGridFaceEdge,t]
       exact Prod.ext (Fin.ext x.symm) (Fin.ext y.symm)
     · simp [rawGridFaceVertexLabels,rawGridEdgeStart,rawGridEdgeFinish,t] at h
       have x:u.1.val=f.1.1.val:=by omega
       have y:u.2.val=f.1.2.val:=by omega
       refine ⟨2,?_⟩
       simp [rawGridFaceEdge,t]
       exact Prod.ext (Fin.ext x.symm) (Fin.ext y.symm)
 · rintro ⟨k,rfl⟩
   fin_cases k <;>cases t:f.2 <;>simp [rawGridFaceVertexLabels,rawGridFaceEdge,rawGridEdgeStart,rawGridEdgeFinish,t] <;>omega

theorem every_actual_grid_face_vertex_label_is_an_exact_endpoint_of_one_of_its_three_original_edges
 {N:ℕ}(f:RawGridFace N)(v:RawGridVertex N):
 v ∈ rawGridFaceVertexLabels f ↔ 
 ∃k:Fin 3,v=rawGridEdgeStart (rawGridFaceEdge f k) ∨ v=rawGridEdgeFinish (rawGridFaceEdge f k):=by
 constructor
 · intro h
   change (v.1.val=f.1.1.val ∨ v.1.val=f.1.1.val+1) ∧ 
     (v.2.val=f.1.2.val ∨ v.2.val=f.1.2.val+1) ∧ 
     (if f.2 then v.1.val+v.2.val ≤ f.1.1.val+f.1.2.val+1 else f.1.1.val+f.1.2.val+1 ≤ v.1.val+v.2.val) at h
   rcases h with ⟨a|a,b|b,h⟩
   · cases t:f.2
     · simp [t] at h;omega
     · refine ⟨0,Or.inl ?_⟩
       simp [rawGridFaceEdge,t,rawGridEdgeStart]
       exact Prod.ext (Fin.ext a) (Fin.ext b)
   · refine ⟨2,Or.inr ?_⟩
     cases t:f.2 <;>simp [rawGridFaceEdge,t,rawGridEdgeFinish] <;>exact Prod.ext (Fin.ext a) (Fin.ext b)
   · refine ⟨2,Or.inl ?_⟩
     cases t:f.2 <;>simp [rawGridFaceEdge,t,rawGridEdgeStart] <;>exact Prod.ext (Fin.ext a) (Fin.ext b)
   · cases t:f.2
     · refine ⟨0,Or.inr ?_⟩
       simp [rawGridFaceEdge,t,rawGridEdgeFinish]
       exact Prod.ext (Fin.ext a) (Fin.ext b)
     · simp [t] at h;omega
 · rintro ⟨k,h|h⟩
   · rw [h];exact ((every_actual_raw_grid_triangular_face_is_its_exact_vertex_induced_three_edge_subgraph f _).mpr ⟨k,rfl⟩).1
   · rw [h];exact ((every_actual_raw_grid_triangular_face_is_its_exact_vertex_induced_three_edge_subgraph f _).mpr ⟨k,rfl⟩).2

/-- No one different original triangular face has all three of
another's actual vertex labels. This guarantees a genuine exposed
rim vertex of either face distinct from the other rim. -/
theorem any_two_distinct_actual_raw_grid_faces_each_have_one_vertex_label_missing_the_other_face
 {N:ℕ}(f d:RawGridFace N)(ne:f ≠ d):
 ∃v ∈ rawGridFaceVertexLabels d,v ∉ rawGridFaceVertexLabels f:=by
 classical
 by_contra no
 push_neg at no
 have p:((d.1.1.succ,d.1.2.castSucc):RawGridVertex N) ∈ rawGridFaceVertexLabels d:=by
   cases t:d.2 <;>simp [rawGridFaceVertexLabels,t] <;>omega
 have q:((d.1.1.castSucc,d.1.2.succ):RawGridVertex N) ∈ rawGridFaceVertexLabels d:=by
   cases t:d.2 <;>simp [rawGridFaceVertexLabels,t] <;>omega
 have a:=no _ p
 have b:=no _ q
 have x:f.1.1=d.1.1:=by
   apply Fin.ext
   simp [rawGridFaceVertexLabels] at a b
   omega
 have y:f.1.2=d.1.2:=by
   apply Fin.ext
   simp [rawGridFaceVertexLabels] at a b
   omega
 have xy:f.1=d.1:=Prod.ext x y
 have z:f.2=d.2:=by
   cases t:d.2
   · have r:((d.1.1.succ,d.1.2.succ):RawGridVertex N) ∈ rawGridFaceVertexLabels d:=by
       simp [rawGridFaceVertexLabels,t] <;>omega
     have h:=no _ r
     cases u:f.2
     · rfl
     · simp [rawGridFaceVertexLabels,u,x,y] at h <;>omega
   · have r:((d.1.1.castSucc,d.1.2.castSucc):RawGridVertex N) ∈ rawGridFaceVertexLabels d:=by
       simp [rawGridFaceVertexLabels,t] <;>omega
     have h:=no _ r
     cases u:f.2
     · simp [rawGridFaceVertexLabels,u,x,y] at h <;>omega
     · rfl
 exact ne (Prod.ext xy z)
end
end GenuineControlledDiskTaming

end

/- Exact source component draft-dec30-exact-actual-grid-network-edge-books-face-induced-rims-and-private-vertex-witnesses-v2.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Distinct actual arc interiors disjoint, and the complete named
vertex-incidence law, imply the exact closed-edge intersection
condition used by the graph-to-graph label realization theorem. -/
theorem every_exact_marked_arc_graph_with_disjoint_open_edges_has_its_closed_edge_intersections_only_at_common_original_vertex_labels
 {I A X:Type*}[TopologicalSpace X](p:I → X)(a b:A → I)(F:A → C(ℝ,X))
 (mark:∀e,F e 0=p (a e) ∧ F e 1=p (b e))
 (vertex:∀e v t,t ∈ Icc (0:ℝ) 1 → F e t=p v → (t=0 ∧ a e=v) ∨ (t=1 ∧ b e=v))
 (dis:∀e d,e ≠ d → ∀s t,s ∈ Ioo (0:ℝ) 1 → t ∈ Ioo (0:ℝ) 1 → F e s ≠ F d t):
 ∀e d,e ≠ d → (F e '' Icc (0:ℝ) 1)∩(F d '' Icc (0:ℝ) 1) ⊆ 
  ({p (a e),p (b e)}:Set X)∩{p (a d),p (b d)}:=by
 intro e d ne x h
 obtain ⟨⟨s,sm,se⟩,⟨t,tm,te⟩⟩:=h
 have endpoint(k:A)(u:ℝ)(w:I)(uw:F k u=p w)(um:u ∈ Icc (0:ℝ) 1):F k u ∈ ({p (a k),p (b k)}:Set X):=by
   rcases vertex k w u um uw with h|h
   · rw [h.1,(mark k).1];exact mem_insert _ _
   · rw [h.1,(mark k).2];exact mem_insert_of_mem _ (mem_singleton _)
 by_cases zero:s=0
 · have xp:x=p (a e):=se.symm.trans (by rw [zero,(mark e).1])
   exact ⟨by rw [xp];exact mem_insert _ _,te ▸ endpoint d t (a e) (te.trans xp) tm⟩
 · by_cases one:s=1
   · have xp:x=p (b e):=se.symm.trans (by rw [one,(mark e).2])
     exact ⟨by rw [xp];exact mem_insert_of_mem _ (mem_singleton _),te ▸ endpoint d t (b e) (te.trans xp) tm⟩
   · have si:s ∈ Ioo (0:ℝ) 1:=⟨lt_of_le_of_ne sm.1 (fun e=>zero e.symm),lt_of_le_of_ne sm.2 one⟩
     by_cases z:t=0
     · have xp:x=p (a d):=te.symm.trans (by rw [z,(mark d).1])
       exact ⟨se ▸ endpoint e s (a d) (se.trans xp) sm,by rw [xp];exact mem_insert _ _⟩
     · by_cases o:t=1
       · have xp:x=p (b d):=te.symm.trans (by rw [o,(mark d).2])
         exact ⟨se ▸ endpoint e s (b d) (se.trans xp) sm,by rw [xp];exact mem_insert_of_mem _ (mem_singleton _)⟩
       · have ti:t ∈ Ioo (0:ℝ) 1:=⟨lt_of_le_of_ne tm.1 (fun e=>z e.symm),lt_of_le_of_ne tm.2 o⟩
         exact (dis e d ne s t si ti (se.trans te.symm)).elim

/-- Raw finite grid book includes all original designated vertices
and all of the actual geometric edges. -/
def rawGridFullNetwork (N:ℕ):Set RawCoordinatePair:=
 range (@rawGridVertexPoint N)∪⋃e:RawGridEdge N,
  segment ℝ (rawGridVertexPoint (rawGridEdgeStart e)) (rawGridVertexPoint (rawGridEdgeFinish e))

theorem every_actual_finite_grid_closed_edge_image_is_its_exact_original_material_segment
 {N:ℕ}(e:RawGridEdge N):
 rawGridEdgeDrawing e '' Icc (0:ℝ) 1=
 segment ℝ (rawGridVertexPoint (rawGridEdgeStart e)) (rawGridVertexPoint (rawGridEdgeFinish e)):=by
  rw [segment_eq_image_lineMap]
  rfl

theorem every_original_vertex_of_a_finite_grid_with_positive_side_lies_on_an_actual_grid_edge
 {N:ℕ}(np:0 < N)(v:RawGridVertex N):
 ∃e:RawGridEdge N,v=rawGridEdgeStart e ∨ v=rawGridEdgeFinish e:=by
 by_cases h:v.1.val < N
 · let e:RawGridEdge N:=Sum.inl (⟨v.1.val,h⟩,v.2)
   exact ⟨e,Or.inl (Prod.ext (Fin.ext rfl) rfl)⟩
 · have j:v.1.val=N:=by omega
   let e:RawGridEdge N:=Sum.inl (⟨N-1,by omega⟩,v.2)
   exact ⟨e,Or.inr (Prod.ext (Fin.ext (by change v.1.val=N-1+1;omega)) rfl)⟩

theorem every_actual_positive_side_finite_grid_network_is_the_union_of_its_true_original_material_edges
 (N:ℕ)(np:0 < N):
 rawGridFullNetwork N=⋃e:RawGridEdge N,
  segment ℝ (rawGridVertexPoint (rawGridEdgeStart e)) (rawGridVertexPoint (rawGridEdgeFinish e)):=by
 apply union_eq_right.mpr
 rintro x ⟨v,rfl⟩
 obtain ⟨e,h|h⟩:=every_original_vertex_of_a_finite_grid_with_positive_side_lies_on_an_actual_grid_edge np v
 · exact mem_iUnion.mpr ⟨e,by rw [h];exact left_mem_segment ℝ _ _⟩
 · exact mem_iUnion.mpr ⟨e,by rw [h];exact right_mem_segment ℝ _ _⟩

/-- Exact source-graph rim identification: deleting the three named
vertices and every edge with both endpoints among them is precisely
deleting the true frontier of the corresponding closed geometric
triangle from the original grid. -/
theorem every_actual_raw_grid_triangular_face_frontier_equals_its_whole_vertex_induced_geometric_subgraph
 {N:ℕ}(f:RawGridFace N):
 frontier (rawGridFaceRegion f)=
 (rawGridVertexPoint '' rawGridFaceVertexLabels f)∪
 ⋃e:{e:RawGridEdge N//rawGridEdgeStart e ∈ rawGridFaceVertexLabels f ∧ rawGridEdgeFinish e ∈ rawGridFaceVertexLabels f},
 rawGridEdgeDrawing e.val '' Icc (0:ℝ) 1:=by
 have rim:frontier (rawGridFaceRegion f)=⋃k:Fin 3,
   segment ℝ (rawGridVertexPoint (rawGridEdgeStart (rawGridFaceEdge f k))) (rawGridVertexPoint (rawGridEdgeFinish (rawGridFaceEdge f k))):=
   (every_actual_raw_grid_triangular_face_has_an_exact_three_edge_frontier_and_one_faithful_marked_finite_affine_centered_square_disk_chart f).1
 rw [rim]
 ext x;constructor
 · intro h
   obtain ⟨k,km⟩:=mem_iUnion.mp h
   let e:RawGridEdge N:=rawGridFaceEdge f k
   have em:rawGridEdgeStart e ∈ rawGridFaceVertexLabels f ∧ rawGridEdgeFinish e ∈ rawGridFaceVertexLabels f:=
     (every_actual_raw_grid_triangular_face_is_its_exact_vertex_induced_three_edge_subgraph f e).mpr ⟨k,rfl⟩
   exact Or.inr (mem_iUnion.mpr ⟨⟨e,em⟩, (every_actual_finite_grid_closed_edge_image_is_its_exact_original_material_segment e).symm.le km⟩)
 · rintro (h|h)
   · obtain ⟨v,vm,rfl⟩:=h
     obtain ⟨k,h|h⟩:=(every_actual_grid_face_vertex_label_is_an_exact_endpoint_of_one_of_its_three_original_edges f v).mp vm
     · exact mem_iUnion.mpr ⟨k,by rw [h];exact left_mem_segment ℝ _ _⟩
     · exact mem_iUnion.mpr ⟨k,by rw [h];exact right_mem_segment ℝ _ _⟩
   · obtain ⟨e,em⟩:=mem_iUnion.mp h
     obtain ⟨k,h⟩:=(every_actual_raw_grid_triangular_face_is_its_exact_vertex_induced_three_edge_subgraph f e.val).mp e.property
     exact mem_iUnion.mpr ⟨k,by rw [h];exact (every_actual_finite_grid_closed_edge_image_is_its_exact_original_material_segment e.val).le em⟩

theorem an_actual_grid_vertex_lies_on_the_true_frontier_of_an_actual_grid_face_if_and_only_if_it_is_one_of_its_three_named_vertices
 {N:ℕ}(f:RawGridFace N)(v:RawGridVertex N):
 rawGridVertexPoint v ∈ frontier (rawGridFaceRegion f) ↔ v ∈ rawGridFaceVertexLabels f:=by
 rw [every_actual_raw_grid_triangular_face_frontier_equals_its_whole_vertex_induced_geometric_subgraph f]
 obtain ⟨pi,_,_,_,vertex,_⟩:=the_actual_finite_unit_raw_grid_has_faithful_original_vertex_and_edge_marks_and_pairwise_disjoint_open_edges N
 constructor
 · rintro (h|h)
   · obtain ⟨q,qm,eq⟩:=h
     exact pi eq ▸ qm
   · obtain ⟨e,t,tm,te⟩:=mem_iUnion.mp h
     rcases vertex e.val v t tm te with eq|eq
     · exact eq.2 ▸ e.property.1
     · exact eq.2 ▸ e.property.2
 · intro h
   exact Or.inl ⟨v,h,rfl⟩

/-- The actual closed material network has an exterior vertex
witness on each different genuine triangular rim. -/
theorem every_two_distinct_actual_grid_face_frontiers_have_a_private_original_vertex_on_each_rim
 {N:ℕ}(f d:RawGridFace N)(fd:f ≠ d):
 ∃v:RawGridVertex N,rawGridVertexPoint v ∈ frontier (rawGridFaceRegion d)\frontier (rawGridFaceRegion f):=by
 obtain ⟨v,h,g⟩:=any_two_distinct_actual_raw_grid_faces_each_have_one_vertex_label_missing_the_other_face f d fd
 exact ⟨v,(an_actual_grid_vertex_lies_on_the_true_frontier_of_an_actual_grid_face_if_and_only_if_it_is_one_of_its_three_named_vertices d v).mpr h,
  fun b=>g ((an_actual_grid_vertex_lies_on_the_true_frontier_of_an_actual_grid_face_if_and_only_if_it_is_one_of_its_three_named_vertices f v).mp b)⟩
end
end GenuineControlledDiskTaming


end

/- Exact source component draft-dec30-exact-finite-interior-triangular-rim-deletion-keeps-whole-original-grid-preconnected-v2.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Deleting the exact three labels of one strictly interior grid
triangle leaves all other original finite-grid labels discretely
connected by the actual horizontal/vertical grid edges. This
transports the integer-coordinate deletion theorem to the literal
Fin-indexed grid used in the material approximation. -/
theorem every_actual_finite_grid_triangle_strictly_inside_the_outer_grid_has_connected_surviving_original_vertex_labels
 {N:ℕ}(f:RawGridFace N)(ip:0 < f.1.1.val)(jp:0 < f.1.2.val)
 (ib:f.1.1.val+1 < N)(jb:f.1.2.val+1 < N):
 let S:={v:RawGridVertex N//v ∉ rawGridFaceVertexLabels f}
 let r:S → S → Prop:=fun u v=>∃e,(rawGridEdgeStart e=u.val ∧ rawGridEdgeFinish e=v.val) ∨ 
        (rawGridEdgeFinish e=u.val ∧ rawGridEdgeStart e=v.val)
 ∀u v:S,Relation.ReflTransGen r u v:=by
 classical
 dsimp only
 let Q:=rawGridFaceVertexLabels f
 let R:Set (ℕ×ℕ):={v|(v.1=f.1.1.val ∨ v.1=f.1.1.val+1) ∧ 
   (v.2=f.1.2.val ∨ v.2=f.1.2.val+1) ∧ 
   if f.2 then v.1+v.2 ≤ f.1.1.val+f.1.2.val+1
   else f.1.1.val+f.1.2.val+1 ≤ v.1+v.2}
 let V:={q:ℕ×ℕ//q.1 ≤ N ∧ q.2 ≤ N ∧ q ∉ R}
 let S:={v:RawGridVertex N//v ∉ Q}
 let r:S → S → Prop:=fun u v=>∃e,(rawGridEdgeStart e=u.val ∧ rawGridEdgeFinish e=v.val) ∨ 
        (rawGridEdgeFinish e=u.val ∧ rawGridEdgeStart e=v.val)
 let s:V → V → Prop:=fun u v=>
  (u.val.2=v.val.2 ∧ (u.val.1+1=v.val.1 ∨ v.val.1+1=u.val.1)) ∨ 
  (u.val.1=v.val.1 ∧ (u.val.2+1=v.val.2 ∨ v.val.2+1=u.val.2))
 let up:V → S:=fun v=>⟨(⟨v.val.1,by have hh := v.property.1; omega⟩,⟨v.val.2,by have hh := v.property.2.1; omega⟩),v.property.2.2⟩
 let down:S → V:=fun v=>⟨(v.val.1.val,v.val.2.val),by have hh := v.val.1.isLt; omega,by have hh := v.val.2.isLt; omega,v.property⟩
 have inv(v:S):up (down v)=v:=by apply Subtype.ext;exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
 have hstep(u v:V)(y:u.val.2=v.val.2)(x:u.val.1+1=v.val.1):
    rawGridEdgeStart (Sum.inl (⟨u.val.1,by have hh := v.property.1; omega⟩,⟨u.val.2,by have hh := u.property.2.1; omega⟩):RawGridEdge N)=(up u).val ∧ 
    rawGridEdgeFinish (Sum.inl (⟨u.val.1,by have hh := v.property.1; omega⟩,⟨u.val.2,by have hh := u.property.2.1; omega⟩):RawGridEdge N)=(up v).val:=by
   exact ⟨Prod.ext (Fin.ext rfl) (Fin.ext rfl),Prod.ext (Fin.ext x) (Fin.ext y)⟩
 have vstep(u v:V)(x:u.val.1=v.val.1)(y:u.val.2+1=v.val.2):
    rawGridEdgeStart (Sum.inr (Sum.inl (⟨u.val.1,by have hh := u.property.1; omega⟩,⟨u.val.2,by have hh := v.property.2.1; omega⟩)):RawGridEdge N)=(up u).val ∧ 
    rawGridEdgeFinish (Sum.inr (Sum.inl (⟨u.val.1,by have hh := u.property.1; omega⟩,⟨u.val.2,by have hh := v.property.2.1; omega⟩)):RawGridEdge N)=(up v).val:=by
   exact ⟨Prod.ext (Fin.ext rfl) (Fin.ext rfl),Prod.ext (Fin.ext x) (Fin.ext y)⟩
 have sub:s ≤ (fun u v=>r (up u) (up v)):=by
   intro u v h
   rcases h with ⟨y,x|x⟩|⟨x,y|y⟩
   · exact ⟨Sum.inl (⟨u.val.1,by have hh := v.property.1; omega⟩,⟨u.val.2,by have hh := u.property.2.1; omega⟩),Or.inl (hstep u v y x)⟩
   · have h:=hstep v u y.symm x
     exact ⟨Sum.inl (⟨v.val.1,by have hh := u.property.1; omega⟩,⟨v.val.2,by have hh := v.property.2.1; omega⟩),Or.inr ⟨h.2,h.1⟩⟩
   · exact ⟨Sum.inr (Sum.inl (⟨u.val.1,by have hh := u.property.1; omega⟩,⟨u.val.2,by have hh := v.property.2.1; omega⟩)),Or.inl (vstep u v x y)⟩
   · have h:=vstep v u x.symm y
     exact ⟨Sum.inr (Sum.inl (⟨v.val.1,by have hh := v.property.1; omega⟩,⟨v.val.2,by have hh := u.property.2.1; omega⟩)),Or.inr ⟨h.2,h.1⟩⟩
 have reach:∀u v:V,Relation.ReflTransGen s u v:=
   every_finite_rectangular_unit_grid_remains_discretely_connected_after_deleting_any_subset_of_one_strictly_interior_unit_cells_four_vertices
    N f.1.1.val f.1.2.val ip jp ib jb R (fun q qm=>⟨qm.1,qm.2.1⟩)
 intro u v
 have lift(u v:V)(h:Relation.ReflTransGen s u v):Relation.ReflTransGen r (up u) (up v):=by
   induction h with
   | refl=>exact Relation.ReflTransGen.refl
   | tail h step ih=>exact ih.tail (sub _ _ step)
 have h:=lift (down u) (down v) (reach (down u) (down v))
 rwa [inv,inv] at h

/-- True geometric surviving network: delete exactly one actual
strictly interior closed unit triangle's entire frontier from the
whole finite material grid; the remainder is preconnected. -/
theorem every_actual_finite_raw_grid_network_remains_preconnected_after_deleting_one_strictly_interior_closed_triangles_entire_frontier
 {N:ℕ}(f:RawGridFace N)(ip:0 < f.1.1.val)(jp:0 < f.1.2.val)
 (ib:f.1.1.val+1 < N)(jb:f.1.2.val+1 < N):
 IsPreconnected (rawGridFullNetwork N\frontier (rawGridFaceRegion f)):=by
 obtain ⟨pi,_,mark,_,vertex,dis⟩:=the_actual_finite_unit_raw_grid_has_faithful_original_vertex_and_edge_marks_and_pairwise_disjoint_open_edges N
 have cross:=every_exact_marked_arc_graph_with_disjoint_open_edges_has_its_closed_edge_intersections_only_at_common_original_vertex_labels
   rawGridVertexPoint rawGridEdgeStart rawGridEdgeFinish rawGridEdgeDrawing mark vertex dis
 have reach:=every_actual_finite_grid_triangle_strictly_inside_the_outer_grid_has_connected_surviving_original_vertex_labels f ip jp ib jb
 have prep:=every_vertex_induced_subgraph_deletion_from_a_genuine_embedded_marked_arc_graph_has_preconnected_geometric_remainder_if_its_surviving_discrete_vertices_are_connected
    rawGridVertexPoint pi rawGridEdgeStart rawGridEdgeFinish rawGridEdgeDrawing
    (fun e=>(mark e).1) (fun e=>(mark e).2) vertex cross (rawGridFaceVertexLabels f) reach
 rw [every_actual_raw_grid_triangular_face_frontier_equals_its_whole_vertex_induced_geometric_subgraph f]
 rw [rawGridFullNetwork]
 simp_rw [←every_actual_finite_grid_closed_edge_image_is_its_exact_original_material_segment]
 exact prep
end
end GenuineControlledDiskTaming


end




end

/- Source component Dec30ExactExteriorMiddleArcPolygonalizationInAnyOpenTubeV3; verified SHA256 11cfe3f54593f365bbb49470d24f143a3fa604265c2c6e8daaf2f27c390ec326. -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Two original spherical exit/entry marks of a continuous compact
arc, with all strictly intermediate times exterior to every member
of a finite polyhedral ball family, can be connected by one exact
simple polygonal arc in any prescribed open tube of the true old
arc. The new arc lies strictly exterior to every closed ball except
at those two original endpoint marks, even at nonsmooth square
corners. No local regularity of the old arc is assumed. -/
theorem every_continuous_arc_with_two_exact_spherical_exit_entry_marks_and_strictly_exterior_middle_has_one_simple_polygonal_arc_in_every_open_tube_strictly_exterior_except_the_original_endpoint_marks
 {E J I:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][Finite J][Finite I]
 (L:J → E→L[ℝ]ℝ)(lower:∀x j,L j x ≤ ‖x‖)(attain:∀x:E,∃j,L j x=‖x‖)
 (p:I → E)(r:ℝ)(rp:0 < r)(i j:I)
 (f:C(ℝ,E))(s t:ℝ)(st:s < t)(ab:f s ≠ f t)
 (W:Set E)(wo:IsOpen W)(tube:∀x ∈ Icc s t,f x ∈ W)
 (markS:dist (f s) (p i)=r)(markT:dist (f t) (p j)=r)
 (otherS:∀k,k ≠ i  →  r < dist (f s) (p k))(otherT:∀k,k ≠ j  →  r < dist (f t) (p k))
 (mid:∀x ∈ Ioo s t,∀k:I,r < dist (f x) (p k)):
 let U:=W∩⋂k:I,(fun x:E=>dist x (p k)) ⁻¹' Ioi r
 ∃(n:ℕ),0 < n ∧ ∃v:Fin (n+1) → E,
  v 0=f s ∧ v (Fin.last n)=f t ∧ Function.Injective v ∧ 
  (∀i:Fin n,segment ℝ (v i.castSucc) (v i.succ) ⊆ U∪({f s,f t}:Set E)) ∧ 
  (∀i:Fin n,Disjoint (openSegment ℝ (v i.castSucc) (v i.succ)) (range v)) ∧ 
  ∀i j:Fin n,i ≠ j  → 
  segment ℝ (v i.castSucc) (v i.succ)∩segment ℝ (v j.castSucc) (v j.succ) ⊆ 
  ({v i.castSucc,v i.succ}:Set E)∩{v j.castSucc,v j.succ}:=by
 classical
 dsimp only
 let U:Set E:=W∩⋂k:I,(fun x:E=>dist x (p k)) ⁻¹' Ioi r
 have uo:IsOpen U:=wo.inter (isOpen_iInter_of_finite (fun k=>isOpen_Ioi.preimage (continuous_id.dist continuous_const)))
 have middle(x:ℝ)(xm:x ∈ Ioo s t):f x ∈ U:=⟨tube x ⟨xm.1.le,xm.2.le⟩,mem_iInter.mpr (mid x xm)⟩
 obtain ⟨d,dp,a,au,sa,seeA⟩:=
   every_exact_boundary_mark_of_one_finite_polyhedral_norm_ball_in_an_open_tube_strictly_exterior_to_all_the_other_finitely_many_balls_has_one_visible_exact_endpoint_connector_into_the_common_open_exterior
     L lower attain p r rp i (f s) W wo (tube s ⟨le_rfl,st.le⟩) markS otherS
 obtain ⟨e,ep,b,bu,tb,seeB⟩:=
   every_exact_boundary_mark_of_one_finite_polyhedral_norm_ball_in_an_open_tube_strictly_exterior_to_all_the_other_finitely_many_balls_has_one_visible_exact_endpoint_connector_into_the_common_open_exterior
     L lower attain p r rp j (f t) W wo (tube t ⟨st.le,le_rfl⟩) markT otherT
 have nearS:∃u:ℝ,s < u ∧ u ≤ s+(t-s)/3 ∧ dist (f u) (f s) < d:=by
   let K:Set ℝ:=f ⁻¹' ball (f s) d
   have ko:IsOpen K:=isOpen_ball.preimage f.continuous
   have sm:s ∈ K:=mem_ball_self dp
   obtain ⟨ρ,ρp,room⟩:=Metric.isOpen_iff.mp ko s sm
   let h:=min (ρ/2) ((t-s)/3)
   have hp:0 < h:=lt_min (by positivity) (by linarith)
   let u:=s+h
   have hu:dist u s < ρ:=by rw [Real.dist_eq];change |s+h-s| < ρ;rw [add_sub_cancel_left,abs_of_pos hp];exact (min_le_left _ _).trans_lt (by linarith)
   exact ⟨u,by dsimp [u];linarith,by dsimp [u];linarith [show h ≤ (t-s)/3 from min_le_right _ _],room hu⟩
 have nearT:∃v:ℝ,t-(t-s)/3 ≤ v ∧ v < t ∧ dist (f v) (f t) < e:=by
   let K:Set ℝ:=f ⁻¹' ball (f t) e
   have ko:IsOpen K:=isOpen_ball.preimage f.continuous
   have tm:t ∈ K:=mem_ball_self ep
   obtain ⟨ρ,ρp,room⟩:=Metric.isOpen_iff.mp ko t tm
   let h:=min (ρ/2) ((t-s)/3)
   have hp:0 < h:=lt_min (by positivity) (by linarith)
   let v:=t-h
   have hv:dist v t < ρ:=by rw [Real.dist_eq];change |t-h-t| < ρ;rw [show t-h-t= -h by ring,abs_neg,abs_of_pos hp];exact (min_le_left _ _).trans_lt (by linarith)
   exact ⟨v,by dsimp [v];linarith [show h ≤ (t-s)/3 from min_le_right _ _],by dsimp [v];linarith,room hv⟩
 obtain ⟨u,su,uc,ud⟩:=nearS
 obtain ⟨v,vc,vt,ve⟩:=nearT
 have uv:u < v:=by linarith
 have uin:u ∈ Ioo s t:=⟨su,uv.trans vt⟩
 have vin:v ∈ Ioo s t:=⟨su.trans uv,vt⟩
 let R:=f '' Icc u v
 let P:=segment ℝ (f u) a
 let Q:=segment ℝ (f v) b
 let C:= (R∪P)∪Q
 have rc:IsPreconnected R:=isPreconnected_Icc.image _ f.continuous.continuousOn
 have ur:f u ∈ R:=⟨u,⟨le_rfl,uv.le⟩,rfl⟩
 have vr:f v ∈ R:=⟨v,⟨uv.le,le_rfl⟩,rfl⟩
 have pc:IsPreconnected P:=(convex_segment (𝕜:=ℝ) _ _).isPreconnected
 have qc:IsPreconnected Q:=(convex_segment (𝕜:=ℝ) _ _).isPreconnected
 have c1:IsPreconnected (R∪P):=IsPreconnected.union' ⟨f u,ur,left_mem_segment ℝ _ _⟩ rc pc
 have cc:IsPreconnected C:=IsPreconnected.union' ⟨f v,Or.inl vr,left_mem_segment ℝ _ _⟩ c1 qc
 have pu:P ⊆ U:=seeA (f u) (middle u uin) ud
 have qu:Q ⊆ U:=seeB (f v) (middle v vin) ve
 have ru:R ⊆ U:=by
   rintro _ ⟨x,xm,rfl⟩
   exact middle x ⟨su.trans_le xm.1,xm.2.trans_lt vt⟩
 have cu:C ⊆ U:=union_subset (union_subset ru pu) qu
 have ac:a ∈ C:=Or.inl (Or.inr (right_mem_segment ℝ _ _))
 have bc:b ∈ C:=Or.inr (right_mem_segment ℝ _ _)
 have tb':segment ℝ b (f t) ⊆ U∪{f t}:=by rw [segment_symm];exact tb
 exact every_preconnected_route_inside_an_open_neighborhood_with_two_exact_endpoint_connectors_into_it_has_one_simple_polygonal_arc_between_the_original_endpoint_marks_lying_inside_except_those_marks
   C U cc uo cu (f s) (f t) a b ab ac bc sa tb'
end
end GenuineControlledDiskTaming




end

/- Source component Dec30FiniteEmbeddedMarkedArcGraphExactSimplePolygonalEdgeRealizationsV4; verified SHA256 7eb53fbe9c7e26a9180c121d0cd765d10746fd9c8a0350dc7a820de4f3c0b2cf. -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Whole finite graph polygonalization with exact original vertices.
Every genuinely embedded finite family of compact timed arcs in a
finite-polyhedral-norm real normed vector space admits an arbitrarily
close (image-wise) simultaneous simple polygonal edge family,
faithful on the entire finite graph, with EXACT original vertex
incidences and no new vertex/edge or edge/edge contacts. No ambient
taming, smoothness, triangulation or previously supplied polygonal
edge replacement is assumed. The pointwise label approximation at
fine meshes is a later elementary diameter consequence. -/
theorem every_finite_embedded_marked_arc_graph_in_a_finite_polyhedral_normed_space_has_arbitrarily_close_exact_simple_polygonal_edge_realizations_with_all_original_vertex_and_edge_incidences
 {V A X J:Type*}[Finite V][Finite A][Finite J]
 [NormedAddCommGroup X][NormedSpace ℝ X]
 (L:J → X→L[ℝ]ℝ)(lower:∀x j,L j x ≤ ‖x‖)(attain:∀x:X,∃j,L j x=‖x‖)
 (p:V → X)(pi:Function.Injective p)(a b:A → V)(ab:∀e,a e ≠ b e)
 (f:A → C(ℝ,X))(fa:∀e,f e 0=p (a e))(fb:∀e,f e 1=p (b e))
 (fi:∀e,InjOn (f e) (Icc (0:ℝ) 1))
 (vertex:∀e v t,t ∈ Icc (0:ℝ) 1 → f e t=p v → (t=0 ∧ a e=v) ∨ (t=1 ∧ b e=v))
 (edge:∀e d,e ≠ d → ∀s t,s ∈ Ioo (0:ℝ) 1 → t ∈ Ioo (0:ℝ) 1 → f e s ≠ f d t)
 (ε:ℝ)(ep:0 < ε):
 ∃N:A → ℕ,(∀e,0 < N e) ∧ ∃w:∀e,Fin (N e+1) → X,
  (∀e,w e 0=p (a e) ∧ w e (Fin.last (N e))=p (b e) ∧ Function.Injective (w e)) ∧ 
  (∀(e:A)(k:Fin (N e)),Disjoint (openSegment ℝ (w e k.castSucc) (w e k.succ)) (range (w e))) ∧ 
  (∀e,∀k l:Fin (N e),k ≠ l  → 
    segment ℝ (w e k.castSucc) (w e k.succ)∩segment ℝ (w e l.castSucc) (w e l.succ) ⊆ 
    ({w e k.castSucc,w e k.succ}:Set X)∩{w e l.castSucc,w e l.succ}) ∧ 
  let F(e:A):Set X:=⋃k:Fin (N e),segment ℝ (w e k.castSucc) (w e k.succ)
  (∀e d,e ≠ d → F e∩F d=({p (a e),p (b e)}:Set X)∩{p (a d),p (b d)}) ∧ 
  (∀e v,p v ∈ F e ↔ v=a e ∨ v=b e) ∧ 
  ∀e,∀x ∈ F e,∃t ∈ Icc (0:ℝ) 1,dist x (f e t) < ε:=by
 classical
 obtain ⟨r,rp,re,balls,s,t,times,marks,otherS,otherT,mid,W,wo,tube,wd,near⟩:=
   every_finite_embedded_marked_arc_graph_has_one_exact_simultaneous_disjoint_vertex_ball_and_middle_arc_tube_system_with_arbitrarily_small_radius
     p pi a b ab f fa fb vertex edge ε ep
 let U(e:A):Set X:=W e∩⋂v:V,(fun x:X=>dist x (p v)) ⁻¹' Ioi r
 have curves(e:A):∃(n:ℕ),0 < n ∧ ∃v:Fin (n+1) → X,
  v 0=f e (s e) ∧ v (Fin.last n)=f e (t e) ∧ Function.Injective v ∧ 
  (∀i:Fin n,segment ℝ (v i.castSucc) (v i.succ) ⊆ U e∪({f e (s e),f e (t e)}:Set X)) ∧ 
  (∀i:Fin n,Disjoint (openSegment ℝ (v i.castSucc) (v i.succ)) (range v)) ∧ 
  ∀i j:Fin n,i ≠ j  → 
  segment ℝ (v i.castSucc) (v i.succ)∩segment ℝ (v j.castSucc) (v j.succ) ⊆ 
  ({v i.castSucc,v i.succ}:Set X)∩{v j.castSucc,v j.succ}:=by
   have q:=times e
   have distinct:f e (s e) ≠ f e (t e):=fun eq=>q.2.1.ne (fi e ⟨q.1.le,q.2.1.le.trans q.2.2.le⟩ ⟨q.1.le.trans q.2.1.le,q.2.2.le⟩ eq)
   exact every_continuous_arc_with_two_exact_spherical_exit_entry_marks_and_strictly_exterior_middle_has_one_simple_polygonal_arc_in_every_open_tube_strictly_exterior_except_the_original_endpoint_marks
     L lower attain p r rp (a e) (b e) (f e) (s e) (t e) q.2.1 distinct (W e) (wo e) (tube e) (marks e).1 (marks e).2 (otherS e) (otherT e) (mid e)
 choose n np v vs vt vi vu vo vc using curves
 let S(e:A):Finset (X×X):=Finset.univ.image (fun i:Fin (n e)=>(v e i.castSucc,v e i.succ))
 let M(e:A):Set X:=normedMaterialSegmentBook (S e)
 have book(e:A):M e=⋃i:Fin (n e),segment ℝ (v e i.castSucc) (v e i.succ) ∧ IsPreconnected (M e):=
   every_finite_consecutive_segment_chain_has_one_preconnected_exact_finite_geometric_segment_book (n e) (v e)
 have mSub(e:A):M e ⊆ U e∪({f e (s e),f e (t e)}:Set X):=by
   intro x xm
   obtain ⟨i,im⟩:=mem_iUnion.mp ((book e).1.le xm)
   exact vu e i im
 have sm(e:A):f e (s e) ∈ M e:=by
   apply (book e).1.symm.le
   let i:Fin (n e):=⟨0,np e⟩
   exact mem_iUnion.mpr ⟨i,by change f e (s e) ∈ segment ℝ (v e 0) (v e i.succ);rw [vs e];exact left_mem_segment ℝ _ _⟩
 have tm(e:A):f e (t e) ∈ M e:=by
   apply (book e).1.symm.le
   let i:Fin (n e):=⟨n e-1,by have h:=np e;omega⟩
   have e1:i.succ=Fin.last (n e):=Fin.ext (by have h:=np e;simp [i];omega)
   exact mem_iUnion.mpr ⟨i,by rw [e1,vt e];exact right_mem_segment ℝ _ _⟩
 have mw(e:A):M e ⊆ W e:=by
   intro x xm
   rcases mSub e xm with hi|hit
   · exact hi.1
   · rcases mem_insert_iff.mp hit with eq|eq
     · rw [eq];exact tube e (s e) ⟨le_rfl,(times e).2.1.le⟩
     · have h:x=f e (t e):=mem_singleton_iff.mp eq
       rw [h];exact tube e (t e) ⟨(times e).2.1.le,le_rfl⟩
 let root(e:A)(k:Bool):V:=if k then a e else b e
 let z(e:A)(k:Bool):X:=if k then f e (s e) else f e (t e)
 have zmark(e:A)(k:Bool):dist (z e k) (p (root e k))=r:=by cases k <;>simp [z,root,marks]
 have zm(e:A)(k:Bool):z e k ∈ M e:=by cases k <;>simp [z,sm,tm]
 have ex(e:A)(x:X)(xm:x ∈ M e)(notMarks:∀k:Bool,x ≠ z e k)(v:V):r < dist x (p v):=by
   rcases mSub e xm with h|h
   · exact mem_iInter.mp h.2 v
   · rcases mem_insert_iff.mp h with e1|e2
     · exact (notMarks true (by simpa [z] using e1)).elim
     · exact (notMarks false (by simpa [z,mem_singleton_iff] using e2)).elim
 obtain ⟨_,cross,orig⟩:=
   every_disjoint_middle_arc_family_with_exact_exterior_and_spherical_end_marks_has_only_the_original_shared_vertex_incidence_after_attaching_the_actual_radial_spokes
     p r rp balls root z M zmark zm ex (fun e d ne=>(wd e d ne).mono (mw e) (mw d))
 let B(e:A):Finset (X×X):=S e∪{(p (a e),f e (s e))}∪{(p (b e),f e (t e))}
 let T (e:A):Set X:=normedMaterialSegmentBook (B e)
 have eq(e:A):T e=(M e∪segment ℝ (p (a e)) (f e (s e)))∪segment ℝ (p (b e)) (f e (t e)):=by
   dsimp only [T,B]
   rw [normed_material_segment_book_of_a_finite_union_is_exact_geometric_union,normed_material_segment_book_of_a_finite_union_is_exact_geometric_union,
        normed_material_segment_book_of_a_singleton_is_the_exact_closed_segment,normed_material_segment_book_of_a_singleton_is_the_exact_closed_segment]
 have allEq(e:A):T e=M e∪⋃k:Bool,segment ℝ (p (root e k)) (z e k):=by
   rw [eq]
   ext x;constructor
   · rintro (h|h)
     · rcases h with m|s
       · exact Or.inl m
       · exact Or.inr (mem_iUnion.mpr ⟨true,by simpa [root,z] using s⟩)
     · exact Or.inr (mem_iUnion.mpr ⟨false,by simpa [root,z] using h⟩)
   · rintro (h|h)
     · exact Or.inl (Or.inl h)
     · obtain ⟨k,km⟩:=mem_iUnion.mp h
       cases k
       · exact Or.inr (by simpa [root,z] using km)
       · exact Or.inl (Or.inr (by simpa [root,z] using km))
 have tCross(e d:A)(ne:e ≠ d):T e∩T d ⊆ ({p (a e),p (b e)}:Set X)∩{p (a d),p (b d)}:=by
   rw [allEq,allEq]
   have hh:=cross e d ne
   intro x xm
   obtain ⟨⟨k,ke⟩,⟨l,le⟩⟩:=hh xm
   constructor
   · cases k <;>simp [root] at ke <;>simp [ke.symm]
   · cases l <;>simp [root] at le <;>simp [le.symm]
 have tVertex(e:A)(w:V):p w ∈ T e ↔ w=a e ∨ w=b e:=by
   rw [allEq]
   constructor
   · intro h
     obtain ⟨k,eqk⟩:=(orig e w).mp h
     cases k
     · exact Or.inr (by simpa [root] using eqk.symm)
     · exact Or.inl (by simpa [root] using eqk.symm)
   · rintro (rfl|rfl)
     · exact (orig e (a e)).mpr ⟨true,by simp [root]⟩
     · exact (orig e (b e)).mpr ⟨false,by simp [root]⟩
 have conn(e:A):IsPreconnected (T e):=by
   rw [eq]
   have c1:IsPreconnected (M e∪segment ℝ (p (a e)) (f e (s e))):=
     IsPreconnected.union' ⟨f e (s e),sm e,right_mem_segment ℝ _ _⟩ (book e).2 (convex_segment (𝕜:=ℝ) _ _).isPreconnected
   exact IsPreconnected.union' ⟨f e (t e),Or.inl (tm e),right_mem_segment ℝ _ _⟩ c1 (convex_segment (𝕜:=ℝ) _ _).isPreconnected
 have nearT(e:A)(x:X)(xm:x ∈ T e):∃u ∈ Icc (0:ℝ) 1,dist x (f e u) < ε:=by
   rcases (eq e).le xm with (m|h)|h
   · obtain ⟨u,um,close⟩:=near e x (mw e m)
     exact ⟨u,⟨(times e).1.le.trans um.1,um.2.trans (times e).2.2.le⟩,close⟩
   · refine ⟨0,⟨le_rfl,by norm_num⟩,?_⟩
     rw [fa]
     exact ((every_exact_radial_segment_to_a_positive_spherical_mark_lies_in_the_original_closed_ball_and_only_its_mark_can_lie_on_the_sphere (p (a e)) (f e (s e)) r rp (marks e).1).1 x h).trans_lt re
   · refine ⟨1,⟨by norm_num,le_rfl⟩,?_⟩
     rw [fb]
     exact ((every_exact_radial_segment_to_a_positive_spherical_mark_lies_in_the_original_closed_ball_and_only_its_mark_can_lie_on_the_sphere (p (b e)) (f e (t e)) r rp (marks e).2).1 x h).trans_lt re
 have each(e:A):∃(n:ℕ),0 < n ∧ ∃w:Fin (n+1) → X,
   w 0=p (a e) ∧ w (Fin.last n)=p (b e) ∧ Function.Injective w ∧ (∀i,w i ∈ T e) ∧ 
   (∀i:Fin n,segment ℝ (w i.castSucc) (w i.succ) ⊆ T e) ∧ 
   (∀i:Fin n,Disjoint (openSegment ℝ (w i.castSucc) (w i.succ)) (range w)) ∧ 
   ∀i j:Fin n,i ≠ j  → 
   segment ℝ (w i.castSucc) (w i.succ)∩segment ℝ (w j.castSucc) (w j.succ) ⊆ 
   ({w i.castSucc,w i.succ}:Set X)∩{w j.castSucc,w j.succ}:=
   every_preconnected_actual_finite_straight_segment_book_contains_one_geometrically_simple_polygonal_arc_between_any_two_distinct_original_named_points (B e) (conn e) (p (a e)) (p (b e)) ((tVertex e _).mpr (Or.inl rfl)) ((tVertex e _).mpr (Or.inr rfl)) (fun h=>ab e (pi h))
 choose N Np w wa wb wi wT wseg woff wcross using each
 let F(e:A):Set X:=⋃k:Fin (N e),segment ℝ (w e k.castSucc) (w e k.succ)
 have subF(e:A):F e ⊆ T e:=by intro x xm;obtain ⟨i,im⟩:=mem_iUnion.mp xm;exact wseg e i im
 have am(e:A):p (a e) ∈ F e:=by
   let i:Fin (N e):=⟨0,Np e⟩
   exact mem_iUnion.mpr ⟨i,by change p (a e) ∈ segment ℝ (w e 0) (w e i.succ);rw [wa e];exact left_mem_segment ℝ _ _⟩
 have bm(e:A):p (b e) ∈ F e:=by
   let i:Fin (N e):=⟨N e-1,by have h:=Np e;omega⟩
   have e1:i.succ=Fin.last (N e):=Fin.ext (by have h:=Np e;simp [i];omega)
   exact mem_iUnion.mpr ⟨i,by rw [e1,wb e];exact right_mem_segment ℝ _ _⟩
 have containsEnds(e:A):({p (a e),p (b e)}:Set X) ⊆ F e:=by
   intro x xm
   rcases mem_insert_iff.mp xm with rfl|e1
   · exact am e
   · have h:x=p (b e):=mem_singleton_iff.mp e1
     rw [h];exact bm e
 refine ⟨N,Np,w,fun e=>⟨wa e,wb e,wi e⟩,woff,wcross,?_,?_,?_⟩
 · intro e d ne
   exact subset_antisymm ((inter_subset_inter (subF e) (subF d)).trans (tCross e d ne)) (inter_subset_inter (containsEnds e) (containsEnds d))
 · intro e v
   exact ⟨fun h=>(tVertex e v).mp (subF e h),fun h=>by rcases h with rfl|rfl;exact am e;exact bm e⟩
 · intro e x xm
   exact nearT e x (subF e xm)
end
end GenuineControlledDiskTaming





end

/- Source component Dec30ActualFullFiniteAffinePatchAssemblyOperationsJoinedV2; verified SHA256 e1e067d641098199fe7336656c76dded250512b50ba808598b8fed4697ff3a37. -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- An apparent noncanonical finite index set does not add a hidden
coordinate assumption to an ordinary finite closed-convex affine cover. -/
theorem hasFiniteAffineReadings_of_actual_arbitrary_finite_closed_convex_bank
 {E V I:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup V][NormedSpace ℝ V][Finite I]
 (K:Set E)(g:C(K,V))(P:I→Set E)(A:I→E→ᵃ[ℝ]V)(cov:K=⋃i,P i)
 (pc:∀i,IsClosed (P i)∧Convex ℝ (P i))(on:∀i,∀x:K,x.val∈P i → g x=A i x.val):
 HasFiniteAffineReadings K g:=by
 classical
 letI:Fintype I:=Fintype.ofFinite I
 let n:=Fintype.card I
 let e:Fin n≃I:=(Fintype.equivFin I).symm
 refine ⟨n,fun i=>P (e i),fun i=>A (e i),?_,fun i=>pc (e i),fun i=>on (e i)⟩
 rw [cov]
 ext z;constructor
 · intro h
   obtain ⟨i,im⟩:=mem_iUnion.mp h
   obtain ⟨j,rfl⟩:=e.surjective i
   exact mem_iUnion.mpr ⟨j,im⟩
 · intro h
   obtain ⟨j,jm⟩:=mem_iUnion.mp h
   exact mem_iUnion.mpr ⟨e j,jm⟩

/-- Every single genuine affine postcomposition preserves exact whole
finite-affine readings, including translations and changes of norm scale. -/
theorem finite_affine_readings_postcompose_actual_affine_map
 {E V W:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
 [NormedAddCommGroup W][NormedSpace ℝ W]
 (K:Set E)(g:C(K,V))(fin:HasFiniteAffineReadings K g)(A:V→ᵃ[ℝ]W):
 HasFiniteAffineReadings K ⟨fun x=>A (g x),A.continuous_of_finiteDimensional.comp g.continuous⟩:=by
 obtain ⟨n,Q,B,cov,qc,on⟩:=fin
 exact ⟨n,Q,fun i=>A.comp (B i),cov,qc,fun i x xm=>congrArg A (on i x xm)⟩
end
end GenuineControlledDiskTaming

open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Assembly of actual independently replaced finite-affine material patches.
The exact image-intersection criterion requires only that the replacements
agree on shared original labels and every coincident pair in different new
patches comes from a shared original label. The old map need NOT be injective.
Relative labels and error bounds are preserved pointwise for the whole stock. -/
theorem every_finite_closed_compatible_faithful_finite_affine_patch_family_with_exact_cross_patch_shared_labels_gives_one_whole_faithful_finite_affine_drawing
 {E V I:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V][Fintype I]
 (K:Set E)(g:C(K,V))(P:I→Set E)(cov:K=⋃i,P i)(pc:∀i,IsClosed (P i))
 (G:∀i,C(P i,V))
 (finite:∀i,HasFiniteAffineReadings (P i) (G i))
 (faith:∀i,Function.Injective (G i))
 (agree:∀i j,∀x:P i,∀y:P j,x.val=y.val→G i x=G j y)
 (separate:∀i j,i≠j→∀x:P i,∀y:P j,G i x=G j y→x.val=y.val)
 (ε:ℝ)(small:∀i,∀x:P i,∀y:K,x.val=y.val→dist (G i x) (g y)≤ε):
 ∃H:C(K,V),Function.Injective H∧HasFiniteAffineReadings K H∧
  (∀i,∀x:P i,∀y:K,x.val=y.val→H y=G i x)∧
  range H=⋃i,range (G i)∧∀x:K,dist (H x) (g x)≤ε:=by
 classical
 have sub(i:I):P i⊆K:=fun z zm=>cov.symm.le (mem_iUnion.mpr ⟨i,zm⟩)
 have owner(x:K):∃i,x.val∈P i:=mem_iUnion.mp (cov.le x.property)
 let f(x:K):V:=G (owner x).choose ⟨x.val,(owner x).choose_spec⟩
 have exactOn(i:I)(x:P i)(y:K)(eq:x.val=y.val):f y=G i x:=
   agree (owner y).choose i _ x eq.symm
 let Z(i:I):Set K:=Subtype.val ⁻¹' P i
 have cover:(⋃i,Z i)=univ:=eq_univ_of_forall (fun x=>mem_iUnion.mpr (owner x))
 have zc(i:I):IsClosed (Z i):=(pc i).preimage continuous_subtype_val
 have ct(i:I):ContinuousOn f (Z i):=by
   rw [continuousOn_iff_continuous_restrict]
   let M:Z i→P i:=fun x=>⟨x.val.val,x.property⟩
   have mc:Continuous M:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
   exact ((G i).continuous.comp mc).congr (fun x=>(exactOn i (M x) x.val rfl).symm)
 let H:C(K,V):=⟨f,(locallyFinite_of_finite Z).continuous cover zc ct⟩
 have marked(i:I)(x:P i)(y:K)(eq:x.val=y.val):H y=G i x:=exactOn i x y eq
 have hi:Function.Injective H:=by
   intro x y he
   obtain ⟨i,im⟩:=owner x
   obtain ⟨j,jm⟩:=owner y
   have cmp:G i ⟨x.val,im⟩=G j ⟨y.val,jm⟩:=(marked i _ x rfl).symm.trans (he.trans (marked j _ y rfl))
   by_cases e:i=j
   · subst j
     exact Subtype.ext (congrArg (fun z:P i=>z.val) (faith i cmp))
   · exact Subtype.ext (separate i j e _ _ cmp)
 choose n Q A qcov qc on using finite
 let J:=Σ i:I,Fin (n i)
 let R(j:J):Set E:=Q j.1 j.2
 let B(j:J):E→ᵃ[ℝ]V:=A j.1 j.2
 have rc:∀j,IsClosed (R j)∧Convex ℝ (R j):=fun j=>qc j.1 j.2
 have full:K=⋃j,R j:=by
   ext x;constructor
   · intro xm
     obtain ⟨i,im⟩:=mem_iUnion.mp (cov.le xm)
     obtain ⟨j,jm⟩:=mem_iUnion.mp ((qcov i).le im)
     exact mem_iUnion.mpr ⟨⟨i,j⟩,jm⟩
   · intro xm
     obtain ⟨⟨i,j⟩,jm⟩:=mem_iUnion.mp xm
     exact sub i ((qcov i).symm.le (mem_iUnion.mpr ⟨j,jm⟩))
 have reads(j:J)(x:K)(xm:x.val∈R j):H x=B j x.val:=by
   have inP:x.val∈P j.1:=(qcov j.1).symm.le (mem_iUnion.mpr ⟨j.2,xm⟩)
   exact (marked j.1 ⟨x.val,inP⟩ x rfl).trans (on j.1 j.2 ⟨x.val,inP⟩ xm)
 let m:=Fintype.card J
 let e:Fin m≃J:=(Fintype.equivFin J).symm
 have book:K=⋃i,R (e i):=by
   rw [full];ext x;constructor
   · intro h
     obtain ⟨j,jm⟩:=mem_iUnion.mp h
     obtain ⟨i,rfl⟩:=e.surjective j
     exact mem_iUnion.mpr ⟨i,jm⟩
   · intro h
     obtain ⟨i,im⟩:=mem_iUnion.mp h
     exact mem_iUnion.mpr ⟨e i,im⟩
 refine ⟨H,hi,⟨m,fun i=>R (e i),fun i=>B (e i),book,fun i=>rc (e i),fun i=>reads (e i)⟩,marked,?_,?_⟩
 · ext z;constructor
   · rintro ⟨x,rfl⟩
     obtain ⟨i,im⟩:=owner x
     exact mem_iUnion.mpr ⟨i,⟨⟨x.val,im⟩,(marked i _ x rfl).symm⟩⟩
   · intro zm
     obtain ⟨i,x,rfl⟩:=mem_iUnion.mp zm
     exact ⟨⟨x.val,sub i x.property⟩,marked i x _ rfl⟩
 · intro x
   obtain ⟨i,im⟩:=owner x
   rw [marked i ⟨x.val,im⟩ x rfl]
   exact small i _ x rfl
end
end GenuineControlledDiskTaming

open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Global relative surgery of one genuine physical contact cluster. The
outside original material is retained pointwise. Any finite disjoint
replacement patches lying strictly within the respective disjoint physical balls except
at their exact original whole boundary labels give one faithful global
finite-affine drawing, with explicit uniform error 2ρ. The old drawing
need not be injective within or across the replaced material. -/
theorem every_exact_finite_disjoint_relative_patch_repair_of_finitely_many_physical_contact_clusters_gives_a_whole_faithful_finite_affine_drawing_unchanged_on_its_actual_outside
 {E V I M:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V][Fintype I]
 (K O:Set E)(P:I→Set E)(cov:K=O∪⋃i,P i)
 (oc:IsClosed O)(pc:∀i,IsClosed (P i))(dis:∀i j,i≠j→Disjoint (P i) (P j))
 (overlap:∀i,O∩P i=frontier (P i))
 (g:C(K,V))(y:M→V)(owner:I→M)(ρ:ℝ)(rp:0<ρ)
 (pdis:∀j k,j≠k→Disjoint (closedBall (y j) ρ) (closedBall (y k) ρ))
 (oldinj:InjOn g (Subtype.val ⁻¹' O))(out:∀x:K,x.val∈O→∀j:M,ρ≤dist (g x) (y j))
 (inold:∀i,∀x:K,x.val∈P i→dist (g x) (y (owner i))≤ρ)
 (oldfinite:HasFiniteAffineReadings O
    ⟨fun x=>g ⟨x.val,cov.symm.le (Or.inl x.property)⟩,g.continuous.comp (continuous_subtype_val.subtype_mk _)⟩)
 (F:∀i,C(P i,V))(fi:∀i,Function.Injective (F i))(finite:∀i,HasFiniteAffineReadings (P i) (F i))
 (marks:∀i,∀x:P i,∀z:K,x.val∈frontier (P i)→x.val=z.val→F i x=g z)
 (strict:∀i,∀x:P i,x.val∈interior (P i)→dist (F i x) (y (owner i))<ρ)
 (bound:∀i,∀x:P i,dist (F i x) (y (owner i))≤ρ)
 (fdis:∀i j,i≠j → owner i=owner j → Disjoint (range (F i)) (range (F j))):
 ∃H:C(K,V),Function.Injective H∧HasFiniteAffineReadings K H∧
  (∀x:K,x.val∈O→H x=g x)∧
  (∀i,∀x:P i,∀z:K,x.val=z.val→H z=F i x)∧
  ∀x:K,dist (H x) (g x)≤2*ρ:=by
 classical
 let J:=Option I
 let Q:J→Set E:=fun j=>j.elim O P
 have cover:K=⋃j,Q j:=by
   rw [cov]
   ext x;constructor
   · rintro (xo|xp)
     · exact mem_iUnion.mpr ⟨none,xo⟩
     · obtain ⟨i,im⟩:=mem_iUnion.mp xp
       exact mem_iUnion.mpr ⟨some i,im⟩
   · intro xm
     obtain ⟨j,jm⟩:=mem_iUnion.mp xm
     rcases j with _|i
     · exact Or.inl jm
     · exact Or.inr (mem_iUnion.mpr ⟨i,jm⟩)
 have closed:∀j,IsClosed (Q j):=by intro j;cases j;exact oc;exact pc _
 let v(x:O):K:=⟨x.val,cov.symm.le (Or.inl x.property)⟩
 let Gold:C(O,V):=⟨fun x=>g (v x),g.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
 let G:∀j,C(Q j,V):=fun j=>match j with
   | none=>Gold
   | some i=>F i
 have fin:∀j,HasFiniteAffineReadings (Q j) (G j):=by intro j;cases j;exact oldfinite;exact finite _
 have faith:∀j,Function.Injective (G j):=by
   intro j;rcases j with _|i
   · intro a b e
     exact Subtype.ext (congrArg (fun z:K=>z.val) (oldinj a.property b.property e))
   · exact fi i
 have matchOld(i:I)(x:P i)(xo:x.val∈O):F i x=Gold ⟨x.val,xo⟩:=
   marks i x (v ⟨x.val,xo⟩) ((overlap i).le ⟨xo,x.property⟩) rfl
 have compareOld(i:I)(x:P i)(z:O)(eq:F i x=Gold z):x.val=z.val:=by
   have xout:ρ≤dist (F i x) (y (owner i)):=by rw [eq];exact out (v z) z.property (owner i)
   have no:x.val∉interior (P i):=fun hi=>(strict i x hi).not_ge xout
   have border:x.val∈frontier (P i):=⟨subset_closure x.property,no⟩
   have xo:x.val∈O:=((overlap i).symm.le border).1
   have e:g (v ⟨x.val,xo⟩)=g (v z):=(matchOld i x xo).symm.trans eq
   exact congrArg Subtype.val (oldinj xo z.property e)
 have agree:∀i j:J,∀x:Q i,∀z:Q j,x.val=z.val→G i x=G j z:=by
   intro i j x z eq
   rcases i with _|i <;> rcases j with _|j
   · exact congrArg Gold (Subtype.ext eq)
   · exact (congrArg Gold (Subtype.ext eq)).trans (matchOld j z (eq ▸ x.property)).symm
   · exact (matchOld i x (eq.symm ▸ z.property)).trans (congrArg Gold (Subtype.ext eq))
   · by_cases ne:i=j
     · subst j;exact congrArg (F i) (Subtype.ext eq)
     · exact False.elim (disjoint_left.mp (dis i j ne) x.property (eq.symm ▸ z.property))
 have separate:∀i j:J,i≠j→∀x:Q i,∀z:Q j,G i x=G j z→x.val=z.val:=by
   intro i j ne x z eq
   rcases i with _|i <;> rcases j with _|j
   · exact False.elim (ne rfl)
   · exact (compareOld j z x eq.symm).symm
   · exact compareOld i x z eq
   · have ij:i≠j:=fun e=>ne (congrArg Option.some e)
     have e:F i x=F j z:=eq
     by_cases same:owner i=owner j
     · exact False.elim (disjoint_left.mp (fdis i j ij same) (mem_range_self (f:=F i) x) (e.symm ▸ mem_range_self (f:=F j) z))
     · exact False.elim (disjoint_left.mp (pdis (owner i) (owner j) same) (mem_closedBall.mpr (bound i x)) (e.symm ▸ mem_closedBall.mpr (bound j z)))
 have near:∀j:J,∀x:Q j,∀z:K,x.val=z.val→dist (G j x) (g z)≤2*ρ:=by
   intro j x z eq
   rcases j with _|i
   · have e:v x=z:=Subtype.ext eq
     change dist (g (v x)) (g z)≤2*ρ
     rw [e,dist_self];positivity
   · have p:dist (g z) (y (owner i))≤ρ:=inold i z (eq ▸ x.property)
     change dist (F i x) (g z)≤2*ρ
     have t:=dist_triangle (F i x) (y (owner i)) (g z)
     rw [dist_comm (y (owner i)) (g z)] at t
     linarith [bound i x]
 obtain ⟨H,hi,hf,hmark,_,small⟩:=
   every_finite_closed_compatible_faithful_finite_affine_patch_family_with_exact_cross_patch_shared_labels_gives_one_whole_faithful_finite_affine_drawing
     K g Q cover closed G fin faith agree separate (2*ρ) near
 refine ⟨H,hi,hf,?_,fun i x z eq=>hmark (some i) x z eq,small⟩
 intro x xo
 have e:v ⟨x.val,xo⟩=x:=Subtype.ext rfl
 exact (hmark none ⟨x.val,xo⟩ x rfl).trans (congrArg g e)
end
end GenuineControlledDiskTaming





end

/- Source component Dec30ExactFiniteAffineTimeSegmentAndWholeOriginalGraphLabelRealizationJoinedV3; verified SHA256 bef79e4165e55081e110222e5e0ce0fad3722c5862fa583909e7f4fb8f93342a. -/
section
/- Exact source component draft-dec30-exact-simple-straight-arc-faithful-finite-affine-time-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- An exact simple finite straight arc admits a whole faithful
continuous finite-affine time parametrization, with the original
two endpoint marks and the entire exact geometric edge book. Every
successive unit time interval reads precisely its true edge. -/
theorem every_exact_simple_finite_straight_arc_has_one_faithful_finite_affine_whole_marked_time_parametrization
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (n:ℕ)(np:0 < n)(v:Fin (n+1) → E)(vi:Function.Injective v)
 (cross:∀i j:Fin n,i ≠ j  → 
  segment ℝ (v i.castSucc) (v i.succ)∩segment ℝ (v j.castSucc) (v j.succ) ⊆ 
  ({v i.castSucc,v i.succ}:Set E)∩{v j.castSucc,v j.succ}):
 let K:=Icc (0:ℝ) n
 ∃F:C(K,E),Function.Injective F ∧ HasFiniteAffineReadings K F ∧ 
  F ⟨0,by exact ⟨le_rfl,by positivity⟩⟩=v 0 ∧ 
  F ⟨n,by exact ⟨by positivity,le_rfl⟩⟩=v (Fin.last n) ∧ 
  range F=⋃i:Fin n,segment ℝ (v i.castSucc) (v i.succ) ∧ 
  ∀i:Fin n,∀x:K,x.val ∈ Icc (i.val:ℝ) ((i.val:ℝ)+1) → 
    F x=AffineMap.lineMap (k:=ℝ) (v i.castSucc) (v i.succ) (x.val-i.val):=by
 classical
 dsimp only
 let K:=Icc (0:ℝ) n
 let Q(i:Fin n):Set ℝ:=Icc (i.val:ℝ) ((i.val:ℝ)+1)
 let A(i:Fin n):ℝ→ᵃ[ℝ]E:=(AffineMap.lineMap (k:=ℝ) (v i.castSucc) (v i.succ)).comp
   (AffineMap.id ℝ ℝ-AffineMap.const ℝ ℝ (i.val:ℝ))
 have law(i:Fin n)(x:ℝ):A i x=AffineMap.lineMap (k:=ℝ) (v i.castSucc) (v i.succ) (x-i.val):=rfl
 have cov:K=⋃i,Q i:=by
   ext x;constructor
   · intro xm
     by_cases eq:x=(n:ℝ)
     · let i:Fin n:=⟨n-1,by omega⟩
       have e:i.val+1=n:=by dsimp [i];omega
       have cast:((i.val:ℝ)+1)=(n:ℝ):=by exact_mod_cast e
       exact mem_iUnion.mpr ⟨i,by change (i.val:ℝ) ≤ x ∧ x ≤ (i.val:ℝ)+1;rw [eq,←cast];constructor <;>linarith⟩
     · have lt:x < (n:ℝ):=lt_of_le_of_ne xm.2 eq
       let i:Fin n:=⟨⌊x⌋₊,(Nat.floor_lt xm.1).mpr lt⟩
       exact mem_iUnion.mpr ⟨i,⟨Nat.floor_le xm.1,(Nat.lt_floor_add_one x).le⟩⟩
   · intro xm
     obtain ⟨i,im⟩:=mem_iUnion.mp xm
     have cast:((i.val:ℝ)+1) ≤ (n:ℝ):=by exact_mod_cast (show i.val+1 ≤ n by omega)
     exact ⟨(Nat.cast_nonneg _).trans im.1,im.2.trans cast⟩
 have ni(i:Fin n):v i.castSucc ≠ v i.succ:=by
   intro e
   have q:=congrArg Fin.val (vi e)
   simp at q
 have inject(i:Fin n):Function.Injective (A i):=by
   intro x y eq
   rw [law,law] at eq
   have t:=AffineMap.lineMap_injective ℝ (ni i) eq
   linarith
 have leftVal(i:Fin n):A i (i.val:ℝ)=v i.castSucc:=by rw [law,sub_self];simp
 have rightVal(i:Fin n):A i ((i.val:ℝ)+1)=v i.succ:=by rw [law,add_sub_cancel_left];simp
 have image(i:Fin n)(x:ℝ)(xm:x ∈ Q i):A i x ∈ segment ℝ (v i.castSucc) (v i.succ):=by
   rw [segment_eq_image_lineMap,law]
   refine ⟨x-i.val,⟨by linarith [xm.1],by linarith [xm.2]⟩,rfl⟩
 have orderRead(i j:Fin n)(ij:i.val < j.val)(x:ℝ)(xi:x ∈ Q i)(xj:x ∈ Q j):A i x=A j x:=by
   have int:i.val+1 ≤ j.val:=by omega
   have cmp:(i.val:ℝ)+1 ≤ j.val:=by exact_mod_cast int
   have e:x=(i.val:ℝ)+1:=by linarith [xi.2,xj.1]
   have f:x=(j.val:ℝ):=by linarith [xi.2,xj.1]
   have ind:i.val+1=j.val:=by exact_mod_cast (e.symm.trans f)
   have same:i.succ=j.castSucc:=Fin.ext ind
   calc
    A i x=v i.succ:=e.symm ▸ rightVal i
    _=v j.castSucc:=congrArg v same
    _=A j x:=(f.symm ▸ leftVal j).symm
 have compatible(i j:Fin n)(x:ℝ)(xi:x ∈ Q i)(xj:x ∈ Q j):A i x=A j x:=by
   by_cases e:i=j
   · subst j;rfl
   · rcases lt_or_gt_of_ne (fun h=>e (Fin.ext h)) with ij|ji
     · exact orderRead i j ij x xi xj
     · exact (orderRead j i ji x xj xi).symm
 have timeAt(i:Fin n)(x:ℝ)(z:E)(zm:z ∈ ({v i.castSucc,v i.succ}:Set E))(eq:A i x=z):
    ∃j:Fin (n+1),z=v j ∧ x=(j.val:ℝ):=by
   rcases mem_insert_iff.mp zm with e|e
   · exact ⟨i.castSucc,e,inject i (eq.trans (e.trans (leftVal i).symm))⟩
   · have f:z=v i.succ:=mem_singleton_iff.mp e
     refine ⟨i.succ,f,?_⟩
     have h:=inject i (eq.trans (f.trans (rightVal i).symm))
     simpa using h
 have equalTime(i j:Fin n)(neq:i ≠ j)(x y:ℝ)(xi:x ∈ Q i)(yj:y ∈ Q j)(eq:A i x=A j y):x=y:=by
   have meet:=cross i j neq ⟨image i x xi,eq.symm ▸ image j y yj⟩
   obtain ⟨k,ke,kt⟩:=timeAt i x (A i x) meet.1 rfl
   obtain ⟨l,le,lt⟩:=timeAt j y (A i x) meet.2 eq.symm
   have same:k=l:=vi (ke.symm.trans le)
   rw [kt,lt,same]
 have owner(x:K):∃i,x.val ∈ Q i:=mem_iUnion.mp (cov.le x.property)
 let f(x:K):E:=A (owner x).choose x.val
 have exactRead(i:Fin n)(x:K)(xm:x.val ∈ Q i):f x=A i x.val:=
   compatible (owner x).choose i x.val (owner x).choose_spec xm
 let Z(i:Fin n):Set K:=Subtype.val ⁻¹' Q i
 have full:(⋃i,Z i)=univ:=eq_univ_of_forall (fun x=>mem_iUnion.mpr (owner x))
 have zc(i:Fin n):IsClosed (Z i):=isClosed_Icc.preimage continuous_subtype_val
 have ct(i:Fin n):ContinuousOn f (Z i):=
    ((A i).continuous_of_finiteDimensional.comp continuous_subtype_val).continuousOn.congr
      (fun x xm=>(exactRead i x xm))
 let F:C(K,E):=⟨f,(locallyFinite_of_finite Z).continuous full zc ct⟩
 have fi:Function.Injective F:=by
   intro x y eq
   obtain ⟨i,ix⟩:=owner x
   obtain ⟨j,jy⟩:=owner y
   have e:A i x.val=A j y.val:=(exactRead i x ix).symm.trans (eq.trans (exactRead j y jy))
   by_cases same:i=j
   · subst j;exact Subtype.ext (inject i e)
   · exact Subtype.ext (equalTime i j same x.val y.val ix jy e)
 have fin:HasFiniteAffineReadings K F:=
   ⟨n,Q,A,cov,fun _=>⟨isClosed_Icc,convex_Icc _ _⟩,exactRead⟩
 have start:F ⟨0,by exact ⟨le_rfl,by positivity⟩⟩=v 0:=by
   let i:Fin n:=⟨0,np⟩
   let x:K:=⟨0,by exact ⟨le_rfl,by positivity⟩⟩
   have xm:x.val∈Q i:=by norm_num [x,Q,i]
   change f x=v 0
   rw [exactRead i x xm]
   simpa [x,i] using leftVal i
 have finish:F ⟨n,by exact ⟨by positivity,le_rfl⟩⟩=v (Fin.last n):=by
   let i:Fin n:=⟨n-1,by omega⟩
   have e:i.val+1=n:=by dsimp [i];omega
   have cast:((i.val:ℝ)+1)=(n:ℝ):=by exact_mod_cast e
   let x:K:=⟨n,by exact ⟨by positivity,le_rfl⟩⟩
   have xm:x.val∈Q i:=by change (i.val:ℝ) ≤ n ∧ (n:ℝ) ≤ i.val+1;rw [←cast];constructor <;>linarith
   change f x=v (Fin.last n)
   calc
    f x=A i (n:ℝ):=exactRead i x xm
    _ = A i ((i.val:ℝ)+1):=congrArg (A i) cast.symm
    _ = v i.succ:=rightVal i
    _ = v (Fin.last n):=congrArg v (Fin.ext e)
 have ran:range F=⋃i:Fin n,segment ℝ (v i.castSucc) (v i.succ):=by
   ext z;constructor
   · rintro ⟨x,rfl⟩
     obtain ⟨i,ix⟩:=owner x
     refine mem_iUnion.mpr ⟨i,?_⟩
     change f x∈segment ℝ (v i.castSucc) (v i.succ)
     rw [exactRead i x ix]
     exact image i x.val ix
   · intro zm
     obtain ⟨i,im⟩:=mem_iUnion.mp zm
     rw [segment_eq_image_lineMap] at im
     obtain ⟨t,tm,te⟩:=im
     let x:ℝ:=i.val+t
     have xm:x ∈ Q i:=⟨by dsimp [x];linarith [tm.1],by dsimp [x];linarith [tm.2]⟩
     let u:K:=⟨x,cov.symm.le (mem_iUnion.mpr ⟨i,xm⟩)⟩
     refine ⟨u,(exactRead i u xm).trans ?_⟩
     rw [law,show x-(i.val:ℝ)=t from by dsimp [x];ring]
     exact te
 exact ⟨F,fi,fin,start,finish,ran,fun i x xm=>(exactRead i x xm).trans (law i x.val)⟩
end
end GenuineControlledDiskTaming


end

/- Exact source component draft-dec30-exact-simple-geometric-arc-faithful-finite-affine-reading-on-prescribed-material-segment-v2.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A genuine simple finite polygonal arc can be read faithfully and
finitely affinely on ANY prescribed nondegenerate original raw
material segment, retaining the two endpoint labels exactly and the
whole exact new geometric arc image. No external time or
parametrization convention is assumed. -/
theorem every_exact_simple_finite_geometric_arc_has_one_faithful_finite_affine_reading_on_any_prescribed_nondegenerate_original_material_segment_with_exact_two_endpoint_labels
 {E V:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V]
 (a b:E)(ab:a ≠ b)(n:ℕ)(np:0 < n)(v:Fin (n+1) → V)(vi:Function.Injective v)
 (cross:∀i j:Fin n,i ≠ j  → 
  segment ℝ (v i.castSucc) (v i.succ)∩segment ℝ (v j.castSucc) (v j.succ) ⊆ 
  ({v i.castSucc,v i.succ}:Set V)∩{v j.castSucc,v j.succ}):
 let K:=segment ℝ a b
 ∃F:C(K,V),Function.Injective F ∧ HasFiniteAffineReadings K F ∧ 
  F ⟨a,left_mem_segment ℝ a b⟩=v 0 ∧ 
  F ⟨b,right_mem_segment ℝ a b⟩=v (Fin.last n) ∧ 
  range F=⋃i:Fin n,segment ℝ (v i.castSucc) (v i.succ):=by
 classical
 dsimp only
 let K:=segment ℝ a b
 let D:=Icc (0:ℝ) n
 obtain ⟨G,gi,gf,ga,gb,gr,_⟩:=every_exact_simple_finite_straight_arc_has_one_faithful_finite_affine_whole_marked_time_parametrization n np v vi cross
 obtain ⟨L,li⟩:=every_actual_real_normed_space_segment_has_one_faithful_continuous_real_linear_coordinate a b
 have lne:L b-L a ≠ 0:=sub_ne_zero.mpr (fun eq=>ab (li (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) eq.symm))
 let s:ℝ:=(n:ℝ)/(L b-L a)
 have sn:s ≠ 0:=div_ne_zero (by exact_mod_cast np.ne') lne
 let A:E→ᵃ[ℝ]ℝ:=s • (L.toLinearMap.toAffineMap-AffineMap.const ℝ E (L a))
 have law(x:E):A x=s*(L x-L a):=rfl
 have readLine(t:ℝ):A (AffineMap.lineMap (k:=ℝ) a b t)=(n:ℝ)*t:=by
   rw [law,AffineMap.lineMap_apply_module']
   simp only [map_add,map_smul,map_sub,smul_eq_mul]
   dsimp [s]
   have p:t*(L b-L a)+L a-L a=t*(L b-L a):=by ring
   rw [p]
   field_simp
 have maps(x:K):A x.val ∈ D:=by
   obtain ⟨t,tm,eq⟩:=(segment_eq_image_lineMap ℝ a b).le x.property
   rw [←eq,readLine]
   exact ⟨mul_nonneg (Nat.cast_nonneg _) tm.1,mul_le_of_le_one_right (Nat.cast_nonneg _) tm.2⟩
 let P:C(K,ℝ):=⟨fun x=>A x.val,A.continuous_of_finiteDimensional.comp continuous_subtype_val⟩
 have pc:IsClosed K:=by
   change IsClosed (segment ℝ a b)
   rw [segment_eq_image_lineMap]
   exact (isCompact_Icc.image ((AffineMap.lineMap (k:=ℝ) a b).continuous_of_finiteDimensional)).isClosed
 have pf:HasFiniteAffineReadings K P:=⟨1,fun _=>K,fun _=>A,by ext x;constructor;intro h;exact mem_iUnion.mpr ⟨(0:Fin 1),h⟩;intro h;obtain ⟨i,hi⟩:=mem_iUnion.mp h;exact hi,fun _=>⟨pc,convex_segment (𝕜:=ℝ) _ _⟩,fun _ _ _=>rfl⟩
 have pi:Function.Injective P:=by
   intro x y eq
   change A x.val=A y.val at eq
   rw [law,law] at eq
   have h:=mul_left_cancel₀ sn eq
   exact Subtype.ext (li x.property y.property (sub_left_injective h))
 let F:C(K,V):=G.comp ⟨fun x=>⟨P x,maps x⟩,P.continuous.subtype_mk _⟩
 have fi:Function.Injective F:=gi.comp (fun a b eq=>pi (congrArg (fun z:D=>z.val) eq))
 have ff:=finite_affine_readings_compose_on_their_exact_contained_whole_range K D P G maps pf gf
 have start:A a=0:=by
   have h:=readLine 0
   rw [AffineMap.lineMap_apply_zero,mul_zero] at h
   exact h
 have last:A b=n:=by
   have h:=readLine 1
   rw [AffineMap.lineMap_apply_one,mul_one] at h
   exact h
 have surj:Function.Surjective (fun x:K=>(⟨P x,maps x⟩:D)):=by
   intro y
   let t:=y.val/(n:ℝ)
   have nn:0 < (n:ℝ):=by exact_mod_cast np
   have tm:t ∈ Icc (0:ℝ) 1:=⟨div_nonneg y.property.1 nn.le,(div_le_iff₀ nn).mpr (by simpa using y.property.2)⟩
   let x:K:=⟨AffineMap.lineMap (k:=ℝ) a b t,(segment_eq_image_lineMap ℝ a b).symm.le ⟨t,tm,rfl⟩⟩
   refine ⟨x,Subtype.ext ?_⟩
   change A (AffineMap.lineMap (k:=ℝ) a b t)=y.val
   rw [readLine]
   dsimp [t]
   field_simp
 refine ⟨F,fi,ff,?_,?_,?_⟩
 · change G ⟨A a,maps ⟨a,left_mem_segment ℝ a b⟩⟩=v 0
   rw [show (⟨A a,maps ⟨a,left_mem_segment ℝ a b⟩⟩:D)=⟨0,by exact ⟨le_rfl,by positivity⟩⟩ from Subtype.ext start]
   exact ga
 · change G ⟨A b,maps ⟨b,right_mem_segment ℝ a b⟩⟩=v (Fin.last n)
   rw [show (⟨A b,maps ⟨b,right_mem_segment ℝ a b⟩⟩:D)=⟨n,by exact ⟨by positivity,le_rfl⟩⟩ from Subtype.ext last]
   exact gb
 · rw [←gr]
   change range (G ∘ (fun x:K=>(⟨P x,maps x⟩:D)))=range G
   exact surj.range_comp G
end
end GenuineControlledDiskTaming



end

/- Exact source component draft-dec30-exact-original-straight-material-graph-to-target-polygonal-graph-whole-faithful-label-realization-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact whole-graph label realization: a finite true original
embedded straight material graph and a finite true target simple
polygonal edge graph with exactly the same marked vertex incidences
give one continuous faithful finite-affine drawing of the entire
original graph, not merely a nearby unparametrized image. Every
original vertex label reads its prescribed new vertex, every whole
original material edge reads exactly its own prescribed new polygonal
edge, and a whole-edge displacement bound transfers to every label. -/
theorem every_exact_finite_embedded_original_straight_material_graph_and_target_simple_polygonal_graph_with_the_same_marked_vertex_incidences_have_one_faithful_finite_affine_whole_original_graph_label_realization
 {E V I A:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V][Fintype A]
 (p:I → E)(pi:Function.Injective p)(q:I → V)(qi:Function.Injective q)
 (a b:A → I)(ab:∀e,a e ≠ b e):
 let Q(e:A):Set E:=segment ℝ (p (a e)) (p (b e))
 (∀e d,e ≠ d → Q e∩Q d ⊆ ({p (a e),p (b e)}:Set E)∩{p (a d),p (b d)}) → 
 ∀(n:A → ℕ)(np:∀e,0 < n e)(w:∀e,Fin (n e+1) → V),
 (∀e,w e 0=q (a e) ∧ w e (Fin.last (n e))=q (b e) ∧ Function.Injective (w e)) → 
 (∀e,∀k l:Fin (n e),k ≠ l  → 
   segment ℝ (w e k.castSucc) (w e k.succ)∩segment ℝ (w e l.castSucc) (w e l.succ) ⊆ 
   ({w e k.castSucc,w e k.succ}:Set V)∩{w e l.castSucc,w e l.succ}) → 
 let T (e:A):Set V:=⋃k:Fin (n e),segment ℝ (w e k.castSucc) (w e k.succ)
 (∀e d,e ≠ d → T e∩T d ⊆ ({q (a e),q (b e)}:Set V)∩{q (a d),q (b d)}) → 
 let K:Set E:=⋃e:A,Q e
 ∀(old:C(K,V))(ε:ℝ),
 (∀e,∀x:K,x.val ∈ Q e → ∀z ∈ T e,dist z (old x) ≤ ε) → 
 ∃F:C(K,V),Function.Injective F ∧ HasFiniteAffineReadings K F ∧ 
  (∀e,∀x:K,x.val ∈ Q e → F x ∈ T e) ∧ 
  (∀e,∀z ∈ T e,∃x:K,x.val ∈ Q e ∧ F x=z) ∧ 
  (∀e,∀x:K,x.val=p (a e) → F x=q (a e)) ∧ 
  (∀e,∀x:K,x.val=p (b e) → F x=q (b e)) ∧ 
  ∀x:K,dist (F x) (old x) ≤ ε:=by
 classical
 dsimp only
 let Q(e:A):Set E:=segment ℝ (p (a e)) (p (b e))
 intro crossQ n np w marks crossW
 let T (e:A):Set V:=⋃k:Fin (n e),segment ℝ (w e k.castSucc) (w e k.succ)
 intro crossT
 let K:Set E:=⋃e:A,Q e
 intro old ε near
 have sub(e:A):Q e ⊆ K:=fun x xm=>mem_iUnion.mpr ⟨e,xm⟩
 have pc(e:A):IsClosed (Q e):=by
   change IsClosed (segment ℝ (p (a e)) (p (b e)))
   rw [segment_eq_image_lineMap]
   exact (isCompact_Icc.image ((AffineMap.lineMap (k:=ℝ) (p (a e)) (p (b e))).continuous_of_finiteDimensional)).isClosed
 have draw(e:A):∃G:C(Q e,V),Function.Injective G ∧ HasFiniteAffineReadings (Q e) G ∧ 
   G ⟨p (a e),left_mem_segment ℝ _ _⟩=q (a e) ∧ 
   G ⟨p (b e),right_mem_segment ℝ _ _⟩=q (b e) ∧ range G=T e:=by
   obtain ⟨G,gi,gf,ga,gb,gr⟩:=
     every_exact_simple_finite_geometric_arc_has_one_faithful_finite_affine_reading_on_any_prescribed_nondegenerate_original_material_segment_with_exact_two_endpoint_labels
       (p (a e)) (p (b e)) (fun eq=>ab e (pi eq)) (n e) (np e) (w e) (marks e).2.2 (crossW e)
   exact ⟨G,gi,gf,ga.trans (marks e).1,gb.trans (marks e).2.1,gr⟩
 choose G gi gf ga gb gr using draw
 have endA(e:A)(x:Q e)(h:x.val=p (a e)):G e x=q (a e):=by
   have eq:x=(⟨p (a e),left_mem_segment ℝ _ _⟩:Q e):=Subtype.ext h
   rw [eq];exact ga e
 have endB(e:A)(x:Q e)(h:x.val=p (b e)):G e x=q (b e):=by
   have eq:x=(⟨p (b e),right_mem_segment ℝ _ _⟩:Q e):=Subtype.ext h
   rw [eq];exact gb e
 have src(e:A)(x:Q e)(h:x.val ∈ ({p (a e),p (b e)}:Set E)):
   ∃i:I,x.val=p i ∧ G e x=q i:=by
   rcases mem_insert_iff.mp h with u|u
   · exact ⟨a e,u,endA e x u⟩
   · have k:x.val=p (b e):=mem_singleton_iff.mp u
     exact ⟨b e,k,endB e x k⟩
 have dst(e:A)(x:Q e)(h:G e x ∈ ({q (a e),q (b e)}:Set V)):
   ∃i:I,x.val=p i ∧ G e x=q i:=by
   rcases mem_insert_iff.mp h with u|u
   · have eq:x=(⟨p (a e),left_mem_segment ℝ _ _⟩:Q e):=gi e (u.trans (ga e).symm)
     exact ⟨a e,congrArg Subtype.val eq,u⟩
   · have k:G e x=q (b e):=mem_singleton_iff.mp u
     have eq:x=(⟨p (b e),right_mem_segment ℝ _ _⟩:Q e):=gi e (k.trans (gb e).symm)
     exact ⟨b e,congrArg Subtype.val eq,k⟩
 have agree(e d:A)(x:Q e)(y:Q d)(eq:x.val=y.val):G e x=G d y:=by
   by_cases same:e=d
   · subst d
     exact congrArg (G e) (Subtype.ext eq)
   · have hit:=crossQ e d same ⟨x.property,eq.symm ▸ y.property⟩
     obtain ⟨i,xi,xi'⟩:=src e x hit.1
     obtain ⟨j,yj,yj'⟩:=src d y (eq ▸ hit.2)
     have same:i=j:=pi (xi.symm.trans (eq.trans yj))
     rw [xi',yj',same]
 have sep(e d:A)(ne:e ≠ d)(x:Q e)(y:Q d)(eq:G e x=G d y):x.val=y.val:=by
   have hit:=crossT e d ne ⟨(gr e).le (mem_range_self x),eq.symm ▸ (gr d).le (mem_range_self y)⟩
   obtain ⟨i,xi,xi'⟩:=dst e x hit.1
   obtain ⟨j,yj,yj'⟩:=dst d y (eq ▸ hit.2)
   have same:i=j:=qi (xi'.symm.trans (eq.trans yj'))
   rw [xi,yj,same]
 obtain ⟨F,fi,ff,fmark,_,fnear⟩:=
   every_finite_closed_compatible_faithful_finite_affine_patch_family_with_exact_cross_patch_shared_labels_gives_one_whole_faithful_finite_affine_drawing
     K old Q rfl pc G gf gi agree sep ε
       (fun e x y eq=>near e y (eq ▸ x.property) (G e x) ((gr e).le (mem_range_self x)))
 refine ⟨F,fi,ff,?_,?_,?_,?_,fnear⟩
 · intro e x xm
   rw [fmark e ⟨x.val,xm⟩ x rfl]
   exact (gr e).le (mem_range_self _)
 · intro e z zm
   obtain ⟨x,xz⟩:=(gr e).symm.le zm
   exact ⟨⟨x.val,sub e x.property⟩,x.property,(fmark e x _ rfl).trans xz⟩
 · intro e x eq
   exact (fmark e ⟨p (a e),left_mem_segment ℝ _ _⟩ x eq.symm).trans (ga e)
 · intro e x eq
   exact (fmark e ⟨p (b e),right_mem_segment ℝ _ _⟩ x eq.symm).trans (gb e)
end
end GenuineControlledDiskTaming


end




end

/- Source component Dec30ActualFullRawGridFaithfulFiniteAffinePolygonalLabelApproximationAndExactOscillationBoundV3; verified SHA256 c0e3790ccded77b3c93cef674dbd69465c6cf2314183504a389ba53d3b2594c7. -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Literal outer coordinate box of the finite unit grid. -/
def rawGridOuterBox (N:ℕ):Set RawCoordinatePair:=
 {x|0 ≤ x.1 ∧ x.1 ≤ (N:ℝ) ∧ 0 ≤ x.2 ∧ x.2 ≤ (N:ℝ)}

theorem actual_raw_grid_outer_box_is_convex (N:ℕ):Convex ℝ (rawGridOuterBox N):=by
 let P:RawCoordinatePair→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ ℝ
 let Q:RawCoordinatePair→L[ℝ]ℝ:=ContinuousLinearMap.snd ℝ ℝ ℝ
 have eq:rawGridOuterBox N=P ⁻¹' Icc 0 (N:ℝ)∩Q ⁻¹' Icc 0 (N:ℝ):=by
   ext x;simp [rawGridOuterBox,P,Q,and_assoc]
 rw [eq]
 exact ((convex_Icc _ _).linear_preimage P.toLinearMap).inter ((convex_Icc _ _).linear_preimage Q.toLinearMap)

theorem every_actual_raw_grid_vertex_lies_in_the_literal_outer_grid_box {N:ℕ}(v:RawGridVertex N):
 rawGridVertexPoint v ∈ rawGridOuterBox N:=by
 change 0 ≤ (v.1.val:ℝ) ∧ (v.1.val:ℝ) ≤ N ∧ 0 ≤ (v.2.val:ℝ) ∧ (v.2.val:ℝ) ≤ N
 exact ⟨by positivity,by exact_mod_cast (show v.1.val ≤ N by omega),by positivity,by exact_mod_cast (show v.2.val ≤ N by omega)⟩

theorem every_actual_grid_closed_edge_lies_in_the_outer_grid_box_and_has_diameter_at_most_one
 {N:ℕ}(e:RawGridEdge N):
 let p:=rawGridVertexPoint (rawGridEdgeStart e)
 let q:=rawGridVertexPoint (rawGridEdgeFinish e)
 segment ℝ p q ⊆ rawGridOuterBox N ∧ ∀x ∈ segment ℝ p q,∀y ∈ segment ℝ p q,dist x y ≤ 1:=by
 dsimp only
 let p:=rawGridVertexPoint (rawGridEdgeStart e)
 let q:=rawGridVertexPoint (rawGridEdgeFinish e)
 have diam:dist p q ≤ 1:=by
   rcases e with u|u|u
   · change dist ((u.1.val:ℝ),(u.2.val:ℝ)) ((u.1.val+1:ℕ),(u.2.val:ℝ)) ≤ 1
     rw [dist_eq_norm,Prod.norm_def]
     simp [Real.norm_eq_abs]
   · change dist ((u.1.val:ℝ),(u.2.val:ℝ)) ((u.1.val:ℝ),(u.2.val+1:ℕ)) ≤ 1
     rw [dist_eq_norm,Prod.norm_def]
     simp [Real.norm_eq_abs]
   · change dist (((u.1.val+1:ℕ):ℝ),(u.2.val:ℝ)) ((u.1.val:ℝ),((u.2.val+1:ℕ):ℝ)) ≤ 1
     rw [dist_eq_norm,Prod.norm_def]
     simp [Real.norm_eq_abs]
 refine ⟨(actual_raw_grid_outer_box_is_convex N).segment_subset (every_actual_raw_grid_vertex_lies_in_the_literal_outer_grid_box _) (every_actual_raw_grid_vertex_lies_in_the_literal_outer_grid_box _),?_⟩
 intro x xm y ym
 rw [segment_eq_image_lineMap] at xm ym
 obtain ⟨s,sm,rfl⟩:=xm
 obtain ⟨t,tm,rfl⟩:=ym
 rw [dist_eq_norm,AffineMap.lineMap_apply_module',AffineMap.lineMap_apply_module']
 have eq:s • (q-p)+p-(t • (q-p)+p)=(s-t) • (q-p):=by rw [sub_smul];abel
 rw [eq,norm_smul,Real.norm_eq_abs]
 have ab:|s-t| ≤ 1:=abs_le.mpr ⟨by linarith [sm.1,tm.2],by linarith [tm.1,sm.2]⟩
 have dn:‖q-p‖ ≤ 1:=by rw [←dist_eq_norm,dist_comm];exact diam
 exact (mul_le_mul ab dn (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem every_actual_grid_face_has_diameter_at_most_one_and_is_contained_in_the_outer_grid_box
 {N:ℕ}(f:RawGridFace N):
 rawGridFaceRegion f ⊆ rawGridOuterBox N ∧ 
 ∀x ∈ rawGridFaceRegion f,∀y ∈ rawGridFaceRegion f,dist x y ≤ 1:=by
 have i:(f.1.1.val:ℝ)+1 ≤ N:=by exact_mod_cast (show f.1.1.val+1 ≤ N by omega)
 have j:(f.1.2.val:ℝ)+1 ≤ N:=by exact_mod_cast (show f.1.2.val+1 ≤ N by omega)
 refine ⟨?_,?_⟩
 · intro x xm
   exact ⟨(by positivity : 0 ≤ (f.1.1.val:ℝ)).trans xm.1,xm.2.1.trans i,
     (by positivity : 0 ≤ (f.1.2.val:ℝ)).trans xm.2.2.1,xm.2.2.2.1.trans j⟩
 · intro x xm y ym
   rw [dist_eq_norm,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
   exact ⟨⟨by change -1 ≤ x.1-y.1;linarith [xm.1,ym.2.1],
       by change x.1-y.1 ≤ 1;linarith [xm.2.1,ym.1]⟩,
     ⟨by change -1 ≤ x.2-y.2;linarith [xm.2.2.1,ym.2.2.2.1],
       by change x.2-y.2 ≤ 1;linarith [xm.2.2.2.1,ym.2.2.1]⟩⟩

/-- Arbitrary continuous injective old plane drawing, restricted
to the actual finite raw material grid. Simultaneous genuine edge
polygonalization plus exact whole labelled edge readings give a
faithful finite-affine approximation on the entire old graph, with
exact original vertex marks and every individual target edge's
exact geometric image. The uniform bound is polygonal deviation
plus the genuine old oscillation on one material unit edge. -/
theorem every_faithful_continuous_plane_drawing_has_a_whole_original_finite_grid_faithful_finite_affine_polygonal_approximation_with_exact_vertex_labels_and_quantitative_unit_edge_oscillation
 (N:ℕ)(np:0 < N)(h:C(RawCoordinatePair,RawCoordinatePair))(hi:Function.Injective h)
 (δ ε:ℝ)(ep:0 < ε)
 (osc:∀x ∈ rawGridOuterBox N,∀y ∈ rawGridOuterBox N,dist x y ≤ 1 → dist (h x) (h y) ≤ δ):
 ∃n:RawGridEdge N → ℕ,∃w:∀e,Fin (n e+1) → RawCoordinatePair,
 let Q (e:RawGridEdge N):Set RawCoordinatePair:=segment ℝ (rawGridVertexPoint (rawGridEdgeStart e)) (rawGridVertexPoint (rawGridEdgeFinish e))
 let T (e:RawGridEdge N):Set RawCoordinatePair:=⋃k:Fin (n e),segment ℝ (w e k.castSucc) (w e k.succ)
 ∃F:C(rawGridFullNetwork N,RawCoordinatePair),Function.Injective F ∧ HasFiniteAffineReadings (rawGridFullNetwork N) F ∧ 
 (∀e,∀x:rawGridFullNetwork N,x.val ∈ Q e → F x ∈ T e) ∧ 
 (∀e,∀z ∈ T e,∃x:rawGridFullNetwork N,x.val ∈ Q e ∧ F x=z) ∧ 
 (∀v:RawGridVertex N,∀z:rawGridFullNetwork N,z.val=rawGridVertexPoint v → F z=h (rawGridVertexPoint v)) ∧ 
 ∀x:rawGridFullNetwork N,dist (F x) (h x.val) ≤ ε+δ:=by
 classical
 obtain ⟨pi,ne,mark,faith,vertex,dis⟩:=the_actual_finite_unit_raw_grid_has_faithful_original_vertex_and_edge_marks_and_pairwise_disjoint_open_edges N
 let p:=@rawGridVertexPoint N
 let q:RawGridVertex N → RawCoordinatePair:=h ∘ p
 let a:=@rawGridEdgeStart N
 let b:=@rawGridEdgeFinish N
 let g (e:RawGridEdge N):C(ℝ,RawCoordinatePair):=h.comp (rawGridEdgeDrawing e)
 have gmark(e:RawGridEdge N):g e 0=q (a e) ∧ g e 1=q (b e):=⟨congrArg h (mark e).1,congrArg h (mark e).2⟩
 have gfaith(e:RawGridEdge N):InjOn (g e) (Icc (0:ℝ) 1):=(hi.comp (faith e)).injOn
 have gvertex(e:RawGridEdge N)(v:RawGridVertex N)(t:ℝ)(tm:t ∈ Icc (0:ℝ) 1)(eq:g e t=q v):
    (t=0 ∧ a e=v) ∨ (t=1 ∧ b e=v):=vertex e v t tm (hi eq)
 have gdis(e d:RawGridEdge N)(ne:e ≠ d)(s t:ℝ)(sm:s ∈ Ioo (0:ℝ) 1)(tm:t ∈ Ioo (0:ℝ) 1):
    g e s ≠ g d t:=fun eq=>dis e d ne s t sm tm (hi eq)
 obtain ⟨n,np',w,marks,_,crossW,crossT,_,near⟩:=
   every_finite_embedded_marked_arc_graph_in_a_finite_polyhedral_normed_space_has_arbitrarily_close_exact_simple_polygonal_edge_realizations_with_all_original_vertex_and_edge_incidences
     stockRawPairSignedNormReading
     actual_raw_coordinate_pair_max_norm_is_exactly_realized_by_the_finite_signed_linear_norm_shelf.1
     actual_raw_coordinate_pair_max_norm_is_exactly_realized_by_the_finite_signed_linear_norm_shelf.2
     q (hi.comp pi) a b ne g (fun e=>(gmark e).1) (fun e=>(gmark e).2) gfaith gvertex gdis ε ep
 let Q (e:RawGridEdge N):Set RawCoordinatePair:=segment ℝ (p (a e)) (p (b e))
 let T (e:RawGridEdge N):Set RawCoordinatePair:=⋃k:Fin (n e),segment ℝ (w e k.castSucc) (w e k.succ)
 let K:Set RawCoordinatePair:=⋃e:RawGridEdge N,Q e
 let M:=rawGridFullNetwork N
 have mk:M=K:=every_actual_positive_side_finite_grid_network_is_the_union_of_its_true_original_material_edges N np
 let old:C(K,RawCoordinatePair):=⟨fun x=>h x.val,h.continuous.comp continuous_subtype_val⟩
 have crossQ(e d:RawGridEdge N)(ed:e ≠ d):Q e∩Q d ⊆ ({p (a e),p (b e)}:Set RawCoordinatePair)∩{p (a d),p (b d)}:=by
   have r:=every_exact_marked_arc_graph_with_disjoint_open_edges_has_its_closed_edge_intersections_only_at_common_original_vertex_labels
      p a b rawGridEdgeDrawing mark vertex dis e d ed
   rw [every_actual_finite_grid_closed_edge_image_is_its_exact_original_material_segment,every_actual_finite_grid_closed_edge_image_is_its_exact_original_material_segment] at r
   exact r
 have wholeNear(e:RawGridEdge N)(x:K)(xm:x.val ∈ Q e)(z:RawCoordinatePair)(zm:z ∈ T e):dist z (old x) ≤ ε+δ:=by
   obtain ⟨t,tm,zt⟩:=near e z zm
   let y:=rawGridEdgeDrawing e t
   have ym:y ∈ Q e:=(every_actual_finite_grid_closed_edge_image_is_its_exact_original_material_segment e).le ⟨t,tm,rfl⟩
   have cell:=every_actual_grid_closed_edge_lies_in_the_outer_grid_box_and_has_diameter_at_most_one e
   have bnd:dist (h y) (old x) ≤ δ:=osc y (cell.1 ym) x.val (cell.1 xm) (cell.2 y ym x.val xm)
   exact (dist_triangle z (h y) (old x)).trans (by change dist z (g e t)+dist (h y) (old x) ≤ ε+δ;linarith)
 obtain ⟨F,fi,ff,fIn,fOut,fStart,fEnd,fNear⟩:=
   every_exact_finite_embedded_original_straight_material_graph_and_target_simple_polygonal_graph_with_the_same_marked_vertex_incidences_have_one_faithful_finite_affine_whole_original_graph_label_realization
     p pi q (hi.comp pi) a b ne crossQ n np' w marks crossW (fun e d ed=>(crossT e d ed).le) old (ε+δ) wholeNear
 let j:M → K:=fun x=>⟨x.val,mk.le x.property⟩
 let G:C(M,RawCoordinatePair):=⟨F ∘ j,F.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
 have gf:HasFiniteAffineReadings M G:=by
   obtain ⟨m,U,A,uc,ucl,uon⟩:=ff
   exact ⟨m,U,A,mk.trans uc,ucl,fun i x xm=>uon i (j x) xm⟩
 refine ⟨n,w,G,fi.comp (fun x y eq=>Subtype.ext (congrArg (fun z:K=>z.val) eq)),gf,?_,?_,?_,?_⟩
 · intro e x xm
   exact fIn e (j x) xm
 · intro e z zm
   obtain ⟨x,xm,xe⟩:=fOut e z zm
   exact ⟨⟨x.val,mk.symm.le x.property⟩,xm,xe⟩
 · intro v z zv
   obtain ⟨e,he|he⟩:=every_original_vertex_of_a_finite_grid_with_positive_side_lies_on_an_actual_grid_edge np v
   · change F (j z)=q v
     rw [he]
     exact fStart e (j z) (by exact zv.trans (congrArg rawGridVertexPoint he))
   · change F (j z)=q v
     rw [he]
     exact fEnd e (j z) (by exact zv.trans (congrArg rawGridVertexPoint he))
 · intro x;exact fNear (j x)
end
end GenuineControlledDiskTaming



end

/- Source component Dec30ActualSimplePolygonEarFoundationsJoinedV3RetryQueue1; verified SHA256 37cf9c64e5c304e45724b7da9c7730fa56238e2b2116cc1288d2f52090d53575. -/
section
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- At every true open point of one edge of an affine-basis triangle,
moving by an arbitrarily short positive affine fraction toward any
point of strictly positive opposite barycentric altitude enters the
actual ambient interior of the triangle. -/
theorem every_short_positive_move_from_a_true_open_triangle_base_toward_positive_opposite_altitude_enters_its_actual_interior
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (A:AffineBasis (Fin 3) ℝ E){z y:E}
 (base:z∈openSegment ℝ (A 0) (A 2))(high:0<A.coord 1 y):
 ∃η:ℝ,0<η ∧ ∀t:ℝ,0<t→ t<η→
  AffineMap.lineMap (k:=ℝ) z y t∈interior (convexHull ℝ (range A)):=by
 letI:FiniteDimensional ℝ E:=A.finiteDimensional
 have z0:0<A.coord 0 z:=by
   rw [openSegment_eq_image_lineMap] at base
   obtain ⟨s,sm,e⟩:=base
   rw [←e,(A.coord 0).apply_lineMap,AffineBasis.coord_apply_eq,A.coord_apply_ne (by decide : (0:Fin 3)≠2),AffineMap.lineMap_apply_module]
   simp only [smul_eq_mul,mul_zero,add_zero,one_mul]
   linarith [sm.2]
 have z2:0<A.coord 2 z:=by
   rw [openSegment_eq_image_lineMap] at base
   obtain ⟨s,sm,e⟩:=base
   rw [←e,(A.coord 2).apply_lineMap,AffineBasis.coord_apply_eq,A.coord_apply_ne (by decide : (2:Fin 3)≠0),AffineMap.lineMap_apply_module]
   simp [sm.1]
 have z1:A.coord 1 z=0:=by
   rw [openSegment_eq_image_lineMap] at base
   obtain ⟨s,sm,e⟩:=base
   rw [←e,(A.coord 1).apply_lineMap,A.coord_apply_ne (by decide : (1:Fin 3)≠0),A.coord_apply_ne (by decide : (1:Fin 3)≠2),AffineMap.lineMap_same_apply]
 let L:ℝ→ᵃ[ℝ]E:=AffineMap.lineMap z y
 have c0:Continuous (fun t:ℝ=>A.coord 0 (L t)):=(A.coord 0).continuous_of_finiteDimensional.comp L.continuous_of_finiteDimensional
 have c2:Continuous (fun t:ℝ=>A.coord 2 (L t)):=(A.coord 2).continuous_of_finiteDimensional.comp L.continuous_of_finiteDimensional
 let U:Set ℝ:={t|0<A.coord 0 (L t)∧0<A.coord 2 (L t)}
 have op:IsOpen U:=by
   show IsOpen ({t:ℝ|0<A.coord 0 (L t)}∩{t|0<A.coord 2 (L t)})
   exact (isOpen_lt continuous_const c0).inter (isOpen_lt continuous_const c2)
 have zero:(0:ℝ)∈U:=by
   change 0<A.coord 0 (L 0)∧0<A.coord 2 (L 0)
   rw [show L 0=z by simp [L]];exact ⟨z0,z2⟩
 obtain ⟨r,rp,sub⟩:=Metric.isOpen_iff.mp op 0 zero
 refine ⟨r,rp,?_⟩
 intro t tp tr
 have tm:t∈ball (0:ℝ) r:=mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_pos tp];exact tr)
 have ht:=sub tm
 rw [A.interior_convexHull]
 intro i
 fin_cases i
 · exact ht.1
 · change 0<A.coord 1 (L t)
   rw [show L t=AffineMap.lineMap (k:=ℝ) z y t by rfl,(A.coord 1).apply_lineMap,z1,AffineMap.lineMap_apply_module]
   simp only [smul_eq_mul,mul_zero,zero_add]
   exact mul_pos tp high
 · exact ht.2

theorem an_original_edge_leaving_an_open_ear_base_toward_positive_altitude_meets_its_actual_interior_new_direct_generic_proof
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (A:AffineBasis (Fin 3) ℝ E){z y:E}
 (base:z∈openSegment ℝ (A 0) (A 2))(high:0<A.coord 1 y):
 ∃w∈segment ℝ z y,w∈interior (convexHull ℝ (range A)):=by
 obtain ⟨r,rp,act⟩:=every_short_positive_move_from_a_true_open_triangle_base_toward_positive_opposite_altitude_enters_its_actual_interior A base high
 let t:=min (r/2) (1/2)
 have tp:0<t:=lt_min (by positivity) (by norm_num)
 have tr:t<r:=(min_le_left _ _).trans_lt (by linarith)
 have tm:t∈Icc (0:ℝ) 1:=⟨tp.le,(min_le_right _ _).trans (by norm_num)⟩
 refine ⟨AffineMap.lineMap (k:=ℝ) z y t,?_,act t tp tr⟩
 rw [segment_eq_image_lineMap];exact ⟨t,tm,rfl⟩
end
end GenuineControlledDiskTaming
end

section
open Set Filter Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- On any closed physical region, the maximal affine reading
along an occupied part of a true closed geometric segment is
already witnessed by a true inside original endpoint or a point
of the region's actual ambient frontier. No convexity, bounded
region hypothesis or nonempty ambient interior is needed. -/
theorem every_affine_reading_of_an_actual_segment_point_inside_a_closed_region_is_bounded_by_an_original_inside_endpoint_or_an_actual_frontier_contact
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (D:Set E)(dc:IsClosed D)(A:E→ᵃ[ℝ]ℝ)(u v x:E)
 (on:x∈segment ℝ u v)(xd:x∈D):
 (∃y,(y=u∨y=v)∧y∈D∧A x≤A y)∨
 ∃z,z∈segment ℝ u v∧z∈frontier D∧A x≤A z:=by
 classical
 let L:ℝ→ᵃ[ℝ]E:=AffineMap.lineMap u v
 have ct:Continuous L:=by
   change Continuous (fun t:ℝ=>t • (v-u)+u);fun_prop
 rw [segment_eq_image_lineMap] at on
 obtain ⟨t,tm,te⟩:=on
 let K:Set ℝ:=Icc 0 1∩L ⁻¹' D
 have kt:t∈K:=⟨tm,by change L t∈D;rw [te];exact xd⟩
 have kc:IsCompact K:=isCompact_Icc.inter_right (dc.preimage ct)
 obtain ⟨p,pm,plo⟩:=kc.exists_isMinOn ⟨t,kt⟩ (continuous_id.continuousOn : ContinuousOn (id:ℝ→ℝ) K)
 obtain ⟨q,qm,qhi⟩:=kc.exists_isMaxOn ⟨t,kt⟩ (continuous_id.continuousOn : ContinuousOn (id:ℝ→ℝ) K)
 have pmin:∀s∈K,p≤ s:=by simpa [IsMinOn,IsMinFilter] using plo
 have qmax:∀s∈K,s≤ q:=by simpa [IsMaxOn,IsMaxFilter] using qhi
 let U:Set ℝ:=L ⁻¹' (interior D)
 have Uo:IsOpen U:=by change IsOpen (L ⁻¹' interior D); exact isOpen_interior.preimage ct
 have low:p=0∨L p∈frontier D:=by
   by_cases e:p=0
   · exact Or.inl e
   right
   refine ⟨subset_closure pm.2,?_⟩
   intro hp
   obtain ⟨r,rp,sub⟩:=Metric.isOpen_iff.mp Uo p (show p∈U from hp)
   let c:=min (r/2) (p/2)
   have pp:0<p:=lt_of_le_of_ne pm.1.1 (fun h=>e h.symm)
   have cp:0<c:=lt_min (by positivity) (by positivity)
   have cr:c<r:=(min_le_left _ _).trans_lt (by linarith)
   have cl:c≤p/2:=min_le_right _ _
   have b:p-c∈ball p r:=by
     rw [mem_ball,Real.dist_eq,show p-c-p= -c by ring,abs_neg,abs_of_pos cp]
     exact cr
   have h:(p-c)∈K:=⟨⟨by linarith,by linarith [pm.1.2]⟩,by change L (p-c)∈D; exact interior_subset (show L (p-c)∈interior D from sub b)⟩
   exact (not_lt_of_ge (pmin _ h)) (by linarith)
 have high:q=1∨L q∈frontier D:=by
   by_cases e:q=1
   · exact Or.inl e
   right
   refine ⟨subset_closure qm.2,?_⟩
   intro hq
   obtain ⟨r,rp,sub⟩:=Metric.isOpen_iff.mp Uo q (show q∈U from hq)
   let c:=min (r/2) ((1-q)/2)
   have qp:0<1-q:=sub_pos.mpr (lt_of_le_of_ne qm.1.2 e)
   have cp:0<c:=lt_min (by positivity) (by positivity)
   have cr:c<r:=(min_le_left _ _).trans_lt (by linarith)
   have cl:c≤(1-q)/2:=min_le_right _ _
   have b:q+c∈ball q r:=by
     rw [mem_ball,Real.dist_eq,show q+c-q=c by ring,abs_of_pos cp]
     exact cr
   have h:(q+c)∈K:=⟨⟨by linarith [qm.1.1],by linarith⟩,by change L (q+c)∈D; exact interior_subset (show L (q+c)∈interior D from sub b)⟩
   exact (not_lt_of_ge (qmax _ h)) (by linarith)
 have value(s:ℝ):A (L s)=s*(A v-A u)+A u:=by
   change A (AffineMap.lineMap (k:=ℝ) u v s)=_
   rw [A.apply_lineMap,AffineMap.lineMap_apply_module']
   rfl
 have onSeg(s:ℝ)(sm:s∈K):L s∈segment ℝ u v:=by
   rw [segment_eq_image_lineMap];exact ⟨s,sm.1,rfl⟩
 have atT:L t=x:=te
 by_cases slope:A u≤A v
 · have bound:A x≤A (L q):=by
     rw [←atT,value,value]
     linarith [mul_le_mul_of_nonneg_right (qmax t kt) (sub_nonneg.mpr slope)]
   rcases high with e|e
   · subst q
     have e':L 1=v:=by simp [L]
     exact Or.inl ⟨v,Or.inr rfl,e' ▸ qm.2,e' ▸ bound⟩
   · exact Or.inr ⟨L q,onSeg q qm,e,bound⟩
 · have bound:A x≤A (L p):=by
     rw [←atT,value,value]
     linarith [mul_le_mul_of_nonpos_right (pmin t kt) (sub_nonpos.mpr (le_of_not_ge slope))]
   rcases low with e|e
   · subst p
     have e':L 0=u:=by simp [L]
     exact Or.inl ⟨u,Or.inl rfl,e' ▸ pm.2,e' ▸ bound⟩
   · exact Or.inr ⟨L p,onSeg p pm,e,bound⟩

/-- If every real edge endpoint that lies inside a closed region
has affine height no larger than a specified marked point, and
every actual region-frontier contact of that edge obeys the same
bound, the true open rising chord from the apex to that marked
point misses the entire edge. No sample-only crossing criterion. -/
theorem an_actual_highest_inside_polygon_vertex_is_visible_from_the_stock_ear_apex_without_crossing_any_other_edge_new_generic_closed_region_proof
 {E J:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (D:Set E)(dc:IsClosed D)(cv:Convex ℝ D)(A:E→ᵃ[ℝ]ℝ)
 (a b:E)(am:a∈D)(bm:b∈D)(rise:A b<A a)(u v:J→E)
 (inside:∀j y,y=u j∨y=v j→y∈D→A y≤A b)
 (outer:∀j z,z∈segment ℝ (u j) (v j)→z∈frontier D→A z≤A b):
 ∀j,Disjoint (openSegment ℝ a b) (segment ℝ (u j) (v j)):=by
 intro j
 apply disjoint_left.mpr
 intro x xc xe
 have xd:=cv.segment_subset am bm (openSegment_subset_segment ℝ a b xc)
 rw [openSegment_eq_image_lineMap] at xc
 obtain ⟨t,tm,eq⟩:=xc
 have gx:A b<A x:=by
   rw [←eq,A.apply_lineMap,AffineMap.lineMap_apply_module']
   change A b<t*(A b-A a)+A a
   nlinarith only [mul_pos (sub_pos.mpr tm.2) (sub_pos.mpr rise)]
 rcases every_affine_reading_of_an_actual_segment_point_inside_a_closed_region_is_bounded_by_an_original_inside_endpoint_or_an_actual_frontier_contact D dc A (u j) (v j) x xe xd with h|h
 · obtain ⟨y,ye,yd,hy⟩:=h
   exact gx.not_ge (hy.trans (inside j y ye yd))
 · obtain ⟨z,ze,zf,hz⟩:=h
   exact gx.not_ge (hz.trans (outer j z ze zf))
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- All points of an actual affine-basis triangle frontier lie
on one of its three named closed geometric edges. The statement
is independent of the ambient Euclidean coordinate convention,
and includes each true marked vertex and all edge points. -/
theorem every_real_affine_basis_triangle_has_actual_frontier_exactly_the_union_of_its_three_closed_named_edges
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (A:AffineBasis (Fin 3) ℝ E):
 frontier (convexHull ℝ (range A))=
 (segment ℝ (A 0) (A 1)∪segment ℝ (A 1) (A 2))∪segment ℝ (A 0) (A 2):=by
 classical
 have kc:IsClosed (convexHull ℝ (range A)):=(finite_range A).isClosed_convexHull ℝ
 rw [frontier,kc.closure_eq,A.interior_convexHull]
 ext z
 constructor
 · rintro ⟨zm,zi⟩
   have non:∀i,0≤A.coord i z:=by rwa [A.convexHull_eq_nonneg_coord] at zm
   have ex:∃i,A.coord i z=0:=by
     by_contra no
     apply zi
     intro i;exact lt_of_le_of_ne (non i) (fun e=>no ⟨i,e.symm⟩)
   obtain ⟨i,e⟩:=ex
   have sum:=A.sum_coord_apply_eq_one z
   have reconstruct:=A.linear_combination_coord_eq_self z
   rw [Fin.sum_univ_three] at sum reconstruct
   fin_cases i
   · change A.coord 0 z=0 at e
     have t:A.coord 2 z∈Icc (0:ℝ) 1:=⟨non 2,by linarith [non 1]⟩
     left;right
     rw [segment_eq_image_lineMap]
     refine ⟨A.coord 2 z,t,?_⟩
     rw [AffineMap.lineMap_apply_module,show 1-A.coord 2 z=A.coord 1 z by linarith]
     simpa only [e,zero_smul,zero_add] using reconstruct
   · change A.coord 1 z=0 at e
     have t:A.coord 2 z∈Icc (0:ℝ) 1:=⟨non 2,by linarith [non 0]⟩
     right
     rw [segment_eq_image_lineMap]
     refine ⟨A.coord 2 z,t,?_⟩
     rw [AffineMap.lineMap_apply_module,show 1-A.coord 2 z=A.coord 0 z by linarith]
     simpa only [e,zero_smul,add_zero] using reconstruct
   · change A.coord 2 z=0 at e
     have t:A.coord 1 z∈Icc (0:ℝ) 1:=⟨non 1,by linarith [non 0]⟩
     left;left
     rw [segment_eq_image_lineMap]
     refine ⟨A.coord 1 z,t,?_⟩
     rw [AffineMap.lineMap_apply_module,show 1-A.coord 1 z=A.coord 0 z by linarith]
     simpa only [e,zero_smul,add_zero] using reconstruct
 · intro h
   have inHull(i j:Fin 3)(hz:z∈segment ℝ (A i) (A j)):z∈convexHull ℝ (range A):=
     (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_range_self i)) (subset_convexHull ℝ _ (mem_range_self j)) hz
   have opp(i j k:Fin 3)(ij:i≠j)(ik:i≠k)(hz:z∈segment ℝ (A j) (A k)):A.coord i z=0:=by
     have cv:Convex ℝ ((A.coord i) ⁻¹' ({0}:Set ℝ)):=(convex_singleton (𝕜:=ℝ) (0:ℝ)).affine_preimage _
     exact cv.segment_subset (A.coord_apply_ne ij) (A.coord_apply_ne ik) hz
   rcases h with (h|h)|h
   · refine ⟨inHull 0 1 h,?_⟩
     intro zi;exact (zi 2).ne' (opp 2 0 1 (by decide) (by decide) h)
   · refine ⟨inHull 1 2 h,?_⟩
     intro zi;exact (zi 0).ne' (opp 0 1 2 (by decide) (by decide) h)
   · refine ⟨inHull 0 2 h,?_⟩
     intro zi;exact (zi 1).ne' (opp 1 0 2 (by decide) (by decide) h)
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Adding an arbitrary named point of a true closed straight
segment, including either endpoint, preserves exactly the entire
original segment as the union of the two consecutive segments.
This is the actual affine image of the corresponding decomposition
of a real closed interval. -/
theorem every_named_collinear_point_between_two_original_segment_endpoints_splits_their_exact_entire_material_chord_without_any_geometric_change
 {E:Type*}[AddCommGroup E][Module ℝ E]
 (a b c:E)(h:b∈segment ℝ a c):
 segment ℝ a c=segment ℝ a b∪segment ℝ b c:=by
 rw [segment_eq_image_lineMap] at h
 obtain ⟨s,sm,e⟩:=h
 let L:ℝ→ᵃ[ℝ]E:=AffineMap.lineMap a c
 have ab:L '' Icc (0:ℝ) s=segment ℝ a b:=by
   rw [←segment_eq_Icc sm.1,image_segment ℝ]
   rw [show L 0=a by simp [L],show L s=b from e]
 have bc:L '' Icc s 1=segment ℝ b c:=by
   rw [←segment_eq_Icc sm.2,image_segment ℝ]
   rw [show L s=b from e,show L 1=c by simp [L]]
 have cover:Icc (0:ℝ) 1=Icc 0 s∪Icc s 1:=by
   ext t;constructor
   · intro tm
     by_cases h:t≤ s
     · exact Or.inl ⟨tm.1,h⟩
     · exact Or.inr ⟨le_of_not_ge h,tm.2⟩
   · rintro (tm|tm)
     · exact ⟨tm.1,tm.2.trans sm.2⟩
     · exact ⟨sm.1.trans tm.1,tm.2⟩
 calc
   segment ℝ a c=L '' Icc 0 1:=segment_eq_image_lineMap ℝ a c
   _=L '' (Icc 0 s∪Icc s 1):=congrArg (fun U:Set ℝ=>L '' U) cover
   _=(L '' Icc 0 s)∪(L '' Icc s 1):=image_union _ _ _
   _=segment ℝ a b∪segment ℝ b c:=by rw [ab,bc]
end
end GenuineControlledDiskTaming
end

end

/- Source component Dec30ActualSimplePolygonGeometricInductionJoinedPage0V1; verified SHA256 85f74bb4d5e12561eaaec0e7ddb5e0c4a42d267479a169b36660d6c9ef4627c2. -/
section
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
def simpleChartDrawing (n:ℕ)(x:ℕ→Plane):Prop:=
  3≤n ∧ x 0=x n ∧
  (∀i j:ℕ,i < j → j < n → x i≠x j) ∧
  (∀i j:ℕ,i+2≤j → j+2≤n+i → j < n →
    Disjoint (segment ℝ (x i) (x (i+1))) (segment ℝ (x j) (x (j+1)))) ∧
  (∀i:ℕ,i+2≤n → ∀z∈segment ℝ (x i) (x (i+1)),z∈segment ℝ (x (i+1)) (x (i+2)) → z=x (i+1)) ∧
  (∀z∈segment ℝ (x (n-1)) (x n),z∈segment ℝ (x 0) (x 1) → z=x n)
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
def stockPolygonTrace (n:ℕ)(x:ℕ→Plane):Set Plane:={z|∃k:ℕ,k<n ∧ z∈segment ℝ (x k) (x (k+1))}
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
open GenuineControlledDiskTaming
theorem physical_triangle_frontier_is_exactly_its_three_closed_stock_edges
 (A:AffineBasis (Fin 3) ℝ Plane):
 frontier (convexHull ℝ (range A))=(segment ℝ (A 0) (A 1)∪segment ℝ (A 1) (A 2))∪segment ℝ (A 0) (A 2):=
 every_real_affine_basis_triangle_has_actual_frontier_exactly_the_union_of_its_three_closed_named_edges A

theorem an_original_edge_leaving_an_open_ear_base_toward_positive_altitude_meets_its_actual_interior
 (A:AffineBasis (Fin 3) ℝ Plane){z y:Plane}(base:z∈openSegment ℝ (A 0) (A 2))(high:0<A.coord 1 y):
 ∃w∈segment ℝ z y,w∈interior (convexHull ℝ (range A)):=
 an_original_edge_leaving_an_open_ear_base_toward_positive_altitude_meets_its_actual_interior_new_direct_generic_proof A base high

theorem no_original_stock_edge_can_cross_the_strict_top_cap_without_a_high_inside_endpoint_or_a_high_boundary_contact
 (D:Set Plane)(_cv:Convex ℝ D)(_db:Bornology.IsBounded D)(dc:IsClosed D)(_c:Plane)(_ci:_c∈interior D)
 (A:Plane→ᵃ[ℝ]ℝ)(u v x:Plane)(on:x∈segment ℝ u v)(xd:x∈D):
 (∃y,(y=u∨y=v)∧y∈D∧A x≤A y)∨∃z,z∈segment ℝ u v∧z∈frontier D∧A x≤A z:=
 every_affine_reading_of_an_actual_segment_point_inside_a_closed_region_is_bounded_by_an_original_inside_endpoint_or_an_actual_frontier_contact D dc A u v x on xd

theorem an_actual_highest_inside_polygon_vertex_is_visible_from_the_stock_ear_apex_without_crossing_any_other_edge
 {J:Type*}(D:Set Plane)(cv:Convex ℝ D)(_db:Bornology.IsBounded D)(dc:IsClosed D)(_c:Plane)(_ci:_c∈interior D)
 (A:Plane→ᵃ[ℝ]ℝ)(a b:Plane)(am:a∈D)(bm:b∈D)(rise:A b<A a)(u v:J→Plane)
 (inside:∀j y,y=u j∨y=v j→y∈D→A y≤A b)(outer:∀j z,z∈segment ℝ (u j) (v j)→z∈frontier D→A z≤A b):
 ∀j,Disjoint (openSegment ℝ a b) (segment ℝ (u j) (v j)):=
 an_actual_highest_inside_polygon_vertex_is_visible_from_the_stock_ear_apex_without_crossing_any_other_edge_new_generic_closed_region_proof D dc cv A a b am bm rise u v inside outer

theorem insertion_of_any_collinear_original_mark_between_its_neighbors_preserves_the_exact_whole_chord
 (a b c:Plane)(h:b∈segment ℝ a c):
 segment ℝ a c=segment ℝ a b∪segment ℝ b c:=
 every_named_collinear_point_between_two_original_segment_endpoints_splits_their_exact_entire_material_chord_without_any_geometric_change a b c h
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section

/-- Barycentric reconstruction holds along the whole (unbounded) supporting line, not merely
on the segment between its two marked vertices. -/
theorem every_point_at_zero_physical_triangle_altitude_has_its_exact_original_line_parameter
    (A:AffineBasis (Fin 3) ℝ Plane){x:Plane}(zero:A.coord 1 x=0):
    AffineMap.lineMap (A 0) (A 2) (A.coord 2 x)=x:=by
  have total:=A.sum_coord_apply_eq_one x
  have place:=A.linear_combination_coord_eq_self x
  simp only [Fin.sum_univ_three,zero,zero_smul,add_zero,zero_add] at total place
  rw [AffineMap.lineMap_apply_module,show 1-A.coord 2 x=A.coord 0 x by linarith]
  exact place

/-- Genuine noncrossing polygon edges can never touch an open ear base without entering the
triangle, having a true endpoint in the open base, or covering the *entire* old base. This last
possibility is ruled out by the two actual corner marks of any simple cycle of length ≥4. -/
theorem any_original_edge_touching_the_open_underside_of_an_empty_true_ear_must_cover_both_its_marks
    (A:AffineBasis (Fin 3) ℝ Plane){u v z:Plane}(base:z∈openSegment ℝ (A 0) (A 2))
    (cross:z∈segment ℝ u v)
    (ends:∀y,y=u ∨ y=v → y∉openSegment ℝ (A 0) (A 2))
    (clear:Disjoint (interior (convexHull ℝ (range A))) (segment ℝ u v)):
    A 0∈segment ℝ u v ∧ A 2∈segment ℝ u v:=by
  let L:=AffineMap.lineMap (k:=ℝ) (A 0) (A 2)
  have hc(i:Fin 3):A.coord i z=0 ∨ i≠1:=by
    by_cases h:i=1
    · subst i;left
      have cv:Convex ℝ ((A.coord 1) ⁻¹' ({0}:Set ℝ)):=(convex_singleton (𝕜:=ℝ) (0:ℝ)).affine_preimage _
      exact cv.segment_subset (A.coord_apply_ne (by decide):A.coord 1 (A 0)=0) (A.coord_apply_ne (by decide):A.coord 1 (A 2)=0) (openSegment_subset_segment _ _ _ base)
    · exact Or.inr h
  have zb:A.coord 1 z=0:=(hc 1).resolve_right (fun k=>k rfl)
  have high(y:Plane)(own:y=u ∨ y=v):A.coord 1 y≤0:=by
    by_contra! h
    obtain ⟨w,zw,iw⟩:=an_original_edge_leaving_an_open_ear_base_toward_positive_altitude_meets_its_actual_interior A base h
    have ys:y∈segment ℝ u v:=by rcases own with rfl|rfl;exact left_mem_segment ℝ _ _;exact right_mem_segment ℝ _ _
    exact disjoint_left.mp clear iw ((convex_segment (𝕜:=ℝ) u v).segment_subset cross ys zw)
  have iu:z∈openSegment ℝ u v:=mem_openSegment_of_ne_left_right (fun e=>ends _ (Or.inl rfl) (e.symm ▸ base)) (fun e=>ends _ (Or.inr rfl) (e.symm ▸ base)) cross
  rw [openSegment_eq_image_lineMap] at iu
  obtain ⟨t,tb,zeq⟩:=iu
  have al:=congrArg (A.coord 1) zeq
  rw [(A.coord 1).apply_lineMap,AffineMap.lineMap_apply_module,zb] at al
  simp only [smul_eq_mul] at al
  have ut:=high u (Or.inl rfl);have vt:=high v (Or.inr rfl)
  have uz:A.coord 1 u=0:=by
    by_contra n;have neg:=lt_of_le_of_ne ut n
    have a1:=mul_neg_of_pos_of_neg (sub_pos.mpr tb.2) neg;have a2:=mul_nonpos_of_nonneg_of_nonpos tb.1.le vt;linarith
  have vz:A.coord 1 v=0:=by
    rw [uz,mul_zero,zero_add] at al;exact (mul_eq_zero.mp al).resolve_left tb.1.ne'
  have uu:=every_point_at_zero_physical_triangle_altitude_has_its_exact_original_line_parameter A uz
  have vv:=every_point_at_zero_physical_triangle_altitude_has_its_exact_original_line_parameter A vz
  have xinterval(y:Plane)(own:y=u ∨ y=v)(yz:A.coord 1 y=0):A.coord 2 y≤0 ∨ 1≤ A.coord 2 y:=by
    by_contra! h;apply ends y own
    rw [openSegment_eq_image_lineMap]
    exact ⟨_,h,every_point_at_zero_physical_triangle_altitude_has_its_exact_original_line_parameter A yz⟩
  have zc:A.coord 2 z∈Ioo (0:ℝ) 1:=by
    rw [openSegment_eq_image_lineMap] at base
    obtain ⟨k,kb,eq⟩:=base
    rw [←eq,(A.coord 2).apply_lineMap,AffineMap.lineMap_apply_module]
    simpa [AffineBasis.coord_apply] using kb
  have inRange:A.coord 2 z∈segment ℝ (A.coord 2 u) (A.coord 2 v):=by
    rw [←image_segment ℝ (A.coord 2)];exact ⟨z,cross,rfl⟩
  rw [segment_eq_uIcc] at inRange
  have attr := xinterval u (Or.inl rfl) uz
  have attv := xinterval v (Or.inr rfl) vz
  have edge0:(0:ℝ)∈uIcc (A.coord 2 u) (A.coord 2 v) ∧ (1:ℝ)∈uIcc (A.coord 2 u) (A.coord 2 v):=by
    rcases attr with ua|ua <;> rcases attv with va|va
    · exact False.elim (zc.1.not_ge (inRange.2.trans (max_le ua va)))
    · exact ⟨mem_uIcc_of_le ua ((by norm_num: (0:ℝ)≤1).trans va),mem_uIcc_of_le (ua.trans (by norm_num)) va⟩
    · exact ⟨mem_uIcc_of_ge va ((by norm_num: (0:ℝ)≤1).trans ua),mem_uIcc_of_ge (va.trans (by norm_num)) ua⟩
    · exact False.elim (zc.2.not_ge ((le_min ua va).trans inRange.1))
  have map0:=image_segment ℝ L (A.coord 2 u) (A.coord 2 v)
  change L (A.coord 2 u)=u at uu
  change L (A.coord 2 v)=v at vv
  rw [uu,vv,segment_eq_uIcc] at map0
  constructor
  · rw [←map0];exact ⟨0,edge0.1,by simp [L]⟩
  · rw [←map0];exact ⟨1,edge0.2,by simp [L]⟩
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section

/-- All side-contact and ownership hypotheses for ear testing follow from the *original*
finite drawing predicate, with no reindexing hypothesis at the closing seam. -/
theorem real_remaining_edges_of_any_registered_simple_rim_admit_only_their_adjacent_corners_as_contacts
    {n:ℕ}(x:ℕ→Plane)(N:4≤n)(clean:simpleChartDrawing n x)(k:ℕ)(start:2≤k)(last:k<n):
    (∀z∈segment ℝ (x k) (x (k+1)),z∈segment ℝ (x 0) (x 1) → z=x 0 ∧ k+1=n) ∧
    (∀z∈segment ℝ (x k) (x (k+1)),z∈segment ℝ (x 1) (x 2) → z=x 2 ∧ k=2) ∧
    ¬(x 0∈segment ℝ (x k) (x (k+1)) ∧ x 2∈segment ℝ (x k) (x (k+1))):=by
  obtain ⟨_,cl,di,dis,adj,seam⟩:=clean
  have side0(z:Plane)(on:z∈segment ℝ (x k) (x (k+1)))(left:z∈segment ℝ (x 0) (x 1)):
      z=x 0 ∧ k+1=n:=by
    by_cases ek:k+1=n
    · have h:=seam z (by rwa [show n-1=k by omega,show n=k+1 by omega]) left
      exact ⟨h.trans cl.symm,ek⟩
    · exact False.elim (disjoint_left.mp (dis 0 k (by omega) (by omega) last) left on)
  have side2(z:Plane)(on:z∈segment ℝ (x k) (x (k+1)))(right:z∈segment ℝ (x 1) (x 2)):
      z=x 2 ∧ k=2:=by
    by_cases ek:k=2
    · subst k
      exact ⟨adj 1 (by omega) z right on,rfl⟩
    · exact False.elim (disjoint_left.mp (dis 1 k (by omega) (by omega) last) right on)
  refine ⟨side0,side2,?_⟩
  rintro ⟨p,q⟩
  have l:=(side0 _ p (left_mem_segment ℝ _ _)).2
  have r:=(side2 _ q (right_mem_segment ℝ _ _)).2
  omega

/-- The singular “owner” of a base mark is a literal endpoint of the remaining material
edge, including the final-to-initial seam. -/
theorem if_a_real_remaining_edge_of_a_registered_simple_stock_polygon_meets_its_ear_base_marks_they_are_actual_endpoints
    {n:ℕ}(x:ℕ→Plane)(N:4≤n)(clean:simpleChartDrawing n x)(k:ℕ)(start:2≤k)(last:k<n):
    (x 0∈segment ℝ (x k) (x (k+1)) → x (k+1)=x 0 ∧ x k≠x 0) ∧
    (x 2∈segment ℝ (x k) (x (k+1)) → x k=x 2 ∧ x (k+1)≠x 2):=by
  obtain ⟨a,b,_⟩:=real_remaining_edges_of_any_registered_simple_rim_admit_only_their_adjacent_corners_as_contacts x N clean k start last
  obtain ⟨_,cl,di,_,_,_⟩:=clean
  constructor
  · intro hm
    have e:=(a _ hm (left_mem_segment ℝ _ _)).2
    exact ⟨e ▸ cl.symm,Ne.symm (di 0 k (by omega) last)⟩
  · intro hm
    have e:=(b _ hm (right_mem_segment ℝ _ _)).2
    subst k
    exact ⟨rfl,Ne.symm (di 2 3 (by decide) (by omega))⟩
end
end ActualFoldingGrid
end

end

/- Source component Dec30ActualSimplePolygonGeometricInductionJoinedPage1V1; verified SHA256 33b3c8d99f0530495df3ca9d948b9122382bb76a16e2f0dc3a2c171767073949. -/
section
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section

/-- If the closed ear triangle contains no extra original vertices, every remaining original
edge is disjoint from the entire closed triangle except possibly at one of its original
marks. Its infinitely many interior + base points need no separate testing. -/
theorem one_finite_vertex_test_for_a_real_simple_stock_ear_implies_separation_of_its_whole_closed_triangle
    (A:AffineBasis (Fin 3) ℝ Plane){u v:Plane}
    (ends:∀y,y=u ∨ y=v → y∈convexHull ℝ (range A) → y=A 0 ∨ y=A 2)
    (sides:∀x∈segment ℝ u v,(x∈segment ℝ (A 0) (A 1) ∨ x∈segment ℝ (A 1) (A 2)) → x=A 0 ∨ x=A 2)
    (notBoth:¬(A 0∈segment ℝ u v ∧ A 2∈segment ℝ u v)):
    ∀z∈segment ℝ u v,z∈convexHull ℝ (range A) → z=A 0 ∨ z=A 2:=by
  let D:=convexHull ℝ (range A)
  have cp:IsCompact D:=(finite_range A).isCompact_convexHull ℝ
  have coeff(x:Plane)(xm:x∈D):∀i,0≤ A.coord i x:=by change x∈convexHull ℝ (range A) at xm;rwa [A.convexHull_eq_nonneg_coord] at xm
  have pz:A.coord 1 (A 0)=0:=A.coord_apply_ne (by decide)
  have qz:A.coord 1 (A 2)=0:=A.coord_apply_ne (by decide)
  have baseZero(x:Plane)(on:x∈segment ℝ (A 0) (A 2)):A.coord 1 x=0:=by
    have cv:Convex ℝ ((A.coord 1) ⁻¹' ({0}:Set ℝ)):=(convex_singleton (𝕜:=ℝ) (0:ℝ)).affine_preimage _
    exact cv.segment_subset pz qz on
  have noPos(x:Plane)(on:x∈segment ℝ u v)(xd:x∈D):A.coord 1 x=0:=by
    obtain (⟨y,e,ym,ge⟩|⟨z,ze,zb,ge⟩):=no_original_stock_edge_can_cross_the_strict_top_cap_without_a_high_inside_endpoint_or_a_high_boundary_contact D (convex_convexHull ℝ _) cp.isBounded cp.isClosed _ A.centroid_mem_interior_convexHull (A.coord 1) u v x on xd
    · rcases ends y e ym with rfl|rfl
      · rw [pz] at ge;exact le_antisymm ge (coeff x xd 1)
      · rw [qz] at ge;exact le_antisymm ge (coeff x xd 1)
    · have h:A.coord 1 z=0:=by
        change z∈frontier (convexHull ℝ (range A)) at zb
        rw [physical_triangle_frontier_is_exactly_its_three_closed_stock_edges] at zb
        rcases zb with side|base
        · rcases sides z ze side with rfl|rfl;exact pz;exact qz
        · exact baseZero z base
      rw [h] at ge;exact le_antisymm ge (coeff x xd 1)
  have clear:Disjoint (interior D) (segment ℝ u v):=by
    apply disjoint_left.mpr;intro x xi xs
    have h:=noPos x xs (interior_subset xi)
    change x∈interior (convexHull ℝ (range A)) at xi
    rw [A.interior_convexHull] at xi
    exact (xi 1).ne' h
  have ebase(y:Plane)(e:y=u ∨ y=v):y∉openSegment ℝ (A 0) (A 2):=by
    intro on
    have d:= (convex_convexHull ℝ (range A)).segment_subset (subset_convexHull ℝ _ (mem_range_self 0)) (subset_convexHull ℝ _ (mem_range_self 2)) (openSegment_subset_segment _ _ _ on)
    have ne:A 0≠A 2:=A.ind.injective.ne (by decide)
    rcases ends y e d with rfl|rfl
    · exact ne ((left_mem_openSegment_iff (𝕜:=ℝ)).mp on)
    · exact ne ((right_mem_openSegment_iff (𝕜:=ℝ)).mp on)
  intro z on d
  by_contra! h
  have zero:=noPos z on d
  have reconstruct:=every_point_at_zero_physical_triangle_altitude_has_its_exact_original_line_parameter A zero
  have total:=A.sum_coord_apply_eq_one z
  simp only [Fin.sum_univ_three,zero,add_zero] at total
  have cc:=coeff z d
  have t0:0<A.coord 2 z:=by
    apply lt_of_le_of_ne (cc 2);intro eq;rw [←eq,AffineMap.lineMap_apply_zero] at reconstruct;exact h.1 reconstruct.symm
  have t1:A.coord 2 z<1:=by
    apply lt_of_le_of_ne (by linarith [cc 0]);intro eq;rw [eq,AffineMap.lineMap_apply_one] at reconstruct;exact h.2 reconstruct.symm
  exact notBoth (any_original_edge_touching_the_open_underside_of_an_empty_true_ear_must_cover_both_its_marks A (by rw [openSegment_eq_image_lineMap];exact ⟨_,⟨t0,t1⟩,reconstruct⟩) on ebase clear)
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section

/-- If the closed triangle of three consecutive material marks is not vertex-empty, the
true subchain (indices 3,…,n−1) supplies an actual non-neighbor, NOT merely an arbitrary
maximum that might tie with one of the chord's own endpoints. The entire open chord is
disjoint from every remaining original edge, even if every candidate lies flat on the base. -/
theorem a_nonempty_actual_stock_ear_triangle_selects_an_actual_non_neighboring_visible_mark
    {n:ℕ}(x:ℕ→Plane)(N:4≤n)(clean:simpleChartDrawing n x)(A:AffineBasis (Fin 3) ℝ Plane)
    (a0:A 0=x 0)(a1:A 1=x 1)(a2:A 2=x 2)
    (existsInside:∃k:ℕ,3≤k ∧ k<n ∧ x k∈convexHull ℝ (range A)):
    ∃k:ℕ,3≤k ∧ k<n ∧ x k∈convexHull ℝ (range A) ∧
      ∀j:ℕ,2≤j → j<n → Disjoint (openSegment ℝ (x 1) (x k)) (segment ℝ (x j) (x (j+1))):=by
  classical
  let D:=convexHull ℝ (range A)
  let S:Finset ℕ:=(Finset.Ico 3 n).filter (fun k=>x k∈D)
  have st(k:ℕ):k∈S ↔ 3≤k ∧ k<n ∧ x k∈D:=by
    simp only [S,Finset.mem_filter,Finset.mem_Ico];tauto
  obtain ⟨k,ks⟩:=existsInside
  obtain ⟨k,kin,maximum⟩:=Finset.exists_max_image S (fun k=>A.coord 1 (x k)) ⟨k,(st k).mpr ks⟩
  obtain ⟨k3,kn,kd⟩:=(st k).mp kin
  have coeff(y:Plane)(inD:y∈D):∀i,0≤ A.coord i y:=by change y∈convexHull ℝ (range A) at inD;rwa [A.convexHull_eq_nonneg_coord] at inD
  have high(h:ℕ)(start:2≤h)(end':h≤n)(inside:x h∈D):A.coord 1 (x h)≤ A.coord 1 (x k):=by
    by_cases at2:h=2
    · subst h;rw [←a2,A.coord_apply_ne (by decide : (1:Fin 3)≠2)];exact coeff _ kd 1
    by_cases atn:h=n
    · subst h;rw [←clean.2.1,←a0,A.coord_apply_ne (by decide : (1:Fin 3)≠0)];exact coeff _ kd 1
    exact maximum h ((st h).mpr ⟨by omega,by omega,inside⟩)
  have lower:A.coord 1 (x k)<A.coord 1 (A 1):=by
    rw [A.coord_apply_eq];by_contra! h
    have total:=A.sum_coord_apply_eq_one (x k);have place:=A.linear_combination_coord_eq_self (x k)
    simp only [Fin.sum_univ_three] at total place
    have u0:A.coord 0 (x k)=0:=by linarith [coeff _ kd 0,coeff _ kd 2]
    have w0:A.coord 2 (x k)=0:=by linarith [coeff _ kd 0,coeff _ kd 2]
    have v1:A.coord 1 (x k)=1:=by linarith
    have eq:A 1=x k:=by simpa [u0,w0,v1] using place
    exact clean.2.2.1 1 k (by omega) kn (a1.symm.trans eq)
  refine ⟨k,k3,kn,kd,?_⟩
  intro j j2 jn
  obtain ⟨left,right,nb⟩:=real_remaining_edges_of_any_registered_simple_rim_admit_only_their_adjacent_corners_as_contacts x N clean j j2 jn
  have cp:IsCompact D:=(finite_range A).isCompact_convexHull ℝ
  rw [←a1]
  apply an_actual_highest_inside_polygon_vertex_is_visible_from_the_stock_ear_apex_without_crossing_any_other_edge (J:=Unit) D (convex_convexHull ℝ _) cp.isBounded cp.isClosed _ A.centroid_mem_interior_convexHull (A.coord 1) (A 1) (x k) (subset_convexHull ℝ _ (mem_range_self 1)) kd lower (fun _=>x j) (fun _=>x (j+1)) _ _ ()
  · intro _ y eq inside;rcases eq with rfl|rfl;exact high j j2 jn.le inside;exact high (j+1) (by omega) (by omega) inside
  · intro _ z on zb
    change z∈frontier (convexHull ℝ (range A)) at zb
    rw [physical_triangle_frontier_is_exactly_its_three_closed_stock_edges] at zb
    have eq:A.coord 1 z=0:=by
      rcases zb with (l|r)|base
      · rw [a0,a1] at l;rw [(left _ on l).1,←a0,A.coord_apply_ne (by decide : (1:Fin 3)≠0)]
      · rw [a1,a2] at r;rw [(right _ on r).1,←a2,A.coord_apply_ne (by decide : (1:Fin 3)≠2)]
      · have cv:Convex ℝ ((A.coord 1) ⁻¹' ({0}:Set ℝ)):=(convex_singleton (𝕜:=ℝ) (0:ℝ)).affine_preimage _
        exact cv.segment_subset (A.coord_apply_ne (by decide):A.coord 1 (A 0)=0) (A.coord_apply_ne (by decide):A.coord 1 (A 2)=0) base
    rw [eq];exact coeff _ kd 1
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section

/-- Deleting the middle of the first three original marks, all subsequent vertices keep
their genuine order. There is no cyclic relabeling or perturbation of a held stock point. -/
def deleteFirstStockEarTip (x:ℕ→Plane)(i:ℕ):Plane:=if i=0 then x 0 else x (i+1)

theorem replacing_two_sides_by_a_genuinely_clear_chord_makes_a_smaller_registered_simple_drawing
    {n:ℕ}(x:ℕ→Plane)(N:4≤n)(clean:simpleChartDrawing n x)
    (clear:∀k:ℕ,2≤k → k<n → ∀z∈segment ℝ (x k) (x (k+1)),z∈segment ℝ (x 0) (x 2) →
      (z=x 0 ∧ k+1=n) ∨ (z=x 2 ∧ k=2)):
    simpleChartDrawing (n-1) (deleteFirstStockEarTip x):=by
  obtain ⟨_,cl,d,ds,adj,seam⟩:=clean
  have pos(i:ℕ)(nz:i≠0):deleteFirstStockEarTip x i=x (i+1):=if_neg nz
  have zero:deleteFirstStockEarTip x 0=x 0:=if_pos rfl
  have endV:deleteFirstStockEarTip x (n-1)=x n:=by rw [pos _ (by omega),show n-1+1=n by omega]
  have one:deleteFirstStockEarTip x 1=x 2:=rfl
  refine ⟨by omega,zero.trans (cl.trans endV.symm),?_,?_,?_,?_⟩
  · intro i j ij jn;rw [pos j (by omega)]
    by_cases h:i=0
    · subst i;rw [zero];exact d 0 (j+1) (by omega) (by omega)
    · rw [pos i h];exact d (i+1) (j+1) (by omega) (by omega)
  · intro i j sep away bound
    rw [pos j (by omega),pos (j+1) (by omega),pos (i+1) (by omega)]
    by_cases h:i=0
    · subst i;rw [zero]
      apply disjoint_left.mpr;intro z chord old
      rcases clear (j+1) (by omega) (by omega) z old chord with e|e <;> omega
    · rw [pos i h];exact ds (i+1) (j+1) (by omega) (by omega) (by omega)
  · intro i bound z first second
    by_cases h:i=0
    · subst i
      change z∈segment ℝ (x 0) (x 2) at first
      change z∈segment ℝ (x 2) (x 3) at second
      rcases clear 2 (by decide) (by omega) z second first with a|b
      · omega
      · exact b.1
    · rw [pos i h,pos (i+1) (by omega)] at first
      rw [pos (i+1) (by omega),pos (i+2) (by omega)] at second
      rw [pos (i+1) (by omega)]
      exact adj (i+1) (by omega) z first second
  · intro z old chord
    rw [pos (n-1-1) (by omega),endV,show n-1-1+1=n-1 by omega] at old
    rw [zero,one] at chord
    have old':z∈segment ℝ (x (n-1)) (x (n-1+1)):=by simpa only [show n-1+1=n by omega] using old
    rcases clear (n-1) (by omega) (by omega) z old' chord with a|b
    · exact a.1.trans (cl.trans endV.symm)
    · omega
end
end ActualFoldingGrid
end

end

/- Source component Dec30ActualSimplePolygonGeometricInductionJoinedPage2V1; verified SHA256 36f10f6d5e6d004ef26258ebdab1129d2cfcdec97fff7c28c5ca1fe690b10446. -/
section
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section

/-- Reindex the original n stored material edges by exactly one place, preserving real
positions including the shared closing vertex. -/
def stockRimShiftOne (n:ℕ)(x:ℕ→Plane)(i:ℕ):Plane:=if i<n then x (i+1) else x 1

theorem shifting_the_marked_start_to_the_next_genuine_stock_vertex_preserves_the_original_simple_drawing
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x):simpleChartDrawing n (stockRimShiftOne n x):=by
  obtain ⟨N,cl,d,ds,adj,seam⟩:=clean
  let y:=stockRimShiftOne n x
  have inside(i:ℕ)(h:i<n):y i=x (i+1):=if_pos h
  have last:y n=x 1:=if_neg (by omega)
  have tail:y (n-1)=x 0:=by rw [inside _ (by omega),show n-1+1=n by omega,←cl]
  have first:y 0=x 1:=inside _ (by omega)
  have edge(i:ℕ)(h:i+1<n):segment ℝ (y i) (y (i+1))=segment ℝ (x (i+1)) (x (i+1+1)):=by rw [inside _ (by omega),inside _ h]
  have ending(i:ℕ)(h:i+1=n):segment ℝ (y i) (y (i+1))=segment ℝ (x 0) (x 1):=by
    rw [show i=n-1 by omega,tail,show n-1+1=n by omega,last]
  change simpleChartDrawing n y
  refine ⟨N,first.trans last.symm,?_,?_,?_,?_⟩
  · intro i j ij jn
    by_cases atEnd:j+1=n
    · rw [show j=n-1 by omega,tail,inside _ (by omega)];exact (d 0 (i+1) (by omega) (by omega)).symm
    · rw [inside _ (by omega),inside _ jn];exact d (i+1) (j+1) (by omega) (by omega)
  · intro i j gap wrap jn
    rw [edge i (by omega)]
    by_cases ej:j+1=n
    · rw [ending _ ej];exact (ds 0 (i+1) (by omega) (by omega) (by omega)).symm
    · rw [edge _ (by omega)];exact ds (i+1) (j+1) (by omega) (by omega) (by omega)
  · intro i bound z e1 e2
    rw [edge i (by omega)] at e1
    change z∈segment ℝ (y (i+1)) (y ((i+1)+1)) at e2
    by_cases near:i+2=n
    · rw [ending (i+1) (by omega)] at e2
      have old:z∈segment ℝ (x (n-1)) (x n):=by rwa [show n-1=i+1 by omega,show n=i+1+1 by omega]
      rw [inside (i+1) (by omega),show i+1+1=n by omega];exact seam z old e2
    · rw [edge (i+1) (by omega)] at e2;rw [inside (i+1) (by omega)];exact adj (i+1) (by omega) z e1 e2
  · intro z endEdge firstEdge
    change z∈segment ℝ (y 0) (y (0+1)) at firstEdge
    rw [edge 0 (by omega)] at firstEdge
    rw [tail,last] at endEdge
    rw [last];exact adj 0 (by omega) z endEdge firstEdge

theorem shifting_the_genuine_marked_stock_rim_one_edge_preserves_the_exact_whole_trace
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x):stockPolygonTrace n (stockRimShiftOne n x)=stockPolygonTrace n x:=by
  rcases clean with ⟨N,cl,_⟩;ext z;constructor
  · rintro ⟨k,kn,on⟩
    by_cases e:k+1=n
    · refine ⟨0,by omega,?_⟩
      simpa only [stockRimShiftOne,if_pos kn,e,lt_irrefl,if_false,←cl] using on
    · exact ⟨k+1,by omega,by simpa [stockRimShiftOne,kn,show k+1<n by omega] using on⟩
  · rintro ⟨k,kn,on⟩
    by_cases e:k=0
    · subst k;refine ⟨n-1,by omega,?_⟩
      simpa [stockRimShiftOne,show n-1<n by omega,show n-1+1=n by omega,←cl] using on
    · refine ⟨k-1,by omega,?_⟩
      simpa only [stockRimShiftOne,if_pos (show k-1<n by omega),show k-1+1=k by omega,if_pos kn] using on
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section

theorem a_registered_simple_material_drawing_depends_only_on_its_n_plus_one_actual_entries
    {n:ℕ}{x y:ℕ→Plane}(clean:simpleChartDrawing n x)(e:∀i,i≤n → x i=y i):simpleChartDrawing n y:=by
  obtain ⟨N,cl,di,dis,adj,seam⟩:=clean
  refine ⟨N,(e 0 (by omega)).symm.trans (cl.trans (e n le_rfl)),?_,?_,?_,?_⟩
  · intro i j ij jn;rw [←e i (by omega),←e j (by omega)];exact di i j ij jn
  · intro i j ij ij' jn;rw [←e i (by omega),←e (i+1) (by omega),←e j (by omega),←e (j+1) (by omega)];exact dis i j ij ij' jn
  · intro i h z;rw [←e i (by omega),←e (i+1) (by omega),←e (i+2) (by omega)];exact adj i h z
  · intro z;rw [←e (n-1) (by omega),←e n le_rfl,←e 0 (by omega),←e 1 (by omega)];exact seam z

theorem the_literal_stock_edge_trace_depends_only_on_the_n_plus_one_listed_positions
    {n:ℕ}{x y:ℕ→Plane}(e:∀i,i≤n → x i=y i):stockPolygonTrace n x=stockPolygonTrace n y:=by
  ext z;constructor
  · rintro ⟨k,kn,on⟩;exact ⟨k,kn,by rwa [←e _ kn.le,←e _ (by omega)]⟩
  · rintro ⟨k,kn,on⟩;exact ⟨k,kn,by rwa [e _ kn.le,e _ (by omega)]⟩

/-- Arbitrary changes of the starting slot preserve the actual simple and closed physical
rim, including polygons not stored as an infinite periodic sequence after their last mark. -/
theorem arbitrary_cyclic_start_of_a_genuine_simple_stock_rim_keeps_both_its_real_trace_and_simplicity
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x)(r:ℕ):
    simpleChartDrawing n (fun i=>x ((r+i)%n)) ∧ stockPolygonTrace n (fun i=>x ((r+i)%n))=stockPolygonTrace n x:=by
  have hn:0<n:=by have h:=clean.1;omega
  induction r with
  | zero =>
    have e:∀i,i≤n → x i=x ((0+i)%n):=by
      intro i ib;by_cases eq:i=n
      · subst i;simpa using clean.2.1.symm
      · simp [Nat.mod_eq_of_lt (show i<n by omega)]
    exact ⟨a_registered_simple_material_drawing_depends_only_on_its_n_plus_one_actual_entries clean e,(the_literal_stock_edge_trace_depends_only_on_the_n_plus_one_listed_positions e).symm⟩
  | succ r ih =>
    let w:=fun i=>x ((r+i)%n)
    have e:∀i,i≤n → stockRimShiftOne n w i=x ((r+1+i)%n):=by
      intro i ib
      by_cases it:i<n
      · rw [stockRimShiftOne,if_pos it];dsimp [w];congr 2;omega
      · have ie:i=n:=by omega
        subst i;rw [stockRimShiftOne,if_neg (by omega)]
        simp [w,Nat.add_mod_right]
    exact ⟨a_registered_simple_material_drawing_depends_only_on_its_n_plus_one_actual_entries
      (shifting_the_marked_start_to_the_next_genuine_stock_vertex_preserves_the_original_simple_drawing w ih.1) e,
      (the_literal_stock_edge_trace_depends_only_on_the_n_plus_one_listed_positions e).symm.trans
      ((shifting_the_genuine_marked_stock_rim_one_edge_preserves_the_exact_whole_trace w ih.1).trans ih.2)⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section

/-- A collinear genuine consecutive mark on any simple stock contour is between its
neighbors: a reversal would make two complete adjacent pieces overlap. Removing it changes
neither simplicity nor the literal traced set. -/
theorem erasing_a_collinear_consecutive_mark_of_any_genuine_stock_rim_preserves_its_whole_simple_trace
    {n:ℕ}(x:ℕ→Plane)(N:4≤n)(clean:simpleChartDrawing n x)(col:Collinear ℝ ({x 0,x 1,x 2}:Set Plane)):
    simpleChartDrawing (n-1) (deleteFirstStockEarTip x) ∧ stockPolygonTrace (n-1) (deleteFirstStockEarTip x)=stockPolygonTrace n x:=by
  obtain ⟨_,cl,di,dis,adj,join⟩:=show simpleChartDrawing n x from clean
  have between:x 1∈segment ℝ (x 0) (x 2):=by
    rcases col.wbtw_or_wbtw_or_wbtw with ok|cross|cross
    · exact ok.mem_segment
    · exact False.elim ((di 1 2 (by decide) (by omega)) (adj 0 (by omega) _ cross.symm.mem_segment (right_mem_segment ℝ _ _)).symm)
    · exact False.elim ((di 0 1 (by decide) (by omega)) (adj 0 (by omega) _ (left_mem_segment ℝ _ _) cross.symm.mem_segment))
  have chord:=insertion_of_any_collinear_original_mark_between_its_neighbors_preserves_the_exact_whole_chord _ _ _ between
  constructor
  · apply replacing_two_sides_by_a_genuinely_clear_chord_makes_a_smaller_registered_simple_drawing x N clean
    intro k ks kn z on inside;rw [chord] at inside
    obtain ⟨left,right,_⟩:=real_remaining_edges_of_any_registered_simple_rim_admit_only_their_adjacent_corners_as_contacts x N clean k ks kn
    rcases inside with l|r;exact Or.inl (left z on l);exact Or.inr (right z on r)
  · ext z;constructor
    · rintro ⟨k,kn,on⟩
      by_cases eq:k=0
      · subst k;change z∈segment ℝ (x 0) (x 2) at on;rw [chord] at on
        rcases on with l|r;exact ⟨0,by omega,l⟩;exact ⟨1,by omega,r⟩
      · exact ⟨k+1,by omega,by simpa [deleteFirstStockEarTip,eq] using on⟩
    · rintro ⟨k,kn,on⟩
      by_cases seq:k≤1
      · refine ⟨0,by omega,?_⟩;change z∈segment ℝ (x 0) (x 2);rw [chord];interval_cases k;exact Or.inl on;exact Or.inr on
      · refine ⟨k-1,by omega,?_⟩
        simpa [deleteFirstStockEarTip,show k-1≠0 by omega,show k-1+1=k by omega,show k≠0 by omega] using on
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- The actual strictly smaller child needs only the complete
geometric clear-base test, not the old ambient chart certificate. -/
theorem deleting_a_true_vertex_empty_nonflat_ear_gives_a_smaller_genuine_simple_stock_polygon_without_any_ambient_filling_hypothesis
 {n:ℕ}(x:ℕ→Plane)(N:4≤n)(clean:simpleChartDrawing n x)(A:AffineBasis (Fin 3) ℝ Plane)
 (a0:A 0=x 0)(a1:A 1=x 1)(a2:A 2=x 2)
 (empty:∀k:ℕ,3≤k → k<n → x k∉convexHull ℝ (range A)):
 simpleChartDrawing (n-1) (deleteFirstStockEarTip x):=by
 apply replacing_two_sides_by_a_genuinely_clear_chord_makes_a_smaller_registered_simple_drawing x N clean
 intro k ks kn z on chord
 obtain ⟨l,r,notboth⟩:=real_remaining_edges_of_any_registered_simple_rim_admit_only_their_adjacent_corners_as_contacts x N clean k ks kn
 have endok(k':ℕ)(start':2≤k')(last':k'≤n)(ins:x k'∈convexHull ℝ (range A)):x k'=A 0 ∨ x k'=A 2:=by
   by_cases h:k'=2
   · exact Or.inr (h ▸ a2.symm)
   by_cases h2:k'=n
   · exact Or.inl (h2 ▸ clean.2.1.symm.trans a0.symm)
   exact False.elim (empty k' (by omega) (by omega) ins)
 have noExtra:=one_finite_vertex_test_for_a_real_simple_stock_ear_implies_separation_of_its_whole_closed_triangle A (u:=x k) (v:=x (k+1))
   (fun y e ins=>by rcases e with rfl|rfl;exact endok k ks kn.le ins;exact endok (k+1) (by omega) (by omega) ins)
   (by intro w on ed;rw [a0,a1,a2] at ed;rw [a0,a2];rcases ed with le|ri;exact Or.inl (l w on le).1;exact Or.inr (r w on ri).1)
   (by simpa only [a0,a2] using notboth)
 have inHull:z∈convexHull ℝ (range A):=by
   rw [←a0,←a2] at chord
   exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_range_self 0)) (subset_convexHull ℝ _ (mem_range_self 2)) chord
 rcases noExtra z on inHull with h|h
 · have mem:z∈segment ℝ (x 0) (x 1):=by rw [h,a0];exact left_mem_segment ℝ _ _
   exact Or.inl (l z on mem)
 · have mem:z∈segment ℝ (x 1) (x 2):=by rw [h,a2];exact right_mem_segment ℝ _ _
   exact Or.inr (r z on mem)
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
open scoped RealInnerProductSpace
noncomputable section

/-- A farthest actual mark gives a *strict* linear support normal, even if several original
marks have exactly equal distance to the origin. No generic projection or perturbation of
the registered simple polygon is required. Move the cyclic seam, not the physical marks. -/
theorem every_finite_original_simple_stock_polygon_has_a_cyclic_presentation_with_a_strict_support_vertex
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x):
    ∃y:ℕ→Plane,simpleChartDrawing n y ∧ stockPolygonTrace n y=stockPolygonTrace n x ∧
     ∃F:Plane→L[ℝ]ℝ,∃v:Plane,F v=1 ∧ ∀j:ℕ,j<n → j≠1 → F (y j)<F (y 1):=by
  classical
  have n3:=clean.1
  obtain ⟨k,kr,maxi⟩:=Finset.exists_max_image (Finset.range n) (fun j=>‖x j‖) (by exact ⟨0,Finset.mem_range.mpr (by omega)⟩)
  have kn:k<n:=Finset.mem_range.mp kr
  let r:=if k=0 then n-1 else k-1
  let y:=fun i:ℕ=>x ((r+i)%n)
  have tip:y 1=x k:=by
    by_cases zero:k=0
    · simp [y,r,zero,show n-1+1=n by omega]
    · simp [y,r,zero,show k-1+1=k by omega,Nat.mod_eq_of_lt kn]
  obtain ⟨cy,tr⟩:=arbitrary_cyclic_start_of_a_genuine_simple_stock_rim_keeps_both_its_real_trace_and_simplicity x clean r
  let F:Plane→L[ℝ]ℝ:=innerSL ℝ (y 1)
  have strict(j:ℕ)(jk:j<n)(j1:j≠1):F (y j)<F (y 1):=by
    have diff:y 1≠y j:=by
      rcases lt_or_gt_of_ne j1 with a|b
      · exact Ne.symm (cy.2.2.1 j 1 a (by omega))
      · exact cy.2.2.1 1 j b jk
    have distpos:0<‖y 1-y j‖:=norm_pos_iff.mpr (sub_ne_zero.mpr diff)
    have nd:‖y j‖≤‖y 1‖:=by rw [tip];exact maxi _ (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
    have sq:‖y j‖^2≤‖y 1‖^2:=by nlinarith [sq_nonneg (‖y 1‖-‖y j‖),mul_nonneg (sub_nonneg.mpr nd) (norm_nonneg (y j))]
    change inner ℝ (y 1) (y j) < inner ℝ (y 1) (y 1)
    rw [real_inner_self_eq_norm_sq]
    nlinarith [norm_sub_sq_real (y 1) (y j),sq_pos_of_pos distpos]
  let d:=y 1-y 0
  have fd:0<F d:=by simpa only [d,map_sub,sub_pos] using strict 0 (by omega) (by decide)
  refine ⟨y,cy,tr,F,(F d)⁻¹ • d,?_,strict⟩
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ fd.ne']
end
end ActualFoldingGrid
end

end

/- Source component Dec30ActualSimplePolygonGeometricInductionJoinedPage3V1; verified SHA256 b4d4dc655017d10a606a6faa56a5a9815a4db0962776aa961619eccf6443fc97. -/
section
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section

/-- A literal mark of a simple cyclic drawing occurs on no original side other than its two
incident ones, with the cyclic convention included explicitly. -/
theorem every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x){k j:ℕ}(kn:k<n)(jn:j<n)
    (touch:x k∈segment ℝ (x j) (x (j+1))):k=j ∨ k=j+1 ∨ (k=0 ∧ j+1=n):=by
  obtain ⟨_,cls,vert,dis,adj,seam⟩:=clean
  rcases lt_trichotomy k j with h|eq|h
  · by_cases wrap:k=0∧j+1=n
    · exact Or.inr (Or.inr wrap)
    by_cases next:k+1=j
    · subst j
      have e:=adj k (by omega) (x k) (left_mem_segment ℝ _ _) touch
      exact False.elim (vert k (k+1) (by omega) jn e)
    · exact False.elim (disjoint_left.mp (dis k j (by omega) (by omega) jn) (left_mem_segment ℝ _ _) touch)
  · exact Or.inl eq
  · by_cases next:k=j+1
    · exact Or.inr (Or.inl next)
    have back:x k∈segment ℝ (x (k-1)) (x ((k-1)+1)):=by
      rw [show (k-1)+1=k by omega];exact right_mem_segment _ _ _
    by_cases near:k=j+2
    · subst k
      have e:=adj j (by omega) (x (j+2)) touch (right_mem_segment ℝ _ _)
      exact False.elim (vert (j+1) (j+2) (by omega) kn e.symm)
    · exact False.elim (disjoint_left.mp (dis j (k-1) (by omega) (by omega) (by omega)) touch back)

def stockCloseActualPrefix (x:ℕ→Plane)(k i:ℕ):Plane:=if i≤k then x i else x 0

/-- The diagonal from mark 0 to a non-neighbor k cuts off the exact original finite subchain
0,…,k. Avoiding only the *open* diagonal already gives a genuinely simple child loop.
Endpoints on unrelated sides are excluded by original simplicity, not a genericity premise. -/
theorem every_true_visible_diagonal_cut_produces_a_smaller_simple_original_stock_subpolygon
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x){k:ℕ}(k2:2≤k)(far:k+2≤n)
    (vis:∀j:ℕ,j<k → Disjoint (openSegment ℝ (x 0) (x k)) (segment ℝ (x j) (x (j+1)))):
    simpleChartDrawing (k+1) (stockCloseActualPrefix x k):=by
  obtain ⟨_,cl,di,dis,adj,seam⟩:=clean
  have sm:simpleChartDrawing n x:=⟨by omega,cl,di,dis,adj,seam⟩
  let y:=stockCloseActualPrefix x k
  have old(i:ℕ)(le:i≤k):y i=x i:=if_pos le
  have endV:y (k+1)=x 0:=if_neg (by omega)
  have contact (j:ℕ)(jk:j<k)(z:Plane)(zj:z∈segment ℝ (x j) (x (j+1)))(zc:z∈segment ℝ (x k) (x 0)):
      (z=x 0 ∧ j=0) ∨ (z=x k ∧ j+1=k):=by
    by_cases a:z=x 0
    · subst z;have incid:=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x sm (k:=0) (j:=j) (by omega) (by omega) zj
      exact Or.inl ⟨rfl,by omega⟩
    by_cases b:z=x k
    · subst z;have incid:=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x sm (k:=k) (j:=j) (by omega) (by omega) zj
      exact Or.inr ⟨rfl,by omega⟩
    · rw [segment_symm] at zc
      exact False.elim (disjoint_left.mp (vis j jk) (mem_openSegment_of_ne_left_right (Ne.symm a) (Ne.symm b) zc) zj)
  change simpleChartDrawing (k+1) y
  refine ⟨by omega,(old 0 (by omega)).trans endV.symm,?_,?_,?_,?_⟩
  · intro i j ij jn;rw [old i (by omega),old j (by omega)]
    exact di i j ij (by omega)
  · intro i j sep away bound
    rw [old i (by omega),old (i+1) (by omega),old j (by omega)]
    by_cases endj:j=k
    · subst j;rw [endV];apply disjoint_left.mpr;intro z one two
      rcases contact i (by omega) z one two with c|c <;> omega
    · rw [old (j+1) (by omega)];exact dis i j sep (by omega) (by omega)
  · intro i hi z first second
    rw [old i (by omega),old (i+1) (by omega)] at first
    rw [old (i+1) (by omega)] at second ⊢
    by_cases fin:i+1=k
    · have fin':i+2=k+1:=by omega
      rw [fin,fin',endV] at second
      rcases contact i (by omega) z first second with c|c
      · omega
      · simpa only [fin] using c.1
    · rw [old (i+2) (by omega)] at second
      exact adj i (by omega) z first second
  · intro z chord first
    rw [show k+1-1=k by omega,old k le_rfl,endV] at chord
    rw [old 0 (by omega),old 1 (by omega)] at first
    rw [endV]
    rcases contact 0 (by omega) z first chord with c|c
    · exact c.1
    · omega
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section

def stockFiniteSegmentChain(x:ℕ→Plane)(m:ℕ):Set Plane:={z| z=x 0 ∨ ∃j:ℕ,j < m ∧ z∈segment ℝ (x j) (x (j+1))}
theorem an_entire_finite_original_stock_edge_chain_is_connected_including_both_end_marks
    (x:ℕ→Plane)(m:ℕ):IsPreconnected (stockFiniteSegmentChain x m) ∧ x m∈stockFiniteSegmentChain x m:=by
  induction m with
  | zero =>
    have e:stockFiniteSegmentChain x 0={x 0}:=by ext z;simp [stockFiniteSegmentChain]
    rw [e];exact ⟨isPreconnected_singleton,rfl⟩
  | succ m ih =>
    have e:stockFiniteSegmentChain x (m+1)=stockFiniteSegmentChain x m∪segment ℝ (x m) (x (m+1)):=by
      ext z;constructor
      · rintro (eq|⟨j,jm,mem⟩)
        · exact Or.inl (Or.inl eq)
        · by_cases eq:j=m
          · exact Or.inr (eq ▸ mem)
          · exact Or.inl (Or.inr ⟨j,by omega,mem⟩)
      · rintro ((eq|⟨j,jm,mem⟩)|last)
        · exact Or.inl eq
        · exact Or.inr ⟨j,by omega,mem⟩
        · exact Or.inr ⟨m,by omega,last⟩
    rw [e];exact ⟨ih.1.union (x m) ih.2 (left_mem_segment ℝ _ _) (convex_segment (𝕜:=ℝ) _ _).isPreconnected,Or.inr (right_mem_segment ℝ _ _)⟩

/-- All points of an actual open stock boundary arc, including all its intermediate original
marks, form a connected set even if the remaining full chord is not added. The endpoint
labels are omitted; no ambient polygon theorem or outside-region hypothesis is needed. -/
theorem the_whole_chain_of_original_polygon_edges_minus_its_two_ends_is_connected
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x){k:ℕ}(k2:2≤k)(kn:k<n):
    IsPreconnected ((stockFiniteSegmentChain x k) \ {x 0,x k}):=by
  let M:=stockFiniteSegmentChain (fun i=>x (i+1)) (k-2)
  let A:=insert (x 1) (openSegment ℝ (x 0) (x 1))
  let B:=insert (x (k-1)) (openSegment ℝ (x (k-1)) (x k))
  have openPiece(a b c:Plane)(cm:c∈segment ℝ a b):IsPreconnected (insert c (openSegment ℝ a b)):=by
    apply (convex_openSegment (𝕜:=ℝ) a b).isPreconnected.subset_closure (subset_insert _ _)
    apply insert_subset (segment_subset_closure_openSegment cm) subset_closure
  obtain ⟨mc,mEnd⟩:=an_entire_finite_original_stock_edge_chain_is_connected_including_both_end_marks (fun i=>x (i+1)) (k-2)
  have last:x (k-1)∈M:=by simpa only [show k-2+1=k-1 by omega] using mEnd
  have full:IsPreconnected ((A∪M)∪B):=
    ((openPiece _ _ _ (right_mem_segment ℝ (x 0) (x 1))).union (x 1) (mem_insert _ _) (Or.inl rfl) mc).union
      (x (k-1)) (Or.inr last) (mem_insert _ _) (openPiece _ _ _ (left_mem_segment ℝ (x (k-1)) (x k)))
  have nodup:=clean.2.2.1
  have eq:(stockFiniteSegmentChain x k) \ {x 0,x k}=(A∪M)∪B:=by
    ext z;constructor
    · rintro ⟨(rfl|⟨j,jb,on⟩),no⟩
      · exact False.elim (no (mem_insert _ _))
      · have n0:x 0≠z:=by rintro rfl;exact no (mem_insert _ _)
        have nk:x k≠z:=by rintro rfl;exact no (mem_insert_of_mem _ rfl)
        by_cases fst:j=0
        · subst j;change z∈segment ℝ (x 0) (x 1) at on
          exact Or.inl (Or.inl (by by_cases one:z=x 1;exact Or.inl one;exact Or.inr (mem_openSegment_of_ne_left_right n0 (Ne.symm one) on)))
        by_cases lst:j+1=k
        · right;have jlast:j=k-1:=by omega
          rw [lst,jlast] at on
          by_cases endj:z=x (k-1)
          · exact Or.inl endj
          · exact Or.inr (mem_openSegment_of_ne_left_right (Ne.symm endj) nk on)
        · left;right;right
          refine ⟨j-1,by omega,?_⟩
          simpa only [show j-1+1=j by omega] using on
    · have protect(j:ℕ)(jpos:0<j)(jk:j+1<k){z:Plane}(mem:z∈segment ℝ (x j) (x (j+1))):
          z∉({x 0,x k}:Set Plane):=by
        rintro (rfl|atK)
        · have e:=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x clean (k:=0) (j:=j) (by omega) (by omega) mem;omega
        · have e:z=x k:=atK;rw [e] at mem
          have e':=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x clean kn (j:=j) (by omega) mem;omega
      have inside(j:ℕ)(pos:0<j)(lt:j<k):x j∉({x 0,x k}:Set Plane):=by
        rintro (a|b)
        · exact nodup 0 j pos (by omega) a.symm
        · exact nodup j k lt kn b
      rintro ((a|mid)|b)
      · rcases a with em|op
        · rw [em];exact ⟨Or.inr ⟨0,by omega,right_mem_segment ℝ _ _⟩,inside 1 (by omega) (by omega)⟩
        · have mem: z∈segment ℝ (x 0) (x 1):=openSegment_subset_segment _ _ _ op
          refine ⟨Or.inr ⟨0,by omega,mem⟩,?_⟩
          rintro (eq|eq)
          · rw [eq] at op;exact nodup 0 1 (by omega) (by omega) (left_mem_openSegment_iff.mp op)
          · have e:z=x k:=eq;rw [e] at mem
            have bad:=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x clean kn (j:=0) (by omega) mem;omega
      · rcases mid with one|⟨j,jb,on⟩
        · rw [one];exact ⟨Or.inr ⟨0,by omega,right_mem_segment ℝ _ _⟩,inside 1 (by omega) (by omega)⟩
        · exact ⟨Or.inr ⟨j+1,by omega,by simpa only [Nat.add_assoc,Nat.reduceAdd] using on⟩,protect (j+1) (by omega) (by omega) (by simpa only [Nat.add_assoc,Nat.reduceAdd] using on)⟩
      · rcases b with em|op
        · rw [em];exact ⟨Or.inr ⟨k-1,by omega,left_mem_segment ℝ _ _⟩,inside _ (by omega) (by omega)⟩
        · have mem:z∈segment ℝ (x (k-1)) (x k):=openSegment_subset_segment _ _ _ op
          have lastIndex:k-1+1=k:=by omega
          refine ⟨Or.inr ⟨k-1,by omega,by rwa [lastIndex]⟩,?_⟩
          rintro (eq|eq)
          · rw [eq] at mem
            have bad:=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x clean (k:=0) (j:=k-1) (by omega) (by omega) (by rwa [lastIndex]);omega
          · have e:z=x k:=eq;rw [e,openSegment_symm] at op
            exact nodup (k-1) k (by omega) kn (left_mem_openSegment_iff.mp op).symm
  rwa [eq]
end
end ActualFoldingGrid
end

end

/- Source component Dec30ActualSimplePolygonGeometricInductionJoinedPage4V1; verified SHA256 d909b9f77ee55a8748852830859e5db0ff973d93ae59c94534123f4e17edca25. -/
section
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section

/-- A nonneighbor visible from the apex of a genuine support triangle is strictly between the
directions of both incident material edges. This explicitly constructs the transverse normal,
even if the chosen mark is on the triangle base and the drawing has collinear subdivisions. -/
theorem an_actual_nonneighbor_inside_a_genuine_stock_tip_has_a_strict_opposite_bank_probe
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x)(A:AffineBasis (Fin 3) ℝ Plane)
    (a0:A 0=x 0)(a1:A 1=x 1)(a2:A 2=x 2){k:ℕ}(lo:3≤k)(hi:k<n)(ins:x k∈convexHull ℝ (range A)):
    ∃G:Plane→L[ℝ]ℝ,G (x k)=G (x 1) ∧ G (x 0)<G (x 1) ∧ G (x 1)<G (x 2):=by
  have pos:∀i,0≤A.coord i (x k):=by rwa [A.convexHull_eq_nonneg_coord] at ins
  have tot:=A.sum_coord_apply_eq_one (x k)
  have plc:=A.linear_combination_coord_eq_self (x k)
  simp only [Fin.sum_univ_three] at tot plc
  have p0:0<A.coord 0 (x k):=by
    by_contra! h
    have e:A.coord 0 (x k)=0:=le_antisymm h (pos _)
    have on:x k∈segment ℝ (x 1) (x 2):=by
      refine ⟨A.coord 1 (x k),A.coord 2 (x k),pos _,pos _,by linarith,?_⟩
      simpa only [e,zero_smul,zero_add,a1,a2] using plc
    have bad:=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x clean hi (j:=1) (by omega) on;omega
  have p2:0<A.coord 2 (x k):=by
    by_contra! h
    have e:A.coord 2 (x k)=0:=le_antisymm h (pos _)
    have on:x k∈segment ℝ (x 0) (x 1):=by
      refine ⟨A.coord 0 (x k),A.coord 1 (x k),pos _,pos _,by linarith,?_⟩
      simpa only [e,zero_smul,add_zero,a0,a1] using plc
    have bad:=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x clean hi (j:=0) (by omega) on;omega
  let G:Plane→L[ℝ]ℝ:=(A.coord 0 (x k)) • (A.coord 2).linear.toContinuousLinearMap -
    (A.coord 2 (x k)) • (A.coord 0).linear.toContinuousLinearMap
  have read(i:Fin 3)(y:Plane):((A.coord i).linear.toContinuousLinearMap) y=A.coord i y-A.coord i 0:=by
    change (A.coord i).linear y=_;simpa only [vsub_eq_sub,sub_zero] using (A.coord i).linearMap_vsub y (0:Plane)
  have eval(y:Plane):G y=A.coord 0 (x k)*(A.coord 2 y-A.coord 2 0)-A.coord 2 (x k)*(A.coord 0 y-A.coord 0 0):=by
    change A.coord 0 (x k)*((A.coord 2).linear.toContinuousLinearMap) y-A.coord 2 (x k)*((A.coord 0).linear.toContinuousLinearMap) y= _
    rw [read,read]
  have zero {i j:Fin 3}(h:i≠j):A.coord i (A j)=0:=A.coord_apply_ne h
  refine ⟨G,?_,?_,?_⟩
  · rw [eval,eval,←a1,zero (by decide : (2:Fin 3)≠1),zero (by decide : (0:Fin 3)≠1)];ring
  · rw [eval,eval,←a0,←a1,zero (by decide : (2:Fin 3)≠0),zero (by decide : (2:Fin 3)≠1),zero (by decide : (0:Fin 3)≠1),A.coord_apply_eq];linarith
  · rw [eval,eval,←a1,←a2,zero (by decide : (2:Fin 3)≠1),zero (by decide : (0:Fin 3)≠1),zero (by decide : (0:Fin 3)≠2),A.coord_apply_eq];linarith

theorem a_marked_ray_in_a_true_cut_plane_misses_all_of_each_strict_incident_side_except_the_shared_tip
    (G:Plane→L[ℝ]ℝ)(b d q:Plane)(bd:b≠d)(tangent:G b=G d)(side:G q≠G b):
    Disjoint (openSegment ℝ b d) (segment ℝ b q):=by
  apply disjoint_left.mpr
  intro z middle incident
  have hyper:Convex ℝ (G ⁻¹' ({G b}:Set ℝ)):=(convex_singleton _).linear_preimage G.toLinearMap
  have flat:G z=G b:=hyper.segment_subset rfl tangent.symm (openSegment_subset_segment _ _ _ middle)
  obtain ⟨a,t,_,t0,total,eq⟩:=incident
  have val:=congrArg G eq
  simp only [map_add,map_smul,smul_eq_mul,flat] at val
  have prod:t*(G q-G b)=0:=by nlinarith [congrArg (fun u:ℝ=>u*G b) total]
  have tz:t=0:= (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr side)
  have az:a=1:=by linarith
  have bz:b=z:=by simpa only [az,tz,one_smul,zero_smul,add_zero] using eq
  exact bd (left_mem_openSegment_iff.mp (bz.symm ▸ middle))

theorem a_nonempty_true_exposed_stock_triangle_has_a_visible_whole_loop_diagonal_with_two_strict_original_edge_banks
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x)(A:AffineBasis (Fin 3) ℝ Plane)
    (a0:A 0=x 0)(a1:A 1=x 1)(a2:A 2=x 2)
    (inside:∃k:ℕ,3≤k ∧ k<n ∧ x k∈convexHull ℝ (range A)):
    ∃k:ℕ,3≤k ∧ k<n ∧ ∃G:Plane→L[ℝ]ℝ,G (x k)=G (x 1) ∧ G (x 0)<G (x 1) ∧ G (x 1)<G (x 2) ∧
      Disjoint (openSegment ℝ (x 1) (x k)) (stockPolygonTrace n x):=by
  have copy:=inside
  obtain ⟨h,hh,hn,_⟩:=copy
  obtain ⟨k,lo,hi,ins,away⟩:=a_nonempty_actual_stock_ear_triangle_selects_an_actual_non_neighboring_visible_mark x (by omega) clean A a0 a1 a2 inside
  obtain ⟨G,tan,left,right⟩:=an_actual_nonneighbor_inside_a_genuine_stock_tip_has_a_strict_opposite_bank_probe x clean A a0 a1 a2 lo hi ins
  have bd:x 1≠x k:=clean.2.2.1 1 k (by omega) hi
  refine ⟨k,lo,hi,G,tan,left,right,disjoint_left.mpr ?_⟩
  intro z mid sh;obtain ⟨j,jn,side⟩:=sh
  rcases Nat.eq_zero_or_pos j with rfl|jp
  · rw [segment_symm] at side
    exact disjoint_left.mp (a_marked_ray_in_a_true_cut_plane_misses_all_of_each_strict_incident_side_except_the_shared_tip G _ _ _ bd tan.symm left.ne) mid side
  · by_cases eq:j=1
    · subst j;exact disjoint_left.mp (a_marked_ray_in_a_true_cut_plane_misses_all_of_each_strict_incident_side_except_the_shared_tip G _ _ _ bd tan.symm right.ne') mid side
    · exact disjoint_left.mp (away j (by omega) jn) mid side
end
end ActualFoldingGrid

namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section

theorem the_literal_trace_of_the_cut_child_is_its_old_edge_chain_plus_the_one_marked_diagonal
    (x:ℕ→Plane){k:ℕ}(k2:2≤k):
    stockPolygonTrace (k+1) (stockCloseActualPrefix x k)=stockFiniteSegmentChain x k ∪ segment ℝ (x 0) (x k):=by
  let y:=stockCloseActualPrefix x k
  have old(j:ℕ)(jk:j≤k):y j=x j:=if_pos jk
  have endV:y (k+1)=x 0:=if_neg (by omega)
  ext z;constructor
  · rintro ⟨j,jk,mem⟩
    change z∈segment ℝ (y j) (y (j+1)) at mem
    by_cases last:j=k
    · subst j;rw [old k le_rfl,endV,segment_symm] at mem;exact Or.inr mem
    · left;right;refine ⟨j,by omega,?_⟩;simpa only [old j (by omega),old (j+1) (by omega)] using mem
  · rintro ((eq|⟨j,jk,on⟩)|chord)
    · refine ⟨0,by omega,?_⟩
      change z∈segment ℝ (y 0) (y 1)
      rw [eq,old 0 (by omega),old 1 (by omega)];exact left_mem_segment _ _ _
    · refine ⟨j,by omega,?_⟩;change z∈segment ℝ (y j) (y (j+1))
      rwa [old j (by omega),old (j+1) (by omega)]
    · refine ⟨k,by omega,?_⟩;change z∈segment ℝ (y k) (y (k+1))
      rwa [old k le_rfl,endV,segment_symm]

theorem for_a_visible_true_stock_chord_the_childs_remaining_full_rim_is_the_actual_connected_open_arc
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x){k:ℕ}(k2:2≤k)(kn:k<n)
    (visible:Disjoint (openSegment ℝ (x 0) (x k)) (stockPolygonTrace n x)):
    stockPolygonTrace (k+1) (stockCloseActualPrefix x k) \ segment ℝ (x 0) (x k) =
        stockFiniteSegmentChain x k \ {x 0,x k} ∧
    IsPreconnected (stockPolygonTrace (k+1) (stockCloseActualPrefix x k) \ segment ℝ (x 0) (x k)):=by
  have sub:stockFiniteSegmentChain x k⊆stockPolygonTrace n x:=by
    rintro z (rfl|⟨j,jk,side⟩)
    · exact ⟨0,by omega,left_mem_segment _ _ _⟩
    · exact ⟨j,by omega,side⟩
  have eq:stockPolygonTrace (k+1) (stockCloseActualPrefix x k) \ segment ℝ (x 0) (x k)=stockFiniteSegmentChain x k \ {x 0,x k}:=by
    rw [the_literal_trace_of_the_cut_child_is_its_old_edge_chain_plus_the_one_marked_diagonal x k2]
    ext z;constructor
    · rintro ⟨h,no⟩;refine ⟨h.resolve_right no,?_⟩;rintro (rfl|e)
      · exact no (left_mem_segment _ _ _)
      · have eq:z=x k:=e;exact no (eq.symm ▸ right_mem_segment ℝ (x 0) (x k))
    · rintro ⟨h,no⟩;refine ⟨Or.inl h,?_⟩;intro chord
      have n0:x 0≠z:=by rintro rfl;exact no (mem_insert _ _)
      have nk:x k≠z:=by rintro rfl;exact no (mem_insert_of_mem _ rfl)
      exact disjoint_left.mp visible (mem_openSegment_of_ne_left_right n0 nk chord) (sub h)
  exact ⟨eq,eq.symm ▸ the_whole_chain_of_original_polygon_edges_minus_its_two_ends_is_connected x clean k2 kn⟩

/-- Complementary consecutive material subchains of the genuine original polygon meet
in exactly their two ends. This includes the actual last-to-first seam. -/
theorem the_two_cut_material_subchains_have_no_geometric_intersection_beyond_their_shared_marks
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x){k:ℕ}(k2:2≤k)(far:k+2≤n):
    stockFiniteSegmentChain x k ∩ stockFiniteSegmentChain (fun j=>x (k+j)) (n-k)={x 0,x k}:=by
  have old:=clean
  obtain ⟨_,cls,vert,dis,adj,seam⟩:=clean
  ext z;constructor
  · rintro ⟨(rfl|⟨i,ik,on⟩),other⟩
    · exact mem_insert _ _
    · rcases other with eq|⟨j,jk,v⟩
      · exact Or.inr (Set.mem_singleton_iff.mpr (by simpa only [Nat.add_zero] using eq))
      · change z∈segment ℝ (x (k+j)) (x (k+(j+1))) at v
        have v':z∈segment ℝ (x (k+j)) (x ((k+j)+1)):=by simpa only [Nat.add_assoc] using v
        by_cases touch:i+1=k+j
        · have ie:i+1=k:=by omega
          rw [←touch] at v'
          exact Or.inr ((adj i (by omega) z on v').trans (congrArg x ie))
        by_cases wrap:i=0∧(k+j)+1=n
        · obtain ⟨rfl,e⟩:=wrap
          have tail:z∈segment ℝ (x (n-1)) (x n):=by rw [show n-1=k+j by omega,←e];exact v'
          have h:=seam z tail on
          exact Or.inl (h.trans cls.symm)
        · exact False.elim (disjoint_left.mp (dis i (k+j) (by omega) (by omega) (by omega)) on v')
  · rintro (rfl|endV)
    · refine ⟨Or.inl rfl,Or.inr ⟨n-k-1,by omega,?_⟩⟩
      change x 0∈segment ℝ (x (k+(n-k-1))) (x (k+(n-k-1+1)))
      rw [show k+(n-k-1+1)=n by omega,cls];exact right_mem_segment _ _ _
    · have eq:z=x k:=endV;rw [eq]
      exact ⟨(an_entire_finite_original_stock_edge_chain_is_connected_including_both_end_marks x k).2,Or.inl (by simp)⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section

/-- Reverse an actually marked cyclic polygon. The seam starts at the same physical mark;
even its first and last incident edges are preserved as literal closed sets. -/
theorem reading_an_entire_marked_simple_stock_polygon_backwards_preserves_simplicity_and_every_edge
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x):
    let y:=fun i:ℕ=>x (n-i)
    simpleChartDrawing n y ∧ y 0=x 0 ∧
      (∀i:ℕ,i<n → segment ℝ (y i) (y (i+1))=segment ℝ (x (n-(i+1))) (x ((n-(i+1))+1))) ∧
      stockPolygonTrace n y=stockPolygonTrace n x:=by
  dsimp only
  have n3:=clean.1;have cl:=clean.2.1;have di:=clean.2.2.1
  let y:=fun i:ℕ=>x (n-i)
  have ys:y 0=x 0:=by dsimp [y];simpa only [Nat.sub_zero] using cl.symm
  have ye:y n=x 0:=by simp [y]
  have sides(i:ℕ)(iN:i<n):segment ℝ (y i) (y (i+1))=segment ℝ (x (n-(i+1))) (x ((n-(i+1))+1)):=by
    dsimp [y];rw [show n-(i+1)+1=n-i by omega,segment_symm]
  have rev:simpleChartDrawing n y:=by
    refine ⟨n3,ys.trans ye.symm,?_,?_,?_,?_⟩
    · intro i j ij jn
      by_cases zero:i=0
      · subst i;rw [ys];exact di 0 (n-j) (by omega) (by omega)
      · exact (di (n-j) (n-i) (by omega) (by omega)).symm
    · intro i j sep away bound
      rw [sides i (by omega),sides j bound]
      exact (clean.2.2.2.1 (n-(j+1)) (n-(i+1)) (by omega) (by omega) (by omega)).symm
    · intro i bound z first second
      rw [sides i (by omega)] at first
      rw [show i+2=(i+1)+1 by omega,sides (i+1) (by omega)] at second
      let k:=n-(i+2)
      have k1:k+1=n-(i+1):=by dsimp [k];omega
      have k2:k+2=n-(i+1)+1:=by omega
      have second':z∈segment ℝ (x k) (x (k+1)):=second
      have first':z∈segment ℝ (x (k+1)) (x (k+2)):=by rwa [k1,k2]
      have eq:=clean.2.2.2.2.1 k (by dsimp [k];omega) z second' first'
      change z=x (n-(i+1));rwa [←k1]
    · intro z last first
      have last': z∈segment ℝ (y (n-1)) (y ((n-1)+1)):=by simpa only [show n-1+1=n by omega] using last
      rw [sides (n-1) (by omega)] at last'
      rw [sides 0 (by omega)] at first
      have l:z∈segment ℝ (x 0) (x 1):=by simpa only [show n-(n-1+1)=0 by omega,Nat.zero_add] using last'
      have f:z∈segment ℝ (x (n-1)) (x n):=by simpa only [Nat.zero_add,show n-1+1=n by omega] using first
      have e:=clean.2.2.2.2.2 z f l
      rw [ye];exact e.trans cl.symm
  refine ⟨rev,ys,sides,?_⟩
  ext z;constructor
  · rintro ⟨i,hi,on⟩
    refine ⟨n-(i+1),by omega,?_⟩
    rw [←sides i hi];exact on
  · rintro ⟨j,hj,on⟩
    refine ⟨n-(j+1),by omega,?_⟩
    change z∈segment ℝ (y _) (y _)
    rw [sides _ (by omega),show n-(n-(j+1)+1)=j by omega]
    exact on
end
end ActualFoldingGrid
end

end

/- Source component Dec30ActualSimplePolygonGeometricInductionJoinedPage5V1; verified SHA256 ce24cb1580cf1cefbb9e477e9ebeeff790291cd846406c3bd354d8d3d2c4b2a5. -/
section
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section

/-- Turn the two actual halves of a visible material diagonal toward the same endpoints,
rather than supposing that the independently produced child disks have compatible rims. -/
theorem cutting_a_true_simple_stock_polygon_at_a_visible_nonadjacent_mark_yields_two_smaller_simple_rims_meeting_in_the_exact_diagonal
    {n:ℕ}(x:ℕ→Plane)(cx:simpleChartDrawing n x){k:ℕ}(k2:2≤k)(far:k+2≤n)
    (vis:Disjoint (openSegment ℝ (x 0) (x k)) (stockPolygonTrace n x)):
    let r:=fun i:ℕ=>x (n-i)
    let p:=stockCloseActualPrefix x k
    let q:=stockCloseActualPrefix r (n-k)
    simpleChartDrawing (k+1) p ∧ simpleChartDrawing (n-k+1) q ∧
      stockPolygonTrace (k+1) p ∩ stockPolygonTrace (n-k+1) q=segment ℝ (x 0) (x k) ∧
      stockPolygonTrace (k+1) p ∪ stockPolygonTrace (n-k+1) q=stockPolygonTrace n x ∪ segment ℝ (x 0) (x k):=by
  let r:=fun i:ℕ=>x (n-i)
  have old:=cx
  obtain ⟨rc,rs,sides,trace⟩:=reading_an_entire_marked_simple_stock_polygon_backwards_preserves_simplicity_and_every_edge x cx
  have rs':r 0=x 0:=rs;have re:r (n-k)=x k:=by dsimp [r];rw [show n-(n-k)=k by omega]
  have rv:Disjoint (openSegment ℝ (r 0) (r (n-k))) (stockPolygonTrace n r):=by rwa [rs',re,trace]
  have mk {v:ℕ→Plane}(cv:simpleChartDrawing n v){j:ℕ}(j2:2≤j)(jf:j+2≤n)
      (avoid:Disjoint (openSegment ℝ (v 0) (v j)) (stockPolygonTrace n v)):
      simpleChartDrawing (j+1) (stockCloseActualPrefix v j):=by
    apply every_true_visible_diagonal_cut_produces_a_smaller_simple_original_stock_subpolygon v cv j2 jf
    intro i ij
    have su:segment ℝ (v i) (v (i+1))⊆stockPolygonTrace n v:=fun z hz=>⟨i,by omega,hz⟩
    exact avoid.mono_right su
  refine ⟨mk cx k2 far vis,mk rc (by omega) (by omega) rv,?_⟩
  have rest:stockFiniteSegmentChain r (n-k)=stockFiniteSegmentChain (fun j=>x (k+j)) (n-k):=by
    ext z;constructor
    · rintro (eq|⟨i,ii,on⟩)
      · rw [eq,rs'];refine Or.inr ⟨n-k-1,by omega,?_⟩
        change x 0∈segment ℝ (x _) (x _)
        rw [show k+(n-k-1+1)=n by omega,cx.2.1];exact right_mem_segment _ _ _
      · right;refine ⟨n-(i+1)-k,by omega,?_⟩
        rw [sides i (by omega)] at on
        change z∈segment ℝ (x _) (x _)
        simpa only [show k+(n-(i+1)-k)=n-(i+1) by omega,show k+(n-(i+1)-k+1)=n-(i+1)+1 by omega] using on
    · rintro (eq|⟨j,jj,on⟩)
      · have zK:z=x k:=by simpa only [Nat.add_zero] using eq
        rw [zK,←re];exact (an_entire_finite_original_stock_edge_chain_is_connected_including_both_end_marks r _).2
      · right;refine ⟨n-(k+j+1),by omega,?_⟩
        rw [sides _ (by omega)]
        change z∈segment ℝ (x (k+j)) (x (k+(j+1))) at on
        rw [show n-(n-(k+j+1)+1)=k+j by omega]
        simpa only [Nat.add_assoc] using on
  let A:=stockFiniteSegmentChain x k;let B:=stockFiniteSegmentChain (fun j=>x (k+j)) (n-k)
  have oldUnion:A∪ B=stockPolygonTrace n x:=by
    ext z;constructor
    · rintro ((eq|⟨j,jj,on⟩)|(eq|⟨i,ii,on⟩))
      · exact ⟨0,by omega,eq.symm ▸ left_mem_segment _ _ _⟩
      · exact ⟨j,by omega,on⟩
      · exact ⟨k,by omega,by simpa only [eq,Nat.add_zero] using (left_mem_segment ℝ (x k) (x (k+1)))⟩
      · exact ⟨k+i,by omega,by simpa only [Nat.add_assoc] using on⟩
    · rintro ⟨j,jj,on⟩
      by_cases jk:j<k
      · exact Or.inl (Or.inr ⟨j,jk,on⟩)
      · refine Or.inr (Or.inr ⟨j-k,by omega,?_⟩);change z∈segment ℝ (x _) (x _)
        simpa only [show k+(j-k)=j by omega,show k+(j-k+1)=j+1 by omega] using on
  have short:A ∩ B⊆segment ℝ (x 0) (x k):=by
    rw [show A ∩ B={x 0,x k} from the_two_cut_material_subchains_have_no_geometric_intersection_beyond_their_shared_marks x cx k2 far]
    rintro z (rfl|eq)
    · exact left_mem_segment _ _ _
    · have e:z=x k:=eq;rw [e];exact right_mem_segment _ _ _
  change (stockPolygonTrace (k+1) (stockCloseActualPrefix x k) ∩ stockPolygonTrace (n-k+1) (stockCloseActualPrefix r (n-k))=_) ∧ _
  rw [the_literal_trace_of_the_cut_child_is_its_old_edge_chain_plus_the_one_marked_diagonal x k2,
    the_literal_trace_of_the_cut_child_is_its_old_edge_chain_plus_the_one_marked_diagonal r (by omega),rs',re,rest]
  constructor
  · ext z;constructor
    · rintro ⟨a|on,b|on⟩
      · exact short ⟨a,b⟩
      · exact on
      · exact on
      · exact on
    · intro h;exact ⟨Or.inr h,Or.inr h⟩
  · rw [←oldUnion];ext z;change (z∈A∨_)∨(z∈B∨_) ↔ (z∈A∨z∈B)∨_;tauto
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section

/-- The actual support-vertex, collinear-label, diagonal and empty-ear
case selection of a genuine finite simple polygon is independent of
the particular kind of disk chart sought. In particular it applies
to a future finite-affine disk with marked piecewise-affine rim.
It uses only the genuine smaller-child indices and exact unchanged
physical trace. -/
theorem every_genuine_finite_simple_stock_rim_satisfies_every_trace_property_closed_under_actual_triangles_empty_ears_and_visible_diagonal_pasting
    (PropRim:Set Plane→Prop)
    (triangle:∀(x:ℕ→Plane),simpleChartDrawing 3 x → PropRim (stockPolygonTrace 3 x))
    (ear:∀{n:ℕ}(x:ℕ→Plane)(N:4≤n)(clean:simpleChartDrawing n x)(A:AffineBasis (Fin 3) ℝ Plane)
      (a0:A 0=x 0)(a1:A 1=x 1)(a2:A 2=x 2),
      (∀k:ℕ,3≤k → k<n → x k∉convexHull ℝ (range A)) →
      PropRim (stockPolygonTrace (n-1) (deleteFirstStockEarTip x)) → PropRim (stockPolygonTrace n x))
    (glue:∀(n:ℕ)(x:ℕ→Plane)(cx:simpleChartDrawing n x)(k:ℕ),2≤k → k+2≤n →
       ∀(F G:Plane→L[ℝ]ℝ)(v:Plane),F v=1 → (∀i:ℕ,i<n → F (x i)≤F (x 0)) →
       F (x k) < F (x 0) → G (x k)=G (x 0) → G (x 0) < G (x 1) → G (x (n-1)) < G (x 0) →
       Disjoint (openSegment ℝ (x 0) (x k)) (stockPolygonTrace n x) →
       PropRim (stockPolygonTrace (k+1) (stockCloseActualPrefix x k)) →
       PropRim (stockPolygonTrace (n-k+1) (stockCloseActualPrefix (fun i=>x (n-i)) (n-k))) →
       PropRim (stockPolygonTrace n x)):
    ∀(n:ℕ)(x:ℕ→Plane),simpleChartDrawing n x → PropRim (stockPolygonTrace n x):=by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x cx
    have n3:=cx.1
    by_cases three:n=3
    · subst n
      exact triangle x cx
    have N:4≤n:=by omega
    obtain ⟨y,cy,same,F,v,unit,strict⟩:=every_finite_original_simple_stock_polygon_has_a_cyclic_presentation_with_a_strict_support_vertex x cx
    rw [←same]
    by_cases flat:Collinear ℝ ({y 0,y 1,y 2}:Set Plane)
    · obtain ⟨sm,ss⟩:=erasing_a_collinear_consecutive_mark_of_any_genuine_stock_rim_preserves_its_whole_simple_trace y N cy flat
      rw [←ss];exact ih _ (by omega) _ sm
    let j:Fin 3→Plane:=![y 0,y 1,y 2]
    have ai:AffineIndependent ℝ j:=affineIndependent_iff_not_collinear_set.mpr flat
    have top:affineSpan ℝ (range j)=⊤:=ai.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [OMA.S_mo_395834.Plane,finrank_euclideanSpace_fin])
    let A:AffineBasis (Fin 3) ℝ Plane:=⟨j,ai,top⟩
    by_cases interiorMark:∃k:ℕ,3≤k ∧ k<n ∧ y k∈convexHull ℝ (range A)
    · obtain ⟨k,lo,hi,G,tan,neg,pos,free⟩:=a_nonempty_true_exposed_stock_triangle_has_a_visible_whole_loop_diagonal_with_two_strict_original_edge_banks y cy A rfl rfl rfl interiorMark
      let z:= fun i:ℕ=>y ((1+i)%n)
      obtain ⟨cz,tr⟩:=arbitrary_cyclic_start_of_a_genuine_simple_stock_rim_keeps_both_its_real_trace_and_simplicity y cy 1
      have z0:z 0=y 1:=by simp [z,Nat.mod_eq_of_lt (by omega:1<n)]
      have z1:z 1=y 2:=by simp [z,Nat.mod_eq_of_lt (by omega:2<n)]
      have zL:z (n-1)=y 0:=by simp [z,show 1+(n-1)=n by omega]
      have zk:z (k-1)=y k:=by simp [z,show 1+(k-1)=k by omega,Nat.mod_eq_of_lt hi]
      have cz':simpleChartDrawing n z:=cz
      have vis:Disjoint (openSegment ℝ (z 0) (z (k-1))) (stockPolygonTrace n z):=by rwa [z0,zk,tr]
      have children:=cutting_a_true_simple_stock_polygon_at_a_visible_nonadjacent_mark_yields_two_smaller_simple_rims_meeting_in_the_exact_diagonal z cz' (k:=k-1) (by omega) (by omega) vis
      have fm(i:ℕ)(b:i<n):F (z i)≤F (z 0):=by
        rw [z0];change F (y ((1+i)%n))≤_
        by_cases e:(1+i)%n=1
        · rw [e]
        · exact (strict _ (Nat.mod_lt _ (by omega)) e).le
      rw [←tr]
      apply glue n z cz' (k-1) (by omega) (by omega) F G v unit fm
        (by rw [zk,z0];exact strict k hi (by omega)) (by rwa [zk,z0])
        (by rwa [z0,z1]) (by rwa [zL,z0]) vis
      · exact ih _ (by omega) _ children.1
      · exact ih _ (by omega) _ children.2.1
    · push_neg at interiorMark
      have short:=deleting_a_true_vertex_empty_nonflat_ear_gives_a_smaller_genuine_simple_stock_polygon_without_any_ambient_filling_hypothesis y N cy A rfl rfl rfl interiorMark
      exact ear y N cy A rfl rfl rfl interiorMark (ih _ (by omega) _ short)
end
end ActualFoldingGrid
end

end

/- Source component Dec30RecoveredExactGeometricEarCutSourceBlockFromInc78V2; verified SHA256 e79e43828ade10a08b8b4237ff437ce7aee442c1abe45ce530d4211ec51bd039. -/
section
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
theorem stockPhysicalSegmentCompact(p q:Plane):IsCompact (segment ℝ p q):=by
  rw [segment_eq_image'];apply isCompact_Icc.image;fun_prop
def stockOutwardRay (p v:Plane):Set Plane:=(fun t:ℝ=>p+t • (v-p)) '' Ici 0
theorem stockOutwardRay_closed_and_convex (p v:Plane):IsClosed (stockOutwardRay p v) ∧ Convex ℝ (stockOutwardRay p v):=by
  constructor
  · have eq:stockOutwardRay p v=(Homeomorph.addLeft p) '' ((fun t:ℝ=>t • (v-p)) '' Ici 0):=by rw [Set.image_image] <;> rfl
    rw [eq];exact (Homeomorph.addLeft p).isClosedMap _ (isClosedMap_smul_left (𝕜:=ℝ) (v-p) _ isClosed_Ici)
  · have eq:stockOutwardRay p v=(AffineMap.lineMap (k:=ℝ) p v) '' Ici 0:=by
      unfold stockOutwardRay;congr 1;funext t;rw [AffineMap.lineMap_apply_module'];abel
    rw [eq];exact (convex_Ici (𝕜:=ℝ) (0:ℝ)).affine_image _
/-- An empty triangular ear meeting a further straight side only at its first endpoint has a strict separator away from the contact. Unlike separating whole closed edges from the closed triangle, this statement does not discard legitimate contacts with the retained rim. -/
theorem one_nonoverlapping_incident_polygon_edge_gives_a_strict_line_certificate_with_correct_touching_endpoint
    (p q b v:Plane)(vp:v≠p)(nondeg:p∉ segment ℝ q b)
    (touch:∀z∈segment ℝ p v,z∈convexHull ℝ ({p,q,b}:Set Plane) → z=p):
    ∃L:Plane→L[ℝ]ℝ,L q< L p ∧ L b< L p ∧ L p≤ L v:=by
  let D:=convexHull ℝ ({p,q,b}:Set Plane)
  have pd:p∈D:=subset_convexHull _ _ (by simp)
  have qd:q∈D:=subset_convexHull _ _ (by simp)
  have bd:b∈D:=subset_convexHull _ _ (by simp)
  have inner:segment ℝ q b⊆D:=(convex_convexHull ℝ _).segment_subset qd bd
  have far:Disjoint (segment ℝ q b) (stockOutwardRay p v):=by
    apply disjoint_left.mpr;intro z front ray
    obtain ⟨t,t0,read⟩:=ray
    by_cases small:t≤1
    · have h:z∈segment ℝ p v:=by rw [segment_eq_image'];exact ⟨t,⟨t0,small⟩,read⟩
      exact nondeg (touch z h (inner front) ▸ front)
    · have tp:0<t:=lt_trans zero_lt_one (lt_of_not_ge small)
      have recip:t⁻¹∈Icc (0:ℝ) 1:=⟨inv_nonneg.mpr tp.le,(inv_le_one₀ tp).mpr (le_of_not_ge small)⟩
      have inside:v∈segment ℝ p z:=by
        rw [segment_eq_image'];refine ⟨t⁻¹,recip,?_⟩
        change p+t⁻¹ • (z-p)=v
        change p+t • (v-p)=z at read
        rw [←read,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ tp.ne',one_smul];abel
      exact vp (touch v (right_mem_segment ℝ p v) ((convex_convexHull ℝ _).segment_subset pd (inner front) inside))
  obtain ⟨closed,cv⟩:=stockOutwardRay_closed_and_convex p v
  obtain ⟨L,h,k,below,hk,above⟩:=geometric_hahn_banach_compact_closed (convex_segment (𝕜:=ℝ) q b) (stockPhysicalSegmentCompact q b) cv closed far
  have above0:k< L p:=above _ (show p∈stockOutwardRay p v from ⟨(0:ℝ),show (0:ℝ)≤0 from le_rfl,by simp⟩)
  refine ⟨L,(below q (left_mem_segment ℝ q b)).trans (hk.trans above0),(below b (right_mem_segment ℝ q b)).trans (hk.trans above0),?_⟩
  by_contra! less
  let t:ℝ:=(L p-k)/(L p-L v)+1
  have gap:0< L p-L v:=sub_pos.mpr less
  have t0:0≤t:=by dsimp [t];positivity
  have contra:k< L (p+t • (v-p)):=above _ (show p+t • (v-p)∈stockOutwardRay p v from ⟨t,t0,rfl⟩)
  simp only [map_add,map_smul,map_sub,smul_eq_mul] at contra
  have prod:t*(L p-L v)=L p-k+(L p-L v):=by dsimp [t];field_simp [gap.ne'] <;> ring
  nlinarith
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- All disjoint nonincident polygon edges admit strict cut tests; the case of contact at an ear endpoint is handled by the preceding ray separator. -/
theorem one_disjoint_remaining_original_polygon_edge_has_a_single_strict_cut_for_the_whole_ear_triangle
    (p q b u v:Plane)(apart:Disjoint (convexHull ℝ ({p,q,b}:Set Plane)) (segment ℝ u v)):
    ∃(L:Plane→L[ℝ]ℝ)(h:ℝ),L p< h ∧ L q< h ∧ L b< h ∧ h< L u ∧ h< L v:=by
  have finite:({p,q,b}:Set Plane).Finite:=by simp
  obtain ⟨L,h,k,lo,hk,hi⟩:=geometric_hahn_banach_compact_closed (convex_convexHull ℝ _) (finite.isCompact_convexHull ℝ) (convex_segment (𝕜:=ℝ) u v) (stockPhysicalSegmentCompact u v).isClosed apart
  refine ⟨L,h,lo p (subset_convexHull ℝ _ (by simp)),lo q (subset_convexHull ℝ _ (by simp)),lo b (subset_convexHull ℝ _ (by simp)),hk.trans (hi u (left_mem_segment ℝ u v)),hk.trans (hi v (right_mem_segment ℝ u v))⟩
/-- Each of the two ends of the retained chord is strictly exposed relative to both interior move centers. The expression for its original center only needs to be a genuine interior chord fraction. -/
theorem moving_a_genuine_interior_chord_point_and_its_ear_apex_leaves_a_strict_supporting_line_at_one_chord_end
    (p q b:Plane)(nondeg:p∉ segment ℝ q b){t:ℝ}(tp:0<t)(tu:t≤1):
    ∃L:Plane→L[ℝ]ℝ,L q< L p ∧ L b< L p ∧ L (p+t • (q-p))< L p ∧ ∃v,L v=1:=by
  obtain ⟨L,h,below,above⟩:=geometric_hahn_banach_closed_point (convex_segment (𝕜:=ℝ) q b) (stockPhysicalSegmentCompact q b).isClosed nondeg
  have qlt: L q< L p:=(below q (left_mem_segment ℝ q b)).trans above
  have blt: L b< L p:=(below b (right_mem_segment ℝ q b)).trans above
  refine ⟨L,qlt,blt,?_,?_⟩
  · simp only [map_add,map_smul,map_sub,smul_eq_mul];nlinarith [mul_neg_of_pos_of_neg tp (sub_neg.mpr qlt)]
  · have dif:L (p-q)≠0:=by rw [map_sub];exact sub_ne_zero.mpr qlt.ne'
    refine ⟨(L (p-q))⁻¹ • (p-q),?_⟩;rw [map_smul,smul_eq_mul,inv_mul_cancel₀ dif]
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
def stockEarTriangle (p q b:Plane):Set Plane:=convexHull ℝ ({p,q,b}:Set Plane)
def stockOutsideEdgeTouchesOnlyTheMarkedEarEnd (p q b u v:Plane):Prop:=
  ∃w:Plane,w≠p ∧ ((u=p ∧ v=w) ∨ (v=p ∧ u=w)) ∧ ∀z∈segment ℝ p w,z∈stockEarTriangle p q b → z=p
def stockEarRankOneCut (p q b u v:Plane)(L:Plane→L[ℝ]ℝ)(h:ℝ):Prop:=
  L p≤ h ∧ L q≤ h ∧ L b< h ∧ L (midpoint ℝ p q)< h ∧ h≤ L u ∧ h≤ L v ∧ ∃v,L v=1
theorem a_strict_comparison_at_two_physical_vertices_makes_the_cut_normal_surjective
    (L:Plane→L[ℝ]ℝ){p q:Plane}(d:L p< L q):∃v,L v=1:=by
  have inv:L (q-p)≠0:=by rw [map_sub];exact sub_ne_zero.mpr d.ne'
  exact ⟨(L (q-p))⁻¹ • (q-p),by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ inv]⟩
theorem the_literal_stock_midpoint_satisfies_every_strict_or_half_strict_chord_cut
    (L:Plane→L[ℝ]ℝ)(p q:Plane)(h:ℝ)(pp:L p≤ h)(qq:L q≤ h)(strict:L p< h ∨ L q< h):L (midpoint ℝ p q)< h:=by
  have e:L (midpoint ℝ p q)=(L p+L q)/2:=by rw [midpoint_eq_smul_add,map_smul,map_add,smul_eq_mul,invOf_eq_inv];ring
  rw [e];rcases strict with hp|hq <;> linarith
theorem an_incident_untouched_edge_of_a_genuine_empty_ear_has_all_required_endpoint_inequalities
    (p q b u v:Plane)(nondeg:p∉ segment ℝ q b)(left:stockOutsideEdgeTouchesOnlyTheMarkedEarEnd p q b u v):
    ∃L h,stockEarRankOneCut p q b u v L h:=by
  obtain ⟨w,wp,ends,touch⟩:=left
  obtain ⟨L,qq,bb,ww⟩:=one_nonoverlapping_incident_polygon_edge_gives_a_strict_line_certificate_with_correct_touching_endpoint p q b w wp nondeg touch
  have mid:=the_literal_stock_midpoint_satisfies_every_strict_or_half_strict_chord_cut L p q (L p) le_rfl qq.le (Or.inr qq)
  have init:=a_strict_comparison_at_two_physical_vertices_makes_the_cut_normal_surjective L qq
  refine ⟨L,L p,le_rfl,qq.le,bb,mid,?_⟩
  rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨le_rfl,ww,init⟩
  · exact ⟨ww,le_rfl,init⟩
theorem all_edges_of_any_genuinely_empty_triangular_ear_admit_finite_independently_checkable_endpoint_cuts
    (p q b:Plane)(np:p∉ segment ℝ q b)(nq:q∉ segment ℝ p b)(u v:Plane)
    (edge:Disjoint (stockEarTriangle p q b) (segment ℝ u v) ∨ stockOutsideEdgeTouchesOnlyTheMarkedEarEnd p q b u v ∨ stockOutsideEdgeTouchesOnlyTheMarkedEarEnd q p b u v):
    ∃L h,stockEarRankOneCut p q b u v L h:=by
  rcases edge with sep|left|right
  · obtain ⟨L,h,pl,ql,bl,ul,vl⟩:=one_disjoint_remaining_original_polygon_edge_has_a_single_strict_cut_for_the_whole_ear_triangle p q b u v sep
    exact ⟨L,h,pl.le,ql.le,bl,the_literal_stock_midpoint_satisfies_every_strict_or_half_strict_chord_cut L p q h pl.le ql.le (Or.inl pl),
      ul.le,vl.le,a_strict_comparison_at_two_physical_vertices_makes_the_cut_normal_surjective L (pl.trans ul)⟩
  · exact an_incident_untouched_edge_of_a_genuine_empty_ear_has_all_required_endpoint_inequalities p q b u v np left
  · obtain ⟨L,h,ql,pl,bl,md,ul,vl,nonzero⟩:=an_incident_untouched_edge_of_a_genuine_empty_ear_has_all_required_endpoint_inequalities q p b u v nq right
    exact ⟨L,h,pl,ql,bl,by rwa [midpoint_comm] at md,ul,vl,nonzero⟩
end
end ActualFoldingGrid
end

namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Topology
noncomputable section
def stockSquareCoordinates:Plane ≃ₜ ℝ×ℝ where
  toFun x:=(x 0,x 1)
  invFun x:=!₂[x.1,x.2]
  left_inv x:=by ext i;fin_cases i <;>rfl
  right_inv x:=by rfl
  continuous_toFun:=by fun_prop
  continuous_invFun:=by change Continuous (fun z:ℝ×ℝ=>WithLp.toLp 2 ![z.1,z.2]);fun_prop
end
end ActualFoldingGrid

namespace GenuineControlledDiskTaming
open OMA.S_mo_395834
noncomputable section
def originalStockPairLinearEquiv:Plane≃ₗ[ℝ](ℝ×ℝ) where
 toFun:=ActualFoldingGrid.stockSquareCoordinates
 invFun:=ActualFoldingGrid.stockSquareCoordinates.symm
 left_inv:=ActualFoldingGrid.stockSquareCoordinates.symm_apply_apply
 right_inv:=ActualFoldingGrid.stockSquareCoordinates.apply_symm_apply
 map_add' x y:=rfl
 map_smul' t x:=rfl
end
end GenuineControlledDiskTaming

end

/- Source component Dec30ActualFullFilledPolygonChildTopologyRecoveredJoinedV1; verified SHA256 ecbf8491abebc99736794fcdcd802d7da3e2e51b1891881655215edd4230b86b. -/
section
section
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
abbrev stockPlaneUnitDisk:=↥(closedBall (0:Plane) 1)
end
end ActualFoldingGrid

end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
theorem an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier
    (K:Set Plane)(H:↥(closedBall (0:Plane) 1) ≃ₜ K)
    (rim:∀x,(H x).val∈frontier K ↔ x.val∈sphere (0:Plane) 1):
    IsCompact K ∧ IsPreconnected K ∧ IsConnected (frontier K):=by
  have cb:IsPreconnected (closedBall (0:Plane) 1):=(convex_closedBall _ _).isPreconnected
  have rank:1<Module.rank ℝ Plane:=Module.one_lt_rank_of_one_lt_finrank (by simp [OMA.S_mo_395834.Plane,finrank_euclideanSpace_fin])
  have sb:IsConnected (sphere (0:Plane) 1):=isConnected_sphere rank 0 (by norm_num)
  letI : PreconnectedSpace ↥(closedBall (0:Plane) 1):=isPreconnected_iff_preconnectedSpace.mp cb
  letI : ConnectedSpace ↥(sphere (0:Plane) 1):=isConnected_iff_connectedSpace.mp sb
  let f:C(↥(closedBall (0:Plane) 1),Plane):=⟨fun x=>(H x).val,continuous_subtype_val.comp H.continuous⟩
  have fr:range f=K:=by
    ext x;constructor
    · rintro ⟨y,rfl⟩;exact (H y).property
    · intro hx;refine ⟨H.symm ⟨x,hx⟩,?_⟩;change (H (H.symm _)).val=x;rw [H.apply_symm_apply]
  have cp:IsCompact K:=fr ▸ isCompact_range f.continuous
  have conn:IsPreconnected K:=fr ▸ isPreconnected_range f.continuous
  let j:C(↥(sphere (0:Plane) 1),↥(closedBall (0:Plane) 1)):=⟨fun x=>⟨x.val,sphere_subset_closedBall x.property⟩,continuous_subtype_val.subtype_mk _⟩
  have cr:range (f.comp j)=frontier K:=by
    ext x;constructor
    · rintro ⟨y,rfl⟩;exact (rim _).mpr y.property
    · intro hx;have kin:x∈K:=cp.isClosed.closure_eq ▸ hx.1
      let z:=H.symm ⟨x,kin⟩
      have eq:H z=⟨x,kin⟩:=H.apply_symm_apply _
      have zs:z.val∈sphere (0:Plane) 1:=(rim z).mp (by rw [eq];exact hx)
      refine ⟨⟨z.val,zs⟩,?_⟩
      change (H z).val=x;rw [eq]
  exact ⟨cp,conn,cr ▸ isConnected_range (f.comp j).continuous⟩
end
end ActualFoldingGrid

end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
theorem every_intrinsic_bounded_marked_stock_disk_is_the_closure_of_its_connected_planar_interior
    {K:Set Plane}(H:stockPlaneUnitDisk ≃ₜ K)
    (rim:∀x,(H x).val∈frontier K ↔ x.val∈sphere (0:Plane) 1):
    IsPreconnected (interior K) ∧ closure (interior K)=K:=by
  let V:=ball (0:Plane) 1
  let B:Set stockPlaneUnitDisk:=Subtype.val ⁻¹' V
  let f:C(stockPlaneUnitDisk,Plane):=⟨fun x=>(H x).val,continuous_subtype_val.comp H.continuous⟩
  have law(x:stockPlaneUnitDisk):f x∈interior K ↔ x.val∈V:=by
    let y:=H x
    have mem:(H x).val∈K:=(H x).property
    have border:(H x).val∈frontier K ↔ ¬ (H x).val∈interior K:=by
      constructor
      · exact fun h=>h.2
      · exact fun n=>⟨subset_closure mem,n⟩
    have bound:dist x.val 0≤1:=mem_closedBall.mp x.property
    change (H x).val∈interior K ↔ dist x.val 0<1
    have eq:¬(H x).val∈interior K ↔ dist x.val 0=1:=border.symm.trans ((rim x).trans mem_sphere)
    constructor
    · intro hi;exact lt_of_le_of_ne bound (fun e=>(eq.mpr e) hi)
    · intro lt;by_contra nope;exact lt.ne (eq.mp nope)
  have fB:f '' B=interior K:=by
    ext x;constructor
    · rintro ⟨z,zm,rfl⟩;exact (law z).mpr zm
    · intro h;let z:=H.symm ⟨x,interior_subset h⟩;have eq:f z=x:=congrArg Subtype.val (H.apply_symm_apply _)
      exact ⟨z,(law z).mp (eq ▸ h),eq⟩
  have vb:Subtype.val '' B=V:=by
    ext x;constructor
    · rintro ⟨y,ym,rfl⟩;exact ym
    · intro hm;exact ⟨⟨x,ball_subset_closedBall hm⟩,hm,rfl⟩
  have pre:IsPreconnected B:=by
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp (vb.symm ▸ (convex_ball (0:Plane) (1:ℝ)).isPreconnected)
  have all(x:stockPlaneUnitDisk):x∈closure B:=by
    apply closure_subtype.mpr
    rw [vb];change x.val∈closure (ball (0:Plane) 1)
    rw [closure_ball (0:Plane) (by norm_num : (0:ℝ)<1).ne'];exact x.property
  have closed:IsClosed K:=(an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ H rim).1.isClosed
  refine ⟨fB ▸ pre.image _ f.continuous.continuousOn,Subset.antisymm (closure_minimal interior_subset closed) ?_⟩
  intro x hx;let y:=H.symm ⟨x,hx⟩
  have equal:f y=x:=congrArg Subtype.val (H.apply_symm_apply _)
  have inside:f y∈closure (f '' B):=image_closure_subset_closure_image f.continuous ⟨y,all y,rfl⟩
  rwa [equal,fB] at inside
end
end ActualFoldingGrid

end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
theorem connected_material_chart_set_missing_a_closed_rim_lies_on_one_side
    {X:Type*}[TopologicalSpace X]{A K:Set X}(ac:IsPreconnected A)(kc:IsClosed K)(miss:Disjoint A (frontier K)):
    A ⊆ interior K ∨ A ⊆ Kᶜ:=by
  apply IsPreconnected.subset_or_subset isOpen_interior kc.isOpen_compl (Set.disjoint_left.mpr fun _ h n=>n (interior_subset h)) _ ac
  intro x hx;by_cases inside:x∈K
  · left;by_contra no
    apply Set.disjoint_left.mp miss hx
    exact ⟨subset_closure inside,no⟩
  · exact Or.inr inside
end
end ActualFoldingGrid

end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
theorem every_interior_material_chart_point_admits_a_strictly_higher_point_of_the_same_carrier
    (L:Plane→L[ℝ]ℝ)(v:Plane)(unit:L v=1){K:Set Plane}{x:Plane}(mem:x∈interior K):
    ∃y∈K,L x<L y:=by
  obtain ⟨r,rp,ballIn⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp mem)
  let t:=r/(2*(1+‖v‖))
  have dn:0<2*(1+‖v‖):=by positivity
  have tp:0<t:=div_pos rp dn
  have small:t*‖v‖<r:=by
    dsimp [t];rw [div_mul_eq_mul_div,div_lt_iff₀ dn];nlinarith [mul_nonneg rp.le (norm_nonneg v)]
  let y:=x+t • v
  refine ⟨y,ballIn ?_,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm];simpa [y,norm_smul,Real.norm_eq_abs,abs_of_pos tp] using small
  · change L x<L (x+t • v);rw [map_add,map_smul,unit];simpa using tp
theorem on_any_nonempty_compact_planar_disk_a_linear_maximum_is_realized_at_an_actual_boundary_point
    (L:Plane→L[ℝ]ℝ)(v:Plane)(unit:L v=1){K:Set Plane}(cp:IsCompact K)(ne:K.Nonempty):
    ∃x∈frontier K,∀y∈K,L y≤ L x:=by
  obtain ⟨x,xm,optimal⟩:=cp.exists_isMaxOn ne L.continuous.continuousOn
  refine ⟨x,⟨subset_closure xm,?_⟩,fun y ym=>optimal ym⟩
  intro hi
  obtain ⟨y,ym,gt⟩:=every_interior_material_chart_point_admits_a_strictly_higher_point_of_the_same_carrier L v unit hi
  exact gt.not_ge (optimal ym)
end
end ActualFoldingGrid

end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section

/-- Two original polygonal cycles share a diagonal. If the rest of each cycle is one
connected arc with a point genuinely outside the other filling, the closed two-dimensional
cells meet exactly in that diagonal. No control of either unbounded complement is needed. -/
theorem two_bounded_stock_fillings_join_only_across_their_actual_common_marked_chord
    {X:Type*}[TopologicalSpace X](K L D:Set X)(kc:IsClosed K)(lc:IsClosed L)
    (kd:D⊆frontier K)(ld:D⊆frontier L)(cuts:frontier K∩frontier L⊆D)
    (ak:IsPreconnected (frontier K \ D))(al:IsPreconnected (frontier L \ D))
    (ek:∃x∈frontier K \ D,x∉L)(el:∃x∈frontier L \ D,x∉K)
    (ik:IsPreconnected (interior K))(dense:K⊆closure (interior K)):
    K ∩ L = D:=by
  have kin:frontier K⊆K:=by intro x h;exact kc.closure_eq ▸ h.1
  have lin:frontier L⊆L:=by intro x h;exact lc.closure_eq ▸ h.1
  have side {A B:Set X}(ac:IsPreconnected A)(bc:IsClosed B)(di:Disjoint A (frontier B))
      (out:∃x∈A,x∉B):A⊆Bᶜ:=by
    rcases connected_material_chart_set_missing_a_closed_rim_lies_on_one_side ac bc di with inn|ext
    · obtain ⟨x,xa,xb⟩:=out;exact False.elim (xb (interior_subset (inn xa)))
    · exact ext
  have kOut:frontier K \ D⊆Lᶜ:=side ak lc (disjoint_left.mpr fun _ x y=>x.2 (cuts ⟨x.1,y⟩)) ek
  have lOut:frontier L \ D⊆Kᶜ:=side al kc (disjoint_left.mpr fun _ x y=>x.2 (cuts ⟨y,x.1⟩)) el
  have miss:Disjoint (interior K) (frontier L):=by
    apply disjoint_left.mpr
    intro x h b
    by_cases d:x∈D
    · exact (kd d).2 h
    · exact (lOut ⟨b,d⟩) (interior_subset h)
  have no:interior K⊆Lᶜ:=by
    rcases connected_material_chart_set_missing_a_closed_rim_lies_on_one_side ik lc miss with inn|out
    · have sub:K⊆L:=dense.trans (closure_minimal (inn.trans interior_subset) lc)
      obtain ⟨x,xf,xo⟩:=ek;exact False.elim (xo (sub (kin xf.1)))
    · exact out
  apply Subset.antisymm
  · intro x hx;by_contra d
    by_cases inn:x∈interior K
    · exact (no inn) hx.2
    · exact (kOut ⟨⟨subset_closure hx.1,inn⟩,d⟩) hx.2
  · intro x d;exact ⟨kin (kd d),lin (ld d)⟩

/-- A connected physical wedge cut by an exposed vertex misses an entire filled cell whenever
it misses its rim and rises strictly above the support height at even one genuine point. -/
theorem a_material_sector_containing_any_point_above_the_whole_marked_rim_misses_the_filled_disk
    (F:Plane→L[ℝ]ℝ)(v:Plane)(un:F v=1)(K W:Set Plane)(cp:IsCompact K)(ne:K.Nonempty)
    (conn:IsPreconnected W)(away:Disjoint W (frontier K))(c:ℝ)
    (all:∀y∈frontier K,F y≤c)(rise:∃x∈W,c<F x):W⊆Kᶜ:=by
  obtain ⟨y,yb,mx⟩:=on_any_nonempty_compact_planar_disk_a_linear_maximum_is_realized_at_an_actual_boundary_point F v un cp ne
  rcases connected_material_chart_set_missing_a_closed_rim_lies_on_one_side conn cp.isClosed away with sin|sout
  · obtain ⟨x,xw,gt⟩:=rise
    exact False.elim (gt.not_ge ((mx _ (interior_subset (sin xw))).trans (all _ yb)))
  · exact sout
end
end ActualFoldingGrid


end

end

section
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section

/-- At every small scale a ray has a true marked source point, not just a limiting
direction. We keep t strictly between zero and one for the original edge. -/
theorem one_small_positive_stock_step_lies_in_the_ball_for_every_physical_direction
    (b u:Plane){r:ℝ}(rp:0<r):∃t:ℝ,0<t ∧ t<1 ∧ b+t • u∈ball b r:=by
  let t:=min (1/2:ℝ) (r/(2*(1+‖u‖)))
  have den:0<2*(1+‖u‖):=by positivity
  have small:r/(2*(1+‖u‖))*‖u‖<r:=by
    rw [div_mul_eq_mul_div,div_lt_iff₀ den];nlinarith [mul_nonneg rp.le (norm_nonneg u)]
  have tp:0<t:=lt_min (by norm_num) (div_pos rp den)
  refine ⟨t,tp,(min_le_left _ _).trans_lt (by norm_num),?_⟩
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos tp]
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg u)).trans_lt small

/-- Opposite to a physical exterior-support ray there are points strictly higher than the
entire polygon and strictly below its cut-normal in EVERY neighborhood of that endpoint. -/
theorem both_sides_of_an_inward_diagonal_reach_above_its_outer_endpoint_arbitrarily_close
    (F G:Plane→L[ℝ]ℝ)(b d q:Plane)(fall:F d<F b)(tangent:G d=G b)(left:G q<G b)
    {r:ℝ}(rp:0<r):∃x∈ball b r,G x<G b ∧ F b<F x:=by
  let h:=F b-F d
  have hp:0<h:=sub_pos.mpr fall
  let u:=h⁻¹ • (b-d)
  have fu:F u=1:=by dsimp [u];rw [map_smul,map_sub];change h⁻¹*h=1;exact inv_mul_cancel₀ hp.ne'
  have gu:G u=0:=by simp [u,map_sub,tangent]
  let z:=q-b + (1+|F (q-b)|) • u
  have fz:0<F z:=by simp only [z,map_add,map_smul,smul_eq_mul,fu,mul_one];linarith [neg_abs_le (F (q-b))]
  have gz:G z<0:=by simp only [z,map_add,map_smul,gu,smul_zero,add_zero,map_sub];linarith
  obtain ⟨t,tp,_,inside⟩:=one_small_positive_stock_step_lies_in_the_ball_for_every_physical_direction b z rp
  refine ⟨b+t • z,inside,?_,?_⟩ <;> simp only [map_add,map_smul,smul_eq_mul]
  · linarith only [mul_neg_of_pos_of_neg tp gz]
  · linarith only [mul_pos tp fz]

/-- At a strict support vertex b of the actual stock cycle, if the only nearby rim lies
on the nonnegative side of its visible diagonal, a true initial point of the *opposite*
original outgoing edge bq is outside the entire bounded disk filling. -/
theorem real_edge_leaving_on_the_other_side_of_an_exposed_stock_chord_has_an_exterior_witness
    (F G:Plane→L[ℝ]ℝ)(u:Plane)(unit:F u=1)(K:Set Plane)(cp:IsCompact K)(ne:K.Nonempty)
    (b d q:Plane)(fall:F d<F b)(tangent:G d=G b)(left:G q<G b)
    (maxi:∀y∈frontier K,F y≤F b){r:ℝ}(rp:0<r)
    (side:∀y∈frontier K,y∈ball b r → G b≤G y):
    ∃t:ℝ,0<t ∧ t<1 ∧ b+t • (q-b)∈ball b r ∧ b+t • (q-b)∉K:=by
  let W:Set Plane:=ball b r∩{x|G x<G b}
  have conn:IsPreconnected W:=((convex_ball b r).inter (convex_halfSpace_lt G.toLinearMap.isLinear (G b))).isPreconnected
  have away:Disjoint W (frontier K):=disjoint_left.mpr fun y w fr=>w.2.not_ge (side y fr w.1)
  obtain ⟨x,xb,xg,xf⟩:=both_sides_of_an_inward_diagonal_reach_above_its_outer_endpoint_arbitrarily_close F G b d q fall tangent left rp
  have empty:=a_material_sector_containing_any_point_above_the_whole_marked_rim_misses_the_filled_disk F u unit K W cp ne conn away (F b) maxi ⟨x,⟨xb,xg⟩,xf⟩
  obtain ⟨t,tp,tl,small⟩:=one_small_positive_stock_step_lies_in_the_ball_for_every_physical_direction b (q-b) rp
  refine ⟨t,tp,tl,small,empty ⟨small,?_⟩⟩
  change G (b+t • (q-b))<G b
  simp only [map_add,map_smul,map_sub,smul_eq_mul]
  linarith only [mul_neg_of_pos_of_neg tp (sub_neg.mpr left)]
end
end ActualFoldingGrid


end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section

/-- Only the two actual incident material edges occur sufficiently near the marked vertex
of a genuine simple polygon. No angle bound or generic position is assumed. -/
theorem around_an_original_stock_mark_the_entire_geometric_rim_is_only_its_two_incident_straight_sides
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x):
    ∃r:ℝ,0<r ∧ ∀y∈ball (x 0) r,y∈stockPolygonTrace n x →
      y∈segment ℝ (x 0) (x 1) ∨ y∈segment ℝ (x (n-1)) (x 0):=by
  let edge:=fun j:ℕ=>segment ℝ (x j) (x (j+1))
  have ev:∀ᶠ y in 𝓝 (x 0),∀j:Fin n,0<j.val → j.val+1<n → y∉edge j.val:=by
    rw [Filter.eventually_all]
    intro j
    by_cases active:0<j.val ∧ j.val+1<n
    · have off:x 0∉edge j.val:=by
        intro hit;have inc:=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x clean (k:=0) (j:=j.val) (by have h:=clean.1;omega) j.isLt hit
        omega
      have nb:(edge j.val)ᶜ∈𝓝 (x 0):=(stockPhysicalSegmentCompact (x j.val) (x (j.val+1))).isClosed.isOpen_compl.mem_nhds off
      filter_upwards [nb] with y yh using fun _ _=>yh
    · exact Eventually.of_forall (fun _ a b=>False.elim (active ⟨a,b⟩))
  obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp ev
  refine ⟨r,rp,?_⟩;intro y byR hit
  obtain ⟨j,jn,side⟩:=hit
  by_cases first:j=0
  · subst j;exact Or.inl side
  by_cases last:j+1=n
  · right;simpa only [show n-1=j by omega,show j+1=n by omega,←clean.2.1] using side
  · exact False.elim (sub byR ⟨j,jn⟩ (show 0<j by omega) (show j+1<n by omega) side)

theorem a_genuine_exposed_true_polygon_vertex_on_a_cut_has_a_physical_outside_mark_on_the_opposite_edge
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x)(K:Set Plane)(cp:IsCompact K)(ne:K.Nonempty)
    (trace:frontier K=stockPolygonTrace n x)(F G:Plane→L[ℝ]ℝ)(v:Plane)(unit:F v=1)
    (support:∀i:ℕ,i<n → F (x i)≤F (x 0))
    (d q:Plane)(inward:F d<F (x 0))(parallel:G d=G (x 0))(other:G q<G (x 0))
    (initial:G (x 0)≤G (x 1))(last:G (x 0)≤G (x (n-1))):
    ∃t:ℝ,0<t ∧ t<1 ∧ x 0+t • (q-x 0)∉K:=by
  obtain ⟨r,rp,small⟩:=around_an_original_stock_mark_the_entire_geometric_rim_is_only_its_two_incident_straight_sides x clean
  have high:∀y∈frontier K,F y≤F (x 0):=by
    intro y fy;obtain ⟨i,ib,side⟩:=(trace ▸ fy)
    have h1:=support i ib
    have h2:F (x (i+1))≤F (x 0):=by
      by_cases endi:i+1=n
      · rw [endi,←clean.2.1]
      · exact support _ (by omega)
    exact (convex_halfSpace_le F.toLinearMap.isLinear (F (x 0))).segment_subset h1 h2 side
  have wedges:∀y∈frontier K,y∈ball (x 0) r → G (x 0)≤G y:=by
    intro y fr yr
    rcases small y yr (trace ▸ fr) with left|right
    · exact (convex_halfSpace_ge G.toLinearMap.isLinear (G (x 0))).segment_subset (show G (x 0)≤G (x 0) from le_rfl) initial left
    · exact (convex_halfSpace_ge G.toLinearMap.isLinear (G (x 0))).segment_subset last (show G (x 0)≤G (x 0) from le_rfl) right
  obtain ⟨t,tp,tl,_,outside⟩:=real_edge_leaving_on_the_other_side_of_an_exposed_stock_chord_has_an_exterior_witness F G v unit K cp ne (x 0) d q inward parallel other high rp wedges
  exact ⟨t,tp,tl,outside⟩
end
end ActualFoldingGrid


end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section

/-- Removing the complete closing side of any genuine simple polygon leaves its one open
material boundary arc, including all the nonincident original marks. -/
theorem deleting_a_whole_last_physical_side_from_a_true_simple_stock_polygon_leaves_one_connected_arc
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x):
    IsPreconnected (stockPolygonTrace n x \ segment ℝ (x (n-1)) (x 0)):=by
  have n3:=clean.1;have cl:=clean.2.1
  let k:=n-1
  have kn:k+1=n:=by dsimp [k];omega
  have k2:2≤k:=by dsimp [k];omega
  let D:=segment ℝ (x k) (x 0)
  have last : ∀z∈D,z∈segment ℝ (x k) (x (k+1)):=by intro z hz;change z∈segment ℝ (x k) (x 0) at hz;rwa [kn,←cl]
  have eq:stockPolygonTrace n x \ D=stockFiniteSegmentChain x k \ {x 0,x k}:=by
    ext z;constructor
    · rintro ⟨⟨j,jn,side⟩,no⟩
      have jk:j<k:=by
        by_contra! h
        have jj:j=k:=by omega
        subst j
        rw [kn,←cl] at side
        exact no side
      refine ⟨Or.inr ⟨j,jk,side⟩,?_⟩;rintro (rfl|e)
      · exact no (right_mem_segment ℝ _ _)
      · have ze:z=x k:=e;exact no (ze.symm ▸ left_mem_segment ℝ (x k) (x 0))
    · rintro ⟨(rfl|⟨j,jk,side⟩),no⟩
      · exact False.elim (no (mem_insert _ _))
      · refine ⟨⟨j,by omega,side⟩,?_⟩;intro ch
        by_cases f:j=0
        · subst j
          have e: z=x n:=clean.2.2.2.2.2 z (by have a:=last z ch;simpa only [k,show n-1+1=n by omega] using a) side
          exact no (Or.inl (e.trans cl.symm))
        by_cases h:j+1=k
        · have e:=clean.2.2.2.2.1 j (by omega) z side (by rw [h,show j+2=k+1 by omega];exact last z ch)
          exact no (Or.inr (Set.mem_singleton_iff.mpr (e.trans (congrArg x h))))
        · exact disjoint_left.mp (clean.2.2.2.1 j k (by omega) (by omega) (by omega)) side (last z ch)
  rw [show segment ℝ (x (n-1)) (x 0)=D from rfl,eq]
  exact the_whole_chain_of_original_polygon_edges_minus_its_two_ends_is_connected x clean k2 (by omega)

/-- A verified geometric opposite-edge witness is on the other polygon's literal old
boundary, not just near it or on an arbitrary ray. -/
theorem the_other_side_witness_meets_the_entire_partner_polygonal_rim_away_from_the_shared_chord
    {n m:ℕ}(x y:ℕ→Plane)(cx:simpleChartDrawing n x)(cy:simpleChartDrawing m y)
    (K:Set Plane)(cp:IsCompact K)(ne:K.Nonempty)(rk:frontier K=stockPolygonTrace n x)
    (F G:Plane→L[ℝ]ℝ)(v:Plane)(unit:F v=1)(same:y 0=x 0)
    (mx:∀i:ℕ,i<n → F (x i)≤F (x 0))
    (d:Plane)(inside:F d<F (x 0))(parallel:G d=G (x 0))(ySide:G (y 1)<G (x 0))
    (first:G (x 0)≤G (x 1))(last:G (x 0)≤G (x (n-1)))(D:Set Plane)(chord:D⊆K):
    ∃z∈stockPolygonTrace m y \ D,z∉K:=by
  have m3:=cy.1
  obtain ⟨t,tp,tl,out⟩:=a_genuine_exposed_true_polygon_vertex_on_a_cut_has_a_physical_outside_mark_on_the_opposite_edge x cx K cp ne rk F G v unit mx d (y 1) inside parallel ySide first last
  let z:=x 0+t • (y 1-x 0)
  have inEdge:z∈segment ℝ (y 0) (y 1):=by
    refine ⟨1-t,t,by linarith,tp.le,by ring,?_⟩
    rw [same];dsimp [z];module
  exact ⟨z,⟨⟨0,by omega,inEdge⟩,fun h=>out (chord h)⟩,out⟩
end
end ActualFoldingGrid


end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section

/-- Two genuine simple child rims of an exposed visible diagonal have disjoint bounded
fillings off that whole marked edge. The rim-arc separation is proved from the original
linear heights. No compatibility of the individual disk charts and no ambient planar
Jordan theorem appear in the hypotheses. -/
theorem two_independent_bounded_filled_stock_child_polygons_intersect_in_exactly_their_entire_common_true_cut
    {n m:ℕ}(x y:ℕ→Plane)(cx:simpleChartDrawing n x)(cy:simpleChartDrawing m y)
    (K L:Set Plane)(H:stockPlaneUnitDisk ≃ₜ K)(J:stockPlaneUnitDisk ≃ₜ L)
    (hk:∀u,(H u).val∈frontier K ↔ u.val∈sphere (0:Plane) 1)
    (hl:∀u,(J u).val∈frontier L ↔ u.val∈sphere (0:Plane) 1)
    (rk:frontier K=stockPolygonTrace n x)(rl:frontier L=stockPolygonTrace m y)
    (same:y 0=x 0)(endV:y (m-1)=x (n-1))
    (cross:stockPolygonTrace n x∩stockPolygonTrace m y⊆segment ℝ (x (n-1)) (x 0))
    (F G:Plane→L[ℝ]ℝ)(v:Plane)(unit:F v=1)
    (mx:∀i:ℕ,i < n → F (x i)≤F (x 0))(my:∀i:ℕ,i < m → F (y i)≤F (y 0))
    (down:F (x (n-1)) < F (x 0))(tangent:G (x (n-1))=G (x 0))
    (xSide:G (x 0) < G (x 1))(ySide:G (y 1) < G (x 0)):
    K ∩ L = segment ℝ (x (n-1)) (x 0):=by
  let D:=segment ℝ (x (n-1)) (x 0)
  have nx:=cx.1;have ny:=cy.1
  have dk:D⊆frontier K:=by
    intro z on;rw [rk];refine ⟨n-1,by omega,?_⟩
    rwa [show n-1+1=n by omega,←cx.2.1]
  have dl:D⊆frontier L:=by
    intro z on;rw [rl];refine ⟨m-1,by omega,?_⟩
    rwa [show m-1+1=m by omega,←cy.2.1,same,endV]
  have kdat:=an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ H hk
  have ldat:=an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ J hl
  have kc:=kdat.1.isClosed;have lc:=ldat.1.isClosed
  have dK:D⊆K:=fun _ h=>kc.closure_eq.le (dk h).1
  have dL:D⊆L:=fun _ h=>lc.closure_eq.le (dl h).1
  have ank:IsPreconnected (frontier K \ D):=by rw [rk];exact deleting_a_whole_last_physical_side_from_a_true_simple_stock_polygon_leaves_one_connected_arc x cx
  have anl:IsPreconnected (frontier L \ D):=by rw [rl];change IsPreconnected (stockPolygonTrace m y \ segment ℝ (x (n-1)) (x 0));rw [←same,←endV];exact deleting_a_whole_last_physical_side_from_a_true_simple_stock_polygon_leaves_one_connected_arc y cy
  have nonD:D.Nonempty:=⟨x 0,right_mem_segment ℝ _ _⟩
  have yout:=the_other_side_witness_meets_the_entire_partner_polygonal_rim_away_from_the_shared_chord x y cx cy K kdat.1 (nonD.mono dK) rk F G v unit same mx (x (n-1)) down tangent ySide xSide.le tangent.ge D dK
  have xout:=the_other_side_witness_meets_the_entire_partner_polygonal_rim_away_from_the_shared_chord y x cy cx L ldat.1 (nonD.mono dL) rl F (-G) v unit same.symm my (y (m-1))
    (by simpa only [endV,same] using down) (by simp only [ContinuousLinearMap.neg_apply,endV,same,tangent])
    (by simpa only [ContinuousLinearMap.neg_apply,same,neg_lt_neg_iff] using xSide)
    (by simpa only [ContinuousLinearMap.neg_apply,same,neg_le_neg_iff] using ySide.le)
    (by simp only [ContinuousLinearMap.neg_apply,endV,same,tangent,le_refl]) D dL
  have regular:=every_intrinsic_bounded_marked_stock_disk_is_the_closure_of_its_connected_planar_interior H hk
  exact two_bounded_stock_fillings_join_only_across_their_actual_common_marked_chord K L D kc lc dk dl (by rwa [rk,rl]) ank anl (by simpa only [rk] using xout) (by simpa only [rl] using yout) regular.1 regular.2.ge
end
end ActualFoldingGrid


end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section

/-- All compatibility of two independent fillings of the actual children of a visible
material diagonal follows from the one original marked polygon. The child charts do not
refer to each other, and no global Schoenflies extension or outside connectedness is used. -/
theorem every_two_independent_disk_fillings_of_the_true_opposite_children_of_a_marked_stock_diagonal_meet_in_its_whole_chord_only
    {n:ℕ}(x:ℕ→Plane)(cx:simpleChartDrawing n x){k:ℕ}(k2:2≤k)(far:k+2≤n)
    (F G:Plane→L[ℝ]ℝ)(v:Plane)(unit:F v=1)(maxi:∀i:ℕ,i<n → F (x i)≤F (x 0))
    (deep:F (x k) < F (x 0))(flat:G (x k)=G (x 0))
    (right:G (x 0) < G (x 1))(left:G (x (n-1)) < G (x 0))
    (vis:Disjoint (openSegment ℝ (x 0) (x k)) (stockPolygonTrace n x))
    (K L:Set Plane)(H:stockPlaneUnitDisk ≃ₜ K)(J:stockPlaneUnitDisk ≃ₜ L)
    (hk:∀u,(H u).val∈frontier K ↔ u.val∈sphere (0:Plane) 1)
    (hl:∀u,(J u).val∈frontier L ↔ u.val∈sphere (0:Plane) 1)
    (kr:frontier K=stockPolygonTrace (k+1) (stockCloseActualPrefix x k))
    (lr:frontier L=stockPolygonTrace (n-k+1) (stockCloseActualPrefix (fun i=>x (n-i)) (n-k))):
    K∩L=segment ℝ (x 0) (x k):=by
  let r:= fun i:ℕ=>x (n-i)
  let p:=stockCloseActualPrefix x k;let q:=stockCloseActualPrefix r (n-k)
  obtain ⟨pc,qc,rimJoin,_⟩:=cutting_a_true_simple_stock_polygon_at_a_visible_nonadjacent_mark_yields_two_smaller_simple_rims_meeting_in_the_exact_diagonal x cx k2 far vis
  have pRead(i:ℕ)(hi:i≤k):p i=x i:=if_pos hi
  have qRead(i:ℕ)(hi:i≤n-k):q i=x (n-i):=if_pos hi
  have p0:p 0=x 0:=pRead 0 (by omega)
  have q0:q 0=x 0:=by rw [qRead 0 (by omega),Nat.sub_zero,←cx.2.1]
  have pk:p (k+1-1)=x k:=by rw [show k+1-1=k by omega,pRead k le_rfl]
  have qk:q (n-k+1-1)=x k:=by rw [show n-k+1-1=n-k by omega,qRead (n-k) le_rfl,show n-(n-k)=k by omega]
  have capP(i:ℕ)(hi:i<k+1):F (p i)≤F (p 0):=by rw [pRead i (by omega),p0];exact maxi i (by omega)
  have capQ(i:ℕ)(hi:i<n-k+1):F (q i)≤F (q 0):=by
    by_cases zero:i=0
    · subst i;exact le_rfl
    · rw [qRead i (by omega),q0];exact maxi _ (by omega)
  have cross:stockPolygonTrace (k+1) p ∩ stockPolygonTrace (n-k+1) q⊆segment ℝ (p (k+1-1)) (p 0):=by
    rw [pk,p0,segment_symm];exact rimJoin.le
  have eq:=two_independent_bounded_filled_stock_child_polygons_intersect_in_exactly_their_entire_common_true_cut p q pc qc K L H J hk hl kr lr (q0.trans p0.symm) (qk.trans pk.symm) cross F G v unit capP capQ
    (by simpa only [pk,p0] using deep) (by simpa only [pk,p0] using flat)
    (by simpa only [p0,pRead 1 (by omega)] using right) (by simpa only [p0,qRead 1 (by omega)] using left)
  rwa [pk,p0,segment_symm] at eq
end
end ActualFoldingGrid


end

end

section
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section

/-- At every internal chord point the two sides of a tiny neighborhood are connected and
have no remaining rim. Each must be occupied, and by a different regular-closed child.
Consequently a true interior point of the diagonal disappears from the glued frontier. -/
theorem a_two_sided_true_polygonal_chord_neighborhood_is_interior_to_the_glued_material_cells
   {X:Type*}[TopologicalSpace X](K L D W A B:Set X)(kc:IsClosed K)(lc:IsClosed L)
   (joint:K∩L=D)(dk:D⊆frontier K)(dl:D⊆frontier L)
   (denseK:K⊆closure (interior K))(denseL:L⊆closure (interior L))
   {x:X}(inD:x∈D)(nb:W∈𝓝 x)(cover:W⊆D∪(A∪B))
   (aCon:IsPreconnected A)(bCon:IsPreconnected B)
   (ak:Disjoint A (frontier K))(al:Disjoint A (frontier L))
   (bk:Disjoint B (frontier K))(bl:Disjoint B (frontier L)):x∈interior (K∪L):=by
  have xkl:x∈K∩L:=joint.symm ▸ inD
  have hit {S:Set X}(xs:x∈S)(dense:S⊆closure (interior S))(ds:D⊆frontier S):
      ∃u∈interior S,u∈A∨u∈B:=by
    obtain ⟨u,uw,us⟩:=(mem_closure_iff_nhds.mp (dense xs)) W nb
    refine ⟨u,us,?_⟩
    rcases cover uw with ud|side
    · exact False.elim ((ds ud).2 us)
    · exact side
  have force {S T:Set X}(cs:IsClosed S)(ct:IsPreconnected T)(di:Disjoint T (frontier S))
      {u:X}(us:u∈interior S)(ut:u∈T):T⊆interior S:=by
    rcases connected_material_chart_set_missing_a_closed_rim_lies_on_one_side ct cs di with ins|out
    · exact ins
    · exact False.elim (out ut (interior_subset us))
  have no {y:X}(a:y∈interior K)(b:y∈interior L):False:=by
    have d:y∈D:=joint ▸ (show y∈K∩L from ⟨interior_subset a,interior_subset b⟩)
    exact (dk d).2 a
  obtain ⟨u,uk,us⟩:=hit xkl.1 denseK dk
  obtain ⟨v,vl,vs⟩:=hit xkl.2 denseL dl
  have all:A∪B⊆K∪L:=by
    rcases us with ua|ub <;> rcases vs with va|vb
    · exact False.elim (no (force kc aCon ak uk ua va) vl)
    · exact union_subset_union (fun _ z=>interior_subset (force kc aCon ak uk ua z)) (fun _ z=>interior_subset (force lc bCon bl vl vb z))
    · intro z hz;rcases hz with za|zb
      · exact Or.inr (interior_subset (force lc aCon al vl va za))
      · exact Or.inl (interior_subset (force kc bCon bk uk ub zb))
    · exact False.elim (no (force kc bCon bk uk ub vb) vl)
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset nb
  intro y yw
  rcases cover yw with yd|side
  · have kl:y∈K∩L:=joint.symm ▸ yd
    exact Or.inl kl.1
  · exact all side

/-- Gluing across the full chord preserves regular closedness and gives the prescribed
frontier once the open diagonal is interior. Only endpoints that arise as limits of the
unchanged genuine rim arcs survive. No invariance-of-domain or outside-disk assumption. -/
theorem glued_bounded_material_disks_have_exactly_the_remaining_outer_arcs_as_frontier
    {X:Type*}[TopologicalSpace X](K L D:Set X)(kc:IsClosed K)(lc:IsClosed L)(common:K∩L=D)
    (kd:D⊆frontier K)(ld:D⊆frontier L)(regK:K⊆closure (interior K))(regL:L⊆closure (interior L))
    (seam:∀x∈D,x∈interior (K∪L) ∨ x∈closure ((frontier K \ D)∪(frontier L \ D))):
    frontier (K∪L)=closure ((frontier K \ D)∪(frontier L \ D)) ∧ K∪L⊆closure (interior (K∪L)):=by
  have kin:frontier K⊆K:=by intro x h;exact kc.closure_eq ▸ h.1
  have lin:frontier L⊆L:=by intro x h;exact lc.closure_eq ▸ h.1
  have outer {A B:Set X}(bc:IsClosed B){x:X}(fr:x∈frontier A)(n:x∉B):x∈frontier (A∪B):=by
    refine ⟨closure_mono subset_union_left fr.1,?_⟩
    intro hi
    have h: A∪B∈𝓝 x:=mem_interior_iff_mem_nhds.mp hi
    have nb:Bᶜ∈𝓝 x:=bc.isOpen_compl.mem_nhds n
    apply fr.2;apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h,nb] with y mem nm
    exact mem.elim id (fun b=>False.elim (nm b))
  have out:(frontier K \ D)∪(frontier L \ D)⊆frontier (K∪L):=by
    intro x h;rcases h with k|l
    · apply outer lc k.1;intro lx;apply k.2;rw [←common];exact ⟨kin k.1,lx⟩
    · rw [union_comm];apply outer kc l.1;intro kx;apply l.2;rw [←common];exact ⟨kx,lin l.1⟩
  refine ⟨Subset.antisymm ?_ (closure_minimal out isClosed_frontier),?_⟩
  · intro x xb
    by_cases xd:x∈D
    · exact (seam x xd).resolve_left xb.2
    · have h:x∈K∪L:=(kc.union lc).closure_eq ▸ xb.1
      apply subset_closure
      rcases h with xm|xm
      · exact Or.inl ⟨⟨subset_closure xm,fun hi=>xb.2 (interior_mono subset_union_left hi)⟩,xd⟩
      · exact Or.inr ⟨⟨subset_closure xm,fun hi=>xb.2 (interior_mono subset_union_right hi)⟩,xd⟩
  · intro x h;rcases h with k|l
    · exact closure_mono (interior_mono subset_union_left) (regK k)
    · exact closure_mono (interior_mono subset_union_right) (regL l)
end
end ActualFoldingGrid


end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section

/-- A genuine internal point of the physical chord has a whole material neighborhood
inside the union of two regular closed disks, if all other marked boundary arcs avoid it.
The two usable complementary sectors are derived here in the actual Euclidean plane. -/
theorem every_interior_point_of_the_true_visible_diagonal_is_an_interior_point_of_the_glued_planar_material
    (A:AffineBasis (Fin 3) ℝ Plane)(K L T:Set Plane)(tc:IsClosed T)(kc:IsClosed K)(lc:IsClosed L)
    (joint:K∩L=segment ℝ (A 0) (A 1))(kd:segment ℝ (A 0) (A 1)⊆frontier K)
    (ld:segment ℝ (A 0) (A 1)⊆frontier L)(regK:K⊆closure (interior K))(regL:L⊆closure (interior L))
    (all:frontier K∪frontier L⊆T∪segment ℝ (A 0) (A 1)) (clear:Disjoint (openSegment ℝ (A 0) (A 1)) T):
    openSegment ℝ (A 0) (A 1) ⊆ interior (K∪L):=by
  intro z hz
  let D:=segment ℝ (A 0) (A 1)
  have out:z∉T:=fun h=>disjoint_left.mp clear hz h
  obtain ⟨t,tm,hz'⟩:=(openSegment_eq_image_lineMap ℝ (A 0) (A 1) ▸ hz)
  have h0:(0:ℝ)<A.coord 0 z:=by
    rw [←hz',(A.coord 0).apply_lineMap,A.coord_apply_eq,A.coord_apply_ne (by decide:(0:Fin 3)≠1),AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul,mul_one,mul_zero,add_zero];linarith [tm.2]
  have h1:(0:ℝ)<A.coord 1 z:=by
    rw [←hz',(A.coord 1).apply_lineMap,A.coord_apply_eq,A.coord_apply_ne (by decide:(1:Fin 3)≠0),AffineMap.lineMap_apply_module]
    simpa only [smul_eq_mul,mul_one,mul_zero,zero_add] using tm.1
  let good: Set Plane:={y|0<A.coord 0 y}∩{y|0<A.coord 1 y}∩Tᶜ
  have gOpen:IsOpen good:=((isOpen_lt continuous_const (A.coord 0).continuous_of_finiteDimensional).inter
    (isOpen_lt continuous_const (A.coord 1).continuous_of_finiteDimensional)).inter tc.isOpen_compl
  obtain ⟨r,rp,small⟩:=Metric.mem_nhds_iff.mp (gOpen.mem_nhds (show z∈good from ⟨⟨h0,h1⟩,out⟩))
  let G:Plane→L[ℝ]ℝ:=(A.coord 2).linear.toContinuousLinearMap
  have read(y:Plane):G y=A.coord 2 y-A.coord 2 0:=by
    change (A.coord 2).linear y=_;simpa only [vsub_eq_sub,sub_zero] using (A.coord 2).linearMap_vsub y (0:Plane)
  have c0:A.coord 2 (A 0)=0:=A.coord_apply_ne (by decide)
  have c1:A.coord 2 (A 1)=0:=A.coord_apply_ne (by decide)
  have flat:∀y∈D,G y=G (A 0):=by
    have fg:G (A 1)=G (A 0):=by rw [read,read,c0,c1]
    have hull:Convex ℝ (G ⁻¹' ({G (A 0)}:Set ℝ)):=(convex_singleton _).linear_preimage G.toLinearMap
    exact fun y hy=>hull.segment_subset rfl fg hy
  let W:=ball z r;let N:=W∩{y:Plane|G y < G (A 0)};let P:=W∩{y:Plane|G (A 0) < G y}
  have cover:W⊆D∪(N∪P):=by
    intro y yw
    rcases lt_trichotomy (G y) (G (A 0)) with lt|eq|gt
    · exact Or.inr (Or.inl ⟨yw,lt⟩)
    · left;have cy:A.coord 2 y=0:=by rw [read,read,c0] at eq;linarith
      have g:=small yw
      have tot:=A.sum_coord_apply_eq_one y;have loc:=A.linear_combination_coord_eq_self y
      simp only [Fin.sum_univ_three,cy,add_zero,zero_smul] at tot loc
      exact ⟨_,_,g.1.1.le,g.1.2.le,tot,loc⟩
    · exact Or.inr (Or.inr ⟨yw,gt⟩)
  have sides {S:Set Plane}(hs:S⊆W)(hf:∀y∈S,G y≠G (A 0)):Disjoint S (frontier K ∪ frontier L):=by
    apply disjoint_left.mpr
    intro y sy rim
    rcases all rim with t|d
    · exact (small (hs sy)).2 t
    · exact (hf y sy) (flat y d)
  have nOut:=sides (S:=N) inter_subset_left (fun _ z=>z.2.ne)
  have pOut:=sides (S:=P) inter_subset_left (fun _ z=>z.2.ne')
  exact a_two_sided_true_polygonal_chord_neighborhood_is_interior_to_the_glued_material_cells K L D W N P kc lc joint kd ld regK regL
    (openSegment_subset_segment _ _ _ hz) (ball_mem_nhds z rp) cover
    ((convex_ball z r).inter (convex_halfSpace_lt G.toLinearMap.isLinear _)).isPreconnected
    ((convex_ball z r).inter (convex_halfSpace_gt G.toLinearMap.isLinear _)).isPreconnected
    (nOut.mono_right subset_union_left) (nOut.mono_right subset_union_right)
    (pOut.mono_right subset_union_left) (pOut.mono_right subset_union_right)
end
end ActualFoldingGrid


end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section

/-- The actual closed finite polygonal trace, not just its marked vertex set, is compact. -/
theorem the_literal_finite_union_of_true_material_edges_is_compact (n:ℕ)(x:ℕ→Plane):IsCompact (stockPolygonTrace n x):=by
  let S:=⋃i:Fin n,segment ℝ (x i.val) (x (i.val+1))
  have eq:stockPolygonTrace n x=S:=by
    ext z;constructor
    · rintro ⟨i,hi,on⟩;exact mem_iUnion.mpr ⟨⟨i,hi⟩,on⟩
    · intro hz;obtain ⟨i,on⟩:=mem_iUnion.mp hz;exact ⟨i.val,i.isLt,on⟩
  rw [eq];apply isCompact_iUnion;intro i;rw [←Path.range_segment];exact isCompact_range (Path.segment _ _).continuous

/-- The full true rim is the closure of its points after *all* original marks are removed.
In particular removing two marked cut ends does not remove either end from the frontier. -/
theorem the_actual_open_edge_interiors_are_dense_in_the_literal_entire_marked_material_polygon
    {n:ℕ}(x:ℕ→Plane)(cx:simpleChartDrawing n x):
    closure (stockPolygonTrace n x \ Set.range (fun i:Fin n=>x i.val))=stockPolygonTrace n x:=by
  have n3:=cx.1
  apply Subset.antisymm (closure_minimal diff_subset (the_literal_finite_union_of_true_material_edges_is_compact n x).isClosed)
  rintro z ⟨i,ih,on⟩
  have ne:x i≠x (i+1):=by
    by_cases last:i+1=n
    · rw [last,←cx.2.1];exact (cx.2.2.1 0 i (by omega) ih).symm
    · exact cx.2.2.1 i (i+1) (by omega) (by omega)
  apply closure_mono (s:=openSegment ℝ (x i) (x (i+1))) _ (segment_subset_closure_openSegment on)
  intro w mid
  have seg:=openSegment_subset_segment _ _ _ mid
  refine ⟨⟨i,ih,seg⟩,?_⟩
  rintro ⟨j,e⟩;change x j.val=w at e;rw [←e] at seg mid
  rcases every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x cx j.isLt ih seg with a|b|⟨c,last⟩
  · rw [a] at mid;exact ne (left_mem_openSegment_iff.mp mid)
  · rw [b,openSegment_symm] at mid;exact ne (left_mem_openSegment_iff.mp mid).symm
  · rw [c,cx.2.1,←last,openSegment_symm] at mid;exact ne (left_mem_openSegment_iff.mp mid).symm

/-- In a true material diagonal subdivision the parent's *whole* original rim equals the
closure of the parts of the two child rims away from the seam; no marked endpoint is lost. -/
theorem an_exact_visible_cut_preserves_the_parent_rim_as_the_closure_of_its_two_open_outer_arcs
    {n:ℕ}(x:ℕ→Plane)(cx:simpleChartDrawing n x){k:ℕ}(kn:k<n)(T U:Set Plane)
    (trace:T∪U=stockPolygonTrace n x ∪ segment ℝ (x 0) (x k))
    (clear:Disjoint (openSegment ℝ (x 0) (x k)) (stockPolygonTrace n x)):
    closure ((T \ segment ℝ (x 0) (x k))∪(U \ segment ℝ (x 0) (x k)))=stockPolygonTrace n x:=by
  let D:=segment ℝ (x 0) (x k);let R:=stockPolygonTrace n x
  have n3:=cx.1
  have eq:(T \ D)∪(U \ D)=R \ D:=by rw [←union_diff_distrib,trace];ext z;change (z∈R∨z∈D) ∧ z∉D ↔ z∈R ∧ z∉D;tauto
  rw [eq]
  apply Subset.antisymm (closure_minimal diff_subset (the_literal_finite_union_of_true_material_edges_is_compact n x).isClosed)
  intro z hz
  have d: z∈closure (R \ Set.range (fun i:Fin n=>x i.val)):=by
    rw [show closure (R \ Set.range (fun i:Fin n=>x i.val))=R from the_actual_open_edge_interiors_are_dense_in_the_literal_entire_marked_material_polygon x cx];exact hz
  apply closure_mono _ d
  intro u hu;refine ⟨hu.1,?_⟩;intro ud
  have at0:x 0≠u:=fun e=>hu.2 ⟨⟨0,by omega⟩,e⟩
  have atk:x k≠u:=fun e=>hu.2 ⟨⟨k,kn⟩,e⟩
  exact disjoint_left.mp clear (mem_openSegment_of_ne_left_right at0 atk ud) hu.1
end
end ActualFoldingGrid


end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section

/-- The nonzero transverse functional really certifies an affine basis in the literal
Euclidean plane, without any generic-position condition on the rest of the original marks. -/
theorem one_mark_with_strict_transverse_height_completes_the_actual_stock_diagonal_to_an_affine_basis
    (b d q:Plane)(bd:b≠d)(G:Plane→L[ℝ]ℝ)(flat:G b=G d)(strict:G q≠G b):
    ∃A:AffineBasis (Fin 3) ℝ Plane,A 0=b ∧ A 1=d ∧ A 2=q:=by
  let m:Fin 3→Plane:=![b,d,q]
  have independent:AffineIndependent ℝ m:=by
    apply affineIndependent_iff_not_collinear_set.mpr
    intro col
    have hc:Collinear ℝ ({b,d,q}:Set Plane):=col
    have line:q∈affineSpan ℝ ({b,d}:Set Plane):=hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) bd
    obtain ⟨t,eq⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp line
    apply strict
    change G.toLinearMap.toAffineMap q=G b
    rw [←eq,G.toLinearMap.toAffineMap.apply_lineMap]
    change AffineMap.lineMap (G b) (G d) t=G b
    rw [←flat,AffineMap.lineMap_same_apply]
  have top:affineSpan ℝ (range m)=⊤:=independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [OMA.S_mo_395834.Plane,finrank_euclideanSpace_fin])
  exact ⟨⟨m,independent,top⟩,rfl,rfl,rfl⟩

/-- The exact frontier of the union of the independently filled actual children is the
original whole polygon, including all its marks. Every *interior* point of the new diagonal
is interior to the union and neither of its endpoints is lost. No global plane theorem. -/
theorem independently_filling_both_actual_children_recovers_the_exact_entire_parent_polygon_as_outer_frontier
    {n:ℕ}(x:ℕ→Plane)(cx:simpleChartDrawing n x){k:ℕ}(k2:2≤k)(far:k+2≤n)
    (F G:Plane→L[ℝ]ℝ)(v:Plane)(unit:F v=1)(maxi:∀i:ℕ,i<n → F (x i)≤F (x 0))
    (deep:F (x k) < F (x 0))(flat:G (x k)=G (x 0))
    (right:G (x 0) < G (x 1))(left:G (x (n-1)) < G (x 0))
    (vis:Disjoint (openSegment ℝ (x 0) (x k)) (stockPolygonTrace n x))
    (K L:Set Plane)(H:stockPlaneUnitDisk ≃ₜ K)(J:stockPlaneUnitDisk ≃ₜ L)
    (hk:∀u,(H u).val∈frontier K ↔ u.val∈sphere (0:Plane) 1)
    (hl:∀u,(J u).val∈frontier L ↔ u.val∈sphere (0:Plane) 1)
    (kr:frontier K=stockPolygonTrace (k+1) (stockCloseActualPrefix x k))
    (lr:frontier L=stockPolygonTrace (n-k+1) (stockCloseActualPrefix (fun i=>x (n-i)) (n-k))):
    frontier (K∪L)=stockPolygonTrace n x ∧ openSegment ℝ (x 0) (x k)⊆interior (K∪L):=by
  let D:=segment ℝ (x 0) (x k)
  have kn:k<n:=by omega
  have n3:=cx.1
  have joint:=every_two_independent_disk_fillings_of_the_true_opposite_children_of_a_marked_stock_diagonal_meet_in_its_whole_chord_only x cx k2 far F G v unit maxi deep flat right left vis K L H J hk hl kr lr
  obtain ⟨_,_,boundJoin,un⟩:=cutting_a_true_simple_stock_polygon_at_a_visible_nonadjacent_mark_yields_two_smaller_simple_rims_meeting_in_the_exact_diagonal x cx k2 far vis
  have unionR:frontier K∪frontier L=stockPolygonTrace n x ∪ D:=by rw [kr,lr];exact un
  have interR:frontier K∩frontier L=D:=by rw [kr,lr];exact boundJoin
  have dk:D⊆frontier K:=by rw [←interR];exact inter_subset_left
  have dl:D⊆frontier L:=by rw [←interR];exact inter_subset_right
  have kc: IsClosed K:=(an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ H hk).1.isClosed
  have lc: IsClosed L:=(an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ J hl).1.isClosed
  have rk:= (every_intrinsic_bounded_marked_stock_disk_is_the_closure_of_its_connected_planar_interior H hk).2.ge
  have rl:= (every_intrinsic_bounded_marked_stock_disk_is_the_closure_of_its_connected_planar_interior J hl).2.ge
  obtain ⟨A,a0,a1,_⟩:=one_mark_with_strict_transverse_height_completes_the_actual_stock_diagonal_to_an_affine_basis (x 0) (x k) (x 1) (cx.2.2.1 0 k (by omega) kn) G flat.symm right.ne'
  have middle:openSegment ℝ (x 0) (x k)⊆interior (K∪L):=by
    rw [←a0,←a1]
    apply every_interior_point_of_the_true_visible_diagonal_is_an_interior_point_of_the_glued_planar_material A K L (stockPolygonTrace n x)
      (the_literal_finite_union_of_true_material_edges_is_compact n x).isClosed kc lc
    · simpa only [a0,a1] using joint
    · simpa only [a0,a1] using dk
    · simpa only [a0,a1] using dl
    · exact rk
    · exact rl
    · simpa only [a0,a1] using unionR.le
    · simpa only [a0,a1] using vis
  have saved:=an_exact_visible_cut_preserves_the_parent_rim_as_the_closure_of_its_two_open_outer_arcs x cx kn (frontier K) (frontier L) unionR vis
  have seam(z:Plane)(zd:z∈D):z∈interior (K∪L) ∨ z∈closure ((frontier K \ D)∪(frontier L \ D)):=by
    rw [saved];by_cases b:x 0=z
    · exact Or.inr ⟨0,by omega,b ▸ left_mem_segment _ _ _⟩
    by_cases d:x k=z
    · exact Or.inr ⟨k,kn,d ▸ left_mem_segment _ _ _⟩
    · exact Or.inl (middle (mem_openSegment_of_ne_left_right b d zd))
  have final:=glued_bounded_material_disks_have_exactly_the_remaining_outer_arcs_as_frontier K L D kc lc joint dk dl rk rl seam
  exact ⟨final.1.trans saved,middle⟩
end
end ActualFoldingGrid


end

end


end

/- Source component Dec30GenericDisjointCompactMarkedRimsLaminarAndStrictChartV1; verified SHA256 0e62eefd810055fa1b611c71e6fe7ab10d0a92d629cc74a08fdf1914b68ef73e. -/
section
namespace ActualFoldingGrid
open Set Metric Filter
noncomputable section

/-- A nonzero real linear probe has no interior maximum on a planar carrier. The explicit
displacement can be taken inside any specified neighborhood, without regularity of its rim. -/
theorem generic_every_interior_point_admits_a_strictly_higher_point_for_each_calibrated_real_linear_probe
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (L:E →L[ℝ]ℝ)(v:E)(unit:L v=1){K:Set E}{x:E}(mem:x∈interior K):
    ∃y∈K,L x<L y:=by
  obtain ⟨r,rp,ballIn⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp mem)
  let t:=r/(2*(1+‖v‖))
  have dn:0<2*(1+‖v‖):=by positivity
  have tp:0<t:=div_pos rp dn
  have small:t*‖v‖<r:=by
    dsimp [t];rw [div_mul_eq_mul_div,div_lt_iff₀ dn];nlinarith [mul_nonneg rp.le (norm_nonneg v)]
  let y:=x+t • v
  refine ⟨y,ballIn ?_,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm];simpa [y,norm_smul,Real.norm_eq_abs,abs_of_pos tp] using small
  · change L x<L (x+t • v);rw [map_add,map_smul,unit];simpa using tp

theorem generic_any_nonempty_compact_region_realizes_each_calibrated_real_linear_maximum_at_an_actual_boundary_point
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (L:E →L[ℝ]ℝ)(v:E)(unit:L v=1){K:Set E}(cp:IsCompact K)(ne:K.Nonempty):
    ∃x∈frontier K,∀y∈K,L y≤ L x:=by
  obtain ⟨x,xm,optimal⟩:=cp.exists_isMaxOn ne L.continuous.continuousOn
  refine ⟨x,⟨subset_closure xm,?_⟩,fun y ym=>optimal ym⟩
  intro hi
  obtain ⟨y,ym,gt⟩:=generic_every_interior_point_admits_a_strictly_higher_point_for_each_calibrated_real_linear_probe L v unit hi
  exact gt.not_ge (optimal ym)

/-- Bounded fill regions of disjoint planar stock rims nest without needing *any* rule for
the topology of their exterior. If both connected frontiers were interior to one another,
the strict physical linear maxima on the two rims would give a contradiction. -/
theorem generic_disjoint_connected_rims_of_nonempty_compact_connected_real_normed_regions_are_laminar
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (F:E →L[ℝ]ℝ)(v:E)(un:F v=1)(K L:Set E)(kc:IsCompact K)(lc:IsCompact L)
    (ck:IsPreconnected K)(cl:IsPreconnected L)(bk:IsConnected (frontier K))(bl:IsConnected (frontier L))
    (dis:Disjoint (frontier K) (frontier L)):
    Disjoint K L ∨ (K⊂L ∧ K⊆interior L) ∨ (L⊂K ∧ L⊆interior K):=by
  have kin:frontier K⊆K:=by intro x h;exact kc.isClosed.closure_eq ▸ h.1
  have lin:frontier L⊆L:=by intro x h;exact lc.isClosed.closure_eq ▸ h.1
  obtain ⟨k,kb⟩:=bk.nonempty;obtain ⟨l,lb⟩:=bl.nonempty
  have proper {A B:Set E}(ins:A⊆interior B){y:E}(front:y∈frontier B)(mem:y∈B):A⊂B:=
    (ins.trans interior_subset).ssubset_of_ne (by intro eq;exact front.2 (ins (eq.symm ▸ mem)))
  rcases connected_material_chart_set_missing_a_closed_rim_lies_on_one_side bk.isPreconnected lc.isClosed dis with kn|kn <;>
    rcases connected_material_chart_set_missing_a_closed_rim_lies_on_one_side bl.isPreconnected kc.isClosed dis.symm with ln|ln
  · obtain ⟨x,xb,mx⟩:=generic_any_nonempty_compact_region_realizes_each_calibrated_real_linear_maximum_at_an_actual_boundary_point F v un kc ⟨k,kin kb⟩
    obtain ⟨y,yb,my⟩:=generic_any_nonempty_compact_region_realizes_each_calibrated_real_linear_maximum_at_an_actual_boundary_point F v un lc ⟨l,lin lb⟩
    obtain ⟨z,zm,xz⟩:=generic_every_interior_point_admits_a_strictly_higher_point_for_each_calibrated_real_linear_probe F v un (kn xb)
    obtain ⟨w,wm,yw⟩:=generic_every_interior_point_admits_a_strictly_higher_point_for_each_calibrated_real_linear_probe F v un (ln yb)
    exact False.elim (((xz.trans_le (my _ zm)).trans_le (yw.le.trans (mx _ wm))).false)
  · have miss:Disjoint K (frontier L):=disjoint_left.mpr fun _ inK bd=>(ln bd) inK
    rcases connected_material_chart_set_missing_a_closed_rim_lies_on_one_side ck lc.isClosed miss with sub|out
    · exact Or.inr (Or.inl ⟨proper sub lb (lin lb),sub⟩)
    · exact False.elim (out (kin kb) (interior_subset (kn kb)))
  · have miss:Disjoint L (frontier K):=disjoint_left.mpr fun _ inL bd=>(kn bd) inL
    rcases connected_material_chart_set_missing_a_closed_rim_lies_on_one_side cl kc.isClosed miss with sub|out
    · exact Or.inr (Or.inr ⟨proper sub kb (kin kb),sub⟩)
    · exact False.elim (out (lin lb) (interior_subset (ln lb)))
  · have miss:Disjoint K (frontier L):=disjoint_left.mpr fun _ inK bd=>(ln bd) inK
    rcases connected_material_chart_set_missing_a_closed_rim_lies_on_one_side ck lc.isClosed miss with sub|out
    · exact False.elim (kn kb (interior_subset (sub (kin kb))))
    · exact Or.inl (disjoint_left.mpr fun _ a b=>out a b)
end
end ActualFoldingGrid

namespace ActualFoldingGrid
open Set Metric Filter GenuineControlledDiskTaming
noncomputable section

/-- The entire compact planar region lies in the same strict square chart
as its complete boundary; this remains true for a nonconvex region.
The true coordinate extrema of the actual region are attained on its rim. -/
theorem every_compact_raw_planar_region_whose_actual_rim_lies_in_a_smaller_closed_square_has_the_entire_region_in_that_square
 (K:Set RawCoordinatePair)(kc:IsCompact K)(ρ:ℝ)(rn:0≤ρ)
 (rim:frontier K⊆closedBall (0:RawCoordinatePair) ρ):
 K⊆closedBall (0:RawCoordinatePair) ρ:=by
 intro x xm
 have ne:K.Nonempty:=⟨x,xm⟩
 let P:RawCoordinatePair →L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ ℝ
 let Q:RawCoordinatePair →L[ℝ]ℝ:=ContinuousLinearMap.snd ℝ ℝ ℝ
 have maxbound(F:RawCoordinatePair →L[ℝ]ℝ)(v:RawCoordinatePair)(u:F v=1)
    (bound:∀y:RawCoordinatePair,‖y‖≤ρ→F y≤ρ):F x≤ρ:=by
   obtain ⟨z,zm,opt⟩:=generic_any_nonempty_compact_region_realizes_each_calibrated_real_linear_maximum_at_an_actual_boundary_point F v u kc ne
   exact (opt x xm).trans (bound z (mem_closedBall_zero_iff.mp (rim zm)))
 rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
 constructor
 · refine ⟨?_,?_⟩
   · have h:=maxbound (-P) (-1,0) (by simp [P]) (fun y e=>by
       change -y.1≤ρ
       have b:=le_trans (le_max_left ‖y.1‖ ‖y.2‖) e
       linarith [(abs_le.mp (by simpa only [Real.norm_eq_abs] using b)).1])
     change -x.1≤ρ at h
     linarith
   · exact maxbound P (1,0) (by simp [P]) (fun y e=>by
       change y.1≤ρ
       have b:=le_trans (le_max_left ‖y.1‖ ‖y.2‖) e
       exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using b)).2)
 · refine ⟨?_,?_⟩
   · have h:=maxbound (-Q) (0,-1) (by simp [Q]) (fun y e=>by
       change -y.2≤ρ
       have b:=le_trans (le_max_right ‖y.1‖ ‖y.2‖) e
       linarith [(abs_le.mp (by simpa only [Real.norm_eq_abs] using b)).1])
     change -x.2≤ρ at h
     linarith
   · exact maxbound Q (0,1) (by simp [Q]) (fun y e=>by
       change y.2≤ρ
       have b:=le_trans (le_max_right ‖y.1‖ ‖y.2‖) e
       exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using b)).2)

end
end ActualFoldingGrid


end

/- Source component Dec30ActualFullEmbeddedCircleFinitePolygonalRimJoinedV3; verified SHA256 d368f0bf4d3e86fd1793740d90ed9e5a3941947fec52a09cc4df05afe532f774. -/
section
section
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- After exact finite straight-graph subdivision, every nonempty
preconnected subset missing the named finite vertex book belongs to
one true open geometric edge. Distinct presentations of the same
geometric segment are harmless. -/
theorem every_nonempty_preconnected_subset_of_a_finite_embedded_segment_graph_off_its_named_vertices_lies_in_one_true_open_edge
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (T:Finset (E×E))(V:Finset E)
 (ends:∀u∈T,u.1∈V∧u.2∈V)
 (cross:∀u∈T,∀v∈T,segment ℝ u.1 u.2=segment ℝ v.1 v.2∨
  segment ℝ u.1 u.2∩segment ℝ v.1 v.2⊆({u.1,u.2}:Set E)∩{v.1,v.2})
 (R:Set E)(rn:R.Nonempty)(rc:IsPreconnected R)
 (covered:R⊆⋃u:↥T,segment ℝ u.val.1 u.val.2)
 (off:Disjoint R (V:Set E)):
 ∃u∈T,R⊆openSegment ℝ u.1 u.2:=by
 classical
 obtain ⟨z,zm⟩:=rn
 obtain ⟨u,zu⟩:=mem_iUnion.mp (covered zm)
 let A:=segment ℝ u.val.1 u.val.2
 let I:={v:{q:E×E // q∈T} // segment ℝ v.val.1 v.val.2≠A}
 let B:Set E:=⋃v:I,segment ℝ v.val.val.1 v.val.val.2
 have closedSeg(a b:E):IsClosed (segment ℝ a b):=by
   rw [segment_eq_image_lineMap]
   have cm:Continuous (AffineMap.lineMap (k:=ℝ) a b):=by
     change Continuous (fun t:ℝ=> t • (b-a)+a);fun_prop
   exact (isCompact_Icc.image cm).isClosed
 have ac:IsClosed A:=closedSeg _ _
 have bc:IsClosed B:=by
   dsimp [B]
   exact isClosed_iUnion_of_finite (fun i=> closedSeg _ _)
 have union:R⊆A∪B:=by
   intro x xm
   obtain ⟨v,xv⟩:=mem_iUnion.mp (covered xm)
   by_cases e:segment ℝ v.val.1 v.val.2=A
   · exact Or.inl (e ▸ xv)
   · exact Or.inr (mem_iUnion.mpr ⟨⟨v,e⟩,xv⟩)
 have no(x:E)(xm:x∈R)(xa:x∈A)(xb:x∈B):False:=by
   obtain ⟨v,xv⟩:=mem_iUnion.mp xb
   rcases cross u.val u.property v.val.val v.val.property with eq|inter
   · exact v.property eq.symm
   · have xu:x∈({u.val.1,u.val.2}:Set E):=(inter ⟨xa,xv⟩).1
     have xv':x∈(V:Set E):=by
       rcases mem_insert_iff.mp xu with rfl|e
       · exact (ends u.val u.property).1
       · have r:x=u.val.2:=mem_singleton_iff.mp e
         rw [r];exact (ends u.val u.property).2
     exact (disjoint_left.mp off) xm xv'
 have inA:R⊆A:=by
   intro x xm
   by_contra xna
   have xB:x∈B:=(union xm).resolve_left xna
   have znb:z∉B:=fun zb=> no z zm zu zb
   have opens:R⊆Aᶜ∪Bᶜ:=by
     intro w wm
     by_cases wa:w∈A
     · exact Or.inr (fun wb=> no w wm wa wb)
     · exact Or.inl wa
   obtain ⟨w,wr,wn⟩:=rc Aᶜ Bᶜ ac.isOpen_compl bc.isOpen_compl opens
     ⟨x,xm,xna⟩ ⟨z,zm,znb⟩
   rcases union wr with wa|wb
   · exact wn.1 wa
   · exact wn.2 wb
 refine ⟨u.val,u.property,?_⟩
 intro x xm
 have xa:=inA xm
 have neq1:x≠u.val.1:=fun e=> disjoint_left.mp off xm (e.symm ▸ (ends u.val u.property).1)
 have neq2:x≠u.val.2:=fun e=> disjoint_left.mp off xm (e.symm ▸ (ends u.val u.property).2)
 exact mem_openSegment_of_ne_left_right (fun h=> neq1 h.symm) (fun h=> neq2 h.symm) xa

end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Distance from a fixed actual endpoint is a faithful scalar
reading on the whole closed segment, without any ambient choice
of separating functional. -/
private theorem stockDistLineMapLeft {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E] (a b:E)(t:ℝ):
 dist (AffineMap.lineMap (k:=ℝ) a b t) a=‖t‖*dist a b:=by
 rw [dist_eq_norm,AffineMap.lineMap_apply_module',add_sub_cancel_right,norm_smul,←dist_eq_norm,dist_comm b a]

theorem every_nondegenerate_real_normed_segment_has_faithful_distance_to_its_first_endpoint
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (a b:E)(ab:a≠b):
 InjOn (fun x:E=> dist x a) (segment ℝ a b):=by
 intro x xm y ym eq
 rw [segment_eq_image_lineMap] at xm ym
 obtain ⟨s,sm,rfl⟩:=xm
 obtain ⟨t,tm,rfl⟩:=ym
 change dist (AffineMap.lineMap (k:=ℝ) a b s) a = dist (AffineMap.lineMap (k:=ℝ) a b t) a at eq
 rw [stockDistLineMapLeft,stockDistLineMapLeft,Real.norm_eq_abs,Real.norm_eq_abs,
   abs_of_nonneg sm.1,abs_of_nonneg tm.1] at eq
 exact congrArg (AffineMap.lineMap (k:=ℝ) a b) (mul_right_cancel₀ (dist_pos.mpr ab).ne' eq)

/-- Any continuous parametrized path that travels for an entire
open interval through a finite embedded segment graph while
missing every named vertex, and whose two endpoints read distinct
named vertices, traces exactly one entire geometric edge. The
boundary position and edge identity are recovered without any
piecewise affine time assumption. -/
theorem every_continuous_graph_path_between_distinct_named_vertices_with_vertex_free_open_time_interval_has_one_exact_full_geometric_edge_image
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (T:Finset (E×E))(V:Finset E)
 (ends:∀u∈T,u.1∈V∧u.2∈V)
 (cross:∀u∈T,∀v∈T,segment ℝ u.1 u.2=segment ℝ v.1 v.2∨
  segment ℝ u.1 u.2∩segment ℝ v.1 v.2⊆({u.1,u.2}:Set E)∩{v.1,v.2})
 (clear:∀u∈T,u.1≠u.2→ Disjoint (openSegment ℝ u.1 u.2) (V:Set E))
 (F:C(ℝ,E))(a b:ℝ)(ab:a< b)(ne:F a≠F b)
 (va:F a∈V)(vb:F b∈V)
 (inside:∀t∈Ioo a b,F t∈⋃u:↥T,segment ℝ u.val.1 u.val.2)
 (off:∀t∈Ioo a b,F t∉V):
 ∃u∈T,(u.1=F a∧u.2=F b∨u.1=F b∧u.2=F a)∧
  F '' Icc a b=segment ℝ (F a) (F b):=by
 classical
 let R:=F '' Ioo a b
 have rn:R.Nonempty:=(nonempty_Ioo.mpr ab).image _
 have rc:IsPreconnected R:=isPreconnected_Ioo.image F F.continuous.continuousOn
 have covered:R⊆⋃u:↥T,segment ℝ u.val.1 u.val.2:=by
   rintro x ⟨t,tm,rfl⟩;exact inside t tm
 have dis:Disjoint R (V:Set E):=by
   apply disjoint_left.mpr
   rintro x ⟨t,tm,rfl⟩ v;exact off t tm v
 obtain ⟨u,um,sub⟩:=every_nonempty_preconnected_subset_of_a_finite_embedded_segment_graph_off_its_named_vertices_lies_in_one_true_open_edge T V ends cross R rn rc covered dis
 have closed:IsClosed (segment ℝ u.1 u.2):=by
   rw [segment_eq_image_lineMap]
   have cm:Continuous (AffineMap.lineMap (k:=ℝ) u.1 u.2):=by
     change Continuous (fun t:ℝ=> t • (u.2-u.1)+u.1);fun_prop
   exact (isCompact_Icc.image cm).isClosed
 have sub0:Ioo a b⊆F ⁻¹' segment ℝ u.1 u.2:=by
   intro t tm;exact openSegment_subset_segment ℝ u.1 u.2 (sub ⟨t,tm,rfl⟩)
 have sub1:closure (Ioo a b)⊆F ⁻¹' segment ℝ u.1 u.2:=
   closure_minimal sub0 (closed.preimage F.continuous)
 rw [closure_Ioo ab.ne] at sub1
 have ea:F a∈segment ℝ u.1 u.2:=sub1 (left_mem_Icc.mpr ab.le)
 have eb:F b∈segment ℝ u.1 u.2:=sub1 (right_mem_Icc.mpr ab.le)
 have uv:u.1≠u.2:=by
   intro e
   rw [e,segment_same] at ea eb
   exact ne ((mem_singleton_iff.mp ea).trans (mem_singleton_iff.mp eb).symm)
 have endp(z:E)(zm:z∈V)(zs:z∈segment ℝ u.1 u.2):z=u.1∨z=u.2:=by
   by_contra no
   have q:=not_or.mp no
   exact disjoint_left.mp (clear u um uv) (mem_openSegment_of_ne_left_right (fun h=> q.1 h.symm) (fun h=> q.2 h.symm) zs) zm
 have same:(u.1=F a∧u.2=F b)∨(u.1=F b∧u.2=F a):=by
   rcases endp (F a) va ea with x|x <;> rcases endp (F b) vb eb with y|y
   · exact False.elim (ne (x.trans y.symm))
   · exact Or.inl ⟨x.symm,y.symm⟩
   · exact Or.inr ⟨y.symm,x.symm⟩
   · exact False.elim (ne (x.trans y.symm))
 have segEq:segment ℝ u.1 u.2=segment ℝ (F a) (F b):=by
   rcases same with ⟨x,y⟩|⟨x,y⟩
   · rw [x,y]
   · rw [x,y,segment_symm]
 have all:F '' Icc a b⊆segment ℝ (F a) (F b):=by
   rintro z ⟨t,tm,rfl⟩;rw [←segEq];exact sub1 tm
 refine ⟨u,um,same,subset_antisymm all ?_⟩
 intro z zm
 let D:ℝ→ℝ:=fun t=> dist (F t) (F a)
 have Dc:Continuous D:=F.continuous.dist continuous_const
 have rangeDist:dist z (F a)∈Icc (D a) (D b):=by
   rw [segment_eq_image_lineMap] at zm
   obtain ⟨s,sm,rfl⟩:=zm
   change (dist (F a) (F a)≤ dist (AffineMap.lineMap (k:=ℝ) (F a) (F b) s) (F a)) ∧
     dist (AffineMap.lineMap (k:=ℝ) (F a) (F b) s) (F a)≤ dist (F b) (F a)
   rw [dist_self,stockDistLineMapLeft,Real.norm_eq_abs,abs_of_nonneg sm.1,dist_comm (F b) (F a)]
   exact ⟨mul_nonneg sm.1 dist_nonneg,by simpa using mul_le_mul_of_nonneg_right sm.2 (dist_nonneg (x:=F a) (y:=F b))⟩
 obtain ⟨t,tm,te⟩:=intermediate_value_Icc ab.le Dc.continuousOn rangeDist
 refine ⟨t,tm,?_⟩
 apply every_nondegenerate_real_normed_segment_has_faithful_distance_to_its_first_endpoint (F a) (F b) ne (all ⟨t,tm,rfl⟩) zm
 exact te

end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Sorting an arbitrary finite collection of real marks in a
closed interval, including both endpoints, gives an exact consecutive
closed-cell cover, with every new open cell missing the entire
original mark book. The sequence is extended outside its finite
index range only by the already named right endpoint. -/
theorem every_finite_real_mark_book_with_two_distinct_interval_endpoints_has_one_exact_strictly_ordered_complete_consecutive_subdivision
 (M:Finset ℝ)(a b:ℝ)(ab:a< b)(am:a∈M)(bm:b∈M)
 (all:∀t∈M,t∈Icc a b):
 ∃n:ℕ,0< n∧M.card=n+1∧∃r:ℕ→ℝ,
   r 0=a∧r n=b∧
   (∀i≤ n,r i∈M)∧
   (∀t∈M,∃i≤ n,r i=t)∧
   (∀i j:ℕ,i< j→ j≤ n→ r i< r j)∧
   (∀i< n,Disjoint (Ioo (r i) (r (i+1))) (M:Set ℝ))∧
   Icc a b=⋃i:Fin n,Icc (r i.val) (r (i.val+1)):=by
 classical
 have big:1< M.card:=Finset.one_lt_card.mpr ⟨a,am,b,bm,ab.ne⟩
 let n:=M.card-1
 have np:0< n:=by dsimp [n];omega
 have card:M.card=n+1:=by dsimp [n];omega
 let p:Fin (n+1) ↪o ℝ:=M.orderEmbOfFin card
 let r:ℕ→ℝ:=fun i=> if h:i≤ n then p ⟨i,by omega⟩ else b
 have on(i:ℕ)(in_:i≤ n):r i=p ⟨i,by omega⟩:=dif_pos in_
 have marks(i:ℕ)(in_:i≤ n):r i∈M:=by rw [on i in_];exact M.orderEmbOfFin_mem card _
 have exhaustive(t:ℝ)(tm:t∈M):∃i≤ n,r i=t:=by
   have h:t∈range p:=by dsimp [p];rw [Finset.range_orderEmbOfFin];exact tm
   obtain ⟨i,ie⟩:=h
   refine ⟨i.val,by omega,?_⟩
   rw [on i.val (by omega)];exact ie
 have strict(i j:ℕ)(ij:i< j)(jn:j≤ n):r i< r j:=by
   rw [on i (by omega),on j jn]
   exact p.strictMono ij
 have weak(i j:ℕ)(ij:i≤ j)(jn:j≤ n):r i≤ r j:=by
   rcases eq_or_lt_of_le ij with e|e
   · rw [e]
   · exact (strict i j e jn).le
 have first:r 0=a:=by
   obtain ⟨i,in_,ie⟩:=exhaustive a am
   exact le_antisymm (ie ▸ weak 0 i (Nat.zero_le _) in_) (all _ (marks 0 (Nat.zero_le _))).1
 have last:r n=b:=by
   obtain ⟨i,in_,ie⟩:=exhaustive b bm
   exact le_antisymm (all _ (marks n le_rfl)).2 (ie ▸ weak i n in_ le_rfl)
 have gaps(i:ℕ)(hi:i< n):Disjoint (Ioo (r i) (r (i+1))) (M:Set ℝ):=by
   apply disjoint_left.mpr
   intro t tm tv
   obtain ⟨j,jn,je⟩:=exhaustive t tv
   by_cases ji:j≤ i
   · exact (not_lt_of_ge (je ▸ weak j i ji hi.le)) tm.1
   · have ge:i+1≤ j:=by omega
     exact (not_lt_of_ge (je ▸ weak (i+1) j ge jn)) tm.2
 refine ⟨n,np,card,r,first,last,marks,exhaustive,strict,gaps,?_⟩
 ext t;constructor
 · intro tm
   by_cases end_:t=b
   · refine mem_iUnion.mpr ⟨⟨n-1,by omega⟩,?_⟩
     change r (n-1)≤ t∧t≤ r (n-1+1)
     rw [show n-1+1=n by omega,last,end_]
     exact ⟨(all _ (marks (n-1) (by omega))).2,le_rfl⟩
   let A:=M.filter (fun q=> q≤ t)
   have An:A.Nonempty:=⟨a,Finset.mem_filter.mpr ⟨am,tm.1⟩⟩
   obtain ⟨q,qA,qmax⟩:=A.exists_max_image (fun z=> z) An
   obtain ⟨qm,qt⟩:=Finset.mem_filter.mp qA
   obtain ⟨i,in_,ie⟩:=exhaustive q qm
   have il:i< n:=by
     by_contra no
     have e:i=n:=by omega
     rw [e,last] at ie
     exact end_ (le_antisymm tm.2 (ie.symm ▸ qt))
   have tNext:t< r (i+1):=by
     by_contra no
     have mem:r (i+1)∈A:=Finset.mem_filter.mpr ⟨marks _ (by omega),le_of_not_gt no⟩
     have bad:=qmax _ mem
     change r (i+1)≤ q at bad
     exact (strict i (i+1) (by omega) (by omega)).not_ge (ie.symm ▸ bad)
   exact mem_iUnion.mpr ⟨⟨i,il⟩,ie.symm ▸ qt,tNext.le⟩
 · intro tm
   obtain ⟨i,ti⟩:=mem_iUnion.mp tm
   exact ⟨(all _ (marks i.val (by omega))).1.trans ti.1,ti.2.trans (all _ (marks (i.val+1) (by omega))).2⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A genuine closed loop with faithful half-open times, all of
whose consecutive closed time intervals have exactly their actual
straight endpoint-segment images, is a simple finite marked polygon.
The exact last/first seam and every named edge intersection follow
from the actual equality of loop labels, including the final time. -/
theorem every_closed_faithfully_timed_loop_with_exact_finite_consecutive_segment_images_has_one_simple_cyclic_polygon_with_all_original_vertex_and_edge_incidences
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (F:ℝ→ E)(n:ℕ)(n3:3≤ n)(r:ℕ→ℝ)
 (first:r 0=0)(last:r n=1)
 (incr:∀i j:ℕ,i< j→ j≤ n→ r i< r j)
 (seam:F 0=F 1)(faith:InjOn F (Ico (0:ℝ) 1))
 (edges:∀i:ℕ,i< n→ F '' Icc (r i) (r (i+1))=segment ℝ (F (r i)) (F (r (i+1))))
 (cover:Icc (0:ℝ) 1=⋃i:Fin n,Icc (r i.val) (r (i.val+1))):
 let x:ℕ→ E:=fun i=> F (r i)
 x 0=x n∧
 (∀i j:ℕ,i< j→ j< n→ x i≠x j)∧
 (∀i j:ℕ,i+2≤ j→ j+2≤ n+i→ j< n→
  Disjoint (segment ℝ (x i) (x (i+1))) (segment ℝ (x j) (x (j+1))))∧
 (∀i:ℕ,i+2≤ n→∀z∈segment ℝ (x i) (x (i+1)),z∈segment ℝ (x (i+1)) (x (i+2))→ z=x (i+1))∧
 (∀z∈segment ℝ (x (n-1)) (x n),z∈segment ℝ (x 0) (x 1)→ z=x n)∧
 F '' Icc (0:ℝ) 1=⋃i:Fin n,segment ℝ (x i.val) (x (i.val+1)):=by
 classical
 dsimp only
 let x:ℕ→ E:=fun i=> F (r i)
 have mono(i j:ℕ)(ij:i≤ j)(jn:j≤ n):r i≤ r j:=by
   rcases eq_or_lt_of_le ij with e|e
   · rw [e]
   · exact (incr i j e jn).le
 have bounds(i:ℕ)(in_:i≤ n):r i∈Icc (0:ℝ) 1:=by
   constructor
   · simpa only [first] using mono 0 i (Nat.zero_le _) in_
   · simpa only [last] using mono i n in_ le_rfl
 have tbounded(i:ℕ)(hi:i< n)(t:ℝ)(tm:t∈Icc (r i) (r (i+1))):t∈Icc (0:ℝ) 1:=
   ⟨(bounds i hi.le).1.trans tm.1,tm.2.trans (bounds (i+1) (by omega)).2⟩
 have precedes(i j:ℕ)(ij:i< j)(jn:j≤ n)(t s:ℝ)
    (tl:t≤ r i)(sr:r j≤ s):t< s:=(tl.trans_lt (incr i j ij jn)).trans_le sr
 have finalTime(i:ℕ)(hi:i< n)(t:ℝ)(tm:t∈Icc (r i) (r (i+1)))(atEnd:t=1):i+1=n:=by
   by_contra h
   have lt:i+1< n:=by omega
   have q:=incr (i+1) n lt le_rfl
   rw [last] at q
   linarith [tm.2]
 have noSeamEarly(t:ℝ)(tm:t∈Ico (0:ℝ) 1)(tp:0< t):F t≠F 1:=by
   intro e
   have z:F t=F 0:=e.trans seam.symm
   have eq:=faith tm (show (0:ℝ)∈Ico 0 1 from ⟨le_rfl,zero_lt_one⟩) z
   exact tp.ne' eq
 refine ⟨by simpa only [x,first,last] using seam,?_,?_,?_,?_,?_⟩
 · intro i j ij jn eq
   have iB:r i∈Ico (0:ℝ) 1:=⟨(bounds i (by omega)).1,by simpa only [last] using incr i n (by omega) le_rfl⟩
   have jB:r j∈Ico (0:ℝ) 1:=⟨(bounds j jn.le).1,by simpa only [last] using incr j n jn le_rfl⟩
   exact (incr i j ij jn.le).ne (faith iB jB eq)
 · intro i j ij apart jn
   have in_:i< n:=by omega
   apply disjoint_left.mpr
   intro z zi zj
   change z∈segment ℝ (F (r i)) (F (r (i+1))) at zi
   change z∈segment ℝ (F (r j)) (F (r (j+1))) at zj
   rw [←edges i in_] at zi;rw [←edges j jn] at zj
   obtain ⟨t,tm,te⟩:=zi;obtain ⟨s,sm,se⟩:=zj
   have ts:t< s:=precedes (i+1) j (by omega) jn.le t s tm.2 sm.1
   have tB:=tbounded i in_ t tm
   have sB:=tbounded j jn s sm
   have tI:t∈Ico (0:ℝ) 1:=⟨tB.1,ts.trans_le sB.2⟩
   by_cases e:s=1
   · have je:=finalTime j jn s sm e
     have ip:0< i:=by omega
     have rt:0< r i:=by simpa only [first] using incr 0 i ip in_.le
     exact noSeamEarly t tI (rt.trans_le tm.1) (te.trans (by rw [e] at se;exact se.symm))
   · have sI:s∈Ico (0:ℝ) 1:=⟨sB.1,lt_of_le_of_ne sB.2 e⟩
     exact ts.ne (faith tI sI (te.trans se.symm))
 · intro i ii z zi zj
   change z∈segment ℝ (F (r i)) (F (r (i+1))) at zi
   change z∈segment ℝ (F (r (i+1))) (F (r (i+2))) at zj
   rw [←edges i (by omega)] at zi;rw [←edges (i+1) (by omega)] at zj
   obtain ⟨t,tm,te⟩:=zi;obtain ⟨s,sm,se⟩:=zj
   have tB:=tbounded i (by omega) t tm
   have sB:=tbounded (i+1) (by omega) s sm
   have tI:t∈Ico (0:ℝ) 1:=⟨tB.1,tm.2.trans_lt (by simpa only [last] using incr (i+1) n (by omega) le_rfl)⟩
   by_cases e:s=1
   · have je:=finalTime (i+1) (by omega) s (by simpa only [Nat.add_assoc] using sm) e
     have ip:0< i:=by omega
     have rt:0< r i:=by simpa only [first] using incr 0 i ip (by omega)
     exact False.elim (noSeamEarly t tI (rt.trans_le tm.1) (te.trans (by rw [e] at se;exact se.symm)))
   · have sI:s∈Ico (0:ℝ) 1:=⟨sB.1,lt_of_le_of_ne sB.2 e⟩
     have eq:=faith tI sI (te.trans se.symm)
     have time:t=r (i+1):=le_antisymm tm.2 (eq.symm ▸ sm.1)
     exact te.symm.trans (congrArg F time)
 · intro z zi zj
   have prev:n-1+1=n:=by omega
   change z∈segment ℝ (F (r (n-1))) (F (r n)) at zi
   change z∈segment ℝ (F (r 0)) (F (r 1)) at zj
   have zi':z∈segment ℝ (F (r (n-1))) (F (r (n-1+1))):=by simpa only [prev] using zi
   rw [←edges (n-1) (by omega)] at zi'
   rw [←edges 0 (by omega)] at zj
   obtain ⟨t,tm,te⟩:=zi';obtain ⟨s,sm,se⟩:=zj
   have st:s< t:=precedes 1 (n-1) (by omega) (by omega) s t sm.2 tm.1
   have tB:=tbounded (n-1) (by omega) t tm
   have sB:=tbounded 0 (by omega) s sm
   by_cases e:t=1
   · exact te.symm.trans (congrArg F (e.trans last.symm))
   · have tI:t∈Ico (0:ℝ) 1:=⟨tB.1,lt_of_le_of_ne tB.2 e⟩
     have sI:s∈Ico (0:ℝ) 1:=⟨sB.1,st.trans tI.2⟩
     exact False.elim (st.ne (faith sI tI (se.trans te.symm)))
 · have eq:=congrArg (fun A:Set ℝ=> F '' A) cover
   rw [image_iUnion] at eq
   rw [eq]
   apply iUnion_congr
   intro i;exact edges i.val i.isLt
end
end GenuineControlledDiskTaming
end

end
section
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A true continuously timed simple closed loop whose entire
geometric image is an exact finite embedded straight segment graph
has a genuine simple marked polygonal presentation, even if its
original time parametrization is not piecewise linear. Every named
geometric graph vertex is visited by the subdivision, and all
original straight edge incidences and the cyclic seam are exact.
Three separated original time marks are retained, so no degenerate
one-edge or two-edge loop is introduced. -/
theorem every_faithfully_timed_closed_loop_whose_image_is_a_finite_embedded_segment_graph_has_one_exact_simple_marked_polygonal_presentation
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (T:Finset (E×E))(V:Finset E)
 (ends:∀u∈T,u.1∈V∧u.2∈V)
 (cross:∀u∈T,∀v∈T,segment ℝ u.1 u.2=segment ℝ v.1 v.2∨
  segment ℝ u.1 u.2∩segment ℝ v.1 v.2⊆({u.1,u.2}:Set E)∩{v.1,v.2})
 (clear:∀u∈T,u.1≠u.2→ Disjoint (openSegment ℝ u.1 u.2) (V:Set E))
 (F:C(ℝ,E))(seam:F 0=F 1)(faith:InjOn F (Ico (0:ℝ) 1))
 (im:F '' Icc (0:ℝ) 1=⋃u:↥T,segment ℝ u.val.1 u.val.2)
 (vm:F 0∈V∧F (1/3)∈V∧F (2/3)∈V):
 ∃n:ℕ,3≤ n∧∃r:ℕ→ℝ,
   r 0=0∧r n=1∧(∀i j:ℕ,i< j→ j≤ n→ r i< r j)∧
   (∀t∈Icc (0:ℝ) 1,F t∈V→∃i≤ n,r i=t)∧
   (∀i≤ n,F (r i)∈V)∧
   let x:ℕ→ E:=fun i=> F (r i)
   x 0=x n∧
   (∀i j:ℕ,i< j→ j< n→ x i≠x j)∧
   (∀i j:ℕ,i+2≤ j→ j+2≤ n+i→ j< n→ Disjoint (segment ℝ (x i) (x (i+1))) (segment ℝ (x j) (x (j+1))))∧
   (∀i:ℕ,i+2≤ n→∀z∈segment ℝ (x i) (x (i+1)),z∈segment ℝ (x (i+1)) (x (i+2))→ z=x (i+1))∧
   (∀z∈segment ℝ (x (n-1)) (x n),z∈segment ℝ (x 0) (x 1)→ z=x n)∧
   F '' Icc (0:ℝ) 1=⋃i:Fin n,segment ℝ (x i.val) (x (i.val+1)):=by
 classical
 let A:Set ℝ:=Ico (0:ℝ) 1∩F ⁻¹' (V:Set E)
 have Af:A.Finite:=by
   apply Set.Finite.of_finite_image (f:=F)
   · apply V.finite_toSet.subset
     rintro z ⟨t,tm,rfl⟩;exact tm.2
   · exact faith.mono inter_subset_left
 let M:=insert 1 Af.toFinset
 have exactM(t:ℝ):t∈M↔t∈Icc (0:ℝ) 1∧F t∈V:=by
   constructor
   · intro tm
     rcases Finset.mem_insert.mp tm with rfl|tm
     · exact ⟨⟨zero_le_one,le_rfl⟩,seam ▸ vm.1⟩
     · have h:t∈A:=Af.mem_toFinset.mp tm
       exact ⟨⟨h.1.1,h.1.2.le⟩,h.2⟩
   · rintro ⟨tm,vt⟩
     by_cases e:t=1
     · rw [e];exact Finset.mem_insert_self _ _
     · exact Finset.mem_insert_of_mem (Af.mem_toFinset.mpr ⟨⟨tm.1,lt_of_le_of_ne tm.2 e⟩,vt⟩)
 have m0:0∈M:=(exactM 0).mpr ⟨⟨le_rfl,zero_le_one⟩,vm.1⟩
 have m1:1∈M:=(exactM 1).mpr ⟨⟨zero_le_one,le_rfl⟩,seam ▸ vm.1⟩
 have mthird:(1/3:ℝ)∈M:=(exactM _).mpr ⟨⟨by norm_num,by norm_num⟩,vm.2.1⟩
 have mtwothird:(2/3:ℝ)∈M:=(exactM _).mpr ⟨⟨by norm_num,by norm_num⟩,vm.2.2⟩
 have four:({0,1/3,2/3,1}:Finset ℝ)⊆M:=by
   intro t tm
   simp only [Finset.mem_insert,Finset.mem_singleton] at tm
   rcases tm with rfl|rfl|rfl|rfl
   · exact m0
   · exact mthird
   · exact mtwothird
   · exact m1
 have fourCard:4≤ M.card:=by
   have h:=Finset.card_le_card four
   norm_num at h
   exact h
 obtain ⟨n,np,cn,r,r0,rn,marks,exhaustive,incr,gaps,cover⟩:=
   every_finite_real_mark_book_with_two_distinct_interval_endpoints_has_one_exact_strictly_ordered_complete_consecutive_subdivision M 0 1 zero_lt_one m0 m1
   (fun t m=>((exactM t).mp m).1)
 have n3:3≤ n:=by omega
 have bounds(i:ℕ)(in_:i≤ n):r i∈Icc (0:ℝ) 1:=((exactM _).mp (marks i in_)).1
 have vmr(i:ℕ)(in_:i≤ n):F (r i)∈V:=((exactM _).mp (marks i in_)).2
 have edge(i:ℕ)(hi:i< n):F '' Icc (r i) (r (i+1))=segment ℝ (F (r i)) (F (r (i+1))):=by
   have ab:r i< r (i+1):=incr i (i+1) (by omega) (by omega)
   have ai:r i∈Ico (0:ℝ) 1:=⟨(bounds i hi.le).1,ab.trans_le (bounds (i+1) (by omega)).2⟩
   have ne:F (r i)≠F (r (i+1)):=by
     intro e
     by_cases h:r (i+1)=1
     · have last:i+1=n:=by
         by_contra no
         have q:=incr (i+1) n (by omega) le_rfl
         rw [h,rn] at q;exact lt_irrefl _ q
       have ip:0< i:=by omega
       have pos:0< r i:=by simpa only [r0] using incr 0 i ip hi.le
       rw [h,←seam] at e
       exact pos.ne' (faith ai ⟨le_rfl,zero_lt_one⟩ e)
     · have bi:r (i+1)∈Ico (0:ℝ) 1:=⟨(bounds (i+1) (by omega)).1,lt_of_le_of_ne (bounds (i+1) (by omega)).2 h⟩
       exact ab.ne (faith ai bi e)
   have interval(t:ℝ)(tm:t∈Ioo (r i) (r (i+1))):t∈Icc (0:ℝ) 1:=
     ⟨(bounds i hi.le).1.trans tm.1.le,tm.2.le.trans (bounds (i+1) (by omega)).2⟩
   have good(t:ℝ)(tm:t∈Ioo (r i) (r (i+1))):F t∈⋃u:↥T,segment ℝ u.val.1 u.val.2:=by
     rw [←im];exact ⟨t,interval t tm,rfl⟩
   have off(t:ℝ)(tm:t∈Ioo (r i) (r (i+1))):F t∉V:=by
     intro tv
     exact (disjoint_left.mp (gaps i hi)) tm ((exactM t).mpr ⟨interval t tm,tv⟩)
   obtain ⟨_,_,_,eq⟩:=every_continuous_graph_path_between_distinct_named_vertices_with_vertex_free_open_time_interval_has_one_exact_full_geometric_edge_image T V ends cross clear F (r i) (r (i+1)) ab ne (vmr i hi.le) (vmr (i+1) (by omega)) good off
   exact eq
 refine ⟨n,n3,r,r0,rn,incr,fun t tm vt=> exhaustive t ((exactM t).mpr ⟨tm,vt⟩),vmr,?_⟩
 exact every_closed_faithfully_timed_loop_with_exact_finite_consecutive_segment_images_has_one_simple_cyclic_polygon_with_all_original_vertex_and_edge_incidences F n n3 r r0 rn incr seam faith edge cover
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- The actual unit circle has a continuous single-period
parametrization by the entire real line; over one closed unit
period it is onto, and over the corresponding half-open unit
period it is injective. -/
theorem every_actual_unit_circle_has_one_complete_continuous_closed_unit_period_with_faithful_half_open_times:
 ∃C₀:C(ℝ,Circle),C₀ 0=C₀ 1∧InjOn C₀ (Ico (0:ℝ) 1)∧
 C₀ '' Icc (0:ℝ) 1=univ:=by
 let W:=2*Real.pi
 have wp:0< W:=by dsimp [W];positivity
 let C₀:C(ℝ,Circle):=⟨fun t=> Circle.exp (W*t),Circle.exp.continuous.comp (continuous_const.mul continuous_id)⟩
 refine ⟨C₀,?_,?_,?_⟩
 · change Circle.exp (W*0)=Circle.exp (W*1)
   simp [W]
 · intro s sm t tm eq
   change Circle.exp (W*s)=Circle.exp (W*t) at eq
   obtain ⟨m,me⟩:=Circle.exp_eq_exp.mp eq
   change W*s=W*t+(m:ℝ)*W at me
   have q:W*(s-t-(m:ℝ))=0:=by nlinarith only [me]
   have diff:s-t-(m:ℝ)=0:=(mul_eq_zero.mp q).resolve_left wp.ne'
   have lo:(-1:ℝ)<(m:ℝ):=by linarith [sm.1,sm.2,tm.1,tm.2]
   have hi:(m:ℝ)<1:=by linarith [sm.1,sm.2,tm.1,tm.2]
   have lo':(-1:ℤ)< m:=by exact_mod_cast lo
   have hi':m<(1:ℤ):=by exact_mod_cast hi
   have mz:m=0:=by omega
   rw [mz,Int.cast_zero] at diff
   linarith
 · apply subset_antisymm (subset_univ _)
   intro z _
   let a:=z.val.arg
   have lo:-Real.pi< a:=Complex.neg_pi_lt_arg _
   have hi:a≤ Real.pi:=Complex.arg_le_pi _
   by_cases ap:0≤ a
   · refine ⟨a/W,⟨div_nonneg ap wp.le,?_⟩,?_⟩
     · apply (div_le_iff₀ wp).mpr
       dsimp [W];linarith
     · change Circle.exp (W*(a/W))=z
       rw [show W*(a/W)=a by field_simp [wp.ne']]
       exact Circle.exp_arg z
   · refine ⟨(a+W)/W,⟨div_nonneg (by dsimp [W];linarith) wp.le,?_⟩,?_⟩
     · exact (div_le_iff₀ wp).mpr (by linarith [le_of_not_ge ap])
     · change Circle.exp (W*((a+W)/W))=z
       rw [show W*((a+W)/W)=a+W by field_simp [wp.ne']]
       have e:Circle.exp (a+W)=Circle.exp a:=Circle.periodic_exp a
       exact e.trans (Circle.exp_arg z)

/-- Composing a genuine embedded circle with the canonical
single-period map gives exactly the whole original image and
one closed faithful half-open-time presentation. -/
theorem every_faithfully_embedded_actual_circle_has_one_complete_closed_continuously_timed_loop_with_faithful_half_open_times_and_exact_full_image
 {E:Type*}[TopologicalSpace E]
 (F:C(Circle,E))(fi:Function.Injective F):
 ∃G:C(ℝ,E),G 0=G 1∧InjOn G (Ico (0:ℝ) 1)∧G '' Icc (0:ℝ) 1=range F:=by
 obtain ⟨C₀,seam,inj,rangeC⟩:=every_actual_unit_circle_has_one_complete_continuous_closed_unit_period_with_faithful_half_open_times
 let G:C(ℝ,E):=F.comp C₀
 refine ⟨G,congrArg F seam,?_,?_⟩
 · intro s sm t tm e
   exact inj sm tm (fi e)
 · change (F∘C₀) '' Icc (0:ℝ) 1=range F
   calc
     (F ∘ C₀) '' Icc (0:ℝ) 1=F '' (C₀ '' Icc (0:ℝ) 1):=by
       ext y;constructor
       · rintro ⟨x,xm,rfl⟩;exact ⟨C₀ x,⟨x,xm,rfl⟩,rfl⟩
       · rintro ⟨z,⟨x,xm,rfl⟩,rfl⟩;exact ⟨x,xm,rfl⟩
     _=range F:=by rw [rangeC,image_univ]
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- An arbitrary continuous embedded circle whose geometric image
is a finite closed geometric segment book has a simple marked
polygonal presentation of that exact entire image. No assumption
that its original parametrization is piecewise affine and no
polygonal Schoenflies theorem are used to choose the cyclic order.
All initially named geometric marks can be retained as vertices. -/
theorem every_faithfully_embedded_actual_circle_with_finite_geometric_segment_book_image_has_one_true_simple_polygonal_presentation_retaining_every_named_geometric_vertex
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (F:C(Circle,E))(fi:Function.Injective F)(S:Finset (E×E))
 (im:range F=normedMaterialSegmentBook S)(W:Finset E)
 (wm:∀w∈W,w∈range F):
 ∃n:ℕ,3≤ n∧∃x:ℕ→ E,
 x 0=x n∧
 (∀i j:ℕ,i< j→ j< n→ x i≠x j)∧
 (∀i j:ℕ,i+2≤ j→ j+2≤ n+i→ j< n→
  Disjoint (segment ℝ (x i) (x (i+1))) (segment ℝ (x j) (x (j+1))))∧
 (∀i:ℕ,i+2≤ n→∀z∈segment ℝ (x i) (x (i+1)),z∈segment ℝ (x (i+1)) (x (i+2))→ z=x (i+1))∧
 (∀z∈segment ℝ (x (n-1)) (x n),z∈segment ℝ (x 0) (x 1)→ z=x n)∧
 range F=⋃i:Fin n,segment ℝ (x i.val) (x (i.val+1))∧
 ∀w∈W,∃i< n,x i=w:=by
 classical
 obtain ⟨G,closed,faith,full⟩:=every_faithfully_embedded_actual_circle_has_one_complete_closed_continuously_timed_loop_with_faithful_half_open_times_and_exact_full_image F fi
 let M:Finset E:=W∪{G 0,G (1/3),G (2/3)}
 have allM:∀w∈M,w∈normedMaterialSegmentBook S:=by
   intro w h
   rw [←im]
   rcases Finset.mem_union.mp h with old|new
   · exact wm w old
   · rw [←full]
     simp only [Finset.mem_insert,Finset.mem_singleton] at new
     rcases new with rfl|rfl|rfl
     · exact ⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩
     · exact ⟨1/3,⟨by norm_num,by norm_num⟩,rfl⟩
     · exact ⟨2/3,⟨by norm_num,by norm_num⟩,rfl⟩
 obtain ⟨V,mv,_,T,each,book,_,clear,cross⟩:=
   every_finite_real_normed_space_segment_book_has_an_exact_embedded_straight_graph_subdivision_with_only_common_endpoint_intersections S M allM
 have marks:G 0∈V∧G (1/3)∈V∧G (2/3)∈V:=by
   refine ⟨mv ?_,mv ?_,mv ?_⟩ <;> apply Finset.mem_union.mpr <;> right <;> simp
 have gImage:G '' Icc (0:ℝ) 1=⋃u:↥T,segment ℝ u.val.1 u.val.2:=by
   exact full.trans (im.trans book)
 obtain ⟨n,n3,r,r0,rn,strict,exhaustive,vertex,seam,distinct,far,adj,last,whole⟩:=
   every_faithfully_timed_closed_loop_whose_image_is_a_finite_embedded_segment_graph_has_one_exact_simple_marked_polygonal_presentation T V
     (fun u um=>⟨(each u um).1,(each u um).2.1⟩) cross clear G closed faith gImage marks
 let x:ℕ→ E:=fun i=> G (r i)
 refine ⟨n,n3,x,seam,distinct,far,adj,last,full.symm.trans whole,?_⟩
 intro w wh
 have wv:w∈V:=mv (Finset.mem_union.mpr (Or.inl wh))
 obtain ⟨t,tm,te⟩:=show w∈G '' Icc (0:ℝ) 1 by rw [full];exact wm w wh
 obtain ⟨i,in_,ie⟩:=exhaustive t tm (te.symm ▸ wv)
 by_cases il:i< n
 · exact ⟨i,il,by change G (r i)=w;rw [ie,te]⟩
 · have in_eq:i=n:=by omega
   have e:t=1:=ie.symm.trans (in_eq.symm ▸ rn)
   refine ⟨0,by omega,?_⟩
   change G (r 0)=w
   rw [r0,closed,←e,te]
end
end GenuineControlledDiskTaming
end

end




end

/- Source component Dec29EveryCompatibleAffineBoundaryBookBijectionOfTwoCompactConvexRawPolygonsWithHonestFanInterpolantsExtendsToOneExactRelativeFiniteAffineDiskEmbeddingV2; verified SHA256 2616f4f1ea9b79ecf73608ea5be22d05662920d14bcdedf566f2d727dd1c67d8. -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A relative finite-affine disk extension between two genuine
compact convex raw polygons, from compatible full boundary edge
labels and actual injective affine fan interpolants. The exact
common-center fan intersection theorem gives global faithfulness.
In contrast to the earlier qualitative radial boundary extension,
the resulting map has one literal finite closed convex affine
cover, so it can be composed and glued in a polygon ear induction. -/
theorem every_compatible_affine_boundary_book_bijection_of_two_compact_convex_raw_polygons_with_honest_fan_interpolants_extends_to_one_exact_relative_finite_affine_disk_embedding
 (K L:Set RawCoordinatePair)(kc:IsCompact K)(lc:IsCompact L)(kv:Convex ℝ K)(lv:Convex ℝ L)
 (c d:RawCoordinatePair)(ci:c∈interior K)(di:d∈interior L)
 (S:Finset (RawCoordinatePair×RawCoordinatePair))(sn:S.Nonempty)
 (rim:frontier K=normedMaterialSegmentBook S)
 (g:RawCoordinatePair→RawCoordinatePair)(bij:g '' frontier K=frontier L)(gi:InjOn g (frontier K))
 (A:↥S→RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair)(ai:∀u,Function.Injective (A u))
 (center:∀u,A u c=d)(edge:∀u,∀x∈segment ℝ u.val.1 u.val.2,A u x=g x):
 let Q(u:↥S):Set RawCoordinatePair:=convexHull ℝ ({c,u.val.1,u.val.2}:Set RawCoordinatePair)
 ∃F:C(K,RawCoordinatePair),Function.Injective F∧range F=L∧
  (∀x:K,x.val∈frontier K→F x=g x.val)∧
  K=⋃u,Q u∧(∀u,IsClosed (Q u)∧Convex ℝ (Q u))∧
  ∀u,∀x:K,x.val∈Q u→F x=A u x.val:=by
 classical
 dsimp only
 let Q(u:↥S):Set RawCoordinatePair:=convexHull ℝ ({c,u.val.1,u.val.2}:Set RawCoordinatePair)
 let R(u:↥S):Set RawCoordinatePair:=convexHull ℝ ({d,g u.val.1,g u.val.2}:Set RawCoordinatePair)
 have sfront(u:↥S):segment ℝ u.val.1 u.val.2⊆frontier K:=by
   intro x xm;rw [rim];exact mem_iUnion.mpr ⟨u,xm⟩
 have edgeImage(u:↥S):g '' segment ℝ u.val.1 u.val.2=segment ℝ (g u.val.1) (g u.val.2):=by
   rw [image_congr (fun x xm=>(edge u x xm).symm),image_segment,edge u _ (left_mem_segment ℝ _ _),edge u _ (right_mem_segment ℝ _ _)]
 have tfront(u:↥S):segment ℝ (g u.val.1) (g u.val.2)⊆frontier L:=by
   rw [←edgeImage,←bij]
   exact image_mono (sfront u)
 let T:=S.image (fun u=>(g u.1,g u.2))
 have tn:T.Nonempty:=by
   obtain ⟨u,um⟩:=sn
   exact ⟨(g u.1,g u.2),Finset.mem_image.mpr ⟨u,um,rfl⟩⟩
 have trim:frontier L=normedMaterialSegmentBook T:=by
   rw [←bij,rim]
   ext z;constructor
   · rintro ⟨x,xm,rfl⟩
     obtain ⟨u,um⟩:=mem_iUnion.mp xm
     exact mem_iUnion.mpr ⟨⟨(g u.val.1,g u.val.2),Finset.mem_image.mpr ⟨u.val,u.property,rfl⟩⟩,edgeImage u ▸ mem_image_of_mem g um⟩
   · intro h
     obtain ⟨u,um⟩:=mem_iUnion.mp h
     obtain ⟨v,vm,eq⟩:=Finset.mem_image.mp u.property
     let j:↥S:=⟨v,vm⟩
     have m:z∈segment ℝ (g j.val.1) (g j.val.2):=by
       change z∈segment ℝ ((g v.1,g v.2):RawCoordinatePair×RawCoordinatePair).1 ((g v.1,g v.2):RawCoordinatePair×RawCoordinatePair).2
       rw [eq]
       exact um
     rw [←edgeImage j] at m
     obtain ⟨x,xm,rfl⟩:=m
     exact ⟨x,mem_iUnion.mpr ⟨j,xm⟩,rfl⟩
 have qbook:K=⋃u,Q u:=
    (every_compact_convex_raw_polygon_with_exact_frontier_segment_book_has_exact_finite_triangle_fan_and_every_compatible_spoke_map_is_affine_on_it
        (V:=ℝ) K kc kv c ci S sn rim (fun _=>0) 0 (by intros;simp) (fun _=>AffineMap.const ℝ RawCoordinatePair 0)
        (by intro;simp) (by intros;rfl)).1
 have tbook:L=⋃u:↥T,convexHull ℝ ({d,u.val.1,u.val.2}:Set RawCoordinatePair):=
    (every_compact_convex_raw_polygon_with_exact_frontier_segment_book_has_exact_finite_triangle_fan_and_every_compatible_spoke_map_is_affine_on_it
        (V:=ℝ) L lc lv d di T tn trim (fun _=>0) 0 (by intros;simp) (fun _=>AffineMap.const ℝ RawCoordinatePair 0)
        (by intro;simp) (by intros;rfl)).1
 have rbook:L=⋃u,R u:=by
   rw [tbook]
   ext x;constructor
   · intro h
     obtain ⟨u,um⟩:=mem_iUnion.mp h
     obtain ⟨v,vm,eq⟩:=Finset.mem_image.mp u.property
     let j:↥S:=⟨v,vm⟩
     refine mem_iUnion.mpr ⟨j,?_⟩
     change x∈convexHull ℝ ({d,((g v.1,g v.2):RawCoordinatePair×RawCoordinatePair).1,((g v.1,g v.2):RawCoordinatePair×RawCoordinatePair).2}:Set RawCoordinatePair)
     rw [eq];exact um
   · intro h
     obtain ⟨u,um⟩:=mem_iUnion.mp h
     exact mem_iUnion.mpr ⟨⟨(g u.val.1,g u.val.2),Finset.mem_image.mpr ⟨u.val,u.property,rfl⟩⟩,um⟩
 have im(u:↥S):A u '' Q u=R u:=by
   change A u '' convexHull ℝ ({c,u.val.1,u.val.2}:Set RawCoordinatePair)=_
   rw [(A u).image_convexHull,image_insert_eq,image_pair,center,edge u _ (left_mem_segment ℝ _ _),edge u _ (right_mem_segment ℝ _ _)]
 have spoke(u:↥S)(q:RawCoordinatePair)(qm:q∈segment ℝ u.val.1 u.val.2)(t:ℝ):
    A u (AffineMap.lineMap (k:=ℝ) c q t)=AffineMap.lineMap (k:=ℝ) d (g q) t:=by
   rw [(A u).apply_lineMap,center,edge u q qm]
 have agree(u v:↥S)(x:RawCoordinatePair)(xm:x∈Q u)(ym:x∈Q v):A u x=A v x:=by
   have h:=every_exact_convex_polygon_triangle_fan_has_only_its_actual_common_frontier_radial_segments_as_intersections K kc kv c ci u.val.1 u.val.2 v.val.1 v.val.2 (sfront u) (sfront v)
   have m:x∈Q u∩Q v:=⟨xm,ym⟩
   change x∈convexHull ℝ ({c,u.val.1,u.val.2}:Set RawCoordinatePair)∩convexHull ℝ ({c,v.val.1,v.val.2}:Set RawCoordinatePair) at m
   rw [h] at m
   rcases m with e|m
   · have xc:x=c:=e
     rw [xc,center,center]
   · obtain ⟨q,qm⟩:=mem_iUnion.mp m
     obtain ⟨qb,qs⟩:=mem_iUnion.mp qm
     rw [segment_eq_image_lineMap] at qs
     obtain ⟨t,tm,rfl⟩:=qs
     rw [spoke u q qb.1,spoke v q qb.2]
 have pick(x:K):∃i,x.val∈Q i:=mem_iUnion.mp (qbook ▸ x.property)
 let G(x:K):RawCoordinatePair:=A (pick x).choose x.val
 have exactOn(i:↥S)(x:K)(xm:x.val∈Q i):G x=A i x.val:=agree _ i _ (pick x).choose_spec xm
 let P(i:↥S):Set K:=Subtype.val ⁻¹' Q i
 have full:(⋃i,P i)=univ:=by
   apply Set.eq_univ_of_forall
   intro x;obtain ⟨i,im⟩:=pick x;exact mem_iUnion.mpr ⟨i,im⟩
 have qc(i:↥S):IsClosed (Q i)∧Convex ℝ (Q i):=
    ⟨(show ({c,i.val.1,i.val.2}:Set RawCoordinatePair).Finite from by simp).isCompact_convexHull ℝ |>.isClosed,convex_convexHull ℝ _⟩
 have cont:Continuous G:=(locallyFinite_of_finite P).continuous full (fun i=>(qc i).1.preimage continuous_subtype_val)
   (fun i=>((A i).continuous_of_finiteDimensional.comp continuous_subtype_val).continuousOn.congr (fun x xm=>exactOn i x xm))
 let F:C(K,RawCoordinatePair):=⟨G,cont⟩
 have sub(i:↥S):Q i⊆K:=by intro x xm;rw [qbook];exact mem_iUnion.mpr ⟨i,xm⟩
 refine ⟨F,?_,?_,?_,qbook,qc,exactOn⟩
 · intro x y eq
   obtain ⟨i,imx⟩:=pick x
   obtain ⟨j,imy⟩:=pick y
   have e:A i x.val=A j y.val:=(exactOn i x imx).symm.trans (eq.trans (exactOn j y imy))
   have mx:A i x.val∈R i:=im i ▸ mem_image_of_mem _ imx
   have my:A i x.val∈R j:=e.symm ▸ (im j ▸ mem_image_of_mem (A j) imy)
   have h:=every_exact_convex_polygon_triangle_fan_has_only_its_actual_common_frontier_radial_segments_as_intersections L lc lv d di (g i.val.1) (g i.val.2) (g j.val.1) (g j.val.2) (tfront i) (tfront j)
   have m:A i x.val∈R i∩R j:=⟨mx,my⟩
   change A i x.val∈convexHull ℝ ({d,g i.val.1,g i.val.2}:Set RawCoordinatePair)∩convexHull ℝ ({d,g j.val.1,g j.val.2}:Set RawCoordinatePair) at m
   rw [h] at m
   rcases m with e0|m
   · have ex:x.val=c:=ai i ((Set.mem_singleton_iff.mp e0).trans (center i).symm)
     have ey:y.val=c:=ai j (e.symm.trans ((Set.mem_singleton_iff.mp e0).trans (center j).symm))
     exact Subtype.ext (ex.trans ey.symm)
   · obtain ⟨q,qm⟩:=mem_iUnion.mp m
     obtain ⟨qb,qs⟩:=mem_iUnion.mp qm
     have q1:=qb.1;have q2:=qb.2
     rw [←edgeImage i] at q1
     rw [←edgeImage j] at q2
     obtain ⟨p,pm,pe⟩:=q1
     obtain ⟨r,rm,re⟩:=q2
     have pr:p=r:=gi (sfront i pm) (sfront j rm) (pe.trans re.symm)
     subst r
     rw [segment_eq_image_lineMap] at qs
     obtain ⟨t,tm,te⟩:=qs
     have xi:x.val=AffineMap.lineMap (k:=ℝ) c p t:=ai i (by rw [spoke i p pm,pe,te])
     have yj:y.val=AffineMap.lineMap (k:=ℝ) c p t:=ai j (by rw [spoke j p rm,pe,te,e])
     exact Subtype.ext (xi.trans yj.symm)
 · ext z;constructor
   · rintro ⟨x,rfl⟩
     obtain ⟨u,um⟩:=pick x
     rw [rbook]
     refine mem_iUnion.mpr ⟨u,?_⟩
     change G x∈R u
     rw [exactOn u x um]
     exact im u ▸ mem_image_of_mem (A u) um
   · intro zm
     rw [rbook] at zm
     obtain ⟨u,um⟩:=mem_iUnion.mp zm
     rw [←im u] at um
     obtain ⟨x,xm,rfl⟩:=um
     exact ⟨⟨x,sub u xm⟩,exactOn u ⟨x,sub u xm⟩ xm⟩
 · intro x xm
   rw [rim] at xm
   obtain ⟨u,um⟩:=mem_iUnion.mp xm
   have q:x.val∈Q u:=by
     apply convexHull_mono (show ({u.val.1,u.val.2}:Set RawCoordinatePair)⊆{c,u.val.1,u.val.2} from fun _ h=>Or.inr h)
     rwa [convexHull_pair]
   change G x=g x.val
   rw [exactOn u x q,edge u x.val um]
end
end GenuineControlledDiskTaming

end

/- Source component Dec29EveryPiecewiseAffineBoundaryBijectionBetweenCompactConvexRawPolyhedralDisksExtendsExactlyToOneFiniteAffineEmbeddingWithAnyPrescribedInteriorCenterV4; verified SHA256 16d3701d90460b26421f9cce8b1767fa8a03da8b176ec79db2b7352b88e85b92. -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A genuine piecewise affine bijection between the full boundaries
of two compact convex raw polyhedra with interior extends by exact
nondegenerate center fans. No auxiliary affine interpolants need
be supplied: both are constructed from their genuine active
supporting rows and affine bases. The chosen centers are carried
to each other and every original boundary label is fixed to its
prescribed target. -/
theorem every_piecewise_affine_boundary_bijection_between_compact_convex_raw_polyhedral_disks_extends_exactly_to_one_finite_affine_embedding_with_any_prescribed_interior_center
 {I J:Type*}[Finite I][Finite J]
 (U:I→RawCoordinatePair→ᵃ[ℝ]ℝ)(V:J→RawCoordinatePair→ᵃ[ℝ]ℝ):
 let K:Set RawCoordinatePair:={z|∀i,0≤U i z}
 let L:Set RawCoordinatePair:={z|∀j,0≤V j z}
 ∀(kc:IsCompact K)(lc:IsCompact L)(kv:Convex ℝ K)(lv:Convex ℝ L)
 (c d:RawCoordinatePair)(ci:c∈interior K)(di:d∈interior L)
 (S:Finset (RawCoordinatePair×RawCoordinatePair))(sn:S.Nonempty)
 (proper:∀u∈S,u.1≠u.2)(rim:frontier K=normedMaterialSegmentBook S)
 (g:RawCoordinatePair→RawCoordinatePair)(bij:g '' frontier K=frontier L)(gi:InjOn g (frontier K))
 (E:↥S→RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair)
 (on:∀u,∀x∈segment ℝ u.val.1 u.val.2,g x=E u x),
 ∃F:C(K,RawCoordinatePair),Function.Injective F∧range F=L∧
  F ⟨c,interior_subset ci⟩=d∧
  (∀x:K,x.val∈frontier K→F x=g x.val)∧
  (∀q∈frontier K,∀t∈Icc (0:ℝ) 1,∀x:K,x.val=AffineMap.lineMap (k:=ℝ) c q t→F x=AffineMap.lineMap (k:=ℝ) d (g q) t)∧
  ∃n:ℕ,∃Q:Fin n→Set RawCoordinatePair,∃A:Fin n→RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair,
    K=⋃i,Q i∧(∀i,IsClosed (Q i)∧Convex ℝ (Q i))∧
    ∀i,∀x:K,x.val∈Q i→F x=A i x.val:=by
 classical
 dsimp only
 let K:Set RawCoordinatePair:={z|∀i,0≤U i z}
 let L:Set RawCoordinatePair:={z|∀j,0≤V j z}
 intro kc lc kv lv c d ci di S sn proper rim g bij gi E on
 have sf(u:↥S):segment ℝ u.val.1 u.val.2⊆frontier K:=by
   intro x xm;rw [rim];exact mem_iUnion.mpr ⟨u,xm⟩
 have im(u:↥S):g '' segment ℝ u.val.1 u.val.2=segment ℝ (g u.val.1) (g u.val.2):=by
   rw [image_congr (fun x xm=>on u x xm),image_segment,←on u _ (left_mem_segment ℝ _ _),←on u _ (right_mem_segment ℝ _ _)]
 have tf(u:↥S):segment ℝ (g u.val.1) (g u.val.2)⊆frontier L:=by
   rw [←im u,←bij]
   exact image_mono (sf u)
 have neq(u:↥S):g u.val.1≠g u.val.2:=fun e=>proper u.val u.property (gi (sf u (left_mem_segment ℝ _ _)) (sf u (right_mem_segment ℝ _ _)) e)
 have each(u:↥S):∃A:RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair,
   Function.Injective A∧A c=d∧∀x∈segment ℝ u.val.1 u.val.2,A x=g x:=by
   obtain ⟨_,_,_,_,_,B,bc,ba,bb⟩:=
     every_nondegenerate_boundary_segment_of_a_compact_raw_polyhedral_cell_has_one_actual_active_affine_supporting_row_and_an_affine_basis_with_any_interior_center U c u.val.1 u.val.2 ci (proper u.val u.property) (sf u)
   obtain ⟨_,_,_,_,_,D,dc,da,db⟩:=
     every_nondegenerate_boundary_segment_of_a_compact_raw_polyhedral_cell_has_one_actual_active_affine_supporting_row_and_an_affine_basis_with_any_interior_center V d (g u.val.1) (g u.val.2) di (neq u) (tf u)
   obtain ⟨A,vertices,_,inject⟩:=every_actual_affine_triangle_basis_admits_exact_affine_vertex_interpolation_and_is_injective_for_affine_independent_target_vertices B D
   have ac:A c=d:=by rw [←bc,vertices,dc]
   have ra:A u.val.1=g u.val.1:=(congrArg A ba.symm).trans ((vertices 1).trans da)
   have rb:A u.val.2=g u.val.2:=(congrArg A bb.symm).trans ((vertices 2).trans db)
   refine ⟨A,inject D.ind,ac,?_⟩
   intro x xm
   have e:=on u x xm
   rw [segment_eq_image_lineMap] at xm
   obtain ⟨t,tm,rfl⟩:=xm
   rw [e,A.apply_lineMap,(E u).apply_lineMap,ra,rb,←on u _ (left_mem_segment ℝ _ _),←on u _ (right_mem_segment ℝ _ _)]
 choose A ai ac ae using each
 obtain ⟨F,fi,rf,bound,cov,cc,law⟩:=
   every_compatible_affine_boundary_book_bijection_of_two_compact_convex_raw_polygons_with_honest_fan_interpolants_extends_to_one_exact_relative_finite_affine_disk_embedding
     K L kc lc kv lv c d ci di S sn rim g bij gi A ai ac ae
 let Q(u:↥S):Set RawCoordinatePair:=convexHull ℝ ({c,u.val.1,u.val.2}:Set RawCoordinatePair)
 let n:=Fintype.card ↥S
 let e:= (Fintype.equivFin ↥S).symm
 have center:F ⟨c,interior_subset ci⟩=d:=by
   obtain ⟨u,um⟩:=sn
   let j:↥S:=⟨u,um⟩
   exact (law j ⟨c,interior_subset ci⟩ (subset_convexHull ℝ _ (by simp))).trans (ac j)
 refine ⟨F,fi,rf,center,bound,?_,n,fun i=>Q (e i),fun i=>A (e i),?_,fun i=>cc (e i),fun i=>law (e i)⟩
 · intro q qm t tm x eq
   rw [rim] at qm
   obtain ⟨u,um⟩:=mem_iUnion.mp qm
   have qQ:q∈Q u:=by
     apply convexHull_mono (show ({u.val.1,u.val.2}:Set RawCoordinatePair)⊆{c,u.val.1,u.val.2} from fun _ h=>Or.inr h)
     rwa [convexHull_pair]
   have cQ:c∈Q u:=subset_convexHull ℝ _ (by simp)
   have xQ:x.val∈Q u:=by
     apply (cc u).2.segment_subset cQ qQ
     rw [segment_eq_image_lineMap]
     exact ⟨t,tm,eq.symm⟩
   rw [law u x xQ,eq,(A u).apply_lineMap,ac u,ae u q um]
 · change K=⋃i:Fin n,Q (e i)
   rw [cov]
   ext x;constructor
   · intro h
     obtain ⟨u,um⟩:=mem_iUnion.mp h
     obtain ⟨i,rfl⟩:=e.surjective u
     exact mem_iUnion.mpr ⟨i,um⟩
   · intro h
     obtain ⟨i,im⟩:=mem_iUnion.mp h
     exact mem_iUnion.mpr ⟨e i,im⟩
end
end GenuineControlledDiskTaming

end

/- Source component Dec30TheActualRawClosedUnitSquareIsTheIntersectionOfFourExplicitAffineHalfspacesWithAnExactFourEdgeFrontierBookV2; verified SHA256 3bea479dde0f3045ff8576f226ebeb848dd9607e7770194ec9896292cb8d6aec. -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

def stockRawSquareRows(i:Bool×Bool):RawCoordinatePair→ᵃ[ℝ]ℝ:=
 AffineMap.const ℝ RawCoordinatePair 1-
 (if i.2 then 1 else (-1:ℝ)) •
 (if i.1 then (LinearMap.fst ℝ ℝ ℝ).toAffineMap else (LinearMap.snd ℝ ℝ ℝ).toAffineMap)

/-- The actual raw unit square, in the max metric, has an honest
four-side affine halfspace representation and an exact proper
finite frontier segment book. All interior center coordinates
are exactly the strict unit-ball inequality. -/
theorem the_actual_raw_closed_unit_square_is_the_intersection_of_four_explicit_affine_halfspaces_with_an_exact_four_edge_frontier_book:
 let K:=closedBall (0:RawCoordinatePair) 1
 K={z|∀i:Bool×Bool,0 ≤ stockRawSquareRows i z}∧
 interior K=ball (0:RawCoordinatePair) 1∧
 ∃S:Finset (RawCoordinatePair×RawCoordinatePair),S.Nonempty∧(∀u∈S,u.1≠u.2)∧
   frontier K=normedMaterialSegmentBook S:=by
 classical
 dsimp only
 let K:=closedBall (0:RawCoordinatePair) 1
 have equiv(z:RawCoordinatePair):z∈K↔∀i:Bool×Bool,0 ≤ stockRawSquareRows i z:=by
   change z∈closedBall (0:RawCoordinatePair) 1↔_
   rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
   constructor
   · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨i,j⟩
     cases i <;> cases j <;> simp [stockRawSquareRows] <;> linarith
   · intro h
     have a:=h (true,false)
     have b:=h (true,true)
     have c:=h (false,false)
     have d:=h (false,true)
     simp [stockRawSquareRows] at a b c d
     exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
 have shape:K={z|∀i:Bool×Bool,0 ≤ stockRawSquareRows i z}:=Set.ext equiv
 have into:interior K=ball (0:RawCoordinatePair) 1:=interior_closedBall (0:RawCoordinatePair) one_ne_zero
 obtain ⟨S,eq⟩:=every_actual_raw_max_norm_sphere_has_an_exact_finite_closed_segment_book (0:RawCoordinatePair) 1 zero_le_one
 have rim:frontier K=normedMaterialSegmentBook S:=by
   rw [frontier_closedBall (0:RawCoordinatePair) one_ne_zero]
   exact eq
 have nei:(interior K).Nonempty:=⟨0,by rw [into];exact mem_ball_self zero_lt_one⟩
 let T:=S.filter (fun u=>u.1≠u.2)
 have tEq:frontier K=normedMaterialSegmentBook T:=
   every_finite_segment_book_cover_of_the_frontier_of_a_nonempty_interior_compact_convex_raw_polygon_can_discard_all_singleton_edges_exactly K
     (isCompact_closedBall _ _) (convex_closedBall _ _) nei S rim
 have tne:T.Nonempty:=by
   have x:((1:ℝ),0)∈frontier K:=by
     rw [frontier_closedBall (0:RawCoordinatePair) one_ne_zero,mem_sphere_zero_iff_norm,Prod.norm_def]
     norm_num
   rw [tEq] at x
   obtain ⟨u,_⟩:=mem_iUnion.mp x
   exact ⟨u.val,u.property⟩
 exact ⟨shape,into,T,tne,fun u um=>(Finset.mem_filter.mp um).2,tEq⟩
end
end GenuineControlledDiskTaming

end

/- Source component Dec30ActualAmbientFiniteAffineEarMovementJoinedV4; verified SHA256 7215ddfdac415430d62a623780b8c18c03a098b56845c478be73ea198c429e2b. -/
section
section
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- An actual nonconstant supporting affine inequality is strict
on the interior of any stock contained in its closed halfspace.
No assumption of full-dimensional cells outside the given
interior point. -/
theorem every_nonconstant_affine_halfspace_row_of_a_real_finite_polyhedral_region_is_strict_at_every_true_interior_point
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (K:Set E)(A:E→ᵃ[ℝ]ℝ)(sub:K⊆{x|0≤A x})
 (nonconstant:∃x y,A x≠A y):
 ∀p∈interior K,0<A p:=by
 intro p pi
 have pn:0≤A p:=sub (interior_subset pi)
 by_contra no
 have pz:A p=0:=le_antisymm (le_of_not_gt no) pn
 obtain ⟨x,y,ne⟩:=nonconstant
 let v:=x-y
 have vv:A.linear v=A x-A y:=A.linearMap_vsub x y
 have vn:A.linear v≠0:=by rw [vv];exact sub_ne_zero.mpr ne
 let q:=p+((-1:ℝ)/(A.linear v)) • v
 have qn:A q= -1:=by
   have e:A.linear (q-p)=A q-A p:=A.linearMap_vsub q p
   dsimp only [q] at e
   rw [add_sub_cancel_left,map_smul,smul_eq_mul,div_mul_cancel₀ _ vn,pz,sub_zero] at e
   exact e.symm
 obtain ⟨ε,ep,eb⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp pi)
 let t:=min (1/2:ℝ) (ε/(2*(‖q-p‖+1)))
 have tp:0<t:=lt_min (by norm_num) (div_pos ep (mul_pos (by norm_num) (by positivity)))
 let z:=AffineMap.lineMap (k:=ℝ) p q t
 have zd:dist z p=t*‖q-p‖:=by
   change dist (AffineMap.lineMap (k:=ℝ) p q t) p=_
   rw [dist_eq_norm,AffineMap.lineMap_apply_module',add_sub_cancel_right,norm_smul,Real.norm_of_nonneg tp.le]
 have zb:z∈ball p ε:=by
   rw [mem_ball,zd]
   have upper:t≤ε/(2*(‖q-p‖+1)):=min_le_right _ _
   apply (mul_le_mul_of_nonneg_right upper (norm_nonneg _)).trans_lt
   rw [div_mul_eq_mul_div]
   exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg (q-p)])
 have za:0≤A z:=sub (eb zb)
 change 0≤A (AffineMap.lineMap (k:=ℝ) p q t) at za
 rw [A.apply_lineMap,AffineMap.lineMap_apply_ring,pz,qn,mul_zero,zero_add] at za
 linarith
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A whole-frontier-fixed finite-affine self-homeomorphism of a
nonempty compact finite-halfspace stock extends by identity
outside its interior to one ambient homeomorphism with a finite
closed convex affine cover of the entire ambient space. Outside
banks are the actual nonconstant supporting halfspaces, not a
purported convex complement. Both global inverse and continuity
follow by exact closed gluing of the stock and its exterior. -/
theorem every_whole_frontier_fixed_finite_affine_self_homeomorphism_of_a_nonempty_compact_polyhedral_stock_extends_by_identity_to_an_ambient_finite_affine_homeomorphism
 {E I:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][Finite I]
 (R:I→E→ᵃ[ℝ]ℝ):
 let K:Set E:={x|∀i,0≤R i x}
 ∀(kc:IsCompact K)(kn:K.Nonempty)(F:C(K,E)),Function.Injective F→ range F=K→
 (∀x:K,x.val∈frontier K→F x=x.val)→
 ∀(n:ℕ)(Q:Fin n→Set E)(A:Fin n→E→ᵃ[ℝ]E), K=⋃i,Q i→
 (∀i,IsClosed (Q i)∧Convex ℝ (Q i))→
 (∀i,∀x:K,x.val∈Q i→F x=A i x.val)→
 ∃H:E≃ₜE,(∀x:K,H x.val=F x)∧(∀x∉interior K,H x=x)∧
  ∃m:ℕ,∃P:Fin m→Set E,∃B:Fin m→E→ᵃ[ℝ]E,
    (univ:Set E)=⋃i,P i∧(∀i,IsClosed (P i)∧Convex ℝ (P i))∧
    ∀i,∀x∈P i,H x=B i x:=by
 classical
 dsimp only
 let K:Set E:={x|∀i,0≤R i x}
 intro kc kn F fi rf fixed n Q A cov qc on
 letI:CompactSpace K:=isCompact_iff_compactSpace.mp kc
 let g:K→K:=fun x=>⟨F x,rf.le (mem_range_self x)⟩
 have gc:Continuous g:=F.continuous.subtype_mk _
 have gb:Function.Bijective g:=by
   constructor
   · intro x y e;exact fi (congrArg Subtype.val e)
   · intro x;obtain ⟨y,e⟩:=rf.symm.le x.property;exact ⟨y,Subtype.ext e⟩
 let h:K≃ₜK:=Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective g gb) gc
 have hf(x:K)(hm:x.val∈frontier K):h x=x:=Subtype.ext (fixed x hm)
 have hi(x:K)(hm:x.val∈frontier K):h.symm x=x:=by apply h.injective;rw [h.apply_symm_apply,hf x hm]
 let T:E→E:=fun x=>if e:x∈K then (h ⟨x,e⟩).val else x
 let U:E→E:=fun x=>if e:x∈K then (h.symm ⟨x,e⟩).val else x
 have TK(x:K):T x.val=(h x).val:=dif_pos x.property
 have UK(x:K):U x.val=(h.symm x).val:=dif_pos x.property
 have Tf(x:E)(no:x∉interior K):T x=x:=by
   by_cases e:x∈K
   · have fr:x∈frontier K:=⟨subset_closure e,no⟩
     rw [TK ⟨x,e⟩,hf ⟨x,e⟩ fr]
   · exact dif_neg e
 have Uf(x:E)(no:x∉interior K):U x=x:=by
   by_cases e:x∈K
   · have fr:x∈frontier K:=⟨subset_closure e,no⟩
     rw [UK ⟨x,e⟩,hi ⟨x,e⟩ fr]
   · exact dif_neg e
 have cover0:K∪(interior K)ᶜ=univ:=by
   apply Set.eq_univ_of_forall
   intro x
   by_cases e:x∈K
   · exact Or.inl e
   · exact Or.inr (fun q=>e (interior_subset q))
 have TC:Continuous T:=by
   rw [←continuousOn_univ,←cover0]
   apply ContinuousOn.union_of_isClosed _ _ kc.isClosed isOpen_interior.isClosed_compl
   · apply continuousOn_iff_continuous_restrict.mpr
     change Continuous (fun x:K=>T x.val)
     have eq:(fun x:K=>T x.val)=fun x=>(h x).val:=funext TK
     rw [eq]
     exact continuous_subtype_val.comp h.continuous
   · exact continuous_id.continuousOn.congr (fun x xm=>Tf x xm)
 have UC:Continuous U:=by
   rw [←continuousOn_univ,←cover0]
   apply ContinuousOn.union_of_isClosed _ _ kc.isClosed isOpen_interior.isClosed_compl
   · apply continuousOn_iff_continuous_restrict.mpr
     change Continuous (fun x:K=>U x.val)
     have eq:(fun x:K=>U x.val)=fun x=>(h.symm x).val:=funext UK
     rw [eq]
     exact continuous_subtype_val.comp h.symm.continuous
   · exact continuous_id.continuousOn.congr (fun x xm=>Uf x xm)
 have left:Function.LeftInverse U T:=by
   intro x
   by_cases e:x∈K
   · let y:K:=⟨x,e⟩
     change U (T y.val)=y.val
     rw [TK y,UK (h y),h.symm_apply_apply]
   · have eq:T x=x:=dif_neg e
     rw [eq]
     exact dif_neg e
 have right:Function.RightInverse U T:=by
   intro x
   by_cases e:x∈K
   · let y:K:=⟨x,e⟩
     change T (U y.val)=y.val
     rw [UK y,TK (h.symm y),h.apply_symm_apply]
   · have eq:U x=x:=dif_neg e
     rw [eq]
     exact dif_neg e
 let H:E≃ₜE:={toEquiv:={toFun:=T,invFun:=U,left_inv:=left,right_inv:=right},continuous_toFun:=TC,continuous_invFun:=UC}
 let J:={i:I//∃x y,R i x≠R i y}
 let M:=Fin n⊕J
 let P:M→Set E
   | .inl i=>Q i
   | .inr j=>{x|R j.val x≤0}
 let B:M→E→ᵃ[ℝ]E
   | .inl i=>A i
   | .inr _=>AffineMap.id ℝ E
 have exterior(j:J)(x:E)(xm:x∈P (.inr j)):x∉interior K:=by
   intro h
   have q:0<R j.val x:=every_nonconstant_affine_halfspace_row_of_a_real_finite_polyhedral_region_is_strict_at_every_true_interior_point K (R j.val) (fun z zm=>zm j.val) j.property x h
   exact (not_le_of_gt q) xm
 have cover:(univ:Set E)=⋃i,P i:=by
   apply Eq.symm
   apply Set.eq_univ_of_forall
   intro x
   by_cases e:x∈K
   · obtain ⟨i,im⟩:=mem_iUnion.mp (cov.le e)
     exact mem_iUnion.mpr ⟨Sum.inl i,im⟩
   · have bad:∃i,R i x<0:=by
       change ¬∀i,0≤R i x at e
       push_neg at e
       exact e
     obtain ⟨i,im⟩:=bad
     obtain ⟨p,pm⟩:=kn
     have non:∃a b,R i a≠R i b:=⟨x,p,fun eq=>by linarith [pm i]⟩
     exact mem_iUnion.mpr ⟨Sum.inr ⟨i,non⟩,im.le⟩
 have pc(i:M):IsClosed (P i)∧Convex ℝ (P i):=by
   rcases i with i|j
   · exact qc i
   · exact ⟨isClosed_le (R j.val).continuous_of_finiteDimensional continuous_const,(convex_Iic 0).affine_preimage (R j.val)⟩
 have law(i:M)(x:E)(xm:x∈P i):H x=B i x:=by
   rcases i with i|j
   · have h:x∈K:=cov.symm.le (mem_iUnion.mpr ⟨i,xm⟩)
     exact (TK ⟨x,h⟩).trans (on i ⟨x,h⟩ xm)
   · exact Tf x (exterior j x xm)
 letI:Fintype M:=Fintype.ofFinite M
 let m:=Fintype.card M
 let e:Fin m≃M:=(Fintype.equivFin M).symm
 refine ⟨H,fun x=>TK x,Tf,m,fun i=>P (e i),fun i=>B (e i),?_,fun i=>pc (e i),fun i=>law (e i)⟩
 rw [cover]
 ext x;constructor
 · intro h
   obtain ⟨i,im⟩:=mem_iUnion.mp h
   obtain ⟨j,rfl⟩:=e.surjective i
   exact mem_iUnion.mpr ⟨j,im⟩
 · intro h
   obtain ⟨i,im⟩:=mem_iUnion.mp h
   exact mem_iUnion.mpr ⟨e i,im⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- All the local ambient polygon ear moves supported by actual
compact finite-halfspace raw stocks can be performed by genuine
globally finite-affine homeomorphisms, with the entire complement
of the original interior fixed and every true boundary spoke
carried at its exact original affine time. -/
theorem any_two_interior_centers_of_a_compact_raw_polyhedral_stock_admit_one_global_finite_affine_ambient_spoke_move_fixing_the_entire_exterior_and_frontier
 {I:Type*}[Finite I](R:I→RawCoordinatePair→ᵃ[ℝ]ℝ):
 let K:Set RawCoordinatePair:={z|∀i,0≤R i z}
 ∀(kc:IsCompact K)(c d:RawCoordinatePair)(ci:c∈interior K)(di:d∈interior K),
 ∃H:RawCoordinatePair≃ₜRawCoordinatePair,H c=d∧
  (∀x∉interior K,H x=x)∧
  (∀q∈frontier K,∀t∈Icc (0:ℝ) 1,H (AffineMap.lineMap (k:=ℝ) c q t)=AffineMap.lineMap (k:=ℝ) d q t)∧
  ∃n:ℕ,∃Q:Fin n→Set RawCoordinatePair,∃A:Fin n→RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair,
    (univ:Set RawCoordinatePair)=⋃i,Q i∧(∀i,IsClosed (Q i)∧Convex ℝ (Q i))∧
    ∀i,∀x∈Q i,H x=A i x:=by
 classical
 dsimp only
 let K:Set RawCoordinatePair:={z|∀i,0≤R i z}
 intro kc c d ci di
 have kv:Convex ℝ K:=by
   have e:K=⋂i,(R i) ⁻¹' Ici 0:=by ext x;simp [K]
   rw [e]
   exact convex_iInter fun i=>(convex_Ici 0).affine_preimage (R i)
 have kn:K.Nonempty:=⟨c,interior_subset ci⟩
 have proper:K≠univ:=by
   obtain ⟨r,rr⟩:=(Metric.isBounded_iff_subset_closedBall (0:RawCoordinatePair)).mp kc.isBounded
   intro e
   let x:RawCoordinatePair:=(|r|+1,0)
   have xm:x∈K:=e.symm ▸ mem_univ x
   have h:‖x‖≤r:=mem_closedBall_zero_iff.mp (rr xm)
   change max ‖|r|+1‖ ‖(0:ℝ)‖≤r at h
   have q:‖|r|+1‖≤r:=(le_max_left _ _).trans h
   rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)] at q
   linarith [le_abs_self r]
 have front:(frontier K).Nonempty:=nonempty_frontier_iff.mpr ⟨kn,proper⟩
 obtain ⟨S,eq⟩:=every_compact_finite_closed_affine_halfspace_raw_polygon_has_exact_finite_whole_frontier_segment_book_from_its_nonconstant_active_rows R kc
 let T:=S.filter (fun u=>u.1≠u.2)
 have rim:frontier K=normedMaterialSegmentBook T:=
   every_finite_segment_book_cover_of_the_frontier_of_a_nonempty_interior_compact_convex_raw_polygon_can_discard_all_singleton_edges_exactly K kc kv ⟨c,ci⟩ S eq
 have tn:T.Nonempty:=by
   obtain ⟨x,xm⟩:=front
   rw [rim] at xm
   obtain ⟨u,_⟩:=mem_iUnion.mp xm
   exact ⟨u.val,u.property⟩
 obtain ⟨F,fi,rf,fc,fixed,spokes,n,Q,A,cov,qc,on⟩:=
   every_piecewise_affine_boundary_bijection_between_compact_convex_raw_polyhedral_disks_extends_exactly_to_one_finite_affine_embedding_with_any_prescribed_interior_center
    R R kc kc kv kv c d ci di T tn (fun u um=>(Finset.mem_filter.mp um).2) rim id (Set.image_id _) (fun _ _ _ _ e=>e)
    (fun _=>AffineMap.id ℝ RawCoordinatePair) (by intros;rfl)
 obtain ⟨H,read,fix,m,P,B,book,pc,law⟩:=
   every_whole_frontier_fixed_finite_affine_self_homeomorphism_of_a_nonempty_compact_polyhedral_stock_extends_by_identity_to_an_ambient_finite_affine_homeomorphism
    R kc kn F fi rf fixed n Q A cov qc on
 refine ⟨H,(read ⟨c,interior_subset ci⟩).trans fc,fix,?_,m,P,B,book,pc,law⟩
 intro q qm t tm
 let x:=AffineMap.lineMap (k:=ℝ) c q t
 have xm:x∈K:=by
   apply kv.segment_subset (interior_subset ci) (kc.isClosed.frontier_subset qm)
   rw [segment_eq_image_lineMap]
   exact ⟨t,tm,rfl⟩
 exact (read ⟨x,xm⟩).trans (spokes q qm t tm ⟨x,xm⟩ rfl)
end
end GenuineControlledDiskTaming
end

end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Finite true endpoint cut inequalities for an ear support are
enough to obtain a globally finite-affine ambient spoke move. A
bounding square is introduced with genuine strict clearance for
the two centers and both marked ends. Thus the support is genuinely
compact polyhedral rather than a circular cutoff. -/
theorem finite_actual_nonconstant_affine_cut_rows_with_strict_ear_centers_and_two_active_end_marks_admit_a_global_finite_affine_ambient_spoke_move_fixing_every_point_with_any_nonpositive_row
 {I:Type*}[Finite I](R:I→RawCoordinatePair→ᵃ[ℝ]ℝ)
 (nz:∀i,∃x y,R i x≠R i y)
 (a b p q:RawCoordinatePair)
 (ai:∀i,0<R i a)(bi:∀i,0<R i b)(pm:∀i,0≤R i p)(qm:∀i,0≤R i q)
 (pa:∃i,R i p=0)(qa:∃i,R i q=0):
 ∃H:RawCoordinatePair≃ₜRawCoordinatePair,H a=b∧
  (∀x,(∃i,R i x≤0)→H x=x)∧
  (∀t∈Icc (0:ℝ) 1,H (AffineMap.lineMap (k:=ℝ) a p t)=AffineMap.lineMap (k:=ℝ) b p t)∧
  (∀t∈Icc (0:ℝ) 1,H (AffineMap.lineMap (k:=ℝ) a q t)=AffineMap.lineMap (k:=ℝ) b q t)∧
  ∃n:ℕ,∃Q:Fin n→Set RawCoordinatePair,∃A:Fin n→RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair,
    (univ:Set RawCoordinatePair)=⋃i,Q i∧(∀i,IsClosed (Q i)∧Convex ℝ (Q i))∧
    ∀i,∀x∈Q i,H x=A i x:=by
 classical
 let M:ℝ:=1+‖a‖+‖b‖+‖p‖+‖q‖
 have Mp:0<M:=by dsimp [M];positivity
 let L:RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair:=((M⁻¹) • (LinearMap.id:RawCoordinatePair→ₗ[ℝ]RawCoordinatePair)).toAffineMap
 let J:=I⊕(Bool×Bool)
 let P:J→RawCoordinatePair→ᵃ[ℝ]ℝ
   | .inl i=>R i
   | .inr j=>(stockRawSquareRows j).comp L
 let K:Set RawCoordinatePair:={z|∀i,0≤P i z}
 let U:Set RawCoordinatePair:={z|∀i,0≤R i z}
 let V:=closedBall (0:RawCoordinatePair) M
 have lnorm(x:RawCoordinatePair):‖L x‖=M⁻¹*‖x‖:=by
   change ‖M⁻¹ • x‖=_
   rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr Mp)]
 have square:=the_actual_raw_closed_unit_square_is_the_intersection_of_four_explicit_affine_halfspaces_with_an_exact_four_edge_frontier_book.1
 have lm(x:RawCoordinatePair):L x∈closedBall (0:RawCoordinatePair) 1↔x∈V:=by
   change L x∈closedBall (0:RawCoordinatePair) 1↔x∈closedBall (0:RawCoordinatePair) M
   rw [mem_closedBall_zero_iff,mem_closedBall_zero_iff,lnorm,inv_mul_eq_div,div_le_iff₀ Mp,one_mul]
 have shape:K=U∩V:=by
   ext x;constructor
   · intro xm
     have a:x∈U:=fun i=>xm (.inl i)
     have h:L x∈{z|∀j:Bool×Bool,0 ≤ stockRawSquareRows j z}:=fun j=>xm (.inr j)
     exact ⟨a,(lm x).mp (square.symm ▸ h)⟩
   · intro xm i
     rcases i with i|j
     · exact xm.1 i
     · have h:L x∈{z|∀j:Bool×Bool,0 ≤ stockRawSquareRows j z}:=square ▸ (lm x).mpr xm.2
       exact h j
 have uc:IsClosed U:=by
   have e:U=⋂i,(R i) ⁻¹' Ici 0:=by ext x;simp [U]
   rw [e]
   exact isClosed_iInter fun i=>isClosed_Ici.preimage (R i).continuous_of_finiteDimensional
 have compactUV:IsCompact (U∩V):=(isCompact_closedBall (0:RawCoordinatePair) M).of_isClosed_subset (uc.inter isClosed_closedBall) inter_subset_right
 have kc:IsCompact K:=shape.symm ▸ compactUV
 let O:Set RawCoordinatePair:=⋂i,(R i) ⁻¹' Ioi 0
 have oo:IsOpen O:=isOpen_iInter_of_finite fun i=>isOpen_Ioi.preimage (R i).continuous_of_finiteDimensional
 have Osub:O⊆U:=by
   intro x xm i
   exact (show 0<R i x from mem_iInter.mp xm i).le
 have inner(x:RawCoordinatePair)(inside:∀i,0<R i x)(small:‖x‖<M):x∈interior K:=by
   apply mem_interior_iff_mem_nhds.mpr
   have xm:x∈O∩ball (0:RawCoordinatePair) M:=⟨mem_iInter.mpr inside,mem_ball_zero_iff.mpr small⟩
   exact Filter.mem_of_superset ((oo.inter isOpen_ball).mem_nhds xm)
     (fun y ym=>shape.symm ▸ ⟨Osub ym.1,ball_subset_closedBall ym.2⟩)
 have smalla:‖a‖<M:=by dsimp [M];linarith [norm_nonneg b,norm_nonneg p,norm_nonneg q]
 have smallb:‖b‖<M:=by dsimp [M];linarith [norm_nonneg a,norm_nonneg p,norm_nonneg q]
 have smallp:‖p‖<M:=by dsimp [M];linarith [norm_nonneg a,norm_nonneg b,norm_nonneg q]
 have smallq:‖q‖<M:=by dsimp [M];linarith [norm_nonneg a,norm_nonneg b,norm_nonneg p]
 have no(x:RawCoordinatePair)(e:∃i,R i x≤0):x∉interior K:=by
   obtain ⟨i,im⟩:=e
   intro h
   have gt:=every_nonconstant_affine_halfspace_row_of_a_real_finite_polyhedral_region_is_strict_at_every_true_interior_point
     K (R i) (fun z zm=>zm (.inl i)) (nz i) x h
   exact im.not_gt gt
 have pf:p∈frontier K:=by
   have h:p∈K:=shape.symm ▸ ⟨pm,mem_closedBall_zero_iff.mpr smallp.le⟩
   exact ⟨subset_closure h,no p (by obtain ⟨i,e⟩:=pa;exact ⟨i,e.le⟩)⟩
 have qf:q∈frontier K:=by
   have h:q∈K:=shape.symm ▸ ⟨qm,mem_closedBall_zero_iff.mpr smallq.le⟩
   exact ⟨subset_closure h,no q (by obtain ⟨i,e⟩:=qa;exact ⟨i,e.le⟩)⟩
 obtain ⟨H,ab,fix,spokes,n,Q,A,cov,qc,law⟩:=
   any_two_interior_centers_of_a_compact_raw_polyhedral_stock_admit_one_global_finite_affine_ambient_spoke_move_fixing_the_entire_exterior_and_frontier
     P kc a b (inner a ai smalla) (inner b bi smallb)
 exact ⟨H,ab,fun x e=>fix x (no x e),spokes p pf,spokes q qf,n,Q,A,cov,qc,law⟩
end
end GenuineControlledDiskTaming

end

section
open OMA.S_mo_395834 Set Metric Topology 
namespace GenuineControlledDiskTaming
open ActualFoldingGrid
noncomputable section

/-- The actual nondegenerate empty-ear insertion of a simple plane
polygon is a genuinely finite-affine ambient homeomorphism, not
just a continuous radial homeomorphism. The original verified
geometric endpoint-separator inequalities are converted to raw
polyhedral halfspaces and bounded by an honest square. The
original full rest of the rim is fixed and both retained half
chords are carried at their exact affine time to the two new
ear edges. -/
theorem every_genuine_empty_planar_polygon_ear_has_one_global_finite_affine_ambient_spoke_move_fixing_the_entire_remaining_original_edge_book
 {J:Type*}[Finite J](p q b:Plane)(np:p∉segment ℝ q b)(nq:q∉segment ℝ p b)(u v:J→Plane)
 (edges:∀j,Disjoint (stockEarTriangle p q b) (segment ℝ (u j) (v j)) ∨
   stockOutsideEdgeTouchesOnlyTheMarkedEarEnd p q b (u j) (v j) ∨
   stockOutsideEdgeTouchesOnlyTheMarkedEarEnd q p b (u j) (v j)):
 let a:=midpoint ℝ p q
 let Rest:=⋃j,segment ℝ (u j) (v j)
 ∃H:Plane≃ₜPlane,H a=b∧(∀x∈Rest,H x=x)∧
  (∀t∈Icc (0:ℝ) 1,H (AffineMap.lineMap (k:=ℝ) a p t)=AffineMap.lineMap (k:=ℝ) b p t)∧
  (∀t∈Icc (0:ℝ) 1,H (AffineMap.lineMap (k:=ℝ) a q t)=AffineMap.lineMap (k:=ℝ) b q t)∧
  ∃n:ℕ,∃Q:Fin n→Set Plane,∃A:Fin n→Plane→ᵃ[ℝ]Plane,
    (univ:Set Plane)=⋃i,Q i∧(∀i,IsClosed (Q i)∧Convex ℝ (Q i))∧
    ∀i,∀x∈Q i,H x=A i x:=by
 classical
 dsimp only
 let a:=midpoint ℝ p q
 let Rest:=⋃j,segment ℝ (u j) (v j)
 choose L h cut using fun j=>all_edges_of_any_genuinely_empty_triangular_ear_admit_finite_independently_checkable_endpoint_cuts p q b np nq (u j) (v j) (edges j)
 obtain ⟨P,pq,pb,_,pr⟩:=moving_a_genuine_interior_chord_point_and_its_ear_apex_leaves_a_strict_supporting_line_at_one_chord_end p q b np zero_lt_one le_rfl
 obtain ⟨Q,qp,qb,_,qr⟩:=moving_a_genuine_interior_chord_point_and_its_ear_apex_leaves_a_strict_supporting_line_at_one_chord_end q p b nq zero_lt_one le_rfl
 have pm:P a<P p:=the_literal_stock_midpoint_satisfies_every_strict_or_half_strict_chord_cut P p q (P p) le_rfl pq.le (Or.inr pq)
 have qm:Q a<Q q:=the_literal_stock_midpoint_satisfies_every_strict_or_half_strict_chord_cut Q p q (Q q) qp.le le_rfl (Or.inl qp)
 let I:=Unit⊕(Unit⊕J)
 let N:I→Plane→L[ℝ]ℝ:=Sum.elim (fun _=>P) (Sum.elim (fun _=>Q) L)
 let T:I→ℝ:=Sum.elim (fun _=>P p) (Sum.elim (fun _=>Q q) h)
 have nonzero(i:I):∃x:Plane,N i x=1:=by
   rcases i with _|i
   · exact pr
   rcases i with _|j
   · exact qr
   · exact (cut j).2.2.2.2.2.2
 have ain(i:I):N i a<T i:=by
   rcases i with _|i
   · exact pm
   rcases i with _|j
   · exact qm
   · exact (cut j).2.2.2.1
 have bin(i:I):N i b<T i:=by
   rcases i with _|i
   · exact pb
   rcases i with _|j
   · exact qb
   · exact (cut j).2.2.1
 have pin(i:I):N i p≤T i:=by
   rcases i with _|i
   · exact le_rfl
   rcases i with _|j
   · exact qp.le
   · exact (cut j).1
 have qin(i:I):N i q≤T i:=by
   rcases i with _|i
   · exact pq.le
   rcases i with _|j
   · exact le_rfl
   · exact (cut j).2.1
 let E:=originalStockPairLinearEquiv
 let E0:=E.toLinearMap.toAffineMap
 let E1:=E.symm.toLinearMap.toAffineMap
 let R(i:I):RawCoordinatePair→ᵃ[ℝ]ℝ:=AffineMap.const ℝ RawCoordinatePair (T i)-((N i).toLinearMap.comp E.symm.toLinearMap).toAffineMap
 have read(i:I)(x:Plane):R i (E x)=T i-N i x:=by
   change T i-N i (E.symm (E x))=_
   rw [E.symm_apply_apply]
 have nz(i:I):∃x y,R i x≠R i y:=by
   obtain ⟨x,xe⟩:=nonzero i
   refine ⟨E x,E 0,?_⟩
   rw [read,read,xe,map_zero]
   linarith
 have pa:∃i,R i (E p)=0:=⟨Sum.inl (),by rw [read];exact sub_self _⟩
 have qa:∃i,R i (E q)=0:=⟨Sum.inr (Sum.inl ()),by rw [read];exact sub_self _⟩
 obtain ⟨G,center,fix,spP,spQ,n,S,B,cov,sc,on⟩:=
   finite_actual_nonconstant_affine_cut_rows_with_strict_ear_centers_and_two_active_end_marks_admit_a_global_finite_affine_ambient_spoke_move_fixing_every_point_with_any_nonpositive_row
     R nz (E a) (E b) (E p) (E q)
      (fun i=>by rw [read];exact sub_pos.mpr (ain i))
      (fun i=>by rw [read];exact sub_pos.mpr (bin i))
      (fun i=>by rw [read];exact sub_nonneg.mpr (pin i))
      (fun i=>by rw [read];exact sub_nonneg.mpr (qin i)) pa qa
 let e:Plane≃ₜRawCoordinatePair:=E.toContinuousLinearEquiv.toHomeomorph
 let H:Plane≃ₜPlane:=e.trans (G.trans e.symm)
 have hx(x:Plane):H x=E.symm (G (E x)):=rfl
 have old(x:Plane)(xm:x∈Rest):H x=x:=by
   obtain ⟨j,jm⟩:=mem_iUnion.mp xm
   have cv:Convex ℝ {y:Plane|h j≤L j y}:=convex_halfSpace_ge (L j).toLinearMap.isLinear _
   have h0:h j≤L j x:=cv.segment_subset (cut j).2.2.2.2.1 (cut j).2.2.2.2.2.1 jm
   have hR:R (Sum.inr (Sum.inr j)) (E x)≤0:=by
     rw [read]
     exact sub_nonpos.mpr h0
   rw [hx,fix (E x) ⟨Sum.inr (Sum.inr j),hR⟩,E.symm_apply_apply]
 have sp(x:Plane)(t:ℝ):E (AffineMap.lineMap (k:=ℝ) a x t)=AffineMap.lineMap (k:=ℝ) (E a) (E x) t:=
   E0.apply_lineMap a x t
 have invsp(x y:RawCoordinatePair)(t:ℝ):E.symm (AffineMap.lineMap (k:=ℝ) x y t)=AffineMap.lineMap (k:=ℝ) (E.symm x) (E.symm y) t:=
   E1.apply_lineMap x y t
 have movedP(t:ℝ)(tm:t∈Icc 0 1):H (AffineMap.lineMap (k:=ℝ) a p t)=AffineMap.lineMap (k:=ℝ) b p t:=by
   rw [hx,sp,spP t tm,invsp,E.symm_apply_apply,E.symm_apply_apply]
 have movedQ(t:ℝ)(tm:t∈Icc 0 1):H (AffineMap.lineMap (k:=ℝ) a q t)=AffineMap.lineMap (k:=ℝ) b q t:=by
   rw [hx,sp,spQ t tm,invsp,E.symm_apply_apply,E.symm_apply_apply]
 let S'(i:Fin n):Set Plane:=E ⁻¹' S i
 let A'(i:Fin n):Plane→ᵃ[ℝ]Plane:=E1.comp ((B i).comp E0)
 have cov':(univ:Set Plane)=⋃i,S' i:=by
   apply Eq.symm;apply Set.eq_univ_of_forall
   intro x
   have xm:E x∈⋃i,S i:=cov.le (mem_univ _)
   obtain ⟨i,im⟩:=mem_iUnion.mp xm
   exact mem_iUnion.mpr ⟨i,im⟩
 have cc(i:Fin n):IsClosed (S' i)∧Convex ℝ (S' i):=
   ⟨(sc i).1.preimage E.toContinuousLinearEquiv.continuous,(sc i).2.linear_preimage E.toLinearMap⟩
 have law(i:Fin n)(x:Plane)(xm:x∈S' i):H x=A' i x:=by
   change E.symm (G (E x))=E.symm (B i (E x))
   rw [on i (E x) xm]
 refine ⟨H,?_,old,movedP,movedQ,n,S',A',cov',cc,law⟩
 rw [hx,center,E.symm_apply_apply]
end
end GenuineControlledDiskTaming

end





end

/- Source component Dec30ExactFiniteAffineRimParameterizationJoinedPage0V2; verified SHA256 d674dc623267e6c5988ae2ca4437e3dd6cf50428e54d9c3f7d57d2bba14a4d3e. -/
section
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A globally continuous, piecewise affine, fixed-orientation
reading of the four physical sides of the actual positive square.
The only repeated point on a complete closed period is its common
initial/final corner. -/
def stockClampUnit(t:ℝ):ℝ:=max 0 (min 1 t)

def stockPositiveSquarePerimeter(t:ℝ):ℝ×ℝ:=
 (1-stockClampUnit (t-1)+stockClampUnit (t-3),stockClampUnit t-stockClampUnit (t-2))

theorem stockClampUnit_low(t:ℝ)(h:t≤0):stockClampUnit t=0:=by
 unfold stockClampUnit;rw [min_eq_right (by linarith),max_eq_left h]

theorem stockClampUnit_mid(t:ℝ)(h:0≤t)(k:t≤1):stockClampUnit t=t:=by
 unfold stockClampUnit;rw [min_eq_right k,max_eq_right h]

theorem stockClampUnit_high(t:ℝ)(h:1≤t):stockClampUnit t=1:=by
 unfold stockClampUnit;rw [min_eq_left h,max_eq_right zero_le_one]

theorem stockPositiveSquarePerimeter_continuous:Continuous stockPositiveSquarePerimeter:=by
 unfold stockPositiveSquarePerimeter stockClampUnit;fun_prop

theorem stockPositiveSquarePerimeter_east(t:ℝ)(h:0≤t)(k:t≤1):
 stockPositiveSquarePerimeter t=(1,t):=by
 unfold stockPositiveSquarePerimeter
 rw [stockClampUnit_low (t-1) (by linarith),stockClampUnit_low (t-3) (by linarith),
   stockClampUnit_mid t h k,stockClampUnit_low (t-2) (by linarith)]
 simp

theorem stockPositiveSquarePerimeter_north(t:ℝ)(h:1≤t)(k:t≤2):
 stockPositiveSquarePerimeter t=(2-t,1):=by
 unfold stockPositiveSquarePerimeter
 rw [stockClampUnit_mid (t-1) (by linarith) (by linarith),
   stockClampUnit_low (t-3) (by linarith),stockClampUnit_high t h,
   stockClampUnit_low (t-2) (by linarith)]
 ext <;> simp <;> ring

theorem stockPositiveSquarePerimeter_west(t:ℝ)(h:2≤t)(k:t≤3):
 stockPositiveSquarePerimeter t=(0,3-t):=by
 unfold stockPositiveSquarePerimeter
 rw [stockClampUnit_high (t-1) (by linarith),stockClampUnit_low (t-3) (by linarith),
   stockClampUnit_high t (by linarith),stockClampUnit_mid (t-2) (by linarith) (by linarith)]
 ext <;> simp <;> ring

theorem stockPositiveSquarePerimeter_south(t:ℝ)(h:3≤t)(k:t≤4):
 stockPositiveSquarePerimeter t=(t-3,0):=by
 unfold stockPositiveSquarePerimeter
 rw [stockClampUnit_high (t-1) (by linarith),stockClampUnit_mid (t-3) (by linarith) (by linarith),
   stockClampUnit_high t (by linarith),stockClampUnit_high (t-2) (by linarith)]
 simp

def stockPositiveSquareRimBook:Set (ℝ×ℝ):=
 {z | (0≤z.1∧z.1≤1∧0≤z.2∧z.2≤1) ∧ (z.1=0∨z.1=1∨z.2=0∨z.2=1)}

theorem stockPositiveSquarePerimeter_exact_range:
 stockPositiveSquarePerimeter '' Icc (0:ℝ) 4=stockPositiveSquareRimBook:=by
 ext z;constructor
 · rintro ⟨t,tm,rfl⟩
   obtain ⟨tl,tu⟩:=tm
   by_cases e:t≤1
   · rw [stockPositiveSquarePerimeter_east t tl e]
     exact ⟨⟨zero_le_one,le_rfl,tl,e⟩,Or.inr (Or.inl rfl)⟩
   by_cases n:t≤2
   · rw [stockPositiveSquarePerimeter_north t (le_of_lt (lt_of_not_ge e)) n]
     exact ⟨⟨by linarith,by linarith,zero_le_one,le_rfl⟩,Or.inr (Or.inr (Or.inr rfl))⟩
   by_cases w:t≤3
   · rw [stockPositiveSquarePerimeter_west t (le_of_lt (lt_of_not_ge n)) w]
     exact ⟨⟨le_rfl,zero_le_one,by linarith,by linarith⟩,Or.inl rfl⟩
   rw [stockPositiveSquarePerimeter_south t (le_of_lt (lt_of_not_ge w)) tu]
   exact ⟨⟨by linarith,by linarith,le_rfl,zero_le_one⟩,Or.inr (Or.inr (Or.inl rfl))⟩
 · rintro ⟨⟨a,b,c,d⟩,e|e|e|e⟩
   · refine ⟨3-z.2,⟨by linarith,by linarith⟩,?_⟩
     rw [stockPositiveSquarePerimeter_west _ (by linarith) (by linarith)]
     exact Prod.ext e.symm (by linarith)
   · refine ⟨z.2,⟨c,by linarith⟩,?_⟩
     rw [stockPositiveSquarePerimeter_east _ c d]
     exact Prod.ext e.symm rfl
   · refine ⟨z.1+3,⟨by linarith,by linarith⟩,?_⟩
     rw [stockPositiveSquarePerimeter_south _ (by linarith) (by linarith)]
     exact Prod.ext (by linarith) e.symm
   · refine ⟨2-z.1,⟨by linarith,by linarith⟩,?_⟩
     rw [stockPositiveSquarePerimeter_north _ (by linarith) (by linarith)]
     exact Prod.ext (by linarith) e.symm

theorem stockPositiveSquarePerimeter_exact_only_endpoint_repeat
 (s t:ℝ)(sm:s∈Icc (0:ℝ) 4)(tm:t∈Icc (0:ℝ) 4):
 stockPositiveSquarePerimeter s=stockPositiveSquarePerimeter t ↔ s=t∨(s=0∧t=4)∨(s=4∧t=0):=by
 constructor
 · intro h
   obtain ⟨sl,su⟩:=sm;obtain ⟨tl,tu⟩:=tm
   have S:(s≤1)∨(1<s∧s≤2)∨(2<s∧s≤3)∨3<s:=by
     by_cases a:s≤1
     · exact Or.inl a
     by_cases b:s≤2
     · exact Or.inr (Or.inl ⟨lt_of_not_ge a,b⟩)
     by_cases c:s≤3
     · exact Or.inr (Or.inr (Or.inl ⟨lt_of_not_ge b,c⟩))
     exact Or.inr (Or.inr (Or.inr (lt_of_not_ge c)))
   have T:(t≤1)∨(1<t∧t≤2)∨(2<t∧t≤3)∨3<t:=by
     by_cases a:t≤1
     · exact Or.inl a
     by_cases b:t≤2
     · exact Or.inr (Or.inl ⟨lt_of_not_ge a,b⟩)
     by_cases c:t≤3
     · exact Or.inr (Or.inr (Or.inl ⟨lt_of_not_ge b,c⟩))
     exact Or.inr (Or.inr (Or.inr (lt_of_not_ge c)))
   rcases S with a|a|a|a <;> rcases T with b|b|b|b
   all_goals first
    | rw [stockPositiveSquarePerimeter_east s sl a] at h
    | rw [stockPositiveSquarePerimeter_north s a.1.le a.2] at h
    | rw [stockPositiveSquarePerimeter_west s a.1.le a.2] at h
    | rw [stockPositiveSquarePerimeter_south s a.le su] at h
   all_goals first
    | rw [stockPositiveSquarePerimeter_east t tl b] at h
    | rw [stockPositiveSquarePerimeter_north t b.1.le b.2] at h
    | rw [stockPositiveSquarePerimeter_west t b.1.le b.2] at h
    | rw [stockPositiveSquarePerimeter_south t b.le tu] at h
   all_goals rw [Prod.mk.injEq] at h
   all_goals first
    | exact Or.inl (by linarith [h.1,h.2])
    | exact Or.inr (Or.inl ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩)
    | exact Or.inr (Or.inr ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩)
    | exfalso;linarith [h.1,h.2]
 · rintro (rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
   · rfl
   · rw [stockPositiveSquarePerimeter_east 0 le_rfl (by norm_num),stockPositiveSquarePerimeter_south 4 (by norm_num) le_rfl];norm_num
   · rw [stockPositiveSquarePerimeter_east 0 le_rfl (by norm_num),stockPositiveSquarePerimeter_south 4 (by norm_num) le_rfl];norm_num
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A genuine globally continuous closed unit-time reading of the
centered raw square perimeter, with exactly four actual affine edge
pieces, every true rim point, and only the periodic endpoint repeat.
Clamping only extends the same endpoint constantly outside [0,1]. -/
def stockCenteredSquareTimedPerimeter(t:ℝ):ℝ×ℝ:=
 let u:=stockPositiveSquarePerimeter (4*stockClampUnit t)
 (2*u.1-1,2*u.2-1)

theorem stockCenteredSquareTimedPerimeter_all_rim(t:ℝ):‖stockCenteredSquareTimedPerimeter t‖=1:=by
 have clamp:stockClampUnit t∈Icc (0:ℝ) 1:=by
   unfold stockClampUnit
   exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
 have tt:4*stockClampUnit t∈Icc (0:ℝ) 4:=⟨by linarith [clamp.1],by linarith [clamp.2]⟩
 have hm:stockPositiveSquarePerimeter (4*stockClampUnit t)∈stockPositiveSquareRimBook:=by
   rw [←stockPositiveSquarePerimeter_exact_range]
   exact ⟨4*stockClampUnit t,tt,rfl⟩
 let u:=stockPositiveSquarePerimeter (4*stockClampUnit t)
 change u∈stockPositiveSquareRimBook at hm
 obtain ⟨⟨a,b,c,d⟩,e⟩:=hm
 have l:|2*u.1-1|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
 have r:|2*u.2-1|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
 change ‖((2*u.1-1,2*u.2-1):ℝ×ℝ)‖=1
 rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
 rcases e with e|e|e|e
 · rw [e];norm_num;exact r
 · rw [e];norm_num;exact r
 · rw [e];norm_num;exact l
 · rw [e];norm_num;exact l

theorem stockCenteredSquareTimedPerimeter_continuous:Continuous stockCenteredSquareTimedPerimeter:=by
 have c:Continuous stockClampUnit:=by unfold stockClampUnit;fun_prop
 have p:Continuous (fun t=>stockPositiveSquarePerimeter (4*stockClampUnit t)):=stockPositiveSquarePerimeter_continuous.comp (continuous_const.mul c)
 unfold stockCenteredSquareTimedPerimeter
 fun_prop

theorem stockCenteredSquareTimedPerimeter_exact_range:
 stockCenteredSquareTimedPerimeter '' Icc (0:ℝ) 1=sphere (0:ℝ×ℝ) 1:=by
 ext x;constructor
 · rintro ⟨t,tm,rfl⟩
   exact mem_sphere_zero_iff_norm.mpr (stockCenteredSquareTimedPerimeter_all_rim t)
 · intro xm
   have h:=mem_sphere_zero_iff_norm.mp xm
   rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at h
   have l:|x.1|≤1:=(le_max_left _ _).trans_eq h
   have r:|x.2|≤1:=(le_max_right _ _).trans_eq h
   let u:ℝ×ℝ:=((x.1+1)/2,(x.2+1)/2)
   have um:u∈stockPositiveSquareRimBook:=by
     obtain ⟨a,b⟩:=abs_le.mp l
     obtain ⟨c,d⟩:=abs_le.mp r
     refine ⟨⟨by dsimp [u];linarith,by dsimp [u];linarith,by dsimp [u];linarith,by dsimp [u];linarith⟩,?_⟩
     rcases le_total |x.1| |x.2| with e|e
     · rw [max_eq_right e] at h
       by_cases p:0≤x.2
       · rw [abs_of_nonneg p] at h
         exact Or.inr (Or.inr (Or.inr (by dsimp [u];linarith)))
       · rw [abs_of_neg (lt_of_not_ge p)] at h
         exact Or.inr (Or.inr (Or.inl (by dsimp [u];linarith)))
     · rw [max_eq_left e] at h
       by_cases p:0≤x.1
       · rw [abs_of_nonneg p] at h
         exact Or.inr (Or.inl (by dsimp [u];linarith))
       · rw [abs_of_neg (lt_of_not_ge p)] at h
         exact Or.inl (by dsimp [u];linarith)
   rw [←stockPositiveSquarePerimeter_exact_range] at um
   obtain ⟨s,sm,e⟩:=um
   have tm:s/4∈Icc (0:ℝ) 1:=⟨by linarith [sm.1],by linarith [sm.2]⟩
   refine ⟨s/4,tm,?_⟩
   unfold stockCenteredSquareTimedPerimeter
   rw [stockClampUnit_mid _ tm.1 tm.2,show 4*(s/4)=s by ring,e]
   exact Prod.ext (by dsimp [u];ring) (by dsimp [u];ring)

theorem stockCenteredSquareTimedPerimeter_exact_repeat(s t:ℝ)(sm:s∈Icc (0:ℝ) 1)(tm:t∈Icc (0:ℝ) 1):
 stockCenteredSquareTimedPerimeter s=stockCenteredSquareTimedPerimeter t ↔ s=t∨(s=0∧t=1)∨(s=1∧t=0):=by
 have ss:4*s∈Icc (0:ℝ) 4:=⟨by linarith [sm.1],by linarith [sm.2]⟩
 have tt:4*t∈Icc (0:ℝ) 4:=⟨by linarith [tm.1],by linarith [tm.2]⟩
 unfold stockCenteredSquareTimedPerimeter
 rw [stockClampUnit_mid _ sm.1 sm.2,stockClampUnit_mid _ tm.1 tm.2]
 have eq:((2*(stockPositiveSquarePerimeter (4*s)).1-1,2*(stockPositiveSquarePerimeter (4*s)).2-1):ℝ×ℝ)=
   (2*(stockPositiveSquarePerimeter (4*t)).1-1,2*(stockPositiveSquarePerimeter (4*t)).2-1) ↔
   stockPositiveSquarePerimeter (4*s)=stockPositiveSquarePerimeter (4*t):=by
   constructor
   · intro h
     exact Prod.ext (by have q:=congrArg Prod.fst h;simp only at q;linarith) (by have q:=congrArg Prod.snd h;simp only at q;linarith)
   · intro h;rw [h]
 rw [eq,stockPositiveSquarePerimeter_exact_only_endpoint_repeat _ _ ss tt]
 constructor
 · rintro (h|h|h)
   · exact Or.inl (by linarith)
   · exact Or.inr (Or.inl ⟨by linarith [h.1],by linarith [h.2]⟩)
   · exact Or.inr (Or.inr ⟨by linarith [h.1],by linarith [h.2]⟩)
 · rintro (h|h|h)
   · exact Or.inl (by linarith)
   · exact Or.inr (Or.inl ⟨by linarith [h.1],by linarith [h.2]⟩)
   · exact Or.inr (Or.inr ⟨by linarith [h.1],by linarith [h.2]⟩)

theorem stockCenteredSquareTimedPerimeter_exact_four_affine_time_banks:
 ∃Q:Fin 4→Set ℝ,∃D:Fin 4→ℝ→ᵃ[ℝ](ℝ×ℝ),
  Icc (0:ℝ) 1=⋃i,Q i∧(∀i,IsClosed (Q i)∧Convex ℝ (Q i))∧
  ∀i,∀t∈Q i,stockCenteredSquareTimedPerimeter t=D i t:=by
 let Q:Fin 4→Set ℝ:=![Icc 0 (1/4),Icc (1/4) (1/2),Icc (1/2) (3/4),Icc (3/4) 1]
 let X:ℝ→ᵃ[ℝ]ℝ:=(LinearMap.id : ℝ→ₗ[ℝ]ℝ).toAffineMap
 let c:ℝ→ℝ→ᵃ[ℝ]ℝ:=AffineMap.const ℝ ℝ
 let D:Fin 4→ℝ→ᵃ[ℝ](ℝ×ℝ):=
   ![(c 1).prod ((8:ℝ)•X-c 1),((c 3-(8:ℝ)•X)).prod (c 1),
    (c (-1)).prod (c 5-(8:ℝ)•X),((8:ℝ)•X-c 7).prod (c (-1))]
 refine ⟨Q,D,?_,?_,?_⟩
 · ext t;constructor
   · intro tm
     by_cases h:t≤1/4
     · exact mem_iUnion.mpr ⟨0,tm.1,h⟩
     by_cases h2:t≤1/2
     · exact mem_iUnion.mpr ⟨1,le_of_not_ge h,h2⟩
     by_cases h3:t≤3/4
     · exact mem_iUnion.mpr ⟨2,le_of_not_ge h2,h3⟩
     exact mem_iUnion.mpr ⟨3,le_of_not_ge h3,tm.2⟩
   · intro h
     obtain ⟨i,im⟩:=mem_iUnion.mp h
     fin_cases i <;> (change _≤t∧t≤_ at im;exact ⟨by linarith [im.1],by linarith [im.2]⟩)
 · intro i
   fin_cases i <;> exact ⟨isClosed_Icc,convex_Icc _ _⟩
 · intro i t tm
   have t0:0≤t:=by fin_cases i <;> (change _≤t∧t≤_ at tm;linarith [tm.1])
   have t1:t≤1:=by fin_cases i <;> (change _≤t∧t≤_ at tm;linarith [tm.2])
   unfold stockCenteredSquareTimedPerimeter
   rw [stockClampUnit_mid _ t0 t1]
   fin_cases i
   · change 0≤t∧t≤1/4 at tm
     rw [stockPositiveSquarePerimeter_east _ (by linarith [tm.1]) (by linarith [tm.2])]
     ext <;> simp [D,X,c] <;> ring
   · change 1/4≤t∧t≤1/2 at tm
     rw [stockPositiveSquarePerimeter_north _ (by linarith [tm.1]) (by linarith [tm.2])]
     ext <;> simp [D,X,c] <;> ring
   · change 1/2≤t∧t≤3/4 at tm
     rw [stockPositiveSquarePerimeter_west _ (by linarith [tm.1]) (by linarith [tm.2])]
     ext <;> simp [D,X,c] <;> ring
   · change 3/4≤t∧t≤1 at tm
     rw [stockPositiveSquarePerimeter_south _ (by linarith [tm.1]) (by linarith [tm.2])]
     ext <;> simp [D,X,c] <;> ring
end
end GenuineControlledDiskTaming
end

end

/- Source component Dec30ExactFiniteAffineRimParameterizationJoinedPage1V2; verified SHA256 699f7efbd23a7c884749ea30f4bc0b2177360d54360e21f9d59688fa9d256b44. -/
section
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Cut a faithful timed closed loop at any two distinct nonduplicated
marks. Its two complete arcs run from the first marked point to the
second, in opposite directions, and meet only at corresponding
endpoints. Both retain explicit finite affine time changes, with a
single possible seam crossing in the backwards arc. -/
theorem faithful_closed_unit_time_loop_cut_at_two_distinct_marks_has_two_complete_faithful_arcs
 {E:Type*}[TopologicalSpace E]
 (P:ℝ→E)(pc:ContinuousOn P (Icc 0 1))(seam:P 0=P 1)
 (unique:∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,P s=P t→s=t∨(s=0∧t=1)∨(s=1∧t=0))
 (a b:ℝ)(a0:0≤a)(ab:a<b)(b1:b<1):
 let f:ℝ→ℝ:=fun t=>a+(b-a)*t
 let g:ℝ→ℝ:=fun t=>a-(a+1-b)*t
 let A:ℝ→E:=P ∘ f
 let B:ℝ→E:=fun t=>if 0≤g t then P (g t) else P (g t+1)
 ContinuousOn A (Icc 0 1)∧ContinuousOn B (Icc 0 1)∧
 InjOn A (Icc 0 1)∧InjOn B (Icc 0 1)∧
 A 0=P a∧A 1=P b∧B 0=P a∧B 1=P b∧
 (∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,A s=B t→(s=0∧t=0)∨(s=1∧t=1))∧
 A '' Icc 0 1∪B '' Icc 0 1=P '' Icc 0 1:=by
 classical
 dsimp only
 let f:ℝ→ℝ:=fun t=>a+(b-a)*t
 let g:ℝ→ℝ:=fun t=>a-(a+1-b)*t
 let A:ℝ→E:=P ∘ f
 let B:ℝ→E:=fun t=>if 0≤g t then P (g t) else P (g t+1)
 have w:0<b-a:=sub_pos.mpr ab
 have v:0<a+1-b:=by linarith
 have v1:a+1-b<1:=by linarith
 have fCont:Continuous f:=by dsimp [f];fun_prop
 have gCont:Continuous g:=by dsimp [g];fun_prop
 have hCont:Continuous (fun t=>g t+1):=gCont.add continuous_const
 have fBounds(t:ℝ)(tm:t∈Icc 0 1):f t∈Icc a b:=by
   dsimp [f]
   refine ⟨le_add_of_nonneg_right (mul_nonneg w.le tm.1),?_⟩
   nlinarith [mul_nonneg w.le (sub_nonneg.mpr tm.2)]
 have gBounds(t:ℝ)(tm:t∈Icc 0 1):g t∈Icc (b-1) a:=by
   dsimp [g]
   refine ⟨?_,sub_le_self _ (mul_nonneg v.le tm.1)⟩
   nlinarith [mul_nonneg v.le (sub_nonneg.mpr tm.2)]
 have fMem(t:ℝ)(tm:t∈Icc 0 1):f t∈Icc 0 1:=let h:=fBounds t tm;⟨a0.trans h.1,h.2.trans b1.le⟩
 have gMem(t:ℝ)(tm:t∈Icc 0 1)(pos:0≤g t):g t∈Icc 0 1:=⟨pos,(gBounds t tm).2.trans (ab.le.trans b1.le)⟩
 have hMem(t:ℝ)(tm:t∈Icc 0 1)(neg:g t≤0):g t+1∈Icc 0 1:=by
   have h:=gBounds t tm
   exact ⟨by linarith [h.1],by linarith⟩
 have fInj:Function.Injective f:=by
   intro s t e
   dsimp [f] at e
   have h:(b-a)*s=(b-a)*t:=by linarith
   exact mul_left_cancel₀ w.ne' h
 have gInj:Function.Injective g:=by
   intro s t e
   dsimp [g] at e
   have h:(a+1-b)*s=(a+1-b)*t:=by linarith
   exact mul_left_cancel₀ v.ne' h
 have f0:f 0=a:=by simp [f]
 have f1:f 1=b:=by dsimp [f];ring
 have g0:g 0=a:=by simp [g]
 have g1:g 1=b-1:=by dsimp [g];ring
 have aCont:ContinuousOn A (Icc 0 1):=pc.comp fCont.continuousOn (fun {t} tm=>fMem t tm)
 have bCont:ContinuousOn B (Icc 0 1):=by
   let K:Set ℝ:=Icc 0 1∩{t|0≤g t}
   let L:Set ℝ:=Icc 0 1∩{t|g t≤0}
   have kc:IsClosed K:=isClosed_Icc.inter (isClosed_le continuous_const gCont)
   have lc:IsClosed L:=isClosed_Icc.inter (isClosed_le gCont continuous_const)
   have cov:K∪L=Icc 0 1:=by
     ext t;constructor
     · rintro (h|h);exact h.1;exact h.1
     · intro h
       rcases le_total 0 (g t) with e|e
       · exact Or.inl ⟨h,e⟩
       · exact Or.inr ⟨h,e⟩
   have cK:ContinuousOn B K:=((pc.comp gCont.continuousOn (fun {t} h=>gMem t h.1 h.2))).congr (by
     intro t tm;exact if_pos tm.2)
   have cL:ContinuousOn B L:=((pc.comp hCont.continuousOn (fun {t} h=>hMem t h.1 h.2))).congr (by
     intro t tm
     by_cases e:0≤g t
     · have z:g t=0:=le_antisymm tm.2 e
       change (if 0≤g t then P (g t) else P (g t+1))=P (g t+1)
       rw [if_pos e,z,zero_add,seam]
     · exact if_neg e)
   rw [←cov]
   exact cK.union_of_isClosed cL kc lc
 have a0eq:A 0=P a:=congrArg P f0
 have a1eq:A 1=P b:=congrArg P f1
 have b0eq:B 0=P a:=by
   change (if 0≤g 0 then P (g 0) else P (g 0+1))=P a
   rw [g0,if_pos a0]
 have b1eq:B 1=P b:=by
   change (if 0≤g 1 then P (g 1) else P (g 1+1))=P b
   rw [g1,if_neg (by linarith),sub_add_cancel]
 have afInj:InjOn A (Icc 0 1):=by
   intro s sm t tm e
   change P (f s)=P (f t) at e
   rcases unique _ (fMem s sm) _ (fMem t tm) e with h|h|h
   · exact fInj h
   · have q:= (fBounds t tm).2;linarith [h.2]
   · have q:= (fBounds s sm).2;linarith [h.1]
 have gPosLt(t:ℝ)(tm:t∈Icc 0 1):g t<1:=((gBounds t tm).2.trans_lt ab).trans b1
 have gNegGe(t:ℝ)(tm:t∈Icc 0 1):b≤g t+1:=by linarith [(gBounds t tm).1]
 have crossBad(s t:ℝ)(sm:s∈Icc 0 1)(tm:t∈Icc 0 1)(sp:0≤g s)(tn:¬0≤g t):
   P (g s)≠P (g t+1):=by
   intro e
   rcases unique _ (gMem s sm sp) _ (hMem t tm (le_of_not_ge tn)) e with h|h|h
   · linarith [(gBounds s sm).2,gNegGe t tm,h]
   · linarith [h.2,lt_of_not_ge tn]
   · linarith [gPosLt s sm,h.1]
 have bfInj:InjOn B (Icc 0 1):=by
   intro s sm t tm e
   change (if 0≤g s then P (g s) else P (g s+1))=(if 0≤g t then P (g t) else P (g t+1)) at e
   by_cases sp:0≤g s
   · rw [if_pos sp] at e
     by_cases tp:0≤g t
     · rw [if_pos tp] at e
       rcases unique _ (gMem s sm sp) _ (gMem t tm tp) e with h|h|h
       · exact gInj h
       · linarith [gPosLt t tm,h.2]
       · linarith [gPosLt s sm,h.1]
     · rw [if_neg tp] at e
       exact False.elim (crossBad s t sm tm sp tp e)
   · rw [if_neg sp] at e
     by_cases tp:0≤g t
     · rw [if_pos tp] at e
       exact False.elim (crossBad t s tm sm tp sp e.symm)
     · rw [if_neg tp] at e
       rcases unique _ (hMem s sm (le_of_not_ge sp)) _ (hMem t tm (le_of_not_ge tp)) e with h|h|h
       · exact gInj (by linarith)
       · linarith [h.2,lt_of_not_ge tp]
       · linarith [h.1,lt_of_not_ge sp]
 have inter(s:ℝ)(sm:s∈Icc 0 1)(t:ℝ)(tm:t∈Icc 0 1)(e:A s=B t):
   (s=0∧t=0)∨(s=1∧t=1):=by
   change P (f s)=(if 0≤g t then P (g t) else P (g t+1)) at e
   by_cases tp:0≤g t
   · rw [if_pos tp] at e
     rcases unique _ (fMem s sm) _ (gMem t tm tp) e with h|h|h
     · have q:f s=a:=le_antisymm (h.symm ▸ (gBounds t tm).2) (fBounds s sm).1
       exact Or.inl ⟨fInj (q.trans f0.symm),gInj ((h.symm.trans q).trans g0.symm)⟩
     · linarith [gPosLt t tm,h.2]
     · linarith [(fBounds s sm).2,h.1]
   · rw [if_neg tp] at e
     rcases unique _ (fMem s sm) _ (hMem t tm (le_of_not_ge tp)) e with h|h|h
     · have q:f s=b:=le_antisymm (fBounds s sm).2 (h.symm ▸ gNegGe t tm)
       exact Or.inr ⟨fInj (q.trans f1.symm),gInj (by linarith [h,q,g1])⟩
     · linarith [lt_of_not_ge tp,h.2]
     · linarith [(fBounds s sm).2,h.1]
 refine ⟨aCont,bCont,afInj,bfInj,a0eq,a1eq,b0eq,b1eq,inter,?_⟩
 ext z;constructor
 · rintro (⟨t,tm,rfl⟩|⟨t,tm,rfl⟩)
   · exact ⟨f t,fMem t tm,rfl⟩
   · change (if 0≤g t then P (g t) else P (g t+1))∈P '' Icc 0 1
     by_cases e:0≤g t
     · rw [if_pos e];exact ⟨g t,gMem t tm e,rfl⟩
     · rw [if_neg e];exact ⟨g t+1,hMem t tm (le_of_not_ge e),rfl⟩
 · rintro ⟨t,tm,rfl⟩
   by_cases a_t:a≤t
   · by_cases tb:t≤b
     · let u:ℝ:=(t-a)/(b-a)
       have um:u∈Icc 0 1:=⟨div_nonneg (sub_nonneg.mpr a_t) w.le,(div_le_iff₀ w).mpr (by linarith)⟩
       have e:f u=t:=by dsimp [f,u];field_simp [w.ne'] <;> ring
       exact Or.inl ⟨u,um,congrArg P e⟩
     · let u:ℝ:=(a+1-t)/(a+1-b)
       have um:u∈Icc 0 1:=⟨div_nonneg (by linarith [tm.2]) v.le,(div_le_iff₀ v).mpr (by linarith)⟩
       have e:g u=t-1:=by dsimp [g,u];field_simp [v.ne'] <;> ring
       refine Or.inr ⟨u,um,?_⟩
       change (if 0≤g u then P (g u) else P (g u+1))=P t
       rw [e]
       by_cases t1:t=1
       · subst t;rw [sub_self,if_pos le_rfl,seam]
       · rw [if_neg (by linarith [lt_of_le_of_ne tm.2 t1]),sub_add_cancel]
   · let u:ℝ:=(a-t)/(a+1-b)
     have um:u∈Icc 0 1:=⟨div_nonneg (by linarith) v.le,(div_le_iff₀ v).mpr (by linarith [tm.1])⟩
     have e:g u=t:=by dsimp [g,u];field_simp [v.ne'] <;> ring
     refine Or.inr ⟨u,um,?_⟩
     change (if 0≤g u then P (g u) else P (g u+1))=P t
     rw [e,if_pos tm.1]
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Both opposite complete arcs obtained by cutting a finite-affine
closed timed loop inherit exact finite closed convex affine time
covers. The backward arc is cut on the actual lifted zero seam,
where compatibility uses the genuine equality of loop endpoints. -/
theorem finite_affine_closed_unit_time_loop_inherits_exact_finite_affine_time_banks_on_both_arcs_between_any_two_distinct_marks
 {E I:Type*}[AddCommGroup E][Module ℝ E][Finite I]
 (P:ℝ→E)(seam:P 0=P 1)(a b:ℝ)(a0:0≤a)(ab:a<b)(b1:b<1)
 (S:I→Set ℝ)(D:I→ℝ→ᵃ[ℝ]E)(cover:Icc (0:ℝ) 1=⋃i,S i)
 (sc:∀i,IsClosed (S i)∧Convex ℝ (S i))
 (on:∀i,∀t∈S i,P t=D i t):
 let f:ℝ→ℝ:=fun t=>a+(b-a)*t
 let g:ℝ→ℝ:=fun t=>a-(a+1-b)*t
 let A:ℝ→E:=P ∘ f
 let B:ℝ→E:=fun t=>if 0≤g t then P (g t) else P (g t+1)
 ∃n:ℕ,∃Q:Bool→Fin n→Set ℝ,∃T:Bool→Fin n→ℝ→ᵃ[ℝ]E,
  (∀i,Icc (0:ℝ) 1=⋃j,Q i j)∧(∀i j,IsClosed (Q i j)∧Convex ℝ (Q i j))∧
  ∀i j,∀t∈Q i j,(if i then B t else A t)=T i j t:=by
 classical
 dsimp only
 let K:=Icc (0:ℝ) 1
 let f:ℝ→ℝ:=fun t=>a+(b-a)*t
 let g:ℝ→ℝ:=fun t=>a-(a+1-b)*t
 let A:ℝ→E:=P ∘ f
 let B:ℝ→E:=fun t=>if 0≤g t then P (g t) else P (g t+1)
 let F:ℝ→ᵃ[ℝ]ℝ:=AffineMap.lineMap a b
 let G:ℝ→ᵃ[ℝ]ℝ:=AffineMap.lineMap a (b-1)
 let H:ℝ→ᵃ[ℝ]ℝ:=G+AffineMap.const ℝ ℝ 1
 have fe(t:ℝ):F t=f t:=by rw [show F t=AffineMap.lineMap (k:=ℝ) a b t from rfl,AffineMap.lineMap_apply_module'];dsimp [f];ring
 have ge(t:ℝ):G t=g t:=by rw [show G t=AffineMap.lineMap (k:=ℝ) a (b-1) t from rfl,AffineMap.lineMap_apply_module'];dsimp [g];ring
 have he(t:ℝ):H t=g t+1:=by change G t+1=g t+1;rw [ge]
 have w:0<b-a:=sub_pos.mpr ab
 have v:0<a+1-b:=by linarith
 have fMem(t:ℝ)(tm:t∈K):f t∈K:=by
   change 0≤a+(b-a)*t∧a+(b-a)*t≤1
   exact ⟨add_nonneg a0 (mul_nonneg w.le tm.1),by nlinarith [mul_nonneg w.le (sub_nonneg.mpr tm.2)]⟩
 have gMem(t:ℝ)(tm:t∈K)(pos:0≤g t):g t∈K:=by
   change 0≤g t∧g t≤1
   exact ⟨pos,by dsimp [g];nlinarith [mul_nonneg v.le tm.1]⟩
 have hMem(t:ℝ)(tm:t∈K)(neg:g t≤0):g t+1∈K:=by
   change 0≤g t+1∧g t+1≤1
   exact ⟨by dsimp [g];nlinarith [mul_nonneg v.le (sub_nonneg.mpr tm.2)],by linarith⟩
 let J:=Bool×I
 let C:Bool→J→Set ℝ
  | false,(_,j)=>K∩F ⁻¹' S j
  | true,(false,j)=>K∩G ⁻¹' Ici 0∩G ⁻¹' S j
  | true,(true,j)=>K∩G ⁻¹' Iic 0∩H ⁻¹' S j
 let W:Bool→J→ℝ→ᵃ[ℝ]E
  | false,(_,j)=>(D j).comp F
  | true,(false,j)=>(D j).comp G
  | true,(true,j)=>(D j).comp H
 have cov(i:Bool):K=⋃j,C i j:=by
   cases i
   · ext t;constructor
     · intro tm
       obtain ⟨j,jm⟩:=mem_iUnion.mp (cover.le (fMem t tm))
       exact mem_iUnion.mpr ⟨(false,j),tm,by change F t∈S j;rw [fe];exact jm⟩
     · intro h
       obtain ⟨⟨j,k⟩,hm⟩:=mem_iUnion.mp h
       exact hm.1
   · ext t;constructor
     · intro tm
       by_cases e:0≤g t
       · obtain ⟨j,jm⟩:=mem_iUnion.mp (cover.le (gMem t tm e))
         exact mem_iUnion.mpr ⟨(false,j),⟨tm,by change 0≤G t;rw [ge];exact e⟩,by change G t∈S j;rw [ge];exact jm⟩
       · obtain ⟨j,jm⟩:=mem_iUnion.mp (cover.le (hMem t tm (le_of_not_ge e)))
         exact mem_iUnion.mpr ⟨(true,j),⟨tm,by change G t≤0;rw [ge];exact le_of_not_ge e⟩,by change H t∈S j;rw [he];exact jm⟩
     · intro h
       obtain ⟨⟨i,j⟩,hm⟩:=mem_iUnion.mp h
       cases i <;> exact hm.1.1
 have cc(i:Bool)(j:J):IsClosed (C i j)∧Convex ℝ (C i j):=by
   rcases j with ⟨k,j⟩
   cases i
   · exact ⟨isClosed_Icc.inter ((sc j).1.preimage F.continuous_of_finiteDimensional),
       (convex_Icc 0 1).inter ((sc j).2.affine_preimage F)⟩
   · cases k
     · exact ⟨(isClosed_Icc.inter (isClosed_Ici.preimage G.continuous_of_finiteDimensional)).inter ((sc j).1.preimage G.continuous_of_finiteDimensional),
         ((convex_Icc 0 1).inter ((convex_Ici 0).affine_preimage G)).inter ((sc j).2.affine_preimage G)⟩
     · exact ⟨(isClosed_Icc.inter (isClosed_Iic.preimage G.continuous_of_finiteDimensional)).inter ((sc j).1.preimage H.continuous_of_finiteDimensional),
         ((convex_Icc 0 1).inter ((convex_Iic 0).affine_preimage G)).inter ((sc j).2.affine_preimage H)⟩
 have law(i:Bool)(j:J)(t:ℝ)(tm:t∈C i j):(if i then B t else A t)=W i j t:=by
   rcases j with ⟨k,j⟩
   cases i
   · change P (f t)=D j (F t)
     rw [←fe]
     exact on j (F t) tm.2
   · cases k
     · have e:0≤g t:=by rw [←ge];exact tm.1.2
       change (if 0≤g t then P (g t) else P (g t+1))=D j (G t)
       rw [if_pos e,←ge]
       exact on j (G t) tm.2
     · have e:g t≤0:=by rw [←ge];exact tm.1.2
       change (if 0≤g t then P (g t) else P (g t+1))=D j (H t)
       have eq:(if 0≤g t then P (g t) else P (g t+1))=P (g t+1):=by
         by_cases z:0≤g t
         · have gzero:g t=0:=le_antisymm e z
           rw [if_pos z,gzero,zero_add,seam]
         · exact if_neg z
       rw [eq,←he]
       exact on j (H t) tm.2
 letI:Fintype I:=Fintype.ofFinite I
 let n:=Fintype.card J
 let e:Fin n≃J:=(Fintype.equivFin J).symm
 refine ⟨n,fun i j=>C i (e j),fun i j=>W i (e j),?_,fun i j=>cc i (e j),fun i j t=>law i (e j) t⟩
 intro i;change K=⋃j,C i (e j);rw [cov i]
 ext t;constructor
 · intro h
   obtain ⟨j,jm⟩:=mem_iUnion.mp h
   obtain ⟨l,rfl⟩:=e.surjective j
   exact mem_iUnion.mpr ⟨l,jm⟩
 · intro h
   obtain ⟨j,jm⟩:=mem_iUnion.mp h
   exact mem_iUnion.mpr ⟨e j,jm⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Turn the two actual arcs of a closed finite-affine timed loop
into a single pair of subtype continuous path maps, retaining exact
pointwise time laws, both endpoint labels, all cross-label uniqueness,
and a shared finite convex affine time-bank index. -/
theorem every_closed_faithful_finite_affine_unit_time_loop_cut_at_two_distinct_marks_has_a_compatible_pair_of_exact_finite_affine_subtype_paths
 {E I:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][Finite I]
 (P:ℝ→E)(pc:ContinuousOn P (Icc 0 1))(seam:P 0=P 1)
 (unique:∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,P s=P t→s=t∨(s=0∧t=1)∨(s=1∧t=0))
 (a b:ℝ)(a0:0≤a)(ab:a<b)(b1:b<1)
 (S:I→Set ℝ)(D:I→ℝ→ᵃ[ℝ]E)(cover:Icc (0:ℝ) 1=⋃i,S i)
 (sc:∀i,IsClosed (S i)∧Convex ℝ (S i))
 (on:∀i,∀t∈S i,P t=D i t):
 let T:=Icc (0:ℝ) 1
 ∃H:Bool→C(T,E),
  (∀t:T,H false t=P (a+(b-a)*t.val))∧
  (∀t:T,H true t=if 0≤a-(a+1-b)*t.val then P (a-(a+1-b)*t.val) else P (a-(a+1-b)*t.val+1))∧
  (∀i j x y,H i x=H j y→x=y∧(i=j∨x.val=0∨x.val=1))∧
  (∀x:T,x.val=0∨x.val=1→H false x=H true x)∧
  range (H false)∪range (H true)=P '' T∧
  ∃n:ℕ,∃Q:Bool→Fin n→Set ℝ,∃A:Bool→Fin n→ℝ→ᵃ[ℝ]E,
    (∀i,T=⋃j,Q i j)∧(∀i j,IsClosed (Q i j)∧Convex ℝ (Q i j))∧
    ∀i j,∀x:T,x.val∈Q i j→H i x=A i j x.val:=by
 classical
 dsimp only
 let T:=Icc (0:ℝ) 1
 let f:ℝ→ℝ:=fun t=>a+(b-a)*t
 let g:ℝ→ℝ:=fun t=>a-(a+1-b)*t
 let F:ℝ→E:=P ∘ f
 let G:ℝ→E:=fun t=>if 0≤g t then P (g t) else P (g t+1)
 obtain ⟨fc,gc,fi,gi,f0,f1,g0,g1,cross,full⟩:=
   faithful_closed_unit_time_loop_cut_at_two_distinct_marks_has_two_complete_faithful_arcs P pc seam unique a b a0 ab b1
 obtain ⟨n,Q,A,cov,qc,law⟩:=
   finite_affine_closed_unit_time_loop_inherits_exact_finite_affine_time_banks_on_both_arcs_between_any_two_distinct_marks
     P seam a b a0 ab b1 S D cover sc on
 let L:C(T,E):=⟨fun x=>F x.val,continuousOn_iff_continuous_restrict.mp fc⟩
 let R:C(T,E):=⟨fun x=>G x.val,continuousOn_iff_continuous_restrict.mp gc⟩
 let H:Bool→C(T,E):=fun i=>if i then R else L
 have uniqueH(i j:Bool)(x y:T)(e:H i x=H j y):
   x=y∧(i=j∨x.val=0∨x.val=1):=by
   cases i <;> cases j
   · exact ⟨Subtype.ext (fi x.property y.property e),Or.inl rfl⟩
   · rcases cross x.val x.property y.val y.property e with h|h
     · exact ⟨Subtype.ext (h.1.trans h.2.symm),Or.inr (Or.inl h.1)⟩
     · exact ⟨Subtype.ext (h.1.trans h.2.symm),Or.inr (Or.inr h.1)⟩
   · rcases cross y.val y.property x.val x.property e.symm with h|h
     · exact ⟨Subtype.ext (h.2.trans h.1.symm),Or.inr (Or.inl h.2)⟩
     · exact ⟨Subtype.ext (h.2.trans h.1.symm),Or.inr (Or.inr h.2)⟩
   · exact ⟨Subtype.ext (gi x.property y.property e),Or.inl rfl⟩
 have identical(x:T)(h:x.val=0∨x.val=1):H false x=H true x:=by
   change F x.val=G x.val
   rcases h with e|e
   · rw [e];exact f0.trans g0.symm
   · rw [e];exact f1.trans g1.symm
 have imL:range (H false)=F '' T:=by
   ext y;constructor
   · rintro ⟨x,rfl⟩;exact ⟨x.val,x.property,rfl⟩
   · rintro ⟨x,xm,rfl⟩;exact ⟨⟨x,xm⟩,rfl⟩
 have imR:range (H true)=G '' T:=by
   ext y;constructor
   · rintro ⟨x,rfl⟩;exact ⟨x.val,x.property,rfl⟩
   · rintro ⟨x,xm,rfl⟩;exact ⟨⟨x,xm⟩,rfl⟩
 refine ⟨H,fun t=>rfl,fun t=>rfl,uniqueH,identical,?_,n,Q,A,cov,qc,?_⟩
 · rw [imL,imR];exact full
 · intro i j x xm
   cases i
   · exact law false j x.val xm
   · exact law true j x.val xm
end
end GenuineControlledDiskTaming
end

end

/- Source component Dec30ExactFiniteAffineRimParameterizationJoinedPage2V1; verified SHA256 2e0b1a3e5ed7df6271483c440e49e837bbeb8ff4b9e8a81c1f3ab80eff6cb76c. -/
section
section
open Set Metric Topology
namespace GenuineControlledDiskTaming
noncomputable section

/-- A faithful continuous path joining the two common endpoints of two
faithful arcs, and contained in their union, is precisely one whole arc.
There is no partial arc traversal, even when the path parameterizations
need not be piecewise affine. This recovers the true complementary
boundary route when a straight seam is reparametrized independently. -/
theorem faithful_path_in_two_faithful_closed_arcs_with_exactly_common_endpoints_is_exactly_one_complete_arc
 {E:Type*}[TopologicalSpace E][T2Space E]
 (P Q R:ℝ→E)(b d:E)(bd:b≠d)
 (pc:ContinuousOn P (Icc 0 1))(qc:ContinuousOn Q (Icc 0 1))(rc:ContinuousOn R (Icc 0 1))
 (pi:InjOn P (Icc 0 1))(qi:InjOn Q (Icc 0 1))(ri:InjOn R (Icc 0 1))
 (p0:P 0=b)(p1:P 1=d)(q0:Q 0=b)(q1:Q 1=d)(r0:R 0=b)(r1:R 1=d)
 (meet:P '' Icc 0 1∩Q '' Icc 0 1={b,d})
 (within:R '' Icc 0 1⊆P '' Icc 0 1∪Q '' Icc 0 1):
 R '' Icc 0 1=P '' Icc 0 1∨R '' Icc 0 1=Q '' Icc 0 1:=by
 let A:=P '' Icc (0:ℝ) 1
 let B:=Q '' Icc (0:ℝ) 1
 let Z:=R '' Ioo (0:ℝ) 1
 have ac:IsClosed A:=(isCompact_Icc.image_of_continuousOn pc).isClosed
 have bc:IsClosed B:=(isCompact_Icc.image_of_continuousOn qc).isClosed
 have zc:IsPreconnected Z:=isPreconnected_Ioo.image R (rc.mono Ioo_subset_Icc_self)
 have zsub:Z⊆A∪B:=fun _ h=>within (image_mono Ioo_subset_Icc_self h)
 have zavoid:Disjoint Z (A∩B):=by
   apply disjoint_left.mpr
   rintro z ⟨t,tm,rfl⟩ h
   change R t∈P '' Icc 0 1∩Q '' Icc 0 1 at h
   rw [meet,mem_insert_iff,mem_singleton_iff] at h
   rcases h with h|h
   · exact tm.1.ne (ri (Ioo_subset_Icc_self tm) (by norm_num) (h.trans r0.symm)).symm
   · exact tm.2.ne (ri (Ioo_subset_Icc_self tm) (by norm_num) (h.trans r1.symm))
 have one:Z⊆A∨Z⊆B:=by
   by_contra no
   have nA:¬Z⊆A:=fun h=>no (Or.inl h)
   have nB:¬Z⊆B:=fun h=>no (Or.inr h)
   obtain ⟨x,xz,xA⟩:=not_subset.mp nA
   obtain ⟨y,yz,yB⟩:=not_subset.mp nB
   have sub:Z⊆Aᶜ∪Bᶜ:=by
     intro z zm
     by_cases h:z∈A
     · exact Or.inr (fun hb=>disjoint_left.mp zavoid zm ⟨h,hb⟩)
     · exact Or.inl h
   obtain ⟨z,zz,h⟩:=zc Aᶜ Bᶜ ac.isOpen_compl bc.isOpen_compl sub ⟨x,xz,xA⟩ ⟨y,yz,yB⟩
   rcases zsub zz with a|b
   · exact h.1 a
   · exact h.2 b
 have full {F:ℝ→E}(fc:ContinuousOn F (Icc 0 1))(fi:InjOn F (Icc 0 1))
   (f0:F 0=b)(f1:F 1=d)(part:R '' Ioo 0 1⊆F '' Icc 0 1):
   R '' Icc 0 1=F '' Icc 0 1:=by
   have subset:R '' Icc 0 1⊆F '' Icc 0 1:=by
     rintro x ⟨t,tm,rfl⟩
     by_cases a:t=0
     · subst t;exact ⟨0,by norm_num,f0.trans r0.symm⟩
     by_cases c:t=1
     · subst t;exact ⟨1,by norm_num,f1.trans r1.symm⟩
     exact part ⟨t,⟨lt_of_le_of_ne tm.1 (Ne.symm a),lt_of_le_of_ne tm.2 c⟩,rfl⟩
   apply subset_antisymm subset
   rintro x ⟨t,tm,rfl⟩
   by_contra miss
   have t0:0<t:=by
     by_contra no
     have e:t=0:=le_antisymm (le_of_not_gt no) tm.1
     exact miss ⟨0,by norm_num,by rw [e,r0,f0]⟩
   have t1:t<1:=by
     by_contra no
     have e:t=1:=le_antisymm tm.2 (le_of_not_gt no)
     exact miss ⟨1,by norm_num,by rw [e,r1,f1]⟩
   let L:=F '' Icc (0:ℝ) t
   let H:=F '' Icc t 1
   let S:=R '' Icc (0:ℝ) 1
   have lc:IsClosed L:=(isCompact_Icc.image_of_continuousOn (fc.mono (Icc_subset_Icc_right tm.2))).isClosed
   have hc:IsClosed H:=(isCompact_Icc.image_of_continuousOn (fc.mono (Icc_subset_Icc_left tm.1))).isClosed
   have sc:IsPreconnected S:=isPreconnected_Icc.image R rc
   have su:S⊆L∪H:=by
     intro z zm
     obtain ⟨u,um,rfl⟩:=subset zm
     rcases le_total u t with e|e
     · exact Or.inl ⟨u,⟨um.1,e⟩,rfl⟩
     · exact Or.inr ⟨u,⟨e,um.2⟩,rfl⟩
   have no:Disjoint S (L∩H):=by
     apply disjoint_left.mpr
     rintro z zm ⟨⟨u,um,ue⟩,⟨v,vm,ve⟩⟩
     have e:u=v:=fi ⟨um.1,um.2.trans tm.2⟩ ⟨tm.1.trans vm.1,vm.2⟩ (ue.trans ve.symm)
     have eq:u=t:=le_antisymm um.2 (e.symm ▸ vm.1)
     have ez:F t=z:=eq ▸ ue
     exact miss (ez.symm ▸ zm)
   have bS:b∈S:=⟨0,by norm_num,r0⟩
   have dS:d∈S:=⟨1,by norm_num,r1⟩
   have bL:b∈L:=⟨0,⟨le_rfl,tm.1⟩,f0⟩
   have dH:d∈H:=⟨1,⟨tm.2,le_rfl⟩,f1⟩
   have sub:S⊆Lᶜ∪Hᶜ:=by
     intro z zm
     by_cases h:z∈L
     · exact Or.inr (fun hh=>disjoint_left.mp no zm ⟨h,hh⟩)
     · exact Or.inl h
   obtain ⟨z,zm,h⟩:=sc Lᶜ Hᶜ lc.isOpen_compl hc.isOpen_compl sub
     ⟨d,dS,fun z=>disjoint_left.mp no dS ⟨z,dH⟩⟩
     ⟨b,bS,fun z=>disjoint_left.mp no bS ⟨bL,z⟩⟩
   rcases su zm with zL|zH
   · exact h.1 zL
   · exact h.2 zH
 rcases one with a|b
 · exact Or.inl (full pc pi p0 p1 a)
 · exact Or.inr (full qc qi q0 q1 b)
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Precisely reparametrize one actual arc of a faithful two-arc
closed boundary by another faithful path on the same boundary.
The complementary original path is retained exactly (not merely
up to a set map), and cross-arc label uniqueness holds for the new
common time convention. The result is suited to replacing a seam by
its exact linear parameterization. -/
theorem faithful_replacement_arc_with_same_two_endpoints_selects_one_exact_complementary_original_arc_and_preserves_full_cross_label_uniqueness
 {E:Type*}[TopologicalSpace E][T2Space E]
 (P Q R:ℝ→E)(b d:E)(bd:b≠d)
 (pc:ContinuousOn P (Icc 0 1))(qc:ContinuousOn Q (Icc 0 1))(rc:ContinuousOn R (Icc 0 1))
 (pi:InjOn P (Icc 0 1))(qi:InjOn Q (Icc 0 1))(ri:InjOn R (Icc 0 1))
 (p0:P 0=b)(p1:P 1=d)(q0:Q 0=b)(q1:Q 1=d)(r0:R 0=b)(r1:R 1=d)
 (meet:P '' Icc 0 1∩Q '' Icc 0 1={b,d})
 (within:R '' Icc 0 1⊆P '' Icc 0 1∪Q '' Icc 0 1):
 ∃T:ℝ→E,(T=P∨T=Q)∧ContinuousOn T (Icc 0 1)∧
  InjOn T (Icc 0 1)∧T 0=b∧T 1=d∧
  R '' Icc 0 1∪T '' Icc 0 1=P '' Icc 0 1∪Q '' Icc 0 1∧
  ∀i j:Bool,∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
    (if i then T s else R s)=(if j then T t else R t)→s=t∧(i=j∨s=0∨s=1):=by
 have exactArc:=faithful_path_in_two_faithful_closed_arcs_with_exactly_common_endpoints_is_exactly_one_complete_arc
   P Q R b d bd pc qc rc pi qi ri p0 p1 q0 q1 r0 r1 meet within
 have finish(T:ℝ→E)(ti:InjOn T (Icc 0 1))(t0:T 0=b)(t1:T 1=d)
   (joint:R '' Icc 0 1∩T '' Icc 0 1={b,d}):
    ∀i j:Bool,∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
     (if i then T s else R s)=(if j then T t else R t)→s=t∧(i=j∨s=0∨s=1):=by
   have cross(s:ℝ)(sm:s∈Icc 0 1)(t:ℝ)(tm:t∈Icc 0 1)(e:R s=T t):
     (s=0∧t=0)∨(s=1∧t=1):=by
     have m:R s∈R '' Icc 0 1∩T '' Icc 0 1:=⟨⟨s,sm,rfl⟩,⟨t,tm,e.symm⟩⟩
     rw [joint,mem_insert_iff,mem_singleton_iff] at m
     rcases m with h|h
     · exact Or.inl ⟨ri sm (by norm_num) (h.trans r0.symm),
         ti tm (by norm_num) (e.symm.trans (h.trans t0.symm))⟩
     · exact Or.inr ⟨ri sm (by norm_num) (h.trans r1.symm),
         ti tm (by norm_num) (e.symm.trans (h.trans t1.symm))⟩
   intro i j s sm t tm eq
   cases i <;> cases j
   · exact ⟨ri sm tm eq,Or.inl rfl⟩
   · rcases cross s sm t tm eq with h|h
     · exact ⟨h.1.trans h.2.symm,Or.inr (Or.inl h.1)⟩
     · exact ⟨h.1.trans h.2.symm,Or.inr (Or.inr h.1)⟩
   · rcases cross t tm s sm eq.symm with h|h
     · exact ⟨h.2.trans h.1.symm,Or.inr (Or.inl h.2)⟩
     · exact ⟨h.2.trans h.1.symm,Or.inr (Or.inr h.2)⟩
   · exact ⟨ti sm tm eq,Or.inl rfl⟩
 rcases exactArc with e|e
 · exact ⟨Q,Or.inr rfl,qc,qi,q0,q1,by rw [e],finish Q qi q0 q1 (by rw [e,meet])⟩
 · exact ⟨P,Or.inl rfl,pc,pi,p0,p1,by rw [e,union_comm],finish P pi p0 p1 (by rw [e,inter_comm,meet])⟩
end
end GenuineControlledDiskTaming
end

end

/- Source component Dec30ExactTwoArcBoundaryMatcherAndSignedCoordinateReflectionsJoinedV3; verified SHA256 6892bf5f4404fc00ac920010ccaabe36c8580b9a270f79e2b5b3f3cbd77c77ba. -/
section
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Two complete two-arc polygonal boundaries with faithful
path times and exactly their common two endpoints admit one
continuous injective finite affine bijection matching both
full parametrizations. One simultaneous clipping of source
and target time banks produces every actual affine branch of
the boundary matcher. No topology of the interior is used. -/
theorem two_complete_two_arc_piecewise_affine_boundaries_with_faithful_path_times_and_only_their_two_common_endpoints_admit_one_exact_finite_affine_boundary_bijection
 {E V I J:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
 [Finite I][Finite J] :
 let T:=Icc (0:ℝ) 1
 ∀(P:Bool→C(T,E))(Q:Bool→C(T,V)),
 (∀i j x y,P i x=P j y→x=y∧(i=j∨x.val=0∨x.val=1))→
 (∀i j x y,Q i x=Q j y→x=y∧(i=j∨x.val=0∨x.val=1))→
 (∀x:T,x.val=0∨x.val=1→P false x=P true x)→
 (∀x:T,x.val=0∨x.val=1→Q false x=Q true x)→
 ∀(S:Bool→I→Set ℝ)(R:Bool→J→Set ℝ)
 (A:Bool→I→ℝ→ᵃ[ℝ]E)(B:Bool→J→ℝ→ᵃ[ℝ]V),
 (∀i,T=⋃j,S i j)→(∀i,T=⋃j,R i j)→
 (∀i j,IsClosed (S i j)∧Convex ℝ (S i j))→
 (∀i j,IsClosed (R i j)∧Convex ℝ (R i j))→
 (∀i j,∀x:T,x.val∈S i j→P i x=A i j x.val)→
 (∀i j,∀x:T,x.val∈R i j→Q i x=B i j x.val)→
 let K:=range (P false)∪range (P true)
 let L:=range (Q false)∪range (Q true)
 ∃G:C(K,V),Function.Injective G∧range G=L∧
  (∀i,∀x:T,∀z:K,z.val=P i x→G z=Q i x)∧
  ∃n:ℕ,∃U:Fin n→Set E,∃D:Fin n→E→ᵃ[ℝ]V,
    K=⋃i,U i∧(∀i,IsClosed (U i)∧Convex ℝ (U i))∧
    ∀i,∀x:K,x.val∈U i→G x=D i x.val:=by
 classical
 dsimp only
 let T:=Icc (0:ℝ) 1
 intro P Q uniqueP uniqueQ seamP seamQ S R A B scov rcov sc rc pLaw qLaw
 let K:=range (P false)∪range (P true)
 let L:=range (Q false)∪range (Q true)
 have pm(i:Bool)(x:T):P i x∈K:=by
   cases i
   · exact Or.inl (mem_range_self x)
   · exact Or.inr (mem_range_self x)
 have qm(i:Bool)(x:T):Q i x∈L:=by
   cases i
   · exact Or.inl (mem_range_self x)
   · exact Or.inr (mem_range_self x)
 have pcover(z:K):∃i:Bool,∃x:T,P i x=z.val:=by
   rcases z.property with h|h
   · obtain ⟨x,e⟩:=h;exact ⟨false,x,e⟩
   · obtain ⟨x,e⟩:=h;exact ⟨true,x,e⟩
 have compat(i j:Bool)(x y:T)(e:P i x=P j y):Q i x=Q j y:=by
   obtain ⟨eq,split⟩:=uniqueP i j x y e
   subst y
   rcases split with h|h
   · subst j;rfl
   · cases i <;> cases j
     · rfl
     · exact seamQ x h
     · exact (seamQ x h).symm
     · rfl
 have revcompat(i j:Bool)(x y:T)(e:Q i x=Q j y):P i x=P j y:=by
   obtain ⟨eq,split⟩:=uniqueQ i j x y e
   subst y
   rcases split with h|h
   · subst j;rfl
   · cases i <;> cases j
     · rfl
     · exact seamP x h
     · exact (seamP x h).symm
     · rfl
 let arc(z:K):Bool:=(pcover z).choose
 let sampleTime(z:K):T:=(pcover z).choose_spec.choose
 have law(z:K):P (arc z) (sampleTime z)=z.val:=(pcover z).choose_spec.choose_spec
 let G0(z:K):V:=Q (arc z) (sampleTime z)
 have match'(i:Bool)(x:T)(z:K)(e:z.val=P i x):G0 z=Q i x:=
   compat (arc z) i (sampleTime z) x ((law z).trans e)
 let M:=Bool×I×J
 let cell(a:M):Set ℝ:=S a.1 a.2.1∩R a.1 a.2.2
 let U(a:M):Set E:=A a.1 a.2.1 '' cell a
 have cellSub(a:M):cell a⊆T:=by
   intro x xm
   exact (scov a.1).symm.le (mem_iUnion.mpr ⟨a.2.1,xm.1⟩)
 have cellClosed(a:M):IsClosed (cell a)∧Convex ℝ (cell a):=
   ⟨(sc a.1 a.2.1).1.inter (rc a.1 a.2.2).1,(sc a.1 a.2.1).2.inter (rc a.1 a.2.2).2⟩
 have cellCompact(a:M):IsCompact (cell a):=isCompact_Icc.of_isClosed_subset (cellClosed a).1 (cellSub a)
 have injectOn(a:M):InjOn (A a.1 a.2.1) (cell a):=by
   intro x xm y ym e
   let u:T:=⟨x,cellSub a xm⟩
   let v:T:=⟨y,cellSub a ym⟩
   have h:P a.1 u=P a.1 v:=(pLaw a.1 a.2.1 u xm.1).trans (e.trans (pLaw a.1 a.2.1 v ym.1).symm)
   exact congrArg Subtype.val (uniqueP a.1 a.1 u v h).1
 have each(a:M):∃C:E→ᵃ[ℝ]ℝ,∀x∈cell a,C (A a.1 a.2.1 x)=x:=by
   by_cases e:(cell a).Nonempty
   · exact every_affine_map_injective_on_a_nonempty_convex_set_has_one_global_affine_left_inverse_on_its_entire_original_set (cell a) e (cellClosed a).2 _ (injectOn a)
   · exact ⟨AffineMap.const ℝ E 0,fun x xm=>False.elim (e ⟨x,xm⟩)⟩
 choose C Cinv using each
 let D(a:M):E→ᵃ[ℝ]V:=(B a.1 a.2.2).comp (C a)
 have uc(a:M):IsClosed (U a)∧Convex ℝ (U a):=
   ⟨((cellCompact a).image (A a.1 a.2.1).continuous_of_finiteDimensional).isClosed,
    (cellClosed a).2.affine_image _⟩
 have coverage:K=⋃a,U a:=by
   ext z;constructor
   · intro zm
     obtain ⟨i,x,e⟩:=pcover ⟨z,zm⟩
     obtain ⟨j,jm⟩:=mem_iUnion.mp ((scov i).le x.property)
     obtain ⟨k,km⟩:=mem_iUnion.mp ((rcov i).le x.property)
     exact mem_iUnion.mpr ⟨(i,j,k),x.val,⟨jm,km⟩,(pLaw i j x jm).symm.trans e⟩
   · intro zm
     obtain ⟨a,x,xm,rfl⟩:=mem_iUnion.mp zm
     let t:T:=⟨x,cellSub a xm⟩
     exact (pLaw a.1 a.2.1 t xm.1) ▸ pm a.1 t
 have hon(a:M)(z:K)(zm:z.val∈U a):G0 z=D a z.val:=by
   obtain ⟨x,xm,e⟩:=zm
   let t:T:=⟨x,cellSub a xm⟩
   have eq:P a.1 t=z.val:=(pLaw a.1 a.2.1 t xm.1).trans e
   rw [match' a.1 t z eq.symm,qLaw a.1 a.2.2 t xm.2]
   change B a.1 a.2.2 x=B a.1 a.2.2 (C a z.val)
   rw [←e,Cinv a x xm]
 let W(a:M):Set K:=Subtype.val ⁻¹' U a
 have full:(⋃a,W a)=univ:=by
   apply Set.eq_univ_of_forall
   intro x;obtain ⟨a,am⟩:=mem_iUnion.mp (coverage.le x.property)
   exact mem_iUnion.mpr ⟨a,am⟩
 have gc:Continuous G0:=(locallyFinite_of_finite W).continuous full (fun a=>(uc a).1.preimage continuous_subtype_val)
   (fun a=>((D a).continuous_of_finiteDimensional.comp continuous_subtype_val).continuousOn.congr (fun z zm=>hon a z zm))
 let G:C(K,V):=⟨G0,gc⟩
 have gi:Function.Injective G:=by
   intro x y e
   exact Subtype.ext ((law x).symm.trans ((revcompat (arc x) (arc y) (sampleTime x) (sampleTime y) e).trans (law y)))
 have rg:range G=L:=by
   ext z;constructor
   · rintro ⟨x,rfl⟩
     exact qm (arc x) (sampleTime x)
   · rintro (h|h)
     · obtain ⟨x,rfl⟩:=h
       exact ⟨⟨P false x,pm false x⟩,match' false x _ rfl⟩
     · obtain ⟨x,rfl⟩:=h
       exact ⟨⟨P true x,pm true x⟩,match' true x _ rfl⟩
 letI:Fintype M:=Fintype.ofFinite M
 let n:=Fintype.card M
 let e:Fin n≃M:=(Fintype.equivFin M).symm
 refine ⟨G,gi,rg,match',n,fun i=>U (e i),fun i=>D (e i),?_,fun i=>uc (e i),fun i=>hon (e i)⟩
 change K=⋃i,U (e i)
 rw [coverage]
 ext x;constructor
 · intro h
   obtain ⟨a,am⟩:=mem_iUnion.mp h
   obtain ⟨i,rfl⟩:=e.surjective a
   exact mem_iUnion.mpr ⟨i,am⟩
 · intro h
   obtain ⟨i,im⟩:=mem_iUnion.mp h
   exact mem_iUnion.mpr ⟨e i,im⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Precompose a faithful marked finite-affine centered-square chart
by either independent signed coordinate reflection. It retains the
exact full target, all marked rim labels, and its original finite
convex affine cells pulled back by the actual ambient affine map. -/
theorem every_faithful_marked_finite_affine_centered_square_chart_admits_independent_signed_raw_coordinate_reflections_with_exact_transported_affine_cover
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 (sx sy:Bool)(U:Set E) :
 let K:=closedBall (0:ℝ×ℝ) 1
 ∀(F:C(K,E)),Function.Injective F→ range F=U→
 (∀x:K,F x∈frontier U↔‖x.val‖=1)→
 ∀(n:ℕ)(Q:Fin n→Set (ℝ×ℝ))(D:Fin n→(ℝ×ℝ)→ᵃ[ℝ]E), K=⋃i,Q i→
 (∀i,IsClosed (Q i)∧Convex ℝ (Q i))→
 (∀i,∀x:K,x.val∈Q i→F x=D i x.val)→
 ∃G:C(K,E),Function.Injective G∧range G=U∧
  (∀x:K,G x∈frontier U↔‖x.val‖=1)∧
  (∀x y:K,y.val=((if sx then -x.val.1 else x.val.1),(if sy then -x.val.2 else x.val.2))→G x=F y)∧
  ∃R:Fin n→Set (ℝ×ℝ),∃A:Fin n→(ℝ×ℝ)→ᵃ[ℝ]E,
    K=⋃i,R i∧(∀i,IsClosed (R i)∧Convex ℝ (R i))∧
    ∀i,∀x:K,x.val∈R i→G x=A i x.val:=by
 classical
 dsimp only
 let K:=closedBall (0:ℝ×ℝ) 1
 intro F fi rf marked n Q D cov qc on
 let X:(ℝ×ℝ)→ᵃ[ℝ]ℝ:=(LinearMap.fst ℝ ℝ ℝ).toAffineMap
 let Y:(ℝ×ℝ)→ᵃ[ℝ]ℝ:=(LinearMap.snd ℝ ℝ ℝ).toAffineMap
 let M:(ℝ×ℝ)→ᵃ[ℝ](ℝ×ℝ):=(if sx then -X else X).prod (if sy then -Y else Y)
 have form(x:ℝ×ℝ):M x=((if sx then -x.1 else x.1),(if sy then -x.2 else x.2)):=by
   cases sx <;> cases sy <;> simp [M,X,Y]
 have norm(x:ℝ×ℝ):‖M x‖=‖x‖:=by
   rw [form,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
   cases sx <;> cases sy <;> simp
 have inv(x:ℝ×ℝ):M (M x)=x:=by
   rw [form (M x),form x]
   cases sx <;> cases sy <;> simp
 let e:K→K:=fun x=>⟨M x.val,mem_closedBall_zero_iff.mpr (by rw [norm];exact mem_closedBall_zero_iff.mp x.property)⟩
 have ei:Function.Injective e:=fun x y h=>Subtype.ext (by have q:=congrArg (fun z:K=>z.val) h;change M x.val=M y.val at q;have q2:=congrArg M q;rwa [inv,inv] at q2)
 have es:Function.Surjective e:=by intro x;exact ⟨e x,Subtype.ext (inv x.val)⟩
 have ec:Continuous e:=(M.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
 let G:C(K,E):=⟨fun x=>F (e x),F.continuous.comp ec⟩
 have gr:range G=U:=by
   change range (F ∘ e)=U
   rw [es.range_comp F,rf]
 let R(i:Fin n):Set (ℝ×ℝ):=M ⁻¹' Q i
 let A(i:Fin n):(ℝ×ℝ)→ᵃ[ℝ]E:=(D i).comp M
 have cover:K=⋃i,R i:=by
   ext x;constructor
   · intro xm
     have mx:M x∈K:=mem_closedBall_zero_iff.mpr (by rw [norm];exact mem_closedBall_zero_iff.mp xm)
     obtain ⟨i,im⟩:=mem_iUnion.mp (cov.le mx)
     exact mem_iUnion.mpr ⟨i,im⟩
   · intro xm
     obtain ⟨i,im⟩:=mem_iUnion.mp xm
     have mx:M x∈K:=cov.symm.le (mem_iUnion.mpr ⟨i,im⟩)
     apply mem_closedBall_zero_iff.mpr
     rw [←norm]
     exact mem_closedBall_zero_iff.mp mx
 refine ⟨G,fi.comp ei,gr,?_,?_,R,A,cover,fun i=>⟨(qc i).1.preimage M.continuous_of_finiteDimensional,(qc i).2.affine_preimage M⟩,fun i x xm=>on i (e x) xm⟩
 · intro x
   change (F (e x)∈frontier U)↔‖x.val‖=1
   rw [marked]
   change ‖M x.val‖=1↔_
   rw [norm]
 · intro x y h
   have q:e x=y:=Subtype.ext ((form x.val).trans h.symm)
   exact congrArg F q
end
end GenuineControlledDiskTaming
end

end

/- Source component Dec30WholeConvexBoundaryAndSquareRimExtensionJoinedV3; verified SHA256 ef9194e2359feaa9faf452eb034130eedbda8771c37cfd22cace8a8446ca6066. -/
section
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact whole-stock restriction, not a subdivision only of a book already
inside the stock: each closed material segment is clipped against every
original closed convex bank. Isolated retained endpoints are kept. -/
theorem every_closed_raw_segment_book_clipped_to_arbitrary_finite_closed_convex_stock_is_an_exact_finite_segment_book
 {J:Type*}[Finite J](Q:J→Set RawCoordinatePair)
 (qc:∀j,IsClosed (Q j)∧Convex ℝ (Q j))
 (S:Finset (RawCoordinatePair×RawCoordinatePair)):
 ∃T:Finset (RawCoordinatePair×RawCoordinatePair),
 stockRawSegmentBook S∩(⋃j,Q j)=stockRawSegmentBook T∧
 ∀u∈T,∃j,segment ℝ u.1 u.2⊆Q j:=by
 classical
 let I:=↥S
 let seg(i:I):Set RawCoordinatePair:=segment ℝ i.val.1 i.val.2
 let C:={k:I×J // (seg k.1∩Q k.2).Nonempty}
 letI:Fintype C:=Fintype.ofFinite C
 have comp(i:I):IsCompact (seg i):=by
   change IsCompact (segment ℝ i.val.1 i.val.2)
   rw [segment_eq_image_lineMap]
   have cm:Continuous (AffineMap.lineMap (k:=ℝ) i.val.1 i.val.2):=by
     change Continuous (fun t:ℝ=>t • (i.val.2-i.val.1)+i.val.1)
     fun_prop
   exact isCompact_Icc.image cm
 have each(c:C):∃a∈seg c.val.1∩Q c.val.2,∃b∈seg c.val.1∩Q c.val.2,
    seg c.val.1∩Q c.val.2=segment ℝ a b:=by
   obtain ⟨L,inj⟩:=every_actual_raw_pair_segment_has_one_faithful_real_linear_coordinate c.val.1.val.1 c.val.1.val.2
   have kc:IsCompact (seg c.val.1∩Q c.val.2):=(comp c.val.1).inter_right (qc c.val.2).1
   have cc:Convex ℝ (seg c.val.1∩Q c.val.2):=(convex_segment (𝕜:=ℝ) _ _).inter (qc c.val.2).2
   exact every_nonempty_compact_convex_set_with_one_faithful_real_linear_coordinate_is_an_actual_closed_segment _ kc c.property cc L (inj.mono Set.inter_subset_left)
 choose a am b bm eq using each
 let T:=Finset.univ.image (fun c:C=>(a c,b c))
 refine ⟨T,?_,?_⟩
 · ext x;constructor
   · rintro ⟨xm,ym⟩
     obtain ⟨i,im⟩:=mem_iUnion.mp xm
     obtain ⟨j,jm⟩:=mem_iUnion.mp ym
     let k:C:=⟨(i,j),⟨x,im,jm⟩⟩
     have m:x∈segment ℝ (a k) (b k):=eq k ▸ ⟨im,jm⟩
     exact mem_iUnion.mpr ⟨⟨(a k,b k),Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩,m⟩
   · intro xm
     obtain ⟨u,um⟩:=mem_iUnion.mp xm
     obtain ⟨k,_,e⟩:=Finset.mem_image.mp u.property
     rw [←e] at um
     change x∈segment ℝ (a k) (b k) at um
     have m:x∈seg k.val.1∩Q k.val.2:=(eq k).symm ▸ um
     exact ⟨mem_iUnion.mpr ⟨k.val.1,m.1⟩,mem_iUnion.mpr ⟨k.val.2,m.2⟩⟩
 · intro u um
   obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp um
   refine ⟨k.val.2,?_⟩
   intro x xm
   exact ((eq k).symm ▸ xm).2
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A boundary map given by an arbitrary finite closed convex
affine cover (not already subdivided into edges of the source
polygon) extends to the full compact convex polygon via a genuine
common segment refinement of its actual frontier. Singleton
edges are discarded only after exact full-frontier verification. -/
theorem every_continuous_faithful_finite_affine_whole_boundary_map_of_two_compact_convex_polyhedral_disks_extends_to_one_exact_relative_finite_affine_whole_disk_map
 {I J M:Type*}[Finite I][Finite J][Finite M]
 (U:I→RawCoordinatePair→ᵃ[ℝ]ℝ)(V:J→RawCoordinatePair→ᵃ[ℝ]ℝ):
 let K:Set RawCoordinatePair:={z|∀i,0≤U i z}
 let L:Set RawCoordinatePair:={z|∀j,0≤V j z}
 ∀(kc:IsCompact K)(lc:IsCompact L)(kv:Convex ℝ K)(lv:Convex ℝ L)
 (c d:RawCoordinatePair)(ci:c∈interior K)(di:d∈interior L)
 (S:Finset (RawCoordinatePair×RawCoordinatePair))(sn:S.Nonempty)(rim:frontier K=normedMaterialSegmentBook S)
 (G:C(↥(frontier K),RawCoordinatePair)),Function.Injective G→ range G=frontier L→
 ∀(Q:M→Set RawCoordinatePair)(A:M→RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair),
 frontier K=⋃i,Q i→(∀i,IsClosed (Q i)∧Convex ℝ (Q i))→
 (∀i,∀x:↥(frontier K),x.val∈Q i→G x=A i x.val)→
 ∃F:C(K,RawCoordinatePair),Function.Injective F∧range F=L∧
  F ⟨c,interior_subset ci⟩=d∧
  (∀x:K,∀h:x.val∈frontier K,F x=G ⟨x.val,h⟩)∧
  (∀x:K,F x∈frontier L↔x.val∈frontier K)∧
  ∃n:ℕ,∃R:Fin n→Set RawCoordinatePair,∃B:Fin n→RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair,
    K=⋃i,R i∧(∀i,IsClosed (R i)∧Convex ℝ (R i))∧
    ∀i,∀x:K,x.val∈R i→F x=B i x.val:=by
 classical
 dsimp only
 let K:Set RawCoordinatePair:={z|∀i,0≤U i z}
 let L:Set RawCoordinatePair:={z|∀j,0≤V j z}
 intro kc lc kv lv c d ci di S sn rim G gi rg Q A cov qc on
 obtain ⟨T,eq,bank⟩:=every_closed_raw_segment_book_clipped_to_arbitrary_finite_closed_convex_stock_is_an_exact_finite_segment_book Q qc S
 change normedMaterialSegmentBook S∩(⋃i,Q i)=normedMaterialSegmentBook T at eq
 have trim:frontier K=normedMaterialSegmentBook T:=by
   rw [←rim,←cov,inter_self] at eq
   exact eq
 let T' :=T.filter (fun u=>u.1≠u.2)
 have trim':frontier K=normedMaterialSegmentBook T':=
   every_finite_segment_book_cover_of_the_frontier_of_a_nonempty_interior_compact_convex_raw_polygon_can_discard_all_singleton_edges_exactly K kc kv ⟨c,ci⟩ T trim
 have tf:(frontier K).Nonempty:=by
   obtain ⟨u,um⟩:=sn
   rw [rim]
   exact ⟨u.1,mem_iUnion.mpr ⟨⟨u,um⟩,left_mem_segment ℝ u.1 u.2⟩⟩
 have tn:T'.Nonempty:=by
   obtain ⟨x,xm⟩:=tf
   rw [trim'] at xm
   obtain ⟨u,_⟩:=mem_iUnion.mp xm
   exact ⟨u.val,u.property⟩
 let g(x:RawCoordinatePair):RawCoordinatePair:=if h:x∈frontier K then G ⟨x,h⟩ else 0
 have gOn(x:RawCoordinatePair)(h:x∈frontier K):g x=G ⟨x,h⟩:=dif_pos h
 have bij:g '' frontier K=frontier L:=by
   ext y;constructor
   · rintro ⟨x,xm,rfl⟩;rw [gOn x xm];exact rg.le (mem_range_self (f:=G) (⟨x,xm⟩:↥(frontier K)))
   · intro ym
     obtain ⟨x,e⟩:=rg.symm ▸ ym
     exact ⟨x.val,x.property,(gOn x.val x.property).trans e⟩
 have inj:InjOn g (frontier K):=by
   intro x xm y ym e
   rw [gOn x xm,gOn y ym] at e
   exact congrArg Subtype.val (gi e)
 have each(u:↥T'):∃j,segment ℝ u.val.1 u.val.2⊆Q j:=
   bank u.val (Finset.mem_filter.mp u.property).1
 choose j hj using each
 have onEdge(u:↥T')(x:RawCoordinatePair)(xm:x∈segment ℝ u.val.1 u.val.2):
    g x=A (j u) x:=by
   have h:x∈frontier K:=by rw [trim'];exact mem_iUnion.mpr ⟨u,xm⟩
   rw [gOn x h]
   exact on (j u) ⟨x,h⟩ (hj u xm)
 obtain ⟨F,fi,rf,center,mark,_,n,R,B,cover,closedconv,law⟩:=
   every_piecewise_affine_boundary_bijection_between_compact_convex_raw_polyhedral_disks_extends_exactly_to_one_finite_affine_embedding_with_any_prescribed_interior_center
     U V kc lc kv lv c d ci di T' tn (fun u um=>(Finset.mem_filter.mp um).2) trim' g bij inj (fun u=>A (j u)) onEdge
 have marked(x:K)(h:x.val∈frontier K):F x=G ⟨x.val,h⟩:=(mark x h).trans (gOn x.val h)
 have exactRim(x:K):F x∈frontier L↔x.val∈frontier K:=by
   constructor
   · intro h
     obtain ⟨y,e⟩:=rg.symm ▸ h
     let z:K:=⟨y.val,kc.isClosed.frontier_subset y.property⟩
     have eq:F z=F x:=(marked z y.property).trans e
     exact fi eq ▸ y.property
   · intro h
     rw [marked x h]
     exact rg.le (mem_range_self (f:=G) (⟨x.val,h⟩:↥(frontier K)))
 exact ⟨F,fi,rf,center,marked,exactRim,n,R,B,cover,closedconv,law⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- An arbitrary genuine finite-affine self-bijection of the entire
centered raw square perimeter extends exactly to one self-homeomorphism
chart of the whole square, with literal finite convex affine cover.
No prescribed order or linearity of the rim marks is lost. -/
theorem every_faithful_finite_affine_whole_centered_square_rim_bijection_extends_to_an_exact_marked_finite_affine_whole_square_self_chart
 (G:C(sphere (0:RawCoordinatePair) 1,RawCoordinatePair))
 (gi:Function.Injective G)(rg:range G=sphere (0:RawCoordinatePair) 1)
 (n:ℕ)(Q:Fin n→Set RawCoordinatePair)(D:Fin n→RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair)
 (cov:sphere (0:RawCoordinatePair) 1=⋃i,Q i)
 (qc:∀i,IsClosed (Q i)∧Convex ℝ (Q i))
 (on:∀i,∀x:sphere (0:RawCoordinatePair) 1,x.val∈Q i→G x=D i x.val):
 let K:=closedBall (0:RawCoordinatePair) 1
 ∃F:C(K,RawCoordinatePair),Function.Injective F∧range F=K∧
  (∀x:K,∀h:‖x.val‖=1,F x=G ⟨x.val,mem_sphere_zero_iff_norm.mpr h⟩)∧
  (∀x:K,‖F x‖=1↔‖x.val‖=1)∧
  ∃m:ℕ,∃R:Fin m→Set RawCoordinatePair,∃A:Fin m→RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair,
    K=⋃i,R i∧(∀i,IsClosed (R i)∧Convex ℝ (R i))∧
    ∀i,∀x:K,x.val∈R i→F x=A i x.val:=by
 classical
 dsimp only
 let K:=closedBall (0:RawCoordinatePair) 1
 let L:Set RawCoordinatePair:={z|∀i,0 ≤ stockRawSquareRows i z}
 obtain ⟨shape,into,S,sn,proper,rim⟩:=
   the_actual_raw_closed_unit_square_is_the_intersection_of_four_explicit_affine_halfspaces_with_an_exact_four_edge_frontier_book
 have kl:K=L:=shape
 have kc:IsCompact K:=isCompact_closedBall _ _
 have kv:Convex ℝ K:=convex_closedBall _ _
 have lc:IsCompact L:=kl ▸ kc
 have lv:Convex ℝ L:=kl ▸ kv
 have ci:(0:RawCoordinatePair)∈interior L:=by
   rw [←kl]
   change (0:RawCoordinatePair)∈interior (closedBall (0:RawCoordinatePair) 1)
   rw [into]
   exact mem_ball_self zero_lt_one
 have lr:frontier L=sphere (0:RawCoordinatePair) 1:=by
   rw [←kl]
   exact frontier_closedBall (0:RawCoordinatePair) one_ne_zero
 have rr:frontier L=normedMaterialSegmentBook S:=kl ▸ rim
 let e:↥(frontier L)→ sphere (0:RawCoordinatePair) 1:=fun x=>⟨x.val,lr ▸ x.property⟩
 have ei:Function.Injective e:=fun x y h=>Subtype.ext (congrArg (fun z:sphere (0:RawCoordinatePair) 1=>z.val) h)
 have es:Function.Surjective e:=by intro x;exact ⟨⟨x.val,lr.symm ▸ x.property⟩,Subtype.ext rfl⟩
 have ec:Continuous e:=continuous_subtype_val.subtype_mk _
 let H:C(↥(frontier L),RawCoordinatePair):=⟨fun x=>G (e x),G.continuous.comp ec⟩
 have hr:range H=frontier L:=by
   change range (G ∘ e)=frontier L
   rw [es.range_comp G,rg]
   exact lr.symm
 obtain ⟨P,pi,pr,_,mark,frame,m,R,A,book,closedconv,law⟩:=
   every_continuous_faithful_finite_affine_whole_boundary_map_of_two_compact_convex_polyhedral_disks_extends_to_one_exact_relative_finite_affine_whole_disk_map
    stockRawSquareRows stockRawSquareRows lc lc lv lv 0 0 ci ci S sn rr H (gi.comp ei) hr Q D (lr.trans cov) qc (fun i x xm=>on i (e x) xm)
 let v:K→L:=fun x=>⟨x.val,kl ▸ x.property⟩
 have vi:Function.Injective v:=fun x y h=>Subtype.ext (congrArg (fun z:L=>z.val) h)
 have vs:Function.Surjective v:=by intro x;exact ⟨⟨x.val,kl.symm ▸ x.property⟩,Subtype.ext rfl⟩
 have vc:Continuous v:=continuous_subtype_val.subtype_mk _
 let F:C(K,RawCoordinatePair):=⟨fun x=>P (v x),P.continuous.comp vc⟩
 have fr:range F=K:=by
   change range (P ∘ v)=K
   rw [vs.range_comp P,pr]
   exact kl.symm
 refine ⟨F,pi.comp vi,fr,?_,?_,m,R,A,kl.trans book,closedconv,fun i x xm=>law i (v x) xm⟩
 · intro x h
   have e:x.val∈frontier L:=lr.symm ▸ mem_sphere_zero_iff_norm.mpr h
   exact mark (v x) e
 · intro x
   constructor
   · intro h
     have z:P (v x)∈frontier L:=lr.symm ▸ mem_sphere_zero_iff_norm.mpr h
     have hx:x.val∈frontier L:=(frame (v x)).mp z
     exact mem_sphere_zero_iff_norm.mp (lr ▸ hx)
   · intro h
     have hx:x.val∈frontier L:=lr.symm ▸ mem_sphere_zero_iff_norm.mpr h
     have z:P (v x)∈frontier L:=(frame (v x)).mpr hx
     exact mem_sphere_zero_iff_norm.mp (lr ▸ z)
end
end GenuineControlledDiskTaming
end

end

/- Source component Dec30TrueOrderedRawSquareRimArcAndWholeSelfChartJoinedV2; verified SHA256 17ae875ade3192b1fe746916287335d1540ed2e863d2bddb800f56ab8db72ada. -/
section
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Move a whole genuine finite-affine boundary arc of the centered
raw square onto its east side with exactly the supplied parametrization,
while the complementary true original arc is kept as a faithful
reverse-oriented path. This is the ordered-endpoint version; no
triangulation of a nonconvex target is needed. -/
theorem every_ordered_marked_faithful_finite_affine_raw_square_rim_arc_can_become_the_exact_east_side_under_one_finite_affine_whole_boundary_bijection
 (R:ℝ→ℝ×ℝ)(rc:ContinuousOn R (Icc 0 1))(ri:InjOn R (Icc 0 1))
 (a b:ℝ)(a0:0≤a)(ab:a<b)(b1:b<1)
 (r0:R 0=stockCenteredSquareTimedPerimeter a)(r1:R 1=stockCenteredSquareTimedPerimeter b)
 (inside:R '' Icc 0 1⊆sphere (0:ℝ×ℝ) 1)
 (nr:ℕ)(SR:Fin nr→Set ℝ)(DR:Fin nr→ℝ→ᵃ[ℝ](ℝ×ℝ))
 (rcover:Icc (0:ℝ) 1=⋃j,SR j)(rclosed:∀j,IsClosed (SR j)∧Convex ℝ (SR j))
 (rlaw:∀j,∀t∈SR j,R t=DR j t):
 let K:=sphere (0:ℝ×ℝ) 1
 ∃G:C(K,ℝ×ℝ),Function.Injective G∧range G=K∧
  (∀x:K,x.val.1=1→G x=R ((x.val.2+1)/2))∧
  ∃n:ℕ,∃Q:Fin n→Set (ℝ×ℝ),∃A:Fin n→(ℝ×ℝ)→ᵃ[ℝ](ℝ×ℝ),
    K=⋃i,Q i∧(∀i,IsClosed (Q i)∧Convex ℝ (Q i))∧
    ∀i,∀x:K,x.val∈Q i→G x=A i x.val:=by
 classical
 dsimp only
 let K:=sphere (0:ℝ×ℝ) 1
 let T:=Icc (0:ℝ) 1
 let P:=stockCenteredSquareTimedPerimeter
 have pc:ContinuousOn P T:=stockCenteredSquareTimedPerimeter_continuous.continuousOn
 have uniq:∀s∈T,∀t∈T,P s=P t→s=t∨(s=0∧t=1)∨(s=1∧t=0):=
   fun s sm t tm=> (stockCenteredSquareTimedPerimeter_exact_repeat s t sm tm).mp
 have seam:P 0=P 1:=(stockCenteredSquareTimedPerimeter_exact_repeat 0 1 (by norm_num) (by norm_num)).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
 obtain ⟨S,D,cov,sc,on⟩:=stockCenteredSquareTimedPerimeter_exact_four_affine_time_banks
 obtain ⟨U,u0,u1,uu,us,ur,n,SU,DU,ucov,uc,ulaw⟩:=
   every_closed_faithful_finite_affine_unit_time_loop_cut_at_two_distinct_marks_has_a_compatible_pair_of_exact_finite_affine_subtype_paths
     P pc seam uniq 0 (1/4) le_rfl (by norm_num) (by norm_num) S D cov sc on
 let f:ℝ→ℝ:=fun t=>a+(b-a)*t
 let g:ℝ→ℝ:=fun t=>a-(a+1-b)*t
 let A:ℝ→ℝ×ℝ:=P ∘ f
 let B:ℝ→ℝ×ℝ:=fun t=>if 0≤g t then P (g t) else P (g t+1)
 obtain ⟨ac,bc,ai,bi,ap0,ap1,bp0,bp1,cross,full⟩:=
   faithful_closed_unit_time_loop_cut_at_two_distinct_marks_has_two_complete_faithful_arcs P pc seam uniq a b a0 ab b1
 obtain ⟨m,SB,DB,bcov,bb,blaw⟩:=
   finite_affine_closed_unit_time_loop_inherits_exact_finite_affine_time_banks_on_both_arcs_between_any_two_distinct_marks
     P seam a b a0 ab b1 S D cov sc on
 have bd:P a≠P b:=by
   intro e
   rcases uniq a ⟨a0,ab.le.trans b1.le⟩ b ⟨a0.trans ab.le,b1.le⟩ e with h|h|h
   · exact ab.ne h
   · linarith [h.2]
   · linarith [h.1]
 have meet:A '' T∩B '' T={P a,P b}:=by
   ext y;constructor
   · rintro ⟨⟨s,sm,se⟩,⟨t,tm,te⟩⟩
     rcases cross s sm t tm (se.trans te.symm) with h|h
     · left;exact se.symm.trans (h.1.symm ▸ ap0)
     · right;exact se.symm.trans (h.1.symm ▸ ap1)
   · rintro (e|e)
     · change y=P a at e
       exact ⟨⟨0,by norm_num [T],ap0.trans e.symm⟩,⟨0,by norm_num [T],bp0.trans e.symm⟩⟩
     · change y=P b at e
       exact ⟨⟨1,by norm_num [T],ap1.trans e.symm⟩,⟨1,by norm_num [T],bp1.trans e.symm⟩⟩
 have within:R '' T⊆A '' T∪B '' T:=by
   rw [full,stockCenteredSquareTimedPerimeter_exact_range]
   exact inside
 obtain ⟨L,which,lc,li,l0,l1,rr,newUnique⟩:=
   faithful_replacement_arc_with_same_two_endpoints_selects_one_exact_complementary_original_arc_and_preserves_full_cross_label_uniqueness
     A B R (P a) (P b) bd ac bc rc ai bi ri ap0 ap1 bp0 bp1 r0 r1 meet within
 let V:Bool→C(T,ℝ×ℝ):=fun i=>if i then ⟨fun x=>L x.val,continuousOn_iff_continuous_restrict.mp lc⟩
   else ⟨fun x=>R x.val,continuousOn_iff_continuous_restrict.mp rc⟩
 have vu(i j:Bool)(x y:T)(e:V i x=V j y):
   x=y∧(i=j∨x.val=0∨x.val=1):=by
   have h:=newUnique i j x.val x.property y.val y.property (by cases i <;> cases j <;> exact e)
   exact ⟨Subtype.ext h.1,h.2⟩
 have vs(x:T)(h:x.val=0∨x.val=1):V false x=V true x:=by
   change R x.val=L x.val
   rcases h with e|e
   · rw [e,r0,l0]
   · rw [e,r1,l1]
 have rV:range (V false)∪range (V true)=K:=by
   have e1:range (V false)=R '' T:=by
     ext y;constructor
     · rintro ⟨x,rfl⟩;exact ⟨x.val,x.property,rfl⟩
     · rintro ⟨x,xm,rfl⟩;exact ⟨⟨x,xm⟩,rfl⟩
   have e2:range (V true)=L '' T:=by
     ext y;constructor
     · rintro ⟨x,rfl⟩;exact ⟨x.val,x.property,rfl⟩
     · rintro ⟨x,xm,rfl⟩;exact ⟨⟨x,xm⟩,rfl⟩
   rw [e1,e2,rr,full,stockCenteredSquareTimedPerimeter_exact_range]
 have rU:range (U false)∪range (U true)=K:=ur.trans stockCenteredSquareTimedPerimeter_exact_range
 obtain ⟨c,ce⟩:∃c:Bool,L=(if c then B else A):=by
   rcases which with h|h
   · exact ⟨false,h⟩
   · exact ⟨true,h⟩
 let J:=Fin nr⊕Fin m
 let SV:Bool→J→Set ℝ
  | false,.inl j=>SR j
  | false,.inr _=>∅
  | true,.inl _=>∅
  | true,.inr j=>SB c j
 let DV:Bool→J→ℝ→ᵃ[ℝ](ℝ×ℝ)
  | false,.inl j=>DR j
  | false,.inr _=>0
  | true,.inl _=>0
  | true,.inr j=>DB c j
 have vcov(i:Bool):T=⋃j,SV i j:=by
   cases i
   · ext t;constructor
     · intro tm;obtain ⟨j,jm⟩:=mem_iUnion.mp (rcover.le tm)
       exact mem_iUnion.mpr ⟨Sum.inl j,jm⟩
     · intro h;obtain ⟨j,jm⟩:=mem_iUnion.mp h
       rcases j with j|j
       · exact rcover.symm.le (mem_iUnion.mpr ⟨j,jm⟩)
       · exact False.elim jm
   · ext t;constructor
     · intro tm;obtain ⟨j,jm⟩:=mem_iUnion.mp ((bcov c).le tm)
       exact mem_iUnion.mpr ⟨Sum.inr j,jm⟩
     · intro h;obtain ⟨j,jm⟩:=mem_iUnion.mp h
       rcases j with j|j
       · exact False.elim jm
       · exact (bcov c).symm.le (mem_iUnion.mpr ⟨j,jm⟩)
 have vc(i:Bool)(j:J):IsClosed (SV i j)∧Convex ℝ (SV i j):=by
   cases i <;> rcases j with j|j
   · exact rclosed j
   · exact ⟨isClosed_empty,convex_empty⟩
   · exact ⟨isClosed_empty,convex_empty⟩
   · exact bb c j
 have vlaw(i:Bool)(j:J)(x:T)(xm:x.val∈SV i j):V i x=DV i j x.val:=by
   cases i <;> rcases j with j|j
   · exact rlaw j x.val xm
   · exact False.elim xm
   · exact False.elim xm
   · change L x.val=DB c j x.val
     rw [ce]
     cases c
     · exact blaw false j x.val xm
     · exact blaw true j x.val xm
 obtain ⟨H,hi,hr,match',k,W,E0,book,wc,wlaw⟩:=
   two_complete_two_arc_piecewise_affine_boundaries_with_faithful_path_times_and_only_their_two_common_endpoints_admit_one_exact_finite_affine_boundary_bijection
     U V uu vu us vs SU SV DU DV ucov vcov uc vc ulaw vlaw
 let K0:=range (U false)∪range (U true)
 let e:K→K0:=fun x=>⟨x.val,rU.symm.le x.property⟩
 have ei:Function.Injective e:=fun x y h=>Subtype.ext (congrArg (fun z:K0=>z.val) h)
 have es:Function.Surjective e:=by intro x;exact ⟨⟨x.val,rU.le x.property⟩,Subtype.ext rfl⟩
 have ec:Continuous e:=continuous_subtype_val.subtype_mk _
 let G:C(K,ℝ×ℝ):=⟨fun x=>H (e x),H.continuous.comp ec⟩
 have gr:range G=K:=by
   change range (H ∘ e)=K
   rw [es.range_comp H,hr,rV]
 refine ⟨G,hi.comp ei,gr,?_,k,W,E0,rU.symm.trans book,wc,fun i x xm=>wlaw i (e x) xm⟩
 intro x east
 have xn:=mem_sphere_zero_iff_norm.mp x.property
 rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at xn
 have hx:|x.val.2|≤1:=(le_max_right _ _).trans_eq xn
 let t:T:=⟨(x.val.2+1)/2,⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩⟩
 have raw:x.val=U false t:=by
   rw [u0 t]
   have q:0+(1/4-0)*t.val=t.val/4:=by ring
   rw [q]
   change x.val=stockCenteredSquareTimedPerimeter (t.val/4)
   unfold stockCenteredSquareTimedPerimeter
   rw [stockClampUnit_mid _ (by linarith [t.property.1]) (by linarith [t.property.2]),show 4*(t.val/4)=t.val by ring,
      stockPositiveSquarePerimeter_east _ t.property.1 t.property.2]
   exact Prod.ext (by linarith) (by dsimp [t];ring)
 exact match' false t (e x) raw
end
end GenuineControlledDiskTaming

end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A faithful finite-affine raw square rim arc with ordered marked
perimeter endpoints admits a whole-square finite-affine self-chart
taking the east side onto that exact arc with the original prescribed
time label. The whole square, not merely its rim, is reparametrized. -/
theorem every_ordered_marked_faithful_finite_affine_raw_square_rim_arc_can_become_the_exact_east_side_under_one_finite_affine_whole_square_self_chart
 (R:ℝ→RawCoordinatePair)(rc:ContinuousOn R (Icc 0 1))(ri:InjOn R (Icc 0 1))
 (a b:ℝ)(a0:0≤a)(ab:a<b)(b1:b<1)
 (r0:R 0=stockCenteredSquareTimedPerimeter a)(r1:R 1=stockCenteredSquareTimedPerimeter b)
 (inside:R '' Icc 0 1⊆sphere (0:RawCoordinatePair) 1)
 (nr:ℕ)(SR:Fin nr→Set ℝ)(DR:Fin nr→ℝ→ᵃ[ℝ]RawCoordinatePair)
 (rcover:Icc (0:ℝ) 1=⋃j,SR j)(rclosed:∀j,IsClosed (SR j)∧Convex ℝ (SR j))
 (rlaw:∀j,∀t∈SR j,R t=DR j t):
 let K:=closedBall (0:RawCoordinatePair) 1
 ∃F:C(K,RawCoordinatePair),Function.Injective F∧range F=K∧
  (∀x:K,x.val.1=1→F x=R ((x.val.2+1)/2))∧
  (∀x:K,‖F x‖=1↔‖x.val‖=1)∧
  ∃n:ℕ,∃Q:Fin n→Set RawCoordinatePair,∃A:Fin n→RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair,
    K=⋃i,Q i∧(∀i,IsClosed (Q i)∧Convex ℝ (Q i))∧
    ∀i,∀x:K,x.val∈Q i→F x=A i x.val:=by
 classical
 dsimp only
 let K:=closedBall (0:RawCoordinatePair) 1
 obtain ⟨G,gi,rg,east,n,Q,A,cov,qc,on⟩:=
   every_ordered_marked_faithful_finite_affine_raw_square_rim_arc_can_become_the_exact_east_side_under_one_finite_affine_whole_boundary_bijection
    R rc ri a b a0 ab b1 r0 r1 inside nr SR DR rcover rclosed rlaw
 obtain ⟨F,fi,rf,marked,frame,m,W,B,book,wc,law⟩:=
   every_faithful_finite_affine_whole_centered_square_rim_bijection_extends_to_an_exact_marked_finite_affine_whole_square_self_chart
    G gi rg n Q A cov qc on
 refine ⟨F,fi,rf,?_,frame,m,W,B,book,wc,law⟩
 intro x h
 have lo:1≤‖x.val‖:=by
   rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,h,abs_one]
   exact le_max_left _ _
 have hi:‖x.val‖≤1:=mem_closedBall_zero_iff.mp x.property
 have norm:‖x.val‖=1:=le_antisymm hi lo
 exact (marked x norm).trans (east ⟨x.val,mem_sphere_zero_iff_norm.mpr norm⟩ h)
end
end GenuineControlledDiskTaming

end

end

/- Source component Dec30ArbitraryRawRimAndMarkedDiskExactLinearChordReparametrizationJoinedV2; verified SHA256 3897e7bc0664d02fe7d31a34e499d4062b981fa723cc78435c476db1ae776c32. -/
section
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- An arbitrary faithful finite-affine raw square rim arc, with any
orientation and arbitrary distinct endpoints, can be made the east
side of a whole exact finite-affine square self-chart with its fully
prescribed time label. There is no cyclic-order restriction: reversing
the path and the raw second coordinate cancels exactly. -/
theorem every_faithful_finite_affine_raw_square_rim_arc_can_become_the_exact_east_side_under_one_finite_affine_whole_square_self_chart
 (R:ℝ→RawCoordinatePair)(rc:ContinuousOn R (Icc 0 1))(ri:InjOn R (Icc 0 1))
 (inside:R '' Icc 0 1⊆sphere (0:RawCoordinatePair) 1)
 (nr:ℕ)(SR:Fin nr→Set ℝ)(DR:Fin nr→ℝ→ᵃ[ℝ]RawCoordinatePair)
 (rcover:Icc (0:ℝ) 1=⋃j,SR j)(rclosed:∀j,IsClosed (SR j)∧Convex ℝ (SR j))
 (rlaw:∀j,∀t∈SR j,R t=DR j t):
 let K:=closedBall (0:RawCoordinatePair) 1
 ∃F:C(K,RawCoordinatePair),Function.Injective F∧range F=K∧
  (∀x:K,x.val.1=1→F x=R ((x.val.2+1)/2))∧
  (∀x:K,‖F x‖=1↔‖x.val‖=1)∧
  ∃n:ℕ,∃Q:Fin n→Set RawCoordinatePair,∃A:Fin n→RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair,
    K=⋃i,Q i∧(∀i,IsClosed (Q i)∧Convex ℝ (Q i))∧
    ∀i,∀x:K,x.val∈Q i→F x=A i x.val:=by
 classical
 dsimp only
 let K:=closedBall (0:RawCoordinatePair) 1
 let P:=stockCenteredSquareTimedPerimeter
 have seam:P 0=P 1:=(stockCenteredSquareTimedPerimeter_exact_repeat 0 1 (by norm_num) (by norm_num)).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
 have point(t:ℝ)(tm:t∈Icc 0 1):∃a∈Ico (0:ℝ) 1,R t=P a:=by
   have h:=inside ⟨t,tm,rfl⟩
   rw [←stockCenteredSquareTimedPerimeter_exact_range] at h
   obtain ⟨a,am,e⟩:=h
   by_cases e1:a=1
   · exact ⟨0,⟨le_rfl,zero_lt_one⟩,e.symm.trans (by rw [e1];exact seam.symm)⟩
   · exact ⟨a,⟨am.1,lt_of_le_of_ne am.2 e1⟩,e.symm⟩
 obtain ⟨a,am,r0⟩:=point 0 (by norm_num)
 obtain ⟨b,bm,r1⟩:=point 1 (by norm_num)
 have ab:a≠b:=fun e=>zero_ne_one (ri (by norm_num) (by norm_num) (r0.trans (e.symm ▸ r1.symm)))
 rcases lt_or_gt_of_ne ab with h|h
 · exact every_ordered_marked_faithful_finite_affine_raw_square_rim_arc_can_become_the_exact_east_side_under_one_finite_affine_whole_square_self_chart
    R rc ri a b am.1 h bm.2 r0 r1 inside nr SR DR rcover rclosed rlaw
 · let L:ℝ→ᵃ[ℝ]ℝ:=AffineMap.lineMap 1 0
   have leq(t:ℝ):L t=1-t:=by rw [show L t=AffineMap.lineMap (k:=ℝ) 1 0 t from rfl,AffineMap.lineMap_apply_module'];ring
   have lm(t:ℝ)(tm:t∈Icc 0 1):L t∈Icc 0 1:=by rw [leq];exact ⟨by linarith [tm.2],by linarith [tm.1]⟩
   have inv(t:ℝ):L (L t)=t:=by rw [leq,leq];ring
   let R':ℝ→RawCoordinatePair:=R ∘ L
   have rc':ContinuousOn R' (Icc 0 1):=rc.comp L.continuous_of_finiteDimensional.continuousOn (fun {t} tm=>lm t tm)
   have ri':InjOn R' (Icc 0 1):=by
     intro s sm t tm eq
     have e:L s=L t:=ri (lm s sm) (lm t tm) eq
     rw [leq,leq] at e;linarith
   have r0':R' 0=P b:=by change R (L 0)=P b;rw [leq,sub_zero,r1]
   have r1':R' 1=P a:=by change R (L 1)=P a;rw [leq,sub_self,r0]
   have in':R' '' Icc 0 1⊆sphere (0:RawCoordinatePair) 1:=by
     rintro x ⟨t,tm,rfl⟩
     exact inside ⟨L t,lm t tm,rfl⟩
   let S'(j:Fin nr):Set ℝ:=L ⁻¹' SR j
   let D'(j:Fin nr):ℝ→ᵃ[ℝ]RawCoordinatePair:=(DR j).comp L
   have cov':Icc (0:ℝ) 1=⋃j,S' j:=by
     ext t;constructor
     · intro tm
       obtain ⟨j,jm⟩:=mem_iUnion.mp (rcover.le (lm t tm))
       exact mem_iUnion.mpr ⟨j,jm⟩
     · intro tm
       obtain ⟨j,jm⟩:=mem_iUnion.mp tm
       have e:L t∈Icc 0 1:=rcover.symm.le (mem_iUnion.mpr ⟨j,jm⟩)
       exact inv t ▸ lm (L t) e
   have closed'(j:Fin nr):IsClosed (S' j)∧Convex ℝ (S' j):=
     ⟨(rclosed j).1.preimage L.continuous_of_finiteDimensional,(rclosed j).2.affine_preimage L⟩
   have law'(j:Fin nr)(t:ℝ)(tm:t∈S' j):R' t=D' j t:=rlaw j (L t) tm
   obtain ⟨F,fi,rf,east,frame,n,Q,A,cov,qc,on⟩:=
     every_ordered_marked_faithful_finite_affine_raw_square_rim_arc_can_become_the_exact_east_side_under_one_finite_affine_whole_square_self_chart
       R' rc' ri' b a bm.1 h am.2 r0' r1' in' nr S' D' cov' closed' law'
   have mark(x:K):F x∈frontier K↔‖x.val‖=1:=by
     rw [frontier_closedBall (0:RawCoordinatePair) one_ne_zero,mem_sphere_zero_iff_norm]
     exact frame x
   obtain ⟨G,gi,rg,marked,reflect,W,B,book,wc,wlaw⟩:=
     every_faithful_marked_finite_affine_centered_square_chart_admits_independent_signed_raw_coordinate_reflections_with_exact_transported_affine_cover
       false true K F fi rf mark n Q A cov qc on
   refine ⟨G,gi,rg,?_,?_,n,W,B,book,wc,wlaw⟩
   · intro x xe
     let y:K:=⟨(x.val.1,-x.val.2),mem_closedBall_zero_iff.mpr (by
       rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg]
       have h:=mem_closedBall_zero_iff.mp x.property
       rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at h;exact h)⟩
     rw [reflect x y rfl,east y xe]
     change R (L ((-x.val.2+1)/2))=R ((x.val.2+1)/2)
     rw [leq]
     congr 1 <;> ring
   · intro x
     have eq:frontier K=sphere (0:RawCoordinatePair) 1:=frontier_closedBall (0:RawCoordinatePair) one_ne_zero
     constructor
     · intro h
       exact (marked x).mp (eq.symm.le (mem_sphere_zero_iff_norm.mpr h))
     · intro h
       exact mem_sphere_zero_iff_norm.mp (eq.le ((marked x).mpr h))
end
end GenuineControlledDiskTaming

end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Reparametrize the entire source square of any faithful marked
finite-affine disk chart so that any prescribed actual nondegenerate
straight boundary chord becomes its exact linearly parametrized
east side. The target region and marked frontier are unchanged.
The pullback chord uses the genuine finite-affine inverse, and the
whole disk composition uses the exact common affine carrier refinement. -/
theorem every_faithful_marked_finite_affine_square_disk_chart_with_one_actual_boundary_segment_has_one_exact_reparametrized_finite_affine_disk_chart_with_that_whole_segment_as_its_linearly_parametrized_east_side
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 (U:Set E)(b d:E)(bd:b≠d)(seam:segment ℝ b d⊆frontier U) :
 let K:=closedBall (0:RawCoordinatePair) 1
 ∀(F:C(K,E)),Function.Injective F→ range F=U→
 (∀x:K,F x∈frontier U↔‖x.val‖=1)→
 ∀(n:ℕ)(Q:Fin n→Set RawCoordinatePair)(D:Fin n→RawCoordinatePair→ᵃ[ℝ]E), K=⋃i,Q i→
 (∀i,IsClosed (Q i)∧Convex ℝ (Q i))→
 (∀i,∀x:K,x.val∈Q i→F x=D i x.val)→
 ∃W:C(K,E),Function.Injective W∧range W=U∧
  (∀x:K,W x∈frontier U↔‖x.val‖=1)∧
  (∀x:K,x.val.1=1→W x=AffineMap.lineMap (k:=ℝ) b d ((x.val.2+1)/2))∧
  ∃k:ℕ,∃S:Fin k→Set RawCoordinatePair,∃A:Fin k→RawCoordinatePair→ᵃ[ℝ]E,
    K=⋃i,S i∧(∀i,IsClosed (S i)∧Convex ℝ (S i))∧
    ∀i,∀x:K,x.val∈S i→W x=A i x.val:=by
 classical
 dsimp only
 let K:=closedBall (0:RawCoordinatePair) 1
 intro F fi rf marked n Q D cov qc on
 let L:=range F
 obtain ⟨G,gi,rg,gle,ginv,B,bcov,bc,bon⟩:=
   every_faithful_finite_closed_convex_affine_drawing_of_a_compact_set_has_a_continuous_finite_affine_inverse_on_its_exact_whole_image
     K (isCompact_closedBall _ _) F fi n Q D cov qc on
 let V:ℝ→ᵃ[ℝ]E:=AffineMap.lineMap b d
 have uc:IsClosed U:=by
   rw [←rf]
   letI:CompactSpace K:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
   exact (isCompact_range F.continuous).isClosed
 have clamp(t:ℝ):stockClampUnit t∈Icc (0:ℝ) 1:=by
   unfold stockClampUnit
   exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
 have vmem(t:ℝ)(tm:t∈Icc (0:ℝ) 1):V t∈frontier U:=by
   apply seam
   rw [segment_eq_image_lineMap]
   exact ⟨t,tm,rfl⟩
 let p:ℝ→L:=fun t=>⟨V (stockClampUnit t),rf.symm.le (uc.frontier_subset (vmem _ (clamp t)))⟩
 have pc:Continuous p:=by
   have c:Continuous stockClampUnit:=by unfold stockClampUnit;fun_prop
   exact (V.continuous_of_finiteDimensional.comp c).subtype_mk _
 let R:ℝ→RawCoordinatePair:=G ∘ p
 have rc:Continuous R:=G.continuous.comp pc
 have pForm(t:ℝ)(tm:t∈Icc (0:ℝ) 1):(p t).val=V t:=by
   change V (stockClampUnit t)=V t
   rw [stockClampUnit_mid t tm.1 tm.2]
 have ri:InjOn R (Icc 0 1):=by
   intro s sm t tm eq
   have e:=congrArg (fun z:L=>z.val) (gi eq)
   rw [pForm s sm,pForm t tm] at e
   exact AffineMap.lineMap_injective ℝ bd e
 have inside:R '' Icc 0 1⊆sphere (0:RawCoordinatePair) 1:=by
   rintro z ⟨t,tm,rfl⟩
   obtain ⟨x,gx,fx⟩:=ginv (p t)
   have h:F x∈frontier U:=by rw [fx,pForm t tm];exact vmem t tm
   have norm:‖x.val‖=1:=(marked x).mp h
   change G (p t)∈sphere (0:RawCoordinatePair) 1
   rw [gx]
   exact mem_sphere_zero_iff_norm.mpr norm
 let P(i:Fin n):Set ℝ:=Icc 0 1∩V ⁻¹' (D i '' Q i)
 let C0(i:Fin n):ℝ→ᵃ[ℝ]RawCoordinatePair:=(B i).comp V
 have coverR:Icc (0:ℝ) 1=⋃i,P i:=by
   ext t;constructor
   · intro tm
     obtain ⟨i,im⟩:=mem_iUnion.mp (bcov.le (p t).property)
     exact mem_iUnion.mpr ⟨i,tm,by change V t∈D i '' Q i;rw [←pForm t tm];exact im⟩
   · intro tm
     obtain ⟨i,im⟩:=mem_iUnion.mp tm
     exact im.1
 have cc(i:Fin n):IsClosed (P i)∧Convex ℝ (P i):=
   ⟨isClosed_Icc.inter ((bc i).1.preimage V.continuous_of_finiteDimensional),
    (convex_Icc 0 1).inter ((bc i).2.affine_preimage V)⟩
 have lawR(i:Fin n)(t:ℝ)(tm:t∈P i):R t=C0 i t:=by
   have eq:(p t).val=V t:=pForm t tm.1
   have h:(p t).val∈D i '' Q i:=eq.symm ▸ tm.2
   change G (p t)=B i (V t)
   rw [bon i (p t) h,eq]
 obtain ⟨H,hi,hr,east,frame,m,J,C1,jbook,jc,jon⟩:=
   every_faithful_finite_affine_raw_square_rim_arc_can_become_the_exact_east_side_under_one_finite_affine_whole_square_self_chart
     R rc.continuousOn ri inside n P C0 coverR cc lawR
 let M:K→K:=fun x=>⟨H x,hr.le (mem_range_self x)⟩
 have mi:Function.Injective M:=fun x y eq=>hi (congrArg (fun z:K=>z.val) eq)
 have ms:Function.Surjective M:=by intro x;obtain ⟨y,e⟩:=hr.symm.le x.property;exact ⟨y,Subtype.ext e⟩
 have mc:Continuous M:=H.continuous.subtype_mk _
 let W:C(K,E):=⟨fun x=>F (M x),F.continuous.comp mc⟩
 have wi:Function.Injective W:=fi.comp mi
 have wr:range W=U:=by
   change range (F ∘ M)=U
   rw [ms.range_comp F,rf]
 have wf(x:K):W x∈frontier U↔‖x.val‖=1:=by change F (M x)∈frontier U↔_;rw [marked];exact frame x
 have we(x:K)(xe:x.val.1=1):W x=V ((x.val.2+1)/2):=by
   have norm:=mem_closedBall_zero_iff.mp x.property
   rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at norm
   have y:|x.val.2|≤1:=(le_max_right _ _).trans norm
   let t:ℝ:=(x.val.2+1)/2
   have tm:t∈Icc 0 1:=⟨by dsimp [t];linarith [(abs_le.mp y).1],by dsimp [t];linarith [(abs_le.mp y).2]⟩
   have h:H x=G (p t):=east x xe
   obtain ⟨z,ge,fe⟩:=ginv (p t)
   have eq:M x=z:=Subtype.ext (h.trans ge)
   change F (M x)=V t
   rw [eq,fe,pForm t tm]
 let I:=Fin m×Fin n
 let S(i:I):Set RawCoordinatePair:=J i.1∩(C1 i.1) ⁻¹' Q i.2
 let A(i:I):RawCoordinatePair→ᵃ[ℝ]E:=(D i.2).comp (C1 i.1)
 have cover:K=⋃i,S i:=by
   ext z;constructor
   · intro zm
     let x:K:=⟨z,zm⟩
     obtain ⟨i,im⟩:=mem_iUnion.mp (jbook.le zm)
     obtain ⟨j,jm⟩:=mem_iUnion.mp (cov.le (M x).property)
     have h:(M x).val=C1 i z:=jon i x im
     exact mem_iUnion.mpr ⟨(i,j),⟨im,by change C1 i z∈Q j; rw [←h]; exact jm⟩⟩
   · intro zm
     obtain ⟨i,im⟩:=mem_iUnion.mp zm
     exact jbook.symm.le (mem_iUnion.mpr ⟨i.1,im.1⟩)
 have sc(i:I):IsClosed (S i)∧Convex ℝ (S i):=
   ⟨(jc i.1).1.inter ((qc i.2).1.preimage (C1 i.1).continuous_of_finiteDimensional),
    (jc i.1).2.inter ((qc i.2).2.affine_preimage (C1 i.1))⟩
 have law(i:I)(x:K)(xm:x.val∈S i):W x=A i x.val:=by
   have e:(M x).val=C1 i.1 x.val:=jon i.1 x xm.1
   change F (M x)=D i.2 (C1 i.1 x.val)
   rw [on i.2 (M x) (e.symm ▸ xm.2),e]
 let k:=Fintype.card I
 let e:Fin k≃I:=(Fintype.equivFin I).symm
 refine ⟨W,wi,wr,wf,we,k,fun i=>S (e i),fun i=>A (e i),?_,fun i=>sc (e i),fun i=>law (e i)⟩
 change K=⋃i,S (e i)
 rw [cover]
 ext z;constructor
 · intro h
   obtain ⟨i,im⟩:=mem_iUnion.mp h
   obtain ⟨j,rfl⟩:=e.surjective i
   exact mem_iUnion.mpr ⟨j,im⟩
 · intro h
   obtain ⟨j,jm⟩:=mem_iUnion.mp h
   exact mem_iUnion.mpr ⟨e j,jm⟩
end
end GenuineControlledDiskTaming

end

end

/- Source component Dec30ActualGeneralTargetChordAndIntrinsicRoundBridgeJoinedV1; verified SHA256 b17c75cc93eb2dfc2d636339409fe8d17ff04ea99a94807cf0bbe928b175b079. -/
section
section
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Two independently verified finite-affine unit-square disk
charts join along the exact whole common linearly parametrized
east/west side, yielding one genuine continuous faithful finite
closed convex affine chart from the entire original square.
The actual outer-frame recognition follows from the explicitly
known boundary of the target union and the exact open chord. -/
theorem two_genuine_finite_affine_closed_square_disk_charts_with_one_exact_linear_common_chord_glue_to_one_entire_finite_affine_closed_square_disk_chart_in_any_finite_dimensional_real_target
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 (U V:Set E)(uc:IsClosed U)(vc:IsClosed V)(b d:E)(bd:b≠d) :
 let K:=closedBall (0:RawCoordinatePair) 1
 ∀(F G:C(K,E)),Function.Injective F→Function.Injective G→
 range F=U→ range G=V→
 (∀x:K,F x∈frontier U↔‖x.val‖=1)→(∀x:K,G x∈frontier V↔‖x.val‖=1)→
 (∀x:K,x.val.1=1→F x=AffineMap.lineMap (k:=ℝ) b d ((x.val.2+1)/2))→
 (∀x:K,x.val.1= -1→G x=AffineMap.lineMap (k:=ℝ) b d ((x.val.2+1)/2))→
 U∩V=segment ℝ b d→ segment ℝ b d⊆frontier U→ segment ℝ b d⊆frontier V→
 frontier (U∪V)=(frontier U∪frontier V)\openSegment ℝ b d→
 ∀(n m:ℕ)(Q:Fin n→Set RawCoordinatePair)(R:Fin m→Set RawCoordinatePair)
 (A:Fin n→RawCoordinatePair→ᵃ[ℝ]E)(B:Fin m→RawCoordinatePair→ᵃ[ℝ]E),
 K=⋃i,Q i→K=⋃j,R j→(∀i,IsClosed (Q i)∧Convex ℝ (Q i))→
 (∀j,IsClosed (R j)∧Convex ℝ (R j))→
 (∀i,∀x:K,x.val∈Q i→F x=A i x.val)→(∀j,∀x:K,x.val∈R j→G x=B j x.val)→
 ∃H:C(K,E),Function.Injective H∧range H=U∪V∧
  (∀x:K,H x∈frontier (U∪V)↔‖x.val‖=1)∧
  ∃k:ℕ,∃S:Fin k→Set RawCoordinatePair,∃B':Fin k→RawCoordinatePair→ᵃ[ℝ]E,
    K=⋃i,S i∧(∀i,IsClosed (S i)∧Convex ℝ (S i))∧
    ∀i,∀x:K,x.val∈S i→H x=B' i x.val:=by
 classical
 dsimp only
 let K:=closedBall (0:RawCoordinatePair) 1
 intro F G fi gi fr gr ff gf east west joint ur vr boundary n m Q R A B fq grq qc rc fon gon
 let X:RawCoordinatePair→ᵃ[ℝ]ℝ:=(LinearMap.fst ℝ ℝ ℝ).toAffineMap
 let Y:RawCoordinatePair→ᵃ[ℝ]ℝ:=(LinearMap.snd ℝ ℝ ℝ).toAffineMap
 let Const(c:ℝ):RawCoordinatePair→ᵃ[ℝ]ℝ:=AffineMap.const ℝ RawCoordinatePair c
 let L:RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair:=((2:ℝ) • X+Const 1).prod Y
 let M:RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair:=((2:ℝ) • X-Const 1).prod Y
 have Lform(x:RawCoordinatePair):L x=(2*x.1+1,x.2):=by simp [L,X,Y,Const]
 have Mform(x:RawCoordinatePair):M x=(2*x.1-1,x.2):=by simp [M,X,Y,Const]
 have coord(x:K):(-1≤x.val.1∧x.val.1≤1)∧(-1≤x.val.2∧x.val.2≤1):=by
   have h:=mem_closedBall_zero_iff.mp x.property
   rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le] at h
   exact h
 have leftMem(x:K)(xl:x.val.1≤0):L x.val∈K:=by
   obtain ⟨⟨a,b⟩,⟨c,d⟩⟩:=coord x
   rw [Lform,mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
   exact ⟨⟨by linarith,by linarith⟩,⟨c,d⟩⟩
 have rightMem(x:K)(xr:0≤x.val.1):M x.val∈K:=by
   obtain ⟨⟨a,b⟩,⟨c,d⟩⟩:=coord x
   rw [Mform,mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
   exact ⟨⟨by linarith,by linarith⟩,⟨c,d⟩⟩
 let l(x:K)(h:x.val.1≤0):K:=⟨L x.val,leftMem x h⟩
 let r(x:K)(h:0≤x.val.1):K:=⟨M x.val,rightMem x h⟩
 let H0(x:K):E:=if h:x.val.1≤0 then F (l x h) else G (r x (le_of_not_ge h))
 have hl(x:K)(h:x.val.1≤0):H0 x=F (l x h):=dif_pos h
 have hr(x:K)(h:0≤x.val.1):H0 x=G (r x h):=by
   by_cases e:x.val.1≤0
   · have z:x.val.1=0:=le_antisymm e h
     rw [hl x e,east (l x e) (by change (L x.val).1=1;rw [Lform,z];norm_num),
       west (r x h) (by change (M x.val).1= -1;rw [Mform,z];norm_num)]
     change AffineMap.lineMap (k:=ℝ) b d (((L x.val).2+1)/2)=AffineMap.lineMap (k:=ℝ) b d (((M x.val).2+1)/2)
     rw [Lform,Mform]
   · exact dif_neg e
 have originalLeft(y:K):∃x:K,∃h:x.val.1≤0,l x h=y:=by
   let v:RawCoordinatePair:=((y.val.1-1)/2,y.val.2)
   obtain ⟨⟨a,b⟩,⟨c,d⟩⟩:=coord y
   have vm:v∈K:=by
     rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
     change ((-1≤(y.val.1-1)/2)∧((y.val.1-1)/2≤1))∧_
     exact ⟨⟨by linarith,by linarith⟩,c,d⟩
   let x:K:=⟨v,vm⟩
   have xl:x.val.1≤0:=by change (y.val.1-1)/2≤0;linarith
   refine ⟨x,xl,Subtype.ext ?_⟩
   change L v=y.val
   rw [Lform]
   exact Prod.ext (by dsimp [v];ring) rfl
 have originalRight(y:K):∃x:K,∃h:0≤x.val.1,r x h=y:=by
   let v:RawCoordinatePair:=((y.val.1+1)/2,y.val.2)
   obtain ⟨⟨a,b⟩,⟨c,d⟩⟩:=coord y
   have vm:v∈K:=by
     rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
     change ((-1≤(y.val.1+1)/2)∧((y.val.1+1)/2≤1))∧_
     exact ⟨⟨by linarith,by linarith⟩,c,d⟩
   let x:K:=⟨v,vm⟩
   have xr:0≤x.val.1:=by change 0≤(y.val.1+1)/2;linarith
   refine ⟨x,xr,Subtype.ext ?_⟩
   change M v=y.val
   rw [Mform]
   exact Prod.ext (by dsimp [v];ring) rfl
 have sideA(x:K):F x∈segment ℝ b d↔x.val.1=1:=by
   constructor
   · intro h
     rw [segment_eq_image_lineMap] at h
     obtain ⟨t,tm,e⟩:=h
     let y:RawCoordinatePair:=(1,2*t-1)
     have ym:y∈K:=by
       rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
       exact ⟨⟨by norm_num,by norm_num⟩,⟨by dsimp [y];linarith [tm.1],by dsimp [y];linarith [tm.2]⟩⟩
     let z:K:=⟨y,ym⟩
     have eq:F z=F x:=by rw [east z rfl,show (z.val.2+1)/2=t by dsimp [z,y];ring,e]
     exact congrArg (fun q:K=>q.val.1) (fi eq).symm
   · intro h
     rw [east x h,segment_eq_image_lineMap]
     exact ⟨(x.val.2+1)/2,⟨by linarith [(coord x).2.1],by linarith [(coord x).2.2]⟩,rfl⟩
 have sideB(x:K):G x∈segment ℝ b d↔x.val.1= -1:=by
   constructor
   · intro h
     rw [segment_eq_image_lineMap] at h
     obtain ⟨t,tm,e⟩:=h
     let y:RawCoordinatePair:=(-1,2*t-1)
     have ym:y∈K:=by
       rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
       exact ⟨⟨by norm_num,by norm_num⟩,⟨by dsimp [y];linarith [tm.1],by dsimp [y];linarith [tm.2]⟩⟩
     let z:K:=⟨y,ym⟩
     have eq:G z=G x:=by rw [west z rfl,show (z.val.2+1)/2=t by dsimp [z,y];ring,e]
     exact congrArg (fun q:K=>q.val.1) (gi eq).symm
   · intro h
     rw [west x h,segment_eq_image_lineMap]
     exact ⟨(x.val.2+1)/2,⟨by linarith [(coord x).2.1],by linarith [(coord x).2.2]⟩,rfl⟩
 let J:=Fin n⊕Fin m
 let S:J→Set RawCoordinatePair
   | .inl i=> {x|x.1≤0}∩L ⁻¹' Q i
   | .inr j=> {x|0≤x.1}∩M ⁻¹' R j
 let D:J→RawCoordinatePair→ᵃ[ℝ]E
   | .inl i=>(A i).comp L
   | .inr j=>(B j).comp M
 have cover:K=⋃j,S j:=by
   ext x;constructor
   · intro xm
     let z:K:=⟨x,xm⟩
     by_cases e:x.1≤0
     · obtain ⟨i,im⟩:=mem_iUnion.mp (fq.le (leftMem z e))
       exact mem_iUnion.mpr ⟨Sum.inl i,e,im⟩
     · obtain ⟨i,im⟩:=mem_iUnion.mp (grq.le (rightMem z (le_of_not_ge e)))
       exact mem_iUnion.mpr ⟨Sum.inr i,le_of_not_ge e,im⟩
   · intro h
     obtain ⟨i,im⟩:=mem_iUnion.mp h
     have normx:(-1≤x.1∧x.1≤1)∧(-1≤x.2∧x.2≤1):=by
       rcases i with i|i
       · have v:L x∈K:=fq.symm.le (mem_iUnion.mpr ⟨i,im.2⟩)
         have q:=coord ⟨L x,v⟩
         change (-1≤(L x).1∧(L x).1≤1)∧(-1≤(L x).2∧(L x).2≤1) at q
         rw [Lform] at q
         exact ⟨⟨by linarith [q.1.1],by linarith [im.1]⟩,q.2⟩
       · have v:M x∈K:=grq.symm.le (mem_iUnion.mpr ⟨i,im.2⟩)
         have q:=coord ⟨M x,v⟩
         change (-1≤(M x).1∧(M x).1≤1)∧(-1≤(M x).2∧(M x).2≤1) at q
         rw [Mform] at q
         exact ⟨⟨by linarith [im.1],by linarith [q.1.2]⟩,q.2⟩
     rwa [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
 have sc(j:J):IsClosed (S j)∧Convex ℝ (S j):=by
   rcases j with i|i
   · exact ⟨(isClosed_le continuous_fst continuous_const).inter ((qc i).1.preimage L.continuous_of_finiteDimensional),
       (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear _).inter ((qc i).2.affine_preimage L)⟩
   · exact ⟨(isClosed_le continuous_const continuous_fst).inter ((rc i).1.preimage M.continuous_of_finiteDimensional),
       (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear _).inter ((rc i).2.affine_preimage M)⟩
 have hon(j:J)(x:K)(xm:x.val∈S j):H0 x=D j x.val:=by
   rcases j with i|i
   · exact (hl x xm.1).trans (fon i (l x xm.1) xm.2)
   · exact (hr x xm.1).trans (gon i (r x xm.1) xm.2)
 let tiles (j:J):Set K:=Subtype.val ⁻¹' S j
 have all:(⋃j,tiles j)=univ:=by
   apply Set.eq_univ_of_forall
   intro x;obtain ⟨j,jm⟩:=mem_iUnion.mp (cover.le x.property);exact mem_iUnion.mpr ⟨j,jm⟩
 have hc:Continuous H0:=(locallyFinite_of_finite tiles).continuous all (fun j=>(sc j).1.preimage continuous_subtype_val)
   (fun j=>((D j).continuous_of_finiteDimensional.comp continuous_subtype_val).continuousOn.congr (fun x xm=>hon j x xm))
 let H:C(K,E):=⟨H0,hc⟩
 have injectL:Function.Injective L:=by
   intro x y e
   rw [Lform,Lform] at e
   exact Prod.ext (by have q:=congrArg Prod.fst e;simp only at q;linarith) (by have q:=congrArg (fun z:RawCoordinatePair=>z.2) e; exact q)
 have injectM:Function.Injective M:=by
   intro x y e
   rw [Mform,Mform] at e
   exact Prod.ext (by have q:=congrArg Prod.fst e;simp only at q;linarith) (by have q:=congrArg (fun z:RawCoordinatePair=>z.2) e; exact q)
 have cross(x y:K)(xl:x.val.1≤0)(yr:0≤y.val.1)(e:H x=H y):x=y:=by
   change H0 x=H0 y at e
   rw [hl x xl,hr y yr] at e
   have meet:F (l x xl)∈U∩V:=⟨fr.le (mem_range_self _),e.symm ▸ (gr.le (mem_range_self _))⟩
   rw [joint] at meet
   have xs: (l x xl).val.1=1:=(sideA _).mp meet
   have ys: (r y yr).val.1= -1:=(sideB _).mp (e ▸ meet)
   rw [east _ xs,west _ ys] at e
   have q:=AffineMap.lineMap_injective ℝ bd e
   have xz:x.val.1=0:=by change (L x.val).1=1 at xs;rw [Lform] at xs;simp only at xs;linarith
   have yz:y.val.1=0:=by change (M y.val).1= -1 at ys;rw [Mform] at ys;simp only at ys;linarith
   change ((L x.val).2+1)/2=((M y.val).2+1)/2 at q
   rw [Lform,Mform] at q
   exact Subtype.ext (Prod.ext (xz.trans yz.symm) (by linarith))
 have hi:Function.Injective H:=by
   intro x y e
   by_cases xl:x.val.1≤0
   · by_cases yl:y.val.1≤0
     · change H0 x=H0 y at e;rw [hl x xl,hl y yl] at e
       exact Subtype.ext (injectL (congrArg (fun z:K=>z.val) (fi e)))
     · exact cross x y xl (le_of_not_ge yl) e
   · by_cases yl:y.val.1≤0
     · exact (cross y x yl (le_of_not_ge xl) e.symm).symm
     · change H0 x=H0 y at e;rw [hr x (le_of_not_ge xl),hr y (le_of_not_ge yl)] at e
       exact Subtype.ext (injectM (congrArg (fun z:K=>z.val) (gi e)))
 have rg:range H=U∪V:=by
   ext z;constructor
   · rintro ⟨x,rfl⟩
     change H0 x∈U∪V
     by_cases h:x.val.1≤0
     · rw [hl x h];exact Or.inl (fr.le (mem_range_self _))
     · rw [hr x (le_of_not_ge h)];exact Or.inr (gr.le (mem_range_self _))
   · rintro (um|vm)
     · obtain ⟨y,e⟩:=fr.symm.le um
       obtain ⟨x,h,rfl⟩:=originalLeft y
       exact ⟨x,(hl x h).trans e⟩
     · obtain ⟨y,e⟩:=gr.symm.le vm
       obtain ⟨x,h,rfl⟩:=originalRight y
       exact ⟨x,(hr x h).trans e⟩
 have openA(x:K):F x∈openSegment ℝ b d↔x.val.1=1∧|x.val.2|<1:=by
   constructor
   · intro h
     have s:=(sideA x).mp (openSegment_subset_segment ℝ b d h)
     rw [east x s,openSegment_eq_image_lineMap] at h
     obtain ⟨t,tm,e⟩:=h
     have q:=AffineMap.lineMap_injective ℝ bd e
     refine ⟨s,abs_lt.mpr ⟨by linarith [tm.1],by linarith [tm.2]⟩⟩
   · rintro ⟨s,h⟩
     rw [east x s,openSegment_eq_image_lineMap]
     have hh:=abs_lt.mp h
     exact ⟨(x.val.2+1)/2,⟨by linarith,by linarith⟩,rfl⟩
 have openB(x:K):G x∈openSegment ℝ b d↔x.val.1= -1∧|x.val.2|<1:=by
   constructor
   · intro h
     have s:=(sideB x).mp (openSegment_subset_segment ℝ b d h)
     rw [west x s,openSegment_eq_image_lineMap] at h
     obtain ⟨t,tm,e⟩:=h
     have q:=AffineMap.lineMap_injective ℝ bd e
     refine ⟨s,abs_lt.mpr ⟨by linarith [tm.1],by linarith [tm.2]⟩⟩
   · rintro ⟨s,h⟩
     rw [west x s,openSegment_eq_image_lineMap]
     have hh:=abs_lt.mp h
     exact ⟨(x.val.2+1)/2,⟨by linarith,by linarith⟩,rfl⟩
 have outer(x:K):H x∈frontier (U∪V)↔‖x.val‖=1:=by
   obtain ⟨⟨xlo,xhi⟩,⟨ylo,yhi⟩⟩:=coord x
   have yn:|x.val.2|≤1:=abs_le.mpr ⟨ylo,yhi⟩
   by_cases xl:x.val.1≤0
   · have im:F (l x xl)∈U:=fr.le (mem_range_self _)
     have union:F (l x xl)∈frontier U∪frontier V↔F (l x xl)∈frontier U:=by
       constructor
       · rintro (h|h)
         · exact h
         · exact ur (joint.le ⟨im,vc.frontier_subset h⟩)
       · exact Or.inl
     change H0 x∈frontier (U∪V)↔_
     rw [hl x xl,boundary,mem_diff,union,ff,openA]
     change (‖L x.val‖=1∧¬((L x.val).1=1∧|(L x.val).2|<1))↔‖x.val‖=1
     simp only [Lform,Prod.norm_def,Real.norm_eq_abs]
     have ax:|x.val.1|= -x.val.1:=abs_of_nonpos xl
     rw [ax]
     have eqL:|2*x.val.1+1|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
     have qeq: max |2*x.val.1+1| |x.val.2|=1↔|2*x.val.1+1|=1∨|x.val.2|=1:=by
       constructor
       · intro h
         rcases le_total |2*x.val.1+1| |x.val.2| with e|e
         · right;simpa only [max_eq_right e] using h
         · left;simpa only [max_eq_left e] using h
       · rintro (h|h)
         · rw [h,max_eq_left yn]
         · rw [h,max_eq_right eqL]
     have req:max (-x.val.1) |x.val.2|=1↔-x.val.1=1∨|x.val.2|=1:=by
       constructor
       · intro h
         rcases le_total (-x.val.1) |x.val.2| with e|e
         · right;simpa only [max_eq_right e] using h
         · left;simpa only [max_eq_left e] using h
       · rintro (h|h)
         · rw [h,max_eq_left yn]
         · rw [h,max_eq_right (by linarith)]
     rw [qeq,req]
     constructor
     · rintro ⟨h,no⟩
       rcases h with h|h
       · by_cases t:0≤2*x.val.1+1
         · rw [abs_of_nonneg t] at h
           have e2:|x.val.2|=1:=le_antisymm yn (le_of_not_gt (fun e=>no ⟨h,e⟩))
           exact Or.inr e2
         · rw [abs_of_neg (lt_of_not_ge t)] at h
           exact Or.inl (by linarith)
       · exact Or.inr h
     · rintro (h|h)
       · have eq:2*x.val.1+1= -1:=by linarith
         exact ⟨Or.inl (by rw [eq];norm_num),fun e=>by linarith [e.1]⟩
       · exact ⟨Or.inr h,fun e=>by linarith [e.2]⟩
   · have xr:0≤x.val.1:=le_of_not_ge xl
     have im:G (r x xr)∈V:=gr.le (mem_range_self _)
     have union:G (r x xr)∈frontier U∪frontier V↔G (r x xr)∈frontier V:=by
       constructor
       · rintro (h|h)
         · exact vr (joint.le ⟨uc.frontier_subset h,im⟩)
         · exact h
       · exact Or.inr
     change H0 x∈frontier (U∪V)↔_
     rw [hr x xr,boundary,mem_diff,union,gf,openB]
     change (‖M x.val‖=1∧¬((M x.val).1= -1∧|(M x.val).2|<1))↔‖x.val‖=1
     simp only [Mform,Prod.norm_def,Real.norm_eq_abs]
     rw [abs_of_nonneg xr]
     have eqR:|2*x.val.1-1|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
     have qeq:max |2*x.val.1-1| |x.val.2|=1↔|2*x.val.1-1|=1∨|x.val.2|=1:=by
       constructor
       · intro h
         rcases le_total |2*x.val.1-1| |x.val.2| with e|e
         · right;simpa only [max_eq_right e] using h
         · left;simpa only [max_eq_left e] using h
       · rintro (h|h)
         · rw [h,max_eq_left yn]
         · rw [h,max_eq_right eqR]
     have req:max x.val.1 |x.val.2|=1↔x.val.1=1∨|x.val.2|=1:=by
       constructor
       · intro h
         rcases le_total x.val.1 |x.val.2| with e|e
         · right;simpa only [max_eq_right e] using h
         · left;simpa only [max_eq_left e] using h
       · rintro (h|h)
         · rw [h,max_eq_left yn]
         · rw [h,max_eq_right xhi]
     rw [qeq,req]
     constructor
     · rintro ⟨h,no⟩
       rcases h with h|h
       · by_cases t:0≤2*x.val.1-1
         · rw [abs_of_nonneg t] at h
           exact Or.inl (by linarith)
         · rw [abs_of_neg (lt_of_not_ge t)] at h
           have e0:2*x.val.1-1= -1:=by linarith
           have e2:|x.val.2|=1:=le_antisymm yn (le_of_not_gt (fun e=>no ⟨e0,e⟩))
           exact Or.inr e2
       · exact Or.inr h
     · rintro (h|h)
       · have eq:2*x.val.1-1=1:=by linarith
         exact ⟨Or.inl (by rw [eq];norm_num),fun e=>by linarith [e.1]⟩
       · exact ⟨Or.inr h,fun e=>by linarith [e.2]⟩
 let k:=Fintype.card J
 let e:Fin k≃J:=(Fintype.equivFin J).symm
 refine ⟨H,hi,rg,outer,k,fun i=>S (e i),fun i=>D (e i),?_,fun i=>sc (e i),fun i=>hon (e i)⟩
 change K=⋃i,S (e i)
 rw [cover]
 ext x;constructor
 · intro h
   obtain ⟨i,im⟩:=mem_iUnion.mp h
   obtain ⟨j,rfl⟩:=e.surjective i
   exact mem_iUnion.mpr ⟨j,im⟩
 · intro h
   obtain ⟨i,im⟩:=mem_iUnion.mp h
   exact mem_iUnion.mpr ⟨e i,im⟩
end
end GenuineControlledDiskTaming

end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Two arbitrary genuine faithful marked finite-affine closed disk
charts paste along a complete straight common boundary chord. Their
original path parameterizations may be wholly different, and the
chord need not be a preassigned side of either original square.
The actual geometric union must have its expected outer frontier.
The exact seam is installed on both original source coordinates
before the finite affine whole-square gluing. -/
theorem every_two_genuine_marked_finite_affine_planar_disk_charts_with_whole_straight_common_boundary_chord_and_correct_outer_frontier_admit_one_exact_faithful_finite_affine_chart_of_their_entire_union_in_any_finite_dimensional_real_target
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 (U V:Set E)(uc:IsClosed U)(vc:IsClosed V)(b d:E)(bd:b≠d) :
 let K:=closedBall (0:RawCoordinatePair) 1
 ∀(F G:C(K,E)),Function.Injective F→Function.Injective G→
 range F=U→ range G=V→
 (∀x:K,F x∈frontier U↔‖x.val‖=1)→(∀x:K,G x∈frontier V↔‖x.val‖=1)→
 U∩V=segment ℝ b d→ segment ℝ b d⊆frontier U→ segment ℝ b d⊆frontier V→
 frontier (U∪V)=(frontier U∪frontier V)\openSegment ℝ b d→
 ∀(n m:ℕ)(Q:Fin n→Set RawCoordinatePair)(R:Fin m→Set RawCoordinatePair)
 (A:Fin n→RawCoordinatePair→ᵃ[ℝ]E)(B:Fin m→RawCoordinatePair→ᵃ[ℝ]E),
 K=⋃i,Q i→K=⋃j,R j→(∀i,IsClosed (Q i)∧Convex ℝ (Q i))→
 (∀j,IsClosed (R j)∧Convex ℝ (R j))→
 (∀i,∀x:K,x.val∈Q i→F x=A i x.val)→(∀j,∀x:K,x.val∈R j→G x=B j x.val)→
 ∃H:C(K,E),Function.Injective H∧range H=U∪V∧
  (∀x:K,H x∈frontier (U∪V)↔‖x.val‖=1)∧
  ∃k:ℕ,∃S:Fin k→Set RawCoordinatePair,∃B':Fin k→RawCoordinatePair→ᵃ[ℝ]E,
    K=⋃i,S i∧(∀i,IsClosed (S i)∧Convex ℝ (S i))∧
    ∀i,∀x:K,x.val∈S i→H x=B' i x.val:=by
 classical
 dsimp only
 let K:=closedBall (0:RawCoordinatePair) 1
 intro F G fi gi fr gr ff gf joint ur vr boundary n m Q R A B fq grq qc rc fon gon
 obtain ⟨P,pi,pr,pframe,east,j,C0,D0,pcov,pc,pon⟩:=
   every_faithful_marked_finite_affine_square_disk_chart_with_one_actual_boundary_segment_has_one_exact_reparametrized_finite_affine_disk_chart_with_that_whole_segment_as_its_linearly_parametrized_east_side
     U b d bd ur F fi fr ff n Q A fq qc fon
 obtain ⟨W,wi,wr,wframe,eastW,h,C1,D1,wcov,wc,won⟩:=
   every_faithful_marked_finite_affine_square_disk_chart_with_one_actual_boundary_segment_has_one_exact_reparametrized_finite_affine_disk_chart_with_that_whole_segment_as_its_linearly_parametrized_east_side
     V b d bd vr G gi gr gf m R B grq rc gon
 obtain ⟨L,li,lr,lframe,reflect,C2,D2,lcov,lc,lon⟩:=
   every_faithful_marked_finite_affine_centered_square_chart_admits_independent_signed_raw_coordinate_reflections_with_exact_transported_affine_cover
     true false V W wi wr wframe h C1 D1 wcov wc won
 have west(x:K)(xe:x.val.1= -1):L x=AffineMap.lineMap (k:=ℝ) b d ((x.val.2+1)/2):=by
   let y:K:=⟨(-x.val.1,x.val.2),mem_closedBall_zero_iff.mpr (by
     rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg]
     have norm:=mem_closedBall_zero_iff.mp x.property
     rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at norm;exact norm)⟩
   have ye:y.val.1=1:=by change -x.val.1=1;linarith
   exact (reflect x y rfl).trans (eastW y ye)
 exact two_genuine_finite_affine_closed_square_disk_charts_with_one_exact_linear_common_chord_glue_to_one_entire_finite_affine_closed_square_disk_chart_in_any_finite_dimensional_real_target
   U V uc vc b d bd P L pi li pr lr pframe lframe east west joint ur vr boundary j h C0 C2 D0 D2 pcov lcov pc lc pon lon
end
end GenuineControlledDiskTaming

end


end

section
open OMA.S_mo_395834 Set Metric Topology 
namespace GenuineControlledDiskTaming
open ActualFoldingGrid
noncomputable section

/-- The actual raw max-norm model disk and the genuine physical Euclidean unit disk
have a homeomorphism inducing the original full frontier equation. This supplies
the precise intrinsic topological compatibility needed for the real polygon
child overlap proof; it adds no PL assumption on the source circle. -/
theorem physical_round_model_disk_has_one_exact_frontier_marked_homeomorphism_to_the_raw_centered_square :
 let K:=closedBall (0:RawCoordinatePair) 1
 ∃S:↥(closedBall (0:Plane) 1) ≃ₜ K,
    ∀x, ‖(S x).val‖=1 ↔ x.val∈sphere (0:Plane) 1 := by
 classical
 dsimp only
 let K:=closedBall (0:RawCoordinatePair) 1
 let C:=stockSquareCoordinates
 let U:Set Plane:=C ⁻¹'K
 have cp:IsCompact U:=C.isCompact_preimage.mpr (isCompact_closedBall _ _)
 have cv:Convex ℝ U:=(convex_closedBall (0:RawCoordinatePair) 1).linear_preimage originalStockPairLinearEquiv.toLinearMap
 have nonempty:(interior U).Nonempty:=by
   have eq:interior U=C ⁻¹' interior K:=by
     change interior (C ⁻¹'K)=C ⁻¹' interior K
     exact (C.preimage_interior K).symm
   rw [eq]
   refine ⟨C.symm 0,?_⟩
   change C (C.symm 0)∈interior K
   rw [C.apply_symm_apply]
   exact mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)
 obtain ⟨H,_,closed,rim⟩:=exists_homeomorph_image_interior_closure_frontier_eq_unitBall cv nonempty cp.isBounded
 rw [cp.isClosed.closure_eq] at closed
 have inv(x:Plane)(A:Set Plane):x∈(H '' A) ↔ H.symm x∈A:=by
   constructor
   · rintro ⟨y,hy,rfl⟩;simpa only [H.symm_apply_apply] using hy
   · intro hy;exact ⟨H.symm x,hy,H.apply_symm_apply x⟩
 let E:=H.symm.subtype (p:=fun x=>x∈closedBall (0:Plane) 1) (q:=fun x=>x∈U)
   (fun x=>by rw [←closed];exact inv x U)
 have Erim(x:↥(closedBall (0:Plane) 1)):(E x).val∈frontier U↔x.val∈sphere (0:Plane) 1:=by
   change H.symm x.val∈frontier U↔_
   rw [←rim];exact (inv x.val (frontier U)).symm
 let J:U≃ₜK:=C.subtype (p:=fun x=>x∈U) (q:=fun x=>x∈K) (fun _=>Iff.rfl)
 refine ⟨E.trans J,?_⟩
 intro x
 change ‖C (E x).val‖=1↔_
 have rel:frontier U=C ⁻¹'frontier K:=by
   change frontier (C ⁻¹'K)=C ⁻¹'frontier K
   exact (C.preimage_frontier K).symm
 rw [←Erim x,rel]
 change ‖C (E x).val‖=1↔C (E x).val∈frontier K
 rw [show K=closedBall (0:RawCoordinatePair) 1 from rfl,frontier_closedBall (0:RawCoordinatePair) one_ne_zero,mem_sphere_zero_iff_norm]

/-- Every faithful marked square disk chart on genuine physical stock
determines an intrinsic genuine marked round-disk homeomorphism, with all
actual planar frontier labels retained. -/
theorem every_faithful_marked_raw_square_disk_chart_determines_an_intrinsic_marked_round_disk_homeomorphism
 (K:Set Plane)(F:C(closedBall (0:RawCoordinatePair) 1,Plane))(fi:Function.Injective F)(rf:range F=K)
 (mark:∀x:(closedBall (0:RawCoordinatePair) 1),F x∈frontier K↔‖x.val‖=1):
 ∃H:↥(closedBall (0:Plane) 1)≃ₜ K,
   ∀x,(H x).val∈frontier K↔x.val∈sphere (0:Plane) 1:=by
 classical
 let U:=closedBall (0:RawCoordinatePair) 1
 let f:U→K:=fun x=>⟨F x,rf.le (mem_range_self x)⟩
 have fc:Continuous f:=F.continuous.subtype_mk _
 have bi:Function.Bijective f:=by
   constructor
   · intro x y e;exact fi (congrArg (fun z:K=>z.val) e)
   · intro x
     obtain ⟨y,e⟩:=rf.symm.le x.property
     exact ⟨y,Subtype.ext e⟩
 let e:U≃K:=Equiv.ofBijective f bi
 letI:CompactSpace U:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
 let J:U≃ₜK:=Continuous.homeoOfEquivCompactToT2 (f:=e) fc
 obtain ⟨S,sm⟩:=physical_round_model_disk_has_one_exact_frontier_marked_homeomorphism_to_the_raw_centered_square
 refine ⟨S.trans J,?_⟩
 intro x
 change F (S x)∈frontier K↔_
 exact (mark (S x)).trans (sm x)
end
end GenuineControlledDiskTaming

end


end

/- Source component Dec30ActualFullSimplePolygonFiniteAffineMarkedDiskJoinedV1; verified SHA256 79061c65c077943056376cd55662320f9808e0995f6463c5768c9434fbb3ef51. -/
section
section
open OMA.S_mo_395834 Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A genuinely marked finite-affine filling of a complete planar
polygon rim. The entire original raw source square has one finite
closed convex affine cover, not merely a topological disk chart. -/
def stockHasAnExactFiniteAffineMarkedDisk (R:Set Plane):Prop:=
 let K0:=closedBall (0:RawCoordinatePair) 1
 ∃K:Set Plane,∃F:C(K0,Plane),Function.Injective F∧range F=K∧frontier K=R∧
  (∀x:K0,F x∈frontier K↔‖x.val‖=1)∧
  ∃n:ℕ,∃Q:Fin n→Set RawCoordinatePair,∃A:Fin n→RawCoordinatePair→ᵃ[ℝ]Plane,
    K0=⋃i,Q i∧(∀i,IsClosed (Q i)∧Convex ℝ (Q i))∧
    ∀i,∀x:K0,x.val∈Q i→F x=A i x.val

/-- An entire finite-affine ambient homeomorphism of the physical
plane transports a genuine finite-affine marked disk filling exactly,
including its full outer frontier and all original material labels.
No extra relation between the two independent affine atlases is
needed: their actual common refinement supplies the new drawing. -/
theorem every_exact_finite_affine_marked_stock_disk_is_transportable_by_any_whole_ambient_finite_affine_plane_homeomorphism
 {R S:Set Plane}(H:Plane≃ₜPlane)(image:H '' R=S)
 (m:ℕ)(P:Fin m→Set Plane)(B:Fin m→Plane→ᵃ[ℝ]Plane)
 (cover:(univ:Set Plane)=⋃j,P j)(pc:∀j,IsClosed (P j)∧Convex ℝ (P j))
 (on:∀j,∀y∈P j,H y=B j y)
 (prior:stockHasAnExactFiniteAffineMarkedDisk R):
 stockHasAnExactFiniteAffineMarkedDisk S:=by
 classical
 let K0:=closedBall (0:RawCoordinatePair) 1
 obtain ⟨K,F,fi,rf,rim,marked,n,Q,A,cov,qc,law⟩:=prior
 let W:C(K0,Plane):=⟨fun x=>H (F x),H.continuous.comp F.continuous⟩
 let L:=H '' K
 have wi:Function.Injective W:=H.injective.comp fi
 have wr:range W=L:=by
   ext y;constructor
   · rintro ⟨x,rfl⟩
     exact ⟨F x,rf.le (mem_range_self x),rfl⟩
   · rintro ⟨z,zm,rfl⟩
     obtain ⟨x,rfl⟩:=rf.symm.le zm
     exact ⟨x,rfl⟩
 have rfro:frontier L=S:=by
   change frontier (H '' K)=S
   rw [←H.image_frontier,rim,image]
 have exactMark(x:K0):W x∈frontier L↔‖x.val‖=1:=by
   change H (F x)∈frontier (H '' K)↔_
   rw [←H.image_frontier]
   have iff:H (F x)∈H '' frontier K↔F x∈frontier K:=by
     constructor
     · rintro ⟨y,ym,e⟩;exact H.injective e ▸ ym
     · intro h;exact ⟨F x,h,rfl⟩
   exact iff.trans (marked x)
 let I:=Fin n×Fin m
 let U(i:I):Set RawCoordinatePair:=Q i.1∩(A i.1) ⁻¹' P i.2
 let C0(i:I):RawCoordinatePair→ᵃ[ℝ]Plane:=(B i.2).comp (A i.1)
 have cov0:K0=⋃i,Q i:=cov
 have Ucov:K0=⋃i,U i:=by
   ext z;constructor
   · intro zm
     let x:K0:=⟨z,zm⟩
     obtain ⟨i,im⟩:=mem_iUnion.mp (cov0.le zm)
     have fm:F x∈⋃j,P j:=cover.le (mem_univ _)
     obtain ⟨j,jm⟩:=mem_iUnion.mp fm
     have e:F x=A i z:=law i x im
     have jm':A i z∈P j:=e ▸ jm
     exact mem_iUnion.mpr ⟨(i,j),⟨im,jm'⟩⟩
   · intro h
     obtain ⟨i,im⟩:=mem_iUnion.mp h
     exact cov0.symm.le (mem_iUnion.mpr ⟨i.1,im.1⟩)
 have uc(i:I):IsClosed (U i)∧Convex ℝ (U i):=
   ⟨(qc i.1).1.inter ((pc i.2).1.preimage (A i.1).continuous_of_finiteDimensional),
    (qc i.1).2.inter ((pc i.2).2.affine_preimage (A i.1))⟩
 have uw(i:I)(x:K0)(xm:x.val∈U i):W x=C0 i x.val:=by
   change H (F x)=B i.2 (A i.1 x.val)
   rw [law i.1 x xm.1]
   exact on i.2 (A i.1 x.val) xm.2
 let k:=Fintype.card I
 let e:Fin k≃I:=(Fintype.equivFin I).symm
 refine ⟨L,W,wi,wr,rfro,exactMark,k,fun i=>U (e i),fun i=>C0 (e i),?_,fun i=>uc (e i),fun i=>uw (e i)⟩
 change K0=⋃i:Fin k,U (e i)
 rw [Ucov]
 ext z;constructor
 · intro h
   obtain ⟨i,im⟩:=mem_iUnion.mp h
   obtain ⟨j,rfl⟩:=e.surjective i
   exact mem_iUnion.mpr ⟨j,im⟩
 · intro h
   obtain ⟨j,jm⟩:=mem_iUnion.mp h
   exact mem_iUnion.mpr ⟨e j,jm⟩
end
end GenuineControlledDiskTaming

end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Topology 
open GenuineControlledDiskTaming
noncomputable section
theorem every_true_three_edge_simple_stock_drawing_has_noncollinear_actual_vertices
    (x:ℕ→Plane)(clean:simpleChartDrawing 3 x):¬Collinear ℝ ({x 0,x 1,x 2}:Set Plane):=by
  obtain ⟨_,close,unique,_,adj,join⟩:=clean
  have n01:x 0≠x 1:=unique 0 1 (by decide) (by decide)
  have n12:x 1≠x 2:=unique 1 2 (by decide) (by decide)
  intro col
  rcases col.wbtw_or_wbtw_or_wbtw with mid|mid|mid
  · have in20:x 1∈segment ℝ (x 2) (x 0):=mid.symm.mem_segment
    have in23:x 1∈segment ℝ (x (3-1)) (x 3):=by change x 1∈segment ℝ (x 2) (x 3);rwa [←close]
    exact n01 (close.trans (join _ in23 (right_mem_segment ℝ (x 0) (x 1))).symm)
  · have in01:x 2∈segment ℝ (x 0) (x 1):=mid.symm.mem_segment
    exact n12 (adj 0 (by decide) _ in01 (right_mem_segment ℝ (x 1) (x 2))).symm
  · have in12:x 0∈segment ℝ (x 1) (x 2):=mid.symm.mem_segment
    exact n01 (adj 0 (by decide) _ (left_mem_segment ℝ (x 0) (x 1)) in12)

theorem the_literal_straight_stock_chord_is_exactly_its_two_closed_midpoint_spokes (p q:Plane):
    segment ℝ p q=segment ℝ (midpoint ℝ p q) p∪segment ℝ (midpoint ℝ p q) q:=by
  let a:=midpoint ℝ p q
  have am:a=(1/2:ℝ) • (p+q):=by simp [a,midpoint_eq_smul_add,invOf_eq_inv]
  have present:a∈segment ℝ p q:=midpoint_mem_segment p q
  apply Subset.antisymm
  · intro x hx;rw [segment_eq_image' ℝ p q] at hx
    obtain ⟨t,tm,eq⟩:=hx
    by_cases small:t≤1/2
    · left;rw [segment_eq_image'];refine ⟨1-2*t,⟨by linarith,by linarith [tm.1]⟩,?_⟩
      change a+(1-2*t) • (p-a)=x
      rw [←eq];change a+(1-2*t) • (p-a)=p+t • (q-p);rw [am];module
    · right;rw [segment_eq_image'];refine ⟨2*t-1,⟨by linarith,by linarith [tm.2]⟩,?_⟩
      change a+(2*t-1) • (q-a)=x
      rw [←eq];change a+(2*t-1) • (q-a)=p+t • (q-p);rw [am];module
  · exact union_subset ((convex_segment (𝕜:=ℝ) p q).segment_subset present (left_mem_segment ℝ p q)) ((convex_segment (𝕜:=ℝ) p q).segment_subset present (right_mem_segment ℝ p q))

theorem every_vertex_empty_triangle_of_the_literal_registered_simple_stock_polygon_has_a_valid_full_ear_certificate
    {n:ℕ}(x:ℕ→Plane)(N:4≤n)(clean:simpleChartDrawing n x)(A:AffineBasis (Fin 3) ℝ Plane)
    (a0:A 0=x 0)(a1:A 1=x 1)(a2:A 2=x 2)
    (empty:∀k:ℕ,3≤k → k<n → x k∉convexHull ℝ (range A)):
    ∀k:ℕ,2≤k → k<n → Disjoint (stockEarTriangle (x 0) (x 2) (x 1)) (segment ℝ (x k) (x (k+1))) ∨
      stockOutsideEdgeTouchesOnlyTheMarkedEarEnd (x 0) (x 2) (x 1) (x k) (x (k+1)) ∨
      stockOutsideEdgeTouchesOnlyTheMarkedEarEnd (x 2) (x 0) (x 1) (x k) (x (k+1)):=by
  intro k start last
  have asSet:range A=({x 0,x 2,x 1}:Set Plane):=by
    ext z;constructor
    · rintro ⟨i,rfl⟩;fin_cases i <;> simp [a0,a1,a2]
    · rintro (eq|eq|eq)
      · exact ⟨0,a0.trans eq.symm⟩
      · exact ⟨2,a2.trans eq.symm⟩
      · exact ⟨1,a1.trans eq.symm⟩
  have D:stockEarTriangle (x 0) (x 2) (x 1)=convexHull ℝ (range A):=by rw [asSet];rfl
  have D':stockEarTriangle (x 2) (x 0) (x 1)=convexHull ℝ (range A):=by rw [←D];unfold stockEarTriangle;congr 1;ext;simp [or_left_comm]
  obtain ⟨l,r,notboth⟩:=real_remaining_edges_of_any_registered_simple_rim_admit_only_their_adjacent_corners_as_contacts x N clean k start last
  obtain ⟨lown,rown⟩:=if_a_real_remaining_edge_of_a_registered_simple_stock_polygon_meets_its_ear_base_marks_they_are_actual_endpoints x N clean k start last
  have endok(k':ℕ)(start':2≤k')(last':k'≤n)(ins:x k'∈convexHull ℝ (range A)):x k'=A 0 ∨ x k'=A 2:=by
    by_cases h:k'=2
    · exact Or.inr (h ▸ a2.symm)
    by_cases h2:k'=n
    · exact Or.inl (h2 ▸ clean.2.1.symm.trans a0.symm)
    exact False.elim (empty k' (by omega) (by omega) ins)
  have noExtra:=one_finite_vertex_test_for_a_real_simple_stock_ear_implies_separation_of_its_whole_closed_triangle A (u:=x k) (v:=x (k+1))
    (fun y e ins=>by rcases e with rfl|rfl;exact endok k start last.le ins;exact endok (k+1) (by omega) (by omega) ins)
    (by intro z on ed;rw [a0,a1,a2] at ed;rw [a0,a2];rcases ed with le|ri;exact Or.inl (l z on le).1;exact Or.inr (r z on ri).1)
    (by simpa only [a0,a2] using notboth)
  rw [a0,a2] at noExtra
  by_cases p:x 0∈segment ℝ (x k) (x (k+1))
  · have c:=lown p
    refine Or.inr (Or.inl ⟨x k,c.2,Or.inr ⟨c.1,rfl⟩,?_⟩)
    intro z on dz
    rw [D] at dz
    have old:z∈segment ℝ (x k) (x (k+1)):=by rwa [c.1,segment_symm]
    rcases noExtra z old dz with ok|eq
    · exact ok
    · exact False.elim (notboth ⟨p,eq ▸ old⟩)
  by_cases q:x 2∈segment ℝ (x k) (x (k+1))
  · have c:=rown q
    refine Or.inr (Or.inr ⟨x (k+1),c.2,Or.inl ⟨c.1,rfl⟩,?_⟩)
    intro z on dz;rw [D'] at dz
    have old:z∈segment ℝ (x k) (x (k+1)):=by rwa [c.1]
    rcases noExtra z old dz with eq|ok
    · exact False.elim (p (eq ▸ old))
    · exact ok
  · left;apply disjoint_left.mpr;intro z mem on;rw [D] at mem
    rcases noExtra z on mem with eq|eq;exact p (eq ▸ on);exact q (eq ▸ on)


/-- Actual three-edge noncrossing polygon charts have a faithful marked
finite-affine filling; no prescribed noncollinearity or orientation input. -/
theorem every_true_three_edge_simple_stock_rim_has_a_faithful_marked_finite_affine_disk_filling
 (x:ℕ→Plane)(clean:simpleChartDrawing 3 x):
 stockHasAnExactFiniteAffineMarkedDisk (stockPolygonTrace 3 x):=by
 let v:Fin 3→Plane:=![x 0,x 1,x 2]
 have ai:AffineIndependent ℝ v:=affineIndependent_iff_not_collinear_set.mpr
   (every_true_three_edge_simple_stock_drawing_has_noncollinear_actual_vertices x clean)
 have top:affineSpan ℝ (range v)=⊤:=ai.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [OMA.S_mo_395834.Plane,finrank_euclideanSpace_fin])
 let A:AffineBasis (Fin 3) ℝ Plane:=⟨v,ai,top⟩
 let K:=convexHull ℝ (range A)
 have trace:stockPolygonTrace 3 x=(segment ℝ (A 0) (A 1)∪segment ℝ (A 1) (A 2))∪segment ℝ (A 0) (A 2):=by
   change _=(segment ℝ (x 0) (x 1)∪segment ℝ (x 1) (x 2))∪segment ℝ (x 0) (x 2)
   ext z;constructor
   · rintro ⟨i,hi,mem⟩;interval_cases i
     · exact Or.inl (Or.inl mem)
     · exact Or.inl (Or.inr mem)
     · right;rw [segment_symm,clean.2.1];exact mem
   · rintro ((h|h)|h)
     · exact ⟨0,by decide,h⟩
     · exact ⟨1,by decide,h⟩
     · refine ⟨2,by decide,?_⟩;change z∈segment ℝ (x 2) (x 3);rw [←clean.2.1,segment_symm];exact h
 have front:frontier K=stockPolygonTrace 3 x:=
   (every_real_affine_basis_triangle_has_actual_frontier_exactly_the_union_of_its_three_closed_named_edges A).trans trace.symm
 obtain ⟨F,fi,rf,mark,n,Q,B,cov,qc,on⟩:=every_real_affine_basis_triangle_has_one_exact_marked_finite_affine_centered_square_disk_chart A
 refine ⟨K,F,fi,rf,front,?_,n,Q,B,cov,qc,on⟩
 intro z
 exact (mark z).trans (by rw [frontier_closedBall _ one_ne_zero,mem_sphere_zero_iff_norm])

end
end ActualFoldingGrid

end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Topology 
open GenuineControlledDiskTaming
noncomputable section

/-- All true closed edges of a strictly empty actual ear can be
inserted by a global finite-affine ambient homeomorphism fixing every
remaining edge. This preserves the complete marked finite-affine disk
filling of the shorter material rim, not merely its topological type. -/
theorem attaching_the_two_true_ear_edges_to_a_bounded_filled_stock_child_preserves_its_exact_marked_finite_affine_disk
 {J:Type*}[Finite J](p q b:Plane)(np:p∉segment ℝ q b)(nq:q∉segment ℝ p b)(u v:J→Plane)
 (edges:∀j,Disjoint (stockEarTriangle p q b) (segment ℝ (u j) (v j)) ∨
   stockOutsideEdgeTouchesOnlyTheMarkedEarEnd p q b (u j) (v j) ∨
   stockOutsideEdgeTouchesOnlyTheMarkedEarEnd q p b (u j) (v j))
 (prior:stockHasAnExactFiniteAffineMarkedDisk ((⋃j,segment ℝ (u j) (v j))∪segment ℝ p q)):
 stockHasAnExactFiniteAffineMarkedDisk ((⋃j,segment ℝ (u j) (v j))∪segment ℝ b p∪segment ℝ b q):=by
 let Rest:=⋃j,segment ℝ (u j) (v j)
 let a:=midpoint ℝ p q
 obtain ⟨H,_,fix,spP,spQ,n,Q,A,cov,qc,on⟩:=
   every_genuine_empty_planar_polygon_ear_has_one_global_finite_affine_ambient_spoke_move_fixing_the_entire_remaining_original_edge_book
     p q b np nq u v edges
 have old:H '' Rest=Rest:=by
   ext z;constructor
   · rintro ⟨x,xm,rfl⟩
     rw [fix x xm];exact xm
   · intro zm
     exact ⟨z,zm,fix z zm⟩
 have edgeP:H '' segment ℝ a p=segment ℝ b p:=by
   rw [segment_eq_image_lineMap,segment_eq_image_lineMap]
   ext z;constructor
   · rintro ⟨_,⟨t,tm,rfl⟩,rfl⟩
     exact ⟨t,tm,(spP t tm).symm⟩
   · rintro ⟨t,tm,rfl⟩
     exact ⟨AffineMap.lineMap (k:=ℝ) a p t,⟨t,tm,rfl⟩,spP t tm⟩
 have edgeQ:H '' segment ℝ a q=segment ℝ b q:=by
   rw [segment_eq_image_lineMap,segment_eq_image_lineMap]
   ext z;constructor
   · rintro ⟨_,⟨t,tm,rfl⟩,rfl⟩
     exact ⟨t,tm,(spQ t tm).symm⟩
   · rintro ⟨t,tm,rfl⟩
     exact ⟨AffineMap.lineMap (k:=ℝ) a q t,⟨t,tm,rfl⟩,spQ t tm⟩
 have images:H '' (Rest∪segment ℝ p q)=Rest∪segment ℝ b p∪segment ℝ b q:=by
   rw [the_literal_straight_stock_chord_is_exactly_its_two_closed_midpoint_spokes,image_union,image_union,old,edgeP,edgeQ,union_assoc]
 exact every_exact_finite_affine_marked_stock_disk_is_transportable_by_any_whole_ambient_finite_affine_plane_homeomorphism
    H images n Q A cov qc on prior

theorem an_empty_triangle_of_the_literal_stock_polygon_lifts_every_exact_marked_finite_affine_disk_filling_of_its_true_shorter_child
    {n:ℕ}(x:ℕ→Plane)(N:4≤n)(clean:simpleChartDrawing n x)(A:AffineBasis (Fin 3) ℝ Plane)
    (a0:A 0=x 0)(a1:A 1=x 1)(a2:A 2=x 2)
    (empty:∀k:ℕ,3≤k → k<n → x k∉convexHull ℝ (range A))
    (prior:stockHasAnExactFiniteAffineMarkedDisk (stockPolygonTrace (n-1) (deleteFirstStockEarTip x))):
    stockHasAnExactFiniteAffineMarkedDisk (stockPolygonTrace n x):=by
  let u:Fin (n-2)→Plane:=fun j=>x (j.val+2)
  let v:Fin (n-2)→Plane:=fun j=>x (j.val+2+1)
  let E:=⋃j,segment ℝ (u j) (v j)
  have tail(z:Plane):z∈E ↔ ∃k:ℕ,2≤k ∧ k<n ∧ z∈segment ℝ (x k) (x (k+1)):=by
    simp only [E,mem_iUnion];constructor
    · rintro ⟨j,on⟩;exact ⟨j.val+2,by omega,by omega,on⟩
    · rintro ⟨k,ks,kn,on⟩
      refine ⟨⟨k-2,by omega⟩,?_⟩
      dsimp [u,v];rwa [show k-2+2=k by omega]
  have smaller:stockPolygonTrace (n-1) (deleteFirstStockEarTip x)=E∪segment ℝ (x 0) (x 2):=by
    ext z;constructor
    · rintro ⟨k,kn,on⟩
      by_cases h:k=0
      · subst k;exact Or.inr on
      · left;apply (tail z).mpr;exact ⟨k+1,by omega,by omega,by simpa [deleteFirstStockEarTip,h] using on⟩
    · rintro (rest|chord)
      · obtain ⟨k,ks,kn,on⟩:=(tail z).mp rest
        refine ⟨k-1,by omega,?_⟩
        simpa [deleteFirstStockEarTip,show k-1≠0 by omega,show k-1+1=k by omega,show k≠0 by omega] using on
      · exact ⟨0,by omega,chord⟩
  have bigger:stockPolygonTrace n x=E∪segment ℝ (x 1) (x 0)∪segment ℝ (x 1) (x 2):=by
    rw [segment_symm ℝ (x 1) (x 0)]
    ext z;constructor
    · rintro ⟨k,kn,on⟩
      rcases k with _|k
      · exact Or.inl (Or.inr on)
      rcases k with _|k
      · exact Or.inr on
      exact Or.inl (Or.inl ((tail z).mpr ⟨k+2,by omega,kn,on⟩))
    · rintro ((rest|edge)|edge)
      · obtain ⟨k,_,kn,on⟩:=(tail z).mp rest;exact ⟨k,kn,on⟩
      · exact ⟨0,by omega,edge⟩
      · exact ⟨1,by omega,edge⟩
  have opposite(i j k:Fin 3)(ij:i≠j)(ik:i≠k):A i∉segment ℝ (A j) (A k):=by
    intro on
    have cv:Convex ℝ ((A.coord i) ⁻¹' ({0}:Set ℝ)):=(convex_singleton (𝕜:=ℝ) (0:ℝ)).affine_preimage _
    have h:A.coord i (A i)=0:=cv.segment_subset (A.coord_apply_ne ij) (A.coord_apply_ne ik) on
    rw [A.coord_apply_eq] at h;norm_num at h
  have np:x 0∉segment ℝ (x 2) (x 1):=by rw [←a0,←a1,←a2];exact opposite 0 2 1 (by decide) (by decide)
  have nq:x 2∉segment ℝ (x 0) (x 1):=by rw [←a0,←a1,←a2];exact opposite 2 0 1 (by decide) (by decide)
  rw [bigger]
  apply attaching_the_two_true_ear_edges_to_a_bounded_filled_stock_child_preserves_its_exact_marked_finite_affine_disk (x 0) (x 2) (x 1) np nq u v
  · intro j;exact every_vertex_empty_triangle_of_the_literal_registered_simple_stock_polygon_has_a_valid_full_ear_certificate x N clean A a0 a1 a2 empty (j.val+2) (by omega) (by omega)
  · rwa [smaller] at prior


end
end ActualFoldingGrid

end

section
open OMA.S_mo_395834 Set Metric Topology 
namespace ActualFoldingGrid
open GenuineControlledDiskTaming
noncomputable section

/-- Two independently constructed finite-affine fillings of the exact
two smaller child polygon rims meet at their entire true visible chord,
and the exact outer frontier is the original stock. Their original
square charts are then glued with the genuine reparametrized affine
seam theorem, requiring no exterior ambient Schoenflies extension. -/
theorem every_actual_visible_stock_diagonal_pastes_two_independent_exact_marked_finite_affine_child_disks
 {n:ℕ}(x:ℕ→Plane)(cx:simpleChartDrawing n x){k:ℕ}(k2:2≤k)(far:k+2≤n)
 (F G:Plane→L[ℝ]ℝ)(v:Plane)(unit:F v=1)(maxi:∀i:ℕ,i<n→F (x i)≤F (x 0))
 (deep:F (x k)<F (x 0))(flat:G (x k)=G (x 0))
 (right:G (x 0)<G (x 1))(left:G (x (n-1))<G (x 0))
 (vis:Disjoint (openSegment ℝ (x 0) (x k)) (stockPolygonTrace n x))
 (h1:stockHasAnExactFiniteAffineMarkedDisk (stockPolygonTrace (k+1) (stockCloseActualPrefix x k)))
 (h2:stockHasAnExactFiniteAffineMarkedDisk (stockPolygonTrace (n-k+1) (stockCloseActualPrefix (fun i=>x (n-i)) (n-k)))):
 stockHasAnExactFiniteAffineMarkedDisk (stockPolygonTrace n x):=by
 classical
 obtain ⟨K,P,pi,pr,kr,pk,m,Q,A,qcov,qc,qon⟩:=h1
 obtain ⟨L,W,wi,wr,lr,wl,h,S,B,scov,sc,son⟩:=h2
 obtain ⟨H,hk⟩:=every_faithful_marked_raw_square_disk_chart_determines_an_intrinsic_marked_round_disk_homeomorphism K P pi pr pk
 obtain ⟨J,hl⟩:=every_faithful_marked_raw_square_disk_chart_determines_an_intrinsic_marked_round_disk_homeomorphism L W wi wr wl
 have kc:IsClosed K:=(an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ H hk).1.isClosed
 have lc:IsClosed L:=(an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ J hl).1.isClosed
 have meet:=every_two_independent_disk_fillings_of_the_true_opposite_children_of_a_marked_stock_diagonal_meet_in_its_whole_chord_only x cx k2 far F G v unit maxi deep flat right left vis K L H J hk hl kr lr
 obtain ⟨rim,inside⟩:=independently_filling_both_actual_children_recovers_the_exact_entire_parent_polygon_as_outer_frontier x cx k2 far F G v unit maxi deep flat right left vis K L H J hk hl kr lr
 obtain ⟨_,_,join,full⟩:=cutting_a_true_simple_stock_polygon_at_a_visible_nonadjacent_mark_yields_two_smaller_simple_rims_meeting_in_the_exact_diagonal x cx k2 far vis
 let D:=segment ℝ (x 0) (x k)
 have joint:frontier K∩frontier L=D:=by rw [kr,lr];exact join
 have ur:frontier K∪frontier L=stockPolygonTrace n x∪D:=by rw [kr,lr];exact full
 have kd:D⊆frontier K:=by rw [←joint];exact inter_subset_left
 have ld:D⊆frontier L:=by rw [←joint];exact inter_subset_right
 have kn:k<n:=by omega
 have bd:x 0≠x k:=cx.2.2.1 0 k (by omega) kn
 have boundary:frontier (K∪L)=(frontier K∪frontier L)\openSegment ℝ (x 0) (x k):=by
   rw [rim,ur]
   ext z;constructor
   · intro zm
     exact ⟨Or.inl zm,fun op=>disjoint_left.mp vis op zm⟩
   · rintro ⟨h,no⟩
     rcases h with zR|zD
     · exact zR
     by_cases e0:x 0=z
     · exact ⟨0,by omega,e0 ▸ left_mem_segment ℝ (x 0) (x 1)⟩
     by_cases e1:x k=z
     · exact ⟨k,kn,e1 ▸ left_mem_segment ℝ (x k) (x (k+1))⟩
     exact False.elim (no (mem_openSegment_of_ne_left_right e0 e1 zD))
 obtain ⟨T,ti,tr,marked,j,U,C,cov,uc,on⟩:=
   every_two_genuine_marked_finite_affine_planar_disk_charts_with_whole_straight_common_boundary_chord_and_correct_outer_frontier_admit_one_exact_faithful_finite_affine_chart_of_their_entire_union_in_any_finite_dimensional_real_target
     K L kc lc (x 0) (x k) bd P W pi wi pr wr pk wl meet kd ld boundary m h Q S A B qcov scov qc sc qon son
 exact ⟨K∪L,T,ti,tr,rim,marked,j,U,C,cov,uc,on⟩
end
end ActualFoldingGrid

end

section
open OMA.S_mo_395834 Set Metric Topology 
namespace ActualFoldingGrid
open GenuineControlledDiskTaming
noncomputable section

/-- Every actual finite simple planar polygon has a genuine faithful
marked finite-affine disk filling, without a prescribed triangulation
or convexity, even with arbitrarily many collinear named subdivisions.
The original full geometric edge trace, not just some isotopic contour,
is exactly the entire ambient frontier of the filled disk. -/
theorem every_genuine_finite_simple_stock_rim_has_a_faithful_marked_finite_affine_disk_filling
 (n:ℕ)(x:ℕ→Plane)(cx:simpleChartDrawing n x):
 stockHasAnExactFiniteAffineMarkedDisk (stockPolygonTrace n x):=by
 apply every_genuine_finite_simple_stock_rim_satisfies_every_trace_property_closed_under_actual_triangles_empty_ears_and_visible_diagonal_pasting stockHasAnExactFiniteAffineMarkedDisk ?_ ?_ ?_ n x cx
 · exact every_true_three_edge_simple_stock_rim_has_a_faithful_marked_finite_affine_disk_filling
 · intro n0 w size good A a0 a1 a2 empty prev
   exact an_empty_triangle_of_the_literal_stock_polygon_lifts_every_exact_marked_finite_affine_disk_filling_of_its_true_shorter_child w size good A a0 a1 a2 empty prev
 · intro n0 w good k lo hi F G v unit maxi deep flat right left vis h1 h2
   exact every_actual_visible_stock_diagonal_pastes_two_independent_exact_marked_finite_affine_child_disks w good lo hi F G v unit maxi deep flat right left vis h1 h2
end
end ActualFoldingGrid

end


end

/- Source component Dec30ActualCompactPolygonalBoundaryRegularFillingUniquenessJoinedV4; verified SHA256 9740c4d8c0666f19de04e5c36d9787f7bca849d534b10b3a4fc7535e3e5887b4. -/
section
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Two compact regular closed regions with the same boundary must coincide
when, off a finite-exception-type set with connected dense complement,
the common boundary locally has exactly two connected open sides whose
union is dense in the local neighborhood. This is purely a geometric
uniqueness criterion, requiring no global Jordan theorem. -/
theorem compact_regular_closed_fillings_with_common_locally_two_sided_boundary_and_connected_dense_exception_complement_are_equal
 {E:Type*}[TopologicalSpace E][T2Space E]
 (K L M:Set E)(kc:IsCompact K)(lc:IsCompact L)
 (regK:closure (interior K)=K)(regL:closure (interior L)=L)
 (same:frontier K=frontier L)
 (conn:IsPreconnected Mᶜ)(dense:Dense Mᶜ)
 (out:∃z,z∉M∧z∉K∪L)
 (localSides:∀z∈frontier K,z∉M→∃ W N P:Set E,IsOpen W∧z∈W∧
   IsPreconnected N∧IsPreconnected P∧N∪P=W\frontier K∧W⊆closure (N∪P)):
 K=L:=by
 classical
 let R:=frontier K
 have kc':IsClosed K:=kc.isClosed
 have lc':IsClosed L:=lc.isClosed
 have kr:R⊆K:=kc'.frontier_subset
 have lr:R⊆L:=same.le.trans lc'.frontier_subset
 let X: Set E:=(interior K∩Lᶜ)∪(interior L∩Kᶜ)
 have xo:IsOpen X:=(isOpen_interior.inter lc'.isOpen_compl).union (isOpen_interior.inter kc'.isOpen_compl)
 let Y:=closure X
 have yc:IsClosed Y:=isClosed_closure
 have xy:X⊆Y:=subset_closure
 have yl:Y⊆K∪L:=closure_minimal (union_subset (fun _ z=> Or.inl (interior_subset z.1)) (fun _ z=> Or.inr (interior_subset z.1))) (kc'.union lc')
 have classify {C A:Set E}(cc:IsPreconnected C)(ac:IsClosed A)(away:Disjoint C (frontier A)):
   C⊆interior A∨C⊆Aᶜ:=by
   apply IsPreconnected.subset_or_subset isOpen_interior ac.isOpen_compl (disjoint_left.mpr fun _ h n=> n (interior_subset h)) _ cc
   intro z zm
   by_cases e:z∈A
   · left
     by_contra no
     exact disjoint_left.mp away zm ⟨subset_closure e,no⟩
   · exact Or.inr e
 have off {A:Set E}(ac:IsClosed A){z:E}(no:z∉frontier A):z∈interior A∨z∈Aᶜ:=by
   by_cases e:z∈A
   · left
     by_contra notin
     exact no ⟨subset_closure e,notin⟩
   · exact Or.inr e
 have notR : Disjoint X R:=by
   apply disjoint_left.mpr
   intro z zm zr
   rcases zm with a|b
   · exact zr.2 a.1
   · have h:z∈frontier L:=same.le zr
     exact h.2 b.1
 have frontY:frontier Y⊆M:=by
   intro z zm
   by_contra no
   by_cases zr:z∈R
   · obtain ⟨W,N,P,wo,zw,nc,pc,bank,cover⟩:=localSides z zr no
     have na:Disjoint N R:=by
       apply disjoint_left.mpr
       intro x xn xr
       exact (bank.le (Or.inl xn)).2 xr
     have pa:Disjoint P R:=by
       apply disjoint_left.mpr
       intro x xp xr
       exact (bank.le (Or.inr xp)).2 xr
     have two(A:Set E)(ac:IsClosed A)(reg:closure (interior A)=A)(rim:frontier A=R):
       (N⊆interior A∧P⊆Aᶜ)∨(P⊆interior A∧N⊆Aᶜ):=by
       have n:=classify nc ac (by rw [rim];exact na)
       have p:=classify pc ac (by rw [rim];exact pa)
       rcases n with ni|noa <;> rcases p with pi|po
       · exfalso
         have wsub:W⊆A:=by
           intro y yw
           by_cases yR:y∈R
           · exact ac.frontier_subset (rim.symm.le yR)
           · rcases bank.symm.le ⟨yw,yR⟩ with hn|hp
             · exact interior_subset (ni hn)
             · exact interior_subset (pi hp)
         exact (rim.symm.le zr).2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (wo.mem_nhds zw) wsub))
       · exact Or.inl ⟨ni,po⟩
       · exact Or.inr ⟨pi,noa⟩
       · exfalso
         have dis:Disjoint W (interior A):=by
           apply disjoint_left.mpr
           intro y yw yi
           by_cases yR:y∈R
           · exact (rim.symm.le yR).2 yi
           · rcases bank.symm.le ⟨yw,yR⟩ with hn|hp
             · exact noa hn (interior_subset yi)
             · exact po hp (interior_subset yi)
         exact disjoint_left.mp (dis.closure_right wo) zw (reg.symm.le (ac.frontier_subset (rim.symm.le zr)))
     have Kside:=two K kc' regK rfl
     have Lside:=two L lc' regL same.symm
     have insideX(n1:N⊆interior K)(l1:N⊆Lᶜ)(p1:P⊆interior L)(k1:P⊆Kᶜ):N∪P⊆X:=union_subset (fun _ h=> Or.inl ⟨n1 h,l1 h⟩) (fun _ h=> Or.inr ⟨p1 h,k1 h⟩)
     have outsideX(n1:N⊆interior K)(l1:N⊆interior L)(p1:P⊆Kᶜ)(q1:P⊆Lᶜ):Disjoint W X:=by
       apply disjoint_left.mpr
       intro y yw yx
       by_cases yr:y∈R
       · exact disjoint_left.mp notR yx yr
       · rcases bank.symm.le ⟨yw,yr⟩ with yn|yp
         · rcases yx with a|b
           · exact a.2 (interior_subset (l1 yn))
           · exact b.2 (interior_subset (n1 yn))
         · rcases yx with a|b
           · exact p1 yp (interior_subset a.1)
           · exact q1 yp (interior_subset b.1)
     rcases Kside with ⟨kn,kp⟩|⟨kp,kn⟩ <;> rcases Lside with ⟨ln,lp⟩|⟨lp,ln⟩
     · exact disjoint_left.mp ((outsideX kn ln kp lp).closure_right wo) zw (yc.closure_eq.le zm.1)
     · have all:W⊆Y:=cover.trans (closure_mono (insideX kn ln lp kp))
       exact zm.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (wo.mem_nhds zw) all))
     · have all:W⊆Y:=cover.trans (closure_mono (union_subset (fun _ h=> Or.inr ⟨ln h,kn h⟩) (fun _ h=> Or.inl ⟨kp h,lp h⟩)))
       exact zm.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (wo.mem_nhds zw) all))
     · have dis:Disjoint W X:=by
         apply disjoint_left.mpr
         intro y yw yx
         by_cases yr:y∈R
         · exact disjoint_left.mp notR yx yr
         · rcases bank.symm.le ⟨yw,yr⟩ with yn|yp
           · rcases yx with a|b
             · exact kn yn (interior_subset a.1)
             · exact ln yn (interior_subset b.1)
           · rcases yx with a|b
             · exact a.2 (interior_subset (lp yp))
             · exact b.2 (interior_subset (kp yp))
       exact disjoint_left.mp (dis.closure_right wo) zw (yc.closure_eq.le zm.1)
   · have zl:z∉frontier L:=fun h=> zr (same.symm.le h)
     rcases off kc' zr with ki|ko <;> rcases off lc' zl with li|lo
     · have d:Disjoint (interior K∩interior L) X:=by
         apply disjoint_left.mpr
         rintro y ⟨hk,hl⟩ (a|b)
         · exact a.2 (interior_subset hl)
         · exact b.2 (interior_subset hk)
       exact disjoint_left.mp (d.closure_right (isOpen_interior.inter isOpen_interior)) ⟨ki,li⟩ (yc.closure_eq.le zm.1)
     · exact zm.2 (interior_maximal xy xo (Or.inl ⟨ki,lo⟩))
     · exact zm.2 (interior_maximal xy xo (Or.inr ⟨li,ko⟩))
     · have d:Disjoint (Kᶜ∩Lᶜ) X:=by
         apply disjoint_left.mpr
         rintro y ⟨hk,hl⟩ (a|b)
         · exact hk (interior_subset a.1)
         · exact hl (interior_subset b.1)
       exact disjoint_left.mp (d.closure_right (kc'.isOpen_compl.inter lc'.isOpen_compl)) ⟨ko,lo⟩ (yc.closure_eq.le zm.1)
 have away:Disjoint Mᶜ (frontier Y):=disjoint_left.mpr fun _ hm hy=> hm (frontY hy)
 have allout:Mᶜ⊆Yᶜ:=by
   rcases classify conn yc away with h|h
   · obtain ⟨z,zm,zo⟩:=out
     exact False.elim (zo (yl (interior_subset (h zm))))
   · exact h
 have empty:X=∅:=by
   by_contra no
   obtain ⟨z,zx⟩:=nonempty_iff_ne_empty.mpr no
   obtain ⟨p,pm,px⟩:=dense.inter_open_nonempty X xo ⟨z,zx⟩
   exact allout px (xy pm)
 apply Subset.antisymm
 · rw [←regK]
   apply closure_minimal _ lc'
   intro x xi
   by_contra xl
   have e:x∈X:=Or.inl ⟨xi,xl⟩
   rw [empty] at e;exact e
 · rw [←regL]
   apply closure_minimal _ kc'
   intro x xi
   by_contra xk
   have e:x∈X:=Or.inr ⟨xi,xk⟩
   rw [empty] at e;exact e
end
end GenuineControlledDiskTaming

end
section
open OMA.S_mo_395834 Set Metric Filter Topology
namespace GenuineControlledDiskTaming
open ActualFoldingGrid
noncomputable section

/-- Two distinct original physical points extend to a genuine affine basis
of the entire Euclidean material plane, by their explicit nonzero transverse
raw coordinate reading. -/
theorem every_two_distinct_real_physical_plane_marks_extend_to_an_affine_basis
 (b d:Plane)(bd:b≠d):∃A:AffineBasis (Fin 3) ℝ Plane,A 0=b∧A 1=d:=by
 let e:=originalStockPairLinearEquiv
 let u:=e d-e b
 let w:RawCoordinatePair:=(-u.2,u.1)
 let F:RawCoordinatePair→ₗ[ℝ]ℝ:=u.1 • LinearMap.snd ℝ ℝ ℝ-u.2 • LinearMap.fst ℝ ℝ ℝ
 let G:Plane →L[ℝ]ℝ:=(F.comp e.toLinearMap).toContinuousLinearMap
 let q:=b+e.symm w
 have eval(y:Plane):G y=u.1*(e y).2-u.2*(e y).1:=by rfl
 have flat:G b=G d:=by rw [eval,eval];dsimp [u];ring
 have nonzero:u≠0:=by
   intro h
   exact bd (e.injective (sub_eq_zero.mp h).symm)
 have read:e q=e b+w:=by dsimp only [q];rw [map_add,e.apply_symm_apply]
 have strict:G q≠G b:=by
   intro same
   rw [eval,eval,read] at same
   change u.1*((e b).2+u.1)-u.2*((e b).1+ -u.2)=u.1*(e b).2-u.2*(e b).1 at same
   have h:u.1^2+u.2^2=0:=by nlinarith
   have e1:u.1=0:=by nlinarith [sq_nonneg u.1,sq_nonneg u.2]
   have e2:u.2=0:=by nlinarith [sq_nonneg u.1,sq_nonneg u.2]
   exact nonzero (Prod.ext e1 e2)
 obtain ⟨A,a0,a1,_⟩:=one_mark_with_strict_transverse_height_completes_the_actual_stock_diagonal_to_an_affine_basis b d q bd G flat strict
 exact ⟨A,a0,a1⟩

/-- Every nonvertex point of a genuine finite embedded straight graph in the
physical Euclidean plane has a ball split by its actual original edge into
two preconnected open sectors, whose union is dense in that ball. -/
theorem every_nonvertex_of_a_finite_embedded_physical_segment_graph_has_two_actual_preconnected_local_sides
 (V:Finset Plane)(T:Finset (Plane×Plane))
 (ends:∀u∈T,u.1∈V∧u.2∈V)
 (cross:∀u∈T,∀v∈T,segment ℝ u.1 u.2=segment ℝ v.1 v.2∨
    segment ℝ u.1 u.2∩segment ℝ v.1 v.2⊆({u.1,u.2}:Set Plane)∩{v.1,v.2})
 (z:Plane)(zm:z∈normedMaterialSegmentBook T)(zv:z∉V):
 ∃W N P:Set Plane,IsOpen W∧z∈W∧IsPreconnected N∧IsPreconnected P∧
   N∪P=W\normedMaterialSegmentBook T∧W⊆closure (N∪P):=by
 classical
 let edge(i:↥T):Set Plane:=segment ℝ i.val.1 i.val.2
 obtain ⟨u,uz⟩:=mem_iUnion.mp zm
 let b:=u.val.1
 let d:=u.val.2
 have bz:b≠z:=fun e=> zv (e ▸ (ends u u.property).1)
 have dz:d≠z:=fun e=> zv (e ▸ (ends u u.property).2)
 have bd:b≠d:=by
   intro h
   change z∈segment ℝ b d at uz
   rw [←h,segment_same] at uz
   exact bz uz.symm
 have op:z∈openSegment ℝ b d:=mem_openSegment_of_ne_left_right bz dz uz
 obtain ⟨A,a0,a1⟩:=every_two_distinct_real_physical_plane_marks_extend_to_an_affine_basis b d bd
 have za:(0:ℝ)< A.coord 0 z:=by
   rw [←a0,←a1,openSegment_eq_image_lineMap] at op
   obtain ⟨t,tm,h⟩:=op
   rw [←h,(A.coord 0).apply_lineMap,A.coord_apply_eq,A.coord_apply_ne (by decide:(0:Fin 3)≠1),AffineMap.lineMap_apply_module]
   simp only [smul_eq_mul,mul_zero,add_zero];linarith [tm.2]
 have zb:(0:ℝ)< A.coord 1 z:=by
   rw [←a0,←a1,openSegment_eq_image_lineMap] at op
   obtain ⟨t,tm,h⟩:=op
   rw [←h,(A.coord 1).apply_lineMap,A.coord_apply_eq,A.coord_apply_ne (by decide:(1:Fin 3)≠0),AffineMap.lineMap_apply_module]
   simpa only [smul_eq_mul,mul_one,mul_zero,zero_add] using tm.1
 have edgeFlat(y:Plane)(ym:y∈edge u):A.coord 2 y=0:=by
   have cv:Convex ℝ ((A.coord 2) ⁻¹' ({0}:Set ℝ)):=(convex_singleton (𝕜:=ℝ) (0:ℝ)).affine_preimage _
   change y∈segment ℝ b d at ym
   rw [←a0,←a1] at ym
   exact cv.segment_subset (A.coord_apply_ne (by decide:(2:Fin 3)≠0)) (A.coord_apply_ne (by decide:(2:Fin 3)≠1)) ym
 have other:∀ᶠ y in 𝓝 z,∀i:↥T,edge i≠edge u→ y∉edge i:=by
   rw [Filter.eventually_all]
   intro i
   by_cases h:edge i=edge u
   · exact Eventually.of_forall (fun _ q=> False.elim (q h))
   · have noti:z∉edge i:=by
       intro zi
       rcases cross i i.property u u.property with eq|inc
       · exact h eq
       · have vmem:z∈({u.val.1,u.val.2}:Set Plane):=(inc ⟨zi,uz⟩).2
         rcases vmem with e|e
         · exact bz e.symm
         · exact dz e.symm
     have nh:(edge i)ᶜ∈𝓝 z:=(stockPhysicalSegmentCompact i.val.1 i.val.2).isClosed.isOpen_compl.mem_nhds noti
     filter_upwards [nh] with y hy using fun _=> hy
 let B:Set Plane:={y|0< A.coord 0 y}∩{y|0< A.coord 1 y}
 have bo:IsOpen B:=(isOpen_lt continuous_const (A.coord 0).continuous_of_finiteDimensional).inter
   (isOpen_lt continuous_const (A.coord 1).continuous_of_finiteDimensional)
 have near:∀ᶠ y in 𝓝 z,y∈B ∧ ∀i:↥T,edge i≠edge u→y∉edge i:=(show ∀ᶠ y in 𝓝 z,y∈B from bo.mem_nhds (show z∈B from ⟨za,zb⟩)).and other
 obtain ⟨r,rp,small⟩:=Metric.mem_nhds_iff.mp near
 let W:=ball z r
 let N:=W∩{y:Plane|0< A.coord 2 y}
 let P:=W∩{y:Plane|A.coord 2 y<0}
 have wo:IsOpen W:=isOpen_ball
 have zw:z∈W:=mem_ball_self rp
 have nc:IsPreconnected N:=((convex_ball z r).inter ((convex_Ioi 0).affine_preimage (A.coord 2))).isPreconnected
 have pc:IsPreconnected P:=((convex_ball z r).inter ((convex_Iio 0).affine_preimage (A.coord 2))).isPreconnected
 have geom(y:Plane)(yw:y∈W):y∈normedMaterialSegmentBook T↔A.coord 2 y=0:=by
   constructor
   · intro hit
     obtain ⟨i,im⟩:=mem_iUnion.mp hit
     have e:edge i=edge u:=by by_contra no;exact (small yw).2 i no im
     exact edgeFlat y (e.le im)
   · intro zero
     have pos:0< A.coord 0 y∧0< A.coord 1 y:=(small yw).1
     have total:=A.sum_coord_apply_eq_one y
     have loc:=A.linear_combination_coord_eq_self y
     simp only [Fin.sum_univ_three,zero,add_zero,zero_smul] at total loc
     have side:y∈segment ℝ (A 0) (A 1):=⟨_,_,pos.1.le,pos.2.le,total,loc⟩
     rw [a0,a1] at side
     exact mem_iUnion.mpr ⟨u,side⟩
 have book:N∪P=W\normedMaterialSegmentBook T:=by
   ext y;constructor
   · rintro (yn|yp)
     · exact ⟨yn.1,fun h=> yn.2.ne' ((geom y yn.1).mp h)⟩
     · exact ⟨yp.1,fun h=> yp.2.ne ((geom y yp.1).mp h)⟩
   · rintro ⟨yw,yn⟩
     have nz:A.coord 2 y≠0:=fun e=> yn ((geom y yw).mpr e)
     rcases lt_or_gt_of_ne nz with h|h
     · exact Or.inr ⟨yw,h⟩
     · exact Or.inl ⟨yw,h⟩
 have cover:W⊆closure (N∪P):=by
   intro y yw
   by_cases nz:A.coord 2 y≠0
   · apply subset_closure
     apply book.symm.le
     exact ⟨yw,fun hit=> nz ((geom y yw).mp hit)⟩
   apply mem_closure_iff_nhds.mpr
   intro U un
   let C:ℝ→ᵃ[ℝ]Plane:=AffineMap.lineMap y (A 2)
   have ce:C 0=y:=by simp [C]
   have nh:C ⁻¹' (U∩W)∈𝓝 (0:ℝ):=by
     apply C.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds
     rw [ce]
     exact inter_mem un (wo.mem_nhds yw)
   obtain ⟨s,sp,ss⟩:=Metric.mem_nhds_iff.mp nh
   let t:=s/2
   have tp:0< t:=by dsimp [t];linarith
   have tm:t∈ball (0:ℝ) s:=mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_pos tp];dsimp [t];linarith)
   have both:C t∈U∩W:=ss tm
   have cpos:0< A.coord 2 (C t):=by
     change 0< A.coord 2 (AffineMap.lineMap (k:=ℝ) y (A 2) t)
     rw [(A.coord 2).apply_lineMap,not_ne_iff.mp nz,A.coord_apply_eq,AffineMap.lineMap_apply_module]
     simpa only [smul_eq_mul,mul_zero,mul_one,zero_add] using tp
   exact ⟨C t,both.1,Or.inl ⟨both.2,cpos⟩⟩
 exact ⟨W,N,P,wo,zw,nc,pc,book,cover⟩

/-- Compact regular closed planar fillings of exactly the same finite
geometric segment-book boundary are equal, even if neither filling is known
to be convex or already supplied with a Jordan parametrization. The finite
edge subdivision and the true local two-sided half-balls discharge the
abstract uniqueness criterion. -/
theorem every_two_compact_regular_closed_physical_plane_regions_with_the_same_finite_segment_book_frontier_are_equal
 (K L:Set Plane)(kc:IsCompact K)(lc:IsCompact L)
 (regK:closure (interior K)=K)(regL:closure (interior L)=L)
 (same:frontier K=frontier L)(S:Finset (Plane×Plane))
 (rim:frontier K=normedMaterialSegmentBook S):K=L:=by
 classical
 obtain ⟨V,_,_,T,ends,book,_,_,cross⟩:=
   every_finite_real_normed_space_segment_book_has_an_exact_embedded_straight_graph_subdivision_with_only_common_endpoint_intersections S (∅:Finset Plane) (by simp)
 have rank:1< Module.rank ℝ Plane:=Module.one_lt_rank_of_one_lt_finrank (by simp [OMA.S_mo_395834.Plane,finrank_euclideanSpace_fin])
 have fin:(V:Set Plane).Countable:=V.finite_toSet.countable
 have conn:IsPreconnected (V:Set Plane)ᶜ:=(fin.isConnected_compl_of_one_lt_rank rank).isPreconnected
 have dense:Dense (V:Set Plane)ᶜ:=fin.dense_compl ℝ
 have kc':IsCompact (K∪L∪(V:Set Plane)):=(kc.union lc).union V.finite_toSet.isCompact
 obtain ⟨r,rr⟩:=(Metric.isBounded_iff_subset_closedBall (0:Plane)).mp kc'.isBounded
 obtain ⟨u,un⟩:=exists_ne (0:Plane)
 let z:=((|r|+1)/‖u‖) • u
 have norm:‖z‖=|r|+1:=by
   dsimp [z]
   rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr un)]
 have outside:z∉K∪L∪(V:Set Plane):=by
   intro zm
   have h:=mem_closedBall_zero_iff.mp (rr zm)
   rw [norm] at h
   linarith [le_abs_self r]
 have out:∃z,z∉(V:Set Plane)∧z∉K∪L:=⟨z,fun h=> outside (Or.inr h),fun h=> outside (Or.inl h)⟩
 apply compact_regular_closed_fillings_with_common_locally_two_sided_boundary_and_connected_dense_exception_complement_are_equal K L (V:Set Plane) kc lc regK regL same conn dense out
 intro z zm no
 rw [rim,book] at zm ⊢
 exact every_nonvertex_of_a_finite_embedded_physical_segment_graph_has_two_actual_preconnected_local_sides V T (fun u um=>⟨(ends u um).1,(ends u um).2.1⟩) cross z zm no
end
end GenuineControlledDiskTaming

end





end

/- Source component Dec30PhysicalFiniteSegmentBookEmbeddedCircleExactRegionDiskV3; verified SHA256 f8ed0ec5118fdc72c6cde6ef77afe2f30c4b1eee6671c55d32a27b37475a77ee. -/
section
open OMA.S_mo_395834 Set Metric Topology 
namespace GenuineControlledDiskTaming
open ActualFoldingGrid
noncomputable section

/-- A genuinely embedded circle with finite straight-segment geometric
image is exactly the entire frontier of one faithful marked finite-affine
disk, with no supplied simple cyclic vertex presentation. -/
theorem every_faithful_physical_plane_embedded_circle_with_finite_segment_book_image_has_an_exact_marked_finite_affine_disk_filling
 (γ:C(Circle,Plane))(gi:Function.Injective γ)(S:Finset (Plane×Plane))
 (im:range γ=normedMaterialSegmentBook S):
 stockHasAnExactFiniteAffineMarkedDisk (range γ):=by
 obtain ⟨n,n3,x,close,unique,far,adj,last,full,_⟩:=
   every_faithfully_embedded_actual_circle_with_finite_geometric_segment_book_image_has_one_true_simple_polygonal_presentation_retaining_every_named_geometric_vertex
     γ gi S im (∅:Finset Plane) (by simp)
 have cx:simpleChartDrawing n x:=⟨n3,close,unique,far,adj,last⟩
 have trace:range γ=stockPolygonTrace n x:=by
   rw [full]
   ext z;constructor
   · intro zm
     obtain ⟨i,im⟩:=mem_iUnion.mp zm
     exact ⟨i.val,i.isLt,im⟩
   · rintro ⟨i,im,e⟩
     exact mem_iUnion.mpr ⟨⟨i,im⟩,e⟩
 rw [trace]
 exact every_genuine_finite_simple_stock_rim_has_a_faithful_marked_finite_affine_disk_filling n x cx

/-- Any actual compact regular closed physical planar region whose
entire frontier is a genuine embedded circle with finite geometric
straight-segment book is itself an exact finite-affine marked disk.
The constructed polygon fill equals the prescribed actual region by
the true compact regular boundary uniqueness theorem. -/
theorem every_actual_compact_regular_closed_physical_plane_region_with_a_finite_segment_book_embedded_circle_frontier_has_one_exact_marked_finite_affine_square_chart
 (K:Set Plane)(kc:IsCompact K)(reg:closure (interior K)=K)
 (γ:C(Circle,Plane))(gi:Function.Injective γ)(rim:range γ=frontier K)
 (S:Finset (Plane×Plane))(im:frontier K=normedMaterialSegmentBook S):
 let U:=closedBall (0:RawCoordinatePair) 1
 ∃F:C(U,Plane),Function.Injective F∧range F=K∧
  (∀x:U,F x∈frontier K↔‖x.val‖=1)∧
  ∃n:ℕ,∃Q:Fin n→Set RawCoordinatePair,∃A:Fin n→RawCoordinatePair→ᵃ[ℝ]Plane,
    U=⋃i,Q i∧(∀i,IsClosed (Q i)∧Convex ℝ (Q i))∧
    ∀i,∀x:U,x.val∈Q i→F x=A i x.val:=by
 obtain ⟨L,F,fi,rf,lr,lmark,n,Q,A,cov,qc,on⟩:=
   every_faithful_physical_plane_embedded_circle_with_finite_segment_book_image_has_an_exact_marked_finite_affine_disk_filling γ gi S (rim.trans im)
 obtain ⟨H,hm⟩:=every_faithful_marked_raw_square_disk_chart_determines_an_intrinsic_marked_round_disk_homeomorphism L F fi rf lmark
 have lc:IsCompact L:=(an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ H hm).1
 have regL:closure (interior L)=L:=(every_intrinsic_bounded_marked_stock_disk_is_the_closure_of_its_connected_planar_interior H hm).2
 have same:frontier K=frontier L:=rim.symm.trans lr.symm
 have eq:K=L:=every_two_compact_regular_closed_physical_plane_regions_with_the_same_finite_segment_book_frontier_are_equal K L kc lc reg regL same S im
 refine ⟨F,fi,rf.trans eq.symm,?_,n,Q,A,cov,qc,on⟩
 intro x
 rw [eq]
 exact lmark x
end
end GenuineControlledDiskTaming



end

/- Source component Dec30RawEmbeddedSegmentBookCircleExactMarkedFillingV2; verified SHA256 4b038b0698d1dab71edd1faeab52ba468e960d763c41f0f280a9846e43f62f03. -/
section
open OMA.S_mo_395834 Set Metric Topology 
namespace GenuineControlledDiskTaming
open ActualFoldingGrid
noncomputable section

/-- Exact compact marked disk filling in the genuine max-norm material
square coordinates, retaining the whole original finite-segment circle.
The physical Euclidean planar filling is transported by the actual
linear-coordinate equivalence; no isometry convention is imposed. -/
theorem every_faithfully_embedded_raw_plane_circle_with_an_exact_geometric_segment_book_has_one_compact_regular_connected_exact_marked_finite_affine_disk_filling
 (γ:C(Circle,RawCoordinatePair))(gi:Function.Injective γ)(S:Finset (RawCoordinatePair×RawCoordinatePair))
 (im:range γ=normedMaterialSegmentBook S):
 let U:=closedBall (0:RawCoordinatePair) 1
 ∃K:Set RawCoordinatePair,IsCompact K∧IsPreconnected K∧IsConnected (frontier K)∧
  closure (interior K)=K∧frontier K=range γ∧
  ∃F:C(U,RawCoordinatePair),Function.Injective F∧range F=K∧
   (∀u:U,F u∈frontier K↔‖u.val‖=1)∧
   ∃n:ℕ,∃Q:Fin n→Set RawCoordinatePair,∃A:Fin n→RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair,
     U=⋃i,Q i∧(∀i,IsClosed (Q i)∧Convex ℝ (Q i))∧
     ∀i,∀u:U,u.val∈Q i→F u=A i u.val:=by
 classical
 dsimp only
 let U:=closedBall (0:RawCoordinatePair) 1
 let e:=originalStockPairLinearEquiv.toContinuousLinearEquiv
 let E:=e.toHomeomorph
 let M:C(Circle,Plane):=⟨fun u=>e.symm (γ u),e.symm.continuous.comp γ.continuous⟩
 have mi:Function.Injective M:=e.symm.injective.comp gi
 let f:=e.symm.toLinearMap.toAffineMap
 let T:=S.image (fun z=>(f z.1,f z.2))
 have rm:range M=normedMaterialSegmentBook T:=by
   ext y;constructor
   · rintro ⟨x,rfl⟩
     obtain ⟨v,vm⟩:=mem_iUnion.mp (im.le (mem_range_self x))
     have h:f (γ x)∈segment ℝ (f v.val.1) (f v.val.2):=image_segment ℝ f _ _ ▸ ⟨γ x,vm,rfl⟩
     exact mem_iUnion.mpr ⟨⟨_,Finset.mem_image.mpr ⟨v.val,v.property,rfl⟩⟩,h⟩
   · intro ym
     obtain ⟨v,vm⟩:=mem_iUnion.mp ym
     obtain ⟨p,pm,eq⟩:=Finset.mem_image.mp v.property
     rw [←eq] at vm
     change y∈segment ℝ (f p.1) (f p.2) at vm
     rw [←image_segment ℝ f] at vm
     obtain ⟨z,zm,rfl⟩:=vm
     obtain ⟨x,rfl⟩:=im.symm.le (mem_iUnion.mpr ⟨⟨p,pm⟩,zm⟩)
     exact mem_range_self x
 obtain ⟨L,P,pi,pr,lr,pm,n,Q,A,cov,qc,on⟩:=
   every_faithful_physical_plane_embedded_circle_with_finite_segment_book_image_has_an_exact_marked_finite_affine_disk_filling M mi T rm
 obtain ⟨J,jmark⟩:=every_faithful_marked_raw_square_disk_chart_determines_an_intrinsic_marked_round_disk_homeomorphism L P pi pr pm
 have lc:IsCompact L:=(an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ J jmark).1
 let K:=e '' L
 let F:C(U,RawCoordinatePair):=⟨fun u=>e (P u),e.continuous.comp P.continuous⟩
 have fi:Function.Injective F:=e.injective.comp pi
 have fr:range F=K:=by
   ext z;constructor
   · rintro ⟨x,rfl⟩;exact ⟨P x,pr.le (mem_range_self x),rfl⟩
   · rintro ⟨x,xm,rfl⟩
     obtain ⟨u,rfl⟩:=pr.symm.le xm
     exact mem_range_self u
 have kc:IsCompact K:=lc.image e.continuous
 have kfront:frontier K=range γ:=by
   change frontier (E '' L)=range γ
   rw [←E.image_frontier,lr]
   ext z;constructor
   · rintro ⟨x,⟨u,rfl⟩,eq⟩
     exact ⟨u,(e.apply_symm_apply _).symm.trans eq⟩
   · rintro ⟨u,rfl⟩
     exact ⟨M u,mem_range_self u,e.apply_symm_apply _⟩
 have lk:closure (interior L)=L:=(every_intrinsic_bounded_marked_stock_disk_is_the_closure_of_its_connected_planar_interior J jmark).2
 have kreg:closure (interior K)=K:=by
   change closure (interior (E '' L))=E '' L
   rw [←E.image_interior,←E.image_closure,lk]
 have kp:IsPreconnected K:=by
   rw [←fr]
   have up:IsPreconnected U:=(convex_closedBall (0:RawCoordinatePair) 1).isPreconnected
   letI:PreconnectedSpace U:=isPreconnected_iff_preconnectedSpace.mp up
   exact isPreconnected_range F.continuous
 have fc:IsConnected (frontier K):=by
   rw [kfront]
   exact isConnected_range γ.continuous
 refine ⟨K,kc,kp,fc,kreg,kfront,F,fi,fr,?_,n,Q,fun i=>e.toLinearMap.toAffineMap.comp (A i),cov,qc,?_⟩
 · intro u
   change e (P u)∈frontier (E '' L) ↔ _
   rw [←E.image_frontier]
   constructor
   · rintro ⟨x,xm,eq⟩
     exact (pm u).mp (e.injective eq ▸ xm)
   · intro b
     exact ⟨P u,(pm u).mpr b,rfl⟩
 · intro i u um
   change e (P u)=e (A i u.val)
   rw [on i u um]
end
end GenuineControlledDiskTaming



end

/- Source component Dec30GenericWholeFiniteAffineSegmentBookTransportV2; verified SHA256 54e0d446a0b9a65d65037f52343f6e62ef62dd2358bcdbc94f23c6c486a19d2b. -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- An arbitrary straight real normed-space segment admits a faithful
continuous linear scalar reading, even in infinite ambient dimension. -/
theorem every_actual_real_normed_segment_has_a_faithful_continuous_linear_coordinate
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](a b:E):
 ∃L:E →L[ℝ]ℝ,InjOn L (segment ℝ a b):=by
 classical
 by_cases eq:a=b
 · subst b
   refine ⟨0,?_⟩
   intro x hx y hy _
   rw [segment_same] at hx hy
   exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
 · have nz:a-b≠0:=sub_ne_zero.mpr eq
   obtain ⟨L,_,read⟩:=exists_dual_vector ℝ (a-b) (norm_ne_zero_iff.mpr nz)
   change L (a-b)=‖a-b‖ at read
   have ne:L a≠L b:=by
     intro e
     have h:‖a-b‖=0:=by rw [←read,map_sub,e,sub_self]
     exact nz (norm_eq_zero.mp h)
   refine ⟨L,?_⟩
   intro x hx y hy e
   rw [segment_eq_image'] at hx hy
   obtain ⟨s,_,sx⟩:=hx
   obtain ⟨t,_,ty⟩:=hy
   have st:s=t:=by
     rw [←sx,←ty] at e
     simp only [map_add,map_smul,map_sub] at e
     change L a+s*(L b-L a)=L a+t*(L b-L a) at e
     exact mul_right_cancel₀ (sub_ne_zero.mpr ne.symm) (by linarith)
   rw [←sx,←ty,st]

/-- Every finite geometric segment book clips exactly against every finite
closed convex family; this fact is not specific to a planar raw stock. -/
theorem every_arbitrary_real_normed_segment_book_clipped_to_finite_closed_convex_stock_is_an_exact_finite_segment_book
 {E J:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][Finite J]
 (Q:J→Set E)(qc:∀j,IsClosed (Q j)∧Convex ℝ (Q j))
 (S:Finset (E×E)):
 ∃T:Finset (E×E),normedMaterialSegmentBook S∩(⋃j,Q j)=normedMaterialSegmentBook T∧
  ∀u∈T,∃j,segment ℝ u.1 u.2⊆Q j:=by
 classical
 let I:=↥S
 let seg(i:I):Set E:=segment ℝ i.val.1 i.val.2
 let C:={k:I×J // (seg k.1∩Q k.2).Nonempty}
 letI:Fintype C:=Fintype.ofFinite C
 have comp(i:I):IsCompact (seg i):=by
   change IsCompact (segment ℝ i.val.1 i.val.2)
   rw [segment_eq_image_lineMap]
   have cm:Continuous (AffineMap.lineMap (k:=ℝ) i.val.1 i.val.2):=by
     change Continuous (fun t:ℝ=>t • (i.val.2-i.val.1)+i.val.1)
     fun_prop
   exact isCompact_Icc.image cm
 have each(c:C):∃a∈seg c.val.1∩Q c.val.2,∃b∈seg c.val.1∩Q c.val.2,
    seg c.val.1∩Q c.val.2=segment ℝ a b:=by
   obtain ⟨L,inj⟩:=every_actual_real_normed_segment_has_a_faithful_continuous_linear_coordinate c.val.1.val.1 c.val.1.val.2
   have kc:IsCompact (seg c.val.1∩Q c.val.2):=(comp c.val.1).inter_right (qc c.val.2).1
   have cc:Convex ℝ (seg c.val.1∩Q c.val.2):=(convex_segment (𝕜:=ℝ) _ _).inter (qc c.val.2).2
   exact every_nonempty_compact_convex_set_with_one_faithful_real_linear_coordinate_is_an_actual_closed_segment _ kc c.property cc L (inj.mono Set.inter_subset_left)
 choose a am b bm eq using each
 let T:=Finset.univ.image (fun c:C=>(a c,b c))
 refine ⟨T,?_,?_⟩
 · ext x;constructor
   · rintro ⟨xm,ym⟩
     obtain ⟨i,im⟩:=mem_iUnion.mp xm
     obtain ⟨j,jm⟩:=mem_iUnion.mp ym
     let k:C:=⟨(i,j),⟨x,im,jm⟩⟩
     have m:x∈segment ℝ (a k) (b k):=eq k ▸ ⟨im,jm⟩
     exact mem_iUnion.mpr ⟨⟨(a k,b k),Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩,m⟩
   · intro xm
     obtain ⟨u,um⟩:=mem_iUnion.mp xm
     obtain ⟨k,_,e⟩:=Finset.mem_image.mp u.property
     rw [←e] at um
     change x∈segment ℝ (a k) (b k) at um
     have m:x∈seg k.val.1∩Q k.val.2:=(eq k).symm ▸ um
     exact ⟨mem_iUnion.mpr ⟨k.val.1,m.1⟩,mem_iUnion.mpr ⟨k.val.2,m.2⟩⟩
 · intro u um
   obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp um
   refine ⟨k.val.2,?_⟩
   intro x xm
   exact ((eq k).symm ▸ xm).2

/-- Transport the exact complete finite segment trace by any actual finite
closed convex piecewise affine reading, even when the map is not injective. -/
theorem every_actual_finite_closed_convex_affine_reading_maps_each_contained_finite_geometric_segment_book_to_an_exact_finite_geometric_segment_book
 {E V J:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup V][NormedSpace ℝ V][Finite J]
 (K:Set E)(Q:J→Set E)(cov:K=⋃j,Q j)(qc:∀j,IsClosed (Q j)∧Convex ℝ (Q j))
 (F:K→V)(A:J→E→ᵃ[ℝ]V)(on:∀j,∀x:K,x.val∈Q j→F x=A j x.val)
 (S:Finset (E×E))(sub:normedMaterialSegmentBook S⊆K):
 ∃T:Finset (V×V),F '' (Subtype.val ⁻¹' normedMaterialSegmentBook S)=normedMaterialSegmentBook T:=by
 classical
 obtain ⟨U,eq,own⟩:=every_arbitrary_real_normed_segment_book_clipped_to_finite_closed_convex_stock_is_an_exact_finite_segment_book Q qc S
 have eq':normedMaterialSegmentBook S=normedMaterialSegmentBook U:=by
   rw [←eq,←cov,inter_eq_left.mpr sub]
 choose j below using own
 let I:=↥U
 let a(i:I):E:=i.val.1
 let b(i:I):E:=i.val.2
 let B(i:I):E→ᵃ[ℝ]V:=A (j i.val i.property)
 let T:=Finset.univ.image (fun i:I=>(B i (a i),B i (b i)))
 refine ⟨T,?_⟩
 rw [eq']
 ext z;constructor
 · rintro ⟨x,xm,rfl⟩
   obtain ⟨i,im⟩:=mem_iUnion.mp xm
   have xj:=below i.val i.property im
   have read:F x=B i x.val:=on _ x xj
   have hit:B i x.val∈segment ℝ (B i (a i)) (B i (b i)):=image_segment ℝ (B i) _ _ ▸ ⟨x.val,im,rfl⟩
   exact mem_iUnion.mpr ⟨⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩,read.symm ▸ hit⟩
 · intro zm
   obtain ⟨u,um⟩:=mem_iUnion.mp zm
   obtain ⟨i,_,e⟩:=Finset.mem_image.mp u.property
   rw [←e] at um
   change z∈segment ℝ (B i (a i)) (B i (b i)) at um
   rw [←image_segment ℝ (B i)] at um
   obtain ⟨x,xm,rfl⟩:=um
   have xb:x∈normedMaterialSegmentBook U:=mem_iUnion.mpr ⟨i,xm⟩
   let y:K:=⟨x,sub (eq'.symm.le xb)⟩
   exact ⟨y,xb,on _ y (below i.val i.property xm)⟩
end
end GenuineControlledDiskTaming



end

/- Source component Dec30RawExactMarkedRegionAndActualCircleBridgeV2; verified SHA256 adb4757ab6167ca145860a5e3df937a8558337b9b7c9b4a2d52298a893c0d3cb. -/
section
open OMA.S_mo_395834 Set Metric Topology 
namespace GenuineControlledDiskTaming
open ActualFoldingGrid
noncomputable section

/-- The actual complex unit circle has a faithful continuous complete
parametrization of the entire raw max-norm material square rim. -/
theorem the_actual_circle_has_one_faithful_continuous_complete_raw_square_rim_parametrization:
 ∃g:C(Circle,sphere (0:RawCoordinatePair) 1),Function.Bijective g:=by
 obtain ⟨H,mark⟩:=physical_round_model_disk_has_one_exact_frontier_marked_homeomorphism_to_the_raw_centered_square
 let E:ℂ≃ₗᵢ[ℝ]Plane:=Complex.orthonormalBasisOneI.repr
 let P:=closedBall (0:Plane) 1
 let U:=closedBall (0:RawCoordinatePair) 1
 let v(x:Circle):P:=⟨E (x:ℂ),mem_closedBall_zero_iff.mpr (by rw [E.norm_map,Circle.norm_coe])⟩
 have vc:Continuous v:=(E.continuous.comp continuous_subtype_val).subtype_mk _
 have vs(x:Circle):(v x).val∈sphere (0:Plane) 1:=mem_sphere_zero_iff_norm.mpr (by change ‖E (x:ℂ)‖=1;rw [E.norm_map,Circle.norm_coe])
 let g:C(Circle,sphere (0:RawCoordinatePair) 1):=⟨fun x=>⟨(H (v x)).val,mem_sphere_zero_iff_norm.mpr ((mark _).mpr (vs x))⟩,((continuous_subtype_val.comp H.continuous).comp vc).subtype_mk _⟩
 refine ⟨g,?_,?_⟩
 · intro x y e
   have h:H (v x)=H (v y):=Subtype.ext (congrArg (fun z:sphere (0:RawCoordinatePair) 1=>z.val) e)
   exact Circle.coe_injective (E.injective (congrArg Subtype.val (H.injective h)))
 · intro y
   let x:=H.symm ⟨y.val,sphere_subset_closedBall y.property⟩
   have hx:H x=⟨y.val,sphere_subset_closedBall y.property⟩:=H.apply_symm_apply _
   have sx:x.val∈sphere (0:Plane) 1:=(mark x).mp (by rw [hx];exact mem_sphere_zero_iff_norm.mp y.property)
   let z:Circle:=⟨E.symm x.val,mem_sphere_zero_iff_norm.mpr (by rw [E.symm.norm_map];exact mem_sphere_zero_iff_norm.mp sx)⟩
   have zv:v z=x:=Subtype.ext (E.apply_symm_apply _)
   refine ⟨z,Subtype.ext ?_⟩
   change (H (v z)).val=y.val
   rw [zv,hx]

/-- Compact regular planar regions with the same finite geometric boundary
are equal also in raw max-norm coordinates. Exact finite segment transport
through the actual linear physical coordinate chart supplies the whole
boundary, not a local approximation. -/
theorem every_two_compact_regular_closed_raw_plane_regions_with_the_same_finite_segment_book_frontier_are_equal
 (K L:Set RawCoordinatePair)(kc:IsCompact K)(lc:IsCompact L)
 (regK:closure (interior K)=K)(regL:closure (interior L)=L)
 (same:frontier K=frontier L)(S:Finset (RawCoordinatePair×RawCoordinatePair))
 (rim:frontier K=normedMaterialSegmentBook S):K=L:=by
 let e:=originalStockPairLinearEquiv.toContinuousLinearEquiv.symm
 let H:=e.toHomeomorph
 let K':Set Plane:=H '' K
 let L':Set Plane:=H '' L
 have kc':IsCompact K':=kc.image H.continuous
 have lc':IsCompact L':=lc.image H.continuous
 have kreg:closure (interior K')=K':=by
   change closure (interior (H '' K))=H '' K
   rw [←H.image_interior,←H.image_closure,regK]
 have lreg:closure (interior L')=L':=by
   change closure (interior (H '' L))=H '' L
   rw [←H.image_interior,←H.image_closure,regL]
 have sames:frontier K'=frontier L':=by rw [←H.image_frontier,←H.image_frontier,same]
 let A:RawCoordinatePair→ᵃ[ℝ]Plane:=e.toLinearMap.toAffineMap
 let V:Set RawCoordinatePair:=univ
 let f(x:V):Plane:=H x.val
 obtain ⟨T,im⟩:=every_actual_finite_closed_convex_affine_reading_maps_each_contained_finite_geometric_segment_book_to_an_exact_finite_geometric_segment_book V
   (fun _:Unit=>V) (by ext x;constructor;intro _;exact mem_iUnion.mpr ⟨(),mem_univ _⟩;intro _;exact mem_univ _) (fun _=>⟨isClosed_univ,convex_univ⟩) f (fun _=>A) (fun _ _ _=>rfl) S (subset_univ _)
 have b:frontier K'=normedMaterialSegmentBook T:=by
   rw [←H.image_frontier,rim,←im]
   ext y;constructor
   · rintro ⟨x,xm,rfl⟩;exact ⟨⟨x,mem_univ _⟩,xm,rfl⟩
   · rintro ⟨x,xm,rfl⟩;exact ⟨x.val,xm,rfl⟩
 have eq:=every_two_compact_regular_closed_physical_plane_regions_with_the_same_finite_segment_book_frontier_are_equal K' L' kc' lc' kreg lreg sames T b
 exact H.injective.image_injective eq

/-- Any prescribed compact regular closed raw stock region with a true
finite polygonal circle as its entire frontier already has a faithful
marked finite-affine closed square chart of itself. -/
theorem every_actual_compact_regular_closed_raw_plane_region_with_a_finite_segment_book_embedded_circle_frontier_has_one_exact_marked_finite_affine_square_chart
 (K:Set RawCoordinatePair)(kc:IsCompact K)(reg:closure (interior K)=K)
 (γ:C(Circle,RawCoordinatePair))(gi:Function.Injective γ)(rim:range γ=frontier K)
 (S:Finset (RawCoordinatePair×RawCoordinatePair))(im:frontier K=normedMaterialSegmentBook S):
 let U:=closedBall (0:RawCoordinatePair) 1
 ∃F:C(U,RawCoordinatePair),Function.Injective F∧range F=K∧
  (∀x:U,F x∈frontier K↔‖x.val‖=1)∧
  ∃n:ℕ,∃Q:Fin n→Set RawCoordinatePair,∃A:Fin n→RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair,
    U=⋃i,Q i∧(∀i,IsClosed (Q i)∧Convex ℝ (Q i))∧
    ∀i,∀x:U,x.val∈Q i→F x=A i x.val:=by
 obtain ⟨L,lc,_,_,regL,lr,F,fi,rf,lmark,n,Q,A,cov,qc,on⟩:=
   every_faithfully_embedded_raw_plane_circle_with_an_exact_geometric_segment_book_has_one_compact_regular_connected_exact_marked_finite_affine_disk_filling γ gi S (rim.trans im)
 have same:frontier K=frontier L:=rim.symm.trans lr.symm
 have eq:=every_two_compact_regular_closed_raw_plane_regions_with_the_same_finite_segment_book_frontier_are_equal K L kc lc reg regL same S im
 refine ⟨F,fi,rf.trans eq.symm,?_,n,Q,A,cov,qc,on⟩
 intro x;rw [eq];exact lmark x
end
end GenuineControlledDiskTaming



end

/- Source component Dec30ActualMarkedDiskBoundaryExtensionAndPhysicalCapLabelTransferJoinedV3; verified SHA256 1aa38da7dbf270752a2a5f7cbee9e29acfb98fdd7aa7eed37efb96ce8f218bec. -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Two closed finitely affine marked disks in unrelated ambient real vector
spaces admit an exact finitely affine whole-disk bijection extending ANY
given faithful finitely affine complete marked boundary identification.
No ambient codimension, convex-image, planar-image or orientation premise. -/
theorem every_faithful_finite_affine_marked_disk_boundary_bijection_extends_to_a_whole_exact_marked_finite_affine_disk_bijection
 {E V:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]:
 let D:=closedBall (0:RawCoordinatePair) 1
 let R:=sphere (0:RawCoordinatePair) 1
 let inc:R→D:=fun x=>⟨x.val,sphere_subset_closedBall x.property⟩
 ∀(F:C(D,E))(G:C(D,V)),Function.Injective F→Function.Injective G→
 HasFiniteAffineReadings D F→ HasFiniteAffineReadings D G→
 let P:C(R,E):=⟨fun x=>F (inc x),F.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
 let Q:C(R,V):=⟨fun x=>G (inc x),G.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
 ∀(M:C(range P,V)),Function.Injective M→ range M=range Q→ HasFiniteAffineReadings (range P) M→
 ∃T:C(range F,V),Function.Injective T∧range T=range G∧HasFiniteAffineReadings (range F) T∧
  ∀u:R,T ⟨F (inc u),mem_range_self (inc u)⟩=M ⟨P u,mem_range_self u⟩:=by
 classical
 dsimp only
 let D:=closedBall (0:RawCoordinatePair) 1
 let R:=sphere (0:RawCoordinatePair) 1
 let inc:R→D:=fun x=>⟨x.val,sphere_subset_closedBall x.property⟩
 intro F G fi gi ff gf
 let P:C(R,E):=⟨fun x=>F (inc x),F.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
 let Q:C(R,V):=⟨fun x=>G (inc x),G.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
 intro M mi mr mf
 have ii:Function.Injective inc:=fun x y h=>Subtype.ext (congrArg (fun z:D=>z.val) h)
 have pi:Function.Injective P:=fi.comp ii
 have qi:Function.Injective Q:=gi.comp ii
 have dc:IsCompact D:=isCompact_closedBall _ _
 have rc:IsCompact R:=isCompact_sphere _ _
 obtain ⟨_,_,S,_,_,rim⟩:=the_actual_raw_closed_unit_square_is_the_intersection_of_four_explicit_affine_halfspaces_with_an_exact_four_edge_frontier_book
 have rwk:frontier D=R:=frontier_closedBall _ one_ne_zero
 have sr:R=normedMaterialSegmentBook S:=rwk.symm.trans rim
 let n:=Fintype.card (↥S)
 let e:Fin n≃↥S:=(Fintype.equivFin (↥S)).symm
 let A(i:Fin n):Set RawCoordinatePair:=segment ℝ (e i).val.1 (e i).val.2
 have cov:R=⋃i,A i:=by
   rw [sr]
   ext x;constructor
   · intro h
     obtain ⟨j,jm⟩:=mem_iUnion.mp h
     obtain ⟨i,rfl⟩:=e.surjective j
     exact mem_iUnion.mpr ⟨i,jm⟩
   · intro h
     obtain ⟨i,im⟩:=mem_iUnion.mp h
     exact mem_iUnion.mpr ⟨e i,im⟩
 have ac:∀i,IsClosed (A i)∧Convex ℝ (A i):=by
   intro i
   refine ⟨?_,convex_segment _ _⟩
   change IsClosed (segment ℝ (e i).val.1 (e i).val.2)
   rw [segment_eq_image_lineMap]
   exact (isCompact_Icc.image (by change Continuous (fun t:ℝ=>t • ((e i).val.2-(e i).val.1)+(e i).val.1);fun_prop)).isClosed
 have pg:HasFiniteAffineReadings R P:=finite_affine_readings_restrict_to_any_actual_finite_closed_convex_subregion_book D R sphere_subset_closedBall F ff n A cov ac
 have qg:HasFiniteAffineReadings R Q:=finite_affine_readings_restrict_to_any_actual_finite_closed_convex_subregion_book D R sphere_subset_closedBall G gf n A cov ac
 obtain ⟨J,ji,jr,jf,jread,jmatch⟩:=finite_affine_readings_faithful_compact_inverse_on_exact_named_range R (range Q) rc Q qi rfl qg
 let L:C(R,V):=M.comp ⟨fun x=>⟨P x,mem_range_self x⟩,P.continuous.subtype_mk _⟩
 have li:Function.Injective L:=mi.comp (fun a b h=>pi (congrArg Subtype.val h))
 have lr:range L=range Q:=by
   rw [←mr]
   ext y;constructor
   · rintro ⟨x,rfl⟩;exact mem_range_self (f:=M) (⟨P x,mem_range_self x⟩:range P)
   · rintro ⟨x,rfl⟩
     obtain ⟨a,ha⟩:=x.property
     refine ⟨a,congrArg M (Subtype.ext ha)⟩
 have lm:∀x:R,L x∈range Q:=fun x=>lr.le (mem_range_self x)
 have lf:HasFiniteAffineReadings R L:=finite_affine_readings_compose_on_their_exact_contained_whole_range R (range P) P M (fun x=>mem_range_self x) pg mf
 let B:C(R,RawCoordinatePair):=J.comp ⟨fun x=>⟨L x,lm x⟩,L.continuous.subtype_mk _⟩
 have bi:Function.Injective B:=ji.comp (fun a b h=>li (congrArg Subtype.val h))
 have br:range B=R:=by
   ext y;constructor
   · rintro ⟨x,rfl⟩;exact jr.le (mem_range_self (f:=J) (⟨L x,lm x⟩:range Q))
   · intro ym
     obtain ⟨x,xe⟩:=jr.symm.le ym
     obtain ⟨a,ha⟩:=lr.symm.le x.property
     exact ⟨a,(congrArg J (Subtype.ext ha)).trans xe⟩
 have bf:HasFiniteAffineReadings R B:=finite_affine_readings_compose_on_their_exact_contained_whole_range R (range Q) L J lm lf jf
 obtain ⟨m,C,H,bc,cc,law⟩:=bf
 obtain ⟨W,wi,wr,mark,frame,k,U,A',uc,closedconv,on⟩:=
   every_faithful_finite_affine_whole_centered_square_rim_bijection_extends_to_an_exact_marked_finite_affine_whole_square_self_chart B bi br m C H bc cc law
 have wf:HasFiniteAffineReadings D W:=⟨k,U,A',uc,closedconv,on⟩
 have wm:∀x:D,W x∈D:=fun x=>wr.le (mem_range_self x)
 let Z:C(D,V):=G.comp ⟨fun x=>⟨W x,wm x⟩,W.continuous.subtype_mk _⟩
 have zi:Function.Injective Z:=gi.comp (fun a b h=>wi (congrArg Subtype.val h))
 have zr:range Z=range G:=by
   ext y;constructor
   · rintro ⟨x,rfl⟩;exact mem_range_self (f:=G) (⟨W x,wm x⟩:D)
   · rintro ⟨x,rfl⟩
     obtain ⟨a,ha⟩:=wr.symm.le x.property
     exact ⟨a,congrArg G (Subtype.ext ha)⟩
 have zf:HasFiniteAffineReadings D Z:=finite_affine_readings_compose_on_their_exact_contained_whole_range D D W G wm wf gf
 obtain ⟨I,ij,ir,ifin,iread,imatch⟩:=finite_affine_readings_faithful_compact_inverse_on_exact_named_range D (range F) dc F fi rfl ff
 have inside:∀x:range F,I x∈D:=fun x=>ir.le (mem_range_self x)
 let T:C(range F,V):=Z.comp ⟨fun x=>⟨I x,inside x⟩,I.continuous.subtype_mk _⟩
 have ti:Function.Injective T:=zi.comp (fun a b h=>ij (congrArg Subtype.val h))
 have tr:range T=range G:=by
   rw [←zr]
   ext y;constructor
   · rintro ⟨x,rfl⟩;exact mem_range_self (f:=Z) (⟨I x,inside x⟩:D)
   · rintro ⟨x,rfl⟩
     obtain ⟨a,ha⟩:=ir.symm.le x.property
     exact ⟨a,congrArg Z (Subtype.ext ha)⟩
 have tf:HasFiniteAffineReadings (range F) T:=finite_affine_readings_compose_on_their_exact_contained_whole_range (range F) D I Z inside ifin zf
 refine ⟨T,ti,tr,tf,?_⟩
 intro u
 have own:I ⟨F (inc u),mem_range_self (inc u)⟩=(inc u).val:=iread (inc u) _ rfl
 change Z ⟨I ⟨F (inc u),mem_range_self (inc u)⟩,_⟩=L u
 rw [show (⟨I ⟨F (inc u),mem_range_self (inc u)⟩,inside _⟩:D)=inc u from Subtype.ext own]
 have normu:‖(inc u).val‖=1:=mem_sphere_zero_iff_norm.mp u.property
 have wu:W (inc u)=B u:=mark (inc u) normu
 obtain ⟨v,hv,lv⟩:=jmatch ⟨L u,lm u⟩
 have vv:B u=v.val:=hv
 change G ⟨W (inc u),wm _⟩=L u
 rw [show (⟨W (inc u),wm _⟩:D)=inc v from Subtype.ext (wu.trans vv)]
 exact lv
end
end GenuineControlledDiskTaming

open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Replace a genuinely marked finite-affine material disk by an arbitrarily
chosen faithful finite-affine spatial cap with the same original full
physical rim trace and a faithful finite-affine rim identification.
All original material boundary labels retain their exact old value, and
all original strictly interior material labels lie strictly within the
chosen physical ball. No independence of the two disk triangulations,
linearity of the boundary parametrization, or old interior injectivity. -/
theorem every_faithful_finite_affine_physical_cap_with_the_same_actual_old_material_rim_trace_has_one_whole_exact_marked_relative_finite_affine_label_transfer
 {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
 (K:Set RawCoordinatePair)(kc:IsCompact K)(g:C(K,V))(gf:HasFiniteAffineReadings K g)
 (S:Finset (RawCoordinatePair×RawCoordinatePair))(book:frontier K=normedMaterialSegmentBook S)
 (ginj:InjOn g (Subtype.val ⁻¹' frontier K))
 (c:V)(ρ:ℝ):
 let U:=closedBall (0:RawCoordinatePair) 1
 let R:=sphere (0:RawCoordinatePair) 1
 let inc:R→U:=fun x=>⟨x.val,sphere_subset_closedBall x.property⟩
 ∀(F:C(U,RawCoordinatePair)),Function.Injective F→ range F=K→ HasFiniteAffineReadings U F→
 (∀x:U,F x∈frontier K↔‖x.val‖=1)→
 ∀(G:C(U,V)),Function.Injective G→ HasFiniteAffineReadings U G→
 (∀x:U,dist (G x) c≤ρ)→
 (∀x:U,‖x.val‖<1→dist (G x) c<ρ)→
 range (G ∘ inc)=g '' (Subtype.val ⁻¹' frontier K)→
 ∃H:C(K,V),Function.Injective H∧HasFiniteAffineReadings K H∧range H=range G∧
  (∀x:K,x.val∈frontier K→H x=g x)∧
  (∀x:K,dist (H x) c≤ρ)∧
  ∀x:K,x.val∈interior K→dist (H x) c<ρ:=by
 classical
 dsimp only
 let U:=closedBall (0:RawCoordinatePair) 1
 let R:=sphere (0:RawCoordinatePair) 1
 let inc:R→U:=fun x=>⟨x.val,sphere_subset_closedBall x.property⟩
 intro F fi fr ff mark G gi gf' within strict rim
 let P:C(R,RawCoordinatePair):=⟨fun x=>F (inc x),F.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
 let Q:C(R,V):=⟨fun x=>G (inc x),G.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
 have pr:range P=frontier K:=by
   ext y;constructor
   · rintro ⟨x,rfl⟩;exact (mark (inc x)).mpr (mem_sphere_zero_iff_norm.mp x.property)
   · intro ym
     obtain ⟨x,xe⟩:=fr.symm.le (kc.isClosed.frontier_subset ym)
     have b:‖x.val‖=1:=(mark x).mp (xe.symm ▸ ym)
     exact ⟨⟨x.val,mem_sphere_zero_iff_norm.mpr b⟩,xe⟩
 have sub:range P⊆K:=pr.le.trans kc.isClosed.frontier_subset
 let M:C(range P,V):=⟨fun x=>g ⟨x.val,sub x.property⟩,g.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
 have mi:Function.Injective M:=by
   intro x y he
   have e:=ginj (pr.le x.property) (pr.le y.property) he
   exact Subtype.ext (congrArg (fun z:K=>z.val) e)
 have mr:range M=range Q:=by
   change range M=range (G ∘ inc)
   rw [rim]
   ext y;constructor
   · rintro ⟨x,rfl⟩
     exact ⟨⟨x.val,sub x.property⟩,pr.le x.property,rfl⟩
   · rintro ⟨x,xp,rfl⟩
     exact ⟨⟨x.val,pr.symm.le xp⟩,rfl⟩
 let n:=Fintype.card (↥S)
 let e:Fin n≃↥S:=(Fintype.equivFin (↥S)).symm
 let A(i:Fin n):Set RawCoordinatePair:=segment ℝ (e i).val.1 (e i).val.2
 have cov:range P=⋃i,A i:=by
   rw [pr,book]
   ext x;constructor
   · intro h
     obtain ⟨j,jm⟩:=mem_iUnion.mp h
     obtain ⟨i,rfl⟩:=e.surjective j
     exact mem_iUnion.mpr ⟨i,jm⟩
   · intro h
     obtain ⟨i,jm⟩:=mem_iUnion.mp h
     exact mem_iUnion.mpr ⟨e i,jm⟩
 have ac(i:Fin n):IsClosed (A i)∧Convex ℝ (A i):=by
   refine ⟨?_,convex_segment _ _⟩
   change IsClosed (segment ℝ (e i).val.1 (e i).val.2)
   rw [segment_eq_image_lineMap]
   exact (isCompact_Icc.image (by change Continuous (fun t:ℝ=>t • ((e i).val.2-(e i).val.1)+(e i).val.1);fun_prop)).isClosed
 have mf:HasFiniteAffineReadings (range P) M:=finite_affine_readings_restrict_to_any_actual_finite_closed_convex_subregion_book K (range P) sub g gf n A cov ac
 obtain ⟨T,ti,tr,tf,readExact⟩:=every_faithful_finite_affine_marked_disk_boundary_bijection_extends_to_a_whole_exact_marked_finite_affine_disk_bijection F G fi gi ff gf' M mi mr mf
 let v:K→ range F:=fun x=>⟨x.val,fr.symm.le x.property⟩
 have vi:Function.Injective v:=fun x y eq=>Subtype.ext (congrArg (fun z:range F=>z.val) eq)
 have vs:Function.Surjective v:=by intro x;exact ⟨⟨x.val,fr.le x.property⟩,Subtype.ext rfl⟩
 let H:C(K,V):=⟨fun x=>T (v x),T.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
 have hi:Function.Injective H:=ti.comp vi
 have hr:range H=range G:=by
   change range (T ∘ v)=range G
   rw [vs.range_comp T,tr]
 obtain ⟨m,B,D,bc,bcl,bon⟩:=tf
 have hf:HasFiniteAffineReadings K H:=⟨m,B,D,fr.symm.trans bc,bcl,fun i x xm=>bon i (v x) xm⟩
 have marked(x:K)(xm:x.val∈frontier K):H x=g x:=by
   obtain ⟨u,ux⟩:=pr.symm.le xm
   have r:v x=⟨F (inc u),mem_range_self (inc u)⟩:=Subtype.ext ux.symm
   have e:=readExact u
   change T (v x)=g x
   rw [r,e]
   exact congrArg g (Subtype.ext ux)
 refine ⟨H,hi,hf,hr,marked,?_,?_⟩
 · intro x
   obtain ⟨z,ze⟩:=hr.le (mem_range_self x)
   rw [←ze];exact within z
 · intro x xm
   obtain ⟨z,ze⟩:=hr.le (mem_range_self x)
   have b:‖z.val‖≤1:=mem_closedBall_zero_iff.mp z.property
   have no:‖z.val‖≠1:=by
     intro z1
     let u:R:=⟨z.val,mem_sphere_zero_iff_norm.mpr z1⟩
     have zu:inc u=z:=Subtype.ext rfl
     have m:G z∈g '' (Subtype.val ⁻¹' frontier K):=rim.le ⟨u,congrArg G zu⟩
     obtain ⟨y,ym,ye⟩:=m
     have same:H y=H x:=(marked y ym).trans (ye.trans ze)
     exact (ym.2) ((hi same).symm ▸ xm)
   rw [←ze]
   exact strict z (lt_of_le_of_ne b no)
end
end GenuineControlledDiskTaming





end

/- Source component Dec30ExactMarkedPlanarRimFillingAndGlobalNetworkSeparationJoinedV3; verified SHA256 2d0ad553d6e0c504aecd73c04d3d49ae75c78afd39952d40dbd30f306b7a8774. -/
section
/- Exact source component draft-dec30-compact-region-actual-rim-translated-square-bound-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Translated quantitative form of the exact coordinate-rim maximum:
no compact planar fill can leave a closed square that contains its
actual frontier, even when the frontier is arbitrarily nonconvex. -/
theorem every_compact_raw_planar_region_whose_actual_rim_lies_in_an_arbitrary_translated_closed_square_has_the_entire_region_in_that_square
 (K:Set RawCoordinatePair)(kc:IsCompact K)(c:RawCoordinatePair)(ρ:ℝ)(rn:0 ≤ ρ)
 (rim:frontier K ⊆ closedBall c ρ):
 K ⊆ closedBall c ρ:=by
 intro x xm
 have ne:K.Nonempty:=⟨x,xm⟩
 let P:RawCoordinatePair →L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ ℝ
 let Q:RawCoordinatePair →L[ℝ]ℝ:=ContinuousLinearMap.snd ℝ ℝ ℝ
 have mbound(F:RawCoordinatePair →L[ℝ]ℝ)(v:RawCoordinatePair)(u:F v=1)
    (bound:∀y:RawCoordinatePair,‖y-c‖ ≤ ρ → F (y-c) ≤ ρ):F (x-c) ≤ ρ:=by
   obtain ⟨z,zm,opt⟩:=ActualFoldingGrid.generic_any_nonempty_compact_region_realizes_each_calibrated_real_linear_maximum_at_an_actual_boundary_point F v u kc ne
   have h:=bound z (by simpa only [Metric.mem_closedBall,dist_eq_norm] using rim zm)
   rw [map_sub] at h ⊢
   linarith [opt x xm]
 rw [Metric.mem_closedBall,dist_eq_norm,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
 constructor
 · refine ⟨?_,?_⟩
   · have h:=mbound (-P) (-1,0) (by simp [P]) (fun y e=>by
       change -(y-c).1 ≤ ρ
       have b:=le_trans (le_max_left ‖(y-c).1‖ ‖(y-c).2‖) e
       linarith [(abs_le.mp (by simpa only [Real.norm_eq_abs] using b)).1])
     change -(x-c).1 ≤ ρ at h
     linarith
   · exact mbound P (1,0) (by simp [P]) (fun y e=>by
       change (y-c).1 ≤ ρ
       have b:=le_trans (le_max_left ‖(y-c).1‖ ‖(y-c).2‖) e
       exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using b)).2)
 · refine ⟨?_,?_⟩
   · have h:=mbound (-Q) (0,-1) (by simp [Q]) (fun y e=>by
       change -(y-c).2 ≤ ρ
       have b:=le_trans (le_max_right ‖(y-c).1‖ ‖(y-c).2‖) e
       linarith [(abs_le.mp (by simpa only [Real.norm_eq_abs] using b)).1])
     change -(x-c).2 ≤ ρ at h
     linarith
   · exact mbound Q (0,1) (by simp [Q]) (fun y e=>by
       change (y-c).2 ≤ ρ
       have b:=le_trans (le_max_right ‖(y-c).1‖ ‖(y-c).2‖) e
       exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using b)).2)
end
end GenuineControlledDiskTaming

end

/- Exact source component draft-dec30-exact-whole-original-marked-planar-rim-and-finite-book-fill-transfer-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A faithfully marked finite-affine drawing of the entire boundary
of a compact original disk, with an exact planar segment-book image,
extends to a faithful finite-affine drawing of that very disk. The
actual target compact fill is regular closed and its interior is
preconnected. No extra orientation, convexity, or triangulation
hypothesis is placed on the target rim. -/
theorem every_exact_faithful_finite_affine_original_disk_rim_drawing_with_a_planar_segment_book_image_extends_to_a_whole_marked_faithful_finite_affine_disk_filling
 (K:Set RawCoordinatePair)(kc:IsCompact K):
 let D:=closedBall (0:RawCoordinatePair) 1
 ∀(F:C(D,RawCoordinatePair)),Function.Injective F → range F=K → HasFiniteAffineReadings D F → 
  (∀x:D,F x ∈ frontier K ↔ ‖x.val‖=1) → 
 ∀(B:C(↥(frontier K),RawCoordinatePair)),Function.Injective B → HasFiniteAffineReadings (frontier K) B → 
 ∀(S:Finset (RawCoordinatePair×RawCoordinatePair)),range B=normedMaterialSegmentBook S → 
 ∃L:Set RawCoordinatePair,IsCompact L ∧ closure (interior L)=L ∧ IsPreconnected (interior L) ∧ 
  frontier L=range B ∧ 
  ∃H:C(K,RawCoordinatePair),Function.Injective H ∧ HasFiniteAffineReadings K H ∧ range H=L ∧ 
   ∀x:K,∀h:x.val ∈ frontier K,H x=B ⟨x.val,h⟩:=by
 classical
 dsimp only
 let D:=closedBall (0:RawCoordinatePair) 1
 let R:=sphere (0:RawCoordinatePair) 1
 let inc:R → D:=fun x=>⟨x.val,sphere_subset_closedBall x.property⟩
 intro F fi fr ff mark B bi bf S book
 let P:C(R,RawCoordinatePair):=⟨fun x=>F (inc x),F.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
 have pr:range P=frontier K:=by
   ext y;constructor
   · rintro ⟨x,rfl⟩
     exact (mark (inc x)).mpr (mem_sphere_zero_iff_norm.mp x.property)
   · intro ym
     obtain ⟨x,xe⟩:=fr.symm.le (kc.isClosed.frontier_subset ym)
     have b:‖x.val‖=1:=(mark x).mp (xe.symm ▸ ym)
     exact ⟨⟨x.val,mem_sphere_zero_iff_norm.mpr b⟩,xe⟩
 have pi:Function.Injective P:=fi.comp (fun x y h=>Subtype.ext (congrArg (fun z:D=>z.val) h))
 let v:R → ↥(frontier K):=fun x=>⟨P x,pr.le (mem_range_self x)⟩
 have vi:Function.Injective v:=fun x y h=>pi (congrArg Subtype.val h)
 have vs:Function.Surjective v:=by
   intro x
   obtain ⟨u,ux⟩:=pr.symm.le x.property
   exact ⟨u,Subtype.ext ux⟩
 obtain ⟨C,cbi⟩:=the_actual_circle_has_one_faithful_continuous_complete_raw_square_rim_parametrization
 let γ:C(Circle,RawCoordinatePair):=⟨B ∘ v ∘ C,B.continuous.comp (((P.continuous.subtype_mk _)).comp C.continuous)⟩
 have γi:Function.Injective γ:=bi.comp (vi.comp cbi.1)
 have γr:range γ=range B:=by
   change range (B ∘ v ∘ C)=range B
   rw [←Function.comp_assoc, cbi.2.range_comp (B ∘ v),vs.range_comp B]
 obtain ⟨L,lc,_,_,lr,lb,G,gi,gr,gm,n,Q,A,cov,qc,on⟩:=
   every_faithfully_embedded_raw_plane_circle_with_an_exact_geometric_segment_book_has_one_compact_regular_connected_exact_marked_finite_affine_disk_filling γ γi S (γr.trans book)
 have gf:HasFiniteAffineReadings D G:=⟨n,Q,A,cov,qc,on⟩
 let Qr:C(R,RawCoordinatePair):=⟨fun x=>G (inc x),G.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
 have qr:range Qr=frontier L:=by
   ext y;constructor
   · rintro ⟨x,rfl⟩;exact (gm (inc x)).mpr (mem_sphere_zero_iff_norm.mp x.property)
   · intro ym
     obtain ⟨x,xe⟩:=gr.symm.le (lc.isClosed.frontier_subset ym)
     have b:‖x.val‖=1:=(gm x).mp (xe.symm ▸ ym)
     exact ⟨⟨x.val,mem_sphere_zero_iff_norm.mpr b⟩,xe⟩
 have lb':frontier L=range B:=lb.trans γr
 let j:range P → ↥(frontier K):=fun x=>⟨x.val,pr.le x.property⟩
 have ji:Function.Injective j:=fun x y eq=>Subtype.ext (congrArg (fun z:↥(frontier K)=>z.val) eq)
 have js:Function.Surjective j:=by intro x;exact ⟨⟨x.val,pr.symm.le x.property⟩,Subtype.ext rfl⟩
 let M:C(range P,RawCoordinatePair):=⟨B ∘ j,B.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
 have mf:HasFiniteAffineReadings (range P) M:=by
   obtain ⟨m,U,T,uc,ucl,uon⟩:=bf
   exact ⟨m,U,T,pr.trans uc,ucl,fun i x xm=>uon i (j x) xm⟩
 have mr:range M=range Qr:=by
   change range (B ∘ j)=range Qr
   rw [js.range_comp B,qr,lb']
 obtain ⟨T,ti,tr,tf,readExact⟩:=every_faithful_finite_affine_marked_disk_boundary_bijection_extends_to_a_whole_exact_marked_finite_affine_disk_bijection F G fi gi ff gf M (bi.comp ji) mr mf
 let w:K → range F:=fun x=>⟨x.val,fr.symm.le x.property⟩
 have wi:Function.Injective w:=fun x y eq=>Subtype.ext (congrArg (fun z:range F=>z.val) eq)
 have ws:Function.Surjective w:=by intro x;exact ⟨⟨x.val,fr.le x.property⟩,Subtype.ext rfl⟩
 let H:C(K,RawCoordinatePair):=⟨T ∘ w,T.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
 have hf:HasFiniteAffineReadings K H:=by
   obtain ⟨m,U,A,uc,ucl,uon⟩:=tf
   exact ⟨m,U,A,fr.symm.trans uc,ucl,fun i x xm=>uon i (w x) xm⟩
 have hr:range H=L:=by
   change range (T ∘ w)=L
   rw [ws.range_comp T,tr,gr]
 let I:=ball (0:RawCoordinatePair) 1
 let u:I → D:=fun x=>⟨x.val,ball_subset_closedBall x.property⟩
 have ur:range (G ∘ u)=interior L:=by
   ext y;constructor
   · rintro ⟨x,rfl⟩
     have mem:G (u x) ∈ L:=gr.le (mem_range_self (u x))
     by_contra no
     have fb:G (u x) ∈ frontier L:=⟨subset_closure mem,no⟩
     exact (ne_of_lt (mem_ball_zero_iff.mp x.property)) ((gm (u x)).mp fb)
   · intro ym
     obtain ⟨x,xe⟩:=gr.symm.le (interior_subset ym)
     have xp:‖x.val‖ < 1:=(mem_closedBall_zero_iff.mp x.property).lt_of_ne (by intro eq;exact ((gm x).mpr eq).2 (xe.symm ▸ ym))
     exact ⟨⟨x.val,mem_ball_zero_iff.mpr xp⟩,xe⟩
 have ip:IsPreconnected (interior L):=by
   rw [←ur]
   letI:PreconnectedSpace I:=isPreconnected_iff_preconnectedSpace.mp ((convex_ball (0:RawCoordinatePair) 1).isPreconnected)
   exact isPreconnected_range (G.continuous.comp (continuous_subtype_val.subtype_mk _))
 refine ⟨L,lc,lr,ip,lb',H,ti.comp wi,hf,hr,?_⟩
 intro x xm
 obtain ⟨z,zx⟩:=pr.symm.le xm
 have eq:w x=(⟨F (inc z),mem_range_self (inc z)⟩:range F):=Subtype.ext zx.symm
 change T (w x)=B ⟨x.val,xm⟩
 rw [eq,readExact z]
 exact congrArg B (Subtype.ext zx)
end
end GenuineControlledDiskTaming

end

/- Exact source component draft-dec30-exact-marked-planar-fill-network-separation-and-whole-patch-assembly-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Finite marked disk patches with exact independently filled rims
assemble to one globally faithful finite-affine drawing of the
actual original stock if the entire target drawn network survives
deletion of each particular rim in one connected set having an
exterior witness. A far witness may be verified by the actual
coordinate-rim maximum bound, with no winding-number assumptions.
All marks retain their very same original material labels. -/
theorem every_exact_finite_marked_planar_disk_patch_family_with_connected_exposed_rim_deletions_and_one_far_witness_per_rim_assembles_faithfully_without_hidden_overlap
 {I:Type*}[Fintype I](K N:Set RawCoordinatePair)(P:I → Set RawCoordinatePair)
 (cov:K=⋃i,P i)(pc:∀i,IsClosed (P i))
 (inter:∀i j,i ≠ j → P i∩P j ⊆ frontier (P i)∩frontier (P j))
 (rimSub:∀i,frontier (P i) ⊆ N)
 (g:C(K,RawCoordinatePair))(F:C(N,RawCoordinatePair))(fi:Function.Injective F)
 (H:∀i,C(P i,RawCoordinatePair))(hi:∀i,Function.Injective (H i))(hf:∀i,HasFiniteAffineReadings (P i) (H i))
 (L:I → Set RawCoordinatePair)(lc:∀i,IsCompact (L i))(lr:∀i,closure (interior (L i))=L i)
 (lp:∀i,IsPreconnected (interior (L i)))(hr:∀i,range (H i)=L i)
 (marks:∀i,∀x:P i,∀h:x.val ∈ frontier (P i),H i x=F ⟨x.val,rimSub i h⟩)
 (rim:∀i,frontier (L i)=F '' (Subtype.val ⁻¹' frontier (P i)))
 (surv:∀i,IsPreconnected (range F\frontier (L i)))
 (edge:∀i j,i ≠ j → (frontier (L j)\frontier (L i)).Nonempty)
 (c:I → RawCoordinatePair)(ρ ε:ℝ)(rn:0 ≤ ρ)
 (nearRim:∀i,frontier (L i) ⊆ closedBall (c i) ρ)
 (exposed:∀i,∃x:N,ρ < dist (F x) (c i))
 (nearOld:∀i,∀x:K,x.val ∈ P i → dist (g x) (c i) ≤ ρ)
 (bound:2*ρ ≤ ε):
 ∃G:C(K,RawCoordinatePair),Function.Injective G ∧ HasFiniteAffineReadings K G ∧ 
  range G=⋃i,L i ∧ (∀i,∀x:P i,∀z:K,x.val=z.val → G z=H i x) ∧ 
  ∀x:K,dist (G x) (g x) ≤ ε:=by
 classical
 let B (i:I):Set RawCoordinatePair:=frontier (L i)
 let U (i:I):Set RawCoordinatePair:=interior (L i)
 let V (i:I):Set RawCoordinatePair:=(L i)ᶜ
 have diskBound(i:I):L i ⊆ closedBall (c i) ρ:=
   every_compact_raw_planar_region_whose_actual_rim_lies_in_an_arbitrary_translated_closed_square_has_the_entire_region_in_that_square (L i) (lc i) (c i) ρ rn (nearRim i)
 have net(i:I):B i ⊆ range F:=by
   intro x xm
   obtain ⟨y,_,rfl⟩:=(rim i).le xm
   exact mem_range_self y
 have uo(i:I):IsOpen (U i):=isOpen_interior
 have vo(i:I):IsOpen (V i):=(lc i).isClosed.isOpen_compl
 have du(i:I):Disjoint (U i) (V i):=Set.disjoint_left.mpr fun x xu xv=>xv (interior_subset xu)
 have cl(i:I):closure (U i)=U i∪B i:=by
   rw [show closure (U i)=L i from lr i]
   ext x;constructor
   · intro xm
     by_cases h:x ∈ U i
     · exact Or.inl h
     · exact Or.inr ⟨subset_closure xm,h⟩
   · rintro (h|h)
     · exact interior_subset h
     · exact (lc i).isClosed.frontier_subset h
 have split(i:I):U i∪V i=(B i)ᶜ:=by
   ext x;constructor
   · rintro (h|h) b
     · exact b.2 h
     · exact h ((lc i).isClosed.frontier_subset b)
   · intro h
     by_cases m:x ∈ L i
     · exact Or.inl (by by_contra no;exact h ⟨subset_closure m,no⟩)
     · exact Or.inr m
 have witness(i:I):((range F\B i)∩V i).Nonempty:=by
   obtain ⟨x,h⟩:=exposed i
   have outside:F x ∉ L i:=fun m=>h.not_ge (diskBound i m)
   exact ⟨F x,⟨mem_range_self x,fun m=>outside ((lc i).isClosed.frontier_subset m)⟩,outside⟩
 -- Genuine original network separation: this is the same exposed-rim
 -- deletion argument as the previously verified Dec29 theorem, now
 -- explicitly coupled to the finite-affine patch assembly below.
 have outside(i:I):range F\B i ⊆ V i:=by
   apply (surv i).subset_right_of_subset_union (uo i) (vo i) (du i) _ (witness i)
   rw [split];exact fun _ h=>h.2
 have noRim(i:I):Disjoint (U i) (B i):=by
   refine Set.disjoint_left.mpr fun x xu xb=>?_
   have m:x ∈ U i∪V i:=Or.inl xu
   rw [split] at m
   exact m xb
 have allRim(i j:I):Disjoint (U i) (B j):=by
   refine Set.disjoint_left.mpr fun x xu xb=>?_
   by_cases here:x ∈ B i
   · exact Set.disjoint_left.mp (noRim i) xu here
   · exact Set.disjoint_left.mp (du i) xu (outside i ⟨net j xb,here⟩)
 have other(i j:I)(ij:i ≠ j):U j ⊆ V i:=by
   obtain ⟨x,xb,noti⟩:=edge i j ij
   have xv:=outside i ⟨net j xb,noti⟩
   have xc:x ∈ closure (U j):=by rw [cl];exact Or.inr xb
   have hit:((V i)∩U j).Nonempty:=mem_closure_iff_nhds.mp xc _ ((vo i).mem_nhds xv)
   apply (lp j).subset_right_of_subset_union (uo i) (vo i) (du i) _ (by rwa [inter_comm])
   rw [split];exact fun x hj hb=>Set.disjoint_left.mp (allRim j i) hj hb
 have overlap(i j:I)(ij:i ≠ j):L i∩L j=B i∩B j:=by
   have l(i:I):L i=U i∪B i:=(lr i).symm.trans (cl i)
   rw [l i,l j]
   ext x;constructor
   · rintro ⟨xu|xb,yu|yb⟩
     · exact (Set.disjoint_left.mp (du i) xu (other i j ij yu)).elim
     · exact (Set.disjoint_left.mp (allRim i j) xu yb).elim
     · exact (Set.disjoint_left.mp (allRim j i) yu xb).elim
     · exact ⟨xb,yb⟩
   · rintro ⟨xb,yb⟩;exact ⟨Or.inr xb,Or.inr yb⟩
 have agree(i j:I)(x:P i)(y:P j)(eq:x.val=y.val):H i x=H j y:=by
   by_cases h:i=j
   · subst j;exact congrArg (H i) (Subtype.ext eq)
   · have on:=inter i j h ⟨x.property,eq.symm ▸ y.property⟩
     rw [marks i x on.1,marks j y (eq ▸ on.2)]
     exact congrArg F (Subtype.ext eq)
 have label(i:I)(x:P i)(h:H i x ∈ B i):x.val ∈ frontier (P i) ∧ ∃r:N,x.val=r.val ∧ H i x=F r:=by
   obtain ⟨r,rm,re⟩:=(rim i).le h
   have rb:r.val ∈ frontier (P i):=rm
   let y:P i:=⟨r.val,(pc i).frontier_subset rb⟩
   have eq:H i y=H i x:=(marks i y rb).trans re
   have xy:y=x:=hi i eq
   exact ⟨xy ▸ rb,r,(congrArg Subtype.val xy).symm,re.symm⟩
 have sep(i j:I)(ne:i ≠ j)(x:P i)(y:P j)(eq:H i x=H j y):x.val=y.val:=by
   have hit:= (overlap i j ne).le ⟨(hr i).le (mem_range_self x),eq.symm ▸ (hr j).le (mem_range_self y)⟩
   obtain ⟨_,u,xu,fu⟩:=label i x hit.1
   obtain ⟨_,v,yv,fv⟩:=label j y (eq ▸ hit.2)
   have same:u=v:=fi (fu.symm.trans (eq.trans fv))
   rw [xu,yv,same]
 have small(i:I)(x:P i)(z:K)(eq:x.val=z.val):dist (H i x) (g z) ≤ ε:=by
   have b1:dist (H i x) (c i) ≤ ρ:=diskBound i ((hr i).le (mem_range_self x))
   have b2:dist (g z) (c i) ≤ ρ:=nearOld i z (eq ▸ x.property)
   calc
    _  ≤  dist (H i x) (c i)+dist (c i) (g z):=dist_triangle _ _ _
    _  ≤  2*ρ:=by rw [dist_comm (c i) (g z)];linarith
    _  ≤  ε:=bound
 obtain ⟨G,gi,gf,gm,gr,gn⟩:=
   every_finite_closed_compatible_faithful_finite_affine_patch_family_with_exact_cross_patch_shared_labels_gives_one_whole_faithful_finite_affine_drawing K g P cov pc H hf hi agree sep ε small
 refine ⟨G,gi,gf,?_,gm,gn⟩
 rw [gr]
 exact congrArg (fun A:I → Set RawCoordinatePair=>⋃i,A i) (funext hr)
end
end GenuineControlledDiskTaming

end

/- Exact source component draft-dec30-exact-faithful-network-drawing-transports-original-label-preconnected-deletion-and-private-rim-witness-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Faithful continuous reading transports the preconnected
geometric exposed-rim deletion exactly, without requiring that
any ambient extension of the network drawing is known. -/
theorem every_faithful_continuous_network_drawing_transports_preconnected_original_label_deletion_to_its_exact_target_image_deletion
 {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
 (N R:Set X)(F:C(N,Y))(fi:Function.Injective F)(pc:IsPreconnected (N\R)):
 IsPreconnected (range F\(F '' (Subtype.val ⁻¹' R))):=by
 let A:=N\R
 let v:A → N:=fun x=>⟨x.val,x.property.1⟩
 have ve:range (F ∘ v)=range F\(F '' (Subtype.val ⁻¹' R)):=by
   ext y;constructor
   · rintro ⟨x,rfl⟩
     refine ⟨mem_range_self (v x),?_⟩
     rintro ⟨z,zm,eq⟩
     exact x.property.2 ((congrArg Subtype.val (fi eq)) ▸ zm)
   · rintro ⟨⟨x,rfl⟩,h⟩
     have no:x.val ∉ R:=fun m=>h ⟨x,m,rfl⟩
     exact ⟨⟨x.val,x.property,no⟩,rfl⟩
 rw [←ve]
 letI:PreconnectedSpace A:=isPreconnected_iff_preconnectedSpace.mp pc
 exact isPreconnected_range (F.continuous.comp (continuous_subtype_val.subtype_mk _))

/-- The same faithful reading transports actual private named
source points to private target points in two marked rim images. -/
theorem every_faithful_continuous_network_drawing_preserves_a_private_original_label_between_two_exact_target_marked_rim_images
 {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
 (N R S:Set X)(F:C(N,Y))(fi:Function.Injective F)
 (sub:S ⊆ N)(h:(S\R).Nonempty):
 ((F '' (Subtype.val ⁻¹' S))\(F '' (Subtype.val ⁻¹' R))).Nonempty:=by
 obtain ⟨x,xs,xr⟩:=h
 let z:N:=⟨x,sub xs⟩
 refine ⟨F z,⟨z,xs,rfl⟩,?_⟩
 rintro ⟨w,wm,eq⟩
 have he:w.val=x:=congrArg (fun z:N=>z.val) (fi eq)
 exact xr (he ▸ wm)

end
end GenuineControlledDiskTaming

end



end

/- Source component Dec30ExactActualGridTriangleMarkedNetworkRimAndPolygonBookWholeFiniteAffineFillV3; verified SHA256 6690b6d5a9785d7179d8441b4dfbdd788ac45bdfd667b084c23f683bf5f5fa4f. -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Each original grid triangle has its whole old labelled rim
drawn by the actual faithful finite-affine network approximation.
The true target edge segment books therefore give an exact
marked finite-affine filling of that original material triangle:
the original labels on every edge are unchanged by extension. -/
theorem every_exact_faithful_finite_affine_grid_network_drawing_with_its_actual_polygonal_edge_books_gives_each_labelled_grid_face_one_whole_marked_faithful_finite_affine_planar_filling
 {N:ℕ}(F:C(rawGridFullNetwork N,RawCoordinatePair))(fi:Function.Injective F)
 (ff:HasFiniteAffineReadings (rawGridFullNetwork N) F)
 (n:RawGridEdge N → ℕ)(w:∀e,Fin (n e+1) → RawCoordinatePair):
 let Q (e:RawGridEdge N):Set RawCoordinatePair:=segment ℝ (rawGridVertexPoint (rawGridEdgeStart e)) (rawGridVertexPoint (rawGridEdgeFinish e))
 let T (e:RawGridEdge N):Set RawCoordinatePair:=⋃k:Fin (n e),segment ℝ (w e k.castSucc) (w e k.succ)
 (∀e,∀x:rawGridFullNetwork N,x.val ∈ Q e → F x ∈ T e) → 
 (∀e,∀z ∈ T e,∃x:rawGridFullNetwork N,x.val ∈ Q e ∧ F x=z) → 
 ∀f:RawGridFace N,
 let P:=rawGridFaceRegion f
 ∃L:Set RawCoordinatePair,IsCompact L ∧ closure (interior L)=L ∧ IsPreconnected (interior L) ∧ 
  frontier L=F '' (Subtype.val ⁻¹' frontier P) ∧ 
  ∃H:C(P,RawCoordinatePair),Function.Injective H ∧ HasFiniteAffineReadings P H ∧ range H=L ∧ 
   ∀x:P,∀z:rawGridFullNetwork N,x.val ∈ frontier P → x.val=z.val → H x=F z:=by
 classical
 dsimp only
 let Q (e:RawGridEdge N):Set RawCoordinatePair:=segment ℝ (rawGridVertexPoint (rawGridEdgeStart e)) (rawGridVertexPoint (rawGridEdgeFinish e))
 let T (e:RawGridEdge N):Set RawCoordinatePair:=⋃k:Fin (n e),segment ℝ (w e k.castSucc) (w e k.succ)
 intro inEdge outEdge f
 let P:=rawGridFaceRegion f
 let D:=closedBall (0:RawCoordinatePair) 1
 obtain ⟨rim,A,ai,ar,am,af⟩:=
   every_actual_raw_grid_triangular_face_has_an_exact_three_edge_frontier_and_one_faithful_marked_finite_affine_centered_square_disk_chart f
 have rim':frontier P=⋃k:Fin 3,Q (rawGridFaceEdge f k):=rim
 have pc:IsCompact P:=by
   change IsCompact (rawGridFaceRegion f)
   rw [←ar]
   letI:CompactSpace D:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
   exact isCompact_range A.continuous
 let sub:frontier P ⊆ rawGridFullNetwork N:=by
   intro x xm
   obtain ⟨k,km⟩:=mem_iUnion.mp (rim'.le xm)
   exact Or.inr (mem_iUnion.mpr ⟨rawGridFaceEdge f k,km⟩)
 let v:↥(frontier P) →  rawGridFullNetwork N:=fun x=>⟨x.val,sub x.property⟩
 let B:C(↥(frontier P),RawCoordinatePair):=⟨F ∘ v,F.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
 have bi:Function.Injective B:=fi.comp (fun x y eq=>Subtype.ext (congrArg (fun z:rawGridFullNetwork N=>z.val) eq))
 have qc(k:Fin 3):IsClosed (Q (rawGridFaceEdge f k)) ∧ Convex ℝ (Q (rawGridFaceEdge f k)):=by
   refine ⟨?_,convex_segment _ _⟩
   change IsClosed (segment ℝ _ _)
   rw [segment_eq_image_lineMap]
   exact (isCompact_Icc.image ((AffineMap.lineMap (k:=ℝ) _ _).continuous_of_finiteDimensional)).isClosed
 have bf:HasFiniteAffineReadings (frontier P) B:=
   finite_affine_readings_restrict_to_any_actual_finite_closed_convex_subregion_book (rawGridFullNetwork N) (frontier P) sub F ff
    3 (fun k=>Q (rawGridFaceEdge f k)) rim' qc
 have br:range B=⋃k:Fin 3,T (rawGridFaceEdge f k):=by
   ext y;constructor
   · rintro ⟨x,rfl⟩
     obtain ⟨k,h⟩:=mem_iUnion.mp (rim'.le x.property)
     exact mem_iUnion.mpr ⟨k,inEdge _ (v x) h⟩
   · intro h
     obtain ⟨k,km⟩:=mem_iUnion.mp h
     obtain ⟨x,xm,xe⟩:=outEdge (rawGridFaceEdge f k) y km
     have xb:x.val ∈ frontier P:=rim'.symm.le (mem_iUnion.mpr ⟨k,xm⟩)
     exact ⟨⟨x.val,xb⟩,xe⟩
 let S:Finset (RawCoordinatePair×RawCoordinatePair):=
    Finset.univ.biUnion (fun k:Fin 3=>
     let e:=rawGridFaceEdge f k
     Finset.univ.image (fun i:Fin (n e)=>(w e i.castSucc,w e i.succ)))
 have book:range B=normedMaterialSegmentBook S:=by
   rw [br]
   ext y;constructor
   · intro h
     obtain ⟨k,u⟩:=mem_iUnion.mp h
     obtain ⟨i,im⟩:=mem_iUnion.mp u
     let e:=rawGridFaceEdge f k
     let z:RawCoordinatePair×RawCoordinatePair:=(w e i.castSucc,w e i.succ)
     have zm:z ∈ S:=Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
     exact mem_iUnion.mpr ⟨⟨z,zm⟩,im⟩
   · intro h
     obtain ⟨z,zm⟩:=mem_iUnion.mp h
     obtain ⟨k,_,km⟩:=Finset.mem_biUnion.mp z.property
     obtain ⟨i,_,eq⟩:=Finset.mem_image.mp km
     apply mem_iUnion.mpr
     refine ⟨k,mem_iUnion.mpr ⟨i,?_⟩⟩
     rw [←eq] at zm
     exact zm
 have bm:range B=F '' (Subtype.val ⁻¹' frontier P):=by
   ext y;constructor
   · rintro ⟨x,rfl⟩
     exact ⟨v x,x.property,rfl⟩
   · rintro ⟨x,xm,rfl⟩
     exact ⟨⟨x.val,xm⟩,rfl⟩
 have am':∀x:D,A x ∈ frontier P ↔ ‖x.val‖=1:=by
   intro x
   rw [am x,show frontier D=sphere (0:RawCoordinatePair) 1 from frontier_closedBall _ one_ne_zero]
   exact mem_sphere_zero_iff_norm
 obtain ⟨L,lc,lr,lp,lb,H,hi,hf,hr,hm⟩:=
   every_exact_faithful_finite_affine_original_disk_rim_drawing_with_a_planar_segment_book_image_extends_to_a_whole_marked_faithful_finite_affine_disk_filling
     P pc A ai ar af am' B bi bf S book
 refine ⟨L,lc,lr,lp,lb.trans bm,H,hi,hf,hr,?_⟩
 intro x z xm eq
 rw [hm x xm]
 exact congrArg F (Subtype.ext eq)
end
end GenuineControlledDiskTaming



end

/- Source component Dec30ExactSelectedInteriorGridFaceMarkedFillGlobalFaithfulStockAssemblyV2; verified SHA256 070e835d8ccb865535674b7f04ca58c0a2f9a2d4ab58f769dc50a888d82feb3c. -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- All selected strictly interior material-grid triangles can be
filled globally faithfully using a single actual polygonalized
network. There are no hidden overlaps between filled target faces:
the full original grid (including the outer cells) supplies the
connected rim-deletion test, and the prescribed far original
network label supplies exterior witnesses. -/
theorem every_exact_faithful_finite_affine_polygonalized_full_grid_network_with_small_selected_interior_face_rims_gives_one_whole_faithful_finite_affine_original_stock_drawing
 {N:ℕ}{I:Type*}[Fintype I](f:I → RawGridFace N)(fi:Function.Injective f)
 (strict:∀i,0 < (f i).1.1.val ∧ 0 < (f i).1.2.val ∧ (f i).1.1.val+1 < N ∧ (f i).1.2.val+1 < N)
 (K:Set RawCoordinatePair)(cov:K=⋃i,rawGridFaceRegion (f i))
 (g:C(K,RawCoordinatePair))
 (F:C(rawGridFullNetwork N,RawCoordinatePair))(faith:Function.Injective F)(ff:HasFiniteAffineReadings (rawGridFullNetwork N) F)
 (n:RawGridEdge N → ℕ)(w:∀e,Fin (n e+1) → RawCoordinatePair):
 let Q (e:RawGridEdge N):Set RawCoordinatePair:=segment ℝ (rawGridVertexPoint (rawGridEdgeStart e)) (rawGridVertexPoint (rawGridEdgeFinish e))
 let T (e:RawGridEdge N):Set RawCoordinatePair:=⋃k:Fin (n e),segment ℝ (w e k.castSucc) (w e k.succ)
 (∀e,∀x:rawGridFullNetwork N,x.val ∈ Q e → F x ∈ T e) → 
 (∀e,∀z ∈ T e,∃x:rawGridFullNetwork N,x.val ∈ Q e ∧ F x=z) → 
 ∀(c:I → RawCoordinatePair)(ρ ε:ℝ),0 ≤ ρ → 2*ρ ≤ ε → 
 (∀i,∀x:rawGridFullNetwork N,x.val ∈ frontier (rawGridFaceRegion (f i)) → dist (F x) (c i) ≤ ρ) → 
 (∀i,∃x:rawGridFullNetwork N,ρ < dist (F x) (c i)) → 
 (∀i,∀x:K,x.val ∈ rawGridFaceRegion (f i) → dist (g x) (c i) ≤ ρ) → 
 ∃G:C(K,RawCoordinatePair),Function.Injective G ∧ HasFiniteAffineReadings K G ∧ 
  (∀i,∀x:rawGridFullNetwork N,∀z:K,x.val ∈ frontier (rawGridFaceRegion (f i)) → x.val=z.val → G z=F x) ∧ 
  ∀x:K,dist (G x) (g x) ≤ ε:=by
 classical
 dsimp only
 intro inEdge outEdge c ρ ε rn bound nearRim exposed nearOld
 let P (i:I):Set RawCoordinatePair:=rawGridFaceRegion (f i)
 let M:=rawGridFullNetwork N
 have pc(i:I):IsClosed (P i):=(actual_closed_grid_face_is_closed_convex_and_its_interior_has_strict_grid_box_and_diagonal_inequalities (f i)).1
 have sourceOverlap(i j:I)(ne:i ≠ j):P i∩P j ⊆ frontier (P i)∩frontier (P j):=
   (any_two_distinct_actual_closed_grid_triangular_faces_can_meet_only_on_their_both_actual_material_frontiers (f i) (f j) (fun h=>ne (fi h))).le
 have sub(i:I):frontier (P i) ⊆ M:=by
   intro x xm
   have rim:frontier (P i)=⋃k:Fin 3,segment ℝ (rawGridVertexPoint (rawGridEdgeStart (rawGridFaceEdge (f i) k))) (rawGridVertexPoint (rawGridEdgeFinish (rawGridFaceEdge (f i) k))):=
     (every_actual_raw_grid_triangular_face_has_an_exact_three_edge_frontier_and_one_faithful_marked_finite_affine_centered_square_disk_chart (f i)).1
   obtain ⟨k,km⟩:=mem_iUnion.mp (rim.le xm)
   exact Or.inr (mem_iUnion.mpr ⟨rawGridFaceEdge (f i) k,km⟩)
 have fill(i:I):∃L:Set RawCoordinatePair,IsCompact L ∧ closure (interior L)=L ∧ IsPreconnected (interior L) ∧ 
   frontier L=F '' (Subtype.val ⁻¹' frontier (P i)) ∧ 
   ∃H:C(P i,RawCoordinatePair),Function.Injective H ∧ HasFiniteAffineReadings (P i) H ∧ range H=L ∧ 
    ∀x:P i,∀z:M,x.val ∈ frontier (P i) → x.val=z.val → H x=F z:=
   every_exact_faithful_finite_affine_grid_network_drawing_with_its_actual_polygonal_edge_books_gives_each_labelled_grid_face_one_whole_marked_faithful_finite_affine_planar_filling F faith ff n w inEdge outEdge (f i)
 choose L lc lr lp lb H hi hf hr hm using fill
 have marks(i:I)(x:P i)(xm:x.val ∈ frontier (P i)):H i x=F ⟨x.val,sub i xm⟩:=hm i x _ xm rfl
 have surv(i:I):IsPreconnected (range F\frontier (L i)):=by
   rw [lb i]
   exact every_faithful_continuous_network_drawing_transports_preconnected_original_label_deletion_to_its_exact_target_image_deletion
     M (frontier (P i)) F faith (every_actual_finite_raw_grid_network_remains_preconnected_after_deleting_one_strictly_interior_closed_triangles_entire_frontier
      (f i) (strict i).1 (strict i).2.1 (strict i).2.2.1 (strict i).2.2.2)
 have edge(i j:I)(ne:i ≠ j):(frontier (L j)\frontier (L i)).Nonempty:=by
   obtain ⟨v,h⟩:=every_two_distinct_actual_grid_face_frontiers_have_a_private_original_vertex_on_each_rim (f i) (f j) (fun eq=>ne (fi eq))
   rw [lb i,lb j]
   exact every_faithful_continuous_network_drawing_preserves_a_private_original_label_between_two_exact_target_marked_rim_images
     M (frontier (P i)) (frontier (P j)) F faith (sub j) ⟨rawGridVertexPoint v,h⟩
 have rimBall(i:I):frontier (L i) ⊆ closedBall (c i) ρ:=by
   intro x xm
   obtain ⟨z,zm,rfl⟩:=(lb i).le xm
   exact nearRim i z zm
 obtain ⟨G,gi,gf,gr,gm,gn⟩:=
   every_exact_finite_marked_planar_disk_patch_family_with_connected_exposed_rim_deletions_and_one_far_witness_per_rim_assembles_faithfully_without_hidden_overlap
     K M P cov pc sourceOverlap sub g F faith H hi hf L lc lr lp hr marks lb surv edge c ρ ε rn rimBall exposed nearOld bound
 refine ⟨G,gi,gf,?_,gn⟩
 intro i x z xm eq
 let y:P i:=⟨x.val,(pc i).frontier_subset xm⟩
 exact (gm i y z eq).trans (hm i y x xm rfl)
end
end GenuineControlledDiskTaming


end

/- Source component Dec30WholePlaneFaithfulContinuousDrawingsHaveFaithfulFiniteAffineAllOriginalSquareLabelApproximationsV4; verified SHA256 33425e3ce17cde601a40c14e94936cb038e1cc209332a09df284a3ef71d64690. -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Uniform finite-affine faithful approximation of every continuous
faithful whole-plane drawing, on the actual unit material square.
A larger square is subdivided into the exact raw integer grid, all
edges are simultaneously polygonalized with exact labels, and its
central third is filled. Every selected face is strictly interior
to the whole drawn graph, so genuine connected rim-deletion witnesses
rule out every hidden overlap. The approximation concerns the entire
original label drawing, not only its image. -/
theorem every_faithful_continuous_whole_raw_plane_drawing_has_arbitrarily_close_faithful_finite_affine_original_label_approximations_on_the_actual_centered_square
 (H:C(RawCoordinatePair,RawCoordinatePair))(Hi:Function.Injective H)(ε:ℝ)(ep:0 < ε):
 let D:=closedBall (0:RawCoordinatePair) 1
 ∃G:C(D,RawCoordinatePair),Function.Injective G ∧ HasFiniteAffineReadings D G ∧ 
  ∀x:D,dist (G x) (H x.val) < ε:=by
 classical
 dsimp only
 let D:=closedBall (0:RawCoordinatePair) 1
 let X:RawCoordinatePair:=(-3,-3)
 let Y:RawCoordinatePair:=(3,3)
 let far:=dist (H X) (H Y)
 have farp:0 < far:=dist_pos.mpr (fun e=>by have k:=congrArg Prod.fst (Hi e);norm_num [X,Y] at k)
 let δ:=min (ε/8) (far/8)
 have dp:0 < δ:=lt_min (by positivity) (by positivity)
 have de:δ ≤ ε/8:=min_le_left _ _
 have df:δ ≤ far/8:=min_le_right _ _
 have uc:UniformContinuousOn H (closedBall (0:RawCoordinatePair) 3):=
   (isCompact_closedBall _ _).uniformContinuousOn_of_continuous H.continuous.continuousOn
 obtain ⟨η,ηp,control⟩:=Metric.uniformContinuousOn_iff.mp uc δ dp
 obtain ⟨m,hm⟩:=exists_nat_gt (max (2/η) 2)
 have mp:0 < (m:ℝ):=by linarith [le_max_right (2/η) 2]
 have m2:2 < m:=by exact_mod_cast (show (2:ℝ) < m from (le_max_right _ _).trans_lt hm)
 have mn:(m:ℝ) ≠ 0:=mp.ne'
 have small:2/(m:ℝ) < η:=by
   have h:2/η < (m:ℝ):=(le_max_left _ _).trans_lt hm
   have q:2 < (m:ℝ)*η:=(div_lt_iff₀ ηp).mp h
   exact (div_lt_iff₀ mp).mpr (by linarith)
 let N:=3*m
 have np:0 < N:=by dsimp [N];omega
 let A:RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair:=(2/(m:ℝ)) • AffineMap.id ℝ RawCoordinatePair+AffineMap.const ℝ RawCoordinatePair X
 let B:RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair:=((m:ℝ)/2) • AffineMap.id ℝ RawCoordinatePair+
   AffineMap.const ℝ RawCoordinatePair ((3*(m:ℝ)/2,3*(m:ℝ)/2):RawCoordinatePair)
 have av(x:RawCoordinatePair):A x=(2/(m:ℝ)*x.1-3,2/(m:ℝ)*x.2-3):=by
   apply Prod.ext <;>simp [A,X,smul_eq_mul] <;>ring
 have bv(x:RawCoordinatePair):B x=((m:ℝ)/2*(x.1+3),(m:ℝ)/2*(x.2+3)):=by
   apply Prod.ext <;>simp [B,smul_eq_mul] <;>ring
 have ab(x:RawCoordinatePair):A (B x)=x:=by
   rw [av,bv];apply Prod.ext <;>dsimp <;>field_simp <;>ring
 have ba(x:RawCoordinatePair):B (A x)=x:=by
   rw [bv,av];apply Prod.ext <;>dsimp <;>field_simp <;>ring
 have ai:Function.Injective A:=fun x y eq=>by simpa only [ba] using congrArg B eq
 have bi:Function.Injective B:=fun x y eq=>by simpa only [ab] using congrArg A eq
 have box(x:RawCoordinatePair)(xm:x ∈ rawGridOuterBox N):A x ∈ closedBall (0:RawCoordinatePair) 3:=by
   have s:0 < 2/(m:ℝ):=by positivity
   have e:2/(m:ℝ)*(N:ℝ)=6:=by dsimp [N];push_cast;field_simp [mn] <;>ring
   have px:0 ≤ x.1:=xm.1
   have qx:x.1 ≤ (N:ℝ):=xm.2.1
   have py:0 ≤ x.2:=xm.2.2.1
   have qy:x.2 ≤ (N:ℝ):=xm.2.2.2
   have xx:=mul_le_mul_of_nonneg_left qx s.le
   have yy:=mul_le_mul_of_nonneg_left qy s.le
   rw [e] at xx yy
   rw [av,mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
   exact ⟨⟨by linarith [mul_nonneg s.le px],by linarith⟩,⟨by linarith [mul_nonneg s.le py],by linarith⟩⟩
 have ad(x y:RawCoordinatePair):dist (A x) (A y)=(2/(m:ℝ))*dist x y:=by
   have eq:A x-A y=(2/(m:ℝ)) • (x-y):=by
     apply Prod.ext <;>simp [av,smul_eq_mul] <;>ring
   rw [dist_eq_norm,dist_eq_norm,eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity:0 < 2/(m:ℝ))]
 let h:C(RawCoordinatePair,RawCoordinatePair):=⟨H ∘ A,H.continuous.comp A.continuous_of_finiteDimensional⟩
 have hh:Function.Injective h:=Hi.comp ai
 have osc:∀x ∈ rawGridOuterBox N,∀y ∈ rawGridOuterBox N,dist x y ≤ 1 → dist (h x) (h y) ≤ δ:=by
   intro x xm y ym xy
   have k:dist (A x) (A y) < η:=by
     rw [ad]
     exact (mul_le_mul_of_nonneg_left xy (by positivity)).trans_lt (by simpa using small)
   exact (control (A x) (box x xm) (A y) (box y ym) k).le
 obtain ⟨n,w,F,fi,ff,fIn,fOut,fVertex,fNear⟩:=
   every_faithful_continuous_plane_drawing_has_a_whole_original_finite_grid_faithful_finite_affine_polygonal_approximation_with_exact_vertex_labels_and_quantitative_unit_edge_oscillation
      N np h hh δ δ dp osc
 let K:Set RawCoordinatePair:={z|(m:ℝ) ≤ z.1 ∧ z.1 ≤ (2*m:ℕ) ∧ (m:ℝ) ≤ z.2 ∧ z.2 ≤ (2*m:ℕ)}
 let I:Type:={f:RawGridFace N//m ≤ f.1.1.val ∧ f.1.1.val < 2*m ∧ m ≤ f.1.2.val ∧ f.1.2.val < 2*m}
 let f:I → RawGridFace N:=Subtype.val
 letI:Fintype I:=Fintype.ofFinite I
 have cov:K=⋃i:I,rawGridFaceRegion (f i):=
    actual_selected_closed_unit_grid_triangular_faces_exactly_cover_every_integer_subrectangle N m (2*m) m (2*m) (by omega) (by omega) (by dsimp [N];omega) (by dsimp [N];omega)
 have strict(i:I):0 < (f i).1.1.val ∧ 0 < (f i).1.2.val ∧ (f i).1.1.val+1 < N ∧ (f i).1.2.val+1 < N:=by
   obtain ⟨u,v,w,z⟩:=i.property
   change 0 < i.val.1.1.val ∧ 0 < i.val.1.2.val ∧ i.val.1.1.val+1 < 3*m ∧ i.val.1.2.val+1 < 3*m
   omega
 let anchor (i:I):RawGridVertex N:=rawGridEdgeStart (rawGridFaceEdge (f i) 2)
 let c (i:I):RawCoordinatePair:=h (rawGridVertexPoint (anchor i))
 let ρ:=3*δ
 have center(i:I):rawGridVertexPoint (anchor i) ∈ rawGridFaceRegion (f i):=by
   have b:rawGridVertexPoint (anchor i) ∈ frontier (rawGridFaceRegion (f i)):=
     (an_actual_grid_vertex_lies_on_the_true_frontier_of_an_actual_grid_face_if_and_only_if_it_is_one_of_its_three_named_vertices (f i) (anchor i)).mpr
      ((every_actual_grid_face_vertex_label_is_an_exact_endpoint_of_one_of_its_three_original_edges (f i) (anchor i)).mpr ⟨2,Or.inl rfl⟩)
   exact (actual_closed_grid_face_is_closed_convex_and_its_interior_has_strict_grid_box_and_diagonal_inequalities (f i)).1.frontier_subset b
 have cellNear(i:I)(x:RawCoordinatePair)(xm:x ∈ rawGridFaceRegion (f i)):dist (h x) (c i) ≤ δ:=by
   have q:=every_actual_grid_face_has_diameter_at_most_one_and_is_contained_in_the_outer_grid_box (f i)
   exact osc x (q.1 xm) (rawGridVertexPoint (anchor i)) (q.1 (center i)) (q.2 x xm _ (center i))
 have rimNear(i:I)(x:rawGridFullNetwork N)(xm:x.val ∈ frontier (rawGridFaceRegion (f i))):dist (F x) (c i) ≤ ρ:=by
   have k:=cellNear i x.val ((actual_closed_grid_face_is_closed_convex_and_its_interior_has_strict_grid_box_and_diagonal_inequalities (f i)).1.frontier_subset xm)
   exact (dist_triangle (F x) (h x.val) (c i)).trans (by dsimp [ρ];linarith [fNear x])
 let v0:RawGridVertex N:=(0,0)
 let v1:RawGridVertex N:=(Fin.last N,Fin.last N)
 let z0:rawGridFullNetwork N:=⟨rawGridVertexPoint v0,Or.inl (mem_range_self v0)⟩
 let z1:rawGridFullNetwork N:=⟨rawGridVertexPoint v1,Or.inl (mem_range_self v1)⟩
 have zero:F z0=H X:=by
   rw [fVertex v0 z0 rfl]
   change H (A (rawGridVertexPoint v0))=H X
   apply congrArg H
   rw [av];apply Prod.ext <;>simp [v0,rawGridVertexPoint,X]
 have last:F z1=H Y:=by
   rw [fVertex v1 z1 rfl]
   change H (A (rawGridVertexPoint v1))=H Y
   apply congrArg H
   rw [av];apply Prod.ext <;>simp [v1,rawGridVertexPoint,Y,N] <;>field_simp <;>ring
 have exposed(i:I):∃x:rawGridFullNetwork N,ρ < dist (F x) (c i):=by
   by_contra! no
   have a:=no z0
   have b:=no z1
   have tri:=dist_triangle (F z0) (c i) (F z1)
   rw [zero,last,dist_comm (c i) (H Y)] at tri
   rw [zero] at a
   rw [last] at b
   change far ≤ dist (H X) (c i)+dist (H Y) (c i) at tri
   dsimp [ρ] at a b
   linarith
 let g:C(K,RawCoordinatePair):=⟨fun x=>h x.val,h.continuous.comp continuous_subtype_val⟩
 obtain ⟨J,ji,jf,_,jn⟩:=
   every_exact_faithful_finite_affine_polygonalized_full_grid_network_with_small_selected_interior_face_rims_gives_one_whole_faithful_finite_affine_original_stock_drawing
     f Subtype.val_injective strict K cov g F fi ff n w fIn fOut c ρ (6*δ)
     (by dsimp [ρ];positivity) (by dsimp [ρ];linarith) rimNear exposed (fun i x xm=>(cellNear i x.val xm).trans (by dsimp [ρ];linarith))
 have kin(x:RawCoordinatePair):x ∈ D ↔ B x ∈ K:=by
   rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
   change (-1 ≤ x.1 ∧ x.1 ≤ 1) ∧ (-1 ≤ x.2 ∧ x.2 ≤ 1) ↔ 
     (m:ℝ) ≤ (B x).1 ∧ (B x).1 ≤ (2*m:ℕ) ∧ (m:ℝ) ≤ (B x).2 ∧ (B x).2 ≤ (2*m:ℕ)
   rw [bv]
   push_cast
   have half:0 < (m:ℝ)/2:=by positivity
   constructor
   · rintro ⟨⟨xl,xh⟩,yl,yh⟩
     exact ⟨by nlinarith [mul_nonneg half.le (show 0 ≤ x.1+1 by linarith)],
       by nlinarith [mul_nonneg half.le (show 0 ≤ 1-x.1 by linarith)],
       by nlinarith [mul_nonneg half.le (show 0 ≤ x.2+1 by linarith)],
       by nlinarith [mul_nonneg half.le (show 0 ≤ 1-x.2 by linarith)]⟩
   · rintro ⟨xl,xh,yl,yh⟩
     refine ⟨⟨?_,?_⟩,?_ ,?_⟩
     · by_contra! h;nlinarith [mul_neg_of_pos_of_neg half (show x.1+1 < 0 by linarith)]
     · by_contra! h;nlinarith [mul_neg_of_pos_of_neg half (show 1-x.1 < 0 by linarith)]
     · by_contra! h;nlinarith [mul_neg_of_pos_of_neg half (show x.2+1 < 0 by linarith)]
     · by_contra! h;nlinarith [mul_neg_of_pos_of_neg half (show 1-x.2 < 0 by linarith)]
 let u:D → K:=fun x=>⟨B x.val,(kin x.val).mp x.property⟩
 let G:C(D,RawCoordinatePair):=⟨J ∘ u,J.continuous.comp ((B.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)⟩
 have gi:Function.Injective G:=ji.comp (fun x y eq=>Subtype.ext (bi (congrArg (fun z:K=>z.val) eq)))
 have gf:HasFiniteAffineReadings D G:=by
   obtain ⟨r,Q,T,qcov,qc,qon⟩:=jf
   refine ⟨r,fun i=>B ⁻¹' Q i,fun i=>(T i).comp B,?_,fun i=>⟨(qc i).1.preimage B.continuous_of_finiteDimensional,(qc i).2.affine_preimage B⟩,
      fun i x xm=>qon i (u x) xm⟩
   ext x
   rw [kin,qcov,mem_iUnion,mem_iUnion]
   rfl
 refine ⟨G,gi,gf,?_⟩
 intro x
 have b:=jn (u x)
 change dist (G x) (H (A (B x.val))) ≤ 6*δ at b
 rw [ab] at b
 exact b.trans_lt (by linarith)
end
end GenuineControlledDiskTaming




end

/- Source component Dec30ActualRawSquareSelfHomeomorphismWholePlaneExtensionWithoutRimAssumptionV2; verified SHA256 9e2271fe52e81a7d8fc8775514548d1a6764d40b421707c8587ac35d3987ee1c. -/
section
open Set Metric Topology 
open OMA.S_mo_395834
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact raw-pair invariance of domain via the genuine previously
accepted registered planar open embedding theorem, with its original
Euclidean coordinate change. -/
theorem actual_raw_coordinate_pair_injective_continuous_open_patch_has_open_range
 {U:Set RawCoordinatePair}(uo:IsOpen U)(f:C(U,RawCoordinatePair))(fi:Function.Injective f):IsOpen (range f):=by
 let A:RawCoordinatePair≃ₜPlane:=originalStockPairLinearEquiv.symm.toContinuousLinearEquiv.toHomeomorph
 let V:Set Plane:=A.symm ⁻¹' U
 have vo:IsOpen V:=uo.preimage A.symm.continuous
 let j:C(V,U):=⟨fun z=>⟨A.symm z.val,z.property⟩,(A.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
 let F:C(V,Plane):=⟨fun z=>A (f (j z)),A.continuous.comp (f.continuous.comp j.continuous)⟩
 have inject:Function.Injective F:=by
   intro x y he
   have q:=fi (A.injective he)
   exact Subtype.ext (A.symm.injective (congrArg (fun w:U=>w.val) q))
 have ro:IsOpen (range F):=
   (Astra3OriginalPlaneAperture.every_injective_continuous_drawing_of_an_open_original_planar_material_set_into_the_plane_is_a_genuine_open_embedding vo F inject).isOpen_range
 have same:range f=A ⁻¹' range F:=by
   ext q;constructor
   · rintro ⟨p,rfl⟩
     let x:V:=⟨A p.val,by change A.symm (A p.val)∈U;rw [A.symm_apply_apply];exact p.property⟩
     have e:j x=p:=Subtype.ext (A.symm_apply_apply p.val)
     exact ⟨x,show A (f (j x))=A (f p) by rw [e]⟩
   · rintro ⟨p,eq⟩
     exact ⟨j p,A.injective eq⟩
 rw [same]
 exact ro.preimage A.continuous

/-- Every arbitrary raw square self-homeomorphism preserves its true
sphere automatically. Consequently it has an actual whole raw-plane
extension with no supplied rim law or regularity. -/
theorem every_arbitrary_actual_raw_square_self_homeomorphism_extends_to_a_whole_raw_plane_homeomorphism_without_a_supplied_rim_assumption :
 let D:=closedBall (0:RawCoordinatePair) 1
 ∀h:D≃ₜD,∃H:RawCoordinatePair≃ₜRawCoordinatePair,(∀x:D,H x.val=(h x).val)∧
  ∀x:RawCoordinatePair,1≤‖x‖→‖H x‖=‖x‖:=by
 dsimp only
 let D:=closedBall (0:RawCoordinatePair) 1
 let U:=ball (0:RawCoordinatePair) 1
 intro h
 have inD(k:D≃ₜD)(x:D)(xm:‖x.val‖<1):‖(k x).val‖<1:=by
   let j:C(U,D):=⟨fun u=>⟨u.val,ball_subset_closedBall u.property⟩,continuous_subtype_val.subtype_mk _⟩
   let f:C(U,RawCoordinatePair):=⟨fun u=>(k (j u)).val,continuous_subtype_val.comp (k.continuous.comp j.continuous)⟩
   have fi:Function.Injective f:=by
     intro u v eq
     have e:j u=j v:=k.injective (Subtype.ext eq)
     exact Subtype.ext (congrArg (fun z:D=>z.val) e)
   have oo:IsOpen (range f):=actual_raw_coordinate_pair_injective_continuous_open_patch_has_open_range isOpen_ball f fi
   have sub:range f⊆interior D:=interior_maximal (by rintro _ ⟨u,rfl⟩;exact (k (j u)).property) oo
   have int:interior D=U:=interior_closedBall _ one_ne_zero
   rw [int] at sub
   let u:U:=⟨x.val,mem_ball_zero_iff.mpr xm⟩
   have eq:j u=x:=Subtype.ext rfl
   have h:=sub (mem_range_self u)
   change (k (j u)).val∈U at h
   rw [eq] at h
   exact mem_ball_zero_iff.mp h
 have strict(x:D):‖(h x).val‖<1↔‖x.val‖<1:=
   ⟨fun hx=>by have k:=inD h.symm (h x) hx;rw [h.symm_apply_apply] at k;exact k,inD h x⟩
 have rim(x:D):‖(h x).val‖=1↔‖x.val‖=1:=by
   have a:‖x.val‖≤1:=mem_closedBall_zero_iff.mp x.property
   have b:‖(h x).val‖≤1:=mem_closedBall_zero_iff.mp (h x).property
   constructor
   · intro eq
     apply le_antisymm a
     by_contra! no
     have bad:‖(h x).val‖<1:=(strict x).mpr no
     linarith
   · intro eq
     apply le_antisymm b
     by_contra! no
     have bad:‖x.val‖<1:=(strict x).mp no
     linarith
 exact every_closed_unit_norm_ball_homeomorphism_with_its_actual_sphere_equivalence_has_one_whole_ambient_homeomorphism_by_homogeneous_radial_extension h rim
end
end GenuineControlledDiskTaming



end

/- Source component Dec30ExactSquareDensityOriginalLabelTransferAndFullRankBankJoinedV3; verified SHA256 30e1bb8b94cbe990e34ba55665df97466c9ef6ab542e7d5470a200fc3139c852. -/
section
/- Exact source component draft-dec30-whole-plane-density-gives-actual-square-finite-affine-approximation-into-itself-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Faithful finite-affine approximation on the true square of every
whole raw-plane homeomorphism implies the useful original-label
self-square approximation whose image stays inside the same actual
closed square. A small positive uniform rescaling repairs possible
exterior overshoot without losing any injectivity or finite-affine
structure. Boundary labels need not be held fixed by the approximant. -/
theorem whole_raw_plane_homeomorphism_finite_affine_approximation_on_the_actual_square_gives_faithful_finite_affine_approximation_of_all_square_self_homeomorphisms_into_that_same_square :
 let D:=closedBall (0:RawCoordinatePair) 1
 (∀H:RawCoordinatePair≃ₜRawCoordinatePair,∀d:ℝ,0 < d → ∃P:C(D,RawCoordinatePair),
   Function.Injective P ∧ HasFiniteAffineReadings D P ∧ ∀x:D,dist (P x) (H x.val) < d) → 
 ∀h:D≃ₜD,∀ε:ℝ,0 < ε → ∃P:C(D,RawCoordinatePair),
   Function.Injective P ∧ (∀x:D,P x ∈ D) ∧ 
   (∀x:D,dist (P x) (h x).val < ε) ∧ HasFiniteAffineReadings D P:=by
 dsimp only
 let D:=closedBall (0:RawCoordinatePair) 1
 intro planar h ε ep
 obtain ⟨H,markEq,_⟩:=every_arbitrary_actual_raw_square_self_homeomorphism_extends_to_a_whole_raw_plane_homeomorphism_without_a_supplied_rim_assumption h
 let d:=ε/3
 have dp:0 < d:=by dsimp [d];positivity
 obtain ⟨G,gi,gf,close⟩:=planar H d dp
 let s:ℝ:=(1+d)⁻¹
 have sp:0 < s:=inv_pos.mpr (by linarith)
 have so:s ≤ 1:=inv_le_one_of_one_le₀ (by linarith)
 let A:RawCoordinatePair→ᵃ[ℝ]RawCoordinatePair:=s • AffineMap.id ℝ RawCoordinatePair
 let F:C(D,RawCoordinatePair):=⟨fun x=>A (G x),A.continuous_of_finiteDimensional.comp G.continuous⟩
 have inject:Function.Injective F:=by
   intro x y eq
   apply gi
   exact smul_right_injective RawCoordinatePair sp.ne' eq
 have near(x:D):dist (G x) (h x).val < d:=by rw [←markEq x];exact close x
 have normG(x:D):‖G x‖ < 1+d:=by
   have hb:=mem_closedBall_zero_iff.mp (h x).property
   have k:=norm_sub_rev (G x) (h x).val
   have bound:‖G x‖ ≤ ‖G x-(h x).val‖+‖(h x).val‖:=by
     simpa only [sub_add_cancel] using norm_add_le (G x-(h x).val) (h x).val
   have close':‖G x-(h x).val‖ < d:=by simpa only [dist_eq_norm] using near x
   linarith
 have inside(x:D):F x ∈ D:=by
   rw [mem_closedBall_zero_iff]
   change ‖s • G x‖ ≤ 1
   rw [norm_smul,Real.norm_eq_abs,abs_of_pos sp]
   exact (mul_le_mul_of_nonneg_left (normG x).le sp.le).trans (by dsimp [s];rw [inv_mul_cancel₀ (by linarith:1+d ≠ 0)])
 have small(x:D):dist (F x) (G x) < d:=by
   change dist (s • G x) (G x) < d
   rw [dist_eq_norm,show s • G x-G x=(s-1) • G x by rw [sub_smul,one_smul],
       norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr so),neg_sub]
   have b:0 ≤ 1-s:=sub_nonneg.mpr so
   have q:(1-s)*‖G x‖ ≤ (1-s)*(1+d):=mul_le_mul_of_nonneg_left (normG x).le b
   have eq:(1-s)*(1+d)=d:=by dsimp [s];field_simp;ring
   have bound:dist (F x) (G x) ≤ d:=by
     change dist (s • G x) (G x) ≤ d
     rw [dist_eq_norm,show s • G x-G x=(s-1) • G x by rw [sub_smul,one_smul],
         norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr so),neg_sub]
     exact q.trans eq.le
   have bs:0 < 1-s:=by
     dsimp [s];exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
   exact (mul_lt_mul_of_pos_left (normG x) bs).trans_eq eq
 refine ⟨F,inject,inside,?_,finite_affine_readings_postcompose_actual_affine_map D G gf A⟩
 intro x
 have n:=near x
 have m:=small x
 have h:=dist_triangle (F x) (G x) (h x).val
 dsimp [d] at n m
 linarith
end
end GenuineControlledDiskTaming


end

/- Exact source component draft-dec30-planar-square-density-gives-whole-original-label-transfer-between-exact-marked-finite-affine-disks-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Planar finite-affine approximation of square self-homeomorphisms
into their own closed square transports to ANY pair of exact marked
finite-affine disk charts in unrelated ambient real vector spaces.
It approximates the ENTIRE original material-label correspondence,
not just the target image, and retains actual injective finite-affine
drawings with image contained in the exact target marked disk. -/
theorem planar_square_self_homeomorphism_finite_affine_approximation_into_the_square_gives_original_label_finite_affine_approximation_between_every_two_exact_marked_finite_affine_disk_charts
 {E V:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]:
 let D:=closedBall (0:RawCoordinatePair) 1
 (∀φ:D≃ₜD,∀d:ℝ,0 < d → ∃P:C(D,RawCoordinatePair),
   Function.Injective P ∧ (∀x:D,P x ∈ D) ∧ 
   (∀x:D,dist (P x) (φ x).val < d) ∧ HasFiniteAffineReadings D P) → 
 ∀(K:Set E)(F:C(D,E))(G:C(D,V)),Function.Injective F → Function.Injective G → 
 range F=K → HasFiniteAffineReadings D F → HasFiniteAffineReadings D G → 
 ∀h:K≃ₜD,∀ε:ℝ,0 < ε → 
 ∃H:C(K,V),Function.Injective H ∧ HasFiniteAffineReadings K H ∧ 
  range H ⊆ range G ∧ ∀x:K,dist (H x) (G (h x)) < ε:=by
 classical
 dsimp only
 let D:=closedBall (0:RawCoordinatePair) 1
 intro planar K F G fi gi fr ff gf h ε ep
 have dc:IsCompact D:=isCompact_closedBall _ _
 obtain ⟨I,ii,ir,ifin,iread,imatch⟩:=finite_affine_readings_faithful_compact_inverse_on_exact_named_range D K dc F fi fr ff
 have inside(y:K):I y ∈ D:=ir.le (mem_range_self y)
 let A (x:D):K:=⟨F x,fr.le (mem_range_self x)⟩
 let B (y:K):D:=⟨I y,inside y⟩
 have ac:Continuous A:=F.continuous.subtype_mk _
 have bc:Continuous B:=I.continuous.subtype_mk _
 have left(x:D):B (A x)=x:=Subtype.ext (iread x (A x) rfl)
 have right(y:K):A (B y)=y:=by
   obtain ⟨x,xt,fx⟩:=imatch y
   have e:B y=x:=Subtype.ext xt
   rw [e]
   exact Subtype.ext fx
 let Echart:D≃ₜK:=⟨⟨A,B,left,right⟩,ac,bc⟩
 let φ:D≃ₜD:=Echart.trans h
 letI:CompactSpace D:=isCompact_iff_compactSpace.mp dc
 have gu:UniformContinuous G:=CompactSpace.uniformContinuous_of_continuous G.continuous
 obtain ⟨d,dp,ctrl⟩:=Metric.uniformContinuous_iff.mp gu ε ep
 obtain ⟨P,pi,pm,pclose,pfin⟩:=planar φ d dp
 let W:C(D,V):=G.comp ⟨fun x=>⟨P x,pm x⟩,P.continuous.subtype_mk _⟩
 have wi:Function.Injective W:=gi.comp (fun a b eq=>pi (congrArg (fun z:D=>z.val) eq))
 have wf:HasFiniteAffineReadings D W:=finite_affine_readings_compose_on_their_exact_contained_whole_range D D P G pm pfin gf
 let H:C(K,V):=W.comp ⟨B,bc⟩
 have hi:Function.Injective H:=wi.comp (fun a b eq=>ii (congrArg (fun z:D=>z.val) eq))
 have hf:HasFiniteAffineReadings K H:=finite_affine_readings_compose_on_their_exact_contained_whole_range K D I W inside ifin wf
 refine ⟨H,hi,hf,?_,?_⟩
 · rintro _ ⟨y,rfl⟩
   exact ⟨⟨P (B y),pm (B y)⟩,rfl⟩
 · intro y
   have eq:φ (B y)=h y:=congrArg h (right y)
   have near:dist (⟨P (B y),pm (B y)⟩:D) (h y) < d:=by
     change dist (P (B y)) (h y).val < d
     rw [←eq];exact pclose (B y)
   exact ctrl near
end
end GenuineControlledDiskTaming


end

/- Exact source component draft-dec30-faithful-finite-affine-regular-closed-stock-full-rank-carrier-bank-v2.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Faithfulness of a whole finite-affine drawing on a regular closed
real stock automatically supplies an actual finite closed convex
carrier bank with every LINEAR carrier injective. Lower-dimensional
carriers can be discarded because finitely many closed empty-interior
sets cannot fill any missing open material region. A full-dimensional
carrier with a nontrivial kernel would identify two actual strictly
interior material labels. This removes a separate rank hypothesis
when transferring genuine finite-affine disk embeddings. -/
theorem every_faithful_finite_affine_drawing_of_a_regular_closed_finite_dimensional_real_stock_has_an_exact_finite_closed_convex_carrier_bank_with_all_linear_carriers_injective
 {E V:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V]
 (K:Set E)(reg:closure (interior K)=K)(g:C(K,V))(gi:Function.Injective g)
 (fin:HasFiniteAffineReadings K g):
 ∃(n:ℕ)(Q:Fin n → Set E)(A:Fin n → E→ᵃ[ℝ]V),
  K=⋃i,Q i ∧ (∀i,IsClosed (Q i) ∧ Convex ℝ (Q i)) ∧ 
  (∀i,∀x:K,x.val ∈ Q i → g x=A i x.val) ∧ ∀i,Function.Injective (A i).linear:=by
 classical
 obtain ⟨m,P,B,cov,pc,on⟩:=fin
 let I:={i:Fin m//(interior (P i)).Nonempty}
 let J:={i:Fin m//interior (P i)=∅}
 let R:Set E:=⋃i:I,P i.val
 let Z:Set E:=⋃j:J,P j.val
 have cover:K=R∪Z:=by
   rw [cov]
   ext x;constructor
   · intro xm
     obtain ⟨i,im⟩:=mem_iUnion.mp xm
     by_cases h:(interior (P i)).Nonempty
     · exact Or.inl (mem_iUnion.mpr ⟨⟨i,h⟩,im⟩)
     · exact Or.inr (mem_iUnion.mpr ⟨⟨i,not_nonempty_iff_eq_empty.mp h⟩,im⟩)
   · rintro (h|h)
     · obtain ⟨i,im⟩:=mem_iUnion.mp h;exact mem_iUnion.mpr ⟨i.val,im⟩
     · obtain ⟨j,jm⟩:=mem_iUnion.mp h;exact mem_iUnion.mpr ⟨j.val,jm⟩
 have rc:IsClosed R:=isClosed_iUnion_of_finite (fun i=>(pc i.val).1)
 have zempty:interior Z=∅:=by
   have dense:Dense (⋂j:J,(P j.val)ᶜ):=dense_iInter_of_isOpen
     (fun j=>(pc j.val).1.isOpen_compl) (fun j=>interior_eq_empty_iff_dense_compl.mp j.property)
   apply interior_eq_empty_iff_dense_compl.mpr
   change Dense ((⋃j:J,P j.val)ᶜ)
   rw [compl_iUnion]
   exact dense
 have exactR:K=R:=by
   have ins:interior K=interior R:=by rw [cover];exact interior_union_isClosed_of_interior_empty rc zempty
   apply subset_antisymm
   · rw [←reg,ins]
     exact (closure_mono interior_subset).trans rc.closure_eq.le
   · intro x xm;exact cover.symm.le (Or.inl xm)
 have sub(i:Fin m):P i ⊆ K:=fun x xm=>cov.symm.le (mem_iUnion.mpr ⟨i,xm⟩)
 have inject(i:I):Function.Injective (B i.val).linear:=by
   intro u v eq
   by_contra ne
   obtain ⟨x,xm⟩:=i.property
   obtain ⟨ρ,ρp,room⟩:=Metric.isOpen_iff.mp isOpen_interior x xm
   let d:=u-v
   have nz:d ≠ 0:=sub_ne_zero.mpr ne
   have zero:(B i.val).linear d=0:=by change (B i.val).linear (u-v)=0;rw [map_sub,eq,sub_self]
   let t:=ρ/(2*(1+‖d‖))
   have tp:0 < t:=div_pos ρp (by positivity)
   let y:=x+t • d
   have small:t*‖d‖ < ρ:=by
     dsimp [t];rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity:0 < 2*(1+‖d‖))]
     nlinarith [mul_nonneg ρp.le (norm_nonneg d)]
   have yb:y ∈ ball x ρ:=by
     rw [mem_ball,dist_eq_norm]
     change ‖x+t • d-x‖ < ρ
     rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos tp]
     exact small
   have xp:x ∈ P i.val:=interior_subset xm
   have yp:y ∈ P i.val:=interior_subset (room yb)
   let a:K:=⟨x,sub i.val xp⟩
   let b:K:=⟨y,sub i.val yp⟩
   have diff:y-x=t • d:=add_sub_cancel_left _ _
   have lin:(B i.val).linear (y-x)=0:=by rw [diff,map_smul,zero,smul_zero]
   have bridge:(B i.val).linear (y-x)=(B i.val) y-(B i.val) x:=(B i.val).linearMap_vsub _ _
   have same:(B i.val) y=(B i.val) x:=sub_eq_zero.mp (bridge.symm.trans lin)
   have ge:g a=g b:=(on i.val a xp).trans (same.symm.trans (on i.val b yp).symm)
   have e:x=y:=congrArg (fun z:K=>z.val) (gi ge)
   have cone:t • d=0:=by rw [←diff,←e,sub_self]
   exact (smul_ne_zero tp.ne' nz) cone
 let k:=Fintype.card I
 let e:Fin k≃I:=(Fintype.equivFin I).symm
 refine ⟨k,fun i=>P (e i).val,fun i=>B (e i).val,?_,fun i=>pc (e i).val,fun i=>on (e i).val,fun i=>inject (e i)⟩
 rw [exactR]
 ext x;constructor
 · intro h
   obtain ⟨i,im⟩:=mem_iUnion.mp h
   obtain ⟨j,rfl⟩:=e.surjective i
   exact mem_iUnion.mpr ⟨j,im⟩
 · intro h
   obtain ⟨i,im⟩:=mem_iUnion.mp h
   exact mem_iUnion.mpr ⟨e i,im⟩
end
end GenuineControlledDiskTaming



end



end

/- Source component Dec30EmbeddedCircleContainedInFiniteSegmentBookExactPolygonalSubgraphV2; verified SHA256 5c73c1f389a905882e72e9933cf78e6f805089428b276f4128ea27f5445ca5ba. -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Strengthening of the earlier accepted exact-image timed
polygon theorem: only containment in the embedded graph is used.
The actual visited vertex times select a genuine closed polygonal
subgraph, even when the supplied segment book has unused edges. -/
theorem every_faithfully_timed_closed_loop_whose_image_is_contained_in_a_finite_embedded_segment_graph_has_one_exact_simple_marked_polygonal_presentation
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (T:Finset (E×E))(V:Finset E)
 (ends:∀u∈T,u.1∈V∧u.2∈V)
 (cross:∀u∈T,∀v∈T,segment ℝ u.1 u.2=segment ℝ v.1 v.2∨
  segment ℝ u.1 u.2∩segment ℝ v.1 v.2⊆({u.1,u.2}:Set E)∩{v.1,v.2})
 (clear:∀u∈T,u.1≠u.2→ Disjoint (openSegment ℝ u.1 u.2) (V:Set E))
 (F:C(ℝ,E))(seam:F 0=F 1)(faith:InjOn F (Ico (0:ℝ) 1))
 (im:F '' Icc (0:ℝ) 1⊆⋃u:↥T,segment ℝ u.val.1 u.val.2)
 (vm:F 0∈V∧F (1/3)∈V∧F (2/3)∈V):
 ∃n:ℕ,3≤ n∧∃r:ℕ→ℝ,
   r 0=0∧r n=1∧(∀i j:ℕ,i< j→ j≤ n→ r i< r j)∧
   (∀t∈Icc (0:ℝ) 1,F t∈V→∃i≤ n,r i=t)∧
   (∀i≤ n,F (r i)∈V)∧
   let x:ℕ→ E:=fun i=> F (r i)
   x 0=x n∧
   (∀i j:ℕ,i< j→ j< n→ x i≠x j)∧
   (∀i j:ℕ,i+2≤ j→ j+2≤ n+i→ j< n→ Disjoint (segment ℝ (x i) (x (i+1))) (segment ℝ (x j) (x (j+1))))∧
   (∀i:ℕ,i+2≤ n→∀z∈segment ℝ (x i) (x (i+1)),z∈segment ℝ (x (i+1)) (x (i+2))→ z=x (i+1))∧
   (∀z∈segment ℝ (x (n-1)) (x n),z∈segment ℝ (x 0) (x 1)→ z=x n)∧
   F '' Icc (0:ℝ) 1=⋃i:Fin n,segment ℝ (x i.val) (x (i.val+1)):=by
 classical
 let A:Set ℝ:=Ico (0:ℝ) 1∩F ⁻¹' (V:Set E)
 have Af:A.Finite:=by
   apply Set.Finite.of_finite_image (f:=F)
   · apply V.finite_toSet.subset
     rintro z ⟨t,tm,rfl⟩;exact tm.2
   · exact faith.mono inter_subset_left
 let M:=insert 1 Af.toFinset
 have exactM(t:ℝ):t∈M↔t∈Icc (0:ℝ) 1∧F t∈V:=by
   constructor
   · intro tm
     rcases Finset.mem_insert.mp tm with rfl|tm
     · exact ⟨⟨zero_le_one,le_rfl⟩,seam ▸ vm.1⟩
     · have h:t∈A:=Af.mem_toFinset.mp tm
       exact ⟨⟨h.1.1,h.1.2.le⟩,h.2⟩
   · rintro ⟨tm,vt⟩
     by_cases e:t=1
     · rw [e];exact Finset.mem_insert_self _ _
     · exact Finset.mem_insert_of_mem (Af.mem_toFinset.mpr ⟨⟨tm.1,lt_of_le_of_ne tm.2 e⟩,vt⟩)
 have m0:0∈M:=(exactM 0).mpr ⟨⟨le_rfl,zero_le_one⟩,vm.1⟩
 have m1:1∈M:=(exactM 1).mpr ⟨⟨zero_le_one,le_rfl⟩,seam ▸ vm.1⟩
 have mthird:(1/3:ℝ)∈M:=(exactM _).mpr ⟨⟨by norm_num,by norm_num⟩,vm.2.1⟩
 have mtwothird:(2/3:ℝ)∈M:=(exactM _).mpr ⟨⟨by norm_num,by norm_num⟩,vm.2.2⟩
 have four:({0,1/3,2/3,1}:Finset ℝ)⊆M:=by
   intro t tm
   simp only [Finset.mem_insert,Finset.mem_singleton] at tm
   rcases tm with rfl|rfl|rfl|rfl
   · exact m0
   · exact mthird
   · exact mtwothird
   · exact m1
 have fourCard:4≤ M.card:=by
   have h:=Finset.card_le_card four
   norm_num at h
   exact h
 obtain ⟨n,np,cn,r,r0,rn,marks,exhaustive,incr,gaps,cover⟩:=
   every_finite_real_mark_book_with_two_distinct_interval_endpoints_has_one_exact_strictly_ordered_complete_consecutive_subdivision M 0 1 zero_lt_one m0 m1
   (fun t m=>((exactM t).mp m).1)
 have n3:3≤ n:=by omega
 have bounds(i:ℕ)(in_:i≤ n):r i∈Icc (0:ℝ) 1:=((exactM _).mp (marks i in_)).1
 have vmr(i:ℕ)(in_:i≤ n):F (r i)∈V:=((exactM _).mp (marks i in_)).2
 have edge(i:ℕ)(hi:i< n):F '' Icc (r i) (r (i+1))=segment ℝ (F (r i)) (F (r (i+1))):=by
   have ab:r i< r (i+1):=incr i (i+1) (by omega) (by omega)
   have ai:r i∈Ico (0:ℝ) 1:=⟨(bounds i hi.le).1,ab.trans_le (bounds (i+1) (by omega)).2⟩
   have ne:F (r i)≠F (r (i+1)):=by
     intro e
     by_cases h:r (i+1)=1
     · have last:i+1=n:=by
         by_contra no
         have q:=incr (i+1) n (by omega) le_rfl
         rw [h,rn] at q;exact lt_irrefl _ q
       have ip:0< i:=by omega
       have pos:0< r i:=by simpa only [r0] using incr 0 i ip hi.le
       rw [h,←seam] at e
       exact pos.ne' (faith ai ⟨le_rfl,zero_lt_one⟩ e)
     · have bi:r (i+1)∈Ico (0:ℝ) 1:=⟨(bounds (i+1) (by omega)).1,lt_of_le_of_ne (bounds (i+1) (by omega)).2 h⟩
       exact ab.ne (faith ai bi e)
   have interval(t:ℝ)(tm:t∈Ioo (r i) (r (i+1))):t∈Icc (0:ℝ) 1:=
     ⟨(bounds i hi.le).1.trans tm.1.le,tm.2.le.trans (bounds (i+1) (by omega)).2⟩
   have good(t:ℝ)(tm:t∈Ioo (r i) (r (i+1))):F t∈⋃u:↥T,segment ℝ u.val.1 u.val.2:=by
     exact im ⟨t,interval t tm,rfl⟩
   have off(t:ℝ)(tm:t∈Ioo (r i) (r (i+1))):F t∉V:=by
     intro tv
     exact (disjoint_left.mp (gaps i hi)) tm ((exactM t).mpr ⟨interval t tm,tv⟩)
   obtain ⟨_,_,_,eq⟩:=every_continuous_graph_path_between_distinct_named_vertices_with_vertex_free_open_time_interval_has_one_exact_full_geometric_edge_image T V ends cross clear F (r i) (r (i+1)) ab ne (vmr i hi.le) (vmr (i+1) (by omega)) good off
   exact eq
 refine ⟨n,n3,r,r0,rn,incr,fun t tm vt=> exhaustive t ((exactM t).mpr ⟨tm,vt⟩),vmr,?_⟩
 exact every_closed_faithfully_timed_loop_with_exact_finite_consecutive_segment_images_has_one_simple_cyclic_polygon_with_all_original_vertex_and_edge_incidences F n n3 r r0 rn incr seam faith edge cover

theorem every_faithfully_embedded_actual_circle_contained_in_any_finite_geometric_segment_book_has_one_true_simple_polygonal_presentation_retaining_every_named_geometric_vertex
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (F:C(Circle,E))(fi:Function.Injective F)(S:Finset (E×E))
 (im:range F⊆normedMaterialSegmentBook S)(W:Finset E)
 (wm:∀w∈W,w∈range F):
 ∃n:ℕ,3≤ n∧∃x:ℕ→ E,
 x 0=x n∧
 (∀i j:ℕ,i< j→ j< n→ x i≠x j)∧
 (∀i j:ℕ,i+2≤ j→ j+2≤ n+i→ j< n→
  Disjoint (segment ℝ (x i) (x (i+1))) (segment ℝ (x j) (x (j+1))))∧
 (∀i:ℕ,i+2≤ n→∀z∈segment ℝ (x i) (x (i+1)),z∈segment ℝ (x (i+1)) (x (i+2))→ z=x (i+1))∧
 (∀z∈segment ℝ (x (n-1)) (x n),z∈segment ℝ (x 0) (x 1)→ z=x n)∧
 range F=⋃i:Fin n,segment ℝ (x i.val) (x (i.val+1))∧
 ∀w∈W,∃i< n,x i=w:=by
 classical
 obtain ⟨G,closed,faith,full⟩:=every_faithfully_embedded_actual_circle_has_one_complete_closed_continuously_timed_loop_with_faithful_half_open_times_and_exact_full_image F fi
 let M:Finset E:=W∪{G 0,G (1/3),G (2/3)}
 have allM:∀w∈M,w∈normedMaterialSegmentBook S:=by
   intro w h
   apply im
   rcases Finset.mem_union.mp h with old|new
   · exact wm w old
   · rw [←full]
     simp only [Finset.mem_insert,Finset.mem_singleton] at new
     rcases new with rfl|rfl|rfl
     · exact ⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩
     · exact ⟨1/3,⟨by norm_num,by norm_num⟩,rfl⟩
     · exact ⟨2/3,⟨by norm_num,by norm_num⟩,rfl⟩
 obtain ⟨V,mv,_,T,each,book,_,clear,cross⟩:=
   every_finite_real_normed_space_segment_book_has_an_exact_embedded_straight_graph_subdivision_with_only_common_endpoint_intersections S M allM
 have marks:G 0∈V∧G (1/3)∈V∧G (2/3)∈V:=by
   refine ⟨mv ?_,mv ?_,mv ?_⟩ <;> apply Finset.mem_union.mpr <;> right <;> simp
 have gImage:G '' Icc (0:ℝ) 1⊆⋃u:↥T,segment ℝ u.val.1 u.val.2:=
   full.le.trans (im.trans book.le)
 obtain ⟨n,n3,r,r0,rn,strict,exhaustive,vertex,seam,distinct,far,adj,last,whole⟩:=
   every_faithfully_timed_closed_loop_whose_image_is_contained_in_a_finite_embedded_segment_graph_has_one_exact_simple_marked_polygonal_presentation T V
     (fun u um=>⟨(each u um).1,(each u um).2.1⟩) cross clear G closed faith gImage marks
 let x:ℕ→ E:=fun i=> G (r i)
 refine ⟨n,n3,x,seam,distinct,far,adj,last,full.symm.trans whole,?_⟩
 intro w wh
 have wv:w∈V:=mv (Finset.mem_union.mpr (Or.inl wh))
 obtain ⟨t,tm,te⟩:=show w∈G '' Icc (0:ℝ) 1 by rw [full];exact wm w wh
 obtain ⟨i,in_,ie⟩:=exhaustive t tm (te.symm ▸ wv)
 by_cases il:i< n
 · exact ⟨i,il,by change G (r i)=w;rw [ie,te]⟩
 · have in_eq:i=n:=by omega
   have e:t=1:=ie.symm.trans (in_eq.symm ▸ rn)
   refine ⟨0,by omega,?_⟩
   change G (r 0)=w
   rw [r0,closed,←e,te]
/-- Containment in a finite straight segment book is sufficient:
a continuous faithful embedded circle has an exact finite closed
segment-book image. This is stronger than the previously checked
presentation theorem, which assumed the exact image book. -/
theorem every_faithfully_embedded_actual_circle_contained_in_a_finite_straight_segment_book_has_an_exact_finite_segment_book_image
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (F:C(Circle,E))(fi:Function.Injective F)(S:Finset (E×E))
 (im:range F⊆normedMaterialSegmentBook S):
 ∃T:Finset (E×E),range F=normedMaterialSegmentBook T:=by
 classical
 obtain ⟨n,_,x,_,_,_,_,_,full,_⟩:=
   every_faithfully_embedded_actual_circle_contained_in_any_finite_geometric_segment_book_has_one_true_simple_polygonal_presentation_retaining_every_named_geometric_vertex F fi S im ∅ (by simp)
 let T:Finset (E×E):=Finset.univ.image (fun i:Fin n=>(x i.val,x (i.val+1)))
 refine ⟨T,?_⟩
 rw [full]
 ext z;constructor
 · intro h
   obtain ⟨i,im⟩:=mem_iUnion.mp h
   exact mem_iUnion.mpr ⟨⟨(x i.val,x (i.val+1)),Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩,im⟩
 · intro h
   obtain ⟨u,um⟩:=mem_iUnion.mp h
   obtain ⟨i,_,eq⟩:=Finset.mem_image.mp u.property
   refine mem_iUnion.mpr ⟨i,?_⟩
   rw [←eq] at um
   exact um

end
end GenuineControlledDiskTaming


end

/- Source component Dec30AnyRawTopologicalClosedSquareDiskWithFrontierContainedInSegmentBookHasExactFiniteAffineChartV3; verified SHA256 39b81b457db3535e0b920257937eef57ff53cb55424017fc759531a199b32f96. -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- An arbitrary homeomorphism of subsets of the real raw plane
transports their strict ambient interiors exactly, by the already
registered genuine planar open-embedding theorem on each side.
No prior manifold-boundary preservation is needed. -/
theorem every_homeomorphism_of_two_raw_planar_subsets_preserves_their_true_ambient_interiors
 (U V:Set RawCoordinatePair)(H:U≃ₜV):
 ∀x:U,x.val∈interior U↔(H x).val∈interior V:=by
 have one {A B:Set RawCoordinatePair}(F:A≃ₜB)(x:A)(xm:x.val∈interior A):(F x).val∈interior B:=by
   let j:C(↥(interior A),A):=⟨fun z=>⟨z.val,interior_subset z.property⟩,continuous_subtype_val.subtype_mk _⟩
   let g:C(↥(interior A),RawCoordinatePair):=⟨fun z=>(F (j z)).val,continuous_subtype_val.comp (F.continuous.comp j.continuous)⟩
   have gi:Function.Injective g:=by
     intro u v eq
     have k:j u=j v:=F.injective (Subtype.ext eq)
     exact Subtype.ext (congrArg (fun z:A=>z.val) k)
   have ro:IsOpen (range g):=actual_raw_coordinate_pair_injective_continuous_open_patch_has_open_range isOpen_interior g gi
   have sub:range g⊆interior B:=interior_maximal (by rintro _ ⟨z,rfl⟩;exact (F (j z)).property) ro
   let z:↥(interior A):=⟨x.val,xm⟩
   have eq:j z=x:=Subtype.ext rfl
   have h:=sub (mem_range_self z)
   change (F (j z)).val∈interior B at h
   rwa [eq] at h
 intro x
 exact ⟨one H x,fun hx=>by have k:=one H.symm (H x) hx; rwa [H.symm_apply_apply] at k⟩

/-- The intrinsic continuous square-disk chart supplies the actual
compact regular-closed planar region and its genuine marked circle
frontier automatically. A merely containing finite geometric
segment book is enough for its exact finite-affine disk chart. -/
theorem every_topological_closed_raw_square_disk_in_the_raw_plane_whose_actual_frontier_is_contained_in_a_finite_segment_book_has_one_whole_exact_marked_faithful_finite_affine_square_disk_chart
 (K:Set RawCoordinatePair):
 let D:=closedBall (0:RawCoordinatePair) 1
 ∀(H:D≃ₜK)(S:Finset (RawCoordinatePair×RawCoordinatePair)),
 frontier K⊆normedMaterialSegmentBook S→
 ∃F:C(D,RawCoordinatePair),Function.Injective F∧range F=K∧HasFiniteAffineReadings D F∧
  ∀x:D,F x∈frontier K↔‖x.val‖=1:=by
 classical
 dsimp only
 let D:=closedBall (0:RawCoordinatePair) 1
 let R:=sphere (0:RawCoordinatePair) 1
 let B:=ball (0:RawCoordinatePair) 1
 intro H S sub
 let g:C(D,RawCoordinatePair):=⟨fun x=>(H x).val,continuous_subtype_val.comp H.continuous⟩
 have gi:Function.Injective g:=fun x y eq=>H.injective (Subtype.ext eq)
 have gr:range g=K:=by
   ext y;constructor
   · rintro ⟨x,rfl⟩;exact (H x).property
   · intro ym
     exact ⟨H.symm ⟨y,ym⟩,congrArg Subtype.val (H.apply_symm_apply _)⟩
 letI:CompactSpace D:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
 have kc:IsCompact K:=gr ▸ isCompact_range g.continuous
 have mark(x:D):g x∈frontier K↔x.val∈R:=by
   have sx:g x∈K:=(H x).property
   have b:‖x.val‖≤1:=mem_closedBall_zero_iff.mp x.property
   have int:x.val∈interior D↔g x∈interior K:=every_homeomorphism_of_two_raw_planar_subsets_preserves_their_true_ambient_interiors D K H x
   rw [show interior D=B from interior_closedBall _ one_ne_zero] at int
   constructor
   · intro z
     apply mem_sphere_zero_iff_norm.mpr
     exact le_antisymm b (le_of_not_gt (fun h=>z.2 (int.mp (mem_ball_zero_iff.mpr h))))
   · intro z
     refine ⟨subset_closure sx,?_⟩
     intro hx
     exact (mem_ball_zero_iff.mp (int.mpr hx)).ne (mem_sphere_zero_iff_norm.mp z)
 let C:Set D:=Subtype.val ⁻¹' B
 have law(x:D):g x∈interior K↔x.val∈B:=by
   have e:=every_homeomorphism_of_two_raw_planar_subsets_preserves_their_true_ambient_interiors D K H x
   rw [show interior D=B from interior_closedBall _ one_ne_zero] at e
   exact e.symm
 have gB:g '' C=interior K:=by
   ext y;constructor
   · rintro ⟨x,xm,rfl⟩;exact (law x).mpr xm
   · intro ym
     obtain ⟨x,xe⟩:=gr.symm.le (interior_subset ym)
     exact ⟨x,(law x).mp (xe.symm ▸ ym),xe⟩
 have vB:Subtype.val '' C=B:=by
   ext x;constructor
   · rintro ⟨y,ym,rfl⟩;exact ym
   · intro xm;exact ⟨⟨x,ball_subset_closedBall xm⟩,xm,rfl⟩
 have dense(x:D):x∈closure C:=by
   apply closure_subtype.mpr
   rw [vB]
   change x.val∈closure (ball (0:RawCoordinatePair) 1)
   rw [closure_ball (0:RawCoordinatePair) one_ne_zero]
   exact x.property
 have reg:closure (interior K)=K:=by
   apply Subset.antisymm (closure_minimal interior_subset kc.isClosed)
   intro x xm
   obtain ⟨y,ye⟩:=gr.symm.le xm
   have inside:g y∈closure (g '' C):=image_closure_subset_closure_image g.continuous ⟨y,dense y,rfl⟩
   rwa [ye,gB] at inside
 obtain ⟨γ₀,γbi⟩:=the_actual_circle_has_one_faithful_continuous_complete_raw_square_rim_parametrization
 let j:R→D:=fun x=>⟨x.val,sphere_subset_closedBall x.property⟩
 let γ:C(Circle,RawCoordinatePair):=⟨g ∘ j ∘ γ₀,g.continuous.comp ((continuous_subtype_val.subtype_mk _).comp γ₀.continuous)⟩
 have ji:Function.Injective j:=fun x y eq=>Subtype.ext (congrArg (fun z:D=>z.val) eq)
 have γi:Function.Injective γ:=gi.comp (ji.comp γbi.1)
 have γr:range γ=frontier K:=by
   ext y;constructor
   · rintro ⟨x,rfl⟩
     exact (mark (j (γ₀ x))).mpr (γ₀ x).property
   · intro ym
     obtain ⟨x,xe⟩:=gr.symm.le (kc.isClosed.frontier_subset ym)
     have xb:x.val∈R:=(mark x).mp (xe.symm ▸ ym)
     obtain ⟨t,te⟩:=γbi.2 ⟨x.val,xb⟩
     refine ⟨t,?_⟩
     change g (j (γ₀ t))=y
     rw [te,show j ⟨x.val,xb⟩=x from Subtype.ext rfl,xe]
 obtain ⟨T,im⟩:=every_faithfully_embedded_actual_circle_contained_in_a_finite_straight_segment_book_has_an_exact_finite_segment_book_image γ γi S (γr.le.trans sub)
 obtain ⟨F,fi,fr,fm,n,Q,A,cov,qc,on⟩:=
   every_actual_compact_regular_closed_raw_plane_region_with_a_finite_segment_book_embedded_circle_frontier_has_one_exact_marked_finite_affine_square_chart K kc reg γ γi γr T (γr.symm.trans im)
 exact ⟨F,fi,fr,⟨n,Q,A,cov,qc,on⟩,fm⟩
end
end GenuineControlledDiskTaming



end

/- Source component Dec30AnyIntrinsicRawPolygonalClosedDiskFiniteTriangleCoverExactFiniteAffineChartV2; verified SHA256 338754e4f288643bd2678ce3fc4f12c263fdf9eb4ba86f4a123298532f155876. -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- An intrinsic closed square chart of a planar region is already
regular closed, even before any polygonal data is used. -/
theorem every_intrinsic_closed_raw_square_disk_in_the_raw_plane_is_compact_and_the_closure_of_its_actual_interior
 (K:Set RawCoordinatePair)(H:↥(closedBall (0:RawCoordinatePair) 1)≃ₜK):
 IsCompact K∧closure (interior K)=K:=by
 let D:=closedBall (0:RawCoordinatePair) 1
 let B:=ball (0:RawCoordinatePair) 1
 let g:C(D,RawCoordinatePair):=⟨fun x=>(H x).val,continuous_subtype_val.comp H.continuous⟩
 have gr:range g=K:=by
   ext y;constructor
   · rintro ⟨x,rfl⟩;exact (H x).property
   · intro ym;exact ⟨H.symm ⟨y,ym⟩,congrArg Subtype.val (H.apply_symm_apply _)⟩
 letI:CompactSpace D:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
 have kc:IsCompact K:=gr ▸ isCompact_range g.continuous
 let C:Set D:=Subtype.val ⁻¹' B
 have law(x:D):g x∈interior K↔x.val∈B:=by
   have e:=every_homeomorphism_of_two_raw_planar_subsets_preserves_their_true_ambient_interiors D K H x
   rw [show interior D=B from interior_closedBall _ one_ne_zero] at e
   exact e.symm
 have gB:g '' C=interior K:=by
   ext y;constructor
   · rintro ⟨x,xm,rfl⟩;exact (law x).mpr xm
   · intro ym
     obtain ⟨x,xe⟩:=gr.symm.le (interior_subset ym)
     exact ⟨x,(law x).mp (xe.symm ▸ ym),xe⟩
 have vB:Subtype.val '' C=B:=by
   ext x;constructor
   · rintro ⟨y,ym,rfl⟩;exact ym
   · intro xm;exact ⟨⟨x,ball_subset_closedBall xm⟩,xm,rfl⟩
 have dense(x:D):x∈closure C:=by
   apply closure_subtype.mpr
   rw [vB]
   change x.val∈closure (ball (0:RawCoordinatePair) 1)
   rw [closure_ball (0:RawCoordinatePair) one_ne_zero]
   exact x.property
 refine ⟨kc,Subset.antisymm (closure_minimal interior_subset kc.isClosed) ?_⟩
 intro x xm
 obtain ⟨y,ye⟩:=gr.symm.le xm
 have inside:g y∈closure (g '' C):=image_closure_subset_closure_image g.continuous ⟨y,dense y,rfl⟩
 rwa [ye,gB] at inside

/-- Any finite union of closed triangles that is regular closed
has its entire actual boundary contained in a finite original
edge book. Degenerate supplied triangle carriers are permitted:
discard empty-interior carriers, which cannot fill any missing
open part of a regular closed stock. -/
theorem every_regular_closed_raw_polygonal_region_given_by_any_finite_triangle_cover_has_its_entire_actual_frontier_contained_in_one_finite_original_edge_book
 (K:Set RawCoordinatePair)(reg:closure (interior K)=K)
 (n:ℕ)(v:Fin n→Fin 3→RawCoordinatePair)(cov:K=⋃i,convexHull ℝ (range (v i))):
 ∃S:Finset (RawCoordinatePair×RawCoordinatePair),frontier K⊆normedMaterialSegmentBook S:=by
 classical
 let P(i:Fin n):Set RawCoordinatePair:=convexHull ℝ (range (v i))
 have pc(i:Fin n):IsClosed (P i):=((finite_range (v i)).isCompact_convexHull ℝ).isClosed
 let I:={i:Fin n//(interior (P i)).Nonempty}
 let J:={i:Fin n//interior (P i)=∅}
 let R:Set RawCoordinatePair:=⋃i:I,P i.val
 let Z:Set RawCoordinatePair:=⋃j:J,P j.val
 have cover:K=R∪Z:=by
   rw [cov]
   ext x;constructor
   · intro xm
     obtain ⟨i,im⟩:=mem_iUnion.mp xm
     by_cases h:(interior (P i)).Nonempty
     · exact Or.inl (mem_iUnion.mpr ⟨⟨i,h⟩,im⟩)
     · exact Or.inr (mem_iUnion.mpr ⟨⟨i,not_nonempty_iff_eq_empty.mp h⟩,im⟩)
   · rintro (h|h)
     · obtain ⟨i,im⟩:=mem_iUnion.mp h;exact mem_iUnion.mpr ⟨i.val,im⟩
     · obtain ⟨j,jm⟩:=mem_iUnion.mp h;exact mem_iUnion.mpr ⟨j.val,jm⟩
 have rc:IsClosed R:=isClosed_iUnion_of_finite (fun i=>pc i.val)
 have zempty:interior Z=∅:=by
   have dense:Dense (⋂j:J,(P j.val)ᶜ):=dense_iInter_of_isOpen
     (fun j=>(pc j.val).isOpen_compl) (fun j=>interior_eq_empty_iff_dense_compl.mp j.property)
   apply interior_eq_empty_iff_dense_compl.mpr
   change Dense ((⋃j:J,P j.val)ᶜ)
   rw [compl_iUnion];exact dense
 have exactR:K=R:=by
   have ins:interior K=interior R:=by rw [cover];exact interior_union_isClosed_of_interior_empty rc zempty
   apply subset_antisymm
   · rw [←reg,ins];exact (closure_mono interior_subset).trans rc.closure_eq.le
   · intro x xm;exact cover.symm.le (Or.inl xm)
 have basis(i:I):∃A:AffineBasis (Fin 3) ℝ RawCoordinatePair,(A:Fin 3→RawCoordinatePair)=v i.val:=by
   have full:affineSpan ℝ (range (v i.val))=⊤:=interior_convexHull_nonempty_iff_affineSpan_eq_top.mp i.property
   have vs:vectorSpan ℝ (range (v i.val))=(⊤:Submodule ℝ RawCoordinatePair):=by
     rw [←direction_affineSpan,full,AffineSubspace.direction_top]
   have ind:AffineIndependent ℝ (v i.val):=(affineIndependent_iff_finrank_vectorSpan_eq ℝ (v i.val) (n:=2) (by simp)).mpr (by rw [vs,finrank_top];simp [RawCoordinatePair,Module.finrank_prod])
   exact ⟨⟨v i.val,ind,full⟩,rfl⟩
 let S:Finset (RawCoordinatePair×RawCoordinatePair):=
   Finset.univ.image (fun i:Fin n×Fin 3×Fin 3=>(v i.1 i.2.1,v i.1 i.2.2))
 refine ⟨S,?_⟩
 intro x xm
 have kClosed:IsClosed K:=exactR.symm ▸ rc
 have xk:x∈K:=kClosed.frontier_subset xm
 obtain ⟨i,im⟩:=mem_iUnion.mp (exactR.le xk)
 have on:x∈frontier (P i.val):=⟨subset_closure im,fun h=>xm.2 (interior_mono (fun z zm=>cov.symm.le (mem_iUnion.mpr ⟨i.val,zm⟩)) h)⟩
 obtain ⟨A,av⟩:=basis i
 have e:frontier (P i.val)=(segment ℝ (v i.val 0) (v i.val 1)∪segment ℝ (v i.val 1) (v i.val 2))∪segment ℝ (v i.val 0) (v i.val 2):=by
   change frontier (convexHull ℝ (range (v i.val)))=_
   rw [←av]
   exact every_real_affine_basis_triangle_has_actual_frontier_exactly_the_union_of_its_three_closed_named_edges A
 rw [e] at on
 have edge(a b:Fin 3):segment ℝ (v i.val a) (v i.val b)⊆normedMaterialSegmentBook S:=by
   intro z zm
   exact mem_iUnion.mpr ⟨⟨(v i.val a,v i.val b),Finset.mem_image.mpr ⟨(i.val,a,b),Finset.mem_univ _,rfl⟩⟩,zm⟩
 rcases on with (h|h)|h
 · exact edge 0 1 h
 · exact edge 1 2 h
 · exact edge 0 2 h

/-- The actual intrinsic topological planar polygonal disk,
regardless of the arbitrary triangulated-cover presentation and
even with redundant degenerate carriers, admits one exact
faithful finite-affine square parametrization of its whole
original material region. -/
theorem every_intrinsic_raw_closed_square_disk_given_by_any_finite_triangle_cover_has_an_exact_marked_faithful_finite_affine_square_parametrization
 (K:Set RawCoordinatePair)(H:↥(closedBall (0:RawCoordinatePair) 1)≃ₜK)
 (n:ℕ)(v:Fin n→Fin 3→RawCoordinatePair)(cov:K=⋃i,convexHull ℝ (range (v i))):
 let D:=closedBall (0:RawCoordinatePair) 1
 ∃F:C(D,RawCoordinatePair),Function.Injective F∧range F=K∧HasFiniteAffineReadings D F∧
  ∀x:D,F x∈frontier K↔‖x.val‖=1:=by
 have reg:closure (interior K)=K:=
   (every_intrinsic_closed_raw_square_disk_in_the_raw_plane_is_compact_and_the_closure_of_its_actual_interior K H).2
 obtain ⟨S,sub⟩:=every_regular_closed_raw_polygonal_region_given_by_any_finite_triangle_cover_has_its_entire_actual_frontier_contained_in_one_finite_original_edge_book K reg n v cov
 exact every_topological_closed_raw_square_disk_in_the_raw_plane_whose_actual_frontier_is_contained_in_a_finite_segment_book_has_one_whole_exact_marked_faithful_finite_affine_square_disk_chart K H S sub
end
end GenuineControlledDiskTaming


end

/- Source component Dec30ActualRegisteredBlankWholeOriginalMarkedFiniteAffineDiskChartV3; verified SHA256 df8e535a25c30d4c98c3a5af02c9995480cf8b18d4904b89ad4fdca402038feb. -/
section
open Set Metric Topology 
open OMA.S_mo_395834
namespace GenuineControlledDiskTaming
noncomputable section

/-- Exact elementary centered raw square to the actual registered
two-unit-interval model of a material stock disk, no unspecified
reparametrization. -/
theorem the_actual_centered_raw_square_has_one_exact_homeomorphism_to_the_registered_material_time_square:
 Nonempty (↥(closedBall (0:RawCoordinatePair) 1)≃ₜ(Time×Time)):=by
 let D:=closedBall (0:RawCoordinatePair) 1
 have normBounds(x:D):(-1≤x.val.1∧x.val.1≤1)∧(-1≤x.val.2∧x.val.2≤1):=by
   have h:=mem_closedBall_zero_iff.mp x.property
   rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le] at h
   exact h
 let f:D→Time×Time:=fun x=>
   (⟨(x.val.1+1)/2,⟨by linarith [(normBounds x).1.1],by linarith [(normBounds x).1.2]⟩⟩,
    ⟨(x.val.2+1)/2,⟨by linarith [(normBounds x).2.1],by linarith [(normBounds x).2.2]⟩⟩)
 let g:Time×Time→D:=fun t=>⟨(2*t.1.val-1,2*t.2.val-1),by
   rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
   exact ⟨⟨by linarith [t.1.property.1],by linarith [t.1.property.2]⟩,⟨by linarith [t.2.property.1],by linarith [t.2.property.2]⟩⟩⟩
 have left(x:D):g (f x)=x:=by
   apply Subtype.ext;apply Prod.ext <;>dsimp [g,f] <;>ring
 have right(x:Time×Time):f (g x)=x:=by
   apply Prod.ext <;>apply Subtype.ext <;>dsimp [g,f] <;>ring
 have fc:Continuous f:=by
   apply Continuous.prodMk
   · exact ((continuous_fst.comp continuous_subtype_val).add continuous_const |>.div_const _).subtype_mk _
   · exact ((continuous_snd.comp continuous_subtype_val).add continuous_const |>.div_const _).subtype_mk _
 have gc:Continuous g:=by
   apply Continuous.subtype_mk
   exact ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).prodMk
     ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)
 exact ⟨⟨⟨f,g,left,right⟩,fc,gc⟩⟩

/-- Actual registered Blank: the supplied finite triangle cover
and intrinsic time-square topology yield a faithful exact
finite-affine centered-square chart of the entire original
physical material stock. No convexity, nondegeneracy of all supplied
triangles, or pre-existing polygonal boundary presentation required. -/
theorem every_actual_registered_polygonal_blank_has_one_exact_whole_original_material_faithful_finite_affine_square_parametrization
 (P:Blank):
 let D:=closedBall (0:RawCoordinatePair) 1
 ∃F:C(D,Plane),Function.Injective F∧range F=P.region∧HasFiniteAffineReadings D F∧
  (∀x:D,F x∈frontier P.region↔‖x.val‖=1)∧closure (interior P.region)=P.region:=by
 classical
 dsimp only
 let D:=closedBall (0:RawCoordinatePair) 1
 let e:=originalStockPairLinearEquiv.toContinuousLinearEquiv
 let W:=e.toHomeomorph
 let K:Set RawCoordinatePair:=W '' P.region
 let M(x:K):P.region:=⟨e.symm x.val,by obtain ⟨z,zm,eq⟩:=x.property;rw [←eq];exact e.symm_apply_apply z ▸ zm⟩
 let N(x:P.region):K:=⟨e x.val,mem_image_of_mem W x.property⟩
 have mc:Continuous M:=(e.symm.continuous.comp continuous_subtype_val).subtype_mk _
 have nc:Continuous N:=(e.continuous.comp continuous_subtype_val).subtype_mk _
 have mn(x:P.region):M (N x)=x:=Subtype.ext (e.symm_apply_apply _)
 have nm(x:K):N (M x)=x:=Subtype.ext (e.apply_symm_apply _)
 let J:P.region≃ₜK:=⟨⟨N,M,mn,nm⟩,nc,mc⟩
 obtain ⟨T⟩:=the_actual_centered_raw_square_has_one_exact_homeomorphism_to_the_registered_material_time_square
 obtain ⟨A⟩:=P.disk
 let H:D≃ₜK:=(T.trans A.symm).trans J
 obtain ⟨n,v,cov⟩:=P.polygonal
 let w(i:Fin n)(j:Fin 3):RawCoordinatePair:=e (v i j)
 have kc:K=⋃i,convexHull ℝ (range (w i)):=by
   change e '' P.region=_
   rw [cov,image_iUnion]
   apply iUnion_congr
   intro i
   change e.toLinearMap '' convexHull ℝ (range (v i))=convexHull ℝ (range (w i))
   rw [LinearMap.image_convexHull]
   congr 1
   ext x;constructor
   · rintro ⟨y,⟨j,rfl⟩,rfl⟩;exact ⟨j,rfl⟩
   · rintro ⟨j,rfl⟩;exact ⟨v i j,mem_range_self j,rfl⟩
 obtain ⟨G,gi,gr,gf,gm⟩:=every_intrinsic_raw_closed_square_disk_given_by_any_finite_triangle_cover_has_an_exact_marked_faithful_finite_affine_square_parametrization K H n w kc
 let F:C(D,Plane):=⟨fun x=>e.symm (G x),e.symm.continuous.comp G.continuous⟩
 have fi:Function.Injective F:=e.symm.injective.comp gi
 have fr:range F=P.region:=by
   ext y;constructor
   · rintro ⟨x,rfl⟩
     exact (M ⟨G x,gr.le (mem_range_self x)⟩).property
   · intro ym
     obtain ⟨x,xe⟩:=gr.symm.le (show e y∈K from mem_image_of_mem W ym)
     exact ⟨x,by change e.symm (G x)=y;rw [xe,e.symm_apply_apply]⟩
 have ff:HasFiniteAffineReadings D F:=
   finite_affine_readings_postcompose_actual_affine_map D G gf e.symm.toLinearMap.toAffineMap
 have fm(x:D):F x∈frontier P.region↔‖x.val‖=1:=by
   rw [←gm x]
   have eq:frontier K=W '' frontier P.region:=(W.image_frontier P.region).symm
   rw [eq]
   constructor
   · intro h
     exact ⟨F x,h,e.apply_symm_apply (G x)⟩
   · rintro ⟨y,ym,eq⟩
     have k:F x=y:=by
       change e.symm (G x)=y
       rw [←eq]
       exact e.symm_apply_apply y
     exact k.symm ▸ ym
 have kr:closure (interior K)=K:=
   (every_intrinsic_closed_raw_square_disk_in_the_raw_plane_is_compact_and_the_closure_of_its_actual_interior K H).2
 have pr:closure (interior P.region)=P.region:=by
   have e:W '' closure (interior P.region)=W '' P.region:=by
     rw [W.image_closure,W.image_interior]
     exact kr
   exact W.injective.image_injective e
 exact ⟨F,fi,fr,ff,fm,pr⟩
end
end GenuineControlledDiskTaming



end

/- Exact first source section only from Dec30ExactWholeOriginalLabelDensityIffSpatialDiskImageApproximationJoinedV2; full original SHA256 bb888260ee16143c9d6e060dc244efacf4d5164ac56ca20abad27680b8fe3e75. -/
section
/- Exact source component draft-dec30-every-exact-marked-finite-affine-disk-pair-actual-original-label-approximation-v1.lean -/
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Faithful finite-affine square self-approximation into the exact
same closed material square, for every continuous square
homeomorphism and every prescribed uniform error. -/
theorem every_actual_raw_square_self_homeomorphism_has_arbitrarily_close_faithful_finite_affine_original_label_approximations_into_the_exact_same_square :
 let D:=closedBall (0:RawCoordinatePair) 1
 ∀h:D≃ₜD,∀ε:ℝ,0 < ε → ∃P:C(D,RawCoordinatePair),
  Function.Injective P ∧ (∀x:D,P x ∈ D) ∧ 
  (∀x:D,dist (P x) (h x).val < ε) ∧ HasFiniteAffineReadings D P:=by
 apply whole_raw_plane_homeomorphism_finite_affine_approximation_on_the_actual_square_gives_faithful_finite_affine_approximation_of_all_square_self_homeomorphisms_into_that_same_square
 intro H ε ep
 exact every_faithful_continuous_whole_raw_plane_drawing_has_arbitrarily_close_faithful_finite_affine_original_label_approximations_on_the_actual_centered_square
   ⟨H,H.continuous⟩ H.injective ε ep

/-- Actual original-label correspondence between any two exact
finite-affine disk charts in unrelated ambient Euclidean spaces
can be approximated arbitrarily closely by faithful finite-affine
drawings with image contained in the exact target marked disk.
The old labels are not assumed piecewise affine. -/
theorem every_original_material_label_homeomorphism_between_any_two_exact_finite_affine_marked_disk_charts_has_arbitrarily_close_faithful_finite_affine_approximations_into_that_exact_target_disk
 {E V:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
 [NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]:
 let D:=closedBall (0:RawCoordinatePair) 1
 ∀(K:Set E)(F:C(D,E))(G:C(D,V)),Function.Injective F → Function.Injective G → 
 range F=K → HasFiniteAffineReadings D F → HasFiniteAffineReadings D G → 
 ∀h:K≃ₜD,∀ε:ℝ,0 < ε → 
 ∃H:C(K,V),Function.Injective H ∧ HasFiniteAffineReadings K H ∧ 
  range H ⊆ range G ∧ ∀x:K,dist (H x) (G (h x)) < ε:=by
 exact planar_square_self_homeomorphism_finite_affine_approximation_into_the_square_gives_original_label_finite_affine_approximation_between_every_two_exact_marked_finite_affine_disk_charts
  every_actual_raw_square_self_homeomorphism_has_arbitrarily_close_faithful_finite_affine_original_label_approximations_into_the_exact_same_square
end
end GenuineControlledDiskTaming

end


end

/- Exact literal bridge from Dec30LiteralOriginalFullRankLabelReplacementInsideExactSpatialDiskImageV1; original SHA256 ced30d6c7edeabb789902772c710a3b065e2727cd4ebe277bc6cdc06efaf93de. -/
section
open Set Metric Topology 
open OMA.S_mo_395834
namespace GenuineControlledDiskTaming
noncomputable section

/-- Only original-label replacement on a target image already
given with one exact whole-square finite-affine low-level chart.
No approximation or global ambient extension of the target image
is assumed. The continuous old original-label correspondence
may be arbitrary. -/
def stockHasExactParametrizedTargetOriginalLabelTransfer : Prop :=
 let D := closedBall (0 : ℝ × ℝ) 1
 ∀ (P : Blank) (G : C(D, Space)), Function.Injective G →
   (∃ (m : ℕ) (R : Fin m → Set (ℝ × ℝ)) (B : Fin m → (ℝ × ℝ) →ᵃ[ℝ] Space),
     D = ⋃ i, R i ∧ (∀ i, IsClosed (R i) ∧ Convex ℝ (R i)) ∧
     ∀ i (x : D), x.val ∈ R i → G x = B i x.val) →
   ∀ (k : P.region ≃ₜ D) (d : ℝ), 0 < d →
   ∃ h : C(P.region, Space), Function.Injective h ∧
     range h ⊆ range G ∧ (∀ x, dist (h x) (G (k x)) < d) ∧
     ∃ (n : ℕ) (Q : Fin n → Set Plane) (A : Fin n → Plane →ᵃ[ℝ] Space),
       P.region = ⋃ i, Q i ∧ (∀ i, IsClosed (Q i) ∧ Convex ℝ (Q i)) ∧
       (∀ i (x : P.region), x.val ∈ Q i → h x = A i x.val) ∧
       ∀ i, Function.Injective (A i).linear

/-- The nontrivial exact original-label bridge is proved
unconditionally: every actual Blank, including arbitrary
nonconvex polygonal stock, has faithful finite-affine label
approximants inside any already-charted target embedded disk. -/
theorem every_exact_target_finite_affine_spatial_disk_with_an_arbitrary_old_marked_label_homeomorphism_has_original_full_rank_finite_affine_label_approximants :
 stockHasExactParametrizedTargetOriginalLabelTransfer := by
 intro P G gi gf k d dp
 have gf' : HasFiniteAffineReadings (closedBall (0 : RawCoordinatePair) 1) G := gf
 obtain ⟨F,fi,fr,ff,_,reg⟩ :=
   every_actual_registered_polygonal_blank_has_one_exact_whole_original_material_faithful_finite_affine_square_parametrization P
 obtain ⟨h,hi,hf,hsub,near⟩ :=
   every_original_material_label_homeomorphism_between_any_two_exact_finite_affine_marked_disk_charts_has_arbitrarily_close_faithful_finite_affine_approximations_into_that_exact_target_disk
     P.region F G fi gi fr ff gf' k d dp
 obtain ⟨n,Q,A,cov,qc,on,ai⟩ :=
   every_faithful_finite_affine_drawing_of_a_regular_closed_finite_dimensional_real_stock_has_an_exact_finite_closed_convex_carrier_bank_with_all_linear_carriers_injective
     P.region reg h hi hf
 exact ⟨h,hi,hsub,near,n,Q,A,cov,qc,on,ai⟩

end
end GenuineControlledDiskTaming

end

theorem OMA.solution : OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  GenuineControlledDiskTaming.every_exact_target_finite_affine_spatial_disk_with_an_arbitrary_old_marked_label_homeomorphism_has_original_full_rank_finite_affine_label_approximants
