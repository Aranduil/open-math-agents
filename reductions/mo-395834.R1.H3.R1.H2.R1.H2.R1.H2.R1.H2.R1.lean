import OMAReductions.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
For the polygonal folding problem of Nandakumar R, formalized by Vol Case.
Credit: @damred for the earlier marked-disk reductions and planar open
mapping proof (#394540), and the geometric supporting lemmas. Every
auxiliary map is a local let in a genuine supporting lemma; the only
declared definitions are the two explicit mathematical hypotheses. The actual
strict-interior local camera-cleanup condition is unchanged.
-/
open Set Filter Topology Metric OMA.S_mo_395834 OMA.R_mo_395834_R1_H3_R1_H2_R1
open scoped NNReal
namespace OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mo_395834 Set Metric Topology 

noncomputable section

/-- Controlled planar motion of the actual standard closed disk,
with any injective continuous planar parametrization. The target need
not be convex or known in advance. No prescribed rim behavior. -/
def H1 : Prop :=
  ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀w:C({z:ℂ // ‖z‖≤1},ℂ),Function.Injective w→
  (∀p:{z:ℂ // ‖z‖≤1},dist (w p) p.val≤δ)→∃H:ℂ≃ₜℂ,
  (∀p:{z:ℂ // ‖z‖≤1},H (w p)=p.val) ∧ (∀z:ℂ,dist (H z) z<ε)

/-- The remaining geometric cleanup need satisfy ONLY local separation
tests in the strictly interior material. The projected perimeter can
self-intersect; no distant-pair comparisons or shape are supplied. -/
def H2 : Prop :=
  ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀O:OpenPartialHomeomorph Space Space,
  (∀u∈closedBall (0:Plane) 1,flat u∈O.source ∧ dist (O (flat u)) (flat u)<δ) →
  ∃G:Space≃ₜSpace,(∀p,dist (G p) p<ε) ∧
  let read:Space→ℂ:=fun q=>(Complex.orthonormalBasisOneI.repr:ℂ≃ₗᵢ[ℝ]Plane).symm (!₂[q 0,q 1])
  let w:=fun p:{z:ℂ // ‖z‖≤1}=>read (G (O (flat ((Complex.orthonormalBasisOneI.repr:ℂ≃ₗᵢ[ℝ]Plane) p.val))))
  ∀p:{z:ℂ // ‖z‖≤1},‖p.val‖<1→∃N:Set {z:ℂ // ‖z‖≤1},IsOpen N ∧ p∈N ∧ N.InjOn w

theorem bounded_scalar_motion_factors_through_an_actual_compact_screen
    {Y B:Type*}[TopologicalSpace Y][CompactSpace Y][TopologicalSpace B][T2Space B][NormalSpace B]
    (p:C(Y,B))(f:C(Y,ℝ))(d:ℝ)(dp:0≤d)(small:∀y,|f y|≤d)
    (compatible:∀a b,p a=p b → f a=f b) : ∃k:C(B,ℝ),(∀y,k (p y)=f y) ∧ ∀b,|k b|≤d := by
  classical
  classical
  let S:=range p
  let π:Y→↥S:=fun y=>⟨p y,mem_range_self y⟩
  have pq:Continuous π:=p.continuous.subtype_mk _
  have ps:Function.Surjective π:=by rintro ⟨_,y,rfl⟩;exact ⟨y,rfl⟩
  have quotient:Topology.IsQuotientMap π:=(pq.isClosedMap.isQuotientMap pq ps)
  let v:↥S→ℝ:=fun z=>f ((ps z).choose)
  have vf(y:Y):v (π y)=f y:=compatible _ _ (congrArg Subtype.val (ps (π y)).choose_spec)
  have vc:Continuous v:=quotient.continuous_iff.mpr (f.continuous.congr (fun y=>(vf y).symm))
  let V:C(↥S,ℝ):=⟨v,vc⟩
  have vb(z:↥S):V z∈Icc (-d) d:=abs_le.mp (small _)
  have ne:(Icc (-d) d).Nonempty:=⟨0,neg_nonpos.mpr dp,dp⟩
  obtain ⟨k,kb,ek⟩:=V.exists_restrict_eq_forall_mem_of_closed vb ne (isCompact_range p.continuous).isClosed
  refine ⟨k,?_,fun b=>abs_le.mpr (kb b)⟩
  intro y;exact (congrArg (fun z:C(↥S,ℝ)=>z (π y)) ek).trans (vf y)

theorem wetXY_ct :
  let wetXY(q:Space):Plane:=!₂[q 0,q 1]
  Continuous wetXY := by
  classical
  dsimp only
  let wetXY(q:Space):Plane:=!₂[q 0,q 1]
  change Continuous wetXY
  change Continuous (fun q:Space=>WithLp.toLp 2 ![q 0,q 1]);fun_prop

theorem standard_plate_stability_gives_every_spatial_affine_calibration_with_the_actual_raw_round_metric :
  let DiskChart (D:Set Plane)(e:Plane→Space):Prop :=
   ∃O:OpenPartialHomeomorph Space Space,∀u∈D,flat u∈O.source ∧ e u=O (flat u)
  let SmallAmbientDiskStability:Prop :=
   ∀(c:Plane)(ρ:ℝ),0<ρ→∀A:Plane→ᵃⁱ[ℝ]Space,∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧
   ∀e:Plane→Space,DiskChart (closedBall c ρ) e→
   (∀u∈closedBall c ρ, dist (e u) (A u)<δ)→
   ∃H:Space≃ₜSpace,(∀z,dist (H z) z<ε) ∧ ∀u∈closedBall c ρ,H (e u)=A u
  let UnitPlateStability:Prop:=
   ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀O:OpenPartialHomeomorph Space Space,
   (∀u∈closedBall (0:Plane) 1,flat u∈O.source ∧ dist (O (flat u)) (flat u)<δ)→
   ∃H:Space≃ₜSpace,(∀z,dist (H z) z<ε) ∧ ∀u∈closedBall (0:Plane) 1,H (O (flat u))=flat u
  ∀ (unit:UnitPlateStability), SmallAmbientDiskStability := by
  classical
  dsimp only
  intro unit
  let DiskChart (D:Set Plane)(e:Plane→Space):Prop :=
   ∃O:OpenPartialHomeomorph Space Space,∀u∈D,flat u∈O.source ∧ e u=O (flat u)
  let SmallAmbientDiskStability:Prop :=
   ∀(c:Plane)(ρ:ℝ),0<ρ→∀A:Plane→ᵃⁱ[ℝ]Space,∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧
   ∀e:Plane→Space,DiskChart (closedBall c ρ) e→
   (∀u∈closedBall c ρ, dist (e u) (A u)<δ)→
   ∃H:Space≃ₜSpace,(∀z,dist (H z) z<ε) ∧ ∀u∈closedBall c ρ,H (e u)=A u
  let twoSidedPhysicalFrame (c:Plane)(d:ℝ)(dp:0<d)(Q:Space≃ᵢSpace):Space≃ₜSpace:=
   let B:Space≃ₜSpace:=
    {toFun:=fun x=>d • x
     invFun:=fun x=>d⁻¹ • x
     left_inv:=by intro x;simp [smul_smul,dp.ne']
     right_inv:=by intro x;simp [smul_smul,dp.ne']
     continuous_toFun:=by fun_prop
     continuous_invFun:=by fun_prop}
   (B.trans (Homeomorph.addLeft (flat c))).trans Q.toHomeomorph
  let UnitPlateStability:Prop:=
   ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀O:OpenPartialHomeomorph Space Space,
   (∀u∈closedBall (0:Plane) 1,flat u∈O.source ∧ dist (O (flat u)) (flat u)<δ)→
   ∃H:Space≃ₜSpace,(∀z,dist (H z) z<ε) ∧ ∀u∈closedBall (0:Plane) 1,H (O (flat u))=flat u
  change SmallAmbientDiskStability
  intro c ρ pos A ε ep
  obtain ⟨Q,_,_,_,qa,qk⟩:=every_affine_isometry_of_the_original_sheet_has_an_actual_rigid_ambient_path A
  have rigid(x:Plane):Q (flat x)=A x:=(qk (flat x)).symm.trans (qa x)
  let S:=twoSidedPhysicalFrame c ρ pos (IsometryEquiv.refl Space)
  let T:Space≃ₜSpace:=S.trans Q.toHomeomorph
  let raw:Plane→Plane:=fun u=>c+ρ • u
  have Sflat(u:Plane):S (flat u)=flat (raw u):=by
    change flat c+ρ • flat u=flat (c+ρ • u)
    ext k;fin_cases k <;>simp [flat]
  have Tflat(u:Plane):T (flat u)=A (raw u):=by
    change Q (S (flat u))=A (raw u);rw [Sflat,rigid]
  have simS(x y:Space):dist (S x) (S y)=ρ*dist x y:=by
    change dist (flat c+ρ • x) (flat c+ρ • y)=ρ*dist x y
    rw [dist_eq_norm,show (flat c+ρ • x)-(flat c+ρ • y)=ρ • (x-y) by rw[smul_sub];abel,norm_smul,Real.norm_eq_abs,abs_of_pos pos,dist_eq_norm]
  have simT(x y:Space):dist (T x) (T y)=ρ*dist x y:=by
    change dist (Q (S x)) (Q (S y))=ρ*dist x y;rw [Q.dist_eq,simS]
  have inb(u:Plane)(mb:u∈closedBall (0:Plane) 1):raw u∈closedBall c ρ:=by
    have h:‖u‖≤1:=by simpa only [mem_closedBall,dist_zero_right] using mb
    change dist (c+ρ • u) c≤ρ
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos pos]
    exact mul_le_of_le_one_right pos.le h
  have covers(u:Plane)(mu:u∈closedBall c ρ):∃v∈closedBall (0:Plane) 1,raw v=u:=by
    let v:=ρ⁻¹ • (u-c)
    have b:‖u-c‖≤ρ:=by simpa only [mem_closedBall,dist_eq_norm] using mu
    refine ⟨v,?_,?_⟩
    · change dist (ρ⁻¹ • (u-c)) 0≤1
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)]
      calc ρ⁻¹*‖u-c‖≤ρ⁻¹*ρ:=mul_le_mul_of_nonneg_left b (inv_nonneg.mpr pos.le)
           _=1:=inv_mul_cancel₀ pos.ne'
    · change c+ρ • (ρ⁻¹ • (u-c))=u
      rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul];abel
  obtain ⟨d,dp,act⟩:=unit (ε/ρ) (div_pos ep pos)
  refine ⟨ρ*d,mul_pos pos dp,?_⟩
  intro e chart near
  obtain ⟨O,whole⟩:=chart
  let V:=S.toOpenPartialHomeomorph.trans (O.trans T.symm.toOpenPartialHomeomorph)
  have read(u:Plane)(mu:u∈closedBall (0:Plane) 1):V (flat u)=T.symm (e (raw u)):=by
    change T.symm (O (S (flat u)))=T.symm (e (raw u))
    rw[Sflat,(whole _ (inb u mu)).2]
  have good:∀u∈closedBall (0:Plane) 1,flat u∈V.source ∧ dist (V (flat u)) (flat u)<d:=by
    intro u mu;constructor
    · refine ⟨mem_univ _,?_,mem_univ _⟩
      change S (flat u)∈O.source;rw [Sflat];exact (whole _ (inb u mu)).1
    · rw [read u mu]
      have cmp:=simT (T.symm (e (raw u))) (flat u)
      rw [T.apply_symm_apply,Tflat] at cmp
      by_contra! h
      have bad:=mul_le_mul_of_nonneg_left h pos.le
      linarith only [bad,cmp,near _ (inb u mu)]
  obtain ⟨H,small,matchAll⟩:=act V good
  let F:=T.symm.trans (H.trans T)
  refine ⟨F,?_,?_⟩
  · intro z
    change dist (T (H (T.symm z))) z<ε
    have k:=simT (H (T.symm z)) (T.symm z)
    rw [T.apply_symm_apply] at k;rw[k]
    have b:dist (H (T.symm z)) (T.symm z)*ρ<ε:=(lt_div_iff₀ pos).mp (small _)
    simpa only [mul_comm ρ] using b
  · intro u mu
    obtain ⟨v,mv,rfl⟩:=covers u mu
    change T (H (T.symm (e (raw v))))=A (raw v)
    rw [←read v mv,matchAll v mv,Tflat]

theorem wetComplexRead_ct :
  let wetXY(q:Space):Plane:=!₂[q 0,q 1]
  let roundComplexRead:ℂ≃ₗᵢ[ℝ]Plane:=Complex.orthonormalBasisOneI.repr
  let wetComplexRead(q:Space):ℂ:=roundComplexRead.symm (wetXY q)
  Continuous wetComplexRead := by
  classical
  dsimp only
  let wetXY(q:Space):Plane:=!₂[q 0,q 1]
  let roundComplexRead:ℂ≃ₗᵢ[ℝ]Plane:=Complex.orthonormalBasisOneI.repr
  let wetComplexRead(q:Space):ℂ:=roundComplexRead.symm (wetXY q)
  change Continuous wetComplexRead
  exact roundComplexRead.symm.continuous.comp wetXY_ct

theorem wetComplexRead_flat :
  let wetXY(q:Space):Plane:=!₂[q 0,q 1]
  let roundComplexRead:ℂ≃ₗᵢ[ℝ]Plane:=Complex.orthonormalBasisOneI.repr
  let wetComplexRead(q:Space):ℂ:=roundComplexRead.symm (wetXY q)
  ∀ (z:ℂ), wetComplexRead (flat (roundComplexRead z))=z := by
  classical
  dsimp only
  intro z
  let wetXY(q:Space):Plane:=!₂[q 0,q 1]
  let roundComplexRead:ℂ≃ₗᵢ[ℝ]Plane:=Complex.orthonormalBasisOneI.repr
  let wetComplexRead(q:Space):ℂ:=roundComplexRead.symm (wetXY q)
  change wetComplexRead (flat (roundComplexRead z))=z
  apply roundComplexRead.injective
  change roundComplexRead (roundComplexRead.symm (wetXY (flat (roundComplexRead z))))=_
  rw [roundComplexRead.apply_symm_apply];ext i;fin_cases i <;>rfl

theorem wetComplexRead_nonexpanding :
  let wetXY(q:Space):Plane:=!₂[q 0,q 1]
  let roundComplexRead:ℂ≃ₗᵢ[ℝ]Plane:=Complex.orthonormalBasisOneI.repr
  let wetComplexRead(q:Space):ℂ:=roundComplexRead.symm (wetXY q)
  ∀ (z w:Space), dist (wetComplexRead z) (wetComplexRead w)≤dist z w := by
  classical
  dsimp only
  intro z w
  let wetXY(q:Space):Plane:=!₂[q 0,q 1]
  let roundComplexRead:ℂ≃ₗᵢ[ℝ]Plane:=Complex.orthonormalBasisOneI.repr
  let wetComplexRead(q:Space):ℂ:=roundComplexRead.symm (wetXY q)
  change dist (wetComplexRead z) (wetComplexRead w)≤dist z w
  change dist (roundComplexRead.symm (wetXY z)) (roundComplexRead.symm (wetXY w))≤_
  rw [roundComplexRead.symm.isometry.dist_eq]
  have s:dist (wetXY z) (wetXY w)^2≤dist z w^2:=by
   rw [EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq]
   simp only [Fin.sum_univ_two,Fin.sum_univ_three]
   change dist (z 0) (w 0)^2+dist (z 1) (w 1)^2≤dist (z 0) (w 0)^2+dist (z 1) (w 1)^2+dist (z 2) (w 2)^2
   linarith [sq_nonneg (dist (z 2) (w 2))]
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp s

theorem controlled_horizontal_return_of_an_injectively_shadowed_actual_compact_stock_implies_controlled_spatial_return_on_every_material_label :
  let wetXY(q:Space):Plane:=!₂[q 0,q 1]
  let roundComplexRead:ℂ≃ₗᵢ[ℝ]Plane:=Complex.orthonormalBasisOneI.repr
  let wetComplexRead(q:Space):ℂ:=roundComplexRead.symm (wetXY q)
  ∀ {X:Type*}[TopologicalSpace X][CompactSpace X]
    (f:C(X,Space))(raw:C(X,ℂ))(pi:Function.Injective (fun p=>wetComplexRead (f p)))
    (E:ℂ≃ₜℂ)(correct:∀p,E (wetComplexRead (f p))=raw p)(d h:ℝ)(dp:0≤d)(hp:0≤h)
    (bound:∀z,dist (E z) z≤d)(heights:∀p,|f p 2|≤h), ∃H:Space≃ₜSpace,(∀p,H (f p)=flat (roundComplexRead (raw p))) ∧
    ∀z,dist (H z) z≤Real.sqrt (d^2+h^2) := by
  classical
  dsimp only
  intro X a3LocalInst1 a3LocalInst2 f raw pi E correct d h dp hp bound heights
  let materialPlaneAndNormal:(Plane×ℝ)≃ₗ[ℝ]Space := {
    toFun x:=!₂[x.1 0,x.1 1,x.2]
    invFun x:=(!₂[x 0,x 1],x 2)
    map_add' x y:=by ext j;fin_cases j <;>rfl
    map_smul' t x:=by ext j;fin_cases j <;>rfl
    left_inv x:=by
      rcases x with ⟨u,z⟩
      apply Prod.ext
      · ext j;fin_cases j <;>rfl
      · rfl
    right_inv x:=by ext j;fin_cases j <;>rfl
   }
  let wetXY(q:Space):Plane:=!₂[q 0,q 1]
  let roundComplexRead:ℂ≃ₗᵢ[ℝ]Plane:=Complex.orthonormalBasisOneI.repr
  let wetComplexRead(q:Space):ℂ:=roundComplexRead.symm (wetXY q)
  change ∃H:Space≃ₜSpace,(∀p,H (f p)=flat (roundComplexRead (raw p))) ∧
       ∀z,dist (H z) z≤Real.sqrt (d^2+h^2)
  let w:C(X,ℂ):=⟨fun p=>wetComplexRead (f p),wetComplexRead_ct.comp f.continuous⟩
  let b:C(X,ℝ):=⟨fun p=>f p 2,by fun_prop⟩
  obtain ⟨k,read,ks⟩:=bounded_scalar_motion_factors_through_an_actual_compact_screen w b h hp heights (fun p q eq=>congrArg b (pi eq))
  let V:(ℂ×ℝ)≃ₜ(ℂ×ℝ):={
   toFun:=fun z=>(E z.1,z.2-k z.1)
   invFun:=fun z=>(E.symm z.1,z.2+k (E.symm z.1))
   left_inv:=fun z=>by simp
   right_inv:=fun z=>by simp
   continuous_toFun:=by exact (E.continuous.comp continuous_fst).prodMk (continuous_snd.sub (k.continuous.comp continuous_fst))
   continuous_invFun:=by exact (E.symm.continuous.comp continuous_fst).prodMk (continuous_snd.add (k.continuous.comp (E.symm.continuous.comp continuous_fst)))}
  let M:Space≃ₜ(ℂ×ℝ):=materialPlaneAndNormal.toContinuousLinearEquiv.toHomeomorph.symm.trans (roundComplexRead.symm.toHomeomorph.prodCongr (Homeomorph.refl ℝ))
  let H:Space≃ₜSpace:=(M.trans V).trans M.symm
  have seen(z:Space):wetComplexRead (H z)=E (wetComplexRead z) ∧ H z 2=z 2-k (wetComplexRead z):=by
   have eq:M (H z)=V (M z):=M.apply_symm_apply _
   exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  have phys(z:Space):dist (H z) z^2=dist (wetComplexRead (H z)) (wetComplexRead z)^2+(H z 2-z 2)^2:=by
    change dist (H z) z^2=dist (roundComplexRead.symm (wetXY (H z))) (roundComplexRead.symm (wetXY z))^2+_
    rw [roundComplexRead.symm.isometry.dist_eq,EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_two,Fin.sum_univ_three,Real.dist_eq,sq_abs];rfl
  refine ⟨H,?_,?_⟩
  · intro p;apply M.injective;rw [show M (H (f p))=V (M (f p)) from M.apply_symm_apply _]
    change (E (wetComplexRead (f p)),f p 2-k (w p))=(wetComplexRead (flat (roundComplexRead (raw p))),0)
    have q:wetComplexRead (flat (roundComplexRead (raw p)))=raw p:=wetComplexRead_flat (raw p)
    rw [correct,read,q];change (raw p,f p 2-f p 2)=_;rw [sub_self]
  · intro z;have eq:=phys z;rw [(seen z).1,(seen z).2] at eq
    have hh:(z 2-k (wetComplexRead z)-z 2)^2≤h^2:=by
     rw [show z 2-k (wetComplexRead z)-z 2= -k (wetComplexRead z) by ring,neg_sq]
     exact sq_le_sq.mpr (by simpa [abs_of_nonneg hp] using ks (wetComplexRead z))
    have ss:dist (E (wetComplexRead z)) (wetComplexRead z)^2≤d^2:=(sq_le_sq₀ dist_nonneg dp).mpr (bound _)
    apply (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)];linarith

theorem parametric_small_shadowed_spatial_return_from_pure_planar_stability :
  let wetXY(q:Space):Plane:=!₂[q 0,q 1]
  let RawRoundDisk:={z:ℂ // ‖z‖≤1}
  let roundComplexRead:ℂ≃ₗᵢ[ℝ]Plane:=Complex.orthonormalBasisOneI.repr
  let wetComplexRead(q:Space):ℂ:=roundComplexRead.symm (wetXY q)
  let SmallPlanarDiskReturn:Prop:=
   ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀w:C(RawRoundDisk,ℂ),Function.Injective w→
   (∀p:RawRoundDisk,dist (w p) p.val≤δ)→∃H:ℂ≃ₜℂ,
   (∀p:RawRoundDisk,H (w p)=p.val) ∧ (∀z:ℂ,dist (H z) z<ε)
  ∀ (planar:SmallPlanarDiskReturn)(ε:ℝ)(ep:0<ε), ∃δ:ℝ,0<δ ∧ ∀f:C(RawRoundDisk,Space),
    (∀p,dist (f p) (flat (roundComplexRead p.val))<δ) →
    Function.Injective (fun p=>wetComplexRead (f p)) →
    ∃H:Space≃ₜSpace,(∀z,dist (H z) z<ε) ∧ ∀p,H (f p)=flat (roundComplexRead p.val) := by
  classical
  dsimp only
  intro planar ε ep
  let wetXY(q:Space):Plane:=!₂[q 0,q 1]
  let RawRoundDisk:={z:ℂ // ‖z‖≤1}
  let roundComplexRead:ℂ≃ₗᵢ[ℝ]Plane:=Complex.orthonormalBasisOneI.repr
  let wetComplexRead(q:Space):ℂ:=roundComplexRead.symm (wetXY q)
  let SmallPlanarDiskReturn:Prop:=
   ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀w:C(RawRoundDisk,ℂ),Function.Injective w→
   (∀p:RawRoundDisk,dist (w p) p.val≤δ)→∃H:ℂ≃ₜℂ,
   (∀p:RawRoundDisk,H (w p)=p.val) ∧ (∀z:ℂ,dist (H z) z<ε)
  change ∃δ:ℝ,0<δ ∧ ∀f:C(RawRoundDisk,Space),
     (∀p,dist (f p) (flat (roundComplexRead p.val))<δ) →
     Function.Injective (fun p=>wetComplexRead (f p)) →
     ∃H:Space≃ₜSpace,(∀z,dist (H z) z<ε) ∧ ∀p,H (f p)=flat (roundComplexRead p.val)
  obtain ⟨d,dp,act⟩:=planar (ε/3) (by linarith)
  let D:Set ℂ:={z|‖z‖≤1}
  have dc:IsCompact D:=by simpa [D,closedBall,dist_zero_right] using isCompact_closedBall (0:ℂ) 1
  letI:CompactSpace RawRoundDisk:=isCompact_iff_compactSpace.mp dc
  refine ⟨min d (ε/3),lt_min dp (by linarith),?_⟩;intro f close inj
  let w:C(RawRoundDisk,ℂ):=⟨fun p=>wetComplexRead (f p),wetComplexRead_ct.comp f.continuous⟩
  have near(p:RawRoundDisk):dist (w p) p.val≤d:=by
    have h:=(wetComplexRead_nonexpanding (f p) (flat (roundComplexRead p.val))).trans_lt (close p)
    rw [wetComplexRead_flat] at h;exact h.le.trans (min_le_left _ _)
  obtain ⟨E,correct,small⟩:=act w inj near
  let raw:C(RawRoundDisk,ℂ):=⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨H,total,budget⟩:=controlled_horizontal_return_of_an_injectively_shadowed_actual_compact_stock_implies_controlled_spatial_return_on_every_material_label f raw inj E correct (ε/3) (ε/3) (by linarith) (by linarith) (fun z=>(small z).le)
    (fun p=>by have k:dist (f p 2) ((flat (roundComplexRead p.val)) 2)≤dist (f p) (flat (roundComplexRead p.val)):=PiLp.dist_apply_le _ _ 2
               change dist (f p 2) 0≤_ at k;rw [Real.dist_eq,sub_zero] at k
               exact (k.trans (close p).le).trans (min_le_right _ _))
  refine ⟨H,fun z=>(budget z).trans_lt ?_,total⟩
  apply (Real.sqrt_lt' ep).mpr;nlinarith [sq_pos_of_pos ep]

theorem literal_plate_with_faithful_shadow_from_pure_planar_stability :
  let wetXY(q:Space):Plane:=!₂[q 0,q 1]
  let RawRoundDisk:={z:ℂ // ‖z‖≤1}
  let SmallPlanarDiskReturn:Prop:=
   ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀w:C(RawRoundDisk,ℂ),Function.Injective w→
   (∀p:RawRoundDisk,dist (w p) p.val≤δ)→∃H:ℂ≃ₜℂ,
   (∀p:RawRoundDisk,H (w p)=p.val) ∧ (∀z:ℂ,dist (H z) z<ε)
  ∀ (planar:SmallPlanarDiskReturn)(ε:ℝ)(ep:0<ε), ∃δ:ℝ,0<δ ∧ ∀O:OpenPartialHomeomorph Space Space,
    (∀u∈closedBall (0:Plane) 1,flat u∈O.source ∧ dist (O (flat u)) (flat u)<δ) →
    Set.InjOn (fun u:Plane=>wetXY (O (flat u))) (closedBall 0 1) →
    ∃H:Space≃ₜSpace,(∀z,dist (H z) z<ε) ∧ ∀u∈closedBall (0:Plane) 1,H (O (flat u))=flat u := by
  classical
  dsimp only
  intro planar ε ep
  let wetXY(q:Space):Plane:=!₂[q 0,q 1]
  let RawRoundDisk:={z:ℂ // ‖z‖≤1}
  let roundComplexRead:ℂ≃ₗᵢ[ℝ]Plane:=Complex.orthonormalBasisOneI.repr
  let wetComplexRead(q:Space):ℂ:=roundComplexRead.symm (wetXY q)
  let SmallPlanarDiskReturn:Prop:=
   ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀w:C(RawRoundDisk,ℂ),Function.Injective w→
   (∀p:RawRoundDisk,dist (w p) p.val≤δ)→∃H:ℂ≃ₜℂ,
   (∀p:RawRoundDisk,H (w p)=p.val) ∧ (∀z:ℂ,dist (H z) z<ε)
  change ∃δ:ℝ,0<δ ∧ ∀O:OpenPartialHomeomorph Space Space,
     (∀u∈closedBall (0:Plane) 1,flat u∈O.source ∧ dist (O (flat u)) (flat u)<δ) →
     Set.InjOn (fun u:Plane=>wetXY (O (flat u))) (closedBall 0 1) →
     ∃H:Space≃ₜSpace,(∀z,dist (H z) z<ε) ∧ ∀u∈closedBall (0:Plane) 1,H (O (flat u))=flat u
  obtain ⟨d,dp,act⟩:=parametric_small_shadowed_spatial_return_from_pure_planar_stability planar ε ep
  refine ⟨d,dp,?_⟩
  intro O near inj
  have inside(p:RawRoundDisk):roundComplexRead p.val∈closedBall (0:Plane) 1:=by
    rw [mem_closedBall,dist_zero_right,roundComplexRead.norm_map];exact p.property
  have all(u:Plane)(m:u∈closedBall (0:Plane) 1):∃p:RawRoundDisk,roundComplexRead p.val=u:=by
    have k:‖roundComplexRead.symm u‖≤1:=by rw [roundComplexRead.symm.norm_map];simpa using m
    exact ⟨⟨roundComplexRead.symm u,k⟩,roundComplexRead.apply_symm_apply _⟩
  have vc:Continuous (fun p:RawRoundDisk=>p.val):=continuous_subtype_val
  have fc:Continuous flat:=by
    change Continuous (fun p:Plane=>WithLp.toLp 2 ![p 0,p 1,(0:ℝ)])
    fun_prop
  have cflat:Continuous (fun p:RawRoundDisk=>flat (roundComplexRead p.val)):=
    fc.comp (roundComplexRead.continuous.comp vc)
  let f:C(RawRoundDisk,Space):=⟨fun p=>O (flat (roundComplexRead p.val)),O.continuousOn.comp_continuous cflat (fun p=>(near _ (inside p)).1)⟩
  have inject:Function.Injective (fun p=>wetComplexRead (f p)):=by
    intro p q eq
    exact Subtype.ext (roundComplexRead.injective (inj (inside p) (inside q) (roundComplexRead.symm.injective eq)))
  obtain ⟨H,total,matchH⟩:=act f (fun p=>(near _ (inside p)).2) inject
  refine ⟨H,total,?_⟩
  intro u m;obtain ⟨p,rfl⟩:=all u m;exact matchH p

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

theorem open_range_of_a_true_injective_unparametrized_complex_surface_patch
 {U:Set ℂ}(uo:IsOpen U)(f:C(↥U,ℂ))(fi:Function.Injective f) : IsOpen (range f) := by
  classical
  let A:ℂ≃ₜPlane:=Complex.orthonormalBasisOneI.repr.toHomeomorph
  let V:Set Plane:=A.symm ⁻¹' U
  have vo:IsOpen V:=uo.preimage A.symm.continuous
  let j:C(↥V,↥U):=⟨fun z=>⟨A.symm z.val,z.property⟩,(A.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let F:C(↥V,Plane):=⟨fun z=>A (f (j z)),A.continuous.comp (f.continuous.comp j.continuous)⟩
  have inj:Function.Injective F:=by
    intro x y he;have q:=fi (A.injective he)
    exact Subtype.ext (A.symm.injective (congrArg (fun w:↥U=>w.val) q))
  have ro: IsOpen (range F):=(every_injective_continuous_drawing_of_an_open_original_planar_material_set_into_the_plane_is_a_genuine_open_embedding vo F inj).isOpen_range
  have same:range f=A ⁻¹' range F:=by
   ext q;constructor
   · rintro ⟨p,rfl⟩
     let x:↥V:=⟨A p.val,by change A.symm (A p.val)∈U;rw [A.symm_apply_apply];exact p.property⟩
     have e:j x=p:=Subtype.ext (A.symm_apply_apply p.val)
     exact ⟨x,show A (f (j x))=A (f p) by rw[e]⟩
   · rintro ⟨p,eq⟩;exact ⟨j p,A.injective eq⟩
  rw [same];exact ro.preimage A.continuous

theorem faithful_complex_camera_of_any_open_planar_patch_is_an_open_embedding
 {U:Set ℂ}(uo:IsOpen U)(f:C(↥U,ℂ))(fi:Function.Injective f) : Topology.IsOpenEmbedding f := by
  classical
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap f.continuous fi
  intro S so
  let T:Set ℂ:=Subtype.val '' S
  have tOpen:IsOpen T:=uo.isOpenMap_subtype_val _ so
  have iu:T⊆U:=by rintro _ ⟨p,_,rfl⟩;exact p.property
  let j:C(↥T,↥U):=⟨fun z=>⟨z.val,iu z.property⟩,continuous_subtype_val.subtype_mk _⟩
  have inj:Function.Injective j:=fun x y eq=>Subtype.ext (congrArg (fun z:↥U=>z.val) eq)
  have ir:range (f.comp j)=f '' S:=by
    ext y;constructor
    · rintro ⟨p,rfl⟩;obtain ⟨q,hq,eq⟩:=p.property
      exact ⟨q,hq,congrArg f (Subtype.ext eq)⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p.val,⟨p,hp,rfl⟩⟩,rfl⟩
  rw [←ir];exact open_range_of_a_true_injective_unparametrized_complex_surface_patch tOpen (f.comp j) (fi.comp inj)

theorem interior_local_label_separation_gives_a_true_planar_local_homeomorphism_on_the_strict_interior :
  let RawRoundDisk:={z:ℂ // ‖z‖≤1}
  ∀ (w:C(RawRoundDisk,ℂ))
    (loc:∀p:RawRoundDisk,‖p.val‖<1→∃N:Set RawRoundDisk,IsOpen N ∧ p∈N ∧ N.InjOn w), IsLocalHomeomorphOn w {p|‖p.val‖<1} := by
  classical
  dsimp only
  intro w loc
  let RawRoundDisk:={z:ℂ // ‖z‖≤1}
  change IsLocalHomeomorphOn w {p|‖p.val‖<1}
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro p hi
  obtain ⟨N,no,mem,sep⟩:=loc p hi
  obtain ⟨W,wo,eq⟩:=isOpen_induced_iff.mp no
  let V:Set ℂ:=W∩{z|‖z‖<1}
  let B:Set RawRoundDisk:=Subtype.val ⁻¹' V
  have vo:IsOpen V:=wo.inter (isOpen_lt continuous_norm continuous_const)
  have bo:IsOpen B:=vo.preimage continuous_subtype_val
  have pm:p∈B:=⟨by have k:=mem;rw [←eq] at k;exact k,hi⟩
  let K:↥B≃ₜ↥V:={
   toFun:=fun z=>⟨z.val.val,z.property⟩
   invFun:=fun z=>⟨⟨z.val,z.property.2.le⟩,z.property⟩
   left_inv:=fun _=>rfl
   right_inv:=fun _=>rfl
   continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
   continuous_invFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _}
  let j:C(↥V,RawRoundDisk):=⟨fun z=>⟨z.val,z.property.2.le⟩,continuous_subtype_val.subtype_mk _⟩
  have js:∀z:↥V,j z∈N:=by intro z;rw [←eq];exact z.property.1
  have inj:Function.Injective (w.comp j):=by
    intro a b same
    have e:=sep (js a) (js b) same
    exact Subtype.ext (congrArg (fun z:RawRoundDisk=>z.val) e)
  have emb:=faithful_complex_camera_of_any_open_planar_patch_is_an_open_embedding vo (w.comp j) inj
  refine ⟨B,bo.mem_nhds pm,?_⟩
  exact emb.comp K.isOpenEmbedding

theorem only_interior_local_camera_tests_force_global_single_sheetedness_on_the_whole_quantitative_inner_disk :
  let RawRoundDisk:={z:ℂ // ‖z‖≤1}
  ∀ (w:C(RawRoundDisk,ℂ))(δ:ℝ)(dp:0<δ)(ds:δ<1/4)
    (near:∀p,dist (w p) p.val≤δ)
    (loc:∀p:RawRoundDisk,‖p.val‖<1→∃N:Set RawRoundDisk,IsOpen N ∧ p∈N ∧ N.InjOn w), InjOn w {p|‖p.val‖≤1-3*δ} := by
  classical
  dsimp only
  intro w δ dp ds near loc
  let RawRoundDisk:={z:ℂ // ‖z‖≤1}
  change InjOn w {p|‖p.val‖≤1-3*δ}
  let U:Set ℂ:=ball 0 (1-δ)
  let A:Set ℂ:=closedBall 0 (1-3*δ)
  have up:0<1-δ:=by linarith
  have ap:0<1-3*δ:=by linarith
  have uc:Convex ℝ U:=convex_ball _ _
  have ac:Convex ℝ A:=convex_closedBall _ _
  letI:ContractibleSpace ↥U:=uc.contractibleSpace ⟨0,mem_ball_self up⟩
  letI:LocallyPathConnectedSpace ↥U:=uc.locallyPathConnectedSpace
  letI:ContractibleSpace ↥A:=ac.contractibleSpace ⟨0,mem_closedBall_self ap.le⟩
  letI:LocallyPathConnectedSpace ↥A:=ac.locallyPathConnectedSpace
  have dc:IsCompact {z:ℂ|‖z‖≤1}:=by simpa [closedBall,dist_zero_right] using isCompact_closedBall (0:ℂ) 1
  letI:CompactSpace RawRoundDisk:=isCompact_iff_compactSpace.mp dc
  have inner:∀p:RawRoundDisk,w p∈U→‖p.val‖<1:=by
    intro p m
    have k:‖w p‖<1-δ:=by simpa [U,mem_ball,dist_zero_right] using m
    have tr:=dist_triangle p.val (w p) 0
    rw [dist_zero_right,dist_zero_right,dist_comm p.val] at tr
    linarith [near p]
  have localChart:=interior_local_label_separation_gives_a_true_planar_local_homeomorphism_on_the_strict_interior w loc
  have cov:IsCoveringMapOn w U:=IsCoveringMapOn.of_isLocalHomeomorphOn w.continuous (fun p m=>localChart p (inner p m))
  have coreSub(z:↥A):‖z.val‖≤1:=by
    have b:‖z.val‖≤1-3*δ:=by
      have zmem:dist z.val 0≤1-3*δ:=z.property
      simpa only [dist_zero_right] using zmem
    linarith
  let j:C(↥A,RawRoundDisk):=⟨fun z=>⟨z.val,coreSub z⟩,continuous_subtype_val.subtype_mk coreSub⟩
  have fit(a:↥A):w (j a)∈U:=by
    have d:‖a.val‖≤1-3*δ:=by
      have amem:dist a.val 0≤1-3*δ:=a.property
      simpa only [dist_zero_right] using amem
    have tr:=dist_triangle (w (j a)) a.val 0
    rw [dist_zero_right,dist_zero_right] at tr
    have k:=near (j a);change dist (w (j a)) a.val≤δ at k
    change dist (w (j a)) 0<1-δ;rw [dist_zero_right];linarith
  let u:C(↥U,ℂ):=⟨Subtype.val,continuous_subtype_val⟩
  let T:C(↥A,↥U):=⟨fun z=>⟨w (j z),fit z⟩,(w.continuous.comp j.continuous).subtype_mk _⟩
  intro x mx y my same
  let a:↥A:=⟨x.val,by simpa [A,mem_closedBall,dist_zero_right] using mx⟩
  let b:↥A:=⟨y.val,by simpa [A,mem_closedBall,dist_zero_right] using my⟩
  have ja:j a=x:=rfl
  have jb:j b=y:=rfl
  obtain ⟨s,⟨base,proj⟩,_⟩:=cov.existsUnique_continuousMap_lifts u (a₀:=T a) (e₀:=x) (by change w x=w (j a);rw [ja]) (fun z=>z.property)
  obtain ⟨L,_,unique⟩:=cov.existsUnique_continuousMap_lifts (w.comp j) (a₀:=a) (e₀:=x) (by change w x=w (j a);rw [ja]) fit
  have jl:j=L:=unique j ⟨ja,rfl⟩
  have sl:s.comp T=L:=unique (s.comp T) ⟨base,by funext q;exact congrFun proj (T q)⟩
  have sb:(s.comp T)=j:=sl.trans jl.symm
  have sameT:T a=T b:=by apply Subtype.ext;change w (j a)=w (j b);rwa [ja,jb]
  calc x=j a:=ja.symm
       _=s (T a):=(congrArg (fun m:C(↥A,RawRoundDisk)=>m a) sb).symm
       _=s (T b):=congrArg s sameT
       _=j b:=congrArg (fun m:C(↥A,RawRoundDisk)=>m b) sb
       _=y:=jb

theorem protected_mem {X : Type*} [TopologicalSpace X] {K U : Set X} (KU : K ⊆ U) (g : X ≃ₜ X)
    (fix : ∀ x ∉ K, g x = x) {x : X} (hx : x ∈ U) : g x ∈ U := by
  classical
  by_contra ng
  have nK : g x ∉ K := fun h => ng (KU h)
  have he : g x = x := g.injective (fix (g x) nK)
  exact ng (he.symm ▸ hx)

theorem symm_outside {X : Type*} [TopologicalSpace X] {K : Set X} (g : X ≃ₜ X)
    (fix : ∀ x ∉ K, g x = x) : ∀ x ∉ K, g.symm x = x := by
  classical
  intro x hx
  apply g.injective
  rw [g.apply_symm_apply, fix x hx]

theorem conj_on {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (e : OpenPartialHomeomorph X Y) (g : X ≃ₜ X) {x : X} (h : x ∈ e.source) :
    let ext : Y → Y := by
      classical
      exact fun y => if y ∈ e.target then e (g (e.symm y)) else y
    ext (e x) = e (g x) := by
  classical
  dsimp only
  simp [e.map_source h, e.left_inv h]

theorem conj_off {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (e : OpenPartialHomeomorph X Y) (g : X ≃ₜ X)
    {K : Set X} (fix : ∀ x ∉ K, g x = x) {y : Y} (h : y ∉ e '' K) :
    let ext : Y → Y := by
      classical
      exact fun z => if z ∈ e.target then e (g (e.symm z)) else z
    ext y = y := by
  classical
  dsimp only
  by_cases hy : y ∈ e.target
  · have nk : e.symm y ∉ K := fun q => h ⟨e.symm y,q,e.right_inv hy⟩
    simp [hy,fix _ nk,e.right_inv hy]
  · simp [hy]

theorem conj_cont {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (e : OpenPartialHomeomorph X Y) (g : X ≃ₜ X)
    {K : Set X} (kc : IsCompact K) (ku : K ⊆ e.source) (fix : ∀ x ∉ K, g x=x) :
    let ext : Y → Y := by
      classical
      exact fun y => if y ∈ e.target then e (g (e.symm y)) else y
    Continuous ext := by
  classical
  let conjExtend (e : OpenPartialHomeomorph X Y) (g : X ≃ₜ X) (y : Y) : Y :=
    if y ∈ e.target then e (g (e.symm y)) else y
  change Continuous (conjExtend e g)
  have closed : IsClosed (e '' K) := (kc.image_of_continuousOn (e.continuousOn.mono ku)).isClosed
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : y ∈ e.target
  · have he := e.continuousAt (protected_mem ku g fix (e.map_target hy))
    have hg := g.continuous.continuousAt.comp (e.symm.continuousAt hy)
    apply (he.comp (f := fun z : Y => g (e.symm z)) (x := y) hg).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    simp [conjExtend,hz,Function.comp_def]
  · have hp : y ∈ (e '' K)ᶜ := fun ⟨x,hx,he⟩ => hy (he ▸ e.map_source (ku hx))
    apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [closed.isOpen_compl.mem_nhds hp] with z hz
    exact conj_off e g fix hz

theorem undo_inside {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (e : OpenPartialHomeomorph X Y) (g : X ≃ₜ X)
    {K : Set X} (ku : K ⊆ e.source) (fix : ∀ x ∉ K, g x=x) (y : Y) :
    let ext (g : X ≃ₜ X) (z : Y) : Y := by
      classical
      exact if z ∈ e.target then e (g (e.symm z)) else z
    ext g.symm (ext g y) = y := by
  classical
  let conjExtend (e : OpenPartialHomeomorph X Y) (g : X ≃ₜ X) (y : Y) : Y :=
    if y ∈ e.target then e (g (e.symm y)) else y
  change conjExtend e g.symm (conjExtend e g y) = y
  by_cases hy : y ∈ e.target
  · have hx := e.map_target hy
    have hh : conjExtend e g y = e (g (e.symm y)) := by simp [conjExtend,hy]
    have co:conjExtend e g.symm (e (g (e.symm y)))=e (g.symm (g (e.symm y))):=
      conj_on e g.symm (protected_mem ku g fix hx)
    rw [hh,co,g.symm_apply_apply,e.right_inv hy]
  · simp [conjExtend,hy]

theorem whole_ambient_transplant {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (e : OpenPartialHomeomorph X Y) (g : X ≃ₜ X)
    {K : Set X} (kc : IsCompact K) (ku : K ⊆ e.source) (fix : ∀ x ∉ K, g x=x) :
    ∃ G : Y ≃ₜ Y, (∀ x ∈ e.source, G (e x) = e (g x)) ∧ ∀ y ∉ e '' K, G y = y := by
  classical
  let conjExtend (e : OpenPartialHomeomorph X Y) (g : X ≃ₜ X) (y : Y) : Y :=
    if y ∈ e.target then e (g (e.symm y)) else y
  let G : Y ≃ₜ Y := {
    toFun := conjExtend e g
    invFun := conjExtend e g.symm
    left_inv := undo_inside e g ku fix
    right_inv := undo_inside e g.symm ku (symm_outside g fix)
    continuous_toFun := conj_cont e g kc ku fix
    continuous_invFun := conj_cont e g.symm kc ku (symm_outside g fix) }
  exact ⟨G,fun _ hx => conj_on e g hx,fun _ hy => conj_off e g fix hy⟩

theorem radially_ordered_positive_multiplier_is_injective_quantitative
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : V → ℝ) (positive : ∀ x,0 < m x)
    (outward : ∀ x : V,∀ t : ℝ, 0≤t → t≤1 → m (t • x) ≤ m x) : Function.Injective (fun x : V => m x • x) := by
  classical
  intro x y heq
  change m x • x = m y • y at heq
  have cmp (a b : V) (eq : m a • a=m b • b) : m a ≤ m b := by
    by_contra! h
    let t := m b / m a
    have tn : 0 ≤ t := (div_pos (positive b) (positive a)).le
    have to1 : t ≤ 1 := (div_le_one (positive a)).mpr h.le
    have raw : t • b = a := by
      calc
        t • b = (m a)⁻¹ • (m b • b) := by rw [smul_smul];congr 1; dsimp [t];ring
        _ = (m a)⁻¹ • (m a • a) := congrArg (fun v => (m a)⁻¹ • v) eq.symm
        _ = a := by rw [smul_smul,inv_mul_cancel₀ (positive a).ne',one_smul]
    have hh := outward b t tn to1
    rw [raw] at hh
    exact (not_le_of_gt h) hh
  have mEq := le_antisymm (cmp x y heq) (cmp y x heq.symm)
  rw [←mEq] at heq
  have h := congrArg (fun v : V => (m x)⁻¹ • v) heq
  simpa [smul_smul,(positive x).ne'] using h

theorem arbitrary_thin_tube_uniform_compression_with_exact_global_multiplier_bounds
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    (A : Set V) (ac : IsCompact A) (zero : (0:V)∈A)
    (star : ∀ x ∈ A,∀ t:ℝ,0≤t → t≤1 → t • x ∈ A)
    {δ ℓ : ℝ} (dp : 0<δ) (lp : 0<ℓ) (lo : ℓ≤1) : ∃ G : V ≃ₜ V, (∀ a∈A, G a=ℓ • a) ∧ (∀ x : V,δ ≤ infDist x A → G x=x) ∧
      (∀ x:V,∃t:ℝ,ℓ≤t ∧ t≤1 ∧ G x=t • x) := by
  classical
  let m (x : V) := ℓ+(1-ℓ)*(min 1 (infDist x A/δ))
  have floorM (x : V) : ℓ ≤ m x := by
    dsimp [m]; have h : 0 ≤ min 1 (infDist x A/δ) :=
      le_min zero_le_one (div_nonneg infDist_nonneg dp.le)
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) h]
  have posM (x : V) := lp.trans_le (floorM x)
  have dn (x : V) (t : ℝ) (tn : 0≤t) (to1 : t≤1) : infDist (t • x) A ≤ infDist x A := by
    obtain ⟨y,hy,eq⟩ := ac.isClosed.exists_infDist_eq_dist ⟨0,zero⟩ x
    calc
      infDist (t • x) A ≤ dist (t • x) (t • y) := infDist_le_dist_of_mem (star y hy t tn to1)
      _ = t * dist x y := by rw [dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg tn]
      _ ≤ dist x y := by nlinarith [mul_nonneg (sub_nonneg.mpr to1) (dist_nonneg (x:=x) (y:=y))]
      _ = _ := eq.symm
  have order (x : V) (t : ℝ) (tn : 0≤t) (to1 : t≤1) : m (t • x) ≤ m x := by
    dsimp [m]
    gcongr
    exact dn x t tn to1
  have cm : Continuous m := by
    dsimp [m];fun_prop
  let F : V → V := fun x => m x • x
  have cf : Continuous F := cm.smul continuous_id
  have inj : Function.Injective F := radially_ordered_positive_multiplier_is_injective_quantitative m posM order
  have sur : Function.Surjective F := by
    intro y
    let h (t:ℝ) := t*m (t • y)
    have ch : Continuous h := continuous_id.mul (cm.comp (continuous_id.smul continuous_const))
    have fin : 1 ≤ h ℓ⁻¹ := by
      calc
        1 = ℓ⁻¹*ℓ := (inv_mul_cancel₀ lp.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (floorM _) (inv_nonneg.mpr lp.le)
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (a := (0:ℝ)) (b := ℓ⁻¹)
      (inv_nonneg.mpr lp.le) ch.continuousOn (show 1∈Icc (h 0) (h ℓ⁻¹) from ⟨by simp [h],fin⟩)
    refine ⟨t•y,?_⟩
    change m (t • y) • (t • y)=y
    rw [smul_smul,mul_comm,show t*m (t • y)=1 from ht,one_smul]
  have proper : IsProperMap F := by
    apply isProperMap_iff_tendsto_cocompact.mpr
    refine ⟨cf,Filter.tendsto_cocompact_cocompact_of_norm (fun ε=>?_)⟩
    refine ⟨ε/ℓ,?_⟩
    intro x hx
    change ε < ‖m x • x‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (posM x)]
    have cost := (div_lt_iff₀ lp).mp hx
    nlinarith [mul_le_mul_of_nonneg_right (floorM x) (norm_nonneg x)]
  let G := (Equiv.ofBijective F ⟨inj,sur⟩).toHomeomorphOfContinuousClosed cf proper.isClosedMap
  refine ⟨G,?_,?_,?_⟩
  · intro a ha
    change m a • a=ℓ • a
    simp [m,infDist_zero_of_mem ha]
  · intro x hx
    change m x • x=x
    have hd : 1 ≤ infDist x A/δ := (one_le_div dp).mpr hx
    simp [m,min_eq_left hd]
  · intro x
    refine ⟨m x,floorM x,?_,rfl⟩
    dsimp [m]
    have b:=mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (infDist x A/δ)) (sub_nonneg.mpr lo)
    linarith

theorem arbitrarily_small_supported_compression_of_the_true_material_chart_has_uniform_ambient_cost_without_local_modulus_data
 {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V][ProperSpace V]
 (A:Set V)(ac:IsCompact A)(zero:(0:V)∈A)
 (star:∀x∈A,∀t:ℝ,0≤t→t≤1→t • x∈A)
 (R d ℓ:ℝ)(rp:0≤R)(dp:0<d)(lp:0<ℓ)(lo:ℓ≤1)(rad:∀x∈A,‖x‖≤R)
 (O:OpenPartialHomeomorph V V)
 (near:∀x∈A,x∈O.source ∧ dist (O x) x<d) : ∃G:V≃ₜV,(∀x∈A,G (O x)=O (ℓ • x)) ∧ ∀z,dist (G z) z<2*d+(1-ℓ)*(R+1) := by
  classical
  let W:Set V:=O.source ∩ {x|dist (O x) x<d} ∩ ball 0 (R+1)
  have oW:IsOpen W:=by
    have co:ContinuousOn (fun x:V=>dist (O x) x) O.source:=
      (continuous_dist : Continuous (fun p:V×V=>dist p.1 p.2)).continuousOn.comp (O.continuousOn.prodMk continuous_id.continuousOn) (mapsTo_univ _ _)
    have h:IsOpen (O.source ∩ {x|dist (O x) x<d}):=
      co.isOpen_inter_preimage O.open_source isOpen_Iio
    exact h.inter isOpen_ball
  have aw:A⊆W:=by
    intro x hx;refine ⟨⟨(near x hx).1,(near x hx).2⟩,?_⟩
    rw [mem_ball,dist_zero_right];linarith [rad x hx]
  obtain ⟨η,ep,tube⟩:=ac.exists_cthickening_subset_open oW aw
  let K:=cthickening η A
  have kc:IsCompact K:=ac.cthickening
  have ku:K⊆O.source:=fun x hx=>(tube hx).1.1
  obtain ⟨g,mark,support,multipliers⟩:=
    arbitrary_thin_tube_uniform_compression_with_exact_global_multiplier_bounds A ac zero star ep lp lo
  have off:∀x∉K,g x=x:=by
    intro x nx;apply support
    have no:¬infDist x A≤η:=by
      intro h;apply nx
      change x∈cthickening η A
      rw [mem_cthickening_iff]
      exact (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top ⟨0,zero⟩) ep.le).2 h
    exact (lt_of_not_ge no).le
  have preserve(x:V)(hx:x∈K):g x∈K:=by
    by_contra ng
    have same:g x=x:=g.injective (off _ ng)
    exact ng (same.symm ▸ hx)
  obtain ⟨G,on,out⟩:=whole_ambient_transplant O g kc ku off
  refine ⟨G,fun x hx=>by rw [on x (near x hx).1,mark x hx],?_⟩
  intro z
  by_cases m:z∈O '' K
  · obtain ⟨x,hx,rfl⟩:=m
    have h:=tube hx;have gh:=tube (preserve x hx)
    obtain ⟨t,tlo,thi,eq⟩:=multipliers x
    have size:‖x‖<R+1:=by simpa [mem_ball,dist_zero_right] using h.2
    have s:dist (g x) x≤(1-ℓ)*(R+1):=by
      rw [eq,dist_eq_norm,show t • x-x=(t-1) • x by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr thi)]
      rw [neg_sub]
      exact mul_le_mul (by linarith) size.le (norm_nonneg _) (sub_nonneg.mpr lo)
    rw [on x (ku hx)]
    have cost1:dist (O (g x)) (g x)<d:=gh.1.2
    have cost2:dist (O x) x<d:=h.1.2
    linarith [dist_triangle (O (g x)) (g x) (O x),dist_triangle (g x) x (O x),dist_comm x (O x)]
  · rw [out z m,dist_self]
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0≤R+1 by linarith)]

theorem parametric_marked_unit_plate_has_uniform_whole_space_correction_from_only_strictly_interior_local_projection_tests :
  let wetXY(q:Space):Plane:=!₂[q 0,q 1]
  let RawRoundDisk:={z:ℂ // ‖z‖≤1}
  let roundComplexRead:ℂ≃ₗᵢ[ℝ]Plane:=Complex.orthonormalBasisOneI.repr
  let wetComplexRead(q:Space):ℂ:=roundComplexRead.symm (wetXY q)
  let SmallPlanarDiskReturn:Prop:=
   ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀w:C(RawRoundDisk,ℂ),Function.Injective w→
   (∀p:RawRoundDisk,dist (w p) p.val≤δ)→∃H:ℂ≃ₜℂ,
   (∀p:RawRoundDisk,H (w p)=p.val) ∧ (∀z:ℂ,dist (H z) z<ε)
  ∀ (planar:SmallPlanarDiskReturn)(ε:ℝ)(ep:0<ε), ∃δ:ℝ,0<δ ∧ ∀O:OpenPartialHomeomorph Space Space,
    (∀u∈closedBall (0:Plane) 1,flat u∈O.source ∧ dist (O (flat u)) (flat u)<δ) →
    (let w:=fun p:RawRoundDisk=>wetComplexRead (O (flat (roundComplexRead p.val)))
    ∀p:RawRoundDisk,‖p.val‖<1→∃N:Set RawRoundDisk,IsOpen N ∧ p∈N ∧ N.InjOn w) →
    ∃H:Space≃ₜSpace,(∀z,dist (H z) z<ε) ∧ ∀u∈closedBall (0:Plane) 1,H (O (flat u))=flat u := by
  classical
  dsimp only
  intro planar ε ep
  let wetXY(q:Space):Plane:=!₂[q 0,q 1]
  let RawRoundDisk:={z:ℂ // ‖z‖≤1}
  let roundComplexRead:ℂ≃ₗᵢ[ℝ]Plane:=Complex.orthonormalBasisOneI.repr
  let wetComplexRead(q:Space):ℂ:=roundComplexRead.symm (wetXY q)
  let SmallPlanarDiskReturn:Prop:=
   ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀w:C(RawRoundDisk,ℂ),Function.Injective w→
   (∀p:RawRoundDisk,dist (w p) p.val≤δ)→∃H:ℂ≃ₜℂ,
   (∀p:RawRoundDisk,H (w p)=p.val) ∧ (∀z:ℂ,dist (H z) z<ε)
  let flatLin:Plane →ₗᵢ[ℝ] Space := {
   toFun:=flat
   map_add' x y:=by ext i;fin_cases i <;> simp [flat]
   map_smul' t x:=by ext i;fin_cases i <;> simp [flat]
   norm_map' x:=by
     change ‖flat x‖=‖x‖
     apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
     simp [EuclideanSpace.real_norm_sq_eq,flat,Fin.sum_univ_succ]
   }
  change ∃δ:ℝ,0<δ ∧ ∀O:OpenPartialHomeomorph Space Space,
     (∀u∈closedBall (0:Plane) 1,flat u∈O.source ∧ dist (O (flat u)) (flat u)<δ) →
     (let w:=fun p:RawRoundDisk=>wetComplexRead (O (flat (roundComplexRead p.val)))
      ∀p:RawRoundDisk,‖p.val‖<1→∃N:Set RawRoundDisk,IsOpen N ∧ p∈N ∧ N.InjOn w) →
     ∃H:Space≃ₜSpace,(∀z,dist (H z) z<ε) ∧ ∀u∈closedBall (0:Plane) 1,H (O (flat u))=flat u
  obtain ⟨d,dp,act⟩:=literal_plate_with_faithful_shadow_from_pure_planar_stability planar (ε/2) (by linarith)
  let δ:=min (min (d/5) (ε/20)) (1/8)
  have dd:0<δ:=lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have δd:δ≤d/5:=(min_le_left _ _).trans (min_le_left _ _)
  have δe:δ≤ε/20:=(min_le_left _ _).trans (min_le_right _ _)
  have δs:δ≤1/8:=min_le_right _ _
  have ds:δ<1/4:=by linarith
  let ℓ:=1-3*δ
  have lp:0<ℓ:=by dsimp [ℓ];linarith
  have lo:ℓ≤1:=by dsimp [ℓ];linarith
  refine ⟨δ,dd,?_⟩;intro O near loc
  have inside(p:RawRoundDisk):roundComplexRead p.val∈closedBall (0:Plane) 1:=by
    rw [mem_closedBall,dist_zero_right,roundComplexRead.norm_map];exact p.property
  have vc:Continuous (fun p:RawRoundDisk=>p.val):=continuous_subtype_val
  have fc0:Continuous flat:=by
    change Continuous (fun p:Plane=>WithLp.toLp 2 ![p 0,p 1,(0:ℝ)])
    fun_prop
  have cflat:Continuous (fun p:RawRoundDisk=>flat (roundComplexRead p.val)):=
    fc0.comp (roundComplexRead.continuous.comp vc)
  let w:C(RawRoundDisk,ℂ):=⟨fun p=>wetComplexRead (O (flat (roundComplexRead p.val))),wetComplexRead_ct.comp
    (O.continuousOn.comp_continuous cflat (fun p=>(near _ (inside p)).1))⟩
  have planarNear(p:RawRoundDisk):dist (w p) p.val≤δ:=by
    have b:=(wetComplexRead_nonexpanding (O (flat (roundComplexRead p.val))) (flat (roundComplexRead p.val))).trans_lt (near _ (inside p)).2
    have wf:wetComplexRead (flat (roundComplexRead p.val))=p.val:=wetComplexRead_flat p.val
    change dist (w p) (wetComplexRead (flat (roundComplexRead p.val)))<δ at b
    rw [wf] at b;exact b.le
  have core:=only_interior_local_camera_tests_force_global_single_sheetedness_on_the_whole_quantitative_inner_disk w δ dd ds planarNear loc
  let D:Set Plane:=closedBall 0 1
  have dc:IsCompact D:=isCompact_closedBall _ _
  let A:Set Space:=flat '' D
  have fc:Continuous flat:=flatLin.continuous
  have ac:IsCompact A:=dc.image fc
  have zero:(0:Space)∈A:=⟨0,mem_closedBall_self zero_le_one,by simp [flat]⟩
  have scale(t:ℝ)(u:Plane):t • flat u=flat (t • u):=(flatLin.map_smul t u).symm
  have shrink(t:ℝ)(tn:0≤t)(to1:t≤1)(u:Plane)(um:u∈D):t • u∈D:=by
    have h:‖u‖≤1:=by simpa [D,mem_closedBall,dist_zero_right] using um
    change dist (t • u) 0≤1;rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg tn]
    exact (mul_le_of_le_one_left (norm_nonneg _) to1).trans h
  have star:∀x∈A,∀t:ℝ,0≤t→t≤1→t • x∈A:=by
    rintro _ ⟨u,um,rfl⟩ t tn to1
    exact ⟨t • u,shrink t tn to1 u um,(scale t u).symm⟩
  have radius:∀x∈A,‖x‖≤1:=by
    rintro _ ⟨u,um,rfl⟩;change ‖flatLin u‖≤1
    rw [flatLin.norm_map];simpa [D,mem_closedBall,dist_zero_right] using um
  have nearA:∀x∈A,x∈O.source ∧ dist (O x) x<δ:=by
    rintro _ ⟨u,um,rfl⟩;exact near u um
  obtain ⟨G,mark,small⟩:=arbitrarily_small_supported_compression_of_the_true_material_chart_has_uniform_ambient_cost_without_local_modulus_data A ac zero star 1 δ ℓ zero_le_one dd lp lo radius O nearA
  let P:=O.trans G.toOpenPartialHomeomorph
  have exactP(u:Plane)(um:u∈D):P (flat u)=O (flat (ℓ • u)):=by
    change G (O (flat u))=_
    rw [mark _ ⟨u,um,rfl⟩,scale]
  have close:∀u∈closedBall (0:Plane) 1,flat u∈P.source ∧ dist (P (flat u)) (flat u)<d:=by
    intro u um;refine ⟨⟨(near u um).1,mem_univ _⟩,?_⟩
    rw [exactP u um]
    have b:=near (ℓ • u) (shrink ℓ lp.le lo u um)
    have normu:‖u‖≤1:=by simpa [mem_closedBall,dist_zero_right] using um
    have travel:dist (flat (ℓ • u)) (flat u)≤1-ℓ:=by
      change dist (flatLin (ℓ • u)) (flatLin u)≤1-ℓ
      rw [flatLin.isometry.dist_eq,dist_eq_norm,show ℓ • u-u=(ℓ-1) • u by calc
        ℓ • u-u=ℓ • u-(1:ℝ) • u:=by rw [one_smul]
        _=(ℓ-1) • u:=(sub_smul ℓ 1 u).symm,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr lo),neg_sub]
      simpa using mul_le_mul_of_nonneg_left normu (sub_nonneg.mpr lo)
    dsimp [ℓ] at travel
    linarith [dist_triangle (O (flat (ℓ • u))) (flat (ℓ • u)) (flat u),b.2]
  have inject:InjOn (fun u:Plane=>wetXY (P (flat u))) D:=by
    intro u um v vm eq
    have coreNorm(a:Plane)(am:a∈D):‖roundComplexRead.symm (ℓ • a)‖≤1-3*δ:=by
      rw [roundComplexRead.symm.norm_map,norm_smul,Real.norm_eq_abs,abs_of_pos lp]
      have h:‖a‖≤1:=by simpa [D,mem_closedBall,dist_zero_right] using am
      exact mul_le_of_le_one_right lp.le h
    let x:RawRoundDisk:=⟨roundComplexRead.symm (ℓ • u),(coreNorm u um).trans lo⟩
    let y:RawRoundDisk:=⟨roundComplexRead.symm (ℓ • v),(coreNorm v vm).trans lo⟩
    have wx:w x=wetComplexRead (P (flat u)):=by
      change wetComplexRead (O (flat (roundComplexRead (roundComplexRead.symm (ℓ • u)))))=_
      rw [roundComplexRead.apply_symm_apply,exactP u um]
    have wy:w y=wetComplexRead (P (flat v)):=by
      change wetComplexRead (O (flat (roundComplexRead (roundComplexRead.symm (ℓ • v)))))=_
      rw [roundComplexRead.apply_symm_apply,exactP v vm]
    have we:w x=w y:=by rw [wx,wy];exact congrArg roundComplexRead.symm eq
    have same:=core (show ‖x.val‖≤1-3*δ from coreNorm u um) (show ‖y.val‖≤1-3*δ from coreNorm v vm) we
    have e:ℓ • u=ℓ • v:=roundComplexRead.symm.injective (congrArg Subtype.val same)
    exact (smul_right_injective _ lp.ne') e
  obtain ⟨H,total,exactH⟩:=act P close inject
  refine ⟨G.trans H,?_,exactH⟩
  intro z;change dist (H (G z)) z<ε
  have s:=small z;dsimp [ℓ] at s
  linarith only [dist_triangle (H (G z)) (G z) z,total (G z),s,δe,ep]

theorem planar_return_and_strict_interior_camera_cleanup_give_entire_marked_spatial_stability :
  let wetXY(q:Space):Plane:=!₂[q 0,q 1]
  let RawRoundDisk:={z:ℂ // ‖z‖≤1}
  let DiskChart (D:Set Plane)(e:Plane→Space):Prop :=
   ∃O:OpenPartialHomeomorph Space Space,∀u∈D,flat u∈O.source ∧ e u=O (flat u)
  let SmallAmbientDiskStability:Prop :=
   ∀(c:Plane)(ρ:ℝ),0<ρ→∀A:Plane→ᵃⁱ[ℝ]Space,∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧
   ∀e:Plane→Space,DiskChart (closedBall c ρ) e→
   (∀u∈closedBall c ρ, dist (e u) (A u)<δ)→
   ∃H:Space≃ₜSpace,(∀z,dist (H z) z<ε) ∧ ∀u∈closedBall c ρ,H (e u)=A u
  let roundComplexRead:ℂ≃ₗᵢ[ℝ]Plane:=Complex.orthonormalBasisOneI.repr
  let wetComplexRead(q:Space):ℂ:=roundComplexRead.symm (wetXY q)
  let SmallPlanarDiskReturn:Prop:=
   ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀w:C(RawRoundDisk,ℂ),Function.Injective w→
   (∀p:RawRoundDisk,dist (w p) p.val≤δ)→∃H:ℂ≃ₜℂ,
   (∀p:RawRoundDisk,H (w p)=p.val) ∧ (∀z:ℂ,dist (H z) z<ε)
  let StrictInteriorOnlyCameraCleanup:Prop:=
   ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀O:OpenPartialHomeomorph Space Space,
   (∀u∈closedBall (0:Plane) 1,flat u∈O.source ∧ dist (O (flat u)) (flat u)<δ) →
   ∃G:Space≃ₜSpace,(∀p,dist (G p) p<ε) ∧
   let w:=fun p:RawRoundDisk=>wetComplexRead (G (O (flat (roundComplexRead p.val))))
   ∀p:RawRoundDisk,‖p.val‖<1→∃N:Set RawRoundDisk,IsOpen N ∧ p∈N ∧ N.InjOn w
  ∀ (planar:SmallPlanarDiskReturn)(clean:StrictInteriorOnlyCameraCleanup), SmallAmbientDiskStability := by
  classical
  dsimp only
  intro planar clean
  let wetXY(q:Space):Plane:=!₂[q 0,q 1]
  let RawRoundDisk:={z:ℂ // ‖z‖≤1}
  let DiskChart (D:Set Plane)(e:Plane→Space):Prop :=
   ∃O:OpenPartialHomeomorph Space Space,∀u∈D,flat u∈O.source ∧ e u=O (flat u)
  let SmallAmbientDiskStability:Prop :=
   ∀(c:Plane)(ρ:ℝ),0<ρ→∀A:Plane→ᵃⁱ[ℝ]Space,∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧
   ∀e:Plane→Space,DiskChart (closedBall c ρ) e→
   (∀u∈closedBall c ρ, dist (e u) (A u)<δ)→
   ∃H:Space≃ₜSpace,(∀z,dist (H z) z<ε) ∧ ∀u∈closedBall c ρ,H (e u)=A u
  let roundComplexRead:ℂ≃ₗᵢ[ℝ]Plane:=Complex.orthonormalBasisOneI.repr
  let wetComplexRead(q:Space):ℂ:=roundComplexRead.symm (wetXY q)
  let SmallPlanarDiskReturn:Prop:=
   ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀w:C(RawRoundDisk,ℂ),Function.Injective w→
   (∀p:RawRoundDisk,dist (w p) p.val≤δ)→∃H:ℂ≃ₜℂ,
   (∀p:RawRoundDisk,H (w p)=p.val) ∧ (∀z:ℂ,dist (H z) z<ε)
  let StrictInteriorOnlyCameraCleanup:Prop:=
   ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀O:OpenPartialHomeomorph Space Space,
   (∀u∈closedBall (0:Plane) 1,flat u∈O.source ∧ dist (O (flat u)) (flat u)<δ) →
   ∃G:Space≃ₜSpace,(∀p,dist (G p) p<ε) ∧
   let w:=fun p:RawRoundDisk=>wetComplexRead (G (O (flat (roundComplexRead p.val))))
   ∀p:RawRoundDisk,‖p.val‖<1→∃N:Set RawRoundDisk,IsOpen N ∧ p∈N ∧ N.InjOn w
  change SmallAmbientDiskStability
  apply standard_plate_stability_gives_every_spatial_affine_calibration_with_the_actual_raw_round_metric
  intro ε ep
  obtain ⟨d,dp,finish⟩:=parametric_marked_unit_plate_has_uniform_whole_space_correction_from_only_strictly_interior_local_projection_tests planar (ε/2) (by linarith)
  let r:=min (d/3) (ε/3);have rp:0<r:=lt_min (by positivity) (by positivity)
  obtain ⟨b,bp,act⟩:=clean r rp
  refine ⟨min b r,lt_min bp rp,?_⟩
  intro O orig
  obtain ⟨G,near,loc⟩:=act O (fun u m=>⟨(orig u m).1,(orig u m).2.trans_le (min_le_left _ _)⟩)
  let P:=O.trans G.toOpenPartialHomeomorph
  have close:∀u∈closedBall (0:Plane) 1,flat u∈P.source ∧ dist (P (flat u)) (flat u)<d:=by
    intro u m;refine ⟨⟨(orig u m).1,mem_univ _⟩,?_⟩
    change dist (G (O (flat u))) (flat u)<d
    have a:dist (O (flat u)) (flat u)<r:=(orig u m).2.trans_le (min_le_right _ _)
    linarith only [dist_triangle (G (O (flat u))) (O (flat u)) (flat u),near (O (flat u)),a,show r≤d/3 from min_le_left _ _,dp]
  obtain ⟨H,total,correct⟩:=finish P close loc
  refine ⟨G.trans H,?_,correct⟩
  intro p;change dist (H (G p)) p<ε
  linarith only [dist_triangle (H (G p)) (G p) p,total (G p),near p,show r≤ε/3 from min_le_right _ _,ep]

theorem main : H1 → H2 → OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro planar cleanup c ρ pos A ε ep
  let DiskChart (D:Set Plane)(e:Plane→Space):Prop :=
    ∃O:OpenPartialHomeomorph Space Space,∀u∈D,flat u∈O.source ∧ e u=O (flat u)
  obtain ⟨δ,dp,act⟩:=planar_return_and_strict_interior_camera_cleanup_give_entire_marked_spatial_stability planar cleanup c ρ pos A ε ep
  refine ⟨δ,dp,?_⟩
  intro O near
  let e:=fun u:Plane=>O (flat u)
  have chart:DiskChart (closedBall c ρ) e:=⟨O,fun u hu=>⟨(near u hu).1,rfl⟩⟩
  exact act e chart (fun u hu=>(near u hu).2)
end
end OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
