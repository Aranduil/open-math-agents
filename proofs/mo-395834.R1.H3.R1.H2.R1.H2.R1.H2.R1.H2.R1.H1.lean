import OMAReductions.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-!
Controlled planar extension for the folding vessel problem of Nandakumar R,
formalized by Vol Case. Credit: @damred for the geometric measured mesh,
contact, and controlled extension arguments. The qualitative planar
Schoenflies theorem is replayed with original credit to @bigdegenenergy
and associated cited PaperLib authors, from the public upstream proof
mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3, blob c161a2c392486ef9cc948487eb6690c15b2fe1b6; those source blocks are preserved in a dedicated credited namespace.
-/

namespace A3ControlledPlanarChild
section
open Set Metric Topology 
namespace ActualFoldingGrid.OpticalSpline
noncomputable section

/-- All scales at once. If a positive discrepancy never occurs at zero measured
defect on a compact family, one bounded increasing continuous reading, exactly
zero at zero, dominates all the signed discrepancies. No polyhedral rate or
pre-existing uniform modulus is assumed. -/
theorem one_bounded_continuous_monotone_modulus_for_all_positive_discrepancies_of_a_compact_observation
    {X:Type*}[TopologicalSpace X][CompactSpace X](gap pay:C(X,ℝ))
    (nonneg:∀x,0≤gap x)(zero:∀x,gap x=0 → pay x≤0):
    ∃ω:C(ℝ,ℝ),Monotone ω ∧ ω 0=0 ∧ (∃B:ℝ,∀t,ω t∈Icc (0:ℝ) B) ∧ ∀x,pay x≤ω (gap x):=by
  classical
  obtain ⟨C,cap⟩:=(isCompact_range pay.continuous).bddAbove
  let M:=|C|+1
  have pm:0<M:=by dsimp [M];positivity
  have bound(x:X):pay x≤M:=(cap (mem_range_self x)).trans (by dsimp [M];linarith [le_abs_self C])
  let b:=fun n:ℕ=>M*(1/2:ℝ)^n
  have pb(n:ℕ):0<b n:=by dsimp [b];positivity
  have small(n:ℕ):∃r:ℝ,0<r ∧ ∀x:X,b (n+1)≤pay x → r≤gap x:=by
    let bad: Set X:={x|b (n+1)≤pay x}
    by_cases ne:bad.Nonempty
    · have cmp:IsCompact bad:=(isClosed_le continuous_const pay.continuous).isCompact 
      obtain ⟨x,hx,least⟩:=cmp.exists_isMinOn ne gap.continuous.continuousOn
      have pos:0<gap x:=by
        by_contra! h
        have eq:=le_antisymm h (nonneg x)
        exact (not_le_of_gt (pb (n+1))) ((show b (n+1)≤pay x from hx).trans (zero x eq))
      exact ⟨gap x,pos,fun p hp=>least hp⟩
    · exact ⟨1,zero_lt_one,fun x hx=>False.elim (ne ⟨x,hx⟩)⟩
  choose r rp good using small
  let wave:=fun (n:ℕ)(t:ℝ)=>b n*min 1 (max 0 (t/r n))
  have pos(n:ℕ)(t:ℝ):0≤wave n t:=mul_nonneg (pb n).le (le_min zero_le_one (le_max_left _ _))
  have ub(n:ℕ)(t:ℝ):wave n t≤b n:=by
    dsimp [wave];simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (max 0 (t/r n))) (pb n).le
  have bs:Summable b:=(summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).mul_left M
  have su(t:ℝ):Summable (fun n=>wave n t):=Summable.of_nonneg_of_le (fun n=>pos n t) (fun n=>ub n t) bs
  let ω:C(ℝ,ℝ):=⟨fun t=>∑'n,wave n t,continuous_tsum (fun n=>by dsimp [wave];fun_prop) bs
       (fun n t=>by rw [Real.norm_eq_abs,abs_of_nonneg (pos n t)];exact ub n t)⟩
  refine ⟨ω,?_,?_,⟨∑'n,b n,fun t=>⟨tsum_nonneg (fun n=>pos n t),(su t).tsum_le_tsum (fun n=>ub n t) bs⟩⟩,?_⟩
  · intro p q pq;apply (su p).tsum_le_tsum _ (su q);intro n
    exact mul_le_mul_of_nonneg_left (min_le_min_left _ (max_le_max_left _ (div_le_div_of_nonneg_right pq (rp n).le))) (pb n).le
  · change (∑'n,wave n 0)=0;simp [wave]
  · intro x;by_cases px:0<pay x
    · obtain ⟨n,lo,hi⟩:=exists_nat_pow_near_of_lt_one (div_pos px pm) ((div_le_one pm).mpr (bound x))
        (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
      have lb:b (n+1)≤pay x:=by dsimp [b];rw [mul_comm];exact ((lt_div_iff₀ pm).mp lo).le
      have hb:pay x≤b n:=by dsimp [b];rw [mul_comm];exact (div_le_iff₀ pm).mp hi
      have step:1≤gap x/r n:=(one_le_div (rp n)).mpr (good n x lb)
      have eq:wave n (gap x)=b n:=by dsimp [wave];rw [min_eq_left (step.trans (le_max_right _ _)),mul_one]
      exact hb.trans (eq ▸ ((su (gap x)).le_tsum n (fun i _=>pos i (gap x))))
    · exact (le_of_not_gt px).trans (tsum_nonneg (fun n=>pos n (gap x)))
end
end ActualFoldingGrid.OpticalSpline
end

section
open Set Metric Topology 
namespace ActualFoldingGrid.OpticalSpline
noncomputable section

/-- Exact, jointly continuous monotone interpolation; the family of occupied
lines, the compact label set, and the number of labels per line are unrestricted.
No uniform slope, separation margin, number of panels or preliminary isotopy
is required. -/
theorem one_bounded_monotone_reader_extends_all_order_consistent_observations_on_all_genuine_scan_lines
    {X B:Type*}[TopologicalSpace X][CompactSpace X][Nonempty X][MetricSpace B]
    (b:C(X,B))(x v:C(X,ℝ))(coherent:∀p q:X,b p=b q → x p≤x q → v p≤v q):
    ∃F:C(B×ℝ,ℝ),(∀z:B,Monotone (fun u=>F (z,u))) ∧ (∃L:ℝ,∀y,|F y|≤L) ∧ ∀p,F (b p,x p)=v p:=by
  let d:C(X×X,ℝ):=⟨fun z=>dist (b z.1) (b z.2)+max 0 (x z.1-x z.2),by fun_prop⟩
  let y:C(X×X,ℝ):=⟨fun z=>v z.1-v z.2,by fun_prop⟩
  have pos(p:X×X):0≤d p:=add_nonneg dist_nonneg (le_max_left _ _)
  have anchor(p:X×X)(h:d p=0):y p≤0:=by
    let l:=dist (b p.1) (b p.2)
    have hl:0≤l:=dist_nonneg
    change l+max 0 (x p.1-x p.2)=0 at h
    have max0:=le_max_left (0:ℝ) (x p.1-x p.2)
    have same:b p.1=b p.2:=dist_eq_zero.mp (show l=0 by linarith)
    exact sub_nonpos.mpr (coherent _ _ same (by linarith [le_max_right (0:ℝ) (x p.1-x p.2)]))
  obtain ⟨ω,mono,z0,⟨R,Rb⟩,major⟩:=one_bounded_continuous_monotone_modulus_for_all_positive_discrepancies_of_a_compact_observation d y pos anchor
  let W:=fun (u:B×ℝ)(p:X)=>v p+ω (dist u.1 (b p)+max 0 (u.2-x p))
  have wc:Continuous (fun z:(B×ℝ)×X=>W z.1 z.2):=by dsimp [W];fun_prop
  let F:C(B×ℝ,ℝ):=⟨fun z=>sInf (W z '' univ),isCompact_univ.continuous_sInf (f:=W) wc⟩
  have att(z:B×ℝ):∃p:X,F z=W z p ∧ ∀q:X,W z p≤W z q:=by
    obtain ⟨p,_,eq,least⟩:=isCompact_univ.exists_sInf_image_eq_and_le univ_nonempty (show Continuous (W z) from wc.comp (.prodMk_right z)).continuousOn
    exact ⟨p,eq,fun q=>least q (mem_univ _)⟩
  obtain ⟨M,cap⟩:=(isCompact_range (continuous_abs.comp v.continuous)).bddAbove
  refine ⟨F,?_,⟨M+R,?_⟩,?_⟩
  · intro z i j ij
    obtain ⟨p,pi,least⟩:=att (z,i);obtain ⟨q,qj,_⟩:=att (z,j)
    change F (z,i) ≤ F (z,j);rw [pi,qj];apply (least q).trans;dsimp only [W]
    exact add_le_add le_rfl (mono (add_le_add le_rfl (max_le_max_left _ (sub_le_sub_right ij _))))
  · intro t;obtain ⟨p,eq,_⟩:=att t;rw [eq];change |v p+ω _|≤M+R
    apply (abs_add_le _ _).trans;apply add_le_add (cap (mem_range_self p))
    rw [abs_of_nonneg (Rb _).1];exact (Rb _).2
  · intro p;obtain ⟨q,eq,least⟩:=att (b p,x p);rw [eq]
    have atp:W (b p,x p) p=v p:=by simp [W,z0]
    refine le_antisymm ((least p).trans atp.le) ?_
    have h:=major (p,q);change v p-v q≤ω (dist (b p) (b q)+max 0 (x p-x q)) at h
    dsimp [W];linarith
end
end ActualFoldingGrid.OpticalSpline
end

section
open Set Metric Topology Filter
namespace ActualFoldingGrid.OpticalSpline
noncomputable section

/-- The inverse varies continuously with the entire base, even at a parameter
where the compact set of prescribed marks along a scan line changes. -/
theorem adding_the_free_scalar_to_a_continuously_moving_bounded_monotone_reader_is_a_genuine_global_fibrewise_homeomorphism
    {B:Type*}[TopologicalSpace B](F:C(B×ℝ,ℝ))
    (mon:∀b:B,Monotone (fun x=>F (b,x)))(R:ℝ)(small:∀p,|F p|≤R):
    ∃E:(B×ℝ)≃ₜ(B×ℝ),(∀b x,E (b,x)=(b,x+F (b,x))) ∧ (∀p,(E.symm p).1=p.1):=by
  let f:=fun (b:B)(x:ℝ)=>x+F (b,x)
  have st(b:B):StrictMono (f b):=fun _ _ lt=>add_lt_add_of_lt_of_le lt (mon b lt.le)
  have onto(b:B):Function.Surjective (f b):=by
    intro y;apply mem_range_of_exists_le_of_exists_ge (show Continuous (f b) by dsimp [f];fun_prop)
    · refine ⟨y-R,?_⟩;dsimp [f];linarith [(abs_le.mp (small (b,y-R))).2]
    · refine ⟨y+R,?_⟩;dsimp [f];linarith [(abs_le.mp (small (b,y+R))).1]
  let g:=fun (p:B×ℝ)=>(onto p.1 p.2).choose
  have inv(p:B×ℝ):f p.1 (g p)=p.2:=(onto p.1 p.2).choose_spec
  have l(b:B)(x:ℝ):g (b,f b x)=x:=(st b).injective (inv (b,f b x))
  have gc:Continuous g:=by
    rw [continuous_iff_continuousAt];intro p
    apply tendsto_order.mpr;constructor
    · intro a ha
      have start:f p.1 a<p.2:=((st _) ha).trans_eq (inv p)
      have cf:Continuous (fun q:B×ℝ=>f q.1 a):=by dsimp [f];fun_prop
      filter_upwards [cf.continuousAt.eventually_lt continuous_snd.continuousAt start] with q h
      exact (st _).lt_iff_lt.mp (h.trans_eq (inv q).symm)
    · intro b hb
      have endp:p.2<f p.1 b:=(inv p).symm.trans_lt ((st _) hb)
      have cf:Continuous (fun q:B×ℝ=>f q.1 b):=by dsimp [f];fun_prop
      filter_upwards [continuous_snd.continuousAt.eventually_lt cf.continuousAt endp] with q h
      exact (st _).lt_iff_lt.mp ((inv q).trans_lt h)
  let E:(B×ℝ)≃ₜ(B×ℝ):={
    toFun:=fun p=>(p.1,f p.1 p.2)
    invFun:=fun p=>(p.1,g p)
    left_inv:=fun p=>Prod.ext rfl (l _ _)
    right_inv:=fun p=>Prod.ext rfl (inv p)
    continuous_toFun:=continuous_fst.prodMk (continuous_snd.add F.continuous)
    continuous_invFun:=continuous_fst.prodMk gc }
  exact ⟨E,fun _ _=>rfl,fun _=>rfl⟩
end
end ActualFoldingGrid.OpticalSpline
end

section
open Set Metric Topology 
namespace ActualFoldingGrid.OpticalSpline
noncomputable section

/-- Two continuous compact sets of measured ordinates can be straightened
simultaneously by one genuine ambient homeomorphism fixing every other
coordinate exactly. Strict order, including all ties, on the actually
occupied fibres is necessary and sufficient. -/
theorem one_genuine_global_base_preserving_positive_ambient_realization_exists_exactly_when_all_observed_line_orders_agree
    {X B:Type*}[TopologicalSpace X][CompactSpace X][Nonempty X][MetricSpace B]
    (b:C(X,B))(x v:C(X,ℝ)):
    (∀p q:X,b p=b q → (x p≤x q ↔ v p≤v q)) ↔
      ∃H:(B×ℝ)≃ₜ(B×ℝ),(∀z,(H z).1=z.1) ∧ (∀z:B,StrictMono (fun u=>(H (z,u)).2)) ∧ ∀p,H (b p,x p)=(b p,v p):=by
  constructor
  · intro order
    obtain ⟨U,mu,⟨R,br⟩,exactU⟩:=one_bounded_monotone_reader_extends_all_order_consistent_observations_on_all_genuine_scan_lines b x v
      (fun p q eq=>(order p q eq).mp)
    obtain ⟨V,mv,⟨S,bs⟩,exactV⟩:=one_bounded_monotone_reader_extends_all_order_consistent_observations_on_all_genuine_scan_lines b v x
      (fun p q eq=>(order p q eq).mpr)
    obtain ⟨F,forward,_⟩:=adding_the_free_scalar_to_a_continuously_moving_bounded_monotone_reader_is_a_genuine_global_fibrewise_homeomorphism U mu R br
    obtain ⟨G,back,gb⟩:=adding_the_free_scalar_to_a_continuously_moving_bounded_monotone_reader_is_a_genuine_global_fibrewise_homeomorphism V mv S bs
    have gm(z:B):StrictMono (fun y=>(G (z,y)).2):=by intro u v uv;change (G (z,u)).2<(G (z,v)).2;rw [back,back];exact add_lt_add_of_lt_of_le uv (mv z uv.le)
    have inv(z:B)(a:ℝ):G (z,(G.symm (z,a)).2)=(z,a):=by
      have e:(z,(G.symm (z,a)).2)=G.symm (z,a):=Prod.ext (gb (z,a)).symm rfl
      rw [e,G.apply_symm_apply]
    have im(z:B):StrictMono (fun a=>(G.symm (z,a)).2):=by
      intro c d cd;apply (gm z).lt_iff_lt.mp;change (G (z,(G.symm (z,c)).2)).2<(G (z,(G.symm (z,d)).2)).2
      rw [inv,inv];exact cd
    refine ⟨F.trans G.symm,?_,?_,?_⟩
    · rintro ⟨z,t⟩;change (G.symm (F (z,t))).1=z;rw [gb,forward]
    · intro z c d cd;change (G.symm (F (z,c))).2<(G.symm (F (z,d))).2
      rw [forward,forward];exact im z (add_lt_add_of_lt_of_le cd (mu z cd.le))
    · intro p;apply G.injective;change G (G.symm (F (b p,x p)))=G (b p,v p)
      rw [G.apply_symm_apply,forward,back,exactU,exactV,add_comm]
  · rintro ⟨H,_,order,fit⟩ p q eq
    have a:(H (b p,x p)).2=v p:=congrArg Prod.snd (fit p)
    have d:(H (b p,x q)).2=v q:=by rw [eq];exact congrArg Prod.snd (fit q)
    rw [←a,←d];exact (order _).le_iff_le.symm
end
end ActualFoldingGrid.OpticalSpline
end

section
open Set Metric Topology Filter
namespace ActualFoldingGrid.OpticalSpline
noncomputable section

/-- Clip an otherwise uncontrolled ordered extension between two continuous
strictly ordered walls, even where they agree. No slack in the prescribed
motion of the observed labels is lost. -/
theorem controlled_compact_scan_extension_with_two_moving_walls
 {X B:Type*}[TopologicalSpace X][CompactSpace X][Nonempty X][MetricSpace B]
 (b:C(X,B))(x v:C(X,ℝ))
 (ord:∀p q:X,b p=b q → (x p≤x q ↔ v p≤v q))
 (L U:C(B×ℝ,ℝ))(lo:∀b:B,StrictMono (fun s=>L (b,s)))(hi:∀b:B,StrictMono (fun s=>U (b,s)))
 (bounds:∀z:B×ℝ,L z≤U z)(R:ℝ)(budget:∀z:B×ℝ,z.2-R≤L z ∧ U z≤z.2+R)
 (fit:∀p:X,L (b p,x p)≤v p ∧ v p≤U (b p,x p)):
 ∃E:(B×ℝ)≃ₜ(B×ℝ),(∀z,(E z).1=z.1) ∧ (∀b:B,StrictMono (fun s=>(E (b,s)).2)) ∧
 (∀p:X,E (b p,x p)=(b p,v p)) ∧ (∀z:B×ℝ,L z≤(E z).2 ∧ (E z).2≤U z):=by
 obtain ⟨H,base,strict,exactH⟩:=(one_genuine_global_base_preserving_positive_ambient_realization_exists_exactly_when_all_observed_line_orders_agree b x v).mp ord
 let f:=fun (b:B)(s:ℝ)=>max (L (b,s)) (min (U (b,s)) (H (b,s)).2)
 have cf:Continuous (fun p:B×ℝ=>f p.1 p.2):=L.continuous.max (U.continuous.min (continuous_snd.comp H.continuous))
 have st(b:B):StrictMono (f b):=by
  intro u v uv;apply max_lt_max (lo b uv)
  exact lt_min ((min_le_left _ _).trans_lt (hi b uv)) ((min_le_right _ _).trans_lt (strict b uv))
 have edges(z:B×ℝ):L z≤f z.1 z.2 ∧ f z.1 z.2≤U z:=
  ⟨le_max_left _ _,max_le (bounds _) (min_le_left _ _)⟩
 have onto(b:B):Function.Surjective (f b):=by
  intro y;apply mem_range_of_exists_le_of_exists_ge (cf.comp (continuous_const.prodMk continuous_id))
  · exact ⟨y-R,(((edges (b,y-R)).2).trans (budget (b,y-R)).2).trans_eq (sub_add_cancel y R)⟩
  · exact ⟨y+R,(add_sub_cancel_right y R).symm.trans_le (((budget (b,y+R)).1).trans (edges (b,y+R)).1)⟩
 let g:=fun (p:B×ℝ)=>(onto p.1 p.2).choose
 have inv(p:B×ℝ):f p.1 (g p)=p.2:=(onto p.1 p.2).choose_spec
 have l(b:B)(x:ℝ):g (b,f b x)=x:=(st b).injective (inv (b,f b x))
 have gc:Continuous g:=by
   rw [continuous_iff_continuousAt];intro p
   apply tendsto_order.mpr;constructor
   · intro a ha
     have start:f p.1 a<p.2:=((st _) ha).trans_eq (inv p)
     have cf:Continuous (fun q:B×ℝ=>f q.1 a):=cf.comp (continuous_fst.prodMk continuous_const)
     filter_upwards [cf.continuousAt.eventually_lt continuous_snd.continuousAt start] with q h
     exact (st _).lt_iff_lt.mp (h.trans_eq (inv q).symm)
   · intro b hb
     have endp:p.2<f p.1 b:=(inv p).symm.trans_lt ((st _) hb)
     have cf:Continuous (fun q:B×ℝ=>f q.1 b):=cf.comp (continuous_fst.prodMk continuous_const)
     filter_upwards [continuous_snd.continuousAt.eventually_lt cf.continuousAt endp] with q h
     exact (st _).lt_iff_lt.mp ((inv q).trans_lt h)
 let E:(B×ℝ)≃ₜ(B×ℝ):={
   toFun:=fun p=>(p.1,f p.1 p.2)
   invFun:=fun p=>(p.1,g p)
   left_inv:=fun p=>Prod.ext rfl (l _ _)
   right_inv:=fun p=>Prod.ext rfl (inv p)
   continuous_toFun:=continuous_fst.prodMk cf
   continuous_invFun:=continuous_fst.prodMk gc }

 refine ⟨E,fun _=>rfl,st,?_,edges⟩
 intro p;refine Prod.ext (show (E (b p,x p)).1=(b p,v p).1 from rfl) ?_;change max (L (b p,x p)) (min (U (b p,x p)) (H (b p,x p)).2)=v p
 rw [exactH,min_eq_right (fit p).2,max_eq_right (fit p).1]

end
end ActualFoldingGrid.OpticalSpline
end

section
open Set Metric Topology
namespace ActualFoldingGrid.OpticalSpline
noncomputable section

/-- An order-preserving calibration of arbitrary compact marked strands
can be carried out at exactly its maximum measured scalar motion.  Off
the 2d-neighborhood of the original strands the ambient map is identity:
no bound on slopes, multiplicity or complexity of the observed set. -/
theorem arbitrary_ordered_compact_strands_have_a_near_identity_extension_supported_in_twice_the_measured_error_neighborhood
 {X B:Type*}[TopologicalSpace X][CompactSpace X][Nonempty X][MetricSpace B]
 (b:C(X,B))(x v:C(X,ℝ))(d:ℝ)(dp:0≤d)
 (ord:∀p q:X,b p=b q → (x p≤x q ↔ v p≤v q))(small:∀p:X,|v p-x p|≤d):
 ∃E:(B×ℝ)≃ₜ(B×ℝ),(∀z,(E z).1=z.1) ∧ (∀b:B,StrictMono (fun s=>(E (b,s)).2)) ∧
  (∀p:X,E (b p,x p)=(b p,v p)) ∧ (∀z,|(E z).2-z.2|≤d) ∧
  ∀z,2*d≤ infDist z (range (fun p:X=>(b p,x p)))→E z=z:=by
 let S:=range (fun p:X=>(b p,x p))
 let D:C(B×ℝ,ℝ):=⟨fun z=>max 0 (d-infDist z S/2),continuous_const.max (continuous_const.sub ((continuous_infDist_pt S).div_const _))⟩
 have Dpos(z:B×ℝ):0≤D z:=le_max_left _ _
 have Dsmall(z:B×ℝ):D z≤d:=max_le dp (by linarith [infDist_nonneg (x:=z) (s:=S)])
 have vary(z w:B×ℝ):D z≤D w+dist z w/2:=by
  change max 0 _≤_;apply max_le
  · linarith [Dpos w,dist_nonneg (x:=z) (y:=w)]
  · have h:d-infDist w S/2≤D w:=le_max_right _ _
    have j:=infDist_le_infDist_add_dist (x:=w) (y:=z) (s:=S)
    rw [dist_comm w z] at j;linarith
 let L:C(B×ℝ,ℝ):=⟨fun z=>z.2-D z,continuous_snd.sub D.continuous⟩
 let U:C(B×ℝ,ℝ):=⟨fun z=>z.2+D z,continuous_snd.add D.continuous⟩
 have dst(k:B)(s t:ℝ)(lt:s<t):dist (k,s) (k,t)=t-s:=by
  simp [Prod.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr lt.le),sub_nonneg.mpr lt.le]
 have lmono(k:B):StrictMono (fun s=>L (k,s)):=by
  intro s t lt;have h:=vary (k,t) (k,s);rw [dist_comm (k,t) (k,s),dst k s t lt] at h
  change s-D (k,s)<t-D (k,t);linarith
 have umono(k:B):StrictMono (fun s=>U (k,s)):=by
  intro s t lt;have h:=vary (k,s) (k,t);rw [dst k s t lt] at h
  change s+D (k,s)<t+D (k,t);linarith
 have exactD(p:X):D (b p,x p)=d:=by
  change max 0 (d-infDist _ S/2)=_;rw [infDist_zero_of_mem (show (b p,x p)∈S from mem_range_self p)]
  simp [max_eq_right dp]
 obtain ⟨E,base,strict,fit,bound⟩:=controlled_compact_scan_extension_with_two_moving_walls b x v ord L U lmono umono
  (fun z=>by change z.2-D z≤z.2+D z;linarith [Dpos z]) d
  (fun z=>by change z.2-d≤z.2-D z ∧ z.2+D z≤z.2+d;constructor <;>linarith [Dsmall z])
  (fun p=>by change x p-D (b p,x p)≤v p ∧ v p≤x p+D (b p,x p);rw [exactD];have s:=abs_le.mp (small p);constructor <;>linarith)
 refine ⟨E,base,strict,fit,?_,?_⟩
 · intro z;have k:=bound z;change z.2-D z≤(E z).2 ∧ (E z).2≤z.2+D z at k
   exact abs_le.mpr ⟨by linarith [Dsmall z],by linarith [Dsmall z]⟩
 · intro z out;have n:D z=0:=max_eq_left (by change 2*d≤ infDist z S at out;linarith)
   have k:=bound z;change z.2-D z≤(E z).2 ∧ (E z).2≤z.2+D z at k
   exact Prod.ext (base z) (by linarith)
end
end ActualFoldingGrid.OpticalSpline
end

section
open Set Metric Topology 
namespace ActualFoldingGrid.OpticalSpline
noncomputable section

abbrev CalibrationCube:=(ℝ×ℝ)×ℝ
def scanX:CalibrationCube≃ₜCalibrationCube where
 toFun z:=((z.1.2,z.2),z.1.1)
 invFun z:=((z.2,z.1.1),z.1.2)
 left_inv _:=rfl
 right_inv _:=rfl
 continuous_toFun:=by fun_prop
 continuous_invFun:=by fun_prop
def scanY:CalibrationCube≃ₜCalibrationCube where
 toFun z:=((z.1.1,z.2),z.1.2)
 invFun z:=((z.1.1,z.2),z.1.2)
 left_inv _:=rfl
 right_inv _:=rfl
 continuous_toFun:=by fun_prop
 continuous_invFun:=by fun_prop

/-- Two ordered fibre tests, not global injectivity of any shadow.
First compare visible x on actual (y,height) lines. Next compare
visible y on the partly corrected (target x,height) lines. Third
order is automatic because the target planar parametrization is
injective. All coordinates move at most the measured component error
also at every unobserved ambient location. -/
theorem two_comparisons_of_genuine_line_orders_give_one_near_identity_whole_space_calibration_on_every_compact_disk_label
 {X:Type*}[TopologicalSpace X][CompactSpace X][Nonempty X]
 (a b c u v:C(X,ℝ))(d:ℝ)(dp:0≤d)
 (Xorder:∀p q:X,b p=b q→c p=c q→(a p≤a q ↔ u p≤u q))
 (Yorder:∀p q:X,u p=u q→c p=c q→(b p≤b q ↔ v p≤v q))
 (unique:∀p q:X,u p=u q→v p=v q→p=q)
 (bounds:∀p:X,|u p-a p|≤d ∧ |v p-b p|≤d ∧ |c p|≤d):
 ∃H:CalibrationCube≃ₜCalibrationCube,(∀p,H ((a p,b p),c p)=((u p,v p),0)) ∧
 ∀z,|(H z).1.1-z.1.1|≤d ∧ |(H z).1.2-z.1.2|≤d ∧ |(H z).2-z.2|≤d:=by
 let pair(f g:C(X,ℝ)):C(X,ℝ×ℝ):=⟨fun p=>(f p,g p),f.continuous.prodMk g.continuous⟩
 obtain ⟨A,Ab,_,Af,As,_⟩:=arbitrary_ordered_compact_strands_have_a_near_identity_extension_supported_in_twice_the_measured_error_neighborhood (pair b c) a u d dp
  (fun p q k=>Xorder p q (congrArg Prod.fst k) (congrArg Prod.snd k)) (fun p=>(bounds p).1)
 obtain ⟨B,Bb,_,Bf,Bs,_⟩:=arbitrary_ordered_compact_strands_have_a_near_identity_extension_supported_in_twice_the_measured_error_neighborhood (pair u c) b v d dp
  (fun p q k=>Yorder p q (congrArg Prod.fst k) (congrArg Prod.snd k)) (fun p=>(bounds p).2.1)
 obtain ⟨C,Cb,_,Cf,Cs,_⟩:=arbitrary_ordered_compact_strands_have_a_near_identity_extension_supported_in_twice_the_measured_error_neighborhood (pair u v) c (0:C(X,ℝ)) d dp
  (fun p q k=>by obtain rfl:=unique p q (congrArg Prod.fst k) (congrArg Prod.snd k);simp)
  (fun p=>by simpa using (bounds p).2.2)
 let stepX:CalibrationCube≃ₜCalibrationCube:=(scanX.trans A).trans scanX.symm
 let stepY:CalibrationCube≃ₜCalibrationCube:=(scanY.trans B).trans scanY.symm
 have xf(p:X):stepX ((a p,b p),c p)=((u p,b p),c p):=by
   change scanX.symm (A ((pair b c p),a p))=_;rw [Af];rfl
 have yf(p:X):stepY ((u p,b p),c p)=((u p,v p),c p):=by
   change scanY.symm (B ((pair u c p),b p))=_;rw [Bf];rfl
 refine ⟨(stepX.trans stepY).trans C,?_,?_⟩
 · intro p;change C (stepY (stepX ((a p,b p),c p)))=_
   rw [xf,yf];exact Cf p
 · intro z
   let x:=stepX z
   let y:=stepY x
   have x₁:|x.1.1-z.1.1|≤d:=As (scanX z)
   have x₂:x.1.2=z.1.2:=congrArg (fun t:ℝ×ℝ=>t.1) (Ab (scanX z))
   have x₃:x.2=z.2:=congrArg (fun t:ℝ×ℝ=>t.2) (Ab (scanX z))
   have y₁:y.1.1=x.1.1:=by
    have e:=congrArg (fun t:ℝ×ℝ=>t.1) (Bb (scanY x));exact e
   have y₂:|y.1.2-x.1.2|≤d:=Bs (scanY x)
   have y₃:y.2=x.2:=by
    have e:=congrArg (fun t:ℝ×ℝ=>t.2) (Bb (scanY x));exact e
   change |(C y).1.1-z.1.1|≤d ∧ |(C y).1.2-z.1.2|≤d ∧ |(C y).2-z.2|≤d
   rw [Cb,y₁,←x₂,←x₃,←y₃];exact ⟨x₁,y₂,Cs y⟩
end
end ActualFoldingGrid.OpticalSpline
end

section
open Set Metric Topology 
open OMA.S_mo_395834
namespace ActualFoldingGrid.OpticalSpline
noncomputable section

def genuineCalibrationCoords:Space≃ₜCalibrationCube where
 toFun z:=((z 0,z 1),z 2)
 invFun z:=!₂[z.1.1,z.1.2,z.2]
 left_inv z:=by ext i;fin_cases i <;>rfl
 right_inv _:=rfl
 continuous_toFun:=by fun_prop
 continuous_invFun:=by change Continuous (fun z:CalibrationCube=>WithLp.toLp 2 ![z.1.1,z.1.2,z.2]);fun_prop

theorem three_real_coordinate_budgets_give_the_euclidean_spatial_diagonal_bound
 {x y:Space}{d:ℝ}(dp:0≤d)(H:∀i:Fin 3,|x i-y i|≤d):dist x y≤Real.sqrt 3*d:=by
 have sq(i:Fin 3):(x i-y i)^2≤d^2:=(sq_le_sq.mpr (by simpa [abs_of_nonneg dp] using H i))
 rw [dist_eq_norm,EuclideanSpace.norm_eq,Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) dp)]
 simp only [Fin.sum_univ_three,PiLp.sub_apply,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (by norm_num:0≤(3:ℝ))]
 linarith [sq 0,sq 1,sq 2]

/-- A sharp componentwise ambient budget, hence at most √3 times the
observed Euclidean error at every point of space. No planar shadow
is required to be injective. -/
theorem arbitrary_compact_spatial_multigraphs_with_two_observed_line_orders_can_be_corrected_parametrically_to_the_target_with_square_root_three_control
 {X:Type*}[TopologicalSpace X][CompactSpace X][Nonempty X]
 (f:C(X,Space))(raw:C(X,Plane))(ri:Function.Injective raw)(d:ℝ)(dp:0≤d)
 (close:∀p,dist (f p) (flat (raw p))≤d)
 (xord:∀p q:X,f p 1=f q 1→f p 2=f q 2→(f p 0≤f q 0 ↔ raw p 0≤raw q 0))
 (yord:∀p q:X,raw p 0=raw q 0→f p 2=f q 2→(f p 1≤f q 1 ↔ raw p 1≤raw q 1)):
 ∃H:Space≃ₜSpace,(∀p,H (f p)=flat (raw p)) ∧ ∀z,dist (H z) z≤Real.sqrt 3*d:=by
 let atF(i:Fin 3):C(X,ℝ):=⟨fun p=>f p i,by fun_prop⟩
 let atR(i:Fin 2):C(X,ℝ):=⟨fun p=>raw p i,by fun_prop⟩
 have cb(p:X)(i:Fin 3):|(flat (raw p)) i-f p i|≤d:=by
  rw [←Real.dist_eq];exact (PiLp.dist_apply_le (flat (raw p)) (f p) i).trans ((dist_comm _ _).trans_le (close p))
 have eq(p q:X)(a:atR 0 p=atR 0 q)(b:atR 1 p=atR 1 q):p=q:=by
  apply ri;ext j;fin_cases j
  · exact a
  · exact b
 obtain ⟨K,matchAll,budget⟩:=two_comparisons_of_genuine_line_orders_give_one_near_identity_whole_space_calibration_on_every_compact_disk_label
  (atF 0) (atF 1) (atF 2) (atR 0) (atR 1) d dp xord yord eq
  (fun p=>⟨cb p 0,cb p 1,by simpa [flat,atF] using cb p 2⟩)
 let Q:=genuineCalibrationCoords
 let H:Space≃ₜSpace:=(Q.trans K).trans Q.symm
 refine ⟨H,?_,?_⟩
 · intro p;apply Q.injective
   change Q (Q.symm (K (Q (f p))))=Q (flat (raw p))
   rw [Q.apply_symm_apply];exact matchAll p
 · intro z;apply three_real_coordinate_budgets_give_the_euclidean_spatial_diagonal_bound dp
   intro i;have h:=budget (Q z)
   have reads:Q (H z)=K (Q z):=Q.apply_symm_apply _
   rw [←reads] at h;fin_cases i
   · exact h.1
   · exact h.2.1
   · exact h.2.2
end
end ActualFoldingGrid.OpticalSpline
end

section
open Set Metric Topology 
open OMA.S_mo_395834
namespace ActualFoldingGrid.OpticalSpline
noncomputable section

/-- Literal standard-plate conclusion with two observed ordering tests.
Its delta is universal, even on arbitrary compact subsets of the mark,
and depends on no modulus of continuity of the given spatial chart. -/
theorem the_literal_unit_plate_ambient_correction_holds_with_delta_epsilon_over_two_for_every_two_order_chart
 (ε:ℝ)(ep:0<ε)(O:OpenPartialHomeomorph Space Space)
 (K:Set Plane)(compactK:IsCompact K)
 (close:∀u∈K,flat u∈O.source ∧ dist (O (flat u)) (flat u)<ε/2)
 (testX:∀p∈K,∀q∈K,O (flat p) 1=O (flat q) 1→O (flat p) 2=O (flat q) 2→
      (O (flat p) 0≤O (flat q) 0 ↔ p 0≤q 0))
 (testY:∀p∈K,∀q∈K,p 0=q 0→O (flat p) 2=O (flat q) 2→
      (O (flat p) 1≤O (flat q) 1 ↔ p 1≤q 1)):
 ∃H:Space≃ₜSpace,(∀z,dist (H z) z<ε) ∧ ∀p∈K,H (O (flat p))=flat p:=by
 classical
 rcases K.eq_empty_or_nonempty with rfl|ne
 · exact ⟨Homeomorph.refl _,fun _=>by simpa using ep,by simp⟩
 letI:CompactSpace (↥K):=isCompact_iff_compactSpace.mp compactK
 letI:Nonempty (↥K):=ne.to_subtype
 let r:C(↥K,Plane):=⟨Subtype.val,continuous_subtype_val⟩
 let f:C(↥K,Space):=⟨fun p=>O (flat p.val),O.continuousOn.comp_continuous (by
   change Continuous (fun p:↥K=>WithLp.toLp 2 ![p.val 0,p.val 1,(0:ℝ)])
   fun_prop) (fun p=>(close p.val p.property).1)⟩
 obtain ⟨H,matchH,bd⟩:=arbitrary_compact_spatial_multigraphs_with_two_observed_line_orders_can_be_corrected_parametrically_to_the_target_with_square_root_three_control
  f r Subtype.val_injective (ε/2) (by linarith) (fun p=>(close _ p.property).2.le)
  (fun p q=>testX _ p.property _ q.property) (fun p q=>testY _ p.property _ q.property)
 refine ⟨H,?_,fun p hp=>matchH ⟨p,hp⟩⟩
 have k:Real.sqrt 3<2:=by nlinarith [Real.sq_sqrt (by norm_num:0≤(3:ℝ)),Real.sqrt_nonneg 3]
 intro z;exact (bd z).trans_lt (by nlinarith only [mul_lt_mul_of_pos_right k ep])
end
end ActualFoldingGrid.OpticalSpline
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- An injective circle map whose marked motion admits a continuous short
angle has a strictly increasing lift. No orientation or order is an
assumption. The positive degree follows from the actual lifted increment. -/
theorem every_injective_rim_motion_with_a_single_continuous_displacement_angle_has_a_strictly_increasing_real_lift
 (h:C(Circle,Circle))(inj:Function.Injective h)(θ:C(Circle,ℝ))
 (read:∀z:Circle,Circle.exp (θ z)*z=h z):
 StrictMono (fun s:ℝ=>s+θ (Circle.exp s)):=by
 let F:=fun s:ℝ=>s+θ (Circle.exp s)
 have c:Continuous F:=continuous_id.add (θ.continuous.comp Circle.exp.continuous)
 have eq(s:ℝ):Circle.exp (F s)=h (Circle.exp s):=by
   change Circle.exp (s+θ (Circle.exp s))=_
   rw [Circle.exp_add,mul_comm,read]
 have fi:Function.Injective F:=by
   intro s t same;have exp:Circle.exp s=Circle.exp t:=inj (by rw [←eq,←eq,same])
   change s+θ (Circle.exp s)=t+θ (Circle.exp t) at same
   rw [exp] at same;linarith
 rcases c.strictMono_of_inj fi with r|l
 · exact r
 · have bad:=l (show (0:ℝ)<2*Real.pi by positivity)
   change 2*Real.pi+θ (Circle.exp (2*Real.pi))<0+θ (Circle.exp 0) at bad
   rw [Circle.exp_two_pi,Circle.exp_zero] at bad;linarith [Real.pi_pos]

/-- Every intermediate state of the straight angular homotopy is bijective.
Its inverse need not be supplied, and the bound is on the entire traced
angle, not just its endpoints. -/
theorem fractional_short_rim_motions_are_bijective_at_every_real_time
 (h:C(Circle,Circle))(inj:Function.Injective h)(θ:C(Circle,ℝ))
 (read:∀z:Circle,Circle.exp (θ z)*z=h z)(d:ℝ)(small:∀z:Circle,|θ z|≤d)
 (t:ℝ)(t0:0≤t)(t1:t≤1):
 Function.Bijective (fun z:Circle=>Circle.exp (t*θ z)*z):=by
 let f:=fun s:ℝ=>s+t*θ (Circle.exp s)
 let g:=fun z:Circle=>Circle.exp (t*θ z)*z
 have lift(s:ℝ):Circle.exp (f s)=g (Circle.exp s):=by
   change Circle.exp (s+t*θ (Circle.exp s))=_
   rw [Circle.exp_add];exact mul_comm _ _
 have mono:StrictMono f:=by
   intro a b ab
   have h:=every_injective_rim_motion_with_a_single_continuous_displacement_angle_has_a_strictly_increasing_real_lift h inj θ read ab
   change a+θ (Circle.exp a)<b+θ (Circle.exp b) at h
   change a+t*θ (Circle.exp a)<b+t*θ (Circle.exp b)
   rcases t0.eq_or_lt with q|tp
   · rw [←q];simpa using ab
   · have k:=mul_lt_mul_of_pos_left h tp
     have j:=mul_le_mul_of_nonneg_left ab.le (sub_nonneg.mpr t1)
     nlinarith only [k,j]
 have bounds(s:ℝ):|t*θ (Circle.exp s)|≤d:=by
   rw [abs_mul,abs_of_nonneg t0]
   exact (mul_le_of_le_one_left (abs_nonneg _) t1).trans (small _)
 have onto:Function.Surjective f:=by
   intro y;apply mem_range_of_exists_le_of_exists_ge (show Continuous f from continuous_id.add (continuous_const.mul (θ.continuous.comp Circle.exp.continuous)))
   · refine ⟨y-d,?_⟩;change y-d+t*θ (Circle.exp (y-d))≤y;linarith [(abs_le.mp (bounds (y-d))).2]
   · refine ⟨y+d,?_⟩;change y≤y+d+t*θ (Circle.exp (y+d));linarith [(abs_le.mp (bounds (y+d))).1]
 constructor
 · intro z w same
   let a:=Complex.arg (z:ℂ);let b:=Complex.arg (w:ℂ)
   have az:Circle.exp a=z:=Circle.exp_arg z
   have bw:Circle.exp b=w:=Circle.exp_arg w
   change g z=g w at same
   obtain ⟨k,ek⟩:=Circle.exp_eq_exp.mp (show Circle.exp (f a)=Circle.exp (f b) by rw [lift,lift,az,bw,same])
   have period:Circle.exp (b+k*(2*Real.pi))=Circle.exp b:=Circle.exp_eq_exp.mpr ⟨k,rfl⟩
   have ff:f a=f (b+k*(2*Real.pi)):=by
     change f a=(b+k*(2*Real.pi))+t*θ (Circle.exp (b+k*(2*Real.pi)))
     rw [period,ek];change (b+t*θ (Circle.exp b))+_=_
     ring
   have e:=mono.injective ff;rw [←az,←bw,e,period]
 · intro z;obtain ⟨a,ha⟩:=onto (Complex.arg (z:ℂ))
   exact ⟨Circle.exp a,(lift a).symm.trans ((congrArg Circle.exp ha).trans (Circle.exp_arg z))⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A uniformly small chord motion on the true unit rim has a uniformly
small, continuous real displacement angle. This does not select or order
any vertices, subdivisions, or fixed rim points. -/
theorem sufficiently_close_true_rim_maps_admit_one_small_continuous_displacement_angle
 (η:ℝ)(hp:0<η):∃δ:ℝ,0<δ ∧ ∀h:C(Circle,Circle),
 (∀z:Circle,dist (h z) z<δ)→∃θ:C(Circle,ℝ),(∀z,Circle.exp (θ z)*z=h z) ∧ ∀z,|θ z|<η:=by
 obtain ⟨r,rp,limit⟩:=Metric.continuousAt_iff.mp (Complex.continuousAt_arg Complex.one_mem_slitPlane) η hp
 refine ⟨min 1 r,lt_min zero_lt_one rp,?_⟩
 intro h small
 let k:C(Circle,Circle):=⟨fun z=>h z/z,h.continuous.div' continuous_id⟩
 have kd(z:Circle):dist ((k z):ℂ) 1=dist (h z) z:=by
   change dist (((h z:Circle):ℂ)/(z:ℂ)) 1=dist ((h z:Circle):ℂ) (z:ℂ)
   rw [dist_eq_norm,dist_eq_norm]
   rw [div_sub_one z.coe_ne_zero,norm_div,z.norm_coe,div_one]
 have domain(z:Circle):((k z):ℂ)∈Complex.slitPlane:=Complex.ball_one_subset_slitPlane (by
   change dist ((k z):ℂ) 1<1;rw [kd];exact (small _).trans_le (min_le_left _ _))
 let θ:C(Circle,ℝ):=⟨fun z=>Complex.arg ((k z):ℂ),Complex.continuousOn_arg.comp_continuous (continuous_subtype_val.comp k.continuous) domain⟩
 refine ⟨θ,?_,?_⟩
 · intro z;change Circle.exp (Complex.arg (k z:ℂ))*z=h z
   rw [Circle.exp_arg];exact div_mul_cancel (h z) z
 · intro z;have near:=limit (show dist ((k z):ℂ) 1<r by rw [kd];exact (small _).trans_le (min_le_right _ _))
   simpa [Real.dist_eq,θ] using near

/-- The measured angular track can be made uniformly small in the
original Euclidean chord metric, independently of parametrization. -/
theorem all_fractional_rim_points_move_little_for_small_continuous_real_displacement_angles
 (ε:ℝ)(ep:0<ε):∃η:ℝ,0<η ∧ ∀(θ:C(Circle,ℝ)),(∀z,|θ z|<η)→
 ∀(z:Circle)(t:ℝ),0≤t→t≤1→dist (Circle.exp (t*θ z)*z) z<ε:=by
 obtain ⟨η,pos,ctl⟩:=Metric.continuousAt_iff.mp (Circle.exp.continuous.continuousAt (x:=(0:ℝ))) ε ep
 refine ⟨η,pos,?_⟩;intro θ small z t lo hi
 have q:dist (t*θ z) 0<η:=by
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg lo]
  exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans_lt (small z)
 have close:=ctl q
 rw [Circle.exp_zero] at close
 change dist ((Circle.exp (t*θ z):ℂ)*(z:ℂ)) (z:ℂ)<ε
 rw [dist_eq_norm]
 change dist (Circle.exp (t*θ z):ℂ) (1:ℂ)<ε at close
 rw [dist_eq_norm] at close
 calc
  _=‖((Circle.exp (t*θ z):ℂ)-1)*(z:ℂ)‖:=by congr 1;ring
  _=‖(Circle.exp (t*θ z):ℂ)-1‖:=by rw [norm_mul,z.norm_coe,mul_one]
  _<ε:=close
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

abbrev RawRoundDisk:={z:ℂ // ‖z‖≤1}
abbrev RawExteriorRoom:={z:ℂ // 1≤‖z‖}

def roomDir(p:RawExteriorRoom):Circle:=
 ⟨p.val/(‖p.val‖:ℂ),by
   change p.val/(‖p.val‖:ℂ)∈sphere (0:ℂ) 1
   rw [mem_sphere_zero_iff_norm,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self]
   exact ne_of_gt (lt_of_lt_of_le zero_lt_one p.property)⟩
theorem roomDir_ct:Continuous roomDir:=by
 apply Continuous.subtype_mk
 exact continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm) (fun p=>by
  simp only [ne_eq,Complex.ofReal_eq_zero];exact ne_of_gt (lt_of_lt_of_le zero_lt_one p.property))
theorem roomDir_rebuild(p:RawExteriorRoom):(‖p.val‖:ℂ)*(roomDir p:ℂ)=p.val:=by
 change (‖p.val‖:ℂ)*(p.val/(‖p.val‖:ℂ))=p.val
 have n:(‖p.val‖:ℂ)≠0:=by exact_mod_cast ne_of_gt (lt_of_lt_of_le zero_lt_one p.property)
 field_simp
def roomPolar(r:ℝ)(rp:1≤r)(z:Circle):RawExteriorRoom:=
 ⟨(r:ℂ)*(z:ℂ),by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans rp),z.norm_coe,mul_one];exact rp⟩
theorem roomPolar_norm(r:ℝ)(rp:1≤r)(z:Circle):‖(roomPolar r rp z).val‖=r:=by
 change ‖(r:ℂ)*(z:ℂ)‖=r;rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans rp),z.norm_coe,mul_one]
theorem roomPolar_dir(r:ℝ)(rp:1≤r)(z:Circle):roomDir (roomPolar r rp z)=z:=by
 apply Subtype.ext;change ((r:ℂ)*(z:ℂ))/(‖(roomPolar r rp z).val‖:ℂ)=(z:ℂ)
 rw [roomPolar_norm]
 have n:(r:ℂ)≠0:=by exact_mod_cast ne_of_gt (lt_of_lt_of_le zero_lt_one rp)
 field_simp

/-- An arbitrary true circlewise room motion, not necessarily
differentiable or Lipschitz, gives an actual ambient exterior motion.
The inverse is obtained without making a discontinuous choice of
azimuth branch. -/
theorem arbitrary_continuous_bijective_angular_schedules_give_a_true_radius_preserving_bijection_of_the_entire_exterior
 (T:C(ℝ×Circle,Circle))(onto:∀r:ℝ,1≤r→Function.Bijective (fun z=>T (r,z))):
 ∃G:C(RawExteriorRoom,ℂ),(∀p,G p=(‖p.val‖:ℂ)*(T (‖p.val‖,roomDir p):ℂ)) ∧
 (∀p,‖G p‖=‖p.val‖) ∧ Function.Injective G ∧ ∀p:RawExteriorRoom,∃q:RawExteriorRoom,G q=p.val:=by
 let G:C(RawExteriorRoom,ℂ):=⟨fun p=>(‖p.val‖:ℂ)*(T (‖p.val‖,roomDir p):ℂ),
  (Complex.continuous_ofReal.comp continuous_subtype_val.norm).mul (continuous_subtype_val.comp (T.continuous.comp (continuous_subtype_val.norm.prodMk roomDir_ct)))⟩
 have normG(p:RawExteriorRoom):‖G p‖=‖p.val‖:=roomPolar_norm _ p.property _
 have read(p:RawExteriorRoom):roomDir ⟨G p,by rw [normG];exact p.property⟩=T (‖p.val‖,roomDir p):=roomPolar_dir _ p.property _
 refine ⟨G,fun _=>rfl,normG,?_,?_⟩
 · intro x y he;have rad:‖x.val‖=‖y.val‖:=by rw [←normG x,←normG y,he]
   have same:T (‖x.val‖,roomDir x)=T (‖y.val‖,roomDir y):=by
     rw [←read x,←read y];congr 1;exact Subtype.ext he
   rw [rad] at same
   have e:roomDir x=roomDir y:=(onto _ y.property).1 same
   apply Subtype.ext;rw [←roomDir_rebuild x,←roomDir_rebuild y,rad,e]
 · intro p
   obtain ⟨z,eq⟩:=(onto _ p.property).2 (roomDir p)
   change T (‖p.val‖,z)=roomDir p at eq
   refine ⟨roomPolar _ p.property z,?_⟩
   change (‖(roomPolar _ p.property z).val‖:ℂ)*(T (‖(roomPolar _ p.property z).val‖,roomDir (roomPolar _ p.property z)):ℂ)=_
   rw [roomPolar_norm,roomPolar_dir,eq,roomDir_rebuild]
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Gluing across the entire unfixed circular rim. An arbitrary compact
disk homeomorphism and a continuous radius-dependent exterior circle
motion agree on the reference rim only. The resulting plane
homeomorphism is constructed, not assumed. -/
theorem arbitrary_true_closed_disk_correspondence_and_a_matching_circular_exterior_sweep_glue_to_a_single_plane_homeomorphism
 (h:RawRoundDisk≃ₜRawRoundDisk)(T:C(ℝ×Circle,Circle))
 (all:∀r:ℝ,1≤r→Function.Bijective (fun z=>T (r,z)))
 (joint:∀z:Circle,(h ⟨z,by rw [z.norm_coe]⟩).val=(T (1,z):ℂ)):
 ∃E:ℂ≃ₜℂ,(∀p:RawRoundDisk,E p.val=(h p).val) ∧
 ∀p:RawExteriorRoom,E p.val=(‖p.val‖:ℂ)*(T (‖p.val‖,roomDir p):ℂ):=by
 classical
 obtain ⟨G,formula,ng,inj,onto⟩:=arbitrary_continuous_bijective_angular_schedules_give_a_true_radius_preserving_bijection_of_the_entire_exterior T all
 let F:=fun z:ℂ=>if p:‖z‖≤1 then (h ⟨z,p⟩).val else G ⟨z,(not_le.mp p).le⟩
 have fi(p:RawRoundDisk):F p.val=(h p).val:=by dsimp [F];rw [dif_pos p.property]
 have fo(p:RawExteriorRoom):F p.val=G p:=by
  by_cases q:‖p.val‖≤1
  · have one:‖p.val‖=1:=le_antisymm q p.property
    let z:Circle:=⟨p.val,mem_sphere_zero_iff_norm.mpr one⟩
    have d:roomDir p=z:=by apply Subtype.ext;change p.val/(‖p.val‖:ℂ)=p.val;rw [one];simp
    rw [fi ⟨p.val,q⟩,formula,d,one];simpa using joint z
  · change (if u:‖p.val‖≤1 then _ else _)=_;rw [dif_neg q]
 have cont:Continuous F:=by
  let I:Set ℂ:={z|‖z‖≤1};let O:Set ℂ:={z|1≤‖z‖}
  have cover:I∪O=univ:=by apply eq_univ_of_forall;intro z;exact le_total ‖z‖ 1
  have ci:IsClosed I:=isClosed_le continuous_norm continuous_const
  have co:IsClosed O:=isClosed_le continuous_const continuous_norm
  have a:ContinuousOn F I:=by
    apply continuousOn_iff_continuous_restrict.mpr
    exact (continuous_subtype_val.comp h.continuous).congr (fun z=>(fi z).symm)
  have b:ContinuousOn F O:=by
    apply continuousOn_iff_continuous_restrict.mpr
    exact G.continuous.congr (fun z=>(fo z).symm)
  rw [←continuousOn_univ,←cover];exact a.union_of_isClosed b ci co
 have big(z:ℂ)(outside:1<‖z‖):‖F z‖=‖z‖:=by rw [fo ⟨z,outside.le⟩];exact ng _
 have low(z:ℂ)(inside:‖z‖≤1):‖F z‖≤1:=by rw [fi ⟨z,inside⟩];exact (h _).property
 have bi:Function.Bijective F:=by
  constructor
  · intro x y he
    by_cases xi:‖x‖≤1 <;> by_cases yi:‖y‖≤1
    · rw [fi ⟨x,xi⟩,fi ⟨y,yi⟩] at he
      exact congrArg Subtype.val (h.injective (Subtype.ext he))
    · have a:=low x xi;rw [he,big y (not_le.mp yi)] at a;exact (yi a).elim
    · have a:=low y yi;rw [←he,big x (not_le.mp xi)] at a;exact (xi a).elim
    · rw [fo ⟨x,(not_le.mp xi).le⟩,fo ⟨y,(not_le.mp yi).le⟩] at he
      exact congrArg Subtype.val (inj he)
  · intro z;by_cases zi:‖z‖≤1
    · refine ⟨(h.symm ⟨z,zi⟩).val,?_⟩;rw [fi,h.apply_symm_apply]
    · obtain ⟨p,eq⟩:=onto ⟨z,(not_le.mp zi).le⟩
      exact ⟨p.val,(fo p).trans eq⟩
 have pp:IsProperMap F:=by
  apply isProperMap_iff_tendsto_cocompact.mpr
  refine ⟨cont,Filter.tendsto_cocompact_cocompact_of_norm (fun ε=>?_)⟩
  refine ⟨max 1 ε,?_⟩;intro x hx
  rw [big x ((le_max_left _ _).trans_lt hx)];exact (le_max_right _ _).trans_lt hx
 let E:ℂ≃ₜℂ:=(Equiv.ofBijective F bi).toHomeomorphOfContinuousClosed cont pp.isClosedMap
 exact ⟨E,fi,fun p=>(fo p).trans (formula p)⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A disk chart may rotate, slide or otherwise reparametrize every rim
point. Sufficiently small uniform displacement on the closed disk
extends to a uniformly small plane homeomorphism fixing every point
outside radius two. No Lipschitz bound and no small ambient isotopy
are required as hypotheses. -/
theorem small_closed_round_disk_homeomorphisms_with_freely_moving_rim_have_uniformly_small_compactly_supported_plane_extensions
 (ε:ℝ)(ep:0<ε):∃δ:ℝ,0<δ ∧ ∀(h:RawRoundDisk≃ₜRawRoundDisk)(R:C(Circle,Circle)),
 (∀z:Circle,(h ⟨z,by rw [z.norm_coe]⟩).val=(R z:ℂ)) →
 (∀p:RawRoundDisk,dist (h p).val p.val<δ) →
 ∃E:ℂ≃ₜℂ,(∀p:RawRoundDisk,E p.val=(h p).val) ∧ (∀z,dist (E z) z<ε) ∧ ∀z,2≤‖z‖→E z=z:=by
 obtain ⟨η,ηp,arc⟩:=all_fractional_rim_points_move_little_for_small_continuous_real_displacement_angles (ε/3) (by linarith)
 obtain ⟨d,dp,logg⟩:=sufficiently_close_true_rim_maps_admit_one_small_continuous_displacement_angle η ηp
 refine ⟨min d ε,lt_min dp ep,?_⟩
 intro h R trace near
 have ri:Function.Injective R:=by
   intro z w equal
   have e:=congrArg (fun q:Circle=>(q:ℂ)) equal
   rw [←trace,←trace] at e
   exact Subtype.ext (congrArg (fun p:RawRoundDisk=>p.val) (h.injective (Subtype.ext e)))
 have rc(z:Circle):dist (R z) z<d:=by
   change dist (R z:ℂ) (z:ℂ)<d;rw [←trace]
   exact (near ⟨z,by rw [z.norm_coe]⟩).trans_le (min_le_left _ _)
 obtain ⟨θ,read,short⟩:=logg R rc
 let t:C(ℝ,ℝ):=⟨fun r=>max 0 (min 1 (2-r)),by fun_prop⟩
 have low(r:ℝ):0≤t r:=le_max_left _ _
 have high(r:ℝ):t r≤1:=max_le zero_le_one (min_le_left _ _)
 have t1:t 1=1:=by norm_num [t]
 have t0(r:ℝ)(ge:2≤r):t r=0:=max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ge))
 let T:C(ℝ×Circle,Circle):=⟨fun p=>Circle.exp (t p.1*θ p.2)*p.2,(Circle.exp.continuous.comp ((t.continuous.comp continuous_fst).mul (θ.continuous.comp continuous_snd))).mul continuous_snd⟩
 have matchOne(z:Circle):(h ⟨z,by rw [z.norm_coe]⟩).val=(T (1,z):ℂ):=by
   rw [trace];change (R z:ℂ)=(Circle.exp (t 1*θ z)*z:Circle);rw [t1,one_mul,read]
 have all(r:ℝ)(_h:1≤r):Function.Bijective (fun z=>T (r,z)):=
   fractional_short_rim_motions_are_bijective_at_every_real_time R ri θ read η (fun z=>(short z).le) (t r) (low r) (high r)
 obtain ⟨E,inside,out⟩:=arbitrary_true_closed_disk_correspondence_and_a_matching_circular_exterior_sweep_glue_to_a_single_plane_homeomorphism h T all matchOne
 have fixed(z:ℂ)(gz:2≤‖z‖):E z=z:=by
   let p:RawExteriorRoom:=⟨z,by linarith⟩
   rw [out p];change (‖p.val‖:ℂ)*((Circle.exp (t ‖p.val‖*θ (roomDir p))*roomDir p:Circle):ℂ)=p.val
   rw [t0 _ gz,zero_mul,Circle.exp_zero,one_mul,roomDir_rebuild]
 refine ⟨E,inside,?_,fixed⟩
 intro z;by_cases m:‖z‖≤1
 · rw [inside ⟨z,m⟩];exact (near _).trans_le (min_le_right _ _)
 · by_cases far:2≤‖z‖
   · rw [fixed z far,dist_self];exact ep
   · let p:RawExteriorRoom:=⟨z,(not_le.mp m).le⟩
     have close:=arc θ short (roomDir p) (t ‖z‖) (low _) (high _)
     let v:Circle:=T (‖z‖,roomDir p)
     change dist (v:ℂ) (roomDir p:ℂ)<ε/3 at close
     have e:dist (E z) z=‖z‖*dist (v:ℂ) (roomDir p:ℂ):=by
       calc dist (E z) z=dist ((‖z‖:ℂ)*(v:ℂ)) ((‖z‖:ℂ)*(roomDir p:ℂ)):=congrArg₂ dist (out p) (roomDir_rebuild p).symm
            _=‖z‖*dist (v:ℂ) (roomDir p:ℂ):=by rw [dist_eq_norm,←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),dist_eq_norm]
     rw [e];nlinarith [mul_lt_mul_of_pos_left close (lt_of_lt_of_le zero_lt_one p.property),mul_le_mul_of_nonneg_right (le_of_not_ge far) (show 0≤ε/3 by linarith)]
end
end GenuineControlledDiskTaming
end

end A3ControlledPlanarChild

namespace A3ControlledPlanarChild
section
namespace FoldedConvexVertex.RelativeAmbientFlow
open Set Filter Topology
open OMA.S_mo_395834
open scoped NNReal
noncomputable section
/-- The actual registered flat embedding, not an arbitrary abstract
three-dimensional equivalence. -/
def materialPlaneAndNormal:(Plane×ℝ)≃ₗ[ℝ]Space where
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
end
end FoldedConvexVertex.RelativeAmbientFlow
open Set Topology
namespace SpatialMaterialShears
noncomputable section

/-- Only the displacement is required to agree on coincident projections.
Multiple genuine material layers are allowed even at every screen point.
Compactness gives continuity of the descended quotient displacement; its
extension remains in the same interval on the entire transversal plane. -/
theorem bounded_scalar_motion_factors_through_an_actual_compact_screen
    {Y B:Type*}[TopologicalSpace Y][CompactSpace Y][TopologicalSpace B][T2Space B][NormalSpace B]
    (p:C(Y,B))(f:C(Y,ℝ))(d:ℝ)(dp:0≤d)(small:∀y,|f y|≤d)
    (compatible:∀a b,p a=p b → f a=f b):
    ∃k:C(B,ℝ),(∀y,k (p y)=f y) ∧ ∀b,|k b|≤d:=by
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

end
end SpatialMaterialShears
open Set Topology Filter Metric OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section

def wetXY(q:Space):Plane:=!₂[q 0,q 1]
theorem wetXY_ct:Continuous wetXY:=by change Continuous (fun q:Space=>WithLp.toLp 2 ![q 0,q 1]);fun_prop
end
end ActualFoldingGrid
open Set Metric Topology OMA.S_mo_395834
open scoped Pointwise
namespace ActualFoldingGrid
noncomputable section
theorem one_inverse_continuity_budget_near_any_whole_compact_physical_screen
 (E:Space≃ₜSpace)(K:Set Space)(cp:IsCompact K)(ε:ℝ)(ep:0<ε):
 ∃δ:ℝ,0<δ ∧ ∀x∈K,∀y:Space,dist y x<δ → dist (E.symm y) (E.symm x)<ε:=by
  let Z:=K+closedBall (0:Space) 1
  have cz:IsCompact Z:=cp.add (isCompact_closedBall _ _)
  have uc:=cz.uniformContinuousOn_of_continuous E.symm.continuous.continuousOn
  obtain ⟨d,dp,test⟩:=Metric.uniformContinuousOn_iff.mp uc ε ep
  refine ⟨min 1 d,lt_min zero_lt_one dp,?_⟩
  intro x xk y near
  have xin:x∈Z:=by
    change x∈K+closedBall (0:Space) 1
    exact ⟨x,xk,0,mem_closedBall_self zero_le_one,add_zero _⟩
  have yin:y∈Z:=by
    refine ⟨x,xk,y-x,?_,by abel⟩
    rw [mem_closedBall,dist_zero_right,←dist_eq_norm];exact near.le.trans (min_le_left _ _)
  exact test y yin x xin (near.trans_le (min_le_right _ _))

end
end ActualFoldingGrid

open Set Metric Topology OMA.S_mo_395834
open FoldedConvexVertex.RelativeAmbientFlow
namespace ActualFoldingGrid
noncomputable section
/-- A single honest ambient homeomorphism keeps *every* horizontal coordinate
in space unchanged, sends one compact marked graph exactly down, and sends
the full compact drawing uniformly close to its original horizontal shadow.
Neither small heights, a supplied bound uniform in a sequence, bounded sheet
multiplicity, nor univalent projection anywhere off the marked set is needed. -/
theorem one_global_ambient_homeomorphism_fixes_every_screen_coordinate_flattens_the_whole_marked_graph_and_uniformly_squeezes_every_raw_label_towards_its_original_shadow
 {X Y:Type*}[TopologicalSpace X][CompactSpace X][TopologicalSpace Y][CompactSpace Y]
 (p:C(X,Plane))(h:C(X,ℝ))(i:C(Y,X))
 (single:∀x y:Y,p (i x)=p (i y) → h (i x)=h (i y))(ε:ℝ)(ep:0<ε):
 ∃G:Space≃ₜSpace,(∀u:Plane,∀t:ℝ,∃s:ℝ,G (materialPlaneAndNormal (u,t))=materialPlaneAndNormal (u,s)) ∧
 (∀y:Y,G (materialPlaneAndNormal (p (i y),h (i y)))=flat (p (i y))) ∧
 ∀x:X,dist (G (materialPlaneAndNormal (p x,h x))) (flat (p x))<ε:=by
  classical
  obtain ⟨L,large⟩:=(isCompact_range (continuous_abs.comp h.continuous)).bddAbove
  let d:=max L 0
  have dp:0≤d:=le_max_right _ _
  have small(x:X):|h x|≤d:=(large (mem_range_self x)).trans (le_max_left _ _)
  obtain ⟨g,mark,bound⟩:=SpatialMaterialShears.bounded_scalar_motion_factors_through_an_actual_compact_screen (p.comp i) (h.comp i) d dp (fun y=>small (i y)) single
  let a:=ε/(2*d+1)
  have ap:0<a:=div_pos ep (by linarith)
  have rate:a*(2*d+1)=ε:=div_mul_cancel₀ _ (by linarith)
  let F:(Plane×ℝ)≃ₜ(Plane×ℝ):={
    toFun:=fun z=>(z.1,a*(z.2-g z.1))
    invFun:=fun z=>(z.1,z.2/a+g z.1)
    left_inv:=fun z=>Prod.ext rfl (by change a*(z.2-g z.1)/a+g z.1=z.2;field_simp [ap.ne'] <;> ring)
    right_inv:=fun z=>Prod.ext rfl (by change a*(z.2/a+g z.1-g z.1)=z.2;field_simp [ap.ne'] <;> ring)
    continuous_toFun:=continuous_fst.prodMk (continuous_const.mul (continuous_snd.sub (g.continuous.comp continuous_fst)))
    continuous_invFun:=continuous_fst.prodMk ((continuous_snd.div_const a).add (g.continuous.comp continuous_fst))}
  let E:=materialPlaneAndNormal.toContinuousLinearEquiv.toHomeomorph
  let G:Space≃ₜSpace:=(E.symm.trans F).trans E
  have spec(u:Plane)(z:ℝ):G (materialPlaneAndNormal (u,z))=materialPlaneAndNormal (u,a*(z-g u)):=by
    change E (F (E.symm (E (u,z))))=_
    rw [E.symm_apply_apply];rfl
  have delta(u:Plane)(t:ℝ):dist (materialPlaneAndNormal (u,t)) (flat u)=|t|:=by
    change dist (materialPlaneAndNormal (u,t)) (materialPlaneAndNormal (u,0))=_
    rw [dist_eq_norm,←map_sub]
    have eq:(u,t)-(u,0)=(0,t):=Prod.ext (sub_self _) (sub_zero _)
    have vert:materialPlaneAndNormal (0,t)=EuclideanSpace.single (2:Fin 3) t:=by
      ext j;fin_cases j <;>simp [materialPlaneAndNormal,PiLp.single_apply]
    rw [eq,vert,PiLp.norm_single];rfl
  refine ⟨G,fun u t=>⟨_,spec u t⟩,?_,?_⟩
  · intro y
    have eq:g (p (i y))=h (i y):=mark y
    rw [spec,eq,sub_self,mul_zero];rfl
  · intro x
    rw [spec,delta,abs_mul,abs_of_pos ap]
    have b:|h x-g (p x)|≤2*d:=by
      calc |h x-g (p x)| ≤ |h x|+|g (p x)|:=abs_sub _ _
           _ ≤ 2*d:=by linarith [small x,bound (p x)]
    exact (mul_lt_mul_of_pos_left (show |h x-g (p x)|<2*d+1 by linarith) ap).trans_eq rate
end
end ActualFoldingGrid

open Set Metric Topology OMA.S_mo_395834
open FoldedConvexVertex.RelativeAmbientFlow
namespace ActualFoldingGrid
noncomputable section
/-- The orthogonal horizontal observation is nonexpanding, including at the
aperture boundary and for arbitrarily large positive or negative normal height. -/
theorem discarding_true_signed_height_never_increases_physical_distance(x y:Space):
 dist (flat (wetXY x)) (flat (wetXY y))≤dist x y:=by
  simp only [dist_eq_norm]
  have a:=EuclideanSpace.real_norm_sq_eq (flat (wetXY x)-flat (wetXY y))
  have b:=EuclideanSpace.real_norm_sq_eq (x-y)
  rw [Fin.sum_univ_three] at a b
  change ‖flat (wetXY x)-flat (wetXY y)‖^2=(x 0-y 0)^2+(x 1-y 1)^2+(0-0:ℝ)^2 at a
  change ‖x-y‖^2=(x 0-y 0)^2+(x 1-y 1)^2+(x 2-y 2)^2 at b
  nlinarith only [a,b,sq_nonneg (x 2-y 2),norm_nonneg (x-y),norm_nonneg (flat (wetXY x)-flat (wetXY y))]

/-- Every actual labeled ambient approximation problem over compact material,
once the physical wet target is globally developed to the plane, is equivalent
to approximating *only its two screen readings*, with no requested height data
even at the pin. The mark may have any compact shape and index topology. -/
theorem approximate_relative_ambient_openings_for_an_entire_marked_material_space_are_equivalent_to_two_screen_readings_with_no_control_over_physical_heights
 {X Y:Type*}[TopologicalSpace X][CompactSpace X][TopologicalSpace Y][CompactSpace Y]
 (raw:C(X,Space))(f:C(X,Space))(E:Space≃ₜSpace)(g:C(X,Plane))(ef:∀x,E (f x)=flat (g x))
 (i:C(Y,X))(one:Function.Injective (fun y:Y=>g (i y))):
 (∀ε:ℝ,0<ε → ∃H:Space≃ₜSpace,(∀y:Y,H (raw (i y))=f (i y)) ∧ ∀x:X,dist (H (raw x)) (f x)<ε) ↔
 (∀δ:ℝ,0<δ → ∃J:Space≃ₜSpace,(∀y:Y,wetXY (J (raw (i y)))=g (i y)) ∧
   ∀x:X,dist (flat (wetXY (J (raw x)))) (flat (g x))<δ):=by
  classical
  have flatXY(u:Plane):wetXY (flat u)=u:=by ext j;fin_cases j <;>rfl
  constructor
  · intro approx δ dp
    obtain ⟨ε,ep,budget⟩:=one_inverse_continuity_budget_near_any_whole_compact_physical_screen E.symm (range f) (isCompact_range f.continuous) δ dp
    obtain ⟨H,fix,near⟩:=approx ε ep
    refine ⟨H.trans E,?_,?_⟩
    · intro y;change wetXY (E (H (raw (i y))))=g (i y);rw [fix,ef,flatXY]
    · intro x
      have ex:dist (E (H (raw x))) (E (f x))<δ:=budget _ (mem_range_self x) _ (near x)
      have er:=discarding_true_signed_height_never_increases_physical_distance (E (H (raw x))) (E (f x))
      rw [ef,flatXY] at er
      rw [ef] at ex
      exact er.trans_lt ex
  · intro screens ε ep
    let T:C(X,Space):=⟨fun x=>E (f x),E.continuous.comp f.continuous⟩
    obtain ⟨δ,dp,budget⟩:=one_inverse_continuity_budget_near_any_whole_compact_physical_screen E (range T) (isCompact_range T.continuous) ε ep
    obtain ⟨J,mark,test⟩:=screens (δ/2) (half_pos dp)
    let p:C(X,Plane):=⟨fun x=>wetXY (J (raw x)),wetXY_ct.comp (J.continuous.comp raw.continuous)⟩
    let h:C(X,ℝ):=⟨fun x=>J (raw x) 2,by fun_prop⟩
    have single(x y:Y)(eq:p (i x)=p (i y)):h (i x)=h (i y):=by
      have same:g (i x)=g (i y):=(mark x).symm.trans (eq.trans (mark y))
      rw [one same]
    obtain ⟨F,_,fix,near⟩:=one_global_ambient_homeomorphism_fixes_every_screen_coordinate_flattens_the_whole_marked_graph_and_uniformly_squeezes_every_raw_label_towards_its_original_shadow p h i single (δ/2) (half_pos dp)
    have coords(x:X):materialPlaneAndNormal (p x,h x)=J (raw x):=by ext j;fin_cases j <;>rfl
    refine ⟨(J.trans F).trans E.symm,?_,?_⟩
    · intro y
      change E.symm (F (J (raw (i y))))=f (i y)
      have fe:=fix y;rw [coords] at fe
      change F (J (raw (i y)))=flat (wetXY (J (raw (i y)))) at fe
      rw [fe,mark,←ef,E.symm_apply_apply]
    · intro x
      have n:=near x;rw [coords] at n
      have sx:dist (flat (p x)) (flat (g x))<δ/2:=test x
      have d:dist (F (J (raw x))) (E (f x))<δ:=by
        rw [ef];exact (dist_triangle _ (flat (p x)) _).trans_lt (by linarith only [n,sx])
      have occ:E (f x)∈range T:=⟨x,rfl⟩
      have out:=budget (E (f x)) occ (F (J (raw x))) d
      change dist (E.symm (F (J (raw x)))) (E.symm (E (f x)))<ε at out
      rwa [E.symm_apply_apply] at out
end
end ActualFoldingGrid

open Set Metric Topology OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- Exact reformulation of the entire still-open marked local conclusion. No
normal accuracy, normal normalization at the marked disk, depth order, or
normal regularity is being assumed in the right-hand proposition. The
remaining two-coordinate realization is a genuine, unproved hypothesis. -/
theorem two_authentic_labeled_screen_coordinates_and_one_exact_horizontal_anchor_suffice_for_the_entire_registered_local_chart
 (P:Blank)(V:Vessel)(f:C(P.region,Space))(pat:HasCreasePattern P f)(cover:range f=V.shell)
 (c:P.region)(A:Plane→ᵃⁱ[ℝ]Space)(r:ℝ)(rp:0<r)(inside:ball c.val r⊆interior P.region)
 (rigid:∀p:P.region,dist p.val c.val<r → f p=A p.val)
 (E:Space≃ₜSpace)(g:C(P.region,Plane))(ef:∀p,E (f p)=flat (g p)):

 (∀δ:ℝ,0<δ → ∃J:Space≃ₜSpace,
    (∀p:P.region,p.val∈closedBall c.val (3*r/4) → wetXY (J (flat p.val))=g p) ∧
    ∀p:P.region,dist (flat (wetXY (J (flat p.val)))) (flat (g p))<δ) →
 (∀K:Set Plane,IsCompact K → K⊆interior P.region → Nonempty (↥K≃ₜP.region) → closedBall c.val (3*r/4)⊆K →
     ∀ε:ℝ,0<ε → ∃O:OpenPartialHomeomorph Space Space,
      (∀p:P.region,p.val∈K → flat p.val∈O.source ∧ dist (O (flat p.val)) (f p)<ε) ∧
      ∀u∈K,u∈ball c.val (3*r/4) → O (flat u)=A u):=by
  classical
  letI:CompactSpace P.region:=P.disk.some.symm.compactSpace
  let M:=closedBall c.val (3*r/4)
  have mc:IsCompact M:=isCompact_closedBall _ _
  letI:CompactSpace M:=isCompact_iff_compactSpace.mp mc
  have within:M⊆ball c.val r:=closedBall_subset_ball (by linarith)
  let i:C(↥M,P.region):=⟨fun y=>⟨y.val,interior_subset (inside (within y.property))⟩,continuous_subtype_val.subtype_mk _⟩
  let raw:C(P.region,Space):=⟨fun p=>flat p.val,by change Continuous (fun p:P.region=>WithLp.toLp 2 ![p.val 0,p.val 1,0]);fun_prop⟩
  have ri(y:↥M):f (i y)=A y.val:=rigid (i y) (within y.property)
  have one:Function.Injective (fun y:↥M=>g (i y)):=by
    intro x y gxy
    have eq:E (f (i x))=E (f (i y)):= (ef (i x)).trans ((congrArg flat gxy).trans (ef (i y)).symm)
    have auth:=E.injective eq
    rw [ri,ri] at auth
    exact Subtype.ext (A.injective auth)
  have equival:=approximate_relative_ambient_openings_for_an_entire_marked_material_space_are_equivalent_to_two_screen_readings_with_no_control_over_physical_heights raw f E g ef i one
  intro screens K _ _ _ _ ε ep
  have hh:=equival.mpr (fun δ dp=>by
    obtain ⟨J,mark,test⟩:=screens δ dp
    exact ⟨J,fun y=>mark (i y) y.property,test⟩) ε ep
  obtain ⟨H,fix,near⟩:=hh
  refine ⟨H.toOpenPartialHomeomorph,fun p _=>⟨mem_univ _,near p⟩,?_⟩
  intro u _ um
  let y:↥M:=⟨u,ball_subset_closedBall um⟩
  exact (fix y).trans (ri y)
end
end ActualFoldingGrid
end

section
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
open scoped Topology
noncomputable section
theorem compact_two_bank_cut_or_genuine_connected_component
    {X:Type*}[TopologicalSpace X][T2Space X][CompactSpace X]
    (W E:Set X)(cw:IsCompact W)(ce:IsClosed E)
    (miss:∀x∈W,Disjoint (connectedComponent x) E):
    ∃A:Set X,IsClopen A ∧ W⊆A ∧ Disjoint A E:=by
  classical
  have one(x:W):∃A:Set X,IsClopen A ∧ x.val∈A ∧ A⊆Eᶜ:=by
    let N:={s:Set X // IsClopen s ∧ x.val∈s}
    letI : Nonempty N:=⟨⟨univ,isClopen_univ,mem_univ _⟩⟩
    let V:=fun s:N=>s.val
    have directed:Directed (· ⊇ ·) V:=by
      intro i j
      refine ⟨⟨i.val∩j.val,i.property.1.inter j.property.1,i.property.2,j.property.2⟩,inter_subset_left,inter_subset_right⟩
    have inside(y:X)(hy:y∈⋂i,V i):Eᶜ∈𝓝 y:=by
      have c:y∈connectedComponent x.val:=by rw [connectedComponent_eq_iInter_isClopen];exact hy
      exact ce.isOpen_compl.mem_nhds (Set.disjoint_left.mp (miss x.val x.property) c)
    obtain ⟨t,off⟩:=exists_subset_nhds_of_compactSpace directed (fun i=>i.property.1.isClosed) inside
    exact ⟨t.val,t.property.1,t.property.2,off⟩
  choose D dc own away using one
  have cover:W⊆⋃x:W,D x:=by intro x m;exact mem_iUnion.mpr ⟨⟨x,m⟩,own ⟨x,m⟩⟩
  obtain ⟨F,coverF⟩:=cw.elim_finite_subcover D (fun x=>(dc x).isOpen) cover
  refine ⟨⋃i∈F,D i,isClopen_biUnion_finset (fun i _=>dc i),coverF,?_⟩
  apply Set.disjoint_left.mpr
  intro x mem;obtain ⟨i,hi⟩:=mem_iUnion.mp mem
  obtain ⟨_,m⟩:=mem_iUnion.mp hi;exact away i m
end
end ActualFoldingGrid
end
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
def realStockTurn(s:ℝ):Plane:=Complex.orthonormalBasisOneI.repr (circleMap 0 1 (2*Real.pi*s-Real.pi))
theorem realStockTurn_full_coordinate :
    Continuous realStockTurn ∧ Function.Periodic realStockTurn 1 ∧
    (∀s,‖ realStockTurn s‖=1) ∧ (∀u:Plane,‖u‖=1  →  ∃s∈Icc (0:ℝ) 1,realStockTurn s=u) ∧
    ∀s t:ℝ,|s-t|<1 → realStockTurn s= realStockTurn t → s=t:=by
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
end
end ActualFoldingGrid
end
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
theorem genuine_stock_half_turn_reverses_the_raw_direction (s:ℝ):
    realStockTurn (s+1/2)= -realStockTurn s:=by
  let e:=Complex.orthonormalBasisOneI.repr
  let a:=2*Real.pi*s-Real.pi
  have ang:2*Real.pi*(s+1/2)-Real.pi=a+Real.pi:=by dsimp [a];ring
  have half:circleMap (0:ℂ) 1 (a+Real.pi)= -circleMap 0 1 a:=by
    simp [circleMap,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.exp_pi_mul_I]
  change e (circleMap 0 1 (2*Real.pi*(s+1/2)-Real.pi))= -e (circleMap 0 1 a)
  rw [ang,half];exact e.map_neg _
theorem one_positive_material_turn_conflicts_with_any_closed_real_angle
    (θ α:C(Time,ℝ)){i j:ℕ}(ij:i<j)(start:θ 0=(i:ℝ))(last:θ 1=(j:ℝ))(period:α 0=α 1):
    ∃t:Time,∀rho:ℝ,0≤rho → 1≤dist (rho • realStockTurn (α t)) (realStockTurn (θ t)):=by
  let d:=fun t:Time=>θ t-α t
  have dc:Continuous d:=θ.continuous.sub α.continuous
  let k:ℤ:=⌈d 0-1/2⌉
  have low:d 0≤k+1/2:=by have b:=Int.le_ceil (d 0-1/2);change d 0≤(k:ℝ)+1/2;dsimp [k];linarith
  have adv:(i:ℝ)+1≤j:=by exact_mod_cast (Nat.succ_le_of_lt ij)
  have high:(k:ℝ)+1/2≤d 1:=by
    have e:=Int.ceil_lt_add_one (d 0-1/2)
    change (k:ℝ)+1/2≤θ 1-α 1
    change (⌈θ 0-α 0-1/2⌉:ℝ)<(θ 0-α 0-1/2)+1 at e
    dsimp [k,d];rw [start,last,←period];rw [start] at e;linarith
  obtain ⟨t,_,angle⟩:=isPreconnected_univ.intermediate_value (mem_univ (0:Time)) (mem_univ (1:Time)) dc.continuousOn ⟨low,high⟩
  have expr:θ t=(α t+1/2)+(k:ℝ):=by change θ t-α t=(k:ℝ)+1/2 at angle;linarith
  have per:realStockTurn ((α t+1/2)+(k:ℝ))=realStockTurn (α t+1/2):=by
    simpa using (realStockTurn_full_coordinate.2.1.int_mul k) (α t+1/2)
  have ant:realStockTurn (θ t)= -realStockTurn (α t):=by rw [expr,per,genuine_stock_half_turn_reverses_the_raw_direction]
  refine ⟨t,?_⟩;intro rho hp;rw [ant,dist_eq_norm,sub_neg_eq_add]
  have add:rho • realStockTurn (α t)+realStockTurn (α t)=(rho+1) • realStockTurn (α t):=by rw [add_smul,one_smul]
  rw [add,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤rho+1),realStockTurn_full_coordinate.2.2.1,mul_one];linarith
end
end ActualFoldingGrid
end
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
theorem a_nonzero_material_vector_homotopy_transports_its_logarithm
    {X:Type*}[TopologicalSpace X](H:C(Time×X,ℂ))(nz:∀z,H z≠0)
    (A:C(X,ℂ))(first:∀x,Complex.exp (A x)=H (0,x)):
    ∃B:C(X,ℂ),∀x,Complex.exp (B x)=H (1,x):=by
  let G:C(Time×X,{z:ℂ // z≠0}):=⟨fun u=>⟨H u,nz u⟩,H.continuous.subtype_mk _⟩
  let cov:=Complex.isCoveringMap_exp
  have base(x:X):G (0,x)=(⟨Complex.exp (A x),Complex.exp_ne_zero _⟩:{z:ℂ // z≠0}):=Subtype.ext (first x).symm
  let L:=cov.liftHomotopy G A base
  let B:=fun x:X=>L (1,x)
  have bc:Continuous B:=L.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨⟨B,bc⟩,?_⟩;intro x
  have eq:=congrFun (cov.liftHomotopy_lifts G A base) (1,x)
  exact congrArg Subtype.val eq
theorem an_actual_material_vector_logarithm_retains_the_original_real_angle
    {X:Type*}[TopologicalSpace X](F:C(X,Plane))(L:C(X,ℂ))
    (lift:∀x,Complex.exp (L x)=Complex.orthonormalBasisOneI.repr.symm (F x)):
    ∃A:C(X,ℝ),∀x,F x=‖F x‖ • realStockTurn (A x):=by
  let e:=Complex.orthonormalBasisOneI.repr
  let A:=fun x:X=>(L x).im/(2*Real.pi)+1/2
  have ac:Continuous A:=((Complex.continuous_im.comp L.continuous).div_const _).add continuous_const
  refine ⟨⟨A,ac⟩,?_⟩;intro x
  let z:=L x
  have ang:2*Real.pi*A x-Real.pi=z.im:=by dsimp [A,z];field_simp;ring
  have polar:Complex.exp z=(Real.exp z.re) • circleMap 0 1 z.im:=by
    apply Complex.ext
    · simp [Complex.exp_re,circleMap,Complex.real_smul]
    · simp [Complex.exp_im,circleMap,Complex.real_smul,Complex.exp_ofReal_re]
  have raw:F x=Real.exp z.re • realStockTurn (A x):=by
    change F x=Real.exp z.re • e (circleMap 0 1 (2*Real.pi*A x-Real.pi))
    rw [ang,←e.map_smul];change F x=e ((Real.exp z.re) • circleMap 0 1 z.im)
    rw [←polar,lift x];exact (e.apply_symm_apply _).symm
  have norm:=congrArg norm raw
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),realStockTurn_full_coordinate.2.2.1,mul_one] at norm
  change F x=‖F x‖ • realStockTurn (A x);rw [norm];exact raw
end
end ActualFoldingGrid
end
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
theorem a_missing_global_log_is_witnessed_by_endpoint_disagreement_on_two_actual_paths
    {X:Type*}[TopologicalSpace X][PathConnectedSpace X][LocallyPathConnectedSpace X]
    (F:C(X,ℂ))(nz:∀x,F x≠0)(base:X)
    (bad:¬∃B:C(X,ℂ),∀x,Complex.exp (B x)=F x):
    ∃γ δ:C(Time,X),γ 0=base ∧ δ 0=base ∧ γ 1=δ 1 ∧
      ∃u v:C(Time,ℂ),u 0=Complex.log (F base) ∧ v 0=Complex.log (F base) ∧
          (∀t,Complex.exp (u t)=F (γ t)) ∧ (∀t,Complex.exp (v t)=F (δ t)) ∧ u 1≠v 1:=by
  let G:C(X,{z:ℂ // z≠0}):=⟨fun x=>⟨F x,nz x⟩,F.continuous.subtype_mk _⟩
  let pr:=fun z:ℂ=>(⟨Complex.exp z,Complex.exp_ne_zero z⟩:{z:ℂ // z≠0})
  let cov:=Complex.isCoveringMap_exp
  let e:=Complex.log (F base)
  have he:pr e=G base:=Subtype.ext (Complex.exp_log (nz base))
  by_contra! no
  have every(γ:C(Time,X))(start:γ 0=base):∃u:C(Time,ℂ),u 0=e ∧ pr ∘ u=G.comp γ:=by
    obtain ⟨u,eu,first⟩:=cov.exists_path_lifts (G.comp γ) e ((congrArg G start).trans he.symm)
    exact ⟨u,first,eu⟩
  have agree(γ δ:C(Time,X))(u v:C(Time,ℂ))(g0:γ 0=base)(d0:δ 0=base)
      (u0:u 0=e)(v0:v 0=e)(uE:pr ∘ u=G.comp γ)(vE:pr ∘ v=G.comp δ)(last:γ 1=δ 1):u 1=v 1:=by
    have ux(t:Time):Complex.exp (u t)=F (γ t):=congrArg Subtype.val (congrFun uE t)
    have vx(t:Time):Complex.exp (v t)=F (δ t):=congrArg Subtype.val (congrFun vE t)
    exact no γ δ g0 d0 last u v u0 v0 ux vx
  obtain ⟨B,⟨_,lift⟩,_⟩:=cov.isLocalHomeomorph.existsUnique_continuousMap_lifts G base e he every agree
  exact bad ⟨B,fun x=>congrArg Subtype.val (congrFun lift x)⟩
end
end ActualFoldingGrid
end
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
theorem one_true_closed_neighborhood_route_has_a_nonzero_integer_material_turn
    {X:Type*}[TopologicalSpace X][PathConnectedSpace X][LocallyPathConnectedSpace X]
    (F:C(X,ℂ))(nz:∀x,F x≠0)(base:X)(bad:¬∃B:C(X,ℂ),∀x,Complex.exp (B x)=F x):
    ∃Q:Path base base,∃L:C(Time,ℂ),(∀t,Complex.exp (L t)=F (Q t)) ∧
        ∃n:ℤ,n≠0 ∧ L 1=L 0+n*(2*Real.pi*Complex.I):=by
  obtain ⟨γ,δ,g0,d0,last,u,v,u0,v0,ue,ve,ne⟩:=
    a_missing_global_log_is_witnessed_by_endpoint_disagreement_on_two_actual_paths F nz base bad
  let e:=Complex.log (F base)
  let d:=u 1-v 1
  have shift:Complex.exp d=1:=by rw [show d=u 1-v 1 from rfl,Complex.exp_sub,ue,ve,last,div_self (nz _)]
  obtain ⟨n,num⟩:=Complex.exp_eq_one_iff.mp shift
  have nn:n≠0:=by intro zero;rw [zero,Int.cast_zero,zero_mul] at num;exact ne (sub_eq_zero.mp num)
  let g:Path base (γ 1):=⟨γ,g0,rfl⟩
  let h:Path base (γ 1):=⟨δ,d0,last.symm⟩
  let U:Path e (u 1):=⟨u,u0,rfl⟩
  let V:Path (u 1) (e+d):=⟨⟨fun t=>v (unitInterval.symm t)+d,(v.continuous.comp unitInterval.continuous_symm).add continuous_const⟩,
    by change v (unitInterval.symm 0)+d=u 1;rw [unitInterval.symm_zero];dsimp [d];abel,
    by change v (unitInterval.symm 1)+d=e+d;rw [unitInterval.symm_one,v0]⟩
  let Q:=g.trans h.symm
  let L:=U.trans V
  refine ⟨Q,L.toContinuousMap,?_,n,nn,?_⟩
  · intro t;change Complex.exp ((U.trans V) t)=F ((g.trans h.symm) t)
    simp only [Path.trans_apply];split_ifs
    · exact ue _
    · change Complex.exp (v (unitInterval.symm _)+d)=F (δ (unitInterval.symm _))
      rw [Complex.exp_add,shift,mul_one,ve]
  · change L 1=L 0+(n:ℂ)*(2*Real.pi*Complex.I)
    rw [L.target,L.source,num]
end
end ActualFoldingGrid
end
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
theorem local_log_differences_are_constant_along_one_real_subarc
    {X:Type*}[TopologicalSpace X][PreconnectedSpace X](A B:C(X,ℂ))
    (eq:∀t,Complex.exp (A t)=Complex.exp (B t))(x y:X):A x-B x=A y-B y:=by
  let L:=fun z:X=>A z-B z
  have lc:Continuous L:=A.continuous.sub B.continuous
  have one(z:X):Complex.exp (L z)=1:=by rw [show L z=A z-B z from rfl,Complex.exp_sub,eq z,div_self (Complex.exp_ne_zero _)]
  exact Complex.isCoveringMap_exp.const_of_comp lc (fun s t=>Subtype.ext ((one s).trans (one t).symm)) x y
end
end ActualFoldingGrid
end
end

section
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
theorem round_material_disk_rim_and_outside_are_connected :
    IsPreconnected (closedBall (0:Plane) 1) ∧ IsConnected (sphere (0:Plane) 1)
      ∧ IsPreconnected (closedBall (0:Plane) 1)ᶜ:=by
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
      rw [eq];simp [u,smul_smul,nz]
  refine ⟨isPreconnected_closedBall,cr ▸ isConnected_range cc,?_⟩
  letI : PreconnectedSpace (Ioi (1:ℝ)):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  rw [←gr];exact isPreconnected_range gc
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
end
end ActualFoldingGrid
end
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
open scoped Pointwise Topology
noncomputable section
def stockEarGauge (K:Set Plane)(c x:Plane):ℝ:=gauge ((-c) +ᵥ K) (x-c)
theorem true_centered_stock_convex_ear_gauge (K:Set Plane)(kc:Convex ℝ K)(kb:Bornology.IsBounded K)
    (c:Plane)(ci:c∈interior K):
    Continuous (stockEarGauge K c) ∧ (∀x,0≤ stockEarGauge K c x) ∧
     (∀x,0< stockEarGauge K c x ↔ x≠c) ∧ (∀x,stockEarGauge K c x<1 ↔ x∈interior K) ∧
     (∀x,stockEarGauge K c x=1 ↔ x∈frontier K) ∧
     ∀x (t:ℝ),0≤t → stockEarGauge K c (c+t • (x-c))=t*stockEarGauge K c x:=by
  let D:=(-c) +ᵥ K
  have hc:Convex ℝ D:=kc.vadd _
  have near:D∈𝓝 (0:Plane):=by
    rw [←mem_interior_iff_mem_nhds];dsimp [D];rw [interior_vadd];simpa [mem_vadd_set_iff_neg_vadd_mem,vadd_eq_add] using ci
  have bd:Bornology.IsVonNBounded ℝ D:=by
    dsimp [D];simpa using (NormedSpace.isVonNBounded_of_isBounded ℝ kb)
  refine ⟨(continuous_gauge hc near).comp (continuous_id.sub continuous_const),fun x=>gauge_nonneg _,?_,?_,?_,?_⟩
  · intro x;change 0<gauge D (x-c) ↔ _;rw [gauge_pos (absorbent_nhds_zero near) bd,sub_ne_zero]
  · intro x;change gauge D (x-c)<1 ↔ _;rw [gauge_lt_one_iff_mem_interior hc near];dsimp [D];rw [interior_vadd,mem_vadd_set_iff_neg_vadd_mem]
    simp [vadd_eq_add,add_comm]
  · intro x;change gauge D (x-c)=1 ↔ _;rw [gauge_eq_one_iff_mem_frontier hc near];have df:D=(Homeomorph.addLeft (-c)) '' K:=rfl
    rw [df,←Homeomorph.image_frontier];change x-c∈(-c)+ᵥ frontier K ↔ _;rw [mem_vadd_set_iff_neg_vadd_mem]
    simp [vadd_eq_add,add_comm]
  · intro x t ht;change gauge D ((c+t • (x-c))-c)=t*gauge D (x-c)
    rw [add_sub_cancel_left,gauge_smul_of_nonneg ht,smul_eq_mul]
end
end ActualFoldingGrid
end
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
abbrev stockPlaneUnitDisk:=↥(closedBall (0:Plane) 1)
end
end ActualFoldingGrid
end
section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
theorem an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier
    (K:Set Plane)(H:↥(closedBall (0:Plane) 1) ≃ₜ K)
    (rim:∀x,(H x).val∈frontier K ↔ x.val∈sphere (0:Plane) 1):
    IsCompact K ∧ IsPreconnected K ∧ IsConnected (frontier K):=by
  obtain ⟨cb,sb,_⟩:=round_material_disk_rim_and_outside_are_connected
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
open Set Metric Topology
namespace GenuineLocalSolidExtension
noncomputable section
end
end GenuineLocalSolidExtension
open Set Metric Topology OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
theorem one_continuous_radial_correspondence_moves_the_entire_punctured_material_cell_between_its_true_frontier_and_its_original_labels
    (K:Set Plane)(cv:Convex ℝ K)(kc:IsCompact K)(c:Plane)(ci:c∈interior K) :
    ∃Q:C(↥(K \ {c}),↥(frontier K)),∃H:C(Time×↥(K \ {c}),↥(K \ {c})),
      (∀x,(H (0,x)).val=(Q x).val) ∧ (∀x,(H (1,x)).val=x.val):=by
  let Z:=↥(K \ {c})
  obtain ⟨cg,_,pos,_,bd,hom⟩:=true_centered_stock_convex_ear_gauge K cv kc.isBounded c ci
  let k(x:Z):ℝ:=stockEarGauge K c x.val
  have kp(x:Z):0<k x:=(pos _).mpr x.property.2
  have ck:Continuous k:=cg.comp continuous_subtype_val
  let u(x:Z):Plane:=c+(k x)⁻¹ • (x.val-c)
  have uc:Continuous u:=continuous_const.add ((ck.inv₀ (fun x=>(kp x).ne')).smul (continuous_subtype_val.sub continuous_const))
  have uq(x:Z):u x∈frontier K:=(bd _).mp (by
    dsimp only [u];rw [hom _ _ (inv_pos.mpr (kp x)).le];exact inv_mul_cancel₀ (kp x).ne')
  let Q:C(Z,↥(frontier K)):=⟨fun x=>⟨u x,uq x⟩,uc.subtype_mk _⟩
  let coeff(t:Time)(x:Z):ℝ:=(1-t.val)*(k x)⁻¹+t.val
  have cp(t:Time)(x:Z):0<coeff t x:=by
    rcases eq_or_lt_of_le t.property.2 with z|lt
    · simp [coeff,z]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr lt) (inv_pos.mpr (kp x))) t.property.1
  let h(t:Time)(x:Z):Plane:=(1-t.val) • u x + t.val • x.val
  have hx(t:Time)(x:Z):h t x∈K \ {c}:=by
    refine ⟨cv (kc.isClosed.closure_eq.le (uq x).1) x.property.1 (sub_nonneg.mpr t.property.2) t.property.1 (by ring),?_⟩
    intro eq
    have e:h t x=c:=eq
    have ar:h t x - c=coeff t x • (x.val-c):=by dsimp only [h,coeff,u];module
    rw [e,sub_self] at ar
    rcases smul_eq_zero.mp ar.symm with v|v
    · exact (cp t x).ne' v
    · exact x.property.2 (sub_eq_zero.mp v)
  have hc:Continuous (fun z:Time×Z=>h z.1 z.2):=by
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (uc.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul ((continuous_subtype_val (p:=fun x:Plane=>x∈K \ {c})).comp continuous_snd))
  let H:C(Time×Z,Z):=⟨fun z=>⟨h z.1 z.2,hx z.1 z.2⟩,hc.subtype_mk _⟩
  exact ⟨Q,H,fun x=>by change (1-(0:ℝ)) • u x + (0:ℝ) • x.val=u x;simp,
       fun x=>by change (1-(1:ℝ)) • u x + (1:ℝ) • x.val=x.val;simp⟩
end
end ActualFoldingGrid
open Set Metric Topology OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
theorem an_actual_ambient_interior_point_of_any_stock_region_has_no_logarithm_on_the_region_punctured_there
    {K:Set Plane}{y:Plane}(yi:y∈interior K)
    (L:C(↥(K \ {y}),ℂ))
    (lg:∀x:↥(K \ {y}),Complex.exp (L x)=Complex.orthonormalBasisOneI.repr.symm (x.val-y)):
    False:=by
  obtain ⟨r,rp,room⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp yi)
  let d:=r/2
  have dp:0<d:=half_pos rp
  let z(t:Time):Plane:=y+d • realStockTurn t.val
  have rad(t:Time):dist (z t) y=d:=by
    simp [z,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos dp,realStockTurn_full_coordinate.2.2.1]
  have ix(t:Time):z t∈K \ {y}:=by
    constructor
    · apply room;rw [mem_ball,rad];dsimp [d];linarith
    · intro eq;have zz:z t=y:=eq;have h:=rad t;rw [zz,dist_self] at h;linarith
  have cz:Continuous z := (continuous_const (y:=y)).add ((continuous_const (y:=d)).smul (realStockTurn_full_coordinate.1.comp continuous_subtype_val))
  let w:C(Time,↥(K \ {y})):=⟨fun t=>⟨z t,ix t⟩,cz.subtype_mk _⟩
  have closed:w 0=w 1:=by
    apply Subtype.ext;change y+d • realStockTurn 0=y+d • realStockTurn 1
    have e:realStockTurn 1=realStockTurn 0:=by simpa using realStockTurn_full_coordinate.2.1 (0:ℝ)
    rw [e]
  let F:C(↥(K \ {y}),Plane):=⟨fun x=>x.val-y,continuous_subtype_val.sub continuous_const⟩
  obtain ⟨A,angle⟩:=an_actual_material_vector_logarithm_retains_the_original_real_angle F L lg
  let S:C(Time,ℝ):=⟨fun t=>t.val,continuous_subtype_val⟩
  let T:=A.comp w
  obtain ⟨t,conflict⟩:=one_positive_material_turn_conflicts_with_any_closed_real_angle S T
      (i:=0) (j:=1) (by decide) (by change (0:ℝ)=(0:ℕ);norm_num) (by change (1:ℝ)=(1:ℕ);norm_num) (congrArg A closed)
  have read:=angle (w t)
  change z t-y=‖z t-y‖ • realStockTurn (T t) at read
  have rr:‖z t-y‖=d:=by simpa only [dist_eq_norm] using rad t
  rw [rr] at read
  change y+d • realStockTurn t.val-y=_ at read
  rw [add_sub_cancel_left] at read
  have eq:realStockTurn t.val=realStockTurn (T t):=by
    have q:=congrArg (fun u:Plane=>d⁻¹ • u) read
    simpa [smul_smul,dp.ne'] using q
  have no:=conflict 1 (by norm_num)
  change 1≤dist ((1:ℝ) • realStockTurn (T t)) (realStockTurn t.val) at no
  rw [one_smul,←eq,dist_self] at no;norm_num at no
end
end ActualFoldingGrid
open Set Metric Topology OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
end
end ActualFoldingGrid
open Set Metric Topology OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
end
end ActualFoldingGrid
open Set Metric Topology OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
end
end ActualFoldingGrid
end
end

end A3ControlledPlanarChild

namespace A3ControlledPlanarChild
section
open OMA.S_mo_395834 Set Metric Topology 
namespace ActualFoldingGrid
noncomputable section
abbrev stockPlaneUnitRim:=↥(sphere (0:Plane) 1)
def stockRimToModelDisk:C(stockPlaneUnitRim,stockPlaneUnitDisk):=
  ⟨fun x=>⟨x.val,sphere_subset_closedBall x.property⟩,continuous_subtype_val.subtype_mk _⟩
end
end ActualFoldingGrid
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section

def stockMarkAntipode:C(stockPlaneUnitRim,stockPlaneUnitRim):=
  ⟨fun z=>⟨-z.val,by simpa only [mem_sphere,dist_zero_right,norm_neg] using z.property⟩,
    by apply Continuous.subtype_mk;exact continuous_subtype_val.neg⟩
theorem stockMarkAntipode_twice(z:stockPlaneUnitRim):stockMarkAntipode (stockMarkAntipode z)=z:=by
  apply Subtype.ext;exact neg_neg z.val

/-- An odd nonvanishing reading of the whole planar material circle cannot
have a continuous logarithm. The proof uses the intermediate value theorem
only, applied to the imaginary part of two opposite putative logarithms. -/
theorem an_odd_nowhere_vanishing_true_material_circle_reading_has_no_continuous_logarithm
    (F:stockPlaneUnitRim→ℂ)(non:∀z,F z≠0)(odd:∀z,F (stockMarkAntipode z) = -F z):
    ¬∃L:C(stockPlaneUnitRim,ℂ),∀z,Complex.exp (L z)=F z:=by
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

def genuineNegativeRadialDiskRay:C(Time×stockPlaneUnitRim,stockPlaneUnitDisk):=
  ⟨fun u=>⟨-(u.1.val • u.2.val),by
    apply mem_closedBall.mpr;rw [dist_zero_right,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg u.1.property.1]
    have hz:‖u.2.val‖=1:=by simpa only [dist_zero_right] using mem_sphere.mp u.2.property
    rw [hz,mul_one];exact u.1.property.2⟩,
    by apply Continuous.subtype_mk;exact ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).neg⟩

/-- An arbitrarily curved continuous injection of a genuine filled planar
material disk strictly separates the marked rim from each point on its entire
opposite radius. The separation is simultaneous and uniform. -/
theorem an_actual_injective_planar_stock_disk_has_a_positive_separation_between_every_rim_mark_and_its_whole_opposite_radius
    (f:C(stockPlaneUnitDisk,Plane))(inj:Function.Injective f):
    ∃δ:ℝ,0<δ ∧ ∀u:Time×stockPlaneUnitRim,δ≤dist (f (stockRimToModelDisk u.2)) (f (genuineNegativeRadialDiskRay u)):=by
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
end
end ActualFoldingGrid

open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section

/-- A direct quantitative planar invariance-of-domain estimate: a continuous
injective map of the closed round disk covers a complete open ball about its
marked center, of radius at least the minimum separation of a rim point from
the image of its whole opposite radius. No PL or differentiability is used. -/
theorem the_whole_aperture_of_an_arbitrary_genuinely_embedded_planar_material_disk_contains_a_positive_open_ball_about_its_marked_center
    (f:C(stockPlaneUnitDisk,Plane))(inj:Function.Injective f):
    ∃δ:ℝ,0<δ ∧ ball (f (⟨0,mem_closedBall_self zero_le_one⟩:stockPlaneUnitDisk)) δ⊆range f:=by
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
end
end ActualFoldingGrid

open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section

/-- Literal two-dimensional invariance of domain for arbitrary material open
sets with no smoothness, no PL data and no presupposed open image. -/
theorem every_injective_continuous_drawing_of_an_open_original_planar_material_set_into_the_plane_is_a_genuine_open_embedding
    {U:Set Plane}(uo:IsOpen U)(f:C(↥U,Plane))(inj:Function.Injective f):Topology.IsOpenEmbedding f:=by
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
end ActualFoldingGrid

open Set Topology Metric Filter OMA.S_mo_395834 FoldedConvexVertex.RelativeAmbientFlow
namespace ActualFoldingGrid
noncomputable section

/-- If the image of the entire material interior can be realized in the
ordinary plane by a single target homeomorphism, then every arbitrary
injective parametrization has one exact spatial collar on the entire
original material interior. No control of its boundary values is needed. -/
theorem every_arbitrary_injective_parametrization_of_an_ambiently_planarizable_disk_image_has_one_exact_collar_on_the_whole_uncropped_original_material_interior
 (P:Blank)(f:C(P.region,Space))(E:Space≃ₜSpace)
 (hE:∀p:P.region,p.val∈interior P.region → ∃u:Plane,E (f p)=flat u)
 (inj:∀p q:P.region,p.val∈interior P.region → q.val∈interior P.region → f p=f q → p=q):
 ∃A:OpenPartialHomeomorph Space Space,∀p:P.region,p.val∈interior P.region →
      flat p.val∈A.source ∧ A (flat p.val)=f p:=by
  let I:=interior P.region
  let inc:C(↥I,P.region):=⟨fun p=>⟨p.val,interior_subset p.property⟩,by apply Continuous.subtype_mk;exact continuous_subtype_val⟩
  let g:C(↥I,Plane):=⟨fun p=>wetXY (E (f (inc p))),wetXY_ct.comp (E.continuous.comp (f.continuous.comp inc.continuous))⟩
  have eg(p:↥I):E (f (inc p))=flat (g p):=by
    obtain ⟨u,e⟩:=hE (inc p) p.property;change E (f (inc p))=flat (wetXY (E (f (inc p))));rw [e]
    have xy(q:Plane):wetXY (flat q)=q:=by ext i;fin_cases i <;>rfl
    rw [xy]
  have gi:Function.Injective g:=by
    intro p q eq
    have truef:=E.injective ((eg p).trans ((congrArg flat eq).trans (eg q).symm))
    exact Subtype.ext (congrArg (fun x:P.region=>x.val) (inj (inc p) (inc q) p.property q.property truef))
  have gp:=every_injective_continuous_drawing_of_an_open_original_planar_material_set_into_the_plane_is_a_genuine_open_embedding isOpen_interior g gi
  letI:Nonempty I:=P.hasInterior.to_subtype
  have ih:Topology.IsOpenEmbedding (Subtype.val:↥I→Plane):=(show IsOpen I from isOpen_interior).isOpenEmbedding_subtypeVal
  let B:=ih.toOpenPartialHomeomorph (Subtype.val:↥I→Plane)
  let C:=gp.toOpenPartialHomeomorph g
  let F:=B.symm.trans C
  have plane(p:↥I):p.val∈F.source ∧ F p.val=g p:=by
    have inv:B.symm p.val=p:=ih.toOpenPartialHomeomorph_left_inv
    have dom:p.val∈B.target:=B.map_source (show p∈B.source from mem_univ _)
    exact ⟨⟨dom,mem_univ _⟩,by change g (B.symm p.val)=g p;rw [inv]⟩
  let N:=materialPlaneAndNormal.toContinuousLinearEquiv.toHomeomorph
  let T:=N.symm.toOpenPartialHomeomorph.trans ((F.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph).trans (N.trans E.symm).toOpenPartialHomeomorph)
  have read(x:Plane):N.symm (flat x)=(x,0):=by change N.symm (N (x,0))=(x,0);rw [N.symm_apply_apply]
  refine ⟨T,?_⟩;intro p inside
  let q:↥I:=⟨p.val,inside⟩
  constructor
  · refine ⟨mem_univ _,?_⟩
    change N.symm (flat p.val)∈(F.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph).source ∧ _
    exact ⟨by rw [read];exact ⟨(plane q).1,mem_univ _⟩,mem_univ _⟩
  · apply E.injective
    change E (E.symm (N ((F.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph) (N.symm (flat p.val)))))=E (f p)
    rw [E.apply_symm_apply,read]
    change flat (F q.val)=E (f (inc q));rw [(plane q).2,eg]
end
end ActualFoldingGrid
end

section
open Set Metric Topology 
open OMA.S_mo_395834
namespace GenuineControlledDiskTaming
noncomputable section

/-- Transport the established two-dimensional invariance of domain to
complex coordinates, with no regularity or explicit inverse assumed. -/
theorem open_range_of_a_true_injective_unparametrized_complex_surface_patch
 {U:Set ℂ}(uo:IsOpen U)(f:C(↥U,ℂ))(fi:Function.Injective f):IsOpen (range f):=by
 let A:ℂ≃ₜPlane:=Complex.orthonormalBasisOneI.repr.toHomeomorph
 let V:Set Plane:=A.symm ⁻¹' U
 have vo:IsOpen V:=uo.preimage A.symm.continuous
 let j:C(↥V,↥U):=⟨fun z=>⟨A.symm z.val,z.property⟩,(A.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
 let F:C(↥V,Plane):=⟨fun z=>A (f (j z)),A.continuous.comp (f.continuous.comp j.continuous)⟩
 have inj:Function.Injective F:=by
   intro x y he;have q:=fi (A.injective he)
   exact Subtype.ext (A.symm.injective (congrArg (fun w:↥U=>w.val) q))
 have ro: IsOpen (range F):=(ActualFoldingGrid.every_injective_continuous_drawing_of_an_open_original_planar_material_set_into_the_plane_is_a_genuine_open_embedding vo F inj).isOpen_range
 have same:range f=A ⁻¹' range F:=by
  ext q;constructor
  · rintro ⟨p,rfl⟩
    let x:↥V:=⟨A p.val,by change A.symm (A p.val)∈U;rw [A.symm_apply_apply];exact p.property⟩
    have e:j x=p:=Subtype.ext (A.symm_apply_apply p.val)
    exact ⟨x,show A (f (j x))=A (f p) by rw[e]⟩
  · rintro ⟨p,eq⟩;exact ⟨j p,A.injective eq⟩
 rw [same];exact ro.preimage A.continuous

theorem any_closed_complex_disk_homeomorphism_actually_reads_the_true_whole_unit_circle_without_a_boundary_assumption
 (h:RawRoundDisk≃ₜRawRoundDisk):∃R:C(Circle,Circle),∀z:Circle,(h ⟨z,by rw[z.norm_coe]⟩).val=(R z:ℂ):=by
 let U:Set ℂ:={z|‖z‖<1}
 let D:Set ℂ:={z|‖z‖≤1}
 have uo:IsOpen U:=isOpen_lt continuous_norm continuous_const
 have inner:interior D=U:=by
   have b:D=closedBall (0:ℂ) 1:=by ext z;simp [D]
   rw [b,interior_closedBall (0:ℂ) one_ne_zero];ext z;simp [U]
 have inside(k:RawRoundDisk≃ₜRawRoundDisk)(p:RawRoundDisk)(ip:‖p.val‖<1):‖(k p).val‖<1:=by
   let j:C(↥U,RawRoundDisk):=⟨fun z=>⟨z.val,le_of_lt z.property⟩,continuous_subtype_val.subtype_mk _⟩
   let f:C(↥U,ℂ):=⟨fun z=>(k (j z)).val,continuous_subtype_val.comp (k.continuous.comp j.continuous)⟩
   have inj:Function.Injective f:=by
     intro x y eq;have e:j x=j y:=k.injective (Subtype.ext eq)
     exact Subtype.ext (congrArg (fun z:RawRoundDisk=>z.val) e)
   have ov:=open_range_of_a_true_injective_unparametrized_complex_surface_patch uo f inj
   have room:range f⊆interior D:=interior_maximal (by rintro _ ⟨z,rfl⟩;exact (k (j z)).property) ov
   rw [inner] at room;exact room ⟨⟨p.val,ip⟩,rfl⟩
 let j:C(Circle,RawRoundDisk):=⟨fun z=>⟨z,by rw[z.norm_coe]⟩,(continuous_subtype_val : Continuous (fun z:Circle=>(z:ℂ))).subtype_mk (fun z : Circle => (Circle.norm_coe z).le)⟩
 have rim(z:Circle):‖(h (j z)).val‖=1:=by
  refine le_antisymm (h (j z)).property (le_of_not_gt ?_)
  intro near
  have wrong:=inside h.symm (h (j z)) near
  rw [h.symm_apply_apply] at wrong
  change ‖(z:ℂ)‖<1 at wrong;rw [z.norm_coe] at wrong;exact lt_irrefl _ wrong
 exact ⟨⟨fun z=>⟨(h (j z)).val,mem_sphere_zero_iff_norm.mpr (rim z)⟩,(continuous_subtype_val.comp (h.continuous.comp j.continuous)).subtype_mk _⟩,fun _=>rfl⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
open OMA.S_mo_395834
open ActualFoldingGrid FoldedConvexVertex.RelativeAmbientFlow
namespace GenuineControlledDiskTaming
noncomputable section

def roundComplexRead:ℂ≃ₗᵢ[ℝ]Plane:=Complex.orthonormalBasisOneI.repr
def wetComplexRead(q:Space):ℂ:=roundComplexRead.symm (wetXY q)
theorem wetComplexRead_ct:Continuous wetComplexRead:=roundComplexRead.symm.continuous.comp wetXY_ct
theorem wetComplexRead_flat(z:ℂ):wetComplexRead (flat (roundComplexRead z))=z:=by
 apply roundComplexRead.injective
 change roundComplexRead (roundComplexRead.symm (wetXY (flat (roundComplexRead z))))=_
 rw [roundComplexRead.apply_symm_apply];ext i;fin_cases i <;>rfl
theorem wetComplexRead_nonexpanding(z w:Space):dist (wetComplexRead z) (wetComplexRead w)≤dist z w:=by
 change dist (roundComplexRead.symm (wetXY z)) (roundComplexRead.symm (wetXY w))≤_
 rw [roundComplexRead.symm.isometry.dist_eq]
 have s:dist (wetXY z) (wetXY w)^2≤dist z w^2:=by
  rw [EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two,Fin.sum_univ_three]
  change dist (z 0) (w 0)^2+dist (z 1) (w 1)^2≤dist (z 0) (w 0)^2+dist (z 1) (w 1)^2+dist (z 2) (w 2)^2
  linarith [sq_nonneg (dist (z 2) (w 2))]
 exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp s

/-- Passing from a controlled horizontal correction to a fully spatial
one costs only the actual height of the stock. Tietze extension fixes all
marked heights continuously on the *moving* shadow and preserves the
absolute control everywhere; no smoothness or bounded graph slope. -/
theorem controlled_horizontal_return_of_an_injectively_shadowed_actual_compact_stock_implies_controlled_spatial_return_on_every_material_label
 {X:Type*}[TopologicalSpace X][CompactSpace X]
 (f:C(X,Space))(raw:C(X,ℂ))(pi:Function.Injective (fun p=>wetComplexRead (f p)))
 (E:ℂ≃ₜℂ)(correct:∀p,E (wetComplexRead (f p))=raw p)(d h:ℝ)(dp:0≤d)(hp:0≤h)
 (bound:∀z,dist (E z) z≤d)(heights:∀p,|f p 2|≤h):
 ∃H:Space≃ₜSpace,(∀p,H (f p)=flat (roundComplexRead (raw p))) ∧
   ∀z,dist (H z) z≤Real.sqrt (d^2+h^2):=by
 let w:C(X,ℂ):=⟨fun p=>wetComplexRead (f p),wetComplexRead_ct.comp f.continuous⟩
 let b:C(X,ℝ):=⟨fun p=>f p 2,by fun_prop⟩
 obtain ⟨k,read,ks⟩:=SpatialMaterialShears.bounded_scalar_motion_factors_through_an_actual_compact_screen w b h hp heights (fun p q eq=>congrArg b (pi eq))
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
   rw [correct,read,wetComplexRead_flat];change (raw p,f p 2-f p 2)=_;rw [sub_self]
 · intro z;have eq:=phys z;rw [(seen z).1,(seen z).2] at eq
   have hh:(z 2-k (wetComplexRead z)-z 2)^2≤h^2:=by
    rw [show z 2-k (wetComplexRead z)-z 2= -k (wetComplexRead z) by ring,neg_sq]
    exact sq_le_sq.mpr (by simpa [abs_of_nonneg hp] using ks (wetComplexRead z))
   have ss:dist (E (wetComplexRead z)) (wetComplexRead z)^2≤d^2:=(sq_le_sq₀ dist_nonneg dp).mpr (bound _)
   apply (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
   rw [Real.sq_sqrt (by positivity)];linarith
end
end GenuineControlledDiskTaming
end

section
open OMA.S_mo_395834 Set Metric
namespace OriginalLevelSetRectangleDegree
noncomputable section
/-- Signed intersection number of one projected directed edge with the positive
horizontal ray. Only read at generic heights and off the supporting edge line. -/
def cross (a b u:ℝ) : ℤ :=
  if 0<a then (if 0<b then 0 else if 0<u then 0 else -1)
  else (if 0<b then (if 0<u then 1 else 0) else 0)
def index (u v w:ℝ) : ℤ :=
  if 0<u then (if 0<v then (if 0<w then 1 else 0) else 0)
  else (if 0<v then 0 else if 0<w then 0 else -1)

private theorem sign_cases (a b c u v w:ℝ)
    (an:a≠0) (bn:b≠0) (cn:c≠0) (un:u≠0) (vn:v≠0) (wn:w≠0)
    (balance:a*v+b*w+c*u=0) :
    cross a b u+cross b c v+cross c a w=index u v w := by
  by_cases pa:0<a
  · by_cases pb:0<b
    · by_cases pc:0<c
      · by_cases pu:0<u
        · by_cases pv:0<v
          · by_cases pw:0<w
            · exfalso;linarith only [balance,mul_pos pa pv,mul_pos pb pw,mul_pos pc pu]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
        · by_cases pv:0<v
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · have nu:u<0:=lt_of_le_of_ne (le_of_not_gt pu) un
              have nv:v<0:=lt_of_le_of_ne (le_of_not_gt pv) vn
              have nw:w<0:=lt_of_le_of_ne (le_of_not_gt pw) wn
              exfalso;linarith only [balance,mul_neg_of_pos_of_neg pa nv,mul_neg_of_pos_of_neg pb nw,mul_neg_of_pos_of_neg pc nu]
      · by_cases pu:0<u
        · by_cases pv:0<v
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · have nc:c<0:=lt_of_le_of_ne (le_of_not_gt pc) cn
              have nv:v<0:=lt_of_le_of_ne (le_of_not_gt pv) vn
              have nw:w<0:=lt_of_le_of_ne (le_of_not_gt pw) wn
              exfalso;linarith only [balance,mul_neg_of_pos_of_neg pa nv,mul_neg_of_pos_of_neg pb nw,mul_neg_of_neg_of_pos nc pu]
        · by_cases pv:0<v
          · by_cases pw:0<w
            · have nc:c<0:=lt_of_le_of_ne (le_of_not_gt pc) cn
              have nu:u<0:=lt_of_le_of_ne (le_of_not_gt pu) un
              exfalso;linarith only [balance,mul_pos pa pv,mul_pos pb pw,mul_pos_of_neg_of_neg nc nu]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
    · by_cases pc:0<c
      · by_cases pu:0<u
        · by_cases pv:0<v
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · have nb:b<0:=lt_of_le_of_ne (le_of_not_gt pb) bn
              have nw:w<0:=lt_of_le_of_ne (le_of_not_gt pw) wn
              exfalso;linarith only [balance,mul_pos pa pv,mul_pos_of_neg_of_neg nb nw,mul_pos pc pu]
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
        · by_cases pv:0<v
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
          · by_cases pw:0<w
            · have nb:b<0:=lt_of_le_of_ne (le_of_not_gt pb) bn
              have nu:u<0:=lt_of_le_of_ne (le_of_not_gt pu) un
              have nv:v<0:=lt_of_le_of_ne (le_of_not_gt pv) vn
              exfalso;linarith only [balance,mul_neg_of_pos_of_neg pa nv,mul_neg_of_neg_of_pos nb pw,mul_neg_of_pos_of_neg pc nu]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
      · by_cases pu:0<u
        · by_cases pv:0<v
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
          · by_cases pw:0<w
            · have nb:b<0:=lt_of_le_of_ne (le_of_not_gt pb) bn
              have nc:c<0:=lt_of_le_of_ne (le_of_not_gt pc) cn
              have nv:v<0:=lt_of_le_of_ne (le_of_not_gt pv) vn
              exfalso;linarith only [balance,mul_neg_of_pos_of_neg pa nv,mul_neg_of_neg_of_pos nb pw,mul_neg_of_neg_of_pos nc pu]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
        · by_cases pv:0<v
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · have nb:b<0:=lt_of_le_of_ne (le_of_not_gt pb) bn
              have nc:c<0:=lt_of_le_of_ne (le_of_not_gt pc) cn
              have nu:u<0:=lt_of_le_of_ne (le_of_not_gt pu) un
              have nw:w<0:=lt_of_le_of_ne (le_of_not_gt pw) wn
              exfalso;linarith only [balance,mul_pos pa pv,mul_pos_of_neg_of_neg nb nw,mul_pos_of_neg_of_neg nc nu]
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
  · by_cases pb:0<b
    · by_cases pc:0<c
      · by_cases pu:0<u
        · by_cases pv:0<v
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
          · by_cases pw:0<w
            · have na:a<0:=lt_of_le_of_ne (le_of_not_gt pa) an
              have nv:v<0:=lt_of_le_of_ne (le_of_not_gt pv) vn
              exfalso;linarith only [balance,mul_pos_of_neg_of_neg na nv,mul_pos pb pw,mul_pos pc pu]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
        · by_cases pv:0<v
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · have na:a<0:=lt_of_le_of_ne (le_of_not_gt pa) an
              have nu:u<0:=lt_of_le_of_ne (le_of_not_gt pu) un
              have nw:w<0:=lt_of_le_of_ne (le_of_not_gt pw) wn
              exfalso;linarith only [balance,mul_neg_of_neg_of_pos na pv,mul_neg_of_pos_of_neg pb nw,mul_neg_of_pos_of_neg pc nu]
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
      · by_cases pu:0<u
        · by_cases pv:0<v
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · have na:a<0:=lt_of_le_of_ne (le_of_not_gt pa) an
              have nc:c<0:=lt_of_le_of_ne (le_of_not_gt pc) cn
              have nw:w<0:=lt_of_le_of_ne (le_of_not_gt pw) wn
              exfalso;linarith only [balance,mul_neg_of_neg_of_pos na pv,mul_neg_of_pos_of_neg pb nw,mul_neg_of_neg_of_pos nc pu]
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
        · by_cases pv:0<v
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
          · by_cases pw:0<w
            · have na:a<0:=lt_of_le_of_ne (le_of_not_gt pa) an
              have nc:c<0:=lt_of_le_of_ne (le_of_not_gt pc) cn
              have nu:u<0:=lt_of_le_of_ne (le_of_not_gt pu) un
              have nv:v<0:=lt_of_le_of_ne (le_of_not_gt pv) vn
              exfalso;linarith only [balance,mul_pos_of_neg_of_neg na nv,mul_pos pb pw,mul_pos_of_neg_of_neg nc nu]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
    · by_cases pc:0<c
      · by_cases pu:0<u
        · by_cases pv:0<v
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · have na:a<0:=lt_of_le_of_ne (le_of_not_gt pa) an
              have nb:b<0:=lt_of_le_of_ne (le_of_not_gt pb) bn
              have nv:v<0:=lt_of_le_of_ne (le_of_not_gt pv) vn
              have nw:w<0:=lt_of_le_of_ne (le_of_not_gt pw) wn
              exfalso;linarith only [balance,mul_pos_of_neg_of_neg na nv,mul_pos_of_neg_of_neg nb nw,mul_pos pc pu]
        · by_cases pv:0<v
          · by_cases pw:0<w
            · have na:a<0:=lt_of_le_of_ne (le_of_not_gt pa) an
              have nb:b<0:=lt_of_le_of_ne (le_of_not_gt pb) bn
              have nu:u<0:=lt_of_le_of_ne (le_of_not_gt pu) un
              exfalso;linarith only [balance,mul_neg_of_neg_of_pos na pv,mul_neg_of_neg_of_pos nb pw,mul_neg_of_pos_of_neg pc nu]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
      · by_cases pu:0<u
        · by_cases pv:0<v
          · by_cases pw:0<w
            · have na:a<0:=lt_of_le_of_ne (le_of_not_gt pa) an
              have nb:b<0:=lt_of_le_of_ne (le_of_not_gt pb) bn
              have nc:c<0:=lt_of_le_of_ne (le_of_not_gt pc) cn
              exfalso;linarith only [balance,mul_neg_of_neg_of_pos na pv,mul_neg_of_neg_of_pos nb pw,mul_neg_of_neg_of_pos nc pu]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
        · by_cases pv:0<v
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
          · by_cases pw:0<w
            · norm_num [cross,index,pa,pb,pc,pu,pv,pw]
            · have na:a<0:=lt_of_le_of_ne (le_of_not_gt pa) an
              have nb:b<0:=lt_of_le_of_ne (le_of_not_gt pb) bn
              have nc:c<0:=lt_of_le_of_ne (le_of_not_gt pc) cn
              have nu:u<0:=lt_of_le_of_ne (le_of_not_gt pu) un
              have nv:v<0:=lt_of_le_of_ne (le_of_not_gt pv) vn
              have nw:w<0:=lt_of_le_of_ne (le_of_not_gt pw) wn
              exfalso;linarith only [balance,mul_pos_of_neg_of_neg na nv,mul_pos_of_neg_of_neg nb nw,mul_pos_of_neg_of_neg nc nu]

def orient (A B Z:Plane) : ℝ :=
  (B 0-A 0)*(Z 1-A 1)-(B 1-A 1)*(Z 0-A 0)
def edge (A B Z:Plane) := cross (A 1-Z 1) (B 1-Z 1) (orient A B Z)
def triIndex (A B C Z:Plane) := index (orient A B Z) (orient B C Z) (orient C A Z)
theorem genuine_triangle_boundary (A B C Z:Plane) (a:A 1≠Z 1) (b:B 1≠Z 1) (c:C 1≠Z 1)
    (u:orient A B Z≠0) (v:orient B C Z≠0) (w:orient C A Z≠0) :
    edge A B Z+edge B C Z+edge C A Z=triIndex A B C Z := by
  apply sign_cases _ _ _ _ _ _ (sub_ne_zero.mpr a) (sub_ne_zero.mpr b) (sub_ne_zero.mpr c) u v w
  unfold orient;ring

theorem reverse_edge (A B Z:Plane) (u:orient A B Z≠0) :
    edge B A Z = -edge A B Z := by
  have neg:orient B A Z= -orient A B Z:=by unfold orient;ring
  rcases lt_or_gt_of_ne u with un|up
  · have nu:=not_lt_of_ge un.le
    by_cases pa:0<A 1-Z 1 <;> by_cases pb:0<B 1-Z 1 <;> simp [edge,cross,neg,pa,pb,un,nu]
  · have nu:=not_lt_of_ge up.le
    by_cases pa:0<A 1-Z 1 <;> by_cases pb:0<B 1-Z 1 <;> simp [edge,cross,neg,pa,pb,up,nu]
end
end OriginalLevelSetRectangleDegree
end

section
open OMA.S_mo_395834 Set Metric
namespace OriginalLevelSetRectangleDegree
open OMA.S_mo_395834 Set Metric
noncomputable section
theorem cyclic_orient (a b c:Plane) : orient b c a=orient a b c := by unfold orient;ring
theorem orient_mix (a b x y:Plane) (l m:ℝ) (sum:l+m=1) :
    orient a b (l • x+m • y)=l*orient a b x+m*orient a b y := by
  simp only [orient,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  linear_combination (a 1*b 0-a 0*b 1)*sum
theorem hull_halfspace (a b:Plane) (s:Set Plane) (t:ℝ)
    (test:∀ x∈s,0≤t*orient a b x) : ∀ x∈convexHull ℝ s,0≤t*orient a b x := by
  have cv:Convex ℝ {x:Plane|0≤t*orient a b x} := by
    intro x hx y hy l m lp mp tot
    change 0≤t* orient a b (l •x + m •y)
    change 0≤t*orient a b x at hx;change 0≤t*orient a b y at hy
    rw [orient_mix _ _ _ _ _ _ tot]
    nlinarith only [mul_nonneg lp hx,mul_nonneg mp hy]
  exact fun _ hx=>convexHull_min test cv hx
theorem all_sign (A B C Z:Plane) (inT:Z∈triangle ![A,B,C]) (t:ℝ)
    (ok:0≤t*orient A B C) :
    0≤t*orient A B Z ∧ 0≤t*orient B C Z ∧ 0≤t*orient C A Z := by
  have test (p q:Plane) (ha:0≤t*orient p q A) (hb:0≤t*orient p q B) (hc:0≤t*orient p q C) :
      0≤t*orient p q Z := by
    apply hull_halfspace p q (Set.range ![A,B,C]) t _ Z inT
    rintro _ ⟨i,rfl⟩;fin_cases i <;> assumption
  have da (a b:Plane) : orient a b a=0 := by unfold orient;ring
  have db (a b:Plane) : orient a b b=0 := by unfold orient;ring
  exact ⟨test _ _ (by simp [da]) (by simp [db]) ok,
    test _ _ (by rwa [cyclic_orient]) (by simp [da]) (by simp [db]),
    test _ _ (by simp [db]) (by simpa only [cyclic_orient C A B,cyclic_orient A B C] using ok)
      (by simp [da])⟩
theorem same_sign_in_true_triangle (A B C Z:Plane)
    (signs : (0<orient A B Z ∧ 0<orient B C Z ∧ 0<orient C A Z) ∨
      (orient A B Z<0 ∧ orient B C Z<0 ∧ orient C A Z<0)) : Z∈triangle ![A,B,C] := by
  let u:=orient A B Z;let v:=orient B C Z;let w:=orient C A Z
  let d:=u+v+w
  have nonneg : 0≤v/d ∧ 0≤w/d ∧ 0≤u/d ∧ d≠0 := by
    change (0<u ∧ 0<v ∧ 0<w) ∨ (u<0 ∧ v<0 ∧ w<0) at signs
    rcases signs with ⟨a,b,c⟩|⟨a,b,c⟩
    · have h:0<d:=by dsimp [d];linarith
      exact ⟨div_nonneg b.le h.le,div_nonneg c.le h.le,div_nonneg a.le h.le,h.ne'⟩
    · have h:d<0:=by dsimp [d];linarith
      exact ⟨div_nonneg_of_nonpos b.le h.le,div_nonneg_of_nonpos c.le h.le,
        div_nonneg_of_nonpos a.le h.le,h.ne⟩
  let ws:Fin 3→ℝ:=![v/d,w/d,u/d]
  let ps:Fin 3→Plane:=![A,B,C]
  have wn (i:Fin 3):0≤ws i:=by fin_cases i <;> first | exact nonneg.1 | exact nonneg.2.1 | exact nonneg.2.2.1
  have one:(∑i:Fin 3,ws i)=1 := by
    simp [Fin.sum_univ_succ,ws]
    field_simp [nonneg.2.2.2];dsimp [d];ring
  have mem:(∑i:Fin 3,ws i • ps i)∈triangle ps :=
    (convex_convexHull ℝ (range ps)).sum_mem (fun i _=>wn i) one
      (fun i _=>subset_convexHull ℝ _ (mem_range_self i))
  have eq:(∑i:Fin 3,ws i • ps i)=Z := by
    ext k
    fin_cases k <;> simp [Fin.sum_univ_succ,ws,ps,smul_eq_mul] <;> field_simp [nonneg.2.2.2] <;>
      dsimp [d,u,v,w,orient] <;> ring
  simpa only [eq] using mem
theorem real_triangle_hit_iff (A B C Z:Plane)
    (u:orient A B Z≠0) (v:orient B C Z≠0) (w:orient C A Z≠0) :
    triIndex A B C Z≠0 ↔ Z∈triangle ![A,B,C] := by
  constructor
  · intro non
    apply same_sign_in_true_triangle
    by_cases a:0<orient A B Z <;> by_cases b:0<orient B C Z <;> by_cases c:0<orient C A Z <;>
      first | exact Or.inl ⟨a,b,c⟩ | exact Or.inr ⟨lt_of_le_of_ne (le_of_not_gt a) u,
        lt_of_le_of_ne (le_of_not_gt b) v,lt_of_le_of_ne (le_of_not_gt c) w⟩ |
        simp [triIndex,index,a,b,c] at non
  · intro ht
    rcases le_total 0 (orient A B C) with h|h
    · obtain ⟨a,b,c⟩:=all_sign A B C Z ht 1 (by simpa using h)
      simp only [one_mul] at a b c
      simp [triIndex,index,lt_of_le_of_ne a (Ne.symm u),lt_of_le_of_ne b (Ne.symm v),
        lt_of_le_of_ne c (Ne.symm w)]
    · obtain ⟨a,b,c⟩:=all_sign A B C Z ht (-1) (by linarith)
      have aa:¬0<orient A B Z:=by linarith
      have bb:¬0<orient B C Z:=by linarith
      have cc:¬0<orient C A Z:=by linarith
      simp [triIndex,index,aa,bb,cc]
end
end OriginalLevelSetRectangleDegree

namespace OriginalLevelSetRectangleDegree
open OMA.S_mo_395834 Set Metric
noncomputable section
/-- Unoriented crossing parity, defined even on degenerate edges. At generic probes
it is the ordinary geometric ray count; the zero convention is used only for edges
whose full supporting line contains the probe. -/
def bit (A B Z:Plane) : ZMod 2 := if orient A B Z=0 then 0 else (edge A B Z:ℤ)
theorem bit_symm (A B Z:Plane) : bit B A Z=bit A B Z := by
  by_cases h:orient A B Z=0
  · have hh:orient B A Z=0:=by unfold orient at h ⊢;linarith
    simp [bit,h,hh]
  · have hh:orient B A Z≠0:=by intro he;apply h;unfold orient at he ⊢;linarith
    simp only [bit,if_neg h,if_neg hh,reverse_edge A B Z h,Int.cast_neg,ZMod.neg_eq_self_mod_two]
abbrev Face := Plane×Plane×Plane
def sides (T:Face) : List (Plane×Plane) := [(T.1,T.2.1),(T.2.1,T.2.2),(T.2.2,T.1)]
def ProperProbe (T:Face) (z:Plane) := T.1 1≠z 1 ∧ T.2.1 1≠z 1 ∧ T.2.2 1≠z 1 ∧
  orient T.1 T.2.1 z≠0 ∧ orient T.2.1 T.2.2 z≠0 ∧ orient T.2.2 T.1 z≠0
def output (T:Face) : Set Plane := triangle ![T.1,T.2.1,T.2.2]
noncomputable def hit (T:Face) (Z:Plane) : ZMod 2 := by classical exact if Z∈output T then 1 else 0
def edgeSum (b:List (Plane×Plane)) (Z:Plane) : ZMod 2 := (b.map (fun p=>bit p.1 p.2 Z)).sum
theorem signed_index_range (u v w:ℝ) : index u v w= -1 ∨ index u v w=0 ∨ index u v w=1 := by
  by_cases a:0<u <;> by_cases b:0<v <;> by_cases c:0<w <;> simp [index,a,b,c]
theorem triangle_mask (T:Face) (Z:Plane) (gen:ProperProbe T Z) :
    edgeSum (sides T) Z = hit T Z := by
  classical
  rcases T with ⟨A,B,C⟩
  obtain ⟨a,b,c,u,v,w⟩:=gen
  have E:=congrArg (fun z:ℤ=>(z:ZMod 2)) (genuine_triangle_boundary A B C Z a b c u v w)
  have cond:=real_triangle_hit_iff A B C Z u v w
  change _≠0 ↔ Z∈output (A,B,C) at cond
  have sz:=signed_index_range (orient A B Z) (orient B C Z) (orient C A Z)
  change triIndex A B C Z= -1 ∨ triIndex A B C Z=0 ∨ triIndex A B C Z=1 at sz
  rcases sz with h|h|h
  · have mem:=cond.mp (show _ ≠ 0 by rw [h];decide)
    simpa [edgeSum,sides,bit,u,v,w,hit,mem,h,add_assoc] using E
  · have n:Z∉output (A,B,C):=fun m=>(cond.mpr m) h
    simpa [edgeSum,sides,bit,u,v,w,hit,n,h,add_assoc] using E
  · have mem:=cond.mp (show _ ≠ 0 by rw [h];decide)
    simpa [edgeSum,sides,bit,u,v,w,hit,mem,h,add_assoc] using E

theorem append_edgeSum (A B:List (Plane×Plane)) (Z:Plane) :
    edgeSum (A++B) Z=edgeSum A Z+edgeSum B Z := by simp [edgeSum]
theorem swapped_edgeSum (A:List (Plane×Plane)) (Z:Plane) :
    edgeSum (A.map Prod.swap) Z=edgeSum A Z := by
  induction A with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,edgeSum,List.sum_cons,Prod.fst_swap,Prod.snd_swap] at ih ⊢
    rw [bit_symm a.1 a.2,ih]
theorem all_triangle_bits (T:List Face) (Z:Plane) (ok:∀i∈T,ProperProbe i Z) :
    (T.map (fun a=>hit a Z)).sum = edgeSum (T.flatMap sides) Z := by
  induction T with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,append_edgeSum]
    rw [triangle_mask a Z (ok _ (by simp)),ih (fun i h=>ok i (by simp [h]))]

/-- Every mesh with its ordinary interior-edge cancellation table has the parity
of the actual real triangle hits equal to its geometric exterior-boundary crossing
count. The output is not the parity of an unoriented collection of sample points. -/
theorem finite_surface_degree (T:List Face) (boundary internalEdges:List (Plane×Plane))
    (cancel:(T.flatMap sides).Perm (boundary++internalEdges++internalEdges.map Prod.swap))
    (Z:Plane) (ok:∀i∈T,ProperProbe i Z) :
    (T.map (fun a=>hit a Z)).sum = edgeSum boundary Z := by
  rw [all_triangle_bits T Z ok]
  have same:edgeSum (T.flatMap sides) Z=edgeSum (boundary++internalEdges++internalEdges.map Prod.swap) Z :=
    (cancel.map (fun p:Plane×Plane=>bit p.1 p.2 Z)).sum_eq
  rw [same,append_edgeSum,append_edgeSum,swapped_edgeSum,add_assoc]
  have twice (x:ZMod 2):x+x=0:=by exact add_eq_zero_iff_eq_neg.mpr (ZMod.neg_eq_self_mod_two x).symm
  rw [twice,add_zero]
end
end OriginalLevelSetRectangleDegree

namespace OriginalLevelSetRectangleDegree
open OMA.S_mo_395834 Set Metric
noncomputable section
theorem double_bit (x:ZMod 2) : x+x=0:=add_eq_zero_iff_eq_neg.mpr (ZMod.neg_eq_self_mod_two x).symm
theorem bit_refl (A Z:Plane) : bit A A Z=0 := by simp [bit,orient]
def EdgeTest (A B Z:Plane) : Prop := A=B ∨ orient A B Z≠0
def Generic (T:Face) (Z:Plane) : Prop := T.1 1≠Z 1 ∧ T.2.1 1≠Z 1 ∧ T.2.2 1≠Z 1 ∧
  EdgeTest T.1 T.2.1 Z ∧ EdgeTest T.2.1 T.2.2 Z ∧ EdgeTest T.2.2 T.1 Z
theorem outside_boundary_zero (T:Face) (Z:Plane) (gen:Generic T Z) (outside:Z∉output T) :
    edgeSum (sides T) Z=0 := by
  classical
  rcases T with ⟨A,B,C⟩
  obtain ⟨a,b,c,ab,bc,ca⟩:=gen
  change A=B ∨ orient A B Z≠0 at ab
  change B=C ∨ orient B C Z≠0 at bc
  change C=A ∨ orient C A Z≠0 at ca
  rcases ab with eq|u
  · subst B;simp [edgeSum,sides,bit_refl,bit_symm A C, double_bit]
  · rcases bc with rfl|v
    · simp [edgeSum,sides,bit_refl,bit_symm A B, double_bit]
    · rcases ca with q|w
      · subst C
        simp [edgeSum,sides,bit_refl,bit_symm A B, double_bit]
      · rw [triangle_mask _ Z ⟨a,b,c,u,v,w⟩]
        simp [hit,outside]

/-- If the entire two-triangle sweep of an original boundary segment misses the
actual probe, the changed ray count on its replacement is precisely its two
vertex whiskers. Fixed vertices and collapsed swept triangles are allowed. -/
theorem swept_side (A B A' B' Z:Plane) (G:Generic (A,B,B') Z) (H:Generic (A,B',A') Z)
    (miss:Z∉output (A,B,B')) (no:Z∉output (A,B',A')) :
    bit A B Z - bit A' B' Z = bit A A' Z + bit B B' Z := by
  have E:=outside_boundary_zero _ Z G miss
  have F:=outside_boundary_zero _ Z H no
  simp only [edgeSum,sides,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at E F
  rw [bit_symm A B'] at E
  rw [bit_symm A' B',bit_symm A A'] at F
  have tmp:bit A B Z + bit B B' Z + bit A' B' Z + bit A A' Z = 0 := by
    calc
      _ = (bit A B Z+(bit B B' Z+bit A B' Z))+(bit A B' Z+(bit A' B' Z+bit A A' Z)) := by
        have h:=double_bit (bit A B' Z)
        linear_combination -h
      _ = 0 := by rw [E,F,zero_add]
  simp only [sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
  have z:(bit A A' Z + bit B B' Z) = -(bit A A' Z + bit B B' Z):=(ZMod.neg_eq_self_mod_two _).symm
  rw [z]
  apply eq_neg_of_add_eq_zero_left
  linear_combination tmp

/-- Boundary winding parity is invariant under a simultaneous small perturbation
of every boundary vertex as soon as the ruled sweeps avoid the chosen probe. -/
theorem stable_cyclic_boundary {ι:Type} [Fintype ι] (nxt:Equiv.Perm ι) (P Q:ι→Plane) (Z:Plane)
    (g:∀i,Generic (P i,P (nxt i),Q (nxt i)) Z)
    (h:∀i,Generic (P i,Q (nxt i),Q i) Z)
    (e:∀i,Z∉output (P i,P (nxt i),Q (nxt i)))
    (f:∀i,Z∉output (P i,Q (nxt i),Q i)) :
    ∑i,bit (P i) (P (nxt i)) Z = ∑i,bit (Q i) (Q (nxt i)) Z := by
  apply sub_eq_zero.mp
  rw [←Finset.sum_sub_distrib]
  calc
    _ = ∑i,(bit (P i) (Q i) Z + bit (P (nxt i)) (Q (nxt i)) Z) :=
      Finset.sum_congr rfl fun i _=>swept_side _ _ _ _ _ (g i) (h i) (e i) (f i)
    _ = 0 := by
      rw [Finset.sum_add_distrib,Equiv.sum_comp nxt (fun i=>bit (P i) (Q i) Z),double_bit]
end
end OriginalLevelSetRectangleDegree
end

end A3ControlledPlanarChild

namespace A3ControlledPlanarChild
section
open OMA.S_mo_395834 Set Metric
namespace OriginalLevelSetRectangleDegree
open OMA.S_mo_395834 Set Metric
noncomputable section
theorem split_cross {a b k s t u:ℝ} (sp:0<s) (tp:0<t) (h:k=s*a+t*b) :
    cross a k (t*u)+cross k b (s*u)=cross a b u := by
  have ps:0<s*u ↔ 0<u:=mul_pos_iff_of_pos_left sp
  have pt:0<t*u ↔ 0<u:=mul_pos_iff_of_pos_left tp
  have hp : 0<a → 0<b → 0<k := by intro pa pb;rw [h];positivity
  have hn : (¬0<a) → (¬0<b) → ¬0<k := by
    intro aa bb kk
    linarith only [kk,h,mul_nonpos_of_nonneg_of_nonpos sp.le (le_of_not_gt aa),
       mul_nonpos_of_nonneg_of_nonpos tp.le (le_of_not_gt bb)]
  by_cases aa:0<a <;> by_cases bb:0<b <;> by_cases kk:0<k <;> by_cases uu:0<u <;>
    simp only [cross,ps,pt,aa,bb,kk,uu,if_true,if_false] <;> try norm_num
  all_goals first | exact (kk (hp aa bb)).elim | exact (hn aa bb kk).elim
theorem true_subdivision (A B Z:Plane) (s t:ℝ) (sp:0<s) (tp:0<t) (sum:s+t=1) :
    bit A (s •A+t •B) Z+bit (s •A+t •B) B Z=bit A B Z := by
  let M:=s •A+t •B
  have left:orient A M Z=t*orient A B Z:=by
    simp only [M,orient,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    linear_combination (A 0*(Z 1-A 1)-A 1*(Z 0-A 0))*sum
  have right:orient M B Z=s*orient A B Z:=by
    simp only [M,orient,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    linear_combination (B 1*Z 0-B 0*Z 1)*sum
  change bit A M Z+bit M B Z=bit A B Z
  by_cases zero:orient A B Z=0
  · simp [bit,left,right,zero]
  · have lne:orient A M Z≠0:=left.trans_ne (mul_ne_zero tp.ne' zero)
    have rne:orient M B Z≠0:=right.trans_ne (mul_ne_zero sp.ne' zero)
    have height:M 1-Z 1=s*(A 1-Z 1)+t*(B 1-Z 1):=by
      simp only [M,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];linear_combination Z 1*sum
    have H:=split_cross (u:=orient A B Z) sp tp height
    unfold bit
    rw [if_neg lne,if_neg rne,if_neg zero,←Int.cast_add]
    exact congrArg (fun z:ℤ=>(z:ZMod 2)) (show edge A M Z+edge M B Z=edge A B Z by simpa only [edge,left,right] using H)
inductive SideChain : Plane → Plane → List (Plane×Plane) → Prop where
| one (A B:Plane) : SideChain A B [(A,B)]
| split {A B:Plane} (s t:ℝ) (sp:0<s) (tp:0<t) (sum:s+t=1)
    {l r:List (Plane×Plane)} (lhs:SideChain A (s •A+t •B) l)
    (rhs:SideChain (s •A+t •B) B r) : SideChain A B (l++r)
theorem SideChain.count {A B:Plane} {L:List (Plane×Plane)} (h:SideChain A B L) (Z:Plane) :
    edgeSum L Z=bit A B Z := by
  induction h with
  | one => simp [edgeSum]
  | split s t sp tp sum lhs rhs ih jh => rw [append_edgeSum,ih,jh,true_subdivision _ _ _ _ _ sp tp sum]

theorem swept_triangles_avoided (A B A' B' Z:Plane) {δ:ℝ} (dp:0<δ)
    (ap:dist A' A<δ) (bp:dist B' B<δ) (sep:Z∉thickening δ (segment ℝ A B)) :
    Z∉output (A,B,B') ∧ Z∉output (A,B',A') := by
  let S:=thickening δ (segment ℝ A B)
  have cv:Convex ℝ S:=(convex_segment A B).thickening δ
  have a:A∈S:=mem_thickening_iff.mpr ⟨A,left_mem_segment _ _ _,by simpa using dp⟩
  have b:B∈S:=mem_thickening_iff.mpr ⟨B,right_mem_segment _ _ _,by simpa using dp⟩
  have aa:A'∈S:=mem_thickening_iff.mpr ⟨A,left_mem_segment _ _ _,ap⟩
  have bb:B'∈S:=mem_thickening_iff.mpr ⟨B,right_mem_segment _ _ _,bp⟩
  have out (X Y W:Plane) (x:X∈S) (y:Y∈S) (w:W∈S) : Z∉output (X,Y,W) := by
    intro hz;apply sep;apply convexHull_min _ cv hz
    rintro _ ⟨i,rfl⟩;fin_cases i <;> assumption
  exact ⟨out _ _ _ a b bb,out _ _ _ a bb aa⟩
end
end OriginalLevelSetRectangleDegree

namespace OriginalLevelSetRectangleDegree
open OMA.S_mo_395834 Set Metric
noncomputable section
def cyclicEdges {n:ℕ} (σ:Equiv.Perm (Fin n)) (P:Fin n→Plane) : List (Plane×Plane) :=
  List.ofFn fun i=>(P i,P (σ i))
theorem edgeSum_cycle {n:ℕ} (σ:Equiv.Perm (Fin n)) (P:Fin n→Plane) (Z:Plane) :
    edgeSum (cyclicEdges σ P) Z = ∑i,bit (P i) (P (σ i)) Z := by
  simp [edgeSum,cyclicEdges,List.map_ofFn,List.sum_ofFn,Function.comp_def]

/-- Every generic probe in the interior core of an originally single triangle
has odd many actual projected material triangles over it after a small boundary
perturbation. Interior triangles may fold, overlap, or cross one another. The
boundary and internal-edge tables are ordinary combinatorics, with no supplied
winding, degree, surjectivity, tameness or injectivity of the projected map. -/
theorem whole_physical_face_probe {n:ℕ} (σ:Equiv.Perm (Fin n)) (P Q:Fin n→Plane)
    (A B C Z:Plane) (δ:ℝ) (dp:0<δ)
    (X Y W:List (Plane×Plane)) (ab:SideChain A B X) (bc:SideChain B C Y) (ca:SideChain C A W)
    (outer:(cyclicEdges σ P).Perm (X++Y++W)) (mesh:List Face) (inside:List (Plane×Plane))
    (cancel:(mesh.flatMap sides).Perm (cyclicEdges σ Q ++ inside ++ inside.map Prod.swap))
    (near:∀i,dist (Q i) (P i)<δ) (gap:∀i,Z∉thickening δ (segment ℝ (P i) (P (σ i))))
    (zInside:Z∈output (A,B,C)) (generic:ProperProbe (A,B,C) Z)
    (gen1:∀i,Generic (P i,P (σ i),Q (σ i)) Z) (gen2:∀i,Generic (P i,Q (σ i),Q i) Z)
    (tests:∀i∈mesh,ProperProbe i Z) :
    (mesh.map (fun T=>hit T Z)).sum=1 := by
  classical
  have E (i:Fin n) := swept_triangles_avoided (P i) (P (σ i)) (Q i) (Q (σ i)) Z dp
    (near i) (near (σ i)) (gap i)
  have old:edgeSum (cyclicEdges σ P) Z=edgeSum (X++Y++W) Z :=
    (outer.map (fun p:Plane×Plane=>bit p.1 p.2 Z)).sum_eq
  have same := stable_cyclic_boundary σ P Q Z gen1 gen2 (fun i=>(E i).1) (fun i=>(E i).2)
  calc
    _ = edgeSum (cyclicEdges σ Q) Z := finite_surface_degree mesh _ _ cancel Z tests
    _ = edgeSum (cyclicEdges σ P) Z := by rw [edgeSum_cycle,edgeSum_cycle,same]
    _ = edgeSum (X++Y++W) Z := old
    _ = edgeSum (sides (A,B,C)) Z := by
      rw [append_edgeSum,append_edgeSum,ab.count Z,bc.count Z,ca.count Z]
      simp [edgeSum,sides,add_assoc]
    _ = hit (A,B,C) Z := triangle_mask _ Z generic
    _ = 1 := by simp [hit,zInside]

theorem real_triangle_above_probe (mesh:List Face) (Z:Plane)
    (odd:(mesh.map (fun T=>hit T Z)).sum=1) : ∃ T∈mesh,Z∈output T := by
  classical
  by_contra! h
  have all : ∀ T∈mesh,hit T Z=0 := by intro T ht;simp [hit,h T ht]
  have zero:(mesh.map (fun T=>hit T Z)).sum=0:=by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨T,ht,rfl⟩:=List.mem_map.mp hx
    exact all T ht
  exact zero_ne_one (zero.symm.trans odd)
end
end OriginalLevelSetRectangleDegree

namespace OriginalLevelSetRectangleDegree
open OMA.S_mo_395834 Set Metric
noncomputable section
theorem finite_quadratic (a b c:ℝ) (nz:a≠0 ∨ b≠0 ∨ c≠0) :
    {z:ℝ|a*z^2+b*z+c=0}.Finite := by
  classical
  by_cases ne:({z:ℝ|a*z^2+b*z+c=0}:Set ℝ).Nonempty
  · obtain ⟨t,ht⟩:=ne
    change a*t^2+b*t+c=0 at ht
    by_cases h:a=0
    · subst a
      have bn:b≠0:=by
        intro e;subst b;simp_all
      refine (finite_singleton t).subset ?_
      intro z hz
      change 0*z^2+b*z+c=0 at hz
      have h:b*(z-t)=0:=by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left bn)
    · refine ((finite_singleton (-b/a-t)).insert t).subset ?_
      intro z hz
      change a*z^2+b*z+c=0 at hz
      have p:(z-t)*(a*(z+t)+b)=0:=by nlinarith
      rcases mul_eq_zero.mp p with q|q
      · exact Or.inl (sub_eq_zero.mp q)
      · apply Or.inr
        change z=-b/a-t
        field_simp [h]
        nlinarith
  · rw [not_nonempty_iff_eq_empty.mp ne];exact finite_empty

def portal (z:Plane) (t:ℝ) : Plane := !₂[z 0+t,z 1+t^2]
theorem finite_portal_edge {a b:Plane} (ab:a≠b) (z:Plane) :
    {t|orient a b (portal z t)=0}.Finite := by
  let c:=b 0-a 0;let d:=a 1-b 1
  have nz:c≠0 ∨ d≠0 ∨ orient a b z≠0 := by
    by_contra! h
    obtain ⟨ce,de,_⟩:=h
    apply ab;ext i;fin_cases i
    · exact (sub_eq_zero.mp ce).symm
    · exact sub_eq_zero.mp de
  refine (finite_quadratic c d (orient a b z) nz).subset ?_
  intro t h
  change orient a b (portal z t)=0 at h
  change c*t^2+d*t+orient a b z=0
  dsimp [c,d,orient,portal] at h ⊢
  linarith only [h]
theorem finite_portal_height (z a:Plane) : {t|(portal z t) 1=a 1}.Finite := by
  refine (finite_quadratic 1 0 (z 1-a 1) (Or.inl one_ne_zero)).subset ?_
  intro t h
  change z 1+t^2=a 1 at h
  change 1*t^2+0*t+(z 1-a 1)=0
  linarith
/-- Simultaneous generic meridians can be chosen in every specified open probe
neighborhood, even after the finitely many projected vertices have been fixed. -/
theorem generic_in_every_open (S:Finset Plane) {U:Set Plane} (ou:IsOpen U) (nu:U.Nonempty) :
    ∃ Z∈U,(∀a∈S,a 1 ≠ Z 1) ∧ ∀a∈S,∀b∈S,EdgeTest a b Z := by
  classical
  obtain ⟨z,zu⟩:=nu
  have pc:Continuous (portal z):=by unfold portal;fun_prop
  have z0:portal z 0=z:=by ext i;fin_cases i <;> simp [portal]
  obtain ⟨h,hp,small⟩:=Metric.isOpen_iff.mp (ou.preimage pc) 0 (show portal z 0 ∈U by rwa [z0])
  let Idx := {x : Plane // x ∈ S}
  let D : (Idx × Idx) → Set ℝ := fun q => if q.1=q.2 then (∅:Set ℝ)
    else {t|orient q.1.val q.2.val (portal z t)=0}
  have ed (q : Idx × Idx) : (D q).Finite := by
    by_cases h:q.1=q.2
    · simp [D,h]
    · simpa [D,h] using finite_portal_edge (show q.1.val≠q.2.val from fun e=>h (Subtype.ext e)) z
  let K:= (⋃q,D q) ∪ ⋃i:Idx,{t|(portal z t) 1=i.val 1}
  have fin:K.Finite:=(finite_iUnion ed).union (finite_iUnion fun i=>finite_portal_height z i.val)
  obtain ⟨t,th,away⟩:=(Ioo_infinite hp).exists_notMem_finite fin
  refine ⟨portal z t,small (show t∈ball 0 h by simpa [mem_ball,Real.dist_eq,abs_of_pos th.1] using th.2),?_,?_⟩
  · intro a ha he
    exact away (Or.inr (mem_iUnion.mpr ⟨⟨a,ha⟩,he.symm⟩))
  · intro a ha b hb
    by_cases e:a=b
    · exact Or.inl e
    · apply Or.inr;intro h
      let q : Idx × Idx:=(⟨a,ha⟩,⟨b,hb⟩)
      have nq:q.1≠q.2:=fun H=>e (congrArg Subtype.val H)
      exact away (Or.inl (mem_iUnion.mpr ⟨q,by simpa [D,nq,q,e] using h⟩))
end
end OriginalLevelSetRectangleDegree

namespace OriginalLevelSetRectangleDegree
open OMA.S_mo_395834 Set Metric
noncomputable section
def verticesIn (T:Face) (S:Finset Plane) := T.1∈S ∧ T.2.1∈S ∧ T.2.2∈S
def distinct (T:Face) := T.1≠T.2.1 ∧ T.2.1≠T.2.2 ∧ T.2.2≠T.1
theorem generic_of_bank (T:Face) (S:Finset Plane) (Z:Plane) (v:verticesIn T S)
    (level:∀a∈S,a 1 ≠Z 1) (edge:∀a∈S,∀b∈S,EdgeTest a b Z) : Generic T Z :=
  ⟨level _ v.1,level _ v.2.1,level _ v.2.2,edge _ v.1 _ v.2.1,
     edge _ v.2.1 _ v.2.2,edge _ v.2.2 _ v.1⟩
theorem proper_of_distinct (T:Face) (Z:Plane) (g:Generic T Z) (d:distinct T) : ProperProbe T Z :=
  ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1.resolve_left d.1,
    g.2.2.2.2.1.resolve_left d.2.1,g.2.2.2.2.2.resolve_left d.2.2⟩
def actualImage (T:List Face) : Set Plane := {z|∃t∈T,z∈output t}
theorem image_closed (T:List Face) : IsClosed (actualImage T) := by
  classical
  induction T with
  | nil => simp [actualImage]
  | cons t ts ih =>
    have step:actualImage (t::ts)=output t ∪ actualImage ts := by
      ext z; simp only [actualImage,mem_setOf_eq,List.mem_cons,mem_union];aesop
    rw [step]
    exact ((finite_range ![t.1,t.2.1,t.2.2]).isClosed_convexHull ℝ).union ih

/-- Coverage of *all* points of the shrunken open face, not just almost every
or a hand-picked generic meridian. The projected mesh can have any layer count. -/
theorem whole_open_face_core_is_covered {n:ℕ} (σ:Equiv.Perm (Fin n)) (P Q:Fin n→Plane)
    (A B C:Plane) (δ:ℝ) (dp:0<δ)
    (X Y W:List (Plane×Plane)) (ab:SideChain A B X) (bc:SideChain B C Y) (ca:SideChain C A W)
    (outer:(cyclicEdges σ P).Perm (X++Y++W)) (mesh:List Face) (inside:List (Plane×Plane))
    (cancel:(mesh.flatMap sides).Perm (cyclicEdges σ Q ++ inside ++ inside.map Prod.swap))
    (near:∀i,dist (Q i) (P i)<δ) (S:Finset Plane)
    (base:verticesIn (A,B,C) S) (bd:distinct (A,B,C)) (pS:∀i,P i∈S) (qS:∀i,Q i∈S)
    (bank:∀T∈mesh,verticesIn T S ∧ distinct T)
    (U:Set Plane) (ou:IsOpen U) (ins:U⊆output (A,B,C))
    (gap:∀Z∈U,∀i,Z∉thickening δ (segment ℝ (P i) (P (σ i)))) : U⊆actualImage mesh := by
  classical
  intro z hz
  by_contra outside
  let V:=U∩(actualImage mesh)ᶜ
  have vo:IsOpen V:=ou.inter (image_closed mesh).isOpen_compl
  obtain ⟨Z,hZ,level,edge⟩:=generic_in_every_open S vo ⟨z,hz,outside⟩
  have each (T:Face) (t:verticesIn T S) :=generic_of_bank T S Z t level edge
  have strong(T:Face)(t:T∈mesh):ProperProbe T Z:=
    proper_of_distinct T Z (each T (bank T t).1) (bank T t).2
  have odd:=whole_physical_face_probe σ P Q A B C Z δ dp X Y W ab bc ca outer mesh inside cancel near
    (gap Z hZ.1) (ins hZ.1) (proper_of_distinct _ Z (each _ base) bd)
    (fun i=>each _ ⟨pS i,pS (σ i),qS (σ i)⟩) (fun i=>each _ ⟨pS i,qS (σ i),qS i⟩) strong
  exact hZ.2 (real_triangle_above_probe mesh Z odd)
end
end OriginalLevelSetRectangleDegree
end

section
open OMA.S_mo_395834 Set Metric
namespace OriginalLevelSetRectangleDegree
open OMA.S_mo_395834 Set Metric
noncomputable section
/-- Uniform dyadic triangulation in material coordinates, not in the folded image. -/
def mid (x y:Plane) : Plane := (1/2:ℝ) •x+(1/2:ℝ) •y
theorem mid_comm (x y:Plane) : mid x y=mid y x:=add_comm _ _
def children (T:Face) : List Face :=
  let A:=T.1;let B:=T.2.1;let C:=T.2.2
  let D:=mid A B;let E:=mid B C;let F:=mid C A
  [(A,D,F),(D,B,E),(F,E,C),(D,E,F)]
def dyad : ℕ→Face→List Face
  | 0,T=>[T]
  | n+1,T=>(children T).flatMap (dyad n)
def mapFace (f:Plane→Plane) (t:Face) : Face := (f t.1,f t.2.1,f t.2.2)
def sideCount (G:Plane→Plane) (Z:Plane) : ℕ→Plane→Plane→ZMod 2
  | 0,a,b => bit (G a) (G b) Z
  | n+1,a,b=>sideCount G Z n a (mid a b)+sideCount G Z n (mid a b) b
theorem count_comm (G:Plane→Plane) (Z:Plane) (n:ℕ) (a b:Plane):
    sideCount G Z n b a=sideCount G Z n a b := by
  induction n generalizing a b with
  | zero=>exact bit_symm _ _ _
  | succ n ih=>
    rw [sideCount,sideCount,mid_comm b a,ih (mid a b) b,ih a (mid a b),add_comm]
theorem uniform_mesh_chain (G:Plane→Plane) (Z:Plane) (n:ℕ) (T:Face) :
    (((dyad n T).map (fun q=>edgeSum (sides (mapFace G q)) Z)).sum) =
     sideCount G Z n T.1 T.2.1+sideCount G Z n T.2.1 T.2.2+sideCount G Z n T.2.2 T.1 := by
  induction n generalizing T with
  | zero=>simp [dyad,edgeSum,sides,mapFace,sideCount,add_assoc]
  | succ n ih=>
    rcases T with ⟨A,B,C⟩
    let D:=mid A B;let E:=mid B C;let F:=mid C A
    have H (X Y W:Plane) := ih (X,Y,W)
    simp only [dyad,children,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_append,List.sum_append,ih,sideCount]
    rw [count_comm G Z n (mid A B) (mid C A),count_comm G Z n (mid B C) (mid A B),
      count_comm G Z n (mid C A) (mid B C)]
    have d1:=double_bit (sideCount G Z n (mid A B) (mid C A))
    have d2:=double_bit (sideCount G Z n (mid B C) (mid A B))
    have d3:=double_bit (sideCount G Z n (mid C A) (mid B C))
    linear_combination d1+d2+d3

def sideVerts : ℕ→Plane→Plane→List Plane
  | 0,A,B=>[A,B]
  | n+1,A,B=>sideVerts n A (mid A B)++sideVerts n (mid A B) B
/-- A triangulated boundary sweep is stable at every dyadic level, with no supplied
internal-edge incidence witnesses. Only the original side and actual mapped vertices
are used. -/
theorem whole_dyadic_side (G:Plane→Plane) (Z:Plane) (δ:ℝ) (dp:0<δ)
    (S:Finset Plane) (lev:∀a∈S,a 1 ≠Z 1) (ed:∀a∈S,∀b∈S,EdgeTest a b Z)
    (K:Set Plane) (cv:Convex ℝ K) (near:∀x∈K,dist (G x) x<δ) (gap:Z∉thickening δ K)
    (n:ℕ) (A B:Plane) (a:A∈K) (b:B∈K)
    (bank:∀x∈sideVerts n A B,x∈S ∧ G x∈S) :
    sideCount G Z n A B-bit A B Z=bit A (G A) Z+bit B (G B) Z := by
  induction n generalizing A B with
  | zero=>
    have seg:segment ℝ A B ⊆K:=cv.segment_subset a b
    have small:Z∉thickening δ (segment ℝ A B):=fun h=>gap (by obtain ⟨w,ws,wd⟩:=mem_thickening_iff.mp h; exact mem_thickening_iff.mpr ⟨w,seg ws,wd⟩)
    obtain ⟨P,Q⟩:=swept_triangles_avoided A B (G A) (G B) Z dp (near A a) (near B b) small
    have sa:=bank A (by simp [sideVerts]);have sb:=bank B (by simp [sideVerts])
    have eq:=swept_side A B (G A) (G B) Z (generic_of_bank _ S Z ⟨sa.1,sb.1,sb.2⟩ lev ed)
      (generic_of_bank _ S Z ⟨sa.1,sb.2,sa.2⟩ lev ed) P Q
    simp only [sideCount,sub_eq_add_neg,ZMod.neg_eq_self_mod_two] at eq ⊢
    rw [add_comm];exact eq
  | succ n ih=>
    have m:mid A B∈K:=cv a b (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)
    have E:=ih A (mid A B) a m (fun x hx=>bank x (List.mem_append_left _ hx))
    have F:=ih (mid A B) B m b (fun x hx=>bank x (List.mem_append_right _ hx))
    have old:=true_subdivision A B Z (1/2:ℝ) (1/2:ℝ) (by norm_num) (by norm_num) (by norm_num)
    change bit A (mid A B) Z+bit (mid A B) B Z=bit A B Z at old
    rw [sideCount]
    linear_combination E+F+old+double_bit (bit (mid A B) (G (mid A B)) Z)
end
end OriginalLevelSetRectangleDegree

namespace OriginalLevelSetRectangleDegree
open OMA.S_mo_395834 Set Metric
noncomputable section
/-- Each real finite dyadic mesh contains an actual projected 2-cell over
every point of a specified open subset of the inner original material face.
No certificate of incidence and no injectivity of the projected map are assumed. -/
theorem dyadic_cores_covered (G:Plane→Plane) (n:ℕ) (A B C:Plane)
    (bd:distinct (A,B,C)) (U:Set Plane) (ou:IsOpen U) (ins:U⊆output (A,B,C))
    (δ:ℝ) (dp:0<δ)
    (small:∀(a b:Plane),(a,b)∈sides (A,B,C)→∀x∈segment ℝ a b,dist (G x) x<δ)
    (clear:∀z∈U,∀(a b:Plane),(a,b)∈sides (A,B,C)→z∉thickening δ (segment ℝ a b)):
    U⊆actualImage ((dyad n (A,B,C)).map (mapFace G)) := by
  classical
  let T:=dyad n (A,B,C)
  let M:=T.map (mapFace G)
  let L:= sideVerts n A B++sideVerts n B C++sideVerts n C A
  let S:=([A,B,C]++L++L.map G++M.flatMap (fun q=>[q.1,q.2.1,q.2.2])).toFinset
  have SO : verticesIn (A,B,C) S := by simp [S,verticesIn]
  have liftSide(x:Plane)(hx:x∈L): x∈S ∧ G x∈S := by
    have hg:G x∈L.map G:=List.mem_map.mpr ⟨x,hx,rfl⟩
    simp [S,hx,hg]
  have every(t:Face)(mt:t∈M): verticesIn t S := by
    have H (v:Plane)(hv:v∈[t.1,t.2.1,t.2.2]):v∈M.flatMap (fun q=>[q.1,q.2.1,q.2.2]):=
      List.mem_flatMap.mpr ⟨t,mt,hv⟩
    constructor
    · simp [S,H t.1 (by simp)]
    constructor
    · simp [S,H t.2.1 (by simp)]
    · simp [S,H t.2.2 (by simp)]
  intro z hz
  by_contra miss
  let V:=U∩(actualImage M)ᶜ
  obtain ⟨Z,hZ,lev,ed⟩:=generic_in_every_open S (ou.inter (image_closed M).isOpen_compl) (show V.Nonempty from ⟨z,hz,miss⟩)
  have no (t:Face)(mt:t∈M):Z∉output t:= fun h=>hZ.2 ⟨t,mt,h⟩
  have zero: (T.map (fun q=>edgeSum (sides (mapFace G q)) Z)).sum=0:=by
    apply List.sum_eq_zero
    intro w hw
    obtain ⟨t,mt,rfl⟩:=List.mem_map.mp hw
    have im : mapFace G t ∈ M:=List.mem_map.mpr ⟨t,mt,rfl⟩
    exact outside_boundary_zero _ Z (generic_of_bank _ S Z (every _ im) lev ed) (no _ im)
  have mesh:=uniform_mesh_chain G Z n (A,B,C)
  rw [zero] at mesh
  have side(a b:Plane)(v:(a,b)∈sides (A,B,C))(h:∀x∈sideVerts n a b,x∈L):=
    whole_dyadic_side G Z δ dp S lev ed (segment ℝ a b) (convex_segment a b)
      (small a b v) (clear Z hZ.1 a b v) n a b (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
      (fun x hx=>liftSide x (h x hx))
  have p:=side A B (by simp [sides]) (fun x hx=>by simp [L,hx])
  have q:=side B C (by simp [sides]) (fun x hx=>by simp [L,hx])
  have r:=side C A (by simp [sides]) (fun x hx=>by simp [L,hx])
  have core:=triangle_mask (A,B,C) Z (proper_of_distinct _ Z (generic_of_bank _ S Z SO lev ed) bd)
  have one:hit (A,B,C) Z=1:=by simp [hit,ins hZ.1]
  rw [one] at core
  simp only [edgeSum,sides,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at core
  dsimp only at mesh
  have impossible:(0:ZMod 2)=1:=by
    linear_combination mesh+p+q+r+core+double_bit (bit A (G A) Z)+double_bit (bit B (G B) Z)+double_bit (bit C (G C) Z)
  exact zero_ne_one impossible
end
end OriginalLevelSetRectangleDegree

namespace OriginalLevelSetRectangleDegree
open OMA.S_mo_395834 Set Metric
noncomputable section
theorem dist_mid_end (a b:Plane) : dist (mid a b) a = dist a b / 2 := by
  rw [dist_comm a b,dist_eq_norm,dist_eq_norm]
  have eq:mid a b-a=(1/2:ℝ) • (b-a):=by unfold mid;module
  rw [eq,norm_smul];norm_num;ring
theorem dist_mid_rad (a b c:Plane) : dist (mid a b) (mid a c)=dist b c/2 := by
  rw [dist_eq_norm,dist_eq_norm]
  have eq:mid a b-mid a c=(1/2:ℝ) • (b-c):=by unfold mid;module
  rw [eq,norm_smul];norm_num;ring
def inCell (T:Face) (K:Set Plane) := T.1∈K ∧ T.2.1∈K ∧ T.2.2∈K
def bound (T:Face) (d:ℝ) := dist T.1 T.2.1≤d ∧ dist T.2.1 T.2.2≤d ∧ dist T.2.2 T.1≤d
theorem child_control (T t:Face) (d:ℝ) (K:Set Plane) (cv:Convex ℝ K)
    (inc:inCell T K) (sz:bound T d) (ht:t∈children T):inCell t K ∧ bound t (d/2) := by
  rcases T with ⟨A,B,C⟩
  obtain ⟨a,b,c⟩:=inc;obtain ⟨ab,bc,ca⟩:=sz
  change dist A B≤d at ab;change dist B C≤d at bc;change dist C A≤d at ca
  have within(x y:Plane)(hx:x∈K)(hy:y∈K):mid x y∈K:=
    cv hx hy (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have da:=dist_mid_end A B;have db:=dist_mid_end B A
  have eb:=dist_mid_end B C;have ec:=dist_mid_end C B
  have fc:=dist_mid_end C A;have fa:=dist_mid_end A C
  have de:=dist_mid_rad B A C;have ef:=dist_mid_rad C B A;have fd:=dist_mid_rad A C B
  rw [mid_comm B A] at db de;rw [mid_comm C B] at ec ef;rw [mid_comm A C] at fa fd
  rw [dist_comm B A] at db ef;rw [dist_comm C B] at ec fd;rw [dist_comm A C] at fa de
  simp only [children,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl <;> constructor
  all_goals first | exact ⟨a,within A B a b,within C A c a⟩ | exact ⟨within A B a b,b,within B C b c⟩
                  | exact ⟨within C A c a,within B C b c,c⟩ | exact ⟨within A B a b,within B C b c,within C A c a⟩
                  | (dsimp only [bound];refine ⟨?_,?_,?_⟩ <;> first | linarith | (rw [dist_comm];linarith))

theorem dyadic_control (T t:Face) (d:ℝ) (K:Set Plane) (cv:Convex ℝ K)
    (inc:inCell T K) (sz:bound T d) (n:ℕ) (ht:t∈dyad n T):
    inCell t K ∧ bound t (d*(1/2:ℝ)^n) := by
  induction n generalizing T d with
  | zero=>simp only [dyad,List.mem_singleton] at ht;subst t;simpa using And.intro inc sz
  | succ n ih=>
    obtain ⟨c,hc,ct⟩:=List.mem_flatMap.mp ht
    obtain ⟨ac,bc⟩:=child_control T c d K cv inc sz hc
    convert ih c (d/2) ac bc ct using 2 <;> ring

/-- Two-dimensional stable inner coverage for a genuine arbitrary continuous
material patch. The interior can fold over itself and need not be PL. Only
the original three boundary tracks are constrained. -/
theorem actual_continuous_face_covers_inset (G:Plane→Plane) (A B C:Plane)
    (bd:distinct (A,B,C)) (U:Set Plane) (ou:IsOpen U) (ins:U⊆output (A,B,C))
    (δ:ℝ) (dp:0<δ) (cG:ContinuousOn G (output (A,B,C)))
    (small:∀(a b:Plane),(a,b)∈sides (A,B,C)→∀x∈segment ℝ a b,dist (G x) x<δ)
    (clear:∀z∈U,∀(a b:Plane),(a,b)∈sides (A,B,C)→z∉thickening δ (segment ℝ a b)):
    U⊆G '' (output (A,B,C)) := by
  classical
  let K:=output (A,B,C)
  have cv:Convex ℝ K:=convex_convexHull _ _
  have compact:IsCompact K:=(finite_range ![A,B,C]).isCompact_convexHull ℝ
  have inside:inCell (A,B,C) K:=by
    exact ⟨subset_convexHull ℝ _ ⟨0,rfl⟩,subset_convexHull ℝ _ ⟨1,rfl⟩,subset_convexHull ℝ _ ⟨2,rfl⟩⟩
  let d:=1+dist A B+dist B C+dist C A
  have pd:0<d:=by dsimp [d];positivity
  have diam:bound (A,B,C) d:=by dsimp [bound,d];refine ⟨?_,?_,?_⟩ <;> linarith only [(dist_nonneg : 0≤dist A B),(dist_nonneg : 0≤dist B C),(dist_nonneg : 0≤dist C A)]
  intro z hz
  by_contra miss
  obtain ⟨ε,ep,rim⟩:=Metric.isOpen_iff.mp (compact.image_of_continuousOn cG).isClosed.isOpen_compl z miss
  obtain ⟨η,ηp,separate⟩:=Metric.uniformContinuousOn_iff.mp (compact.uniformContinuousOn_of_continuous cG) ε ep
  obtain ⟨n,nn⟩:=exists_pow_lt_of_lt_one (div_pos ηp pd) (by norm_num : (1/2:ℝ)<1)
  have shr:d*(1/2:ℝ)^n<η:=by rwa [lt_div_iff₀ pd,mul_comm] at nn
  obtain ⟨t,mt,zt⟩:=dyadic_cores_covered G n A B C bd U ou ins δ dp small clear hz
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp mt
  obtain ⟨vin,vs⟩:=dyadic_control _ _ d K cv inside diam n hj
  obtain ⟨pa,pb,pc⟩:=vin;obtain ⟨ab,bc,ca⟩:=vs
  have contained:output (mapFace G j)⊆ball (G j.1) ε:=by
    apply convexHull_min _ (convex_ball _ _)
    intro w hw;obtain ⟨i,rfl⟩:=hw
    fin_cases i
    · exact mem_ball_self ep
    · exact (dist_comm _ _).trans_lt (separate _ pa _ pb (ab.trans_lt shr))
    · exact separate _ pc _ pa (ca.trans_lt shr)
  have close: G j.1∈ball z ε:=by simpa only [Metric.mem_ball,dist_comm] using contained zt
  exact (rim close) ⟨j.1,pa,rfl⟩
end
end OriginalLevelSetRectangleDegree
end

section
namespace OriginalLevelSetRectangleDegree
open OMA.S_mo_395834 Set Metric
noncomputable section
/-- Surjectivity at the origin of a bounded continuous perturbation of the
identity, from the previously proved material triangle degree without any
global embedding or Jordan-curve theorem. -/
theorem bounded_plane_perturbation_has_zero (F:Plane→Plane)(cf:Continuous F)(δ:ℝ)(pd:0<δ)(bounded:∀x,dist (F x) x<δ):
    ∃x,F x=0:=by
  let k:=δ+2
  have kp:0<k:=by dsimp [k];linarith
  let a:Plane:=!₂[-k,-k];let b:Plane:=!₂[3*k,-k];let c:Plane:=!₂[-k,3*k]
  have bd:distinct (a,b,c):=by
    constructor
    · intro e;have h:=congrArg (fun w:Plane=>w 0) e;change -k=3*k at h;linarith
    · constructor
      · intro e;have h:=congrArg (fun w:Plane=>w 0) e;change 3*k= -k at h;linarith
      · intro e;have h:=congrArg (fun w:Plane=>w 1) e;change 3*k= -k at h;linarith
  have signs(x:Plane)(small:‖x‖<k):0<orient a b x ∧ 0<orient b c x ∧ 0<orient c a x:=by
    have q(i:Fin 2):|x i|<k:=(PiLp.norm_apply_le x i).trans_lt small
    obtain ⟨xl,xh⟩:=abs_lt.mp (q 0);obtain ⟨yl,yh⟩:=abs_lt.mp (q 1)
    have U:orient a b x=4*k*(x 1+k):=by change (3*k- -k)*(x 1- -k)-(-k- -k)*(x 0- -k)=_;ring
    have V:orient b c x=4*k*(2*k-x 0-x 1):=by change (-k-3*k)*(x 1- -k)-(3*k- -k)*(x 0-3*k)=_;ring
    have W:orient c a x=4*k*(x 0+k):=by change (-k- -k)*(x 1-3*k)-(-k-3*k)*(x 0- -k)=_;ring
    rw [U,V,W];exact ⟨mul_pos (by positivity) (by linarith),mul_pos (by positivity) (by linarith),mul_pos (by positivity) (by linarith)⟩
  have inside:ball (0:Plane) 1⊆output (a,b,c):=by
    intro x h
    have low:‖x‖<1:=by simpa using mem_ball.mp h
    exact same_sign_in_true_triangle a b c x (Or.inl (signs x (low.trans (by dsimp [k];linarith))))
  have zeroedge(u v w:Plane)(m:w∈segment ℝ u v):orient u v w=0:=by
    obtain ⟨l,m,lp,mp,sum,rfl⟩:=m
    rw [orient_mix _ _ _ _ _ _ sum];unfold orient;ring
  have clear(z:Plane)(hz:z∈ball (0:Plane) 1)(u v:Plane)(side:(u,v)∈sides (a,b,c)):
      z∉thickening δ (segment ℝ u v):=by
    rintro touch
    obtain ⟨w,ws,near⟩:=mem_thickening_iff.mp touch
    have wb:‖w‖<k:=by
      have m:=dist_triangle w z (0:Plane)
      rw [dist_zero_right,dist_comm w z] at m
      have one:=mem_ball.mp hz
      dsimp [k];linarith
    obtain ⟨s,t,p⟩:=signs w wb
    have edge:=zeroedge u v w ws
    simp only [sides,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at side
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith
  obtain ⟨x,_,eq⟩:=actual_continuous_face_covers_inset F a b c bd (ball 0 1) isOpen_ball inside δ pd cf.continuousOn
    (fun _ _ _ w _=>bounded w) clear (mem_ball_self (by norm_num))
  exact ⟨x,eq⟩
end
end OriginalLevelSetRectangleDegree
namespace OriginalLevelSetRectangleDegree
open OMA.S_mo_395834 Set Metric
noncomputable section
def trim01 (x:ℝ):Time:=⟨max 0 (min 1 x),le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
theorem trim_cont:Continuous trim01:=by unfold trim01;fun_prop
def trimSquare(x:Plane):Time×Time:=(trim01 (x 0),trim01 (x 1))
def squarePos (z:Time×Time):Plane:=!₂[z.1.val,z.2.val]
theorem trimSquare_cont:Continuous trimSquare:=by
  apply Continuous.prodMk <;> apply trim_cont.comp <;> fun_prop
theorem squarePos_cont:Continuous squarePos:=by
  unfold squarePos
  change Continuous (fun z:Time×Time=>WithLp.toLp 2 ![z.1.val,z.2.val])
  fun_prop
/-- Rectangle degree with weak face signs. No regularity of level sets,
injectivity, and not even piecewise linearity are required. -/
theorem square_face_signs_have_zero (F:C(Time×Time,Plane))
    (west:∀t,(F (0,t)) 0≤0)(east:∀t,0≤(F (1,t)) 0)
    (south:∀t,(F (t,0)) 1≤0)(north:∀t,0≤(F (t,1)) 1):
    ∃p,F p=0:=by
  let G:=fun x:Plane=>F (trimSquare x)+(x-squarePos (trimSquare x))
  have cg:Continuous G:=F.continuous.comp trimSquare_cont |>.add (continuous_id.sub (squarePos_cont.comp trimSquare_cont))
  have lim:=((isCompact_range (F.continuous.sub squarePos_cont)).isBounded).exists_pos_norm_le
  obtain ⟨B,bp,cap⟩:=lim
  have bound(x:Plane):dist (G x) x<B+1:=by
    have e:G x-x=F (trimSquare x)-squarePos (trimSquare x):=by dsimp [G];abel
    rw [dist_eq_norm,e];exact (cap _ ⟨trimSquare x,rfl⟩).trans_lt (by linarith)
  obtain ⟨x,xe⟩:=bounded_plane_perturbation_has_zero G cg (B+1) (by linarith) bound
  let p:=trimSquare x
  have eq:F p=squarePos p-x:=by
    change F p+(x-squarePos p)=0 at xe
    calc F p=F p+(x-squarePos p)+(squarePos p-x):=by abel
         _ =squarePos p-x:=by rw [xe,zero_add]
  have scalar (v k:ℝ)(e:k=(trim01 v).val-v)(l:trim01 v=0→k≤0)(u:trim01 v=1→0≤k):k=0:=by
    by_cases small:v<0
    · have z:trim01 v=0:=by apply Subtype.ext;change max 0 (min 1 v)=0;rw [min_eq_right (by linarith),max_eq_left small.le]
      have h:=l z;rw [z] at e;change k=0-v at e;linarith
    · by_cases big:1<v
      · have z:trim01 v=1:=by apply Subtype.ext;change max 0 (min 1 v)=1;rw [min_eq_left big.le,max_eq_right (by norm_num)]
        have h:=u z;rw [z] at e;change k=1-v at e;linarith
      · change k=max 0 (min 1 v)-v at e;rw [min_eq_right (by linarith),max_eq_right (by linarith)] at e;linarith
  have pr0:p.1=trim01 (x 0):=rfl
  have pr1:p.2=trim01 (x 1):=rfl
  refine ⟨p,?_⟩;ext i;fin_cases i
  · apply scalar (x 0) ((F p) 0) (congrArg (fun w:Plane=>w 0) eq)
    · intro hi;have e:p=(0,p.2):=Prod.ext (pr0.trans hi) rfl;rw [e];exact west _
    · intro hi;have e:p=(1,p.2):=Prod.ext (pr0.trans hi) rfl;rw [e];exact east _
  · apply scalar (x 1) ((F p) 1) (congrArg (fun w:Plane=>w 1) eq)
    · intro hi;have e:p=(p.1,0):=Prod.ext rfl (pr1.trans hi);rw [e];exact south _
    · intro hi;have e:p=(p.1,1):=Prod.ext rfl (pr1.trans hi);rw [e];exact north _
end
end OriginalLevelSetRectangleDegree
end

section
open OMA.S_mo_395834 OriginalLevelSetRectangleDegree Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

def radialStockCrop(z:ℂ):RawRoundDisk:=
 ⟨(max 1 ‖z‖)⁻¹ • z,by
   have p:0 < max 1 ‖z‖:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
   rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p)]
   rw [←div_eq_inv_mul];exact (div_le_one p).mpr (le_max_right _ _)⟩
theorem radialStockCrop_ct:Continuous radialStockCrop:=by
 unfold radialStockCrop;apply Continuous.subtype_mk
 have h:Continuous (fun z:ℂ=>(max 1 ‖z‖)⁻¹):=(continuous_const.max continuous_norm).inv₀ (fun z:ℂ=>ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) ‖z‖)))
 exact h.smul (continuous_id : Continuous (fun z:ℂ=>z))
theorem radialStockCrop_id(z:ℂ)(m:‖z‖≤1):(radialStockCrop z).val=z:=by
 change (max 1 ‖z‖)⁻¹ • z=z;rw [max_eq_left m,inv_one,one_smul]

/-- Whole raw material disk fixed point, using our existing finite
triangular two-dimensional degree theorem. The radial retraction makes
the deviation of the genuine whole plane test at most one everywhere. -/
theorem every_continuous_self_reading_of_the_true_closed_raw_disk_has_a_fixed_material_label
 (s:C(RawRoundDisk,RawRoundDisk)):∃p,s p=p:=by
 let E:=roundComplexRead
 let p:Plane→RawRoundDisk:=fun x=>radialStockCrop (E.symm x)
 have cp:Continuous p:=radialStockCrop_ct.comp E.symm.continuous
 let F:Plane→Plane:=fun x=>x-E ((s (p x)).val)
 have cf:Continuous F:=continuous_id.sub (E.continuous.comp (continuous_subtype_val.comp (s.continuous.comp cp)))
 have bd(x:Plane):dist (F x) x<2:=by
   rw [dist_eq_norm];change ‖x-E (s (p x)).val-x‖<2
   rw [show x-E (s (p x)).val-x= -E (s (p x)).val by abel,norm_neg,E.norm_map]
   exact (s (p x)).property.trans_lt (by norm_num)
 obtain ⟨x,xe⟩:=bounded_plane_perturbation_has_zero F cf 2 (by norm_num) bd
 have fixed:x=E (s (p x)).val:=sub_eq_zero.mp xe
 have y:E.symm x=(s (p x)).val:=by exact E.symm_apply_eq.mpr fixed
 have yb:‖E.symm x‖≤1:=by rw [y];exact (s (p x)).property
 refine ⟨p x,Subtype.ext ?_⟩
 exact y.symm.trans (radialStockCrop_id _ yb).symm
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

def point (s:ℝ)(n:Circle):ℂ:=(s:ℂ)*(n:ℂ)
def radial (r R t:ℝ):ℝ:=(1-t)*r+t*R

theorem point_norm (s:ℝ)(n:Circle)(hs : 0 ≤ s):‖point s n‖=s:=by
 rw [point,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs,n.norm_coe,mul_one]

/-- Independently of the inner Jordan rim, the actual observed positions on
different positive radial spokes determine both the radius and the direction. -/
theorem point_injective {s t:ℝ}{n m:Circle}(hs:0<s)(ht:0<t)
 (eq:point s n=point t m):s=t ∧ n=m:=by
 have rad:=congrArg norm eq
 rw [point_norm _ _ hs.le,point_norm _ _ ht.le] at rad
 subst t
 refine ⟨rfl,Subtype.ext ?_⟩
 exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne') eq

theorem radial_strict (r R:ℝ)(ord:r<R):StrictMono (radial r R):=by
 intro s t st;dsimp [radial];nlinarith only [mul_pos (sub_pos.mpr st) (sub_pos.mpr ord)]

@[simp] theorem radial_zero (r R:ℝ):radial r R 0=r:=by simp [radial]
@[simp] theorem radial_one (r R:ℝ):radial r R 1=R:=by simp [radial]

/-- At every intermediate label the measured radial point is genuinely
off the entire material photograph and strictly short of the outer circle;
no monotone radial graph structure on the photograph is assumed. -/
theorem exposed_crosscut_interior {K:Set ℂ}{r R t:ℝ}{n:Circle}
 (rp:0<r)(ord:r<R)(t0:0<t)(t1:t<1)
 (last:∀s:ℝ,r<s→point s n∉K):
 point (radial r R t) n ∉ K ∧ ‖point (radial r R t) n‖<R:=by
 have lo:r<radial r R t:=by simpa using radial_strict r R ord t0
 have hi:radial r R t<R:=by simpa using radial_strict r R ord t1
 exact ⟨last _ lo,by rw [point_norm _ _ (rp.trans lo).le];exact hi⟩
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- All integral periods, including backwards turns. -/
theorem marked_turns (N:ℕ)(positive:0<N)(α:ℤ→ℝ)
 (per:∀i,α (i+N)=α i+2*Real.pi)(i m:ℤ):
 α (i+m*N)=α i+m*(2*Real.pi):=by
 let L:=2*Real.pi/N
 have n0:(N:ℝ)≠0:=by exact_mod_cast positive.ne'
 have one:(N:ℝ)*L=2*Real.pi:=by dsimp [L];field_simp
 let e:ℤ→ℝ:=fun i=>α i-i*L
 have fix:Function.Periodic e (N:ℤ):=by
   intro i;dsimp [e];rw [per];push_cast;rw [add_mul,one];ring
 have h:=(fix.int_mul m) i
 change α (i+m*N)-((i+m*N:ℤ):ℝ)*L=α i-i*L at h
 push_cast at h;rw [add_mul,mul_assoc,one] at h;linarith

/-- Two physical angular arcs between successive, strictly ordered material
rim labels cannot meet at any unanticipated place. This includes arbitrary
turns around the angular seam and every pair of nonconsecutive edges. -/
theorem equal_circle_observations_on_two_closed_consecutive_step_intervals_are_on_the_same_sector_or_their_actual_shared_endpoint
 (N:ℕ)(positive:0<N)(α:ℤ→ℝ)(am:StrictMono α)(per:∀i,α (i+N)=α i+2*Real.pi)
 (i j:ℤ)(x y:ℝ)(xi:x∈Icc (α i) (α (i+1)))(yj:y∈Icc (α j) (α (j+1)))
 (eq:Circle.exp x=Circle.exp y):
 ∃m:ℤ,(j+m*N=i ∧ x=y+m*(2*Real.pi)) ∨
 (j+m*N=i+1 ∧ x=α (i+1) ∧ y=α j) ∨ (j+1+m*N=i ∧ x=α i ∧ y=α (j+1)):=by
 obtain ⟨m,turn⟩:=Circle.exp_eq_exp.mp eq
 refine ⟨m,?_⟩
 have lo:α (j+m*N)≤x:=by rw [marked_turns N positive α per,turn];linarith only [yj.1]
 have hi:x≤α (j+1+m*N):=by rw [marked_turns N positive α per,turn];linarith only [yj.2]
 rcases lt_trichotomy i (j+m*N) with left|same|right
 · have inext:i+1≤j+m*N:=by omega
   have h:=am.monotone inext
   have eqA:α (i+1)=α (j+m*N):=le_antisymm h (lo.trans xi.2)
   have ix:=am.injective eqA
   have xx:x=α (i+1):=le_antisymm xi.2 (h.trans lo)
   have yy:y=α j:=by rw [marked_turns N positive α per] at eqA;linarith only [turn,xx,eqA]
   exact Or.inr (Or.inl ⟨ix.symm,xx,yy⟩)
 · exact Or.inl ⟨same.symm,turn⟩
 · have prev : j+1+m*(N:ℤ) ≤ i :=by omega
   have h:=am.monotone prev
   have eqA:α (j+1+m*N)=α i:=le_antisymm h (xi.1.trans hi)
   have xx:x=α i:=le_antisymm (hi.trans h) xi.1
   have yy:y=α (j+1):=by rw [marked_turns N positive α per] at eqA;linarith only [turn,xx,eqA]
   exact Or.inr (Or.inr ⟨am.injective eqA,xx,yy⟩)
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

def periodIndex (N:ℕ)(positive:0<N)(k:ℤ):Fin N:=
 ⟨(k%(N:ℤ)).toNat,by
   have n:0<(N:ℤ):=by exact_mod_cast positive
   exact_mod_cast (show (((k%(N:ℤ)).toNat:ℤ))<N by rw [Int.toNat_of_nonneg (Int.emod_nonneg _ n.ne')];exact Int.emod_lt_of_pos _ n)⟩

theorem periodIndex_val (N:ℕ)(positive:0<N)(k:ℤ):((periodIndex N positive k).val:ℤ)=k%N:=
 Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast positive.ne'))

theorem periodIndex_canonical (N:ℕ)(positive:0<N)(i:Fin N):periodIndex N positive i.val=i:=by
 apply Fin.ext;apply Int.ofNat_inj.mp;rw [periodIndex_val,Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)]

theorem periodIndex_addWhole (N:ℕ)(positive:0<N)(i m:ℤ):periodIndex N positive (i+m*N)=periodIndex N positive i:=by
 apply Fin.ext;apply Int.ofNat_inj.mp;rw [periodIndex_val,periodIndex_val];simp [Int.add_emod,Int.mul_emod]

theorem periodIndex_basis (N:ℕ)(positive:0<N)(k:ℤ):∃m:ℤ,((periodIndex N positive k).val:ℤ)+m*N=k:=by
 refine ⟨k/(N:ℤ),?_⟩;rw [periodIndex_val,mul_comm];exact Int.emod_add_mul_ediv _ _

theorem identical_periodic_camera_sights_have_the_same_finite_direction_mark
 (N:ℕ)(positive:0<N)(γ:ℤ→ℝ)(gm:StrictMono γ)(gp:∀k,γ (k+N)=γ k+2*Real.pi):
 Function.Injective (fun i:Fin N=>Circle.exp (γ i.val)):=by
 intro i j e
 obtain ⟨m,read⟩:=Circle.exp_eq_exp.mp e
 have loc:=gm.injective (read.trans (marked_turns N positive γ gp j.val m).symm)
 have q:=congrArg (periodIndex N positive) loc
 rwa [periodIndex_addWhole,periodIndex_canonical,periodIndex_canonical] at q

theorem three_or_more_directions_supply_a_genuinely_nonincident_axis (N:ℕ)(three:3≤N)(i j:Fin N):
 ∃k:Fin N,k≠i ∧ k≠j:=by
 let a:Fin N:=⟨0,by omega⟩;let b:Fin N:=⟨1,by omega⟩;let c:Fin N:=⟨2,by omega⟩
 by_contra! h
 have A:=h a;have B:=h b;have C:=h c
 change (a≠i→a=j) at A
 change (b≠i→b=j) at B
 change (c≠i→c=j) at C
 by_cases ai:a=i <;> by_cases bi:b=i <;> by_cases ci:c=i <;>
   first | (have e:a=b:=ai.trans bi.symm;have:=congrArg Fin.val e;dsimp [a,b] at this;omega)
         | (have e:a=c:=ai.trans ci.symm;have:=congrArg Fin.val e;dsimp [a,c] at this;omega)
         | (have e:b=c:=bi.trans ci.symm;have:=congrArg Fin.val e;dsimp [b,c] at this;omega)
         | (have e:a=b:=(A ai).trans (B bi).symm;have:=congrArg Fin.val e;dsimp [a,b] at this;omega)
         | (have e:a=c:=(A ai).trans (C ci).symm;have:=congrArg Fin.val e;dsimp [a,c] at this;omega)
         | (have e:b=c:=(B bi).trans (C ci).symm;have:=congrArg Fin.val e;dsimp [b,c] at this;omega)
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

def traced (P Q:ℝ→ℂ)(x:ℝ×ℝ):ℂ:=((1-x.2:ℝ):ℂ)*P x.1+(x.2:ℂ)*Q x.1
def squareRim:Set (ℝ×ℝ):={x|x.1∈Icc 0 1 ∧ x.2∈Icc 0 1 ∧ (x.2=0 ∨ x.2=1 ∨ x.1=0 ∨ x.1=1)}

@[simp] theorem traced_zero (P Q:ℝ→ℂ)(s:ℝ):traced P Q (s,0)=P s:=by simp [traced]
@[simp] theorem traced_one (P Q:ℝ→ℂ)(s:ℝ):traced P Q (s,1)=Q s:=by simp [traced]
theorem traced_continuous {P Q:ℝ→ℂ}(cp:Continuous P)(cq:Continuous Q):Continuous (traced P Q):=by
 unfold traced;fun_prop

/-- Only the measured inner arc, the outer observer arc and their two
genuine straight last-contact channels enter here. The bilinear loft need
NOT be injective in the interior: this theorem is exclusively about its
four physical boundary edges, including each corner and all cross-pairs. -/
theorem camera_arc_and_two_exposed_channels_and_an_outer_comparison_arc_have_one_faithfully_parametrized_common_boundary
 (K:Set ℂ)(P Q:ℝ→ℂ)(r:ℝ→ℝ)(n:ℝ→Circle)(R:ℝ)
 (pi:InjOn P (Icc 0 1))(qi:InjOn Q (Icc 0 1))(ni:InjOn n (Icc 0 1))
 (inside:∀s∈Icc (0:ℝ) 1,P s∈K ∧ ‖P s‖<R)
 (outer:∀s∈Icc (0:ℝ) 1,Q s∉K ∧ ‖Q s‖=R)
 (ends:∀s:ℝ,s=0 ∨ s=1 → 0<r s ∧ r s<R ∧ P s=point (r s) (n s) ∧ Q s=point R (n s) ∧
   ∀u:ℝ,r s<u→point u (n s)∉K):
 InjOn (traced P Q) squareRim:=by
 have sides (s t:ℝ)(v:s=0 ∨ s=1):traced P Q (s,t)=point (radial (r s) R t) (n s):=by
   obtain ⟨_,_,p,q,_⟩:=ends s v
   dsimp [traced];rw [p,q];simp only [point,radial];push_cast;ring
 have test (s t:ℝ)(m:(s,t)∈squareRim):
    (traced P Q (s,t)∈K ↔ t=0) ∧ (‖traced P Q (s,t)‖=R ↔ t=1):=by
   by_cases z:t=0
   · subst t;simp [(inside s m.1).1,(inside s m.1).2.ne]
   by_cases o:t=1
   · subst t;simp [(outer s m.1).1,(outer s m.1).2]
   have side:s=0 ∨ s=1:=(m.2.2.resolve_left z).resolve_left o
   obtain ⟨rp,ord,_,_,last⟩:=ends s side
   have t0:0<t:=lt_of_le_of_ne m.2.1.1 (Ne.symm z)
   have t1:t<1:=lt_of_le_of_ne m.2.1.2 o
   obtain ⟨off,short⟩:=exposed_crosscut_interior rp ord t0 t1 last
   rw [sides _ _ side];simp [off,short.ne,z,o]
 rintro ⟨s,t⟩ m ⟨v,u⟩ k eq
 have T:=test s t m;have U:=test v u k
 have zero : t=0 ↔ u=0:=by rw [←T.1,←U.1,eq]
 have one : t=1 ↔ u=1:=by rw [←T.2,←U.2,eq]
 by_cases z:t=0
 · have Z:=zero.mp z;subst t;subst u
   exact Prod.ext (pi m.1 k.1 (by simpa using eq)) rfl
 by_cases o:t=1
 · have O:=one.mp o;subst t;subst u
   exact Prod.ext (qi m.1 k.1 (by simpa using eq)) rfl
 have side:s=0 ∨ s=1:=(m.2.2.resolve_left z).resolve_left o
 have side':v=0 ∨ v=1:=(k.2.2.resolve_left (fun h=>z (zero.mpr h))).resolve_left (fun h=>o (one.mpr h))
 have pos (s t:ℝ)(sv:s=0 ∨ s=1)(tn:0≤t):0<radial (r s) R t:=by
   obtain ⟨rp,ord,_,_,_⟩:=ends s sv
   exact rp.trans_le (by simpa using (radial_strict (r s) R ord).monotone tn)
 rw [sides _ _ side,sides _ _ side'] at eq
 obtain ⟨radius,direction⟩:=point_injective (pos s t side m.2.1.1) (pos v u side' k.2.1.1) eq
 have sv:s=v:=ni m.1 k.1 direction
 subst v
 exact Prod.ext rfl ((radial_strict (r s) R (ends s side).2.1).injective radius)
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

def labelAt (a b s:ℝ):RawRoundDisk:=
 ⟨Circle.exp (a+s*(b-a)),(Circle.exp _).norm_coe.le⟩
def sight (a b s:ℝ):Circle:=Circle.exp (a+s*(b-a))

theorem sight_faithful (a b:ℝ)(ord:a<b)(short:b-a<2*Real.pi):
 InjOn (sight a b) (Icc 0 1):=by
 have mem(s:ℝ)(m:s∈Icc (0:ℝ) 1):a+s*(b-a)∈Icc a b:=by
   constructor
   · linarith only [mul_nonneg m.1 (sub_nonneg.mpr ord.le)]
   · nlinarith only [mul_nonneg (sub_nonneg.mpr m.2) (sub_nonneg.mpr ord.le)]
 intro s ms t mt eq
 have k:=Circle.exp_injOn_Icc short (mem s ms) (mem t mt) eq
 have k':s*(b-a)=t*(b-a):=add_left_cancel k
 exact mul_right_cancel₀ (sub_ne_zero.mpr ord.ne') k'

/-- The measured source arc is allowed to backtrack in polar angle.
The only straight segments installed are the two exterior rays beginning
at their *last* contact with the actual disk and ending on the common
observation circle. No smallness, embedding or filling of the loft's
interior is asserted or used here. -/
theorem one_horizontal_chamber_of_any_original_disk_camera_has_a_faithful_four_edge_boundary_from_two_outmost_observed_marks_alone
 (w:C(RawRoundDisk,ℂ))(faithful:Function.Injective w)(a b c d R u v:ℝ)
 (ab:a<b)(cd:c<d)(abShort:b-a<2*Real.pi)(cdShort:d-c<2*Real.pi)
 (rp:0<u)(sp:0<v)(ub:u<R)(vb:v<R)(size:∀p,‖w p‖<R)
 (first:w (labelAt a b 0)=point u (sight c d 0))
 (second:w (labelAt a b 1)=point v (sight c d 1))
 (outA:∀r:ℝ,u<r→point r (sight c d 0)∉range w)
 (outB:∀r:ℝ,v<r→point r (sight c d 1)∉range w):
 let F:=traced (fun s=>w (labelAt a b s)) (fun s=>point R (sight c d s))
 Continuous F ∧ InjOn F squareRim:=by
 intro F
 let P:ℝ→ℂ:=fun s=>w (labelAt a b s)
 let n:=sight c d;let Q:ℝ→ℂ:=fun s=>point R (n s)
 let r:ℝ→ℝ:=fun s=>if s=0 then u else v
 have nr:0<R:=rp.trans ub
 have cp:Continuous P:=w.continuous.comp (((continuous_subtype_val.comp Circle.exp.continuous).comp (continuous_const.add (continuous_id.mul_const _))).subtype_mk _)
 have cq:Continuous Q:=continuous_const.mul ((continuous_subtype_val.comp Circle.exp.continuous).comp (continuous_const.add (continuous_id.mul_const _)))
 refine ⟨traced_continuous cp cq,camera_arc_and_two_exposed_channels_and_an_outer_comparison_arc_have_one_faithfully_parametrized_common_boundary (range w) P Q r n R ?_ ?_ (sight_faithful c d cd cdShort) ?_ ?_ ?_⟩
 · intro s ms t mt eq
   have rad:=congrArg (fun p:RawRoundDisk=>p.val) (faithful eq)
   exact sight_faithful a b ab abShort ms mt (Subtype.ext rad)
 · intro s ms t mt eq
   exact sight_faithful c d cd cdShort ms mt (point_injective nr nr eq).2
 · intro s _;exact ⟨mem_range_self _,size _⟩
 · intro s _
   have obs:‖Q s‖=R:=point_norm R (n s) nr.le
   refine ⟨?_,obs⟩;rintro ⟨p,hp⟩
   have h:=size p;rw [hp,obs] at h;exact h.false
 · intro s h;rcases h with z|o
   · subst s;change 0<r 0 ∧ r 0<R ∧ P 0=point (r 0) (n 0) ∧ Q 0=point R (n 0) ∧ _;simp only [r,if_true];exact ⟨rp,ub,first,rfl,outA⟩
   · subst s;change 0<r 1 ∧ r 1<R ∧ P 1=point (r 1) (n 1) ∧ Q 1=point R (n 1) ∧ _;simp only [r,one_ne_zero,if_false];exact ⟨sp,vb,second,rfl,outB⟩
end
end GenuineControlledDiskTaming.MeshCrosscut
end

end A3ControlledPlanarChild

namespace A3ControlledPlanarChild
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- A marked vertex of any true periodic circular subdivision cannot be
strictly between consecutive vertices, including across the cyclic seam. -/
theorem equal_circle_observations_of_a_mark_and_one_consecutive_arc_are_necessarily_endpoints_modulo_the_full_period
 (N:ℕ)(positive:0<N)(α:ℤ→ℝ)(am:StrictMono α)(per:∀i,α (i+N)=α i+2*Real.pi)
 (k i:ℤ)(x:ℝ)(between:x∈Icc (α i) (α (i+1)))(eq:Circle.exp x=Circle.exp (α k)):
 ∃m:ℤ,k+m*N=i ∨ k+m*N=i+1:=by
 obtain ⟨m,turn⟩:=Circle.exp_eq_exp.mp eq
 have xx:x=α (k+m*N):=turn.trans (marked_turns N positive α per k m).symm
 rw [xx] at between
 have lo:i≤k+m*N:=am.le_iff_le.mp between.1
 have hi : k + m*(N:ℤ) ≤ i+1:=am.le_iff_le.mp between.2
 refine ⟨m,?_⟩;omega

/-- The measured source arc may fold back visually; this exclusion uses
faithfulness on the original labels, not angular monotonicity of the image. -/
theorem a_true_nonincident_spoke_starts_and_ends_off_both_intended_observed_arcs
 (N:ℕ)(positive:0<N)(α β:ℤ→ℝ)(am:StrictMono α)(bm:StrictMono β)
 (ap:∀i,α (i+N)=α i+2*Real.pi)(bp:∀i,β (i+N)=β i+2*Real.pi)
 (w:C(RawRoundDisk,ℂ))(wi:Function.Injective w)(R r:ℝ)(rp:0<R)
 (i k:ℤ)(away:∀m:ℤ,k+m*N≠i ∧ k+m*N≠i+1)
 (hit:w ⟨Circle.exp (α k),(Circle.exp _).norm_coe.le⟩=point r (Circle.exp (β k))):
 point r (Circle.exp (β k))∉(fun s=>w (labelAt (α i) (α (i+1)) s)) '' Icc (0:ℝ) 1 ∧
 point R (Circle.exp (β k))∉(fun s=>point R (sight (β i) (β (i+1)) s)) '' Icc (0:ℝ) 1:=by
 have interp {a b s:ℝ}(ord:a≤b)(ss:s∈Icc (0:ℝ) 1):a+s*(b-a)∈Icc a b:=by
   constructor
   · linarith only [mul_nonneg ss.1 (sub_nonneg.mpr ord)]
   · nlinarith only [mul_nonneg (sub_nonneg.mpr ss.2) (sub_nonneg.mpr ord)]
 have no (m:ℤ)(p:k+m*N=i ∨ k+m*N=i+1):False:=p.elim (away m).1 (away m).2
 constructor
 · rintro ⟨s,ss,e⟩
   have q:=wi (e.trans hit.symm)
   have se:Circle.exp (α i+s*(α (i+1)-α i))=Circle.exp (α k):=by
     apply Subtype.ext
     exact congrArg (fun p:RawRoundDisk=>p.val) q
   obtain ⟨m,h⟩:=equal_circle_observations_of_a_mark_and_one_consecutive_arc_are_necessarily_endpoints_modulo_the_full_period N positive α am ap k i _ (interp (am.monotone (by omega)) ss) se
   exact no m h
 · rintro ⟨s,ss,e⟩
   obtain ⟨_,se⟩:=point_injective rp rp e
   obtain ⟨m,h⟩:=equal_circle_observations_of_a_mark_and_one_consecutive_arc_are_necessarily_endpoints_modulo_the_full_period N positive β bm bp k i _ (interp (bm.monotone (by omega)) ss) se
   exact no m h
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- Deleting an arbitrary collection of photographed perimeter marks,
even a wildly disconnected set, cannot separate the photographed disk.
The open raw material stays intact and dense. -/
theorem arbitrary_deletions_only_on_the_original_rim_leave_the_entire_actual_injective_material_image_connected
 (w:C(RawRoundDisk,ℂ))(wi:Function.Injective w)(B:Set ℂ)
 (only:B⊆w '' {p:RawRoundDisk|‖p.val‖=1}):IsPreconnected (range w \ B):=by
 let W:ℂ→ℂ:=fun z=>w (radialStockCrop z)
 have cw:Continuous W:=w.continuous.comp radialStockCrop_ct
 let I:=ball (0:ℂ) 1
 have con:IsPreconnected (W '' I):=(convex_ball (0:ℂ) 1).isPreconnected.image W cw.continuousOn
 apply con.subset_closure
 · rintro _ ⟨z,hz,rfl⟩
   refine ⟨mem_range_self (radialStockCrop z),?_⟩
   obtain inn:‖z‖<1:=by simpa only [I,Metric.mem_ball,dist_zero_right] using hz
   rintro bad;obtain ⟨p,hp,eq⟩:=only bad
   have e:p=radialStockCrop z:=wi eq
   have h:‖z‖=1:=by change ‖p.val‖=1 at hp;rw [e,radialStockCrop_id z inn.le] at hp;exact hp
   exact inn.ne h
 · rintro _ ⟨⟨p,rfl⟩,_⟩
   apply image_closure_subset_closure_image cw
   refine ⟨p.val,?_,?_⟩
   · rw [show I=ball (0:ℂ) 1 from rfl,closure_ball (0:ℂ) one_ne_zero,Metric.mem_closedBall,dist_zero_right];exact p.property
   · apply congrArg w;exact Subtype.ext (radialStockCrop_id _ p.property)

theorem arbitrary_deletions_only_on_the_outer_observer_circle_leave_the_unbounded_exterior_room_connected
 (R:ℝ)(rp:0<R)(B:Set ℂ)(only:B⊆sphere 0 R):IsPreconnected ((ball (0:ℂ) R)ᶜ \ B):=by
 let f:ℝ×Circle→ℂ:=fun v=>point v.1 v.2
 have fc:Continuous f:=((Complex.continuous_ofReal.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
 let D: Set (ℝ×Circle):=Ioi R ×ˢ univ
 have dc:IsPreconnected D:=isPreconnected_Ioi.prod isPreconnected_univ
 have im:f '' D=(closedBall (0:ℂ) R)ᶜ:=by
   ext z;constructor
   · rintro ⟨⟨s,n⟩,m,rfl⟩
     have rs:R<s:=m.1;change point s n∉closedBall (0:ℂ) R
     rw [Metric.mem_closedBall,dist_zero_right,point_norm _ _ (rp.trans rs).le];exact not_le.mpr rs
   · intro hz
     have rs:R<‖z‖:=by simpa only [mem_compl_iff,Metric.mem_closedBall,dist_zero_right,not_le] using hz
     refine ⟨(‖z‖,Circle.exp (Complex.arg z)),⟨rs,mem_univ _⟩,?_⟩
     exact Complex.norm_mul_exp_arg_mul_I z
 have ex:=dc.image f fc.continuousOn;rw [im] at ex
 apply ex.subset_closure
 · intro z hz;change z∉closedBall (0:ℂ) R at hz
   exact ⟨fun h=>hz (ball_subset_closedBall h),fun h=>hz (sphere_subset_closedBall (only h))⟩
 · intro z hz
   rw [closure_compl,interior_closedBall (0:ℂ) rp.ne'];exact hz.1
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- Each real nonincident spoke touches the remaining photographed
material. One of them also joins the outer observer region. The two
incident spokes may simply vanish in the deleted four-edge rim. No
connectivity of an unknown filled chamber is assumed. -/
theorem one_surviving_uncut_spoke_joins_the_measured_disk_and_exterior_into_a_preconnected_network_after_deleting_a_whole_intended_cell_outline
 {X I:Type*}[TopologicalSpace X](K E B:Set X)(T:I→Set X)
 (kc:IsPreconnected (K \ B))(ec:IsPreconnected (E \ B))
 (edges:∀i,T i⊆B ∨ (Disjoint (T i) B ∧ IsPreconnected (T i) ∧ ((K \ B)∩T i).Nonempty))
 (one:∃j,Disjoint (T j) B ∧ IsPreconnected (T j) ∧ ((K \ B)∩T j).Nonempty ∧ ((E \ B)∩T j).Nonempty):
 IsPreconnected ((K∪E∪⋃i,T i) \ B):=by
 classical
 obtain ⟨j,jdis,jc,anchor,outer⟩:=one
 let A:=(K \ B)∪T j∪(E \ B)
 have ca:IsPreconnected A:=by
   obtain ⟨z,ex,ez⟩:=outer
   exact (kc.union' anchor jc).union z (Or.inr ez) ex ec
 let S:=fun i:I=>A∪(T i \ B)
 have good(i:I):IsPreconnected (S i):=by
   rcases edges i with killed|⟨dis,pc,h⟩
   · have emp:T i \ B=∅:=Set.sdiff_eq_empty.mpr killed
     simpa only [S,emp,union_empty] using ca
   · have same:T i \ B=T i:=by ext z;constructor;exact fun h=>h.1;exact fun h=>⟨h,Set.disjoint_left.mp dis h⟩
     obtain ⟨x,m,n⟩:=h
     change IsPreconnected (A∪(T i \ B));rw [same];exact ca.union x (Or.inl (Or.inl m)) n pc
 obtain ⟨x,kx,_⟩:=anchor
 have total:IsPreconnected (⋃i,S i):=isPreconnected_iUnion ⟨x,mem_iInter.mpr (fun _=>Or.inl (Or.inl (Or.inl kx)))⟩ good
 have eq:(⋃i,S i)=((K∪E∪⋃i,T i) \ B):=by
   ext y;constructor
   · intro m;obtain ⟨i,((kk|jj)|ee)|tt⟩:=mem_iUnion.mp m
     · exact ⟨Or.inl (Or.inl kk.1),kk.2⟩
     · exact ⟨Or.inr (mem_iUnion.mpr ⟨j,jj⟩),fun b=>Set.disjoint_left.mp jdis jj b⟩
     · exact ⟨Or.inl (Or.inr ee.1),ee.2⟩
     · exact ⟨Or.inr (mem_iUnion.mpr ⟨i,tt.1⟩),tt.2⟩
   · rintro ⟨(kk|ee)|ss,n⟩
     · exact mem_iUnion.mpr ⟨j,Or.inl (Or.inl (Or.inl ⟨kk,n⟩))⟩
     · exact mem_iUnion.mpr ⟨j,Or.inl (Or.inr ⟨ee,n⟩)⟩
     · obtain ⟨i,h⟩:=mem_iUnion.mp ss;exact mem_iUnion.mpr ⟨i,Or.inr ⟨h,n⟩⟩
 rw [←eq];exact total
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- A measured n-ray disk cell cannot enclose any unrelated edge or material
even if its photographed material rim backtracks. The only ordering facts
requested say that a nonincident tip is not on either selected rim arc.
No interior chart or global Jordan filling is part of the assumptions. -/
theorem every_observed_nonincident_spoke_and_both_material_regions_stay_on_one_side_of_a_true_four_edge_outline
 {I:Type*}(w:C(RawRoundDisk,ℂ))(wi:Function.Injective w)(R:ℝ)(rp:0<R)
 (inner:∀p:RawRoundDisk,‖w p‖<R)(n:I→Circle)(axes:Function.Injective n)
 (r:I→ℝ)(pos:∀k,0<r k)(gap:∀k,r k<R)
 (tips:∀k,point (r k) (n k)∈w '' {p:RawRoundDisk|‖p.val‖=1})
 (last:∀k t,r k<t→point t (n k)∉range w)
 (i j:I)(third:∃k,k≠i ∧ k≠j)(A O:Set ℂ)
 (am:A⊆w '' {p:RawRoundDisk|‖p.val‖=1})(om:O⊆sphere 0 R)
 (noninc:∀k,k≠i→k≠j→point (r k) (n k)∉A ∧ point R (n k)∉O):
 let T:=fun k=>((fun t=>point t (n k)) '' Icc (r k) R)
 let B:=((A∪O)∪T i)∪T j
 IsPreconnected ((range w∪(ball (0:ℂ) R)ᶜ∪⋃k,T k) \ B):=by
 classical
 intro T B
 let K:Set ℂ:=range w
 let E:Set ℂ:=(ball (0:ℂ) R)ᶜ
 have inK {x:ℂ}(hx:x∈K):‖x‖<R:=by obtain ⟨p,rfl⟩:=hx;exact inner p
 have ao:A⊆K:=by intro x h;obtain ⟨p,_,rfl⟩:=am h;exact mem_range_self p
 have oo {x:ℂ}(hx:x∈O):‖x‖=R:=mem_sphere_zero_iff_norm.mp (om hx)
 have outer {x:ℂ}(hx:x∈E):R≤‖x‖:=by simpa only [E,mem_compl_iff,mem_ball,dist_zero_right,not_lt] using hx
 have both k : point (r k) (n k)∈K ∧ point R (n k)∈E:=by
   constructor
   · obtain ⟨p,_,eq⟩:=tips k;exact ⟨p,eq⟩
   · change point R (n k)∉ball _ R;rw [mem_ball,dist_zero_right,point_norm _ _ rp.le];exact lt_irrefl _
 have first {x:ℂ}{k:I}(xt:x∈T k)(xk:x∈K):x=point (r k) (n k):=by
   obtain ⟨t,tm,rfl⟩:=xt;rcases tm.1.eq_or_lt with h|h
   · rw [h]
   · exact (last k t h xk).elim
 have finalPt {x:ℂ}{k:I}(xt:x∈T k)(xe:x∈E):x=point R (n k):=by
   obtain ⟨t,tm,rfl⟩:=xt;have h:=outer xe;rw [point_norm _ _ ((pos k).le.trans tm.1)] at h
   rw [le_antisymm tm.2 h]
 have dirs {x:ℂ}{k m:I}(h:x∈T k)(g:x∈T m):k=m:=by
   obtain ⟨t,ht,eq⟩:=h;obtain ⟨s,hs,eq'⟩:=g
   exact axes (point_injective ((pos k).trans_le ht.1) ((pos m).trans_le hs.1) (eq.trans eq'.symm)).2
 have kb:K∩B⊆w '' {p:RawRoundDisk|‖p.val‖=1}:=by
   rintro x ⟨xk,((a|o)|i')|j'⟩
   · exact am a
   · exact ((inK xk).ne (oo o)).elim
   · rw [first i' xk];exact tips _
   · rw [first j' xk];exact tips _
 have eb:E∩B⊆sphere (0:ℂ) R:=by
   rintro x ⟨xe,((a|o)|i')|j'⟩
   · exact (not_lt.mpr (outer xe) (inK (ao a))).elim
   · exact om o
   · rw [finalPt i' xe,mem_sphere_zero_iff_norm,point_norm _ _ rp.le]
   · rw [finalPt j' xe,mem_sphere_zero_iff_norm,point_norm _ _ rp.le]
 have trim (C:Set ℂ):C \ (C∩B)=C \ B:=by ext x;by_cases h:x∈C <;> simp [h]
 have kc:=arbitrary_deletions_only_on_the_original_rim_leave_the_entire_actual_injective_material_image_connected w wi (K∩B) kb
 change IsPreconnected (K \ (K∩B)) at kc;rw [trim] at kc
 have ec:=arbitrary_deletions_only_on_the_outer_observer_circle_leave_the_unbounded_exterior_room_connected R rp (E∩B) eb
 change IsPreconnected (E \ (E∩B)) at ec;rw [trim] at ec
 have good (k:I)(ni:k≠i)(nj:k≠j): Disjoint (T k) B ∧ IsPreconnected (T k) ∧ ((K \ B)∩T k).Nonempty ∧ ((E \ B)∩T k).Nonempty:=by
   have dis:Disjoint (T k) B:=by
     apply Set.disjoint_left.mpr
     rintro x xt (((a|o)|ti)|tj)
     · exact (noninc k ni nj).1 ((first xt (ao a)) ▸ a)
     · have xe:x∈E:=by change x∉ball _ R;rw [mem_ball,dist_zero_right,oo o];exact lt_irrefl _
       exact (noninc k ni nj).2 ((finalPt xt xe) ▸ o)
     · exact ni (dirs xt ti)
     · exact nj (dirs xt tj)
   have cv:Continuous (fun t:ℝ=>point t (n k)):=Complex.continuous_ofReal.mul continuous_const
   have ct:IsPreconnected (T k):=isPreconnected_Icc.image _ cv.continuousOn
   have lt':point (r k) (n k)∈T k:=mem_image_of_mem _ ⟨le_rfl,(gap k).le⟩
   have rt:point R (n k)∈T k:=mem_image_of_mem _ ⟨(gap k).le,le_rfl⟩
   exact ⟨dis,ct,⟨_,⟨(both k).1,Set.disjoint_left.mp dis lt'⟩,lt'⟩,⟨_,⟨(both k).2,Set.disjoint_left.mp dis rt⟩,rt⟩⟩
 apply one_surviving_uncut_spoke_joins_the_measured_disk_and_exterior_into_a_preconnected_network_after_deleting_a_whole_intended_cell_outline K E B T kc ec
 · intro k;by_cases ki:k=i
   · subst k;exact Or.inl (fun _ x=>Or.inl (Or.inr x))
   by_cases kj:k=j
   · subst k;exact Or.inl (fun _ x=>Or.inr x)
   obtain ⟨dd,cc,hh,_⟩:=good k ki kj;exact Or.inr ⟨dd,cc,hh⟩
 · obtain ⟨k,ki,kj⟩:=third;exact ⟨k,good k ki kj⟩
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

theorem interpolate_radius_fills_closed_channel (u R:ℝ)(ur:u<R):
 radial u R '' Icc (0:ℝ) 1=Icc u R:=by
 ext s;constructor
 · rintro ⟨t,m,rfl⟩
   exact ⟨by simpa using (radial_strict u R ur).monotone m.1,
     by simpa using (radial_strict u R ur).monotone m.2⟩
 · intro h
   let t:=(s-u)/(R-u);have pos:0<R-u:=sub_pos.mpr ur
   have tn:0≤t:=div_nonneg (sub_nonneg.mpr h.1) pos.le
   have tp:t≤1:=by apply (div_le_iff₀ pos).mpr;linarith [h.2]
   refine ⟨t,⟨tn,tp⟩,?_⟩;dsimp [radial,t];field_simp;ring

/-- This equality identifies the full image of the parametrized perimeter
as a physical set, including all interior points of each of the two straight
outer rays; no parameterization of the chamber interior has been used. -/
theorem full_four_sided_rim_is_exactly_the_two_measured_curves_and_two_closed_physical_spokes
 (P Q:ℝ→ℂ)(u v R:ℝ)(n m:Circle)(ur:u<R)(vr:v<R)
 (a:P 0=point u n)(b:P 1=point v m)(c:Q 0=point R n)(d:Q 1=point R m):
 traced P Q '' squareRim=
 ((P '' Icc 0 1 ∪ Q '' Icc 0 1) ∪ ((fun t=>point t n) '' Icc u R)) ∪
 ((fun t=>point t m) '' Icc v R):=by
 have sa(t:ℝ):traced P Q (0,t)=point (radial u R t) n:=by
   dsimp [traced];rw [a,c];simp only [point,radial];push_cast;ring
 have sb(t:ℝ):traced P Q (1,t)=point (radial v R t) m:=by
   dsimp [traced];rw [b,d];simp only [point,radial];push_cast;ring
 have iu:=interpolate_radius_fills_closed_channel u R ur
 have iv:=interpolate_radius_fills_closed_channel v R vr
 ext z;constructor
 · rintro ⟨⟨s,t⟩,h,rfl⟩
   rcases h.2.2 with z|o|z|o
   · change t=0 at z;subst t;rw [traced_zero];exact Or.inl (Or.inl (Or.inl ⟨s,h.1,rfl⟩))
   · change t=1 at o;subst t;rw [traced_one];exact Or.inl (Or.inl (Or.inr ⟨s,h.1,rfl⟩))
   · change s=0 at z;subst s;rw [sa];exact Or.inl (Or.inr ⟨radial u R t,iu ▸ mem_image_of_mem _ h.2.1,rfl⟩)
   · change s=1 at o;subst s;rw [sb];exact Or.inr ⟨radial v R t,iv ▸ mem_image_of_mem _ h.2.1,rfl⟩
 · rintro (((⟨s,h,rfl⟩|⟨s,h,rfl⟩)|⟨k,h,rfl⟩)|⟨k,h,rfl⟩)
   · exact ⟨(s,0),⟨h,⟨le_rfl,zero_le_one⟩,Or.inl rfl⟩,traced_zero _ _ _⟩
   · exact ⟨(s,1),⟨h,⟨zero_le_one,le_rfl⟩,Or.inr (Or.inl rfl)⟩,traced_one _ _ _⟩
   · obtain ⟨t,th,eq⟩:=iu.symm ▸ h;subst k
     exact ⟨(0,t),⟨⟨le_rfl,zero_le_one⟩,th,Or.inr (Or.inr (Or.inl rfl))⟩,sa t⟩
   · obtain ⟨t,th,eq⟩:=iv.symm ▸ h;subst k
     exact ⟨(1,t),⟨⟨zero_le_one,le_rfl⟩,th,Or.inr (Or.inr (Or.inr rfl))⟩,sb t⟩
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- Integrated deletion theorem on the actual finite graph. All the inner
arcs come from the same material reading and every spoke is a last exit.
There is no cell-interior filling assumption, and the edge with last mark
N-1 is treated just like the other cells. -/
theorem every_exact_four_edge_chamber_of_the_finite_last_exit_camera_graph_has_an_exposed_connected_exterior_network
 (N:ℕ)(three:3≤N)(α β r:ℤ→ℝ)(am:StrictMono α)(bm:StrictMono β)
 (ap:∀k,α (k+N)=α k+2*Real.pi)(bp:∀k,β (k+N)=β k+2*Real.pi)
 (rr:∀k,r (k+N)=r k)(R:ℝ)(pR:0<R)
 (w:C(RawRoundDisk,ℂ))(wi:Function.Injective w)(size:∀p,‖w p‖<R)
 (pos:∀k,0<r k)(gap:∀k,r k<R)
 (hit:∀k,w ⟨Circle.exp (α k),(Circle.exp _).norm_coe.le⟩=point (r k) (Circle.exp (β k)))
 (endray:∀k t,r k<t→point t (Circle.exp (β k))∉range w):
 let ray(k:Fin N):=((fun t=>point t (Circle.exp (β k.val))) '' Icc (r k.val) R)
 let net:=range w∪(ball (0:ℂ) R)ᶜ∪⋃k,ray k
 ∀i:Fin N,
 let k:ℤ:=i.val
 let P:=fun s=>w (labelAt (α k) (α (k+1)) s)
 let Q:=fun s=>point R (sight (β k) (β (k+1)) s)
 IsPreconnected (net \ (traced P Q '' squareRim)):=by
 intro ray net i k P Q
 let p:0<N:=by omega
 let j:=periodIndex N p (k+1)
 obtain ⟨m,turn⟩:=periodIndex_basis N p (k+1)
 change (j.val:ℤ)+m*N=k+1 at turn
 have periodR:Function.Periodic r (N:ℤ):=rr
 have rs:r (k+1)=r j.val:=by rw [←turn];exact (periodR.int_mul m) j.val
 have bs:Circle.exp (β (k+1))=Circle.exp (β j.val):=by
   rw [←turn,marked_turns N p β bp]
   exact Circle.exp_eq_exp.mpr ⟨m,rfl⟩
 let A:=P '' Icc 0 1;let O:=Q '' Icc 0 1
 have aa:A⊆w '' {x:RawRoundDisk|‖x.val‖=1}:=by
   rintro _ ⟨s,_,rfl⟩;exact ⟨labelAt _ _ s,(Circle.exp _).norm_coe,rfl⟩
 have oo:O⊆sphere 0 R:=by rintro _ ⟨s,_,rfl⟩;exact mem_sphere_zero_iff_norm.mpr (point_norm _ _ pR.le)
 have axes:=identical_periodic_camera_sights_have_the_same_finite_direction_mark N p β bm bp
 have noninc(k':Fin N)(a:k'≠i)(b:k'≠j):
   point (r k'.val) (Circle.exp (β k'.val))∉A ∧ point R (Circle.exp (β k'.val))∉O:=by
   apply a_true_nonincident_spoke_starts_and_ends_off_both_intended_observed_arcs N p α β am bm ap bp w wi R _ pR k k'.val
   · intro l;constructor
     · intro h
       have q:=congrArg (periodIndex N p) h
       rw [periodIndex_addWhole,periodIndex_canonical] at q
       exact a (q.trans (periodIndex_canonical N p i))
     · intro h
       have q:=congrArg (periodIndex N p) h
       rw [periodIndex_addWhole,periodIndex_canonical] at q;exact b q
   · exact hit _
 have connected:=every_observed_nonincident_spoke_and_both_material_regions_stay_on_one_side_of_a_true_four_edge_outline w wi R pR size _ axes (fun t:Fin N=>r t.val) (fun t=>pos _) (fun t=>gap _) (fun t=>⟨⟨Circle.exp (α t.val),(Circle.exp _).norm_coe.le⟩,(Circle.exp _).norm_coe,hit _⟩) (fun t=>endray _) i j (three_or_more_directions_supply_a_genuinely_nonincident_axis N three i j) A O aa oo noninc
 have id(x y:ℝ):x+1*(y-x)=y:=by ring
 have hA:P 0=point (r k) (Circle.exp (β k)):=by simpa [P,labelAt] using hit k
 have hB:P 1=point (r (k+1)) (Circle.exp (β (k+1))):=by simpa only [P,labelAt,id] using hit (k+1)
 have hC:Q 0=point R (Circle.exp (β k)):=by simp [Q,sight]
 have hD:Q 1=point R (Circle.exp (β (k+1))):=by simp only [Q,sight,id]
 rw [full_four_sided_rim_is_exactly_the_two_measured_curves_and_two_closed_physical_spokes P Q _ _ R _ _ (gap k) (gap (k+1)) hA hB hC hD,rs,bs]
 exact connected
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- On the outer observer circle the genuine traced outline contains exactly
its intended closed angular arc. Inner silhouette need not be star-shaped,
and the two straight endpoint rays are not assumed disjoint here. -/
theorem the_outer_wall_reads_the_exact_angular_interval_from_the_whole_physical_chamber_rim
 (P:ℝ→ℂ)(a b R u v:ℝ)(ab:a<b)(pR:0<R)(pu:0<u)(pv:0<v)(ur:u<R)(vr:v<R)
 (first:P 0=point u (Circle.exp a))(last:P 1=point v (Circle.exp b))
 (inner:∀s∈Icc (0:ℝ) 1,‖P s‖<R):
 let Q:=fun s=>point R (sight a b s)
 ∀z:ℂ,‖z‖=R→(z∈traced P Q '' squareRim ↔ ∃y∈Icc a b,z=point R (Circle.exp y)):=by
 intro Q z zz
 have id(x y:ℝ):x+1*(y-x)=y:=by ring
 have eq:=full_four_sided_rim_is_exactly_the_two_measured_curves_and_two_closed_physical_spokes P Q u v R (Circle.exp a) (Circle.exp b) ur vr first last (by simp [Q,sight]) (by simp only [Q,sight,id])
 rw [eq]
 constructor
 · rintro (((⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)|⟨t,tm,rfl⟩)|⟨t,tm,rfl⟩)
   · exact ((inner s hs).ne zz).elim
   · refine ⟨a+s*(b-a),⟨?_,?_⟩,rfl⟩
     · linarith only [mul_nonneg hs.1 (sub_nonneg.mpr ab.le)]
     · nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ab.le)]
   · rw [point_norm _ _ (pu.le.trans tm.1)] at zz
     exact ⟨a,⟨le_rfl,ab.le⟩,by rw [zz]⟩
   · rw [point_norm _ _ (pv.le.trans tm.1)] at zz
     exact ⟨b,⟨ab.le,le_rfl⟩,by rw [zz]⟩
 · rintro ⟨y,hy,rfl⟩
   let s:=(y-a)/(b-a);have den:0<b-a:=sub_pos.mpr ab
   have sm:s∈Icc (0:ℝ) 1:=⟨div_nonneg (sub_nonneg.mpr hy.1) den.le,(div_le_iff₀ den).mpr (by linarith [hy.2])⟩
   refine Or.inl (Or.inl (Or.inr ⟨s,sm,?_⟩))
   have truepos:a+s*(b-a)=y:=by dsimp [s];field_simp;ring
   simp only [Q,sight,truepos]
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/Defs.lean line 81
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology unitInterval Graph
universe u v w

noncomputable def componentsIn {S : Type u} [TopologicalSpace S] (F : Set S) : Set (Set S) :=
  (connectedComponentIn F) '' F

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/TopologyStatements.lean line 80
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology
universe u

def IsJordanSplit {S : Type u} [TopologicalSpace S] (F A B : Set S) : Prop :=
  A ≠ B ∧ componentsIn (univ \ F) = {A, B} ∧ frontier A = F ∧ frontier B = F

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/PlaneLog.lean line 30
namespace OMA.PlanarSchoenfliesSource

open Set Topology Complex


universe u

/-- The function `f` has a continuous logarithm on the set `X`. -/
def HasLogOn {T : Type u} [TopologicalSpace T] (X : Set T) (f : T → ℂ) : Prop :=
  ∃ g : T → ℂ, ContinuousOn g X ∧ ∀ x ∈ X, f x = exp (g x)

section Basic

variable {T : Type u} [TopologicalSpace T] {X Y : Set T} {f f₁ f₂ : T → ℂ}

theorem HasLogOn.mono (h : HasLogOn Y f) (hX : X ⊆ Y) : HasLogOn X f := by
  obtain ⟨g, hg, hf⟩ := h
  exact ⟨g, hg.mono hX, fun x hx => hf x (hX hx)⟩

theorem HasLogOn.congr (h : HasLogOn X f₁) (hf : ∀ x ∈ X, f₂ x = f₁ x) : HasLogOn X f₂ := by
  obtain ⟨g, hg, hf'⟩ := h
  exact ⟨g, hg, fun x hx => (hf x hx).trans (hf' x hx)⟩

theorem HasLogOn.mul (h₁ : HasLogOn X f₁) (h₂ : HasLogOn X f₂) :
    HasLogOn X fun x => f₁ x * f₂ x := by
  obtain ⟨g₁, hg₁, hf₁⟩ := h₁
  obtain ⟨g₂, hg₂, hf₂⟩ := h₂
  exact ⟨fun x => g₁ x + g₂ x, hg₁.add hg₂, fun x hx => by
    simp only [hf₁ x hx, hf₂ x hx, exp_add]⟩

theorem HasLogOn.inv (h : HasLogOn X f) : HasLogOn X fun x => (f x)⁻¹ := by
  obtain ⟨g, hg, hf⟩ := h
  exact ⟨fun x => - g x, hg.neg, fun x hx => by
    simp only [hf x hx, exp_neg]⟩

theorem HasLogOn.div (h₁ : HasLogOn X f₁) (h₂ : HasLogOn X f₂) :
    HasLogOn X fun x => f₁ x / f₂ x := by
  simpa [div_eq_mul_inv] using h₁.mul h₂.inv

theorem hasLogOn_const {c : ℂ} (hc : c ≠ 0) : HasLogOn X fun _ => c :=
  ⟨fun _ => log c, continuousOn_const, fun _ _ => (exp_log hc).symm⟩

/-- A function with values in the slit plane has a logarithm: the principal one. -/
theorem hasLogOn_of_slitPlane (hf : ContinuousOn f X) (h : ∀ x ∈ X, f x ∈ slitPlane) :
    HasLogOn X f :=
  ⟨fun x => log (f x), hf.clog h, fun x hx => (exp_log (slitPlane_ne_zero (h x hx))).symm⟩

/-- A continuous function on a preconnected set with values in $2 \pi i \mathbb{Z}$ is constant. -/
theorem eq_of_exp_eq_one {g : T → ℂ} (hX : IsPreconnected X) (hg : ContinuousOn g X)
    (h : ∀ x ∈ X, exp (g x) = 1) {x y : T} (hx : x ∈ X) (hy : y ∈ X) : g x = g y := by
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hint : ∀ x ∈ X, ∃ n : ℤ, g x = n * (2 * Real.pi * I) := fun x hx =>
    Complex.exp_eq_one_iff.mp (h x hx)
  have hre : ContinuousOn (fun x => (g x / (2 * Real.pi * I)).re) X :=
    Complex.continuous_re.comp_continuousOn (hg.div_const _)
  have himg : (fun x => (g x / (2 * Real.pi * I)).re) '' X ⊆ range ((↑) : ℤ → ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := hint x hx
    refine ⟨n, ?_⟩
    change _ = (g x / (2 * Real.pi * I)).re
    rw [hn, mul_div_assoc, div_self hpi, mul_one]
    simp
  have htd : IsTotallyDisconnected (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.isTotallyDisconnected_range.mpr inferInstance
  have hsub := htd _ himg (hX.image _ hre)
  have heq := hsub (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  obtain ⟨n, hn⟩ := hint x hx
  obtain ⟨k, hk⟩ := hint y hy
  have hdiv : ∀ n : ℤ, ((n : ℂ) * (2 * Real.pi * I) / (2 * Real.pi * I)).re = n := fun n => by
    rw [mul_div_assoc, div_self hpi, mul_one]
    simp
  have heq' : (g x / (2 * Real.pi * I)).re = (g y / (2 * Real.pi * I)).re := heq
  rw [hn, hk, hdiv, hdiv, Int.cast_inj] at heq'
  have heq := heq'
  rw [hn, hk, heq]

theorem hasLogOn_iff_subtype {K : Set T} {f : T → ℂ} :
    HasLogOn K f ↔ ∃ g : C(K, ℂ), ∀ x : K, f x = exp (g x) := by
  classical
  constructor
  · rintro ⟨g, hg, hf⟩
    exact ⟨⟨K.domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg⟩, fun x => hf x x.2⟩
  · rintro ⟨g, hf⟩
    refine ⟨fun x => if h : x ∈ K then g ⟨x, h⟩ else 0, ?_, fun x hx => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      convert g.continuous using 1
      ext x
      simp [Set.domRestrict, x.2]
    · simp only [hx, dite_true]
      exact hf ⟨x, hx⟩

end Basic

section Homotopy

/-- A homotopy of nonvanishing functions that starts at the constant `1` has a continuous
logarithm that starts at `0`. Route: the homotopy lifting property of the covering
`Complex.isCoveringMap_exp`. -/
theorem exists_log_of_homotopy {A : Type u} [TopologicalSpace A] (H : C(unitInterval × A, ℂ))
    (h0 : ∀ a, H (0, a) = 1) (hne : ∀ p, H p ≠ 0) :
    ∃ g : C(unitInterval × A, ℂ), (∀ p, exp (g p) = H p) ∧ ∀ a, g (0, a) = 0 := by
  let H' : C(unitInterval × A, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨H p, hne p⟩, by fun_prop⟩
  have hH0 : ∀ a, H' (0, a) = (fun z : ℂ => (⟨exp z, exp_ne_zero z⟩ : {z : ℂ // z ≠ 0}))
      ((ContinuousMap.const A (0 : ℂ)) a) := by
    intro a
    apply Subtype.ext
    simp [H', h0]
  let G := isCoveringMap_exp.liftHomotopy H' (ContinuousMap.const A (0 : ℂ)) hH0
  refine ⟨G, fun p => ?_, fun a => ?_⟩
  · have := congr_fun (isCoveringMap_exp.liftHomotopy_lifts H' (ContinuousMap.const A (0 : ℂ)) hH0)
        p
    exact congr_arg Subtype.val this
  · exact isCoveringMap_exp.liftHomotopy_zero H' (ContinuousMap.const A (0 : ℂ)) hH0 a

variable {T : Type u} [TopologicalSpace T]

/-- If `H` is a homotopy of nonvanishing functions on `K` from the constant `1` to `f`, then `f`
has a logarithm on `K`. -/
theorem hasLogOn_of_homotopy {K : Set T} (H : unitInterval → T → ℂ)
    (hc : ContinuousOn (fun p : unitInterval × T => H p.1 p.2) (univ ×ˢ K))
    (h0 : ∀ x ∈ K, H 0 x = 1) (hne : ∀ t, ∀ x ∈ K, H t x ≠ 0) :
    HasLogOn K (H 1) := by
  rw [hasLogOn_iff_subtype]
  let H' : C(unitInterval × K, ℂ) := ⟨fun p => H p.1 p.2.1, by
    have : Continuous (fun p : unitInterval × K => ((p.1, p.2.1) : unitInterval × T)) := by fun_prop
    exact hc.comp_continuous this fun p => ⟨mem_univ _, p.2.2⟩⟩
  obtain ⟨g, hg, -⟩ := exists_log_of_homotopy H' (fun a => h0 a a.2)
    (fun p => hne p.1 p.2 p.2.2)
  exact ⟨⟨fun x => g (1, x), by fun_prop⟩, fun x => (hg (1, x)).symm⟩

/-- A nonvanishing continuous function on a real vector space has a logarithm: contract the space
to the origin. -/
theorem hasLogOn_univ_of_ne_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : Continuous f) (hne : ∀ x, f x ≠ 0) : HasLogOn univ f := by
  have h := hasLogOn_of_homotopy (K := (univ : Set E))
    (fun t x => f ((t : ℝ) • x) / f 0)
    (by apply Continuous.continuousOn; fun_prop)
    (fun x _ => by simp [hne 0]) (fun t x _ => div_ne_zero (hne _) (hne 0))
  have h2 := h.mul (hasLogOn_const (hne 0))
  refine h2.congr fun x _ => ?_
  simp [hne 0]

/-- A logarithm of `f ∘ g` on a compact set `K`, with `g` injective on `K`, gives a logarithm of `f`
on the image of `K`. -/
theorem hasLogOn_image {T' : Type*} [TopologicalSpace T'] [T2Space T'] {K : Set T}
    (hK : IsCompact K)
    {g : T → T'} (hg : ContinuousOn g K) (hinj : InjOn g K) {f : T' → ℂ}
    (h : HasLogOn K fun x => f (g x)) : HasLogOn (g '' K) f := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e₀ : K ≃ g '' K := Equiv.Set.imageOfInjOn g K hinj
  have he₀ : Continuous e₀ :=
    (continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _
  let e : K ≃ₜ g '' K := he₀.homeoOfEquivCompactToT2
  obtain ⟨l, hl⟩ := hasLogOn_iff_subtype.mp h
  rw [hasLogOn_iff_subtype]
  refine ⟨⟨fun y => l (e.symm y), by fun_prop⟩, fun y => ?_⟩
  have h1 := hl (e.symm y)
  have h2 : g (e.symm y).1 = y.1 := congr_arg Subtype.val (e.apply_symm_apply y)
  rw [← h2]
  exact h1

end Homotopy

section Circle

/-- The function $(z - a)^m$ has no logarithm on a circle around `a`, unless `m = 0`. Going once
around the circle would change the logarithm by $2 \pi i m$. -/
theorem eq_zero_of_hasLogOn_sphere {a : ℂ} {R : ℝ} (hR : 0 < R) {m : ℤ}
    (h : HasLogOn (Metric.sphere a R) fun z => (z - a) ^ m) : m = 0 := by
  obtain ⟨g, hg, hf⟩ := h
  let c : ℝ → ℂ := fun t => a + R * exp (t * I)
  have hc : Continuous c := by fun_prop
  have hmem : ∀ t, c t ∈ Metric.sphere a R := fun t => by
    simp only [Metric.mem_sphere, dist_eq_norm, c, add_sub_cancel_left, norm_mul, norm_real,
      norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  let k : ℝ → ℂ := fun t => g (c t) - m * (t * I) - m * log R
  have hk : Continuous k := by
    have : Continuous fun t => g (c t) := hg.comp_continuous hc hmem
    exact (this.sub (continuous_const.mul (continuous_ofReal.mul continuous_const))).sub
      continuous_const
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hexp : ∀ t ∈ (univ : Set ℝ), exp (k t) = 1 := by
    intro t _
    have h1 : (c t - a) ^ m = _ := hf (c t) (hmem t)
    have h2 : c t - a = R * exp (t * I) := by simp [c]
    rw [h2, mul_zpow] at h1
    have h3 : exp (m * (t * I)) = exp (t * I) ^ m := exp_int_mul _ _
    have h4 : exp (m * log R) = (R : ℂ) ^ m := by rw [exp_int_mul, exp_log hR']
    simp only [k]
    rw [exp_sub, exp_sub, ← h1, h3, h4]
    have h5 : exp (t * I) ≠ 0 := exp_ne_zero _
    have h6 : (R : ℂ) ^ m ≠ 0 := zpow_ne_zero _ hR'
    have h7 : exp (t * I) ^ m ≠ 0 := zpow_ne_zero _ h5
    field_simp
  have heq := eq_of_exp_eq_one isPreconnected_univ hk.continuousOn hexp
    (mem_univ (2 * Real.pi)) (mem_univ 0)
  have hc2 : c (2 * Real.pi) = c 0 := by
    simp only [c]
    push_cast
    rw [exp_two_pi_mul_I]
    simp
  simp only [k, hc2] at heq
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have : (m : ℂ) * (2 * Real.pi * I) = 0 := by
    push_cast at heq
    linear_combination -heq
  have hm : (m : ℂ) = 0 := (mul_eq_zero.mp this).resolve_right hpi
  exact_mod_cast hm

end Circle

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
end

section
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/PlaneSeparation.lean line 33
namespace OMA.PlanarSchoenfliesSource

open Set Topology Complex Metric


/-- A component of the complement of a closed set is open. -/
theorem isOpen_component {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    IsOpen (connectedComponentIn Kᶜ a) :=
  hK.isOpen_compl.connectedComponentIn

/-- A component of the complement of a closed set has its frontier in the set. -/
theorem frontier_component_subset {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    frontier (connectedComponentIn Kᶜ a) ⊆ K := by
  intro x hx
  by_contra hxK
  have hU := isOpen_component hK a
  rw [hU.frontier_eq] at hx
  have hV := isOpen_component hK x
  have hxV : x ∈ connectedComponentIn Kᶜ x := mem_connectedComponentIn hxK
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hx.1 _ hV hxV
  have h1 := connectedComponentIn_eq hyU
  have h2 := connectedComponentIn_eq hyV
  exact hx.2 (by rw [h1, ← h2]; exact hxV)

/-- The closure of a component lies in the component and the closed set. -/
theorem closure_component_subset {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    closure (connectedComponentIn Kᶜ a) ⊆ connectedComponentIn Kᶜ a ∪ K := by
  intro x hx
  by_cases h : x ∈ connectedComponentIn Kᶜ a
  · exact Or.inl h
  · refine Or.inr (frontier_component_subset hK a ⟨hx, fun hi => h ?_⟩)
    exact interior_subset hi

/-- If `a, b` lie in one component of the complement of `K`, then $(z - a)/(z - b)$ has a
logarithm on `K`: move `b` to `a` along a path in the complement. -/
theorem hasLogOn_div_of_same_component {K : Set ℂ} (hK : IsClosed K) {a b : ℂ} (ha : a ∉ K)
    (hb : b ∈ connectedComponentIn Kᶜ a) :
    HasLogOn K fun z => (z - b) / (z - a) := by
  have hU := isOpen_component hK a
  have hconn : IsPathConnected (connectedComponentIn Kᶜ a) :=
    (hU.isConnected_iff_isPathConnected).mp (isConnected_connectedComponentIn_iff.mpr ha)
  obtain ⟨γ, hγ⟩ := hconn.joinedIn a (mem_connectedComponentIn ha) b hb
  have hγK : ∀ t, γ t ∉ K := fun t h => connectedComponentIn_subset _ _ (hγ t) h
  have hne : ∀ z ∈ K, z - a ≠ 0 := fun z hz h => ha (by rwa [sub_eq_zero.mp h] at hz)
  have h := hasLogOn_of_homotopy (K := K) (fun t z => (z - γ t) / (z - a))
    (by
      apply ContinuousOn.div
      · exact (continuous_snd.continuousOn).sub
          (γ.continuous.comp continuous_fst).continuousOn
      · exact (continuous_snd.continuousOn).sub continuousOn_const
      · rintro ⟨t, z⟩ ⟨-, hz⟩
        exact hne z hz)
    (fun z hz => by
      simp only [γ.source]
      exact div_self (hne z hz))
    (fun t z hz => div_ne_zero (fun h => hγK t (by rwa [sub_eq_zero.mp h] at hz)) (hne z hz))
  simpa using h

/-- **The obstruction.** Let `U` be a bounded open set containing `a`. Let `h` be continuous and
without zeros on the closure of `U`. If $(z - a)^m / h(z)$ has a logarithm on the frontier of `U`,
then `m = 0`. Extend the logarithm to the plane by the Tietze theorem. Then $h$ times the
exponential of the extension, on `U`, and $(z - a)^m$, off `U`, paste to a function without zeros
on the plane. It has a logarithm, which contradicts `eq_zero_of_hasLogOn_sphere` on a big circle
around `a`. -/
theorem eq_zero_of_hasLogOn_frontier {U : Set ℂ} {a : ℂ} {m : ℤ} {h : ℂ → ℂ}
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : a ∈ U)
    (hh : ContinuousOn h (closure U)) (hne : ∀ z ∈ closure U, h z ≠ 0)
    (hlog : HasLogOn (frontier U) fun z => (z - a) ^ m / h z) : m = 0 := by
  classical
  obtain ⟨g₀, hg₀⟩ := hasLogOn_iff_subtype.mp hlog
  obtain ⟨G, hG⟩ := g₀.exists_restrict_eq isClosed_frontier
  have hGeq : ∀ z (hz : z ∈ frontier U), G z = g₀ ⟨z, hz⟩ := fun z hz => by
    rw [← hG]; rfl
  let F : ℂ → ℂ := fun z => if z ∈ U then h z * exp (G z) else (z - a) ^ m
  have haU : ∀ z ∈ closure Uᶜ, z - a ≠ 0 := by
    intro z hz hza
    rw [closure_compl] at hz
    apply hz
    rw [hU.interior_eq, sub_eq_zero.mp hza]
    exact ha
  have hF : Continuous F := by
    refine continuous_if ?_ ?_ ?_
    · intro z hz
      have hz' : z ∈ frontier U := hz
      have h1 := hg₀ ⟨z, hz'⟩
      have h2 : z ∈ closure U := hz'.1
      rw [hGeq z hz']
      change _ = (z - a) ^ m
      have h3 : (z - a) ^ m / h z = exp (g₀ ⟨z, hz'⟩) := h1
      rw [← h3]
      field_simp [hne z h2]
    · exact hh.mul (G.continuous.comp continuous_id |>.cexp).continuousOn
    · refine ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m ?_
      intro z hz
      exact Or.inl (haU z hz)
  have hFne : ∀ z, F z ≠ 0 := by
    intro z
    by_cases hz : z ∈ U
    · simp only [F, hz, ite_true]
      exact mul_ne_zero (hne z (subset_closure hz)) (exp_ne_zero _)
    · simp only [F, hz, ite_false]
      exact zpow_ne_zero _ (haU z (subset_closure hz))
  obtain ⟨R, hR⟩ := hb.subset_ball a
  have hRpos : 0 < R := by
    have := hR ha
    exact pos_of_mem_ball this
  refine eq_zero_of_hasLogOn_sphere (a := a) hRpos ?_
  refine ((hasLogOn_univ_of_ne_zero hF hFne).mono (subset_univ _)).congr fun z hz => ?_
  have hzU : z ∉ U := fun h' => by
    have h1 := hR h'
    rw [mem_ball] at h1
    rw [mem_sphere] at hz
    linarith
  simp [F, hzU]

/-- The complement of a closed disc around the origin is preconnected: it is the image of a
product of an interval and a line under polar coordinates. -/
theorem isPreconnected_compl_closedBall (R : ℝ) (hR : 0 ≤ R) :
    IsPreconnected (closedBall (0 : ℂ) R)ᶜ := by
  have h : (closedBall (0 : ℂ) R)ᶜ =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) '' (Ioi R ×ˢ univ) := by
    ext z
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le, mem_image, mem_prod,
      mem_Ioi, mem_univ, and_true, Prod.exists]
    constructor
    · intro hz
      exact ⟨‖z‖, arg z, hz, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨r, θ, hr, rfl⟩
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (hR.trans_lt hr)]
      exact hr
  rw [h]
  refine ((isPreconnected_Ioi).prod isPreconnected_univ).image _ ?_
  apply Continuous.continuousOn
  fun_prop

/-- At most one component of the complement of a compact set is unbounded. -/
theorem component_bounded_or {K : Set ℂ} (hK : IsCompact K) {a b : ℂ} (ha : a ∉ K) (hb : b ∉ K)
    (hab : connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b) :
    Bornology.IsBounded (connectedComponentIn Kᶜ a) ∨
      Bornology.IsBounded (connectedComponentIn Kᶜ b) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨R', hR'pos, hR'⟩ : ∃ R' : ℝ, 0 ≤ R' ∧ K ⊆ closedBall (0 : ℂ) R' :=
    ⟨max R 0, le_max_right _ _, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  have hE := isPreconnected_compl_closedBall R' hR'pos
  have hEK : (closedBall (0 : ℂ) R')ᶜ ⊆ Kᶜ := compl_subset_compl.mpr hR'
  by_contra hcon
  push Not at hcon
  have key : ∀ c, c ∉ K → ¬ Bornology.IsBounded (connectedComponentIn Kᶜ c) →
      (closedBall (0 : ℂ) R')ᶜ ⊆ connectedComponentIn Kᶜ c := by
    intro c hc hunb
    have : ∃ x ∈ connectedComponentIn Kᶜ c, x ∈ (closedBall (0 : ℂ) R')ᶜ := by
      by_contra hno
      push Not at hno
      exact hunb ((isBounded_closedBall (x := (0 : ℂ)) (r := R')).subset fun x hx => by
        simpa using hno x hx)
    obtain ⟨x, hxc, hxE⟩ := this
    have h1 := hE.subset_connectedComponentIn hxE hEK
    rw [← connectedComponentIn_eq hxc] at h1
    exact h1
  have h1 := key a ha hcon.1
  have h2 := key b hb hcon.2
  obtain ⟨y, hy⟩ : ((closedBall (0 : ℂ) R')ᶜ).Nonempty := by
    refine ⟨((R' + 1 : ℝ) : ℂ), ?_⟩
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, norm_real, Real.norm_eq_abs,
      not_le]
    rw [abs_of_pos (by linarith)]
    linarith
  exact hab ((connectedComponentIn_eq (h1 hy)).trans (connectedComponentIn_eq (h2 hy)).symm)

/-- `b` does not lie in the closure of the component of `a`, when `b` lies in another component. -/
theorem notMem_closure_component {K : Set ℂ} (hK : IsClosed K) {a b : ℂ} (hb : b ∉ K)
    (hab : connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b) :
    b ∉ closure (connectedComponentIn Kᶜ a) := by
  intro h
  rcases closure_component_subset hK a h with h | h
  · exact hab (connectedComponentIn_eq h)
  · exact hb h

/-- Eilenberg's criterion, the hard direction: if $(z - a)/(z - b)$ has a logarithm on the compact
set `K`, then `a` and `b` lie in the same component of the complement of `K`. -/
theorem component_eq_of_hasLogOn {K : Set ℂ} (hK : IsCompact K) {a b : ℂ} (ha : a ∉ K)
    (hb : b ∉ K) (hlog : HasLogOn K fun z => (z - a) / (z - b)) :
    connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b := by
  by_contra hab
  have main : ∀ {a b : ℂ}, a ∉ K → b ∉ K →
      connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b →
      Bornology.IsBounded (connectedComponentIn Kᶜ a) →
      HasLogOn K (fun z => (z - a) / (z - b)) → False := by
    intro a b ha hb hab hbd hlog
    have hne : ∀ z ∈ closure (connectedComponentIn Kᶜ a), z - b ≠ 0 := fun z hz h => by
      rw [sub_eq_zero] at h
      exact notMem_closure_component hK.isClosed hb hab (h ▸ hz)
    have := eq_zero_of_hasLogOn_frontier (m := 1) (isOpen_component hK.isClosed a) hbd
      (mem_connectedComponentIn ha)
      (h := fun z => z - b) (continuousOn_id.sub continuousOn_const) hne
      ((hlog.mono (frontier_component_subset hK.isClosed a)).congr fun z _ => by simp)
    exact one_ne_zero this
  rcases component_bounded_or hK ha hb hab with h | h
  · exact main ha hb hab h hlog
  · refine main hb ha (Ne.symm hab) h (hlog.inv.congr fun z _ => ?_)
    rw [inv_div]

/-- A preconnected set that meets a set and its complement meets the frontier of the set. -/
theorem inter_frontier_nonempty_of_isPreconnected {T : Type*} [TopologicalSpace T] {C U : Set T}
    (hC : IsPreconnected C) (hin : (C ∩ U).Nonempty) (hout : (C ∩ Uᶜ).Nonempty) :
    (C ∩ frontier U).Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  obtain ⟨x, hxC, hxU⟩ := hin
  obtain ⟨y, hyC, hyU⟩ := hout
  have hin' : x ∈ interior U := by
    by_contra h
    have : x ∈ C ∩ frontier U := ⟨hxC, subset_closure hxU, h⟩
    rw [hcon] at this
    exact this
  have hout' : y ∉ closure U := fun h => by
    have : y ∈ C ∩ frontier U := ⟨hyC, h, fun h' => hyU (interior_subset h')⟩
    rw [hcon] at this
    exact this
  have hdisj : Disjoint (interior U) (closure U)ᶜ :=
    Set.disjoint_left.mpr fun z hz hz' => hz' (subset_closure (interior_subset hz))
  have hsub : C ⊆ interior U ∪ (closure U)ᶜ := by
    intro z hz
    by_cases h : z ∈ interior U
    · exact Or.inl h
    · refine Or.inr fun h' => ?_
      have : z ∈ C ∩ frontier U := ⟨hz, h', h⟩
      rw [hcon] at this
      exact this
  have := hC.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl hdisj hsub
    ⟨x, hxC, hin'⟩ hyC
  exact hout' (subset_closure (interior_subset this))

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
end

end A3ControlledPlanarChild

namespace A3ControlledPlanarChild
section
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 393
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem isCompact_of_oArc (φ : Circle ≃ₜ F) : IsCompact F := by
  have : CompactSpace F := φ.compactSpace
  exact isCompact_iff_compactSpace.mpr this

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 547
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem componentsIn_eq_pair {T : Type u} [TopologicalSpace T] {X U V : Set T} (hU : IsOpen U)
    (hV : IsOpen V) (hUc : IsPreconnected U) (hVc : IsPreconnected V) (hUn : U.Nonempty)
    (hVn : V.Nonempty) (hdisj : Disjoint U V) (hX : X = U ∪ V) :
    componentsIn X = {U, V} := by
  have key : ∀ {U V : Set T}, IsOpen U → IsOpen V → IsPreconnected U → Disjoint U V →
      ∀ x ∈ U, connectedComponentIn (U ∪ V) x = U := by
    intro U V hU hV hUc hdisj x hx
    refine Subset.antisymm ?_ (hUc.subset_connectedComponentIn hx subset_union_left)
    have hC := isPreconnected_connectedComponentIn (F := U ∪ V) (x := x)
    have hsub := connectedComponentIn_subset (U ∪ V) x
    have := hC.subset_left_of_subset_union hU hV hdisj hsub
      ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩
    exact this
  subst hX
  ext C
  simp only [componentsIn, mem_image, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl (key hU hV hUc hdisj x hx)
    · right
      rw [union_comm]
      exact key hV hU hVc hdisj.symm x hx
  · rintro (rfl | rfl)
    · obtain ⟨x, hx⟩ := hUn
      exact ⟨x, Or.inl hx, key hU hV hUc hdisj x hx⟩
    · obtain ⟨x, hx⟩ := hVn
      refine ⟨x, Or.inr hx, ?_⟩
      rw [union_comm]
      exact key hV hU hVc hdisj.symm x hx

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 331
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

noncomputable def upperArc (φ : Circle ≃ₜ F) : C(unitInterval, ℂ) :=
  ⟨fun t => (φ (Circle.exp (Real.pi * t))).1, by fun_prop⟩

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 380
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem upperArc_zero_ne_one (φ : Circle ≃ₜ F) : upperArc φ 0 ≠ upperArc φ 1 := by
  intro h
  have h1 : Circle.exp (Real.pi * ((0 : unitInterval) : ℝ)) = Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) :=
    φ.injective (Subtype.ext h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
  simp only [Icc.coe_zero, mul_zero, Icc.coe_one, mul_one] at hm
  have hpi := Real.pi_pos
  have h2 : (2 * m + 1 : ℝ) = 0 := by
    have : Real.pi * (2 * m + 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hpi.ne'
  have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 428
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem div_sub_continuousOn {K : Set ℂ} {a b : ℂ} (hb : b ∉ K) :
    ContinuousOn (fun z => (z - a) / (z - b)) K := by
  refine (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) ?_
  intro z hz h
  exact hb (by rwa [sub_eq_zero.mp h] at hz)

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 335
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

noncomputable def lowerArc (φ : Circle ≃ₜ F) : C(unitInterval, ℂ) :=
  ⟨fun t => (φ (Circle.exp (-(Real.pi * t)))).1, by fun_prop⟩

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 338
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem lowerArc_zero (φ : Circle ≃ₜ F) : lowerArc φ 0 = upperArc φ 0 := by
  change (φ (Circle.exp (-(Real.pi * ((0 : unitInterval) : ℝ))))).1 =
      (φ (Circle.exp (Real.pi * ((0 : unitInterval) : ℝ)))).1
  simp

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 306
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem semicircle_inter {s t : unitInterval} (h : Circle.exp (Real.pi * s) =
    Circle.exp (-(Real.pi * t))) :
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hpi := Real.pi_pos
  have hs := s.2
  have ht := t.2
  have hst : (s : ℝ) + t = 2 * m := by
    have : Real.pi * ((s : ℝ) + t) = Real.pi * (2 * m) := by linarith
    exact mul_left_cancel₀ hpi.ne' this
  have hm0 : (0 : ℝ) ≤ m := by linarith [hs.1, ht.1]
  have hm1 : (m : ℝ) ≤ 1 := by linarith [hs.2, ht.2]
  have hm0' : 0 ≤ m := by exact_mod_cast hm0
  have hm1' : m ≤ 1 := by exact_mod_cast hm1
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · left
    simp only [Int.cast_zero, mul_zero] at hst
    exact ⟨Subtype.ext (show (s : ℝ) = 0 by linarith [ht.1, hs.1]),
      Subtype.ext (show (t : ℝ) = 0 by linarith [ht.1, hs.1])⟩
  · right
    simp only [Int.cast_one, mul_one] at hst
    exact ⟨Subtype.ext (show (s : ℝ) = 1 by linarith [ht.2, hs.2]),
      Subtype.ext (show (t : ℝ) = 1 by linarith [ht.2, hs.2])⟩

end OMA.PlanarSchoenfliesSource
end
end
end CreditedExistingPlaneBoundaryExtension
end

section
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 343
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem lowerArc_one (φ : Circle ≃ₜ F) : lowerArc φ 1 = upperArc φ 1 := by
  have h3 : Circle.exp (-(Real.pi * ((1 : unitInterval) : ℝ))) = Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) :=
    Circle.exp_eq_exp.mpr ⟨-1, by push_cast; ring⟩
  change (φ (Circle.exp (-(Real.pi * ((1 : unitInterval) : ℝ))))).1 =
      (φ (Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)))).1
  rw [h3]

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 364
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem range_upper_inter_lower (φ : Circle ≃ₜ F) :
    range (upperArc φ) ∩ range (lowerArc φ) = {upperArc φ 0, upperArc φ 1} := by
  ext x
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    have h : Circle.exp (Real.pi * s) = Circle.exp (-(Real.pi * t)) :=
      φ.injective (Subtype.ext ht.symm)
    rcases semicircle_inter h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have h1 := lowerArc_zero φ
    have h2 := lowerArc_one φ
    rintro (rfl | rfl)
    · exact ⟨⟨0, rfl⟩, ⟨0, h1⟩⟩
    · exact ⟨⟨1, rfl⟩, ⟨1, h2⟩⟩

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 443
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem exponent_eq_zero (hF : IsClosed F) {a b c : ℂ} (hb : b ∉ F) (hc : c ∉ F)
    (ha : a ∉ F) (hbdd : Bornology.IsBounded (connectedComponentIn Fᶜ a))
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b)
    (hac : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ c) {m₁ m₂ : ℤ}
    (hlog : HasLogOn F fun z => ((z - a) / (z - c)) ^ m₁ * ((z - b) / (z - c)) ^ m₂) : m₁ = 0 := by
  have hbU := notMem_closure_component hF hb hab
  have hcU := notMem_closure_component hF hc hac
  have hbne : ∀ z ∈ closure (connectedComponentIn Fᶜ a), z - b ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h
    exact hbU (h ▸ hz)
  have hcne : ∀ z ∈ closure (connectedComponentIn Fᶜ a), z - c ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h
    exact hcU (h ▸ hz)
  refine eq_zero_of_hasLogOn_frontier (isOpen_component hF a) hbdd (mem_connectedComponentIn ha)
    (h := fun z => (z - c) ^ m₁ * (z - b) ^ (-m₂) * (z - c) ^ m₂) ?_ ?_
    ((hlog.mono (frontier_component_subset hF a)).congr fun z hz => ?_)
  · refine ((ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m₁
      fun z hz => Or.inl (hcne z hz)).mul (ContinuousOn.zpow₀
      (continuousOn_id.sub continuousOn_const) (-m₂) fun z hz => Or.inl (hbne z hz))).mul
      (ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m₂
      fun z hz => Or.inl (hcne z hz))
  · intro z hz
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (hcne z hz)) (zpow_ne_zero _ (hbne z hz)))
      (zpow_ne_zero _ (hcne z hz))
  · have hzcl : z ∈ closure (connectedComponentIn Fᶜ a) := by
      exact (frontier_subset_closure hz)
    have h1 := hcne z hzcl
    have h2 := hbne z hzcl
    rw [div_zpow, div_zpow, zpow_neg]
    have h3 := zpow_ne_zero m₁ h1
    have h4 := zpow_ne_zero m₂ h1
    have h5 := zpow_ne_zero m₂ h2
    field_simp

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 162
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u

theorem hasLogOn_union {T : Type u} [TopologicalSpace T] {A B : Set T} (hA : IsClosed A)
    (hB : IsClosed B) {f gA gB : T → ℂ} (hgA : ContinuousOn gA A) (hgB : ContinuousOn gB B)
    (hfA : ∀ x ∈ A, f x = exp (gA x)) (hfB : ∀ x ∈ B, f x = exp (gB x))
    (hag : ∀ x ∈ A ∩ B, gA x = gB x) : HasLogOn (A ∪ B) f := by
  classical
  let g : T → ℂ := fun x => if x ∈ A then gA x else gB x
  have h1 : ContinuousOn g A := hgA.congr fun x hx => by simp [g, hx]
  have h2 : ContinuousOn g B := hgB.congr fun x hx => by
    by_cases h : x ∈ A
    · simp only [g, h, ite_true]
      exact hag x ⟨h, hx⟩
    · simp [g, h]
  refine ⟨g, h1.union_of_isClosed h2 hA hB, ?_⟩
  rintro x (hx | hx)
  · simp only [g, hx, ite_true]
    exact hfA x hx
  · by_cases h : x ∈ A
    · simp only [g, h, ite_true]
      exact hfA x h
    · simp only [g, h, ite_false]
      exact hfB x hx

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 187
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u

theorem exists_zpow_mul_zpow_hasLogOn {T : Type u} [TopologicalSpace T] {A B : Set T}
    (hA : IsClosed A) (hB : IsClosed B) {p q : T} (hp : p ∈ A ∩ B) (hq : q ∈ A ∩ B)
    (hinter : A ∩ B = {p, q}) {f₁ f₂ : T → ℂ}
    (h1A : HasLogOn A f₁) (h1B : HasLogOn B f₁) (h2A : HasLogOn A f₂) (h2B : HasLogOn B f₂) :
    ∃ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) ∧ HasLogOn (A ∪ B) fun x => f₁ x ^ m₁ * f₂ x ^ m₂ := by
  obtain ⟨g1A, c1A, e1A⟩ := h1A
  obtain ⟨g1B, c1B, e1B⟩ := h1B
  obtain ⟨g2A, c2A, e2A⟩ := h2A
  obtain ⟨g2B, c2B, e2B⟩ := h2B
  have hint : ∀ {f gA gB : T → ℂ}, (∀ x ∈ A, f x = exp (gA x)) → (∀ x ∈ B, f x = exp (gB x)) →
      ∀ x ∈ A ∩ B, ∃ n : ℤ, gA x - gB x = n * (2 * Real.pi * I) := by
    intro f gA gB hA hB x hx
    refine Complex.exp_eq_one_iff.mp ?_
    rw [exp_sub, ← hA x hx.1, ← hB x hx.2]
    have : exp (gB x) ≠ 0 := exp_ne_zero _
    rw [← hB x hx.2] at this
    exact div_self this
  obtain ⟨n1p, h1p⟩ := hint e1A e1B p hp
  obtain ⟨n1q, h1q⟩ := hint e1A e1B q hq
  obtain ⟨n2p, h2p⟩ := hint e2A e2B p hp
  obtain ⟨n2q, h2q⟩ := hint e2A e2B q hq
  -- The obstructions of the two functions.
  set n₁ := n1q - n1p
  set n₂ := n2q - n2p
  obtain ⟨m₁, m₂, hm, hzero⟩ : ∃ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) ∧ m₁ * n₁ + m₂ * n₂ = 0 := by
    by_cases h : n₁ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h]⟩
    · exact ⟨n₂, -n₁, Or.inr (neg_ne_zero.mpr h), by ring⟩
  let c : ℂ := ((m₁ * n1p + m₂ * n2p : ℤ) : ℂ) * (2 * Real.pi * I)
  have hexpc : exp c = 1 := Complex.exp_eq_one_iff.mpr ⟨_, rfl⟩
  have hzero' : (m₁ : ℂ) * ((n1q : ℂ) - n1p) + (m₂ : ℂ) * ((n2q : ℂ) - n2p) = 0 := by
    have : ((m₁ * n₁ + m₂ * n₂ : ℤ) : ℂ) = 0 := by rw [hzero]; simp
    simpa [n₁, n₂] using this
  refine ⟨m₁, m₂, hm, ?_⟩
  refine hasLogOn_union (gA := fun x => (m₁ : ℂ) * g1A x + (m₂ : ℂ) * g2A x)
    (gB := fun x => (m₁ : ℂ) * g1B x + (m₂ : ℂ) * g2B x + c) hA hB
    ((continuousOn_const.mul c1A).add (continuousOn_const.mul c2A))
    (((continuousOn_const.mul c1B).add (continuousOn_const.mul c2B)).add continuousOn_const)
    (fun x hx => by
      simp only [e1A x hx, e2A x hx, exp_add, exp_int_mul])
    (fun x hx => by
      simp only [e1B x hx, e2B x hx, exp_add, exp_int_mul, hexpc, mul_one]) ?_
  rw [hinter]
  rintro x (rfl | rfl)
  · simp only [c]
    push_cast
    linear_combination (m₁ : ℂ) * h1p + (m₂ : ℂ) * h2p
  · simp only [c]
    push_cast
    linear_combination (m₁ : ℂ) * h1q + (m₂ : ℂ) * h2q +
      (2 * Real.pi * I) * hzero'

end OMA.PlanarSchoenfliesSource
end
end
end CreditedExistingPlaneBoundaryExtension
end

section
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 240
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u

theorem circle_mem_slitPlane {z : Circle} (hz : (z : ℂ) ≠ -1) : (z : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 : normSq (z : ℂ) = 1 := Circle.normSq_coe z
  rw [normSq_apply, h2] at h3
  have h4 : (z : ℂ).re = -1 := by nlinarith
  exact hz (Complex.ext (by simp [h4]) (by simp [h2]))

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 252
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u

theorem hasLogOn_diff_point {T : Type u} [TopologicalSpace T] {F : Set T} (φ : Circle ≃ₜ F)
    {f : T → ℂ} (hf : ContinuousOn f F) (hne : ∀ x ∈ F, f x ≠ 0) {x : T} (hx : x ∈ F) :
    HasLogOn (F \ {x}) f := by
  set w : Circle := φ.symm ⟨x, hx⟩ * Circle.exp Real.pi with hw
  let u : ℝ → ℂ := fun t => f (φ (w * Circle.exp t) : T)
  have hu : Continuous u := hf.comp_continuous (by fun_prop) fun t => (φ _).2
  obtain ⟨l, hl, hul⟩ := hasLogOn_univ_of_ne_zero hu fun t => hne _ (φ _).2
  have hlc : Continuous l := continuousOn_univ.mp hl
  let c : (F \ {x} : Set T) → Circle := fun y => φ.symm ⟨y.1, y.2.1⟩ * w⁻¹
  have hc : Continuous c := by fun_prop
  have hsl : ∀ y, ((c y : Circle) : ℂ) ∈ slitPlane := by
    intro y
    refine circle_mem_slitPlane fun h => y.2.2 ?_
    have h1 : c y = Circle.exp Real.pi := by
      apply Circle.ext
      rw [h, Circle.coe_exp, exp_pi_mul_I]
    have h2 : φ.symm ⟨y.1, y.2.1⟩ = φ.symm ⟨x, hx⟩ := by
      have h3 : φ.symm ⟨y.1, y.2.1⟩ = c y * w := by simp [c]
      rw [h3, h1, hw, mul_comm, mul_assoc]
      have h4 : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
        rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
      rw [h4, mul_one]
    have h5 := φ.symm.injective h2
    exact congr_arg Subtype.val h5
  rw [hasLogOn_iff_subtype]
  refine ⟨⟨fun y => l (arg (c y)), ?_⟩, fun y => ?_⟩
  · refine hlc.comp (continuous_iff_continuousAt.mpr fun y => ?_)
    have hcc : Continuous fun y => ((c y : Circle) : ℂ) := by fun_prop
    exact ContinuousAt.comp (f := fun y => ((c y : Circle) : ℂ)) (g := arg)
      (continuousAt_arg (hsl y)) hcc.continuousAt
  · have h1 := hul (arg (c y)) (mem_univ _)
    have h2 : w * Circle.exp (arg (c y)) = φ.symm ⟨y.1, y.2.1⟩ := by
      rw [Circle.exp_arg]
      simp [c]
    simp only [u, h2, Homeomorph.apply_symm_apply] at h1
    exact h1



end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 399
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem hasLogOn_semicircles (φ : Circle ≃ₜ F) {f : ℂ → ℂ} (hf : ContinuousOn f F)
    (hne : ∀ x ∈ F, f x ≠ 0) :
    HasLogOn (range (upperArc φ)) f ∧ HasLogOn (range (lowerArc φ)) f := by
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm0 : m ≠ 0 := fun h => by
    have := congr_arg Subtype.val h
    norm_num [m] at this
  have hm1 : m ≠ 1 := fun h => by
    have := congr_arg Subtype.val h
    norm_num [m] at this
  constructor
  · refine (hasLogOn_diff_point φ hf hne (x := lowerArc φ m) (φ _).2).mono ?_
    rintro _ ⟨t, rfl⟩
    refine ⟨(φ _).2, fun h => ?_⟩
    have h' : Circle.exp (Real.pi * t) = Circle.exp (-(Real.pi * m)) :=
      φ.injective (Subtype.ext h)
    rcases semicircle_inter h' with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hm0 h2
    · exact hm1 h2
  · refine (hasLogOn_diff_point φ hf hne (x := upperArc φ m) (φ _).2).mono ?_
    rintro _ ⟨t, rfl⟩
    refine ⟨(φ _).2, fun h => ?_⟩
    have h' : Circle.exp (Real.pi * m) = Circle.exp (-(Real.pi * t)) :=
      (φ.injective (Subtype.ext h)).symm
    rcases semicircle_inter h' with ⟨h2, -⟩ | ⟨h2, -⟩
    · exact hm0 h2
    · exact hm1 h2

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 292
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem exists_semicircle (w : Circle) :
    ∃ t : unitInterval, w = Circle.exp (Real.pi * t) ∨ w = Circle.exp (-(Real.pi * t)) := by
  have hpi := Real.pi_pos
  have hdiv : ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ Real.pi → θ / Real.pi ∈ unitInterval := fun h0 h1 =>
    ⟨div_nonneg h0 hpi.le, (div_le_one hpi).mpr h1⟩
  rcases le_total 0 (arg (w : ℂ)) with h | h
  · refine ⟨⟨_, hdiv h (arg_le_pi _)⟩, Or.inl ?_⟩
    simp only
    rw [mul_div_cancel₀ _ hpi.ne', Circle.exp_arg]
  · refine ⟨⟨_, hdiv (neg_nonneg.mpr h) (by linarith [neg_pi_lt_arg (w : ℂ)])⟩, Or.inr ?_⟩
    simp only
    rw [mul_div_cancel₀ _ hpi.ne', neg_neg, Circle.exp_arg]

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 350
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem range_upper_union_lower (φ : Circle ≃ₜ F) :
    range (upperArc φ) ∪ range (lowerArc φ) = F := by
  ext x
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact (φ _).2
  · intro hx
    obtain ⟨t, ht | ht⟩ := exists_semicircle (φ.symm ⟨x, hx⟩)
    · refine Or.inl ⟨t, ?_⟩
      change (φ (Circle.exp (Real.pi * t))).1 = x
      rw [← ht]; simp
    · refine Or.inr ⟨t, ?_⟩
      change (φ (Circle.exp (-(Real.pi * t)))).1 = x
      rw [← ht]; simp

end OMA.PlanarSchoenfliesSource
end
end
end CreditedExistingPlaneBoundaryExtension
end

section
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 434
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem div_sub_ne_zero {K : Set ℂ} {a b : ℂ} (ha : a ∉ K) (hb : b ∉ K) :
    ∀ z ∈ K, (z - a) / (z - b) ≠ 0 := by
  intro z hz
  refine div_ne_zero (fun h => ha ?_) (fun h => hb ?_)
  · rwa [sub_eq_zero.mp h] at hz
  · rwa [sub_eq_zero.mp h] at hz

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 479
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem component_eq_or_eq (φ : Circle ≃ₜ F) {a b c : ℂ} (ha : a ∉ F) (hb : b ∉ F) (hc : c ∉ F)
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b)
    (hac : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ c)
    (hbc : connectedComponentIn Fᶜ b ≠ connectedComponentIn Fᶜ c) : False := by
  have hcomp := isCompact_of_oArc φ
  have hF := hcomp.isClosed
  have main : ∀ {a b c : ℂ}, a ∉ F → b ∉ F → c ∉ F →
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b →
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ c →
      connectedComponentIn Fᶜ b ≠ connectedComponentIn Fᶜ c →
      Bornology.IsBounded (connectedComponentIn Fᶜ a) →
      Bornology.IsBounded (connectedComponentIn Fᶜ b) → False := by
    intro a b c ha hb hc hab hac hbc hba hbb
    obtain ⟨h1A, h1B⟩ := hasLogOn_semicircles φ (div_sub_continuousOn (a := a) hc)
      (div_sub_ne_zero ha hc)
    obtain ⟨h2A, h2B⟩ := hasLogOn_semicircles φ (div_sub_continuousOn (a := b) hc)
      (div_sub_ne_zero hb hc)
    have hA : IsClosed (range (upperArc φ)) := (isCompact_range (upperArc φ).continuous).isClosed
    have hB : IsClosed (range (lowerArc φ)) := (isCompact_range (lowerArc φ).continuous).isClosed
    have hinter := range_upper_inter_lower φ
    have hp : upperArc φ 0 ∈ range (upperArc φ) ∩ range (lowerArc φ) := by rw [hinter]; simp
    have hq : upperArc φ 1 ∈ range (upperArc φ) ∩ range (lowerArc φ) := by rw [hinter]; simp
    obtain ⟨m₁, m₂, hm, hlog⟩ := exists_zpow_mul_zpow_hasLogOn hA hB hp hq hinter h1A h1B h2A h2B
    rw [range_upper_union_lower] at hlog
    rcases hm with hm | hm
    · exact hm (exponent_eq_zero hF hb hc ha hba hab hac hlog)
    · refine hm (exponent_eq_zero (m₂ := m₁) hF ha hc hb hbb hab.symm hbc ?_)
      exact hlog.congr fun z _ => mul_comm _ _
  rcases component_bounded_or hcomp ha hb hab with h1 | h1
  · rcases component_bounded_or hcomp hb hc hbc with h2 | h2
    · exact main ha hb hc hab hac hbc h1 h2
    · exact main ha hc hb hac hab hbc.symm h1 h2
  · rcases component_bounded_or hcomp ha hc hac with h2 | h2
    · exact main ha hb hc hab hac hbc h2 h1
    · exact main hb hc ha hbc hab.symm hac.symm h1 h2

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 58
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u

theorem hasLogOn_sub_sphere {p q : ℂ} {ρ : ℝ} (hpq : ρ < ‖p - q‖) (hρ : 0 < ρ) :
    HasLogOn (sphere p ρ) fun z => z - q := by
  have hne : p - q ≠ 0 := norm_pos_iff.mp (hρ.trans hpq)
  have h : HasLogOn (sphere p ρ) fun z => (z - q) / (p - q) := by
    refine hasLogOn_of_slitPlane (by fun_prop) fun z hz => ?_
    rw [mem_sphere, dist_eq_norm] at hz
    have h1 : (z - q) / (p - q) = 1 + (z - p) / (p - q) := by field_simp; ring
    rw [h1]
    have h2 : ‖(z - p) / (p - q)‖ < 1 := by
      rw [norm_div, hz, div_lt_one (hρ.trans hpq)]
      exact hpq
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have h3 := abs_lt.mp ((abs_re_le_norm _).trans_lt h2)
    simp only [add_re, one_re]
    linarith [h3.1]
  refine (h.mul (hasLogOn_const hne)).congr fun z _ => ?_
  field_simp

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 45
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u

theorem hasLogOn_compl_range (α : C(unitInterval, ℂ)) :
    HasLogOn (range α)ᶜ fun z => (z - α 1) / (z - α 0) := by
  have hne : ∀ t, ∀ z ∈ (range α)ᶜ, z - α t ≠ 0 := fun t z hz h =>
    hz ⟨t, (sub_eq_zero.mp h).symm⟩
  refine hasLogOn_of_homotopy (K := (range α)ᶜ) (fun t z => (z - α t) / (z - α 0)) ?_
    (fun z hz => div_self (hne 0 z hz)) (fun t z hz => div_ne_zero (hne t z hz) (hne 0 z hz))
  apply ContinuousOn.div
  · exact continuous_snd.continuousOn.sub (α.continuous.comp continuous_fst).continuousOn
  · exact continuous_snd.continuousOn.sub continuousOn_const
  · rintro ⟨t, z⟩ ⟨-, hz⟩
    exact hne 0 z hz

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 78
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u

theorem not_isPreconnected_compl_union {α β : C(unitInterval, ℂ)} {p q : ℂ} (hα0 : α 0 = p) (hα1 : α 1 = q)
    (hβ0 : β 0 = p) (hβ1 : β 1 = q) (hpq : p ≠ q) (hinter : range α ∩ range β = {p, q}) :
    ¬ IsPreconnected (range α ∪ range β)ᶜ := by
  classical
  intro hconn
  have hAc : IsClosed (range α) := (isCompact_range α.continuous).isClosed
  have hBc : IsClosed (range β) := (isCompact_range β.continuous).isClosed
  obtain ⟨gA, hgA, hfA⟩ := hasLogOn_compl_range α
  obtain ⟨gB, hgB, hfB⟩ := hasLogOn_compl_range β
  simp only [hα0, hα1] at hfA
  simp only [hβ0, hβ1] at hfB
  have hbdd : Bornology.IsBounded (range α ∪ range β) :=
    (isCompact_range α.continuous).isBounded.union (isCompact_range β.continuous).isBounded
  obtain ⟨z₀, hz₀⟩ : ((range α ∪ range β)ᶜ).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    rw [hemp] at hbdd
    exact NormedSpace.unbounded_univ ℝ ℂ hbdd
  have hsplit : ∀ {z}, z ∈ (range α ∪ range β)ᶜ → z ∈ (range α)ᶜ ∧ z ∈ (range β)ᶜ := fun hz =>
    ⟨fun h => hz (Or.inl h), fun h => hz (Or.inr h)⟩
  have hratio : ∀ z ∈ (range α ∪ range β)ᶜ, exp (gA z) = exp (gB z) := fun z hz => by
    rw [← hfA z (hsplit hz).1, ← hfB z (hsplit hz).2]
  set c := gA z₀ - gB z₀ with hc
  have hexpc : exp c = 1 := by
    rw [hc, exp_sub, hratio z₀ hz₀, div_self (exp_ne_zero _)]
  have hUo : IsOpen (range α ∪ range β)ᶜ := (hAc.union hBc).isOpen_compl
  have hdiff : ∀ z ∈ (range α ∪ range β)ᶜ, gA z = gB z + c := by
    intro z hz
    have hcontA : ContinuousOn gA (range α ∪ range β)ᶜ := hgA.mono fun w hw => (hsplit hw).1
    have hcontB : ContinuousOn gB (range α ∪ range β)ᶜ := hgB.mono fun w hw => (hsplit hw).2
    have h := eq_of_exp_eq_one (g := fun w => gA w - gB w) hconn (hcontA.sub hcontB)
      (fun w hw => by simp only [exp_sub, hratio w hw]; exact div_self (exp_ne_zero _)) hz hz₀
    rw [hc]
    linear_combination h
  let L : ℂ → ℂ := fun z => if z ∈ range α then gB z + c else gA z
  set ρ := ‖p - q‖ / 2 with hρdef
  have hpqpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  have hρ : 0 < ρ := by positivity
  have hρlt : ρ < ‖p - q‖ := by rw [hρdef]; linarith
  have hnotp : ∀ z ∈ sphere p ρ, z ≠ p := fun z hz h => by
    rw [mem_sphere, h, dist_self] at hz
    exact hρ.ne hz
  have hnotq : ∀ z ∈ sphere p ρ, z ≠ q := fun z hz h => by
    rw [mem_sphere, h, dist_eq_norm, norm_sub_rev] at hz
    exact hρlt.ne hz.symm
  have hLA : ∀ z ∈ (range α)ᶜ, L =ᶠ[𝓝 z] gA := fun z hz => by
    filter_upwards [hAc.isOpen_compl.mem_nhds hz] with w hw
    have hw' : w ∉ range α := hw
    simp only [L, hw', ite_false]
  have hLB : ∀ z ∈ (range β)ᶜ, L =ᶠ[𝓝 z] fun w => gB w + c := fun z hz => by
    filter_upwards [hBc.isOpen_compl.mem_nhds hz] with w hw
    by_cases h : w ∈ range α
    · simp only [L, h, ite_true]
    · simp only [L, h, ite_false]
      exact hdiff w fun h' => h'.elim h hw
  have hnotB : ∀ z ∈ sphere p ρ, z ∈ range α → z ∈ (range β)ᶜ := fun z hz hza hzb => by
    have : z ∈ ({p, q} : Set ℂ) := hinter ▸ ⟨hza, hzb⟩
    rcases this with h | h
    · exact hnotp z hz h
    · exact hnotq z hz h
  have hLcont : ContinuousOn L (sphere p ρ) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    by_cases hza : z ∈ range α
    · have hzb := hnotB z hz hza
      exact (((hgB.continuousAt (hBc.isOpen_compl.mem_nhds hzb)).add continuousAt_const)).congr
        (hLB z hzb).symm
    · exact (hgA.continuousAt (hAc.isOpen_compl.mem_nhds hza)).congr (hLA z hza).symm
  have hlogr : HasLogOn (sphere p ρ) fun z => (z - q) / (z - p) := by
    refine ⟨L, hLcont, fun z hz => ?_⟩
    by_cases hza : z ∈ range α
    · simp only [L, hza, ite_true]
      rw [exp_add, hexpc, mul_one]
      exact hfB z (hnotB z hz hza)
    · simp only [L, hza, ite_false]
      exact hfA z hza
  have hfinal : HasLogOn (sphere p ρ) fun z => (z - p) ^ (1 : ℤ) := by
    refine ((hasLogOn_sub_sphere hρlt hρ).div hlogr).congr fun z hz => ?_
    have h1 : z - p ≠ 0 := sub_ne_zero.mpr (hnotp z hz)
    have h2 : z - q ≠ 0 := sub_ne_zero.mpr (hnotq z hz)
    field_simp
  exact one_ne_zero (eq_zero_of_hasLogOn_sphere hρ hfinal)

end OMA.PlanarSchoenfliesSource
end
end
end CreditedExistingPlaneBoundaryExtension
end

section
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 519
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem subset_frontier_component (φ : Circle ≃ₜ F) {a b : ℂ} (ha : a ∉ F) (hb : b ∉ F)
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b) :
    F ⊆ frontier (connectedComponentIn Fᶜ a) := by
  intro x hx
  by_contra hxU
  have hF := (isCompact_of_oArc φ).isClosed
  set U := connectedComponentIn Fᶜ a with hUdef
  have hUo : IsOpen U := isOpen_component hF a
  have hsub : frontier U ⊆ F := frontier_component_subset hF a
  have hK : IsCompact (frontier U) := (isCompact_of_oArc φ).of_isClosed_subset isClosed_frontier
      hsub
  have haU : a ∈ U := mem_connectedComponentIn ha
  have hbU : b ∉ U := fun h => hab (connectedComponentIn_eq h)
  have hlog : HasLogOn (frontier U) fun z => (z - a) / (z - b) :=
    (hasLogOn_diff_point φ (div_sub_continuousOn hb) (div_sub_ne_zero ha hb) hx).mono
      fun y hy => ⟨hsub hy, fun h => hxU (h ▸ hy)⟩
  have haK : a ∉ frontier U := fun h => ha (hsub h)
  have hbK : b ∉ frontier U := fun h => hb (hsub h)
  have heq := component_eq_of_hasLogOn hK haK hbK hlog
  have hbC : b ∈ connectedComponentIn (frontier U)ᶜ a := by
    rw [heq]; exact mem_connectedComponentIn hbK
  have hC := isPreconnected_connectedComponentIn (F := (frontier U)ᶜ) (x := a)
  obtain ⟨y, hy1, hy2⟩ := inter_frontier_nonempty_of_isPreconnected hC
    ⟨a, mem_connectedComponentIn haK, haU⟩ ⟨b, hbC, hbU⟩
  exact connectedComponentIn_subset _ _ hy1 hy2

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 578
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem jordan_complex (φ : Circle ≃ₜ F) :
    ∃ A B, IsJordanSplit F A B ∧ Bornology.IsBounded A ∧ ¬ Bornology.IsBounded B := by
  have hcomp := isCompact_of_oArc φ
  have hF := hcomp.isClosed
  have hnotconn : ¬ IsPreconnected Fᶜ := by
    have h := not_isPreconnected_compl_union (α := upperArc φ) (β := lowerArc φ) rfl rfl
      (lowerArc_zero φ) (lowerArc_one φ) (upperArc_zero_ne_one φ) (range_upper_inter_lower φ)
    rwa [range_upper_union_lower] at h
  -- Two points in different components.
  have hne : ∃ a b, a ∉ F ∧ b ∉ F ∧ connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b := by
    by_contra hcon
    push Not at hcon
    apply hnotconn
    by_cases hemp : (Fᶜ).Nonempty
    · obtain ⟨x, hx⟩ := hemp
      have : Fᶜ = connectedComponentIn Fᶜ x := by
        refine Subset.antisymm (fun y hy => ?_) (connectedComponentIn_subset _ _)
        rw [hcon x y hx hy]
        exact mem_connectedComponentIn hy
      rw [this]
      exact isPreconnected_connectedComponentIn
    · rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp]
      exact isPreconnected_empty
  obtain ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ := hne
  -- Choose `a` in a bounded component.
  obtain ⟨a, b, ha, hb, hab, hbdd⟩ : ∃ a b, a ∉ F ∧ b ∉ F ∧
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b ∧
      Bornology.IsBounded (connectedComponentIn Fᶜ a) := by
    rcases component_bounded_or hcomp ha₀ hb₀ hab₀ with h | h
    · exact ⟨a₀, b₀, ha₀, hb₀, hab₀, h⟩
    · exact ⟨b₀, a₀, hb₀, ha₀, hab₀.symm, h⟩
  have hcover : ∀ c, c ∉ F → c ∈ connectedComponentIn Fᶜ a ∨ c ∈ connectedComponentIn Fᶜ b := by
    intro c hc
    by_contra hcon
    push Not at hcon
    refine component_eq_or_eq φ ha hb hc hab (fun h => hcon.1 ?_) (fun h => hcon.2 ?_)
    · rw [h]; exact mem_connectedComponentIn hc
    · rw [h]; exact mem_connectedComponentIn hc
  have hunion : Fᶜ = connectedComponentIn Fᶜ a ∪ connectedComponentIn Fᶜ b := by
    refine Subset.antisymm (fun c hc => hcover c hc) (union_subset ?_ ?_) <;>
      exact connectedComponentIn_subset _ _
  have hdisj : Disjoint (connectedComponentIn Fᶜ a) (connectedComponentIn Fᶜ b) := by
    refine Set.disjoint_left.mpr fun x hxa hxb => hab ?_
    rw [connectedComponentIn_eq hxa, connectedComponentIn_eq hxb]
  refine ⟨_, _, ⟨hab, ?_, ?_, ?_⟩, hbdd, ?_⟩
  · rw [← compl_eq_univ_sdiff]
    exact componentsIn_eq_pair (isOpen_component hF a) (isOpen_component hF b)
      isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn
      ⟨a, mem_connectedComponentIn ha⟩ ⟨b, mem_connectedComponentIn hb⟩ hdisj hunion
  · exact Subset.antisymm (frontier_component_subset hF a) (subset_frontier_component φ ha hb hab)
  · exact Subset.antisymm (frontier_component_subset hF b)
      (subset_frontier_component φ hb ha hab.symm)
  · intro hbddb
    have huniv : (univ : Set ℂ) = F ∪ (connectedComponentIn Fᶜ a ∪ connectedComponentIn Fᶜ b) := by
      rw [← hunion, union_compl_self]
    have : Bornology.IsBounded (univ : Set ℂ) := by
      rw [huniv]
      exact hcomp.isBounded.union (hbdd.union hbddb)
    exact NormedSpace.unbounded_univ ℝ ℂ this



end OMA.PlanarSchoenfliesSource
end
end
end CreditedExistingPlaneBoundaryExtension
end

section
open Set Metric Topology 
open CreditedExistingPlaneBoundaryExtension.OMA.PlanarSchoenfliesSource
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- All surviving edges of a true network are on the *unbounded* side
without a local orientation guess. Arbitrarily far physical observations
remain after the outline is removed. -/
theorem connected_retained_physical_camera_network_is_completely_on_the_unbounded_side_of_a_true_jordan_chamber
 (N B U V:Set ℂ)(c:ℂ)(R:ℝ)(split:IsJordanSplit B U V)(ub:Bornology.IsBounded U)
 (bc:B⊆closedBall c R)(outside:(closedBall c R)ᶜ⊆N)(connected:IsPreconnected (N\B)):
 N\B⊆V:=by
 have unbounded:¬Bornology.IsBounded (N\B):=by
   intro b
   have everything:(univ:Set ℂ)⊆closedBall c R∪(N\B):=by
     intro z _;by_cases h:z∈closedBall c R
     · exact Or.inl h
     · exact Or.inr ⟨outside h,fun h'=>h (bc h')⟩
   exact NormedSpace.unbounded_univ ℝ ℂ ((Metric.isBounded_closedBall.union b).subset everything)
 have non:(N\B).Nonempty:=by by_contra! h;exact unbounded (h ▸ Bornology.isBounded_empty)
 obtain ⟨z,zn⟩:=non
 have sc:(N\B)⊆Bᶜ:=fun _ h=>h.2
 have part:=connected.subset_connectedComponentIn zn sc
 have reg:connectedComponentIn Bᶜ z∈componentsIn Bᶜ:=mem_image_of_mem _ zn.2
 have eq:=split.2.1
 rw [←compl_eq_univ_sdiff] at eq
 rw [eq] at reg
 rcases reg with u|v
 · rw [u] at part;exact (unbounded (ub.subset part)).elim
 · rwa [mem_singleton_iff.mp v] at part
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Topology
namespace GenuineControlledDiskTaming
noncomputable section

/-- Deleting the rim of each intended chamber leaves a connected drawn
network, with one witness on its exterior side. These tests involve only
the original network, never any proposed filled interiors. If different
rims have a private edge then the closed filled chambers have EXACTLY
the prescribed intersections of their rims. Works for nonconvex and
arbitrarily curly Jordan rims, or any two-sided separating family. -/
theorem connected_exposed_rim_deletions_rule_out_every_hidden_overlap_between_all_filled_photographed_chambers
 {X I:Type*} [TopologicalSpace X](N:Set X)(B U V:I→Set X)
 (net:∀i,B i⊆N)(uo:∀i,IsOpen (U i))(vo:∀i,IsOpen (V i))
 (du:∀i,Disjoint (U i) (V i))(split:∀i,U i∪V i=(B i)ᶜ)
 (cc:∀i,IsPreconnected (U i))(cl:∀i,closure (U i)=U i∪B i)
 (surv:∀i,IsPreconnected (N\B i))(exposed:∀i,((N\B i)∩V i).Nonempty)
 (edge:∀i j,i≠j→(B j\B i).Nonempty):
 ∀i j,i≠j→closure (U i)∩closure (U j)=B i∩B j:=by
 have outside(i:I):N\B i⊆V i:=by
   apply (surv i).subset_right_of_subset_union (uo i) (vo i) (du i) _ (exposed i)
   rw [split];exact fun _ h=>h.2
 have noRim(i:I):Disjoint (U i) (B i):=by
   refine Set.disjoint_left.mpr fun x xu xb=>?_
   have m:x∈U i∪V i:=Or.inl xu;rw [split] at m;exact m xb
 have allRim(i j:I):Disjoint (U i) (B j):=by
   refine Set.disjoint_left.mpr fun x xu xb=>?_
   by_cases here:x∈B i
   · exact Set.disjoint_left.mp (noRim i) xu here
   · exact Set.disjoint_left.mp (du i) xu (outside i ⟨net j xb,here⟩)
 have other(i j:I)(ij:i≠j):U j⊆V i:=by
   obtain ⟨x,xb,noti⟩:=edge i j ij
   have xv:=outside i ⟨net j xb,noti⟩
   have xc:x∈closure (U j):=by rw [cl];exact Or.inr xb
   have hit:((V i)∩U j).Nonempty:=mem_closure_iff_nhds.mp xc _ ((vo i).mem_nhds xv)
   apply (cc j).subset_right_of_subset_union (uo i) (vo i) (du i) _ (by rwa [inter_comm])
   rw [split];exact fun x hj hb=>Set.disjoint_left.mp (allRim j i) hj hb
 intro i j ij
 rw [cl i,cl j]
 ext x;constructor
 · rintro ⟨xu|xb,yu|yb⟩
   · exact (Set.disjoint_left.mp (du i) xu (other i j ij yu)).elim
   · exact (Set.disjoint_left.mp (allRim i j) xu yb).elim
   · exact (Set.disjoint_left.mp (allRim j i) yu xb).elim
   · exact ⟨xb,yb⟩
 · rintro ⟨xb,yb⟩;exact ⟨Or.inr xb,Or.inr yb⟩
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
open CreditedExistingPlaneBoundaryExtension.OMA.PlanarSchoenfliesSource
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- This uses the genuine components identified by the plane Jordan theorem,
rather than arbitrary proposed child disks with a supplied non-overlap test. -/
theorem actual_bounded_jordan_sides_in_a_physical_network_share_precisely_their_measured_rims_if_deleting_each_outline_leaves_the_network_connected
 {I:Type*}(N:Set ℂ)(B U V:I→Set ℂ)(c:ℂ)(R:ℝ)
 (split:∀i,IsJordanSplit (B i) (U i) (V i))(ub:∀i,Bornology.IsBounded (U i))
 (net:∀i,B i⊆N)(closedRims:∀i,IsClosed (B i))(bc:∀i,B i⊆closedBall c R)
 (ex:(closedBall c R)ᶜ⊆N)(conn:∀i,IsPreconnected (N\B i))
 (privateEdge:∀i j,i≠j→(B j\B i).Nonempty):
 ∀i j,i≠j→closure (U i)∩closure (U j)=B i∩B j:=by
 classical
 have rows(i:I):IsOpen (U i) ∧ IsOpen (V i) ∧ Disjoint (U i) (V i) ∧ U i∪V i=(B i)ᶜ ∧ IsPreconnected (U i):=by
   obtain ⟨neq,co,_,_⟩:=split i
   rw [←compl_eq_univ_sdiff] at co
   have one:U i∈componentsIn (B i)ᶜ:=by rw [co];simp
   have two:V i∈componentsIn (B i)ᶜ:=by rw [co];simp
   obtain ⟨a,ha,aa⟩:=one;obtain ⟨b,hb,bb⟩:=two
   have ou:IsOpen (U i):=aa ▸ isOpen_component (closedRims i) a
   have ov:IsOpen (V i):=bb ▸ isOpen_component (closedRims i) b
   refine ⟨ou,ov,Set.disjoint_left.mpr ?_,?_,aa ▸ isPreconnected_connectedComponentIn⟩
   · intro x xu xv
     rw [←aa] at xu;rw [←bb] at xv
     exact neq (aa.symm.trans ((connectedComponentIn_eq xu).trans (connectedComponentIn_eq xv).symm) |>.trans bb)
   · ext x;constructor
     · rintro (xu|xv);exact connectedComponentIn_subset _ _ (aa.symm ▸ xu);exact connectedComponentIn_subset _ _ (bb.symm ▸ xv)
     · intro h
       have hit:connectedComponentIn (B i)ᶜ x∈componentsIn (B i)ᶜ:=mem_image_of_mem _ h
       rw [co] at hit
       rcases hit with u|v
       · exact Or.inl (u ▸ mem_connectedComponentIn h)
       · exact Or.inr ((mem_singleton_iff.mp v) ▸ mem_connectedComponentIn h)
 have exposed(i:I):((N\B i)∩V i).Nonempty:=by
   have out:=connected_retained_physical_camera_network_is_completely_on_the_unbounded_side_of_a_true_jordan_chamber N (B i) (U i) (V i) c R (split i) (ub i) (bc i) ex (conn i)
   have large:¬(univ:Set ℂ)⊆closedBall c R:=fun h=>NormedSpace.unbounded_univ ℝ ℂ (Metric.isBounded_closedBall.subset h)
   obtain ⟨x,_,xh⟩:=Set.not_subset.mp large
   have nx:x∈N\B i:=⟨ex xh,fun h=>xh (bc i h)⟩
   exact ⟨x,nx,out nx⟩
 exact connected_exposed_rim_deletions_rule_out_every_hidden_overlap_between_all_filled_photographed_chambers N B U V net (fun i=>(rows i).1) (fun i=>(rows i).2.1) (fun i=>(rows i).2.2.1) (fun i=>(rows i).2.2.2.1) (fun i=>(rows i).2.2.2.2) (fun i=>by rw [closure_eq_self_union_frontier,(split i).2.2.1]) conn exposed privateEdge
end
end GenuineControlledDiskTaming.MeshCrosscut
end

end A3ControlledPlanarChild

namespace A3ControlledPlanarChild
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- Coincident open/closed angular segments, with both room numbers in
Fin N, can only be the same room. The other arc is allowed to include its
two end marks; the first observation is strictly inside its own arc. -/
theorem an_interior_angular_read_of_a_finite_true_survey_sector_is_never_seen_on_any_other_closed_sector_or_its_endpoints
 (N:ℕ)(positive:0<N)(γ:ℤ→ℝ)(gm:StrictMono γ)(gp:∀k,γ (k+N)=γ k+2*Real.pi)
 (i j:Fin N)(x y:ℝ)(inside:x∈Ioo (γ i.val) (γ ((i.val:ℤ)+1)))(close:y∈Icc (γ j.val) (γ ((j.val:ℤ)+1)))
 (eq:Circle.exp x=Circle.exp y):i=j:=by
 obtain ⟨m,hit⟩:=equal_circle_observations_on_two_closed_consecutive_step_intervals_are_on_the_same_sector_or_their_actual_shared_endpoint N positive γ gm gp i.val j.val x y ⟨inside.1.le,inside.2.le⟩ close eq
 rcases hit with ⟨place,_⟩|⟨_,bad,_⟩|⟨_,bad,_⟩
 · have mset:=congrArg (fun x:ℤ=>x%(N:ℤ)) place
   have xx:(i.val:ℤ)%(N:ℤ)=(i.val:ℤ):=Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)
   have yy:(j.val:ℤ)%(N:ℤ)=(j.val:ℤ):=Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt)
   change ((j.val:ℤ)+m*N)%(N:ℤ)=(i.val:ℤ)%(N:ℤ) at mset
   have fin:(j.val:ℤ)=(i.val:ℤ):=by simpa [Int.add_emod,Int.mul_emod,xx,yy] using mset
   exact Fin.ext (by exact_mod_cast fin.symm)
 · exact (inside.2.ne bad).elim
 · exact (inside.1.ne bad.symm).elim

/-- Consequently each true cyclic outer observer arc contributes at least
one private physical point, whether or not its neighboring *inner* material
arc is angularly monotone. -/
theorem private_outer_midpoint_distinguishes_any_two_true_camera_rooms_from_only_the_actual_outer_wall_reading
 (N:ℕ)(positive:0<N)(γ:ℤ→ℝ)(gm:StrictMono γ)(gp:∀k,γ (k+N)=γ k+2*Real.pi)(R:ℝ)(pr:0<R)
 (B:Fin N→Set ℂ)(outer:∀(i:Fin N)(z:ℂ),‖z‖=R→(z∈B i ↔
    ∃y∈Icc (γ i.val) (γ ((i.val:ℤ)+1)),z=point R (Circle.exp y))):
 ∀i j:Fin N,i≠j→(B j\B i).Nonempty:=by
 intro i j ij
 let m:=(γ j.val+γ ((j.val:ℤ)+1))/2
 have gap:γ j.val<γ ((j.val:ℤ)+1):=gm (by omega)
 have inside:m∈Ioo (γ j.val) (γ ((j.val:ℤ)+1)):=⟨by dsimp [m];linarith,by dsimp [m];linarith⟩
 let z:=point R (Circle.exp m)
 have zn:‖z‖=R:=point_norm _ _ pr.le
 refine ⟨z,(outer j z zn).mpr ⟨m,⟨inside.1.le,inside.2.le⟩,rfl⟩,?_⟩
 intro h;obtain ⟨y,yb,yq⟩:=(outer i z zn).mp h
 exact ij (an_interior_angular_read_of_a_finite_true_survey_sector_is_never_seen_on_any_other_closed_sector_or_its_endpoints N positive γ gm gp j i m y inside yb (point_injective pr pr yq).2).symm
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
open CreditedExistingPlaneBoundaryExtension.OMA.PlanarSchoenfliesSource
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- For any finite cyclic physical last-exit book, there are NO hidden
intersections between the closures of two actual distinct bounded Jordan
rooms. Certify the incident curves with their two true tips, not a proposed
intersection condition on interiors. The two angular registrations may differ. -/
theorem arbitrary_faithfully_drawn_last_exit_disk_cameras_have_no_hidden_overlaps_between_any_of_their_true_bounded_jordan_rooms
 (N:ℕ)(three:3≤N)(α β r:ℤ→ℝ)(am:StrictMono α)(bm:StrictMono β)
 (ap:∀k,α (k+N)=α k+2*Real.pi)(bp:∀k,β (k+N)=β k+2*Real.pi)(rr:∀k,r (k+N)=r k)
 (R:ℝ)(pR:0<R)(w:C(RawRoundDisk,ℂ))(wi:Function.Injective w)(size:∀p,‖w p‖<R)
 (pos:∀k,0<r k)(gap:∀k,r k<R)(hit:∀k,w ⟨Circle.exp (α k),(Circle.exp _).norm_coe.le⟩=point (r k) (Circle.exp (β k)))
 (endray:∀k t,r k<t→point t (Circle.exp (β k))∉range w):
 let P(k:ℤ):=fun s=>w (labelAt (α k) (α (k+1)) s)
 let Q(k:ℤ):=fun s=>point R (sight (β k) (β (k+1)) s)
 let B(i:Fin N):=traced (P i.val) (Q i.val) '' squareRim
 ∀U V:Fin N→Set ℂ,(∀i,IsJordanSplit (B i) (U i) (V i))→(∀i,Bornology.IsBounded (U i))→
 ∀i j,i≠j→closure (U i)∩closure (U j)=B i∩B j:=by
 intro P Q B U V split bounded
 let ray(k:ℤ):=(fun t=>point t (Circle.exp (β k))) '' Icc (r k) R
 let net:=range w∪(ball (0:ℂ) R)ᶜ∪⋃i:Fin N,ray i.val
 let positive:0<N:=by omega
 have id(x y:ℝ):x+1*(y-x)=y:=by ring
 have hA(k:ℤ):P k 0=point (r k) (Circle.exp (β k)):=by simpa [P,labelAt] using hit k
 have hB(k:ℤ):P k 1=point (r (k+1)) (Circle.exp (β (k+1))):=by simpa only [P,labelAt,id] using hit (k+1)
 have hC(k:ℤ):Q k 0=point R (Circle.exp (β k)):=by simp [Q,sight]
 have hD(k:ℤ):Q k 1=point R (Circle.exp (β (k+1))):=by simp only [Q,sight,id]
 have rim(i:Fin N):B i=((P i.val '' Icc 0 1 ∪ Q i.val '' Icc 0 1)∪ray i.val)∪ray ((i.val:ℤ)+1):=
   full_four_sided_rim_is_exactly_the_two_measured_curves_and_two_closed_physical_spokes (P _) (Q _) _ _ R _ _ (gap _) (gap _) (hA _) (hB _) (hC _) (hD _)
 have perR:Function.Periodic r (N:ℤ):=rr
 have toNet(k:ℤ):ray k⊆net:=by
   let i:=periodIndex N positive k
   obtain ⟨m,turn⟩:=periodIndex_basis N positive k
   change (i.val:ℤ)+m*N=k at turn
   have rEq:r k=r i.val:=by rw [←turn];exact (perR.int_mul m) i.val
   have bEq:Circle.exp (β k)=Circle.exp (β i.val):=by rw [←turn,marked_turns N positive β bp];exact Circle.exp_eq_exp.mpr ⟨m,rfl⟩
   have rayEq:ray k=ray i.val:=by dsimp [ray];rw [rEq,bEq]
   intro z h;exact Or.inr ((subset_iUnion (fun i:Fin N=>ray i.val) i) (rayEq ▸ h))
 have oq(k:ℤ)(s:ℝ):‖Q k s‖=R:=point_norm _ _ pR.le
 have ins(i:Fin N):B i⊆net:=by
   rw [rim];rintro z (((⟨s,_,rfl⟩|⟨s,_,rfl⟩)|h)|h)
   · exact Or.inl (Or.inl (mem_range_self _))
   · apply Or.inl;apply Or.inr;change ¬Q i.val s∈ball _ R;rw [mem_ball,dist_zero_right,oq];exact lt_irrefl _
   · exact toNet _ h
   · exact toNet _ h
 have withinRay(k:ℤ):ray k⊆closedBall (0:ℂ) R:=by rintro _ ⟨t,tm,rfl⟩;rw [mem_closedBall,dist_zero_right,point_norm _ _ ((pos k).le.trans tm.1)];exact tm.2
 have radius(i:Fin N):B i⊆closedBall (0:ℂ) R:=by
   rw [rim];rintro z (((⟨s,_,rfl⟩|⟨s,_,rfl⟩)|h)|h)
   · rw [mem_closedBall,dist_zero_right];exact (size _).le
   · rw [mem_closedBall,dist_zero_right,oq]
   · exact withinRay _ h
   · exact withinRay _ h
 have outer(i:Fin N)(z:ℂ)(zz:‖z‖=R):z∈B i ↔ ∃y∈Icc (β i.val) (β ((i.val:ℤ)+1)),z=point R (Circle.exp y):=
   the_outer_wall_reads_the_exact_angular_interval_from_the_whole_physical_chamber_rim (P _) _ _ R _ _ (bm (by omega)) pR (pos _) (pos _) (gap _) (gap _) (hA _) (hB _) (fun s _=>size _) z zz
 have conn:=every_exact_four_edge_chamber_of_the_finite_last_exit_camera_graph_has_an_exposed_connected_exterior_network N three α β r am bm ap bp rr R pR w wi size pos gap hit endray
 exact actual_bounded_jordan_sides_in_a_physical_network_share_precisely_their_measured_rims_if_deleting_each_outline_leaves_the_network_connected net B U V 0 R split bounded ins (fun i=>(split i).2.2.1 ▸ isClosed_frontier) radius (fun _ h=>Or.inl (Or.inr (fun b=>h (ball_subset_closedBall b)))) conn (private_outer_midpoint_distinguishes_any_two_true_camera_rooms_from_only_the_actual_outer_wall_reading N positive β bm bp R pR B outer)
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open OMA.S_mo_395834 Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- The actual closed material square is a retract of the genuine round
model: keep a quarter-sized square inside it and clip the two readings
outside. This uses no polygon triangulation and no boundary regularity. -/
theorem one_closed_material_square_is_an_explicit_retract_of_a_round_material_disk:
 ∃a:C(Time×Time,RawRoundDisk),∃b:C(RawRoundDisk,Time×Time),∀q,b (a q)=q:=by
 let m(q:Time×Time):ℂ:=⟨q.1.val/2,q.2.val/2⟩
 have bound(q:Time×Time):‖m q‖≤1:=by
   have h:=Complex.norm_le_abs_re_add_abs_im (m q)
   change ‖m q‖≤|q.1.val/2|+|q.2.val/2| at h
   rw [abs_of_nonneg (div_nonneg q.1.property.1 (by norm_num)),abs_of_nonneg (div_nonneg q.2.property.1 (by norm_num))] at h
   linarith only [h,q.1.property.2,q.2.property.2]
 let a:C(Time×Time,RawRoundDisk):=⟨fun q=>⟨m q,bound q⟩,(show Continuous m by
   exact Complex.equivRealProdCLM.symm.continuous.comp (((continuous_subtype_val.comp continuous_fst).div_const 2).prodMk ((continuous_subtype_val.comp continuous_snd).div_const 2))).subtype_mk bound⟩
 let cl(z:ℝ):ℝ:=max 0 (min 1 (2*z))
 have ci(z:ℝ):cl z∈Icc 0 1:=⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
 have cc:Continuous cl:=continuous_const.max (continuous_const.min (continuous_const.mul continuous_id))
 let one:C(ℝ,Time):=⟨fun z=>⟨cl z,ci z⟩,cc.subtype_mk ci⟩
 let b:C(RawRoundDisk,Time×Time):=⟨fun p=>(one p.val.re,one p.val.im),
    (one.continuous.comp (Complex.continuous_re.comp continuous_subtype_val)).prodMk
    (one.continuous.comp (Complex.continuous_im.comp continuous_subtype_val))⟩
 have same(z:Time):cl (z.val/2)=z.val:=by
   change max 0 (min 1 (2*(z.val/2)))=z.val
   rw [show 2*(z.val/2)=z.val by ring,min_eq_right z.property.2,max_eq_right z.property.1]
 exact ⟨a,b,fun q=>Prod.ext (Subtype.ext (same q.1)) (Subtype.ext (same q.2))⟩

theorem every_continuous_self_reading_of_an_arbitrary_genuine_material_blank_has_a_fixed_original_label
 (P:Blank)(f:C(P.region,P.region)):∃p,f p=p:=by
 obtain ⟨a,b,h⟩:=one_closed_material_square_is_an_explicit_retract_of_a_round_material_disk
 let E:=P.disk.some
 let j:=a.comp (⟨E,E.continuous⟩:C(P.region,Time×Time))
 let k:=(⟨E.symm,E.symm.continuous⟩:C(Time×Time,P.region)).comp b
 have back(x:P.region):k (j x)=x:=by change E.symm (b (a (E x)))=x;rw [h,E.symm_apply_apply]
 obtain ⟨p,hp⟩:=every_continuous_self_reading_of_the_true_closed_raw_disk_has_a_fixed_material_label (j.comp (f.comp k))
 refine ⟨k p,?_⟩
 have e:=congrArg k hp;change k (j (f (k p)))=k p at e;rwa [back] at e
end
end GenuineControlledDiskTaming
end

section
open OMA.S_mo_395834 Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- All original raw labels, not just interior ones in a convex aperture.
The measured camera target can be any Hausdorff space and can have any
topological shape. The hypothesis only asks for local coordinates into
its actual subspace range. -/
theorem a_camera_locally_homeomorphic_onto_its_actual_range_cannot_globally_identify_different_labels_of_a_genuine_material_stock
 {Y:Type*}[TopologicalSpace Y][T2Space Y](P:Blank)(w:C(P.region,Y))
 (loc:IsLocalHomeomorph (fun p:P.region=>(⟨w p,mem_range_self p⟩:↥(range w)))):
 Function.Injective w:=by
 letI : ContractibleSpace Time:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩
 letI : LocallyPathConnectedSpace Time:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
 let E:=P.disk.some
 letI:CompactSpace P.region:=E.symm.compactSpace
 letI:ContractibleSpace P.region:=E.contractibleSpace
 letI:LocallyPathConnectedSpace P.region:=E.isOpenEmbedding.locallyPathConnectedSpace
 let j:C(P.region,↥(range w)):=⟨fun z=>⟨w z,mem_range_self z⟩,w.continuous.subtype_mk _⟩
 have cov:IsCoveringMap j:=isLocalHomeomorph_iff_isCoveringMap.mp loc
 intro x y he
 have jy:j y=j x:=Subtype.ext he.symm
 obtain ⟨s,⟨base,proj⟩,_⟩:=cov.existsUnique_continuousMap_lifts j x y jy
 obtain ⟨z,fixed⟩:=every_continuous_self_reading_of_an_arbitrary_genuine_material_blank_has_a_fixed_original_label P s
 have eq:(s:P.region→P.region)=id:=cov.eq_of_comp_eq s.continuous continuous_id (by simpa only [Function.comp_id] using proj) z fixed
 exact (congrFun eq x).symm.trans base

/-- Exact first tame-disk obligation for every original spatial drawing
admitting purely local relative coordinates in one camera, even one
following an arbitrary ambient recamera. The drawing itself is used;
there is no numerical approximation error, no convexity, no regularity
of its rim, no global chart on the raw disk and no a priori assertion
that the directional projection is faithful. -/
theorem a_locally_faithful_open_camera_onto_any_measured_shadow_supplies_exact_ambient_planarity_on_every_point_of_an_unmodified_original_blank
 (P:Blank)(G:C(P.region,Space))(Q:Space≃ₜSpace)
 (loc:IsLocalHomeomorph (fun p:P.region=>(⟨wetComplexRead (Q (G p)),mem_range_self p⟩:
   ↥(range (fun q:P.region=>wetComplexRead (Q (G q))))))):
 ∃E:Space≃ₜSpace,∀p:P.region,∃u:Plane,E (G p)=flat u:=by
 let f:=(⟨Q,Q.continuous⟩:C(Space,Space)).comp G
 let w:C(P.region,ℂ):=⟨fun p=>wetComplexRead (f p),wetComplexRead_ct.comp f.continuous⟩
 letI:CompactSpace P.region:=P.disk.some.symm.compactSpace
 have inj:=a_camera_locally_homeomorphic_onto_its_actual_range_cannot_globally_identify_different_labels_of_a_genuine_material_stock P w loc
 let h:C(P.region,ℝ):=⟨fun p=>|f p 2|,by fun_prop⟩
 let p0:P.region:=P.disk.some.symm (0,0)
 obtain ⟨q,_,top⟩:=isCompact_univ.exists_isMaxOn (show (univ:Set P.region).Nonempty from ⟨p0,mem_univ _⟩) h.continuous.continuousOn
 have b:0≤h q:=abs_nonneg _
 obtain ⟨A,matched,_⟩:=controlled_horizontal_return_of_an_injectively_shadowed_actual_compact_stock_implies_controlled_spatial_return_on_every_material_label f w inj
      (Homeomorph.refl ℂ) (fun _=>rfl) 0 (h q) le_rfl b (fun z=>by simp) (fun p=>top (mem_univ p))
 exact ⟨Q.trans A,fun p=>⟨roundComplexRead (w p),matched p⟩⟩
end
end GenuineControlledDiskTaming
end

section
open OMA.S_mo_395834 Set Metric Topology 
namespace GenuineControlledDiskTaming.ActualBlankBoundaryModels
noncomputable section
/- The round-square coordinate used below is reproduced from our earlier genuine
geometry of marked polygonal reference cells, not a new uniformization claim. -/
/-- Bounded convex filled reference cells have the exact physical marked disk chart,
including pointwise frontier recognition. -/
theorem every_closed_bounded_convex_reference_material_cell_has_a_marked_disk_chart
    (K:Set Plane)(co:Convex ℝ K)(kc:IsCompact K)(inside:(interior K).Nonempty):
    ∃E:(↥(closedBall (0:Plane) 1)) ≃ₜ K,∀x,(E x).val∈frontier K ↔ x.val∈sphere (0:Plane) 1:=by
  obtain ⟨H,_,closed,rim⟩:=exists_homeomorph_image_interior_closure_frontier_eq_unitBall co inside kc.isBounded
  rw [kc.isClosed.closure_eq] at closed
  have inv(x:Plane)(S:Set Plane):x∈(H '' S) ↔ H.symm x∈S:=by
    constructor
    · rintro ⟨y,hy,rfl⟩;simpa only [H.symm_apply_apply] using hy
    · intro hy;exact ⟨H.symm x,hy,H.apply_symm_apply x⟩
  let E:=H.symm.subtype (p:=fun x=>x∈closedBall (0:Plane) 1) (q:=fun x=>x∈K)
    (fun x=>by rw [←closed];exact inv x K)
  refine ⟨E,?_⟩
  intro x;change H.symm x.val∈frontier K ↔ x.val∈sphere (0:Plane) 1
  rw [←rim];exact (inv x.val (frontier K)).symm

def stockSquareCoordinates:Plane ≃ₜ ℝ×ℝ where
  toFun x:=(x 0,x 1)
  invFun x:=!₂[x.1,x.2]
  left_inv x:=by ext i;fin_cases i <;>rfl
  right_inv x:=by rfl
  continuous_toFun:=by fun_prop
  continuous_invFun:=by change Continuous (fun z:ℝ×ℝ=>WithLp.toLp 2 ![z.1,z.2]);fun_prop

def stockPhysicalUnitSquare:Set Plane:=
  stockSquareCoordinates ⁻¹' ((Icc 0 1:Set ℝ)×ˢ(Icc 0 1:Set ℝ))

theorem the_literal_physical_square_has_a_closed_disk_chart_and_its_frontier_is_exactly_its_four_true_sides:
    (∃E:(↥(closedBall (0:Plane) 1)) ≃ₜ ↥stockPhysicalUnitSquare,∀x,(E x).val∈frontier stockPhysicalUnitSquare ↔ x.val∈sphere (0:Plane) 1) ∧
    ∀z:Plane,z∈frontier stockPhysicalUnitSquare ↔ z∈stockPhysicalUnitSquare ∧
      (z 0=0 ∨ z 0=1 ∨ z 1=0 ∨ z 1=1):=by
  let U:=stockPhysicalUnitSquare
  have home:=stockSquareCoordinates
  have compact:IsCompact U:=stockSquareCoordinates.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have intEq:interior U=stockSquareCoordinates ⁻¹' ((Ioo 0 1:Set ℝ)×ˢ(Ioo 0 1:Set ℝ)):=by
    change interior (stockSquareCoordinates ⁻¹' _)=_
    rw [←stockSquareCoordinates.preimage_interior,interior_prod_eq,interior_Icc]
  have co:Convex ℝ U:=by
    intro x hx y hy a b ap bp sum
    have coord(i:Fin 2)(xm:x i∈Icc (0:ℝ) 1)(ym:y i∈Icc (0:ℝ) 1):
      a*x i+b*y i∈Icc (0:ℝ) 1:=(convex_Icc 0 1) xm ym ap bp sum
    exact ⟨coord 0 hx.1 hy.1,coord 1 hx.2 hy.2⟩
  have ins:(interior U).Nonempty:=by
    refine ⟨!₂[(1/2:ℝ),(1/2:ℝ)],?_⟩;rw [intEq]
    change (0<(1/2:ℝ) ∧ (1/2:ℝ)<1)∧(0<(1/2:ℝ)∧(1/2:ℝ)<1);norm_num
  refine ⟨every_closed_bounded_convex_reference_material_cell_has_a_marked_disk_chart U co compact ins,?_⟩
  intro z;change z∈frontier U ↔ _
  rw [frontier,compact.isClosed.closure_eq,intEq]
  change ((0≤z 0∧z 0≤1)∧(0≤z 1∧z 1≤1)) ∧ ¬((0<z 0∧z 0<1)∧(0<z 1∧z 1<1)) ↔
    ((0≤z 0∧z 0≤1)∧(0≤z 1∧z 1≤1)) ∧ _
  constructor
  · rintro ⟨h,no⟩;refine ⟨h,?_⟩;by_contra! h';apply no
    exact ⟨⟨lt_of_le_of_ne h.1.1 h'.1.symm,lt_of_le_of_ne h.1.2 h'.2.1⟩,
      lt_of_le_of_ne h.2.1 h'.2.2.1.symm,lt_of_le_of_ne h.2.2 h'.2.2.2⟩
  · rintro ⟨h,edge⟩;refine ⟨h,?_⟩;rintro ⟨⟨x0,x1⟩,y0,y1⟩;rcases edge with eq|eq|eq|eq <;>linarith

def stockProductToPlaneFilledSquare:(Time×Time) ≃ₜ ↥stockPhysicalUnitSquare where
  toFun p:=⟨stockSquareCoordinates.symm (p.1.val,p.2.val),p.1.property,p.2.property⟩
  invFun z:=(⟨z.val 0,z.property.1⟩,⟨z.val 1,z.property.2⟩)
  left_inv p:=rfl
  right_inv z:=by apply Subtype.ext;exact stockSquareCoordinates.symm_apply_apply z.val
  continuous_toFun:=by apply Continuous.subtype_mk;exact stockSquareCoordinates.symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  continuous_invFun:=by apply Continuous.prodMk <;>apply Continuous.subtype_mk <;>fun_prop

theorem every_actual_original_blank_has_a_closed_round_disk_coordinate_without_any_presupposed_rim_data
 (P:Blank):Nonempty ((↥(closedBall (0:Plane) 1))≃ₜP.region):=by
 obtain ⟨H,_⟩:=the_literal_physical_square_has_a_closed_disk_chart_and_its_frontier_is_exactly_its_four_true_sides.1
 exact ⟨(H.trans stockProductToPlaneFilledSquare.symm).trans P.disk.some.symm⟩

/-- An abstract topological homeomorphism of planar sets preserves their
genuine ambient interiors, even if neither set is convex or bounded. -/
theorem planar_subset_homeomorphisms_recognize_the_ordinary_ambient_interior_on_both_sides
 {S T:Set Plane}(H:↥S≃ₜ↥T)(x:S):x.val∈interior S ↔ (H x).val∈interior T:=by
 have one {A B:Set Plane}(J:↥A≃ₜ↥B)(p:A)(hp:p.val∈interior A):(J p).val∈interior B:=by
   let i:C(↥(interior A),A):=⟨fun z=>⟨z.val,interior_subset z.property⟩,continuous_subtype_val.subtype_mk _⟩
   let w:C(↥(interior A),Plane):=⟨fun z=>(J (i z)).val,continuous_subtype_val.comp (J.continuous.comp i.continuous)⟩
   have inj:Function.Injective w:=by intro a b h;exact Subtype.ext (congrArg (fun z:A=>z.val) (J.injective (Subtype.ext h)))
   have op:=ActualFoldingGrid.every_injective_continuous_drawing_of_an_open_original_planar_material_set_into_the_plane_is_a_genuine_open_embedding isOpen_interior w inj
   have cover:range w⊆B:=by rintro _ ⟨z,rfl⟩;exact (J (i z)).property
   have mem:(J p).val∈range w:=⟨⟨p.val,hp⟩,rfl⟩
   exact interior_mono cover (op.isOpen_range.interior_eq.symm ▸ mem)
 exact ⟨one H x,fun m=>by simpa only [H.symm_apply_apply] using one H.symm (H x) m⟩
end
end GenuineControlledDiskTaming.ActualBlankBoundaryModels
end

section
open OMA.S_mo_395834 Set Metric Topology 
open GenuineControlledDiskTaming.ActualBlankBoundaryModels
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- This coordinate records the *entire* original four-sided perimeter,
so injectivity of a measured perimeter below is checked across corners
and between distant sides, without imposing injectivity inside. -/
theorem square_rim_has_a_true_global_circle_coordinate:
 ∃h:C(Circle,ℝ×ℝ),Function.Injective h ∧ range h=squareRim:=by
 obtain ⟨⟨E,edge⟩,sides⟩:=the_literal_physical_square_has_a_closed_disk_chart_and_its_frontier_is_exactly_its_four_true_sides
 let L:=roundComplexRead
 let j:C(Circle,↥(closedBall (0:Plane) 1)):=⟨fun z=>⟨L z.val,by rw [Metric.mem_closedBall,dist_zero_right,L.norm_map,z.norm_coe]⟩,
  (L.continuous.comp continuous_subtype_val).subtype_mk (fun z : Circle => by change L z.val ∈ closedBall (0:Plane) 1;rw [Metric.mem_closedBall,dist_zero_right,L.norm_map,z.norm_coe])⟩
 let h:C(Circle,ℝ×ℝ):=⟨fun z=>stockSquareCoordinates (E (j z)).val,stockSquareCoordinates.continuous.comp (continuous_subtype_val.comp (E.continuous.comp j.continuous))⟩
 refine ⟨h,?_,?_⟩
 · intro x y he
   have e:=stockSquareCoordinates.injective he
   have g:=E.injective (Subtype.ext e)
   apply Subtype.ext;apply L.injective;exact congrArg Subtype.val g
 · ext x;constructor
   · rintro ⟨z,rfl⟩
     have sw:(E (j z)).val∈frontier stockPhysicalUnitSquare:=(edge _).mpr (by rw [mem_sphere_zero_iff_norm];change ‖L z.val‖=1;rw [L.norm_map,z.norm_coe])
     obtain ⟨mm,oo⟩:=(sides _).mp sw
     exact ⟨mm.1,mm.2,by change _=0 ∨ _=1 ∨ _=0 ∨ _=1;rcases oo with A|B|C|D;exact Or.inr (Or.inr (Or.inl A));exact Or.inr (Or.inr (Or.inr B));exact Or.inl C;exact Or.inr (Or.inl D)⟩
   · intro m
     let y:=stockSquareCoordinates.symm x
     have ym:y∈stockPhysicalUnitSquare:=by change stockSquareCoordinates (stockSquareCoordinates.symm x)∈((Icc 0 1 : Set ℝ) ×ˢ (Icc 0 1 : Set ℝ));rw [stockSquareCoordinates.apply_symm_apply];exact ⟨m.1,m.2.1⟩
     let v:=E.symm ⟨y,ym⟩
     have s:y∈frontier stockPhysicalUnitSquare:=by
       apply (sides _).mpr;refine ⟨ym,?_⟩
       change x.1=0 ∨ x.1=1 ∨ x.2=0 ∨ x.2=1
       rcases m.2.2 with A|B|C|D;exact Or.inr (Or.inr (Or.inl A));exact Or.inr (Or.inr (Or.inr B));exact Or.inl C;exact Or.inr (Or.inl D)
     have vv:v.val∈sphere (0:Plane) 1:=(edge v).mp (by change (E (E.symm ⟨y,ym⟩)).val∈frontier stockPhysicalUnitSquare;rw [E.apply_symm_apply];exact s)
     let z:Circle:=⟨L.symm v.val,by change L.symm v.val∈sphere (0:ℂ) 1;rw [mem_sphere_zero_iff_norm,L.symm.norm_map];exact mem_sphere_zero_iff_norm.mp vv⟩
     have jz:j z=v:=Subtype.ext (L.apply_symm_apply _)
     refine ⟨z,?_⟩;change stockSquareCoordinates (E (j z)).val=x
     rw [jz];change stockSquareCoordinates (E (E.symm _)).val=x
     rw [E.apply_symm_apply];exact stockSquareCoordinates.apply_symm_apply _

theorem every_closed_four_sided_continuously_and_faithfully_drawn_chamber_outline_is_exactly_a_jordan_curve
 (f:C(ℝ×ℝ,ℂ))(fi:InjOn f squareRim):Nonempty (Circle≃ₜ↥(f '' squareRim)):=by
 obtain ⟨h,hi,hr⟩:=square_rim_has_a_true_global_circle_coordinate
 have mem(z:Circle):h z∈squareRim:=hr ▸ mem_range_self z
 let g:Circle→↥(f '' squareRim):=fun z=>⟨f (h z),⟨h z,mem z,rfl⟩⟩
 have gc:Continuous g:=(f.continuous.comp h.continuous).subtype_mk (fun z => ⟨h z,mem z,rfl⟩)
 have gi:Function.Injective g:=fun a b eq=>hi (fi (mem a) (mem b) (congrArg Subtype.val eq))
 have onto:Function.Surjective g:=by
   rintro ⟨_,x,hx,rfl⟩;obtain ⟨z,hz⟩:=hr.symm ▸ hx;exact ⟨z,Subtype.ext (congrArg f hz)⟩
 exact ⟨(isHomeomorph_iff_continuous_bijective.mpr ⟨gc,gi,onto⟩).homeomorph⟩
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Only boundary labels are constrained. The rest of the camera may travel
arbitrarily far and need not be injective. For a missed center z the
opposite unit direction of its displacement gives a disk self-map.
A fixed label is on the physical perimeter, contradicting its small error. -/
theorem every_continuous_raw_disk_photo_with_pointwise_rim_control_hits_the_whole_eroded_disk_without_any_control_of_interior_marks
 (w:C(RawRoundDisk,ℂ))(d:ℝ)(rim:∀p:RawRoundDisk,‖p.val‖=1 → dist (w p) p.val≤d):
 closedBall (0:ℂ) (1-d) ⊆ range w:=by
 intro z hz
 rw [mem_closedBall,dist_zero_right] at hz
 by_contra miss
 let u:C(RawRoundDisk,ℂ):=⟨fun p=>w p-z,w.continuous.sub continuous_const⟩
 have nz(p:RawRoundDisk):u p≠0:=by
   intro eq;exact miss ⟨p,sub_eq_zero.mp eq⟩
 let r(p:RawRoundDisk):ℂ:=(‖u p‖:ℝ)
 have nr(p:RawRoundDisk):r p≠0:=by
   apply Complex.ofReal_ne_zero.mpr;exact norm_ne_zero_iff.mpr (nz p)
 let g(p:RawRoundDisk):ℂ:= -(u p/r p)
 have normg(p:RawRoundDisk):‖g p‖=1:=by
   dsimp [g,r];rw [norm_neg,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr (nz p))]
 have cg:Continuous g:=(u.continuous.div (Complex.continuous_ofReal.comp u.continuous.norm) nr).neg
 let f:C(RawRoundDisk,RawRoundDisk):=⟨fun p=>⟨g p,(normg p).le⟩,cg.subtype_mk _⟩
 obtain ⟨p,hf⟩:=every_continuous_self_reading_of_the_true_closed_raw_disk_has_a_fixed_material_label f
 have gp:g p=p.val:=congrArg Subtype.val hf
 have bd:‖p.val‖=1:=gp ▸ normg p
 have mul:r p*p.val = -(u p):=by
   rw [←gp];change r p * -(u p/r p) = -(u p);field_simp [nr p]
 have eq:(1+r p)*p.val = p.val-w p+z:=by rw [add_mul,one_mul,mul];change p.val-(w p-z)=_;ring
 have np:‖(1+r p)*p.val‖=1+‖u p‖:=by
   rw [norm_mul,bd,mul_one];change ‖(1:ℂ)+(‖u p‖:ℝ)‖=_
   rw [←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
 have bound:=norm_add_le (p.val-w p) z
 rw [←eq,np] at bound
 have diff:‖p.val-w p‖≤d:=by simpa only [←dist_eq_norm,dist_comm p.val (w p)] using rim p bd
 linarith only [bound,diff,hz,norm_pos_iff.mpr (nz p)]
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Outermost exposed physical rim labels in *arbitrary* injective planar
shadows. Even with many disjoint intersections of a ray and the shadow,
its final contact lies on the actual material rim, and the rest of the
ray is an honest exterior crosscut. Nothing depends on a star profile. -/
theorem arbitrary_embedded_disk_shadows_with_only_rim_registration_have_genuine_external_ray_crosscuts_to_nearby_original_rim_labels_in_every_direction
 (w:C(RawRoundDisk,ℂ))(inj:Function.Injective w)(d:ℝ)(small:d<1)
 (near:∀p:RawRoundDisk,‖p.val‖=1 → dist (w p) p.val≤d)(n:Circle):
 ∃r:ℝ,0<r ∧ ∃p:RawRoundDisk,‖p.val‖=1 ∧ w p=(r:ℂ)*(n:ℂ) ∧ |r-1|≤d ∧ dist p.val (n:ℂ)≤2*d ∧
 ∀s:ℝ,r<s→(s:ℂ)*(n:ℂ)∉range w:=by
 have dc:IsCompact {z:ℂ|‖z‖≤1}:=by simpa [closedBall,dist_zero_right] using isCompact_closedBall (0:ℂ) 1
 letI:CompactSpace RawRoundDisk:=isCompact_iff_compactSpace.mp dc
 let K:=range w;have kc:IsCompact K:=isCompact_range w.continuous
 obtain ⟨U,ub⟩:=kc.isBounded.subset_closedBall (0:ℂ)
 let ray:ℝ→ℂ:=fun t=>(t:ℂ)*(n:ℂ)
 have cr:Continuous ray:=Complex.continuous_ofReal.mul continuous_const
 have nm(r:ℝ)(p:0≤r):‖ray r‖=r:=by dsimp [ray];rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p,n.norm_coe,mul_one]
 have top(r:ℝ)(rp:0≤r)(m:ray r∈K):r≤U:=by have b:=ub m;rw [mem_closedBall,dist_zero_right,nm r rp] at b;exact b
 let S:=Icc (0:ℝ) U ∩ ray ⁻¹' K
 have sc:IsCompact S:=isCompact_Icc.inter_right (kc.isClosed.preimage cr)
 let s:=1-d
 have sp:0<s:=sub_pos.mpr small
 have hit:ray s∈K:=by
   apply every_continuous_raw_disk_photo_with_pointwise_rim_control_hits_the_whole_eroded_disk_without_any_control_of_interior_marks w d near
   rw [mem_closedBall,dist_zero_right,nm s sp.le]
 have sm:s∈S:=⟨⟨sp.le,top s sp.le hit⟩,hit⟩
 obtain ⟨r,m,largest⟩:=sc.exists_isMaxOn ⟨s,sm⟩ (continuousOn_id : ContinuousOn (fun x:ℝ=>x) S)
 have rp:0<r:=sp.trans_le (largest sm)
 have outside(t:ℝ)(rt:r<t):ray t∉K:=by intro yes;exact (not_le.mpr rt) (largest (show t∈S from ⟨⟨(rp.trans rt).le,top t (rp.trans rt).le yes⟩,yes⟩))
 obtain ⟨p,hp⟩:=m.2
 let V:Set ℂ:={x|‖x‖<1}
 let j:C(↥V,RawRoundDisk):=⟨fun x=>⟨x.val,x.property.le⟩,continuous_subtype_val.subtype_mk (fun x:↥V=>(show ‖x.val‖<1 from x.property).le)⟩
 have ij:Function.Injective j:=fun _ _ h=>Subtype.ext (congrArg (fun x:RawRoundDisk=>x.val) h)
 have op:=open_range_of_a_true_injective_unparametrized_complex_surface_patch (show IsOpen V from isOpen_lt continuous_norm continuous_const) (w.comp j) (inj.comp ij)
 have rim:‖p.val‖=1:=by
  refine le_antisymm p.property (le_of_not_gt ?_);intro inside
  have mem:ray r∈range (w.comp j):=⟨⟨p.val,inside⟩,hp⟩
  have b:=cr.continuousAt (op.mem_nhds mem)
  obtain ⟨h,hpos,ballroom⟩:=Metric.mem_nhds_iff.mp b
  have member:r+h/2∈ball r h:=by rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity)];linarith
  obtain ⟨z,hz⟩:=ballroom member
  exact outside (r+h/2) (by linarith) ⟨j z,hz⟩
 have rn:‖w p‖=r:=hp ▸ nm _ rp.le
 have cmp:=dist_norm_norm_le (w p) p.val;rw [Real.dist_eq,rn,rim] at cmp
 have b:|r-1|≤d:=cmp.trans (by simpa only [dist_eq_norm] using near p rim)
 have tip:dist (w p) (n:ℂ)=|r-1|:=by
   rw [hp,dist_eq_norm];change ‖(r:ℂ)*(n:ℂ)-(n:ℂ)‖=_
   rw [show (r:ℂ)*(n:ℂ)-(n:ℂ)=((r-1:ℝ):ℂ)*(n:ℂ) by push_cast;ring,norm_mul,Complex.norm_real,Real.norm_eq_abs,n.norm_coe,mul_one]
 refine ⟨r,rp,p,rim,hp,b,?_,outside⟩
 have k:=dist_triangle p.val (w p) (n:ℂ);rw [dist_comm p.val (w p),tip] at k;linarith only [k,near p rim,b]
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- A common angular modulus at every rim position.  The near mark
need not be a continuous or consistently chosen function of the far mark. -/
theorem one_uniform_chord_tolerance_puts_all_near_unit_circle_labels_in_the_prescribed_short_angular_windows
 (η:ℝ)(ep:0<η):∃h:ℝ,0<h ∧ ∀a b:Circle,dist (a:ℂ) (b:ℂ)<h→|Complex.arg ((a/b:Circle):ℂ)|<η:=by
 have at1:ContinuousAt Complex.arg (1:ℂ):=Complex.continuousAt_arg (by left;simp)
 obtain ⟨h,hp,rule⟩:=Metric.continuousAt_iff.mp at1 η ep
 refine ⟨h,hp,?_⟩;intro a b near
 have eq:dist ((a/b:Circle):ℂ) 1=dist (a:ℂ) (b:ℂ):=by
   rw [Circle.coe_div,dist_eq_norm,dist_eq_norm,show (a:ℂ)/(b:ℂ)-1=((a:ℂ)-(b:ℂ))/(b:ℂ) by field_simp [Circle.coe_ne_zero]]
   rw [norm_div,b.norm_coe,div_one]
 have nearOne:dist ((a/b:Circle):ℂ) 1<h:=by rw [eq];exact near
 have k:=rule nearOne
 simpa only [Real.dist_eq,Complex.arg_one,sub_zero] using k

/-- Entire consecutive spoke order, including the wrap-around seam,
for a rough planar photograph.  The external ray may intersect the
disk many times below the marked radius; only its genuine *last* contact is used. -/
theorem every_injective_disk_with_only_raw_rim_error_control_and_arbitrary_interior_motion_has_a_full_cyclically_ordered_finite_exterior_crosscut_book_even_if_the_shoreline_backtracks
 (N:ℕ)(positive:0<N):∃δ:ℝ,0<δ ∧ ∀(w:C(RawRoundDisk,ℂ)),Function.Injective w→
 (∀p:RawRoundDisk,‖p.val‖=1 → dist (w p) p.val≤δ)→
 ∃α r:ℤ→ℝ,StrictMono α ∧ (∀i,α (i+N)=α i+2*Real.pi) ∧ (∀i,r (i+N)=r i) ∧
 ∀i:ℤ,0<r i ∧ |r i-1|≤δ ∧ |α i-i*(2*Real.pi/N)|<(2*Real.pi/N)/4 ∧
    w ⟨Circle.exp (α i),(Circle.exp (α i)).norm_coe.le⟩=(r i:ℂ)*(Circle.exp (i*(2*Real.pi/N)):ℂ) ∧
    ∀s:ℝ,r i<s→(s:ℂ)*(Circle.exp (i*(2*Real.pi/N)):ℂ)∉range w:=by
 have np:0<(N:ℝ):=by exact_mod_cast positive
 let L:=2*Real.pi/N;have lp:0<L:=div_pos (mul_pos (by norm_num) Real.pi_pos) np
 obtain ⟨h,hp,rule⟩:=one_uniform_chord_tolerance_puts_all_near_unit_circle_labels_in_the_prescribed_short_angular_windows (L/4) (by linarith)
 let δ:=min (1/8:ℝ) (h/4);have pd:0<δ:=lt_min (by norm_num) (by linarith)
 have small:δ<1/4:=(min_le_left _ _).trans_lt (by norm_num)
 have chord:2*δ<h:=by have dh:δ≤h/4:=min_le_right _ _;linarith
 refine ⟨δ,pd,?_⟩;intro w wi near
 choose r rp p rim hit width nearLabel beyond using
   arbitrary_embedded_disk_shadows_with_only_rim_registration_have_genuine_external_ray_crosscuts_to_nearby_original_rim_labels_in_every_direction w wi δ (by linarith) near
 let A(z:Circle):Circle:=⟨(p z).val,mem_sphere_zero_iff_norm.mpr (rim z)⟩
 let e(z:Circle):=Complex.arg ((A z/z:Circle):ℂ)
 have ed(z:Circle):|e z|<L/4:=rule (A z) z ((nearLabel z).trans_lt chord)
 have positioned(z:Circle):z*Circle.exp (e z)=A z:=by
   change z*Circle.exp (Complex.arg ((A z/z:Circle):ℂ))=A z
   rw [Circle.exp_arg,mul_comm,div_mul_cancel]
 let n(i:ℤ):=Circle.exp ((i:ℝ)*L)
 let α(i:ℤ):=(i:ℝ)*L+e (n i)
 have period(i:ℤ):((i+N:ℤ):ℝ)*L=i*L+2*Real.pi:=by
   push_cast;dsimp [L];field_simp [np.ne']
 have wrap(i:ℤ):n (i+N)=n i:=by change Circle.exp (((i+N:ℤ):ℝ)*L)=n i;rw [period];exact Circle.periodic_exp _
 have exactMark(i:ℤ):Circle.exp (α i)=A (n i):=by
   change Circle.exp ((i:ℝ)*L+e (n i))=A (n i);rw [Circle.exp_add];exact positioned _
 refine ⟨α,fun i=>r (n i),?_,?_,fun i=>congrArg r (wrap i),?_⟩
 · intro i j ij
   have ints:(i:ℝ)+1≤j:=by exact_mod_cast (show i+1≤j by omega)
   have gap:=mul_le_mul_of_nonneg_right ints lp.le
   have lo:-(L/4)≤e (n j):=(abs_le.mp (ed (n j)).le).1
   have hi:e (n i)≤L/4:=(abs_le.mp (ed (n i)).le).2
   change (i:ℝ)*L+e (n i)<(j:ℝ)*L+e (n j);nlinarith
 · intro i;unfold α;rw [period,wrap];ring
 · intro i;refine ⟨rp _,width _,?_,?_,beyond _⟩
   · change |(i:ℝ)*L+e (n i)-i*L|<L/4;simpa only [add_sub_cancel_left] using ed (n i)
   · have k:(⟨(Circle.exp (α i):ℂ),(Circle.exp (α i)).norm_coe.le⟩:RawRoundDisk)=p (n i):=
        Subtype.ext (congrArg (fun z:Circle=>(z:ℂ)) (exactMark i))
     rw [k];exact hit _
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- An otherwise arbitrary interior reading may be very far from its
own nominal label. As long as its open-disk restriction is injective,
every enclosing observation ball for the material perimeter encloses
the full photograph. No interior-to-boundary comparison is imposed. -/
theorem every_closed_observation_ball_containing_the_material_outline_contains_the_entire_disk_photo_from_open_interior_faithfulness_alone
 (w:C(RawRoundDisk,ℂ))(inside:InjOn w {p:RawRoundDisk|‖p.val‖<1})
 (c:ℂ)(R:ℝ)(rim:∀p:RawRoundDisk,‖p.val‖=1→w p∈closedBall c R):
 range w⊆closedBall c R:=by
 have cp:IsCompact {z:ℂ|‖z‖≤1}:=by simpa [closedBall,dist_zero_right] using isCompact_closedBall (0:ℂ) 1
 letI:CompactSpace RawRoundDisk:=isCompact_iff_compactSpace.mp cp
 have compact:=isCompact_range w.continuous
 let V:Set ℂ:={x|‖x‖<1}
 let j:C(↥V,RawRoundDisk):=⟨fun x=>⟨x.val,x.property.le⟩,continuous_subtype_val.subtype_mk _⟩
 have inject:Function.Injective (w.comp j):=by
   intro a b eq
   exact Subtype.ext (congrArg (fun p:RawRoundDisk=>p.val) (inside a.property b.property eq))
 have op:=open_range_of_a_true_injective_unparametrized_complex_surface_patch (show IsOpen V from isOpen_lt continuous_norm continuous_const) (w.comp j) inject
 have small:range (w.comp j)⊆range w:=by rintro _ ⟨x,rfl⟩;exact mem_range_self (j x)
 have per(z:ℂ)(hz:z∈frontier (range w)):‖z-c‖≤R:=by
   have zr:z∈range w:=compact.isClosed.closure_eq ▸ hz.1
   obtain ⟨p,hp⟩:=zr
   have edge:‖p.val‖=1:=by
     refine le_antisymm p.property (le_of_not_gt ?_);intro inn
     have inx:z∈range (w.comp j):=⟨⟨p.val,inn⟩,hp⟩
     exact hz.2 (interior_mono small (op.interior_eq.symm ▸ inx))
   simpa only [Metric.mem_closedBall,dist_eq_norm,hp] using rim p edge
 intro z hz
 rw [Metric.mem_closedBall,dist_eq_norm]
 exact Complex.norm_le_of_forall_mem_frontier_norm_le (f:=fun x:ℂ=>x-c) compact.isBounded
   ((differentiable_id.sub_const c).diffContOnCl) per (subset_closure hz)

theorem true_marked_rim_accuracy_sharply_sandwiches_a_photograph_with_arbitrarily_uncontrolled_interior_motion
 (w:C(RawRoundDisk,ℂ))(inside:InjOn w {p:RawRoundDisk|‖p.val‖<1})
 (d:ℝ)(near:∀p:RawRoundDisk,‖p.val‖=1→dist (w p) p.val≤d):
 closedBall (0:ℂ) (1-d) ⊆ range w ∧ range w ⊆ closedBall (0:ℂ) (1+d):=by
 refine ⟨every_continuous_raw_disk_photo_with_pointwise_rim_control_hits_the_whole_eroded_disk_without_any_control_of_interior_marks w d near,
    every_closed_observation_ball_containing_the_material_outline_contains_the_entire_disk_photo_from_open_interior_faithfulness_alone w inside 0 (1+d) ?_⟩
 intro p hp;rw [Metric.mem_closedBall,dist_zero_right]
 have tr:=dist_triangle (w p) p.val 0;rw [dist_zero_right,dist_zero_right,hp] at tr
 linarith only [tr,near p hp]
end
end GenuineControlledDiskTaming
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

theorem observer_chord_le_angular_difference (x y:ℝ):dist (Circle.exp x:ℂ) (Circle.exp y:ℂ)≤|x-y|:=by
 have h:=(lipschitzWith_circleMap (0:ℂ) 1).dist_le_mul x y
 simpa [circleMap,Circle.coe_exp,Real.dist_eq] using h

/-- All points of an arbitrary injective disk spanning the actual
four-edge mesh rim, not merely its drawn boundary, lie in the same local
room. The disk being filled need not be star-shaped or canonically
parameterized, and raw interior labels of the original camera need not
be close to their physical marks. -/
theorem every_genuine_topological_fill_of_a_small_measured_disk_mesh_chamber_stays_in_its_explicit_observer_room
 (w g:C(RawRoundDisk,ℂ))(inside:InjOn g {p:RawRoundDisk|‖p.val‖<1})(d L a b c:ℝ)(nn:0≤d)(lp:0<L)(ab:a≤b)
 (aa:|a-c|≤L/4)(bb:|b-(c+L)|≤L/4)(near:∀p:RawRoundDisk,‖p.val‖=1→dist (w p) p.val≤d)
 (matchRim:∀p:RawRoundDisk,‖p.val‖=1 →
   g p∈traced (fun s=>w (labelAt a b s)) (fun s=>point (1+2*d) (sight c (c+L) s)) '' squareRim):
 range g⊆closedBall (Circle.exp c:ℂ) (2*L+2*d):=by
 apply every_closed_observation_ball_containing_the_material_outline_contains_the_entire_disk_photo_from_open_interior_faithfulness_alone g inside
 intro p hp
 obtain ⟨⟨s,t⟩,m,h⟩:=matchRim p hp
 rw [←h]
 let P:=w (labelAt a b s)
 let Q:=point (1+2*d) (sight c (c+L) s)
 let Z:=closedBall (Circle.exp c:ℂ) (2*L+2*d)
 have metric:dist P (Circle.exp c:ℂ)≤2*L+2*d:=by
   let x:=a+s*(b-a)
   have s0 : 0 ≤ s :=m.1.1;have s1:s≤1:=m.1.2
   have ax:a≤x:=by dsimp [x];linarith only [mul_nonneg s0 (sub_nonneg.mpr ab)]
   have xb:x≤b:=by dsimp [x];nlinarith only [mul_nonneg (sub_nonneg.mpr s1) (sub_nonneg.mpr ab)]
   have diff:|x-c|≤2*L:=abs_le.mpr ⟨by linarith [(abs_le.mp aa).1],by linarith [(abs_le.mp bb).2]⟩
   have hd:=near (labelAt a b s) (Circle.exp _).norm_coe
   have tri:=dist_triangle P (Circle.exp x:ℂ) (Circle.exp c:ℂ)
   change dist P (Circle.exp x:ℂ)≤d at hd
   linarith only [tri,hd,observer_chord_le_angular_difference x c,diff,nn]
 have qmetric:dist Q (Circle.exp c:ℂ)≤2*L+2*d:=by
   let x:=c+s*((c+L)-c)
   have sl : 0 ≤ s*L :=mul_nonneg m.1.1 lp.le
   have su:s*L≤L:=by nlinarith only [mul_nonneg (sub_nonneg.mpr m.1.2) lp.le]
   have diff:|x-c|≤L:=by dsimp [x];rw [add_sub_cancel_left,add_sub_cancel_left,abs_of_nonneg sl];exact su
   have axial:dist Q (Circle.exp x:ℂ)=2*d:=by
     rw [dist_eq_norm];change ‖((1+2*d:ℝ):ℂ)*(Circle.exp x:ℂ)-(Circle.exp x:ℂ)‖=_
     rw [show ((1+2*d:ℝ):ℂ)*(Circle.exp x:ℂ)-(Circle.exp x:ℂ)=((2*d:ℝ):ℂ)*(Circle.exp x:ℂ) by push_cast;ring,norm_mul,(Circle.exp x).norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
   linarith only [dist_triangle Q (Circle.exp x:ℂ) (Circle.exp c:ℂ),axial,observer_chord_le_angular_difference x c,diff,lp]
 have conv:Convex ℝ Z:=convex_closedBall _ _
 have result:=conv (Metric.mem_closedBall.mpr metric) (Metric.mem_closedBall.mpr qmetric) (sub_nonneg.mpr m.2.1.2) m.2.1.1 (show (1-t)+t=1 by ring)
 simpa only [traced,Complex.real_smul] using result
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section
open CreditedExistingPlaneBoundaryExtension.OMA.PlanarSchoenfliesSource

theorem every_point_on_the_measured_camera_chamber_outline_lies_in_its_observer_room
 (w:C(RawRoundDisk,ℂ))(d L a b c:ℝ)(nn:0≤d)(lp:0<L)(ab:a≤b)
 (aa:|a-c|≤L/4)(bb:|b-(c+L)|≤L/4)(near:∀p:RawRoundDisk,‖p.val‖=1→dist (w p) p.val≤d):
 traced (fun s=>w (labelAt a b s)) (fun s=>point (1+2*d) (sight c (c+L) s)) '' squareRim⊆
 closedBall (Circle.exp c:ℂ) (2*L+2*d):=by
 rintro z ⟨⟨s,t⟩,m,rfl⟩
 let P:=w (labelAt a b s)
 let Q:=point (1+2*d) (sight c (c+L) s)
 let Z:=closedBall (Circle.exp c:ℂ) (2*L+2*d)
 have metric:dist P (Circle.exp c:ℂ)≤2*L+2*d:=by
   let x:=a+s*(b-a)
   have s0 : 0 ≤ s :=m.1.1;have s1:s≤1:=m.1.2
   have ax:a≤x:=by dsimp [x];linarith only [mul_nonneg s0 (sub_nonneg.mpr ab)]
   have xb:x≤b:=by dsimp [x];nlinarith only [mul_nonneg (sub_nonneg.mpr s1) (sub_nonneg.mpr ab)]
   have diff:|x-c|≤2*L:=abs_le.mpr ⟨by linarith [(abs_le.mp aa).1],by linarith [(abs_le.mp bb).2]⟩
   have hd:=near (labelAt a b s) (Circle.exp _).norm_coe
   have tri:=dist_triangle P (Circle.exp x:ℂ) (Circle.exp c:ℂ)
   change dist P (Circle.exp x:ℂ)≤d at hd
   linarith only [tri,hd,observer_chord_le_angular_difference x c,diff,nn]
 have qmetric:dist Q (Circle.exp c:ℂ)≤2*L+2*d:=by
   let x:=c+s*((c+L)-c)
   have sl : 0 ≤ s*L :=mul_nonneg m.1.1 lp.le
   have su:s*L≤L:=by nlinarith only [mul_nonneg (sub_nonneg.mpr m.1.2) lp.le]
   have diff:|x-c|≤L:=by dsimp [x];rw [add_sub_cancel_left,add_sub_cancel_left,abs_of_nonneg sl];exact su
   have axial:dist Q (Circle.exp x:ℂ)=2*d:=by
     rw [dist_eq_norm];change ‖((1+2*d:ℝ):ℂ)*(Circle.exp x:ℂ)-(Circle.exp x:ℂ)‖=_
     rw [show ((1+2*d:ℝ):ℂ)*(Circle.exp x:ℂ)-(Circle.exp x:ℂ)=((2*d:ℝ):ℂ)*(Circle.exp x:ℂ) by push_cast;ring,norm_mul,(Circle.exp x).norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
   linarith only [dist_triangle Q (Circle.exp x:ℂ) (Circle.exp c:ℂ),axial,observer_chord_le_angular_difference x c,diff,lp]
 have conv:Convex ℝ Z:=convex_closedBall _ _
 have result:=conv (Metric.mem_closedBall.mpr metric) (Metric.mem_closedBall.mpr qmetric) (sub_nonneg.mpr m.2.1.2) m.2.1.1 (show (1-t)+t=1 by ring)
 simpa only [traced,Complex.real_smul] using result

/-- All chambers use *one and the same* cyclic book of actual free-rim marks
and outside observers. The inner rim can reverse angle arbitrarily and no
bound on motion of any strictly interior material label is required. This
conclusion concerns the actual one-dimensional measured mesh, not a choice
of any compatible cell interiors or a small ambient motion yet. -/
theorem all_real_measured_disk_mesh_chambers_have_genuine_bounded_jordan_sides_in_arbitrarily_small_registered_observer_rooms
 (N:ℕ)(many:2≤N):∃d₀:ℝ,0<d₀ ∧ ∀δ:ℝ,0<δ→δ≤d₀→∀w:C(RawRoundDisk,ℂ),Function.Injective w→
 (∀p:RawRoundDisk,‖p.val‖=1→dist (w p) p.val≤δ) →
 let L:=2*Real.pi/N
 ∃α:ℤ→ℝ,StrictMono α ∧ (∀i,α (i+N)=α i+2*Real.pi) ∧ ∀i:ℤ,
 let P:=fun s=>w (labelAt (α i) (α (i+1)) s)
 let Q:=fun s=>point (1+2*δ) (sight (i*L) ((i+1:ℤ)*L) s)
 let F:=traced P Q
 Continuous F ∧ InjOn F squareRim ∧ ∃U V:Set ℂ, IsJordanSplit (F '' squareRim) U V ∧ Bornology.IsBounded U ∧ ¬Bornology.IsBounded V ∧ closure U⊆closedBall (Circle.exp (i*L):ℂ) (2*L+2*δ):=by
 obtain ⟨d₀,p₀,book⟩:=every_injective_disk_with_only_raw_rim_error_control_and_arbitrary_interior_motion_has_a_full_cyclically_ordered_finite_exterior_crosscut_book_even_if_the_shoreline_backtracks N (by omega)
 refine ⟨d₀,p₀,?_⟩;intro δ pd sub w wi near L
 obtain ⟨α,r,am,per,_,bounds⟩:=book w wi (fun p h=>(near p h).trans sub)
 have np:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
 have n2:2≤(N:ℝ):=by exact_mod_cast many
 have lp:0<L:=div_pos (by positivity) np
 have upper:L≤Real.pi:=by dsimp [L];apply (div_le_iff₀ np).mpr;nlinarith only [mul_nonneg (sub_nonneg.mpr n2) Real.pi_pos.le]
 have enclosed:range w⊆closedBall (0:ℂ) (1+δ):=(true_marked_rim_accuracy_sharply_sandwiches_a_photograph_with_arbitrarily_uncontrolled_interior_motion w wi.injOn δ near).2
 have norm(p:RawRoundDisk):‖w p‖<1+2*δ:=by have b:=enclosed (mem_range_self p);rw [mem_closedBall,dist_zero_right] at b;linarith
 refine ⟨α,am,per,?_⟩;intro i P Q F
 have axis:((i+1:ℤ):ℝ)*L=(i:ℝ)*L+L:=by push_cast;ring
 have ab:α i<α (i+1):=am (by omega)
 have a:|α i-(i:ℝ)*L|<L/4:=(bounds i).2.2.1
 have b:|α (i+1)-((i+1:ℤ):ℝ)*L|<L/4:=(bounds (i+1)).2.2.1
 have len:α (i+1)-α i<2*Real.pi:=by rw [axis] at b;linarith only [(abs_lt.mp a).1,(abs_lt.mp b).2,upper,Real.pi_pos]
 have rhi(k:ℤ):r k<1+2*δ:=by
   let p:RawRoundDisk:=⟨Circle.exp (α k),(Circle.exp _).norm_coe.le⟩
   have h:=norm p
   have val:w p=point (r k) (Circle.exp (k*(2*Real.pi/N))):=(bounds k).2.2.2.1
   rw [val,point_norm _ _ (bounds k).1.le] at h;exact h
 have res:=one_horizontal_chamber_of_any_original_disk_camera_has_a_faithful_four_edge_boundary_from_two_outmost_observed_marks_alone w wi (α i) (α (i+1)) ((i:ℝ)*L) (((i+1:ℤ):ℝ)*L) (1+2*δ) (r i) (r (i+1)) ab (by rw [axis];linarith) len (by rw [axis];linarith only [upper,Real.pi_pos]) (bounds i).1 (bounds (i+1)).1 (rhi i) (rhi (i+1)) norm
 have ident (x y:ℝ):x+1*(y-x)=y:=by ring
 obtain ⟨fc,fi⟩:=res (by simpa [L,labelAt,point,sight] using (bounds i).2.2.2.1)
    (by simpa only [labelAt,sight,point,ident] using (bounds (i+1)).2.2.2.1)
    (by simpa [L,point,sight] using (bounds i).2.2.2.2)
    (by simpa only [sight,point,ident] using (bounds (i+1)).2.2.2.2)
 obtain ⟨curve⟩:=every_closed_four_sided_continuously_and_faithfully_drawn_chamber_outline_is_exactly_a_jordan_curve ⟨F,fc⟩ fi
 obtain ⟨U,V,split,ub,vub⟩:=jordan_complex curve
 refine ⟨fc,fi,U,V,split,ub,vub,?_⟩
 have perBound:F '' squareRim⊆closedBall (Circle.exp (i*L):ℂ) (2*L+2*δ):=by
   change traced P (fun s=>point (1+2*δ) (sight ((i:ℝ)*L) (((i+1:ℤ):ℝ)*L) s)) '' squareRim⊆_
   rw [axis]
   exact every_point_on_the_measured_camera_chamber_outline_lies_in_its_observer_room w δ L (α i) (α (i+1)) ((i:ℝ)*L) pd.le lp ab.le a.le (by rw [←axis];exact b.le) near
 intro z hz;rw [Metric.mem_closedBall,dist_eq_norm]
 apply Complex.norm_le_of_forall_mem_frontier_norm_le (f:=fun x:ℂ=>x-(Circle.exp (i*L):ℂ)) ub ((differentiable_id.sub_const _).diffContOnCl) _ hz
 intro x fx;rw [split.2.2.1] at fx
 simpa only [Metric.mem_closedBall,dist_eq_norm] using perBound fx
end
end GenuineControlledDiskTaming.MeshCrosscut
end

end A3ControlledPlanarChild

namespace A3ControlledPlanarChild
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- All material points are tagged with their original labels, and all
outer observers with their actual positions. An open seam is the only
third sort: its endpoints already have labels of the first/second sort. -/
abbrev FullNetworkLabel (I:Type*)(R:ℝ):=RawRoundDisk ⊕ ({z:ℂ // R≤‖z‖} ⊕ (I × ↥(Ioo (0:ℝ) 1)))

def readWholePhysicalNetwork {I:Type*}(w:C(RawRoundDisk,ℂ))(r:I→ℝ)(n:I→Circle)(R:ℝ):
 FullNetworkLabel I R→ℂ
 | .inl p=>w p
 | .inr (.inl z)=>z.val
 | .inr (.inr (k,t))=>point (radial (r k) R t.val) (n k)

/-- One observed point recovers its actual physical label anywhere in the
complete disk-and-all-spokes graph. All encoded seam pairs, all possibly
backtracking in-disk material pairs, and all exterior observers are tested. -/
theorem one_global_mark_recovery_on_the_entire_material_outside_and_all_true_straight_open_crosscuts
 {I:Type*}(w:C(RawRoundDisk,ℂ))(wi:Function.Injective w)(r:I→ℝ)(n:I→Circle)(R:ℝ)
 (nr:Function.Injective n)(pos:∀k,0<r k)(gap:∀k,r k<R)(inner:∀p:RawRoundDisk,‖w p‖<R)
 (last:∀k t,r k<t→point t (n k)∉range w):Function.Injective (readWholePhysicalNetwork w r n R):=by
 have test (k:I)(t:↥(Ioo (0:ℝ) 1)):point (radial (r k) R t.val) (n k)∉range w ∧
   ‖point (radial (r k) R t.val) (n k)‖<R:=exposed_crosscut_interior (pos k) (gap k) t.property.1 t.property.2 (last k)
 have rad(k:I)(t:↥(Ioo (0:ℝ) 1)):0<radial (r k) R t.val:=by
   have h:radial (r k) R 0<radial (r k) R t.val:=radial_strict _ _ (gap k) t.property.1
   rw [radial_zero] at h;exact (pos k).trans h
 rintro (p|(z|⟨k,t⟩)) (q|(v|⟨j,u⟩)) eq
 · exact congrArg Sum.inl (wi eq)
 · change w p=v.val at eq;exact (not_lt.mpr v.property (eq ▸ inner p)).elim
 · change w p=point _ _ at eq;exact ((test j u).1 (eq ▸ mem_range_self p)).elim
 · change z.val=w q at eq;exact (not_lt.mpr z.property (eq.symm ▸ inner q)).elim
 · exact congrArg (fun z=>Sum.inr (Sum.inl z)) (Subtype.ext eq)
 · change z.val=point _ _ at eq;exact (not_lt.mpr z.property (eq.symm ▸ (test j u).2)).elim
 · change point _ _=w q at eq;exact ((test k t).1 (eq.symm ▸ mem_range_self q)).elim
 · change point _ _=v.val at eq;exact (not_lt.mpr v.property (eq ▸ (test k t).2)).elim
 · obtain ⟨dist,direct⟩:=point_injective (rad k t) (rad j u) eq
   have pair:k=j:=nr direct;subst j
   have time:t=u:=Subtype.ext ((radial_strict _ _ (gap k)).injective dist)
   subst u;rfl

/-- Its range literally is the physical disk, the entire outer observer
region, and the interiors of the measured radial segments. -/
theorem global_photographic_label_range {I:Type*}(w:C(RawRoundDisk,ℂ))(r:I→ℝ)(n:I→Circle)(R:ℝ):
 range (readWholePhysicalNetwork w r n R)=range w∪(ball (0:ℂ) R)ᶜ∪⋃k,((fun t:ℝ=>point (radial (r k) R t) (n k)) '' Ioo 0 1):=by
 ext z;constructor
 · rintro ⟨(p|(z|⟨k,t⟩)),rfl⟩
   · exact Or.inl (Or.inl (mem_range_self p))
   · refine Or.inl (Or.inr ?_);change z.val∉ball _ R;rw [mem_ball,dist_zero_right];exact not_lt.mpr z.property
   · exact Or.inr (mem_iUnion.mpr ⟨k,t.val,t.property,rfl⟩)
 · rintro ((⟨p,h⟩|ext)|arc)
   · exact ⟨Sum.inl p,h⟩
   · have h:R≤‖z‖:=by simpa only [mem_compl_iff,mem_ball,dist_zero_right,not_lt] using ext
     exact ⟨Sum.inr (Sum.inl ⟨z,h⟩),rfl⟩
   · obtain ⟨k,t,h,eq⟩:=mem_iUnion.mp arc;exact ⟨Sum.inr (Sum.inr (k,⟨t,h⟩)),eq⟩
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
open CreditedExistingPlaneBoundaryExtension.OMA.PlanarSchoenfliesSource
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- The measured *solid* central disk and entire unbounded observer exterior
can be included in the surveyed network. No point of the open filled chamber
collides with any part of either solid region or with any unmarked seam. -/
theorem a_true_bounded_jordan_room_is_disjoint_from_the_entire_surviving_network_and_its_closure_meets_it_in_exactly_its_complete_rim
 (N B U V:Set ℂ)(c:ℂ)(R:ℝ)(split:IsJordanSplit B U V)(ub:Bornology.IsBounded U)
 (bc:B⊆closedBall c R)(outside:(closedBall c R)ᶜ⊆N)(connected:IsPreconnected (N\B))(included:B⊆N):
 Disjoint U N ∧ closure U∩N=B:=by
 have beyond:=connected_retained_physical_camera_network_is_completely_on_the_unbounded_side_of_a_true_jordan_chamber N B U V c R split ub bc outside connected
 obtain ⟨neq,eq,bd,_⟩:=split
 rw [←compl_eq_univ_sdiff] at eq
 have first:U∈componentsIn Bᶜ:=by rw [eq];simp
 have last:V∈componentsIn Bᶜ:=by rw [eq];simp
 obtain ⟨a,ha,aa⟩:=first;obtain ⟨b,hb,bb⟩:=last
 have dis:Disjoint U N:=by
   apply Set.disjoint_left.mpr
   intro x xu xn
   have iu:x∈connectedComponentIn Bᶜ a:=aa.symm ▸ xu
   have off:x∉B:=connectedComponentIn_subset _ _ iu
   have xv:=beyond ⟨xn,off⟩
   have iv:x∈connectedComponentIn Bᶜ b:=bb.symm ▸ xv
   exact neq (aa.symm.trans ((connectedComponentIn_eq iu).trans (connectedComponentIn_eq iv).symm) |>.trans bb)
 refine ⟨dis,?_⟩;rw [closure_eq_self_union_frontier,bd];ext x
 constructor
 · rintro ⟨u|b,n⟩;exact (Set.disjoint_left.mp dis u n).elim;exact b
 · intro h;exact ⟨Or.inr h,included h⟩
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
open CreditedExistingPlaneBoundaryExtension.OMA.PlanarSchoenfliesSource
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- A free-rim-only closeness test suffices for one *embedded annular cell
mesh* of any requested finite resolution: the genuine bounded complementary
rooms not only are small, their closures intersect in precisely the measured
one-dimensional contacts. Nothing about the map inside the rim is assumed
aside from it being an embedding; no interior square fillings supplied. -/
theorem one_simultaneous_last_exit_measurement_preserves_all_raw_and_radial_registrations_jointly_with_the_exact_bounded_sides_and_cell_contacts
 (N:ℕ)(three:3≤N):∃d₀:ℝ,0<d₀ ∧ ∀δ:ℝ,0<δ→δ≤d₀→∀w:C(RawRoundDisk,ℂ),Function.Injective w→
 (∀p:RawRoundDisk,‖p.val‖=1→dist (w p) p.val≤δ) →
 let L:=2*Real.pi/N
 ∃α r:ℤ→ℝ,StrictMono α ∧ (∀i,α (i+N)=α i+2*Real.pi) ∧ (∀i,r (i+N)=r i) ∧
 (∀k,0<r k ∧ r k<1+2*δ ∧ |α k-(k:ℝ)*L|<L/4 ∧
    w ⟨Circle.exp (α k),(Circle.exp _).norm_coe.le⟩=point (r k) (Circle.exp ((k:ℝ)*L)) ∧
    ∀t,r k<t→point t (Circle.exp ((k:ℝ)*L))∉range w) ∧ (∀p:RawRoundDisk,‖w p‖<1+2*δ) ∧
 let F(i:Fin N):=traced (fun s=>w (labelAt (α i.val) (α ((i.val:ℤ)+1)) s))
    (fun s=>point (1+2*δ) (sight ((i.val:ℝ)*L) (((((i.val:ℤ)+1):ℤ):ℝ)*L) s))
 ∃U V:Fin N→Set ℂ,(∀i,Continuous (F i) ∧ InjOn (F i) squareRim ∧
     IsJordanSplit (F i '' squareRim) (U i) (V i) ∧ Bornology.IsBounded (U i) ∧ ¬Bornology.IsBounded (V i) ∧
     closure (U i)⊆closedBall (Circle.exp ((i.val:ℝ)*L):ℂ) (2*L+2*δ)) ∧
 (∀i j,i≠j→closure (U i)∩closure (U j)=(F i '' squareRim)∩(F j '' squareRim)):=by
 have many:2≤N:=by omega
 obtain ⟨d₀,p₀,book⟩:=every_injective_disk_with_only_raw_rim_error_control_and_arbitrary_interior_motion_has_a_full_cyclically_ordered_finite_exterior_crosscut_book_even_if_the_shoreline_backtracks N (by omega)
 refine ⟨d₀,p₀,?_⟩;intro δ pd sub w wi near L
 obtain ⟨α,r,am,per,rper,bounds⟩:=book w wi (fun p h=>(near p h).trans sub)
 have np:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
 have n2:2≤(N:ℝ):=by exact_mod_cast many
 have lp:0<L:=div_pos (by positivity) np
 have upper:L≤Real.pi:=by dsimp [L];apply (div_le_iff₀ np).mpr;nlinarith only [mul_nonneg (sub_nonneg.mpr n2) Real.pi_pos.le]
 have enclosed:range w⊆closedBall (0:ℂ) (1+δ):=(true_marked_rim_accuracy_sharply_sandwiches_a_photograph_with_arbitrarily_uncontrolled_interior_motion w wi.injOn δ near).2
 have norm(p:RawRoundDisk):‖w p‖<1+2*δ:=by have b:=enclosed (mem_range_self p);rw [mem_closedBall,dist_zero_right] at b;linarith
 have rhi(k:ℤ):r k<1+2*δ:=by
   let p:RawRoundDisk:=⟨Circle.exp (α k),(Circle.exp _).norm_coe.le⟩
   have h:=norm p
   have val:w p=point (r k) (Circle.exp (k*(2*Real.pi/N))):=(bounds k).2.2.2.1
   rw [val,point_norm _ _ (bounds k).1.le] at h;exact h
 refine ⟨α,r,am,per,rper,fun k=>⟨(bounds k).1,rhi k,(bounds k).2.2.1,(bounds k).2.2.2.1,(bounds k).2.2.2.2⟩,norm,?_⟩;intro F
 have each(i:Fin N):∃U V:Set ℂ,Continuous (F i) ∧ InjOn (F i) squareRim ∧
     IsJordanSplit (F i '' squareRim) U V ∧ Bornology.IsBounded U ∧ ¬Bornology.IsBounded V ∧
     closure U⊆closedBall (Circle.exp ((i.val:ℝ)*L):ℂ) (2*L+2*δ):=by
   let P:=fun s=>w (labelAt (α i.val) (α ((i.val:ℤ)+1)) s)
   let Q:=fun s=>point (1+2*δ) (sight ((i.val:ℝ)*L) (((((i.val:ℤ)+1):ℤ):ℝ)*L) s)
   let a:ℤ:=i.val
   change ∃U V:Set ℂ,Continuous (traced P Q) ∧ InjOn (traced P Q) squareRim ∧ IsJordanSplit (traced P Q '' squareRim) U V ∧ Bornology.IsBounded U ∧ ¬Bornology.IsBounded V ∧ closure U⊆closedBall (Circle.exp (a*L):ℂ) (2*L+2*δ)
   have axis:((a+1:ℤ):ℝ)*L=(a:ℝ)*L+L:=by push_cast;ring
   have ab:α a<α (a+1):=am (by omega)
   have nearLeft:|α a-(a:ℝ)*L|<L/4:=(bounds a).2.2.1
   have b:|α (a+1)-((a+1:ℤ):ℝ)*L|<L/4:=(bounds (a+1)).2.2.1
   have len:α (a+1)-α a<2*Real.pi:=by rw [axis] at b;linarith only [(abs_lt.mp nearLeft).1,(abs_lt.mp b).2,upper,Real.pi_pos]
   have res:=one_horizontal_chamber_of_any_original_disk_camera_has_a_faithful_four_edge_boundary_from_two_outmost_observed_marks_alone w wi (α a) (α (a+1)) ((a:ℝ)*L) (((a+1:ℤ):ℝ)*L) (1+2*δ) (r a) (r (a+1)) ab (by rw [axis];linarith) len (by rw [axis];linarith only [upper,Real.pi_pos]) (bounds a).1 (bounds (a+1)).1 (rhi a) (rhi (a+1)) norm
   have ident (x y:ℝ):x+1*(y-x)=y:=by ring
   obtain ⟨fc,fi⟩:=res (by simpa [L,labelAt,point,sight] using (bounds a).2.2.2.1)
      (by simpa only [labelAt,sight,point,ident] using (bounds (a+1)).2.2.2.1)
      (by simpa [L,point,sight] using (bounds a).2.2.2.2)
      (by simpa only [sight,point,ident] using (bounds (a+1)).2.2.2.2)
   obtain ⟨curve⟩:=every_closed_four_sided_continuously_and_faithfully_drawn_chamber_outline_is_exactly_a_jordan_curve ⟨traced P Q,fc⟩ fi
   obtain ⟨U,V,split,ub,vub⟩:=jordan_complex curve
   refine ⟨U,V,fc,fi,split,ub,vub,?_⟩
   have perBound:traced P Q '' squareRim⊆closedBall (Circle.exp (a*L):ℂ) (2*L+2*δ):=by
     change traced P (fun s=>point (1+2*δ) (sight ((a:ℝ)*L) (((a+1:ℤ):ℝ)*L) s)) '' squareRim⊆_
     rw [axis]
     exact every_point_on_the_measured_camera_chamber_outline_lies_in_its_observer_room w δ L (α a) (α (a+1)) ((a:ℝ)*L) pd.le lp ab.le nearLeft.le (by rw [←axis];exact b.le) near
   intro z hz;rw [Metric.mem_closedBall,dist_eq_norm]
   apply Complex.norm_le_of_forall_mem_frontier_norm_le (f:=fun x:ℂ=>x-(Circle.exp (a*L):ℂ)) ub ((differentiable_id.sub_const _).diffContOnCl) _ hz
   intro x fx;rw [split.2.2.1] at fx
   simpa only [Metric.mem_closedBall,dist_eq_norm] using perBound fx
 choose U V rows using each
 refine ⟨U,V,rows,?_⟩
 let β:=fun k:ℤ=>(k:ℝ)*L
 have bm:StrictMono β:=by intro i j ij;exact mul_lt_mul_of_pos_right (by exact_mod_cast ij) lp
 have bp(k:ℤ):β (k+N)=β k+2*Real.pi:=by dsimp [β];push_cast;dsimp [L];field_simp [np.ne'] <;> ring
 exact arbitrary_faithfully_drawn_last_exit_disk_cameras_have_no_hidden_overlaps_between_any_of_their_true_bounded_jordan_rooms N three α β r am bm per bp rper (1+2*δ) (by linarith) w wi norm (fun k=>(bounds k).1) rhi (fun k=>(bounds k).2.2.2.1) (fun k=>(bounds k).2.2.2.2) U V (fun i=>(rows i).2.2.1) (fun i=>(rows i).2.2.2.1)
end
end GenuineControlledDiskTaming.MeshCrosscut
open Set Metric Topology 
open CreditedExistingPlaneBoundaryExtension.OMA.PlanarSchoenfliesSource
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- For any finite cyclic physical last-exit book, there are NO hidden
intersections between the closures of two actual distinct bounded Jordan
rooms. Certify the incident curves with their two true tips, not a proposed
intersection condition on interiors. The two angular registrations may differ. -/
theorem no_open_filled_camera_room_can_meet_any_of_the_photographed_material_solid_exterior_observers_or_every_other_measured_wall
 (N:ℕ)(three:3≤N)(α β r:ℤ→ℝ)(am:StrictMono α)(bm:StrictMono β)
 (ap:∀k,α (k+N)=α k+2*Real.pi)(bp:∀k,β (k+N)=β k+2*Real.pi)(rr:∀k,r (k+N)=r k)
 (R:ℝ)(pR:0<R)(w:C(RawRoundDisk,ℂ))(wi:Function.Injective w)(size:∀p,‖w p‖<R)
 (pos:∀k,0<r k)(gap:∀k,r k<R)(hit:∀k,w ⟨Circle.exp (α k),(Circle.exp _).norm_coe.le⟩=point (r k) (Circle.exp (β k)))
 (endray:∀k t,r k<t→point t (Circle.exp (β k))∉range w):
 let P(k:ℤ):=fun s=>w (labelAt (α k) (α (k+1)) s)
 let Q(k:ℤ):=fun s=>point R (sight (β k) (β (k+1)) s)
 let B(i:Fin N):=traced (P i.val) (Q i.val) '' squareRim
 ∀U V:Fin N→Set ℂ,(∀i,IsJordanSplit (B i) (U i) (V i))→(∀i,Bornology.IsBounded (U i))→
 ∀i,Disjoint (U i) (range (readWholePhysicalNetwork w (fun k:Fin N=>r k.val) (fun k:Fin N=>Circle.exp (β k.val)) R)):=by
 intro P Q B U V split bounded
 let ray(k:ℤ):=(fun t=>point t (Circle.exp (β k))) '' Icc (r k) R
 let net:=range w∪(ball (0:ℂ) R)ᶜ∪⋃i:Fin N,ray i.val
 let positive:0<N:=by omega
 have id(x y:ℝ):x+1*(y-x)=y:=by ring
 have hA(k:ℤ):P k 0=point (r k) (Circle.exp (β k)):=by simpa [P,labelAt] using hit k
 have hB(k:ℤ):P k 1=point (r (k+1)) (Circle.exp (β (k+1))):=by simpa only [P,labelAt,id] using hit (k+1)
 have hC(k:ℤ):Q k 0=point R (Circle.exp (β k)):=by simp [Q,sight]
 have hD(k:ℤ):Q k 1=point R (Circle.exp (β (k+1))):=by simp only [Q,sight,id]
 have rim(i:Fin N):B i=((P i.val '' Icc 0 1 ∪ Q i.val '' Icc 0 1)∪ray i.val)∪ray ((i.val:ℤ)+1):=
   full_four_sided_rim_is_exactly_the_two_measured_curves_and_two_closed_physical_spokes (P _) (Q _) _ _ R _ _ (gap _) (gap _) (hA _) (hB _) (hC _) (hD _)
 have perR:Function.Periodic r (N:ℤ):=rr
 have toNet(k:ℤ):ray k⊆net:=by
   let i:=periodIndex N positive k
   obtain ⟨m,turn⟩:=periodIndex_basis N positive k
   change (i.val:ℤ)+m*N=k at turn
   have rEq:r k=r i.val:=by rw [←turn];exact (perR.int_mul m) i.val
   have bEq:Circle.exp (β k)=Circle.exp (β i.val):=by rw [←turn,marked_turns N positive β bp];exact Circle.exp_eq_exp.mpr ⟨m,rfl⟩
   have rayEq:ray k=ray i.val:=by dsimp [ray];rw [rEq,bEq]
   intro z h;exact Or.inr ((subset_iUnion (fun i:Fin N=>ray i.val) i) (rayEq ▸ h))
 have oq(k:ℤ)(s:ℝ):‖Q k s‖=R:=point_norm _ _ pR.le
 have ins(i:Fin N):B i⊆net:=by
   rw [rim];rintro z (((⟨s,_,rfl⟩|⟨s,_,rfl⟩)|h)|h)
   · exact Or.inl (Or.inl (mem_range_self _))
   · apply Or.inl;apply Or.inr;change ¬Q i.val s∈ball _ R;rw [mem_ball,dist_zero_right,oq];exact lt_irrefl _
   · exact toNet _ h
   · exact toNet _ h
 have withinRay(k:ℤ):ray k⊆closedBall (0:ℂ) R:=by rintro _ ⟨t,tm,rfl⟩;rw [mem_closedBall,dist_zero_right,point_norm _ _ ((pos k).le.trans tm.1)];exact tm.2
 have radius(i:Fin N):B i⊆closedBall (0:ℂ) R:=by
   rw [rim];rintro z (((⟨s,_,rfl⟩|⟨s,_,rfl⟩)|h)|h)
   · rw [mem_closedBall,dist_zero_right];exact (size _).le
   · rw [mem_closedBall,dist_zero_right,oq]
   · exact withinRay _ h
   · exact withinRay _ h
 have conn:=every_exact_four_edge_chamber_of_the_finite_last_exit_camera_graph_has_an_exposed_connected_exterior_network N three α β r am bm ap bp rr R pR w wi size pos gap hit endray
 have sub:range (readWholePhysicalNetwork w (fun k:Fin N=>r k.val) (fun k:Fin N=>Circle.exp (β k.val)) R)⊆net:=by
   rw [global_photographic_label_range]
   rintro z (h|h)
   · exact Or.inl h
   · obtain ⟨k,t,tm,rfl⟩:=mem_iUnion.mp h
     apply toNet k.val
     refine ⟨radial (r k.val) R t,⟨?_,?_⟩,rfl⟩
     · simpa only [radial_zero] using ((radial_strict _ _ (gap k.val)).monotone tm.1.le)
     · simpa only [radial_one] using ((radial_strict _ _ (gap k.val)).monotone tm.2.le)
 intro i
 have result:=a_true_bounded_jordan_room_is_disjoint_from_the_entire_surviving_network_and_its_closure_meets_it_in_exactly_its_complete_rim net (B i) (U i) (V i) 0 R (split i) (bounded i) (radius i) (fun _ h=>Or.inl (Or.inr (fun b=>h (ball_subset_closedBall b)))) (conn i) (ins i)
 exact result.1.mono_right sub
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

def movingSourceAngle (a b c d s t:ℝ):ℝ:=(1-t)*(a+s*(b-a))+t*(c+s*(d-c))
def referenceSector (a b c d R:ℝ)(p:ℝ×ℝ):ℂ:=
 point (radial 1 R p.2) (Circle.exp (movingSourceAngle a b c d p.1 p.2))
def squareDomain:Set (ℝ×ℝ):=Icc 0 1 ×ˢ Icc 0 1

/-- At every fixed radius the two angular walls retain their order and
the sector width stays below a full turn. Thus an ordinary source
quadrilateral with different raw inner marks and outer observation
marks is already a true embedded disk, unlike the physical loft which
need only be injective on its boundary. -/
theorem reference_sector_with_different_raw_and_outer_angular_marks_has_one_genuine_injective_chart
 (a b c d R:ℝ)(ab:a<b)(cd:c<d)(abs:b-a<2*Real.pi)(cds:d-c<2*Real.pi)(wide:1<R):
 Continuous (referenceSector a b c d R) ∧ InjOn (referenceSector a b c d R) squareDomain:=by
 have cw:Continuous (referenceSector a b c d R):=by
   unfold referenceSector point radial movingSourceAngle;fun_prop
 refine ⟨cw,?_⟩;rintro ⟨s,t⟩ ms ⟨s',t'⟩ mt eq
 have pos(u:ℝ)(tu:0≤u):0<radial 1 R u:=by
   apply lt_of_lt_of_le zero_lt_one;simpa using (radial_strict 1 R wide).monotone tu
 obtain ⟨r,n⟩:=point_injective (pos t ms.2.1) (pos t' mt.2.1) eq
 have same:t=t':=(radial_strict 1 R wide).injective r
 subst t'
 let low:=(1-t)*a+t*c
 let hig:=(1-t)*b+t*d
 have zero:0≤t:=ms.2.1;have one:0≤1-t:=sub_nonneg.mpr ms.2.2
 have width:hig-low=(1-t)*(b-a)+t*(d-c):=by dsimp [hig,low];ring
 have widthPos:0<hig-low:=by
   rw [width]
   by_cases e:t=0
   · rw [e];simp [sub_pos.mpr ab]
   · exact add_pos_of_nonneg_of_pos (mul_nonneg one (sub_nonneg.mpr ab.le)) (mul_pos (lt_of_le_of_ne zero (Ne.symm e)) (sub_pos.mpr cd))
 have short:hig-low<2*Real.pi:=by
   have h : 0 < min (2*Real.pi-(b-a)) (2*Real.pi-(d-c)):=lt_min (sub_pos.mpr abs) (sub_pos.mpr cds)
   have x:=mul_le_mul_of_nonneg_left (min_le_left (2*Real.pi-(b-a)) (2*Real.pi-(d-c))) one
   have y:=mul_le_mul_of_nonneg_left (min_le_right (2*Real.pi-(b-a)) (2*Real.pi-(d-c))) zero
   rw [width];nlinarith only [x,y,h]
 have lin(u:ℝ):movingSourceAngle a b c d u t=low+u*(hig-low):=by dsimp [movingSourceAngle,low,hig];ring
 have mem(u:ℝ)(hu:u∈Icc (0:ℝ) 1):movingSourceAngle a b c d u t∈Icc low hig:=by
   rw [lin];constructor
   · linarith only [mul_nonneg hu.1 widthPos.le]
   · nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) widthPos.le]
 have angles:=Circle.exp_injOn_Icc short (mem s ms.1) (mem s' mt.1) n
 rw [lin,lin] at angles
 exact Prod.ext (mul_right_cancel₀ widthPos.ne' (add_left_cancel angles)) rfl
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

def readWholeReferenceNetwork (N:ℕ)(α β:ℤ→ℝ)(R:ℝ):FullNetworkLabel (Fin N) R→ℂ
 | .inl p=>p.val
 | .inr (.inl z)=>z.val
 | .inr (.inr (k,t))=>point (radial 1 R t.val) (Circle.exp ((1-t.val)*α k.val+t.val*β k.val))

/-- At every intermediate physical radius, the twisted reference rays remain
in cyclic order. This rules out hidden seam collisions even when the inner
and outer rim labels have different angular back-registration. -/
theorem faithful_single_network_calibration_of_the_original_unfilled_disk_exterior_and_all_warped_reference_wall_interiors
 (N:ℕ)(positive:0<N)(α β:ℤ→ℝ)(am:StrictMono α)(bm:StrictMono β)
 (ap:∀k,α (k+N)=α k+2*Real.pi)(bp:∀k,β (k+N)=β k+2*Real.pi)(R:ℝ)(wide:1<R):
 Function.Injective (readWholeReferenceNetwork N α β R):=by
 let W:=fun (k:Fin N)(t:↥(Ioo (0:ℝ) 1))=>point (radial 1 R t.val) (Circle.exp ((1-t.val)*α k.val+t.val*β k.val))
 have size(k:Fin N)(t:↥(Ioo (0:ℝ) 1)):1<‖W k t‖ ∧ ‖W k t‖<R:=by
   have lo:1<radial 1 R t.val:=by simpa using radial_strict _ _ wide t.property.1
   have hi:radial 1 R t.val<R:=by simpa using radial_strict _ _ wide t.property.2
   dsimp [W];rw [point_norm _ _ (zero_lt_one.trans lo).le];exact ⟨lo,hi⟩
 have walls (k j:Fin N)(t u:↥(Ioo (0:ℝ) 1))(eq:W k t=W j u):k=j ∧ t=u:=by
   have pos(v:↥(Ioo (0:ℝ) 1)):0<radial 1 R v.val:=zero_lt_one.trans (by simpa using radial_strict _ _ wide v.property.1)
   obtain ⟨eqRad,angles⟩:=point_injective (pos t) (pos u) eq
   have tu:t=u:=Subtype.ext ((radial_strict _ _ wide).injective eqRad);subst u
   let γ:=fun p:ℤ=>(1-t.val)*α p+t.val*β p
   have gm:StrictMono γ:=by
     intro a b h;dsimp [γ];exact add_lt_add (mul_lt_mul_of_pos_left (am h) (sub_pos.mpr t.property.2)) (mul_lt_mul_of_pos_left (bm h) t.property.1)
   have gp(i:ℤ):γ (i+N)=γ i+2*Real.pi:=by dsimp [γ];rw [ap,bp];ring
   obtain ⟨m,ang⟩:=Circle.exp_eq_exp.mp angles
   change γ (k.val:ℤ)=γ (j.val:ℤ)+(m:ℝ)*(2*Real.pi) at ang
   have ij:=gm.injective (ang.trans (marked_turns N positive γ gp j.val m).symm)
   have nn:(N:ℤ)≠0:=by exact_mod_cast positive.ne'
   have mod:=congrArg (fun x:ℤ=>x%(N:ℤ)) ij
   have kk:(k.val:ℤ)%(N:ℤ)=(k.val:ℤ):=Int.emod_eq_of_lt (by positivity) (by exact_mod_cast k.isLt)
   have jj:(j.val:ℤ)%(N:ℤ)=(j.val:ℤ):=Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt)
   change (k.val:ℤ)%(N:ℤ)=((j.val:ℤ)+m*N)%(N:ℤ) at mod
   have fin:(k.val:ℤ)=(j.val:ℤ):=by simpa [Int.add_emod,Int.mul_emod,kk,jj] using mod
   exact ⟨Fin.ext (by exact_mod_cast fin),rfl⟩
 rintro (p|(z|⟨k,t⟩)) (q|(v|⟨j,u⟩)) eq
 · exact congrArg Sum.inl (Subtype.ext eq)
 · change p.val=v.val at eq;have:=eq ▸ p.property;linarith [v.property]
 · change p.val=W j u at eq;have:=eq ▸ p.property;linarith [(size j u).1]
 · change z.val=q.val at eq;have:=eq.symm ▸ q.property;linarith [z.property]
 · exact congrArg (fun z=>Sum.inr (Sum.inl z)) (Subtype.ext eq)
 · change z.val=W j u at eq;have:=eq ▸ z.property;linarith [(size j u).2]
 · change W k t=q.val at eq;have:=eq.symm ▸ q.property;linarith [(size k t).1]
 · change W k t=v.val at eq;have:=eq.symm ▸ v.property;linarith [(size k t).2]
 · obtain ⟨kj,tu⟩:=walls k j t u eq;subst j;subst u;rfl
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- All observer longitudes, not just a finite collection of samples,
are actually covered by the finitely many moving source strips. -/
theorem every_circle_read_has_a_finite_consecutive_periodic_angular_interval
 (N:ℕ)(positive:0<N)(γ:ℤ→ℝ)(gm:StrictMono γ)(per:∀k,γ (k+N)=γ k+2*Real.pi)(x:ℝ):
 ∃i:Fin N,∃y:ℝ,y∈Icc (γ i.val) (γ ((i.val:ℤ)+1)) ∧ Circle.exp x=Circle.exp y:=by
 have pp:0<2*Real.pi:=by positivity
 obtain ⟨m,hm⟩:=exists_nat_gt ((|γ 0|+|x|+1)/(2*Real.pi))
 have big:= (div_lt_iff₀ pp).mp hm
 have plus:γ (0+(m:ℤ)*N)=γ 0+(m:ℝ)*(2*Real.pi):=by simpa using marked_turns N positive γ per 0 (m:ℤ)
 have minus:γ (0+(-(m:ℤ))*N)=γ 0-(m:ℝ)*(2*Real.pi):=by simpa [sub_eq_add_neg] using marked_turns N positive γ per 0 (-(m:ℤ))
 have high:x<γ (0+(m:ℤ)*N):=by rw [plus];linarith only [big,le_abs_self x,neg_abs_le (γ 0)]
 have low:γ (0+(-(m:ℤ))*N) ≤ x:=by rw [minus];linarith only [big,neg_abs_le x,le_abs_self (γ 0)]
 obtain ⟨j,hj,hmax⟩:=Int.exists_greatest_of_bdd (P:=fun k=>γ k≤x)
   ⟨0+(m:ℤ)*N,fun k h=>gm.le_iff_le.mp (h.trans high.le)⟩ ⟨_,low⟩
 have hj':x<γ (j+1):=by by_contra! h;have o:=hmax (j+1) h;omega
 have nz:0<(N:ℤ):=by exact_mod_cast positive
 let u:=j%(N:ℤ);let q:=j/(N:ℤ)
 have un:0≤u:=Int.emod_nonneg _ nz.ne'
 have ub:u<(N:ℤ):=Int.emod_lt_of_pos _ nz
 have jump:u+q*N=j:=by dsimp [u,q];rw [mul_comm];exact Int.emod_add_mul_ediv _ _
 let i:Fin N:=⟨u.toNat,by exact_mod_cast (show (u.toNat:ℤ)<N by rw [Int.toNat_of_nonneg un];exact ub)⟩
 have iu:(i.val:ℤ)=u:=Int.toNat_of_nonneg un
 let y:=x-(q:ℝ)*(2*Real.pi)
 refine ⟨i,y,?_,Circle.exp_eq_exp.mpr ⟨q,by dsimp [y];ring⟩⟩
 have lo:=marked_turns N positive γ per u q
 have hi:=marked_turns N positive γ per (u+1) q
 rw [jump] at lo
 rw [show u+1+q*N=j+1 by omega] at hi
 rw [iu];exact ⟨by dsimp [y];linarith only [lo,hj],by dsimp [y];linarith only [hi,hj']⟩

theorem finite_warped_reference_rooms_cover_the_whole_annulus_between_raw_stock_and_the_fixed_outer_observer
 (N:ℕ)(positive:0<N)(α β:ℤ→ℝ)(am:StrictMono α)(bm:StrictMono β)
 (ap:∀k,α (k+N)=α k+2*Real.pi)(bp:∀k,β (k+N)=β k+2*Real.pi)
 (R:ℝ)(wide:1<R)(z:ℂ)(lo:1≤‖z‖)(hi:‖z‖≤R):
 ∃i:Fin N,∃p∈squareDomain,referenceSector (α i.val) (α ((i.val:ℤ)+1)) (β i.val) (β ((i.val:ℤ)+1)) R p=z:=by
 let t:=(‖z‖-1)/(R-1)
 have den:0<R-1:=sub_pos.mpr wide
 have tl:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have th:t≤1:=by dsimp [t];apply (div_le_iff₀ den).mpr;linarith
 let γ:=fun k:ℤ=>(1-t)*α k+t*β k
 have mono:StrictMono γ:=by
   intro i j ij;dsimp [γ]
   by_cases e:t=0
   · simpa [e] using am ij
   · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (am.monotone ij.le) (sub_nonneg.mpr th)) (mul_lt_mul_of_pos_left (bm ij) (lt_of_le_of_ne tl (Ne.symm e)))
 have per(k:ℤ):γ (k+N)=γ k+2*Real.pi:=by dsimp [γ];rw [ap,bp];ring
 obtain ⟨i,y,inside,ang⟩:=every_circle_read_has_a_finite_consecutive_periodic_angular_interval N positive γ mono per (Complex.arg z)
 let k:ℤ:=i.val
 have gap:0<γ (k+1)-γ k:=sub_pos.mpr (mono (by omega))
 let s:=(y-γ k)/(γ (k+1)-γ k)
 have sl:0 ≤ s:=div_nonneg (sub_nonneg.mpr inside.1) gap.le
 have sh:s≤1:=by apply (div_le_iff₀ gap).mpr;linarith only [inside.2]
 have rad:radial 1 R t=‖z‖:=by dsimp [radial,t];field_simp;ring
 have whereAt:movingSourceAngle (α k) (α (k+1)) (β k) (β (k+1)) s t=y:=by
   change (1-t)*(α k+s*(α (k+1)-α k))+t*(β k+s*(β (k+1)-β k))=_
   rw [show (1-t)*(α k+s*(α (k+1)-α k))+t*(β k+s*(β (k+1)-β k))=γ k+s*(γ (k+1)-γ k) by dsimp [γ];ring]
   dsimp [s];field_simp;ring
 refine ⟨i,(s,t),⟨⟨sl,sh⟩,tl,th⟩,?_⟩
 change point (radial 1 R t) (Circle.exp (movingSourceAngle (α k) (α (k+1)) (β k) (β (k+1)) s t))=_
 rw [rad,whereAt,←ang];exact Complex.norm_mul_exp_arg_mul_I z
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- Distinct actual moving-walled source cells only coincide on exactly
matching radial seam parameters. No circular cut is privileged. -/
theorem equal_reference_annulus_cell_points_force_the_same_two_dimensional_label_or_one_shared_radial_wall
 (N:ℕ)(positive:0<N)(α β:ℤ→ℝ)(am:StrictMono α)(bm:StrictMono β)
 (ap:∀k,α (k+N)=α k+2*Real.pi)(bp:∀k,β (k+N)=β k+2*Real.pi)
 (R:ℝ)(wide:1<R)(i j:ℤ)(s t u v:ℝ)(p:(s,t)∈squareDomain)(q:(u,v)∈squareDomain)
 (eq:referenceSector (α i) (α (i+1)) (β i) (β (i+1)) R (s,t)=
      referenceSector (α j) (α (j+1)) (β j) (β (j+1)) R (u,v)):
 t=v ∧ ∃m:ℤ,(j+m*N=i ∧ s=u) ∨ (j+m*N=i+1 ∧ s=1 ∧ u=0) ∨ (j+1+m*N=i ∧ s=0 ∧ u=1):=by
 have pos (v:ℝ)(t0:0≤v):0<radial 1 R v:=zero_lt_one.trans_le (by simpa using (radial_strict 1 R wide).monotone t0)
 obtain ⟨eqRad,angles⟩:=point_injective (pos _ p.2.1) (pos _ q.2.1) eq
 have tv:t=v:=(radial_strict 1 R wide).injective eqRad;subst v
 refine ⟨rfl,?_⟩
 let γ:=fun k:ℤ=>(1-t)*α k+t*β k
 have tl:0≤t:=p.2.1;have th:0≤1-t:=sub_nonneg.mpr p.2.2
 have gm:StrictMono γ:=by
   intro i j ij;dsimp [γ];by_cases e:t=0
   · simpa [e] using am ij
   · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (am.monotone ij.le) th) (mul_lt_mul_of_pos_left (bm ij) (lt_of_le_of_ne tl (Ne.symm e)))
 have gp(k:ℤ):γ (k+N)=γ k+2*Real.pi:=by dsimp [γ];rw [ap,bp];ring
 let θ:=fun (k:ℤ)(u:ℝ)=>γ k+u*(γ (k+1)-γ k)
 have lin(k:ℤ)(q:ℝ):movingSourceAngle (α k) (α (k+1)) (β k) (β (k+1)) q t=θ k q:=by dsimp [movingSourceAngle,θ,γ];ring
 change Circle.exp (movingSourceAngle _ _ _ _ _ _)=Circle.exp (movingSourceAngle _ _ _ _ _ _) at angles
 rw [lin,lin] at angles
 have gap (k:ℤ):0<γ (k+1)-γ k:=sub_pos.mpr (gm (by omega))
 have mono (k:ℤ):StrictMono (θ k):=by intro a b ab;dsimp [θ];exact add_lt_add_right (mul_lt_mul_of_pos_right ab (gap k)) _
 have zero(k:ℤ):θ k 0=γ k:=by simp [θ]
 have one(k:ℤ):θ k 1=γ (k+1):=by simp [θ]
 have rangeθ(k:ℤ)(q:ℝ)(m:q∈Icc (0:ℝ) 1):θ k q∈Icc (γ k) (γ (k+1)):=by
   refine ⟨?_,?_⟩
   · rw [←zero k];exact (mono k).monotone m.1
   · rw [←one k];exact (mono k).monotone m.2
 obtain ⟨m,win⟩:=equal_circle_observations_on_two_closed_consecutive_step_intervals_are_on_the_same_sector_or_their_actual_shared_endpoint N positive γ gm gp i j _ _ (rangeθ i s p.1) (rangeθ j u q.1) angles
 refine ⟨m,?_⟩
 rcases win with ⟨eq,read⟩|⟨eq,x,y⟩|⟨eq,x,y⟩
 · refine Or.inl ⟨eq,(mono i).injective ?_⟩
   have a:=marked_turns N positive γ gp j m;rw [eq] at a
   have b:=marked_turns N positive γ gp (j+1) m;rw [show j+1+m*N=i+1 by omega] at b
   rw [read];dsimp [θ];rw [a,b];ring
 · exact Or.inr (Or.inl ⟨eq,(mono i).injective (x.trans (one i).symm),(mono j).injective (y.trans (zero j).symm)⟩)
 · exact Or.inr (Or.inr ⟨eq,(mono i).injective (x.trans (zero i).symm),(mono j).injective (y.trans (one j).symm)⟩)
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- After taking the finite period index, the same turn is lost from both
angle readings. Hence radial interpolation of the two readings is the same
circle element at *all* seam parameters, not just at its two endpoints. -/
theorem finite_period_index_preserves_every_interpolating_source_ray_and_every_measured_spoke_radius
 (N:ℕ)(positive:0<N)(α β r:ℤ→ℝ)(ap:∀k,α (k+N)=α k+2*Real.pi)(bp:∀k,β (k+N)=β k+2*Real.pi)
 (rp:∀k,r (k+N)=r k)(k:ℤ):
 let j:=periodIndex N positive k
 r k=r j.val ∧ Circle.exp (β k)=Circle.exp (β j.val) ∧
 ∀t:ℝ,Circle.exp ((1-t)*α k+t*β k)=Circle.exp ((1-t)*α j.val+t*β j.val):=by
 intro j
 obtain ⟨m,e⟩:=periodIndex_basis N positive k
 change (j.val:ℤ)+m*N=k at e
 have pa:=marked_turns N positive α ap (j.val:ℤ) m;rw [e] at pa
 have pb:=marked_turns N positive β bp (j.val:ℤ) m;rw [e] at pb
 have rr:Function.Periodic r (N:ℤ):=rp
 have pr:=(rr.int_mul m) (j.val:ℤ);change r ((j.val:ℤ)+m*N)=r j.val at pr;rw [e] at pr
 refine ⟨pr,Circle.exp_eq_exp.mpr ⟨m,pb⟩,?_⟩
 intro t;apply Circle.exp_eq_exp.mpr;refine ⟨m,?_⟩
 rw [pa,pb];ring

/-- Every single point of the four physical sides has one simultaneous
material/exterior/open-spoke registration matching *both* coordinate maps.
No monotonicity of the photographed material arc is used. -/
theorem the_whole_labeled_circle_of_each_registering_square_has_one_physical_and_reference_network_label
 (N:ℕ)(positive:0<N)(α β r:ℤ→ℝ)(ap:∀k,α (k+N)=α k+2*Real.pi)(bp:∀k,β (k+N)=β k+2*Real.pi)
 (rp:∀k,r (k+N)=r k)(R:ℝ)(rpos:0<R)
 (w:C(RawRoundDisk,ℂ))(hits:∀k,w ⟨Circle.exp (α k),(Circle.exp _).norm_coe.le⟩=point (r k) (Circle.exp (β k)))
 (k:ℤ)(p:ℝ×ℝ)(on:p∈squareRim):
 let ref:=referenceSector (α k) (α (k+1)) (β k) (β (k+1)) R
 let F:=traced (fun s=>w (labelAt (α k) (α (k+1)) s)) (fun s=>point R (sight (β k) (β (k+1)) s))
 ∃l:FullNetworkLabel (Fin N) R,ref p=readWholeReferenceNetwork N α β R l ∧
    F p=readWholePhysicalNetwork w (fun j:Fin N=>r j.val) (fun j:Fin N=>Circle.exp (β j.val)) R l:=by
 intro ref F
 rcases p with ⟨s,t⟩
 by_cases tl:t=0
 · subst t
   refine ⟨Sum.inl (labelAt (α k) (α (k+1)) s),?_,?_⟩
   · simp [ref,readWholeReferenceNetwork,referenceSector,movingSourceAngle,radial,point,labelAt]
   · exact traced_zero _ _ _
 by_cases tu:t=1
 · subst t
   let y:=point R (sight (β k) (β (k+1)) s)
   have yn:R≤‖y‖:=(point_norm _ _ rpos.le).ge
   refine ⟨Sum.inr (Sum.inl ⟨y,yn⟩),?_,?_⟩
   · simp [ref,readWholeReferenceNetwork,referenceSector,movingSourceAngle,radial,y,sight]
   · exact traced_one _ _ _
 have ht:t∈Ioo (0:ℝ) 1:=⟨lt_of_le_of_ne on.2.1.1 (Ne.symm tl),lt_of_le_of_ne on.2.1.2 tu⟩
 let T:↥(Ioo (0:ℝ) 1):=⟨t,ht⟩
 have which:s=0 ∨ s=1:=by rcases on.2.2 with z|o|z|o;exact (tl z).elim;exact (tu o).elim;exact Or.inl z;exact Or.inr o
 have wall(q:ℤ):∃l:FullNetworkLabel (Fin N) R,
   point (radial 1 R t) (Circle.exp ((1-t)*α q+t*β q))=readWholeReferenceNetwork N α β R l ∧
   point (radial (r q) R t) (Circle.exp (β q))=readWholePhysicalNetwork w (fun j:Fin N=>r j.val) (fun j:Fin N=>Circle.exp (β j.val)) R l:=by
   let j:=periodIndex N positive q
   obtain ⟨rEq,bEq,aEq⟩:=finite_period_index_preserves_every_interpolating_source_ray_and_every_measured_spoke_radius N positive α β r ap bp rp q
   refine ⟨Sum.inr (Sum.inr (j,T)),?_,?_⟩
   · exact congrArg (point (radial 1 R t)) (aEq t)
   · change point (radial (r q) R t) (Circle.exp (β q))=point (radial (r j.val) R t) (Circle.exp (β j.val));rw [rEq,bEq]
 have endpos(a b:ℝ):a+1*(b-a)=b:=by ring
 have straight(q:ℤ):((1-t:ℝ):ℂ)*point (r q) (Circle.exp (β q))+(t:ℂ)*point R (Circle.exp (β q))=point (radial (r q) R t) (Circle.exp (β q)):=by unfold point radial;push_cast;ring
 rcases which with zero|one
 · subst s;obtain ⟨l,a,b⟩:=wall k;refine ⟨l,?_,?_⟩
   · simpa [ref,referenceSector,movingSourceAngle] using a
   · change traced _ _ (0,t)=_;simp only [traced,labelAt,sight,zero_mul,add_zero,hits,straight];exact b
 · subst s;obtain ⟨l,a,b⟩:=wall (k+1);refine ⟨l,?_,?_⟩
   · simpa only [ref,referenceSector,movingSourceAngle,endpos] using a
   · change traced _ _ (1,t)=_;simp only [traced,labelAt,sight,endpos,hits,straight];exact b
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
open CreditedExistingPlaneBoundaryExtension.OMA.PlanarSchoenfliesSource
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- A free-rim-only closeness test suffices for one *embedded annular cell
mesh* of any requested finite resolution: the genuine bounded complementary
rooms not only are small, their closures intersect in precisely the measured
one-dimensional contacts. Nothing about the map inside the rim is assumed
aside from it being an embedding; no interior square fillings supplied. -/
theorem every_disk_photograph_registered_only_at_its_free_rim_has_a_genuine_simultaneous_mesh_of_small_bounded_complementary_rooms_with_no_hidden_overlap
 (N:ℕ)(three:3≤N):∃d₀:ℝ,0<d₀ ∧ ∀δ:ℝ,0<δ→δ≤d₀→∀w:C(RawRoundDisk,ℂ),Function.Injective w→
 (∀p:RawRoundDisk,‖p.val‖=1→dist (w p) p.val≤δ) →
 let L:=2*Real.pi/N
 ∃α:ℤ→ℝ,StrictMono α ∧ (∀i,α (i+N)=α i+2*Real.pi) ∧
 let F(i:Fin N):=traced (fun s=>w (labelAt (α i.val) (α ((i.val:ℤ)+1)) s))
    (fun s=>point (1+2*δ) (sight ((i.val:ℝ)*L) (((((i.val:ℤ)+1):ℤ):ℝ)*L) s))
 ∃U V:Fin N→Set ℂ,(∀i,Continuous (F i) ∧ InjOn (F i) squareRim ∧
     IsJordanSplit (F i '' squareRim) (U i) (V i) ∧ Bornology.IsBounded (U i) ∧ ¬Bornology.IsBounded (V i) ∧
     closure (U i)⊆closedBall (Circle.exp ((i.val:ℝ)*L):ℂ) (2*L+2*δ)) ∧
 (∀i j,i≠j→closure (U i)∩closure (U j)=(F i '' squareRim)∩(F j '' squareRim)):=by
 have many:2≤N:=by omega
 obtain ⟨d₀,p₀,book⟩:=every_injective_disk_with_only_raw_rim_error_control_and_arbitrary_interior_motion_has_a_full_cyclically_ordered_finite_exterior_crosscut_book_even_if_the_shoreline_backtracks N (by omega)
 refine ⟨d₀,p₀,?_⟩;intro δ pd sub w wi near L
 obtain ⟨α,r,am,per,rper,bounds⟩:=book w wi (fun p h=>(near p h).trans sub)
 have np:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
 have n2:2≤(N:ℝ):=by exact_mod_cast many
 have lp:0<L:=div_pos (by positivity) np
 have upper:L≤Real.pi:=by dsimp [L];apply (div_le_iff₀ np).mpr;nlinarith only [mul_nonneg (sub_nonneg.mpr n2) Real.pi_pos.le]
 have enclosed:range w⊆closedBall (0:ℂ) (1+δ):=(true_marked_rim_accuracy_sharply_sandwiches_a_photograph_with_arbitrarily_uncontrolled_interior_motion w wi.injOn δ near).2
 have norm(p:RawRoundDisk):‖w p‖<1+2*δ:=by have b:=enclosed (mem_range_self p);rw [mem_closedBall,dist_zero_right] at b;linarith
 have rhi(k:ℤ):r k<1+2*δ:=by
   let p:RawRoundDisk:=⟨Circle.exp (α k),(Circle.exp _).norm_coe.le⟩
   have h:=norm p
   have val:w p=point (r k) (Circle.exp (k*(2*Real.pi/N))):=(bounds k).2.2.2.1
   rw [val,point_norm _ _ (bounds k).1.le] at h;exact h
 refine ⟨α,am,per,?_⟩;intro F
 have each(i:Fin N):∃U V:Set ℂ,Continuous (F i) ∧ InjOn (F i) squareRim ∧
     IsJordanSplit (F i '' squareRim) U V ∧ Bornology.IsBounded U ∧ ¬Bornology.IsBounded V ∧
     closure U⊆closedBall (Circle.exp ((i.val:ℝ)*L):ℂ) (2*L+2*δ):=by
   let P:=fun s=>w (labelAt (α i.val) (α ((i.val:ℤ)+1)) s)
   let Q:=fun s=>point (1+2*δ) (sight ((i.val:ℝ)*L) (((((i.val:ℤ)+1):ℤ):ℝ)*L) s)
   let a:ℤ:=i.val
   change ∃U V:Set ℂ,Continuous (traced P Q) ∧ InjOn (traced P Q) squareRim ∧ IsJordanSplit (traced P Q '' squareRim) U V ∧ Bornology.IsBounded U ∧ ¬Bornology.IsBounded V ∧ closure U⊆closedBall (Circle.exp (a*L):ℂ) (2*L+2*δ)
   have axis:((a+1:ℤ):ℝ)*L=(a:ℝ)*L+L:=by push_cast;ring
   have ab:α a<α (a+1):=am (by omega)
   have nearLeft:|α a-(a:ℝ)*L|<L/4:=(bounds a).2.2.1
   have b:|α (a+1)-((a+1:ℤ):ℝ)*L|<L/4:=(bounds (a+1)).2.2.1
   have len:α (a+1)-α a<2*Real.pi:=by rw [axis] at b;linarith only [(abs_lt.mp nearLeft).1,(abs_lt.mp b).2,upper,Real.pi_pos]
   have res:=one_horizontal_chamber_of_any_original_disk_camera_has_a_faithful_four_edge_boundary_from_two_outmost_observed_marks_alone w wi (α a) (α (a+1)) ((a:ℝ)*L) (((a+1:ℤ):ℝ)*L) (1+2*δ) (r a) (r (a+1)) ab (by rw [axis];linarith) len (by rw [axis];linarith only [upper,Real.pi_pos]) (bounds a).1 (bounds (a+1)).1 (rhi a) (rhi (a+1)) norm
   have ident (x y:ℝ):x+1*(y-x)=y:=by ring
   obtain ⟨fc,fi⟩:=res (by simpa [L,labelAt,point,sight] using (bounds a).2.2.2.1)
      (by simpa only [labelAt,sight,point,ident] using (bounds (a+1)).2.2.2.1)
      (by simpa [L,point,sight] using (bounds a).2.2.2.2)
      (by simpa only [sight,point,ident] using (bounds (a+1)).2.2.2.2)
   obtain ⟨curve⟩:=every_closed_four_sided_continuously_and_faithfully_drawn_chamber_outline_is_exactly_a_jordan_curve ⟨traced P Q,fc⟩ fi
   obtain ⟨U,V,split,ub,vub⟩:=jordan_complex curve
   refine ⟨U,V,fc,fi,split,ub,vub,?_⟩
   have perBound:traced P Q '' squareRim⊆closedBall (Circle.exp (a*L):ℂ) (2*L+2*δ):=by
     change traced P (fun s=>point (1+2*δ) (sight ((a:ℝ)*L) (((a+1:ℤ):ℝ)*L) s)) '' squareRim⊆_
     rw [axis]
     exact every_point_on_the_measured_camera_chamber_outline_lies_in_its_observer_room w δ L (α a) (α (a+1)) ((a:ℝ)*L) pd.le lp ab.le nearLeft.le (by rw [←axis];exact b.le) near
   intro z hz;rw [Metric.mem_closedBall,dist_eq_norm]
   apply Complex.norm_le_of_forall_mem_frontier_norm_le (f:=fun x:ℂ=>x-(Circle.exp (a*L):ℂ)) ub ((differentiable_id.sub_const _).diffContOnCl) _ hz
   intro x fx;rw [split.2.2.1] at fx
   simpa only [Metric.mem_closedBall,dist_eq_norm] using perBound fx
 choose U V rows using each
 refine ⟨U,V,rows,?_⟩
 let β:=fun k:ℤ=>(k:ℝ)*L
 have bm:StrictMono β:=by intro i j ij;exact mul_lt_mul_of_pos_right (by exact_mod_cast ij) lp
 have bp(k:ℤ):β (k+N)=β k+2*Real.pi:=by dsimp [β];push_cast;dsimp [L];field_simp [np.ne'] <;> ring
 exact arbitrary_faithfully_drawn_last_exit_disk_cameras_have_no_hidden_overlaps_between_any_of_their_true_bounded_jordan_rooms N three α β r am bm per bp rper (1+2*δ) (by linarith) w wi norm (fun k=>(bounds k).1) rhi (fun k=>(bounds k).2.2.2.1) (fun k=>(bounds k).2.2.2.2) U V (fun i=>(rows i).2.2.1) (fun i=>(rows i).2.2.2.1)
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open OMA.S_mo_395834 Set Metric Topology 
open GenuineControlledDiskTaming.ActualBlankBoundaryModels
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- Raw complex disk to the actual filled reference square; the biconditional
tracks *every* boundary mark, not only four distinguished rays. -/
theorem whole_square_disk_calibration_knows_precisely_all_four_actual_sides:
 ∃E:RawRoundDisk≃ₜ↥squareDomain,∀u,(E u).val∈squareRim ↔ ‖u.val‖=1:=by
 obtain ⟨⟨E,ed⟩,sides⟩:=the_literal_physical_square_has_a_closed_disk_chart_and_its_frontier_is_exactly_its_four_true_sides
 let L:=roundComplexRead
 let C:=L.toHomeomorph.subtype (p:=fun x:ℂ=>‖x‖≤1) (q:=fun x:Plane=>x∈closedBall 0 1)
   (fun x=>by change ‖x‖≤1 ↔ L x∈closedBall (0:Plane) 1;rw [mem_closedBall,dist_zero_right,L.norm_map])
 let S:=stockSquareCoordinates.subtype (p:=fun x:Plane=>x∈stockPhysicalUnitSquare) (q:=fun x:ℝ×ℝ=>x∈squareDomain) (fun _=>Iff.rfl)
 refine ⟨(C.trans E).trans S,?_⟩;intro u
 let y:↥stockPhysicalUnitSquare:=E (C u)
 change stockSquareCoordinates y.val∈squareRim ↔ ‖u.val‖=1
 have xy:stockSquareCoordinates y.val∈squareRim ↔ y.val∈frontier stockPhysicalUnitSquare:=by
   rw [sides];constructor
   · intro h;refine ⟨y.property,?_⟩
     rcases h.2.2 with a|b|c|d;exact Or.inr (Or.inr (Or.inl a));exact Or.inr (Or.inr (Or.inr b));exact Or.inl c;exact Or.inr (Or.inl d)
   · rintro ⟨_,h⟩;refine ⟨y.property.1,y.property.2,?_⟩
     rcases h with a|b|c|d;exact Or.inr (Or.inr (Or.inl a));exact Or.inr (Or.inr (Or.inr b));exact Or.inl c;exact Or.inr (Or.inl d)
 rw [xy];change (E (C u)).val∈frontier stockPhysicalUnitSquare ↔ ‖u.val‖=1
 rw [ed,mem_sphere_zero_iff_norm];exact congrArg (·=1) (L.norm_map u.val) |>.to_iff

/-- Given only ordinary, not small, parametrized planar circle extension,
the genuinely drawn disk chamber fills with precisely this boundary trace.
No presumed behavior of the bilinear interpolation inside the chamber. -/
theorem ordinary_qualitative_jordan_extension_fills_the_true_reference_square_with_the_exact_prescribed_camera_trace
 (J:∀j:C(Circle,ℂ),Function.Injective j→∃A:ℂ≃ₜℂ,∀p:Circle,A p.val=j p)
 (F:C(ℝ×ℝ,ℂ))(fi:InjOn F squareRim):
 ∃G:C(↥squareDomain,ℂ),Function.Injective G ∧ ∀p:↥squareDomain,p.val∈squareRim→G p=F p.val:=by
 obtain ⟨E,edge⟩:=whole_square_disk_calibration_knows_precisely_all_four_actual_sides
 let D:C(Circle,RawRoundDisk):=⟨fun z=>⟨z.val,z.norm_coe.le⟩,continuous_subtype_val.subtype_mk (fun z:Circle=>z.norm_coe.le)⟩
 let j:C(Circle,ℂ):=⟨fun p=>F (E (D p)).val,F.continuous.comp (continuous_subtype_val.comp (E.continuous.comp D.continuous))⟩
 have rim(s:Circle):(E (D s)).val∈squareRim:=(edge _).mpr s.norm_coe
 have ji:Function.Injective j:=by
   intro a b h
   have q:=E.injective (Subtype.ext (fi (rim a) (rim b) h))
   exact Subtype.ext (congrArg (fun u:RawRoundDisk=>u.val) q)
 obtain ⟨A,agree⟩:=J j ji
 let G:C(↥squareDomain,ℂ):=⟨fun p=>A (E.symm p).val,A.continuous.comp (continuous_subtype_val.comp E.symm.continuous)⟩
 refine ⟨G,fun a b eq=>E.symm.injective (Subtype.ext (A.injective eq)),?_⟩
 intro p hp
 let u:=E.symm p
 have ur:‖u.val‖=1:=(edge _).mp (by change (E (E.symm p)).val∈squareRim;simpa using hp)
 let z:Circle:=⟨u.val,mem_sphere_zero_iff_norm.mpr ur⟩
 have dz:D z=u:=Subtype.ext rfl
 change A z.val=F p.val;rw [agree]
 change F (E (D z)).val=F p.val;rw [dz];change F (E (E.symm p)).val=F p.val;rw [E.apply_symm_apply]
end
end GenuineControlledDiskTaming.MeshCrosscut
end

end A3ControlledPlanarChild

namespace A3ControlledPlanarChild
section
open Set Metric Topology 
open CreditedExistingPlaneBoundaryExtension.OMA.PlanarSchoenfliesSource
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- A genuinely injective disk whose *exact* boundary is the measured
Jordan rim cannot choose the wrong side, even with no supplied interior
calibration, no orientation datum and no quantitative drawing bound.
Every point of the intended closed bounded side is filled exactly once. -/
theorem every_injective_closed_camera_disk_with_exactly_the_given_measured_rim_fills_precisely_the_whole_bounded_jordan_side
 (g:C(RawRoundDisk,ℂ))(gi:Function.Injective g)(B U V:Set ℂ)
 (bd:g '' {p:RawRoundDisk|‖p.val‖=1}=B)(split:IsJordanSplit B U V)
 (vub:¬Bornology.IsBounded V):
 g '' {p:RawRoundDisk|‖p.val‖<1}=U ∧ range g=closure U:=by
 classical
 let I:=g '' {p:RawRoundDisk|‖p.val‖<1}
 let K:=range g
 have raw:IsCompact {z:ℂ|‖z‖≤1}:=by simpa [closedBall,dist_zero_right] using isCompact_closedBall (0:ℂ) 1
 letI:CompactSpace RawRoundDisk:=isCompact_iff_compactSpace.mp raw
 have ck:IsCompact K:=isCompact_range g.continuous
 let D:Set ℂ:={z|‖z‖<1}
 let j:C(↥D,RawRoundDisk):=⟨fun z=>⟨z.val,z.property.le⟩,continuous_subtype_val.subtype_mk _⟩
 have ij:Function.Injective (g.comp j):=by intro a b eq;exact Subtype.ext (congrArg (fun p:RawRoundDisk=>p.val) (gi eq))
 have identify:range (g.comp j)=I:=by
   ext y;constructor
   · rintro ⟨p,rfl⟩;exact ⟨j p,p.property,rfl⟩
   · rintro ⟨p,h,rfl⟩;exact ⟨⟨p.val,h⟩,rfl⟩
 have op:IsOpen I:=identify ▸ open_range_of_a_true_injective_unparametrized_complex_surface_patch (show IsOpen D from isOpen_lt continuous_norm continuous_const) (g.comp j) ij
 have kn:K=I∪B:=by
   rw [←bd];ext y;constructor
   · rintro ⟨p,rfl⟩;rcases p.property.lt_or_eq with h|h;exact Or.inl ⟨p,h,rfl⟩;exact Or.inr ⟨p,h,rfl⟩
   · rintro (⟨p,_,rfl⟩|⟨p,_,rfl⟩) <;> exact mem_range_self _
 have apart:Disjoint I B:=by
   rw [←bd];apply Set.disjoint_left.mpr;rintro _ ⟨p,h,rfl⟩ ⟨q,hq,e⟩
   have pEq:q=p:=gi e;subst q;exact h.ne hq
 have pair:=split.2.1;rw [←compl_eq_univ_sdiff] at pair
 have mu:U∈componentsIn Bᶜ:=by rw [pair];simp
 have mv:V∈componentsIn Bᶜ:=by rw [pair];simp
 obtain ⟨a,ha,aa⟩:=mu;obtain ⟨b,hb,bb⟩:=mv
 have cU:IsPreconnected U:=aa ▸ isPreconnected_connectedComponentIn
 have cV:IsPreconnected V:=bb ▸ isPreconnected_connectedComponentIn
 have uB:U⊆Bᶜ:=aa ▸ connectedComponentIn_subset _ _
 have vB:V⊆Bᶜ:=bb ▸ connectedComponentIn_subset _ _
 have ik:I⊆K:=by rw [kn];exact subset_union_left
 have sep:Disjoint I Kᶜ:=Set.disjoint_left.mpr fun _ h n=>n (ik h)
 have cover:Bᶜ⊆I∪Kᶜ:=by
   intro z nz;by_cases h:z∈K
   · rw [kn] at h;exact Or.inl (h.resolve_right nz)
   · exact Or.inr h
 have escape:(V∩Kᶜ).Nonempty:=by
   by_contra! h;apply vub;apply ck.isBounded.subset
   intro z zv;by_contra nz
   exact Set.notMem_empty z (h ▸ (show z∈V∩Kᶜ from ⟨zv,nz⟩))
 have out:V⊆Kᶜ:=cV.subset_right_of_subset_union op ck.isClosed.isOpen_compl sep (vB.trans cover) escape
 have iu:I⊆U:=by
   intro z zi
   have nz:z∈Bᶜ:=fun h=>Set.disjoint_left.mp apart zi h
   have m:connectedComponentIn Bᶜ z∈componentsIn Bᶜ:=mem_image_of_mem _ nz
   rw [pair] at m
   have actual:z∈connectedComponentIn Bᶜ z:=mem_connectedComponentIn nz
   rcases m with u|v
   · exact u ▸ actual
   · exact (out (mem_singleton_iff.mp v ▸ actual) (ik zi)).elim
 let p:RawRoundDisk:=⟨0,by simp⟩
 have ip:g p∈I:=⟨p,by simp [p],rfl⟩
 have suff:U⊆I:=cU.subset_left_of_subset_union op ck.isClosed.isOpen_compl sep (uB.trans cover) ⟨g p,iu ip,ip⟩
 have id:I=U:=Subset.antisymm iu suff
 exact ⟨id,by change K=closure U;rw [closure_eq_self_union_frontier,split.2.2.1,←id,←kn]⟩
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
open CreditedExistingPlaneBoundaryExtension.OMA.PlanarSchoenfliesSource
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- Label-sensitive filling of a single genuine room. The claimed image is
the *given bounded side*, not a chosen homeomorphic copy of it. The entire
four-sided parametrization is preserved, independently of any arbitrary
choices in the qualitative planar Schoenflies extension. -/
theorem whole_camera_square_can_be_filled_with_exactly_the_desired_bounded_room_and_the_entire_marked_rim_parameterization
 (J:∀j:C(Circle,ℂ),Function.Injective j→∃A:ℂ≃ₜℂ,∀p:Circle,A p.val=j p)
 (F:C(ℝ×ℝ,ℂ))(fi:InjOn F squareRim)(U V:Set ℂ)(split:IsJordanSplit (F '' squareRim) U V)
 (vub:¬Bornology.IsBounded V):
 ∃G:C(↥squareDomain,ℂ),Function.Injective G ∧ range G=closure U ∧
 (∀p:↥squareDomain,p.val∈squareRim→G p=F p.val) ∧
 (∀p:↥squareDomain,p.val∉squareRim ↔ G p∈U):=by
 obtain ⟨G,gi,matchRim⟩:=ordinary_qualitative_jordan_extension_fills_the_true_reference_square_with_the_exact_prescribed_camera_trace J F fi
 obtain ⟨E,edge⟩:=whole_square_disk_calibration_knows_precisely_all_four_actual_sides
 let g:C(RawRoundDisk,ℂ):=⟨fun p=>G (E p),G.continuous.comp E.continuous⟩
 have inject:Function.Injective g:=gi.comp E.injective
 have bd:g '' {p:RawRoundDisk|‖p.val‖=1}=F '' squareRim:=by
   ext y;constructor
   · rintro ⟨p,h,rfl⟩;have hp:=(edge p).mpr h
     exact ⟨(E p).val,hp,(matchRim _ hp).symm⟩
   · rintro ⟨p,h,rfl⟩
     let q:↥squareDomain:=⟨p,h.1,h.2.1⟩
     refine ⟨E.symm q,(edge _).mp (by rwa [E.apply_symm_apply]),?_⟩
     change G (E (E.symm q))=F p;rw [E.apply_symm_apply];exact matchRim _ h
 obtain ⟨inside,all⟩:=every_injective_closed_camera_disk_with_exactly_the_given_measured_rim_fills_precisely_the_whole_bounded_jordan_side g inject (F '' squareRim) U V bd split vub
 have rg:range G=range g:=by
   ext y;constructor
   · rintro ⟨q,rfl⟩;exact ⟨E.symm q,congrArg G (E.apply_symm_apply _)⟩
   · rintro ⟨p,rfl⟩;exact ⟨E p,rfl⟩
 refine ⟨G,gi,rg.trans all,matchRim,?_⟩;intro q
 let p:=E.symm q;have ep:E p=q:=E.apply_symm_apply _
 have eq:g p=G q:=congrArg G ep
 have on: q.val∈squareRim ↔ ‖p.val‖=1:=ep ▸ edge p
 rw [←inside]
 constructor
 · intro h;exact ⟨p,lt_of_le_of_ne p.property (fun e=>h (on.mpr e)),eq⟩
 · rintro ⟨u,h,e⟩ bad
   have up:u=p:=inject (e.trans eq.symm)
   exact h.ne (up.symm ▸ on.mp bad)
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
open CreditedExistingPlaneBoundaryExtension.OMA.PlanarSchoenfliesSource
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- Independently fill every genuine measured room. Equality of *arbitrary*
coordinates in two different closed square charts is then equivalent to a
matching pair on their registered drawn rims. One cannot silently identify
two interiors, an interior with another room's rim, or unmatched endpoints. -/
theorem arbitrary_rim_close_disks_have_a_simultaneous_family_of_whole_parametrized_filled_camera_rooms_with_exact_all_label_contacts
 (J:∀j:C(Circle,ℂ),Function.Injective j→∃A:ℂ≃ₜℂ,∀p:Circle,A p.val=j p)
 (N:ℕ)(three:3≤N):∃d₀:ℝ,0<d₀ ∧ ∀δ:ℝ,0<δ→δ≤d₀→∀w:C(RawRoundDisk,ℂ),Function.Injective w→
 (∀p:RawRoundDisk,‖p.val‖=1→dist (w p) p.val≤δ) →
 let L:=2*Real.pi/N
 ∃α:ℤ→ℝ,StrictMono α ∧ (∀i,α (i+N)=α i+2*Real.pi) ∧
 let F(i:Fin N):=traced (fun s=>w (labelAt (α i.val) (α ((i.val:ℤ)+1)) s))
    (fun s=>point (1+2*δ) (sight ((i.val:ℝ)*L) (((((i.val:ℤ)+1):ℤ):ℝ)*L) s))
 ∃G:Fin N→C(↥squareDomain,ℂ),
 (∀i,Function.Injective (G i)) ∧ (∀i p,p.val∈squareRim→G i p=F i p.val) ∧
 (∀i p,dist (G i p) (Circle.exp ((i.val:ℝ)*L):ℂ)≤2*L+2*δ) ∧
 (∀i j,i≠j→∀p q,G i p=G j q ↔ p.val∈squareRim ∧ q.val∈squareRim ∧ F i p.val=F j q.val):=by
 classical
 obtain ⟨d,dp,res⟩:=every_disk_photograph_registered_only_at_its_free_rim_has_a_genuine_simultaneous_mesh_of_small_bounded_complementary_rooms_with_no_hidden_overlap N three
 refine ⟨d,dp,?_⟩;intro δ ds dh w wi near L
 obtain ⟨α,am,per,U,V,info,nox⟩:=res δ ds dh w wi near
 refine ⟨α,am,per,?_⟩;intro F
 have fill(i:Fin N):∃g:C(↥squareDomain,ℂ),Function.Injective g ∧ range g=closure (U i) ∧
   (∀p:↥squareDomain,p.val∈squareRim → g p=F i p.val) ∧
   (∀p:↥squareDomain,p.val∉squareRim ↔ g p∈U i):=
     whole_camera_square_can_be_filled_with_exactly_the_desired_bounded_room_and_the_entire_marked_rim_parameterization J ⟨F i,(info i).1⟩ (info i).2.1 (U i) (V i) (info i).2.2.1 (info i).2.2.2.2.1
 choose G data using fill
 have raw(i:Fin N)(p:↥squareDomain)(bp:G i p∈F i '' squareRim):p.val∈squareRim:=by
   obtain ⟨y,yr,eq⟩:=bp
   let q:↥squareDomain:=⟨y,yr.1,yr.2.1⟩
   have pq:q=p:=(data i).1 (((data i).2.2.1 q yr).trans eq)
   exact pq ▸ yr
 refine ⟨G,fun i=>(data i).1,fun i=>(data i).2.2.1,?_,?_⟩
 · intro i p;exact mem_closedBall.mp ((info i).2.2.2.2.2 ((data i).2.1 ▸ mem_range_self p))
 · intro i j ij p q;constructor
   · intro eq
     have xp:G i p∈closure (U i):=(data i).2.1 ▸ mem_range_self p
     have xq:G j q∈closure (U j):=(data j).2.1 ▸ mem_range_self q
     have xy:G i p∈closure (U i)∩closure (U j):=⟨xp,eq.symm ▸ xq⟩
     rw [nox i j ij] at xy
     have a:=raw i p xy.1;have b:=raw j q (eq ▸ xy.2)
     exact ⟨a,b,((data i).2.2.1 _ a).symm.trans (eq.trans ((data j).2.2.1 _ b))⟩
   · rintro ⟨a,b,eq⟩;exact ((data i).2.2.1 _ a).trans (eq.trans ((data j).2.2.1 _ b).symm)
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/InvarianceOfDomain.lean line 40
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric Complex
universe u v

theorem hasLogOn_closedBall {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall c r)) (hne : ∀ z ∈ closedBall c r, f z ≠ 0) :
    HasLogOn (closedBall c r) f := by
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have hmem : ∀ (t : unitInterval), ∀ z ∈ closedBall c r, c + (t : ℝ) • (z - c) ∈ closedBall c r := by
    intro t z hz
    have := (convex_closedBall c r).add_smul_sub_mem hc hz t.2
    exact this
  have h := hasLogOn_of_homotopy (K := closedBall c r)
    (fun t z => f (c + (t : ℝ) • (z - c)) / f c) ?_ (fun z _ => by simp [hne c hc])
    (fun t z hz => div_ne_zero (hne _ (hmem t z hz)) (hne c hc))
  · refine (h.mul (hasLogOn_const (hne c hc))).congr fun z _ => ?_
    simp [hne c hc]
  · refine ContinuousOn.div_const (hf.comp (by fun_prop) ?_) _
    rintro ⟨t, z⟩ ⟨-, hz⟩
    exact hmem t z hz

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/InvarianceOfDomain.lean line 58
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric Complex
universe u v

theorem component_eq_of_image_closedBall {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {g : ℂ → ℂ}
    (hg : ContinuousOn g (closedBall c r)) (hinj : InjOn g (closedBall c r)) {a b : ℂ}
    (ha : a ∉ g '' closedBall c r) (hb : b ∉ g '' closedBall c r) :
    connectedComponentIn (g '' closedBall c r)ᶜ a = connectedComponentIn (g '' closedBall c r)ᶜ b :=
        by
  have hcomp : IsCompact (g '' closedBall c r) := (isCompact_closedBall c r).image_of_continuousOn
      hg
  refine component_eq_of_hasLogOn hcomp ha hb ?_
  have hsne : ∀ z ∈ closedBall c r, g z - a ≠ 0 ∧ g z - b ≠ 0 := fun z hz =>
    ⟨fun h => ha ⟨z, hz, sub_eq_zero.mp h⟩, fun h => hb ⟨z, hz, sub_eq_zero.mp h⟩⟩
  refine hasLogOn_image (isCompact_closedBall c r) hg hinj (hasLogOn_closedBall hr ?_ ?_)
  · exact (hg.sub continuousOn_const).div (hg.sub continuousOn_const) fun z hz => (hsne z hz).2
  · exact fun z hz => div_ne_zero (hsne z hz).1 (hsne z hz).2

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/InvarianceOfDomain.lean line 74
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric Complex
universe u v

theorem isOpen_image_of_injOn {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ} (hg : ContinuousOn g U)
    (hinj : InjOn g U) : IsOpen (g '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp)
  have hgB : ContinuousOn g (closedBall p r) := hg.mono hball
  have hiB : InjOn g (closedBall p r) := hinj.mono hball
  have hK : IsCompact (g '' closedBall p r) := (isCompact_closedBall p r).image_of_continuousOn hgB
  -- The image `J` of the circle, as an `O`-arc.
  let c : Circle → ℂ := fun w => p + r * (w : ℂ)
  have hcm : ∀ w, c w ∈ sphere p r := fun w => by
    simp [c, abs_of_pos hr, Circle.norm_coe]
  have hcB : ∀ w, c w ∈ closedBall p r := fun w => sphere_subset_closedBall (hcm w)
  have hcsurj : ∀ z ∈ sphere p r, ∃ w, c w = z := by
    intro z hz
    have hz' : ‖z - p‖ = r := by simpa [dist_eq_norm] using hz
    have hne : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hn : ‖(z - p) / r‖ = 1 := by
      rw [norm_div, hz', norm_real, Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne']
    refine ⟨⟨(z - p) / r, mem_sphere_zero_iff_norm.mpr hn⟩, ?_⟩
    change p + r * ((z - p) / r) = z
    field_simp
    ring
  have hccont : Continuous c := by fun_prop
  have hcinj : Function.Injective c := by
    intro x y hxy
    have hne : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have : (x : ℂ) = y := mul_left_cancel₀ hne (add_left_cancel hxy)
    exact Circle.ext this
  let γ : Circle → ℂ := fun w => g (c w)
  have hγc : Continuous γ := hgB.comp_continuous hccont hcB
  have hγi : Function.Injective γ := fun x y hxy => hcinj (hiB (hcB x) (hcB y) hxy)
  have hemb := hγc.isClosedEmbedding hγi
  obtain ⟨A, B, ⟨hne, hcomp, hAf, hBf⟩, hAb, hBb⟩ :=
    jordan_complex (F := range γ) hemb.isEmbedding.toHomeomorph
  have hJc : IsClosed (range γ) := hemb.isClosed_range
  have hset : (univ : Set ℂ) \ range γ = (range γ)ᶜ := (compl_eq_univ_sdiff _).symm
  rw [hset] at hcomp
  have hAmem : A ∈ componentsIn (range γ)ᶜ := by rw [hcomp]; simp
  have hBmem : B ∈ componentsIn (range γ)ᶜ := by rw [hcomp]; simp
  obtain ⟨xa, hxa, rfl⟩ := hAmem
  obtain ⟨xb, hxb, rfl⟩ := hBmem
  set A := connectedComponentIn (range γ)ᶜ xa with hAdef
  set B := connectedComponentIn (range γ)ᶜ xb with hBdef
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun y h1 h2 => hne (by
    rw [hAdef, hBdef, connectedComponentIn_eq h1, connectedComponentIn_eq h2])
  have hcover : ∀ y, y ∉ range γ → y ∈ A ∨ y ∈ B := by
    intro y hy
    have h1 : connectedComponentIn (range γ)ᶜ y ∈ ({A, B} : Set (Set ℂ)) :=
      hcomp ▸ mem_image_of_mem _ hy
    rcases h1 with h1 | h1
    · exact Or.inl (h1 ▸ mem_connectedComponentIn hy)
    · exact Or.inr (h1 ▸ mem_connectedComponentIn hy)
  have hJsub : range γ ⊆ g '' closedBall p r := by
    rintro _ ⟨w, rfl⟩
    exact ⟨_, hcB w, rfl⟩
  -- The complement `W` of the image of the closed disc lies in `B`.
  set W := (g '' closedBall p r)ᶜ with hW
  have hWsub : W ⊆ (range γ)ᶜ := compl_subset_compl.mpr hJsub
  have hWpre : IsPreconnected W := by
    by_cases hemp : W.Nonempty
    · obtain ⟨y, hy⟩ := hemp
      have : W = connectedComponentIn W y := by
        refine Subset.antisymm (fun z hz => ?_) (connectedComponentIn_subset _ _)
        rw [hW, component_eq_of_image_closedBall hr.le hgB hiB hy hz]
        exact mem_connectedComponentIn hz
      rw [this]
      exact isPreconnected_connectedComponentIn
    · rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp]
      exact isPreconnected_empty
  have hWbdd : ¬ Bornology.IsBounded W := fun h => by
    have : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← union_compl_self (g '' closedBall p r)]
      exact hK.isBounded.union h
    exact NormedSpace.unbounded_univ ℝ ℂ this
  have hAo : IsOpen A := isOpen_component hJc xa
  have hBo : IsOpen B := isOpen_component hJc xb
  have hWB : W ⊆ B := by
    have hsub : W ⊆ A ∪ B := fun y hy => hcover y (hWsub hy)
    by_cases hcase : (W ∩ A).Nonempty
    · have := hWpre.subset_left_of_subset_union hAo hBo hdisj hsub hcase
      exact absurd (hAb.subset this) hWbdd
    · have hWne : W.Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        exact hWbdd (hemp ▸ Bornology.isBounded_empty)
      obtain ⟨y, hy⟩ := hWne
      refine hWpre.subset_right_of_subset_union hAo hBo hdisj hsub ⟨y, hy, ?_⟩
      exact (hcover y (hWsub hy)).resolve_left fun h => hcase ⟨y, hy, h⟩
  -- The image of the open disc is `A`.
  have hball2 : ∀ z ∈ ball p r, g z ∉ range γ := by
    rintro z hz ⟨w, hw⟩
    have h1 := hiB (hcB w) (ball_subset_closedBall hz) hw
    have h2 := hcm w
    rw [h1, mem_sphere] at h2
    rw [mem_ball] at hz
    exact hz.ne h2
  have hgball : IsPreconnected (g '' ball p r) :=
    (convex_ball p r).isPreconnected.image _ (hgB.mono ball_subset_closedBall)
  have hgsub : g '' ball p r ⊆ A ∪ B := by
    rintro _ ⟨z, hz, rfl⟩
    exact hcover _ (hball2 z hz)
  have hcl : ∀ z ∈ closedBall p r, z ∈ ball p r ∨ z ∈ sphere p r := by
    intro z hz
    rcases lt_or_eq_of_le (mem_closedBall.mp hz) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hAsub : A ⊆ g '' ball p r := by
    intro y hy
    have hyJ : y ∉ range γ := connectedComponentIn_subset _ _ hy
    have hyW : y ∉ W := fun h => Set.disjoint_left.mp hdisj hy (hWB h)
    obtain ⟨z, hz, rfl⟩ : y ∈ g '' closedBall p r := by simpa [hW] using hyW
    rcases hcl z hz with h | h
    · exact ⟨z, h, rfl⟩
    · obtain ⟨w, rfl⟩ := hcsurj z h
      exact absurd ⟨w, rfl⟩ hyJ
  have hgA : g '' ball p r ⊆ A := by
    have hnA : A.Nonempty := ⟨xa, mem_connectedComponentIn hxa⟩
    obtain ⟨y, hy⟩ := hnA
    obtain ⟨z, hz, rfl⟩ := hAsub hy
    exact hgball.subset_left_of_subset_union hAo hBo hdisj hgsub ⟨_, ⟨z, hz, rfl⟩, hy⟩
  have hAeq : A = g '' ball p r := Subset.antisymm hAsub hgA
  refine Filter.mem_of_superset (hAo.mem_nhds (hgA ⟨p, mem_ball_self hr, rfl⟩)) ?_
  rw [hAeq]
  exact image_mono (ball_subset_closedBall.trans hball)

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/ArcInPath.lean line 37
namespace OMA.PlanarSchoenfliesSource

open Set Topology


variable {X : Type*} [TopologicalSpace X]

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
end

section
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology
variable {X : Type*} [TopologicalSpace X]
/-- The closed set `T` contains the ends of `[0, 1]`, and `γ` agrees at the two ends of each gap. -/
def IsAdmissible (γ : unitInterval → X) (T : Set unitInterval) : Prop :=
  IsClosed T ∧ (0 : unitInterval) ∈ T ∧ (1 : unitInterval) ∈ T ∧
    ∀ a ∈ T, ∀ b ∈ T, a < b → Ioo a b ∩ T = ∅ → γ a = γ b

/-- The intersection of a chain of admissible sets is admissible. -/
theorem isAdmissible_sInter [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) {c : Set (Set unitInterval)}
    (hc : ∀ T ∈ c, IsAdmissible γ T) (hchain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    IsAdmissible γ (⋂₀ c) := by
  refine ⟨isClosed_sInter fun T hT => (hc T hT).1, fun T hT => (hc T hT).2.1,
    fun T hT => (hc T hT).2.2.1, fun a ha b hb hab hgap => ?_⟩
  by_contra hne'
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hne'
  have hUn : γ ⁻¹' U ∈ 𝓝[>] a := mem_nhdsWithin_of_mem_nhds (hγ.continuousAt.preimage_mem_nhds
    (hU.mem_nhds haU))
  have hVn : γ ⁻¹' V ∈ 𝓝[<] b := mem_nhdsWithin_of_mem_nhds (hγ.continuousAt.preimage_mem_nhds
    (hV.mem_nhds hbV))
  obtain ⟨a', ha', hUsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hab).mp hUn
  obtain ⟨b', hb', hVsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hab).mp hVn
  -- Choose points `p ≤ q` strictly inside the gap, near `a` and near `b`.
  have ha'' : a < a' := ha'
  have hb'' : b' < b := hb'
  obtain ⟨p, hp⟩ := exists_between (lt_min ha'' hab)
  have hpa' : p < a' := lt_of_lt_of_le hp.2 (min_le_left _ _)
  have hpb : p < b := lt_of_lt_of_le hp.2 (min_le_right _ _)
  obtain ⟨q, hq⟩ := exists_between (max_lt hb'' hpb)
  have hqb' : b' < q := lt_of_le_of_lt (le_max_left _ _) hq.1
  have hpq : p < q := lt_of_le_of_lt (le_max_right _ _) hq.1
  -- One member of the chain misses `[p, q]`.
  have hmiss : ∃ T ∈ c, Icc p q ∩ T = ∅ := by
    by_contra hall
    push Not at hall
    have hcomp : IsCompact (Icc p q) := isCompact_Icc
    have hnon := hcomp.inter_iInter_nonempty (fun T : c => T.1) (fun T => (hc T.1 T.2).1) ?_
    · obtain ⟨z, hz1, hz2⟩ := hnon
      have hz : z ∈ ⋂₀ c := mem_sInter.mpr fun T hT => mem_iInter.mp hz2 ⟨T, hT⟩
      have hzgap : z ∈ Ioo a b := ⟨lt_of_lt_of_le hp.1 hz1.1, lt_of_le_of_lt hz1.2 hq.2⟩
      have : z ∈ Ioo a b ∩ ⋂₀ c := ⟨hzgap, hz⟩
      rw [hgap] at this
      exact this
    · intro s
      induction s using Finset.induction_on with
      | empty =>
        obtain ⟨T, hT⟩ := hne
        obtain ⟨z, hz⟩ := hall T hT
        exact ⟨z, hz.1, by simp⟩
      | insert T s hTs ih =>
        obtain ⟨z, hz1, hz2⟩ := ih
        by_cases hs : s = ∅
        · subst hs
          obtain ⟨z', hz'⟩ := hall T.1 T.2
          exact ⟨z', hz'.1, by simpa using hz'.2⟩
        · -- The smallest set in `s ∪ {T}` lies in all of them.
          have hmin : ∃ T' ∈ c, (T' ⊆ T.1) ∧ ∀ W ∈ s, T' ⊆ W.1 := by
            have : ∀ s : Finset c, ∃ T' ∈ c, (T' ⊆ T.1) ∧ ∀ W ∈ s, T' ⊆ W.1 := by
              intro s
              induction s using Finset.induction_on with
              | empty => exact ⟨T.1, T.2, Subset.rfl, by simp⟩
              | insert W s _ ih =>
                obtain ⟨T', hT', h1, h2⟩ := ih
                rcases hchain.total hT' W.2 with h | h
                · refine ⟨T', hT', h1, ?_⟩
                  intro W' hW'
                  rcases Finset.mem_insert.mp hW' with rfl | hW'
                  · exact h
                  · exact h2 W' hW'
                · refine ⟨W.1, W.2, h.trans h1, ?_⟩
                  intro W' hW'
                  rcases Finset.mem_insert.mp hW' with rfl | hW'
                  · exact Subset.rfl
                  · exact h.trans (h2 W' hW')
            exact this s
          obtain ⟨T', hT', h1, h2⟩ := hmin
          obtain ⟨z', hz'⟩ := hall T' hT'
          refine ⟨z', hz'.1, ?_⟩
          simp only [Finset.set_biInter_insert]
          refine ⟨h1 hz'.2, ?_⟩
          simp only [mem_iInter]
          exact fun W hW => h2 W hW hz'.2
  obtain ⟨T, hT, hmissT⟩ := hmiss
  have haT : a ∈ T := mem_sInter.mp ha T hT
  have hbT : b ∈ T := mem_sInter.mp hb T hT
  have hTc : IsClosed T := (hc T hT).1
  -- The last point of `T` below `p` and the first point of `T` above `q`.
  have hL : IsCompact (T ∩ Iic p) := hTc.isCompact.inter_right isClosed_Iic
  have hR : IsCompact (T ∩ Ici q) := hTc.isCompact.inter_right isClosed_Ici
  obtain ⟨l, hl, hlmax⟩ := hL.exists_isGreatest ⟨a, haT, hp.1.le⟩
  obtain ⟨r, hr, hrmin⟩ := hR.exists_isLeast ⟨b, hbT, hq.2.le⟩
  have hal : a ≤ l := hlmax ⟨haT, hp.1.le⟩
  have hrb : r ≤ b := hrmin ⟨hbT, hq.2.le⟩
  have hlr : l < r := lt_of_le_of_lt hl.2 (lt_of_lt_of_le hpq hr.2)
  have hgapT : Ioo l r ∩ T = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨hz1, hzT⟩
    rcases le_total z p with h | h
    · exact absurd (hlmax ⟨hzT, h⟩) (not_le.mpr hz1.1)
    · rcases le_total z q with h' | h'
      · have : z ∈ Icc p q ∩ T := ⟨⟨h, h'⟩, hzT⟩
        rw [hmissT] at this
        exact this
      · exact absurd (hrmin ⟨hzT, h'⟩) (not_le.mpr hz1.2)
  have heq := (hc T hT).2.2.2 l hl.1 r hr.1 hlr hgapT
  have hlU : γ l ∈ U := by
    rcases eq_or_lt_of_le hal with h | h
    · rw [← h]; exact haU
    · exact hUsub ⟨h, lt_of_le_of_lt hl.2 hpa'⟩
  have hrV : γ r ∈ V := by
    rcases eq_or_lt_of_le hrb with h | h
    · rw [h]; exact hbV
    · exact hVsub ⟨lt_of_lt_of_le hqb' hr.2, h⟩
  exact Set.disjoint_left.mp hUV hlU (heq ▸ hrV)

/-- There is a minimal admissible set. -/
theorem exists_minimal_admissible [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) :
    ∃ T, Minimal (IsAdmissible γ) T := by
  have hS : IsAdmissible γ (univ : Set unitInterval) :=
    ⟨isClosed_univ, mem_univ _, mem_univ _, fun a _ b _ hab h => by
      obtain ⟨z, hz⟩ := exists_between hab
      have : z ∈ Ioo a b ∩ univ := ⟨hz, mem_univ _⟩
      rw [h] at this
      exact absurd this (notMem_empty z)⟩
  obtain ⟨T, -, hT⟩ := zorn_superset_nonempty {T | IsAdmissible γ T}
    (fun c hc hchain hne => ⟨⋂₀ c, isAdmissible_sInter hγ hc hchain hne,
      fun T hT => sInter_subset_of_mem hT⟩) univ hS
  exact ⟨T, hT⟩

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
end

section
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology
variable {X : Type*} [TopologicalSpace X]
/-- A monotone continuous surjection of `[0, 1]` that is strictly increasing on a given dense-in-
itself order `Z`, and that closes every interval free of `Z`. This is where Cantor's isomorphism
theorem enters. -/
theorem exists_collapse (Z : Set unitInterval) (hne : Z.Nonempty)
    (hdense : ∀ y ∈ Z, ∀ y' ∈ Z, y < y' → ∃ z ∈ Z, y < z ∧ z < y')
    (hmax : ∀ y ∈ Z, ∃ z ∈ Z, y < z) (hmin : ∀ y ∈ Z, ∃ z ∈ Z, z < y) :
    ∃ c : unitInterval → unitInterval, Monotone c ∧ Continuous c ∧ Dense (c '' Z) ∧ c 0 = 0 ∧ c 1 = 1 ∧
      (∀ y ∈ Z, ∀ y' ∈ Z, y < y' → c y < c y') ∧
      (∀ s t : unitInterval, s < t → Ioc s t ∩ Z = ∅ → c s = c t) := by
  obtain ⟨S, hScount, hSdense⟩ := TopologicalSpace.exists_countable_dense Z
  -- Between two points of `Z` lies a point of `S`.
  have hbetween : ∀ y y' : Z, y < y' → ∃ d ∈ S, y < d ∧ d < y' := by
    intro y y' hyy
    obtain ⟨z, hz, h1, h2⟩ := hdense y.1 y.2 y'.1 y'.2 hyy
    have hopen : IsOpen {w : Z | y < w ∧ w < y'} :=
      isOpen_Ioo.preimage continuous_subtype_val
    obtain ⟨d, hd1, hd2⟩ := hSdense.inter_open_nonempty _ hopen ⟨⟨z, hz⟩, h1, h2⟩
    exact ⟨d, hd2, hd1.1, hd1.2⟩
  let D := S
  have : Countable D := hScount.to_subtype
  have hDne : Nonempty D := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨z, hz, hyz⟩ := hmax y hy
    obtain ⟨d, hd, -⟩ := hbetween ⟨y, hy⟩ ⟨z, hz⟩ hyz
    exact ⟨⟨d, hd⟩⟩
  have : DenselyOrdered D := ⟨fun a b hab => by
    obtain ⟨d, hd, h1, h2⟩ := hbetween a.1 b.1 hab
    exact ⟨⟨d, hd⟩, h1, h2⟩⟩
  have : NoMaxOrder D := ⟨fun a => by
    obtain ⟨z, hz, h⟩ := hmax a.1.1 a.1.2
    obtain ⟨d, hd, h1, -⟩ := hbetween a.1 ⟨z, hz⟩ h
    exact ⟨⟨d, hd⟩, h1⟩⟩
  have : NoMinOrder D := ⟨fun a => by
    obtain ⟨z, hz, h⟩ := hmin a.1.1 a.1.2
    obtain ⟨d, hd, -, h2⟩ := hbetween ⟨z, hz⟩ a.1 h
    exact ⟨⟨d, hd⟩, h2⟩⟩
  let E := Ioo (0 : ℚ) 1
  have : Countable E := Subtype.countable
  have hEne : Nonempty E := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have : DenselyOrdered E := ⟨fun a b hab => by
    obtain ⟨q, h1, h2⟩ := exists_between (show (a : ℚ) < b from hab)
    exact ⟨⟨q, a.2.1.trans h1, h2.trans b.2.2⟩, h1, h2⟩⟩
  have : NoMaxOrder E := ⟨fun a => by
    obtain ⟨q, h1, h2⟩ := exists_between a.2.2
    exact ⟨⟨q, a.2.1.trans h1, h2⟩, h1⟩⟩
  have : NoMinOrder E := ⟨fun a => by
    obtain ⟨q, h1, h2⟩ := exists_between a.2.1
    exact ⟨⟨q, h1, h2.trans a.2.2⟩, h2⟩⟩
  obtain ⟨e⟩ : Nonempty (D ≃o E) := Order.iso_of_countable_dense D E
  -- The real value attached to a point of `D`.
  let v : D → ℝ := fun d => ((e d : ℚ) : ℝ)
  have hv0 : ∀ d, 0 ≤ v d := fun d => by
    have := (e d).2.1
    simp only [v]
    exact_mod_cast this.le
  have hv1 : ∀ d, v d ≤ 1 := fun d => by
    have := (e d).2.2
    simp only [v]
    exact_mod_cast this.le
  have hvmono : ∀ {a b : D}, a ≤ b → v a ≤ v b := fun {a b} h => by
    have : (e a : ℚ) ≤ e b := e.monotone h
    simp only [v]
    exact_mod_cast this
  have hvstrict : ∀ {a b : D}, a < b → v a < v b := fun {a b} h => by
    have : (e a : ℚ) < e b := e.strictMono h
    simp only [v]
    exact_mod_cast this
  let W : unitInterval → Set ℝ := fun t => insert 0 (v '' {d : D | ((d : Z) : unitInterval) ≤ t})
  have hWbdd : ∀ t, BddAbove (W t) := fun t => ⟨1, by
    rintro x (rfl | ⟨d, -, rfl⟩)
    · exact zero_le_one
    · exact hv1 d⟩
  have hWne : ∀ t, (W t).Nonempty := fun t => ⟨0, mem_insert _ _⟩
  let r : unitInterval → ℝ := fun t => sSup (W t)
  have hr0 : ∀ t, 0 ≤ r t := fun t => le_csSup (hWbdd t) (mem_insert _ _)
  have hr1 : ∀ t, r t ≤ 1 := fun t => csSup_le (hWne t) (by
    rintro x (rfl | ⟨d, -, rfl⟩)
    · exact zero_le_one
    · exact hv1 d)
  let c : unitInterval → unitInterval := fun t => ⟨r t, hr0 t, hr1 t⟩
  have hcmono : Monotone c := by
    intro s t hst
    refine csSup_le_csSup (hWbdd t) (hWne s) ?_
    rintro x (rfl | ⟨d, hd, rfl⟩)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨d, le_trans hd hst, rfl⟩
  have hcD : ∀ d : D, r ((d : Z) : unitInterval) = v d := by
    intro d
    refine le_antisymm (csSup_le (hWne _) ?_) (le_csSup (hWbdd _)
        (mem_insert_of_mem _ ⟨d, le_refl ((d : Z) : unitInterval), rfl⟩))
    rintro x (rfl | ⟨d', hd', rfl⟩)
    · exact hv0 d
    · exact hvmono hd'
  have hdenseimg : Dense (c '' Z) := by
    refine dense_of_exists_between fun a b hab => ?_
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
    have hq0 : (0 : ℝ) < q := lt_of_le_of_lt a.2.1 h1
    have hq1 : (q : ℝ) < 1 := lt_of_lt_of_le h2 b.2.2
    have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
    have hq1' : q < (1 : ℚ) := by exact_mod_cast hq1
    let d : D := e.symm ⟨q, hq0', hq1'⟩
    have hdv : v d = q := by simp [v, d]
    refine ⟨c ((d : Z) : unitInterval), ⟨_, (d : Z).2, rfl⟩, ?_, ?_⟩
    · change (a : ℝ) < r _
      rw [hcD, hdv]
      exact h1
    · change r _ < (b : ℝ)
      rw [hcD, hdv]
      exact h2
  have hcc : Continuous c := hcmono.continuous_of_denseRange
    (hdenseimg.mono (image_subset_range c Z))
  have hsurj : Function.Surjective c := by
    have hcl : IsClosed (range c) := (isCompact_range hcc).isClosed
    have : range c = univ :=
      (hdenseimg.mono (image_subset_range c Z)).closure_eq ▸ hcl.closure_eq.symm
    exact range_eq_univ.mp this
  refine ⟨c, hcmono, hcc, hdenseimg, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hsurj 0
    have h := hcmono (unitInterval.nonneg' (t := t))
    rw [ht] at h
    exact le_antisymm h unitInterval.nonneg'
  · obtain ⟨t, ht⟩ := hsurj 1
    have h := hcmono (unitInterval.le_one' (t := t))
    rw [ht] at h
    exact le_antisymm unitInterval.le_one' h
  · intro y hy y' hy' hyy
    obtain ⟨d₁, hd₁, h1, h2⟩ := hbetween ⟨y, hy⟩ ⟨y', hy'⟩ hyy
    obtain ⟨d₂, hd₂, h3, h4⟩ := hbetween d₁ ⟨y', hy'⟩ h2
    have h5 : c y ≤ c (d₁ : unitInterval) := hcmono (le_of_lt h1)
    have h6 : c (d₂ : unitInterval) ≤ c y' := hcmono (le_of_lt h4)
    have h7 : c (d₁ : unitInterval) < c (d₂ : unitInterval) := by
      change r _ < r _
      rw [hcD ⟨d₁, hd₁⟩, hcD ⟨d₂, hd₂⟩]
      exact hvstrict h3
    exact lt_of_le_of_lt h5 (lt_of_lt_of_le h7 h6)
  · intro s t hst hgap
    refine Subtype.ext ?_
    change sSup (W s) = sSup (W t)
    have : W s = W t := by
      refine congrArg (insert 0) (congrArg _ ?_)
      ext d
      constructor
      · exact fun h => le_trans h hst.le
      · intro h
        by_contra hd
        have hm : ((d : Z) : unitInterval) ∈ Ioc s t ∩ Z := ⟨⟨not_le.mp hd, h⟩, (d : Z).2⟩
        rw [hgap] at hm
        exact hm
    rw [this]

section Minimal

variable [T2Space X] {γ : unitInterval → X} {T : Set unitInterval}

omit [TopologicalSpace X] [T2Space X] in
/-- In a minimal admissible set, equal values of `γ` leave no point of the set between them. -/
theorem Ioo_inter_eq_empty (hT : Minimal (IsAdmissible γ) T) {s t : unitInterval} (hs : s ∈ T)
    (ht : t ∈ T) (_hst : s < t) (heq : γ s = γ t) : Ioo s t ∩ T = ∅ := by
  have hadm : IsAdmissible γ (T \ Ioo s t) := by
    refine ⟨hT.1.1.sdiff isOpen_Ioo, ⟨hT.1.2.1, fun h =>
        absurd h.1 (unitInterval.nonneg' (t := s)).not_gt⟩,
      ⟨hT.1.2.2.1, fun h => absurd h.2 (unitInterval.le_one' (t := t)).not_gt⟩, ?_⟩
    rintro a ⟨haT, ha⟩ b ⟨hbT, hb⟩ hab hgap
    by_cases hempty : Ioo a b ∩ T = ∅
    · exact hT.1.2.2.2 a haT b hbT hab hempty
    obtain ⟨z, hz, hzT⟩ := nonempty_iff_ne_empty.mpr hempty
    have hzin : z ∈ Ioo s t := by
      by_contra hn
      have : z ∈ Ioo a b ∩ (T \ Ioo s t) := ⟨hz, hzT, hn⟩
      rw [hgap] at this
      exact this
    have has : a ≤ s := by
      by_contra hc
      exact ha ⟨not_le.mp hc, hz.1.trans hzin.2⟩
    have htb : t ≤ b := by
      by_contra hc
      exact hb ⟨hzin.1.trans hz.2, not_le.mp hc⟩
    have hab' : a = s := by
      by_contra hne
      have : s ∈ Ioo a b ∩ (T \ Ioo s t) :=
        ⟨⟨lt_of_le_of_ne has hne, hzin.1.trans hz.2⟩, hs, fun h => lt_irrefl _ h.1⟩
      rw [hgap] at this
      exact this
    have hbb : b = t := by
      by_contra hne
      have : t ∈ Ioo a b ∩ (T \ Ioo s t) :=
        ⟨⟨hz.1.trans hzin.2, lt_of_le_of_ne htb (Ne.symm hne)⟩, ht, fun h => lt_irrefl _ h.2⟩
      rw [hgap] at this
      exact this
    rw [hab', hbb]
    exact heq
  have hsub : T ⊆ T \ Ioo s t := hT.2 hadm sdiff_subset
  rw [eq_empty_iff_forall_notMem]
  rintro z ⟨hz, hzT⟩
  exact (hsub hzT).2 hz

end Minimal
end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
end

section
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology
variable {X : Type*} [TopologicalSpace X]
section Minimal
variable [T2Space X] {γ : unitInterval → X} {T : Set unitInterval}
/-- `t` is the right end of a gap of `T`. -/
def IsRightEnd (T : Set unitInterval) (t : unitInterval) : Prop := ∃ a ∈ T, a < t ∧ Ioo a t ∩ T = ∅

/-- Between two points of `T` with different values lies a point of `T` that is no right end, with
a third value. -/
theorem exists_between_of_ne (hγ : Continuous γ) (hT : Minimal (IsAdmissible γ) T)
    {s t : unitInterval} (hs : s ∈ T) (ht : t ∈ T) (hst : s < t) (hne : γ s ≠ γ t) :
    ∃ z ∈ T, s < z ∧ z < t ∧ ¬ IsRightEnd T z ∧ γ z ≠ γ s ∧ γ z ≠ γ t := by
  have hTc := hT.1.1
  have hA : IsCompact (T ∩ Icc s t ∩ γ ⁻¹' {γ s}) :=
    (hTc.inter isClosed_Icc).isCompact.inter_right (isClosed_singleton.preimage hγ)
  obtain ⟨a, ha, hamax⟩ := hA.exists_isGreatest ⟨s, ⟨hs, le_rfl, hst.le⟩, rfl⟩
  have hB : IsCompact (T ∩ Icc a t ∩ γ ⁻¹' {γ t}) :=
    (hTc.inter isClosed_Icc).isCompact.inter_right (isClosed_singleton.preimage hγ)
  obtain ⟨b, hb, hbmin⟩ := hB.exists_isLeast ⟨t, ⟨ht, ha.1.2.2, le_rfl⟩, rfl⟩
  have hγa : γ a = γ s := ha.2
  have hγb : γ b = γ t := hb.2
  have hab : a < b := lt_of_le_of_ne hb.1.2.1 fun h => hne (by rw [← hγa, h, hγb])
  have hgapne : Ioo a b ∩ T ≠ ∅ := fun h => hne
      (by rw [← hγa, ← hγb]; exact hT.1.2.2.2 a ha.1.1 b hb.1.1 hab h)
  obtain ⟨p, hp, hpT⟩ := nonempty_iff_ne_empty.mpr hgapne
  have hsa : s ≤ a := ha.1.2.1
  have hbt : b ≤ t := hb.1.2.2
  have hps : γ p ≠ γ s := fun h =>
    absurd (hamax ⟨⟨hpT, hsa.trans hp.1.le, hp.2.le.trans hbt⟩, h⟩) (not_le.mpr hp.1)
  have hpt : γ p ≠ γ t := fun h =>
    absurd (hbmin ⟨⟨hpT, hp.1.le, hp.2.le.trans hbt⟩, h⟩) (not_le.mpr hp.2)
  by_cases hre : IsRightEnd T p
  · obtain ⟨q, hqT, hqp, hgap⟩ := hre
    have hγq : γ q = γ p := hT.1.2.2.2 q hqT p hpT hqp hgap
    have haq : a ≤ q := by
      by_contra hc
      have : a ∈ Ioo q p ∩ T := ⟨⟨not_le.mp hc, hp.1⟩, ha.1.1⟩
      rw [hgap] at this
      exact this
    have haq' : a < q := lt_of_le_of_ne haq fun h => hps (by rw [← hγq, ← h, hγa])
    refine ⟨q, hqT, lt_of_le_of_lt hsa haq', hqp.trans (hp.2.trans_le hbt), ?_, hγq ▸ hps, hγq ▸
        hpt⟩
    rintro ⟨q', hq'T, hq'q, hgap'⟩
    have hγq' : γ q' = γ q := hT.1.2.2.2 q' hq'T q hqT hq'q hgap'
    have := Ioo_inter_eq_empty hT hq'T hpT (hq'q.trans hqp) (hγq'.trans hγq)
    have hm : q ∈ Ioo q' p ∩ T := ⟨⟨hq'q, hqp⟩, hqT⟩
    rw [this] at hm
    exact hm
  · exact ⟨p, hpT, lt_of_le_of_lt hsa hp.1, hp.2.trans_le hbt, hre, hps, hpt⟩

/-- The points of `T` that survive the collapse. -/
def coreSet (T : Set unitInterval) (γ : unitInterval → X) : Set unitInterval :=
  {t | t ∈ T ∧ ¬ IsRightEnd T t ∧ γ t ≠ γ 0 ∧ γ t ≠ γ 1}

theorem exists_core_between (hγ : Continuous γ) (hT : Minimal (IsAdmissible γ) T)
    (h01 : γ 0 ≠ γ 1) {s t : unitInterval} (hs : s ∈ T) (ht : t ∈ T) (hst : s < t) (hne : γ s ≠ γ t) :
    ∃ z ∈ coreSet T γ, s < z ∧ z < t ∧ γ z ≠ γ s := by
  have hTc := hT.1.1
  have h0T := hT.1.2.1
  have h1T := hT.1.2.2.1
  have hA : IsCompact (T ∩ γ ⁻¹' {γ 0}) := hTc.isCompact.inter_right
      (isClosed_singleton.preimage hγ)
  have hB : IsCompact (T ∩ γ ⁻¹' {γ 1}) := hTc.isCompact.inter_right
      (isClosed_singleton.preimage hγ)
  obtain ⟨a, ha, hamax⟩ := hA.exists_isGreatest ⟨0, h0T, rfl⟩
  obtain ⟨b, hb, hbmin⟩ := hB.exists_isLeast ⟨1, h1T, rfl⟩
  have hγa : γ a = γ 0 := ha.2
  have hγb : γ b = γ 1 := hb.2
  have h01lt : (0 : unitInterval) < 1 := zero_lt_one
  have hend0 : ∀ z ∈ T, z < a → z = 0 := by
    intro z hz hza
    by_contra h0
    have hzpos : 0 < z := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h0)
    have := Ioo_inter_eq_empty hT h0T ha.1 (hzpos.trans hza) hγa.symm
    have hm : z ∈ Ioo 0 a ∩ T := ⟨⟨hzpos, hza⟩, hz⟩
    rw [this] at hm
    exact hm
  have hend1 : ∀ z ∈ T, b < z → z = 1 := by
    intro z hz hbz
    by_contra h1
    have hzlt : z < 1 := lt_of_le_of_ne unitInterval.le_one' h1
    have := Ioo_inter_eq_empty hT hb.1 h1T (hbz.trans hzlt) hγb
    have hm : z ∈ Ioo b 1 ∩ T := ⟨⟨hbz, hzlt⟩, hz⟩
    rw [this] at hm
    exact hm
  have hab : a < b := by
    rcases lt_trichotomy a b with h | h | h
    · exact h
    · exact absurd (by rw [← hγa, h, hγb]) h01
    · exact absurd (by rw [← hγb, hend0 b hb.1 h]) h01.symm
  have hsb : s < b := by
    by_contra hc
    rw [not_lt] at hc
    have ht1 : t = 1 := hend1 t ht (lt_of_le_of_lt hc hst)
    rcases eq_or_lt_of_le hc with h | h
    · exact hne (by rw [← h, hγb, ht1])
    · have hs1 := hend1 s hs h
      rw [hs1, ht1] at hst
      exact lt_irrefl _ hst
  have hat : a < t := by
    by_contra hc
    rw [not_lt] at hc
    have hs0 : s = 0 := hend0 s hs (lt_of_lt_of_le hst hc)
    rcases eq_or_lt_of_le hc with h | h
    · exact hne (by rw [h, hγa, hs0])
    · have ht0 := hend0 t ht h
      rw [ht0, hs0] at hst
      exact lt_irrefl _ hst
  set s₁ := max s a with hs₁
  set t₁ := min t b with ht₁
  have hs₁T : s₁ ∈ T := by
    rcases max_choice s a with h | h <;> rw [hs₁, h]
    · exact hs
    · exact ha.1
  have ht₁T : t₁ ∈ T := by
    rcases min_choice t b with h | h <;> rw [ht₁, h]
    · exact ht
    · exact hb.1
  have hst₁ : s₁ < t₁ := max_lt (lt_min hst hsb) (lt_min hat hab)
  have hne₁ : γ s₁ ≠ γ t₁ := by
    intro h
    rcases max_choice s a with h1 | h1 <;> rcases min_choice t b with h2 | h2 <;>
      rw [hs₁, ht₁, h1, h2] at h
    · exact hne h
    · exact absurd (hbmin ⟨hs, h.trans hγb⟩) (not_le.mpr hsb)
    · exact absurd (hamax ⟨ht, (h.symm.trans hγa)⟩) (not_le.mpr hat)
    · exact h01 (by rw [← hγa, h, hγb])
  obtain ⟨z, hzT, h1, h2, hre, h3, h4⟩ := exists_between_of_ne hγ hT hs₁T ht₁T hst₁ hne₁
  have hza : a < z := lt_of_le_of_lt (le_max_right _ _) h1
  have hzb : z < b := lt_of_lt_of_le h2 (min_le_right _ _)
  have hz0 : γ z ≠ γ 0 := fun h => absurd (hamax ⟨hzT, h⟩) (not_le.mpr hza)
  have hz1 : γ z ≠ γ 1 := fun h => absurd (hbmin ⟨hzT, h⟩) (not_le.mpr hzb)
  refine ⟨z, ⟨hzT, hre, hz0, hz1⟩, lt_of_le_of_lt (le_max_left _ _) h1,
    lt_of_lt_of_le h2 (min_le_left _ _), ?_⟩
  intro h
  rcases max_choice s a with h' | h'
  · rw [hs₁, h'] at h3
    exact h3 h
  · -- Here `s ≤ a`, and `γ z = γ s` puts `a` strictly between `s` and `z` unless `s = a`.
    rw [hs₁, h'] at h3
    have hsa : s ≤ a := max_eq_right_iff.mp h'
    rcases eq_or_lt_of_le hsa with he | hl
    · exact h3 (by rw [h, he])
    · have := Ioo_inter_eq_empty hT hs hzT (hl.trans hza) h.symm
      have hm : a ∈ Ioo s z ∩ T := ⟨⟨hl, hza⟩, ha.1⟩
      rw [this] at hm
      exact hm

end Minimal

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
end

end A3ControlledPlanarChild

namespace A3ControlledPlanarChild
section
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology
variable {X : Type*} [TopologicalSpace X]
/-- **Arcs in paths.** A path with different ends in a Hausdorff space contains an injective path
with the same ends. -/
theorem exists_arc_of_path [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) (h01 : γ 0 ≠ γ 1) :
    ∃ e : unitInterval → X, Continuous e ∧ Function.Injective e ∧ e 0 = γ 0 ∧ e 1 = γ 1 ∧
      range e ⊆ range γ := by
  classical
  obtain ⟨T, hT⟩ := exists_minimal_admissible hγ
  have h0T := hT.1.2.1
  have h1T := hT.1.2.2.1
  have h01lt : (0 : unitInterval) < 1 := zero_lt_one
  have hZsub : coreSet T γ ⊆ T := fun _ h => h.1
  have hcore := fun {s t : unitInterval} => @exists_core_between X _ _ γ T hγ hT h01 s t
  have hdist : ∀ y ∈ coreSet T γ, ∀ y' ∈ coreSet T γ, y < y' → γ y ≠ γ y' := by
    intro y hy y' hy' hyy heq
    exact hy'.2.1 ⟨y, hy.1, hyy, Ioo_inter_eq_empty hT hy.1 hy'.1 hyy heq⟩
  obtain ⟨c, hcm, hcc, hcd, hc0, hc1, hcs, hcgap⟩ := exists_collapse (coreSet T γ)
    (by
      obtain ⟨z, hz, -⟩ := hcore h0T h1T h01lt h01
      exact ⟨z, hz⟩)
    (fun y hy y' hy' hyy => by
      obtain ⟨z, hz, h1, h2, -⟩ := hcore hy.1 hy'.1 hyy (hdist y hy y' hy' hyy)
      exact ⟨z, hz, h1, h2⟩)
    (fun y hy => by
      have hy1 : y < 1 := lt_of_le_of_ne unitInterval.le_one' fun h => hy.2.2.2 (by rw [h])
      obtain ⟨z, hz, h1, -⟩ := hcore hy.1 h1T hy1 hy.2.2.2
      exact ⟨z, hz, h1⟩)
    (fun y hy => by
      have hy0 : 0 < y := lt_of_le_of_ne unitInterval.nonneg' fun h => hy.2.2.1 (by rw [← h])
      obtain ⟨z, hz, -, h2, -⟩ := hcore h0T hy.1 hy0 (Ne.symm hy.2.2.1)
      exact ⟨z, hz, h2⟩)
  have hTcl : IsClosed T := hT.1.1
  have hcT : c '' T = univ := by
    have h1 : IsClosed (c '' T) := (hTcl.isCompact.image hcc).isClosed
    have h2 : closure (c '' coreSet T γ) ⊆ c '' T :=
      h1.closure_subset_iff.mpr (image_mono hZsub)
    rw [hcd.closure_eq] at h2
    exact univ_subset_iff.mp h2
  -- Equal images under `c` force equal values of `γ`.
  have hlt : ∀ s ∈ T, ∀ t ∈ T, s < t → γ s ≠ γ t → c s < c t := by
    intro s hs t ht hst hne
    obtain ⟨z, hz, h1, h2, h3⟩ := hcore hs ht hst hne
    obtain ⟨z', hz', h4, h5, -⟩ := hcore hs hz.1 h1 (Ne.symm h3)
    exact lt_of_le_of_lt (hcm h4.le) (lt_of_lt_of_le (hcs z' hz' z hz h5) (hcm h2.le))
  have hfib : ∀ s ∈ T, ∀ t ∈ T, c s = c t → γ s = γ t := by
    intro s hs t ht h
    rcases lt_trichotomy s t with hst | rfl | hst
    · by_contra hne
      exact absurd h (hlt s hs t ht hst hne).ne
    · rfl
    · by_contra hne
      exact absurd h (hlt t ht s hs hst (Ne.symm hne)).ne'
  let cT : T → unitInterval := fun t => c t
  have hcTc : Continuous cT := hcc.comp continuous_subtype_val
  have hcTs : Function.Surjective cT := fun r => by
    have : r ∈ c '' T := hcT ▸ mem_univ r
    obtain ⟨t, ht, rfl⟩ := this
    exact ⟨⟨t, ht⟩, rfl⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTcl.isCompact
  have hq : IsQuotientMap cT := hcTc.isClosedMap.isQuotientMap hcTc hcTs
  let e : unitInterval → X := fun r => γ (Classical.choose (hcTs r)).1
  have hee : ∀ t : T, e (cT t) = γ t := fun t =>
    hfib _ (Classical.choose (hcTs (cT t))).2 _ t.2 (Classical.choose_spec (hcTs (cT t)))
  have hecont : Continuous e := by
    rw [hq.continuous_iff]
    have : e ∘ cT = fun t : T => γ t := funext hee
    rw [this]
    exact hγ.comp continuous_subtype_val
  refine ⟨e, hecont, ?_, ?_, ?_, ?_⟩
  · intro r r' h
    obtain ⟨s, rfl⟩ := hcTs r
    obtain ⟨t, rfl⟩ := hcTs r'
    rw [hee, hee] at h
    have key : ∀ s t : unitInterval, s ∈ T → t ∈ T → s < t → γ s = γ t → c s = c t := by
      intro s t hs ht hst heq
      refine hcgap s t hst ?_
      have hgap := Ioo_inter_eq_empty hT hs ht hst heq
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨hz1, hz2⟩
      rcases eq_or_lt_of_le hz1.2 with he | hl
      · exact (he ▸ hz2).2.1 ⟨s, hs, hst, hgap⟩
      · have : z ∈ Ioo s t ∩ T := ⟨⟨hz1.1, hl⟩, hz2.1⟩
        rw [hgap] at this
        exact this
    rcases lt_trichotomy s.1 t.1 with hst | hst | hst
    · exact key _ _ s.2 t.2 hst h
    · exact congrArg cT (Subtype.ext hst)
    · exact (key _ _ t.2 s.2 hst h.symm).symm
  · have := hee ⟨0, h0T⟩
    simpa [cT, hc0] using this
  · have := hee ⟨1, h1T⟩
    simpa [cT, hc1] using this
  · rintro _ ⟨r, rfl⟩
    exact ⟨_, rfl⟩

end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/Crossing.lean line 34
namespace OMA.PlanarSchoenfliesSource

open Set Topology Metric Complex

universe u

/-- Two logarithms on closed sets with a preconnected intersection differ by a constant there, so
they paste to a logarithm on the union. -/
theorem HasLogOn.union_of_isPreconnected {T : Type u} [TopologicalSpace T] {A B : Set T}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : IsPreconnected (A ∩ B)) {f : T → ℂ}
    (h₁ : HasLogOn A f) (h₂ : HasLogOn B f) : HasLogOn (A ∪ B) f := by
  obtain ⟨gA, cA, eA⟩ := h₁
  obtain ⟨gB, cB, eB⟩ := h₂
  by_cases hne : (A ∩ B).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let c := gA x₀ - gB x₀
    have hexp : ∀ x ∈ A ∩ B, exp (gA x - gB x) = 1 := fun x hx => by
      rw [exp_sub, ← eA x hx.1, ← eB x hx.2]
      have : exp (gB x) ≠ 0 := exp_ne_zero _
      rw [← eB x hx.2] at this
      exact div_self this
    have hc : exp c = 1 := hexp x₀ hx₀
    refine hasLogOn_union (gA := gA) (gB := fun x => gB x + c) hA hB cA
      (cB.add continuousOn_const) eA (fun x hx => ?_) fun x hx => ?_
    · simp only [exp_add, hc, mul_one]
      exact eB x hx
    · have := eq_of_exp_eq_one (g := fun x => gA x - gB x) hAB
        ((cA.mono inter_subset_left).sub (cB.mono inter_subset_right)) hexp hx hx₀
      simp only [c]
      linear_combination this
  · exact hasLogOn_union hA hB cA cB eA eB fun x hx => absurd ⟨x, hx⟩ hne

/-- **Janiszewski's theorem.** If the compact sets `K₁, K₂` have a preconnected intersection and
neither of them separates `a` from `b`, then their union does not separate `a` from `b`. -/
theorem janiszewski {K₁ K₂ : Set ℂ} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hK : IsPreconnected (K₁ ∩ K₂)) {a b : ℂ} (ha : a ∉ K₁ ∪ K₂) (hb : b ∉ K₁ ∪ K₂)
    (hab₁ : b ∈ connectedComponentIn K₁ᶜ a) (hab₂ : b ∈ connectedComponentIn K₂ᶜ a) :
    b ∈ connectedComponentIn (K₁ ∪ K₂)ᶜ a := by
  have l₁ := hasLogOn_div_of_same_component h₁.isClosed (fun h => ha (Or.inl h)) hab₁
  have l₂ := hasLogOn_div_of_same_component h₂.isClosed (fun h => ha (Or.inr h)) hab₂
  have l := (l₁.union_of_isPreconnected h₁.isClosed h₂.isClosed hK (h₂ := l₂)).inv
  have heq := component_eq_of_hasLogOn (h₁.union h₂) ha hb (l.congr fun z _ => by rw [inv_div])
  rw [heq]
  exact mem_connectedComponentIn hb
end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanDomain.lean line 32
namespace OMA.PlanarSchoenfliesSource

open Set Topology Metric Complex

/-- The points of an `O`-arc at parameter `θ` from the point at parameter `t`. -/
noncomputable def arcPoint {F : Set ℂ} (φ : Circle ≃ₜ F) (t : Circle) (θ : ℝ) : ℂ :=
  (φ (t * Circle.exp θ)).1

theorem continuous_arcPoint {F : Set ℂ} (φ : Circle ≃ₜ F) :
    Continuous fun p : Circle × ℝ => arcPoint φ p.1 p.2 := by
  unfold arcPoint
  have : Continuous fun p : Circle × ℝ => p.1 * Circle.exp p.2 := by
    exact continuous_fst.mul (Circle.exp.continuous.comp continuous_snd)
  exact continuous_subtype_val.comp (φ.continuous.comp this)

/-- Every point of the circle is `t * exp θ` with `θ` in `[-η, 2π - η)`. -/
theorem exists_angle_near (t s : Circle) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ Real.pi) :
    ∃ θ : ℝ, -η ≤ θ ∧ θ ≤ 2 * Real.pi - η ∧ s = t * Circle.exp θ := by
  set a := (t⁻¹ * s) with ha
  have hrep : t⁻¹ * s = Circle.exp (Complex.arg (a : ℂ)) := (Circle.exp_arg a).symm
  have hs : s = t * Circle.exp (Complex.arg (a : ℂ)) := by
    rw [← hrep]
    group
  by_cases h : -η ≤ Complex.arg (a : ℂ)
  · refine ⟨Complex.arg (a : ℂ), h, ?_, hs⟩
    linarith [Complex.arg_le_pi (a : ℂ)]
  · rw [not_le] at h
    refine ⟨Complex.arg (a : ℂ) + 2 * Real.pi, by linarith [Complex.neg_pi_lt_arg (a : ℂ)],
      by linarith, ?_⟩
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    exact hs

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
end

section
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric Complex
/-- Near parameters give near points of the arc, uniformly. Far parameters give far points. -/
theorem exists_arc_constants {F : Set ℂ} (φ : Circle ≃ₜ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ρ : ℝ, 0 < η ∧ η < Real.pi ∧ 0 < ρ ∧
      (∀ t θ, |θ| ≤ η → dist (arcPoint φ t θ) (arcPoint φ t 0) < ε) ∧
      (∀ t θ, θ ∈ Icc η (2 * Real.pi - η) → ρ ≤ dist (arcPoint φ t θ) (arcPoint φ t 0)) := by
  have hunif : UniformContinuous fun s : Circle => (φ s).1 :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp φ.continuous)
  obtain ⟨η₀, hη₀, hη⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
  set η := min (η₀ / 2) 1 with hηdef
  have hηpos : 0 < η := lt_min (by positivity) one_pos
  have hηpi : η < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.two_le_pi])
  have hηle : η < η₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hcomp : IsCompact ((univ : Set Circle) ×ˢ Icc η (2 * Real.pi - η)) :=
    isCompact_univ.prod isCompact_Icc
  have hne : ((univ : Set Circle) ×ˢ Icc η (2 * Real.pi - η)).Nonempty :=
    ⟨(1, η), mem_univ _, by constructor <;> linarith [Real.two_le_pi]⟩
  let G : Circle × ℝ → ℝ := fun p => dist (arcPoint φ p.1 p.2) (arcPoint φ p.1 0)
  have hG : Continuous G := by
    have h1 := continuous_arcPoint φ
    have h2 : Continuous fun p : Circle × ℝ => arcPoint φ p.1 0 :=
      h1.comp (continuous_fst.prodMk continuous_const)
    exact h1.dist h2
  obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hne hG.continuousOn
  have hpos : 0 < G p := by
    rw [dist_pos]
    intro heq
    have hinj := φ.injective (Subtype.ext heq)
    have h1 : Circle.exp p.2 = 1 := by
      have : p.1 * Circle.exp p.2 = p.1 * Circle.exp 0 := hinj
      simpa using this
    have hθ := hp.2
    have h2 : Circle.exp p.2 = Circle.exp 0 := by simpa using h1
    rw [Circle.exp_eq_exp] at h2
    obtain ⟨m, hm⟩ := h2
    have hle : ((m : ℝ)) * (2 * Real.pi) = p.2 := by linarith
    have hm0 : (0 : ℝ) < m := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hθ.1, Real.pi_pos]
    have hm1 : (m : ℝ) < 1 := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hθ.2, Real.pi_pos]
    have h3 : 0 < m := by exact_mod_cast hm0
    have h4 : m < 1 := by exact_mod_cast hm1
    omega
  refine ⟨η, G p, hηpos, hηpi, hpos, fun t θ hθ => ?_, fun t θ hθ => ?_⟩
  · refine hη ?_
    have : dist (t * Circle.exp θ) (t * Circle.exp 0) ≤ |θ| := by
      rw [Circle.exp_zero, mul_one]
      change dist ((t * Circle.exp θ : Circle) : ℂ) (t : ℂ) ≤ |θ|
      have h1 : ((t * Circle.exp θ : Circle) : ℂ) - (t : ℂ) = t * (exp (I * θ) - 1) := by
        rw [Circle.coe_mul, Circle.coe_exp]
        ring_nf
      rw [dist_eq_norm, h1, norm_mul, Circle.norm_coe, one_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    exact lt_of_le_of_lt this (lt_of_le_of_lt hθ hηle)
  · exact isMinOn_iff.mp hmin (t, θ) ⟨mem_univ t, hθ⟩

/-- **Uniform local connectivity.** Nearby points in one component of the complement of an `O`-arc
are joined in the complement by a small connected set. -/
theorem exists_small_connector {F : Set ℂ} (φ : Circle ≃ₜ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℂ, x ∉ F → y ∉ F → y ∈ connectedComponentIn Fᶜ x → dist x y < δ →
      ∃ C : Set ℂ, IsPathConnected C ∧ C ⊆ Fᶜ ∧ x ∈ C ∧ y ∈ C ∧ C ⊆ ball x ε := by
  obtain ⟨η, ρ, hη, hηπ, hρ, hnear, hfar⟩ := exists_arc_constants φ (half_pos hε)
  refine ⟨min ρ (ε / 2), lt_min hρ (half_pos hε), fun x y hx hy hxy hdist => ?_⟩
  have hδρ : dist x y < ρ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hδε : dist x y < ε / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
  by_cases hseg : Disjoint (segment ℝ x y) F
  · refine ⟨segment ℝ x y, (convex_segment x y).isPathConnected ⟨x, left_mem_segment ℝ x y⟩, ?_,
      left_mem_segment ℝ x y, right_mem_segment ℝ x y, ?_⟩
    · exact fun z hz hzF => Set.disjoint_left.mp hseg hz hzF
    · refine (convex_ball x ε).segment_subset (mem_ball_self hε) ?_
      rw [mem_ball']
      linarith
  obtain ⟨u, huseg, huF⟩ := not_disjoint_iff.mp hseg
  have hFc : IsCompact F := isCompact_of_oArc φ
  let t : Circle := φ.symm ⟨u, huF⟩
  have hut : arcPoint φ t 0 = u := by
    simp [arcPoint, t]
  have hthetac : Continuous fun θ : ℝ => arcPoint φ t θ :=
    (continuous_arcPoint φ).comp (continuous_const.prodMk continuous_id)
  set A := (fun θ : ℝ => arcPoint φ t θ) '' Icc (-η) η with hA
  set A' := (fun θ : ℝ => arcPoint φ t θ) '' Icc η (2 * Real.pi - η) with hA'
  have hAc : IsCompact A := isCompact_Icc.image hthetac
  have hA'c : IsCompact A' := isCompact_Icc.image hthetac
  have hcover : F = A ∪ A' := by
    ext z
    constructor
    · intro hz
      obtain ⟨θ, h1, h2, h3⟩ := exists_angle_near t (φ.symm ⟨z, hz⟩) η hη.le hηπ.le
      have hzθ : arcPoint φ t θ = z := by
        simp [arcPoint, ← h3]
      by_cases hθ : θ ≤ η
      · exact Or.inl ⟨θ, ⟨h1, hθ⟩, hzθ⟩
      · exact Or.inr ⟨θ, ⟨(not_le.mp hθ).le, h2⟩, hzθ⟩
    · rintro (⟨θ, -, rfl⟩ | ⟨θ, -, rfl⟩) <;> exact (φ _).2
  have hAball : A ⊆ ball u (ε / 2) := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [mem_ball, ← hut]
    exact hnear t θ (abs_le.mpr hθ)
  have hA'far : ∀ z ∈ A', ρ ≤ dist z u := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [← hut]
    exact hfar t θ hθ
  have hxu : dist x u ≤ dist x y := by
    have h := (convex_closedBall x (dist x y)).segment_subset
      (mem_closedBall_self dist_nonneg) (mem_closedBall'.mpr le_rfl) huseg
    exact mem_closedBall'.mp h
  have hyu : dist y u ≤ dist x y := by
    have h := (convex_closedBall y (dist x y)).segment_subset
      (mem_closedBall.mpr le_rfl) (mem_closedBall_self dist_nonneg) huseg
    exact mem_closedBall'.mp h
  have hsegball : segment ℝ x y ⊆ ball u (dist x y + (min ρ (ε / 2) - dist x y) / 2) := by
    have hgap : 0 < min ρ (ε / 2) - dist x y := by linarith
    refine (convex_ball _ _).segment_subset ?_ ?_ <;> rw [mem_ball] <;> linarith
  have hsegmin : ∀ w ∈ segment ℝ x y, dist w u < min ρ (ε / 2) := by
    intro w hw
    have := mem_ball.mp (hsegball hw)
    linarith
  set E := sphere u (ε / 2) with hE
  have hEc : IsCompact E := isCompact_sphere u _
  set K := A' ∪ E with hK
  have hKc : IsCompact K := hA'c.union hEc
  have hsegK : segment ℝ x y ⊆ Kᶜ := by
    rintro w hw (h | h)
    · linarith [hA'far w h, hsegmin w hw, min_le_left ρ (ε / 2)]
    · have h' : dist w u = ε / 2 := h
      linarith [hsegmin w hw, min_le_right ρ (ε / 2)]
  have hxseg := left_mem_segment ℝ x y
  have hyseg := right_mem_segment ℝ x y
  have hyK : y ∈ connectedComponentIn Kᶜ x :=
    (convex_segment x y).isPreconnected.subset_connectedComponentIn hxseg hsegK hyseg
  obtain ⟨l₂, hl₂c, hl₂⟩ := hasLogOn_div_of_same_component hKc.isClosed (hsegK hxseg) hyK
  obtain ⟨l₁, hl₁c, hl₁⟩ := hasLogOn_div_of_same_component hFc.isClosed hx hxy
  have hA'F : A' ⊆ F := by rw [hcover]; exact subset_union_right
  have hAF : A ⊆ F := by rw [hcover]; exact subset_union_left
  have hA'pre : IsPreconnected A' := isPreconnected_Icc.image _ hthetac.continuousOn
  have hexp : ∀ z ∈ A', exp (l₂ z - l₁ z) = 1 := by
    intro z hz
    have h1 := hl₁ z (hA'F hz)
    have h2 := hl₂ z (Or.inl hz)
    rw [exp_sub, ← h1, ← h2]
    refine div_self ?_
    rw [h1]
    exact exp_ne_zero _
  have hdiff : ContinuousOn (fun z => l₂ z - l₁ z) A' :=
    (hl₂c.mono subset_union_left).sub (hl₁c.mono hA'F)
  have hp : arcPoint φ t η ∈ A' := ⟨η, ⟨le_rfl, by linarith⟩, rfl⟩
  set k := l₂ (arcPoint φ t η) - l₁ (arcPoint φ t η) with hk
  have hkexp : exp k = 1 := hexp _ hp
  have hlogU : HasLogOn (A ∪ K) fun z => (z - y) / (z - x) := by
    refine hasLogOn_union (gA := fun z => l₁ z + k) (gB := l₂) hAc.isClosed hKc.isClosed
      ((hl₁c.mono hAF).add continuousOn_const) hl₂c (fun z hz => ?_) hl₂ ?_
    · rw [exp_add, hkexp, mul_one]
      exact hl₁ z (hAF hz)
    · rintro z ⟨hzA, hzK⟩
      have hzA' : z ∈ A' := by
        rcases hzK with h | h
        · exact h
        · have h' : dist z u = ε / 2 := h
          exact absurd (mem_ball.mp (hAball hzA)) (by linarith)
      have := eq_of_exp_eq_one hA'pre hdiff hexp hzA' hp
      linear_combination -this
  have hUc : IsCompact (A ∪ K) := hAc.union hKc
  have hset : A ∪ K = F ∪ E := by rw [hK, ← union_assoc, ← hcover]
  rw [hset] at hlogU hUc
  have hxU : x ∉ F ∪ E := fun h => h.elim hx fun h' => hsegK hxseg (Or.inr h')
  have hyU : y ∉ F ∪ E := fun h => h.elim hy fun h' => hsegK hyseg (Or.inr h')
  have hcomp := component_eq_of_hasLogOn hUc hxU hyU
    (hlogU.inv.congr fun z _ => by rw [inv_div])
  have hyin : y ∈ connectedComponentIn (F ∪ E)ᶜ x := hcomp ▸ mem_connectedComponentIn hyU
  have hxin : x ∈ connectedComponentIn (F ∪ E)ᶜ x := mem_connectedComponentIn hxU
  refine ⟨connectedComponentIn (F ∪ E)ᶜ x,
    (isOpen_component hUc.isClosed x).isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr hxU), ?_, hxin, hyin, ?_⟩
  · exact fun z hz hzF => connectedComponentIn_subset _ _ hz (Or.inl hzF)
  · intro z hz
    have hball : z ∈ ball u (ε / 2) := by
      by_contra hout
      obtain ⟨w, hw1, hw2⟩ := inter_frontier_nonempty_of_isPreconnected (U := ball u (ε / 2))
        (isPreconnected_connectedComponentIn (F := (F ∪ E)ᶜ) (x := x))
        ⟨x, hxin, by rw [mem_ball]; linarith⟩ ⟨z, hz, hout⟩
      exact connectedComponentIn_subset _ _ hw1 (Or.inr (frontier_ball_subset_sphere hw2))
    rw [mem_ball] at hball ⊢
    have := dist_triangle z u x
    rw [dist_comm u x] at this
    linarith


end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
end

end A3ControlledPlanarChild

namespace A3ControlledPlanarChild
section
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric Complex
/-- A sequence of paths, each starting where the last one ends, that tends to a point `L` joins to
a single path ending at `L`. -/
theorem exists_path_of_tendsto {p : ℕ → unitInterval → ℂ} (hp : ∀ n, Continuous (p n))
    (hlink : ∀ n, p n 1 = p (n + 1) 0) {L : ℂ} {r : ℕ → ℝ}
        (hr : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hclose : ∀ n t, dist (p n t) L ≤ r n) :
    ∃ γ : unitInterval → ℂ, Continuous γ ∧ γ 0 = p 0 0 ∧ γ 1 = L ∧ ∀ t, t ≠ 1 → ∃ n s, γ t = p n s := by
  classical
  let p' : ℕ → ℝ → ℂ := fun n s => p n (projIcc 0 1 zero_le_one s)
  have hp'c : ∀ n, Continuous (p' n) := fun n => (hp n).comp continuous_projIcc
  have hp'0 : ∀ n, p' n 0 = p n 0 := fun n => by
    simp only [p', projIcc_left]
    rfl
  have hp'1 : ∀ n, p' n 1 = p n 1 := fun n => by
    simp only [p', projIcc_right]
    rfl
  let Γ : ℝ → ℂ := fun s => p' ⌊s⌋₊ (s - ⌊s⌋₊)
  have hstep : ∀ n : ℕ, ContinuousOn Γ (Icc (n : ℝ) (n + 1)) := by
    intro n
    have hc : ContinuousOn (fun s : ℝ => p' n (s - n)) (Icc (n : ℝ) (n + 1)) :=
      ((hp'c n).comp (continuous_id.sub continuous_const)).continuousOn
    refine hc.congr fun s hs => ?_
    rcases eq_or_lt_of_le hs.2 with h | h
    · have hfl : ⌊s⌋₊ = n + 1 := by
        rw [h]
        exact_mod_cast Nat.floor_natCast (R := ℝ) (n + 1)
      simp only [Γ, hfl]
      rw [h]
      push_cast
      rw [show (n : ℝ) + 1 - (n + 1) = 0 by ring, show (n : ℝ) + 1 - n = 1 by ring, hp'0, hp'1,
        hlink]
    · have hfl : ⌊s⌋₊ = n := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hs.1)).mpr ⟨hs.1, h⟩
      simp only [Γ, hfl]
  have hIic : ∀ N : ℕ, ContinuousOn Γ (Iic (N : ℝ)) := by
    intro N
    induction N with
    | zero =>
      have hc : ContinuousOn Γ (Iic (0 : ℝ)) :=
        (continuousOn_const (c := p 0 0)).congr fun s hs => by
          have hs' : s ≤ 0 := hs
          simp only [Γ, Nat.floor_of_nonpos hs', Nat.cast_zero, sub_zero, p']
          rw [projIcc_of_le_left _ hs']
          rfl
      simpa using hc
    | succ N ih =>
      have heq : Iic ((N + 1 : ℕ) : ℝ) = Iic (N : ℝ) ∪ Icc (N : ℝ) (N + 1) := by
        push_cast
        exact (Iic_union_Icc_eq_Iic (by linarith)).symm
      rw [heq]
      exact ih.union_of_isClosed (hstep N) isClosed_Iic isClosed_Icc
  have hΓ : Continuous Γ := by
    rw [continuous_iff_continuousAt]
    intro s
    obtain ⟨N, hN⟩ := exists_nat_gt s
    exact (hIic N).continuousAt (Iic_mem_nhds hN)
  have hΓclose : ∀ s, dist (Γ s) L ≤ r ⌊s⌋₊ := fun s => hclose _ _
  let γ : unitInterval → ℂ := fun t => if (t : ℝ) < 1 then Γ ((t : ℝ) / (1 - t)) else L
  have hγlt : ∀ t : unitInterval, (t : ℝ) < 1 → γ t = Γ ((t : ℝ) / (1 - t)) := fun t ht => by
    simp only [γ, ht, ite_true]
  have hγ1 : γ 1 = L := by
    simp [γ]
  refine ⟨γ, ?_, ?_, hγ1, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : (t : ℝ) < 1
    · have hev : ∀ᶠ u : unitInterval in 𝓝 t, γ u = Γ ((u : ℝ) / (1 - u)) := by
        have : IsOpen {u : unitInterval | (u : ℝ) < 1} := isOpen_lt continuous_subtype_val continuous_const
        filter_upwards [this.mem_nhds ht] with u hu using hγlt u hu
      refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hev)
      have h1 : ContinuousAt (fun u : unitInterval => (u : ℝ) / (1 - u)) t :=
        continuous_subtype_val.continuousAt.div (continuous_const.sub
            continuous_subtype_val).continuousAt
          (by linarith)
      exact hΓ.continuousAt.comp h1
    · have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht))
      subst ht1
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hr).2 ε hε)
      have hNpos : (0 : ℝ) < N + 1 := by positivity
      refine ⟨1 / (N + 1), by positivity, fun u hu => ?_⟩
      rw [hγ1]
      by_cases hu1 : (u : ℝ) < 1
      · rw [hγlt u hu1]
        have hd : 1 - (u : ℝ) < 1 / (N + 1) := by
          have h2 : dist (u : ℝ) 1 < 1 / (N + 1) := hu
          rw [Real.dist_eq, abs_lt] at h2
          linarith [h2.1]
        have hpos : 0 < 1 - (u : ℝ) := by linarith
        have hs : (N : ℝ) ≤ (u : ℝ) / (1 - u) := by
          rw [le_div_iff₀ hpos]
          rw [lt_div_iff₀ hNpos] at hd
          nlinarith
        have hfl : N ≤ ⌊(u : ℝ) / (1 - u)⌋₊ := Nat.le_floor hs
        exact lt_of_le_of_lt (hΓclose _) (hN _ hfl)
      · have hu' : u = 1 := Subtype.ext (le_antisymm u.2.2 (not_lt.mp hu1))
        rw [hu', hγ1, dist_self]
        exact hε
  · rw [hγlt 0 (by simp)]
    simp only [Γ, Icc.coe_zero, zero_div, Nat.floor_zero, Nat.cast_zero, sub_zero, hp'0]
  · intro t ht
    have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)
    exact ⟨_, _, hγlt t ht1⟩

/-- Each point of an `O`-arc is a limit of points of each component of the complement. -/
theorem subset_closure_component {F : Set ℂ} (φ : Circle ≃ₜ F) {x : ℂ} (hx : x ∉ F) :
    F ⊆ closure (connectedComponentIn Fᶜ x) := by
  obtain ⟨A, B, ⟨-, hcomp, hAf, hBf⟩, -, -⟩ := jordan_complex φ
  rw [← compl_eq_univ_sdiff] at hcomp
  have hx' : connectedComponentIn Fᶜ x ∈ componentsIn Fᶜ := mem_image_of_mem _ hx
  rw [hcomp] at hx'
  rcases hx' with h | h
  · rw [h]
    exact hAf.symm.subset.trans frontier_subset_closure
  · rw [mem_singleton_iff.mp h]
    exact hBf.symm.subset.trans frontier_subset_closure

/-- **Accessibility.** Every point of an `O`-arc is the end of a path that otherwise stays in a
given component of the complement. -/
theorem exists_path_to_boundary {F : Set ℂ} (φ : Circle ≃ₜ F) {x p : ℂ} (hx : x ∉ F) (hp : p ∈ F) :
    ∃ γ : unitInterval → ℂ, Continuous γ ∧ γ 0 = x ∧ γ 1 = p ∧
      ∀ t, t ≠ 1 → γ t ∈ connectedComponentIn Fᶜ x := by
  classical
  set U := connectedComponentIn Fᶜ x with hU
  have hFc := (isCompact_of_oArc φ).isClosed
  have hε : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  choose δ hδ hconn using fun n => exists_small_connector φ (hε n)
  let η : ℕ → ℝ := fun n => min (δ n / 2) ((1 / 2) ^ n)
  have hη : ∀ n, 0 < η n := fun n => lt_min (half_pos (hδ n)) (hε n)
  let e : ℕ → ℝ := fun n => Nat.casesOn n (η 0) fun k => min (η k) (η (k + 1))
  have he : ∀ n, 0 < e n := by
    intro n
    cases n with
    | zero => exact hη 0
    | succ k => exact lt_min (hη k) (hη (k + 1))
  have heη : ∀ n, e n ≤ η n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _
  have heη' : ∀ n, e (n + 1) ≤ η n := fun n => min_le_left _ _
  have hclosure := subset_closure_component φ hx hp
  choose y hyU hyd using fun n => Metric.mem_closure_iff.mp hclosure (e n) (he n)
  have hUeq : ∀ n, connectedComponentIn Fᶜ (y n) = U := fun n =>
      (connectedComponentIn_eq (hyU n)).symm
  have hyF : ∀ n, y n ∉ F := fun n => connectedComponentIn_subset _ _ (hyU n)
  have hdist : ∀ n, dist (y n) (y (n + 1)) < δ n := by
    intro n
    have h1 := hyd n
    have h2 := hyd (n + 1)
    have h3 := dist_triangle_right (y n) (y (n + 1)) p
    have h4 : η n ≤ δ n / 2 := min_le_left _ _
    rw [dist_comm p] at h1 h2
    linarith [heη n, heη' n]
  have hstep : ∀ n, ∃ q : Path (y n) (y (n + 1)), (∀ t, q t ∈ U) ∧ ∀ t, dist (q t) p ≤
      2 * (1 / 2) ^ n := by
    intro n
    obtain ⟨C, hC, hCF, h1, h2, h3⟩ := hconn n (y n) (y (n + 1)) (hyF n) (hyF (n + 1))
      (by rw [hUeq]; exact hyU (n + 1)) (hdist n)
    obtain ⟨q, hq⟩ := hC.joinedIn _ h1 _ h2
    refine ⟨q, fun t => ?_, fun t => ?_⟩
    · rw [← hUeq n]
      exact hC.isConnected.isPreconnected.subset_connectedComponentIn h1 hCF (hq t)
    · have h4 : dist (q t) (y n) < (1 / 2) ^ n := h3 (hq t)
      have h5 := hyd n
      have h6 : η n ≤ (1 / 2) ^ n := min_le_right _ _
      have h7 := dist_triangle (q t) (y n) p
      rw [dist_comm p] at h5
      linarith [heη n]
  choose q hqU hqd using hstep
  have hxy : y 0 ∈ U := hyU 0
  have hUopen : IsOpen U := isOpen_component hFc x
  have hUpath : IsPathConnected U :=
    hUopen.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hx)
  obtain ⟨q₀, hq₀⟩ := hUpath.joinedIn x (mem_connectedComponentIn hx) _ hxy
  obtain ⟨B, hB⟩ := (isCompact_range q₀.continuous).isBounded.subset_closedBall p
  let P : ℕ → unitInterval → ℂ := fun n => Nat.casesOn n q₀ fun k => q k
  let r : ℕ → ℝ := fun n => Nat.casesOn n B fun k => 2 * (1 / 2) ^ k
  have hr : Filter.Tendsto r Filter.atTop (𝓝 0) := by
    refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (2 : ℝ)
    rw [mul_zero] at h
    exact h
  have hPc : ∀ n, Continuous (P n) := by
    intro n
    cases n with
    | zero => exact q₀.continuous
    | succ k => exact (q k).continuous
  have hlink : ∀ n, P n 1 = P (n + 1) 0 := by
    intro n
    cases n with
    | zero => exact q₀.target.trans (q 0).source.symm
    | succ k => exact (q k).target.trans (q (k + 1)).source.symm
  have hclose : ∀ n t, dist (P n t) p ≤ r n := by
    intro n t
    cases n with
    | zero => exact mem_closedBall.mp (hB ⟨t, rfl⟩)
    | succ k => exact hqd k t
  obtain ⟨γ, hγc, hγ0, hγ1, hγU⟩ := exists_path_of_tendsto hPc hlink hr hclose
  refine ⟨γ, hγc, hγ0.trans q₀.source, hγ1, fun t ht => ?_⟩
  obtain ⟨n, s, hs⟩ := hγU t ht
  rw [hs]
  cases n with
  | zero => exact hq₀ s
  | succ k => exact hqU k s

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric Complex
/-- **Cross-cuts.** Two different points of an `O`-arc are joined by an arc whose other points lie
in a given component of the complement. -/
theorem exists_crossCut {F : Set ℂ} (φ : Circle ≃ₜ F) {x p q : ℂ} (hx : x ∉ F) (hp : p ∈ F)
    (hq : q ∈ F) (hpq : p ≠ q) :
    ∃ e : unitInterval → ℂ, Continuous e ∧ Function.Injective e ∧ e 0 = p ∧ e 1 = q ∧
      ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ connectedComponentIn Fᶜ x := by
  obtain ⟨γ₁, hc₁, h1₀, h1₁, h1U⟩ := exists_path_to_boundary φ hx hp
  obtain ⟨γ₂, hc₂, h2₀, h2₁, h2U⟩ := exists_path_to_boundary φ hx hq
  let P₁ : Path x p := ⟨⟨γ₁, hc₁⟩, h1₀, h1₁⟩
  let P₂ : Path x q := ⟨⟨γ₂, hc₂⟩, h2₀, h2₁⟩
  let P : Path p q := P₁.symm.trans P₂
  obtain ⟨e, hec, hei, he0, he1, her⟩ := exists_arc_of_path P.continuous
    (by rw [P.source, P.target]; exact hpq)
  rw [P.source] at he0
  rw [P.target] at he1
  refine ⟨e, hec, hei, he0, he1, fun t ht0 ht1 => ?_⟩
  have htmem : e t ∈ range P := her ⟨t, rfl⟩
  have hrange : range P = range P₁.symm ∪ range P₂ := Path.trans_range _ _
  have hne0 : e t ≠ p := fun h => ht0 (hei (h.trans he0.symm))
  have hne1 : e t ≠ q := fun h => ht1 (hei (h.trans he1.symm))
  rw [hrange] at htmem
  rcases htmem with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hs' : γ₁ (unitInterval.symm s) = e t := hs
    by_cases h : unitInterval.symm s = 1
    · rw [h, h1₁] at hs'
      exact absurd hs'.symm hne0
    · rw [← hs']
      exact h1U _ h
  · have hs' : γ₂ s = e t := hs
    by_cases h : s = 1
    · rw [h, h2₁] at hs'
      exact absurd hs'.symm hne1
    · rw [← hs']
      exact h2U _ h

end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/CrossCut.lean line 23
namespace OMA.PlanarSchoenfliesSource

open Set Topology Metric

/-- The bounded part of the complement of `F`. -/
def inner (F : Set ℂ) : Set ℂ := {z | z ∉ F ∧ Bornology.IsBounded (connectedComponentIn Fᶜ z)}

/-- The unbounded part of the complement of `F`. -/
def outer (F : Set ℂ) : Set ℂ := {z | z ∉ F ∧ ¬ Bornology.IsBounded (connectedComponentIn Fᶜ z)}

/-- The facts of the Jordan curve theorem in terms of `inner` and `outer`, gathered for use in this
file. `isJordanParts` proves them for every `O`-arc. -/
structure IsJordanParts (F : Set ℂ) : Prop where
  isOpen_inner : IsOpen (inner F)
  isOpen_outer : IsOpen (outer F)
  isConnected_inner : IsConnected (inner F)
  isConnected_outer : IsConnected (outer F)
  isBounded_inner : Bornology.IsBounded (inner F)
  not_isBounded_outer : ¬ Bornology.IsBounded (outer F)
  disjoint : Disjoint (inner F) (outer F)
  union_eq : inner F ∪ outer F = Fᶜ
  frontier_inner : frontier (inner F) = F
  frontier_outer : frontier (outer F) = F
  isCompact : IsCompact F

/-- The Jordan curve theorem in terms of `inner` and `outer`. -/
theorem isJordanParts {F : Set ℂ} (φ : Circle ≃ₜ F) : IsJordanParts F := by
  obtain ⟨A, B, ⟨hne, hcomp, hAf, hBf⟩, hAb, hBb⟩ := jordan_complex φ
  rw [← compl_eq_univ_sdiff] at hcomp
  have hFc := isCompact_of_oArc φ
  have hAmem : A ∈ componentsIn Fᶜ := by rw [hcomp]; simp
  have hBmem : B ∈ componentsIn Fᶜ := by rw [hcomp]; simp
  obtain ⟨a, ha, rfl⟩ := hAmem
  obtain ⟨b, hb, rfl⟩ := hBmem
  have hsplit : ∀ z, z ∉ F → connectedComponentIn Fᶜ z = connectedComponentIn Fᶜ a ∨
      connectedComponentIn Fᶜ z = connectedComponentIn Fᶜ b := by
    intro z hz
    have : connectedComponentIn Fᶜ z ∈ componentsIn Fᶜ := mem_image_of_mem _ hz
    rw [hcomp] at this
    exact this
  have hinner : inner F = connectedComponentIn Fᶜ a := by
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      rcases hsplit z hz with h | h
      · exact h ▸ mem_connectedComponentIn hz
      · exact absurd (h ▸ hzb) hBb
    · intro hz
      have hzF : z ∉ F := connectedComponentIn_subset _ _ hz
      exact ⟨hzF, by rw [← connectedComponentIn_eq hz]; exact hAb⟩
  have houter : outer F = connectedComponentIn Fᶜ b := by
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      rcases hsplit z hz with h | h
      · exact absurd (h ▸ hAb) hzb
      · exact h ▸ mem_connectedComponentIn hz
    · intro hz
      have hzF : z ∉ F := connectedComponentIn_subset _ _ hz
      exact ⟨hzF, by rw [← connectedComponentIn_eq hz]; exact hBb⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFc⟩
  · rw [hinner]; exact isOpen_component hFc.isClosed a
  · rw [houter]; exact isOpen_component hFc.isClosed b
  · rw [hinner]; exact isConnected_connectedComponentIn_iff.mpr ha
  · rw [houter]; exact isConnected_connectedComponentIn_iff.mpr hb
  · rw [hinner]; exact hAb
  · rw [houter]; exact hBb
  · exact Set.disjoint_left.mpr fun z h1 h2 => h2.2 h1.2
  · ext z
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hz
      by_cases hb' : Bornology.IsBounded (connectedComponentIn Fᶜ z)
      · exact Or.inl ⟨hz, hb'⟩
      · exact Or.inr ⟨hz, hb'⟩
  · rw [hinner]; exact hAf
  · rw [houter]; exact hBf

namespace IsJordanParts

variable {F : Set ℂ}

theorem inner_subset_compl (_h : IsJordanParts F) : inner F ⊆ Fᶜ := fun _ hz => hz.1

theorem outer_subset_compl (_h : IsJordanParts F) : outer F ⊆ Fᶜ := fun _ hz => hz.1

theorem closure_inner (h : IsJordanParts F) : closure (inner F) = inner F ∪ F := by
  rw [closure_eq_self_union_frontier, h.frontier_inner]

theorem closure_outer (h : IsJordanParts F) : closure (outer F) = outer F ∪ F := by
  rw [closure_eq_self_union_frontier, h.frontier_outer]

theorem isCompact_closure_inner (h : IsJordanParts F) : IsCompact (inner F ∪ F) :=
  h.closure_inner ▸ h.isBounded_inner.isCompact_closure

/-- A preconnected set that misses `F` and meets `outer F` lies in `outer F`. -/
theorem subset_outer (h : IsJordanParts F) {C : Set ℂ} (hC : IsPreconnected C) (hF : Disjoint C F)
    (hne : (C ∩ outer F).Nonempty) : C ⊆ outer F := by
  have hsub : C ⊆ inner F ∪ outer F := by
    rw [h.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hF hz hzF
  have := hC.subset_right_of_subset_union h.isOpen_inner h.isOpen_outer h.disjoint hsub hne
  exact this

/-- A preconnected set that misses `F` and meets `inner F` lies in `inner F`. -/
theorem subset_inner (h : IsJordanParts F) {C : Set ℂ} (hC : IsPreconnected C) (hF : Disjoint C F)
    (hne : (C ∩ inner F).Nonempty) : C ⊆ inner F := by
  have hsub : C ⊆ inner F ∪ outer F := by
    rw [h.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hF hz hzF
  exact hC.subset_left_of_subset_union h.isOpen_inner h.isOpen_outer h.disjoint hsub hne

/-- A point of `F'` that is no point of `F`, and a limit of `outer F`, lies in `outer F`. -/
theorem mem_outer_of_mem_closure (h : IsJordanParts F) {z : ℂ} (hz : z ∈ closure (outer F))
    (hzF : z ∉ F) : z ∈ outer F := by
  rw [h.closure_outer] at hz
  exact hz.resolve_right hzF

end IsJordanParts

/-- The data of a theta curve: three arcs with common ends `p, q`, the arc `c` inside `F`. -/
structure IsTheta (F F₁ F₂ A₁ A₂ c : Set ℂ) (p q : ℂ) : Prop where
  parts : IsJordanParts F
  parts₁ : IsJordanParts F₁
  parts₂ : IsJordanParts F₂
  eq : F = A₁ ∪ A₂
  eq₁ : F₁ = A₁ ∪ c
  eq₂ : F₂ = A₂ ∪ c
  meet : A₁ ∩ A₂ ⊆ {p, q}
  ends : p ∈ c ∧ q ∈ c
  inside : c \ {p, q} ⊆ inner F
  ends₁ : p ∈ F ∧ q ∈ F
  conn : IsPreconnected c
  ne₁ : (A₁ \ {p, q}).Nonempty
  ne₂ : (A₂ \ {p, q}).Nonempty

namespace IsTheta

variable {F F₁ F₂ A₁ A₂ c : Set ℂ} {p q : ℂ}

end IsTheta
end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric
namespace IsTheta
variable {F F₁ F₂ A₁ A₂ c : Set ℂ} {p q : ℂ}
/-- The theta curve with the two sides exchanged. -/
theorem symm (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : IsTheta F F₂ F₁ A₂ A₁ c p q where
  parts := h.parts
  parts₁ := h.parts₂
  parts₂ := h.parts₁
  eq := by rw [h.eq, union_comm]
  eq₁ := h.eq₂
  eq₂ := h.eq₁
  meet := by rw [inter_comm]; exact h.meet
  ends := h.ends
  inside := h.inside
  ends₁ := h.ends₁
  conn := h.conn
  ne₁ := h.ne₂
  ne₂ := h.ne₁

theorem c_disjoint_outer (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : Disjoint c (outer F) := by
  refine Set.disjoint_left.mpr fun z hz hzo => ?_
  by_cases hpq : z ∈ ({p, q} : Set ℂ)
  · rcases hpq with rfl | hpq
    · exact hzo.1 h.ends₁.1
    · rw [mem_singleton_iff.mp hpq] at hzo
      exact hzo.1 h.ends₁.2
  · exact Set.disjoint_left.mp h.parts.disjoint (h.inside ⟨hz, hpq⟩) hzo

theorem outer_subset₁ (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : outer F ⊆ outer F₁ := by
  have hdisj : Disjoint (outer F) F₁ := by
    rw [h.eq₁, Set.disjoint_union_right]
    refine ⟨Set.disjoint_left.mpr fun z hz hzA => hz.1 ?_, h.c_disjoint_outer.symm⟩
    rw [h.eq]
    exact Or.inl hzA
  have hsub : outer F ⊆ inner F₁ ∪ outer F₁ := by
    rw [h.parts₁.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hdisj hz hzF
  by_contra hcon
  have hin : outer F ⊆ inner F₁ := by
    refine h.parts.isConnected_outer.isPreconnected.subset_left_of_subset_union
      h.parts₁.isOpen_inner h.parts₁.isOpen_outer h.parts₁.disjoint hsub ?_
    obtain ⟨z, hz, hzn⟩ := not_subset.mp hcon
    exact ⟨z, hz, (hsub hz).resolve_right hzn⟩
  exact h.parts.not_isBounded_outer (h.parts₁.isBounded_inner.subset hin)

/-- The open arc on the other side lies outside `F₁`. -/
theorem open_arc_subset_outer (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : A₂ \ {p, q} ⊆ outer F₁ := by
  rintro z ⟨hzA, hz⟩
  have hzF : z ∈ F := by rw [h.eq]; exact Or.inr hzA
  have hcl : z ∈ closure (outer F) := h.parts.frontier_outer.symm ▸ hzF |> frontier_subset_closure
  refine h.parts₁.mem_outer_of_mem_closure (closure_mono h.outer_subset₁ hcl) ?_
  rw [h.eq₁]
  rintro (h1 | h1)
  · exact hz (h.meet ⟨h1, hzA⟩)
  · exact (Set.disjoint_left.mp h.parts.disjoint (h.inside ⟨h1, hz⟩)) (by
      exact absurd hzF ((h.inside ⟨h1, hz⟩).1))

theorem inner_disjoint_F (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : Disjoint (inner F₁) F := by
  refine Set.disjoint_left.mpr fun z hz hzF => ?_
  rw [h.eq] at hzF
  have hzF₁ : z ∉ F₁ := hz.1
  rcases hzF with hzA | hzA
  · exact hzF₁ (h.eq₁ ▸ Or.inl hzA)
  · by_cases hpq : z ∈ ({p, q} : Set ℂ)
    · rcases hpq with rfl | hpq
      · exact hzF₁ (h.eq₁ ▸ Or.inr h.ends.1)
      · rw [mem_singleton_iff.mp hpq] at hzF₁
        exact hzF₁ (h.eq₁ ▸ Or.inr h.ends.2)
    · exact Set.disjoint_left.mp h.parts₁.disjoint hz (h.open_arc_subset_outer ⟨hzA, hpq⟩)

/-- Each part lies in `inner F`. -/
theorem inner_subset₁ (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : inner F₁ ⊆ inner F := by
  intro z hz
  have hzF : z ∉ F := fun hzF => Set.disjoint_left.mp h.inner_disjoint_F hz hzF
  have hzU : z ∈ inner F ∪ outer F := by rw [h.parts.union_eq]; exact hzF
  refine hzU.resolve_right fun hzo => ?_
  exact Set.disjoint_left.mp h.parts₁.disjoint hz (h.outer_subset₁ hzo)

/-- The two parts are disjoint. -/
theorem disjoint_inner (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : Disjoint (inner F₁) (inner F₂) := by
  have hsub : inner F₁ ⊆ outer F₂ := by
    obtain ⟨a, ha⟩ := h.ne₁
    have haA : a ∈ A₁ := ha.1
    have hao : a ∈ outer F₂ := h.symm.open_arc_subset_outer ha
    have hfr : a ∈ frontier (inner F₁) := by
      rw [h.parts₁.frontier_inner, h.eq₁]
      exact Or.inl haA
    have hcl : a ∈ closure (inner F₁) := frontier_subset_closure hfr
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp hcl _ h.parts₂.isOpen_outer hao
    refine h.parts₂.subset_outer h.parts₁.isConnected_inner.isPreconnected ?_ ⟨z, hz2, hz1⟩
    refine Set.disjoint_left.mpr fun w hw hwF => ?_
    rw [h.eq₂] at hwF
    rcases hwF with hwA | hwc
    · exact Set.disjoint_left.mp h.inner_disjoint_F hw (h.eq ▸ Or.inr hwA)
    · exact hw.1 (h.eq₁ ▸ Or.inr hwc)
  exact Set.disjoint_left.mpr fun z h1 h2 =>
    Set.disjoint_left.mp h.parts₂.disjoint h2 (hsub h1)

theorem inter_eq (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : F₁ ∩ F₂ = c := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    rw [h.eq₁] at h1
    rw [h.eq₂] at h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rcases h.meet ⟨h1, h2⟩ with rfl | h3
        · exact h.ends.1
        · rw [mem_singleton_iff.mp h3]
          exact h.ends.2
      · exact h2
    · exact h1
  · intro hz
    exact ⟨h.eq₁ ▸ Or.inr hz, h.eq₂ ▸ Or.inr hz⟩

/-- **Theta curve lemma.** `inner F` minus the cross-cut is the union of the two parts. -/
theorem inner_sdiff (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : inner F \ c = inner F₁ ∪ inner F₂ := by
  ext z
  constructor
  · rintro ⟨hz, hzc⟩
    have hzF : z ∉ F := hz.1
    have hz1 : z ∉ F₁ := by
      rw [h.eq₁]
      rintro (h1 | h1)
      · exact hzF (h.eq ▸ Or.inl h1)
      · exact hzc h1
    have hz2 : z ∉ F₂ := by
      rw [h.eq₂]
      rintro (h1 | h1)
      · exact hzF (h.eq ▸ Or.inr h1)
      · exact hzc h1
    by_contra hcon
    rw [mem_union, not_or] at hcon
    have hzo1 : z ∈ outer F₁ :=
      (show z ∈ inner F₁ ∪ outer F₁ by rw [h.parts₁.union_eq]; exact hz1).resolve_left hcon.1
    have hzo2 : z ∈ outer F₂ :=
      (show z ∈ inner F₂ ∪ outer F₂ by rw [h.parts₂.union_eq]; exact hz2).resolve_left hcon.2
    obtain ⟨w, hw⟩ := h.parts.isConnected_outer.nonempty
    have hw1 := h.outer_subset₁ hw
    have hw2 := h.symm.outer_subset₁ hw
    have hcomp : ∀ {G : Set ℂ}, IsJordanParts G → z ∈ outer G → w ∈ outer G →
        w ∈ connectedComponentIn Gᶜ z := fun hG hz' hw' =>
      hG.isConnected_outer.isPreconnected.subset_connectedComponentIn hz' hG.outer_subset_compl hw'
    have hK : IsPreconnected (F₁ ∩ F₂) := by rw [h.inter_eq]; exact h.conn
    have hunion : F ⊆ F₁ ∪ F₂ := by
      rw [h.eq, h.eq₁, h.eq₂]
      exact union_subset_union subset_union_left subset_union_left
    have hmain := janiszewski h.parts₁.isCompact h.parts₂.isCompact hK
      (fun hh => hh.elim hz1 hz2) (fun hh => hh.elim hw1.1 hw2.1)
      (hcomp h.parts₁ hzo1 hw1) (hcomp h.parts₂ hzo2 hw2)
    have hC : IsPreconnected (connectedComponentIn (F₁ ∪ F₂)ᶜ z) :=
      isPreconnected_connectedComponentIn
    have hdisj : Disjoint (connectedComponentIn (F₁ ∪ F₂)ᶜ z) F :=
      Set.disjoint_left.mpr fun y hy hyF => connectedComponentIn_subset _ _ hy (hunion hyF)
    have hout := h.parts.subset_outer hC hdisj ⟨w, hmain, hw⟩
    exact Set.disjoint_left.mp h.parts.disjoint hz
      (hout (mem_connectedComponentIn fun hh => hh.elim hz1 hz2))
  · rintro (hz | hz)
    · exact ⟨h.inner_subset₁ hz, fun hc => hz.1 (h.eq₁ ▸ Or.inr hc)⟩
    · exact ⟨h.symm.inner_subset₁ hz, fun hc => hz.1 (h.eq₂ ▸ Or.inr hc)⟩

end IsTheta


/-- `e` is an injective path. -/
def IsArcMap {X : Type*} [TopologicalSpace X] (e : unitInterval → X) : Prop :=
  Continuous e ∧ Function.Injective e

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric
/-- The range of an injective path `a` and the range of an injective path `b` with the same ends,
meeting only in the ends, form an `O`-arc. The upper half of the circle goes to `a` and the lower
half to `b`, with the parameter read off the real part. -/
theorem oArc_of_two_arcs {X : Type*} [TopologicalSpace X] [T2Space X] {a b : unitInterval → X}
    (ha : IsArcMap a) (hb : IsArcMap b) (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h01 : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    Nonempty (Circle ≃ₜ (range a ∪ range b : Set X)) := by
  classical
  have hbd : ∀ w : Circle, |(w : ℂ).re| ≤ 1 := fun w => by
    have := Complex.abs_re_le_norm (w : ℂ)
    rwa [Circle.norm_coe] at this
  let τ : Circle → unitInterval := fun w => ⟨(1 - (w : ℂ).re) / 2, by
    have := abs_le.mp (hbd w)
    constructor <;> linarith [this.1, this.2]⟩
  have hτ : Continuous τ := by
    refine Continuous.subtype_mk ?_ _
    have : Continuous fun w : Circle => (w : ℂ) := continuous_subtype_val
    exact ((continuous_const.sub (Complex.continuous_re.comp this)).div_const 2)
  let g : Circle → X := fun w => if 0 ≤ (w : ℂ).im then a (τ w) else b (τ w)
  have him : Continuous fun w : Circle => (w : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have hsq : ∀ w : Circle, (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := fun w => by
    have h := Complex.sq_norm (w : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    linarith
  have hτ0 : ∀ w : Circle, (w : ℂ).im = 0 → τ w = 0 ∨ τ w = 1 := by
    intro w hw
    have h := hsq w
    rw [hw] at h
    have hfac : ((w : ℂ).re - 1) * ((w : ℂ).re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h1
    · left
      refine Subtype.ext ?_
      change (1 - (w : ℂ).re) / 2 = 0
      rw [sub_eq_zero.mp h1]
      norm_num
    · right
      refine Subtype.ext ?_
      change (1 - (w : ℂ).re) / 2 = 1
      rw [eq_neg_of_add_eq_zero_left h1]
      norm_num
  have hg : Continuous g := by
    refine Continuous.if_le (ha.1.comp hτ) (hb.1.comp hτ) continuous_const him ?_
    intro w hw
    rcases hτ0 w hw.symm with h | h
    · simp only [h, h0]
    · simp only [h, h1]
  have hre : ∀ {w w' : Circle}, τ w = τ w' → (w : ℂ).re = (w' : ℂ).re := fun {w w'} h => by
    have : (1 - (w : ℂ).re) / 2 = (1 - (w' : ℂ).re) / 2 := congrArg Subtype.val h
    linarith
  have hsame : ∀ {w w' : Circle}, τ w = τ w' → 0 ≤ (w : ℂ).im → 0 ≤ (w' : ℂ).im → w = w' := by
    intro w w' h h1 h2
    have h3 := hre h
    have h4 := hsq w
    have h5 := hsq w'
    rw [h3] at h4
    have h6 : (w : ℂ).im = (w' : ℂ).im := by nlinarith [mul_self_nonneg ((w : ℂ).im - (w' : ℂ).im)]
    exact Circle.ext (Complex.ext h3 h6)
  have hsameneg : ∀ {w w' : Circle}, τ w = τ w' → (w : ℂ).im < 0 → (w' : ℂ).im < 0 → w = w' := by
    intro w w' h h1 h2
    have h3 := hre h
    have h4 := hsq w
    have h5 := hsq w'
    rw [h3] at h4
    have h6 : (w : ℂ).im = (w' : ℂ).im := by nlinarith [mul_self_nonneg ((w : ℂ).im - (w' : ℂ).im)]
    exact Circle.ext (Complex.ext h3 h6)
  -- The two points with parameter `0` and `1` lie on the real axis.
  have him0 : ∀ {w : Circle}, τ w = 0 ∨ τ w = 1 → (w : ℂ).im = 0 := by
    intro w h
    have h4 := hsq w
    have hre1 : (w : ℂ).re = 1 ∨ (w : ℂ).re = -1 := by
      rcases h with h | h
      · left
        have : (1 - (w : ℂ).re) / 2 = 0 := congrArg Subtype.val h
        linarith
      · right
        have : (1 - (w : ℂ).re) / 2 = 1 := congrArg Subtype.val h
        linarith
    rcases hre1 with h1 | h1 <;> rw [h1] at h4 <;> nlinarith [mul_self_nonneg (w : ℂ).im]
  have hmixed : ∀ {w w' : Circle}, 0 ≤ (w : ℂ).im → (w' : ℂ).im < 0 → a (τ w) = b (τ w') → False :=
      by
    intro w w' h1 h2 h
    rcases h01 _ _ h with ⟨_, h3⟩ | ⟨_, h3⟩
    · exact absurd (him0 (Or.inl h3)) h2.ne
    · exact absurd (him0 (Or.inr h3)) h2.ne
  have hgi : Function.Injective g := by
    intro w w' h
    simp only [g] at h
    by_cases h1 : 0 ≤ (w : ℂ).im <;> by_cases h2 : 0 ≤ (w' : ℂ).im
    · simp only [h1, h2, ite_true] at h
      exact hsame (ha.2 h) h1 h2
    · simp only [h1, h2, ite_true, ite_false] at h
      exact (hmixed h1 (not_le.mp h2) h).elim
    · simp only [h1, h2, ite_true, ite_false] at h
      exact (hmixed h2 (not_le.mp h1) h.symm).elim
    · simp only [h1, h2, ite_false] at h
      exact hsameneg (hb.2 h) (not_le.mp h1) (not_le.mp h2)
  have hrange : range g = range a ∪ range b := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      by_cases h1 : 0 ≤ (w : ℂ).im
      · left
        simp only [g, h1, ite_true]
        exact ⟨_, rfl⟩
      · right
        simp only [g, h1, ite_false]
        exact ⟨_, rfl⟩
    · have hpt : ∀ t : unitInterval, ∃ w : Circle, τ w = t ∧ 0 ≤ (w : ℂ).im ∧
          ∃ w' : Circle, τ w' = t ∧ (w' : ℂ).im ≤ 0 := by
        intro t
        have ht0 := t.2.1
        have ht1 := t.2.2
        set x : ℝ := 1 - 2 * t with hx
        have hx2 : 0 ≤ 1 - x * x := by rw [hx]; nlinarith
        set y := Real.sqrt (1 - x * x) with hy
        have hy2 : y * y = 1 - x * x := Real.mul_self_sqrt hx2
        have hnorm : ∀ s : ℝ, s * s = y * y → ‖(⟨x, s⟩ : ℂ)‖ = 1 := by
          intro s hs
          have h := Complex.sq_norm (⟨x, s⟩ : ℂ)
          rw [Complex.normSq_mk, hs, hy2] at h
          have h3 : ‖(⟨x, s⟩ : ℂ)‖ ^ 2 = 1 ^ 2 := by rw [h]; ring
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h3
        have hτt : ∀ (s : ℝ) (hs : ‖(⟨x, s⟩ : ℂ)‖ = 1),
            τ ⟨⟨x, s⟩, mem_sphere_zero_iff_norm.mpr hs⟩ = t := by
          intro s hs
          refine Subtype.ext ?_
          change (1 - x) / 2 = t
          rw [hx]
          ring
        refine ⟨⟨⟨x, y⟩, mem_sphere_zero_iff_norm.mpr (hnorm y rfl)⟩, hτt y (hnorm y rfl),
          Real.sqrt_nonneg _, ⟨⟨x, -y⟩, mem_sphere_zero_iff_norm.mpr (hnorm (-y) (by ring))⟩,
          hτt (-y) (hnorm (-y) (by ring)), ?_⟩
        change -y ≤ 0
        linarith [Real.sqrt_nonneg (1 - x * x)]
      rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · obtain ⟨w, hw, h1, -⟩ := hpt t
        exact ⟨w, by simp only [g, h1, ite_true, hw]⟩
      · obtain ⟨-, -, -, w, hw, hle⟩ := hpt t
        rcases eq_or_lt_of_le hle with h2 | h2
        · refine ⟨w, ?_⟩
          simp only [g, h2, le_refl, ite_true, hw]
          rcases hτ0 w h2 with h3 | h3
          · rw [← hw, h3, h0]
          · rw [← hw, h3, h1]
        · exact ⟨w, by simp only [g, not_le.mpr h2, ite_false, hw]⟩
  have hemb := (hg.isClosedEmbedding hgi).isEmbedding
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
end

end A3ControlledPlanarChild

namespace A3ControlledPlanarChild
section
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric
/-- Two different points of an `O`-arc cut it into two arcs that meet only in the ends. -/
theorem exists_two_arcs {F : Set ℂ} (φ : Circle ≃ₜ F) {p q : ℂ} (hp : p ∈ F) (hq : q ∈ F)
    (hpq : p ≠ q) : ∃ a b : unitInterval → ℂ, IsArcMap a ∧ IsArcMap b ∧ a 0 = p ∧ a 1 = q ∧ b 0 = p ∧ b 1 = q ∧
      range a ∪ range b = F ∧ (∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) := by
  have hpi := Real.pi_pos
  let t : Circle := φ.symm ⟨p, hp⟩
  let P : ℝ → ℂ := fun r => arcPoint φ t r
  have hPc : Continuous P := (continuous_arcPoint φ).comp (continuous_const.prodMk continuous_id)
  have hP0 : P 0 = p := by simp [P, arcPoint, t]
  have hP2 : P (2 * Real.pi) = p := by simp [P, arcPoint, t, Circle.exp_two_pi]
  have hexp : ∀ z (hz : z ∈ F), ∃ r, 0 ≤ r ∧ r ≤ 2 * Real.pi ∧ P r = z := by
    intro z hz
    obtain ⟨r, h1, h2, h3⟩ := exists_angle_near t (φ.symm ⟨z, hz⟩) 0 le_rfl hpi.le
    refine ⟨r, by simpa using h1, by simpa using h2, ?_⟩
    simp [P, arcPoint, ← h3]
  have hPinj : ∀ r r', 0 ≤ r → r ≤ 2 * Real.pi → 0 ≤ r' → r' ≤ 2 * Real.pi → P r = P r' →
      r = r' ∨ (r = 0 ∧ r' = 2 * Real.pi) ∨ (r = 2 * Real.pi ∧ r' = 0) := by
    intro r r' h1 h2 h3 h4 h
    have h5 : t * Circle.exp r = t * Circle.exp r' := φ.injective (Subtype.ext h)
    have h6 := mul_left_cancel h5
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h6
    have hle : (m : ℝ) * (2 * Real.pi) = r - r' := by linarith
    have hm1 : (m : ℝ) ≤ 1 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have hm2 : (-1 : ℝ) ≤ m := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have hm3 : m ≤ 1 := by exact_mod_cast hm1
    have hm4 : -1 ≤ m := by exact_mod_cast hm2
    have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · right; left
      push_cast at hle
      constructor <;> nlinarith
    · left
      push_cast at hle
      linarith
    · right; right
      push_cast at hle
      constructor <;> nlinarith
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := hexp q hq
  have hθpos : 0 < θ := lt_of_le_of_ne hθ0 fun h => hpq (by rw [← hP0, h, hθ])
  have hθlt : θ < 2 * Real.pi := lt_of_le_of_ne hθ1 fun h => hpq (by rw [← hP2, ← h, hθ])
  have hgap : 0 < 2 * Real.pi - θ := by linarith
  let a : unitInterval → ℂ := fun s => P (θ * s)
  let b : unitInterval → ℂ := fun s => P (2 * Real.pi - (2 * Real.pi - θ) * s)
  have hs0 : ∀ s : unitInterval, 0 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 := fun s => ⟨s.2.1, s.2.2⟩
  have hab : ∀ s : unitInterval, 0 ≤ θ * s ∧ θ * s ≤ θ := fun s =>
    ⟨mul_nonneg hθ0 (hs0 s).1, by nlinarith [(hs0 s).2]⟩
  have hbb : ∀ s : unitInterval, θ ≤ 2 * Real.pi - (2 * Real.pi - θ) * s ∧
      2 * Real.pi - (2 * Real.pi - θ) * s ≤ 2 * Real.pi := fun s => by
    constructor <;> nlinarith [(hs0 s).1, (hs0 s).2]
  have hac : IsArcMap a := by
    refine ⟨hPc.comp (continuous_const.mul continuous_subtype_val), fun s s' h => ?_⟩
    rcases hPinj _ _ (hab s).1 (by linarith [(hab s).2])
        (hab s').1 (by linarith [(hab s').2]) h with
      h1 | ⟨-, h1⟩ | ⟨h1, -⟩
    · exact Subtype.ext (mul_left_cancel₀ hθpos.ne' h1)
    · linarith [(hab s').2]
    · linarith [(hab s).2]
  have hbc : IsArcMap b := by
    refine ⟨hPc.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val)),
      fun s s' h => ?_⟩
    rcases hPinj _ _ (by linarith [(hbb s).1]) (hbb s).2 (by linarith [(hbb s').1])
        (hbb s').2 h with
      h1 | ⟨h1, -⟩ | ⟨-, h1⟩
    · refine Subtype.ext (mul_left_cancel₀ hgap.ne' ?_)
      linarith
    · linarith [(hbb s).1]
    · linarith [(hbb s').1]
  refine ⟨a, b, hac, hbc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [a, Icc.coe_zero, mul_zero, hP0]
  · simp only [a, Icc.coe_one, mul_one, hθ]
  · simp only [b, Icc.coe_zero, mul_zero, sub_zero, hP2]
  · simp only [b, Icc.coe_one, mul_one, sub_sub_cancel, hθ]
  · ext z
    constructor
    · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> exact (φ _).2
    · intro hz
      obtain ⟨r, h1, h2, rfl⟩ := hexp z hz
      by_cases hr : r ≤ θ
      · left
        refine ⟨⟨r / θ, div_nonneg h1 hθ0, (div_le_one hθpos).mpr hr⟩, ?_⟩
        simp only [a]
        rw [mul_div_cancel₀ _ hθpos.ne']
      · right
        rw [not_le] at hr
        refine ⟨⟨(2 * Real.pi - r) / (2 * Real.pi - θ), div_nonneg (by linarith) hgap.le,
          (div_le_one hgap).mpr (by linarith)⟩, ?_⟩
        simp only [b]
        rw [mul_div_cancel₀ _ hgap.ne']
        congr 1
        ring
  · intro s s' h
    rcases hPinj _ _ (hab s).1 (by linarith [(hab s).2]) (by linarith [(hbb s').1])
        (hbb s').2 h with
      h1 | ⟨h1, h2⟩ | ⟨h1, -⟩
    · right
      have h2 := (hab s).2
      have h3 := (hbb s').1
      have h4 : θ * s = θ := by linarith
      have h5 : (2 * Real.pi - θ) * s' = 2 * Real.pi - θ := by linarith
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · exact mul_left_cancel₀ hθpos.ne' (h4.trans (mul_one θ).symm)
      · exact mul_left_cancel₀ hgap.ne' (h5.trans (mul_one _).symm)
    · left
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · exact mul_left_cancel₀ hθpos.ne' (h1.trans (mul_zero θ).symm)
      · refine mul_left_cancel₀ hgap.ne' ?_
        change (2 * Real.pi - θ) * (s' : ℝ) = (2 * Real.pi - θ) * 0
        linarith
    · linarith [(hab s).2]

end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/CutTree.lean line 21
namespace OMA.PlanarSchoenfliesSource

open Set Topology Metric


/-- The closed domain of `F`. -/
def closedInner (F : Set ℂ) : Set ℂ := inner F ∪ F

/-- `e` is a cross-cut of `F` with ends the ends of the two arcs `a` and `b` of `F`. -/
structure IsCut (F : Set ℂ) (a b e : unitInterval → ℂ) : Prop where
  arc_a : IsArcMap a
  arc_b : IsArcMap b
  arc_e : IsArcMap e
  a_zero : a 0 = e 0
  a_one : a 1 = e 1
  b_zero : b 0 = e 0
  b_one : b 1 = e 1
  ne : e 0 ≠ e 1
  union : range a ∪ range b = F
  meet : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)
  inside : ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ inner F

/-- The `O`-arc formed by the arc `a` and the cross-cut `e`. -/
def side (a e : unitInterval → ℂ) : Set ℂ := range a ∪ range e

namespace IsCut

variable {F : Set ℂ} {a b e : unitInterval → ℂ}

/-- The cut with its two sides exchanged. -/
theorem symm (h : IsCut F a b e) : IsCut F b a e where
  arc_a := h.arc_b
  arc_b := h.arc_a
  arc_e := h.arc_e
  a_zero := h.b_zero
  a_one := h.b_one
  b_zero := h.a_zero
  b_one := h.a_one
  ne := h.ne
  union := by rw [union_comm]; exact h.union
  meet := fun s t hst => (h.meet t s hst.symm).imp And.symm And.symm
  inside := h.inside

theorem e_notMem (h : IsCut F a b e) {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) : e t ∉ F :=
  (h.inside t h0 h1).1

theorem a_mem (h : IsCut F a b e) (s : unitInterval) : a s ∈ F := h.union ▸ Or.inl ⟨s, rfl⟩

theorem b_mem (h : IsCut F a b e) (s : unitInterval) : b s ∈ F := h.union ▸ Or.inr ⟨s, rfl⟩

/-- The arc `a` meets the cross-cut only in their ends. -/
theorem a_eq_e (h : IsCut F a b e) (s t : unitInterval) (hst : a s = e t) :
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  by_cases h0 : t = 0
  · left
    refine ⟨h.arc_a.2 ?_, h0⟩
    rw [hst, h0, h.a_zero]
  · by_cases h1 : t = 1
    · right
      refine ⟨h.arc_a.2 ?_, h1⟩
      rw [hst, h1, h.a_one]
    · exact absurd (hst ▸ h.a_mem s) (h.e_notMem h0 h1)

end IsCut
end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric
namespace IsCut
variable {F : Set ℂ} {a b e : unitInterval → ℂ}
/-- The side of a cut is an `O`-arc. -/
theorem oArc_side (h : IsCut F a b e) : Nonempty (Circle ≃ₜ side a e) :=
  oArc_of_two_arcs h.arc_a h.arc_e h.a_zero h.a_one h.a_eq_e

/-- A cut is a theta curve. -/
theorem isTheta (h : IsCut F a b e) (hF : IsJordanParts F) :
    IsTheta F (side a e) (side b e) (range a) (range b) (range e) (e 0) (e 1) := by
  obtain ⟨φ₁⟩ := h.oArc_side
  obtain ⟨φ₂⟩ := h.symm.oArc_side
  have hmid : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 0 ∧
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 1 := by
    constructor <;> intro hh <;> have := congrArg Subtype.val hh <;> norm_num at this
  have hcase : ∀ {c : unitInterval → ℂ}, IsArcMap c → c 0 = e 0 → c 1 = e 1 →
      (range c \ {e 0, e 1}).Nonempty := by
    intro c hc h0 h1
    refine ⟨c ⟨1 / 2, by norm_num, by norm_num⟩, ⟨_, rfl⟩, ?_⟩
    rintro (hh | hh)
    · exact hmid.1 (hc.2 (hh.trans h0.symm))
    · exact hmid.2 (hc.2 (mem_singleton_iff.mp hh |>.trans h1.symm))
  refine ⟨hF, isJordanParts φ₁, isJordanParts φ₂, h.union.symm, rfl, rfl, ?_, ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩,
      ?_,
    ⟨h.a_zero ▸ h.a_mem 0, h.a_one ▸ h.a_mem 1⟩, ?_, hcase h.arc_a h.a_zero h.a_one,
    hcase h.arc_b h.b_zero h.b_one⟩
  · rintro _ ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    rcases h.meet s t ht.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl h.a_zero
    · exact Or.inr h.a_one
  · rintro _ ⟨⟨t, rfl⟩, hn⟩
    refine h.inside t (fun h0 => hn (Or.inl (by rw [h0]))) fun h1 => hn (Or.inr (by rw [h1]; rfl))
  · exact isPreconnected_range h.arc_e.1

end IsCut

/-- A cross-cut of `F` gives a cut. -/
theorem exists_isCut {F : Set ℂ} (φ : Circle ≃ₜ F) {e : unitInterval → ℂ} (he : IsArcMap e) (hne : e 0 ≠ e 1)
    (h0 : e 0 ∈ F) (h1 : e 1 ∈ F) (hin : ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ inner F) :
    ∃ a b, IsCut F a b e := by
  obtain ⟨a, b, ha, hb, ha0, ha1, hb0, hb1, hu, hm⟩ := exists_two_arcs φ h0 h1 hne
  exact ⟨a, b, ha, hb, he, ha0, ha1, hb0, hb1, hne, hu, hm, hin⟩

/-- A finite binary tree of cuts from `F`, with leaves satisfying `P`. -/
inductive CutTree (P : Set ℂ → Prop) : Set ℂ → Prop
  | leaf {F : Set ℂ} : P (inner F) → CutTree P F
  | node {F : Set ℂ} {a b e : unitInterval → ℂ} : IsCut F a b e → CutTree P (side a e) →
      CutTree P (side b e) → CutTree P F

/-- The inner domains of a tree lie in the inner domain of the root. -/
theorem IsCut.inner_side_subset {F : Set ℂ} {a b e : unitInterval → ℂ} (h : IsCut F a b e)
    (hF : IsJordanParts F) : inner (side a e) ⊆ inner F ∧ inner (side b e) ⊆ inner F :=
  ⟨(h.isTheta hF).inner_subset₁, (h.isTheta hF).symm.inner_subset₁⟩

/-- An antitone property of the root can be added to the leaves of a tree. -/
theorem CutTree.strengthen {P Q : Set ℂ → Prop} (hQ : ∀ {U V}, U ⊆ V → Q V → Q U) {F : Set ℂ}
    (ht : CutTree P F) (hF : Nonempty (Circle ≃ₜ F)) (hq : Q (inner F)) :
    CutTree (fun U => Q U ∧ P U) F := by
  induction ht with
  | leaf h => exact .leaf ⟨hq, h⟩
  | @node F a b e hc _ _ ih₁ ih₂ =>
    obtain ⟨φ⟩ := hF
    have hsub := hc.inner_side_subset (isJordanParts φ)
    exact .node hc (ih₁ hc.oArc_side (hQ hsub.1 hq)) (ih₂ hc.symm.oArc_side (hQ hsub.2 hq))

/-- Trees compose: from each leaf of a tree for `Q` grow a tree for `P`, and keep `Q` if it is
antitone. -/
theorem CutTree.bind {P Q : Set ℂ → Prop} (hQ : ∀ {U V}, U ⊆ V → Q V → Q U) {F : Set ℂ}
    (ht : CutTree Q F) (hF : Nonempty (Circle ≃ₜ F))
    (hnext : ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → CutTree P G) :
    CutTree (fun U => Q U ∧ P U) F := by
  induction ht with
  | leaf h => exact (hnext _ hF).strengthen hQ hF h
  | @node F a b e hc _ _ ih₁ ih₂ =>
    exact .node hc (ih₁ hc.oArc_side) (ih₂ hc.symm.oArc_side)

/-- The leaves of a tree may be weakened. -/
theorem CutTree.map {P Q : Set ℂ → Prop} {F : Set ℂ} (ht : CutTree P F)
    (hF : Nonempty (Circle ≃ₜ F))
    (h : ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → P (inner G) → Q (inner G)) : CutTree Q F := by
  induction ht with
  | leaf hp => exact .leaf (h _ hF hp)
  | @node F a b e hc _ _ ih₁ ih₂ =>
    exact .node hc (ih₁ hc.oArc_side) (ih₂ hc.symm.oArc_side)

end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/MeshLine.lean line 31
namespace OMA.PlanarSchoenfliesSource

open Set Topology Metric Complex


/-- Near points of an `O`-arc are joined by a small connected subset of the arc. -/
theorem exists_small_arc {F : Set ℂ} (φ : Circle ≃ₜ F) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ F, ∀ v ∈ F, dist u v < δ →
      ∃ A ⊆ F, IsPreconnected A ∧ u ∈ A ∧ v ∈ A ∧ A ⊆ ball u ρ := by
  obtain ⟨η, δ, hη, hηπ, hδ, hnear, hfar⟩ := exists_arc_constants φ hρ
  refine ⟨δ, hδ, fun u hu v hv huv => ?_⟩
  let t : Circle := φ.symm ⟨u, hu⟩
  have hut : arcPoint φ t 0 = u := by simp [arcPoint, t]
  obtain ⟨θ, h1, h2, h3⟩ := exists_angle_near t (φ.symm ⟨v, hv⟩) η hη.le hηπ.le
  have hvθ : arcPoint φ t θ = v := by simp [arcPoint, ← h3]
  have hθ : θ ≤ η := by
    by_contra hc
    have := hfar t θ ⟨(not_le.mp hc).le, h2⟩
    rw [hvθ, hut, dist_comm] at this
    linarith
  have hthetac : Continuous fun θ : ℝ => arcPoint φ t θ :=
    (continuous_arcPoint φ).comp (continuous_const.prodMk continuous_id)
  refine ⟨(fun θ : ℝ => arcPoint φ t θ) '' Icc (-η) η, ?_,
      isPreconnected_Icc.image _ hthetac.continuousOn,
    ⟨0, ⟨by linarith, hη.le⟩, hut⟩, ⟨θ, ⟨h1, hθ⟩, hvθ⟩, ?_⟩
  · rintro _ ⟨r, -, rfl⟩
    exact (φ _).2
  · rintro _ ⟨r, hr, rfl⟩
    rw [mem_ball, ← hut]
    exact hnear t r (abs_le.mpr hr)

/-- A point of a bounded open set of reals lies in an interval of the set with ends outside it. -/
theorem exists_interval_of_mem {V : Set ℝ} (hV : IsOpen V) (hb : Bornology.IsBounded V) {r : ℝ}
    (hr : r ∈ V) : ∃ a b, r ∈ Ioo a b ∧ Ioo a b ⊆ V ∧ a ∉ V ∧ b ∉ V := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hout : ∀ x, R < |x| → x ∉ V := fun x hx hxV => by
    have := hR hxV
    rw [mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  have hA : IsClosed (Vᶜ ∩ Iic r) := hV.isClosed_compl.inter isClosed_Iic
  have hB : IsClosed (Vᶜ ∩ Ici r) := hV.isClosed_compl.inter isClosed_Ici
  have hRabs : |r| ≤ R := by
    have := hR hr
    rwa [mem_closedBall, Real.dist_eq, sub_zero] at this
  have hRnn : 0 ≤ R := (abs_nonneg r).trans hRabs
  have hneA : (Vᶜ ∩ Iic r).Nonempty := by
    refine ⟨-R - 1, hout _ ?_, ?_⟩
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · have := (abs_le.mp hRabs).1
      change -R - 1 ≤ r
      linarith
  have hneB : (Vᶜ ∩ Ici r).Nonempty := by
    refine ⟨R + 1, hout _ ?_, ?_⟩
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · have := (abs_le.mp hRabs).2
      change r ≤ R + 1
      linarith
  have hbddA : BddAbove (Vᶜ ∩ Iic r) := ⟨r, fun _ h => h.2⟩
  have hbddB : BddBelow (Vᶜ ∩ Ici r) := ⟨r, fun _ h => h.2⟩
  have ha := hA.csSup_mem hneA hbddA
  have hb' := hB.csInf_mem hneB hbddB
  set a := sSup (Vᶜ ∩ Iic r)
  set b := sInf (Vᶜ ∩ Ici r)
  have har : a < r := lt_of_le_of_ne ha.2 fun h => ha.1 (h ▸ hr)
  have hrb : r < b := lt_of_le_of_ne hb'.2 fun h => hb'.1 (h.symm ▸ hr)
  refine ⟨a, b, ⟨har, hrb⟩, fun x hx => ?_, ha.1, hb'.1⟩
  by_contra hn
  rcases le_total x r with h | h
  · exact absurd (le_csSup hbddA ⟨hn, h⟩) (not_le.mpr hx.1)
  · exact absurd (csInf_le hbddB ⟨hn, h⟩) (not_le.mpr hx.2)

/-- Two such intervals through a point are equal. -/
theorem interval_unique {V : Set ℝ} {a b c d : ℝ} (h1 : Ioo a b ⊆ V) (h2 : Ioo c d ⊆ V) (ha : a ∉ V)
    (hb : b ∉ V) (hc : c ∉ V) (hd : d ∉ V) {r : ℝ} (hr : r ∈ Ioo a b) (hr' : r ∈ Ioo c d) :
    a = c ∧ b = d := by
  have hac : a = c := by
    rcases lt_trichotomy a c with h | h | h
    · exact absurd (h1 ⟨h, hr'.1.trans hr.2⟩) hc
    · exact h
    · exact absurd (h2 ⟨h, hr.1.trans hr'.2⟩) ha
  have hbd : b = d := by
    rcases lt_trichotomy b d with h | h | h
    · exact absurd (h2 ⟨hr'.1.trans hr.2, h⟩) hb
    · exact h
    · exact absurd (h1 ⟨hr.1.trans hr'.2, h⟩) hd
  exact ⟨hac, hbd⟩

theorem exp_sub_eq_one {w u v : ℂ} (h1 : w = exp u) (h2 : w = exp v) : exp (u - v) = 1 := by
  rw [exp_sub, ← h1, ← h2]
  exact div_self (h1 ▸ exp_ne_zero u)

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric Complex
/-- Different elements of a coset of `2πiℤ` are at least `2π` apart. -/
theorem two_pi_le_norm {u : ℂ} (h : exp u = 1) (hne : u ≠ 0) : 2 * Real.pi ≤ ‖u‖ := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hne (by simpa using hk)
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : 1 ≤ |k| := Int.one_le_abs hk0
    exact_mod_cast this
  rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
  nlinarith [Real.pi_pos]

/-- A connected subset of `inner F` that avoids the long segments of a line cannot reach far on
both sides of the line. See the module docstring for the proof. -/
theorem no_cross {F : Set ℂ} (φ : Circle ≃ₜ F) {ρ δ : ℝ} (hρ : 0 < ρ) (hδρ : δ ≤ ρ)
    (hsmall : ∀ u ∈ F, ∀ v ∈ F, dist u v < δ →
      ∃ A ⊆ F, IsPreconnected A ∧ u ∈ A ∧ v ∈ A ∧ A ⊆ ball u ρ)
    {ι : ℝ → ℂ} (hι : Isometry ι) {ℓ : ℂ → ℝ} (hℓ : Continuous ℓ) {t : ℝ}
    (hline : ∀ z, ℓ z = t → z ∈ range ι) (hℓι : ∀ r, ℓ (ι r) = t)
    (hlip : ∀ z r, |ℓ z - t| ≤ dist z (ι r)) {G : Set ℂ} (hG : IsPreconnected G)
    (hGW : G ⊆ inner F)
    (hlong : ∀ a b, Ioo a b ⊆ ι ⁻¹' inner F → ι a ∉ inner F → ι b ∉ inner F → δ ≤ b - a →
      ∀ r ∈ Ioo a b, ι r ∉ G)
    {y₁ y₂ : ℂ} (hy₁ : y₁ ∈ G) (hy₂ : y₂ ∈ G) (h1 : ℓ y₁ < t - ρ) (h2 : t + ρ < ℓ y₂) : False := by
  classical
  have J := isJordanParts φ
  set W := inner F with hW
  have hWo : IsOpen W := J.isOpen_inner
  have hιc := hι.continuous
  have hιi := hι.injective
  obtain ⟨R, hR⟩ := J.isCompact_closure_inner.isBounded.subset_ball 0
  have hRW : ∀ z ∈ W, ‖z‖ < R := fun z hz => mem_ball_zero_iff.mp (hR (Or.inl hz))
  have hRF : ∀ z ∈ F, ‖z‖ < R := fun z hz => mem_ball_zero_iff.mp (hR (Or.inr hz))
  have hdistι : ∀ r s, dist (ι r) (ι s) = |r - s| := fun r s => by
    rw [hι.dist_eq, Real.dist_eq]
  have hnorm_le : ∀ r, ‖ι r‖ ≤ ‖ι 0‖ + |r| := fun r => by
    have h := norm_sub_norm_le (ι r) (ι 0)
    rw [← dist_eq_norm, hdistι, sub_zero] at h
    linarith
  have hnorm_ge : ∀ r, |r| ≤ ‖ι r‖ + ‖ι 0‖ := fun r => by
    have h := norm_sub_le (ι r) (ι 0)
    rw [← dist_eq_norm, hdistι, sub_zero] at h
    exact h
  have hR0 : 0 ≤ R := by
    obtain ⟨z, hz⟩ := J.isConnected_inner.nonempty
    exact (norm_nonneg z).trans (hRW z hz).le
  set N := R + ‖ι 0‖ + 1 with hN
  have hNpos : 0 < N := by positivity
  set R' := ‖ι 0‖ + N + R with hR'
  set V := ι ⁻¹' W with hV
  have hVo : IsOpen V := hWo.preimage hιc
  have hVb : Bornology.IsBounded V := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := N)).subset fun r hr => ?_
    have h3 := hRW _ hr
    have h4 := hnorm_ge r
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    linarith
  let Z : Set ℝ := {r | r ∈ V ∧ ∃ a b, r ∈ Ioo a b ∧ Ioo a b ⊆ V ∧ a ∉ V ∧ b ∉ V ∧ δ ≤ b - a}
  let E : Set ℝ := Vᶜ ∪ Z
  have hEc : IsClosed E := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro r hr
    have hrV : r ∈ V := by
      by_contra hn
      exact hr (Or.inl hn)
    have hrZ : r ∉ Z := fun h => hr (Or.inr h)
    obtain ⟨a, b, hab, hsub, ha, hb⟩ := exists_interval_of_mem hVo hVb hrV
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hab) fun r' hr' hE => ?_
    rcases hE with hE | ⟨hr'V, c, d, hcd, hsub', hc, hd, hl⟩
    · exact hE (hsub hr')
    · obtain ⟨rfl, rfl⟩ := interval_unique hsub hsub' ha hb hc hd hr' hcd
      exact hrZ ⟨hrV, _, _, hab, hsub, ha, hb, hl⟩
  set Q := Icc (-N) N with hQ
  set P := E ∩ Q with hP
  have hPc : IsCompact P := isCompact_Icc.inter_left hEc
  set B := closedBall (0 : ℂ) R' with hB
  set K := (Wᶜ ∩ B) ∪ ι '' P with hK
  have hKc : IsCompact K :=
    ((isCompact_closedBall (0 : ℂ) R').inter_left hWo.isClosed_compl).union (hPc.image hιc)
  have hGK : G ⊆ Kᶜ := by
    rintro z hz (h | ⟨r, hr, rfl⟩)
    · exact h.1 (hGW hz)
    · rcases hr.1 with h | ⟨hrV, a, b, hab, hsub, ha, hb, hl⟩
      · exact h (hGW hz)
      · exact hlong a b hsub ha hb hl r hab hz
  have hcomp : y₂ ∈ connectedComponentIn Kᶜ y₁ := hG.subset_connectedComponentIn hy₁ hGK hy₂
  obtain ⟨l, hlc, hl⟩ := hasLogOn_div_of_same_component hKc.isClosed (hGK hy₁) hcomp
  let f : ℂ → ℂ := fun z => (z - y₂) / (z - y₁)
  have hy₁L : ∀ r, ι r ≠ y₁ := fun r h => by
    have := hℓι r
    rw [h] at this
    linarith
  have hy₂L : ∀ r, ι r ≠ y₂ := fun r h => by
    have := hℓι r
    rw [h] at this
    linarith
  have hfι : HasLogOn (univ : Set ℝ) fun r => f (ι r) := by
    refine hasLogOn_univ_of_ne_zero ?_ fun r => ?_
    · exact (hιc.sub continuous_const).div (hιc.sub continuous_const)
        fun r => sub_ne_zero.mpr (hy₁L r)
    · exact div_ne_zero (sub_ne_zero.mpr (hy₂L r)) (sub_ne_zero.mpr (hy₁L r))
  set I := ι '' Q with hI
  have hIc : IsCompact I := isCompact_Icc.image hιc
  obtain ⟨g, hgc, hg⟩ : HasLogOn I f :=
    hasLogOn_image isCompact_Icc hιc.continuousOn hιi.injOn (hfι.mono (subset_univ _))
  have hPK : ∀ r ∈ P, ι r ∈ K := fun r hr => Or.inr ⟨r, hr, rfl⟩
  have hPI : ∀ r ∈ P, ι r ∈ I := fun r hr => ⟨r, hr.2, rfl⟩
  let n : ℝ → ℂ := fun r => l (ι r) - g (ι r)
  have hnc : ContinuousOn n P := by
    refine ContinuousOn.sub ?_ ?_
    · exact hlc.comp hιc.continuousOn hPK
    · exact hgc.comp hιc.continuousOn hPI
  have hnexp : ∀ r ∈ P, exp (n r) = 1 := fun r hr => exp_sub_eq_one (hl _ (hPK r hr))
      (hg _ (hPI r hr))
  have hstart : -N ∈ P := by
    refine ⟨Or.inl fun h => ?_, ⟨le_rfl, by linarith⟩⟩
    have h3 := hRW _ h
    have h4 := hnorm_ge (-N)
    rw [abs_neg, abs_of_pos hNpos] at h4
    linarith
  set n₀ := n (-N) with hn₀
  have hconst : ∀ r ∈ P, n r = n₀ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r₂, hr₂, hne⟩ := hcon
    let d : ℝ → ℝ := fun r => ‖n r - n₀‖
    have hdc : ContinuousOn d P := (hnc.sub continuousOn_const).norm
    have hP₁ : IsClosed (P ∩ d ⁻¹' Iic 0) := hdc.preimage_isClosed_of_isClosed hPc.isClosed
        isClosed_Iic
    have hP₂ : IsClosed (P ∩ d ⁻¹' Ici (2 * Real.pi)) :=
      hdc.preimage_isClosed_of_isClosed hPc.isClosed isClosed_Ici
    have hcase : ∀ r ∈ P, r ∈ d ⁻¹' Iic 0 ∨ r ∈ d ⁻¹' Ici (2 * Real.pi) := by
      intro r hr
      by_cases h : n r = n₀
      · left
        change ‖n r - n₀‖ ≤ 0
        rw [h, sub_self, norm_zero]
      · right
        refine two_pi_le_norm ?_ (sub_ne_zero.mpr h)
        rw [exp_sub, hnexp r hr, hnexp _ hstart, div_one]
    have hd₀ : (-N) ∈ d ⁻¹' Iic 0 := by
      change ‖n (-N) - n₀‖ ≤ 0
      rw [← hn₀, sub_self, norm_zero]
    have hd₂ : r₂ ∈ d ⁻¹' Ici (2 * Real.pi) := by
      refine (hcase r₂ hr₂).resolve_left fun h => hne ?_
      have : ‖n r₂ - n₀‖ ≤ 0 := h
      exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
    have hdisj : ∀ r, r ∈ d ⁻¹' Iic 0 → r ∈ d ⁻¹' Ici (2 * Real.pi) → False := by
      intro r h1' h2'
      have h3 : d r ≤ 0 := h1'
      have h4 : 2 * Real.pi ≤ d r := h2'
      linarith [Real.pi_pos]
    obtain ⟨u, hu, humax⟩ := ((hPc.of_isClosed_subset hP₁ inter_subset_left).inter_right
      (isClosed_Iic (a := r₂))).exists_isGreatest ⟨-N, ⟨hstart, hd₀⟩, hr₂.2.1⟩
    obtain ⟨v, hv, hvmin⟩ := ((hPc.of_isClosed_subset hP₂ inter_subset_left).inter_right
      (isClosed_Ici (a := u))).exists_isLeast ⟨r₂, ⟨hr₂, hd₂⟩, hu.2⟩
    have huv : u < v := lt_of_le_of_ne hv.2 fun h => hdisj u hu.1.2 (h ▸ hv.1.2)
    have hgapP : ∀ r ∈ Ioo u v, r ∉ P := by
      intro r hr hrP
      rcases hcase r hrP with h | h
      · exact absurd (humax ⟨⟨hrP, h⟩, (hr.2.le.trans (hvmin ⟨⟨hr₂, hd₂⟩, hu.2⟩))⟩)
            (not_le.mpr hr.1)
      · exact absurd (hvmin ⟨⟨hrP, h⟩, hr.1.le⟩) (not_le.mpr hr.2)
    have huQ : u ∈ Q := hu.1.1.2
    have hvQ : v ∈ Q := hv.1.1.2
    have hgapV : ∀ r ∈ Ioo u v, r ∈ V ∧ r ∉ Z := by
      intro r hr
      have hrQ : r ∈ Q := ⟨huQ.1.trans hr.1.le, hr.2.le.trans hvQ.2⟩
      have hrE : r ∉ E := fun h => hgapP r hr ⟨h, hrQ⟩
      constructor
      · by_contra hn
        exact hrE (Or.inl hn)
      · exact fun h => hrE (Or.inr h)
    have hsub : Ioo u v ⊆ V := fun r hr => (hgapV r hr).1
    have huV : u ∉ V := by
      intro huV
      rcases hu.1.1.1 with h | ⟨-, c, e, hce, hs, hc, he, hl⟩
      · exact h huV
      · obtain ⟨r, hr⟩ := exists_between (lt_min huv hce.2)
        have hrIoo : r ∈ Ioo u v := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
        have hrce : r ∈ Ioo c e := ⟨hce.1.trans hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
        exact (hgapV r hrIoo).2 ⟨hs hrce, c, e, hrce, hs, hc, he, hl⟩
    have hvV : v ∉ V := by
      intro hvV
      rcases hv.1.1.1 with h | ⟨-, c, e, hce, hs, hc, he, hl⟩
      · exact h hvV
      · obtain ⟨r, hr⟩ := exists_between (max_lt huv hce.1)
        have hrIoo : r ∈ Ioo u v := ⟨lt_of_le_of_lt (le_max_left _ _) hr.1, hr.2⟩
        have hrce : r ∈ Ioo c e := ⟨lt_of_le_of_lt (le_max_right _ _) hr.1, hr.2.trans hce.2⟩
        exact (hgapV r hrIoo).2 ⟨hs hrce, c, e, hrce, hs, hc, he, hl⟩
    have hshort : v - u < δ := by
      by_contra hc
      rw [not_lt] at hc
      obtain ⟨r, hr⟩ := exists_between huv
      exact (hgapV r hr).2 ⟨hsub hr, u, v, hr, hsub, huV, hvV, hc⟩
    -- The ends of the short segment lie on `F`.
    have hend : ∀ x ∈ Icc u v, x ∉ V → ι x ∈ F := by
      intro x hx hxV
      have h3 : ι x ∈ closure (ι '' Ioo u v) := by
        have h4 : x ∈ closure (Ioo u v) := by rw [closure_Ioo huv.ne]; exact hx
        exact image_closure_subset_closure_image hιc ⟨x, h4, rfl⟩
      have h5 : ι '' Ioo u v ⊆ W := by
        rintro _ ⟨r, hr, rfl⟩
        exact hsub hr
      have h6 := closure_mono h5 h3
      rw [hW, J.closure_inner] at h6
      exact h6.resolve_left hxV
    have huF := hend u ⟨le_rfl, huv.le⟩ huV
    have hvF := hend v ⟨huv.le, le_rfl⟩ hvV
    have hduv : dist (ι u) (ι v) < δ := by
      rw [hdistι, abs_sub_comm, abs_of_pos (by linarith)]
      exact hshort
    obtain ⟨A, hAF, hApre, huA, hvA, hAball⟩ := hsmall _ huF _ hvF hduv
    set D := closedBall (ι u) ρ with hD
    have hyD : ∀ y, ρ < |ℓ y - t| → y ∉ D := by
      intro y hy hyD
      have h3 := hlip y u
      have h4 : dist y (ι u) ≤ ρ := hyD
      linarith
    have hy₁D : y₁ ∉ D := hyD _ (by rw [abs_of_neg (by linarith)]; linarith)
    have hy₂D : y₂ ∉ D := hyD _ (by rw [abs_of_pos (by linarith)]; linarith)
    obtain ⟨lD, hlDc, hlD⟩ := hasLogOn_closedBall (f := f) hρ.le
      (ContinuousOn.div (continuousOn_id.sub continuousOn_const)
        (continuousOn_id.sub continuousOn_const) fun z hz => sub_ne_zero.mpr fun e => hy₁D (e ▸ hz))
      (fun z hz => div_ne_zero (sub_ne_zero.mpr fun e => hy₂D (e ▸ hz))
        (sub_ne_zero.mpr fun e => hy₁D (e ▸ hz)))
    have hAD : A ⊆ D := fun z hz => ball_subset_closedBall (hAball hz)
    have hFK : ∀ z ∈ F, z ∈ K := fun z hz => Or.inl ⟨hz |> fun hz' hzW => hzW.1 hz', by
      refine mem_closedBall_zero_iff.mpr ?_
      have := hRF z hz
      have h0 := norm_nonneg (ι 0)
      linarith⟩
    have hAK : A ⊆ K := fun z hz => hFK z (hAF hz)
    have hval1 : l (ι v) - lD (ι v) = l (ι u) - lD (ι u) :=
      eq_of_exp_eq_one hApre ((hlc.mono hAK).sub (hlDc.mono hAD))
        (fun z hz => exp_sub_eq_one (hl z (hAK hz)) (hlD z (hAD hz))) hvA huA
    let S := ι '' Icc u v
    have hSpre : IsPreconnected S := isPreconnected_Icc.image _ hιc.continuousOn
    have hSI : S ⊆ I := by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r, ⟨huQ.1.trans hr.1, hr.2.trans hvQ.2⟩, rfl⟩
    have hSD : S ⊆ D := by
      rintro _ ⟨r, hr, rfl⟩
      rw [hD, mem_closedBall, hdistι, abs_of_nonneg (by linarith [hr.1])]
      linarith [hr.2]
    have hval2 : g (ι v) - lD (ι v) = g (ι u) - lD (ι u) :=
      eq_of_exp_eq_one hSpre ((hgc.mono hSI).sub (hlDc.mono hSD))
        (fun z hz => exp_sub_eq_one (hg z (hSI hz)) (hlD z (hSD hz)))
        ⟨v, ⟨huv.le, le_rfl⟩, rfl⟩ ⟨u, ⟨le_rfl, huv.le⟩, rfl⟩
    have hnuv : n v = n u := by
      simp only [n]
      linear_combination hval1 - hval2
    have hdv : d v = d u := by simp only [d, hnuv]
    exact hdisj u hu.1.2 (by
      have : d u ∈ Ici (2 * Real.pi) := hdv ▸ hv.1.2
      exact this)
  -- The two logarithms paste.
  have hlog : HasLogOn (K ∪ I) f := by
    refine hasLogOn_union (gA := l) (gB := fun z => g z + n₀) hKc.isClosed hIc.isClosed hlc
      (hgc.add continuousOn_const) hl (fun z hz => ?_) ?_
    · rw [exp_add, show exp n₀ = 1 from hnexp _ hstart, mul_one]
      exact hg z hz
    · rintro _ ⟨hzK, r, hrQ, rfl⟩
      have hrP : r ∈ P := by
        refine ⟨?_, hrQ⟩
        rcases hzK with h | ⟨r', hr', he⟩
        · exact Or.inl h.1
        · rw [← hιi he]
          exact hr'.1
      have := hconst r hrP
      simp only [n] at this
      linear_combination this
  have hUc : IsCompact (K ∪ I) := hKc.union hIc
  have hy₁U : y₁ ∉ K ∪ I := by
    rintro (h | ⟨r, -, h⟩)
    · exact hGK hy₁ h
    · exact hy₁L r h
  have hy₂U : y₂ ∉ K ∪ I := by
    rintro (h | ⟨r, -, h⟩)
    · exact hGK hy₂ h
    · exact hy₂L r h
  have heq := component_eq_of_hasLogOn hUc hy₁U hy₂U (hlog.inv.congr fun z _ =>
      by simp only [f, inv_div])
  have hin₂ : y₂ ∈ connectedComponentIn (K ∪ I)ᶜ y₁ := heq ▸ mem_connectedComponentIn hy₂U
  have hin₁ : y₁ ∈ connectedComponentIn (K ∪ I)ᶜ y₁ := mem_connectedComponentIn hy₁U
  have hCpre : IsPreconnected (connectedComponentIn (K ∪ I)ᶜ y₁) :=
      isPreconnected_connectedComponentIn
  have hsph : ∀ z, ‖z‖ = R → z ∈ K := fun z hz => Or.inl ⟨fun hzW => (hRW z hzW).ne hz, by
    refine mem_closedBall_zero_iff.mpr ?_
    rw [hz]
    linarith [norm_nonneg (ι 0)]⟩
  have hCball : ∀ z ∈ connectedComponentIn (K ∪ I)ᶜ y₁, ‖z‖ < R := by
    intro z hz
    by_contra hc
    obtain ⟨w, hw1, hw2⟩ := inter_frontier_nonempty_of_isPreconnected (U := ball (0 : ℂ) R) hCpre
      ⟨y₁, hin₁, mem_ball_zero_iff.mpr (hRW _ (hGW hy₁))⟩
      ⟨z, hz, fun h => hc (mem_ball_zero_iff.mp h)⟩
    have hwn : ‖w‖ = R := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hw2)
    exact connectedComponentIn_subset _ _ hw1 (Or.inl (hsph w hwn))
  obtain ⟨w, hw1, hw2⟩ := inter_frontier_nonempty_of_isPreconnected (U := {z | ℓ z < t}) hCpre
    ⟨y₁, hin₁, show ℓ y₁ < t by linarith⟩ ⟨y₂, hin₂, fun h => by
      have : ℓ y₂ < t := h
      linarith⟩
  have hwt : ℓ w = t := frontier_lt_subset_eq hℓ continuous_const hw2
  obtain ⟨r, rfl⟩ := hline w hwt
  have hrN : |r| ≤ N := by
    have h3 := hCball _ hw1
    have h4 := hnorm_ge r
    linarith
  exact connectedComponentIn_subset _ _ hw1 (Or.inr ⟨r, abs_le.mp hrN, rfl⟩)

end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/Mesh.lean line 21
namespace OMA.PlanarSchoenfliesSource

open Set Topology Metric Complex


end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
end

end A3ControlledPlanarChild

namespace A3ControlledPlanarChild
section
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric Complex
/-- Disjoint segments of a line that lie inside `G` or outside it can be cut one after the other. -/
theorem tree_segments {ι : ℝ → ℂ} (hι : Isometry ι) (L : List (ℝ × ℝ)) :
    ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → (∀ x ∈ L, x.1 < x.2) →
      L.Pairwise (fun x y => Disjoint (Ioo x.1 x.2) (Ioo y.1 y.2)) →
      (∀ x ∈ L, ι x.1 ∉ inner G ∧ ι x.2 ∉ inner G) →
      (∀ x ∈ L, ι '' Ioo x.1 x.2 ⊆ inner G ∨ Disjoint (ι '' Ioo x.1 x.2) (inner G)) →
      CutTree (fun U => ∀ x ∈ L, Disjoint (ι '' Ioo x.1 x.2) U) G := by
  induction L with
  | nil =>
    intro G _ _ _ _ _
    exact .leaf (by simp)
  | cons x L ih =>
    intro G hG hlt hpair hend hside
    obtain ⟨φ⟩ := id hG
    have J := isJordanParts φ
    have hanti : ∀ {U V : Set ℂ}, U ⊆ V → Disjoint (ι '' Ioo x.1 x.2) V →
        Disjoint (ι '' Ioo x.1 x.2) U := fun h hd => hd.mono_right h
    have hmap : ∀ {H : Set ℂ}, Nonempty (Circle ≃ₜ H) →
        CutTree (fun U => Disjoint (ι '' Ioo x.1 x.2) U ∧ ∀ y ∈ L, Disjoint (ι '' Ioo y.1 y.2) U) H
            →
        CutTree (fun U => ∀ y ∈ x :: L, Disjoint (ι '' Ioo y.1 y.2) U) H := fun hH t =>
      t.map hH fun H' _ hp y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hp.1
        · exact hp.2 y hy
    have hxlt := hlt x (List.mem_cons_self)
    have hrest : ∀ y ∈ L, y ∈ x :: L := fun y hy => List.mem_cons_of_mem _ hy
    obtain ⟨hpx, hpL⟩ := List.pairwise_cons.mp hpair
    rcases hside x List.mem_cons_self with hin | hout
    · -- Cut along the segment.
      let e : unitInterval → ℂ := fun s => ι (x.1 + (x.2 - x.1) * s)
      have hgap : 0 < x.2 - x.1 := by linarith [hxlt]
      have hec : Continuous e := hι.continuous.comp (by fun_prop)
      have hei : Function.Injective e := fun s s' h => by
        have h1 := hι.injective h
        exact Subtype.ext (mul_left_cancel₀ hgap.ne' (add_left_cancel h1))
      have he0 : e 0 = ι x.1 := by simp [e]
      have he1 : e 1 = ι x.2 := by simp [e]
      have hmemIcc : ∀ s : unitInterval, x.1 + (x.2 - x.1) * s ∈ Icc x.1 x.2 := fun s => by
        have h0 : 0 ≤ (s : ℝ) := s.2.1
        have h1 : (s : ℝ) ≤ 1 := s.2.2
        constructor <;> nlinarith
      have hrange : range e = ι '' Icc x.1 x.2 := by
        ext z
        constructor
        · rintro ⟨s, rfl⟩
          exact ⟨_, hmemIcc s, rfl⟩
        · rintro ⟨r, hr, rfl⟩
          refine ⟨⟨(r - x.1) / (x.2 - x.1), div_nonneg (by linarith [hr.1]) hgap.le,
            (div_le_one hgap).mpr (by linarith [hr.2])⟩, ?_⟩
          simp only [e]
          rw [mul_div_cancel₀ _ hgap.ne']
          congr 1
          ring
      have hend' : ∀ r ∈ Icc x.1 x.2, ι r ∉ inner G → ι r ∈ G := by
        intro r hr hrn
        have h3 : ι r ∈ closure (ι '' Ioo x.1 x.2) := by
          have h4 : r ∈ closure (Ioo x.1 x.2) := by rw [closure_Ioo hxlt.ne]; exact hr
          exact image_closure_subset_closure_image hι.continuous ⟨r, h4, rfl⟩
        have h6 := closure_mono hin h3
        rw [J.closure_inner] at h6
        exact h6.resolve_left hrn
      have hx12 := hend x List.mem_cons_self
      have h0G : e 0 ∈ G := he0 ▸ hend' _ ⟨le_rfl, hxlt.le⟩ hx12.1
      have h1G : e 1 ∈ G := he1 ▸ hend' _ ⟨hxlt.le, le_rfl⟩ hx12.2
      have hne : e 0 ≠ e 1 := fun h => by
        have := hei h
        exact absurd (congrArg Subtype.val this) (by simp)
      have hinside : ∀ s, s ≠ 0 → s ≠ 1 → e s ∈ inner G := by
        intro s h0 h1
        have h0' : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 fun h => h0 (Subtype.ext h.symm)
        have h1' : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h => h1 (Subtype.ext h)
        refine hin ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> nlinarith
      obtain ⟨a, b, hc⟩ := exists_isCut φ ⟨hec, hei⟩ hne h0G h1G hinside
      have hT := hc.isTheta J
      have hsplit : ∀ y ∈ L, ι '' Ioo y.1 y.2 ⊆ inner G →
          ι '' Ioo y.1 y.2 ⊆ inner (side a e) ∨ ι '' Ioo y.1 y.2 ⊆ inner (side b e) := by
        intro y hy hyin
        have hdisj : Disjoint (ι '' Ioo y.1 y.2) (range e) := by
          rw [hrange]
          refine Set.disjoint_left.mpr ?_
          rintro _ ⟨r, hr, rfl⟩ ⟨r', hr', he⟩
          have hrr : r' = r := hι.injective he
          subst hrr
          rcases eq_or_lt_of_le hr'.1 with h | h
          · exact hx12.1 (h ▸ hyin ⟨_, hr, rfl⟩)
          · rcases eq_or_lt_of_le hr'.2 with h' | h'
            · exact hx12.2 (h' ▸ hyin ⟨_, hr, rfl⟩)
            · exact Set.disjoint_left.mp (hpx y hy) ⟨h, h'⟩ hr
        have hsub : ι '' Ioo y.1 y.2 ⊆ inner (side a e) ∪ inner (side b e) := by
          rw [← hT.inner_sdiff]
          exact fun z hz => ⟨hyin hz, Set.disjoint_left.mp hdisj hz⟩
        have hpre : IsPreconnected (ι '' Ioo y.1 y.2) :=
          isPreconnected_Ioo.image _ hι.continuous.continuousOn
        have hJa := hT.parts₁
        have hJb := hT.parts₂
        by_cases hemp : (ι '' Ioo y.1 y.2 ∩ inner (side a e)).Nonempty
        · exact Or.inl (hpre.subset_left_of_subset_union hJa.isOpen_inner hJb.isOpen_inner
            hT.disjoint_inner hsub hemp)
        · right
          intro z hz
          exact (hsub hz).resolve_left fun hz' => hemp ⟨z, hz, hz'⟩
      have hchild : ∀ {c : unitInterval → ℂ} {d : unitInterval → ℂ}, IsCut G c d e →
          (∀ y ∈ L, ι '' Ioo y.1 y.2 ⊆ inner G → ι '' Ioo y.1 y.2 ⊆ inner (side c e) ∨
            ι '' Ioo y.1 y.2 ⊆ inner (side d e)) →
          (Disjoint (inner (side c e)) (inner (side d e))) →
          CutTree (fun U => ∀ y ∈ x :: L, Disjoint (ι '' Ioo y.1 y.2) U) (side c e) := by
        intro c d hcd hsp hdj
        have hsub' := (hcd.inner_side_subset J).1
        have hoa := hcd.oArc_side
        have ht := ih (side c e) hoa (fun y hy => hlt y (hrest y hy)) hpL
          (fun y hy => ⟨fun h => (hend y (hrest y hy)).1 (hsub' h),
            fun h => (hend y (hrest y hy)).2 (hsub' h)⟩)
          (fun y hy => by
            rcases hside y (hrest y hy) with h | h
            · rcases hsp y hy h with h' | h'
              · exact Or.inl h'
              · right
                exact (Set.disjoint_of_subset_left h' hdj.symm)
            · exact Or.inr (h.mono_right hsub'))
        refine hmap hoa (ht.strengthen hanti hoa ?_)
        refine Set.disjoint_left.mpr fun z hz hzin => ?_
        have hzr : z ∈ range e := by
          rw [hrange]
          obtain ⟨r, hr, rfl⟩ := hz
          exact ⟨r, ⟨hr.1.le, hr.2.le⟩, rfl⟩
        exact hzin.1 (Or.inr hzr)
      refine .node hc (hchild hc hsplit hT.disjoint_inner)
        (hchild hc.symm (fun y hy h => (hsplit y hy h).symm) hT.disjoint_inner.symm)
    · have ht := ih G hG (fun y hy => hlt y (hrest y hy)) hpL (fun y hy => hend y (hrest y hy))
        (fun y hy => hside y (hrest y hy))
      exact hmap hG (ht.strengthen hanti hG hout)

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric Complex
/-- Cutting along the long segments of a line leaves pieces on one side of it, up to a margin. -/
theorem line_tree {F : Set ℂ} (φ : Circle ≃ₜ F) {ρ : ℝ} (hρ : 0 < ρ) {ι : ℝ → ℂ} (hι : Isometry ι)
    {ℓ : ℂ → ℝ} (hℓ : Continuous ℓ) {t : ℝ} (hline : ∀ z, ℓ z = t → z ∈ range ι)
    (hℓι : ∀ r, ℓ (ι r) = t) (hlip : ∀ z r, |ℓ z - t| ≤ dist z (ι r)) :
    CutTree (fun U => ∀ y₁ ∈ U, ∀ y₂ ∈ U, ℓ y₁ < t - ρ → ℓ y₂ ≤ t + ρ) F := by
  classical
  have J := isJordanParts φ
  obtain ⟨δ₀, hδ₀, hsmall⟩ := exists_small_arc φ hρ
  set δ := min δ₀ ρ with hδ
  have hδpos : 0 < δ := lt_min hδ₀ hρ
  set V := ι ⁻¹' inner F with hV
  have hVb : Bornology.IsBounded V := by
    obtain ⟨R, hR⟩ := J.isBounded_inner.subset_ball 0
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R + ‖ι 0‖)).subset fun r hr => ?_
    have h3 : ‖ι r‖ < R := mem_ball_zero_iff.mp (hR hr)
    have h4 := norm_sub_le (ι r) (ι 0)
    rw [← dist_eq_norm, hι.dist_eq, Real.dist_eq, sub_zero] at h4
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    linarith
  obtain ⟨N, hN⟩ := hVb.subset_closedBall 0
  let C : Set (ℝ × ℝ) := {x | Ioo x.1 x.2 ⊆ V ∧ x.1 ∉ V ∧ x.2 ∉ V ∧ δ ≤ x.2 - x.1}
  let κ : ℝ × ℝ → ℤ := fun x => ⌊2 * x.1 / δ⌋ + 1
  have hpoint : ∀ x ∈ C, (κ x : ℝ) * δ / 2 ∈ Ioo x.1 x.2 := by
    intro x hx
    have h1 := Int.floor_le (2 * x.1 / δ)
    have h2 := Int.lt_floor_add_one (2 * x.1 / δ)
    have h3 : (⌊2 * x.1 / δ⌋ : ℝ) * δ ≤ 2 * x.1 := by
      rwa [le_div_iff₀ hδpos] at h1
    have h4 : 2 * x.1 < ((⌊2 * x.1 / δ⌋ : ℝ) + 1) * δ := by
      rwa [div_lt_iff₀ hδpos] at h2
    have h5 := hx.2.2.2
    simp only [κ]
    push_cast
    constructor <;> nlinarith
  have hfin : C.Finite := by
    set K : ℤ := ⌈2 * N / δ⌉ + 1 with hK
    refine Set.Finite.of_injOn (f := κ) (t := Icc (-K) K) ?_ ?_ (Set.finite_Icc _ _)
    · intro x hx
      have h1 : (κ x : ℝ) * δ / 2 ∈ V := hx.1 (hpoint x hx)
      have h2 := hN h1
      rw [mem_closedBall, Real.dist_eq, sub_zero] at h2
      have h3 := abs_le.mp h2
      have h4 := Int.le_ceil (2 * N / δ)
      have h5 : 2 * N ≤ (⌈2 * N / δ⌉ : ℝ) * δ := by rwa [div_le_iff₀ hδpos] at h4
      have h6 : (κ x : ℝ) ≤ K := by
        have : (κ x : ℝ) * δ ≤ (K : ℝ) * δ := by
          rw [hK]
          push_cast
          nlinarith [h3.2]
        exact le_of_mul_le_mul_right this hδpos
      have h7 : (-K : ℝ) ≤ κ x := by
        have : (-(K : ℝ)) * δ ≤ (κ x : ℝ) * δ := by
          rw [hK]
          push_cast
          nlinarith [h3.1]
        exact le_of_mul_le_mul_right this hδpos
      exact ⟨by exact_mod_cast h7, by exact_mod_cast h6⟩
    · intro x hx y hy hxy
      have hp := hpoint x hx
      have hp' := hpoint y hy
      rw [show (κ x : ℝ) = κ y by rw [hxy]] at hp
      obtain ⟨h1, h2⟩ := interval_unique hx.1 hy.1 hx.2.1 hx.2.2.1 hy.2.1 hy.2.2.1 hp hp'
      exact Prod.ext h1 h2
  let L : List (ℝ × ℝ) := hfin.toFinset.toList
  have hL : ∀ x, x ∈ L ↔ x ∈ C := fun x => by simp [L]
  have hlt : ∀ x ∈ L, x.1 < x.2 := fun x hx => by
    have := ((hL x).mp hx).2.2.2
    linarith
  have hpair : L.Pairwise (fun x y => Disjoint (Ioo x.1 x.2) (Ioo y.1 y.2)) := by
    refine (hfin.toFinset.nodup_toList).imp_of_mem ?_
    intro x y hx hy hne
    have hx' := (hL x).mp hx
    have hy' := (hL y).mp hy
    refine Set.disjoint_left.mpr fun r h1 h2 => hne ?_
    obtain ⟨h3, h4⟩ := interval_unique hx'.1 hy'.1 hx'.2.1 hx'.2.2.1 hy'.2.1 hy'.2.2.1 h1 h2
    exact Prod.ext h3 h4
  have ht := tree_segments hι L F ⟨φ⟩ hlt hpair
    (fun x hx => ⟨((hL x).mp hx).2.1, ((hL x).mp hx).2.2.1⟩)
    (fun x hx => Or.inl (image_subset_iff.mpr ((hL x).mp hx).1))
  have hanti : ∀ {U W : Set ℂ}, U ⊆ W → W ⊆ inner F → U ⊆ inner F := fun h h' => h.trans h'
  refine (ht.strengthen hanti ⟨φ⟩ Subset.rfl).map ⟨φ⟩ fun G hG hp y₁ hy₁ y₂ hy₂ h1 => ?_
  obtain ⟨ψ⟩ := hG
  by_contra hc
  rw [not_le] at hc
  refine no_cross φ hρ (min_le_right _ _) (fun u hu v hv huv => hsmall u hu v hv
    (lt_of_lt_of_le huv (min_le_left _ _))) hι hℓ hline hℓι hlip
    (isJordanParts ψ).isConnected_inner.isPreconnected hp.1 ?_ hy₁ hy₂ h1 hc
  intro a b hsub ha hb hl r hr hrG
  have hx : (a, b) ∈ L := (hL _).mpr ⟨hsub, ha, hb, hl⟩
  exact Set.disjoint_left.mp (hp.2 _ hx) ⟨r, hr, rfl⟩ hrG

/-- The two kinds of lines of the grid. -/
def lineMap (b : Bool) (t r : ℝ) : ℂ := if b then ⟨t, r⟩ else ⟨r, t⟩

def lineCoord (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im

theorem isometry_lineMap (b : Bool) (t : ℝ) : Isometry (lineMap b t) := by
  refine Isometry.of_dist_eq fun r s => ?_
  cases b
  · simp only [lineMap, Bool.false_eq_true, ite_false]
    exact Complex.dist_of_im_eq (z := ⟨r, t⟩) (w := ⟨s, t⟩) rfl
  · simp only [lineMap, ite_true]
    exact Complex.dist_of_re_eq (z := ⟨t, r⟩) (w := ⟨t, s⟩) rfl

theorem lineCoord_lip (b : Bool) (t : ℝ) (z : ℂ) (r : ℝ) :
    |lineCoord b z - t| ≤ dist z (lineMap b t r) := by
  rw [dist_eq_norm]
  cases b
  · simpa [lineCoord, lineMap] using Complex.abs_im_le_norm (z - ⟨r, t⟩)
  · simpa [lineCoord, lineMap] using Complex.abs_re_le_norm (z - ⟨t, r⟩)

theorem tree_lines (ρ : ℝ) (hρ : 0 < ρ) (Ls : List (Bool × ℝ)) :
    ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → CutTree (fun U => ∀ p ∈ Ls, ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      lineCoord p.1 y₁ < p.2 - ρ → lineCoord p.1 y₂ ≤ p.2 + ρ) G := by
  induction Ls with
  | nil =>
    intro G _
    exact .leaf (by simp)
  | cons p Ls ih =>
    intro G hG
    obtain ⟨φ⟩ := id hG
    have hc : Continuous (lineCoord p.1) := by
      cases hb : p.1
      · exact Complex.continuous_im
      · exact Complex.continuous_re
    have ht := line_tree (t := p.2) φ hρ (isometry_lineMap p.1 p.2) hc
      (fun z hz => by
        cases hb : p.1
        · simp only [hb, lineCoord, Bool.false_eq_true, ite_false] at hz
          refine ⟨z.re, ?_⟩
          simp only [lineMap, Bool.false_eq_true, ite_false]
          exact Complex.ext rfl hz.symm
        · simp only [hb, lineCoord, ite_true] at hz
          refine ⟨z.im, ?_⟩
          simp only [lineMap, ite_true]
          exact Complex.ext hz.symm rfl)
      (fun r => by
        cases hb : p.1 <;> simp [lineCoord, lineMap])
      (lineCoord_lip p.1 p.2)
    have hbound := ht.bind (P := fun U => ∀ p ∈ Ls, ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      lineCoord p.1 y₁ < p.2 - ρ → lineCoord p.1 y₂ ≤ p.2 + ρ)
      (fun h hq y₁ h1 y₂ h2 => hq y₁ (h h1) y₂ (h h2)) hG ih
    refine hbound.map hG fun H _ hp q hq => ?_
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.1
    · exact hp.2 q hq

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric Complex
/-- **Small pieces.** Every Jordan domain can be cut into pieces of diameter below `ε` by a finite
tree of cuts. -/
theorem cutTree_small {F : Set ℂ} (hF : Nonempty (Circle ≃ₜ F)) {ε : ℝ} (hε : 0 < ε) :
    CutTree (fun U => ∀ x ∈ U, ∀ y ∈ U, dist x y < ε) F := by
  classical
  obtain ⟨φ⟩ := id hF
  have J := isJordanParts φ
  obtain ⟨R, hR⟩ := J.isBounded_inner.subset_ball 0
  set η := ε / 8 with hη
  have hηpos : 0 < η := by positivity
  set K : ℤ := ⌈R / η⌉ + 3 with hK
  let Ls : List (Bool × ℝ) := (Finset.Icc (-K) K).toList.flatMap fun k =>
    [(true, (k : ℝ) * η), (false, (k : ℝ) * η)]
  have hLs : ∀ (b : Bool) (k : ℤ), k ∈ Icc (-K) K → (b, (k : ℝ) * η) ∈ Ls := by
    intro b k hk
    refine List.mem_flatMap.mpr ⟨k, by simpa using hk, ?_⟩
    cases b <;> simp
  have ht := tree_lines η hηpos Ls F hF
  refine ((ht.strengthen (Q := fun U => U ⊆ inner F) (fun h h' => h.trans h') hF
    Subset.rfl)).map hF fun G _ hp x hx y hy => ?_
  -- In each direction the two points are close.
  have hclose : ∀ (b : Bool) (x y : ℂ), x ∈ inner G → y ∈ inner G →
      lineCoord b y - lineCoord b x ≤ 3 * η := by
    intro b x y hx hy
    by_contra hc
    rw [not_le] at hc
    set A := lineCoord b x with hA
    have hxn : ‖x‖ < R := mem_ball_zero_iff.mp (hR (hp.1 hx))
    have hAabs : |A| < R := by
      refine lt_of_le_of_lt ?_ hxn
      cases b
      · exact Complex.abs_im_le_norm x
      · exact Complex.abs_re_le_norm x
    set k : ℤ := ⌊(A + η) / η⌋ + 1 with hkdef
    have h1 := Int.floor_le ((A + η) / η)
    have h2 := Int.lt_floor_add_one ((A + η) / η)
    have h3 : (⌊(A + η) / η⌋ : ℝ) * η ≤ A + η := by rwa [le_div_iff₀ hηpos] at h1
    have h4 : A + η < ((⌊(A + η) / η⌋ : ℝ) + 1) * η := by rwa [div_lt_iff₀ hηpos] at h2
    have hkc : (k : ℝ) = (⌊(A + η) / η⌋ : ℝ) + 1 := by rw [hkdef]; push_cast; ring
    have h5 : A + η < (k : ℝ) * η := by rw [hkc]; exact h4
    have h6 : (k : ℝ) * η ≤ A + 2 * η := by rw [hkc]; nlinarith
    have hRK := Int.le_ceil (R / η)
    have hRK' : R ≤ (⌈R / η⌉ : ℝ) * η := by rwa [div_le_iff₀ hηpos] at hRK
    have hKη : (K : ℝ) * η = (⌈R / η⌉ : ℝ) * η + 3 * η := by rw [hK]; push_cast; ring
    have hAb := abs_lt.mp hAabs
    have hkU : k ≤ K := by
      have : (k : ℝ) * η ≤ (K : ℝ) * η := by rw [hKη]; linarith [hAb.2]
      exact_mod_cast le_of_mul_le_mul_right this hηpos
    have hkL : -K ≤ k := by
      have : (-(K : ℝ)) * η ≤ (k : ℝ) * η := by
        have : (-(K : ℝ)) * η = -((K : ℝ) * η) := by ring
        rw [this, hKη]
        linarith [hAb.1]
      exact_mod_cast le_of_mul_le_mul_right this hηpos
    have hkey := hp.2 (b, (k : ℝ) * η) (hLs b k ⟨hkL, hkU⟩) x hx y hy (by simp only; linarith)
    simp only at hkey
    linarith
  have hre : |x.re - y.re| ≤ 3 * η := abs_le.mpr ⟨by
    have := hclose true x y hx hy
    simp only [lineCoord, ite_true] at this
    linarith, by
    have := hclose true y x hy hx
    simp only [lineCoord, ite_true] at this
    linarith⟩
  have him : |x.im - y.im| ≤ 3 * η := abs_le.mpr ⟨by
    have := hclose false x y hx hy
    simp only [lineCoord, Bool.false_eq_true, ite_false] at this
    linarith, by
    have := hclose false y x hy hx
    simp only [lineCoord, Bool.false_eq_true, ite_false] at this
    linarith⟩
  rw [dist_eq_norm]
  have hn := Complex.norm_le_abs_re_add_abs_im (x - y)
  simp only [Complex.sub_re, Complex.sub_im] at hn
  rw [hη] at hre him
  linarith

end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/DomainPair.lean line 22
namespace OMA.PlanarSchoenfliesSource

open Set Topology Metric


/-- `h` and `k` are inverse homeomorphisms between `F` and `F'`. -/
def BdMatch (F F' : Set ℂ) (h k : ℂ → ℂ) : Prop :=
  MapsTo h F F' ∧ MapsTo k F' F ∧ LeftInvOn k h F ∧ RightInvOn k h F' ∧
    ContinuousOn h F ∧ ContinuousOn k F'

theorem BdMatch.symm {F F' : Set ℂ} {h k : ℂ → ℂ} (m : BdMatch F F' h k) : BdMatch F' F k h :=
  ⟨m.2.1, m.1, m.2.2.2.1, m.2.2.1, m.2.2.2.2.2, m.2.2.2.2.1⟩

theorem BdMatch.congr {F F' : Set ℂ} {h k h' k' : ℂ → ℂ} (m : BdMatch F F' h k) (e : EqOn h' h F)
    (e' : EqOn k' k F') : BdMatch F F' h' k' := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := m
  refine ⟨fun x hx => e hx ▸ m1 hx, fun x hx => e' hx ▸ m2 hx, ?_, ?_, m5.congr e, m6.congr e'⟩
  · intro x hx
    show k' (h' x) = x
    rw [e hx, e' (m1 hx)]
    exact m3 hx
  · intro x hx
    show h' (k' x) = x
    rw [e' hx, e (m2 hx)]
    exact m4 hx

/-- An injective path has a continuous inverse on its range. -/
theorem IsArcMap.exists_inv {e : unitInterval → ℂ} (he : IsArcMap e) :
    ∃ ι : ℂ → unitInterval, (∀ t, ι (e t) = t) ∧ ContinuousOn ι (range e) := by
  classical
  have hemb := (he.1.isClosedEmbedding he.2).isEmbedding
  let E := hemb.toHomeomorph
  refine ⟨fun z => if hz : z ∈ range e then E.symm ⟨z, hz⟩ else 0, fun t => ?_, ?_⟩
  · have hm : e t ∈ range e := ⟨t, rfl⟩
    simp only [hm, dite_true]
    exact E.symm_apply_apply t
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (range e).domRestrict (fun z => if hz : z ∈ range e then E.symm ⟨z, hz⟩ else 0) =
        fun z : range e => E.symm z := by
      ext z
      simp [Set.domRestrict, z.2]
    rw [this]
    exact E.symm.continuous

/-- Two arcs with values prescribed along them give a homeomorphism of their unions. -/
theorem bdMatch_of_arcs {c e c' e' : unitInterval → ℂ} (hc : IsArcMap c) (he : IsArcMap e) (hc' : IsArcMap c')
    (he' : IsArcMap e') {h k : ℂ → ℂ} (h1 : ∀ s, h (c s) = c' s) (h2 : ∀ s, h (e s) = e' s)
    (k1 : ∀ s, k (c' s) = c s) (k2 : ∀ s, k (e' s) = e s) :
    BdMatch (range c ∪ range e) (range c' ∪ range e') h k := by
  have hclosed : ∀ {d : unitInterval → ℂ}, IsArcMap d → IsClosed (range d) := fun hd =>
    (isCompact_range hd.1).isClosed
  have hcont : ∀ {d d' : unitInterval → ℂ} {f : ℂ → ℂ}, IsArcMap d → IsArcMap d' → (∀ s, f (d s) = d' s) →
      ContinuousOn f (range d) := by
    intro d d' f hd hd' hf
    obtain ⟨ι, hι, hιc⟩ := hd.exists_inv
    refine (hd'.1.comp_continuousOn hιc).congr ?_
    rintro _ ⟨s, rfl⟩
    change f (d s) = d' (ι (d s))
    rw [hι, hf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact Or.inl ⟨s, (h1 s).symm⟩
    · exact Or.inr ⟨s, (h2 s).symm⟩
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact Or.inl ⟨s, (k1 s).symm⟩
    · exact Or.inr ⟨s, (k2 s).symm⟩
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · show k (h (c s)) = c s
      rw [h1, k1]
    · show k (h (e s)) = e s
      rw [h2, k2]
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · show h (k (c' s)) = c' s
      rw [k1, h1]
    · show h (k (e' s)) = e' s
      rw [k2, h2]
  · exact (hcont hc hc' h1).union_of_isClosed (hcont he he' h2) (hclosed hc) (hclosed he)
  · exact (hcont hc' hc k1).union_of_isClosed (hcont he' he k2) (hclosed hc') (hclosed he')

/-- The state of the construction, for fixed outer curves and boundary maps. -/
structure IsPairing (F₀ F₀' : Set ℂ) (h₀ k₀ : ℂ → ℂ) (S : Set (Set ℂ × Set ℂ)) (h k : ℂ → ℂ) :
    Prop where
  fin : S.Finite
  oarc : ∀ q ∈ S, Nonempty (Circle ≃ₜ q.1)
  oarc' : ∀ q ∈ S, Nonempty (Circle ≃ₜ q.2)
  bd : ∀ q ∈ S, BdMatch q.1 q.2 h k
  cov : ⋃ q ∈ S, closedInner q.1 = closedInner F₀
  cov' : ⋃ q ∈ S, closedInner q.2 = closedInner F₀'
  meet : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → closedInner q.1 ∩ closedInner q'.1 ⊆ q.1 ∩ q'.1
  meet' : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → closedInner q.2 ∩ closedInner q'.2 ⊆ q.2 ∩ q'.2
  top : ∀ q ∈ S, closedInner q.1 ∩ F₀ ⊆ q.1
  top' : ∀ q ∈ S, closedInner q.2 ∩ F₀' ⊆ q.2
  ext : EqOn h h₀ F₀
  ext' : EqOn k k₀ F₀'

variable {F₀ F₀' : Set ℂ} {h₀ k₀ : ℂ → ℂ} {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric
variable {F₀ F₀' : Set ℂ} {h₀ k₀ : ℂ → ℂ} {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
/-- The state seen from the other side. -/
theorem IsPairing.swap (P : IsPairing F₀ F₀' h₀ k₀ S h k) :
    IsPairing F₀' F₀ k₀ h₀ (Prod.swap '' S) k h := by
  refine ⟨P.fin.image _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, P.ext', P.ext⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact P.oarc' q hq
  · rintro _ ⟨q, hq, rfl⟩
    exact P.oarc q hq
  · rintro _ ⟨q, hq, rfl⟩
    exact (P.bd q hq).symm
  · rw [biUnion_image]
    exact P.cov'
  · rw [biUnion_image]
    exact P.cov
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne
    exact P.meet' q hq q' hq' fun e => hne (e ▸ rfl)
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne
    exact P.meet q hq q' hq' fun e => hne (e ▸ rfl)
  · rintro _ ⟨q, hq, rfl⟩
    exact P.top' q hq
  · rintro _ ⟨q, hq, rfl⟩
    exact P.top q hq

/-- The closed domain of a side of a cut lies in the closed domain, and the sides fill it. -/
theorem IsCut.closedInner_facts {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e)
    (J : IsJordanParts F) :
    closedInner (side a e) ∪ closedInner (side b e) = closedInner F ∧
    closedInner (side a e) ⊆ closedInner F ∧ closedInner (side b e) ⊆ closedInner F ∧
    closedInner (side a e) ∩ closedInner (side b e) ⊆ range e ∧
    closedInner (side a e) ∩ F ⊆ range a ∧ closedInner (side b e) ∩ F ⊆ range b := by
  have T := c.isTheta J
  have hrange : range e ⊆ closedInner F := by
    rintro _ ⟨t, rfl⟩
    by_cases h0 : t = 0
    · exact Or.inr (by rw [h0, ← c.a_zero]; exact c.a_mem 0)
    · by_cases h1 : t = 1
      · exact Or.inr (by rw [h1, ← c.a_one]; exact c.a_mem 1)
      · exact Or.inl (c.inside t h0 h1)
  have hsub : ∀ {d : unitInterval → ℂ}, (range d ⊆ F) → inner (side d e) ⊆ inner F →
      closedInner (side d e) ⊆ closedInner F := by
    intro d hd hin z hz
    rcases hz with hz | hz | hz
    · exact Or.inl (hin hz)
    · exact Or.inr (hd hz)
    · exact hrange hz
  have ha : range a ⊆ F := by rintro _ ⟨s, rfl⟩; exact c.a_mem s
  have hb : range b ⊆ F := by rintro _ ⟨s, rfl⟩; exact c.b_mem s
  have h1 := hsub ha T.inner_subset₁
  have h2 := hsub hb T.symm.inner_subset₁
  have hnotF : ∀ {d : unitInterval → ℂ} {z : ℂ}, z ∈ closedInner (side d e) → z ∈ F → z ∉ inner (side d e) →
      z ∈ range d ∨ z ∈ range e := fun hz _ hn => hz.resolve_left hn
  refine ⟨?_, h1, h2, ?_, ?_, ?_⟩
  · refine Subset.antisymm (union_subset h1 h2) ?_
    intro z hz
    by_cases hze : z ∈ range e
    · exact Or.inl (Or.inr (Or.inr hze))
    rcases hz with hz | hz
    · have hmem : z ∈ inner F \ range e := ⟨hz, hze⟩
      rw [T.inner_sdiff] at hmem
      rcases hmem with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr (Or.inl h')
    · rw [← c.union] at hz
      rcases hz with h' | h'
      · exact Or.inl (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inl h'))
  · rintro z ⟨hz1, hz2⟩
    rcases hz1 with hz1 | hz1 | hz1
    · rcases hz2 with hz2 | hz2 | hz2
      · exact absurd hz2 (Set.disjoint_left.mp T.disjoint_inner hz1)
      · exact absurd (hb hz2) (Set.disjoint_left.mp T.inner_disjoint_F hz1)
      · exact absurd (Or.inr hz2) hz1.1
    · rcases hz2 with hz2 | hz2 | hz2
      · exact absurd (ha hz1) (Set.disjoint_left.mp T.symm.inner_disjoint_F hz2)
      · rcases c.meet _ _ (show a (Classical.choose hz1) = b (Classical.choose hz2) by
          rw [Classical.choose_spec hz1, Classical.choose_spec hz2]) with ⟨h3, -⟩ | ⟨h3, -⟩
        · refine ⟨0, ?_⟩
          rw [← c.a_zero, ← h3, Classical.choose_spec hz1]
        · refine ⟨1, ?_⟩
          rw [← c.a_one, ← h3, Classical.choose_spec hz1]
      · exact hz2
    · exact hz1
  · rintro z ⟨hz1, hzF⟩
    rcases hz1 with hz1 | hz1 | hz1
    · exact absurd hzF (Set.disjoint_left.mp T.inner_disjoint_F hz1)
    · exact hz1
    · obtain ⟨t, rfl⟩ := hz1
      by_cases h0 : t = 0
      · exact ⟨0, by rw [h0, c.a_zero]⟩
      · by_cases h3 : t = 1
        · exact ⟨1, by rw [h3, c.a_one]⟩
        · exact absurd hzF (c.e_notMem h0 h3)
  · rintro z ⟨hz1, hzF⟩
    rcases hz1 with hz1 | hz1 | hz1
    · exact absurd hzF (Set.disjoint_left.mp T.symm.inner_disjoint_F hz1)
    · exact hz1
    · obtain ⟨t, rfl⟩ := hz1
      by_cases h0 : t = 0
      · exact ⟨0, by rw [h0, c.b_zero]⟩
      · by_cases h3 : t = 1
        · exact ⟨1, by rw [h3, c.b_one]⟩
        · exact absurd hzF (c.e_notMem h0 h3)

/-- The side of a cut meets an outside set only on the side. -/
theorem IsCut.meet_side {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) (J : IsJordanParts F)
    {G : Set ℂ} (hG : closedInner F ∩ closedInner G ⊆ F ∩ G) :
    closedInner (side a e) ∩ closedInner G ⊆ side a e ∩ G := by
  obtain ⟨-, h1, -, -, h5, -⟩ := c.closedInner_facts J
  rintro z ⟨hz1, hz2⟩
  have hz := hG ⟨h1 hz1, hz2⟩
  exact ⟨Or.inl (h5 ⟨hz1, hz.1⟩), hz.2⟩

theorem IsCut.meet_sides {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) (J : IsJordanParts F) :
    closedInner (side a e) ∩ closedInner (side b e) ⊆ side a e ∩ side b e := by
  obtain ⟨-, -, -, h4, -, -⟩ := c.closedInner_facts J
  exact fun z hz => ⟨Or.inr (h4 hz), Or.inr (h4 hz)⟩

theorem IsCut.mem_range_of_mem {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) {z : ℂ} (hz : z ∈ F)
    (he : z ∈ range e) : z = e 0 ∨ z = e 1 := by
  obtain ⟨t, rfl⟩ := he
  by_cases h0 : t = 0
  · left
    rw [h0]
  · by_cases h1 : t = 1
    · right
      rw [h1]
    · exact absurd hz (c.e_notMem h0 h1)

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
end

end A3ControlledPlanarChild

namespace A3ControlledPlanarChild
section
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric
variable {F₀ F₀' : Set ℂ} {h₀ k₀ : ℂ → ℂ} {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
/-- The cut of one pair of a state, in terms of the maps. -/
theorem IsPairing.cut (P : IsPairing F₀ F₀' h₀ k₀ S h k) {F F' : Set ℂ} (hq : (F, F') ∈ S)
    {a b e : unitInterval → ℂ} (c : IsCut F a b e) :
    ∃ (e' : unitInterval → ℂ) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀
      (insert (side a e, side (h ∘ a) e') (insert (side b e, side (h ∘ b) e') (S \ {(F, F')})))
      h' k' ∧
      closedInner (side (h ∘ a) e') ⊆ closedInner F' ∧ closedInner (side (h ∘ b) e') ⊆
          closedInner F' ∧
      (side a e, side (h ∘ a) e') ≠ (side b e, side (h ∘ b) e') ∧
      (side a e, side (h ∘ a) e') ∉ S \ {(F, F')} ∧ (side b e, side (h ∘ b) e') ∉ S \ {(F, F')} :=
          by
  classical
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := P.bd _ hq
  obtain ⟨φ⟩ := P.oarc _ hq
  obtain ⟨φ'⟩ := P.oarc' _ hq
  simp only at m1 m2 m3 m4 m5 m6 φ φ'
  have J := isJordanParts φ
  have J' := isJordanParts φ'
  have harc : ∀ {d : unitInterval → ℂ}, IsArcMap d → (∀ s, d s ∈ F) → IsArcMap (h ∘ d) := by
    intro d hd hmem
    refine ⟨m5.comp_continuous hd.1 hmem, fun s s' he => hd.2 ?_⟩
    have := congrArg k he
    simp only [Function.comp] at this
    rwa [m3 (hmem s), m3 (hmem s')] at this
  have hae : ∀ s, a s ∈ F := c.a_mem
  have hbe : ∀ s, b s ∈ F := c.b_mem
  have he0 : e 0 ∈ F := c.a_zero ▸ hae 0
  have he1 : e 1 ∈ F := c.a_one ▸ hae 1
  have hne' : h (e 0) ≠ h (e 1) := fun he => c.ne (by
    have := congrArg k he
    rwa [m3 he0, m3 he1] at this)
  obtain ⟨x', hx'⟩ := J'.isConnected_inner.nonempty
  have hx'F : x' ∉ F' := hx'.1
  obtain ⟨e', he'c, he'i, he'0, he'1, he'in⟩ := exists_crossCut φ' hx'F (m1 he0) (m1 he1) hne'
  have he'inner : ∀ t, t ≠ 0 → t ≠ 1 → e' t ∈ inner F' := fun t h0 h1 =>
    J'.subset_inner isPreconnected_connectedComponentIn
      (Set.disjoint_left.mpr fun z hz hzF => connectedComponentIn_subset F'ᶜ x' hz hzF)
      ⟨x', mem_connectedComponentIn hx'F, hx'⟩ (he'in t h0 h1)
  have he'arc : IsArcMap e' := ⟨he'c, he'i⟩
  have c' : IsCut F' (h ∘ a) (h ∘ b) e' := by
    refine ⟨harc c.arc_a hae, harc c.arc_b hbe, he'arc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, he'inner⟩
    · simp only [Function.comp, c.a_zero, he'0]
    · simp only [Function.comp, c.a_one, he'1]
    · simp only [Function.comp, c.b_zero, he'0]
    · simp only [Function.comp, c.b_one, he'1]
    · rw [he'0, he'1]
      exact hne'
    · ext w
      constructor
      · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
        · exact m1 (hae s)
        · exact m1 (hbe s)
      · intro hw
        have hkw : k w ∈ F := m2 hw
        rw [← c.union] at hkw
        rcases hkw with ⟨s, hs⟩ | ⟨s, hs⟩
        · exact Or.inl ⟨s, by simp only [Function.comp, hs]; exact m4 hw⟩
        · exact Or.inr ⟨s, by simp only [Function.comp, hs]; exact m4 hw⟩
    · intro s t hst
      refine c.meet s t ?_
      have := congrArg k hst
      simp only [Function.comp] at this
      rwa [m3 (hae s), m3 (hbe t)] at this
  obtain ⟨ι, hι, -⟩ := c.arc_e.exists_inv
  obtain ⟨ι', hι', -⟩ := he'arc.exists_inv
  let H : ℂ → ℂ := fun z => if z ∈ range e then e' (ι z) else h z
  let K : ℂ → ℂ := fun w => if w ∈ range e' then e (ι' w) else k w
  have Hrange : ∀ t, H (e t) = e' t := fun t => by
    have : e t ∈ range e := ⟨t, rfl⟩
    simp only [H, this, ite_true, hι]
  have Krange : ∀ t, K (e' t) = e t := fun t => by
    have : e' t ∈ range e' := ⟨t, rfl⟩
    simp only [K, this, ite_true, hι']
  have HF : EqOn H h F := by
    intro z hz
    by_cases hze : z ∈ range e
    · rcases c.mem_range_of_mem hz hze with rfl | rfl
      · rw [Hrange, he'0]
      · rw [Hrange, he'1]
    · simp only [H, hze, ite_false]
  have KF : EqOn K k F' := by
    intro w hw
    by_cases hwe : w ∈ range e'
    · rcases c'.mem_range_of_mem hw hwe with rfl | rfl
      · rw [Krange, he'0, m3 he0]
      · rw [Krange, he'1, m3 he1]
    · simp only [K, hwe, ite_false]
  have hbdside : ∀ {d d' : unitInterval → ℂ}, IsArcMap d → (∀ s, d s ∈ F) → d' = h ∘ d →
      BdMatch (side d e) (side d' e') H K := by
    rintro d _ hd hmem rfl
    refine bdMatch_of_arcs hd c.arc_e (harc hd hmem) he'arc (fun s => HF (hmem s)) Hrange
      (fun s => ?_) Krange
    change K (h (d s)) = d s
    rw [KF (m1 (hmem s))]
    exact m3 (hmem s)
  have hrangesub : range e ⊆ closedInner F := by
    obtain ⟨-, h1, -, -, -, -⟩ := c.closedInner_facts J
    exact fun z hz => h1 (Or.inr (Or.inr hz))
  have hrangesub' : range e' ⊆ closedInner F' := by
    obtain ⟨-, h1, -, -, -, -⟩ := c'.closedInner_facts J'
    exact fun z hz => h1 (Or.inr (Or.inr hz))
  have hother : ∀ {G : Set ℂ}, closedInner F ∩ G ⊆ F → EqOn H h G := by
    intro G hG z hz
    by_cases hze : z ∈ range e
    · exact HF (hG ⟨hrangesub hze, hz⟩)
    · simp only [H, hze, ite_false]
  have hother' : ∀ {G : Set ℂ}, closedInner F' ∩ G ⊆ F' → EqOn K k G := by
    intro G hG z hz
    by_cases hze : z ∈ range e'
    · exact KF (hG ⟨hrangesub' hze, hz⟩)
    · simp only [K, hze, ite_false]
  have hp1 : (F, F').1 = F := rfl
  have hsubq : ∀ q ∈ S \ {(F, F')}, closedInner F ∩ closedInner q.1 ⊆ F ∩ q.1 ∧
      closedInner F' ∩ closedInner q.2 ⊆ F' ∩ q.2 := by
    rintro q ⟨hqS, hne⟩
    have hne' : (F, F') ≠ q := fun he => hne he.symm
    exact ⟨P.meet _ hq q hqS hne', P.meet' _ hq q hqS hne'⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := c.closedInner_facts J
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := c'.closedInner_facts J'
  have T := c.isTheta J
  obtain ⟨z₁, hz₁⟩ := T.parts₁.isConnected_inner.nonempty
  obtain ⟨z₂, hz₂⟩ := T.parts₂.isConnected_inner.nonempty
  refine ⟨e', H, K, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, g2, g3, ?_, ?_, ?_⟩
  · exact ((P.fin.subset sdiff_subset).insert _).insert _
  · rintro q (rfl | rfl | hq')
    · exact c.oArc_side
    · exact c.symm.oArc_side
    · exact P.oarc q hq'.1
  · rintro q (rfl | rfl | hq')
    · exact c'.oArc_side
    · exact c'.symm.oArc_side
    · exact P.oarc' q hq'.1
  · rintro q (rfl | rfl | hq')
    · exact hbdside c.arc_a hae rfl
    · exact hbdside c.arc_b hbe rfl
    · have hs := hsubq q hq'
      have hz1 : ∀ {G : Set ℂ} {Z : Set ℂ}, closedInner F ∩ closedInner Z ⊆ F ∩ Z → G ⊆ Z →
          closedInner F ∩ G ⊆ F := by
        intro G Z h1 h2 z hz
        exact (h1 ⟨hz.1, Or.inr (h2 hz.2)⟩).1
      have h3 : closedInner F ∩ q.1 ⊆ F := fun z hz => (hs.1 ⟨hz.1, Or.inr hz.2⟩).1
      have h4 : closedInner F' ∩ q.2 ⊆ F' := fun z hz => (hs.2 ⟨hz.1, Or.inr hz.2⟩).1
      exact (P.bd q hq'.1).congr (hother h3) (hother' h4)
  · refine Subset.antisymm ?_ ?_
    · refine iUnion₂_subset ?_
      rintro q (rfl | rfl | hq')
      · exact f2.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov.subset)
      · exact f3.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov.subset)
      · exact (subset_iUnion₂_of_subset q hq'.1 Subset.rfl).trans P.cov.subset
    · rw [← P.cov]
      refine iUnion₂_subset fun q hqS => ?_
      by_cases heq : q = (F, F')
      · subst heq
        intro z hz
        have hz' : z ∈ closedInner (side a e) ∪ closedInner (side b e) := f1 ▸ hz
        rcases hz' with h' | h'
        · exact mem_iUnion₂.mpr ⟨_, Or.inl rfl, h'⟩
        · exact mem_iUnion₂.mpr ⟨_, Or.inr (Or.inl rfl), h'⟩
      · exact subset_iUnion₂_of_subset q (Or.inr (Or.inr ⟨hqS, heq⟩)) Subset.rfl
  · refine Subset.antisymm ?_ ?_
    · refine iUnion₂_subset ?_
      rintro q (rfl | rfl | hq')
      · exact g2.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov'.subset)
      · exact g3.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov'.subset)
      · exact (subset_iUnion₂_of_subset q hq'.1 Subset.rfl).trans P.cov'.subset
    · rw [← P.cov']
      refine iUnion₂_subset fun q hqS => ?_
      by_cases heq : q = (F, F')
      · subst heq
        intro z hz
        have hz' : z ∈ closedInner (side (h ∘ a) e') ∪ closedInner (side (h ∘ b) e') := g1 ▸ hz
        rcases hz' with h' | h'
        · exact mem_iUnion₂.mpr ⟨_, Or.inl rfl, h'⟩
        · exact mem_iUnion₂.mpr ⟨_, Or.inr (Or.inl rfl), h'⟩
      · exact subset_iUnion₂_of_subset q (Or.inr (Or.inr ⟨hqS, heq⟩)) Subset.rfl
  · rintro q (rfl | rfl | hq1) q' (rfl | rfl | hq2) hne
    · exact absurd rfl hne
    · exact c.meet_sides J
    · exact c.meet_side J (hsubq _ hq2).1
    · rw [inter_comm, inter_comm (side b e)]
      exact c.meet_sides J
    · exact absurd rfl hne
    · exact c.symm.meet_side J (hsubq _ hq2).1
    · rw [inter_comm, inter_comm q.1]
      exact c.meet_side J (hsubq _ hq1).1
    · rw [inter_comm, inter_comm q.1]
      exact c.symm.meet_side J (hsubq _ hq1).1
    · exact P.meet q hq1.1 q' hq2.1 hne
  · rintro q (rfl | rfl | hq1) q' (rfl | rfl | hq2) hne
    · exact absurd rfl hne
    · exact c'.meet_sides J'
    · exact c'.meet_side J' (hsubq _ hq2).2
    · rw [inter_comm, inter_comm (side (h ∘ b) e')]
      exact c'.meet_sides J'
    · exact absurd rfl hne
    · exact c'.symm.meet_side J' (hsubq _ hq2).2
    · rw [inter_comm, inter_comm q.2]
      exact c'.meet_side J' (hsubq _ hq1).2
    · rw [inter_comm, inter_comm q.2]
      exact c'.symm.meet_side J' (hsubq _ hq1).2
    · exact P.meet' q hq1.1 q' hq2.1 hne
  · rintro q (rfl | rfl | hq') z ⟨hz1, hz2⟩
    · exact Or.inl (f5 ⟨hz1, P.top _ hq ⟨f2 hz1, hz2⟩⟩)
    · exact Or.inl (f6 ⟨hz1, P.top _ hq ⟨f3 hz1, hz2⟩⟩)
    · exact P.top q hq'.1 ⟨hz1, hz2⟩
  · rintro q (rfl | rfl | hq') z ⟨hz1, hz2⟩
    · exact Or.inl (g5 ⟨hz1, P.top' _ hq ⟨g2 hz1, hz2⟩⟩)
    · exact Or.inl (g6 ⟨hz1, P.top' _ hq ⟨g3 hz1, hz2⟩⟩)
    · exact P.top' q hq'.1 ⟨hz1, hz2⟩
  · refine (hother fun z hz => ?_).trans P.ext
    exact P.top _ hq ⟨hz.1, hz.2⟩
  · refine (hother' fun z hz => ?_).trans P.ext'
    exact P.top' _ hq ⟨hz.1, hz.2⟩
  · intro he
    have h1 : side a e = side b e := congrArg Prod.fst he
    have hin : z₁ ∈ inner (side b e) := h1 ▸ hz₁
    exact Set.disjoint_left.mp T.disjoint_inner hz₁ hin
  · rintro ⟨hqS, hne⟩
    have hs := hsubq _ ⟨hqS, hne⟩
    have hz := hs.1 ⟨f2 (Or.inl hz₁), Or.inl hz₁⟩
    exact Set.disjoint_left.mp T.inner_disjoint_F hz₁ hz.1
  · rintro ⟨hqS, hne⟩
    have hs := hsubq _ ⟨hqS, hne⟩
    have hz := hs.1 ⟨f3 (Or.inl hz₂), Or.inl hz₂⟩
    exact Set.disjoint_left.mp T.symm.inner_disjoint_F hz₂ hz.1

end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/DomainHomeo.lean line 27
namespace OMA.PlanarSchoenfliesSource

open Set Topology Metric

variable {F₀ F₀' : Set ℂ} {h₀ k₀ : ℂ → ℂ}

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric
variable {F₀ F₀' : Set ℂ} {h₀ k₀ : ℂ → ℂ}
/-- Each pair of `S'` lies in a pair of `S`. -/
def Refines (S' S : Set (Set ℂ × Set ℂ)) : Prop :=
  ∀ q ∈ S', ∃ r ∈ S, closedInner q.1 ⊆ closedInner r.1 ∧ closedInner q.2 ⊆ closedInner r.2

theorem Refines.trans {S₁ S₂ S₃ : Set (Set ℂ × Set ℂ)} (h : Refines S₁ S₂) (h' : Refines S₂ S₃) :
    Refines S₁ S₃ := by
  intro q hq
  obtain ⟨r, hr, h1, h2⟩ := h q hq
  obtain ⟨s, hs, h3, h4⟩ := h' r hr
  exact ⟨s, hs, h1.trans h3, h2.trans h4⟩

theorem Refines.refl (S : Set (Set ℂ × Set ℂ)) : Refines S S :=
  fun q hq => ⟨q, hq, Subset.rfl, Subset.rfl⟩

theorem Refines.swap {S' S : Set (Set ℂ × Set ℂ)} (h : Refines S' S) :
    Refines (Prod.swap '' S') (Prod.swap '' S) := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨r, hr, h1, h2⟩ := h q hq
  exact ⟨_, ⟨r, hr, rfl⟩, h2, h1⟩

/-- Following a tree of cuts from one pair of a state. -/
theorem IsPairing.refine {P : Set ℂ → Prop} {F : Set ℂ} (ht : CutTree P F) :
    ∀ {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}, IsPairing F₀ F₀' h₀ k₀ S h k → ∀ {F' : Set ℂ},
      (F, F') ∈ S → ∃ (S' : Set (Set ℂ × Set ℂ)) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀ S' h' k' ∧
        (∀ q ∈ S, q ≠ (F, F') → q ∈ S') ∧
        ∀ q ∈ S', (q ∈ S ∧ q ≠ (F, F')) ∨
          (P (inner q.1) ∧ closedInner q.1 ⊆ closedInner F ∧ closedInner q.2 ⊆ closedInner F') := by
  induction ht with
  | @leaf F hp =>
    intro S h k P' F' hq
    refine ⟨S, h, k, P', fun q hq' _ => hq', fun q hq' => ?_⟩
    by_cases he : q = (F, F')
    · subst he
      exact Or.inr ⟨hp, Subset.rfl, Subset.rfl⟩
    · exact Or.inl ⟨hq', he⟩
  | @node F a b e c _ _ ih₁ ih₂ =>
    intro S h k P' F' hq
    obtain ⟨φ⟩ := P'.oarc _ hq
    have J := isJordanParts φ
    obtain ⟨e', h₁, k₁, P₁, g2, g3, hne, hn1, hn2⟩ := P'.cut hq c
    obtain ⟨-, f2, f3, -, -, -⟩ := c.closedInner_facts J
    obtain ⟨S₂, h₂, k₂, P₂, h21, h22⟩ := ih₁ P₁ (Or.inl rfl)
    have hb₂ : (side b e, side (h ∘ b) e') ∈ S₂ := h21 _ (Or.inr (Or.inl rfl)) (Ne.symm hne)
    obtain ⟨S₃, h₃, k₃, P₃, h31, h32⟩ := ih₂ P₂ hb₂
    refine ⟨S₃, h₃, k₃, P₃, ?_, ?_⟩
    · intro q hqS hqne
      have hq1 : q ∈ S \ {(F, F')} := ⟨hqS, hqne⟩
      refine h31 q (h21 q (Or.inr (Or.inr hq1)) fun he => hn1 (he ▸ hq1)) fun he => hn2 (he ▸ hq1)
    · intro q hqS
      rcases h32 q hqS with ⟨hq2, hne2⟩ | ⟨hp, h1, h2⟩
      · rcases h22 q hq2 with ⟨hq1, hne1⟩ | ⟨hp, h1, h2⟩
        · rcases hq1 with he | he | he
          · exact absurd he hne1
          · exact absurd he hne2
          · exact Or.inl he
        · exact Or.inr ⟨hp, h1.trans f2, h2.trans g2⟩
      · exact Or.inr ⟨hp, h1.trans f3, h2.trans g3⟩

/-- All left domains of a finite part of a state can be made small. -/
theorem IsPairing.make_small_aux {ε : ℝ} (hε : 0 < ε) {T : Set (Set ℂ × Set ℂ)}
    (hT : T.Finite) : ∀ {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}, IsPairing F₀ F₀' h₀ k₀ S h k →
      T ⊆ S → ∃ (S' : Set (Set ℂ × Set ℂ)) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀ S' h' k' ∧
        Refines S' S ∧ ∀ q ∈ S', q ∈ S \ T ∨ ∀ x ∈ inner q.1, ∀ y ∈ inner q.1, dist x y < ε := by
  induction T, hT using Set.Finite.induction_on with
  | empty =>
    intro S h k P _
    exact ⟨S, h, k, P, Refines.refl S, fun q hq => Or.inl ⟨hq, fun h => h⟩⟩
  | @insert p T hpT _ ih =>
    intro S h k P hsub
    have hpS : p ∈ S := hsub (mem_insert _ _)
    have hpS' : (p.1, p.2) ∈ S := hpS
    obtain ⟨S₁, h₁, k₁, P₁, h1, h2⟩ := P.refine (cutTree_small (P.oarc p hpS) hε) hpS'
    have hTS₁ : T ⊆ S₁ := fun q hq => h1 q (hsub (mem_insert_of_mem _ hq))
      (fun he => hpT (by
        have he' : q = p := he
        exact he' ▸ hq))
    obtain ⟨S₂, h₂, k₂, P₂, h3, h4⟩ := ih P₁ hTS₁
    refine ⟨S₂, h₂, k₂, P₂, h3.trans ?_, fun q hq => ?_⟩
    · intro q hq
      rcases h2 q hq with ⟨hqS, -⟩ | ⟨-, h5, h6⟩
      · exact ⟨q, hqS, Subset.rfl, Subset.rfl⟩
      · exact ⟨p, hpS, h5, h6⟩
    · rcases h4 q hq with ⟨hq1, hq2⟩ | hsm
      · rcases h2 q hq1 with ⟨hqS, hne⟩ | ⟨hp, -, -⟩
        · left
          refine ⟨hqS, ?_⟩
          rintro (he | he)
          · exact hne he
          · exact hq2 he
        · exact Or.inr hp
      · exact Or.inr hsm

/-- Two points of the closure of a set of small diameter are close. -/
theorem dist_le_of_closure {U : Set ℂ} {ε : ℝ} (hU : ∀ x ∈ U, ∀ y ∈ U, dist x y < ε)
    {x y : ℂ} (hx : x ∈ closure U) (hy : y ∈ closure U) : dist x y ≤ ε := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨x', hx', h1⟩ := Metric.mem_closure_iff.mp hx (η / 2) (half_pos hη)
  obtain ⟨y', hy', h2⟩ := Metric.mem_closure_iff.mp hy (η / 2) (half_pos hη)
  have h3 := hU x' hx' y' hy'
  have h4 := dist_triangle x x' y
  have h5 := dist_triangle x' y' y
  rw [dist_comm y' y] at h5
  linarith

/-- The diameters of the domains of a state are at most `ε`. -/
def Mesh (ε : ℝ) (S : Set (Set ℂ × Set ℂ)) : Prop :=
  ∀ q ∈ S, (∀ x ∈ closedInner q.1, ∀ y ∈ closedInner q.1, dist x y ≤ ε) ∧
    ∀ x ∈ closedInner q.2, ∀ y ∈ closedInner q.2, dist x y ≤ ε

/-- A state can be refined to one of mesh at most `ε`. -/
theorem IsPairing.exists_mesh {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S' : Set (Set ℂ × Set ℂ)) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀ S' h' k' ∧
      Refines S' S ∧ Mesh ε S' := by
  have hsmall : ∀ {G : Set ℂ}, Nonempty (Circle ≃ₜ G) →
      (∀ x ∈ inner G, ∀ y ∈ inner G, dist x y < ε) →
      ∀ x ∈ closedInner G, ∀ y ∈ closedInner G, dist x y ≤ ε := by
    rintro G ⟨φ⟩ hs x hx y hy
    have h1 : closedInner G = closure (inner G) := (isJordanParts φ).closure_inner.symm
    rw [h1] at hx hy
    exact dist_le_of_closure hs hx hy
  obtain ⟨S₁, h₁, k₁, P₁, r1, s1⟩ := P.make_small_aux hε P.fin Subset.rfl
  have hs1 : ∀ q ∈ S₁, ∀ x ∈ inner q.1, ∀ y ∈ inner q.1, dist x y < ε := fun q hq => by
    rcases s1 q hq with h' | h'
    · exact absurd h'.1 h'.2
    · exact h'
  obtain ⟨S₂, h₂, k₂, P₂, r2, s2⟩ := P₁.swap.make_small_aux hε P₁.swap.fin Subset.rfl
  have hs2 : ∀ q ∈ S₂, ∀ x ∈ inner q.1, ∀ y ∈ inner q.1, dist x y < ε := fun q hq => by
    rcases s2 q hq with h' | h'
    · exact absurd h'.1 h'.2
    · exact h'
  have P₃ := P₂.swap
  refine ⟨Prod.swap '' S₂, k₂, h₂, P₃, ?_, ?_⟩
  · refine Refines.trans ?_ r1
    have hsw := r2.swap
    rwa [image_image, show (fun x : Set ℂ × Set ℂ => Prod.swap (Prod.swap x)) = id from
      funext Prod.swap_swap, image_id] at hsw
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨?_, hsmall (P₂.oarc q hq) (hs2 q hq)⟩
    obtain ⟨r, ⟨r', hr', rfl⟩, h3, h4⟩ := r2 q hq
    exact fun x hx y hy => hsmall (P₁.oarc r' hr') (hs1 r' hr') x (h4 hx) y (h4 hy)

/-- The relation of a state. -/
def stateRel (S : Set (Set ℂ × Set ℂ)) : Set (ℂ × ℂ) :=
  ⋃ q ∈ S, closedInner q.1 ×ˢ closedInner q.2

/-- Two partners of one point are close. -/
theorem IsPairing.dist_le {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) {ε : ℝ} (hm : Mesh ε S) {x y y' : ℂ}
    (hy : (x, y) ∈ stateRel S) (hy' : (x, y') ∈ stateRel S) : dist y y' ≤ 2 * ε := by
  obtain ⟨q, hq, hxy⟩ := mem_iUnion₂.mp hy
  obtain ⟨q', hq', hxy'⟩ := mem_iUnion₂.mp hy'
  have hε : 0 ≤ ε := by
    have := (hm q hq).2 y hxy.2 y hxy.2
    rwa [dist_self] at this
  by_cases he : q = q'
  · subst he
    have := (hm q hq).2 y hxy.2 y' hxy'.2
    linarith
  · have hz := P.meet q hq q' hq' he ⟨hxy.1, hxy'.1⟩
    have h1 : h x ∈ q.2 := (P.bd q hq).1 hz.1
    have h2 : h x ∈ q'.2 := (P.bd q' hq').1 hz.2
    have h3 := (hm q hq).2 y hxy.2 (h x) (Or.inr h1)
    have h4 := (hm q' hq').2 (h x) (Or.inr h2) y' hxy'.2
    have h5 := dist_triangle y (h x) y'
    linarith

theorem stateRel_swap {S : Set (Set ℂ × Set ℂ)} {x y : ℂ} :
    (x, y) ∈ stateRel S ↔ (y, x) ∈ stateRel (Prod.swap '' S) := by
  constructor
  · intro hxy
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.mp hxy
    exact mem_iUnion₂.mpr ⟨_, ⟨q, hq, rfl⟩, h1.2, h1.1⟩
  · intro hxy
    obtain ⟨_, ⟨q, hq, rfl⟩, h1⟩ := mem_iUnion₂.mp hxy
    exact mem_iUnion₂.mpr ⟨q, hq, h1.2, h1.1⟩

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric
variable {F₀ F₀' : Set ℂ} {h₀ k₀ : ℂ → ℂ}
theorem Mesh.swap {ε : ℝ} {S : Set (Set ℂ × Set ℂ)} (h : Mesh ε S) : Mesh ε (Prod.swap '' S) := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨(h q hq).2, (h q hq).1⟩

theorem IsPairing.exists_partner {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) {x : ℂ} (hx : x ∈ closedInner F₀) :
    ∃ y, (x, y) ∈ stateRel S := by
  rw [← P.cov] at hx
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
  obtain ⟨φ⟩ := P.oarc' q hq
  obtain ⟨y, hy⟩ := (isJordanParts φ).isConnected_inner.nonempty
  exact ⟨y, mem_iUnion₂.mpr ⟨q, hq, hxq, Or.inl hy⟩⟩

theorem isCompact_closedInner {G : Set ℂ} (hG : Nonempty (Circle ≃ₜ G)) :
    IsCompact (closedInner G) := by
  obtain ⟨φ⟩ := hG
  exact (isJordanParts φ).isCompact_closure_inner

theorem IsPairing.isCompact_stateRel {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) : IsCompact (stateRel S) :=
  P.fin.isCompact_biUnion fun q hq =>
    (isCompact_closedInner (P.oarc q hq)).prod (isCompact_closedInner (P.oarc' q hq))

theorem nested_inter {R : ℕ → Set (ℂ × ℂ)} (hanti : Antitone R)
    (hc : ∀ n, IsCompact (R n)) {A : Set (ℂ × ℂ)} (hA : IsClosed A)
    (hne : ∀ n, (R n ∩ A).Nonempty) : ((⋂ n, R n) ∩ A).Nonempty := by
  have h := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => R n ∩ A) (fun n => inter_subset_inter_left _ (hanti (Nat.le_succ n))) hne
    ((hc 0).inter_right hA) (fun n => (hc n).isClosed.inter hA)
  obtain ⟨z, hz⟩ := h
  exact ⟨z, mem_iInter.mpr fun n => (mem_iInter.mp hz n).1, (mem_iInter.mp hz 0).2⟩

/-- A sequence of states, each refining the last, with mesh tending to `0`. -/
theorem exists_state_seq {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀) :
    ∃ (S : ℕ → Set (Set ℂ × Set ℂ)) (h k : ℕ → ℂ → ℂ),
      (∀ n, IsPairing F F' h₀ k₀ (S n) (h n) (k n)) ∧ (∀ n, Refines (S (n + 1)) (S n)) ∧
      ∀ n : ℕ, Mesh (1 / ((n : ℝ) + 1)) (S (n + 1)) := by
  classical
  have P₀ : IsPairing F F' h₀ k₀ {(F, F')} h₀ k₀ := by
    refine ⟨finite_singleton _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    · rintro _ rfl
      exact hF
    · rintro _ rfl
      exact hF'
    · rintro _ rfl
      exact m
    · simp
    · simp
    · rintro _ rfl _ rfl hne
      exact absurd rfl hne
    · rintro _ rfl _ rfl hne
      exact absurd rfl hne
    · rintro _ rfl z hz
      exact hz.2
    · rintro _ rfl z hz
      exact hz.2
  let St := {x : Set (Set ℂ × Set ℂ) × (ℂ → ℂ) × (ℂ → ℂ) // IsPairing F F' h₀ k₀ x.1 x.2.1 x.2.2}
  have hstep : ∀ (n : ℕ) (x : St), ∃ y : St, Refines y.1.1 x.1.1 ∧ Mesh (1 / ((n : ℝ) + 1)) y.1.1 :=
      by
    intro n x
    obtain ⟨S', h', k', P', r, hm⟩ := x.2.exists_mesh (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨⟨(S', h', k'), P'⟩, r, hm⟩
  choose next hnext1 hnext2 using hstep
  let X : ℕ → St := fun n => Nat.rec ⟨({(F, F')}, h₀, k₀), P₀⟩ next n
  have hXs : ∀ n, X (n + 1) = next n (X n) := fun n => rfl
  refine ⟨fun n => (X n).1.1, fun n => (X n).1.2.1, fun n => (X n).1.2.2, fun n => (X n).2,
    fun n => ?_, fun n => ?_⟩
  · change Refines (X (n + 1)).1.1 (X n).1.1
    rw [hXs]
    exact hnext1 n (X n)
  · change Mesh _ (X (n + 1)).1.1
    rw [hXs]
    exact hnext2 n (X n)

/-- **Extension to the closed domains.** Every homeomorphism between two `O`-arcs of the plane
extends to a homeomorphism between their closed domains. See the module docstring for the route. -/
theorem exists_homeomorph_closedInner {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀) :
    ∃ Ψ : closedInner F ≃ₜ closedInner F', ∀ x : closedInner F, x.1 ∈ F → (Ψ x).1 = h₀ x.1 := by
  classical
  obtain ⟨S, hs, ks, hP, hRef, hMesh⟩ := exists_state_seq hF hF' m
  let R : ℕ → Set (ℂ × ℂ) := fun n => stateRel (S n)
  have hRanti : Antitone R := antitone_nat_of_succ_le fun n z hz => by
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.mp hz
    obtain ⟨r, hr, h2, h3⟩ := hRef n q hq
    exact mem_iUnion₂.mpr ⟨r, hr, h2 h1.1, h3 h1.2⟩
  have hRc : ∀ n, IsCompact (R n) := fun n => (hP n).isCompact_stateRel
  have hsub : ∀ n, ∀ z ∈ R n, z.1 ∈ closedInner F ∧ z.2 ∈ closedInner F' := by
    intro n z hz
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.mp hz
    exact ⟨(hP n).cov ▸ mem_iUnion₂.mpr ⟨q, hq, h1.1⟩, (hP n).cov' ▸ mem_iUnion₂.mpr ⟨q, hq, h1.2⟩⟩
  set Rinf := ⋂ n, R n with hRinf
  have hRinfc : IsCompact Rinf :=
    (hRc 0).of_isClosed_subset (isClosed_iInter fun n => (hRc n).isClosed) (iInter_subset _ 0)
  have hmemR : ∀ {z}, z ∈ Rinf → ∀ n, z ∈ R n := fun hz n => mem_iInter.mp hz n
  have hsmall : ∀ {a b : ℂ}, (∀ n : ℕ, dist a b ≤ 2 * (1 / ((n : ℝ) + 1))) → a = b := by
    intro a b hab
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
    refine (hab n).trans ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : 2 / ε < (n : ℝ) + 1 := by linarith
    rw [mul_one_div, div_le_iff₀ hpos]
    rw [div_lt_iff₀ hε] at h1
    linarith
  have huniq : ∀ {x y y' : ℂ}, (x, y) ∈ Rinf → (x, y') ∈ Rinf → y = y' := fun hy hy' =>
    hsmall fun n => (hP (n + 1)).dist_le (hMesh n) (hmemR hy _) (hmemR hy' _)
  have huniq' : ∀ {x x' y : ℂ}, (x, y) ∈ Rinf → (x', y) ∈ Rinf → x = x' := fun hy hy' =>
    hsmall fun n => (hP (n + 1)).swap.dist_le (hMesh n).swap (stateRel_swap.mp (hmemR hy _))
      (stateRel_swap.mp (hmemR hy' _))
  have hex : ∀ x ∈ closedInner F, ∃ y, (x, y) ∈ Rinf := by
    intro x hx
    obtain ⟨z, hz, hzA⟩ := nested_inter hRanti hRc (A := {x} ×ˢ univ)
      (isClosed_singleton.prod isClosed_univ) (fun n => by
        obtain ⟨y, hy⟩ := (hP n).exists_partner hx
        exact ⟨(x, y), hy, rfl, mem_univ _⟩)
    obtain ⟨z1, z2⟩ := z
    have : z1 = x := hzA.1
    subst this
    exact ⟨z2, hz⟩
  have hex' : ∀ y ∈ closedInner F', ∃ x, (x, y) ∈ Rinf := by
    intro y hy
    obtain ⟨z, hz, hzA⟩ := nested_inter hRanti hRc (A := univ ×ˢ {y})
      (isClosed_univ.prod isClosed_singleton) (fun n => by
        obtain ⟨x, hx⟩ := (hP n).swap.exists_partner hy
        exact ⟨(x, y), stateRel_swap.mpr hx, mem_univ _, rfl⟩)
    obtain ⟨z1, z2⟩ := z
    have : z2 = y := hzA.2
    subst this
    exact ⟨z1, hz⟩
  have : CompactSpace Rinf := isCompact_iff_compactSpace.mp hRinfc
  have hmem₀ : ∀ z : Rinf, z.1.1 ∈ closedInner F ∧ z.1.2 ∈ closedInner F' := fun z =>
    hsub 0 z.1 (hmemR z.2 0)
  let π₁ : Rinf → closedInner F := fun z => ⟨z.1.1, (hmem₀ z).1⟩
  let π₂ : Rinf → closedInner F' := fun z => ⟨z.1.2, (hmem₀ z).2⟩
  have hπ₁c : Continuous π₁ :=
    Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
  have hπ₂c : Continuous π₂ :=
    Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _
  have hπ₁b : Function.Bijective π₁ := by
    constructor
    · rintro ⟨⟨x, y⟩, hz⟩ ⟨⟨x', y'⟩, hz'⟩ he
      have h1 : x = x' := congrArg Subtype.val he
      subst h1
      have h2 := huniq hz hz'
      subst h2
      rfl
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := hex x hx
      exact ⟨⟨(x, y), hy⟩, rfl⟩
  have hπ₂b : Function.Bijective π₂ := by
    constructor
    · rintro ⟨⟨x, y⟩, hz⟩ ⟨⟨x', y'⟩, hz'⟩ he
      have h1 : y = y' := congrArg Subtype.val he
      subst h1
      have h2 := huniq' hz hz'
      subst h2
      rfl
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := hex' y hy
      exact ⟨⟨(x, y), hx⟩, rfl⟩
  have : CompactSpace (closedInner F) := isCompact_iff_compactSpace.mp (isCompact_closedInner hF)
  have : CompactSpace (closedInner F') := isCompact_iff_compactSpace.mp (isCompact_closedInner hF')
  let E₁ : Rinf ≃ₜ closedInner F :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π₁ hπ₁b) hπ₁c
  let E₂ : Rinf ≃ₜ closedInner F' :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π₂ hπ₂b) hπ₂c
  refine ⟨E₁.symm.trans E₂, fun x hxF => ?_⟩
  -- A point of `F` and its image lie in the limit relation.
  have hin : (x.1, h₀ x.1) ∈ Rinf := by
    refine mem_iInter.mpr fun n => ?_
    have hx : x.1 ∈ ⋃ q ∈ S n, closedInner q.1 := by
      rw [(hP n).cov]
      exact x.2
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
    have hxq1 : x.1 ∈ q.1 := (hP n).top q hq ⟨hxq, hxF⟩
    have h1 := (hP n).bd q hq |>.1 hxq1
    rw [(hP n).ext hxF] at h1
    exact mem_iUnion₂.mpr ⟨q, hq, hxq, Or.inr h1⟩
  obtain ⟨z, hz⟩ := hπ₁b.2 x
  have hzs : E₁.symm x = z := by
    apply E₁.injective
    rw [E₁.apply_symm_apply]
    exact hz.symm
  change (E₂ (E₁.symm x)).1 = h₀ x.1
  rw [hzs]
  have h1 : z.1.1 = x.1 := congrArg Subtype.val hz
  have h2 : (z.1.1, z.1.2) ∈ Rinf := z.2
  rw [h1] at h2
  exact huniq h2 hin

end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/Schoenflies.lean line 34
namespace OMA.PlanarSchoenfliesSource

open Set Topology Metric Complex

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
end

end A3ControlledPlanarChild

namespace A3ControlledPlanarChild
section
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric Complex
/-- If open sets `O, I` split the complement of `G`, and `O` is bounded and not empty, then they are
the two parts of the complement. -/
theorem IsJordanParts.eq_of_cover {G : Set ℂ} (J : IsJordanParts G) {O I : Set ℂ} (hO : IsOpen O)
    (hI : IsOpen I) (hdis : Disjoint O I) (hcov : O ∪ I = Gᶜ) (hne : O.Nonempty)
    (hb : Bornology.IsBounded O) : inner G = O ∧ outer G = I := by
  have hsplit : ∀ {C : Set ℂ}, IsPreconnected C → C ⊆ Gᶜ → C ⊆ O ∨ C ⊆ I := by
    intro C hC hsub
    have hsub' : C ⊆ O ∪ I := hcov ▸ hsub
    by_cases hemp : (C ∩ O).Nonempty
    · exact Or.inl (hC.subset_left_of_subset_union hO hI hdis hsub' hemp)
    · right
      exact fun z hz => (hsub' hz).resolve_left fun h => hemp ⟨z, hz, h⟩
  have houter : outer G ⊆ I := by
    rcases hsplit J.isConnected_outer.isPreconnected J.outer_subset_compl with h | h
    · exact absurd (hb.subset h) J.not_isBounded_outer
    · exact h
  have hinner : inner G ⊆ O := by
    rcases hsplit J.isConnected_inner.isPreconnected J.inner_subset_compl with h | h
    · exact h
    · exfalso
      obtain ⟨z, hz⟩ := hne
      have hz' : z ∈ Gᶜ := hcov ▸ Or.inl hz
      rw [← J.union_eq] at hz'
      rcases hz' with h' | h'
      · exact Set.disjoint_left.mp hdis hz (h h')
      · exact Set.disjoint_left.mp hdis hz (houter h')
  constructor
  · refine Subset.antisymm hinner fun z hz => ?_
    have hz' : z ∈ Gᶜ := hcov ▸ Or.inl hz
    rw [← J.union_eq] at hz'
    exact hz'.resolve_right fun h => Set.disjoint_left.mp hdis hz (houter h)
  · refine Subset.antisymm houter fun z hz => ?_
    have hz' : z ∈ Gᶜ := hcov ▸ Or.inr hz
    rw [← J.union_eq] at hz'
    exact hz'.resolve_left fun h => Set.disjoint_left.mp hdis (hinner h) hz

/-- The unit circle of `ℂ` as an `O`-arc. -/
theorem oArc_sphere : Nonempty (Circle ≃ₜ sphere (0 : ℂ) 1) := by
  have hemb : IsEmbedding fun w : Circle => (w : ℂ) := IsEmbedding.subtypeVal
  have hr : range (fun w : Circle => (w : ℂ)) = sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact mem_sphere_zero_iff_norm.mpr (Circle.norm_coe w)
    · intro hz
      exact ⟨⟨z, hz⟩, rfl⟩
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

theorem inner_sphere : inner (sphere (0 : ℂ) 1) = ball 0 1 := by
  obtain ⟨φ⟩ := oArc_sphere
  refine ((isJordanParts φ).eq_of_cover (I := (closedBall 0 1)ᶜ) isOpen_ball
    isClosed_closedBall.isOpen_compl ?_ ?_ ⟨0, by simp⟩ isBounded_ball).1
  · exact Set.disjoint_left.mpr fun z h1 h2 => h2 (ball_subset_closedBall h1)
  · ext z
    simp only [mem_union, mem_ball_zero_iff, mem_compl_iff, mem_closedBall_zero_iff,
      mem_sphere_zero_iff_norm]
    constructor
    · rintro (h | h) <;> intro h' <;> linarith
    · intro h
      rcases lt_trichotomy ‖z‖ 1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact absurd h1 h
      · exact Or.inr (not_le.mpr h1)

theorem closedInner_sphere : closedInner (sphere (0 : ℂ) 1) = closedBall 0 1 := by
  rw [closedInner, inner_sphere, ball_union_sphere]

/-- A push of the closed disc that fixes the circle and takes the centre to a given point. -/
theorem exists_disc_push {c : ℂ} (hc : ‖c‖ < 1) :
    ∃ θ : ℂ → ℂ, Continuous θ ∧ BijOn θ (closedBall 0 1) (closedBall 0 1) ∧ θ 0 = c ∧
      ∀ z ∈ sphere (0 : ℂ) 1, θ z = z := by
  let θ : ℂ → ℂ := fun z => z + ((1 - ‖z‖ : ℝ) : ℂ) * c
  have hθc : Continuous θ := by fun_prop
  have hnorm : ∀ z, ‖z‖ ≤ 1 → ‖θ z‖ ≤ ‖z‖ + (1 - ‖z‖) * ‖c‖ := fun z hz => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hinj : InjOn θ univ := by
    intro z _ z' _ h
    by_contra hne
    have h1 : z - z' = ((‖z‖ - ‖z'‖ : ℝ) : ℂ) * c := by
      have : z + ((1 - ‖z‖ : ℝ) : ℂ) * c = z' + ((1 - ‖z'‖ : ℝ) : ℂ) * c := h
      push_cast at this ⊢
      linear_combination this
    have h2 : ‖z - z'‖ = |‖z‖ - ‖z'‖| * ‖c‖ := by
      rw [h1, norm_mul, norm_real, Real.norm_eq_abs]
    have h3 : |‖z‖ - ‖z'‖| ≤ ‖z - z'‖ := abs_norm_sub_norm_le z z'
    have h4 : 0 < ‖z - z'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h5 : |‖z‖ - ‖z'‖| * ‖c‖ ≤ ‖z - z'‖ * ‖c‖ :=
      mul_le_mul_of_nonneg_right h3 (norm_nonneg c)
    nlinarith
  have hfix : ∀ z ∈ sphere (0 : ℂ) 1, θ z = z := fun z hz => by
    have : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    simp [θ, this]
  have hmaps : MapsTo θ (closedBall 0 1) (closedBall 0 1) := by
    intro z hz
    have hz' := mem_closedBall_zero_iff.mp hz
    refine mem_closedBall_zero_iff.mpr ((hnorm z hz').trans ?_)
    nlinarith [norm_nonneg c]
  have hopen : MapsTo θ (ball 0 1) (ball 0 1) := by
    intro z hz
    have hz' := mem_ball_zero_iff.mp hz
    refine mem_ball_zero_iff.mpr (lt_of_le_of_lt (hnorm z hz'.le) ?_)
    nlinarith [norm_nonneg c]
  have hzero : θ 0 = c := by simp [θ]
  refine ⟨θ, hθc, ⟨hmaps, hinj.mono (subset_univ _), ?_⟩, hzero, hfix⟩
  have hU : IsOpen (θ '' ball 0 1) :=
    isOpen_image_of_injOn isOpen_ball hθc.continuousOn (hinj.mono (subset_univ _))
  have hclosed : IsClosed (θ '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image hθc).isClosed
  have hball : ball (0 : ℂ) 1 ⊆ θ '' ball 0 1 := by
    refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset hU
      ⟨c, mem_ball_zero_iff.mpr hc, 0, by simp, hzero⟩ ?_
    rintro y ⟨hy1, hy2⟩
    have hy3 : y ∈ θ '' closedBall 0 1 :=
      hclosed.closure_subset_iff.mpr (image_mono ball_subset_closedBall) hy1
    obtain ⟨z, hz, rfl⟩ := hy3
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with h | h
    · exact ⟨z, mem_ball_zero_iff.mpr h, rfl⟩
    · have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr h
      rw [hfix z hzs] at hy2
      exact absurd h (mem_ball_zero_iff.mp hy2).ne
  intro y hy
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hy) with h | h
  · obtain ⟨z, hz, rfl⟩ := hball (mem_ball_zero_iff.mpr h)
    exact ⟨z, ball_subset_closedBall hz, rfl⟩
  · exact ⟨y, hy, hfix y (mem_sphere_zero_iff_norm.mpr h)⟩

/-- A homeomorphism of subsets is given by a pair of functions on the plane. -/
theorem exists_bdMatch {A B : Set ℂ} (e : A ≃ₜ B) :
    ∃ h k : ℂ → ℂ, BdMatch A B h k ∧ ∀ x : A, h x.1 = (e x).1 := by
  classical
  let h : ℂ → ℂ := fun z => if hz : z ∈ A then (e ⟨z, hz⟩).1 else 0
  let k : ℂ → ℂ := fun z => if hz : z ∈ B then (e.symm ⟨z, hz⟩).1 else 0
  have hv : ∀ x : A, h x.1 = (e x).1 := fun x => by simp [h]
  have kv : ∀ x : B, k x.1 = (e.symm x).1 := fun x => by simp [k]
  refine ⟨h, k, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hv⟩
  · intro z hz
    rw [hv ⟨z, hz⟩]
    exact (e _).2
  · intro z hz
    rw [kv ⟨z, hz⟩]
    exact (e.symm _).2
  · intro z hz
    show k (h z) = z
    rw [hv ⟨z, hz⟩, kv]
    simp
  · intro z hz
    show h (k z) = z
    rw [kv ⟨z, hz⟩, hv]
    simp
  · rw [continuousOn_iff_continuous_domRestrict]
    have : A.domRestrict h = fun x => (e x).1 := funext hv
    rw [this]
    exact continuous_subtype_val.comp e.continuous
  · rw [continuousOn_iff_continuous_domRestrict]
    have : B.domRestrict k = fun x => (e.symm x).1 := funext kv
    rw [this]
    exact continuous_subtype_val.comp e.symm.continuous

/-- `exists_homeomorph_closedInner` in terms of functions on the plane. -/
theorem exists_extension {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀) :
    ∃ ψ : ℂ → ℂ, ContinuousOn ψ (closedInner F) ∧ BijOn ψ (closedInner F) (closedInner F') ∧
      EqOn ψ h₀ F := by
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_closedInner hF hF' m
  obtain ⟨ψ, χ, ⟨h1, h2, h3, h4, h5, -⟩, hv⟩ := exists_bdMatch Ψ
  have hsub : F ⊆ closedInner F := subset_union_right
  refine ⟨ψ, h5, ⟨h1, h3.injOn, h4.surjOn h2⟩, fun z hz => ?_⟩
  rw [hv ⟨z, hsub hz⟩]
  exact hΨ ⟨z, hsub hz⟩ hz

/-- The inversion about `a`, as a bijection of the plane that exchanges `a` and `0`. -/
noncomputable def invAt (a z : ℂ) : ℂ := a + z⁻¹

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric Complex
theorem invAt_eq_iff {a z w : ℂ} : invAt a w = z ↔ w = (z - a)⁻¹ := by
  simp only [invAt]
  constructor
  · rintro rfl
    simp
  · rintro rfl
    simp

theorem invAt_invAt {a z : ℂ} : invAt a (z - a)⁻¹ = z := invAt_eq_iff.mpr rfl

theorem invAt_injective (a : ℂ) : Function.Injective (invAt a) := by
  intro w w' h
  have := invAt_eq_iff.mp h
  simpa [invAt] using this

theorem invAt_zero (a : ℂ) : invAt a 0 = a := by simp [invAt]

theorem continuousOn_invAt (a : ℂ) {A : Set ℂ} (hA : (0 : ℂ) ∉ A) :
    ContinuousOn (invAt a) A :=
  continuousOn_const.add (continuousOn_id.inv₀ fun _ hz h => hA (h ▸ hz))

/-- The image of a curve under inversion about a point off it. -/
theorem oArc_preimage_invAt {F : Set ℂ} (φ : Circle ≃ₜ F) {a : ℂ} (ha : a ∉ F) :
    Nonempty (Circle ≃ₜ invAt a ⁻¹' F) := by
  let f : Circle → ℂ := fun w => ((φ w).1 - a)⁻¹
  have hne : ∀ w, (φ w).1 - a ≠ 0 := fun w h => ha (sub_eq_zero.mp h ▸ (φ w).2)
  have hc : Continuous f :=
    ((continuous_subtype_val.comp φ.continuous).sub continuous_const).inv₀ hne
  have hi : Function.Injective f := by
    intro w w' h
    have h1 : (φ w).1 - a = (φ w').1 - a := inv_injective h
    exact φ.injective (Subtype.ext (sub_left_inj.mp h1))
  have hr : range f = invAt a ⁻¹' F := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      change invAt a _ ∈ F
      rw [invAt_invAt]
      exact (φ v).2
    · intro hw
      obtain ⟨v, hv⟩ := φ.surjective ⟨_, hw⟩
      refine ⟨v, ?_⟩
      change ((φ v).1 - a)⁻¹ = w
      rw [hv]
      exact (invAt_eq_iff.mp rfl).symm
  exact ⟨(hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-- Inversion about a point of the inside exchanges the two sides of a curve. -/
theorem inner_preimage_invAt {F : Set ℂ} (φ : Circle ≃ₜ F) {a : ℂ} (ha : a ∈ inner F) :
    inner (invAt a ⁻¹' F) = invAt a ⁻¹' outer F ∪ {0} := by
  have J := isJordanParts φ
  have haF : a ∉ F := J.inner_subset_compl ha
  obtain ⟨φ'⟩ := oArc_preimage_invAt φ haF
  have J' := isJordanParts φ'
  have hdisj : ∀ {z}, z ∈ inner F → z ∉ outer F := fun h h' => Set.disjoint_left.mp J.disjoint h h'
  have hsplit : ∀ {z}, z ∉ F → z ∈ inner F ∨ z ∈ outer F := fun {z} hz => by
    have : z ∈ Fᶜ := hz
    rwa [← J.union_eq] at this
  have hopen : ∀ {U : Set ℂ}, IsOpen U → IsOpen ((invAt a ⁻¹' U) \ {0}) := by
    intro U hU
    have h1 := (continuousOn_invAt a (A := {0}ᶜ) (by simp)).isOpen_inter_preimage
      isOpen_compl_singleton hU
    have h2 : {0}ᶜ ∩ invAt a ⁻¹' U = (invAt a ⁻¹' U) \ {0} := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, mem_sdiff]
      tauto
    rwa [h2] at h1
  have hd : ∀ w : ℂ, dist (invAt a w) a = ‖w‖⁻¹ := fun w => by
    rw [dist_eq_norm, invAt, add_sub_cancel_left, norm_inv]
  obtain ⟨R₀, hR₀⟩ := J.isCompact_closure_inner.isBounded.subset_closedBall a
  have hR : 0 < max R₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set R := max R₀ 1 with hRdef
  have hfar : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 / R → invAt a w ∈ outer F := by
    intro w hw hwR
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have h1 : ‖w‖ * ‖w‖⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    have h2 : ‖w‖ * R < 1 := (lt_div_iff₀ hR).mp hwR
    have h3 : R < ‖w‖⁻¹ := by
      by_contra hn
      have := mul_le_mul_of_nonneg_left (not_lt.mp hn) hpos.le
      linarith
    have h4 : invAt a w ∉ inner F ∪ F := fun hin => by
      have h5 := hR₀ hin
      rw [mem_closedBall, hd] at h5
      exact absurd (h5.trans (le_max_left _ _)) (not_le.mpr h3)
    exact (hsplit fun h => h4 (Or.inr h)).resolve_left fun h => h4 (Or.inl h)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp J.isOpen_inner a ha
  have hOopen : IsOpen (invAt a ⁻¹' outer F ∪ {0}) := by
    have heq : invAt a ⁻¹' outer F ∪ {0} = (invAt a ⁻¹' outer F \ {0}) ∪ ball 0 (1 / R) := by
      ext w
      by_cases hw : w = 0
      · subst hw
        simp [hR]
      · have h1 := hfar w hw
        simp only [mem_union, mem_preimage, mem_singleton_iff, hw, or_false, mem_sdiff,
          not_false_eq_true, and_true, mem_ball_zero_iff]
        tauto
    rw [heq]
    exact (hopen J.isOpen_outer).union isOpen_ball
  refine (J'.eq_of_cover (I := invAt a ⁻¹' inner F \ {0}) hOopen (hopen J.isOpen_inner) ?_ ?_
    ⟨0, Or.inr rfl⟩ ?_).1
  · refine Set.disjoint_left.mpr ?_
    rintro w (h1 | h1) ⟨h2, h3⟩
    · exact hdisj h2 h1
    · exact h3 h1
  · ext w
    constructor
    · rintro ((h1 | h1) | ⟨h1, -⟩)
      · exact fun h => J.outer_subset_compl h1 h
      · rw [mem_singleton_iff.mp h1]
        change invAt a 0 ∉ F
        rwa [invAt_zero]
      · exact fun h => J.inner_subset_compl h1 h
    · intro hw
      by_cases h0 : w = 0
      · exact Or.inl (Or.inr h0)
      · rcases hsplit hw with h | h
        · exact Or.inr ⟨h, h0⟩
        · exact Or.inl (Or.inl h)
  · refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1 / δ)).subset ?_
    rintro w (h1 | h1)
    · by_cases h0 : w = 0
      · subst h0
        simp [hδ.le]
      · rw [mem_closedBall_zero_iff, le_div_iff₀ hδ]
        have hpos : 0 < ‖w‖ := norm_pos_iff.mpr h0
        have h2 : ‖w‖ * ‖w‖⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
        have h3 : δ ≤ ‖w‖⁻¹ := by
          by_contra hn
          have h4 : invAt a w ∈ ball a δ := by
            rw [mem_ball, hd]
            exact not_le.mp hn
          exact hdisj (hball h4) h1
        have := mul_le_mul_of_nonneg_left h3 hpos.le
        linarith
    · rw [mem_singleton_iff.mp h1]
      simp [hδ.le]

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
/- Role-private prerequisite from upstream proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean, exact blob c161a2c392486ef9cc948487eb6690c15b2fe1b6. The bounded-domain and sphere results below are existing work, not new research claims. All original source and attribution comments in this part are retained. -/
namespace CreditedExistingPlaneBoundaryExtension
-- Credit: @bigdegenenergy
-- Planar arc lemmas adapted from the Apache-2.0 proof of mo-509638 by @magician-blue.
-- Adapted the complex-plane extension from the local mo-375198 proof to Euclidean coordinates.
-- The proof incorporates PaperLib by Google DeepMind and contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean

noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric Complex
/-- **Extension to the plane.** A homeomorphism from the unit circle of `ℂ` onto an `O`-arc extends
to a homeomorphism of `ℂ`. See the module docstring for the route. -/
theorem exists_homeomorph_of_bdMatch {F : Set ℂ} (hF : Nonempty (Circle ≃ₜ F)) {h₀ k₀ : ℂ → ℂ}
    (m : BdMatch (sphere 0 1) F h₀ k₀) : ∃ G : ℂ ≃ₜ ℂ, EqOn G h₀ (sphere 0 1) := by
  classical
  obtain ⟨φ⟩ := id hF
  have J := isJordanParts φ
  obtain ⟨a, ha⟩ := J.isConnected_inner.nonempty
  have haF : a ∉ F := J.inner_subset_compl ha
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := id m
  obtain ⟨ψ, ψc, ψb, ψe⟩ := exists_extension oArc_sphere hF m
  rw [closedInner_sphere] at ψc ψb
  set Fs := invAt a ⁻¹' F with hFs
  have h0F : (0 : ℂ) ∉ Fs := by
    change invAt a 0 ∉ F
    rwa [invAt_zero]
  have hs : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z⁻¹ ∈ sphere (0 : ℂ) 1 := fun {z} hz => by
    rw [mem_sphere_zero_iff_norm] at hz ⊢
    rw [norm_inv, hz, inv_one]
  have hs0 : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z ≠ 0 := fun {z} hz h => by
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz
    exact zero_ne_one hz
  let hs' : ℂ → ℂ := fun z => (h₀ z⁻¹ - a)⁻¹
  let ks' : ℂ → ℂ := fun w => (k₀ (invAt a w))⁻¹
  have hmem : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → invAt a (hs' z) = h₀ z⁻¹ := fun _ => invAt_invAt
  have hc1 : ContinuousOn (fun z : ℂ => h₀ z⁻¹) (sphere 0 1) :=
    m5.comp (continuousOn_id.inv₀ fun z hz => hs0 hz) fun z hz => hs hz
  have ms : BdMatch (sphere 0 1) Fs hs' ks' := by
    refine ⟨fun z hz => ?_, fun w hw => hs (m2 hw), fun z hz => ?_, fun w hw => ?_, ?_, ?_⟩
    · change invAt a (hs' z) ∈ F
      rw [hmem hz]
      exact m1 (hs hz)
    · show ks' (hs' z) = z
      simp only [ks']
      rw [hmem hz, m3 (hs hz), inv_inv]
    · show hs' (ks' w) = w
      simp only [hs', ks']
      rw [inv_inv, m4 hw]
      exact (invAt_eq_iff.mp rfl).symm
    · exact (hc1.sub continuousOn_const).inv₀ fun z hz h =>
        haF (by
          have h' : h₀ z⁻¹ = a := sub_eq_zero.mp h
          rw [← h']
          exact m1 (hs hz))
    · exact (m6.comp (continuousOn_invAt a h0F) fun w hw => hw).inv₀ fun w hw => hs0 (m2 hw)
  have hFs' := oArc_preimage_invAt φ haF
  obtain ⟨ψ', ψ'c, ψ'b, ψ'e⟩ := exists_extension oArc_sphere hFs' ms
  rw [closedInner_sphere] at ψ'c ψ'b
  obtain ⟨φ'⟩ := id hFs'
  have hin : inner Fs = invAt a ⁻¹' outer F ∪ {0} := inner_preimage_invAt φ ha
  have h0in : (0 : ℂ) ∈ closedInner Fs := Or.inl (hin ▸ Or.inr rfl)
  obtain ⟨c, hc, hc0⟩ := ψ'b.2.2 h0in
  have hclt : ‖c‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hc) fun h => h0F ?_
    have hcs : c ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr h
    rw [← hc0, ψ'e hcs]
    exact ms.1 hcs
  obtain ⟨θ, θc, θb, θ0, θe⟩ := exists_disc_push hclt
  let χ : ℂ → ℂ := ψ' ∘ θ
  have χc : ContinuousOn χ (closedBall 0 1) := ψ'c.comp θc.continuousOn θb.1
  have χb : BijOn χ (closedBall 0 1) (closedInner Fs) := ψ'b.comp θb
  have χ0 : χ 0 = 0 := by
    change ψ' (θ 0) = 0
    rw [θ0, hc0]
  have χe : EqOn χ hs' (sphere 0 1) := fun z hz => by
    change ψ' (θ z) = hs' z
    rw [θe z hz, ψ'e hz]
  have hinv : ∀ {z : ℂ}, 1 ≤ ‖z‖ → z⁻¹ ∈ closedBall (0 : ℂ) 1 ∧ z⁻¹ ≠ 0 := fun {z} hz => by
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hz)
    refine ⟨?_, inv_ne_zero hz0⟩
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_le_one_of_one_le₀ hz
  have h00 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hχne : ∀ {v : ℂ}, v ∈ closedBall (0 : ℂ) 1 → v ≠ 0 → χ v ≠ 0 := fun hv hv0 h =>
    hv0 (χb.2.1 hv h00 (h.trans χ0.symm))
  have hχF : ∀ {v : ℂ}, v ∈ closedBall (0 : ℂ) 1 → χ v ∈ Fs → v ∈ sphere (0 : ℂ) 1 := by
    intro v hv hvF
    have hk : ks' (χ v) ∈ sphere (0 : ℂ) 1 := ms.2.1 hvF
    have h1 : χ (ks' (χ v)) = χ v := by
      rw [χe hk]
      exact ms.2.2.2.1 hvF
    have h2 := χb.2.1 (sphere_subset_closedBall hk) hv h1
    rwa [h2] at hk
  have hout : ∀ {z : ℂ}, 1 < ‖z‖ → invAt a (χ z⁻¹) ∈ outer F := by
    intro z hz
    obtain ⟨hv, hv0⟩ := hinv hz.le
    have hvs : z⁻¹ ∉ sphere (0 : ℂ) 1 := fun h => by
      rw [mem_sphere_zero_iff_norm, norm_inv] at h
      have := inv_lt_one_of_one_lt₀ hz
      linarith
    rcases χb.1 hv with h | h
    · rw [hin] at h
      exact h.resolve_right (hχne hv hv0)
    · exact absurd (hχF hv h) hvs
  let G : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then ψ z else invAt a (χ z⁻¹)
  have Gin : ∀ {z : ℂ}, ‖z‖ ≤ 1 → G z = ψ z := fun {z} hz => by simp only [G, hz, ite_true]
  have Gout : ∀ {z : ℂ}, 1 < ‖z‖ → G z = invAt a (χ z⁻¹) := fun {z} hz => by
    simp only [G, not_le.mpr hz, ite_false]
  have hGe : EqOn G h₀ (sphere 0 1) := fun z hz => by
    rw [Gin (mem_sphere_zero_iff_norm.mp hz).le]
    exact ψe hz
  have hagree : ∀ {z : ℂ}, 1 ≤ ‖z‖ → G z = invAt a (χ z⁻¹) := by
    intro z hz
    rcases lt_or_eq_of_le hz with h | h
    · exact Gout h
    · have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr h.symm
      rw [hGe hzs, χe (hs hzs), hmem (hs hzs), inv_inv]
  have Gc : Continuous G := by
    have hc1 : ContinuousOn G (closedBall 0 1) :=
      ψc.congr fun z hz => Gin (mem_closedBall_zero_iff.mp hz)
    have hc2 : ContinuousOn G {z : ℂ | 1 ≤ ‖z‖} := by
      refine ContinuousOn.congr ?_ fun z hz => hagree hz
      have hi : ContinuousOn (fun z : ℂ => z⁻¹) {z : ℂ | 1 ≤ ‖z‖} :=
        continuousOn_id.inv₀ fun z hz => norm_pos_iff.mp (lt_of_lt_of_le one_pos hz)
      have hχi : ContinuousOn (fun z : ℂ => χ z⁻¹) {z : ℂ | 1 ≤ ‖z‖} :=
        χc.comp hi fun z hz => (hinv hz).1
      exact (continuousOn_invAt a (A := {0}ᶜ) (by simp)).comp hχi fun z hz =>
        hχne (hinv hz).1 (hinv hz).2
    have hcl : IsClosed {z : ℂ | 1 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
    have hun := hc1.union_of_isClosed hc2 isClosed_closedBall hcl
    have hu : closedBall (0 : ℂ) 1 ∪ {z : ℂ | 1 ≤ ‖z‖} = univ := by
      ext z
      simp only [mem_union, mem_closedBall_zero_iff, mem_ofPred_eq, mem_univ, iff_true]
      exact le_total _ _
    rwa [hu, continuousOn_univ] at hun
  have hdisj : ∀ {z}, z ∈ closedInner F → z ∉ outer F := by
    rintro z (h | h) h'
    · exact Set.disjoint_left.mp J.disjoint h h'
    · exact J.outer_subset_compl h' h
  have Gi : Function.Injective G := by
    intro z z' he
    rcases le_or_gt ‖z‖ 1 with h1 | h1 <;> rcases le_or_gt ‖z'‖ 1 with h2 | h2
    · rw [Gin h1, Gin h2] at he
      exact ψb.2.1 (mem_closedBall_zero_iff.mpr h1) (mem_closedBall_zero_iff.mpr h2) he
    · rw [Gin h1, Gout h2] at he
      exact absurd (hout h2) (he ▸ hdisj (ψb.1 (mem_closedBall_zero_iff.mpr h1)))
    · rw [Gout h1, Gin h2] at he
      exact absurd (hout h1) (he.symm ▸ hdisj (ψb.1 (mem_closedBall_zero_iff.mpr h2)))
    · rw [Gout h1, Gout h2] at he
      have h3 := χb.2.1 (hinv h1.le).1 (hinv h2.le).1 (invAt_injective a he)
      exact inv_injective h3
  have Gs : Function.Surjective G := by
    intro y
    by_cases hy : y ∈ closedInner F
    · obtain ⟨z, hz, rfl⟩ := ψb.2.2 hy
      exact ⟨z, Gin (mem_closedBall_zero_iff.mp hz)⟩
    have hyF : y ∉ F := fun h => hy (Or.inr h)
    have hyo : y ∈ outer F := by
      have : y ∈ Fᶜ := hyF
      rw [← J.union_eq] at this
      exact this.resolve_left fun h => hy (Or.inl h)
    let w := (y - a)⁻¹
    have hwy : invAt a w = y := invAt_invAt
    have hw : w ∈ closedInner Fs := Or.inl (by
      rw [hin]
      exact Or.inl (show invAt a w ∈ outer F by rwa [hwy]))
    obtain ⟨v, hv, hvw⟩ := χb.2.2 hw
    have hw0 : w ≠ 0 := fun h => by
      rw [h, invAt_zero] at hwy
      exact hdisj (Or.inl ha) (hwy ▸ hyo)
    have hv0 : v ≠ 0 := fun h => hw0 (by rw [← hvw, h, χ0])
    have hvs : v ∉ sphere (0 : ℂ) 1 := fun h => by
      have h1 : χ v ∈ Fs := by
        rw [χe h]
        exact ms.1 h
      rw [hvw] at h1
      exact hyF (hwy ▸ h1)
    have hvn : ‖v‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hv)
      fun h => hvs (mem_sphere_zero_iff_norm.mpr h)
    have hz : 1 < ‖v⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hv0)).mpr hvn
    refine ⟨v⁻¹, ?_⟩
    rw [Gout hz, inv_inv, hvw, hwy]
  have Go : IsOpenMap G := fun U hU =>
    isOpen_image_of_injOn hU Gc.continuousOn Gi.injOn
  exact ⟨(Equiv.ofBijective G ⟨Gi, Gs⟩).toHomeomorphOfContinuousOpen Gc Go, hGe⟩

end OMA.PlanarSchoenfliesSource
end
end CreditedExistingPlaneBoundaryExtension
end

section
open Set Metric Topology 
open CreditedExistingPlaneBoundaryExtension.OMA.PlanarSchoenfliesSource
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- Conversion of the authentic existing planar Schoenflies extension at
upstream c161a2c3 to the literal arbitrary marked-circle reading used here.
Credit for the qualitative extension: the original upstream authors, including
the cited PaperLib source. No smallness is supplied by this ingredient. -/
theorem faithful_circle_reads_have_an_exact_qualitative_whole_plane_extension_from_the_authenticated_planar_schoenflies_source
 (j:C(Circle,ℂ))(ji:Function.Injective j):∃A:ℂ≃ₜℂ,∀p:Circle,A p.val=j p:=by
 let cc:(↥(sphere (0:ℂ) 1))≃ₜCircle:={
   toFun:=fun z=>⟨z.val,z.property⟩
   invFun:=fun z=>⟨z.val,z.property⟩
   left_inv:=fun _=>rfl
   right_inv:=fun _=>rfl
   continuous_toFun:=continuous_subtype_val.subtype_mk _
   continuous_invFun:=continuous_subtype_val.subtype_mk _}
 let f:↥(sphere (0:ℂ) 1)→ℂ:=fun z=>j (cc z)
 have small:Topology.IsEmbedding f:=(j.continuous.isClosedEmbedding ji).isEmbedding.comp cc.isEmbedding
 let e:=small.toHomeomorph
 obtain ⟨base⟩:=oArc_sphere
 obtain ⟨h,_,hf,route⟩:=exists_bdMatch e
 obtain ⟨A,hA⟩:=exists_homeomorph_of_bdMatch ⟨base.trans e⟩ hf
 refine ⟨A,?_⟩;intro p
 let z:=cc.symm p
 have a:A z.val=f z:=(hA z.property).trans (route z)
 change A z.val=j p;rw [a];change j (cc (cc.symm p))=j p;rw [cc.apply_symm_apply]

/-- Every qualifying material disk really has all the compact parametrized
square fills, with exact cross-room contact tests at every label; there is
no sphere-extension oracle as an extra assumption. -/
theorem the_independent_true_fills_of_every_arbitrarily_crooked_rim_close_material_disk_give_one_quantitatively_small_simultaneous_atlas_with_exact_all_label_contacts
 (N:ℕ)(three:3≤N):∃d₀:ℝ,0<d₀ ∧ ∀δ:ℝ,0<δ→δ≤d₀→∀w:C(RawRoundDisk,ℂ),Function.Injective w→
 (∀p:RawRoundDisk,‖p.val‖=1→dist (w p) p.val≤δ) →
 let L:=2*Real.pi/N
 ∃α:ℤ→ℝ,StrictMono α ∧ (∀i,α (i+N)=α i+2*Real.pi) ∧
 let F(i:Fin N):=traced (fun s=>w (labelAt (α i.val) (α ((i.val:ℤ)+1)) s))
    (fun s=>point (1+2*δ) (sight ((i.val:ℝ)*L) (((((i.val:ℤ)+1):ℤ):ℝ)*L) s))
 ∃G:Fin N→C(↥squareDomain,ℂ),
 (∀i,Function.Injective (G i)) ∧ (∀i p,p.val∈squareRim→G i p=F i p.val) ∧
 (∀i p,dist (G i p) (Circle.exp ((i.val:ℝ)*L):ℂ)≤2*L+2*δ) ∧
 (∀i j,i≠j→∀p q,G i p=G j q ↔ p.val∈squareRim ∧ q.val∈squareRim ∧ F i p.val=F j q.val):=arbitrary_rim_close_disks_have_a_simultaneous_family_of_whole_parametrized_filled_camera_rooms_with_exact_all_label_contacts faithful_circle_reads_have_an_exact_qualitative_whole_plane_extension_from_the_authenticated_planar_schoenflies_source N three

end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- Single-chart rule for *every* coordinate and every global network
label, from only testing which points of a chart meet the network and
supplying one joint label per boundary point. No whole-cell inverse or
pairwise chart comparison; interiors need not be explicitly parametrized. -/
theorem faithful_whole_network_registration_promotes_pointwise_shared_rim_labels_to_exact_every_point_and_mark_equivalence
 {P L X Y:Type*}(D:Set P)(raw:L→X)(draw:L→Y)(rf:Function.Injective raw)(df:Function.Injective draw)
 (source:P→X)(target:P→Y)(hits:∀p∈D,∃l,source p=raw l ∧ target p=draw l)
 (sourceRim:∀p,source p∈range raw→p∈D)(targetRim:∀p,target p∈range draw→p∈D):
 ∀p l,source p=raw l ↔ target p=draw l:=by
 intro p l;constructor
 · intro h
   obtain ⟨k,s,t⟩:=hits p (sourceRim p ⟨l,h.symm⟩)
   exact t.trans (congrArg draw (rf (s.symm.trans h)))
 · intro h
   obtain ⟨k,s,t⟩:=hits p (targetRim p ⟨l,h.symm⟩)
   exact s.trans (congrArg raw (df (t.symm.trans h)))

/-- Two local maps genuinely share precisely the same identified points
when the only intersections lie in the two surveyed networks. This also
covers a central solid material cell, exterior cell, or curved square
cell incident across a whole crooked arc. -/
theorem exact_matching_on_the_measured_network_prevents_spurious_full_cell_contacts_in_either_coordinate_system
 {P Q L X Y:Type*}(raw:L→X)(draw:L→Y)(S:P→X)(T:P→Y)(S':Q→X)(T':Q→Y)
 (a:∀p l,S p=raw l ↔ T p=draw l)(b:∀q l,S' q=raw l ↔ T' q=draw l)
 (src:range S∩range S'⊆range raw)(obs:range T∩range T'⊆range draw):
 ∀p q,S p=S' q ↔ T p=T' q:=by
 intro p q;constructor
 · intro eq
   obtain ⟨l,h⟩:=src ⟨mem_range_self p,⟨q,eq.symm⟩⟩
   exact ((a p l).mp h.symm).trans ((b q l).mp (eq.symm.trans h.symm)).symm
 · intro eq
   obtain ⟨l,h⟩:=obs ⟨mem_range_self p,⟨q,eq.symm⟩⟩
   exact ((a p l).mpr h.symm).trans ((b q l).mpr (eq.symm.trans h.symm)).symm
end
end GenuineControlledDiskTaming.MeshCrosscut
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- No interior label of any actual warped source sector reads a point of
the original network, including *all other* open seams. The moving angular
coordinate at the common recovered radius stays strictly between two
consecutive registered integer positions, even at the periodic cut. -/
theorem an_actual_reference_cell_point_on_the_global_source_network_must_lie_on_its_foursided_raw_boundary
 (N:ℕ)(positive:0<N)(α β:ℤ→ℝ)(am:StrictMono α)(bm:StrictMono β)
 (ap:∀k,α (k+N)=α k+2*Real.pi)(bp:∀k,β (k+N)=β k+2*Real.pi)(R:ℝ)(wide:1<R)
 (i:ℤ)(p:ℝ×ℝ)(pm:p∈squareDomain):
 referenceSector (α i) (α (i+1)) (β i) (β (i+1)) R p∈range (readWholeReferenceNetwork N α β R)→p∈squareRim:=by
 rcases p with ⟨s,t⟩
 intro equal
 by_cases tl:t=0
 · exact ⟨pm.1,pm.2,Or.inl tl⟩
 by_cases tu:t=1
 · exact ⟨pm.1,pm.2,Or.inr (Or.inl tu)⟩
 by_cases sl:s=0
 · exact ⟨pm.1,pm.2,Or.inr (Or.inr (Or.inl sl))⟩
 by_cases su:s=1
 · exact ⟨pm.1,pm.2,Or.inr (Or.inr (Or.inr su))⟩
 have tt:t∈Ioo (0:ℝ) 1:=⟨lt_of_le_of_ne pm.2.1 (Ne.symm tl),lt_of_le_of_ne pm.2.2 tu⟩
 have ss:s∈Ioo (0:ℝ) 1:=⟨lt_of_le_of_ne pm.1.1 (Ne.symm sl),lt_of_le_of_ne pm.1.2 su⟩
 have low:1<radial 1 R t:=by simpa using radial_strict _ _ wide tt.1
 have high:radial 1 R t<R:=by simpa using radial_strict _ _ wide tt.2
 let x:=movingSourceAngle (α i) (α (i+1)) (β i) (β (i+1)) s t
 let γ(k:ℤ):=(1-t)*α k+t*β k
 have gm:StrictMono γ:=by intro k l kl;dsimp [γ];exact add_lt_add (mul_lt_mul_of_pos_left (am kl) (sub_pos.mpr tt.2)) (mul_lt_mul_of_pos_left (bm kl) tt.1)
 have gp(k:ℤ):γ (k+N)=γ k+2*Real.pi:=by dsimp [γ];rw [ap,bp];ring
 have gap:0<γ (i+1)-γ i:=sub_pos.mpr (gm (by omega))
 have lr:γ i<x ∧ x<γ (i+1):=by
   have e:x=γ i+s*(γ (i+1)-γ i):=by dsimp [x,γ,movingSourceAngle];ring
   rw [e];constructor
   · linarith only [mul_pos ss.1 gap]
   · nlinarith only [mul_pos (sub_pos.mpr ss.2) gap]
 have val:‖referenceSector (α i) (α (i+1)) (β i) (β (i+1)) R (s,t)‖=radial 1 R t:=point_norm _ _ (zero_lt_one.trans low).le
 obtain ⟨p|p|⟨k,u⟩,eq⟩:=equal
 · change p.val=_ at eq;have eh:=congrArg norm eq;rw [val] at eh;exact (low.not_ge (eh ▸ p.property)).elim
 · change p.val=_ at eq;have eh:=congrArg norm eq;rw [val] at eh;exact ((not_lt.mpr (eh ▸ p.property)) high).elim
 · have pu:0<radial 1 R u.val:=zero_lt_one.trans (by simpa using radial_strict _ _ wide u.property.1)
   obtain ⟨rp,aq⟩:=point_injective pu (zero_lt_one.trans low) eq
   have ut:u.val=t:=(radial_strict _ _ wide).injective rp
   change Circle.exp ((1-u.val)*α k.val+u.val*β k.val)=Circle.exp x at aq
   rw [ut] at aq
   obtain ⟨m,turn⟩:=Circle.exp_eq_exp.mp aq.symm
   have xEq:x=γ ((k.val:ℤ)+m*N):=turn.trans (marked_turns N positive γ gp k.val m).symm
   rw [xEq] at lr
   have a:=gm.lt_iff_lt.mp lr.1;have b:=gm.lt_iff_lt.mp lr.2;omega
end
end GenuineControlledDiskTaming.MeshCrosscut
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- Distinct *finite* sectors cannot be conflated by a different integral
lift, even at the periodic cut. Any source coincidence occurs on both true
square rims and can therefore be registered against the measured network. -/
theorem arbitrary_coincident_material_coordinates_in_two_distinct_reference_sectors_are_both_rim_marks
 (N:ℕ)(positive:0<N)(α β:ℤ→ℝ)(am:StrictMono α)(bm:StrictMono β)
 (ap:∀k,α (k+N)=α k+2*Real.pi)(bp:∀k,β (k+N)=β k+2*Real.pi)
 (R:ℝ)(wide:1<R)(i j:Fin N)(ij:i≠j)(p q:↥squareDomain)
 (eq:referenceSector (α i.val) (α ((i.val:ℤ)+1)) (β i.val) (β ((i.val:ℤ)+1)) R p.val=
      referenceSector (α j.val) (α ((j.val:ℤ)+1)) (β j.val) (β ((j.val:ℤ)+1)) R q.val):
 p.val∈squareRim ∧ q.val∈squareRim:=by
 obtain ⟨_,m,h⟩:=equal_reference_annulus_cell_points_force_the_same_two_dimensional_label_or_one_shared_radial_wall N positive α β am bm ap bp R wide i.val j.val p.val.1 p.val.2 q.val.1 q.val.2 p.property q.property eq
 rcases h with ⟨k,_⟩|⟨_,p1,q0⟩|⟨_,p0,q1⟩
 · have equi:=congrArg (periodIndex N positive) k
   rw [periodIndex_addWhole,periodIndex_canonical,periodIndex_canonical] at equi
   exact (ij equi.symm).elim
 · exact ⟨⟨p.property.1,p.property.2,Or.inr (Or.inr (Or.inr p1))⟩,⟨q.property.1,q.property.2,Or.inr (Or.inr (Or.inl q0))⟩⟩
 · exact ⟨⟨p.property.1,p.property.2,Or.inr (Or.inr (Or.inl p0))⟩,⟨q.property.1,q.property.2,Or.inr (Or.inr (Or.inr q1))⟩⟩
end
end GenuineControlledDiskTaming.MeshCrosscut
open Set Metric Topology 
open CreditedExistingPlaneBoundaryExtension.OMA.PlanarSchoenfliesSource
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- Two arbitrary material coordinates in independently installed full
squares are identified in the measured camera exactly when their genuine
reference-sector coordinates are already identical. It suffices to have
one common label per rim point and to classify which coordinates are on
the actual bounded complementary sides. -/
theorem full_observed_cell_to_cell_coordinates_match_both_ways_from_registered_rims_and_actual_bounded_jordan_contacts
 {I L:Type*}(F S:I→(ℝ×ℝ)→ℂ)(G:I→C(↥squareDomain,ℂ))(U:I→Set ℂ)(raw seen:L→ℂ)
 (inEach:∀i,Function.Injective (G i))(fills:∀i,range (G i)=closure (U i))
 (bd:∀i p,p.val∈squareRim→G i p=F i p.val)
 (targetContacts:∀i j,i≠j→closure (U i)∩closure (U j)=(F i '' squareRim)∩(F j '' squareRim))
 (sourceContacts:∀i j,i≠j→∀p q:↥squareDomain,S i p.val=S j q.val→p.val∈squareRim)
 (labels:∀i (p:↥squareDomain),∀l,S i p.val=raw l ↔ G i p=seen l)
 (eachRim:∀i (p:↥squareDomain),p.val∈squareRim→∃l,S i p.val=raw l):
 ∀i j,i≠j→∀p q:↥squareDomain,S i p.val=S j q.val ↔ G i p=G j q:=by
 intro i j ij p q;constructor
 · intro h
   obtain ⟨l,a⟩:=eachRim i p (sourceContacts i j ij p q h)
   exact ((labels i p l).mp a).trans ((labels j q l).mp (h.symm.trans a)).symm
 · intro h
   have x:G i p∈closure (U i)∩closure (U j):=⟨(fills i) ▸ mem_range_self p,h.symm ▸ ((fills j) ▸ mem_range_self q)⟩
   rw [targetContacts i j ij] at x
   obtain ⟨y,yr,ye⟩:=x.1
   let v:↥squareDomain:=⟨y,yr.1,yr.2.1⟩
   have vp:v=p:=(inEach i) ((bd i v yr).trans ye)
   obtain ⟨l,a⟩:=eachRim i p (vp ▸ yr)
   exact a.trans ((labels j q l).mpr (h.symm.trans ((labels i p l).mp a))).symm
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- Distortion *inside* the chosen parametrization of a chamber need not
be controlled. Its true reference and measured rooms already have the
required diameters, with mismatched inner/outer angular labels allowed. -/
theorem arbitrary_full_measured_cell_identifications_on_the_moving_source_annulus_are_uniformly_close_at_all_raw_positions
 (w g:C(RawRoundDisk,ℂ))(inside:InjOn g {p:RawRoundDisk|‖p.val‖<1})(d L a b c:ℝ)(non:0≤d)(lp:0<L)(ab:a≤b)
 (aa:|a-c|≤L/4)(bb:|b-(c+L)|≤L/4)(near:∀p:RawRoundDisk,‖p.val‖=1→dist (w p) p.val≤d)
 (matchRim:∀p:RawRoundDisk,‖p.val‖=1 →
   g p∈traced (fun s=>w (labelAt a b s)) (fun s=>point (1+2*d) (sight c (c+L) s)) '' squareRim):
 ∀p∈squareDomain,∀q:RawRoundDisk,dist (g q) (referenceSector a b c (c+L) (1+2*d) p)≤4*L+4*d:=by
 intro p hp q
 obtain ⟨s,t⟩:=p
 have fill:=every_genuine_topological_fill_of_a_small_measured_disk_mesh_chamber_stays_in_its_explicit_observer_room w g inside d L a b c non lp ab aa bb near matchRim (mem_range_self q)
 have ss:s∈Icc (0:ℝ) 1:=hp.1
 have tt:t∈Icc (0:ℝ) 1:=hp.2
 let x:=a+s*(b-a)
 let y:=c+s*L
 let θ:=movingSourceAngle a b c (c+L) s t
 have rx:a≤x:=by dsimp [x];linarith only [mul_nonneg ss.1 (sub_nonneg.mpr ab)]
 have rx':x≤b:=by dsimp [x];nlinarith only [mul_nonneg (sub_nonneg.mpr ss.2) (sub_nonneg.mpr ab)]
 have ry:c≤y:=by dsimp [y];linarith only [mul_nonneg ss.1 lp.le]
 have ry':y≤c+L:=by dsimp [y];nlinarith only [mul_nonneg (sub_nonneg.mpr ss.2) lp.le]
 let J:=Icc (c-2*L) (c+2*L)
 have jx:x∈J:=⟨by linarith [(abs_le.mp aa).1],by linarith [(abs_le.mp bb).2]⟩
 have jy:y∈J:=⟨by linarith,by linarith⟩
 have cc:Convex ℝ J:=convex_Icc _ _
 have mix:θ=(1-t)*x+t*y:=by dsimp [θ,movingSourceAngle,x,y];ring
 have jt:θ∈J:=by rw [mix];exact cc jx jy (sub_nonneg.mpr tt.2) tt.1 (show (1-t)+t=1 by ring)
 have qt:|θ-c|≤2*L:=abs_le.mpr ⟨by linarith only [jt.1],by linarith only [jt.2]⟩
 let ρ:=radial 1 (1+2*d) t
 have pos:0≤2*d*t:=mul_nonneg (mul_nonneg (by norm_num) non) tt.1
 have sm:2*d*t≤2*d:=by nlinarith only [mul_nonneg (mul_nonneg (by norm_num:0≤(2:ℝ)) non) (sub_nonneg.mpr tt.2)]
 have radialError:dist (point ρ (Circle.exp θ)) (Circle.exp θ:ℂ)=2*d*t:=by
   rw [dist_eq_norm];change ‖((ρ:ℝ):ℂ)*(Circle.exp θ:ℂ)-(Circle.exp θ:ℂ)‖=_
   rw [show ((ρ:ℝ):ℂ)*(Circle.exp θ:ℂ)-(Circle.exp θ:ℂ)=((2*d*t:ℝ):ℂ)*(Circle.exp θ:ℂ) by dsimp [ρ,radial];push_cast;ring,norm_mul,(Circle.exp θ).norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg pos]
 have bnd:dist (point ρ (Circle.exp θ)) (Circle.exp c:ℂ)≤2*L+2*d:=by
   linarith only [dist_triangle (point ρ (Circle.exp θ)) (Circle.exp θ:ℂ) (Circle.exp c:ℂ),radialError,observer_chord_le_angular_difference θ c,qt,sm]
 have h:=mem_closedBall.mp fill
 change dist (g q) (point ρ (Circle.exp θ))≤_
 linarith only [h,bnd,dist_triangle_right (g q) (point ρ (Circle.exp θ)) (Circle.exp c:ℂ)]
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
open CreditedExistingPlaneBoundaryExtension.OMA.PlanarSchoenfliesSource
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- All full-square contact labels with the complete physical network can
be reconstructed from the measured data, including the material and exterior
solids. The cellwise parametrizations can be chosen independently. -/
theorem inverse_wall_readings_for_all_points_of_every_genuine_filled_angular_cell_from_one_last_exit_survey
 (N:ℕ)(three:3≤N)(α β r:ℤ→ℝ)(am:StrictMono α)(bm:StrictMono β)
 (ap:∀k,α (k+N)=α k+2*Real.pi)(bp:∀k,β (k+N)=β k+2*Real.pi)(rr:∀k,r (k+N)=r k)
 (R:ℝ)(wide:1<R)(w:C(RawRoundDisk,ℂ))(wi:Function.Injective w)(size:∀p,‖w p‖<R)
 (pos:∀k,0<r k)(gap:∀k,r k<R)(hit:∀k,w ⟨Circle.exp (α k),(Circle.exp _).norm_coe.le⟩=point (r k) (Circle.exp (β k)))
 (endray:∀k t,r k<t→point t (Circle.exp (β k))∉range w):
 let F(i:Fin N):=traced (fun s=>w (labelAt (α i.val) (α ((i.val:ℤ)+1)) s))
    (fun s=>point R (sight (β i.val) (β ((i.val:ℤ)+1)) s))
 let ref(i:Fin N):=referenceSector (α i.val) (α ((i.val:ℤ)+1)) (β i.val) (β ((i.val:ℤ)+1)) R
 ∀(U V:Fin N→Set ℂ)(G:Fin N→C(↥squareDomain,ℂ)),
 (∀i,IsJordanSplit (F i '' squareRim) (U i) (V i))→(∀i,Bornology.IsBounded (U i))→
 (∀i p,p.val∈squareRim→G i p=F i p.val)→(∀i p,p.val∉squareRim→G i p∈U i)→
 ∀i p l,ref i p.val=readWholeReferenceNetwork N α β R l ↔ G i p=readWholePhysicalNetwork w (fun k:Fin N=>r k.val) (fun k:Fin N=>Circle.exp (β k.val)) R l:=by
 intro F ref U V G split bounded boundary interiors
 have positive:0<N:=by omega
 have rp:0<R:=zero_lt_one.trans wide
 let raw:=readWholeReferenceNetwork N α β R
 let obs:=readWholePhysicalNetwork w (fun k:Fin N=>r k.val) (fun k:Fin N=>Circle.exp (β k.val)) R
 have rf:Function.Injective raw:=faithful_single_network_calibration_of_the_original_unfilled_disk_exterior_and_all_warped_reference_wall_interiors N positive α β am bm ap bp R wide
 have normals:Function.Injective (fun k:Fin N=>Circle.exp (β k.val)):=identical_periodic_camera_sights_have_the_same_finite_direction_mark N positive β bm bp
 have ofa:Function.Injective obs:=one_global_mark_recovery_on_the_entire_material_outside_and_all_true_straight_open_crosscuts w wi _ _ R normals (fun i=>pos i.val) (fun i=>gap i.val) size (fun i=>endray i.val)
 have avoid:=no_open_filled_camera_room_can_meet_any_of_the_photographed_material_solid_exterior_observers_or_every_other_measured_wall N three α β r am bm ap bp rr R rp w wi size pos gap hit endray U V split bounded
 intro i
 apply faithful_whole_network_registration_promotes_pointwise_shared_rim_labels_to_exact_every_point_and_mark_equivalence {p:↥squareDomain | p.val∈squareRim} raw obs rf ofa (fun p=>ref i p.val) (G i)
 · intro p on
   obtain ⟨l,a,b⟩:=the_whole_labeled_circle_of_each_registering_square_has_one_physical_and_reference_network_label N positive α β r ap bp rr R rp w hit i.val p.val on
   exact ⟨l,a,(boundary i p on).trans b⟩
 · intro p;exact an_actual_reference_cell_point_on_the_global_source_network_must_lie_on_its_foursided_raw_boundary N positive α β am bm ap bp R wide i.val p.val p.property
 · intro p h;by_contra hp
   exact (Set.disjoint_left.mp (avoid i)) (interiors i p hp) h
end
end GenuineControlledDiskTaming.MeshCrosscut
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- No interior estimates for the chosen square filling. Every true
parameter, not just its four edges, matches the reference point to the
quantitative tolerance; even different parameter values may be compared. -/
theorem arbitrary_full_measured_square_with_exactly_registered_four_edges_stays_close_to_every_warped_reference_label
 (w:C(RawRoundDisk,ℂ))(G:C(↥squareDomain,ℂ))(gi:Function.Injective G)
 (δ L a b c:ℝ)(non:0≤δ)(lp:0<L)(ab:a≤b)(aa:|a-c|≤L/4)(bb:|b-(c+L)|≤L/4)
 (near:∀p:RawRoundDisk,‖p.val‖=1→dist (w p) p.val≤δ)
 (matchRim:∀p:↥squareDomain,p.val∈squareRim→G p=traced (fun s=>w (labelAt a b s)) (fun s=>point (1+2*δ) (sight c (c+L) s)) p.val):
 ∀p q:↥squareDomain,dist (G q) (referenceSector a b c (c+L) (1+2*δ) p.val)≤4*L+4*δ:=by
 obtain ⟨E,edge⟩:=whole_square_disk_calibration_knows_precisely_all_four_actual_sides
 let g:C(RawRoundDisk,ℂ):=⟨fun p=>G (E p),G.continuous.comp E.continuous⟩
 have inject:Function.Injective g:=gi.comp E.injective
 have rim:∀p:RawRoundDisk,‖p.val‖=1 → g p∈traced (fun s=>w (labelAt a b s)) (fun s=>point (1+2*δ) (sight c (c+L) s)) '' squareRim:=by
   intro p hp;have h:=(edge p).mpr hp;exact ⟨(E p).val,h,(matchRim (E p) h).symm⟩
 intro p q
 have h:=arbitrary_full_measured_cell_identifications_on_the_moving_source_annulus_are_uniformly_close_at_all_raw_positions w g inject.injOn δ L a b c non lp ab aa bb near rim p.val p.property (E.symm q)
 change dist (G (E (E.symm q))) _≤_ at h
 rwa [E.apply_symm_apply] at h
end
end GenuineControlledDiskTaming.MeshCrosscut
end

end A3ControlledPlanarChild

namespace A3ControlledPlanarChild
section
open Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- Seams may be closed and have no neighbourhood of their own inside a single
cell. Pasting over an actual locally finite closed cover still works. -/
theorem one_continuous_map_of_a_closed_locally_finite_spatial_cell_cover
 {X Y ι:Type*}[TopologicalSpace X][TopologicalSpace Y]
 (S:ι→Set X)(loc:LocallyFinite S)(cl:∀i,IsClosed (S i))(cover:⋃i,S i=univ)
 (f:∀i,C(S i,Y))(matchF:∀i j x (p:x∈S i)(q:x∈S j),f i ⟨x,p⟩=f j ⟨x,q⟩):
 ∃F:C(X,Y),∀i (x:S i),F x.val=f i x:=by
 classical
 let F:=Set.liftCover S (fun i=>⇑(f i)) matchF cover
 have agree(i:ι)(x:S i):F x.val=f i x:=Set.liftCover_coe x
 have c:Continuous F:=by
   apply loc.continuous cover cl
   intro i;apply continuousOn_iff_continuous_restrict.mpr
   exact (f i).continuous.congr (fun x=>(agree i x).symm)
 exact ⟨⟨F,c⟩,agree⟩

/-- Two separate physical closed cell decompositions can have wildly different
cell charts.  A common value on every seam in each direction pastes the local
homeomorphisms to one homeomorphism of the whole observer space. -/
theorem genuine_locally_finite_closed_cell_matches_paste_over_all_ambient_observers
 {X Y ι:Type*}[TopologicalSpace X][TopologicalSpace Y]
 (S:ι→Set X)(T:ι→Set Y)(ls:LocallyFinite S)(lt:LocallyFinite T)
 (cs:∀i,IsClosed (S i))(ct:∀i,IsClosed (T i))(as':⋃i,S i=univ)(at':⋃i,T i=univ)
 (e:∀i,S i≃ₜT i)
 (agree:∀i j x (p:x∈S i)(q:x∈S j),(e i ⟨x,p⟩).val=(e j ⟨x,q⟩).val)
 (back:∀i j y (p:y∈T i)(q:y∈T j),((e i).symm ⟨y,p⟩).val=((e j).symm ⟨y,q⟩).val):
 ∃H:X≃ₜY,∀i (x:S i),H x.val=(e i x).val:=by
 let f(i:ι):C(S i,Y):=⟨fun x=>(e i x).val,continuous_subtype_val.comp (e i).continuous⟩
 let b(i:ι):C(T i,X):=⟨fun y=>((e i).symm y).val,continuous_subtype_val.comp (e i).symm.continuous⟩
 obtain ⟨F,fw⟩:=one_continuous_map_of_a_closed_locally_finite_spatial_cell_cover S ls cs as' f agree
 obtain ⟨B,bw⟩:=one_continuous_map_of_a_closed_locally_finite_spatial_cell_cover T lt ct at' b back
 have left(x:X):B (F x)=x:=by
   obtain ⟨i,p⟩:=iUnion_eq_univ_iff.mp as' x
   rw [fw i (⟨x,p⟩:S i)]
   change B (e i ⟨x,p⟩).val=x;rw [bw i];change ((e i).symm (e i ⟨x,p⟩)).val=x
   simp
 have right(y:Y):F (B y)=y:=by
   obtain ⟨i,p⟩:=iUnion_eq_univ_iff.mp at' y
   rw [bw i (⟨y,p⟩:T i)]
   change F ((e i).symm ⟨y,p⟩).val=y;rw [fw i];change (e i ((e i).symm ⟨y,p⟩)).val=y
   simp
 let H:X≃ₜY:={toFun:=F,invFun:=B,left_inv:=left,right_inv:=right,continuous_toFun:=F.continuous,continuous_invFun:=B.continuous}
 exact ⟨H,fw⟩
end
end GenuineControlledDiskTaming
open OMA.S_mo_395834 Set Metric Topology 
namespace GenuineControlledDiskTaming
noncomputable section

/-- An elementary topological degree step for a one-sided photograph
assembly. No inverse, open range, coverage, or properness certificate
for the output photograph is required. -/
theorem every_uniformly_bounded_displacement_continuous_map_of_the_whole_real_observation_plane_covers_every_observer
 (F:C(ℂ,ℂ))(B:ℝ)(non:0≤B)(bd:∀z,dist (F z) z≤B):Function.Surjective F:=by
 intro w
 let L:=Complex.orthonormalBasisOneI.repr
 let T:Plane→Plane:=fun x=>L (F (L.symm x)-w)
 have ct:Continuous T:=L.continuous.comp ((F.continuous.comp L.symm.continuous).sub continuous_const)
 have bound(x:Plane):dist (T x) x<B+‖w‖+1:=by
   let u:=L.symm x;have ex:L u=x:=L.apply_symm_apply x
   calc dist (T x) x = dist (F u-w) u:=by
          change dist (L (F u-w)) x=_;rw [←ex,L.dist_map]
        _ ≤ dist (F u-w) (F u)+dist (F u) u:=dist_triangle _ _ _
        _ < B+‖w‖+1:=by
          have re:dist (F u-w) (F u)=‖w‖:=by rw [dist_eq_norm,show F u-w-F u= -w by abel,norm_neg]
          rw [re];linarith only [bd u]
 obtain ⟨x,hx⟩:=OriginalLevelSetRectangleDegree.bounded_plane_perturbation_has_zero T ct (B+‖w‖+1) (by linarith [norm_nonneg w]) bound
 refine ⟨L.symm x,sub_eq_zero.mp (L.injective ?_)⟩
 simpa only [map_zero] using hx

theorem a_uniformly_bounded_displacement_injective_reading_on_the_whole_observation_plane_is_automatically_an_ambient_homeomorphism_with_the_same_map
 (F:C(ℂ,ℂ))(inj:Function.Injective F)(B:ℝ)(non:0≤B)(bd:∀z,dist (F z) z≤B):
 ∃H:ℂ≃ₜℂ,∀x,H x=F x:=by
 have sur:=every_uniformly_bounded_displacement_continuous_map_of_the_whole_real_observation_plane_covers_every_observer F B non bd
 have op:IsOpenMap F:=by
   intro U uo
   let G:C(↥U,ℂ):=⟨fun p=>F p.val,F.continuous.comp continuous_subtype_val⟩
   have ig:Function.Injective G:=fun _ _ h=>Subtype.ext (inj h)
   have eq:range G=F '' U:=by ext z;constructor
                              · rintro ⟨p,rfl⟩;exact ⟨p.val,p.property,rfl⟩
                              · rintro ⟨p,hp,rfl⟩;exact ⟨⟨p,hp⟩,rfl⟩
   rw [←eq];exact open_range_of_a_true_injective_unparametrized_complex_surface_patch uo G ig
 let H:ℂ≃ₜℂ:=(Equiv.ofBijective F ⟨inj,sur⟩).toHomeomorphOfContinuousOpen F.continuous op
 exact ⟨H,fun _=>rfl⟩

/-- An arbitrary closed locally finite source mesh. Output cells may
be seen independently, with *no* supplied coverage, locally finite
target mesh, inverse functions, or target continuity data. The check
on two different cells is restricted to their actual physical hits. -/
theorem one_sided_bounded_plane_mesh_assembly_needs_no_target_coverage_or_global_inverse_and_still_makes_one_homeomorphism_of_every_observer
 {ι:Type*}(S:ι→Set ℂ)(ls:LocallyFinite S)(cl:∀i,IsClosed (S i))(cover:⋃i,S i=univ)
 (W:∀i,C(S i,ℂ))(agree:∀i j x (p:x∈S i)(q:x∈S j),W i ⟨x,p⟩=W j ⟨x,q⟩)
 (inEach:∀i,Function.Injective (W i))
 (contacts:∀i j,i≠j→∀(p:S i)(q:S j),W i p=W j q→p.val=q.val)
 (B:ℝ)(non:0≤B)(bd:∀i p,dist (W i p) p.val≤B):
 ∃H:ℂ≃ₜℂ,(∀i p,H p.val=W i p) ∧ ∀z,dist (H z) z≤B:=by
 obtain ⟨F,fw⟩:=one_continuous_map_of_a_closed_locally_finite_spatial_cell_cover S ls cl cover W agree
 have inj:Function.Injective F:=by
   intro x y he
   obtain ⟨i,hi⟩:=iUnion_eq_univ_iff.mp cover x;obtain ⟨j,hj⟩:=iUnion_eq_univ_iff.mp cover y
   have eq:(W i ⟨x,hi⟩)=(W j ⟨y,hj⟩):=(fw i (⟨x,hi⟩:S i)).symm.trans (he.trans (fw j (⟨y,hj⟩:S j)))
   by_cases e:i=j
   · subst j;exact congrArg Subtype.val (inEach i eq)
   · exact contacts i j e ⟨x,hi⟩ ⟨y,hj⟩ eq
 have b(z:ℂ):dist (F z) z≤B:=by
   obtain ⟨i,m⟩:=iUnion_eq_univ_iff.mp cover z
   rw [fw i (⟨z,m⟩:S i)];exact bd i _
 obtain ⟨H,eq⟩:=a_uniformly_bounded_displacement_injective_reading_on_the_whole_observation_plane_is_automatically_an_ambient_homeomorphism_with_the_same_map F inj B non b
 exact ⟨H,fun i p=>(eq _).trans (fw i p),fun z=>by rw [eq];exact b z⟩
end
end GenuineControlledDiskTaming
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- Assemble the *given* parameter maps, not maps on their images supplied
by an oracle. A closed embedding suffices on the source side for each map,
including the unbounded exterior. The no-crossing test involves two distinct
charts only, and the output need not be known to cover the plane. -/
theorem one_ambient_calibration_from_parametrized_closed_source_patches_and_reciprocal_single_measured_contacts
 {I:Type*} [Finite I] (P:I→Type*) [∀i,TopologicalSpace (P i)]
 (S T:∀i,C(P i,ℂ))(closedSource:∀i,IsClosedEmbedding (S i))
 (targetOne:∀i,Function.Injective (T i))(cover:∀z,∃i p,S i p=z)
 (contacts:∀i j,i≠j→∀p q,S i p=S j q ↔ T i p=T j q)
 (b:ℝ)(nn:0≤b)(budget:∀i p,dist (T i p) (S i p)≤b):
 ∃H:ℂ≃ₜℂ,(∀i p,H (S i p)=T i p) ∧ ∀z,dist (H z) z≤b:=by
 classical
 let R(i:I):=range (S i)
 let e(i:I):P i ≃ₜ ↥(R i):=(closedSource i).isEmbedding.toHomeomorph
 let W(i:I):C(↥(R i),ℂ):=⟨fun p=>T i ((e i).symm p),(T i).continuous.comp (e i).symm.continuous⟩
 have coord(i:I)(p:R i):S i ((e i).symm p)=p.val:=congrArg Subtype.val ((e i).apply_symm_apply p)
 have cv:⋃i,R i=univ:=by
   apply iUnion_eq_univ_iff.mpr;intro z;obtain ⟨i,p,h⟩:=cover z;exact ⟨i,p,h⟩
 have agree(i j:I)(z:ℂ)(a:z∈R i)(b:z∈R j):W i ⟨z,a⟩=W j ⟨z,b⟩:=by
   by_cases ij:i=j
   · subst j;rfl
   · apply (contacts i j ij _ _).mp;exact (coord i ⟨z,a⟩).trans (coord j ⟨z,b⟩).symm
 have separate(i j:I)(ij:i≠j)(p:R i)(q:R j)(eq:W i p=W j q):p.val=q.val:=
   (coord i p).symm.trans (((contacts i j ij _ _).mpr eq).trans (coord j q))
 have bound(i:I)(p:R i):dist (W i p) p.val≤b:=by rw [←coord i p];exact budget i _
 obtain ⟨H,stays,small⟩:=one_sided_bounded_plane_mesh_assembly_needs_no_target_coverage_or_global_inverse_and_still_makes_one_homeomorphism_of_every_observer R (locallyFinite_of_finite _) (fun i=>(closedSource i).isClosed_range) cv W agree (fun i=>(targetOne i).comp (e i).symm.injective) separate b nn bound
 refine ⟨H,?_,small⟩;intro i p
 have a:=stays i ((e i) p)
 change H (S i p)=T i ((e i).symm ((e i) p)) at a
 simpa only [Homeomorph.symm_apply_apply] using a
end
end GenuineControlledDiskTaming.MeshCrosscut
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- A table of physical charts with *different parameter types*: in
particular the unbounded outside is not forced into a compact square. -/
structure ParametricCameraPatch where
  Carrier:Type
  carrierTopology:TopologicalSpace Carrier
  raw:@ContinuousMap Carrier ℂ carrierTopology inferInstance
  measured:@ContinuousMap Carrier ℂ carrierTopology inferInstance
local instance (p:ParametricCameraPatch) : TopologicalSpace p.Carrier := p.carrierTopology

/-- Install the finite annular charts around the actually photographed
disk while keeping **every point in the unbounded exterior fixed**.
No coverage of the target or inverse homeomorphism is assumed. The only
chart comparisons needed involve different patches or a registered solid. -/
theorem whole_plane_motion_for_marked_disk_and_fixed_unbounded_outside_from_registered_measured_annulus_charts
 {I:Type} [Finite I] (R b:ℝ)(wide:1<R)(bn:0≤b)
 (w:C(RawRoundDisk,ℂ))(wi:Function.Injective w)(inner:∀p,‖w p‖<R)(insideCost:∀p,dist (w p) p.val≤b)
 (C:I→ParametricCameraPatch)(ce:∀i,IsClosedEmbedding (C i).raw)(ci:∀i,Function.Injective (C i).measured)
 (cost:∀i p,dist ((C i).measured p) ((C i).raw p)≤b)
 (annulus:∀z:ℂ,1<‖z‖→‖z‖<R→∃i p,(C i).raw p=z)
 (diskHits:∀i p (m:RawRoundDisk),(C i).raw p=m.val ↔ (C i).measured p=w m)
 (outHits:∀i p (z:ℂ),R≤‖z‖→((C i).raw p=z ↔ (C i).measured p=z))
 (chartHits:∀i j,i≠j→∀p q,(C i).raw p=(C j).raw q ↔ (C i).measured p=(C j).measured q):
 ∃H:ℂ≃ₜℂ,(∀p,H p.val=w p) ∧ (∀z:ℂ,R≤‖z‖→H z=z) ∧ (∀i p,H ((C i).raw p)=(C i).measured p) ∧ ∀z,dist (H z) z≤b:=by
 classical
 let disk:ParametricCameraPatch:=⟨RawRoundDisk,inferInstance,⟨Subtype.val,continuous_subtype_val⟩,w⟩
 let outer:ParametricCameraPatch:=⟨{z:ℂ // R≤‖z‖},inferInstance,⟨Subtype.val,continuous_subtype_val⟩,⟨Subtype.val,continuous_subtype_val⟩⟩
 let X:Bool ⊕ I→ParametricCameraPatch:=fun | .inl true=>disk | .inl false=>outer | .inr i=>C i
 have cs:∀i,IsClosedEmbedding (X i).raw:=by
   rintro (b|i)
   · cases b
     · exact (isClosed_le continuous_const continuous_norm).isClosedEmbedding_subtypeVal
     · exact (isClosed_le continuous_norm continuous_const).isClosedEmbedding_subtypeVal
   · exact ce i
 have ii:∀i,Function.Injective (X i).measured:=by
   rintro (b|i);cases b;exact Subtype.val_injective;exact wi;exact ci i
 have cv(z:ℂ):∃i p,(X i).raw p=z:=by
   by_cases d:‖z‖≤1
   · exact ⟨Sum.inl true,(⟨z,d⟩:RawRoundDisk),rfl⟩
   by_cases o:R≤‖z‖
   · exact ⟨Sum.inl false,(⟨z,o⟩:{z:ℂ // R≤‖z‖}),rfl⟩
   obtain ⟨i,p,e⟩:=annulus z (lt_of_not_ge d) (lt_of_not_ge o);exact ⟨Sum.inr i,p,e⟩
 have fronts (p:RawRoundDisk)(q:{z:ℂ // R≤‖z‖}):p.val=q.val ↔ w p=q.val:=by
   constructor
   · intro eq;exact (wide.not_ge (q.property.trans (eq ▸ p.property))).elim
   · intro eq;exact ((inner p).not_ge (eq.symm ▸ q.property)).elim
 have flip {a b c d:ℂ} (h:a=b ↔ c=d):b=a ↔ d=c:=⟨fun e=>(h.mp e.symm).symm,fun e=>(h.mpr e.symm).symm⟩
 have pair:∀i j,i≠j→∀p q,(X i).raw p=(X j).raw q ↔ (X i).measured p=(X j).measured q:=by
   rintro (a|i) (b|j) diff
   · cases a <;> cases b
     · exact (diff rfl).elim
     · intro p q;exact flip (fronts q p)
     · exact fronts
     · exact (diff rfl).elim
   · cases a
     · intro p q;exact flip (outHits j q p.val p.property)
     · intro p q;exact flip (diskHits j q p)
   · cases b
     · intro p q;exact outHits i p q.val q.property
     · exact diskHits i
   · exact chartHits i j (fun e=>diff (congrArg Sum.inr e))
 have bb:∀i p,dist ((X i).measured p) ((X i).raw p)≤b:=by
   rintro (a|i)
   · cases a
     · intro p;change dist p.val p.val≤b;simpa only [dist_self] using bn
     · exact insideCost
   · exact cost i
 obtain ⟨H,install,move⟩:=one_ambient_calibration_from_parametrized_closed_source_patches_and_reciprocal_single_measured_contacts (fun i=>(X i).Carrier) (fun i=>(X i).raw) (fun i=>(X i).measured) cs ii cv pair b bn bb
 exact ⟨H,install (Sum.inl true),fun z h=>install (Sum.inl false) (⟨z,h⟩:{z:ℂ // R≤‖z‖}),fun i=>install (Sum.inr i),move⟩
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
open CreditedExistingPlaneBoundaryExtension.OMA.PlanarSchoenfliesSource
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- Controlled planar Schoenflies, with genuine support and all disk labels
fixed exactly as prescribed. Arbitrary folded-back shorelines are allowed.
The ambient budget separates the actual material travel from the error in
the annular collar. In particular no data whatsoever from outside the
original closed disk are supplied. -/
theorem every_faithful_disk_photograph_registered_only_on_its_rim_extends_to_a_whole_plane_homeomorphism_with_controlled_exterior_motion
 (N:ℕ)(three:3≤N):∃d₀:ℝ,0<d₀ ∧ ∀δ:ℝ,0<δ→δ≤d₀→∀w:C(RawRoundDisk,ℂ),Function.Injective w→
 (∀p:RawRoundDisk,‖p.val‖=1→dist (w p) p.val≤δ)→∀b:ℝ,(∀p:RawRoundDisk,dist (w p) p.val≤b)→
 ∃H:ℂ≃ₜℂ,(∀p:RawRoundDisk,H p.val=w p) ∧ (∀z:ℂ,1+2*δ≤‖z‖→H z=z) ∧
 (∀z,dist (H z) z≤ max b (4*(2*Real.pi/N)+4*δ)) ∧ (∀z,1≤‖z‖→dist (H z) z≤4*(2*Real.pi/N)+4*δ):=by
 classical
 obtain ⟨d₀,dp,data⟩:=one_simultaneous_last_exit_measurement_preserves_all_raw_and_radial_registrations_jointly_with_the_exact_bounded_sides_and_cell_contacts N three
 refine ⟨d₀,dp,?_⟩;intro δ pd le w wi near b paperCost
 let L:=2*Real.pi/N
 let R:=1+2*δ
 let β:=fun k:ℤ=>(k:ℝ)*L
 have np:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
 have positive:0<N:=by omega
 have lp:0<L:=div_pos (by positivity) np
 have wide:1<R:=by dsimp [R];linarith
 have bm:StrictMono β:=by intro i j ij;exact mul_lt_mul_of_pos_right (by exact_mod_cast ij) lp
 have bp(k:ℤ):β (k+N)=β k+2*Real.pi:=by dsimp [β];push_cast;dsimp [L];field_simp [np.ne'] <;> ring
 have axis(k:ℤ):β (k+1)=β k+L:=by dsimp [β];push_cast;ring
 obtain ⟨α,r,am,ap,rr,obs,clear,U,V,info,noOverlap⟩:=data δ pd le w wi near
 let ref(i:Fin N):=referenceSector (α i.val) (α ((i.val:ℤ)+1)) (β i.val) (β ((i.val:ℤ)+1)) R
 let F(i:Fin N):=traced (fun s=>w (labelAt (α i.val) (α ((i.val:ℤ)+1)) s))
    (fun s=>point R (sight (β i.val) (β ((i.val:ℤ)+1)) s))
 have fill(i:Fin N):∃G:C(↥squareDomain,ℂ),Function.Injective G ∧ range G=closure (U i) ∧
    (∀p:↥squareDomain,p.val∈squareRim→G p=F i p.val) ∧ (∀p:↥squareDomain,p.val∉squareRim ↔ G p∈U i):=
     whole_camera_square_can_be_filled_with_exactly_the_desired_bounded_room_and_the_entire_marked_rim_parameterization faithful_circle_reads_have_an_exact_qualitative_whole_plane_extension_from_the_authenticated_planar_schoenflies_source ⟨F i,(info i).1⟩ (info i).2.1 (U i) (V i) (info i).2.2.1 (info i).2.2.2.2.1
 choose G rows using fill
 let raw:=readWholeReferenceNetwork N α β R
 let seen:=readWholePhysicalNetwork w (fun k:Fin N=>r k.val) (fun k:Fin N=>Circle.exp (β k.val)) R
 have label(i:Fin N)(p:↥squareDomain)(l:FullNetworkLabel (Fin N) R):ref i p.val=raw l ↔ G i p=seen l:=
   inverse_wall_readings_for_all_points_of_every_genuine_filled_angular_cell_from_one_last_exit_survey N three α β r am bm ap bp rr R wide w wi clear
     (fun k=>(obs k).1) (fun k=>(obs k).2.1) (fun k=>(obs k).2.2.2.1) (fun k=>(obs k).2.2.2.2)
     U V G (fun i=>(info i).2.2.1) (fun i=>(info i).2.2.2.1) (fun i=>(rows i).2.2.1) (fun i p=>( (rows i).2.2.2 p).mp) i p l
 have contacts(i j:Fin N)(ij:i≠j)(p q:↥squareDomain):ref i p.val=ref j q.val ↔ G i p=G j q:=
   full_observed_cell_to_cell_coordinates_match_both_ways_from_registered_rims_and_actual_bounded_jordan_contacts F ref G U raw seen (fun k=>(rows k).1)
     (fun k=>(rows k).2.1) (fun k=>(rows k).2.2.1) noOverlap
     (fun i j diff p q eq=>(arbitrary_coincident_material_coordinates_in_two_distinct_reference_sectors_are_both_rim_marks N positive α β am bm ap bp R wide i j diff p q eq).1) label
     (fun i p on=>by
       obtain ⟨l,a,_⟩:=the_whole_labeled_circle_of_each_registering_square_has_one_physical_and_reference_network_label N positive α β r ap bp rr R (zero_lt_one.trans wide) w (fun k=>(obs k).2.2.2.1) i.val p.val on
       exact ⟨l,a⟩) i j ij p q
 have src(i:Fin N):Continuous (ref i) ∧ InjOn (ref i) squareDomain:=by
   let k:ℤ:=i.val
   have n:3≤(N:ℤ):=by exact_mod_cast three
   have x:α (k+1)<α (k+N):=am (by omega)
   have y:β (k+1)<β (k+N):=bm (by omega)
   rw [ap] at x;rw [bp] at y
   exact reference_sector_with_different_raw_and_outer_angular_marks_has_one_genuine_injective_chart _ _ _ _ R (am (by omega)) (bm (by omega)) (by linarith) (by linarith) wide
 let patches (i:Fin N):ParametricCameraPatch:=⟨↥squareDomain,inferInstance,⟨fun p=>ref i p.val,(src i).1.comp continuous_subtype_val⟩,G i⟩
 letI :CompactSpace (↥squareDomain):=isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
 have ce(i:Fin N):IsClosedEmbedding (patches i).raw:=(patches i).raw.continuous.isClosedEmbedding (fun p q e=>Subtype.ext ((src i).2 p.property q.property e))
 let B:=max b (4*L+4*δ)
 have bn:0≤B:=le_trans (by positivity:0≤4*L+4*δ) (le_max_right _ _)
 have realCost(i:Fin N)(p:(patches i).Carrier):dist ((patches i).measured p) ((patches i).raw p)≤4*L+4*δ:=by
   let k:ℤ:=i.val
   have left:|α k-β k|≤L/4:=(obs k).2.2.1.le
   have right:|α (k+1)-(β k+L)|≤L/4:=by rw [←axis];exact (obs (k+1)).2.2.1.le
   have top:∀p:↥squareDomain,p.val∈squareRim→G i p=traced (fun s=>w (labelAt (α k) (α (k+1)) s)) (fun s=>point (1+2*δ) (sight (β k) (β k+L) s)) p.val:=by
     intro u m;rw [←axis];exact (rows i).2.2.1 u m
   have val:=arbitrary_full_measured_square_with_exactly_registered_four_edges_stays_close_to_every_warped_reference_label w (G i) (rows i).1 δ L (α k) (α (k+1)) (β k) pd.le lp (am (by omega)).le left right near top p p
   change dist (G i p) (referenceSector (α k) (α (k+1)) (β k) (β (k+1)) R p.val)≤4*L+4*δ
   rw [axis];exact val
 obtain ⟨H,disk,fixed,cells,bound⟩:=whole_plane_motion_for_marked_disk_and_fixed_unbounded_outside_from_registered_measured_annulus_charts R B wide bn w wi clear (fun p=>(paperCost p).trans (le_max_left _ _)) patches ce (fun i=>(rows i).1) (fun i p=>(realCost i p).trans (le_max_right _ _))
    (fun z zl zh=>by obtain ⟨i,p,pm,e⟩:=finite_warped_reference_rooms_cover_the_whole_annulus_between_raw_stock_and_the_fixed_outer_observer N positive α β am bm ap bp R wide z zl.le zh.le;exact ⟨i,(⟨p,pm⟩:↥squareDomain),e⟩)
    (fun i p m=>label i p (Sum.inl m)) (fun i p z zm=>label i p (Sum.inr (Sum.inl ⟨z,zm⟩))) contacts
 refine ⟨H,disk,fixed,bound,?_⟩;intro z lo
 by_cases outside:R≤‖z‖
 · rw [fixed z outside,dist_self];change 0≤4*L+4*δ;positivity
 · obtain ⟨i,p,pm,pos⟩:=finite_warped_reference_rooms_cover_the_whole_annulus_between_raw_stock_and_the_fixed_outer_observer N positive α β am bm ap bp R wide z lo (le_of_not_ge outside)
   let q:↥squareDomain:=⟨p,pm⟩
   have h:((patches i).raw q)=z:=pos;rw [←h,cells i q];exact realCost i q
end
end GenuineControlledDiskTaming.MeshCrosscut
end

section
open Set Metric Topology 
namespace GenuineControlledDiskTaming.MeshCrosscut
noncomputable section

/-- Uniform local inversion at the standard marked disk in the plane.
One delta works for every embedding. Its inverse and forward map both
move **every observer** less than epsilon, and both are the identity
outside the narrow collar of the raw unit disk. -/
theorem one_uniform_tolerance_for_every_marked_planar_disk_produces_a_small_ambient_homeomorphism_and_small_inverse_with_fixed_exterior
 (ε:ℝ)(ep:0<ε):∃δ:ℝ,0<δ ∧ ∀w:C(RawRoundDisk,ℂ),Function.Injective w→
 (∀p:RawRoundDisk,dist (w p) p.val≤δ)→∃H:ℂ≃ₜℂ,
 (∀p:RawRoundDisk,H (w p)=p.val) ∧ (∀p:RawRoundDisk,H.symm p.val=w p) ∧
 (∀z:ℂ,dist (H z) z<ε ∧ dist (H.symm z) z<ε) ∧
 (∀z:ℂ,1+2*δ≤‖z‖→H z=z ∧ H.symm z=z):=by
 obtain ⟨k,big⟩:=exists_nat_gt (32*Real.pi/ε)
 let N:=max k 3
 have three:3≤N:=le_max_right _ _
 have kn:k≤N:=le_max_left _ _
 have np:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
 have ng:32*Real.pi/ε<(N:ℝ):=big.trans_le (by exact_mod_cast kn)
 have ng':32*Real.pi<(N:ℝ)*ε:=(div_lt_iff₀ ep).mp ng
 obtain ⟨d,positive,result⟩:=every_faithful_disk_photograph_registered_only_on_its_rim_extends_to_a_whole_plane_homeomorphism_with_controlled_exterior_motion N three
 let δ:=min d (ε/16)
 have dp:0<δ:=lt_min positive (by positivity)
 have lim:δ≤ε/16:=min_le_right _ _
 have spacing:2*Real.pi/(N:ℝ)<ε/16:=by apply (div_lt_iff₀ np).mpr;nlinarith only [ng']
 have low:max δ (4*(2*Real.pi/(N:ℝ))+4*δ)<ε:=max_lt (by linarith) (by linarith)
 refine ⟨δ,dp,?_⟩;intro w wi near
 obtain ⟨F,install,fixed,small,_⟩:=result δ dp (min_le_left _ _) w wi (fun p _=>near p) δ near
 refine ⟨F.symm,?_,install,?_,?_⟩
 · intro p;rw [←install,F.symm_apply_apply]
 · intro z;refine ⟨?_,(small z).trans_lt low⟩
   have inv:dist (F (F.symm z)) (F.symm z)<ε:=(small _).trans_lt low
   rwa [F.apply_symm_apply,dist_comm] at inv
 · intro z hz;have eq:=fixed z hz;exact ⟨F.injective ((F.apply_symm_apply z).trans eq.symm),eq⟩
end
end GenuineControlledDiskTaming.MeshCrosscut
end

end A3ControlledPlanarChild

open Set Metric Topology 
theorem OMA.solution : OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
 intro ε ep
 obtain ⟨δ,dp,act⟩:=A3ControlledPlanarChild.GenuineControlledDiskTaming.MeshCrosscut.one_uniform_tolerance_for_every_marked_planar_disk_produces_a_small_ambient_homeomorphism_and_small_inverse_with_fixed_exterior ε ep
 refine ⟨δ,dp,?_⟩
 intro w wi near
 obtain ⟨H,correct,_,small,_⟩:=act w wi near
 exact ⟨H,correct,fun z=>(small z).1⟩
