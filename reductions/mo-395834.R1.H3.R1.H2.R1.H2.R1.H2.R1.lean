import OMAReductions.R_mo_395834_R1_H3_R1_H2_R1_H2_R1

/-!
# Tame approximation, correction of one disk, and parametrized collars

For the folded-vessel problem of Nandakumar R, formalized by Vol Case.
The first two questions have classical points of comparison: Bing,
*An alternative proof that 3-manifolds can be triangulated* (1959),
Theorem 5, and Craggs, *Small ambient isotopies of a 3-manifold which
transform one embedding of a polyhedron into another* (1970), Theorem 8.2.
Here they are explicit hypotheses, not imported theorems. The third is a
parametrized planar invariance-of-domain and collar statement. It does
not assume an open image, a nice parametrization, or a collar on the
given raw material. Credit: @damred.
-/
namespace OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mo_395834 Set Metric Topology

/-- Only one already embedded disk is being approximated. The new image
may have an arbitrary different parametrization; no rigid patch must yet
be fixed and no homeomorphism of space is prescribed on the raw disk. -/
def H1 : Prop :=
  ∀(P:Blank)(G:C(P.region,Space)),Function.Injective G → ∀d:ℝ,0<d →
    ∃g:C(P.region,Space),Function.Injective g ∧ (∀p,dist (g p) (G p)<d) ∧
      ∃E:Space≃ₜSpace,∀p:P.region,p.val∈interior P.region → ∃u:Plane,E (g p)=flat u

/-- Small ambient correction of the parametrization of just one simple
disk. Its two images are tame; there is no folded drawing, no secondary
sheet, and no global approximation to build. The bound controls motion
off the disk as well. -/
def H2 : Prop :=
  ∀(c:Plane)(ρ:ℝ),0<ρ → ∀(A:Plane→ᵃⁱ[ℝ]Space)(ε:ℝ),0<ε →
    ∃δ:ℝ,0<δ ∧ ∀O:OpenPartialHomeomorph Space Space,
      (∀u∈closedBall c ρ,flat u∈O.source ∧ dist (O (flat u)) (A u)<δ) →
      ∃H:Space≃ₜSpace,(∀z,dist (H z) z<ε) ∧ ∀u∈closedBall c ρ,H (O (flat u))=A u

/-- Turn an unparametrized ambient realization of a single image in the
plane into an exact chart on the original raw coordinates. The entire
raw interior must be represented by one chart. -/
def H3 : Prop :=
  ∀(P:Blank)(g:C(P.region,Space)),Function.Injective g → ∀E:Space≃ₜSpace,
    (∀p:P.region,p.val∈interior P.region → ∃u:Plane,E (g p)=flat u) →
    ∃O:OpenPartialHomeomorph Space Space,∀p:P.region,p.val∈interior P.region →
      flat p.val∈O.source ∧ O (flat p.val)=g p

theorem main : H1 → H2 → H3 → OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1.H2 := by
 intro approximate straighten parametrize P V f _ _ _ c A r rp _ rigid weak K _ inside _ mark ε ep
 obtain ⟨δ,dp,act⟩:=straighten c.val (3*r/4) (by linarith) A (ε/2) (by linarith)
 let η:=min (δ/3) (ε/6)
 have hp:0<η:=lt_min (by positivity) (by positivity)
 have bd:η≤δ/3:=min_le_left _ _
 have be:η≤ε/6:=min_le_right _ _
 obtain ⟨G,gi,gq⟩:=weak η hp
 obtain ⟨g,inj,near,E,im⟩:=approximate P G gi η hp
 obtain ⟨O,whole⟩:=parametrize P g inj E im
 have q(p:P.region):dist (g p) (f p)<η+η:=
   (dist_triangle (g p) (G p) (f p)).trans_lt (add_lt_add (near p) (gq p))
 have close:∀u∈closedBall c.val (3*r/4),flat u∈O.source ∧ dist (O (flat u)) (A u)<δ:=by
   intro u mu
   let p:P.region:=⟨u,interior_subset (inside (mark mu))⟩
   obtain ⟨dom,eq⟩:=whole p (inside (mark mu))
   refine ⟨dom,?_⟩
   have h:=q p
   have rr:dist p.val c.val<r:=lt_of_le_of_lt (mem_closedBall.mp mu) (by linarith)
   rw[rigid p rr] at h;change dist (O (flat p.val)) (A p.val)<δ;rw [eq];linarith
 obtain ⟨H,disp,fixed⟩:=act O close
 refine ⟨O.trans H.toOpenPartialHomeomorph,?_,?_⟩
 · intro p pk;obtain ⟨dom,eq⟩:=whole p (inside pk)
   refine ⟨⟨dom,Set.mem_univ _⟩,?_⟩
   change dist (H (O (flat p.val))) (f p)<ε;rw [eq]
   linarith [dist_triangle (H (g p)) (g p) (f p),disp (g p),q p]
 · intro u _ mu;exact fixed u (ball_subset_closedBall mu)
end OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1
