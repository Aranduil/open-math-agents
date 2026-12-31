import OMAReductions.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
For the folding geometry of Nandakumar R, formalized by Vol Case.
Separates genuine isolated-interior-collision removal from approximation
by finite-affine drawings with only isolated interior contacts.
Credit: @damred.
-/
namespace OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
open OMA.S_mo_395834 Set Metric Topology 

/-- Approximation by finite-affine drawings with injective linear carriers
and only finitely many globally colliding, strictly interior original
material labels. No injectivity of the whole approximation required. -/
def H1 : Prop :=
  ∀ (P : Blank) (g : C(P.region, Space)), Function.Injective g →
    ∀ d : ℝ, 0 < d → ∃ h : C(P.region, Space),
      (∀ p, dist (h p) (g p) < d) ∧
      {x:P.region|∃z:P.region,x≠z∧h x=h z}.Finite ∧
      (∀x:P.region,(∃z:P.region,x≠z∧h x=h z)→x.val∈interior P.region) ∧
      ∃ (n : ℕ) (Q : Fin n → Set Plane) (A : Fin n → Plane →ᵃ[ℝ] Space),
        P.region = ⋃ i, Q i ∧ (∀ i, IsClosed (Q i) ∧ Convex ℝ (Q i)) ∧
        (∀ i (p : P.region), p.val ∈ Q i → h p = A i p.val) ∧
        ∀i,Function.Injective (A i).linear

/-- All finite interior geometric contacts can be removed from a finite
affine drawing with faithful linear carriers by a faithful finite-affine
drawing, unchanged on its exact whole material boundary. -/
def H2 : Prop :=
  ∀(P:Blank)(g:C(P.region,Space))(n:ℕ)
  (Q:Fin n→Set Plane)(A:Fin n→Plane→ᵃ[ℝ]Space),
  P.region=⋃i,Q i→(∀i,IsClosed (Q i)∧Convex ℝ (Q i))→
  (∀i,∀x:P.region,x.val∈Q i → g x=A i x.val)→
  (∀i,Function.Injective (A i).linear)→
  {x:P.region|∃z:P.region,x≠z∧g x=g z}.Finite→
  (∀x:P.region,(∃z:P.region,x≠z∧g x=g z)→x.val∈interior P.region)→
  ∀d:ℝ,0<d→∃h:C(P.region,Space),Function.Injective h∧
   (∀x,dist (h x) (g x)<d)∧
   (∃(m:ℕ)(R:Fin m→Set Plane)(B:Fin m→Plane→ᵃ[ℝ]Space),
    P.region=⋃i,R i∧(∀i,IsClosed (R i)∧Convex ℝ (R i))∧
     ∀i,∀x:P.region,x.val∈R i→h x=B i x.val)∧
   ∀x:P.region,x.val∈frontier P.region→h x=g x

theorem main : H1 → H2 → OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro approx clean P g gi d dp
  obtain ⟨f,near,fin,inter,n,Q,A,cov,qc,on,ai⟩:=approx P g gi (d/2) (by linarith)
  obtain ⟨h,hi,close,book,_⟩:=clean P f n Q A cov qc on ai fin inter (d/2) (by linarith)
  refine ⟨h,hi,?_,book⟩
  intro x
  linarith only [dist_triangle (h x) (f x) (g x),near x,close x]

end OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

