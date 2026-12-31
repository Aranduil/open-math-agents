import OMAReductions.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
# Separate spatial disk image approximation from original material labels

For the folded-vessel problem of Nandakumar R, formalized by Vol Case.
The first hypothesis is a genuine original-label finite-affine
replacement problem for a target image already given by a faithful
finitely affine square chart. The second isolates the classical
spatial disk IMAGE approximation problem, without imposing any
piecewise-affine original-label parametrization.
Credit: @damred.
-/
namespace OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
open OMA.S_mo_395834 Set Metric Topology

/-- Faithful full-rank original-label replacement inside an already
parametrized exact target finite-affine spatial disk. -/
def H1 : Prop :=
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

/-- Only geometric spatial image approximation. The original
label correspondence is allowed to be continuous and arbitrary;
no affine original labels are required by this hypothesis. -/
def H2 : Prop :=
 let D := closedBall (0 : ℝ × ℝ) 1
 ∀ (P : Blank) (g : C(P.region, Space)), Function.Injective g → ∀ d : ℝ, 0 < d →
   ∃ G : C(D, Space), Function.Injective G ∧
     (∃ (m : ℕ) (R : Fin m → Set (ℝ × ℝ)) (B : Fin m → (ℝ × ℝ) →ᵃ[ℝ] Space),
       D = ⋃ i, R i ∧ (∀ i, IsClosed (R i) ∧ Convex ℝ (R i)) ∧
       ∀ i (x : D), x.val ∈ R i → G x = B i x.val) ∧
     ∃ k : P.region ≃ₜ D, ∀ x : P.region, dist (G (k x)) (g x) < d

theorem main : H1 → H2 → OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
 intro labels images P g gi d dp
 obtain ⟨G,ji,read,k,near⟩ := images P g gi (d/2) (by linarith)
 obtain ⟨h,hi,_,close,n,Q,A,cov,qc,on,ai⟩ := labels P G ji read k (d/2) (by linarith)
 have no : {x : P.region | ∃ z : P.region, x ≠ z ∧ h x = h z} = ∅ := by
   ext x; constructor
   · rintro ⟨z,ne,eq⟩
     exact (ne (hi eq)).elim
   · intro hx; exact False.elim hx
 refine ⟨h,?_,no.symm ▸ finite_empty,?_,n,Q,A,cov,qc,on,ai⟩
 · intro x
   linarith only [dist_triangle (h x) (G (k x)) (g x),close x,near x]
 · rintro x ⟨z,ne,eq⟩
   exact (ne (hi eq)).elim

end OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

