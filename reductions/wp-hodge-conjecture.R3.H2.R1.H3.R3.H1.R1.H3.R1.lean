import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R3.H2.R1.H3.R3.H1.R1.lean
/-!
# From transverse idempotents to the orthogonal Grassmannian

The parent by @William7743 allows an arbitrary projector P with holomorphic
image and a continuous transverse projector F. H1 changes the image while
keeping the kernel fixed, then orthogonalizes while keeping the image fixed.
H2 gives a supported boundary between the caps for each of these two
straight segments. H3 is the remaining geometric problem. It has just one
continuous orthogonal projector, with holomorphic image, and only requires
cochains to be closed on the orthogonal Grassmannian (all ranks).
The algebraic support conclusion for these classes remains conditional.
Original problem by @Hennyrick.
-/
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H3_R1
open OMA.S_wp_hodge_conjecture Set Module Submodule
open scoped Classical

set_option maxHeartbeats 1500000 in
/-- Continuous transport and canonical orthogonalization of the holomorphic image. -/
def H1 : Prop :=
  ∀ n d (X : Set (HSpace n)), SmoothProj n d X →
  let V := HSpace n
  ∀ r : ℕ,
  let L := Fin (r+1) → ℂ
  let E := L →L[ℂ] L
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (r+1) => ℂ)).symm
  let D := e.arrowCongr e
  ∀ (P : V → E) (F : C(V,E)),
    (∀ x∈X, F x * F x=F x ∧ P x * P x=P x ∧
      (∀ a, P x a=a → F x a=0 → a=0) ∧ ∀ a, F x a=a → P x a=0 → a=0) →
    (∀ U g, HolLiftInto X (d:=d) U g → ∀ a∈U,
      ∃ W, IsOpen W ∧ a∈W ∧ W ⊆ U ∧ ∃ S : HChartSpace (d) → E,
      DifferentiableOn ℂ S W ∧ ∀ z∈W,
        let p := P (projPt (g z))
        p * S z=S z ∧ S z * p=p) →
  ∃ Q R : C(V,E), (∀ x∈X, Q x * Q x=Q x ∧ F x * Q x=F x ∧ Q x * F x=Q x ∧
      R x * R x=R x ∧ star (D (R x))=D (R x) ∧ Q x * R x=R x ∧ R x * Q x=Q x) ∧
    (∀ U g, HolLiftInto X (d:=d) U g → ∀ a∈U,
      ∃ W, IsOpen W ∧ a∈W ∧ W ⊆ U ∧ ∃ S : HChartSpace (d) → E,
      DifferentiableOn ℂ S W ∧ ∀ z∈W,
        let p := R (projPt (g z))
        p * S z=S z ∧ S z * p=p)

set_option maxHeartbeats 1500000 in
/-- Supported cap invariance along an affine segment of idempotents. -/
def H2 : Prop :=
  ∀ n t k (X : Set (HSpace n)), 0 < k →
  let V := HSpace n
  ∀ u : Chain (t+k) V, ChainIn X u → IsCycle u →
  let a : Fin (k+1) → Fin (t+k+1) := fun l => ⟨l.val,by omega⟩
  let b : Fin (t+1) → Fin (t+k+1) := fun l => ⟨k+l.val,by omega⟩
  let cap := fun v : Dual ℚ ((Chain k V)) => Finsupp.linearCombination ℚ
    (fun s : Simplex (t+k) V => Finsupp.single
      (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩)
      (v (Finsupp.single (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩) 1))) u
  ∀ r : ℕ,
  let L := Fin (r+1) → ℂ
  let E := L →L[ℂ] L
  ∀ (F G : C(V,E)), (∀ x∈X, F x * F x=F x ∧ G x * G x=G x ∧
      F x * G x + G x * F x = F x + G x) →
  ∀ h : Dual ℚ (Chain k E),
    (∀ b, ChainIn {p : E | p*p=p} b → h (boundary k b)=0) →
    ∃ z, ChainIn X z ∧ boundary t z =
      cap (h.comp (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex k V => F.comp s))) -
      cap (h.comp (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex k V => G.comp s)))

set_option maxHeartbeats 1500000 in
/-- Algebraic support of caps pulled back from the orthogonal Grassmannian. -/
def H3 : Prop :=
  ∀ n i j (X : Set (HSpace n)), SmoothProj n (i+j) X → 0 < i → 0 < j →
  let V := HSpace n
  let C := fun k => Chain (2*k) V
  let B := fun k => span ℚ {x : C k | ∃ z, ChainIn X z ∧ boundary (2*k) z=x}
  ∀ u : Chain (2*i+2*j) V, ChainIn X u → IsCycle u →
    (¬∃ z, ChainIn X z ∧ boundary (2*i+2*j) z=u) →
  let a : Fin (2*j+1) → Fin (2*i+2*j+1) := fun t => ⟨t.val,by omega⟩
  let b : Fin (2*i+1) → Fin (2*i+2*j+1) := fun t => ⟨2*j+t.val,by omega⟩
  let cap := fun v : Dual ℚ (C j) => Finsupp.linearCombination ℚ
    (fun s : Simplex (2*i+2*j) V => Finsupp.single
      (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩)
      (v (Finsupp.single (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩) 1))) u
  ∀ r : ℕ,
  let L := Fin (r+1) → ℂ
  let E := L →L[ℂ] L
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (r+1) => ℂ)).symm
  let D := e.arrowCongr e
  ∀ F : C(V,E), (∀ x∈X, F x * F x=F x ∧ star (D (F x))=D (F x)) →
    (∀ U g, HolLiftInto X (d:=i+j) U g → ∀ a∈U,
      ∃ W, IsOpen W ∧ a∈W ∧ W ⊆ U ∧ ∃ S : HChartSpace (i+j) → E,
      DifferentiableOn ℂ S W ∧ ∀ z∈W,
        let p := F (projPt (g z))
        p * S z=S z ∧ S z * p=p) →
  ∀ h : Dual ℚ (Chain (2*j) E),
    (∀ b, ChainIn {p : E | p*p=p ∧ star (D p)=D p} b → h (boundary (2*j) b)=0) →
    cap (h.comp (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*j) V => F.comp s)))∈
      B i ⊔ span ℚ {x : C i | ∃ Z ⊆ X, SmallSupport n i Z ∧ ChainIn Z x ∧ IsCycle x}

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1.H3 := by
  intro normalize move grass n i j X sx hi hj V C B u hu zu nu a b cap r L E P F hyp hol h cl
  obtain ⟨Q,R,spec,holR⟩ := normalize n (i+j) X sx r P F hyp hol
  have rmem := grass n i j X sx hi hj u hu zu nu r R
    (fun x hx => ⟨(spec x hx).2.2.2.1,(spec x hx).2.2.2.2.1⟩) holR h
    (fun z hz => cl z (fun s hs t => (hz s hs t).1))
  let pull := fun G : C(V,E) =>
    cap (h.comp (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*j) V => G.comp s)))
  have step (G K : C(V,E)) (e : ∀ x∈X, G x * G x=G x ∧ K x * K x=K x ∧
      G x * K x + K x * G x = G x + K x) : pull G - pull K ∈ B i :=
    Submodule.subset_span (move n (2*i) (2*j) X (by omega) u hu zu r G K e h cl)
  have fq : pull F - pull Q ∈ B i := by
    apply step
    intro x hx
    obtain ⟨qq,fq,qf,_⟩ := spec x hx
    exact ⟨(hyp x hx).1,qq,by rw [fq,qf]⟩
  have qr : pull Q - pull R ∈ B i := by
    apply step
    intro x hx
    obtain ⟨qq,_,_,rr,_,qr,rq⟩ := spec x hx
    exact ⟨qq,rr,by rw [qr,rq,add_comm]⟩
  have fr := (B i).add_mem fq qr
  rw [sub_add_sub_cancel] at fr
  exact (sub_mem_iff_left _ rmem).mp (Submodule.mem_sup_left fr)

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H3_R1
end
