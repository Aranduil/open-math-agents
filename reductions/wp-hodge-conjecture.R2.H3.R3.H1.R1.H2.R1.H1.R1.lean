import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1
import Mathlib.RingTheory.MvPolynomial.Homogeneous

-- Credit: @drdedge
/-!
# Finite moment tests for a pair of fillings

In the Segre model of @William7743 (#326797), one need not specify a
small algebraic family. Instead seek two fillings with a common boundary
in the full product. Use one degree and one list of j+2 linear readings.
If a finite weighted sample kills all products of a reading and a form
of the preceding degree, it must kill the pure powers of the coordinates.

H2 supplies the ambient product. H3 turns these moment tests into a
single algebraic carrier for both fillings and their common trace.
-/
open OMA.S_wp_hodge_conjecture MvPolynomial
namespace OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (n d:ℕ) (X:Set (HSpace n)),SmoothProj n d X →
  ∀ k j: ℕ,k+1 ≤ j → j+1 ≤ d → j+1 ≤ 2*k →
  let r := 2*k
  let B := HSpace n
  let S := HSpace 1
  ∀ c: Chain r B,ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω,OffDiagonalTest X d k ω → period ω c=0) →
  (∃ Y,Y ⊆ X ∧ SmallSupport n (j+1) Y ∧
  ∃ a: Chain r B,ChainIn Y a ∧ IsCycle a ∧
  ∃ b,ChainIn X b ∧ boundary r b=c-a) →
  ∀ L: Chain r B →ₗ[ℚ] ℚ,(∀ b,ChainIn X b → L (boundary r b)=0) → L c≠0 →
  let U := fun i: Fin 2 => {x: S | ∃ z: Fin 2 → ℂ,z≠0 ∧ projPt z=x ∧ z i≠0}
  ∀ (N:ℕ) (e:Fin (n+1) × Fin 2 ≃ Fin (N+1))
  (T:Set (HSpace N)) (F:C(HSpace N,HSpace n)) (P:C(HSpace N,HSpace 1)),
  (∀ y∈T,∃ (z: Fin (n+1) → ℂ) (w: Fin 2 → ℂ),z≠0 ∧ w≠0 ∧
  projPt (fun h => z (e.symm h).1*w (e.symm h).2)=y ∧
  projPt z∈X ∧ F y=projPt z ∧ P y=projPt w) →
  (∀ (z: Fin (n+1) → ℂ) (w: Fin 2 → ℂ),z≠0 → w≠0 →
  P (projPt (fun h => z (e.symm h).1*w (e.symm h).2))=projPt w) →
  (∀ (z: Fin (n+1) → ℂ) (w: Fin 2 → ℂ),z≠0 → w≠0 → projPt z∈X →
  projPt (fun h => z (e.symm h).1*w (e.symm h).2)∈T) →
  ∃ K ⊆ T,(∃ (q:ℕ) (A:Fin (j+2) → Fin (N+1) → ℂ),
  ∀ (ι:Type) [Fintype ι] (z:ι → Fin (N+1) → ℂ) (c:ι → ℂ),
  (∀ i,z i≠0 ∧ projPt (z i)∈K) →
  (∀ a (f:MvPolynomial (Fin (N+1)) ℂ),f.IsHomogeneous q →
  ∑ i,c i*((∑ r,A a r*z i r)*eval (z i) f)=0) →
  ∀ r,∑ i,c i*(z i r)^(q+1)=0) ∧
  let V := fun i => K ∩ P ⁻¹' U i
  let a: C(BarySimplex 1,BarySimplex (r+1)) :=
  ⟨_root_.stdSimplex.map (fun i: Fin 2 => (⟨i.val,by omega⟩: Fin (r+2))),
  _root_.stdSimplex.continuous_map _⟩
  let b: C(BarySimplex r,BarySimplex (r+1)) :=
  ⟨_root_.stdSimplex.map (fun i: Fin (r+1) => (⟨1+i.val,by omega⟩: Fin (r+2))),
  _root_.stdSimplex.continuous_map _⟩
  ∃ w: Chain (r+1) (HSpace N),ChainIn (V 0 ∩ V 1) w ∧
  (∀ i,∃ u,ChainIn (V i) u ∧ boundary (r+1) u=w) ∧
  ¬ ∃ v,ChainIn (U 0 ∩ U 1) v ∧ boundary 1 v =
  Finsupp.linearCombination ℚ (fun s: Simplex (r+1) (HSpace N) =>
  L (Finsupp.single (F.comp (s.comp b)) 1) • Finsupp.single (P.comp (s.comp a)) (1:ℚ)) w

def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (HSpace n)), ProjAlg n X →
  ∃ (N : ℕ) (e : Fin (n+1) × Fin 2 ≃ Fin (N+1))
    (T : Set (HSpace N)) (F : C(HSpace N,HSpace n)) (P : C(HSpace N,HSpace 1)),
    ProjAlg N T ∧
    (∀ y ∈ T, ∃ (z: Fin (n+1) → ℂ) (w: Fin 2 → ℂ), z ≠ 0 ∧ w ≠ 0 ∧
      projPt (fun h => z (e.symm h).1 * w (e.symm h).2) = y ∧
      projPt z ∈ X ∧ F y = projPt z ∧ P y = projPt w) ∧
    (∀ (z: Fin (n+1) → ℂ) (w: Fin 2 → ℂ), z ≠ 0 → w ≠ 0 →
      P (projPt (fun h => z (e.symm h).1 * w (e.symm h).2)) = projPt w) ∧
    ∀ (z: Fin (n+1) → ℂ) (w: Fin 2 → ℂ), z ≠ 0 → w ≠ 0 → projPt z ∈ X →
      projPt (fun h => z (e.symm h).1 * w (e.symm h).2) ∈ T

def H3 : Prop :=
  ∀ (N j : ℕ) (T K : Set (HSpace N)), ProjAlg N T → K ⊆ T →
    (∃ (q : ℕ) (A : Fin (j+2) → Fin (N+1) → ℂ),
      ∀ (ι : Type) [Fintype ι] (z : ι → Fin (N+1) → ℂ) (c : ι → ℂ),
        (∀ i, z i ≠ 0 ∧ projPt (z i) ∈ K) →
        (∀ a (f : MvPolynomial (Fin (N+1)) ℂ), f.IsHomogeneous q →
          ∑ i, c i * ((∑ r, A a r * z i r) * eval (z i) f) = 0) →
        ∀ r, ∑ i, c i * (z i r)^(q+1) = 0) →
    ∃ Y, K ⊆ Y ∧ Y ⊆ T ∧ SmallSupport N (j+1) Y

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1.H1 := by
  intro sample segre carrier n d X sx k j lo hi bound r B S c hc sc zc pc supported L closed nz U
  obtain ⟨N,e,T,F,P,alg,points,pr,full⟩ := segre n X sx.1
  obtain ⟨K,kt,test,w,hw,fill,ne⟩ :=
    sample n d X sx k j lo hi bound c hc sc zc pc supported L closed nz N e T F P points pr full
  obtain ⟨Y,ky,yt,small⟩ := carrier N j T K alg kt test
  refine ⟨N,e,Y,F,P,small,fun y hy => points y (yt hy),pr,w,?_,?_,ne⟩
  · intro t ht u
    have h := hw t ht u
    exact ⟨⟨ky h.1.1,h.1.2⟩,ky h.2.1,h.2.2⟩
  · intro i
    obtain ⟨v,hv,hb⟩ := fill i
    exact ⟨v,fun t ht u => ⟨ky (hv t ht u).1,(hv t ht u).2⟩,hb⟩

end OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1
