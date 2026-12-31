import OMAReductions.R_wp_hodge_conjecture_R3_H2_R3

-- Reduction wp-hodge-conjecture.R3.H2.R3.H1.R1 of step wp-hodge-conjecture.R3.H2.R3.H1
-- Credit: @William7743

/-!
# Singular divisors and smooth components

Original problem by @Hennyrick. Continuing @zxcipo753 and @William7743,
in particular the divisorial criterion in #327251. Apache-2.0.

H1 is the open support question. Detect the given class on some proper
algebraic support of dimension at most s. Only a continuous cycle on the
support is required. A smooth representative in the ambient manifold
records its period. There is no smoothness, resolution or regular map
hypothesis on the support. Compare R. P. Thomas, Nodes and the Hodge
conjecture, Theorem 1.1, and Brosnan, Fang, Nie and Pearlstein,
Singularities of admissible normal functions (arXiv:0711.0964).
These comparisons motivate the problem. They do not establish H1.
Even in the middle dimension, detection of a primitive class by a
singular algebraic support is a substantive open condition.

H2 is geometric. It asks for a projective modification, one-to-one over
an open patch, for which the inverse image is a finite union of smooth
divisors with smooth strata. Empty intersections and disjoint smooth
components of different dimensions are permitted. An embedded log
resolution is the model. This file takes that existence as a hypothesis.

H3 is a topological transfer. It only asks for equality in the ambient
homology after lifting into the exact inverse image. A route is local
degree by excision, a localized dual cochain, cap product upstairs, and
a neighborhood retraction. No smoothness of the map or supports is used.

H4 is an analytic restriction question independent of any degree-one
map. Vanishing on individual components should imply vanishing on the
image of the union in smooth ambient homology. Descent of primitives
using the two differentials on the compact Kähler intersections is
possible here. The argument must account for cycles which do not split
inside the union.

Apply H3 to the continuous cycle from H1. The two ambient fillings add.
Regularity on each component gives a smooth ambient extension by the
parent reduction, so H4 produces an actual smooth detecting cycle with
the original map. All four hypotheses remain explicit in this file.
-/

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1
open Set OMA.S_wp_hodge_conjecture
open scoped Classical BigOperators

/-- The open singular-support criterion for the real period. -/
def H1 : Prop :=
  ∀ (n s k : ℕ) (X : Set (HSpace n)), 1 ≤ k → k ≤ s → SmoothProj n (s+1) X →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω, OffDiagonalTest X (s+1) k ω → period ω c = 0) →
    ∀ η : AmbientForm (HSpace n) (2*k),
    ((∀ r : ℕ, ContDiff ℝ r η) ∧
      ∀ (U : Set (HChartSpace (s+1))) (g : HChartSpace (s+1) → (Fin (n+1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f u
          (∀ v : Fin (2*k+1) → HChartSpace (s+1),
            extDeriv η (f u) (fun j => D (v j)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace (s+1),
            η (f u) (fun j => D (z • v j)) =
              (z^k * (star z)^k) * η (f u) (fun j => D (v j))) →
    (∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → ∃ q : ℚ, (q : ℝ) = (period η v).re) →
    0 < (period η c).re →
    (∀ Y ⊆ X, SmoothProj n s Y →
      ∀ v, ChainIn Y v → IsSmoothChain v → IsCycle v → (period η v).re = 0) →
    ∃ Z ⊆ X, SmallSupport n s Z ∧
      ∃ c' : Chain (2*k) (HSpace n), ChainIn Z c' ∧ IsCycle c' ∧
        ∃ y : Chain (2*k) (HSpace n), ChainIn X y ∧ IsSmoothChain y ∧ IsCycle y ∧
          (period η y).re ≠ 0 ∧ ∃ b, ChainIn X b ∧ boundary (2*k) b = c' - y

/-- A modification producing smooth divisors with smooth intersections. -/
def H2 : Prop :=
  let regular := fun n N (T : Set (HSpace n)) (F : C(HSpace n,HSpace N)) =>
    ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ T →
      ∃ (e : ℕ) (P : Fin (N+1) → MvPolynomial (Fin (n+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (n+1) → ℂ, w ≠ 0 → projPt w ∈ T →
          (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)
  ∀ s N Y, SmoothProj N (s+1) Y →
    ∀ Z ⊆ Y, SmallSupport N s Z →
    ∃ (n : ℕ) (T : Set (HSpace n)) (F : C(HSpace n,HSpace N)),
      SmoothProj n (s+1) T ∧ MapsTo F T Y ∧ regular n N T F ∧
      (∃ (x : HSpace N) (U : Set (HSpace N)), x ∈ Y ∧ IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ Y ∩ U, ∃! t, t ∈ T ∧ F t = y) ∧
      ProjAlg n (T ∩ F ⁻¹' Z) ∧
      ∃ (r : ℕ) (D : Fin r → Set (HSpace n)), T ∩ F ⁻¹' Z = ⋃ i, D i ∧
        (∀ i, SmoothProj n s (D i)) ∧
        ∀ k : ℕ, ∀ t : Fin (k+1) → Fin r,
          ∃ (m : ℕ) (A : Fin m → Set (HSpace n)), (⋂ i, D (t i)) = ⋃ i, A i ∧
            (∀ i, ∃ e, SmoothProj n e (A i)) ∧ ∀ i j, i ≠ j → Disjoint (A i) (A j)

/-- Topological lifting into the inverse image modulo ambient boundaries. -/
def H3 : Prop :=
  ∀ n N d T Y, SmoothProj n d T → SmoothProj N d Y →
    ∀ F : C(HSpace n,HSpace N), MapsTo F T Y →
    (∃ (x : HSpace N) (U : Set (HSpace N)), x ∈ Y ∧ IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ Y ∩ U, ∃! t, t ∈ T ∧ F t = y) →
    ∀ Z ⊆ Y, ProjAlg N Z → ProjAlg n (T ∩ F ⁻¹' Z) →
    ∀ j ≤ 2*d, ∀ c : Chain j (HSpace N), ChainIn Z c → IsCycle c →
      ∃ u : Chain j (HSpace n), ChainIn (T ∩ F ⁻¹' Z) u ∧ IsCycle u ∧
        ∃ b, ChainIn Y b ∧ boundary j b =
          Finsupp.lmapDomain ℚ ℚ (fun v : Simplex j (HSpace n) => F.comp v) u - c

/-- Descent from a finite closed union to a single smooth component. -/
def H4 : Prop :=
  ∀ n N s k T X, 1 ≤ k → SmoothProj n (s+1) T → SmoothProj N (s+1) X →
    ∀ (r : ℕ) (D : Fin r → Set (HSpace n)), (∀ i, D i ⊆ T) →
    (∀ i, SmoothProj n s (D i)) →
    (∀ l : ℕ, ∀ t : Fin (l+1) → Fin r,
      ∃ (m : ℕ) (A : Fin m → Set (HSpace n)), (⋂ i, D (t i)) = ⋃ i, A i ∧
        (∀ i, ∃ e, SmoothProj n e (A i)) ∧ ∀ i j, i ≠ j → Disjoint (A i) (A j)) →
    ∀ F : C(HSpace n,HSpace N), MapsTo F T X →
    let f := Finsupp.lmapDomain ℚ ℚ (fun v : Simplex (2*k) (HSpace n) => F.comp v)
    (∀ i, ∀ v, ChainIn (D i) v → IsSmoothChain v → IsSmoothChain (f v)) →
    ∀ η : AmbientForm (HSpace N) (2*k), ContDiff ℝ 1 η →
    (∀ (U : Set (HChartSpace (s+1))) g, HolLiftInto X U g → ∀ u ∈ U, ∀ v,
      extDeriv η (projPt (g u)) ((fderiv ℝ (fun y => projPt (g y)) u) ∘ v) = 0) →
    (∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → ∃ q : ℚ, (q : ℝ) = (period η v).re) →
    ∀ a, ChainIn (⋃ i, D i) a → IsCycle a →
    ∀ y, ChainIn X y → IsSmoothChain y → IsCycle y → (period η y).re ≠ 0 →
    (∃ b, ChainIn X b ∧ boundary (2*k) b = f a - y) →
    ∃ i, ∃ u, ChainIn (D i) u ∧ IsSmoothChain u ∧ IsCycle u ∧ (period η (f u)).re ≠ 0

open OMA.R_wp_hodge_conjecture_R3_H2_R3 (chainIn_add push_agree smooth_push)

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R3_H2_R3.H1 := by
  intro support resolve transfer descend
  intro N s k X hk ks sx c ic sc zc hc η cl rat pos van
  obtain ⟨Z,sub,sz,u,iu,zu,y,iy,sy,zy,nz,b,ib,eb⟩ :=
    support N s k X hk ks sx c ic sc zc hc η cl rat pos van
  obtain ⟨n,T,F,st,ft,reg,one,alg,r,D,eq,sd,meet⟩ := resolve s N X sx Z sub sz
  obtain ⟨a,ia,za,w,iw,ew⟩ :=
    transfer n N (s+1) T X st sx F ft one Z sub sz.1 alg (2*k) (by omega) u iu zu
  rw [eq] at ia
  have inc (i) : D i ⊆ T := by
    have e : D i ⊆ T ∩ F ⁻¹' Z := eq.symm ▸ subset_iUnion D i
    exact e.trans inter_subset_left
  have regular (i) :
      ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ D i →
        ∃ (e : ℕ) (P : Fin (N+1) → MvPolynomial (Fin (n+1)) ℂ),
          (∀ j, (P j).IsHomogeneous e) ∧ (fun j => MvPolynomial.eval z (P j)) ≠ 0 ∧
          ∀ x : Fin (n+1) → ℂ, x ≠ 0 → projPt x ∈ D i →
            (fun j => MvPolynomial.eval x (P j)) ≠ 0 →
            projPt (fun j => MvPolynomial.eval x (P j)) = F (projPt x) := by
    intro z h m
    obtain ⟨e,P,t,a,b⟩ := reg z h (inc i m)
    exact ⟨e,P,t,a,fun x nx px => b x nx (inc i px)⟩
  have into (i) : MapsTo F (D i) X := fun x hx => ft (inc i hx)
  let f := Finsupp.lmapDomain ℚ ℚ (fun v : Simplex (2*k) (HSpace n) => F.comp v)
  have smooth (i) (v) (iv : ChainIn (D i) v) (sv : IsSmoothChain v) :
      IsSmoothChain (f v) := by
    obtain ⟨G,agree,cd,_,_⟩ :=
      OMA.R_wp_hodge_conjecture_R3_H2_R3.GeometricExtension.regular_extension n N s (D i) X F
        (sd i) sx (into i) (regular i)
    change IsSmoothChain (Finsupp.mapDomain (fun t : Simplex (2*k) (HSpace n) => F.comp t) v)
    rw [push_agree agree iv]
    exact smooth_push G cd sv
  have bound : ∃ p, ChainIn X p ∧ boundary (2*k) p = f a - y := by
    refine ⟨w+b,chainIn_add iw ib,?_⟩
    rw [map_add,ew,eb]
    change f a - u + (u - y) = f a - y
    abel
  obtain ⟨i,v,iv,sv,zv,hv⟩ :=
    descend n N s k T X hk st sx r D inc sd meet F ft smooth η (cl.1 1)
      (fun U g h x hx v => (cl.2 U g h x hx).1 v) rat a ia za y iy sy zy nz bound
  exact ⟨n,D i,F,sd i,into i,regular i,v,iv,sv,zv,hv⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1
end
