import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1

/-!
# Restricting a pure detector through a hyperplane pencil

Reduction of wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.
Credit: @drdedge. Parent formulation: @William7743.
Root statement: @Hennyrick. R2: @matthewalbert-tech.

The restriction viewpoint is classical. See R. P. Thomas, Nodes and the
Hodge conjecture, https://arxiv.org/abs/math/0212216. Here we separate
the primitive middle degree from two questions involving a pencil.

H2 asks for a lower-degree form on X. For each fixed source map on
which the original form vanishes in cohomology, detection of the lower
form through that map in members of the pencil is confined to finitely
many parameters. The exceptional set may depend on the map. The
classical motivation is hard Lefschetz followed by the global invariant
cycle theorem on a resolution of the restricted pencil.

H3 is a spreading question about an arbitrary closed form. It asks to
factor detection over infinitely many pencil members through one fixed
map. The intended approach is to parameterize graphs and cut a
dominating family down to a curve. No assumption on Hodge type or
rationality is made in H3.

The implication proved here uses induction on k. A nonzero restriction
to a smooth divisor is handled by the identity map. Otherwise, restrict
the lower form to each good pencil member. Apply the induction hypothesis
there and spread the resulting detections. The resulting fixed source
cannot be invisible by H2. H4 is the elementary dummy-coordinate lemma
used to pass the literal tangent tests along inclusions.
-/

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators ContDiff

namespace OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1

/-- Primitive middle degree, after excluding smooth divisor detection. -/
def H1 : Prop :=
  ∀ (n j : ℕ) (X : Set (HSpace n)), SmoothProj n (j+1) X →
  ∀ k : ℕ, k+1 ≤ j → j+1 = 2*k →
  ∀ α : AmbientForm (HSpace n) (2*k),
  ((∀ l : ℕ, ContDiff ℝ l α) ∧
  (∀ (V : Set (HChartSpace (j+1))) g, HolLiftInto X V g → ∀ y ∈ V,
    let f := fun t => projPt (g t)
    let D := fderiv ℝ f y
    (∀ v : Fin (2*k+1) → HChartSpace (j+1),
      extDeriv α (f y) (fun i => D (v i)) = 0) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace (j+1),
      α (f y) (fun i => D (z • v i)) =
        (z ^ k * (star z) ^ k) * α (f y) (fun i => D (v i))) ∧
  (∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
    ∃ q : ℚ, (q:ℂ) = period α u)) →
  (∃ u : Chain (2*k) (HSpace n), ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
    period α u ≠ 0) →
  (∀ Y : Set (HSpace n), Y ⊆ X → SmallSupport n j Y → SmoothProj n j Y →
    ¬ (∃ u : Chain (2*k) (HSpace n), ChainIn Y u ∧ IsSmoothChain u ∧ IsCycle u ∧
    period α u ≠ 0)) →
  ∃ (A : Set (HSpace n)) (m : ℕ) (M : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
    A ⊆ X ∧ SmallSupport n j A ∧ SmoothProj m (j) M ∧ MapsTo F M A ∧
    (∀ l : ℕ, ContDiff ℝ l F) ∧
    (∀ (V : Set (HChartSpace j)) g, HolLiftInto M V g → ∀ y ∈ V,
      ∃ W : Set (HChartSpace (j+1)), ∃ p u, HolLiftInto X W p ∧ u ∈ W ∧
        F (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace j, ∃ w : HChartSpace (j+1), ∀ z : ℂ,
          fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)) ∧
    ∃ u : Chain (2*k) (HSpace m), ChainIn M u ∧ IsSmoothChain u ∧ IsCycle u ∧
      period α (Finsupp.mapDomain (fun s : Simplex (2*k) (HSpace m) => F.comp s) u) ≠ 0

/-- A Lefschetz predecessor and its restriction to pencils on fixed sources. -/
def H2 : Prop :=
  ∀ (n j : ℕ) (X : Set (HSpace n)), SmoothProj n (j+2) X →
  ∀ k : ℕ, k+1 ≤ j → j+2 < 2*(k+1) →
  let Pure := fun r (a : AmbientForm (HSpace n) (2*r)) =>
    (∀ l : ℕ, ContDiff ℝ l a) ∧
    (∀ (V : Set (HChartSpace (j+2))) g, HolLiftInto X V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*r+1) → HChartSpace (j+2), extDeriv a (f y) (fun i => D (v i)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*r) → HChartSpace (j+2), a (f y) (fun i => D (z • v i)) =
        (z^r * (star z)^r) * a (f y) (fun i => D (v i))) ∧
    ∀ u, ChainIn X u → IsSmoothChain u → IsCycle u → ∃ q : ℚ, (q:ℂ) = period a u
  let Hit := fun m r (a : AmbientForm (HSpace m) (2*r)) (D : Set (HSpace m)) =>
    ∃ u, ChainIn D u ∧ IsSmoothChain u ∧ IsCycle u ∧ period a u ≠ 0
  ∀ a, Pure (k+1) a → Hit n (k+1) a X →
  (∀ D, D ⊆ X → SmallSupport n (j+1) D → SmoothProj n (j+1) D → ¬ Hit n (k+1) a D) →
  ∃ b, ∃ A B : Fin (n+1) → ℂ,
  let Y := fun t : ℂ => {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
    (∑ i, A i * z i) = t * (∑ i, B i * z i)}
  Pure k b ∧
  (∃ E : Set ℂ, E.Finite ∧ ∀ t ∉ E, SmoothProj n (j+1) (Y t) ∧ Hit n k b (Y t)) ∧
  ∀ (m : ℕ) (M : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
    SmoothProj m (j+1) M → MapsTo F M X →
    (∀ l : ℕ, ContDiff ℝ l F) →
    (∀ (V : Set (HChartSpace (j+1))) g, HolLiftInto M V g → ∀ y ∈ V,
      ∃ W p u, HolLiftInto X (d := j+2) W p ∧ u ∈ W ∧ F (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace (j+1), ∃ w : HChartSpace (j+2), ∀ z : ℂ,
          fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)) →
    ¬ Hit m (k+1) (fun x => (a (F x)).compContinuousLinearMap (fderiv ℝ F x)) M →
    ∃ E : Set ℂ, E.Finite ∧ ∀ t ∉ E,
      ¬ Hit m k (fun x => (b (F x)).compContinuousLinearMap (fderiv ℝ F x)) (M ∩ F ⁻¹' Y t)


/-- Spread a family of detecting graphs. Only closedness is required. -/
def H3 : Prop :=
  ∀ (n j : ℕ) (X : Set (HSpace n)), SmoothProj n (j+2) X →
  ∀ (k : ℕ) (β : AmbientForm (HSpace n) (2*k)), (∀ l : ℕ, ContDiff ℝ l β) →
  (∀ (V : Set (HChartSpace (j+2))) g, HolLiftInto X V g → ∀ y ∈ V,
    ∀ v : Fin (2*k+1) → HChartSpace (j+2),
      extDeriv β (projPt (g y)) (fun i => fderiv ℝ (fun t => projPt (g t)) y (v i)) = 0) →
  ∀ A B : Fin (n+1) → ℂ,
  let Y := fun t : ℂ => {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
    (∑ i, A i * z i) = t * (∑ i, B i * z i)}
  (∃ E : Set ℂ, E.Finite ∧ ∀ t ∉ E, SmoothProj n (j+1) (Y t) ∧
    ∃ (s : ℕ) (Z : Set (HSpace s)) (G : C(HSpace s,HSpace n)),
      SmoothProj s j Z ∧ MapsTo G Z (Y t) ∧ (∀ l : ℕ, ContDiff ℝ l G) ∧
      (∀ (V : Set (HChartSpace j)) g, HolLiftInto Z V g → ∀ y ∈ V,
        ∃ W p u, HolLiftInto (Y t) (d := j+1) W p ∧ u ∈ W ∧ G (projPt (g y)) = projPt (p u) ∧
          ∀ v : HChartSpace j, ∃ w : HChartSpace (j+1), ∀ z : ℂ,
            fderiv ℝ G (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
              fderiv ℝ (fun t => projPt (p t)) u (z • w)) ∧
      ∃ u, ChainIn Z u ∧ IsSmoothChain u ∧ IsCycle u ∧
        period β (Finsupp.mapDomain (fun r : Simplex (2*k) (HSpace s) => G.comp r) u) ≠ 0) →
  ∃ (D : Set (HSpace n)) (m : ℕ) (M : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
    D ⊆ X ∧ SmallSupport n (j+1) D ∧ SmoothProj m (j+1) M ∧ MapsTo F M D ∧
    (∀ l : ℕ, ContDiff ℝ l F) ∧
    (∀ (V : Set (HChartSpace (j+1))) g, HolLiftInto M V g → ∀ y ∈ V,
      ∃ W p u, HolLiftInto X (d := j+2) W p ∧ u ∈ W ∧ F (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace (j+1), ∃ w : HChartSpace (j+2), ∀ z : ℂ,
          fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)) ∧
    ∀ E : Set ℂ, E.Finite → ∃ t ∉ E,
      ∃ u, ChainIn (M ∩ F ⁻¹' Y t) u ∧ IsSmoothChain u ∧ IsCycle u ∧
        period (fun x => (β (F x)).compContinuousLinearMap (fderiv ℝ F x)) u ≠ 0


/-- Extension of lifted tangent directions along an inclusion. -/
def H4 : Prop :=
  ∀ (n j : ℕ) (X Y : Set (HSpace n)), Y ⊆ X →
  ∀ (V : Set (HChartSpace j)) g, HolLiftInto Y V g → ∀ y ∈ V,
    ∃ W : Set (HChartSpace (j+1)), ∃ p u, HolLiftInto X W p ∧ u ∈ W ∧
      projPt (g y) = projPt (p u) ∧
      ∀ v : HChartSpace j, ∃ w : HChartSpace (j+1), ∀ z : ℂ,
        fderiv ℝ (fun t => projPt (g t)) y (z • v) =
          fderiv ℝ (fun t => projPt (p t)) u (z • w)

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1.H4 := by
  intro middle lower spread lift n j X hx k
  induction k generalizing j X with
  | zero => intro _ _; omega
  | succ k ih =>
    intro range high α da ca ra nz
    by_cases van : (∀ Y : Set (HSpace n), Y ⊆ X → SmallSupport n j Y → SmoothProj n j Y →
        ¬ (∃ u : Chain (2*(k+1)) (HSpace n), ChainIn Y u ∧ IsSmoothChain u ∧ IsCycle u ∧
        period α u ≠ 0))
    · rcases lt_or_eq_of_le high with lt | eq
      · cases j with
        | zero => omega
        | succ j =>
          obtain ⟨β,A,B,⟨db,cb,rb⟩,⟨E,finite,good⟩,cut⟩ :=
            lower n j X hx k (by omega) lt α ⟨da,ca,ra⟩ nz van
          let Y := fun t : ℂ => {x ∈ X | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
              (∑ i, A i * z i) = t * (∑ i, B i * z i)}
          have sub (t : ℂ) : Y t ⊆ X := fun _ h => h.1
          have many : ((∃ E : Set ℂ, E.Finite ∧ ∀ t ∉ E, SmoothProj n (j+1) (Y t) ∧
              ∃ (s : ℕ) (Z : Set (HSpace s)) (G : C(HSpace s,HSpace n)),
                SmoothProj s j Z ∧ MapsTo G Z (Y t) ∧ (∀ l : ℕ, ContDiff ℝ l G) ∧
                (∀ (V : Set (HChartSpace j)) g, HolLiftInto Z V g → ∀ y ∈ V,
                  ∃ W p u, HolLiftInto (Y t) (d := j+1) W p ∧ u ∈ W ∧ G (projPt (g y)) = projPt (p u) ∧
                    ∀ v : HChartSpace j, ∃ w : HChartSpace (j+1), ∀ z : ℂ,
                      fderiv ℝ G (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
                        fderiv ℝ (fun t => projPt (p t)) u (z • w)) ∧
                ∃ u, ChainIn Z u ∧ IsSmoothChain u ∧ IsCycle u ∧
                  period β (Finsupp.mapDomain (fun r : Simplex (2*k) (HSpace s) => G.comp r) u) ≠ 0)) := by
            refine ⟨E,finite,?_⟩
            intro t ht
            obtain ⟨hy,ny⟩ := good t ht
            have detect := ih j (Y t) hy (by omega) (by omega) β db
            specialize detect ?_ ?_ ny
            · intro V g hg y hy'
              obtain ⟨W,p,u,hp,hu,e,h⟩ := lift n (j+1) X (Y t) (sub t) V g hg y hy'
              choose w hw using h
              have ev (v : HChartSpace (j+1)) := hw v 1
              simp only [one_smul] at ev
              obtain ⟨cl,ty⟩ := cb W p hp u hu
              constructor
              · intro v
                simpa only [e,ev,Function.comp_def] using cl (fun i => w (v i))
              · intro z hz v
                simpa only [e,hw,ev,Function.comp_def] using ty z hz (fun i => w (v i))
            · exact fun c hc => rb c (fun s hs x => sub t (hc s hs x))
            obtain ⟨D,s,Z,G,dsub,_,hz,gm,gd,gt,gn⟩ := detect
            exact ⟨hy,s,Z,G,hz,fun _ h => dsub (gm h),gd,gt,gn⟩
          obtain ⟨D,m,M,F,dsub,sm,hm,fm,fd,ft,inf⟩ :=
            spread n j X hx k β db (fun V g hg y hy => (cb V g hg y hy).1) A B many
          refine ⟨D,m,M,F,dsub,sm,hm,fm,fd,ft,?_⟩
          by_contra no
          obtain ⟨E',fin,zero⟩ := cut m M F hm (fun _ h => dsub (fm h)) fd ft (by
            rintro ⟨u,hu,su,zu,nu⟩
            refine no ⟨u,hu,su,zu,?_⟩
            rw [OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1.period_push
              (contDiff_infty.mpr fd) su]
            exact nu)
          obtain ⟨t,ht,pos⟩ := inf E' fin
          exact zero t ht pos
      · exact middle n j X hx (k+1) range eq α ⟨da,ca,ra⟩ nz van
    · simp only [not_forall, not_not] at van
      obtain ⟨Y,sub,sm,hy,c,hc,sc,zc,pc⟩ := van
      refine ⟨Y,n,Y,ContinuousMap.id _,sub,sm,hy,fun _ h => h,
        fun _ => contDiff_id,?_,c,hc,sc,zc,?_⟩
      · intro V g hg y hy'
        obtain ⟨W,p,u,hp,hu,e,h⟩ := lift n j X Y sub V g hg y hy'
        refine ⟨W,p,u,hp,hu,e,?_⟩
        intro v
        obtain ⟨w,hw⟩ := h v
        refine ⟨w,fun z => ?_⟩
        change fderiv ℝ id _ _ = _
        rw [fderiv_id]
        exact hw z
      · change period α (Finsupp.mapDomain id c) ≠ 0
        rw [Finsupp.mapDomain_id]
        exact pc

end OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1
