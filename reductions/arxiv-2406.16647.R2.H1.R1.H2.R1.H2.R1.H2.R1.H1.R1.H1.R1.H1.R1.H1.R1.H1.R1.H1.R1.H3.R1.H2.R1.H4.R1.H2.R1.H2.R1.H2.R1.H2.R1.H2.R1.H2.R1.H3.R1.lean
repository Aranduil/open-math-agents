import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
theorem disjointData (S B : Type) [TopologicalSpace S] :
    let Q := Set B × (B → B → Prop)
    let C := Set S × (Set S → List S) × (Set S → Prop) × Q × Q × (Set S → Q) × (Set S → B)
    let F := {x : S | ¬ ∃ A : Set S, IsOpen A ∧ x ∈ A ∧
      Nonempty (A ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    let sides := fun c : C => (cellsOn S).exists.choose F c.1
    ∃ q : C → Prop, ∀ c, q c ↔
      let a := c.2.2.2.1.1
      let b := c.2.2.2.2.1.1
      let d := fun s => (c.2.2.2.2.2.1 s).1
      Disjoint a b ∧ (∀ s ∈ sides c, Disjoint a (d s)) ∧ (∀ s ∈ sides c, Disjoint b (d s)) ∧
      ∀ s ∈ sides c, ∀ t ∈ sides c, s ≠ t → Disjoint (d s) (d t) := by
  intro Q C F sides
  exact ⟨_,fun _ => Iff.rfl⟩

theorem containedRows (S : Type) :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    ∃ q : R → R → Prop, ∀ A B, q A B ↔
      A.val.1 ⊆ B.val.1 ∧ A.val.2.1 ⊆ B.val.2.1 ∧
      ∀ e ∈ A.val.2.1, {v | B.val.2.2 e v} = {v | A.val.2.2 e v} := by
  intro R
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem legalLocation (S : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let A := R × R × List S
    ∃ q : Set S → Set S → Set A → Prop, ∀ U V L, q U V L ↔
      let E := (cellsOn S).exists.choose U V
      ∃ G : R, G.val = (V,E,fun e v => e ∈ E ∧ v ∈ V ∧ v ∈ closure e \ e) ∧ L.Finite ∧
        (∀ a ∈ L, (separationsOn S (Set S)).exists.choose G a.1 a.2.1 ∧
          a.2.2.Nodup ∧ {v | v ∈ a.2.2} = a.1.val.1 ∩ a.2.1.val.1) ∧
        ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (containedRows S).choose a.1 b.2.1 := by
  intro R A
  exact ⟨_,fun _ _ _ => Iff.rfl⟩

theorem coreSets (S : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let A := R × R × List S
    ∃ q : Set S → Set S → Set A → Set S × Set (Set S), ∀ U V L, q U V L =
      ({v ∈ V | ∀ a ∈ L, v ∈ a.2.1.val.1},
       {e ∈ (cellsOn S).exists.choose U V | ∀ a ∈ L, e ∈ a.2.1.val.2.1}) := by
  intro R A
  exact ⟨_,fun _ _ _ => rfl⟩

theorem outlineData (S B : Type) [TopologicalSpace S] :
    let Q := Set B × (B → B → Prop)
    let C := Set S × (Set S → List S) × (Set S → Prop) × Q × Q × (Set S → Q) × (Set S → B)
    let P := Set S × Set S × (Set S → List S) × (Set S → B)
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let A := R × R × List S
    let F := {x : S | ¬ ∃ D : Set S, IsOpen D ∧ x ∈ D ∧
      Nonempty (D ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    let d := fun e : Set S => closure e \ e
    let E := (cellsOn S).exists.choose
    let adj := fun U V : Set S => (⟨fun x y => x ≠ y ∧ x ∈ V ∧ y ∈ V ∧ ∃ e ∈ E U V, x ∈ d e ∧ y ∈ d e,
      ⟨fun _ _ ⟨h,hx,hy,e,he,hxe,hye⟩ => ⟨h.symm,hy,hx,e,he,hye,hxe⟩⟩,
      ⟨fun _ h => h.1 rfl⟩⟩ : SimpleGraph S)
    ∃ q : C → P × Set A → P × Set A → (A → A) → Prop, ∀ c X Y τ, q c X Y τ ↔
      let H := (coreSets S).choose X.1.1 X.1.2.1 X.2
      let K := (coreSets S).choose Y.1.1 Y.1.2.1 Y.2
      let m := fun (p : Q) x y => x ∈ p.1 ∧ y ∈ p.1 ∧ p.2 x y
      let r := fun x y => m c.2.2.2.1 x y ∨ m c.2.2.2.2.1 x y ∨
        ∃ s ∈ E F c.1, m (c.2.2.2.2.2.1 s) x y
      (∀ a ∈ X.2, τ a ∈ Y.2) ∧ InjOn τ X.2 ∧ ∃ (f : S → Set S) (g : Set S → Set S),
        ((∀ e ∈ H.2, g e ∈ E Y.1.1 Y.1.2.1) ∧
        (∀ e ∈ H.2, (d (g e)).ncard = (d e).ncard) ∧ InjOn g H.2 ∧
        (∀ v ∈ H.1, (f v).Nonempty) ∧ (∀ v ∈ H.1, f v ⊆ Y.1.2.1) ∧
        (∀ v ∈ H.1, ((adj Y.1.1 Y.1.2.1).induce (f v)).Preconnected) ∧
        (∀ u ∈ H.1, ∀ v ∈ H.1, u ≠ v → Disjoint (f u) (f v)) ∧
        ∀ e ∈ H.2, ∀ (i : ℕ) (h : i < (X.1.2.2.1 e).length) (k : i < (Y.1.2.2.1 (g e)).length),
          (Y.1.2.2.1 (g e))[i] ∈ f (X.1.2.2.1 e)[i]) ∧
        (∀ e ∈ H.2, g e ∈ K.2) ∧
        (∀ a ∈ X.2, (τ a).2.2.length = a.2.2.length ∧
          ∀ (i : ℕ) (h : i < a.2.2.length) (k : i < (τ a).2.2.length), (τ a).2.2[i] ∈ f a.2.2[i]) ∧
        (∀ a ∈ X.2, ∀ v ∈ H.1, (f v ∩ (τ a).1.val.1).ncard ≤ 1) ∧
        (∀ e ∈ H.2, r (X.1.2.2.2 e) (Y.1.2.2.2 (g e))) := by
  intro Q C P R A F d E adj
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem stableLocations (S B : Type) [TopologicalSpace S] :
    let Q := Set B × (B → B → Prop)
    let C := Set S × (Set S → List S) × (Set S → Prop) × Q × Q × (Set S → Q) × (Set S → B)
    let P := Set S × Set S × (Set S → List S) × (Set S → B)
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let A := R × R × List S
    ∃ q : C → Set (P × Set A) → Prop, ∀ c M, q c M ↔
      ∀ (D : Type) (Ω : Set D × (D → D → Prop)), (orderedPalette D).choose Ω →
        (goodPalette D).choose Ω → ∀ X : ℕ → P × Set A,
        (∀ i, X i ∈ M ∧ (labelledData S B).choose c (X i).1 ∧
          (legalLocation S).choose (X i).1.1 (X i).1.2.1 (X i).2) →
        ∀ ξ : ℕ → A → D, (∀ i, ∀ a ∈ (X i).2, ξ i a ∈ Ω.1) →
        ∃ i j, i < j ∧ ∃ τ : A → A, (outlineData S B).choose c (X i) (X j) τ ∧
          ∀ a ∈ (X i).2, Ω.2 (ξ i a) (ξ j (τ a)) := by
  intro Q C P R A
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem minimalCut (S : Type) :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let W := Set S → Set (Set S) → Set S → Set (Set S) → ℕ ×ₗ ℝ ×ₗ ℝ
    ∃ q : W → Set (R × R) → Set (R × R) → R → R → Prop, ∀ w T T' a b, q w T T' a b ↔
      let r := fun u v : R => w u.val.1 u.val.2.1 v.val.1 v.val.2.1
      ((a,b) ∈ T ∧ (b,a) ∈ T') ∧ ∀ u v, ((u,v) ∈ T ∧ (v,u) ∈ T') → r a b ≤ r u v := by
  intro R W
  exact ⟨_,fun _ _ _ _ _ => Iff.rfl⟩

theorem isolatesAt (S : Type) :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let A := R × R × List S
    let W := Set S → Set (Set S) → Set S → Set (Set S) → ℕ ×ₗ ℝ ×ₗ ℝ
    ∃ q : R → W → Set A → ℕ → ℕ → Set (R × R) → Prop, ∀ G w L θ k T, q G w L θ k T ↔
      (∀ a ∈ L, (a.1,a.2.1) ∈ T) ∧ sSup ((fun a : A => (a.1.val.1 ∩ a.2.1.val.1).ncard) '' L) < θ ∧
      θ ≤ k ∧ ∀ a ∈ L, ∀ n M, (tanglesOn S (Set S)).exists.choose G n M → θ ≤ n →
        (a.2.1,a.1) ∈ M → ∀ u v, (minimalCut S).choose w T M u v →
          (containedRows S).choose u a.1 ∧ (containedRows S).choose a.2.1 v := by
  intro R A W
  exact ⟨_,fun _ _ _ _ _ _ => Iff.rfl⟩

theorem placement :
    ∃ q : Prop, q ↔ ∀ (S T B : Type) [TopologicalSpace S] [T2Space S] [TopologicalSpace T] [T2Space T]
      (j : S → T) (D : Set S → Set T), (filledCuffs S T).choose j D →
      ∀ c, (colourData S B).choose c → (disjointData S B).choose c →
      ∀ p : ℕ → Set S × Set S × (Set S → List S) × (Set S → B), (∀ i : ℕ, (labelledData S B).choose c (p i)) →
      ∀ (M N : ℕ → Set T) (x : ℕ → Set T → ℝ) (y : ℕ → S → ℝ),
        (∀ i, (radialGrid T).choose (j '' (p i).1) (j '' (p i).2.1) (M i) (N i)) →
        (∀ i, (tieWeights S T).choose j (p i).2.1 (M i) (N i) (x i) (y i)) →
        ∀ θ : ℕ, 1 ≤ θ → ∀ Z, (stableLocations S B).choose c Z →
        (∀ i k G W,
          let U := (p i).1
          let V := (p i).2.1
          let E := (cellsOn S).exists.choose U V
          (tanglesOn S (Set S)).exists.choose G k W →
          G.val = (V,E,fun e v => e ∈ E ∧ v ∈ V ∧ v ∈ closure e \ e) → θ ≤ k →
          ∃ L, (legalLocation S).choose U V L ∧ (p i,L) ∈ Z ∧
            (isolatesAt S).choose G ((cutsWeight S T).choose j U V (M i) (N i) (x i) (y i)) L θ k W) →
        ∃ i l, i < l ∧ ∃ f g, (colourExpansion S B).choose c (p i) (p l) f g := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := surfaceFacts.choose → widthBounds.choose → radialRanks.choose → placement.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → planeCriteria.choose → arcSystems.choose →
  turnLinear.choose → metricFacts.choose → connectDiscs.choose → featureCover.choose →
  poleGrowth.choose → orderGrowth.choose → radialRanks.choose → placement.choose → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose

theorem main : H1 → H2 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 :=
  fun a b e f p x g m d k i j u v => b e f p x g m d k i j v (a f u v)
end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
