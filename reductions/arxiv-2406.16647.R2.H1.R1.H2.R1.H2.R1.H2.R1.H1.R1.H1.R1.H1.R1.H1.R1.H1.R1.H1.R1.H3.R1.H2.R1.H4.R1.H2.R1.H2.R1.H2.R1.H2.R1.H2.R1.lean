import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
theorem orderedPalette (B : Type) :
    let Q := Set B × (B → B → Prop)
    ∃ q : Q → Prop, ∀ R, q R ↔
      (∀ x ∈ R.1, R.2 x x) ∧ ∀ x ∈ R.1, ∀ y ∈ R.1, ∀ z ∈ R.1, R.2 x y → R.2 y z → R.2 x z := by
  intro Q
  exact ⟨_,fun _ => Iff.rfl⟩

theorem goodPalette (B : Type) :
    let Q := Set B × (B → B → Prop)
    ∃ q : Q → Prop, ∀ R, q R ↔
      ∀ f : ℕ → B, (∀ i, f i ∈ R.1) → ∃ i j, i < j ∧ R.2 (f i) (f j) := by
  intro Q
  exact ⟨_,fun _ => Iff.rfl⟩

theorem colourData (S B : Type) [TopologicalSpace S] :
    let Q := Set B × (B → B → Prop)
    let C := Set S × (Set S → List S) × (Set S → Prop) × Q × Q × (Set S → Q) × (Set S → B)
    let F := {x : S | ¬ ∃ A : Set S, IsOpen A ∧ x ∈ A ∧
      Nonempty (A ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    ∃ q : C → Prop, ∀ c, q c ↔
      (CompactSpace S ∧ T2Space S ∧ ∀ x : S, ∃ X : Set S, ∃ Y : Set (EuclideanHalfSpace 2),
        IsOpen X ∧ IsOpen Y ∧ x ∈ X ∧ Nonempty (X ≃ₜ Y)) ∧ ConnectedSpace S ∧
      (markedFrame S).choose c.1 c.2.1 c.2.2.1 ∧
      (orderedPalette B).choose c.2.2.2.1 ∧ (orderedPalette B).choose c.2.2.2.2.1 ∧
      (∀ s, (orderedPalette B).choose (c.2.2.2.2.2.1 s)) ∧
      (goodPalette B).choose c.2.2.2.1 ∧ (goodPalette B).choose c.2.2.2.2.1 ∧
      (∀ s ∈ (cellsOn S).exists.choose F c.1, (goodPalette B).choose (c.2.2.2.2.2.1 s)) ∧
      ∀ s ∈ {s ∈ (cellsOn S).exists.choose F c.1 | ¬ c.2.2.1 s},
        (c.2.2.2.2.2.1 s).1 = {c.2.2.2.2.2.2 s} := by
  intro Q C F
  exact ⟨_,fun _ => Iff.rfl⟩

theorem labelledData (S B : Type) [TopologicalSpace S] :
    let Q := Set B × (B → B → Prop)
    let C := Set S × (Set S → List S) × (Set S → Prop) × Q × Q × (Set S → Q) × (Set S → B)
    let P := Set S × Set S × (Set S → List S) × (Set S → B)
    let F := {x : S | ¬ ∃ A : Set S, IsOpen A ∧ x ∈ A ∧
      Nonempty (A ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    let E := (cellsOn S).exists.choose
    ∃ q : C → P → Prop, ∀ c p, q c p ↔
      (admissiblePainting S).exists.choose p.1 p.2.1 p.2.2.1 ∧
      (fitting S).choose c.1 c.2.1 c.2.2.1 p.1 p.2.1 p.2.2.1 ∧
      (∀ e ∈ E p.1 p.2.1, Disjoint e F → (closure e \ e).ncard = 2 → p.2.2.2 e ∈ c.2.2.2.1.1) ∧
      (∀ e ∈ E p.1 p.2.1, Disjoint e F → (closure e \ e).ncard = 3 → p.2.2.2 e ∈ c.2.2.2.2.1.1) ∧
      ∀ e ∈ E p.1 p.2.1, ∀ s ∈ E F c.1, (e ∩ F).Nonempty ∧ e ⊆ s → p.2.2.2 e ∈ (c.2.2.2.2.2.1 s).1 := by
  intro Q C P F E
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem colourExpansion (S B : Type) [TopologicalSpace S] :
    let Q := Set B × (B → B → Prop)
    let C := Set S × (Set S → List S) × (Set S → Prop) × Q × Q × (Set S → Q) × (Set S → B)
    let P := Set S × Set S × (Set S → List S) × (Set S → B)
    let F := {x : S | ¬ ∃ A : Set S, IsOpen A ∧ x ∈ A ∧
      Nonempty (A ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    let E := (cellsOn S).exists.choose
    ∃ q : C → P → P → (S → Set S) → (Set S → Set S) → Prop, ∀ c p r f g, q c p r f g ↔
      (plainInflations S).choose p.1 p.2.1 p.2.2.1 r.1 r.2.1 r.2.2.1 f g ∧
      (frameRespect S).choose c.1 p.1 p.2.1 g ∧
      (∀ e ∈ E p.1 p.2.1, Disjoint e F → (closure e \ e).ncard = 2 →
        c.2.2.2.1.2 (p.2.2.2 e) (r.2.2.2 (g e))) ∧
      (∀ e ∈ E p.1 p.2.1, Disjoint e F → (closure e \ e).ncard = 3 →
        c.2.2.2.2.1.2 (p.2.2.2 e) (r.2.2.2 (g e))) ∧
      ∀ e ∈ E p.1 p.2.1, ∀ s ∈ E F c.1, (e ∩ F).Nonempty ∧ e ⊆ s →
        (c.2.2.2.2.2.1 s).2 (p.2.2.2 e) (r.2.2.2 (g e)) := by
  intro Q C P F E
  exact ⟨_,fun _ _ _ _ _ => Iff.rfl⟩

theorem badPaintings (S B : Type) [TopologicalSpace S] :
    let Q := Set B × (B → B → Prop)
    let C := Set S × (Set S → List S) × (Set S → Prop) × Q × Q × (Set S → Q) × (Set S → B)
    let P := Set S × Set S × (Set S → List S) × (Set S → B)
    ∃ q : C → (ℕ → P) → Prop, ∀ c p, q c p ↔
      ∀ i j, i < j → ¬ ∃ f g, (colourExpansion S B).choose c (p i) (p j) f g ∧
        (linearInflations S).exists.choose (p i).1 (p i).2.1 (p i).2.2.1
          (p j).1 (p j).2.1 (p j).2.2.1 f g := by
  intro Q C P
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem alignedSigns (S B : Type) [TopologicalSpace S] :
    let P := Set S × Set S × (Set S → List S) × (Set S → B)
    ∃ q : (ℕ → P) → Prop, ∀ p, q p ↔
      (¬ ∃ ω, (coherentSign S).choose ω) ∨
      ∃ ω, (coherentSign S).choose ω ∧ ∀ i, ∀ e ∈ (cellsOn S).exists.choose (p i).1 (p i).2.1,
        (closure e \ e).ncard = 3 → ∀ a b c, (p i).2.2.1 e = [a,b,c] → ω (closure e) a b c := by
  intro P
  exact ⟨_,fun _ => Iff.rfl⟩
theorem fewerBorders (S T B : Type) [TopologicalSpace S] [TopologicalSpace T] :
    let Q := Set B × (B → B → Prop)
    let C := Set S × (Set S → List S) × (Set S → Prop) × Q × Q × (Set S → Q) × (Set S → B)
    let F := fun (Y : Type) [TopologicalSpace Y] =>
      {x : Y | ¬ ∃ A : Set Y, IsOpen A ∧ x ∈ A ∧
        Nonempty (A ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    let count := fun (Y : Type) [TopologicalSpace Y] => ((connectedComponentIn (F Y)) '' F Y).ncard
    ∃ q : C → Prop, ∀ c, q c ↔
      ∀ (M N : Type) [TopologicalSpace M] [TopologicalSpace N] d, (colourData M B).choose d →
        (∃ j D, (filledCuffs M N).choose j D) → Nonempty (N ≃ₜ T) →
        d.2.2.2.1 = c.2.2.2.1 → d.2.2.2.2.1 = c.2.2.2.2.1 → count M < count S →
        ¬ ∃ p : ℕ → Set M × Set M × (Set M → List M) × (Set M → B), (∀ i, (labelledData M B).choose d (p i)) ∧
          (badPaintings M B).choose d p ∧ (alignedSigns M B).choose p := by
  intro Q C F count
  exact ⟨_,fun _ => Iff.rfl⟩

theorem poleGap (S T : Type) [TopologicalSpace S] [TopologicalSpace T] :
    let E := (cellsOn T).exists.choose
    ∃ q : (S → T) → Set S → Set S → Set T → Set T → ℕ∞, ∀ j U V M N, q j U V M N =
      let poles := {x ∈ N \ j '' V | ¬ connectedComponentIn (j '' U)ᶜ x ⊆ range j}
      sInf {n : ℕ∞ | ∃ (X Y : Set T) (a b : T), (drawingSets T).choose X Y ∧
        a ∈ poles ∧ b ∈ poles ∧ a ≠ b ∧
        ((Y ⊆ N ∧ E X Y ⊆ E M N) ∧ ∃ L W, (walkData T).choose X Y a b L W ∧ L.Nodup ∧
          Y = {x | x ∈ L} ∧ E X Y = {e | e ∈ W}) ∧ n = ((E X Y).ncard / 2 : ℕ)} := by
  intro E
  exact ⟨_,fun _ _ _ _ _ => rfl⟩
set_option maxHeartbeats 1800000 in
theorem lowerOrder (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    let P := EuclideanSpace ℝ (Fin 2)
    let centre := fun i : ℕ => (!₂[3 * (i : ℝ), 0] : P)
    let mirror := fun u : P => (!₂[u 0, -u 1] : P)
    let base := fun n : ℕ => {p : OnePoint P | ∀ i < n, ∀ x : P, p = x → 1 ≤ dist x (centre i)}
    ∃ laws : Prop, laws ↔
    ∀ glue : (a b n : ℕ) → base n → base n → Prop,
    (∀ (a b n : ℕ) (x y : base n), glue a b n x y ↔
      (∃ i < a, ∃ u : P, ‖u‖ = 1 ∧ x.1 = ((centre (2*i) + u : P) : OnePoint P) ∧
          y.1 = ((centre (2*i+1) + mirror u : P) : OnePoint P)) ∨
      (∃ i < b, ∃ u : P, ‖u‖ = 1 ∧ x.1 = ((centre (2*a+i) + u : P) : OnePoint P) ∧
          y.1 = ((centre (2*a+i) - u : P) : OnePoint P))) →
    let EuclideanPlane := P
    let ClosedUnitDisc := Metric.closedBall (0 : P) 1
    let OpenUnitDisc := Metric.ball (0 : P) 1
    let ClosedCylinder := Set.Icc (1 : ℝ) 2 ×ˢ (Set.univ : Set Circle)
    let SurfaceModel := fun (a b c : ℕ) => Quot (glue a b (2*a+b+c))
    letI : ∀ a b c : ℕ, TopologicalSpace (SurfaceModel a b c) :=
      fun a b c => inferInstanceAs (TopologicalSpace (Quot (glue a b (2*a+b+c))))

    ∃ a b c a' b' c' : ℕ, Nonempty (X ≃ₜ SurfaceModel a b c) ∧ Nonempty (Y ≃ₜ SurfaceModel a' b' c') ∧
      a ≤ a' ∧ b ≤ b' ∧ 4 * a + 2 * b + c < 4 * a' + 2 * b' + c' := by
  intro P centre mirror base
  exact ⟨_,Iff.rfl⟩
theorem smallerSurfaces (T : Type) [TopologicalSpace T] :
    ∃ q : Prop, q ↔ ∀ (M N : Type) [TopologicalSpace M] [TopologicalSpace N] (B : Type)
      c, (colourData M B).choose c → (∃ j D, (filledCuffs M N).choose j D) →
      (lowerOrder N T).choose →
      ¬ ∃ p : ℕ → Set M × Set M × (Set M → List M) × (Set M → B),
        (∀ i, (labelledData M B).choose c (p i)) ∧ (badPaintings M B).choose c p := by
  exact ⟨_,Iff.rfl⟩

theorem poleGrowth :
    ∃ q : Prop, q ↔ ∀ (S T : Type) [TopologicalSpace S] [T2Space S] [TopologicalSpace T] [T2Space T]
      (B : Type) [Infinite B] (j : S → T) (D : Set S → Set T) c,
      (filledCuffs S T).choose j D → (colourData S B).choose c →
      (fewerBorders S T B).choose c →
      ∀ p : ℕ → Set S × Set S × (Set S → List S) × (Set S → B),
      (∀ i, (labelledData S B).choose c (p i)) →
      (badPaintings S B).choose c p → (alignedSigns S B).choose p →
      ∀ M N : ℕ → Set T,
      (∀ i, (radialGrid T).choose (j '' (p i).1) (j '' (p i).2.1) (M i) (N i)) →
      ∀ n : ℕ, ∃ h, ∀ i ≥ h, (n : ℕ∞) < (poleGap S T).choose j (p i).1 (p i).2.1 (M i) (N i) := by
  exact ⟨_,Iff.rfl⟩

theorem orderGrowth :
    ∃ q : Prop, q ↔ ∀ (S T : Type) [TopologicalSpace S] [T2Space S] [TopologicalSpace T] [T2Space T]
      (B : Type) [Infinite B] (j : S → T) (D : Set S → Set T) c,
      (filledCuffs S T).choose j D → (colourData S B).choose c →
      (smallerSurfaces T).choose → (fewerBorders S T B).choose c →
      ∀ p : ℕ → Set S × Set S × (Set S → List S) × (Set S → B),
      (∀ i, (labelledData S B).choose c (p i)) →
      (badPaintings S B).choose c p → (alignedSigns S B).choose p →
      ∀ M N : ℕ → Set T,
      (∀ i, (radialGrid T).choose (j '' (p i).1) (j '' (p i).2.1) (M i) (N i)) →
      ∀ n : ℕ, ∃ h, ∀ i ≥ h, (n : ℕ∞) < (radialOrder T).choose (M i) (N i) := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → arcSystems.choose →
  featureCover.choose → poleGrowth.choose ∧ orderGrowth.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → planeCriteria.choose → arcSystems.choose →
  turnLinear.choose → metricFacts.choose → connectDiscs.choose → featureCover.choose →
  poleGrowth.choose → orderGrowth.choose → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose

theorem main : H1 → H2 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun a b e f p x g m d k => b e f p x g m d k (a e f x k).1 (a e f x k).2
end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
