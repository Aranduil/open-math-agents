import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Prod.Lex
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
theorem treeData (α β ι : Type) [Fintype ι] :
    let R := ↥(finiteIncidences α β).exists.choose
    let sub := fun (V : Set α) (E : Set β) (I : β → α → Prop) (G : R) =>
      V ⊆ G.val.1 ∧ E ⊆ G.val.2.1 ∧ ∀ e ∈ E, {v | G.val.2.2 e v} = {v | I e v}
    ∃ q : R → SimpleGraph ι → (ι → R) → Prop, ∀ G T d, q G T d ↔
      T.IsTree ∧ (∀ i, sub (d i).val.1 (d i).val.2.1 (d i).val.2.2 G) ∧
      ((⋃ i ∈ (Finset.univ : Finset ι), (d i).val.1), (⋃ i ∈ (Finset.univ : Finset ι), (d i).val.2.1),
        fun e v => ∃ i ∈ (Finset.univ : Finset ι), (d i).val.2.2 e v) = G.val ∧
      (∀ i j, i ≠ j → (d i).val.2.1 ∩ (d j).val.2.1 = ∅) ∧
      ∀ i j k, (∀ p : T.Walk i k, p.IsPath → j ∈ p.support) →
        sub ((d i).val.1 ∩ (d k).val.1) ((d i).val.2.1 ∩ (d k).val.2.1)
          (fun e v => (d i).val.2.2 e v ∧ (d k).val.2.2 e v) (d j) := by
  intro R sub
  exact ⟨_,fun _ _ _ => Iff.rfl⟩

theorem widthBounds :
    ∃ q : Prop, q ↔ ∀ (α β : Type),
      let R := ↥(finiteIncidences α β).exists.choose
      ∀ G : R,
      let t := sSup {k : ℕ | ∃ W, (tanglesOn α β).exists.choose G k W}
      let w := sInf {n : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (d : ι → R),
        (treeData α β ι).choose G T d ∧ sSup (Set.range fun i => (d i).val.1.ncard) = n}
      t ≤ w ∧ 2*w ≤ 3*t := by
  exact ⟨_,Iff.rfl⟩
theorem tieWeights (S T : Type) [TopologicalSpace S] [TopologicalSpace T] :
    let E := (cellsOn T).exists.choose
    ∃ q : (S → T) → Set S → Set T → Set T → (Set T → ℝ) → (S → ℝ) → Prop, ∀ j V M N x y,
      q j V M N x y ↔ (∀ e ∈ E M N, 0 < x e) ∧ (∀ v ∈ V, 0 < y v) ∧
        (∀ (a : Set T → ℚ) (b : S → ℚ),
          ∑ᶠ e ∈ E M N, (a e : ℝ) * x e = ∑ᶠ v ∈ V, (b v : ℝ) * y v →
          (∀ e ∈ E M N, a e = 0) ∧ (∀ v ∈ V, b v = 0)) ∧
        ∀ e ∈ E M N, ∀ f ∈ E M N, Disjoint e (range j) → f ⊆ range j → x e < x f := by
  intro E
  exact ⟨_,fun _ _ _ _ _ _ => Iff.rfl⟩

theorem cutsWeight (S T : Type) [TopologicalSpace S] [TopologicalSpace T] :
    let E := (cellsOn S).exists.choose
    let d := fun A : Set S => closure A \ A
    let F := fun (Y : Type) [TopologicalSpace Y] =>
      {x : Y | ¬ ∃ A : Set Y, IsOpen A ∧ x ∈ A ∧
        Nonempty (A ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    let D := fun A : Set S => Subtype.val '' F A
    let side := fun U V f c => c ∈ E U V ∧
      (((d c).ncard = 2 ∧ f = c) ∨ ((d c).ncard = 3 ∧ f ∈ E (D (closure c)) (d c)))
    ∃ q : (S → T) → Set S → Set S → Set T → Set T → (Set T → ℝ) → (S → ℝ) →
      Set S → Set (Set S) → Set S → Set (Set S) → ℕ ×ₗ ℝ ×ₗ ℝ,
      ∀ j U V M N x y A B C R, q j U V M N x y A B C R =
      let splits := fun e : Set T => ∃ (v : S) (w : T), v ∈ V ∧ w ∈ N \ j '' V ∧
        closure e ∩ N = {j v,w} ∧
        ∃ f g c t : Set S, f ≠ g ∧ side U V f c ∧ side U V g t ∧ v ∈ d f ∧ v ∈ d g ∧
          j '' f ⊆ frontier (connectedComponentIn (j '' U)ᶜ w) ∧
          j '' g ⊆ frontier (connectedComponentIn (j '' U)ᶜ w) ∧
          ((c ∈ B ∧ t ∈ R) ∨ (c ∈ R ∧ t ∈ B))
      toLex ((A ∩ C).ncard,toLex ((∑ᶠ e ∈ {e ∈ (cellsOn T).exists.choose M N | splits e}, x e),
        ∑ᶠ v ∈ A ∩ C, y v)) := by
  intro E d F D side
  exact ⟨_,fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

theorem rankedCuts (S : Type) :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let L := ℕ ×ₗ ℝ ×ₗ ℝ
    ∃ q : R → (Set S → Set (Set S) → Set S → Set (Set S) → L) → Prop, ∀ H w,
      q H w ↔
        let v := fun A : R => A.val.1
        let e := fun A : R => A.val.2.1
        let r := fun A B => w (v A) (e A) (v B) (e B)
        ∀ A B C D, (separationsOn S (Set S)).exists.choose H A B →
          (separationsOn S (Set S)).exists.choose H C D →
          (r A B = r C D ↔ (A = C ∧ B = D) ∨ (A = D ∧ B = C)) ∧
          (w (v A ∪ v C) (e A ∪ e C) (v B ∩ v D) (e B ∩ e D) ≤ r A B ∨
            w (v A ∩ v C) (e A ∩ e C) (v B ∪ v D) (e B ∪ e D) < r C D) ∧
          ((v A ∩ v B).ncard < (v C ∩ v D).ncard → r A B < r C D) := by
  intro R L
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem radialRanks :
    ∃ q : Prop, q ↔ ∀ (S T : Type) [TopologicalSpace S] [T2Space S] [TopologicalSpace T] [T2Space T]
      (j : S → T) (D : Set S → Set T) (U V : Set S) (γ : Set S → List S) (M N : Set T),
      (filledCuffs S T).choose j D →
      (CompactSpace S ∧ T2Space S ∧ ∀ x : S, ∃ X : Set S, ∃ Y : Set (EuclideanHalfSpace 2),
        IsOpen X ∧ IsOpen Y ∧ x ∈ X ∧ Nonempty (X ≃ₜ Y)) →
      (admissiblePainting S).exists.choose U V γ → (radialGrid T).choose (j '' U) (j '' V) M N →
      let E := (cellsOn S).exists.choose U V
      (∀ v ∈ V, ∃ c ∈ E, v ∈ closure c) ∧
      ∀ x y, (tieWeights S T).choose j V M N x y →
        ∀ H : ↥(finiteIncidences S (Set S)).exists.choose,
          H.val = (V,E,fun e v => e ∈ E ∧ v ∈ V ∧ v ∈ closure e \ e) →
          (rankedCuts S).choose H ((cutsWeight S T).choose j U V M N x y) := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := widthBounds.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → arcSystems.choose → radialRanks.choose

def H3 : Prop := boundaryDiscs.choose → surfaceFacts.choose → planeCriteria.choose → arcSystems.choose →
  turnLinear.choose → metricFacts.choose → connectDiscs.choose → featureCover.choose →
  poleGrowth.choose → orderGrowth.choose → widthBounds.choose → radialRanks.choose → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun a b c e f p x g m d k i j => c e f p x g m d k i j a (b e f x)
end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
