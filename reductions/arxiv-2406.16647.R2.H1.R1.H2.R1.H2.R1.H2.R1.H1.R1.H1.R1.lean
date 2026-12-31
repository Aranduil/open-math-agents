import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

theorem inducedDeletion (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    ∃ q : D → Set α → D, ∀ G W, (q G W).val =
      (G.1.1 \ W, {e ∈ G.1.2.1 | ∀ v ∈ W, ¬G.1.2.2 e v},
        fun e v => G.1.2.2 e v ∧ ∀ w ∈ W, ¬G.1.2.2 e w) := by
  intro D
  have ex (G : D) (W : Set α) :
      (G.1.1 \ W, {e ∈ G.1.2.1 | ∀ v ∈ W, ¬G.1.2.2 e v},
        fun e v => G.1.2.2 e v ∧ ∀ w ∈ W, ¬G.1.2.2 e w) ∈
          (finiteIncidences α β).exists.choose := by
    have h := ((finiteIncidences α β).exists.choose_spec G.1.1 G.1.2.1 G.1.2.2).mp G.property
    exact ((finiteIncidences α β).exists.choose_spec _ _ _).mpr
      ⟨fun _ _ e => ⟨h.1 e.1,fun hw => e.2 _ hw e.1⟩,fun _ _ e => ⟨h.2.1 e.1,e.2⟩,
        h.2.2.1.sdiff,h.2.2.2.subset (fun _ h => h.1)⟩
  exact ⟨fun G W => ⟨_,ex G W⟩,fun _ _ => rfl⟩

theorem deleteTangles (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let q := (inducedDeletion α β).choose
    let sep := (separationsOn α β).exists.choose
    ∃ p : D → Set (D × D) → Set α → ℕ → Set (D × D), ∀ G T W k A B,
      (A,B) ∈ p G T W k ↔ sep (q G W) A B ∧ (A.1.1 ∩ B.1.1).ncard < k-W.ncard ∧
        ∃ X Y : D, (X,Y) ∈ T ∧ W ⊆ X.1.1 ∩ Y.1.1 ∧ q X W = A ∧ q Y W = B := by
  intro D q sep
  exact ⟨fun G T W k => {p | sep (q G W) p.1 p.2 ∧ (p.1.1.1 ∩ p.2.1.1).ncard < k-W.ncard ∧
    ∃ X Y : D, (X,Y) ∈ T ∧ W ⊆ X.1.1 ∩ Y.1.1 ∧ q X W = p.1 ∧ q Y W = p.2},
    fun _ _ _ _ _ _ => Iff.rfl⟩

theorem graphExclusion :
    ∃ ex : Type → Type → Prop, ∀ γ δ, ex γ δ ↔
      ∀ H : ↥(finiteIncidences γ δ).exists.choose, (graphCondition γ δ).choose H →
        ∃ p q z θ : ℕ, z < θ ∧ ∀ α β : Type,
          let D := ↥(finiteIncidences α β).exists.choose
          let R := Σ S : Type, TopologicalSpace S × Set S × Set S × (Set S → D) × (S → Set α) × Set S × (S → α)
          ∀ (G : D), (graphCondition α β).choose G → ∀ (k : ℕ) (T : Set (D × D)), (tanglesOn α β).exists.choose G k T → θ ≤ k →
          (controlledBy α β γ δ).choose G T H ∨
          ∃ Z ⊆ G.1.1, Z.ncard ≤ z ∧ ∃ m : R,
            letI : TopologicalSpace m.1 := m.2.1
            let G' := (inducedDeletion α β).choose G Z
            let T' := (deleteTangles α β).choose G T Z k
            (admissibleMaps α β).choose G' m ∧ (surfaceWarp α β).choose m ≤ p ∧
            (cuffSets m.1).choose.encard ≤ q ∧ ¬(drawableOn m.1 γ δ).choose H ∧
            (trueMaps α β).choose G' m T' ∧
            (redundantMaps α β).choose G' m T' (k-Z.ncard) (2*p+7) := by
  exact ⟨_,fun _ _ => Iff.rfl⟩

def H1 : Prop := OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.boundaryBase.choose → surfaceFacts.choose → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose ∧ ∀ γ δ : Type, graphExclusion.choose γ δ

def H2 : Prop := surfaceFacts.choose → (∀ γ δ : Type, graphExclusion.choose γ δ) → ∀ γ δ : Type, excludedDrawings.choose γ δ

theorem main : H1 → H2 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := fun a b e h => ⟨(a e h).1,b h (a e h).2⟩

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
