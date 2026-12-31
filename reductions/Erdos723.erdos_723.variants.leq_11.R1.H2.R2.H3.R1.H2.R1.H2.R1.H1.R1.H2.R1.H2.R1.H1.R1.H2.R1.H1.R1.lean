import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Split the 6 surviving matchings on heavy lines 0 and 2 of `H1` into 2 disjoint subsets
so each subcase can be closed independently by a compact kernel-checked bit-plane proof.
-/
-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1

open Finset

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

private abbrev Pt := Fin 111
private abbrev Coord := Fin 16
private abbrev Heavy := Fin 8
private abbrev Foot := Finset Coord
private abbrev Block := Finset Foot

private def labels : List (Heavy × Heavy) :=
  [(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(2,6),(3,4),(3,7),(4,6),(5,7),(6,7)]

private def atCoord (i : Coord) : Finset Heavy := {labels[i.val]!.1, labels[i.val]!.2}
private def star (a : Heavy) : Foot := univ.filter fun i => a ∈ atCoord i
private def edge (e : Coord × Coord) : Foot := {e.1, e.2}
private def good (e : Coord × Coord) : Prop :=
  e.1 < e.2 ∧ Disjoint (atCoord e.1) (atCoord e.2)

private instance (e : Coord × Coord) : Decidable (good e) := by
  unfold good
  infer_instance

private def rows : Block :=
  (univ.image star) ∪ ((univ.filter good).image edge)

private def shape (hs : Finset Heavy) (ms : Finset (Coord × Coord)) : Block :=
  hs.image star ∪ ms.image edge

private def Cover (P : Finset Pt) (K : Pt → Block) : Prop :=
  P.card = 95 ∧
  (∀ p ∈ P, K p ⊆ rows ∧ ∀ i : Coord, ∃ v ∈ K p, i ∈ v) ∧
  ∀ v w : Foot, v ≠ w →
    (v ∈ rows → w ∈ rows → Disjoint v w → ∃! p, p ∈ P ∧ v ∈ K p ∧ w ∈ K p) ∧
    (∀ p ∈ P, v ∈ K p → w ∈ K p → Disjoint v w)

private def Has (P : Finset Pt) (K : Pt → Block) (b : Block) : Prop :=
  ∃ p ∈ P, K p = b

private def triple1 : Block := shape {2,4,7} {(1,5),(2,7)}
private def triple2 : Block := shape {3,5,6} {(0,4),(3,6)}
private def qBlock : Block := shape {0,1} {(8,13),(9,12),(10,14),(11,15)}
private def b45Block : Block := {{2,4},{3,8},{5,15},{10,12}}

private def Child (Q : Block) (bs02 : Finset Block) : Prop :=
  ¬ ∃ (P : Finset Pt) (K : Pt → Block),
    Cover P K ∧ Has P K triple1 ∧ Has P K triple2 ∧
    Has P K Q ∧ Has P K ({star 4, star 5} ∪ b45Block) ∧
    ∃ b ∈ bs02, Has P K ({star 0, star 2} ∪ b)

private def allGroup : Finset Block := {{{5,13},{6,12},{7,15},{11,14}},{{5,13},{6,15},{7,12},{11,14}},{{5,14},{6,15},{7,11},{12,13}},{{5,15},{6,12},{7,11},{13,14}},{{5,15},{6,12},{7,13},{11,14}},{{5,15},{6,14},{7,11},{12,13}}}
private def group1 : Finset Block := {{{5,13},{6,12},{7,15},{11,14}},{{5,13},{6,15},{7,12},{11,14}},{{5,14},{6,15},{7,11},{12,13}}}
private def group2 : Finset Block := {{{5,15},{6,12},{7,11},{13,14}},{{5,15},{6,12},{7,13},{11,14}},{{5,15},{6,14},{7,11},{12,13}}}

def H1 : Prop := Child qBlock group1
def H2 : Prop := Child qBlock group2

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1]
  rintro ⟨P, K, hC, ht1, ht2, hq, h45, b, hb, hpin⟩
  have hC' : Cover P K := hC
  have ht1' : Has P K triple1 := ht1
  have ht2' : Has P K triple2 := ht2
  have hq' : Has P K qBlock := hq
  have h45' : Has P K ({star 4, star 5} ∪ b45Block) := h45
  change b ∈ allGroup at hb
  have hmem : b = {{5,13},{6,12},{7,15},{11,14}} ∨ b = {{5,13},{6,15},{7,12},{11,14}} ∨ b = {{5,14},{6,15},{7,11},{12,13}} ∨ b = {{5,15},{6,12},{7,11},{13,14}} ∨ b = {{5,15},{6,12},{7,13},{11,14}} ∨ b = {{5,15},{6,14},{7,11},{12,13}} := by
    simpa [allGroup, Finset.mem_insert, Finset.mem_singleton] using hb
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 ⟨P, K, hC', ht1', ht2', hq', h45', _, by simp [group1], hpin⟩
  · exact h1 ⟨P, K, hC', ht1', ht2', hq', h45', _, by simp [group1], hpin⟩
  · exact h1 ⟨P, K, hC', ht1', ht2', hq', h45', _, by simp [group1], hpin⟩
  · exact h2 ⟨P, K, hC', ht1', ht2', hq', h45', _, by simp [group2], hpin⟩
  · exact h2 ⟨P, K, hC', ht1', ht2', hq', h45', _, by simp [group2], hpin⟩
  · exact h2 ⟨P, K, hC', ht1', ht2', hq', h45', _, by simp [group2], hpin⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
