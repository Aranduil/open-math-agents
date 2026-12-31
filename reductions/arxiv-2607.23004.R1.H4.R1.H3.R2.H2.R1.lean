import OMAReductions.R_arxiv_2607_23004_R1_H4_R1_H3_R2

-- Reduction arxiv-2607.23004.R1.H4.R1.H3.R2.H2.R1 of step arxiv-2607.23004.R1.H4.R1.H3.R2.H2
-- Credit: @ogawa-tdu

/-!
Long intersections are allowed with no length or multiplicity cap.
H1 is an incidence bound for subfamilies. H2 requires two- or three-row
obstructions to survive every deletion within the missing-pair allowance.
In particular, a maximal disjoint collection of these obstructions must
use more rows than the initial allowance.
-/
namespace OMA.R_arxiv_2607_23004_R1_H4_R1_H3_R2_H2_R1

open Finset OMA.S_arxiv_2607_23004

def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset (Finset ℕ)), IsArithInterFamily N A →
    (¬ ∃ i : ℕ, ∀ S ∈ A, i ∈ S) → ∀ B ⊆ A,
    (∀ S ∈ B, ∀ T ∈ B, S ≠ T → S.card ≤ 7 → T.card ≤ 7 → (S ∩ T).card ≤ 5) →
    (∀ S ∈ B, ∀ T ∈ B, ∀ U ∈ B, 6 ≤ (S ∩ T).card → 6 ≤ (S ∩ U).card →
      ¬ S ∩ T ⊆ S ∩ U → ¬ S ∩ U ⊆ S ∩ T → ((S ∩ T) ∩ (S ∩ U)).card ≤ 2) →
    B.card ≤ (B.biUnion fun S => S.powersetCard 2).card + 1

def H2 : Prop :=
  ∀ N : ℕ, 14 ≤ N → ∀ A : (Finset (Finset ℕ)), IsArithInterFamily N A →
    (¬ ∃ i : ℕ, ∀ S ∈ A, i ∈ S) →
    (∃ M : Finset (Finset (Finset ℕ)), M.card = ((N - 1) / 4 + (N.choose 2 - ((A.biUnion fun S => S.powersetCard 2)).card)) / 2 + 1 ∧
      (∀ e ∈ M, ∃ X ∈ A, ∃ Y ∈ A, X ≠ Y ∧ 6 ≤ (X ∩ Y).card ∧ e = {X,Y}) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f)) →
    (∀ B ⊆ A, (A \ B).card ≤ (N-1)/4 + (N.choose 2 - (B.biUnion fun S => S.powersetCard 2).card) →
      (∃ S ∈ B, ∃ T ∈ B, S ≠ T ∧ S.card ≤ 7 ∧ T.card ≤ 7 ∧ 6 ≤ (S ∩ T).card) ∨
      (∃ S ∈ B, ∃ T ∈ B, ∃ U ∈ B, 6 ≤ (S ∩ T).card ∧ 6 ≤ (S ∩ U).card ∧
        ¬ S ∩ T ⊆ S ∩ U ∧ ¬ S ∩ U ⊆ S ∩ T ∧ 3 ≤ ((S ∩ T) ∩ (S ∩ U)).card)) →
    A.card ≤ N.choose 2 + 1 + (N-1)/4

theorem main : H1 → H2 → OMA.R_arxiv_2607_23004_R1_H4_R1_H3_R2.H2 := by
  intro bound hard N hn A h ns mat
  by_contra! bad
  apply bad.not_ge
  apply hard N hn A h ns mat
  intro B sub budget
  by_contra! absent
  have good := bound N A h ns B sub
    (fun S hs T ht ne s t => Nat.le_of_lt_succ (absent.1 S hs T ht ne s t))
    (fun S hs T ht U hu a b x y => Nat.le_of_lt_succ (absent.2 S hs T ht U hu a b x y))
  have cap : (B.biUnion fun S => S.powersetCard 2) ⊆ (Icc 1 N).powersetCard 2 := by
    intro p hp
    obtain ⟨s,hs,hp'⟩ := mem_biUnion.mp hp
    obtain ⟨inc,cs⟩ := mem_powersetCard.mp hp'
    exact mem_powersetCard.mpr ⟨inc.trans (mem_powerset.mp (h.1 (sub hs))),cs⟩
  have upper : (B.biUnion fun S => S.powersetCard 2).card ≤ N.choose 2 := by
    simpa [card_powersetCard, Nat.card_Icc] using card_le_card cap
  rw [card_sdiff_of_subset sub] at budget
  omega

end OMA.R_arxiv_2607_23004_R1_H4_R1_H3_R2_H2_R1
