import OMAReductions.R_arxiv_2607_23004_R1_H4_R1

-- Reduction arxiv-2607.23004.R1.H4.R1.H3.R2 of step arxiv-2607.23004.R1.H4.R1.H3
-- Credit: @ogawa-tdu

/-!
H1 is a covered-pair bound for every short-intersection subfamily. Only
the ambient family is required to have no common point. This is important
when taking out the endpoints of a matching. The bound extends the rank
argument of Alp Albayrak (https://doi.org/10.5281/zenodo.25345599).
In H2 the edges share no members of the family. Their intersections
as subsets of [1,N] need not be disjoint.
-/

namespace OMA.R_arxiv_2607_23004_R1_H4_R1_H3_R2

open Finset OMA.S_arxiv_2607_23004

def H1 : Prop :=
  ∀ (N : ℕ) (A : (Finset (Finset ℕ))), IsArithInterFamily N A →
    (¬ ∃ i : ℕ, ∀ S ∈ A, i ∈ S) → ∀ B ⊆ A,
    (∀ S ∈ B, ∀ T ∈ B, S ≠ T → (S ∩ T).card ≤ 5) →
    B.card ≤ ((B.biUnion fun S => S.powersetCard 2)).card + 1

def H2 : Prop :=
  ∀ N : ℕ, 14 ≤ N → ∀ A : (Finset (Finset ℕ)), IsArithInterFamily N A →
    (¬ ∃ i : ℕ, ∀ S ∈ A, i ∈ S) →
    (∃ M : Finset (Finset (Finset ℕ)), M.card = ((N - 1) / 4 + (N.choose 2 - ((A.biUnion fun S => S.powersetCard 2)).card)) / 2 + 1 ∧
      (∀ e ∈ M, ∃ X ∈ A, ∃ Y ∈ A, X ≠ Y ∧ 6 ≤ (X ∩ Y).card ∧ e = {X,Y}) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f)) →
    A.card ≤ N.choose 2 + 1 + (N - 1) / 4

lemma long_step {B : (Finset (Finset ℕ))} {m : ℕ} {S T : (Finset ℕ)}
    (hs : S ∈ B) (ht : T ∈ B) (ne : S ≠ T) (six : 6 ≤ (S ∩ T).card)
    (prev : (∃ M : Finset (Finset (Finset ℕ)), M.card = m ∧
      (∀ e ∈ M, ∃ X ∈ ((B.erase S).erase T), ∃ Y ∈ ((B.erase S).erase T), X ≠ Y ∧ 6 ≤ (X ∩ Y).card ∧ e = {X,Y}) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f))) : (∃ M : Finset (Finset (Finset ℕ)), M.card = m+1 ∧
      (∀ e ∈ M, ∃ X ∈ B, ∃ Y ∈ B, X ≠ Y ∧ 6 ≤ (X ∩ Y).card ∧ e = {X,Y}) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f)) := by
  obtain ⟨M, count, edges, dj⟩ := prev
  have sub : (B.erase S).erase T ⊆ B := (erase_subset _ _).trans (erase_subset _ _)
  have fresh : ∀ e ∈ M, Disjoint ({S,T} : (Finset (Finset ℕ))) e := by
    intro e he
    obtain ⟨X,hx,Y,hy,_,_,rfl⟩ := edges e he
    simp only [mem_erase] at hx hy
    rw [disjoint_left]
    intro v hv hv'
    simp only [mem_insert, mem_singleton] at hv hv'
    rcases hv with rfl|rfl <;> rcases hv' with rfl|rfl <;> tauto
  have hn : ({S,T} : (Finset (Finset ℕ))) ∉ M := fun h =>
    disjoint_left.mp (fresh _ h) (mem_insert_self S {T}) (mem_insert_self S {T})
  refine ⟨insert {S,T} M, by rw [card_insert_of_notMem hn, count], ?_, ?_⟩
  · intro e he
    rcases mem_insert.mp he with rfl|he
    · exact ⟨S,hs,T,ht,ne,six,rfl⟩
    obtain ⟨X,hx,Y,hy,h⟩ := edges e he
    exact ⟨X,sub hx,Y,sub hy,h⟩
  · intro e he f hf hne
    rcases mem_insert.mp he with rfl|he <;> rcases mem_insert.mp hf with rfl|hf
    · exact (hne rfl).elim
    · exact fresh f hf
    · exact (fresh e he).symm
    · exact dj e he f hf hne

lemma matching_of_no_cover {A : (Finset (Finset ℕ))} {k : ℕ}
    (robust : ∀ B ⊆ A, (A \ B).card ≤ k →
      ∃ S ∈ B, ∃ T ∈ B, S ≠ T ∧ 6 ≤ (S ∩ T).card) :
    ∀ (m : ℕ) (B : (Finset (Finset ℕ))), B ⊆ A →
      (A \ B).card + 2 * m ≤ k + 2 → (∃ M : Finset (Finset (Finset ℕ)), M.card = m ∧
      (∀ e ∈ M, ∃ X ∈ B, ∃ Y ∈ B, X ≠ Y ∧ 6 ≤ (X ∩ Y).card ∧ e = {X,Y}) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f)) := by
  intro m
  induction m with
  | zero => exact fun _ _ _ => ⟨∅, by simp⟩
  | succ m ih =>
    intro B sub budget
    obtain ⟨S,hS,T,hT,ne,six⟩ := robust B sub (by omega)
    apply long_step hS hT ne six
    have sub' : (B.erase S).erase T ⊆ A :=
      (erase_subset _ _).trans ((erase_subset _ _).trans sub)
    apply ih _ sub'
    rw [card_sdiff_of_subset sub] at budget
    rw [card_sdiff_of_subset sub', card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hT⟩),
      card_erase_of_mem hS]
    omega

theorem main : H1 → H2 → OMA.R_arxiv_2607_23004_R1_H4_R1.H3 := by
  intro small remaining N hn A h ns
  by_contra! bad
  let k := (N - 1) / 4 + (N.choose 2 - ((A.biUnion fun S => S.powersetCard 2)).card)
  have robust : ∀ B ⊆ A, (A \ B).card ≤ k →
      ∃ S ∈ B, ∃ T ∈ B, S ≠ T ∧ 6 ≤ (S ∩ T).card := by
    intro B sub budget
    have hu : (B.biUnion fun S => S.powersetCard 2) ⊆ (A.biUnion fun S => S.powersetCard 2) := by
      intro p hp
      obtain ⟨s,hs,hp'⟩ := mem_biUnion.mp hp
      exact mem_biUnion.mpr ⟨s,sub hs,hp'⟩
    have cap : (A.biUnion fun S => S.powersetCard 2) ⊆ (Icc 1 N).powersetCard 2 := by
      intro p hp
      obtain ⟨s,hs,ht⟩ := mem_biUnion.mp hp
      obtain ⟨inc,cs⟩ := mem_powersetCard.mp ht
      exact mem_powersetCard.mpr ⟨inc.trans (mem_powerset.mp (h.1 hs)),cs⟩
    have upper : ((A.biUnion fun S => S.powersetCard 2)).card ≤ N.choose 2 := by
      simpa [card_powersetCard, Nat.card_Icc] using card_le_card cap
    by_contra! short
    have good := small N A h ns B sub (fun S hs T ht ne =>
      Nat.le_of_lt_succ (short S hs T ht ne))
    have := card_le_card hu
    rw [card_sdiff_of_subset sub] at budget
    unfold k at budget
    omega
  apply bad.not_ge
  apply remaining N hn A h ns
  apply matching_of_no_cover robust _ A (Finset.Subset.refl A)
  rw [card_sdiff_of_subset (Finset.Subset.refl A)]
  unfold k
  omega

end OMA.R_arxiv_2607_23004_R1_H4_R1_H3_R2
