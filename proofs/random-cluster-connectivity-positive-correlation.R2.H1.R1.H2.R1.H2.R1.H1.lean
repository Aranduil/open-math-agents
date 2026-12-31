import OMAReductions.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
-- Source: https://arxiv.org/abs/2610.00549, Conjecture 6.3
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406002
-- Uses the component-count lemmas by @0thomas in #351913
-- and the spanning completion step formulated by @iKzN in #406002.

open Finset
namespace ForestCompletions

/-- Scan the remaining edges. An edge which does not reduce the count
on the current forest also does not reduce it on any larger set. -/
theorem grow {α : Type} [DecidableEq α] (c : Finset α → ℕ) (n : ℕ)
    (anti : ∀ {A B}, A ⊆ B → c B ≤ c A)
    (mono : ∀ {A B : Finset α}, A ⊆ B → A.card + c A ≤ B.card + c B)
    (skip : ∀ {A B : Finset α} (e : α), A ⊆ B → c (insert e A) = c A →
      c (insert e B) = c B)
    (A B : Finset α) (sub : A ⊆ B) (ha : A.card + c A = n) :
    ∃ T : Finset α, A ⊆ T ∧ T ⊆ B ∧ T.card + c T = n ∧ c T = c B := by
  suffices h : ∀ E : Finset α, ∃ T : Finset α,
      A ⊆ T ∧ T ⊆ E ∪ A ∧ T.card + c T = n ∧ c T = c (E ∪ A) by
    simpa only [union_eq_left.mpr sub] using h B
  intro E
  induction E using Finset.induction_on with
  | empty =>
    rw [empty_union]
    exact ⟨A, Subset.rfl, Subset.rfl, ha, rfl⟩
  | @insert e E _ ih =>
    rw [insert_union]
    obtain ⟨T, atT, ht, tree, span⟩ := ih
    by_cases h : c (insert e T) = c T
    · exact ⟨T, atT, ht.trans (subset_insert _ _), tree, span.trans (skip e ht h).symm⟩
    have dec := anti (subset_insert e T)
    refine ⟨insert e T, atT.trans (subset_insert _ _), insert_subset_insert e ht, ?_, ?_⟩
    · have := mono (subset_insert e T)
      have := card_insert_le e T
      omega
    · have := anti (insert_subset_insert e ht)
      have := mono (subset_insert e (E ∪ A))
      have := card_insert_le e (E ∪ A)
      omega

/-- For each edge in a fixed completion outside the prescribed set, complete
again after deleting that edge. The difference from the fixed completion
recovers the deleted edge. -/
theorem count {α : Type} [DecidableEq α] (c : Finset α → ℕ) (n : ℕ) (H I : Finset α)
    (hi : I ⊆ H) (fi : I.card + c I = n) (erase : ∀ e ∈ H, c (H.erase e) = c H)
    (down : ∀ {A B : Finset α}, A ⊆ B → B.card + c B = n → A.card + c A = n)
    (complete : ∀ A B : Finset α, A ⊆ B → A.card + c A = n →
      ∃ T : Finset α, A ⊆ T ∧ T ⊆ B ∧ T.card + c T = n ∧ c T = c B) :
    c I - c H + 1 ≤
      (H.powerset.filter fun T => I ⊆ T ∧ T.card + c T = n ∧ c T = c H).card := by
  let C := H.powerset.filter fun T => I ⊆ T ∧ T.card + c T = n ∧ c T = c H
  obtain ⟨T, it, th, ft, span⟩ := complete I H hi fi
  have ht : T ∈ C := mem_filter.mpr ⟨mem_powerset.mpr th, it, ft, span⟩
  have size : (T \ I).card = c I - c H := by
    rw [card_sdiff_of_subset it]
    omega
  suffices (T \ I).card ≤ (C.erase T).card by
    rw [size] at this
    exact (Nat.add_le_add_right this 1).trans_eq (card_erase_add_one ht)
  refine le_trans ?_ (card_image_le (s := C.erase T) (f := fun U => T \ U))
  refine card_le_card_of_injOn (fun e => ({e} : Finset α)) ?_ Finset.singleton_injective.injOn
  intro e he
  obtain ⟨et, ei⟩ := mem_sdiff.mp he
  obtain ⟨U, tu, uh, fu, cu⟩ :=
    complete _ _ (erase_subset_erase e th) (down (erase_subset e T) ft)
  have miss : e ∉ U := (subset_erase.mp uh).2
  have hu : U ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (subset_erase.mp uh).1,
    (subset_erase.mpr ⟨it, ei⟩).trans tu, fu, cu.trans (erase e (th et))⟩
  refine mem_image.mpr ⟨U, mem_erase.mpr ⟨fun h => miss (h.symm ▸ et), hu⟩, ?_⟩
  ext x
  rw [mem_sdiff, mem_singleton]
  exact ⟨fun h => by_contra fun ne => h.2 (tu (mem_erase.mpr ⟨ne, h.1⟩)),
    fun h => h.symm ▸ ⟨et, miss⟩⟩
end ForestCompletions

open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC
open OMA.R_random_cluster_connectivity_positive_correlation_R2 hiding H1 H2 main

theorem OMA.solution : OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n H I sub forest bridge
  refine ForestCompletions.count CC n H I sub forest ?_ ?_
    (ForestCompletions.grow CC n count_anti nullity_mono redundant_insert)
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have h := count_insert (H.erase s(u,v)) u v
      rw [insert_erase he, if_pos (bridge u v he), Nat.add_zero] at h
      exact h.symm
  · intro A B hab hb
    have low := rank_size A
    rw [Nat.card_fin] at low
    exact le_antisymm ((nullity_mono hab).trans_eq hb) low
