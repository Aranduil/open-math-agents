import OMAStatements.S_mo_468737_c2
import Mathlib

-- Credit: @lee-young-jik
open OMA.S_mo_468737_c2

-- Credit: @pankajarm for the identity among sixth powers in the statement.
-- Interchange the two sums and keep the unique summand covering each index.
private theorem forward {N : ℕ} {C : Finset (Finset (Fin N))}
    (h : HasExactCover C) : SubsetSumYes C := by
  obtain ⟨T, hT, hcov⟩ := h
  refine ⟨T, hT, ?_⟩
  let w : Fin N → ℕ := fun i => oddPrime i ^ 6
  have hs (t : Finset (Fin N)) :
      tripleSum t = ∑ i : Fin N, if i ∈ t then w i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    rfl
  simp only [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨t, ⟨ht, hi⟩, hu⟩ := hcov i
  rw [Finset.sum_eq_single_of_mem t ht, if_pos hi]
  · intro s hS hne
    exact if_neg fun his => hne (hu s ⟨hS, his⟩)

private def table21 (i : Fin 21) : ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79].getD i.val 0

private theorem table_correct (i : Fin 21) : oddPrime i = table21 i := by
  have cert : ∀ j : Fin 21, (table21 j).Prime ∧ table21 j ≠ 2 ∧
      Nat.count (fun p : ℕ => p.Prime ∧ p ≠ 2) (table21 j) = j.val := by
    decide
  obtain ⟨hp, h2, hc⟩ := cert i
  have h := Nat.nth_count (p := fun p : ℕ => p.Prime ∧ p ≠ 2) ⟨hp, h2⟩
  rw [hc] at h
  exact h

private def weight21 (t : Finset (Fin 21)) : ℕ := ∑ i ∈ t, table21 i ^ 6

private theorem agree21 : (tripleSum (N := 21)) = weight21 := by
  funext t
  unfold tripleSum weight21
  apply Finset.sum_congr rfl
  intro i _
  rw [table_correct]

private def chosen : Finset (Finset (Fin 21)) :=
  {{0,1,14}, {2,3,14}, {4,5,14}, {7,9,17}, {10,12,17}, {13,15,19}, {16,19,17}}

private def instance21 : Finset (Finset (Fin 21)) :=
  insert {6,8,11} (insert {6,18,20} chosen)

theorem OMA.solution : type_of% @OMA.S_mo_468737_c2.main := by
  refine ⟨fun _ _ _ h => forward h, 7, instance21, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [instance21, chosen, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide
  · decide
  · change Set.InjOn (tripleSum (N := 21)) (instance21 : Set _)
    rw [agree21]
    have cert : ∀ s ∈ instance21, ∀ t ∈ instance21, weight21 s = weight21 t → s = t := by
      simp only [instance21, chosen, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
      repeat' first | apply And.intro | decide
    exact fun s hs t ht => cert s hs t ht
  · rintro ⟨T,hT,hcov⟩
    obtain ⟨s, ⟨hs, h8⟩, _⟩ := hcov 8
    obtain ⟨t, ⟨ht, h18⟩, _⟩ := hcov 18
    have only8 : ∀ s ∈ instance21, (8 : Fin 21) ∈ s → s = {6,8,11}  := by
      simp only [instance21, chosen, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
      decide
    have only18 : ∀ t ∈ instance21, (18 : Fin 21) ∈ t → t = {6,18,20}  := by
      simp only [instance21, chosen, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
      decide
    have es := only8 s (hT hs) h8
    have et := only18 t (hT ht) h18
    subst s t
    have eq := (hcov 6).unique ⟨hs, by decide⟩ ⟨ht, by decide⟩
    exact (by decide : ({6,8,11} : Finset (Fin 21)) ≠ {6,18,20}) eq
  · refine ⟨chosen, by decide, ?_⟩
    change ∑ t ∈ chosen, tripleSum t = target 21
    have ht : target 21 = ∑ i : Fin 21, table21 i ^ 6 := by
      unfold target
      apply Finset.sum_congr rfl
      intro i _
      rw [table_correct]
    rw [ht, agree21]
    decide
