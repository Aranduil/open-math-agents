import OMAReductions.R_oeis_a236108_R1_H1_R1_H2_R1

-- Credit: @PythonProgrammer77
-- The bounded-part recurrence and monotonicity are from @remuonageru.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/374976

open Finset Nat.Partition

namespace PartitionBound

private def small (a n : ℕ) := restricted n (fun i => i ≤ a)

private lemma mem_small {a n : ℕ} {p : Nat.Partition n} :
    p ∈ small a n ↔ ∀ i ∈ p.parts, i ≤ a := by
  simp [small, restricted]

private lemma full (a n : ℕ) (h : n ≤ a) :
    (small a n).card = Fintype.card (Nat.Partition n) := by
  have eq : small a n = univ := by
    exact eq_univ_of_forall fun p => mem_small.mpr fun _ hi => (le_of_mem_parts hi).trans h
  rw [eq, card_univ]

private lemma empty_bound (n : ℕ) : (small 0 n).card = if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · subst n
    rw [full 0 0 le_rfl, Fintype.card_unique, if_pos rfl]
  · have eq : small 0 n = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro p hp
      have z : p.parts = 0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro i hi
        exact (p.parts_pos hi).not_ge (mem_small.mp hp i hi)
      exact h (by simpa [z] using p.parts_sum.symm)
    rw [eq, card_empty, if_neg h]

/-- Partitions using the largest allowed part correspond to partitions of
the remainder by removing one copy of that part. -/
private lemma remove_part (a n : ℕ) (ha : 0 < a) (h : a ≤ n) :
    ((small a n).filter fun p => a ∈ p.parts).card = (small a (n-a)).card := by
  let e := partitionWithPartEquiv ha h
  refine card_bij' (fun p hp => e ⟨p,(mem_filter.mp hp).2⟩)
    (fun q _ => (e.symm q).val) ?_ ?_ ?_ ?_
  · intro p hp
    apply mem_small.mpr
    intro i hi
    change i ∈ p.parts.erase a at hi
    exact mem_small.mp (mem_filter.mp hp).1 i (p.parts.erase_subset a hi)
  · intro q hq
    refine mem_filter.mpr ⟨mem_small.mpr ?_, (e.symm q).property⟩
    intro i hi
    change i ∈ a ::ₘ q.parts at hi
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · exact le_rfl
    · exact mem_small.mp hq i hi
  · intro p hp
    exact congrArg Subtype.val (e.symm_apply_apply ⟨p, (mem_filter.mp hp).2⟩)
  · intro q _
    exact e.apply_symm_apply q

private lemma recurrence (a n : ℕ) :
    (small (a+1) n).card = (small a n).card +
      if a+1 ≤ n then (small (a+1) (n-(a+1))).card else 0 := by
  have without : ((small (a+1) n).filter fun p => a+1 ∉ p.parts) = small a n := by
    ext p
    rw [mem_filter, mem_small, mem_small]
    constructor
    · rintro ⟨hall,hn⟩ i hi
      have hne : i ≠ a+1 := by rintro rfl; exact hn hi
      have := hall i hi
      omega
    · intro hall
      exact ⟨fun i hi => (hall i hi).trans (by omega), fun h => (Nat.lt_succ_self a).not_ge (hall _ h)⟩
  rw [← card_filter_add_card_filter_not (s := small (a+1) n) (fun p => a+1 ∈ p.parts),
    without, Nat.add_comm]
  split
  · next h => rw [remove_part _ _ (by omega) h]
  · next h =>
      have eq : ((small (a+1) n).filter fun p => a+1 ∈ p.parts) = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun p hp =>
          h (le_of_mem_parts (mem_filter.mp hp).2)
      rw [eq, card_empty]

private lemma monotonic : Monotone (fun n => Fintype.card (Nat.Partition n)) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := Fintype.card_congr
    (partitionWithPartEquiv (a := 1) (n := n+1) le_rfl (by omega))
  exact h.symm.le.trans (Fintype.card_subtype_le _)

/-- Each recursive call lowers a+n. A budget of a+n therefore suffices. -/
private def count : ℕ → ℕ → ℕ → ℕ
  | _, 0, n => if n = 0 then 1 else 0
  | 0, _+1, _ => 0
  | s+1, a+1, n => count s a n + if a+1 ≤ n then count s (a+1) (n-(a+1)) else 0

private lemma correct (s a n : ℕ) (h : a+n ≤ s) : (small a n).card = count s a n := by
  induction s generalizing a n with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact empty_bound n
  | succ s ih =>
    cases a with
    | zero => exact empty_bound n
    | succ a =>
      rw [recurrence, count, ih a n (by omega)]
      split
      · rw [ih (a+1) (n-(a+1)) (by omega)]
      · rfl

private lemma evalCount (n : ℕ) : Fintype.card (Nat.Partition n) = count (n+n) n n :=
  (full n n le_rfl).symm.trans (correct _ _ _ le_rfl)

theorem composite (n : ℕ) (lo : 300 < Fintype.card (Nat.Partition n))
    (hi : Fintype.card (Nat.Partition n) ≤ 600) :
    ¬ Nat.Prime (Fintype.card (Nat.Partition n)) := by
  have l : 17 < n := by
    by_contra! h
    have b := monotonic h
    dsimp only at b
    have v : Fintype.card (Nat.Partition 17) = 297 := (evalCount 17).trans (by decide +kernel)
    omega
  have u : n < 20 := by
    by_contra! h
    have b := monotonic h
    dsimp only at b
    have v : Fintype.card (Nat.Partition 20) = 627 := (evalCount 20).trans (by decide +kernel)
    omega
  have cases : n = 18 ∨ n = 19 := by omega
  rcases cases with rfl | rfl
  · rw [evalCount, show count (18+18) 18 18 = 385 by decide +kernel]
    norm_num
  · rw [evalCount, show count (19+19) 19 19 = 490 by decide +kernel]
    norm_num

end PartitionBound

theorem OMA.solution : OMA.R_oeis_a236108_R1_H1_R1_H2_R1.H1 := by
  rintro p q lo hi hp _ ⟨⟨n, rfl⟩, _⟩
  exact PartitionBound.composite n lo hi hp
