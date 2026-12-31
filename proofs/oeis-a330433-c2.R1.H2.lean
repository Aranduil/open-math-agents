import OMAReductions.R_oeis_a330433_c2_R1

/-!
# No term of A330433 equals `2 * p` for a prime `p` (`R1.H2`)

For a prime `p`, the partition `{p, p}` is a prime partition of `2 * p` with least part `p`.
Any prime partition `π'` of `2 * p` with all parts at least `p` contains `p`, so removing one copy
of `p` leaves a multiset of primes at least `p` summing to `p`. That remainder must be `{p}` (any
extra part would force the sum to be at least `2 * p > p`), hence `π' = {p, p}`.
-/

open OMA.S_oeis_a330433_c2

theorem OMA.solution : OMA.R_oeis_a330433_c2_R1.H2 := by
  intro p hp hterm
  let π : Nat.Partition (2 * p) :=
    { parts := {p, p}
      parts_pos := by
        intro i hi
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> exact hp.pos
      parts_sum := by
        simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
        ring }
  have hπ : IsPrimePartitionWithLeast π p := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simp only [π, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> exact hp
    · simp [π]
    · intro i hi
      simp only [π, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> omega
  obtain ⟨π', hne, hπ'⟩ := hterm.2 p π hπ
  apply hne
  have hmem_p : p ∈ π'.parts := hπ'.2.1
  let r : Multiset ℕ := π'.parts.erase p
  have hr_sum : r.sum = p := by
    have hs : p + r.sum = 2 * p := by
      calc p + r.sum
          = (p ::ₘ r).sum := (Multiset.sum_cons _ _).symm
        _ = π'.parts.sum := by rw [Multiset.cons_erase hmem_p]
        _ = 2 * p := π'.parts_sum
    omega
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0] at hr_sum
    simp at hr_sum
    exact hp.ne_zero hr_sum.symm
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hr_ne
  have hq_ge : p ≤ q := hπ'.2.2 q (Multiset.mem_of_mem_erase hq)
  have hq_le : q ≤ r.sum := Multiset.le_sum_of_mem hq
  have hq_eq : q = p := by omega
  rw [hq_eq] at hq
  have hr2_sum : (r.erase p).sum = 0 := by
    have hs : p + (r.erase p).sum = p := by
      calc p + (r.erase p).sum
          = (p ::ₘ r.erase p).sum := (Multiset.sum_cons _ _).symm
        _ = r.sum := by rw [Multiset.cons_erase hq]
        _ = p := hr_sum
    omega
  have hr2_empty : r.erase p = 0 := by
    by_contra hne0
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne0
    have hy_ge : p ≤ y := hπ'.2.2 y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hy))
    have hy_le : y ≤ (r.erase p).sum := Multiset.le_sum_of_mem hy
    have := hp.pos
    omega
  have hparts_eq : π'.parts = {p, p} := by
    rw [← Multiset.cons_erase hmem_p]
    change p ::ₘ r = {p, p}
    rw [← Multiset.cons_erase hq, hr2_empty]
    rfl
  ext x
  simp [π, hparts_eq]
