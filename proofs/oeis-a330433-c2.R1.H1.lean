import OMAReductions.R_oeis_a330433_c2_R1

/-!
# Every term of A330433 is composite (`R1.H1`)

If `k` is prime, the singleton partition `{k}` is a prime partition of `k` with least part `k`.
Any partition `π'` of `k` whose parts are all at least `k` cannot contain two parts (since their
sum would be at least `2 * k > k`), so `π'.parts = {k}` and `π' = π`.
-/

open OMA.S_oeis_a330433_c2

theorem OMA.solution : OMA.R_oeis_a330433_c2_R1.H1 := by
  intro k hk hkp
  let π : Nat.Partition k :=
    { parts := {k}
      parts_pos := by intro i hi; simp only [Multiset.mem_singleton] at hi; rw [hi]; exact hkp.pos
      parts_sum := by simp }
  have hπ : IsPrimePartitionWithLeast π k := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi; simp only [π, Multiset.mem_singleton] at hi; rwa [hi]
    · simp [π]
    · intro i hi; simp only [π, Multiset.mem_singleton] at hi; omega
  obtain ⟨π', hne, hπ'⟩ := hk.2 k π hπ
  apply hne
  ext x
  have hmem_k : k ∈ π'.parts := hπ'.2.1
  have hsum : π'.parts.sum = k := π'.parts_sum
  have hrest_sum : (π'.parts.erase k).sum = 0 := by
    have : k + (π'.parts.erase k).sum = k := by
      calc k + (π'.parts.erase k).sum
          = (k ::ₘ π'.parts.erase k).sum := (Multiset.sum_cons _ _).symm
        _ = π'.parts.sum := by rw [Multiset.cons_erase hmem_k]
        _ = k := hsum
    omega
  have hrest_empty : π'.parts.erase k = 0 := by
    by_contra hne0
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne0
    have hy_mem : y ∈ π'.parts := Multiset.mem_of_mem_erase hy
    have hy_ge : k ≤ y := hπ'.2.2 y hy_mem
    have hy_le : y ≤ (π'.parts.erase k).sum := Multiset.le_sum_of_mem hy
    have := hkp.pos
    omega
  have hparts_eq : π'.parts = {k} := by
    rw [← Multiset.cons_erase hmem_k, hrest_empty]
    rfl
  simp [π, hparts_eq]
