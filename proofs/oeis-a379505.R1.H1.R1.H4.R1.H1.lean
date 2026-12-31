import OMAReductions.R_oeis_a379505_R1_H1_R1_H4_R1

-- Credit: @sashaMSU
open OMA.S_oeis_a379505

private lemma alternatives (n c : ℕ) (hn : 1 < n)
    (hs : n.divisors.sum id + 1 = 2 * (n + c))
    (X Y : Finset ℕ) (hx : X ⊆ freeDivisors n) (hy : Y ⊆ freeDivisors n)
    (ex : X.sum id + 2 = c) (ey : Y.sum id = c) : a n ≠ 1 := by
  unfold a
  rw [if_neg hn.ne', ne_eq, Finset.card_eq_one]
  rintro ⟨z, hz⟩
  have h (i : ℕ) (S : Finset ℕ) (hi : i < 3) (hS : S ⊆ freeDivisors n)
      (e : S.sum id + i = c) : (i,S) = z := by
    rw [← Finset.mem_singleton, ← hz, Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_powerset.mpr hS⟩, ?_⟩
    change 2 * (i + n + S.sum id) = _
    omega
  have bad := (h 2 X (by decide) hx ex).trans (h 0 Y (by decide) hy ey).symm
  exact absurd (congrArg Prod.fst bad) (show (2 : ℕ) ≠ 0 by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma classify : ∀ i : Fin 101,
    let n := i.val
    let s := n.divisors.sum id + 1
    2*(n+2) ≤ s → s % 2 = 0 →
    (n = 18 ∧ s = 40) ∨ (n = 36 ∧ s = 92) ∨
    (n = 72 ∧ s = 196) ∨ (n = 100 ∧ s = 218) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a379505_R1_H1_R1_H4_R1.H1 := by
  rintro n hn hmax _ ⟨c, hc, hs⟩ ha
  have h := classify ⟨n, by omega⟩
  dsimp only at h
  specialize h (by omega) (by omega)
  exfalso
  rcases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩
  · refine alternatives 18 c hn hs ∅ {2} ?_ ?_ ?_ ?_ ha <;> simp [freeDivisors, Nat.mem_divisors] <;> omega
  · refine alternatives 36 c hn hs {2,6} {4,6} ?_ ?_ ?_ ?_ ha <;> simp [freeDivisors, Finset.insert_subset_iff, Nat.mem_divisors] <;> omega
  · refine alternatives 72 c hn hs {24} {2,24} ?_ ?_ ?_ ?_ ha <;> simp [freeDivisors, Finset.insert_subset_iff, Nat.mem_divisors] <;> omega
  · refine alternatives 100 c hn hs {2,5} {4,5} ?_ ?_ ?_ ?_ ha <;> simp [freeDivisors, Finset.insert_subset_iff, Nat.mem_divisors] <;> omega
