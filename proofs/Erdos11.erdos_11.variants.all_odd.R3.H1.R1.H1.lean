import OMAReductions.R_Erdos11_erdos_11_variants_all_odd_R3_H1_R1

-- Step Erdos11.erdos_11.variants.all_odd.R3.H1.R1.H1: hypothesis H1 of reduction Erdos11.erdos_11.variants.all_odd.R3.H1.R1
-- Credit: @sashaMSU

-- The parent reduction supplies individual witnesses through 251.
-- Instead check just 2, 4 and 8 uniformly through 531. At 533 the
-- three remainders are 9 * 59, 23^2 and 25 * 21, so this cutoff is sharp.
private abbrev smallSquares (r : Nat) : Prop :=
  0 < r ∧ ∀ d : Fin 24, 2 ≤ d.val → ¬ d.val * d.val ∣ r

private theorem toSquarefree {r : Nat} (h : smallSquares r) (hr : r < 24 * 24) :
    Squarefree r := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hdiv
  have hpp := Nat.le_of_dvd h.1 hdiv
  have hlt : p < 24 := by
    apply Nat.lt_of_not_ge
    intro he
    have := Nat.mul_le_mul he he
    omega
  exact h.2 ⟨p, hlt⟩ hp.two_le hdiv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.threeShifts (n : Nat) (lo : 1 < n) (hi : n < 533) (ho : Odd n) :
    ∃ k l : Nat, 1 ≤ l ∧ l ≤ 3 ∧ Squarefree k ∧ n = k + 2 ^ l := by
  have check : ∀ i : Fin 265, smallSquares (2 * i.val + 1) ∨
      smallSquares (2 * i.val + 3 - 4) ∨ smallSquares (2 * i.val + 3 - 8) := by
    decide +kernel
  obtain ⟨j, hj⟩ := ho
  let i : Fin 265 := ⟨j - 1, by omega⟩
  have hn : n = 2 * i.val + 3 := by dsimp [i]; omega
  rw [hn]
  rcases check i with h | h | h
  · exact ⟨_, 1, by decide, by decide, toSquarefree h (by omega), rfl⟩
  · have := h.1
    exact ⟨_, 2, by decide, by decide, toSquarefree h (by omega),
      (Nat.sub_add_cancel (by omega : 4 ≤ 2 * i.val + 3)).symm⟩
  · have := h.1
    exact ⟨_, 3, by decide, by decide, toSquarefree h (by omega),
      (Nat.sub_add_cancel (by omega : 8 ≤ 2 * i.val + 3)).symm⟩

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_all_odd_R3_H1_R1.H1 := by
  intro n lo hi ho _
  obtain ⟨k, l, _, _, hk, he⟩ := OMA.threeShifts n lo (by omega) ho
  exact ⟨k, l, hk, he⟩
