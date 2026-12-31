import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R3_H2_R1

-- Step Erdos11.erdos_11.variants.finite_bound2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos11.erdos_11.variants.finite_bound2.R3.H2.R1
-- Credit: @sashaMSU
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405127
-- Reuse the bounded square-divisor check with a smaller bound.
private abbrev smallSquares (r : Nat) : Prop :=
  0 < r ∧ ∀ d : Fin 20, 2 ≤ d.val → ¬ d.val * d.val ∣ r

private theorem toSquarefree {r : Nat} (h : smallSquares r) (hr : r < 20 * 20) :
    Squarefree r := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hdiv
  have hpp := Nat.le_of_dvd h.1 hdiv
  have hlt : p < 20 := by
    apply Nat.lt_of_not_ge
    intro he
    have := Nat.mul_le_mul he he
    omega
  exact h.2 ⟨p, hlt⟩ hp.two_le hdiv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.twoRepresentations (n : Nat) (lo : 1 < n) (hi : n < 377) (ho : Odd n) :
    ∃ a b k r : Nat, a < b ∧ b ≤ 4 ∧
      Squarefree k ∧ n = k + 2 ^ a ∧ Squarefree r ∧ n = r + 2 ^ b := by
  have check : ∀ i : Fin 187, ∃ a : Fin 5,
      smallSquares (2 * i.val + 3 - 2 ^ a.val) ∧
      ∃ b : Fin 5, a.val < b.val ∧ smallSquares (2 * i.val + 3 - 2 ^ b.val) := by
    decide +kernel
  obtain ⟨j, hj⟩ := ho
  let i : Fin 187 := ⟨j - 1, by omega⟩
  have hn : n = 2 * i.val + 3 := by dsimp [i]; omega
  obtain ⟨a, ha, b, hab, hb⟩ := check i
  rw [← hn] at ha hb
  have rep (e : Nat) (h : smallSquares (n - 2 ^ e)) :
      Squarefree (n - 2 ^ e) ∧ n = (n - 2 ^ e) + 2 ^ e := by
    have := h.1
    exact ⟨toSquarefree h (Nat.lt_of_le_of_lt (Nat.sub_le n _) (by omega)),
      (Nat.sub_add_cancel (by omega : 2 ^ e ≤ n)).symm⟩
  exact ⟨a.val, b.val, _, _, hab, by omega, (rep _ ha).1, (rep _ ha).2, rep _ hb⟩

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_finite_bound2_R3_H2_R1.H1 := by
  intro n lo hi ho _ _
  obtain ⟨a, _, k, _, _, _, hk, he, _⟩ := OMA.twoRepresentations n lo (by omega) ho
  exact ⟨k, a, hk, he⟩
