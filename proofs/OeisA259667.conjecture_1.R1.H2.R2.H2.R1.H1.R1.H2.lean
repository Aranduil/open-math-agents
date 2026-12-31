import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R1_H1_R1

-- Step OeisA259667.conjecture_1.R1.H2.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction OeisA259667.conjecture_1.R1.H2.R2.H2.R1.H1.R1
-- Credit: @huurou
-- H2 := ∀ j : ℕ, 150 < j → j ≤ 300 → j ≠ 0 → j ≠ 2 → ∃ n : ℕ,     j / 3^n % 3 = ((2*4^(j % 3^n)-1) / 3^(n+1) + 1) % 3

set_option maxRecDepth 4096 in
private theorem digitWitness : ∀ i : Fin 150, ∃ n : Fin 12,
    (i.val + 151) / 3 ^ n.val % 3 =
      ((2 * 4 ^ ((i.val + 151) % 3 ^ n.val) - 1) / 3 ^ (n.val + 1) + 1) % 3 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R1_H1_R1.H2 := by
  intro j hlo hhi _ _
  let i : Fin 150 := ⟨j - 151, by omega⟩
  have hi : i.val + 151 = j := by
    change j - 151 + 151 = j
    omega
  obtain ⟨n, hn⟩ := digitWitness i
  rw [hi] at hn
  exact ⟨n.val, hn⟩
