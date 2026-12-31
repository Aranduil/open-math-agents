import OMAReductions.R_oeis_a006521_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-
Sieve by the required residue first. In this interval there are 6,287
integers congruent to 1 modulo 8. None satisfies the divisibility,
even without testing primality or the order hypothesis.
-/

private theorem check_blocks :
    ∀ i : Fin 63, ∀ j : Fin 100,
      let p := 50305 + 8 * (100 * i.val + j.val)
      (2 ^ (p - 1) - 1) % p ^ 2 ≠ 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a006521_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi _ h8 hd
  let k := (p - 50305) / 8
  have hk : k < 6300 := by dsimp [k]; omega
  have hp : 50305 + 8 * (100 * (k / 100) + k % 100) = p := by
    dsimp [k]
    omega
  have h := check_blocks ⟨k / 100, by omega⟩ ⟨k % 100, by omega⟩
  dsimp only at h
  rw [hp] at h
  exact (h (Nat.mod_eq_zero_of_dvd hd)).elim
