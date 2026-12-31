import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/- In this residue class the first term is a multiple of three.
It also fails the base-two test throughout the interval, so we
do not need the sieve hypotheses for the other four terms. -/

private theorem first_term :
    ∀ i : Fin 280, let m := 50343 + 180 * i.val
      2 ^ (m - 1) % m ≠ 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi hr _ h
  have h0 : OMA.S_oeis_a230668.Good m := h 0 (by decide)
  let i : Fin 280 := ⟨m / 180 - 279, by omega⟩
  have hm : 50343 + 180 * i.val = m := by dsimp [i]; omega
  rcases h0 with hp | ⟨_, ht⟩
  · have hd : 3 ∣ m := by omega
    have := (Nat.Prime.dvd_iff_eq hp (by decide)).mp hd
    omega
  · have htest := first_term i
    dsimp only at htest
    rw [hm] at htest
    exact htest ht
