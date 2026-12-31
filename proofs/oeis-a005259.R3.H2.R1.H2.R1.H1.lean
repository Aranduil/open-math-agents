import OMAReductions.R_oeis_a005259_R3_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
The base-two Wieferich congruence already fails on the whole interval,
even without the primality hypothesis. Check the two natural-number
remainders directly, without enumerating roots of the Apéry polynomials.
-/

private theorem no_congruence :
    ∀ i : Fin 300, 2 ^ (300 + i.val) % (301 + i.val) ^ 2 ≠ 1 % (301 + i.val) ^ 2 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a005259_R3_H2_R1_H2_R1.H1 := by
  intro p hlo hhi _ _ h
  have hn := no_congruence ⟨p - 301, by omega⟩
  change 2 ^ (300 + (p - 301)) % (301 + (p - 301)) ^ 2 ≠ 1 % (301 + (p - 301)) ^ 2 at hn
  rw [show 300 + (p - 301) = p - 1 by omega, show 301 + (p - 301) = p by omega] at hn
  exact (hn h).elim
