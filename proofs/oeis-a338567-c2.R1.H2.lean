import OMAReductions.R_oeis_a338567_c2_R1

/-!
# Verification of OEIS-A338567-C2 for primes `p <= 200` (`R1.H2`)

Checks every prime `p <= 200` directly, computing `nextPrime` by stepping one integer at a time.
-/

section
open OMA.S_oeis_a338567_c2 OMA.R_oeis_a338567_c2_R1

private lemma np1 (a : ℕ) (h : (a + 1).Prime) : nextPrime a = a + 1 :=
  le_antisymm (Nat.sInf_le ⟨a.lt_succ_self, h⟩) (nextPrime_spec a).1

private lemma np0 (a : ℕ) (h : ¬(a + 1).Prime) : nextPrime a = nextPrime (a + 1) :=
  congrArg sInf (Set.ext fun q => and_congr_left fun hq => by
    have : q ≠ a + 1 := fun e => h (e ▸ hq)
    omega)

theorem OMA.solution : OMA.R_oeis_a338567_c2_R1.H2 := by
  intro p hp hle hmp
  interval_cases p <;> norm_num at hp <;> norm_num [np0, np1] at hmp <;> decide
end
