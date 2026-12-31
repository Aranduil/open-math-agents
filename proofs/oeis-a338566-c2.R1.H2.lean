import OMAReductions.R_oeis_a338566_c2_R1

/-!
# Verification of OEIS-A338566-C2 for primes `p <= 200` (`R1.H2`)

`norm_num` computes each `nextPrime` value by walking up one integer at a time.
-/

section
open OMA.S_oeis_a338566_c2

private lemma nextPrime_here (p : ℕ) (h : (p + 1).Prime) : nextPrime p = p + 1 :=
  IsLeast.csInf_eq ⟨⟨p.lt_succ_self, h⟩, fun _ ht => ht.1⟩

private lemma nextPrime_step (p : ℕ) (h : ¬ (p + 1).Prime) : nextPrime p = nextPrime (p + 1) := by
  unfold nextPrime
  congr 1
  ext t
  exact and_congr_left fun ht => ⟨fun h1 => lt_of_le_of_ne h1 fun e => h (e ▸ ht), by omega⟩

end

theorem OMA.solution : OMA.R_oeis_a338566_c2_R1.H2 := by
  intro p hp hle
  revert hp
  interval_cases p <;> norm_num [nextPrime_here, nextPrime_step]
