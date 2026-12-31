import OMAReductions.R_oeis_a025064_R1_H2_R3_H2_R1_H1_R1

/-!
The residue exclusions leave precisely the primes 67 and 139 in the
specified range. For each, a factorization of p² - 1 + a² as
(a + b)(a + c) gives a strictly increasing positive triple.
-/

private theorem remaining_primes : ∀ i : Fin 301,
    let p := i.val
    (47 ≤ p ∧ p % 8 = 3 ∧
      ¬ (p % 9 = 1 ∨ p % 9 = 8) ∧
      ¬ (p % 7 = 2 ∨ p % 7 = 5) ∧
      ¬ (p % 11 = 5 ∨ p % 11 = 6) ∧
      ¬ (p % 13 = 6 ∨ p % 13 = 7) ∧
      ¬ (p % 19 = 2 ∨ p % 19 = 17) ∧
      ¬ (p % 19 = 4 ∨ p % 19 = 15) ∧ p.Prime) ↔
    p = 67 ∨ p = 139 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a025064_R1_H2_R3_H2_R1_H1_R1.H1 := by
  intro p hu hp hl h8 h9 h7 h11 h13 h19 h19'
  have cases_p : p = 67 ∨ p = 139 :=
    (remaining_primes ⟨p, Nat.lt_succ_of_le hu⟩).mp
      ⟨hl, h8, h9, h7, h11, h13, h19, h19', hp⟩
  rcases cases_p with rfl | rfl
  · exact ⟨6, 7, 342, by decide⟩
  · exact ⟨3, 14, 1134, by decide⟩
