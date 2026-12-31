import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H3_R1_H2_R1

-- Credit: @vavo

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem small : ∀ i : Fin 301, i.val % 2 = 1 →
    (5 ≤ i.val.primeFactorsList.length ∨ 5 ≤ (i.val + 12).primeFactorsList.length) →
    i.val = 231 ∨ i.val = 243 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H3_R1_H2_R1.H1 := by
  intro n p q e hi odd ha _ _ h
  exfalso
  have eq := small ⟨n, by omega⟩ (Nat.odd_iff.mp odd) h
  have ht := ha.2.2.1
  change n = 231 ∨ n = 243 at eq
  rcases eq with rfl | rfl
  · exact (by decide +kernel : Nat.totient (231 + 12) ≠ Nat.totient 231 + 12) ht
  · exact (by decide +kernel : Nat.totient (243 + 12) ≠ Nat.totient 243 + 12) ht
