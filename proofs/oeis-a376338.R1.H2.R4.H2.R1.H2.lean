import OMAReductions.R_oeis_a376338_R1_H2_R4_H2_R1

-- Credit: @sunidhiashtekar

namespace TotientResidue

private theorem product_residue {s : Finset ℕ}
    (h : ∀ q ∈ s, (q - 1) % 3 = 0 ∨ (q - 1) % 3 = 1) :
    (∏ q ∈ s, (q - 1)) % 3 = 0 ∨ (∏ q ∈ s, (q - 1)) % 3 = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have hs := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
    have hq' := h q (Finset.mem_insert_self q s)
    rw [Finset.prod_insert hq, Nat.mul_mod]
    rcases hq' with hq' | hq' <;> rcases hs with hs | hs <;> simp [hq', hs]

theorem totient_mod_three {m : ℕ} (hm : Squarefree m) (h3 : ¬ 3 ∣ m) :
    m.totient % 3 = 0 ∨ m.totient % 3 = 1 := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hm,
    Nat.div_self (Nat.pos_of_ne_zero hm.ne_zero), one_mul]
  apply product_residue
  intro q hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  have hq3 : q % 3 ≠ 0 := fun h => h3 ((Nat.dvd_of_mod_eq_zero h).trans hqd)
  omega

theorem base_three {a : ℕ} (ha : 2 ≤ a) (hs : Squarefree (2 * 3 ^ a + 1))
    (heq : 3 ^ (a - 1) = (2 * 3 ^ a + 1).totient + 1) : False := by
  have hpow : 3 ∣ 3 ^ a := dvd_pow_self 3 (by omega)
  have hpred : 3 ∣ 3 ^ (a - 1) := dvd_pow_self 3 (by omega)
  have hr := totient_mod_three hs (by omega)
  omega

end TotientResidue

theorem OMA.solution : OMA.R_oeis_a376338_R1_H2_R4_H2_R1.H2 := by
  intro a ha m _ hs _ heq
  exact TotientResidue.base_three (a := a) (by omega) hs heq
