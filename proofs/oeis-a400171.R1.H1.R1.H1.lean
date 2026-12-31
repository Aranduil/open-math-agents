import OMAReductions.R_oeis_a400171_R1_H1_R1
import Mathlib

open OMA.S_oeis_a400171 OMA.R_oeis_a400171_R1

-- The weights for 2 and 3 sum to three. Every subsequent weight is a multiple
-- of three, while the derivative stays nonzero modulo three.
private lemma three_separates (q : ℕ) (hq : 3 ≤ q) :
    3 ∣ primorialLog (primorial q) ∧ ¬ 3 ∣ arithmeticDerivative (primorial q) := by
  induction q, hq using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [radix_step (Nat.succ_pos n), Nat.add_one_sub_one]
    split_ifs with hp
    · have hw := Nat.prime_three.dvd_primorial_iff.mpr hn
      have hl : primorialLog (n + 1) = primorial n := by
        simpa using log_prime_pow hp 1
      rw [log_mul (primorial_ne_zero _) hp.ne_zero, hl,
        derivative_mul (primorial_ne_zero _) hp.ne_zero, derivative_prime hp, mul_one]
      refine ⟨dvd_add ih.1 hw, fun h => ?_⟩
      have hd : 3 ∣ n.succ * arithmeticDerivative (primorial n) := by omega
      rcases Nat.prime_three.dvd_mul.mp hd with he | he
      · rcases (Nat.dvd_prime hp).mp he with he | he <;> omega
      · exact ih.2 he
    · exact ih

theorem OMA.solution : OMA.R_oeis_a400171_R1_H1_R1.H1 := by
  intro q u hq _ hqu _ he
  by_cases h : 3 ≤ q
  · obtain ⟨hl, hd⟩ := three_separates q h
    exact hd (he.symm ▸ hl.mul_left u)
  · have hq2 := hq.two_le
    have h2 : q = 2 := by omega
    subst q
    rw [show primorial 2 = 2 by decide, derivative_prime Nat.prime_two,
      show primorialLog 2 = 1 by decide +kernel, mul_one] at he
    omega
