import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R1.H3.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R1.H3.R3
-- Credit: @AaronAugust2
-- H1 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1
-- Proof: port of merged same-tree twin step Erdos1052.erdos_1052.R3.H2.R3.H2 (shorter proof; original credit: @harrisonsmoove).
-- Math: p is odd, so p^e ≡ 1 mod 4 (either p ≡ 1 mod 4, or e = 2r and p^2 ≡ 1 mod 4); hence
-- 2 ∣ 1 + p^e but ¬ 4 ∣ 1 + p^e, so the 2-adic exponent of 1 + p^e is exactly 1
-- (Nat.Prime.pow_dvd_iff_le_factorization).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R3.H1 := by
  intro p e hp hp2 h
  have := hp.eq_two_or_odd.resolve_left hp2
  have w (k) := Nat.prime_two.pow_dvd_iff_le_factorization (k := k) (by positivity : 1 + p ^ e ≠ 0)
  have h1 := w 1
  have h2 := w 2
  have : p ^ e % 4 = 1 := by
    rcases h with ⟨k, rfl⟩ | h
    · have : p ^ 2 % 4 = 1 := by
        rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h <;> simp [Nat.pow_mod, h]
      simp [← two_mul, pow_mul, Nat.pow_mod, this]
    · simp [Nat.pow_mod, h]
  omega
