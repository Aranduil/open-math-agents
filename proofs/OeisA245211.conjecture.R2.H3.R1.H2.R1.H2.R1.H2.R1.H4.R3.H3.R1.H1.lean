import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R1

-- Step OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R3.H3.R1.H1: hypothesis H1 of reduction OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R3.H3.R1
-- Credit: @yidakra
-- H1 := ∀ n : ℕ, n ≤ 300 → Squarefree n → 99 ≤ n.primeFactors.card →     Odd n.primeFactors.card →     (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →     (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) →     n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 →     n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 →     n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 →     n.primeFactors.card ≠ 295 → n.primeFactors.card ≠ 141 →     (¬ (       (∃ m t e : ℕ, ∃ L : List ℕ,       m.Prime ∧ m ≤ 2 ^ (n.primeFactors.card - 1) ∧       t + 2 ≤ n.primeFactors.card ∧       2 ^ (n.primeFactors.card - 1) % m = 4 ∧ 2 ^ (n.primeFactors.card - 2) % m = 2 ∧       2 ^ t % m = 20 ∧ 32 % m ≠ 0 ∧ 20 % m ≠ 0 ∧       (∀ q ∈ (3 :: 3 :: e :: L : List ℕ), q.Prime) ∧       (3 :: 3 :: e :: L : List ℕ).prod = 2 ^ n.primeFactors.card + 1 ∧       e % 3 = 2 ∧ e % m = 1 ∧ (∀ q ∈ L, q % 3 = 1 ∧ q % m = 1)) ∨       (∃ l : ℕ, l.Prime ∧ 3 < l ∧ n.primeFactors.card = 3 * l ∧       IsPrimitiveRoot (2 : ZMod l) (l - 1) ∧       ∃ d : ℕ, (l - 1) / 2 < d ∧ d < l - 1 ∧ (2 : ZMod l) ^ d = -3))) →     OeisA245211.a n ≠ n

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R1.H1 := by
  intro n
  intros
  exfalso
  have hc : 9 ≤ n.primeFactors.card := by omega
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hc
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.prod_primeFactors_dvd n)
  have h2 := Finset.pow_card_le_prod n.primeFactors (fun p => p) 2
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h8 : 2 ^ 9 ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) hc).trans (h2.trans hle)
  omega
