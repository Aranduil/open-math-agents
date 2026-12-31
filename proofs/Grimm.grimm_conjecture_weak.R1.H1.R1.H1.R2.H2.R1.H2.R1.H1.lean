import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R2_H2_R1_H2_R1

-- Step Grimm.grimm_conjecture_weak.R1.H1.R1.H1.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Grimm.grimm_conjecture_weak.R1.H1.R1.H1.R2.H2.R1.H2.R1
-- Credit: @koganei
-- H1 := ∀ n k : ℕ, 300 < n → n ≤ 600 → n ≤ k * 3 ^ (2 ^ ((2 ^ ((2 ^ 192000 : ℕ) ^ 50) : ℕ) ^ 3) : ℕ) →     2 ^ 38 ≤ k → k ^ 12 < n → k ^ 2 ≤ (Nat.log 2 n) ^ 5 →     ¬ ∃ p₁ p₂ e₁ e₂ B₁ B₂ : ℕ,       p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p₁ ≤ k ∧ p₂ ≤ k ∧       1 ≤ e₁ ∧ 1 ≤ e₂ ∧ 1 ≤ B₁ ∧ 1 ≤ B₂ ∧ ¬ p₁ ∣ B₁ ∧ ¬ p₂ ∣ B₂ ∧       B₁ ^ (Nat.primeCounting k / 2) ≤ Nat.factorial (k - 1) ∧       B₂ ^ (Nat.primeCounting k / 2) ≤ Nat.factorial (k - 1) ∧       (B₁ * B₂) ^ 4 < n ∧       n ≤ p₁ ^ e₁ * B₁ ∧ p₁ ^ e₁ * B₁ < n + k ∧       n ≤ p₂ ^ e₂ * B₂ ∧ p₂ ^ e₂ * B₂ < n + k ∧       p₁ ^ e₁ * B₁ ≠ p₂ ^ e₂ * B₂

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro n k hn1 hn2 h3 hk hk12 _
  clear h3
  exfalso
  have h1 : ((2 : ℕ) ^ 38) ^ 12 ≤ k ^ 12 := Nat.pow_le_pow_left hk 12
  have h2 : (600 : ℕ) < ((2 : ℕ) ^ 38) ^ 12 := by norm_num
  omega
