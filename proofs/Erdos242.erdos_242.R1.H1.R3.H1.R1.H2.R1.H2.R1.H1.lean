import OMAReductions.R_Erdos242_erdos_242_R1_H1_R3_H1_R1_H2_R1_H2_R1

-- Step Erdos242.erdos_242.R1.H1.R3.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos242.erdos_242.R1.H1.R3.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- Source: https://lefttosolve.com/r/193325#proofs/Erdos242.erdos_242.R1.H1.R3.H2.R1.H2.R1.H2.R1.H1.lean
-- H1 := ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → p%24=1 →     (∀ l : ℕ, l.Prime → l ∣ ((p+3)/4) → l%3=1) →     (∀ l : ℕ, l.Prime → l ∣ ((3*p+1)/4) → l%3=1) →     (∀ l : ℕ, l.Prime → l ∣ ((p+7)/4) → (l%7=1 ∨ l%7=2 ∨ l%7=4)) →     (∀ l : ℕ, l.Prime → l ∣ ((7*p+1)/4) → (l%7=1 ∨ l%7=2 ∨ l%7=4)) →     (∃ q : ℕ, q.Prime ∧ 7 < q ∧ q < p ∧ q%4=3 ∧ q ∣ p^2+1-p) →     (∀ q a b : ℕ, q.Prime → 7 < q → q < p → q%4=3 → q ∣ p^2+1-p →       a ∣ ((p+q)/4) → b ∣ ((p+q)/4) → (a : ZMod q)^3=(b : ZMod q)^3 → (a : ZMod q)=(b : ZMod q)) →     ∃ s X N : ℕ, 7 < s ∧ s < p ∧ 4*X=p+s ∧ 4*N=p*s+1 ∧       ((∃ d : ℕ, d ∣ X^2 ∧ (s ∣ d+X ∨ s ∣ 4*d+1)) ∨ (∃ d : ℕ, d ∣ N^2 ∧ (s ∣ d+N ∨ s ∣ 4*d+1)))

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1_H1_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp hmod h₁ h₂ h₃ _ _ _
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = 24 * k + 1 := ⟨p / 24, by omega⟩
  have hk : 25 ≤ k := by omega
  have hk' : k ≤ 49 := by omega
  exfalso
  -- 25候補を小さい順に調べ、合成数か、指定された剰余条件に反する素因数を示す。
  interval_cases k
  · exact absurd (h₂ 11 (by decide) (by decide)) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 625) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 649) (by decide) (by decide) hp
  · exact absurd (h₂ 5 (by decide) (by decide)) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 697) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 721) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 745) (by decide) (by decide) hp
  · exact absurd (h₃ 97 (by decide) (by decide)) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 793) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 817) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 29 ∣ 841) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 865) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 889) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 913) (by decide) (by decide) hp
  · exact absurd (h₁ 5 (by decide) (by decide)) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 31 ∣ 961) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 985) (by decide) (by decide) hp
  · exact absurd (h₁ 11 (by decide) (by decide)) (by decide)
  · exact absurd (h₂ 5 (by decide) (by decide)) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 1057) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 1081) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 1105) (by decide) (by decide) hp
  · exact absurd (h₂ 11 (by decide) (by decide)) (by decide)
  · exact absurd (h₁ 17 (by decide) (by decide)) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 1177) (by decide) (by decide) hp
