import OMAReductions.R_oeis_a059965_R1_H2_R1

namespace OMA.R_oeis_a059965_R1_H2_R1_H2_R1

/-- The finite interval after the preceding certificate, including the upper endpoint. -/
def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 6000 →
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

/-- Goldbach for the even tail after subtracting the prime 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 6000 < n → Even n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n - 2

/-- An even sum of three primes contains 2. -/
theorem two_primes_of_even_sum_three {n p q r : ℕ} (hn : Even n)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (h : p + q + r = n) : ∃ a b : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ a + b = n - 2 := by
  have htwo : p = 2 ∨ q = 2 ∨ r = 2 := by
    by_contra! hne
    obtain ⟨i, hi⟩ := hn
    obtain ⟨j, hj⟩ := hp.odd_of_ne_two hne.1
    obtain ⟨k, hk⟩ := hq.odd_of_ne_two hne.2.1
    obtain ⟨l, hl⟩ := hr.odd_of_ne_two hne.2.2
    omega
  rcases htwo with hp₂ | hq₂ | hr₂
  · exact ⟨q, r, hq, hr, by omega⟩
  · exact ⟨p, r, hp, hr, by omega⟩
  · exact ⟨p, q, hp, hq, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a059965_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn _
  by_cases hn' : n ≤ 6000
  · exact h₁ n hn hn'
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨p, q, hp, hq, hpq⟩ := h₂ n (by omega) he
    exact ⟨2, p, q, Nat.prime_two, hp, hq, by omega⟩
  have hcut : 400 < 6000 := by decide
  have he : Even (n - 1) := by
    obtain ⟨i, hi⟩ := ho
    exact ⟨i, by omega⟩
  have hpq : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n - 1 - 2 := by
    by_cases hm : n - 1 ≤ 6000
    · obtain ⟨p, q, r, hp, hq, hr, hs⟩ := h₁ (n - 1) (by omega) hm
      exact two_primes_of_even_sum_three he hp hq hr hs
    · exact h₂ (n - 1) (by omega) he
  obtain ⟨p, q, hp, hq, hpq⟩ := hpq
  exact ⟨3, p, q, Nat.prime_three, hp, hq, by omega⟩

/-- On the even tail, the original three-prime assertion implies the pair assertion. -/
theorem even_tail_pair (h : OMA.R_oeis_a059965_R1_H2_R1.H2) : H2 := by
  intro n hn he
  have hcut : 400 < 6000 := by decide
  obtain ⟨p, q, r, hp, hq, hr, hs⟩ := h n (by omega) (by omega)
  exact two_primes_of_even_sum_three he hp hq hr hs

end OMA.R_oeis_a059965_R1_H2_R1_H2_R1
