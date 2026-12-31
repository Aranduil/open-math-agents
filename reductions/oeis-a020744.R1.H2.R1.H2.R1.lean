import OMAReductions.R_oeis_a020744_R1_H2_R1

namespace OMA.R_oeis_a020744_R1_H2_R1_H2_R1

/-- On each certified range the third prime can be chosen to be 3. -/
def H1 : Prop := ∀ n : ℕ, 155 < n → n ≤ 130000 → Odd n →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q + 3

def H2 : Prop := ∀ n : ℕ, 130000 < n → n ≤ 260000 → Odd n →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q + 3

def H3 : Prop := ∀ n : ℕ, 260000 < n → n ≤ 400000 → Odd n →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q + 3

def H4 : Prop := ∀ n : ℕ, 400000 < n → Odd n →
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n = p + q + r

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a020744_R1_H2_R1.H2 := by
  intro low middle high tail n hn ho
  rcases Nat.lt_or_ge 400000 n with h | h
  · exact tail n h ho
  · have finite : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q + 3 := by
      rcases Nat.lt_or_ge 260000 n with h260 | h260
      · exact high n h260 h ho
      · rcases Nat.lt_or_ge 130000 n with h130 | h130
        · exact middle n h130 h260 ho
        · exact low n hn h130 ho
    obtain ⟨p, q, hp, hq, he⟩ := finite
    exact ⟨p, q, 3, hp, hq, Nat.prime_three, he⟩

end OMA.R_oeis_a020744_R1_H2_R1_H2_R1
