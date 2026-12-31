import OMAReductions.R_oeis_a177356_R5_H3_R1

/-!
Bisect H1 at b = 150.
-/

namespace OMA.R_oeis_a177356_R5_H3_R1_H1_R1

def H1 : Prop :=
  ∀ b L : ℕ, b ≤ 150 → 3 ≤ b → ∃ q : ℕ, L ≤ q ∧ 0 < q ∧
    ∀ x y : ℕ, 0 < x → x < b ^ (b + 1) * q - b → b ∣ x →
      0 < y → y < b ^ (b + 1) * q - b → b ∣ y →
      ∃ m : ℕ,
        OMA.S_oeis_a177356.rumorSeq b (b ^ (b + 1) * q - b) x m =
          OMA.S_oeis_a177356.rumorSeq b (b ^ (b + 1) * q - b) y m

def H2 : Prop :=
  ∀ b L : ℕ, 150 < b → b ≤ 300 → 3 ≤ b → ∃ q : ℕ, L ≤ q ∧ 0 < q ∧
    ∀ x y : ℕ, 0 < x → x < b ^ (b + 1) * q - b → b ∣ x →
      0 < y → y < b ^ (b + 1) * q - b → b ∣ y →
      ∃ m : ℕ,
        OMA.S_oeis_a177356.rumorSeq b (b ^ (b + 1) * q - b) x m =
          OMA.S_oeis_a177356.rumorSeq b (b ^ (b + 1) * q - b) y m

theorem main : H1 → H2 → OMA.R_oeis_a177356_R5_H3_R1.H1 := by
  intro h1 h2 b L hhi
  by_cases h : b ≤ 150
  · exact h1 b L h
  · exact h2 b L (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a177356_R5_H3_R1_H1_R1
