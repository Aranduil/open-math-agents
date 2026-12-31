import OMAReductions.R_oeis_a005479_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-!
Bisect H1 band (311, 622] at t = 466.
-/

namespace OMA.R_oeis_a005479_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1

open OMA.S_oeis_a005479

def H1 : Prop :=
  ∀ t : ℕ, 311 < t → t ≤ 466 → t % 4 = 3 →
    lucas (2 ^ t) % 210 = 107 → lucas (2 ^ t) % 11 = 3 →
    2 ^ (t + 1) ∣ lucas (2 ^ t) + 1 → ¬ (lucas (2 ^ t)).Prime

def H2 : Prop :=
  ∀ t : ℕ, 466 < t → t ≤ 622 → t % 4 = 3 →
    lucas (2 ^ t) % 210 = 107 → lucas (2 ^ t) % 11 = 3 →
    2 ^ (t + 1) ∣ lucas (2 ^ t) + 1 → ¬ (lucas (2 ^ t)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a005479_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 t hlo hhi
  by_cases h : t ≤ 466
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a005479_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
