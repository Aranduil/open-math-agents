import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ a b k r s t : ℕ, a ≤ 75 → 0 < a → 0 < b → a.Coprime b → k.Prime → Odd k → k ≠ 7 → k ≠ 3 →
    (r = 4 ∨ (r.Prime ∧ Odd r)) → ¬ k ∣ a + b → a + b = s ^ r → r = k → 2 ≤ t →
    ¬ k ∣ a * b →
    (¬ ∃ q : ℕ, q.Prime ∧
      (∀ x y : ZMod q, x ^ k ≠ 0 → y ^ k ≠ 0 → x ^ k + 1 ≠ y ^ k) ∧
      (∀ x : ZMod q, x ^ k ≠ (k : ZMod q))) →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ r

def H2 : Prop :=
  ∀ a b k r s t : ℕ, 75 < a → a ≤ 150 → 0 < a → 0 < b → a.Coprime b → k.Prime → Odd k → k ≠ 7 → k ≠ 3 →
    (r = 4 ∨ (r.Prime ∧ Odd r)) → ¬ k ∣ a + b → a + b = s ^ r → r = k → 2 ≤ t →
    ¬ k ∣ a * b →
    (¬ ∃ q : ℕ, q.Prime ∧
      (∀ x y : ZMod q, x ^ k ≠ 0 → y ^ k ≠ 0 → x ^ k + 1 ≠ y ^ k) ∧
      (∀ x : ZMod q, x ^ k ≠ (k : ZMod q))) →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 a b k r s t hhi
  by_cases h : a ≤ 75
  · exact h1 a b k r s t h
  · exact h2 a b k r s t (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
