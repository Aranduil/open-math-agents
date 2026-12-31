import OMAReductions.R_Catalan_pillais_conjecture_R2_H3_R1

/-!
Bisect H1 at a = 150.
-/

namespace OMA.R_Catalan_pillais_conjecture_R2_H3_R1_H1_R1

def H1 : Prop :=
  ∀ a b c : ℕ, a ≤ 150 → 0 < a → 0 < b → 0 < c → a.Coprime b → ∃ P : ℕ,
    ∀ x y p q : ℕ, 1 < x → 1 < y → x.Coprime y →
      p.Prime → q.Prime → 2 < p → 2 < q → ((x < y ∧ p < q) ∨ (y < x ∧ q < p)) →
      a * x ^ q = b * y ^ p + c → min p q ≤ P

def H2 : Prop :=
  ∀ a b c : ℕ, 150 < a → a ≤ 300 → 0 < a → 0 < b → 0 < c → a.Coprime b → ∃ P : ℕ,
    ∀ x y p q : ℕ, 1 < x → 1 < y → x.Coprime y →
      p.Prime → q.Prime → 2 < p → 2 < q → ((x < y ∧ p < q) ∨ (y < x ∧ q < p)) →
      a * x ^ q = b * y ^ p + c → min p q ≤ P

theorem main : H1 → H2 → OMA.R_Catalan_pillais_conjecture_R2_H3_R1.H1 := by
  intro h1 h2 a b c hhi
  by_cases h : a ≤ 150
  · exact h1 a b c h
  · exact h2 a b c (Nat.lt_of_not_ge h) hhi

end OMA.R_Catalan_pillais_conjecture_R2_H3_R1_H1_R1
