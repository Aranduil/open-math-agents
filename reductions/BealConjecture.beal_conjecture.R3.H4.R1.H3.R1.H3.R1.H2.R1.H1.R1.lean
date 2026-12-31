import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H3_R1_H2_R1

/-!
Bisect H1 at r = 150.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ r a b t : ℕ, r ≤ 150 → ∀ u w : ℤ,
    r.Prime → 7 ≤ r → 0 < a → 7 ≤ b → 0 < t → a.Coprime b → ¬ 3 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u w → ¬ (3 : ℤ) ∣ u → w ≠ 0 →
    (b : ℤ) = u ^ 2 - 3 ^ (r - 2) * u * w + 3 ^ (2 * r - 4) * w ^ 2 →
    (⟨2 * u - 3 ^ (r - 2) * w, 3 ^ (r - 2) * w⟩ : Zsqrtd (-3)) ^ r ≠
      ⟨2 ^ (r - 1) * (t : ℤ), 2 ^ (r - 1) * (3 ^ (r - 2) * (a : ℤ) ^ r)⟩

def H2 : Prop :=
  ∀ r a b t : ℕ, 150 < r → r ≤ 300 → ∀ u w : ℤ,
    r.Prime → 7 ≤ r → 0 < a → 7 ≤ b → 0 < t → a.Coprime b → ¬ 3 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u w → ¬ (3 : ℤ) ∣ u → w ≠ 0 →
    (b : ℤ) = u ^ 2 - 3 ^ (r - 2) * u * w + 3 ^ (2 * r - 4) * w ^ 2 →
    (⟨2 * u - 3 ^ (r - 2) * w, 3 ^ (r - 2) * w⟩ : Zsqrtd (-3)) ^ r ≠
      ⟨2 ^ (r - 1) * (t : ℤ), 2 ^ (r - 1) * (3 ^ (r - 2) * (a : ℤ) ^ r)⟩

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 r a b t hhi
  by_cases h : r ≤ 150
  · exact h1 r a b t h
  · exact h2 r a b t (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
