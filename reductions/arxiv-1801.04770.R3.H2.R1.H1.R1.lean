import OMAReductions.R_arxiv_1801_04770_R3_H2_R1

/-!
Bisect H1 at a = 150.
-/

namespace OMA.R_arxiv_1801_04770_R3_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a b n d u v : ℕ, a ≤ 150 → 2 < a → a < b → 6 < n →
    (∀ m : ℕ, m ∣ n → 6 < m → m = n) → Odd n → ¬ IsSquare (a * b) →
    0 < d → 0 < u → u < v → u.Coprime v →
    a ^ n - 2 = d * u ^ 2 → (a ^ n - 2) ^ 3 < 4 * (b ^ n - 2) * u ^ 4 →
    b ^ n - 2 ≠ d * v ^ 2

def H2 : Prop :=
  ∀ a b n d u v : ℕ, 150 < a → a ≤ 300 → 2 < a → a < b → 6 < n →
    (∀ m : ℕ, m ∣ n → 6 < m → m = n) → Odd n → ¬ IsSquare (a * b) →
    0 < d → 0 < u → u < v → u.Coprime v →
    a ^ n - 2 = d * u ^ 2 → (a ^ n - 2) ^ 3 < 4 * (b ^ n - 2) * u ^ 4 →
    b ^ n - 2 ≠ d * v ^ 2

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R3_H2_R1.H1 := by
  intro h1 h2 a b n d u v hhi
  by_cases h : a ≤ 150
  · exact h1 a b n d u v h
  · exact h2 a b n d u v (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_1801_04770_R3_H2_R1_H1_R1
