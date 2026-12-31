import OMAReductions.R_OeisA232616_conjecture_2_R2_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at x = 450.
-/

namespace OMA.R_OeisA232616_conjecture_2_R2_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ x d r t v w : ℕ, 300 < x → x ≤ 450 → 1 < x → ¬ IsSquare x → 1 < d → ¬ 2 ∣ d →
    0 < r → 0 < t → 0 < v → 0 < w → d < 2 ^ t →
    d ^ 2 * r = 2 * t + 1 → (2 ∣ x → (2 * t + 1) % 8 = 7) →
    d * v = x ^ t → w.Coprime v → x.Coprime r → w.Coprime r →
    (∀ q : ℕ, q.Prime → q ∣ x → q ∣ v) → x * v ^ 2 ≠ w ^ 2 + r

def H2 : Prop :=
  ∀ x d r t v w : ℕ, 450 < x → x ≤ 600 → 1 < x → ¬ IsSquare x → 1 < d → ¬ 2 ∣ d →
    0 < r → 0 < t → 0 < v → 0 < w → d < 2 ^ t →
    d ^ 2 * r = 2 * t + 1 → (2 ∣ x → (2 * t + 1) % 8 = 7) →
    d * v = x ^ t → w.Coprime v → x.Coprime r → w.Coprime r →
    (∀ q : ℕ, q.Prime → q ∣ x → q ∣ v) → x * v ^ 2 ≠ w ^ 2 + r

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 x d r t v w hlo hhi
  by_cases h : x ≤ 450
  · exact h1 x d r t v w hlo h
  · exact h2 x d r t v w (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA232616_conjecture_2_R2_H1_R1_H2_R1_H2_R1_H1_R1
