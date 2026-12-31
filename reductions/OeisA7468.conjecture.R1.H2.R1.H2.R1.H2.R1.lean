import OMAReductions.R_OeisA7468_conjecture_R1_H2_R1_H2_R1

/-!
Split tail 200 < n at n = 500.
-/

namespace OMA.R_OeisA7468_conjecture_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 500 → n % 2 = 1 → OeisA7468.a n % 8 = 1 →
    (∃ r : Fin 3465, OeisA7468.a n % 3465 = (r.val * r.val) % 3465) →
    ∀ t : ℕ, t * (t + 1) ≠ 2 * (OeisA7468.a n / 8)

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → n % 2 = 1 → OeisA7468.a n % 8 = 1 →
    (∃ r : Fin 3465, OeisA7468.a n % 3465 = (r.val * r.val) % 3465) →
    ∀ t : ℕ, t * (t + 1) ≠ 2 * (OeisA7468.a n / 8)

theorem main : H1 → H2 → OMA.R_OeisA7468_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 500
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA7468_conjecture_R1_H2_R1_H2_R1_H2_R1
