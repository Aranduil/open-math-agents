import OMAReductions.R_oeis_a364456_R1

/-!
Split tail 2 ≤ n at n = 302.
-/

namespace OMA.R_oeis_a364456_R1_H2_R1

open OMA.S_oeis_a364456

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → IsGreatest {q : ℕ | q.Prime ∧ q < f n - 1} (f n - a n)

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → IsGreatest {q : ℕ | q.Prime ∧ q < f n - 1} (f n - a n)

theorem main : H1 → H2 → OMA.R_oeis_a364456_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a364456_R1_H2_R1
