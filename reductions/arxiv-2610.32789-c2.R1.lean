import OMAStatements.S_arxiv_2610_32789_c2

/-!
# Reduction of the ternary distance-3 Hamming density conjecture

Separates the trivial upper bound T(q, n, r) <= q^n and the exact small
values T(3, n, 3) = 3^n for n <= 2 from the asymptotic limit conjecture.
-/

namespace OMA.R_arxiv_2610_32789_c2_R1

open OMA.S_arxiv_2610_32789_c2 Asymptotics Filter

def H1 : Prop := ∀ q n r : ℕ, T q n r ≤ q ^ n

def H2 : Prop := ∀ n : ℕ, n ≤ 2 → T 3 n 3 = 3 ^ n

def H3 : Prop :=
  (∀ q n r : ℕ, T q n r ≤ q ^ n) →
  (∀ n : ℕ, n ≤ 2 → T 3 n 3 = 3 ^ n) →
  Tendsto (fun n : ℕ => (T 3 n 3 : ℝ) / (3 : ℝ) ^ n) atTop (nhds 0)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2610_32789_c2.main := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_arxiv_2610_32789_c2_R1
