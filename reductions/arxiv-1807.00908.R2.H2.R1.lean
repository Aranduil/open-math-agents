import OMAReductions.R_arxiv_1807_00908_R2

-- Reduction arxiv-1807.00908.R2.H2.R1 of step arxiv-1807.00908.R2.H2
-- Credit: @Gonhog-Creator

/-!
Band split at n = 10^6 of the orbit-merge claim for the 7x+-1 map
(f n = 7n+1 if n % 4 = 1, 7n-1 if n % 4 = 3, n/2 otherwise), restricted
to n % 8 = 5 in the unsieved residue classes. H1 covers the finite
band, verified externally for all 54939 admissible n <= 10^6: every
orbit dips below its starting value within 2487 iterations, which
gives the merge witness m = f^[i] n < n with j = 0. H2 is the open
residual conjecture on the tail.
-/

namespace OMA.R_arxiv_1807_00908_R2_H2_R1

open OMA.S_arxiv_1807_00908

/-- Finite band, externally verified. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 1000000 → n % 8 = 5 →
    n % 64 ∉ ([5,13,51,59] : List ℕ) →
    n % 343 ∉ ([36,50,111,146,197,232,293,307,4,39,143,157,186,200,304,339] : List ℕ) →
    (n % 7 ≠ 2 ∧ n % 7 ≠ 5 ∧ n % 49 ∉ ([8,20,29,41] : List ℕ)) →
    ∃ m, 0 < m ∧ m < n ∧ ∃ i j : ℕ, f^[i] n = f^[j] m

/-- Open tail. -/
def H2 : Prop := ∀ n : ℕ, 1000000 < n → n % 8 = 5 →
    n % 64 ∉ ([5,13,51,59] : List ℕ) →
    n % 343 ∉ ([36,50,111,146,197,232,293,307,4,39,143,157,186,200,304,339] : List ℕ) →
    (n % 7 ≠ 2 ∧ n % 7 ≠ 5 ∧ n % 49 ∉ ([8,20,29,41] : List ℕ)) →
    ∃ m, 0 < m ∧ m < n ∧ ∃ i j : ℕ, f^[i] n = f^[j] m

theorem main : H1 → H2 → OMA.R_arxiv_1807_00908_R2.H2 := by
  intro h1 h2 n hn8 h64 h343 h7
  by_cases hle : n ≤ 1000000
  · exact h1 n hle hn8 h64 h343 h7
  · exact h2 n (Nat.lt_of_not_ge hle) hn8 h64 h343 h7

end OMA.R_arxiv_1807_00908_R2_H2_R1
