import OMAReductions.R_Erdos396_erdos_396_R49_H2_R1_H3_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_Erdos396_erdos_396_R49_H2_R1_H3_R1_H1_R1

open Filter
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → ∃ r : ℕ, 0 < r ∧ ∀ c : ℕ, 0 < c →
    ∀ᶠ N in (atTop : Filter ℕ), c * ((Finset.Ioc k (N : ℕ)).filter fun n =>
    ∃ p a : ℕ, p.Prime ∧ p ^ r ≤ N ∧ p ^ a ∣ n.descFactorial (k + 1) ∧ ((Finset.Ico 1 (Nat.log p (n + n) + 1)).filter fun i =>
    p ^ i ≤ n % (p ^ i) + n % (p ^ i)).card < a).card < N

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∃ r : ℕ, 0 < r ∧ ∀ c : ℕ, 0 < c →
    ∀ᶠ N in (atTop : Filter ℕ), c * ((Finset.Ioc k (N : ℕ)).filter fun n =>
    ∃ p a : ℕ, p.Prime ∧ p ^ r ≤ N ∧ p ^ a ∣ n.descFactorial (k + 1) ∧ ((Finset.Ico 1 (Nat.log p (n + n) + 1)).filter fun i =>
    p ^ i ≤ n % (p ^ i) + n % (p ^ i)).card < a).card < N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R49_H2_R1_H3_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R49_H2_R1_H3_R1_H1_R1
