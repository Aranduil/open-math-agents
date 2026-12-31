import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m n k : ℕ, m ≤ 150 → 7 ≤ k → k ≤ 28 → n + k ≤ m → m < k ^ (k * k) * (n + k) →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

def H2 : Prop :=
  ∀ m n k : ℕ, 150 < m → m ≤ 300 → 7 ≤ k → k ≤ 28 → n + k ≤ m → m < k ^ (k * k) * (n + k) →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 m n k hhi
  by_cases h : m ≤ 150
  · exact h1 m n k h
  · exact h2 m n k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
