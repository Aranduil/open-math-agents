import OMAReductions.R_mo_327108_R1_H2_R2_H2_R1_H2_R1

/-!
Bisect H1 band (409, 818] at M = 613.
-/

namespace OMA.R_mo_327108_R1_H2_R2_H2_R1_H2_R1_H1_R1

open PowerSeries
open scoped PowerSeries.WithPiTopology

def H1 : Prop :=
  ∀ M : ℕ, 409 < M → M ≤ 613 → ¬ IsPrimePow M → ¬ 16 ∣ M →
    (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ^ 3 ∣ M) →
    ∀ q : ℕ, q.Prime → q ∣ M → 11 < q →
      ∃ i : ℕ, Nat.gcd (Fintype.card (Nat.Partition i)) M = q

def H2 : Prop :=
  ∀ M : ℕ, 613 < M → M ≤ 818 → ¬ IsPrimePow M → ¬ 16 ∣ M →
    (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ^ 3 ∣ M) →
    ∀ q : ℕ, q.Prime → q ∣ M → 11 < q →
      ∃ i : ℕ, Nat.gcd (Fintype.card (Nat.Partition i)) M = q

theorem main : H1 → H2 → OMA.R_mo_327108_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 M hlo hhi
  by_cases h : M ≤ 613
  · exact h1 M hlo h
  · exact h2 M (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_327108_R1_H2_R2_H2_R1_H2_R1_H1_R1
