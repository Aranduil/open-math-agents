import OMAReductions.R_Hadamard_HadamardConjecture_R3_H1_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R3_H1_R1_H1_R1_H1_R1

open Matrix

def H1 : Prop :=
  ∀ k v : ℕ, k ≤ 75 → 1 < k → Odd k → v + 1 = 2 * k →
    ¬ IsPrimePow v → ¬ IsPrimePow (4 * k - 1) → ¬ 3 ∣ v →
    ∃ A B : Finset (ZMod v), ∀ t : ZMod v, t ≠ 0 → t.val < k →
      k ≤ (A.filter fun x => x + t ∉ A).card + (B.filter fun x => x + t ∉ B).card

def H2 : Prop :=
  ∀ k v : ℕ, 75 < k → k ≤ 150 → 1 < k → Odd k → v + 1 = 2 * k →
    ¬ IsPrimePow v → ¬ IsPrimePow (4 * k - 1) → ¬ 3 ∣ v →
    ∃ A B : Finset (ZMod v), ∀ t : ZMod v, t ≠ 0 → t.val < k →
      k ≤ (A.filter fun x => x + t ∉ A).card + (B.filter fun x => x + t ∉ B).card

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 k v hhi
  by_cases h : k ≤ 75
  · exact h1 k v h
  · exact h2 k v (Nat.lt_of_not_ge h) hhi

end OMA.R_Hadamard_HadamardConjecture_R3_H1_R1_H1_R1_H1_R1
