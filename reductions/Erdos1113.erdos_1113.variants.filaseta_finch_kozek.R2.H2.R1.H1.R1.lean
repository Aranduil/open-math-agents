import OMAReductions.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2_H2_R1_H1_R1

open Erdos1113

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → k.IsSierpinskiNumber → ¬ k.IsPerfectPower →
    ¬ (k ≡ 78557 [MOD 70050435]) → HasFinitePrimeCoveringSet k

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k.IsSierpinskiNumber → ¬ k.IsPerfectPower →
    ¬ (k ≡ 78557 [MOD 70050435]) → HasFinitePrimeCoveringSet k

theorem main : H1 → H2 → OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2_H2_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2_H2_R1_H1_R1
