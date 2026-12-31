import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1216.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 608 < k → k ≤ 1216 → (k % 3 = 1 ∨ k % 3 = 2) →
    ∃ C J : ℕ, ∀ j ≥ J, ∀ n : ℕ, [NeZero n] → ∀ S : Finset (ZMod n),
      n ≤ S.card * 2 ^ j →
      n ^ 2 ≤ ((S ×ˢ (Finset.univ : Finset (ZMod n))).filter
        (fun p => ∀ i ∈ Finset.range k, p.1 + i • p.2 ∈ S)).card * 2 ^ (j ^ C)

def H2 : Prop :=
  ∀ k : ℕ, 1216 < k → (k % 3 = 1 ∨ k % 3 = 2) →
    ∃ C J : ℕ, ∀ j ≥ J, ∀ n : ℕ, [NeZero n] → ∀ S : Finset (ZMod n),
      n ≤ S.card * 2 ^ j →
      n ^ 2 ≤ ((S ×ˢ (Finset.univ : Finset (ZMod n))).filter
        (fun p => ∀ i ∈ Finset.range k, p.1 + i • p.2 ∈ S)).card * 2 ^ (j ^ C)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1216
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
