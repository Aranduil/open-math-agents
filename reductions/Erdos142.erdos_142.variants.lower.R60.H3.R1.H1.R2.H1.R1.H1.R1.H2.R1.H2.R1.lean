import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1

open Erdos142

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → ∃ B : ℕ, ∀ d p : ℕ, (p + 1).Prime →
    2 ^ ((d + B) ^ B) ≤ p + 1 → ∀ A : Finset (ZMod (p + 1)), p + 1 < A.card * 2 ^ d →
    p + 1 < ((Finset.univ : Finset (ZMod (p + 1) × ZMod (p + 1))).filter
      (fun q => ∀ i : Fin k, q.1 + (i.val : ZMod (p + 1)) * q.2 ∈ A)).card

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → ∃ B : ℕ, ∀ d p : ℕ, (p + 1).Prime →
    2 ^ ((d + B) ^ B) ≤ p + 1 → ∀ A : Finset (ZMod (p + 1)), p + 1 < A.card * 2 ^ d →
    p + 1 < ((Finset.univ : Finset (ZMod (p + 1) × ZMod (p + 1))).filter
      (fun q => ∀ i : Fin k, q.1 + (i.val : ZMod (p + 1)) * q.2 ∈ A)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1
