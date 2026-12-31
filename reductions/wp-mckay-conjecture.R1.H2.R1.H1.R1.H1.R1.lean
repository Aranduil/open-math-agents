import OMAReductions.R_wp_mckay_conjecture_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_wp_mckay_conjecture_R1_H2_R1_H1_R1_H1_R1

open CategoryTheory OMA.S_wp_mckay_conjecture

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (H : Subgroup (Equiv.Perm (Fin n))) (P : Sylow 2 H),
    3 ≤ n → 6 ≤ Nat.card H → 2 ∣ Nat.card H → ¬ (P : Subgroup H).Normal →
    3 ≤ (Subgroup.normalizer (P : Set H)).index →
    (∃ a b : H, a * b ≠ b * a) →
    p'Count H 2 = p'Count (Subgroup.normalizer (P : Set H)) 2

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (H : Subgroup (Equiv.Perm (Fin n))) (P : Sylow 2 H),
    3 ≤ n → 6 ≤ Nat.card H → 2 ∣ Nat.card H → ¬ (P : Subgroup H).Normal →
    3 ≤ (Subgroup.normalizer (P : Set H)).index →
    (∃ a b : H, a * b ≠ b * a) →
    p'Count H 2 = p'Count (Subgroup.normalizer (P : Set H)) 2

theorem main : H1 → H2 → OMA.R_wp_mckay_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_mckay_conjecture_R1_H2_R1_H1_R1_H1_R1
