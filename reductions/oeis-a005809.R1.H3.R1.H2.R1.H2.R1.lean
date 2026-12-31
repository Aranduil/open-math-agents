import OMAReductions.R_oeis_a005809_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1608.
-/

namespace OMA.R_oeis_a005809_R1_H3_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 804 < n → n ≤ 1608 → n%2=1 →
    (∀ p : ℕ, p.Prime → p ∣ n →
      ((Ico 1 (Nat.log p (3*n)+1)).filter (fun i => p^i ≤ n%p^i + (2*n)%p^i)).card =
        if p=3 then 1 else 0) →
    (Nat.choose (3*n) n ≡ 3 [MOD n^3]) → n.Prime

def H2 : Prop :=
  ∀ n : ℕ, 1608 < n → n%2=1 →
    (∀ p : ℕ, p.Prime → p ∣ n →
      ((Ico 1 (Nat.log p (3*n)+1)).filter (fun i => p^i ≤ n%p^i + (2*n)%p^i)).card =
        if p=3 then 1 else 0) →
    (Nat.choose (3*n) n ≡ 3 [MOD n^3]) → n.Prime

theorem main : H1 → H2 → OMA.R_oeis_a005809_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1608
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a005809_R1_H3_R1_H2_R1_H2_R1
