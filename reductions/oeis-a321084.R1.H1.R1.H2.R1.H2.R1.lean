import OMAReductions.R_oeis_a321084_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 20.
-/

namespace OMA.R_oeis_a321084_R1_H1_R1_H2_R1_H2_R1

open Nat Finset OMA.S_oeis_a321084

def H1 : Prop :=
  ∀ n p : ℕ, 10 < n → n ≤ 20 → p.Prime → 3511<p →
    let q := 1+S n
    let a := q.factorization p
    2≤a → (2^(p-1) ≡ 1 [MOD p^a]) → (2^(q/p-1) ≡ 1 [MOD p]) →
      ¬ 2^S n ≡ 1 [MOD q / p^a]

def H2 : Prop :=
  ∀ n p : ℕ, 20 < n → p.Prime → 3511<p →
    let q := 1+S n
    let a := q.factorization p
    2≤a → (2^(p-1) ≡ 1 [MOD p^a]) → (2^(q/p-1) ≡ 1 [MOD p]) →
      ¬ 2^S n ≡ 1 [MOD q / p^a]

theorem main : H1 → H2 → OMA.R_oeis_a321084_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n p hlo
  by_cases h : n ≤ 20
  · exact h1 n p hlo h
  · exact h2 n p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a321084_R1_H1_R1_H2_R1_H2_R1
