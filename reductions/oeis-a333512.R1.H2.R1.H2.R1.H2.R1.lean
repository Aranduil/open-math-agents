import OMAReductions.R_oeis_a333512_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a333512_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a333512

def H1 : Prop :=
  ∀ n b : ℕ, 600 < n → n ≤ 1200 → n.Prime → 2 ≤ b → 5 ≤ (Nat.digits b n).length →
    3 ≤ (Nat.digits (b + 3) n).length →
    (Nat.digits (b + 3) n).length + 2 ≤ (Nat.digits b n).length →
    (∀ i < 4, Odd (Nat.digits (b + i) n).length) →
    ¬ ∀ i < 4, (Nat.digits (b + i) n).reverse = Nat.digits (b + i) n

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in

def H2 : Prop :=
  ∀ n b : ℕ, 1200 < n → n.Prime → 2 ≤ b → 5 ≤ (Nat.digits b n).length →
    3 ≤ (Nat.digits (b + 3) n).length →
    (Nat.digits (b + 3) n).length + 2 ≤ (Nat.digits b n).length →
    (∀ i < 4, Odd (Nat.digits (b + i) n).length) →
    ¬ ∀ i < 4, (Nat.digits (b + i) n).reverse = Nat.digits (b + i) n

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in

theorem main : H1 → H2 → OMA.R_oeis_a333512_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n b hlo
  by_cases h : n ≤ 1200
  · exact h1 n b hlo h
  · exact h2 n b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a333512_R1_H2_R1_H2_R1_H2_R1
