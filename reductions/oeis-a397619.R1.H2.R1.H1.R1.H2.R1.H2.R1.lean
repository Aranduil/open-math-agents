import OMAReductions.R_oeis_a397619_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a397619_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → 5000 < 2*n+1 → ∀ a b : ℕ, a < n → b < n → a ≠ b →
    ∃ (v : ℕ) (l : List ℕ), (v=2*a+1 ∨ v=2*b+1) ∧
      (l++[v]).Perm (List.range (2*n)) ∧ (l++[v]).IsChain (fun a b : ℕ => Nat.Prime (a.succ*b.succ+1))

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → 5000 < 2*n+1 → ∀ a b : ℕ, a < n → b < n → a ≠ b →
    ∃ (v : ℕ) (l : List ℕ), (v=2*a+1 ∨ v=2*b+1) ∧
      (l++[v]).Perm (List.range (2*n)) ∧ (l++[v]).IsChain (fun a b : ℕ => Nat.Prime (a.succ*b.succ+1))

theorem main : H1 → H2 → OMA.R_oeis_a397619_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a397619_R1_H2_R1_H1_R1_H2_R1_H2_R1
