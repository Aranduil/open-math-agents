import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H1_R1_H1_R1

open Mathoverflow75792

def H1 : Prop :=
  ∀ n u v b c : ℕ, n ≤ 150 → 3 ≤ n → 2 ≤ u → u ≤ v → 1 + u*v = 2^n →
    Reachable u b → Reachable v c → 2*n ≤ 1+b+c

def H2 : Prop :=
  ∀ n u v b c : ℕ, 150 < n → n ≤ 300 → 3 ≤ n → 2 ≤ u → u ≤ v → 1 + u*v = 2^n →
    Reachable u b → Reachable v c → 2*n ≤ 1+b+c

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H1_R1.H1 := by
  intro h1 h2 n u v b c hhi
  by_cases h : n ≤ 150
  · exact h1 n u v b c h
  · exact h2 n u v b c (Nat.lt_of_not_ge h) hhi

end OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H1_R1_H1_R1
