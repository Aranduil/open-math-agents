import OMAReductions.R_oeis_a344338_R1_H2_R1_H1_R1

/-!
Bisect H1 at a = 150.
-/

namespace OMA.R_oeis_a344338_R1_H2_R1_H1_R1_H1_R1

open Finset OMA.S_oeis_a344338

def H1 : Prop :=
  ∀ a u c v k : ℕ, a ≤ 150 → 0 < a → 0 < v → v < u → a+u ≤ c → 2 ≤ c+v-(a+u) →
    IsLeast {n : ℕ | 4 ≤ n ∧ (∑ z ∈ range u, (a+z)^n) ≤ (∑ z ∈ range v, (c+z)^n)} k →
    (k+1)*v < c → (a+u-1)^k * (v+1) > v*(a+u)^k →
    k < 18 → (∑ z ∈ range (c-a), (a+z)^k) ≤ 10^27 → (∑ z ∈ range u, (a+z)^k) < (∑ z ∈ range v, (c+z)^k)

def H2 : Prop :=
  ∀ a u c v k : ℕ, 150 < a → a ≤ 300 → 0 < a → 0 < v → v < u → a+u ≤ c → 2 ≤ c+v-(a+u) →
    IsLeast {n : ℕ | 4 ≤ n ∧ (∑ z ∈ range u, (a+z)^n) ≤ (∑ z ∈ range v, (c+z)^n)} k →
    (k+1)*v < c → (a+u-1)^k * (v+1) > v*(a+u)^k →
    k < 18 → (∑ z ∈ range (c-a), (a+z)^k) ≤ 10^27 → (∑ z ∈ range u, (a+z)^k) < (∑ z ∈ range v, (c+z)^k)

theorem main : H1 → H2 → OMA.R_oeis_a344338_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 a u c v k hhi
  by_cases h : a ≤ 150
  · exact h1 a u c v k h
  · exact h2 a u c v k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a344338_R1_H2_R1_H1_R1_H1_R1
