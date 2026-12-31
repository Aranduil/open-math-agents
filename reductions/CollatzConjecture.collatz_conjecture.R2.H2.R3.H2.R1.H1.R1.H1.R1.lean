import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H1_R1

-- Reduction CollatzConjecture.collatz_conjecture.R2.H2.R3.H2.R1.H1.R1.H1.R1 of step CollatzConjecture.collatz_conjecture.R2.H2.R3.H2.R1.H1.R1.H1
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H1_R1_H1_R1

open CollatzConjecture
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
open OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1000 ≤ n →
    (n%32=7 ∨ n%32=15 ∨ n%32=27 ∨ n%32=31) → n%3=0 →
    n%3072 ∈ [27, 603, 795, 1179, 1275, 1563, 2043, 2139, 2331, 2715, 2811, 2907] →
    (∀ i : ℕ, 1000 ≤ collatzStep^[i] n) →
    Function.Injective (fun i : ℕ => collatzStep^[i] n) →
    (∀ a : ℕ, ∃ t : ℕ, ∀ k ≥ t, a ≤ collatzStep^[k] n) →
    (∀ u : ℕ, 0 < u → ∀ i j : ℕ, collatzStep^[i] u=collatzStep^[j] n → n ≤ u) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=1)).card
      3001^o < 2^e*1000^o

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1000 ≤ n →
    (n%32=7 ∨ n%32=15 ∨ n%32=27 ∨ n%32=31) → n%3=0 →
    n%3072 ∈ [27, 603, 795, 1179, 1275, 1563, 2043, 2139, 2331, 2715, 2811, 2907] →
    (∀ i : ℕ, 1000 ≤ collatzStep^[i] n) →
    Function.Injective (fun i : ℕ => collatzStep^[i] n) →
    (∀ a : ℕ, ∃ t : ℕ, ∀ k ≥ t, a ≤ collatzStep^[k] n) →
    (∀ u : ℕ, 0 < u → ∀ i j : ℕ, collatzStep^[i] u=collatzStep^[j] n → n ≤ u) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=1)).card
      3001^o < 2^e*1000^o

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H1_R1_H1_R1
