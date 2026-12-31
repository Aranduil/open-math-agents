import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H1_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R2.H2.R3.H1.R1.H2.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R2.H2.R3.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H1_R1_H2_R1_H2_R1

open CollatzConjecture
open CollatzRatioWindow
open OMA.R_CollatzConjecture_collatz_conjecture_R2
open Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → n % 2 ≠ 0 → 1000≤n →
    (n%32=7 ∨ n%32=15 ∨ n%32=27 ∨ n%32=31) → n%3≠2 →
    (∀ i, 1000≤collatzStep^[i] n) →
    (∀ i j : ℕ, i≤18004*(n.log2+1)+6000 → j≤18004*(n.log2+1)+6000 →
       collatzStep^[i] n=collatzStep^[j] n → i=j) →
    (∀ m<18004*(n.log2+1)+6000,
      let e := ((range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((range m).filter (fun i => collatzStep^[i] n%2=1)).card
      2^e*1000^o≤3001^o) →
    Function.Injective (fun i : ℕ => collatzStep^[i] n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → 1000≤n →
    (n%32=7 ∨ n%32=15 ∨ n%32=27 ∨ n%32=31) → n%3≠2 →
    (∀ i, 1000≤collatzStep^[i] n) →
    (∀ i j : ℕ, i≤18004*(n.log2+1)+6000 → j≤18004*(n.log2+1)+6000 →
       collatzStep^[i] n=collatzStep^[j] n → i=j) →
    (∀ m<18004*(n.log2+1)+6000,
      let e := ((range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((range m).filter (fun i => collatzStep^[i] n%2=1)).card
      2^e*1000^o≤3001^o) →
    Function.Injective (fun i : ℕ => collatzStep^[i] n)

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H1_R1_H2_R1_H2_R1
