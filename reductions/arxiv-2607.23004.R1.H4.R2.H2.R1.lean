import OMAReductions.R_arxiv_2607_23004_R1_H4_R2

/-!
Split tail 14 ≤ n at n = 314.
-/

namespace OMA.R_arxiv_2607_23004_R1_H4_R2_H2_R1

open Finset OMA.S_arxiv_2607_23004
open Finset OMA.S_arxiv_2607_23004
open Finset OMA.S_arxiv_2607_23004
open Finset OMA.S_arxiv_2607_23004

def H1 : Prop :=
  ∀ n : ℕ, 14 ≤ n → n ≤ 314 → ∀ A : Finset (Finset ℕ), IsArithInterFamily n A →
    (¬ ∃ x : ℕ, ∀ S ∈ A, x ∈ S) →
    (n-1)/4+2 ≤ (A.filter (fun S => 4 ≤ S.card)).card →
    A.card ≤ n.choose 2+1+(n-1)/4

def H2 : Prop :=
  ∀ n : ℕ, 314 < n → ∀ A : Finset (Finset ℕ), IsArithInterFamily n A →
    (¬ ∃ x : ℕ, ∀ S ∈ A, x ∈ S) →
    (n-1)/4+2 ≤ (A.filter (fun S => 4 ≤ S.card)).card →
    A.card ≤ n.choose 2+1+(n-1)/4

theorem main : H1 → H2 → OMA.R_arxiv_2607_23004_R1_H4_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 314
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_arxiv_2607_23004_R1_H4_R2_H2_R1
