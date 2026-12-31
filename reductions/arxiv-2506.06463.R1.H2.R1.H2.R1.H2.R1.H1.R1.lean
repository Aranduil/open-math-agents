import OMAReductions.R_arxiv_2506_06463_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at n = 456.
-/

namespace OMA.R_arxiv_2506_06463_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_arxiv_2506_06463 OMA.R_arxiv_2506_06463_R1 Polynomial
open Classical in
open Classical in

def H1 : Prop :=
  ∀ n : ℕ, 304 < n → n ≤ 456 → ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(A i j : ℝ)| ≤ T) ∧
          ∃ f g : ℤ[X], f.Monic ∧ g.Monic ∧
            2 ≤ f.natDegree ∧ 2 * f.natDegree ≤ n ∧ A.charpoly = f * g} : ℝ) ≤
          C * scale n T

def H2 : Prop :=
  ∀ n : ℕ, 456 < n → n ≤ 608 → ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(A i j : ℝ)| ≤ T) ∧
          ∃ f g : ℤ[X], f.Monic ∧ g.Monic ∧
            2 ≤ f.natDegree ∧ 2 * f.natDegree ≤ n ∧ A.charpoly = f * g} : ℝ) ≤
          C * scale n T

theorem main : H1 → H2 → OMA.R_arxiv_2506_06463_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 456
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2506_06463_R1_H2_R1_H2_R1_H2_R1_H1_R1
