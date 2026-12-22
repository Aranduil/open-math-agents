import OMAReductions.R_OeisA69004_conjecture2_variants_without_upper_bound_R1

open Finset
open scoped Classical

namespace OMA.R_OeisA69004_conjecture2_variants_without_upper_bound_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 30 → n.primeCounting ≤
    5 * ((Ico 1 n).filter (fun s => n % 2 ≠ s % 2 ∧ n.Coprime s ∧
      ∀ p ∈ range ((n ^ 2 + s ^ 2).sqrt + 1), p.Prime → p % 4 = 1 → ¬ p ∣ n ^ 2 + s ^ 2)).card

def H2 : Prop :=
  ∀ n : ℕ, 30 < n → n.primeCounting ≤
    5 * ((Ico 1 n).filter (fun s => n % 2 ≠ s % 2 ∧ n.Coprime s ∧
      ∀ p ∈ range ((n ^ 2 + s ^ 2).sqrt + 1), p.Prime → p % 4 = 1 → ¬ p ∣ n ^ 2 + s ^ 2)).card

theorem main :
    H1 → H2 →
      OMA.R_OeisA69004_conjecture2_variants_without_upper_bound_R1.H1 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 30
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_OeisA69004_conjecture2_variants_without_upper_bound_R1_H1_R1
