import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R2_H2_R1

/-!
Bisect H1 at d = 150.
-/

namespace OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R2_H2_R1_H1_R1

open Finset
open OMA.S_wp_erdos_mollin_walsh_conjecture (Powerful)

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 150 → Squarefree d → d % 8 = 7 →
    ∀ a : Pell.Solution₁ (d : ℤ), Pell.IsFundamental a → ¬ Powerful a.x.toNat →
      ∀ j : ℕ, 0 < j →
        (∏ p ∈ a.x.toNat.primeFactors.filter (fun p => ¬p ^ 2 ∣ a.x.toNat), p) *
          (d / d.gcd a.y.natAbs) ∣ 2*j+1 →
        (4 : ℤ) ∣ (a ^ (2*j+1)).x → ¬ Powerful (a ^ (2*j+1)).x.toNat

def H2 : Prop :=
  ∀ d : ℕ, 150 < d → d ≤ 300 → Squarefree d → d % 8 = 7 →
    ∀ a : Pell.Solution₁ (d : ℤ), Pell.IsFundamental a → ¬ Powerful a.x.toNat →
      ∀ j : ℕ, 0 < j →
        (∏ p ∈ a.x.toNat.primeFactors.filter (fun p => ¬p ^ 2 ∣ a.x.toNat), p) *
          (d / d.gcd a.y.natAbs) ∣ 2*j+1 →
        (4 : ℤ) ∣ (a ^ (2*j+1)).x → ¬ Powerful (a ^ (2*j+1)).x.toNat

theorem main : H1 → H2 → OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 d hhi
  by_cases h : d ≤ 150
  · exact h1 d h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R2_H2_R1_H1_R1
