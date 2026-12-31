import OMAReductions.R_Erdos873_erdos_873_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at d = 1216.
-/

namespace OMA.R_Erdos873_erdos_873_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 608 < d → d ≤ 1216 → ∃ C : ℕ, ∀ (L u R : ℕ), 0 < u → u ≤ L → L ≤ R ^ d → 2 ≤ R →
    (L.divisors.filter (fun e => u ≤ e ∧ e ≤ u + u / R)).card ≤ C

/-! ## Prime-wise estimate: `gcd (lcm a b) c` divides `gcd a c * gcd b c` -/

def H2 : Prop :=
  ∀ d : ℕ, 1216 < d → ∃ C : ℕ, ∀ (L u R : ℕ), 0 < u → u ≤ L → L ≤ R ^ d → 2 ≤ R →
    (L.divisors.filter (fun e => u ≤ e ∧ e ≤ u + u / R)).card ≤ C

/-! ## Prime-wise estimate: `gcd (lcm a b) c` divides `gcd a c * gcd b c` -/

theorem main : H1 → H2 → OMA.R_Erdos873_erdos_873_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 1216
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_Erdos873_erdos_873_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
