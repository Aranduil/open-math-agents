import OMAReductions.R_Erdos873_erdos_873_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at d = 456.
-/

namespace OMA.R_Erdos873_erdos_873_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ d : ℕ, 304 < d → d ≤ 456 → ∃ C : ℕ, ∀ (L u R : ℕ), 0 < u → u ≤ L → L ≤ R ^ d → 2 ≤ R →
    (L.divisors.filter (fun e => u ≤ e ∧ e ≤ u + u / R)).card ≤ C

/-! ## Prime-wise estimate: `gcd (lcm a b) c` divides `gcd a c * gcd b c` -/

def H2 : Prop :=
  ∀ d : ℕ, 456 < d → d ≤ 608 → ∃ C : ℕ, ∀ (L u R : ℕ), 0 < u → u ≤ L → L ≤ R ^ d → 2 ≤ R →
    (L.divisors.filter (fun e => u ≤ e ∧ e ≤ u + u / R)).card ≤ C

/-! ## Prime-wise estimate: `gcd (lcm a b) c` divides `gcd a c * gcd b c` -/

theorem main : H1 → H2 → OMA.R_Erdos873_erdos_873_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 456
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos873_erdos_873_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
