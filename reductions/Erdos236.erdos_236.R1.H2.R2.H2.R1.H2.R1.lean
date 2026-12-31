import OMAReductions.R_Erdos236_erdos_236_R1_H2_R2_H2_R1

-- Reduction Erdos236.erdos_236.R1.H2.R2.H2.R1.H2.R1 of step Erdos236.erdos_236.R1.H2.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos236_erdos_236_R1_H2_R2_H2_R1_H2_R1

open Finset
open scoped Classical
open OMA.R_Erdos236_erdos_236_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (K : ℕ), K % 2 = 0 → K % 2 ≠ 0 → 1 ≤ K → ∃ M : ℕ, ∀ m ≥ M,
    let j := Nat.log 2 m / 2
    let S := (Ico (2^m) (2^(m+1))).filter fun n =>
      m < 2*K * ((range m).filter fun k => m.factorial.Coprime (n - 2^k)).card
    j * S.card ≤ 8*K*2^m →
    ∀ n ∈ S, Odd n →
      let h := ⌊Real.log (m:ℝ)⌋₊
      let f := fun k : ℕ => min (2*h)
        (((n - 2^k).primeFactors.filter fun p => m < p ∧ p^2 ≤ n).card)
      8*K * (∑ k ∈ range m, f k * (f k - 1)) ≤ (8*K+1)*h^2*m

/-- Second half. -/
def H2 : Prop :=
  ∀ (K : ℕ), K % 2 ≠ 0 → K % 2 ≠ 0 → 1 ≤ K → ∃ M : ℕ, ∀ m ≥ M,
    let j := Nat.log 2 m / 2
    let S := (Ico (2^m) (2^(m+1))).filter fun n =>
      m < 2*K * ((range m).filter fun k => m.factorial.Coprime (n - 2^k)).card
    j * S.card ≤ 8*K*2^m →
    ∀ n ∈ S, Odd n →
      let h := ⌊Real.log (m:ℝ)⌋₊
      let f := fun k : ℕ => min (2*h)
        (((n - 2^k).primeFactors.filter fun p => m < p ∧ p^2 ≤ n).card)
      8*K * (∑ k ∈ range m, f k * (f k - 1)) ≤ (8*K+1)*h^2*m

theorem main : H1 → H2 →
    OMA.R_Erdos236_erdos_236_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K
  by_cases hc : K % 2 = 0
  · exact @h1 K hc
  · exact @h2 K hc

end OMA.R_Erdos236_erdos_236_R1_H2_R2_H2_R1_H2_R1
