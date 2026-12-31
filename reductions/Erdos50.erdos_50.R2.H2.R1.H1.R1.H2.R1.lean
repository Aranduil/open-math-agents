import OMAReductions.R_Erdos50_erdos_50_R2_H2_R1_H1_R1

-- Reduction Erdos50.erdos_50.R2.H2.R1.H1.R1.H2.R1 of step Erdos50.erdos_50.R2.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos50_erdos_50_R2_H2_R1_H1_R1_H2_R1

open Finset Set Filter Topology
open scoped Classical
open OMA.R_Erdos50_erdos_50_R2_H2_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (q : ℚ), Nonempty (ℚ) → let x : ℝ := q
    x ∈ Set.Ioo (0:ℝ) (1/2) → (¬∃ d : ℕ, 0<d ∧ x=(d.totient:ℝ)/d) →
    (∃ C > (0:ℝ), ∃ δ > 0, ∀ h : ℝ, 0<h → h<δ → ∀ D : Finset ℕ,
      (∀ d∈D, 0<d) → (∀ d∈D, ∏ p∈d.primeFactors,p=d) →
      (∀ d∈D, ∀ p∈d.primeFactors, h*(p:ℝ)<1) →
      (∀ d∈D, |(d.totient:ℝ)/d-x|≤h) →
      (∑ d∈D,(d:ℝ)⁻¹)≤C*h*(1+Real.log h⁻¹)) →
    let Q (n : ℕ) := (range (n+1)).filter Nat.Prime
    let r (D : Finset ℕ) := ∏ p ∈ D, (1-1/(p:ℝ))
    let w (D : Finset ℕ) := ((∏ p ∈ D,p : ℕ):ℝ)⁻¹
    let B (n : ℕ) := ∑ t ∈ range (n+1), ((t:ℝ)*r (Q t))⁻¹
    let z (E : Finset ℕ) := r E/(r E-x)
    let good (n p : ℕ) (E : Finset ℕ) := x < r E ∧ (p:ℝ) < z E ∧
      (p:ℝ)+p*((p:ℝ)-1)/(z E-p) ≤ n
    let W (p : ℕ) (E : Finset ℕ) := ((p:ℝ)-1)/(z E-p)*w E
    let c (E : Finset ℕ) := ⌈z E⌉₊ - 1
    ∀ a : ℝ, 0<a → ¬Tendsto (fun n : ℕ =>
      (∑ E ∈ (Q n).powerset.filter (fun E =>
        c E ∈ Q n ∧ E ⊆ (Q n).filter (· < c E) ∧ good n (c E) E ∧ z E < (c E:ℝ)+1),
        W (c E) E) / B n) atTop (𝓝 a)

set_option maxHeartbeats 2000000 in

/-- Second half. -/
def H2 : Prop :=
  ∀ (q : ℚ), ¬ Nonempty (ℚ) → let x : ℝ := q
    x ∈ Set.Ioo (0:ℝ) (1/2) → (¬∃ d : ℕ, 0<d ∧ x=(d.totient:ℝ)/d) →
    (∃ C > (0:ℝ), ∃ δ > 0, ∀ h : ℝ, 0<h → h<δ → ∀ D : Finset ℕ,
      (∀ d∈D, 0<d) → (∀ d∈D, ∏ p∈d.primeFactors,p=d) →
      (∀ d∈D, ∀ p∈d.primeFactors, h*(p:ℝ)<1) →
      (∀ d∈D, |(d.totient:ℝ)/d-x|≤h) →
      (∑ d∈D,(d:ℝ)⁻¹)≤C*h*(1+Real.log h⁻¹)) →
    let Q (n : ℕ) := (range (n+1)).filter Nat.Prime
    let r (D : Finset ℕ) := ∏ p ∈ D, (1-1/(p:ℝ))
    let w (D : Finset ℕ) := ((∏ p ∈ D,p : ℕ):ℝ)⁻¹
    let B (n : ℕ) := ∑ t ∈ range (n+1), ((t:ℝ)*r (Q t))⁻¹
    let z (E : Finset ℕ) := r E/(r E-x)
    let good (n p : ℕ) (E : Finset ℕ) := x < r E ∧ (p:ℝ) < z E ∧
      (p:ℝ)+p*((p:ℝ)-1)/(z E-p) ≤ n
    let W (p : ℕ) (E : Finset ℕ) := ((p:ℝ)-1)/(z E-p)*w E
    let c (E : Finset ℕ) := ⌈z E⌉₊ - 1
    ∀ a : ℝ, 0<a → ¬Tendsto (fun n : ℕ =>
      (∑ E ∈ (Q n).powerset.filter (fun E =>
        c E ∈ Q n ∧ E ⊆ (Q n).filter (· < c E) ∧ good n (c E) E ∧ z E < (c E:ℝ)+1),
        W (c E) E) / B n) atTop (𝓝 a)

set_option maxHeartbeats 2000000 in

theorem main : H1 → H2 →
    OMA.R_Erdos50_erdos_50_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro q
  by_cases hc : Nonempty (ℚ)
  · exact @h1 q hc
  · exact @h2 q hc

end OMA.R_Erdos50_erdos_50_R2_H2_R1_H1_R1_H2_R1
