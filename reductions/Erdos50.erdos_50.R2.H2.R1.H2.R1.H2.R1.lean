import OMAReductions.R_Erdos50_erdos_50_R2_H2_R1_H2_R1

-- Reduction Erdos50.erdos_50.R2.H2.R1.H2.R1.H2.R1 of step Erdos50.erdos_50.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H2_R1

open Set Filter Topology
open scoped Classical
open OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (q : ℚ), Nonempty (ℚ) → let x : ℝ := q
    x ∈ Set.Ioo (1/2:ℝ) 1 → (¬∃ d : ℕ, 0<d ∧ x=(d.totient:ℝ)/d) →
    ∀ M : ℕ, 0<M → 2∣M → (¬(Squarefree q.den ∧ q.den.Coprime M)) → (∀ p : ℕ, p.Prime → ((p:ℝ)-1)/p<x → p∣M) →
      (∃ C > (0:ℝ), ∃ δ > 0, ∀ h : ℝ, 0<h → h<δ → ∀ D : Finset ℕ,
        (∀ d∈D, 0<d) → (∀ d∈D, Nat.Coprime d M) →
        (∀ d∈D, ∏ p∈d.primeFactors,p=d) →
        (∀ d∈D, ∀ p∈d.primeFactors,h*(p:ℝ)<1) →
        (∀ d∈D, |(d.totient:ℝ)/d-x|≤h) →
        (∑ d∈D,(d:ℝ)⁻¹)≤C*h*(1+Real.log h⁻¹)) →
      ∀ v : ℝ, 0<v → ∃ a b : ℝ, a<b ∧ ∃ k : ℕ,
        ¬Tendsto (fun t : ℕ =>
          let Q := (Finset.range (t+1)).filter Nat.Prime
          let r (D : Finset ℕ) : ℝ := ∏ p∈D,(1-1/(p:ℝ))
          ((t:ℝ)*r Q) * ∑ D∈Q.powerset.filter (fun D =>
            (∀ p∈D, ¬p∣M) ∧ x+a/t ≤ r D ∧ r D < x+b/t ∧ k<D.card ∧ ¬q.den ∣ ∏ p∈D,p),
            ((∏ p∈D,p : ℕ):ℝ)⁻¹) atTop (𝓝 (v*(b-a)))

/-- Second half. -/
def H2 : Prop :=
  ∀ (q : ℚ), ¬ Nonempty (ℚ) → let x : ℝ := q
    x ∈ Set.Ioo (1/2:ℝ) 1 → (¬∃ d : ℕ, 0<d ∧ x=(d.totient:ℝ)/d) →
    ∀ M : ℕ, 0<M → 2∣M → (¬(Squarefree q.den ∧ q.den.Coprime M)) → (∀ p : ℕ, p.Prime → ((p:ℝ)-1)/p<x → p∣M) →
      (∃ C > (0:ℝ), ∃ δ > 0, ∀ h : ℝ, 0<h → h<δ → ∀ D : Finset ℕ,
        (∀ d∈D, 0<d) → (∀ d∈D, Nat.Coprime d M) →
        (∀ d∈D, ∏ p∈d.primeFactors,p=d) →
        (∀ d∈D, ∀ p∈d.primeFactors,h*(p:ℝ)<1) →
        (∀ d∈D, |(d.totient:ℝ)/d-x|≤h) →
        (∑ d∈D,(d:ℝ)⁻¹)≤C*h*(1+Real.log h⁻¹)) →
      ∀ v : ℝ, 0<v → ∃ a b : ℝ, a<b ∧ ∃ k : ℕ,
        ¬Tendsto (fun t : ℕ =>
          let Q := (Finset.range (t+1)).filter Nat.Prime
          let r (D : Finset ℕ) : ℝ := ∏ p∈D,(1-1/(p:ℝ))
          ((t:ℝ)*r Q) * ∑ D∈Q.powerset.filter (fun D =>
            (∀ p∈D, ¬p∣M) ∧ x+a/t ≤ r D ∧ r D < x+b/t ∧ k<D.card ∧ ¬q.den ∣ ∏ p∈D,p),
            ((∏ p∈D,p : ℕ):ℝ)⁻¹) atTop (𝓝 (v*(b-a)))

theorem main : H1 → H2 →
    OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro q
  by_cases hc : Nonempty (ℚ)
  · exact @h1 q hc
  · exact @h2 q hc

end OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H2_R1
