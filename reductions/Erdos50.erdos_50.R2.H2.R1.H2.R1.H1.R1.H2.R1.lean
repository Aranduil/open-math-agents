import OMAReductions.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H1_R1

-- Reduction Erdos50.erdos_50.R2.H2.R1.H2.R1.H1.R1.H2.R1 of step Erdos50.erdos_50.R2.H2.R1.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H1_R1_H2_R1

open Filter Finset Topology
open scoped Classical
open OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (q : ℚ), Nonempty (ℚ) → let x : ℝ := q
    x ∈ Set.Ioo (1/2:ℝ) 1 → (¬∃ d : ℕ, 0<d ∧ x=(d.totient:ℝ)/d) →
    ∀ M : ℕ, 0<M → 2∣M → (Squarefree q.den ∧ q.den.Coprime M) → (∀ p : ℕ, p.Prime → ((p:ℝ)-1)/p<x → p∣M) →
      (∃ C > (0:ℝ), ∃ δ > 0, ∀ h : ℝ, 0<h → h<δ → ∀ D : Finset ℕ,
        (∀ d∈D, 0<d) → (∀ d∈D, Nat.Coprime d M) →
        (∀ d∈D, ∏ p∈d.primeFactors,p=d) →
        (∀ d∈D, ∀ p∈d.primeFactors,h*(p:ℝ)<1) →
        (∀ d∈D, |(d.totient:ℝ)/d-x|≤h) →
        (∑ d∈D,(d:ℝ)⁻¹)≤C*h*(1+Real.log h⁻¹)) →
      let T (n : ℕ) := 2*q.den*n.factorial
      let Q (t : ℕ) := (Finset.range (t+1)).filter Nat.Prime
      let r (D : Finset ℕ) : ℝ := ∏ z ∈ D, (1 - 1/(z:ℝ))
      let e (E : Finset ℕ) := ∏ z ∈ E,z
      let A (E : Finset ℕ) := q.den*(e E).totient
      let J (E : Finset ℕ) := A E - q.num.toNat*e E
      let good (t p : ℕ) (E : Finset ℕ) :=
        ¬p∣M ∧ (∀ z∈E, ¬z∣M) ∧ q.num.toNat*e E < A E ∧
        p*J E < A E ∧ t*(A E-p*J E) ≤ q.den*p*e E
      let w (p : ℕ) (E : Finset ℕ) := ((p * e E : ℕ):ℝ)⁻¹
      ∀ v : ℝ, 0<v →
        Tendsto (fun t : ℕ => ((t:ℝ)*r (Q t)) *
          ∑ D ∈ (Q t).powerset.filter (fun D => (∀ p∈D, ¬p∣M) ∧
            x-1/(t:ℝ) ≤ r D ∧ r D<x ∧ 0<D.card), ((e D:ℕ):ℝ)⁻¹) atTop (𝓝 v) →
        ∃ d : ℝ, d<v ∧ Tendsto (fun n : ℕ =>
          ((T n:ℝ)*r (Q (T n))) * (∑ p ∈ (Q (T n)).filter (fun p => n<p ∧ p≤T n/2 ∧ ¬4*p^2≤T n),
            ∑ E ∈ ((Q (T n)).filter (· < p)).powerset.filter (good (T n) p), w p E)) atTop (𝓝 d)

/-- Second half. -/
def H2 : Prop :=
  ∀ (q : ℚ), ¬ Nonempty (ℚ) → let x : ℝ := q
    x ∈ Set.Ioo (1/2:ℝ) 1 → (¬∃ d : ℕ, 0<d ∧ x=(d.totient:ℝ)/d) →
    ∀ M : ℕ, 0<M → 2∣M → (Squarefree q.den ∧ q.den.Coprime M) → (∀ p : ℕ, p.Prime → ((p:ℝ)-1)/p<x → p∣M) →
      (∃ C > (0:ℝ), ∃ δ > 0, ∀ h : ℝ, 0<h → h<δ → ∀ D : Finset ℕ,
        (∀ d∈D, 0<d) → (∀ d∈D, Nat.Coprime d M) →
        (∀ d∈D, ∏ p∈d.primeFactors,p=d) →
        (∀ d∈D, ∀ p∈d.primeFactors,h*(p:ℝ)<1) →
        (∀ d∈D, |(d.totient:ℝ)/d-x|≤h) →
        (∑ d∈D,(d:ℝ)⁻¹)≤C*h*(1+Real.log h⁻¹)) →
      let T (n : ℕ) := 2*q.den*n.factorial
      let Q (t : ℕ) := (Finset.range (t+1)).filter Nat.Prime
      let r (D : Finset ℕ) : ℝ := ∏ z ∈ D, (1 - 1/(z:ℝ))
      let e (E : Finset ℕ) := ∏ z ∈ E,z
      let A (E : Finset ℕ) := q.den*(e E).totient
      let J (E : Finset ℕ) := A E - q.num.toNat*e E
      let good (t p : ℕ) (E : Finset ℕ) :=
        ¬p∣M ∧ (∀ z∈E, ¬z∣M) ∧ q.num.toNat*e E < A E ∧
        p*J E < A E ∧ t*(A E-p*J E) ≤ q.den*p*e E
      let w (p : ℕ) (E : Finset ℕ) := ((p * e E : ℕ):ℝ)⁻¹
      ∀ v : ℝ, 0<v →
        Tendsto (fun t : ℕ => ((t:ℝ)*r (Q t)) *
          ∑ D ∈ (Q t).powerset.filter (fun D => (∀ p∈D, ¬p∣M) ∧
            x-1/(t:ℝ) ≤ r D ∧ r D<x ∧ 0<D.card), ((e D:ℕ):ℝ)⁻¹) atTop (𝓝 v) →
        ∃ d : ℝ, d<v ∧ Tendsto (fun n : ℕ =>
          ((T n:ℝ)*r (Q (T n))) * (∑ p ∈ (Q (T n)).filter (fun p => n<p ∧ p≤T n/2 ∧ ¬4*p^2≤T n),
            ∑ E ∈ ((Q (T n)).filter (· < p)).powerset.filter (good (T n) p), w p E)) atTop (𝓝 d)

theorem main : H1 → H2 →
    OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro q
  by_cases hc : Nonempty (ℚ)
  · exact @h1 q hc
  · exact @h2 q hc

end OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H1_R1_H2_R1
