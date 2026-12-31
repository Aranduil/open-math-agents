import OMAReductions.R_Erdos41_erdos_41_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Reduction Erdos41.erdos_41.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1 of step Erdos41.erdos_41.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos41_erdos_41_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (q C b u₀ : ℕ), q % 2 = 0 → 300 < q → q ≤ 600 → 4 ≤ q → 0 < C → ∃ h : ℕ, ∀ S : Finset ℕ,
    (∀ x ∈ S, x ≤ (q^(b+h+1))^3) →
    Erdos41.NtupleCondition (S : Set ℕ) 3 →
    (∀ j : ℕ, b ≤ j → j ≤ b+h → q^j ≤
      (S.filter (fun x => 8*(q^j)^3 < x ∧ x ≤ (q^(j+1))^3)).card) →
    (∀ u : ℕ, u₀ ≤ u → u ≤ q^(b+h+1) →
      ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1+u^3)).card ≤ C*u^2) →
    ∃ K m L : ℕ, q ≤ K ∧ L < K*m ∧ ∃ a : ℤ, ∃ x y z : Fin K → Fin m → ℕ,
      (∀ i j, x i j ∈ S ∧ y i j ∈ S ∧ z i j ∈ S ∧ x i j < y i j ∧ y i j < z i j) ∧
      (∀ i, Function.Injective (fun j => (x i j, y i j, z i j))) ∧
      (∀ i i', i < i' → ∀ j j', z i j < z i' j') ∧
      (∀ i j, (x i j : ℤ) + y i j - z i j ∈ Finset.Ico a (a + L))

/-- Second half. -/
def H2 : Prop :=
  ∀ (q C b u₀ : ℕ), q % 2 ≠ 0 → 300 < q → q ≤ 600 → 4 ≤ q → 0 < C → ∃ h : ℕ, ∀ S : Finset ℕ,
    (∀ x ∈ S, x ≤ (q^(b+h+1))^3) →
    Erdos41.NtupleCondition (S : Set ℕ) 3 →
    (∀ j : ℕ, b ≤ j → j ≤ b+h → q^j ≤
      (S.filter (fun x => 8*(q^j)^3 < x ∧ x ≤ (q^(j+1))^3)).card) →
    (∀ u : ℕ, u₀ ≤ u → u ≤ q^(b+h+1) →
      ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1+u^3)).card ≤ C*u^2) →
    ∃ K m L : ℕ, q ≤ K ∧ L < K*m ∧ ∃ a : ℤ, ∃ x y z : Fin K → Fin m → ℕ,
      (∀ i j, x i j ∈ S ∧ y i j ∈ S ∧ z i j ∈ S ∧ x i j < y i j ∧ y i j < z i j) ∧
      (∀ i, Function.Injective (fun j => (x i j, y i j, z i j))) ∧
      (∀ i i', i < i' → ∀ j j', z i j < z i' j') ∧
      (∀ i j, (x i j : ℤ) + y i j - z i j ∈ Finset.Ico a (a + L))

theorem main : H1 → H2 →
    OMA.R_Erdos41_erdos_41_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro q C b u₀
  by_cases hc : q % 2 = 0
  · exact @h1 q C b u₀ hc
  · exact @h2 q C b u₀ hc

end OMA.R_Erdos41_erdos_41_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
