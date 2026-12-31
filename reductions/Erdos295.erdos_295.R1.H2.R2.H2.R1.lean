import OMAReductions.R_Erdos295_erdos_295_R1_H2_R2

-- Reduction Erdos295.erdos_295.R1.H2.R2.H2.R1 of step Erdos295.erdos_295.R1.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos295_erdos_295_R1_H2_R2_H2_R1

open Filter
open OMA.R_Erdos295_erdos_295_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (A : ℕ), A % 2 = 0 → ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (a : Fin m → ℕ),
    StrictMono a → (∀ i, N ≤ a i) →
    (N : ℚ) * ((∑ i : Fin (m+2), 1 / ((N+i.val : ℕ) : ℚ)) - 1) ≤ A →
    let B := N+m-1
    let t := (Finset.univ.filter fun i => B < a i).card
    N*t^2 ≤ A*(B*(B+t)) →
    let r : ℚ := 1 - ∑ i, 1 / (a i : ℚ)
    0 < r → ∀ x y k : ℕ, 0 < x → x < y → Nat.Coprime x y →
      x*y ∣ r.den → 0 < k → y*N ≤ r.den*k → (∀ i, y*a i < r.den*k) →
      x+y ≠ r.num.natAbs*k

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : ℕ), A % 2 ≠ 0 → ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (a : Fin m → ℕ),
    StrictMono a → (∀ i, N ≤ a i) →
    (N : ℚ) * ((∑ i : Fin (m+2), 1 / ((N+i.val : ℕ) : ℚ)) - 1) ≤ A →
    let B := N+m-1
    let t := (Finset.univ.filter fun i => B < a i).card
    N*t^2 ≤ A*(B*(B+t)) →
    let r : ℚ := 1 - ∑ i, 1 / (a i : ℚ)
    0 < r → ∀ x y k : ℕ, 0 < x → x < y → Nat.Coprime x y →
      x*y ∣ r.den → 0 < k → y*N ≤ r.den*k → (∀ i, y*a i < r.den*k) →
      x+y ≠ r.num.natAbs*k

theorem main : H1 → H2 →
    OMA.R_Erdos295_erdos_295_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A
  by_cases hc : A % 2 = 0
  · exact @h1 A hc
  · exact @h2 A hc

end OMA.R_Erdos295_erdos_295_R1_H2_R2_H2_R1
