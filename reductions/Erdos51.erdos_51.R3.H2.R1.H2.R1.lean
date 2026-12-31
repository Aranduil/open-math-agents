import OMAReductions.R_Erdos51_erdos_51_R3_H2_R1

-- Reduction Erdos51.erdos_51.R3.H2.R1.H2.R1 of step Erdos51.erdos_51.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos51_erdos_51_R3_H2_R1_H2_R1

open Filter Finset
open scoped Nat Classical
open OMA.R_Erdos51_erdos_51_R3

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 → ∃ (S : Finset ℕ) (a : Stream' ℕ) (w : ℕ → ℕ → ℕ) (H : ℕ),
    2 ∈ S ∧ (∀ p ∈ S, Nat.Prime p) ∧ 0 ∉ Hindman.FS a ∧ (∀ x, w x 2 ≤ H) ∧
    (∀ N : ℕ, ∀ᶠ x in atTop,
      let U := S.filter (fun p => N < w x p)
      k * (∏ p ∈ U, (p - 1)) ≤ ∏ p ∈ U, p) ∧
    ¬ ∃ (R : Finset ℕ) (d t : ℕ) (A : Set ℕ) (L C : ℕ → Finset ℕ) (r : ℕ),
      R ⊆ S ∧ (∏ p ∈ R, p) < k * ∏ p ∈ R, (p - 1) ∧
      d ∣ (∏ p ∈ S \ R, (p - 1)) ∧ 2 ^ t ∣ d * 2 ^ H ∧ r < t ∧ A ⊆ Hindman.FS a ∧
      (∀ x ∈ A, C 0 ⊆ C x ∧ C x ⊆ L x ∧ (C x).card = r ∧
        (L x).card = t ∧ (∀ q ∈ L x, Nat.Prime q ∧ q ∉ S) ∧
        ∃ u z : ℕ, u ∣ (∏ p ∈ R, p ^ w x p) ∧
        (∏ q ∈ L x, (q - 1)) = d * u * ∏ p ∈ S \ R, p ^ w x p ∧
        z * (d * u) = (∏ p ∈ S \ R, (p - 1)) * ∏ p ∈ R, p ^ w x p ∧
        z.primeFactors ⊆ R ∪ L x ∧
        (∏ p ∈ R, p) * ∏ q ∈ L x, q <
          k * (∏ p ∈ R, (p - 1)) * ∏ q ∈ L x, (q - 1)) ∧
      ∀ (F D : Finset ℕ), (↑F : Set ℕ) ⊆ A → ∀ N : ℕ,
        ∀ B : Finset (ℕ → ℕ), (∀ f ∈ B, Tendsto f atTop atTop ∧
          ∀ m x : ℕ, 0 < m → ∃ d > 0, ∀ z, d ∣ z → m ∣ f (x + z) - f x) →
        ∃ v > N, N.factorial ∣ v ∧ v ∈ A ∧ L v ∩ D ⊆ C 0 ∧
          (∀ u ∈ F, u + v ∈ A ∧ C (u + v) = C u ∧ L (u + v) ∩ D ⊆ C u) ∧
          ∀ x ∈ insert 0 F, ∀ q ∈ L (x + v) \ C x, ∀ E ⊆ S,
            ∀ e : ℕ → ℕ → ℕ, (∀ p ∈ E, e p ∈ B) →
            ∀ a ≤ N, ∀ b ∈ Icc 1 N, b * (q - 1) ≠ a * ∏ p ∈ E, p ^ e p (x + v)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → k % 2 ≠ 0 → ∃ (S : Finset ℕ) (a : Stream' ℕ) (w : ℕ → ℕ → ℕ) (H : ℕ),
    2 ∈ S ∧ (∀ p ∈ S, Nat.Prime p) ∧ 0 ∉ Hindman.FS a ∧ (∀ x, w x 2 ≤ H) ∧
    (∀ N : ℕ, ∀ᶠ x in atTop,
      let U := S.filter (fun p => N < w x p)
      k * (∏ p ∈ U, (p - 1)) ≤ ∏ p ∈ U, p) ∧
    ¬ ∃ (R : Finset ℕ) (d t : ℕ) (A : Set ℕ) (L C : ℕ → Finset ℕ) (r : ℕ),
      R ⊆ S ∧ (∏ p ∈ R, p) < k * ∏ p ∈ R, (p - 1) ∧
      d ∣ (∏ p ∈ S \ R, (p - 1)) ∧ 2 ^ t ∣ d * 2 ^ H ∧ r < t ∧ A ⊆ Hindman.FS a ∧
      (∀ x ∈ A, C 0 ⊆ C x ∧ C x ⊆ L x ∧ (C x).card = r ∧
        (L x).card = t ∧ (∀ q ∈ L x, Nat.Prime q ∧ q ∉ S) ∧
        ∃ u z : ℕ, u ∣ (∏ p ∈ R, p ^ w x p) ∧
        (∏ q ∈ L x, (q - 1)) = d * u * ∏ p ∈ S \ R, p ^ w x p ∧
        z * (d * u) = (∏ p ∈ S \ R, (p - 1)) * ∏ p ∈ R, p ^ w x p ∧
        z.primeFactors ⊆ R ∪ L x ∧
        (∏ p ∈ R, p) * ∏ q ∈ L x, q <
          k * (∏ p ∈ R, (p - 1)) * ∏ q ∈ L x, (q - 1)) ∧
      ∀ (F D : Finset ℕ), (↑F : Set ℕ) ⊆ A → ∀ N : ℕ,
        ∀ B : Finset (ℕ → ℕ), (∀ f ∈ B, Tendsto f atTop atTop ∧
          ∀ m x : ℕ, 0 < m → ∃ d > 0, ∀ z, d ∣ z → m ∣ f (x + z) - f x) →
        ∃ v > N, N.factorial ∣ v ∧ v ∈ A ∧ L v ∩ D ⊆ C 0 ∧
          (∀ u ∈ F, u + v ∈ A ∧ C (u + v) = C u ∧ L (u + v) ∩ D ⊆ C u) ∧
          ∀ x ∈ insert 0 F, ∀ q ∈ L (x + v) \ C x, ∀ E ⊆ S,
            ∀ e : ℕ → ℕ → ℕ, (∀ p ∈ E, e p ∈ B) →
            ∀ a ≤ N, ∀ b ∈ Icc 1 N, b * (q - 1) ≠ a * ∏ p ∈ E, p ^ e p (x + v)

theorem main : H1 → H2 →
    OMA.R_Erdos51_erdos_51_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_Erdos51_erdos_51_R3_H2_R1_H2_R1
