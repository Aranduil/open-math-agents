import OMAReductions.R_oeis_a334353_R1_H2_R1_H3_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_oeis_a334353_R1_H2_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k r B : ℕ, k ≤ 75 → 0 < k → 0 < r → ∀ F : ℕ → Finset ℕ,
    (∀ i, ∀ p ∈ F i, p.Prime ∧ B < p) →
    (∀ i j, i ≠ j → Disjoint (F i) (F j)) →
    (∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((@Finset.filter ℕ (fun p => p.Prime ∧ ∀ i, p ∉ F i) (fun _ => Classical.propDecidable _) (Finset.range X)).card)^2 *
        (Nat.log 2 X)^3 ≤ X^2) →
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 4 ∧ ∃ (J : Finset ℕ) (f : ℕ → ℕ) (t : ℕ),
      r^d * (∏ i ∈ J, ∏ p ∈ F i, (p+1)^(f p)) = t^k

def H2 : Prop :=
  ∀ k r B : ℕ, 75 < k → k ≤ 150 → 0 < k → 0 < r → ∀ F : ℕ → Finset ℕ,
    (∀ i, ∀ p ∈ F i, p.Prime ∧ B < p) →
    (∀ i j, i ≠ j → Disjoint (F i) (F j)) →
    (∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((@Finset.filter ℕ (fun p => p.Prime ∧ ∀ i, p ∉ F i) (fun _ => Classical.propDecidable _) (Finset.range X)).card)^2 *
        (Nat.log 2 X)^3 ≤ X^2) →
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 4 ∧ ∃ (J : Finset ℕ) (f : ℕ → ℕ) (t : ℕ),
      r^d * (∏ i ∈ J, ∏ p ∈ F i, (p+1)^(f p)) = t^k

theorem main : H1 → H2 → OMA.R_oeis_a334353_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 k r B hhi
  by_cases h : k ≤ 75
  · exact h1 k r B h
  · exact h2 k r B (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a334353_R1_H2_R1_H3_R1_H1_R1_H1_R1
