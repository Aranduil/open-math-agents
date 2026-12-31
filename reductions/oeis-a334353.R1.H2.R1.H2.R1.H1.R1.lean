import OMAReductions.R_oeis_a334353_R1_H2_R1_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_oeis_a334353_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k B : ℕ, k ≤ 150 → 0 < k → ∃ F : ℕ → Finset ℕ,
    (∀ i, ∀ p ∈ F i, p.Prime ∧ B < p) ∧
    (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
    (∀ i : ℕ, ∀ f : ℕ → ℕ, ∃ S : Finset ℕ, S ⊆ F i ∧ ∃ u v : ℕ, 0 < v ∧
      (∏ p ∈ F i, (p+1)^(f p)) * u^k = (∏ p ∈ S, (p+1)) * v^k) ∧
    (∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((@Finset.filter ℕ (fun p => p.Prime ∧ ∀ i, p ∉ F i) (fun _ => Classical.propDecidable _) (Finset.range X)).card)^2 *
        (Nat.log 2 X)^3 ≤ X^2)

def H2 : Prop :=
  ∀ k B : ℕ, 150 < k → k ≤ 300 → 0 < k → ∃ F : ℕ → Finset ℕ,
    (∀ i, ∀ p ∈ F i, p.Prime ∧ B < p) ∧
    (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
    (∀ i : ℕ, ∀ f : ℕ → ℕ, ∃ S : Finset ℕ, S ⊆ F i ∧ ∃ u v : ℕ, 0 < v ∧
      (∏ p ∈ F i, (p+1)^(f p)) * u^k = (∏ p ∈ S, (p+1)) * v^k) ∧
    (∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((@Finset.filter ℕ (fun p => p.Prime ∧ ∀ i, p ∉ F i) (fun _ => Classical.propDecidable _) (Finset.range X)).card)^2 *
        (Nat.log 2 X)^3 ≤ X^2)

theorem main : H1 → H2 → OMA.R_oeis_a334353_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k B hhi
  by_cases h : k ≤ 150
  · exact h1 k B h
  · exact h2 k B (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a334353_R1_H2_R1_H2_R1_H1_R1
