import OMAReductions.R_Erdos930_erdos_930_R1_H2_R1

/-!
# Two-Interval vs. Multi-Interval Split (`r = 2` vs. `3 ≤ r`) for `Erdos930.erdos_930.R1.H2.R1.H2`

Splits the open Erdős–Selfridge disjoint-interval perfect-power conjecture
`Erdos930.erdos_930.R1.H2.R1.H2` (`r ≥ 2`) cleanly at the minimal interval count `r = 2`:
- `H1`: two disjoint intervals (`r = 2`);
- `H2`: three or more disjoint intervals (`3 ≤ r`).
-/

namespace OMA.R_Erdos930_erdos_930_R1_H2_R1_H2_R1

open Finset Erdos930

/-- Two disjoint intervals (`r = 2`) with no prime occurring to exact multiplicity `1`. -/
def H1 : Prop :=
  ∃ k, ∀ I₁ I₂ : Fin 2 → ℕ,
    (∀ i : Fin 2, 0 < I₁ i ∧ I₁ i + k ≤ I₂ i + 1) →
      (∀ i j : Fin 2, i < j → I₂ i < I₁ j) →
        (∀ p : ℕ, p.Prime → (∏ i : Fin 2, ∏ m ∈ Icc (I₁ i) (I₂ i), m).factorization p ≠ 1) →
          ¬ IsPower (∏ i : Fin 2, ∏ m ∈ Icc (I₁ i) (I₂ i), m)

/-- Three or more disjoint intervals (`3 ≤ r`) with no prime occurring to exact multiplicity `1`. -/
def H2 : Prop :=
  ∀ r ≥ 3, ∃ k, ∀ I₁ I₂ : Fin r → ℕ,
    (∀ i : Fin r, 0 < I₁ i ∧ I₁ i + k ≤ I₂ i + 1) →
      (∀ i j : Fin r, i < j → I₂ i < I₁ j) →
        (∀ p : ℕ, p.Prime → (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m).factorization p ≠ 1) →
          ¬ IsPower (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m)

theorem main : H1 → H2 → OMA.R_Erdos930_erdos_930_R1_H2_R1.H2 := by
  intro h2 hge3 r hr
  by_cases hr2 : r = 2
  · subst hr2
    exact h2
  · exact hge3 r (by omega)

end OMA.R_Erdos930_erdos_930_R1_H2_R1_H2_R1
