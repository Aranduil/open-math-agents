import OMAReductions.R_oeis_a284641_R1_H3_R1

/-
# Covering the triangular-square problem through 3.67 × 10^21

Credit: @retiredrats
Source: https://oeis.org/A284641

Start from a high interval of eight summands. Instead of two
successive greedy choices, use a chain of overlapping translates
by sums of two triangular squares. The last two steps use the
ascent lemma of @perturbedmuffin from the first reduction.
-/
namespace OMA.R_oeis_a284641_R1_H3_R1_H2_R2

open OMA.R_oeis_a284641_R1

/-- A contiguous interval of 80000001 sums with just eight terms. -/
def H1 : Prop :=
  ∀ n : ℕ, 30000000 ≤ n → n ≤ 110000000 →
    ∃ b : Fin 8 → ℕ, (∀ i, ∃ k : ℕ, b i = k^2*(k+1)^2/4) ∧ ∑ i, b i = n

/-- Cover a larger interval using translates by two further terms. -/
def H2 : Prop :=
  ∀ n : ℕ, 30000000 ≤ n → n ≤ 8327003366226 →
    ∃ i j : ℕ, let t := i^2*(i+1)^2/4 + j^2*(j+1)^2/4
               t+30000000 ≤ n ∧ n ≤ t+110000000

/-- The unbounded part of the problem. -/
def H3 : Prop :=
  ∀ n : ℕ, 3673060318910458428303 < n →
    ∃ b : Fin 12 → ℕ, (∀ i, ∃ k : ℕ, b i = k^2*(k+1)^2/4) ∧ ∑ i, b i = n

theorem ten (a : H1) (p : H2) (n : ℕ) (l : 30000000 ≤ n) (h : n ≤ 8327003366226) :
    ∃ b : Fin 10 → ℕ, (∀ i, ∃ k : ℕ, b i = k^2*(k+1)^2/4) ∧ ∑ i, b i = n := by
  obtain ⟨i,j,hij⟩ := p n l h
  let t := i^2*(i+1)^2/4 + j^2*(j+1)^2/4
  change t+30000000 ≤ n ∧ n ≤ t+110000000 at hij
  have w := add_one j (add_one i (a (n-t) (by omega) (by omega)))
  rw [Nat.add_assoc (n-t), show n-t+(i^2*(i+1)^2/4+j^2*(j+1)^2/4) = n
    from Nat.sub_add_cancel (by omega : t ≤ n)] at w
  exact w

theorem main : H1 → H2 → H3 → OMA.R_oeis_a284641_R1_H3_R1.H2 := by
  intro a p tail n lo
  by_cases stop : 3673060318910458428303 < n
  · exact tail n stop
  have mid : ∀ m : ℕ, 30000000 ≤ m → m ≤ 42199970736720342 →
      ∃ b : Fin 11 → ℕ, (∀ i, ∃ k : ℕ, b i = k^2*(k+1)^2/4) ∧ ∑ i, b i = m := by
    intro m l h
    exact ascent 10 30000000 8327003366226 (ten a p) 20268 (by decide) m l h
  exact ascent 11 30000000 42199970736720342 mid 348153 (by decide) n
    (by omega) (show n ≤ 3673060318910458428303 by omega)

end OMA.R_oeis_a284641_R1_H3_R1_H2_R2
