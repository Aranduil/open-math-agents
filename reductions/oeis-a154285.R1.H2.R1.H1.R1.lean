import OMAReductions.R_oeis_a154285_R1_H2_R1

-- Reduction oeis-a154285.R1.H2.R1.H1.R1 of step oeis-a154285.R1.H2.R1.H1
-- Credit: @Gonhog-Creator

/-!
Parity case split of the cubic-survivor counting bound over Lucas
pairs: because the residue conditions compare n with x + y modulo 2,
3, 5, 7, the parity of n forces the parity of the allowed sums
x + y, splitting the sieve family W into two complementary
subfamilies. H1 is the even-n case, H2 the odd-n case; the existence
constants combine as their sum.
-/

namespace OMA.R_oeis_a154285_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a154285

/-- The even-n case of the bound. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 300 < n → Even n →
    let p (a : ℕ × ℕ) := n-(lucas a.1+lucas a.2)
    let W := (range n ×ˢ range n).filter fun a =>
      let x := lucas a.1
      let y := lucas a.2
      x+y+11 ≤ n ∧ x%2=1 ∧ n%2 ≠ (x+y)%2 ∧ n%3 ≠ (x+y)%3 ∧
        n%5 ≠ (x+y)%5 ∧ n%7 ≠ (x+y)%7
    let R := W.filter fun a => p a < (p a).minFac ^ 3
    W.card ≤ C*(n.log2+1)*R.card

/-- The odd-n case of the bound. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 300 < n → Odd n →
    let p (a : ℕ × ℕ) := n-(lucas a.1+lucas a.2)
    let W := (range n ×ˢ range n).filter fun a =>
      let x := lucas a.1
      let y := lucas a.2
      x+y+11 ≤ n ∧ x%2=1 ∧ n%2 ≠ (x+y)%2 ∧ n%3 ≠ (x+y)%3 ∧
        n%5 ≠ (x+y)%5 ∧ n%7 ≠ (x+y)%7
    let R := W.filter fun a => p a < (p a).minFac ^ 3
    W.card ≤ C*(n.log2+1)*R.card

theorem main : H1 → H2 → OMA.R_oeis_a154285_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨C1 + C2, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with he | ho
  · refine le_trans (hC1 n hn he) ?_
    simp only [Nat.add_mul]
    exact Nat.le_add_right _ _
  · refine le_trans (hC2 n hn ho) ?_
    simp only [Nat.add_mul]
    exact Nat.le_add_left _ _

end OMA.R_oeis_a154285_R1_H2_R1_H1_R1
