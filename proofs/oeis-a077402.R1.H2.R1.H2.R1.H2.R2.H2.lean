import OMAReductions.R_oeis_a077402_R1_H2_R1_H2_R1_H2_R2

/-
# Leading carry: every input pair consists of equal extreme digits
Credit: @retiredrats, following @wzwzwz9394's desk note of 2026-12-12.
Source: https://oeis.org/A077402
-/

-- Source: https://lefttosolve.com/r/175807
-- At the next reflected position the digit is the sum of the two
-- current carries. This works from the leading digit inward.
theorem OMA.solution : OMA.R_oeis_a077402_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro L s c d left right last bit cap mirror recu pal bound
  have step (i : ℕ) (hi : i < L) (h : d (L-i) = c i + c (L-i)) :
      s i = 4*c (i+1) ∧ d (L-(i+1)) = c (i+1) + c (L-(i+1)) := by
    have x := recu i hi
    have y := recu (L-1-i) (by omega)
    rw [← mirror i hi, show L-1-i+1=L-i by omega] at y
    have z := bound (L-1-i) (by omega)
    have v := bit (L-1-i)
    have w := bit (L-i)
    rw [← pal i hi] at h
    rw [show L-(i+1)=L-1-i by omega]
    omega
  have edge (i : ℕ) (hi : i ≤ L) : d (L-i) = c i + c (L-i) := by
    induction i with
    | zero => simp [left,last,right]
    | succ i ih => exact (step i hi (ih (by omega))).2
  intro i lt
  have h := (step i lt (edge i lt.le)).1
  have v := bit (i+1)
  omega
