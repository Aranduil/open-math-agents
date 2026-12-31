import OMAReductions.R_oeis_a077402_R1_H2_R1_H2_R1_H2_R2

/-
# No final carry: reflected incoming and outgoing carries
Credit: @retiredrats, following @wzwzwz9394's desk note of 2026-12-12.
Source: https://oeis.org/A077402
-/

theorem OMA.solution : OMA.R_oeis_a077402_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro L s c d left right bit mirror recu pal bound
  have edge : ∀ i ≤ L, c i = 0 ∧ c (L-i) = 0 := by
    intro i le
    induction i with
    | zero => exact ⟨left,by simpa using right⟩
    | succ i ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have x := recu i le
      have y := recu (L-1-i) (by omega)
      rw [← mirror i le,← pal i le,show L-1-i+1=L-i by omega] at y
      have z := bit (L-1-i)
      rw [show L-(i+1)=L-1-i by omega]
      omega
  intro i lt
  have a := (edge i lt.le).1
  have b := (edge (i+1) lt).1
  have v := bound i lt
  have u := recu i lt
  omega
