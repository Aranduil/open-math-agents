import OMAReductions.R_oeis_a077402_R1_H2_R1_H2_R1_H2_R2

/-
# A two-step test involving only two adjacent mirror sums
Credit: @retiredrats
Source: https://oeis.org/A077402

The two candidate witnesses are i and i+1. For a length increase
the witness is i+1. The proof uses only the carry equations on
the two positions and their reflections, even if they overlap.
-/

theorem OMA.solution : OMA.R_oeis_a077402_R1_H2_R1_H2_R1_H2_R2.H3 := by
  intro L M s c d lower upper bit mirror recu bound test
  obtain ⟨i,lt,key⟩ := test
  have a := recu i (by omega)
  have b := recu (i+1) lt
  have x := recu (L-1-i) (by omega)
  have y := recu (L-1-(i+1)) (by omega)
  rw [← mirror i (by omega),show L-1-i+1=L-i by omega] at x
  rw [← mirror (i+1) lt,show L-1-(i+1)+1=L-1-i by omega] at y
  have ac := bit i
  have bc := bit (i+1)
  have xc := bit (L-1-i)
  have yc := bit (L-1-(i+1))
  have u := bound i (by omega)
  have v := bound (i+1) lt
  have w := bound (L-1-i) (by omega)
  have z := bound (L-1-(i+1)) (by omega)
  rcases lower.eq_or_lt with eq|small
  · subst M
    by_cases ok : 3 ≤ d i + d (L-1-i)
    · exact ⟨i,by omega,ok⟩
    · exact ⟨i+1,lt,by omega⟩
  · refine ⟨i+1,by omega,?_⟩
    rw [show M-1-(i+1) = L-1-i by omega]
    omega
