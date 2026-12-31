import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
open private pow2 bit checkEwTree SubA0E0Decide.checkEwTree
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1

open SubA0E0Decide in
private lemma spl {a b c f k e e' : Nat} (he : e + pow2 k = e')
    (h0 : checkEwTree a b c f k e = false)
    (h1 : checkEwTree a b c f k e' = false) :
    checkEwTree a b c f (k + 1) e = false := by
  subst he
  rw [checkEwTree]; split
  · exact h0
  · rw [h0, h1]; rfl

set_option maxHeartbeats 4000000 in
private lemma p0 : SubA0E0Decide.checkEwTree 8 9 1 4 6 0 = false := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma p1 : SubA0E0Decide.checkEwTree 8 9 1 4 6 64 = false := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma p2 : SubA0E0Decide.checkEwTree 8 9 1 4 6 128 = false := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma p3 : SubA0E0Decide.checkEwTree 8 9 1 4 6 192 = false := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma p4 : SubA0E0Decide.checkEwTree 8 9 1 4 6 256 = false := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma p5 : SubA0E0Decide.checkEwTree 8 9 1 4 6 320 = false := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma p6 : SubA0E0Decide.checkEwTree 8 9 1 4 6 384 = false := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma p7 : SubA0E0Decide.checkEwTree 8 9 1 4 6 448 = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 :=
  spl (by decide)
    (spl (by decide) (spl (by decide) p0 p1) (spl (by decide) p2 p3))
    (spl (by decide) (spl (by decide) p4 p5) (spl (by decide) p6 p7))
