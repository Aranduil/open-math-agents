import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
open private pow2 bit checkEwTree SubA0E0Decide.checkEwTree
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-! Kernel check of one part, cell by cell. -/

open SubA0E0Decide in
private lemma spl {a b c f k e e' : Nat} (he : e + pow2 k = e') (h0 : checkEwTree a b c f k e = false)
   (h1 : checkEwTree a b c f k e' = false) : checkEwTree a b c f (k+1) e = false := by
  subst he
  rw [checkEwTree]; split
  · exact h0
  · rw [h0, h1]; rfl

open SubA0E0Decide in
private lemma spl0 {a b c f k e : Nat} (hb : bit f k = true) (h0 : checkEwTree a b c f k e = false) :
   checkEwTree a b c f (k+1) e = false := by
  rw [checkEwTree, if_pos hb]; exact h0

set_option maxHeartbeats 4000000 in
private lemma c_llll : SubA0E0Decide.checkEwTree 8 9 4 4 5 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_lllr : SubA0E0Decide.checkEwTree 8 9 4 4 5 32 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_llrl : SubA0E0Decide.checkEwTree 8 9 4 4 5 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_llrr : SubA0E0Decide.checkEwTree 8 9 4 4 5 96 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_lrll : SubA0E0Decide.checkEwTree 8 9 4 4 5 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_lrlr : SubA0E0Decide.checkEwTree 8 9 4 4 5 160 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_lrrl : SubA0E0Decide.checkEwTree 8 9 4 4 5 192 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_lrrr : SubA0E0Decide.checkEwTree 8 9 4 4 5 224 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rlll : SubA0E0Decide.checkEwTree 8 9 4 4 5 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rllr : SubA0E0Decide.checkEwTree 8 9 4 4 5 288 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rlrl : SubA0E0Decide.checkEwTree 8 9 4 4 5 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rlrr : SubA0E0Decide.checkEwTree 8 9 4 4 5 352 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rrll : SubA0E0Decide.checkEwTree 8 9 4 4 5 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rrlr : SubA0E0Decide.checkEwTree 8 9 4 4 5 416 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rrrl : SubA0E0Decide.checkEwTree 8 9 4 4 5 448 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rrrr : SubA0E0Decide.checkEwTree 8 9 4 4 5 480 = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4 := (spl (by decide) (spl (by decide) (spl (by decide) (spl (by decide) c_llll c_lllr) (spl (by decide) c_llrl c_llrr)) (spl (by decide) (spl (by decide) c_lrll c_lrlr) (spl (by decide) c_lrrl c_lrrr))) (spl (by decide) (spl (by decide) (spl (by decide) c_rlll c_rllr) (spl (by decide) c_rlrl c_rlrr)) (spl (by decide) (spl (by decide) c_rrll c_rrlr) (spl (by decide) c_rrrl c_rrrr))))
