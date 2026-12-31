import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
open private pow2 bit checkEwTree SubA0E0Decide.maskToForb SubA0E0Decide.or10 SubA0E0Decide.checkEwTree
  SubA0E0Decide.checkPairV7
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1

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
private lemma c1_lll : SubA0E0Decide.checkEwTree 1 1 1 0 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_llr : SubA0E0Decide.checkEwTree 1 1 1 0 6 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_lrl : SubA0E0Decide.checkEwTree 1 1 1 0 6 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_lrr : SubA0E0Decide.checkEwTree 1 1 1 0 6 192 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_rll : SubA0E0Decide.checkEwTree 1 1 1 0 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_rlr : SubA0E0Decide.checkEwTree 1 1 1 0 6 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_rrl : SubA0E0Decide.checkEwTree 1 1 1 0 6 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_rrr : SubA0E0Decide.checkEwTree 1 1 1 0 6 448 = false := by decide +kernel

private lemma c1 : SubA0E0Decide.checkEwTree 1 1 1 0 9 0 = false := (spl (by decide) (spl (by decide) (spl (by decide) c1_lll c1_llr) (spl (by decide) c1_lrl c1_lrr)) (spl (by decide) (spl (by decide) c1_rll c1_rlr) (spl (by decide) c1_rrl c1_rrr)))

set_option maxHeartbeats 4000000 in
private lemma c2_lll : SubA0E0Decide.checkEwTree 1 1 2 0 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_llr : SubA0E0Decide.checkEwTree 1 1 2 0 6 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_lrl : SubA0E0Decide.checkEwTree 1 1 2 0 6 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_lrr : SubA0E0Decide.checkEwTree 1 1 2 0 6 192 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rll : SubA0E0Decide.checkEwTree 1 1 2 0 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rlr : SubA0E0Decide.checkEwTree 1 1 2 0 6 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrl : SubA0E0Decide.checkEwTree 1 1 2 0 6 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s0 : SubA0E0Decide.checkEwTree 1 1 2 0 4 448 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s1 : SubA0E0Decide.checkEwTree 1 1 2 0 4 464 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s2 : SubA0E0Decide.checkEwTree 1 1 2 0 3 480 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s3 : SubA0E0Decide.checkEwTree 1 1 2 0 2 488 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s4 : SubA0E0Decide.checkEwTree 1 1 2 0 2 492 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s5 : SubA0E0Decide.checkEwTree 1 1 2 0 2 496 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s6 : SubA0E0Decide.checkEwTree 1 1 2 0 1 500 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s7 : SubA0E0Decide.checkEwTree 1 1 2 0 1 502 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s8 : SubA0E0Decide.checkEwTree 1 1 2 0 1 504 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s9 : SubA0E0Decide.checkEwTree 1 1 2 0 1 506 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s10 : SubA0E0Decide.checkEwTree 1 1 2 0 1 508 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s11 : SubA0E0Decide.checkEwTree 1 1 2 0 1 510 = false := by decide +kernel

private lemma c2_rrr : SubA0E0Decide.checkEwTree 1 1 2 0 6 448 = false := (spl (e' := 480) (by decide) (spl (e' := 464) (by decide) c2_rrr_s0 c2_rrr_s1) (spl (e' := 496) (by decide) (spl (e' := 488) (by decide) c2_rrr_s2 (spl (e' := 492) (by decide) c2_rrr_s3 c2_rrr_s4)) (spl (e' := 504) (by decide) (spl (e' := 500) (by decide) c2_rrr_s5 (spl (e' := 502) (by decide) c2_rrr_s6 c2_rrr_s7)) (spl (e' := 508) (by decide) (spl (e' := 506) (by decide) c2_rrr_s8 c2_rrr_s9) (spl (e' := 510) (by decide) c2_rrr_s10 c2_rrr_s11)))))

private lemma c2 : SubA0E0Decide.checkEwTree 1 1 2 0 9 0 = false := (spl (by decide) (spl (by decide) (spl (by decide) c2_lll c2_llr) (spl (by decide) c2_lrl c2_lrr)) (spl (by decide) (spl (by decide) c2_rll c2_rlr) (spl (by decide) c2_rrl c2_rrr)))

set_option maxHeartbeats 4000000 in
private lemma c3_lll : SubA0E0Decide.checkEwTree 1 1 3 0 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_llr : SubA0E0Decide.checkEwTree 1 1 3 0 6 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_lrl : SubA0E0Decide.checkEwTree 1 1 3 0 6 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_lrr : SubA0E0Decide.checkEwTree 1 1 3 0 6 192 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_rll : SubA0E0Decide.checkEwTree 1 1 3 0 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_rlr : SubA0E0Decide.checkEwTree 1 1 3 0 6 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_rrl : SubA0E0Decide.checkEwTree 1 1 3 0 6 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_rrr : SubA0E0Decide.checkEwTree 1 1 3 0 6 448 = false := by decide +kernel

private lemma c3 : SubA0E0Decide.checkEwTree 1 1 3 0 9 0 = false := (spl (by decide) (spl (by decide) (spl (by decide) c3_lll c3_llr) (spl (by decide) c3_lrl c3_lrr)) (spl (by decide) (spl (by decide) c3_rll c3_rlr) (spl (by decide) c3_rrl c3_rrr)))

set_option maxHeartbeats 4000000 in
private lemma c4_lll : SubA0E0Decide.checkEwTree 1 1 4 0 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_llr : SubA0E0Decide.checkEwTree 1 1 4 0 6 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_lrl : SubA0E0Decide.checkEwTree 1 1 4 0 6 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_lrr : SubA0E0Decide.checkEwTree 1 1 4 0 6 192 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_rll : SubA0E0Decide.checkEwTree 1 1 4 0 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_rlr : SubA0E0Decide.checkEwTree 1 1 4 0 6 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_rrl : SubA0E0Decide.checkEwTree 1 1 4 0 6 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_rrr : SubA0E0Decide.checkEwTree 1 1 4 0 6 448 = false := by decide +kernel

private lemma c4 : SubA0E0Decide.checkEwTree 1 1 4 0 9 0 = false := (spl (by decide) (spl (by decide) (spl (by decide) c4_lll c4_llr) (spl (by decide) c4_lrl c4_lrr)) (spl (by decide) (spl (by decide) c4_rll c4_rlr) (spl (by decide) c4_rrl c4_rrr)))

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 1) (SubA0E0Decide.maskToForb 1) = 0 by decide, c1, c2, c3, c4]
  rfl
