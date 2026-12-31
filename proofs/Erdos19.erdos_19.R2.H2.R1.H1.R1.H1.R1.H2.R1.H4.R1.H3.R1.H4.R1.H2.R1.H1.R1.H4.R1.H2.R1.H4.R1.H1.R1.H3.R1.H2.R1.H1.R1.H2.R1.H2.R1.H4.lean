import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private lemma c1_lll : SubA0E0Decide.checkEwTree 1 17 1 8 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_llr : SubA0E0Decide.checkEwTree 1 17 1 8 6 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_lrl : SubA0E0Decide.checkEwTree 1 17 1 8 6 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_lrr : SubA0E0Decide.checkEwTree 1 17 1 8 6 192 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_rll : SubA0E0Decide.checkEwTree 1 17 1 8 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_rlr : SubA0E0Decide.checkEwTree 1 17 1 8 6 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_rrl : SubA0E0Decide.checkEwTree 1 17 1 8 6 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_rrr : SubA0E0Decide.checkEwTree 1 17 1 8 6 448 = false := by decide +kernel

private lemma c1 : SubA0E0Decide.checkEwTree 1 17 1 8 9 0 = false := (spl (by decide) (spl (by decide) (spl (by decide) c1_lll c1_llr) (spl (by decide) c1_lrl c1_lrr)) (spl (by decide) (spl (by decide) c1_rll c1_rlr) (spl (by decide) c1_rrl c1_rrr)))

set_option maxHeartbeats 4000000 in
private lemma c2_lll : SubA0E0Decide.checkEwTree 1 17 2 8 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_llr : SubA0E0Decide.checkEwTree 1 17 2 8 6 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_lrl : SubA0E0Decide.checkEwTree 1 17 2 8 6 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_lrr_s0 : SubA0E0Decide.checkEwTree 1 17 2 8 5 192 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_lrr_s1 : SubA0E0Decide.checkEwTree 1 17 2 8 4 224 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_lrr_s2 : SubA0E0Decide.checkEwTree 1 17 2 8 2 240 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_lrr_s3 : SubA0E0Decide.checkEwTree 1 17 2 8 1 244 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_lrr_s4 : SubA0E0Decide.checkEwTree 1 17 2 8 1 246 = false := by decide +kernel

private lemma c2_lrr : SubA0E0Decide.checkEwTree 1 17 2 8 6 192 = false := (spl (e' := 224) (by decide) c2_lrr_s0 (spl (e' := 240) (by decide) c2_lrr_s1 (spl0 (by decide) (spl (e' := 244) (by decide) c2_lrr_s2 (spl (e' := 246) (by decide) c2_lrr_s3 c2_lrr_s4)))))

set_option maxHeartbeats 4000000 in
private lemma c2_rll : SubA0E0Decide.checkEwTree 1 17 2 8 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rlr_s0 : SubA0E0Decide.checkEwTree 1 17 2 8 5 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rlr_s1 : SubA0E0Decide.checkEwTree 1 17 2 8 4 352 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rlr_s2 : SubA0E0Decide.checkEwTree 1 17 2 8 2 368 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rlr_s3 : SubA0E0Decide.checkEwTree 1 17 2 8 2 372 = false := by decide +kernel

private lemma c2_rlr : SubA0E0Decide.checkEwTree 1 17 2 8 6 320 = false := (spl (e' := 352) (by decide) c2_rlr_s0 (spl (e' := 368) (by decide) c2_rlr_s1 (spl0 (by decide) (spl (e' := 372) (by decide) c2_rlr_s2 c2_rlr_s3))))

set_option maxHeartbeats 4000000 in
private lemma c2_rrl_s0 : SubA0E0Decide.checkEwTree 1 17 2 8 4 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrl_s1 : SubA0E0Decide.checkEwTree 1 17 2 8 4 400 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrl_s2 : SubA0E0Decide.checkEwTree 1 17 2 8 2 416 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrl_s3 : SubA0E0Decide.checkEwTree 1 17 2 8 1 420 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrl_s4 : SubA0E0Decide.checkEwTree 1 17 2 8 1 422 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrl_s5 : SubA0E0Decide.checkEwTree 1 17 2 8 2 432 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrl_s6 : SubA0E0Decide.checkEwTree 1 17 2 8 1 436 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrl_s7 : SubA0E0Decide.checkEwTree 1 17 2 8 1 438 = false := by decide +kernel

private lemma c2_rrl : SubA0E0Decide.checkEwTree 1 17 2 8 6 384 = false := (spl (e' := 416) (by decide) (spl (e' := 400) (by decide) c2_rrl_s0 c2_rrl_s1) (spl (e' := 432) (by decide) (spl0 (by decide) (spl (e' := 420) (by decide) c2_rrl_s2 (spl (e' := 422) (by decide) c2_rrl_s3 c2_rrl_s4))) (spl0 (by decide) (spl (e' := 436) (by decide) c2_rrl_s5 (spl (e' := 438) (by decide) c2_rrl_s6 c2_rrl_s7)))))

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s0 : SubA0E0Decide.checkEwTree 1 17 2 8 4 448 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s1 : SubA0E0Decide.checkEwTree 1 17 2 8 4 464 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s2 : SubA0E0Decide.checkEwTree 1 17 2 8 2 480 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s3 : SubA0E0Decide.checkEwTree 1 17 2 8 2 484 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s4 : SubA0E0Decide.checkEwTree 1 17 2 8 2 496 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s5 : SubA0E0Decide.checkEwTree 1 17 2 8 1 500 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrr_s6 : SubA0E0Decide.checkEwTree 1 17 2 8 1 502 = false := by decide +kernel

private lemma c2_rrr : SubA0E0Decide.checkEwTree 1 17 2 8 6 448 = false := (spl (e' := 480) (by decide) (spl (e' := 464) (by decide) c2_rrr_s0 c2_rrr_s1) (spl (e' := 496) (by decide) (spl0 (by decide) (spl (e' := 484) (by decide) c2_rrr_s2 c2_rrr_s3)) (spl0 (by decide) (spl (e' := 500) (by decide) c2_rrr_s4 (spl (e' := 502) (by decide) c2_rrr_s5 c2_rrr_s6)))))

private lemma c2 : SubA0E0Decide.checkEwTree 1 17 2 8 9 0 = false := (spl (by decide) (spl (by decide) (spl (by decide) c2_lll c2_llr) (spl (by decide) c2_lrl c2_lrr)) (spl (by decide) (spl (by decide) c2_rll c2_rlr) (spl (by decide) c2_rrl c2_rrr)))

set_option maxHeartbeats 4000000 in
private lemma c3_lll : SubA0E0Decide.checkEwTree 1 17 3 8 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_llr : SubA0E0Decide.checkEwTree 1 17 3 8 6 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_lrl : SubA0E0Decide.checkEwTree 1 17 3 8 6 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_lrr : SubA0E0Decide.checkEwTree 1 17 3 8 6 192 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_rll : SubA0E0Decide.checkEwTree 1 17 3 8 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_rlr : SubA0E0Decide.checkEwTree 1 17 3 8 6 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_rrl : SubA0E0Decide.checkEwTree 1 17 3 8 6 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_rrr : SubA0E0Decide.checkEwTree 1 17 3 8 6 448 = false := by decide +kernel

private lemma c3 : SubA0E0Decide.checkEwTree 1 17 3 8 9 0 = false := (spl (by decide) (spl (by decide) (spl (by decide) c3_lll c3_llr) (spl (by decide) c3_lrl c3_lrr)) (spl (by decide) (spl (by decide) c3_rll c3_rlr) (spl (by decide) c3_rrl c3_rrr)))

set_option maxHeartbeats 4000000 in
private lemma c4_lll : SubA0E0Decide.checkEwTree 1 17 4 8 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_llr : SubA0E0Decide.checkEwTree 1 17 4 8 6 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_lrl : SubA0E0Decide.checkEwTree 1 17 4 8 6 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_lrr : SubA0E0Decide.checkEwTree 1 17 4 8 6 192 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_rll : SubA0E0Decide.checkEwTree 1 17 4 8 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_rlr : SubA0E0Decide.checkEwTree 1 17 4 8 6 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_rrl : SubA0E0Decide.checkEwTree 1 17 4 8 6 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_rrr : SubA0E0Decide.checkEwTree 1 17 4 8 6 448 = false := by decide +kernel

private lemma c4 : SubA0E0Decide.checkEwTree 1 17 4 8 9 0 = false := (spl (by decide) (spl (by decide) (spl (by decide) c4_lll c4_llr) (spl (by decide) c4_lrl c4_lrr)) (spl (by decide) (spl (by decide) c4_rll c4_rlr) (spl (by decide) c4_rrl c4_rrr)))

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 1) (SubA0E0Decide.maskToForb 17) = 8 by decide, c1, c2, c3, c4]
  rfl
