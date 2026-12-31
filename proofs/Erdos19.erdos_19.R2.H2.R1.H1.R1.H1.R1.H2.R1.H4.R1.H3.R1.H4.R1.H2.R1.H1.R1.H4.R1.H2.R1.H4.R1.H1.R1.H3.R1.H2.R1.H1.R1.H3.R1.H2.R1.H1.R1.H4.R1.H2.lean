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
private lemma c_llll : SubA0E0Decide.checkEwTree 8 9 2 4 5 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_lllr : SubA0E0Decide.checkEwTree 8 9 2 4 5 32 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_llrl : SubA0E0Decide.checkEwTree 8 9 2 4 5 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_llrr : SubA0E0Decide.checkEwTree 8 9 2 4 5 96 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_lrll : SubA0E0Decide.checkEwTree 8 9 2 4 5 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_lrlr : SubA0E0Decide.checkEwTree 8 9 2 4 5 160 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_lrrl : SubA0E0Decide.checkEwTree 8 9 2 4 5 192 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_lrrr : SubA0E0Decide.checkEwTree 8 9 2 4 5 224 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rlll : SubA0E0Decide.checkEwTree 8 9 2 4 5 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rllr : SubA0E0Decide.checkEwTree 8 9 2 4 5 288 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rlrl_s0 : SubA0E0Decide.checkEwTree 8 9 2 4 3 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rlrl_s1 : SubA0E0Decide.checkEwTree 8 9 2 4 3 328 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rlrl_s2 : SubA0E0Decide.checkEwTree 8 9 2 4 3 336 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rlrl_s3 : SubA0E0Decide.checkEwTree 8 9 2 4 0 344 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rlrl_s4 : SubA0E0Decide.checkEwTree 8 9 2 4 0 345 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rlrl_s5 : SubA0E0Decide.checkEwTree 8 9 2 4 1 346 = false := by decide +kernel

private lemma c_rlrl : SubA0E0Decide.checkEwTree 8 9 2 4 5 320 = false := (spl (e' := 336) (by decide) (spl (e' := 328) (by decide) c_rlrl_s0 c_rlrl_s1) (spl (e' := 344) (by decide) c_rlrl_s2 (spl0 (by decide) (spl (e' := 346) (by decide) (spl (e' := 345) (by decide) c_rlrl_s3 c_rlrl_s4) c_rlrl_s5))))

set_option maxHeartbeats 4000000 in
private lemma c_rlrr_s0 : SubA0E0Decide.checkEwTree 8 9 2 4 3 352 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rlrr_s1 : SubA0E0Decide.checkEwTree 8 9 2 4 3 360 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rlrr_s2 : SubA0E0Decide.checkEwTree 8 9 2 4 3 368 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rlrr_s3 : SubA0E0Decide.checkEwTree 8 9 2 4 0 376 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rlrr_s4 : SubA0E0Decide.checkEwTree 8 9 2 4 0 377 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rlrr_s5 : SubA0E0Decide.checkEwTree 8 9 2 4 1 378 = false := by decide +kernel

private lemma c_rlrr : SubA0E0Decide.checkEwTree 8 9 2 4 5 352 = false := (spl (e' := 368) (by decide) (spl (e' := 360) (by decide) c_rlrr_s0 c_rlrr_s1) (spl (e' := 376) (by decide) c_rlrr_s2 (spl0 (by decide) (spl (e' := 378) (by decide) (spl (e' := 377) (by decide) c_rlrr_s3 c_rlrr_s4) c_rlrr_s5))))

set_option maxHeartbeats 4000000 in
private lemma c_rrll : SubA0E0Decide.checkEwTree 8 9 2 4 5 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rrlr : SubA0E0Decide.checkEwTree 8 9 2 4 5 416 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rrrl_s0 : SubA0E0Decide.checkEwTree 8 9 2 4 3 448 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rrrl_s1 : SubA0E0Decide.checkEwTree 8 9 2 4 1 456 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rrrl_s2 : SubA0E0Decide.checkEwTree 8 9 2 4 1 458 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rrrl_s3 : SubA0E0Decide.checkEwTree 8 9 2 4 3 464 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rrrl_s4 : SubA0E0Decide.checkEwTree 8 9 2 4 0 472 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rrrl_s5 : SubA0E0Decide.checkEwTree 8 9 2 4 0 473 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rrrl_s6 : SubA0E0Decide.checkEwTree 8 9 2 4 1 474 = false := by decide +kernel

private lemma c_rrrl : SubA0E0Decide.checkEwTree 8 9 2 4 5 448 = false := (spl (e' := 464) (by decide) (spl (e' := 456) (by decide) c_rrrl_s0 (spl0 (by decide) (spl (e' := 458) (by decide) c_rrrl_s1 c_rrrl_s2))) (spl (e' := 472) (by decide) c_rrrl_s3 (spl0 (by decide) (spl (e' := 474) (by decide) (spl (e' := 473) (by decide) c_rrrl_s4 c_rrrl_s5) c_rrrl_s6))))

set_option maxHeartbeats 4000000 in
private lemma c_rrrr_s0 : SubA0E0Decide.checkEwTree 8 9 2 4 3 480 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rrrr_s1 : SubA0E0Decide.checkEwTree 8 9 2 4 1 488 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rrrr_s2 : SubA0E0Decide.checkEwTree 8 9 2 4 1 490 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rrrr_s3 : SubA0E0Decide.checkEwTree 8 9 2 4 3 496 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rrrr_s4 : SubA0E0Decide.checkEwTree 8 9 2 4 0 504 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rrrr_s5 : SubA0E0Decide.checkEwTree 8 9 2 4 0 505 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c_rrrr_s6 : SubA0E0Decide.checkEwTree 8 9 2 4 1 506 = false := by decide +kernel

private lemma c_rrrr : SubA0E0Decide.checkEwTree 8 9 2 4 5 480 = false := (spl (e' := 496) (by decide) (spl (e' := 488) (by decide) c_rrrr_s0 (spl0 (by decide) (spl (e' := 490) (by decide) c_rrrr_s1 c_rrrr_s2))) (spl (e' := 504) (by decide) c_rrrr_s3 (spl0 (by decide) (spl (e' := 506) (by decide) (spl (e' := 505) (by decide) c_rrrr_s4 c_rrrr_s5) c_rrrr_s6))))

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := (spl (by decide) (spl (by decide) (spl (by decide) (spl (by decide) c_llll c_lllr) (spl (by decide) c_llrl c_llrr)) (spl (by decide) (spl (by decide) c_lrll c_lrlr) (spl (by decide) c_lrrl c_lrrr))) (spl (by decide) (spl (by decide) (spl (by decide) c_rlll c_rllr) (spl (by decide) c_rlrl c_rlrr)) (spl (by decide) (spl (by decide) c_rrll c_rrlr) (spl (by decide) c_rrrl c_rrrr))))
