import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private lemma c1_llz : SubA0E0Decide.checkEwTree 8 18 1 64 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_lrz : SubA0E0Decide.checkEwTree 8 18 1 64 6 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_rlz : SubA0E0Decide.checkEwTree 8 18 1 64 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_rrz : SubA0E0Decide.checkEwTree 8 18 1 64 6 384 = false := by decide +kernel

private lemma c1 : SubA0E0Decide.checkEwTree 8 18 1 64 9 0 = false := (spl (by decide) (spl (by decide) (spl0 (by decide) c1_llz) (spl0 (by decide) c1_lrz)) (spl (by decide) (spl0 (by decide) c1_rlz) (spl0 (by decide) c1_rrz)))

set_option maxHeartbeats 4000000 in
private lemma c2_llz : SubA0E0Decide.checkEwTree 8 18 2 64 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_lrz : SubA0E0Decide.checkEwTree 8 18 2 64 6 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rlz : SubA0E0Decide.checkEwTree 8 18 2 64 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrz_s0 : SubA0E0Decide.checkEwTree 8 18 2 64 4 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrz_s1 : SubA0E0Decide.checkEwTree 8 18 2 64 4 400 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrz_s2 : SubA0E0Decide.checkEwTree 8 18 2 64 4 416 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrz_s3 : SubA0E0Decide.checkEwTree 8 18 2 64 3 432 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rrz_s4 : SubA0E0Decide.checkEwTree 8 18 2 64 3 440 = false := by decide +kernel

private lemma c2_rrz : SubA0E0Decide.checkEwTree 8 18 2 64 6 384 = false := (spl (e' := 416) (by decide) (spl (e' := 400) (by decide) c2_rrz_s0 c2_rrz_s1) (spl (e' := 432) (by decide) c2_rrz_s2 (spl (e' := 440) (by decide) c2_rrz_s3 c2_rrz_s4)))

private lemma c2 : SubA0E0Decide.checkEwTree 8 18 2 64 9 0 = false := (spl (by decide) (spl (by decide) (spl0 (by decide) c2_llz) (spl0 (by decide) c2_lrz)) (spl (by decide) (spl0 (by decide) c2_rlz) (spl0 (by decide) c2_rrz)))

set_option maxHeartbeats 4000000 in
private lemma c3_llz : SubA0E0Decide.checkEwTree 8 18 3 64 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_lrz : SubA0E0Decide.checkEwTree 8 18 3 64 6 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_rlz : SubA0E0Decide.checkEwTree 8 18 3 64 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_rrz : SubA0E0Decide.checkEwTree 8 18 3 64 6 384 = false := by decide +kernel

private lemma c3 : SubA0E0Decide.checkEwTree 8 18 3 64 9 0 = false := (spl (by decide) (spl (by decide) (spl0 (by decide) c3_llz) (spl0 (by decide) c3_lrz)) (spl (by decide) (spl0 (by decide) c3_rlz) (spl0 (by decide) c3_rrz)))

set_option maxHeartbeats 4000000 in
private lemma c4_llz : SubA0E0Decide.checkEwTree 8 18 4 64 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_lrz : SubA0E0Decide.checkEwTree 8 18 4 64 6 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_rlz : SubA0E0Decide.checkEwTree 8 18 4 64 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_rrz : SubA0E0Decide.checkEwTree 8 18 4 64 6 384 = false := by decide +kernel

private lemma c4 : SubA0E0Decide.checkEwTree 8 18 4 64 9 0 = false := (spl (by decide) (spl (by decide) (spl0 (by decide) c4_llz) (spl0 (by decide) c4_lrz)) (spl (by decide) (spl0 (by decide) c4_rlz) (spl0 (by decide) c4_rrz)))

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 8) (SubA0E0Decide.maskToForb 18) = 64 by decide, c1, c2, c3, c4]
  rfl
