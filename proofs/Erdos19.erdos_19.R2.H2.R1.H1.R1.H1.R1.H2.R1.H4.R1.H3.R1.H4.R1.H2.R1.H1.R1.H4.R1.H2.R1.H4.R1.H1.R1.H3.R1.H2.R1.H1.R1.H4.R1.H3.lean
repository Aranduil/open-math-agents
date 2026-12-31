import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private lemma p5_9_c1_s0 : SubA0E0Decide.checkEwTree 5 9 1 6 8 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_9_c1_s1 : SubA0E0Decide.checkEwTree 5 9 1 6 8 256 = false := by decide +kernel

private lemma p5_9_c1 : SubA0E0Decide.checkEwTree 5 9 1 6 9 0 = false := (spl (e' := 256) (by decide) p5_9_c1_s0 p5_9_c1_s1)

set_option maxHeartbeats 4000000 in
private lemma p5_9_c2_s0 : SubA0E0Decide.checkEwTree 5 9 2 6 7 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_9_c2_s1 : SubA0E0Decide.checkEwTree 5 9 2 6 7 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_9_c2_s2 : SubA0E0Decide.checkEwTree 5 9 2 6 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_9_c2_s3 : SubA0E0Decide.checkEwTree 5 9 2 6 5 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_9_c2_s4 : SubA0E0Decide.checkEwTree 5 9 2 6 4 352 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_9_c2_s5 : SubA0E0Decide.checkEwTree 5 9 2 6 4 368 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_9_c2_s6 : SubA0E0Decide.checkEwTree 5 9 2 6 5 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_9_c2_s7 : SubA0E0Decide.checkEwTree 5 9 2 6 5 416 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_9_c2_s8 : SubA0E0Decide.checkEwTree 5 9 2 6 4 448 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_9_c2_s9 : SubA0E0Decide.checkEwTree 5 9 2 6 4 464 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_9_c2_s10 : SubA0E0Decide.checkEwTree 5 9 2 6 4 480 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_9_c2_s11 : SubA0E0Decide.checkEwTree 5 9 2 6 4 496 = false := by decide +kernel

private lemma p5_9_c2 : SubA0E0Decide.checkEwTree 5 9 2 6 9 0 = false := (spl (e' := 256) (by decide) (spl (e' := 128) (by decide) p5_9_c2_s0 p5_9_c2_s1) (spl (e' := 384) (by decide) (spl (e' := 320) (by decide) p5_9_c2_s2 (spl (e' := 352) (by decide) p5_9_c2_s3 (spl (e' := 368) (by decide) p5_9_c2_s4 p5_9_c2_s5))) (spl (e' := 448) (by decide) (spl (e' := 416) (by decide) p5_9_c2_s6 p5_9_c2_s7) (spl (e' := 480) (by decide) (spl (e' := 464) (by decide) p5_9_c2_s8 p5_9_c2_s9) (spl (e' := 496) (by decide) p5_9_c2_s10 p5_9_c2_s11)))))

set_option maxHeartbeats 4000000 in
private lemma p5_9_c3 : SubA0E0Decide.checkEwTree 5 9 3 6 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_9_c4 : SubA0E0Decide.checkEwTree 5 9 4 6 9 0 = false := by decide +kernel

private lemma p5_9 : SubA0E0Decide.checkPairV7 5 9 = false := by
  unfold SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 5) (SubA0E0Decide.maskToForb 9) = 6 by decide, p5_9_c1, p5_9_c2, p5_9_c3, p5_9_c4]
  rfl

set_option maxHeartbeats 4000000 in
private lemma p5_18_c1 : SubA0E0Decide.checkEwTree 5 18 1 66 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_18_c2_s0 : SubA0E0Decide.checkEwTree 5 18 2 66 7 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_18_c2_s1 : SubA0E0Decide.checkEwTree 5 18 2 66 5 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_18_c2_s2 : SubA0E0Decide.checkEwTree 5 18 2 66 5 160 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_18_c2_s3 : SubA0E0Decide.checkEwTree 5 18 2 66 7 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_18_c2_s4 : SubA0E0Decide.checkEwTree 5 18 2 66 5 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_18_c2_s5 : SubA0E0Decide.checkEwTree 5 18 2 66 4 416 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_18_c2_s6 : SubA0E0Decide.checkEwTree 5 18 2 66 4 432 = false := by decide +kernel

private lemma p5_18_c2 : SubA0E0Decide.checkEwTree 5 18 2 66 9 0 = false := (spl (e' := 256) (by decide) (spl (e' := 128) (by decide) p5_18_c2_s0 (spl0 (by decide) (spl (e' := 160) (by decide) p5_18_c2_s1 p5_18_c2_s2))) (spl (e' := 384) (by decide) p5_18_c2_s3 (spl0 (by decide) (spl (e' := 416) (by decide) p5_18_c2_s4 (spl (e' := 432) (by decide) p5_18_c2_s5 p5_18_c2_s6)))))

set_option maxHeartbeats 4000000 in
private lemma p5_18_c3 : SubA0E0Decide.checkEwTree 5 18 3 66 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p5_18_c4 : SubA0E0Decide.checkEwTree 5 18 4 66 9 0 = false := by decide +kernel

private lemma p5_18 : SubA0E0Decide.checkPairV7 5 18 = false := by
  unfold SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 5) (SubA0E0Decide.maskToForb 18) = 66 by decide, p5_18_c1, p5_18_c2, p5_18_c3, p5_18_c4]
  rfl

set_option maxHeartbeats 4000000 in
private lemma p8_3_c1_s0 : SubA0E0Decide.checkEwTree 8 3 1 1 7 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_3_c1_s1 : SubA0E0Decide.checkEwTree 8 3 1 1 7 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_3_c1_s2 : SubA0E0Decide.checkEwTree 8 3 1 1 7 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_3_c1_s3 : SubA0E0Decide.checkEwTree 8 3 1 1 7 384 = false := by decide +kernel

private lemma p8_3_c1 : SubA0E0Decide.checkEwTree 8 3 1 1 9 0 = false := (spl (e' := 256) (by decide) (spl (e' := 128) (by decide) p8_3_c1_s0 p8_3_c1_s1) (spl (e' := 384) (by decide) p8_3_c1_s2 p8_3_c1_s3))

set_option maxHeartbeats 4000000 in
private lemma p8_3_c2_s0 : SubA0E0Decide.checkEwTree 8 3 2 1 7 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_3_c2_s1 : SubA0E0Decide.checkEwTree 8 3 2 1 7 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_3_c2_s2 : SubA0E0Decide.checkEwTree 8 3 2 1 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_3_c2_s3 : SubA0E0Decide.checkEwTree 8 3 2 1 6 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_3_c2_s4 : SubA0E0Decide.checkEwTree 8 3 2 1 5 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_3_c2_s5 : SubA0E0Decide.checkEwTree 8 3 2 1 5 416 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_3_c2_s6 : SubA0E0Decide.checkEwTree 8 3 2 1 5 448 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_3_c2_s7 : SubA0E0Decide.checkEwTree 8 3 2 1 5 480 = false := by decide +kernel

private lemma p8_3_c2 : SubA0E0Decide.checkEwTree 8 3 2 1 9 0 = false := (spl (e' := 256) (by decide) (spl (e' := 128) (by decide) p8_3_c2_s0 p8_3_c2_s1) (spl (e' := 384) (by decide) (spl (e' := 320) (by decide) p8_3_c2_s2 p8_3_c2_s3) (spl (e' := 448) (by decide) (spl (e' := 416) (by decide) p8_3_c2_s4 p8_3_c2_s5) (spl (e' := 480) (by decide) p8_3_c2_s6 p8_3_c2_s7))))

set_option maxHeartbeats 4000000 in
private lemma p8_3_c3 : SubA0E0Decide.checkEwTree 8 3 3 1 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_3_c4 : SubA0E0Decide.checkEwTree 8 3 4 1 9 0 = false := by decide +kernel

private lemma p8_3 : SubA0E0Decide.checkPairV7 8 3 = false := by
  unfold SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 8) (SubA0E0Decide.maskToForb 3) = 1 by decide, p8_3_c1, p8_3_c2, p8_3_c3, p8_3_c4]
  rfl

set_option maxHeartbeats 4000000 in
private lemma p8_11_c1_s0 : SubA0E0Decide.checkEwTree 8 11 1 37 8 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_11_c1_s1 : SubA0E0Decide.checkEwTree 8 11 1 37 8 256 = false := by decide +kernel

private lemma p8_11_c1 : SubA0E0Decide.checkEwTree 8 11 1 37 9 0 = false := (spl (e' := 256) (by decide) p8_11_c1_s0 p8_11_c1_s1)

set_option maxHeartbeats 4000000 in
private lemma p8_11_c2_s0 : SubA0E0Decide.checkEwTree 8 11 2 37 8 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_11_c2_s1 : SubA0E0Decide.checkEwTree 8 11 2 37 7 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_11_c2_s2 : SubA0E0Decide.checkEwTree 8 11 2 37 6 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_11_c2_s3 : SubA0E0Decide.checkEwTree 8 11 2 37 6 448 = false := by decide +kernel

private lemma p8_11_c2 : SubA0E0Decide.checkEwTree 8 11 2 37 9 0 = false := (spl (e' := 256) (by decide) p8_11_c2_s0 (spl (e' := 384) (by decide) p8_11_c2_s1 (spl (e' := 448) (by decide) p8_11_c2_s2 p8_11_c2_s3)))

set_option maxHeartbeats 4000000 in
private lemma p8_11_c3 : SubA0E0Decide.checkEwTree 8 11 3 37 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_11_c4 : SubA0E0Decide.checkEwTree 8 11 4 37 9 0 = false := by decide +kernel

private lemma p8_11 : SubA0E0Decide.checkPairV7 8 11 = false := by
  unfold SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 8) (SubA0E0Decide.maskToForb 11) = 37 by decide, p8_11_c1, p8_11_c2, p8_11_c3, p8_11_c4]
  rfl

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
  exact ⟨p5_9, ⟨p5_18, ⟨p8_3, p8_11⟩⟩⟩
