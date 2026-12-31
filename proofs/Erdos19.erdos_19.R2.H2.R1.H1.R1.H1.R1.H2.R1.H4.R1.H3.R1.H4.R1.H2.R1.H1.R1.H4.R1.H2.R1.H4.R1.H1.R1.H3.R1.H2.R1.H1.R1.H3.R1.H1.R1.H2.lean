import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private lemma p1_10_c1_s0 : SubA0E0Decide.checkEwTree 1 10 1 32 7 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_10_c1_s1 : SubA0E0Decide.checkEwTree 1 10 1 32 7 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_10_c1_s2 : SubA0E0Decide.checkEwTree 1 10 1 32 7 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_10_c1_s3 : SubA0E0Decide.checkEwTree 1 10 1 32 7 384 = false := by decide +kernel

private lemma p1_10_c1 : SubA0E0Decide.checkEwTree 1 10 1 32 9 0 = false := (spl (e' := 256) (by decide) (spl (e' := 128) (by decide) p1_10_c1_s0 p1_10_c1_s1) (spl (e' := 384) (by decide) p1_10_c1_s2 p1_10_c1_s3))

set_option maxHeartbeats 4000000 in
private lemma p1_10_c2_s0 : SubA0E0Decide.checkEwTree 1 10 2 32 7 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_10_c2_s1 : SubA0E0Decide.checkEwTree 1 10 2 32 7 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_10_c2_s2 : SubA0E0Decide.checkEwTree 1 10 2 32 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_10_c2_s3 : SubA0E0Decide.checkEwTree 1 10 2 32 6 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_10_c2_s4 : SubA0E0Decide.checkEwTree 1 10 2 32 6 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_10_c2_s5 : SubA0E0Decide.checkEwTree 1 10 2 32 4 448 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_10_c2_s6 : SubA0E0Decide.checkEwTree 1 10 2 32 4 464 = false := by decide +kernel

private lemma p1_10_c2 : SubA0E0Decide.checkEwTree 1 10 2 32 9 0 = false := (spl (e' := 256) (by decide) (spl (e' := 128) (by decide) p1_10_c2_s0 p1_10_c2_s1) (spl (e' := 384) (by decide) (spl (e' := 320) (by decide) p1_10_c2_s2 p1_10_c2_s3) (spl (e' := 448) (by decide) p1_10_c2_s4 (spl0 (by decide) (spl (e' := 464) (by decide) p1_10_c2_s5 p1_10_c2_s6)))))

set_option maxHeartbeats 4000000 in
private lemma p1_10_c3 : SubA0E0Decide.checkEwTree 1 10 3 32 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_10_c4 : SubA0E0Decide.checkEwTree 1 10 4 32 9 0 = false := by decide +kernel

private lemma p1_10 : SubA0E0Decide.checkPairV7 1 10 = false := by
  unfold SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 1) (SubA0E0Decide.maskToForb 10) = 32 by decide, p1_10_c1, p1_10_c2, p1_10_c3, p1_10_c4]
  rfl

set_option maxHeartbeats 4000000 in
private lemma p1_18_c1_s0 : SubA0E0Decide.checkEwTree 1 18 1 64 7 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_18_c1_s1 : SubA0E0Decide.checkEwTree 1 18 1 64 7 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_18_c1_s2 : SubA0E0Decide.checkEwTree 1 18 1 64 7 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_18_c1_s3 : SubA0E0Decide.checkEwTree 1 18 1 64 7 384 = false := by decide +kernel

private lemma p1_18_c1 : SubA0E0Decide.checkEwTree 1 18 1 64 9 0 = false := (spl (e' := 256) (by decide) (spl (e' := 128) (by decide) p1_18_c1_s0 p1_18_c1_s1) (spl (e' := 384) (by decide) p1_18_c1_s2 p1_18_c1_s3))

set_option maxHeartbeats 4000000 in
private lemma p1_18_c2_s0 : SubA0E0Decide.checkEwTree 1 18 2 64 7 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_18_c2_s1 : SubA0E0Decide.checkEwTree 1 18 2 64 5 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_18_c2_s2 : SubA0E0Decide.checkEwTree 1 18 2 64 4 160 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_18_c2_s3 : SubA0E0Decide.checkEwTree 1 18 2 64 4 176 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_18_c2_s4 : SubA0E0Decide.checkEwTree 1 18 2 64 7 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_18_c2_s5 : SubA0E0Decide.checkEwTree 1 18 2 64 4 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_18_c2_s6 : SubA0E0Decide.checkEwTree 1 18 2 64 4 400 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_18_c2_s7 : SubA0E0Decide.checkEwTree 1 18 2 64 2 416 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_18_c2_s8 : SubA0E0Decide.checkEwTree 1 18 2 64 2 420 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_18_c2_s9 : SubA0E0Decide.checkEwTree 1 18 2 64 2 424 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_18_c2_s10 : SubA0E0Decide.checkEwTree 1 18 2 64 2 428 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_18_c2_s11 : SubA0E0Decide.checkEwTree 1 18 2 64 3 432 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_18_c2_s12 : SubA0E0Decide.checkEwTree 1 18 2 64 3 440 = false := by decide +kernel

private lemma p1_18_c2 : SubA0E0Decide.checkEwTree 1 18 2 64 9 0 = false := (spl (e' := 256) (by decide) (spl (e' := 128) (by decide) p1_18_c2_s0 (spl0 (by decide) (spl (e' := 160) (by decide) p1_18_c2_s1 (spl (e' := 176) (by decide) p1_18_c2_s2 p1_18_c2_s3)))) (spl (e' := 384) (by decide) p1_18_c2_s4 (spl0 (by decide) (spl (e' := 416) (by decide) (spl (e' := 400) (by decide) p1_18_c2_s5 p1_18_c2_s6) (spl (e' := 432) (by decide) (spl (e' := 424) (by decide) (spl (e' := 420) (by decide) p1_18_c2_s7 p1_18_c2_s8) (spl (e' := 428) (by decide) p1_18_c2_s9 p1_18_c2_s10)) (spl (e' := 440) (by decide) p1_18_c2_s11 p1_18_c2_s12))))))

set_option maxHeartbeats 4000000 in
private lemma p1_18_c3 : SubA0E0Decide.checkEwTree 1 18 3 64 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_18_c4 : SubA0E0Decide.checkEwTree 1 18 4 64 9 0 = false := by decide +kernel

private lemma p1_18 : SubA0E0Decide.checkPairV7 1 18 = false := by
  unfold SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 1) (SubA0E0Decide.maskToForb 18) = 64 by decide, p1_18_c1, p1_18_c2, p1_18_c3, p1_18_c4]
  rfl

set_option maxHeartbeats 4000000 in
private lemma p4_3_c1_s0 : SubA0E0Decide.checkEwTree 4 3 1 1 8 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p4_3_c1_s1 : SubA0E0Decide.checkEwTree 4 3 1 1 8 256 = false := by decide +kernel

private lemma p4_3_c1 : SubA0E0Decide.checkEwTree 4 3 1 1 9 0 = false := (spl (e' := 256) (by decide) p4_3_c1_s0 p4_3_c1_s1)

set_option maxHeartbeats 4000000 in
private lemma p4_3_c2_s0 : SubA0E0Decide.checkEwTree 4 3 2 1 7 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p4_3_c2_s1 : SubA0E0Decide.checkEwTree 4 3 2 1 7 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p4_3_c2_s2 : SubA0E0Decide.checkEwTree 4 3 2 1 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p4_3_c2_s3 : SubA0E0Decide.checkEwTree 4 3 2 1 6 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p4_3_c2_s4 : SubA0E0Decide.checkEwTree 4 3 2 1 6 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p4_3_c2_s5 : SubA0E0Decide.checkEwTree 4 3 2 1 5 448 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p4_3_c2_s6 : SubA0E0Decide.checkEwTree 4 3 2 1 3 480 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p4_3_c2_s7 : SubA0E0Decide.checkEwTree 4 3 2 1 3 488 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p4_3_c2_s8 : SubA0E0Decide.checkEwTree 4 3 2 1 4 496 = false := by decide +kernel

private lemma p4_3_c2 : SubA0E0Decide.checkEwTree 4 3 2 1 9 0 = false := (spl (e' := 256) (by decide) (spl (e' := 128) (by decide) p4_3_c2_s0 p4_3_c2_s1) (spl (e' := 384) (by decide) (spl (e' := 320) (by decide) p4_3_c2_s2 p4_3_c2_s3) (spl (e' := 448) (by decide) p4_3_c2_s4 (spl (e' := 480) (by decide) p4_3_c2_s5 (spl (e' := 496) (by decide) (spl (e' := 488) (by decide) p4_3_c2_s6 p4_3_c2_s7) p4_3_c2_s8)))))

set_option maxHeartbeats 4000000 in
private lemma p4_3_c3 : SubA0E0Decide.checkEwTree 4 3 3 1 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p4_3_c4 : SubA0E0Decide.checkEwTree 4 3 4 1 9 0 = false := by decide +kernel

private lemma p4_3 : SubA0E0Decide.checkPairV7 4 3 = false := by
  unfold SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 4) (SubA0E0Decide.maskToForb 3) = 1 by decide, p4_3_c1, p4_3_c2, p4_3_c3, p4_3_c4]
  rfl

set_option maxHeartbeats 4000000 in
private lemma p4_11_c1 : SubA0E0Decide.checkEwTree 4 11 1 37 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p4_11_c2 : SubA0E0Decide.checkEwTree 4 11 2 37 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p4_11_c3 : SubA0E0Decide.checkEwTree 4 11 3 37 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p4_11_c4 : SubA0E0Decide.checkEwTree 4 11 4 37 9 0 = false := by decide +kernel

private lemma p4_11 : SubA0E0Decide.checkPairV7 4 11 = false := by
  unfold SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 4) (SubA0E0Decide.maskToForb 11) = 37 by decide, p4_11_c1, p4_11_c2, p4_11_c3, p4_11_c4]
  rfl

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  exact ⟨p1_10, ⟨p1_18, ⟨p4_3, p4_11⟩⟩⟩
