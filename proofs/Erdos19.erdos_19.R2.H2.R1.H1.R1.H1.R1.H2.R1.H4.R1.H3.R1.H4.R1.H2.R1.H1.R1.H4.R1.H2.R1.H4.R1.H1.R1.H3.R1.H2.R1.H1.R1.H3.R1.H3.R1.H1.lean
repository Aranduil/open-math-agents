import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private lemma p0_2_c1_s0 : SubA0E0Decide.checkEwTree 0 2 1 0 8 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_2_c1_s1 : SubA0E0Decide.checkEwTree 0 2 1 0 8 256 = false := by decide +kernel

private lemma p0_2_c1 : SubA0E0Decide.checkEwTree 0 2 1 0 9 0 = false := (spl (e' := 256) (by decide) p0_2_c1_s0 p0_2_c1_s1)

set_option maxHeartbeats 4000000 in
private lemma p0_2_c2_s0 : SubA0E0Decide.checkEwTree 0 2 2 0 8 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_2_c2_s1 : SubA0E0Decide.checkEwTree 0 2 2 0 7 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_2_c2_s2 : SubA0E0Decide.checkEwTree 0 2 2 0 7 384 = false := by decide +kernel

private lemma p0_2_c2 : SubA0E0Decide.checkEwTree 0 2 2 0 9 0 = false := (spl (e' := 256) (by decide) p0_2_c2_s0 (spl (e' := 384) (by decide) p0_2_c2_s1 p0_2_c2_s2))

set_option maxHeartbeats 4000000 in
private lemma p0_2_c3 : SubA0E0Decide.checkEwTree 0 2 3 0 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_2_c4 : SubA0E0Decide.checkEwTree 0 2 4 0 9 0 = false := by decide +kernel

private lemma p0_2 : SubA0E0Decide.checkPairV7 0 2 = false := by
  unfold SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 0) (SubA0E0Decide.maskToForb 2) = 0 by decide, p0_2_c1, p0_2_c2, p0_2_c3, p0_2_c4]
  rfl

set_option maxHeartbeats 4000000 in
private lemma p0_10_c1_s0 : SubA0E0Decide.checkEwTree 0 10 1 32 8 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_10_c1_s1 : SubA0E0Decide.checkEwTree 0 10 1 32 8 256 = false := by decide +kernel

private lemma p0_10_c1 : SubA0E0Decide.checkEwTree 0 10 1 32 9 0 = false := (spl (e' := 256) (by decide) p0_10_c1_s0 p0_10_c1_s1)

set_option maxHeartbeats 4000000 in
private lemma p0_10_c2_s0 : SubA0E0Decide.checkEwTree 0 10 2 32 8 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_10_c2_s1 : SubA0E0Decide.checkEwTree 0 10 2 32 7 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_10_c2_s2 : SubA0E0Decide.checkEwTree 0 10 2 32 7 384 = false := by decide +kernel

private lemma p0_10_c2 : SubA0E0Decide.checkEwTree 0 10 2 32 9 0 = false := (spl (e' := 256) (by decide) p0_10_c2_s0 (spl (e' := 384) (by decide) p0_10_c2_s1 p0_10_c2_s2))

set_option maxHeartbeats 4000000 in
private lemma p0_10_c3 : SubA0E0Decide.checkEwTree 0 10 3 32 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_10_c4 : SubA0E0Decide.checkEwTree 0 10 4 32 9 0 = false := by decide +kernel

private lemma p0_10 : SubA0E0Decide.checkPairV7 0 10 = false := by
  unfold SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 0) (SubA0E0Decide.maskToForb 10) = 32 by decide, p0_10_c1, p0_10_c2, p0_10_c3, p0_10_c4]
  rfl

set_option maxHeartbeats 4000000 in
private lemma p0_18_c1_s0 : SubA0E0Decide.checkEwTree 0 18 1 64 8 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_18_c1_s1 : SubA0E0Decide.checkEwTree 0 18 1 64 8 256 = false := by decide +kernel

private lemma p0_18_c1 : SubA0E0Decide.checkEwTree 0 18 1 64 9 0 = false := (spl (e' := 256) (by decide) p0_18_c1_s0 p0_18_c1_s1)

set_option maxHeartbeats 4000000 in
private lemma p0_18_c2_s0 : SubA0E0Decide.checkEwTree 0 18 2 64 8 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_18_c2_s1 : SubA0E0Decide.checkEwTree 0 18 2 64 7 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_18_c2_s2 : SubA0E0Decide.checkEwTree 0 18 2 64 7 384 = false := by decide +kernel

private lemma p0_18_c2 : SubA0E0Decide.checkEwTree 0 18 2 64 9 0 = false := (spl (e' := 256) (by decide) p0_18_c2_s0 (spl (e' := 384) (by decide) p0_18_c2_s1 p0_18_c2_s2))

set_option maxHeartbeats 4000000 in
private lemma p0_18_c3 : SubA0E0Decide.checkEwTree 0 18 3 64 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_18_c4 : SubA0E0Decide.checkEwTree 0 18 4 64 9 0 = false := by decide +kernel

private lemma p0_18 : SubA0E0Decide.checkPairV7 0 18 = false := by
  unfold SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 0) (SubA0E0Decide.maskToForb 18) = 64 by decide, p0_18_c1, p0_18_c2, p0_18_c3, p0_18_c4]
  rfl

set_option maxHeartbeats 4000000 in
private lemma p1_3_c1_s0 : SubA0E0Decide.checkEwTree 1 3 1 1 7 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c1_s1 : SubA0E0Decide.checkEwTree 1 3 1 1 7 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c1_s2 : SubA0E0Decide.checkEwTree 1 3 1 1 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c1_s3 : SubA0E0Decide.checkEwTree 1 3 1 1 6 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c1_s4 : SubA0E0Decide.checkEwTree 1 3 1 1 7 384 = false := by decide +kernel

private lemma p1_3_c1 : SubA0E0Decide.checkEwTree 1 3 1 1 9 0 = false := (spl (e' := 256) (by decide) (spl (e' := 128) (by decide) p1_3_c1_s0 p1_3_c1_s1) (spl (e' := 384) (by decide) (spl (e' := 320) (by decide) p1_3_c1_s2 p1_3_c1_s3) p1_3_c1_s4))

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s0 : SubA0E0Decide.checkEwTree 1 3 2 1 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s1 : SubA0E0Decide.checkEwTree 1 3 2 1 5 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s2 : SubA0E0Decide.checkEwTree 1 3 2 1 5 96 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s3 : SubA0E0Decide.checkEwTree 1 3 2 1 5 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s4 : SubA0E0Decide.checkEwTree 1 3 2 1 4 160 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s5 : SubA0E0Decide.checkEwTree 1 3 2 1 4 176 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s6 : SubA0E0Decide.checkEwTree 1 3 2 1 5 192 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s7 : SubA0E0Decide.checkEwTree 1 3 2 1 4 224 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s8 : SubA0E0Decide.checkEwTree 1 3 2 1 4 240 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s9 : SubA0E0Decide.checkEwTree 1 3 2 1 5 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s10 : SubA0E0Decide.checkEwTree 1 3 2 1 5 288 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s11 : SubA0E0Decide.checkEwTree 1 3 2 1 5 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s12 : SubA0E0Decide.checkEwTree 1 3 2 1 4 352 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s13 : SubA0E0Decide.checkEwTree 1 3 2 1 4 368 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s14 : SubA0E0Decide.checkEwTree 1 3 2 1 5 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s15 : SubA0E0Decide.checkEwTree 1 3 2 1 4 416 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s16 : SubA0E0Decide.checkEwTree 1 3 2 1 4 432 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s17 : SubA0E0Decide.checkEwTree 1 3 2 1 3 448 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s18 : SubA0E0Decide.checkEwTree 1 3 2 1 3 456 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s19 : SubA0E0Decide.checkEwTree 1 3 2 1 4 464 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s20 : SubA0E0Decide.checkEwTree 1 3 2 1 3 480 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s21 : SubA0E0Decide.checkEwTree 1 3 2 1 3 488 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c2_s22 : SubA0E0Decide.checkEwTree 1 3 2 1 4 496 = false := by decide +kernel

private lemma p1_3_c2 : SubA0E0Decide.checkEwTree 1 3 2 1 9 0 = false := (spl (e' := 256) (by decide) (spl (e' := 128) (by decide) (spl (e' := 64) (by decide) p1_3_c2_s0 (spl (e' := 96) (by decide) p1_3_c2_s1 p1_3_c2_s2)) (spl (e' := 192) (by decide) (spl (e' := 160) (by decide) p1_3_c2_s3 (spl (e' := 176) (by decide) p1_3_c2_s4 p1_3_c2_s5)) (spl (e' := 224) (by decide) p1_3_c2_s6 (spl (e' := 240) (by decide) p1_3_c2_s7 p1_3_c2_s8)))) (spl (e' := 384) (by decide) (spl (e' := 320) (by decide) (spl (e' := 288) (by decide) p1_3_c2_s9 p1_3_c2_s10) (spl (e' := 352) (by decide) p1_3_c2_s11 (spl (e' := 368) (by decide) p1_3_c2_s12 p1_3_c2_s13))) (spl (e' := 448) (by decide) (spl (e' := 416) (by decide) p1_3_c2_s14 (spl (e' := 432) (by decide) p1_3_c2_s15 p1_3_c2_s16)) (spl (e' := 480) (by decide) (spl (e' := 464) (by decide) (spl (e' := 456) (by decide) p1_3_c2_s17 p1_3_c2_s18) p1_3_c2_s19) (spl (e' := 496) (by decide) (spl (e' := 488) (by decide) p1_3_c2_s20 p1_3_c2_s21) p1_3_c2_s22)))))

set_option maxHeartbeats 4000000 in
private lemma p1_3_c3 : SubA0E0Decide.checkEwTree 1 3 3 1 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p1_3_c4 : SubA0E0Decide.checkEwTree 1 3 4 1 9 0 = false := by decide +kernel

private lemma p1_3 : SubA0E0Decide.checkPairV7 1 3 = false := by
  unfold SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 1) (SubA0E0Decide.maskToForb 3) = 1 by decide, p1_3_c1, p1_3_c2, p1_3_c3, p1_3_c4]
  rfl

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  exact ⟨p0_2, ⟨p0_10, ⟨p0_18, p1_3⟩⟩⟩
