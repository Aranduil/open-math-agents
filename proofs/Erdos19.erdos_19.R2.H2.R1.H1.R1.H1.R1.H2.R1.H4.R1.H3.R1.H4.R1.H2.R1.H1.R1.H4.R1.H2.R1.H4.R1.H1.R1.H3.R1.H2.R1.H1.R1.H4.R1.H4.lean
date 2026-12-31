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
private lemma p8_19_c1 : SubA0E0Decide.checkEwTree 8 19 1 73 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_19_c2_s0 : SubA0E0Decide.checkEwTree 8 19 2 73 8 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_19_c2_s1 : SubA0E0Decide.checkEwTree 8 19 2 73 8 256 = false := by decide +kernel

private lemma p8_19_c2 : SubA0E0Decide.checkEwTree 8 19 2 73 9 0 = false := (spl (e' := 256) (by decide) p8_19_c2_s0 p8_19_c2_s1)

set_option maxHeartbeats 4000000 in
private lemma p8_19_c3 : SubA0E0Decide.checkEwTree 8 19 3 73 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p8_19_c4 : SubA0E0Decide.checkEwTree 8 19 4 73 9 0 = false := by decide +kernel

private lemma p8_19 : SubA0E0Decide.checkPairV7 8 19 = false := by
  unfold SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 8) (SubA0E0Decide.maskToForb 19) = 73 by decide, p8_19_c1, p8_19_c2, p8_19_c3, p8_19_c4]
  rfl

set_option maxHeartbeats 4000000 in
private lemma p9_18_c1_s0 : SubA0E0Decide.checkEwTree 9 18 1 68 7 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p9_18_c1_s1 : SubA0E0Decide.checkEwTree 9 18 1 68 7 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p9_18_c1_s2 : SubA0E0Decide.checkEwTree 9 18 1 68 7 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p9_18_c1_s3 : SubA0E0Decide.checkEwTree 9 18 1 68 7 384 = false := by decide +kernel

private lemma p9_18_c1 : SubA0E0Decide.checkEwTree 9 18 1 68 9 0 = false := (spl (e' := 256) (by decide) (spl (e' := 128) (by decide) p9_18_c1_s0 p9_18_c1_s1) (spl (e' := 384) (by decide) p9_18_c1_s2 p9_18_c1_s3))

set_option maxHeartbeats 4000000 in
private lemma p9_18_c2_s0 : SubA0E0Decide.checkEwTree 9 18 2 68 7 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p9_18_c2_s1 : SubA0E0Decide.checkEwTree 9 18 2 68 5 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p9_18_c2_s2 : SubA0E0Decide.checkEwTree 9 18 2 68 5 160 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p9_18_c2_s3 : SubA0E0Decide.checkEwTree 9 18 2 68 5 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p9_18_c2_s4 : SubA0E0Decide.checkEwTree 9 18 2 68 5 288 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p9_18_c2_s5 : SubA0E0Decide.checkEwTree 9 18 2 68 4 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p9_18_c2_s6 : SubA0E0Decide.checkEwTree 9 18 2 68 4 400 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p9_18_c2_s7 : SubA0E0Decide.checkEwTree 9 18 2 68 5 416 = false := by decide +kernel

private lemma p9_18_c2 : SubA0E0Decide.checkEwTree 9 18 2 68 9 0 = false := (spl (e' := 256) (by decide) (spl (e' := 128) (by decide) p9_18_c2_s0 (spl0 (by decide) (spl (e' := 160) (by decide) p9_18_c2_s1 p9_18_c2_s2))) (spl (e' := 384) (by decide) (spl0 (by decide) (spl (e' := 288) (by decide) p9_18_c2_s3 p9_18_c2_s4)) (spl0 (by decide) (spl (e' := 416) (by decide) (spl (e' := 400) (by decide) p9_18_c2_s5 p9_18_c2_s6) p9_18_c2_s7))))

set_option maxHeartbeats 4000000 in
private lemma p9_18_c3 : SubA0E0Decide.checkEwTree 9 18 3 68 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p9_18_c4 : SubA0E0Decide.checkEwTree 9 18 4 68 9 0 = false := by decide +kernel

private lemma p9_18 : SubA0E0Decide.checkPairV7 9 18 = false := by
  unfold SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 9) (SubA0E0Decide.maskToForb 18) = 68 by decide, p9_18_c1, p9_18_c2, p9_18_c3, p9_18_c4]
  rfl

set_option maxHeartbeats 4000000 in
private lemma p12_10_c1_s0 : SubA0E0Decide.checkEwTree 12 10 1 160 8 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p12_10_c1_s1 : SubA0E0Decide.checkEwTree 12 10 1 160 8 256 = false := by decide +kernel

private lemma p12_10_c1 : SubA0E0Decide.checkEwTree 12 10 1 160 9 0 = false := (spl (e' := 256) (by decide) p12_10_c1_s0 p12_10_c1_s1)

set_option maxHeartbeats 4000000 in
private lemma p12_10_c2_s0 : SubA0E0Decide.checkEwTree 12 10 2 160 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p12_10_c2_s1 : SubA0E0Decide.checkEwTree 12 10 2 160 3 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p12_10_c2_s2 : SubA0E0Decide.checkEwTree 12 10 2 160 3 72 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p12_10_c2_s3 : SubA0E0Decide.checkEwTree 12 10 2 160 4 80 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p12_10_c2_s4 : SubA0E0Decide.checkEwTree 12 10 2 160 4 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p12_10_c2_s5 : SubA0E0Decide.checkEwTree 12 10 2 160 4 272 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p12_10_c2_s6 : SubA0E0Decide.checkEwTree 12 10 2 160 3 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p12_10_c2_s7 : SubA0E0Decide.checkEwTree 12 10 2 160 1 328 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p12_10_c2_s8 : SubA0E0Decide.checkEwTree 12 10 2 160 1 330 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p12_10_c2_s9 : SubA0E0Decide.checkEwTree 12 10 2 160 2 332 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p12_10_c2_s10 : SubA0E0Decide.checkEwTree 12 10 2 160 4 336 = false := by decide +kernel

private lemma p12_10_c2 : SubA0E0Decide.checkEwTree 12 10 2 160 9 0 = false := (spl (e' := 256) (by decide) (spl0 (by decide) (spl (e' := 64) (by decide) p12_10_c2_s0 (spl0 (by decide) (spl (e' := 80) (by decide) (spl (e' := 72) (by decide) p12_10_c2_s1 p12_10_c2_s2) p12_10_c2_s3)))) (spl0 (by decide) (spl (e' := 320) (by decide) (spl0 (by decide) (spl (e' := 272) (by decide) p12_10_c2_s4 p12_10_c2_s5)) (spl0 (by decide) (spl (e' := 336) (by decide) (spl (e' := 328) (by decide) p12_10_c2_s6 (spl (e' := 332) (by decide) (spl (e' := 330) (by decide) p12_10_c2_s7 p12_10_c2_s8) p12_10_c2_s9)) p12_10_c2_s10)))))

set_option maxHeartbeats 4000000 in
private lemma p12_10_c3 : SubA0E0Decide.checkEwTree 12 10 3 160 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p12_10_c4 : SubA0E0Decide.checkEwTree 12 10 4 160 9 0 = false := by decide +kernel

private lemma p12_10 : SubA0E0Decide.checkPairV7 12 10 = false := by
  unfold SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 12) (SubA0E0Decide.maskToForb 10) = 160 by decide, p12_10_c1, p12_10_c2, p12_10_c3, p12_10_c4]
  rfl

set_option maxHeartbeats 4000000 in
private lemma p12_19_c1 : SubA0E0Decide.checkEwTree 12 19 1 201 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p12_19_c2 : SubA0E0Decide.checkEwTree 12 19 2 201 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p12_19_c3 : SubA0E0Decide.checkEwTree 12 19 3 201 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p12_19_c4 : SubA0E0Decide.checkEwTree 12 19 4 201 9 0 = false := by decide +kernel

private lemma p12_19 : SubA0E0Decide.checkPairV7 12 19 = false := by
  unfold SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 12) (SubA0E0Decide.maskToForb 19) = 201 by decide, p12_19_c1, p12_19_c2, p12_19_c3, p12_19_c4]
  rfl

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4 := by
  exact ⟨p8_19, ⟨p9_18, ⟨p12_10, p12_19⟩⟩⟩
