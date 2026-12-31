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
private lemma c1_lzl : SubA0E0Decide.checkEwTree 12 9 1 132 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_lzr : SubA0E0Decide.checkEwTree 12 9 1 132 6 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_rzl : SubA0E0Decide.checkEwTree 12 9 1 132 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_rzr : SubA0E0Decide.checkEwTree 12 9 1 132 6 320 = false := by decide +kernel

private lemma c1 : SubA0E0Decide.checkEwTree 12 9 1 132 9 0 = false := (spl (by decide) (spl0 (by decide) (spl (by decide) c1_lzl c1_lzr)) (spl0 (by decide) (spl (by decide) c1_rzl c1_rzr)))

set_option maxHeartbeats 4000000 in
private lemma c2_lzl : SubA0E0Decide.checkEwTree 12 9 2 132 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_lzr : SubA0E0Decide.checkEwTree 12 9 2 132 6 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rzl : SubA0E0Decide.checkEwTree 12 9 2 132 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rzr_s0 : SubA0E0Decide.checkEwTree 12 9 2 132 3 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rzr_s1 : SubA0E0Decide.checkEwTree 12 9 2 132 3 328 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rzr_s2 : SubA0E0Decide.checkEwTree 12 9 2 132 4 336 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rzr_s3 : SubA0E0Decide.checkEwTree 12 9 2 132 3 352 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rzr_s4 : SubA0E0Decide.checkEwTree 12 9 2 132 1 360 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rzr_s5 : SubA0E0Decide.checkEwTree 12 9 2 132 1 362 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rzr_s6 : SubA0E0Decide.checkEwTree 12 9 2 132 4 368 = false := by decide +kernel

private lemma c2_rzr : SubA0E0Decide.checkEwTree 12 9 2 132 6 320 = false := (spl (e' := 352) (by decide) (spl (e' := 336) (by decide) (spl (e' := 328) (by decide) c2_rzr_s0 c2_rzr_s1) c2_rzr_s2) (spl (e' := 368) (by decide) (spl (e' := 360) (by decide) c2_rzr_s3 (spl0 (by decide) (spl (e' := 362) (by decide) c2_rzr_s4 c2_rzr_s5))) c2_rzr_s6))

private lemma c2 : SubA0E0Decide.checkEwTree 12 9 2 132 9 0 = false := (spl (by decide) (spl0 (by decide) (spl (by decide) c2_lzl c2_lzr)) (spl0 (by decide) (spl (by decide) c2_rzl c2_rzr)))

set_option maxHeartbeats 4000000 in
private lemma c3_lzl : SubA0E0Decide.checkEwTree 12 9 3 132 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_lzr : SubA0E0Decide.checkEwTree 12 9 3 132 6 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_rzl : SubA0E0Decide.checkEwTree 12 9 3 132 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_rzr : SubA0E0Decide.checkEwTree 12 9 3 132 6 320 = false := by decide +kernel

private lemma c3 : SubA0E0Decide.checkEwTree 12 9 3 132 9 0 = false := (spl (by decide) (spl0 (by decide) (spl (by decide) c3_lzl c3_lzr)) (spl0 (by decide) (spl (by decide) c3_rzl c3_rzr)))

set_option maxHeartbeats 4000000 in
private lemma c4_lzl : SubA0E0Decide.checkEwTree 12 9 4 132 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_lzr : SubA0E0Decide.checkEwTree 12 9 4 132 6 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_rzl : SubA0E0Decide.checkEwTree 12 9 4 132 6 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_rzr : SubA0E0Decide.checkEwTree 12 9 4 132 6 320 = false := by decide +kernel

private lemma c4 : SubA0E0Decide.checkEwTree 12 9 4 132 9 0 = false := (spl (by decide) (spl0 (by decide) (spl (by decide) c4_lzl c4_lzr)) (spl0 (by decide) (spl (by decide) c4_rzl c4_rzr)))

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 12) (SubA0E0Decide.maskToForb 9) = 132 by decide, c1, c2, c3, c4]
  rfl
