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
private lemma c1_lzz : SubA0E0Decide.checkEwTree 12 18 1 192 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c1_rzz : SubA0E0Decide.checkEwTree 12 18 1 192 6 256 = false := by decide +kernel

private lemma c1 : SubA0E0Decide.checkEwTree 12 18 1 192 9 0 = false := (spl (by decide) (spl0 (by decide) (spl0 (by decide) c1_lzz)) (spl0 (by decide) (spl0 (by decide) c1_rzz)))

set_option maxHeartbeats 4000000 in
private lemma c2_lzz : SubA0E0Decide.checkEwTree 12 18 2 192 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2_rzz : SubA0E0Decide.checkEwTree 12 18 2 192 6 256 = false := by decide +kernel

private lemma c2 : SubA0E0Decide.checkEwTree 12 18 2 192 9 0 = false := (spl (by decide) (spl0 (by decide) (spl0 (by decide) c2_lzz)) (spl0 (by decide) (spl0 (by decide) c2_rzz)))

set_option maxHeartbeats 4000000 in
private lemma c3_lzz : SubA0E0Decide.checkEwTree 12 18 3 192 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3_rzz : SubA0E0Decide.checkEwTree 12 18 3 192 6 256 = false := by decide +kernel

private lemma c3 : SubA0E0Decide.checkEwTree 12 18 3 192 9 0 = false := (spl (by decide) (spl0 (by decide) (spl0 (by decide) c3_lzz)) (spl0 (by decide) (spl0 (by decide) c3_rzz)))

set_option maxHeartbeats 4000000 in
private lemma c4_lzz : SubA0E0Decide.checkEwTree 12 18 4 192 6 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4_rzz : SubA0E0Decide.checkEwTree 12 18 4 192 6 256 = false := by decide +kernel

private lemma c4 : SubA0E0Decide.checkEwTree 12 18 4 192 9 0 = false := (spl (by decide) (spl0 (by decide) (spl0 (by decide) c4_lzz)) (spl0 (by decide) (spl0 (by decide) c4_rzz)))

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 12) (SubA0E0Decide.maskToForb 18) = 192 by decide, c1, c2, c3, c4]
  rfl
