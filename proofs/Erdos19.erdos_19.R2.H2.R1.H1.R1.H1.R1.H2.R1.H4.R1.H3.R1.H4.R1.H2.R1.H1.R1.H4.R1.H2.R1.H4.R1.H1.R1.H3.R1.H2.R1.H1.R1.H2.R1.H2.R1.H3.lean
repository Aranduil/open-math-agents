import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 states the same proposition as OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3,
-- solved in proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.lean (LTS 73867c2). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/73867c286fa9d617ed666cbcf5474850ce08758a/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.lean (via LTS Wiki)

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
private lemma p0_c1_l0 : SubA0E0Decide.checkEwTree 1 9 1 4 4 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l1 : SubA0E0Decide.checkEwTree 1 9 1 4 4 16 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l2 : SubA0E0Decide.checkEwTree 1 9 1 4 4 32 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l3 : SubA0E0Decide.checkEwTree 1 9 1 4 4 48 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l4 : SubA0E0Decide.checkEwTree 1 9 1 4 4 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l5 : SubA0E0Decide.checkEwTree 1 9 1 4 4 80 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l6 : SubA0E0Decide.checkEwTree 1 9 1 4 4 96 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l7 : SubA0E0Decide.checkEwTree 1 9 1 4 4 112 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l8 : SubA0E0Decide.checkEwTree 1 9 1 4 4 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l9 : SubA0E0Decide.checkEwTree 1 9 1 4 4 144 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l10 : SubA0E0Decide.checkEwTree 1 9 1 4 4 160 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l11 : SubA0E0Decide.checkEwTree 1 9 1 4 4 176 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l12 : SubA0E0Decide.checkEwTree 1 9 1 4 4 192 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l13 : SubA0E0Decide.checkEwTree 1 9 1 4 4 208 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l14 : SubA0E0Decide.checkEwTree 1 9 1 4 4 224 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l15 : SubA0E0Decide.checkEwTree 1 9 1 4 4 240 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l16 : SubA0E0Decide.checkEwTree 1 9 1 4 4 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l17 : SubA0E0Decide.checkEwTree 1 9 1 4 4 272 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l18 : SubA0E0Decide.checkEwTree 1 9 1 4 4 288 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l19 : SubA0E0Decide.checkEwTree 1 9 1 4 4 304 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l20 : SubA0E0Decide.checkEwTree 1 9 1 4 4 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l21 : SubA0E0Decide.checkEwTree 1 9 1 4 4 336 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l22 : SubA0E0Decide.checkEwTree 1 9 1 4 4 352 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l23 : SubA0E0Decide.checkEwTree 1 9 1 4 4 368 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l24 : SubA0E0Decide.checkEwTree 1 9 1 4 4 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l25 : SubA0E0Decide.checkEwTree 1 9 1 4 4 400 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l26 : SubA0E0Decide.checkEwTree 1 9 1 4 4 416 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l27 : SubA0E0Decide.checkEwTree 1 9 1 4 4 432 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l28 : SubA0E0Decide.checkEwTree 1 9 1 4 4 448 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l29 : SubA0E0Decide.checkEwTree 1 9 1 4 4 464 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l30 : SubA0E0Decide.checkEwTree 1 9 1 4 4 480 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c1_l31 : SubA0E0Decide.checkEwTree 1 9 1 4 4 496 = false := by decide +kernel

private lemma p0_c1 : SubA0E0Decide.checkEwTree 1 9 1 4 9 0 = false := (spl (by decide) (spl (by decide) (spl (by decide) (spl (by decide) (spl (by decide) p0_c1_l0 p0_c1_l1) (spl (by decide) p0_c1_l2 p0_c1_l3)) (spl (by decide) (spl (by decide) p0_c1_l4 p0_c1_l5) (spl (by decide) p0_c1_l6 p0_c1_l7))) (spl (by decide) (spl (by decide) (spl (by decide) p0_c1_l8 p0_c1_l9) (spl (by decide) p0_c1_l10 p0_c1_l11)) (spl (by decide) (spl (by decide) p0_c1_l12 p0_c1_l13) (spl (by decide) p0_c1_l14 p0_c1_l15)))) (spl (by decide) (spl (by decide) (spl (by decide) (spl (by decide) p0_c1_l16 p0_c1_l17) (spl (by decide) p0_c1_l18 p0_c1_l19)) (spl (by decide) (spl (by decide) p0_c1_l20 p0_c1_l21) (spl (by decide) p0_c1_l22 p0_c1_l23))) (spl (by decide) (spl (by decide) (spl (by decide) p0_c1_l24 p0_c1_l25) (spl (by decide) p0_c1_l26 p0_c1_l27)) (spl (by decide) (spl (by decide) p0_c1_l28 p0_c1_l29) (spl (by decide) p0_c1_l30 p0_c1_l31)))))

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l32 : SubA0E0Decide.checkEwTree 1 9 2 4 4 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l33 : SubA0E0Decide.checkEwTree 1 9 2 4 4 16 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l34 : SubA0E0Decide.checkEwTree 1 9 2 4 4 32 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l35 : SubA0E0Decide.checkEwTree 1 9 2 4 4 48 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l36 : SubA0E0Decide.checkEwTree 1 9 2 4 4 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l37 : SubA0E0Decide.checkEwTree 1 9 2 4 4 80 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l38 : SubA0E0Decide.checkEwTree 1 9 2 4 4 96 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l39 : SubA0E0Decide.checkEwTree 1 9 2 4 4 112 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l40 : SubA0E0Decide.checkEwTree 1 9 2 4 4 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l41 : SubA0E0Decide.checkEwTree 1 9 2 4 4 144 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l42 : SubA0E0Decide.checkEwTree 1 9 2 4 4 160 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l43 : SubA0E0Decide.checkEwTree 1 9 2 4 4 176 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l44 : SubA0E0Decide.checkEwTree 1 9 2 4 4 192 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l45 : SubA0E0Decide.checkEwTree 1 9 2 4 4 208 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l46 : SubA0E0Decide.checkEwTree 1 9 2 4 4 224 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l47 : SubA0E0Decide.checkEwTree 1 9 2 4 4 240 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l48 : SubA0E0Decide.checkEwTree 1 9 2 4 4 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l49 : SubA0E0Decide.checkEwTree 1 9 2 4 4 272 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l50 : SubA0E0Decide.checkEwTree 1 9 2 4 4 288 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l51 : SubA0E0Decide.checkEwTree 1 9 2 4 4 304 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l52 : SubA0E0Decide.checkEwTree 1 9 2 4 4 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l53 : SubA0E0Decide.checkEwTree 1 9 2 4 4 336 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l54 : SubA0E0Decide.checkEwTree 1 9 2 4 4 352 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l55 : SubA0E0Decide.checkEwTree 1 9 2 4 4 368 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l56 : SubA0E0Decide.checkEwTree 1 9 2 4 4 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l57 : SubA0E0Decide.checkEwTree 1 9 2 4 4 400 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l58 : SubA0E0Decide.checkEwTree 1 9 2 4 4 416 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l59 : SubA0E0Decide.checkEwTree 1 9 2 4 4 432 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l60 : SubA0E0Decide.checkEwTree 1 9 2 4 4 448 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l61 : SubA0E0Decide.checkEwTree 1 9 2 4 4 464 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l62 : SubA0E0Decide.checkEwTree 1 9 2 4 4 480 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c2_l63 : SubA0E0Decide.checkEwTree 1 9 2 4 4 496 = false := by decide +kernel

private lemma p0_c2 : SubA0E0Decide.checkEwTree 1 9 2 4 9 0 = false := (spl (by decide) (spl (by decide) (spl (by decide) (spl (by decide) (spl (by decide) p0_c2_l32 p0_c2_l33) (spl (by decide) p0_c2_l34 p0_c2_l35)) (spl (by decide) (spl (by decide) p0_c2_l36 p0_c2_l37) (spl (by decide) p0_c2_l38 p0_c2_l39))) (spl (by decide) (spl (by decide) (spl (by decide) p0_c2_l40 p0_c2_l41) (spl (by decide) p0_c2_l42 p0_c2_l43)) (spl (by decide) (spl (by decide) p0_c2_l44 p0_c2_l45) (spl (by decide) p0_c2_l46 p0_c2_l47)))) (spl (by decide) (spl (by decide) (spl (by decide) (spl (by decide) p0_c2_l48 p0_c2_l49) (spl (by decide) p0_c2_l50 p0_c2_l51)) (spl (by decide) (spl (by decide) p0_c2_l52 p0_c2_l53) (spl (by decide) p0_c2_l54 p0_c2_l55))) (spl (by decide) (spl (by decide) (spl (by decide) p0_c2_l56 p0_c2_l57) (spl (by decide) p0_c2_l58 p0_c2_l59)) (spl (by decide) (spl (by decide) p0_c2_l60 p0_c2_l61) (spl (by decide) p0_c2_l62 p0_c2_l63)))))

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l64 : SubA0E0Decide.checkEwTree 1 9 3 4 4 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l65 : SubA0E0Decide.checkEwTree 1 9 3 4 4 16 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l66 : SubA0E0Decide.checkEwTree 1 9 3 4 4 32 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l67 : SubA0E0Decide.checkEwTree 1 9 3 4 4 48 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l68 : SubA0E0Decide.checkEwTree 1 9 3 4 4 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l69 : SubA0E0Decide.checkEwTree 1 9 3 4 4 80 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l70 : SubA0E0Decide.checkEwTree 1 9 3 4 4 96 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l71 : SubA0E0Decide.checkEwTree 1 9 3 4 4 112 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l72 : SubA0E0Decide.checkEwTree 1 9 3 4 4 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l73 : SubA0E0Decide.checkEwTree 1 9 3 4 4 144 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l74 : SubA0E0Decide.checkEwTree 1 9 3 4 4 160 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l75 : SubA0E0Decide.checkEwTree 1 9 3 4 4 176 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l76 : SubA0E0Decide.checkEwTree 1 9 3 4 4 192 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l77 : SubA0E0Decide.checkEwTree 1 9 3 4 4 208 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l78 : SubA0E0Decide.checkEwTree 1 9 3 4 4 224 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l79 : SubA0E0Decide.checkEwTree 1 9 3 4 4 240 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l80 : SubA0E0Decide.checkEwTree 1 9 3 4 4 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l81 : SubA0E0Decide.checkEwTree 1 9 3 4 4 272 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l82 : SubA0E0Decide.checkEwTree 1 9 3 4 4 288 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l83 : SubA0E0Decide.checkEwTree 1 9 3 4 4 304 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l84 : SubA0E0Decide.checkEwTree 1 9 3 4 4 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l85 : SubA0E0Decide.checkEwTree 1 9 3 4 4 336 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l86 : SubA0E0Decide.checkEwTree 1 9 3 4 4 352 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l87 : SubA0E0Decide.checkEwTree 1 9 3 4 4 368 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l88 : SubA0E0Decide.checkEwTree 1 9 3 4 4 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l89 : SubA0E0Decide.checkEwTree 1 9 3 4 4 400 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l90 : SubA0E0Decide.checkEwTree 1 9 3 4 4 416 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l91 : SubA0E0Decide.checkEwTree 1 9 3 4 4 432 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l92 : SubA0E0Decide.checkEwTree 1 9 3 4 4 448 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l93 : SubA0E0Decide.checkEwTree 1 9 3 4 4 464 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l94 : SubA0E0Decide.checkEwTree 1 9 3 4 4 480 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c3_l95 : SubA0E0Decide.checkEwTree 1 9 3 4 4 496 = false := by decide +kernel

private lemma p0_c3 : SubA0E0Decide.checkEwTree 1 9 3 4 9 0 = false := (spl (by decide) (spl (by decide) (spl (by decide) (spl (by decide) (spl (by decide) p0_c3_l64 p0_c3_l65) (spl (by decide) p0_c3_l66 p0_c3_l67)) (spl (by decide) (spl (by decide) p0_c3_l68 p0_c3_l69) (spl (by decide) p0_c3_l70 p0_c3_l71))) (spl (by decide) (spl (by decide) (spl (by decide) p0_c3_l72 p0_c3_l73) (spl (by decide) p0_c3_l74 p0_c3_l75)) (spl (by decide) (spl (by decide) p0_c3_l76 p0_c3_l77) (spl (by decide) p0_c3_l78 p0_c3_l79)))) (spl (by decide) (spl (by decide) (spl (by decide) (spl (by decide) p0_c3_l80 p0_c3_l81) (spl (by decide) p0_c3_l82 p0_c3_l83)) (spl (by decide) (spl (by decide) p0_c3_l84 p0_c3_l85) (spl (by decide) p0_c3_l86 p0_c3_l87))) (spl (by decide) (spl (by decide) (spl (by decide) p0_c3_l88 p0_c3_l89) (spl (by decide) p0_c3_l90 p0_c3_l91)) (spl (by decide) (spl (by decide) p0_c3_l92 p0_c3_l93) (spl (by decide) p0_c3_l94 p0_c3_l95)))))

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l96 : SubA0E0Decide.checkEwTree 1 9 4 4 4 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l97 : SubA0E0Decide.checkEwTree 1 9 4 4 4 16 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l98 : SubA0E0Decide.checkEwTree 1 9 4 4 4 32 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l99 : SubA0E0Decide.checkEwTree 1 9 4 4 4 48 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l100 : SubA0E0Decide.checkEwTree 1 9 4 4 4 64 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l101 : SubA0E0Decide.checkEwTree 1 9 4 4 4 80 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l102 : SubA0E0Decide.checkEwTree 1 9 4 4 4 96 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l103 : SubA0E0Decide.checkEwTree 1 9 4 4 4 112 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l104 : SubA0E0Decide.checkEwTree 1 9 4 4 4 128 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l105 : SubA0E0Decide.checkEwTree 1 9 4 4 4 144 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l106 : SubA0E0Decide.checkEwTree 1 9 4 4 4 160 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l107 : SubA0E0Decide.checkEwTree 1 9 4 4 4 176 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l108 : SubA0E0Decide.checkEwTree 1 9 4 4 4 192 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l109 : SubA0E0Decide.checkEwTree 1 9 4 4 4 208 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l110 : SubA0E0Decide.checkEwTree 1 9 4 4 4 224 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l111 : SubA0E0Decide.checkEwTree 1 9 4 4 4 240 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l112 : SubA0E0Decide.checkEwTree 1 9 4 4 4 256 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l113 : SubA0E0Decide.checkEwTree 1 9 4 4 4 272 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l114 : SubA0E0Decide.checkEwTree 1 9 4 4 4 288 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l115 : SubA0E0Decide.checkEwTree 1 9 4 4 4 304 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l116 : SubA0E0Decide.checkEwTree 1 9 4 4 4 320 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l117 : SubA0E0Decide.checkEwTree 1 9 4 4 4 336 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l118 : SubA0E0Decide.checkEwTree 1 9 4 4 4 352 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l119 : SubA0E0Decide.checkEwTree 1 9 4 4 4 368 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l120 : SubA0E0Decide.checkEwTree 1 9 4 4 4 384 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l121 : SubA0E0Decide.checkEwTree 1 9 4 4 4 400 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l122 : SubA0E0Decide.checkEwTree 1 9 4 4 4 416 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l123 : SubA0E0Decide.checkEwTree 1 9 4 4 4 432 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l124 : SubA0E0Decide.checkEwTree 1 9 4 4 4 448 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l125 : SubA0E0Decide.checkEwTree 1 9 4 4 4 464 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l126 : SubA0E0Decide.checkEwTree 1 9 4 4 4 480 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma p0_c4_l127 : SubA0E0Decide.checkEwTree 1 9 4 4 4 496 = false := by decide +kernel

private lemma p0_c4 : SubA0E0Decide.checkEwTree 1 9 4 4 9 0 = false := (spl (by decide) (spl (by decide) (spl (by decide) (spl (by decide) (spl (by decide) p0_c4_l96 p0_c4_l97) (spl (by decide) p0_c4_l98 p0_c4_l99)) (spl (by decide) (spl (by decide) p0_c4_l100 p0_c4_l101) (spl (by decide) p0_c4_l102 p0_c4_l103))) (spl (by decide) (spl (by decide) (spl (by decide) p0_c4_l104 p0_c4_l105) (spl (by decide) p0_c4_l106 p0_c4_l107)) (spl (by decide) (spl (by decide) p0_c4_l108 p0_c4_l109) (spl (by decide) p0_c4_l110 p0_c4_l111)))) (spl (by decide) (spl (by decide) (spl (by decide) (spl (by decide) p0_c4_l112 p0_c4_l113) (spl (by decide) p0_c4_l114 p0_c4_l115)) (spl (by decide) (spl (by decide) p0_c4_l116 p0_c4_l117) (spl (by decide) p0_c4_l118 p0_c4_l119))) (spl (by decide) (spl (by decide) (spl (by decide) p0_c4_l120 p0_c4_l121) (spl (by decide) p0_c4_l122 p0_c4_l123)) (spl (by decide) (spl (by decide) p0_c4_l124 p0_c4_l125) (spl (by decide) p0_c4_l126 p0_c4_l127)))))

private lemma pair_0 : SubA0E0Decide.checkPairV7 1 9 = false := by
  unfold SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 1) (SubA0E0Decide.maskToForb 9) = 4 by decide, p0_c1, p0_c2, p0_c3, p0_c4]
  rfl

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3
  exact pair_0
