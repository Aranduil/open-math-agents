import OMAReductions.R_mo_336352_R2_H1_R1_H2_R1_H2_R1

-- Problem: mo-336352.R2.H1.R1.H2.R1.H2.R1.H1
-- Credit: @parton69
-- Credit: @walterreade for this interval and @strickvl for the divisor criterion.
-- Source: https://mathoverflow.net/questions/336352
-- Source: https://lefttosolve.com/r/175360
-- Earlier numerical checks of the original equation by @AbelCz (note 1565868)
-- and @isaiahadams7 (note 3006441). The pairs below were computed independently.
-- Earlier interval, through 600 (via LTS Wiki):
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/72764806f283f491752f69a57ab088858493e7f5/proofs/mo-336352.R2.H1.R1.H2.R1.H1.lean

namespace OMA.P_mo_336352_R2_H1_R1_H2_R1_H2_R1_H1

-- Each row gives b and a divisor d of (3k)^2+b. The terminal check
-- ensures the rows reach the stated endpoint without a gap.
private def audit (stop : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | k, [] => decide (k = stop)
  | k, p :: ps =>
    decide (0 < p.1 ∧ 0 < p.2 ∧ ((3*k)^2+p.1) % p.2 = 0 ∧
      (p.2+p.1) % (4*p.1-1) = 0) && audit stop (k+1) ps

private def PairAt (i : ℕ) : Prop :=
  ∃ b d : ℕ, 0 < b ∧ 0 < d ∧ d ∣ (3*i)^2+b ∧ (4*b-1) ∣ d+b

private lemma sound (stop : ℕ) (ps : List (ℕ × ℕ)) (k : ℕ)
    (h : audit stop k ps = true) (i : ℕ) (lo : k ≤ i) (hi : i < stop) :
    PairAt i := by
  induction ps generalizing k with
  | nil =>
    simp only [audit, decide_eq_true_eq] at h
    omega
  | cons p ps ih =>
    simp only [audit, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hb,hd,h₁,h₂⟩,rest⟩
    by_cases eq : k = i
    · subst k
      exact ⟨p.1, p.2, hb, hd, Nat.dvd_iff_mod_eq_zero.mpr h₁,
        Nat.dvd_iff_mod_eq_zero.mpr h₂⟩
    · exact ih (k+1) rest (by omega)

private lemma block201 (i : ℕ) (lo : 201 ≤ i) (hi : i < 226) : PairAt i := by
  refine sound 226 [
    (1, 181805), (1, 8957), (1, 185441), (1, 74909), (1, 189113),
    (1, 76385), (1, 192821), (1, 9497), (1, 196565), (5, 396905),
    (1, 200345), (2, 202249), (1, 204161), (1, 82433), (1, 208013),
    (1, 83981), (1, 211901), (4, 21386), (1, 215825), (3, 20743),
    (1, 219785), (1, 8369), (1, 223781), (1, 90317), (1, 227813)] 201 ?_ i lo hi
  decide +kernel

private lemma block226 (i : ℕ) (lo : 226 ≤ i) (hi : i < 251) : PairAt i := by
  refine sound 251 [
    (1, 91937), (1, 231881), (1, 27521), (1, 235985), (2, 25058),
    (1, 240125), (2, 2497), (1, 244301), (1, 98561), (1, 248513),
    (1, 100253), (1, 252761), (4, 10196), (1, 257045), (2, 259201),
    (1, 261365), (3, 25099), (1, 265721), (1, 107165), (1, 270113),
    (1, 108929), (1, 274541), (1, 32561), (1, 279005), (2, 281251)] 226 ?_ i lo hi
  decide +kernel

private lemma block251 (i : ℕ) (lo : 251 ≤ i) (hi : i < 276) : PairAt i := by
  refine sound 276 [
    (1, 283505), (1, 1097), (1, 288041), (1, 116129), (1, 292613),
    (1, 117965), (1, 297221), (1, 3041), (1, 301865), (4, 6836),
    (1, 306545), (1, 36341), (1, 311261), (1, 125453), (1, 316013),
    (1, 127361), (1, 320801), (2, 323209), (1, 325625), (1, 1289),
    (1, 330485), (4, 2561), (1, 335381), (1, 135137), (1, 340313)] 251 ?_ i lo hi
  decide +kernel

private lemma block276 (i : ℕ) (lo : 276 ≤ i) (hi : i < 301) : PairAt i := by
  refine sound 301 [
    (1, 137117), (1, 345281), (2, 347779), (1, 350285), (2, 20753),
    (1, 355325), (1, 42101), (1, 360401), (1, 145181), (1, 365513),
    (1, 147233), (1, 370661), (9, 149301), (1, 375845), (1, 18461),
    (1, 381065), (2, 383689), (1, 386321), (1, 155585), (1, 391613),
    (1, 157709), (1, 396941), (2, 72658), (1, 402305), (4, 10946)] 276 ?_ i lo hi
  decide +kernel

private lemma block301 (i : ℕ) (lo : 301 ≤ i) (hi : i < 326) : PairAt i := by
  refine sound 326 [
    (1, 407705), (2, 43202), (1, 413141), (1, 166349), (1, 418613),
    (1, 168545), (1, 424121), (1, 16109), (1, 429665), (2, 432451),
    (1, 435245), (10, 11378), (1, 440861), (1, 177473), (1, 446513),
    (1, 179741), (1, 452201), (2, 82738), (1, 457925), (2, 460801),
    (1, 463685), (4, 2276), (1, 469481), (1, 188957), (1, 475313)] 301 ?_ i lo hi
  decide +kernel

private lemma block326 (i : ℕ) (lo : 326 ≤ i) (hi : i < 351) : PairAt i := by
  refine sound 351 [
    (1, 191297), (1, 481181), (1, 18269), (1, 487085), (1, 57653),
    (1, 493025), (1, 7241), (1, 499001), (1, 200801), (1, 505013),
    (1, 203213), (1, 511061), (2, 514099), (1, 517145), (1, 10301),
    (1, 523265), (2, 1622), (1, 529421), (1, 213005), (1, 535613),
    (1, 215489), (1, 541841), (1, 4241), (1, 548105), (1, 64853)] 326 ?_ i lo hi
  decide +kernel

private lemma block351 (i : ℕ) (lo : 351 ≤ i) (hi : i < 376) : PairAt i := by
  refine sound 376 [
    (1, 554405), (1, 38453), (1, 560741), (1, 225569), (1, 567113),
    (1, 228125), (1, 573521), (3, 1153479), (1, 579965), (2, 1286),
    (1, 586445), (2, 589699), (1, 592961), (1, 238493), (1, 599513),
    (1, 241121), (1, 606101), (3, 1218819), (1, 612725), (5, 26215),
    (1, 619385), (1, 30377), (1, 626081), (1, 251777), (1, 632813)] 351 ?_ i lo hi
  decide +kernel

private lemma block376 (i : ℕ) (lo : 376 ≤ i) (hi : i < 401) : PairAt i := by
  refine sound 401 [
    (1, 254477), (1, 639581), (3, 6663), (1, 646385), (2, 649801),
    (1, 653225), (2, 6137), (1, 660101), (1, 265421), (1, 667013),
    (1, 268193), (1, 673961), (1, 1277), (1, 680945), (2, 684451),
    (1, 687965), (3, 35461), (1, 695021), (1, 279425), (1, 702113),
    (1, 282269), (1, 709241), (1, 83861), (1, 716405), (2, 17561)] 376 ?_ i lo hi
  decide +kernel

private lemma interval (i : ℕ) (lo : 201 ≤ i) (hi : i < 401) : PairAt i := by
  by_cases h201 : i < 226
  · exact block201 i (by omega) h201
  by_cases h226 : i < 251
  · exact block226 i (by omega) h226
  by_cases h251 : i < 276
  · exact block251 i (by omega) h251
  by_cases h276 : i < 301
  · exact block276 i (by omega) h276
  by_cases h301 : i < 326
  · exact block301 i (by omega) h301
  by_cases h326 : i < 351
  · exact block326 i (by omega) h326
  by_cases h351 : i < 376
  · exact block351 i (by omega) h351
  exact block376 i (by omega) hi

end OMA.P_mo_336352_R2_H1_R1_H2_R1_H2_R1_H1

open OMA.P_mo_336352_R2_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_336352_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi hm noPrime
  obtain ⟨i, rfl⟩ := hm
  obtain ⟨b, d, hb, hd, div, congr⟩ := interval i (by omega) (by omega)
  exact ⟨b, d, hb, hd, fun hp => noPrime b d hb hp div congr, div, congr⟩
