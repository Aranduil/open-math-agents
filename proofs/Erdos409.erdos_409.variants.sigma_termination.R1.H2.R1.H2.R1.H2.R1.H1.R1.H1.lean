import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @walterreade (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ef35be8977476aff8d34c10b436c5785d4622acf/reductions/Erdos409.erdos_409.variants.sigma_termination.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean
-- Source: https://lefttosolve.com/r/178971#reductions/Erdos409.erdos_409.variants.sigma_termination.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean

namespace SigmaOrbit409

open ArithmeticFunction

-- A certificate for the sum of divisors, assembled from the prime powers of n.
private def Total (n s : ℕ) := sigma 1 n = s

private def geometric (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => geometric p i + p ^ (i + 1)

private theorem pp {p : ℕ} (hp : Nat.Prime p) (i : ℕ) :
    Total (p ^ i) (geometric p i) := by
  unfold Total
  rw [sigma_one_apply_prime_pow hp]
  induction i with
  | zero => simp [geometric]
  | succ i ih => rw [Finset.sum_range_succ, ih, geometric]

private theorem join {m n a b : ℕ} (hm : Total m a) (hn : Total n b) (hc : m.Coprime n) :
    Total (m * n) (a * b) := by
  unfold Total at *
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, hm, hn]

private def advance (n : ℕ) := (∑ d ∈ n.divisors, d) - 1

private def Bounded (n : ℕ) : Prop := ∀ i : ℕ, advance^[i] n ≤ 4017599

private theorem step (n m : ℕ) {x s : ℕ} (hs : Total x s) (hx : x = n) (he : s - 1 = m)
    (hn : n ≤ 4017599) (next : Bounded m) : Bounded n := by
  rw [hx] at hs
  have ha : advance n = m := by
    unfold advance
    rw [← sigma_one_apply, show sigma 1 n = s from hs, he]
  rintro (_ | i)
  · exact hn
  · rw [Function.iterate_succ_apply, ha]
    exact next i

private theorem finish (p : ℕ) (hp : Nat.Prime p) (hle : p ≤ 4017599) : Bounded p := by
  have ha : advance p = p := by
    have hs := pp hp 1
    unfold Total at hs
    rw [pow_one] at hs
    unfold advance
    rw [← sigma_one_apply, hs]
    simp [geometric]
  intro i
  rw [Function.iterate_fixed ha]
  exact hle

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p101 : Nat.Prime 101 := by norm_num
private theorem p103 : Nat.Prime 103 := by norm_num
private theorem p107 : Nat.Prime 107 := by norm_num
private theorem p109 : Nat.Prime 109 := by norm_num
private theorem p113 : Nat.Prime 113 := by norm_num
private theorem p127 : Nat.Prime 127 := by norm_num
private theorem p131 : Nat.Prime 131 := by norm_num
private theorem p137 : Nat.Prime 137 := by norm_num
private theorem p139 : Nat.Prime 139 := by norm_num
private theorem p149 : Nat.Prime 149 := by norm_num
private theorem p151 : Nat.Prime 151 := by norm_num
private theorem p157 : Nat.Prime 157 := by norm_num
private theorem p163 : Nat.Prime 163 := by norm_num
private theorem p167 : Nat.Prime 167 := by norm_num
private theorem p173 : Nat.Prime 173 := by norm_num
private theorem p179 : Nat.Prime 179 := by norm_num
private theorem p181 : Nat.Prime 181 := by norm_num
private theorem p191 : Nat.Prime 191 := by norm_num
private theorem p193 : Nat.Prime 193 := by norm_num
private theorem p197 : Nat.Prime 197 := by norm_num
private theorem p199 : Nat.Prime 199 := by norm_num
private theorem p211 : Nat.Prime 211 := by norm_num
private theorem p223 : Nat.Prime 223 := by norm_num
private theorem p227 : Nat.Prime 227 := by norm_num
private theorem p229 : Nat.Prime 229 := by norm_num
private theorem p233 : Nat.Prime 233 := by norm_num
private theorem p239 : Nat.Prime 239 := by norm_num
private theorem p251 : Nat.Prime 251 := by norm_num
private theorem p257 : Nat.Prime 257 := by norm_num
private theorem p277 : Nat.Prime 277 := by norm_num
private theorem p283 : Nat.Prime 283 := by norm_num
private theorem p293 : Nat.Prime 293 := by norm_num
private theorem p307 : Nat.Prime 307 := by norm_num
private theorem p311 : Nat.Prime 311 := by norm_num
private theorem p317 : Nat.Prime 317 := by norm_num
private theorem p331 : Nat.Prime 331 := by norm_num
private theorem p337 : Nat.Prime 337 := by norm_num
private theorem p347 : Nat.Prime 347 := by norm_num
private theorem p349 : Nat.Prime 349 := by norm_num
private theorem p359 : Nat.Prime 359 := by norm_num
private theorem p367 : Nat.Prime 367 := by norm_num
private theorem p383 : Nat.Prime 383 := by norm_num
private theorem p397 : Nat.Prime 397 := by norm_num
private theorem p409 : Nat.Prime 409 := by norm_num
private theorem p419 : Nat.Prime 419 := by norm_num
private theorem p421 : Nat.Prime 421 := by norm_num
private theorem p431 : Nat.Prime 431 := by norm_num
private theorem p439 : Nat.Prime 439 := by norm_num
private theorem p443 : Nat.Prime 443 := by norm_num
private theorem p449 : Nat.Prime 449 := by norm_num
private theorem p461 : Nat.Prime 461 := by norm_num
private theorem p467 : Nat.Prime 467 := by norm_num
private theorem p479 : Nat.Prime 479 := by norm_num
private theorem p499 : Nat.Prime 499 := by norm_num
private theorem p509 : Nat.Prime 509 := by norm_num
private theorem p521 : Nat.Prime 521 := by norm_num
private theorem p541 : Nat.Prime 541 := by norm_num
private theorem p557 : Nat.Prime 557 := by norm_num
private theorem p571 : Nat.Prime 571 := by norm_num
private theorem p587 : Nat.Prime 587 := by norm_num
private theorem p593 : Nat.Prime 593 := by norm_num
private theorem p599 : Nat.Prime 599 := by norm_num
private theorem p607 : Nat.Prime 607 := by norm_num
private theorem p613 : Nat.Prime 613 := by norm_num
private theorem p641 : Nat.Prime 641 := by norm_num
private theorem p647 : Nat.Prime 647 := by norm_num
private theorem p653 : Nat.Prime 653 := by norm_num
private theorem p677 : Nat.Prime 677 := by norm_num
private theorem p719 : Nat.Prime 719 := by norm_num
private theorem p727 : Nat.Prime 727 := by norm_num
private theorem p733 : Nat.Prime 733 := by norm_num
private theorem p739 : Nat.Prime 739 := by norm_num
private theorem p761 : Nat.Prime 761 := by norm_num
private theorem p769 : Nat.Prime 769 := by norm_num
private theorem p797 : Nat.Prime 797 := by norm_num
private theorem p809 : Nat.Prime 809 := by norm_num
private theorem p821 : Nat.Prime 821 := by norm_num
private theorem p829 : Nat.Prime 829 := by norm_num
private theorem p863 : Nat.Prime 863 := by norm_num
private theorem p877 : Nat.Prime 877 := by norm_num
private theorem p907 : Nat.Prime 907 := by norm_num
private theorem p967 : Nat.Prime 967 := by norm_num
private theorem p977 : Nat.Prime 977 := by norm_num
private theorem p997 : Nat.Prime 997 := by norm_num
private theorem p1009 : Nat.Prime 1009 := by norm_num
private theorem p1013 : Nat.Prime 1013 := by norm_num
private theorem p1039 : Nat.Prime 1039 := by norm_num
private theorem p1051 : Nat.Prime 1051 := by norm_num
private theorem p1069 : Nat.Prime 1069 := by norm_num
private theorem p1091 : Nat.Prime 1091 := by norm_num
private theorem p1109 : Nat.Prime 1109 := by norm_num
private theorem p1123 : Nat.Prime 1123 := by norm_num
private theorem p1153 : Nat.Prime 1153 := by norm_num
private theorem p1193 : Nat.Prime 1193 := by norm_num
private theorem p1201 : Nat.Prime 1201 := by norm_num
private theorem p1217 : Nat.Prime 1217 := by norm_num
private theorem p1277 : Nat.Prime 1277 := by norm_num
private theorem p1283 : Nat.Prime 1283 := by norm_num
private theorem p1471 : Nat.Prime 1471 := by norm_num
private theorem p1499 : Nat.Prime 1499 := by norm_num
private theorem p1571 : Nat.Prime 1571 := by norm_num
private theorem p1579 : Nat.Prime 1579 := by norm_num
private theorem p1597 : Nat.Prime 1597 := by norm_num
private theorem p1619 : Nat.Prime 1619 := by norm_num
private theorem p1627 : Nat.Prime 1627 := by norm_num
private theorem p1663 : Nat.Prime 1663 := by norm_num
private theorem p1667 : Nat.Prime 1667 := by norm_num
private theorem p1693 : Nat.Prime 1693 := by norm_num
private theorem p1709 : Nat.Prime 1709 := by norm_num
private theorem p1723 : Nat.Prime 1723 := by norm_num
private theorem p1831 : Nat.Prime 1831 := by norm_num
private theorem p1873 : Nat.Prime 1873 := by norm_num
private theorem p1931 : Nat.Prime 1931 := by norm_num
private theorem p2069 : Nat.Prime 2069 := by norm_num
private theorem p2129 : Nat.Prime 2129 := by norm_num
private theorem p2153 : Nat.Prime 2153 := by norm_num
private theorem p2203 : Nat.Prime 2203 := by norm_num
private theorem p2251 : Nat.Prime 2251 := by norm_num
private theorem p2273 : Nat.Prime 2273 := by norm_num
private theorem p2293 : Nat.Prime 2293 := by norm_num
private theorem p2389 : Nat.Prime 2389 := by norm_num
private theorem p2393 : Nat.Prime 2393 := by norm_num
private theorem p2417 : Nat.Prime 2417 := by norm_num
private theorem p2467 : Nat.Prime 2467 := by norm_num
private theorem p2477 : Nat.Prime 2477 := by norm_num
private theorem p2621 : Nat.Prime 2621 := by norm_num
private theorem p2699 : Nat.Prime 2699 := by norm_num
private theorem p2707 : Nat.Prime 2707 := by norm_num
private theorem p2803 : Nat.Prime 2803 := by norm_num
private theorem p2819 : Nat.Prime 2819 := by norm_num
private theorem p2837 : Nat.Prime 2837 := by norm_num
private theorem p2909 : Nat.Prime 2909 := by norm_num
private theorem p3011 : Nat.Prime 3011 := by norm_num
private theorem p3137 : Nat.Prime 3137 := by norm_num
private theorem p3361 : Nat.Prime 3361 := by norm_num
private theorem p3413 : Nat.Prime 3413 := by norm_num
private theorem p3463 : Nat.Prime 3463 := by norm_num
private theorem p3533 : Nat.Prime 3533 := by norm_num
private theorem p3593 : Nat.Prime 3593 := by norm_num
private theorem p3637 : Nat.Prime 3637 := by norm_num
private theorem p3863 : Nat.Prime 3863 := by norm_num
private theorem p3889 : Nat.Prime 3889 := by norm_num
private theorem p3919 : Nat.Prime 3919 := by norm_num
private theorem p4003 : Nat.Prime 4003 := by norm_num
private theorem p4099 : Nat.Prime 4099 := by norm_num
private theorem p4139 : Nat.Prime 4139 := by norm_num
private theorem p4201 : Nat.Prime 4201 := by norm_num
private theorem p4373 : Nat.Prime 4373 := by norm_num
private theorem p4397 : Nat.Prime 4397 := by norm_num
private theorem p4567 : Nat.Prime 4567 := by norm_num
private theorem p4733 : Nat.Prime 4733 := by norm_num
private theorem p4861 : Nat.Prime 4861 := by norm_num
private theorem p5023 : Nat.Prime 5023 := by norm_num
private theorem p5233 : Nat.Prime 5233 := by norm_num
private theorem p5303 : Nat.Prime 5303 := by norm_num
private theorem p5387 : Nat.Prime 5387 := by norm_num
private theorem p5641 : Nat.Prime 5641 := by norm_num
private theorem p5653 : Nat.Prime 5653 := by norm_num
private theorem p5849 : Nat.Prime 5849 := by norm_num
private theorem p5857 : Nat.Prime 5857 := by norm_num
private theorem p5881 : Nat.Prime 5881 := by norm_num
private theorem p5987 : Nat.Prime 5987 := by norm_num
private theorem p6221 : Nat.Prime 6221 := by norm_num
private theorem p6287 : Nat.Prime 6287 := by norm_num
private theorem p6343 : Nat.Prime 6343 := by norm_num
private theorem p6361 : Nat.Prime 6361 := by norm_num
private theorem p6661 : Nat.Prime 6661 := by norm_num
private theorem p7121 : Nat.Prime 7121 := by norm_num
private theorem p7159 : Nat.Prime 7159 := by norm_num
private theorem p7193 : Nat.Prime 7193 := by norm_num
private theorem p7237 : Nat.Prime 7237 := by norm_num
private theorem p7459 : Nat.Prime 7459 := by norm_num
private theorem p7481 : Nat.Prime 7481 := by norm_num
private theorem p7573 : Nat.Prime 7573 := by norm_num
private theorem p7639 : Nat.Prime 7639 := by norm_num
private theorem p7699 : Nat.Prime 7699 := by norm_num
private theorem p8467 : Nat.Prime 8467 := by norm_num
private theorem p8689 : Nat.Prime 8689 := by norm_num
private theorem p8761 : Nat.Prime 8761 := by norm_num
private theorem p8803 : Nat.Prime 8803 := by norm_num
private theorem p8819 : Nat.Prime 8819 := by norm_num
private theorem p8839 : Nat.Prime 8839 := by norm_num
private theorem p9181 : Nat.Prime 9181 := by norm_num
private theorem p9293 : Nat.Prime 9293 := by norm_num
private theorem p9337 : Nat.Prime 9337 := by norm_num
private theorem p9803 : Nat.Prime 9803 := by norm_num
private theorem p10037 : Nat.Prime 10037 := by norm_num
private theorem p10169 : Nat.Prime 10169 := by norm_num
private theorem p10343 : Nat.Prime 10343 := by norm_num
private theorem p10531 : Nat.Prime 10531 := by norm_num
private theorem p10853 : Nat.Prime 10853 := by norm_num
private theorem p11003 : Nat.Prime 11003 := by norm_num
private theorem p11317 : Nat.Prime 11317 := by norm_num
private theorem p11491 : Nat.Prime 11491 := by norm_num
private theorem p11719 : Nat.Prime 11719 := by norm_num
private theorem p11743 : Nat.Prime 11743 := by norm_num
private theorem p11909 : Nat.Prime 11909 := by norm_num
private theorem p11923 : Nat.Prime 11923 := by norm_num
private theorem p12037 : Nat.Prime 12037 := by norm_num
private theorem p12373 : Nat.Prime 12373 := by norm_num
private theorem p12433 : Nat.Prime 12433 := by norm_num
private theorem p12457 : Nat.Prime 12457 := by norm_num
private theorem p12491 : Nat.Prime 12491 := by norm_num
private theorem p13043 : Nat.Prime 13043 := by norm_num
private theorem p13331 : Nat.Prime 13331 := by norm_num
private theorem p13903 : Nat.Prime 13903 := by norm_num
private theorem p14107 : Nat.Prime 14107 := by norm_num
private theorem p15319 : Nat.Prime 15319 := by norm_num
private theorem p15991 : Nat.Prime 15991 := by norm_num
private theorem p16067 : Nat.Prime 16067 := by norm_num
private theorem p17099 : Nat.Prime 17099 := by norm_num
private theorem p17599 : Nat.Prime 17599 := by norm_num
private theorem p17729 : Nat.Prime 17729 := by norm_num
private theorem p18307 : Nat.Prime 18307 := by norm_num
private theorem p18397 : Nat.Prime 18397 := by norm_num
private theorem p18713 : Nat.Prime 18713 := by norm_num
private theorem p19121 : Nat.Prime 19121 := by norm_num
private theorem p19427 : Nat.Prime 19427 := by norm_num
private theorem p19469 : Nat.Prime 19469 := by norm_num
private theorem p20323 : Nat.Prime 20323 := by norm_num
private theorem p20347 : Nat.Prime 20347 := by norm_num
private theorem p20809 : Nat.Prime 20809 := by norm_num
private theorem p21227 : Nat.Prime 21227 := by norm_num
private theorem p21247 : Nat.Prime 21247 := by norm_num
private theorem p25391 : Nat.Prime 25391 := by norm_num
private theorem p25409 : Nat.Prime 25409 := by norm_num
private theorem p25849 : Nat.Prime 25849 := by norm_num
private theorem p26293 : Nat.Prime 26293 := by norm_num
private theorem p26557 : Nat.Prime 26557 := by norm_num
private theorem p28351 : Nat.Prime 28351 := by norm_num
private theorem p29251 : Nat.Prime 29251 := by norm_num
private theorem p29927 : Nat.Prime 29927 := by norm_num
private theorem p30097 : Nat.Prime 30097 := by norm_num
private theorem p31391 : Nat.Prime 31391 := by norm_num
private theorem p33349 : Nat.Prime 33349 := by norm_num
private theorem p33469 : Nat.Prime 33469 := by norm_num
private theorem p33679 : Nat.Prime 33679 := by norm_num
private theorem p34351 : Nat.Prime 34351 := by norm_num
private theorem p35533 : Nat.Prime 35533 := by norm_num
private theorem p36973 : Nat.Prime 36973 := by norm_num
private theorem p37591 : Nat.Prime 37591 := by norm_num
private theorem p38459 : Nat.Prime 38459 := by norm_num
private theorem p39191 : Nat.Prime 39191 := by norm_num
private theorem p40751 : Nat.Prime 40751 := by norm_num
private theorem p42073 : Nat.Prime 42073 := by norm_num
private theorem p43067 : Nat.Prime 43067 := by norm_num
private theorem p43441 : Nat.Prime 43441 := by norm_num
private theorem p45329 : Nat.Prime 45329 := by norm_num
private theorem p46027 : Nat.Prime 46027 := by norm_num
private theorem p48491 : Nat.Prime 48491 := by norm_num
private theorem p48677 : Nat.Prime 48677 := by norm_num
private theorem p48857 : Nat.Prime 48857 := by norm_num
private theorem p49171 : Nat.Prime 49171 := by norm_num
private theorem p51797 : Nat.Prime 51797 := by norm_num
private theorem p51827 : Nat.Prime 51827 := by norm_num
private theorem p54907 : Nat.Prime 54907 := by norm_num
private theorem p57803 : Nat.Prime 57803 := by norm_num
private theorem p58909 : Nat.Prime 58909 := by norm_num
private theorem p59239 : Nat.Prime 59239 := by norm_num
private theorem p61717 : Nat.Prime 61717 := by norm_num
private theorem p67931 : Nat.Prime 67931 := by norm_num
private theorem p73561 : Nat.Prime 73561 := by norm_num
private theorem p73679 : Nat.Prime 73679 := by norm_num
private theorem p75533 : Nat.Prime 75533 := by norm_num
private theorem p83579 : Nat.Prime 83579 := by norm_num
private theorem p85909 : Nat.Prime 85909 := by norm_num
private theorem p87589 : Nat.Prime 87589 := by norm_num
private theorem p91159 : Nat.Prime 91159 := by norm_num
private theorem p92243 : Nat.Prime 92243 := by norm_num
private theorem p92363 : Nat.Prime 92363 := by norm_num
private theorem p95083 : Nat.Prime 95083 := by norm_num
private theorem p95483 : Nat.Prime 95483 := by norm_num
private theorem p97579 : Nat.Prime 97579 := by norm_num
private theorem p100937 : Nat.Prime 100937 := by norm_num
private theorem p101323 : Nat.Prime 101323 := by norm_num
private theorem p101771 : Nat.Prime 101771 := by norm_num
private theorem p103567 : Nat.Prime 103567 := by norm_num
private theorem p108293 : Nat.Prime 108293 := by norm_num
private theorem p110251 : Nat.Prime 110251 := by norm_num
private theorem p110323 : Nat.Prime 110323 := by norm_num
private theorem p116981 : Nat.Prime 116981 := by norm_num
private theorem p123667 : Nat.Prime 123667 := by norm_num
private theorem p134077 : Nat.Prime 134077 := by norm_num
private theorem p139303 : Nat.Prime 139303 := by norm_num
private theorem p148123 : Nat.Prime 148123 := by norm_num
private theorem p149749 : Nat.Prime 149749 := by norm_num
private theorem p150089 : Nat.Prime 150089 := by norm_num
private theorem p155809 : Nat.Prime 155809 := by norm_num
private theorem p159667 : Nat.Prime 159667 := by norm_num
private theorem p163811 : Nat.Prime 163811 := by norm_num
private theorem p173923 : Nat.Prime 173923 := by norm_num
private theorem p180137 : Nat.Prime 180137 := by norm_num
private theorem p190811 : Nat.Prime 190811 := by norm_num
private theorem p207343 : Nat.Prime 207343 := by norm_num
private theorem p210739 : Nat.Prime 210739 := by norm_num
private theorem p254857 : Nat.Prime 254857 := by norm_num
private theorem p258283 : Nat.Prime 258283 := by norm_num
private theorem p296921 : Nat.Prime 296921 := by norm_num
private theorem p315527 : Nat.Prime 315527 := by norm_num
private theorem p350459 : Nat.Prime 350459 := by norm_num
private theorem p391847 : Nat.Prime 391847 := by norm_num
private theorem p406559 : Nat.Prime 406559 := by norm_num
private theorem p408959 : Nat.Prime 408959 := by norm_num
private theorem p426407 : Nat.Prime 426407 := by norm_num
private theorem p448199 : Nat.Prime 448199 := by norm_num
private theorem p451103 : Nat.Prime 451103 := by norm_num
private theorem p480383 : Nat.Prime 480383 := by norm_num
private theorem p486539 : Nat.Prime 486539 := by norm_num
private theorem p519287 : Nat.Prime 519287 := by norm_num
private theorem p536609 : Nat.Prime 536609 := by norm_num
private theorem p545231 : Nat.Prime 545231 := by norm_num
private theorem p585791 : Nat.Prime 585791 := by norm_num
private theorem p610439 : Nat.Prime 610439 := by norm_num
private theorem p616223 : Nat.Prime 616223 := by norm_num
private theorem p620567 : Nat.Prime 620567 := by norm_num
private theorem p630863 : Nat.Prime 630863 := by norm_num
private theorem p633599 : Nat.Prime 633599 := by norm_num
private theorem p643439 : Nat.Prime 643439 := by norm_num
private theorem p646271 : Nat.Prime 646271 := by norm_num
private theorem p665279 : Nat.Prime 665279 := by norm_num
private theorem p681407 : Nat.Prime 681407 := by norm_num
private theorem p684287 : Nat.Prime 684287 := by norm_num
private theorem p702239 : Nat.Prime 702239 := by norm_num
private theorem p706919 : Nat.Prime 706919 := by norm_num
private theorem p731807 : Nat.Prime 731807 := by norm_num
private theorem p732239 : Nat.Prime 732239 := by norm_num
private theorem p738263 : Nat.Prime 738263 := by norm_num
set_option maxRecDepth 4096 in
private theorem p800399 : Nat.Prime 800399 := by norm_num
set_option maxRecDepth 4096 in
private theorem p804383 : Nat.Prime 804383 := by norm_num
set_option maxRecDepth 4096 in
private theorem p809087 : Nat.Prime 809087 := by norm_num
set_option maxRecDepth 4096 in
private theorem p811799 : Nat.Prime 811799 := by norm_num
set_option maxRecDepth 4096 in
private theorem p861599 : Nat.Prime 861599 := by norm_num
set_option maxRecDepth 4096 in
private theorem p874103 : Nat.Prime 874103 := by norm_num
set_option maxRecDepth 4096 in
private theorem p895247 : Nat.Prime 895247 := by norm_num
set_option maxRecDepth 4096 in
private theorem p909089 : Nat.Prime 909089 := by norm_num
set_option maxRecDepth 4096 in
private theorem p951047 : Nat.Prime 951047 := by norm_num
set_option maxRecDepth 4096 in
private theorem p952559 : Nat.Prime 952559 := by norm_num
set_option maxRecDepth 4096 in
private theorem p954719 : Nat.Prime 954719 := by norm_num
set_option maxRecDepth 4096 in
private theorem p958007 : Nat.Prime 958007 := by norm_num
set_option maxRecDepth 4096 in
private theorem p982871 : Nat.Prime 982871 := by norm_num
set_option maxRecDepth 4096 in
private theorem p995903 : Nat.Prime 995903 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1025807 : Nat.Prime 1025807 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1030919 : Nat.Prime 1030919 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1035959 : Nat.Prime 1035959 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1043543 : Nat.Prime 1043543 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1051007 : Nat.Prime 1051007 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1051079 : Nat.Prime 1051079 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1137263 : Nat.Prime 1137263 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1143071 : Nat.Prime 1143071 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1163759 : Nat.Prime 1163759 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1170119 : Nat.Prime 1170119 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1221503 : Nat.Prime 1221503 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1343327 : Nat.Prime 1343327 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1399679 : Nat.Prime 1399679 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1447343 : Nat.Prime 1447343 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1482671 : Nat.Prime 1482671 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1498223 : Nat.Prime 1498223 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1498319 : Nat.Prime 1498319 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1545473 : Nat.Prime 1545473 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1588859 : Nat.Prime 1588859 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1640879 : Nat.Prime 1640879 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1789343 : Nat.Prime 1789343 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1852559 : Nat.Prime 1852559 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1897199 : Nat.Prime 1897199 := by norm_num
set_option maxRecDepth 4096 in
private theorem p1937759 : Nat.Prime 1937759 := by norm_num
set_option maxRecDepth 4096 in
private theorem p2105759 : Nat.Prime 2105759 := by norm_num
set_option maxRecDepth 4096 in
private theorem p2157839 : Nat.Prime 2157839 := by norm_num
set_option maxRecDepth 4096 in
private theorem p2339639 : Nat.Prime 2339639 := by norm_num
set_option maxRecDepth 4096 in
private theorem p2671367 : Nat.Prime 2671367 := by norm_num
set_option maxRecDepth 4096 in
private theorem p2676239 : Nat.Prime 2676239 := by norm_num
set_option maxRecDepth 4096 in
private theorem p4017599 : Nat.Prime 4017599 := by norm_num

-- Each orbit ends in a prime fixed point. The largest term occurs for m = 350.
private theorem b315527 : Bounded 315527 :=
  finish 315527 p315527 (by decide)
private theorem b289223 : Bounded 289223 :=
  step 289223 315527 (join (pp p11 1) (pp p26293 1) (by decide)) (by decide) (by decide) (by decide) b315527
private theorem b160670 : Bounded 160670 :=
  step 160670 289223 (join (pp p2 1) (join (pp p5 1) (pp p16067 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b289223
private theorem b91204 : Bounded 91204 :=
  step 91204 160670 (join (pp p2 2) (pp p151 2) (by decide)) (by decide) (by decide) (by decide) b160670

private theorem b350459 : Bounded 350459 :=
  finish 350459 p350459 (by decide)
private theorem b194690 : Bounded 194690 :=
  step 194690 350459 (join (pp p2 1) (join (pp p5 1) (pp p19469 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b350459
private theorem b92416 : Bounded 92416 :=
  step 92416 194690 (join (pp p2 8) (pp p19 2) (by decide)) (by decide) (by decide) (by decide) b194690

private theorem b681407 : Bounded 681407 :=
  finish 681407 p681407 (by decide)
private theorem b260028 : Bounded 260028 :=
  step 260028 681407 (join (pp p2 2) (join (pp p3 2) (join (pp p31 1) (pp p233 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b681407
private theorem b93636 : Bounded 93636 :=
  step 93636 260028 (join (pp p2 2) (join (pp p3 4) (pp p17 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b260028

private theorem b480383 : Bounded 480383 :=
  finish 480383 p480383 (by decide)
private theorem b455111 : Bounded 455111 :=
  step 455111 480383 (join (pp p31 1) (join (pp p53 1) (pp p277 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b480383
private theorem b443111 : Bounded 443111 :=
  step 443111 455111 (join (pp p71 1) (pp p79 2) (by decide)) (by decide) (by decide) (by decide) b455111
private theorem b441671 : Bounded 441671 :=
  step 441671 443111 (join (pp p443 1) (pp p997 1) (by decide)) (by decide) (by decide) (by decide) b443111
private theorem b431591 : Bounded 431591 :=
  step 431591 441671 (join (pp p43 1) (pp p10037 1) (by decide)) (by decide) (by decide) (by decide) b441671
private theorem b430271 : Bounded 430271 :=
  step 430271 431591 (join (pp p587 1) (pp p733 1) (by decide)) (by decide) (by decide) (by decide) b431591
private theorem b235010 : Bounded 235010 :=
  step 235010 430271 (join (pp p2 1) (join (pp p5 1) (join (pp p71 1) (pp p331 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b430271
private theorem b94864 : Bounded 94864 :=
  step 94864 235010 (join (pp p2 4) (join (pp p7 2) (pp p11 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b235010

private theorem b1043543 : Bounded 1043543 :=
  finish 1043543 p1043543 (by decide)
private theorem b869615 : Bounded 869615 :=
  step 869615 1043543 (join (pp p5 1) (pp p173923 1) (by decide)) (by decide) (by decide) (by decide) b1043543
private theorem b701519 : Bounded 701519 :=
  step 701519 869615 (join (pp p7 1) (join (pp p13 2) (pp p593 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b869615
private theorem b676199 : Bounded 676199 :=
  step 676199 701519 (join (pp p59 1) (join (pp p73 1) (pp p157 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b701519
private theorem b673919 : Bounded 673919 :=
  step 673919 676199 (join (pp p349 1) (pp p1931 1) (by decide)) (by decide) (by decide) (by decide) b676199
private theorem b612359 : Bounded 612359 :=
  step 612359 673919 (join (pp p11 1) (join (pp p179 1) (pp p311 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b673919
private theorem b607847 : Bounded 607847 :=
  step 607847 612359 (join (pp p139 1) (pp p4373 1) (by decide)) (by decide) (by decide) (by decide) b612359
private theorem b597983 : Bounded 597983 :=
  step 597983 607847 (join (pp p61 1) (pp p9803 1) (by decide)) (by decide) (by decide) (by decide) b607847
private theorem b585479 : Bounded 585479 :=
  step 585479 597983 (join (pp p47 1) (pp p12457 1) (by decide)) (by decide) (by decide) (by decide) b597983
private theorem b487895 : Bounded 487895 :=
  step 487895 585479 (join (pp p5 1) (pp p97579 1) (by decide)) (by decide) (by decide) (by decide) b585479
private theorem b484919 : Bounded 484919 :=
  step 484919 487895 (join (pp p173 1) (pp p2803 1) (by decide)) (by decide) (by decide) (by decide) b487895
private theorem b215480 : Bounded 215480 :=
  step 215480 484919 (join (pp p2 3) (join (pp p5 1) (pp p5387 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b484919
private theorem b96100 : Bounded 96100 :=
  step 96100 215480 (join (pp p2 2) (join (pp p5 2) (pp p31 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b215480

private theorem b585791 : Bounded 585791 :=
  finish 585791 p585791 (by decide)
private theorem b528737 : Bounded 528737 :=
  step 528737 585791 (join (pp p11 1) (join (pp p71 1) (pp p677 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b585791
private theorem b302132 : Bounded 302132 :=
  step 302132 528737 (join (pp p2 2) (pp p75533 1) (by decide)) (by decide) (by decide) (by decide) b528737
private theorem b97344 : Bounded 97344 :=
  step 97344 302132 (join (pp p2 6) (join (pp p3 2) (pp p13 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b302132

private theorem b406559 : Bounded 406559 :=
  finish 406559 p406559 (by decide)
private theorem b343679 : Bounded 343679 :=
  step 343679 406559 (join (pp p7 1) (join (pp p29 1) (pp p1693 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b406559
private theorem b336473 : Bounded 336473 :=
  step 336473 343679 (join (pp p47 1) (pp p7159 1) (by decide)) (by decide) (by decide) (by decide) b343679
private theorem b173648 : Bounded 173648 :=
  step 173648 336473 (join (pp p2 4) (pp p10853 1) (by decide)) (by decide) (by decide) (by decide) b336473
private theorem b98596 : Bounded 98596 :=
  step 98596 173648 (join (pp p2 2) (pp p157 2) (by decide)) (by decide) (by decide) (by decide) b173648

private theorem b364559 : Bounded 364559 :=
  step 364559 406559 (join (pp p13 1) (join (pp p29 1) (pp p967 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b406559
private theorem b195950 : Bounded 195950 :=
  step 195950 364559 (join (pp p2 1) (join (pp p5 2) (pp p3919 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b364559
private theorem b99856 : Bounded 99856 :=
  step 99856 195950 (join (pp p2 4) (pp p79 2) (by decide)) (by decide) (by decide) (by decide) b195950

private theorem b1482671 : Bounded 1482671 :=
  finish 1482671 p1482671 (by decide)
private theorem b1441103 : Bounded 1441103 :=
  step 1441103 1482671 (join (pp p67 1) (join (pp p137 1) (pp p157 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1482671
private theorem b1260959 : Bounded 1260959 :=
  step 1260959 1441103 (join (pp p7 1) (pp p180137 1) (by decide)) (by decide) (by decide) (by decide) b1441103
private theorem b1087919 : Bounded 1087919 :=
  step 1087919 1260959 (join (pp p7 1) (join (pp p73 1) (pp p2129 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1260959
private theorem b679935 : Bounded 679935 :=
  step 679935 1087919 (join (pp p3 1) (join (pp p5 1) (pp p45329 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1087919
private theorem b658657 : Bounded 658657 :=
  step 658657 679935 (join (pp p31 1) (pp p21247 1) (by decide)) (by decide) (by decide) (by decide) b679935
private theorem b260532 : Bounded 260532 :=
  step 260532 658657 (join (pp p2 2) (join (pp p3 2) (pp p7237 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b658657
private theorem b101124 : Bounded 101124 :=
  step 101124 260532 (join (pp p2 2) (join (pp p3 2) (pp p53 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b260532

private theorem b1343327 : Bounded 1343327 :=
  finish 1343327 p1343327 (by decide)
private theorem b1039415 : Bounded 1039415 :=
  step 1039415 1343327 (join (pp p5 1) (join (pp p13 1) (pp p15991 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1343327
private theorem b1026959 : Bounded 1026959 :=
  step 1026959 1039415 (join (pp p83 1) (pp p12373 1) (by decide)) (by decide) (by decide) (by decide) b1039415
private theorem b836135 : Bounded 836135 :=
  step 836135 1026959 (join (pp p5 1) (join (pp p43 1) (pp p3889 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1026959
private theorem b253920 : Bounded 253920 :=
  step 253920 836135 (join (pp p2 5) (join (pp p3 1) (join (pp p5 1) (pp p23 2) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b836135
private theorem b102400 : Bounded 102400 :=
  step 102400 253920 (join (pp p2 12) (pp p5 2) (by decide)) (by decide) (by decide) (by decide) b253920

private theorem b391847 : Bounded 391847 :=
  finish 391847 p391847 (by decide)
private theorem b389423 : Bounded 389423 :=
  step 389423 391847 (join (pp p173 1) (pp p2251 1) (by decide)) (by decide) (by decide) (by decide) b391847
private theorem b340739 : Bounded 340739 :=
  step 340739 389423 (join (pp p7 1) (pp p48677 1) (by decide)) (by decide) (by decide) (by decide) b389423
private theorem b330971 : Bounded 330971 :=
  step 330971 340739 (join (pp p43 2) (pp p179 1) (by decide)) (by decide) (by decide) (by decide) b340739
private theorem b220646 : Bounded 220646 :=
  step 220646 330971 (join (pp p2 1) (pp p110323 1) (by decide)) (by decide) (by decide) (by decide) b330971
private theorem b103684 : Bounded 103684 :=
  step 103684 220646 (join (pp p2 2) (join (pp p7 2) (pp p23 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b220646

private theorem b732239 : Bounded 732239 :=
  finish 732239 p732239 (by decide)
private theorem b305070 : Bounded 305070 :=
  step 305070 732239 (join (pp p2 1) (join (pp p3 1) (join (pp p5 1) (pp p10169 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b732239
private theorem b104976 : Bounded 104976 :=
  step 104976 305070 (join (pp p2 4) (pp p3 8) (by decide)) (by decide) (by decide) (by decide) b305070

private theorem b408959 : Bounded 408959 :=
  finish 408959 p408959 (by decide)
private theorem b354599 : Bounded 354599 :=
  step 354599 408959 (join (pp p7 1) (join (pp p179 1) (pp p283 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b408959
private theorem b336851 : Bounded 336851 :=
  step 336851 354599 (join (pp p19 1) (pp p17729 1) (by decide)) (by decide) (by decide) (by decide) b354599
private theorem b187130 : Bounded 187130 :=
  step 187130 336851 (join (pp p2 1) (join (pp p5 1) (pp p18713 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b336851
private theorem b106276 : Bounded 106276 :=
  step 106276 187130 (join (pp p2 2) (pp p163 2) (by decide)) (by decide) (by decide) (by decide) b187130

private theorem b1051079 : Bounded 1051079 :=
  finish 1051079 p1051079 (by decide)
private theorem b963479 : Bounded 963479 :=
  step 963479 1051079 (join (pp p11 1) (pp p87589 1) (by decide)) (by decide) (by decide) (by decide) b1051079
private theorem b960767 : Bounded 960767 :=
  step 960767 963479 (join (pp p419 1) (pp p2293 1) (by decide)) (by decide) (by decide) (by decide) b963479
private theorem b861839 : Bounded 861839 :=
  step 861839 960767 (join (pp p11 1) (join (pp p47 1) (pp p1667 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b960767
private theorem b705935 : Bounded 705935 :=
  step 705935 861839 (join (pp p5 1) (join (pp p59 1) (pp p2393 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b861839
private theorem b701567 : Bounded 701567 :=
  step 701567 705935 (join (pp p167 1) (pp p4201 1) (by decide)) (by decide) (by decide) (by decide) b705935
private theorem b218820 : Bounded 218820 :=
  step 218820 701567 (join (pp p2 2) (join (pp p3 1) (join (pp p5 1) (join (pp p7 1) (pp p521 1) (by decide)) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b701567
private theorem b107584 : Bounded 107584 :=
  step 107584 218820 (join (pp p2 6) (pp p41 2) (by decide)) (by decide) (by decide) (by decide) b218820

private theorem b1640879 : Bounded 1640879 :=
  finish 1640879 p1640879 (by decide)
private theorem b1549703 : Bounded 1549703 :=
  step 1549703 1640879 (join (pp p17 1) (pp p91159 1) (by decide)) (by decide) (by decide) (by decide) b1640879
private theorem b1291415 : Bounded 1291415 :=
  step 1291415 1549703 (join (pp p5 1) (pp p258283 1) (by decide)) (by decide) (by decide) (by decide) b1549703
private theorem b1199159 : Bounded 1199159 :=
  step 1199159 1291415 (join (pp p13 1) (pp p92243 1) (by decide)) (by decide) (by decide) (by decide) b1291415
private theorem b1192319 : Bounded 1192319 :=
  step 1192319 1199159 (join (pp p179 1) (pp p6661 1) (by decide)) (by decide) (by decide) (by decide) b1199159
private theorem b1190039 : Bounded 1190039 :=
  step 1190039 1192319 (join (pp p809 1) (pp p1471 1) (by decide)) (by decide) (by decide) (by decide) b1192319
private theorem b1186799 : Bounded 1186799 :=
  step 1186799 1190039 (join (pp p421 1) (pp p2819 1) (by decide)) (by decide) (by decide) (by decide) b1190039
private theorem b1118207 : Bounded 1118207 :=
  step 1118207 1186799 (join (pp p19 1) (join (pp p229 1) (pp p257 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1186799
private theorem b1059239 : Bounded 1059239 :=
  step 1059239 1118207 (join (pp p31 1) (join (pp p47 1) (pp p727 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1118207
private theorem b375192 : Bounded 375192 :=
  step 375192 1059239 (join (pp p2 3) (join (pp p3 5) (pp p193 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1059239
private theorem b108900 : Bounded 108900 :=
  step 108900 375192 (join (pp p2 2) (join (pp p3 2) (join (pp p5 2) (pp p11 2) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b375192

private theorem b545231 : Bounded 545231 :=
  finish 545231 p545231 (by decide)
private theorem b492239 : Bounded 492239 :=
  step 492239 545231 (join (pp p11 1) (join (pp p73 1) (pp p613 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b545231
private theorem b480479 : Bounded 480479 :=
  step 480479 492239 (join (pp p41 1) (pp p11719 1) (by decide)) (by decide) (by decide) (by decide) b492239
private theorem b216162 : Bounded 216162 :=
  step 216162 480479 (join (pp p2 1) (join (pp p3 3) (pp p4003 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b480479
private theorem b110224 : Bounded 110224 :=
  step 110224 216162 (join (pp p2 4) (pp p83 2) (by decide)) (by decide) (by decide) (by decide) b216162

private theorem b684287 : Bounded 684287 :=
  finish 684287 p684287 (by decide)
private theorem b621071 : Bounded 621071 :=
  step 621071 684287 (join (pp p11 1) (join (pp p131 1) (pp p431 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b684287
private theorem b570503 : Bounded 570503 :=
  step 570503 621071 (join (pp p17 1) (join (pp p37 1) (pp p907 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b621071
private theorem b475415 : Bounded 475415 :=
  step 475415 570503 (join (pp p5 1) (pp p95083 1) (by decide)) (by decide) (by decide) (by decide) b570503
private theorem b466559 : Bounded 466559 :=
  step 466559 475415 (join (pp p53 1) (pp p8803 1) (by decide)) (by decide) (by decide) (by decide) b475415
private theorem b448223 : Bounded 448223 :=
  step 448223 466559 (join (pp p59 1) (join (pp p71 1) (pp p107 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b466559
private theorem b438839 : Bounded 438839 :=
  step 438839 448223 (join (pp p47 1) (pp p9337 1) (by decide)) (by decide) (by decide) (by decide) b448223
private theorem b436559 : Bounded 436559 :=
  step 436559 438839 (join (pp p211 1) (pp p2069 1) (by decide)) (by decide) (by decide) (by decide) b438839
private theorem b196398 : Bounded 196398 :=
  step 196398 436559 (join (pp p2 1) (join (pp p3 3) (pp p3637 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b436559
private theorem b111556 : Bounded 111556 :=
  step 111556 196398 (join (pp p2 2) (pp p167 2) (by decide)) (by decide) (by decide) (by decide) b196398

private theorem b1399679 : Bounded 1399679 :=
  finish 1399679 p1399679 (by decide)
private theorem b1264439 : Bounded 1264439 :=
  step 1264439 1399679 (join (pp p11 1) (join (pp p71 1) (pp p1619 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1399679
private theorem b1053695 : Bounded 1053695 :=
  step 1053695 1264439 (join (pp p5 1) (pp p210739 1) (by decide)) (by decide) (by decide) (by decide) b1264439
private theorem b800735 : Bounded 800735 :=
  step 800735 1053695 (join (pp p5 1) (join (pp p13 1) (join (pp p97 1) (pp p127 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1053695
private theorem b746327 : Bounded 746327 :=
  step 746327 800735 (join (pp p23 1) (join (pp p37 1) (pp p877 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b800735
private theorem b740543 : Bounded 740543 :=
  step 740543 746327 (join (pp p131 1) (pp p5653 1) (by decide)) (by decide) (by decide) (by decide) b746327
private theorem b738719 : Bounded 738719 :=
  step 738719 740543 (join (pp p607 1) (pp p1217 1) (by decide)) (by decide) (by decide) (by decide) b740543
private theorem b704381 : Bounded 704381 :=
  step 704381 738719 (join (pp p29 1) (join (pp p107 1) (pp p227 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b738719
private theorem b378650 : Bounded 378650 :=
  step 378650 704381 (join (pp p2 1) (join (pp p5 2) (pp p7573 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b704381
private theorem b112896 : Bounded 112896 :=
  step 112896 378650 (join (pp p2 8) (join (pp p3 2) (pp p7 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b378650

private theorem b426407 : Bounded 426407 :=
  finish 426407 p426407 (by decide)
private theorem b390863 : Bounded 390863 :=
  step 390863 426407 (join (pp p11 1) (pp p35533 1) (by decide)) (by decide) (by decide) (by decide) b426407
private theorem b341999 : Bounded 341999 :=
  step 341999 390863 (join (pp p7 1) (pp p48857 1) (by decide)) (by decide) (by decide) (by decide) b390863
private theorem b324881 : Bounded 324881 :=
  step 324881 341999 (join (pp p19 1) (pp p17099 1) (by decide)) (by decide) (by decide) (by decide) b341999
private theorem b216586 : Bounded 216586 :=
  step 216586 324881 (join (pp p2 1) (pp p108293 1) (by decide)) (by decide) (by decide) (by decide) b324881
private theorem b114244 : Bounded 114244 :=
  step 114244 216586 (join (pp p2 2) (pp p13 4) (by decide)) (by decide) (by decide) (by decide) b216586

private theorem b610439 : Bounded 610439 :=
  finish 610439 p610439 (by decide)
private theorem b590063 : Bounded 590063 :=
  step 590063 610439 (join (pp p29 1) (pp p20347 1) (by decide)) (by decide) (by decide) (by decide) b610439
private theorem b295026 : Bounded 295026 :=
  step 295026 590063 (join (pp p2 1) (join (pp p3 1) (pp p49171 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b590063
private theorem b115600 : Bounded 115600 :=
  step 115600 295026 (join (pp p2 4) (join (pp p5 2) (pp p17 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b295026

private theorem b486539 : Bounded 486539 :=
  finish 486539 p486539 (by decide)
private theorem b322706 : Bounded 322706 :=
  step 322706 486539 (join (pp p2 1) (join (pp p317 1) (pp p509 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b486539
private theorem b116964 : Bounded 116964 :=
  step 116964 322706 (join (pp p2 2) (join (pp p3 4) (pp p19 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b322706

private theorem b448199 : Bounded 448199 :=
  finish 448199 p448199 (by decide)
private theorem b240410 : Bounded 240410 :=
  step 240410 448199 (join (pp p2 1) (join (pp p5 1) (join (pp p29 1) (pp p829 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b448199
private theorem b118336 : Bounded 118336 :=
  step 118336 240410 (join (pp p2 6) (pp p43 2) (by decide)) (by decide) (by decide) (by decide) b240410

private theorem b665279 : Bounded 665279 :=
  finish 665279 p665279 (by decide)
private theorem b210720 : Bounded 210720 :=
  step 210720 665279 (join (pp p2 5) (join (pp p3 1) (join (pp p5 1) (pp p439 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b665279
private theorem b119716 : Bounded 119716 :=
  step 119716 210720 (join (pp p2 2) (pp p173 2) (by decide)) (by decide) (by decide) (by decide) b210720

private theorem b982871 : Bounded 982871 :=
  finish 982871 p982871 (by decide)
private theorem b819055 : Bounded 819055 :=
  step 819055 982871 (join (pp p5 1) (pp p163811 1) (by decide)) (by decide) (by decide) (by decide) b982871
private theorem b351012 : Bounded 351012 :=
  step 351012 819055 (join (pp p2 2) (join (pp p3 1) (pp p29251 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b819055
private theorem b121104 : Bounded 121104 :=
  step 121104 351012 (join (pp p2 4) (join (pp p3 2) (pp p29 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b351012

private theorem b4017599 : Bounded 4017599 :=
  finish 4017599 p4017599 (by decide)
private theorem b3105815 : Bounded 3105815 :=
  step 3105815 4017599 (join (pp p5 1) (join (pp p17 1) (join (pp p61 1) (pp p599 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b4017599
private theorem b3068759 : Bounded 3068759 :=
  step 3068759 3105815 (join (pp p83 1) (pp p36973 1) (by decide)) (by decide) (by decide) (by decide) b3105815
private theorem b3065087 : Bounded 3065087 :=
  step 3065087 3068759 (join (pp p1283 1) (pp p2389 1) (by decide)) (by decide) (by decide) (by decide) b3068759
private theorem b2375375 : Bounded 2375375 :=
  step 2375375 3065087 (join (pp p5 3) (join (pp p31 1) (pp p613 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b3065087
private theorem b2078447 : Bounded 2078447 :=
  step 2078447 2375375 (join (pp p7 1) (pp p296921 1) (by decide)) (by decide) (by decide) (by decide) b2375375
private theorem b2006399 : Bounded 2006399 :=
  step 2006399 2078447 (join (pp p37 1) (join (pp p211 1) (pp p257 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b2078447
private theorem b1988687 : Bounded 1988687 :=
  step 1988687 2006399 (join (pp p113 1) (pp p17599 1) (by decide)) (by decide) (by decide) (by decide) b2006399
private theorem b1969463 : Bounded 1969463 :=
  step 1969463 1988687 (join (pp p103 1) (pp p19121 1) (by decide)) (by decide) (by decide) (by decide) b1988687
private theorem b1917599 : Bounded 1917599 :=
  step 1917599 1969463 (join (pp p37 1) (pp p51827 1) (by decide)) (by decide) (by decide) (by decide) b1969463
private theorem b1589015 : Bounded 1589015 :=
  step 1589015 1917599 (join (pp p5 1) (join (pp p199 1) (pp p1597 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1917599
private theorem b1576847 : Bounded 1576847 :=
  step 1576847 1589015 (join (pp p131 1) (pp p12037 1) (by decide)) (by decide) (by decide) (by decide) b1589015
private theorem b1408319 : Bounded 1408319 :=
  step 1408319 1576847 (join (pp p11 2) (join (pp p103 1) (pp p113 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1576847
private theorem b991655 : Bounded 991655 :=
  step 991655 1408319 (join (pp p5 1) (join (pp p7 1) (join (pp p29 1) (pp p977 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1408319
private theorem b982367 : Bounded 982367 :=
  step 982367 991655 (join (pp p107 1) (pp p9181 1) (by decide)) (by decide) (by decide) (by decide) b991655
private theorem b888743 : Bounded 888743 :=
  step 888743 982367 (join (pp p17 1) (join (pp p23 1) (pp p2273 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b982367
private theorem b740615 : Bounded 740615 :=
  step 740615 888743 (join (pp p5 1) (pp p148123 1) (by decide)) (by decide) (by decide) (by decide) b888743
private theorem b678887 : Bounded 678887 :=
  step 678887 740615 (join (pp p11 1) (pp p61717 1) (by decide)) (by decide) (by decide) (by decide) b740615
private theorem b630383 : Bounded 630383 :=
  step 630383 678887 (join (pp p13 1) (pp p48491 1) (by decide)) (by decide) (by decide) (by decide) b678887
private theorem b625679 : Bounded 625679 :=
  step 625679 630383 (join (pp p137 1) (pp p4567 1) (by decide)) (by decide) (by decide) (by decide) b630383
private theorem b616919 : Bounded 616919 :=
  step 616919 625679 (join (pp p71 1) (pp p8689 1) (by decide)) (by decide) (by decide) (by decide) b625679
private theorem b613799 : Bounded 613799 :=
  step 613799 616919 (join (pp p211 1) (pp p2909 1) (by decide)) (by decide) (by decide) (by decide) b616919
private theorem b487775 : Bounded 487775 :=
  step 487775 613799 (join (pp p5 2) (join (pp p109 1) (pp p179 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b613799
private theorem b467429 : Bounded 467429 :=
  step 467429 487775 (join (pp p23 1) (pp p20323 1) (by decide)) (by decide) (by decide) (by decide) b487775
private theorem b311618 : Bounded 311618 :=
  step 311618 467429 (join (pp p2 1) (pp p155809 1) (by decide)) (by decide) (by decide) (by decide) b467429
private theorem b122500 : Bounded 122500 :=
  step 122500 311618 (join (pp p2 2) (join (pp p5 4) (pp p7 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b311618

private theorem b895247 : Bounded 895247 :=
  finish 895247 p895247 (by decide)
private theorem b882743 : Bounded 882743 :=
  step 882743 895247 (join (pp p71 1) (pp p12433 1) (by decide)) (by decide) (by decide) (by decide) b895247
private theorem b809171 : Bounded 809171 :=
  step 809171 882743 (join (pp p11 1) (pp p73561 1) (by decide)) (by decide) (by decide) (by decide) b882743
private theorem b272250 : Bounded 272250 :=
  step 272250 809171 (join (pp p2 1) (join (pp p3 2) (join (pp p5 3) (pp p11 2) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b809171
private theorem b123904 : Bounded 123904 :=
  step 123904 272250 (join (pp p2 10) (pp p11 2) (by decide)) (by decide) (by decide) (by decide) b272250

private theorem b1137263 : Bounded 1137263 :=
  finish 1137263 p1137263 (by decide)
private theorem b1129631 : Bounded 1129631 :=
  step 1129631 1137263 (join (pp p151 1) (pp p7481 1) (by decide)) (by decide) (by decide) (by decide) b1137263
private theorem b964607 : Bounded 964607 :=
  step 964607 1129631 (join (pp p7 1) (join (pp p41 1) (pp p3361 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1129631
private theorem b808703 : Bounded 808703 :=
  step 808703 964607 (join (pp p7 1) (join (pp p23 1) (pp p5023 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b964607
private theorem b322230 : Bounded 322230 :=
  step 322230 808703 (join (pp p2 1) (join (pp p3 1) (join (pp p5 1) (join (pp p23 1) (pp p467 1) (by decide)) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b808703
private theorem b125316 : Bounded 125316 :=
  step 125316 322230 (join (pp p2 2) (join (pp p3 2) (pp p59 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b322230

private theorem b804383 : Bounded 804383 :=
  finish 804383 p804383 (by decide)
private theorem b773711 : Bounded 773711 :=
  step 773711 804383 (join (pp p41 1) (join (pp p113 1) (pp p167 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b804383
private theorem b695519 : Bounded 695519 :=
  step 695519 773711 (join (pp p11 1) (join (pp p53 1) (pp p1193 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b773711
private theorem b248340 : Bounded 248340 :=
  step 248340 695519 (join (pp p2 2) (join (pp p3 1) (join (pp p5 1) (pp p4139 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b695519
private theorem b126736 : Bounded 126736 :=
  step 126736 248340 (join (pp p2 4) (pp p89 2) (by decide)) (by decide) (by decide) (by decide) b248340

private theorem b451103 : Bounded 451103 :=
  finish 451103 p451103 (by decide)
private theorem b225546 : Bounded 225546 :=
  step 225546 451103 (join (pp p2 1) (join (pp p3 1) (pp p37591 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b451103
private theorem b128164 : Bounded 128164 :=
  step 128164 225546 (join (pp p2 2) (pp p179 2) (by decide)) (by decide) (by decide) (by decide) b225546

private theorem b1447343 : Bounded 1447343 :=
  finish 1447343 p1447343 (by decide)
private theorem b1244159 : Bounded 1244159 :=
  step 1244159 1447343 (join (pp p7 2) (pp p25391 1) (by decide)) (by decide) (by decide) (by decide) b1447343
private theorem b476376 : Bounded 476376 :=
  step 476376 1244159 (join (pp p2 3) (join (pp p3 1) (join (pp p23 1) (pp p863 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1244159
private theorem b129600 : Bounded 129600 :=
  step 129600 476376 (join (pp p2 6) (join (pp p3 4) (pp p5 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b476376

private theorem b536609 : Bounded 536609 :=
  finish 536609 p536609 (by decide)
private theorem b230600 : Bounded 230600 :=
  step 230600 536609 (join (pp p2 3) (join (pp p5 2) (pp p1153 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b536609
private theorem b131044 : Bounded 131044 :=
  step 131044 230600 (join (pp p2 2) (pp p181 2) (by decide)) (by decide) (by decide) (by decide) b230600

private theorem b958007 : Bounded 958007 :=
  finish 958007 p958007 (by decide)
private theorem b798335 : Bounded 798335 :=
  step 798335 958007 (join (pp p5 1) (pp p159667 1) (by decide)) (by decide) (by decide) (by decide) b958007
private theorem b323360 : Bounded 323360 :=
  step 323360 798335 (join (pp p2 5) (join (pp p5 1) (join (pp p43 1) (pp p47 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b798335
private theorem b132496 : Bounded 132496 :=
  step 132496 323360 (join (pp p2 4) (join (pp p7 2) (pp p13 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b323360

private theorem b616223 : Bounded 616223 :=
  finish 616223 p616223 (by decide)
private theorem b609839 : Bounded 609839 :=
  step 609839 616223 (join (pp p97 1) (pp p6287 1) (by decide)) (by decide) (by decide) (by decide) b616223
private theorem b344252 : Bounded 344252 :=
  step 344252 609839 (join (pp p2 2) (join (pp p89 1) (pp p967 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b609839
private theorem b133956 : Bounded 133956 :=
  step 133956 344252 (join (pp p2 2) (join (pp p3 2) (pp p61 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b344252

private theorem b643439 : Bounded 643439 :=
  finish 643439 p643439 (by decide)
private theorem b628079 : Bounded 628079 :=
  step 628079 643439 (join (pp p41 1) (pp p15319 1) (by decide)) (by decide) (by decide) (by decide) b643439
private theorem b282582 : Bounded 282582 :=
  step 282582 628079 (join (pp p2 1) (join (pp p3 3) (pp p5233 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b628079
private theorem b135424 : Bounded 135424 :=
  step 135424 282582 (join (pp p2 8) (pp p23 2) (by decide)) (by decide) (by decide) (by decide) b282582

private theorem b952559 : Bounded 952559 :=
  finish 952559 p952559 (by decide)
private theorem b749615 : Bounded 749615 :=
  step 749615 952559 (join (pp p5 1) (join (pp p17 1) (pp p8819 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b952559
private theorem b745559 : Bounded 745559 :=
  step 745559 749615 (join (pp p193 1) (pp p3863 1) (by decide)) (by decide) (by decide) (by decide) b749615
private theorem b607943 : Bounded 607943 :=
  step 607943 745559 (join (pp p7 2) (join (pp p19 1) (pp p653 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b745559
private theorem b506615 : Bounded 506615 :=
  step 506615 607943 (join (pp p5 1) (pp p101323 1) (by decide)) (by decide) (by decide) (by decide) b607943
private theorem b493247 : Bounded 493247 :=
  step 493247 506615 (join (pp p37 1) (pp p13331 1) (by decide)) (by decide) (by decide) (by decide) b506615
private theorem b305318 : Bounded 305318 :=
  step 305318 493247 (join (pp p2 1) (join (pp p13 1) (pp p11743 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b493247
private theorem b136900 : Bounded 136900 :=
  step 136900 305318 (join (pp p2 2) (join (pp p5 2) (pp p37 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b305318

private theorem b951047 : Bounded 951047 :=
  finish 951047 p951047 (by decide)
private theorem b883103 : Bounded 883103 :=
  step 883103 951047 (join (pp p13 1) (pp p67931 1) (by decide)) (by decide) (by decide) (by decide) b951047
private theorem b643895 : Bounded 643895 :=
  step 643895 883103 (join (pp p5 1) (join (pp p7 1) (pp p18397 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b883103
private theorem b631919 : Bounded 631919 :=
  step 631919 643895 (join (pp p53 1) (pp p11923 1) (by decide)) (by decide) (by decide) (by decide) b643895
private theorem b400178 : Bounded 400178 :=
  step 400178 631919 (join (pp p2 1) (join (pp p19 1) (pp p10531 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b631919
private theorem b138384 : Bounded 138384 :=
  step 138384 400178 (join (pp p2 4) (join (pp p3 2) (pp p31 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b400178

private theorem b1163759 : Bounded 1163759 :=
  finish 1163759 p1163759 (by decide)
private theorem b932375 : Bounded 932375 :=
  step 932375 1163759 (join (pp p5 3) (pp p7459 1) (by decide)) (by decide) (by decide) (by decide) b1163759
private theorem b927767 : Bounded 927767 :=
  step 927767 932375 (join (pp p211 1) (pp p4397 1) (by decide)) (by decide) (by decide) (by decide) b932375
private theorem b748175 : Bounded 748175 :=
  step 748175 927767 (join (pp p5 2) (pp p29927 1) (by decide)) (by decide) (by decide) (by decide) b927767
private theorem b740879 : Bounded 740879 :=
  step 740879 748175 (join (pp p103 1) (pp p7193 1) (by decide)) (by decide) (by decide) (by decide) b748175
private theorem b714599 : Bounded 714599 :=
  step 714599 740879 (join (pp p53 1) (join (pp p97 1) (pp p139 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b740879
private theorem b285816 : Bounded 285816 :=
  step 285816 714599 (join (pp p2 3) (join (pp p3 1) (pp p11909 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b714599
private theorem b139876 : Bounded 139876 :=
  step 139876 285816 (join (pp p2 2) (join (pp p11 2) (pp p17 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b285816

private theorem b646271 : Bounded 646271 :=
  finish 646271 p646271 (by decide)
private theorem b286638 : Bounded 286638 :=
  step 286638 646271 (join (pp p2 1) (join (pp p3 1) (join (pp p11 1) (join (pp p43 1) (pp p101 1) (by decide)) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b646271
private theorem b141376 : Bounded 141376 :=
  step 141376 286638 (join (pp p2 6) (pp p47 2) (by decide)) (by decide) (by decide) (by decide) b286638

private theorem b731807 : Bounded 731807 :=
  finish 731807 p731807 (by decide)
private theorem b436106 : Bounded 436106 :=
  step 436106 731807 (join (pp p2 1) (join (pp p11 1) (join (pp p43 1) (pp p461 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b731807
private theorem b142884 : Bounded 142884 :=
  step 142884 436106 (join (pp p2 2) (join (pp p3 6) (pp p7 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b436106

private theorem b954719 : Bounded 954719 :=
  finish 954719 p954719 (by decide)
private theorem b768935 : Bounded 768935 :=
  step 768935 954719 (join (pp p5 1) (join (pp p29 1) (pp p5303 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b954719
private theorem b366140 : Bounded 366140 :=
  step 366140 768935 (join (pp p2 2) (join (pp p5 1) (pp p18307 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b768935
private theorem b144400 : Bounded 144400 :=
  step 144400 366140 (join (pp p2 4) (join (pp p5 2) (pp p19 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b366140

private theorem b633599 : Bounded 633599 :=
  finish 633599 p633599 (by decide)
private theorem b256710 : Bounded 256710 :=
  step 256710 633599 (join (pp p2 1) (join (pp p3 1) (join (pp p5 1) (join (pp p43 1) (pp p199 1) (by decide)) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b633599
private theorem b145924 : Bounded 145924 :=
  step 145924 256710 (join (pp p2 2) (pp p191 2) (by decide)) (by decide) (by decide) (by decide) b256710

private theorem b2157839 : Bounded 2157839 :=
  finish 2157839 p2157839 (by decide)
private theorem b1791935 : Bounded 1791935 :=
  step 1791935 2157839 (join (pp p5 1) (join (pp p443 1) (pp p809 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b2157839
private theorem b1461935 : Bounded 1461935 :=
  step 1461935 1791935 (join (pp p5 1) (join (pp p47 1) (pp p6221 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1791935
private theorem b1107755 : Bounded 1107755 :=
  step 1107755 1461935 (join (pp p5 1) (join (pp p11 2) (pp p1831 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1461935
private theorem b425970 : Bounded 425970 :=
  step 425970 1107755 (join (pp p2 1) (join (pp p3 2) (join (pp p5 1) (pp p4733 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1107755
private theorem b147456 : Bounded 147456 :=
  step 147456 425970 (join (pp p2 14) (pp p3 2) (by decide)) (by decide) (by decide) (by decide) b425970

private theorem b738263 : Bounded 738263 :=
  finish 738263 p738263 (by decide)
private theorem b718799 : Bounded 718799 :=
  step 718799 738263 (join (pp p37 1) (pp p19427 1) (by decide)) (by decide) (by decide) (by decide) b738263
private theorem b715007 : Bounded 715007 :=
  step 715007 718799 (join (pp p199 1) (pp p3593 1) (by decide)) (by decide) (by decide) (by decide) b718799
private theorem b602459 : Bounded 602459 :=
  step 602459 715007 (join (pp p11 2) (join (pp p13 1) (pp p383 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b715007
private theorem b568973 : Bounded 568973 :=
  step 568973 602459 (join (pp p17 1) (pp p33469 1) (by decide)) (by decide) (by decide) (by decide) b602459
private theorem b262100 : Bounded 262100 :=
  step 262100 568973 (join (pp p2 2) (join (pp p5 2) (pp p2621 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b568973
private theorem b148996 : Bounded 148996 :=
  step 148996 262100 (join (pp p2 2) (pp p193 2) (by decide)) (by decide) (by decide) (by decide) b262100

private theorem b519287 : Bounded 519287 :=
  finish 519287 p519287 (by decide)
private theorem b517703 : Bounded 517703 :=
  step 517703 519287 (join (pp p461 1) (pp p1123 1) (by decide)) (by decide) (by decide) (by decide) b519287
private theorem b515759 : Bounded 515759 :=
  step 515759 517703 (join (pp p317 1) (pp p1627 1) (by decide)) (by decide) (by decide) (by decide) b517703
private theorem b294716 : Bounded 294716 :=
  step 294716 515759 (join (pp p2 2) (pp p73679 1) (by decide)) (by decide) (by decide) (by decide) b515759
private theorem b150544 : Bounded 150544 :=
  step 150544 294716 (join (pp p2 4) (pp p97 2) (by decide)) (by decide) (by decide) (by decide) b294716

private theorem b1143071 : Bounded 1143071 :=
  finish 1143071 p1143071 (by decide)
private theorem b947855 : Bounded 947855 :=
  step 947855 1143071 (join (pp p5 1) (join (pp p293 1) (pp p647 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1143071
private theorem b806663 : Bounded 806663 :=
  step 806663 947855 (join (pp p11 1) (join (pp p13 1) (pp p5641 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b947855
private theorem b785399 : Bounded 785399 :=
  step 785399 806663 (join (pp p37 1) (pp p21227 1) (by decide)) (by decide) (by decide) (by decide) b806663
private theorem b777599 : Bounded 777599 :=
  step 777599 785399 (join (pp p101 1) (pp p7699 1) (by decide)) (by decide) (by decide) (by decide) b785399
private theorem b516242 : Bounded 516242 :=
  step 516242 777599 (join (pp p2 1) (join (pp p359 1) (pp p719 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b777599
private theorem b152100 : Bounded 152100 :=
  step 152100 516242 (join (pp p2 2) (join (pp p3 2) (join (pp p5 2) (pp p13 2) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b516242

private theorem b355726 : Bounded 355726 :=
  step 355726 609839 (join (pp p2 1) (join (pp p7 1) (pp p25409 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b609839
private theorem b153664 : Bounded 153664 :=
  step 153664 355726 (join (pp p2 6) (pp p7 4) (by decide)) (by decide) (by decide) (by decide) b355726

private theorem b811799 : Bounded 811799 :=
  finish 811799 p811799 (by decide)
private theorem b807503 : Bounded 807503 :=
  step 807503 811799 (join (pp p197 1) (pp p4099 1) (by decide)) (by decide) (by decide) (by decide) b811799
private theorem b706559 : Bounded 706559 :=
  step 706559 807503 (join (pp p7 1) (pp p100937 1) (by decide)) (by decide) (by decide) (by decide) b807503
private theorem b273048 : Bounded 273048 :=
  step 273048 706559 (join (pp p2 3) (join (pp p3 1) (join (pp p31 1) (pp p367 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b706559
private theorem b155236 : Bounded 155236 :=
  step 155236 273048 (join (pp p2 2) (pp p197 2) (by decide)) (by decide) (by decide) (by decide) b273048

private theorem b2105759 : Bounded 2105759 :=
  finish 2105759 p2105759 (by decide)
private theorem b1835183 : Bounded 1835183 :=
  step 1835183 2105759 (join (pp p7 1) (join (pp p409 1) (pp p641 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b2105759
private theorem b1828991 : Bounded 1828991 :=
  step 1828991 1835183 (join (pp p311 1) (pp p5881 1) (by decide)) (by decide) (by decide) (by decide) b1835183
private theorem b1637999 : Bounded 1637999 :=
  step 1637999 1828991 (join (pp p11 1) (join (pp p43 1) (pp p3463 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1828991
private theorem b1444703 : Bounded 1444703 :=
  step 1444703 1637999 (join (pp p13 1) (join (pp p19 1) (pp p5849 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1637999
private theorem b1414559 : Bounded 1414559 :=
  step 1414559 1444703 (join (pp p47 1) (pp p30097 1) (by decide)) (by decide) (by decide) (by decide) b1444703
private theorem b1380839 : Bounded 1380839 :=
  step 1380839 1414559 (join (pp p41 1) (pp p33679 1) (by decide)) (by decide) (by decide) (by decide) b1414559
private theorem b1334783 : Bounded 1334783 :=
  step 1334783 1380839 (join (pp p29 1) (pp p46027 1) (by decide)) (by decide) (by decide) (by decide) b1380839
private theorem b1086911 : Bounded 1086911 :=
  step 1086911 1334783 (join (pp p7 1) (join (pp p23 1) (join (pp p43 1) (pp p157 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1334783
private theorem b498882 : Bounded 498882 :=
  step 498882 1086911 (join (pp p2 1) (join (pp p3 1) (join (pp p17 1) (join (pp p67 1) (pp p73 1) (by decide)) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1086911
private theorem b156816 : Bounded 156816 :=
  step 156816 498882 (join (pp p2 4) (join (pp p3 4) (pp p11 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b498882

private theorem b702239 : Bounded 702239 :=
  finish 702239 p702239 (by decide)
private theorem b608279 : Bounded 608279 :=
  step 608279 702239 (join (pp p7 1) (join (pp p113 1) (pp p769 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b702239
private theorem b606719 : Bounded 606719 :=
  step 606719 608279 (join (pp p739 1) (pp p821 1) (by decide)) (by decide) (by decide) (by decide) b608279
private theorem b538439 : Bounded 538439 :=
  step 538439 606719 (join (pp p11 1) (join (pp p31 1) (pp p1579 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b606719
private theorem b499967 : Bounded 499967 :=
  step 499967 538439 (join (pp p13 1) (pp p38459 1) (by decide)) (by decide) (by decide) (by decide) b538439
private theorem b417911 : Bounded 417911 :=
  step 417911 499967 (join (pp p13 1) (join (pp p17 1) (join (pp p31 1) (pp p61 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b499967
private theorem b278606 : Bounded 278606 :=
  step 278606 417911 (join (pp p2 1) (pp p139303 1) (by decide)) (by decide) (by decide) (by decide) b417911
private theorem b158404 : Bounded 158404 :=
  step 158404 278606 (join (pp p2 2) (pp p199 2) (by decide)) (by decide) (by decide) (by decide) b278606

private theorem b1221503 : Bounded 1221503 :=
  finish 1221503 p1221503 (by decide)
private theorem b1214951 : Bounded 1214951 :=
  step 1214951 1221503 (join (pp p191 1) (pp p6361 1) (by decide)) (by decide) (by decide) (by decide) b1221503
private theorem b979775 : Bounded 979775 :=
  step 979775 1214951 (join (pp p5 2) (pp p39191 1) (by decide)) (by decide) (by decide) (by decide) b1214951
private theorem b399090 : Bounded 399090 :=
  step 399090 979775 (join (pp p2 1) (join (pp p3 1) (join (pp p5 1) (join (pp p53 1) (pp p251 1) (by decide)) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b979775
private theorem b160000 : Bounded 160000 :=
  step 160000 399090 (join (pp p2 8) (pp p5 4) (by decide)) (by decide) (by decide) (by decide) b399090

private theorem b630863 : Bounded 630863 :=
  finish 630863 p630863 (by decide)
private theorem b622031 : Bounded 622031 :=
  step 622031 630863 (join (pp p71 1) (pp p8761 1) (by decide)) (by decide) (by decide) (by decide) b630863
private theorem b414686 : Bounded 414686 :=
  step 414686 622031 (join (pp p2 1) (pp p207343 1) (by decide)) (by decide) (by decide) (by decide) b622031
private theorem b161604 : Bounded 161604 :=
  step 161604 414686 (join (pp p2 2) (join (pp p3 2) (pp p67 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b414686

private theorem b909089 : Bounded 909089 :=
  finish 909089 p909089 (by decide)
private theorem b319392 : Bounded 319392 :=
  step 319392 909089 (join (pp p2 5) (join (pp p3 2) (pp p1109 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b909089
private theorem b163216 : Bounded 163216 :=
  step 163216 319392 (join (pp p2 4) (pp p101 2) (by decide)) (by decide) (by decide) (by decide) b319392

private theorem b809087 : Bounded 809087 :=
  finish 809087 p809087 (by decide)
private theorem b772799 : Bounded 772799 :=
  step 772799 809087 (join (pp p31 1) (join (pp p97 1) (pp p257 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b809087
private theorem b710879 : Bounded 710879 :=
  step 710879 772799 (join (pp p13 1) (join (pp p149 1) (pp p367 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b772799
private theorem b651629 : Bounded 651629 :=
  step 651629 710879 (join (pp p11 1) (pp p59239 1) (by decide)) (by decide) (by decide) (by decide) b710879
private theorem b347528 : Bounded 347528 :=
  step 347528 651629 (join (pp p2 3) (pp p43441 1) (by decide)) (by decide) (by decide) (by decide) b651629
private theorem b164836 : Bounded 164836 :=
  step 164836 347528 (join (pp p2 2) (join (pp p7 2) (pp p29 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b347528

private theorem b1498319 : Bounded 1498319 :=
  finish 1498319 p1498319 (by decide)
private theorem b1477439 : Bounded 1477439 :=
  step 1477439 1498319 (join (pp p71 1) (pp p20809 1) (by decide)) (by decide) (by decide) (by decide) b1498319
private theorem b506856 : Bounded 506856 :=
  step 506856 1477439 (join (pp p2 3) (join (pp p3 1) (join (pp p7 2) (pp p431 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1477439
private theorem b166464 : Bounded 166464 :=
  step 166464 506856 (join (pp p2 6) (join (pp p3 2) (pp p17 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b506856

private theorem b995903 : Bounded 995903 :=
  finish 995903 p995903 (by decide)
private theorem b373890 : Bounded 373890 :=
  step 373890 995903 (join (pp p2 1) (join (pp p3 1) (join (pp p5 1) (join (pp p11 2) (pp p103 1) (by decide)) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b995903
private theorem b168100 : Bounded 168100 :=
  step 168100 373890 (join (pp p2 2) (join (pp p5 2) (pp p41 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b373890

private theorem b861599 : Bounded 861599 :=
  finish 861599 p861599 (by decide)
private theorem b738479 : Bounded 738479 :=
  step 738479 861599 (join (pp p7 3) (pp p2153 1) (by decide)) (by decide) (by decide) (by decide) b861599
private theorem b692759 : Bounded 692759 :=
  step 692759 738479 (join (pp p19 3) (pp p101 1) (by decide)) (by decide) (by decide) (by decide) b738479
private theorem b689519 : Bounded 689519 :=
  step 689519 692759 (join (pp p229 1) (pp p3011 1) (by decide)) (by decide) (by decide) (by decide) b692759
private theorem b646703 : Bounded 646703 :=
  step 646703 689519 (join (pp p19 1) (join (pp p101 1) (pp p337 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b689519
private theorem b508895 : Bounded 508895 :=
  step 508895 646703 (join (pp p5 1) (join (pp p17 1) (pp p5987 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b646703
private theorem b332102 : Bounded 332102 :=
  step 332102 508895 (join (pp p2 1) (join (pp p47 1) (pp p3533 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b508895
private theorem b169744 : Bounded 169744 :=
  step 169744 332102 (join (pp p2 4) (pp p103 2) (by decide)) (by decide) (by decide) (by decide) b332102

private theorem b1937759 : Bounded 1937759 :=
  finish 1937759 p1937759 (by decide)
private theorem b1608935 : Bounded 1608935 :=
  step 1608935 1937759 (join (pp p5 1) (join (pp p439 1) (pp p733 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1937759
private theorem b1474847 : Bounded 1474847 :=
  step 1474847 1608935 (join (pp p11 1) (pp p134077 1) (by decide)) (by decide) (by decide) (by decide) b1608935
private theorem b1211615 : Bounded 1211615 :=
  step 1211615 1474847 (join (pp p5 1) (join (pp p71 1) (pp p3413 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1474847
private theorem b468390 : Bounded 468390 :=
  step 468390 1211615 (join (pp p2 1) (join (pp p3 1) (join (pp p5 1) (join (pp p13 1) (pp p1201 1) (by decide)) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1211615
private theorem b171396 : Bounded 171396 :=
  step 171396 468390 (join (pp p2 2) (join (pp p3 4) (pp p23 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b468390

private theorem b1170119 : Bounded 1170119 :=
  finish 1170119 p1170119 (by decide)
private theorem b1086527 : Bounded 1086527 :=
  step 1086527 1170119 (join (pp p13 1) (pp p83579 1) (by decide)) (by decide) (by decide) (by decide) b1170119
private theorem b871409 : Bounded 871409 :=
  step 871409 1086527 (join (pp p7 1) (join (pp p11 1) (pp p11317 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1086527
private theorem b374600 : Bounded 374600 :=
  step 374600 871409 (join (pp p2 3) (join (pp p5 2) (pp p1873 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b871409
private theorem b173056 : Bounded 173056 :=
  step 173056 374600 (join (pp p2 10) (pp p13 2) (by decide)) (by decide) (by decide) (by decide) b374600

private theorem b706919 : Bounded 706919 :=
  finish 706919 p706919 (by decide)
private theorem b647999 : Bounded 647999 :=
  step 647999 706919 (join (pp p11 1) (pp p58909 1) (by decide)) (by decide) (by decide) (by decide) b706919
private theorem b354710 : Bounded 354710 :=
  step 354710 647999 (join (pp p2 1) (join (pp p5 1) (join (pp p79 1) (pp p449 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b647999
private theorem b174724 : Bounded 174724 :=
  step 174724 354710 (join (pp p2 2) (join (pp p11 2) (pp p19 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b354710

private theorem b1545473 : Bounded 1545473 :=
  finish 1545473 p1545473 (by decide)
private theorem b712100 : Bounded 712100 :=
  step 712100 1545473 (join (pp p2 2) (join (pp p5 2) (pp p7121 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1545473
private theorem b176400 : Bounded 176400 :=
  step 176400 712100 (join (pp p2 4) (join (pp p3 2) (join (pp p5 2) (pp p7 2) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b712100

private theorem b1035959 : Bounded 1035959 :=
  finish 1035959 p1035959 (by decide)
private theorem b984143 : Bounded 984143 :=
  step 984143 1035959 (join (pp p19 1) (pp p51797 1) (by decide)) (by decide) (by decide) (by decide) b1035959
private theorem b978119 : Bounded 978119 :=
  step 978119 984143 (join (pp p167 1) (pp p5857 1) (by decide)) (by decide) (by decide) (by decide) b984143
private theorem b975839 : Bounded 975839 :=
  step 975839 978119 (join (pp p571 1) (pp p1709 1) (by decide)) (by decide) (by decide) (by decide) b978119
private theorem b909719 : Bounded 909719 :=
  step 909719 975839 (join (pp p23 1) (join (pp p37 1) (pp p1069 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b975839
private theorem b742007 : Bounded 742007 :=
  step 742007 909719 (join (pp p7 2) (join (pp p19 1) (pp p797 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b909719
private theorem b618335 : Bounded 618335 :=
  step 618335 742007 (join (pp p5 1) (pp p123667 1) (by decide)) (by decide) (by decide) (by decide) b742007
private theorem b583967 : Bounded 583967 :=
  step 583967 618335 (join (pp p17 1) (pp p34351 1) (by decide)) (by decide) (by decide) (by decide) b618335
private theorem b570023 : Bounded 570023 :=
  step 570023 583967 (join (pp p41 1) (pp p13903 1) (by decide)) (by decide) (by decide) (by decide) b583967
private theorem b313130 : Bounded 313130 :=
  step 313130 570023 (join (pp p2 1) (join (pp p5 1) (join (pp p173 1) (pp p181 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b570023
private theorem b178084 : Bounded 178084 :=
  step 178084 313130 (join (pp p2 2) (pp p211 2) (by decide)) (by decide) (by decide) (by decide) b313130

private theorem b1789343 : Bounded 1789343 :=
  finish 1789343 p1789343 (by decide)
private theorem b1538159 : Bounded 1538159 :=
  step 1538159 1789343 (join (pp p7 2) (pp p31391 1) (by decide)) (by decide) (by decide) (by decide) b1789343
private theorem b1529147 : Bounded 1529147 :=
  step 1529147 1538159 (join (pp p173 1) (pp p8839 1) (by decide)) (by decide) (by decide) (by decide) b1538159
private theorem b1274285 : Bounded 1274285 :=
  step 1274285 1529147 (join (pp p5 1) (pp p254857 1) (by decide)) (by decide) (by decide) (by decide) b1529147
private theorem b363600 : Bounded 363600 :=
  step 363600 1274285 (join (pp p2 4) (join (pp p3 2) (join (pp p5 2) (pp p101 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1274285
private theorem b179776 : Bounded 179776 :=
  step 179776 363600 (join (pp p2 6) (pp p53 2) (by decide)) (by decide) (by decide) (by decide) b363600

private theorem b1051007 : Bounded 1051007 :=
  finish 1051007 p1051007 (by decide)
private theorem b1008149 : Bounded 1008149 :=
  step 1008149 1051007 (join (pp p41 1) (join (pp p67 1) (pp p367 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1051007
private theorem b465282 : Bounded 465282 :=
  step 465282 1008149 (join (pp p2 1) (join (pp p3 2) (pp p25849 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1008149
private theorem b181476 : Bounded 181476 :=
  step 181476 465282 (join (pp p2 2) (join (pp p3 2) (pp p71 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b465282

private theorem b874103 : Bounded 874103 :=
  finish 874103 p874103 (by decide)
private theorem b870959 : Bounded 870959 :=
  step 870959 874103 (join (pp p307 1) (pp p2837 1) (by decide)) (by decide) (by decide) (by decide) b874103
private theorem b863207 : Bounded 863207 :=
  step 863207 870959 (join (pp p113 1) (pp p7639 1) (by decide)) (by decide) (by decide) (by decide) b870959
private theorem b752543 : Bounded 752543 :=
  step 752543 863207 (join (pp p11 1) (join (pp p37 1) (pp p43 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b863207
private theorem b358266 : Bounded 358266 :=
  step 358266 752543 (join (pp p2 1) (join (pp p3 1) (join (pp p29 2) (pp p71 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b752543
private theorem b183184 : Bounded 183184 :=
  step 183184 358266 (join (pp p2 4) (pp p107 2) (by decide)) (by decide) (by decide) (by decide) b358266

private theorem b2676239 : Bounded 2676239 :=
  finish 2676239 p2676239 (by decide)
private theorem b2484431 : Bounded 2484431 :=
  step 2484431 2676239 (join (pp p17 1) (join (pp p59 1) (pp p2477 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b2676239
private theorem b2322863 : Bounded 2322863 :=
  step 2322863 2484431 (join (pp p17 1) (join (pp p107 1) (pp p1277 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b2484431
private theorem b1996799 : Bounded 1996799 :=
  step 1996799 2322863 (join (pp p7 2) (pp p40751 1) (by decide)) (by decide) (by decide) (by decide) b2322863
private theorem b1864223 : Bounded 1864223 :=
  step 1864223 1996799 (join (pp p19 1) (join (pp p59 1) (pp p1663 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1996799
private theorem b1760639 : Bounded 1760639 :=
  step 1760639 1864223 (join (pp p17 1) (pp p103567 1) (by decide)) (by decide) (by decide) (by decide) b1864223
private theorem b1463399 : Bounded 1463399 :=
  step 1463399 1760639 (join (pp p7 1) (join (pp p19 1) (pp p11003 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1760639
private theorem b1460159 : Bounded 1460159 :=
  step 1460159 1463399 (join (pp p541 1) (pp p2699 1) (by decide)) (by decide) (by decide) (by decide) b1463399
private theorem b1380719 : Bounded 1380719 :=
  step 1380719 1460159 (join (pp p29 1) (join (pp p47 1) (pp p1013 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1460159
private theorem b1377143 : Bounded 1377143 :=
  step 1377143 1380719 (join (pp p439 1) (pp p3137 1) (by decide)) (by decide) (by decide) (by decide) b1380719
private theorem b1374119 : Bounded 1374119 :=
  step 1374119 1377143 (join (pp p557 1) (pp p2467 1) (by decide)) (by decide) (by decide) (by decide) b1377143
private theorem b1361519 : Bounded 1361519 :=
  step 1361519 1374119 (join (pp p109 1) (pp p12491 1) (by decide)) (by decide) (by decide) (by decide) b1374119
private theorem b1009775 : Bounded 1009775 :=
  step 1009775 1361519 (join (pp p5 2) (join (pp p13 2) (pp p239 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1361519
private theorem b967679 : Bounded 967679 :=
  step 967679 1009775 (join (pp p23 1) (pp p42073 1) (by decide)) (by decide) (by decide) (by decide) b1009775
private theorem b410780 : Bounded 410780 :=
  step 410780 967679 (join (pp p2 2) (join (pp p5 1) (join (pp p19 1) (join (pp p23 1) (pp p47 1) (by decide)) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b967679
private theorem b184900 : Bounded 184900 :=
  step 184900 410780 (join (pp p2 2) (join (pp p5 2) (pp p43 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b410780

private theorem b2671367 : Bounded 2671367 :=
  finish 2671367 p2671367 (by decide)
private theorem b2480543 : Bounded 2480543 :=
  step 2480543 2671367 (join (pp p13 1) (pp p190811 1) (by decide)) (by decide) (by decide) (by decide) b2671367
private theorem b1904255 : Bounded 1904255 :=
  step 1904255 2480543 (join (pp p5 1) (join (pp p17 1) (join (pp p43 1) (pp p521 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b2480543
private theorem b1811687 : Bounded 1811687 :=
  step 1811687 1904255 (join (pp p23 1) (join (pp p227 1) (pp p347 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1904255
private theorem b1808663 : Bounded 1808663 :=
  step 1808663 1811687 (join (pp p821 1) (pp p2203 1) (by decide)) (by decide) (by decide) (by decide) b1811687
private theorem b1336775 : Bounded 1336775 :=
  step 1336775 1808663 (join (pp p5 2) (join (pp p11 1) (pp p4861 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1808663
private theorem b1241279 : Bounded 1241279 :=
  step 1241279 1336775 (join (pp p13 1) (pp p95483 1) (by decide)) (by decide) (by decide) (by decide) b1336775
private theorem b558522 : Bounded 558522 :=
  step 558522 1241279 (join (pp p2 1) (join (pp p3 3) (pp p10343 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1241279
private theorem b186624 : Bounded 186624 :=
  step 186624 558522 (join (pp p2 8) (pp p3 6) (by decide)) (by decide) (by decide) (by decide) b558522

private theorem b1897199 : Bounded 1897199 :=
  finish 1897199 p1897199 (by decide)
private theorem b1835063 : Bounded 1835063 :=
  step 1835063 1897199 (join (pp p61 1) (join (pp p67 1) (pp p449 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1897199
private theorem b1636583 : Bounded 1636583 :=
  step 1636583 1835063 (join (pp p13 1) (join (pp p31 2) (pp p131 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1835063
private theorem b1593479 : Bounded 1593479 :=
  step 1593479 1636583 (join (pp p37 1) (pp p43067 1) (by decide)) (by decide) (by decide) (by decide) b1636583
private theorem b1566863 : Bounded 1566863 :=
  step 1566863 1593479 (join (pp p59 1) (pp p26557 1) (by decide)) (by decide) (by decide) (by decide) b1593479
private theorem b1293095 : Bounded 1293095 :=
  step 1293095 1566863 (join (pp p5 1) (join (pp p107 1) (pp p2417 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1566863
private theorem b1200719 : Bounded 1200719 :=
  step 1200719 1293095 (join (pp p13 1) (pp p92363 1) (by decide)) (by decide) (by decide) (by decide) b1293095
private theorem b1050623 : Bounded 1050623 :=
  step 1050623 1200719 (join (pp p7 1) (pp p150089 1) (by decide)) (by decide) (by decide) (by decide) b1200719
private theorem b809255 : Bounded 809255 :=
  step 809255 1050623 (join (pp p5 1) (join (pp p23 1) (join (pp p31 1) (pp p227 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1050623
private theorem b751439 : Bounded 751439 :=
  step 751439 809255 (join (pp p13 1) (pp p57803 1) (by decide)) (by decide) (by decide) (by decide) b809255
private theorem b677039 : Bounded 677039 :=
  step 677039 751439 (join (pp p11 1) (join (pp p61 1) (pp p1009 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b751439
private theorem b596999 : Bounded 596999 :=
  step 596999 677039 (join (pp p13 1) (join (pp p19 1) (pp p2417 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b677039
private theorem b396206 : Bounded 396206 :=
  step 396206 596999 (join (pp p2 1) (join (pp p397 1) (pp p499 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b596999
private theorem b188356 : Bounded 188356 :=
  step 188356 396206 (join (pp p2 2) (join (pp p7 2) (pp p31 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b396206

private theorem b1025807 : Bounded 1025807 :=
  finish 1025807 p1025807 (by decide)
private theorem b945503 : Bounded 945503 :=
  step 945503 1025807 (join (pp p13 1) (join (pp p257 1) (pp p283 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1025807
private theorem b836459 : Bounded 836459 :=
  step 836459 945503 (join (pp p13 1) (join (pp p37 2) (pp p47 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b945503
private theorem b371720 : Bounded 371720 :=
  step 371720 836459 (join (pp p2 3) (join (pp p5 1) (pp p9293 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b836459
private theorem b190096 : Bounded 190096 :=
  step 190096 371720 (join (pp p2 4) (pp p109 2) (by decide)) (by decide) (by decide) (by decide) b371720

private theorem b1030919 : Bounded 1030919 :=
  finish 1030919 p1030919 (by decide)
private theorem b944999 : Bounded 944999 :=
  step 944999 1030919 (join (pp p11 1) (pp p85909 1) (by decide)) (by decide) (by decide) (by decide) b1030919
private theorem b491672 : Bounded 491672 :=
  step 491672 944999 (join (pp p2 3) (join (pp p41 1) (pp p1499 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b944999
private theorem b191844 : Bounded 191844 :=
  step 191844 491672 (join (pp p2 2) (join (pp p3 2) (pp p73 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b491672

private theorem b1588859 : Bounded 1588859 :=
  finish 1588859 p1588859 (by decide)
private theorem b523620 : Bounded 523620 :=
  step 523620 1588859 (join (pp p2 2) (join (pp p3 2) (join (pp p5 1) (pp p2909 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1588859
private theorem b193600 : Bounded 193600 :=
  step 193600 523620 (join (pp p2 6) (join (pp p5 2) (pp p11 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b523620

private theorem b620567 : Bounded 620567 :=
  finish 620567 p620567 (by decide)
private theorem b609023 : Bounded 609023 :=
  step 609023 620567 (join (pp p53 1) (pp p11491 1) (by decide)) (by decide) (by decide) (by decide) b620567
private theorem b393266 : Bounded 393266 :=
  step 393266 609023 (join (pp p2 1) (join (pp p31 1) (pp p6343 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b609023
private theorem b195364 : Bounded 195364 :=
  step 195364 393266 (join (pp p2 2) (join (pp p13 2) (pp p17 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b393266

private theorem b1852559 : Bounded 1852559 :=
  finish 1852559 p1852559 (by decide)
private theorem b1796999 : Bounded 1796999 :=
  step 1796999 1852559 (join (pp p61 1) (join (pp p89 1) (pp p331 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1852559
private theorem b1647239 : Bounded 1647239 :=
  step 1647239 1796999 (join (pp p11 1) (pp p149749 1) (by decide)) (by decide) (by decide) (by decide) b1796999
private theorem b1592303 : Bounded 1592303 :=
  step 1592303 1647239 (join (pp p29 1) (pp p54907 1) (by decide)) (by decide) (by decide) (by decide) b1647239
private theorem b1312895 : Bounded 1312895 :=
  step 1312895 1592303 (join (pp p5 1) (join (pp p97 1) (pp p2707 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1592303
private theorem b1190783 : Bounded 1190783 :=
  step 1190783 1312895 (join (pp p11 1) (join (pp p103 1) (pp p1051 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1312895
private theorem b567020 : Bounded 567020 :=
  step 567020 1190783 (join (pp p2 2) (join (pp p5 1) (pp p28351 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1190783
private theorem b197136 : Bounded 197136 :=
  step 197136 567020 (join (pp p2 4) (join (pp p3 2) (pp p37 2) (by decide)) (by decide)) (by decide) (by decide) (by decide) b567020

private theorem b1498223 : Bounded 1498223 :=
  finish 1498223 p1498223 (by decide)
private theorem b1375751 : Bounded 1375751 :=
  step 1375751 1498223 (join (pp p13 1) (join (pp p97 1) (pp p1091 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1498223
private theorem b1042415 : Bounded 1042415 :=
  step 1042415 1375751 (join (pp p5 1) (join (pp p11 2) (pp p1723 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1375751
private theorem b863735 : Bounded 863735 :=
  step 863735 1042415 (join (pp p5 1) (join (pp p227 1) (pp p761 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1042415
private theorem b855167 : Bounded 855167 :=
  step 855167 863735 (join (pp p101 1) (pp p8467 1) (by decide)) (by decide) (by decide) (by decide) b863735
private theorem b736799 : Bounded 736799 :=
  step 736799 855167 (join (pp p7 1) (join (pp p67 1) (pp p1571 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b855167
private theorem b639359 : Bounded 639359 :=
  step 639359 736799 (join (pp p7 1) (join (pp p149 1) (pp p613 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b736799
private theorem b349670 : Bounded 349670 :=
  step 349670 639359 (join (pp p2 1) (join (pp p5 1) (join (pp p73 1) (pp p479 1) (by decide)) (by decide)) (by decide)) (by decide) (by decide) (by decide) b639359
private theorem b198916 : Bounded 198916 :=
  step 198916 349670 (join (pp p2 2) (pp p223 2) (by decide)) (by decide) (by decide) (by decide) b349670

private theorem b800399 : Bounded 800399 :=
  finish 800399 p800399 (by decide)
private theorem b466886 : Bounded 466886 :=
  step 466886 800399 (join (pp p2 1) (join (pp p7 1) (pp p33349 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b800399
private theorem b200704 : Bounded 200704 :=
  step 200704 466886 (join (pp p2 12) (pp p7 2) (by decide)) (by decide) (by decide) (by decide) b466886

private theorem b2339639 : Bounded 2339639 :=
  finish 2339639 p2339639 (by decide)
private theorem b2222639 : Bounded 2222639 :=
  step 2222639 2339639 (join (pp p19 1) (pp p116981 1) (by decide)) (by decide) (by decide) (by decide) b2339639
private theorem b2087039 : Bounded 2087039 :=
  step 2087039 2222639 (join (pp p17 1) (join (pp p293 1) (pp p419 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b2222639
private theorem b1734719 : Bounded 1734719 :=
  step 1734719 2087039 (join (pp p7 1) (join (pp p19 1) (pp p13043 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b2087039
private theorem b1439015 : Bounded 1439015 :=
  step 1439015 1734719 (join (pp p5 1) (join (pp p277 1) (pp p1039 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1734719
private theorem b1424807 : Bounded 1424807 :=
  step 1424807 1439015 (join (pp p101 1) (pp p14107 1) (by decide)) (by decide) (by decide) (by decide) b1439015
private theorem b1323023 : Bounded 1323023 :=
  step 1323023 1424807 (join (pp p13 1) (pp p101771 1) (by decide)) (by decide) (by decide) (by decide) b1424807
private theorem b661506 : Bounded 661506 :=
  step 661506 1323023 (join (pp p2 1) (join (pp p3 1) (pp p110251 1) (by decide)) (by decide)) (by decide) (by decide) (by decide) b1323023
private theorem b202500 : Bounded 202500 :=
  step 202500 661506 (join (pp p2 2) (join (pp p3 4) (pp p5 4) (by decide)) (by decide)) (by decide) (by decide) (by decide) b661506

end SigmaOrbit409

open SigmaOrbit409

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro m h₁ h₂ h₃ he
  obtain ⟨q,rfl⟩ := (Nat.even_pow.mp he).1
  have lo : 151 ≤ q := by omega
  have hi : q ≤ 225 := by omega
  refine ⟨4017599, ?_⟩
  change Bounded ((q + q) ^ 2)
  clear h₁ h₂ h₃ he
  interval_cases q
  · exact b91204
  · exact b92416
  · exact b93636
  · exact b94864
  · exact b96100
  · exact b97344
  · exact b98596
  · exact b99856
  · exact b101124
  · exact b102400
  · exact b103684
  · exact b104976
  · exact b106276
  · exact b107584
  · exact b108900
  · exact b110224
  · exact b111556
  · exact b112896
  · exact b114244
  · exact b115600
  · exact b116964
  · exact b118336
  · exact b119716
  · exact b121104
  · exact b122500
  · exact b123904
  · exact b125316
  · exact b126736
  · exact b128164
  · exact b129600
  · exact b131044
  · exact b132496
  · exact b133956
  · exact b135424
  · exact b136900
  · exact b138384
  · exact b139876
  · exact b141376
  · exact b142884
  · exact b144400
  · exact b145924
  · exact b147456
  · exact b148996
  · exact b150544
  · exact b152100
  · exact b153664
  · exact b155236
  · exact b156816
  · exact b158404
  · exact b160000
  · exact b161604
  · exact b163216
  · exact b164836
  · exact b166464
  · exact b168100
  · exact b169744
  · exact b171396
  · exact b173056
  · exact b174724
  · exact b176400
  · exact b178084
  · exact b179776
  · exact b181476
  · exact b183184
  · exact b184900
  · exact b186624
  · exact b188356
  · exact b190096
  · exact b191844
  · exact b193600
  · exact b195364
  · exact b197136
  · exact b198916
  · exact b200704
  · exact b202500
