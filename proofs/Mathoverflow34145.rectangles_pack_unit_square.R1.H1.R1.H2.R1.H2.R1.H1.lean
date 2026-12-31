import OMAReductions.R_Mathoverflow34145_rectangles_pack_unit_square_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @iKzN
/-
Use a slicing tree on a 10080 by 5040 grid. Each leaf rounds both dimensions
upward. A horizontal or vertical cut separates *all* leaves on its two sides.
A bit set tracks which indices are covered by a subtree.
-/
namespace GridPacking730

private def cell (q : ℕ) : ℕ := 10079 / q + 1

private inductive Plan where
  | t (i : ℕ)
  | h (left right : Plan)
  | v (lower upper : Plan)

open Plan

private def Plan.width : Plan → ℕ
  | t i => cell (i + 1)
  | h a b => a.width + b.width
  | v a b => max a.width b.width

private def Plan.height : Plan → ℕ
  | t i => cell (i + 2)
  | h a b => max a.height b.height
  | v a b => a.height + b.height

private def Plan.mask : Plan → ℕ
  | t i => 2 ^ i
  | h a b | v a b => a.mask ||| b.mask

private def Packed (s w h : ℕ) : Prop :=
  ∃ x y : ℕ → ℕ,
    (∀ i, s.testBit i = true → x i + cell (i+1) ≤ w ∧ y i + cell (i+2) ≤ h) ∧
    (∀ i j, s.testBit i = true → s.testBit j = true → i ≠ j →
      x i + cell (i+1) ≤ x j ∨ x j + cell (j+1) ≤ x i ∨
      y i + cell (i+2) ≤ y j ∨ y j + cell (j+2) ≤ y i)

-- If both subtrees contain an index, retain its first placement.
private theorem glue {s t a b c d : ℕ} (p : Packed s a b) (q : Packed t c d)
    (dx dy W H : ℕ) (aw : a ≤ W) (bh : b ≤ H) (cw : dx + c ≤ W) (dh : dy + d ≤ H)
    (cut : a ≤ dx ∨ b ≤ dy) : Packed (s ||| t) W H := by
  obtain ⟨x, y, bounds, sep⟩ := p
  obtain ⟨u, v, bounds', sep'⟩ := q
  have right (i : ℕ) (hi : (s ||| t).testBit i = true) (e : ¬s.testBit i = true) :
      t.testBit i = true := by
    simpa [Nat.testBit_or, e] using hi
  refine ⟨fun i => if s.testBit i then x i else dx + u i,
    fun i => if s.testBit i then y i else dy + v i, ?_, ?_⟩
  · intro i hi
    by_cases e : s.testBit i = true
    · simp only [if_pos e]
      exact ⟨(bounds i e).1.trans aw, (bounds i e).2.trans bh⟩
    · simp only [if_neg e]
      have := bounds' i (right i hi e)
      omega
  · intro i j hi hj ne
    by_cases ei : s.testBit i = true <;> by_cases ej : s.testBit j = true
    · simp only [if_pos ei, if_pos ej]
      exact sep i j ei ej ne
    · simp only [if_pos ei, if_neg ej]
      have := bounds i ei
      omega
    · simp only [if_neg ei, if_pos ej]
      have := bounds j ej
      omega
    · simp only [if_neg ei, if_neg ej]
      have := sep' i j (right i hi ei) (right j hj ej) ne
      omega

private theorem sound (p : Plan) : Packed p.mask p.width p.height := by
  induction p with
  | t i =>
    simp only [Packed, Plan.mask, Plan.width, Plan.height, Nat.testBit_two_pow,
      decide_eq_true_eq]
    refine ⟨fun _ => 0, fun _ => 0, ?_, ?_⟩
    · intro j e
      subst j
      simp
    · intro j k ej ek ne
      exact (ne (ej.symm.trans ek)).elim
  | h a b left right =>
    simp only [Plan.mask, Plan.width, Plan.height]
    exact glue left right a.width 0 _ _ (by omega) (by omega) (by omega) (by omega)
      (Or.inl le_rfl)
  | v a b lower upper =>
    simp only [Plan.mask, Plan.width, Plan.height]
    exact glue lower upper 0 a.height _ _ (by omega) (by omega) (by omega) (by omega)
      (Or.inr le_rfl)

private theorem scale {a q b : ℕ} (pos : 0 < q) (e : a + cell q ≤ b) :
    (a : ℝ) / 10080 + 1 / (q : ℝ) ≤ (b : ℝ) / 10080 := by
  have large : 10080 ≤ cell q * q := by
    have := Nat.mod_add_div 10079 q
    have := Nat.mod_lt 10079 pos
    rw [cell, Nat.add_mul, one_mul, Nat.mul_comm (10079 / q)]
    omega
  calc
    _ ≤ (a : ℝ) / 10080 + (cell q : ℝ) / 10080 := by
      apply add_le_add_right
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
      rw [one_mul]
      exact_mod_cast large
    _ ≤ _ := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast e

private def piece1 : Plan :=
  h (t 667) (h (t 668) (h (t 669) (h (t 684) (h (t 685) (h (t 686) (h (t 687) (t 688)))))))

private def piece2 : Plan :=
  h (t 660) (h (t 661) (h (t 662) (h (t 663) (h (t 664) (h (t 665) (h (t 666) piece1))))))

private def piece3 : Plan :=
  h (t 651) (h (t 653) (h (t 655) (h (t 656) (h (t 657) (h (t 658) (h (t 659) piece2))))))

private def piece4 : Plan :=
  h (t 318) (h (t 319) (h (t 320) (h (t 321) (h (t 322) (h (t 323) (h (t 330) (t 503)))))))

private def piece5 : Plan :=
  h (v (t 24) (h (t 313) (h (t 314) (h (t 315) (h (t 316) (h (t 317) piece4)))))) (v (t 56) (v (t 57) (h (t 133) (h (t 134) (v (t 388) (v (t 393) (t 442)))))))

private def piece6 : Plan :=
  h (t 22) (h (v (t 23) (h (t 628) (h (t 637) (h (t 644) (h (t 648) piece3))))) piece5)

private def piece7 : Plan :=
  v (t 279) (v (t 285) (v (t 289) (v (t 290) (v (t 291) (v (t 292) (v (t 293) (t 304)))))))

private def piece8 : Plan :=
  v (h (t 253) (t 266)) (v (h (t 254) (t 267)) (v (h (t 255) (t 268)) (h (t 256) (t 269))))

private def piece9 : Plan :=
  h (v (t 40) (h (t 208) (h (t 210) (h (t 212) (h (t 214) (t 216)))))) (v (t 131) (v (h (t 200) (v (t 374) (t 438))) piece8))

private def piece10 : Plan :=
  v (h (t 34) piece7) (v (h (t 39) (v (t 139) (v (t 142) (v (t 144) (h (t 295) (t 296)))))) piece9)

private def piece11 : Plan :=
  h (t 492) (h (t 494) (h (t 495) (h (t 496) (h (t 497) (h (t 498) (h (t 499) (t 500)))))))

private def piece12 : Plan :=
  v (t 35) (v (t 36) (h (t 478) (h (t 482) (h (t 486) (h (t 488) (h (t 490) piece11))))))

private def piece13 : Plan :=
  h (v (t 27) (h (t 46) (v (t 71) (h (t 137) (t 141))))) (h (v (t 28) (h (t 43) (v (t 85) (t 92)))) piece12)

private def piece14 : Plan :=
  h (t 4) (h (v (t 6) piece6) (v (h (t 7) (v (t 31) piece10)) (h (t 16) piece13)))

private def piece15 : Plan :=
  h (v (t 188) (h (t 561) (h (t 567) (t 571)))) (v (t 190) (h (t 530) (h (t 534) (t 672))))

private def piece16 : Plan :=
  h (v (t 186) (h (t 559) (h (t 565) (t 569)))) (h (v (t 187) (h (t 560) (h (t 566) (t 570)))) piece15)

private def piece17 : Plan :=
  h (v (t 184) (h (t 592) (h (t 595) (t 598)))) (h (v (t 185) (h (t 558) (h (t 564) (t 568)))) piece16)

private def piece18 : Plan :=
  h (v (t 181) (h (t 631) (h (t 640) (t 647)))) (h (v (t 183) (h (t 591) (h (t 594) (t 597)))) piece17)

private def piece19 : Plan :=
  h (t 147) (h (t 148) (h (t 149) (h (t 150) (h (t 151) (h (t 152) (h (t 153) piece18))))))

private def piece20 : Plan :=
  v (t 676) (v (t 677) (v (t 678) (v (t 679) (v (t 680) (v (t 681) (v (t 682) (t 683)))))))

private def piece21 : Plan :=
  h (t 26) (v (t 54) (h (t 58) (v (t 671) (v (t 673) (v (t 674) (v (t 675) piece20))))))

private def piece22 : Plan :=
  h (v (t 8) (h (t 138) (h (t 143) (h (t 145) piece19)))) (v (t 17) (v piece21 (h (t 52) (h (t 53) (t 55)))))

private def piece23 : Plan :=
  h (t 445) (h (t 446) (h (t 447) (h (t 448) (h (t 449) (h (t 450) (h (t 451) (t 452)))))))

private def piece24 : Plan :=
  h (t 431) (h (t 432) (h (t 433) (h (t 434) (h (t 435) (h (t 436) (h (t 444) piece23))))))

private def piece25 : Plan :=
  v (t 19) (h (t 418) (h (t 423) (h (t 426) (h (t 428) (h (t 429) (h (t 430) piece24))))))

private def piece26 : Plan :=
  h (t 226) (h (t 227) (h (t 231) (h (t 232) (h (t 233) (h (t 235) (h (t 236) (t 280)))))))

private def piece27 : Plan :=
  h (t 176) (h (t 177) (h (t 178) (h (t 179) (h (t 180) (v (t 223) (h (t 502) (t 505)))))))

private def piece28 : Plan :=
  v (t 63) (v (t 64) (v (t 65) (h (t 228) (h (t 229) (h (t 230) (v (t 403) (t 532)))))))

private def piece29 : Plan :=
  h (v (t 21) (h (t 154) (h (t 155) piece27))) (h (v (t 25) (h (t 76) (h (t 77) (t 79)))) piece28)

private def piece30 : Plan :=
  h (t 18) (h piece25 (h (v (t 20) (h (t 222) (h (t 224) (h (t 225) piece26)))) piece29))

private def piece31 : Plan :=
  h (v (t 249) (t 284)) (h (v (t 251) (t 271)) (v (t 252) (h (t 273) (v (t 633) (t 642)))))

private def piece32 : Plan :=
  h (v (t 243) (t 288)) (h (v (t 246) (t 278)) (h (v (t 247) (t 282)) (h (v (t 248) (t 283)) piece31)))

private def piece33 : Plan :=
  h (v (t 203) (h (t 377) (t 441))) (h (v (t 241) (t 286)) (h (v (t 242) (t 287)) piece32))

private def piece34 : Plan :=
  h (v (t 199) (h (t 391) (t 406))) (h (v (t 201) (h (t 375) (t 439))) (h (v (t 202) (h (t 376) (t 440))) piece33))

private def piece35 : Plan :=
  h (t 132) (h (v (t 197) (h (t 386) (t 422))) (h (v (t 198) (h (t 390) (t 405))) piece34))

private def piece36 : Plan :=
  h (v (t 191) (h (t 481) (t 485))) (h (v (t 192) (h (t 457) (t 458))) (v (t 420) (v (t 425) (t 427))))

private def piece37 : Plan :=
  h (t 70) (v (h (t 196) (v (t 389) (t 404))) (v (h (t 244) (t 281)) (h (t 245) (t 272))))

private def piece38 : Plan :=
  h (v (t 45) piece37) (v (t 66) (v (t 67) (h (t 166) (h (t 167) (v (t 335) (t 337))))))

private def piece39 : Plan :=
  v (h (t 41) (h (t 42) (v (t 83) (t 87)))) (h (v (t 44) (h (t 73) (v (t 115) (h (t 205) (t 265))))) piece38)

private def piece40 : Plan :=
  v (h (t 29) (v (t 38) (h (t 135) (h (v (t 189) (h (t 480) (t 484))) piece36)))) piece39

private def piece41 : Plan :=
  v (t 168) (v (t 169) (v (t 170) (v (t 171) (v (t 172) (v (t 173) (v (t 174) (t 175)))))))

private def piece42 : Plan :=
  h (t 93) (h (t 94) (h (t 95) (h (t 96) (h (t 97) (h (t 98) (h (t 99) (t 100)))))))

private def piece43 : Plan :=
  v (t 11) (v (h (t 12) (v (t 157) (v (t 160) (v (t 162) (v (t 164) piece41))))) piece42)

private def piece44 : Plan :=
  v (t 219) (v (t 220) (v (t 221) (v (t 237) (v (t 238) (v (t 239) (v (t 240) (t 250)))))))

private def piece45 : Plan :=
  h (t 14) (v (t 209) (v (t 211) (v (t 213) (v (t 215) (v (t 217) (v (t 218) piece44))))))

private def piece46 : Plan :=
  v piece45 (h (t 32) (h (t 33) (v (t 86) (v (t 88) (h (t 136) (v (t 234) (t 324)))))))

private def piece47 : Plan :=
  h (t 539) (h (t 540) (h (t 541) (h (t 542) (h (t 543) (h (t 544) (h (t 545) (t 563)))))))

private def piece48 : Plan :=
  v (t 37) (h (t 529) (h (t 533) (h (t 535) (h (t 536) (h (t 537) (h (t 538) piece47))))))

private def piece49 : Plan :=
  v (t 30) (h piece48 (v (t 158) (v (t 161) (v (t 163) (v (t 165) (h (t 334) (t 336)))))))

private def piece50 : Plan :=
  h (t 50) (v (t 69) (h (t 156) (h (t 159) (v (t 630) (v (t 639) (v (t 646) (t 650)))))))

private def piece51 : Plan :=
  v (h (t 61) (v (t 325) (v (t 326) (v (t 327) (v (t 328) (t 329)))))) (h (t 80) (v (t 146) (t 182)))

private def piece52 : Plan :=
  v (h (t 60) (v (t 359) (v (t 360) (v (t 361) (v (t 362) (v (t 363) (t 437))))))) piece51

private def piece53 : Plan :=
  v (h (t 59) (v (t 387) (v (t 392) (v (t 394) (v (t 395) (v (t 396) (t 397))))))) piece52

private def piece54 : Plan :=
  h (v (t 75) (h (t 372) (h (t 379) (h (t 381) (h (t 383) (t 421)))))) (v (t 193) (v (t 194) (t 195)))

private def piece55 : Plan :=
  h (v (t 72) (h (t 479) (h (t 483) (h (t 487) (h (t 489) (h (t 491) (t 493))))))) (h (v (t 74) (h (t 402) (h (t 407) (h (t 408) (h (t 409) (t 410)))))) piece54)

private def piece56 : Plan :=
  h (t 89) (v (t 629) (v (t 638) (v (t 645) (v (t 649) (v (t 652) (v (t 654) (t 670)))))))

private def piece57 : Plan :=
  v (t 81) (v (t 82) (v (t 84) (v piece56 (h (t 204) (h (t 207) (v (t 348) (t 504)))))))

private def piece58 : Plan :=
  h (v (t 104) (h (t 720) (h (t 724) (t 727)))) (v (t 373) (v (t 380) (v (t 382) (t 384))))

private def piece59 : Plan :=
  h (t 101) (h (t 102) (h (v (t 103) (h (t 719) (h (t 723) (h (t 726) (t 729))))) piece58))

private def piece60 : Plan :=
  v (t 106) (v (t 107) (v (t 108) (v (t 109) (h (t 140) (v (t 419) (v (t 424) (t 443)))))))

private def piece61 : Plan :=
  h (t 117) (h (t 118) (h (t 119) (h (t 120) (h (t 121) (v (t 347) (v (t 349) (t 378)))))))

private def piece62 : Plan :=
  v (t 123) (v (t 124) (v (t 125) (v (t 126) (h (t 206) (v (t 305) (h (t 634) (t 643)))))))

private def piece63 : Plan :=
  h (v (t 263) (t 264)) (v (h (t 270) (v (t 632) (t 641))) (h (t 274) (v (t 593) (t 596))))

private def piece64 : Plan :=
  h (t 128) (h (v (t 257) (t 258)) (h (v (t 259) (t 260)) (h (v (t 261) (t 262)) piece63)))

private def piece65 : Plan :=
  h (t 297) (h (t 298) (h (t 299) (h (t 300) (h (t 301) (h (t 302) (v (t 531) (t 562)))))))

private def piece66 : Plan :=
  v (t 307) (v (t 308) (v (t 309) (v (t 310) (v (t 311) (v (t 312) (v (t 331) (t 332)))))))

private def piece67 : Plan :=
  v (t 340) (v (t 341) (v (t 342) (v (t 343) (v (t 344) (v (t 345) (v (t 346) (t 350)))))))

private def piece68 : Plan :=
  h (t 354) (h (t 355) (h (t 356) (h (t 357) (h (t 358) (h (t 364) (h (t 365) (t 635)))))))

private def piece69 : Plan :=
  h (t 369) (h (t 370) (h (t 371) (h (t 385) (h (t 398) (h (t 399) (h (t 400) (t 401)))))))

private def piece70 : Plan :=
  v (t 414) (v (t 415) (v (t 416) (v (t 417) (v (t 453) (v (t 454) (v (t 455) (t 456)))))))

private def piece71 : Plan :=
  v (t 464) (v (t 465) (v (t 466) (v (t 467) (v (t 468) (v (t 469) (v (t 470) (t 721)))))))

private def piece72 : Plan :=
  h (t 475) (h (t 476) (h (t 477) (h (t 501) (h (t 506) (h (t 507) (h (t 508) (t 509)))))))

private def piece73 : Plan :=
  v (t 515) (v (t 516) (v (t 517) (v (t 518) (v (t 519) (v (t 520) (v (t 521) (t 636)))))))

private def piece74 : Plan :=
  h (t 526) (h (t 527) (h (t 528) (h (t 546) (h (t 547) (h (t 548) (h (t 549) (t 550)))))))

private def piece75 : Plan :=
  v (t 555) (v (t 556) (v (t 557) (v (t 572) (v (t 573) (v (t 574) (v (t 575) (t 576)))))))

private def piece76 : Plan :=
  h (t 581) (h (t 582) (h (t 583) (h (t 584) (h (t 585) (h (t 586) (h (t 587) (t 588)))))))

private def piece77 : Plan :=
  v (t 601) (v (t 602) (v (t 603) (v (t 604) (v (t 605) (v (t 606) (v (t 607) (t 608)))))))

private def piece78 : Plan :=
  h (t 612) (h (t 613) (h (t 614) (h (t 615) (h (t 616) (h (t 617) (h (t 618) (t 619)))))))

private def piece79 : Plan :=
  h (t 624) (h (t 625) (h (t 626) (h (t 627) (h (t 689) (h (t 690) (h (t 691) (t 692)))))))

private def piece80 : Plan :=
  v (t 697) (v (t 698) (v (t 699) (v (t 700) (v (t 701) (v (t 702) (v (t 703) (t 704)))))))

private def piece81 : Plan :=
  v (t 709) (v (t 710) (v (t 711) (v (t 712) (v (t 713) (v (t 714) (v (t 715) (t 716)))))))

private def piece82 : Plan :=
  h (v (t 693) (v (t 694) (v (t 695) (v (t 696) piece80)))) (h (v (t 705) (v (t 706) (v (t 707) (v (t 708) piece81)))) (t 717))

private def piece83 : Plan :=
  v (h (t 609) (h (t 610) (h (t 611) piece78))) (v (h (t 620) (h (t 621) (h (t 622) (h (t 623) piece79)))) piece82)

private def piece84 : Plan :=
  v (h (t 577) (h (t 578) (h (t 579) (h (t 580) piece76)))) (h (v (t 589) (v (t 590) (v (t 599) (v (t 600) piece77)))) piece83)

private def piece85 : Plan :=
  v (h (t 522) (h (t 523) (h (t 524) (h (t 525) piece74)))) (h (v (t 551) (v (t 552) (v (t 553) (v (t 554) piece75)))) piece84)

private def piece86 : Plan :=
  v (h (t 471) (h (t 472) (h (t 473) (h (t 474) piece72)))) (h (v (t 510) (v (t 511) (v (t 512) (v (t 513) (v (t 514) piece73))))) piece85)

private def piece87 : Plan :=
  h (v (t 411) (v (t 412) (v (t 413) piece70))) (h (v (t 459) (v (t 460) (v (t 461) (v (t 462) (v (t 463) piece71))))) piece86)

private def piece88 : Plan :=
  v (h (t 351) (h (t 352) (h (t 353) piece68))) (v (h (t 366) (h (t 367) (h (t 368) piece69))) piece87)

private def piece89 : Plan :=
  h (v (t 303) (v (t 306) piece66)) (h (v (t 333) (v (t 338) (v (t 339) piece67))) piece88)

private def piece90 : Plan :=
  v (h (t 127) piece64) (v (h (t 275) (h (t 276) (h (t 277) (h (t 294) piece65)))) piece89)

private def piece91 : Plan :=
  h (v (t 110) (v (t 111) (v (t 112) (v (t 113) (v (t 114) (t 116)))))) (v piece61 (h (v (t 122) piece62) piece90))

private def piece92 : Plan :=
  h (v (t 78) piece57) (v (h (t 90) (h (t 91) piece59)) (h (v (t 105) piece60) piece91))

private def piece93 : Plan :=
  v (h (t 62) (h (v (t 68) (h (t 718) (h (t 722) (h (t 725) (t 728))))) piece55)) piece92

private def piece94 : Plan :=
  v (h (t 15) piece49) (v (h (t 47) (h (t 48) (h (t 49) piece50))) (h (v (t 51) piece53) piece93))

private def piece95 : Plan :=
  v (h (t 9) (h (v (t 10) (h (t 129) (h (t 130) piece35))) piece40)) (h piece43 (h (v (t 13) piece46) piece94))

private def piece96 : Plan :=
  h (v (t 1) piece14) (v (h (t 2) (v (t 5) piece22)) (h (v (t 3) piece30) piece95))

private def certificate : Plan :=
  piece96


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem fits : certificate.width ≤ 10080 ∧ certificate.height ≤ 5040 ∧
    certificate.mask ||| 1 = 2 ^ 730 - 1 := by
  decide +kernel

private theorem covers (i : ℕ) (lo : 1 ≤ i) (hi : i < 730) :
    certificate.mask.testBit i = true := by
  have one : (1 : ℕ).testBit i = false := by
    rw [show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
    simp [show 0 ≠ i by omega]
  have e := congrArg (fun m : ℕ => m.testBit i) fits.2.2
  simpa only [Nat.testBit_or, one, Bool.or_false, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi] using e

end GridPacking730

open GridPacking730

theorem OMA.solution : OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro N _ hN
  obtain ⟨x, y, bounds, sep⟩ := sound certificate
  refine ⟨fun i => (x i : ℝ) / 10080, fun i => 1 / 2 + (y i : ℝ) / 10080, ?_, ?_⟩
  · intro i lo hi
    have e := bounds i (covers i lo (by omega))
    have X := scale (by omega) (e.1.trans fits.1)
    have Y := scale (by omega) (e.2.trans fits.2.1)
    norm_num at X Y
    refine ⟨by positivity, by simpa using X, le_add_of_nonneg_right (by positivity), ?_⟩
    rw [add_assoc, one_div (↑i + 2 : ℝ)]
    linarith only [Y]
  · intro i j li hi lj hj ne
    rcases sep i j (covers i li (by omega)) (covers j lj (by omega)) ne with e|e|e|e
    · left
      simpa using scale (by omega) e
    · right; left
      simpa using scale (by omega) e
    · right; right; left
      rw [add_assoc]
      exact add_le_add_right (by simpa using scale (by omega) e) _
    · right; right; right
      rw [add_assoc]
      exact add_le_add_right (by simpa using scale (by omega) e) _
