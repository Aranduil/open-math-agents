import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R2_H1_R1_H1_R1

namespace OMA_HL_H1_H2

private def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, f => f lo
  | k + 1, lo, f => allPow2 k lo f && allPow2 k (lo + 2 ^ k) f

private lemma allPow2_spec (k lo : ℕ) (f : ℕ → Bool) (h : allPow2 k lo f = true) :
    ∀ n, lo ≤ n → n < lo + 2 ^ k → f n = true := by
  induction k generalizing lo with
  | zero =>
    intro n h1 h2
    have : n = lo := by omega
    subst this; exact h
  | succ k ih =>
    unfold allPow2 at h
    rw [Bool.and_eq_true] at h
    intro n h1 h2
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hlt : n < lo + 2 ^ k
    · exact ih lo h.1 n h1 hlt
    · exact ih (lo + 2 ^ k) h.2 n (by omega) (by omega)

private lemma allPow2_of_forall (k lo : ℕ) (f : ℕ → Bool)
    (h : ∀ n, lo ≤ n → n < lo + 2 ^ k → f n = true) : allPow2 k lo f = true := by
  induction k generalizing lo with
  | zero => exact h lo le_rfl (by omega)
  | succ k ih =>
    unfold allPow2
    rw [Bool.and_eq_true]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    exact ⟨ih lo (fun n h1 h2 => h n h1 (by omega)),
           ih (lo + 2 ^ k) (fun n h1 h2 => h n (by omega) (by omega))⟩

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && allPow2 5 2 fun d => decide (n < d * d) || n % d != 0

private lemma isPrimeB_iff {n : ℕ} (hn : n < 1156) : isPrimeB n = true ↔ n.Prime := by
  constructor
  · intro h
    unfold isPrimeB at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    by_contra hnp
    have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_le : n.minFac * n.minFac ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using this
    have hmf_lt : n.minFac < 2 + 2 ^ 5 := by
      by_contra hge
      have h1 : 34 ≤ n.minFac := by omega
      have h2 : 34 * 34 ≤ n.minFac * n.minFac := Nat.mul_le_mul h1 h1
      omega
    have hchk := allPow2_spec 5 2 _ h.2 n.minFac hmf_p.two_le hmf_lt
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
    rcases hchk with hlt | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    unfold isPrimeB
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hp.two_le, allPow2_of_forall 5 2 _ fun d hd1 _ => ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
    by_cases hlt : n < d * d
    · exact Or.inl hlt
    · right
      intro hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · omega
      · nlinarith

private inductive PiTree where
  | lf (v : ℕ)
  | nd (m : ℕ) (l r : PiTree)

private def PiTree.get : PiTree → ℕ → ℕ
  | .lf v, _ => v
  | .nd m l r, n => if n < m then l.get n else r.get n

private def piT : PiTree :=
  (.nd 300 (.nd 150 (.nd 75 (.nd 37 (.nd 18 (.nd 9 (.nd 4 (.nd 2 (.nd 1 (.lf 0) (.lf 0)) (.nd 3 (.lf 1) (.lf 2))) (.nd 6 (.nd 5 (.lf 2) (.lf 3)) (.nd 7 (.lf 3) (.nd 8 (.lf 4) (.lf 4))))) (.nd 13 (.nd 11 (.nd 10 (.lf 4) (.lf 4)) (.nd 12 (.lf 5) (.lf 5))) (.nd 15 (.nd 14 (.lf 6) (.lf 6)) (.nd 16 (.lf 6) (.nd 17 (.lf 6) (.lf 7)))))) (.nd 27 (.nd 22 (.nd 20 (.nd 19 (.lf 7) (.lf 8)) (.nd 21 (.lf 8) (.lf 8))) (.nd 24 (.nd 23 (.lf 8) (.lf 9)) (.nd 25 (.lf 9) (.nd 26 (.lf 9) (.lf 9))))) (.nd 32 (.nd 29 (.nd 28 (.lf 9) (.lf 9)) (.nd 30 (.lf 10) (.nd 31 (.lf 10) (.lf 11)))) (.nd 34 (.nd 33 (.lf 11) (.lf 11)) (.nd 35 (.lf 11) (.nd 36 (.lf 11) (.lf 11))))))) (.nd 56 (.nd 46 (.nd 41 (.nd 39 (.nd 38 (.lf 12) (.lf 12)) (.nd 40 (.lf 12) (.lf 12))) (.nd 43 (.nd 42 (.lf 13) (.lf 13)) (.nd 44 (.lf 14) (.nd 45 (.lf 14) (.lf 14))))) (.nd 51 (.nd 48 (.nd 47 (.lf 14) (.lf 15)) (.nd 49 (.lf 15) (.nd 50 (.lf 15) (.lf 15)))) (.nd 53 (.nd 52 (.lf 15) (.lf 15)) (.nd 54 (.lf 16) (.nd 55 (.lf 16) (.lf 16)))))) (.nd 65 (.nd 60 (.nd 58 (.nd 57 (.lf 16) (.lf 16)) (.nd 59 (.lf 16) (.lf 17))) (.nd 62 (.nd 61 (.lf 17) (.lf 18)) (.nd 63 (.lf 18) (.nd 64 (.lf 18) (.lf 18))))) (.nd 70 (.nd 67 (.nd 66 (.lf 18) (.lf 18)) (.nd 68 (.lf 19) (.nd 69 (.lf 19) (.lf 19)))) (.nd 72 (.nd 71 (.lf 19) (.lf 20)) (.nd 73 (.lf 20) (.nd 74 (.lf 21) (.lf 21)))))))) (.nd 112 (.nd 93 (.nd 84 (.nd 79 (.nd 77 (.nd 76 (.lf 21) (.lf 21)) (.nd 78 (.lf 21) (.lf 21))) (.nd 81 (.nd 80 (.lf 22) (.lf 22)) (.nd 82 (.lf 22) (.nd 83 (.lf 22) (.lf 23))))) (.nd 88 (.nd 86 (.nd 85 (.lf 23) (.lf 23)) (.nd 87 (.lf 23) (.lf 23))) (.nd 90 (.nd 89 (.lf 23) (.lf 24)) (.nd 91 (.lf 24) (.nd 92 (.lf 24) (.lf 24)))))) (.nd 102 (.nd 97 (.nd 95 (.nd 94 (.lf 24) (.lf 24)) (.nd 96 (.lf 24) (.lf 24))) (.nd 99 (.nd 98 (.lf 25) (.lf 25)) (.nd 100 (.lf 25) (.nd 101 (.lf 25) (.lf 26))))) (.nd 107 (.nd 104 (.nd 103 (.lf 26) (.lf 27)) (.nd 105 (.lf 27) (.nd 106 (.lf 27) (.lf 27)))) (.nd 109 (.nd 108 (.lf 28) (.lf 28)) (.nd 110 (.lf 29) (.nd 111 (.lf 29) (.lf 29))))))) (.nd 131 (.nd 121 (.nd 116 (.nd 114 (.nd 113 (.lf 29) (.lf 30)) (.nd 115 (.lf 30) (.lf 30))) (.nd 118 (.nd 117 (.lf 30) (.lf 30)) (.nd 119 (.lf 30) (.nd 120 (.lf 30) (.lf 30))))) (.nd 126 (.nd 123 (.nd 122 (.lf 30) (.lf 30)) (.nd 124 (.lf 30) (.nd 125 (.lf 30) (.lf 30)))) (.nd 128 (.nd 127 (.lf 30) (.lf 31)) (.nd 129 (.lf 31) (.nd 130 (.lf 31) (.lf 31)))))) (.nd 140 (.nd 135 (.nd 133 (.nd 132 (.lf 32) (.lf 32)) (.nd 134 (.lf 32) (.lf 32))) (.nd 137 (.nd 136 (.lf 32) (.lf 32)) (.nd 138 (.lf 33) (.nd 139 (.lf 33) (.lf 34))))) (.nd 145 (.nd 142 (.nd 141 (.lf 34) (.lf 34)) (.nd 143 (.lf 34) (.nd 144 (.lf 34) (.lf 34)))) (.nd 147 (.nd 146 (.lf 34) (.lf 34)) (.nd 148 (.lf 34) (.nd 149 (.lf 34) (.lf 35))))))))) (.nd 225 (.nd 187 (.nd 168 (.nd 159 (.nd 154 (.nd 152 (.nd 151 (.lf 35) (.lf 36)) (.nd 153 (.lf 36) (.lf 36))) (.nd 156 (.nd 155 (.lf 36) (.lf 36)) (.nd 157 (.lf 36) (.nd 158 (.lf 37) (.lf 37))))) (.nd 163 (.nd 161 (.nd 160 (.lf 37) (.lf 37)) (.nd 162 (.lf 37) (.lf 37))) (.nd 165 (.nd 164 (.lf 38) (.lf 38)) (.nd 166 (.lf 38) (.nd 167 (.lf 38) (.lf 39)))))) (.nd 177 (.nd 172 (.nd 170 (.nd 169 (.lf 39) (.lf 39)) (.nd 171 (.lf 39) (.lf 39))) (.nd 174 (.nd 173 (.lf 39) (.lf 40)) (.nd 175 (.lf 40) (.nd 176 (.lf 40) (.lf 40))))) (.nd 182 (.nd 179 (.nd 178 (.lf 40) (.lf 40)) (.nd 180 (.lf 41) (.nd 181 (.lf 41) (.lf 42)))) (.nd 184 (.nd 183 (.lf 42) (.lf 42)) (.nd 185 (.lf 42) (.nd 186 (.lf 42) (.lf 42))))))) (.nd 206 (.nd 196 (.nd 191 (.nd 189 (.nd 188 (.lf 42) (.lf 42)) (.nd 190 (.lf 42) (.lf 42))) (.nd 193 (.nd 192 (.lf 43) (.lf 43)) (.nd 194 (.lf 44) (.nd 195 (.lf 44) (.lf 44))))) (.nd 201 (.nd 198 (.nd 197 (.lf 44) (.lf 45)) (.nd 199 (.lf 45) (.nd 200 (.lf 46) (.lf 46)))) (.nd 203 (.nd 202 (.lf 46) (.lf 46)) (.nd 204 (.lf 46) (.nd 205 (.lf 46) (.lf 46)))))) (.nd 215 (.nd 210 (.nd 208 (.nd 207 (.lf 46) (.lf 46)) (.nd 209 (.lf 46) (.lf 46))) (.nd 212 (.nd 211 (.lf 46) (.lf 47)) (.nd 213 (.lf 47) (.nd 214 (.lf 47) (.lf 47))))) (.nd 220 (.nd 217 (.nd 216 (.lf 47) (.lf 47)) (.nd 218 (.lf 47) (.nd 219 (.lf 47) (.lf 47)))) (.nd 222 (.nd 221 (.lf 47) (.lf 47)) (.nd 223 (.lf 47) (.nd 224 (.lf 48) (.lf 48)))))))) (.nd 262 (.nd 243 (.nd 234 (.nd 229 (.nd 227 (.nd 226 (.lf 48) (.lf 48)) (.nd 228 (.lf 49) (.lf 49))) (.nd 231 (.nd 230 (.lf 50) (.lf 50)) (.nd 232 (.lf 50) (.nd 233 (.lf 50) (.lf 51))))) (.nd 238 (.nd 236 (.nd 235 (.lf 51) (.lf 51)) (.nd 237 (.lf 51) (.lf 51))) (.nd 240 (.nd 239 (.lf 51) (.lf 52)) (.nd 241 (.lf 52) (.nd 242 (.lf 53) (.lf 53)))))) (.nd 252 (.nd 247 (.nd 245 (.nd 244 (.lf 53) (.lf 53)) (.nd 246 (.lf 53) (.lf 53))) (.nd 249 (.nd 248 (.lf 53) (.lf 53)) (.nd 250 (.lf 53) (.nd 251 (.lf 53) (.lf 54))))) (.nd 257 (.nd 254 (.nd 253 (.lf 54) (.lf 54)) (.nd 255 (.lf 54) (.nd 256 (.lf 54) (.lf 54)))) (.nd 259 (.nd 258 (.lf 55) (.lf 55)) (.nd 260 (.lf 55) (.nd 261 (.lf 55) (.lf 55))))))) (.nd 281 (.nd 271 (.nd 266 (.nd 264 (.nd 263 (.lf 55) (.lf 56)) (.nd 265 (.lf 56) (.lf 56))) (.nd 268 (.nd 267 (.lf 56) (.lf 56)) (.nd 269 (.lf 56) (.nd 270 (.lf 57) (.lf 57))))) (.nd 276 (.nd 273 (.nd 272 (.lf 58) (.lf 58)) (.nd 274 (.lf 58) (.nd 275 (.lf 58) (.lf 58)))) (.nd 278 (.nd 277 (.lf 58) (.lf 59)) (.nd 279 (.lf 59) (.nd 280 (.lf 59) (.lf 59)))))) (.nd 290 (.nd 285 (.nd 283 (.nd 282 (.lf 60) (.lf 60)) (.nd 284 (.lf 61) (.lf 61))) (.nd 287 (.nd 286 (.lf 61) (.lf 61)) (.nd 288 (.lf 61) (.nd 289 (.lf 61) (.lf 61))))) (.nd 295 (.nd 292 (.nd 291 (.lf 61) (.lf 61)) (.nd 293 (.lf 61) (.nd 294 (.lf 62) (.lf 62)))) (.nd 297 (.nd 296 (.lf 62) (.lf 62)) (.nd 298 (.lf 62) (.nd 299 (.lf 62) (.lf 62)))))))))) (.nd 450 (.nd 375 (.nd 337 (.nd 318 (.nd 309 (.nd 304 (.nd 302 (.nd 301 (.lf 62) (.lf 62)) (.nd 303 (.lf 62) (.lf 62))) (.nd 306 (.nd 305 (.lf 62) (.lf 62)) (.nd 307 (.lf 62) (.nd 308 (.lf 63) (.lf 63))))) (.nd 313 (.nd 311 (.nd 310 (.lf 63) (.lf 63)) (.nd 312 (.lf 64) (.lf 64))) (.nd 315 (.nd 314 (.lf 65) (.lf 65)) (.nd 316 (.lf 65) (.nd 317 (.lf 65) (.lf 66)))))) (.nd 327 (.nd 322 (.nd 320 (.nd 319 (.lf 66) (.lf 66)) (.nd 321 (.lf 66) (.lf 66))) (.nd 324 (.nd 323 (.lf 66) (.lf 66)) (.nd 325 (.lf 66) (.nd 326 (.lf 66) (.lf 66))))) (.nd 332 (.nd 329 (.nd 328 (.lf 66) (.lf 66)) (.nd 330 (.lf 66) (.nd 331 (.lf 66) (.lf 67)))) (.nd 334 (.nd 333 (.lf 67) (.lf 67)) (.nd 335 (.lf 67) (.nd 336 (.lf 67) (.lf 67))))))) (.nd 356 (.nd 346 (.nd 341 (.nd 339 (.nd 338 (.lf 68) (.lf 68)) (.nd 340 (.lf 68) (.lf 68))) (.nd 343 (.nd 342 (.lf 68) (.lf 68)) (.nd 344 (.lf 68) (.nd 345 (.lf 68) (.lf 68))))) (.nd 351 (.nd 348 (.nd 347 (.lf 68) (.lf 69)) (.nd 349 (.lf 69) (.nd 350 (.lf 70) (.lf 70)))) (.nd 353 (.nd 352 (.lf 70) (.lf 70)) (.nd 354 (.lf 71) (.nd 355 (.lf 71) (.lf 71)))))) (.nd 365 (.nd 360 (.nd 358 (.nd 357 (.lf 71) (.lf 71)) (.nd 359 (.lf 71) (.lf 72))) (.nd 362 (.nd 361 (.lf 72) (.lf 72)) (.nd 363 (.lf 72) (.nd 364 (.lf 72) (.lf 72))))) (.nd 370 (.nd 367 (.nd 366 (.lf 72) (.lf 72)) (.nd 368 (.lf 73) (.nd 369 (.lf 73) (.lf 73)))) (.nd 372 (.nd 371 (.lf 73) (.lf 73)) (.nd 373 (.lf 73) (.nd 374 (.lf 74) (.lf 74)))))))) (.nd 412 (.nd 393 (.nd 384 (.nd 379 (.nd 377 (.nd 376 (.lf 74) (.lf 74)) (.nd 378 (.lf 74) (.lf 74))) (.nd 381 (.nd 380 (.lf 75) (.lf 75)) (.nd 382 (.lf 75) (.nd 383 (.lf 75) (.lf 76))))) (.nd 388 (.nd 386 (.nd 385 (.lf 76) (.lf 76)) (.nd 387 (.lf 76) (.lf 76))) (.nd 390 (.nd 389 (.lf 76) (.lf 77)) (.nd 391 (.lf 77) (.nd 392 (.lf 77) (.lf 77)))))) (.nd 402 (.nd 397 (.nd 395 (.nd 394 (.lf 77) (.lf 77)) (.nd 396 (.lf 77) (.lf 77))) (.nd 399 (.nd 398 (.lf 78) (.lf 78)) (.nd 400 (.lf 78) (.nd 401 (.lf 78) (.lf 79))))) (.nd 407 (.nd 404 (.nd 403 (.lf 79) (.lf 79)) (.nd 405 (.lf 79) (.nd 406 (.lf 79) (.lf 79)))) (.nd 409 (.nd 408 (.lf 79) (.lf 79)) (.nd 410 (.lf 80) (.nd 411 (.lf 80) (.lf 80))))))) (.nd 431 (.nd 421 (.nd 416 (.nd 414 (.nd 413 (.lf 80) (.lf 80)) (.nd 415 (.lf 80) (.lf 80))) (.nd 418 (.nd 417 (.lf 80) (.lf 80)) (.nd 419 (.lf 80) (.nd 420 (.lf 81) (.lf 81))))) (.nd 426 (.nd 423 (.nd 422 (.lf 82) (.lf 82)) (.nd 424 (.lf 82) (.nd 425 (.lf 82) (.lf 82)))) (.nd 428 (.nd 427 (.lf 82) (.lf 82)) (.nd 429 (.lf 82) (.nd 430 (.lf 82) (.lf 82)))))) (.nd 440 (.nd 435 (.nd 433 (.nd 432 (.lf 83) (.lf 83)) (.nd 434 (.lf 84) (.lf 84))) (.nd 437 (.nd 436 (.lf 84) (.lf 84)) (.nd 438 (.lf 84) (.nd 439 (.lf 84) (.lf 85))))) (.nd 445 (.nd 442 (.nd 441 (.lf 85) (.lf 85)) (.nd 443 (.lf 85) (.nd 444 (.lf 86) (.lf 86)))) (.nd 447 (.nd 446 (.lf 86) (.lf 86)) (.nd 448 (.lf 86) (.nd 449 (.lf 86) (.lf 87))))))))) (.nd 525 (.nd 487 (.nd 468 (.nd 459 (.nd 454 (.nd 452 (.nd 451 (.lf 87) (.lf 87)) (.nd 453 (.lf 87) (.lf 87))) (.nd 456 (.nd 455 (.lf 87) (.lf 87)) (.nd 457 (.lf 87) (.nd 458 (.lf 88) (.lf 88))))) (.nd 463 (.nd 461 (.nd 460 (.lf 88) (.lf 88)) (.nd 462 (.lf 89) (.lf 89))) (.nd 465 (.nd 464 (.lf 90) (.lf 90)) (.nd 466 (.lf 90) (.nd 467 (.lf 90) (.lf 91)))))) (.nd 477 (.nd 472 (.nd 470 (.nd 469 (.lf 91) (.lf 91)) (.nd 471 (.lf 91) (.lf 91))) (.nd 474 (.nd 473 (.lf 91) (.lf 91)) (.nd 475 (.lf 91) (.nd 476 (.lf 91) (.lf 91))))) (.nd 482 (.nd 479 (.nd 478 (.lf 91) (.lf 91)) (.nd 480 (.lf 92) (.nd 481 (.lf 92) (.lf 92)))) (.nd 484 (.nd 483 (.lf 92) (.lf 92)) (.nd 485 (.lf 92) (.nd 486 (.lf 92) (.lf 92))))))) (.nd 506 (.nd 496 (.nd 491 (.nd 489 (.nd 488 (.lf 93) (.lf 93)) (.nd 490 (.lf 93) (.lf 93))) (.nd 493 (.nd 492 (.lf 94) (.lf 94)) (.nd 494 (.lf 94) (.nd 495 (.lf 94) (.lf 94))))) (.nd 501 (.nd 498 (.nd 497 (.lf 94) (.lf 94)) (.nd 499 (.lf 94) (.nd 500 (.lf 95) (.lf 95)))) (.nd 503 (.nd 502 (.lf 95) (.lf 95)) (.nd 504 (.lf 96) (.nd 505 (.lf 96) (.lf 96)))))) (.nd 515 (.nd 510 (.nd 508 (.nd 507 (.lf 96) (.lf 96)) (.nd 509 (.lf 96) (.lf 97))) (.nd 512 (.nd 511 (.lf 97) (.lf 97)) (.nd 513 (.lf 97) (.nd 514 (.lf 97) (.lf 97))))) (.nd 520 (.nd 517 (.nd 516 (.lf 97) (.lf 97)) (.nd 518 (.lf 97) (.nd 519 (.lf 97) (.lf 97)))) (.nd 522 (.nd 521 (.lf 97) (.lf 98)) (.nd 523 (.lf 98) (.nd 524 (.lf 99) (.lf 99)))))))) (.nd 563 (.nd 544 (.nd 534 (.nd 529 (.nd 527 (.nd 526 (.lf 99) (.lf 99)) (.nd 528 (.lf 99) (.lf 99))) (.nd 531 (.nd 530 (.lf 99) (.lf 99)) (.nd 532 (.lf 99) (.nd 533 (.lf 99) (.lf 99))))) (.nd 539 (.nd 536 (.nd 535 (.lf 99) (.lf 99)) (.nd 537 (.lf 99) (.nd 538 (.lf 99) (.lf 99)))) (.nd 541 (.nd 540 (.lf 99) (.lf 99)) (.nd 542 (.lf 100) (.nd 543 (.lf 100) (.lf 100)))))) (.nd 553 (.nd 548 (.nd 546 (.nd 545 (.lf 100) (.lf 100)) (.nd 547 (.lf 100) (.lf 101))) (.nd 550 (.nd 549 (.lf 101) (.lf 101)) (.nd 551 (.lf 101) (.nd 552 (.lf 101) (.lf 101))))) (.nd 558 (.nd 555 (.nd 554 (.lf 101) (.lf 101)) (.nd 556 (.lf 101) (.nd 557 (.lf 101) (.lf 102)))) (.nd 560 (.nd 559 (.lf 102) (.lf 102)) (.nd 561 (.lf 102) (.nd 562 (.lf 102) (.lf 102))))))) (.nd 582 (.nd 572 (.nd 567 (.nd 565 (.nd 564 (.lf 103) (.lf 103)) (.nd 566 (.lf 103) (.lf 103))) (.nd 569 (.nd 568 (.lf 103) (.lf 103)) (.nd 570 (.lf 104) (.nd 571 (.lf 104) (.lf 105))))) (.nd 577 (.nd 574 (.nd 573 (.lf 105) (.lf 105)) (.nd 575 (.lf 105) (.nd 576 (.lf 105) (.lf 105)))) (.nd 579 (.nd 578 (.lf 106) (.lf 106)) (.nd 580 (.lf 106) (.nd 581 (.lf 106) (.lf 106)))))) (.nd 591 (.nd 586 (.nd 584 (.nd 583 (.lf 106) (.lf 106)) (.nd 585 (.lf 106) (.lf 106))) (.nd 588 (.nd 587 (.lf 106) (.lf 107)) (.nd 589 (.lf 107) (.nd 590 (.lf 107) (.lf 107))))) (.nd 596 (.nd 593 (.nd 592 (.lf 107) (.lf 107)) (.nd 594 (.lf 108) (.nd 595 (.lf 108) (.lf 108)))) (.nd 598 (.nd 597 (.lf 108) (.lf 108)) (.nd 599 (.lf 108) (.nd 600 (.lf 109) (.lf 109)))))))))))

private lemma piT_zero : piT.get 0 = 0 := by decide

private lemma piT_step :
    allPow2 10 0 (fun n =>
      decide (600 ≤ n) || piT.get (n + 1) == piT.get n + if isPrimeB (n + 1) then 1 else 0) = true := by decide

private lemma piT_eq (n : ℕ) (hn : n ≤ 600) : piT.get n = Nat.primeCounting n := by
  induction n with
  | zero =>
    rw [piT_zero]
    simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, Nat.not_prime_zero]
  | succ n ih =>
    have hstep := allPow2_spec 10 0 _ piT_step n (Nat.zero_le n) (by omega)
    simp only [decide_eq_false (by omega : ¬ 600 ≤ n), Bool.false_or, beq_iff_eq] at hstep
    rw [hstep, ih (by omega)]
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
    by_cases hp : (n + 1).Prime
    · have hpb : isPrimeB (n + 1) = true := (isPrimeB_iff (by omega)).mpr hp
      simp [hp, hpb]
    · have hpb : isPrimeB (n + 1) = false := by
        cases h : isPrimeB (n + 1)
        · rfl
        · exact absurd ((isPrimeB_iff (by omega)).mp h) hp
      simp [hp, hpb]

private def checkAll : Bool :=
  allPow2 7 0 fun dx =>
    decide (75 ≤ dx) ||
    allPow2 7 0 fun dy =>
      decide (112 ≤ dy) ||
      let x := 151 + 2 * dx
      let y := 76 + 2 * dy
      decide (x ≤ y) || decide (piT.get (x + y) ≤ piT.get x + piT.get y)

private lemma checkAll_ok : checkAll = true := by decide

end OMA_HL_H1_H2

theorem OMA.solution : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R2_H1_R1_H1_R1.H2 := by
  intro x y hxlo hxhi hylo hy2 hx2 hxy hx2y _ _ _
  have hx := OMA_HL_H1_H2.allPow2_spec 7 0 _ OMA_HL_H1_H2.checkAll_ok ((x - 151) / 2) (Nat.zero_le _) (by omega)
  simp only [decide_eq_false (by omega : ¬ 75 ≤ (x - 151) / 2), Bool.false_or] at hx
  have hy := OMA_HL_H1_H2.allPow2_spec 7 0 _ hx ((y - 76) / 2) (Nat.zero_le _) (by omega)
  have hx_eq : 151 + 2 * ((x - 151) / 2) = x := by omega
  have hy_eq : 76 + 2 * ((y - 76) / 2) = y := by omega
  simp only [decide_eq_false (by omega : ¬ 112 ≤ (y - 76) / 2), Bool.false_or,
    hx_eq, hy_eq, Bool.or_eq_true, decide_eq_true_eq] at hy
  rcases hy with hle | hineq
  · omega
  · rw [← OMA_HL_H1_H2.piT_eq (x + y) (by omega), ← OMA_HL_H1_H2.piT_eq x (by omega), ← OMA_HL_H1_H2.piT_eq y (by omega)]
    exact hineq
