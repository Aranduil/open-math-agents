import OMAReductions.R_mo_347464_R1_H2_R1_H2_R1_H2_R1

-- Credit: @vavo

-- Adapted from @longvvy (#378784), proofs/mo-347464.R1.H2.R1.H1.lean

/-!
Sort each side and put the smaller minimum first, giving pairs (p,s) and (q,r).
For p < q write P = p² - 1, and likewise Q, R, S. With m = PQ and n = Q - P,
the equation implies mR = S(m - nR) with nR < m. Thus Q < 2P and r² ≤ m / n + 1.
We check the possible even p,q,r directly. Only when m - nR divides mR do
we need to test whether the resulting S + 1 is a square.
-/

namespace SmallEven

private def den (a : ℕ) : ℕ := a * a - 1

private def allBelow (n : ℕ) (test : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k prev => test k && prev) n

private def exclude (m n R : ℕ) : Bool :=
  let t := Nat.sub m (Nat.mul n R)
  let u := Nat.mul m R
  !(Nat.beq (Nat.mod u t) 0 && (let x := u / t + 1; Nat.beq (Nat.sqrt x ^ 2) x))

-- Most triples fail divisibility. In that case return the rest of the scan
-- directly, without constructing the square test or a chain of Boolean operators.
private noncomputable def scan (m n j count : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k prev =>
    let r := Nat.mul 2 (Nat.add j k)
    let R := Nat.sub (Nat.mul r r) 1
    let t := Nat.sub m (Nat.mul n R)
    let u := Nat.mul m R
    Bool.rec (motive := fun _ => Bool) prev
      (let x := u / t + 1; (!Nat.beq (Nat.sqrt x ^ 2) x) && prev)
      (Nat.beq (Nat.mod u t) 0)) count

private theorem scan_eq (m n j count : ℕ) :
    scan m n j count = allBelow count (fun k => exclude m n (den (2 * (j + k)))) := by
  induction count with
  | zero => rfl
  | succ k ih =>
    let R := den (2 * (j + k))
    let t := Nat.sub m (Nat.mul n R)
    let u := Nat.mul m R
    let x := u / t + 1
    change Bool.rec (motive := fun _ => Bool) (scan m n j k)
      ((!Nat.beq (Nat.sqrt x ^ 2) x) && scan m n j k)
      (Nat.beq (Nat.mod u t) 0) =
      ((!(Nat.beq (Nat.mod u t) 0 && Nat.beq (Nat.sqrt x ^ 2) x)) &&
        allBelow k (fun a => exclude m n (den (2 * (j + a)))))
    rw [ih]
    cases Nat.beq (Nat.mod u t) 0 <;> rfl

-- The indices i, j, j + k are half of p, q, r. The case k = 0 includes q = r.
private noncomputable def row (i : ℕ) : Bool :=
  let P := den (2 * i)
  allBelow (849 - i) fun h =>
    let j := i + 1 + h
    let Q := den (2 * j)
    let m := P * Q
    let n := Q - P
    Nat.ble (2 * P) Q ||
      scan m n j (Nat.sqrt (m / n + 1) / 2 + 1 - j)

private noncomputable def block (lo len : ℕ) : Bool :=
  allBelow len fun k => row (lo + k)

private theorem allBelow_spec {n : ℕ} {f : ℕ → Bool} (h : allBelow n f = true)
    {i : ℕ} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && allBelow n f) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private theorem block_spec {lo len i : ℕ} (h : block lo len = true)
    (hlo : lo ≤ i) (hhi : i < lo + len) : row i = true := by
  have hu := allBelow_spec h (show i - lo < len by omega)
  simpa only [Nat.add_sub_of_le hlo] using hu

private theorem no_square {m n R s : ℕ} (hs : 14 ≤ s)
    (ht : n * R < m) (he : m * R = den s * (m - n * R))
    (hx : exclude m n R = true) : False := by
  have ht' := Nat.sub_pos_of_lt ht
  have hs' : den s + 1 = s * s := Nat.sub_add_cancel (by nlinarith)
  change (!(Nat.beq ((m * R) % (m - n * R)) 0 &&
    Nat.beq (Nat.sqrt (m * R / (m - n * R) + 1) ^ 2)
      (m * R / (m - n * R) + 1))) = true at hx
  rw [he, Nat.mul_mod_left, Nat.mul_div_cancel _ ht', hs', Nat.sqrt_eq, pow_two,
    Nat.beq_refl, Nat.beq_refl] at hx
  contradiction

private theorem row_spec {i j k : ℕ} (hi : row i = true) (hij : i < j) (hj : j ≤ 849)
    (hjk : j ≤ k)
    (hq : den (2*j) < 2 * den (2*i))
    (hn : den (2*i) < den (2*j))
    (hr : (den (2*j) - den (2*i)) * den (2*k) < den (2*i) * den (2*j)) :
    exclude (den (2*i) * den (2*j)) (den (2*j) - den (2*i)) (den (2*k)) = true := by
  have h := allBelow_spec hi (show j - (i + 1) < 849 - i by omega)
  dsimp only at h
  rw [Nat.add_sub_of_le hij, Bool.or_eq_true, Nat.ble_eq] at h
  replace h := h.resolve_left hq.not_ge
  have hdiv := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hn)).mpr
    ((Nat.mul_comm ..).le.trans hr.le)
  have hroot := Nat.le_sqrt.mpr (show 2*k * (2*k) ≤
      den (2*i) * den (2*j) / (den (2*j) - den (2*i)) + 1 from
    le_trans (b := den (2*k) + 1) (by unfold den; omega) (Nat.add_le_add_right hdiv 1))
  rw [scan_eq] at h
  have hx := allBelow_spec h (i := k - j) (by omega)
  simpa only [Nat.add_sub_of_le hjk] using hx

-- A balanced case split keeps at most eight interval bounds in scope.
set_option maxRecDepth 50000 in
set_option maxHeartbeats 160000000 in
private theorem checked {i : ℕ} (hlo : 7 ≤ i) (hhi : i ≤ 600) : row i = true := by
  by_cases h460 : i < 460
  · by_cases h360 : i < 360
    · by_cases h282 : i < 282
      · by_cases h224 : i < 224
        · by_cases h178 : i < 178
          · by_cases h132 : i < 132
            · by_cases h106 : i < 106
              · exact block_spec (lo := 7) (len := 99) (by decide +kernel) (by omega) (by omega)
              exact block_spec (lo := 106) (len := 26) (by decide +kernel) (by omega) (by omega)
            by_cases h151 : i < 151
            · exact block_spec (lo := 132) (len := 19) (by decide +kernel) (by omega) (by omega)
            by_cases h166 : i < 166
            · exact block_spec (lo := 151) (len := 15) (by decide +kernel) (by omega) (by omega)
            exact block_spec (lo := 166) (len := 12) (by decide +kernel) (by omega) (by omega)
          by_cases h199 : i < 199
          · by_cases h189 : i < 189
            · exact block_spec (lo := 178) (len := 11) (by decide +kernel) (by omega) (by omega)
            exact block_spec (lo := 189) (len := 10) (by decide +kernel) (by omega) (by omega)
          by_cases h208 : i < 208
          · exact block_spec (lo := 199) (len := 9) (by decide +kernel) (by omega) (by omega)
          by_cases h216 : i < 216
          · exact block_spec (lo := 208) (len := 8) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 216) (len := 8) (by decide +kernel) (by omega) (by omega)
        by_cases h256 : i < 256
        · by_cases h238 : i < 238
          · by_cases h231 : i < 231
            · exact block_spec (lo := 224) (len := 7) (by decide +kernel) (by omega) (by omega)
            exact block_spec (lo := 231) (len := 7) (by decide +kernel) (by omega) (by omega)
          by_cases h244 : i < 244
          · exact block_spec (lo := 238) (len := 6) (by decide +kernel) (by omega) (by omega)
          by_cases h250 : i < 250
          · exact block_spec (lo := 244) (len := 6) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 250) (len := 6) (by decide +kernel) (by omega) (by omega)
        by_cases h267 : i < 267
        · by_cases h262 : i < 262
          · exact block_spec (lo := 256) (len := 6) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 262) (len := 5) (by decide +kernel) (by omega) (by omega)
        by_cases h272 : i < 272
        · exact block_spec (lo := 267) (len := 5) (by decide +kernel) (by omega) (by omega)
        by_cases h277 : i < 277
        · exact block_spec (lo := 272) (len := 5) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 277) (len := 5) (by decide +kernel) (by omega) (by omega)
      by_cases h324 : i < 324
      · by_cases h304 : i < 304
        · by_cases h292 : i < 292
          · by_cases h287 : i < 287
            · exact block_spec (lo := 282) (len := 5) (by decide +kernel) (by omega) (by omega)
            exact block_spec (lo := 287) (len := 5) (by decide +kernel) (by omega) (by omega)
          by_cases h296 : i < 296
          · exact block_spec (lo := 292) (len := 4) (by decide +kernel) (by omega) (by omega)
          by_cases h300 : i < 300
          · exact block_spec (lo := 296) (len := 4) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 300) (len := 4) (by decide +kernel) (by omega) (by omega)
        by_cases h312 : i < 312
        · by_cases h308 : i < 308
          · exact block_spec (lo := 304) (len := 4) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 308) (len := 4) (by decide +kernel) (by omega) (by omega)
        by_cases h316 : i < 316
        · exact block_spec (lo := 312) (len := 4) (by decide +kernel) (by omega) (by omega)
        by_cases h320 : i < 320
        · exact block_spec (lo := 316) (len := 4) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 320) (len := 4) (by decide +kernel) (by omega) (by omega)
      by_cases h342 : i < 342
      · by_cases h332 : i < 332
        · by_cases h328 : i < 328
          · exact block_spec (lo := 324) (len := 4) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 328) (len := 4) (by decide +kernel) (by omega) (by omega)
        by_cases h336 : i < 336
        · exact block_spec (lo := 332) (len := 4) (by decide +kernel) (by omega) (by omega)
        by_cases h339 : i < 339
        · exact block_spec (lo := 336) (len := 3) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 339) (len := 3) (by decide +kernel) (by omega) (by omega)
      by_cases h351 : i < 351
      · by_cases h345 : i < 345
        · exact block_spec (lo := 342) (len := 3) (by decide +kernel) (by omega) (by omega)
        by_cases h348 : i < 348
        · exact block_spec (lo := 345) (len := 3) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 348) (len := 3) (by decide +kernel) (by omega) (by omega)
      by_cases h354 : i < 354
      · exact block_spec (lo := 351) (len := 3) (by decide +kernel) (by omega) (by omega)
      by_cases h357 : i < 357
      · exact block_spec (lo := 354) (len := 3) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 357) (len := 3) (by decide +kernel) (by omega) (by omega)
    by_cases h418 : i < 418
    · by_cases h390 : i < 390
      · by_cases h375 : i < 375
        · by_cases h366 : i < 366
          · by_cases h363 : i < 363
            · exact block_spec (lo := 360) (len := 3) (by decide +kernel) (by omega) (by omega)
            exact block_spec (lo := 363) (len := 3) (by decide +kernel) (by omega) (by omega)
          by_cases h369 : i < 369
          · exact block_spec (lo := 366) (len := 3) (by decide +kernel) (by omega) (by omega)
          by_cases h372 : i < 372
          · exact block_spec (lo := 369) (len := 3) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 372) (len := 3) (by decide +kernel) (by omega) (by omega)
        by_cases h381 : i < 381
        · by_cases h378 : i < 378
          · exact block_spec (lo := 375) (len := 3) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 378) (len := 3) (by decide +kernel) (by omega) (by omega)
        by_cases h384 : i < 384
        · exact block_spec (lo := 381) (len := 3) (by decide +kernel) (by omega) (by omega)
        by_cases h387 : i < 387
        · exact block_spec (lo := 384) (len := 3) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 387) (len := 3) (by decide +kernel) (by omega) (by omega)
      by_cases h405 : i < 405
      · by_cases h396 : i < 396
        · by_cases h393 : i < 393
          · exact block_spec (lo := 390) (len := 3) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 393) (len := 3) (by decide +kernel) (by omega) (by omega)
        by_cases h399 : i < 399
        · exact block_spec (lo := 396) (len := 3) (by decide +kernel) (by omega) (by omega)
        by_cases h402 : i < 402
        · exact block_spec (lo := 399) (len := 3) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 402) (len := 3) (by decide +kernel) (by omega) (by omega)
      by_cases h412 : i < 412
      · by_cases h408 : i < 408
        · exact block_spec (lo := 405) (len := 3) (by decide +kernel) (by omega) (by omega)
        by_cases h410 : i < 410
        · exact block_spec (lo := 408) (len := 2) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 410) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h414 : i < 414
      · exact block_spec (lo := 412) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h416 : i < 416
      · exact block_spec (lo := 414) (len := 2) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 416) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h438 : i < 438
    · by_cases h428 : i < 428
      · by_cases h422 : i < 422
        · by_cases h420 : i < 420
          · exact block_spec (lo := 418) (len := 2) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 420) (len := 2) (by decide +kernel) (by omega) (by omega)
        by_cases h424 : i < 424
        · exact block_spec (lo := 422) (len := 2) (by decide +kernel) (by omega) (by omega)
        by_cases h426 : i < 426
        · exact block_spec (lo := 424) (len := 2) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 426) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h432 : i < 432
      · by_cases h430 : i < 430
        · exact block_spec (lo := 428) (len := 2) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 430) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h434 : i < 434
      · exact block_spec (lo := 432) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h436 : i < 436
      · exact block_spec (lo := 434) (len := 2) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 436) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h448 : i < 448
    · by_cases h442 : i < 442
      · by_cases h440 : i < 440
        · exact block_spec (lo := 438) (len := 2) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 440) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h444 : i < 444
      · exact block_spec (lo := 442) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h446 : i < 446
      · exact block_spec (lo := 444) (len := 2) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 446) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h454 : i < 454
    · by_cases h450 : i < 450
      · exact block_spec (lo := 448) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h452 : i < 452
      · exact block_spec (lo := 450) (len := 2) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 452) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h456 : i < 456
    · exact block_spec (lo := 454) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h458 : i < 458
    · exact block_spec (lo := 456) (len := 2) (by decide +kernel) (by omega) (by omega)
    exact block_spec (lo := 458) (len := 2) (by decide +kernel) (by omega) (by omega)
  by_cases h544 : i < 544
  · by_cases h502 : i < 502
    · by_cases h480 : i < 480
      · by_cases h470 : i < 470
        · by_cases h464 : i < 464
          · by_cases h462 : i < 462
            · exact block_spec (lo := 460) (len := 2) (by decide +kernel) (by omega) (by omega)
            exact block_spec (lo := 462) (len := 2) (by decide +kernel) (by omega) (by omega)
          by_cases h466 : i < 466
          · exact block_spec (lo := 464) (len := 2) (by decide +kernel) (by omega) (by omega)
          by_cases h468 : i < 468
          · exact block_spec (lo := 466) (len := 2) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 468) (len := 2) (by decide +kernel) (by omega) (by omega)
        by_cases h474 : i < 474
        · by_cases h472 : i < 472
          · exact block_spec (lo := 470) (len := 2) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 472) (len := 2) (by decide +kernel) (by omega) (by omega)
        by_cases h476 : i < 476
        · exact block_spec (lo := 474) (len := 2) (by decide +kernel) (by omega) (by omega)
        by_cases h478 : i < 478
        · exact block_spec (lo := 476) (len := 2) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 478) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h490 : i < 490
      · by_cases h484 : i < 484
        · by_cases h482 : i < 482
          · exact block_spec (lo := 480) (len := 2) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 482) (len := 2) (by decide +kernel) (by omega) (by omega)
        by_cases h486 : i < 486
        · exact block_spec (lo := 484) (len := 2) (by decide +kernel) (by omega) (by omega)
        by_cases h488 : i < 488
        · exact block_spec (lo := 486) (len := 2) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 488) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h496 : i < 496
      · by_cases h492 : i < 492
        · exact block_spec (lo := 490) (len := 2) (by decide +kernel) (by omega) (by omega)
        by_cases h494 : i < 494
        · exact block_spec (lo := 492) (len := 2) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 494) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h498 : i < 498
      · exact block_spec (lo := 496) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h500 : i < 500
      · exact block_spec (lo := 498) (len := 2) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 500) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h522 : i < 522
    · by_cases h512 : i < 512
      · by_cases h506 : i < 506
        · by_cases h504 : i < 504
          · exact block_spec (lo := 502) (len := 2) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 504) (len := 2) (by decide +kernel) (by omega) (by omega)
        by_cases h508 : i < 508
        · exact block_spec (lo := 506) (len := 2) (by decide +kernel) (by omega) (by omega)
        by_cases h510 : i < 510
        · exact block_spec (lo := 508) (len := 2) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 510) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h516 : i < 516
      · by_cases h514 : i < 514
        · exact block_spec (lo := 512) (len := 2) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 514) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h518 : i < 518
      · exact block_spec (lo := 516) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h520 : i < 520
      · exact block_spec (lo := 518) (len := 2) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 520) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h532 : i < 532
    · by_cases h526 : i < 526
      · by_cases h524 : i < 524
        · exact block_spec (lo := 522) (len := 2) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 524) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h528 : i < 528
      · exact block_spec (lo := 526) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h530 : i < 530
      · exact block_spec (lo := 528) (len := 2) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 530) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h538 : i < 538
    · by_cases h534 : i < 534
      · exact block_spec (lo := 532) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h536 : i < 536
      · exact block_spec (lo := 534) (len := 2) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 536) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h540 : i < 540
    · exact block_spec (lo := 538) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h542 : i < 542
    · exact block_spec (lo := 540) (len := 2) (by decide +kernel) (by omega) (by omega)
    exact block_spec (lo := 542) (len := 2) (by decide +kernel) (by omega) (by omega)
  by_cases h580 : i < 580
  · by_cases h564 : i < 564
    · by_cases h554 : i < 554
      · by_cases h548 : i < 548
        · by_cases h546 : i < 546
          · exact block_spec (lo := 544) (len := 2) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 546) (len := 2) (by decide +kernel) (by omega) (by omega)
        by_cases h550 : i < 550
        · exact block_spec (lo := 548) (len := 2) (by decide +kernel) (by omega) (by omega)
        by_cases h552 : i < 552
        · exact block_spec (lo := 550) (len := 2) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 552) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h558 : i < 558
      · by_cases h556 : i < 556
        · exact block_spec (lo := 554) (len := 2) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 556) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h560 : i < 560
      · exact block_spec (lo := 558) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h562 : i < 562
      · exact block_spec (lo := 560) (len := 2) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 562) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h574 : i < 574
    · by_cases h568 : i < 568
      · by_cases h566 : i < 566
        · exact block_spec (lo := 564) (len := 2) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 566) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h570 : i < 570
      · exact block_spec (lo := 568) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h572 : i < 572
      · exact block_spec (lo := 570) (len := 2) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 572) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h577 : i < 577
    · by_cases h575 : i < 575
      · exact block_spec (lo := 574) (len := 1) (by decide +kernel) (by omega) (by omega)
      by_cases h576 : i < 576
      · exact block_spec (lo := 575) (len := 1) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 576) (len := 1) (by decide +kernel) (by omega) (by omega)
    by_cases h578 : i < 578
    · exact block_spec (lo := 577) (len := 1) (by decide +kernel) (by omega) (by omega)
    by_cases h579 : i < 579
    · exact block_spec (lo := 578) (len := 1) (by decide +kernel) (by omega) (by omega)
    exact block_spec (lo := 579) (len := 1) (by decide +kernel) (by omega) (by omega)
  by_cases h590 : i < 590
  · by_cases h585 : i < 585
    · by_cases h582 : i < 582
      · by_cases h581 : i < 581
        · exact block_spec (lo := 580) (len := 1) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 581) (len := 1) (by decide +kernel) (by omega) (by omega)
      by_cases h583 : i < 583
      · exact block_spec (lo := 582) (len := 1) (by decide +kernel) (by omega) (by omega)
      by_cases h584 : i < 584
      · exact block_spec (lo := 583) (len := 1) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 584) (len := 1) (by decide +kernel) (by omega) (by omega)
    by_cases h587 : i < 587
    · by_cases h586 : i < 586
      · exact block_spec (lo := 585) (len := 1) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 586) (len := 1) (by decide +kernel) (by omega) (by omega)
    by_cases h588 : i < 588
    · exact block_spec (lo := 587) (len := 1) (by decide +kernel) (by omega) (by omega)
    by_cases h589 : i < 589
    · exact block_spec (lo := 588) (len := 1) (by decide +kernel) (by omega) (by omega)
    exact block_spec (lo := 589) (len := 1) (by decide +kernel) (by omega) (by omega)
  by_cases h595 : i < 595
  · by_cases h592 : i < 592
    · by_cases h591 : i < 591
      · exact block_spec (lo := 590) (len := 1) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 591) (len := 1) (by decide +kernel) (by omega) (by omega)
    by_cases h593 : i < 593
    · exact block_spec (lo := 592) (len := 1) (by decide +kernel) (by omega) (by omega)
    by_cases h594 : i < 594
    · exact block_spec (lo := 593) (len := 1) (by decide +kernel) (by omega) (by omega)
    exact block_spec (lo := 594) (len := 1) (by decide +kernel) (by omega) (by omega)
  by_cases h598 : i < 598
  · by_cases h596 : i < 596
    · exact block_spec (lo := 595) (len := 1) (by decide +kernel) (by omega) (by omega)
    by_cases h597 : i < 597
    · exact block_spec (lo := 596) (len := 1) (by decide +kernel) (by omega) (by omega)
    exact block_spec (lo := 597) (len := 1) (by decide +kernel) (by omega) (by omega)
  by_cases h599 : i < 599
  · exact block_spec (lo := 598) (len := 1) (by decide +kernel) (by omega) (by omega)
  by_cases h600 : i < 600
  · exact block_spec (lo := 599) (len := 1) (by decide +kernel) (by omega) (by omega)
  exact block_spec (lo := 600) (len := 1) (by decide +kernel) (by omega) (by omega)

private def balance (p s q r : ℕ) : Prop :=
  (den p + den s) * den q * den r = (den q + den r) * den p * den s

private theorem den_pos {a : ℕ} (ha : 14 ≤ a) : 0 < den a :=
  Nat.sub_pos_of_lt (by nlinarith)

private theorem den_mono {a b : ℕ} (h : a ≤ b) : den a ≤ den b :=
  Nat.sub_le_sub_right (Nat.mul_self_le_mul_self h) 1

-- Move the two terms containing S to the same side, without signed subtraction.
private theorem split_eq {P Q R S : ℕ} (hle : P ≤ Q)
    (h : (P + S) * Q * R = (Q + R) * P * S) :
    P * Q * R + S * ((Q - P) * R) = S * (P * Q) := by
  apply Nat.add_right_cancel (m := S * (P * R))
  calc
    _ = P * Q * R + S * (((Q - P) + P) * R) := by ring
    _ = (P + S) * Q * R := by rw [Nat.sub_add_cancel hle]; ring
    _ = (Q + R) * P * S := h
    _ = _ := by ring

private theorem ordered {p s q r : ℕ}
    (hp : 14 ≤ p) (hs : 14 ≤ s) (hle : p ≤ q) (hqr : q ≤ r) (hmax : p ≤ 1200)
    (ep : Even p) (eq : Even q) (er : Even r) (h : balance p s q r) :
    p = q ∧ s = r := by
  have hP := den_pos hp
  have hQ := den_pos (hp.trans hle)
  have hR := den_pos ((hp.trans hle).trans hqr)
  have he := split_eq (den_mono hle) (S := den s) (R := den r) h
  rcases hle.eq_or_lt with heq | hpq
  · subst q
    rw [Nat.sub_self, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.mul_comm (den s)] at he
    have hr := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hP hP) he
    have hS := den_pos hs
    refine ⟨rfl, Nat.mul_self_inj.mp ?_⟩
    unfold den at hr hS hR
    omega
  have hPQ : den p < den q := by
    have hlt := Nat.mul_self_lt_mul_self hpq
    unfold den at hP ⊢
    omega
  have ht : (den q - den p) * den r < den p * den q := by
    by_contra! hle'
    have := Nat.mul_le_mul_left (den s) hle'
    have := Nat.mul_pos (Nat.mul_pos hP hQ) hR
    omega
  have hcert : den p * den q * den r =
      den s * (den p * den q - (den q - den p) * den r) := by
    rw [Nat.mul_sub, ← he, Nat.add_sub_cancel]
  have h2 : den q < 2 * den p := by
    by_contra! hlarge
    exact ht.not_ge (Nat.mul_le_mul (by omega) (den_mono hqr))
  have hbound : q ≤ 1698 := by
    by_contra! hg
    have hu := den_mono hmax
    have hl := den_mono (show 1699 ≤ q by omega)
    norm_num [den] at hu hl h2
    omega
  obtain ⟨i, rfl⟩ := even_iff_two_dvd.mp ep
  obtain ⟨j, rfl⟩ := even_iff_two_dvd.mp eq
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp er
  exact (no_square hs ht hcert (row_spec (i := i) (j := j) (k := k)
    (checked (by omega) (by omega)) (by omega) (by omega) (by omega) h2 hPQ ht)).elim

private theorem sort_balance (a b c d : ℕ) :
    balance (min a b) (max a b) (min c d) (max c d) ↔ balance a b c d := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd <;>
    simp [balance, hab, hcd, add_comm, mul_assoc, mul_comm, mul_left_comm]

private theorem sort_even {a b : ℕ} (ha : Even a) (hb : Even b) :
    Even (min a b) ∧ Even (max a b) := by
  rcases le_total a b with hab | hab <;> simp [hab, ha, hb]

private theorem sum_den {a b : ℕ} (ha : 14 ≤ a) (hb : 14 ≤ b) :
    a ^ 2 + b ^ 2 - 2 = den a + den b := by
  have ha' := den_pos ha
  have hb' := den_pos hb
  unfold den at *
  rw [pow_two, pow_two]
  omega

end SmallEven

open SmallEven in
theorem OMA.solution : OMA.R_mo_347464_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b c d _ hmax ha hb hc hd ea eb ec ed h
  rw [sum_den ha hb, sum_den hc hd] at h
  simp only [pow_two] at h
  have hsort := (sort_balance a b c d).mpr h
  obtain ⟨e₁, e₂⟩ := sort_even ea eb
  obtain ⟨e₃, e₄⟩ := sort_even ec ed
  have hab := (min_le_left a b).trans (le_max_left a b)
  have hcd := (min_le_left c d).trans (le_max_left c d)
  have hu := (min_le_left a b).trans hmax
  have same : min a b = min c d ∧ max a b = max c d := by
    rcases le_total (min a b) (min c d) with hle | hle
    · exact ordered (le_min ha hb) (ha.trans (le_max_left ..)) hle hcd hu e₁ e₃ e₄ hsort
    · obtain ⟨h₁, h₂⟩ := ordered (le_min hc hd) (hc.trans (le_max_left c d))
        hle hab (hle.trans hu) e₃ e₁ e₂ (Eq.symm hsort)
      exact ⟨h₁.symm, h₂.symm⟩
  clear * - same
  omega
