import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402004

/-!
Proof of `CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.R3.H2.R1.H2.R1.H1`.

For each admissible `q` with `300 < q ≤ 600`, `q % 3 ≠ 2`, and `q % 16 ∉ {4, 5, 9, 11, 13}`,
the 2-adic decompositions `138 + 19683 * q = 2 ^ k * u` (`u` odd) and `3 ^ k * u = 2 ^ e * v + 1`
(`v` odd) are unique. The table `OMA_rows` records `(q, k, u, e, v, m)` for all 138 admissible `q`
in `[301, 600]` (with `m = 0` for the 3 vacuous rows where `39 + 10 * k ≤ 17 * e`, and `m ≤ 114`
for the 135 non-vacuous rows). A single linear sweep checks the decompositions and the even-step
count along the `collatzStep` orbit via a tail-recursive step counter.
-/

open CollatzConjecture

private def OMA_fastStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

private theorem OMA_fastStep_eq (n : ℕ) : OMA_fastStep n = collatzStep n := by
  unfold OMA_fastStep collatzStep
  by_cases h : n % 2 = 0
  · have he : Even n := Nat.even_iff.mpr h
    simp [h, he]
  · have he : ¬ Even n := by rw [Nat.even_iff]; exact h
    simp [h, he]

private def OMA_evAcc : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | x, m + 1, acc => OMA_evAcc (OMA_fastStep x) m (if x % 2 = 0 then acc + 1 else acc)

private theorem OMA_evAcc_add (x m acc : ℕ) :
    OMA_evAcc x m acc = OMA_evAcc x m 0 + acc := by
  induction m generalizing x acc with
  | zero => simp [OMA_evAcc]
  | succ m ih =>
    simp only [OMA_evAcc]
    rw [ih (OMA_fastStep x) (if x % 2 = 0 then acc + 1 else acc),
        ih (OMA_fastStep x) (if x % 2 = 0 then 1 else 0)]
    split_ifs <;> omega

private theorem OMA_evAcc_eq_sum (x m : ℕ) :
    OMA_evAcc x m 0 = ∑ i ∈ Finset.range m, (1 - collatzStep^[i] x % 2) := by
  induction m generalizing x with
  | zero => simp [OMA_evAcc]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    rw [← ih (collatzStep x), ← OMA_fastStep_eq x, OMA_evAcc]
    rw [OMA_evAcc_add (OMA_fastStep x) m (if x % 2 = 0 then 1 else 0)]
    split_ifs <;> omega

private theorem OMA_evAcc_eq_card (x m : ℕ) :
    ((Finset.range m).filter (fun i => collatzStep^[i] x % 2 = 0)).card = OMA_evAcc x m 0 := by
  rw [Finset.card_filter, OMA_evAcc_eq_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> omega

private theorem OMA_pow2_mul_odd_eq {a b x y : ℕ}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (h : 2 ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp at h; exact ⟨rfl, h⟩
    | succ b =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
  | succ a ih =>
    cases b with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
    | succ b =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at h
      have h' : 2 ^ a * x = 2 ^ b * y := by omega
      obtain ⟨hab, hxy⟩ := ih h'
      exact ⟨congrArg Nat.succ hab, hxy⟩

private def OMA_isAdm (q : ℕ) : Bool :=
  decide (q % 3 ≠ 2) &&
    !(decide (q % 16 = 4) || decide (q % 16 = 5) || decide (q % 16 = 9) ||
      decide (q % 16 = 11) || decide (q % 16 = 13))

private def OMA_checkRow (q k u e v m : ℕ) : Bool :=
  (138 + 19683 * q == 2 ^ k * u) &&
  (u % 2 == 1) &&
  (3 ^ k * u == 2 ^ e * v + 1) &&
  (v % 2 == 1) &&
  (decide (39 + 10 * k ≤ 17 * e) ||
    decide (27 * m + 39 + 10 * k ≤ 44 * OMA_evAcc v m 0 + 17 * e))

private def OMA_checkRange : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | _, 0, _ => true
  | q, n + 1, rows =>
    if OMA_isAdm q then
      match rows with
      | [] => false
      | (q', k, u, e, v, m) :: rest =>
        (q == q') && OMA_checkRow q k u e v m && OMA_checkRange (q + 1) n rest
    else
      OMA_checkRange (q + 1) n rows

private theorem OMA_checkRange_sound :
    ∀ (n q : ℕ) (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
      OMA_checkRange q n rows = true →
      ∀ t, q ≤ t → t < q + n → OMA_isAdm t = true →
        ∃ k u e v m, OMA_checkRow t k u e v m = true := by
  intro n
  induction n with
  | zero =>
    intro q rows _ t h1 h2
    omega
  | succ n ih =>
    intro q rows hchk t h1 h2 hadm
    simp only [OMA_checkRange] at hchk
    by_cases hq : OMA_isAdm q = true
    · simp only [hq, ↓reduceIte] at hchk
      cases rows with
      | nil => simp at hchk
      | cons r rest =>
        rcases r with ⟨q', k, u, e, v, m⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨rfl, hrow⟩, hrest⟩ := hchk
        by_cases ht : t = q
        · subst ht; exact ⟨k, u, e, v, m, hrow⟩
        · exact ih (q + 1) rest hrest t (by omega) (by omega) hadm
    · have hqf : OMA_isAdm q = false := Bool.eq_false_iff.mpr hq
      simp only [hqf, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases ht : t = q
      · subst ht; simp [hqf] at hadm
      · exact ih (q + 1) rows hchk t (by omega) (by omega) hadm

private def mkRow (q k e m : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let u := (138 + 19683 * q) / 2 ^ k
  let v := (3 ^ k * u - 1) / 2 ^ e
  (q, k, u, e, v, m)

private def OMA_rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 303 0 1 35, mkRow 304 1 1 15,
  mkRow 306 5 2 27, mkRow 307 0 1 15,
  mkRow 310 2 1 11, mkRow 312 1 1 5,
  mkRow 316 1 2 22, mkRow 318 2 3 4,
  mkRow 319 0 1 10, mkRow 321 0 2 9,
  mkRow 322 4 4 32, mkRow 327 0 1 48,
  mkRow 328 1 1 28, mkRow 330 3 1 16,
  mkRow 334 2 2 5, mkRow 336 1 1 31,
  mkRow 337 0 2 9, mkRow 339 0 1 7,
  mkRow 342 2 1 8, mkRow 343 0 1 12,
  mkRow 346 3 3 14, mkRow 348 1 2 45,
  mkRow 351 0 1 7, mkRow 352 1 1 72,
  mkRow 354 4 1 30, mkRow 355 0 1 30,
  mkRow 358 2 1 18, mkRow 360 1 1 13,
  mkRow 364 1 2 4, mkRow 366 2 2 20,
  mkRow 367 0 1 48, mkRow 369 0 2 63,
  mkRow 370 5 1 36, mkRow 375 0 1 12,
  mkRow 376 1 1 5, mkRow 378 3 2 10,
  mkRow 382 2 3 11, mkRow 384 1 1 23,
  mkRow 385 0 2 14, mkRow 387 0 1 10,
  mkRow 390 2 1 26, mkRow 391 0 1 85,
  mkRow 394 3 1 58, mkRow 396 1 2 17,
  mkRow 399 0 1 12, mkRow 400 1 1 18,
  mkRow 402 8 2 24, mkRow 403 0 1 7,
  mkRow 406 2 1 29, mkRow 408 1 1 46,
  mkRow 412 1 2 9, mkRow 414 2 4 0,
  mkRow 415 0 1 7, mkRow 417 0 2 6,
  mkRow 418 4 1 20, mkRow 423 0 1 46,
  mkRow 424 1 1 15, mkRow 426 3 1 11,
  mkRow 430 2 2 61, mkRow 432 1 1 10,
  mkRow 433 0 2 21, mkRow 435 0 1 12,
  mkRow 438 2 1 26, mkRow 439 0 1 43,
  mkRow 442 3 2 5, mkRow 444 1 2 9,
  mkRow 447 0 1 12, mkRow 448 1 1 13,
  mkRow 450 4 3 31, mkRow 451 0 1 20,
  mkRow 454 2 1 83, mkRow 456 1 1 49,
  mkRow 460 1 2 17, mkRow 462 2 2 12,
  mkRow 463 0 1 33, mkRow 465 0 2 47,
  mkRow 466 6 1 49, mkRow 471 0 1 10,
  mkRow 472 1 1 8, mkRow 474 3 3 12,
  mkRow 478 2 5 0, mkRow 480 1 1 36,
  mkRow 481 0 2 6, mkRow 483 0 1 17,
  mkRow 486 2 1 39, mkRow 487 0 1 108,
  mkRow 490 3 1 16, mkRow 492 1 2 4,
  mkRow 495 0 1 17, mkRow 496 1 1 13,
  mkRow 498 5 1 33, mkRow 499 0 1 17,
  mkRow 502 2 1 16, mkRow 504 1 1 5,
  mkRow 508 1 2 19, mkRow 510 2 3 9,
  mkRow 511 0 1 33, mkRow 513 0 2 16,
  mkRow 514 4 2 29, mkRow 519 0 1 25,
  mkRow 520 1 1 41, mkRow 522 3 1 50,
  mkRow 526 2 2 43, mkRow 528 1 1 20,
  mkRow 529 0 2 24, mkRow 531 0 1 7,
  mkRow 534 2 1 8, mkRow 535 0 1 12,
  mkRow 538 3 5 0, mkRow 540 1 2 7,
  mkRow 543 0 1 7, mkRow 544 1 1 39,
  mkRow 546 4 1 35, mkRow 547 0 1 12,
  mkRow 550 2 1 13, mkRow 552 1 1 44,
  mkRow 556 1 2 4, mkRow 558 2 2 17,
  mkRow 559 0 1 33, mkRow 561 0 2 24,
  mkRow 562 5 2 58, mkRow 567 0 1 28,
  mkRow 568 1 1 5, mkRow 570 3 2 114,
  mkRow 574 2 3 4, mkRow 576 1 1 15,
  mkRow 577 0 2 9, mkRow 579 0 1 15,
  mkRow 582 2 1 75, mkRow 583 0 1 74,
  mkRow 586 3 1 22, mkRow 588 1 2 12,
  mkRow 591 0 1 10, mkRow 592 1 1 23,
  mkRow 594 6 2 20, mkRow 595 0 1 7,
  mkRow 598 2 1 26, mkRow 600 1 1 15
]

private theorem OMA_table_ok : OMA_checkRange 301 300 OMA_rows = true := by
  decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro q k u e v hlo hhi _ h3 h16 hN hu hM hv he
  have hadm : OMA_isAdm q = true := by
    simp only [OMA_isAdm, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨h3, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h16
    exact ⟨⟨⟨⟨h16.1, h16.2.1⟩, h16.2.2.1⟩, h16.2.2.2.1⟩, h16.2.2.2.2⟩
  obtain ⟨k', u', e', v', m, hrow⟩ :=
    OMA_checkRange_sound 300 301 OMA_rows OMA_table_ok q (by omega) (by omega) hadm
  simp only [OMA_checkRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨hN', hu'⟩, hM'⟩, hv'⟩, hineq⟩ := hrow
  have ⟨hk_eq, hu_eq⟩ := OMA_pow2_mul_odd_eq hu hu' (hN.symm.trans hN')
  subst hk_eq
  subst hu_eq
  have hpow : 2 ^ e * v = 2 ^ e' * v' := by omega
  have ⟨he_eq, hv_eq⟩ := OMA_pow2_mul_odd_eq hv hv' hpow
  subst he_eq
  subst hv_eq
  rcases hineq with hvac | hok
  · omega
  · refine ⟨m, ?_⟩
    rw [OMA_evAcc_eq_card]
    exact hok
