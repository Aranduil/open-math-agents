import OMAReductions.R_mo_461569_R2
import Mathlib

-- Step mo-461569.R2.H2: hypothesis H2 of reduction mo-461569.R2
-- Credit: @bdolan02
-- Classical mathematics: D. E. Knuth et al. (STAN-CS-85-1055, Problem 1, 1985) and
--   Mathematics Magazine Problem 1234 (1986), classifying strongly sorted integers above 117.
-- Defining reduction: reductions/mo-461569.R2.lean (PR #180486, @balacccpbule-ux).
-- Statement: statements/mo-461569.lean (@jarrettbranch), MathOverflow 461569.

/-!
# Classification of Strongly Sorted Integers Above 125167

Proves `OMA.R_mo_461569_R2.H2`: every integer `m > 125167` whose base-10 digits and whose square
`m^2`'s base-10 digits are both monotonically non-decreasing (i.e. `List.IsChain (· ≥ ·)` on
`Nat.digits 10 m` and `Nat.digits 10 (m^2)`) belongs to one of the four families:
`3…34`, `3…35`, `16…67`, or `3…36…67`.

Proof structure:
1. **Digit chain and 9-adic helpers**: `digits_div_pow`, no-zero-digit / monotonicity of digits of
   `m` and `m^2`, exact `9 * N` quotient-mod extraction using `10^e % (9 * M) = M`, and prefix
   interval contradictions.
2. **Incremental suffix pruning (`S₁ → … → S₆`)**: Every `m > 125167` has `m % 10^6 ∈ S₆` (36
   survivors). For `m < 10^6`, only the 9 target numbers have monotone squares. For `m ≥ 10^6`,
   21 of the 36 suffixes fail within 1–2 further digits, leaving 15 active run patterns.
3. **Maximal run peeling & carry-window filter**: Peeling the maximal run of `3`s or `6`s writes
   `m = q * 10^k + s` with `3 * s = A * 10^k + c`. The digits of `m^2` around `10^(k-1)` depend
   only on `(s^2 / 10^(k-1)) % 10^r`, `s % 10^(r-1)`, and `q % 10^(r-1)`, bounding `q` to a finite
   set of small prefixes (or continuing to `3^a 6^b 7` / `3^a 5 6^b 7`). Every non-target family
   is refuted either by a 1–3 value leading-digit interval or an exact mod-100/mod-1000 carry
   descent via `9 * m^2`.
-/

namespace StronglySortedH2

/- ### Section 1: Digit chains, 9-adic quotient extraction, and contradiction helpers -/

private lemma digits_div_ten (n : ℕ) : (Nat.digits 10 n).tail = Nat.digits 10 (n / 10) := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [Nat.digits_eq_cons_digits_div (by decide) hn]; rfl

private lemma drop_succ_eq {α : Type*} (l : List α) (k : ℕ) :
    l.drop (k + 1) = l.tail.drop k := by
  cases l <;> simp

private lemma digits_div_pow (n k : ℕ) :
    (Nat.digits 10 n).drop k = Nat.digits 10 (n / 10 ^ k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [drop_succ_eq, digits_div_ten, ih, Nat.div_div_eq_div_mul, pow_succ']

private lemma isChain_div_pow {n : ℕ} (h : List.IsChain (· ≥ ·) (Nat.digits 10 n)) (k : ℕ) :
    List.IsChain (· ≥ ·) (Nat.digits 10 (n / 10 ^ k)) := by
  rw [← digits_div_pow]
  exact h.drop k

private lemma head_ge_last_of_isChain :
    ∀ {l : List ℕ} (hl : l ≠ []), List.IsChain (· ≥ ·) l → l.getLast hl ≤ l.head hl
  | [], hl, _ => absurd rfl hl
  | [_], _, _ => le_rfl
  | a :: b :: t, _, hc => by
    rw [List.isChain_cons_cons] at hc
    have ih := head_ge_last_of_isChain (List.cons_ne_nil b t) hc.2
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b t)] at ih ⊢
    exact ih.trans hc.1

private lemma mod10_pos_of_isChain {n : ℕ} (hn : 0 < n)
    (h : List.IsChain (· ≥ ·) (Nat.digits 10 n)) : 1 ≤ n % 10 := by
  have hne : Nat.digits 10 n ≠ [] := by
    rw [Nat.digits_eq_cons_digits_div (by decide) (by omega)]
    exact List.cons_ne_nil _ _
  have hlast : (Nat.digits 10 n).getLast hne ≠ 0 :=
    Nat.getLast_digit_ne_zero 10 (by omega)
  have hhead : (Nat.digits 10 n).head hne = n % 10 := by
    have hcons := Nat.digits_eq_cons_digits_div (b := 10) (by decide) (by omega : n ≠ 0)
    revert hne
    rw [hcons]
    intro _ _
    rfl
  have hge := head_ge_last_of_isChain hne h
  rw [hhead] at hge
  omega

private lemma digit_pos_of_isChain {n k : ℕ} (hk : 10 ^ k ≤ n)
    (h : List.IsChain (· ≥ ·) (Nat.digits 10 n)) : 1 ≤ (n / 10 ^ k) % 10 :=
  mod10_pos_of_isChain (Nat.div_pos hk (by positivity)) (isChain_div_pow h k)

private lemma digit_mono_of_isChain {n k : ℕ} (hk : 10 ^ (k + 1) ≤ n)
    (h : List.IsChain (· ≥ ·) (Nat.digits 10 n)) :
    (n / 10 ^ (k + 1)) % 10 ≤ (n / 10 ^ k) % 10 := by
  have h1 : 0 < n / 10 ^ k := Nat.div_pos (le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) hk) (by positivity)
  have h2 : 0 < (n / 10 ^ k) / 10 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
    exact Nat.div_pos hk (by positivity)
  have hc := isChain_div_pow h k
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega),
    Nat.digits_eq_cons_digits_div (by decide) (by omega),
    List.isChain_cons_cons] at hc
  have hdiv : (n / 10 ^ k) / 10 = n / 10 ^ (k + 1) := by
    rw [Nat.div_div_eq_div_mul, pow_succ]
  rw [← hdiv]
  exact hc.1

private lemma contra_zero_digit {N k : ℕ} (hN : List.IsChain (· ≥ ·) (Nat.digits 10 N))
    (hk : 10 ^ k ≤ N) (hz : (N / 10 ^ k) % 10 = 0) : False := by
  have := digit_pos_of_isChain hk hN
  omega

private lemma contra_mod100 {N k r : ℕ} (hN : List.IsChain (· ≥ ·) (Nat.digits 10 N))
    (hk : 10 ^ (k + 1) ≤ N) (hr : (N / 10 ^ k) % 100 = r) (hbad : r % 10 < r / 10) : False := by
  have hm := digit_mono_of_isChain hk hN
  have hdiv : (N / 10 ^ (k + 1)) % 10 = ((N / 10 ^ k) % 100) / 10 := by
    have : N / 10 ^ (k + 1) = (N / 10 ^ k) / 10 := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [this]; omega
  have hmod : (N / 10 ^ k) % 10 = ((N / 10 ^ k) % 100) % 10 := by omega
  rw [hdiv, hmod, hr] at hm
  omega

private lemma contra_mod1000 {N k r : ℕ} (hN : List.IsChain (· ≥ ·) (Nat.digits 10 N))
    (hk : 10 ^ (k + 2) ≤ N) (hr : (N / 10 ^ k) % 1000 = r)
    (hbad : (r / 10) % 10 < r / 100 ∨ r % 10 < (r / 10) % 10) : False := by
  have h1 : 10 ^ (k + 1) ≤ N := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hk
  have hm1 := digit_mono_of_isChain h1 hN
  have hm2 := digit_mono_of_isChain hk hN
  have hd1 : N / 10 ^ (k + 1) = (N / 10 ^ k) / 10 := by
    rw [Nat.div_div_eq_div_mul, pow_succ]
  have hd2 : N / 10 ^ (k + 2) = (N / 10 ^ k) / 100 := by
    rw [Nat.div_div_eq_div_mul, show (10 : ℕ) ^ (k + 2) = 10 ^ k * 100 by rw [pow_add]; norm_num]
  rw [hd1] at hm1
  rw [hd1, hd2] at hm2
  omega

private lemma div_eq_of_bounds {m n q : ℕ} (hn : 0 < n) (hlo : q * n ≤ m)
    (hhi : m < (q + 1) * n) : m / n = q := by
  have h1 : q ≤ m / n := (Nat.le_div_iff_mul_le hn).2 hlo
  have h2 : m / n < q + 1 := (Nat.div_lt_iff_lt_mul hn).2 hhi
  omega

private lemma pow10_ge_10 {e : ℕ} (h : 1 ≤ e) : 10 ≤ 10 ^ e := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 10) h

private lemma pow10_ge_100 {e : ℕ} (h : 2 ≤ e) : 100 ≤ 10 ^ e := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 10) h

private lemma pow10_ge_1000 {e : ℕ} (h : 3 ≤ e) : 1000 ≤ 10 ^ e := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 10) h

private lemma pow10_ge_10000 {e : ℕ} (h : 4 ≤ e) : 10000 ≤ 10 ^ e := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 10) h

private lemma pow10_le_sq {m a e : ℕ} (hm : 10 ^ a ≤ m) (he : e ≤ 2 * a) : 10 ^ e ≤ m ^ 2 := by
  calc 10 ^ e ≤ 10 ^ (2 * a) := Nat.pow_le_pow_right (by decide) he
    _ = (10 ^ a) ^ 2 := by rw [← pow_mul]; congr 1; omega
    _ ≤ m ^ 2 := Nat.pow_le_pow_left hm 2

private lemma contra_div_eq {N k x : ℕ} (hN : List.IsChain (· ≥ ·) (Nat.digits 10 N))
    (hlo : x * 10 ^ k ≤ N) (hhi : N < (x + 1) * 10 ^ k)
    (hbad : ¬ List.IsChain (· ≥ ·) (Nat.digits 10 x)) : False := by
  have hq : N / 10 ^ k = x := div_eq_of_bounds (by positivity) hlo hhi
  exact hbad (hq ▸ isChain_div_pow hN k)

private lemma contra_div_two {N k x : ℕ} (hN : List.IsChain (· ≥ ·) (Nat.digits 10 N))
    (hlo : x * 10 ^ k ≤ N) (hhi : N < (x + 2) * 10 ^ k)
    (hbad0 : ¬ List.IsChain (· ≥ ·) (Nat.digits 10 x))
    (hbad1 : ¬ List.IsChain (· ≥ ·) (Nat.digits 10 (x + 1))) : False := by
  have hq : N / 10 ^ k = x ∨ N / 10 ^ k = x + 1 := by
    have h1 : x ≤ N / 10 ^ k := (Nat.le_div_iff_mul_le (by positivity)).2 hlo
    have h2 : N / 10 ^ k < x + 2 := (Nat.div_lt_iff_lt_mul (by positivity)).2 hhi
    omega
  rcases hq with hq | hq
  · exact hbad0 (hq ▸ isChain_div_pow hN k)
  · exact hbad1 (hq ▸ isChain_div_pow hN k)

private lemma contra_div_three {N k x : ℕ} (hN : List.IsChain (· ≥ ·) (Nat.digits 10 N))
    (hlo : x * 10 ^ k ≤ N) (hhi : N < (x + 3) * 10 ^ k)
    (hbad0 : ¬ List.IsChain (· ≥ ·) (Nat.digits 10 x))
    (hbad1 : ¬ List.IsChain (· ≥ ·) (Nat.digits 10 (x + 1)))
    (hbad2 : ¬ List.IsChain (· ≥ ·) (Nat.digits 10 (x + 2))) : False := by
  have hq : N / 10 ^ k = x ∨ N / 10 ^ k = x + 1 ∨ N / 10 ^ k = x + 2 := by
    have h1 : x ≤ N / 10 ^ k := (Nat.le_div_iff_mul_le (by positivity)).2 hlo
    have h2 : N / 10 ^ k < x + 3 := (Nat.div_lt_iff_lt_mul (by positivity)).2 hhi
    omega
  rcases hq with hq | hq | hq
  · exact hbad0 (hq ▸ isChain_div_pow hN k)
  · exact hbad1 (hq ▸ isChain_div_pow hN k)
  · exact hbad2 (hq ▸ isChain_div_pow hN k)

private lemma pow10_mod_90 {e : ℕ} (he : 1 ≤ e) : 10 ^ e % 90 = 10 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  clear he
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ, Nat.mul_mod, ih]

private lemma pow10_mod_900 {e : ℕ} (he : 2 ≤ e) : 10 ^ e % 900 = 100 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  clear he
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ, Nat.mul_mod, ih]

private lemma pow10_mod_9000 {e : ℕ} (he : 3 ≤ e) : 10 ^ e % 9000 = 1000 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  clear he
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ, Nat.mul_mod, ih]

private lemma pow10_mod_90000 {e : ℕ} (he : 4 ≤ e) : 10 ^ e % 90000 = 10000 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  clear he
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ, Nat.mul_mod, ih]

private lemma div_pow_mod_of_nine {N k Q9 R9 M r : ℕ} (_hM : 0 < M)
    (heq : 9 * N = Q9 * 10 ^ k + R9) (hR : R9 < 9 * 10 ^ k)
    (hQ9 : Q9 % (9 * M) = 9 * r) (_hr : r < M) :
    (N / 10 ^ k) % M = r := by
  have hdvd : 9 ∣ Q9 := by
    have : Q9 % 9 = 0 := by
      rw [← Nat.mod_mod_of_dvd Q9 (dvd_mul_right 9 M), hQ9]
      omega
    exact Nat.dvd_of_mod_eq_zero this
  obtain ⟨Q, hQ⟩ := hdvd
  have hdiv : N / 10 ^ k = Q := div_eq_of_bounds (by positivity) (by nlinarith) (by nlinarith)
  rw [hdiv]
  rw [hQ, Nat.mul_mod_mul_left] at hQ9
  omega

/- ### Section 2: Incremental suffix pruning (`S₁` through `S₆`) -/

private def validSqDigits : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, x, prev =>
    let d := x % 10
    decide (1 ≤ d ∧ d ≤ prev) && validSqDigits k (x / 10) d

private def validSqMod (k x : ℕ) : Bool :=
  validSqDigits k (x * x) 9

private lemma validSqDigits_of_good {N : ℕ} (hN : List.IsChain (· ≥ ·) (Nat.digits 10 N)) :
    ∀ k j prev, 10 ^ (k + j) ≤ N →
      (0 < k → (N / 10 ^ j) % 10 ≤ prev) →
      validSqDigits k (N / 10 ^ j) prev = true
  | 0, _, _, _, _ => rfl
  | k + 1, j, prev, hle, hprev => by
    unfold validSqDigits
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hpos : 1 ≤ (N / 10 ^ j) % 10 :=
      digit_pos_of_isChain (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hle) hN
    refine ⟨⟨hpos, hprev (Nat.succ_pos k)⟩, ?_⟩
    have hdiv : (N / 10 ^ j) / 10 = N / 10 ^ (j + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [hdiv]
    refine validSqDigits_of_good hN k (j + 1) ((N / 10 ^ j) % 10) (by rwa [show k + (j + 1) = k + 1 + j by omega]) ?_
    intro hk
    have h1 : 10 ^ (j + 1) ≤ N := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hle
    exact digit_mono_of_isChain h1 hN

private lemma validSqDigits_mod :
    ∀ k x y prev, x % 10 ^ k = y % 10 ^ k → validSqDigits k x prev = validSqDigits k y prev
  | 0, _, _, _, _ => rfl
  | k + 1, x, y, prev, h => by
    unfold validSqDigits
    have h0 : x % 10 = y % 10 := by
      have : (x % 10 ^ (k + 1)) % 10 = (y % 10 ^ (k + 1)) % 10 := congrArg (· % 10) h
      rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (Nat.succ_ne_zero k)),
        Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (Nat.succ_ne_zero k))] at this
    have h1 : (x / 10) % 10 ^ k = (y / 10) % 10 ^ k := by
      rw [pow_succ'] at h
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h]
    dsimp only
    rw [h0, validSqDigits_mod k (x / 10) (y / 10) (y % 10) h1]

private lemma validSqMod_of_good {m k : ℕ} (hk : 10 ^ k ≤ m ^ 2)
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) :
    validSqMod k (m % 10 ^ k) = true := by
  unfold validSqMod
  have h1 := validSqDigits_of_good hsq k 0 9 (by simpa using hk) (fun _ => by omega)
  simp only [pow_zero, Nat.div_one] at h1
  rw [← h1]
  refine validSqDigits_mod k _ _ 9 ?_
  rw [sq, ← Nat.mul_mod]

private def stepList (k : ℕ) (L : List ℕ) : List ℕ :=
  L.flatMap fun a =>
    let top := if k = 0 then 9 else (a / 10 ^ (k - 1)) % 10
    ((List.range top).map (· + 1)).filterMap fun d =>
      let cand := d * 10 ^ k + a
      if validSqMod (k + 1) cand then some cand else none

private lemma mem_stepList {m k : ℕ} {L : List ℕ}
    (hmem : m % 10 ^ k ∈ L) (hmk : 10 ^ k ≤ m) (hsqk : 10 ^ (k + 1) ≤ m ^ 2)
    (hm : List.IsChain (· ≥ ·) (Nat.digits 10 m))
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) :
    m % 10 ^ (k + 1) ∈ stepList k L := by
  unfold stepList
  rw [List.mem_flatMap]
  refine ⟨m % 10 ^ k, hmem, ?_⟩
  rw [List.mem_filterMap]
  let d := (m / 10 ^ k) % 10
  have hd_pos : 1 ≤ d := digit_pos_of_isChain hmk hm
  have hd_top : d ≤ if k = 0 then 9 else ((m % 10 ^ k) / 10 ^ (k - 1)) % 10 := by
    by_cases hk0 : k = 0
    · subst hk0; simp [d]; omega
    · simp only [hk0, ↓reduceIte]
      have hkm : (k - 1) + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
      have hmono := digit_mono_of_isChain (k := k - 1) (by rwa [hkm]) hm
      rw [hkm] at hmono
      have hmod : ((m % 10 ^ k) / 10 ^ (k - 1)) % 10 = (m / 10 ^ (k - 1)) % 10 := by
        have h10 : 10 ^ k = 10 * 10 ^ (k - 1) := by rw [← pow_succ', hkm]
        rw [h10, Nat.mod_mul_left_div_self, Nat.mod_mod]
      rw [hmod]
      exact hmono
  refine ⟨d, ?_, ?_⟩
  · rw [List.mem_map]
    refine ⟨d - 1, ?_, by omega⟩
    rw [List.mem_range]
    omega
  · have hcand : d * 10 ^ k + m % 10 ^ k = m % 10 ^ (k + 1) := by
      dsimp only [d]
      rw [pow_succ, ← Nat.mod_mul_right_div_self m (10 ^ k) 10]
      have hdm := Nat.div_add_mod (m % (10 ^ k * 10)) (10 ^ k)
      have hmm : m % (10 ^ k * 10) % 10 ^ k = m % 10 ^ k := Nat.mod_mul_right_mod m (10 ^ k) 10
      linarith
    dsimp only
    rw [hcand, validSqMod_of_good hsqk hsq]
    simp

private def S1_lit : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9]
private def S2_lit : List ℕ :=
  [12, 13, 23, 33, 34, 44, 15, 25, 35, 45, 55, 16, 46, 56, 66, 17, 27, 37, 57, 67, 77, 18, 38, 68, 88]
private def S3_lit : List ℕ :=
  [123, 133, 233, 333, 334, 344, 444, 115, 135, 235, 335, 116, 156, 556, 166, 466, 566, 666,
   117, 127, 237, 337, 357, 557, 167, 267, 367, 567, 667, 377, 338, 168, 668, 188, 488, 688]
private def S4_lit : List ℕ :=
  [1123, 1133, 1333, 2333, 3333, 3334, 3344, 3444, 1335, 2335, 3335, 1556, 2466, 1566, 1666,
   4666, 5666, 6666, 2337, 3337, 1357, 3557, 1167, 2367, 3367, 3567, 5567, 1667, 2667, 3667,
   5667, 6667, 3338, 1668, 6668, 1188, 3688, 5688]
private def S5_lit : List ℕ :=
  [11333, 13333, 23333, 33333, 33334, 33344, 13335, 23335, 33335, 24666, 15666, 16666, 46666,
   56666, 66666, 23337, 33337, 23367, 33367, 35567, 11667, 23667, 33667, 35667, 55667, 16667,
   26667, 36667, 56667, 66667, 33338, 16668, 66668, 15688, 35688]
private def S6 : List ℕ :=
  [113333, 133333, 233333, 333333, 333334, 333344, 133335, 233335, 333335, 246666, 156666,
   166666, 466666, 566666, 666666, 233337, 333337, 233367, 333367, 233667, 333667, 335667,
   116667, 236667, 336667, 356667, 556667, 166667, 266667, 366667, 566667, 666667, 333338,
   166668, 666668, 135688]

private lemma step0_eq : stepList 0 [0] = S1_lit := by decide
private lemma step1_eq : stepList 1 S1_lit = S2_lit := by decide
private lemma step2_eq : stepList 2 S2_lit = S3_lit := by decide
private lemma step3_eq : stepList 3 S3_lit = S4_lit := by decide
private lemma step4_eq : stepList 4 S4_lit = S5_lit := by decide
private lemma step5_eq : stepList 5 S5_lit = S6 := by decide

private lemma mem_S6 {m : ℕ} (hm6 : 10 ^ 5 ≤ m)
    (hm : List.IsChain (· ≥ ·) (Nat.digits 10 m))
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) :
    m % 10 ^ 6 ∈ S6 := by
  have hsq6 : 10 ^ 6 ≤ m ^ 2 := by nlinarith
  have h1 : m % 10 ^ 1 ∈ S1_lit := step0_eq ▸ mem_stepList (by simp [Nat.mod_one]) (by omega) (le_trans (by decide) hsq6) hm hsq
  have h2 : m % 10 ^ 2 ∈ S2_lit := step1_eq ▸ mem_stepList h1 (by omega) (le_trans (by decide) hsq6) hm hsq
  have h3 : m % 10 ^ 3 ∈ S3_lit := step2_eq ▸ mem_stepList h2 (by omega) (le_trans (by decide) hsq6) hm hsq
  have h4 : m % 10 ^ 4 ∈ S4_lit := step3_eq ▸ mem_stepList h3 (by omega) (le_trans (by decide) hsq6) hm hsq
  have h5 : m % 10 ^ 5 ∈ S5_lit := step4_eq ▸ mem_stepList h4 (by omega) (le_trans (by decide) hsq6) hm hsq
  exact step5_eq ▸ mem_stepList h5 hm6 hsq6 hm hsq

private def S6_active : List ℕ :=
  [333333, 333334, 333335, 333337, 333338, 333344,
   666666, 666668,
   666667, 366667, 356667, 336667, 333667, 333367]

private def S6_lt_targets : List ℕ :=
  [333334, 333335, 333337, 333367, 333667, 336667, 166667, 366667, 666667]

private lemma S6_lt_check :
    ∀ x ∈ S6, List.IsChain (· ≥ ·) (Nat.digits 10 (x ^ 2)) → x ∈ S6_lt_targets := by
  decide

-- Any x ∈ S6 not in S6_active (except 566667 extending by 3 to 3566667) dies within S7/S8.
private lemma S6_ge_filter :
    ∀ x ∈ S6, x ∉ S6_active → x ≠ 566667 →
      ∀ y ∈ stepList 6 [x],
        ¬ List.IsChain (· ≥ ·) (Nat.digits 10 (y ^ 2)) ∧ stepList 7 [y] = [] := by
  decide

private lemma S6_566667_step :
    ∀ y ∈ stepList 6 [566667],
      y = 3566667 ∨ (¬ List.IsChain (· ≥ ·) (Nat.digits 10 (y ^ 2)) ∧ stepList 7 [y] = []) := by
  decide

/- ### Section 3: Maximal run peeling and digit-list reconstruction -/

private def rep (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => c + 10 * rep c n

private lemma rep_eq_ofDigits (c n : ℕ) : rep c n = Nat.ofDigits 10 (List.replicate n c) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rep, List.replicate_succ, Nat.ofDigits_cons, ih]

private lemma rep_lt_pow {c : ℕ} (hc : c < 10) (n : ℕ) : rep c n < 10 ^ n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep, pow_succ']
    omega

private lemma rep_three_eq (n : ℕ) : 3 * rep 3 n + 1 = 10 ^ n := by
  rw [rep_eq_ofDigits]
  exact OMA.R_mo_461569_R2.rep_three n

private lemma rep_six_eq (n : ℕ) : 3 * rep 6 n + 2 = 2 * 10 ^ n := by
  rw [rep_eq_ofDigits]
  exact OMA.R_mo_461569_R2.rep_six n

private lemma peel_digit (c : ℕ) (_hc : c < 10) :
    ∀ x : ℕ, ∃ a q : ℕ, x = q * 10 ^ a + rep c a ∧ (q = 0 ∨ q % 10 ≠ c) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h0 : x = 0
    · exact ⟨0, 0, by simp [h0, rep], Or.inl rfl⟩
    by_cases hmod : x % 10 = c
    · have hlt : x / 10 < x := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨a, q, hq, hne⟩ := ih (x / 10) hlt
      refine ⟨a + 1, q, ?_, hne⟩
      have hdiv : x = x % 10 + 10 * (x / 10) := (Nat.mod_add_div x 10).symm
      rw [hdiv, hmod, hq, rep, pow_succ']
      ring
    · exact ⟨0, x, by simp [rep], Or.inr hmod⟩

private lemma peel_run_after (m : ℕ) {t tail c : ℕ} (hc : c < 10) (_ht : tail < 10 ^ t)
    (hmod : m % 10 ^ t = tail) :
    ∃ a q : ℕ, m = q * 10 ^ (a + t) + (rep c a * 10 ^ t + tail) ∧ (q = 0 ∨ q % 10 ≠ c) := by
  obtain ⟨a, q, hq, hne⟩ := peel_digit c hc (m / 10 ^ t)
  refine ⟨a, q, ?_, hne⟩
  have h1 : m = (m / 10 ^ t) * 10 ^ t + m % 10 ^ t := by
    linarith [Nat.div_add_mod m (10 ^ t)]
  rw [h1, hmod, hq, pow_add]
  ring

private lemma q_mod_lt_of_peel {m q a t tail c : ℕ} (ha : 1 ≤ a) (hc : c < 10)
    (ht : tail < 10 ^ t) (hm_eq : m = q * 10 ^ (a + t) + (rep c a * 10 ^ t + tail))
    (hm : List.IsChain (· ≥ ·) (Nat.digits 10 m)) (hqpos : 0 < q) (hqne : q % 10 ≠ c) :
    1 ≤ q % 10 ∧ q % 10 < c := by
  have hs_lt : rep c a * 10 ^ t + tail < 10 ^ (a + t) := by
    have h1 : rep c a + 1 ≤ 10 ^ a := rep_lt_pow hc a
    rw [pow_add]
    nlinarith
  have hm_ge : 10 ^ (a + t) ≤ m := by nlinarith
  have hpos := digit_pos_of_isChain hm_ge hm
  have hmono := digit_mono_of_isChain (k := a + t - 1) (by rwa [Nat.sub_add_cancel (by omega)]) hm
  rw [Nat.sub_add_cancel (by omega)] at hmono
  have hq_div : m / 10 ^ (a + t) = q :=
    div_eq_of_bounds (by positivity) (by nlinarith) (by nlinarith)
  have hprev : (m / 10 ^ (a + t - 1)) % 10 = c := by
    have hpow : 10 ^ (a + t) = 10 ^ (a + t - 1) * 10 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hdiv_prev : m / 10 ^ (a + t - 1) = 10 * q + rep c a / 10 ^ (a - 1) := by
      have ha1 : a = (a - 1) + 1 := (Nat.sub_add_cancel ha).symm
      have h10 : 10 ^ (a + t - 1) = 10 ^ (a - 1) * 10 ^ t := by
        rw [← pow_add]; congr 1; omega
      have hrem : (rep c a % 10 ^ (a - 1)) * 10 ^ t + tail < 10 ^ (a + t - 1) := by
        rw [h10]
        have hlt1 : rep c a % 10 ^ (a - 1) + 1 ≤ 10 ^ (a - 1) := Nat.mod_lt _ (by positivity)
        nlinarith
      have hsplit : m = (10 * q + rep c a / 10 ^ (a - 1)) * 10 ^ (a + t - 1) +
          ((rep c a % 10 ^ (a - 1)) * 10 ^ t + tail) := by
        have hdm : rep c a = rep c a / 10 ^ (a - 1) * 10 ^ (a - 1) + rep c a % 10 ^ (a - 1) := by
          linarith [Nat.div_add_mod (rep c a) (10 ^ (a - 1))]
        rw [hm_eq, hpow, h10]
        nlinarith [hdm]
      exact div_eq_of_bounds (by positivity) (by omega) (by nlinarith)
    have hrep_top : rep c a / 10 ^ (a - 1) = c := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ha
      clear ha hm_eq hm_ge hpos hmono hq_div hs_lt hpow hdiv_prev
      induction r with
      | zero => simp [rep]
      | succ r ih =>
        have h1 : rep c (r + 1 + 1) = c + 10 * rep c (r + 1) := rfl
        rw [h1, show r + 1 + 1 - 1 = (r + 1 - 1) + 1 by omega, pow_succ']
        rw [← Nat.div_div_eq_div_mul]
        have : (c + 10 * rep c (r + 1)) / 10 = rep c (r + 1) := by omega
        rw [this]; exact ih
    rw [hdiv_prev, hrep_top]
    omega
  rw [hq_div] at hpos hmono
  rw [hprev] at hmono
  omega

private lemma digits_append_rep (d c : ℕ) (hd : d < 10) (hdpos : 0 < d) (hc : c < 10) (hcpos : 0 < c) :
    ∀ a, Nat.digits 10 (d + 10 * rep c a) = d :: List.replicate a c
  | 0 => by
    simp only [rep, mul_zero, add_zero, List.replicate_zero]
    exact Nat.digits_of_lt 10 d (by omega) hd
  | a + 1 => by
    rw [List.replicate_succ, Nat.digits_add 10 (by decide) d (rep c (a + 1)) hd (Or.inl (by omega))]
    congr 1
    simp only [rep]
    exact digits_append_rep c c hc hcpos hc hcpos a

private lemma digits_167 (a : ℕ) :
    Nat.digits 10 (7 + 10 * (rep 6 a + 10 ^ a)) = 7 :: (List.replicate a 6 ++ [1]) := by
  have haux : ∀ k, Nat.digits 10 (rep 6 k + 10 ^ k) = List.replicate k 6 ++ [1] := by
    intro k
    induction k with
    | zero => simp [rep]
    | succ k ih =>
      rw [rep, pow_succ', List.replicate_succ, List.cons_append]
      have hrew : 6 + 10 * rep 6 k + 10 * 10 ^ k = 6 + 10 * (rep 6 k + 10 ^ k) := by ring
      rw [hrew, Nat.digits_add 10 (by decide) 6 _ (by decide) (Or.inl (by decide)), ih]
  rw [Nat.digits_add 10 (by decide) 7 _ (by decide) (Or.inl (by decide)), haux]

private lemma digits_367 (b a : ℕ) :
    Nat.digits 10 (7 + 10 * (rep 6 b + 10 ^ b * rep 3 a)) =
      7 :: (List.replicate b 6 ++ List.replicate a 3) := by
  have hrep3 : ∀ k, Nat.digits 10 (rep 3 k) = List.replicate k 3 := by
    intro k
    induction k with
    | zero => simp [rep]
    | succ k ih =>
      rw [rep, List.replicate_succ, Nat.digits_add 10 (by decide) 3 _ (by decide) (Or.inl (by decide)), ih]
  have haux : ∀ k, Nat.digits 10 (rep 6 k + 10 ^ k * rep 3 a) = List.replicate k 6 ++ List.replicate a 3 := by
    intro k
    induction k with
    | zero => simpa [rep] using hrep3 a
    | succ k ih =>
      rw [rep, pow_succ', List.replicate_succ, List.cons_append]
      have hrew : 6 + 10 * rep 6 k + 10 * 10 ^ k * rep 3 a = 6 + 10 * (rep 6 k + 10 ^ k * rep 3 a) := by ring
      rw [hrew, Nat.digits_add 10 (by decide) 6 _ (by decide) (Or.inl (by decide)), ih]
  rw [Nat.digits_add 10 (by decide) 7 _ (by decide) (Or.inl (by decide)), haux]

/- ### Section 4: Universal carry-window filter (`ok2`, `ok3`, `ok4`) -/

private def ok2 (x : ℕ) : Bool :=
  let d0 := x % 10
  let d1 := (x / 10) % 10
  decide (1 ≤ d1 ∧ d1 ≤ d0)

private def ok3 (x : ℕ) : Bool :=
  let d0 := x % 10
  let d1 := (x / 10) % 10
  let d2 := (x / 100) % 10
  decide (1 ≤ d2 ∧ d2 ≤ d1 ∧ d1 ≤ d0)

private def ok4 (x : ℕ) : Bool :=
  let d0 := x % 10
  let d1 := (x / 10) % 10
  let d2 := (x / 100) % 10
  let d3 := (x / 1000) % 10
  decide (1 ≤ d3 ∧ d3 ≤ d2 ∧ d2 ≤ d1 ∧ d1 ≤ d0)

private lemma window_eq_div {m q s k : ℕ} (hk : 3 ≤ k) (hm : m = q * 10 ^ k + s) :
    m ^ 2 / 10 ^ (k - 1) = 10 ^ (k + 1) * q ^ 2 + 20 * q * s + s ^ 2 / 10 ^ (k - 1) := by
  have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel (by omega)
  have hpow1 : 10 ^ k = 10 * 10 ^ (k - 1) := by rw [← pow_succ', hk1]
  have hpow2 : 10 ^ (2 * k) = 10 ^ (k + 1) * 10 ^ (k - 1) := by
    rw [← pow_add]; congr 1; omega
  have hsq : m ^ 2 = 10 ^ (k - 1) * (10 ^ (k + 1) * q ^ 2 + 20 * q * s) + s ^ 2 := by
    rw [hm]
    have : (q * 10 ^ k + s) ^ 2 = q ^ 2 * 10 ^ (2 * k) + 2 * q * s * 10 ^ k + s ^ 2 := by
      rw [show 2 * k = k + k by omega, pow_add]; ring
    rw [this, hpow2, hpow1]
    ring
  rw [hsq, Nat.mul_add_div (by positivity)]

private lemma window_ok2 {m q s k : ℕ} (hk : 3 ≤ k) (hq : 0 < q) (hm : m = q * 10 ^ k + s)
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) :
    ok2 (((s ^ 2 / 10 ^ (k - 1)) % 100 + 20 * (q % 10) * (s % 10)) % 100) = true := by
  have hpow : 10 ^ k ≤ m := by nlinarith
  have hm2 : 10 ^ (k + 1) ≤ m ^ 2 := pow10_le_sq hpow (by omega)
  have hdiv : (m ^ 2 / 10 ^ (k - 1)) % 100 =
      ((s ^ 2 / 10 ^ (k - 1)) % 100 + 20 * (q % 10) * (s % 10)) % 100 := by
    rw [window_eq_div hk hm]
    have h100 : 100 ∣ 10 ^ (k + 1) := by
      rw [show k + 1 = 2 + (k - 1) by omega, pow_add]
      exact dvd_mul_right 100 _
    obtain ⟨c, hc⟩ := h100
    rw [hc, mul_assoc]
    have hmul : (20 * q * s) % 100 = (20 * (q % 10) * (s % 10)) % 100 := by
      have hq' := Nat.div_add_mod q 10
      have hs' := Nat.div_add_mod s 10
      have : 20 * q * s = 100 * (20 * (q / 10) * (s / 10) + 2 * (q / 10) * (s % 10) + 2 * (q % 10) * (s / 10)) +
          20 * (q % 10) * (s % 10) := by nlinarith
      omega
    omega
  rw [← hdiv]
  unfold ok2
  simp only [decide_eq_true_eq]
  have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel (by omega)
  have hpos := digit_pos_of_isChain (k := k) (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hm2) hsq
  have hmono := digit_mono_of_isChain (k := k - 1) (by rw [hk1]; exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hm2) hsq
  rw [hk1] at hmono
  have hdk : m ^ 2 / 10 ^ k = (m ^ 2 / 10 ^ (k - 1)) / 10 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ, hk1]
  rw [hdk] at hpos hmono
  omega

private lemma window_ok3 {m q s k : ℕ} (hk : 3 ≤ k) (hq : 10 ≤ q) (hm : m = q * 10 ^ k + s)
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) :
    ok3 (((s ^ 2 / 10 ^ (k - 1)) % 1000 + 20 * (q % 100) * (s % 100)) % 1000) = true := by
  have hpow : 10 ^ (k + 1) ≤ m := by rw [pow_succ]; nlinarith
  have hm2 : 10 ^ (k + 2) ≤ m ^ 2 := pow10_le_sq hpow (by omega)
  have hdiv : (m ^ 2 / 10 ^ (k - 1)) % 1000 =
      ((s ^ 2 / 10 ^ (k - 1)) % 1000 + 20 * (q % 100) * (s % 100)) % 1000 := by
    rw [window_eq_div hk hm]
    have h1000 : 1000 ∣ 10 ^ (k + 1) := by
      rw [show k + 1 = 3 + (k - 2) by omega, pow_add]
      exact dvd_mul_right 1000 _
    obtain ⟨c, hc⟩ := h1000
    rw [hc, mul_assoc]
    have hmul : (20 * q * s) % 1000 = (20 * (q % 100) * (s % 100)) % 1000 := by
      have hq' := Nat.div_add_mod q 100
      have hs' := Nat.div_add_mod s 100
      have : 20 * q * s = 1000 * (200 * (q / 100) * (s / 100) + 2 * (q / 100) * (s % 100) + 2 * (q % 100) * (s / 100)) +
          20 * (q % 100) * (s % 100) := by nlinarith
      omega
    omega
  rw [← hdiv]
  unfold ok3
  simp only [decide_eq_true_eq]
  have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel (by omega)
  have hpos := digit_pos_of_isChain (k := k + 1) (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hm2) hsq
  have hmono1 := digit_mono_of_isChain (k := k - 1) (by rw [hk1]; exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hm2) hsq
  have hmono2 := digit_mono_of_isChain (k := k) (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hm2) hsq
  rw [hk1] at hmono1
  have hdk : m ^ 2 / 10 ^ k = (m ^ 2 / 10 ^ (k - 1)) / 10 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ, hk1]
  have hdk1 : m ^ 2 / 10 ^ (k + 1) = (m ^ 2 / 10 ^ (k - 1)) / 100 := by
    rw [Nat.div_div_eq_div_mul, show (10 : ℕ) ^ (k - 1) * 100 = 10 ^ (k + 1) by
      rw [show (100 : ℕ) = 10 ^ 2 by norm_num, ← pow_add]; congr 1; omega]
  rw [hdk] at hmono1 hmono2
  rw [hdk1] at hpos hmono2
  omega

private lemma window_ok4 {m q s k : ℕ} (hk : 3 ≤ k) (hq : 100 ≤ q) (hm : m = q * 10 ^ k + s)
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) :
    ok4 (((s ^ 2 / 10 ^ (k - 1)) % 10000 + 20 * (q % 1000) * (s % 1000)) % 10000) = true := by
  have hpow : 10 ^ (k + 2) ≤ m := by
    have : 100 * 10 ^ k = 10 ^ (k + 2) := by rw [pow_add]; ring
    nlinarith
  have hm2 : 10 ^ (k + 3) ≤ m ^ 2 := pow10_le_sq hpow (by omega)
  have hdiv : (m ^ 2 / 10 ^ (k - 1)) % 10000 =
      ((s ^ 2 / 10 ^ (k - 1)) % 10000 + 20 * (q % 1000) * (s % 1000)) % 10000 := by
    rw [window_eq_div hk hm]
    have h10000 : 10000 ∣ 10 ^ (k + 1) := by
      rw [show k + 1 = 4 + (k - 3) by omega, pow_add]
      exact dvd_mul_right 10000 _
    obtain ⟨c, hc⟩ := h10000
    rw [hc, mul_assoc]
    have hmul : (20 * q * s) % 10000 = (20 * (q % 1000) * (s % 1000)) % 10000 := by
      have hq' := Nat.div_add_mod q 1000
      have hs' := Nat.div_add_mod s 1000
      have : 20 * q * s = 10000 * (2000 * (q / 1000) * (s / 1000) + 2 * (q / 1000) * (s % 1000) +
          2 * (q % 1000) * (s / 1000)) + 20 * (q % 1000) * (s % 1000) := by nlinarith
      omega
    omega
  rw [← hdiv]
  unfold ok4
  simp only [decide_eq_true_eq]
  have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel (by omega)
  have hpos := digit_pos_of_isChain (k := k + 2) (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hm2) hsq
  have hmono1 := digit_mono_of_isChain (k := k - 1) (by rw [hk1]; exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hm2) hsq
  have hmono2 := digit_mono_of_isChain (k := k) (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hm2) hsq
  have hmono3 := digit_mono_of_isChain (k := k + 1) (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hm2) hsq
  rw [hk1] at hmono1
  have hdk : m ^ 2 / 10 ^ k = (m ^ 2 / 10 ^ (k - 1)) / 10 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ, hk1]
  have hdk1 : m ^ 2 / 10 ^ (k + 1) = (m ^ 2 / 10 ^ (k - 1)) / 100 := by
    rw [Nat.div_div_eq_div_mul, show (10 : ℕ) ^ (k - 1) * 100 = 10 ^ (k + 1) by
      rw [show (100 : ℕ) = 10 ^ 2 by norm_num, ← pow_add]; congr 1; omega]
  have hdk2 : m ^ 2 / 10 ^ (k + 2) = (m ^ 2 / 10 ^ (k - 1)) / 1000 := by
    rw [Nat.div_div_eq_div_mul, show (10 : ℕ) ^ (k - 1) * 1000 = 10 ^ (k + 2) by
      rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, ← pow_add]; congr 1; omega]
  rw [hdk] at hmono1 hmono2
  rw [hdk1] at hmono2 hmono3
  rw [hdk2] at hpos hmono3
  omega

private lemma q_digits_mono {m q s k : ℕ} (hs : s < 10 ^ k) (hm_eq : m = q * 10 ^ k + s)
    (hm : List.IsChain (· ≥ ·) (Nat.digits 10 m)) :
    List.IsChain (· ≥ ·) (Nat.digits 10 q) := by
  have hq : m / 10 ^ k = q :=
    div_eq_of_bounds (by positivity) (by nlinarith) (by nlinarith)
  rw [← hq]
  exact isChain_div_pow hm k

/- ### Section 5: Prefix contradictions and parametric family closures -/

-- Universal prefix killer: if p * 10^t ≤ m < (p + 1) * 10^t, bound m^2 / 10^(2t + shift).
private lemma kill_233 {m t : ℕ} (hlo : 233 * 10 ^ t ≤ m) (hhi : m < 234 * 10 ^ t)
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) : False := by
  refine contra_div_eq (k := 2 * t + 3) (x := 54) hsq ?_ ?_ (by decide)
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith

private lemma kill_23666 {m t : ℕ} (hlo : 23666 * 10 ^ t ≤ m) (hhi : m < 23667 * 10 ^ t)
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) : False := by
  refine contra_div_eq (k := 2 * t + 6) (x := 560) hsq ?_ ?_ (by decide)
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith

private lemma kill_266 {m t : ℕ} (hlo : 266 * 10 ^ t ≤ m) (hhi : m < 267 * 10 ^ t)
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) : False := by
  refine contra_div_two (k := 2 * t + 3) (x := 70) hsq ?_ ?_ (by decide) (by decide)
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith

private lemma kill_246 {m t : ℕ} (hlo : 246 * 10 ^ t ≤ m) (hhi : m < 247 * 10 ^ t)
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) : False := by
  refine contra_div_two (k := 2 * t + 3) (x := 60) hsq ?_ ?_ (by decide) (by decide)
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith

private lemma kill_466 {m t : ℕ} (hlo : 466 * 10 ^ t ≤ m) (hhi : m < 467 * 10 ^ t)
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) : False := by
  refine contra_div_eq (k := 2 * t + 4) (x := 21) hsq ?_ ?_ (by decide)
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith

private lemma kill_56 {m t : ℕ} (hlo : 56 * 10 ^ t ≤ m) (hhi : m < 57 * 10 ^ t)
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) : False := by
  refine contra_div_two (k := 2 * t + 2) (x := 31) hsq ?_ ?_ (by decide) (by decide)
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith

private lemma kill_55 {m t : ℕ} (hlo : 55 * 10 ^ t ≤ m) (hhi : m < 56 * 10 ^ t)
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) : False := by
  refine contra_div_two (k := 2 * t + 2) (x := 30) hsq ?_ ?_ (by decide) (by decide)
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith

private lemma kill_1133 {m t : ℕ} (hlo : 1133 * 10 ^ t ≤ m) (hhi : m < 1134 * 10 ^ t)
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) : False := by
  refine contra_div_three (k := 2 * t + 3) (x := 1283) hsq ?_ ?_ (by decide) (by decide) (by decide)
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith

private lemma kill_11666 {m t : ℕ} (hlo : 11666 * 10 ^ t ≤ m) (hhi : m < 11667 * 10 ^ t)
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) : False := by
  refine contra_div_two (k := 2 * t + 5) (x := 1360) hsq ?_ ?_ (by decide) (by decide)
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith

private lemma kill_15666 {m t : ℕ} (hlo : 15666 * 10 ^ t ≤ m) (hhi : m < 15667 * 10 ^ t)
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) : False := by
  refine contra_div_eq (k := 2 * t + 5) (x := 2454) hsq ?_ ?_ (by decide)
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith
  · rw [pow_add, show 2 * t = t + t by omega, pow_add]; nlinarith

-- Helper to get the 3-digit / 4-digit window of s^2 / 10^(k-1) from 3*s = A*10^k + c (or - c).
private lemma rep3_sq_window {k : ℕ} (hk : 5 ≤ k) :
    (rep 3 k) ^ 2 / 10 ^ (k - 1) % 10000 = 1108 := by
  have hs := rep_three_eq k
  have h10 : 10 ^ k = 10 * 10 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h2k : 10 ^ (2 * k) = 10 ^ (k + 1) * 10 ^ (k - 1) := by
    rw [← pow_add]; congr 1; omega
  have h9 : 9 * (rep 3 k) ^ 2 = (10 ^ (k + 1) - 28) * 10 ^ (k - 1) + (8 * 10 ^ (k - 1) + 1) := by
    have hpow : 28 ≤ 10 ^ (k + 1) := le_trans (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ k + 1))
    zify [hpow]
    have h1 : 3 * (rep 3 k : ℤ) + 1 = (10 : ℤ) ^ k := by exact_mod_cast hs
    have h2 : (10 : ℤ) ^ (2 * k) = (10 : ℤ) ^ (k + 1) * (10 : ℤ) ^ (k - 1) := by exact_mod_cast h2k
    have h3 : (10 : ℤ) ^ k = 10 * (10 : ℤ) ^ (k - 1) := by exact_mod_cast h10
    have h4 : (10 : ℤ) ^ (2 * k) = ((10 : ℤ) ^ k) ^ 2 := by rw [← pow_mul]; congr 1; omega
    nlinarith
  have hR : 8 * 10 ^ (k - 1) + 1 < 9 * 10 ^ (k - 1) := by
    have : 1 < 10 ^ (k - 1) := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k - 1))
    omega
  refine div_pow_mod_of_nine (by decide) h9 hR ?_ (by decide)
  have hmod := pow10_mod_90000 (e := k + 1) (by omega)
  have hle : 28 ≤ 10 ^ (k + 1) := le_trans (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ k + 1))
  omega

private lemma rep6_sq_window {k : ℕ} (hk : 5 ≤ k) :
    (rep 6 k) ^ 2 / 10 ^ (k - 1) % 10000 = 4435 := by
  have hs := rep_six_eq k
  have h10 : 10 ^ k = 10 * 10 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h2k : 10 ^ (2 * k) = 10 ^ (k + 1) * 10 ^ (k - 1) := by
    rw [← pow_add]; congr 1; omega
  have h9 : 9 * (rep 6 k) ^ 2 = (4 * 10 ^ (k + 1) - 85) * 10 ^ (k - 1) + (5 * 10 ^ (k - 1) + 4) := by
    have hpow : 85 ≤ 4 * 10 ^ (k + 1) := by
      have : 100 ≤ 10 ^ (k + 1) := pow10_ge_100 (by omega)
      omega
    zify [hpow]
    have h1 : 3 * (rep 6 k : ℤ) + 2 = 2 * (10 : ℤ) ^ k := by exact_mod_cast hs
    have h2 : (10 : ℤ) ^ (2 * k) = (10 : ℤ) ^ (k + 1) * (10 : ℤ) ^ (k - 1) := by exact_mod_cast h2k
    have h3 : (10 : ℤ) ^ k = 10 * (10 : ℤ) ^ (k - 1) := by exact_mod_cast h10
    have h4 : (10 : ℤ) ^ (2 * k) = ((10 : ℤ) ^ k) ^ 2 := by rw [← pow_mul]; congr 1; omega
    nlinarith
  have hR : 5 * 10 ^ (k - 1) + 4 < 9 * 10 ^ (k - 1) := by
    have : 4 < 10 ^ (k - 1) := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k - 1))
    omega
  refine div_pow_mod_of_nine (by decide) h9 hR ?_ (by decide)
  have hmod := pow10_mod_90000 (e := k + 1) (by omega)
  have hle : 85 ≤ 4 * 10 ^ (k + 1) := by
    have : 100 ≤ 10 ^ (k + 1) := pow10_ge_100 (by omega)
    omega
  omega

-- General helper for 3 * s = A * 10^k + c (with c > 0, A ∈ {1, 2}, k ≥ 4).
private lemma linear_sq_window {s k A c rem9 M r : ℕ} (hk : 4 ≤ k) (hM : 0 < M)
    (h3s : 3 * s = A * 10 ^ k + c) (hrem : rem9 ≤ 20 * A * c)
    (hR : rem9 * 10 ^ (k - 1) + c ^ 2 < 9 * 10 ^ (k - 1))
    (hQ9 : (A ^ 2 * 10 ^ (k + 1) + (20 * A * c - rem9)) % (9 * M) = 9 * r) (hr : r < M) :
    s ^ 2 / 10 ^ (k - 1) % M = r := by
  have h10 : 10 ^ k = 10 * 10 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h2k : 10 ^ (2 * k) = 10 ^ (k + 1) * 10 ^ (k - 1) := by
    rw [← pow_add]; congr 1; omega
  have h9 : 9 * s ^ 2 = (A ^ 2 * 10 ^ (k + 1) + (20 * A * c - rem9)) * 10 ^ (k - 1) +
      (rem9 * 10 ^ (k - 1) + c ^ 2) := by
    have h4 : 10 ^ (2 * k) = (10 ^ k) ^ 2 := by rw [← pow_mul]; congr 1; omega
    have hsq : 9 * s ^ 2 = A ^ 2 * 10 ^ (2 * k) + 2 * A * c * 10 ^ k + c ^ 2 := by
      nlinarith [h3s, h4]
    rw [hsq, h2k, h10]
    have hsub : (20 * A * c - rem9) * 10 ^ (k - 1) + rem9 * 10 ^ (k - 1) = 20 * A * c * 10 ^ (k - 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hrem]
    linarith [hsub]
  exact div_pow_mod_of_nine hM h9 hR hQ9 hr

private lemma case_3s {m k q : ℕ} (hk : 6 ≤ k)
    (hm_eq : m = q * 10 ^ k + rep 3 k) (hqne : q = 0 ∨ q % 10 ≠ 3)
    (hm : List.IsChain (· ≥ ·) (Nat.digits 10 m))
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) : False := by
  by_cases hq0 : q = 0
  · subst hq0; simp only [zero_mul, zero_add] at hm_eq
    subst hm_eq
    have h9 : 9 * (rep 3 k) ^ 2 = (10 ^ k - 10) * 10 ^ k + (8 * 10 ^ k + 1) := by
      have hle : 10 ≤ 10 ^ k := pow10_ge_10 (by omega)
      zify [hle]
      have h1 : 3 * (rep 3 k : ℤ) + 1 = (10 : ℤ) ^ k := by exact_mod_cast rep_three_eq k
      nlinarith
    have hR : 8 * 10 ^ k + 1 < 9 * 10 ^ k := by
      have : 1 < 10 ^ k := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k))
      omega
    have hz : (rep 3 k) ^ 2 / 10 ^ k % 10 = 0 := by
      refine div_pow_mod_of_nine (by decide) h9 hR ?_ (by decide)
      have hmod := pow10_mod_90 (e := k) (by omega)
      have hle : 10 ≤ 10 ^ k := pow10_ge_10 (by omega)
      omega
    have hm2 : 10 ^ k ≤ (rep 3 k) ^ 2 := by
      have := rep_three_eq k
      have h10 : 10 ^ k = 10 * 10 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      exact pow10_le_sq (a := k - 1) (by omega) (by omega)
    exact contra_zero_digit hsq hm2 hz
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
    have hlt := q_mod_lt_of_peel (a := k) (t := 0) (tail := 0) (by omega) (by decide) (by simp)
      (by simpa using hm_eq) hm hqpos (hqne.resolve_left hq0)
    have hwin := rep3_sq_window (k := k) (by omega)
    have hs1000 : rep 3 k % 1000 = 333 := by
      have := rep_three_eq k
      have h1000 : 1000 ∣ 10 ^ k := by rw [show k = 3 + (k - 3) by omega, pow_add]; exact dvd_mul_right 1000 _
      obtain ⟨c, hc⟩ := h1000
      omega
    by_cases hq10 : q < 10
    · have hq12 : q = 1 ∨ q = 2 := by omega
      rcases hq12 with rfl | rfl
      · -- m = 1 3^k: 3*m = 4*10^k - 1, (m^2 / 10^k) % 100 = 76 (7 > 6)
        have h3m : 3 * m + 1 = 4 * 10 ^ k := by have := rep_three_eq k; omega
        have h9 : 9 * m ^ 2 = (16 * 10 ^ k - 16) * 10 ^ k + (8 * 10 ^ k + 1) := by
          have hle : 16 ≤ 16 * 10 ^ k := by
            have : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide); omega
          zify [hle]
          have h1 : 3 * (m : ℤ) + 1 = 4 * (10 : ℤ) ^ k := by exact_mod_cast h3m
          nlinarith
        have hR : 8 * 10 ^ k + 1 < 9 * 10 ^ k := by
          have : 1 < 10 ^ k := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k))
          omega
        have hm100 : m ^ 2 / 10 ^ k % 100 = 76 := by
          refine div_pow_mod_of_nine (by decide) h9 hR ?_ (by decide)
          have hmod := pow10_mod_900 (e := k) (by omega)
          have hle : 16 ≤ 16 * 10 ^ k := by
            have : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide); omega
          omega
        have hm2 : 10 ^ (k + 1) ≤ m ^ 2 := pow10_le_sq (a := k) (by omega) (by omega)
        exact contra_mod100 hsq hm2 hm100 (by decide)
      · -- m = 2 3^k: 233 * 10^(k-2) ≤ m < 234 * 10^(k-2)
        have h3m : 3 * m + 1 = 7 * 10 ^ k := by have := rep_three_eq k; omega
        have hpow : 10 ^ k = 100 * 10 ^ (k - 2) := by
          rw [show k = 2 + (k - 2) by omega, pow_add]; norm_num
        exact kill_233 (t := k - 2) (by omega) (by omega) hsq
    · -- q ≥ 10: window_ok3 forces q % 100 = 11; window_ok4 kills q ≥ 100
      have hq10' : 10 ≤ q := by omega
      have hok3 := window_ok3 (by omega) hq10' hm_eq hsq
      have hqmono := q_digits_mono (rep_lt_pow (by decide) k) hm_eq hm
      have hd1_pos : 1 ≤ (q / 10) % 10 := digit_pos_of_isChain (k := 1) (by simpa using hq10') hqmono
      have hd1_le : (q / 10) % 10 ≤ q % 10 := by
        simpa using digit_mono_of_isChain (k := 0) (by simpa using hq10') hqmono
      have hwin3 : (rep 3 k) ^ 2 / 10 ^ (k - 1) % 1000 = 108 := by omega
      have hs100 : rep 3 k % 100 = 33 := by omega
      rw [hwin3, hs100] at hok3
      have hq100 : q % 100 = 11 := by
        have hqmod : q % 100 = 10 * ((q / 10) % 10) + q % 10 := by omega
        rw [hqmod] at hok3
        have hcases : (q / 10) % 10 = 1 ∧ q % 10 = 1 ∨
            (q / 10) % 10 = 1 ∧ q % 10 = 2 ∨ (q / 10) % 10 = 2 ∧ q % 10 = 2 := by omega
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · omega
        · rw [h1, h2] at hok3; exact absurd hok3 (by decide)
        · rw [h1, h2] at hok3; exact absurd hok3 (by decide)
      by_cases hq100_lt : q < 100
      · have hq11 : q = 11 := by omega
        subst hq11
        have h3m : 3 * m + 1 = 34 * 10 ^ k := by have := rep_three_eq k; omega
        have hpow : 10 ^ k = 100 * 10 ^ (k - 2) := by
          rw [show k = 2 + (k - 2) by omega, pow_add]; norm_num
        exact kill_1133 (t := k - 2) (by omega) (by omega) hsq
      · have hq100' : 100 ≤ q := by omega
        have hok4 := window_ok4 (by omega) hq100' hm_eq hsq
        have hd2_pos : 1 ≤ (q / 100) % 10 := digit_pos_of_isChain (k := 2) (by simpa using hq100') hqmono
        have hd2_le : (q / 100) % 10 ≤ (q / 10) % 10 := by
          simpa using digit_mono_of_isChain (k := 1) (by simpa using hq100') hqmono
        have hd2 : (q / 100) % 10 = 1 := by omega
        have hq1000 : q % 1000 = 111 := by omega
        rw [hwin, hs1000, hq1000] at hok4
        exact absurd hok4 (by decide)

private lemma case_3s_4 {m k q : ℕ} (hk : 6 ≤ k)
    (hm_eq : m = q * 10 ^ k + (rep 3 (k - 1) * 10 + 4)) (hqne : q = 0 ∨ q % 10 ≠ 3)
    (hm : List.IsChain (· ≥ ·) (Nat.digits 10 m))
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) :
    ∃ a, Nat.digits 10 m = 4 :: List.replicate a 3 := by
  set s := rep 3 (k - 1) * 10 + 4
  have h3s : 3 * s = 1 * 10 ^ k + 2 := by
    have := rep_three_eq (k - 1)
    have h10 : 10 ^ k = 10 ^ (k - 1) * 10 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  by_cases hq0 : q = 0
  · subst hq0; simp only [zero_mul, zero_add] at hm_eq
    refine ⟨k - 1, ?_⟩
    rw [hm_eq]; dsimp only [s]; rw [show rep 3 (k - 1) * 10 + 4 = 4 + 10 * rep 3 (k - 1) by ring]
    exact digits_append_rep 4 3 (by decide) (by decide) (by decide) (by decide) (k - 1)
  · exfalso
    have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
    have hlt := q_mod_lt_of_peel (t := 1) (tail := 4) (a := k - 1) (by omega) (by decide) (by decide)
      (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hm_eq) hm hqpos (hqne.resolve_left hq0)
    have hwin : s ^ 2 / 10 ^ (k - 1) % 100 = 15 := by
      refine linear_sq_window (by omega) (by decide) h3s (rem9 := 5) (by decide) ?_ ?_ (by decide)
      · have : 4 < 4 * 10 ^ (k - 1) := by
          have : 10 ≤ 10 ^ (k - 1) := pow10_ge_10 (by omega); omega
        omega
      · have hmod := pow10_mod_900 (e := k + 1) (by omega)
        omega
    have hok2 := window_ok2 (by omega) hqpos hm_eq hsq
    have hs10 : s % 10 = 4 := by dsimp [s]; omega
    rw [hwin, hs10] at hok2
    have hq12 : q % 10 = 1 ∨ q % 10 = 2 := by omega
    rcases hq12 with h1 | h1 <;> (rw [h1] at hok2; exact absurd hok2 (by decide))

private lemma case_3s_44 {m k q : ℕ} (hk : 6 ≤ k)
    (hm_eq : m = q * 10 ^ k + (rep 3 (k - 2) * 100 + 44)) (hqne : q = 0 ∨ q % 10 ≠ 3)
    (hm : List.IsChain (· ≥ ·) (Nat.digits 10 m))
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) : False := by
  set s := rep 3 (k - 2) * 100 + 44
  have h3s : 3 * s = 1 * 10 ^ k + 32 := by
    have := rep_three_eq (k - 2)
    have h10 : 10 ^ k = 10 ^ (k - 2) * 100 := by
      rw [show k = (k - 2) + 2 by omega, pow_add]; norm_num
    omega
  have hwin : s ^ 2 / 10 ^ (k - 1) % 100 = 82 := by
    refine linear_sq_window (by omega) (by decide) h3s (rem9 := 2) (by decide) ?_ ?_ (by decide)
    · have : 10000 ≤ 10 ^ (k - 1) := pow10_ge_10000 (by omega)
      omega
    · have hmod := pow10_mod_900 (e := k + 1) (by omega)
      omega
  by_cases hq0 : q = 0
  · subst hq0; simp only [zero_mul, zero_add] at hm_eq
    subst hm_eq
    have hm2 : 10 ^ k ≤ s ^ 2 := by
      have h10 : 10 ^ k = 10 * 10 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      exact pow10_le_sq (a := k - 1) (by omega) (by omega)
    exact contra_mod100 hsq (by rwa [Nat.sub_add_cancel (by omega)]) hwin (by decide)
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
    have hlt := q_mod_lt_of_peel (t := 2) (tail := 44) (a := k - 2) (by omega) (by decide) (by decide)
      (by simpa [Nat.sub_add_cancel (by omega : 2 ≤ k)] using hm_eq) hm hqpos (hqne.resolve_left hq0)
    have hok2 := window_ok2 (by omega) hqpos hm_eq hsq
    have hs10 : s % 10 = 4 := by dsimp [s]; omega
    rw [hwin, hs10] at hok2
    have hq12 : q % 10 = 1 ∨ q % 10 = 2 := by omega
    rcases hq12 with h1 | h1 <;> (rw [h1] at hok2; exact absurd hok2 (by decide))

private lemma case_3s_5 {m k q : ℕ} (hk : 6 ≤ k)
    (hm_eq : m = q * 10 ^ k + (rep 3 (k - 1) * 10 + 5)) (hqne : q = 0 ∨ q % 10 ≠ 3)
    (hm : List.IsChain (· ≥ ·) (Nat.digits 10 m))
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) :
    ∃ a, Nat.digits 10 m = 5 :: List.replicate a 3 := by
  set s := rep 3 (k - 1) * 10 + 5
  have h3s : 3 * s = 1 * 10 ^ k + 5 := by
    have := rep_three_eq (k - 1)
    have h10 : 10 ^ k = 10 ^ (k - 1) * 10 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  by_cases hq0 : q = 0
  · subst hq0; simp only [zero_mul, zero_add] at hm_eq
    refine ⟨k - 1, ?_⟩
    rw [hm_eq]; dsimp only [s]; rw [show rep 3 (k - 1) * 10 + 5 = 5 + 10 * rep 3 (k - 1) by ring]
    exact digits_append_rep 5 3 (by decide) (by decide) (by decide) (by decide) (k - 1)
  · exfalso
    have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
    have hlt := q_mod_lt_of_peel (t := 1) (tail := 5) (a := k - 1) (by omega) (by decide) (by decide)
      (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hm_eq) hm hqpos (hqne.resolve_left hq0)
    have hwin : s ^ 2 / 10 ^ (k - 1) % 1000 = 122 := by
      refine linear_sq_window (by omega) (by decide) h3s (rem9 := 2) (by decide) ?_ ?_ (by decide)
      · have : 100 ≤ 10 ^ (k - 1) := pow10_ge_100 (by omega); omega
      · have hmod := pow10_mod_9000 (e := k + 1) (by omega); omega
    by_cases hq10 : q < 10
    · have hq12 : q = 1 ∨ q = 2 := by omega
      rcases hq12 with rfl | rfl
      · -- m = 1 3^(k-1) 5: 3*m = 4*10^k + 5, (m^2 / 10^(k-1)) % 1000 = 822 (8 > 2)
        have h3m : 3 * m = 4 * 10 ^ k + 5 := by omega
        have hm1000 : m ^ 2 / 10 ^ (k - 1) % 1000 = 822 := by
          refine linear_sq_window (by omega) (by decide) h3m (rem9 := 2) (by decide) ?_ ?_ (by decide)
          · have : 100 ≤ 10 ^ (k - 1) := pow10_ge_100 (by omega); omega
          · have hmod := pow10_mod_9000 (e := k + 1) (by omega); omega
        have hm2 : 10 ^ (k - 1 + 2) ≤ m ^ 2 := pow10_le_sq (a := k) (by omega) (by omega)
        exact contra_mod1000 hsq hm2 hm1000 (by decide)
      · -- m = 2 3^(k-1) 5: 233 * 10^(k-2) ≤ m < 234 * 10^(k-2)
        have h3m : 3 * m = 7 * 10 ^ k + 5 := by omega
        have hpow : 10 ^ k = 100 * 10 ^ (k - 2) := by
          rw [show k = 2 + (k - 2) by omega, pow_add]; norm_num
        have h100 : 100 ≤ 10 ^ (k - 2) := pow10_ge_100 (by omega)
        exact kill_233 (t := k - 2) (by omega) (by omega) hsq
    · have hq10' : 10 ≤ q := by omega
      have hok3 := window_ok3 (by omega) hq10' hm_eq hsq
      have hs_lt : s < 10 ^ k := by
        have h10 : 10 ^ k = 10 ^ (k - 1) * 10 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        have := rep_lt_pow (c := 3) (by decide) (k - 1)
        omega
      have hqmono := q_digits_mono hs_lt hm_eq hm
      have hd1_pos : 1 ≤ (q / 10) % 10 := digit_pos_of_isChain (k := 1) (by simpa using hq10') hqmono
      have hd1_le : (q / 10) % 10 ≤ q % 10 := by
        simpa using digit_mono_of_isChain (k := 0) (by simpa using hq10') hqmono
      have hs100 : s % 100 = 35 := by
        have := rep_three_eq (k - 1)
        have h10 : 10 ∣ 10 ^ (k - 1) := dvd_pow_self 10 (by omega)
        obtain ⟨c, hc⟩ := h10
        dsimp [s]; omega
      rw [hwin, hs100] at hok3
      have hqmod : q % 100 = 10 * ((q / 10) % 10) + q % 10 := by omega
      rw [hqmod] at hok3
      have hcases : (q / 10) % 10 = 1 ∧ q % 10 = 1 ∨
          (q / 10) % 10 = 1 ∧ q % 10 = 2 ∨ (q / 10) % 10 = 2 ∧ q % 10 = 2 := by omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2] at hok3; exact absurd hok3 (by decide))

private lemma case_3s_7 {m k q : ℕ} (hk : 6 ≤ k)
    (hm_eq : m = q * 10 ^ k + (rep 3 (k - 1) * 10 + 7)) (hqne : q = 0 ∨ q % 10 ≠ 3)
    (hm : List.IsChain (· ≥ ·) (Nat.digits 10 m))
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) :
    ∃ a b, Nat.digits 10 m = 7 :: (List.replicate b 6 ++ List.replicate a 3) := by
  set s := rep 3 (k - 1) * 10 + 7
  have h3s : 3 * s = 1 * 10 ^ k + 11 := by
    have := rep_three_eq (k - 1)
    have h10 : 10 ^ k = 10 ^ (k - 1) * 10 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  by_cases hq0 : q = 0
  · subst hq0; simp only [zero_mul, zero_add] at hm_eq
    refine ⟨k - 1, 0, ?_⟩
    rw [hm_eq]; dsimp only [s]; rw [show rep 3 (k - 1) * 10 + 7 = 7 + 10 * (rep 6 0 + 10 ^ 0 * rep 3 (k - 1)) by simp [rep]; ring]
    exact digits_367 0 (k - 1)
  · exfalso
    have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
    have hlt := q_mod_lt_of_peel (t := 1) (tail := 7) (a := k - 1) (by omega) (by decide) (by decide)
      (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hm_eq) hm hqpos (hqne.resolve_left hq0)
    have hwin : s ^ 2 / 10 ^ (k - 1) % 1000 = 135 := by
      refine linear_sq_window (by omega) (by decide) h3s (rem9 := 5) (by decide) ?_ ?_ (by decide)
      · have : 1000 ≤ 10 ^ (k - 1) := pow10_ge_1000 (by omega); omega
      · have hmod := pow10_mod_9000 (e := k + 1) (by omega); omega
    have hok2 := window_ok2 (by omega) hqpos hm_eq hsq
    have hs10 : s % 10 = 7 := by dsimp [s]; omega
    have hwin2 : s ^ 2 / 10 ^ (k - 1) % 100 = 35 := by omega
    rw [hwin2, hs10] at hok2
    have hqmod2 : q % 10 = 2 := by
      have h12 : q % 10 = 1 ∨ q % 10 = 2 := by omega
      rcases h12 with h1 | h1
      · rw [h1] at hok2; exact absurd hok2 (by decide)
      · exact h1
    by_cases hq10 : q < 10
    · have hq2 : q = 2 := by omega
      subst hq2
      have h3m : 3 * m = 7 * 10 ^ k + 11 := by omega
      have hpow : 10 ^ k = 100 * 10 ^ (k - 2) := by
        rw [show k = 2 + (k - 2) by omega, pow_add]; norm_num
      have h100 : 100 ≤ 10 ^ (k - 2) := pow10_ge_100 (by omega)
      exact kill_233 (t := k - 2) (by omega) (by omega) hsq
    · have hq10' : 10 ≤ q := by omega
      have hok3 := window_ok3 (by omega) hq10' hm_eq hsq
      have hs_lt : s < 10 ^ k := by
        have h10 : 10 ^ k = 10 ^ (k - 1) * 10 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        have := rep_lt_pow (c := 3) (by decide) (k - 1); omega
      have hqmono := q_digits_mono hs_lt hm_eq hm
      have hd1_pos : 1 ≤ (q / 10) % 10 := digit_pos_of_isChain (k := 1) (by simpa using hq10') hqmono
      have hd1_le : (q / 10) % 10 ≤ q % 10 := by
        simpa using digit_mono_of_isChain (k := 0) (by simpa using hq10') hqmono
      have hs100 : s % 100 = 37 := by
        have := rep_three_eq (k - 1)
        have h10 : 10 ∣ 10 ^ (k - 1) := dvd_pow_self 10 (by omega)
        obtain ⟨c, hc⟩ := h10
        dsimp [s]; omega
      rw [hwin, hs100] at hok3
      have hqmod : q % 100 = 10 * ((q / 10) % 10) + 2 := by omega
      rw [hqmod] at hok3
      have h12 : (q / 10) % 10 = 1 ∨ (q / 10) % 10 = 2 := by omega
      rcases h12 with h1 | h1 <;> (rw [h1] at hok3; exact absurd hok3 (by decide))

private lemma case_3s_8 {m k q : ℕ} (hk : 6 ≤ k)
    (hm_eq : m = q * 10 ^ k + (rep 3 (k - 1) * 10 + 8)) (hqne : q = 0 ∨ q % 10 ≠ 3)
    (hm : List.IsChain (· ≥ ·) (Nat.digits 10 m))
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) : False := by
  set s := rep 3 (k - 1) * 10 + 8
  have h3s : 3 * s = 1 * 10 ^ k + 14 := by
    have := rep_three_eq (k - 1)
    have h10 : 10 ^ k = 10 ^ (k - 1) * 10 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  have hwin : s ^ 2 / 10 ^ (k - 1) % 100 = 42 := by
    refine linear_sq_window (by omega) (by decide) h3s (rem9 := 2) (by decide) ?_ ?_ (by decide)
    · have : 1000 ≤ 10 ^ (k - 1) := pow10_ge_1000 (by omega); omega
    · have hmod := pow10_mod_900 (e := k + 1) (by omega); omega
  by_cases hq0 : q = 0
  · subst hq0; simp only [zero_mul, zero_add] at hm_eq
    subst hm_eq
    have hm2 : 10 ^ k ≤ s ^ 2 := by
      have h10 : 10 ^ k = 10 * 10 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      exact pow10_le_sq (a := k - 1) (by omega) (by omega)
    exact contra_mod100 hsq (by rwa [Nat.sub_add_cancel (by omega)]) hwin (by decide)
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
    have hlt := q_mod_lt_of_peel (t := 1) (tail := 8) (a := k - 1) (by omega) (by decide) (by decide)
      (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hm_eq) hm hqpos (hqne.resolve_left hq0)
    have hok2 := window_ok2 (by omega) hqpos hm_eq hsq
    have hs10 : s % 10 = 8 := by dsimp [s]; omega
    rw [hwin, hs10] at hok2
    have h12 : q % 10 = 1 ∨ q % 10 = 2 := by omega
    rcases h12 with h1 | h1 <;> (rw [h1] at hok2; exact absurd hok2 (by decide))

private lemma case_6s {m k q : ℕ} (hk : 6 ≤ k)
    (hm_eq : m = q * 10 ^ k + rep 6 k) (hqne : q = 0 ∨ q % 10 ≠ 6)
    (hm : List.IsChain (· ≥ ·) (Nat.digits 10 m))
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) : False := by
  by_cases hq0 : q = 0
  · subst hq0; simp only [zero_mul, zero_add] at hm_eq
    subst hm_eq
    have h9 : 9 * (rep 6 k) ^ 2 = (4 * 10 ^ k - 13) * 10 ^ k + (5 * 10 ^ k + 4) := by
      have hle : 13 ≤ 4 * 10 ^ k := by
        have : 10 ≤ 10 ^ k := pow10_ge_10 (by omega); omega
      zify [hle]
      have h1 : 3 * (rep 6 k : ℤ) + 2 = 2 * (10 : ℤ) ^ k := by exact_mod_cast rep_six_eq k
      nlinarith
    have hR : 5 * 10 ^ k + 4 < 9 * 10 ^ k := by
      have : 4 < 10 ^ k := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k))
      omega
    have hm100 : (rep 6 k) ^ 2 / 10 ^ k % 100 = 43 := by
      refine div_pow_mod_of_nine (by decide) h9 hR ?_ (by decide)
      have hmod := pow10_mod_900 (e := k) (by omega)
      have hle : 13 ≤ 4 * 10 ^ k := by
        have : 10 ≤ 10 ^ k := pow10_ge_10 (by omega); omega
      omega
    have hm2 : 10 ^ (k + 1) ≤ (rep 6 k) ^ 2 := by
      have := rep_six_eq k
      have h10 : 10 ^ k = 10 * 10 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      exact pow10_le_sq (a := k - 1) (by omega) (by omega)
    exact contra_mod100 hsq hm2 hm100 (by decide)
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
    have hlt := q_mod_lt_of_peel (a := k) (t := 0) (tail := 0) (by omega) (by decide) (by simp)
      (by simpa using hm_eq) hm hqpos (hqne.resolve_left hq0)
    have hwin := rep6_sq_window (k := k) (by omega)
    have hs1000 : rep 6 k % 1000 = 666 := by
      have := rep_six_eq k
      have h1000 : 1000 ∣ 10 ^ k := by rw [show k = 3 + (k - 3) by omega, pow_add]; exact dvd_mul_right 1000 _
      obtain ⟨c, hc⟩ := h1000
      omega
    have hok2 := window_ok2 (by omega) hqpos hm_eq hsq
    have hwin2 : (rep 6 k) ^ 2 / 10 ^ (k - 1) % 100 = 35 := by omega
    have hs10 : rep 6 k % 10 = 6 := by omega
    rw [hwin2, hs10] at hok2
    have hd0 : q % 10 = 1 ∨ q % 10 = 4 ∨ q % 10 = 5 := by
      have h15 : q % 10 = 1 ∨ q % 10 = 2 ∨ q % 10 = 3 ∨ q % 10 = 4 ∨ q % 10 = 5 := by omega
      rcases h15 with h | h | h | h | h
      · exact Or.inl h
      · rw [h] at hok2; exact absurd hok2 (by decide)
      · rw [h] at hok2; exact absurd hok2 (by decide)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    by_cases hq10 : q < 10
    · rcases hd0 with h | h | h
      · -- q = 1: 3*m = 5*10^k - 2, (m^2 / 10^k) % 100 = 75 (7 > 5)
        have hq1 : q = 1 := by omega
        subst hq1
        have h3m : 3 * m + 2 = 5 * 10 ^ k := by have := rep_six_eq k; omega
        have h9 : 9 * m ^ 2 = (25 * 10 ^ k - 25) * 10 ^ k + (5 * 10 ^ k + 4) := by
          have hle : 25 ≤ 25 * 10 ^ k := by
            have : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide); omega
          zify [hle]
          have h1 : 3 * (m : ℤ) + 2 = 5 * (10 : ℤ) ^ k := by exact_mod_cast h3m
          nlinarith
        have hR : 5 * 10 ^ k + 4 < 9 * 10 ^ k := by
          have : 4 < 10 ^ k := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k))
          omega
        have hm100 : m ^ 2 / 10 ^ k % 100 = 75 := by
          refine div_pow_mod_of_nine (by decide) h9 hR ?_ (by decide)
          have hmod := pow10_mod_900 (e := k) (by omega)
          have hle : 25 ≤ 25 * 10 ^ k := by
            have : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide); omega
          omega
        have hm2 : 10 ^ (k + 1) ≤ m ^ 2 := pow10_le_sq (a := k) (by omega) (by omega)
        exact contra_mod100 hsq hm2 hm100 (by decide)
      · -- q = 4: 466 * 10^(k-2) ≤ m < 467 * 10^(k-2)
        have hq4 : q = 4 := by omega
        subst hq4
        have h3m : 3 * m + 2 = 14 * 10 ^ k := by have := rep_six_eq k; omega
        have hpow : 10 ^ k = 100 * 10 ^ (k - 2) := by
          rw [show k = 2 + (k - 2) by omega, pow_add]; norm_num
        exact kill_466 (t := k - 2) (by omega) (by omega) hsq
      · -- q = 5: 56 * 10^(k-1) ≤ m < 57 * 10^(k-1)
        have hq5 : q = 5 := by omega
        subst hq5
        have h3m : 3 * m + 2 = 17 * 10 ^ k := by have := rep_six_eq k; omega
        have hpow : 10 ^ k = 10 * 10 ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        exact kill_56 (t := k - 1) (by omega) (by omega) hsq
    · have hq10' : 10 ≤ q := by omega
      have hok3 := window_ok3 (by omega) hq10' hm_eq hsq
      have hqmono := q_digits_mono (rep_lt_pow (by decide) k) hm_eq hm
      have hd1_pos : 1 ≤ (q / 10) % 10 := digit_pos_of_isChain (k := 1) (by simpa using hq10') hqmono
      have hd1_le : (q / 10) % 10 ≤ q % 10 := by
        simpa using digit_mono_of_isChain (k := 0) (by simpa using hq10') hqmono
      have hwin3 : (rep 6 k) ^ 2 / 10 ^ (k - 1) % 1000 = 435 := by omega
      have hs100 : rep 6 k % 100 = 66 := by omega
      rw [hwin3, hs100] at hok3
      have hq100_cases : q % 100 = 24 ∨ q % 100 = 15 := by
        have hqmod : q % 100 = 10 * ((q / 10) % 10) + q % 10 := by omega
        rw [hqmod] at hok3
        rcases hd0 with h0 | h0 | h0
        · have h1 : (q / 10) % 10 = 1 := by omega
          rw [h0, h1] at hok3; exact absurd hok3 (by decide)
        · have h1 : (q / 10) % 10 = 1 ∨ (q / 10) % 10 = 2 ∨ (q / 10) % 10 = 3 ∨ (q / 10) % 10 = 4 := by omega
          rcases h1 with h1 | h1 | h1 | h1
          · rw [h0, h1] at hok3; exact absurd hok3 (by decide)
          · left; omega
          · rw [h0, h1] at hok3; exact absurd hok3 (by decide)
          · rw [h0, h1] at hok3; exact absurd hok3 (by decide)
        · have h1 : (q / 10) % 10 = 1 ∨ (q / 10) % 10 = 2 ∨ (q / 10) % 10 = 3 ∨ (q / 10) % 10 = 4 ∨ (q / 10) % 10 = 5 := by omega
          rcases h1 with h1 | h1 | h1 | h1 | h1
          · right; omega
          · rw [h0, h1] at hok3; exact absurd hok3 (by decide)
          · rw [h0, h1] at hok3; exact absurd hok3 (by decide)
          · rw [h0, h1] at hok3; exact absurd hok3 (by decide)
          · rw [h0, h1] at hok3; exact absurd hok3 (by decide)
      by_cases hq100_lt : q < 100
      · rcases hq100_cases with h | h
        · have hq24 : q = 24 := by omega
          subst hq24
          have h3m : 3 * m + 2 = 74 * 10 ^ k := by have := rep_six_eq k; omega
          have hpow : 10 ^ k = 10 * 10 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          exact kill_246 (t := k - 1) (by omega) (by omega) hsq
        · have hq15 : q = 15 := by omega
          subst hq15
          have h3m : 3 * m + 2 = 47 * 10 ^ k := by have := rep_six_eq k; omega
          have hpow : 10 ^ k = 1000 * 10 ^ (k - 3) := by
            rw [show k = 3 + (k - 3) by omega, pow_add]; norm_num
          exact kill_15666 (t := k - 3) (by omega) (by omega) hsq
      · have hq100' : 100 ≤ q := by omega
        have hok4 := window_ok4 (by omega) hq100' hm_eq hsq
        have hd2_pos : 1 ≤ (q / 100) % 10 := digit_pos_of_isChain (k := 2) (by simpa using hq100') hqmono
        have hd2_le : (q / 100) % 10 ≤ (q / 10) % 10 := by
          simpa using digit_mono_of_isChain (k := 1) (by simpa using hq100') hqmono
        rw [hwin, hs1000] at hok4
        rcases hq100_cases with h | h
        · have hd2 : (q / 100) % 10 = 1 ∨ (q / 100) % 10 = 2 := by omega
          rcases hd2 with h2 | h2
          · have hq1000 : q % 1000 = 124 := by omega
            rw [hq1000] at hok4; exact absurd hok4 (by decide)
          · have hq1000 : q % 1000 = 224 := by omega
            rw [hq1000] at hok4; exact absurd hok4 (by decide)
        · have hd2 : (q / 100) % 10 = 1 := by omega
          have hq1000 : q % 1000 = 115 := by omega
          rw [hq1000] at hok4; exact absurd hok4 (by decide)

private lemma case_6s_8 {m k q : ℕ} (hk : 6 ≤ k)
    (hm_eq : m = q * 10 ^ k + (rep 6 (k - 1) * 10 + 8)) (hqne : q = 0 ∨ q % 10 ≠ 6)
    (hm : List.IsChain (· ≥ ·) (Nat.digits 10 m))
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) : False := by
  set s := rep 6 (k - 1) * 10 + 8
  have h3s : 3 * s = 2 * 10 ^ k + 4 := by
    have := rep_six_eq (k - 1)
    have h10 : 10 ^ k = 10 ^ (k - 1) * 10 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  have hwin : s ^ 2 / 10 ^ (k - 1) % 1000 = 462 := by
    refine linear_sq_window (by omega) (by decide) h3s (rem9 := 2) (by decide) ?_ ?_ (by decide)
    · have : 100 ≤ 10 ^ (k - 1) := pow10_ge_100 (by omega); omega
    · have hmod := pow10_mod_9000 (e := k + 1) (by omega); omega
  by_cases hq0 : q = 0
  · subst hq0; simp only [zero_mul, zero_add] at hm_eq
    subst hm_eq
    have hm2 : 10 ^ k ≤ s ^ 2 := by
      have h10 : 10 ^ k = 10 * 10 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      exact pow10_le_sq (a := k - 1) (by omega) (by omega)
    exact contra_mod100 hsq (by rwa [Nat.sub_add_cancel (by omega)]) (by omega : s ^ 2 / 10 ^ (k - 1) % 100 = 62) (by decide)
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
    have hlt := q_mod_lt_of_peel (t := 1) (tail := 8) (a := k - 1) (by omega) (by decide) (by decide)
      (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hm_eq) hm hqpos (hqne.resolve_left hq0)
    have hok2 := window_ok2 (by omega) hqpos hm_eq hsq
    have hs10 : s % 10 = 8 := by dsimp [s]; omega
    have hwin2 : s ^ 2 / 10 ^ (k - 1) % 100 = 62 := by omega
    rw [hwin2, hs10] at hok2
    have hqmod1 : q % 10 = 1 := by
      have h15 : q % 10 = 1 ∨ q % 10 = 2 ∨ q % 10 = 3 ∨ q % 10 = 4 ∨ q % 10 = 5 := by omega
      rcases h15 with h | h | h | h | h
      · exact h
      · rw [h] at hok2; exact absurd hok2 (by decide)
      · rw [h] at hok2; exact absurd hok2 (by decide)
      · rw [h] at hok2; exact absurd hok2 (by decide)
      · rw [h] at hok2; exact absurd hok2 (by decide)
    by_cases hq10 : q < 10
    · have hq1 : q = 1 := by omega
      subst hq1
      have h3m : 3 * m = 5 * 10 ^ k + 4 := by omega
      have hm1000 : m ^ 2 / 10 ^ (k - 1) % 1000 = 822 := by
        refine linear_sq_window (by omega) (by decide) h3m (rem9 := 2) (by decide) ?_ ?_ (by decide)
        · have : 100 ≤ 10 ^ (k - 1) := pow10_ge_100 (by omega); omega
        · have hmod := pow10_mod_9000 (e := k + 1) (by omega); omega
      have hm2 : 10 ^ (k - 1 + 2) ≤ m ^ 2 := pow10_le_sq (a := k) (by omega) (by omega)
      exact contra_mod1000 hsq hm2 hm1000 (by decide)
    · have hq10' : 10 ≤ q := by omega
      have hok3 := window_ok3 (by omega) hq10' hm_eq hsq
      have hs_lt : s < 10 ^ k := by
        have h10 : 10 ^ k = 10 ^ (k - 1) * 10 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        have := rep_lt_pow (c := 6) (by decide) (k - 1); omega
      have hqmono := q_digits_mono hs_lt hm_eq hm
      have hd1_pos : 1 ≤ (q / 10) % 10 := digit_pos_of_isChain (k := 1) (by simpa using hq10') hqmono
      have hd1_le : (q / 10) % 10 ≤ q % 10 := by
        simpa using digit_mono_of_isChain (k := 0) (by simpa using hq10') hqmono
      have hq100 : q % 100 = 11 := by omega
      have hs100 : s % 100 = 68 := by
        have := rep_six_eq (k - 1)
        have h10 : 10 ∣ 10 ^ (k - 1) := dvd_pow_self 10 (by omega)
        obtain ⟨c, hc⟩ := h10
        dsimp [s]; omega
      rw [hwin, hs100, hq100] at hok3
      exact absurd hok3 (by decide)

-- Sub-branch 9A: m ends in 3^a 6^b 7 (a ≥ 1, b ≥ 1, a + b + 1 ≥ 6).
private lemma case_3a_6b_7 {m a b r : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 6 ≤ a + b + 1)
    (hm_eq : m = r * 10 ^ (a + b + 1) + (rep 3 a * 10 ^ (b + 1) + (rep 6 b * 10 + 7)))
    (hrne : r = 0 ∨ r % 10 ≠ 3)
    (hm : List.IsChain (· ≥ ·) (Nat.digits 10 m))
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) :
    ∃ a' b', Nat.digits 10 m = 7 :: (List.replicate b' 6 ++ List.replicate a' 3) := by
  set k := a + b + 1
  set s := rep 3 a * 10 ^ (b + 1) + (rep 6 b * 10 + 7)
  have h3s : 3 * s = 10 ^ k + 10 ^ (b + 1) + 1 := by
    have h3 := rep_three_eq a
    have h6 := rep_six_eq b
    have h10b : 10 ^ (b + 1) = 10 ^ b * 10 := by rw [pow_succ]
    have h10k : 10 ^ k = 10 ^ a * 10 ^ (b + 1) := by rw [← pow_add]; congr 1
    dsimp [s]; nlinarith
  by_cases hr0 : r = 0
  · subst hr0; simp only [zero_mul, zero_add] at hm_eq
    refine ⟨a, b, ?_⟩
    rw [hm_eq]; dsimp only [s]
    have hrew : rep 3 a * 10 ^ (b + 1) + (rep 6 b * 10 + 7) = 7 + 10 * (rep 6 b + 10 ^ b * rep 3 a) := by
      rw [pow_succ]; ring
    rw [hrew]
    exact digits_367 b a
  · exfalso
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    have htail_lt : rep 6 b * 10 + 7 < 10 ^ (b + 1) := by
      have := rep_lt_pow (c := 6) (by decide) b
      rw [pow_succ]; omega
    have hlt := q_mod_lt_of_peel (t := b + 1) (tail := rep 6 b * 10 + 7) (a := a) ha (by decide) htail_lt
      (by simpa [show a + (b + 1) = k by omega] using hm_eq) hm hrpos (hrne.resolve_left hr0)
    -- Compute (s^2 / 10^(k-1)) % 1000 ∈ {335, 336, 346, 446}
    have hwin_cases : s ^ 2 / 10 ^ (k - 1) % 1000 = 335 ∨ s ^ 2 / 10 ^ (k - 1) % 1000 = 336 ∨
        s ^ 2 / 10 ^ (k - 1) % 1000 = 346 ∨ s ^ 2 / 10 ^ (k - 1) % 1000 = 446 := by
      have h9s : 9 * s ^ 2 = 10 ^ (2 * k) + 2 * 10 ^ (k + b + 1) + 10 ^ (2 * b + 2) +
          2 * 10 ^ k + 2 * 10 ^ (b + 1) + 1 := by
        have h1 : 10 ^ (2 * k) = (10 ^ k) ^ 2 := by rw [← pow_mul]; congr 1; omega
        have h2 : 10 ^ (k + b + 1) = 10 ^ k * 10 ^ (b + 1) := by rw [← pow_add]; congr 1
        have h3 : 10 ^ (2 * b + 2) = (10 ^ (b + 1)) ^ 2 := by rw [← pow_mul]; congr 1; omega
        nlinarith [h3s]
      have h10k : 10 ^ k = 10 * 10 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h2k : 10 ^ (2 * k) = 10 ^ (k + 1) * 10 ^ (k - 1) := by rw [← pow_add]; congr 1; omega
      have hkb : 10 ^ (k + b + 1) = 10 ^ (b + 2) * 10 ^ (k - 1) := by rw [← pow_add]; congr 1; omega
      by_cases hgt : b + 2 ≤ a
      · -- a ≥ b + 2: 2b + 2 ≤ k - 1; rem9 = 5
        left
        have hR : 5 * 10 ^ (k - 1) + 10 ^ (2 * b + 2) + 2 * 10 ^ (b + 1) + 1 < 9 * 10 ^ (k - 1) := by
          have h1 : 10 ^ (2 * b + 2) ≤ 10 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 10 ^ (b + 1) ≤ 10 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h3 : 1 < 10 ^ (k - 1) := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k - 1))
          omega
        have h9' : 9 * s ^ 2 = (10 ^ (k + 1) + 2 * 10 ^ (b + 2) + 15) * 10 ^ (k - 1) +
            (5 * 10 ^ (k - 1) + 10 ^ (2 * b + 2) + 2 * 10 ^ (b + 1) + 1) := by
          rw [h9s, h2k, hkb, h10k]; ring
        refine div_pow_mod_of_nine (by decide) h9' hR ?_ (by decide)
        have hm1 := pow10_mod_9000 (e := k + 1) (by omega)
        have hm2 := pow10_mod_9000 (e := b + 2) (by omega)
        omega
      · by_cases heq1 : a = b + 1
        · -- a = b + 1: 2b + 2 = (k - 1) + 1; 1000 + 2000 + 24 = 3024 = 9 * 336
          right; left
          have h2b : 10 ^ (2 * b + 2) = 10 * 10 ^ (k - 1) := by
            rw [← pow_succ']; congr 1; omega
          have hR : 6 * 10 ^ (k - 1) + 2 * 10 ^ (b + 1) + 1 < 9 * 10 ^ (k - 1) := by
            have h2 : 10 ^ (b + 1) ≤ 10 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            have h3 : 1 < 10 ^ (k - 1) := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k - 1))
            omega
          have h9' : 9 * s ^ 2 = (10 ^ (k + 1) + 2 * 10 ^ (b + 2) + 24) * 10 ^ (k - 1) +
              (6 * 10 ^ (k - 1) + 2 * 10 ^ (b + 1) + 1) := by
            rw [h9s, h2k, hkb, h10k, h2b]; ring
          refine div_pow_mod_of_nine (by decide) h9' hR ?_ (by decide)
          have hm1 := pow10_mod_9000 (e := k + 1) (by omega)
          have hm2 := pow10_mod_9000 (e := b + 2) (by omega)
          omega
        · by_cases heq0 : a = b
          · -- a = b: 2b + 2 = (k - 1) + 2; 1000 + 2000 + 114 = 3114 = 9 * 346
            right; right; left
            have h2b : 10 ^ (2 * b + 2) = 100 * 10 ^ (k - 1) := by
              rw [show 2 * b + 2 = 2 + (k - 1) by omega, pow_add]; norm_num
            have hR : 6 * 10 ^ (k - 1) + 2 * 10 ^ (b + 1) + 1 < 9 * 10 ^ (k - 1) := by
              have h2 : 10 ^ (b + 1) ≤ 10 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              have h3 : 1 < 10 ^ (k - 1) := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k - 1))
              omega
            have h9' : 9 * s ^ 2 = (10 ^ (k + 1) + 2 * 10 ^ (b + 2) + 114) * 10 ^ (k - 1) +
                (6 * 10 ^ (k - 1) + 2 * 10 ^ (b + 1) + 1) := by
              rw [h9s, h2k, hkb, h10k, h2b]; ring
            refine div_pow_mod_of_nine (by decide) h9' hR ?_ (by decide)
            have hm1 := pow10_mod_9000 (e := k + 1) (by omega)
            have hm2 := pow10_mod_9000 (e := b + 2) (by omega)
            omega
          · -- a < b: 2b + 2 = (b - a + 2) + (k - 1), b - a + 2 ≥ 3; 4014 = 9 * 446
            right; right; right
            have h2b : 10 ^ (2 * b + 2) = 10 ^ (b - a + 2) * 10 ^ (k - 1) := by
              rw [← pow_add]; congr 1; omega
            have hR : 6 * 10 ^ (k - 1) + 2 * 10 ^ (b + 1) + 1 < 9 * 10 ^ (k - 1) := by
              have h2 : 10 ^ (b + 1) ≤ 10 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              have h3 : 1 < 10 ^ (k - 1) := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k - 1))
              omega
            have h9' : 9 * s ^ 2 = (10 ^ (k + 1) + 2 * 10 ^ (b + 2) + 10 ^ (b - a + 2) + 14) * 10 ^ (k - 1) +
                (6 * 10 ^ (k - 1) + 2 * 10 ^ (b + 1) + 1) := by
              rw [h9s, h2k, hkb, h10k, h2b]; ring
            refine div_pow_mod_of_nine (by decide) h9' hR ?_ (by decide)
            have hm1 := pow10_mod_9000 (e := k + 1) (by omega)
            have hm2 := pow10_mod_9000 (e := b + 2) (by omega)
            have hm3 := pow10_mod_9000 (e := b - a + 2) (by omega)
            omega
    have hs100 : s % 100 = 67 := by
      have h100 : 100 ∣ 10 ^ (b + 1) := by rw [show b + 1 = 2 + (b - 1) by omega, pow_add]; exact dvd_mul_right 100 _
      have h10 : 10 ∣ 10 ^ b := dvd_pow_self 10 (by omega)
      have h6 := rep_six_eq b
      obtain ⟨c1, hc1⟩ := h100
      obtain ⟨c2, hc2⟩ := h10
      dsimp only [s]
      rw [hc1, show rep 3 a * (100 * c1) = 100 * (rep 3 a * c1) by ring]
      omega
    have hok2 := window_ok2 (by omega) hrpos hm_eq hsq
    have hs10 : s % 10 = 7 := by omega
    have hr_mod2 : r % 10 = 2 := by
      have h12 : r % 10 = 1 ∨ r % 10 = 2 := by omega
      rcases h12 with h1 | h1
      · rw [hs10, h1] at hok2
        rcases hwin_cases with hw | hw | hw | hw
        · have hw2 : s ^ 2 / 10 ^ (k - 1) % 100 = 35 := by omega
          rw [hw2] at hok2; exact absurd hok2 (by decide)
        · have hw2 : s ^ 2 / 10 ^ (k - 1) % 100 = 36 := by omega
          rw [hw2] at hok2; exact absurd hok2 (by decide)
        · have hw2 : s ^ 2 / 10 ^ (k - 1) % 100 = 46 := by omega
          rw [hw2] at hok2; exact absurd hok2 (by decide)
        · have hw2 : s ^ 2 / 10 ^ (k - 1) % 100 = 46 := by omega
          rw [hw2] at hok2; exact absurd hok2 (by decide)
      · exact h1
    by_cases hr10 : r < 10
    · have hr2 : r = 2 := by omega
      subst hr2
      have h3m : 3 * m = 7 * 10 ^ k + 10 ^ (b + 1) + 1 := by omega
      by_cases ha2 : 2 ≤ a
      · -- 233 * 10^(k-2) ≤ m < 234 * 10^(k-2)
        have hpow : 10 ^ k = 100 * 10 ^ (k - 2) := by rw [show k = 2 + (k - 2) by omega, pow_add]; norm_num
        have hle : 10 ^ (b + 1) ≤ 10 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have h10 : 10 ≤ 10 ^ (k - 2) := pow10_ge_10 (by omega)
        exact kill_233 (t := k - 2) (by omega) (by omega) hsq
      · -- a = 1, so b ≥ 4, k = b + 2 ≥ 6; 23666 * 10^(b-2) ≤ m < 23667 * 10^(b-2)
        have ha1 : a = 1 := by omega
        have hb4 : 4 ≤ b := by omega
        have hpk : 10 ^ k = 10000 * 10 ^ (b - 2) := by rw [show k = 4 + (b - 2) by omega, pow_add]; norm_num
        have hpb : 10 ^ (b + 1) = 1000 * 10 ^ (b - 2) := by rw [show b + 1 = 3 + (b - 2) by omega, pow_add]; norm_num
        have h10 : 10 ≤ 10 ^ (b - 2) := pow10_ge_10 (by omega)
        exact kill_23666 (t := b - 2) (by omega) (by omega) hsq
    · have hr10' : 10 ≤ r := by omega
      have hok3 := window_ok3 (by omega) hr10' hm_eq hsq
      have hs_lt : s < 10 ^ k := by
        have h3 := rep_lt_pow (c := 3) (by decide) a
        have h10k : 10 ^ k = 10 ^ a * 10 ^ (b + 1) := by rw [← pow_add]; congr 1
        dsimp [s]; nlinarith
      have hrmono := q_digits_mono hs_lt hm_eq hm
      have hd1_pos : 1 ≤ (r / 10) % 10 := digit_pos_of_isChain (k := 1) (by simpa using hr10') hrmono
      have hd1_le : (r / 10) % 10 ≤ r % 10 := by
        simpa using digit_mono_of_isChain (k := 0) (by simpa using hr10') hrmono
      have hr100 : r % 100 = 12 ∨ r % 100 = 22 := by omega
      rw [hs100] at hok3
      rcases hwin_cases with hw | hw | hw | hw <;> rcases hr100 with hr | hr <;>
        (rw [hw, hr] at hok3; exact absurd hok3 (by decide))

-- Sub-branch 9B: m ends in 3^a 5 6^b 7 (a ≥ 1, b ≥ 1, a + b + 2 ≥ 6).
private lemma case_3a_5_6b_7 {m a b r : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 6 ≤ a + b + 2)
    (hm_eq : m = r * 10 ^ (a + b + 2) + (rep 3 a * 10 ^ (b + 2) + 5 * 10 ^ (b + 1) + (rep 6 b * 10 + 7)))
    (hrne : r = 0 ∨ r % 10 ≠ 3)
    (hm : List.IsChain (· ≥ ·) (Nat.digits 10 m))
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) : False := by
  set k := b + 1
  set K := a + b + 2
  set s := rep 3 a * 10 ^ (b + 2) + 5 * 10 ^ (b + 1) + (rep 6 b * 10 + 7)
  have h3s : 3 * s = 10 ^ K + 7 * 10 ^ k + 1 := by
    have h3 := rep_three_eq a
    have h6 := rep_six_eq b
    have h10k : 10 ^ k = 10 ^ b * 10 := by rw [pow_succ]
    have h10b2 : 10 ^ (b + 2) = 10 * 10 ^ k := by rw [pow_succ']
    have h10K : 10 ^ K = 10 ^ a * 10 ^ (b + 2) := by rw [← pow_add]; congr 1
    dsimp [s]; nlinarith
  have h9s : 9 * s ^ 2 = 10 ^ (2 * K) + 14 * 10 ^ (K + k) + 49 * 10 ^ (2 * k) +
      2 * 10 ^ K + 14 * 10 ^ k + 1 := by
    have h1 : 10 ^ (2 * K) = (10 ^ K) ^ 2 := by rw [← pow_mul]; congr 1; omega
    have h2 : 10 ^ (K + k) = 10 ^ K * 10 ^ k := by rw [← pow_add]
    have h3 : 10 ^ (2 * k) = (10 ^ k) ^ 2 := by rw [← pow_mul]; congr 1; omega
    nlinarith [h3s]
  by_cases hge : k ≤ a
  · -- a ≥ k (= b + 1): (m^2 / 10^(2k-1)) % 100 = (s^2 / 10^(2k-1)) % 100 = 43 (4 > 3)!
    have hK_ge : 2 * k + 1 ≤ K := by omega
    have hm_mod : m ^ 2 / 10 ^ (2 * k - 1) % 100 = s ^ 2 / 10 ^ (2 * k - 1) % 100 := by
      have hdiv : m ^ 2 / 10 ^ (2 * k - 1) =
          10 ^ (2 * K - (2 * k - 1)) * r ^ 2 + 2 * 10 ^ (K - (2 * k - 1)) * r * s + s ^ 2 / 10 ^ (2 * k - 1) := by
        have h1 : 10 ^ (2 * K) = 10 ^ (2 * K - (2 * k - 1)) * 10 ^ (2 * k - 1) := by
          rw [← pow_add]; congr 1; omega
        have h2 : 10 ^ K = 10 ^ (K - (2 * k - 1)) * 10 ^ (2 * k - 1) := by
          rw [← pow_add]; congr 1; omega
        have hsq' : m ^ 2 = 10 ^ (2 * k - 1) *
            (10 ^ (2 * K - (2 * k - 1)) * r ^ 2 + 2 * 10 ^ (K - (2 * k - 1)) * r * s) + s ^ 2 := by
          rw [hm_eq]
          have h3 : (r * 10 ^ K + s) ^ 2 = r ^ 2 * 10 ^ (2 * K) + 2 * r * s * 10 ^ K + s ^ 2 := by
            rw [show 2 * K = K + K by omega, pow_add]; ring
          rw [h3, h1, h2]; ring
        rw [hsq', Nat.mul_add_div (by positivity)]
      rw [hdiv]
      have hd1 : 100 ∣ 10 ^ (2 * K - (2 * k - 1)) := by
        rw [show 2 * K - (2 * k - 1) = 2 + (2 * K - (2 * k - 1) - 2) by omega, pow_add]
        exact dvd_mul_right 100 _
      have hd2 : 100 ∣ 10 ^ (K - (2 * k - 1)) := by
        rw [show K - (2 * k - 1) = 2 + (K - (2 * k - 1) - 2) by omega, pow_add]
        exact dvd_mul_right 100 _
      obtain ⟨c1, hc1⟩ := hd1
      obtain ⟨c2, hc2⟩ := hd2
      rw [hc1, hc2,
        show 100 * c1 * r ^ 2 + 2 * (100 * c2) * r * s + s ^ 2 / 10 ^ (2 * k - 1) =
          s ^ 2 / 10 ^ (2 * k - 1) + 100 * (c1 * r ^ 2 + 2 * c2 * r * s) by ring,
        Nat.add_mul_mod_self_left]
    have hs43 : s ^ 2 / 10 ^ (2 * k - 1) % 100 = 43 := by
      have h1 : 10 ^ (2 * K) = 10 ^ (2 * a + 2 * k + 2 - (2 * k - 1)) * 10 ^ (2 * k - 1) := by
        rw [← pow_add]; congr 1; omega
      have h2 : 10 ^ (K + k) = 10 ^ (a + 2 * k + 1 - (2 * k - 1)) * 10 ^ (2 * k - 1) := by
        rw [← pow_add]; congr 1; omega
      have h3 : 10 ^ (2 * k) = 10 * 10 ^ (2 * k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h4 : 10 ^ K = 10 ^ (a - k + 2) * 10 ^ (2 * k - 1) := by
        rw [← pow_add]; congr 1; omega
      have h9' : 9 * s ^ 2 = (10 ^ (2 * a + 3) + 14 * 10 ^ (a + 2) + 2 * 10 ^ (a - k + 2) + 487) *
          10 ^ (2 * k - 1) + (3 * 10 ^ (2 * k - 1) + 14 * 10 ^ k + 1) := by
        rw [h9s, h1, h2, h3, h4]
        have he1 : 2 * a + 2 * k + 2 - (2 * k - 1) = 2 * a + 3 := by omega
        have he2 : a + 2 * k + 1 - (2 * k - 1) = a + 2 := by omega
        rw [he1, he2]; ring
      have hR : 3 * 10 ^ (2 * k - 1) + 14 * 10 ^ k + 1 < 9 * 10 ^ (2 * k - 1) := by
        have h10 : 10 * 10 ^ k ≤ 10 ^ (2 * k - 1) := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h1' : 1 < 10 ^ k := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k))
        omega
      refine div_pow_mod_of_nine (by decide) h9' hR ?_ (by decide)
      have hm1 := pow10_mod_900 (e := 2 * a + 3) (by omega)
      have hm2 := pow10_mod_900 (e := a + 2) (by omega)
      have hm3 := pow10_mod_900 (e := a - k + 2) (by omega)
      omega
    have hm2 : 10 ^ (2 * k - 1 + 1) ≤ m ^ 2 := by
      have h10 : 10 ^ K = 10 * 10 ^ (K - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      exact pow10_le_sq (a := K - 1) (by omega) (by omega)
    exact contra_mod100 hsq hm2 (hm_mod.trans hs43) (by decide)
  · -- a ≤ b (so a < k): (s^2 / 10^(K-1)) % 100 ∈ {13, 23}, killing r > 0; then r = 0 gives (s^2 / 10^(2k)) % 100 = 72!
    have hab_le : a ≤ b := by omega
    by_cases hr0 : r = 0
    · subst hr0; simp only [zero_mul, zero_add] at hm_eq
      subst hm_eq
      -- (s^2 / 10^(2k)) % 100 = 72 (7 > 2)!
      have h1 : 10 ^ (2 * K) = 10 ^ (2 * a + 2) * 10 ^ (2 * k) := by rw [← pow_add]; congr 1; omega
      have h2 : 10 ^ (K + k) = 10 ^ (a + 1) * 10 ^ (2 * k) := by rw [← pow_add]; congr 1; omega
      have h9' : 9 * s ^ 2 = (10 ^ (2 * a + 2) + 14 * 10 ^ (a + 1) + 48) * 10 ^ (2 * k) +
          (10 ^ (2 * k) + 2 * 10 ^ K + 14 * 10 ^ k + 1) := by
        rw [h9s, h1, h2]; ring
      have hR : 10 ^ (2 * k) + 2 * 10 ^ K + 14 * 10 ^ k + 1 < 9 * 10 ^ (2 * k) := by
        have hK2k : 10 ^ K ≤ 10 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
        have h10k : 100 * 10 ^ k ≤ 10 ^ (2 * k) := by
          rw [show (100 : ℕ) = 10 ^ 2 by norm_num, ← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have h1' : 1 < 10 ^ (2 * k) := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ 2 * k))
        omega
      have hs72 : s ^ 2 / 10 ^ (2 * k) % 100 = 72 := by
        refine div_pow_mod_of_nine (by decide) h9' hR ?_ (by decide)
        have hm1 := pow10_mod_900 (e := 2 * a + 2) (by omega)
        have hm2 := pow10_mod_900 (e := a + 1) (by omega)
        omega
      have hm2 : 10 ^ (2 * k + 1) ≤ s ^ 2 := by
        have h10 : 10 ^ K = 10 * 10 ^ (K - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        exact pow10_le_sq (a := K - 1) (by omega) (by omega)
      exact contra_mod100 hsq hm2 hs72 (by decide)
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      have htail_lt : 5 * 10 ^ (b + 1) + (rep 6 b * 10 + 7) < 10 ^ (b + 2) := by
        have := rep_lt_pow (c := 6) (by decide) b
        rw [pow_succ, pow_succ]; omega
      have hlt := q_mod_lt_of_peel (t := b + 2) (tail := 5 * 10 ^ (b + 1) + (rep 6 b * 10 + 7)) (a := a)
        ha (by decide) htail_lt (by rw [hm_eq]; dsimp only [s, K]; ring)
        hm hrpos (hrne.resolve_left hr0)
      have hwin_cases : s ^ 2 / 10 ^ (K - 1) % 100 = 13 ∨ s ^ 2 / 10 ^ (K - 1) % 100 = 23 := by
        have h10K : 10 ^ K = 10 * 10 ^ (K - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have h2K : 10 ^ (2 * K) = 10 ^ (K + 1) * 10 ^ (K - 1) := by rw [← pow_add]; congr 1; omega
        have hKk : 10 ^ (K + k) = 10 ^ (k + 1) * 10 ^ (K - 1) := by rw [← pow_add]; congr 1; omega
        by_cases heq : a = b
        · -- a = b: 2k = (K - 1) + 1
          right
          have h2k : 10 ^ (2 * k) = 10 * 10 ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
          have h9' : 9 * s ^ 2 = (10 ^ (K + 1) + 14 * 10 ^ (k + 1) + 507) * 10 ^ (K - 1) +
              (3 * 10 ^ (K - 1) + 14 * 10 ^ k + 1) := by
            rw [h9s, h2K, hKk, h2k, h10K]; ring
          have hR : 3 * 10 ^ (K - 1) + 14 * 10 ^ k + 1 < 9 * 10 ^ (K - 1) := by
            have h10 : 10 * 10 ^ k ≤ 10 ^ (K - 1) := by
              rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
            have h1' : 1 < 10 ^ k := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k))
            omega
          refine div_pow_mod_of_nine (by decide) h9' hR ?_ (by decide)
          have hm1 := pow10_mod_900 (e := K + 1) (by omega)
          have hm2 := pow10_mod_900 (e := k + 1) (by omega)
          omega
        · -- a < b: 2k = (b - a + 1) + (K - 1), b - a + 1 ≥ 2
          left
          have h2k : 10 ^ (2 * k) = 10 ^ (b - a + 1) * 10 ^ (K - 1) := by rw [← pow_add]; congr 1; omega
          have h9' : 9 * s ^ 2 = (10 ^ (K + 1) + 14 * 10 ^ (k + 1) + 49 * 10 ^ (b - a + 1) + 17) *
              10 ^ (K - 1) + (3 * 10 ^ (K - 1) + 14 * 10 ^ k + 1) := by
            rw [h9s, h2K, hKk, h2k, h10K]; ring
          have hR : 3 * 10 ^ (K - 1) + 14 * 10 ^ k + 1 < 9 * 10 ^ (K - 1) := by
            have h10 : 10 * 10 ^ k ≤ 10 ^ (K - 1) := by
              rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
            have h1' : 1 < 10 ^ k := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k))
            omega
          refine div_pow_mod_of_nine (by decide) h9' hR ?_ (by decide)
          have hm1 := pow10_mod_900 (e := K + 1) (by omega)
          have hm2 := pow10_mod_900 (e := k + 1) (by omega)
          have hm3 := pow10_mod_900 (e := b - a + 1) (by omega)
          omega
      have hok2 := window_ok2 (by omega) hrpos hm_eq hsq
      have hs10 : s % 10 = 7 := by
        have h10b1 : 10 ∣ 10 ^ (b + 1) := dvd_pow_self 10 (by omega)
        have h10b2 : 10 ∣ 10 ^ (b + 2) := dvd_pow_self 10 (by omega)
        obtain ⟨c1, hc1⟩ := h10b1; obtain ⟨c2, hc2⟩ := h10b2
        dsimp only [s]
        rw [hc1, hc2,
          show rep 3 a * (10 * c2) + 5 * (10 * c1) + (rep 6 b * 10 + 7) =
            7 + 10 * (rep 3 a * c2 + 5 * c1 + rep 6 b) by ring,
          Nat.add_mul_mod_self_left]
      rw [hs10] at hok2
      have h12 : r % 10 = 1 ∨ r % 10 = 2 := by omega
      rcases hwin_cases with hw | hw <;> rcases h12 with hr | hr <;>
        (rw [hw, hr] at hok2; exact absurd hok2 (by decide))

-- Branch 9: m ends in 6^b 7 (b ≥ 5, k = b + 1 ≥ 6).
private lemma case_6s_7 {m b q : ℕ} (hb : 5 ≤ b)
    (hm_eq : m = q * 10 ^ (b + 1) + (rep 6 b * 10 + 7)) (hqne : q = 0 ∨ q % 10 ≠ 6)
    (hm : List.IsChain (· ≥ ·) (Nat.digits 10 m))
    (hsq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2))) :
    (∃ a, Nat.digits 10 m = 7 :: (List.replicate a 6 ++ [1])) ∨
    (∃ a b', Nat.digits 10 m = 7 :: (List.replicate b' 6 ++ List.replicate a 3)) := by
  set k := b + 1
  set s := rep 6 b * 10 + 7
  have h3s : 3 * s = 2 * 10 ^ k + 1 := by
    have := rep_six_eq b
    have h10 : 10 ^ k = 10 ^ b * 10 := by rw [pow_succ]
    omega
  by_cases hq0 : q = 0
  · subst hq0; simp only [zero_mul, zero_add] at hm_eq
    right; refine ⟨0, b, ?_⟩
    rw [hm_eq]; dsimp only [s]; rw [show rep 6 b * 10 + 7 = 7 + 10 * (rep 6 b + 10 ^ b * rep 3 0) by simp [rep]; ring]
    exact digits_367 b 0
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
    have hlt := q_mod_lt_of_peel (t := 1) (tail := 7) (a := b) (by omega) (by decide) (by decide)
      (by simpa using hm_eq) hm hqpos (hqne.resolve_left hq0)
    have hwin : s ^ 2 / 10 ^ (k - 1) % 10000 = 4448 := by
      refine linear_sq_window (by omega) (by decide) h3s (rem9 := 8) (by decide) ?_ ?_ (by decide)
      · have : 10 ≤ 10 ^ (k - 1) := pow10_ge_10 (by omega); omega
      · have hmod := pow10_mod_90000 (e := k + 1) (by omega); omega
    have hs1000 : s % 1000 = 667 := by
      have := rep_six_eq b
      have h100 : 100 ∣ 10 ^ b := by rw [show b = 2 + (b - 2) by omega, pow_add]; exact dvd_mul_right 100 _
      obtain ⟨c, hc⟩ := h100
      dsimp [s]; omega
    have hok2 := window_ok2 (by omega) hqpos hm_eq hsq
    have hwin2 : s ^ 2 / 10 ^ (k - 1) % 100 = 48 := by omega
    have hs10 : s % 10 = 7 := by omega
    rw [hwin2, hs10] at hok2
    have hd0 : q % 10 = 1 ∨ q % 10 = 2 ∨ q % 10 = 3 ∨ q % 10 = 5 := by
      have h15 : q % 10 = 1 ∨ q % 10 = 2 ∨ q % 10 = 3 ∨ q % 10 = 4 ∨ q % 10 = 5 := by omega
      rcases h15 with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · rw [h] at hok2; exact absurd hok2 (by decide)
      · exact Or.inr (Or.inr (Or.inr h))
    have hs_lt : s < 10 ^ k := by
      have := rep_lt_pow (c := 6) (by decide) b
      rw [show k = b + 1 by rfl, pow_succ]; omega
    have hqmono := q_digits_mono hs_lt hm_eq hm
    rcases hd0 with h1 | h2 | h3 | h5
    · -- q % 10 = 1: q = 1 (target 1 6^b 7) or q = 11 (kill_11666) or q ≥ 100 (window_ok4)
      by_cases hq10 : q < 10
      · have hq1 : q = 1 := by omega
        subst hq1
        left; refine ⟨b, ?_⟩
        rw [hm_eq, show 1 * 10 ^ (b + 1) + (rep 6 b * 10 + 7) = 7 + 10 * (rep 6 b + 10 ^ b) by
          rw [pow_succ]; ring]
        exact digits_167 b
      · exfalso
        have hq10' : 10 ≤ q := by omega
        have hd1_pos : 1 ≤ (q / 10) % 10 := digit_pos_of_isChain (k := 1) (by simpa using hq10') hqmono
        have hd1_le : (q / 10) % 10 ≤ q % 10 := by
          simpa using digit_mono_of_isChain (k := 0) (by simpa using hq10') hqmono
        have hq100 : q % 100 = 11 := by omega
        by_cases hq100_lt : q < 100
        · have hq11 : q = 11 := by omega
          subst hq11
          have h3m : 3 * m = 35 * 10 ^ k + 1 := by omega
          have hpow : 10 ^ k = 1000 * 10 ^ (k - 3) := by rw [show k = 3 + (k - 3) by omega, pow_add]; norm_num
          have h10 : 10 ≤ 10 ^ (k - 3) := pow10_ge_10 (by omega)
          exact kill_11666 (t := k - 3) (by omega) (by omega) hsq
        · have hq100' : 100 ≤ q := by omega
          have hok4 := window_ok4 (by omega) hq100' hm_eq hsq
          have hd2_pos : 1 ≤ (q / 100) % 10 := digit_pos_of_isChain (k := 2) (by simpa using hq100') hqmono
          have hd2_le : (q / 100) % 10 ≤ (q / 10) % 10 := by
            simpa using digit_mono_of_isChain (k := 1) (by simpa using hq100') hqmono
          have hq1000 : q % 1000 = 111 := by omega
          rw [hwin, hs1000, hq1000] at hok4
          exact absurd hok4 (by decide)
    · -- q % 10 = 2: q = 2 (kill_266) or q ≥ 10 (window_ok3)
      exfalso
      by_cases hq10 : q < 10
      · have hq2 : q = 2 := by omega
        subst hq2
        have h3m : 3 * m = 8 * 10 ^ k + 1 := by omega
        have hpow : 10 ^ k = 100 * 10 ^ (k - 2) := by rw [show k = 2 + (k - 2) by omega, pow_add]; norm_num
        have h10 : 10 ≤ 10 ^ (k - 2) := pow10_ge_10 (by omega)
        exact kill_266 (t := k - 2) (by omega) (by omega) hsq
      · have hq10' : 10 ≤ q := by omega
        have hok3 := window_ok3 (by omega) hq10' hm_eq hsq
        have hd1_pos : 1 ≤ (q / 10) % 10 := digit_pos_of_isChain (k := 1) (by simpa using hq10') hqmono
        have hd1_le : (q / 10) % 10 ≤ q % 10 := by
          simpa using digit_mono_of_isChain (k := 0) (by simpa using hq10') hqmono
        have hwin3 : s ^ 2 / 10 ^ (k - 1) % 1000 = 448 := by omega
        have hs100 : s % 100 = 67 := by omega
        rw [hwin3, hs100] at hok3
        have h12 : q % 100 = 12 ∨ q % 100 = 22 := by omega
        rcases h12 with h | h <;> (rw [h] at hok3; exact absurd hok3 (by decide))
    · -- q % 10 = 3: peel maximal run of 3s from q → case_3a_6b_7!
      obtain ⟨a, r, hq_eq, hrne⟩ := peel_digit 3 (by decide) q
      have ha1 : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        subst ha0; simp [rep] at hq_eq
        rcases hrne with rfl | hne
        · omega
        · omega
      right
      refine case_3a_6b_7 (a := a) (b := b) ha1 (by omega) (by omega) ?_ hrne hm hsq
      rw [hm_eq, hq_eq, show a + b + 1 = a + (b + 1) by omega, pow_add]
      ring
    · -- q % 10 = 5: q = 5 (kill_56), q = 55 (kill_55), q % 100 = 35 (case_3a_5_6b_7), or window_ok3/4!
      exfalso
      by_cases hq10 : q < 10
      · have hq5 : q = 5 := by omega
        subst hq5
        have h3m : 3 * m = 17 * 10 ^ k + 1 := by omega
        have hpow : 10 ^ k = 10 * 10 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have h10 : 10 ≤ 10 ^ (k - 1) := pow10_ge_10 (by omega)
        exact kill_56 (t := k - 1) (by omega) (by omega) hsq
      · have hq10' : 10 ≤ q := by omega
        have hok3 := window_ok3 (by omega) hq10' hm_eq hsq
        have hd1_pos : 1 ≤ (q / 10) % 10 := digit_pos_of_isChain (k := 1) (by simpa using hq10') hqmono
        have hd1_le : (q / 10) % 10 ≤ q % 10 := by
          simpa using digit_mono_of_isChain (k := 0) (by simpa using hq10') hqmono
        have hwin3 : s ^ 2 / 10 ^ (k - 1) % 1000 = 448 := by omega
        have hs100 : s % 100 = 67 := by omega
        rw [hwin3, hs100] at hok3
        have hq100 : q % 100 = 35 ∨ q % 100 = 55 := by
          have h15 : (q / 10) % 10 = 1 ∨ (q / 10) % 10 = 2 ∨ (q / 10) % 10 = 3 ∨
              (q / 10) % 10 = 4 ∨ (q / 10) % 10 = 5 := by omega
          have hqm : q % 100 = 10 * ((q / 10) % 10) + 5 := by omega
          rw [hqm] at hok3
          rcases h15 with h | h | h | h | h
          · rw [h] at hok3; exact absurd hok3 (by decide)
          · rw [h] at hok3; exact absurd hok3 (by decide)
          · left; omega
          · rw [h] at hok3; exact absurd hok3 (by decide)
          · right; omega
        rcases hq100 with h35 | h55
        · -- q % 100 = 35: peel maximal run of 3s from q / 10 → case_3a_5_6b_7!
          obtain ⟨a, r, hq_eq, hrne⟩ := peel_digit 3 (by decide) (q / 10)
          have ha1 : 1 ≤ a := by
            by_contra h0
            have ha0 : a = 0 := by omega
            subst ha0; simp [rep] at hq_eq
            rcases hrne with rfl | hne <;> omega
          have hq_full : q = r * 10 ^ (a + 1) + rep 3 a * 10 + 5 := by
            have hdm : q = (q / 10) * 10 + 5 := by omega
            rw [hdm, hq_eq, pow_succ]; ring
          refine case_3a_5_6b_7 (a := a) (b := b) ha1 (by omega) (by omega) ?_ hrne hm hsq
          rw [hm_eq, hq_full, show a + b + 2 = (a + 1) + (b + 1) by omega,
            show b + 2 = 1 + (b + 1) by omega, pow_add, pow_add, pow_one]
          ring
        · -- q % 100 = 55: q = 55 (kill_55) or q ≥ 100 (window_ok4)!
          by_cases hq100_lt : q < 100
          · have hq55 : q = 55 := by omega
            subst hq55
            exact kill_55 (t := k) (by omega) (by omega) hsq
          · have hq100' : 100 ≤ q := by omega
            have hok4 := window_ok4 (by omega) hq100' hm_eq hsq
            have hd2_pos : 1 ≤ (q / 100) % 10 := digit_pos_of_isChain (k := 2) (by simpa using hq100') hqmono
            have hd2_le : (q / 100) % 10 ≤ (q / 10) % 10 := by
              simpa using digit_mono_of_isChain (k := 1) (by simpa using hq100') hqmono
            rw [hwin, hs1000] at hok4
            have h15 : (q / 100) % 10 = 1 ∨ (q / 100) % 10 = 2 ∨ (q / 100) % 10 = 3 ∨
                (q / 100) % 10 = 4 ∨ (q / 100) % 10 = 5 := by omega
            have hqm : q % 1000 = 100 * ((q / 100) % 10) + 55 := by omega
            rw [hqm] at hok4
            rcases h15 with h | h | h | h | h <;> (rw [h] at hok4; exact absurd hok4 (by decide))

/- ### Section 6: Dispatch from `S₆` and main theorem -/

private lemma target_of_S6_lt {m : ℕ} (hm : m ∈ S6_lt_targets) :
    (∃ a, Nat.digits 10 m = 4 :: List.replicate a 3) ∨
    (∃ a, Nat.digits 10 m = 5 :: List.replicate a 3) ∨
    (∃ a, Nat.digits 10 m = 7 :: (List.replicate a 6 ++ [1])) ∨
    (∃ a b, Nat.digits 10 m = 7 :: (List.replicate b 6 ++ List.replicate a 3)) := by
  simp only [S6_lt_targets, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨5, by decide⟩
  · exact Or.inr (Or.inl ⟨5, by decide⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨5, 0, by decide⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨4, 1, by decide⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨3, 2, by decide⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨2, 3, by decide⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨4, by decide⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨1, 4, by decide⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨0, 5, by decide⟩))

private lemma peel_ge_of_mod {m a q t tail c k : ℕ} (hcpos : 0 < c) (hc : c < 10)
    (ht : tail < 10 ^ t) (hk : t ≤ k)
    (hm_eq : m = q * 10 ^ (a + t) + (rep c a * 10 ^ t + tail))
    (hmod : m % 10 ^ k = rep c (k - t) * 10 ^ t + tail)
    (hqne : q = 0 ∨ q % 10 ≠ c) : k - t ≤ a := by
  by_contra hlt
  have ha_lt : a < k - t := by omega
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp only [zero_mul, zero_add] at hm_eq
    have hlt1 : rep c a * 10 ^ t + tail < rep c (k - t) * 10 ^ t + tail := by
      have : rep c a < rep c (k - t) := by
        have h1 : rep c a < 10 ^ a := rep_lt_pow hc a
        have haux : ∀ n, 1 ≤ n → 10 ^ (n - 1) ≤ rep c n := by
          intro n hn
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
          induction j with
          | zero => simp [rep]; omega
          | succ j ih =>
            have ih' : 10 ^ j ≤ rep c (j + 1) := by simpa using ih
            rw [show j + 1 + 1 - 1 = j + 1 by omega, pow_succ', rep]
            omega
        have h2 : 10 ^ (k - t - 1) ≤ rep c (k - t) := haux (k - t) (by omega)
        have h3 : 10 ^ a ≤ 10 ^ (k - t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      nlinarith
    have hmod_le : m % 10 ^ k ≤ m := Nat.mod_le m (10 ^ k)
    omega
  have hne := hqne.resolve_left hq0
  have hd1 : (m / 10 ^ (a + t)) % 10 = q % 10 := by
    have hs_lt : rep c a * 10 ^ t + tail < 10 ^ (a + t) := by
      have := rep_lt_pow hc a; rw [pow_add]; nlinarith
    have hdiv : m / 10 ^ (a + t) = q :=
      div_eq_of_bounds (by positivity) (by nlinarith) (by nlinarith)
    rw [hdiv]
  have hd2 : ((m % 10 ^ k) / 10 ^ (a + t)) % 10 = (m / 10 ^ (a + t)) % 10 := by
    have h10 : 10 ^ k = 10 ^ (k - (a + t)) * 10 ^ (a + t) := by rw [← pow_add]; congr 1; omega
    have h10' : 10 ∣ 10 ^ (k - (a + t)) := dvd_pow_self 10 (by omega)
    obtain ⟨u, hu⟩ := h10'
    rw [h10, Nat.mod_mul_left_div_self, hu, Nat.mod_mul_right_mod]
  have hd3 : ((rep c (k - t) * 10 ^ t + tail) / 10 ^ (a + t)) % 10 = c := by
    have hdiv : (rep c (k - t) * 10 ^ t + tail) / 10 ^ (a + t) = rep c (k - t) / 10 ^ a := by
      rw [show a + t = t + a by omega, pow_add, ← Nat.div_div_eq_div_mul,
        mul_comm (rep c (k - t)), Nat.mul_add_div (by positivity), Nat.div_eq_of_lt ht, add_zero]
    rw [hdiv]
    have hrep_div : ∀ n j, j < n → (rep c n / 10 ^ j) % 10 = c := by
      intro n j hjn
      induction j generalizing n with
      | zero =>
        obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
        simp [rep]; omega
      | succ j ih =>
        obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have : rep c (n' + 1) / 10 = rep c n' := by simp [rep]; omega
        rw [this]; exact ih n' (by omega)
    exact hrep_div (k - t) a ha_lt
  rw [hmod] at hd2
  omega

theorem h2_proof : OMA.R_mo_461569_R2.H2 := by
  intro m hm_gt hm hsq
  have hm5 : 10 ^ 5 ≤ m := by omega
  have hmem6 : m % 10 ^ 6 ∈ S6 := mem_S6 hm5 hm hsq
  by_cases hlt6 : m < 10 ^ 6
  · have hm_eq : m % 10 ^ 6 = m := Nat.mod_eq_of_lt hlt6
    rw [hm_eq] at hmem6
    exact target_of_S6_lt (S6_lt_check m hmem6 hsq)
  · have hm6 : 10 ^ 6 ≤ m := by omega
    have hsq7 : 10 ^ 7 ≤ m ^ 2 := by nlinarith
    have hmem7 : m % 10 ^ 7 ∈ stepList 6 [m % 10 ^ 6] :=
      mem_stepList (by simp) hm6 hsq7 hm hsq
    by_cases hact : m % 10 ^ 6 ∈ S6_active
    · simp only [S6_active, List.mem_cons, List.not_mem_nil, or_false] at hact
      rcases hact with h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · -- 333333
        obtain ⟨a, q, hq, hqne⟩ := peel_run_after m (t := 0) (tail := 0) (c := 3) (by decide) (by decide) (Nat.mod_one m)
        have ha6 : 6 ≤ a := by
          have := peel_ge_of_mod (k := 6) (t := 0) (tail := 0) (c := 3) (by decide) (by decide) (by decide) (by omega)
            hq (by convert h using 1; decide) hqne
          omega
        exact False.elim (case_3s ha6 (by simpa using hq) hqne hm hsq)
      · -- 333334
        obtain ⟨a, q, hq, hqne⟩ := peel_run_after m (t := 1) (tail := 4) (c := 3) (by decide) (by decide) (by omega)
        have ha5 : 5 ≤ a := by
          have := peel_ge_of_mod (k := 6) (t := 1) (tail := 4) (c := 3) (by decide) (by decide) (by decide) (by omega)
            hq (by convert h using 1; decide) hqne
          omega
        exact Or.inl (case_3s_4 (k := a + 1) (by omega) (by simpa using hq) hqne hm hsq)
      · -- 333335
        obtain ⟨a, q, hq, hqne⟩ := peel_run_after m (t := 1) (tail := 5) (c := 3) (by decide) (by decide) (by omega)
        have ha5 : 5 ≤ a := by
          have := peel_ge_of_mod (k := 6) (t := 1) (tail := 5) (c := 3) (by decide) (by decide) (by decide) (by omega)
            hq (by convert h using 1; decide) hqne
          omega
        exact Or.inr (Or.inl (case_3s_5 (k := a + 1) (by omega) (by simpa using hq) hqne hm hsq))
      · -- 333337
        obtain ⟨a, q, hq, hqne⟩ := peel_run_after m (t := 1) (tail := 7) (c := 3) (by decide) (by decide) (by omega)
        have ha5 : 5 ≤ a := by
          have := peel_ge_of_mod (k := 6) (t := 1) (tail := 7) (c := 3) (by decide) (by decide) (by decide) (by omega)
            hq (by convert h using 1; decide) hqne
          omega
        exact Or.inr (Or.inr (Or.inr (case_3s_7 (k := a + 1) (by omega) (by simpa using hq) hqne hm hsq)))
      · -- 333338
        obtain ⟨a, q, hq, hqne⟩ := peel_run_after m (t := 1) (tail := 8) (c := 3) (by decide) (by decide) (by omega)
        have ha5 : 5 ≤ a := by
          have := peel_ge_of_mod (k := 6) (t := 1) (tail := 8) (c := 3) (by decide) (by decide) (by decide) (by omega)
            hq (by convert h using 1; decide) hqne
          omega
        exact False.elim (case_3s_8 (k := a + 1) (by omega) (by simpa using hq) hqne hm hsq)
      · -- 333344
        obtain ⟨a, q, hq, hqne⟩ := peel_run_after m (t := 2) (tail := 44) (c := 3) (by decide) (by decide) (by omega)
        have ha4 : 4 ≤ a := by
          have := peel_ge_of_mod (k := 6) (t := 2) (tail := 44) (c := 3) (by decide) (by decide) (by decide) (by omega)
            hq (by convert h using 1; decide) hqne
          omega
        exact False.elim (case_3s_44 (k := a + 2) (by omega) (by simpa using hq) hqne hm hsq)
      · -- 666666
        obtain ⟨a, q, hq, hqne⟩ := peel_run_after m (t := 0) (tail := 0) (c := 6) (by decide) (by decide) (Nat.mod_one m)
        have ha6 : 6 ≤ a := by
          have := peel_ge_of_mod (k := 6) (t := 0) (tail := 0) (c := 6) (by decide) (by decide) (by decide) (by omega)
            hq (by convert h using 1; decide) hqne
          omega
        exact False.elim (case_6s ha6 (by simpa using hq) hqne hm hsq)
      · -- 666668
        obtain ⟨a, q, hq, hqne⟩ := peel_run_after m (t := 1) (tail := 8) (c := 6) (by decide) (by decide) (by omega)
        have ha5 : 5 ≤ a := by
          have := peel_ge_of_mod (k := 6) (t := 1) (tail := 8) (c := 6) (by decide) (by decide) (by decide) (by omega)
            hq (by convert h using 1; decide) hqne
          omega
        exact False.elim (case_6s_8 (k := a + 1) (by omega) (by simpa using hq) hqne hm hsq)
      · -- 666667
        obtain ⟨b, q, hq, hqne⟩ := peel_run_after m (t := 1) (tail := 7) (c := 6) (by decide) (by decide) (by omega)
        have hb5 : 5 ≤ b := by
          have := peel_ge_of_mod (k := 6) (t := 1) (tail := 7) (c := 6) (by decide) (by decide) (by decide) (by omega)
            hq (by convert h using 1; decide) hqne
          omega
        exact Or.inr (Or.inr (case_6s_7 hb5 (by simpa using hq) hqne hm hsq))
      · -- 366667: b = 4, a ≥ 1
        obtain ⟨a, r, hr, hrne⟩ := peel_run_after m (t := 5) (tail := 66667) (c := 3) (by decide) (by decide) (by omega)
        have ha1 : 1 ≤ a := by
          have := peel_ge_of_mod (k := 6) (t := 5) (tail := 66667) (c := 3) (by decide) (by decide) (by decide) (by omega)
            hr (by convert h using 1; decide) hrne
          omega
        have htail : (66667 : ℕ) = rep 6 4 * 10 + 7 := by decide
        exact Or.inr (Or.inr (Or.inr (case_3a_6b_7 ha1 (b := 4) (by decide) (by omega)
          (by rwa [← htail]) hrne hm hsq)))
      · -- 356667: b = 3, a ≥ 1
        obtain ⟨a, r, hr, hrne⟩ := peel_run_after m (t := 5) (tail := 56667) (c := 3) (by decide) (by decide) (by omega)
        have ha1 : 1 ≤ a := by
          have := peel_ge_of_mod (k := 6) (t := 5) (tail := 56667) (c := 3) (by decide) (by decide) (by decide) (by omega)
            hr (by convert h using 1; decide) hrne
          omega
        have htail : (56667 : ℕ) = 5 * 10 ^ (3 + 1) + (rep 6 3 * 10 + 7) := by decide
        exact False.elim (case_3a_5_6b_7 (a := a) (b := 3) ha1 (by decide) (by omega)
          (by rw [hr, htail]; ring) hrne hm hsq)
      · -- 336667: b = 3, a ≥ 2
        obtain ⟨a, r, hr, hrne⟩ := peel_run_after m (t := 4) (tail := 6667) (c := 3) (by decide) (by decide) (by omega)
        have ha2 : 2 ≤ a := by
          have := peel_ge_of_mod (k := 6) (t := 4) (tail := 6667) (c := 3) (by decide) (by decide) (by decide) (by omega)
            hr (by convert h using 1; decide) hrne
          omega
        have htail : (6667 : ℕ) = rep 6 3 * 10 + 7 := by decide
        exact Or.inr (Or.inr (Or.inr (case_3a_6b_7 (a := a) (b := 3) (by omega) (by decide) (by omega)
          (by rw [hr, htail]) hrne hm hsq)))
      · -- 333667: b = 2, a ≥ 3
        obtain ⟨a, r, hr, hrne⟩ := peel_run_after m (t := 3) (tail := 667) (c := 3) (by decide) (by decide) (by omega)
        have ha3 : 3 ≤ a := by
          have := peel_ge_of_mod (k := 6) (t := 3) (tail := 667) (c := 3) (by decide) (by decide) (by decide) (by omega)
            hr (by convert h using 1; decide) hrne
          omega
        have htail : (667 : ℕ) = rep 6 2 * 10 + 7 := by decide
        exact Or.inr (Or.inr (Or.inr (case_3a_6b_7 (a := a) (b := 2) (by omega) (by decide) (by omega)
          (by rw [hr, htail]) hrne hm hsq)))
      · -- 333367: b = 1, a ≥ 4
        obtain ⟨a, r, hr, hrne⟩ := peel_run_after m (t := 2) (tail := 67) (c := 3) (by decide) (by decide) (by omega)
        have ha4 : 4 ≤ a := by
          have := peel_ge_of_mod (k := 6) (t := 2) (tail := 67) (c := 3) (by decide) (by decide) (by decide) (by omega)
            hr (by convert h using 1; decide) hrne
          omega
        have htail : (67 : ℕ) = rep 6 1 * 10 + 7 := by decide
        exact Or.inr (Or.inr (Or.inr (case_3a_6b_7 (a := a) (b := 1) (by omega) (by decide) (by omega)
          (by rw [hr, htail]) hrne hm hsq)))
    · by_cases h566 : m % 10 ^ 6 = 566667
      · rw [h566] at hmem7
        rcases S6_566667_step (m % 10 ^ 7) hmem7 with h356 | ⟨hbad, hemp⟩
        · -- m % 10^7 = 3566667: b = 4, a ≥ 1
          obtain ⟨a, r, hr, hrne⟩ := peel_run_after m (t := 6) (tail := 566667) (c := 3) (by decide) (by decide) (by omega)
          have ha1 : 1 ≤ a := by
            have := peel_ge_of_mod (k := 7) (t := 6) (tail := 566667) (c := 3) (by decide) (by decide) (by decide) (by omega)
              hr (by convert h356 using 1; decide) hrne
            omega
          have htail : (566667 : ℕ) = 5 * 10 ^ (4 + 1) + (rep 6 4 * 10 + 7) := by decide
          exact False.elim (case_3a_5_6b_7 (a := a) (b := 4) ha1 (by decide) (by omega)
            (by rw [hr, htail]; ring) hrne hm hsq)
        · exfalso
          by_cases hlt7 : m < 10 ^ 7
          · rw [Nat.mod_eq_of_lt hlt7] at hbad; exact hbad hsq
          · have hm7 : 10 ^ 7 ≤ m := by omega
            have hsq8 : 10 ^ 8 ≤ m ^ 2 := by nlinarith
            have hmem8 : m % 10 ^ 8 ∈ stepList 7 [m % 10 ^ 7] :=
              mem_stepList (by simp) hm7 hsq8 hm hsq
            rw [hemp] at hmem8
            exact List.not_mem_nil hmem8
      · exfalso
        obtain ⟨hbad, hemp⟩ := S6_ge_filter (m % 10 ^ 6) hmem6 hact h566 (m % 10 ^ 7) hmem7
        by_cases hlt7 : m < 10 ^ 7
        · rw [Nat.mod_eq_of_lt hlt7] at hbad; exact hbad hsq
        · have hm7 : 10 ^ 7 ≤ m := by omega
          have hsq8 : 10 ^ 8 ≤ m ^ 2 := by nlinarith
          have hmem8 : m % 10 ^ 8 ∈ stepList 7 [m % 10 ^ 7] :=
            mem_stepList (by simp) hm7 hsq8 hm hsq
          rw [hemp] at hmem8
          exact List.not_mem_nil hmem8

end StronglySortedH2

theorem OMA.solution : OMA.R_mo_461569_R2.H2 :=
  StronglySortedH2.h2_proof

