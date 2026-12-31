import OMAReductions.R_oeis_a352991_R1_H2_R1_H3_R3_H2_R1_H2_R1

-- Step oeis-a352991.R1.H2.R1.H3.R3.H2.R1.H2.R1.H1
-- Sources: https://oeis.org/A001292 and https://oeis.org/A352991
-- The rotation identity adapts the prefix argument of the fifth-power proof
-- proofs/oeis-a352991.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.lean (PR #404518).
/-!
Keep exact decimal prefixes and scales to compute each rotation.
If v = b^p, then gcd(v, 1000#) divides b by squarefreeness.
A nontrivial gcd gives a high power divisibility test. When it equals one,
the base exceeds 1000, bounding p by the number of three-digit blocks.
For each possible prime p use a short list of primes q = p t + 1.
A nonzero p-th power modulo q must have t-th power one.
-/

open OMA.S_oeis_a352991 (concat)
open OMA.R_oeis_a352991_R1 (concat_snoc range'_snoc)
open OMA.R_oeis_a352991_R1_H2_R1 (concat_append)

namespace PrimeRotation

private def radix (n : ℕ) : ℕ :=
  if n < 10 then 10 else if n < 100 then 100 else if n < 1000 then 1000 else 10000

private def value : ℕ → ℕ
  | 0 => 0
  | n+1 => n+1 + radix (n+1) * value n

private def scale : ℕ → ℕ
  | 0 => 1
  | n+1 => radix (n+1) * scale n

private def cut (m r : ℕ) : ℕ :=
  scale r * value m + value r - scale m * value r

private def wheel : ℕ :=
  19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910

private def tests : List (ℕ × List ℕ) :=
  [(7, [4, 6, 10, 16, 18]),
   (11, [2, 6, 8, 18]),
   (13, [4, 6, 10, 12]),
   (17, [6, 8, 14]),
   (19, [10, 12, 22, 24]),
   (23, [2, 6, 12]),
   (29, [2, 8, 12]),
   (31, [10, 12, 22]),
   (37, [4, 6, 16]),
   (41, [2, 18, 20]),
   (43, [4, 10, 22, 24]),
   (47, [6, 14, 20]),
   (53, [2, 14, 20]),
   (59, [12, 14]),
   (61, [6, 12, 16]),
   (67, [4, 24]),
   (71, [8, 12, 18]),
   (73, [4, 6]),
   (79, [4, 18]),
   (83, [2, 6, 12]),
   (89, [2, 12]),
   (97, [4, 10, 16]),
   (101, [6, 8, 12]),
   (103, [6, 10]),
   (107, [6, 8]),
   (109, [10, 22]),
   (113, [2, 14]),
   (127, [4, 18, 24]),
   (131, [2, 6, 8]),
   (137, [6, 8]),
   (139, [4, 12, 18]),
   (149, [8, 12]),
   (151, [6, 10]),
   (157, [10, 24]),
   (163, [4, 16, 36]),
   (167, [14, 30]),
   (173, [2, 6]),
   (179, [2, 8]),
   (181, [6, 10]),
   (191, [2, 12]),
   (193, [4, 10, 16]),
   (197, [18, 24]),
   (199, [4, 12, 18]),
   (211, [10, 22]),
   (223, [12, 30]),
   (227, [24, 26]),
   (229, [12, 22]),
   (233, [2, 6, 12]),
   (239, [2, 8]),
   (241, [6, 10]),
   (251, [2, 18]),
   (257, [6, 38]),
   (263, [6, 20]),
   (269, [8, 12]),
   (271, [6, 10]),
   (277, [4, 6]),
   (281, [2, 12]),
   (283, [6, 24]),
   (293, [2, 6]),
   (307, [4, 18]),
   (311, [6, 12]),
   (313, [6, 16]),
   (317, [26, 30]),
   (331, [6, 16]),
   (337, [10, 16]),
   (347, [6, 8]),
   (349, [10, 24]),
   (353, [14, 42]),
   (359, [2, 30]),
   (367, [6, 10]),
   (373, [4, 6]),
   (379, [12, 18]),
   (383, [12, 30]),
   (389, [24, 38, 42]),
   (397, [6, 16]),
   (401, [8, 12, 18]),
   (409, [4, 10]),
   (419, [2, 14]),
   (421, [10, 16]),
   (431, [2, 8]),
   (433, [4, 12]),
   (439, [10, 30]),
   (443, [2, 6]),
   (449, [8, 14, 32]),
   (457, [30, 36]),
   (461, [6, 20]),
   (463, [12, 24]),
   (467, [6, 20]),
   (479, [8, 12]),
   (487, [4, 10]),
   (491, [2, 8]),
   (499, [4, 22]),
   (503, [6, 12]),
   (509, [2, 8]),
   (521, [32, 36]),
   (523, [10, 12]),
   (541, [18, 22]),
   (547, [10, 16]),
   (557, [6, 8]),
   (563, [14, 20]),
   (569, [12, 18]),
   (571, [10, 16]),
   (577, [4, 6, 36]),
   (587, [14, 18]),
   (593, [2, 6]),
   (599, [8, 14])]

private def witness (v p t : ℕ) : Bool :=
  let q := p * t + 1
  let z := v % q
  z != 0 && z ^ t % q != 1

private def reject (v : ℕ) : Bool :=
  let d := v.gcd wheel
  v % d ^ 7 != 0 ||
    ((if d == 1 then decide (1 < v ∧ v < 1000 ^ 600) else v % d ^ 31 != 0) &&
      tests.all fun test => test.2.any (witness v test.1))

private def omitCut (r : ℕ) : Bool :=
  (decide (10 ≤ r) && (r % 4 == 2 || (r % 25 != 0 && r % 5 == 0))) ||
  (decide (100 ≤ r) && ((r % 8 != 0 && r % 2 != 1) || (r % 125 != 0 && r % 5 == 0))) ||
  (r != 0 && decide (r < 10) && !decide (r ∈ ([1, 2, 3, 6, 7, 9] : List ℕ)))

private def row (m : ℕ) : Bool :=
  !decide (m % 9 ∈ ([0, 1, 4, 7, 8] : List ℕ)) ||
    (List.range m).all fun r => omitCut r || reject (cut m r)

private def simple (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 160).all fun i =>
    decide (n ≤ i + 2) || n % (i + 2) != 0

private theorem simple_iff (n : ℕ) (h : n < 160 ^ 2) : simple n = true ↔ n.Prime := by
  simp only [simple, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨hn, test⟩
    by_contra bad
    have sq := Nat.minFac_sq_le_self (show 0 < n by omega) bad
    have lo := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
    have hi : n.minFac < 160 := by nlinarith
    have lt : n.minFac < n := (Nat.not_prime_iff_minFac_lt hn).mp bad
    have u := test (n.minFac - 2) (by omega)
    rw [Nat.sub_add_cancel lo] at u
    exact u.elim (not_le.mpr lt) (fun no => no (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)))
  · intro hn
    refine ⟨hn.two_le, fun i _ => ?_⟩
    rcases le_or_gt n (i+2) with hle | hlt
    · exact Or.inl hle
    · exact Or.inr fun hzero =>
        (Nat.prime_def_lt'.mp hn).2 _ (by omega) hlt (Nat.dvd_of_mod_eq_zero hzero)

private def product : ℕ → ℕ
  | 0 => 1
  | i+1 => if simple (i+1) then product i * (i+1) else product i

private theorem prod_eq (n : ℕ) (hn : n ≤ 1000) : product n = primorial n := by
  induction n with
  | zero => exact primorial_zero.symm
  | succ n ih =>
    rw [product, ih (by omega)]
    have eq := simple_iff (n+1) (by omega)
    simp only [primorial, Finset.prod_filter]
    rw [Finset.prod_range_succ _ (n+1)]
    by_cases hp : (n + 1).Prime
    · rw [if_pos (eq.mpr hp), if_pos hp]
    · rw [if_neg (mt eq.mp hp), if_neg hp, mul_one]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem wheel_spec : wheel = primorial 1000 := by
  rw [← prod_eq 1000 le_rfl]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem primes : (tests.all fun test =>
    test.2.all fun t => decide (test.1 * t + 1 < 160 ^ 2) && simple (test.1 * t + 1)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem table : ∀ i : Fin 600, simple i.val = true → 7 ≤ i.val →
    i.val ∈ tests.map Prod.fst := by decide +kernel

private theorem covers (i : Fin 600) (hi : i.val.Prime) (lo : 7 ≤ i.val) :
    i.val ∈ tests.map Prod.fst :=
  table i ((simple_iff _ (by omega)).mpr hi) lo

private def shift (l : List ℕ) : ℕ :=
  10 ^ (l.reverse.flatMap (Nat.digits 10)).length

private theorem radix_eq (n : ℕ) (lo : 1 ≤ n) (hi : n < 10000) :
    10 ^ (Nat.digits 10 n).length = radix n := by
  unfold radix
  have len (k : ℕ) (a : 10^k ≤ n) (b : n < 10^(k+1)) :
      (Nat.digits 10 n).length = k + 1 := by
    have h := (Nat.lt_digits_length_iff (b := 10) (k := k) (by decide) n).mpr a
    have e := (Nat.digits_length_le_iff (b := 10) (k := k+1) (by decide) n).mpr b
    omega
  split
  · rw [len 0 (by omega) (by omega)]; rfl
  split
  · rw [len 1 (by omega) (by omega)]; rfl
  split
  · rw [len 2 (by omega) (by omega)]; rfl
  · rw [len 3 (by omega) (by omega)]; rfl

private theorem shift_append (l t : List ℕ) : shift (l ++ t) = shift t * shift l := by
  simp only [shift, List.reverse_append, List.flatMap_append, List.length_append, pow_add]

private theorem prefix_eq (m : ℕ) (hm : m < 10000) :
    concat (List.range' 1 m) = value m ∧ shift (List.range' 1 m) = scale m := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have w := radix_eq (m+1) (by omega) hm
    have s : shift [m+1] = radix (m+1) := by simpa [shift] using w
    rw [range'_snoc, concat_snoc, w, shift_append, s, value, scale, a, b]
    exact ⟨rfl, rfl⟩

private theorem cut_identity (m r : ℕ) (hr : r < m) :
    concat ((List.range' 1 m).rotate r) + shift (List.range' 1 m) * concat (List.range' 1 r) =
    shift (List.range' 1 r) * concat (List.range' 1 m) + concat (List.range' 1 r) := by
  let l := List.range' 1 m
  have decomp : l = List.range' 1 r ++ l.drop r := by
    have t := (List.take_append_drop r (List.range' 1 m)).symm
    rw [List.take_range'_of_length_ge (by omega)] at t
    exact t
  have join (s t : List ℕ) : concat (s ++ t) = concat t + shift t * concat s :=
    concat_append _ _
  have A := (congrArg concat decomp).trans (join _ _)
  have W := (congrArg shift decomp).trans (shift_append _ _)
  rw [List.rotate_eq_drop_append_take (by simp; omega),
    List.take_range'_of_length_ge (by omega), join]
  dsimp only [l] at A W
  rw [A, W]
  ring

private theorem cut_eq (m r : ℕ) (hr : r < m) (hm : m < 10000) :
    concat ((List.range' 1 m).rotate r) = cut m r := by
  obtain ⟨am,wm⟩ := prefix_eq m hm
  obtain ⟨ar,wr⟩ := prefix_eq r (by omega)
  have h := cut_identity m r hr
  rw [am, wm, ar, wr] at h
  rw [cut, ← h, Nat.add_sub_cancel]

private theorem blocked {b p t : ℕ} (hq : Nat.Prime (p * t + 1)) :
    witness (b ^ p) p t ≠ true := by
  let q := p * t + 1
  have hp : q.Prime := hq
  by_cases hd : q ∣ b
  · by_cases h : p = 0
    · have hn := hp.ne_one; simp [q, h] at hn
    have zero : b ^ p % q = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow hd h)
    simp [witness, show b ^ p % (p * t + 1) = 0 from zero]
  · have h := Nat.ModEq.pow_card_sub_one_eq_one hp
      (hp.coprime_iff_not_dvd.mpr hd).symm
    have ht : q - 1 = p * t := by simp [q]
    rw [ht, pow_mul] at h
    have one : (b ^ p % q) ^ t % q = 1 := by
      rw [← Nat.pow_mod]
      exact Eq.trans h (Nat.mod_eq_of_lt hp.one_lt)
    simp [witness, show (b ^ p % (p * t + 1)) ^ t % (p * t + 1) = 1 from one]

private theorem excluded {p b v : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hv : reject v = true) (he : v = b ^ p) : False := by
  let d := v.gcd wheel
  have sf : Squarefree d :=
    Squarefree.squarefree_of_dvd (Nat.gcd_dvd_right v wheel)
      (wheel_spec.symm ▸ squarefree_primorial 1000 : Squarefree wheel)
  have hd : d ∣ b := (sf.dvd_pow_iff_dvd hp.ne_zero).mp
    (by rw [← he]; exact Nat.gcd_dvd_left v wheel)
  have high (k : ℕ) (hk : k ≤ p) : v % d ^ k = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    rw [he]
    exact (pow_dvd_pow_of_dvd hd k).trans (pow_dvd_pow b hk)
  change (v % d ^ 7 != 0 || ((if d == 1 then decide (1 < v ∧ v < 1000 ^ 600)
      else v % d ^ 31 != 0) && _)) = true at hv
  rw [high 7 h7] at hv
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hv
  obtain ⟨size, testsOk⟩ := hv
  have bound : p < 600 := by
    by_cases h : d = 1
    · rw [if_pos (beq_iff_eq.mpr h)] at size
      obtain ⟨lower, upper⟩ := of_decide_eq_true size
      rw [he] at lower upper
      have hb : b ≠ 1 := by intro e; simp [e] at lower
      have big : 1000 < b := by
        by_contra! small
        have prime := Nat.minFac_prime hb
        apply prime.not_dvd_one
        rw [← h]
        apply Nat.dvd_gcd
        · rw [he]; exact dvd_pow (Nat.minFac_dvd b) hp.ne_zero
        · rw [wheel_spec]
          have hb0 : 0 < b := Nat.pos_of_ne_zero (by
            intro hzero
            simp [hzero, zero_pow hp.ne_zero] at lower)
          exact prime.dvd_primorial_iff.mpr ((Nat.le_of_dvd hb0 (Nat.minFac_dvd b)).trans small)
      by_contra! large
      have mono : b ^ 600 ≤ b ^ p :=
        Nat.pow_le_pow_right (lt_trans (Nat.zero_lt_succ 999) big) large
      exact (not_le.mpr upper) (le_trans (Nat.pow_le_pow_left big.le 600) mono)
    · by_contra! large
      rw [if_neg (by simpa using h), high 31 (by omega)] at size
      simp at size
  obtain ⟨test, ht, heq⟩ := List.mem_map.mp (covers ⟨p, bound⟩ hp h7)
  obtain ⟨t, hmem, hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp testsOk test ht)
  have valid := List.all_eq_true.mp (List.all_eq_true.mp primes test ht) t hmem
  rw [Bool.and_eq_true] at valid
  have hq := (simple_iff _ (of_decide_eq_true valid.1)).mp valid.2
  change test.1 = p at heq
  rw [heq] at hq hw
  rw [he] at hw
  exact blocked hq hw

private theorem keep (r : ℕ)
    (a : 10 ≤ r → r % 4 ≠ 2 ∧ (r % 25 = 0 ∨ r % 5 ≠ 0))
    (b : 100 ≤ r → (r % 8 = 0 ∨ r % 2 = 1) ∧ (r % 125 = 0 ∨ r % 5 ≠ 0))
    (c : r ≠ 0 → r < 10 → r ∈ ([1, 2, 3, 6, 7, 9] : List ℕ)) :
    omitCut r = false := by
  by_cases h : r = 0
  · subst r; decide
  by_cases h10 : 10 ≤ r
  · obtain ⟨a₁,a₂⟩ := a h10
    by_cases h100 : 100 ≤ r
    · obtain ⟨b₁,b₂⟩ := b h100
      rcases a₂ with ha | ha <;> rcases b₁ with hb | hb <;> rcases b₂ with hc | hc <;>
        simp [omitCut, h10, h100, a₁, ha, hb, hc, not_lt.mpr h10]
    · rcases a₂ with ha | ha <;> simp [omitCut, h10, a₁, ha, h100, not_lt.mpr h10]
  · simp [omitCut, h10, show ¬ 100 ≤ r by omega, c h (by omega)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block301 : ∀ i : Fin 10, row (301 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block311 : ∀ i : Fin 10, row (311 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block321 : ∀ i : Fin 10, row (321 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block331 : ∀ i : Fin 10, row (331 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block341 : ∀ i : Fin 10, row (341 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block351 : ∀ i : Fin 10, row (351 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block361 : ∀ i : Fin 10, row (361 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block371 : ∀ i : Fin 10, row (371 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block381 : ∀ i : Fin 10, row (381 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block391 : ∀ i : Fin 10, row (391 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block401 : ∀ i : Fin 10, row (401 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block411 : ∀ i : Fin 10, row (411 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block421 : ∀ i : Fin 10, row (421 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block431 : ∀ i : Fin 10, row (431 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block441 : ∀ i : Fin 10, row (441 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block451 : ∀ i : Fin 10, row (451 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block461 : ∀ i : Fin 10, row (461 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block471 : ∀ i : Fin 10, row (471 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block481 : ∀ i : Fin 10, row (481 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block491 : ∀ i : Fin 10, row (491 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block501 : ∀ i : Fin 10, row (501 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block511 : ∀ i : Fin 10, row (511 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block521 : ∀ i : Fin 10, row (521 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block531 : ∀ i : Fin 10, row (531 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block541 : ∀ i : Fin 10, row (541 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block551 : ∀ i : Fin 10, row (551 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block561 : ∀ i : Fin 10, row (561 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block571 : ∀ i : Fin 10, row (571 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block581 : ∀ i : Fin 10, row (581 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block591 : ∀ i : Fin 10, row (591 + i.val) = true := by
  decide +kernel

private theorem checked (m : ℕ) (lo : 300 < m) (hi : m ≤ 600) : row m = true := by
  by_cases h301 : m < 311
  · have z : row (301 + (m - 301)) = true := block301 ⟨m - 301, by omega⟩
    rwa [show 301 + (m - 301) = m by omega] at z
  by_cases h311 : m < 321
  · have z : row (311 + (m - 311)) = true := block311 ⟨m - 311, by omega⟩
    rwa [show 311 + (m - 311) = m by omega] at z
  by_cases h321 : m < 331
  · have z : row (321 + (m - 321)) = true := block321 ⟨m - 321, by omega⟩
    rwa [show 321 + (m - 321) = m by omega] at z
  by_cases h331 : m < 341
  · have z : row (331 + (m - 331)) = true := block331 ⟨m - 331, by omega⟩
    rwa [show 331 + (m - 331) = m by omega] at z
  by_cases h341 : m < 351
  · have z : row (341 + (m - 341)) = true := block341 ⟨m - 341, by omega⟩
    rwa [show 341 + (m - 341) = m by omega] at z
  by_cases h351 : m < 361
  · have z : row (351 + (m - 351)) = true := block351 ⟨m - 351, by omega⟩
    rwa [show 351 + (m - 351) = m by omega] at z
  by_cases h361 : m < 371
  · have z : row (361 + (m - 361)) = true := block361 ⟨m - 361, by omega⟩
    rwa [show 361 + (m - 361) = m by omega] at z
  by_cases h371 : m < 381
  · have z : row (371 + (m - 371)) = true := block371 ⟨m - 371, by omega⟩
    rwa [show 371 + (m - 371) = m by omega] at z
  by_cases h381 : m < 391
  · have z : row (381 + (m - 381)) = true := block381 ⟨m - 381, by omega⟩
    rwa [show 381 + (m - 381) = m by omega] at z
  by_cases h391 : m < 401
  · have z : row (391 + (m - 391)) = true := block391 ⟨m - 391, by omega⟩
    rwa [show 391 + (m - 391) = m by omega] at z
  by_cases h401 : m < 411
  · have z : row (401 + (m - 401)) = true := block401 ⟨m - 401, by omega⟩
    rwa [show 401 + (m - 401) = m by omega] at z
  by_cases h411 : m < 421
  · have z : row (411 + (m - 411)) = true := block411 ⟨m - 411, by omega⟩
    rwa [show 411 + (m - 411) = m by omega] at z
  by_cases h421 : m < 431
  · have z : row (421 + (m - 421)) = true := block421 ⟨m - 421, by omega⟩
    rwa [show 421 + (m - 421) = m by omega] at z
  by_cases h431 : m < 441
  · have z : row (431 + (m - 431)) = true := block431 ⟨m - 431, by omega⟩
    rwa [show 431 + (m - 431) = m by omega] at z
  by_cases h441 : m < 451
  · have z : row (441 + (m - 441)) = true := block441 ⟨m - 441, by omega⟩
    rwa [show 441 + (m - 441) = m by omega] at z
  by_cases h451 : m < 461
  · have z : row (451 + (m - 451)) = true := block451 ⟨m - 451, by omega⟩
    rwa [show 451 + (m - 451) = m by omega] at z
  by_cases h461 : m < 471
  · have z : row (461 + (m - 461)) = true := block461 ⟨m - 461, by omega⟩
    rwa [show 461 + (m - 461) = m by omega] at z
  by_cases h471 : m < 481
  · have z : row (471 + (m - 471)) = true := block471 ⟨m - 471, by omega⟩
    rwa [show 471 + (m - 471) = m by omega] at z
  by_cases h481 : m < 491
  · have z : row (481 + (m - 481)) = true := block481 ⟨m - 481, by omega⟩
    rwa [show 481 + (m - 481) = m by omega] at z
  by_cases h491 : m < 501
  · have z : row (491 + (m - 491)) = true := block491 ⟨m - 491, by omega⟩
    rwa [show 491 + (m - 491) = m by omega] at z
  by_cases h501 : m < 511
  · have z : row (501 + (m - 501)) = true := block501 ⟨m - 501, by omega⟩
    rwa [show 501 + (m - 501) = m by omega] at z
  by_cases h511 : m < 521
  · have z : row (511 + (m - 511)) = true := block511 ⟨m - 511, by omega⟩
    rwa [show 511 + (m - 511) = m by omega] at z
  by_cases h521 : m < 531
  · have z : row (521 + (m - 521)) = true := block521 ⟨m - 521, by omega⟩
    rwa [show 521 + (m - 521) = m by omega] at z
  by_cases h531 : m < 541
  · have z : row (531 + (m - 531)) = true := block531 ⟨m - 531, by omega⟩
    rwa [show 531 + (m - 531) = m by omega] at z
  by_cases h541 : m < 551
  · have z : row (541 + (m - 541)) = true := block541 ⟨m - 541, by omega⟩
    rwa [show 541 + (m - 541) = m by omega] at z
  by_cases h551 : m < 561
  · have z : row (551 + (m - 551)) = true := block551 ⟨m - 551, by omega⟩
    rwa [show 551 + (m - 551) = m by omega] at z
  by_cases h561 : m < 571
  · have z : row (561 + (m - 561)) = true := block561 ⟨m - 561, by omega⟩
    rwa [show 561 + (m - 561) = m by omega] at z
  by_cases h571 : m < 581
  · have z : row (571 + (m - 571)) = true := block571 ⟨m - 571, by omega⟩
    rwa [show 571 + (m - 571) = m by omega] at z
  by_cases h581 : m < 591
  · have z : row (581 + (m - 581)) = true := block581 ⟨m - 581, by omega⟩
    rwa [show 581 + (m - 581) = m by omega] at z
  by_cases h591 : m < 601
  · have z : row (591 + (m - 591)) = true := block591 ⟨m - 591, by omega⟩
    rwa [show 591 + (m - 591) = m by omega] at z
  omega

end PrimeRotation

open PrimeRotation in
theorem OMA.solution : OMA.R_oeis_a352991_R1_H2_R1_H3_R3_H2_R1_H2_R1.H1 := by
  intro m r x b p lo hi _ hr hx hp h7 hm a c e _ _ eq
  have hcut : omitCut r = false := by
    by_cases h : r = 0
    · subst r; decide
    rw [if_neg h] at hx
    subst x
    exact keep r a c (fun _ => e)
  have rows := checked m lo hi
  simp only [row, decide_eq_true hm, Bool.not_true, Bool.false_or] at rows
  have test := List.all_eq_true.mp rows r (List.mem_range.mpr hr)
  rw [hcut, Bool.false_or] at test
  rw [cut_eq m r hr (by omega)] at eq
  exact excluded hp h7 test eq

