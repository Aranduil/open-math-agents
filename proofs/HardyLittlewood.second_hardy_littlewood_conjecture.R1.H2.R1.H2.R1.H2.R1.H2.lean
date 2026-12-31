import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1_H2

open Finset

private def nthD : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthD xs n

private def pTab : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
   547]

private def pAt (i : ℕ) : ℕ := nthD pTab i

private def tile (p : ℕ) : ℕ → ℕ
  | 0 => (2 ^ p - 1) ^^^ 1
  | k + 1 => tile p k ||| (tile p k <<< (p * 2 ^ k))

private def big : ℕ :=
  tile 7 16 &&& tile 11 15 &&& tile 13 15 &&& tile 17 15 &&& tile 19 15

private def inc (c : ℕ) : List ℕ → List ℕ
  | [] => bif Nat.beq c 0 then [] else [c]
  | a :: as => (a ^^^ c) :: inc (a &&& c) as

private def gtMask : List ℕ → ℕ → ℕ → ℕ
  | [], n, c => bif Nat.beq n 0 then c else 0
  | a :: as, n, c => gtMask as (n / 2) (bif Nat.beq (n % 2) 0 then a ||| c else a &&& c)

private def treeAll (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, base, m => bif Nat.beq m 0 then true else f base
  | d + 1, base, m =>
    bif Nat.beq m 0 then true else
    let half := 1 <<< d
    let hi := m >>> half
    bif Nat.beq hi 0 then
      treeAll f d base m
    else
      let lo := m ^^^ (hi <<< half)
      treeAll f d base lo && treeAll f d (base + half) hi

private def cop30Odd (x : ℕ) : Bool :=
  !(Nat.beq (x % 3) 0) && !(Nat.beq (x % 5) 0)

private def popEv8 (b : ℕ) : ℕ :=
  (b &&& 1) + ((b >>> 2) &&& 1) + ((b >>> 4) &&& 1) + ((b >>> 6) &&& 1)

private def popEvBytes : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, m => popEv8 (m &&& 255) + popEvBytes s (m >>> 8)

private def allRem23 (k nbytes t23 m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, rem =>
    Nat.blt (popEvBytes nbytes (m &&& (t23 >>> rem))) (k + 1) &&
      allRem23 k nbytes t23 m c (rem + 1)

private def mkTargets : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | c + 1, k =>
    let rest := mkTargets c (k + 1)
    bif Nat.ble (pAt (k - 1) + 4) (pAt k) then
      (pAt k - 3, k) :: rest
    else rest

private def targets14 : List (ℕ × ℕ) := mkTargets 14 87

private def forceNat {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x + 1 with
  | 0 => f 0
  | n + 1 => f n

private theorem forceNat_eq {α : Type} (x : ℕ) (f : ℕ → α) : forceNat x f = f x := rfl

private def m30For (t : ℕ) : ℕ :=
  (tile 2 10 >>> (t % 2)) &&& (tile 3 9 >>> (t % 3)) &&& (tile 5 8 >>> (t % 5))

private def scanEven (bg vr t m30 t23 : ℕ) :
    ℕ → ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | _, _, _, [] => true
  | 0, _, _, _ :: _ => false
  | steps + 1, d, words, tgts =>
    let words' := bif cop30Odd (t + d) then inc (bg >>> d) words else words
    match tgts with
    | [] => true
    | (dt, k) :: rest =>
      bif Nat.beq d dt then
        let bad := gtMask words' k 0 &&& vr
        let ok :=
          bif Nat.beq bad 0 then true
          else
            let nbytes := dt / 8 + 1
            forceNat ((1 <<< (dt + 1)) - 1) fun dmask =>
              treeAll (fun r =>
                let m := m30 &&& ((bg >>> r) &&& dmask)
                allRem23 k nbytes t23 m 22 1) 19 0 bad
        ok && scanEven bg vr t m30 t23 steps (d + 2) words' rest
      else
        scanEven bg vr t m30 t23 steps (d + 2) words' tgts

private def checkOne (t : ℕ) : Bool :=
  forceNat big fun bg =>
  forceNat (bg &&& ((1 <<< 323323) - 1)) fun vr =>
  forceNat (m30For t) fun m30 =>
  forceNat (tile 23 6) fun t23 =>
    scanEven bg vr t m30 t23 273 2 [vr] targets14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem part1 : checkOne 1 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem part7 : checkOne 7 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem part11 : checkOne 11 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem part13 : checkOne 13 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem part17 : checkOne 17 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem part19 : checkOne 19 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem part23 : checkOne 23 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem part29 : checkOne 29 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem pTab_ok :
    ∀ i : Fin 101, (pAt i.val).Prime ∧ Nat.count Nat.Prime (pAt i.val) = i.val := by
  decide +kernel

private theorem nth_eq_pAt (i : ℕ) (hi : i < 101) : Nat.nth Nat.Prime i = pAt i := by
  obtain ⟨hp, hc⟩ := pTab_ok ⟨i, hi⟩
  dsimp only at hp hc
  calc Nat.nth Nat.Prime i = Nat.nth Nat.Prime (Nat.count Nat.Prime (pAt i)) := by rw [hc]
    _ = pAt i := Nat.nth_count hp

private def val (r : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => (a.testBit r).toNat + 2 * val r as

private theorem nat_beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl a

private theorem nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h1 : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h1) h

private theorem shift_sub_one_bit (n i : ℕ) (h : i < n) :
    ((1 <<< n) - 1).testBit i = true := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

private theorem val_inc (r c : ℕ) (as : List ℕ) :
    val r (inc c as) = val r as + (c.testBit r).toNat := by
  induction as generalizing c with
  | nil =>
    unfold inc
    by_cases h : c = 0
    · simp [h, val]
    · simp [nat_beq_false h, val]
  | cons a as ih =>
    simp only [inc, val, ih, Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit r <;> cases c.testBit r <;> simp <;> omega

private theorem gt_spec (r : ℕ) (as : List ℕ) (n c : ℕ) :
    (gtMask as n c).testBit r = false ↔ val r as + (c.testBit r).toNat ≤ n := by
  induction as generalizing n c with
  | nil =>
    unfold gtMask
    by_cases h : n = 0
    · subst h
      simp only [nat_beq_true rfl, cond_true, val, zero_add]
      cases c.testBit r <;> simp
    · simp only [nat_beq_false h, cond_false, Nat.zero_testBit, val, zero_add, true_iff]
      cases c.testBit r
      · simp
      · simp; omega
  | cons a as ih =>
    rw [gtMask]
    by_cases h : n % 2 = 0
    · simp only [nat_beq_true h, cond_true, ih, val, Nat.testBit_or]
      cases a.testBit r <;> cases c.testBit r <;> simp <;> omega
    · simp only [nat_beq_false h, cond_false, ih, val, Nat.testBit_and]
      cases a.testBit r <;> cases c.testBit r <;> simp <;> omega

private theorem tile_ok (p k j : ℕ) (hj : j < p * 2 ^ k) (hd : ¬ p ∣ j) :
    (tile p k).testBit j = true := by
  induction k generalizing j with
  | zero =>
    have hn : j ≠ 0 := by intro h; exact hd (by simp [h])
    simp only [pow_zero, mul_one] at hj
    have hz : (1 : ℕ).testBit j = false := by
      simpa using (Nat.testBit_two_pow_of_ne (n := 0) (m := j) (Ne.symm hn))
    simp [tile, hz, hj]
  | succ k ih =>
    rw [pow_succ, ← mul_assoc] at hj
    rw [tile, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true]
    by_cases h : j < p * 2 ^ k
    · exact .inl (ih j h hd)
    · right
      rw [Bool.and_eq_true]
      refine ⟨decide_eq_true (by omega), ih _ (by omega) ?_⟩
      intro he
      have hsum := dvd_add he (dvd_mul_right p (2 ^ k))
      rw [Nat.sub_add_cancel (by omega)] at hsum
      exact hd hsum

private theorem treeAll_ok (f : ℕ → Bool) (d base m r : ℕ)
    (hr : r < 2 ^ d) (hbit : m.testBit r = true)
    (ht : treeAll f d base m = true) :
    f (base + r) = true := by
  induction d generalizing base m r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    have hm0 : Nat.beq m 0 = false := nat_beq_false (by intro h0; simp [h0] at hbit)
    simpa [treeAll, hm0] using ht
  | succ d ih =>
    have hm0 : Nat.beq m 0 = false := nat_beq_false (by intro h0; simp [h0] at hbit)
    have hsh : (1 <<< d) = 2 ^ d := by simp [Nat.shiftLeft_eq]
    rw [treeAll, hm0, cond_false] at ht
    dsimp only at ht
    rw [hsh] at ht
    by_cases hhi0 : m >>> 2 ^ d = 0
    · rw [nat_beq_true hhi0, cond_true] at ht
      have hlt : r < 2 ^ d := by
        by_contra! hge
        have hb : (m >>> 2 ^ d).testBit (r - 2 ^ d) = true := by
          rw [Nat.testBit_shiftRight, show 2 ^ d + (r - 2 ^ d) = r by omega]
          exact hbit
        simp [hhi0] at hb
      exact ih base m r hlt hbit ht
    · rw [nat_beq_false hhi0, cond_false, Bool.and_eq_true] at ht
      by_cases hlt : r < 2 ^ d
      · have hlo : (m ^^^ ((m >>> 2 ^ d) <<< 2 ^ d)).testBit r = true := by
          rw [Nat.testBit_xor, Nat.testBit_shiftLeft, hbit]
          have hdec : decide (2 ^ d ≤ r) = false := decide_eq_false (by omega)
          simp [hdec]
        exact ih base _ r hlt hlo ht.1
      · have hhi : (m >>> 2 ^ d).testBit (r - 2 ^ d) = true := by
          rw [Nat.testBit_shiftRight, show 2 ^ d + (r - 2 ^ d) = r by omega]
          exact hbit
        have hr2 : r - 2 ^ d < 2 ^ d := by
          rw [pow_succ] at hr
          omega
        have hres := ih (base + 2 ^ d) (m >>> 2 ^ d) (r - 2 ^ d) hr2 hhi ht.2
        rwa [show base + 2 ^ d + (r - 2 ^ d) = base + r by omega] at hres

private theorem and_one_eq_toNat (x : ℕ) : x &&& 1 = (x.testBit 0).toNat := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  by_cases h : x % 2 = 1
  · simp [h]
  · have h0 : x % 2 = 0 := by omega
    simp [h0]

private theorem mask255_bit (x j : ℕ) (hj : j < 8) :
    ((x &&& 255) >>> j) &&& 1 = (x.testBit j).toNat := by
  rw [and_one_eq_toNat, Nat.testBit_shiftRight, add_zero, Nat.testBit_and]
  have h255 : (255 : ℕ) = 2 ^ 8 - 1 := by decide
  rw [h255, Nat.testBit_two_pow_sub_one, decide_eq_true hj, Bool.and_true]

private theorem mask255_bit0 (x : ℕ) :
    (x &&& 255) &&& 1 = (x.testBit 0).toNat := by
  simpa using mask255_bit x 0 (by decide)

private theorem popEvBytes_eq (s off m : ℕ) :
    popEvBytes s (m >>> (8 * off)) =
      ∑ u ∈ range (4 * s), (m.testBit (2 * (4 * off + u))).toNat := by
  induction s generalizing off with
  | zero => simp [popEvBytes]
  | succ s ih =>
    rw [popEvBytes]
    have hsh : (m >>> (8 * off)) >>> 8 = m >>> (8 * (off + 1)) := by
      rw [← Nat.shiftRight_add, Nat.mul_add, mul_one]
    rw [hsh, ih (off + 1)]
    rw [show 4 * (s + 1) = 4 + 4 * s by omega, Finset.sum_range_add]
    congr 1
    · simp only [popEv8, mask255_bit0, mask255_bit _ 2 (by decide),
        mask255_bit _ 4 (by decide), mask255_bit _ 6 (by decide),
        Nat.testBit_shiftRight, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, add_zero]
      rw [show 2 * (4 * off) = 8 * off by omega,
          show 2 * (4 * off + 1) = 8 * off + 2 by omega,
          show 2 * (4 * off + 2) = 8 * off + 4 by omega,
          show 2 * (4 * off + 3) = 8 * off + 6 by omega]
    · refine Finset.sum_congr rfl fun u _ => ?_
      congr 2
      omega

private theorem popEvBytes_card (s m : ℕ) :
    popEvBytes s m = ((range (4 * s)).filter (fun u => m.testBit (2 * u) = true)).card := by
  have h := popEvBytes_eq s 0 m
  simp only [Nat.mul_zero, Nat.shiftRight_zero, zero_add] at h
  rw [h, Finset.card_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  cases m.testBit (2 * u) <;> simp

private theorem allRem23_ok (k nbytes t23 m c base rem : ℕ)
    (hlo : base ≤ rem) (hhi : rem < base + c)
    (ha : allRem23 k nbytes t23 m c base = true) :
    popEvBytes nbytes (m &&& (t23 >>> rem)) < k + 1 := by
  induction c generalizing base with
  | zero => omega
  | succ c ih =>
    rw [allRem23, Bool.and_eq_true] at ha
    by_cases heq : rem = base
    · subst heq
      have hle := Nat.le_of_ble_eq_true ha.1
      omega
    · exact ih (base + 1) (by omega) (by omega) ha.2

private theorem prime_mod_ne_zero (y d p : ℕ) (hy : 457 ≤ y) (hp : (y + d).Prime)
    (hp2 : 2 ≤ p) (hplo : p ≤ 23) : (y + d) % p ≠ 0 := by
  intro h0
  have hd : p ∣ y + d := Nat.dvd_iff_mod_eq_zero.mpr h0
  rcases hp.eq_one_or_self_of_dvd p hd with h | h <;> omega

private theorem prime_not_dvd (y d p : ℕ) (hy : 457 ≤ y) (hp : (y + d).Prime)
    (hp2 : 2 ≤ p) (hplo : p ≤ 23) : ¬ p ∣ (y % p + d) := by
  have hne := prime_mod_ne_zero y d p hy hp hp2 hplo
  intro hd
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hd
  exact hne hd

private theorem big_bit (y d : ℕ) (hy : 457 ≤ y) (hd : d ≤ 550) (hp : (y + d).Prime) :
    big.testBit (d + y % 323323) = true := by
  have hr := Nat.mod_lt y (by decide : 0 < 323323)
  simp only [big, Nat.testBit_and, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · apply tile_ok 7 16 _ (by norm_num; omega)
    have h := prime_mod_ne_zero y d 7 hy hp (by decide) (by decide)
    intro h7; have := Nat.dvd_iff_mod_eq_zero.mp h7; omega
  · apply tile_ok 11 15 _ (by norm_num; omega)
    have h := prime_mod_ne_zero y d 11 hy hp (by decide) (by decide)
    intro h11; have := Nat.dvd_iff_mod_eq_zero.mp h11; omega
  · apply tile_ok 13 15 _ (by norm_num; omega)
    have h := prime_mod_ne_zero y d 13 hy hp (by decide) (by decide)
    intro h13; have := Nat.dvd_iff_mod_eq_zero.mp h13; omega
  · apply tile_ok 17 15 _ (by norm_num; omega)
    have h := prime_mod_ne_zero y d 17 hy hp (by decide) (by decide)
    intro h17; have := Nat.dvd_iff_mod_eq_zero.mp h17; omega
  · apply tile_ok 19 15 _ (by norm_num; omega)
    have h := prime_mod_ne_zero y d 19 hy hp (by decide) (by decide)
    intro h19; have := Nat.dvd_iff_mod_eq_zero.mp h19; omega

private theorem cop30_bit (y d : ℕ) (hy : 457 ≤ y) (hp : (y + d).Prime) :
    cop30Odd (y % 30 + d) = true := by
  have h3 := prime_mod_ne_zero y d 3 hy hp (by decide) (by decide)
  have h5 := prime_mod_ne_zero y d 5 hy hp (by decide) (by decide)
  unfold cop30Odd
  rw [nat_beq_false (show (y % 30 + d) % 3 ≠ 0 by omega),
      nat_beq_false (show (y % 30 + d) % 5 ≠ 0 by omega)]
  rfl

private theorem m30_bit (y d : ℕ) (hy : 457 ≤ y) (hd : d ≤ 550) (hp : (y + d).Prime) :
    (m30For (y % 30)).testBit d = true := by
  simp only [m30For, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
  have h2 : (y % 30) % 2 = y % 2 := by omega
  have h3 : (y % 30) % 3 = y % 3 := by omega
  have h5 : (y % 30) % 5 = y % 5 := by omega
  rw [h2, h3, h5]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact tile_ok 2 10 _ (by norm_num; omega) (prime_not_dvd y d 2 hy hp (by decide) (by decide))
  · exact tile_ok 3 9 _ (by norm_num; omega) (prime_not_dvd y d 3 hy hp (by decide) (by decide))
  · exact tile_ok 5 8 _ (by norm_num; omega) (prime_not_dvd y d 5 hy hp (by decide) (by decide))

private theorem scanEven_sound (y : ℕ) (hy : 457 ≤ y) (hyp : y.Prime)
    (steps u : ℕ) (words : List ℕ) (tgts : List (ℕ × ℕ))
    (hmax : 2 * (u + steps) ≤ 548)
    (hinv : ((range (u + 1)).filter (fun v => (y + 2 * v).Prime)).card ≤
      val (y % 323323) words)
    (hs : scanEven big (big &&& ((1 <<< 323323) - 1)) (y % 30) (m30For (y % 30))
      (tile 23 6) steps (2 * (u + 1)) words tgts = true)
    (dt k : ℕ) (hmem : (dt, k) ∈ tgts) :
    ((range (dt / 2 + 1)).filter (fun v => (y + 2 * v).Prime)).card ≤ k := by
  induction steps generalizing u words tgts with
  | zero =>
    cases tgts with
    | nil => cases hmem
    | cons _ _ => simp [scanEven] at hs
  | succ steps ih =>
    let d := 2 * (u + 1)
    let words' := bif cop30Odd (y % 30 + d) then inc (big >>> d) words else words
    have hinv' : ((range (u + 2)).filter (fun v => (y + 2 * v).Prime)).card ≤
        val (y % 323323) words' := by
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hp : (y + 2 * (u + 1)).Prime
      · rw [if_pos hp, Finset.card_insert_of_notMem (by simp)]
        have hc := cop30_bit y d hy hp
        have hb := big_bit y d hy (by omega) hp
        have hsh : (big >>> d).testBit (y % 323323) = true := by
          rw [Nat.testBit_shiftRight]
          exact hb
        have hw : words' = inc (big >>> d) words := by simp [words', hc]
        rw [hw, val_inc, hsh]
        simp
        omega
      · rw [if_neg hp]
        unfold words'
        cases cop30Odd (y % 30 + d)
        · simpa using hinv
        · simp only [cond_true, val_inc]
          omega
    cases tgts with
    | nil => cases hmem
    | cons hd rest =>
      rcases hd with ⟨dt0, k0⟩
      rw [scanEven] at hs
      change (let w := words'; _) = true at hs
      dsimp only at hs
      by_cases heq : d = dt0
      · rw [nat_beq_true heq, cond_true, Bool.and_eq_true] at hs
        rcases List.mem_cons.mp hmem with hhead | htail
        · cases hhead
          have hdiv : dt / 2 + 1 = u + 2 := by omega
          rw [hdiv]
          by_contra! hgt
          have hval : k + 1 ≤ val (y % 323323) words' := by omega
          have hr_lt : y % 323323 < 323323 := Nat.mod_lt y (by decide)
          have hvr_bit : (big &&& ((1 <<< 323323) - 1)).testBit (y % 323323) = true := by
            rw [Nat.testBit_and, Bool.and_eq_true]
            have hb0 := big_bit y 0 hy (by omega) (by simpa using hyp)
            rw [zero_add] at hb0
            exact ⟨hb0, shift_sub_one_bit 323323 (y % 323323) hr_lt⟩
          have hgt_bit : (gtMask words' k 0).testBit (y % 323323) = true := by
            by_contra hfalse
            rw [Bool.not_eq_true] at hfalse
            have hle := (gt_spec (y % 323323) words' k 0).mp hfalse
            simp at hle
            omega
          let bad := gtMask words' k 0 &&& (big &&& ((1 <<< 323323) - 1))
          have hbad_bit : bad.testBit (y % 323323) = true := by
            change (gtMask words' k 0 &&& (big &&& ((1 <<< 323323) - 1))).testBit (y % 323323) = true
            rw [Nat.testBit_and, hgt_bit, hvr_bit]
            rfl
          have hbad_ne : Nat.beq bad 0 = false :=
            nat_beq_false (by intro h0; simp [h0] at hbad_bit)
          have hok := hs.1
          rw [hbad_ne, cond_false, forceNat_eq] at hok
          have hr19 : y % 323323 < 2 ^ 19 := by norm_num; omega
          have htree := treeAll_ok _ 19 0 bad (y % 323323) hr19 hbad_bit hok
          rw [zero_add] at htree
          have hrem0 : y % 23 ≠ 0 := by
            have := prime_mod_ne_zero y 0 23 hy (by simpa using hyp) (by decide) (by decide)
            omega
          have hrem_lt : y % 23 < 23 := Nat.mod_lt y (by decide)
          have hall := allRem23_ok k (dt / 8 + 1) (tile 23 6) _ 22 1 (y % 23)
            (by omega) (by omega) htree
          rw [popEvBytes_card] at hall
          let mComb := (m30For (y % 30) &&& ((big >>> (y % 323323)) &&& ((1 <<< (dt + 1)) - 1))) &&&
            (tile 23 6 >>> (y % 23))
          have hsub : (range (u + 2)).filter (fun v => (y + 2 * v).Prime) ⊆
              (range (4 * (dt / 8 + 1))).filter (fun v => mComb.testBit (2 * v) = true) := by
            intro v hv
            rw [Finset.mem_filter, Finset.mem_range] at hv ⊢
            obtain ⟨hv_lt, hvp⟩ := hv
            refine ⟨by omega, ?_⟩
            simp only [mComb, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
            refine ⟨⟨m30_bit y (2 * v) hy (by omega) hvp, ?_, ?_⟩, ?_⟩
            · rw [Nat.add_comm (y % 323323)]
              exact big_bit y (2 * v) hy (by omega) hvp
            · exact shift_sub_one_bit (dt + 1) (2 * v) (by omega)
            · exact tile_ok 23 6 _ (by norm_num; omega)
                (prime_not_dvd y (2 * v) 23 hy hvp (by decide) (by decide))
          have hcard_le := Finset.card_le_card hsub
          dsimp only [mComb] at hcard_le
          omega
        · rw [show 2 * (u + 1) + 2 = 2 * (u + 1 + 1) by omega] at hs
          exact ih (u + 1) words' rest (by omega) hinv' hs.2 htail
      · rw [nat_beq_false heq, cond_false] at hs
        rw [show 2 * (u + 1) + 2 = 2 * (u + 1 + 1) by omega] at hs
        exact ih (u + 1) words' ((dt0, k0) :: rest) (by omega) hinv' hs hmem

private theorem checkOne_all (y : ℕ) (hy : 457 ≤ y) (hyp : y.Prime) :
    checkOne (y % 30) = true := by
  have h2 := prime_mod_ne_zero y 0 2 hy (by simpa using hyp) (by decide) (by decide)
  have h3 := prime_mod_ne_zero y 0 3 hy (by simpa using hyp) (by decide) (by decide)
  have h5 := prime_mod_ne_zero y 0 5 hy (by simpa using hyp) (by decide) (by decide)
  rw [add_zero, ← Nat.mod_mod_of_dvd y (by decide : 2 ∣ 30)] at h2
  rw [add_zero, ← Nat.mod_mod_of_dvd y (by decide : 3 ∣ 30)] at h3
  rw [add_zero, ← Nat.mod_mod_of_dvd y (by decide : 5 ∣ 30)] at h5
  have hlt : y % 30 < 30 := Nat.mod_lt y (by decide)
  have hcases : y % 30 = 1 ∨ y % 30 = 7 ∨ y % 30 = 11 ∨ y % 30 = 13 ∨
      y % 30 = 17 ∨ y % 30 = 19 ∨ y % 30 = 23 ∨ y % 30 = 29 := by
    revert h2 h3 h5
    generalize y % 30 = t at hlt ⊢
    interval_cases t <;> decide
  rcases hcases with h | h | h | h | h | h | h | h <;> rw [h]
  · exact part1
  · exact part7
  · exact part11
  · exact part13
  · exact part17
  · exact part19
  · exact part23
  · exact part29

private theorem nth_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem nth_odd {r : ℕ} (hr : 1 ≤ r) : Nat.nth Nat.Prime r % 2 = 1 := by
  have h0 : Nat.nth Nat.Prime 0 = 2 := by
    have hp : Nat.Prime 2 := by decide
    have hc : Nat.count Nat.Prime 2 = 0 := by decide
    rw [← hc, Nat.nth_count hp]
  have hgt : 2 < Nat.nth Nat.Prime r := by
    rw [← h0]
    exact nth_strictMono (by omega)
  rcases (Nat.prime_nth_prime r).eq_two_or_odd with h2 | hodd <;> omega

theorem proved_H2 :
    OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro k n hk hk101 hkn h457 hk4
  by_contra! hbad
  let y := Nat.nth Nat.Prime n
  have hyp : y.Prime := Nat.prime_nth_prime n
  have hon : y % 2 = 1 := nth_odd (by omega)
  have hok : Nat.nth Nat.Prime k % 2 = 1 := nth_odd (by omega)
  have honk : Nat.nth Nat.Prime (n + k) % 2 = 1 := nth_odd (by omega)
  have hpk_eq : Nat.nth Nat.Prime k = pAt k := nth_eq_pAt k hk101
  have hpk1_eq : Nat.nth Nat.Prime (k - 1) = pAt (k - 1) := nth_eq_pAt (k - 1) (by omega)
  rw [hpk_eq, hpk1_eq] at hk4
  rw [hpk_eq] at hbad
  have hdiam : Nat.nth Nat.Prime (n + k) + 3 ≤ y + pAt k := by omega
  have hmem : (pAt k - 3, k) ∈ targets14 := by
    revert hk4
    interval_cases k <;> decide
  have hchk := checkOne_all y h457 hyp
  simp only [checkOne, forceNat_eq] at hchk
  have hinit : ((range 1).filter (fun v => (y + 2 * v).Prime)).card ≤
      val (y % 323323) [big &&& ((1 <<< 323323) - 1)] := by
    have hr_lt : y % 323323 < 323323 := Nat.mod_lt y (by decide)
    have hb0 := big_bit y 0 h457 (by omega) (by simpa using hyp)
    rw [zero_add] at hb0
    have hm1 : ((1 <<< 323323) - 1).testBit (y % 323323) = true :=
      shift_sub_one_bit 323323 (y % 323323) hr_lt
    have hbit : (big &&& ((1 <<< 323323) - 1)).testBit (y % 323323) = true := by
      rw [Nat.testBit_and, hb0, hm1]
      rfl
    have hle1 : ((range 1).filter (fun v => (y + 2 * v).Prime)).card ≤ (range 1).card :=
      Finset.card_filter_le _ _
    rw [Finset.card_range] at hle1
    rw [val, val, hbit]
    simpa using hle1
  have hub := scanEven_sound y h457 hyp 273 0 [big &&& ((1 <<< 323323) - 1)] targets14
    (by omega) hinit hchk (pAt k - 3) k hmem
  -- Map j in range (k + 1) injectively into (range ((pAt k - 3) / 2 + 1)).filter ...
  let f : ℕ → ℕ := fun j => (Nat.nth Nat.Prime (n + j) - y) / 2
  have hmaps : Set.MapsTo f (range (k + 1) : Set ℕ)
      (((range ((pAt k - 3) / 2 + 1)).filter (fun v => (y + 2 * v).Prime) : Finset ℕ) : Set ℕ) := by
    intro j hj
    rw [Finset.mem_coe, Finset.mem_range] at hj
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    have hle_nj : y ≤ Nat.nth Nat.Prime (n + j) := nth_strictMono.monotone (by omega)
    have hhi_nj : Nat.nth Nat.Prime (n + j) ≤ Nat.nth Nat.Prime (n + k) :=
      nth_strictMono.monotone (by omega)
    have ho_nj : Nat.nth Nat.Prime (n + j) % 2 = 1 := nth_odd (by omega)
    have heq_nj : y + 2 * f j = Nat.nth Nat.Prime (n + j) := by
      dsimp only [f]
      omega
    refine ⟨by dsimp only [f]; omega, ?_⟩
    rw [heq_nj]
    exact Nat.prime_nth_prime (n + j)
  have hinj : Set.InjOn f (range (k + 1) : Set ℕ) := by
    intro j1 hj1 j2 hj2 hfeq
    have hle1 : y ≤ Nat.nth Nat.Prime (n + j1) := nth_strictMono.monotone (by omega)
    have hle2 : y ≤ Nat.nth Nat.Prime (n + j2) := nth_strictMono.monotone (by omega)
    have ho1 : Nat.nth Nat.Prime (n + j1) % 2 = 1 := nth_odd (by omega)
    have ho2 : Nat.nth Nat.Prime (n + j2) % 2 = 1 := nth_odd (by omega)
    have hp_eq : Nat.nth Nat.Prime (n + j1) = Nat.nth Nat.Prime (n + j2) := by
      dsimp only [f] at hfeq
      omega
    have hidx := nth_strictMono.injective hp_eq
    omega
  have hlb := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_range] at hlb
  omega

end OMA.P_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.P_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1_H2.proved_H2
