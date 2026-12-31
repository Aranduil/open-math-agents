import OMAReductions.R_oeis_a121571_R1_H3_R1_H1_R2

-- Proof of oeis-a121571.R1.H3.R1.H1.R2.H4 using wide-shift subset-sum bitsets
-- and broadword popcount adapted from PR #231961.
-- Credit: @Oceanswave, @vmancier
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/231961

namespace OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H4

open Finset

private def widePow (n : ℕ) : ℕ := 1 <<< n

private theorem widePow_eq (n : ℕ) : widePow n = 2 ^ n := by
  simp [widePow, Nat.shiftLeft_eq]

private def segment (w x j : ℕ) : ℕ := (x >>> (j * w)) &&& (2 ^ w - 1)

private theorem segment_bit {w x j i : ℕ} :
    (segment w x j).testBit i = (decide (i < w) && x.testBit (j * w + i)) := by
  simp only [segment, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  rw [Bool.and_comm]

private def whole : List ℕ → ℕ → ℕ
  | [], k => if k = 0 then 1 else 0
  | _ :: ds, 0 => whole ds 0
  | d :: ds, k + 1 => whole ds (k + 1) ||| (whole ds k <<< d)

private def pack (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | z :: zs => base * pack base zs + z

private theorem land_fields (w a b c d : ℕ) (bfit : b < 2 ^ w) (dfit : d < 2 ^ w) :
    (2 ^ w * a + b) &&& (2 ^ w * c + d) = 2 ^ w * (a &&& c) + (b &&& d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have bd : b &&& d < 2 ^ w := (show b &&& d ≤ b from Nat.and_le_left).trans_lt bfit
  simp only [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ bfit,
    Nat.testBit_two_pow_mul_add _ dfit, Nat.testBit_two_pow_mul_add _ bd]
  split <;> simp

private def stripe (w n : ℕ) : ℕ :=
  pack (2 ^ (2 * w)) (List.replicate n (2 ^ w - 1))

private def combine (w n x : ℕ) : ℕ :=
  (x &&& stripe w n) + ((x &&& (2 ^ w * stripe w n)) / 2 ^ w)

private theorem combine_pairs (w : ℕ) (ps : List (ℕ × ℕ))
    (fit : ∀ p ∈ ps, p.1 < 2 ^ w ∧ p.2 < 2 ^ w) :
    combine w ps.length
      (pack (2 ^ (2 * w)) (ps.map (fun (a, b) => 2 ^ w * b + a))) =
    pack (2 ^ (2 * w)) (ps.map fun (a, b) => a + b) := by
  induction ps with
  | nil => simp [combine, stripe, pack]
  | cons head ps ih =>
    obtain ⟨a, b⟩ := head
    obtain ⟨ha, hb⟩ := fit (a, b) (by simp)
    have tail : ∀ p ∈ ps, p.1 < 2 ^ w ∧ p.2 < 2 ^ w := fun p hp => fit p (by simp [hp])
    let A := 2 ^ w
    let B := 2 ^ (2 * w)
    let old := pack B (ps.map fun (a, b) => A * b + a)
    let low := stripe w ps.length
    have sq : B = A * A := by dsimp [A, B]; rw [two_mul, pow_add]
    have pos : 0 < A := Nat.two_pow_pos w
    have bounded : A * b + a < B := by
      rw [sq]
      calc A * b + a < A * b + A := Nat.add_lt_add_left ha _
           _ = A * (b + 1) := by ring
           _ ≤ A * A := Nat.mul_le_mul_left _ hb
    have lowFit : A - 1 < B := by
      rw [sq]; exact (Nat.sub_lt pos (by decide)).trans_le (Nat.le_mul_self _)
    have highFit : A * (A - 1) < B := by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt pos (by decide)) pos
    have lsb : (A * b + a) &&& (A - 1) = a := by
      dsimp [A]; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ha]
    have msb : (A * b + a) &&& (A * (A - 1)) = A * b := by
      have cat := land_fields w b a (A - 1) 0 ha pos
      simp only [Nat.add_zero, Nat.and_zero] at cat
      dsimp [A] at cat ⊢
      rw [cat, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]
    have out := ih tail
    change combine w ps.length old = _ at out
    change _ = B * (pack B (ps.map fun (a, b) => a + b)) + (a + b)
    rw [← out]
    change ((B * old + (A * b + a)) &&& (B * low + (A - 1))) +
      (((B * old + (A * b + a)) &&& (A * (B * low + (A - 1)))) / A) =
      B * ((old &&& low) + (old &&& (A * low)) / A) + (a + b)
    rw [show A * (B * low + (A - 1)) = B * (A * low) + A * (A - 1) by ring,
      land_fields (2 * w) old _ low _ bounded lowFit,
      land_fields (2 * w) old _ (A * low) _ bounded highFit, lsb, msb]
    have divides : A ∣ old &&& (A * low) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      change (old &&& (2 ^ w * low)) % 2 ^ w = 0
      rw [Nat.and_mod_two_pow, Nat.mul_mod_right, Nat.and_zero]
    obtain ⟨v, hv⟩ := divides
    rw [hv, show B * (A * v) + A * b = A * (B * v + b) by ring]
    simp only [Nat.mul_div_cancel_left _ pos]
    ring

private theorem stripe_closed (w n : ℕ) : stripe w n = (2 ^ (2 * w * n) - 1) / (2 ^ w + 1) := by
  let A := 2 ^ w
  let B := 2 ^ (2 * w)
  have Apos : 0 < A := Nat.two_pow_pos w
  have sq : B = A * A := by dsimp [B, A]; rw [two_mul, pow_add]
  have eq : stripe w n * (A + 1) + 1 = B ^ n := by
    induction n with
    | zero => simp [stripe, pack]
    | succ n ih =>
      change (B * stripe w n + (A - 1)) * (A + 1) + 1 = B ^ (n + 1)
      have small : A - 1 + 1 = A := Nat.sub_add_cancel Apos
      rw [pow_succ, ← ih, sq]
      nlinarith only [small, congrArg (fun v : ℕ => v * A) small]
  rw [pow_mul]
  change stripe w n = (B ^ n - 1) / (A + 1)
  rw [← eq, Nat.add_one_sub_one, Nat.mul_div_cancel _ (by omega)]

private def pairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [a] => [(a, 0)]
  | a :: b :: l => (a, b) :: pairs l

private theorem regroup (w : ℕ) (l : List ℕ) :
    pack (2 ^ (2 * w)) ((pairs l).map fun (a, b) => 2 ^ w * b + a) = pack (2 ^ w) l := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs, pack]
  | case3 a b l ih =>
    simp only [pairs, List.map_cons, pack, ih]
    have sq : 2 ^ (2 * w) = (2 ^ w) * (2 ^ w) := by rw [two_mul, pow_add]
    rw [sq]; ring

private theorem grouped_sum (l : List ℕ) :
    ((pairs l).map fun (a, b) => a + b).sum = l.sum := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs]
  | case3 a b l ih => simp [pairs, ih, add_assoc]

private theorem pairs_size (l : List ℕ) : (pairs l).length = (l.length + 1) / 2 := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs]
  | case3 a b l ih => simp only [pairs, List.length_cons, ih]; omega

private theorem pairs_bound {l : List ℕ} {B : ℕ} (pos : 0 < B) (good : ∀ i ∈ l, i < B) :
    ∀ p ∈ pairs l, p.1 < B ∧ p.2 < B := by
  induction l using pairs.induct with
  | case1 => simp [pairs]
  | case2 a => simpa [pairs, pos] using good a (by simp)
  | case3 a b l ih =>
    rintro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact ⟨good a (by simp), good b (by simp)⟩
    · exact ih (fun z hz => good z (by simp [hz])) p h

private theorem stage (w : ℕ) (pos : 0 < w) (l : List ℕ) (good : ∀ i ∈ l, i < 2 ^ w) :
    ∃ l' : List ℕ, l'.length = (l.length + 1) / 2 ∧ l'.sum = l.sum ∧
      (∀ i ∈ l', i < 2 ^ (2 * w)) ∧
      combine w ((l.length + 1) / 2) (pack (2 ^ w) l) = pack (2 ^ (2 * w)) l' := by
  let ps := pairs l
  have fit : ∀ p ∈ ps, p.1 < 2 ^ w ∧ p.2 < 2 ^ w := pairs_bound (Nat.two_pow_pos _) good
  refine ⟨ps.map (fun (a, b) => a + b), by simpa [ps] using pairs_size l, grouped_sum _, ?_, ?_⟩
  · intro i hi
    obtain ⟨⟨a, b⟩, h, rfl⟩ := List.mem_map.mp hi
    obtain ⟨ha, hb⟩ := fit (a, b) h
    change a + b < 2 ^ (2 * w)
    have pow : 2 ≤ 2 ^ w := Nat.le_self_pow (by omega) 2
    rw [two_mul, pow_add]
    have m := Nat.mul_le_mul_right (2 ^ w) pow
    change a < 2 ^ w at ha
    change b < 2 ^ w at hb
    omega
  · rw [← pairs_size, ← regroup w l]
    exact combine_pairs _ _ fit

private theorem pack_mod (B : ℕ) (pos : 1 < B) (l : List ℕ) :
    pack B l ≡ l.sum [MOD B - 1] := by
  have one : B ≡ 1 [MOD B - 1] := by
    have d : B - 1 ∣ B - 1 := dvd_refl _
    exact (Nat.modEq_iff_dvd' (by omega)).mpr d |>.symm
  induction l with
  | nil => rfl
  | cons a l ih =>
    simpa only [pack, List.sum_cons, one_mul, add_comm a] using (one.mul ih).add_right a

private def binaryDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => x % 2 :: binaryDigits n (x / 2)

private theorem digit_spec (n x : ℕ) (fit : x < 2 ^ n) :
    (binaryDigits n x).length = n ∧ (∀ e ∈ binaryDigits n x, e < 2) ∧
    pack 2 (binaryDigits n x) = x ∧
    (binaryDigits n x).sum = x.bitIndices.length ∧ (binaryDigits n x).sum ≤ n := by
  induction n generalizing x with
  | zero =>
    have eq : x = 0 := by simpa using fit
    simp [eq, binaryDigits, pack]
  | succ n ih =>
    have fit' : x / 2 < 2 ^ n := by rw [pow_succ] at fit; omega
    obtain ⟨len, all, packed, sum, low⟩ := ih (x / 2) fit'
    simp only [binaryDigits, List.length_cons, List.mem_cons, List.sum_cons, pack]
    refine ⟨by omega, ?_, by rw [packed, Nat.div_add_mod], ?_, ?_⟩
    · intro e he
      rcases he with rfl | h
      · omega
      · exact all _ h
    · rw [sum]
      rcases Nat.mod_two_eq_zero_or_one x with rem | rem
      · have xx : x = 2 * (x / 2) := by omega
        rw [rem, zero_add]
        conv_rhs => rw [xx, Nat.bitIndices_two_mul, List.length_map]
      · have xx : x = 2 * (x / 2) + 1 := by omega
        rw [rem]
        conv_rhs => rw [xx, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]
        omega
    · omega

private def fastCombine (w n x : ℕ) : ℕ :=
  let stripe := (2 ^ (2 * w * n) - 1) / (2 ^ w + 1)
  (x &&& stripe) + ((x &&& (2 ^ w * stripe)) / 2 ^ w)

private def passes : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | depth + 1, w, n, x => passes depth (2 * w) ((n + 1) / 2) (fastCombine w ((n + 1) / 2) x)

private theorem passes_spec (d w : ℕ) (pos : 0 < w) (l : List ℕ) (good : ∀ i ∈ l, i < 2 ^ w) :
    ∃ l' : List ℕ, l'.sum = l.sum ∧
      passes d w l.length (pack (2 ^ w) l) = pack (2 ^ (2 ^ d * w)) l' := by
  induction d generalizing w l with
  | zero => exact ⟨l, rfl, by simp [passes]⟩
  | succ d ih =>
    obtain ⟨next, len, total, ok, packed⟩ := stage w pos l good
    rw [passes]
    have eq (n x : ℕ) : fastCombine w n x = combine w n x := by
      simp only [fastCombine, combine, stripe_closed]
    rw [eq, packed, ← len]
    obtain ⟨fin, sum, eval⟩ := ih (2 * w) (by omega) next ok
    exact ⟨fin, sum.trans total, by rw [eval, pow_succ]; congr 2; ring⟩

private theorem fast_population (n x : ℕ) (fit : x < 2 ^ n) (cap : n < 4294967295) :
    passes 5 1 n x % 4294967295 = x.bitIndices.length := by
  let l := binaryDigits n x
  obtain ⟨ln, ok, packed, sum, low⟩ := digit_spec n x fit
  obtain ⟨out, s, acc⟩ := passes_spec 5 1 (by decide) l ok
  have eql : passes 5 1 n x = pack 4294967296 out := by
    change (binaryDigits n x).length = n at ln
    dsimp only [l] at acc
    rwa [ln, pow_one, packed] at acc
  have modv := pack_mod 4294967296 (by decide) out
  change pack 4294967296 out % 4294967295 = out.sum % 4294967295 at modv
  rw [eql, modv, s, Nat.mod_eq_of_lt (low.trans_lt cap), sum]

private def wideShift (x n : ℕ) : ℕ := x <<< n

private theorem wideShift_eq (x n : ℕ) : wideShift x n = x <<< n := rfl

private def clipped (mask d x : ℕ) : ℕ := (wideShift x d) &&& mask

private def accumulate (mask d : ℕ) (old : List ℕ) : List ℕ :=
  List.zipWith (fun self prev => self ||| clipped mask d prev) old (0 :: old)

private def tableWide (b K : ℕ) (ds : List ℕ) : List ℕ :=
  ds.foldr (accumulate (widePow b - 1)) (1 :: List.replicate K 0)

private def broad (w n x : ℕ) : ℕ :=
  let stripe := (widePow (2 * w * n) - 1) / (2 ^ w + 1)
  (x &&& stripe) + ((x &&& (2 ^ w * stripe)) / 2 ^ w)

private def stages : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | d + 1, w, n, x => stages d (2 * w) ((n + 1) / 2) (broad w ((n + 1) / 2) x)

private theorem stages_eq (d w n x : ℕ) : stages d w n x = passes d w n x := by
  induction d generalizing w n x with
  | zero => rfl
  | succ d ih => simp only [stages, passes, ih, broad, fastCombine, widePow_eq]

private def ones (n x : ℕ) : ℕ := stages 5 1 n x % 4294967295

private theorem ones_eq (n x : ℕ) (fit : x < 2 ^ n) (cap : n < 4294967295) :
    ones n x = x.bitIndices.length := by
  rw [ones, stages_eq, fast_population n x fit cap]

private theorem size_acc (mask d : ℕ) (old : List ℕ) :
    (accumulate mask d old).length = old.length := by simp [accumulate]

private theorem size_table (b K : ℕ) (ds : List ℕ) :
    (tableWide b K ds).length = K + 1 := by
  induction ds with
  | nil => simp [tableWide]
  | cons d ds ih => exact (size_acc _ _ _).trans ih

private theorem lookup_zero {mask d : ℕ} (old : List ℕ) (pos : 0 < old.length) :
    (accumulate mask d old)[0]?.getD 0 = old[0]?.getD 0 := by
  rw [List.getElem?_eq_getElem (by simpa [size_acc] using pos), List.getElem?_eq_getElem pos]
  simp [accumulate, List.getElem_zipWith, clipped, wideShift_eq]

private theorem lookup_succ {mask d k : ℕ} (old : List ℕ) (pos : k + 1 < old.length) :
    (accumulate mask d old)[k + 1]?.getD 0 =
    old[k + 1]?.getD 0 ||| clipped mask d (old[k]?.getD 0) := by
  rw [List.getElem?_eq_getElem (by simpa [size_acc] using pos), List.getElem?_eq_getElem pos,
    List.getElem?_eq_getElem (by omega)]
  simp [accumulate, List.getElem_zipWith]

private theorem extend (b d x y : ℕ) :
    segment b (x ||| (y <<< d)) 0 =
      segment b x 0 ||| clipped (widePow b - 1) d (segment b y 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [segment_bit, Nat.testBit_or, clipped, wideShift_eq, Nat.testBit_and,
    widePow_eq, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, zero_mul, zero_add]
  by_cases fit : i < b
  · have lower : i - d < b := by omega
    simp [fit, lower]
  · simp [fit]

private theorem table_correct (b K : ℕ) (ds : List ℕ) (hb : 0 < b) {k : ℕ} (hk : k ≤ K) :
    (tableWide b K ds)[k]?.getD 0 = segment b (whole ds k) 0 := by
  induction ds generalizing k with
  | nil =>
    cases k with
    | zero =>
      simp [tableWide, whole, segment, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (Nat.one_lt_two_pow hb.ne')]
    | succ k =>
      have below : k < K := by omega
      simp [tableWide, whole, segment, below]
  | cons d ds ih =>
    change (accumulate (widePow b - 1) d (tableWide b K ds))[k]?.getD 0 = _
    cases k with
    | zero =>
      rw [lookup_zero (tableWide b K ds) (by rw [size_table]; omega), whole]
      exact ih (by omega)
    | succ k =>
      rw [lookup_succ _ (by rw [size_table]; omega), ih hk, ih (k := k) (by omega), whole, extend]

private def rows (bound : ℕ) : List ℕ → ℕ → ℕ
  | [], k => if k = 0 then 1 else 0
  | _ :: ws, 0 => rows bound ws 0
  | w :: ws, k + 1 => rows bound ws (k + 1) |||
      (((rows bound ws k) <<< (w ^ 4 / 240)) &&& (2 ^ (bound + 1) - 1))

private theorem row_spec (bound : ℕ) (ps : List ℕ) (uniq : ps.Nodup) (k q : ℕ) (hq : q ≤ bound) :
    (rows bound ps k).testBit q = true ↔
    ∃ T ⊆ ps.toFinset, T.card = k ∧ ∑ p ∈ T, p ^ 4 / 240 = q := by
  classical
  induction ps generalizing k q with
  | nil =>
    cases k with
    | zero => simp [rows, Nat.testBit_one_eq_true_iff_self_eq_zero]; omega
    | succ k => simp [rows]
  | cons p ps ih =>
    have hp : p ∉ ps.toFinset := by simpa using (List.nodup_cons.mp uniq).1
    have tail := (List.nodup_cons.mp uniq).2
    rw [List.toFinset_cons]
    cases k with
    | zero =>
      rw [rows, ih tail 0 q hq]
      simp
    | succ k =>
      rw [rows, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      simp only [decide_eq_true_eq, Nat.lt_succ_iff, hq, and_true]
      constructor
      · rintro (skip | ⟨hw, hit⟩)
        · obtain ⟨T, sub, card, total⟩ := (ih tail (k + 1) q hq).mp skip
          exact ⟨T, sub.trans (subset_insert p _), card, total⟩
        · obtain ⟨T, sub, card, total⟩ := (ih tail k (q - p ^ 4 / 240) (by omega)).mp hit
          have fresh : p ∉ T := fun h => hp (sub h)
          refine ⟨insert p T, insert_subset_insert _ sub, by simp [fresh, card], ?_⟩
          rw [sum_insert fresh, total]; omega
      · rintro ⟨T, sub, card, total⟩
        by_cases used : p ∈ T
        · right
          have sub' : T.erase p ⊆ ps.toFinset := by
            intro t ht
            exact (mem_insert.mp (sub (mem_of_mem_erase ht))).resolve_left (ne_of_mem_erase ht)
          have part := sum_erase_add T (fun w : ℕ => w ^ 4 / 240) used
          change (∑ w ∈ T.erase p, w ^ 4 / 240) + p ^ 4 / 240 = ∑ w ∈ T, w ^ 4 / 240 at part
          rw [total] at part
          exact ⟨by omega, (ih tail k (q - p ^ 4 / 240) (by omega)).mpr
            ⟨T.erase p, sub', by rw [card_erase_of_mem used, card]; omega, by omega⟩⟩
        · left
          exact (ih tail (k + 1) q hq).mpr ⟨T, fun i hi =>
            (mem_insert.mp (sub hi)).resolve_left (fun eq => used (eq ▸ hi)), card, total⟩

private theorem rows_whole (B : ℕ) (ps : List ℕ) (k i : ℕ) (hi : i ≤ B) :
    (rows B ps k).testBit i = (whole (ps.map fun p => p ^ 4 / 240) k).testBit i := by
  induction ps generalizing k i with
  | nil => rfl
  | cons p ps ih =>
    cases k with
    | zero => exact ih _ _ hi
    | succ k =>
      rw [rows, List.map_cons, whole, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      rw [ih _ _ hi, ih _ _ (Nat.sub_le _ _ |>.trans hi)]
      simp [show i < B + 1 by omega]

private def primes45 : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223]

private theorem primes45_nodup : primes45.Nodup := by decide +kernel

private theorem primes45_spec : ∀ p ∈ primes45, 7 ≤ p ∧ p.Prime ∧ p ^ 4 = 240 * (p ^ 4 / 240) + 1 := by
  decide +kernel

private theorem primes45_complete (p : ℕ) (h7 : 7 ≤ p) (h226 : p ≤ 226) (hp : p.Prime) :
    p ∈ primes45 := by
  have htab : ∀ i : Fin 227, 7 ≤ i.val → i.val.Prime → i.val ∈ primes45 := by decide +kernel
  exact htab ⟨p, by omega⟩ h7 hp

private def early : Finset ℕ := {2, 3, 5}

private def offs : List ℕ := [0, 16, 81, 97, 625, 641, 706, 722]

private theorem early_sum_mem (E : Finset ℕ) (hE : E ⊆ early) :
    (∑ p ∈ E, p ^ 4) ∈ offs := by
  have hmem : E ∈ early.powerset := mem_powerset.mpr hE
  have htab : ∀ S ∈ early.powerset, (∑ p ∈ S, p ^ 4) ∈ offs := by decide +kernel
  exact htab E hmem

private theorem offs_exists_early {a : ℕ} (ha : a ∈ offs) :
    ∃ E ⊆ early, (∑ p ∈ E, p ^ 4) = a := by
  simp only [offs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{2, 3}, by decide, by decide⟩
  · exact ⟨{5}, by decide, by decide⟩
  · exact ⟨{2, 5}, by decide, by decide⟩
  · exact ⟨{3, 5}, by decide, by decide⟩
  · exact ⟨{2, 3, 5}, by decide, by decide⟩

private theorem card_cap_31 {T : Finset ℕ} (pr : ∀ p ∈ T, 7 ≤ p ∧ p.Prime)
    (total : ∑ p ∈ T, p ^ 4 < 2640000240) : T.card ≤ 31 := by
  classical
  let low := (Finset.Icc 7 149).filter Nat.Prime
  have subset : T.filter (· ≤ 149) ⊆ low := by
    intro i hi
    obtain ⟨hi, le⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(pr i hi).1, le⟩, (pr i hi).2⟩
  have deficit : ∑ p ∈ T, (149 ^ 4 - p ^ 4) ≤ ∑ p ∈ low, (149 ^ 4 - p ^ 4) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (· ≤ 149) (fun p : ℕ => 149 ^ 4 - p ^ 4)]
    have z : ∑ p ∈ T.filter (fun a => ¬ a ≤ 149), (149 ^ 4 - p ^ 4) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := (mem_filter.mp hi).2
      have bound : 149 ≤ i := by omega
      exact Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left bound 4)
    rw [z, add_zero]
    exact sum_le_sum_of_subset subset
  have val : ∑ p ∈ low, (149 ^ 4 - p ^ 4) = 12986635920 := by decide +kernel
  have offset : T.card * 149 ^ 4 ≤ (∑ p ∈ T, p ^ 4) + (∑ p ∈ T, (149 ^ 4 - p ^ 4)) := by
    rw [← sum_add_distrib, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun i _ => by omega)
  omega

private theorem base_eq_45 {T : Finset ℕ} (hT : T ⊆ primes45.toFinset) :
    (∑ p ∈ T, p ^ 4) = 240 * (∑ p ∈ T, p ^ 4 / 240) + T.card := by
  have each : ∀ p ∈ T, p ^ 4 = 240 * (p ^ 4 / 240) + 1 := fun p hp =>
    (primes45_spec p (List.mem_toFinset.mp (hT hp))).2.2
  rw [sum_congr rfl each, sum_add_distrib, ← mul_sum]
  simp

private def weights45 : List ℕ := primes45.map (fun p => p ^ 4 / 240)

private def B11M : ℕ := 11000000

private def mask11M : ℕ := widePow B11M - 1

private def tbl45 : List ℕ := tableWide 11000000 31 weights45

private def termFor (tbl : List ℕ) (r a : ℕ) : ℕ :=
  let k := (r + 960 - a) % 240
  if k ≤ 31 then ((tbl[k]?.getD 0) <<< ((k + a - r) / 240)) &&& mask11M else 0

private def resWordWith (tbl : List ℕ) (r : ℕ) : ℕ :=
  offs.foldl (fun acc a => acc ||| termFor tbl r a) 0

private theorem mask11M_lt : mask11M < 2 ^ B11M := by
  rw [mask11M, widePow_eq]
  exact Nat.sub_lt (Nat.two_pow_pos B11M) (by decide)

private theorem mask11M_testBit (q : ℕ) : mask11M.testBit q = decide (q < 11000000) := by
  rw [mask11M, widePow_eq, Nat.testBit_two_pow_sub_one]
  rfl

private theorem and_mask11M_lt (x : ℕ) : x &&& mask11M < 2 ^ B11M :=
  Nat.and_le_right.trans_lt mask11M_lt

private theorem foldl_or_testBit (l : List ℕ) (f : ℕ → ℕ) (acc q : ℕ) :
    (l.foldl (fun x a => x ||| f a) acc).testBit q = true ↔
      acc.testBit q = true ∨ ∃ a ∈ l, (f a).testBit q = true := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons,
      or_and_right, exists_or, exists_eq_left]
    tauto

private theorem foldl_or_lt (l : List ℕ) (f : ℕ → ℕ) (B acc : ℕ)
    (hacc : acc < 2 ^ B) (hf : ∀ a ∈ l, f a < 2 ^ B) :
    l.foldl (fun x a => x ||| f a) acc < 2 ^ B := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact ih (acc ||| f a) (Nat.or_lt_two_pow hacc (hf a (by simp)))
      (fun b hb => hf b (by simp [hb]))

private theorem resWord_lt (tbl : List ℕ) (r : ℕ) :
    resWordWith tbl r < 2 ^ B11M := by
  apply foldl_or_lt
  · exact Nat.two_pow_pos B11M
  · intro a _
    dsimp only [termFor]
    split
    · exact and_mask11M_lt _
    · exact Nat.two_pow_pos B11M

private theorem tbl45_testBit {k q : ℕ} (hk : k ≤ 31) (hq : q < 11000000) :
    (tbl45[k]?.getD 0).testBit q = true ↔
      ∃ T ⊆ primes45.toFinset, T.card = k ∧ ∑ p ∈ T, p ^ 4 / 240 = q := by
  have ht := table_correct 11000000 31 weights45 (by decide) hk
  change (tbl45[k]?.getD 0) = segment 11000000 (whole weights45 k) 0 at ht
  rw [ht, segment_bit, decide_eq_true hq, Bool.true_and, zero_mul, zero_add]
  have hr := rows_whole 11000000 primes45 k q (by omega)
  change (rows 11000000 primes45 k).testBit q = (whole weights45 k).testBit q at hr
  rw [← hr]
  exact row_spec 11000000 primes45 primes45_nodup k q (by omega)

private theorem rep_iff_resWord {r q : ℕ} (hr : r < 240) (hq : q < 11000000) :
    OMA.S_oeis_a121571.Rep (240 * q + r) ↔ (resWordWith tbl45 r).testBit q = true := by
  classical
  rw [resWordWith, foldl_or_testBit]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨S, hprime, hsum⟩
    let E := S ∩ early
    let T := S \ early
    have hE : E ⊆ early := inter_subset_right
    have hbound : 240 * q + r < 2640000240 := by omega
    have hT : T ⊆ primes45.toFinset := by
      intro p hp
      obtain ⟨hpS, hpnot⟩ := mem_sdiff.mp hp
      have hpp := hprime p hpS
      have h7 : 7 ≤ p := by
        by_contra! hlt
        have hsmall : ∀ i : Fin 7, i.val.Prime → i.val ∈ early := by decide
        exact hpnot (hsmall ⟨p, hlt⟩ hpp)
      have hp4 : p ^ 4 ≤ 240 * q + r := by
        rw [hsum]
        exact single_le_sum (f := fun x : ℕ => x ^ 4) (fun _ _ => Nat.zero_le _) hpS
      have h226 : p ≤ 226 := by
        by_contra! hgt
        have : 227 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hgt 4
        omega
      exact List.mem_toFinset.mpr (primes45_complete p h7 h226 hpp)
    have hET : E ∪ T = S := by ext p; simp [E, T]; tauto
    have hdisj : Disjoint E T :=
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 (mem_inter.mp ha).2
    have htotal : 240 * q + r = (∑ p ∈ E, p ^ 4) + 240 * (∑ p ∈ T, p ^ 4 / 240) + T.card := by
      calc 240 * q + r = ∑ p ∈ E ∪ T, p ^ 4 := hET ▸ hsum
        _ = (∑ p ∈ E, p ^ 4) + ∑ p ∈ T, p ^ 4 := sum_union hdisj
        _ = (∑ p ∈ E, p ^ 4) + (240 * (∑ p ∈ T, p ^ 4 / 240) + T.card) := by rw [base_eq_45 hT]
        _ = _ := by omega
    have hTle : ∑ p ∈ T, p ^ 4 < 2640000240 := by
      rw [base_eq_45 hT]; omega
    have hcard : T.card ≤ 31 := card_cap_31
      (fun p hp => let hs := primes45_spec p (List.mem_toFinset.mp (hT hp)); ⟨hs.1, hs.2.1⟩) hTle
    let a := ∑ p ∈ E, p ^ 4
    have ha : a ∈ offs := early_sum_mem E hE
    have ha_le : a ≤ 722 := by
      have : ∀ x ∈ offs, x ≤ 722 := by decide
      exact this a ha
    have hk : (r + 960 - a) % 240 = T.card := by omega
    have hc_le : (T.card + a - r) / 240 ≤ q := by omega
    have hq_eq : ∑ p ∈ T, p ^ 4 / 240 = q - (T.card + a - r) / 240 := by omega
    refine ⟨a, ha, ?_⟩
    dsimp only [termFor]
    rw [hk, if_pos hcard, Nat.testBit_and, mask11M_testBit,
      decide_eq_true hq, Bool.and_true, Nat.testBit_shiftLeft, decide_eq_true hc_le, Bool.true_and]
    exact (tbl45_testBit hcard (by omega)).mpr ⟨T, hT, rfl, hq_eq⟩
  · rintro ⟨a, ha, hbit⟩
    dsimp only [termFor] at hbit
    set k := (r + 960 - a) % 240
    by_cases hk : k ≤ 31
    · rw [if_pos hk, Nat.testBit_and, mask11M_testBit,
        decide_eq_true hq, Bool.and_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq] at hbit
      obtain ⟨hc_le, htbit⟩ := hbit
      obtain ⟨T, hT, hTcard, hTsum⟩ := (tbl45_testBit hk (by omega)).mp htbit
      obtain ⟨E, hE, hEsum⟩ := offs_exists_early ha
      have ha_le : a ≤ 722 := by
        have : ∀ x ∈ offs, x ≤ 722 := by decide
        exact this a ha
      have hkar : k + a = 240 * ((k + a - r) / 240) + r := by omega
      have hdisj : Disjoint E T := disjoint_left.mpr fun p hpE hpT => by
        have h7 := (primes45_spec p (List.mem_toFinset.mp (hT hpT))).1
        have hpE' : p = 2 ∨ p = 3 ∨ p = 5 := by simpa [early] using hE hpE
        rcases hpE' with rfl | rfl | rfl <;> omega
      refine ⟨E ∪ T, ?_, ?_⟩
      · intro p hp
        rcases mem_union.mp hp with hpE | hpT
        · have hpE' : p = 2 ∨ p = 3 ∨ p = 5 := by simpa [early] using hE hpE
          rcases hpE' with rfl | rfl | rfl <;> decide
        · exact (primes45_spec p (List.mem_toFinset.mp (hT hpT))).2.1
      · rw [sum_union hdisj, hEsum, base_eq_45 hT, hTcard, hTsum]
        omega
    · rw [if_neg hk, Nat.zero_testBit] at hbit
      exact absurd hbit (by decide)

open Classical in
private theorem missing_eq (r : ℕ) (hr : r < 240) :
    ((Finset.range 11000000).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240 * q + r))).card =
      11000000 - ones 11000000 (resWordWith tbl45 r) := by
  let w := resWordWith tbl45 r
  have hfit : w < 2 ^ B11M := resWord_lt tbl45 r
  have hrep : ((Finset.range 11000000).filter (fun q => OMA.S_oeis_a121571.Rep (240 * q + r))).card =
      w.bitIndices.toFinset.card := by
    apply congrArg Finset.card
    ext q
    simp only [mem_filter, mem_range, List.mem_toFinset, Nat.mem_bitIndices]
    by_cases hq : q < 11000000
    · simp only [hq, true_and]
      exact rep_iff_resWord hr hq
    · simp only [hq, false_and, false_iff]
      intro hbit
      have hlt : w < 2 ^ q := lt_of_lt_of_le hfit (Nat.pow_le_pow_right (by decide) (by dsimp [B11M]; omega))
      rw [Nat.testBit_lt_two_pow hlt] at hbit
      exact Bool.false_ne_true hbit
  rw [List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := w)),
    ← ones_eq B11M w hfit (by decide)] at hrep
  have hsum := (Finset.range 11000000).card_filter_add_card_filter_not
    (fun q => OMA.S_oeis_a121571.Rep (240 * q + r))
  rw [card_range, hrep] at hsum
  clear hfit hrep
  change ones 11000000 (resWordWith tbl45 r) + _ = 11000000 at hsum
  omega

private def rs46 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
   15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 97, 98, 99, 100,
   101, 102, 103, 104, 105, 106, 161, 162, 163, 164, 165, 166, 167, 168, 169,
   170]

private def broadFast (w : ℕ) (s x : ℕ) : ℕ :=
  (x &&& s) + ((x >>> w) &&& s)

private theorem broadFast_eq (w n x : ℕ) :
    broadFast w ((widePow (2 * w * n) - 1) / (2 ^ w + 1)) x = broad w n x := by
  unfold broadFast broad
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight]
  have hm : (2 ^ w * ((widePow (2 * w * n) - 1) / (2 ^ w + 1))).testBit (i + w) =
      ((widePow (2 * w * n) - 1) / (2 ^ w + 1)).testBit i := by
    rw [mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    simp
  rw [Nat.add_comm w i, hm]

private def onesWith (s1 s2 s4 s8 s16 x : ℕ) : ℕ :=
  let x1 := broadFast 1 s1 x
  let x2 := broadFast 2 s2 x1
  let x3 := broadFast 4 s4 x2
  let x4 := broadFast 8 s8 x3
  let x5 := broadFast 16 s16 x4
  x5 % 4294967295

private def totalMissing : ℕ :=
  let m := widePow 11000000 - 1
  let s1 := m / 3
  let s2 := m / 5
  let s4 := m / 17
  let s8 := m / 257
  let s16 := m / 65537
  let tbl := tbl45
  (rs46.map (fun r => 11000000 - onesWith s1 s2 s4 s8 s16 (resWordWith tbl r))).sum

private theorem broadFast_eq' (w n m d x : ℕ) (hm : m = 2 * w * n) (hd : d = 2 ^ w + 1) :
    broadFast w ((widePow m - 1) / d) x = broad w n x := by
  subst hm; subst hd; exact broadFast_eq w n x

private theorem onesWith_11M (x : ℕ) :
    onesWith ((widePow 11000000 - 1) / 3) ((widePow 11000000 - 1) / 5)
      ((widePow 11000000 - 1) / 17) ((widePow 11000000 - 1) / 257)
      ((widePow 11000000 - 1) / 65537) x = ones 11000000 x := by
  unfold onesWith ones
  simp only [stages]
  rw [broadFast_eq' 1 5500000 11000000 3 _ rfl rfl,
    broadFast_eq' 2 2750000 11000000 5 _ rfl rfl,
    broadFast_eq' 4 1375000 11000000 17 _ rfl rfl,
    broadFast_eq' 8 687500 11000000 257 _ rfl rfl,
    broadFast_eq' 16 343750 11000000 65537 _ rfl rfl]

private theorem totalMissing_eq :
    totalMissing = (rs46.map (fun r => 11000000 - ones 11000000 (resWordWith tbl45 r))).sum := by
  unfold totalMissing
  dsimp only
  simp only [onesWith_11M]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem totalMissing_val : totalMissing = 67509333 := by
  decide +kernel

end OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H4

open Classical in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H1_R2.H4 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H1_R2.H4
  have hmap : OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H4.rs46.map
      (fun r => ((Finset.range 11000000).filter (fun q =>
        ¬ OMA.S_oeis_a121571.Rep (240 * q + r))).card) =
      OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H4.rs46.map
      (fun r => 11000000 - OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H4.ones 11000000
        (OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H4.resWordWith
          OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H4.tbl45 r)) := by
    apply List.map_congr_left
    intro r hr
    have hlt : r < 240 := by
      have : ∀ x ∈ OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H4.rs46, x < 240 := by decide
      exact this r hr
    exact OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H4.missing_eq r hlt
  change (OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H4.rs46.map _).sum = 67509333
  rw [hmap, ← OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H4.totalMissing_eq]
  exact OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H4.totalMissing_val
