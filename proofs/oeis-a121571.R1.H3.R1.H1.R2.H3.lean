import OMAReductions.R_oeis_a121571_R1_H3_R1_H1_R2

-- Proof of oeis-a121571.R1.H3.R1.H1.R2.H3 using shifted windowed subset-sum DP
-- and broadword popcount adapted from PR #231961.
-- Credit: @Oceanswave, @vmancier
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/231961

namespace OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H3

open Finset

private def widePow (n : ℕ) : ℕ := 1 <<< n

private theorem widePow_eq (n : ℕ) : widePow n = 2 ^ n := by
  simp [widePow, Nat.shiftLeft_eq]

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
  let s := (2 ^ (2 * w * n) - 1) / (2 ^ w + 1)
  (x &&& s) + ((x &&& (2 ^ w * s)) / 2 ^ w)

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

private def broadFast (w n x : ℕ) : ℕ :=
  let s := (widePow (2 * w * n) - 1) / (2 ^ w + 1)
  (x &&& s) + ((x >>> w) &&& s)

private theorem broadFast_eq (w n x : ℕ) :
    broadFast w n x = fastCombine w n x := by
  unfold broadFast fastCombine
  dsimp only
  rw [widePow_eq]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight]
  have hm : (2 ^ w * ((2 ^ (2 * w * n) - 1) / (2 ^ w + 1))).testBit (i + w) =
      ((2 ^ (2 * w * n) - 1) / (2 ^ w + 1)).testBit i := by
    rw [mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    simp
  rw [Nat.add_comm w i, hm]

private def stages : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | d + 1, w, n, x => stages d (2 * w) ((n + 1) / 2) (broadFast w ((n + 1) / 2) x)

private theorem stages_eq (d w n x : ℕ) : stages d w n x = passes d w n x := by
  induction d generalizing w n x with
  | zero => rfl
  | succ d ih => simp only [stages, passes, ih, broadFast_eq]

private def ones (n x : ℕ) : ℕ := stages 5 1 n x % 4294967295

private theorem ones_eq (n x : ℕ) (fit : x < 2 ^ n) (cap : n < 4294967295) :
    ones n x = x.bitIndices.length := by
  rw [ones, stages_eq, fast_population n x fit cap]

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

private def trim (x c : ℕ) : ℕ := if x >>> c = 0 then x else x &&& ((1 <<< c) - 1)

private def value (c d a b : ℕ) : ℕ :=
  if c = 0 then 0 else (trim a c ||| (if c ≤ d then 0 else (trim b (c - d)) <<< d))

private def applyCells : List (ℕ × ℕ) → List ℕ → ℕ → List ℕ
  | [], _, _ => []
  | (c, d) :: cs, old, lower =>
      value c d (old.headD 0) lower :: applyCells cs old.tail (old.headD 0)

private def finalRow (steps : List (List (ℕ × ℕ))) : List ℕ :=
  steps.foldl (fun old cs => applyCells cs old 0) [1]

private theorem trim_bit (x c i : ℕ) : (trim x c).testBit i = (decide (i < c) && x.testBit i) := by
  by_cases short : x >>> c = 0
  · rw [trim, if_pos short]
    by_cases fit : i < c
    · simp [fit]
    · have eq : (x >>> c).testBit (i - c) = x.testBit i := by
        rw [Nat.testBit_shiftRight, Nat.add_sub_of_le (Nat.le_of_not_lt fit)]
      rw [short, Nat.zero_testBit] at eq
      simp [fit, eq.symm]
  · rw [trim, if_neg short, Nat.testBit_and, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow_sub_one, Bool.and_comm]

private theorem trim_lt (x c : ℕ) : trim x c < 2 ^ c := by
  by_cases short : x >>> c = 0
  · rw [trim, if_pos short]
    rw [Nat.shiftRight_eq_div_pow] at short
    exact (Nat.div_eq_zero_iff.mp short).resolve_left (Nat.two_pow_pos c).ne'
  · rw [trim, if_neg short, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos c)

private theorem value_lt (c d a b : ℕ) : value c d a b < 2 ^ c := by
  by_cases hc : c = 0
  · simp [value, hc]
  · rw [value, if_neg hc]
    apply Nat.or_lt_two_pow (trim_lt a c)
    split
    · exact Nat.two_pow_pos c
    · next hnot =>
      have hsub := trim_lt b (c - d)
      rw [Nat.shiftLeft_eq]
      calc trim b (c - d) * 2 ^ d < 2 ^ (c - d) * 2 ^ d :=
            Nat.mul_lt_mul_of_pos_right hsub (Nat.two_pow_pos d)
        _ = 2 ^ ((c - d) + d) := (pow_add 2 (c - d) d).symm
        _ = 2 ^ c := by congr 1; omega

private theorem value_bit (c d a b i : ℕ) (hi : i < c) :
    (value c d a b).testBit i = (a.testBit i || (decide (d ≤ i) && b.testBit (i - d))) := by
  have pos : c ≠ 0 := by omega
  rw [value, if_neg pos, Nat.testBit_or, trim_bit]
  by_cases out : c ≤ d
  · simp [out, hi, show ¬ d ≤ i by omega]
  · rw [if_neg out, Nat.testBit_shiftLeft, trim_bit]
    by_cases under : d ≤ i
    · simp [hi, under, show i - d < c - d by omega]
    · simp [hi, under]

private def field (xs : List ℕ) (k : ℕ) : ℕ := xs[k]?.getD 0

private theorem field_head (xs : List ℕ) : field xs 0 = xs.headD 0 := by cases xs <;> rfl

private theorem field_tail (xs : List ℕ) (k : ℕ) : field xs.tail k = field xs (k + 1) := by
  cases xs <;> rfl

private theorem size_cells (cs : List (ℕ × ℕ)) (old : List ℕ) (p : ℕ) :
    (applyCells cs old p).length = cs.length := by
  induction cs generalizing old p with
  | nil => rfl
  | cons cell cs ih => rcases cell with ⟨c, d⟩; simp [applyCells, ih]

private theorem cell_index (cs : List (ℕ × ℕ)) (old : List ℕ) (lower k : ℕ) (hk : k < cs.length) :
    field (applyCells cs old lower) k =
      value (cs[k].1) (cs[k].2) (field old k) (if k = 0 then lower else field old (k - 1)) := by
  induction cs generalizing old lower k with
  | nil => simp at hk
  | cons cell cs ih =>
    rcases cell with ⟨c, d⟩
    cases k with
    | zero => cases old <;> rfl
    | succ k =>
      change field (applyCells cs old.tail (old.headD 0)) k = _
      rw [ih _ _ k (by simpa using hk)]
      simp only [List.getElem_cons_succ, field_tail, Nat.succ_ne_zero, if_false, Nat.add_one_sub_one]
      cases k <;> simp [field_head]

private abbrev Shape := List (ℕ × ℕ)
private def slot (cs : Shape) (k : ℕ) : ℕ × ℕ := cs[k]?.getD (0, 0)

private def fullStep (cs : Shape) (old : List ℕ) : List ℕ :=
  List.ofFn (n := cs.length) fun k =>
    field old k.val ||| ((if k.val = 0 then 0 else field old (k.val - 1)) <<< (cs[k].2))

private def safe (old cs : Shape) : Bool :=
  (List.range cs.length).all fun k =>
    let (c, d) := slot cs k
    decide ((k ≥ old.length ∨ c ≤ (slot old k).1) ∧
       (k = 0 ∨ k - 1 ≥ old.length ∨ c ≤ d + (slot old (k - 1)).1))

private structure Accurate (shape : Shape) (packed actual : List ℕ) : Prop where
  psize : packed.length = shape.length
  asize : actual.length = shape.length
  bits : ∀ k i, k < shape.length → i < (slot shape k).1 →
    (field packed k).testBit i = (field actual k).testBit i
  bound : ∀ k, k < shape.length → field packed k < 2 ^ (slot shape k).1

private theorem arbitrary {ss : Shape} {xs ys : List ℕ} (ok : Accurate ss xs ys)
    (k i : ℕ) (within : k ≥ ss.length ∨ i < (slot ss k).1) :
    (field xs k).testBit i = (field ys k).testBit i := by
  rcases within with out | inside
  · rw [field, field, List.getElem?_eq_none (by have := ok.psize; omega),
      List.getElem?_eq_none (by have := ok.asize; omega)]
  · by_cases yes : k < ss.length
    · exact ok.bits k i yes inside
    · have a : xs[k]? = none := List.getElem?_eq_none (by have := ok.psize; omega)
      have b : ys[k]? = none := List.getElem?_eq_none (by have := ok.asize; omega)
      simp [field, a, b]

private theorem accurate_step {old cs : Shape} {xs ys : List ℕ} (ok : Accurate old xs ys)
    (valid : safe old cs = true) :
    Accurate cs (applyCells cs xs 0) (fullStep cs ys) := by
  refine ⟨size_cells _ _ _, by simp [fullStep], ?_, ?_⟩
  · intro k i hk hi
    have rule := of_decide_eq_true (List.all_eq_true.mp valid k (List.mem_range.mpr hk))
    change (k ≥ old.length ∨ (slot cs k).1 ≤ (slot old k).1) ∧
      (k = 0 ∨ k - 1 ≥ old.length ∨ (slot cs k).1 ≤ (slot cs k).2 + (slot old (k - 1)).1) at rule
    have here : slot cs k = cs[k] := by simp [slot, List.getElem?_eq_getElem hk]
    rw [here] at hi rule
    rw [cell_index _ _ _ _ hk, value_bit _ _ _ _ _ hi]
    have wide : field (fullStep cs ys) k =
        field ys k ||| ((if k = 0 then 0 else field ys (k - 1)) <<< cs[k].2) := by
      have idx : k < (fullStep cs ys).length := by simpa only [fullStep, List.length_ofFn] using hk
      change ((fullStep cs ys)[k]?.getD 0) = _
      rw [List.getElem?_eq_getElem idx]
      simp only [fullStep, Option.getD_some, List.getElem_ofFn]
      rfl
    rw [wide, Nat.testBit_or, Nat.testBit_shiftLeft, arbitrary ok k i (by omega)]
    by_cases use : cs[k].2 ≤ i
    · by_cases zero : k = 0
      · simp [zero]
      · have good : k - 1 ≥ old.length ∨ i - cs[k].2 < (slot old (k - 1)).1 := by omega
        simp only [zero, if_false, arbitrary ok _ _ good]
    · simp [use]
  · intro k hk
    have here : slot cs k = cs[k] := by simp [slot, List.getElem?_eq_getElem hk]
    rw [here, cell_index _ _ _ _ hk]
    exact value_lt _ _ _ _

private def validChain : Shape → List Shape → Bool
  | _, [] => true
  | old, cs :: tail => safe old cs && validChain cs tail

private def terminal : Shape → List Shape → Shape
  | old, [] => old
  | _, cs :: tail => terminal cs tail

private theorem verified_chain {old : Shape} {xs ys : List ℕ} (ok : Accurate old xs ys)
    (steps : List Shape) (checks : validChain old steps = true) :
    Accurate (terminal old steps)
      (steps.foldl (fun acc cs => applyCells cs acc 0) xs)
      (steps.foldl (fun acc cs => fullStep cs acc) ys) := by
  induction steps generalizing old xs ys with
  | nil => exact ok
  | cons cs ss ih =>
    obtain ⟨next, rest⟩ := Bool.and_eq_true_iff.mp checks
    exact ih (accurate_step ok next) rest

private theorem output_accurate (guard : ℕ) (hguard : 0 < guard) (steps : List Shape)
    (checks : validChain [(guard, 0)] steps = true) :
    Accurate (terminal [(guard, 0)] steps)
      (finalRow steps)
      (steps.foldl (fun acc cs => fullStep cs acc) [1]) := by
  have initial : Accurate [(guard, 0)] [1] [1] :=
    ⟨rfl, rfl, by intros; rfl, by
      intro k hk
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      simpa [field, slot] using Nat.one_lt_two_pow hguard.ne'⟩
  exact verified_chain initial steps checks

private theorem field_out (xs : List ℕ) (k : ℕ) (out : xs.length ≤ k) : field xs k = 0 := by
  simp [field, List.getElem?_eq_none out]

private theorem full_size (cs : Shape) (old : List ℕ) : (fullStep cs old).length = cs.length :=
  List.length_ofFn

private theorem full_field (cs : Shape) (old : List ℕ) (k : ℕ) (hk : k < cs.length) :
    field (fullStep cs old) k =
      field old k ||| ((if k = 0 then 0 else field old (k - 1)) <<< cs[k].2) := by
  have idx : k < (fullStep cs old).length := by simpa only [full_size] using hk
  change ((fullStep cs old)[k]?.getD 0) = _
  rw [List.getElem?_eq_getElem idx]
  simp only [fullStep, Option.getD_some, List.getElem_ofFn]
  rfl

private theorem double_shift (x a b : ℕ) : (x <<< a) <<< b = x <<< (a + b) := by
  simp only [Nat.shiftLeft_eq, pow_add, mul_assoc]

private def aligned (K : ℕ) (base : ℕ → ℕ) (d : ℕ) (old : ℕ) (cs : Shape) : Bool :=
  decide (cs.length = min (old + 1) (K + 1)) &&
  (List.range (cs.length - 1)).all fun j => decide (base j + d = base (j + 1) + (slot cs (j + 1)).2)

private theorem advance_raw (K : ℕ) (base : ℕ → ℕ) {ds : List ℕ} {ys : List ℕ} {d : ℕ} {cs : Shape}
    (inv : ∀ k ≤ K, whole ds k = field ys k <<< base k)
    (ok : aligned K base d ys.length cs = true) (k : ℕ) (hk : k ≤ K) :
    whole (d :: ds) k = field (fullStep cs ys) k <<< base k := by
  obtain ⟨len, check⟩ := Bool.and_eq_true_iff.mp ok
  have size : cs.length = min (ys.length + 1) (K + 1) := of_decide_eq_true len
  by_cases has : k < cs.length
  · rw [full_field cs ys k has]
    cases k with
    | zero => simp [whole, inv _ (by omega)]
    | succ k =>
      have t := of_decide_eq_true (List.all_eq_true.mp check k (List.mem_range.mpr (by omega)))
      have e : base k + d = base (k + 1) + cs[k + 1].2 := by
        simpa [slot, List.getElem?_eq_getElem has] using t
      rw [whole, inv _ hk, inv _ (by omega), Nat.shiftLeft_or_distrib]
      simp only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one, double_shift, e,
        add_comm (base (k + 1))]
  · have far : ys.length < k := by omega
    rw [field_out (fullStep cs ys) k (by rw [full_size]; omega), Nat.zero_shiftLeft]
    cases k with
    | zero => omega
    | succ k =>
      rw [whole, inv _ hk, inv k (by omega), field_out ys k (by omega),
        field_out ys (k + 1) (by omega)]
      simp

private def compatible (K : ℕ) (base : ℕ → ℕ) : ℕ → List ℕ → List Shape → Bool
  | _, [], [] => true
  | n, d :: ds, cs :: steps => aligned K base d n cs && compatible K base cs.length ds steps
  | _, _, _ => false

private theorem chain_raw (K : ℕ) (base : ℕ → ℕ) (ds : List ℕ) (steps : List Shape) {ys old : List ℕ}
    (known : ∀ k ≤ K, whole old k = field ys k <<< base k)
    (ok : compatible K base ys.length ds steps = true) :
    ∀ k ≤ K, whole (ds.reverse ++ old) k =
      field (steps.foldl (fun acc cs => fullStep cs acc) ys) k <<< base k := by
  induction ds generalizing ys old steps with
  | nil =>
    cases steps with
    | nil => simpa using known
    | cons _ _ => simp [compatible] at ok
  | cons d ds ih =>
    cases steps with
    | nil => simp [compatible] at ok
    | cons cs steps =>
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
      have here := advance_raw K base known a
      have rest := ih steps here (by simpa only [full_size] using b)
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.foldl_cons]
        using rest

private theorem all_raw (K : ℕ) (base : ℕ → ℕ) (at0 : base 0 = 0)
    (ds : List ℕ) (steps : List Shape) (ok : compatible K base 1 ds steps = true)
    (k : ℕ) (hk : k ≤ K) :
    whole ds.reverse k = field (steps.foldl (fun acc cs => fullStep cs acc) [1]) k <<< base k := by
  have start (j : ℕ) (_ : j ≤ K) : whole [] j = field [1] j <<< base j := by
    cases j with
    | zero => simp [whole, field, at0]
    | succ j => simp [whole, field]
  simpa only [List.append_nil] using chain_raw K base ds steps start ok k hk

private def primesUsed : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409]
private def baseTable : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319]
private def baseFn (k : ℕ) : ℕ := baseTable[k]?.getD 0
private def dsUsed : List ℕ := primesUsed.map (fun p => p ^ 4 / 240)

private def multFn (k : ℕ) : ℕ :=
  if k = 9 then 3 else if k ≤ 13 then 6 else if k ≤ 15 then 5
    else if k ≤ 47 then 3 else 2

private theorem primesUsed_nodup : primesUsed.Nodup := by decide +kernel

private theorem primesUsed_spec : ∀ p ∈ primesUsed, p.Prime ∧ 5 < p := by decide +kernel

private theorem min_weight_ge {k : ℕ} (hk : k ≤ 51) {s : Finset ℕ}
    (hp : ∀ p ∈ s, p.Prime ∧ 5 < p) (hcard : s.card = k) :
    baseFn k ≤ ∑ p ∈ s, p ^ 4 / 240 := by
  classical
  let P := primesUsed[k]?.getD 0
  let low := (Finset.range P).filter (fun p => p.Prime ∧ 5 < p)
  have hlow_spec : ∀ j : Fin 52,
      let Pj := primesUsed[j.val]?.getD 0
      let lj := (Finset.range Pj).filter (fun p => p.Prime ∧ 5 < p)
      lj.card = j.val ∧ (∑ p ∈ lj, p ^ 4 / 240) = baseFn j.val := by
    decide +kernel
  obtain ⟨hlow_card, hlow_sum⟩ := hlow_spec ⟨k, by omega⟩
  change low.card = k at hlow_card
  change (∑ p ∈ low, p ^ 4 / 240) = baseFn k at hlow_sum
  let slo := s.filter (· < P)
  let shi := s.filter (fun p => ¬ p < P)
  have hsub : slo ⊆ low := by
    intro p hm
    obtain ⟨hps, hlt⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr hlt, hp p hps⟩
  have hsplit_s : ∑ p ∈ s, p ^ 4 / 240 =
      (∑ p ∈ slo, p ^ 4 / 240) + ∑ p ∈ shi, p ^ 4 / 240 :=
    (Finset.sum_filter_add_sum_filter_not s (· < P) (fun p => p ^ 4 / 240)).symm
  have hcard_s : slo.card + shi.card = k := by
    rw [← hcard]
    exact s.card_filter_add_card_filter_not (· < P)
  have hsplit_low : ∑ p ∈ low, p ^ 4 / 240 =
      (∑ p ∈ slo, p ^ 4 / 240) + ∑ p ∈ low \ slo, p ^ 4 / 240 := by
    rw [add_comm]
    exact (Finset.sum_sdiff hsub).symm
  have hcard_diff : (low \ slo).card = shi.card := by
    rw [Finset.card_sdiff_of_subset hsub, hlow_card]
    omega
  have hle_low : ∑ p ∈ low \ slo, p ^ 4 / 240 ≤ (low \ slo).card * (P ^ 4 / 240) := by
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hm
    have hlt : p < P := mem_range.mp (mem_filter.mp (mem_sdiff.mp hm).1).1
    exact Nat.div_le_div_right (Nat.pow_le_pow_left hlt.le 4)
  have hge_hi : shi.card * (P ^ 4 / 240) ≤ ∑ p ∈ shi, p ^ 4 / 240 := by
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hm
    have hge : P ≤ p := Nat.le_of_not_lt (mem_filter.mp hm).2
    exact Nat.div_le_div_right (Nat.pow_le_pow_left hge 4)
  rw [hcard_diff] at hle_low
  omega

open Classical in
private theorem group_row_gap_eq
    {K nprimes maxP guard : ℕ} {steps : List Shape} {x : ℕ × ℕ × ℕ}
    (hK : K ≤ 51) (hguard : 0 < guard)
    (hvalid : validChain [(guard, 0)] steps = true)
    (hcompat : compatible K baseFn 1 (dsUsed.take nprimes) steps = true)
    (hcomp : ∀ p : ℕ, 5 < p → p ≤ maxP → p.Prime → p ∈ primesUsed.take nprimes)
    (hkK : x.1 ≤ K) (hlo : x.2.1 = baseFn x.1) (hle : x.2.1 ≤ x.2.2)
    (hcap : x.2.2 - x.2.1 < 4294967295)
    (hpres : x.1 < (terminal [(guard, 0)] steps).length)
    (hslot : (slot (terminal [(guard, 0)] steps) x.1).1 = x.2.2 - x.2.1)
    (hmaxw : x.2.2 - 1 - baseFn (x.1 - 1) < (maxP + 1) ^ 4 / 240) :
    ((Finset.Ico x.2.1 x.2.2).filter (fun q =>
      ¬ ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
        (∑ p ∈ s, p ^ 4 / 240) = q)).card =
      (x.2.2 - x.2.1) - ones (x.2.2 - x.2.1) (field (finalRow steps) x.1) := by
  have hacc := output_accurate guard hguard steps hvalid
  have hraw := all_raw K baseFn rfl (dsUsed.take nprimes) steps hcompat x.1 hkK
  let ps := primesUsed.take nprimes
  have hps_nodup : ps.Nodup := primesUsed_nodup.sublist (List.take_sublist _ _)
  have hps_spec : ∀ p ∈ ps, p.Prime ∧ 5 < p := fun p hp =>
    primesUsed_spec p (List.mem_of_mem_take hp)
  let w := field (finalRow steps) x.1
  have hfit : w < 2 ^ (x.2.2 - x.2.1) := by
    have hb := hacc.bound x.1 hpres
    rwa [hslot] at hb
  have hiff : ∀ q ∈ Finset.Ico x.2.1 x.2.2,
      (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
        (∑ p ∈ s, p ^ 4 / 240) = q) ↔ w.testBit (q - x.2.1) = true := by
    intro q hq
    obtain ⟨hqlo, hqhi⟩ := mem_Ico.mp hq
    have hi : q - x.2.1 < (slot (terminal [(guard, 0)] steps) x.1).1 := by omega
    have hbit : (whole (dsUsed.take nprimes).reverse x.1).testBit q = w.testBit (q - x.2.1) := by
      have h1 := hacc.bits x.1 (q - x.2.1) hpres hi
      rw [hraw, Nat.testBit_shiftLeft, ← hlo, decide_eq_true hqlo, Bool.true_and]
      exact h1.symm
    have hmap : (dsUsed.take nprimes).reverse = ps.reverse.map (fun p => p ^ 4 / 240) := by
      simp [dsUsed, ps, List.map_take, List.map_reverse]
    have hrow : (rows q ps.reverse x.1).testBit q = (whole (dsUsed.take nprimes).reverse x.1).testBit q := by
      rw [hmap]
      exact rows_whole q ps.reverse x.1 q le_rfl
    rw [← hbit, ← hrow, row_spec q ps.reverse (List.nodup_reverse.mpr hps_nodup) x.1 q le_rfl]
    simp only [List.toFinset_reverse]
    constructor
    · rintro ⟨s, hsp, hsc, hss⟩
      refine ⟨s, ?_, hsc, hss⟩
      intro p hps
      have hpp := hsp p hps
      have hother : baseFn (x.1 - 1) ≤ ∑ a ∈ s.erase p, a ^ 4 / 240 := by
        apply min_weight_ge (by omega)
        · intro a ha; exact hsp a (mem_of_mem_erase ha)
        · rw [card_erase_of_mem hps, hsc]
      have hsum_er := sum_erase_add s (fun a : ℕ => a ^ 4 / 240) hps
      change (∑ a ∈ s.erase p, a ^ 4 / 240) + p ^ 4 / 240 = ∑ a ∈ s, a ^ 4 / 240 at hsum_er
      have hp_w : p ^ 4 / 240 < (maxP + 1) ^ 4 / 240 := by omega
      have hplim : p ≤ maxP := by
        by_contra! hgt
        have : (maxP + 1) ^ 4 / 240 ≤ p ^ 4 / 240 := Nat.div_le_div_right (Nat.pow_le_pow_left hgt 4)
        omega
      exact List.mem_toFinset.mpr (hcomp p hpp.2 hplim hpp.1)
    · rintro ⟨s, hsub, hsc, hss⟩
      exact ⟨s, fun p hp => hps_spec p (List.mem_toFinset.mp (hsub hp)), hsc, hss⟩
  have hrep : ((Finset.Ico x.2.1 x.2.2).filter (fun q =>
      ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
        (∑ p ∈ s, p ^ 4 / 240) = q)).card = w.bitIndices.toFinset.card := by
    apply card_bij (fun q _ => q - x.2.1)
    · intro q hq
      obtain ⟨hqI, hrepq⟩ := mem_filter.mp hq
      rw [List.mem_toFinset, Nat.mem_bitIndices]
      exact (hiff q hqI).mp hrepq
    · intro q1 hq1 q2 hq2 heq
      have h1 := (mem_Ico.mp (mem_filter.mp hq1).1).1
      have h2 := (mem_Ico.mp (mem_filter.mp hq2).1).1
      omega
    · intro i hi
      rw [List.mem_toFinset, Nat.mem_bitIndices] at hi
      have hilt : i < x.2.2 - x.2.1 := by
        by_contra! hge
        have hlt2 : w < 2 ^ i := lt_of_lt_of_le hfit (Nat.pow_le_pow_right (by decide) hge)
        rw [Nat.testBit_lt_two_pow hlt2] at hi
        exact Bool.false_ne_true hi
      refine ⟨x.2.1 + i, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      exact (hiff (x.2.1 + i) (mem_Ico.mpr ⟨by omega, by omega⟩)).mpr (by simpa using hi)
  rw [List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := w)),
    ← ones_eq (x.2.2 - x.2.1) w hfit hcap] at hrep
  have hsum := (Finset.Ico x.2.1 x.2.2).card_filter_add_card_filter_not
    (fun q => ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
      (∑ p ∈ s, p ^ 4 / 240) = q)
  rw [Nat.card_Ico, hrep] at hsum
  clear hfit hrep hacc hraw hiff
  change ones (x.2.2 - x.2.1) (field (finalRow steps) x.1) + _ = x.2.2 - x.2.1 at hsum
  omega


private def guardVal1 : ℕ := 72209984

set_option maxRecDepth 25000 in
private def stepsData1 : List Shape := [
  [(59929596,0), (72209984,0)],
  [(46334621,0), (59929647,51), (72209984,0)],
  [(32278896,0), (46334730,109), (59929705,58), (72209984,0)],
  [(15779244,0), (32279234,338), (46335017,287), (59929934,229), (72209984,0)],
  [(35631,0), (15779777,533), (32279716,482), (46335441,424), (59930129,195), (72209984,0)],
  [(0,0), (36787,1156), (15780882,1105), (32280763,1047), (46336259,818), (59930752,623), (72209984,0)],
  [(0,0), (0,2937), (39673,2886), (15783710,2828), (32283362,2599), (46338663,2404), (59932533,1781), (72209984,0)],
  [(0,0), (0,3838), (0,3787), (43402,3729), (15787210,3500), (32286667,3305), (46341345,2682), (59933434,901), (72209984,0)],
  [(0,0), (0,7799), (0,7748), (0,7690), (50863,7461), (15794476,7266), (32293310,6643), (46346207,4862), (59937395,3961), (72209984,0)],
  [(0,0), (0,11764), (0,11713), (0,11655), (0,11426), (62094,11231), (15805084,10608), (32302137,8827), (46354133,7926), (59941360,3965), (72209984,0)],
  [(0,0), (0,14235), (0,14184), (0,14126), (0,13897), (0,13702), (75173,13079), (15816382,11298), (32312534,10397), (46360569,6436), (59943831,2471), (72209984,0)],
  [(0,0), (0,20322), (0,20271), (0,20213), (0,19984), (0,19789), (0,19166), (92558,17385), (15832866,16484), (32325057,12523), (46369127,8558), (59949918,6087), (72209984,0)],
  [(0,0), (0,32867), (0,32816), (0,32758), (0,32529), (0,32334), (0,31711), (0,29930), (121587,29029), (15857934,25068), (32346160,21103), (46387759,18632), (59962463,12545), (72209984,0)],
  [(0,0), (0,50479), (0,50428), (0,50370), (0,50141), (0,49946), (0,49323), (0,47542), (0,46641), (164267,42680), (15896649,38715), (32382404,36244), (46417916,30157), (59980075,17612), (72209984,0)],
  [(0,0), (0,57681), (0,57630), (0,57572), (0,57343), (0,57148), (0,56525), (0,54744), (0,53843), (0,49882), (210184,45917), (15940095,43446), (32419763,37359), (46442730,24814), (59987277,7202), (72209984,0)],
  [(0,0), (0,83953), (0,83902), (0,83844), (0,83615), (0,83420), (0,82797), (0,81016), (0,80115), (0,76154), (0,72189), (279902,69718), (16003726,63631), (32470849,51086), (46476204,33474), (60013549,26272), (72209984,0)],
  [(0,0), (0,105872), (0,105821), (0,105763), (0,105534), (0,105339), (0,104716), (0,102935), (0,102034), (0,98073), (0,94108), (0,91637), (365452,85550), (16076731,73005), (32526242,55393), (46524395,48191), (60035468,21919), (72209984,0)],
  [(0,0), (0,118316), (0,118265), (0,118207), (0,117978), (0,117783), (0,117160), (0,115379), (0,114478), (0,110517), (0,106552), (0,104081), (0,97994), (450901,85449), (16144568,67837), (32586877,60635), (46558758,34363), (60047912,12444), (72209984,0)],
  [(0,0), (0,162282), (0,162231), (0,162173), (0,161944), (0,161749), (0,161126), (0,159345), (0,158444), (0,154483), (0,150518), (0,148047), (0,141960), (0,129415), (562704,111803), (16249169,104601), (32665206,78329), (46615168,56410), (60091878,43966), (72209984,0)],
  [(0,0), (0,197733), (0,197682), (0,197624), (0,197395), (0,197200), (0,196577), (0,194796), (0,193895), (0,189934), (0,185969), (0,183498), (0,177411), (0,164866), (0,147254), (702756,140052), (16362949,113780), (32757067,91861), (46694585,79417), (60127329,35451), (72209984,0)],
  [(0,0), (0,261416), (0,261365), (0,261307), (0,261078), (0,260883), (0,260260), (0,258479), (0,257578), (0,253617), (0,249652), (0,247181), (0,241094), (0,228549), (0,210937), (0,203735), (880219,177463), (16518493,155544), (32900167,143100), (46793719,99134), (60191012,63683), (72209984,0)],
  [(0,0), (0,368862), (0,368811), (0,368753), (0,368524), (0,368329), (0,367706), (0,365925), (0,365024), (0,361063), (0,357098), (0,354627), (0,348540), (0,335995), (0,318383), (0,311181), (0,284909), (1143209,262990), (16769039,250546), (33106747,206580), (46964848,171129), (60298458,107446), (72209984,0)],
  [(0,0), (0,433575), (0,433524), (0,433466), (0,433237), (0,433042), (0,432419), (0,430638), (0,429737), (0,425776), (0,421811), (0,419340), (0,413253), (0,400708), (0,383096), (0,375894), (0,349622), (0,327703), (1458468,315259), (17040332,271293), (33342589,235842), (47137007,172159), (60363171,64713), (72209984,0)],
  [(0,0), (0,468952), (0,468901), (0,468843), (0,468614), (0,468419), (0,467796), (0,466015), (0,465114), (0,461153), (0,457188), (0,454717), (0,448630), (0,436085), (0,418473), (0,411271), (0,384999), (0,363080), (0,350636), (1765138,306670), (17311551,271219), (33550125,207536), (47237097,100090), (60398548,35377), (72209984,0)],
  [(0,0), (0,546155), (0,546104), (0,546046), (0,545817), (0,545622), (0,544999), (0,543218), (0,542317), (0,538356), (0,534391), (0,531920), (0,525833), (0,513288), (0,495676), (0,488474), (0,462202), (0,440283), (0,427839), (0,383873), (2113560,348422), (17596290,284739), (33727418,177293), (47349677,112580), (60475751,77203), (72209984,0)],
  [(0,0), (0,588149), (0,588098), (0,588040), (0,587811), (0,587616), (0,586993), (0,585212), (0,584311), (0,580350), (0,576385), (0,573914), (0,567827), (0,555282), (0,537670), (0,530468), (0,504196), (0,482277), (0,469833), (0,425867), (0,390416), (2440293,326733), (17815577,219287), (33881992,154574), (47468874,119197), (60517745,41994), (72209984,0)],
  [(0,0), (0,679354), (0,679303), (0,679245), (0,679016), (0,678821), (0,678198), (0,676417), (0,675516), (0,671555), (0,667590), (0,665119), (0,659032), (0,646487), (0,628875), (0,621673), (0,595401), (0,573482), (0,561038), (0,517072), (0,481621), (0,417938), (2750785,310492), (18061356,245779), (34092394,210402), (47602073,133199), (60608950,91205), (72209984,0)],
  [(0,0), (0,1083926), (0,1083875), (0,1083817), (0,1083588), (0,1083393), (0,1082770), (0,1080989), (0,1080088), (0,1076127), (0,1072162), (0,1069691), (0,1063604), (0,1051059), (0,1033447), (0,1026245), (0,999973), (0,978054), (0,965610), (0,921644), (0,886193), (0,822510), (0,715064), (3401136,650351), (18676330,614974), (34630165,537771), (48097850,495777), (61013522,404572), (72209984,0)],
  [(0,0), (0,1227073), (0,1227022), (0,1226964), (0,1226735), (0,1226540), (0,1225917), (0,1224136), (0,1223235), (0,1219274), (0,1215309), (0,1212838), (0,1206751), (0,1194206), (0,1176594), (0,1169392), (0,1143120), (0,1121201), (0,1108757), (0,1064791), (0,1029340), (0,965657), (0,858211), (0,793498), (4159257,758121), (19357248,680918), (35269089,638924), (48645569,547719), (61156669,143147), (72209984,0)],
  [(0,0), (0,1467804), (0,1467753), (0,1467695), (0,1467466), (0,1467271), (0,1466648), (0,1464867), (0,1463966), (0,1460005), (0,1456040), (0,1453569), (0,1447482), (0,1434937), (0,1417325), (0,1410123), (0,1383851), (0,1361932), (0,1349488), (0,1305522), (0,1270071), (0,1206388), (0,1098942), (0,1034229), (0,998852), (5080906,921649), (20236903,879655), (36057539,788450), (49029447,383878), (61397400,240731), (72209984,0)],
  [(0,0), (0,1555411), (0,1555360), (0,1555302), (0,1555073), (0,1554878), (0,1554255), (0,1552474), (0,1551573), (0,1547612), (0,1543647), (0,1541176), (0,1535089), (0,1522544), (0,1504932), (0,1497730), (0,1471458), (0,1449539), (0,1437095), (0,1393129), (0,1357678), (0,1293995), (0,1186549), (0,1121836), (0,1086459), (0,1009256), (6048168,967262), (21112960,876057), (36529024,471485), (49357785,328338), (61485007,87607), (72209984,0)],
  [(0,0), (0,2053675), (0,2053624), (0,2053566), (0,2053337), (0,2053142), (0,2052519), (0,2050738), (0,2049837), (0,2045876), (0,2041911), (0,2039440), (0,2033353), (0,2020808), (0,2003196), (0,1995994), (0,1969722), (0,1947803), (0,1935359), (0,1891393), (0,1855942), (0,1792259), (0,1684813), (0,1620100), (0,1584723), (0,1507520), (0,1465526), (7422489,1374321), (22082709,969749), (37355626,826602), (49943656,585871), (61983271,498264), (72209984,0)],
  [(0,0), (0,2166180), (0,2166129), (0,2166071), (0,2165842), (0,2165647), (0,2165024), (0,2163243), (0,2162342), (0,2158381), (0,2154416), (0,2151945), (0,2145858), (0,2133313), (0,2115701), (0,2108499), (0,2082227), (0,2060308), (0,2047864), (0,2003898), (0,1968447), (0,1904764), (0,1797318), (0,1732605), (0,1697228), (0,1620025), (0,1578031), (0,1486826), (8504743,1082254), (23021816,939107), (38054002,698376), (50554425,610769), (62095776,112505), (72209984,0)],
  [(0,0), (0,2531545), (0,2531494), (0,2531436), (0,2531207), (0,2531012), (0,2530389), (0,2528608), (0,2527707), (0,2523746), (0,2519781), (0,2517310), (0,2511223), (0,2498678), (0,2481066), (0,2473864), (0,2447592), (0,2425673), (0,2413229), (0,2369263), (0,2333812), (0,2270129), (0,2162683), (0,2097970), (0,2062593), (0,1985390), (0,1943396), (0,1852191), (0,1447619), (9809215,1304472), (24085557,1063741), (39030136,976134), (51032295,477870), (62461141,365365), (72209984,0)],
  [(0,0), (0,2941289), (0,2941238), (0,2941180), (0,2940951), (0,2940756), (0,2940133), (0,2938352), (0,2937451), (0,2933490), (0,2929525), (0,2927054), (0,2920967), (0,2908422), (0,2890810), (0,2883608), (0,2857336), (0,2835417), (0,2822973), (0,2779007), (0,2743556), (0,2679873), (0,2572427), (0,2507714), (0,2472337), (0,2395134), (0,2353140), (0,2261935), (0,1857363), (0,1714216), (11282700,1473485), (25471435,1385878), (39917750,887614), (51807404,775109), (62870885,409744), (72209984,0)],
  [(0,0), (0,3240808), (0,3240757), (0,3240699), (0,3240470), (0,3240275), (0,3239652), (0,3237871), (0,3236970), (0,3233009), (0,3229044), (0,3226573), (0,3220486), (0,3207941), (0,3190329), (0,3183127), (0,3156855), (0,3134936), (0,3122492), (0,3078526), (0,3043075), (0,2979392), (0,2871946), (0,2807233), (0,2771856), (0,2694653), (0,2652659), (0,2561454), (0,2156882), (0,2013735), (467674,1773004), (12968097,1685397), (26658568,1187133), (40992378,1074628), (52516667,709263), (63170404,299519), (72209984,0)],
  [(0,0), (0,3732261), (0,3732210), (0,3732152), (0,3731923), (0,3731728), (0,3731105), (0,3729324), (0,3728423), (0,3724462), (0,3720497), (0,3718026), (0,3711939), (0,3699394), (0,3681782), (0,3674580), (0,3648308), (0,3626389), (0,3613945), (0,3569979), (0,3534528), (0,3470845), (0,3363399), (0,3298686), (0,3263309), (0,3186106), (0,3144112), (0,3052907), (0,2648335), (0,2505188), (0,2264457), (2644524,2176850), (14646683,1678586), (28224649,1566081), (42193094,1200716), (53307639,790972), (63661857,491453), (72209984,0)],
  [(0,0), (0,4277597), (0,4277546), (0,4277488), (0,4277259), (0,4277064), (0,4276441), (0,4274660), (0,4273759), (0,4269798), (0,4265833), (0,4263362), (0,4257275), (0,4244730), (0,4227118), (0,4219916), (0,4193644), (0,4171725), (0,4159281), (0,4115315), (0,4079864), (0,4016181), (0,3908735), (0,3844022), (0,3808645), (0,3731442), (0,3689448), (0,3598243), (0,3193671), (0,3050524), (0,2809793), (0,2722186), (4868446,2223922), (16758100,2111417), (29970701,1746052), (43529402,1336308), (54344428,1036789), (64207193,545336), (72209984,0)],
  [(0,0), (0,4472003), (0,4471952), (0,4471894), (0,4471665), (0,4471470), (0,4470847), (0,4469066), (0,4468165), (0,4464204), (0,4460239), (0,4457768), (0,4451681), (0,4439136), (0,4421524), (0,4414322), (0,4388050), (0,4366131), (0,4353687), (0,4309721), (0,4274270), (0,4210587), (0,4103141), (0,4038428), (0,4003051), (0,3925848), (0,3883854), (0,3792649), (0,3388077), (0,3244930), (0,3004199), (0,2916592), (0,2418328), (7174269,2305823), (18698558,1940458), (31501415,1530714), (44760597,1231195), (55084170,739742), (64401599,194406), (72209984,0)],
  [(0,0), (0,5545254), (0,5545203), (0,5545145), (0,5544916), (0,5544721), (0,5544098), (0,5542317), (0,5541416), (0,5537455), (0,5533490), (0,5531019), (0,5524932), (0,5512387), (0,5494775), (0,5487573), (0,5461301), (0,5439382), (0,5426938), (0,5382972), (0,5347521), (0,5283838), (0,5176392), (0,5111679), (0,5076302), (0,4999099), (0,4957105), (0,4865900), (0,4461328), (0,4318181), (0,4077450), (0,3989843), (0,3491579), (0,3379074), (10187978,3013709), (21302523,2603965), (33805861,2304446), (46573590,1812993), (56351827,1267657), (65474850,1073251), (72209984,0)],
  [(0,0), (0,5781190), (0,5781139), (0,5781081), (0,5780852), (0,5780657), (0,5780034), (0,5778253), (0,5777352), (0,5773391), (0,5769426), (0,5766955), (0,5760868), (0,5748323), (0,5730711), (0,5723509), (0,5697237), (0,5675318), (0,5662874), (0,5618908), (0,5583457), (0,5519774), (0,5412328), (0,5347615), (0,5312238), (0,5235035), (0,5193041), (0,5101836), (0,4697264), (0,4554117), (0,4313386), (0,4225779), (0,3727515), (0,3615010), (0,3249645), (13027879,2839901), (23842905,2540382), (35854790,2048929), (48077183,1503593), (57661014,1309187), (65710786,235936), (72209984,0)],
  [(0,0), (0,6275567), (0,6275516), (0,6275458), (0,6275229), (0,6275034), (0,6274411), (0,6272630), (0,6271729), (0,6267768), (0,6263803), (0,6261332), (0,6255245), (0,6242700), (0,6225088), (0,6217886), (0,6191614), (0,6169695), (0,6157251), (0,6113285), (0,6077834), (0,6014151), (0,5906705), (0,5841992), (0,5806615), (0,5729412), (0,5687418), (0,5596213), (0,5191641), (0,5048494), (0,4807763), (0,4720156), (0,4221892), (0,4109387), (0,3744022), (2765431,3334278), (16062638,3034759), (26386211,2543306), (37852760,1997970), (49880747,1803564), (58391327,730313), (66205163,494377), (72209984,0)],
  [(0,0), (0,6534320), (0,6534269), (0,6534211), (0,6533982), (0,6533787), (0,6533164), (0,6531383), (0,6530482), (0,6526521), (0,6522556), (0,6520085), (0,6513998), (0,6501453), (0,6483841), (0,6476639), (0,6450367), (0,6428448), (0,6416004), (0,6372038), (0,6336587), (0,6272904), (0,6165458), (0,6100745), (0,6065368), (0,5988165), (0,5946171), (0,5854966), (0,5450394), (0,5307247), (0,5066516), (0,4978909), (0,4480645), (0,4368140), (0,4002775), (0,3593031), (6058943,3293512), (18864697,2802059), (28642934,2256723), (39915077,2062317), (50869813,989066), (59144457,753130), (66463916,258753), (72209984,0)],
  [(0,0), (0,8258821), (0,8258770), (0,8258712), (0,8258483), (0,8258288), (0,8257665), (0,8255884), (0,8254983), (0,8251022), (0,8247057), (0,8244586), (0,8238499), (0,8225954), (0,8208342), (0,8201140), (0,8174868), (0,8152949), (0,8140505), (0,8096539), (0,8061088), (0,7997405), (0,7889959), (0,7825246), (0,7789869), (0,7712666), (0,7670672), (0,7579467), (0,7174895), (0,7031748), (0,6791017), (0,6703410), (0,6205146), (0,6092641), (0,5727276), (0,5317532), (0,5018013), (10585503,4526560), (22845921,3981224), (32429752,3786818), (42628644,2713567), (53347444,2477631), (61127711,1983254), (68188417,1724501), (72209984,0)],
  [(0,0), (0,10304046), (0,10303995), (0,10303937), (0,10303708), (0,10303513), (0,10302890), (0,10301109), (0,10300208), (0,10296247), (0,10292282), (0,10289811), (0,10283724), (0,10271179), (0,10253567), (0,10246365), (0,10220093), (0,10198174), (0,10185730), (0,10141764), (0,10106313), (0,10042630), (0,9935184), (0,9870471), (0,9835094), (0,9757891), (0,9715897), (0,9624692), (0,9220120), (0,9076973), (0,8836242), (0,8748635), (0,8250371), (0,8137866), (0,7772501), (0,7362757), (0,7063238), (2712599,6571785), (16611952,6026449), (28677964,5832043), (37188544,4758792), (47151500,4522856), (57375923,4028479), (64897437,3769726), (70233642,2045225), (72209984,0)],
  [(0,0), (0,11063481), (0,11063430), (0,11063372), (0,11063143), (0,11062948), (0,11062325), (0,11060544), (0,11059643), (0,11055682), (0,11051717), (0,11049246), (0,11043159), (0,11030614), (0,11013002), (0,11005800), (0,10979528), (0,10957609), (0,10945165), (0,10901199), (0,10865748), (0,10802065), (0,10694619), (0,10629906), (0,10594529), (0,10517326), (0,10475332), (0,10384127), (0,9979555), (0,9836408), (0,9595677), (0,9508070), (0,9009806), (0,8897301), (0,8531936), (0,8122192), (0,7822673), (0,7331220), (9498483,6785884), (23203430,6591478), (34196191,5518227), (42470835,5282291), (51939414,4787914), (61905084,4529161), (67702097,2804660), (70993077,759435), (72209984,0)],
  [(0,0), (0,11458567), (0,11458516), (0,11458458), (0,11458229), (0,11458034), (0,11457411), (0,11455630), (0,11454729), (0,11450768), (0,11446803), (0,11444332), (0,11438245), (0,11425700), (0,11408088), (0,11400886), (0,11374614), (0,11352695), (0,11340251), (0,11296285), (0,11260834), (0,11197151), (0,11089705), (0,11024992), (0,10989615), (0,10912412), (0,10870418), (0,10779213), (0,10374641), (0,10231494), (0,9990763), (0,9903156), (0,9404892), (0,9292387), (0,8927022), (0,8517278), (0,8217759), (0,7726306), (1022266,7180970), (16485047,6986564), (29116743,5913313), (39873568,5677377), (47653835,5183000), (56863661,4924247), (65104830,3199746), (68856618,1154521), (71388163,395086), (72209984,0)],
  [(0,0), (0,12280388), (0,12280337), (0,12280279), (0,12280050), (0,12279855), (0,12279232), (0,12277451), (0,12276550), (0,12272589), (0,12268624), (0,12266153), (0,12260066), (0,12247521), (0,12229909), (0,12222707), (0,12196435), (0,12174516), (0,12162072), (0,12118106), (0,12082655), (0,12018972), (0,11911526), (0,11846813), (0,11811436), (0,11734233), (0,11692239), (0,11601034), (0,11196462), (0,11053315), (0,10812584), (0,10724977), (0,10226713), (0,10114208), (0,9748843), (0,9339099), (0,9039580), (0,8548127), (0,8002791), (8830651,7808385), (23220181,6735134), (35615941,6499198), (45878389,6004821), (53399903,5746068), (60885228,4021567), (67081172,1976342), (70073525,1216907), (72209984,821821)],
  [(0,0), (0,13595026), (0,13594975), (0,13594917), (0,13594688), (0,13594493), (0,13593870), (0,13592089), (0,13591188), (0,13587227), (0,13583262), (0,13580791), (0,13574704), (0,13562159), (0,13544547), (0,13537345), (0,13511073), (0,13489154), (0,13476710), (0,13432744), (0,13397293), (0,13333610), (0,13226164), (0,13161451), (0,13126074), (0,13048871), (0,13006877), (0,12915672), (0,12511100), (0,12367953), (0,12127222), (0,12039615), (0,11541351), (0,11428846), (0,11063481), (0,10653737), (0,10354218), (0,9862765), (0,9317429), (608544,9123023), (16880423,8049772), (31034017,7813836), (42935400,7319459), (52939095,7060706), (58736108,5336205), (64176208,3290980), (69612717,2531545), (72209984,2136459)],
  [(0,0), (0,14055834), (0,14055783), (0,14055725), (0,14055496), (0,14055301), (0,14054678), (0,14052897), (0,14051996), (0,14048035), (0,14044070), (0,14041599), (0,14035512), (0,14022967), (0,14005355), (0,13998153), (0,13971881), (0,13949962), (0,13937518), (0,13893552), (0,13858101), (0,13794418), (0,13686972), (0,13622259), (0,13586882), (0,13509679), (0,13467685), (0,13376480), (0,12971908), (0,12828761), (0,12588030), (0,12500423), (0,12002159), (0,11889654), (0,11524289), (0,11114545), (0,10815026), (0,10323573), (0,9778237), (0,9583831), (9119124,8510580), (25155067,8274644), (38814284,7780267), (50456914,7521514), (58736108,5797013), (61832052,3751788), (67168561,2992353), (72209984,2597267)],
  [(0,0), (0,16538015), (0,16537964), (0,16537906), (0,16537677), (0,16537482), (0,16536859), (0,16535078), (0,16534177), (0,16530216), (0,16526251), (0,16523780), (0,16517693), (0,16505148), (0,16487536), (0,16480334), (0,16454062), (0,16432143), (0,16419699), (0,16375733), (0,16340282), (0,16276599), (0,16169153), (0,16104440), (0,16069063), (0,15991860), (0,15949866), (0,15858661), (0,15454089), (0,15310942), (0,15070211), (0,14982604), (0,14484340), (0,14371835), (0,14006470), (0,13596726), (0,13297207), (0,12805754), (0,12260418), (0,12066012), (3183897,10992761), (19875949,10756825), (35417515,10262448), (48817979,10003695), (58736108,8279194), (61832052,6233969), (67168561,5474534), (72209984,5079448)],
  [(0,0), (0,18176950), (0,18176899), (0,18176841), (0,18176612), (0,18176417), (0,18175794), (0,18174013), (0,18173112), (0,18169151), (0,18165186), (0,18162715), (0,18156628), (0,18144083), (0,18126471), (0,18119269), (0,18092997), (0,18071078), (0,18058634), (0,18014668), (0,17979217), (0,17915534), (0,17808088), (0,17743375), (0,17707998), (0,17630795), (0,17588801), (0,17497596), (0,17093024), (0,16949877), (0,16709146), (0,16621539), (0,16123275), (0,16010770), (0,15645405), (0,15235661), (0,14936142), (0,14444689), (0,13899353), (0,13704947), (0,12631696), (15579657,12395760), (31777332,11901383), (47060145,11642630), (58736108,9918129), (61832052,7872904), (67168561,7113469), (72209984,6718383)],
  [(0,0), (0,19934784), (0,19934733), (0,19934675), (0,19934446), (0,19934251), (0,19933628), (0,19931847), (0,19930946), (0,19926985), (0,19923020), (0,19920549), (0,19914462), (0,19901917), (0,19884305), (0,19877103), (0,19850831), (0,19828912), (0,19816468), (0,19772502), (0,19737051), (0,19673368), (0,19565922), (0,19501209), (0,19465832), (0,19388629), (0,19346635), (0,19255430), (0,18850858), (0,18707711), (0,18466980), (0,18379373), (0,17881109), (0,17768604), (0,17403239), (0,16993495), (0,16693976), (0,16202523), (0,15657187), (0,15462781), (0,14389530), (10983870,14153594), (29238874,13659217), (45177796,13400464), (58736108,11675963), (61832052,9630738), (67168561,8871303), (72209984,8476217)],
  [(0,0), (0,21817133), (0,21817082), (0,21817024), (0,21816795), (0,21816600), (0,21815977), (0,21814196), (0,21813295), (0,21809334), (0,21805369), (0,21802898), (0,21796811), (0,21784266), (0,21766654), (0,21759452), (0,21733180), (0,21711261), (0,21698817), (0,21654851), (0,21619400), (0,21555717), (0,21448271), (0,21383558), (0,21348181), (0,21270978), (0,21228984), (0,21137779), (0,20733207), (0,20590060), (0,20349329), (0,20261722), (0,19763458), (0,19650953), (0,19285588), (0,18875844), (0,18576325), (0,18084872), (0,17539536), (0,17345130), (0,16271879), (6822515,16035943), (26525436,15541566), (44521687,15282813), (58736108,13558312), (61832052,11513087), (67168561,10753652), (72209984,10358566)],
  [(0,0), (0,22473242), (0,22473191), (0,22473133), (0,22472904), (0,22472709), (0,22472086), (0,22470305), (0,22469404), (0,22465443), (0,22461478), (0,22459007), (0,22452920), (0,22440375), (0,22422763), (0,22415561), (0,22389289), (0,22367370), (0,22354926), (0,22310960), (0,22275509), (0,22211826), (0,22104380), (0,22039667), (0,22004290), (0,21927087), (0,21885093), (0,21793888), (0,21389316), (0,21246169), (0,21005438), (0,20917831), (0,20419567), (0,20307062), (0,19941697), (0,19531953), (0,19232434), (0,18740981), (0,18195645), (0,18001239), (0,16927988), (2569734,16692052), (23020190,16197675), (42464358,15938922), (58736108,14214421), (61832052,12169196), (67168561,11409761), (72209984,11014675)],
  [(0,0), (0,24530571), (0,24530520), (0,24530462), (0,24530233), (0,24530038), (0,24529415), (0,24527634), (0,24526733), (0,24522772), (0,24518807), (0,24516336), (0,24510249), (0,24497704), (0,24480092), (0,24472890), (0,24446618), (0,24424699), (0,24412255), (0,24368289), (0,24332838), (0,24269155), (0,24161709), (0,24096996), (0,24061619), (0,23984416), (0,23942422), (0,23851217), (0,23446645), (0,23303498), (0,23062767), (0,22975160), (0,22476896), (0,22364391), (0,21999026), (0,21589282), (0,21289763), (0,20798310), (0,20252974), (0,20058568), (0,18985317), (0,18749381), (20824738,18255004), (41016441,17996251), (58736108,16271750), (61832052,14226525), (67168561,13467090), (72209984,13072004)],
  [(0,0), (0,25978488), (0,25978437), (0,25978379), (0,25978150), (0,25977955), (0,25977332), (0,25975551), (0,25974650), (0,25970689), (0,25966724), (0,25964253), (0,25958166), (0,25945621), (0,25928009), (0,25920807), (0,25894535), (0,25872616), (0,25860172), (0,25816206), (0,25780755), (0,25717072), (0,25609626), (0,25544913), (0,25509536), (0,25432333), (0,25390339), (0,25299134), (0,24894562), (0,24751415), (0,24510684), (0,24423077), (0,23924813), (0,23812308), (0,23446943), (0,23037199), (0,22737680), (0,22246227), (0,21700891), (0,21506485), (0,20433234), (0,20197298), (16094691,19702921), (40268906,19444168), (58736108,17719667), (61832052,15674442), (67168561,14915007), (72209984,14519921)],
  [(0,0), (0,26726023), (0,26725972), (0,26725914), (0,26725685), (0,26725490), (0,26724867), (0,26723086), (0,26722185), (0,26718224), (0,26714259), (0,26711788), (0,26705701), (0,26693156), (0,26675544), (0,26668342), (0,26642070), (0,26620151), (0,26607707), (0,26563741), (0,26528290), (0,26464607), (0,26357161), (0,26292448), (0,26257071), (0,26179868), (0,26137874), (0,26046669), (0,25642097), (0,25498950), (0,25258219), (0,25170612), (0,24672348), (0,24559843), (0,24194478), (0,23784734), (0,23485215), (0,22993762), (0,22448426), (0,22254020), (0,21180769), (0,20944833), (5808749,20450456), (36286394,20191703), (58736108,18467202), (61832052,16421977), (67168561,15662542), (72209984,15267456)],
  [(0,0), (0,30708535), (0,30708484), (0,30708426), (0,30708197), (0,30708002), (0,30707379), (0,30705598), (0,30704697), (0,30700736), (0,30696771), (0,30694300), (0,30688213), (0,30675668), (0,30658056), (0,30650854), (0,30624582), (0,30602663), (0,30590219), (0,30546253), (0,30510802), (0,30447119), (0,30339673), (0,30274960), (0,30239583), (0,30162380), (0,30120386), (0,30029181), (0,29624609), (0,29481462), (0,29240731), (0,29153124), (0,28654860), (0,28542355), (0,28176990), (0,27767246), (0,27467727), (0,26976274), (0,26430938), (0,26236532), (0,25163281), (0,24927345), (0,24432968), (29982964,24174215), (58736108,22449714), (61832052,20404489), (67168561,19645054), (72209984,19249968)],
  [(0,0), (0,37011965), (0,37011914), (0,37011856), (0,37011627), (0,37011432), (0,37010809), (0,37009028), (0,37008127), (0,37004166), (0,37000201), (0,36997730), (0,36991643), (0,36979098), (0,36961486), (0,36954284), (0,36928012), (0,36906093), (0,36893649), (0,36849683), (0,36814232), (0,36750549), (0,36643103), (0,36578390), (0,36543013), (0,36465810), (0,36423816), (0,36332611), (0,35928039), (0,35784892), (0,35544161), (0,35456554), (0,34958290), (0,34845785), (0,34480420), (0,34070676), (0,33771157), (0,33279704), (0,32734368), (0,32539962), (0,31466711), (0,31230775), (0,30736398), (28015973,30477645), (58736108,28753144), (61832052,26707919), (67168561,25948484), (72209984,25553398)],
  [(0,0), (0,38978956), (0,38978905), (0,38978847), (0,38978618), (0,38978423), (0,38977800), (0,38976019), (0,38975118), (0,38971157), (0,38967192), (0,38964721), (0,38958634), (0,38946089), (0,38928477), (0,38921275), (0,38895003), (0,38873084), (0,38860640), (0,38816674), (0,38781223), (0,38717540), (0,38610094), (0,38545381), (0,38510004), (0,38432801), (0,38390807), (0,38299602), (0,37895030), (0,37751883), (0,37511152), (0,37423545), (0,36925281), (0,36812776), (0,36447411), (0,36037667), (0,35738148), (0,35246695), (0,34701359), (0,34506953), (0,33433702), (0,33197766), (0,32703389), (27003585,32444636), (58736108,30720135), (61832052,28674910), (67168561,27915475), (72209984,27520389)],
  [(0,0), (0,39991344), (0,39991293), (0,39991235), (0,39991006), (0,39990811), (0,39990188), (0,39988407), (0,39987506), (0,39983545), (0,39979580), (0,39977109), (0,39971022), (0,39958477), (0,39940865), (0,39933663), (0,39907391), (0,39885472), (0,39873028), (0,39829062), (0,39793611), (0,39729928), (0,39622482), (0,39557769), (0,39522392), (0,39445189), (0,39403195), (0,39311990), (0,38907418), (0,38764271), (0,38523540), (0,38435933), (0,37937669), (0,37825164), (0,37459799), (0,37050055), (0,36750536), (0,36259083), (0,35713747), (0,35519341), (0,34446090), (0,34210154), (0,33715777), (24919776,33457024), (58736108,31732523), (61832052,29687298), (67168561,28927863), (72209984,28532777)],
  [(0,0), (0,42075153), (0,42075102), (0,42075044), (0,42074815), (0,42074620), (0,42073997), (0,42072216), (0,42071315), (0,42067354), (0,42063389), (0,42060918), (0,42054831), (0,42042286), (0,42024674), (0,42017472), (0,41991200), (0,41969281), (0,41956837), (0,41912871), (0,41877420), (0,41813737), (0,41706291), (0,41641578), (0,41606201), (0,41528998), (0,41487004), (0,41395799), (0,40991227), (0,40848080), (0,40607349), (0,40519742), (0,40021478), (0,39908973), (0,39543608), (0,39133864), (0,38834345), (0,38342892), (0,37797556), (0,37603150), (0,36529899), (0,36293963), (0,35799586), (16979886,35540833), (58736108,33816332), (61832052,31771107), (67168561,31011672), (72209984,30616586)],
  [(0,0), (0,50015043), (0,50014992), (0,50014934), (0,50014705), (0,50014510), (0,50013887), (0,50012106), (0,50011205), (0,50007244), (0,50003279), (0,50000808), (0,49994721), (0,49982176), (0,49964564), (0,49957362), (0,49931090), (0,49909171), (0,49896727), (0,49852761), (0,49817310), (0,49753627), (0,49646181), (0,49581468), (0,49546091), (0,49468888), (0,49426894), (0,49335689), (0,48931117), (0,48787970), (0,48547239), (0,48459632), (0,47961368), (0,47848863), (0,47483498), (0,47073754), (0,46774235), (0,46282782), (0,45737446), (0,45543040), (0,44469789), (0,44233853), (0,43739476), (13253615,43480723), (58736108,41756222), (61832052,39710997), (67168561,38951562), (72209984,38556476)],
  [(0,0), (0,53741314), (0,53741263), (0,53741205), (0,53740976), (0,53740781), (0,53740158), (0,53738377), (0,53737476), (0,53733515), (0,53729550), (0,53727079), (0,53720992), (0,53708447), (0,53690835), (0,53683633), (0,53657361), (0,53635442), (0,53622998), (0,53579032), (0,53543581), (0,53479898), (0,53372452), (0,53307739), (0,53272362), (0,53195159), (0,53153165), (0,53061960), (0,52657388), (0,52514241), (0,52273510), (0,52185903), (0,51687639), (0,51575134), (0,51209769), (0,50800025), (0,50500506), (0,50009053), (0,49463717), (0,49269311), (0,48196060), (0,47960124), (0,47465747), (6585242,47206994), (58736108,45482493), (61832052,43437268), (67168561,42677833), (72209984,42282747)],
  [(0,0), (0,60409687), (0,60409636), (0,60409578), (0,60409349), (0,60409154), (0,60408531), (0,60406750), (0,60405849), (0,60401888), (0,60397923), (0,60395452), (0,60389365), (0,60376820), (0,60359208), (0,60352006), (0,60325734), (0,60303815), (0,60291371), (0,60247405), (0,60211954), (0,60148271), (0,60040825), (0,59976112), (0,59940735), (0,59863532), (0,59821538), (0,59730333), (0,59325761), (0,59182614), (0,58941883), (0,58854276), (0,58356012), (0,58243507), (0,57878142), (0,57468398), (0,57168879), (0,56677426), (0,56132090), (0,55937684), (0,54864433), (0,54628497), (0,54134120), (5180424,53875367), (58736108,52150866), (61832052,50105641), (67168561,49346206), (72209984,48951120)],
  [(0,0), (0,61814505), (0,61814454), (0,61814396), (0,61814167), (0,61813972), (0,61813349), (0,61811568), (0,61810667), (0,61806706), (0,61802741), (0,61800270), (0,61794183), (0,61781638), (0,61764026), (0,61756824), (0,61730552), (0,61708633), (0,61696189), (0,61652223), (0,61616772), (0,61553089), (0,61445643), (0,61380930), (0,61345553), (0,61268350), (0,61226356), (0,61135151), (0,60730579), (0,60587432), (0,60346701), (0,60259094), (0,59760830), (0,59648325), (0,59282960), (0,58873216), (0,58573697), (0,58082244), (0,57536908), (0,57342502), (0,56269251), (0,56033315), (0,55538938), (2297427,55280185), (58736108,53555684), (61832052,51510459), (67168561,50751024), (72209984,50355938)],
  [(0,0), (0,64697502), (0,64697451), (0,64697393), (0,64697164), (0,64696969), (0,64696346), (0,64694565), (0,64693664), (0,64689703), (0,64685738), (0,64683267), (0,64677180), (0,64664635), (0,64647023), (0,64639821), (0,64613549), (0,64591630), (0,64579186), (0,64535220), (0,64499769), (0,64436086), (0,64328640), (0,64263927), (0,64228550), (0,64151347), (0,64109353), (0,64018148), (0,63613576), (0,63470429), (0,63229698), (0,63142091), (0,62643827), (0,62531322), (0,62165957), (0,61756213), (0,61456694), (0,60965241), (0,60419905), (0,60225499), (0,59152248), (0,58916312), (0,58421935), (0,58163182), (58736108,56438681), (61832052,54393456), (67168561,53634021), (72209984,53238935)],
  [(0,0), (0,69209624), (0,69209573), (0,69209515), (0,69209286), (0,69209091), (0,69208468), (0,69206687), (0,69205786), (0,69201825), (0,69197860), (0,69195389), (0,69189302), (0,69176757), (0,69159145), (0,69151943), (0,69125671), (0,69103752), (0,69091308), (0,69047342), (0,69011891), (0,68948208), (0,68840762), (0,68776049), (0,68740672), (0,68663469), (0,68621475), (0,68530270), (0,68125698), (0,67982551), (0,67741820), (0,67654213), (0,67155949), (0,67043444), (0,66678079), (0,66268335), (0,65968816), (0,65477363), (0,64932027), (0,64737621), (0,63664370), (0,63428434), (0,62934057), (0,62675304), (58736108,60950803), (61832052,58905578), (67168561,58146143), (72209984,57751057)],
  [(0,0), (0,75588018), (0,75587967), (0,75587909), (0,75587680), (0,75587485), (0,75586862), (0,75585081), (0,75584180), (0,75580219), (0,75576254), (0,75573783), (0,75567696), (0,75555151), (0,75537539), (0,75530337), (0,75504065), (0,75482146), (0,75469702), (0,75425736), (0,75390285), (0,75326602), (0,75219156), (0,75154443), (0,75119066), (0,75041863), (0,74999869), (0,74908664), (0,74504092), (0,74360945), (0,74120214), (0,74032607), (0,73534343), (0,73421838), (0,73056473), (0,72646729), (0,72347210), (0,71855757), (0,71310421), (0,71116015), (0,70042764), (0,69806828), (0,69312451), (0,69053698), (58736108,67329197), (61832052,65283972), (67168561,64524537), (72209984,64129451)],
  [(0,0), (0,80653651), (0,80653600), (0,80653542), (0,80653313), (0,80653118), (0,80652495), (0,80650714), (0,80649813), (0,80645852), (0,80641887), (0,80639416), (0,80633329), (0,80620784), (0,80603172), (0,80595970), (0,80569698), (0,80547779), (0,80535335), (0,80491369), (0,80455918), (0,80392235), (0,80284789), (0,80220076), (0,80184699), (0,80107496), (0,80065502), (0,79974297), (0,79569725), (0,79426578), (0,79185847), (0,79098240), (0,78599976), (0,78487471), (0,78122106), (0,77712362), (0,77412843), (0,76921390), (0,76376054), (0,76181648), (0,75108397), (0,74872461), (0,74378084), (0,74119331), (58736108,72394830), (61832052,70349605), (67168561,69590170), (72209984,69195084)]
]

private def targetRows1 : List (ℕ × ℕ × ℕ) := [
  (44,67363892,126100000),
  (45,77667948,139500000),
  (46,88731439,155900000),
  (47,100190016,172400000)
]

private theorem primesUsed1_complete (p : ℕ) (h5 : 5 < p) (hlim : p ≤ 378) (hp : p.Prime) :
    p ∈ primesUsed.take 71 := by
  have htab : ∀ i : Fin 379, 5 < i.val → i.val.Prime → i.val ∈ primesUsed.take 71 := by decide +kernel
  exact htab ⟨p, by omega⟩ h5 hp

private theorem valid_steps1 : validChain [(guardVal1, 0)] stepsData1 = true := by decide +kernel

private theorem compat_steps1 : compatible 47 baseFn 1 (dsUsed.take 71) stepsData1 = true := by decide +kernel

private theorem rows_meta1 : ∀ x ∈ targetRows1,
    x.1 ≤ 47 ∧ x.2.1 = baseFn x.1 ∧ x.2.1 ≤ x.2.2 ∧
    x.2.2 - x.2.1 < 4294967295 ∧
    x.1 < (terminal [(guardVal1, 0)] stepsData1).length ∧
    (slot (terminal [(guardVal1, 0)] stepsData1) x.1).1 = x.2.2 - x.2.1 ∧
    x.2.2 - 1 - baseFn (x.1 - 1) < (378 + 1) ^ 4 / 240 := by
  decide +kernel

private def totalGaps1 : ℕ :=
  let out := finalRow stepsData1
  (targetRows1.map (fun x => multFn x.1 * ((x.2.2 - x.2.1) - ones (x.2.2 - x.2.1) (field out x.1)))).sum

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem totalGaps1_val : totalGaps1 = 547126773 := by
  decide +kernel

open Classical in
private theorem group_sum1 :
    (targetRows1.map (fun x => multFn x.1 *
      ((Finset.Ico x.2.1 x.2.2).filter (fun q =>
        ¬ ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
          (∑ p ∈ s, p ^ 4 / 240) = q)).card)).sum = 547126773 := by
  have hmap : targetRows1.map (fun x => multFn x.1 *
      ((Finset.Ico x.2.1 x.2.2).filter (fun q =>
        ¬ ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
          (∑ p ∈ s, p ^ 4 / 240) = q)).card) =
      targetRows1.map (fun x => multFn x.1 *
        ((x.2.2 - x.2.1) - ones (x.2.2 - x.2.1) (field (finalRow stepsData1) x.1))) := by
    apply List.map_congr_left
    intro x hx
    obtain ⟨hkK, hlo, hle, hcap, hpres, hslot, hmaxw⟩ := rows_meta1 x hx
    rw [group_row_gap_eq (by omega) (by decide) valid_steps1 compat_steps1
      primesUsed1_complete hkK hlo hle hcap hpres hslot hmaxw]
  rw [hmap]
  exact totalGaps1_val


private def guardVal2 : ℕ := 92778706

set_option maxRecDepth 25000 in
private def stepsData2 : List Shape := [
  [(76240691,0), (92778706,0)],
  [(58063792,0), (76240742,51), (92778706,0)],
  [(38129117,0), (58063901,109), (76240800,58), (92778706,0)],
  [(17429465,0), (38129455,338), (58064188,287), (76241029,229), (92778706,0)],
  [(0,0), (17429998,533), (38129937,482), (58064612,424), (76241224,195), (92778706,0)],
  [(0,0), (0,1156), (17431103,1105), (38130984,1047), (58065430,818), (76241847,623), (92778706,0)],
  [(0,0), (0,2937), (0,2886), (17433931,2828), (38133583,2599), (58067834,2404), (76243628,1781), (92778706,0)],
  [(0,0), (0,3838), (0,3787), (0,3729), (17437431,3500), (38136888,3305), (58070516,2682), (76244529,901), (92778706,0)],
  [(0,0), (0,7799), (0,7748), (0,7690), (0,7461), (17444697,7266), (38143531,6643), (58075378,4862), (76248490,3961), (92778706,0)],
  [(0,0), (0,11764), (0,11713), (0,11655), (0,11426), (0,11231), (17455305,10608), (38152358,8827), (58083304,7926), (76252455,3965), (92778706,0)],
  [(0,0), (0,14235), (0,14184), (0,14126), (0,13897), (0,13702), (0,13079), (17466603,11298), (38162755,10397), (58089740,6436), (76254926,2471), (92778706,0)],
  [(0,0), (0,20322), (0,20271), (0,20213), (0,19984), (0,19789), (0,19166), (0,17385), (17483087,16484), (38175278,12523), (58098298,8558), (76261013,6087), (92778706,0)],
  [(0,0), (0,32867), (0,32816), (0,32758), (0,32529), (0,32334), (0,31711), (0,29930), (0,29029), (17508155,25068), (38196381,21103), (58116930,18632), (76273558,12545), (92778706,0)],
  [(0,0), (0,50479), (0,50428), (0,50370), (0,50141), (0,49946), (0,49323), (0,47542), (0,46641), (0,42680), (17546870,38715), (38232625,36244), (58147087,30157), (76291170,17612), (92778706,0)],
  [(0,0), (0,57681), (0,57630), (0,57572), (0,57343), (0,57148), (0,56525), (0,54744), (0,53843), (0,49882), (0,45917), (17590316,43446), (38269984,37359), (58171901,24814), (76298372,7202), (92778706,0)],
  [(0,0), (0,83953), (0,83902), (0,83844), (0,83615), (0,83420), (0,82797), (0,81016), (0,80115), (0,76154), (0,72189), (0,69718), (17653947,63631), (38321070,51086), (58205375,33474), (76324644,26272), (92778706,0)],
  [(0,0), (0,105872), (0,105821), (0,105763), (0,105534), (0,105339), (0,104716), (0,102935), (0,102034), (0,98073), (0,94108), (0,91637), (0,85550), (17726952,73005), (38376463,55393), (58253566,48191), (76346563,21919), (92778706,0)],
  [(0,0), (0,118316), (0,118265), (0,118207), (0,117978), (0,117783), (0,117160), (0,115379), (0,114478), (0,110517), (0,106552), (0,104081), (0,97994), (0,85449), (17794789,67837), (38437098,60635), (58287929,34363), (76359007,12444), (92778706,0)],
  [(0,0), (0,162282), (0,162231), (0,162173), (0,161944), (0,161749), (0,161126), (0,159345), (0,158444), (0,154483), (0,150518), (0,148047), (0,141960), (0,129415), (0,111803), (17899390,104601), (38515427,78329), (58344339,56410), (76402973,43966), (92778706,0)],
  [(0,0), (0,197733), (0,197682), (0,197624), (0,197395), (0,197200), (0,196577), (0,194796), (0,193895), (0,189934), (0,185969), (0,183498), (0,177411), (0,164866), (0,147254), (0,140052), (18013170,113780), (38607288,91861), (58423756,79417), (76438424,35451), (92778706,0)],
  [(0,0), (0,261416), (0,261365), (0,261307), (0,261078), (0,260883), (0,260260), (0,258479), (0,257578), (0,253617), (0,249652), (0,247181), (0,241094), (0,228549), (0,210937), (0,203735), (0,177463), (18168714,155544), (38750388,143100), (58522890,99134), (76502107,63683), (92778706,0)],
  [(0,0), (0,368862), (0,368811), (0,368753), (0,368524), (0,368329), (0,367706), (0,365925), (0,365024), (0,361063), (0,357098), (0,354627), (0,348540), (0,335995), (0,318383), (0,311181), (0,284909), (0,262990), (18419260,250546), (38956968,206580), (58694019,171129), (76609553,107446), (92778706,0)],
  [(0,0), (0,433575), (0,433524), (0,433466), (0,433237), (0,433042), (0,432419), (0,430638), (0,429737), (0,425776), (0,421811), (0,419340), (0,413253), (0,400708), (0,383096), (0,375894), (0,349622), (0,327703), (0,315259), (18690553,271293), (39192810,235842), (58866178,172159), (76674266,64713), (92778706,0)],
  [(0,0), (0,468952), (0,468901), (0,468843), (0,468614), (0,468419), (0,467796), (0,466015), (0,465114), (0,461153), (0,457188), (0,454717), (0,448630), (0,436085), (0,418473), (0,411271), (0,384999), (0,363080), (0,350636), (0,306670), (18961772,271219), (39400346,207536), (58966268,100090), (76709643,35377), (92778706,0)],
  [(0,0), (0,546155), (0,546104), (0,546046), (0,545817), (0,545622), (0,544999), (0,543218), (0,542317), (0,538356), (0,534391), (0,531920), (0,525833), (0,513288), (0,495676), (0,488474), (0,462202), (0,440283), (0,427839), (0,383873), (0,348422), (19246511,284739), (39577639,177293), (59078848,112580), (76786846,77203), (92778706,0)],
  [(0,0), (0,588149), (0,588098), (0,588040), (0,587811), (0,587616), (0,586993), (0,585212), (0,584311), (0,580350), (0,576385), (0,573914), (0,567827), (0,555282), (0,537670), (0,530468), (0,504196), (0,482277), (0,469833), (0,425867), (0,390416), (0,326733), (19465798,219287), (39732213,154574), (59198045,119197), (76828840,41994), (92778706,0)],
  [(0,0), (0,679354), (0,679303), (0,679245), (0,679016), (0,678821), (0,678198), (0,676417), (0,675516), (0,671555), (0,667590), (0,665119), (0,659032), (0,646487), (0,628875), (0,621673), (0,595401), (0,573482), (0,561038), (0,517072), (0,481621), (0,417938), (0,310492), (19711577,245779), (39942615,210402), (59331244,133199), (76920045,91205), (92778706,0)],
  [(0,0), (0,1083926), (0,1083875), (0,1083817), (0,1083588), (0,1083393), (0,1082770), (0,1080989), (0,1080088), (0,1076127), (0,1072162), (0,1069691), (0,1063604), (0,1051059), (0,1033447), (0,1026245), (0,999973), (0,978054), (0,965610), (0,921644), (0,886193), (0,822510), (0,715064), (0,650351), (20326551,614974), (40480386,537771), (59827021,495777), (77324617,404572), (92778706,0)],
  [(0,0), (0,1227073), (0,1227022), (0,1226964), (0,1226735), (0,1226540), (0,1225917), (0,1224136), (0,1223235), (0,1219274), (0,1215309), (0,1212838), (0,1206751), (0,1194206), (0,1176594), (0,1169392), (0,1143120), (0,1121201), (0,1108757), (0,1064791), (0,1029340), (0,965657), (0,858211), (0,793498), (653634,758121), (21007469,680918), (41119310,638924), (60374740,547719), (77467764,143147), (92778706,0)],
  [(0,0), (0,1467804), (0,1467753), (0,1467695), (0,1467466), (0,1467271), (0,1466648), (0,1464867), (0,1463966), (0,1460005), (0,1456040), (0,1453569), (0,1447482), (0,1434937), (0,1417325), (0,1410123), (0,1383851), (0,1361932), (0,1349488), (0,1305522), (0,1270071), (0,1206388), (0,1098942), (0,1034229), (0,998852), (1575283,921649), (21887124,879655), (41907760,788450), (60758618,383878), (77708495,240731), (92778706,0)],
  [(0,0), (0,1555411), (0,1555360), (0,1555302), (0,1555073), (0,1554878), (0,1554255), (0,1552474), (0,1551573), (0,1547612), (0,1543647), (0,1541176), (0,1535089), (0,1522544), (0,1504932), (0,1497730), (0,1471458), (0,1449539), (0,1437095), (0,1393129), (0,1357678), (0,1293995), (0,1186549), (0,1121836), (0,1086459), (0,1009256), (2542545,967262), (22763181,876057), (42379245,471485), (61086956,328338), (77796102,87607), (92778706,0)],
  [(0,0), (0,2053675), (0,2053624), (0,2053566), (0,2053337), (0,2053142), (0,2052519), (0,2050738), (0,2049837), (0,2045876), (0,2041911), (0,2039440), (0,2033353), (0,2020808), (0,2003196), (0,1995994), (0,1969722), (0,1947803), (0,1935359), (0,1891393), (0,1855942), (0,1792259), (0,1684813), (0,1620100), (0,1584723), (0,1507520), (0,1465526), (3916866,1374321), (23732930,969749), (43205847,826602), (61672827,585871), (78294366,498264), (92778706,0)],
  [(0,0), (0,2166180), (0,2166129), (0,2166071), (0,2165842), (0,2165647), (0,2165024), (0,2163243), (0,2162342), (0,2158381), (0,2154416), (0,2151945), (0,2145858), (0,2133313), (0,2115701), (0,2108499), (0,2082227), (0,2060308), (0,2047864), (0,2003898), (0,1968447), (0,1904764), (0,1797318), (0,1732605), (0,1697228), (0,1620025), (0,1578031), (0,1486826), (4999120,1082254), (24672037,939107), (43904223,698376), (62283596,610769), (78406871,112505), (92778706,0)],
  [(0,0), (0,2531545), (0,2531494), (0,2531436), (0,2531207), (0,2531012), (0,2530389), (0,2528608), (0,2527707), (0,2523746), (0,2519781), (0,2517310), (0,2511223), (0,2498678), (0,2481066), (0,2473864), (0,2447592), (0,2425673), (0,2413229), (0,2369263), (0,2333812), (0,2270129), (0,2162683), (0,2097970), (0,2062593), (0,1985390), (0,1943396), (0,1852191), (0,1447619), (6303592,1304472), (25735778,1063741), (44880357,976134), (62761466,477870), (78772236,365365), (92778706,0)],
  [(0,0), (0,2941289), (0,2941238), (0,2941180), (0,2940951), (0,2940756), (0,2940133), (0,2938352), (0,2937451), (0,2933490), (0,2929525), (0,2927054), (0,2920967), (0,2908422), (0,2890810), (0,2883608), (0,2857336), (0,2835417), (0,2822973), (0,2779007), (0,2743556), (0,2679873), (0,2572427), (0,2507714), (0,2472337), (0,2395134), (0,2353140), (0,2261935), (0,1857363), (0,1714216), (7777077,1473485), (27121656,1385878), (45767971,887614), (63536575,775109), (79181980,409744), (92778706,0)],
  [(0,0), (0,3240808), (0,3240757), (0,3240699), (0,3240470), (0,3240275), (0,3239652), (0,3237871), (0,3236970), (0,3233009), (0,3229044), (0,3226573), (0,3220486), (0,3207941), (0,3190329), (0,3183127), (0,3156855), (0,3134936), (0,3122492), (0,3078526), (0,3043075), (0,2979392), (0,2871946), (0,2807233), (0,2771856), (0,2694653), (0,2652659), (0,2561454), (0,2156882), (0,2013735), (0,1773004), (9462474,1685397), (28308789,1187133), (46842599,1074628), (64245838,709263), (79481499,299519), (92778706,0)],
  [(0,0), (0,3732261), (0,3732210), (0,3732152), (0,3731923), (0,3731728), (0,3731105), (0,3729324), (0,3728423), (0,3724462), (0,3720497), (0,3718026), (0,3711939), (0,3699394), (0,3681782), (0,3674580), (0,3648308), (0,3626389), (0,3613945), (0,3569979), (0,3534528), (0,3470845), (0,3363399), (0,3298686), (0,3263309), (0,3186106), (0,3144112), (0,3052907), (0,2648335), (0,2505188), (0,2264457), (0,2176850), (11141060,1678586), (29874870,1566081), (48043315,1200716), (65036810,790972), (79972952,491453), (92778706,0)],
  [(0,0), (0,4277597), (0,4277546), (0,4277488), (0,4277259), (0,4277064), (0,4276441), (0,4274660), (0,4273759), (0,4269798), (0,4265833), (0,4263362), (0,4257275), (0,4244730), (0,4227118), (0,4219916), (0,4193644), (0,4171725), (0,4159281), (0,4115315), (0,4079864), (0,4016181), (0,3908735), (0,3844022), (0,3808645), (0,3731442), (0,3689448), (0,3598243), (0,3193671), (0,3050524), (0,2809793), (0,2722186), (0,2223922), (13252477,2111417), (31620922,1746052), (49379623,1336308), (66073599,1036789), (80518288,545336), (92778706,0)],
  [(0,0), (0,4472003), (0,4471952), (0,4471894), (0,4471665), (0,4471470), (0,4470847), (0,4469066), (0,4468165), (0,4464204), (0,4460239), (0,4457768), (0,4451681), (0,4439136), (0,4421524), (0,4414322), (0,4388050), (0,4366131), (0,4353687), (0,4309721), (0,4274270), (0,4210587), (0,4103141), (0,4038428), (0,4003051), (0,3925848), (0,3883854), (0,3792649), (0,3388077), (0,3244930), (0,3004199), (0,2916592), (0,2418328), (0,2305823), (15192935,1940458), (33151636,1530714), (50610818,1231195), (66813341,739742), (80712694,194406), (92778706,0)],
  [(0,0), (0,5545254), (0,5545203), (0,5545145), (0,5544916), (0,5544721), (0,5544098), (0,5542317), (0,5541416), (0,5537455), (0,5533490), (0,5531019), (0,5524932), (0,5512387), (0,5494775), (0,5487573), (0,5461301), (0,5439382), (0,5426938), (0,5382972), (0,5347521), (0,5283838), (0,5176392), (0,5111679), (0,5076302), (0,4999099), (0,4957105), (0,4865900), (0,4461328), (0,4318181), (0,4077450), (0,3989843), (0,3491579), (0,3379074), (0,3013709), (17796900,2603965), (35456082,2304446), (52423811,1812993), (68080998,1267657), (81785945,1073251), (92778706,0)],
  [(0,0), (0,5781190), (0,5781139), (0,5781081), (0,5780852), (0,5780657), (0,5780034), (0,5778253), (0,5777352), (0,5773391), (0,5769426), (0,5766955), (0,5760868), (0,5748323), (0,5730711), (0,5723509), (0,5697237), (0,5675318), (0,5662874), (0,5618908), (0,5583457), (0,5519774), (0,5412328), (0,5347615), (0,5312238), (0,5235035), (0,5193041), (0,5101836), (0,4697264), (0,4554117), (0,4313386), (0,4225779), (0,3727515), (0,3615010), (0,3249645), (1760957,2839901), (20337282,2540382), (37505011,2048929), (53927404,1503593), (69390185,1309187), (82021881,235936), (92778706,0)],
  [(0,0), (0,6275567), (0,6275516), (0,6275458), (0,6275229), (0,6275034), (0,6274411), (0,6272630), (0,6271729), (0,6267768), (0,6263803), (0,6261332), (0,6255245), (0,6242700), (0,6225088), (0,6217886), (0,6191614), (0,6169695), (0,6157251), (0,6113285), (0,6077834), (0,6014151), (0,5906705), (0,5841992), (0,5806615), (0,5729412), (0,5687418), (0,5596213), (0,5191641), (0,5048494), (0,4807763), (0,4720156), (0,4221892), (0,4109387), (0,3744022), (0,3334278), (4795716,3034759), (22880588,2543306), (39502981,1997970), (55730968,1803564), (70120498,730313), (82516258,494377), (92778706,0)],
  [(0,0), (0,6534320), (0,6534269), (0,6534211), (0,6533982), (0,6533787), (0,6533164), (0,6531383), (0,6530482), (0,6526521), (0,6522556), (0,6520085), (0,6513998), (0,6501453), (0,6483841), (0,6476639), (0,6450367), (0,6428448), (0,6416004), (0,6372038), (0,6336587), (0,6272904), (0,6165458), (0,6100745), (0,6065368), (0,5988165), (0,5946171), (0,5854966), (0,5450394), (0,5307247), (0,5066516), (0,4978909), (0,4480645), (0,4368140), (0,4002775), (0,3593031), (0,3293512), (7597775,2802059), (25137311,2256723), (41565298,2062317), (56720034,989066), (70873628,753130), (82775011,258753), (92778706,0)],
  [(0,0), (0,8258821), (0,8258770), (0,8258712), (0,8258483), (0,8258288), (0,8257665), (0,8255884), (0,8254983), (0,8251022), (0,8247057), (0,8244586), (0,8238499), (0,8225954), (0,8208342), (0,8201140), (0,8174868), (0,8152949), (0,8140505), (0,8096539), (0,8061088), (0,7997405), (0,7889959), (0,7825246), (0,7789869), (0,7712666), (0,7670672), (0,7579467), (0,7174895), (0,7031748), (0,6791017), (0,6703410), (0,6205146), (0,6092641), (0,5727276), (0,5317532), (0,5018013), (0,4526560), (11578999,3981224), (28924129,3786818), (44278865,2713567), (59197665,2477631), (72856882,1983254), (84499512,1724501), (92778706,0)],
  [(0,0), (0,10304046), (0,10303995), (0,10303937), (0,10303708), (0,10303513), (0,10302890), (0,10301109), (0,10300208), (0,10296247), (0,10292282), (0,10289811), (0,10283724), (0,10271179), (0,10253567), (0,10246365), (0,10220093), (0,10198174), (0,10185730), (0,10141764), (0,10106313), (0,10042630), (0,9935184), (0,9870471), (0,9835094), (0,9757891), (0,9715897), (0,9624692), (0,9220120), (0,9076973), (0,8836242), (0,8748635), (0,8250371), (0,8137866), (0,7772501), (0,7362757), (0,7063238), (0,6571785), (0,6026449), (17411042,5832043), (33682921,4758792), (48801721,4522856), (63226144,4028479), (76626608,3769726), (86544737,2045225), (92778706,0)],
  [(0,0), (0,11063481), (0,11063430), (0,11063372), (0,11063143), (0,11062948), (0,11062325), (0,11060544), (0,11059643), (0,11055682), (0,11051717), (0,11049246), (0,11043159), (0,11030614), (0,11013002), (0,11005800), (0,10979528), (0,10957609), (0,10945165), (0,10901199), (0,10865748), (0,10802065), (0,10694619), (0,10629906), (0,10594529), (0,10517326), (0,10475332), (0,10384127), (0,9979555), (0,9836408), (0,9595677), (0,9508070), (0,9009806), (0,8897301), (0,8531936), (0,8122192), (0,7822673), (0,7331220), (0,6785884), (6001281,6591478), (22929269,5518227), (38965212,5282291), (53589635,4787914), (67755305,4529161), (79431268,2804660), (87304172,759435), (92778706,0)],
  [(0,0), (0,11458567), (0,11458516), (0,11458458), (0,11458229), (0,11458034), (0,11457411), (0,11455630), (0,11454729), (0,11450768), (0,11446803), (0,11444332), (0,11438245), (0,11425700), (0,11408088), (0,11400886), (0,11374614), (0,11352695), (0,11340251), (0,11296285), (0,11260834), (0,11197151), (0,11089705), (0,11024992), (0,10989615), (0,10912412), (0,10870418), (0,10779213), (0,10374641), (0,10231494), (0,9990763), (0,9903156), (0,9404892), (0,9292387), (0,8927022), (0,8517278), (0,8217759), (0,7726306), (0,7180970), (0,6986564), (11914594,5913313), (28606646,5677377), (44148212,5183000), (58513882,4924247), (70955051,3199746), (80585789,1154521), (87699258,395086), (92778706,0)],
  [(0,0), (0,12280388), (0,12280337), (0,12280279), (0,12280050), (0,12279855), (0,12279232), (0,12277451), (0,12276550), (0,12272589), (0,12268624), (0,12266153), (0,12260066), (0,12247521), (0,12229909), (0,12222707), (0,12196435), (0,12174516), (0,12162072), (0,12118106), (0,12082655), (0,12018972), (0,11911526), (0,11846813), (0,11811436), (0,11734233), (0,11692239), (0,11601034), (0,11196462), (0,11053315), (0,10812584), (0,10724977), (0,10226713), (0,10114208), (0,9748843), (0,9339099), (0,9039580), (0,8548127), (0,8002791), (0,7808385), (0,6735134), (18413792,6499198), (34611467,6004821), (49894280,5746068), (62535449,4021567), (72931393,1976342), (81802696,1216907), (88521079,821821), (92778706,0)],
  [(0,0), (0,13595026), (0,13594975), (0,13594917), (0,13594688), (0,13594493), (0,13593870), (0,13592089), (0,13591188), (0,13587227), (0,13583262), (0,13580791), (0,13574704), (0,13562159), (0,13544547), (0,13537345), (0,13511073), (0,13489154), (0,13476710), (0,13432744), (0,13397293), (0,13333610), (0,13226164), (0,13161451), (0,13126074), (0,13048871), (0,13006877), (0,12915672), (0,12511100), (0,12367953), (0,12127222), (0,12039615), (0,11541351), (0,11428846), (0,11063481), (0,10653737), (0,10354218), (0,9862765), (0,9317429), (0,9123023), (0,8049772), (7478247,7813836), (25733251,7319459), (41672173,7060706), (55230485,5336205), (65826429,3290980), (75462938,2531545), (83939155,2136459), (89835717,1314638), (92778706,0)],
  [(0,0), (0,14055834), (0,14055783), (0,14055725), (0,14055496), (0,14055301), (0,14054678), (0,14052897), (0,14051996), (0,14048035), (0,14044070), (0,14041599), (0,14035512), (0,14022967), (0,14005355), (0,13998153), (0,13971881), (0,13949962), (0,13937518), (0,13893552), (0,13858101), (0,13794418), (0,13686972), (0,13622259), (0,13586882), (0,13509679), (0,13467685), (0,13376480), (0,12971908), (0,12828761), (0,12588030), (0,12500423), (0,12002159), (0,11889654), (0,11524289), (0,11114545), (0,10815026), (0,10323573), (0,9778237), (0,9583831), (0,8510580), (0,8274644), (15258514,7780267), (33254765,7521514), (47469186,5797013), (58982273,3751788), (68818782,2992353), (78060205,2597267), (85714601,1775446), (90296525,460808), (92778706,0)],
  [(0,0), (0,16538015), (0,16537964), (0,16537906), (0,16537677), (0,16537482), (0,16536859), (0,16535078), (0,16534177), (0,16530216), (0,16526251), (0,16523780), (0,16517693), (0,16505148), (0,16487536), (0,16480334), (0,16454062), (0,16432143), (0,16419699), (0,16375733), (0,16340282), (0,16276599), (0,16169153), (0,16104440), (0,16069063), (0,15991860), (0,15949866), (0,15858661), (0,15454089), (0,15310942), (0,15070211), (0,14982604), (0,14484340), (0,14371835), (0,14006470), (0,13596726), (0,13297207), (0,12805754), (0,12260418), (0,12066012), (0,10992761), (0,10756825), (5818041,10262448), (25262209,10003695), (41533959,8279194), (53703155,6233969), (64456807,5474534), (73898230,5079448), (82317832,4257627), (88657590,2942989), (92778706,2482181)],
  [(0,0), (0,18176950), (0,18176899), (0,18176841), (0,18176612), (0,18176417), (0,18175794), (0,18174013), (0,18173112), (0,18169151), (0,18165186), (0,18162715), (0,18156628), (0,18144083), (0,18126471), (0,18119269), (0,18092997), (0,18071078), (0,18058634), (0,18014668), (0,17979217), (0,17915534), (0,17808088), (0,17743375), (0,17707998), (0,17630795), (0,17588801), (0,17497596), (0,17093024), (0,16949877), (0,16709146), (0,16621539), (0,16123275), (0,16010770), (0,15645405), (0,15235661), (0,14936142), (0,14444689), (0,13899353), (0,13704947), (0,12631696), (0,12395760), (0,11901383), (17460671,11642630), (35180338,9918129), (49406863,7872904), (60816624,7113469), (71175190,6718383), (79794792,5896562), (86899756,4581924), (92778706,4121116)],
  [(0,0), (0,19934784), (0,19934733), (0,19934675), (0,19934446), (0,19934251), (0,19933628), (0,19931847), (0,19930946), (0,19926985), (0,19923020), (0,19920549), (0,19914462), (0,19901917), (0,19884305), (0,19877103), (0,19850831), (0,19828912), (0,19816468), (0,19772502), (0,19737051), (0,19673368), (0,19565922), (0,19501209), (0,19465832), (0,19388629), (0,19346635), (0,19255430), (0,18850858), (0,18707711), (0,18466980), (0,18379373), (0,17881109), (0,17768604), (0,17403239), (0,16993495), (0,16693976), (0,16202523), (0,15657187), (0,15462781), (0,14389530), (0,14153594), (0,13659217), (10669432,13400464), (29136634,11675963), (44811076,9630738), (58278166,8871303), (69292841,8476217), (78829586,7654396), (86134550,6339758), (92778706,5878950)],
  [(0,0), (0,21817133), (0,21817082), (0,21817024), (0,21816795), (0,21816600), (0,21815977), (0,21814196), (0,21813295), (0,21809334), (0,21805369), (0,21802898), (0,21796811), (0,21784266), (0,21766654), (0,21759452), (0,21733180), (0,21711261), (0,21698817), (0,21654851), (0,21619400), (0,21555717), (0,21448271), (0,21383558), (0,21348181), (0,21270978), (0,21228984), (0,21137779), (0,20733207), (0,20590060), (0,20349329), (0,20261722), (0,19763458), (0,19650953), (0,19285588), (0,18875844), (0,18576325), (0,18084872), (0,17539536), (0,17345130), (0,16271879), (0,16035943), (0,15541566), (1778030,15282813), (24227744,13558312), (40649721,11513087), (55564728,10753652), (68636732,10358566), (78829586,9536745), (86134550,8222107), (92778706,7761299)],
  [(0,0), (0,22473242), (0,22473191), (0,22473133), (0,22472904), (0,22472709), (0,22472086), (0,22470305), (0,22469404), (0,22465443), (0,22461478), (0,22459007), (0,22452920), (0,22440375), (0,22422763), (0,22415561), (0,22389289), (0,22367370), (0,22354926), (0,22310960), (0,22275509), (0,22211826), (0,22104380), (0,22039667), (0,22004290), (0,21927087), (0,21885093), (0,21793888), (0,21389316), (0,21246169), (0,21005438), (0,20917831), (0,20419567), (0,20307062), (0,19941697), (0,19531953), (0,19232434), (0,18740981), (0,18195645), (0,18001239), (0,16927988), (0,16692052), (0,16197675), (0,15938922), (15992451,14214421), (36396940,12169196), (52059482,11409761), (66579403,11014675), (78829586,10192854), (86134550,8878216), (92778706,8417408)],
  [(0,0), (0,24530571), (0,24530520), (0,24530462), (0,24530233), (0,24530038), (0,24529415), (0,24527634), (0,24526733), (0,24522772), (0,24518807), (0,24516336), (0,24510249), (0,24497704), (0,24480092), (0,24472890), (0,24446618), (0,24424699), (0,24412255), (0,24368289), (0,24332838), (0,24269155), (0,24161709), (0,24096996), (0,24061619), (0,23984416), (0,23942422), (0,23851217), (0,23446645), (0,23303498), (0,23062767), (0,22975160), (0,22476896), (0,22364391), (0,21999026), (0,21589282), (0,21289763), (0,20798310), (0,20252974), (0,20058568), (0,18985317), (0,18749381), (0,18255004), (0,17996251), (3511057,16271750), (30218976,14226525), (49864030,13467090), (65131486,13072004), (78829586,12250183), (86134550,10935545), (92778706,10474737)],
  [(0,0), (0,25978488), (0,25978437), (0,25978379), (0,25978150), (0,25977955), (0,25977332), (0,25975551), (0,25974650), (0,25970689), (0,25966724), (0,25964253), (0,25958166), (0,25945621), (0,25928009), (0,25920807), (0,25894535), (0,25872616), (0,25860172), (0,25816206), (0,25780755), (0,25717072), (0,25609626), (0,25544913), (0,25509536), (0,25432333), (0,25390339), (0,25299134), (0,24894562), (0,24751415), (0,24510684), (0,24423077), (0,23924813), (0,23812308), (0,23446943), (0,23037199), (0,22737680), (0,22246227), (0,21700891), (0,21506485), (0,20433234), (0,20197298), (0,19702921), (0,19444168), (0,17719667), (19185499,15674442), (45133983,14915007), (64383951,14519921), (78829586,13698100), (86134550,12383462), (92778706,11922654)],
  [(0,0), (0,26726023), (0,26725972), (0,26725914), (0,26725685), (0,26725490), (0,26724867), (0,26723086), (0,26722185), (0,26718224), (0,26714259), (0,26711788), (0,26705701), (0,26693156), (0,26675544), (0,26668342), (0,26642070), (0,26620151), (0,26607707), (0,26563741), (0,26528290), (0,26464607), (0,26357161), (0,26292448), (0,26257071), (0,26179868), (0,26137874), (0,26046669), (0,25642097), (0,25498950), (0,25258219), (0,25170612), (0,24672348), (0,24559843), (0,24194478), (0,23784734), (0,23485215), (0,22993762), (0,22448426), (0,22254020), (0,21180769), (0,20944833), (0,20450456), (0,20191703), (0,18467202), (6932566,16421977), (34848041,15662542), (60401439,15267456), (78829586,14445635), (86134550,13130997), (92778706,12670189)],
  [(0,0), (0,30708535), (0,30708484), (0,30708426), (0,30708197), (0,30708002), (0,30707379), (0,30705598), (0,30704697), (0,30700736), (0,30696771), (0,30694300), (0,30688213), (0,30675668), (0,30658056), (0,30650854), (0,30624582), (0,30602663), (0,30590219), (0,30546253), (0,30510802), (0,30447119), (0,30339673), (0,30274960), (0,30239583), (0,30162380), (0,30120386), (0,30029181), (0,29624609), (0,29481462), (0,29240731), (0,29153124), (0,28654860), (0,28542355), (0,28176990), (0,27767246), (0,27467727), (0,26976274), (0,26430938), (0,26236532), (0,25163281), (0,24927345), (0,24432968), (0,24174215), (0,22449714), (0,20404489), (26577620,19645054), (54098009,19249968), (78829586,18428147), (86134550,17113509), (92778706,16652701)],
  [(0,0), (0,37011965), (0,37011914), (0,37011856), (0,37011627), (0,37011432), (0,37010809), (0,37009028), (0,37008127), (0,37004166), (0,37000201), (0,36997730), (0,36991643), (0,36979098), (0,36961486), (0,36954284), (0,36928012), (0,36906093), (0,36893649), (0,36849683), (0,36814232), (0,36750549), (0,36643103), (0,36578390), (0,36543013), (0,36465810), (0,36423816), (0,36332611), (0,35928039), (0,35784892), (0,35544161), (0,35456554), (0,34958290), (0,34845785), (0,34480420), (0,34070676), (0,33771157), (0,33279704), (0,32734368), (0,32539962), (0,31466711), (0,31230775), (0,30736398), (0,30477645), (0,28753144), (0,26707919), (23598241,25948484), (52131018,25553398), (78829586,24731577), (86134550,23416939), (92778706,22956131)],
  [(0,0), (0,38978956), (0,38978905), (0,38978847), (0,38978618), (0,38978423), (0,38977800), (0,38976019), (0,38975118), (0,38971157), (0,38967192), (0,38964721), (0,38958634), (0,38946089), (0,38928477), (0,38921275), (0,38895003), (0,38873084), (0,38860640), (0,38816674), (0,38781223), (0,38717540), (0,38610094), (0,38545381), (0,38510004), (0,38432801), (0,38390807), (0,38299602), (0,37895030), (0,37751883), (0,37511152), (0,37423545), (0,36925281), (0,36812776), (0,36447411), (0,36037667), (0,35738148), (0,35246695), (0,34701359), (0,34506953), (0,33433702), (0,33197766), (0,32703389), (0,32444636), (0,30720135), (0,28674910), (20502044,27915475), (51118630,27520389), (78829586,26698568), (86134550,25383930), (92778706,24923122)],
  [(0,0), (0,39991344), (0,39991293), (0,39991235), (0,39991006), (0,39990811), (0,39990188), (0,39988407), (0,39987506), (0,39983545), (0,39979580), (0,39977109), (0,39971022), (0,39958477), (0,39940865), (0,39933663), (0,39907391), (0,39885472), (0,39873028), (0,39829062), (0,39793611), (0,39729928), (0,39622482), (0,39557769), (0,39522392), (0,39445189), (0,39403195), (0,39311990), (0,38907418), (0,38764271), (0,38523540), (0,38435933), (0,37937669), (0,37825164), (0,37459799), (0,37050055), (0,36750536), (0,36259083), (0,35713747), (0,35519341), (0,34446090), (0,34210154), (0,33715777), (0,33457024), (0,31732523), (0,29687298), (10478345,28927863), (49034821,28532777), (78829586,27710956), (86134550,26396318), (92778706,25935510)],
  [(0,0), (0,42075153), (0,42075102), (0,42075044), (0,42074815), (0,42074620), (0,42073997), (0,42072216), (0,42071315), (0,42067354), (0,42063389), (0,42060918), (0,42054831), (0,42042286), (0,42024674), (0,42017472), (0,41991200), (0,41969281), (0,41956837), (0,41912871), (0,41877420), (0,41813737), (0,41706291), (0,41641578), (0,41606201), (0,41528998), (0,41487004), (0,41395799), (0,40991227), (0,40848080), (0,40607349), (0,40519742), (0,40021478), (0,39908973), (0,39543608), (0,39133864), (0,38834345), (0,38342892), (0,37797556), (0,37603150), (0,36529899), (0,36293963), (0,35799586), (0,35540833), (0,33816332), (0,31771107), (0,31011672), (41094931,30616586), (78829586,29794765), (86134550,28480127), (92778706,28019319)],
  [(0,0), (0,50015043), (0,50014992), (0,50014934), (0,50014705), (0,50014510), (0,50013887), (0,50012106), (0,50011205), (0,50007244), (0,50003279), (0,50000808), (0,49994721), (0,49982176), (0,49964564), (0,49957362), (0,49931090), (0,49909171), (0,49896727), (0,49852761), (0,49817310), (0,49753627), (0,49646181), (0,49581468), (0,49546091), (0,49468888), (0,49426894), (0,49335689), (0,48931117), (0,48787970), (0,48547239), (0,48459632), (0,47961368), (0,47848863), (0,47483498), (0,47073754), (0,46774235), (0,46282782), (0,45737446), (0,45543040), (0,44469789), (0,44233853), (0,43739476), (0,43480723), (0,41756222), (0,39710997), (0,38951562), (37368660,38556476), (78829586,37734655), (86134550,36420017), (92778706,35959209)],
  [(0,0), (0,53741314), (0,53741263), (0,53741205), (0,53740976), (0,53740781), (0,53740158), (0,53738377), (0,53737476), (0,53733515), (0,53729550), (0,53727079), (0,53720992), (0,53708447), (0,53690835), (0,53683633), (0,53657361), (0,53635442), (0,53622998), (0,53579032), (0,53543581), (0,53479898), (0,53372452), (0,53307739), (0,53272362), (0,53195159), (0,53153165), (0,53061960), (0,52657388), (0,52514241), (0,52273510), (0,52185903), (0,51687639), (0,51575134), (0,51209769), (0,50800025), (0,50500506), (0,50009053), (0,49463717), (0,49269311), (0,48196060), (0,47960124), (0,47465747), (0,47206994), (0,45482493), (0,43437268), (0,42677833), (30700287,42282747), (78829586,41460926), (86134550,40146288), (92778706,39685480)],
  [(0,0), (0,60409687), (0,60409636), (0,60409578), (0,60409349), (0,60409154), (0,60408531), (0,60406750), (0,60405849), (0,60401888), (0,60397923), (0,60395452), (0,60389365), (0,60376820), (0,60359208), (0,60352006), (0,60325734), (0,60303815), (0,60291371), (0,60247405), (0,60211954), (0,60148271), (0,60040825), (0,59976112), (0,59940735), (0,59863532), (0,59821538), (0,59730333), (0,59325761), (0,59182614), (0,58941883), (0,58854276), (0,58356012), (0,58243507), (0,57878142), (0,57468398), (0,57168879), (0,56677426), (0,56132090), (0,55937684), (0,54864433), (0,54628497), (0,54134120), (0,53875367), (0,52150866), (0,50105641), (0,49346206), (29295469,48951120), (78829586,48129299), (86134550,46814661), (92778706,46353853)],
  [(0,0), (0,61814505), (0,61814454), (0,61814396), (0,61814167), (0,61813972), (0,61813349), (0,61811568), (0,61810667), (0,61806706), (0,61802741), (0,61800270), (0,61794183), (0,61781638), (0,61764026), (0,61756824), (0,61730552), (0,61708633), (0,61696189), (0,61652223), (0,61616772), (0,61553089), (0,61445643), (0,61380930), (0,61345553), (0,61268350), (0,61226356), (0,61135151), (0,60730579), (0,60587432), (0,60346701), (0,60259094), (0,59760830), (0,59648325), (0,59282960), (0,58873216), (0,58573697), (0,58082244), (0,57536908), (0,57342502), (0,56269251), (0,56033315), (0,55538938), (0,55280185), (0,53555684), (0,51510459), (0,50751024), (26412472,50355938), (78829586,49534117), (86134550,48219479), (92778706,47758671)],
  [(0,0), (0,64697502), (0,64697451), (0,64697393), (0,64697164), (0,64696969), (0,64696346), (0,64694565), (0,64693664), (0,64689703), (0,64685738), (0,64683267), (0,64677180), (0,64664635), (0,64647023), (0,64639821), (0,64613549), (0,64591630), (0,64579186), (0,64535220), (0,64499769), (0,64436086), (0,64328640), (0,64263927), (0,64228550), (0,64151347), (0,64109353), (0,64018148), (0,63613576), (0,63470429), (0,63229698), (0,63142091), (0,62643827), (0,62531322), (0,62165957), (0,61756213), (0,61456694), (0,60965241), (0,60419905), (0,60225499), (0,59152248), (0,58916312), (0,58421935), (0,58163182), (0,56438681), (0,54393456), (0,53634021), (21900350,53238935), (78829586,52417114), (86134550,51102476), (92778706,50641668)],
  [(0,0), (0,69209624), (0,69209573), (0,69209515), (0,69209286), (0,69209091), (0,69208468), (0,69206687), (0,69205786), (0,69201825), (0,69197860), (0,69195389), (0,69189302), (0,69176757), (0,69159145), (0,69151943), (0,69125671), (0,69103752), (0,69091308), (0,69047342), (0,69011891), (0,68948208), (0,68840762), (0,68776049), (0,68740672), (0,68663469), (0,68621475), (0,68530270), (0,68125698), (0,67982551), (0,67741820), (0,67654213), (0,67155949), (0,67043444), (0,66678079), (0,66268335), (0,65968816), (0,65477363), (0,64932027), (0,64737621), (0,63664370), (0,63428434), (0,62934057), (0,62675304), (0,60950803), (0,58905578), (0,58146143), (15521956,57751057), (78829586,56929236), (86134550,55614598), (92778706,55153790)],
  [(0,0), (0,75588018), (0,75587967), (0,75587909), (0,75587680), (0,75587485), (0,75586862), (0,75585081), (0,75584180), (0,75580219), (0,75576254), (0,75573783), (0,75567696), (0,75555151), (0,75537539), (0,75530337), (0,75504065), (0,75482146), (0,75469702), (0,75425736), (0,75390285), (0,75326602), (0,75219156), (0,75154443), (0,75119066), (0,75041863), (0,74999869), (0,74908664), (0,74504092), (0,74360945), (0,74120214), (0,74032607), (0,73534343), (0,73421838), (0,73056473), (0,72646729), (0,72347210), (0,71855757), (0,71310421), (0,71116015), (0,70042764), (0,69806828), (0,69312451), (0,69053698), (0,67329197), (0,65283972), (0,64524537), (10456323,64129451), (78829586,63307630), (86134550,61992992), (92778706,61532184)],
  [(0,0), (0,80653651), (0,80653600), (0,80653542), (0,80653313), (0,80653118), (0,80652495), (0,80650714), (0,80649813), (0,80645852), (0,80641887), (0,80639416), (0,80633329), (0,80620784), (0,80603172), (0,80595970), (0,80569698), (0,80547779), (0,80535335), (0,80491369), (0,80455918), (0,80392235), (0,80284789), (0,80220076), (0,80184699), (0,80107496), (0,80065502), (0,79974297), (0,79569725), (0,79426578), (0,79185847), (0,79098240), (0,78599976), (0,78487471), (0,78122106), (0,77712362), (0,77412843), (0,76921390), (0,76376054), (0,76181648), (0,75108397), (0,74872461), (0,74378084), (0,74119331), (0,72394830), (0,70349605), (0,69590170), (5140247,69195084), (78829586,68373263), (86134550,67058625), (92778706,66597817)],
  [(0,0), (0,85969727), (0,85969676), (0,85969618), (0,85969389), (0,85969194), (0,85968571), (0,85966790), (0,85965889), (0,85961928), (0,85957963), (0,85955492), (0,85949405), (0,85936860), (0,85919248), (0,85912046), (0,85885774), (0,85863855), (0,85851411), (0,85807445), (0,85771994), (0,85708311), (0,85600865), (0,85536152), (0,85500775), (0,85423572), (0,85381578), (0,85290373), (0,84885801), (0,84742654), (0,84501923), (0,84414316), (0,83916052), (0,83803547), (0,83438182), (0,83028438), (0,82728919), (0,82237466), (0,81692130), (0,81497724), (0,80424473), (0,80188537), (0,79694160), (0,79435407), (0,77710906), (0,75665681), (0,74906246), (1453056,74511160), (78829586,73689339), (86134550,72374701), (92778706,71913893)],
  [(0,0), (0,89656918), (0,89656867), (0,89656809), (0,89656580), (0,89656385), (0,89655762), (0,89653981), (0,89653080), (0,89649119), (0,89645154), (0,89642683), (0,89636596), (0,89624051), (0,89606439), (0,89599237), (0,89572965), (0,89551046), (0,89538602), (0,89494636), (0,89459185), (0,89395502), (0,89288056), (0,89223343), (0,89187966), (0,89110763), (0,89068769), (0,88977564), (0,88572992), (0,88429845), (0,88189114), (0,88101507), (0,87603243), (0,87490738), (0,87125373), (0,86715629), (0,86416110), (0,85924657), (0,85379321), (0,85184915), (0,84111664), (0,83875728), (0,83381351), (0,83122598), (0,81398097), (0,79352872), (0,78593437), (0,78198351), (78829586,77376530), (86134550,76061892), (92778706,75601084)],
  [(0,0), (0,95408511), (0,95408460), (0,95408402), (0,95408173), (0,95407978), (0,95407355), (0,95405574), (0,95404673), (0,95400712), (0,95396747), (0,95394276), (0,95388189), (0,95375644), (0,95358032), (0,95350830), (0,95324558), (0,95302639), (0,95290195), (0,95246229), (0,95210778), (0,95147095), (0,95039649), (0,94974936), (0,94939559), (0,94862356), (0,94820362), (0,94729157), (0,94324585), (0,94181438), (0,93940707), (0,93853100), (0,93354836), (0,93242331), (0,92876966), (0,92467222), (0,92167703), (0,91676250), (0,91130914), (0,90936508), (0,89863257), (0,89627321), (0,89132944), (0,88874191), (0,87149690), (0,85104465), (0,84345030), (0,83949944), (78829586,83128123), (86134550,81813485), (92778706,81352677)],
  [(0,0), (0,103502477), (0,103502426), (0,103502368), (0,103502139), (0,103501944), (0,103501321), (0,103499540), (0,103498639), (0,103494678), (0,103490713), (0,103488242), (0,103482155), (0,103469610), (0,103451998), (0,103444796), (0,103418524), (0,103396605), (0,103384161), (0,103340195), (0,103304744), (0,103241061), (0,103133615), (0,103068902), (0,103033525), (0,102956322), (0,102914328), (0,102823123), (0,102418551), (0,102275404), (0,102034673), (0,101947066), (0,101448802), (0,101336297), (0,100970932), (0,100561188), (0,100261669), (0,99770216), (0,99224880), (0,99030474), (0,97957223), (0,97721287), (0,97226910), (0,96968157), (0,95243656), (0,93198431), (0,92438996), (0,92043910), (78829586,91222089), (86134550,89907451), (92778706,89446643)]
]

private def targetRows2 : List (ℕ × ℕ × ℕ) := [
  (48,112470414,191300000),
  (49,126065450,212200000),
  (50,140121294,232900000)
]

private theorem primesUsed2_complete (p : ℕ) (h5 : 5 < p) (hlim : p ≤ 400) (hp : p.Prime) :
    p ∈ primesUsed.take 75 := by
  have htab : ∀ i : Fin 401, 5 < i.val → i.val.Prime → i.val ∈ primesUsed.take 75 := by decide +kernel
  exact htab ⟨p, by omega⟩ h5 hp

private theorem valid_steps2 : validChain [(guardVal2, 0)] stepsData2 = true := by decide +kernel

private theorem compat_steps2 : compatible 50 baseFn 1 (dsUsed.take 75) stepsData2 = true := by decide +kernel

private theorem rows_meta2 : ∀ x ∈ targetRows2,
    x.1 ≤ 50 ∧ x.2.1 = baseFn x.1 ∧ x.2.1 ≤ x.2.2 ∧
    x.2.2 - x.2.1 < 4294967295 ∧
    x.1 < (terminal [(guardVal2, 0)] stepsData2).length ∧
    (slot (terminal [(guardVal2, 0)] stepsData2) x.1).1 = x.2.2 - x.2.1 ∧
    x.2.2 - 1 - baseFn (x.1 - 1) < (400 + 1) ^ 4 / 240 := by
  decide +kernel

private def totalGaps2 : ℕ :=
  let out := finalRow stepsData2
  (targetRows2.map (fun x => multFn x.1 * ((x.2.2 - x.2.1) - ones (x.2.2 - x.2.1) (field out x.1)))).sum

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem totalGaps2_val : totalGaps2 = 360850028 := by
  decide +kernel

open Classical in
private theorem group_sum2 :
    (targetRows2.map (fun x => multFn x.1 *
      ((Finset.Ico x.2.1 x.2.2).filter (fun q =>
        ¬ ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
          (∑ p ∈ s, p ^ 4 / 240) = q)).card)).sum = 360850028 := by
  have hmap : targetRows2.map (fun x => multFn x.1 *
      ((Finset.Ico x.2.1 x.2.2).filter (fun q =>
        ¬ ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
          (∑ p ∈ s, p ^ 4 / 240) = q)).card) =
      targetRows2.map (fun x => multFn x.1 *
        ((x.2.2 - x.2.1) - ones (x.2.2 - x.2.1) (field (finalRow stepsData2) x.1))) := by
    apply List.map_congr_left
    intro x hx
    obtain ⟨hkK, hlo, hle, hcap, hpres, hslot, hmaxw⟩ := rows_meta2 x hx
    rw [group_row_gap_eq (by omega) (by decide) valid_steps2 compat_steps2
      primesUsed2_complete hkK hlo hle hcap hpres hslot hmaxw]
  rw [hmap]
  exact totalGaps2_val


private def guardVal3 : ℕ := 100240681

set_option maxRecDepth 25000 in
private def stepsData3 : List Shape := [
  [(82063731,0), (100240681,0)],
  [(62128998,0), (82063782,51), (100240681,0)],
  [(40311974,0), (62129107,109), (82063840,58), (100240681,0)],
  [(17839070,0), (40312312,338), (62129394,287), (82064069,229), (100240681,0)],
  [(0,0), (17839603,533), (40312794,482), (62129818,424), (82064264,195), (100240681,0)],
  [(0,0), (0,1156), (17840708,1105), (40313841,1047), (62130636,818), (82064887,623), (100240681,0)],
  [(0,0), (0,2937), (0,2886), (17843536,2828), (40316440,2599), (62133040,2404), (82066668,1781), (100240681,0)],
  [(0,0), (0,3838), (0,3787), (0,3729), (17847036,3500), (40319745,3305), (62135722,2682), (82067569,901), (100240681,0)],
  [(0,0), (0,7799), (0,7748), (0,7690), (0,7461), (17854302,7266), (40326388,6643), (62140584,4862), (82071530,3961), (100240681,0)],
  [(0,0), (0,11764), (0,11713), (0,11655), (0,11426), (0,11231), (17864910,10608), (40335215,8827), (62148510,7926), (82075495,3965), (100240681,0)],
  [(0,0), (0,14235), (0,14184), (0,14126), (0,13897), (0,13702), (0,13079), (17876208,11298), (40345612,10397), (62154946,6436), (82077966,2471), (100240681,0)],
  [(0,0), (0,20322), (0,20271), (0,20213), (0,19984), (0,19789), (0,19166), (0,17385), (17892692,16484), (40358135,12523), (62163504,8558), (82084053,6087), (100240681,0)],
  [(0,0), (0,32867), (0,32816), (0,32758), (0,32529), (0,32334), (0,31711), (0,29930), (0,29029), (17917760,25068), (40379238,21103), (62182136,18632), (82096598,12545), (100240681,0)],
  [(0,0), (0,50479), (0,50428), (0,50370), (0,50141), (0,49946), (0,49323), (0,47542), (0,46641), (0,42680), (17956475,38715), (40415482,36244), (62212293,30157), (82114210,17612), (100240681,0)],
  [(0,0), (0,57681), (0,57630), (0,57572), (0,57343), (0,57148), (0,56525), (0,54744), (0,53843), (0,49882), (0,45917), (17999921,43446), (40452841,37359), (62237107,24814), (82121412,7202), (100240681,0)],
  [(0,0), (0,83953), (0,83902), (0,83844), (0,83615), (0,83420), (0,82797), (0,81016), (0,80115), (0,76154), (0,72189), (0,69718), (18063552,63631), (40503927,51086), (62270581,33474), (82147684,26272), (100240681,0)],
  [(0,0), (0,105872), (0,105821), (0,105763), (0,105534), (0,105339), (0,104716), (0,102935), (0,102034), (0,98073), (0,94108), (0,91637), (0,85550), (18136557,73005), (40559320,55393), (62318772,48191), (82169603,21919), (100240681,0)],
  [(0,0), (0,118316), (0,118265), (0,118207), (0,117978), (0,117783), (0,117160), (0,115379), (0,114478), (0,110517), (0,106552), (0,104081), (0,97994), (0,85449), (18204394,67837), (40619955,60635), (62353135,34363), (82182047,12444), (100240681,0)],
  [(0,0), (0,162282), (0,162231), (0,162173), (0,161944), (0,161749), (0,161126), (0,159345), (0,158444), (0,154483), (0,150518), (0,148047), (0,141960), (0,129415), (0,111803), (18308995,104601), (40698284,78329), (62409545,56410), (82226013,43966), (100240681,0)],
  [(0,0), (0,197733), (0,197682), (0,197624), (0,197395), (0,197200), (0,196577), (0,194796), (0,193895), (0,189934), (0,185969), (0,183498), (0,177411), (0,164866), (0,147254), (0,140052), (18422775,113780), (40790145,91861), (62488962,79417), (82261464,35451), (100240681,0)],
  [(0,0), (0,261416), (0,261365), (0,261307), (0,261078), (0,260883), (0,260260), (0,258479), (0,257578), (0,253617), (0,249652), (0,247181), (0,241094), (0,228549), (0,210937), (0,203735), (0,177463), (18578319,155544), (40933245,143100), (62588096,99134), (82325147,63683), (100240681,0)],
  [(0,0), (0,368862), (0,368811), (0,368753), (0,368524), (0,368329), (0,367706), (0,365925), (0,365024), (0,361063), (0,357098), (0,354627), (0,348540), (0,335995), (0,318383), (0,311181), (0,284909), (0,262990), (18828865,250546), (41139825,206580), (62759225,171129), (82432593,107446), (100240681,0)],
  [(0,0), (0,433575), (0,433524), (0,433466), (0,433237), (0,433042), (0,432419), (0,430638), (0,429737), (0,425776), (0,421811), (0,419340), (0,413253), (0,400708), (0,383096), (0,375894), (0,349622), (0,327703), (0,315259), (19100158,271293), (41375667,235842), (62931384,172159), (82497306,64713), (100240681,0)],
  [(0,0), (0,468952), (0,468901), (0,468843), (0,468614), (0,468419), (0,467796), (0,466015), (0,465114), (0,461153), (0,457188), (0,454717), (0,448630), (0,436085), (0,418473), (0,411271), (0,384999), (0,363080), (0,350636), (0,306670), (19371377,271219), (41583203,207536), (63031474,100090), (82532683,35377), (100240681,0)],
  [(0,0), (0,546155), (0,546104), (0,546046), (0,545817), (0,545622), (0,544999), (0,543218), (0,542317), (0,538356), (0,534391), (0,531920), (0,525833), (0,513288), (0,495676), (0,488474), (0,462202), (0,440283), (0,427839), (0,383873), (0,348422), (19656116,284739), (41760496,177293), (63144054,112580), (82609886,77203), (100240681,0)],
  [(0,0), (0,588149), (0,588098), (0,588040), (0,587811), (0,587616), (0,586993), (0,585212), (0,584311), (0,580350), (0,576385), (0,573914), (0,567827), (0,555282), (0,537670), (0,530468), (0,504196), (0,482277), (0,469833), (0,425867), (0,390416), (0,326733), (19875403,219287), (41915070,154574), (63263251,119197), (82651880,41994), (100240681,0)],
  [(0,0), (0,679354), (0,679303), (0,679245), (0,679016), (0,678821), (0,678198), (0,676417), (0,675516), (0,671555), (0,667590), (0,665119), (0,659032), (0,646487), (0,628875), (0,621673), (0,595401), (0,573482), (0,561038), (0,517072), (0,481621), (0,417938), (0,310492), (20121182,245779), (42125472,210402), (63396450,133199), (82743085,91205), (100240681,0)],
  [(0,0), (0,1083926), (0,1083875), (0,1083817), (0,1083588), (0,1083393), (0,1082770), (0,1080989), (0,1080088), (0,1076127), (0,1072162), (0,1069691), (0,1063604), (0,1051059), (0,1033447), (0,1026245), (0,999973), (0,978054), (0,965610), (0,921644), (0,886193), (0,822510), (0,715064), (0,650351), (20736156,614974), (42663243,537771), (63892227,495777), (83147657,404572), (100240681,0)],
  [(0,0), (0,1227073), (0,1227022), (0,1226964), (0,1226735), (0,1226540), (0,1225917), (0,1224136), (0,1223235), (0,1219274), (0,1215309), (0,1212838), (0,1206751), (0,1194206), (0,1176594), (0,1169392), (0,1143120), (0,1121201), (0,1108757), (0,1064791), (0,1029340), (0,965657), (0,858211), (0,793498), (0,758121), (21417074,680918), (43302167,638924), (64439946,547719), (83290804,143147), (100240681,0)],
  [(0,0), (0,1467804), (0,1467753), (0,1467695), (0,1467466), (0,1467271), (0,1466648), (0,1464867), (0,1463966), (0,1460005), (0,1456040), (0,1453569), (0,1447482), (0,1434937), (0,1417325), (0,1410123), (0,1383851), (0,1361932), (0,1349488), (0,1305522), (0,1270071), (0,1206388), (0,1098942), (0,1034229), (0,998852), (0,921649), (22296729,879655), (44090617,788450), (64823824,383878), (83531535,240731), (100240681,0)],
  [(0,0), (0,1555411), (0,1555360), (0,1555302), (0,1555073), (0,1554878), (0,1554255), (0,1552474), (0,1551573), (0,1547612), (0,1543647), (0,1541176), (0,1535089), (0,1522544), (0,1504932), (0,1497730), (0,1471458), (0,1449539), (0,1437095), (0,1393129), (0,1357678), (0,1293995), (0,1186549), (0,1121836), (0,1086459), (0,1009256), (0,967262), (23172786,876057), (44562102,471485), (65152162,328338), (83619142,87607), (100240681,0)],
  [(0,0), (0,2053675), (0,2053624), (0,2053566), (0,2053337), (0,2053142), (0,2052519), (0,2050738), (0,2049837), (0,2045876), (0,2041911), (0,2039440), (0,2033353), (0,2020808), (0,2003196), (0,1995994), (0,1969722), (0,1947803), (0,1935359), (0,1891393), (0,1855942), (0,1792259), (0,1684813), (0,1620100), (0,1584723), (0,1507520), (0,1465526), (695890,1374321), (24142535,969749), (45388704,826602), (65738033,585871), (84117406,498264), (100240681,0)],
  [(0,0), (0,2166180), (0,2166129), (0,2166071), (0,2165842), (0,2165647), (0,2165024), (0,2163243), (0,2162342), (0,2158381), (0,2154416), (0,2151945), (0,2145858), (0,2133313), (0,2115701), (0,2108499), (0,2082227), (0,2060308), (0,2047864), (0,2003898), (0,1968447), (0,1904764), (0,1797318), (0,1732605), (0,1697228), (0,1620025), (0,1578031), (0,1486826), (1778144,1082254), (25081642,939107), (46087080,698376), (66348802,610769), (84229911,112505), (100240681,0)],
  [(0,0), (0,2531545), (0,2531494), (0,2531436), (0,2531207), (0,2531012), (0,2530389), (0,2528608), (0,2527707), (0,2523746), (0,2519781), (0,2517310), (0,2511223), (0,2498678), (0,2481066), (0,2473864), (0,2447592), (0,2425673), (0,2413229), (0,2369263), (0,2333812), (0,2270129), (0,2162683), (0,2097970), (0,2062593), (0,1985390), (0,1943396), (0,1852191), (0,1447619), (3082616,1304472), (26145383,1063741), (47063214,976134), (66826672,477870), (84595276,365365), (100240681,0)],
  [(0,0), (0,2941289), (0,2941238), (0,2941180), (0,2940951), (0,2940756), (0,2940133), (0,2938352), (0,2937451), (0,2933490), (0,2929525), (0,2927054), (0,2920967), (0,2908422), (0,2890810), (0,2883608), (0,2857336), (0,2835417), (0,2822973), (0,2779007), (0,2743556), (0,2679873), (0,2572427), (0,2507714), (0,2472337), (0,2395134), (0,2353140), (0,2261935), (0,1857363), (0,1714216), (4556101,1473485), (27531261,1385878), (47950828,887614), (67601781,775109), (85005020,409744), (100240681,0)],
  [(0,0), (0,3240808), (0,3240757), (0,3240699), (0,3240470), (0,3240275), (0,3239652), (0,3237871), (0,3236970), (0,3233009), (0,3229044), (0,3226573), (0,3220486), (0,3207941), (0,3190329), (0,3183127), (0,3156855), (0,3134936), (0,3122492), (0,3078526), (0,3043075), (0,2979392), (0,2871946), (0,2807233), (0,2771856), (0,2694653), (0,2652659), (0,2561454), (0,2156882), (0,2013735), (0,1773004), (6241498,1685397), (28718394,1187133), (49025456,1074628), (68311044,709263), (85304539,299519), (100240681,0)],
  [(0,0), (0,3732261), (0,3732210), (0,3732152), (0,3731923), (0,3731728), (0,3731105), (0,3729324), (0,3728423), (0,3724462), (0,3720497), (0,3718026), (0,3711939), (0,3699394), (0,3681782), (0,3674580), (0,3648308), (0,3626389), (0,3613945), (0,3569979), (0,3534528), (0,3470845), (0,3363399), (0,3298686), (0,3263309), (0,3186106), (0,3144112), (0,3052907), (0,2648335), (0,2505188), (0,2264457), (0,2176850), (7920084,1678586), (30284475,1566081), (50226172,1200716), (69102016,790972), (85795992,491453), (100240681,0)],
  [(0,0), (0,4277597), (0,4277546), (0,4277488), (0,4277259), (0,4277064), (0,4276441), (0,4274660), (0,4273759), (0,4269798), (0,4265833), (0,4263362), (0,4257275), (0,4244730), (0,4227118), (0,4219916), (0,4193644), (0,4171725), (0,4159281), (0,4115315), (0,4079864), (0,4016181), (0,3908735), (0,3844022), (0,3808645), (0,3731442), (0,3689448), (0,3598243), (0,3193671), (0,3050524), (0,2809793), (0,2722186), (0,2223922), (10031501,2111417), (32030527,1746052), (51562480,1336308), (70138805,1036789), (86341328,545336), (100240681,0)],
  [(0,0), (0,4472003), (0,4471952), (0,4471894), (0,4471665), (0,4471470), (0,4470847), (0,4469066), (0,4468165), (0,4464204), (0,4460239), (0,4457768), (0,4451681), (0,4439136), (0,4421524), (0,4414322), (0,4388050), (0,4366131), (0,4353687), (0,4309721), (0,4274270), (0,4210587), (0,4103141), (0,4038428), (0,4003051), (0,3925848), (0,3883854), (0,3792649), (0,3388077), (0,3244930), (0,3004199), (0,2916592), (0,2418328), (0,2305823), (11971959,1940458), (33561241,1530714), (52793675,1231195), (70878547,739742), (86535734,194406), (100240681,0)],
  [(0,0), (0,5545254), (0,5545203), (0,5545145), (0,5544916), (0,5544721), (0,5544098), (0,5542317), (0,5541416), (0,5537455), (0,5533490), (0,5531019), (0,5524932), (0,5512387), (0,5494775), (0,5487573), (0,5461301), (0,5439382), (0,5426938), (0,5382972), (0,5347521), (0,5283838), (0,5176392), (0,5111679), (0,5076302), (0,4999099), (0,4957105), (0,4865900), (0,4461328), (0,4318181), (0,4077450), (0,3989843), (0,3491579), (0,3379074), (0,3013709), (14575924,2603965), (35865687,2304446), (54606668,1812993), (72146204,1267657), (87608985,1073251), (100240681,0)],
  [(0,0), (0,5781190), (0,5781139), (0,5781081), (0,5780852), (0,5780657), (0,5780034), (0,5778253), (0,5777352), (0,5773391), (0,5769426), (0,5766955), (0,5760868), (0,5748323), (0,5730711), (0,5723509), (0,5697237), (0,5675318), (0,5662874), (0,5618908), (0,5583457), (0,5519774), (0,5412328), (0,5347615), (0,5312238), (0,5235035), (0,5193041), (0,5101836), (0,4697264), (0,4554117), (0,4313386), (0,4225779), (0,3727515), (0,3615010), (0,3249645), (0,2839901), (17116306,2540382), (37914616,2048929), (56110261,1503593), (73455391,1309187), (87844921,235936), (100240681,0)],
  [(0,0), (0,6275567), (0,6275516), (0,6275458), (0,6275229), (0,6275034), (0,6274411), (0,6272630), (0,6271729), (0,6267768), (0,6263803), (0,6261332), (0,6255245), (0,6242700), (0,6225088), (0,6217886), (0,6191614), (0,6169695), (0,6157251), (0,6113285), (0,6077834), (0,6014151), (0,5906705), (0,5841992), (0,5806615), (0,5729412), (0,5687418), (0,5596213), (0,5191641), (0,5048494), (0,4807763), (0,4720156), (0,4221892), (0,4109387), (0,3744022), (0,3334278), (0,3034759), (19659612,2543306), (39912586,1997970), (57913825,1803564), (74185704,730313), (88339298,494377), (100240681,0)],
  [(0,0), (0,6534320), (0,6534269), (0,6534211), (0,6533982), (0,6533787), (0,6533164), (0,6531383), (0,6530482), (0,6526521), (0,6522556), (0,6520085), (0,6513998), (0,6501453), (0,6483841), (0,6476639), (0,6450367), (0,6428448), (0,6416004), (0,6372038), (0,6336587), (0,6272904), (0,6165458), (0,6100745), (0,6065368), (0,5988165), (0,5946171), (0,5854966), (0,5450394), (0,5307247), (0,5066516), (0,4978909), (0,4480645), (0,4368140), (0,4002775), (0,3593031), (0,3293512), (215444,2802059), (21916335,2256723), (41974903,2062317), (58902891,989066), (74938834,753130), (88598051,258753), (100240681,0)],
  [(0,0), (0,8258821), (0,8258770), (0,8258712), (0,8258483), (0,8258288), (0,8257665), (0,8255884), (0,8254983), (0,8251022), (0,8247057), (0,8244586), (0,8238499), (0,8225954), (0,8208342), (0,8201140), (0,8174868), (0,8152949), (0,8140505), (0,8096539), (0,8061088), (0,7997405), (0,7889959), (0,7825246), (0,7789869), (0,7712666), (0,7670672), (0,7579467), (0,7174895), (0,7031748), (0,6791017), (0,6703410), (0,6205146), (0,6092641), (0,5727276), (0,5317532), (0,5018013), (0,4526560), (4196668,3981224), (25703153,3786818), (44688470,2713567), (61380522,2477631), (76922088,1983254), (90322552,1724501), (100240681,0)],
  [(0,0), (0,10304046), (0,10303995), (0,10303937), (0,10303708), (0,10303513), (0,10302890), (0,10301109), (0,10300208), (0,10296247), (0,10292282), (0,10289811), (0,10283724), (0,10271179), (0,10253567), (0,10246365), (0,10220093), (0,10198174), (0,10185730), (0,10141764), (0,10106313), (0,10042630), (0,9935184), (0,9870471), (0,9835094), (0,9757891), (0,9715897), (0,9624692), (0,9220120), (0,9076973), (0,8836242), (0,8748635), (0,8250371), (0,8137866), (0,7772501), (0,7362757), (0,7063238), (0,6571785), (0,6026449), (10028711,5832043), (30461945,4758792), (49211326,4522856), (65409001,4028479), (80691814,3769726), (92367777,2045225), (100240681,0)],
  [(0,0), (0,11063481), (0,11063430), (0,11063372), (0,11063143), (0,11062948), (0,11062325), (0,11060544), (0,11059643), (0,11055682), (0,11051717), (0,11049246), (0,11043159), (0,11030614), (0,11013002), (0,11005800), (0,10979528), (0,10957609), (0,10945165), (0,10901199), (0,10865748), (0,10802065), (0,10694619), (0,10629906), (0,10594529), (0,10517326), (0,10475332), (0,10384127), (0,9979555), (0,9836408), (0,9595677), (0,9508070), (0,9009806), (0,8897301), (0,8531936), (0,8122192), (0,7822673), (0,7331220), (0,6785884), (0,6591478), (15546938,5518227), (35744236,5282291), (53999240,4787914), (69938162,4529161), (83496474,2804660), (93127212,759435), (100240681,0)],
  [(0,0), (0,11458567), (0,11458516), (0,11458458), (0,11458229), (0,11458034), (0,11457411), (0,11455630), (0,11454729), (0,11450768), (0,11446803), (0,11444332), (0,11438245), (0,11425700), (0,11408088), (0,11400886), (0,11374614), (0,11352695), (0,11340251), (0,11296285), (0,11260834), (0,11197151), (0,11089705), (0,11024992), (0,10989615), (0,10912412), (0,10870418), (0,10779213), (0,10374641), (0,10231494), (0,9990763), (0,9903156), (0,9404892), (0,9292387), (0,8927022), (0,8517278), (0,8217759), (0,7726306), (0,7180970), (0,6986564), (279482,5913313), (21224315,5677377), (40927236,5183000), (58923487,4924247), (73137908,3199746), (84650995,1154521), (93522298,395086), (100240681,0)],
  [(0,0), (0,12280388), (0,12280337), (0,12280279), (0,12280050), (0,12279855), (0,12279232), (0,12277451), (0,12276550), (0,12272589), (0,12268624), (0,12266153), (0,12260066), (0,12247521), (0,12229909), (0,12222707), (0,12196435), (0,12174516), (0,12162072), (0,12118106), (0,12082655), (0,12018972), (0,11911526), (0,11846813), (0,11811436), (0,11734233), (0,11692239), (0,11601034), (0,11196462), (0,11053315), (0,10812584), (0,10724977), (0,10226713), (0,10114208), (0,9748843), (0,9339099), (0,9039580), (0,8548127), (0,8002791), (0,7808385), (0,6735134), (6778680,6499198), (27229136,6004821), (46673304,5746068), (62945054,4021567), (75114250,1976342), (85867902,1216907), (94344119,821821), (100240681,0)],
  [(0,0), (0,13595026), (0,13594975), (0,13594917), (0,13594688), (0,13594493), (0,13593870), (0,13592089), (0,13591188), (0,13587227), (0,13583262), (0,13580791), (0,13574704), (0,13562159), (0,13544547), (0,13537345), (0,13511073), (0,13489154), (0,13476710), (0,13432744), (0,13397293), (0,13333610), (0,13226164), (0,13161451), (0,13126074), (0,13048871), (0,13006877), (0,12915672), (0,12511100), (0,12367953), (0,12127222), (0,12039615), (0,11541351), (0,11428846), (0,11063481), (0,10653737), (0,10354218), (0,9862765), (0,9317429), (0,9123023), (0,8049772), (0,7813836), (14098139,7319459), (34289842,7060706), (52009509,5336205), (66236034,3290980), (77645795,2531545), (88004361,2136459), (95658757,1314638), (100240681,0)],
  [(0,0), (0,14055834), (0,14055783), (0,14055725), (0,14055496), (0,14055301), (0,14054678), (0,14052897), (0,14051996), (0,14048035), (0,14044070), (0,14041599), (0,14035512), (0,14022967), (0,14005355), (0,13998153), (0,13971881), (0,13949962), (0,13937518), (0,13893552), (0,13858101), (0,13794418), (0,13686972), (0,13622259), (0,13586882), (0,13509679), (0,13467685), (0,13376480), (0,12971908), (0,12828761), (0,12588030), (0,12500423), (0,12002159), (0,11889654), (0,11524289), (0,11114545), (0,10815026), (0,10323573), (0,9778237), (0,9583831), (0,8510580), (0,8274644), (0,7780267), (21619653,7521514), (40086855,5797013), (55761297,3751788), (69228387,2992353), (80243062,2597267), (89779807,1775446), (96119565,460808), (100240681,0)],
  [(0,0), (0,16538015), (0,16537964), (0,16537906), (0,16537677), (0,16537482), (0,16536859), (0,16535078), (0,16534177), (0,16530216), (0,16526251), (0,16523780), (0,16517693), (0,16505148), (0,16487536), (0,16480334), (0,16454062), (0,16432143), (0,16419699), (0,16375733), (0,16340282), (0,16276599), (0,16169153), (0,16104440), (0,16069063), (0,15991860), (0,15949866), (0,15858661), (0,15454089), (0,15310942), (0,15070211), (0,14982604), (0,14484340), (0,14371835), (0,14006470), (0,13596726), (0,13297207), (0,12805754), (0,12260418), (0,12066012), (0,10992761), (0,10756825), (0,10262448), (7449133,10003695), (29898847,8279194), (46320824,6233969), (61235831,5474534), (74307835,5079448), (84500689,4257627), (92722796,2942989), (98601746,2482181), (100240681,0)],
  [(0,0), (0,18176950), (0,18176899), (0,18176841), (0,18176612), (0,18176417), (0,18175794), (0,18174013), (0,18173112), (0,18169151), (0,18165186), (0,18162715), (0,18156628), (0,18144083), (0,18126471), (0,18119269), (0,18092997), (0,18071078), (0,18058634), (0,18014668), (0,17979217), (0,17915534), (0,17808088), (0,17743375), (0,17707998), (0,17630795), (0,17588801), (0,17497596), (0,17093024), (0,16949877), (0,16709146), (0,16621539), (0,16123275), (0,16010770), (0,15645405), (0,15235661), (0,14936142), (0,14444689), (0,13899353), (0,13704947), (0,12631696), (0,12395760), (0,11901383), (0,11642630), (17367262,9918129), (37771751,7872904), (53434293,7113469), (67954214,6718383), (80204397,5896562), (89082613,4581924), (96843912,4121116), (100240681,1638935)],
  [(0,0), (0,19934784), (0,19934733), (0,19934675), (0,19934446), (0,19934251), (0,19933628), (0,19931847), (0,19930946), (0,19926985), (0,19923020), (0,19920549), (0,19914462), (0,19901917), (0,19884305), (0,19877103), (0,19850831), (0,19828912), (0,19816468), (0,19772502), (0,19737051), (0,19673368), (0,19565922), (0,19501209), (0,19465832), (0,19388629), (0,19346635), (0,19255430), (0,18850858), (0,18707711), (0,18466980), (0,18379373), (0,17881109), (0,17768604), (0,17403239), (0,16993495), (0,16693976), (0,16202523), (0,15657187), (0,15462781), (0,14389530), (0,14153594), (0,13659217), (0,13400464), (290081,11675963), (26998000,9630738), (46643054,8871303), (61910510,8476217), (75608610,7654396), (86544155,6339758), (94961563,5878950), (100240681,3396769)],
  [(0,0), (0,21817133), (0,21817082), (0,21817024), (0,21816795), (0,21816600), (0,21815977), (0,21814196), (0,21813295), (0,21809334), (0,21805369), (0,21802898), (0,21796811), (0,21784266), (0,21766654), (0,21759452), (0,21733180), (0,21711261), (0,21698817), (0,21654851), (0,21619400), (0,21555717), (0,21448271), (0,21383558), (0,21348181), (0,21270978), (0,21228984), (0,21137779), (0,20733207), (0,20590060), (0,20349329), (0,20261722), (0,19763458), (0,19650953), (0,19285588), (0,18875844), (0,18576325), (0,18084872), (0,17539536), (0,17345130), (0,16271879), (0,16035943), (0,15541566), (0,15282813), (0,13558312), (11803168,11513087), (37751652,10753652), (57001620,10358566), (71447255,9536745), (83830717,8222107), (94305454,7761299), (100240681,5279118)],
  [(0,0), (0,22473242), (0,22473191), (0,22473133), (0,22472904), (0,22472709), (0,22472086), (0,22470305), (0,22469404), (0,22465443), (0,22461478), (0,22459007), (0,22452920), (0,22440375), (0,22422763), (0,22415561), (0,22389289), (0,22367370), (0,22354926), (0,22310960), (0,22275509), (0,22211826), (0,22104380), (0,22039667), (0,22004290), (0,21927087), (0,21885093), (0,21793888), (0,21389316), (0,21246169), (0,21005438), (0,20917831), (0,20419567), (0,20307062), (0,19941697), (0,19531953), (0,19232434), (0,18740981), (0,18195645), (0,18001239), (0,16927988), (0,16692052), (0,16197675), (0,15938922), (0,14214421), (0,12169196), (23212929,11409761), (48766327,11014675), (67194474,10192854), (80325471,8878216), (92248125,8417408), (100240681,5935227)],
  [(0,0), (0,24530571), (0,24530520), (0,24530462), (0,24530233), (0,24530038), (0,24529415), (0,24527634), (0,24526733), (0,24522772), (0,24518807), (0,24516336), (0,24510249), (0,24497704), (0,24480092), (0,24472890), (0,24446618), (0,24424699), (0,24412255), (0,24368289), (0,24332838), (0,24269155), (0,24161709), (0,24096996), (0,24061619), (0,23984416), (0,23942422), (0,23851217), (0,23446645), (0,23303498), (0,23062767), (0,22975160), (0,22476896), (0,22364391), (0,21999026), (0,21589282), (0,21289763), (0,20798310), (0,20252974), (0,20058568), (0,18985317), (0,18749381), (0,18255004), (0,17996251), (0,16271750), (0,14226525), (8764544,13467090), (36284933,13072004), (61016510,12250183), (78130019,10935545), (90800208,10474737), (100240681,7992556)],
  [(0,0), (0,25978488), (0,25978437), (0,25978379), (0,25978150), (0,25977955), (0,25977332), (0,25975551), (0,25974650), (0,25970689), (0,25966724), (0,25964253), (0,25958166), (0,25945621), (0,25928009), (0,25920807), (0,25894535), (0,25872616), (0,25860172), (0,25816206), (0,25780755), (0,25717072), (0,25609626), (0,25544913), (0,25509536), (0,25432333), (0,25390339), (0,25299134), (0,24894562), (0,24751415), (0,24510684), (0,24423077), (0,23924813), (0,23812308), (0,23446943), (0,23037199), (0,22737680), (0,22246227), (0,21700891), (0,21506485), (0,20433234), (0,20197298), (0,19702921), (0,19444168), (0,17719667), (0,15674442), (0,14915007), (23284465,14519921), (49983033,13698100), (73399972,12383462), (90052673,11922654), (100240681,9440473)],
  [(0,0), (0,26726023), (0,26725972), (0,26725914), (0,26725685), (0,26725490), (0,26724867), (0,26723086), (0,26722185), (0,26718224), (0,26714259), (0,26711788), (0,26705701), (0,26693156), (0,26675544), (0,26668342), (0,26642070), (0,26620151), (0,26607707), (0,26563741), (0,26528290), (0,26464607), (0,26357161), (0,26292448), (0,26257071), (0,26179868), (0,26137874), (0,26046669), (0,25642097), (0,25498950), (0,25258219), (0,25170612), (0,24672348), (0,24559843), (0,24194478), (0,23784734), (0,23485215), (0,22993762), (0,22448426), (0,22254020), (0,21180769), (0,20944833), (0,20450456), (0,20191703), (0,18467202), (0,16421977), (0,15662542), (10019144,15267456), (37730100,14445635), (63114030,13130997), (86070161,12670189), (100240681,10188008)],
  [(0,0), (0,30708535), (0,30708484), (0,30708426), (0,30708197), (0,30708002), (0,30707379), (0,30705598), (0,30704697), (0,30700736), (0,30696771), (0,30694300), (0,30688213), (0,30675668), (0,30658056), (0,30650854), (0,30624582), (0,30602663), (0,30590219), (0,30546253), (0,30510802), (0,30447119), (0,30339673), (0,30274960), (0,30239583), (0,30162380), (0,30120386), (0,30029181), (0,29624609), (0,29481462), (0,29240731), (0,29153124), (0,28654860), (0,28542355), (0,28176990), (0,27767246), (0,27467727), (0,26976274), (0,26430938), (0,26236532), (0,25163281), (0,24927345), (0,24432968), (0,24174215), (0,22449714), (0,20404489), (0,19645054), (0,19249968), (28447291,18428147), (54843609,17113509), (79766731,16652701), (100240681,14170520)],
  [(0,0), (0,37011965), (0,37011914), (0,37011856), (0,37011627), (0,37011432), (0,37010809), (0,37009028), (0,37008127), (0,37004166), (0,37000201), (0,36997730), (0,36991643), (0,36979098), (0,36961486), (0,36954284), (0,36928012), (0,36906093), (0,36893649), (0,36849683), (0,36814232), (0,36750549), (0,36643103), (0,36578390), (0,36543013), (0,36465810), (0,36423816), (0,36332611), (0,35928039), (0,35784892), (0,35544161), (0,35456554), (0,34958290), (0,34845785), (0,34480420), (0,34070676), (0,33771157), (0,33279704), (0,32734368), (0,32539962), (0,31466711), (0,31230775), (0,30736398), (0,30477645), (0,28753144), (0,26707919), (0,25948484), (0,25553398), (23384103,24731577), (51864230,23416939), (77799740,22956131), (100240681,20473950)],
  [(0,0), (0,38978956), (0,38978905), (0,38978847), (0,38978618), (0,38978423), (0,38977800), (0,38976019), (0,38975118), (0,38971157), (0,38967192), (0,38964721), (0,38958634), (0,38946089), (0,38928477), (0,38921275), (0,38895003), (0,38873084), (0,38860640), (0,38816674), (0,38781223), (0,38717540), (0,38610094), (0,38545381), (0,38510004), (0,38432801), (0,38390807), (0,38299602), (0,37895030), (0,37751883), (0,37511152), (0,37423545), (0,36925281), (0,36812776), (0,36447411), (0,36037667), (0,35738148), (0,35246695), (0,34701359), (0,34506953), (0,33433702), (0,33197766), (0,32703389), (0,32444636), (0,30720135), (0,28674910), (0,27915475), (0,27520389), (12348016,26698568), (48768033,25383930), (76787352,24923122), (100240681,22440941)],
  [(0,0), (0,39991344), (0,39991293), (0,39991235), (0,39991006), (0,39990811), (0,39990188), (0,39988407), (0,39987506), (0,39983545), (0,39979580), (0,39977109), (0,39971022), (0,39958477), (0,39940865), (0,39933663), (0,39907391), (0,39885472), (0,39873028), (0,39829062), (0,39793611), (0,39729928), (0,39622482), (0,39557769), (0,39522392), (0,39445189), (0,39403195), (0,39311990), (0,38907418), (0,38764271), (0,38523540), (0,38435933), (0,37937669), (0,37825164), (0,37459799), (0,37050055), (0,36750536), (0,36259083), (0,35713747), (0,35519341), (0,34446090), (0,34210154), (0,33715777), (0,33457024), (0,31732523), (0,29687298), (0,28927863), (0,28532777), (0,27710956), (38744334,26396318), (74703543,25935510), (100240681,23453329)],
  [(0,0), (0,42075153), (0,42075102), (0,42075044), (0,42074815), (0,42074620), (0,42073997), (0,42072216), (0,42071315), (0,42067354), (0,42063389), (0,42060918), (0,42054831), (0,42042286), (0,42024674), (0,42017472), (0,41991200), (0,41969281), (0,41956837), (0,41912871), (0,41877420), (0,41813737), (0,41706291), (0,41641578), (0,41606201), (0,41528998), (0,41487004), (0,41395799), (0,40991227), (0,40848080), (0,40607349), (0,40519742), (0,40021478), (0,39908973), (0,39543608), (0,39133864), (0,38834345), (0,38342892), (0,37797556), (0,37603150), (0,36529899), (0,36293963), (0,35799586), (0,35540833), (0,33816332), (0,31771107), (0,31011672), (0,30616586), (0,29794765), (27078173,28480127), (66763653,28019319), (100240681,25537138)],
  [(0,0), (0,50015043), (0,50014992), (0,50014934), (0,50014705), (0,50014510), (0,50013887), (0,50012106), (0,50011205), (0,50007244), (0,50003279), (0,50000808), (0,49994721), (0,49982176), (0,49964564), (0,49957362), (0,49931090), (0,49909171), (0,49896727), (0,49852761), (0,49817310), (0,49753627), (0,49646181), (0,49581468), (0,49546091), (0,49468888), (0,49426894), (0,49335689), (0,48931117), (0,48787970), (0,48547239), (0,48459632), (0,47961368), (0,47848863), (0,47483498), (0,47073754), (0,46774235), (0,46282782), (0,45737446), (0,45543040), (0,44469789), (0,44233853), (0,43739476), (0,43480723), (0,41756222), (0,39710997), (0,38951562), (0,38556476), (0,37734655), (16683529,36420017), (63037382,35959209), (100240681,33477028)],
  [(0,0), (0,53741314), (0,53741263), (0,53741205), (0,53740976), (0,53740781), (0,53740158), (0,53738377), (0,53737476), (0,53733515), (0,53729550), (0,53727079), (0,53720992), (0,53708447), (0,53690835), (0,53683633), (0,53657361), (0,53635442), (0,53622998), (0,53579032), (0,53543581), (0,53479898), (0,53372452), (0,53307739), (0,53272362), (0,53195159), (0,53153165), (0,53061960), (0,52657388), (0,52514241), (0,52273510), (0,52185903), (0,51687639), (0,51575134), (0,51209769), (0,50800025), (0,50500506), (0,50009053), (0,49463717), (0,49269311), (0,48196060), (0,47960124), (0,47465747), (0,47206994), (0,45482493), (0,43437268), (0,42677833), (0,42282747), (0,41460926), (8610338,40146288), (56369009,39685480), (100240681,37203299)],
  [(0,0), (0,60409687), (0,60409636), (0,60409578), (0,60409349), (0,60409154), (0,60408531), (0,60406750), (0,60405849), (0,60401888), (0,60397923), (0,60395452), (0,60389365), (0,60376820), (0,60359208), (0,60352006), (0,60325734), (0,60303815), (0,60291371), (0,60247405), (0,60211954), (0,60148271), (0,60040825), (0,59976112), (0,59940735), (0,59863532), (0,59821538), (0,59730333), (0,59325761), (0,59182614), (0,58941883), (0,58854276), (0,58356012), (0,58243507), (0,57878142), (0,57468398), (0,57168879), (0,56677426), (0,56132090), (0,55937684), (0,54864433), (0,54628497), (0,54134120), (0,53875367), (0,52150866), (0,50105641), (0,49346206), (0,48951120), (0,48129299), (4322523,46814661), (54964191,46353853), (100240681,43871672)],
  [(0,0), (0,61814505), (0,61814454), (0,61814396), (0,61814167), (0,61813972), (0,61813349), (0,61811568), (0,61810667), (0,61806706), (0,61802741), (0,61800270), (0,61794183), (0,61781638), (0,61764026), (0,61756824), (0,61730552), (0,61708633), (0,61696189), (0,61652223), (0,61616772), (0,61553089), (0,61445643), (0,61380930), (0,61345553), (0,61268350), (0,61226356), (0,61135151), (0,60730579), (0,60587432), (0,60346701), (0,60259094), (0,59760830), (0,59648325), (0,59282960), (0,58873216), (0,58573697), (0,58082244), (0,57536908), (0,57342502), (0,56269251), (0,56033315), (0,55538938), (0,55280185), (0,53555684), (0,51510459), (0,50751024), (0,50355938), (0,49534117), (0,48219479), (52081194,47758671), (100240681,45276490)],
  [(0,0), (0,64697502), (0,64697451), (0,64697393), (0,64697164), (0,64696969), (0,64696346), (0,64694565), (0,64693664), (0,64689703), (0,64685738), (0,64683267), (0,64677180), (0,64664635), (0,64647023), (0,64639821), (0,64613549), (0,64591630), (0,64579186), (0,64535220), (0,64499769), (0,64436086), (0,64328640), (0,64263927), (0,64228550), (0,64151347), (0,64109353), (0,64018148), (0,63613576), (0,63470429), (0,63229698), (0,63142091), (0,62643827), (0,62531322), (0,62165957), (0,61756213), (0,61456694), (0,60965241), (0,60419905), (0,60225499), (0,59152248), (0,58916312), (0,58421935), (0,58163182), (0,56438681), (0,54393456), (0,53634021), (0,53238935), (0,52417114), (0,51102476), (47569072,50641668), (100240681,48159487)],
  [(0,0), (0,69209624), (0,69209573), (0,69209515), (0,69209286), (0,69209091), (0,69208468), (0,69206687), (0,69205786), (0,69201825), (0,69197860), (0,69195389), (0,69189302), (0,69176757), (0,69159145), (0,69151943), (0,69125671), (0,69103752), (0,69091308), (0,69047342), (0,69011891), (0,68948208), (0,68840762), (0,68776049), (0,68740672), (0,68663469), (0,68621475), (0,68530270), (0,68125698), (0,67982551), (0,67741820), (0,67654213), (0,67155949), (0,67043444), (0,66678079), (0,66268335), (0,65968816), (0,65477363), (0,64932027), (0,64737621), (0,63664370), (0,63428434), (0,62934057), (0,62675304), (0,60950803), (0,58905578), (0,58146143), (0,57751057), (0,56929236), (0,55614598), (41190678,55153790), (100240681,52671609)],
  [(0,0), (0,75588018), (0,75587967), (0,75587909), (0,75587680), (0,75587485), (0,75586862), (0,75585081), (0,75584180), (0,75580219), (0,75576254), (0,75573783), (0,75567696), (0,75555151), (0,75537539), (0,75530337), (0,75504065), (0,75482146), (0,75469702), (0,75425736), (0,75390285), (0,75326602), (0,75219156), (0,75154443), (0,75119066), (0,75041863), (0,74999869), (0,74908664), (0,74504092), (0,74360945), (0,74120214), (0,74032607), (0,73534343), (0,73421838), (0,73056473), (0,72646729), (0,72347210), (0,71855757), (0,71310421), (0,71116015), (0,70042764), (0,69806828), (0,69312451), (0,69053698), (0,67329197), (0,65283972), (0,64524537), (0,64129451), (0,63307630), (0,61992992), (36125045,61532184), (100240681,59050003)],
  [(0,0), (0,80653651), (0,80653600), (0,80653542), (0,80653313), (0,80653118), (0,80652495), (0,80650714), (0,80649813), (0,80645852), (0,80641887), (0,80639416), (0,80633329), (0,80620784), (0,80603172), (0,80595970), (0,80569698), (0,80547779), (0,80535335), (0,80491369), (0,80455918), (0,80392235), (0,80284789), (0,80220076), (0,80184699), (0,80107496), (0,80065502), (0,79974297), (0,79569725), (0,79426578), (0,79185847), (0,79098240), (0,78599976), (0,78487471), (0,78122106), (0,77712362), (0,77412843), (0,76921390), (0,76376054), (0,76181648), (0,75108397), (0,74872461), (0,74378084), (0,74119331), (0,72394830), (0,70349605), (0,69590170), (0,69195084), (0,68373263), (0,67058625), (30808969,66597817), (100240681,64115636)],
  [(0,0), (0,85969727), (0,85969676), (0,85969618), (0,85969389), (0,85969194), (0,85968571), (0,85966790), (0,85965889), (0,85961928), (0,85957963), (0,85955492), (0,85949405), (0,85936860), (0,85919248), (0,85912046), (0,85885774), (0,85863855), (0,85851411), (0,85807445), (0,85771994), (0,85708311), (0,85600865), (0,85536152), (0,85500775), (0,85423572), (0,85381578), (0,85290373), (0,84885801), (0,84742654), (0,84501923), (0,84414316), (0,83916052), (0,83803547), (0,83438182), (0,83028438), (0,82728919), (0,82237466), (0,81692130), (0,81497724), (0,80424473), (0,80188537), (0,79694160), (0,79435407), (0,77710906), (0,75665681), (0,74906246), (0,74511160), (0,73689339), (0,72374701), (27121778,71913893), (100240681,69431712)],
  [(0,0), (0,89656918), (0,89656867), (0,89656809), (0,89656580), (0,89656385), (0,89655762), (0,89653981), (0,89653080), (0,89649119), (0,89645154), (0,89642683), (0,89636596), (0,89624051), (0,89606439), (0,89599237), (0,89572965), (0,89551046), (0,89538602), (0,89494636), (0,89459185), (0,89395502), (0,89288056), (0,89223343), (0,89187966), (0,89110763), (0,89068769), (0,88977564), (0,88572992), (0,88429845), (0,88189114), (0,88101507), (0,87603243), (0,87490738), (0,87125373), (0,86715629), (0,86416110), (0,85924657), (0,85379321), (0,85184915), (0,84111664), (0,83875728), (0,83381351), (0,83122598), (0,81398097), (0,79352872), (0,78593437), (0,78198351), (0,77376530), (0,76061892), (21370185,75601084), (100240681,73118903)],
  [(0,0), (0,95408511), (0,95408460), (0,95408402), (0,95408173), (0,95407978), (0,95407355), (0,95405574), (0,95404673), (0,95400712), (0,95396747), (0,95394276), (0,95388189), (0,95375644), (0,95358032), (0,95350830), (0,95324558), (0,95302639), (0,95290195), (0,95246229), (0,95210778), (0,95147095), (0,95039649), (0,94974936), (0,94939559), (0,94862356), (0,94820362), (0,94729157), (0,94324585), (0,94181438), (0,93940707), (0,93853100), (0,93354836), (0,93242331), (0,92876966), (0,92467222), (0,92167703), (0,91676250), (0,91130914), (0,90936508), (0,89863257), (0,89627321), (0,89132944), (0,88874191), (0,87149690), (0,85104465), (0,84345030), (0,83949944), (0,83128123), (0,81813485), (13276219,81352677), (100240681,78870496)],
  [(0,0), (0,103502477), (0,103502426), (0,103502368), (0,103502139), (0,103501944), (0,103501321), (0,103499540), (0,103498639), (0,103494678), (0,103490713), (0,103488242), (0,103482155), (0,103469610), (0,103451998), (0,103444796), (0,103418524), (0,103396605), (0,103384161), (0,103340195), (0,103304744), (0,103241061), (0,103133615), (0,103068902), (0,103033525), (0,102956322), (0,102914328), (0,102823123), (0,102418551), (0,102275404), (0,102034673), (0,101947066), (0,101448802), (0,101336297), (0,100970932), (0,100561188), (0,100261669), (0,99770216), (0,99224880), (0,99030474), (0,97957223), (0,97721287), (0,97226910), (0,96968157), (0,95243656), (0,93198431), (0,92438996), (0,92043910), (0,91222089), (0,89907451), (9041366,89446643), (100240681,86964462)],
  [(0,0), (0,107737330), (0,107737279), (0,107737221), (0,107736992), (0,107736797), (0,107736174), (0,107734393), (0,107733492), (0,107729531), (0,107725566), (0,107723095), (0,107717008), (0,107704463), (0,107686851), (0,107679649), (0,107653377), (0,107631458), (0,107619014), (0,107575048), (0,107539597), (0,107475914), (0,107368468), (0,107303755), (0,107268378), (0,107191175), (0,107149181), (0,107057976), (0,106653404), (0,106510257), (0,106269526), (0,106181919), (0,105683655), (0,105571150), (0,105205785), (0,104796041), (0,104496522), (0,104005069), (0,103459733), (0,103265327), (0,102192076), (0,101956140), (0,101461763), (0,101203010), (0,99478509), (0,97433284), (0,96673849), (0,96278763), (0,95456942), (0,94142304), (183152,93681496), (100240681,91199315)],
  [(0,0), (0,116595544), (0,116595493), (0,116595435), (0,116595206), (0,116595011), (0,116594388), (0,116592607), (0,116591706), (0,116587745), (0,116583780), (0,116581309), (0,116575222), (0,116562677), (0,116545065), (0,116537863), (0,116511591), (0,116489672), (0,116477228), (0,116433262), (0,116397811), (0,116334128), (0,116226682), (0,116161969), (0,116126592), (0,116049389), (0,116007395), (0,115916190), (0,115511618), (0,115368471), (0,115127740), (0,115040133), (0,114541869), (0,114429364), (0,114063999), (0,113654255), (0,113354736), (0,112863283), (0,112317947), (0,112123541), (0,111050290), (0,110814354), (0,110319977), (0,110061224), (0,108336723), (0,106291498), (0,105532063), (0,105136977), (0,104315156), (0,103000518), (0,102539710), (100240681,100057529)]
]

private def targetRows3 : List (ℕ × ℕ × ℕ) := [
  (51,156659319,256900000)
]

private theorem primesUsed3_complete (p : ℕ) (h5 : 5 < p) (hlim : p ≤ 418) (hp : p.Prime) :
    p ∈ primesUsed.take 77 := by
  have htab : ∀ i : Fin 419, 5 < i.val → i.val.Prime → i.val ∈ primesUsed.take 77 := by decide +kernel
  exact htab ⟨p, by omega⟩ h5 hp

private theorem valid_steps3 : validChain [(guardVal3, 0)] stepsData3 = true := by decide +kernel

private theorem compat_steps3 : compatible 51 baseFn 1 (dsUsed.take 77) stepsData3 = true := by decide +kernel

private theorem rows_meta3 : ∀ x ∈ targetRows3,
    x.1 ≤ 51 ∧ x.2.1 = baseFn x.1 ∧ x.2.1 ≤ x.2.2 ∧
    x.2.2 - x.2.1 < 4294967295 ∧
    x.1 < (terminal [(guardVal3, 0)] stepsData3).length ∧
    (slot (terminal [(guardVal3, 0)] stepsData3) x.1).1 = x.2.2 - x.2.1 ∧
    x.2.2 - 1 - baseFn (x.1 - 1) < (418 + 1) ^ 4 / 240 := by
  decide +kernel

private def totalGaps3 : ℕ :=
  let out := finalRow stepsData3
  (targetRows3.map (fun x => multFn x.1 * ((x.2.2 - x.2.1) - ones (x.2.2 - x.2.1) (field out x.1)))).sum

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem totalGaps3_val : totalGaps3 = 141469468 := by
  decide +kernel

open Classical in
private theorem group_sum3 :
    (targetRows3.map (fun x => multFn x.1 *
      ((Finset.Ico x.2.1 x.2.2).filter (fun q =>
        ¬ ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
          (∑ p ∈ s, p ^ 4 / 240) = q)).card)).sum = 141469468 := by
  have hmap : targetRows3.map (fun x => multFn x.1 *
      ((Finset.Ico x.2.1 x.2.2).filter (fun q =>
        ¬ ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
          (∑ p ∈ s, p ^ 4 / 240) = q)).card) =
      targetRows3.map (fun x => multFn x.1 *
        ((x.2.2 - x.2.1) - ones (x.2.2 - x.2.1) (field (finalRow stepsData3) x.1))) := by
    apply List.map_congr_left
    intro x hx
    obtain ⟨hkK, hlo, hle, hcap, hpres, hslot, hmaxw⟩ := rows_meta3 x hx
    rw [group_row_gap_eq (by omega) (by decide) valid_steps3 compat_steps3
      primesUsed3_complete hkK hlo hle hcap hpres hslot hmaxw]
  rw [hmap]
  exact totalGaps3_val


end OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H3

open Classical in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H1_R2.H3 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H1_R2.H3
  change ((OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H3.targetRows1 ++
    OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H3.targetRows2 ++
    OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H3.targetRows3).map (fun x =>
      OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H3.multFn x.1 *
        ((Finset.Ico x.2.1 x.2.2).filter (fun q =>
          ¬ ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
            (∑ p ∈ s, p ^ 4 / 240) = q)).card)).sum = 1049446269
  simp only [List.map_append, List.sum_append]
  rw [OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H3.group_sum1,
    OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H3.group_sum2,
    OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H3.group_sum3]

