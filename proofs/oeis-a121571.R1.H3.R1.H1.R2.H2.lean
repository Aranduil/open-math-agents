import OMAReductions.R_oeis_a121571_R1_H3_R1_H1_R2

-- Proof of oeis-a121571.R1.H3.R1.H1.R2.H2 using shifted windowed subset-sum DP
-- and broadword popcount adapted from PR #231961.
-- Credit: @Oceanswave, @vmancier
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/231961

namespace OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H2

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

private def primesUsed : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347]
private def baseTable : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061]
private def guardVal : ℕ := 54594939

set_option maxRecDepth 25000 in
private def stepsData : List Shape := [
  [(46336118,0), (54594939,0)],
  [(36032123,0), (46336169,51), (54594939,0)],
  [(24968751,0), (36032232,109), (46336227,58), (54594939,0)],
  [(13510522,0), (24969089,338), (36032519,287), (46336456,229), (54594939,0)],
  [(4054513,0), (13511055,533), (24969571,482), (36032943,424), (46336651,195), (54594939,0)],
  [(3997988,0), (4055669,1156), (13512160,1105), (24970618,1047), (36033761,818), (46337274,623), (54594939,0)],
  [(3916972,0), (4000925,2937), (4058555,2886), (13514988,2828), (24973217,2599), (36036165,2404), (46339055,1781), (54594939,0)],
  [(3814938,0), (3920810,3838), (4004712,3787), (4062284,3729), (13518488,3500), (24976522,3305), (36038847,2682), (46339956,901), (54594939,0)],
  [(3704421,0), (3822737,7799), (3928558,7748), (4012402,7690), (4069745,7461), (13525754,7266), (24983165,6643), (36043709,4862), (46343917,3961), (54594939,0)],
  [(3553903,0), (3716185,11764), (3834450,11713), (3940213,11655), (4023828,11426), (4080976,11231), (13536362,10608), (24991992,8827), (36051635,7926), (46347882,3965), (54594939,0)],
  [(3370405,0), (3568138,14235), (3730369,14184), (3848576,14126), (3954110,13897), (4037530,13702), (4094055,13079), (13547660,11298), (25002389,10397), (36058071,6436), (46350353,2471), (54594939,0)],
  [(3129311,0), (3390727,20322), (3588409,20271), (3750582,20213), (3868560,19984), (3973899,19789), (4056696,19166), (4111440,17385), (13564144,16484), (25014912,12523), (36066629,8558), (46356440,6087), (54594939,0)],
  [(2793316,0), (3162178,32867), (3423543,32816), (3621167,32758), (3783111,32529), (3900894,32334), (4005610,31711), (4086626,29930), (4140469,29029), (13589212,25068), (25036015,21103), (36085261,18632), (46368985,12545), (54594939,0)],
  [(2410220,0), (2843795,50479), (3212606,50428), (3473913,50370), (3671308,50141), (3833057,49946), (3950217,49323), (4053152,47542), (4133267,46641), (4183149,42680), (13627927,38715), (25072259,36244), (36115418,30157), (46386597,17612), (54594939,0)],
  [(1998949,0), (2467901,57681), (2901425,57630), (3270178,57572), (3531256,57343), (3728456,57148), (3889582,56525), (4004961,54744), (4106995,53843), (4183149,49882), (4111742,45917), (13671373,43446), (25109618,37359), (36140232,24814), (46393799,7202), (54594939,0)],
  [(1536747,0), (2082902,83953), (2551803,83902), (2985269,83844), (3353793,83615), (3614676,83420), (3811253,82797), (3970598,81016), (4085076,80115), (4183149,76154), (2071375,72189), (4181460,69718), (13735004,63631), (25160704,51086), (36173706,33474), (46420071,26272), (54594939,0)],
  [(1054470,0), (1642619,105872), (2188723,105821), (2657566,105763), (3090803,105534), (3459132,105339), (3719392,104716), (3914188,102935), (4072632,102034), (4183149,98073), (2071375,94108), (1757130,91637), (4267010,85550), (13808009,73005), (25216097,55393), (36221897,48191), (46441990,21919), (54594939,0)],
  [(493432,0), (1172786,118316), (1760884,118265), (2306930,118207), (2775544,117978), (3208586,117783), (3576292,117160), (3834771,115379), (4028666,114478), (4183149,110517), (2071375,106552), (1757130,104081), (1646294,97994), (4352459,85449), (13875846,67837), (25276732,60635), (36256260,34363), (46454434,12444), (54594939,0)],
  [(0,0), (655714,162282), (1335017,162231), (1923057,162173), (2468874,161944), (2937293,161749), (3369712,161126), (3735637,159345), (3993215,158444), (4183149,154483), (2071375,150518), (1757130,148047), (1636798,141960), (1775709,129415), (4464262,111803), (13980447,104601), (25355061,78329), (36312670,56410), (46498400,43966), (54594939,0)],
  [(0,0), (0,197733), (853396,197682), (1532641,197624), (2120452,197395), (2666074,197200), (3133870,196577), (3564508,194796), (3929532,193895), (4183149,189934), (2071375,185969), (1757130,183498), (1636798,177411), (1603921,164866), (1922963,147254), (4604314,140052), (14094227,113780), (25446922,91861), (36392087,79417), (46533851,35451), (54594939,0)],
  [(0,0), (0,261416), (30886,261365), (1114703,261307), (1793719,261078), (2381335,260883), (2926334,260260), (3392349,258479), (3822086,257578), (4183149,253617), (2071375,249652), (1757130,247181), (1636798,241094), (1603921,228549), (1653432,210937), (2126698,203735), (4781777,177463), (14249771,155544), (25590022,143100), (36491221,99134), (46597534,63683), (54594939,0)],
  [(0,0), (0,368862), (0,368811), (399639,368753), (1483227,368524), (2162048,368329), (2749041,367706), (3292259,365925), (3757373,365024), (4183149,361063), (2071375,357098), (1757130,354627), (1636798,348540), (1603921,335995), (1653432,318383), (1895741,311181), (2411607,284909), (5044767,262990), (14500317,250546), (25796602,206580), (36662350,171129), (46704980,107446), (54594939,0)],
  [(0,0), (0,433575), (0,433524), (0,433466), (832876,433237), (1916269,433042), (2594467,432419), (3179679,430638), (3721996,429737), (4183149,425776), (2071375,421811), (1757130,419340), (1636798,413253), (1603921,400708), (1653432,383096), (1895741,375894), (2029128,349622), (2739310,327703), (5360026,315259), (14771610,271293), (26032444,235842), (36834509,172159), (46769693,64713), (54594939,0)],
  [(0,0), (0,468952), (0,468901), (0,468843), (74755,468614), (1301295,468419), (2384065,467796), (3060482,466015), (3644793,465114), (4183149,461153), (2071375,457188), (1757130,454717), (1636798,448630), (1603921,436085), (1653432,418473), (1895741,411271), (2011778,384999), (2392208,363080), (3089946,350636), (5666696,306670), (15042829,271219), (26239980,207536), (36934599,100090), (46805070,35377), (54594939,0)],
  [(0,0), (0,546155), (0,546104), (0,546046), (0,545817), (620377,545622), (1846294,544999), (2927283,543218), (3602799,542317), (4183149,538356), (2071375,534391), (1757130,531920), (1636798,525833), (1603921,513288), (1653432,495676), (1895741,488474), (2011778,462202), (2317737,440283), (2820047,427839), (3473819,383873), (6015118,348422), (15327568,284739), (26417273,177293), (37047179,112580), (46882273,77203), (54594939,0)],
  [(0,0), (0,588149), (0,588098), (0,588040), (0,587811), (0,587616), (1207370,586993), (2431506,585212), (3511594,584311), (4183149,580350), (2071375,576385), (1757130,573914), (1636798,567827), (1603921,555282), (1653432,537670), (1895741,530468), (2011778,504196), (2305896,482277), (2787570,469833), (3245914,425867), (3864235,390416), (6341851,326733), (15546855,219287), (26571847,154574), (37166376,119197), (46924267,41994), (54594939,0)],
  [(0,0), (0,679354), (0,679303), (0,679245), (0,679016), (0,678821), (418920,678198), (1883787,676417), (3107022,675516), (4183149,671555), (2071375,667590), (1757130,665119), (1636798,659032), (1603921,646487), (1653432,628875), (1895741,621673), (2011778,595401), (2305896,573482), (2787570,561038), (3225278,517072), (3727535,481621), (4282173,417938), (6652343,310492), (15792634,245779), (26782249,210402), (37299575,133199), (47015472,91205), (54594939,0)],
  [(0,0), (0,1083926), (0,1083875), (0,1083817), (0,1083588), (0,1083393), (0,1082770), (1499909,1080989), (2963875,1080088), (4183149,1076127), (2071375,1072162), (1757130,1069691), (1636798,1063604), (1603921,1051059), (1653432,1033447), (1895741,1026245), (2011778,999973), (2305896,978054), (2787570,965610), (3225278,921644), (3727535,886193), (4166109,822510), (4997237,715064), (7302694,650351), (16407608,614974), (27320020,537771), (37795352,495777), (47420044,404572), (54594939,0)],
  [(0,0), (0,1227073), (0,1227022), (0,1226964), (0,1226735), (0,1226540), (0,1225917), (1171571,1224136), (2723144,1223235), (4183149,1219274), (2071375,1215309), (1757130,1212838), (1636798,1206751), (1603921,1194206), (1653432,1176594), (1895741,1169392), (2011778,1143120), (2305896,1121201), (2787570,1108757), (3225278,1064791), (3727535,1029340), (4166109,965657), (4997237,858211), (5663652,793498), (8060815,758121), (17088526,680918), (27958944,638924), (38343071,547719), (47563191,143147), (54594939,0)],
  [(0,0), (0,1467804), (0,1467753), (0,1467695), (0,1467466), (0,1467271), (0,1466648), (585700,1464867), (2635537,1463966), (4183149,1460005), (2071375,1456040), (1757130,1453569), (1636798,1447482), (1603921,1434937), (1653432,1417325), (1895741,1410123), (2011778,1383851), (2305896,1361932), (2787570,1349488), (3225278,1305522), (3727535,1270071), (4166109,1206388), (4997237,1098942), (5663652,1034229), (6494690,998852), (8982464,921649), (17968181,879655), (28747394,788450), (38726949,383878), (47803922,240731), (54594939,0)],
  [(0,0), (0,1555411), (0,1555360), (0,1555302), (0,1555073), (0,1554878), (0,1554255), (0,1552474), (2137273,1551573), (4183149,1547612), (2071375,1543647), (1757130,1541176), (1636798,1535089), (1603921,1522544), (1653432,1504932), (1895741,1497730), (2011778,1471458), (2305896,1449539), (2787570,1437095), (3225278,1393129), (3727535,1357678), (4166109,1293995), (4997237,1186549), (5663652,1121836), (6494690,1086459), (7248525,1009256), (9949726,967262), (18844238,876057), (29218879,471485), (39055287,328338), (47891529,87607), (54594939,0)],
  [(0,0), (0,2053675), (0,2053624), (0,2053566), (0,2053337), (0,2053142), (0,2052519), (0,2050738), (2024768,2049837), (4183149,2045876), (2071375,2041911), (1757130,2039440), (1636798,2033353), (1603921,2020808), (1653432,2003196), (1895741,1995994), (2011778,1969722), (2305896,1947803), (2787570,1935359), (3225278,1891393), (3727535,1855942), (4166109,1792259), (4997237,1684813), (5663652,1620100), (6494690,1584723), (7248525,1507520), (8460366,1465526), (11324047,1374321), (19813987,969749), (30045481,826602), (39641158,585871), (48389793,498264), (54594939,0)],
  [(0,0), (0,2166180), (0,2166129), (0,2166071), (0,2165842), (0,2165647), (0,2165024), (0,2163243), (1659403,2162342), (4183149,2158381), (2071375,2154416), (1757130,2151945), (1636798,2145858), (1603921,2133313), (1653432,2115701), (1895741,2108499), (2011778,2082227), (2305896,2060308), (2787570,2047864), (3225278,2003898), (3727535,1968447), (4166109,1904764), (4997237,1797318), (5663652,1732605), (6494690,1697228), (7248525,1620025), (8460366,1578031), (9681002,1486826), (12406301,1082254), (20753094,939107), (30743857,698376), (40251927,610769), (48502298,112505), (54594939,0)],
  [(0,0), (0,2531545), (0,2531494), (0,2531436), (0,2531207), (0,2531012), (0,2530389), (0,2528608), (1249659,2527707), (4183149,2523746), (2071375,2519781), (1757130,2517310), (1636798,2511223), (1603921,2498678), (1653432,2481066), (1895741,2473864), (2011778,2447592), (2305896,2425673), (2787570,2413229), (3225278,2369263), (3727535,2333812), (4166109,2270129), (4997237,2162683), (5663652,2097970), (6494690,2062593), (7248525,1985390), (8460366,1943396), (9681002,1852191), (10797066,1447619), (13710773,1304472), (21816835,1063741), (31719991,976134), (40729797,477870), (48867663,365365), (54594939,0)],
  [(0,0), (0,2941289), (0,2941238), (0,2941180), (0,2940951), (0,2940756), (0,2940133), (0,2938352), (950140,2937451), (4183149,2933490), (2071375,2929525), (1757130,2927054), (1636798,2920967), (1603921,2908422), (1653432,2890810), (1895741,2883608), (2011778,2857336), (2305896,2835417), (2787570,2822973), (3225278,2779007), (3727535,2743556), (4166109,2679873), (4997237,2572427), (5663652,2507714), (6494690,2472337), (7248525,2395134), (8460366,2353140), (9681002,2261935), (10797066,1857363), (12369983,1714216), (15184258,1473485), (23202713,1385878), (32607605,887614), (41504906,775109), (49277407,409744), (54594939,0)],
  [(0,0), (0,3240808), (0,3240757), (0,3240699), (0,3240470), (0,3240275), (0,3239652), (0,3237871), (458687,3236970), (4183149,3233009), (2071375,3229044), (1757130,3226573), (1636798,3220486), (1603921,3207941), (1653432,3190329), (1895741,3183127), (2011778,3156855), (2305896,3134936), (2787570,3122492), (3225278,3078526), (3727535,3043075), (4166109,2979392), (4997237,2871946), (5663652,2807233), (6494690,2771856), (7248525,2694653), (8460366,2652659), (9681002,2561454), (10797066,2156882), (12369983,2013735), (13802169,1773004), (16869655,1685397), (24389846,1187133), (33682233,1074628), (42214169,709263), (49576926,299519), (54594939,0)],
  [(0,0), (0,3732261), (0,3732210), (0,3732152), (0,3731923), (0,3731728), (0,3731105), (0,3729324), (0,3728423), (4183149,3724462), (2071375,3720497), (1757130,3718026), (1636798,3711939), (1603921,3699394), (1653432,3681782), (1895741,3674580), (2011778,3648308), (2305896,3626389), (2787570,3613945), (3225278,3569979), (3727535,3534528), (4166109,3470845), (4997237,3363399), (5663652,3298686), (6494690,3263309), (7248525,3186106), (8460366,3144112), (9681002,3052907), (10797066,2648335), (12369983,2505188), (13802169,2264457), (15446748,2176850), (18548241,1678586), (25955927,1566081), (34882949,1200716), (43005141,790972), (50068379,491453), (54594939,0)],
  [(0,0), (0,4277597), (0,4277546), (0,4277488), (0,4277259), (0,4277064), (0,4276441), (0,4274660), (0,4273759), (4183149,4269798), (2071375,4265833), (1757130,4263362), (1636798,4257275), (1603921,4244730), (1653432,4227118), (1895741,4219916), (2011778,4193644), (2305896,4171725), (2787570,4159281), (3225278,4115315), (3727535,4079864), (4166109,4016181), (4997237,3908735), (5663652,3844022), (6494690,3808645), (7248525,3731442), (8460366,3689448), (9681002,3598243), (10797066,3193671), (12369983,3050524), (13802169,2809793), (15446748,2722186), (17093063,2223922), (20659658,2111417), (27701979,1746052), (36219257,1336308), (44041930,1036789), (50613715,545336), (54594939,0)],
  [(0,0), (0,4472003), (0,4471952), (0,4471894), (0,4471665), (0,4471470), (0,4470847), (0,4469066), (0,4468165), (4183149,4464204), (2071375,4460239), (1757130,4457768), (1636798,4451681), (1603921,4439136), (1653432,4421524), (1895741,4414322), (2011778,4388050), (2305896,4366131), (2787570,4353687), (3225278,4309721), (3727535,4274270), (4166109,4210587), (4997237,4103141), (5663652,4038428), (6494690,4003051), (7248525,3925848), (8460366,3883854), (9681002,3792649), (10797066,3388077), (12369983,3244930), (13802169,3004199), (15446748,2916592), (17093063,2418328), (19026873,2305823), (22600116,1940458), (29232693,1530714), (37450452,1231195), (44781672,739742), (50808121,194406), (54594939,0)],
  [(0,0), (0,5545254), (0,5545203), (0,5545145), (0,5544916), (0,5544721), (0,5544098), (0,5542317), (0,5541416), (4183149,5537455), (2071375,5533490), (1757130,5531019), (1636798,5524932), (1603921,5512387), (1653432,5494775), (1895741,5487573), (2011778,5461301), (2305896,5439382), (2787570,5426938), (3225278,5382972), (3727535,5347521), (4166109,5283838), (4997237,5176392), (5663652,5111679), (6494690,5076302), (7248525,4999099), (8460366,4957105), (9681002,4865900), (10797066,4461328), (12369983,4318181), (13802169,4077450), (15446748,3989843), (17093063,3491579), (19026873,3379074), (21395318,3013709), (25204081,2603965), (31537139,2304446), (39263445,1812993), (46049329,1267657), (51881372,1073251), (54594939,0)],
  [(0,0), (0,5781190), (0,5781139), (0,5781081), (0,5780852), (0,5780657), (0,5780034), (0,5778253), (0,5777352), (4183149,5773391), (2071375,5769426), (1757130,5766955), (1636798,5760868), (1603921,5748323), (1653432,5730711), (1895741,5723509), (2011778,5697237), (2305896,5675318), (2787570,5662874), (3225278,5618908), (3727535,5583457), (4166109,5519774), (4997237,5412328), (5663652,5347615), (6494690,5312238), (7248525,5235035), (8460366,5193041), (9681002,5101836), (10797066,4697264), (12369983,4554117), (13802169,4313386), (15446748,4225779), (17093063,3727515), (19026873,3615010), (21395318,3249645), (24054019,2839901), (27744463,2540382), (33586068,2048929), (40767038,1503593), (47358516,1309187), (52117308,235936), (54594939,0)],
  [(0,0), (0,6275567), (0,6275516), (0,6275458), (0,6275229), (0,6275034), (0,6274411), (0,6272630), (0,6271729), (4183149,6267768), (2071375,6263803), (1757130,6261332), (1636798,6255245), (1603921,6242700), (1653432,6225088), (1895741,6217886), (2011778,6191614), (2305896,6169695), (2787570,6157251), (3225278,6113285), (3727535,6077834), (4166109,6014151), (4997237,5906705), (5663652,5841992), (6494690,5806615), (7248525,5729412), (8460366,5687418), (9681002,5596213), (10797066,5191641), (12369983,5048494), (13802169,4807763), (15446748,4720156), (17093063,4221892), (19026873,4109387), (21395318,3744022), (24054019,3334278), (27013201,3034759), (30287769,2543306), (35584038,1997970), (42570602,1803564), (48088829,730313), (52611685,494377), (54594939,0)],
  [(0,0), (0,6534320), (0,6534269), (0,6534211), (0,6533982), (0,6533787), (0,6533164), (0,6531383), (0,6530482), (4183149,6526521), (2071375,6522556), (1757130,6520085), (1636798,6513998), (1603921,6501453), (1653432,6483841), (1895741,6476639), (2011778,6450367), (2305896,6428448), (2787570,6416004), (3225278,6372038), (3727535,6336587), (4166109,6272904), (4997237,6165458), (5663652,6100745), (6494690,6065368), (7248525,5988165), (8460366,5946171), (9681002,5854966), (10797066,5450394), (12369983,5307247), (13802169,5066516), (15446748,4978909), (17093063,4480645), (19026873,4368140), (21395318,4002775), (24054019,3593031), (27013201,3293512), (29180930,2802059), (32544492,2256723), (37646355,2062317), (43559668,989066), (48841959,753130), (52870438,258753), (54594939,0)],
  [(0,0), (0,8258821), (0,8258770), (0,8258712), (0,8258483), (0,8258288), (0,8257665), (0,8255884), (0,8254983), (4183149,8251022), (2071375,8247057), (1757130,8244586), (1636798,8238499), (1603921,8225954), (1653432,8208342), (1895741,8201140), (2011778,8174868), (2305896,8152949), (2787570,8140505), (3225278,8096539), (3727535,8061088), (4166109,7997405), (4997237,7889959), (5663652,7825246), (6494690,7789869), (7248525,7712666), (8460366,7670672), (9681002,7579467), (10797066,7174895), (12369983,7031748), (13802169,6791017), (15446748,6703410), (17093063,6205146), (19026873,6092641), (21395318,5727276), (24054019,5317532), (27013201,5018013), (29180930,4526560), (32503323,3981224), (36331310,3786818), (40359922,2713567), (46037299,2477631), (50825213,1983254), (54594939,1724501)],
  [(0,0), (0,10304046), (0,10303995), (0,10303937), (0,10303708), (0,10303513), (0,10302890), (0,10301109), (0,10300208), (4183149,10296247), (2071375,10292282), (1757130,10289811), (1636798,10283724), (1603921,10271179), (1653432,10253567), (1895741,10246365), (2011778,10220093), (2305896,10198174), (2787570,10185730), (3225278,10141764), (3727535,10106313), (4166109,10042630), (4997237,9935184), (5663652,9870471), (6494690,9835094), (7248525,9757891), (8460366,9715897), (9681002,9624692), (10797066,9220120), (12369983,9076973), (13802169,8836242), (15446748,8748635), (17093063,8250371), (19026873,8137866), (21395318,7772501), (24054019,7362757), (27013201,7063238), (29180930,6571785), (32503323,6026449), (36331310,5832043), (40086046,4758792), (44882778,4522856), (50065778,4028479), (54594939,3769726)],
  [(0,0), (0,11063481), (0,11063430), (0,11063372), (0,11063143), (0,11062948), (0,11062325), (0,11060544), (0,11059643), (4183149,11055682), (2071375,11051717), (1757130,11049246), (1636798,11043159), (1603921,11030614), (1653432,11013002), (1895741,11005800), (2011778,10979528), (2305896,10957609), (2787570,10945165), (3225278,10901199), (3727535,10865748), (4166109,10802065), (4997237,10694619), (5663652,10629906), (6494690,10594529), (7248525,10517326), (8460366,10475332), (9681002,10384127), (10797066,9979555), (12369983,9836408), (13802169,9595677), (15446748,9508070), (17093063,9009806), (19026873,8897301), (21395318,8531936), (24054019,8122192), (27013201,7822673), (29180930,7331220), (32503323,6785884), (36331310,6591478), (40086046,5518227), (43665871,5282291), (49670692,4787914), (54594939,4529161)],
  [(0,0), (0,11458567), (0,11458516), (0,11458458), (0,11458229), (0,11458034), (0,11457411), (0,11455630), (0,11454729), (4183149,11450768), (2071375,11446803), (1757130,11444332), (1636798,11438245), (1603921,11425700), (1653432,11408088), (1895741,11400886), (2011778,11374614), (2305896,11352695), (2787570,11340251), (3225278,11296285), (3727535,11260834), (4166109,11197151), (4997237,11089705), (5663652,11024992), (6494690,10989615), (7248525,10912412), (8460366,10870418), (9681002,10779213), (10797066,10374641), (12369983,10231494), (13802169,9990763), (15446748,9903156), (17093063,9404892), (19026873,9292387), (21395318,8927022), (24054019,8517278), (27013201,8217759), (29180930,7726306), (32503323,7180970), (36331310,6986564), (40086046,5913313), (43504846,5677377), (48848871,5183000), (54594939,4924247)],
  [(0,0), (0,12280388), (0,12280337), (0,12280279), (0,12280050), (0,12279855), (0,12279232), (0,12277451), (0,12276550), (4183149,12272589), (2071375,12268624), (1757130,12266153), (1636798,12260066), (1603921,12247521), (1653432,12229909), (1895741,12222707), (2011778,12196435), (2305896,12174516), (2787570,12162072), (3225278,12118106), (3727535,12082655), (4166109,12018972), (4997237,11911526), (5663652,11846813), (6494690,11811436), (7248525,11734233), (8460366,11692239), (9681002,11601034), (10797066,11196462), (12369983,11053315), (13802169,10812584), (15446748,10724977), (17093063,10226713), (19026873,10114208), (21395318,9748843), (24054019,9339099), (27013201,9039580), (29180930,8548127), (32503323,8002791), (36331310,7808385), (40086046,6735134), (43504846,6499198), (48529269,6004821), (54594939,5746068)],
  [(0,0), (0,13595026), (0,13594975), (0,13594917), (0,13594688), (0,13594493), (0,13593870), (0,13592089), (0,13591188), (4183149,13587227), (2071375,13583262), (1757130,13580791), (1636798,13574704), (1603921,13562159), (1653432,13544547), (1895741,13537345), (2011778,13511073), (2305896,13489154), (2787570,13476710), (3225278,13432744), (3727535,13397293), (4166109,13333610), (4997237,13226164), (5663652,13161451), (6494690,13126074), (7248525,13048871), (8460366,13006877), (9681002,12915672), (10797066,12511100), (12369983,12367953), (13802169,12127222), (15446748,12039615), (17093063,11541351), (19026873,11428846), (21395318,11063481), (24054019,10653737), (27013201,10354218), (29180930,9862765), (32503323,9317429), (36331310,9123023), (40086046,8049772), (43504846,7813836), (48529269,7319459), (54594939,7060706)],
  [(0,0), (0,14055834), (0,14055783), (0,14055725), (0,14055496), (0,14055301), (0,14054678), (0,14052897), (0,14051996), (4183149,14048035), (2071375,14044070), (1757130,14041599), (1636798,14035512), (1603921,14022967), (1653432,14005355), (1895741,13998153), (2011778,13971881), (2305896,13949962), (2787570,13937518), (3225278,13893552), (3727535,13858101), (4166109,13794418), (4997237,13686972), (5663652,13622259), (6494690,13586882), (7248525,13509679), (8460366,13467685), (9681002,13376480), (10797066,12971908), (12369983,12828761), (13802169,12588030), (15446748,12500423), (17093063,12002159), (19026873,11889654), (21395318,11524289), (24054019,11114545), (27013201,10815026), (29180930,10323573), (32503323,9778237), (36331310,9583831), (40086046,8510580), (43504846,8274644), (48529269,7780267), (54594939,7521514)],
  [(0,0), (0,16538015), (0,16537964), (0,16537906), (0,16537677), (0,16537482), (0,16536859), (0,16535078), (0,16534177), (4183149,16530216), (2071375,16526251), (1757130,16523780), (1636798,16517693), (1603921,16505148), (1653432,16487536), (1895741,16480334), (2011778,16454062), (2305896,16432143), (2787570,16419699), (3225278,16375733), (3727535,16340282), (4166109,16276599), (4997237,16169153), (5663652,16104440), (6494690,16069063), (7248525,15991860), (8460366,15949866), (9681002,15858661), (10797066,15454089), (12369983,15310942), (13802169,15070211), (15446748,14982604), (17093063,14484340), (19026873,14371835), (21395318,14006470), (24054019,13596726), (27013201,13297207), (29180930,12805754), (32503323,12260418), (36331310,12066012), (40086046,10992761), (43504846,10756825), (48529269,10262448), (54594939,10003695)],
  [(0,0), (0,18176950), (0,18176899), (0,18176841), (0,18176612), (0,18176417), (0,18175794), (0,18174013), (0,18173112), (4183149,18169151), (2071375,18165186), (1757130,18162715), (1636798,18156628), (1603921,18144083), (1653432,18126471), (1895741,18119269), (2011778,18092997), (2305896,18071078), (2787570,18058634), (3225278,18014668), (3727535,17979217), (4166109,17915534), (4997237,17808088), (5663652,17743375), (6494690,17707998), (7248525,17630795), (8460366,17588801), (9681002,17497596), (10797066,17093024), (12369983,16949877), (13802169,16709146), (15446748,16621539), (17093063,16123275), (19026873,16010770), (21395318,15645405), (24054019,15235661), (27013201,14936142), (29180930,14444689), (32503323,13899353), (36331310,13704947), (40086046,12631696), (43504846,12395760), (48529269,11901383), (54594939,11642630)],
  [(0,0), (0,19934784), (0,19934733), (0,19934675), (0,19934446), (0,19934251), (0,19933628), (0,19931847), (0,19930946), (4183149,19926985), (2071375,19923020), (1757130,19920549), (1636798,19914462), (1603921,19901917), (1653432,19884305), (1895741,19877103), (2011778,19850831), (2305896,19828912), (2787570,19816468), (3225278,19772502), (3727535,19737051), (4166109,19673368), (4997237,19565922), (5663652,19501209), (6494690,19465832), (7248525,19388629), (8460366,19346635), (9681002,19255430), (10797066,18850858), (12369983,18707711), (13802169,18466980), (15446748,18379373), (17093063,17881109), (19026873,17768604), (21395318,17403239), (24054019,16993495), (27013201,16693976), (29180930,16202523), (32503323,15657187), (36331310,15462781), (40086046,14389530), (43504846,14153594), (48529269,13659217), (54594939,13400464)],
  [(0,0), (0,21817133), (0,21817082), (0,21817024), (0,21816795), (0,21816600), (0,21815977), (0,21814196), (0,21813295), (4183149,21809334), (2071375,21805369), (1757130,21802898), (1636798,21796811), (1603921,21784266), (1653432,21766654), (1895741,21759452), (2011778,21733180), (2305896,21711261), (2787570,21698817), (3225278,21654851), (3727535,21619400), (4166109,21555717), (4997237,21448271), (5663652,21383558), (6494690,21348181), (7248525,21270978), (8460366,21228984), (9681002,21137779), (10797066,20733207), (12369983,20590060), (13802169,20349329), (15446748,20261722), (17093063,19763458), (19026873,19650953), (21395318,19285588), (24054019,18875844), (27013201,18576325), (29180930,18084872), (32503323,17539536), (36331310,17345130), (40086046,16271879), (43504846,16035943), (48529269,15541566), (54594939,15282813)],
  [(0,0), (0,22473242), (0,22473191), (0,22473133), (0,22472904), (0,22472709), (0,22472086), (0,22470305), (0,22469404), (4183149,22465443), (2071375,22461478), (1757130,22459007), (1636798,22452920), (1603921,22440375), (1653432,22422763), (1895741,22415561), (2011778,22389289), (2305896,22367370), (2787570,22354926), (3225278,22310960), (3727535,22275509), (4166109,22211826), (4997237,22104380), (5663652,22039667), (6494690,22004290), (7248525,21927087), (8460366,21885093), (9681002,21793888), (10797066,21389316), (12369983,21246169), (13802169,21005438), (15446748,20917831), (17093063,20419567), (19026873,20307062), (21395318,19941697), (24054019,19531953), (27013201,19232434), (29180930,18740981), (32503323,18195645), (36331310,18001239), (40086046,16927988), (43504846,16692052), (48529269,16197675), (54594939,15938922)],
  [(0,0), (0,24530571), (0,24530520), (0,24530462), (0,24530233), (0,24530038), (0,24529415), (0,24527634), (0,24526733), (4183149,24522772), (2071375,24518807), (1757130,24516336), (1636798,24510249), (1603921,24497704), (1653432,24480092), (1895741,24472890), (2011778,24446618), (2305896,24424699), (2787570,24412255), (3225278,24368289), (3727535,24332838), (4166109,24269155), (4997237,24161709), (5663652,24096996), (6494690,24061619), (7248525,23984416), (8460366,23942422), (9681002,23851217), (10797066,23446645), (12369983,23303498), (13802169,23062767), (15446748,22975160), (17093063,22476896), (19026873,22364391), (21395318,21999026), (24054019,21589282), (27013201,21289763), (29180930,20798310), (32503323,20252974), (36331310,20058568), (40086046,18985317), (43504846,18749381), (48529269,18255004), (54594939,17996251)],
  [(0,0), (0,25978488), (0,25978437), (0,25978379), (0,25978150), (0,25977955), (0,25977332), (0,25975551), (0,25974650), (4183149,25970689), (2071375,25966724), (1757130,25964253), (1636798,25958166), (1603921,25945621), (1653432,25928009), (1895741,25920807), (2011778,25894535), (2305896,25872616), (2787570,25860172), (3225278,25816206), (3727535,25780755), (4166109,25717072), (4997237,25609626), (5663652,25544913), (6494690,25509536), (7248525,25432333), (8460366,25390339), (9681002,25299134), (10797066,24894562), (12369983,24751415), (13802169,24510684), (15446748,24423077), (17093063,23924813), (19026873,23812308), (21395318,23446943), (24054019,23037199), (27013201,22737680), (29180930,22246227), (32503323,21700891), (36331310,21506485), (40086046,20433234), (43504846,20197298), (48529269,19702921), (54594939,19444168)],
  [(0,0), (0,26726023), (0,26725972), (0,26725914), (0,26725685), (0,26725490), (0,26724867), (0,26723086), (0,26722185), (4183149,26718224), (2071375,26714259), (1757130,26711788), (1636798,26705701), (1603921,26693156), (1653432,26675544), (1895741,26668342), (2011778,26642070), (2305896,26620151), (2787570,26607707), (3225278,26563741), (3727535,26528290), (4166109,26464607), (4997237,26357161), (5663652,26292448), (6494690,26257071), (7248525,26179868), (8460366,26137874), (9681002,26046669), (10797066,25642097), (12369983,25498950), (13802169,25258219), (15446748,25170612), (17093063,24672348), (19026873,24559843), (21395318,24194478), (24054019,23784734), (27013201,23485215), (29180930,22993762), (32503323,22448426), (36331310,22254020), (40086046,21180769), (43504846,20944833), (48529269,20450456), (54594939,20191703)],
  [(0,0), (0,30708535), (0,30708484), (0,30708426), (0,30708197), (0,30708002), (0,30707379), (0,30705598), (0,30704697), (4183149,30700736), (2071375,30696771), (1757130,30694300), (1636798,30688213), (1603921,30675668), (1653432,30658056), (1895741,30650854), (2011778,30624582), (2305896,30602663), (2787570,30590219), (3225278,30546253), (3727535,30510802), (4166109,30447119), (4997237,30339673), (5663652,30274960), (6494690,30239583), (7248525,30162380), (8460366,30120386), (9681002,30029181), (10797066,29624609), (12369983,29481462), (13802169,29240731), (15446748,29153124), (17093063,28654860), (19026873,28542355), (21395318,28176990), (24054019,27767246), (27013201,27467727), (29180930,26976274), (32503323,26430938), (36331310,26236532), (40086046,25163281), (43504846,24927345), (48529269,24432968), (54594939,24174215)],
  [(0,0), (0,37011965), (0,37011914), (0,37011856), (0,37011627), (0,37011432), (0,37010809), (0,37009028), (0,37008127), (4183149,37004166), (2071375,37000201), (1757130,36997730), (1636798,36991643), (1603921,36979098), (1653432,36961486), (1895741,36954284), (2011778,36928012), (2305896,36906093), (2787570,36893649), (3225278,36849683), (3727535,36814232), (4166109,36750549), (4997237,36643103), (5663652,36578390), (6494690,36543013), (7248525,36465810), (8460366,36423816), (9681002,36332611), (10797066,35928039), (12369983,35784892), (13802169,35544161), (15446748,35456554), (17093063,34958290), (19026873,34845785), (21395318,34480420), (24054019,34070676), (27013201,33771157), (29180930,33279704), (32503323,32734368), (36331310,32539962), (40086046,31466711), (43504846,31230775), (48529269,30736398), (54594939,30477645)],
  [(0,0), (0,38978956), (0,38978905), (0,38978847), (0,38978618), (0,38978423), (0,38977800), (0,38976019), (0,38975118), (4183149,38971157), (2071375,38967192), (1757130,38964721), (1636798,38958634), (1603921,38946089), (1653432,38928477), (1895741,38921275), (2011778,38895003), (2305896,38873084), (2787570,38860640), (3225278,38816674), (3727535,38781223), (4166109,38717540), (4997237,38610094), (5663652,38545381), (6494690,38510004), (7248525,38432801), (8460366,38390807), (9681002,38299602), (10797066,37895030), (12369983,37751883), (13802169,37511152), (15446748,37423545), (17093063,36925281), (19026873,36812776), (21395318,36447411), (24054019,36037667), (27013201,35738148), (29180930,35246695), (32503323,34701359), (36331310,34506953), (40086046,33433702), (43504846,33197766), (48529269,32703389), (54594939,32444636)],
  [(0,0), (0,39991344), (0,39991293), (0,39991235), (0,39991006), (0,39990811), (0,39990188), (0,39988407), (0,39987506), (4183149,39983545), (2071375,39979580), (1757130,39977109), (1636798,39971022), (1603921,39958477), (1653432,39940865), (1895741,39933663), (2011778,39907391), (2305896,39885472), (2787570,39873028), (3225278,39829062), (3727535,39793611), (4166109,39729928), (4997237,39622482), (5663652,39557769), (6494690,39522392), (7248525,39445189), (8460366,39403195), (9681002,39311990), (10797066,38907418), (12369983,38764271), (13802169,38523540), (15446748,38435933), (17093063,37937669), (19026873,37825164), (21395318,37459799), (24054019,37050055), (27013201,36750536), (29180930,36259083), (32503323,35713747), (36331310,35519341), (40086046,34446090), (43504846,34210154), (48529269,33715777), (54594939,33457024)],
  [(0,0), (0,42075153), (0,42075102), (0,42075044), (0,42074815), (0,42074620), (0,42073997), (0,42072216), (0,42071315), (4183149,42067354), (2071375,42063389), (1757130,42060918), (1636798,42054831), (1603921,42042286), (1653432,42024674), (1895741,42017472), (2011778,41991200), (2305896,41969281), (2787570,41956837), (3225278,41912871), (3727535,41877420), (4166109,41813737), (4997237,41706291), (5663652,41641578), (6494690,41606201), (7248525,41528998), (8460366,41487004), (9681002,41395799), (10797066,40991227), (12369983,40848080), (13802169,40607349), (15446748,40519742), (17093063,40021478), (19026873,39908973), (21395318,39543608), (24054019,39133864), (27013201,38834345), (29180930,38342892), (32503323,37797556), (36331310,37603150), (40086046,36529899), (43504846,36293963), (48529269,35799586), (54594939,35540833)],
  [(0,0), (0,50015043), (0,50014992), (0,50014934), (0,50014705), (0,50014510), (0,50013887), (0,50012106), (0,50011205), (4183149,50007244), (2071375,50003279), (1757130,50000808), (1636798,49994721), (1603921,49982176), (1653432,49964564), (1895741,49957362), (2011778,49931090), (2305896,49909171), (2787570,49896727), (3225278,49852761), (3727535,49817310), (4166109,49753627), (4997237,49646181), (5663652,49581468), (6494690,49546091), (7248525,49468888), (8460366,49426894), (9681002,49335689), (10797066,48931117), (12369983,48787970), (13802169,48547239), (15446748,48459632), (17093063,47961368), (19026873,47848863), (21395318,47483498), (24054019,47073754), (27013201,46774235), (29180930,46282782), (32503323,45737446), (36331310,45543040), (40086046,44469789), (43504846,44233853), (48529269,43739476), (54594939,43480723)],
  [(0,0), (0,53741314), (0,53741263), (0,53741205), (0,53740976), (0,53740781), (0,53740158), (0,53738377), (0,53737476), (4183149,53733515), (2071375,53729550), (1757130,53727079), (1636798,53720992), (1603921,53708447), (1653432,53690835), (1895741,53683633), (2011778,53657361), (2305896,53635442), (2787570,53622998), (3225278,53579032), (3727535,53543581), (4166109,53479898), (4997237,53372452), (5663652,53307739), (6494690,53272362), (7248525,53195159), (8460366,53153165), (9681002,53061960), (10797066,52657388), (12369983,52514241), (13802169,52273510), (15446748,52185903), (17093063,51687639), (19026873,51575134), (21395318,51209769), (24054019,50800025), (27013201,50500506), (29180930,50009053), (32503323,49463717), (36331310,49269311), (40086046,48196060), (43504846,47960124), (48529269,47465747), (54594939,47206994)],
  [(0,0), (0,60409687), (0,60409636), (0,60409578), (0,60409349), (0,60409154), (0,60408531), (0,60406750), (0,60405849), (4183149,60401888), (2071375,60397923), (1757130,60395452), (1636798,60389365), (1603921,60376820), (1653432,60359208), (1895741,60352006), (2011778,60325734), (2305896,60303815), (2787570,60291371), (3225278,60247405), (3727535,60211954), (4166109,60148271), (4997237,60040825), (5663652,59976112), (6494690,59940735), (7248525,59863532), (8460366,59821538), (9681002,59730333), (10797066,59325761), (12369983,59182614), (13802169,58941883), (15446748,58854276), (17093063,58356012), (19026873,58243507), (21395318,57878142), (24054019,57468398), (27013201,57168879), (29180930,56677426), (32503323,56132090), (36331310,55937684), (40086046,54864433), (43504846,54628497), (48529269,54134120), (54594939,53875367)]
]

private def baseFn (k : ℕ) : ℕ := baseTable[k]?.getD 0
private def dsUsed : List ℕ := primesUsed.map (fun p => p ^ 4 / 240)

private def targetRows : List (ℕ × ℕ × ℕ) := [
  (9,16851,4200000),
  (10,28625,2100000),
  (11,42870,1800000),
  (12,63202,1700000),
  (13,96079,1700000),
  (14,146568,1800000),
  (15,204259,2100000),
  (16,288222,2300000),
  (17,394104,2700000),
  (18,512430,3300000),
  (19,674722,3900000),
  (20,872465,4600000),
  (21,1133891,5300000),
  (22,1502763,6500000),
  (23,1936348,7600000),
  (24,2405310,8900000),
  (25,2951475,10200000),
  (26,3539634,12000000),
  (27,4218998,13900000),
  (28,5302934,16100000),
  (29,6530017,18900000),
  (30,7997831,21800000),
  (31,9553252,25000000),
  (32,11606937,28700000),
  (33,13773127,32800000),
  (34,16304682,37700000),
  (35,19245981,43300000),
  (36,22486799,49500000),
  (37,26219070,55400000),
  (38,30496677,63000000),
  (39,34968690,71300000),
  (40,40513954,80600000),
  (41,46295154,89800000),
  (42,52570731,101100000),
  (43,59105061,113700000)
]

private def multFn (k : ℕ) : ℕ :=
  if k = 9 then 3 else if k ≤ 13 then 6 else if k ≤ 15 then 5
    else if k ≤ 47 then 3 else 2

private theorem primesUsed_nodup : primesUsed.Nodup := by decide +kernel

private theorem primesUsed_spec : ∀ p ∈ primesUsed, p.Prime ∧ 5 < p := by decide +kernel

private theorem primesUsed_complete (p : ℕ) (h5 : 5 < p) (hlim : p ≤ 348) (hp : p.Prime) :
    p ∈ primesUsed := by
  have htab : ∀ i : Fin 349, 5 < i.val → i.val.Prime → i.val ∈ primesUsed := by decide +kernel
  exact htab ⟨p, by omega⟩ h5 hp

private theorem min_weight_ge {k : ℕ} (hk : k ≤ 43) {s : Finset ℕ}
    (hp : ∀ p ∈ s, p.Prime ∧ 5 < p) (hcard : s.card = k) :
    baseFn k ≤ ∑ p ∈ s, p ^ 4 / 240 := by
  classical
  let P := primesUsed[k]?.getD 0
  let low := (Finset.range P).filter (fun p => p.Prime ∧ 5 < p)
  have hlow_spec : ∀ j : Fin 44,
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

private theorem valid_steps : validChain [(guardVal, 0)] stepsData = true := by decide +kernel

private theorem compat_steps : compatible 43 baseFn 1 dsUsed stepsData = true := by decide +kernel

private theorem rows_meta : ∀ x ∈ targetRows,
    x.1 ≤ 43 ∧ x.2.1 = baseFn x.1 ∧ x.2.1 ≤ x.2.2 ∧
    x.2.2 - x.2.1 < 4294967295 ∧
    x.1 < (terminal [(guardVal, 0)] stepsData).length ∧
    (slot (terminal [(guardVal, 0)] stepsData) x.1).1 = x.2.2 - x.2.1 ∧
    x.2.2 - 1 - baseFn (x.1 - 1) < 349 ^ 4 / 240 := by
  decide +kernel

open Classical in
private theorem row_gap_eq {x : ℕ × ℕ × ℕ} (hx : x ∈ targetRows) :
    ((Finset.Ico x.2.1 x.2.2).filter (fun q =>
      ¬ ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
        (∑ p ∈ s, p ^ 4 / 240) = q)).card =
      (x.2.2 - x.2.1) - ones (x.2.2 - x.2.1) (field (finalRow stepsData) x.1) := by
  obtain ⟨hkK, hlo, hle, hcap, hpres, hslot, hmaxw⟩ := rows_meta x hx
  have hacc := output_accurate guardVal (by decide) stepsData valid_steps
  have hraw := all_raw 43 baseFn rfl dsUsed stepsData compat_steps x.1 hkK
  let w := field (finalRow stepsData) x.1
  have hfit : w < 2 ^ (x.2.2 - x.2.1) := by
    have hb := hacc.bound x.1 hpres
    rwa [hslot] at hb
  have hiff : ∀ q ∈ Finset.Ico x.2.1 x.2.2,
      (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
        (∑ p ∈ s, p ^ 4 / 240) = q) ↔ w.testBit (q - x.2.1) = true := by
    intro q hq
    obtain ⟨hqlo, hqhi⟩ := mem_Ico.mp hq
    have hi : q - x.2.1 < (slot (terminal [(guardVal, 0)] stepsData) x.1).1 := by omega
    have hbit : (whole dsUsed.reverse x.1).testBit q = w.testBit (q - x.2.1) := by
      have h1 := hacc.bits x.1 (q - x.2.1) hpres hi
      rw [hraw, Nat.testBit_shiftLeft, ← hlo, decide_eq_true hqlo, Bool.true_and]
      exact h1.symm
    have hmap : dsUsed.reverse = primesUsed.reverse.map (fun p => p ^ 4 / 240) := by
      simp [dsUsed, List.map_reverse]
    have hrow : (rows q primesUsed.reverse x.1).testBit q = (whole dsUsed.reverse x.1).testBit q := by
      rw [hmap]
      exact rows_whole q primesUsed.reverse x.1 q le_rfl
    rw [← hbit, ← hrow, row_spec q primesUsed.reverse (List.nodup_reverse.mpr primesUsed_nodup) x.1 q le_rfl]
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
      have hp_w : p ^ 4 / 240 < 349 ^ 4 / 240 := by omega
      have hplim : p ≤ 348 := by
        by_contra! hgt
        have : 349 ^ 4 / 240 ≤ p ^ 4 / 240 := Nat.div_le_div_right (Nat.pow_le_pow_left hgt 4)
        omega
      exact List.mem_toFinset.mpr (primesUsed_complete p hpp.2 hplim hpp.1)
    · rintro ⟨s, hsub, hsc, hss⟩
      exact ⟨s, fun p hp => primesUsed_spec p (List.mem_toFinset.mp (hsub hp)), hsc, hss⟩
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
  change ones (x.2.2 - x.2.1) (field (finalRow stepsData) x.1) + _ = x.2.2 - x.2.1 at hsum
  omega

private def totalGaps : ℕ :=
  let out := finalRow stepsData
  (targetRows.map (fun x => multFn x.1 * ((x.2.2 - x.2.1) - ones (x.2.2 - x.2.1) (field out x.1)))).sum

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem totalGaps_val : totalGaps = 1021633034 := by
  decide +kernel

end OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H2

open Classical in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H1_R2.H2 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H1_R2.H2
  change (OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H2.targetRows.map (fun x =>
    OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H2.multFn x.1 *
      ((Finset.Ico x.2.1 x.2.2).filter (fun q =>
        ¬ ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
          (∑ p ∈ s, p ^ 4 / 240) = q)).card)).sum = 1021633034
  have hmap : OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H2.targetRows.map (fun x =>
      OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H2.multFn x.1 *
        ((Finset.Ico x.2.1 x.2.2).filter (fun q =>
          ¬ ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
            (∑ p ∈ s, p ^ 4 / 240) = q)).card) =
      OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H2.targetRows.map (fun x =>
        OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H2.multFn x.1 *
          ((x.2.2 - x.2.1) - OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H2.ones (x.2.2 - x.2.1)
            (OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H2.field (OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H2.finalRow OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H2.stepsData) x.1))) := by
    apply List.map_congr_left
    intro x hx
    rw [OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H2.row_gap_eq hx]
  rw [hmap]
  exact OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H2.totalGaps_val
