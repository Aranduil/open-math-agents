import OMAReductions.R_OeisA238902_conjecture_1_R3_H1_R1_H1_R1

-- Step OeisA238902.conjecture_1.R3.H1.R1.H1.R1.H2: hypothesis H2 of reduction OeisA238902.conjecture_1.R3.H1.R1.H1.R1
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A238902
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8bf8400b46f1d52fd76825f8adbfcccf70e6537d/reductions/OeisA238902.conjecture_1.R1.H1.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8bf8400b46f1d52fd76825f8adbfcccf70e6537d/proofs/OeisA238902.conjecture_1.R1.H1.R2.H2.lean
-- Credit: @Eloitor, @para1lel, @Dolcruz and Neal Patel. License below.
-- The cover for (16384,32768] uses 32 consecutive blocks of 512 entries.
namespace SquareWindow

/-
The geometric series identity below and the initial mask argument draw
on the certificate by @Dolcruz for conjecture 2, which credits work
from Neal Patel's refutation of A262995,
https://github.com/thatnealpatel/proofs, file
Proofs/Sorry/NumberComplexity/A262995Refutation.lean at commit
e0c9810910fd2faa896326257d0a7b95216756cc, used under the MIT License:

  MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.

(Double quotes in the license notice are written as single quotes because this
repository forbids the double-quote character.)
-/

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/OeisA238902.conjecture_2.R1.H1.lean (via LTS Wiki)
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    have hsm := congrArg (fun z : ℤ => (q : ℤ) * z) hs
    nlinarith only [hsm]
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

theorem stripe {d : ℕ} (hd : 0 < d) (L i : ℕ) (hi : i < d * L) :
    (((2^d)^L - 1) / (2^d - 1)).testBit i = true ↔ d ∣ i := by
  induction L generalizing i with
  | zero => simp at hi
  | succ L ih =>
    have h : 2 ≤ 2^d := (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) hd)
    rw [geo_succ h, Nat.testBit_two_pow_mul_add _ (show 1 < 2^d by omega)]
    rw [Nat.mul_succ] at hi
    split_ifs with hs
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e.symm ▸ dvd_zero d, fun dv => Nat.eq_zero_of_dvd_of_lt dv hs⟩
    · rw [ih _ (by omega)]
      exact ⟨fun dv => by simpa [Nat.sub_add_cancel (by omega : d ≤ i)] using Nat.dvd_add dv (dvd_refl d),
         fun dv => Nat.dvd_sub dv (dvd_refl d)⟩

/-- Sieve the entire initial interval with one bit per integer. Each stripe begins at 2d. -/
theorem bit_sieve (N : ℕ) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d)
    {i : ℕ} (hi : i < N) :
    (ds.foldl (fun B d =>
      let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^N-1) ^^^ 3)).testBit i = true ↔ i.Prime := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d) (B : ℕ) :
      (l.foldl (fun B d =>
        let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
        B ^^^ (B &&& M)) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ l, ¬ (2*d ≤ i ∧ d ∣ i) := by
    induction l generalizing B with
    | nil => simp
    | cons d l ih =>
      have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (hl d List.mem_cons_self)
      have bound := Nat.lt_mul_div_succ N hd
      have hm : ((((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)).testBit i = true ↔
          2*d ≤ i ∧ d ∣ i := by
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, stripe hd _ _ (by omega)]
        have dv : d ∣ 2*d := dvd_mul_left _ _
        exact ⟨fun ⟨a,b⟩ => ⟨a, by simpa [Nat.sub_add_cancel a] using Nat.dvd_add b dv⟩,
          fun ⟨a,b⟩ => ⟨a, Nat.dvd_sub b dv⟩⟩
      rw [List.foldl_cons, ih (fun e he => hl e (List.mem_cons_of_mem d he)),
        List.forall_mem_cons, ← hm, Nat.testBit_xor, Nat.testBit_land]
      cases B.testBit i <;> simp
      grind
  rw [aux ds hds]
  have hinit : ((2^N-1) ^^^ 3).testBit i = true ↔ 2 ≤ i := by
    rw [show (3:ℕ) = 2^2-1 by decide, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_xor, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega
  rw [hinit]
  constructor
  · rintro ⟨h2, hn⟩
    by_contra hc
    have hp := Nat.minFac_prime (show i ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < i by omega) hc
    rw [sq] at hs
    exact hn _ (hall _ hp (hs.trans_lt hi))
      ⟨(Nat.mul_le_mul_right _ hp.two_le).trans hs, Nat.minFac_dvd i⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h, dv⟩
    have := hds d hd
    rcases hp.eq_one_or_self_of_dvd d dv with e | e <;> omega


/-- Count a column of bits. Base 65536 is one modulo 65535, and the column
    is short enough that reduction modulo 65535 loses no information. -/
theorem column (L : ℕ) (hl : L < 65535) (x : ℕ) :
    (x &&& (((2^16)^L - 1) / (2^16 - 1))) % 65535 =
      Nat.count (fun i => x.testBit (16*i) = true) L := by
  induction L generalizing x with
  | zero => simp
  | succ L ih =>
    have step : x &&& (((2^16)^(L+1) - 1) / (2^16 - 1)) =
        2^16 * ((x / 2^16) &&& (((2^16)^L - 1) / (2^16 - 1))) + x%2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [geo_succ (by decide : 2 ≤ (2:ℕ)^16), Nat.testBit_land,
        Nat.testBit_two_pow_mul_add _ (by decide : 1 < 2^16),
        Nat.testBit_two_pow_mul_add _ (show x%2 < 2^16 by omega)]
      split_ifs with h
      · by_cases hi : i = 0
        · subst i
          simp [Nat.testBit_zero]
        · have hz : Nat.testBit 1 i = false := Bool.eq_false_iff.mpr
            (fun ht => hi (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht))
          rw [hz, Bool.and_false]
          rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e, hz]
      · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
    rw [step, Nat.count_succ']
    simp only [Nat.mul_succ, Nat.add_comm (16 * _ : ℕ) 16]
    have h := ih (by omega) (x / 2^16)
    simp only [Nat.testBit_div_two_pow, Nat.add_comm (16 * _ : ℕ) 16] at h
    have hc := Nat.count_le (n := L) (fun i => x.testBit (16 + 16*i) = true)
    simp only [Nat.mul_zero, Nat.testBit_zero, decide_eq_true_iff]
    rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp only [e, ↓reduceIte, zero_ne_one] <;> omega

theorem columns (x L : ℕ) (hl : L < 65535) :
    (((List.range 16).map (fun r => ((x >>> r) &&& (((2^16)^L - 1) / (2^16 - 1))) % 65535))).sum =
      Nat.count (fun i => x.testBit i = true) (16*L) := by
  simp only [column L hl, Nat.testBit_shiftRight]
  have aux (n : ℕ) :
      ((List.range n).map (fun r => Nat.count (fun i => x.testBit (r + 16*i) = true) L)).sum =
        ∑ r ∈ range n, Nat.count (fun i => x.testBit (r + 16*i) = true) L := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  rw [aux]
  clear aux hl
  induction L with
  | zero => simp
  | succ L ih =>
    simp only [Nat.count_succ (fun i => x.testBit (_ + 16*i) = true) L, sum_add_distrib, ih]
    rw [Nat.mul_succ, Nat.count_add, Nat.count_eq_card_filter_range _ 16, sum_boole, Nat.cast_id]
    congr 2
    exact filter_congr fun i _ => by rw [Nat.add_comm i]


theorem count_bits {lo N B : ℕ} (hb : ∀ i < N, B.testBit i = true ↔ Nat.Prime (lo+i))
    (a b : ℕ) (ha : lo ≤ a) (hab : a ≤ b) (hN : b ≤ lo+N) (hlen : (b-a)/16+1 < 65535) :
    let x := (B >>> (a-lo)) % 2^(b-a)
    let L := (b-a)/16+1
    let mask := ((2^16)^L - 1) / (2^16 - 1)
    Nat.count Nat.Prime b = Nat.count Nat.Prime a +
      ((List.range 16).map (fun r => ((x >>> r) &&& mask) % 65535)).sum := by
  intro x L mask
  unfold mask
  rw [columns x L hlen]
  conv_lhs => rw [← Nat.add_sub_of_le hab, Nat.count_add]
  congr 1
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext i
  simp only [mem_filter, mem_range, x, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Bool.and_eq_true, decide_eq_true_iff]
  unfold L
  by_cases hi : i < b - a
  · rw [hb _ (by omega), show lo + (a-lo+i) = a+i by omega]
    simp [hi, show i < 16 * ((b-a)/16+1) by omega]
  · simp [hi]

/-- Endpoints are stored as exclusive bounds, so counting below x+1 gives π(x). -/
theorem table_sound {lo N B : ℕ} (hb : ∀ i < N, B.testBit i = true ↔ Nat.Prime (lo+i))
    {p c : ℕ → ℕ} {t : ℕ} (m : ℕ) (prev : ∀ i ≤ t, Nat.count Nat.Prime (p i) = c i)
    (ok : (List.range m).all (fun r =>
      let i := t+r
      let a := p i
      let b := p (i+1)
      let x := (B >>> (a-lo)) % 2^(b-a)
      let L := (b-a)/16+1
      let mask := ((2^16)^L - 1) / (2^16 - 1)
      decide (lo ≤ a ∧ a ≤ b ∧ b ≤ lo+N ∧ L < 65535 ∧ c (i+1) = c i +
        ((List.range 16).map (fun r => ((x >>> r) &&& mask) % 65535)).sum)) = true) :
    ∀ i ≤ t+m, Nat.count Nat.Prime (p i) = c i := by
  intro i hi
  induction i with
  | zero => exact prev 0 (Nat.zero_le _)
  | succ i ih =>
    by_cases h : i < t
    · exact prev _ h
    have e := List.all_eq_true.mp ok (i-t) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_iff, Nat.add_sub_of_le (by omega : t ≤ i)] at e
    rw [count_bits hb _ _ e.1 e.2.1 e.2.2.1 e.2.2.2.1, ih (by omega)]
    exact e.2.2.2.2.symm


theorem prime_mask {N D : ℕ} (hN : N ≤ D*D) (hD : D ≤ 65536) :
    let S := (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)
    let ds := (List.range D).filter (fun p => S.testBit p)
    let B := ds.foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^N-1) ^^^ 3)
    ∀ i < N, B.testBit i = true ↔ Nat.Prime (0+i) := by
  intro S ds B
  have sm : ∀ i < D, S.testBit i = true ↔ Nat.Prime i := by
    refine fun i hi => bit_sieve D (List.range' 2 254) ?_ ?_ hi
    · intro p hp h
      have := hp.two_le
      have h' : p < 256 := by nlinarith
      exact List.mem_range'.mpr ⟨p-2, by omega, by omega⟩
    · intro p h
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp h
      omega
  simp only [Nat.zero_add]
  refine fun i hi => bit_sieve N ds ?_ ?_ hi
  · intro p hp h
    have e : p < D := by nlinarith
    exact List.mem_filter.mpr ⟨List.mem_range.mpr e, (sm p e).mpr hp⟩
  · intro p h
    obtain ⟨hh, ht⟩ := List.mem_filter.mp h
    exact ((sm p (List.mem_range.mp hh)).mp ht).two_le


/-- Away from zero, include the preceding multiple and then shift the mask
    back by the remainder. For d < lo, every multiple here is composite. -/
theorem later_sieve {lo S : ℕ} (hlo : 2 ≤ lo) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < lo+S → p ∈ ds)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d < lo) {i : ℕ} (hi : i < S) :
    (ds.foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)
      B ^^^ (B &&& M)) (2^S-1)).testBit i = true ↔ Nat.Prime (lo+i) := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d ∧ d < lo) (B : ℕ) :
      (l.foldl (fun (B d : ℕ) =>
        let M := (((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)
        B ^^^ (B &&& M)) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ l, ¬ d ∣ lo+i := by
    induction l generalizing B with
    | nil => simp
    | cons d l ih =>
      have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (hl d List.mem_cons_self).1
      have bound := Nat.lt_mul_div_succ S hd
      have hm : ((((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)).testBit i = true ↔
          d ∣ lo+i := by
        have h : lo%d+i < d*(S/d+2) := by
          rw [Nat.mul_succ]
          have := Nat.mod_lt lo hd
          omega
        rw [Nat.testBit_shiftRight, stripe hd _ _ h]
        have e : lo+i = lo%d+i+d*(lo/d) := by have := Nat.mod_add_div lo d; omega
        rw [e, Nat.dvd_add_left (dvd_mul_right d (lo/d))]
      rw [List.foldl_cons, ih (fun e he => hl e (List.mem_cons_of_mem d he)),
        List.forall_mem_cons, ← hm, Nat.testBit_xor, Nat.testBit_land]
      cases B.testBit i <;> simp
  rw [aux ds hds, Nat.testBit_two_pow_sub_one, decide_eq_true hi, eq_self, true_and]
  constructor
  · intro hn
    by_contra hc
    have hp := Nat.minFac_prime (show lo+i ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < lo+i by omega) hc
    rw [sq] at hs
    exact hn _ (hall _ hp (hs.trans_lt (by omega))) (Nat.minFac_dvd _)
  · intro hp d hd dv
    have := hds d hd
    rcases hp.eq_one_or_self_of_dvd d dv with e | e <;> omega


theorem later_mask {lo S D : ℕ} (hlo : D ≤ lo) (h2 : 2 ≤ lo) (hN : lo+S ≤ D*D) (hD : D ≤ 65536) :
    let small := (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)
    let ds := (List.range D).filter (fun p => small.testBit p)
    let B := ds.foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)
      B ^^^ (B &&& M)) (2^S-1)
    ∀ i < S, B.testBit i = true ↔ Nat.Prime (lo+i) := by
  intro small ds B
  have sm : ∀ i < D, small.testBit i = true ↔ Nat.Prime i := by
    refine fun i hi => bit_sieve D (List.range' 2 254) ?_ ?_ hi
    · intro p hp h
      have := hp.two_le
      have h' : p < 256 := by nlinarith
      exact List.mem_range'.mpr ⟨p-2, by omega, by omega⟩
    · intro p h
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp h
      omega
  refine fun i hi => later_sieve h2 ds ?_ ?_ hi
  · intro p hp h
    have e : p < D := by nlinarith
    exact List.mem_filter.mpr ⟨List.mem_range.mpr e, (sm p e).mpr hp⟩
  · intro p h
    obtain ⟨hh, ht⟩ := List.mem_filter.mp h
    exact ⟨((sm p (List.mem_range.mp hh)).mp ht).two_le, (List.mem_range.mp hh).trans_le hlo⟩


theorem square_at {p c : ℕ → ℕ} {m : ℕ}
    (h : ∀ i ≤ m, Nat.count Nat.Prime (p i) = c i)
    {x j i k : ℕ} (hi : i ≤ m) (hk : k ≤ m)
    (hx : p i = x+1) (hy : p k = c i+1) (hz : c k = j*j) :
    Nat.primeCounting (Nat.primeCounting x) = j*j := by
  have ha := h i hi
  rw [hx] at ha
  change Nat.primeCounting x = c i at ha
  rw [ha]
  have hb := h k hk
  rw [hy, hz] at hb
  exact hb

theorem interval_table {p c : ℕ → ℕ} {m : ℕ}
    (h : ∀ i ≤ m, Nat.count Nat.Prime (p i) = c i)
    (a b u v w z : ℕ → ℕ) (s : ℕ)
    (ok : (List.range s).all (fun j => decide (
      u j ≤ m ∧ v j ≤ m ∧ p (u j) = a j+1 ∧ p (v j) = c (u j)+1 ∧ c (v j) = j*j ∧
      w j ≤ m ∧ z j ≤ m ∧ p (w j) = b j+1 ∧ p (z j) = c (w j)+1 ∧ c (z j) = j*j)) = true) :
    ∀ j < s, Nat.primeCounting (Nat.primeCounting (a j)) = j*j ∧
      Nat.primeCounting (Nat.primeCounting (b j)) = j*j := by
  intro j hj
  have f := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
  simp only [decide_eq_true_iff] at f
  obtain ⟨i1,i2,e1,e2,e3,i3,i4,e4,e5,e6⟩ := f
  exact ⟨square_at h i1 i2 e1 e2 e3, square_at h i3 i4 e4 e5 e6⟩

theorem sandwich {l x u j : ℕ} (a : l ≤ x) (b : x ≤ u)
    (c : j*j ≤ Nat.primeCounting (Nat.primeCounting l))
    (d : Nat.primeCounting (Nat.primeCounting u) ≤ j*j) :
    Nat.primeCounting (Nat.primeCounting x) = j*j :=
  le_antisymm ((Nat.monotone_primeCounting (Nat.monotone_primeCounting b)).trans d)
    (c.trans (Nat.monotone_primeCounting (Nat.monotone_primeCounting a)))

theorem witness {n k j : ℕ} (hk : 1 ≤ k) (hle : k ≤ n)
    (h : Nat.primeCounting (Nat.primeCounting (k*n)) = j*j) : 0 < OeisA238902.a n := by
  apply Finset.card_pos.mpr
  refine ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨hk, hle⟩, ?_⟩⟩
  dsimp only
  rw [h, Nat.sqrt_eq, sq]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem counts :
    ∀ i ≤ 2719, Nat.count Nat.Prime ((fun i : ℕ => (0xbe604b77cc079af71ff05ed7cb9bdaf6f17a02986f404f25e69ec0bc524a378a485aef7ed05dd1bcdbba36f975e670eebcc4b5d75c80ba418ef7482ee2e7ddb05cc9f33b993d557206902e395aadc72b4cb83623f706bfeae03c905bc5eddb78bc9d6e36002db67c0db6cf50b62cd0f6c59002d89b705ac0833b580fb96a65702d35becda6b76eb43e94168518e6d0a2ff59be775b37ce896694e02cb5596d96a9aeb2564c16454c56c8a87a58be849b17cd2162c4502c357b8d86ad2ab06e0416056486c0ac3f57c2849af84c695ef3c02bb635ad76c684ae85bc15c67716b8ce9e56c8cc0ad89feb5b1381ab38941d671176ac9d741587dbf6b0fb3a55d4a80ab99e7f5733b9aabcf0ad579d24aab52c154967eea92ce354e0840a9a49f3534914aa3f97dd47f23ca8cce4150b413ea1672953ec600a7b5a1f4f6af7a9c4242d3882e4a6e49c14cdaed699b43852f83c0a5c99db4b92ce2948dc5d291a8ca4fc54149031469205f65204180a3db08f47b5fe28cf836d19f00ea3140c14539c0e8a729b510ff40a1fcf6343f9a92856ccbd0ad682a12bc41417087682e03b501bd00a01d15f403a1827df886cfbefd29f437c13dbedf67b7d7d4f27ac09e417673c82cd27687d5ced0da89d5b3413a0818e740fda4e338809c6314738c5ca26f0e04cde1b709b72ec136461de6c8c294d4417d9a87f7534fd90267b3caccf64b2998aa41329fa06653bb84c5bd0798b7755312d002606a27cc0d19897a25c12ef8a265df0e04b6fd6796df8192d5c702591969cb2325695ba1412b5729656ae2f4a8811b9510119298be0251e6d3ca3caa493dcfbf27b9f4a4f473049a11d993421b125bb5024a9cbbc9538e4920f88b241ef1247a61048bc2a991783b521eac02438322c8705e6904cb63209963a4004f047dd33d8fba6291e47aae3c8ef347868c08e8ccfb1d197da3863d046fb5ad8df6b1d1abc74e35782f46926808cc7c83198f62230cd47c6197068c30ac1173b26e2e75b4459e4408b0694f160d21a29be03c537a828a4864113b8d3627705144aa20089481d7129002a22cf7ec459e9c88601c110474ee208e5e43ca3fb87945010ed7f021c066bc380c388677d410ce187619c26e42eea5d85dd2a50b07602151dbfc2a3a1e84b7b63096eb2a123e304214983842926d0736d020e68eac1cd102830922f06120ca0a9d10413f479827e86503e0b1607c14440d9900816304b02c5bca033ca3c06791280befc10084ba601094b3fe56c07fb0e92ff61aa9fc938bbf926947ed6b40fd34505fa68483f070ab7e0dfe0fbc5201f6167ebec2b5c7cf5f6ef9eb8c9f3b9b03e355537c6a7e4f7f4901ef7de5bdefba87b54232f6a83a9ec18903d654157aca7a4f48413de907da3d0900079b7c3af36f681e4a7b7bc94f64791ddc0f143c2de287533c14dc07818e1af0317a1de52c3bbca53a7735940ee14c05dc28ee3b417657682c14ec82e01d7ff57baffe9875776f2eaee351d535303a75c5174eb850e8cdbcdd19b433a2c94073e5beee7cb629cd941039b0f777361e30e5b7a85cb6f0f393870072569c2e4acf89c7476eb8e8eb2717cbc0e297715c52e4d38612cf70c2568e111301c0f95eb81f24e6fb763edf6e901be51d0379851d6f308e8dd53a15baa72137502806e29deadc538f1b6b0b036d4a656da946cda4fe85b49fc8365c0406ca9046d951ef1b09e63b613c626bc3e40d759055aeb1d13591ed16b23cb4d59f801aa937bb5526926a246a6d448941a76e7034d391b69a7124d248ca5a4910e3473bc068a6922d14d141a09cbdb41391c67f3540cf526c59ea47c3395bbb672b638cdfe6019ab73ab356e4066319b2cc632d9982c3032dc8bd65b90f0ca788ed94f041328b74064c14a6c9823b9911e69b223c566422c40c7917958f21ee31a77a3634ee64c65d4018b559eb16ab026259eb6c4b36c188e9f030f0d3961e1a34c2d251d85a48430a32c060edfe2c1dbfa181ce1bb039b5e6052340bff4d657fe94e2fc00395f7fee0bebc2017c2a1faf853b05e93166bd25b1979a7b02f0da135e1b3d4bb4830576904c2ebae405d2c446ba5835172cf95ae59d105c81a40b87b4b570f6732de3c5d5bc76e0b71b0016d4303ada85725ad75bab5ae9696a65702d317535a62d58b3d9b5567b3452cd29c0597b1d6b2f5b1164217fac841a858b1140b13392d6266ee2c127fd5824fd8af79e015ec5efabd8a185740abaae812295b3535ab6690a56c8cc0acb508d59693d2af2e7955e5cdcaba950155db87aabb60a5506e9aaa0dc815382102a4bea75497a14a84ae0d50959529f630053b649ea76c8c94d1eb1a9a3b5e52f83c0a5b4f1d4b697429342895268438a40830147e8afa8fd1385189d0aa3137b1447473a88e688510ff40a16254542c43a2822ec75045c94a037a013f5359a7ea59a4f686fe9ed0b293c9eb0277e5ad4efcad89d2359d3a45b32719c404e2425a9c47a1936e605a6dca524d4d05e9a99d7934fd9026719a94ce32b098f45fd31e8b12625a004c0cc2298195192e8cc2a5d172c4b571c0967195d2ce320256852f4ad099094d17f529a2cd25317c049ff04693fdb19266414a4cc7ee496ed40925e6c524bc8b24633b948c64e090f56012177e9a42ef1a47f53ae8fea2891e3acaa3c757c47868c08e4bf4d1c97e223611b746c20f08d24d011980caa33014a45f9cfe8bf34a116791022c9bd345933a08a60af514c09d2264b1b44c94fc8954401118ecba231c1e44004be88007a90ed7f021ce107439c120866e3f50cdc3e216b39942d66bc8583b0109d588a13aa54421308e8425e490736d020d8c3941b1494829d54d053a3c207645740ec72c81b32010228eba044fc240290768051fa8ff95b01fe4dcf3fc9b147ed14acfda1e81f838c93f071087de2900faa4119f547de3e4b8167c96b78f7f4901ef706f3dee0b87b258c4f64a861e9a84d3d34fd47a12000f34a4e9e692fa3c7324678e5dd0f05b349e0b6103c14dc07773e6ceee75a1daf5393b5ea247641700ec09eb9d811f03aa6a4a754d1a8e92aa69d254043a2c94073e088ce7c06d1cc9c6739935887277a1ce4ef261c9c38038e426671c8208e226ce9c44cfe38444c0705ecbce0bd621beb24f37d604c6efd79cddf9101ba814037260566e4c078db2ec79b65ce43675e2a6ceb890d970101b0f2ad361e39c6b851c4d709bc1ab6f45356d7546acfc00d45a459a8b1ee34bdf2e697bd88d1cef01a330f5346614c68203dcd0407019ddd3133bb89466ff300cd8e7e99b1c64330fd16661fa18caf08f995e0d6328b74064d1c14c9a366190a3ef3214528637d7c4c6fa3518cba80316ce0262d9bc0c465ce988c6cc30c80aa618fe18c28cb01839b893073698603f6acc07e3a17e640f2fcc7a05f5e100bde43097bc7422f288265e50c38bb5c8c976b8d42ebae405d0953cba118e1719aab2e333c85bc405cb787de16e36002d958365b2a878b5177796a2e922cf689659ed060b34a7016545fb2ca875458b131cb161a11605d512c0b74057bcf00aefb3695defb02b7023656e0368ac96ce9592cfa2aea54055adea4ab5ba4154468f2a88b245475164a8e9df14fb18029ef11e53ddfb0a68b2494d161c2958bda52b1760a4361b9486a1229020c05185ad4a309e3143af552875c3c505781ca0aecf1406f4027e066e4fc09509e5ec993cbce0274d64a4e9a5d89c6710138197527031604d727dc9ae4f31338a0926713c04c501b498a00f1312d0025e1c2a4bc36489671c392ce2f42553f6a4aa7dd894c5f01286b01250d460498619c930bfb123db0b247b424487ab0090dc7f921b72e23ed37e47da5688e9cf791d398a2362efa46c5ba88d24d0118ff13231fa5045b5a6c8b6b24114c30122984c844aa200895164912a0362210d4a4421600872e5090e5c662189b8a43130e88583b010a252b2144964420740c840e3810617a320c2d344100a4c8201011036640203fd6e407f5c87ffb308fff5521fbd1d23f7a2d07df0698fbe0581f78a403e74f047ce9a30f7bc471ef74803d6e40c7adc370f424001e768da3cecbc878da468f1b36e1df889e3bf0f9076ed498edda721d905c03afc75475f7530e9fba91d3f3f83a019b47403190e5fa3b1cbf4203938700720e3d8e41aee1c46546388be90701d2f8e03a501bc924237922486ea0500dc684f1b8cfe036a14d46d42180d8b37b1b1661835b59146b6afc0d59f801a9eb9a353d6486992188d323081a28e7e3451b6867bc5c8cf77e219bfcc0336a0f466d3db0cbcf111979c1c3285a4c650a870c84dc919099fc319f5c4633e050c65d401895ab2312b12061741a8c2e7821824f8e3049b305fbc508bf784c17d78402f6d9945edb210bbfdb3177f9dc2e9069c5d20a10b8958317129e02dc6c005b730f8b6e43a16a76922d4e69859c29d8b384e8163ade62c75b28581f9f8b03e8215ef3c02ba67dc574c4e0acf45d159e5b42acc7b45598c30a99675153289829fe00453fbda0a7d8c014ccfd22999c90525f038a4bd0c1465e9a28cbc3850d2c48a1a56c1406f4028027945004d909e774b13cedfc273a5644e748809b5ff7136bfb42676a244cec520989680130a6362614a284b636e896c62012a82ae25503c049dce8893b95212469ca248ce98487ab0090b14d121611c23cb09c4795d808dace111b5628230e414461b4808ac7cd1158f64225510044a8648894f9e10fcb1621f95604338748866fe410a1e12214394041d46d883a67a104852e20908f840d990080e9cf101d3281fdffcc3fbf0807e1b8b0fc34501f2dd2c3e5b4907b53230f6a4bc1e848003cf8a3879efc20f133221e260c03b9d5f8773a440ebd29a1d7a2083a4fcc8749ee60e6a27a1cd3f9039387007202d70e402a01c2ac9c38550306f65ab0dec8e01b89b4c3712e006ce4d70d9c4381ae5e3c35cb0f06acfc00d4b9d61a971b834942886928200cfe82a19fcb08335589866aaf60cae0e6195c0f8321d688643a040c65d4018bdb5c317af3061cb430c396241825b14304aa705f7ed50befcf817912442f223105d1f810ba3dbc16feab42dfd4205b8d800b5a70a16b4cb02cd9e9859b3860b0fb36161f3402be0d4857c1a40aee93e15dd2402babb685756ac0ae52ee15ca5c82b6ede856ddbc0ad237e15a46e82b256c8564a200ac8a7615914c02afc00855f7f60ab580a156aff82ab016855602c0aa568a154a8d02a89eb85513c60a9937615326d02a3e458547c880a8628a150c4802a07a98540f180a7d8c014f98c429f3170539bdb0a737a814d3f1c29a7e005305510a60aa014bd0d42979c1052bbe30a577ac149c5fc2938b105225e10a44b98147994c28f28e051dd570a3ba781464a8428c94b0514a590a29478143fd74287fad050bb370a172f4142ddc4285bb50506d3b0a0da4c1408f942811ed04fdc8109fb8f013ed86427da7c04f93eb09f27d013d304427a60204f02c509e058413ae774275ce904e9b2109d359c139c30427385904e297509c52b4137841426f07c04d98d909b3190136304c26c5e604d51bd09aa320134288c26850604cc15f09982a81320a6426411504c7a55098f4a01312d002618d084c319a097d98a12fb30025d2fd84ba5e0096f72212de96025b00384b5ffa09632de12c652825690e84ad20a0951cf212a39d0253e6e84a7ad609490de129217825016c84a02d40937bd6126f79824bbcb849777e092e8aa125ca3024991e8493238091d792123aed82452dd848a5b6090d546121a748242fa28485f42090362e1206c0023eb2d847d63008f225611e433023b64c8476bce08e9c3611d38182384c7847097208d87ca11b0f68233f8e8467f0608ce9b2119d0b0231ddd8463bb408beec2117dd7022d9b7845b36408af626115eb1822b88484570e008a586a114b0d022741a844e82a08954401128efc2251db0448a11089131811184ec22309b0441ed10883d9810f705421ee090439a93087352010e571421c98504359e3086b3c010c5c2c218b81042d49b085a92c10a5184214a1c042926b08524d41093d1421279a0420d0f0841a101072cfc20e588041aad5083539c106253c20c49f04146c10828d8010410342081fe040c2fd08185b0102e1c4205be504080f108101c8100febc201fd503fff7d07ffef00ff00c41fe00a03fbe4b07f7b900fdfcf41fbf9a03f3f6b07e7eac0fbf7641f7ee403ec4b507d88fc0faeeec1f5dd403e7c1707cf7d40f8f12c1f1e2403dfd5307bfa8c0f74f8c1ee9c203dbd1307b7a100f5fefc1ebfdd03d40c907a818c0f424001e810083d01f0079d06e0f39e481e602f83cc05c079030a0f205f81e208883c410a07805fe0f00be81dff5b83bfdf80778a960ef15001dc35b83b86b0076935e0ed26581d8dcd83b1b5e076145e0ec28781d660083acbf60751c760ea38e81d283b83a50720745e620e8b7501d09d583a13a8073adbe0e75b501ccc9a8399932072b35a0e566b01caae383955320723a520e474901c7012838e01c0714a060e293f81c3c0a8387780070cf820e19eb81c15be8382b6c06fe1920dfc3201bda00837b3e606f273a0de46c81bbae783775ce06e76460dcec781b809c837013606d8c860db18f81b597f836b2da06d14520da28981b27638364eba06c26e60d84dc01aebaa835d74a06bab060d755b01acd278359a4e06acfc00d57e2c1aafc303522ef06a45cc0d3e4041a7c43034e695069cd180d2a87c1a550d034711f068e2240d0dee41a1bda034246f06847b00cff6c419fed8033c4d906789a80ce2b5c19c569033587b066b0880cd4ce419a99703316630662cbc0cb743c196e84032a35506546900ca12cc1941f90326b33064d65c0c8c264191847031f805063f0040c6fbbc18df75031a95f06352680c61a1418c33d0314e450629c700c45634188ac6030dddb061bbb00c33fa418678c030a81f06150340c1bf641837e1030389306071040c037041806a203001a5060033c0bf224417e43802f921905f242c0bd6cec17ad9c02f3f7105e7d7c0bc8dd41791ac02eed0f05dda1c0badb5c175b6a02e7f8f05cff1c0b9e10c173bc302e485d05c90a40b846841708c902dda5305bb4840b71b0016da5382db3d805b4a8e0b694f816b7b982d6f5405a71ce0b4e39016818082d0300059d0e20b39ef816667382cccd80592d6e0b25a581630a382c614405857de0b0af7816107682c200e057ed220afda3015dfd182bbf9c05716360ae2c4015b13c82b609e056ab320ad565815912282b222a055dc720abb8a0155def82abbda05549ba0aa908815439882a8730054a5b20a94b10150fda82a1faa053d68e0a7acb014f1a4829e3100536da60a6dad814c0ca82981940529ec20a53d501493ae82926ce052389a0a471281474e6828e9b40516baa0a2d7401441a48288348050d0c20a1986814288c82851040503ef60a07db013f5cc827eb9204f72d609ee5a813d79c827ae2a04f0d3209e1a3813aaa2827552204e483a09c9050137d1a826f9e204de58209bcaf0135fd8826bfa604d1bea09a37a8132e998265d2e04c943209926d813164e8262c8204c4b40097e9d412fd27025c9df04b9394096618412cc2d025912904b2164095a03412b40602537e104a6fbc094187c12830a024ea25049d2b40935804126af3024a5050494a04091d404123a7e02445770488adc090dc64121b6602414fb04829d008f980c11f301023b5ad0476b4808e37cc11c69202385650470aa008d556c11aaa702325910464b0008bda64117b4c022e047045c02808b191411632202298910453100089adac1135b30223c9d0447918088c57c1118950220dd70441b74087806c10f005021b0cf04361880861db410c37d021822b043042c085519410aa2e02126510424c98083decc107bd5020deb1041bba80832ce410659a0209e570413ca0081c5ec1038b8020445d0408888080de6c101ba4020172b0402e3807fa93c0ff52201fbd3103f7a3807e409c0fc81101f8de103f1a3807d91740fb22c01f373903e6e4807c28a40f851201ef35503de5f407b7a6c0f6f4b01eb37b03d66d807a20b40f441601e848003cbbae07977080f2e0581e5bb203c64ea078c9c80f028481e04f403bb17a07762b00ededc81dbcee03b5bb6076b7500ec19981d832603ab1a207563380e974181d2e6e03a374e0746dc00e81e781d03c4039b19a07362e00e577f81caeee03907960720ed00e41c781c8318038b5b60716b580e18ca81c318a0380f560701e800df5a281beb10037bb3e06f76580dda1181bb408037172606e2d700db12c81b6258036b92606d71c80d9c3881b3864036210e06c41e80d73d581ae7a00358b3e06b15180d5e5e81abcb00352aa206a54580d363a81a6c4c03486760690ce00d188e81a30cc034343206868580cf8fa819f1f403395360672a380cd0aa819a14e033428206681e00cbd098197a12032a6320654c500c96068192c08032288e06450500c82178190424031b86206370700c5aed818b5da0311d2e06239580c425a818848a030d0e2061a1800c206981840ce030333a06066200bff54817fe4402fe58e05fcb080be5d8817cb9a02f4c0e05e97e80bbfce8177f9802eecaa05dd7480bac6b81758b602e64aa05cc9300b860b8170c1202dd6be05bab380b73f8816e7d402dc6c005b0a0c0b61400169d4502d3a84059e2440b3c3801663ab02cc6b00594ab40b294e0162e8702c5ce405828ec0b04eb015e50702bca080577d140aef52015c1d502b839005671ac0ace3301577b102aef4005566640aacad01552f902aa5e8054bda40a97af0150b2702a16480539fd40a73fa014db35029b50c053111c0a6218014a0d9029415c051f14c0a3e220145975028b2dc05157a40a2ab601435990286b1c0504cd40a0996013efad027df3004f7b3409ef07013cc5d02798a004ea57c09d4af013874f0270e9804d91d409b2390135fc7026bf1404d0bc409a17401321cf026439004bfd04097f9f012e4fd025c87004b7784096eec012ba41025747804a60a4094c0c01277b1024ef28049bb5c093769012545f024a8b4048cb9c091971012122b0242448047f04408fddf011f263023e494047454408e8a5011b16b02362c804644dc08c88a0118cf70231898045c1f408b8360114f710229ed8044c05408980001117d30222bf40443ad4088756010ef3d021de6c04340ec086818010b07302160d8042968c0852a201091290212230041c75c0838e60105229020a448040cbdc08197901030a90205f440404ce408099a00ff31901fe5f403f506c07ea0900fc47b01f88b003ed46c07da8400f961101f2c0403de10c07bc1e00f5b3901eb64003d6a8407ad4f00f424001e79b203cf288078f6280f1eae01e00a603c014007789e80ef0f601dc19a03b832807620680ec3f401d4cee03a99380743eb80e87d601d0a4a03a12100734d880e69a801c994e039328807179280e2f1a01c360a0386bd007095880e12ac01beb96037d72006ec6780dd8ce01b78b6036f12806de1e80dbaf801b3eb60367d5806c18680d830601acdb60359b5006abce80d578601a945203528500697a680d2f3601a26d60344d80067bb180cf750019e442033c708066d9b80cdb240197f1a032fe100651f680ca3e0019233a03244080644c780c898a018dc52031b8a006298d80c530a0186f3a030de600616e380c2d240183ade030759806019580c0312017d1a602fa2d805e98380bd2180179bd602f37a805d9ce80bb39a01734ce02e697005c02480b803a016e99a02dd27805b34180b666a01695b602d2b580598cb80b317a016337602c6288058bf080b17dc015fe7202bfcb005726980ae4c801598ba02b31600561b680ac2ec01567b202acf60054d2b80a9a54015028602a050005390680a7118014d14e029a29005282d80a505a0147086028e098050ff480a1fde014382e0286af00503c080a0776013deca027bd8004eb9d809d7300138d5e02719b804df70809bece0134d620269a9004c7528098e9e012ed86025daa804b9338097214012bef60257d3004a4398094872012627e024c4b0049278809249801234ba02469680481a68090344011da42023b458046b77808d6bc011ad4e0235a00046008808c00c011548a022a9000449e880893b801111fa0221d08043eaa8087d40010cdda0219ba004284f808509801074fa020e998041cb58083930010499e02092f804075a8080eac00ff31a01fe60003f4e2807e93000fc95201f927803e7c9807cf8200f74de01ee97803d322807a5ee00f49e201e937803d090007905500f208001df05c03be0200767bf00ecf2001d794c03af0600752c300ea54c01cfa8c039f4e0072afd00e55f401c6bc4038cdd007172f00e2e3001c093c038127006ee4b00ddc8c01b69f4036d36006d34f00da5ec01b172c0362df006b2c700d658801a7d64034f9f006933100d258c01a34dc034699006793700cf26801999cc03333300653d700ca7ac0193aa40326cd00640e700c81c0018b8b40317130061a5100c348c0183a3c03072c006079700c0f18017d90402fb1a005e3e100bc79c0174f5c02e989005d1c100ba37c016fdec02dfb8005ae1100b5c000166b2c02cd57005965100b2ba0016276402c4e5005779900aef28015985402b3080055b5300ab5e8015538402aa6e00543d100a8778014cc5402997a00521e100a437c014740c028e3f00510b500a2150014006c028005004effb009dfe0013a23c02742a004dfa7009bf400134074026809004bfef0097f8c012c0d40257a6004af090095e0c0127f84024fe700490130092014011fe94023fcd0047903008f1d8011bd9c0237b20045f95008bf240113f9c0227ef0044261008838c01102f402205700431a50086340010882c0210fd00413db00827a401040540207d500405130080a1c00fd7e401faee003e6e1007cdbc00f7d7401eef8003d843007b08400f27d401e4f6003bbdf00777a800ec68c01d89f003ae1f0075c3400e80cc01d0140039199007233000e0be401c17600380d7007015800dd77c01baed0036829006d03800d6afc01ad5b003554f006aa2c00d36b401a6d10033ffb0067fec00ccaac01995100326050064bc000c95bc01924800318f700631d800c2ffc0185fd002ff57005fe9c00beff4017da5002f26d005e48c00b97a40172ed002d989005b30c00b4cf4016962002cd9b0059b2400b047c01608c002b5c10056b6c00aa7ac0154ce002a99b005533000a784c014f05002924f005249800a195c014329002853d00509b8009eb0c013d5f0026f33004de440098ee40131d90026063004bfd8009605c012c060024d7b0049aec0090b9c0121710023a8300473e0008e0ac011c110022ccf0045994008897c01112b00217bb0042f700085c4c010b370020dbf0041b780080d740101ac001f907003f204007df2400fb56001ef0d003de00007945c00f28b001db21003b640007582c00ead0001d1cb003a38c00720f400e41c001be870037cf8006d80400daf1001b4fd00369f0006ae2c00d5c1001a231003445c006649c00cc8d00196970032c700063f0400c7dd00187570030e94005f96c00bf2c0017b39002f620005d60400baba0016d29002da5000593ec00b27b0016087002c0b8005739400ae6c001548b002a8e000530e400a61700146e90028d440050f5c00a1e60013c250027844004d20c009a410012d2d00259f0004b37c00966d00125150024a14004759c008eb300116770022cc0004501c0089ef0010f1b0021e340041eac0083d300100a30020130003f6dc007eab000f94f001f284003ca4c007941000eb85001d704003a0dc00740d000e4e9001c9a800379f4006f3c000d867001b0ac00350140069f6000d1ff001a3c80032e7c0065cd000c5750018ae000300dc005ffa000bf930017f1c002e6b4005cd4000b3c5001674c002b964005727000add50015ba40029f240053e0000a2af001455400274b4004e940009cd7001393c0025fac004bed000928300124fc00236140046bd0008c8900117b400220dc0044110008351001069c001fae4003f570007e2b000fc0c001e7fc003cfc000756b000eac0001c21c00383d0006ee9000dd28001b17c00362e00067df000cf9c0018dfc0031bf000611b000c19c0017ccc002f940005b25000b6400015d1c002b9200054fd000a9c00014e540029c80004faf0009f54001305400260800049e500092c800120c400240f00044d7000899400105dc0020b60003f7d0007e1c000f824001f030003b0300075fc000e014001bfc000358d0006afc000d324001a5e00031d50006390000bc9c0017890002e970005d0c000b10400161d000298700053080009b54001366000260b0004b7c00091fc00123f000222500044440007f9c000ff10001f7b0003e980007664000ecb0001b5900036ac000656c000ca900018d900031a40005dec000bbc00015910002b200004f0c0009de000139d00026a0000487c00090f000107900020e80003d9c0007a40000eed0001db8000361c0006c30000c1100018180002d740005a90000abd000156c00026240004c3000086900010c0000208400040800007610000eb0000195400032a00005a70000b3400016540002ca00004b100009540000fd40001f9000039700006dc0000cf400019e00002a1000052c000088c00010f00001fe000034a000069000009c8000138000022a00003c800007280000e4000013a0000260000036800006500000c4000015000001d8000036000003e000007400000c0000012000001600000200000028000004000000600000080000008000000 >>> (27*i)) % 134217728) i) = (fun i : ℕ => (0xaf83515f068ebbfb957749eaee91f5ca5dab94b8d71573adbb795b76eeb55ea5691bead23735914eab2297d64204abf00157dfd6aebc255ac04ab57fb55b596ab01655602baa27ad544f16a817754c9baa99367526426a3e45547c87a8628950c47ea1753d3e630a7cc5b4f11569cded539bd3a6b2bb4d3f1a9a7dfd30550a60a9f4bbb8295df152bbd5a5095549c5fa938b0d225e0a44b974869268eeab51dd3ba35ffb464a828c94ad14a58a2947745167687fae50ff59a1b65f42ddc285bb4d0706ba0da7541b496811f25023d9a00bf33f72027ee3bcf9aba9f27d53e4f9e7a6084f4c039e61933c0b1278160cec6459d73b93ae746738604e70b19cb70138a5d2714accdf0789bc2093783de6cc6c4d98c79b0b1f3546f26a8c7cd1afc9a144534282e660af4cc15399603f31e95263d27cc454698634130c6665f6624becbf97b4cf2e97ea5d2efcb6f7396c00d2d7fe658cb74b19499609f12b487256904ca9a33951cf12a39ce524374a485d945d63280b6250169c9c40d937bd526f7964bbcb49777d92b0d124c8f24991bc8eda691d79123aed6452dd48a5b5910537217d1242fa0c81b169035ff205ae63eb2d47d62f8f56971e44aa3c865c74e1a8e9c0b1cff1a384c74709718da9391b0f92361ecc67f1c8cfe0b19a4b231ddd463bb38bfb6117dd822fbadc5b36e8b66c7164ae22b8844570df8a586914b0ce293a5c4e83489d05312ef5e251df44a3b588c2751184d62282f441ed0883d970f952e1ee0a43dc118735250e6a3e1bcac4359e286b3bf0c5c2a18b80c30d4085a9350b5256150b9c2926a8524d3093d1212799c23636841a1d08341e0e59f41cb0f83943b06253a0c49ec15eb9828d81051afe082064103fb81e533030bf20616bc086328101e102038e01fd7403fa98034f6fffdf1fffbbbfc0307f8026feb8f5fbf9e3f7f337e854efcfda9f9faabefdd87dfb8efb58c1f5ddd3ebba77cf82cf9efa5f35073e3c4a7c788ef7f749efea93dfd457b7a24f6f41dec8eebd7fbe7aff72f50321ea062bd25ae7a0400f407bde602f3cc05b797290f20611e40bebc4c97788220f10425e017f3c02f977c052ef1529de29fbb86b6770d5eedccedda4d73b499576145cec2875d837a3acc007597eaea68a9d471d3a8e3974a0ece941c5d17113a13aa74274ee75b79ceb69b9c17e733268e664c5cacd63959ab72a904e474a1c8e91b8e79a71c048e3806dc528138a4fd70f5dee19f01c33d6b82b7c7056d6e03801bf86437f0c76f6800decf95bd0b33775ce6eeb9adcec89b9d8eb734fd6e0270dc04d5b63d336c6426d8c7ada28a1b4512b65a836c9d8cd93ae5b09b936136f6bdaaed75d51aeba4b59a4e6b349ad60229aafc5355f856a45dcd48b95a899034e69469cd16d2a879a550cb4a5e068e23cd1c445a1c85b437b8686f66cff6c19fed7b3cb836789b0cf134d9c56b338ad166bb86cd4ce19a996b31662662cbacbc16996e8732dd076546a8ca8d1d9415d326b3264d65ac8c26191846b2151863f008c7e0058df7731bee9634ee2c61a118c33cb14e44629c6ec4e96d88ac631158b61bbb4c3775d86653b0a81e615032c1bf61837e0b05f04607124c0e205800d230019d5fe24ebf22417e437af92185f242abe0dcd7ad9d2f5b375e46e8bc8d5d78a97aeed0e5dda1abadb5975b69aea7565cff1cb9fe357242e2e48515c7260b84681708c8adda525bb482b72cb96d2a32da53d5adee4b5bd4d6ae5f2d38e65a71c6b40c016817facee135999ccb3335d64b5b2c969558ffe4b18519630a1ac2bee5857bab047415fb482bf68b577f44aefe6d5d1ddab8b1a57161ead56615aacaab354d564488ac88a55771c2aee27558cf8aaef7955decaa8730550e5ea960355296c2a52c3543f68a87ea54f5a329eb2b53d26ea6db494db5aa98194530326a5e7414a7b0294f53523898a471254855aa8e9cc51d366a2d75145ae7a89c08510690a20d1d4288c285103505a4aa07de940fb5a7eb984fd7229ef7dd3dcb527b9694f0d309e1a353aaa22755214e9e909c907139209a6f2c04de5769b7e9135fd826bfa54d1be89a37a533867265d324cba5a98b27131640a601844bf4e897e9352e4ef25c9c94b30c09661652c920a5680c4ad01694df8129beea522764a0c3c94184d26b0024d5e54965da92941125280a4750048e9f69115d9222b6a442d24829f490539d1f30123e60147a59e8ed6b11dad1a38564470a9e8d89d91aaad23554d464b208c95fd17b4c22f69745e55c8b191116321a298904530fe8a09dd135b5226b6544793888f22d10966220dd6441b728780690f004a1b0ce4361868689990c11521821542a8c885516d0990f212650424c9683dec907bd4a0cb3841966683075d04f2b209e4f40e2f481c5bd028b8a0445c408886805ca900b8d9fea4e3fd4867f868cfde981fbd1b3f204c7e4084fb8909f645c3ec8ae7cdce0f9b919f0a283e14467c00ccf6f4d1ede953d66f47acdacf479e9e882c3d1056797758f2ee09e32743c64e27878dcf02841e04f33bb1787762aced6ed1dadd33b5a02760cc8ec1929d58d03ab19a74f12ce97411d2e6d3a079c740f0ce6c661cd8b739959672bbf8e57769c83ca390766716b68e2d6a9c594338632870c624e03d51c079f37cebe6f7678deeca9bb42237680e6e2e48dc5ad9b75fc36c4b06d895cd9c381b386336210c6c41e4d823a9ae7aa35cf3e6af2f0d5e579a9550352a2a6a49d8d363a1a6c4b348674690cdcd10261a1a1834342a67c7d0cf8f999ca9a33951a66b9e4cd0aa19a14d32f42465e844ca98c19531332785e64b030c960399042e3208466370c0c6e0d98c9cf316bb462d764c474b188e5530d0e061a17cc2b949840d230819a606670c0cc397f2c62fe5825f939cbe5d817cb992f4c0c5e97e4bbfce177f972ee4725d6358bac5a9732542e64965c3058b860896ff322dcfe05b9f4cb614116c27f2d3a885a7504b46319678902cf0de594ab0b294d962e862c5ce2586474b051d1609d52bca0c57940cae0ea15c1c72b4b205671a8ace329577b02aef3e554be0aa9799532cd2a5ed054bd74a8593150b2329cfe8539fcca622314c42f297e1e528360a5056947c5228f8865165d0a2cb6944b17286b3050d634a099a14132b27df584fbe5c9eb8993cc5c27989e4ea5789d4ae93874e270e964d91d09b23893634f2685e04d0b9c990e71321c725fe804bfcf49778092dde025bbae4ae90095d1d92982825302e49eaa893bd812779324a8bc495164919731232e124245448488c902f311f26223e4924745408e8a491b16a2362c646461c8c89b11911322e0f845c1ac8a7b8114f6b22602844bffc88e36910eb4221d5643bcf08779a90d03a21a05e42c1c88583590a6f221225042445c838eb1071cb20a45041488c8197b1032f120629c404ce0809998ff3181fe5f23f50687ea088fbbda1f6a343ed41c7cb080f96011ef0843de0ec7ad500f5a9d1e8b3c3cf36079e508f1ec41e3d5a3c0148780278ee0cc1dc1923b3f40762060ec3f31d4cec3a9934743eb0e87d51cd36039a69c72cd38e4ca61c994238bc907178c8e12b01c255637d7286fae38de2fd1bb19c3763346de2d0dbc491b3eb4367d546c1860d83051ad830359b686b3698d4a281a942634bd306979a8d136a1a26be33dd8867ba78cf56419b66c336c8c65fc60cbf831947d8328f7c644c70c898918fc1e31b8a0637138c531a18a61230de7061bcb8c1d6e183aca301970601950c031117d1a42fa2d45e6f50bcde91767382ece645cd330b9a5b171c502e01205c01c8b668216ccd22d2b685a56a8b31961662f22c5f8058bed8b15f515fe702bfcac572690ae4c71598b82b315c559ec0ab3d7153a722a695854d298a814215027e29a298534518a505a14a0b228e10851c128a2403143fd0287f74503c00a077513dec827bd7c4eb9d09d72f137dc026fb344d57509a6b0134d46263a904c74e8976c212ed52257de84afa58948721290e224c5e44989f09312b1234b8246964481a609034311da4023b45446b5308d67f11802023002c45b7788aa4411547e224f40449db887d5410fa7e219bb04337388509e10a12e20f20441d3e083a6510499c2092f44075a080eab0ff3181fe5fc3f25407e49d0f9f241f3e043e0b287ba6e0f74ba1e93c03d26e8790540f207e1df0583be018767be0ecf1e1d4b083a9528745e80e7d441cfa6c3957e072af90e2e5c1c5c5c3812707024d0ddc941bb91436d3e06da6b0d92aa1b1728362de86b2c60d65861a7d6034f9e868d360d1a6219e4d833c998666720cccca194f58329ea864cb10c81cc19037c31716062e250c34a018691430732060e640c12f21825e4303cb06078b0c09201812402ffd485ffa90bf58817eb102fb2005f6330bebc217d7842f88005f1000bd84217b0842f3a205e7440bc7c0178f342f13485e2690bbb201776402ec5c85d8b90ba7c8174f902e8e005d1bd0b9f00173c442e78885ca400b94801715c42e2b885c0a40b814816fde82dfb785bbd90b77b216dc402db8805b2490b649216b8402d6ff85ad840b5b0816a3042d46085a4000b4800167d042cfa0859aca0b355a166a102cd420595c90b2b921644402c888058c590b18b21627602c4e48587a40b0f48160bc42c178857e400afc8015e6442bcc88577980aef2615d3902ba720570390ae07215ae402b5c80566e90acdd21598502b3078562440ac4881576842aed08559000ab2001553802aa6d8554610aa8c21545842a7e2054fc40a9652152ca42a3480546900a87a0150eec2a0fc8541f90a7ac814f59029c688538d10a688014d1002998a0532f30a5f6214bec429592052b240a4d32149a64291080522100a43c01486f428ec4851d890a320814641028a408514810a216814429c288000510000a1702142e04283820507040a0512140a242800d05000909fc2013f84027ccc84f99909ea4813d4902785884f0b109dff413bfbc2762004ec4009cfa2139f44271b204e36409bf4c137e7c26f7c84def909b520136a4026b1484d62909a458134710268e204d01c09a022133584266b084c9000992001312842625084c04409808812ffb825fe284bbe90977d212de4025bc804b33909667212bc202578284aee4095dc812aa442554884a640094c801287c4250f8849fe0093f9a12769024ed20499590932b212544024a880490c909219212404824804848c840919081221042442084840009080011ff0423fe0847fa408ff3211ee1023dc204774908ee9211cc4023988046f6608dec611bb642376c846aa408d5481199c42333884624008c480117e5022fc8845e1108bc2211679022cf20455b908ab72114828228c8045190089fcc113f74226b4844d69089288112510222908445210882001104002205e0440ad0879c210f38421c620438c408695210d2a4218d204319f08612010c2402163c842c790850c810a190212288424510844141087e4210200420400838621070c420c12041824082832105064209ed0413d108202010404020604840c090810081020102028904050d0808021010042000004000007f8020ff0041fc0203f80407ebf00fd76c1fa0483f40907e0200fc0401f60c83ec1907d0480fa0901f37003e6dd07c8620f90c41f02003e04007b8a20f71441ec3203d86407b0840f61041ea3c83d47907a24c0f42401e84803cca90799520f27d01e4f583c8c40791880f13841e27083c1000782000ef4841de9083bbde0777a60ee5101dca203b569076ad20ec6401d8c803ae1e075c320eb6e41d6dc83a9e40753c80e98441d30883a2400744800e80c81d013839e71073ce20e6a901cd520396d9072db20e4c401c98803919807232e0e3d241c7a4838b840717080e1f041c3e08384000708000e0be01c1758380410700820df2101be420378c906f1920dd7781baec83751006ea200dc5641b8ac836da406db480da7c41b4f883682806d0360d99001b32003629106c5220d7b901af72035b3906b6720d6af81ad5a83579006af200d4fa41a9f483504406a0880d3bc01a6d6034da10699420d32841a480034900068ac20d15841a0e20341c4067ff40cffd419f14833e290675200cea4019b7c8336f90666c80ccd90199550332a1065fa20cbf4419620032c400651620ca2c4193020325df064a480c9490190cc832199063c200c784018d44831a890631ec0c63ac18b820317040627020c4e04188000310000619020c3204185ff030bf90612080c2410182c48305890604200c084017fab02ff4d05fd320bfa6417d9202fb2405ef620bdec417a2002f44005e4d80bc9141786882f0d105dac80bb590174fc82e9f905cd200b9a40172f402e5d905c6520b8ca416fe202dfc405b8c20b718416cc402d98505b2000b640016ad082d5a105a4880b49101677482cee9059b340b3644165c802cb900596400b20e41641c82c4e40589c80b0644160c882c11e05822e0af90015f2002baf10575e20ade9015bd202b5c0056b6a0ad16415a2c82b1100562200ab724156e482aa840555080aa668154cb82a741054e820a90001520002a0c10541820a784814f04829d84053b080a692414d24829710052e200a4f64149ec82924e0524960a429014852028d71051ae20a290014520028711050e220a1958143288283e40507c80a02e41405c827d9004fb2009eb0813d5e827a6904f4d209dd1013ba202742104e84209c40013880026f3204de4209b784136f0826ac404d588099ea4133d482649004c920098ee0131d882617904c2f209799012f32025b5104b6a209610012c2002581604b0160954c412a9882522404a448093c641278c824d7a049aea09304012608024909049212091810123020245c5048602090c04121730242e104800009000011e80823d0104740808e81011c15023821046e1208dc2411a0802341004623208c46411712022e2404599c08b32411598822b3104508008a100112a88225510444c80889901112f022255043ef2087de410e48021c900433520866a410bdd0217b7042d88085b10109f08213e104220008440010710820e21041b7c0836ec105a2020b440410d20821a4102c80205900406b8080d5c1015c8202b903ffc807ff900fe8881fd1103f48007e9000fc8301f90103eee207ddc40fa5201f4a403e3b207c7640f78801ef1003de1807bbfc0f62481ec4903d30807a6100f36081e6c103ca2c0794540f20001e40003c2820785040ef4201de8403b792076f240ed9001db1f03b2200764400eb2c81d65903a748074e900e8e501d1c503a1e20743c40e72001ce40039722072e440e47201c8e40390780720dc0e31c81c639038720070e400e07481c0e9037d0c06f9ec0df2201be44037bd606ee840ddd081b90003720006d9840db3081b4fc0369ee06cf100d9e201b12903625206ba400d74801abf90357f206ae280d5c081a9640352c8069b440d36881a4400348800688c00d11681a1b1034362067c900cf92019c990339320668400cd08019926033232065e240cbc4819504032a08064a040c940819000032000063f000c7dc818d81031b02062c100c582018889031112061d580c3a4818610030c20060e640c1cc81812403024805fac40bf58817e5a02fcae05f1000be200179d102f3a205dd900bbb201758002eae605d3e40ba7c81729002e52005c0a40b814816dc402db8805b4a00b693816b6102d6c205a4000b4800166a102cd420593e80b27a81644402c8880587a40b0f4815f9002bf200574e40ae9c815ce402b9ae056b900ad7201589102b1220559000ab2001548a02a8de054fc40a9f88151a402a348053d640a7ac814d10029a200530e00a616814ac90295920522100a442014641028c820510000a2000143d60287960507040a0e0813f84027f0804f52409ea4813c2402784204ec4009d880138d90271b204da9009b5201348202690204d1c409a388132a202648004c90009808813011025bc804b7900966f012cd902577204aee4094c8012990024ed2049da4092a2012544024a280494240919081232102420004840008f70811ee1023acc04759408e62011cc4023552046aa408c48011890022cf20459e408b3b01165f0228c8045190089288112510220800441000878d010f19021c620438c408612010c2402143204286408408010810020f54041e94083048106090208080410100810081020102014404025c0800001000001fc0203f80407e0200fc0401f41203e82407ca700f94101f02003e04007b0c80f61901e84803d0900794900f28101e46203c8c40782000f04001dca203b9440763200ec6401d70803ae040753c80ea7901d12003a2400735480e6a901c9d003934c0726200e4c401c5c2038b840708000e10001be42037c8406f3e00de7701ba8803751006db480db6901b32003664006c3300d85501af72035ee406af200d5e401a8220350440692000d24001a3fc03478c0683880d071019d48033a900666c80ccd901973c032e640658800cb10019292032524063c200c784018b82031704062ba00c56f0188000310000612080c24101810803021005fc900bf8d017d9202fb2405e8800bd100176b202ed6405cd600b9a701734802e69005bf880b7f1016c8002d90005a4880b49101678802ce940597200b2e401627202c4e4057c800af90015bd202b7a4056ea00add101588802b1100555080aaa101520002a400053e400a7bf014ec2029d84052e200a5c40148520290a40515700a2a9014520028a400512100a0f90141f2027d9004fb2009dd1013ba20274b004e93809c40013880026ac404d58809924013248025fa804bec809799012f3202584004b08009489012912024c10049820092820124fa024604048c0809000012000023a0404740808d84011af202341004682008b89011712022840045080088990111320220d804410808724010e480216c4042d8808440010880020d40041a68082d10105a2020590040b2007ff900fff201fae003f56807e9000fd2001f4a403e94807bc400f78801e98403d308079fe00f3ee01e40003c800077a100ef4201d91003b2200756a00eabe01d3a403a7480739000e72001c8e40391c8070e400e1c801c2180383c806f9100df2201b90003720006cf100d9e201b1780362d806ba400d74801a9640352c80691000d220019f78033e68067c900cf92019a100334200654100ca820190000320000637e00c6fa018b040316080618400c30801812403024805f3200be4e017c4002f88005dd900bbb201729002e52005b7100b6e2016c9002d8f805a4000b48001644402c888057e400afc8015d1802b918056b900ad7201564002ac800546900a8d2014e50029c780534400a6880148840291080510000a200013f84027f0804fae009f52013b1002762004da9009b5201324002648004c1400981e012de4025bc804a640094c8012544024a88048400090800120c00240e804731008e6201189002312004519008a3201135802264804410008820010c24021848042040084080105d8020b580410100820201000002000003f01007e0200f82001f02803e04007c0800f42401e84803c1000782000ec6401d8c803b020075fa00e89001d1200393100726200e10001c20003804006fee00dd4401ba8803664006cc800d5e401abc8034c800697600d24001a480033a900675200cb10019620031e10063c200c750018e380310000620000c08401810802f44005e8800bc9801788802e69005cd200b640016c8002cb900597200b1000161c802be40057c800ac4401588802a4000548000a618014c18029710052e200a290014520027d9004fb2009c40013880026d4004d9600992401324802584004b080093040126080247e0048fa00900001200002341004682008a1001142002224004442008724010e48021100042200081640102c801fe6003fc2007e9000fd2001ef1003de200790000f20001d98003b2a00764400ec8801ce40039c80070e400e1c801b90003720006d6000daa801ae90035d200691000d220019a100334200656800ca880190000320000618400c308017c4002f88005de800bbb801729002e52005a4000b480015f9002bf200564000ac7801564002ac800534400a68801440002880004f08009dd8013b1002762004c90009920012990025320048780090e801210002420004624008c4801104002208004204008408010780020e600400000800000f81001f02003c1000782000eec001db6003a2400744800e10001c20003664006cc800d86001b0a00349000692000cb100196200310000620000c10001816002f44005e8800b640016c8002be40057c800abc00156a002a4000548000a29001452002710004e200098800130a002584004b0800900001200002284004508008680010be002110004220007e9000fd2001e40003c8000760000eae001ce40039c8006e4000dc8001a4400348800654000ca6001900003200005f1000be2001690002d2000594000b26001564002ac800510000a20001324002648004b000095200121000242000441000882001000002000003f40007e2000f04001e0800384000708000d24001a480033c000676000c40001880002d90005b2000a90001520002a000052a0009c4001388002400004800008880010e800211000422000790000f20001b9000372000690000d18001900003200005a4000b48001440002880004e00009b800121000242000400000800000e40001c6000384000708000c40001880002a40005480009c00012e000240000480000790000f2000190000320000610000a2000144000200000400000740000d4000188000310000480000900000e00001900003200005c00008000010000014000024000048000070000080000100000100000200000200000000000000000 >>> (23*i)) % 8388608) i := by
  let p := (fun i : ℕ => (0xbe604b77cc079af71ff05ed7cb9bdaf6f17a02986f404f25e69ec0bc524a378a485aef7ed05dd1bcdbba36f975e670eebcc4b5d75c80ba418ef7482ee2e7ddb05cc9f33b993d557206902e395aadc72b4cb83623f706bfeae03c905bc5eddb78bc9d6e36002db67c0db6cf50b62cd0f6c59002d89b705ac0833b580fb96a65702d35becda6b76eb43e94168518e6d0a2ff59be775b37ce896694e02cb5596d96a9aeb2564c16454c56c8a87a58be849b17cd2162c4502c357b8d86ad2ab06e0416056486c0ac3f57c2849af84c695ef3c02bb635ad76c684ae85bc15c67716b8ce9e56c8cc0ad89feb5b1381ab38941d671176ac9d741587dbf6b0fb3a55d4a80ab99e7f5733b9aabcf0ad579d24aab52c154967eea92ce354e0840a9a49f3534914aa3f97dd47f23ca8cce4150b413ea1672953ec600a7b5a1f4f6af7a9c4242d3882e4a6e49c14cdaed699b43852f83c0a5c99db4b92ce2948dc5d291a8ca4fc54149031469205f65204180a3db08f47b5fe28cf836d19f00ea3140c14539c0e8a729b510ff40a1fcf6343f9a92856ccbd0ad682a12bc41417087682e03b501bd00a01d15f403a1827df886cfbefd29f437c13dbedf67b7d7d4f27ac09e417673c82cd27687d5ced0da89d5b3413a0818e740fda4e338809c6314738c5ca26f0e04cde1b709b72ec136461de6c8c294d4417d9a87f7534fd90267b3caccf64b2998aa41329fa06653bb84c5bd0798b7755312d002606a27cc0d19897a25c12ef8a265df0e04b6fd6796df8192d5c702591969cb2325695ba1412b5729656ae2f4a8811b9510119298be0251e6d3ca3caa493dcfbf27b9f4a4f473049a11d993421b125bb5024a9cbbc9538e4920f88b241ef1247a61048bc2a991783b521eac02438322c8705e6904cb63209963a4004f047dd33d8fba6291e47aae3c8ef347868c08e8ccfb1d197da3863d046fb5ad8df6b1d1abc74e35782f46926808cc7c83198f62230cd47c6197068c30ac1173b26e2e75b4459e4408b0694f160d21a29be03c537a828a4864113b8d3627705144aa20089481d7129002a22cf7ec459e9c88601c110474ee208e5e43ca3fb87945010ed7f021c066bc380c388677d410ce187619c26e42eea5d85dd2a50b07602151dbfc2a3a1e84b7b63096eb2a123e304214983842926d0736d020e68eac1cd102830922f06120ca0a9d10413f479827e86503e0b1607c14440d9900816304b02c5bca033ca3c06791280befc10084ba601094b3fe56c07fb0e92ff61aa9fc938bbf926947ed6b40fd34505fa68483f070ab7e0dfe0fbc5201f6167ebec2b5c7cf5f6ef9eb8c9f3b9b03e355537c6a7e4f7f4901ef7de5bdefba87b54232f6a83a9ec18903d654157aca7a4f48413de907da3d0900079b7c3af36f681e4a7b7bc94f64791ddc0f143c2de287533c14dc07818e1af0317a1de52c3bbca53a7735940ee14c05dc28ee3b417657682c14ec82e01d7ff57baffe9875776f2eaee351d535303a75c5174eb850e8cdbcdd19b433a2c94073e5beee7cb629cd941039b0f777361e30e5b7a85cb6f0f393870072569c2e4acf89c7476eb8e8eb2717cbc0e297715c52e4d38612cf70c2568e111301c0f95eb81f24e6fb763edf6e901be51d0379851d6f308e8dd53a15baa72137502806e29deadc538f1b6b0b036d4a656da946cda4fe85b49fc8365c0406ca9046d951ef1b09e63b613c626bc3e40d759055aeb1d13591ed16b23cb4d59f801aa937bb5526926a246a6d448941a76e7034d391b69a7124d248ca5a4910e3473bc068a6922d14d141a09cbdb41391c67f3540cf526c59ea47c3395bbb672b638cdfe6019ab73ab356e4066319b2cc632d9982c3032dc8bd65b90f0ca788ed94f041328b74064c14a6c9823b9911e69b223c566422c40c7917958f21ee31a77a3634ee64c65d4018b559eb16ab026259eb6c4b36c188e9f030f0d3961e1a34c2d251d85a48430a32c060edfe2c1dbfa181ce1bb039b5e6052340bff4d657fe94e2fc00395f7fee0bebc2017c2a1faf853b05e93166bd25b1979a7b02f0da135e1b3d4bb4830576904c2ebae405d2c446ba5835172cf95ae59d105c81a40b87b4b570f6732de3c5d5bc76e0b71b0016d4303ada85725ad75bab5ae9696a65702d317535a62d58b3d9b5567b3452cd29c0597b1d6b2f5b1164217fac841a858b1140b13392d6266ee2c127fd5824fd8af79e015ec5efabd8a185740abaae812295b3535ab6690a56c8cc0acb508d59693d2af2e7955e5cdcaba950155db87aabb60a5506e9aaa0dc815382102a4bea75497a14a84ae0d50959529f630053b649ea76c8c94d1eb1a9a3b5e52f83c0a5b4f1d4b697429342895268438a40830147e8afa8fd1385189d0aa3137b1447473a88e688510ff40a16254542c43a2822ec75045c94a037a013f5359a7ea59a4f686fe9ed0b293c9eb0277e5ad4efcad89d2359d3a45b32719c404e2425a9c47a1936e605a6dca524d4d05e9a99d7934fd9026719a94ce32b098f45fd31e8b12625a004c0cc2298195192e8cc2a5d172c4b571c0967195d2ce320256852f4ad099094d17f529a2cd25317c049ff04693fdb19266414a4cc7ee496ed40925e6c524bc8b24633b948c64e090f56012177e9a42ef1a47f53ae8fea2891e3acaa3c757c47868c08e4bf4d1c97e223611b746c20f08d24d011980caa33014a45f9cfe8bf34a116791022c9bd345933a08a60af514c09d2264b1b44c94fc8954401118ecba231c1e44004be88007a90ed7f021ce107439c120866e3f50cdc3e216b39942d66bc8583b0109d588a13aa54421308e8425e490736d020d8c3941b1494829d54d053a3c207645740ec72c81b32010228eba044fc240290768051fa8ff95b01fe4dcf3fc9b147ed14acfda1e81f838c93f071087de2900faa4119f547de3e4b8167c96b78f7f4901ef706f3dee0b87b258c4f64a861e9a84d3d34fd47a12000f34a4e9e692fa3c7324678e5dd0f05b349e0b6103c14dc07773e6ceee75a1daf5393b5ea247641700ec09eb9d811f03aa6a4a754d1a8e92aa69d254043a2c94073e088ce7c06d1cc9c6739935887277a1ce4ef261c9c38038e426671c8208e226ce9c44cfe38444c0705ecbce0bd621beb24f37d604c6efd79cddf9101ba814037260566e4c078db2ec79b65ce43675e2a6ceb890d970101b0f2ad361e39c6b851c4d709bc1ab6f45356d7546acfc00d45a459a8b1ee34bdf2e697bd88d1cef01a330f5346614c68203dcd0407019ddd3133bb89466ff300cd8e7e99b1c64330fd16661fa18caf08f995e0d6328b74064d1c14c9a366190a3ef3214528637d7c4c6fa3518cba80316ce0262d9bc0c465ce988c6cc30c80aa618fe18c28cb01839b893073698603f6acc07e3a17e640f2fcc7a05f5e100bde43097bc7422f288265e50c38bb5c8c976b8d42ebae405d0953cba118e1719aab2e333c85bc405cb787de16e36002d958365b2a878b5177796a2e922cf689659ed060b34a7016545fb2ca875458b131cb161a11605d512c0b74057bcf00aefb3695defb02b7023656e0368ac96ce9592cfa2aea54055adea4ab5ba4154468f2a88b245475164a8e9df14fb18029ef11e53ddfb0a68b2494d161c2958bda52b1760a4361b9486a1229020c05185ad4a309e3143af552875c3c505781ca0aecf1406f4027e066e4fc09509e5ec993cbce0274d64a4e9a5d89c6710138197527031604d727dc9ae4f31338a0926713c04c501b498a00f1312d0025e1c2a4bc36489671c392ce2f42553f6a4aa7dd894c5f01286b01250d460498619c930bfb123db0b247b424487ab0090dc7f921b72e23ed37e47da5688e9cf791d398a2362efa46c5ba88d24d0118ff13231fa5045b5a6c8b6b24114c30122984c844aa200895164912a0362210d4a4421600872e5090e5c662189b8a43130e88583b010a252b2144964420740c840e3810617a320c2d344100a4c8201011036640203fd6e407f5c87ffb308fff5521fbd1d23f7a2d07df0698fbe0581f78a403e74f047ce9a30f7bc471ef74803d6e40c7adc370f424001e768da3cecbc878da468f1b36e1df889e3bf0f9076ed498edda721d905c03afc75475f7530e9fba91d3f3f83a019b47403190e5fa3b1cbf4203938700720e3d8e41aee1c46546388be90701d2f8e03a501bc924237922486ea0500dc684f1b8cfe036a14d46d42180d8b37b1b1661835b59146b6afc0d59f801a9eb9a353d6486992188d323081a28e7e3451b6867bc5c8cf77e219bfcc0336a0f466d3db0cbcf111979c1c3285a4c650a870c84dc919099fc319f5c4633e050c65d401895ab2312b12061741a8c2e7821824f8e3049b305fbc508bf784c17d78402f6d9945edb210bbfdb3177f9dc2e9069c5d20a10b8958317129e02dc6c005b730f8b6e43a16a76922d4e69859c29d8b384e8163ade62c75b28581f9f8b03e8215ef3c02ba67dc574c4e0acf45d159e5b42acc7b45598c30a99675153289829fe00453fbda0a7d8c014ccfd22999c90525f038a4bd0c1465e9a28cbc3850d2c48a1a56c1406f4028027945004d909e774b13cedfc273a5644e748809b5ff7136bfb42676a244cec520989680130a6362614a284b636e896c62012a82ae25503c049dce8893b95212469ca248ce98487ab0090b14d121611c23cb09c4795d808dace111b5628230e414461b4808ac7cd1158f64225510044a8648894f9e10fcb1621f95604338748866fe410a1e12214394041d46d883a67a104852e20908f840d990080e9cf101d3281fdffcc3fbf0807e1b8b0fc34501f2dd2c3e5b4907b53230f6a4bc1e848003cf8a3879efc20f133221e260c03b9d5f8773a440ebd29a1d7a2083a4fcc8749ee60e6a27a1cd3f9039387007202d70e402a01c2ac9c38550306f65ab0dec8e01b89b4c3712e006ce4d70d9c4381ae5e3c35cb0f06acfc00d4b9d61a971b834942886928200cfe82a19fcb08335589866aaf60cae0e6195c0f8321d688643a040c65d4018bdb5c317af3061cb430c396241825b14304aa705f7ed50befcf817912442f223105d1f810ba3dbc16feab42dfd4205b8d800b5a70a16b4cb02cd9e9859b3860b0fb36161f3402be0d4857c1a40aee93e15dd2402babb685756ac0ae52ee15ca5c82b6ede856ddbc0ad237e15a46e82b256c8564a200ac8a7615914c02afc00855f7f60ab580a156aff82ab016855602c0aa568a154a8d02a89eb85513c60a9937615326d02a3e458547c880a8628a150c4802a07a98540f180a7d8c014f98c429f3170539bdb0a737a814d3f1c29a7e005305510a60aa014bd0d42979c1052bbe30a577ac149c5fc2938b105225e10a44b98147994c28f28e051dd570a3ba781464a8428c94b0514a590a29478143fd74287fad050bb370a172f4142ddc4285bb50506d3b0a0da4c1408f942811ed04fdc8109fb8f013ed86427da7c04f93eb09f27d013d304427a60204f02c509e058413ae774275ce904e9b2109d359c139c30427385904e297509c52b4137841426f07c04d98d909b3190136304c26c5e604d51bd09aa320134288c26850604cc15f09982a81320a6426411504c7a55098f4a01312d002618d084c319a097d98a12fb30025d2fd84ba5e0096f72212de96025b00384b5ffa09632de12c652825690e84ad20a0951cf212a39d0253e6e84a7ad609490de129217825016c84a02d40937bd6126f79824bbcb849777e092e8aa125ca3024991e8493238091d792123aed82452dd848a5b6090d546121a748242fa28485f42090362e1206c0023eb2d847d63008f225611e433023b64c8476bce08e9c3611d38182384c7847097208d87ca11b0f68233f8e8467f0608ce9b2119d0b0231ddd8463bb408beec2117dd7022d9b7845b36408af626115eb1822b88484570e008a586a114b0d022741a844e82a08954401128efc2251db0448a11089131811184ec22309b0441ed10883d9810f705421ee090439a93087352010e571421c98504359e3086b3c010c5c2c218b81042d49b085a92c10a5184214a1c042926b08524d41093d1421279a0420d0f0841a101072cfc20e588041aad5083539c106253c20c49f04146c10828d8010410342081fe040c2fd08185b0102e1c4205be504080f108101c8100febc201fd503fff7d07ffef00ff00c41fe00a03fbe4b07f7b900fdfcf41fbf9a03f3f6b07e7eac0fbf7641f7ee403ec4b507d88fc0faeeec1f5dd403e7c1707cf7d40f8f12c1f1e2403dfd5307bfa8c0f74f8c1ee9c203dbd1307b7a100f5fefc1ebfdd03d40c907a818c0f424001e810083d01f0079d06e0f39e481e602f83cc05c079030a0f205f81e208883c410a07805fe0f00be81dff5b83bfdf80778a960ef15001dc35b83b86b0076935e0ed26581d8dcd83b1b5e076145e0ec28781d660083acbf60751c760ea38e81d283b83a50720745e620e8b7501d09d583a13a8073adbe0e75b501ccc9a8399932072b35a0e566b01caae383955320723a520e474901c7012838e01c0714a060e293f81c3c0a8387780070cf820e19eb81c15be8382b6c06fe1920dfc3201bda00837b3e606f273a0de46c81bbae783775ce06e76460dcec781b809c837013606d8c860db18f81b597f836b2da06d14520da28981b27638364eba06c26e60d84dc01aebaa835d74a06bab060d755b01acd278359a4e06acfc00d57e2c1aafc303522ef06a45cc0d3e4041a7c43034e695069cd180d2a87c1a550d034711f068e2240d0dee41a1bda034246f06847b00cff6c419fed8033c4d906789a80ce2b5c19c569033587b066b0880cd4ce419a99703316630662cbc0cb743c196e84032a35506546900ca12cc1941f90326b33064d65c0c8c264191847031f805063f0040c6fbbc18df75031a95f06352680c61a1418c33d0314e450629c700c45634188ac6030dddb061bbb00c33fa418678c030a81f06150340c1bf641837e1030389306071040c037041806a203001a5060033c0bf224417e43802f921905f242c0bd6cec17ad9c02f3f7105e7d7c0bc8dd41791ac02eed0f05dda1c0badb5c175b6a02e7f8f05cff1c0b9e10c173bc302e485d05c90a40b846841708c902dda5305bb4840b71b0016da5382db3d805b4a8e0b694f816b7b982d6f5405a71ce0b4e39016818082d0300059d0e20b39ef816667382cccd80592d6e0b25a581630a382c614405857de0b0af7816107682c200e057ed220afda3015dfd182bbf9c05716360ae2c4015b13c82b609e056ab320ad565815912282b222a055dc720abb8a0155def82abbda05549ba0aa908815439882a8730054a5b20a94b10150fda82a1faa053d68e0a7acb014f1a4829e3100536da60a6dad814c0ca82981940529ec20a53d501493ae82926ce052389a0a471281474e6828e9b40516baa0a2d7401441a48288348050d0c20a1986814288c82851040503ef60a07db013f5cc827eb9204f72d609ee5a813d79c827ae2a04f0d3209e1a3813aaa2827552204e483a09c9050137d1a826f9e204de58209bcaf0135fd8826bfa604d1bea09a37a8132e998265d2e04c943209926d813164e8262c8204c4b40097e9d412fd27025c9df04b9394096618412cc2d025912904b2164095a03412b40602537e104a6fbc094187c12830a024ea25049d2b40935804126af3024a5050494a04091d404123a7e02445770488adc090dc64121b6602414fb04829d008f980c11f301023b5ad0476b4808e37cc11c69202385650470aa008d556c11aaa702325910464b0008bda64117b4c022e047045c02808b191411632202298910453100089adac1135b30223c9d0447918088c57c1118950220dd70441b74087806c10f005021b0cf04361880861db410c37d021822b043042c085519410aa2e02126510424c98083decc107bd5020deb1041bba80832ce410659a0209e570413ca0081c5ec1038b8020445d0408888080de6c101ba4020172b0402e3807fa93c0ff52201fbd3103f7a3807e409c0fc81101f8de103f1a3807d91740fb22c01f373903e6e4807c28a40f851201ef35503de5f407b7a6c0f6f4b01eb37b03d66d807a20b40f441601e848003cbbae07977080f2e0581e5bb203c64ea078c9c80f028481e04f403bb17a07762b00ededc81dbcee03b5bb6076b7500ec19981d832603ab1a207563380e974181d2e6e03a374e0746dc00e81e781d03c4039b19a07362e00e577f81caeee03907960720ed00e41c781c8318038b5b60716b580e18ca81c318a0380f560701e800df5a281beb10037bb3e06f76580dda1181bb408037172606e2d700db12c81b6258036b92606d71c80d9c3881b3864036210e06c41e80d73d581ae7a00358b3e06b15180d5e5e81abcb00352aa206a54580d363a81a6c4c03486760690ce00d188e81a30cc034343206868580cf8fa819f1f403395360672a380cd0aa819a14e033428206681e00cbd098197a12032a6320654c500c96068192c08032288e06450500c82178190424031b86206370700c5aed818b5da0311d2e06239580c425a818848a030d0e2061a1800c206981840ce030333a06066200bff54817fe4402fe58e05fcb080be5d8817cb9a02f4c0e05e97e80bbfce8177f9802eecaa05dd7480bac6b81758b602e64aa05cc9300b860b8170c1202dd6be05bab380b73f8816e7d402dc6c005b0a0c0b61400169d4502d3a84059e2440b3c3801663ab02cc6b00594ab40b294e0162e8702c5ce405828ec0b04eb015e50702bca080577d140aef52015c1d502b839005671ac0ace3301577b102aef4005566640aacad01552f902aa5e8054bda40a97af0150b2702a16480539fd40a73fa014db35029b50c053111c0a6218014a0d9029415c051f14c0a3e220145975028b2dc05157a40a2ab601435990286b1c0504cd40a0996013efad027df3004f7b3409ef07013cc5d02798a004ea57c09d4af013874f0270e9804d91d409b2390135fc7026bf1404d0bc409a17401321cf026439004bfd04097f9f012e4fd025c87004b7784096eec012ba41025747804a60a4094c0c01277b1024ef28049bb5c093769012545f024a8b4048cb9c091971012122b0242448047f04408fddf011f263023e494047454408e8a5011b16b02362c804644dc08c88a0118cf70231898045c1f408b8360114f710229ed8044c05408980001117d30222bf40443ad4088756010ef3d021de6c04340ec086818010b07302160d8042968c0852a201091290212230041c75c0838e60105229020a448040cbdc08197901030a90205f440404ce408099a00ff31901fe5f403f506c07ea0900fc47b01f88b003ed46c07da8400f961101f2c0403de10c07bc1e00f5b3901eb64003d6a8407ad4f00f424001e79b203cf288078f6280f1eae01e00a603c014007789e80ef0f601dc19a03b832807620680ec3f401d4cee03a99380743eb80e87d601d0a4a03a12100734d880e69a801c994e039328807179280e2f1a01c360a0386bd007095880e12ac01beb96037d72006ec6780dd8ce01b78b6036f12806de1e80dbaf801b3eb60367d5806c18680d830601acdb60359b5006abce80d578601a945203528500697a680d2f3601a26d60344d80067bb180cf750019e442033c708066d9b80cdb240197f1a032fe100651f680ca3e0019233a03244080644c780c898a018dc52031b8a006298d80c530a0186f3a030de600616e380c2d240183ade030759806019580c0312017d1a602fa2d805e98380bd2180179bd602f37a805d9ce80bb39a01734ce02e697005c02480b803a016e99a02dd27805b34180b666a01695b602d2b580598cb80b317a016337602c6288058bf080b17dc015fe7202bfcb005726980ae4c801598ba02b31600561b680ac2ec01567b202acf60054d2b80a9a54015028602a050005390680a7118014d14e029a29005282d80a505a0147086028e098050ff480a1fde014382e0286af00503c080a0776013deca027bd8004eb9d809d7300138d5e02719b804df70809bece0134d620269a9004c7528098e9e012ed86025daa804b9338097214012bef60257d3004a4398094872012627e024c4b0049278809249801234ba02469680481a68090344011da42023b458046b77808d6bc011ad4e0235a00046008808c00c011548a022a9000449e880893b801111fa0221d08043eaa8087d40010cdda0219ba004284f808509801074fa020e998041cb58083930010499e02092f804075a8080eac00ff31a01fe60003f4e2807e93000fc95201f927803e7c9807cf8200f74de01ee97803d322807a5ee00f49e201e937803d090007905500f208001df05c03be0200767bf00ecf2001d794c03af0600752c300ea54c01cfa8c039f4e0072afd00e55f401c6bc4038cdd007172f00e2e3001c093c038127006ee4b00ddc8c01b69f4036d36006d34f00da5ec01b172c0362df006b2c700d658801a7d64034f9f006933100d258c01a34dc034699006793700cf26801999cc03333300653d700ca7ac0193aa40326cd00640e700c81c0018b8b40317130061a5100c348c0183a3c03072c006079700c0f18017d90402fb1a005e3e100bc79c0174f5c02e989005d1c100ba37c016fdec02dfb8005ae1100b5c000166b2c02cd57005965100b2ba0016276402c4e5005779900aef28015985402b3080055b5300ab5e8015538402aa6e00543d100a8778014cc5402997a00521e100a437c014740c028e3f00510b500a2150014006c028005004effb009dfe0013a23c02742a004dfa7009bf400134074026809004bfef0097f8c012c0d40257a6004af090095e0c0127f84024fe700490130092014011fe94023fcd0047903008f1d8011bd9c0237b20045f95008bf240113f9c0227ef0044261008838c01102f402205700431a50086340010882c0210fd00413db00827a401040540207d500405130080a1c00fd7e401faee003e6e1007cdbc00f7d7401eef8003d843007b08400f27d401e4f6003bbdf00777a800ec68c01d89f003ae1f0075c3400e80cc01d0140039199007233000e0be401c17600380d7007015800dd77c01baed0036829006d03800d6afc01ad5b003554f006aa2c00d36b401a6d10033ffb0067fec00ccaac01995100326050064bc000c95bc01924800318f700631d800c2ffc0185fd002ff57005fe9c00beff4017da5002f26d005e48c00b97a40172ed002d989005b30c00b4cf4016962002cd9b0059b2400b047c01608c002b5c10056b6c00aa7ac0154ce002a99b005533000a784c014f05002924f005249800a195c014329002853d00509b8009eb0c013d5f0026f33004de440098ee40131d90026063004bfd8009605c012c060024d7b0049aec0090b9c0121710023a8300473e0008e0ac011c110022ccf0045994008897c01112b00217bb0042f700085c4c010b370020dbf0041b780080d740101ac001f907003f204007df2400fb56001ef0d003de00007945c00f28b001db21003b640007582c00ead0001d1cb003a38c00720f400e41c001be870037cf8006d80400daf1001b4fd00369f0006ae2c00d5c1001a231003445c006649c00cc8d00196970032c700063f0400c7dd00187570030e94005f96c00bf2c0017b39002f620005d60400baba0016d29002da5000593ec00b27b0016087002c0b8005739400ae6c001548b002a8e000530e400a61700146e90028d440050f5c00a1e60013c250027844004d20c009a410012d2d00259f0004b37c00966d00125150024a14004759c008eb300116770022cc0004501c0089ef0010f1b0021e340041eac0083d300100a30020130003f6dc007eab000f94f001f284003ca4c007941000eb85001d704003a0dc00740d000e4e9001c9a800379f4006f3c000d867001b0ac00350140069f6000d1ff001a3c80032e7c0065cd000c5750018ae000300dc005ffa000bf930017f1c002e6b4005cd4000b3c5001674c002b964005727000add50015ba40029f240053e0000a2af001455400274b4004e940009cd7001393c0025fac004bed000928300124fc00236140046bd0008c8900117b400220dc0044110008351001069c001fae4003f570007e2b000fc0c001e7fc003cfc000756b000eac0001c21c00383d0006ee9000dd28001b17c00362e00067df000cf9c0018dfc0031bf000611b000c19c0017ccc002f940005b25000b6400015d1c002b9200054fd000a9c00014e540029c80004faf0009f54001305400260800049e500092c800120c400240f00044d7000899400105dc0020b60003f7d0007e1c000f824001f030003b0300075fc000e014001bfc000358d0006afc000d324001a5e00031d50006390000bc9c0017890002e970005d0c000b10400161d000298700053080009b54001366000260b0004b7c00091fc00123f000222500044440007f9c000ff10001f7b0003e980007664000ecb0001b5900036ac000656c000ca900018d900031a40005dec000bbc00015910002b200004f0c0009de000139d00026a0000487c00090f000107900020e80003d9c0007a40000eed0001db8000361c0006c30000c1100018180002d740005a90000abd000156c00026240004c3000086900010c0000208400040800007610000eb0000195400032a00005a70000b3400016540002ca00004b100009540000fd40001f9000039700006dc0000cf400019e00002a1000052c000088c00010f00001fe000034a000069000009c8000138000022a00003c800007280000e4000013a0000260000036800006500000c4000015000001d8000036000003e000007400000c0000012000001600000200000028000004000000600000080000008000000 >>> (27*i)) % 134217728)
  let c := (fun i : ℕ => (0xaf83515f068ebbfb957749eaee91f5ca5dab94b8d71573adbb795b76eeb55ea5691bead23735914eab2297d64204abf00157dfd6aebc255ac04ab57fb55b596ab01655602baa27ad544f16a817754c9baa99367526426a3e45547c87a8628950c47ea1753d3e630a7cc5b4f11569cded539bd3a6b2bb4d3f1a9a7dfd30550a60a9f4bbb8295df152bbd5a5095549c5fa938b0d225e0a44b974869268eeab51dd3ba35ffb464a828c94ad14a58a2947745167687fae50ff59a1b65f42ddc285bb4d0706ba0da7541b496811f25023d9a00bf33f72027ee3bcf9aba9f27d53e4f9e7a6084f4c039e61933c0b1278160cec6459d73b93ae746738604e70b19cb70138a5d2714accdf0789bc2093783de6cc6c4d98c79b0b1f3546f26a8c7cd1afc9a144534282e660af4cc15399603f31e95263d27cc454698634130c6665f6624becbf97b4cf2e97ea5d2efcb6f7396c00d2d7fe658cb74b19499609f12b487256904ca9a33951cf12a39ce524374a485d945d63280b6250169c9c40d937bd526f7964bbcb49777d92b0d124c8f24991bc8eda691d79123aed6452dd48a5b5910537217d1242fa0c81b169035ff205ae63eb2d47d62f8f56971e44aa3c865c74e1a8e9c0b1cff1a384c74709718da9391b0f92361ecc67f1c8cfe0b19a4b231ddd463bb38bfb6117dd822fbadc5b36e8b66c7164ae22b8844570df8a586914b0ce293a5c4e83489d05312ef5e251df44a3b588c2751184d62282f441ed0883d970f952e1ee0a43dc118735250e6a3e1bcac4359e286b3bf0c5c2a18b80c30d4085a9350b5256150b9c2926a8524d3093d1212799c23636841a1d08341e0e59f41cb0f83943b06253a0c49ec15eb9828d81051afe082064103fb81e533030bf20616bc086328101e102038e01fd7403fa98034f6fffdf1fffbbbfc0307f8026feb8f5fbf9e3f7f337e854efcfda9f9faabefdd87dfb8efb58c1f5ddd3ebba77cf82cf9efa5f35073e3c4a7c788ef7f749efea93dfd457b7a24f6f41dec8eebd7fbe7aff72f50321ea062bd25ae7a0400f407bde602f3cc05b797290f20611e40bebc4c97788220f10425e017f3c02f977c052ef1529de29fbb86b6770d5eedccedda4d73b499576145cec2875d837a3acc007597eaea68a9d471d3a8e3974a0ece941c5d17113a13aa74274ee75b79ceb69b9c17e733268e664c5cacd63959ab72a904e474a1c8e91b8e79a71c048e3806dc528138a4fd70f5dee19f01c33d6b82b7c7056d6e03801bf86437f0c76f6800decf95bd0b33775ce6eeb9adcec89b9d8eb734fd6e0270dc04d5b63d336c6426d8c7ada28a1b4512b65a836c9d8cd93ae5b09b936136f6bdaaed75d51aeba4b59a4e6b349ad60229aafc5355f856a45dcd48b95a899034e69469cd16d2a879a550cb4a5e068e23cd1c445a1c85b437b8686f66cff6c19fed7b3cb836789b0cf134d9c56b338ad166bb86cd4ce19a996b31662662cbacbc16996e8732dd076546a8ca8d1d9415d326b3264d65ac8c26191846b2151863f008c7e0058df7731bee9634ee2c61a118c33cb14e44629c6ec4e96d88ac631158b61bbb4c3775d86653b0a81e615032c1bf61837e0b05f04607124c0e205800d230019d5fe24ebf22417e437af92185f242abe0dcd7ad9d2f5b375e46e8bc8d5d78a97aeed0e5dda1abadb5975b69aea7565cff1cb9fe357242e2e48515c7260b84681708c8adda525bb482b72cb96d2a32da53d5adee4b5bd4d6ae5f2d38e65a71c6b40c016817facee135999ccb3335d64b5b2c969558ffe4b18519630a1ac2bee5857bab047415fb482bf68b577f44aefe6d5d1ddab8b1a57161ead56615aacaab354d564488ac88a55771c2aee27558cf8aaef7955decaa8730550e5ea960355296c2a52c3543f68a87ea54f5a329eb2b53d26ea6db494db5aa98194530326a5e7414a7b0294f53523898a471254855aa8e9cc51d366a2d75145ae7a89c08510690a20d1d4288c285103505a4aa07de940fb5a7eb984fd7229ef7dd3dcb527b9694f0d309e1a353aaa22755214e9e909c907139209a6f2c04de5769b7e9135fd826bfa54d1be89a37a533867265d324cba5a98b27131640a601844bf4e897e9352e4ef25c9c94b30c09661652c920a5680c4ad01694df8129beea522764a0c3c94184d26b0024d5e54965da92941125280a4750048e9f69115d9222b6a442d24829f490539d1f30123e60147a59e8ed6b11dad1a38564470a9e8d89d91aaad23554d464b208c95fd17b4c22f69745e55c8b191116321a298904530fe8a09dd135b5226b6544793888f22d10966220dd6441b728780690f004a1b0ce4361868689990c11521821542a8c885516d0990f212650424c9683dec907bd4a0cb3841966683075d04f2b209e4f40e2f481c5bd028b8a0445c408886805ca900b8d9fea4e3fd4867f868cfde981fbd1b3f204c7e4084fb8909f645c3ec8ae7cdce0f9b919f0a283e14467c00ccf6f4d1ede953d66f47acdacf479e9e882c3d1056797758f2ee09e32743c64e27878dcf02841e04f33bb1787762aced6ed1dadd33b5a02760cc8ec1929d58d03ab19a74f12ce97411d2e6d3a079c740f0ce6c661cd8b739959672bbf8e57769c83ca390766716b68e2d6a9c594338632870c624e03d51c079f37cebe6f7678deeca9bb42237680e6e2e48dc5ad9b75fc36c4b06d895cd9c381b386336210c6c41e4d823a9ae7aa35cf3e6af2f0d5e579a9550352a2a6a49d8d363a1a6c4b348674690cdcd10261a1a1834342a67c7d0cf8f999ca9a33951a66b9e4cd0aa19a14d32f42465e844ca98c19531332785e64b030c960399042e3208466370c0c6e0d98c9cf316bb462d764c474b188e5530d0e061a17cc2b949840d230819a606670c0cc397f2c62fe5825f939cbe5d817cb992f4c0c5e97e4bbfce177f972ee4725d6358bac5a9732542e64965c3058b860896ff322dcfe05b9f4cb614116c27f2d3a885a7504b46319678902cf0de594ab0b294d962e862c5ce2586474b051d1609d52bca0c57940cae0ea15c1c72b4b205671a8ace329577b02aef3e554be0aa9799532cd2a5ed054bd74a8593150b2329cfe8539fcca622314c42f297e1e528360a5056947c5228f8865165d0a2cb6944b17286b3050d634a099a14132b27df584fbe5c9eb8993cc5c27989e4ea5789d4ae93874e270e964d91d09b23893634f2685e04d0b9c990e71321c725fe804bfcf49778092dde025bbae4ae90095d1d92982825302e49eaa893bd812779324a8bc495164919731232e124245448488c902f311f26223e4924745408e8a491b16a2362c646461c8c89b11911322e0f845c1ac8a7b8114f6b22602844bffc88e36910eb4221d5643bcf08779a90d03a21a05e42c1c88583590a6f221225042445c838eb1071cb20a45041488c8197b1032f120629c404ce0809998ff3181fe5f23f50687ea088fbbda1f6a343ed41c7cb080f96011ef0843de0ec7ad500f5a9d1e8b3c3cf36079e508f1ec41e3d5a3c0148780278ee0cc1dc1923b3f40762060ec3f31d4cec3a9934743eb0e87d51cd36039a69c72cd38e4ca61c994238bc907178c8e12b01c255637d7286fae38de2fd1bb19c3763346de2d0dbc491b3eb4367d546c1860d83051ad830359b686b3698d4a281a942634bd306979a8d136a1a26be33dd8867ba78cf56419b66c336c8c65fc60cbf831947d8328f7c644c70c898918fc1e31b8a0637138c531a18a61230de7061bcb8c1d6e183aca301970601950c031117d1a42fa2d45e6f50bcde91767382ece645cd330b9a5b171c502e01205c01c8b668216ccd22d2b685a56a8b31961662f22c5f8058bed8b15f515fe702bfcac572690ae4c71598b82b315c559ec0ab3d7153a722a695854d298a814215027e29a298534518a505a14a0b228e10851c128a2403143fd0287f74503c00a077513dec827bd7c4eb9d09d72f137dc026fb344d57509a6b0134d46263a904c74e8976c212ed52257de84afa58948721290e224c5e44989f09312b1234b8246964481a609034311da4023b45446b5308d67f11802023002c45b7788aa4411547e224f40449db887d5410fa7e219bb04337388509e10a12e20f20441d3e083a6510499c2092f44075a080eab0ff3181fe5fc3f25407e49d0f9f241f3e043e0b287ba6e0f74ba1e93c03d26e8790540f207e1df0583be018767be0ecf1e1d4b083a9528745e80e7d441cfa6c3957e072af90e2e5c1c5c5c3812707024d0ddc941bb91436d3e06da6b0d92aa1b1728362de86b2c60d65861a7d6034f9e868d360d1a6219e4d833c998666720cccca194f58329ea864cb10c81cc19037c31716062e250c34a018691430732060e640c12f21825e4303cb06078b0c09201812402ffd485ffa90bf58817eb102fb2005f6330bebc217d7842f88005f1000bd84217b0842f3a205e7440bc7c0178f342f13485e2690bbb201776402ec5c85d8b90ba7c8174f902e8e005d1bd0b9f00173c442e78885ca400b94801715c42e2b885c0a40b814816fde82dfb785bbd90b77b216dc402db8805b2490b649216b8402d6ff85ad840b5b0816a3042d46085a4000b4800167d042cfa0859aca0b355a166a102cd420595c90b2b921644402c888058c590b18b21627602c4e48587a40b0f48160bc42c178857e400afc8015e6442bcc88577980aef2615d3902ba720570390ae07215ae402b5c80566e90acdd21598502b3078562440ac4881576842aed08559000ab2001553802aa6d8554610aa8c21545842a7e2054fc40a9652152ca42a3480546900a87a0150eec2a0fc8541f90a7ac814f59029c688538d10a688014d1002998a0532f30a5f6214bec429592052b240a4d32149a64291080522100a43c01486f428ec4851d890a320814641028a408514810a216814429c288000510000a1702142e04283820507040a0512140a242800d05000909fc2013f84027ccc84f99909ea4813d4902785884f0b109dff413bfbc2762004ec4009cfa2139f44271b204e36409bf4c137e7c26f7c84def909b520136a4026b1484d62909a458134710268e204d01c09a022133584266b084c9000992001312842625084c04409808812ffb825fe284bbe90977d212de4025bc804b33909667212bc202578284aee4095dc812aa442554884a640094c801287c4250f8849fe0093f9a12769024ed20499590932b212544024a880490c909219212404824804848c840919081221042442084840009080011ff0423fe0847fa408ff3211ee1023dc204774908ee9211cc4023988046f6608dec611bb642376c846aa408d5481199c42333884624008c480117e5022fc8845e1108bc2211679022cf20455b908ab72114828228c8045190089fcc113f74226b4844d69089288112510222908445210882001104002205e0440ad0879c210f38421c620438c408695210d2a4218d204319f08612010c2402163c842c790850c810a190212288424510844141087e4210200420400838621070c420c12041824082832105064209ed0413d108202010404020604840c090810081020102028904050d0808021010042000004000007f8020ff0041fc0203f80407ebf00fd76c1fa0483f40907e0200fc0401f60c83ec1907d0480fa0901f37003e6dd07c8620f90c41f02003e04007b8a20f71441ec3203d86407b0840f61041ea3c83d47907a24c0f42401e84803cca90799520f27d01e4f583c8c40791880f13841e27083c1000782000ef4841de9083bbde0777a60ee5101dca203b569076ad20ec6401d8c803ae1e075c320eb6e41d6dc83a9e40753c80e98441d30883a2400744800e80c81d013839e71073ce20e6a901cd520396d9072db20e4c401c98803919807232e0e3d241c7a4838b840717080e1f041c3e08384000708000e0be01c1758380410700820df2101be420378c906f1920dd7781baec83751006ea200dc5641b8ac836da406db480da7c41b4f883682806d0360d99001b32003629106c5220d7b901af72035b3906b6720d6af81ad5a83579006af200d4fa41a9f483504406a0880d3bc01a6d6034da10699420d32841a480034900068ac20d15841a0e20341c4067ff40cffd419f14833e290675200cea4019b7c8336f90666c80ccd90199550332a1065fa20cbf4419620032c400651620ca2c4193020325df064a480c9490190cc832199063c200c784018d44831a890631ec0c63ac18b820317040627020c4e04188000310000619020c3204185ff030bf90612080c2410182c48305890604200c084017fab02ff4d05fd320bfa6417d9202fb2405ef620bdec417a2002f44005e4d80bc9141786882f0d105dac80bb590174fc82e9f905cd200b9a40172f402e5d905c6520b8ca416fe202dfc405b8c20b718416cc402d98505b2000b640016ad082d5a105a4880b49101677482cee9059b340b3644165c802cb900596400b20e41641c82c4e40589c80b0644160c882c11e05822e0af90015f2002baf10575e20ade9015bd202b5c0056b6a0ad16415a2c82b1100562200ab724156e482aa840555080aa668154cb82a741054e820a90001520002a0c10541820a784814f04829d84053b080a692414d24829710052e200a4f64149ec82924e0524960a429014852028d71051ae20a290014520028711050e220a1958143288283e40507c80a02e41405c827d9004fb2009eb0813d5e827a6904f4d209dd1013ba202742104e84209c40013880026f3204de4209b784136f0826ac404d588099ea4133d482649004c920098ee0131d882617904c2f209799012f32025b5104b6a209610012c2002581604b0160954c412a9882522404a448093c641278c824d7a049aea09304012608024909049212091810123020245c5048602090c04121730242e104800009000011e80823d0104740808e81011c15023821046e1208dc2411a0802341004623208c46411712022e2404599c08b32411598822b3104508008a100112a88225510444c80889901112f022255043ef2087de410e48021c900433520866a410bdd0217b7042d88085b10109f08213e104220008440010710820e21041b7c0836ec105a2020b440410d20821a4102c80205900406b8080d5c1015c8202b903ffc807ff900fe8881fd1103f48007e9000fc8301f90103eee207ddc40fa5201f4a403e3b207c7640f78801ef1003de1807bbfc0f62481ec4903d30807a6100f36081e6c103ca2c0794540f20001e40003c2820785040ef4201de8403b792076f240ed9001db1f03b2200764400eb2c81d65903a748074e900e8e501d1c503a1e20743c40e72001ce40039722072e440e47201c8e40390780720dc0e31c81c639038720070e400e07481c0e9037d0c06f9ec0df2201be44037bd606ee840ddd081b90003720006d9840db3081b4fc0369ee06cf100d9e201b12903625206ba400d74801abf90357f206ae280d5c081a9640352c8069b440d36881a4400348800688c00d11681a1b1034362067c900cf92019c990339320668400cd08019926033232065e240cbc4819504032a08064a040c940819000032000063f000c7dc818d81031b02062c100c582018889031112061d580c3a4818610030c20060e640c1cc81812403024805fac40bf58817e5a02fcae05f1000be200179d102f3a205dd900bbb201758002eae605d3e40ba7c81729002e52005c0a40b814816dc402db8805b4a00b693816b6102d6c205a4000b4800166a102cd420593e80b27a81644402c8880587a40b0f4815f9002bf200574e40ae9c815ce402b9ae056b900ad7201589102b1220559000ab2001548a02a8de054fc40a9f88151a402a348053d640a7ac814d10029a200530e00a616814ac90295920522100a442014641028c820510000a2000143d60287960507040a0e0813f84027f0804f52409ea4813c2402784204ec4009d880138d90271b204da9009b5201348202690204d1c409a388132a202648004c90009808813011025bc804b7900966f012cd902577204aee4094c8012990024ed2049da4092a2012544024a280494240919081232102420004840008f70811ee1023acc04759408e62011cc4023552046aa408c48011890022cf20459e408b3b01165f0228c8045190089288112510220800441000878d010f19021c620438c408612010c2402143204286408408010810020f54041e94083048106090208080410100810081020102014404025c0800001000001fc0203f80407e0200fc0401f41203e82407ca700f94101f02003e04007b0c80f61901e84803d0900794900f28101e46203c8c40782000f04001dca203b9440763200ec6401d70803ae040753c80ea7901d12003a2400735480e6a901c9d003934c0726200e4c401c5c2038b840708000e10001be42037c8406f3e00de7701ba8803751006db480db6901b32003664006c3300d85501af72035ee406af200d5e401a8220350440692000d24001a3fc03478c0683880d071019d48033a900666c80ccd901973c032e640658800cb10019292032524063c200c784018b82031704062ba00c56f0188000310000612080c24101810803021005fc900bf8d017d9202fb2405e8800bd100176b202ed6405cd600b9a701734802e69005bf880b7f1016c8002d90005a4880b49101678802ce940597200b2e401627202c4e4057c800af90015bd202b7a4056ea00add101588802b1100555080aaa101520002a400053e400a7bf014ec2029d84052e200a5c40148520290a40515700a2a9014520028a400512100a0f90141f2027d9004fb2009dd1013ba20274b004e93809c40013880026ac404d58809924013248025fa804bec809799012f3202584004b08009489012912024c10049820092820124fa024604048c0809000012000023a0404740808d84011af202341004682008b89011712022840045080088990111320220d804410808724010e480216c4042d8808440010880020d40041a68082d10105a2020590040b2007ff900fff201fae003f56807e9000fd2001f4a403e94807bc400f78801e98403d308079fe00f3ee01e40003c800077a100ef4201d91003b2200756a00eabe01d3a403a7480739000e72001c8e40391c8070e400e1c801c2180383c806f9100df2201b90003720006cf100d9e201b1780362d806ba400d74801a9640352c80691000d220019f78033e68067c900cf92019a100334200654100ca820190000320000637e00c6fa018b040316080618400c30801812403024805f3200be4e017c4002f88005dd900bbb201729002e52005b7100b6e2016c9002d8f805a4000b48001644402c888057e400afc8015d1802b918056b900ad7201564002ac800546900a8d2014e50029c780534400a6880148840291080510000a200013f84027f0804fae009f52013b1002762004da9009b5201324002648004c1400981e012de4025bc804a640094c8012544024a88048400090800120c00240e804731008e6201189002312004519008a3201135802264804410008820010c24021848042040084080105d8020b580410100820201000002000003f01007e0200f82001f02803e04007c0800f42401e84803c1000782000ec6401d8c803b020075fa00e89001d1200393100726200e10001c20003804006fee00dd4401ba8803664006cc800d5e401abc8034c800697600d24001a480033a900675200cb10019620031e10063c200c750018e380310000620000c08401810802f44005e8800bc9801788802e69005cd200b640016c8002cb900597200b1000161c802be40057c800ac4401588802a4000548000a618014c18029710052e200a290014520027d9004fb2009c40013880026d4004d9600992401324802584004b080093040126080247e0048fa00900001200002341004682008a1001142002224004442008724010e48021100042200081640102c801fe6003fc2007e9000fd2001ef1003de200790000f20001d98003b2a00764400ec8801ce40039c80070e400e1c801b90003720006d6000daa801ae90035d200691000d220019a100334200656800ca880190000320000618400c308017c4002f88005de800bbb801729002e52005a4000b480015f9002bf200564000ac7801564002ac800534400a68801440002880004f08009dd8013b1002762004c90009920012990025320048780090e801210002420004624008c4801104002208004204008408010780020e600400000800000f81001f02003c1000782000eec001db6003a2400744800e10001c20003664006cc800d86001b0a00349000692000cb100196200310000620000c10001816002f44005e8800b640016c8002be40057c800abc00156a002a4000548000a29001452002710004e200098800130a002584004b0800900001200002284004508008680010be002110004220007e9000fd2001e40003c8000760000eae001ce40039c8006e4000dc8001a4400348800654000ca6001900003200005f1000be2001690002d2000594000b26001564002ac800510000a20001324002648004b000095200121000242000441000882001000002000003f40007e2000f04001e0800384000708000d24001a480033c000676000c40001880002d90005b2000a90001520002a000052a0009c4001388002400004800008880010e800211000422000790000f20001b9000372000690000d18001900003200005a4000b48001440002880004e00009b800121000242000400000800000e40001c6000384000708000c40001880002a40005480009c00012e000240000480000790000f2000190000320000610000a2000144000200000400000740000d4000188000310000480000900000e00001900003200005c00008000010000014000024000048000070000080000100000100000200000200000000000000000 >>> (23*i)) % 8388608)
  have start : ∀ i ≤ 0, Nat.count Nat.Prime (p i) = c i := by
    intro i hi
    have e : i = 0 := by omega
    subst i
    unfold p c
    decide +kernel

  have upto537 : ∀ i ≤ 537, Nat.count Nat.Prime (p i) = c i :=
    table_sound (prime_mask (N := 500000) (D := 708) (by decide) (by decide))
      537 start (by unfold p c; decide +kernel)
  have upto736 : ∀ i ≤ 736, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 500000) (S := 500000) (D := 1001) (by decide) (by decide) (by decide) (by decide))
      199 upto537 (by unfold p c; decide +kernel)
  have upto883 : ∀ i ≤ 883, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 1000000) (S := 500000) (D := 1225) (by decide) (by decide) (by decide) (by decide))
      147 upto736 (by unfold p c; decide +kernel)
  have upto1008 : ∀ i ≤ 1008, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 1500000) (S := 500000) (D := 1415) (by decide) (by decide) (by decide) (by decide))
      125 upto883 (by unfold p c; decide +kernel)
  have upto1115 : ∀ i ≤ 1115, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 2000000) (S := 500000) (D := 1582) (by decide) (by decide) (by decide) (by decide))
      107 upto1008 (by unfold p c; decide +kernel)
  have upto1214 : ∀ i ≤ 1214, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 2500000) (S := 500000) (D := 1733) (by decide) (by decide) (by decide) (by decide))
      99 upto1115 (by unfold p c; decide +kernel)
  have upto1303 : ∀ i ≤ 1303, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 3000000) (S := 500000) (D := 1871) (by decide) (by decide) (by decide) (by decide))
      89 upto1214 (by unfold p c; decide +kernel)
  have upto1386 : ∀ i ≤ 1386, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 3500000) (S := 500000) (D := 2001) (by decide) (by decide) (by decide) (by decide))
      83 upto1303 (by unfold p c; decide +kernel)
  have upto1463 : ∀ i ≤ 1463, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 4000000) (S := 500000) (D := 2122) (by decide) (by decide) (by decide) (by decide))
      77 upto1386 (by unfold p c; decide +kernel)
  have upto1534 : ∀ i ≤ 1534, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 4500000) (S := 500000) (D := 2237) (by decide) (by decide) (by decide) (by decide))
      71 upto1463 (by unfold p c; decide +kernel)
  have upto1603 : ∀ i ≤ 1603, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 5000000) (S := 500000) (D := 2346) (by decide) (by decide) (by decide) (by decide))
      69 upto1534 (by unfold p c; decide +kernel)
  have upto1644 : ∀ i ≤ 1644, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 5500000) (S := 500000) (D := 2450) (by decide) (by decide) (by decide) (by decide))
      41 upto1603 (by unfold p c; decide +kernel)
  have upto1659 : ∀ i ≤ 1659, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 6000000) (S := 500000) (D := 2550) (by decide) (by decide) (by decide) (by decide))
      15 upto1644 (by unfold p c; decide +kernel)
  have upto1672 : ∀ i ≤ 1672, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 6500000) (S := 500000) (D := 2646) (by decide) (by decide) (by decide) (by decide))
      13 upto1659 (by unfold p c; decide +kernel)
  have upto1685 : ∀ i ≤ 1685, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 7000000) (S := 500000) (D := 2739) (by decide) (by decide) (by decide) (by decide))
      13 upto1672 (by unfold p c; decide +kernel)
  have upto1698 : ∀ i ≤ 1698, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 7500000) (S := 500000) (D := 2829) (by decide) (by decide) (by decide) (by decide))
      13 upto1685 (by unfold p c; decide +kernel)
  have upto1709 : ∀ i ≤ 1709, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 8000000) (S := 500000) (D := 2916) (by decide) (by decide) (by decide) (by decide))
      11 upto1698 (by unfold p c; decide +kernel)
  have upto1722 : ∀ i ≤ 1722, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 8500000) (S := 500000) (D := 3001) (by decide) (by decide) (by decide) (by decide))
      13 upto1709 (by unfold p c; decide +kernel)
  have upto1733 : ∀ i ≤ 1733, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 9000000) (S := 500000) (D := 3083) (by decide) (by decide) (by decide) (by decide))
      11 upto1722 (by unfold p c; decide +kernel)
  have upto1744 : ∀ i ≤ 1744, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 9500000) (S := 500000) (D := 3163) (by decide) (by decide) (by decide) (by decide))
      11 upto1733 (by unfold p c; decide +kernel)
  have upto1755 : ∀ i ≤ 1755, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 10000000) (S := 500000) (D := 3241) (by decide) (by decide) (by decide) (by decide))
      11 upto1744 (by unfold p c; decide +kernel)
  have upto1764 : ∀ i ≤ 1764, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 10500000) (S := 500000) (D := 3317) (by decide) (by decide) (by decide) (by decide))
      9 upto1755 (by unfold p c; decide +kernel)
  have upto1775 : ∀ i ≤ 1775, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 11000000) (S := 500000) (D := 3392) (by decide) (by decide) (by decide) (by decide))
      11 upto1764 (by unfold p c; decide +kernel)
  have upto1786 : ∀ i ≤ 1786, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 11500000) (S := 500000) (D := 3465) (by decide) (by decide) (by decide) (by decide))
      11 upto1775 (by unfold p c; decide +kernel)
  have upto1795 : ∀ i ≤ 1795, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 12000000) (S := 500000) (D := 3536) (by decide) (by decide) (by decide) (by decide))
      9 upto1786 (by unfold p c; decide +kernel)
  have upto1804 : ∀ i ≤ 1804, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 12500000) (S := 500000) (D := 3606) (by decide) (by decide) (by decide) (by decide))
      9 upto1795 (by unfold p c; decide +kernel)
  have upto1815 : ∀ i ≤ 1815, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 13000000) (S := 500000) (D := 3675) (by decide) (by decide) (by decide) (by decide))
      11 upto1804 (by unfold p c; decide +kernel)
  have upto1824 : ∀ i ≤ 1824, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 13500000) (S := 500000) (D := 3742) (by decide) (by decide) (by decide) (by decide))
      9 upto1815 (by unfold p c; decide +kernel)
  have upto1833 : ∀ i ≤ 1833, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 14000000) (S := 500000) (D := 3808) (by decide) (by decide) (by decide) (by decide))
      9 upto1824 (by unfold p c; decide +kernel)
  have upto1842 : ∀ i ≤ 1842, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 14500000) (S := 500000) (D := 3873) (by decide) (by decide) (by decide) (by decide))
      9 upto1833 (by unfold p c; decide +kernel)
  have upto1851 : ∀ i ≤ 1851, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 15000000) (S := 500000) (D := 3938) (by decide) (by decide) (by decide) (by decide))
      9 upto1842 (by unfold p c; decide +kernel)
  have upto1860 : ∀ i ≤ 1860, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 15500000) (S := 500000) (D := 4001) (by decide) (by decide) (by decide) (by decide))
      9 upto1851 (by unfold p c; decide +kernel)
  have upto1867 : ∀ i ≤ 1867, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 16000000) (S := 500000) (D := 4063) (by decide) (by decide) (by decide) (by decide))
      7 upto1860 (by unfold p c; decide +kernel)
  have upto1876 : ∀ i ≤ 1876, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 16500000) (S := 500000) (D := 4124) (by decide) (by decide) (by decide) (by decide))
      9 upto1867 (by unfold p c; decide +kernel)
  have upto1885 : ∀ i ≤ 1885, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 17000000) (S := 500000) (D := 4184) (by decide) (by decide) (by decide) (by decide))
      9 upto1876 (by unfold p c; decide +kernel)
  have upto1894 : ∀ i ≤ 1894, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 17500000) (S := 500000) (D := 4243) (by decide) (by decide) (by decide) (by decide))
      9 upto1885 (by unfold p c; decide +kernel)
  have upto1901 : ∀ i ≤ 1901, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 18000000) (S := 500000) (D := 4302) (by decide) (by decide) (by decide) (by decide))
      7 upto1894 (by unfold p c; decide +kernel)
  have upto1910 : ∀ i ≤ 1910, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 18500000) (S := 500000) (D := 4359) (by decide) (by decide) (by decide) (by decide))
      9 upto1901 (by unfold p c; decide +kernel)
  have upto1917 : ∀ i ≤ 1917, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 19000000) (S := 500000) (D := 4416) (by decide) (by decide) (by decide) (by decide))
      7 upto1910 (by unfold p c; decide +kernel)
  have upto1924 : ∀ i ≤ 1924, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 19500000) (S := 500000) (D := 4473) (by decide) (by decide) (by decide) (by decide))
      7 upto1917 (by unfold p c; decide +kernel)
  have upto1933 : ∀ i ≤ 1933, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 20000000) (S := 500000) (D := 4528) (by decide) (by decide) (by decide) (by decide))
      9 upto1924 (by unfold p c; decide +kernel)
  have upto1940 : ∀ i ≤ 1940, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 20500000) (S := 500000) (D := 4583) (by decide) (by decide) (by decide) (by decide))
      7 upto1933 (by unfold p c; decide +kernel)
  have upto1947 : ∀ i ≤ 1947, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 21000000) (S := 500000) (D := 4637) (by decide) (by decide) (by decide) (by decide))
      7 upto1940 (by unfold p c; decide +kernel)
  have upto1956 : ∀ i ≤ 1956, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 21500000) (S := 500000) (D := 4691) (by decide) (by decide) (by decide) (by decide))
      9 upto1947 (by unfold p c; decide +kernel)
  have upto1963 : ∀ i ≤ 1963, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 22000000) (S := 500000) (D := 4744) (by decide) (by decide) (by decide) (by decide))
      7 upto1956 (by unfold p c; decide +kernel)
  have upto1970 : ∀ i ≤ 1970, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 22500000) (S := 500000) (D := 4796) (by decide) (by decide) (by decide) (by decide))
      7 upto1963 (by unfold p c; decide +kernel)
  have upto1977 : ∀ i ≤ 1977, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 23000000) (S := 500000) (D := 4848) (by decide) (by decide) (by decide) (by decide))
      7 upto1970 (by unfold p c; decide +kernel)
  have upto1984 : ∀ i ≤ 1984, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 23500000) (S := 500000) (D := 4899) (by decide) (by decide) (by decide) (by decide))
      7 upto1977 (by unfold p c; decide +kernel)
  have upto1991 : ∀ i ≤ 1991, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 24000000) (S := 500000) (D := 4950) (by decide) (by decide) (by decide) (by decide))
      7 upto1984 (by unfold p c; decide +kernel)
  have upto1998 : ∀ i ≤ 1998, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 24500000) (S := 500000) (D := 5001) (by decide) (by decide) (by decide) (by decide))
      7 upto1991 (by unfold p c; decide +kernel)
  have upto2005 : ∀ i ≤ 2005, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 25000000) (S := 500000) (D := 5050) (by decide) (by decide) (by decide) (by decide))
      7 upto1998 (by unfold p c; decide +kernel)
  have upto2012 : ∀ i ≤ 2012, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 25500000) (S := 500000) (D := 5100) (by decide) (by decide) (by decide) (by decide))
      7 upto2005 (by unfold p c; decide +kernel)
  have upto2019 : ∀ i ≤ 2019, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 26000000) (S := 500000) (D := 5148) (by decide) (by decide) (by decide) (by decide))
      7 upto2012 (by unfold p c; decide +kernel)
  have upto2026 : ∀ i ≤ 2026, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 26500000) (S := 500000) (D := 5197) (by decide) (by decide) (by decide) (by decide))
      7 upto2019 (by unfold p c; decide +kernel)
  have upto2033 : ∀ i ≤ 2033, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 27000000) (S := 500000) (D := 5245) (by decide) (by decide) (by decide) (by decide))
      7 upto2026 (by unfold p c; decide +kernel)
  have upto2038 : ∀ i ≤ 2038, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 27500000) (S := 500000) (D := 5292) (by decide) (by decide) (by decide) (by decide))
      5 upto2033 (by unfold p c; decide +kernel)
  have upto2045 : ∀ i ≤ 2045, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 28000000) (S := 500000) (D := 5339) (by decide) (by decide) (by decide) (by decide))
      7 upto2038 (by unfold p c; decide +kernel)
  have upto2052 : ∀ i ≤ 2052, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 28500000) (S := 500000) (D := 5386) (by decide) (by decide) (by decide) (by decide))
      7 upto2045 (by unfold p c; decide +kernel)
  have upto2059 : ∀ i ≤ 2059, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 29000000) (S := 500000) (D := 5432) (by decide) (by decide) (by decide) (by decide))
      7 upto2052 (by unfold p c; decide +kernel)
  have upto2064 : ∀ i ≤ 2064, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 29500000) (S := 500000) (D := 5478) (by decide) (by decide) (by decide) (by decide))
      5 upto2059 (by unfold p c; decide +kernel)
  have upto2071 : ∀ i ≤ 2071, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 30000000) (S := 500000) (D := 5523) (by decide) (by decide) (by decide) (by decide))
      7 upto2064 (by unfold p c; decide +kernel)
  have upto2078 : ∀ i ≤ 2078, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 30500000) (S := 500000) (D := 5568) (by decide) (by decide) (by decide) (by decide))
      7 upto2071 (by unfold p c; decide +kernel)
  have upto2083 : ∀ i ≤ 2083, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 31000000) (S := 500000) (D := 5613) (by decide) (by decide) (by decide) (by decide))
      5 upto2078 (by unfold p c; decide +kernel)
  have upto2090 : ∀ i ≤ 2090, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 31500000) (S := 500000) (D := 5657) (by decide) (by decide) (by decide) (by decide))
      7 upto2083 (by unfold p c; decide +kernel)
  have upto2097 : ∀ i ≤ 2097, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 32000000) (S := 500000) (D := 5701) (by decide) (by decide) (by decide) (by decide))
      7 upto2090 (by unfold p c; decide +kernel)
  have upto2102 : ∀ i ≤ 2102, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 32500000) (S := 500000) (D := 5745) (by decide) (by decide) (by decide) (by decide))
      5 upto2097 (by unfold p c; decide +kernel)
  have upto2109 : ∀ i ≤ 2109, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 33000000) (S := 500000) (D := 5788) (by decide) (by decide) (by decide) (by decide))
      7 upto2102 (by unfold p c; decide +kernel)
  have upto2114 : ∀ i ≤ 2114, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 33500000) (S := 500000) (D := 5831) (by decide) (by decide) (by decide) (by decide))
      5 upto2109 (by unfold p c; decide +kernel)
  have upto2121 : ∀ i ≤ 2121, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 34000000) (S := 500000) (D := 5874) (by decide) (by decide) (by decide) (by decide))
      7 upto2114 (by unfold p c; decide +kernel)
  have upto2126 : ∀ i ≤ 2126, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 34500000) (S := 500000) (D := 5917) (by decide) (by decide) (by decide) (by decide))
      5 upto2121 (by unfold p c; decide +kernel)
  have upto2133 : ∀ i ≤ 2133, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 35000000) (S := 500000) (D := 5959) (by decide) (by decide) (by decide) (by decide))
      7 upto2126 (by unfold p c; decide +kernel)
  have upto2138 : ∀ i ≤ 2138, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 35500000) (S := 500000) (D := 6001) (by decide) (by decide) (by decide) (by decide))
      5 upto2133 (by unfold p c; decide +kernel)
  have upto2145 : ∀ i ≤ 2145, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 36000000) (S := 500000) (D := 6042) (by decide) (by decide) (by decide) (by decide))
      7 upto2138 (by unfold p c; decide +kernel)
  have upto2150 : ∀ i ≤ 2150, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 36500000) (S := 500000) (D := 6083) (by decide) (by decide) (by decide) (by decide))
      5 upto2145 (by unfold p c; decide +kernel)
  have upto2155 : ∀ i ≤ 2155, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 37000000) (S := 500000) (D := 6124) (by decide) (by decide) (by decide) (by decide))
      5 upto2150 (by unfold p c; decide +kernel)
  have upto2162 : ∀ i ≤ 2162, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 37500000) (S := 500000) (D := 6165) (by decide) (by decide) (by decide) (by decide))
      7 upto2155 (by unfold p c; decide +kernel)
  have upto2167 : ∀ i ≤ 2167, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 38000000) (S := 500000) (D := 6205) (by decide) (by decide) (by decide) (by decide))
      5 upto2162 (by unfold p c; decide +kernel)
  have upto2172 : ∀ i ≤ 2172, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 38500000) (S := 500000) (D := 6245) (by decide) (by decide) (by decide) (by decide))
      5 upto2167 (by unfold p c; decide +kernel)
  have upto2179 : ∀ i ≤ 2179, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 39000000) (S := 500000) (D := 6285) (by decide) (by decide) (by decide) (by decide))
      7 upto2172 (by unfold p c; decide +kernel)
  have upto2184 : ∀ i ≤ 2184, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 39500000) (S := 500000) (D := 6325) (by decide) (by decide) (by decide) (by decide))
      5 upto2179 (by unfold p c; decide +kernel)
  have upto2189 : ∀ i ≤ 2189, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 40000000) (S := 500000) (D := 6364) (by decide) (by decide) (by decide) (by decide))
      5 upto2184 (by unfold p c; decide +kernel)
  have upto2196 : ∀ i ≤ 2196, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 40500000) (S := 500000) (D := 6404) (by decide) (by decide) (by decide) (by decide))
      7 upto2189 (by unfold p c; decide +kernel)
  have upto2201 : ∀ i ≤ 2201, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 41000000) (S := 500000) (D := 6443) (by decide) (by decide) (by decide) (by decide))
      5 upto2196 (by unfold p c; decide +kernel)
  have upto2206 : ∀ i ≤ 2206, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 41500000) (S := 500000) (D := 6481) (by decide) (by decide) (by decide) (by decide))
      5 upto2201 (by unfold p c; decide +kernel)
  have upto2211 : ∀ i ≤ 2211, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 42000000) (S := 500000) (D := 6520) (by decide) (by decide) (by decide) (by decide))
      5 upto2206 (by unfold p c; decide +kernel)
  have upto2218 : ∀ i ≤ 2218, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 42500000) (S := 500000) (D := 6558) (by decide) (by decide) (by decide) (by decide))
      7 upto2211 (by unfold p c; decide +kernel)
  have upto2223 : ∀ i ≤ 2223, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 43000000) (S := 500000) (D := 6596) (by decide) (by decide) (by decide) (by decide))
      5 upto2218 (by unfold p c; decide +kernel)
  have upto2228 : ∀ i ≤ 2228, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 43500000) (S := 500000) (D := 6634) (by decide) (by decide) (by decide) (by decide))
      5 upto2223 (by unfold p c; decide +kernel)
  have upto2233 : ∀ i ≤ 2233, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 44000000) (S := 500000) (D := 6671) (by decide) (by decide) (by decide) (by decide))
      5 upto2228 (by unfold p c; decide +kernel)
  have upto2238 : ∀ i ≤ 2238, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 44500000) (S := 500000) (D := 6709) (by decide) (by decide) (by decide) (by decide))
      5 upto2233 (by unfold p c; decide +kernel)
  have upto2243 : ∀ i ≤ 2243, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 45000000) (S := 500000) (D := 6746) (by decide) (by decide) (by decide) (by decide))
      5 upto2238 (by unfold p c; decide +kernel)
  have upto2250 : ∀ i ≤ 2250, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 45500000) (S := 500000) (D := 6783) (by decide) (by decide) (by decide) (by decide))
      7 upto2243 (by unfold p c; decide +kernel)
  have upto2255 : ∀ i ≤ 2255, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 46000000) (S := 500000) (D := 6820) (by decide) (by decide) (by decide) (by decide))
      5 upto2250 (by unfold p c; decide +kernel)
  have upto2260 : ∀ i ≤ 2260, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 46500000) (S := 500000) (D := 6856) (by decide) (by decide) (by decide) (by decide))
      5 upto2255 (by unfold p c; decide +kernel)
  have upto2265 : ∀ i ≤ 2265, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 47000000) (S := 500000) (D := 6893) (by decide) (by decide) (by decide) (by decide))
      5 upto2260 (by unfold p c; decide +kernel)
  have upto2270 : ∀ i ≤ 2270, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 47500000) (S := 500000) (D := 6929) (by decide) (by decide) (by decide) (by decide))
      5 upto2265 (by unfold p c; decide +kernel)
  have upto2275 : ∀ i ≤ 2275, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 48000000) (S := 500000) (D := 6965) (by decide) (by decide) (by decide) (by decide))
      5 upto2270 (by unfold p c; decide +kernel)
  have upto2280 : ∀ i ≤ 2280, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 48500000) (S := 500000) (D := 7001) (by decide) (by decide) (by decide) (by decide))
      5 upto2275 (by unfold p c; decide +kernel)
  have upto2285 : ∀ i ≤ 2285, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 49000000) (S := 500000) (D := 7036) (by decide) (by decide) (by decide) (by decide))
      5 upto2280 (by unfold p c; decide +kernel)
  have upto2290 : ∀ i ≤ 2290, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 49500000) (S := 500000) (D := 7072) (by decide) (by decide) (by decide) (by decide))
      5 upto2285 (by unfold p c; decide +kernel)
  have upto2295 : ∀ i ≤ 2295, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 50000000) (S := 500000) (D := 7107) (by decide) (by decide) (by decide) (by decide))
      5 upto2290 (by unfold p c; decide +kernel)
  have upto2300 : ∀ i ≤ 2300, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 50500000) (S := 500000) (D := 7142) (by decide) (by decide) (by decide) (by decide))
      5 upto2295 (by unfold p c; decide +kernel)
  have upto2305 : ∀ i ≤ 2305, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 51000000) (S := 500000) (D := 7177) (by decide) (by decide) (by decide) (by decide))
      5 upto2300 (by unfold p c; decide +kernel)
  have upto2310 : ∀ i ≤ 2310, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 51500000) (S := 500000) (D := 7212) (by decide) (by decide) (by decide) (by decide))
      5 upto2305 (by unfold p c; decide +kernel)
  have upto2315 : ∀ i ≤ 2315, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 52000000) (S := 500000) (D := 7246) (by decide) (by decide) (by decide) (by decide))
      5 upto2310 (by unfold p c; decide +kernel)
  have upto2320 : ∀ i ≤ 2320, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 52500000) (S := 500000) (D := 7281) (by decide) (by decide) (by decide) (by decide))
      5 upto2315 (by unfold p c; decide +kernel)
  have upto2325 : ∀ i ≤ 2325, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 53000000) (S := 500000) (D := 7315) (by decide) (by decide) (by decide) (by decide))
      5 upto2320 (by unfold p c; decide +kernel)
  have upto2330 : ∀ i ≤ 2330, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 53500000) (S := 500000) (D := 7349) (by decide) (by decide) (by decide) (by decide))
      5 upto2325 (by unfold p c; decide +kernel)
  have upto2335 : ∀ i ≤ 2335, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 54000000) (S := 500000) (D := 7383) (by decide) (by decide) (by decide) (by decide))
      5 upto2330 (by unfold p c; decide +kernel)
  have upto2340 : ∀ i ≤ 2340, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 54500000) (S := 500000) (D := 7417) (by decide) (by decide) (by decide) (by decide))
      5 upto2335 (by unfold p c; decide +kernel)
  have upto2345 : ∀ i ≤ 2345, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 55000000) (S := 500000) (D := 7450) (by decide) (by decide) (by decide) (by decide))
      5 upto2340 (by unfold p c; decide +kernel)
  have upto2350 : ∀ i ≤ 2350, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 55500000) (S := 500000) (D := 7484) (by decide) (by decide) (by decide) (by decide))
      5 upto2345 (by unfold p c; decide +kernel)
  have upto2355 : ∀ i ≤ 2355, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 56000000) (S := 500000) (D := 7517) (by decide) (by decide) (by decide) (by decide))
      5 upto2350 (by unfold p c; decide +kernel)
  have upto2360 : ∀ i ≤ 2360, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 56500000) (S := 500000) (D := 7550) (by decide) (by decide) (by decide) (by decide))
      5 upto2355 (by unfold p c; decide +kernel)
  have upto2365 : ∀ i ≤ 2365, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 57000000) (S := 500000) (D := 7583) (by decide) (by decide) (by decide) (by decide))
      5 upto2360 (by unfold p c; decide +kernel)
  have upto2368 : ∀ i ≤ 2368, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 57500000) (S := 500000) (D := 7616) (by decide) (by decide) (by decide) (by decide))
      3 upto2365 (by unfold p c; decide +kernel)
  have upto2373 : ∀ i ≤ 2373, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 58000000) (S := 500000) (D := 7649) (by decide) (by decide) (by decide) (by decide))
      5 upto2368 (by unfold p c; decide +kernel)
  have upto2378 : ∀ i ≤ 2378, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 58500000) (S := 500000) (D := 7682) (by decide) (by decide) (by decide) (by decide))
      5 upto2373 (by unfold p c; decide +kernel)
  have upto2383 : ∀ i ≤ 2383, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 59000000) (S := 500000) (D := 7714) (by decide) (by decide) (by decide) (by decide))
      5 upto2378 (by unfold p c; decide +kernel)
  have upto2388 : ∀ i ≤ 2388, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 59500000) (S := 500000) (D := 7746) (by decide) (by decide) (by decide) (by decide))
      5 upto2383 (by unfold p c; decide +kernel)
  have upto2393 : ∀ i ≤ 2393, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 60000000) (S := 500000) (D := 7779) (by decide) (by decide) (by decide) (by decide))
      5 upto2388 (by unfold p c; decide +kernel)
  have upto2396 : ∀ i ≤ 2396, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 60500000) (S := 500000) (D := 7811) (by decide) (by decide) (by decide) (by decide))
      3 upto2393 (by unfold p c; decide +kernel)
  have upto2401 : ∀ i ≤ 2401, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 61000000) (S := 500000) (D := 7843) (by decide) (by decide) (by decide) (by decide))
      5 upto2396 (by unfold p c; decide +kernel)
  have upto2406 : ∀ i ≤ 2406, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 61500000) (S := 500000) (D := 7875) (by decide) (by decide) (by decide) (by decide))
      5 upto2401 (by unfold p c; decide +kernel)
  have upto2411 : ∀ i ≤ 2411, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 62000000) (S := 500000) (D := 7906) (by decide) (by decide) (by decide) (by decide))
      5 upto2406 (by unfold p c; decide +kernel)
  have upto2416 : ∀ i ≤ 2416, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 62500000) (S := 500000) (D := 7938) (by decide) (by decide) (by decide) (by decide))
      5 upto2411 (by unfold p c; decide +kernel)
  have upto2419 : ∀ i ≤ 2419, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 63000000) (S := 500000) (D := 7969) (by decide) (by decide) (by decide) (by decide))
      3 upto2416 (by unfold p c; decide +kernel)
  have upto2424 : ∀ i ≤ 2424, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 63500000) (S := 500000) (D := 8001) (by decide) (by decide) (by decide) (by decide))
      5 upto2419 (by unfold p c; decide +kernel)
  have upto2429 : ∀ i ≤ 2429, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 64000000) (S := 500000) (D := 8032) (by decide) (by decide) (by decide) (by decide))
      5 upto2424 (by unfold p c; decide +kernel)
  have upto2434 : ∀ i ≤ 2434, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 64500000) (S := 500000) (D := 8063) (by decide) (by decide) (by decide) (by decide))
      5 upto2429 (by unfold p c; decide +kernel)
  have upto2437 : ∀ i ≤ 2437, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 65000000) (S := 500000) (D := 8094) (by decide) (by decide) (by decide) (by decide))
      3 upto2434 (by unfold p c; decide +kernel)
  have upto2442 : ∀ i ≤ 2442, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 65500000) (S := 500000) (D := 8125) (by decide) (by decide) (by decide) (by decide))
      5 upto2437 (by unfold p c; decide +kernel)
  have upto2447 : ∀ i ≤ 2447, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 66000000) (S := 500000) (D := 8155) (by decide) (by decide) (by decide) (by decide))
      5 upto2442 (by unfold p c; decide +kernel)
  have upto2452 : ∀ i ≤ 2452, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 66500000) (S := 500000) (D := 8186) (by decide) (by decide) (by decide) (by decide))
      5 upto2447 (by unfold p c; decide +kernel)
  have upto2455 : ∀ i ≤ 2455, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 67000000) (S := 500000) (D := 8216) (by decide) (by decide) (by decide) (by decide))
      3 upto2452 (by unfold p c; decide +kernel)
  have upto2460 : ∀ i ≤ 2460, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 67500000) (S := 500000) (D := 8247) (by decide) (by decide) (by decide) (by decide))
      5 upto2455 (by unfold p c; decide +kernel)
  have upto2465 : ∀ i ≤ 2465, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 68000000) (S := 500000) (D := 8277) (by decide) (by decide) (by decide) (by decide))
      5 upto2460 (by unfold p c; decide +kernel)
  have upto2470 : ∀ i ≤ 2470, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 68500000) (S := 500000) (D := 8307) (by decide) (by decide) (by decide) (by decide))
      5 upto2465 (by unfold p c; decide +kernel)
  have upto2473 : ∀ i ≤ 2473, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 69000000) (S := 500000) (D := 8337) (by decide) (by decide) (by decide) (by decide))
      3 upto2470 (by unfold p c; decide +kernel)
  have upto2478 : ∀ i ≤ 2478, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 69500000) (S := 500000) (D := 8367) (by decide) (by decide) (by decide) (by decide))
      5 upto2473 (by unfold p c; decide +kernel)
  have upto2483 : ∀ i ≤ 2483, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 70000000) (S := 500000) (D := 8397) (by decide) (by decide) (by decide) (by decide))
      5 upto2478 (by unfold p c; decide +kernel)
  have upto2486 : ∀ i ≤ 2486, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 70500000) (S := 500000) (D := 8427) (by decide) (by decide) (by decide) (by decide))
      3 upto2483 (by unfold p c; decide +kernel)
  have upto2491 : ∀ i ≤ 2491, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 71000000) (S := 500000) (D := 8456) (by decide) (by decide) (by decide) (by decide))
      5 upto2486 (by unfold p c; decide +kernel)
  have upto2496 : ∀ i ≤ 2496, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 71500000) (S := 500000) (D := 8486) (by decide) (by decide) (by decide) (by decide))
      5 upto2491 (by unfold p c; decide +kernel)
  have upto2499 : ∀ i ≤ 2499, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 72000000) (S := 500000) (D := 8515) (by decide) (by decide) (by decide) (by decide))
      3 upto2496 (by unfold p c; decide +kernel)
  have upto2504 : ∀ i ≤ 2504, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 72500000) (S := 500000) (D := 8545) (by decide) (by decide) (by decide) (by decide))
      5 upto2499 (by unfold p c; decide +kernel)
  have upto2507 : ∀ i ≤ 2507, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 73000000) (S := 500000) (D := 8574) (by decide) (by decide) (by decide) (by decide))
      3 upto2504 (by unfold p c; decide +kernel)
  have upto2512 : ∀ i ≤ 2512, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 73500000) (S := 500000) (D := 8603) (by decide) (by decide) (by decide) (by decide))
      5 upto2507 (by unfold p c; decide +kernel)
  have upto2517 : ∀ i ≤ 2517, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 74000000) (S := 500000) (D := 8632) (by decide) (by decide) (by decide) (by decide))
      5 upto2512 (by unfold p c; decide +kernel)
  have upto2520 : ∀ i ≤ 2520, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 74500000) (S := 500000) (D := 8661) (by decide) (by decide) (by decide) (by decide))
      3 upto2517 (by unfold p c; decide +kernel)
  have upto2525 : ∀ i ≤ 2525, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 75000000) (S := 500000) (D := 8690) (by decide) (by decide) (by decide) (by decide))
      5 upto2520 (by unfold p c; decide +kernel)
  have upto2530 : ∀ i ≤ 2530, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 75500000) (S := 500000) (D := 8718) (by decide) (by decide) (by decide) (by decide))
      5 upto2525 (by unfold p c; decide +kernel)
  have upto2533 : ∀ i ≤ 2533, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 76000000) (S := 500000) (D := 8747) (by decide) (by decide) (by decide) (by decide))
      3 upto2530 (by unfold p c; decide +kernel)
  have upto2538 : ∀ i ≤ 2538, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 76500000) (S := 500000) (D := 8775) (by decide) (by decide) (by decide) (by decide))
      5 upto2533 (by unfold p c; decide +kernel)
  have upto2541 : ∀ i ≤ 2541, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 77000000) (S := 500000) (D := 8804) (by decide) (by decide) (by decide) (by decide))
      3 upto2538 (by unfold p c; decide +kernel)
  have upto2546 : ∀ i ≤ 2546, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 77500000) (S := 500000) (D := 8832) (by decide) (by decide) (by decide) (by decide))
      5 upto2541 (by unfold p c; decide +kernel)
  have upto2551 : ∀ i ≤ 2551, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 78000000) (S := 500000) (D := 8861) (by decide) (by decide) (by decide) (by decide))
      5 upto2546 (by unfold p c; decide +kernel)
  have upto2554 : ∀ i ≤ 2554, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 78500000) (S := 500000) (D := 8889) (by decide) (by decide) (by decide) (by decide))
      3 upto2551 (by unfold p c; decide +kernel)
  have upto2559 : ∀ i ≤ 2559, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 79000000) (S := 500000) (D := 8917) (by decide) (by decide) (by decide) (by decide))
      5 upto2554 (by unfold p c; decide +kernel)
  have upto2562 : ∀ i ≤ 2562, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 79500000) (S := 500000) (D := 8945) (by decide) (by decide) (by decide) (by decide))
      3 upto2559 (by unfold p c; decide +kernel)
  have upto2567 : ∀ i ≤ 2567, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 80000000) (S := 500000) (D := 8973) (by decide) (by decide) (by decide) (by decide))
      5 upto2562 (by unfold p c; decide +kernel)
  have upto2570 : ∀ i ≤ 2570, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 80500000) (S := 500000) (D := 9001) (by decide) (by decide) (by decide) (by decide))
      3 upto2567 (by unfold p c; decide +kernel)
  have upto2575 : ∀ i ≤ 2575, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 81000000) (S := 500000) (D := 9028) (by decide) (by decide) (by decide) (by decide))
      5 upto2570 (by unfold p c; decide +kernel)
  have upto2580 : ∀ i ≤ 2580, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 81500000) (S := 500000) (D := 9056) (by decide) (by decide) (by decide) (by decide))
      5 upto2575 (by unfold p c; decide +kernel)
  have upto2583 : ∀ i ≤ 2583, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 82000000) (S := 500000) (D := 9083) (by decide) (by decide) (by decide) (by decide))
      3 upto2580 (by unfold p c; decide +kernel)
  have upto2588 : ∀ i ≤ 2588, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 82500000) (S := 500000) (D := 9111) (by decide) (by decide) (by decide) (by decide))
      5 upto2583 (by unfold p c; decide +kernel)
  have upto2591 : ∀ i ≤ 2591, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 83000000) (S := 500000) (D := 9138) (by decide) (by decide) (by decide) (by decide))
      3 upto2588 (by unfold p c; decide +kernel)
  have upto2596 : ∀ i ≤ 2596, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 83500000) (S := 500000) (D := 9166) (by decide) (by decide) (by decide) (by decide))
      5 upto2591 (by unfold p c; decide +kernel)
  have upto2599 : ∀ i ≤ 2599, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 84000000) (S := 500000) (D := 9193) (by decide) (by decide) (by decide) (by decide))
      3 upto2596 (by unfold p c; decide +kernel)
  have upto2604 : ∀ i ≤ 2604, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 84500000) (S := 500000) (D := 9220) (by decide) (by decide) (by decide) (by decide))
      5 upto2599 (by unfold p c; decide +kernel)
  have upto2607 : ∀ i ≤ 2607, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 85000000) (S := 500000) (D := 9247) (by decide) (by decide) (by decide) (by decide))
      3 upto2604 (by unfold p c; decide +kernel)
  have upto2612 : ∀ i ≤ 2612, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 85500000) (S := 500000) (D := 9274) (by decide) (by decide) (by decide) (by decide))
      5 upto2607 (by unfold p c; decide +kernel)
  have upto2615 : ∀ i ≤ 2615, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 86000000) (S := 500000) (D := 9301) (by decide) (by decide) (by decide) (by decide))
      3 upto2612 (by unfold p c; decide +kernel)
  have upto2620 : ∀ i ≤ 2620, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 86500000) (S := 500000) (D := 9328) (by decide) (by decide) (by decide) (by decide))
      5 upto2615 (by unfold p c; decide +kernel)
  have upto2623 : ∀ i ≤ 2623, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 87000000) (S := 500000) (D := 9355) (by decide) (by decide) (by decide) (by decide))
      3 upto2620 (by unfold p c; decide +kernel)
  have upto2628 : ∀ i ≤ 2628, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 87500000) (S := 500000) (D := 9381) (by decide) (by decide) (by decide) (by decide))
      5 upto2623 (by unfold p c; decide +kernel)
  have upto2631 : ∀ i ≤ 2631, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 88000000) (S := 500000) (D := 9408) (by decide) (by decide) (by decide) (by decide))
      3 upto2628 (by unfold p c; decide +kernel)
  have upto2636 : ∀ i ≤ 2636, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 88500000) (S := 500000) (D := 9434) (by decide) (by decide) (by decide) (by decide))
      5 upto2631 (by unfold p c; decide +kernel)
  have upto2639 : ∀ i ≤ 2639, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 89000000) (S := 500000) (D := 9461) (by decide) (by decide) (by decide) (by decide))
      3 upto2636 (by unfold p c; decide +kernel)
  have upto2644 : ∀ i ≤ 2644, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 89500000) (S := 500000) (D := 9487) (by decide) (by decide) (by decide) (by decide))
      5 upto2639 (by unfold p c; decide +kernel)
  have upto2647 : ∀ i ≤ 2647, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 90000000) (S := 500000) (D := 9514) (by decide) (by decide) (by decide) (by decide))
      3 upto2644 (by unfold p c; decide +kernel)
  have upto2652 : ∀ i ≤ 2652, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 90500000) (S := 500000) (D := 9540) (by decide) (by decide) (by decide) (by decide))
      5 upto2647 (by unfold p c; decide +kernel)
  have upto2655 : ∀ i ≤ 2655, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 91000000) (S := 500000) (D := 9566) (by decide) (by decide) (by decide) (by decide))
      3 upto2652 (by unfold p c; decide +kernel)
  have upto2658 : ∀ i ≤ 2658, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 91500000) (S := 500000) (D := 9592) (by decide) (by decide) (by decide) (by decide))
      3 upto2655 (by unfold p c; decide +kernel)
  have upto2663 : ∀ i ≤ 2663, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 92000000) (S := 500000) (D := 9618) (by decide) (by decide) (by decide) (by decide))
      5 upto2658 (by unfold p c; decide +kernel)
  have upto2666 : ∀ i ≤ 2666, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 92500000) (S := 500000) (D := 9644) (by decide) (by decide) (by decide) (by decide))
      3 upto2663 (by unfold p c; decide +kernel)
  have upto2671 : ∀ i ≤ 2671, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 93000000) (S := 500000) (D := 9670) (by decide) (by decide) (by decide) (by decide))
      5 upto2666 (by unfold p c; decide +kernel)
  have upto2674 : ∀ i ≤ 2674, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 93500000) (S := 500000) (D := 9696) (by decide) (by decide) (by decide) (by decide))
      3 upto2671 (by unfold p c; decide +kernel)
  have upto2679 : ∀ i ≤ 2679, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 94000000) (S := 500000) (D := 9722) (by decide) (by decide) (by decide) (by decide))
      5 upto2674 (by unfold p c; decide +kernel)
  have upto2682 : ∀ i ≤ 2682, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 94500000) (S := 500000) (D := 9747) (by decide) (by decide) (by decide) (by decide))
      3 upto2679 (by unfold p c; decide +kernel)
  have upto2685 : ∀ i ≤ 2685, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 95000000) (S := 500000) (D := 9773) (by decide) (by decide) (by decide) (by decide))
      3 upto2682 (by unfold p c; decide +kernel)
  have upto2690 : ∀ i ≤ 2690, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 95500000) (S := 500000) (D := 9798) (by decide) (by decide) (by decide) (by decide))
      5 upto2685 (by unfold p c; decide +kernel)
  have upto2693 : ∀ i ≤ 2693, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 96000000) (S := 500000) (D := 9824) (by decide) (by decide) (by decide) (by decide))
      3 upto2690 (by unfold p c; decide +kernel)
  have upto2698 : ∀ i ≤ 2698, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 96500000) (S := 500000) (D := 9849) (by decide) (by decide) (by decide) (by decide))
      5 upto2693 (by unfold p c; decide +kernel)
  have upto2701 : ∀ i ≤ 2701, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 97000000) (S := 500000) (D := 9875) (by decide) (by decide) (by decide) (by decide))
      3 upto2698 (by unfold p c; decide +kernel)
  have upto2704 : ∀ i ≤ 2704, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 97500000) (S := 500000) (D := 9900) (by decide) (by decide) (by decide) (by decide))
      3 upto2701 (by unfold p c; decide +kernel)
  have upto2709 : ∀ i ≤ 2709, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 98000000) (S := 500000) (D := 9925) (by decide) (by decide) (by decide) (by decide))
      5 upto2704 (by unfold p c; decide +kernel)
  have upto2712 : ∀ i ≤ 2712, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 98500000) (S := 500000) (D := 9950) (by decide) (by decide) (by decide) (by decide))
      3 upto2709 (by unfold p c; decide +kernel)
  have upto2717 : ∀ i ≤ 2717, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 99000000) (S := 500000) (D := 9975) (by decide) (by decide) (by decide) (by decide))
      5 upto2712 (by unfold p c; decide +kernel)
  have upto2719 : ∀ i ≤ 2719, Nat.count Nat.Prime (p i) = c i :=
    table_sound (later_mask (lo := 99500000) (S := 500000) (D := 10001) (by decide) (by decide) (by decide) (by decide))
      2 upto2717 (by unfold p c; decide +kernel)
  exact upto2719

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem intervals :
    ∀ j < 631, Nat.primeCounting (Nat.primeCounting ((fun i : ℕ => (0x17cc0796f6bdbbde809e3bc5242b7746deeebcc4add20bb7b993d5371cad2ee0d7fcdbc5e4db6d9e9f6c58ffed603edda6b76db428bfb66f9d0ecb54d6d9150f3b17cd1f61ab4a6c0ac3ed7c2633aed8d075c674eeb62702d671175ac3ece75733b96abce91d5259c5a9a48a351fc8eea16728d3dabdda7105c74cda1be97259bd291a8ba4817d747b5fde8cf806d14e535a1fcd4742b5a0682e03ad00e85f9f7dfa33dbebe6790599ced0da79d03f6738c5c9e6f0db7cd918519a87f7333d92c6653bb7cc5bba9981a32f2ef86fe5b7e05cb2325595ab8bb2a2022e51e551c9ee7d193421af254e38e483de1c8bc1d990e0bcb20996363ee989c791de58e8cbeb1bed63635782ec663d878c32e0b173ad9e2c1a42c537a8189dc143129002622cf4dc411cbb87944ff0e030de19c26dc2ee951854743b096eb2610a49ac1cd101830906304fd0c607c143c0b16f180cf2230084a55fec354bf926937e9a11efc1bfbdf615adbe7ae317c6a7e2f7bee9ded5074bd653d17a41f66f36f67de4a7b1bc50ea57818bceef294e5dc28edbb4160975ffd2eeaee34dd3ae13ba3368573e5b12e6c3c5dcb6f0eb92b3e171d1d62e297265c30959b81f24d6fb747ede611cdbaa720b714e3b6da946ada4fe3db2a3ddb613c616bac742d647965aa9348b51224f69a7122d24886da29a27b41391b67a91eece56c6d9ab71fb318cb565b90eeca78205930476b223c5563c87b6c69dcc58b5580b12cdaf61e1a32c2d241d83b7f3b039b5d5ffa536beffdbd7c29d7af496c55e1b3d2bb4825d74b069ae59d0f5c3d9cab78edbd6d42b8ad6ba595a62d56b3d9a2565eb61ac841a75899bb6b049fad5ec50baba048956cd212acb49e5579736aabb6095506e3ea92f425509594a9db23153476baa5b4b9d49a10da8fd1375189bd6a239a1d42c439a822e494fd4b329ed0b253bf2b5a748b654e23d0a9b729453533aea6719574c7a2c298195152e8b95a59c63f4ad098e94d166527fb62a4cc7ed492f22a918c9bd21778ca3fa8a1478eaf68e4bf0d1b083ba33014945f9a4e8b2673d14c09ca264a7d446383a88007a50e7047a19b87b42d66ba84ea94d084bc8a0d8a49414e8ee81d8e550227e0a0147e93fc9b127ed0f3cfc1c419f547dd3e4b5ba7bdc16cf64a859e9a7e93cd25f278e5dccf05b079ddceb33b5ea2276047bcea9a349d2540339f01b27326b0ce4ef259c7208138899fa705eb0cdf58129bbf21f372603a6d9738cd9d7119b0f1cd35c26ee6adaea4d458f69a5ef61346614a682037cceee2499b1c63330fd0a6578354c9a365990a29331be8d262d9bbcc463659863f853073696603f1ccbf31e797bc7412f2861a5dae34cba118d97199e32de1f765b2a874b51748967b4172ca875258b0d04b02dcf95defaf2b701b2564b3e4ab5ba395445912a3a77a53ddfaca68b0d94ac5d7290d4225184f14a1d70e9415d9d27e04a64f2f37c9d34ba93818af26b93ca4ce277c98a00e92f0d91259c5e64aa7dd494351792617f5247b422486dcb48fb4ac91d39892362dd2463f49c8b6b23914c263225406a44215fc872e3290c4c39214496242071bc830b4c9040201203fae23ffd5447ef4598fbe0571f3a68a3dee8fc7adc368f3b2f11e366da3bf0f8c76ed388ebeea51d3f3f63a018c472fd078e41aed1c45f46380e93c6f24488dc67ef1b5085e362cc2c6b6afb8d4f5911a6460e3451b6467bbf08cda7b51979c1a328543464267e8c67c09189588e30b9e046093658bf784b17b6c822eff3b45d20a08b894ef16dc8722d4e69459c2738b1d6c91607d022ba626c56796c8ab3185153289629fdecc5333918a4bd0b1465e1a28695ac5004d889e76fd139d21e26d7f644cec51898528912d8c3e25503bc49dca889233a5121611a23caebc46d58988c368f1158f622253e7443f2ab8866fe310a1c9e20e99e441211e880e9930fefc1e1f8689c3e5b4887b525d0f3df821e260bc3b9d21875e8810e93dca1cd3f8c3900a7870aa050dec8de1b896fc36710d86b961d0d4b8da1a4a07c33f960866aaf50cae07a190e80c317af2861cb110c12a9a17df9ec2f223085d1edd0b7f50616b4cac2cd9c28587ccf0aead56159287c2a95198540f170a5e702147946c285cbc84fb4f709d359a1362f2c26411484b7a57094f5aa125ca2c2434e88476bcd08ce856115eb142244c58439309085286e106a734205be483fbdc707d88fa0f74e0c1e73c883bfdf707636ba0e8b74c1caa98838777f06f23620dacb641aeab5834f88506847ae0cd610c1941f8831a9330619e2e0c0350c179f5e82e778505b67ae0b39ef416100682b609d05548420a78c3c149366828661904f5c5209be7841324da82590b1049d2b2090db2c11c691822e01304462520861be4106ee9820374703f1a3607bcbe40f2dd881dbced03a36de0720c5c0df58781b5c710358a8a068c32c0cd03b8191413031091205ff90c0bbae8816eacd02cc6ae0577a8c0aacac814da85028aad604f783409afc4812e437024dda2047eef408c62581115f90214a86040be8407e22b80f5b1f01de1ea03a120c070d7980dbaf701aaf0a033c70406488080c2d23017a42e02dd274058c5080ac2eb014e22e0286aec04e3368097213012492e0235aec0443a0808392f00fd25e01e97b403af0580719b900da5ea01a4b140326cc8060e5700ba622016573c02ad798051c7d009d0a6012bd2c023c7580441c50081f5200f77bc01d89e80380ab006aa2a00c923c017da4802d2c3005533600a136c012ff580239ef0042cda007daac00eacf801b5e10032c6e005ec3c00b02d80146a100259ee0044f74007eaa800e819001a7d6002ffcc0057268009c9d00117b2001f81400374980060cd000a9be001258c001f86800357d0005d0a00096f4000fa580018d1000269e0003d1c0005a8800080f0000b320000db40000fe80000f100000a600000440000018000001 >>> (27*i)) % 134217728) j)) = j*j ∧
      Nat.primeCounting (Nat.primeCounting ((fun i : ℕ => (0x17cc096af6be5c5e80a60bc524a17746f32ebcce15d20c76b993e6571cad52e0d88f5bc5edcb6d9f016c59a1ad604195a6b7d8b428c7166f9dd2cb55965915314b17d09161abdc2c0ac9057c2848aed8d695c67712b627fa5671282ac3edf95733cfaabcf0a55259faa9a49f151fcbeaa1682753dad0ea7109094cdaed29726765291b8aa4818a147b611a8cf836514e702a1fcf6142b665a82e10e500e8ae9f7e2193dbedf27905d94ed0faa9d040c538c628a6f0e044d918769a882f933d9e52653f404c5bd06981a89d2ef8a225b7eb34b232d295ab9492a2046a51e6d349ee7de93423b1254e5da483e2248bc2a890e0c8920996c23ee99e4791eaa8e8ccf91bed6b23578e94663e408c3351d173b26a2c1a534537c0689dc69912903aa22cf7e4411d3a87947f50e0335a19c30e42eea5c85476fd096f6c210a4c141cd1d4830922d04fd1e207c16240b182480cf28d0084ba1fec3a43f927167e9a280fc1c2a9f6167e3e7afb67c6aaa4f7bef29ed508c3d654147a4209cf36f871e4a7b73c50f0a7818e18ef29619dc29803b4176475ffd5ceaeede1d3ae283a336f273e5bece6c3dd9cb6f50392b4e071d1db8e297711c30967381f2bc6fb763cde61471baa7423714ef46da94c8da4fe81b2a4113613cc66bac828d647b41aa937b351235269a7234d248ca1a29a48341397a67a9360ce56ee99ab73a3318cd865b9178ca788e99305293223cd263c8bc8c69de898b559e312cf5a61e1a70c2d251983b7f83039c365ffa6b0bf000e17c2a1f2f498b25e1b424bb4830174b1112e59f2a5c3da58b78f1716d43032d6badc5a62ea4b3d9b5165ec752c842fe5899c94b049ff15ec5ef2ba055c56cd4d4acb508957973c2abb70e5506e98a92fa995095c129db24e5347ac4a5b4f1949a14428fd15e5189d08a23a39942c4a82822ec64fd4d649ed0df93bf2d62748d664e242589b7302935341726719a84c7a2fc98198412e8cc2259c6564ad0a5c94d17f127fc1124cc828492f360918cee12177e923fa9d6478eb288e4bf491b08db233019445f9cfc8b26f4914c15e2264b1a4463b2c88009790e7083219b8fc42d673084eac41084c2320d8c38414eaa481d91590228eb201483a3fc9b9c7ed14a8fc1c641f548223e4b8147bdc1b8f64b181e9a84c3cd293878e6488f05b341ddcf9a3b5ea707604f58ea9a921d2554c39f04447327198e4ef431c721323889b38705ecb8df59271bbf5e637260546d97638d9d78a1b0f2ac35c28e06adbd10d45a451a5ef9634661e868203d8ceee9819b1cfc330fd146578478c9a382190a3ee31bebe062d9c00c465ce18640543073710603f6a8bf320717bc8602f288245dae460ba12a71719aaa2de202c5b2b068b51777167b44a2ca8bf458b1318b02ea815df66c2b70234564b670ab5bd4154468e2a3a8b053de238a68b2414ac5ec290d86c5185ad0a1d7aa1415e0627e066c4f2f6489d3592138197426b93ec4ce282098a03612f0e14259c70c4aa7ed09435801261866247b614486e3f88fb4df11d39ee2362ef8463fc488b6b4d114c30022545904421a90872e5010c4dc42144a544207408830bd11040292203fd6c3ffd9807ef4740fbe0d21f3a7803def1187adc810f3b46c1e369183bf113876ed490ebf1d41d3f7503a019b072fd1d0e41c7a1c46544380e9786f24900dc684e1b50a68362cde86b6b220d4f5cc1a648603451cf867bc5c0cda83c1979e203285a486426e40c67d701895ab030ba0d06093e30bf78a017b6cc82eff6c85d20d30b8958216dcc3c2d4ed2059c29d0b1d6f21607e7c2ba67d8567a2e0ab31ec1532ce829fe0005333f40a4be061465e9828696205004f209e774a139d2b026d7fd84ced44098531a12d8db8255055849dce809234e4121629823cb09846d67008c39041158f98225432043f2c508670e810a1e1020ea36841214b080e9ce0feffe41f86e283e5ba507b53220f3e28c1e266403b9d5f075e94c0e93f301cd44f039016b070ab260decb541b89b4836726b06b978e0d4b9d41a4a14033fa0a066ab120cae0e4190eb40317b6b061cb420c12d8817dfb502f224805d1f800b7f55816b4e102cd9e90587d9a0aeaed81592b602a95a20540f520a5e8681479948285d9b04fb61809d3640136304826414c04b7b90094f9b8125d1502435510476c9808ce9b0115ec4822450804395c408528c0106ab50205c3803fbe4a07d89680f74f881e741b03bfeb607637340e8bcc01caae3038781406f27380dacbf81aeac1034f90006848dc0cd61e8194259031a95e0619fd00c03700179fb802e784205b694c0b3a1c016107602b627805549b80a78d201493ae028686004f5e7009be8d013250c0259128049d448090dc6011c6f9022e04604462bc0861db0106f58020379a03f1bc007bcd500f2e0501dbdb803a374c0720e380df5a201b5c920358b3c068c4700cd0a00191446031096805ffaa00bbb2a016eb5e02cc7540577d100aaccc014db34028abd004f7b3009afe3012e4fc024ddac047f04008c67b01117d20214b44040c2a007e23d00f5b3801de27803a1490070d8200dbc3c01aaf38033c8800648ce00c2dc6017a60c02dd330058cdd00ac36c014e418028705804e357009726601249e00235bb804447e008396a00fd38801e991003af290071af000da69c01a4cc00327540060e8e00ba7ac016594002ada90051d02009d11c012c0d0023c810044260008202800f7d7001d8d100380d6006aa9c00c95b8017dfe002d33c00553d400a14f00130310023a820042e24007df2000eb05001b6000032d2c005ece000b04300146e80025a580045018007edb000e836001a80800300d800572c0009cd60011910001f8a8003774000611a000a9f80012790001fbe000358c0005d2c0009828000fbd00018d800027380003d980005ae00008200000b4c0000e58000111000011400000d800000780000020000002 >>> (27*i)) % 134217728) j)) = j*j := by
  exact interval_table counts
    (fun i : ℕ => (0x17cc0796f6bdbbde809e3bc5242b7746deeebcc4add20bb7b993d5371cad2ee0d7fcdbc5e4db6d9e9f6c58ffed603edda6b76db428bfb66f9d0ecb54d6d9150f3b17cd1f61ab4a6c0ac3ed7c2633aed8d075c674eeb62702d671175ac3ece75733b96abce91d5259c5a9a48a351fc8eea16728d3dabdda7105c74cda1be97259bd291a8ba4817d747b5fde8cf806d14e535a1fcd4742b5a0682e03ad00e85f9f7dfa33dbebe6790599ced0da79d03f6738c5c9e6f0db7cd918519a87f7333d92c6653bb7cc5bba9981a32f2ef86fe5b7e05cb2325595ab8bb2a2022e51e551c9ee7d193421af254e38e483de1c8bc1d990e0bcb20996363ee989c791de58e8cbeb1bed63635782ec663d878c32e0b173ad9e2c1a42c537a8189dc143129002622cf4dc411cbb87944ff0e030de19c26dc2ee951854743b096eb2610a49ac1cd101830906304fd0c607c143c0b16f180cf2230084a55fec354bf926937e9a11efc1bfbdf615adbe7ae317c6a7e2f7bee9ded5074bd653d17a41f66f36f67de4a7b1bc50ea57818bceef294e5dc28edbb4160975ffd2eeaee34dd3ae13ba3368573e5b12e6c3c5dcb6f0eb92b3e171d1d62e297265c30959b81f24d6fb747ede611cdbaa720b714e3b6da946ada4fe3db2a3ddb613c616bac742d647965aa9348b51224f69a7122d24886da29a27b41391b67a91eece56c6d9ab71fb318cb565b90eeca78205930476b223c5563c87b6c69dcc58b5580b12cdaf61e1a32c2d241d83b7f3b039b5d5ffa536beffdbd7c29d7af496c55e1b3d2bb4825d74b069ae59d0f5c3d9cab78edbd6d42b8ad6ba595a62d56b3d9a2565eb61ac841a75899bb6b049fad5ec50baba048956cd212acb49e5579736aabb6095506e3ea92f425509594a9db23153476baa5b4b9d49a10da8fd1375189bd6a239a1d42c439a822e494fd4b329ed0b253bf2b5a748b654e23d0a9b729453533aea6719574c7a2c298195152e8b95a59c63f4ad098e94d166527fb62a4cc7ed492f22a918c9bd21778ca3fa8a1478eaf68e4bf0d1b083ba33014945f9a4e8b2673d14c09ca264a7d446383a88007a50e7047a19b87b42d66ba84ea94d084bc8a0d8a49414e8ee81d8e550227e0a0147e93fc9b127ed0f3cfc1c419f547dd3e4b5ba7bdc16cf64a859e9a7e93cd25f278e5dccf05b079ddceb33b5ea2276047bcea9a349d2540339f01b27326b0ce4ef259c7208138899fa705eb0cdf58129bbf21f372603a6d9738cd9d7119b0f1cd35c26ee6adaea4d458f69a5ef61346614a682037cceee2499b1c63330fd0a6578354c9a365990a29331be8d262d9bbcc463659863f853073696603f1ccbf31e797bc7412f2861a5dae34cba118d97199e32de1f765b2a874b51748967b4172ca875258b0d04b02dcf95defaf2b701b2564b3e4ab5ba395445912a3a77a53ddfaca68b0d94ac5d7290d4225184f14a1d70e9415d9d27e04a64f2f37c9d34ba93818af26b93ca4ce277c98a00e92f0d91259c5e64aa7dd494351792617f5247b422486dcb48fb4ac91d39892362dd2463f49c8b6b23914c263225406a44215fc872e3290c4c39214496242071bc830b4c9040201203fae23ffd5447ef4598fbe0571f3a68a3dee8fc7adc368f3b2f11e366da3bf0f8c76ed388ebeea51d3f3f63a018c472fd078e41aed1c45f46380e93c6f24488dc67ef1b5085e362cc2c6b6afb8d4f5911a6460e3451b6467bbf08cda7b51979c1a328543464267e8c67c09189588e30b9e046093658bf784b17b6c822eff3b45d20a08b894ef16dc8722d4e69459c2738b1d6c91607d022ba626c56796c8ab3185153289629fdecc5333918a4bd0b1465e1a28695ac5004d889e76fd139d21e26d7f644cec51898528912d8c3e25503bc49dca889233a5121611a23caebc46d58988c368f1158f622253e7443f2ab8866fe310a1c9e20e99e441211e880e9930fefc1e1f8689c3e5b4887b525d0f3df821e260bc3b9d21875e8810e93dca1cd3f8c3900a7870aa050dec8de1b896fc36710d86b961d0d4b8da1a4a07c33f960866aaf50cae07a190e80c317af2861cb110c12a9a17df9ec2f223085d1edd0b7f50616b4cac2cd9c28587ccf0aead56159287c2a95198540f170a5e702147946c285cbc84fb4f709d359a1362f2c26411484b7a57094f5aa125ca2c2434e88476bcd08ce856115eb142244c58439309085286e106a734205be483fbdc707d88fa0f74e0c1e73c883bfdf707636ba0e8b74c1caa98838777f06f23620dacb641aeab5834f88506847ae0cd610c1941f8831a9330619e2e0c0350c179f5e82e778505b67ae0b39ef416100682b609d05548420a78c3c149366828661904f5c5209be7841324da82590b1049d2b2090db2c11c691822e01304462520861be4106ee9820374703f1a3607bcbe40f2dd881dbced03a36de0720c5c0df58781b5c710358a8a068c32c0cd03b8191413031091205ff90c0bbae8816eacd02cc6ae0577a8c0aacac814da85028aad604f783409afc4812e437024dda2047eef408c62581115f90214a86040be8407e22b80f5b1f01de1ea03a120c070d7980dbaf701aaf0a033c70406488080c2d23017a42e02dd274058c5080ac2eb014e22e0286aec04e3368097213012492e0235aec0443a0808392f00fd25e01e97b403af0580719b900da5ea01a4b140326cc8060e5700ba622016573c02ad798051c7d009d0a6012bd2c023c7580441c50081f5200f77bc01d89e80380ab006aa2a00c923c017da4802d2c3005533600a136c012ff580239ef0042cda007daac00eacf801b5e10032c6e005ec3c00b02d80146a100259ee0044f74007eaa800e819001a7d6002ffcc0057268009c9d00117b2001f81400374980060cd000a9be001258c001f86800357d0005d0a00096f4000fa580018d1000269e0003d1c0005a8800080f0000b320000db40000fe80000f100000a600000440000018000001 >>> (27*i)) % 134217728)
    (fun i : ℕ => (0x17cc096af6be5c5e80a60bc524a17746f32ebcce15d20c76b993e6571cad52e0d88f5bc5edcb6d9f016c59a1ad604195a6b7d8b428c7166f9dd2cb55965915314b17d09161abdc2c0ac9057c2848aed8d695c67712b627fa5671282ac3edf95733cfaabcf0a55259faa9a49f151fcbeaa1682753dad0ea7109094cdaed29726765291b8aa4818a147b611a8cf836514e702a1fcf6142b665a82e10e500e8ae9f7e2193dbedf27905d94ed0faa9d040c538c628a6f0e044d918769a882f933d9e52653f404c5bd06981a89d2ef8a225b7eb34b232d295ab9492a2046a51e6d349ee7de93423b1254e5da483e2248bc2a890e0c8920996c23ee99e4791eaa8e8ccf91bed6b23578e94663e408c3351d173b26a2c1a534537c0689dc69912903aa22cf7e4411d3a87947f50e0335a19c30e42eea5c85476fd096f6c210a4c141cd1d4830922d04fd1e207c16240b182480cf28d0084ba1fec3a43f927167e9a280fc1c2a9f6167e3e7afb67c6aaa4f7bef29ed508c3d654147a4209cf36f871e4a7b73c50f0a7818e18ef29619dc29803b4176475ffd5ceaeede1d3ae283a336f273e5bece6c3dd9cb6f50392b4e071d1db8e297711c30967381f2bc6fb763cde61471baa7423714ef46da94c8da4fe81b2a4113613cc66bac828d647b41aa937b351235269a7234d248ca1a29a48341397a67a9360ce56ee99ab73a3318cd865b9178ca788e99305293223cd263c8bc8c69de898b559e312cf5a61e1a70c2d251983b7f83039c365ffa6b0bf000e17c2a1f2f498b25e1b424bb4830174b1112e59f2a5c3da58b78f1716d43032d6badc5a62ea4b3d9b5165ec752c842fe5899c94b049ff15ec5ef2ba055c56cd4d4acb508957973c2abb70e5506e98a92fa995095c129db24e5347ac4a5b4f1949a14428fd15e5189d08a23a39942c4a82822ec64fd4d649ed0df93bf2d62748d664e242589b7302935341726719a84c7a2fc98198412e8cc2259c6564ad0a5c94d17f127fc1124cc828492f360918cee12177e923fa9d6478eb288e4bf491b08db233019445f9cfc8b26f4914c15e2264b1a4463b2c88009790e7083219b8fc42d673084eac41084c2320d8c38414eaa481d91590228eb201483a3fc9b9c7ed14a8fc1c641f548223e4b8147bdc1b8f64b181e9a84c3cd293878e6488f05b341ddcf9a3b5ea707604f58ea9a921d2554c39f04447327198e4ef431c721323889b38705ecb8df59271bbf5e637260546d97638d9d78a1b0f2ac35c28e06adbd10d45a451a5ef9634661e868203d8ceee9819b1cfc330fd146578478c9a382190a3ee31bebe062d9c00c465ce18640543073710603f6a8bf320717bc8602f288245dae460ba12a71719aaa2de202c5b2b068b51777167b44a2ca8bf458b1318b02ea815df66c2b70234564b670ab5bd4154468e2a3a8b053de238a68b2414ac5ec290d86c5185ad0a1d7aa1415e0627e066c4f2f6489d3592138197426b93ec4ce282098a03612f0e14259c70c4aa7ed09435801261866247b614486e3f88fb4df11d39ee2362ef8463fc488b6b4d114c30022545904421a90872e5010c4dc42144a544207408830bd11040292203fd6c3ffd9807ef4740fbe0d21f3a7803def1187adc810f3b46c1e369183bf113876ed490ebf1d41d3f7503a019b072fd1d0e41c7a1c46544380e9786f24900dc684e1b50a68362cde86b6b220d4f5cc1a648603451cf867bc5c0cda83c1979e203285a486426e40c67d701895ab030ba0d06093e30bf78a017b6cc82eff6c85d20d30b8958216dcc3c2d4ed2059c29d0b1d6f21607e7c2ba67d8567a2e0ab31ec1532ce829fe0005333f40a4be061465e9828696205004f209e774a139d2b026d7fd84ced44098531a12d8db8255055849dce809234e4121629823cb09846d67008c39041158f98225432043f2c508670e810a1e1020ea36841214b080e9ce0feffe41f86e283e5ba507b53220f3e28c1e266403b9d5f075e94c0e93f301cd44f039016b070ab260decb541b89b4836726b06b978e0d4b9d41a4a14033fa0a066ab120cae0e4190eb40317b6b061cb420c12d8817dfb502f224805d1f800b7f55816b4e102cd9e90587d9a0aeaed81592b602a95a20540f520a5e8681479948285d9b04fb61809d3640136304826414c04b7b90094f9b8125d1502435510476c9808ce9b0115ec4822450804395c408528c0106ab50205c3803fbe4a07d89680f74f881e741b03bfeb607637340e8bcc01caae3038781406f27380dacbf81aeac1034f90006848dc0cd61e8194259031a95e0619fd00c03700179fb802e784205b694c0b3a1c016107602b627805549b80a78d201493ae028686004f5e7009be8d013250c0259128049d448090dc6011c6f9022e04604462bc0861db0106f58020379a03f1bc007bcd500f2e0501dbdb803a374c0720e380df5a201b5c920358b3c068c4700cd0a00191446031096805ffaa00bbb2a016eb5e02cc7540577d100aaccc014db34028abd004f7b3009afe3012e4fc024ddac047f04008c67b01117d20214b44040c2a007e23d00f5b3801de27803a1490070d8200dbc3c01aaf38033c8800648ce00c2dc6017a60c02dd330058cdd00ac36c014e418028705804e357009726601249e00235bb804447e008396a00fd38801e991003af290071af000da69c01a4cc00327540060e8e00ba7ac016594002ada90051d02009d11c012c0d0023c810044260008202800f7d7001d8d100380d6006aa9c00c95b8017dfe002d33c00553d400a14f00130310023a820042e24007df2000eb05001b6000032d2c005ece000b04300146e80025a580045018007edb000e836001a80800300d800572c0009cd60011910001f8a8003774000611a000a9f80012790001fbe000358c0005d2c0009828000fbd00018d800027380003d980005ae00008200000b4c0000e58000111000011400000d800000780000020000002 >>> (27*i)) % 134217728)
    (fun i : ℕ => (0xa9ea9ba99a96a93a91a8ea8ba88a86a83a80a7ea7ba78a75a73a70a6da6ba68a65a63a60a5da5aa58a55a52a50a4da4aa48a45a42a40a3da3aa38a35a32a30a2da2aa28a25a22a20a1da1aa18a15a12a10a0da0ba08a05a03a009fd9fb9f89f59f39f09ee9eb9e89e69e39e09de9db9d99d69d39d19ce9cc9c99c69c49c19be9bc9b99b79b49b19af9ac9aa9a79a49a299f99d99a99899599299098d98b98898698398097e97b97997697497196e96c96996796496295f95d95a95795595295094d94b94894694394193e93b93993693493192f92c92a92792592292091d91b91891691391190e90c9099079049028ff8fd8fa8f88f58f38f08ee8eb8e98e68e48e18df8dc8da8d78d58d28d08cd8cb8c88c68c48c18bf8bc8ba8b78b58b28b08ad8ab8a88a68a48a189f89c89a89789589289088e88b88988688488187f87d87a87887587387086e86c86986786486285f85d85b85885685385184f84c84a84784584384083e83b83983783483282f82d82b82882682482181f81c81a81881581381180e80c8098078058028007fe7fb7f97f77f47f27ef7ed7eb7e87e67e47e17df7dd7da7d87d67d37d17cf7cc7ca7c87c57c37c17be7bc7ba7b77b57b37b07ae7ac7a97a77a57a27a079e79c79979779579279078e78b78978778578278077e77b77977777477277076e76b76976776476276075e75b75975775575275074e74c74974774574274073e73c73973773573373072e72c72a72772572372171e71c71a71871571371170f70d70a7087067047016ff6fd6fb6f86f66f46f26f06ed6eb6e96e76e56e26e06de6dc6d96d76d56d36d16ce6cc6ca6c86c66c36c16bf6bd6bb6b86b66b46b26b06ae6ab6a96a76a56a36a069e69c69a69869669369168f68d68b68968668468268067e67c67967767567367166f66d66a66866666065864e64463963162761d6136096015f65ec5e25da5d05c65be5b35a95a159758d58357b57156655c55454a54053852e52451a5115074ff4f54eb4e14d94cf4c54bc4b24a84a049648c48447a47046845e45344b44143942f42541d4134093ff3f73ec3e43da3d03c83be3b63ac3a239a39038837e37636b36135934f34533d33332b32131930f3072fd2f32eb2e32d82ce2c62bc2b42aa2a229829028627e27426c26225a25024824023622c22421c2112091ff1f71ed1e51dd1d31cb1c11b91b11a719f19518d18517b17316916115915114713f13712d12511d11510b1030fb0f30eb0e10d90d10c90c10b90af0a709f09708f08707f07706f06705f05704f04704103903102b02301c01600e008004002 >>> (12*i)) % 4096)
    (fun i : ℕ => (0x19933165ecb996b2b654ca59432664ac9191b20e3fc7b8ef1be35c678bf16e2bc5389711e21c3f86f0ce17c2b84707e0dc1781f02e03bff7f2fd5f8be97caf85eebd57a2f35e4bc177aee5d8bad752e95ceb9972ae45c4b85702de5bab716d6d8dafb5b6aed3da5b4767eced9bb33656c9d91b1f62ec4d87b0b606bfd7daf35debad73adf5b6b5d68ac958ab055eab5562ab552aa153aa6548a8d512a153ea794ea9b534a654c29652aa5149a91520a3d4728c515a2743e86d0ba1341681d019fb3ee7ccf79e73c677ced9d339e72ce39bf3766dcd79ab34e68ccd99732663cc39832fe5d4b896d2d2584ae9592aa534a494527a4e49a9312524949091d22a444869052023f47c8f11da3a4728dd1b2354668c918a3045c8b315e2ac5189f13624c4788b10e1fc3d8770de1ac338630b615c2984f08e10c1f8370660bc1582303e06c0b80f01601c017fafedfcbf57e6fc5f73ea7d0f99f13e07bcf71ec3d67a8f49e73cc794f19e23c2780ef1dd3b8768ec9d83ae754ea1d33a4740e79ce39872ce51c938e718e29c3384704e01be37a6f0dd1b8b6f6dada5b3b656c6d7daeb5b6aed55a9b5169ad2da4b47686d059fb3b672cdd9ab3165ecb594b2764ac8d8fb1d636c5d8ab13622c3585b0960ac0d80aff5f6be57baf55e2bbd76ae95ceb9570ade5b8b696b2d45a4b41662ca590b11612c057cae95c2b6564ac1572ac550a99522a053ca714d296528a494728c514a21422825009f13d2784ec9c93826e4d49a1332644c09792e2584ac9512924e498929232444848f91e23a4708d11923045c8a9142264448810f21a42e85509a0f41a82d03a05406804fe9fb3f27d4f99f13de7acf49e73c6784ef9db3b275cea9d139e734e49c738a70cdf9bd3766dcda9b335e6b4d59a934a68cd099d336664cb99332263cc598930e60cc097f2fa5e4bb9752e25bcb696b2ce594b195f2ba56cab9552a653ca694b292514a194127a4ec9c9352664c49792b25249c9192123e46c8c9172264448790d21241c829011fe3f47c8f71ea3c4778ed1d239c728e31be3746d8d71aa34c678cd19631c628c317e2f45d8b716a2cc588ad1562a4528a31422744d89912a24c4888d116224428831021f43d8790ea1cc3886d0d61a4328630c21742d8590aa14c2884d0961242284307e0f41d83706a0cc1782d05209c1282103e0740d0180280480780c01201801801 >>> (11*i)) % 2048)
    (fun i : ℕ => (0xa9fa9ca9aa97a94a92a8fa8ca89a87a84a81a7fa7ca79a76a74a71a6ea6ca69a66a64a61a5ea5ba59a56a53a51a4ea4ba49a46a43a41a3ea3ba39a36a33a31a2ea2ba29a26a23a21a1ea1ba19a16a13a11a0ea0ca09a06a04a019fe9fc9f99f69f49f19ef9ec9e99e79e49e19df9dc9da9d79d49d29cf9cd9ca9c79c59c29bf9bd9ba9b89b59b29b09ad9ab9a89a59a39a099e99b99999699399198e98c98998798498197f97c97a97797597296f96d96a96896596396095e95b95895695395194e94c94994794494293f93c93a93793593293092d92b92892692392191e91c91991791491290f90d90a9089059039008fe8fb8f98f68f48f18ef8ec8ea8e78e58e28e08dd8db8d88d68d38d18ce8cc8c98c78c58c28c08bd8bb8b88b68b38b18ae8ac8a98a78a58a28a089d89b89889689389188f88c88a88788588288087e87b87987687487186f86d86a86886586386085e85c85985785485285084d84b84884684484183f83c83a83883583383082e82c82982782582282081d81b81981681481280f80d80a8088068038017ff7fc7fa7f87f57f37f07ee7ec7e97e77e57e27e07de7db7d97d77d47d27d07cd7cb7c97c67c47c27bf7bd7bb7b87b67b47b17af7ad7aa7a87a67a37a179f79d79a79879679379178f78c78a78878678378177f77c77a77877577377176f76c76a76876576376175f75c75a75875675375174f74d74a74874674374173f73d73a73873673473172f72d72b72872672472271f71d71b71971671471271070e70b7097077057027006fe6fc6f96f76f56f36f16ee6ec6ea6e86e66e36e16df6dd6da6d86d66d46d26cf6cd6cb6c96c76c46c26c06be6bc6b96b76b56b36b16af6ac6aa6a86a66a46a169f69d69b69969769469269068e68c68a68768568368167f67d67a67867667467267066e66b66966766165964f64563a63262861e61460a6025f75ed5e35db5d15c75bf5b45aa5a259858e58457c57256755d55554b54153952f52551b5125085004f64ec4e24da4d04c64bd4b34a94a149748d48547b47146945f45444c44243a43042641e41440a4003f83ed3e53db3d13c93bf3b73ad3a339b39138937f37736c36235a35034633e33432c32231a3103082fe2f42ec2e42d92cf2c72bd2b52ab2a329929128727f27526d26325b25124924123722d22521d21220a2001f81ee1e61de1d41cc1c21ba1b21a81a019618e18617c17416a16215a15214814013812e12611e11610c1040fc0f40ec0e20da0d20ca0c20ba0b00a80a009809008808007807006806005805004804203a03202c02401e01701100b005003 >>> (12*i)) % 4096)
    (fun i : ℕ => (0x199731e5fcbb96f2be55ca794726e4bc9391f21640c7d8f31c636c698c31762cc5589b12622c418730d618c2d84b0860ec1982303604c017f6fddf9beb7cef8defbd77a6f3de5bc377eeedd9baf756e9dcfb9b72ee4dc5b87706dedbbb736dad95b0b5d6b2d45a6b49682cf59cb3565aca592b21632c5588b0d60ac057eaf55e2bb574ae15bab6569acb58eb0d5fab7566abd53aa353ea6d49a8f516a1d3fa7b4ee9bd35a674c696d2ba5349e91d21a3f4768cd16a294428750ca1541a825029fd3f27d4f89e93ca784ee9d53a2734e49c137a6e4d89ad352694ce99932a644c49853025dcb996f2d658caf95b2ae53ca594727e4ec9b93325649c9191f22e44c879072063fc7d8f31de3ac738df1b635c678cb18e30c5d8b51622b4528a113a2544888d1122043e8790e21b4348650ba1642a8510921142083906a0c4168250420740c81101a024027fcff1fd3f67e8fc9f7beb7d2f9df1be17bef75ecbd77aaf4de7bcd796f1de2bc3782ef5ddbb976aecdd8baf756ea5d3ba5742e7dceb9972ee55c9b8f71ae2dc3b85706e05beb7b6f2dd5b93706dcda9b43666c8d81af35c6b0d59aa35269cd31a5348688d09a033c674ce19b332660cb99532864cc919031e638c618b314624c398630a60cc11813005f8be97c2f65e4bc1772ea5d0b99712df5bab6d6bad55a6b4566acb592b1561ac157eaed5cab7566ac557aad552a9d52aa153ea754da9752aa4d47a8d516a2542a835029f53da794ee9cd38a6f4d69a533a654c297d2ea594ae95529a4f49a92d23a454868fd1ea3b4728d519a3145e8ad14a274468850fa1b4308590a21041c83104206408808ff1fc3f47d8fa1f23e07b0f51e83c8788f01dc3b4760eb1d23a0738e51c838c710e01be3786e0db1b43606b8d61aa34c690d119e338668cc194324640c618a310610c11802fc5e8bc1762e45c0b716c2d0598b21602bc570ac1562a8540a714c294518a214227c4f09d1362684c89812c2544a0921222404708d1182284488810e214420831022003f87d0f81ec3c8780ee1d43a0730e41c03786e0d81ac350680ce198320630c41802f85e0b816c2d0590ae1582a8530a41442784e09a12c2504908e118228430841041f83e07a0ec1d03906e0d81a8330640c41782e05a0ac1502904e098128230440800f81e03806c0d01802e0540a0130220400780d81902a04c0800d01401c01802 >>> (11*i)) % 2048)
    631 (by decide +kernel)

end SquareWindow

-- Credit: @para1lel. The certificate machinery is copied from the merged proof
-- proofs/OeisA238902.conjecture_1.R1.H1.R2.H3.lean by @para1lel; the earlier credits inside
-- it are kept as they were. Adapted to H2: new count points, intervals and cover blocks.

namespace SquareRank
open Finset SquareWindow

-- Adapted from the 16-bit column lemma of @Eloitor, parent reduction R2.
theorem octet (L : ℕ) (hl : L < 255) (x : ℕ) :
    (x &&& (((2^8)^L - 1) / (2^8 - 1))) % 255 =
      Nat.count (fun i => x.testBit (8*i) = true) L := by
  induction L generalizing x with
  | zero => simp
  | succ L ih =>
    have step : x &&& (((2^8)^(L+1) - 1) / (2^8 - 1)) =
        2^8 * ((x / 2^8) &&& (((2^8)^L - 1) / (2^8 - 1))) + x%2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [geo_succ (by decide : 2 ≤ (2:ℕ)^8), Nat.testBit_land,
        Nat.testBit_two_pow_mul_add _ (by decide : 1 < 2^8),
        Nat.testBit_two_pow_mul_add _ (show x%2 < 2^8 by omega)]
      split_ifs with h
      · by_cases hi : i = 0
        · subst i
          simp [Nat.testBit_zero]
        · have hz : Nat.testBit 1 i = false := Bool.eq_false_iff.mpr
            (fun ht => hi (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht))
          rw [hz, Bool.and_false]
          rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e, hz]
      · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
    rw [step, Nat.count_succ']
    simp only [Nat.mul_succ, Nat.add_comm (8 * _ : ℕ) 8]
    have h := ih (by omega) (x / 2^8)
    simp only [Nat.testBit_div_two_pow, Nat.add_comm (8 * _ : ℕ) 8] at h
    have hc := Nat.count_le (n := L) (fun i => x.testBit (8 + 8*i) = true)
    simp only [Nat.mul_zero, Nat.testBit_zero, decide_eq_true_iff]
    rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp only [e, ↓reduceIte, zero_ne_one] <;> omega

private def copies (k z : ℕ) := (((2^63)^k - 1) / (2^63-1))*z

private lemma copies_bit {i z k : ℕ} (hz : z < 2^63) (hi : i < 63*k) :
    (copies k z).testBit i = z.testBit (i%63) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    unfold copies
    rw [geo_succ (by decide : 2 ≤ (2:ℕ)^63), Nat.add_mul, Nat.one_mul,
      Nat.mul_assoc, Nat.testBit_two_pow_mul_add _ hz]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]
    · exact (ih (i:=i-63) (by omega)).trans (by rw [show (i-63)%63 = i%63 by omega])

private def weight (v : ℕ) := ((v * 0x200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001) &&& 0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101) % 255

private lemma weight_eq {v : ℕ} (hv : v < 2^63) :
    weight v = Nat.count (fun i => v.testBit i = true) 63 := by
  have ew := octet 63 (by decide) (copies 8 v)
  have e : weight v = (copies 8 v &&& (((2^8)^63-1)/(2^8-1)))%255 := by
    unfold weight copies
    rw [Nat.mul_comm _ v]
    rfl
  rw [e, ew, Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  apply Finset.card_bij (fun i _ => (8*i)%63)
  · intro i hi
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    have hin := Finset.mem_range.mp hi
    rw [copies_bit hv (by omega)] at hi'
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hi'⟩
  · intro i hi j hj e
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    omega
  · intro i hi
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hi
    have e : (8*((8*i)%63))%63 = i := by omega
    refine ⟨(8*i)%63, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,e⟩
    rw [copies_bit hv (by omega),e]
    exact h
private def prefixTable : ℕ := 0x1ea438c2b18e6210a050bd42c063038004200012fa7f8051812a00426408f4f1038006a980220041e9c8cc26081024080227d3540004a00008c18647a651004010004083211f4c0042003a400904201e96ac408906801b2940fd288430006e43a400817a492852006180401220f48501220188a204804de8ef8260102c26419407d1951a0880c22880480fa2b19404144810c4192f445042019219252c001e86c011890cc104110c3d09c100404011011032fa0e480c080080302441f4108a4004800011b201e8082640088044b00243cfdc140d18404a00e0079f4b258a60890822000f3d90100103d18000083e79c490021081409022bcf04082490844142c05f9d8808440212c029271f3a10c09001044a329c1e7220200812a807010abce0e0000b091080900679bbe298260420260000f36949014e081005120be6b28000a9060601440bcd3100000a443980690799f300300120d0224d3f32d84a015008024190de63d2040204492420a23cc4000b0240240080807983c0174012908c3020f2f71100200900409211e5db820f085060810643cb710084042708020907968008c090219040112f2c30542601020434011e56c09010100e2801003cab1483000300b40202f94f4850a00900080641f291000b0224e8a10101e506444d042013500907c9cc4080c0440002005793503014000b5041222f25c9c88098080a19801e4998a02209c22904067c8e8000d026060006c0f9169a03003410280242f21f8481010442064819e422000a8020260a09e3c80c0c042013c004ac078fa8010420020a81720f1e988041c0102021049e3bb8009988250210503c73806040224488029278e0a000870190302099f1b20900020114040055e35040252c40c210092fc65c12206c06200900078c59b42002920184080f17d1045019458224081e2dd82212c0e02220d03c576000002a58042ca178a7c348400099021080f142500060902054084fe2664002990027588067c488260848400801004f88b92008b4004260048f10a16602e000082d017e1f240401040912118c7c3ac040024c050092107870508c0c0224800223f0d19004542840400009e18c266901048100088bc2e0302892238ac2c10785280c1020f81a0540af0940109221000028003e116011d08c200919823c1ec403004250a400667836d302080408082060f0618721480080040053e0a8840930408110400bc1210e00a4350003c20781c2a08200480460100f02d80a6409094308205e03b433011220310968bc02809280086288824177fe0048830414b206c0efecc0012c2040801091dfc00d00b000a20a40a3bf4860102c0202542c077e229186c1104e81540efb008e404b1604000dddf3c0126010280000e03be5140201c41c04441077c3200888400822018bef790102261010208145deda0812059034c0090bbd7a52b0c0840890843f7a588004024205a30d0ef3d9009022424152891de5b02400c00d0108107bc8406104410280cc227789a1480071a1404062ef0308820a100004a801ddf20854a49004880003bbb41b25c0024001031f76ea840400001020013eed41425250808802097dd880101807000418127bae200244a80a099002f754a887224b30ac0002ee968066042c0e120251dd0a08208042b0024543b9e234080e01404240177354010012218804531ee5c4489103424400281dc9c8103215036080c2bb8f551109084080080177189a82882200022060ee240504493410a34a09dc252674040880d01803b80b02880211280801476fa811a820824200292ede741086a1100540843dbb04802842661c88403b72031040a24018640076ddb2408240a184040bedab80ac062408300985db36411100b0004a4143b638400024c2009808676c15002410080e02403ed7540a020312850408ddacc894088e001024283b56006000c0408000d076a780c00a2109004020ed450449429412205205da6a81280000c0918403b4a90004c03241c0804f68e08824c0300024088ed1001240000c0960003da0d060c81064020800bb3e50301a44010090137675811a842831600290ecdb50240180d0040b43d998020219b80690c423b2ed002080240885680765780444010b0104101eca440880b041a80b003d92b2c4120ac06030267b20a51290a4040c08b476380000044824d0204aec64188660884681c205d8a40806006065100943b1162204000201002c0761e20d400440004c521ec2e000304890a019953d83c080800586008880bb04d110004a428098417602804048000dd24400ebf90f2a01102c240103d7d24224110813204c23af6a090880d4894081275e50bc3004410280020ebbd94044008d4858b43d755081024b600da4087ae60030050a0a10422075c6000b0112ac10201aeb7d8445220108041003d6e320421020a2080203ad98180800014280a7475acb9810a0810402040eb4c18c258044801c051d6790a20901051000043acc410800000d3468127592400c840608922091eb1508c3520026208085d60c0524011002a9106fabda5110801548c10077572835204020908a491ead500004820e8020981d595006c842002001803aafd0418446022060107559691b8401040a8200eaa250080488c0a41207d5270056050a421040c3aa100d040840c003040753ca801031000122688ea6c00c8300c0294301dd4b90800145000020063a94c181d0e000218004f52290102840809c154aea35c202258020525051d44b2045804010810203a868003d2866020209175052014046200140000ea01028910a00a0101c5d3e6011a001210800843a7a742202092028200474ee0354080a0450a021e9cd9300480044804901d3820408196282001107a6d0018820c4800242074d48a80404018004270e99d0900630844600841d32083062000208a0603a610080000808101080f4bea2020b4401140758e96c5688102440805909d2b82803140000021143a54860054612500088474a24093454800208021e936110414082a026259d24da001809400310283a465041402210052642f485028500001104e502e8fd000a028500218b91d1de08320100f0000403a3950380140402d8206f46a92440d10208840b8e8c50020002000110383d17aa458000c90221523a2b40b100280084481674500848002400609260e8948088051064001949d10c810001a82108944ba1e00405000239060407436b009c20280a0078be85b442c0e090220218dd094490034c41240d043a0ea21210e01108c88474152901081280200408e81f0160048424411081d027064d012071000843a01054202440118088273fbc208822001a02423e7e908093014282600c1cfb6a1110182c0381b0f9f20000498000188821f3ded844000c0c088648e7ae1405581014224251cf3c420c0c0a028001039e4f04881040080200073c500800605302c51f0e77900000709c0000a05cede40243806464290c39d7831041054101220173a88045881210b00200e745042030008aa4c981ce6c6148340c044848079c9a15310c03809d040738a4100471204249022e7050ac00885224280d5cde808000092a00107839ba4468912004100882f36dc0110d2288441008e6cd0240308924261801cd7ecc1a2942003900039abe400440804018006f3520110402825c20459e6940a2b003000112253cd0ac460080001500c8799e00881108139040127335a083421020421000e66001222380a2400001ccab000488ac420b162f9909110100307002280f31a82020266111044d0e626c045032580600885cc2c4b40804816080083982410102c0280440b6f2fd1092690020300003e5ed5200503008032245cbbe250c89703408000b973d40308461ca10000f2e0024c020600404101e5b50a02102088020805cb560810211044600e4796754014080200c822272c88a02491501509668e57e084b0214002421c9cade060120620010cc2395880c000010830c02072ace151a449384e8300e543080c6918a0448801ca680a342500228010a3949806200210911a000728d9841000610082040e51190a100250004600dca080a4830c43148828393cc1120221020018c47273c808240104842121e4dad1a0091426006001c9968620194680220a8b92ea001180624804000f257b2408a2c9900402ae49d02415008a046c015c91c0518000020091527920a01b40804094a60172390902280e0040a200e4661148008490800a49c8b200288804019080a3913a4610f090200001272202019805881421002e432180a240060402901c84d40720c36000004cf905513094284708a25572002009000008344248e3f50048080100745081c7d40010b034900b52038f6c68940e80204500071e681000a5180d81001e3c08a84413844121041c760286e00a2111b014b8e77620c3460005480271c620c1002108948011e37f09000280a0441041c6ea611024480428112b8d9912344c210a0200171abcb80c0212840c428e3468240110480940003c6764000a02a406009a38cb902908200820088071920258443188485042e313d4832c191604814bc5fa0254890c411892278bac10018ac080050a1716f2006c00604080290e2d200402d0158004997c58403112430a04140278ace00a00c41204d004f152900005122450304be296096440a006039011c50e040800a05021018389f6002108064052e437136c041004a10864020e2610a8830080a015001c4aa4505088030110407892008a018200b02c40f11d5812a90400882000e22d0c68082014006801c4428244000e00c0090388594a000400810c4a0710540032048b8408042e1fc84a1000024a03045c3de01000802654346038788080090a0581106070eb13004902800e4142e1c784c0320090428803c3724e0b80189400802386a8488120000019050f0cfa008080200c83608e193494274940a911011c30088041814c12006c385c510809003185020270b23040262009528030e1554780420434208805c28c081c04c2a219882384d652044080430000470951012a81328584080e11a0002112000040241c226c040144c02801103841d2000a0218908826707c81c080082d000020e0ef9008460140101343c1c240002c9203c1060783490a0d4006a898224706001040820012a4443e0b306800f0440200081c151435104080601900782640cb5004392000107045c986240010408462e07c0222100840108095c0e289290910449141038184160c3a4403022017028d080852608402411e0420082022488040043c070052409901200120f80aa119448316842c66700a0204600001024081e00b0e2c03300ca44909bff16000954090e050237fa30018820000040126fef8180c2090d005320dfd0492c4a0912019009bf7f8a46001c201094477eb80021c23201006216fd0880d801429000398df925020010800164085bf0f094a0060840800077dec10042040a001a42efb7c009031a10200400df649ac2082c20816041bea686068904013a4ac37d006238b44043120c26f96b204280a81561428df1b0002608402004817be2004040410205082237c18081420a442880416f7c81844422081a9080deeb0b201280bc302809bdb5201925001080848b7b320800908031020336f5fc842021524069212deae4008650962141105bd3c0844813a005944237a382020004410000406f442205802025142000de7c002421244002291fbcda024a105024438b43797004300200f2508b0ef2669084500a0a40109de3c198605080213a041bc58a0020022c590490b787602a122429082401ef06d289012800d09111ddfc0401009022648a51bbdc880000181400904f778c5004108120d12026eeb4146a8202018f001ddc50005020480010103bb7aa21c09284200990b76b20c80009498028956ece4a010458284403b2dd8a9806220804d0a007baf4c220240002c002ab75b40008104020804816eb282448826101a6118dd54020c192502c07185ba85061100488100590374d46088020100042466e951004230890a81140dd1c91204801081200d5ba1c0143901080804403740f401c0e0488c06006e79b28980400182c589dce1004020052c400001b9b280050180b01091037334012420024219a416e5f8142a4020d4040c0dcb1984110342c11410bb93e0230a10050500087724c0c80020500050006e45a910021100008090dc81cd08488090702845b8de090434266400008b7184000080501883050ee2b2842031420004400dc4b80603809d200a007b8764c0200dc0203504370b265a04040400d8006e0f29020212a4149421dc0d0b06010120438019b7fe2c610050a180440b6fc202ac00204250a906df0901424051940b002dbd24b08000100200981b790e5200408000089076ef01a80c01242814046dd71190c10a0d12a000db9e144240a00c116041b721c231150c008008036e0a4289a244030e4816db7c008205c00600160db638403000006109141b6b0c920980e4200820f6d1d2b254a0039800856d9a300000400d920508db280205040000344819b63a250810dc036a18036c2e45006003c0940006d7f2917010a10a00402daef0040009922405241b5c703040042a03901036b584401002492422c16d64008d02009080e120dabb004a249598414283b5526530241004011a036a6e0904c801228a020ed4618d42807210880c0da7b9e23502428006903b4d0040090088202410769782b01120402400b66d2781c1260084420030da420020240186018101b471401001802110020f68b4140112061808254ed0f0902402080226402da120004040c48421081b4110000a0e813098b8767d80c0d24900090a006cf481120e5024001000d9de5824083422103209b39c8b030820040241436707348122040914400ecd8820d00010850a531d9a20209302d00411045b328080101c244b081076619011020300a108046cbdca04242c00c24021d96c104a12000494204bb2bc8221084c00b08023654604907041230b8256c9f2808642c91000240d93000864491a091024fb23d43168400438840a36434032110168008600ec800041004400a40503d8f510a0000d0a301019b1d00001303016420983636c299868c340400806c65809004022054a502d8be090229304000b059b15e20450190111a060b62803008184008120106c4b42d1254488223110d8830801022110258395b0e80c200800d0208a27619e4080103049488056c2c8192083820083008d84c05005b0400210241b0804020a4644270998b60b42a089451aa018006c0e8a808000242e9290d80e0503029050c02141b000802000942400c4075fd50208008490020006bf68004811088b4060ad7df1020090000844815afaa4848b400220350c75f1220892440401d0006bdb8094220130e81441d7a7084001a42052400daf348023008494100a0b5e346035006049c00d06bbeb008204781200088d770424206051a049385aebc4011001a3008140b5d484900040202824426ba3c180481c20026429d737890150a078042203ae4f422180284070408b5c600d113410994c4856b822842201d20249100d6f5500d001014610809add082528136010910635b5c102c4046300c4046b648847000208960050d6bc444034200af24981ad54000bb40ca30912035a6451844213a08c0626b438090010134c89101d6790060210908004055acdc0800801004204c43599410200e0248800406b2de0d8000198a08008d64d420266000005c201ac82240805c03021124358cd58a0ac9448180206b10c0048c2b08082200d6140321000080202801ac18a60c2426001240a357f206800404104c0136af7ca81807080680130d5dfc18d021004c02001aba400422d2225980403570d05200a84000a050eadb0049c82024a64183d5a410cc002000903111ab300808943c2020d927561869a5204000800446abcb00208110440204ad56d4020403424c00291aac1804a08446001008b554c248100440010292eaa3a20400000182e0b0d53b054302108826d185aa52e900244214180a0b54645a00201361834046a848800a43501104680d4fb0d4c589080040043a9d8620029020020502353840c000060120a8346a6ac081c211184ac0d0d4c3508624082605a349a961400428004602422352910200c2028901030ea4b8202c04421042308d48a40c4132108220183a8f64802a0c09108c04751b0088502430088030ea2f809841030044a10ad45108602c3842400241a8868429105041114a8b50ca1004900600066806a1322080d491082f480d41400c040100a275911a80a0c010080800184434ff30a2468802091c4069f5d000012801528620d3de10280900c490080ba7a38401244010b0508b4f0940005641880dc3069d88080002400004000d3ad802008116040a201a74483020c3024c042034e5104085812610221169c28806c2128800021bd3768445090810f0008fa6ca41110090062080274d64011c08900001a02e9a6c081201104201640d3410306340908c1d005a66080061184100a07c34c84400020201012003698c808c280c09065402d30a4d02601406020011a5fa8026291080d001074bbc031088352040e0469700082400a248004d0d2d4884512a060224b81a585021c9142028210034ad04401c000b142080695441c9e011a52c9112d2910c004410a0819101a50a88021824008a100b49e5272480a080914f5e93181004222300e0240d257402030081a04019fa4906a5910000402018348ec089044106281802e916880e204010083140d22158003d81060080d1a422812180405032424b480810080846c204a0168fac005002388c2050ad1e640c040201600c041a3b6c41209402648112f472701008001201020268e00a40012c0002a030d1b40704083010220851a34e0004a14211c0008346732f802204900901268c58a1a80182164c110d17a1c8008184065b00fa2d04122900020014467456c19200834090906168a6090288501d282118d13b408d010412428881a25a08182090306309274476281404923014210e886c000410290408042d10390023881001012c5a1ea0442896080a909834394342404018000810686dc2d02a6501800409d0ca0142108888605941a1766128048882508d4342a8091480020908860e84e8200810821080080d0958c001b0024160209a10f407830448240810b41dc098922202003400683580d2064918220310d05b4885008000509049a09e8330050e428002e740f402004800c880284681991404364a82c0210d02200082a2500108085a02e0040208432080983403004000200d014016e800a0030c18a42c1041cff1080044a1428022959fc7062c8020200248433f5900b126404044a0167e390108b0c1882c403cfb604800299284119839f4c480004521008140b3e6c5200203620c1e2067c5c08204282c921289cf7a180d1800088322119ed9401c2804d07010873d6e0608e411004000067a80a082401280801d0cf4300240380402020079e728110b9340083140b3ca008055ac04009405678c9a43496004a001c1cf071401330c9804c1079deb22410010030058433ba4508100804011032e76eb1826901801c0128cecc41a02008000012859d8522060030010848033adf242c86019900c416752500c042600841029ce9640036415200418019d1201002000c2490c2b39f60800e01001108046739c1900912004202c0ce6600004824400140919cbb00210906c14211af392d60881220034d8a0671d0348220d8c6200e0ce288182001084f100039c3600402d04015b404338340b00921428184c166fe8008084008902283cdf206640008000201019bd4230004e806420343376e6091449200108b066e5d18a244080980121cdbb802461102882e0c19b56280c9092148140c3366d422022221804e12e6c52090060009220108cd7f43882224a04198119adc24312d0854800243357a002004100a89003e6a90150c000010264a0cd46800401a41ca1000b9a716264000c0280442734a40500300531028a0668e08404464244811a2cd0c08874001a0f1080999f9891084282100002333c02000480228014a46672930d881008246411ccd4d0a003284286210999866141107015208a8732c6000c409070d10806651a80304403410a66acc9151003c10208132059904802d09800002008331e140b902650802842e6330084202b09208030cc5900006010044308c1989e0012045224c911033107029404836102026e6178900600209000090cc26020a4390040100499834c011800000201527303d460056112006810660001802240142292c0cbf295a460118011020197c60a400180601a044f2f54230580840009044e5e40204425004046013cbbb5028000102d2908b9758410a9000214012832e800c1c209202c000665c900850a0024001401cb8800c045986c02009996f08a240122c499080b2d9d300c00038a0000065ae9048a72680940191cb4a4842141c00450005967a090120c802f000432cc01194a0004803400e591ca14402401003040cb178200400060902803961b20050800402204a32c09480004440908014657b81002069880a0020caeccc0400000070100995c50026200e4081d64b2b40110040f01004650e561104c406200902659cab114a804201804a0919546020a8000070842872a5c6001088132012626544c981010204500029ca7c5a0040300011c00194e2a44510d0a50141032980023018019840a016529f240852188822132ca400200160c10050811946ac00c01488089124b28990180dca121c8c60650900d0001804008028ca0982080900e406409b93f2202420065092858327a868015034024c8a464ecc01020202808c2a0c9cd550b0888b261000b9374882008244052548326b005000240f90944064cf0000430290846400c99300243e2040a0e0819309024084b00222402725d810004442101129464b50184421014c02003c95d00c030852041c209929e03001070908800032517249c1e0602940d1649782002a0a11e01110c92101c8002c26205ac192206010018a5401880b24080a10b0916140c67647701024c0304008418c8e2982800a438a2000191a82040250040204da3231c4810c0a000030b2645d220800143d040160c8ac11284100040030059144482084100311c40722500a004042a019080e4441a0e8230808c0540c877d0891c010056181990ca0203048410229067215c0980401042800406427280501002040146bc8400200613002102049906b8e07002245a040032094048108000a90040e40dc048a50008220500c80f47434400880300578ffc21200112c04900071fc810046c20211100163f35850682004500409c7d780210004e03020138f9606280902814048831efa69882020080d41363d68040203011089120c7a2992c0801f66100058f1f08022004000310871e1525000024400a630e3bb8803000088206209c76c00c43008901448118ebf08000060070ad1071d4600042241500800263a3a018480880c42141c73908a60030684050118e56090b1000200004cb1c8102ac1402d1808416387c005a10018322498c6ff48082400086580158de449302c80425081231b88419404150a4340163691984400400c842e0c6c387611230080402918d660020014a12c0190b1a9a0c9960011000800634d00400461052a4090c68d84022411001023018d0481420014061ac02b19cd182502700004060633308438220201e0001c65990683428828680918c8f080030902460022318ec409124107048026631668040010a0002248c621c80208ad021100418c278d000000d021080b181c46348202430604162fb820d200388442030c5e94a4840809a2088858bb20503211250c8114b1722002474030898002e2dc880008300c588001c5ae110041245c2049198b3c0415110012c29107163d00801400000282462c380834071280041a2c57840814008b01499458ad08022100426524043156c000008c0480504062a9bb44402200040612c54480211928908630198a66040220088008032714a600044c801004a10e28e8092425804e4b302c50ac00004800291005d89fc28209082c1a8410313bf123800601286440e26f1058884680249011c4ce02816200bc221151897a80300c001240092f12c15120c0a061c0a006250528221042cc02631c48d91480b0404050081890120440c2003a0502b11c66c910061000a481623082082238a022c262c450440701090250300188864024200e0042844310dc060800921104684621500010b62212c460ac41956001608c040a00188190300900022038883100000800e42c211204e1f90900051190000428c3e7112234000c52004187b42a4301903090084b0f2a068d8a0010d020061dd92442c6509329100c3a8060022003802c083873880112150562804430e364a004815018140161bf800421000400a0b8c37512465000c015011386cd02303808d17088a30d4d2388a084a00740661a0c002020420421020c338840368801084b205865083000024030850030c782820009419026206188a841011011a04641c302d2a10e081a20c10b85dc450800c4a60810030b8624912080004c022616a4804260a80a00400c2c8104008016400029d857809040022818148030ac5209002075b04012e1501284020a10d45181c28f014152112a240a4384fc802a04c0c000990309c55000e425488802061314950012125020619c251000058108880689384894664800e0300002b08d4421086a0980003061144180a45910281050c218d0002010e0a1180184164800901042020403080807000052689e00160f9b0050820bc182390c1e1c2a00f00d840508183a00a4b0408010b9003070810b40041a2408a0e0d9b000290200c00209c1a898000d0400120009833d204e09362029014306322214aa22010240060bf004408001912f020c171498150280401920382c4043420003271004305574080b000608862260a302124808085812c9c1360a0503846002600b824f424088220030012b0468420922c0b04209560848801040000000350c102082a200194f5a20581dfc230191224880247037402094002b11608460678908802600100480c0c540200928820218078170420080988540c10302ae0c2804902050a42604e38190048a0b00048c08d122261204090500980ff236209901503040301ba7008ae024b00011602ea28005290104d500c04e4cc01024104080878080000600408028844300de081050b14848a446013538004080108a0e9c016000d198400370213800cc008004040721082ffee4810122011004145ff7e110e00d8106c342bfdb05a30801800012417f9f824008a4041a804aff0011088040c082051dfd9a20a0144a802420abfa40460002548c451037f2a28120488204003c2fe202008200062c52c05fbd98044a4220209500bf6d01a40d11680200097ebe03001180a48a044afd4540100c001002403dfa300c90c0508160009bf3800400281902502c17e58811b000012788502fc750b30488602020435f8689c4853000500690befd822001003c00010b7de504000d0813904086fb934490424413004205f6ae9024454b00200c2bec401000c08028101017d798a348c100408c062faac262540a2010f6c45f4b8003004025000012be8f16840000420068197d060d00201800401a46f9dc50a442d282050605f336195035310e00422be521a0628900201e0117c862064111044230202f8d81688264401920505f137044802188e40108be16490874208c4000917c0e8029208200c01446f7e80000a40000c1000def9d380a420048ab450bde0182058a0100603837ba2241c380c81604806f7024491009428048855ed803134000200c50c0bda311062c11322108437b244142981001c194a2f6051c201010e080020deba3204423204800108bd6710012a08508008817ab96c010410b0089822f5305004240110890c45e9fa002061184402001bd3410602c20645200817a4c0c0c01604008050af46b100822070002650de858250280a00020001bd02404950a00e2009c579e2800a008236c08142f38c12a0300001104035e6c18820c240d801401bcc9000c01a4c0006043797a2418802040120c02f2c9610064541a0c0845e50e0004205000203b0bc95082340088400a80b79110040941a44000602f1f0132910403005281de360800821021900483bc608409210d10504899789e6442802c04214202f106183940829240270de174084654a10148323bc1b00a401000a51c001782082250154a5080b82effa3001a24519500815df6b059282010441088bbde01c1622c06001a05779ce0300840e2009242eeff0010101001496405dd9c294201120020078bba5970b580048812b5177200428240412b20c02ee090900a0a020484035dba8301460801040042bb6a08a8039174c0a24976ac805420b420010626ed1c010d4a10c00a2d45d9b030081001808228abb2a9064000818220005763e08422000820b0286ec4c291002014051a205d830115210280203140baf99a4020050c92224575d0032a808460024542eb651214126148800415d650009a80991140088babc058022112e02d80775542014081080890066ea780114149040800065d4988000c0e2812b060ba84800840143806015174ee2208350811101426e9a06018c0a081060215d2d605004108c20c212ba4b192449006064030b74758150019060510022e8b110044a2608850145d0ea80e42141c2405c0ba0b80213021009400017403201a30c806400806e7c8510c280200118005cf39802095180042720b9d8810200a50212a0117396272180c681b30e02e6da041418040204080dcd5f0c88006080010a8b99d0c0200a880460051732201030c5842600226e608138044022a524035cb90152a42204580490b962096600840034484172a80420210851200182e5250689305410424825c9c0288200008064222b92d10896b0044b00807723840461c0804890042e43c2121c044211c0905c801802414000960000b8f6000c112cd062a89971c703003018b4210322e34c4d0046002050a805c63000f4908a4088220b8b7012651080e106091714e0d22100420280a8ae267120c04419a140025c44c250026210064001b87c08003688a403021770d8c009090282001c26e1790280008003190005c2a92c4c40908d81000b8450c20531000b40103706ec000192c10004106e0ae2e00824102418045c0e834222018c48c112b80c0c070608045009016ffe0006200c635a1422dfbc100c806220910945bf080020860809a0000b7d8840420281a8281896f920952a4201000c8c2dee878b0265282018145bd3c9110e0880203648b796110450080e1010056f14282d90c000300502ddf0403d2a0099504905bb53240a1010062c002b75c40001410202611016ea4490404500689800add124204501022882405b9bd910410a0598a001b726000b0810ac9501116e2e82149866c0e001aedc086508020000010235b7c00922048384e81e2b6e51104020880b4124d6dac8b101888638044c2db10052c1a0010090415b5b884e000200060001b6aec6a03320183028076d37434024cc840012c6da2420204840c0080425b3fc891084900201208b672022411a000c0c2016ccc0425003405394982d956022810214814411db235000874a1104108ab63642080215b04050036c500038054086400a2ad86a4000c0010a000205b095800810b004a0418b60489484804008141116bee0404810e523050a2d79d0000d6e100000275aece302800404400200b5cf1c220d11040511036b7e404420a002198606d6c410010286000c0005ad48a4202528cb006c1b59642891801d820b0856b082918b00415480086d5d20011240212d0810dab36082400080308200b55c03604c24024200016aa0240280d2209a41cad4fa0095806283802825a974214052019203088b51f40430025104293016a22200c080000a00406d425402480062041807da7d1010680800404200b4f181080304708300d969c22624ac2881300802d346410120d0824d8345a5fc192866001061210b4af408b2c0036302b496937880401222041008ad23c00081890910c4a45a4080000902240a0102b478400400004800581368de00002040902348c2d1901401008100492205a2d00174c1a80400120b44c19003c340240508d68772104114211830202d0b42488066688900825a0e801101471002f528b40c458910b43600495167f008280402a0a09242cfad48300480284a825d9ed0014a91a29804248b3c90202019080a10209677c447905020240510aceb860003050094102259d12801801d11009040b39581042088c081b207670a8b100d2200004046cde018019042a08824159b530484202240a0000b35f80c807008062418f669c62020480a0408286cd04318028114080016599a0092281320000300b3290a0000282612b0456637090c800485920e8acc2722910c23c804443d97a20d0810500d04100b2e70c02048d2025d24365aa480304004090184acb26508004224000043595f01c0000a0c0094a9b2b001000300200600c16550204180481110052aca6d03802200080809159484b026200012480c0b2825c002f105644a84164dcc81281a84203000ec978040042846005004592a010d0140301824c0b24612a0190080148907646e0118301411008102c8b264280c5082840a6d90c9114234024a4a140b208014400100603020d63fa22411840f0294a02c7b20488000308c045258efa21c016081c02090b1d0008160100c4193016386000704022021044ec6dc181010800242c6058d58a8609020c829600b19b0228032014246b036317045800025112c086c5f0281040840a0848258b84211001889040042b16414a02c0890b0324762a201400186419100a2c510230888742918020589a2245010625880009b1250420102c4020181362332809940026204182c428601500805080a10587f0008670aa4841608b0ed41821c216810028961bb04440004d0020642c34520901e241016080586110d9000b0082b012b0b24bc004893004429561402014008890918622c2481a20a4a048c0420d8410040c522200240a0b07694240800c001400160d92208304e0082950ac16c201060c4920a4815826211ac41100464370b0390102418132800041605c0a20b40202108026c0850d040222c100001580a80048904a9044708b006c204042008a000015ffa415320a014091a06bfb020a06201700c28457eee100044b14502408afce400610984880008d5f830324080695010b02bec5520008400100080d7d41048242010642038af9a0a034000860248535f18e101014224600f06bdec00840c22000140357b8909408100c028000af67000708008085400b5eb94260000093b00c02bd382091d4710843c30579d0002c2498102d200af2c18802a004004080d5e420b201c9a0512d086bc34072c82100100260d77f8a00ca6408200290aef11489080d02c000015dca0c489470812850a2bb4c01004000405106457652089284324e82649aeb500e05c08404022015d5281420834c00a4502ba693008202681d68c057444204810091624012ae7a08c11421220113015cd824022040a2010002b98c50148804281b040572a8256600025889061ae448160012030006b415c6dc0050460821085aab895241820410200020570d80402061042e0010ae10810429809091b2015c000200101e04018002b7dd1000c866901a030d6f30800ca221d300048add70284000cd00028035b982a19148886620006b6ee0101245202d80a456d5a004460090181708ad9d498001800ec0f0115b1aa06008240002050ab608501500415302c0156b9c051010088c20408ad6702000000260500c55abc040a20122029110ab54540044c0328d904156a04352081924006478ad2d14260894082221015a3e6018304453e08482b43503004415a8094a4567e6001a00988268050aced48290e080041900159c082442908220b4026b34018218082889a00056618004c02610840100acb9524422248240c0035954030a000814490142b278298844000040090564a0999625034101040ac838200480c00c0228d58ed04011104c0280202b1ae24309c254b06c00d62b2214810291202009ac480d8204012001120358788010000a8010904ab0c900b0a007224a0625610c1020811098206d1ac110060088004300891580f6428a020c140518eafd2001096811001c8355f2888a021c280a5120abd500ac0d100050120157934132a000049014a6aee52e050000080221455d6814981260c020210ab9f100000080ad4008b5728090900a034091062ae1848040a01520400455bda0134b0090142641ab6a920251002e00825d56b22a0000c20130050aad3700b08a624150a00559e5200280890b045a3ab2a054000080825c00156400d0421d212208406ac4200847010400064155821012842a01883210aaf5060301b0a0006b4155cac41c082080708026ab5a4488400098454805564688000400860c100aabd10a6490002309009555e4050280c02c09402aa88260112e0011222155499048094200322018aa8604002c0c9050100954f42002a04ca3014282a9ac09204201c051842d52e00826b000030054aaa4e830008a1600030c15483a128189634820982a8b44409840511402d2d50e00000968810490b0aa0f060830043c6240015402c139090286008122a7c413004cb1028120054f1ca4401310180b058a9d211471a0010800351538622580d0a40200006a6d8231866e5a20503554cf80c0620004405062a993002005800001990153140202181821d00206a5f41308987208100d0d4b60a4b400024102240a95fc02408201214c11152a30013906805038262a50048380c02908401654989009001000540120a9280102300020908201523f8c0400e430984042a43c72208c271810810547f0211070209024030a8f1498010a016048b8551c0480b004200d18902a34a0a2000140a59200d4620b06243408420661a8b2000810947485488151468201a12e0112410aa24c488020752104400544308d862011d081202a8750423010080c4030d50d08802191820c18202a1680000c2c6119724054253944002010200081a83f44802c089812080d50604e412080010b4102a08830244840c0480b0540a188e244010142049a8048b00050c224190114fea02409896840140829f9d6010204100c0083d3ed60458f2209002002a7ca424800911001c0874f7828180010844802269ec3018448a1691840653cec010490820c82031a78f004a000004b340014f0a0060b52283801d8a9dca660014d1280a00453b12251622c15208100a7510daa0800447098414e80c0540492410010069ccd32250240e898081d3900305011239084299a70e00c02501c2c250974df940400420300a02029bca0915004230c0240d371b9030012b0988242a6d148404088020002014d9303628044108003c29ae8041034008180010535880000825004214aaa6a54c02422da04011074d28e100009046d080029a1d031040830903022d33c01c241090040d091a6698360132420050a094cb22401900011a24c82992d4d01240020000305320601a004c8900c2a0a6305c052208008039034c42816084aa43191042983c1b0c8002818504552ff8a038044a102239ba5ec00a90d00404240114bc00102240410600082975c04090012004402652e6a806050114148440a5bf928020044881001d4b64044d0920c4090b4a9680120c0243401241052c9d099216980460403a580050a2200064441014ae8040d09028400184a959e00007816218100052ad905600060c100448a54e88415290c08102514a7c227518404100c48294ba6008c0b00308403528fc80ba05424089352a50b812002012230300d49fc011035040450400293cc19081084900c0045273b3488b60040a0289a4d4040008210020a18149960e49043091408a0292ec102c20c03018852d2559008440100ac2003a49f190049210650400149248a2a181080a1414292082404b0420040e80523aa009020899823110a4660000103004660b4148b46810200a4081104e91314220a0114900460521f09c0841025824438a42d0a441900a02202cb483b800914400220980a904045104404000009252032048802c000c8030a3fac008618150d0aa0147d308109922244106428f6419045a20e00141151e48a060954282a61c0a3b606842d2012143803474b06408004000ad0068e6464a00840e000a3051c58004260b108c9020a37d402225016c10401146df08029142c498400a8d7d14058446824024051a80094066500468002a34208022494162488114666a40821c29000894a8c8c001010810802202518d9800810a2440a600a30e110c410498214003460140258800912210028bcc0410202189020025174c0122015850c0230a2da0c28408100811b0945980900088e400810a28b01210800049004404d15a9208406020884203a2a852ac210590422005452f651010342660d2228a0c4818420022d0a14513a0010084880049209a269884430302812304544b201278110742005c28920422110200b10840511e50c0200410a00491a22f41cb62310a4089014438c426040840a8062288345100a4202081606d0ff1b90400c05500231a1ed09484020602008d943bea250006402c0188687410280e0301a0401750e04050440100460082a1b5010c08086211200143550b12a0100403844a86682201803249114c050c5a00a4834211a4511a17900a810008842a99342d50400102823038202857a0d0146004200a3650a72812030100842048a142510008100c0100094272ab45088041000d0284aa568080608280800d08e4000a444088094a8a10e480a10081a06c31741f8002a04409278186e83aa008408032312222d06d98d0851120102441a0cb02650b000c070201417a8040a90c0202800682c4281954d0a940c83504e20c0e04181008060a08f140e25109005194340fa0204040a2052520a81c114010a806881030d030a003c21004326100a0531085080d40248003408c0a4200f01041022680e0601446921244ae650119008285220440000a01992441080041170094017880188a6610808827fec440c0c0093522004ff68040a203808000009fe5000240a5a82340533faa080404029430812a7f2100944401218a841cfdc10006c07281002a09faa01431b8060a2400b3f32200c9120006041827e340981962520420914fbe20004601200200609f738c8047897040a20d3ebf00301008040300ae7d4c1a08504248034a04fa201018862218601909f35860c250d802090013e4c670a0410004389027c5c148124c182050524f8380840a18102883019efa43200124049220453dd8022308201501440a7b7d42a918009a94802cf6600402401082065829ec0014b36840625c1d13d54093404000228026a7a760a0090016100464cf4783422129289016209e7e0e20100004136a413ce1c02d042002c0810a79840580d00020450a14f2a601284281c2840029e4500a302119001210f3c6cc27021142408868a78910029009660126944f09a2004060918405089e0644092708021041053bf02500001c8002020677ba211042400294080cef08091040090a814489dd4c00400040001a00d3b9701491020d112044276f0040400004202000cedb128828088000c1399da702004400380648153b362032044060808422763c522418154088a024ebfc8040821204042909d73986042b4149100813ac54248010a9040c90a754809019224090a0124ea200cb26008c0440109d3609004200042501073a5602602484214a446e74641c0c12a03010044ce853a08003095a844c09cf842010409c242400139d80a1a0408b3020042737840100c51d0150824e6798020712845080229cc081041110204212053968a40800f0001040ca729c3435242342848114e4a62448324802010889c85084222282800108138f4000c2912b2c0066271a44904d41622088004e2d000280190902a4099c4d9c0f00043880289938762051210a9300010270b80009405112090314e10a1102640094200929c13440c0c912600294138060020011c0480c0ae6fd8230492449908285cdf1984208042c0425809bd50480260592b4c80137884c100018a60149066ed620904441c0400244dd4300a010820a486629b9881804d00028010c1371821438854201204026df90081822302104014db922000420800430089b69478130001240c14736b00804080a505106066d2c4a04cc80000a8064d9ec002c50228c010409b30802b0800840500d13647a0419c228210150e6c4126083484310d8124d7e83990261a10801029aed88042211b081984135bbc03298042440024e6b310029920420000a0cd60134ac800248060499aaf14201800c88240073544625200e8800b02066a4a408d04c100810444d4220144a48203095229a7308a4189c4440b05134c200201062c0000442696214208021cad06824d236048070180a414819a36004874148a0211013450000a21004061180a6874089420a00890262cd074100c801011860809a02012200245810218933eb221138000300c8ae67904800d40481000944cec685204150108910299c801850b8920643041336f0a2285084400c60266a0200118705101214cccca20600261102004a998c00652808d0c0288132fa4c0104481029c0a265ba7080449222192c24cadb890044210e08448994b4ba045304001f0413272820109104088460264b52089282340500c24c8e920c2028106201089910020904209c4090413206c423244202110a0663cc0100281009420014c750bc249030812206098d9954852a0d0a30281318a82582444100208a262dc0c0114118004c214c554313804c90249010989991080f19801420093113015210926293940e61d00128c0d47809420cc310041031030020603985610880a0c1060800330952a001400b1000a0260f8410900c350002064c18a08405529020040098259042003104904095302f0c001064108200ca602b209490220086212cbfc800122261020c10297ed040944080a0091412fc20014010880d001465f5a0a3440006043e414be288826d0205ca409997b18d22081080b603c32f3da000880840308c025e4b261000c489050064bc14080860985420230977318076401220422492ec742420188615106865d440a09501410842944ba120040114990407c297320044040c1a5481192e4745412020000900025c641804080290098a4cb85890800020054a10396ff4a620411625100592ddb080a1920310140c25b780480820490020834b69d05402010054202396c500c02080860000012d7c2439010882c112025abc1080440701c22044b5102d260310500848896920c041200580160db2d050620ac408062102a59c940002620210b4904b322090440001088012965a94a02200320408432c988124240844da444258ec2000101290040054b191108804200044281962784cc20000062009d2c32085010b02703120658242034201180042064afe80096942b4e4130295e988420089600082412bbb0428892450380982573020a010005810a02cae0520000040896500095b50c0002b4882058012b5080242080123090025676080424b24811800cac70a802c00240224f1957e0c0508806c2221112adf40188106c0128126557e4409008183400024aa9e081c024010c03a095449c0a470950c003452a60414024302002400254992401008600984014a8d09094b1211220410950a420c10281010290f29f6044080e0a102c20653b6590544522011a324a6c88160348202c900894ca0a00142048838089297b886009c080810c0252bc6600a0024140600ca51601504018012048394944082502028658841290a490020086059104a51de1104941100c24064a340010201c08c874219459806500800002401128a0006c08229302048a5105261030b088010204a19a80140300400031094290929010804011841283a0304248027981002503c240012108010030ca02900542240980400093fad001292040a0711727d105081480a44140424f6a499d021120402a0c9e4408200180424020a93bd8360601000507041275e002b0114402140824e8d4230ae045916e40c9c6200488420160218a937e0a030095a040924526dca514009a90608d264d69012024260ac0024c9a59184c91200080411933d0909482000b34901265d22081d28000010824c8b06882094224c4164987a84160193062425092fd08004f010044080d25e3ca420520201280a64b800801c0900100440496b8000802024ac401392cb400012004a926183257a4102900c244810424ac005250411d018812c94f80060a0030280060929510a2010c6c412001250e204c8000e423430a49de00308a0442004904935c208226190404480925d014a04300002400324a6a012210040310a02491e19809024210a600c91bd01640022880a011922900280180a8004a83243a820490605000c80248452188129403004814901094280000404109091f8c9002008c221000b23d6c100198204c2120247752d2c1214980804048e6220281308410234991bcd00436281060001f23560043a41000205a8646740d302400c2058c048c71181251b84200042917e9b0409180401028d22dc0e49002204214d424579029500019242ad048a6c20da82a0110e181913a42ca6000840410572254a413294220c80002446d09207801421982248854800600c0148048890fe052252342c82220121db201c9c008210940a4375001984640042025486780408454082a40d090c14082281040019005216c4020ac1001c9100642a13a050262081c051c84a8049004209180112908904a807219000019920f46a41b00806400b4641a004b0481120450c0c82ce880401280048420904d9322008448530089207a8a4d0142340a048240b220b482048204c11c80da201092400425020900f020844a124001041200800182c52301089223fd5438010120110a00c7f4501489102082f0408fd8880c0924200221111f96a4512448010098023ef440018221010540447d92010a220900082428fa6402b01910004010d1f3349301c00011180aa3e2402014a40a082400c7beb30182540020450a8f6dd0002020822449011ec202199014206050863d480818684070c089047a1c001080384d020428f3600242c0802d020051e54250901809432064a3c64100094458100413c785b0c0256d110081008efb46487008940240d11dd4a40600d824c81c023b64083000130a4ae20476512924d2c081040608eb994044004302600111d5b20498140c1d094063a6c4b00a2a11244402474583c0a000906010c08e7e88002a1880300b051ce0414081a64540802a3980100150061092050472a334209040db220528e40800905054a2610051c622c18048420224202389071002a520001814470b1019260884c881238e04022610950a10b0091be9080c00e2e101014a37925485240043048d1c6e8d0180f02080604208dc34e0034a1080112011b6a401a280832809042369e419420a44102a0046cc48508c13045812018d87194d10a0c89421d91ae24268042000624826358c03888010284100146ac09084264800002008d4e048201903000b8411a8382562d9a0180d02a34ac2001c820f184400c68e1a08c126a41c20c38d07120518200074410d19f1421020649208004233ac240102800040244c670901b02082400254a8cd20b00009d4481421919840020900210800e0232e6060d000351d000246554005ac0b819640a08c970e0900101a0082d51910010000181440022a31ff00102cb708190414636c180c01f010022088c5f01081b80c023018118a22470304c100044a631070e8194010340804461889908004100050a28c2580204490801030431833006008046310000e303419040804c093460c5fea24c0000110201108bf3028804211822180717ca0e02908031229a062f5030092001808504445e460880a00a04034608bba516268016201821517508a040030309904022e6e240834020004c8245c7001d0c480882a4938b7c098800248e62110516d8000c2540408994622d74429004100210a0645a8d002a11704c242008b410a0849b06832208b165c001515485240510a2c782000c4719b004054587201b000d100200a08b02012d62000040a04115ec4212908260c082ca2b9414080032199d2a1456990024200802840008acb840504001896e80315770d118000800212462aba502522102248240454fd002004130c426098a901802309102402241150680078006c1910a8229cc04a800010a06280453420c18904181085328a574f42069102018043148c00050100b201800628f103a0102000d0662451682400928008042e88a208f024204b4942a1114184008110a9022080228066890a0000807c0044f9835020551028d15089e158ac48882240090313a1807000a00082044627100c009216e904250c4d9000449322010204b89a4048c19081aa400871326280824102443d806260c08144a00705104644ba1881420800e8014289668244088908d3201512aaa1200010e4100a422520000520651010010449f00402104016010a089340882743086075b81123e4020009052c0820224504b8004114000445448389562802051000c188f88c0401302c3248c111cfc024a40a4112040a235c2098008080018204467411184552062432088bc482042890290b0431158020290bc0291d4e222602620c014508208444450b4182128508618088795241032c0810081b10d30a13047002008046216c049c204080c0a1044275816010100248143883f5000210422800011106c000500c4900b084a20a462183a610282040c40c02c0064009040420880d400810000c4649470ffe0d010002a0a000421fd64000d0042303005c3f39384242c2412847887d38a4040b0c00400130f8c6240804e51c0c4021ed7038152a018088b043d1a8110049090080808798592043009084a2090f10c1241d84010100c21de4010108a2809a42143b5884481700402400a875e9621200192c051850e99041810d8040181621cf46028080102540a4c3979013645024b00321871d03461801040112510e1e042a08548130028a1c0106340060d810200c378909002041140950986e3048a4098002210130dac8434080a6620854a1b10400090a00289203c35bc242410b0080448986a8156a03002c0042810d3320482164405050821a2b0910a6800a0b480433ca28a2044a8005162866888010010526403450cb4c252118c4603104219200404404011104004320080908102c1000098635106022218004f1890c4a43582004040a102218624c3000c280040564304800501028024216085fe498021206a0190410bdf0c208962e48200ca177010111a06c200602c2e6a0100e080892158a85bd44081080006181930b60090724900000006a16924800d000010a04042cd0000200105c29281858e106c09a0200620830aff860121625000d08215be00813611914100242b0225106200c020130855285822010c42439010a84884000a000c1404e14d81220526040020c14294a00a0872a0064001851bc080022cc050a01f0a1544001400004112e213f8491948400080840c278c98661481090860284df000078086083528109a22a070812840a0442130b00180400c106081c25a801408460880300084ab02c2240512604801093aa812051000510922123f0910200428c0400c2410b108000050864818475814808b04080080108d4242111209000492a11714211d02488028044226a1418418102c0230843e18884180001513050860c806240c0310d422107d0c05920050166404207a0000074818a0212840246280b04c844801107e52012308405011a020f900880608262000a641eb89112c01043c820a83c6420235844842a205076aa800814270090d0a0e9744012444109004141cb820c800f816024208388090016041e06030306f24038000a3420072a0da80a10a806018080541ae825424210882d440834d0e4002000000010b068b4044096c1030852e0cc8200802a420070304193089a0244810e12108316008c441066010045061300222c20600040060bf813041094200a4214178000b030400b4604082e3500006294224880305aa6108b05c302048c20b0c151c08801041012415b7808044bb040200b82a48820681028512011052c006101d00480408a0a29208908230140402413ec240892210864100826f4f4000208224531104beac112082f4298302092c4a0400260b10040c11f1884250028d030a1822d150f080434062a010439c4108162c1c00582082b08080284104501040ff288842340508014081f08ca20619e451320303b40b4419882502044607240a0410c651080a140dd10038a14188204ca81a9004021040080190103420f4a842802490186063c60810c8210802d240c00990605a000035208171812209044e50c01902c02800002010880dca05504231a8614ac084140a0a0800465803400bb81300a404001924350c50240a80824081491140a04450880c8120089e05c0804280c1090018222080f3000e43000c8021d101cb2028940251c0880603560380744081090334062020084782140100080b914022409744000090158834400a2030a140a02740f2c0216410940040469003c200380003088081004904285080e08300e6490090081029004201a2300500802214022c02d90080e432420102a804c808424390800a00d007c0044010020084d0200d7100d12604102a104012a2080161906680b080140e08423480011b470004602400d81028080dffd040b0208542824403ff318020007049096587fd68144122400210b88ff8e040d0064510080a1fee84519820591044223fd4811020541000d0b07f9c00a143083410020cff1c89300420225b0021fdfc0c08484421990743fb708094214902824517f5e02210c2890520810fea007129424a0280261fcfc682c60421215802bf968080260a0404020a7f2290a001800482c014fe2b8720914440820509fc10009d0c0150128c1bf79829006289022c4327ee204c200a018008254fdaa080400c226001049fb280010843202106623f5e81502800051010187eb20326029010816040fd4802413c2050a0c0a1fa522b80c0c118010a63f4120118000050290907e77490542811201980efcca0850202021400029f96d160080501004081bf27aa0a0050803864c17e3e84080f2400a62000fc60445000708400c341f88a20b1028090080e0bf09d18c2100905812417e02180049a106c10090fbe6882b000004990a41f79640a5200503902433eea22412420007210837dc50502048d00241246fb6c48242900c2400a05f6a01200201521194013ecd88c62402288020c87d8c82080004042048c0fb052249110280a01025f5cd051070a520428803eb1800286149802c0507d550881098092808044fa908024001421d01601f4ec2b0cd2826012244be938105c142b00860907d175680010502040008fa194800340084414281f3fc6104241170cc004be77018002120044a3087ce201c0140c484202d0f9a62c601096802841c9f30420080607c2c28013e595205a7480942603b7c9b0109029480260892f91889222510f2118009f1e8401028020810e003e3809004c2305c000407c6384230910a8342858f8a10245144a01400181f1090800503003010133e1b20920005200211807c2bd400010872c40340f83700061cae42808009f02c242008c058060213dff03444b12a03445097bea82252121c0000084f7ba421224803302c201ef3818b168104000a823ddfa9080059109082427bb0998020314a801040f7420104080280a90041ee5e220030448280201bdc54051a24c901634207b77460264008c620180f6d00000200814d80101ed7d12004004014a600bda98b500909208254897b418e44420000000010f670a034a02442208909eca3011154c188030213d8b8093a018004481407b0a1189000020308000f602c100009800120441ebdd2429400429100b0bd738106c002940002487adb0441210100669004f59d2201001c20230805eb0449284082c008802bd59c00c014a009c01207aa683222c9504412000f52c01200102c4324c01ea253408a24442462123d3bd0118a44100230087a690281100138031846f4b445120808e0201021e93558b094220a51225bd1b91040c00015270a07a2900404a0004034208f43ee070910800e21429e8352408b4513a054053cfc820206510420130079ed8000460114509800f3c20942018840c1902de7443825d020d8012203ce0280b80160822050879b1924410280830b082f3420a1904d020201001e6545c8104c110850a0bcc208070908044c254179740a02312460c02090f2ca2c40118080b000c1e56002249a0291840133ca402402b408804a080793b048132a934029040f254680705d842300161e45e001440a360080003c8658d0600d219084a078f90c40002000b60a42f1d80020300411200101e39001094644234b4a03c6929900031244210d078c204a225808090aa08f16449603804004b8285e2840c004846a0000213c4b1248c8228d2260027884562520048030f804f0e40400041810010261e1a670b8005002980f0bc2b0190200000003100784f8300090062003040f08908400010a4394201e0df40351c0000060833c1410840a0001042010781f4200008528451000f028a12204506240120de012012064110300c46bbfa08c0881800c2d20977e400281090d4a04080efafe06588208242142ddf0c4a9180202b418023bd9c008c4451900020277a60c23670042d10206ef27000280b0408012a5de18000100404095215bbbd08074042adb005827767c6c8012802002900eeb2220b804026481905dd2460900481c0d00843b9d8093244380141000772e9840011140120084ee44020088e210120441dc5b6000880082844403b85608081018072912176fa0008400018470304edde042a048850900701db860904901041892273b685840a109000860c976c00900100008204008ed7286542526c190d921da8800807204b0048843b4aca4062250c0400a0768618a0000964c1024aeced8212b50047c00201d995142c1014100f4a53b29000809342898010a764490a4090088b0311aec644800900c02218a41d8960910041330100403b0ca006051190a0822376094024082064818084ebf82347000431804081d7b820308a2401408833af060c1066c11b2141275cb01c1122122000246eb7a2131281084088065d6b90080cc104a0a461bacec0840524000880887592110a091024234818eb04e009382601500081d5cd41101061ab488163ab04850004d1048014275528c0b648810a01300ea8340620104000ad689d4c40300c0001101220ba93a04408100c38000b751a00810c25cac00812ea1565128050112200c1d3e8200424420244a543a7600046e5b10a8244074da00200c8d40022250e99b804c008600110e81d2fd4008a84009504813a588009052200c4d40874a3004074b98a204200e9268408255832090421d20c0010a0244293e26ba3883004c2020122058746488624004081220c8e8ac6050b02000500901d1280411106401454133a1d8b506600806e9200742980060d0044341040e8380200888244019645d0380a201ac20100215b9ffb30783222914021873eb00a508205a142880e7b84c021040210841a1cf3e10054883125c0a239ded08d0058340c214073ac4a6408200400020ce740004c01a011000d01ce5502040a069082e1039c33214250818b400b073740402641092444080e6ce80010c0202a00049cd7540a018356a93823b9a35200280401083020733b044d023400006b18e6568600082040a24c01cc7e6c18c62012000243987c19a00343c20525072fc40a1291080052242e5da0802081020090685cb89220c80301001450b96a28004a02140a021172c78601202588f04086e56a021a04ac800880a1ca9c3999000240dc084394b0084445200381420728910a045150a411080e4f50a4218c080000249c9b6649530014844480392e20800c0e10904081724f07cb522090049390e474200421403290824dc8af0820400301c1023390ed1006101085010097210042001b480a722c0e3fe8400840040808189c7d74401260408058b138f2431140208900808071d8102021002484100ae39a484404224650c40dc6f010080a00400821038da094400443128424071a6c24000201ac08800e3350311049c14205861c622349c4282d08da3038b8c000000290403120716808e41da102022048e2af0202912454180801c524722818030084201b89d22c4224e1000f11071280100202910249212e236a100209884a01c0dc42d03b0040428c3441387d0a94883a0c80402070ea85011200240009c8e1bae441054813604081c3326008003101030813860091380080c24032270b19120208890448802e1470b02280600504041c2592220128019104b438431302c3221c24008070761621040002d4580ae0cd0510a4a0840011a1c15c1c280041e0948423823988120108400954270390280501128901210e05882288004200209c9c07d1021a245408480138082080a10b881654816ffe084134808c610282dfdc24020480f008126dbf7803800c22085204237e880444414208880016fc6054003a0003023d0df6ea028a00000128425beac4018e4c1880308237cda1080660290a11926f8a8806041032108042defb804400342603d0c9bdad1000c0404818270b7ae8a0a0924340445506f4c80410408c2108004de82024890708601c081bcca09852c12608c082b78fa0002001005c30286f1408861818405390c0de0608258050052b0609bbce122d000482c00003773e251002a80d4a0996ed30ac0141084218004dd8c4128004232711909bad501a424040891605375280820102009834806e9a192101b010022040dd1a8471806400405801b9fe00092421a109c0437384a814010014001a26e63900e4a0080c4220adca60126189c26081061b909082150824086470371911458b40919a00006e21d46c1108c0069084dc1c01400048800ada41b8040d840813c00800036fad0030052a0e021636de310e2600504413000dbaa0021804200014009b7344208be0518c0a0036de4054014c1026a1106dac0140721c14239280db348c0900807030090db62d482400802909a00b6be8106611a090200116d6f84485934e0324012dab70604806492509009b52d2110b0603802015369d8a83066c854010226d2941a0008856408248da348a32142040808029b4302c0c08002087204b67f0002c8000d0406986cf182201801c0605006d9c7641a0000206900a1b35400114812d010082b66460144418242890006cba406624082001021cd95828698910d1000c01b27312a000644800091b646d2102060080630a96c7d4603248118009100d8de0c37040814911805b17810846821614002036288182842508c826d96c3d100048a0d4140800d863043029424000118db0884400a4d10040482360a810a8264086080606c0751200a8104211900d7f209109838060b0041afa836055060b18861135eb2802c830801066806bc700a43804da00400ad7706240a04895211a85ae944c014c520240810b5cb09042443903013226b85c020401006c16080d6f125611006a0224e81ad96220112260040802b5ac10888c020190d19a6b4644430689a20240c0d66a20000850c6e00609ac9c40104c012b80662b58b1204880325c050406b0704680a1448804982d5eee0009d0041124881aba0080194841248803356d4208c441a80612526ac850010e906231000ad570c00405a061094089aaa4240c103408860d1354cb1010a02242843806a8a402511004a602810d4f8480804c007428045a9b830b024c1b0110a6352da1182311001002226a4ec040518000415084d4828901814030290809a8cc040428069080cc2351280090c0e910284216a164042208580068900d412400f0d4a02118121a7e34010c0020bd9221b4f29112c0302000508169d88b44092060a528d2d3874024014000024521a6e04990b2141204c0034d409c382050002814269994c07600880a18004d3140a10a416070040e1a5e916098092001040434b6ab08834418162193695816e0020010a2980cd290684020a800021181a4f0050c4001d0180f03496d0002801b4700001692002804420445140d8d22280020052b0210889a41000012a2241020c0347ca285006c1124053a68e6430040840042ca80d1b20d120c4a40208701a325020490056800a20345e01940d002858022068ae0160081038044218d14300282802c0128085a2514418609193030043441c0c800383164904068731029029184c08144d0c7c90008bc04401605a148320110009102081b42302024304259a604068369088040402d69804d04c200a000033225221a064090908010040844340798844a00004020416804c1045c102a005288cfe602408042610a06019f9c22b5a400118684133eaa09888018904003a67c6050a54341a201042cf6a440e2012400019099ea0131488a5029882233cb498601000d48021867871925100480122888cef00404290002b241059dac0899606000080a233af4b104411012e8120674ddd0129890021080ace768900000c459202059cb837001822b00f0c4338d98414124a8942040670b448811001a30a912cdf5060b1418252080619ba440a00a820298080336ec91c25131080814266cb410440890810820ccd7c246c01c0702a41c99aa90038340091026d0334d3094ac4200100401668c4c0816103025c956ccee410a288214b802459998488088020841023332d5ac4002808084228664b8000011064a20052cc7e061c04088000100198d8278802942b0240633124103005c00481312661584824e000401384ccc0a414281062188400597dc0f048070510c000b2f4214442103520600365d8122806244832d180cb8c495184803622000596d8790404c210040c4b2d36181004b201c04626595090210040a425208cb11202890308008028195f1448986410050801b2b60045220780806130655d4e03140502040214ca9c4809014880d0194594f90000a0010012a06329a1810602421d8840965230a2c080010050080ca328640302c40c081099429099086700005404327da892060c2040c32064eb1120630810048848c9ba0822b5120002428593391904105428800203260900ac2000812410264b510c5100c00e60112c94a6000009c8301c3259256502c2880800d8743241809c2700300001296475400044b06a122080c8ce8122084405094101916a26a0160792d4400b2229248080d00400002643b40c2203000041b14c85a0405010a04a88905907c18801014401a0273208809640380c8282406402122d523408040108c7e5a2000008814240898f9a048054802b0783131ea20d0c4419920c04063c304a4291940210004c76b00600c04414102a18ea103048a30c00008031ce08094a2410800289638e0400170012a07018c700284aa40002010b018dcc11100441304521031b35009690aa00c020363551124203564108010c68d0c480920841248018ce0602520019910250319490c8000818923031631a0088048502621180c61a40002c482289010d8bfe08003c91400a8433177801248380802e22062e107014a84c0040208c5a72065044050100d018b156e00f4300105c113158a180e240a424c09062a00000290922810304c529404025ae444294218a0401208af000104c13139ab000110a00c230862654008112908502112c4ae2809149036010325891a09986c00c2598363118500861401018a5086221028418012c138000c42805448980510a01418816428190034240250b0fa82c980020102213061e808401000a20042d6c3b60122280084011261873c01042081220064030e28110002c0052a02961b8914708045493024ac3488064000c52000401866801080411114982230c6ca420410b06002e0617d50ad2700a4311800c2d5002200140008048185881008026280930e030aa31000004018c0012614ad209190150661880c26e270a302035411001849c20040211e0080a0308e4882441a24481048610c4102200906101058c1feac0a09f68512068183a6401c22445182a40b06b829409221004101a60c90bc02411b0628240c16e690408083220100182ad181434a06810202304dc100681a0d822049608a18084004a0100000c10442240000c260c0a181d7470804041a43080303283c1220c282203806055002d4e900020914cc08800001502044386a180dc1001c8a0119200030158908407608a00493601a04442e014092700cc0134a5090600429d0e17fd6018564c10000006aff3c0020b08b028a0695fd6408604a042002290bf92240208d255310c897ed8502800648114e122fd300442d6811b014885f940880060020465050bf1020342c48c000920d7de20120283242412052fb48040a4050008a4085f5e1824093054254390be9644018048929000217cfd2280020002484a02f9a0ad90010082850205f26040168988284ba00be2a426021184088d6097c110728007640810102f7aa8094120009203495ee684201c0c80848910bdaf05002000856808817b2e103802d0008c050af5e600706418410a4005ead01a4002400813050bd43884b0052a00006417a4a44010c0213026502f41c204af0018c041085e7301801280ba030090bccac40a2c0022188d0d794c02102c9020d20422f228204c01f04c8a2815e339742100024200940bc4a22488122904059a1785028904601b80c0b02f01c2086240144040a05df685a86000c0548808bbcd0234881020d2d62977480d008846308a0042ee2104c0002201043905db8408003210020a884bb5909189484870911217664108904c062518202ec5200a0a42004491005d7e026231002080b080bae2210100000490098175a16610200150120c2aeac00958c20196440295d464848400038029810ba726024048020810c2574b3008020300ac8625ae8dd310441d20c066c85d060240020050906810b9f78044850453220c0973a86101409001460852e6e01830021944881025cce100d410002712242b97e803280182208908572c52401521490800412e51a20680622092244a5c9204412d09c8821006b9024a1080480528c88571c601952080d0990102e3098816010a01484025c53c80400004c1120d0b88d0408905020a20c4970de0011026503d0092ae13100101429922e4025c16420102a194070b00b80c2531081060f817456fc6432010020a028012df280966528040800805bd8000800148c2100c8b79b04102400814280256f0400182215a90a0302dd94a904265a006d1d25b9b192a229074319044b70d8a661022025814416dd0390d4080d8010002db311020a54342a26805b54c06103004800491eb689485200c4002010056ce26018029022582002d953912041000a0a1225b1b8b605c1c28403000b613004990a4540a02496be1168000001a804d0ad756018244480d0c1005adb070200391a404202b598a915018800210d416af2190440b24009841ad55c952c801000854415a9b8305018004040a00b5204408b448114280016a0a4009807422488a02d3961404039286411c25a5f8584001812800102b4a6c026282a031a46016904052898c200040942d19b90443248c0024915a215484042010122012b4290a02004406005a41681e3101685010842602cfbd9102402044c106259e7924009214202801cb3b0aa68090604080b89671800200a0040404c22cdeb04129010074412b59ab0a0142000c45c082b33a40292810240914016640018004022298443acc108c24902010a7200597318411280b00140c0b2cb0205306c4002852165560788808091000142ca40083a64801008120593b0405698082b00800b25a40329106408250296475090cd840a009424ac85800581242580041158fe002800259052e806b1dc04000010924ac9016388600840408284840ac6b310d430814bc022858c288a04c102a12c210b1622166085011204201628e308cba005004c03ac482014020909f0200158824800043c18420884b0e80802040872108d01619c5824188243524242c2a98022902084a121058470108109048062300b076041180420060440160c64c01426502020b42c1060104018142202a0581340000489a2843300b00b08121980239080e55fcc0924d800800d0902bf2b0044b303018408057d654c439080a008910af8a2100005c81239a015eda35090a8340c4294abd0c118444b101c044b578e02a610800c40c010af0201020806010901415ddd520010049812003abb490410a040044158a575b0d4106209a04c200ae96c9192892108182455ce303a0142540522202b93cad0051a2810801057170c20000070202810ae1a4200240c811058a95bfb2001d0008a02c302b77c040202c1404120256e3010528892480820cada903501024211354c15b08020400123104605ab5a810b48309810601056a6100501090866000aad320d4a24b4056202815a18540402c070198742b3a68940208a4e82009566209c6008020c23214aca4a90198a29520080959000080040019000922b1c4280020800a044a0562d0008021404208216ac44ac2821c0c088024d5843028420842250402ab0088800434081a30e055f204275810a4022280abc48030314450009c0d5749240810200a400002ae4a9c9a445212c031055b4c5040218a234900aab450100b10a40510429564c0525809088062652ac103060914a9220780557010c0222502821882aac264091438006103e55538402864100088a222aa099140e012040922855311240010004438008aa4e0a0480b6d4900009545e1695300483828102a82f01c812208c6203054f30400440914260114a9cc0d0529428419810153550100281708100662a6390460100288aa0c854b8064109a01c06015aa94c20380106c1400081526b04893400100b8102a45e040c400b4020010547fc003231870100a04a8df42248c1807085285517128204224a8144d1aa2489450274012c0608543810651220c0009114a85221020428104a8901507245100001e0180c4aa06901d010ab004b20353fb90640404009000c0a7e0a82a00b2219243014f780408904000c4042a9e9c000a9250086101353c4044b308800411904a76ac43a050a142010214e940a308403019082429cb92426000211a444953878c0b5080ac264008a6ea840c8c4c007205854d8d03810291120180629aa0b524409b0204052534201090109a6242100a6684a4010a6251104214c90140d48a02082484a98a1840801288a00310530700483a0400c4e000a5f42a030448322109e14ba02c810a430010a16a96b880c0c021418904052ca124424890cd10200a575026a01c0243002414aae44b80204c090400a94e22100d008082c181528e0e0a3201120441c2a4fa892124400410086549bc083488850203604a92f92840509295024e9524b002d1800689303c8a472020905068020090d48b02300a6900044402290fc840020408000120521751044510d4202108a40e0a74a00061c2404947d826004012399800028f4a80d81129582051051d78200242048c06910a3922048b000b403402146ec08980042420c092a8d6900302088404826251a08100183c00c04040a328a60010a420a30d014613400580020102201a8bc0210064088344001516c448114803c265884a2b2242028c206c910294521520090a02109840289d5984402f00800081512b064e02a440814bd0a22ea2490428404204254420201874018242000287e0208c0103c28103250ed480160010220010ea1c24004351c030884494345020918603004600286202004060208a429250b780c9010190064114a1500910940c10090881426c68a16090d0100c02845808002418410112850809a06002c0050c0c0a0e3214418e240800009418d20210441c904cc32828809186098900449850414a0b160104020100a068081804422461812540941b0008262148805a80ad04240240940042050090e4400a04c3040029ff7c2318868921055253f94200150a5130c40127eb08186260050001b04fc850836d8894d100069f66c2268138244882413e84242d0204811008527c9b90b092430ac01104f80002404281a02990e9ee025510070214382813d7c20090692b04087627a6809348590080a3404f3dd82028244e10004c9e5825021100903100c13c7c001030204012000278c4244a0498186b11a4f030388321ca0444a949dde80000c10941888613b8a4a8418320100840a7698000a02e008040f04ec79521100028152a909d6d2008384080c098293a9c221890202808402274dc2194201340c40404e8c042a2a11644010449cf8092201986110128939b001259062001c2d0a72d8300c000983e00494e4c80a10f0000f290909c76265010802120c12538b2291400821008852270f28852003148894004e0f42241514281000c89c00092c80a45113028137bf06110062528440126efc0418400017680024dd207400421880310029b8a201c20422281940936d810a068a44b0ae26a6d0400008300c4066204d94984642a450050a189b02405ca0008280408d35cc05108030284500226b382084245192a83024d5604000700662438009a9348628c980390020934dc2020c29010092f4269381470060850826014d18122928019a0000089a17481024549701880133e8012d644020002002677d88f2718200c34424cd94022452c000202509998a521800604024c8132f734140a4400402012657928d0400005001b04ca20e8a74281240c942991a640f20d082e0182531e5489004350880c43263401822920019230084c5a050041009085488a9898246138685040042130f12d091081110e80326150291c4488060d3004c1941a90e1124a000009814480214204081542d2fec0f204020819003025f71a0009028022404a4be1902d0a080800718097a4060900a0926241e52f0070b8008222c5802a5d720034011101406414ba1408069810491008c972583488840413a02412e0416180421100409025bab05808260100c0214b67400a1214ac40901096b080060508a25005492d2540300c210803a05259d001004240090d0894b2e8c020b205811220a963a2240014c126080092c4108800014080c0202583c843042c1c4c13404af4082d4480c201824695c64862a8a0049244012b4c1108085058110852562b000c144991c23034ab2c2410a0442a04800954842520000930989012a5830a40090a200094a54401912441a09415294a7512025881444042c094cc8a200052a1384a412954242000001056082a5250014a30000a045294a3c0c804210000310009466c41c085024a0820128920900209029c0067250a480029130050c4194a04070c08109884005a93e802212808030250a1279d4880a670a90181024ea8302e6400800504249c79d002308c6802204936c8b0008844418002126a82c04d0a0210e401a4cc880e0850a53021c3498610cc33008214480c92eb4509900403421b21258e0c040650824486024aa219c2908102892404943122474294401d214925f2625088080104809248520380601c0862002489d004880409206429490400c1062020259b0291e8e12021c88030904d238a1204b410005924424690292201701c2a48048c1012042246014081891690059242403028d05228f629950901202c062447e05282218806c100487f452005103230200090e58a562480005ac0c1217c10000800098c0b0242a80484822a50805c84845420d000c9a46311490654e0200800720caa12086190d620200c0090a408a0040c0020800741480648c200b12442d0908fe92f068010448900411f92109908429304a1123e94098800d0084b00847c4460020b9006108808f6c44020918c0a003611e9c5020ec0102da064a3ca18000820000264b047890a004880d49161408ef22620310811821d011da4010002f1090089423ae20800001906602e0474f99876108021538088e7700202000028854451cc12821908260820a0a3900103c310108a0652470f04241024022401008e0a295030c4106200451bd4410c0001a2440e223738903051290cc320046d643e22d19088120948d8320288930240147811ac2062026200812040a351a00c206900c4418a46930101140c1c4001828d0cc91a08009248004919dd0904208022cb000233502008505005064a9465b140302102c024a8a8c96042008081352c00918fa019102302045c85231681992024b1021060461d84800819c034114c8c180a10a1202050800d17fc22018002810027122f98102ca720180049b45e1d40012010822108a8ba7090b041030088961170c64314201909103022d9e906030a0044114945a200c430006e42a21c8b20000280c054a20189160d500d02260384410a2b90040220c016645804564470b30910c0018908aa4a1150c0242980201150c48a058214208060a29a08924507080210c14524160c1810509000488a2c00280c4680800129142b64081405204d005227cc3c006542c28001244e80d024f811420800089b20a20018843091085132c2a200a624803451225d100b00702d04228344a9c28013080214481e8930044b000c102b40e5121c540020910085080a23dc804410014100420447101c040050441205088cb2c62009090814e01115004b98a018b04a90a2204080842008f0309244310142028d24015a90884024020810c001160910514a0010214883446a2019104a01d0542144943f1092a00102401639087c4e4349006006008090f4c4b00e0e4004c8b021e081c22211254002d243b01481210104c002028749c0649018024b16210e440a0408643899415a1bf3a010000118006104373062c00211070c09086c8424aa020800013250d5a080528c2c2d001621a24019250284f0052843324004000028c19048864f23089140040204410c6920300440c012a51a18502110b058050600942fb0902340924070a4085d64415218ac0710a610b5e13900c0043894042163c10644000050606842ba84031a84081709c0855024442024d2b010210a62280840148049085214542510248254c9222427700012488d004000084dc0134042440d190a90975040802808802444212912478010108841404244168125214aa260048462030010e833481bc508740938284140008802108a015641000502709420141a248382410e20883de000019042081460107944029844549840c020eaf200ad008130d42841c246c050b030219a12835c043908ca7009020506750194dc804a4022020c61006c00c2c808091417d002a531480916a8082d6a0701920026040850571680010102a4941020a761c1802ca00a8190413c8501200104311044825f8824089a03021405047d210c82c058940642086834001422006000341029481010082b6000c81e66e4a2460012b1141037e65940c400088084206800806048b080822340c203a05409441242508162080190a071890d49027c22209421c244a01a0470011a0220820d01240810648268d9006518680d8210908ca4618010101750190e8934101804202609c0003109180060403f8226402000070b0280624059a40210400505008e048860009000404200cc0400470a0608020400d44082a000285a04a7ffc824020a04490942cffb81a0c5a2401820201fef81038240859223c83fcd52e000215aa040147f790603846824099a40fea614810c92320c2621fcb280b0051209034013f8750404c94029320047eee204591d230a04748fd8a203000039000c531faa700d814111a205813f410b0026140a2019847e62840c209090981804fc8a102044342343c001f8918442c060c0004603f040808110010a041527df0801d100c0090c104fba8220856002800c321f6e4000405c150082e03ecec401200996602a007d7d8810091066821628fab11d20580471142341f4c3b0c0020a52a441a3e8402801a09d07018867ce426091410a5208060f988700c24c242190201f2910040c0a209420493e4480221414425002087c6e00001100819a0400f8ba4600846252104811f0f20402e22104050b13e0e430846002800d1907bfe882820409608920cf7be102020112a102469ef051806423200252283dcf0a444880f00621487b7cc64c11040222c800f6bb4900060000064001ed22382c200986a01303d92008a0508605530007b090000acb020508048f5d903205252908d2911eb12206410001ae44023d531489290c0840f0827a82634080309020d120f4c400092a0132880c49e915007010a9058a3223d0f004451910093824479fe0608002220a04980f3ce00809e0080446039e724284004300a045213cd64a4320359200d10279860528280814601508f2d100a0103469d08051e5188c2cc29244020893c91820a41208c014b0a79010600854a01521820f1c02190b25408484201e3048134420082403203c52c5a808096060830478808104309c2009c420f0c005011a8288000811e12120a8a10300462183c1400412c0490561010780c4002848023294084efe030004841028c0529df510084100144ca6003bdd012068882080508077a32e430000a1004880ef0d7294220019160019dd8a20121430900748b3b9f40ca7204a8208900771c0d3e084860018408edf509908cb700d02001db5808420112d0056003b5e87210890441422c0769a00410408d2008108ed0a4010d02031440801d9aa01be014200291823b24592c400952a0014c76224144382800430480ec0d22010042c09b0019d7a08090004110006913ae9020c04205050900e75b704510008240281c4eb3650094a1022488861d5e58124901803030423aac88443da0004120887539aa04812411300208ea3220b5220150402009d3ef200216900c425183a6b00094088a260c19274b60006005852180900e93e5120549600c80649d1e4344a812289210b03a291d05021440a0600874344000392a81220000e83808090440a002c851d00e2406401b004808039f3d92662004041884473c283608d0c009a000ce74009081a42810c0311ce0820049308028454a39b21221180100c0e10273482341203884625144e64665844c0220048601cc091042a429080b0003973024425042c10101c72c9a021892060014088e5540630a045cb406109ca1309c006a0106918239300c8350290c201190723e48280002c2589b00e43c0a1050800b022041c8190c2010c2800442938f598400800a423429271cac424882001424420e35c4e9100901209c121c63201062100140411238bac8004180b224034871550a0604a200098264e26800049840d0150201c4738410046050c478a387bc66c13081282810270d1620a804c06011880e1600125061002148c49c24e8824c13100082413839c080218000928244705800271190000144c8e07902098204c0000001c0aa01c06611130b00a38034e4b04b00a2519106fdc6112011240908f40df740290c81040896409be75210400e2040928937be000b4010b81208486f6182142c04918081a0de7c6580408128040851bc8a0430451244640c23780180607008425ab086edc4034003a21819400dd7d01000052d0822001baa1208c100a0366441374312a518048a50500a6e636440000800430280dc9a3c80001320558021b8b60814f1904a4202a3702002421950600c0586de682001862e4330800db8c043408248a528009b6a008827081990801836c5060170881a0308c66d660031095284a81d04da851314a48540834029b471810e0042502f011367d106b1020080160426cdf8645802453620428d96c0289808109000901b2802c1c448250a020036414c2a0f00428188006c624876b010408096a4d8752200920610826501b072a0640440c90638135fc00001c08086499846bdd600820e8a3409240d772241164021091a401ae659892702a428032135b7d20415a0220260846b4c0e4181c054100500d65d143104620904c509ac2a0480604014205a0357843c84008a60012106ad22011040020d00844d5794b20c41421908231aa5c0442d0108501600353d934202a448b409006a57a620844600929008d4686081d01123018011a85ab08a0241404107234fa0481281040c5a00269d80110a41624405268d36c2024125411020209a67210e82660c1c218034bb5041002c481470066956285820b0062201c4d26839094c9250490221a43800c284a00542100347b0a2208140a91809468d7024209c004910088d17654289200c8020831a26d281804218244438343c0c01208c90455040685a803e040040190140d08108341400201a0019a09d29440042488921834021121038424b62a5067dc4051080203000d04cf8b2c0010208301c2019ea09000011b42400d033c71c03008984602046676e0210009a614ad200ce9d002102a0891100499cd01008014a8342680338c44600b248884098266f742400498304903a0cda8089926c312d108019ab8890661020c0250033498a004d052a126240666f830090a055020800cca55000902381c06c2198c105182620170c0993305494016150003034065eced02088a30211420cb9250942c840880063196980024d180c10a48932c30141108054922a106568600491608090092cca90060942341a0d037194841402001892002623283088801100024810a64f00b4281120700404cc9a0000c10b2208b6c4192b81430126140e2181324610c81400d8022984646d0c02a068a2004a40c89825286003820c044190ba80509480050a4033208428020884a02d01063f4ac2d182080a04408c7a534a02c46019000118ec805ca4680012c19231c701801218a8618016636e010e0108b4c90648c6954130f0a24b4940318c79090a431080a04503180190942006001218a62e28049100450108d80c58f009190b5b24402018a84209e21c14604382313c41074210263120406258882220942649000cc470072042946008220188722404872008023d030fe00002c208050218061e86d1a801c15084a84c37c29202003b054a001868518c20080030244130c2902200256283121861620108886040a200c8c290108c80625840e92184920110c230032a43030824502020d3820828060e6e821000076411b24c1805094cc100053c4498268100611408d08610303f8c0a530040314202605f40089804100245a8c08025802260010e894180841d08401894090203001808b2601b410024a5fde0034b00860924008bf8414219004c10460517e931004000108622c02fc6c20010055016d9805f6a240284b015224844be92409c2a00c045a2097c909844040a044b1482f8250400ca1061280105ee90009015230880080bda066043a010b9268117aa32c0860410a0103b2f420801623410005a125e6681110892e6498408bc800a3038a0005180217890252e0120c8046012f02902b511418b100d85ddaa40c2106126210a8bb6c0588001422020a0176840920034950640202ec184a9689952a01b4c5d500122042a014040c0ba7024089036291a0641745100a0a40818043802e7d020514090000688c5ce0001034d0a4480224b984190400d0105d23097281101000930ac00422e4313c4402048c090445c660b4d9000c13a0640b8804001246202542c2970842498b02800444192dff008222848c4109045be2c4120898b0801244b7835200901108d804016e8899000280c0a76502dc0830d0b00900202505b62621031444380000cb6886e01742018410a616c7c14a6024080010322d81d0224880809033085ae2c0103c8a02521440b5812601c090d88125496a60b0700208c1024092d3d128810085204a0905a5e425004b09200c1a0b47e548022126041200968818006608301417222cff834001b80840e04059e0ac4089e014184208b3782219ba4300c62911664828424000180800a2cbf4240203918468a84595a8528215820809968b26953048c80200126296448840010e041ab0202c7b0f2649148c35400858ccc261306290a0c408b14d2a8804802000c231622c8810440a50042422c37510d001054641a02584c826490160091064cb0503109889081994701600a9408156102420002bf38260100c0024780857ca0b4004d0806059c0af5224a80002800c2f415e211044418802c81202bb6d320118428814200574c204b014644320800ae5c1030b805810684095c38011034b000670812b7802897009a0624a5456c80d16058840600148ad501914e0000ac202195a212064402249842982b330c01492008270a02564922503c4810821484ac496000a4441a0a080158201080278084890d02af5880a44910010b10c55ca0026248241590004ab5d0820584018064f19562b148c276a92801082ab05028272092809080554064012040060ad960aa3c4091089040982d01540408b001a301402012a72114044282613328054c22064996031a14140a9380014a84008802801522424883240130f00b2a31080202b4064111425444a4222c8000a0910ca84a1904e00402406009502009060232042102029f8064e11800480014253d5023dbc4a8360898ca74342088445b20208414dfc04884610000c05029b381062b884005020453480100a00626c05640a6553b09482090924a414c09a00881030b00502297306a43a049a84190052c1004a3088a3000a20a5463c080cc100100b094a0a1006901940c00282933594400346001120c5246af24184201a80280a44706080200d142a53947f509406460834400028ef040864093243100051c28100240042c88500a3544020a0a54909e641461430009030002604128b6912c40b0640261925144402c8d0092504420a24820980645a24a0241440a202240d9c2a42f2286b800a0d812444180250b801540008431310e0a13407041220608c0011420384842549c8204c1282c82410309c824090c50360a1290e4004310a0a02c70a8405022c104013fe001801432000010227f3c84200b0484130884fc6010c1916302201089f5072210c02da0081093e1e05c8a0d1172258027ad40007401080192944f3e282d2098d47104049e2f41a08016284000193be0a10ac2421484480276c110001a4140249424ebd0055000a1392c8089d342200b255834c001139e29898440280a0090272d08014c08845421404e3e89060c06251842ac9c2d2704884030826a4137ca045880020a6204026ecc625000d8080d1184db40d418054222b99c49b1000a420407019082135b80040c511480a04b26a8530208044280625c4d2e01210886000142009a3454010405c982800933f2084206180344110267043016000020742c04cc40c280cca40e10240994701900481221a00593209310e9022410e069262d844d1890a093008a4c354070092081b0c1209826091084c12203c2612fbaa410248850c524025e615a80011d09192064ba7c120880a245010ac970428000282898820512da200d03020130400925a790e92424401498864b270902144c01014340961218102801128084612bb090028503440b521256540a011b82450408c4aa8034c81c0241004809519342c18020110692129ac00920278942c02225240b0a2094986743824a1c201a05001638102893fc18a02026090884512784a424c192040f06024dd114052804004281049a22025016042a08c8093080c99e2101940010125940420600380e938024a289800d114025b80049224060808241009668920809081200410f2509239a040c2002c0e0649246352680500d040011a48a60300903493488820910c2021680322c02641219c18922001040a40324251184641540931000482aa6690094b5000080901330a11224c080cd011f8e2512420089404ab23de058a46202440d3c44794800a2d0026100c208ef101b0c8334040c2111d5400601250918e610239905085aa0608068d0470f84112024500218008deb64085210190cc1311b309938408086040602357408608001205020e46950140bd84004880a88ce4012c40e0b990044919390458252a0a80012231780690a0500f20912460a645210a4a66258c08bbc11194000c2458041170d18f2b421420104b22cb5842702404c050084577202a01b4c11001408aac309d02430204882114d8049004b802210a0228e0f0244353800815444f68035200a40d99a0489a2180010912280842912d5080852609400208224c150608a460840042447bc441300600f058a088a801012484890ec24110d2050821ca04ed1502206c08526808251910c43e64a000012670284e887880e015a24209443090e82a480110903202c321bf4200210d50c62902435d2b0104208509524086747db0405120010f490c4001860008090a068217c00c420800650220042e38308801200110108859500208e43184428090aab210204b0084c18321444c8166901c075856425809200950c0808108847f0a3038064058061108698c088130182224820fd9c000134a02008c241dc42483100018044a0838605812425220909210686390443c152c013020bbc9054380520019444152800018142002d660826c22008214881a0c590458b028104b00821c9207a840116018250008c40d9291a00442229d020816a2510465080500061025e00861402428a341203a0b060010048262c040590d2a90a620180748805c008496449840ad010030205a80280c200a21ff848831090204310103fd461100918322887007f66001028954a594020fe41804403909d8c0201fb701021314c4042a103f5040402468009018a87e6a0e01e04001410b20fc540d90604ac6a00201f7814226400a045034e3ecc43449190000284687d593c01c25641842148fa081040322240e22c11f319248002dc29200043e4304112018b4404a607c4000a40e1250088308f80a81e4f11009035621eeb004218942e1190103db70f6281a4c00902407b220618182040828510f5c9204a4459184343a1ea400c0140882064a803d2ec00e2150e2b901207a0e00007c1101d32240f39191400220082c4701e6389230920d08260123ca2a05ca0484040c80079082600224139030840f19aad80021294003401e2384256118162488063c204020040a02d05040781130098ad061020408ef992424852083005001de5c240230910c4d89a3ba00450340c3568530476f268084600524c8500ed5889e2e02240c23001d9912220515088062803b14a80980964103430075e61020a86080d04100eb5f04c2a48106084981d5809004281b44140003a96e4140c980048076c74dc4034100421022030e95d280891c2c0a22681d1705431aa4808002803a10e62429284112108c73d16111a210100c0030e72a3800041340ac3301cd48d0104988674880039850046242a40d1820872c432058070b0054348e4f010089722594401a1c8c140c0b040224c00838fd0a4980c0044280a071be51a04a0392892828e2d20054502300496401c4bc14420850001200038812a008860e0b1030870bb148d346400502008e0e40548a2591c0b0011c0904c200b11a00900037f8c423014096181e406fa403a040166302c440dec0ac485212458a2a11bc3182210205ca048423766003014624040d8246e91258980d5b9014070dc6a301040d2c2401221b7d408446991621a24636d043608024210112046d680d04588298112050da49a06894011a040531b37120813285870a18636474408a440974008246c4a08810643a2008e00d8160114212008020021af70800792d04c062c835c803030000e4a20b806b544684900150064920d628084092e984001a01ab642c152188c240a04354821080c90a6b01d006a480904081040182040d444b80090a018884511a77040148b0dc02484234cc4245150e9242408069504088a26489488b30d200143a648102c00821a3019084781a231920834380a3291040309c4c068281509902228046510cfca30802422128611319e842480d208240b18c33ad0012040082008b20672c201c28c0b2002608cdda81a041084ec102219aa1006758902c31244332d854e181040190d40660e24300c2141904020cba40dc0a2c99049038195f4a01042582468300329e2826084012108e0065055324642001094018c980a00c120014860c81922014a0184380420903228c030a9020102150064180b1842d1220a4950c7960c9822d990412a018dd542c0c1916252942318f883005004608020c62e425054806001e6008c549a0a032404824112189944810c050a90a90431102500b0b4800a104061e40c0c4e020010aa60c3488076408243481481858d8a2141004905050308e0202815085294ac060db4081ac04c2c68100c119281850d8014812018134880021912048014300c8c0a001250f198245fcc002410a703484240bf21994ad100008a23017d201284210902542022f890468052001a2540c5ece6a00323082428120bd100484010114482c2179584a06c81b4010b042f0403101c2e064a92685db520001240d1990848bae920d4252981662881748c0a13b20000400182e744a128454830082605ca45415008030198948b8c189c0213000805621708cb061c106402b28c2de4204300c0a18205485b8d029d2042cb124430b67300128460180940916bf00421294186010c62d5e4906098a42c889205a7308b000b40a916638b43021085380d40941916740a4c0304681009c82cc76274254212524020593c4401c2601904c100b20491aa011802a4082162f1d07208152f4a8082c320234292e0599424058140a20908221804410afc204f82040094275015e6048409280a3601122bac0d09206403208300571c44a8405300540868adb21070c5830f0102a15a21b602d084c8292082b1c010110c45102480856051019280488d06d00ab7b208a04b080460a2155e030b5638106040c02a98402304d030500c2454f01980580321918230a9513920c010c12d4201518862c1810340422422a0ea6282804c100cd2453d2229100302000c960a7280122604b108117014d5940a081194051042298b812214a0650990a452c418201a04d0894148a502308883485a226da148980811e2040c0a19028f30f011438100098c4519c0130628142182920a2bd100234220840440144ac0805d006c4250002875820a80d0c13240c050a2600d08020a86c928a0a921c26058010e58014034282448d1c02588427e0211c0542500099684f780830c8316181c0589e58090612008da162013bb87281110b8946102274e80041466407245884e5741800071180c83009c2c81ac02da42203901371882301882444820226c548500990450102a04d480328ca1481110a089a09946007039820709132d4249140952b4008226364641a098812b49044c1c21082011d2c8280097c690103001010822212eb52066c0062c0c08c25b1842d0826149008c84b15142d80441006241895a2059012408e4152012a30d82260500248b40252400282912f0008d404a0a00943482410982309389240a90005424221126207264320c420029824a0206d800a1200140c49044d089214884c0910917a38222098c02d270121b04842b88b4803002241401642800011bd20047ed0e248806c91845108f39b02c3649020604211d400013f0500340812238a61439470060208a046cc29084e800009a0488d20901085110482109119600c620a424525280230b800d192034284a4845c972a41600811620208b0024c2f4b01d450911149484a60208e235910226a4802299040f08624448f5084b484680320288879812400a24d0b6b010fb802c1a844424018821d7a029200411509d2443622e1164300302c85086241022254050c43a210b2d1084c880270000621444114a084644ac44042403c00403480002a0084223410312981c454010714068302c8212010c20c32a59a0489221494041304c804c402289026881dc0024c09109c860b1029120009b924907050202ead2400e0c0214500401a70882a45104484187f9929ca1618906901b0fdc08002001b84002141fa2083b0c52206883283ef643005004214804387d740d40009249284180f9e86004010580529081f20865d1922d34085043de422097061380302407b40a192440850240320f5841a50500c6d189421e8642221d8a241314a83cb8252048c4c91c030878db94100029026054a0f0a12891120c02428181df50950103ca52882443b98609446817008a8607698001400010b8300b0ec7d18401190c5220901d6a8d409894050200883a97222c962580c00100749e240a10a81e044020e820e492094a86082c61cda80150598c6209208396c11a424a7095a04387228044651c000030580e378100503488304a801c518628396412404008385b2f19b284320949306fe00434420bc6291800dea04044c982600a8481bb5831290ac621a16043710100d8072c81007406d9a801422684b603800da1d44406299036d10e1b122e0034302469086035dc60952e81828925006b1800849098020a0600d5791e0440d2840a0941a880e438132000003c834d010358802cb94c030690705c8600994450a00d0c0a8134082265991219f081250042d22915403398021070912381820866b4046040a0d4206510cc5044a512070b5608819628218140440b001ac328443084201a20a004064a681304453802c0200c8390252899c084a84a18dc4104891a45429680316d010c02f2008221506259204c850343045810c3944a41728d8d4589a183f030a1084b0694004303a00992e00024906085ff08046651140c83080bed52e0612400c0d2d817b0ac6f0036102842802f106009982058122c185d910050120087451800ba4428800841c4358441726282a05c0a09986242dfd1220a0816b9ae2005b552802823040232400b5b914a4a84248323001690e624142a92205c842cc8011130e1104d8a405902141a041a04c52100b0f90a90d1162e1030815f40006b484608292c02ba51e0012d24014694056b0b424210382026c20ac440e41104d022510c1564210114a8804882042a900c29241300c1a840549d8812200200c940a0a841904313d4a9142c414db2342011654b101c8296222152e040196803852242d10f26811010880a3142080620aa43890414400417214844208a4c283b19b490260a10a0284fc9a002c0d2098b26809e5904e1a001c16409013a6621520229182800c27084f888200304743404d7e18ac46c25421052099908224c9830c42946130a42209118039992e025c4170dd080108b4e004ae8a0f0052040a41c9094b52c10a205804f906126c0c4920e4a1200180249a18bc464220818840489d004691180e006400903cb02752c0241221811dc820b11c2b51048c023696438a6224a060520462e051210d8892650208b1000150a8a6405156113ea53f08da00109220222949145c060a18200043cdb04283205088078086680240800b421288a10ae2449010202c011842127091034d42304c22041aa1d182383544910208209d812219e0101b46101209668904464086801fdd19214062600c26183f230440916ac14461307cfd0492b058010481c0f78684810a4a10153a41ea015840ad062c804683ca08080c5100d82361078388c015282402b01c0ee22b401162508201401d8706a03c001884ac383a670100a418810d51b0738040052ac2a27c0000e4ecd1e2450624908401c4b02a4c4224b19065037e4996c1290542226906e50a4b1204300422c80da9402c9848d210cca81afb4b084230ba018070354eb084241194cd1820693050e0910068109020d090b40040e4283066019c80c0192e0f082604832f920e81663d90214a0648142421090892a9020c6f4610806c314049201896600d4cc0a2d00428308b01e0d4a20ecb00105fb116249050c1252080bd2ab05915215894ac817421431324700c281102deb299884a007280bb05a60181700c0a651ac20b24a40c05d2a2e0044415fa19302023034806002b748568c0d088a4218055a13444a34c02103980a8d04702c66408094a014cd26014685a9400920290410b460c0d44c2b2050a0480611890f0380409f28110b92621cac0881390232c9a04d89a060026798014126850c468b04bb148d182d18126114094c6d10800ca2428ae0124879a5428170c8270023da18a2c5234341440046749621d806893401408a40e2698c0c12b454810ef32851c261240e52021220050c6c01929011041343c340b99044d08007fca93a2508161004600faf48a0f4222a0300701eb10d0cd302c10c6b103bf9b2a49b06821410007550619190802d25c280e550481a280910c4a301c1cad9802c846a13c0036c998603096651a10406ac48369c12009306040d0d01255a52a9896a40195934e0244992265420315d20c0a0108c0a19a06056c52a4c0170293400bae7d840093500d8e0816a6817474aa00c242a02bd1a203c1124c2805405558b048866d4394b880a41422900431bc0483013ee088a56e1054851802670f4260ad0622825204a26401299a6669010408f30b8458a1605ae200112c0c6ec1309c260b0020e9a05493438854b4203ec6465b94481f2102807786198c6d5804781300e328d1c021902c513001b2c9806b0892a4834a03370876243265cbd4e405f823218816c90403480b58b0a8b742da06353015084e12c041276189e0270290994f4a06182a0048a7d084891d0552620085701d025bb0ccb44800f08be45cbc2412a00401b18f6e0916b12a498002f552bc16659b14ac28050324c0f0f09e6243300854d4924b1ae475a9600cea5062cc8f2d9932c01294b943c276a9bc4780151ad66c3f2ddaf6fe0002
private def supply : ℕ := 0xf4aff4a9f4a3f499f48bf485f47ff475f463f455f44bf445f42bf425f421f413f40df409f403f3fbf3d7f3d1f3c1f3aff38ff38bf377f373f367f35ff35bf359f341f319f30bf305f2fff2f9f2eff2edf2dbf2bff2bdf2b9f2b3f2b1f2a7f293f281f277f269f265f25ff257f241f23bf233f227f223f21df21bf20ff209f1fdf1edf1e7f1d5f1b7f1aff1a5f193f18df17bf175f155f13df137f121f11bf115f107f0f7f0f1f0e9f0e3f0d9f0d3f0cbf0c5f0bff0bbf0adf0a9f0a3f08ff079f077f071f06bf067f04ff047f043f035f02ff02bf01ff01df017f001efe9efe1efdbefc5efc3efb3efadef9fef9bef95ef93ef71ef6bef63ef4def45ef2fef27ef1beef1eee1eedfeed5eec9eec1eeabeea3ee81ee7bee73ee67ee63ee4fee49ee21ee19ee0fee09edfbedf7edf5edf1ede5ede3edd9edd7edc5edbbed95ed8bed79ed6bed65ed5bed59ed55ed41ed3ded37ed2fed1fed11ed07ecf5ecf3ece9ece7ecddecd7eccfecc9ecc3ecbfecb9ecadec7bec6fec69ec5dec51ec4dec29ec21ec1bec0bebfdebedebdfebd5ebc1ebb7ebb1ebabeb9deb85eb81eb6feb63eb61eb5beb3feb39eb31eb09eb07eb01eaf5eaebeae5eadfeacbeac7eac5eabbeab9eab3eaadea89ea85ea7dea71ea6dea5fea4dea43ea35ea2fea19ea11e9efe9e7e9d7e9b9e9a1e995e98fe983e97be969e963e95fe951e94be93be933e92de917e915e90fe90be903e8ede8ebe8e5e8e1e8dbe8bde8afe8a9e8a5e893e879e875e869e851e84fe84be83de837e833e831e81be819e80fe807e801e7fbe7f1e7e9e7dfe7dde7d7e7cde7c5e791e789e77fe76be767e761e755e753e749e747e73de72fe71fe717e70de705e6f3e6efe6e9e6e3e6d5e6cbe6c5e6bde6b7e6ade6abe695e68fe68de683e681e675e66fe663e657e653e63fe639e629e621e61de61be615e611e609e5cfe5a5e5a3e593e58be585e575e56de567e557e54be545e53fe537e525e521e507e4f5e4ebe4e9e4d3e4cde4c7e4b5e4afe4a9e48fe471e46de455e453e449e447e43be431e42be423e419e417e40be401e3ffe3fbe3e1e3d1e3c9e3c5e39fe383e37de377e375e369e363e35fe357e351e34de33be339e329e327e323e311e2ffe2fde2f3e2d9e2d3e2cde2c9e2c1e2bbe2afe2abe29de287e279e275e25be257e243e23de22de22be219e203e1fde1f7e1efe1e5e1d1e1cbe1c1e1bfe1bbe1b5e1ade197e189e183e17fe177e171e16de161e159e14fe143e135e131e129e125e101e0f9e0f3e0e3e0d7e0d5e0b9e0b7e09fe095e08fe07be071e053e045e035e02de027e01de017e005e003dff3dff1dfd5dfc7dfc3dfb7dfb5dfabdfa3df99df87df85df73df69df67df5bdf55df4bdf3ddf37df33df2bdf1fdf13df09df01def5def1dee3ded7ded1decddea7dea1de9dde97de83de7dde77de6dde61de5bde59de4fde4dde41de3dde3bde29de19de0bddfbddf5ddeddde9dde7ddcfddcbddc5ddbfddabdda1dd9bdd89dd87dd7ddd6fdd69dd5fdd57dd53dd39dd35dd23dd17dd15dd0fdcf9dcdfdcd5dcd3dccfdcc7dcbddcb7dcb5dca9dc9fdc9ddc99dc93dc85dc7bdc75dc6fdc61dc51dc49dc3fdc39dc31dc27dc0ddbf7dbebdbcddbcbdbc7dbb9dbafdbaddb91db8fdb85db73db6bdb67db55db43db3bdb31db25db23db1ddb17db11daf5dae9dae7dac9dac3dabddab3da9fda8dda7dda7bda77da71da5fda5dda59da51da3fda29da23da1dda15da0fda0bda09da05d9ffd9f7d9f1d9ebd9d3d9b5d9a9d9a5d99fd991d98bd981d979d973d96fd96dd957d951d94fd945d943d939d933d925d91bd8fbd8f5d8e9d8d7d8cdd8bfd8add8a1d891d88fd873d867d855d84dd837d82fd82bd829d825d823d811d7fbd7dbd7d1d7cbd7bdd7b3d7b1d7add7a7d7a1d783d77bd76bd757d74dd745d73fd727d721d715d711d70bd709d6edd6e1d6d9d6c7d6c3d6bdd6afd6a5d69dd687d685d67bd661d65dd655d643d631d62dd60fd603d5fbd5f5d5efd5dfd5c7d5c1d5b9d5b5d597d591d58bd577d567d565d55fd559d549d537d535d531d523d51fd513d50dd50bd4f9d4f5d4e7d4e3d4e1d4ddd4c5d4b1d4abd4a5d495d493d48dd489d483d481d469d463d45fd459d44bd43bd433d42fd427d415d40fd405d3fdd3ebd3c9d3b1d3a5d397d393d387d37bd375d369d355d34bd343d32bd321d315d2fdd2fbd2f1d2e9d2e3d2c7d2bfd2b3d2a7d2a3d29dd28bd289d283d27fd279d265d261d259d247d23bd235d21fd217d211d20dd1ffd1e3d1d7d1d5d1c3d1bdd1b1d199d195d187d181d17dd177d171d16bd169d15dd159d157d141d12fd12dd117d103d0ffd0e7d0cdd0c1d0bdd0abd0a3d09fd099d085d081d06fd069d04fd04bd03dd033d021d01fd015d013cff7cff1cfefcfd1cfcdcfc5cfb5cfb3cfa9cf9dcf9bcf89cf7dcf79cf6dcf65cf61cf5fcf55cf4dcf3bcf37cf19cf0bcf07cef5ceedcee7cee3ceddced7cec9ceb7cea7cea5ce99ce93ce8fce7dce7bce65ce51ce4dce47ce2fce21ce15ce0bcdfdcdf7cdf1cde7cde5cdd9cdd3cdc1cdbbcd9fcd97cd93cd81cd67cd63cd5bcd57cd51cd49cd3fcd3dcd31cd25cd1fcd15cd09cce9cce5ccd1cca7cca3cc9bcc91cc8bcc89cc61cc59cc4dcc43cc41cc2bcc23cc1dcc19cc0dcbffcbe9cbddcbd7cbd5cbd1cbc3cbb9cbb3cb9fcb99cb87cb71cb65cb63cb59cb53cb3bcb35cb29cb17cb09cb05cb03caedcae5cad9cac9cac3cabbcab5ca9fca9dca93ca8dca7fca75ca73ca69ca5bca55ca4bca39ca37ca25ca09ca07ca01c9ebc9e3c9dfc9d9c9cbc9bfc9b5c9afc99dc997c98fc989c97dc979c96bc95fc953c941c93dc937c92fc91fc919c917c911c905c8f9c8efc8edc8e7c8e3c8ddc8dbc8d5c8cfc8b7c8a1c895c893c88fc88dc881c86bc857c853c83fc839c829c827c81dc811c803c7ffc7fdc7f9c7e1c7d5c7cfc7c1c7bdc7bbc7a5c77fc775c773c767c763c757c739c731c72dc71bc719c70dc707c6f1c6ebc6ddc6cdc6cbc6b9c6b3c6a9c6a1c697c691c685c665c659c655c64fc641c635c623c613c5fbc5efc5dbc5d7c5c3c5a7c5a1c59fc59bc595c577c575c56fc56bc55fc551c547c541c51dc51bc509c4f7c4f1c4ebc4d3c4cfc4c9c4bbc4b7c4a5c49dc499c491c487c473c46fc461c457c455c437c433c42dc41fc401c3efc3e9c3e3c3d3c3d1c3cbc3c7c3bfc3b5c3adc3a7c39dc395c385c383c37fc371c367c365c34fc349c347c325c317c313c311c307c301c2ffc2e3c2d5c2cfc2bdc2b3c2a7c29fc293c28fc289c27dc27bc277c25dc253c24dc24bc23fc22fc221c211c205c203c1ffc1e7c1e1c1dbc1cdc1c3c1bdc197c18dc18bc181c17bc179c173c15bc149c145c137c133c12bc119c115c109c103c101c0f1c0efc0d9c0d7c0d3c0bbc0b5c0b3c09bc091c07fc07dc06dc065c047c03bc037c031c02fc029c019c013c011c005bff3bfe3bfe1bfddbfd5bfcfbfb9bfadbfa1bf93bf8dbf89bf87bf7bbf71bf6bbf5fbf5dbf4dbf39bf33bf0bbef9bef3bee7bee5bedbbed9becfbeb7beb5beb1bea9be9fbe93be8dbe8bbe7fbe79be75be6fbe5dbe5bbe27be25be21be15be09be07bdefbdebbde3bdd1bdcdbdbbbdb3bd9dbd9bbd95bd8fbd8bbd71bd6bbd67bd61bd5fbd59bd4fbd41bd35bd1dbd19bd17bd0dbcffbcf3bce1bcd5bcd1bcb9bcb7bcabbc99bc8fbc83bc77bc6fbc5dbc45bc41bc3bbc33bc23bc1dbc03bbf9bbf7bbedbbdbbbcfbbc9bbb1bb9dbb97bb91bb6dbb69bb61bb5bbb4fbb4bbb43bb3dbb2dbb27bb1fbb09bafdbaf1bae3baddbacbbac1babfbab5baafbaa3baa1ba7fba7dba79ba65ba61ba5fba55ba53ba41ba2bba29ba25ba17ba0dba07b9f9b9efb9e7b9ddb9d1b9cbb9b7b9adb9a7b9a1b999b993b98db989b983b963b951b947b93bb939b92fb91db91bb915b903b8f9b8f7b8ebb8d5b8cdb8c7b8c1b8bdb8b7b8afb8a5b893b885b875b867b855b839b82db82bb827b821b819b813b80fb807b7f5b7efb7d3b7d1b7cbb7c1b7a9b795b791b76db755b747b735b729b71db713b70db705b6efb6edb6e3b6e1b6dbb6d7b6b3b6b1b6a5b69fb69bb687b683b66fb663b65fb659b657b647b639b633b62fb629b61bb609b5ffb5fdb5edb5e7b5dfb5d5b5bbb5afb5abb5a3b599b58db587b579b573b56fb569b567b54bb53fb52db50fb50db501b4f7b4e5b4e3b4ddb4c7b4c1b4bfb4b5b49db495b48bb477b46bb467b465b45bb449b443b43db435b417b413b40db40bb3f9b3edb3e3b3e1b3cbb3c5b3a5b39bb393b387b381b37db377b345b33fb32db327b31db311b309b303b2ffb2fdb2f9b2d3b2c7b2c3b2bdb2b7b2a9b28bb281b27bb26db269b263b25bb249b23fb22db21fb215b213b201b1f5b1f1b1e5b1ddb1d3b1bfb1b9b1b3b1a9b17fb179b173b165b15bb14db141b131b11fb11db119b111b107b105b0fbb0edb0e9b0e1b0cfb0cbb0bfb0b1b08db087b07db07bb069b053b051b04bb047b041b03fb01bb015b005affdafd5afcfafbbafb7afabafa3af9faf99af8baf7faf75af6daf5daf57af4faf43af33af2baf27af13af09aefdaef5aee9aee5aee3aed1aec5aeb9aea7ae9dae9bae8fae8bae71ae6bae67ae61ae59ae4fae4dae49ae2bae23ae13ae05adffadf9adf5adf3ade7addbadd5add1adcbadc3ada5ada1ad81ad65ad5fad5dad53ad45ad3fad05acf9acf7acf1acedacebace7ace1acd9acbdacafacabaca9ac9dac93ac8bac7fac63ac61ac5bac57ac4fac45ac39ac37ac27ac1bac15ac09abfdabfbabf5abf1abddabd7abd3abc5abc1abbbabb9abafaba7ab9dab89ab73ab71ab5bab4dab19ab11ab0dab0bab07ab05ab01aaefaae9aac9aac5aabfaaabaa95aa8daa83aa81aa71aa6baa5daa59aa57aa4daa47aa3baa39aa35aa17aa15a9fda9eba9dfa9d9a9c1a9bba9b1a9a3a993a98ba987a985a97fa943a939a937a931a91ba913a907a8fda8e5a8d7a8c7a8c1a8b5a8a9a897a88fa87da86da85fa855a83ba837a82ba829a81da80ba805a7fba7eda7e3a7d7a7d1a7c9a7bfa7b9a7b1a7aba795a793a76fa76ba765a759a757a74da745a72da729a723a715a70fa6ffa6f7a6f1a6e7a6dfa6d5a6cfa6cda6c9a6c1a6bba6b5a6aba699a693a691a673a65da651a64ba649a63da625a60da603a5fba5f7a5e9a5e3a5dfa5dda5d9a5d3a5cba5c5a5c1a5a9a5a7a5a3a59da597a58ba585a577a56da561a55ba553a543a53ba535a52ba529a511a4ffa4f3a4efa4eda4e1a4d5a4d1a4cba4c5a4c3a4b9a4ada49ba493a475a469a463a459a457a44da43ba427a423a421a41da40fa3ffa3fda3f1a3e7a3e5a3e1a3dba3d5a3c7a3b7a3afa3a9a3a5a39fa397a387a37ba379a373a355a351a349a331a32ba321a31fa309a301a2f7a2d7a2d1a2c5a2bba2b3a2afa2a9a29ba295a291a28ba289a283a27da279a26ba24da247a243a231a22fa229a223a213a207a1fba1eda1e3a1c5a1c3a1b7a1ada1aba1a5a18da187a17da175a153a141a135a12fa129a11ba111a10fa10ba105a0fda0f3a0f1a0e5a0dfa0dba0d9a0c9a0bda0b7a0b5a0aba09da099a079a075a061a05ba057a04fa03fa039a033a021a00da0019ff59feb9fe59fdf9fc79fc19fb39faf9fa39f959f919f8f9f899f7d9f779f739f6d9f619f539f439f3b9f379f2f9f239f059efb9ef99ef59ebf9ebd9eb39ea19e959e8f9e879e819e6f9e5f9e539e519e479e3b9e339e2d9e279e239e179e0b9df19ded9deb9de79dc39da99da59d9f9d979d619d5b9d559d3d9d319d2d9d279d159d019cfd9cf19ce99ce39cd99cd79cc19cbf9cbb9caf9ca39c9d9c979c7f9c679c659c5f9c4d9c499c359c2f9c2b9c239c119c019bf99bdd9bcf9bcb9bc59bbd9bb79bb19ba79ba19b9f9b959b939b8d9b779b6f9b639b599b519b459b359b2f9b279b1d9b179aff9af79af39aeb9acf9ac79ac39ab79a9d9a919a8b9a7f9a759a619a579a559a4f9a4b9a259a1b9a139a0f99fb99f199e599d799cd99cb99c799bf99af99ad999b999599919985997d9953994999479941993d993b99319929991f9917990d98fb98f998f598e398dd98cf98c998c398bf98b998b198a7988798839881986f986b98519841983b982f98299815980b9809980597f797eb97d997d397cd97c397b797b197a597939787977f976f975d975b975197499743973997379733972b97259715970f970d96fd96fb96ef96e596d396d196cb96c196a996a796a1969d968f9665963d963b96359631962f961f95f995e995e395cf95bd95b995b795b195ad959f959b958f958995819575955f955d9557954b95399535952d9527952195179509950594e794e194c394b594a5949f9497947b946d946994679463944f944b9445943f94139409940193f793ef93e593dd93d793c793b593b393a793979395937393559343933d933b931f93199311930b930192f392e792d792d592cb92c592c392bf92b992ad92ab92a19299928d92879283927d92759271926b925792479241922f92219215920391f991f391f191ed91db91d991c991c191bd91bb919d91999185917b916791619151914f9145913d913391279113910390fd90e990df90c590c190b990af909d909b9095908b90859073906d9053904f90439041903b90379031902590239017900d90078ff98fef8fe18fd58fc98fb98fb78fb38fad8fab8f9f8f998f8d8f838f718f698f658f598f538f4b8f458f3f8f2d8f238f1d8f158eff8ef78eeb8ee78edb8ed38ecf8ec78ebd8eb18eaf8eab8e918e8d8e7f8e798e758e738e698e638e518e258e1f8e158e018df78df58ddf8dd98dd38dcb8dc58db58dad8da78d9b8d918d858d798d718d5f8d5b8d418d378d298d238d0d8d0b8d018cf38ce98ce38cdd8cc58cb18cad8cab8ca78c9f8c998c8f8c898c818c7b8c6f8c5d8c538c478c3b8c398c278c1d8c178c0b8bff8bfd8bf78be18bdb8bd98bd58bbb8baf8ba98ba38b938b918b5d8b578b218b138b0d8b098b078af58af18ad78ad18acd8acb8ac78ac18ab58ab38aa38a858a798a778a6d8a5f8a5b8a4f8a498a418a358a238a198a0b89ff89fb89f589ef89db89d189cf89c389b989b3899b89958981896389578951894d89458939892d89278923891b8911890b890988fd88f388ed88eb88d388cf88a5889388918885887b8867886188518843883d88378821881f881b8819880387f787dd87cb87c787c587bb87b387a987a1878f8785877f87778771876b875b875987478735872f872b871f871d871786f586ef86e986d786d186cf86c586c386b786b386a786a586998687867d86758663864d8641863f8639862f86218617860f860985ff85fd85f985eb85e185db85d585d385cd85b785a985a585a38587857b856f856d8563855d8551854f854b850d850984f784f184ef84e384cd84af84a984958491848b8483847784658461844f84478441843b8425842384138411840583ff83ed83e983e783dd83d783d583cb83b983b183a7838f836f83698365835d835783538351834d8341833f83358333832d83298321831b830b82fd82f982f182df82d582cf82c782bd82b582b1829382858281827b826f8261824f824982458243823f823382318225821f82158209820781df81c781bb81b381af81a7819d819b8189817f817d815f815981538143813b8131812f811d8119810d810580ff80f580e780e180db80d780cb80c980bd80ad80ab80a58095808f808d80778065804b80478041803f80238021801d8015800f800b80037fed7fcf7fcd7fc97fc37fb57faf7f8d7f877f797f6d7f637f617f5b7f4b7f437f3d7f397f337f317f197f157f137efb7ef77ef17eeb7edf7ed37ebb7eb97ead7ea77e9d7e9b7e917e7d7e797e737e717e6b7e677e617e557e477e437e417e357e2f7e2b7e297e057e017dfb7ded7de97dd57dcb7dbf7dbd7db77dad7d9f7d8f7d8d7d777d757d637d597d537d4d7d457d3f7d3b7d397d337d1d7d1b7d097d037cf77ced7ce57cdb7cd57ca37c937c8b7c817c737c697c677c497c377c317c1b7c197c077bfd7bf17bef7beb7be97bd37bc77bb37baf7ba97ba17b9b7b8b7b777b717b5f7b557b4f7b3b7b377b357b2b7b1d7b197b177b017af97af57aed7aa57aa17a9f7a9b7a937a7d7a697a657a5f7a597a577a4b7a2d7a277a237a1b7a157a117a0f7a0579ff79f779f379d979d579cf79cd79c979b779b179af79ab79a379937991797379697967795d7957794b793f7939792b79257907790178fb78e578dd78d978d378bf78ad78a178977895788b7885788378797877786d786178597853783d7835782b7825780777f977f377ef77e977e177d577cf77c577b977b377ad77a777817771775f775d7759774b77417735772d7721771d771b7705770376f176df76db76c376b776b5769f768b76857673766f766976637655763f763d7633762d7621760f760375fb75f575eb75e575d975d175bb75b975b575a775a1759d75977591758b75897577756b755f754d753d753b7525751f750774fb74e774e174dd74b974b774b174ab74a7749b748d7489747b746b745d7441743f7439742d741b741573f373e773e573df73c973c173bd73ab739f7393738d73857381737f7361735b7357733d732b7321730d730372fd72f572ef72e372d972d772cd72cb72c772b372a3729b7295728f727f72777271726772557243723b722f7225721972177211720771fb71f571ef71e171db71d171cb71c971c371ad71957187718371697163715f715d71597151713371217115710570ff70f970ed70e570cf70c770c370bb70ab70a57091708d708770797075706370577051704f703970337027701f7019700f6ffd6ff76ff56ff16fe96fe36fd76fd36fcd6fcb6fbf6fbb6fb56faf6fa36f9d6f9b6f8f6f856f836f7d6f796f656f616f536f4d6f3d6f2f6f1f6f176f116f0d6efb6ef96ef36ee96ee36ebf6ebd6e9f6e956e936e896e816e7b6e776e756e456e3b6e336e296e176e156e036df76ddb6dcf6dcd6dc36dc16db76db16da56d996d936d7f6d7b6d736d616d5d6d4f6d3f6d396d316d2b6d276d256d0f6d0d6cfd6cf56ceb6ccb6cc76cb36caf6ca96ca16c9b6c976c916c8f6c836c7d6c776c736c676c656c5f6c5b6c596c556c356c316c2b6c296c196c056bff6bef6be16bdb6bbf6bbd6b9f6b956b936b896b876b756b5f6b596b576b416b396b2d6b276b236b116b0f6b056ae76ae16ac96ac16aa36a936a916a8d6a876a7b6a756a696a676a4b6a3d6a376a2b6a0769f769e569e369df69d369c569c169bb69b569b369a36997698969836971696b6965694f694969476943692f69296917690d690b690168ff68ef68ed68e168d768d168c568bd68b1689f689968876871686b68696863685d68596857684d684b6845683f683b6839682d681768116809680367e567df67cd67c167bd67ab6791678567816779676f675b67516745673f673767316727671f67196713670366f566eb66e366d166cd66c566b966b5669b66976695668b6689667d66736661665b664d66476641663b66316629661d6607660165ff65fb65f365e365c565b965ad65a565a16593658f658d657d6571655f65576553654d654b653f6539652f65216511650b64f964f764f164db64c964c764c164ab64a3649f6493648d648564756467645d644f644964436439642b64276421641564096403640163f563ef63eb63e963d963c563c163b3637f637d63776371636d6367635f634f63436341632f631d6317630d630562ff62fb62e962dd62db62d762d562ad62a5629f629b6295628d62836265625f62536251624b6241623b62276221621d6217620961ff61f161e161cd61c961c761b5619d61936191618b61876179616f615b61576155614b6139612d611b6113610f610960f560e960df60d960cd60bf60bb60ad609d608560796073606b6065605f60536037602f602360115ffb5fe75fe35fd55fcf5fc55fbd5fb35fa15f995f955f7b5f775f655f635f5d5f575f475f3b5f355f335f275f115f095efd5ed95ebb5eb75eaf5ea55e9f5e8b5e855e755e735e695e575e495e455e395e315e2d5e2b5e275e215e1b5e135e0d5e075dfd5df15deb5ddd5dd75dd35dc75dc15db95dad5da95da35d955d795d6d5d675d655d5b5d555d4f5d475d415d3d5d315d195d175d135d0b5d055cf95ced5cdd5cd75cd15cc95cc35cbf5cbd5ca75c895c875c7d5c775c755c6f5c515c4d5c4b5c475c395c335c2f5c295c1d5c0f5c0b5c095c055bfd5bf35bf15beb5bd55bc95bb15ba35b975b875b795b675b4b5b495b3d5b2b5b255b1f5b195b0f5b015afd5afb5aef5ae55ad35abb5aa95aa35aa15a9d5a955a855a7f5a775a675a5b5a4d5a3b5a2f5a295a1f5a175a135a115a0d5a0159ff59f559f359ed59e959e359db59d159bd59b359b1599f59995989597b5975595d5957594d594b59455921591b5917590358ff58f958f158df58d558d358c758c158bd58b558ab58a958a35897588d587b5873586f586d585d585b5855582d582b58275815580f580d580357ef57e557d357d157c557b557af57a957a15789577d5777576d5761575f574d57475723571f5713570b57075705570156ff56f356e756d556b156ad569b568f568d5689568356755671566b565f565d564d564b563f56395633562f562356175615560f560b55fd55f355ed55e755d955c955b755b155a9559755855579556f55675563555b5551554f553d5539552b5527551b550d550754fd54f754eb54e954df54d154c554b354a9549d5491548f5471546d546b5461545f5455545354495441543b54375435541954135411540d53ff53fb53f553f353ef53e953db53b953ab539f53995395538f5387538353815363535d534b5347534553415323531d531552ff52eb52e552db52c952c752c352bb52b152ab52a5529d5297529352815273526d5261524b524552435227521f521b521952155213520951f751f551e351df51d351cb51c151b951a751a351a15197518f5189517951715149514751355125512351175111510d510b510750fb50ef50ed50e350d550c950b750a1509f5093508350775071505350475045503f50355029501d501b50034fff4ffd4fdb4fd94fcf4fbb4fb74faf4fa94fa54f914f874f854f814f7b4f754f6d4f674f634f494f3f4f2d4f254f194f094f074efb4ee94ed74ed14ecd4ec14eb54eb34eaf4ea14e9b4e954e914e8b4e854e794e674e5f4e534e4f4e3d4e374e354e2b4e1d4e194e174e0b4e054dfb4df94ded4de14dd74dcf4dc94db34db14d9b4d954d8d4d834d814d6b4d654d594d514d414d334d2f4d294d274d1b4d0f4d054cfd4cf34cf14ce74ce14ccd4c994c934c8d4c7f4c794c734c674c614c574c554c4b4c334c2d4c214c1b4c154c0f4c0d4c074c014bf74bf14be94be54be34bdf4bdd4bd94bcb4bbf4bbb4bb54bb34bad4b854b774b6d4b654b594b494b434b3b4b314b254b1f4b134b0d4b0b4b074aef4aed4adb4ad54ac54ac34ab14a8f4a894a874a814a7d4a6b4a5d4a574a454a414a394a234a1d4a0f4a0349e749e549e149df49d349b549ab49974973496d4969496349554945493d4937492b491f4919490d490348f748ef48e548cd48b948a1489b48974879486d486b485b485948554847483d4831481d48194813480b4807480147fb47ed47e147dd47cb47c347bf47b147a54799478947874783477d4771476f475d4751474d474b47394735472f472947234717470f470546f946e546df46d546d346cf46c946c746b146a9469d468d468b4681467f467b4679465d46454643463d4639463346274625461346094603460145f745f545ef45e345d945c745bb45af45ad45a3458f457f457d4577456145554553454945414531452b45134511450544fb44f944db44d744c944bf44bd44ad44ab44a544a1448f4483446f4465445944534451444b4445443f443b442944234417440b440943f943f143ed43eb43e743e143cf43c743bd43b543af43a943a54393438d438b43694357434f43394337433343274325431f430f430742f142e342dd42d342cb42c542b5429d42974291428942854283427d42734261425b425542534243422f42294223421f42194207420541f941f341ef41e741cb41bf41bd41b741ab4193417b4177416b41654159413f413b41354133412141154111410b410940f940f740eb40df40db40bd40b740b140a940a340914087406d40674061405d40454043403f4031402b40254021401b3ffd3ff13feb3fe93fdd3fd33fcd3fbf3fad3f913f8b3f7d3f793f673f653f5f3f593f413f3d3f3b3f373f0d3f0b3eff3eef3ee73ee13edb3ed73ec93ec53ec33ebf3ebd3eb93ea13e873e813e773e653e633e573e413e333e2f3e293e233e1d3e113e0f3e093e053df33dcf3dc93dc13dbb3db53daf3dab3d9d3d973d913d853d7b3d793d753d733d6f3d433d3f3d373d333d2d3d213d1f3d1b3d193d0d3d033cf73cf13cdf3cdd3cd13cc73cbf3cb53ca73c973c893c853c713c6b3c653c5b3c533c4f3c433c353c293c1f3c173c113c0d3c013bff3bf53be33be13bd73bd13bcb3bc33bb93bb73bad3ba73ba53b9f3b9b3b893b813b7b3b713b5f3b593b533b453b393b2d3b233b213b1b3b113b033afd3af33aeb3ae53ae13ad53acd3ab73aa93aa53a873a793a6d3a673a633a5b3a513a4b3a313a2b3a273a1f3a153a133a0339fb39ef39eb39e539dd39cd39bf39bb39b339af39a739a1399b39953991398b3983397d3979396b395b394d3941393d392f392939253923391d390138ff38e338e138dd38d738d538cf38c938c538b738a73899388f387d3871386f3865385f38573853384b38473841383538333821380b380537f737f337f137df37d537c937ab37a937a3378d377f37753761375d374f37493745373f371b37073703370136f736e936e336d136cd36bb36b936af36ad368f368b366d366b366136593653364f364d363b363736353631362336113607360535ef35e735dd35d535c335bf35bd35b735a1359b3599358f358d3581357d357b35773571356f356535513541353b3533352d351d3517350934ff34f134e134d334c934bb34af34a5349d34973491348b3481346d346934633457345534453437341b34193413340f340133fd33f133eb33d333cb33c133b933ad33a333a13383337f33793373336b3367335f335b334733413335332f332b3325330732f932f332ed32e932d132cf32cb32c932b732b332ad32a7329f3299328d327b32773275326f326b3263325d325932353229321d32173215320931ff31f731ed31db31d531c731c331b131a9319f31993191317f3173316d31673161315d314b314531433139312d3127312131193109310330fd30fb30ef30e530df30d730d130cb30c730bf30b930a930a3309530913085307d307930713067305b30593055303b303730293023300d30012ff92ff52fed2fe72fdd2fdb2fd12fcf2fc32fb32fab2fa52f832f812f7d2f752f6f2f572f512f4d2f4b2f452f412f292f272f112f0b2f092f052eeb2ee72ed32ecd2ec32ec12eb72eb12ea52ea32e9d2e972e932e852e7f2e792e6f2e5b2e572e3f2e392e372e332e2d2e252e1f2e192e0d2e072e032e012ddf2dd32dc72dc52db52db32da92da12d9d2d892d712d652d612d4d2d492d432d3b2d1f2d1d2d072cff2cef2ce92ce32ce12cdb2ccf2ccb2cb72cb32cad2c9f2c932c872c812c772c692c592c572c412c392c352c2f2c232c172c0f2c092bfd2bf92bf32beb2be72bcd2bbd2ba92ba52ba32b992b972b8d2b7b2b6f2b6d2b692b552b4f2b4b2b3f2b3d2b332b312b272b132afb2af12aeb2ae32add2acd2ac52abb2ab92a9d2a972a8b2a892a832a732a6d2a6b2a652a5f2a552a4f2a2f2a252a1d2a132a0129f329ed29e929e329d729d529c329bf29ab29a729a1299b298f298729832975296f29692965295d2947293f2923292129112905290328f728ed28df28db28d928d528c128bd28bb289f28972881287528672861285d285b28512849283f283d28312821281f281b2813280d2807280327ef27e327d127c527c127b927b327af27a7279d279b2795277f27772773276d276b275f27552753274d273727352719271726f526ef26dd26d526cb26c926c326b326ad269f269b268f26832681267b266f2669266526592653264b263f263b2635262926272615260f260b260525f925f725e125d925cf25cd25bd25b125ab259f259d25972593258d25812573254f254b2543253d25312527251925132507250124fb24f724f524df24dd24d924d724cd24cb24c524bb24b524af24a1249b2485247f247d2479246b2467245f244d24432441243d242924192417240b240523f923f323ef23e323dd23d523c923c523bf23b123ad23a72395238f2383236b2363235923532351234523352333232f23292327230b2309230322f722ed22e522e122db22bd22b722a3229f229d229122872285227f2275227322672263224f224b22392231222b22252221221b220f2209220321fb21f521f121e921e521dd21d721c721c121b521b321af21a1219721952185217d2173215f215b2159214f2149214121352113210d20ff20fb20ef20ed20e720e320c520c320b920b120ab20a12089207d2077206920652063205f2051204d20472033202d20292027201d201b20111fff1ff31feb1fe71fe11fd31fbb1fb51faf1fa51f9d1f991f971f911f851f7b1f751f671f511f4b1f491f391f1b1f0f1f0d1f011efd1ef71eef1ee31edd1ecb1ec71ec51ec11ebb1ead1ea11e951e8f1e891e711e6d1e4f1e4d1e491e3d1e2f1e2b1e251e171e131e0b1e071e011df91df51de11ddb1dd71dc51db71db31da71da51d9f1d991d951d891d871d7d1d7b1d751d711d691d631d5d1d531d4b1d411d3f1d391d351d231d211d1b1d091cf91cf31ce11cc91cb71cb51ca51ca31c991c8d1c8b1c811c731c551c4f1c4b1c451c3d1c331c2d1c2b1c271c191c131c091bf71bef1bd91bd71bd11bc51bbf1ba71b9d1b911b831b7f1b731b6b1b651b591b551b4f1b471b411b3b1b371b311b2f1b251b231b051aff1afb1af31ae31ad71ad51acf1ac91ab91ab11aad1aab1aa71a931a891a871a7d1a7b1a6b1a691a511a4d1a3f1a351a2f1a2d1a231a211a171a111a051a0319fd19ed19db19cf19c719b519b119ab19a919a319991997199319811979195b19511949194519331931191b191518fd18f518eb18e518df18d918d718d118c718c118b918b318ad18a7189d189b188f1885187f187d1877187118671855184d18491843183b18371835181d1813180717ff17f517f317e917e117d517cb17c917bf17b917b317a5179f179b1795178d177b17771763175d1741173317271723170f170916f916f716ed16eb16e516e116db16d916d316cf16c316bd16b516af16a9169f169716931675166f166d16691655164f1645163d163916331625161b161916151613160f1609160715f715d715cd15c515c115bb15b5159b15971591158f1583157f157d156b15671565155f154915431541153d1537152b15291525151f15171511150b150514e714e314d514cb14bd14b714b114a1149f1499148d14751471146f146b1459144d1445143b1433142f1421141b13ff13f913f313ed13eb13df13d913d513c313bb13af139f139d13931391138b

private def lane (x : ℕ) : ℕ := (x+5)/6 + (x+1)/6
private def arg (i : ℕ) : ℕ := 3*i+1+i%2
private def word (i : ℕ) : ℕ := (prefixTable >>> (79*i)) % 604462909807314587353088
private def rank (x : ℕ) : ℕ :=
  let l := lane x
  let w := word (l/63)
  w % 65536 + weight ((w >>> 16) % (1 <<< (l%63)))

private def pv (i : ℕ) := (supply >>> (16*i)) % 65536
private def s2 (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => rank (x/pv i) + s2 x i

private def qr (i : ℕ) := (word i >>> 16) % 2^63
private def start (i : ℕ) := word i % 65536

private def smallMask : ℕ :=
  let D := 900
  let S := (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)
  ((List.range D).filter (fun p => S.testBit p)).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(783800/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^783800-1) ^^^ 3)

private lemma smallBit {i : ℕ} (h : i < 783800) :
    smallMask.testBit i = true ↔ Nat.Prime i := by
  simpa only [Nat.zero_add, smallMask] using prime_mask (N:=783800) (D:=900) (by decide) (by decide) i h

private def link (j : ℕ) :=
  let bits := qr j
  let m := (smallMask >>> (189*j)) % 2^191
  decide (start j + weight bits = start (j+1)) &&
    (List.range 63).all (fun i => bits.testBit i == m.testBit (3*i+1+(j+i)%2))

private def countTo (x : ℕ) := Nat.count Nat.Prime (x+1)
private def bank (x : ℕ) := Nat.count (fun i => Nat.Prime (arg i)) x

private lemma count_eq {x : ℕ} (hx : 3 ≤ x) : countTo x = 2 + bank (lane x) := by
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ x hx ih =>
    unfold countTo at *
    rw [Nat.count_succ,ih]
    by_cases h : (x+1)%6 = 1 ∨ (x+1)%6 = 5
    · have e : lane (x+1) = lane x + 1 := by unfold lane; omega
      have t : arg (lane x) = x+1 := by unfold arg lane; omega
      unfold bank
      rw [e,Nat.count_succ,t,Nat.add_assoc]
    · have e : lane (x+1) = lane x := by unfold lane; omega
      have np : ¬Nat.Prime (x+1) := by
        intro hp
        have hd : 2 ∣ x+1 ∨ 3 ∣ x+1 := by omega
        rcases hd with hd|hd <;> rcases hp.eq_one_or_self_of_dvd _ hd with e|e <;> omega
      rw [if_neg np,add_zero,e]

private lemma tailcount (h : ∀ j < 4147, link j = true) {k r : ℕ}
    (hk : k < 4147) (hr : r ≤ 63) :
    weight ((word k >>> 16) % 2^r) + bank (63*k) = bank (63*k+r) := by
  have lt : (word k >>> 16) % 2^r < 2^63 := (Nat.mod_lt _ (by positivity)).trans_le
    (Nat.pow_le_pow_right (by decide) hr)
  rw [weight_eq lt, Nat.add_comm]
  have he : bank (63*k+r) = bank (63*k) +
      Nat.count (fun i => Nat.Prime (arg (63*k+i))) r := by
    clear hr lt
    induction r with
    | zero => simp
    | succ r ih =>
      unfold bank at *
      rw [← add_assoc, Nat.count_succ, Nat.count_succ (fun i => Nat.Prime (arg (63*k+i))),ih,
          Nat.add_assoc]
  rw [he]; congr 1
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  congr 1
  ext i
  simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_iff]
  by_cases hi : i < r
  · have hi' : i < 63 := by omega
    have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (h k hk)).2 i (List.mem_range.mpr hi')
    simp only [beq_iff_eq, qr, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      decide_eq_true hi', Bool.true_and] at hh
    have ne : 3*i+1+(k+i)%2 < 191 := by omega
    rw [decide_eq_true ne, Bool.true_and] at hh
    have eq : arg (63*k+i) = 189*k+(3*i+1+(k+i)%2) := by unfold arg; omega
    rw [Nat.testBit_shiftRight, hh, eq,smallBit (by omega)]
    simp [hi,hi']
  · simp [hi]

private lemma rank_eq (h : ∀ j < 4147, link j = true) {x : ℕ}
    (hx : 3 ≤ x) (hu : x ≤ 783600) : rank x = countTo x := by
  have hinit (j : ℕ) (hj : j ≤ 4147) : start j = 2 + bank (63*j) := by
    induction j with
    | zero => decide +kernel
    | succ j ih =>
      have hh : start j + weight (qr j) = start (j+1) :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (h j hj)).1
      have hv := tailcount h (k:=j) hj (r:=63) le_rfl
      rw [← hh, ih (by omega), Nat.mul_succ, ← hv]
      unfold qr
      omega
  have bound : lane x / 63 < 4147 := by unfold lane; omega
  have he := tailcount h bound (r:=lane x%63) (by omega)
  rw [Nat.div_add_mod] at he
  rw [count_eq hx,←he]
  simp only [rank, Nat.shiftLeft_eq,one_mul]
  have hi := hinit _ bound.le
  unfold start at hi
  omega

private def valid (i : ℕ) :=
  decide (5000 ≤ pv i ∧ pv i < 65536 ∧ rank (pv i) = 670+i ∧ rank (pv i-1) = 669+i)

private lemma rank_before {i : ℕ} (hv : ∀ i < 5620, valid i = true)
    (hr : ∀ x : ℕ, 3 ≤ x → x ≤ 783600 → rank x = countTo x) (hi : i < 5620) :
    5000 ≤ pv i ∧ pv i < 65536 ∧ Nat.Prime (pv i) ∧ Nat.count Nat.Prime (pv i) = 669+i := by
  obtain ⟨ha,hb,hc,hd⟩ := of_decide_eq_true (hv i hi)
  rw [hr _ (by omega) (by omega), countTo, Nat.count_succ] at hc
  rw [hr _ (by omega) (by omega), countTo, Nat.sub_add_cancel (by omega)] at hd
  exact ⟨ha,hb,by split at hc <;> first | assumption | omega,hd⟩

private abbrev Primes := ∀ i < 5620, 5000 ≤ pv i ∧ pv i < 65536 ∧
  Nat.Prime (pv i) ∧ Nat.count Nat.Prime (pv i) = 669+i

private lemma prime_lt {p q : ℕ} (hp : p.Prime) (hq : p < q) :
    Nat.count Nat.Prime p < Nat.count Nat.Prime q := by
  have h := Nat.count_monotone Nat.Prime hq
  rw [Nat.count_succ,if_pos hp] at h
  exact h

private abbrev Ranks := ∀ x : ℕ, 3 ≤ x → x ≤ 783600 → rank x = countTo x

private lemma pv_mono (hp : Primes) {i j : ℕ} (hij : i < j) (hj : j < 5620) :
    pv i < pv j := by
  by_contra! h
  have := Nat.count_monotone Nat.Prime h
  rw [(hp i (by omega)).2.2.2,(hp j hj).2.2.2] at this
  omega

private lemma all_pv (hp : Primes) {p : ℕ} (h : Nat.Prime p) (hl : 5000 ≤ p) (hu : p < 62600) :
    ∃ i < 5620, pv i = p := by
  have eq : pv 0 = 5003 := by decide +kernel
  have last : 62600 < pv 5619 := by decide +kernel
  have l : pv 0 ≤ p := by
    have a : p ≠ 5000 := by rintro rfl; exact (by norm_num : ¬ Nat.Prime 5000) h
    have b : p ≠ 5001 := by rintro rfl; exact (by norm_num : ¬ Nat.Prime 5001) h
    have c : p ≠ 5002 := by rintro rfl; exact (by norm_num : ¬ Nat.Prime 5002) h
    omega
  have low := Nat.count_monotone Nat.Prime l
  have high := prime_lt h (hu.trans last)
  rw [(hp 0 (by decide)).2.2.2] at low
  rw [(hp 5619 (by decide)).2.2.2] at high
  let i := Nat.count Nat.Prime p - 669
  have hi : i < 5620 := by unfold i; omega
  refine ⟨i,hi,?_⟩
  have he : Nat.count Nat.Prime (pv i) = Nat.count Nat.Prime p := by
    rw [(hp i hi).2.2.2]; unfold i; omega
  exact le_antisymm (le_of_not_gt (fun e => (prime_lt h e).ne he.symm))
    (le_of_not_gt (fun e => (prime_lt (hp i hi).2.2.1 e).ne he))

private def row (x i : ℕ) := countTo (x / pv i) - (669+i)
private def pairs (x : ℕ) := ∑ i ∈ range 5620, row x i
private def rough (x : ℕ) := 5000 ≤ x.minFac
instance (x : ℕ) : Decidable (rough x) := inferInstanceAs (Decidable (5000 ≤ x.minFac))

private lemma row_next (hp : Primes) {x i : ℕ} (hi : i < 5620) :
    row (x+1) i = row x i +
      if x.succ.minFac = pv i ∧ Nat.Prime (x.succ / pv i) ∧ pv i ≤ x.succ / pv i
        then 1 else 0 := by
  obtain ⟨hl,hu,hpr,hr⟩ := hp i hi
  have hpos : 0 < pv i := by omega
  unfold row countTo
  by_cases hd : pv i ∣ x+1
  · let q := (x+1) / pv i
    have hmul : q * pv i = x+1 := Nat.div_mul_cancel hd
    have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hpos
    have hprev : x / pv i + 1 = q := by
      have h1 := (Nat.div_lt_iff_lt_mul hpos).mpr (show x < q*pv i by omega)
      have h2 : (q-1)*pv i ≤ x := by rw [Nat.sub_mul,one_mul]; omega
      have := (Nat.le_div_iff_mul_le hpos).mpr h2
      omega
    change Nat.count Nat.Prime (q+1) - _ = _ + if (x+1).minFac = pv i ∧ Nat.Prime q ∧ pv i ≤ q then 1 else 0
    rw [hprev, Nat.count_succ]
    by_cases hb : pv i ≤ q
    · have hle := Nat.count_monotone Nat.Prime hb
      by_cases hprime : Nat.Prime q
      · have he : (x+1).minFac = pv i := by
          have hmin := Nat.minFac_le_of_dvd hpr.one_lt hd
          have h0 := Nat.minFac_prime (show x+1 ≠ 1 by nlinarith)
          have h1 := Nat.minFac_dvd (x+1)
          rw [←hmul] at h1
          rw [←hmul] at hmin h0 ⊢
          rcases h0.dvd_mul.mp h1 with h|h
          · exact le_antisymm hmin (hb.trans ((hprime.eq_one_or_self_of_dvd _ h).resolve_left h0.ne_one).symm.le)
          · exact (hpr.eq_one_or_self_of_dvd _ h).resolve_left h0.ne_one
        rw [if_pos hprime,if_pos ⟨he,hprime,hb⟩]; omega
      · simp [hprime]
    · have hle := Nat.count_monotone Nat.Prime (Nat.lt_of_not_ge hb)
      rw [Nat.count_succ] at hle
      rw [if_neg (fun h : (x+1).minFac = pv i ∧ Nat.Prime q ∧ pv i ≤ q => hb h.2.2)]
      omega
  · have hq : (x+1) / pv i = x / pv i := by
      have hq1 := Nat.div_mul_le_self (x+1) (pv i)
      have hq2 : (x+1) / pv i * pv i ≠ x+1 := fun e => hd ⟨(x+1)/pv i, by rw [Nat.mul_comm, e]⟩
      exact le_antisymm ((Nat.le_div_iff_mul_le hpos).mpr (by omega)) (Nat.div_le_div_right (by omega))
    rw [if_neg (fun h : x.succ.minFac = pv i ∧ Nat.Prime (x.succ / pv i) ∧ pv i ≤ x.succ / pv i => hd (h.1 ▸ Nat.minFac_dvd (x+1))),hq,add_zero]

private lemma pair_next (hp : Primes) {n : ℕ} (hn : 3000000 ≤ n) (hu : n < 3918000000) :
    pairs n + Nat.count Nat.Prime (n+1) =
    pairs (n-1) + Nat.count Nat.Prime n + if rough n then 1 else 0 := by
  let E := fun i => if n.minFac = pv i ∧ Nat.Prime (n / pv i) ∧ pv i ≤ n / pv i then 1 else (0 : ℕ)
  have add : pairs n = pairs (n-1) + ∑ i ∈ range 5620, E i := by
    unfold pairs
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun i hi => ?_)
    have h := row_next hp (x:=n-1) (mem_range.mp hi)
    dsimp [E]; simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ n by omega)] at h
    exact h
  rw [add,Nat.count_succ]
  by_cases h : Nat.Prime n
  · have h1 : rough n := by unfold rough; rw [h.minFac_eq]; omega
    have hz : ∑ i ∈ range 5620, E i = 0 := by
      apply sum_eq_zero
      intro i hi
      have hi' := (hp i (mem_range.mp hi)).2.1
      simp [E,h.minFac_eq,show n ≠ pv i by omega]
    rw [hz,if_pos h,if_pos h1]; omega
  rw [if_neg h]
  by_cases hs : rough n
  · rw [if_pos hs]
    have p := Nat.minFac_prime (show n ≠ 1 by omega)
    have pl : 5000 ≤ n.minFac := hs
    have psq := Nat.minFac_sq_le_self (show 0 < n by omega) h
    obtain ⟨i,hi,e⟩ := all_pv hp p pl (by nlinarith)
    have hq : n.minFac ≤ n / n.minFac := (Nat.le_div_iff_mul_le p.pos).mpr (by rwa [←sq])
    have hq' : Nat.Prime (n / n.minFac) := by
      by_contra hh
      have hd := Nat.minFac_dvd (n / n.minFac)
      have hd' := hd.trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd n))
      have hp' := (Nat.minFac_prime (show n / n.minFac ≠ 1 by omega)).two_le
      have hf := Nat.minFac_le_of_dvd hp' hd'
      have hh' := Nat.minFac_sq_le_self (show 0 < n / n.minFac by omega) hh
      have le : 5000*5000 ≤ n / n.minFac := by nlinarith
      have := Nat.mul_le_mul le pl
      rw [Nat.div_mul_cancel (Nat.minFac_dvd n)] at this
      omega
    have ho : ∑ j ∈ range 5620, E j = 1 := by
      rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
      · simp [E,e,hq',hq]
      intro j hj hj'
      have ne : n.minFac ≠ pv j := by
        intro h'
        have := (hp j (mem_range.mp hj)).2.2.2
        rw [← h',← e,(hp i hi).2.2.2] at this
        omega
      simp [E,ne]
    rw [ho]; omega
  · have hz : ∑ i ∈ range 5620, E i = 0 := by
      apply sum_eq_zero
      intro i hi
      have hi' := (hp i (mem_range.mp hi)).1
      unfold rough at hs
      simp [E, show n.minFac ≠ pv i by omega]
    rw [hz,if_neg hs]; omega

private def corr (x k : ℕ) : ℕ := s2 x k - (669*k + k*(k-1)/2)

private def goodK (x k : ℕ) := k < 5620 ∧ x < pv k * pv k ∧
    (k=0 ∨ pv (k-1)*pv (k-1) ≤ x)

private lemma corr_eq (hp : Primes) (hr : Ranks) {x k : ℕ} (hu : x < 3918000000)
    (hk : goodK x k) : corr x k = pairs x := by
  obtain ⟨hk,hq,hl⟩ := hk
  have hpq (i : ℕ) (hi : i < k) : pv i ≤ x / pv i := by
    apply (Nat.le_div_iff_mul_le (hp i (by omega)).2.2.1.pos).mpr
    have le : pv i ≤ pv (k-1) := by
      rcases (show i ≤ k-1 by omega).lt_or_eq with he|he
      · exact (pv_mono hp he (by omega)).le
      rw [he]
    exact (Nat.mul_le_mul le le).trans (hl.resolve_left (by omega))
  have hz : pairs x = ∑ i ∈ range k, row x i := by
    symm
    refine sum_subset (range_mono hk.le) ?_
    intro i hi hin
    have hi' := mem_range.mp hi
    have he : k ≤ i := Nat.le_of_not_gt (fun h => hin (mem_range.mpr h))
    have hw : pv k ≤ pv i := by
      rcases he.lt_or_eq with e|e
      · exact (pv_mono hp e hi').le
      rw [e]
    have hv := (Nat.div_lt_iff_lt_mul (hp i hi').2.2.1.pos).mpr (hq.trans_le (Nat.mul_le_mul hw hw))
    have e := Nat.count_monotone Nat.Prime hv
    rw [(hp i hi').2.2.2] at e
    exact Nat.sub_eq_zero_of_le e
  have he (j : ℕ) (hj : j ≤ k) : s2 x j = (∑ i ∈ range j, row x i) + (669*j + j*(j-1)/2) := by
    induction j with
    | zero => simp [s2]
    | succ j ih =>
      have l := hpq j hj
      have hj' := hp j (by omega)
      have hll := hj'.1
      have hur : x / pv j ≤ 783600 := by
        have := Nat.div_mul_le_self x (pv j)
        nlinarith
      have e := Nat.count_monotone Nat.Prime (show pv j ≤ x / pv j + 1 by omega)
      rw [hj'.2.2.2] at e
      have htri : j.succ*(j.succ-1) = j*(j-1)+2*j := by
        cases j <;> simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.zero_sub]
        ring
      rw [s2, ih (by omega), sum_range_succ,htri,hr _ (by omega) hur]
      unfold row countTo
      omega
  unfold corr
  rw [he _ le_rfl,hz,Nat.add_sub_cancel]

private def mass (a : ℕ) := Nat.count Nat.Prime a + pairs (a-1)

private lemma mass_at (hp : Primes) {a : ℕ} (ha : 3000000 ≤ a) (hu : a < 3918000000) :
    mass (a+1) = mass a + if rough a then 1 else 0 := by
  unfold mass; rw [Nat.add_sub_cancel]
  have := pair_next hp ha hu
  omega


/- The two-residue sieve below adapts @ksepehr's PR #272451, commit
4ca629a8a8b4e614887d41d2c71a0dc2d2064008. The predicate now counts
rough integers including semiprimes, so only 667 primes are needed. -/
namespace Wheel
/-- Double the number of repeats at every step. -/
def bands (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let x := bands d k
    x ||| (x <<< (d <<< k))

def stripeFor (n d : ℕ) := bands d ((n/d+1).log2+1)

theorem bands_bit {d : ℕ} (hd : 0 < d) (k j : ℕ) :
    (bands d k).testBit j = true ↔ j < d*2^k ∧ d ∣ j := by
  induction k generalizing j with
  | zero =>
    rw [bands,Nat.testBit_one_eq_true_iff_self_eq_zero,pow_zero,mul_one]
    exact ⟨fun e => e.symm ▸ ⟨hd,dvd_zero _⟩,fun h => Nat.eq_zero_of_dvd_of_lt h.2 h.1⟩
  | succ k ih =>
    rw [bands,Nat.testBit_or, Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_iff,Nat.shiftLeft_eq,ih,ih,pow_succ,← mul_assoc]
    have hdv : d ∣ d*2^k := dvd_mul_right _ _
    constructor
    · rintro (⟨a,b⟩|⟨a,b,c⟩)
      · exact ⟨by omega,b⟩
      · exact ⟨by omega,by simpa [Nat.sub_add_cancel a] using Nat.dvd_add c hdv⟩
    · rintro ⟨a,b⟩
      by_cases h : j < d*2^k
      · exact Or.inl ⟨h,b⟩
      · exact Or.inr ⟨by omega,by omega,Nat.dvd_sub b hdv⟩

lemma stripeFor_bit {d S x : ℕ} (hd : 0 < d) (hx : x < S+d) :
    (stripeFor S d).testBit x = true ↔ d ∣ x := by
  rw [stripeFor,bands_bit hd,and_iff_right_iff_imp]
  intro
  have h := Nat.lt_log2_self (n:=S/d+1)
  have h' := Nat.mul_le_mul_left d h
  rw [Nat.mul_succ,Nat.mul_succ] at h'
  exact hx.trans_le (by have := Nat.lt_mul_div_succ S hd; rw [Nat.mul_succ] at this; omega)

/-- A word stores a prime and the inverse of six modulo that prime. -/
def composites (ps : List ℕ) (a S r : ℕ) : ℕ :=
  ps.foldl (fun (B c : ℕ) =>
    let p := c%65536
    let v := c/65536
    let M := stripeFor S p >>> ((a + r*v)%p)
    B ||| M) 0

def correct (ps : List ℕ) (D : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → 5 ≤ p → p < D → ∃ c ∈ ps, p=c%65536) ∧
  (∀ c ∈ ps, 5 ≤ c%65536 ∧ c%65536 < D ∧ 6*(c/65536) ≡ 1 [MOD c%65536])

lemma progression {p v : ℕ} (he : 6*v ≡ 1 [MOD p]) (a r i : ℕ) :
    p ∣ (a+r*v)%p+i ↔ p ∣ 6*(a+i)+r := by
  have m : p ∣ (a+r*v)%p+i ↔ p ∣ a+r*v+i := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod,Nat.dvd_iff_mod_eq_zero]
  rw [m]
  have hm : 6*(a+r*v+i) ≡ 6*(a+i)+r [MOD p] := by
    convert (he.mul_left r).add_left (6*(a+i)) using 1 <;> ring
  have hn : (6*(a+i)+r)*v ≡ a+r*v+i [MOD p] := by
    convert (he.mul_left (a+i)).add_right (r*v) using 1 <;> ring
  constructor
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right h 6)))
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (hn.symm.trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left h v)))

lemma nonsmall {a i r p : ℕ} (hr : r=1 ∨ r=5) (hp : Nat.Prime p)
    (hd : p ∣ 6*(a+i)+r) : 5 ≤ p := by
  have := hp.two_le
  have h : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  by_contra! e
  have h' : p = 2 ∨ p = 3 := by omega
  rcases h' with rfl|rfl <;> omega

theorem comp_spec {ps : List ℕ} {a S i r : ℕ} (hc : correct ps 5000)
    (ha : 5000 ≤ 6*a)
    (hr : r=1 ∨ r=5) (hi : i < S) :
    (composites ps a S r).testBit i = false ↔ rough (6*(a+i)+r) := by
  have aux (l : List ℕ) (hl : ∀ c ∈ l, 5 ≤ c%65536 ∧ c%65536 < 5000 ∧
      6*(c/65536) ≡ 1 [MOD c%65536]) (B : ℕ) :
      (l.foldl (fun (B c : ℕ) =>
        let p := c%65536
        let v := c/65536
        let M := stripeFor S p >>> ((a + r*v)%p)
        B ||| M) B).testBit i = false ↔
      B.testBit i = false ∧ ∀ c ∈ l, ¬ c%65536 ∣ 6*(a+i)+r := by
    induction l generalizing B with
    | nil => simp
    | cons c l ih =>
      obtain ⟨h5,_,he⟩ := hl c List.mem_cons_self
      have hp : 0 < c % 65536 := by omega
      have hs := Nat.mod_lt (a+r*(c/65536)) hp
      have hit : ((stripeFor S (c%65536)) >>> ((a+r*(c/65536))%(c%65536))).testBit i = true ↔
          c%65536 ∣ 6*(a+i)+r := by
        rw [Nat.testBit_shiftRight,stripeFor_bit hp (by omega),progression he]
      rw [List.foldl_cons,ih (by exact fun z hz => hl z (List.mem_cons_of_mem c hz)),
        List.forall_mem_cons,Nat.testBit_or,Bool.or_eq_false_iff,← hit]
      simp [and_assoc]
  unfold composites
  rw [aux ps hc.2, Nat.zero_testBit,eq_self,true_and]
  constructor
  · intro hn
    unfold rough
    by_contra! h
    have hlow : 2 ≤ 6*(a+i)+r := by omega
    have hp := Nat.minFac_prime (show 6*(a+i)+r ≠ 1 by omega)
    have hdiv := Nat.minFac_dvd (6*(a+i)+r)

    obtain ⟨c,hm,he⟩ := hc.1 _ hp (nonsmall hr hp hdiv) h
    exact hn c hm (he ▸ hdiv)
  · intro h c hm hv
    obtain ⟨h5,hD,_⟩ := hc.2 c hm
    exact hD.not_ge (h.trans (Nat.minFac_le_of_dvd (by omega) hv))

def primeBits (ps : List ℕ) (a S r : ℕ) : ℕ :=
  let m := 2^S-1
  m ^^^ (m &&& composites ps a S r)

lemma bits_spec {ps : List ℕ} {a S i r : ℕ} (hc : correct ps 5000)
    (ha : 5000 ≤ 6*a)
    (hr : r=1 ∨ r=5) (hi : i < S) :
    (primeBits ps a S r).testBit i = true ↔ rough (6*(a+i)+r) := by
  simp only [primeBits,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_two_pow_sub_one,
    decide_eq_true hi,Bool.true_and,Bool.true_xor,Bool.not_eq_true']
  exact comp_spec hc ha hr hi

/-- The length of the first class is (n+4)/6 and that of the second is n/6. -/
lemma split6 (hp : Primes) (a n : ℕ) (ha : 3000000 ≤ 6*a) (hu : 6*a+n ≤ 3918000000) :
    mass (6*a+n) = mass (6*a) +
    Nat.count (fun i => rough (6*(a+i)+1)) ((n+4)/6) +
    Nat.count (fun i => rough (6*(a+i)+5)) (n/6) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, mass_at hp (by omega) (by omega),ih (by omega)]
    rcases show n%6 = 1 ∨ n%6 = 5 ∨ n%6 = 0 ∨ n%6 = 2 ∨ n%6 = 3 ∨ n%6 = 4 by omega with h|h|h
    · rw [show (n+1+4)/6=(n+4)/6+1 by omega,show (n+1)/6=n/6 by omega,
        Nat.count_succ (fun i => rough (6*(a+i)+1)), show 6*(a+(n+4)/6)+1=6*a+n by omega]
      omega
    · rw [show (n+1+4)/6=(n+4)/6 by omega, show (n+1)/6=n/6+1 by omega,
        Nat.count_succ (fun i => rough (6*(a+i)+5)),show 6*(a+n/6)+5=6*a+n by omega]
      exact Nat.add_assoc _ _ _
    · have hn : ¬ rough (6*a+n) := by
        intro hp
        have ht : 2 ∣ 6*a+n ∨ 3 ∣ 6*a+n := by omega

        unfold rough at hp
        rcases ht with h|h
        · have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) h; omega
        · have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) h; omega
      rw [if_neg hn,add_zero,show (n+1+4)/6=(n+4)/6 by omega,show (n+1)/6=n/6 by omega]

def pop (b n : ℕ) : ℕ :=
  let x := b % 2^n
  let L := n/16+1
  let mask := ((2^16)^L - 1) / (2^16 - 1)
  ((List.range 16).map (fun r => ((x >>> r) &&& mask) % 65535)).sum

lemma pop_spec {b n S : ℕ} {p : ℕ → Prop} [DecidablePred p] (hS : S ≤ 1000000)
    (hn : n ≤ S) (hb : ∀ i < S, b.testBit i = true ↔ p i) :
    pop b n = Nat.count p n := by
  unfold pop
  rw [columns _ _ (by omega),Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_iff]
  by_cases hi : i < n
  · rw [hb i (hi.trans_le hn)]
    simp [hi,show i < 16*(n/16+1) by omega]
  · simp [hi]

def segment (ps : List ℕ) (a S n : ℕ) : ℕ :=
  pop (primeBits ps a S 1) ((n+4)/6) + pop (primeBits ps a S 5) (n/6)

theorem segment_spec {ps : List ℕ} {a S n : ℕ} (hp : Primes) (hc : correct ps 5000)
    (ha : 3000000 ≤ 6*a) (hb : 6*a+n ≤ 3918000000)
    (hs : S ≤ 1000000) (hn : n ≤ 6*S) :
    mass (6*a+n) = mass (6*a) + segment ps a S n := by
  have h₁ := pop_spec (p:=fun i => rough (6*(a+i)+1)) hs (by omega : (n+4)/6 ≤ S)
    (fun _ hi => bits_spec hc (by omega) (Or.inl rfl) hi)
  have h₅ := pop_spec (p:=fun i => rough (6*(a+i)+5)) hs (by omega : n/6 ≤ S)
    (fun _ hi => bits_spec hc (by omega) (Or.inr rfl) hi)
  rw [split6 hp a n ha hb,segment,h₁,h₅,add_assoc]

def hits (ps : List ℕ) : ℕ := ps.foldl (fun m c => m ||| (1 <<< (c%65536))) 12

lemma hits_spec {ps : List ℕ} {i : ℕ} (hi : 5 ≤ i)
    (hv : (hits ps).testBit i=true) : ∃ c ∈ ps, i=c%65536 := by
  have aux (l : List ℕ) (m : ℕ) (h : (l.foldl (fun m c => m ||| (1 <<< (c%65536))) m).testBit i=true) :
      m.testBit i=true ∨ ∃ c ∈ l, i=c%65536 := by
    induction l generalizing m with
    | nil => exact Or.inl h
    | cons c l ih =>
      rcases ih _ h with hm|⟨j,hj,he⟩
      · rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
          decide_eq_true_iff,Nat.testBit_one_eq_true_iff_self_eq_zero] at hm
        rcases hm with hm|⟨h₁,h₂⟩
        · exact Or.inl hm
        · exact Or.inr ⟨c,List.mem_cons_self,by omega⟩
      · exact Or.inr ⟨j,List.mem_cons_of_mem c hj,he⟩
  apply (aux ps 12 hv).resolve_left
  have hl : 12 < 2^i := lt_of_lt_of_le (by decide : 12 < 2^5)
    (Nat.pow_le_pow_right (by decide) hi)
  rw [Nat.testBit_eq_false_of_lt hl]
  decide

def basic (D : ℕ) : ℕ :=
  (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)

lemma supply_ok {ps : List ℕ} {D : ℕ} (hl : D ≤ 65536) (hp : basic D = hits ps)
    (hv : ps.all (fun c => decide (5 ≤ c%65536 ∧ c%65536 < D ∧
      6*(c/65536) % (c%65536) = 1)) = true) : correct ps D := by
  constructor
  · intro p h h5 hD
    apply hits_spec h5
    rw [← hp]
    unfold basic
    apply (bit_sieve D (List.range' 2 254) _ _ hD).mpr h
    · intro q hq hsq
      have ht := hq.two_le
      have hx : q < 256 := by nlinarith
      exact List.mem_range'.mpr ⟨q-2, by omega, by omega⟩
    · intro q hq
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hq
      omega
  · intro c hc
    obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true (List.all_eq_true.mp hv c hc)
    exact ⟨h₁,h₂,h₃.trans (Nat.mod_eq_of_lt (by omega : 1 < c%65536)).symm⟩

/-- Field zero is least significant. The width is measured in bits. -/
def unpack (data width i : ℕ) := (data >>> (width*i)) % 2^width

def supplyList (data n : ℕ) := (List.range n).map (unpack data 32)

private def ds := supplyList 0x1046138710411381103c137b033d136d102d1369033c13671023135d101e13570338134f03371349100f134503361343033413370ffb132d0ff61327032f1319032d130d032c13070fd312fd0fba12df032312d10fab12cd0fa112c1032012bf031f12b90f9712b5031e12b30f9212af0f7e12970318128f0315127d0f6512790f601273031312710310125f030e1253030c1247030b12410f2e12370f2912310f24122b03071229030612230f1a121f0305121d0f0b120d0efc11fb0ef711f50ef211ef02fc11e70ede11d70ed911d10ecf11c502f611c302f211ab0eb611a702f111a50eb111a10eac119b02ed118d0e98118302eb118102e8116f02e7116902e611630e7a115f0e7511590e66114702e1114502df113902dd112d02dc112702d911150e34110b0e2f110502d510fd0e2010f302d310f10e1610e70dfd10c902cb10c102ca10bb0de910b102c810af0ddf10a502c610a302c5109d0dd0109302c310910dc6108702c110850dbc107b02bf107902be10730dad10690d9910510d8a103f02b5103d0d85103902b2102b02b110250d71102102b0101f0d62100f0d5810030d530ffd02aa0ffb02a80fef02a70fe90d350fd90d300fd302a30fd10d1c0fbb0d170fb5029e0fb3029d0fad029c0fa70d080fa3029b0fa102990f950cea0f7f02920f6b0cd60f670ccc0f5b028f0f59028e0f530cc20f4f028d0f4d028c0f470cb80f430ca90f3102870f290c9f0f2502840f170c8b0f0d02820f0b0c860f07027f0ef90c720eef027d0eed027a0edb02790ed50c590ed102760ec30c450eb902740eb702730eb10c2c0e9b0c270e950c220e8f026c0e870c130e7d02690e750c090e710c040e6b02650e5d0bf50e5902640e5702620e4b0bdc0e3b0bd70e350bd20e2f025c0e27025b0e210bc30e1d0bbe0e1702570e090baa0dff02550dfd0ba00df30b960de702510de50b8c0ddb0b870dd5024e0dd3024d0dcd0b7d0dc9024c0dc70b730dbd0b6e0db70b640dab02460da30b4b0d8d02420d8b0b460d8702410d850b410d81023f0d790b2d0d6902390d5502380d4f0b0a0d3f02350d3d0afb0d2d02320d2b0af10d2102300d1f022e0d130ae20d0f0ad80d03022b0d01022a0cfb0ace0cf70ac90cf10ac40ceb0abf0ce502260ce30aa60cc70a9c0cbb021f0cb90a970cb5021e0cb30a830c9d02190c950a790c9102170c8902160c8302140c770a600c730a5b0c6d0a510c6102100c5f0a4c0c5b020b0c410a290c3102080c2f0a1f0c2502030c1102020c0b0a060c0709fc0bfb09f70bf509ed0be901fb0be109e30bdd01f80bcf09d40bcb01f60bc309c50bb901f40bb709ac0b9b01ef0b9901ee0b9301ed0b8d099d0b8901ea0b7b01e80b6f097f0b6501e50b5d01e40b5701e30b5109660b4701e00b3f01dd0b2d094d0b2909480b2301da0b1b01d90b1509390b1101d60b0309200af301d30af1091b0aed09160ae701d10ae501cf0ad909020acf01cb0ac108f30abd01c90ab508e40aab01c70aa908da0a9f08d50a9901c40a9708d00a9301c20a8b01c10a8508c10a8101c00a7f08bc0a7b08b70a7508b20a6f01bc0a6708a80a6301bb0a61089e0a5701b70a4901b50a3d08850a3901b30a3108710a2101b00a1f01ae0a13085309fd084e09f701a909f501a809ef084409eb01a609e3083509d9082609c7019d09ad080d09a9080809a3019a099b0198098f0197098907ef098501940977019309710192096b0190095f018f095907c7095507c2094f018d094d07bd094907b80943018909350188092f07a4092b079f0925018609230185091d0786090701810905017f08f9077708f5077208ef076d08e9017b08e1076308dd017a08db075408cb017608c3074a08bf017508bd073b08ad017108a50170089f072c089b07180883070908710167086906fa085f0165085d06f5085906f008530163085106e108410160083f015e083306cd0829015c082706c80823015b0821015908150158080f06af0805015407f7069b07ed015207eb069107e1068c07db014e07d3068207cf014d07cd067d07c9067807c3014a07bb014907b5065a079f0145079d064b078d0142078b013f0779013e0773013d076d013b0761061e075701390755061907510138074f0614074b060f07450134073705f607270130071f012e071305dd070905d306fd012a06fb05ce06f705c906f105ba06df05b506d905b006d305ab06cd012106c5059c06bb011f06b9011d06ad058806a3011b06a10583069d056f068501160683056a067f0565067901110665054c065b05470655010e0653010d064d053d0649010c0647010b06410533063d0108062f0524062b01060623051a061f0104061701030611050b060d0506060704fc05fb00fe05f300fc05e700fa05db00f905d504d905d100f805cf04d405cb00f705c904ca05bf04c005b304bb05ad00f205ab04b605a700f0059f00ef059904a7059500ee059304a2058f00eb0581048e0577047f056500e5055d00e4055700e305510452052f044d052900dc052700da051b043e051700d90515043905110434050b00d7050900d60503042a04ff00d504fd00d204eb041104e1040704d5040204cf00cd04cd00cc04c700cb04c103f304bd03e904b100c704a900c604a300c5049d03d0049300c2048b03c1048100c0047f03ad046903a8046303a3045d00b9045500b8044f00b70449038f044500b60443038a043f037b042d0376042700b10425036c041b00af04190362040f035d040900ac0407035303fd00aa03fb00a903f5034903f1033f03e5033a03df00a403d700a303d100a203cb032603c7009f03b9009e03b3009d03ad030d03a9009b03a102fe03970098038f02f4038b0094037702e003730093037102db036d0090035f02cc035b008f035902c70355008c034702b3033d008a033b02ae03370089033502a4032b008703290085031d029003130081030502810301007f02f9027702f5027202ef007c02e7026802e3026302dd025e02d7007802cf024f02c5007502bd024002b3007202ab007102a5023102a102270295006e0293006d028d006c028702180283006b0281020e02770204026b0067026901ff026501fa025f01f5025900640257006302510062024b01e1024101dc023b005f0239005e0233005d022d01c8022301c3021d01b4020b00570209005501fd005401f701a001f3005201eb019601e7005001df004e01d3018201cf004d01cd017d01c9004b01c1004a01bb016e01b7016901b1004801af015f01a5004601a30155019900430191014b018d004101850040017f013c017b013701750132016f003c0167003b01610123015d003a015b011901510114014b0035013d0105013900340137010001330031012500ec011b002f011900e7011500e2010f002d010d002c0107002b0101002a00fb00c900f1002800ef002700e900bf00e5002600e300ba00df00b000d300a600c7002100c500a100c1002000bf009700b5001e00b3001d00ad001c00a7008800a30083009d007e0097001900950074008b0017008900160083006a007f00130071005b006d0012006b005600670011006500510061000f0059000e00530042004f003d0049000c0047003800430033003d000a003b000900350008002f0024002b00070029001f0025001a001f0005001d000400170010001300030011000b000d0002000b0006000700010005 667
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem correct_ds : correct ds 5000 := by
  apply supply_ok (by decide) (by decide +kernel) (by decide +kernel)
end Wheel
open Wheel

/- Square intervals and rank endpoints from PR #277466, commit
acf984429ea36c3910aa1eb71e42bdb85d292cd1, pruned and recomputed here.
For this range 96 inputs require an additional interval. We retain
66 such intervals and their 264 count points in the first 131 windows. -/
private def P := unpack 0x2ee25e052ee25ae21e8e2a611e8e291e1ce241991ce23f1018745f2118745c6e16b4c1cf16b4bf9c1549fb0b1549f83810a5534910a54f5e0fdb58c90fdb56a20f904cd50f904afa0f4ed5eb0f4ed46c0e8571ad0e856d200e6148190e61450c0e3d9c9b0e3d9b2a0dfefb210dfef8ae0d8463190d8460040c8e00f70c8e00040bd1ddbf0bd1dc180b1c09550b1c07ee0af547510af543f20ab0238f0ab021680a376e8d0a376d120a301c570a3019780a214ee10a214c5409e658c509e656c80996aa5f0996a8c60972daf50972d8000964978f0964954a09334ba909334a2e08fbdc7b08fbda2608e6f5ad08e6f3c408cb64b108cb634a08b027df08b0249a088795e50887948a0844e6a70844e2a808310ce508310c1e082a8097082a7e4e0816c6f50816c65a0810359b0810354607e2ea8107e2e88607dc54ff07dc536207b5fd0b07b5fb08078ff86f078ff6f60789ac490789a67607835a4f07835892076a4695076a43ae076403cf076402140739173d07391328072cdfa3072cde86070e79f7070e789c06fc900106fc8db006f05aad06f0542006e457eb06e456e806d2907906d28e4a06bad39706bad03206b4ff8306b4fd82069d2d8b069d2b4e0674b8cb0674b78e066925d3066923700647001d0646fdea063b87f9063b85480635e17d0635e03406304315063042c2061f7fbd061f7cc406148537061484ca060ee4cb060ee19405fe3c3905fe3b380269da150269d9ec019bc3cb019bc3bc0186694701866926014d7a33014d7a180136df8f0136df7c012479ef012479d200e7c1c700e7c19a00dd5d4100dd5d2800d97d8b00d97d7400d61c2300d61c1600cbb1cf00cbb19000c9d36d00c9d34c00c7f9c100c7f9ac00c4b8ab00c4b88e00be5be300be5bba00b1877f00b1877400a7b1ff00a7b1e4009e2b53009e2b44009c2185009c215600987fdf00987fc200922367009223580091c0070091bfde0090f8290090f806008dda2f008dda180089a4ab0089a4980087bef90087bed40086fdd70086fdbc008460470084603800816fbf00816fa40080541b00805406007edd57007edd48007d69fb007d69d0007b4135007b41280077b2a90077b2740076a42f0076a42600764ab500764a9800753cf500753cec0074e38b0074e38800727813007277fa00721e0700721df4007010ef007010de006e071d006e0708006db0d1006db086006d59eb006d59d2006c017f006c015e006bab45006bab2800695d2300695cf00068b52f0068b520006713470067133a00661cb100661c9400657491006574340064ce970064ce8a0063d9970063d97c006292bd0062928c00624203006241e60060f92b0060f90e005ec975005ec964005e290d005e28ee005c5013005c4ff6005bb14f005bb128005b62c1005b62b4005b145b005b1456005a2c2d005a2c060059935d00599354005945450059451800585dc300585db2 32
private def C := unpack 0x269da14269d9eb19bc3ca19bc3bb1866946186692514d7a3214d7a17136df8e136df7b12479ee12479d10e7c1c60e7c1990dd5d400dd5d270d97d8a0d97d730d61c220d61c150cbb1ce0cbb18f0c9d36c0c9d34b0c7f9c00c7f9ab0c4b8aa0c4b88d0be5be20be5bb90b1877e0b187730a7b1fe0a7b1e309e2b5209e2b4309c218409c21550987fde0987fc109223660922357091c006091bfdd090f828090f80508dda2e08dda17089a4aa089a497087bef8087bed3086fdd6086fdbb084604608460370816fbe0816fa3080541a080540507edd5607edd4707d69fa07d69cf07b413407b4127077b2a8077b273076a42e076a4250764ab40764a970753cf40753ceb074e38a074e387072781207277f90721e060721df307010ee07010dd06e071c06e070706db0d006db08506d59ea06d59d106c017e06c015d06bab4406bab270695d220695cef068b52e068b51f067134606713390661cb00661c9306574900657433064ce96064ce89063d996063d97b06292bc062928b062420206241e5060f92a060f90d05ec97405ec96305e290c05e28ed05c501205c4ff505bb14e05bb12705b62c005b62b305b145a05b145505a2c2c05a2c05059935c0599353059454405945170585dc20585db102590410259041019ab21019ab210186ae10186ae101511110151111013b9e1013b9e1012a1a1012a1a100efc4100efc4100e5b6400e5b6400e1f0400e1f0400dea9900dea9900d485900d485900d2b4100d2b4100d0e4900d0e4900cdbe400cdbe400c784000c784000baeb900baeb900b139000b139000a7c8900a7c8900a5c4000a5c4000a22a100a22a1009bdc1009bdc1009b784009b784009ab10009ab100097990009799000936510093651009181000918100090c040090c04008e219008e219008b2a9008b2a9008a100008a10000889900088990008724000872400084f840084f840081640008164000805390080539007ff90007ff90007eea1007eea1007e900007e900007c1d1007c1d1007bc40007bc400079b040079b040077a100077a10007749900774990076f240076f240075964007596400753f900753f90072e440072e440072390007239000708f100708f1006f910006f910006ee84006ee84006e400006e400006d449006d449006bf71006bf71006ba40006ba40006a590006a59000681a900681a900677790067779006591900659190064f090064f090064a040064a0400645010064501006360400636040062c100062c100062719006271900618400061840 28
private def K := unpack 0x4ab2558e887443829c14ca86543049824b905c827813c098e4c725d12e89564ab23f91fc8ee47723811c08c2461220910480c4061ef8f7c7603b01d38e9c72c3961bb8ddc6ee3771b98dcc6be35f1a68d3468634319f8cfc65c32e18f0c7862e3171880c4061230917e8bf45ca2e51710b885c02e016d0b685b22d91670b385962cb1600b0056a2b51590ac85602b01548aa45502a814d8a6c52c2961468a3450c2861428a1450428213d89ec4e427213889c44d626b12e89744b625b1268934492249123891c48c24611f08f847623b11c08e0464232050028002c016003801c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 13
private def boundary := unpack 0x303c35e2fdc8e22f7cdca2f1d47f2ebda092e5e00e2dfe79d2d9ee7e2d3f6442cdfcfa2c805602c20ccf2bc14822b61c692b024022aa2c062a4347629e3cc8298448d2924ed028c581728661972806a9927a74bd2747d9426e88d726893342629df325ca8e7256b4b5250bf9d24acb5e244d7b423ee33d238ef08232fb1622d07ce227158c221232521b309c2153d7920f4bd72095acd20368d81fd77461f786e81f195ba1eba6611e5b7971dfc79b1d9d85b1d3e9271cdf99b1c80be21c21d1f1bc2f491b6424f1b0555f1aa688f1a47c1b19e90db198a48e192ba1e18ccf06186e495180fa7b17b11e8175287316f408916956e81636f5c15d8782157a1b2151bbd814bd674145f0af1400c4e13a2883134454e12e625f128802b1229d2c11cbb80116da7a110faab10b1b1e1053c8f0ff5f910f982980f3a6a70edcb0c0e7f01f0e216790dc3d6b0d6658a0d08e060cab7e90c4e2c30bf0eda0b93ccc0b36b290ad999c0a7cb1f0a1fc2009c2f5a09664280909b0c08ad4350850cba07f48ec07986e6073c50106e07200684b8e062916a05cda5605726d0051762904bc8e90461f520407a7b03ad9830353fba02faae602a1cb4024987a01f1e4b019b0690144b1700ecfd000931790034ef0 28
private def pos := unpack 0x1081061061061061061061061061061061061061061061061061061061061061061061061061061061061061061061061061061061061061061061061061061061061061061061041041041041021021021021021021021021021021021021021001001001001000fe0fe0fe0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fa0fa0fa0f60f40f40f20ee0ec0ea0ea0ea0e80e80e60e60e20e00de0d80d60d00ca0c60bc0b60ac0a409a09208408408408408408408408408408408208208207c076052000 12

private def edge (j : ℕ) := min 3918000000 (3000000+j*6000000)

private def fitWith (seg : ℕ → ℕ → ℕ → ℕ) (boundary pos P C K : ℕ → ℕ) (j : ℕ) :=
  let e := edge j
  let a := e/6
  let t := pos j
  let b := pos (j+1)
  let window := seg a 1000000
  decide (t ≤ b ∧ boundary (j+1) = boundary j + window (edge (j+1)-e)) &&
    (List.range (b-t)).all fun u =>
      let i := t+u
      let x := P i
      let k := K i
      decide (e ≤ x ∧ x ≤ edge (j+1) ∧ k < 5620 ∧ x-1 < pv k * pv k ∧
              (k=0 ∨ pv (k-1)*pv (k-1) ≤ x-1) ∧
              C i + corr (x-1) k = boundary j + window (x-e))

private abbrev fit := fitWith (segment ds) boundary pos P C K

private def State (boundary pos P C : ℕ → ℕ) (j : ℕ) := mass (edge j) = boundary j ∧
    ∀ i < pos j, Nat.count Nat.Prime (P i) = C i

private abbrev Result := State boundary pos P C

private lemma result0 (hp : Primes) (hr : Ranks) : Result 0 := by
  have h₀ : Nat.count Nat.Prime 3000000 = 216816 := counts 1214 (by decide)
  have h₁ : pairs 2999999 = 0 := (corr_eq hp hr (x:=2999999) (k:=0)
    (by decide) (by unfold goodK; decide +kernel)).symm
  constructor
  · have edge0 : edge 0 = 3000000 := by decide
    have pred0 : 3000000 - 1 = (2999999:ℕ) := by decide
    rw [edge0,mass,pred0,h₀,h₁]; decide +kernel
  intro i hi
  have ht : pos 0 = 0 := by decide +kernel
  omega

private lemma advanceWith {seg : ℕ → ℕ → ℕ → ℕ}
    (hseg : ∀ {a S n : ℕ}, 3000000 ≤ 6*a → 6*a+n ≤ 3918000000 →
      S ≤ 1000000 → n ≤ 6*S → mass (6*a+n) = mass (6*a) + seg a S n)
    {boundary pos P C K : ℕ → ℕ} (hp : Primes) (hr : Ranks) {j : ℕ} (h : State boundary pos P C j) (hj : j < 653)
    (ok : fitWith seg boundary pos P C K j = true) : State boundary pos P C (j+1) := by
  have he : edge j = 6*(edge j/6) := by unfold edge; omega
  have ha : 3000000 ≤ edge j := by unfold edge; omega
  have hb : edge (j+1) ≤ 3918000000 := by unfold edge; omega
  have inc : edge (j+1)-edge j ≤ 6000000 := by unfold edge; omega
  have rhs : edge j ≤ edge (j+1) := by unfold edge; omega
  have slice (x : ℕ) (l : edge j ≤ x) (u : x ≤ edge (j+1)) :
      mass x = boundary j + seg (edge j/6) 1000000 (x-edge j) := by
    have ht := hseg (a:=edge j/6) (n:=x-edge j) (S:=1000000)
      (by omega) (by omega) (by decide) (by omega)
    rw [←he,Nat.add_sub_of_le l,h.1] at ht
    exact ht
  simp only [fitWith,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨hl,hs⟩,hv⟩ := ok
  constructor
  · exact (slice _ rhs le_rfl).trans hs.symm
  intro i hi
  by_cases li : i < pos j
  · exact h.2 i li
  have h1 := hv (i-pos j) (List.mem_range.mpr (by clear * - hi li; omega))
  rw [Nat.add_sub_of_le (le_of_not_gt li)] at h1
  obtain ⟨lx,ux,hk,ht,hk',heq⟩ := h1
  have h2 := (slice (P i) lx ux).trans heq.symm
  have h3 := corr_eq hp hr (x:=P i-1) (k:=K i) (by clear * - ux hb; omega) ⟨hk,ht,hk'⟩
  exact Nat.add_right_cancel (h2.trans (congrArg (C i + ·) h3))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private lemma tableRanks : Ranks := by
  have h0 : (List.range' 0 750).all link = true := by decide +kernel
  have h750 : (List.range' 750 750).all link = true := by decide +kernel
  have h1500 : (List.range' 1500 750).all link = true := by decide +kernel
  have h2250 : (List.range' 2250 750).all link = true := by decide +kernel
  have h3000 : (List.range' 3000 750).all link = true := by decide +kernel
  have h3750 : (List.range' 3750 397).all link = true := by decide +kernel
  have hh (i : ℕ) (hi : i < 4147) : link i = true := by
    by_cases hb0 : i < 750
    · exact List.all_eq_true.mp h0 i (List.mem_range'.mpr ⟨i-0, by omega, by omega⟩)
    by_cases hb750 : i < 1500
    · exact List.all_eq_true.mp h750 i (List.mem_range'.mpr ⟨i-750, by omega, by omega⟩)
    by_cases hb1500 : i < 2250
    · exact List.all_eq_true.mp h1500 i (List.mem_range'.mpr ⟨i-1500, by omega, by omega⟩)
    by_cases hb2250 : i < 3000
    · exact List.all_eq_true.mp h2250 i (List.mem_range'.mpr ⟨i-2250, by omega, by omega⟩)
    by_cases hb3000 : i < 3750
    · exact List.all_eq_true.mp h3000 i (List.mem_range'.mpr ⟨i-3000, by omega, by omega⟩)
    exact List.all_eq_true.mp h3750 i (List.mem_range'.mpr ⟨i-3750, by omega, by omega⟩)
  exact fun _ h h' => rank_eq hh h h'

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private lemma tablePrimes : Primes := by
  have h0 : (List.range' 0 2000).all valid = true := by decide +kernel
  have h2000 : (List.range' 2000 2000).all valid = true := by decide +kernel
  have h4000 : (List.range' 4000 1620).all valid = true := by decide +kernel
  have hh (i : ℕ) (hi : i < 5620) : valid i = true := by
    by_cases hb0 : i < 2000
    · exact List.all_eq_true.mp h0 i (List.mem_range'.mpr ⟨i-0, by omega, by omega⟩)
    by_cases hb2000 : i < 4000
    · exact List.all_eq_true.mp h2000 i (List.mem_range'.mpr ⟨i-2000, by omega, by omega⟩)
    exact List.all_eq_true.mp h4000 i (List.mem_range'.mpr ⟨i-4000, by omega, by omega⟩)
  exact fun _ hi => rank_before
    hh tableRanks hi
abbrev Counts (p c : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ i ≤ t, Nat.count Nat.Prime (p i) = c i

-- Interval lemmas adapted from @ksepehr, PR #272451, and @Eloitor, parent reduction R2.
abbrev Covered (a b j : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ i < m, Nat.primeCounting (Nat.primeCounting (a i)) = j i*j i ∧
    Nat.primeCounting (Nat.primeCounting (b i)) = j i*j i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/746f8a3aa1f2694fbd68a40608b2a2e256b4f8fa/reductions/OeisA238902.conjecture_1.R1.H1.R2.lean#L403-L415 (via LTS Wiki)
-- Adapted for sparse root indices.
lemma extra {p c : ℕ → ℕ} {m : ℕ} (h : Counts p c m)
    (a b j u v w z : ℕ → ℕ) (s : ℕ)
    (ok : (List.range s).all (fun i => decide (
      u i ≤ m ∧ v i ≤ m ∧ p (u i) = a i+1 ∧ p (v i) = c (u i)+1 ∧ c (v i) = j i*j i ∧
      w i ≤ m ∧ z i ≤ m ∧ p (w i) = b i+1 ∧ p (z i) = c (w i)+1 ∧ c (z i) = j i*j i)) = true) :
    Covered a b j s := by
  intro i hi
  have f := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simp only [decide_eq_true_iff] at f
  obtain ⟨i1,i2,e1,e2,e3,i3,i4,e4,e5,e6⟩ := f
  exact ⟨square_at h i1 i2 e1 e2 e3, square_at h i3 i4 e4 e5 e6⟩

abbrev splice (a b : ℕ → ℕ) (i : ℕ) : ℕ := if i < 631 then a i else b (i-631)

lemma splice_ok {a b a' b' j' : ℕ → ℕ} {s : ℕ}
    (h : Covered a b id 631) (h' : Covered a' b' j' s) :
    Covered (splice a a') (splice b b') (splice id j') (631+s) := by
  intro i hi
  by_cases h0 : i < 631
  · simpa only [splice, if_pos h0] using h i h0
  · simpa only [splice, if_neg h0] using h' (i-631) (by omega)

def witnessP (n : ℕ) : Prop :=
  ∃ k j : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.primeCounting (Nat.primeCounting (k*n)) = j*j

abbrev upTo (n : ℕ) : Prop := ∀ i, 16384 < i → i ≤ n → witnessP i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/746f8a3aa1f2694fbd68a40608b2a2e256b4f8fa/reductions/OeisA238902.conjecture_1.R1.H1.R2.lean#L440-L453 (via LTS Wiki)
-- Adapted for a packed interval lookup and successive blocks.
lemma check_roots {a b j : ℕ → ℕ} {m fromN : ℕ}
    (h : Covered a b j m) (prev : upTo fromN) (len code : ℕ)
    (valid : (List.range len).all (fun u =>
      let n := fromN + 1 + u
      let i := unpack code 11 u
      let k := (a i+n-1)/n
      decide (i < m ∧ 1 ≤ k ∧ k ≤ n ∧ a i ≤ k*n ∧ k*n ≤ b i)) = true) :
    upTo (fromN+len) := by
  intro n hn hi
  by_cases hh : n ≤ fromN
  · exact prev n hn hh
  have hv := List.all_eq_true.mp valid (n-(fromN+1)) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le (by omega : fromN+1 ≤ n)] at hv
  simp only [decide_eq_true_eq] at hv
  obtain ⟨hidx,hk,hkn,hl,hu⟩ := hv
  exact ⟨_,_,hk,hkn,sandwich hl hu (h _ hidx).1.ge (h _ hidx).2.le⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/746f8a3aa1f2694fbd68a40608b2a2e256b4f8fa/reductions/OeisA238902.conjecture_1.R1.H1.R2.lean#L1112-L1114 (via LTS Wiki)
def startOld := unpack 0x17cc0796f6bdbbde809e3bc5242b7746deeebcc4add20bb7b993d5371cad2ee0d7fcdbc5e4db6d9e9f6c58ffed603edda6b76db428bfb66f9d0ecb54d6d9150f3b17cd1f61ab4a6c0ac3ed7c2633aed8d075c674eeb62702d671175ac3ece75733b96abce91d5259c5a9a48a351fc8eea16728d3dabdda7105c74cda1be97259bd291a8ba4817d747b5fde8cf806d14e535a1fcd4742b5a0682e03ad00e85f9f7dfa33dbebe6790599ced0da79d03f6738c5c9e6f0db7cd918519a87f7333d92c6653bb7cc5bba9981a32f2ef86fe5b7e05cb2325595ab8bb2a2022e51e551c9ee7d193421af254e38e483de1c8bc1d990e0bcb20996363ee989c791de58e8cbeb1bed63635782ec663d878c32e0b173ad9e2c1a42c537a8189dc143129002622cf4dc411cbb87944ff0e030de19c26dc2ee951854743b096eb2610a49ac1cd101830906304fd0c607c143c0b16f180cf2230084a55fec354bf926937e9a11efc1bfbdf615adbe7ae317c6a7e2f7bee9ded5074bd653d17a41f66f36f67de4a7b1bc50ea57818bceef294e5dc28edbb4160975ffd2eeaee34dd3ae13ba3368573e5b12e6c3c5dcb6f0eb92b3e171d1d62e297265c30959b81f24d6fb747ede611cdbaa720b714e3b6da946ada4fe3db2a3ddb613c616bac742d647965aa9348b51224f69a7122d24886da29a27b41391b67a91eece56c6d9ab71fb318cb565b90eeca78205930476b223c5563c87b6c69dcc58b5580b12cdaf61e1a32c2d241d83b7f3b039b5d5ffa536beffdbd7c29d7af496c55e1b3d2bb4825d74b069ae59d0f5c3d9cab78edbd6d42b8ad6ba595a62d56b3d9a2565eb61ac841a75899bb6b049fad5ec50baba048956cd212acb49e5579736aabb6095506e3ea92f425509594a9db23153476baa5b4b9d49a10da8fd1375189bd6a239a1d42c439a822e494fd4b329ed0b253bf2b5a748b654e23d0a9b729453533aea6719574c7a2c298195152e8b95a59c63f4ad098e94d166527fb62a4cc7ed492f22a918c9bd21778ca3fa8a1478eaf68e4bf0d1b083ba33014945f9a4e8b2673d14c09ca264a7d446383a88007a50e7047a19b87b42d66ba84ea94d084bc8a0d8a49414e8ee81d8e550227e0a0147e93fc9b127ed0f3cfc1c419f547dd3e4b5ba7bdc16cf64a859e9a7e93cd25f278e5dccf05b079ddceb33b5ea2276047bcea9a349d2540339f01b27326b0ce4ef259c7208138899fa705eb0cdf58129bbf21f372603a6d9738cd9d7119b0f1cd35c26ee6adaea4d458f69a5ef61346614a682037cceee2499b1c63330fd0a6578354c9a365990a29331be8d262d9bbcc463659863f853073696603f1ccbf31e797bc7412f2861a5dae34cba118d97199e32de1f765b2a874b51748967b4172ca875258b0d04b02dcf95defaf2b701b2564b3e4ab5ba395445912a3a77a53ddfaca68b0d94ac5d7290d4225184f14a1d70e9415d9d27e04a64f2f37c9d34ba93818af26b93ca4ce277c98a00e92f0d91259c5e64aa7dd494351792617f5247b422486dcb48fb4ac91d39892362dd2463f49c8b6b23914c263225406a44215fc872e3290c4c39214496242071bc830b4c9040201203fae23ffd5447ef4598fbe0571f3a68a3dee8fc7adc368f3b2f11e366da3bf0f8c76ed388ebeea51d3f3f63a018c472fd078e41aed1c45f46380e93c6f24488dc67ef1b5085e362cc2c6b6afb8d4f5911a6460e3451b6467bbf08cda7b51979c1a328543464267e8c67c09189588e30b9e046093658bf784b17b6c822eff3b45d20a08b894ef16dc8722d4e69459c2738b1d6c91607d022ba626c56796c8ab3185153289629fdecc5333918a4bd0b1465e1a28695ac5004d889e76fd139d21e26d7f644cec51898528912d8c3e25503bc49dca889233a5121611a23caebc46d58988c368f1158f622253e7443f2ab8866fe310a1c9e20e99e441211e880e9930fefc1e1f8689c3e5b4887b525d0f3df821e260bc3b9d21875e8810e93dca1cd3f8c3900a7870aa050dec8de1b896fc36710d86b961d0d4b8da1a4a07c33f960866aaf50cae07a190e80c317af2861cb110c12a9a17df9ec2f223085d1edd0b7f50616b4cac2cd9c28587ccf0aead56159287c2a95198540f170a5e702147946c285cbc84fb4f709d359a1362f2c26411484b7a57094f5aa125ca2c2434e88476bcd08ce856115eb142244c58439309085286e106a734205be483fbdc707d88fa0f74e0c1e73c883bfdf707636ba0e8b74c1caa98838777f06f23620dacb641aeab5834f88506847ae0cd610c1941f8831a9330619e2e0c0350c179f5e82e778505b67ae0b39ef416100682b609d05548420a78c3c149366828661904f5c5209be7841324da82590b1049d2b2090db2c11c691822e01304462520861be4106ee9820374703f1a3607bcbe40f2dd881dbced03a36de0720c5c0df58781b5c710358a8a068c32c0cd03b8191413031091205ff90c0bbae8816eacd02cc6ae0577a8c0aacac814da85028aad604f783409afc4812e437024dda2047eef408c62581115f90214a86040be8407e22b80f5b1f01de1ea03a120c070d7980dbaf701aaf0a033c70406488080c2d23017a42e02dd274058c5080ac2eb014e22e0286aec04e3368097213012492e0235aec0443a0808392f00fd25e01e97b403af0580719b900da5ea01a4b140326cc8060e5700ba622016573c02ad798051c7d009d0a6012bd2c023c7580441c50081f5200f77bc01d89e80380ab006aa2a00c923c017da4802d2c3005533600a136c012ff580239ef0042cda007daac00eacf801b5e10032c6e005ec3c00b02d80146a100259ee0044f74007eaa800e819001a7d6002ffcc0057268009c9d00117b2001f81400374980060cd000a9be001258c001f86800357d0005d0a00096f4000fa580018d1000269e0003d1c0005a8800080f0000b320000db40000fe80000f100000a600000440000018000001 27
def stopOld := unpack 0x17cc096af6be5c5e80a60bc524a17746f32ebcce15d20c76b993e6571cad52e0d88f5bc5edcb6d9f016c59a1ad604195a6b7d8b428c7166f9dd2cb55965915314b17d09161abdc2c0ac9057c2848aed8d695c67712b627fa5671282ac3edf95733cfaabcf0a55259faa9a49f151fcbeaa1682753dad0ea7109094cdaed29726765291b8aa4818a147b611a8cf836514e702a1fcf6142b665a82e10e500e8ae9f7e2193dbedf27905d94ed0faa9d040c538c628a6f0e044d918769a882f933d9e52653f404c5bd06981a89d2ef8a225b7eb34b232d295ab9492a2046a51e6d349ee7de93423b1254e5da483e2248bc2a890e0c8920996c23ee99e4791eaa8e8ccf91bed6b23578e94663e408c3351d173b26a2c1a534537c0689dc69912903aa22cf7e4411d3a87947f50e0335a19c30e42eea5c85476fd096f6c210a4c141cd1d4830922d04fd1e207c16240b182480cf28d0084ba1fec3a43f927167e9a280fc1c2a9f6167e3e7afb67c6aaa4f7bef29ed508c3d654147a4209cf36f871e4a7b73c50f0a7818e18ef29619dc29803b4176475ffd5ceaeede1d3ae283a336f273e5bece6c3dd9cb6f50392b4e071d1db8e297711c30967381f2bc6fb763cde61471baa7423714ef46da94c8da4fe81b2a4113613cc66bac828d647b41aa937b351235269a7234d248ca1a29a48341397a67a9360ce56ee99ab73a3318cd865b9178ca788e99305293223cd263c8bc8c69de898b559e312cf5a61e1a70c2d251983b7f83039c365ffa6b0bf000e17c2a1f2f498b25e1b424bb4830174b1112e59f2a5c3da58b78f1716d43032d6badc5a62ea4b3d9b5165ec752c842fe5899c94b049ff15ec5ef2ba055c56cd4d4acb508957973c2abb70e5506e98a92fa995095c129db24e5347ac4a5b4f1949a14428fd15e5189d08a23a39942c4a82822ec64fd4d649ed0df93bf2d62748d664e242589b7302935341726719a84c7a2fc98198412e8cc2259c6564ad0a5c94d17f127fc1124cc828492f360918cee12177e923fa9d6478eb288e4bf491b08db233019445f9cfc8b26f4914c15e2264b1a4463b2c88009790e7083219b8fc42d673084eac41084c2320d8c38414eaa481d91590228eb201483a3fc9b9c7ed14a8fc1c641f548223e4b8147bdc1b8f64b181e9a84c3cd293878e6488f05b341ddcf9a3b5ea707604f58ea9a921d2554c39f04447327198e4ef431c721323889b38705ecb8df59271bbf5e637260546d97638d9d78a1b0f2ac35c28e06adbd10d45a451a5ef9634661e868203d8ceee9819b1cfc330fd146578478c9a382190a3ee31bebe062d9c00c465ce18640543073710603f6a8bf320717bc8602f288245dae460ba12a71719aaa2de202c5b2b068b51777167b44a2ca8bf458b1318b02ea815df66c2b70234564b670ab5bd4154468e2a3a8b053de238a68b2414ac5ec290d86c5185ad0a1d7aa1415e0627e066c4f2f6489d3592138197426b93ec4ce282098a03612f0e14259c70c4aa7ed09435801261866247b614486e3f88fb4df11d39ee2362ef8463fc488b6b4d114c30022545904421a90872e5010c4dc42144a544207408830bd11040292203fd6c3ffd9807ef4740fbe0d21f3a7803def1187adc810f3b46c1e369183bf113876ed490ebf1d41d3f7503a019b072fd1d0e41c7a1c46544380e9786f24900dc684e1b50a68362cde86b6b220d4f5cc1a648603451cf867bc5c0cda83c1979e203285a486426e40c67d701895ab030ba0d06093e30bf78a017b6cc82eff6c85d20d30b8958216dcc3c2d4ed2059c29d0b1d6f21607e7c2ba67d8567a2e0ab31ec1532ce829fe0005333f40a4be061465e9828696205004f209e774a139d2b026d7fd84ced44098531a12d8db8255055849dce809234e4121629823cb09846d67008c39041158f98225432043f2c508670e810a1e1020ea36841214b080e9ce0feffe41f86e283e5ba507b53220f3e28c1e266403b9d5f075e94c0e93f301cd44f039016b070ab260decb541b89b4836726b06b978e0d4b9d41a4a14033fa0a066ab120cae0e4190eb40317b6b061cb420c12d8817dfb502f224805d1f800b7f55816b4e102cd9e90587d9a0aeaed81592b602a95a20540f520a5e8681479948285d9b04fb61809d3640136304826414c04b7b90094f9b8125d1502435510476c9808ce9b0115ec4822450804395c408528c0106ab50205c3803fbe4a07d89680f74f881e741b03bfeb607637340e8bcc01caae3038781406f27380dacbf81aeac1034f90006848dc0cd61e8194259031a95e0619fd00c03700179fb802e784205b694c0b3a1c016107602b627805549b80a78d201493ae028686004f5e7009be8d013250c0259128049d448090dc6011c6f9022e04604462bc0861db0106f58020379a03f1bc007bcd500f2e0501dbdb803a374c0720e380df5a201b5c920358b3c068c4700cd0a00191446031096805ffaa00bbb2a016eb5e02cc7540577d100aaccc014db34028abd004f7b3009afe3012e4fc024ddac047f04008c67b01117d20214b44040c2a007e23d00f5b3801de27803a1490070d8200dbc3c01aaf38033c8800648ce00c2dc6017a60c02dd330058cdd00ac36c014e418028705804e357009726601249e00235bb804447e008396a00fd38801e991003af290071af000da69c01a4cc00327540060e8e00ba7ac016594002ada90051d02009d11c012c0d0023c810044260008202800f7d7001d8d100380d6006aa9c00c95b8017dfe002d33c00553d400a14f00130310023a820042e24007df2000eb05001b6000032d2c005ece000b04300146e80025a580045018007edb000e836001a80800300d800572c0009cd60011910001f8a8003774000611a000a9f80012790001fbe000358c0005d2c0009828000fbd00018d800027380003d980005ae00008200000b4c0000e58000111000011400000d800000780000020000002 27
private def startNew := unpack 0x2ee25ae11e8e291d1ce23f0f18745c6d16b4bf9b1549f83710a54f5d0fdb56a10f904af90f4ed46b0e856d1f0e61450b0e3d9b290dfef8ad0d8460030c8e00030bd1dc170b1c07ed0af543f10ab021670a376d110a3019770a214c5309e656c70996a8c50972d7ff0964954909334a2d08fbda2508e6f3c308cb634908b02499088794890844e2a708310c1d082a7e4d0816c6590810354507e2e88507dc536107b5fb07078ff6f50789a67507835891076a43ad0764021307391327072cde85070e789b06fc8daf06f0541f06e456e706d28e4906bad03106b4fd81069d2b4d0674b78d0669236f0646fde9063b85470635e033063042c1061f7cc3061484c9060ee19305fe3b37 32
private def stopNew := unpack 0x2ee25e041e8e2a601ce2419818745f2016b4c1ce1549fb0a10a553480fdb58c80f904cd40f4ed5ea0e8571ac0e6148180e3d9c9a0dfefb200d8463180c8e00f60bd1ddbe0b1c09540af547500ab0238e0a376e8c0a301c560a214ee009e658c40996aa5e0972daf40964978e09334ba808fbdc7a08e6f5ac08cb64b008b027de088795e40844e6a608310ce4082a80960816c6f40810359a07e2ea8007dc54fe07b5fd0a078ff86e0789ac4807835a4e076a4694076403ce0739173c072cdfa2070e79f606fc900006f05aac06e457ea06d2907806bad39606b4ff82069d2d8a0674b8ca066925d20647001c063b87f80635e17c06304314061f7fbc06148536060ee4ca05fe3c38 32
private def rootsNew := unpack 0x6215114f14974714513df3ca3c23bb3a53a139d39638836b35433d33832f31f31e31c3143093043022fb2f32f02ec2e82e22d82d52d42d12d02c92c82c22bc2bb2ba2b62b52ae2ac2a72a42a22a029d29929829428d28b28528328228127e27c27b278 12
private def posu := unpack 0x1061041021000fe0fc0fa0f80f60f40f20f00ee0ec0ea0e80e60e40e20e00de0dc0da0d80d60d40d20d00ce0cc0ca0c80c60c40c20c00be0bc0ba0b80b60b40b20b00ae0ac0aa0a80a60a40a20a009e09c09a09809609409209008e08c08a088086084 12
private def posv := unpack 0x8208007e07c07a07807607407207006e06c06a06806606406206005e05c05a05805605405205004e04c04a04804604404204003e03c03a03803603403203002e02c02a02802602402202001e01c01a01801601401201000e00c00a008006004002000 12
private def posw := unpack 0x1071051031010ff0fd0fb0f90f70f50f30f10ef0ed0eb0e90e70e50e30e10df0dd0db0d90d70d50d30d10cf0cd0cb0c90c70c50c30c10bf0bd0bb0b90b70b50b30b10af0ad0ab0a90a70a50a30a109f09d09b09909709509309108f08d08b089087085 12
private def posz := unpack 0x8308107f07d07b07907707507307106f06d06b06906706506306105f05d05b05905705505305104f04d04b04904704504304103f03d03b03903703503303102f02d02b02902702502302101f01d01b01901701501301100f00d00b009007005003001 12
def lower := splice startOld startNew
def upper := splice stopOld stopNew
def ord := splice id rootsNew

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem ready (hc : Counts P C 263) : Covered lower upper ord 697 := by
  have h := extra hc startNew stopNew rootsNew posu posv posw posz 66 (by decide +kernel)
  exact splice_ok (a:=startOld) (b:=stopOld) intervals h

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem finish (hc : Counts P C 263) : upTo 32768 := by
  have hd := ready hc
  have f : upTo 16384 := by intro n h h'; omega
  have f : upTo 16896 := check_roots hd f 512 0x640c88f1031c01e0550a910620c528bb0fa15c7d8b617e47c590f60d0604320641342683786319021042067108198330750921245c06510a6648599e1282c0820b11f83e82784f09e1102204f0b41682d05e11e1c8390931560b01602c0580b01602c0580b01602c1c23687c08a1a414c448890ee1dc288510a24083e0821ba0bc1782f05e1fc4d09a0da1b42604c0983244f8d31904b8389020b616c518b615e20c418a01482904c8581541b09509b1583d45e1051ee1d83e8b51082104207818e0e01c0380700e01c0381006a45f8981962c05889229849c62820040080100200400801002004008010020040220450911641702e0390720e41c8390d22d42104208425c308cc1e4450b809d1323843c8bd09612c2584b09612c4a0680d03c08f18909c1fc5b0fa144530668e00ee3c46906727e20c418540a81502a0540a839c6b08f1381d03186515421042084108104208a410a234238471ea0e81d0330660cc198330660cc290a120425c2004008010020040080100200400804ac408b214433c5f8f316a3a4740a72a43984f0900760ec1d83b0760ec1d83b12c260548da1962dc4e1860e6208758b1160530a19130ea33c2d05a0b4168478ce07c0f81f03e1420fc1f83f07e1282504a0941282504a09425c4b8910d4118420841082ac428c11581dc3b9091500f01e03c0e43141e83d07a0f41e83d07a0f41e83d07a2005c07a1383241502a0540a81502a0540a81502a0c026834068184304749091a4530298da1861e04e90639a2acaa86111c13c2784f09e13c310b110425c910d30cc198288510a21702e05c0b8170320a41483587086510620c4587f476314a00630c61142284508a1142284508a1142284508a1144312b1342204408814e1742e85d2281244e8a215043c6d8b931c0d01a0340680d01a0340680d07007d0fa3702b0560981300d01a0340680d01a0340680d01a0340680d01a0340680d01a (by decide +kernel)
  have f : upTo 17408 := check_roots hd f 512 0x1c435c500c90fe2c43a07410a2385b89c1b42354c85a0b41682d12e0fa2f022044152284658d43d4314550770ee4a04c0ce0f21bc590a4148290738d01a22e0310621b40ec1d83b0760ec1d83b0760ec280500a008c1182304608c1182304608c1182304608c118230462689e9122fc374680da0fc4a87084d09a1342684d09a124290521142e02a0540a81502a0290520a4148290520a4148290520a4148290520c4188310620c41883108410c218f20d41fc648d80d23008d8e01503a03306622e419030860d03e83387112e1f41e03c0783f84d09a1ea21ca88ab0e81d0200400801001a840080100200400800f81f03e07c1702e05c0b8170708eb3220f41e83d07a0f41e83d07a0f41e83d07a2284508e1b83547488c07e0fc1f83f1e440430048090210420841542801282504a0941282504a0941282504a0941282504a0941702e05c0b81702e05c0b81702e05c3e8709040a21442887f19039c488da0ea3cca18d31643286b05314a1c86c8dc1361b4368b6360394310620c4274551aa110220440e720e3501382704e09c1382704e09c1382704e09c1382704e09c1382704e09c138940e225c4b8740e81e4358b20d44943b877240350318630c82104205e1c0264898a21a6358628c81922a44083606c0d81b03606c0d81b03606c0d81b0361e05084c0f61ae3507d8e020a2f02d87624631c598e610e2c8231010fe2903787a0e6314910821761e07d8881102204d0a819a22c458b516023c5288c114224510aa0fa1f49207520834c4c9061802b0418832101b8799a10ac1582b0c50941282504a0941282504a0941402a0ee0f6210420840b81702e05c0a41482e06d1ba530300600c02a0d50b124a300701921ec2402284508a1142284508a1142284508a11422845166330788e31b62381b83706e3d8a608f1102204417e11a0c8190320640c8190320640c8190320640c8190320640c8190320640c819032 (by decide +kernel)
  have f : upTo 17920 := check_roots hd f 512 0x2e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b817080100200a71222a85506707e0fc1f83f1ac2bc5a0410821042184308610c218e909c138588b122e0dc1b83706e1b46706c0f4208a60851f42902f05e2343784b89712e2246b0cb29850c6807e15a3807e0a91003cc31062114330628ea15c2c85f08b0e61dc3b9061663d8758a11bc2744d09a0b22ac588831063587208c132480658d00ae2503c8c210e24469872092234561180ec270668b80fe1f43e92b1f62886385c05a0b41682d05a0b41682d05a0b41682d05a0b41682d05a2a8550c82f429c8da4331a520380b1192190198330660cc198330661342684d09a1342684d0a0140280cf2262fc5408a16c3e88e0f311622c378b70f41d03a0a4148290590f61001945114d1522e44608c12235c6b8a0286394550aa0cc1742e85d10620c97060090120558d414a1682d05a0b41b4339581fc148290691821a0340f30d42b08b81e03c0780f01e03c0780f01e03c2c8420840fa1f42a0540a81502a0540a8574548d32d44883b0380700e01c0380700e0df0720e42145004708e2282b0560ac22c7089e19c354498f316e13c2784f09e13c74113158230680b91ea284b00620b616c4b8712f81788f0b020c30c6e08013a2fcc50a60e03e03d0a910e290520da10620c678aa154490748a2194308680f11c61d03a0f33da3c0231f60720e41c83909612c5286f36444c6f0ac1642607e88410818c4209415a2a03f996136224448510a2144320ca1701f43e8911161b82c8790f23004b89716c274520a41541702e05c0b81702e05c0b81b45108d1f42684d0e728234c2b86c2022c8b90fc0cc1142284508a1142284508a1142284508a114438680d038d318b109c3ac7382b0560ac1582b0560ac158781523181a0340680d01a0340680d01a0340740e81d03a0740e82504a0941282e85d14e288420841082105611c19a2e0450b01b8268529f6 (by decide +kernel)
  have f : upTo 18432 := check_roots hd f 512 0x19c2347a937150674720c104c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c6d85e0b21a4380520660cc508848801262e42a0540a81502a0540a81702e05c0b81702e05c15046c8802a0540a81502a0540a81502a0540a8398620c41889192a29c4a07b922134268780991bc1fc710d61ae29c468ac06a0d4590680d020c418a209c1384e88e0740e81d03a0740e81d0860ee1582b0562aa3485c05a0b41682d14c2ee2711a86a0d42ac508ae114228898e10de328a607613650c820c119a32043887116210360840dc2948e85d0500a0140280500a0140280500a0140280500a0140280500a0140f0118288550aa20a39c4c0b7236290440880c8190839281903cc3d9060e81d0468a823e25c4b848090120788c91920bc1782f05e670728e02d63c85910420c2444887f1121341d83b0760ec1d83b0760ec1d83b12623c910c826a1944f0d22d22286e0aa1542f0698e008e11c2389a2584d47c08b1322905211c23021c558c20cc1983914217c140280501082102b8b20bc38c798db2ba0c8190320640c8190320640c8190320640c8190320640c8190320640c8190320640c8190791f22390d8aa0d03088512d03606c0d81b03606c0d81b0364c8510901262ac520a41482243503606c0d81b03606c0d81b03606c0d81b03606c1b4a60b11622283587f13014829021042084108210420841082108a1142284508a1142284508a1142289715440c67a0d1e03e8e504f09e13c2784f09e5a42584b09612c2584b0c6414500a41481502a0540a81502a0540e62204408820843c8998902e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b817 (by decide +kernel)
  have f : upTo 18944 := check_roots hd f 512 0xb41683d0f02824f4400d31c82844f0f110c2d02504a0941282504a0941281b83706e0dc4889d02404809012024048090120240480901202404809012024048090120240480901202404809012024048090120240480901202404809012024048090120240480901202404809012024048090120240480901202404809012024048090120240480901202404809012024048090120240480901202404809012024048090120240480901202404809012024048090120240480901202404809012024048090120240480901202404809012024048090120240481e83d07a0f41e83d07a0f41e83d1d21a03409724a5003184e148290468941f23e86c860090120548da10e644700540a81502a0540a81505988a05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e2461903208b0a21442891318a34c611421d8288418830bc23c67088110220398b222e3d04f8eb4462c44c8cc1342684c19904809012024048090598c92063344b86c12e3688c0930c232c2e05c0b81702e05c0b81703686d19c5fc2b0560ac5a4b284d09a1342684d09a1344204508a1142284508a1142283f07e0fc2284508a1143b8771a62285f040080100200310620c4188310620c4188380700e01c0340680d01a0340680d01a0340680d0478ac1583683a8db2362485812018e20455044088220440881c43f4a296d10620c8e8410821043c87919c108210421622c42604c098140280ca244308598d21981742e85d10c4f44e0ec33a1a03408d19a39c448d4192324748e4148290520cb1702b07d8690d2338bc04308610c218430862101602c0580b01602c0580b01602c0580b04f04b09612c2584b09612c669150fa16c2d88b12e25c3817014044c5a8600c01804b0ce0720e41c83907224c320640de1b03f87a15e1dc3b8881102703686d0da290520a40b22042784f09e13c2784f106148290a11921d8919131b4298588e9 (by decide +kernel)
  have f : upTo 19456 := check_roots hd f 512 0x520a4148f01022c44595c07e0fc1f83f19250c7a9032284f4998fd0c4188310651ae14c501281a8338520a4148568540db0ac1582b056044088110220440881102204420c3c87928e21420040080100200400560ac1582b0560ac1582b05623c6b8802ba384c61741622c46709613a2605e09709e13c2784f09e13c75928196580450911821ac9f8bf1342686287f11a3b4698cf160120240484a638454088110220a18e70d8350830fb10c11c238471082103b8771162b06a85e11c3086407617c1042085c0b8170230460b81702e06d1de34c408b62083143a0741ec3cc558ab1521682d05a08a1142284508a114228420841082284508a07c0f81f03e07c0f81f03e07c0f81f03e07c0f8f30e2368480680d0290550d7178138270440882d4838c118a3507499e17e29c5886123c228400790f23d86712b1e644cb50e01c0384579780d21a4558ab1b4450548a61442204408811010c218430860d81b03606c0d81b03606c0d81b03606c0d81b036108210420e0192324b30bf1282705506a0d4358520a41483945b05d0ba194788db1a63907989a13429c66a270a2144288510a81502a0540a81502a0e009a1342684d09a1342684d1521d8b50e50600c01803010a340510e417e20c419321ae248698fb2342d45288d0cc198450cd0e81d06f0a81c044c550aa1621f43e8ca1d20ec1d83b0760ec1d83b0760ec1d86d19c31444088110330458d70e0280980990dc360378970e425c5f89a098130260cb19a1c4688c81f619c8994d14c210300600c03286d1352644245108f2ba3083186319c3b44608c2741582b0561b0244448891d2278c0078142304198330660cc198330660cc2584b148274880c82a2140280500a03486d8ca11a5204e0852f44703d9961401f82e05c0b81702e05c0b81704c09918a55c830fa1a81dc4a09712a258590b21822b858a2f2d26dc4588b0ec220440881102a8309181c21682d05a (by decide +kernel)
  have f : upTo 19968 := check_roots hd f 512 0x8a1142284508a1142204413c1b84e0f81043d4958500a0140280a433a5242184308610c218431524701a0340680d01a0340680d01a0340683686d0ab0e0288ed8e318a5dc3c0f318e1f43e8a1240248420840cc1988506a11825c4b8971ec364899ab0ea3b06b94815418c318b10e21d03b08a0ee1dc440881101c8648c920e1f08894c2021cc7904f09e13c2784f09e2d44f0a41342681782f05e0bc178831064f48d8cc11a0f01e03c1562ac558b32341846586b11616c541521441742e85d0ce55c8311b0ac1582b14e10e334898a72c00700e01c0380700e01c0380700e0b218a57c360bd1ae370500e10f41e8490971e24284c0da2822b08b8c21963389a8bf21e3ec3f193132230548a414829074903192324669132861a0340790da1b44084e13438c708d7114320540862023ec3e87d110220440a2144410b093232a45c848580f032c290520c44788f8941ac2d44693a1802fc9e9592aa390648690700e01c0380700e01c0382ec4784188320e1d4570b32282003b877152560660c50e81d03a0a41480f41e83d07a0f41e83d07a0f41e83d07a0f43911c0fe1fc399481f42745784d09a1342684d09a134300600b81702e05c0b41682d05a0b4178838c82ca24c5823b142198330c52e07b4560ce4942985988f2842f0570f81141e87f0d4108210420840a21442885110c220440c91022ac6c0f32523e8318631482c42604c0981304895a16434c1f03e07c0f81f0970fa1f46708b18a574741181965f04c94104e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382705a0b41682d06a2006b0bf24c1f08b8611901b43686d19c5c0320640c82c4190320640c8190320640c8190320640c8190320640c8190320640c8190320640c8190320640c82e85d0ba1d03a0aa1544b82504a0941282504a0941282504a12e24444088110210420840520a4148290520a4148290520a414829 (by decide +kernel)
  have f : upTo 20480 := check_roots hd f 512 0x660cc198330660cc1983606c0d81b03606c3cc700500a0140280970fc3042a0540a81502a0540a81506508e1923244c0b51d65546e0ac1501f43e88a122208370f610a29c720d72e42c48c0ab1563c835094170298898a516c5fc66933288290520a41643dc580b00b41682d0570ae190320aa1442889918109e13c2784f09e13c698fb1e24aca18cf1ae19c6413f11623c6c9d81381ec420841081702e05c0b81702e05c0b81706a0ac1ac3cc8d0bf20a2a06d0b11621883106220c2f01d03a0740e81d03a07432c6992207e0fc1f83f14c33c580f41ec6403c85e0bc42c418831482906f0f52be1c855222110220440e32501d03a07815a180300600d0710509db2301387390517e3a47007e2281d84d09a1ae280328b840a2f0648770ee2485891e186270818d21ee2a0820590fa5c4cb8e41a82ac5595d1ec21d1612319a2c02b0400801002004008010020040080100200401ae1a47f0cc17643c550aa1482244c0ca1265485691c19224042084108210d71cc1781342684d09a1342684d0a4148960a11c02a4370b10c618c561010cc1988c0861c235c6b8a01003ec2e85d0ba2684d0310620c4188310620c4188e9110220441ae0d41e84508a2643143084c0981305a8c214c5ac638f625e478528aa154258b50ad1702cc2584b09612c2584b09612c970b62be25c4b897082104208b11624708987e13032c510a20f04604688706e0dc1b8930760ec1d83b0760ec1d83b0760ec288510a21443e86b1402243b1180e6304a304a0940600c0180300600c0180300600c0180300600c0180300600c0180300600c0180300600c0180300601282504a0941282504a094128c520c230310620c42fca60d32841a0340f31525a8440490921682d05a0b41685b94c12e25c4b8d22fc284558831061502a0540a81502a0540b81b43687f25e47c648c90ca2cc4c95f0ae24ca01282d434c4284508a1142284508a11422845 (by decide +kernel)
  have f : upTo 20992 := check_roots hd f 512 0x1401f4520a414e180300601f42d4a09040b616c659171ac34c970831065647987c20e2dc2c0fc126530628671582e83a074112218489c52302684d0ab22e318458b60700e01c0380700e01c03506a924670540a81502a0540a8150a611b19432010020040080100200400801002004008010020040080100200f0220858eb1789e44e8c51502c0508a71480f01e03c084108210421641947d89f2083786e13d12a2647a96a1140c0180300602d0648c90500a0140280500a0140280500a0140280500a0140280500a014028050574990da4362a8550d712615c2b8c51d23786a0b137e2d44da3525818c319141ca1f87082304608c1182304608c1182304608c1182304608c1182304608caf8d5238294520a40e22844c09d1283045c04d09a1342684d09a134268691fc4e0330660cc2ac628cf284208ad0d61f41c83911322a2645e0d32a83345f8881102208b8aa1542c42604c09610c2184308610c2184b0b81b43a0d722637022044088460688751522684d0961b25a84708c08a1142284508a1142284508a1142284508a114228450941282504a094128250520a41483504608c2102b0560ac2ac6b8cb0dc1dc3b85e0fe44c4c09e16a9e0310620c40f41e83d07a0f41e83d07a0f41e83d07a0f4c717f28a5541c8390720a81502a0540a81502a0540a81502a054120549221c235c7d8e74982e49e8c919231c9a9db0fa0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e1563ec918bd0a21442885110a384588930b616c6288a1146951388c0ca1a03417f0580b01602c0580b01602c0580b01602c0580b0388c82d22e48697e17e2fc820871784409291b1a63684a0e138a1742e85d0f41c83910624444c5412a108210420841086f8e28dd16a48c1f03e07c0f81f0d40e61d4448ab1942c44688d14818c318690d2378d50c81c23686d0a214434c508fb0ec6c4430b01540d81b033 (by decide +kernel)
  have f : upTo 21504 := check_roots hd f 512 0x8a1142284508a1142284539818c1302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c2044603706e0dc1b9652f45c85b8dc2da628a60920a81502a0540a81502a0540d6238448891622c43a0742304a85612e26c3d05107f0fe3a4990851f62cc2384708e2e0968a409a1342684d09612c2584b09612c2584b2822c8638d42ba3ad0987d0fa1302604c0941282504a0941282504a0941282507c2042445b893092124420841081d86f860090120240621c2694bf14116c4a0ca8f03ec5306087a1e650c851110f21e04508f2963e8560b84582cc3b8771062ac508bf27c8ec698e31ec5448f14f1442d44d09a07e0fc1f83f118384520a41483447d8c50ae15c990e81365185499f10c330471351501c46f11d1203805a1181307008c8671124688d86d0da5fc8315d2ba4106989c1b43683506a1622c4690d629a22c880bf2303246411310a1c8390d11942b0560d019c3a4669081002ac4887f0b41682d03b0760ec1d83b0760ec1d83b0760ec550a013e4bcb710716e194708d3298304921bd1481b8520c22e62a43a0740e82103e87d150298ff0fb19225c4b88a10e21c5f8ca1284783a84008010020040080100200400801002004008053cab8320640c8190320640c8190320640c8190320640c8190320640c8190320640c8190320640c8190320640c8288511ee4506d8aa154320670891122d0668e42fe6a8508770ee2fc5016b0e02884588b152290520a40b2244698bd14e3587e8e6272198330e01a43789f0f617c2cc4293d1ea2684d0d511a1a434888110220440c122633c7089712e25c560e91641782f08f16e554400ab1283dc711050fe7507b0ba3081c45f8bf0c81903209c1ce2d84508a154500a40841082104208410e3547a0f313a5c0708dd2f2140280500a02a4680a10da10420841 (by decide +kernel)
  have f : upTo 22016 := check_roots hd f 512 0x1e42bc911e82c81ac2a8f51940c4188310620c4188310620c43b8b229c460898780fe4f4b00ab15629ca10ac0e45743e8790f21e4ad07c1422a05a87a1282a48d87b2542e0348690b81702e05c0b81702e05c0b81502a0540a81502a0410821041b03606c0d81b03606c0d81b03606c0d81b03606c0d81b10b3ba2145209114832c7f0b318e2d8a10dc2d24143609a2e2294478891122c88b89325e2fc4f1180ce19c3a0c820e308698d22e0184558ab158624bc884108210420841543802c1d81c83285e0a829c220440881105a8f41b50ea22c328b146a639410b032c20c418832b0478b50e333218c318a205e0bc1782f05e0bcb28c147a3144a0871045385e9431c02fc2f1011923246482b0560ac1582b0560ac1582b0563c03b09712e4ec5f08d4442d4be91f11438c790f5084108210421562aca709a134200ef98c28431c3889114e3388c0e90fa1f43f0b91622a0548980d01a03b89316e4784d8570ae1e43c87902604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c1682d05a0b41682d05a0b41682d05a0b41682d05a290520a4250394420841081883105d0ba174a60941561903209d42c304649172ae4608a9b4154298588ec12e25c4b8730a21442885110620c5415713c2d90289a10e32cea9620de2ccc18cd0d21a46705a0b41680e81d03a0740e81d03a0740e81d03a0740e81d03a0740e81d03a0740e81d03a0740e81d03a0740e81d03a0740e9c621c218478b9238a6c6a11308610c2184308610c218ac0fe1fc460fb100294588f019c35c661222662a8550aa186438448891bc500338670fc5303e8b3152140280500a045c8c0bc284320728e8192110221392742c881a312e025c4b88b1163047614307c0f81f03e07c1701d03a0740e81d03a074338508841082103284f09e13c2784f09e13c778a213044c6384508a1142284508a11422845 (by decide +kernel)
  have f : upTo 22528 := check_roots hd f 512 0x1b423c5f95214e3804888b116358688b01606c4390600c0180c294a30c3b45a8cd1501502a0540a81502a0540a82ac4706f152474b28f51942b8838ac18a25c4b89314833caa8770ee214849ab478438958da1c02704503b0760ec1d83b0760ec1d83b0760ec1d8d20c4188310621a62dc5f8f5202330398841081e43c8791ec5c8a309227e5f04d09a130384898240480901202404820c3406816a5c0510e02d8368629060f8190320640b81702e05c0b81702e05c0b8170368f111826c3f0aa15c220440881902b0bf08026a450ca9181463302284508a1142284508a1142283f07e0fc1f84508a114228451d21d48588b1165f0a18ca19e2948a09712e25c610d70700e01c0380700e01c0380703006f1702b450c29052160284698a62343844306b0320640c819032064a614c38a330538b81c02f46d8c91922684d0a21142291d8980dc4405587617e304550aa0d21a45604608c3ec9292211a184820bc16e2c8590d01ea530610d40b616c288510a2144748a414815ccc084108210420290520a4148290520a4148290520a4148290520a4148292aa19c5888c10620cba07820e40c6b906140244679091ac3c04789c10418c3186512e1e43c8d021043ca60d21f429c698e01c011c238471781f43e8930660cc198330660cc1983306621c5908e20427482840080100200400801002004008010020040080100898d61f639c7291823088c6a8740d41a8520a41482908c95409e13c2784f09e13c278bf17e7d8910560ac158b51131b43686590e44e1742e85d0ba3ecbc213128120240482a41d4428cd0b41682d05a0b41b4a18ce15c3cc648c90921246a8e00d01a06184a0941282504a0941282504a0941282509712e18831062108210420841083a49408f18244c8c12b1bc2fc7089d0780f01e1142c81d84986409a1302604c0981342684d148290520a417846c9591e130390648c91164084709e1d69285294e (by decide +kernel)
  have f : upTo 23040 := check_roots hd f 512 0x640c854a782d42c8d30aa1542a86591e284210420841082104f0811923245f92625620c4188f1609302986d0da1b47d8c71b81742e85d29e3046813d15c104208410822446507016e2384c1282ba1cc5d14c21c488ab83706e0dc1b83714e3c04d09a1d2308a50a307a0f41e83d07a0c0180300600c01e83d07a0f41e83d0d2290520a81b82f0820e213a6745986511a4d44992e20233024048090120338e127e2a85509b36e334558a50f21e48e1061602641702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81703a0740e81d03a0740e81d03a10c2d4780c90b01c4a90751c2478a608b1163a46805c0b81702e05c0b81702e05c0b82fc7a08f25e91c2504a0941282504a0941282504a0941288309a1222905202704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c280500a03246494c1004185790725e13c2784f09e108210420844d85a8930c8190320d2286424710570ae224448a21a62346d0da12e25c4b9521d2390340681c27cc2604c0981302718c2e033c44088110220591f6234460af8f72264b8a104d09a1342684d09a134268de0ee1dc5408710e2e8f6106266498520a4148290668e918a2a4550aa1301e0d50e127e4243686d0da338671b211622c4a0b515c218a1114216538b50f32862741f03e07c0f81f061190658bf0f52567682f05e0e81d03a0d024a4a0749960ac1582b07a0f44b8510a21ee2c8590e11ae5b46b0cd298228451be13c264538841081ac3e084374338930f916e3e83e87d12ea38a614c22820c418830d21a4588750fe2fc408821da2f04f88d1542a4520a41382909e8892d236c708f30c618c4006e2c8324648d21983d46a9221a81682d05a0b41682d0f631a194a10881102204402104208410821042084108210420842e91e2280d42184308610c219252306c4438761c22dc7a97a196288d8113 (by decide +kernel)
  have f : upTo 23552 := check_roots hd f 512 0x3c0780f01e03c0780f01e03c0780f01e07e0fc1f89a0fa1f4288510a21447c9012642e8c610520c4106908f2d43e89a8a5144330588610981302604c29e4a04f8e11a63207008e2541dc330660cc2205491318a315118fc2d21fc3f88710e1d02784f09e13c2784f09e140280500a01402e8680d01342684d09a1342684d09a134a108d1f62ecef10b10a204a61101d22006d149158580700db19867c538b23c62082204408821041883106390460b02fc5744c0b92863548990c15e39c3c8791ac314588b11861d4a58930b00e41c8390720e41c8c91924507486f13431c7613d144384dfa001703486d1130c618c5492a0f41e86f0cf2d89886e0f01542a8660fb176180300600c05743908a1562ac5a8b517c2984783c0780f04b8972264e43da7c1ae35c4c85c0b81702e05c0b81702e05c0b81b4618ce1963804488914e194b015d25415c3b0c7202290520a41f82c42284508a1142284508a1142284508a1142284508a1142284510e1ac6516a2564f4200400801002004008010020040080100200400801008189c10c3f0510340680d01a0340680d01a0340680d01a0341d4230498ab1563e8b39c72645c0b614c1721dc3b8ec14c33cba084108210400841585e04108310620c780b046a3588e1140b616c6b8560ac1582b0af1621d03a1af1c825c4b8970dc1b84c8dd2365749e0a41482905f94d1f64c86714811e2f8858a11964e05b88a08c118648c9286800320640c81e43c87916a53c6394811c4c86a8a51222445486c230380660d71280b01602c0580b01602c0580b01602c0580b01602c1384787486a0d4760e613829819833066158220440882a23382f05e0d01a0798f12562c45f8f72ea40c878d310e324648c51a85c0898931c01f1458611be30c5b2000a81502a0540a81502a05413a0c8190320640c8190320640c8190320640c8190320640c8190320640c8190320640c8190320640c819032 (by decide +kernel)
  have f : upTo 24064 := check_roots hd f 512 0x4a0941282504a0941282504a0941282504a0941282504a094128250ee548510a211c3549511b20c574378da2ee1644c21b1922f0898690d23486d87d0fa548c611c27a530658ac33c62c6b92e140370749ac15023446a3d208670680de2921b43686d1e02444893718a44c899f35183203589a134190320642e25dc4e07e15c11c2384708e368959021702842e85d0ba174818720c22d4721350fe1fc690aa1543246491c2d84c84a0a41482901f03e0700e01c0380700e01c0380700e0698ef14e4a07a16a204450c617113e3387b932208478b91131445c0830ba18a3144009d112460408ac126538720e9110220330660cc4f8438870ae15c740a82b8574690d21fc260760820841082103b0760ec1d83b0760ec1d83b0760ec1d8841082104208416a41c5b8f31525f8a707316653c340680d02f13f0ed1d23682e05c0b81702e05c0b81702e05c1944948e8c80d853c468d6216530918a40c0120240482343786909712e25c8e0a735a3083186317c33480932118530928560ac1582b1c11a6434560991963644a1060fa1f48b94e116350b80740e82e0528ce18c49c388b6150274c88c12264bc7d0e72302d4688b215c37c650b0160678660c812c4f46b8c019e2803f14d1764b8498490921248c8b11621e04c29c19a3343f87f0b616c698aa15486c8786f17e2fc5f089112154658d422e5a90689215623c820881102204417a0a81502a0540a81502a0540a829c4713f0c4188310800f21e43c8ac1584783386722e3482504a0941282504a0941282504a0941284b897122244510a210820c418831082ec6d0b011a5c01b03606c0d81b03606c0d81b03606c0d81b03606c0d81b0361288847a8d61f42a4cb12e118230b584b09612c2584b09612c2582a0540a81502a0540a81502a0540a81502a05439c558ab29c4b82d05a0b41682d05a08610c2184308610c218520c81f070142244290520a41582b00f01e (by decide +kernel)
  have f : upTo 24576 := check_roots hd f 512 0x340680d01a0340680d0620c41885b9a82041d4708821182304c89e4181782f0961161e07a17e2321942c0a518e4246e17929a3e82504a0941282504a0941282504a0941283e88a1222446486e10821042084108210438d31b43684308811010020040080100200400801002004008010020040080351530ac13a4aca18f8168320640570ae1e43c879298804608e90ba1742e85d0fc4508c1b528e2a47d8b72ac2b4638ce0e619c33a5e1442887b0cc0960b41682d05a0b41682d05a0b41682d05a0b41682d05a0b41682d05a0b4168352984b8a709c2be23c478611961e83d0e911c2c01d03a0740e81d03a0740e8e89462ba1582b0560ac2e8fb0b941a4b87a1181944504b13d32855c6088d11a2a05991e1002006d0b51e6388f08cc0de424bc97d1a61d03a0d71ae434b507b1923247495d0b81702e05c0b81702e05c0b8170368280500a0140280500a0140280500a0140280500a0140280500a0140280500a01404508a1141e83d07a0f41e83d07a0f41e83d07a0f41e83d07a0f4440851d219833066108210420d71202684d0ab20489c9f89712e180300600c04348c0c91920bc110220440881102204408811022044334668be1bc5e05b8a817e4d88084d09a1342684d09a1342684d0a4148290a11ac24c4788f0e018c318632065e8288510a214467136294138270d309e13c2784f09e13c2784f0620c4188310620c4188310620c4198330664dcc994c0d41fc468aa282260280500a0140280c619a384a80a20dc29ca10cb4c03a03608c1b42d8488911562e0598f317e4ac588b111622c840f01cc451130a51a01cc3d0ce082104208ef1ec800a784608c3908209a134a88561431023c46a1400ca1945e09c12e25c4b8fb1c21882d05a0b41682d05a120498be15c21444c668da112224412011a41ec4408810e21c5490423c4a04c9183825e0d788310620ca09691e81c4420841082104208415438c12825 (by decide +kernel)
  have f : upTo 25088 := check_roots hd f 512 0x1c432c4d04d09a1342684d09a1342684d09a0e41c8390720e41c8390da1b4cc042084108211182e033d038fa22e3dc3e87d1a634c4c9260f21e43c9b21a2208310560ac1582b13d20c2b8340680d02a06e0b520650c2704e148290520a4144299570d71ae45c951a12503485d0da21a20c418830a81502a0540a81502a04f09e13c2784f09e13c278cd0e81d06d8650aa1f842084108210420cf2b82508b8d310a2342384708e11c7a9421644ac4608b0a21442885110c2c4528520a41485090f20425c4b89712e24c280500a01401582b0560ac1582b0560ac1582b056341299222fa8f84d09a17e3cc5a8b51961c83b87722a2f4b810547a508558701563808891e3de3ac3da0b0c21844b05c0b81702e05c0b81702e05c0b8290520a41486a4a116a0dc2888a1072085743a8671004211d0c9192314c48cc2403380a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0142302ac5589712e25c398c5202234b008310620c54060090120241950f21e43c8b043822c458f31e6574800841082104208406e0dc1b83706e3f87e0c40ec554560a210e218820f11383445f87129a220440880d648c448891a84d4330660cc1bc9a106178244489222ba3607006d0da1b4690b525010c2184308610c218430865303f87f398314d496b14a18c319422ee1682d05a0b41682d1143064e4a08d33fc32cbb1181423347a15d120378558ab1b4368600d11ae470a79034063ccb8849092274a90ca15046ca60db13e31c5f91a1c2384a193f2261a0340941642003b8770ee5a8a40f91982b05609712e23c478a41480680d01a0340680d01a0340680d01a0340680d01a0340680d01a0340680d01a0340680d01a (by decide +kernel)
  have f : upTo 25600 := check_roots hd f 512 0x6c0d81b03606c0d81b03606c0d81b03606c0d81b0361e05f0568a62b048c540c91a86448190f1b64892815f298418958de37c5689a09924a1742e85d1569107b8b71ae2843d0cc3442e1569711049745d8f62984145715a5342f0608620c4188310770ee3684a22b17e2cc4c0a50fc57c830eb2302a48991c2ba450180300600c01806b2e43409189319a2b05608310620caf8de1243cc7995729a3245a8c92723902504a0941282504a0941282504a0941282509712e2444887f0f6210420840760ec1d83b0760ec1d83b0760ec1d83b0761b46e8ce3bc214b014216e1943c0b21622c4609701e65d8840d61c41bc8984508a1142284508a1142284508a104208410821142284508a114228871664b0c513323a6045088e1923243086119e3708c1b211e23c440881102204408011a2a4190320640c8190320640c8190320640c8190320640c8190320640c8190320640c8190320640c8190320640c8190320640c81f03e1286048a1a81542a8550e91807247b8ba19a1f43e87d15a2f0b215f17e2fc4d8b21e6288510740e819032064148290648c922e3686d0a81ea38433867226450ac09712e208a10d32fe3303613615c4c5088e42d260c6f27825e33930091122470300600c01808c1181842742d05a0b41682d05a0f4520898d00e41c8418831062845b0dc1522a43720a194990561591607307d98918a29c708da1b43e06a8f019e3b88d13d1082103b8771083245c16a1e844c698d325637834869138164550f30fe1fc591b11ac5545888e0981302604c0981182307546a460640fb2c84243d88710e2604688d25622c45955118278510a014829055888110220440a61282d0451541946648f8e41ec198330630c639c5a8cf508314608de25a1e05b1641ea418698af192324499134a448c401101ac25c4b89712e2c05810b20865c548570ae3392d8b713a6ac8c1180e68349a8a126840853881190514690d0 (by decide +kernel)
  have f : upTo 26112 := check_roots hd f 512 0x2aa35c9a8a01b631c681aa1562ac4a0c52027748991c2362ec99899282330b08f30d829cbd0921102204407e1c2a9ccaa9f152460bb8cb1ce358cc8911223683c0822f42c4330660cc338b50fb0f611c2384708e1702e05c0b81702e05c0b81702e05c26a40c4e0e436e2b0668cd1c034c6b88c118634470e52e04ccb002304608c1182304608c1182304608c1182304608c1182304608c1182304608c118f52706ac829013025206e0b00e81d03a16a25ea78ba04d09a1342684d09a1342684d09a4ac671081d6328558ab14a30842084108210420290520a4148290520a4148290520a4148290520a4148290520a4148f52482c45888510a5c0b284308610c2184308610c641111d2274aa9f81fa200a60990c236832914198250799501a8314520a4148290520680d01a08f17e32a3c08e84e09c24c700e035e46c818aa1542602d05a0b41682d05a14c2ec89840080100200400801002004008010020040080100200403321e83d0770ee1dc4408811053d3506d0da1b471a3d17e41c1e83d07a0f41e83d07a0f41e83d07a0f41e83d07a0f41e8c71142288c08e1c0478821421182c54b8c51642344106f2a236c478600901202402604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c098130260fe1fc640b02622fc8a21122e330798f72d236c7d8b52163842a0530a81502a0540a81502a0520a4148420842b83446a90203e07c0f81f03e07c0f81f03e07c0f81f03e07c0f81f03e07c5886c1643682a91c19a1d91391b1a06c4648c916e294220440889dca40d2170560991041d2878a60a914e6f89389712e25c3a0740e81e45e15a19021c439a3180304a71f32402b0560630c6124248492482d02f05e1be1b86710614428844088110220911371e62c07307d06c0d81b036 (by decide +kernel)
  have f : upTo 26624 := check_roots hd f 512 0x660cc198330660cc198330661147b8b418a3144e85b0b616ca60500a0140280500a064cc70e51542a03c8790f2560668cd1e68005887f0fe1bcbe1531822d45287c20618831062110144288510a21444e0a214462ce9128198380701fc2124c8579141fc5285b0d31b432c6f0f50cc1983310619427c418831064b85e0e9112224558ab0ea3846b85a0b41682d05a0b42907d871282678450520a41483486918a22c459bf18e5702504a0941282504a0941282504a0941282504a1ac3d8488910b0278460841082103e87d1081502a0540a81502a0540a81502a05711aa781e03c0784506e2142ba2e8588ac0c21845502c0580b01602c0580b01602c0580b01602c0580b01602c0ac1582b05637e4045b12519c554528f528e2f05794128455c409210aa4d9458e81901b8700c51ac674510a2398194688f01c83a4748970f025c4b96d1382705584208410821042184370b80e15022fc5f8d02021f83809f37453c5488710e1ec520a417035c6b93923c32cb81892561a0341a52ba45c300600c01803006b1c61d03a0741e63e8410c908c1182304b09612c2584b09612c2584b0961c83910127aa00be0de07e0fc1f83f07e3f46d0aa1542d87094c12886c7a89a0fe1fc3fa1426e224448891a634c498640c8190321551ce410a788a11422c458a01e44783c8790f238d290bf4462ccd29be13a5c0b48c11c03808288c15a2c05813d2229d44c06d0da1b4368a211a620af8c919229c9b0b443a594b01951c24506d0da1ccadc6e14111e21042084108210420fe138270739560d41a8520a416a25c4b86712e4fc819a62aa4b87e8d70bc178588e9254574379b510a330508b20fa1d4d00f50ee1dc3b8ac3263ec692232aa71c4b23d2ee460550aa1bc1e83d0bf17e3281d03a0740e81d03a0740e81d0da10c7b0a309e0ba1742e85d466450ad8d11ee18c319894983f13d04c0981302604c2102c04389a1342947d8d5 (by decide +kernel)
  have f : upTo 27136 := check_roots hd f 512 0x3606c0d81b03606c0d81b03606c0d95d1783f04a0d41262a4559451382711e0af0d41a8a608f11e2c8808de14c9248018a1e82e0a70d61ac2d43e87d0fa1b43686d2f8338db9093d45603907223046044088110220b61431ce1d03a0740f02c0510a21aa27c8112a3883c05b0fb1503e8402015242fc5f9691b42cc660660cc1984d0d71ae50c658ca280538629141322b0649531122246e2a918630442084108210420841422843094c130574941231ac290520a40720e41c8390720e41c8db1f6560788b10de3c0672032083d4b508b11641c4094c4a825c4b89732e1a4348b829c2bc3f0ab15651c918a916a3686d1652d43a4d29562e24146b89622628046044088110b593a0d81342684d09a1342684d09a134269011f40f81f03e07c0f81f03e11a3d492a8318443c300480901206d886190250799032a6194498f428644c840a827a82c188310620c4188310620c4188310620c43a8bc1583486908f0fe1fc6d0cd19a3ecb98b710e21c700e04a635cb493720c378b20f117c3d4bb8f00ee1dc3b89a1342686612f1705093c0a1230290520a4148264919431643a04f0d61ac3409e9ab19210420841082220340680d0220728981303ec2704e15220c4193622e4f01b83706e0dc1b9550c81903207a0f43689314c26e3487809d2181782f0a62823783e87d0d625c4b8891125d0d529052e520a18a321e2f0761291c83f06a11710053c898e14d6228450cc2304607d0840ba1742e85d10822c550cb32e2b0560f71943d8ac1dd1c4574510a21923243c1b11e0454af84f09e13c2784f09e13c2788c1b438c6a8bf17e31c49118128214590d20e81d03a2221261242484911a4f4538760ec578818cd19a504520a4148290338671422ac558ab3561702e05c0b81702e05c0b81702e05c0da1b47808f19856c318630c68f45e0991320d41a8fc1965209895c2be4cc650ca08a1142284508a1142284508a11419833 (by decide +kernel)
  have f : upTo 27648 := check_roots hd f 512 0x2043cc398f53568505f8bf1602c0b024a20a2b0690752382684d11713248ccb8c011c4e08e8fa15c42c7d8790f21e4b68e4230460a10f125e4b02504a0941282504a0941282504a0941282504a09425c4b8910d41a82304608c210420841082105588f11e204a10dd0ee1dc3ba203024bc6d0660cc1988415d2505f84989307a0f41e83d07a0f41e83d07a0f41e83d07a0f41e83d07a0f4691232a21b43686d2984501502a0540a81502a0540a81502a0540a81502a0540a8150601c03d4520a41482905508a114508898f71fc434c01483742704e0fa1fa1fc3f91c1ba43c6b8d714e280560ac0e41c86d1062d2540760e91e0478628cd2125303d118230550699e532a404a68690a2144288510a21d03a0be194324648cb1ea31c690f31ec3f899251118194329421342685d2351f62644c8e81562ac559730f05fca194f230460378980fa1f42f05e38e5487190527248c4688d22621c438d41ae09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c6e09116a3148d9f32ba2014912b2042a8550e01a433085946194a946488f11e220440880c8190320f01e2904560ac2081ecae8e91d22b82e05c0b81702e05c0b81702e05c0b8170c48680d03846b82f05e0bc1782f05e0bc420841082102184308610c2184308610c8f11717e224449010fc0ec1d83b0760ec1d83b0760ec1d83b0760ec1d9601e06590b9283ec670930b727a1d4880d23dc1cc451132125683706e164a38428ca08e11c2384708e26835a9d2e23e04588b1322d45c1911904608c0e427a3686d0d72a8774541cc38a2605f0770ee2c0a605a0b41682d0570ae33c318630c62a84f0594ba230460a10ac1582b0560ac48c3f87f12e25c4b8ae286460410a40ce19c520704702fc5f8db2024c88e08d1a4554a91042e25506a89d23e54c8991311c4ac661a352e308628c522e32c0d81b (by decide +kernel)
  have f : upTo 28160 := check_roots hd f 512 0x640c81d03a20829d499141701e0440711102207c8fa3265a430048090120240fb1e62d86b8bf17e5b43f8540a81502a0540a81502a0540a8418472471e04b87b11824a4f46b09d1cc2b0330660cc198700b216433c9120319232442885190321300a1374354748b0138664548a90d41a857089112330a787d0fa1f44111c1d83f0928f31fc3502f05e11e3705b8901222ac5585d0ba1742e90516a604990f6280a60e68991a635c4d09a1302606f0a404809012024048090120243b01d43a9db1d67f83809712e25c4b8da15a4607909317e3a4ed85c0b81702e05c0b81702e05c0b81702e06d0da354670d93121582b0560ac1948b9c909a1342684d09a1342684d09a134268cc2981142284508a1142284508a1142284507e0fc1f83f07e1142284508a114228770ee1dc6990605a0b41682d05a0b41682d05a0b41682d05a0b41682d05a0b41682d05a0b41682d05a0b41b0340680d01a0340680d01a0340680d01a0340680d07817a0400801002004008010020040080100200400801002004008010020040080100201082104208e1362f094122196330540b92305285b06c148124248a41ae6c421042084108578b10e81d03a0f626446d3524a554304af899134268cf0d227883855098154400940911228909589011e1a034068226538590b21c61382707f10a25c4b89712e5307097a1a04106e2601462b0561704002c05807619c4984987812a45c881b219a334938e41282b89e8b516a324648820c618c5fa3e190320659521ce5347809e2fc4f87d1571a62e07d8fc1b43687e91b1781f43e87d1562ac4588b1a4348858df238294ad1523a4aac388b64a82749911d1823089f0f528041c8c14f204418310620c4188569501622c4a60a815e444828c519e4fc950de13855cc08670ce2d0520a4148290700c629e13c2784f09e13c2784f09e20c41883154874400c719232465141226368660cb16e2ec900a7 (by decide +kernel)
  have f : upTo 28672 := check_roots hd f 512 0xb41682d09a0cc198330da1b41d03a074192324509261c2658550aa154798db9ab1c66646519e1d234c5f8e72ec404530dd1a45a48c089112530bb88e1c0200670cf18a2d4688f416e3309c0ba2e235c9596a140868529230dc3ec6e24b314584720e627e414588b11ac1f8560ac27c1a8350712fa548d60fe2284788c1182e020c418832542905208a1143043e0da0ec5e9461962223a44788f298308aaa6431445c3292d2642b87d0901e82ac558ab1924186c0911223807004708e11c238470f0ab0fb11423022c4594c2e012c2584b09612c2584b09612c2584b204274808cc19844ccb8500a0140280500a02886b0db1f0490a117c330270a60ad2f44d8e092515426c550e11743d46f0b5126190320641082104206d0da1b4368991ec1c04607f0fe2986a1ae1342504b89712a31c700e03582f8608b11622c49a95f47634d32a30494308ba0e211022044088110694db9551e61d4b88d7194528501522dc1f43e90b2ba338668cd29023446841082104208510a21445911144250cb88e102a0540a81502a0540a81502a0540a81502a0540a81502a0540a81502a0540a81502a0540a81502a0540a81502a0540a81502a0540a81502a0540a81502a0540a81502a0540a81502a0540a81502a0540a81502a0540a81502a0540a81502a0540a81502a0540a81502a0540a81502a0540a81502a0543106219c35866890446378378911225a8ed8b11622c4660b81b45744e11e28250c988d50a41482909214226c701c42fc89cde08310620c5614d1c82e50e9af2aa2fc4588b2ba4ac3f0f623a2644c0980e81d03a09a1343a49f093244370698b022644c4b89712e25c8288710e3485015d12880cad0c71b65608e0670ce1302604c098130520a4148324298c919033c6812e2d2338190320640c8190320640c8190320640c8190320640c8190320640c8190320640c8190320640c8190320640c8190320640c819032 (by decide +kernel)
  have f : upTo 29184 := check_roots hd f 512 0x500a014028226338408d44362a84f8941c0414590b226a2946998b1a43ec929031a0238a79331a2670a115d15a37c4f0651ce1fc2987f3a4ad85c0bd32e2284509712e25cbc16535842d219711922643e8770ee378248490921a88d9971ec2a4628c533e21c3c8790f22684d0e11d010020040080100200400800ac1582b0560ac1582b0560ac1582b0560ac158640c8190320a2256508a90a81662d4588b1162338671181843d4c68bc1a6240b50ab1562acae909320284680eb2f85349711a18e57c7b09114e3e9260540a81502a0540a81502a0540a8150a728b2665a4580b0312458798c8190384708d71101a43488811050d3f959118230620b610a2a8550aa1705307e92623c328628c51c045c729774a62b46e13d20c294828e70ec7105f0e90c618c319b21a83acdf04608c118d120e0da1b43686d198338608da1f6348690a4148290520a44c61f84f0af1a264c310620c4188310d80f843c4a1431583c5319af13a1e03814c112224448b31e83d4829000f42604e0b71364104b89712e1cc8c14b2064086408310620c540a811c32464a690aa2684d0680d01a0510d53545088b9ef09c138ac16e244660b8a08212314628d425c8d4aa8b01c84f4538da0c232c7308a1706ac6993319a7d0750ce19c330408cf1b26dcbf11e0ac1582b0560ac8d4d311c1f4ac0778aa1545c8719ea2ee23c478ad3da5b8e20d71ae21c2184308610c2184308610c2504a0941282504a0941282504a094418960911222f083971108210420841082109411c1923246492217e2d4339cb1ea8883e87d1662dc378a4148290520a430e48c2c05d0ba1747b0720e41782f0c51f6364658cb1805189b09e286339288cf43e4a04607b1ca3441f03e07c0f81f03e07c1702e05c0b81702e05c0b85dcf185b0b6a445b12b2021645808209e13c180300600c01804f09e214510a2130260740e6184264c393250e25c4b0970b41682d05a (by decide +kernel)
  have f : upTo 29696 := check_roots hd f 512 0xea1d43d07a1f44f4ae8b52a43748e20235e1f0bb0b01602885120b1965942b8571d82503506a2541f8c60dc1c2384400720e46805b88b1163a4590b2268368668cd22644ca19011ec380700e628489ca788519c3acaa8e320a4106b8d720c2804b0a819e7f86b0ac15823c4788811018c3188832a25c4b89712e3404c0983126186f0d22783885397c1f6188310620c4ad4a31131706e84c8ab0660cc198330660cc198330660cc198333a24fc4d8690d2230461182084f44e0500a0140280500a04e041883106294838da1b42b8598fa2286711a8770ee440b81ab18e330e68aa0e81d03a0741481845203d07a0f41e83d07a0f41e83d07a0f41e83d07a0f41e83d07a0f41e8b72ae57c3f87f296414c30d41ce2b43e87d0ba1742e842084108210420b64c8300480901202405c0b81702e05a0b41682d05a0b41682d05e0bc5dc7fa274f48684992b2000b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c0b81702e05c1142284508a114228450a2144288512263585392b1bc2ac558ab298438798f34523007d1180e03a51d8b11621302604c0981302615d2aa7505f0d21a63207d83b0760ec1d83b0760ec1d83b0760ec1d83b0760ecfb0822a43805299f29c264898aa1542a84e86c0e623c338671946dc4e09c1ec37c781262688f48d9401342684d0a42984a87d17a0f050c568e72f832c6b8d71e2214a10de06a0d41a8801103586b0bf29e1f07207e19856c3d07a2262a481a5d19c41c7e0b818e9f8619183562304613f3324a8aa92e144288a10d31a42b05613d29a38c700d11fc6ac6d9cc33c1d5248c82641481c8390720e41c8390720e4648c93d80dc1b83706e0dc628f120a3eca11972082ac558ab16641c650e914e2d44188310620c958de1ae1ac608a0112224140280500a0140280500a0140280500a0140280500a0140280500a0140280500a014028 (by decide +kernel)
  have f : upTo 30208 := check_roots hd f 512 0x3a864cd327a170628598600c0180300601602c07c2531f63d87312e1d2250818d0284ac4d904108210420841290701068d82362d45a8d11b432c430d71ae2b03c23b1aa3a07b8d31a64b4bd0b211814cb80690d21a43a87518a2fc5f9180e41c8660cc298240928ab1562ac520a41482905b889112224cb11e2d43cc951461f01282504a0941282504a0941282504a0941282504a0f425c4b8912b053c511ca10821042084108210550aa3b0460108210420841082104208410821042084108210420941282504a0941282504a0941282504a408a40a010434843887170385058d423a1f8820fb0d01a0798a91522cc738f63781382714d3188ac4f9691002005811c36c450a60fc2ee3304f09c13a2748f23516a334668540a81502a0540a81502a0540a81503686d0da1b4780ce23a5243a0740e829cf2a1d1582b0741431fc24cc08e519e6243b8770ee214428fb08e11c2384708e3606d0a61e680c7b08b116340708d71562ac558670ce11022044298354688d23bc50c6a0e01c034c6988811022044088148290ce96b19632c3c8790f2560810e328c4e10a11c2303c07a9952083f8829321542a8550de11e23c6608310620c589a6182304380a229c1b07110718a3143d8c81e6760d187d0fa1f4598a144e1fc3f87f2d236c330660cc3245f88c11833c4b89712e25c580e41522d4568bd1305706b8b926a280c6a0e1ac340829172583a4650760ec44c488d21a4350d309907e0fc1f83f07e0fc4488916e5c4b82553024c83994209e13c2784f09e13c2784f09e3f0ae89e42e5cc4d09a1342744e1012984b11c9cc2e08f85a13d47845d0d08d11a89c3286519a334558ab15612c2584b09612c2584b09612c2584b108210420841b0530a615b1fe3a474a8117033c700560ac1582b05627021c4393c114228520a41480700e01c0380700e01c0380700e01c0380700e01c1a62ccaa8c6416728411581bc40d4613f (by decide +kernel)
  have f : upTo 30720 := check_roots hd f 512 0x6c0d81b03606c0d81b03606c0d81b03606c0d81b03606c0d81b0ab1562ac280500a0140280500a044c7d103356314b891917057c5d10b2304105f0f63cc65c659601e0a285904c0981302604c098388bd0aa1541f43e87d114244340680d01b880a4b10a2147495d47a3846892e30c258660e52da4a8390721c038091992192324648fc2641fc3f87f29834c548f31e62b86a10b1c83e89f8752ba25c4b89712e440cb0570ae1e10208310620c418a8182ae0972271946a4830f013094c588b125029c538fb20223856942110220440880ce78ca091311622c8415214c4608c11d14a488748e929c308628b01325a8520a4148290520b32221b43686d0da2b01e03c0780f01e0e01d0498990ba1903205c0a21443003d28e20c3485083a0740e81d03a0740e81d03a0740e82184308610c218430b01986b8f21407202304608c53c8491730a4905796a4082704e1321ee1f0940ce1cc27c4e8f52be2a84788f0700e01c0380700e01c0380700e01c0380e8678678c122a4505b98f17650c4488911231c420840d821042084108558aa0e00fc560951071d6520549281fc5a4658650ca4e0fc0c528e5b03b8770eea24588b116c4786f1d028640c6915f1ee2a0401040b25046c1221ea620660d31a8400778da1b44c88c08710e590320640c8190748ba29e324648c934a76c5c17a30cad13c08d11a48cb013512e25c4b8971582b08f0fb30a5b47088a0f21e43c8a41482904c0983f8328ca8cf1c03813e8f21642c8721b71562ac5586b1ee1682d05a0b41342684d09a1342684d09a1342684d0a41482914c1424d9328f11962ec8f0fd0c618c5f8b70c4188310620c41cc628dc1541702e05c0b81702e05c0b81702e05c0b82684d07d0620c4188310620c4188310620c418831062220440881102205b0830d41a83f8c955e6ac990b1102184308ce152380720f544e6f8c305e0bc41c7394825e2e87e95d178404cc8cf (by decide +kernel)
  have f : upTo 31232 := check_roots hd f 512 0x122658728ce0a64f0ad0f5254800548af2c019c338791a66247d93625c3914706e0dc3e41782f05e0bc1782f05e0bc5394219e218820a52fa290520a41482846b0a213a51c5a8b511c2e06b8d72502808c0fa56439c2d85b27c45ca70f4100200648660cc198330921c233042084108208420290520a4148290520a4148290520a4148290520a4148290520a4148290520a414a042d41ec588b11623a4a627509612c2584b09612c2584b09612c2585c0b81b436a2319c7084c1fb112224580650ca2ac559060ea1d42e85d0ba1742e9d32284f4968d52981142284508a1142284508a1142284508a1142284508a1142284508a1142284508a114bf87838aa30700e01c01002004008010020040080100200400801002004008010020040080100dd96a4724fc549930bc0d01a0340680d01a0340680d01a0340680d01a0340680d01a0f809e13c2784f09e13c2784f09e4609e9701844785f1a518e204450a514c34c698a4148290520a40c21846294711a234f108310620c4e0f30c0120240480902b4808b40f435c6b99e14033c4e8911222c43a0740e83c0659353a09e06c89f1d24fc640c81ba8e46d92f2a65c0838ac1588f46e1712402c0580d01c8400741b5110220440880d64b0821761562ac558c9192325350b32701f0b81ba18244c89ab311622c458bf2f4334470d21e6248bc1d22985304b8970ee1dc3b99642c4dc1602c0580b01602c0580b01602c0580b01602c0580b01602c0580b0160b51c05187486a0d44010c15d2ba82c629044841f85e17033c44c678a925a3682a8db3324dcbf8e429e4786e1c02d632c8c0f71ea2649f2574462a05414210821042084108210420932985c45386f0de4081f03e07c0f81f03e07c0f8c88fa0e653c448891123444608c16223c478a4148290520d20d21a43489a19a334bc13f1c2384961181d2288510c117a284700e00ec6588b8b01602fcc703606c0d81b036 (by decide +kernel)
  have f : upTo 31744 := check_roots hd f 512 0x23444c308cb2ba4a06210b2602b51aaa118418c318632be3905d93f2d40c8190320640c8190320640c8190320640c8190320640c8190320640c8190320640c8190320640c8190320640c8190320640c8190320640c8190320640c8190510a244c89a780e41c84b89712e3f0bd0d61ac3cc9e0ca1602c13515a44e5b4960a114241c5f8bf23c2804507e33a288510eb1262a4548a4148290520a414a4ac4c04d09a1342684d09a1342684d09a134269022d46d86910f2a44a8788f617c1b05c8da15e32d2a9372224b04811511a234c48b6216220440570ae15c698f84488a14a875184370700c9192264798f31642c8b717a2509885719d100200e807b12850cb00d52304a86608622e5542504a0941282504a0941282504708e11c238470941282510650a2444588b1168e466884108210420841082105c0b824a3d0818780f0268aa8e91582b0359721f438c7e1b126e4f8989242ae60c5589b11c2c46d0ce19c1f43e8f5182304e819e1b64b8640c847e590708e1228380700b016032c6e0de23c2a8550aa1f61c05e10a2424a04e1481cc8dc35058124638a9096254a289017a426490648740e81d04488936c574ae89d184460ac12e166358290520a45383f87f2602a0540a41442904f0a02f84cc89a2a50c2987688710e31c4b897118230628cd1d028c3d1891642c8650d9204705540e20d21a4348fb1b43686d14c25c2b8e20e72d436c409962303484788510a664618b516a3786e1be2d8398498f62aa2e0bb1042104a08f27822634c568c817e50841883084108210420841086a1ac548834a91ab52c5c09717e238354a88591323d43e08a1143cc588b11627407b91819232464a2b1f635c6ba440d01a03414222c330978d0286138270b01603085b88d11a250899130e651c6c8fe21ea809212e1ec5a8668da29e2a8550aa1c02684d09a44e398629761e24ac6f14c1102204408811026c8c11834242caf891 (by decide +kernel)
  have f : upTo 32256 := check_roots hd f 512 0xfe1fc3f88d29a4b8a88cf422538580b01c03301302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c09840a091660dc1b83706e0dc1b96a1963384f0b7226370b68e40b41682d05a0a81502a0540a81502a0540a81502a0540d6238470891122247018c1a43847095417221c438ac178410a799e144264558ab3143a4748f510620c41883428330771f20e24409795d148290520a40d41a83a98642e16c2d85b14a3287397f2284605a8b52863686d1320fc4714314e212334548a71621302604c0981302608c1189eccb0ec1aa74c640fb160248720c04a42684d09a1703707e8f02a45e02484909252c920f31e68f0970de41a338671da28832c701051c24746b8d70f64505e8e91d2a3c2e05c0b81702e05c0b81702e05c0b81702e05c2d25083c08a11e5309293318a315390f14362cc738b738e31cb68802e04b8920bf2569f44e09c1982b87b0c332a478340680d03687e9300e81d01f83f07e0fc1f83f110220440ca316390840ad1264f918a1a13a3404119e1ea354280500a0140280500a01f43e87d3bc2b01c8390720e41c8390720e41c884108210420840de1bc9a8672842d45a8d11ae284508a013e3386123e2fc42c8c1181542a8510a20aa39d288f61622c4588d22d44952808b116290520a425c324648c914a1782f05e0cc198b70941e06dcb487a14e2645417731a34c698eb20c314488910fe1fc3f8c73a65ec6603b0760ec1d83b0760ec1d83b0760ec1d83b0760ec1d8bf17e37074901264354c48ca16e1946f0e007a0f41e83d07a0f41e83d07a0f41e83d07a0f41e83d07a0f41e83d07a2684d13f23c2d86b94f21257ca612c298204a70620c4188310622829e8780ce238460300600c018030092 (by decide +kernel)
  have f : upTo 32768 := check_roots hd f 512 0x3a435c5f09c138400558ab0d41a898965182304f40c518a2504a09810429c4608c2503410f93e0bc1782f0cb192324648a8150474548a92362c8a10fd1bc378d58d424c39c4e89d19c1a4348692164a8a190116e394ac0ba2f438070106114228719cd21e45c7e0840fe1fc3f884108210b51932083686d08810c220440881107344c87151a330a614c2344786b0d61944446791c1f62c4588b13084f4b80680d01a1440b0160715119a0190138270570ae35c3c8790f242c841d31b8148290520a4284509012643748c11820c8e4698750ea6b1212a352a39ca7a60302a503386727a1c0510a21ec6650e04b05a0b41682d05a0b41682d05a0b41682d05a0b41682d05a0b41682d05a0b41682d05a0b41682d05a0b4520a4148290941161b42b44588b0c2184310620c41888f8a54c64ac48170126190320640c8194328d623c504b50c0254494a60b2164330550aa15433c5b9af12e25c4b89712e48ce81540fc370e608310620c548630c618c810b61f291c838f310e21c428853821bc37a01256378668740e81d03a2681c82e4970f50f60740e81d03a0740e81d03a0740e81d03a0740e81d03a0740e81d03a0740e81d03a0740e81d03a0740e81d03a0740e81d03a0740e81d03a0740e81d03a0740e81d03a0747a16e21c778688c71d241d471952302789514808610c2184308610c2184308610c7993221e2bc4608c2383ec4011b132348b612c32a440370531ea280941062ba394508a1550404ae10934a328571833ba44c8998525c9283e87d044088110220440881102204408811022044088990bd1908fca688a1142dc5b9831b2580410b20e62b0520a4148290520f04163d8940a335e520af8e91b42943d07a11e1dc3b8771102204408820632c6586d0da1b40b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b0161622c4ae94c (by decide +kernel)
  exact f

private lemma advance {j : ℕ} (h : Result j) (hj : j < 653)
    (ok : fit j = true) : Result (j+1) := by
  exact advanceWith (seg:=segment ds) (K:=K) (fun l u b h =>
    segment_spec tablePrimes correct_ds l u b h) tablePrimes tableRanks h hj ok


set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private lemma allCounts : Counts P C 263 := by
  have h := result0 tablePrimes tableRanks
  have h : Result 1 := advance h (by decide) (by decide +kernel)
  have h : Result 2 := advance h (by decide) (by decide +kernel)
  have h : Result 3 := advance h (by decide) (by decide +kernel)
  have h : Result 4 := advance h (by decide) (by decide +kernel)
  have h : Result 5 := advance h (by decide) (by decide +kernel)
  have h : Result 6 := advance h (by decide) (by decide +kernel)
  have h : Result 7 := advance h (by decide) (by decide +kernel)
  have h : Result 8 := advance h (by decide) (by decide +kernel)
  have h : Result 9 := advance h (by decide) (by decide +kernel)
  have h : Result 10 := advance h (by decide) (by decide +kernel)
  have h : Result 11 := advance h (by decide) (by decide +kernel)
  have h : Result 12 := advance h (by decide) (by decide +kernel)
  have h : Result 13 := advance h (by decide) (by decide +kernel)
  have h : Result 14 := advance h (by decide) (by decide +kernel)
  have h : Result 15 := advance h (by decide) (by decide +kernel)
  have h : Result 16 := advance h (by decide) (by decide +kernel)
  have h : Result 17 := advance h (by decide) (by decide +kernel)
  have h : Result 18 := advance h (by decide) (by decide +kernel)
  have h : Result 19 := advance h (by decide) (by decide +kernel)
  have h : Result 20 := advance h (by decide) (by decide +kernel)
  have h : Result 21 := advance h (by decide) (by decide +kernel)
  have h : Result 22 := advance h (by decide) (by decide +kernel)
  have h : Result 23 := advance h (by decide) (by decide +kernel)
  have h : Result 24 := advance h (by decide) (by decide +kernel)
  have h : Result 25 := advance h (by decide) (by decide +kernel)
  have h : Result 26 := advance h (by decide) (by decide +kernel)
  have h : Result 27 := advance h (by decide) (by decide +kernel)
  have h : Result 28 := advance h (by decide) (by decide +kernel)
  have h : Result 29 := advance h (by decide) (by decide +kernel)
  have h : Result 30 := advance h (by decide) (by decide +kernel)
  have h : Result 31 := advance h (by decide) (by decide +kernel)
  have h : Result 32 := advance h (by decide) (by decide +kernel)
  have h : Result 33 := advance h (by decide) (by decide +kernel)
  have h : Result 34 := advance h (by decide) (by decide +kernel)
  have h : Result 35 := advance h (by decide) (by decide +kernel)
  have h : Result 36 := advance h (by decide) (by decide +kernel)
  have h : Result 37 := advance h (by decide) (by decide +kernel)
  have h : Result 38 := advance h (by decide) (by decide +kernel)
  have h : Result 39 := advance h (by decide) (by decide +kernel)
  have h : Result 40 := advance h (by decide) (by decide +kernel)
  have h : Result 41 := advance h (by decide) (by decide +kernel)
  have h : Result 42 := advance h (by decide) (by decide +kernel)
  have h : Result 43 := advance h (by decide) (by decide +kernel)
  have h : Result 44 := advance h (by decide) (by decide +kernel)
  have h : Result 45 := advance h (by decide) (by decide +kernel)
  have h : Result 46 := advance h (by decide) (by decide +kernel)
  have h : Result 47 := advance h (by decide) (by decide +kernel)
  have h : Result 48 := advance h (by decide) (by decide +kernel)
  have h : Result 49 := advance h (by decide) (by decide +kernel)
  have h : Result 50 := advance h (by decide) (by decide +kernel)
  have h : Result 51 := advance h (by decide) (by decide +kernel)
  have h : Result 52 := advance h (by decide) (by decide +kernel)
  have h : Result 53 := advance h (by decide) (by decide +kernel)
  have h : Result 54 := advance h (by decide) (by decide +kernel)
  have h : Result 55 := advance h (by decide) (by decide +kernel)
  have h : Result 56 := advance h (by decide) (by decide +kernel)
  have h : Result 57 := advance h (by decide) (by decide +kernel)
  have h : Result 58 := advance h (by decide) (by decide +kernel)
  have h : Result 59 := advance h (by decide) (by decide +kernel)
  have h : Result 60 := advance h (by decide) (by decide +kernel)
  have h : Result 61 := advance h (by decide) (by decide +kernel)
  have h : Result 62 := advance h (by decide) (by decide +kernel)
  have h : Result 63 := advance h (by decide) (by decide +kernel)
  have h : Result 64 := advance h (by decide) (by decide +kernel)
  have h : Result 65 := advance h (by decide) (by decide +kernel)
  have h : Result 66 := advance h (by decide) (by decide +kernel)
  have h : Result 67 := advance h (by decide) (by decide +kernel)
  have h : Result 68 := advance h (by decide) (by decide +kernel)
  have h : Result 69 := advance h (by decide) (by decide +kernel)
  have h : Result 70 := advance h (by decide) (by decide +kernel)
  have h : Result 71 := advance h (by decide) (by decide +kernel)
  have h : Result 72 := advance h (by decide) (by decide +kernel)
  have h : Result 73 := advance h (by decide) (by decide +kernel)
  have h : Result 74 := advance h (by decide) (by decide +kernel)
  have h : Result 75 := advance h (by decide) (by decide +kernel)
  have h : Result 76 := advance h (by decide) (by decide +kernel)
  have h : Result 77 := advance h (by decide) (by decide +kernel)
  have h : Result 78 := advance h (by decide) (by decide +kernel)
  have h : Result 79 := advance h (by decide) (by decide +kernel)
  have h : Result 80 := advance h (by decide) (by decide +kernel)
  have h : Result 81 := advance h (by decide) (by decide +kernel)
  have h : Result 82 := advance h (by decide) (by decide +kernel)
  have h : Result 83 := advance h (by decide) (by decide +kernel)
  have h : Result 84 := advance h (by decide) (by decide +kernel)
  have h : Result 85 := advance h (by decide) (by decide +kernel)
  have h : Result 86 := advance h (by decide) (by decide +kernel)
  have h : Result 87 := advance h (by decide) (by decide +kernel)
  have h : Result 88 := advance h (by decide) (by decide +kernel)
  have h : Result 89 := advance h (by decide) (by decide +kernel)
  have h : Result 90 := advance h (by decide) (by decide +kernel)
  have h : Result 91 := advance h (by decide) (by decide +kernel)
  have h : Result 92 := advance h (by decide) (by decide +kernel)
  have h : Result 93 := advance h (by decide) (by decide +kernel)
  have h : Result 94 := advance h (by decide) (by decide +kernel)
  have h : Result 95 := advance h (by decide) (by decide +kernel)
  have h : Result 96 := advance h (by decide) (by decide +kernel)
  have h : Result 97 := advance h (by decide) (by decide +kernel)
  have h : Result 98 := advance h (by decide) (by decide +kernel)
  have h : Result 99 := advance h (by decide) (by decide +kernel)
  have h : Result 100 := advance h (by decide) (by decide +kernel)
  have h : Result 101 := advance h (by decide) (by decide +kernel)
  have h : Result 102 := advance h (by decide) (by decide +kernel)
  have h : Result 103 := advance h (by decide) (by decide +kernel)
  have h : Result 104 := advance h (by decide) (by decide +kernel)
  have h : Result 105 := advance h (by decide) (by decide +kernel)
  have h : Result 106 := advance h (by decide) (by decide +kernel)
  have h : Result 107 := advance h (by decide) (by decide +kernel)
  have h : Result 108 := advance h (by decide) (by decide +kernel)
  have h : Result 109 := advance h (by decide) (by decide +kernel)
  have h : Result 110 := advance h (by decide) (by decide +kernel)
  have h : Result 111 := advance h (by decide) (by decide +kernel)
  have h : Result 112 := advance h (by decide) (by decide +kernel)
  have h : Result 113 := advance h (by decide) (by decide +kernel)
  have h : Result 114 := advance h (by decide) (by decide +kernel)
  have h : Result 115 := advance h (by decide) (by decide +kernel)
  have h : Result 116 := advance h (by decide) (by decide +kernel)
  have h : Result 117 := advance h (by decide) (by decide +kernel)
  have h : Result 118 := advance h (by decide) (by decide +kernel)
  have h : Result 119 := advance h (by decide) (by decide +kernel)
  have h : Result 120 := advance h (by decide) (by decide +kernel)
  have h : Result 121 := advance h (by decide) (by decide +kernel)
  have h : Result 122 := advance h (by decide) (by decide +kernel)
  have h : Result 123 := advance h (by decide) (by decide +kernel)
  have h : Result 124 := advance h (by decide) (by decide +kernel)
  have h : Result 125 := advance h (by decide) (by decide +kernel)
  have h : Result 126 := advance h (by decide) (by decide +kernel)
  have h : Result 127 := advance h (by decide) (by decide +kernel)
  have h : Result 128 := advance h (by decide) (by decide +kernel)
  have h : Result 129 := advance h (by decide) (by decide +kernel)
  have h : Result 130 := advance h (by decide) (by decide +kernel)
  have h : Result 131 := advance h (by decide) (by decide +kernel)
  have last : pos 131 = 264 := by decide +kernel
  exact fun i hi => h.2 i (by clear * - hi last; omega)

end SquareRank

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R3_H1_R1_H1_R1.H2 := by
  intro n hlo hhi _
  obtain ⟨k,j,hk,hle,hj⟩ := SquareRank.finish SquareRank.allCounts n hlo hhi
  exact SquareWindow.witness hk hle hj
