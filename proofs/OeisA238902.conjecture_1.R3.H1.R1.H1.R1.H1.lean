import OMAReductions.R_OeisA238902_conjecture_1_R3_H1_R1_H1_R1

-- Step OeisA238902.conjecture_1.R3.H1.R1.H1.R1.H1: hypothesis H1 of reduction OeisA238902.conjecture_1.R3.H1.R1.H1.R1
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A238902
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b5182c057e1fabd02bf1048a134839760f3f79b/reductions/OeisA238902.conjecture_1.R1.H1.R2.lean
-- Credit: @Eloitor, after @Dolcruz and Neal Patel. See the license below.
-- The endpoint certificate is from the other reduction. Here the first
-- usable plateau is selected separately for every n in the exact band.
namespace SmallMultiples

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

theorem covered {a b : ℕ → ℕ} {s : ℕ}
    (ht : ∀ j < s, Nat.primeCounting (Nat.primeCounting (a j)) = j*j ∧
      Nat.primeCounting (Nat.primeCounting (b j)) = j*j)
    {n j : ℕ} (hj : j < s) (h : ∃ k, 1 ≤ k ∧ k ≤ n ∧ a j ≤ k*n ∧ k*n ≤ b j) :
    0 < OeisA238902.a n := by
  obtain ⟨k,hk,hkn,lo,hi⟩ := h
  exact witness hk hkn (sandwich lo hi (ht j hj).1.ge (ht j hj).2.le)


theorem initial_cases {a b : ℕ → ℕ} {s : ℕ}
    (ht : ∀ j < s, Nat.primeCounting (Nat.primeCounting (a j)) = j*j ∧
      Nat.primeCounting (Nat.primeCounting (b j)) = j*j)
    (root : ℕ → ℕ) {start len : ℕ}
    (ok : (List.range len).all (fun i =>
      let n := start+i
      let j := root i
      let k := (a j+n-1)/n
      decide (j < s ∧ 1 ≤ k ∧ k ≤ n ∧ a j ≤ k*n ∧ k*n ≤ b j)) = true) :
    ∀ n, start ≤ n → n < start+len → 0 < OeisA238902.a n := by
  intro n hn hm
  have e := List.all_eq_true.mp ok (n-start) (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_iff, Nat.add_sub_of_le hn] at e
  exact covered ht e.1 ⟨_, e.2⟩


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


set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block0 : ∀ n, 1 ≤ n → n < 513 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x14514549145180d2cb2cb2cb2cb4e128a28a75438e2491c71c71cf45134d3524945175d544e38e48618618618618618618618618618618628a28a9975e555241145130d34e4922cb2082082cf4925d444e38e34d4955cf45128a2975ce38e2cb2cb2cb92649145330e39449145134d5494871c728a28b2cc45134d48e20821249751745148d2cb2cb2d728a29138924d49231161238b2cb2cb4971861861861861861861862cb2471c738e45648a2912cb1041041041041041041041041041041041041041041041041041041c72cb2d145244820618618618618618a28b2cb41130d44b2081c755138d2cb2ca29138b2cb38820a38b2c614514514514514514515148b2cb28a3891c834a2cb3861861861862891cb2cd28b1041041041041041041041041041ca2ce2481861861850c30c30c30c30c30c30c30c30c30c30c30c30c310418b1451451451cb1841041041041041451451840c30c30c30c30c30c30c41441040c30c30c30820820820820820820820c2082082082082082041000 >>> (6 * i)) % 64)
    (start := 1) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block512 : ∀ n, 513 ≤ n → n < 1025 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x2e5d32740956ac5e448912244891403468d162c58b162c58b162c58b162c58b26b528a142850a14285154c9160e1c3870912244c7348d2a242ad6a7224489122448964c94a92244891224c93a350b13184a9d0a3347532550e0b1728503060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183062e5cbac2c989a4648ce9d4c697272a489122044891223c896347d1a04474c9e4e8cf9c162c58b162c58b162c58b16c891224489122e5cba1223870e1c3870d1a34694285cb972e3079a3a75320142850a1428b972e5d393265199122448913454a972e5cb9050ad3182448912245098e1c3870e1c6191f40b889122448971a3468d2a24489241c3870e1c387162c58b162c58b162c611224488f2448912243870810204081058f106468fa6304cb912244891243468d1a8cb972e5c7a52a4cc0a142850a144888e1c3870e2a74b972e6919418990164c5c912242c58b162c58b162c58d2a693263a989121c3870e1c54f9122448971e6531f5248912245909a3e990891244611563468d1c3870e4c54b18282850a142888b162c58b162c5a520582850a142850a142850a142850a142850a142850a142850a142850a14285 >>> (7 * i)) % 128)
    (start := 513) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block1024 : ∀ n, 1025 ≤ n → n < 1537 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x34993264cad1a164b54b4384082050c95a64c91331527ce9d466db27427a02a645cb972e5ca952a5478f4e60c1864a4fa64c860112244891224489122591a34c98a142850a274848489122448924483870e1c3870e1c3870e1c3873099336367d3a3591572e7a54a952a71d9e4e74eaf64b519a2c5961f4c952a756d102e583870e1c3870e1c3870e2850a143ec55b84c808236884d1a50c9c2c624c9a64c9889122448912244892243468d1a3468d1ac919e2e5cb972e5cb8f1ef129c64919a34c9850a142850a142850a149d3234674ea95c60c253658a952a5569f2e5cb972e4d6a24c6521d183142340812ab4c98d922448912242c58b162c58b162c58b162c58b162c58b165ca952a54d1a4c9531d3a7d3b05c84f0e1c3870e1c3870e1ca0ca63e84e9d345cb972c58ba61e3d3c75284fad5c50912244891224499434268d233ef5cc558a902622448912244891643468d1a3468d26688264c74ead5254a954e8d01428515b42e5cb972e5cd1a5460c16244891224489313c8931f3a91436528db9a2a54a952e4cb971e3c70e1c3870e1c3872354c539a5ae142636d91a71830b972e5c8175254912244891224a2696102040810204081098e983e5cb97 >>> (7 * i)) % 128)
    (start := 1025) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block1536 : ∀ n, 1537 ≤ n → n < 2049 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x34993264c993a040952ad5af563f66448912244891224489122448965a9868d1a3468d1a3468d1a3522346a0b972e5cb972e5cb977e3c78f4c9931c4cc1d9326b56a84a2850a142850a142850a142850a149d3264c9933d583870e1c3870e1c3870e1c3870e6cda7274e7d1ae4c9932642d959c5ace5302850a1428518d370890204858b2b4c993172a4891224489122448912244992a4e9d72e506d6264c9932665396ad687919c5c74e9d64952a750a1e2d5b053214c9922b667f12c528a53c6cb51983060d1a34810364c99313264d49b5cb98912244891224489122448962e5d3264cc99197701c2841213a75450a142850aa14ac4f22468d72d64a141a3468e9d3eed92938b961830813264c9942864851a24eb94b156e18246479ec5544891224489102048912245cb975c3c7b25a58b2834692af529d3ae60d96aa6eb0f315ec91ca3e7d30b162c58b162c58b162c58b162c58b162c58b162c58b16959223679b283468d325c5cb972e5cb972ee9191223870e1c3870e1c3870e1c3468d1a3468d1a356a3470572e36c8cb54c8860c5468d2e3a74eb98a810152448912244891224489322e5cb972e5cb974e9c9932650a1466c8e9d3060f9f5a64b16 >>> (7 * i)) % 128)
    (start := 1537) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block2048 : ∀ n, 2049 ≤ n → n < 2561 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x2e5cbc07f0512952c1ecf4929dae5cb9d2a54b51a340810699f155ab4c993264c7ae317ae1428510572e52a458b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b16a58b4586cdaa54c99203468d1a8e952ae5d05e4c68ed3a74eb583a64850a43cb070e1c3870e1c3870e1c3870e1c3870e1c4d6ad8115c1f3ef929d3a74ea75ed8b972e5cb972e5cb972e5d30f1e3c7b66cfe39c70f50ac72c972e5c88a95244891224489122448912244891264ca1b44c68d1a3502a523e7dedc74de2be5aad5324081e91224489122448912244891224489664993264c9934b56cd52a6cb94a948d0e2c20413a7507b1f490bd6ad9ef52a5787e5ae5cc919b4050a142850a145ed1a382e5cb972e5cb972e5cb9d3468d3454a8c18309593252993264c999ae5cb91a350a1b273c7913258b0f9c637522d5b01b295311c426e952a62a54a952a54aac704c9934e6d72e468dd1d3a74eb1d5162a248adf162c599264295320551589e4e68d1a8101c2952c995c56b2019467233b183062a2e5cb972e5cb972e5cba752ad692244891224489122448912246d4289a7d7231020408102040810204081020408102192e5d456a850a28ab6884d1a >>> (7 * i)) % 128)
    (start := 2049) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block2560 : ∀ n, 2561 ≤ n → n < 3073 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x1a1e26262626262626402b2323232a32322d2d29293a43469a8038445c272727283d3d41742c2c222e2e242e444c31314a403f32323232323d1b1b3e3636362b21212545402a2a34342617171717171717171717171717171732320f0f0f0f27271945231c1c4a343450421f1f2d2d2d3b452b4a505636361d1d1d1d1d32402e1e1e45223c3829291616161654262626262626263647542828282d2d313227272721212b09090909090909090909090945471a1a1a1a2323385c4d2020292931324c84342d242d403736363d4518181818252626264f69411b1f1f27272732322c2a7f7d36365c4d471515151515151515151c5a3b601e1e2e1d1d1d1d213232322b3123232345452828282c2c24262626262525252727272d34341920322e2e2e4a3129295c3f4c48413d224a402b383617171717171414141414141414141f1f66312e2e2e384d262626101010232334aa211a1a1a1a43322b323238402c2c31131313132d2d1b2e2e3434111111111111111111111111111111111111121212120d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d322423233d852a2a335731381f1f5d2821283b3b453d36363c2b2b2e2d2d32292945334d2727262626262626361954224b2a5d43381e1e202032453e2e2e2824282b55312323233d1d1d1d1d294b5c44511a1a1a32331b272715151515151515152d2d2c1f171717171717171717 >>> (8 * i)) % 256)
    (start := 2561) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block3072 : ∀ n, 3073 ≤ n → n < 3585 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x1717171726262626262632323232323b3b474d4b383d2828282848542d2d2d2d2e141414141414141414141415152525253b681e1e3636364b384047322f3232325b744545541a1a1a1a1a2731314f4a1f1f3b3d4040564d1c452e2c2c2b2b3434202020262626262626262828282832322121232322229847495429292931315a44388036363640403e34343d3d882a2a3b252525252e194a2d2d2d2c101010102727276f381d1d1d1d1d2f36434231395268473434a275574d4024282828261b1b262626263729293232322e2e2e2e303636402d2a2a2d45432c2c1e1e31312f3a542323234f411f1f1f3b4020201818181821252727273232833d3d8441453330402e2e2e344d3b28282828312d292939842f454b262626261c1c26783a244a32322b323b453e45333338503437561a1a1a1a1a4b5a542e2e171717171717171717171717171717173d322323111111110e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e262620204a3e45451f1e323232332d2d2d244f3c36364182453f45421b2c4d40196d35272727273b0c0c0c0c2a282828282e2e2e32362525254c3938454545663a3b15151212121212121212121212121212121212121212122232321c7e5b402e2e2e2e2f525e2b2a2a24272721274a131313131314141414141420333332321d1d1d1d181818181f1f1f4a48396f2e2e1a1a1a >>> (8 * i)) % 256)
    (start := 3073) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block3584 : ∀ n, 3585 ≤ n → n < 4097 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x1a1a363232323232325c387e4040393945884f4c73712d2d2d2d83623a6d3f3e4a111111111111111111111111111111111111111111111111111111111616165650260d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d9824232323236c5117171717171717171717171717171717171717173b7d0f0f0f0f0f0f3c312b2b2e2e1c1c2e325a305c4b5e883e5d50647d5428282828480a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a2727262626262626262626323d3b383a3a2929292e2e2e2e42514522222525252b5e1b344a4a5a614348564b2465623d3d3d84b1332c2c1f1f1f23384e4d403e403232282828283636504f532d2d2d4545374a3d303d4b3434561d1d1d1d1d1d3a3a58465c5c38384a452020202050592929292b2b26262626262626261a1a1212121212121212121212121212121212121212121212121212253d402a2a2a8533332e2e2e2e28282842377f96243a54392232323232323277403131383434191e1e231c1c2b4c4d515a2929295343302727272727335c39404c4d802d2d2d2d4148262626262626262632323232341f1f1f62313f403548843a4a4241363636458743281818181818182574384b2f4a20202064775a45452c2c2c4e131313131329292d1b1b2e2e2e31315047211d1d1d1d1d1d27274a483317171717171717171716161616 >>> (8 * i)) % 256)
    (start := 3585) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block4096 : ∀ n, 4097 ≤ n → n < 4609 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x32a82626262626262626262626374b2b2b3033332a2a2a3636362e2e2929293a3434345a1c1c78101010101027272727283939426441745648bc2f432d2d2d2d7c743d3d3d6b4a4a4a1f1f1f4b32323232323223231b1b1b3a3a3636362c2c2c21214543454a4a4a4f4b343034655c171717171717171717171717171717171717171717172b451a1a1a1a1a1a37773a2a192a18181818181818252532323229292626262626262626262633334d4040405734343f4f5c28282828a55a7627271e1e1e7d22223c382c2c2c5620202020315b633d3d3d436740404036362e2e2e2e2e444c67684f4f8f323232323232452f455a4e2b2b3c34343a3a434d4d4c4f381313131313132a2d2d3f5c553b3b50232323234b691d1d1d1d1d1d1d2931426a69a87768973c5a244040403e3a542c2c2c453232322621212525262626263775a95443601f1f1f27272727274c4a41404040453c3636368452b73d3d3d5c2b2b5e4d4d6d2d2d2d2d311c1c5a3b3b3848579245452a2a2a374084323232323232507f7d224a4a3d3d49625d5b4f562929292c2e2e4551692f414c603b3b40404a66848c38625489202020203f393c37841b1b31282828287d54343434232323232626261e1e262624362725252525755314141414141414141414141414392a2a41634c372e2e2e2e40515c72432c2c2c454542a7663b3b343121211a1a1a1a >>> (8 * i)) % 256)
    (start := 4097) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block4608 : ∀ n, 4609 ≤ n → n < 5121 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x1717171717174054844c7a22224b376d7e3d303d3d614f4f244a4a773b3b3b3c56394d3a3a3f45642f2f47383832322727272727275cf7664f4264404040ac4a4a4a60515a4d5274631e1e1e5c3131693d3d3d4428282828284f412e2e2e2e2e292929290b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b4ac8313143755d4f1b1b1b843333383850c94ba920201a1a1a1a1a1a1a48475a882e2e2e2e2e2e4586403c404c3434343b882727272727272d35307a3a3a323232323224244f2c2c2c0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e56be5c5b66837d62454542451f1f1f71682525252525395c3d353d8f883736363684892e2e2e2e2e2e51323232323230324145454574262626262626262626262d4a5b8348519c653f43473a3333623d3d21212c2c2c3939748945454545543e3e5d1515151212121212121212121212121212121212121212121212121212121212121212123232323a4d99487741522e2e2e2e2e873968845e635d5a5a242433664f4f5c4a4a4d3745453f453b2d2d2d2d34343420202020473d3d3d574c1d1d1d1d1d1d1d4a4a434325252525257d222245393961543c161616161616 >>> (8 * i)) % 256)
    (start := 4609) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block5120 : ∀ n, 5121 ≤ n → n < 5633 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x322b2b2b315c7f54466384664965612828282828284b2c2c2c262424262626262626262626264d45453f3c772d2d2d2d2d2d34343419192020204f5c2e2e2e2e2e2e4a4a4b6829292929ac7644544c4d4d84418dbc3333335c4040404084454545453b3b56699c5d51785a5a3e3e3f4a4a4a5c32323232323232323d3d1f1f1f1f2a683131886a5a724f623838515c5c544136363636454545272323232323273434aa25251a1a1a1a1a1a1a1a84434f4f2b2b2b375d6642479a882c2c2c2c5a5713131313131313132d2d2d2d1b1b2e2e2e2e2e8a4f4f111111111111111111111111111111111111111111111111111111111111111111111111111616161645455b26262626262626262626262637605c5454506759db404040404b4b43434f4a4a4a7424244844ab5c426d5a85832a2a2a33334557505038387f56625187b18d4d4d21213a3a3b3b3b974a3d3d36363636573c402b2b2b2c2e2d2d2d2d3232a45a4245454537594d4d582727272727273131655c4a4a4a883e6f5a494e6d8d85485b8f83d7798e3943433838354d3d25202020204545458442a933338a302828282828285c5ce93636362323232323e471644d4d806641292929299c4b435c804457513232323232323232406e3434343d3d3d65392a2a2a26262626262626262626264b2d2d2d2c2c2c1f17171717171717171717171717171717171717 >>> (8 * i)) % 256)
    (start := 5121) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block5632 : ∀ n, 5633 ≤ n → n < 6145 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x1a1a3626262626262626262626262626263f4040404023232323232a2a2a7342412d2d2d2d2d3c834e753a3a4356465ae96a808a383897c85c5c5c282828282828453d3d3d3db184746f7a37342222222e2e2e2e2e2e2e4b445c4f4731313133664040403f8a3230323232323232327f68651b1b1b5ba48936363636362b2b2b21212125254545a4684f4e654b4b3a3a505488661717171717171717171717171717171717171717171717171717171717173b3b3f0f0f0f0f0f0f0f0f0f272727272727454545a41c1c1c9798343434346d6a47499d1f1f1f1f2d2d2d2d2d545462706433334a4a5046568d363636361d1d1d1d1d1d1d1d1d323240402e2e2e1e1e1e2e455154abc1383838723b3b3bb1844f4f50684d4d5c4a262626262626262626262626264b37a26954546b282828282828b6a45b5c5c839a42cd71434545453e3d3d2b2b2b643434343a3a4a3fa65454835c5b564b4b688736363636366d64888e3333332c2c2c232323232338384e5c4d4d5254542929292929313132324aaab1843939782d2d2d2d2d40403e375c503d3d303d696218181818181818182525252e2e2e3a3a7e58aa69535c5c774a222291272727272727273b3b3b4f342a2a2a7f7881363636365c5c4d4d4151381515151515151515151515151515151515393d3d844b4b4f60477fe145454545454eca37a4512121213232323232 >>> (8 * i)) % 256)
    (start := 5633) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block6144 : ∀ n, 6145 ≤ n → n < 6657 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x198cc666e200b85c2e170b85c2e1a0d0a2a2521b45028140a0502814168b43e1f170b84a250e47258420bc5e54468f1564d160b0582c2b0a8541c0e07038d64a1a4f0632109048fb2621cb4512e17090471d8ec764b229147e3f22998fe442b99070385393c9e631b90cac3d1e8c07a3d20101084d26980b85a2d1e50a663b98862312ca5c74361b0d86c3652131229a1f25ca441659dc4e271389c4e271389c5a472e13c84462d0c864231188c4623118c8ba74400743a1d0e8743a1d0e8743a29409807e4365244c25329150a83b11088445a45100802b158acee5d2f8582c160b0582c16429fda648130984221108984c26130984c20100804020250f87c45229088a1f0f8783c1e389a0ea4e22180c4a7261d0b0a45a98cf4942793c78361b0d86c3625a1d609c351687e3f69990ac50160b0582c2693480300c86506791a978623118a5c8c3b1d8ec769206030180c06030180c150a85028140a05028140c86432190c8643219210a025128944a2512970d64d2190c703842175104831968cc3a1d0e8942d168b45a12090482412090482412090482412090482412090482412090482412090482412090482412090482412090482412090487a3d1d8ec765c2e251924843950944a170b85c2e170b85c2f17a18a4572f140562b15a70c424120a44e271389c4e271389d564d2691428140a05028140a05028140a05028140a05028140a1111051198cc6632190c86432190c86468359588e83459a61043218b0582c160f47a4b26934e0e1248ec723b378f89c5c36a90341a0d068341a >>> (9 * i)) % 512)
    (start := 6145) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block6656 : ∀ n, 6657 ≤ n → n < 7169 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0xb85c2e170b85c2e17130984c26130984c26130984c351b9b4d8361b0d86c361b1d158843f9708e5c2693496381c25c7a3d1e8f4942c160b0582c2418934745f9e85c2e170b85c2e170b9a8411f8fc2a150a8542a150a8542a150a8542a150a8542a150a8542a15128944a25128ec763b4fa0c3c1e0f0789a4d212452e4b259008040201008e32190c85e2f190c8643219144b6883a121008c2a150a81a0d068341a0d068341a0d224de8c5923cc65d3f949061f0f87c3e1f1e8f47a5028170827d2b1349a371b9148a3f1f914d02d168b4562b158b468341a0d0402010080402023a6d3ab04b8f084653f404cc30181705028140a05028141008056608ec42211088446231188c44221121130c1269349ab12a150a8514d2c09e4f188c462432e25c888f1d0e91c45229148a45251288252231591e583f998c43d1e8f47a3d440e4542a150a90880452ae122e170b85c2e170b85cfb289349a4d3c8c8642c160b02010080402010080404e271389c4e27570f8703865234c67d6ba88944a250cc5e2f1b0d88645228ec763b43919387d489ec8e471a0d0683459920ee412b98c9a4d279c96466329d1065c2e0984c260d86c3626130984c26130984c261e8a45229148a4a85d54141486625128945a5120d2888180e4726a201008040168b45a2d168b45a442290c86471f22d5848640f0a69a188c4627435228c24c2a168562b1592c964b4614082684221070371c0ec763b289acec5b2506030180c06030180c0604a25128d86432190c86432190c86479419507a3d1e8f53293521148a3a >>> (9 * i)) % 512)
    (start := 6657) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block7168 : ∀ n, 7169 ≤ n → n < 7681 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x28363636368450504f4f536d864c4c4141684545453737454d4d3d30303d3d83c0ca919e8a48678b857d3b3b2e2e2e2e2e2e2e2e3a3a3a43587546e95c5c5c5d3838384a4a9a892720202020202020275098594f4f42756471442b2b2b2b2626262626262626262626262626262626a95c5c5c31313131886a3e3e4545454545566448a3d7778a413434343473d383497f728ea92f2f6f504a4a4a5a5a462d2d212121212525253d3d3d40402a2a2a2a2a4cb554544d4d4d74ac9736363636363b3b3b3b626242a4377997c8982424833a3a993939222222323232323232323232323245834f4f4f679a3838384a4a4a4b4b1919ff9b232323231c1c1c46c94c4c4d4d4d515a5a5c29292929292953834343302c2c2c2cd7da68477d3333338769404040404072778844993d3d3d3d3d5484ab5d425b485c5a5a5e88492e2e2e2e2e2e2e2e45517f799d3c704d4c4d343434343b86618c6bca3131313f78cea735605da8943a3a3a5c565454413636363636364f4777a783433e282828282828288484cbe468884e7569938338384b2f2f4a4a4a6640402b2b2b64c88c5a5a42454545454545545468508479131313131313131313132d2d2d2d2d8f7d75625d718a77d4675c5951838e5568474e9d3c1d1d1d1d1d1d1d1d1d1d1d27272727274a4a484c33171717171717171717171717171717171717171717171717171717 >>> (8 * i)) % 256)
    (start := 7169) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block7680 : ∀ n, 7681 ≤ n → n < 8193 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x1a1a1a62a1733232323232323232323232325c3838388640404040403939395a5746a74f4f4f516d73e9f62d2d2d2d2d2d2d2d5bda6162b03a3ad0563faa3e3e5e8311111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111616161616b15656505026260d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d98242424232323232323235c6d5151a44d4d4d7e4545453f4545779d4a4a4a3e3838383434343434aa55b19d8154545b87573a3a3a423b3b3b3b7d84a53d3d3d3d3d3d5c5c88626f3c48a52b2b2b2b672e2e2e2e2e2e2e2e2e3232515a5a30b0c2a1cf865e49944d4d4d7a4e5050648d7d57545454a740404040404a4a474a978b837f8f36363636363687c1b28a4b4b4b2a2a2a2ab1f35a5a4343528888ac1e1e1e1e1e3f3751c89d8b8563b14c487b3e3e42333333464f4f50502d2d2d2d2d2d2d8997c1496d44643131313169ca776e2f2f3d3d3d3d3d3b3838383a3a3a292929292929e08b4b4b4b5ccd7765755d51b1454545454545b0e040404040409c5e1b1b1b344f4f4f6a775a5a617d4343484d569174976e93656fcf7b885c465c64798449d583777d2c2c2c2c1f1f1f1f1f1f4a4a4a4a8b44515170613e3e544b32323232282828282828 >>> (8 * i)) % 256)
    (start := 7681) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block8192 : ∀ n, 8193 ≤ n → n < 8705 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x711b4da7442ac906cc2d1686e2a150a8542a3b998f24723970b85c6d0ec763b1d940a0231188c46231188c464b2592ce8e0269349a5245150a854148a45229148a45231188c4844335324d2ce5419948a43419d2e3c1e230b42412090803520100803e1f170b86d5f8f47a3d1e8f47a45229147e3f229149026130944a25128944a25128984c26130984c2613099008d3aac564ac2a150a8523f1883e1f0f87c3e1f1389c4e271389c4e271389cb85c2e1acd4778118c92845d1811088649f46c361b0d86c367820cdafb6d96e46b343918fe6f360e8743a44188c48b42a9502a23e8b45a2d168b45a2d16958944a0e070381c2d168763b1d8edba602417982e0491148a45229048a455224480371b9008040420c86432190c86432190c86432190f8fc3c41a1cfabc238fcd064440f47a3d1e8f4927f42ab128c94893c9e442b1691e72418b0582c160b0a86a67a24ee51289f0d22f17a68da4c2617590712d9a1168352220944a25128cc7d422116c381c0e1006e3b9fd52c510080402010080404d26934723934908845a421f50a79228c46231229148aa451244ee8886a0ca8542793c9e632aa1108414291dea3a198cc66524c1008040158ac5681512696a721b0d86c361b0d86c5c2e170c4eb2241cea5a2d23c28140a05028140a05028140a05028140a05028140a05028140a05028144e0a8542a150a89068613a49c531b8b85c2e170b85c2e170b8cc5128970b8643910c865728140c645229148a4522a18844253976288d3b36d68341a0d068e010884421a0d068341a0d068341a >>> (9 * i)) % 512)
    (start := 8193) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block8704 : ∀ n, 8705 ≤ n → n < 9217 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x22c682a0b009826098260982609826098260982609826098260982609826098630dca41982b0ac2b0ac300c0330cc330cd100a82a0a82a0a860188450f83e0f84511445210290a4290a4290a4290e83a0e83a1d056294b81685a26a351a8881e10f1bc7d26c442348722c2709c2709c2709c2709c2709c270a028230aa13c4f1088819041104771d05c1705c120683242f0bc8410c4310c912243b0ec3b0ec3b24d22498755a4881b8d311c471acf81284a1284a1287224850168571787424c320c8320c8320c8320c8320c8320c8323e48b1a0b806c1b06c1b06ca224ca41806a0d8360d8360d8360d8ce2c465208520842108421114451144511445268793488f13c4f13c4b12c4b0d0340d0340d0541cc5e1f48b05c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1710040244a20fc3f11cb41044310c4313883384370dc641e8a70e83a0e87d064192ac8d1d4c120062228c51685a1cc77118541509a1644f13c4f2646615c791d0b0124ac1d8cd1fc561588a0b42d0b42d0b42d0b42d0b43b0ec3b0ec45114330cc330cc4d1344d14050378a81e4cd22c6f1e87418851144842a48c244d72d8aa1985d20d2e120ab2945a1686722852304441284a0781e0781e078841f42208822088a90f05c0e0380b02c0b02c0b02c158b0338932684f13cb1220d02a87716c7f210420f43d0f43d0f43d10ca419c401004010040100410d8360d8360d8360d8d00fcfd1685a2b47f1344d134642e07d22c591e4971e8a42a8320c8320c8320c8320c8320c8320c8321142f0bc451147f1a0bf138560ac2b0ac2b2a4340d0340d0340e83a0e84a1285d29c8418cac1304c13c4f >>> (10 * i)) % 1024)
    (start := 8705) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block9216 : ∀ n, 9217 ≤ n → n < 9729 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x70381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e471e57c412e118b65c48a05a4747b1a8c45a229148a45211148a1f0f87c3e1f0f87ce284342a978341a0d06834332c4ee802814102761e8f47a3d1e8f51e884410c86361b0d86c361b0d9088464c88ce6e3518ce6b02e9c8bcd94d278a2512a0f870381c0e09a4d549a0603027a88928342210b45a33228e8ab662a8d27d748ec763b1d8ed44814422ce0d5371bce4a826130aa7762a3506602430264a24e18cca3f1f9591c892391cfa33198cc664b31100804020100802f179ed405c2e170b86d1c8e472944aa91129d229148a45229148a542a1e99a8020944ce4a0a8542a150a8542412090482412090482412090482412090482412090482412090482412090482412090482412090482412090482412090482412090482412090482412090482412090482412090482432190c86432190c87463521b5987e242a50e4b2592ca8b3170b85c2e170b85c2e170b92664289458a774220cbcb444174ba9f4e9d934981209048753fa5d2f182793c9e5c2e128944a251289a4d269488a45229147e45229dc762d168b45a2d168b45a2d1a0d068341a22440201008040201008108bc35ad48249451095e4c261403a1d0e8743a1d0e8743a1d0e8743a1d51aacd2882190c862c128944a25128944a2512998fa5b4b9c140b52422472391c988de7f4c8f0786d33a10b24f2793d06523c11d98b1 >>> (9 * i)) % 512)
    (start := 9217) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block9728 : ∀ n, 9729 ≤ n → n < 10241 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x198cc66331b0d86c602814084542a150a8ca4213098523d1f4d04b2592c9665559a970795b1fd52863a1d4b45a2b991070b2793c9e2412090944a25364ee8442170b85c2e1b4783c639f56262830e8743a1d10c7e3f229150e792f205484723a3c70381c0c86432190c86432190c86432190c864323ba9149037baecfb884caacf4e132158804020100804056368a8542a15126ad590d5085a2d1349a4d291d0e86e3195c3c1e0f0783c1e2e1dc6231188c5103d1e8f47a3d1eab14cc797a9554844212c964b2593c9e4f20905626d4c288f08d1b8dc763b1d8ec7651289f5407639ac494180c06030180c06030180c06030180c0844a25128960c622b352086854a20925a2d2dd2e974eaad06542a150b86d899d0ca842ba10ee85229148a452291460304f27104d32814240432190d40341a0d068341a1349a6c629e1367d469fccca442a2d60b53a9a15463389d8ee881f8fcdabf80930984f27a792c2f178bcf2aa288f0dc4b130984c26130984c26130984c2613070381c0e0704c2613098f4921d0e8743a65950a85425128944a25335ea6836a0534e14521cfe7d4422112d0bb348f052314453233198cc66c91c0e070382820e0eae3f1dd52a73a1d1481a0d068341a0d068341a0d068341a0d120905c2391cb507522c05c2e170b85c2e170b85c2e171148a514322102753b911484c26244e83e1d8ec763b1da094a991389c4e271389c4e271389c4e27168b46ad08c1a8f46d4b990c832190c86432190c86432190c86432190dcba74160b0582c160b01c0e070381c0e070381c0e >>> (9 * i)) % 512)
    (start := 9729) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block10240 : ∀ n, 10241 ≤ n → n < 10753 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x229148a452e8984c26130984c26130984c26130984c26130984c26130984c26132306e3742211b45a2a150a85435a24ce745cab252993fbd5064723adc9a4d2592c964b2b15abacd3e930944a25128944a4badc9284422389048522256d422e17084423ca2a4a63429dd06738ba71ed1e342686633198cd48912b9f8a050281f472391ca11086f44b44dace5934d0e6a58b4a1c9a3db20bc666513c9e4f401e4b45a1d8ec763b1daa93ed55ba087a3d1e8f46c361b0d86c361b0d8c4bf4590c8040201008040204fc6432190c86432190c86432190c8643219145d27233a6d1245229148a45229148aa42c9349a4d269999b2a1389c4e271389c4e271389c4e27188c4623132b54fef625128944725229163e1f210de5a2d124925028204da4146a910a4824220b6cb47aa906f36b96126c5561d1129158a68a48a1c0e070381a970a8542a530cc201008040201008040203c425269d3ea69483c2110954fb449c92ae2450c06064140a05028140a05028140a050a447aa9265774b20d4854098dcae11188c46231188c462311a2a08a438a6118b8269349a4d40198ccc5420a45229148a45229148dd384c2590c86432e1d1304422250ba5d5fa188a45229148a4522914944a251008040201008040371dc68341a0d068341e8f47a3d1eab114391c8a8542a150a8543b3d3ed3ab133304fa2e170b85c2e170b85c2e170b956b428944fe2d168b45a2d168b4582c160b0582c161c5345c2e170824169a51425d158ac562b3ea11089d378f87c3e39a2518625218cd25e70b689a4d269350236 >>> (9 * i)) % 512)
    (start := 10241) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block10752 : ∀ n, 10753 ≤ n → n < 11265 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x6d2fd4e9145b450672244c924b53f950a8542a16d5365652998a5024924ee8830a505028140a05028140a05028141a4964b2592d16ac73a6930a41209048685aa38ecb23e190b85c2e170b86d26130ac88269349a4d269148a45229147e3f22914ee77459bd7084420f470381c0e070341a0d068341a21832190c980c0a73536d10883ea44dcab5faa8d2ac211091a745ba2d0ec22d944a262474b8d084148a45229148a45229561d506542a150a8cf6b23d04634b9e59a9e5234d1a475e0e86633198cc665c2e17080402010080402021108c55e354d4a4522e49e4f2793d06ce2b220d2cb6a960ba724a120f0852d168b5141f0f87ca4341f4944a25128944a4b9886432190c86432190c86432190c86432190c8a4655e1783e1f0f87c3e1f0f87c5455650c462311891286cf3558118f3391f4f2a4422110905579a4a2512e170b8542a15082361b0d86c361b0d86c36229148a4522a1cc06038a3cba5d4e278ce7483b4cfeab56188c466550944a25128944a25128944af664a0d229a5698c5e2f17a175a94412309e4f278ec562b158ac56694bafa00dd4534084422391d3488440b0582c160b0582c161dd484e2b9e426130984c26130984c26130984c2613098b45a2d168b45a2d1686c361b0d86c5c2e170b85c2e170b85c2e4ba5ca2513698d3d4c43a14de4020100801d0e8743a1d0e8743a1d0e8743a1d0e8743a1d1c0e0709e2190c86433fa3100b15a94e50aa61a0d0e673f1f444221108a64e54511104665225d16e01f0f87c3a1d0e82c160b0582c160b0582c160b0582c45 >>> (9 * i)) % 512)
    (start := 10753) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block11264 : ∀ n, 11265 ≤ n → n < 11777 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0xf0783c1e0f0787e3f3e944a2dd992e156a37b4d518b1261329e9f393808e472b158da6d5f9fd0e4f2793c9e5028174d04d269349b1560ca90a8a130984c26130984c26130984c26130984c26130984c26130984c261309946e94d3b144875c2cca8542a15148a4469dcc848241c9569e5f21478976f1d1ae5e2e170b85c2e30d06894d168844266a2ce245229148a45229148a3e1f0fa564020100562b158ac562b4328868341a0d0683452128944a25128945d532a108805620906f06e470b6882b158964b2592cdc8d43aad48bf3eb391ed731adc8cac36990c87956a311cb1198cc6633198b0582c160b058231188c46231188c46231188c70381c0e09d0f2e1349a4d26935be8a2a150a8544e8c86432190c86432190c46231188c46432191e61cb75532dd0844222110bf5020d6053168b45a2d168b45a2d168b56e98462a61c971b8dcc8647496c7a3d1e8c0603d1e8f4d2a4572d93a3f1f910d0482415908aa7a2acf283418b85c2e170b85c2e170b85c2e170b8743a1d0e90c9d2c40554ce45b40b85c2e170b8773b928944a251289488489144e271389c4e271389c4e271389c4e5028324e8793593c9e4221150c6642e974ae7a47b692897550d86c361b0d86c361b2861675653a49a4d26934eea83011a664020100804020100806d36ac91694574851a3c1e0f87c3e641b1fc5e3a1d19cb12b158f4721c8e4728ca61bd3c9842170b85c291492ec94a11c8eb13fa05da9f3ba4538ca32190c668a632598d56a168b45a88944a2881088442211097592432190d3e873d210e909 >>> (9 * i)) % 512)
    (start := 11265) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block11776 : ∀ n, 11777 ≤ n → n < 12289 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0xd068341a1b0d86c363f940a05045ab2325863b729a4a25128944a251f522c930180b68747a19104020100804020100807b4ed0d68c82b9e5a6c12e974fd18613148e473990884f6258b45a2d168b45a2d168b45a2d7b1a10683659e8ea3a1d0e8748452158ada65f968b45a74a88d4b3402a954f137a9d34744ba8190b02e170b85c2e1b45028140a05028140a05028140a08a3d1e8f47a3d1e8f47a887499908844826a05173d12090e11a08844221108844cd170b85c2e170b85c2e170b85c2e1718e065128a29e44e2793c9e39188c46231188cc6688351910a5028141083f1fd09b832190c06032190c86432190c86432190c86432192911c7840b50cab22190c86432d16920ab6c2c5128246a20944a25128944a41a45e8843f9fcf225128944a25128944a2512894c060473760c6f34261931334afcfa4b2592c96d7501b8a8542a150a86c442210ea70b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e3b1d8ec763b422101e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f5c3d8c04874b48e445229148a45229148a4522ab1961c0e070381c0e2958c7154255347a5fa0d0884583312cd7679f8c29324a5d6298669fcb65d2ea897e9944b2d50d255c10cc882a150a8542a22cc4623c9e5406765928944a251289497489a88c83422291a361b0d86c361b0d86c361d0f47a3d1e8f4964b2592c542a150a8542a15170b85a2d16886432190cc8b991264821e >>> (9 * i)) % 512)
    (start := 11777) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block12288 : ∀ n, 12289 ≤ n → n < 12801 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x1b0d86c361b0d86c36422118ea86a339a6cb35168b45a1f8fc7ef76b9e8c864412ed44ae43304c460302509a4d269349a59400c060304d48c8e4741ba4f2ab1aad51831188c46231189292e913da10763b1d8ec763b1db7602f5539e162572fc216b13229148a4522904542a150a8542a150a9246167b591e8831a211a32190c86432190c86432190c86432190c86432190f9085028140fecc669f4a4a13da6de6a23a19148c935ab1ea672190c8687479b0c4c070174baf944180907361168b45a36ac4743a1d0e8746e512b148a462b8556ab67c690877422e1e8657d9a52eaa3fac99479261309846e2322c87b43a34b8402010080402010080406540ce866319864cc1552c520cb41a0c92806b25d2eb03d2a4aec64eb78e6844229148d242a689a4d269349a391c8e488ce21109c26e8b9f5a63d1e8f47a3d1e8f47a683425dee4e5229144cf6b980c0ba56a0ca85425128944a25128e8782aa110884ae3dd0a4723a64b45a289450ca52928544974b940a02b158ac562b15ba5b89a3ead448241218d92ab1389c4e271389c4e271389c4e271389c4ecb5f9d500ea422108a140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05162ab4b9ce036041aa082413c9e67c8b4d930984c1b8dc6efc3b174bab84e2fe9a8135a24ac56334d178918e23cdad29410c8643218b0582c160b0582c1616abb0758a889a4d269349a466bd3e26b5248ec763b1d8ec7664898f87c3e27170b85c4ba3d481a0d068341a0d068341a0d068341a >>> (9 * i)) % 512)
    (start := 12289) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block12800 : ∀ n, 12801 ≤ n → n < 13313 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x198cc663319930dc842010080402010080402010c86b11a0d068341a0d0683428a714591629e1e628140a05028140a05028140a0502814304b45a2d1d0e876291a58a7263928944a25128944a4b978b08c421f508542a150a854468f078ab55ac49a4d160b0582c160b0582c2b158d4a16729570afa1204aa8964381ac834a345c88a3c18cc6ab2110922ce552c9f6704ca310ea45c35cb85c2e170b86024121c63b1d8ec763b1d8ec964b259c956ab1f8fc7e6231384ccca3f9fc88442da4cc86473b59148b791e49e4f2793d3b6958c155ab088a60da6d43d7d92d755330f09e733091e844221138bf351b910884a168b45a2d2c5926f42a84fba03b9dceccd28140a0742c9e97e3a1d0e8743a433ecb05d419c9ee63522c4984c79a1d343e1f0f92e97291048313834cd92542a150a88870d685a2d168b45a2d168b45a2d168b48e5c2e170b85c2aa72e06432359188eb858046231188c46231188c46231188c8ac13535ce874781283a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e874522944ac50a8a2190c869765231f6db3099598782f23d48a4344220d1d27381c4b655168b45a532c4804020100804020102227a3b974ba69369d97e3d1e8f47a3d1e8f47a3d3a1d0dcaa42d7564826e1e49048130984c26108844221108844c26130984c26130984c26130984c26130984c263f8dc6e3744279b8a966950a8542a150844259b483e1f0f87c3e1f0f87c3eb159154d0683a96cb644222d5707e74b914e4c26130e86d6421d814e66ab0c6495597928c35122110981e0f06c36 >>> (9 * i)) % 512)
    (start := 12801) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block13312 : ∀ n, 13313 ≤ n → n < 13825 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x2e1cde2bf221120a8a509bd32ad472bd5c5b3cd30c8648e128944a25128944120a5cd44623158ac56479f4b07783a9cccde341687a3d1e8f47a3d1e8f47ad29c9b6982a150a8542a150a8542a54a9100aa452ad56a284a705c2e170b85c2e170b85c2e170b85c2e172edf68f289449a4d269349a4d3c9f918654d2e9546740a90f1320804020100804020100804020100804020101389c4e271389c4e271389c4edc5ac5e1e8b812a8d4ab652c51e88321919cac82555445c2e170b85c2e1b4d0bc178bc5e843d10c864321c788a45228ec763b1d8ec763b43924e87452290fa8a489b964852391c8e6b41a2d267647bb27adaa2180c0be3ba20b45a2b98cc69e5b93c9e4f2793d2e9759208cea4329b202f14221108898fc151ccc993154a1b0d86c361b0d86cfc3a1d0e8743a355307e3f53285e84221108fa6d52291a2724ba2110f3739d0f06432174ba7354140a0bf6d330cc4a25128944a25129129161a1108844a1853030180c072391c8e5608f2e170b85c2e1714497611a5b27e553ed6ada822b20ed769a0c8888231349a4d26934a43e1f0f91a636118090986435dc08029a267a31188c46231189c8e8743525d146d36950a8542a150b45a158ac562b158ac964b2592c969e46380ae41209a0d07e4c13944831c0dc6e371c0e0f50733199625ea09f4d69744c41a6b54786030180c06030180c06030180c06030180c0603018128944a25128946c32190c86432190c86432190c86432190c86432190c9428341970b83d1e8f47a3d1e8f47abc4c8d596b5aab288a45229148a33 >>> (9 * i)) % 512)
    (start := 13313) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block13824 : ∀ n, 13825 ≤ n → n < 14337 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x229148a45229d0c626130984c26130984c26130984c26130984c26130984c26130984c26130984c2613099ac8c699a8faf1363829c832a150a8542a25d2e8f85c121e65992d56e7b64b610a8d2391cc279269349a4b2592c964b56405823d1e8f47a3d1e8f47a3d64f04582c160b0582c160b0582c30180fed44d1d0e8e05fb0562e9976b2988a4422111482fa0d94919f1f5749d6a234824128974bb140a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a29148a4522914968b45a1d8ec763b1d8ec76e04fef106650f0783c1e0f0783c1e3a1d11c7d42b4d3c974bc00daa04a56880402010080402010080d0828c86432190c86432190c86432190c86432190c86432190ea08f45c2211099701809048401dd7e7f2a150a8542a23906834aa51cc6633380e52264a1590ad8c21c72391c8e5126837a0918b17f1791eb731aacba5d5aba4e87464a6930ca120904824198cc66334ba5d1088443b4a05028170b85c36adf12562b42c9a4d269346e371b9148a45229147e3f1f9148a453ba245a2d168b45a2d168b45a2d168b45a361a0d068341a0d068d71008040201008040201008040202391d36f765a2d60b652125ae42212bce87470ad65ea9335dd9a603018122802914918b2439390a974b8f87c3e51ab1b49c6724d2afb60b09288d4da90c66d3694ceef08e2e9a68e5533d787d1108844221108908714c3e9825d2ec620462312b562da2a150a8542a358cea4523829e4f2793c9e8355130984c2e170b85c >>> (9 * i)) % 512)
    (start := 13825) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block14336 : ∀ n, 14337 ≤ n → n < 14849 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x1d47a1344d1344d1344d1eca232c572686a4a8e8298801c8b722cb24d0cd294ca3d86714cb13384310c4310c43290aa2b08f2206330c7625c98470de368a72c062188cd210840cc330cc330cc3321c8e1a48c3209c1405014066198c9324b34513d1dd2531dc41d074290a40f43d0f43d0f43d0f43d0f43d1507f380da2ac7a1745d1084216c60120481705c1685a1685a17888220931942e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b845114451445144ca72b4ab3283c0f0da1c0641904c1304c4fc340d0340d0340d0340d03b0ecfa218a5539132848d1cc673286e3bcf0351051dc77530d01e07f344ab29d420d4351d07953ce43307a251030e83a0e83a0e88c3045615942348ac3a441104360d8360d8360d8360d8360d8360d84f13c4f11c472ccb629c8320c9a35c8f224280a0280a0280a0280a0280a0280a0280a0283bc812889f380b2390d31a12522088215422b49e2c4532ac8c3c0380e0380e03812c2f0bc2f0bc5d174c534c791649a1e840100401002b0ac2b0ac2b0ac2b190643208d2ccb11685a168f034c8320c67640d04449e290a4291131505415054150a94cc501405026ce1220692212b230c41bcaa268b32f0b1380e53b8b7289051d8be18c633511e118d71b46d198c11acc923ca41f49e21062188621f0942b199274701dc89350791e49c26c9725c511445120ca8238c91549a1a0a26a8f513874489714048c220882bc3f0fc3f1a8a91b8d6214812ccbf15856158d53e8e22a8e32748f6b07135c4310c4310c4a1284a128481204c130a2210842109a22464190671f87d2cc6f23852284581747c1c85e3eccb1a4aa20cad87c8c3943e0f83e0f85c1705c1706d16cb63c8b013c300c03013c8f26073114451144511445 >>> (10 * i)) % 1024)
    (start := 14337) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block14848 : ∀ n, 14849 ≤ n → n < 15361 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0xd8360d8360d8360d8360d8362ac50140501405c1705c1705c14c5c72ccb2185d1304c130d72947d228681a0a4214dc138d1188620dc370dca23249a1f87f28c3d0f43d0c0300c03d0f43d0f5d020c61300c832894260b1278a7404601806019d4122caa29918294790ec3b0ec3b0ec3b0ec3b1b43c0f03c2dc390e4390e47a418910e83a0e83a0e84310c43160a828046118b6480af4ac9725c853989d4608f0e0380e0380e0381d0cf330692ec892242709c2709c2709c2709c2709c2709c2709c2709c2709cde4a8d23dc80164d813c4f13c42108421d464190aa53cb75e0b8619ab2349d25c972b0c51a0681e479290985a99534cc82a4e423cab3dc5a1684d1344d1344d14852286652e8ce18cb318862188a72a85c1705c1705c1706d0c4310c4310c4310c488220b61a87f30445114451144511445114451144511498158562e0b31204828ce13ece61dc77228ed104411986646cb53688635c78300f734cfb230cf1a4753149a1c8cc238852a4571e479224dc508501404a1284a1284a1284a1e897304a2210650b42d0b4210842108421084210842509425094250950f1fc872e0c94750410040100400a82a0a82a0a82a0a82a0a84c130da2d4cd15054150541506d1b4a2474741d0e02b0e825c9733c771dc8511c4711cda3cccc144511446319c44264d118862188ce2208829084210791e4cf5196e4609a410e12a8721e8cc20c871685a1685a3147b2085d1705c1705c1705c170bf0c8320c8320c8320c8320c8320c8320c8320c8320c8320c8320c8892dd705247313c4f13c4913d1d80c9a2689c28ca23ecb45752b22065148522844b12c4b12c1906419065173fc682e02308c2308c2308c2308c1c0701c0701c0701c118465c082368e9 >>> (10 * i)) % 1024)
    (start := 14849) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block15360 : ∀ n, 15361 ≤ n → n < 15873 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x294610ac2b0ac2b0ac2b0ac2b4c8320b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b8320c8320c832145131685a1685a2b8da2c2663092c2848e33c8a2689a24ca9290a4294981344d1344d1344d1e8d21bcf12b0892bd3044490234ab3288815cb11505415054150542c8774a0aa201d02508c42c5c1704a1284a1284a11c471284a25c8b22c7c20c83210a723d031745d1746b308664091535493238da3387d3054c2c8c8228e135ce02b8c5478aa334bc4849c3986a248794a8653ccc91d0892e04310c4310c4314864220882209e2b072508ed21c972306d2ac7a2c8ca2689a1a462188b0404be3248122c80214aa18cdc50c4c1304c180821ec841548310842108a90cc330cc330cc331187c2286c29c9214050140501a0684592f50c4e2c0b71f47d1ccd9321242249725caa3049a124493c4ba220882211835c8c2449814d5a21ca939c6734c7f2c4ac1b82f0bc2f0bc56159042aca4290d61d099238c54a0fb6245b1e90f200c9198662a841104840a4290a4290a4290a4290a4290a4295a8b12a51d12c4b12c4b12c4b1706d338981dc77194ab1d457174511445153045114451144511445114451144511532328e03804010040100401004010040100b958873178340d0340d0340d0340d03413c4f13c4f13cd9308be31c8a298d321068184842348220c9c134481204d1344d2809d244741d0cb3ec891b89924cb54f08c2b0d3404b01ec8f220881ad042a0ab32467380723051321c8b5508e3ccda32c971dc771f42c0b02c0b02c0b02c0b02c07c1f07c1f07c1f07c1f07c1f07c6d1284a1284a1284a1284a3d444110a82108421084328a71bc3e0f83e0f9911cc892248c2c48f2905a1685a16978385023a4a22208811c4711d330d836 >>> (10 * i)) % 1024)
    (start := 15361) (len := 512) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block15872 : ∀ n, 15873 ≤ n → n < 16385 → 0 < OeisA238902.a n :=
  initial_cases intervals (fun i : ℕ => (0x681a0681a068741d12b284942088c331971785e1f8781505415054150544989d3386920d022bd583ecd7228cd43c6e1fc7f21087290da21888220992e14c4689711097324b1461701a0ab2c05a1684e15c791e48e29c52148a14c918368911d46d1b50e1cc674f4a23d8c20b42d0b42d0b42d0b42d0b42d0b42d0b42d0b45b16cfc3688b18462188fe2c06c24c641906534114264e32c8aa2a8b72289725d831f8c920ca9044110441104411044110441104411044110441104411044110441104411044110441104411044110441104411044110441104411044110441104411044110441104411044110441104411044110441104411044110441104411044110441104411044110441104411044110441104411044110441104411044110441104411044110441104411044110441105816058160581605816058162c4a0158561595119cb0380260982609826098260982609826098260982609826098260982609826098260982609826098260982609826098812cc370dc371806044d321685a1505415054150541ac8e224d034888220872f0db288ab10040100401004010040100401a87525c5b1b8de3f47a35cc91fa2f424a92c44c1304c2311e354bf2c0cf2c87f260c309024090240912e630ce510ac368521ecab2ac5c1705c1705c1705c1b47823caa2a8f32909929169238a52c4813084511445114451143f0fc3f114451144524cf12748225450140501403e0f8380e0380e0380e0841bcda368b535ca1230c23e89b2a8a2154e32c4b15a96422ca42d8c92945e1992f3590b29ca80e83a0e83a0e83a344cc0ec3b0ec3b0ec3b0ec3b25c972d4ab2acde0f43d0f43d0f43d0f43d0f43d0f49a2a8d71a8882214e188622c03c0f06012048 >>> (10 * i)) % 1024)
    (start := 15873) (len := 512) (by decide +kernel)

end SmallMultiples

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R3_H1_R1_H1_R1.H1 := by
  intro n hpos hu _
  by_cases h8192 : n ≤ 8192
  · by_cases h4096 : n ≤ 4096
    · by_cases h2048 : n ≤ 2048
      · by_cases h1024 : n ≤ 1024
        · by_cases h512 : n ≤ 512
          · exact SmallMultiples.block0 n (by omega) (by omega)
          · exact SmallMultiples.block512 n (by omega) (by omega)
        · by_cases h1536 : n ≤ 1536
          · exact SmallMultiples.block1024 n (by omega) (by omega)
          · exact SmallMultiples.block1536 n (by omega) (by omega)
      · by_cases h3072 : n ≤ 3072
        · by_cases h2560 : n ≤ 2560
          · exact SmallMultiples.block2048 n (by omega) (by omega)
          · exact SmallMultiples.block2560 n (by omega) (by omega)
        · by_cases h3584 : n ≤ 3584
          · exact SmallMultiples.block3072 n (by omega) (by omega)
          · exact SmallMultiples.block3584 n (by omega) (by omega)
    · by_cases h6144 : n ≤ 6144
      · by_cases h5120 : n ≤ 5120
        · by_cases h4608 : n ≤ 4608
          · exact SmallMultiples.block4096 n (by omega) (by omega)
          · exact SmallMultiples.block4608 n (by omega) (by omega)
        · by_cases h5632 : n ≤ 5632
          · exact SmallMultiples.block5120 n (by omega) (by omega)
          · exact SmallMultiples.block5632 n (by omega) (by omega)
      · by_cases h7168 : n ≤ 7168
        · by_cases h6656 : n ≤ 6656
          · exact SmallMultiples.block6144 n (by omega) (by omega)
          · exact SmallMultiples.block6656 n (by omega) (by omega)
        · by_cases h7680 : n ≤ 7680
          · exact SmallMultiples.block7168 n (by omega) (by omega)
          · exact SmallMultiples.block7680 n (by omega) (by omega)
  · by_cases h12288 : n ≤ 12288
    · by_cases h10240 : n ≤ 10240
      · by_cases h9216 : n ≤ 9216
        · by_cases h8704 : n ≤ 8704
          · exact SmallMultiples.block8192 n (by omega) (by omega)
          · exact SmallMultiples.block8704 n (by omega) (by omega)
        · by_cases h9728 : n ≤ 9728
          · exact SmallMultiples.block9216 n (by omega) (by omega)
          · exact SmallMultiples.block9728 n (by omega) (by omega)
      · by_cases h11264 : n ≤ 11264
        · by_cases h10752 : n ≤ 10752
          · exact SmallMultiples.block10240 n (by omega) (by omega)
          · exact SmallMultiples.block10752 n (by omega) (by omega)
        · by_cases h11776 : n ≤ 11776
          · exact SmallMultiples.block11264 n (by omega) (by omega)
          · exact SmallMultiples.block11776 n (by omega) (by omega)
    · by_cases h14336 : n ≤ 14336
      · by_cases h13312 : n ≤ 13312
        · by_cases h12800 : n ≤ 12800
          · exact SmallMultiples.block12288 n (by omega) (by omega)
          · exact SmallMultiples.block12800 n (by omega) (by omega)
        · by_cases h13824 : n ≤ 13824
          · exact SmallMultiples.block13312 n (by omega) (by omega)
          · exact SmallMultiples.block13824 n (by omega) (by omega)
      · by_cases h15360 : n ≤ 15360
        · by_cases h14848 : n ≤ 14848
          · exact SmallMultiples.block14336 n (by omega) (by omega)
          · exact SmallMultiples.block14848 n (by omega) (by omega)
        · by_cases h15872 : n ≤ 15872
          · exact SmallMultiples.block15360 n (by omega) (by omega)
          · exact SmallMultiples.block15872 n (by omega) (by omega)
