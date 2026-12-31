import OMAReductions.R_oeis_a249112_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
# Triangular-number sieve, 16735 through 33468

Use the local proportions from the reduction of @MonMothma1ABY.
For each prime up to the square-root cutoff, encode one period for
each possible residue of n. Rows contain the indicator bits followed
by their count. The prime two has period four.

The product of the local counts gives the full-period density by
the Chinese remainder theorem. In the short interval we instead
intersect the periodic bit patterns and count the set bits directly.
The extra index zero costs at most one.
-/
namespace TriSieve
open Finset

theorem crtCount (a b : ℕ) (P Q : ℕ → Bool) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hP : ∀ i, P (i % a) = P i) (hQ : ∀ i, Q (i % b) = Q i) :
    ((range (a * b)).filter (fun i => P i && Q i)).card =
      ((range a).filter (fun i => P i)).card * ((range b).filter (fun i => Q i)).card := by
  rw [← card_product]
  refine card_nbij (fun i : ℕ => (i % a, i % b)) ?_ ?_ ?_
  · intro i hi
    simp only [mem_coe, mem_filter, mem_range, Bool.and_eq_true] at hi
    simp only [mem_coe, mem_product, mem_filter, mem_range, hP, hQ]
    exact ⟨⟨Nat.mod_lt i ha, hi.2.1⟩, ⟨Nat.mod_lt i hb, hi.2.2⟩⟩
  · intro i hi j hj hij
    have hi' := mem_range.mp (mem_filter.mp (mem_coe.mp hi)).1
    have hj' := mem_range.mp (mem_filter.mp (mem_coe.mp hj)).1
    have hmod : Nat.ModEq (a * b) i j :=
      (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨congrArg Prod.fst hij, congrArg Prod.snd hij⟩
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using hmod
  · rintro ⟨u, v⟩ huv
    simp only [mem_coe, mem_product, mem_filter, mem_range] at huv
    let i := Nat.chineseRemainder hab u v
    have hi₁ : i.val % a = u :=
      (show i.val % a = u % a from i.prop.1).trans (Nat.mod_eq_of_lt huv.1.1)
    have hi₂ : i.val % b = v :=
      (show i.val % b = v % b from i.prop.2).trans (Nat.mod_eq_of_lt huv.2.1)
    refine ⟨i.val, ?_, Prod.ext hi₁ hi₂⟩
    simp only [mem_coe, mem_filter, mem_range, Bool.and_eq_true]
    exact ⟨Nat.chineseRemainder_lt_mul hab u v ha.ne' hb.ne',
      (hP i.val).symm.trans ((congrArg P hi₁).trans huv.1.2),
      (hQ i.val).symm.trans ((congrArg Q hi₂).trans huv.2.2)⟩

theorem multCount (a b : ℕ) (P : ℕ → Bool) (ha : 0 < a) (hab : a ∣ b)
    (hP : ∀ i, P (i % a) = P i) :
    a * ((range b).filter (fun i => P i)).card = b * ((range a).filter (fun i => P i)).card := by
  obtain ⟨k, rfl⟩ := hab
  have hc : ((range (a * k)).filter (fun i => P i)).card =
      (((range a).filter (fun i => P i)) ×ˢ range k).card := by
    refine card_nbij' (fun i : ℕ => (i % a, i / a)) (fun p : ℕ × ℕ => p.1 + a * p.2)
      ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_coe, mem_filter, mem_range] at hi
      simp only [mem_coe, mem_product, mem_filter, mem_range, hP]
      exact ⟨⟨Nat.mod_lt i ha, hi.2⟩,
        (Nat.div_lt_iff_lt_mul ha).2 (by simpa [Nat.mul_comm] using hi.1)⟩
    · rintro ⟨r, j⟩ hrj
      simp only [mem_coe, mem_product, mem_filter, mem_range] at hrj
      change r + a * j ∈ (range (a * k)).filter (fun i => P i)
      rw [mem_filter, mem_range]
      constructor
      · calc
          r + a * j < a + a * j := Nat.add_lt_add_right hrj.1.1 _
          _ = a * (j + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          _ ≤ a * k := Nat.mul_le_mul_left a (Nat.succ_le_of_lt hrj.2)
      · rw [← hP (r + a * j), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrj.1.1]
        exact hrj.1.2
    · intro i _
      exact Nat.mod_add_div i a
    · rintro ⟨r, j⟩ hrj
      simp only [mem_coe, mem_product, mem_filter, mem_range] at hrj
      show ((r + a * j) % a, (r + a * j) / a) = (r, j)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrj.1.1,
        Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hrj.1.1, Nat.zero_add]
  rw [hc, card_product, card_range]
  ac_rfl

private def popMask (n : ℕ) : ℕ := (65536 ^ n - 1) / 65535

private theorem popMask_mul (n : ℕ) : 65535 * popMask n + 1 = 65536 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : 65536 ^ (n + 1) = 65535 * (65536 * popMask n + 1) + 1 := by
      rw [pow_succ, ← ih]
      ring
    have hm : popMask (n + 1) = 65536 * popMask n + 1 := by
      change (65536 ^ (n + 1) - 1) / 65535 = _
      rw [h, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel_left _ (by decide)
    rw [hm, h]

private theorem popMask_succ (n : ℕ) : popMask (n + 1) = 65536 * popMask n + 1 := by
  have h := popMask_mul (n + 1)
  rw [pow_succ, ← popMask_mul n] at h
  omega

private theorem testBit_popMask (n i : ℕ) :
    (popMask n).testBit i = true ↔ i < 16 * n ∧ i % 16 = 0 := by
  induction n generalizing i with
  | zero => simp [popMask]
  | succ n ih =>
    rw [popMask_succ, show (65536 : ℕ) = 2 ^ 16 by rfl,
      Nat.testBit_two_pow_mul_add _ (by decide : (1 : ℕ) < 2 ^ 16)]
    split
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      omega
    · rw [ih]
      omega

private theorem sum_pow_mod_card (l : List ℕ) (hl : ∀ i ∈ l, i % 16 = 0) :
    (l.map (fun i => 2 ^ i)).sum % 65535 = l.length % 65535 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hi : 16 ∣ i := Nat.dvd_of_mod_eq_zero (hl i (by simp))
    have hp : (2 ^ i : ℕ) % 65535 = 1 := by
      obtain ⟨k, rfl⟩ := hi
      rw [pow_mul]
      have hb : (2 ^ 16 : ℕ) ≡ 1 [MOD 65535] := by decide
      simpa [Nat.ModEq] using hb.pow k
    have ht := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.add_mod, hp, ht, add_comm 1]
    exact (Nat.add_mod l.length 1 65535).symm

private def laneBits (x j : ℕ) : ℕ :=
  ((x >>> j) &&& popMask 4096) % 65535

private theorem laneBits_eq (x j : ℕ) (hj : j < 16) :
    laneBits x j =
      (((range 65536).filter (fun i => x.testBit i)).filter (fun i => i % 16 = j)).card := by
  let y := (x >>> j) &&& popMask 4096
  let s := ((range 65536).filter (fun i => x.testBit i)).filter (fun i => i % 16 = j)
  have hy (i : ℕ) : i ∈ y.bitIndices.toFinset ↔
      x.testBit (j + i) = true ∧ i < 65536 ∧ i % 16 = 0 := by
    simp only [List.mem_toFinset, Nat.mem_bitIndices, y, Nat.testBit_and, Nat.testBit_shiftRight,
      Bool.and_eq_true, testBit_popMask]
  have hs (i : ℕ) : i ∈ s ↔ (i < 65536 ∧ x.testBit i = true) ∧ i % 16 = j := by
    simp only [s, mem_filter, mem_range]
  have hcard : y.bitIndices.toFinset.card = s.card := by
    refine card_nbij' (fun i => j + i) (fun i => i - j) ?_ ?_ ?_ ?_
    · intro i hi
      change j + i ∈ s
      obtain ⟨hb, hi, hm⟩ := (hy i).mp hi
      exact (hs _).mpr ⟨⟨by omega, hb⟩, by omega⟩
    · intro i hi
      change i - j ∈ y.bitIndices.toFinset
      obtain ⟨⟨hi, hb⟩, hm⟩ := (hs i).mp hi
      have h : j + (i - j) = i := by omega
      exact (hy _).mpr ⟨by rwa [h], by omega, by omega⟩
    · intro i _
      change j + i - j = i
      omega
    · intro i hi
      change j + (i - j) = i
      have hm := ((hs i).mp hi).2
      omega
  have hlen : y.bitIndices.toFinset.card = y.bitIndices.length :=
    List.toFinset_card_of_nodup Nat.bitIndices_nodup
  have hsize : y.bitIndices.toFinset.card ≤ 4096 := by
    rw [← card_range 4096]
    refine card_le_card_of_injOn (fun i : ℕ => i / 16) ?_ ?_
    · intro i hi
      have h := ((hy i).mp hi).2.1
      change i / 16 ∈ range 4096
      rw [mem_range]
      omega
    · intro a ha b hb hab
      have ha0 := ((hy a).mp ha).2.2
      have hb0 := ((hy b).mp hb).2.2
      dsimp at hab
      omega
  have hmod := sum_pow_mod_card y.bitIndices fun i hi =>
    ((hy i).mp (List.mem_toFinset.mpr hi)).2.2
  have hsmall : y.bitIndices.toFinset.card < 65535 := by omega
  rw [Nat.sum_map_two_pow_bitIndices, ← hlen, Nat.mod_eq_of_lt hsmall] at hmod
  exact hmod.trans hcard

/-- Count set bits at indices from 0 to 65535 by gathering them in lanes. -/
def bits (x : ℕ) : ℕ :=
  ((List.range 16).map (laneBits x)).sum

private theorem bits_correct (x : ℕ) :
    bits x = ((range 65536).filter (fun i => x.testBit i)).card := by
  have hsum : (∑ j ∈ range 16, laneBits x j) = bits x := by
    rw [← Multiset.toFinset_range]
    exact List.sum_toFinset (laneBits x) List.nodup_range
  rw [← hsum]
  rw [card_eq_sum_card_fiberwise (f := fun i : ℕ => i % 16) (t := range 16)
    (fun i _ => mem_range.mpr (Nat.mod_lt i (by decide)))]
  apply sum_congr rfl
  intro j hj
  exact laneBits_eq x j (mem_range.mp hj)

theorem bits_eq (x : ℕ) (_hx : x < 2 ^ 65536) :
    bits x = ((range 65536).filter (fun i => x.testBit i)).card :=
  bits_correct x

theorem bits_le (x : ℕ) :
    bits x ≤ ((range 65536).filter (fun i => x.testBit i)).card :=
  le_of_eq (bits_correct x)

structure Block where
  p : ℕ
  d : ℕ
  book : ℕ

def pass (p t i : ℕ) : Bool := !((t + i*(i+1)/2) % p == 0)

def build (p t : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 =>
    let w := build p t i
    if pass p t i then (2^i + w.1, w.2+1) else w

def unpack (b : Block) (t : ℕ) : ℕ :=
  (b.book >>> (t*(b.d+8))) % (2^(b.d+8))

def checkBlock (b : Block) : Bool :=
  (List.range b.p).all fun t =>
    let x := build b.p t b.d
    (unpack b t % 2^b.d == x.1) && (unpack b t >>> b.d == x.2)

def spread (d : ℕ) : ℕ :=
  (2^(d*(33468/d+1))-1) / (2^d-1)

def useAt (b : Block) (n : ℕ) : Bool := Nat.ble (b.p*b.p) n

def sift (n : ℕ) : List Block → ℕ × ℕ × ℕ
  | [] => (1,1,2^(n+1)-1)
  | b :: bs =>
    let w := sift n bs
    if useAt b n then
      let v := unpack b (n % b.p)
      ((v >>> b.d)*w.1, b.d*w.2.1, ((v % 2^b.d)*spread b.d) &&& w.2.2)
    else w

def enough (bs : List Block) (n : ℕ) : Bool :=
  let w := sift n bs
  Nat.ble (4*n*w.1) (5*w.2.1*(bits w.2.2 - 3))

def run (bs : List Block) : ℕ → ℕ → Bool
  | _, 0 => true
  | n, k+1 => enough bs n && run bs (n+1) k

def factor (b : Block) (n i : ℕ) : Bool := pass b.p (n % b.p) i

def width (bs : List Block) : ℕ := (bs.map Block.d).prod

def keep (bs : List Block) (n i : ℕ) : Bool := bs.all (fun b => factor b n i)

def sheet (bs : List Block) (n : ℕ) : List Block := bs.filter (fun b => useAt b n)

def valid (b : Block) : Prop := b.p.Prime ∧ (b.d = if b.p = 2 then 4 else b.p) ∧
  checkBlock b = true

lemma width_cons (b : Block) (bs : List Block) : width (b::bs) = b.d * width bs := by
  simp [width]

lemma period_pos {b : Block} (h : valid b) : 0 < b.d := by
  rw [h.2.1]
  split
  · decide
  · exact h.1.pos

lemma factor_eq (b : Block) (n i : ℕ) :
    factor b n i = true ↔ ¬ b.p ∣ n + i*(i+1)/2 := by
  simp [factor, pass, Nat.mod_add_mod, Nat.dvd_iff_mod_eq_zero]

lemma factor_period {b : Block} (h : valid b) (n i : ℕ) :
    factor b n (i % b.d) = factor b n i := by
  have ht : (i % b.d) * (i % b.d + 1) / 2 ≡ i*(i+1)/2 [MOD b.p] := by
    have he : i % b.d ≡ i [MOD b.d] := Nat.mod_mod _ _
    by_cases hh : b.p = 2
    · apply OMA.R_oeis_a249112_R1_H2_R1_H2_R1_H2_R1.period_eq h.1.pos
      simpa [h.2.1, hh] using he
    · apply Nat.ModEq.cancel_left_of_coprime (c := 2)
        (Nat.coprime_two_right.mpr (h.1.odd_of_ne_two hh))
      rw [OMA.R_oeis_a249112_R1_H2_R1_H2_R1_H2_R1.twice,
          OMA.R_oeis_a249112_R1_H2_R1_H2_R1_H2_R1.twice]
      have hd : b.d = b.p := by simp [h.2.1, hh]
      have he' : i % b.d ≡ i [MOD b.p] := by rw [← hd]; exact he
      exact he'.mul (he'.add_right 1)
  unfold factor pass
  rw [show (n % b.p + i % b.d * (i % b.d + 1) / 2) % b.p =
      (n % b.p + i * (i + 1) / 2) % b.p from ht.add_left _]

lemma build_spec (p t d : ℕ) :
    (build p t d).1 < 2^d ∧
    (∀ i < d, (build p t d).1.testBit i = pass p t i) ∧
    (build p t d).2 = ((range d).filter (fun i => pass p t i)).card := by
  induction d with
  | zero => simp [build]
  | succ d ih =>
    obtain ⟨lt,bit,ct⟩ := ih
    rw [build, range_add_one, filter_insert]
    by_cases h : pass p t d = true
    · simp only [h, if_true, ct, card_insert_of_notMem (by simp : d ∉
        (range d).filter (fun i => pass p t i)), and_true]
      constructor
      · rw [pow_succ]; omega
      intro i hi
      rw [← mul_one (2^d), Nat.testBit_two_pow_mul_add 1 lt]
      by_cases e : i = d
      · subst i; simp [h]
      · rw [if_pos (by omega), bit i (by omega)]
    · have hf := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, if_false, ct, and_true]
      refine ⟨by rw [pow_succ]; omega, ?_⟩
      intro i hi
      by_cases e : i = d
      · subst i; exact (Nat.testBit_lt_two_pow lt).trans hf.symm
      · exact bit i (by omega)

lemma unpack_spec {b : Block} (h : valid b) (n : ℕ) :
    unpack b (n%b.p) % 2^b.d = (build b.p (n%b.p) b.d).1 ∧
    unpack b (n%b.p) >>> b.d = (build b.p (n%b.p) b.d).2 := by
  have e := (List.all_eq_true.mp h.2.2) (n%b.p) (List.mem_range.mpr (Nat.mod_lt _ h.1.pos))
  simpa only [Bool.and_eq_true, beq_iff_eq] using e

def repunit (d n : ℕ) : ℕ := (2^(d*n)-1)/(2^d-1)

private lemma series_step {d : ℕ} (hd : 0 < d) (n : ℕ) :
    repunit d (n+1) = 2^d * repunit d n + 1 := by
  have big : 1 < (2:ℕ)^d := Nat.one_lt_two_pow hd.ne'
  have aux : ∀ j : ℕ, ∃ z : ℕ, 2^(d*j) = (2^d-1)*z + 1 := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨2^d*z + 1, ?_⟩
      rw [Nat.mul_succ, pow_add, hz]
      have e : (2:ℕ)^d - 1 + 1 = 2^d := by omega
      calc
        _ = (2^d-1)*(2^d*z) + 2^d := by ring
        _ = _ := by rw [Nat.mul_add (2^d-1) (2^d*z), mul_one, add_assoc, e]
  have formula : ∀ j : ℕ, 2^(d*j) = (2^d-1)*repunit d j + 1 := by
    intro j
    obtain ⟨z,hz⟩ := aux j
    have eq : repunit d j = z :=
      Nat.div_eq_of_eq_mul_right (by omega : 0 < (2:ℕ)^d-1) (by omega)
    rwa [eq]
  apply Nat.div_eq_of_eq_mul_right (by omega : 0 < (2:ℕ)^d-1)
  rw [Nat.mul_succ, pow_add, formula n]
  apply Nat.sub_eq_of_eq_add
  have e : (2:ℕ)^d - 1 + 1 = 2^d := by omega
  calc
    _ = (2^d-1)*(2^d*repunit d n) + 2^d := by ring
    _ = _ := by rw [Nat.mul_add (2^d-1) (2^d*repunit d n), mul_one, add_assoc, e]

lemma tile {d n i x : ℕ} (hd : 0 < d) (hx : x < 2^d) (hi : i < d*n) :
    (x*repunit d n).testBit i = x.testBit (i%d) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [series_step hd, mul_add, mul_one, mul_left_comm x, Nat.testBit_two_pow_mul_add _ hx]
    rw [Nat.mul_succ] at hi
    split
    · rename_i h; rw [Nat.mod_eq_of_lt h]
    · rename_i h
      rw [ih (by omega), ← Nat.mod_eq_sub_mod (by omega : d ≤ i)]

lemma bit_pass {b : Block} (h : valid b) (n : ℕ) {i : ℕ} (hi : i ≤ 33468) :
    ((unpack b (n%b.p) % 2^b.d) * spread b.d).testBit i = factor b n i := by
  have hd := period_pos h
  obtain ⟨lt, hbits, -⟩ := build_spec b.p (n%b.p) b.d
  rw [(unpack_spec h n).1]
  change (_ * repunit b.d (33468/b.d+1)).testBit i = _
  rw [tile hd lt (hi.trans_lt (Nat.lt_mul_div_succ _ hd)), hbits _ (Nat.mod_lt _ hd)]
  exact factor_period h n i

def proper : List Block → Prop
  | [] => True
  | b::bs => valid b ∧ b.d.Coprime (width bs) ∧ proper bs

lemma width_sheet_dvd (bs : List Block) (n : ℕ) :
    width (sheet bs n) ∣ width bs := by
  induction bs with
  | nil => exact dvd_rfl
  | cons b bs ih =>
    rw [width_cons, show sheet (b::bs) n =
        if useAt b n then b :: sheet bs n else sheet bs n from List.filter_cons]
    split
    · rw [width_cons]; exact Nat.mul_dvd_mul_left _ ih
    · exact dvd_mul_of_dvd_right ih _

lemma divides {b : Block} (h : valid b) {n : ℕ} (on : useAt b n = true) :
    b.d ∣ 2 * n.sqrt.factorial := by
  have le : b.p ≤ n.sqrt := Nat.le_sqrt.mpr (Nat.ble_eq.mp on)
  have dv := h.1.dvd_factorial.mpr le
  rw [h.2.1]
  split
  · rename_i e
    rw [e] at dv
    exact Nat.mul_dvd_mul_left 2 dv
  · exact dvd_mul_of_dvd_right dv _

lemma keep_cons (b : Block) (bs : List Block) (n : ℕ) :
    keep (b::bs) n = fun i => factor b n i && keep bs n i := by
  funext i; simp [keep]

structure Correct (bs : List Block) (n : ℕ) (w : ℕ × ℕ × ℕ) : Prop where
  size : w.2.1 = width bs
  pos : 0 < w.2.1
  dvd : w.2.1 ∣ 2*n.sqrt.factorial
  periodic : ∀ i, keep bs n (i % w.2.1) = keep bs n i
  count : w.1 = ((range w.2.1).filter (fun i => keep bs n i)).card
  short : ∀ i, w.2.2.testBit i = true ↔ i ≤ n ∧ keep bs n i = true

lemma reduce_period (f : ℕ → Bool) (a b : ℕ)
    (dv : a ∣ b) (per : ∀ i, f (i%a) = f i) (i : ℕ) : f (i%b) = f i := by
  rw [← per (i%b), Nat.mod_mod_of_dvd i dv, per]

lemma sift_spec {bs : List Block} (ok : proper bs) (n : ℕ) (small : n ≤ 33468) :
    Correct (sheet bs n) n (sift n bs) := by
  induction bs with
  | nil =>
    refine ⟨rfl, Nat.zero_lt_one, one_dvd _, fun i => rfl, ?_, ?_⟩
    · simp [keep, sift, sheet]
    · intro i; simp [sift, sheet, keep, Nat.testBit_two_pow_sub_one]
  | cons b bs ih =>
    rw [proper] at ok
    obtain ⟨good, cop, ok⟩ := ok
    have e := ih ok
    have hd := period_pos good
    have hc : b.d.Coprime (sift n bs).2.1 := by
      rw [e.size]
      exact cop.of_dvd_right (width_sheet_dvd bs n)
    rw [sift, show sheet (b::bs) n =
        if useAt b n then b :: sheet bs n else sheet bs n from List.filter_cons]
    by_cases h : useAt b n = true
    · rw [if_pos h, if_pos h]
      refine ⟨?_, Nat.mul_pos hd e.pos,
        hc.mul_dvd_of_dvd_of_dvd (divides good h) e.dvd, ?_, ?_, ?_⟩
      · exact (congrArg (b.d * ·) e.size).trans (width_cons _ _).symm
      · intro i
        rw [keep_cons]
        exact congrArg₂ Bool.and
          (reduce_period _ _ _ (dvd_mul_right _ _) (factor_period good n) i)
          (reduce_period _ _ _ (dvd_mul_left _ _) e.periodic i)
      · simp only [keep_cons, (unpack_spec good n).2, (build_spec b.p (n%b.p) b.d).2, e.count]
        exact (crtCount _ _ _ _ hd e.pos hc (factor_period good n) e.periodic).symm
      · intro i
        simp only [Nat.testBit_and, Bool.and_eq_true, e.short, keep_cons]
        by_cases hi : i ≤ n
        · rw [bit_pass good n (hi.trans small)]
          simp [hi]
        · simp [hi]
    · rw [if_neg h, if_neg h]
      exact e

lemma lookup {bs : List Block} (ok : proper bs) {b : Block} (hb : b ∈ bs) : valid b := by
  induction bs with
  | nil => simp at hb
  | cons c bs ih =>
    rw [proper] at ok
    rcases List.mem_cons.mp hb with rfl | h
    · exact ok.1
    · exact ih ok.2.2 h

lemma coprime_keep {bs : List Block} (ok : proper bs)
    (covers : ∀ p : Fin 183, p.val.Prime → p.val ∈ bs.map Block.p)
    {n : ℕ} (small : n ≤ 33468) (i : ℕ) :
    keep (sheet bs n) n i = true ↔ (n + i*(i+1)/2).Coprime n.sqrt.factorial := by
  rw [keep, List.all_eq_true]
  constructor
  · intro h
    apply Nat.coprime_of_dvd'
    intro p hp hdiv hf
    have le := hp.dvd_factorial.mp hf
    have lt : p < 183 := by
      by_contra! big
      have lb := Nat.le_sqrt.mp (big.trans le)
      omega
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp (covers ⟨p,lt⟩ hp)
    change b.p = p at eq
    subst p
    exact False.elim ((factor_eq b n i).mp (h b (List.mem_filter.mpr
      ⟨hb, Nat.ble_eq.mpr (Nat.le_sqrt.mp le)⟩)) hdiv)
  · intro h b hb
    obtain ⟨hm,ht⟩ := List.mem_filter.mp hb
    have hp := (lookup ok hm).1
    have le := Nat.le_sqrt.mpr (Nat.ble_eq.mp ht)
    rw [factor_eq]
    intro dv
    exact hp.not_dvd_one (h ▸ Nat.dvd_gcd dv (hp.dvd_factorial.mpr le) : b.p ∣ 1)

lemma short_le {bs : List Block} {n : ℕ} {w : ℕ × ℕ × ℕ} (e : Correct bs n w) :
    bits w.2.2 ≤ ((Icc 1 n).filter fun i => keep bs n i).card + 1 := by
  apply (bits_le _).trans
  apply le_trans _ (card_insert_le 0 ((Icc 1 n).filter fun i => keep bs n i))
  apply card_le_card
  intro i hi
  obtain ⟨le,h⟩ := (e.short i).mp (mem_filter.mp hi).2
  by_cases hi0 : i = 0
  · exact mem_insert.mpr (Or.inl hi0)
  · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le⟩,h⟩))

lemma sound {bs : List Block} (ok : proper bs)
    (covers : ∀ p : Fin 183, p.val.Prime → p.val ∈ bs.map Block.p)
    {n : ℕ} (small : n ≤ 33468) (test : enough bs n = true) :
    let d := n.sqrt.factorial
    let f := fun k => n + k*(k+1)/2
    let C := ((range (2*d)).filter fun k => (f k).Coprime d).card
    let S := ((Icc 1 n).filter fun k => (f k).Coprime d).card
    4*n*C ≤ 5*(2*d)*(S-2) := by
  dsimp only
  have e := sift_spec ok n small
  have h := multCount _ _ _ e.pos e.dvd e.periodic
  rw [← e.count] at h
  have lo := short_le e
  simp only [coprime_keep ok covers small] at h lo
  have htest := Nat.ble_eq.mp test
  have cap : bits (sift n bs).2.2 - 3 ≤
      ((Icc 1 n).filter (fun i => (n + i*(i+1)/2).Coprime n.sqrt.factorial)).card - 2 := by omega
  apply (Nat.mul_le_mul_left_iff e.pos).mp
  rw [mul_left_comm _ (4*n), h]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap))
  let D := 2*n.sqrt.factorial
  let w := sift n bs
  calc
    4*n*(D*w.1) = D*(4*n*w.1) := by ring
    _ ≤ D*(5*w.2.1*(bits w.2.2-3)) := Nat.mul_le_mul_left D htest
    _ = w.2.1*(5*D*(bits w.2.2-3)) := by ring

def Band (bs : List Block) (l u : ℕ) : Prop := ∀ n, l ≤ n → n < u → enough bs n = true

lemma run_ok (bs : List Block) (a k : ℕ) (h : run bs a k = true) : Band bs a (a+k) := by
  induction k generalizing a with
  | zero => intro n hl hr; omega
  | succ k ih =>
    rw [run, Bool.and_eq_true] at h
    intro n hl hr
    by_cases e : n = a
    · exact e.symm ▸ h.1
    · exact ih (a+1) h.2 n (by omega) (by omega)

lemma merge {bs : List Block} {a b c : ℕ}
    (h₁ : Band bs a b) (h₂ : Band bs b c) : Band bs a c := by
  intro n lo hi
  rcases lt_or_ge n b with h | h
  · exact h₁ n lo h
  · exact h₂ n h hi

def block2 : Block := ⟨2,4,0x29026⟩

def block3 : Block := ⟨3,3,0x540f80a⟩

def block5 : Block := ⟨5,5,0x7505f826c17e06e⟩

def block7 : Block := ⟨7,7,0xb741ff82eb07fe0ffc1bb82be⟩

def block11 : Block := ⟨11,11,0x137f42fff84efb0afbe17ffc27bb85fff0bffe17ffc27d784bfe⟩

def block13 : Block := ⟨13,13,0x177fd0bfaf85efec37ffe1bfff0befb86fffc33f7e1bfff0bf7786fffc37ffe16ffe⟩

def block17 : Block := ⟨17,17,0x1f7ffd10ff7f87effec3ff77e23ffff0feffb88ffffc47fffe23ffff0ff7f787ff5fc47fffe23ffff11ffff87fdf7c47fffe1efffe⟩

def block19 : Block := ⟨19,19,0x237fff447f7df88efffb13ffffe27ffffc47bffb897fdff13ffffe23fddfc47dff789fffff13ffffe27ffffc4fffff88fdfdf13ffffe23febfc4fffff88bfffe⟩

def block23 : Block := ⟨23,23,0x2b7ffff45ffffff8aeffffb17fffffe2bfdfdfc57bfffb8bffffff17fffffe2bffaffc57dfff78bffffff17fffffe2bfefbfc5ffffff8afdffdf17fffffe2ffffffc5ffffff8bffffff16ffeffe2bfbfefc57feeff8abffffe⟩

def block29 : Block := ⟨29,29,0x377fffffd1dfffffff8defffffec6fffebffe3bfffffff1befffffb8dffbffbfc6fffbeffe3bfffffff1bf7ffff78efffffffc77ffffffe3bfffffff1dfffffff8dfdffff7c6ffeffbfe3bfffffff1cfffdfff8efffffffc6fffddffe37fbfffbf1dfffffff8efffffffc77ffffffe3bfffffff1bffdfdff8efffffffc6ffbffefe36ffffffe⟩

def block31 : Block := ⟨31,31,0x3b7ffffff47ffffffff8eeffffffb1dffefeffe3bfefffbfc77bfffffb8fffffffff1ffffffffe3ffffffffc77dfffff78fffffffff1dfffd7ffe3ffffffffc77feffeff8efdffffdf1dfff7dffe3ffffffffc7ffffffff8fffffffff1ffffffffe3bfbfffefc7ffffffff8fffffffff1dffdff7fe3ffffffffc7ffffffff8f7fff7fff1dfefffefe3bfff77ffc7ffffffff8ebffffffe⟩

def block37 : Block := ⟨37,37,0x477fffffffd25fffffffff91efffffffec8fffdffdffe47ffff5ffff23efffffffb92fffffffffc8ffeffffbfe47fffdf7fff23f7ffffff792fffffffffc97ffffffffe4bfffffffff25fffffffff91fdffffff7c97ffffffffe47fff7fdfff23ffdfffdff92fffffffffc97ffffffffe47fbfffffbf25fffffffff927fffeffffc97ffffffffe47fffeeffff25fffffffff92fffffffffc8ffbffffefe47ffdfff7ff25fffffffff91fffefefffc97ffffffffe4bfffffffff25fffffffff92fffffffffc8ffdffffdfe46ffffffffe⟩

def block41 : Block := ⟨41,41,0x4f7ffffffffd29ffffffffff93effffffffec9ffefffffbfe51ffffefffff27effffffffb93ffffeeffffca7fffffffffe4ffff7ffdfff27f7fffffff794ffffffffffca7fffffffffe4ffffefeffff27ffdffffdff93fdfffffff7ca7fffffffffe53ffffffffff29ffffffffff94ffffffffffca7fffffffffe4ffbffffffbf29ffffffffff93fffeffefffca7fffffffffe4fffdffff7ff27ffffebffff94ffffffffffc9ffbfffffefe53ffffffffff27ffffbeffff94ffffffffffca7fffffffffe53ffffffffff29ffffffffff94ffffffffffc9ffdfffffdfe4fffefffefff27fffeffbfff94ffffffffffca7fffffffffe4efffffffffe⟩

def block43 : Block := ⟨43,43,0x537fffffffff4a7fefffffeff94efffffffffb2bffffffffffe53fff7fff7ffca7bffffffffb94ffffbfeffff2bffffffffffe57ffffffffffca7dffffffff795fffffffffff29ffdfffff7fe57ffffffffffcafffffffffff94fdfffffffdf2afffffbffffe57ffffffffffca7ffffbbffff94fffefffbfff2bffffffffffe53fbffffffefcafffffffffff94fff7ffff7ff29ffffbfbfffe57ffffffffffcafffffffffff95fffffffffff29feffffffefe57ffffffffffcafffffffffff95fffffffffff2bffffffffffe57ffffffffffca7fffbffbfff94fffbfffefff29ff7fffffdfe57ffffffffffca7ffffd7ffff95fffffffffff2bffffffffffe57ffffffffffca7ffff7dffff94bfffffffffe⟩

def block47 : Block := ⟨47,47,0x5b7ffffffffff4b7ffffbfbffff96effffffffffb2ffffffffffffe5ffffffffffffcb7bfffffffffb97ffffffffffff2dffdffffff7fe5ffffffffffffcb7dfffffffff796fffeffffbfff2dffffbffbfffe5ffffffffffffcbffffffffffff96fdffffffffdf2ffffffffffffe5ffffffffffffcb7fffff5fffff96fff7fffff7ff2ffffffffffffe5bfbfffffffefcb7ffffdf7ffff97ffffffffffff2ffffffffffffe5ffffffffffffcb7fffbfffbfff97ffffffffffff2dfefffffffefe5ffffffffffffcb7ffff7fdffff96fffbffffefff2ffffffffffffe5ffffffffffffcbffffffffffff97ffffffffffff2dff7ffffffdfe5ffffffffffffcbffffffffffff97ffffffffffff2ffffffffffffe5dfffffdfffffcb7fffdfff7fff96fffffddfffff2dfffbffffbffe5bff7ffffff7fcbffffffffffff96bffffffffffe⟩

def block53 : Block := ⟨53,53,0x677fffffffffffd33ffdfffffffdff99efffffffffffecd7ffffffffffffe6bfffffffffffff33efffffffffffb99ffffffd7fffffcd7ffffffffffffe6bfffffffffffff33f7ffffffffff799ffffff7dfffffccfffff7fff7fffe67ffdfffffff7ff33fffefffffbfff99fdffffffffff7cd7ffffffffffffe6bfffffffffffff35fffffffffffff99fffffdff7ffffcd7ffffffffffffe67fbfffffffffbf35fffffffffffff9afffffffffffffcd7ffffffffffffe67ffeffffffefff35fffffffffffff9afffffffffffffccffbffffffffefe6bfffffffffffff33ffff7ffff7fff99fffff7ffdffffcd7ffffffffffffe69ffffffbffffff35fffffffffffff99ffffffbbfffffccffdffffffffdfe6bfffffffffffff33fffbfffffefff9afffffffffffffcd7ffffffffffffe67fffffbfbfffff35fffffffffffff9afffffffffffffcd7ffffffffffffe67ff7fffffffdff35fffffffffffff99ffffdffff7fffcd7ffffffffffffe6bfffffffffffff35fffffffffffff99fffffbffbffffccffff7fffff7ffe66ffffffffffffe⟩

def block59 : Block := ⟨59,59,0x737fffffffffffff4e7fffbffffffbfff9cefffffffffffffb3bffffffffffffffe73fffffeffbfffffce7bffffffffffffb9cfff7ffffffff7ff3bffffffffffffffe77ffffffffffffffce7dffffffffffff79dfffffffffffffff3bffffffffffffffe73ffffdffffdffffcefffffffffffffff9cfdfffffffffffdf3bffffffffffffffe73fffffbffefffffce7fffdffffff7fff9cfffbfffffffefff3bffffffffffffffe73fbffffffffffefcebffffffefffffff9dfffffffffffffff39ffffffeeffffffe77ffffffffffffffcefffffffffffffff9dfffffffffffffff39feffffffffffefe77ffffffffffffffce7fffffefeffffff9dfffffffffffffff39fffbfffffffbffe73ffffeffffbffffcefffffffffffffff9cffffdfffffdffff39ff7fffffffffdfe77ffffffffffffffcefffffffffffffff9dfffffffffffffff39fffffeffefffffe77ffffffffffffffcefffffffffffffff9dfffffffffffffff3bffffffffffffffe73ff7fffffffff7fce7fff7ffffffdfff9dfffffffffffffff3bffffffffffffffe77ffffffffffffffcefffffffffffffff9dfffffffffffffff39fffffff5ffffffe73ffffbffffeffffce7ffffefffefffff9cffefffffffffbff39ffffffdf7fffffe77ffffffffffffffcefffffffffffffff9cbfffffffffffffe⟩

def block61 : Block := ⟨61,61,0x777fffffffffffffd3dfffffffffffffff9defffffffffffffecf7ffffffffffffffe77ffdfffffffff7ff3befffffffffffffb9dfffff7ffffdffffcefffffffebffffffe77fffffbfffbfffff3bf7ffffffffffff79efffffffffffffffcefffffffbeffffffe7bfffffffffffffff3bffff7ffffff7fff9dfdffffffffffff7cf7ffffffffffffffe77ffeffffffffefff3dfffffffffffffff9efffffffffffffffceffffffeffbfffffe77fbfffffffffffbf3dfffffffffffffff9efffffffffffffffcf7ffffffffffffffe7bfffffffffffffff3dfffffffffffffff9dfffffbffffbffffceffbffffffffffefe7bfffffffffffffff3bfffbfffffffefff9dffffdffffff7fffceffffffbffefffffe7bfffffffffffffff3dfffffffffffffff9efffffffffffffffceffdffffffffffdfe7bfffffffffffffff3cfffffffdfffffff9efffffffffffffffcefffffffddffffffe7bfffffffffffffff3dfffffffffffffff9efffffffffffffffceffff7fffffff7ffe77ff7fffffffffdff3bffffffdfdffffff9efffffffffffffffcefffffeffffbffffe77ffffbfffffbffff3dfffffffffffffff9efffffffffffffffcf7ffffffffffffffe7bfffffffffffffff3dfffffffffffffff9dffefffffffffeffceffffffdffdfffffe7bfffffffffffffff3dfffffffffffffff9dffff7ffffffdfffcf7ffffffffffffffe76ffffffffffffffe⟩

def block67 : Block := ⟨67,67,0x837fffffffffffffff507fffdffffffff7fffa0efffffffffffffffb41fffffff7fdffffffe87ffffffffffffffffd07bffffffffffffffba1fffffffffffffffff41fffffeffffefffffe83ffffeffffffbffffd07dffffffffffffff7a0fffbfffffffffefff43ffffffffffffffffe87ffffffffffffffffd0fffffffffffffffffa0fdfffffffffffffdf41ffffffdfff7fffffe87ffffffffffffffffd0fffffffffffffffffa0ffffdfffffffdffff43ffffffffffffffffe83fbffffffffffffefd0fffffffffffffffffa1fffffffffffffffff41fffbfffffffffbffe85ffffffff7fffffffd0fffffffffffffffffa0ffffffff77fffffff41feffffffffffffefe87ffffffffffffffffd07ffffefffffefffffa1fffffffffffffffff41ffffff7fffdfffffe83fffffff7f7ffffffd0fffffffffffffffffa1fffffffffffffffff41ff7fffffffffffdfe83ffffbffffffeffffd07fff7ffffffffdfffa1fffffffffffffffff43ffffffffffffffffe87ffffffffffffffffd0fffffffffffffffffa0fffffff7ff7ffffff43ffffffffffffffffe83ff7fffffffffff7fd0fffffffffffffffffa1fffffffffffffffff43ffffffffffffffffe87ffffffffffffffffd0fffffffffffffffffa1fffffffffffffffff41fffffdfffff7ffffe83fffdffffffffdfffd0fffffffffffffffffa0ffefffffffffffbff41ffffeffffffeffffe83ffffff7fff7fffffd0fffffffffffffffffa0ffffffffaffffffff43ffffffffffffffffe87ffffffffffffffffd0fffffffffffffffffa0fffffffefbfffffff43ffffffffffffffffe87ffffffffffffffffd07ffbffffffffffbffa0bfffffffffffffffe⟩

def block71 : Block := ⟨71,71,0x8b7ffffffffffffffff51ffffffffffffffffffa2effffffffffffffffb47fffffffffffffffffe8ffffffffffffffffffd17bfffffffffffffffba2fffbffffffffffefff47fffffffffffffffffe8bfffffff7ff7ffffffd17dfffffffffffffff7a2ffffdffffffffdffff47fffffffffffffffffe8ffffffffffffffffffd1ffffffffffffffffffa2fdffffffffffffffdf45ffffff7ffffdfffffe8ffffffffffffffffffd17ffffeffffffefffffa3ffffffffffffffffff45fffbffffffffffbffe8bfbfffffffffffffefd1ffffffffffffffffffa2fffffff7fff7ffffff47fffffffffffffffffe8ffffffffffffffffffd1ffffffffffffffffffa2ffffffffebffffffff45fefffffffffffffefe8bffffbfffffffeffffd1ffffffffffffffffffa2ffffffffbeffffffff47fffffffffffffffffe8ffffffffffffffffffd17fff7fffffffffdfffa3ffffffffffffffffff45ff7ffffffffffffdfe8ffffffffffffffffffd1ffffffffffffffffffa2fffffffeffbfffffff45fffffdffffff7ffffe8bffffff7ffff7fffffd1ffffffffffffffffffa3ffffffffffffffffff47fffffffffffffffffe8bff7ffffffffffff7fd1ffffffffffffffffffa3ffffffffffffffffff45ffffefffffffeffffe8bfffdfffffffffdfffd1ffffffffffffffffffa2fffffffbffefffffff47fffffffffffffffffe8ffffffffffffffffffd1ffffffffffffffffffa2ffeffffffffffffbff47fffffffffffffffffe8ffffffffffffffffffd1ffffffffffffffffffa3ffffffffffffffffff47fffffffffffffffffe8ffffffffffffffffffd1bffffffffbffffffffa2ffffff7fffff7fffff45ffffffffbbfffffffe8bfffefffffffffbfffd17ffbfffffffffffbffa2ffffffeffffbffffff45fffff7ffffffdffffe8ffffffffffffffffffd17fffffffbfbfffffffa2bffffffffffffffffe⟩

def block73 : Block := ⟨73,73,0x8f7ffffffffffffffffd49ffffffffffffffffffa3effffffffffffffffed27fffffffffffffffffe8fffefffffffffffefff47effffffffffffffffba3ffffdfffffffff7fffd1ffffffdfffffdfffffe91ffffffffefffffffff47f7fffffffffffffff7a3ffffffffeeffffffffd1fffffefffffffbffffe8fffffffdffff7ffffff49ffffffffffffffffffa3fdfffffffffffffff7d27fffffffffffffffffe8ffffffffefeffffffff47fffbffffffffffefffa4ffffffffffffffffffd27fffffffffffffffffe8ffbffffffffffffffbf49ffffffffffffffffffa4ffffffffffffffffffd27fffffffffffffffffe8fffffbffffffffbffff49ffffffffffffffffffa3fffffffeffefffffffd1ffbfffffffffffffefe93ffffffffffffffffff49ffffffffffffffffffa4ffffffffffffffffffd1ffff7ffffffffff7ffe8fffffff7ffffdffffff47fffffdffffffdfffffa4ffffffffffffffffffd1ffdfffffffffffffdfe93ffffffffffffffffff49ffffffffffffffffffa4ffffffffffffffffffd27fffffffffffffffffe8fffffffefffefffffff49ffffffffffffffffffa4ffffffffffffffffffd1fffffbfffffffeffffe8fff7ffffffffffffdff47ffffffffebffffffffa3ffff7fffffffffdfffd27fffffffffffffffffe93ffffffffffffffffff47ffffffffbeffffffffa4ffffffffffffffffffd27fffffffffffffffffe93ffffffffffffffffff49ffffffffffffffffffa3ffeffffffffffffeffd27fffffffffffffffffe8ffffffdffffff7fffff47fffffffeffbfffffffa3ffffffeffffeffffffd27fffffffffffffffffe93ffffffffffffffffff49ffffffffffffffffffa3ffffbfffffffffbfffd1fffffdfffffffdffffe93ffffffffffffffffff47ffeffffffffffffbffa4ffffffffffffffffffd27fffffffffffffffffe93ffffffffffffffffff47fffffffbffefffffffa4ffffffffffffffffffd27fffffffffffffffffe8efffffffffffffffffe⟩

def block79 : Block := ⟨79,79,0x9b7ffffffffffffffffff53ffffffffffffffffffffa6effffffffffffffffffb4ffffffffffffffffffffe9ffffffffffffffffffffd37bfffffffffffffffffba7ffffffffffffffffffff4dffffffffbffbfffffffe9bffffff7ffffff7fffffd37dfffffffffffffffff7a6fffffffbffffefffffff4dfffbffffffffffffbffe9bffffbfffffffffeffffd3ffffffffffffffffffffa6fdffffffffffffffffdf4dfffffdffffffff7ffffe9ffffffffffffffffffffd3ffffffffffffffffffffa7ffffffffffffffffffff4ffffffffffffffffffffe9bfbfffffffffffffffefd37fffffffbfffbfffffffa7ffffffffffffffffffff4ffffffffffffffffffffe9ffffffffffffffffffffd37fff7fffffffffffdfffa7ffffffffffffffffffff4dfefffffffffffffffefe9ffffffffffffffffffffd37fffffffff5fffffffffa7ffffffffffffffffffff4dffffefffffffffeffffe9ffffffffffffffffffffd37ffffffffdf7ffffffffa6ffffffeffffffbffffff4dff7ffffffffffffffdfe9ffffffffffffffffffffd3ffffffffffffffffffffa6ffffff7fffffff7fffff4dfffffffbffffbffffffe9bfffdfffffffffffdfffd37ffffffff7fdffffffffa7ffffffffffffffffffff4ffffffffffffffffffffe9bff7ffffffffffffff7fd3ffffffffffffffffffffa7ffffffffffffffffffff4ffffffffffffffffffffe9ffffffffffffffffffffd3ffffffffffffffffffffa7ffffffffffffffffffff4dfffff7ffffffffdffffe9ffffffffffffffffffffd37fffffffdfff7fffffffa6ffeffffffffffffffbff4ffffffffffffffffffffe9bfffefffffffffffbfffd3ffffffffffffffffffffa7ffffffffffffffffffff4ffffffffffffffffffffe9ffffffffffffffffffffd37ffffffbfffffbffffffa6ffffffbffffffeffffff4ffffffffffffffffffffe9ffffffffffffffffffffd37ffbfffffffffffffbffa7ffffffffffffffffffff4ffffffffffffffffffffe9dfffffffffdfffffffffd37fffffff7fffdfffffffa6fffffffffddfffffffff4ffffffffffffffffffffe9bfffff7ffffffff7ffffd37fffeffffffffffeffffa7ffffffffffffffffffff4ffffffffffffffffffffe9bffffffffdfdffffffffd37ffdfffffffffffff7ffa6bffffffffffffffffffe⟩

def block83 : Block := ⟨83,83,0xa37fffffffffffffffffff547ffffffffdff7ffffffffa8efffffffffffffffffffb51fffffdfffffffff7ffffea3ffffbffffffffffeffffd47bffffffffffffffffffba9fffffffffffffffffffff51fffbfffffffffffffbffea7ffffffffffffffffffffd47dffffffffffffffffff7a9fffffffffffffffffffff53ffffffffffffffffffffea7ffffffffffffffffffffd47ffffffff7ffdffffffffa8fdfffffffffffffffffdf53ffffffffffffffffffffea7ffffffffffffffffffffd4fffffffffffffffffffffa8ffffffefffffffbffffff51fffffffbfffffbffffffea3fbffffffffffffffffefd47fff7ffffffffffffdfffa9fffffffffffffffffffff51ffffeffffffffffeffffea7ffffffffffffffffffffd4fffffffffffffffffffffa8ffffff7ffffffff7fffff51feffffffffffffffffefea7ffffffffffffffffffffd47fffffffdffff7fffffffa97fffffffffdffffffffff53ffffffffffffffffffffea3fffffffffddfffffffffd4fffffffffffffffffffffa9fffffffffffffffffffff51ff7fffffffffffffffdfea3fffdffffffffffffdfffd4fffffffffffffffffffffa8fffffffffdfdfffffffff53ffffffffffffffffffffea7ffffffffffffffffffffd4fffffffffffffffffffffa9fffffffffffffffffffff51fffff7fffffffffdffffea3ff7fffffffffffffff7fd47ffffffbffffffbffffffa9fffffffffffffffffffff53ffffffffffffffffffffea3ffffffffdffdffffffffd47fffffff7ffffdfffffffa8ffffffbfffffffeffffff53ffffffffffffffffffffea3fffeffffffffffffbfffd4fffffffffffffffffffffa8ffefffffffffffffffbff53ffffffffffffffffffffea7ffffffffffffffffffffd4fffffffffffffffffffffa9fffffffffffffffffffff53ffffffffffffffffffffea7ffffffffffffffffffffd4fffffffffffffffffffffa8ffffffffdfffdffffffff53ffffffffffffffffffffea3fffff7fffffffff7ffffd47ffbffffffffffffffbffa9fffffffffffffffffffff53ffffffffffffffffffffea7ffffffffffffffffffffd47fffefffffffffffeffffa9fffffffffffffffffffff53ffffffffffffffffffffea3fffffffffebfffffffffd47ffffffdffffff7ffffffa9fffffffffffffffffffff51ffffffbfffffffbfffffea3fffffffffbefffffffffd47ffdffffffffffffff7ffa9fffffffffffffffffffff53ffffffffffffffffffffea3fffffffdffffdfffffffd4fffffffffffffffffffffa8bfffffffffffffffffffe⟩

def block89 : Block := ⟨89,89,0xaf7ffffffffffffffffffffd57fffbffffffffffffffefffabeffffffffffffffffffffed67fffffffffffffffffffffeb3ffffffffffffffffffffff57effffffffffffffffffffbabfffffffff7fffdffffffffd67fffffffffffffffffffffeaffffffdffffffffff7fffff57f7fffffffffffffffffff7ac7ffffffffffbffffffffffd5fffffbfffffffffffeffffeafffffffffffbbffffffffff59ffffffffffffffffffffffabfdfffffffffffffffffff7d5ffff7ffffffffffffff7ffeb3ffffffffffffffffffffff59ffffffffffffffffffffffabffffffffffbfbfffffffffd5ffffffff7ffffff7ffffffeaffbffffffffffffffffffbf57ffffffeffffffffbffffffacffffffffffffffffffffffd67fffffffffffffffffffffeb3ffffffffffffffffffffff59ffffffffffffffffffffffabffffffffdfffff7fffffffd5ffbfffffffffffffffffefeaffffffffffbffbfffffffff59ffffffffffffffffffffffabffff7fffffffffffffdfffd5fffffdfffffffffffdffffeaffffffefffffffffeffffff59ffffffffffffffffffffffacffffffffffffffffffffffd5ffdfffffffffffffffffdfeb3ffffffffffffffffffffff59ffffffffffffffffffffffacffffffffffffffffffffffd67fffffffffffffffffffffeb3ffffffffffffffffffffff59ffffffffffffffffffffffabfffffffffbfffbffffffffd67fffffffffffffffffffffeafff7ffffffffffffffffdff59ffffffffffffffffffffffabffffbfffffffffffffbfffd67fffffffffffffffffffffeb3ffffffffffffffffffffff57fffffff7fffffff7ffffffabffffffff7fffffdfffffffd67fffffffffffffffffffffeaffffff7ffffffffffdfffff59ffffffffffffffffffffffabffeffffffffffffffffeffd5fffffffffffaffffffffffeb3ffffffffffffffffffffff57ffffffbffffffffeffffffacffffffffffffffffffffffd5ffffffffffefbfffffffffeafffffffffbffffbffffffff59ffffffffffffffffffffffacffffffffffffffffffffffd5ffffefffffffffffffbfffeb3ffffffffffffffffffffff57ffeffffffffffffffffbffacffffffffffffffffffffffd5ffffffffffbfefffffffffeb3ffffffffffffffffffffff59ffffffffffffffffffffffacffffffffffffffffffffffd67fffffffffffffffffffffeb3ffffffffffffffffffffff59ffffffffffffffffffffffabfffffeffffffffffefffffd67fffffffffffffffffffffeb3ffffffffffffffffffffff57fff7fffffffffffffff7ffabfffffffdfffffff7ffffffd5fffffffffefffbffffffffeb3ffffffffffffffffffffff57ffffdffffffffffffdffffabffffffffbfffffbfffffffd5fffffff7ffffffff7fffffeb3ffffffffffffffffffffff59ffffffffffffffffffffffacffffffffffffffffffffffd67fffffffffffffffffffffeaefffffffffffffffffffffe⟩

def block97 : Block := ⟨97,97,0xbf7ffffffffffffffffffffffd61ffffffffffffffffffffffffafeffffffffffffffffffffffed7ffffffffffbfffefffffffffec3ffffffffffffffffffffffff5feffffffffffffffffffffffbb0ffffffffffffffffffffffffd7ffff7ffffffffffffffff7ffebffffffefffffffffffeffffff5ff7fffffffffffffffffffff7afffffffff7fffffffdfffffffd83fffffffffffdfffffffffffebfffffffffbffffffbffffffff5ffffffffffffddfffffffffffaffdfffffffffffffffffffff7d7fffffdfffffffffffffdffffec3ffffffffffffffffffffffff5ffffffff7fffffffff7ffffffb0ffffffffffffffffffffffffd7fffffffffffdfdffffffffffebffbffffffffffffffffffffbf61ffffffffffffffffffffffffafffff7fffffffffffffffdfffd7fffffffffefffffbffffffffec3ffffffffffffffffffffffff61ffffffffffffffffffffffffb0ffffffffffffffffffffffffd7ffbfffffffffffffffffffefec3ffffffffffffffffffffffff5fffffffffffdffdffffffffffb0ffffffffffffffffffffffffd87fffffffffffffffffffffffec3ffffffffffffffffffffffff5fffffffbffffffffffeffffffb0ffffffffffffffffffffffffd7ffdfffffffffffffffffffdfebffffff7ffffffffffffdfffff61ffffffffffffffffffffffffafffffbfffffffffffffffbfffd87fffffffffffffffffffffffec3ffffffffffffffffffffffff61ffffffffffffffffffffffffafffffffffbfffffffbfffffffd7ffffffffffdfffdfffffffffebfff7ffffffffffffffffffdff61ffffffffffffffffffffffffaffffffffdfffffffff7ffffffd7fffffffffbfffffeffffffffec3ffffffffffffffffffffffff61ffffffffffffffffffffffffb0ffffffffffffffffffffffffd87fffffffffffffffffffffffec3ffffffffffffffffffffffff61ffffffffffffffffffffffffafffeffffffffffffffffffeffd7ffffefffffffffffffffbfffec3ffffffffffffffffffffffff61ffffffffffffffffffffffffaffffffeffffffffffffefffffd7fffffff7ffffffffff7fffffebffffffffffffd7fffffffffff5ffffffffffdffffdfffffffffb0ffffffffffffffffffffffffd87fffffffffffffffffffffffebffffffffffff7dfffffffffff5fffeffffffffffffffffffbffb0ffffffffffffffffffffffffd87fffffffffffffffffffffffec3ffffffffffffffffffffffff61ffffffffffffffffffffffffb0ffffffffffffffffffffffffd87fffffffffffffffffffffffebfffffffffffdff7ffffffffff5fffffdffffffffffffffdffffb0ffffffffffffffffffffffffd7ffffffffefffffffbfffffffebffffffffbffffffffbfffffff5ffff7fffffffffffffffff7ffb0ffffffffffffffffffffffffd87fffffffffffffffffffffffec3ffffffffffffffffffffffff5ffffffeffffffffffffbfffffb0ffffffffffffffffffffffffd7fffffffffdfffffdffffffffebfffffffffff7ffdffffffffff61ffffffffffffffffffffffffaffffffff7fffffffffdffffffd87fffffffffffffffffffffffec3ffffffffffffffffffffffff61ffffffffffffffffffffffffaffffdfffffffffffffffff7ffd87fffffffffffffffffffffffebfffffdffffffffffffff7ffff61ffffffffffffffffffffffffb0ffffffffffffffffffffffffd87fffffffffffffffffffffffebefffffffffffffffffffffffe⟩

def block101 : Block := ⟨101,101,0xc77fffffffffffffffffffffffd63fffffff7ffffffffff7ffffffb1efffffffffffffffffffffffed8ffff7fffffffffffffffff7ffecbfffffffffffffffffffffffff63efffffffffffffffffffffffbb2fffffffffffffffffffffffffd8fffffdffffffffffffffdffffecbfffffffffffffffffffffffff63f7ffffffffffffffffffffff7b2fffffffffffffffffffffffffd8ffffffffffdffffdfffffffffec7ffffffffffff5ffffffffffff65fffffffffffffffffffffffffb1fdffffffffffffffffffffff7d97ffffffffffffffffffffffffec7fffffffffffdf7fffffffffff65fffffffffffffffffffffffffb1ffff7ffffffffffffffffdfffd97ffffffffffffffffffffffffec7fbfffffffffffffffffffffbf63ffffffbfffffffffffeffffffb1ffffffffbffffffffbfffffffd8fffffffffbffffffeffffffffec7fffffffffff7fdfffffffffff65fffffffffffffffffffffffffb2fffffffffffffffffffffffffd8ffbffffffffffffffffffffefec7fffff7fffffffffffffdfffff65fffffffffffffffffffffffffb1fffffffdffffffffff7ffffffd97ffffffffffffffffffffffffecbfffffffffffffffffffffffff63fffffffffdfffffdfffffffffb1ffffbffffffffffffffffbfffd8ffdffffffffffffffffffffdfec7ffffffffffdfff7ffffffffff65fffffffffffffffffffffffffb2fffffffffffffffffffffffffd97ffffffffffffffffffffffffecbfffffffffffffffffffffffff65fffffffffffffffffffffffffb2fffffffffffffffffffffffffd97ffffffffffffffffffffffffec7ff7fffffffffffffffffffdff65fffffffffffffffffffffffffb2fffffffffffffffffffffffffd8fffffff7fffffffffff7fffffecbfffffffffffffffffffffffff65fffffffffffffffffffffffffb1fffffefffffffffffffefffffd8ffffeffffffffffffffffbfffec7ffffffffff7fffdffffffffff65fffffffffffffffffffffffffb1ffefffffffffffffffffffeffd8ffffffffeffffffffbfffffffecbfffffffffffffffffffffffff65fffffffffffffffffffffffffb2fffffffffffffffffffffffffd8fffffffffdffffffdffffffffec7fffffffbfffffffffbfffffff65fffffffffffffffffffffffffb27fffffffffffeffffffffffffd97ffffffffffffffffffffffffec7fffffffffffeeffffffffffff63ffefffffffffffffffffffbffb2fffffffffffffffffffffffffd97ffffffffffffffffffffffffecbfffffffffffffffffffffffff63ffffdfffffffffffffffdffffb1fffffffffffefefffffffffffd97ffffffffffffffffffffffffec7fffffffffdfffff7fffffffff63fffffefffffffffffffbfffffb1fffffff7ffffffffffdffffffd97ffffffffffffffffffffffffecbfffffffffffffffffffffffff63fff7ffffffffffffffffff7ffb2fffffffffffffffffffffffffd97ffffffffffffffffffffffffec7ffffffffffeffefffffffffff65fffffffffffffffffffffffffb2fffffffffffffffffffffffffd97ffffffffffffffffffffffffecbfffffffffffffffffffffffff65fffffffffffffffffffffffffb2fffffffffffffffffffffffffd97ffffffffffffffffffffffffec7ffffdfffffffffffffff7ffff63ffffffffdfffffffdffffffffb1fffdffffffffffffffffff7ffd8ffffffffbffffffffefffffffecbfffffffffffffffffffffffff65fffffffffffffffffffffffffb1ffffffffffefffeffffffffffd97ffffffffffffffffffffffffec7fffffffff7fffffdfffffffff63ffffff7ffffffffffff7fffffb2fffffffffffffffffffffffffd97ffffffffffffffffffffffffec6ffffffffffffffffffffffffe⟩

def block103 : Block := ⟨103,103,0xcb7ffffffffffffffffffffffff597fff7fffffffffffffffffdfffb2effffffffffffffffffffffffb65fffff7ffffffffffffffdffffecbfffffffffff7ff7ffffffffffd97bfffffffffffffffffffffffbb3ffffffffffffffffffffffffff67fffffffffffffffffffffffffecffffffffffffffffffffffffffd97dfffffffffffffffffffffff7b3ffffffffffffffffffffffffff65ffffffffefffffffeffffffffecbfffffffefffffffffbfffffffd9ffffffffffffffffffffffffffb2fdffffffffffffffffffffffdf65ffffffbffffffffffffbfffffecbfffdfffffffffffffffffdfffd9ffffffffffffffffffffffffffb2fffffffffff7fff7ffffffffff65fffffffffdffffff7ffffffffecbfbfffffffffffffffffffffefd9ffffffffffffffffffffffffffb2fffffffdffffffffffdfffffff67fffffffffffffffffffffffffecbfffff7ffffffffffffff7ffffd9ffffffffffffffffffffffffffb3ffffffffffffffffffffffffff65fefffffffffffffffffffffefecffffffffffffffffffffffffffd9ffffffffffffffffffffffffffb3ffffffffffffffffffffffffff67fffffffffffffffffffffffffecbfffefffffffffffffffffbfffd9ffffffffffffffffffffffffffb3ffffffffffffffffffffffffff65ff7ffffffffffffffffffffdfecbffffffffff7ffff7fffffffffd9ffffffffffffffffffffffffffb2ffffffffffffebffffffffffff67fffffffffffffffffffffffffecffffffffffffffffffffffffffd97ffffff7fffffffffffdffffffb2ffffffffffffbeffffffffffff67fffffffffffffffffffffffffecbff7ffffffffffffffffffff7fd97fffffffeffffffffeffffffffb2fffffeffffffffffffffbfffff65fffffffff7ffffffdffffffffecffffffffffffffffffffffffffd97fffeffffffffffffffffeffffb2fffffffffffeffbfffffffffff67fffffffffffffffffffffffffecbfffffffbfffffffffefffffffd9ffffffffffffffffffffffffffb2ffeffffffffffffffffffffbff67fffffffffffffffffffffffffecffffffffffffffffffffffffffd9ffffffffffffffffffffffffffb2ffffffffff7fffff7fffffffff67fffffffffffffffffffffffffecffffffffffffffffffffffffffd9ffffffffffffffffffffffffffb2fffffffffffbffefffffffffff67fffffffffffffffffffffffffecffffffffffffffffffffffffffd97ffbfffffffffffffffffffbffb3ffffffffffffffffffffffffff65ffffdffffffffffffffff7fffecbffffffdfffffffffffdffffffd97fffffbfffffffffffffbfffffb3ffffffffffffffffffffffffff67fffffffffffffffffffffffffecffffffffffffffffffffffffffd9ffffffffffffffffffffffffffb3ffffffffffffffffffffffffff67fffffffffffffffffffffffffecffffffffffffffffffffffffffd97ffdfffffffffffffffffff7ffb2ffffffffffeffffbffffffffff65ffffffffdffffffff7fffffffecffffffffffffffffffffffffffd9ffffffffffffffffffffffffffb3ffffffffffffffffffffffffff65fffffffefffffffffefffffffecbfffffffff7ffffff7ffffffffd9ffffffffffffffffffffffffffb2fffff7fffffffffffffff7ffff67fffffffffffffffffffffffffecffffffffffffffffffffffffffd9bffffffffffffbffffffffffffb2fffdffffffffffffffffffdfff65ffffffffffffbbfffffffffffecffffffffffffffffffffffffffd97fffffdfffffffffffff7fffffb3ffffffffffffffffffffffffff67fffffffffffffffffffffffffecbffffffefffffffffffbffffffd97fffffffffffbfbfffffffffffb2ffffffffffbffffeffffffffff67fffffffffffffffffffffffffecffffffffffffffffffffffffffd9ffffffffffffffffffffffffffb2bffffffffffffffffffffffffe⟩

def block107 : Block := ⟨107,107,0xd37fffffffffffffffffffffffff5afffffffffffffffffffffffffffb4efffffffffffffffffffffffffb69ffffffbfffffffffffffbfffffed3ffffffffff7fffff7fffffffffda7bffffffffffffffffffffffffbb4fffffffdfffffffffffdfffffff6bffffffffffffffffffffffffffed7ffffffffffffffffffffffffffda7dffffffffffffffffffffffff7b4fffffffffffefffbfffffffffff6bffffffffffffffffffffffffffed3fffdffffffffffffffffffdfffdafffffffffffffffffffffffffffb4fdfffffffffffffffffffffffdf6bffffffffffffffffffffffffffed3fffff7fffffffffffffff7ffffdafffffffffffffffffffffffffffb5fffffffffffffffffffffffffff6bffffffffffffffffffffffffffed3fbffffffffffffffffffffffefdafffffffffffffffffffffffffffb5fffffffffffffffffffffffffff69fffffffff7fffffffdffffffffed7ffffffffffffffffffffffffffda7fffffffefffffffffeffffffffb4fffffffffffbfffefffffffffff69feffffffffffffffffffffffefed3fffeffffffffffffffffffbfffda7ffffff7ffffffffffffdffffffb4ffffffffff7ffffff7fffffffff6bffffffffffffffffffffffffffed7ffffffffffffffffffffffffffdafffffffffffffffffffffffffffb5fffffffffffffffffffffffffff69ff7fffffffffffffffffffffdfed3fffffffbffffffffffefffffffdafffffffffffffffffffffffffffb4fffffefffffffffffffffbfffff6afffffffffffffbffffffffffffed7ffffffffffffffffffffffffffda7ffffffffffffbbffffffffffffb5fffffffffffffffffffffffffff6bffffffffffffffffffffffffffed3ff7fffffffffffffffffffff7fda7fffefffffffffffffffffeffffb4ffffffffffefffffbffffffffff69ffffffffffffbfbfffffffffffed7ffffffffffffffffffffffffffdafffffffffffffffffffffffffffb5fffffffffffffffffffffffffff6bffffffffffffffffffffffffffed7ffffffffffffffffffffffffffdafffffffffffffffffffffffffffb4ffefffffffffffffffffffffbff6bffffffffffffffffffffffffffed3ffffffdffffffffffffdffffffda7fffffffffffbffbfffffffffffb5fffffffffffffffffffffffffff69ffffffffdfffffffff7fffffffed3fffffffff7fffffff7ffffffffda7fffffbffffffffffffffbfffffb5fffffffffffffffffffffffffff69ffffdfffffffffffffffff7fffed7ffffffffffffffffffffffffffda7ffbffffffffffffffffffffbffb5fffffffffffffffffffffffffff69fffffffeffffffffffefffffffed7ffffffffffffffffffffffffffdafffffffffffffffffffffffffffb4ffffffffffbfffffeffffffffff69fffffffffffbfffbffffffffffed7ffffffffffffffffffffffffffdafffffffffffffffffffffffffffb5fffffffffffffffffffffffffff6bffffffffffffffffffffffffffed7ffffffffffffffffffffffffffda7ffdffffffffffffffffffff7ffb5fffffffffffffffffffffffffff6bffffffffffffffffffffffffffed7ffffffffffffffffffffffffffdafffffffffffffffffffffffffffb4fffff7ffffffffffffffff7ffff6bffffffffffffffffffffffffffed3ffffffeffffffffffffbffffffda7fffffdffffffffffffff7fffffb5fffffffffffffffffffffffffff6bffffffffffffffffffffffffffed7ffffffffffffffffffffffffffda7ffffffffffbffffbffffffffffb4fffdfffffffffffffffffffdfff6bffffffffffffffffffffffffffed7ffffffffffffffffffffffffffda7ffffffffffffd7ffffffffffffb4fffffffff7ffffffff7ffffffff6bffffffffffffffffffffffffffed7ffffffffffffffffffffffffffda7ffffffffffff7dffffffffffffb4fffffffffefffffffbfffffffff69ffffffff7fffffffffdfffffffed7ffffffffffffffffffffffffffdafffffffffffffffffffffffffffb4fffffbfffffffffffffffefffff6bffffffffffffffffffffffffffed3fffbffffffffffffffffffefffda7fffffffffffdff7fffffffffffb4bfffffffffffffffffffffffffe⟩

def block109 : Block := ⟨109,109,0xd77fffffffffffffffffffffffffd6dfffffffffffffffffffffffffffb5efffffffffffffffffffffffffedb7ffffffffffffffffffffffffffedbfffffffffffffffffffffffffff6befffffffffffffffffffffffffbb6fffffffffffffffffffffffffffdb7ffffffffffffffffffffffffffed7ffffffffffeffffefffffffffff6bf7ffffffffffffffffffffffff7b5ffff7ffffffffffffffffffdfffdafffffffffdffffffffdffffffffed7fffff7fffffffffffffffdfffff6bfffffffffffffafffffffffffffb5fdffffffffffffffffffffffff7daffffffffeffffffffffbfffffffed7fffffffffdfffffff7fffffffff6bffffffffffffefbffffffffffffb6fffffffffffffffffffffffffffdb7ffffffffffffffffffffffffffed7fbfffffffffffffffffffffffbf6dfffffffffffffffffffffffffffb6fffffffffffffffffffffffffffdafffffff7fffffffffffff7fffffedbfffffffffffffffffffffffffff6bffffffffffffbfeffffffffffffb5ffffbffffffffffffffffffbfffdaffbffffffffffffffffffffffefed7fffffffbfffffffffffbfffffff6dfffffffffffffffffffffffffffb5ffffffffffefffffeffffffffffdb7ffffffffffffffffffffffffffedbfffffffffffffffffffffffffff6dfffffffffffffffffffffffffffb5fffffefffffffffffffffefffffdaffdffffffffffffffffffffffdfedbfffffffffffffffffffffffffff6bfffffffffffefffbfffffffffffb6fffffffffffffffffffffffffffdb7ffffffffffffffffffffffffffedbfffffffffffffffffffffffffff6dfffffffffffffffffffffffffffb6fffffffffffffffffffffffffffdaffffeffffffffffffffffffbfffed7ff7fffffffffffffffffffffdff6dfffffffffffffffffffffffffffb6fffffffffffffffffffffffffffdb7ffffffffffffffffffffffffffed7fffffffff7fffffffdfffffffff6bffffffffdfffffffffdffffffffb5fffffff7ffffffffffffdffffffdb7ffffffffffffffffffffffffffedbfffffffffffffffffffffffffff6bfffffffffffbfffefffffffffffb5ffefffffffffffffffffffffeffdb7ffffffffffffffffffffffffffed7fffffffffeffffffeffffffffff6bfffffefffffffffffffffbfffffb6fffffffffffffffffffffffffffdaffffffffbffffffffffefffffffedbfffffffffffffffffffffffffff6bffffdfffffffffffffffffdffffb6fffffffffffffffffffffffffffdb7ffffffffffffffffffffffffffedbfffffffffffffffffffffffffff6bffefffffffffffffffffffffbffb6fffffffffffffffffffffffffffdb3fffffffffffff7ffffffffffffedbfffffffffffffffffffffffffff6bfffffffffffff77ffffffffffffb6fffffffffffffffffffffffffffdb7ffffffffffffffffffffffffffedbfffffffffffffffffffffffffff6bffffffffffefffffbffffffffffb6fffffffffffffffffffffffffffdafffffffffffff7f7fffffffffffedbfffffffffffffffffffffffffff6bfff7ffffffffffffffffffff7ffb5fffffffbffffffffffffbffffffdb7ffffffffffffffffffffffffffed7ffffdfffffffffffffffff7ffff6bffffff7ffffffffffffff7fffffb6fffffffffffffffffffffffffffdb7ffffffffffffffffffffffffffed7ffffffffdfffffffff7ffffffff6bffffffffffff7ff7fffffffffffb5fffffffffefffffffefffffffffdb7ffffffffffffffffffffffffffedbfffffffffffffffffffffffffff6dfffffffffffffffffffffffffffb5fffdffffffffffffffffffff7ffdaffffffffdffffffffffdfffffffedbfffffffffffffffffffffffffff6dfffffffffffffffffffffffffffb6fffffffffffffffffffffffffffdb7ffffffffffffffffffffffffffedbfffffffffffffffffffffffffff6bffffffffffbfffffeffffffffffb6fffffffffffffffffffffffffffdaffffffffffff7fff7ffffffffffed7ffffeffffffffffffffffefffff6dfffffffffffffffffffffffffffb6fffffffffffffffffffffffffffdb7ffffffffffffffffffffffffffed7fffbfffffffffffffffffffbfff6dfffffffffffffffffffffffffffb5ffffffdffffffffffffff7fffffdafffffffeffffffffffffbffffffed6ffffffffffffffffffffffffffe⟩

def block113 : Block := ⟨113,113,0xdf7ffffffffffffffffffffffffffd71ffffffffffffffffffffffffffffb7effffffffffffffffffffffffffedc7fffffffffffffffffffffffffffedffffff7ffffffffffffffffdfffff6feffffffffffffffffffffffffffbb7ffff7fffffffffffffffffffdfffdc7fffffffffffffffffffffffffffee3ffffffffffffffffffffffffffff6ff7fffffffffffffffffffffffff7b8ffffffffffffffffffffffffffffdbfffffff7ffffffffffffff7fffffedffffffffbffffffffffffbfffffff70ffffffffffffff7fffffffffffffb7fdfffffffffffffffffffffffff7dbffffffffffffff77ffffffffffffee3ffffffffffffffffffffffffffff6ffffffffffffbffffefffffffffffb8ffffffffffffffffffffffffffffdc7fffffffffffffffffffffffffffedffbffffffffffffffffffffffffbf6ffffffffffffff7f7ffffffffffffb7ffffbfffffffffffffffffffbfffdc7fffffffffffffffffffffffffffedffffffffff7ffffffffdfffffffff71ffffffffffffffffffffffffffffb7fffffeffffffffffffffffefffffdbffbfffffffffffffffffffffffefedffffffffffefffffffeffffffffff6fffffffffdffffffffffdffffffffb8ffffffffffffffffffffffffffffdbfffffffffffff7ff7fffffffffffee3ffffffffffffffffffffffffffff71ffffffffffffffffffffffffffffb8ffffffffffffffffffffffffffffdbffdfffffffffffffffffffffffdfee3ffffffffffffffffffffffffffff71ffffffffffffffffffffffffffffb7fffffff7fffffffffffffdffffffdbffffefffffffffffffffffffbfffee3ffffffffffffffffffffffffffff6fffffffffffeffffffbffffffffffb8ffffffffffffffffffffffffffffdbffffffffbfffffffffffefffffffedfff7ffffffffffffffffffffffdff6fffffffffffff7fff7fffffffffffb8ffffffffffffffffffffffffffffdc7fffffffffffffffffffffffffffee3ffffffffffffffffffffffffffff6ffffffeffffffffffffffffbfffffb8ffffffffffffffffffffffffffffdc7fffffffffffffffffffffffffffee3ffffffffffffffffffffffffffff71ffffffffffffffffffffffffffffb7ffeffffffffffffffffffffffeffdc7fffffffffffffffffffffffffffee3ffffffffffffffffffffffffffff6fffffdffffffffffffffffffdffffb8ffffffffffffffffffffffffffffdc7fffffffffffffffffffffffffffee3ffffffffffffffffffffffffffff71ffffffffffffffffffffffffffffb7fffffffffeffffffffefffffffffdbffffffffffff7ffff7ffffffffffedfffffffffdffffffffff7ffffffff6fffeffffffffffffffffffffffbffb7fffffffbfffffffffffffbffffffdc7fffffffffffffffffffffffffffee3ffffffffffffffffffffffffffff6fffffffffffbffffffeffffffffffb7ffffffffffffff5fffffffffffffdc7fffffffffffffffffffffffffffee3ffffffffffffffffffffffffffff6fffffff7fffffffffffffff7fffffb7fffffffffffffdf7ffffffffffffdbffffffffdfffffffffffdfffffffedfffffdffffffffffffffffff7ffff6ffff7fffffffffffffffffffff7ffb8ffffffffffffffffffffffffffffdc7fffffffffffffffffffffffffffee3ffffffffffffffffffffffffffff71ffffffffffffffffffffffffffffb7fffffffffffff7fdffffffffffffdc7fffffffffffffffffffffffffffee3ffffffffffffffffffffffffffff6ffffffffffff7fffff7ffffffffffb8ffffffffffffffffffffffffffffdc7fffffffffffffffffffffffffffee3ffffffffffffffffffffffffffff71ffffffffffffffffffffffffffffb7fffdfffffffffffffffffffff7ffdc7fffffffffffffffffffffffffffee3ffffffffffffffffffffffffffff71ffffffffffffffffffffffffffffb7ffffffffffffdfff7fffffffffffdbfffffffefffffffffffffbffffffedfffffefffffffffffffffffefffff71ffffffffffffffffffffffffffffb7ffffffdfffffffffffffff7fffffdc7fffffffffffffffffffffffffffedfffffffffefffffffffefffffffff6ffffffffffeffffffffbfffffffffb8ffffffffffffffffffffffffffffdc7fffffffffffffffffffffffffffedffffbffffffffffffffffffffbfff71ffffffffffffffffffffffffffffb8ffffffffffffffffffffffffffffdc7fffffffffffffffffffffffffffedfffffffff7ffffffffffdffffffff71ffffffffffffffffffffffffffffb7ffffffffffff7fffdfffffffffffdbfffffffffff7ffffff7fffffffffedefffffffffffffffffffffffffffe⟩

def block127 : Block := ⟨127,127,0xfb7ffffffffffffffffffffffffffffff5f7fffffffffffffeffeffffffffffffffbeeffffffffffffffffffffffffffffffb7ffffffffffffffffffffffffffffffffefbffffffffffffbfffffeffffffffffffdf7bfffffffffffffffffffffffffffffbbfffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffefbfffefffffffffffffffffffffffbfffdf7dfffffffffffffffffffffffffffff7bfffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffdf7ffffffffff7fffffffffdffffffffffbefdffffffffffffffffffffffffffffdf7dfffffffffffffefffefffffffffffffefffffffffffffffffffffffffffffffffdf7fffffffffbfffffffffffbfffffffffbefffffffffffdffffffffdfffffffffff7dffffffff7ffffffffffffffdfffffffefbfbfffffffffffffffffffffffffffefdf7fffffbfffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffefbffffffefffffffffffffffffbffffffdf7fffeffffffffffffffffffffffeffffbfffffffffffffffffffffffffffffffff7dfefffffffffffffffffffffffffffefefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbefffffffffbffffffffffffefffffffff7ffffffffffffffffffffffffffffffffefbfffffffffffefffffffbfffffffffffdf7ffffffffffffeffffefffffffffffffbfffffffffffffffffffffffffffffffff7dff7ffffffffffffffffffffffffffdfefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffff7dffffdffffffffffffffffffffff7fffefbff7ffffffffffffffffffffffffff7fdf7fffffdfffffffffffffffffff7fffffbfffffffffffffffffffffffffffffffff7dfffffffffffffffd7ffffffffffffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffff7dfffffffffffffff7dffffffffffffffefbffffffff7ffffffffffffff7fffffffdf7ffffffeffffffffffffffffefffffffbeffeffffffffffffffffffffffffffbff7dffffffffffffefffffeffffffffffffefbffffffffffdfffffffffdffffffffffdf7fffffffffdfffffffffff7fffffffffbfffffffffffffffffffffffffffffffff7dffffffffffffffdff7fffffffffffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbefffff7fffffffffffffffffffff7ffff7ffffffffffffffffffffffffffffffffefbfffffffffffbfffffffefffffffffffdf7ffbfffffffffffffffffffffffffbffbfffffffffffffffffffffffffffffffff7dfffffffffbffffffffffffbffffffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbeffffffdffffffffffffffffffdffffff7dffffffffffffff7ffdfffffffffffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffdf7ffdfffffffffffffffffffffffff7ffbfffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffdf7fffffffffffeffffffeffffffffffffbefffffbffffffffffffffffffffefffff7dfffffffdffffffffffffffff7ffffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbeffffffffeffffffffffffffbffffffff7dfffffffffffffdffff7ffffffffffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbefffdffffffffffffffffffffffffdfff7ffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffefbffffffbfffffffffffffffffeffffffdfffffffffffffffffffffffffffffffffbeffffffffffdffffffffffdffffffffff7ffffffffffffffffffffffffffffffffefbffffffffffefffffffffbffffffffffdfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffff7dfffffbffffffffffffffffffffbffffefbfffbfffffffffffffffffffffffefffdf7fffffffff7fffffffffffdfffffffffbfffffffffffffffffffffffffffffffff7dfffffffffffff7ffffdffffffffffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbf7fffffffffffffff7fffffffffffffff7dfffffffffffefffffffefffffffffffefbfffffffffffffff77ffffffffffffffdfffffffffffffffffffffffffffffffffbeffffffff7fffffffffffffff7fffffff7ffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbefffffffffffffff7f7ffffffffffffff7dfffefffffffffffffffffffffffefffefffffffffffffffffffffffffffffffffdf7ffffffffbfffffffffffffbffffffffbfffffffffffffffffffffffffffffffff7dffffffefffffffffffffffffeffffffefffffffffffffffffffffffffffffffffdf7fffff7fffffffffffffffffffdfffffbebffffffffffffffffffffffffffffffe⟩

def block131 : Block := ⟨131,131,0x1037fffffffffffffffffffffffffffffff60fffffffffffffffffffffffffffffffffc0efffffffffffffffffffffffffffffffb81ffffffff7fffffffffffffffdffffffff03fffeffffffffffffffffffffffffbfffe07bffffffffffffffffffffffffffffffbc1fffffffffffffffffffffffffffffffff81ffffffffffffffdfff7ffffffffffffff07ffffffffffffffffffffffffffffffffe07dffffffffffffffffffffffffffffff7c0fffffffffbfffffffffffffefffffffff83fffffffffffffffffffffffffffffffff03ffffffeffffffffffffffffffbffffffe07fffffbffffffffffffffffffffbfffffc0fdfffffffffffffffffffffffffffffdf81ffffffffffffeffffffefffffffffffff07ffffffffffffffffffffffffffffffffe0fffffffffffffffffffffffffffffffffc1fffffffffffffffffffffffffffffffff83fffffffffffffffffffffffffffffffff03fbffffffffffffffffffffffffffffefe07fffefffffffffffffffffffffffeffffc1fffffffffffffffffffffffffffffffff81ffffffffffffff7fffdffffffffffffff07ffffffffffffffffffffffffffffffffe0fffffffffffffffffffffffffffffffffc1fffffffffffffffffffffffffffffffff81feffffffffffffffffffffffffffffeff03ffffffffffdffffffffffdffffffffffe0fffffffffffffffffffffffffffffffffc1fffffffffffffffffffffffffffffffff83fffffffffffffffffffffffffffffffff03fffffffffffbffffffffefffffffffffe07fffffffffdffffffffffff7fffffffffc1fffffffffffffffffffffffffffffffff81ff7fffffffffffffffffffffffffffdff03ffffffff7fffffffffffffff7fffffffe07fffffdffffffffffffffffffff7fffffc1fffffffffffffffffffffffffffffffff81ffffdfffffffffffffffffffffff7ffff07ffffffffffffffffffffffffffffffffe07ffffffefffffffffffffffffefffffffc1fffffffffffffffffffffffffffffffff81fffffffffffffdfffff7fffffffffffff03ff7fffffffffffffffffffffffffff7fe07fffffffffffefffffffeffffffffffffc1fffffffffffffffffffffffffffffffff81fffffffffbfffffffffffffbfffffffff05ffffffffffffffff7fffffffffffffffe0fffffffffffffffffffffffffffffffffc0ffffffffffffffff77fffffffffffffff83fffffffffffffffffffffffffffffffff07ffffffffffffffffffffffffffffffffe0fffffffffffffffffffffffffffffffffc0ffefffffffffffffffffffffffffffbff83fffffffffffffffffffffffffffffffff03fffffffffffffff7f7ffffffffffffffe0fffffffffffffffffffffffffffffffffc0fffff7ffffffffffffffffffffff7ffff83fffffffffffffffffffffffffffffffff07ffffffffffffffffffffffffffffffffe0fffffffffffffffffffffffffffffffffc0ffffffdfffffffffffffffffffdffffff83fffffffffffffffffffffffffffffffff07ffffffffffffffffffffffffffffffffe07ffbffffffffffffffffffffffffffbffc0fffffffffffffff7ff7ffffffffffffff81fffffffffffff7fffffdfffffffffffff07ffffffffffffffffffffffffffffffffe0fffffffffffffffffffffffffffffffffc0ffffffffefffffffffffffffbffffffff81fffffffdfffffffffffffffff7fffffff03ffffffffffeffffffffffbffffffffffe0fffffffffffffffffffffffffffffffffc0ffffffffffdfffffffffffdffffffffff83fffffffffffffffffffffffffffffffff07ffffffffffffffffffffffffffffffffe07ffdffffffffffffffffffffffffff7ffc0fffffbfffffffffffffffffffffefffff81fffffffffffeffffffffeffffffffffff03ffffffffffffff7fff7fffffffffffffe0fffffffffffffffffffffffffffffffffc1fffffffffffffffffffffffffffffffff83fffffffffffffffffffffffffffffffff07ffffffffffffffffffffffffffffffffe07fffffffff7ffffffffffffdfffffffffc1fffffffffffffffffffffffffffffffff83fffffffffffffffffffffffffffffffff03ffffffbffffffffffffffffffeffffffe0fffffffffffffffffffffffffffffffffc0fffdfffffffffffffffffffffffffdfff83fffffffffffffffffffffffffffffffff07ffffffffffffffffffffffffffffffffe0fffffffffffffffffffffffffffffffffc1fffffffffffffffffffffffffffffffff81ffffffffffffdfffffff7ffffffffffff07ffffffffffffffffffffffffffffffffe0fffffffffffffffffffffffffffffffffc0ffffffffffffff7ffff7fffffffffffff81fffffbfffffffffffffffffffffbfffff07ffffffffffffffffffffffffffffffffe0fffffffffffffffffffffffffffffffffc0ffffffff7ffffffffffffffff7fffffff83fffffffffffffffffffffffffffffffff03fffbffffffffffffffffffffffffefffe07ffffffffbffffffffffffffbffffffffc1fffffffffffffffffffffffffffffffff83fffffffffffffffffffffffffffffffff07ffffffffffffffffffffffffffffffffe0fffffffffffffffffffffffffffffffffc1fffffffffffffffffffffffffffffffff83fffffffffffffffffffffffffffffffff07ffffffffffffffffffffffffffffffffe0fffffffffffffffffffffffffffffffffc0ffffffffffffffffaffffffffffffffff81ffffffeffffffffffffffffffefffffff03ffffffffffbffffffffffeffffffffffe07ffffffffffefffffffffefffffffffffc0fffffffffffffffefbfffffffffffffff81fffeffffffffffffffffffffffffeffff03fffffffffffff7fffff7ffffffffffffe07fffff7ffffffffffffffffffffdfffffc1fffffffffffffffffffffffffffffffff83fffffffffffffffffffffffffffffffff03fffffffffdffffffffffffdfffffffffe0fffffffffffffffffffffffffffffffffc0fffffffffffffffbfefffffffffffffff81ffffffffffff7fffffffdffffffffffff07ffffffffffffffffffffffffffffffffe0fffffffffffffffffffffffffffffffffc0bfffffffffffffffffffffffffffffffe⟩

def block137 : Block := ⟨137,137,0x10f7ffffffffffffffffffffffffffffffffd87fffffeffffffffffffffffffffffbfffffc3effffffffffffffffffffffffffffffffee27ffffffffffffffffffffffffffffffffff13ffffffffffffffffffffffffffffffffff87effffffffffffffffffffffffffffffffbc4ffffffffffffffffffffffffffffffffffe1fffffffffffffdfffffffdfffffffffffff0fffffffffffffff7ffffdffffffffffffff87f7fffffffffffffffffffffffffffffff7c4ffffffffffffffffffffffffffffffffffe27ffffffffffffffffffffffffffffffffff0fffffffff7ffffffffffffffffdffffffff89ffffffffffffffffffffffffffffffffffc3fdfffffffffffffffffffffffffffffff7e1ffffefffffffffffffffffffffffffbffff11ffffffffffffffffefffffffffffffffff87fffffffffbffffffffffffffefffffffffc3ffffffffffffffffeeffffffffffffffffe27ffffffffffffffffffffffffffffffffff0ffbffffffffffffffffffffffffffffffbf89ffffffffffffffffffffffffffffffffffc4ffffffffffffffffffffffffffffffffffe1fffffffefffffffffffffffffffbfffffff0ffffffffffffffffefeffffffffffffffff87ffffff7fffffffffffffffffffff7fffffc4ffffffffffffffffffffffffffffffffffe1ffbfffffffffffffffffffffffffffffeff13ffffffffffffffffffffffffffffffffff89ffffffffffffffffffffffffffffffffffc3fffffffffffbfffffffffffbffffffffffe1ffffffffffffbfffffffffeffffffffffff0ffffffffffffffdffffff7fffffffffffff87ffffdffffffffffffffffffffffffdffffc3fffffffffffffffeffefffffffffffffffe1ffdfffffffffffffffffffffffffffffdff13ffffffffffffffffffffffffffffffffff89ffffffffffffffffffffffffffffffffffc3ffffffffffdfffffffffffff7fffffffffe27ffffffffffffffffffffffffffffffffff13ffffffffffffffffffffffffffffffffff87ffffffffffffdffffffffdffffffffffffc4ffffffffffffffffffffffffffffffffffe27ffffffffffffffffffffffffffffffffff0fff7ffffffffffffffffffffffffffffdff89ffffffffffffffffffffffffffffffffffc3ffffffffeffffffffffffffffeffffffffe27ffffffffffffffffffffffffffffffffff0fffffffffffffffefffefffffffffffffff89ffffffffffffffffffffffffffffffffffc3ffffffdfffffffffffffffffffff7fffffe27ffffffffffffffffffffffffffffffffff0fffffdffffffffffffffffffffffff7ffff87fffffffdffffffffffffffffffdfffffffc3ffeffffffffffffffffffffffffffffeffe1ffffffffff7ffffffffffffff7fffffffff13ffffffffffffffffffffffffffffffffff89ffffffffffffffffffffffffffffffffffc4ffffffffffffffffffffffffffffffffffe27ffffffffffffffffffffffffffffffffff0ffffffffffffff7ffffffdfffffffffffff89ffffffffffffffffffffffffffffffffffc4ffffffffffffffffffffffffffffffffffe27ffffffffffffffffffffffffffffffffff13ffffffffffffffffffffffffffffffffff87ffeffffffffffffffffffffffffffffbffc3ffffffffffffffeffffeffffffffffffffe27ffffffffffffffffffffffffffffffffff13ffffffffffffffffffffffffffffffffff89ffffffffffffffffffffffffffffffffffc4ffffffffffffffffffffffffffffffffffe27ffffffffffffffffffffffffffffffffff0fffffefffffffffffffffffffffffefffff89ffffffffffffffffffffffffffffffffffc4ffffffffffffffffffffffffffffffffffe1fffffffffffefffffffffffbfffffffffff0fffffffbffffffffffffffffffffbffffff87fff7fffffffffffffffffffffffffff7ffc4ffffffffffffffffffffffffffffffffffe1ffffffffffffdfffffffffdffffffffffff0fffffffffffbffffffffffffbffffffffff87ffffffffeffffffffffffffffbffffffffc4ffffffffffffffffffffffffffffffffffe27ffffffffffffffffffffffffffffffffff0ffffffffdffffffffffffffffff7fffffff87ffffffffffffffffebffffffffffffffffc4ffffffffffffffffffffffffffffffffffe27ffffffffffffffffffffffffffffffffff0ffffffffffffffefffffeffffffffffffff87ffffffffffffffffbeffffffffffffffffc3fffdfffffffffffffffffffffffffff7ffe27ffffffffffffffffffffffffffffffffff0fffffffffffffdffffffff7ffffffffffff87fffffbffffffffffffffffffffffefffffc3ffffffffff7fffffffffffffdfffffffffe27ffffffffffffffffffffffffffffffffff13ffffffffffffffffffffffffffffffffff87fffffffffffffffeffbfffffffffffffffc4ffffffffffffffffffffffffffffffffffe27ffffffffffffffffffffffffffffffffff13ffffffffffffffffffffffffffffffffff89ffffffffffffffffffffffffffffffffffc4ffffffffffffffffffffffffffffffffffe1fffffffbfffffffffffffffffffefffffff0ffffbffffffffffffffffffffffffffbfff89ffffffffffffffffffffffffffffffffffc4ffffffffffffffffffffffffffffffffffe27ffffffffffffffffffffffffffffffffff13ffffffffffffffffffffffffffffffffff87fffffffffffffffbffefffffffffffffffc4ffffffffffffffffffffffffffffffffffe27ffffffffffffffffffffffffffffffffff13ffffffffffffffffffffffffffffffffff89ffffffffffffffffffffffffffffffffffc3fffffffffffffeffffffefffffffffffffe1ffffff7ffffffffffffffffffffff7fffff0ffffffffefffffffffffffffffeffffffff87fffffffff7fffffffffffffff7ffffffffc4ffffffffffffffffffffffffffffffffffe1ffffbfffffffffffffffffffffffffeffff13ffffffffffffffffffffffffffffffffff87fffffffffffdffffffffffdfffffffffffc4ffffffffffffffffffffffffffffffffffe1fffffffffffbfffffffffffefffffffffff13ffffffffffffffffffffffffffffffffff87ffffffffffffffeffffbffffffffffffffc4ffffffffffffffffffffffffffffffffffe27ffffffffffffffffffffffffffffffffff0fffffffffffff7ffffffffdffffffffffff89ffffffffffffffffffffffffffffffffffc4ffffffffffffffffffffffffffffffffffe1fffffffdfffffffffffffffffffdfffffff13ffffffffffffffffffffffffffffffffff89ffffffffffffffffffffffffffffffffffc3ffffffffffbfffffffffffffbfffffffffe1ffffdfffffffffffffffffffffffffdffff0efffffffffffffffffffffffffffffffffe⟩

def block139 : Block := ⟨139,139,0x1137fffffffffffffffffffffffffffffffff62fffffffffffffffffffffffffffffffffffc4efffffffffffffffffffffffffffffffffb8bfffffffffffffffffffffffffffffffffff13ffffffff7fffffffffffffffff7fffffffe27bffffffffffffffffffffffffffffffffbc4fffffffffffffffefffbfffffffffffffff89fffffffffbfffffffffffffffbfffffffff17ffffffffffffffffffffffffffffffffffe27dffffffffffffffffffffffffffffffff7c4ffffffffffffff7ffffff7fffffffffffff8bfffffffffffffffffffffffffffffffffff17ffffffffffffffffffffffffffffffffffe27fffefffffffffffffffffffffffffeffffc4fdfffffffffffffffffffffffffffffffdf89fffffffffffeffffffffffeffffffffffff13ffffffffffeffffffffffffbffffffffffe27ffffffefffffffffffffffffffefffffffc5fffffffffffffffffffffffffffffffffff8bfffffffffffffffffffffffffffffffffff13fbffffffffffffffffffffffffffffffefe27fffffdffffffffffffffffffffff7fffffc4fffffffffffffffbfffefffffffffffffff89ffffffffffffdfffffffff7ffffffffffff17ffffffffffffffffffffffffffffffffffe2fffffffffffffffffffffffffffffffffffc4ffffffffffdfffffffffffffdffffffffff89feffffffffffffffffffffffffffffffeff17ffffffffffffffffffffffffffffffffffe2fffffffffffffffffffffffffffffffffffc5fffffffffffffffffffffffffffffffffff89ffffdfffffffffffffffffffffffff7ffff17ffffffffffffffffffffffffffffffffffe2fffffffffffffffffffffffffffffffffffc5fffffffffffffffffffffffffffffffffff89ff7fffffffffffffffffffffffffffffdff17ffffffffffffffffffffffffffffffffffe2fffffffffffffffffffffffffffffffffffc4ffffffffefffffffffffffffffbffffffff8bfffffffffffffffffffffffffffffffffff13fffffffffffff7fffffff7ffffffffffffe2fffffffffffffffffffffffffffffffffffc4ffffffffffffffefffffbffffffffffffff8bfffffffffffffffffffffffffffffffffff13ff7fffffffffffffffffffffffffffff7fe27fffffffff7ffffffffffffffdfffffffffc4ffffffdfffffffffffffffffffffdffffff89fffffffdfffffffffffffffffff7fffffff17ffffffffffffffffffffffffffffffffffe2fffffffffffffffffffffffffffffffffffc4fffff7ffffffffffffffffffffffff7ffff8afffffffffffffffffbfffffffffffffffff17ffffffffffffffffffffffffffffffffffe27ffffffffffffffffbbffffffffffffffffc4ffefffffffffffffffffffffffffffffbff8bfffffffffffffffffffffffffffffffffff17ffffffffffffffffffffffffffffffffffe2fffffffffffffffffffffffffffffffffffc5fffffffffffffffffffffffffffffffffff89ffffffffffffffffbfbffffffffffffffff17ffffffffffffffffffffffffffffffffffe27ffffffffffefffffffffffefffffffffffc5fffffffffffffffffffffffffffffffffff89ffffffffffff7fffffffffdffffffffffff17ffffffffffffffffffffffffffffffffffe27ffbffffffffffffffffffffffffffffbffc4ffffffffffffffbfffffeffffffffffffff8bfffffffffffffffffffffffffffffffffff13ffffffffffbffffffffffffeffffffffffe27fffffffffffffffbffbfffffffffffffffc4fffffbfffffffffffffffffffffffefffff8bfffffffffffffffffffffffffffffffffff13ffffffbffffffffffffffffffffeffffffe27ffffffffbffffffffffffffffbffffffffc4fffffffffffff7ffffffff7ffffffffffff8bfffffffffffffffffffffffffffffffffff17ffffffffffffffffffffffffffffffffffe27ffdffffffffffffffffffffffffffff7ffc4ffffffff7ffffffffffffffffff7fffffff8bfffffffffffffffffffffffffffffffffff17ffffffffffffffffffffffffffffffffffe2fffffffffffffffffffffffffffffffffffc5fffffffffffffffffffffffffffffffffff89fffffffffffffffbfffbfffffffffffffff13fffffffffdffffffffffffffdfffffffffe2fffffffffffffffffffffffffffffffffffc5fffffffffffffffffffffffffffffffffff8bfffffffffffffffffffffffffffffffffff17ffffffffffffffffffffffffffffffffffe2fffffffffffffffffffffffffffffffffffc4fffdfffffffffffffffffffffffffffdfff89fffffbfffffffffffffffffffffffbfffff17ffffffffffffffffffffffffffffffffffe2fffffffffffffffffffffffffffffffffffc4fffffffffffffefffffffbfffffffffffff8bfffffffffffffffffffffffffffffffffff17ffffffffffffffffffffffffffffffffffe2fffffffffffffffffffffffffffffffffffc5fffffffffffffffffffffffffffffffffff89ffffffeffffffffffffffffffffefffffff17ffffffffffffffffffffffffffffffffffe27ffffffffffffffbffffbffffffffffffffc5fffffffffffffffffffffffffffffffffff8bfffffffffffffffffffffffffffffffffff13fffbffffffffffffffffffffffffffefffe2fffffffffffffffffffffffffffffffffffc5fffffffffffffffffffffffffffffffffff89fffffffffffdfffffffffff7fffffffffff17ffffffffffffffffffffffffffffffffffe27ffffffffdffffffffffffffff7ffffffffc4ffffffffbfffffffffffffffffeffffffff89ffffffffffeffffffffffffefffffffffff13ffffffffffff7fffffffff7fffffffffffe27fffff7ffffffffffffffffffffffdfffffc5fffffffffffffffffffffffffffffffffff8bfffffffffffffffffffffffffffffffffff17ffffffffffffffffffffffffffffffffffe2fffffffffffffffffffffffffffffffffffc5fffffffffffffffffffffffffffffffffff89fffeffffffffffffffffffffffffffeffff17ffffffffffffffffffffffffffffffffffe27ffffffffffffffffd7ffffffffffffffffc5fffffffffffffffffffffffffffffffffff89ffffffffffffffbfffffbffffffffffffff13fffffffffeffffffffffffffbfffffffffe27ffffffffffffffff7dffffffffffffffffc4fffffffffffffbfffffffefffffffffffff89fffffff7fffffffffffffffffffdfffffff17ffffffffffffffffffffffffffffffffffe2fffffffffffffffffffffffffffffffffffc5fffffffffffffffffffffffffffffffffff8bfffffffffffffffffffffffffffffffffff17ffffffffffffffffffffffffffffffffffe27fffffffffffffffdff7fffffffffffffffc5fffffffffffffffffffffffffffffffffff89ffff7fffffffffffffffffffffffffdffff13fffffdffffffffffffffffffffffdfffffe2fffffffffffffffffffffffffffffffffffc4bfffffffffffffffffffffffffffffffffe⟩

def block149 : Block := ⟨149,149,0x1277fffffffffffffffffffffffffffffffffffd93ffffff7ffffffffffffffffffffffff7fffffc9efffffffffffffffffffffffffffffffffffee4ffffeffffffffffffffffffffffffffffbffff2bfffffffffffffffffffffffffffffffffffff93efffffffffffffffffffffffffffffffffffbcafffffffffffffffffffffffffffffffffffffe57fffffffffffffffffffffffffffffffffffff27ffffffffffbfffffffffffffffbffffffffff93f7ffffffffffffffffffffffffffffffffff7cafffffffffffffffffffffffffffffffffffffe57fffffffffffffffffffffffffffffffffffff2bfffffffffffffffffffffffffffffffffffff93ffffffffffffffbfffffffeffffffffffffffc9fdffffffffffffffffffffffffffffffffff7e4ffffffffffffffff7fffff7fffffffffffffff2bfffffffffffffffffffffffffffffffffffff93fffffffdfffffffffffffffffffffdfffffffc9ffffffffffffffffffd7fffffffffffffffffe57fffffffffffffffffffffffffffffffffffff27fbfffffffffffffffffffffffffffffffffbf93ffffdfffffffffffffffffffffffffffdffffc9ffffffffffffffffff7dfffffffffffffffffe57fffffffffffffffffffffffffffffffffffff2bfffffffffffffffffffffffffffffffffffff95fffffffffffffffffffffffffffffffffffffc9ffffffdffffffffffffffffffffffff7fffffe4ffbffffffffffffffffffffffffffffffffeff2bfffffffffffffffffffffffffffffffffffff95fffffffffffffffffffffffffffffffffffffc9fffffffffffffffffdff7ffffffffffffffffe57fffffffffffffffffffffffffffffffffffff27ffffffffffff7fffffffffffdffffffffffff93ffffffffefffffffffffffffffffbffffffffc9ffffffffff7ffffffffffffffffdfffffffffe4ffdffffffffffffffffffffffffffffffffdff27ffffffffffffeffffffffffefffffffffffff93fffffffffffdfffffffffffffdfffffffffffcafffffffffffffffffffffffffffffffffffffe57fffffffffffffffffffffffffffffffffffff27ffffdfffffffffffffffffffffffffff7ffff93fffffffffffffff7ffffff7ffffffffffffffc9fffffffffffffffff7ffdffffffffffffffffe57fffffffffffffffffffffffffffffffffffff27ff7fffffffffffffffffffffffffffffffdff95fffffffffffffffffffffffffffffffffffffcafffffffffffffffffffffffffffffffffffffe57fffffffffffffffffffffffffffffffffffff27fffffffdfffffffffffffffffffff7fffffff93fffffffffffffefffffffffbfffffffffffffcafffffffffffffffffffffffffffffffffffffe4fffffffffffbffffffffffffffefffffffffff27ffffffbfffffffffffffffffffffffbffffff95fffffffffffffffffffffffffffffffffffffc9ffefffffffffffffffffffffffffffffffeffe57fffffffffffffffffffffffffffffffffffff2bfffffffffffffffffffffffffffffffffffff95fffffffffffffffffffffffffffffffffffffc9ffffffffffffffffdffff7fffffffffffffffe57fffffffffffffffffffffffffffffffffffff27ffffeffffffffffffffffffffffffffefffff95fffffffffffffffffffffffffffffffffffffcafffffffffffffffffffffffffffffffffffffe57fffffffffffffffffffffffffffffffffffff2bfffffffffffffffffffffffffffffffffffff93ffefffffffffffffffffffffffffffffffbffcafffffffffffffffffffffffffffffffffffffe57fffffffffffffffffffffffffffffffffffff2bfffffffffffffffffffffffffffffffffffff93fffffffff7ffffffffffffffffff7ffffffffcafffffffffffffffffffffffffffffffffffffe4fffffffffffffff7fffffff7ffffffffffffff2bfffffffffffffffffffffffffffffffffffff95fffffffffffffffffffffffffffffffffffffc9ffffffffffbffffffffffffffffbfffffffffe57fffffffffffffffffffffffffffffffffffff2bfffffffffffffffffffffffffffffffffffff93fff7ffffffffffffffffffffffffffffff7ffc9ffffffffffffffff7ffffdfffffffffffffffe4fffffffbffffffffffffffffffffffefffffff27fffffffeffffffffffffffffffffeffffffff93fffffbfffffffffffffffffffffffffefffffc9ffffffffffffefffffffffffeffffffffffffe57fffffffffffffffffffffffffffffffffffff27fffffffffffdfffffffffffff7fffffffffff95fffffffffffffffffffffffffffffffffffffcafffffffffffffffffffffffffffffffffffffe57fffffffffffffffffffffffffffffffffffff2bfffffffffffffffffffffffffffffffffffff93fffffffffffffbfffffffffefffffffffffffc9fffdffffffffffffffffffffffffffffff7ffe57fffffffffffffffffffffffffffffffffffff29ffffffffffffffffffbffffffffffffffffff95fffffffffffffffffffffffffffffffffffffc9ffffffffffffffffffbbfffffffffffffffffe4fffffffffffdffffffffffffffdfffffffffff2bfffffffffffffffffffffffffffffffffffff95fffffffffffffffffffffffffffffffffffffcafffffffffffffffffffffffffffffffffffffe57fffffffffffffffffffffffffffffffffffff27fffffffffffffffffbfbfffffffffffffffff95fffffffffffffffffffffffffffffffffffffc9fffffffffffffffdffffff7ffffffffffffffe4ffffff7fffffffffffffffffffffffff7fffff27fffbfffffffffffffffffffffffffffffbfff93ffffffffffffff7ffffffff7fffffffffffffc9fffffffffdffffffffffffffffff7ffffffffe4fffffffdffffffffffffffffffffffdfffffff2bfffffffffffffffffffffffffffffffffffff95fffffffffffffffffffffffffffffffffffffc9fffffffffffffffffbffbffffffffffffffffe57fffffffffffffffffffffffffffffffffffff2bfffffffffffffffffffffffffffffffffffff93ffffffffbfffffffffffffffffffeffffffffcafffffffffffffffffffffffffffffffffffffe4ffffffffffeffffffffffffffffbffffffffff2bfffffffffffffffffffffffffffffffffffff95fffffffffffffffffffffffffffffffffffffcafffffffffffffffffffffffffffffffffffffe4ffffbffffffffffffffffffffffffffffeffff2bfffffffffffffffffffffffffffffffffffff95fffffffffffffffffffffffffffffffffffffcafffffffffffffffffffffffffffffffffffffe57fffffffffffffffffffffffffffffffffffff27ffffffffffffffffbfffbffffffffffffffff95fffffffffffffffffffffffffffffffffffffc9ffffff7ffffffffffffffffffffffffdfffffe57fffffffffffffffffffffffffffffffffffff2bfffffffffffffffffffffffffffffffffffff95fffffffffffffffffffffffffffffffffffffc9fffffffffffffff7ffffffdffffffffffffffe57fffffffffffffffffffffffffffffffffffff27fffffffffffeffffffffffffeffffffffffff93ffffffffffffefffffffffffbffffffffffffcafffffffffffffffffffffffffffffffffffffe4ffffdffffffffffffffffffffffffffffdffff27fffffff7fffffffffffffffffffffdfffffff95fffffffffffffffffffffffffffffffffffffcafffffffffffffffffffffffffffffffffffffe57fffffffffffffffffffffffffffffffffffff27fffffffffff7fffffffffffffdfffffffffff95fffffffffffffffffffffffffffffffffffffc9ffffffffffffffffbffffbfffffffffffffffe4ffffffffffffff7fffffffff7fffffffffffff27fffffffffbfffffffffffffffffbfffffffff95fffffffffffffffffffffffffffffffffffffcafffffffffffffffffffffffffffffffffffffe4fffffffff7fffffffffffffffffff7ffffffff26ffffffffffffffffffffffffffffffffffffe⟩

def block151 : Block := ⟨151,151,0x12b7ffffffffffffffffffffffffffffffffffff657fffeffffffffffffffffffffffffffffeffffcaeffffffffffffffffffffffffffffffffffffb97ffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffe57bfffffffffffffffffffffffffffffffffffbcbffffffffffffffffffffffffffffffffffffff97ffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffe57dfffffffffffffffffffffffffffffffffff7cbffffffffffffffffffffffffffffffffffffff95fffffffdffffffffffffffffffffff7fffffff2bffffffffffffffffdfffdffffffffffffffffe5ffffffffffffffffffffffffffffffffffffffcafdffffffffffffffffffffffffffffffffffdf97ffffffffffffffffffffffffffffffffffffff2bffffffffffff7ffffffffffff7fffffffffffe57ffffffffffffffdfffffff7ffffffffffffffcafffffffffffffbffffffffffefffffffffffff95ffffdffffffffffffffffffffffffffff7ffff2bfbfffffffffffffffffffffffffffffffffefe5ffffffffffffffffffffffffffffffffffffffcaffffffdffffffffffffffffffffffffdffffff95fffffffffffdffffffffffffff7fffffffffff2bfffffffffdfffffffffffffffffdfffffffffe57ffffffffbfffffffffffffffffffbffffffffcbffffffffffffffffffffffffffffffffffffff95fefffffffffffffffffffffffffffffffffeff2ffffffffffffffffffffffffffffffffffffffe57fffffffffffffbfffffffffbfffffffffffffcaffffffffffffffffdffffdffffffffffffffff97ffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffe5ffffffffffffffffffffffffffffffffffffffcbffffffffffffffffffffffffffffffffffffff95ff7ffffffffffffffffffffffffffffffffdff2ffffffffffffffffffffffffffffffffffffffe5ffffffffffffffffffffffffffffffffffffffcafffff7fffffffffffffffffffffffffff7ffff95ffffffffffefffffffffffffffefffffffffff2ffffffffffffffffffffffffffffffffffffffe5ffffffffffffffffffffffffffffffffffffffcaffffffff7fffffffffffffffffffff7fffffff97ffffffffffffffffffffffffffffffffffffff2bff7ffffffffffffffffffffffffffffffff7fe5ffffffffffffffffffffffffffffffffffffffcbffffffffffffffffffffffffffffffffffffff97ffffffffffffffffffffffffffffffffffffff2bffffffbfffffffffffffffffffffffeffffffe57ffffffffffffff7fffffffdffffffffffffffcbffffffffffffffffffffffffffffffffffffff97ffffffffffffffffffffffffffffffffffffff2bfffffffffffffffdfffffdfffffffffffffffe5ffffffffffffffffffffffffffffffffffffffcaffeffffffffffffffffffffffffffffffffbff97ffffffffffffffffffffffffffffffffffffff2bffffffffffffffffffaffffffffffffffffffe5ffffffffffffffffffffffffffffffffffffffcafffffbffffffffffffffffffffffffffefffff97ffffffffffffffffffffffffffffffffffffff2bfffffffffffffffffefbfffffffffffffffffe57ffffffffdfffffffffffffffffff7ffffffffcbffffffffffffffffffffffffffffffffffffff97ffffffffffffffffffffffffffffffffffffff2bfffffffffefffffffffffffffffbfffffffffe57ffbfffffffffffffffffffffffffffffffbffcaffffffffffffeffffffffffffbffffffffffff97ffffffffffffffffffffffffffffffffffffff2bfffffffffffffffffbfefffffffffffffffffe5ffffffffffffffffffffffffffffffffffffffcaffffffffffff7fffffffffffff7fffffffffff95fffffffffffffbffffffffffbfffffffffffff2ffffffffffffffffffffffffffffffffffffffe5ffffffffffffffffffffffffffffffffffffffcaffffffffbffffffffffffffffffffeffffffff95ffffffefffffffffffffffffffffffefffffff2ffffffffffffffffffffffffffffffffffffffe57ffdfffffffffffffffffffffffffffffff7ffcafffffffffffffffdffffffdfffffffffffffff95fffffbffffffffffffffffffffffffffbfffff2bffffffffffffffffefffbffffffffffffffffe5ffffffffffffffffffffffffffffffffffffffcbffffffffffffffffffffffffffffffffffffff95fffffffffff7ffffffffffffffdfffffffffff2ffffffffffffffffffffffffffffffffffffffe57fffffffffffffdfffffffff7fffffffffffffcbffffffffffffffffffffffffffffffffffffff97ffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffe5ffffffffffffffffffffffffffffffffffffffcafffdffffffffffffffffffffffffffffffdfff97ffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffe5ffffffffffffffffffffffffffffffffffffffcbffffffffffffffffffffffffffffffffffffff97ffffffffffffffffffffffffffffffffffffff2bffffffffffffffffbfffeffffffffffffffffe5ffffffffffffffffffffffffffffffffffffffcafffffffffdffffffffffffffffffdfffffffff97ffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffe57fffff7fffffffffffffffffffffffffdfffffcbffffffffffffffffffffffffffffffffffffff95fffffff7ffffffffffffffffffffffdfffffff2bfffbfffffffffffffffffffffffffffffefffe57fffffffffeffffffffffffffffeffffffffffcbffffffffffffffffffffffffffffffffffffff95ffffffffbffffffffffffffffffffbffffffff2bffffffffffffffdfffffffdffffffffffffffe5ffffffffffffffffffffffffffffffffffffffcbffffffffffffffffffffffffffffffffffffff97ffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffe5ffffffffffffffffffffffffffffffffffffffcbffffffffffffffffffffffffffffffffffffff97ffffffffffffffffffffffffffffffffffffff2bfffffffffffffffefffffbfffffffffffffffe57ffffffffffffbfffffffffffbffffffffffffcaffffffffffffbffffffffffffeffffffffffff95fffefffffffffffffffffffffffffffffeffff2ffffffffffffffffffffffffffffffffffffffe5ffffffffffffffffffffffffffffffffffffffcbffffffffffffffffffffffffffffffffffffff97ffffffffffffffffffffffffffffffffffffff2bfffffdfffffffffffffffffffffffffdfffffe57fffffffffffff7fffffffffdfffffffffffffcbffffffffffffffffffffffffffffffffffffff97ffffffffffffffffffffffffffffffffffffff2bfffffffffff7ffffffffffffff7ffffffffffe5ffffffffffffffffffffffffffffffffffffffcbffffffffffffffffffffffffffffffffffffff96ffffffffffffffffffefffffffffffffffffff2bfffffff7ffffffffffffffffffffff7ffffffe57fffffffffffffffffeeffffffffffffffffffcbffffffffffffffffffffffffffffffffffffff95ffff7ffffffffffffffffffffffffffffdffff2bfffffffffbfffffffffffffffffefffffffffe5ffffffffffffffffffffffffffffffffffffffcbffffffffffffffffffffffffffffffffffffff95fffffffffffffffffefeffffffffffffffffff2bfffffffffffffffbfffffefffffffffffffffe57ffffffff7fffffffffffffffffffdffffffffcaffffffffffffffdffffffffdffffffffffffff97ffffffffffffffffffffffffffffffffffffff2ffffffffffffffffffffffffffffffffffffffe5ffffffffffffffffffffffffffffffffffffffcbffffffffffffffffffffffffffffffffffffff95ffffffffffdffffffffffffffff7ffffffffff2bfffffefffffffffffffffffffffffffbfffffe57ffffffffffffffffeffefffffffffffffffffcabffffffffffffffffffffffffffffffffffffe⟩

def block157 : Block := ⟨157,157,0x1377fffffffffffffffffffffffffffffffffffffd9bffffffffefffffffffffffffffffffbffffffffcdefffffffffffffffffffffffffffffffffffffee6fffffffffffbffffffffffffffffefffffffffff3bfffffffffffffffffffffffffffffffffffffff9befffffffffffffffffffffffffffffffffffffbcdfffffffffffffffdffffffff7ffffffffffffffe77fffffffffffffffffffffffffffffffffffffff3bfffffffffffffffffffffffffffffffffffffff9bf7ffffffffffffffffffffffffffffffffffff7cdffffffdffffffffffffffffffffffffff7fffffe77fffffffffffffffffffffffffffffffffffffff37ffffffffffffffffbfffffbffffffffffffffff9bffffdfffffffffffffffffffffffffffffdffffcdfdffffffffffffffffffffffffffffffffffff7e77fffffffffffffffffffffffffffffffffffffff3bfffffffffffffffffffffffffffffffffffffff9bfffffffffffffbfffffffffffefffffffffffffcdffffffffffffefffffffffffffeffffffffffffe6fffffffffffffffffffebfffffffffffffffffff37fbfffffffffffffffffffffffffffffffffffbf9dfffffffffffffffffffffffffffffffffffffffcefffffffffffffffffffffffffffffffffffffffe6fffffffffffffffffffbefffffffffffffffffff37fffffffdfffffffffffffffffffffff7fffffff9bffffffffffffff7ffffffffff7fffffffffffffcefffffffffffffffffffffffffffffffffffffffe6ffbffffffffffffffffffffffffffffffffffeff37fffffffffffdfffffffffffffff7fffffffffff9dfffffffffffffffffffffffffffffffffffffffcefffffffffffffffffffffffffffffffffffffffe6ffffffffffffffffffeffbffffffffffffffffff37ffffdfffffffffffffffffffffffffffff7ffff9dfffffffffffffffffffffffffffffffffffffffcdffffffffffbffffffffffffffffffbfffffffffe6ffdffffffffffffffffffffffffffffffffffdff37ffffffbfffffffffffffffffffffffffbffffff9bfffffffff7ffffffffffffffffffff7ffffffffcdffffffffffffffffbffffffbfffffffffffffffe77fffffffffffffffffffffffffffffffffffffff3bfffffffffffffffffffffffffffffffffffffff9dfffffffffffffffffffffffffffffffffffffffcdfffffffffffffff7ffffffffdffffffffffffffe6ffffffffffffffffffbffeffffffffffffffffff37ff7fffffffffffffffffffffffffffffffffdff9dfffffffffffffffffffffffffffffffffffffffcefffffffffffffffffffffffffffffffffffffffe6fffffffffffdffffffffffffffffdfffffffffff3bfffffffffffffffffffffffffffffffffffffff9dfffffffffffffffffffffffffffffffffffffffcefffffffffffffffffffffffffffffffffffffffe77fffffffffffffffffffffffffffffffffffffff37ffffeffffffffffffffffffffffffffffefffff9dfffffffffffffffffffffffffffffffffffffffcdffefffffffffffffffffffffffffffffffffeffe77fffffffffffffffffffffffffffffffffffffff37fffffffeffffffffffffffffffffffeffffffff9dfffffffffffffffffffffffffffffffffffffffcefffffffffffffffffffffffffffffffffffffffe6fffffffffffffffffeffffbfffffffffffffffff3bfffffffffffffffffffffffffffffffffffffff9dfffffffffffffffffffffffffffffffffffffffcefffffffffffffffffffffffffffffffffffffffe6fffffffbffffffffffffffffffffffffefffffff3bfffffffffffffffffffffffffffffffffffffff9bffefffffffffffffffffffffffffffffffffbffcefffffffffffffffffffffffffffffffffffffffe77fffffffffffffffffffffffffffffffffffffff37fffffffffffffffbfffffffbfffffffffffffff9bffffffffffffefffffffffffffbffffffffffffcefffffffffffffffffffffffffffffffffffffffe6ffffffffffffff7fffffffffff7fffffffffffff3bfffffffffffffffffffffffffffffffffffffff9bfffffbfffffffffffffffffffffffffffefffffcdfffffffffdffffffffffffffffffff7ffffffffe6ffffffffffeffffffffffffffffffbffffffffff37fffffffffffeffffffffffffffeffffffffffff9bfff7ffffffffffffffffffffffffffffffff7ffcefffffffffffffffffffffffffffffffffffffffe6fffffffffffffffffbffffefffffffffffffffff3bfffffffffffffffffffffffffffffffffffffff9dfffffffffffffffffffffffffffffffffffffffcdffffffffffffffdffffffffff7fffffffffffffe77fffffffffffffffffffffffffffffffffffffff3bfffffffffffffffffffffffffffffffffffffff9dfffffffffffffffffffffffffffffffffffffffcefffffffffffffffffffffffffffffffffffffffe77fffffffffffffffffffffffffffffffffffffff3bfffffffffffffffffffffffffffffffffffffff9bffffffffbfffffffffffffffffffffeffffffffcdfffdffffffffffffffffffffffffffffffff7ffe6fffffffdffffffffffffffffffffffffdfffffff37fffffffffff7fffffffffffffffdfffffffffff9dfffffffffffffffffffffffffffffffffffffffcefffffffffffffffffffffffffffffffffffffffe6ffffff7fffffffffffffffffffffffffff7fffff3bfffffffffffffffffffffffffffffffffffffff9cfffffffffffffffffffdfffffffffffffffffffcefffffffffffffffffffffffffffffffffffffffe6fffffffffffffffffffddfffffffffffffffffff3bfffffffffffffffffffffffffffffffffffffff9dfffffffffffffffffffffffffffffffffffffffcdfffffffffffffffbffffffffbffffffffffffffe6ffffffffffffffffeffffffbffffffffffffffff37fffbfffffffffffffffffffffffffffffffbfff9bffffffffffffffffffdfdffffffffffffffffffcefffffffffffffffffffffffffffffffffffffffe77fffffffffffffffffffffffffffffffffffffff3bfffffffffffffffffffffffffffffffffffffff9dfffffffffffffffffffffffffffffffffffffffcefffffffffffffffffffffffffffffffffffffffe77fffffffffffffffffffffffffffffffffffffff37fffffffffbfffffffffffffffffffbfffffffff9dfffffffffffffffffffffffffffffffffffffffcefffffffffffffffffffffffffffffffffffffffe6ffffffffffffffffffdffdffffffffffffffffff3bfffffffffffffffffffffffffffffffffffffff9bffffffffffdfffffffffffffffffdffffffffffcdffffff7ffffffffffffffffffffffffffdfffffe6ffffbffffffffffffffffffffffffffffffeffff37fffffff7fffffffffffffffffffffffdfffffff9bfffffffffffff7ffffffffffff7ffffffffffffcefffffffffffffffffffffffffffffffffffffffe6fffffffff7fffffffffffffffffffff7ffffffff3bfffffffffffffffffffffffffffffffffffffff9bffffffffffffbfffffffffffffeffffffffffffcdffffffffffffff7ffffffffffdfffffffffffffe77fffffffffffffffffffffffffffffffffffffff3bfffffffffffffffffffffffffffffffffffffff9bfffffffffffffffffdfffdfffffffffffffffffcefffffffffffffffffffffffffffffffffffffffe6ffffffffffffffffbffffffeffffffffffffffff3bfffffffffffffffffffffffffffffffffffffff9dfffffffffffffffffffffffffffffffffffffffcefffffffffffffffffffffffffffffffffffffffe6ffffdffffffffffffffffffffffffffffffdffff3bfffffffffffffffffffffffffffffffffffffff9dfffffffffffffffffffffffffffffffffffffffcdfffffffffffefffffffffffffffefffffffffffe77fffffffffffffffffffffffffffffffffffffff37ffffffffffffffbfffffffffbffffffffffffff9dfffffffffffffffffffffffffffffffffffffffcdffffffbffffffffffffffffffffffffffbfffffe77fffffffffffffffffffffffffffffffffffffff3bfffffffffffffffffffffffffffffffffffffff9dfffffffffffffffffffffffffffffffffffffffcefffffffffffffffffffffffffffffffffffffffe6fffffffffffffffffdffffdfffffffffffffffff3bfffffffffffffffffffffffffffffffffffffff9dfffffffffffffffffffffffffffffffffffffffcdfffffffefffffffffffffffffffffffefffffffe6ffffffffffbffffffffffffffffffeffffffffff37ffff7fffffffffffffffffffffffffffffdffff9dfffffffffffffffffffffffffffffffffffffffcefffffffffffffffffffffffffffffffffffffffe77fffffffffffffffffffffffffffffffffffffff36ffffffffffffffffffffffffffffffffffffffe⟩

def block163 : Block := ⟨163,163,0x1437fffffffffffffffffffffffffffffffffffffff68fffffffffffffffffffffffffffffffffffffffffd0efffffffffffffffffffffffffffffffffffffffba1ffffffffffffffffffdfff7ffffffffffffffffff43fffffffffeffffffffffffffffffffbfffffffffe87bffffffffffffffffffffffffffffffffffffffbd0ffffffff7ffffffffffffffffffffffff7fffffffa1ffffdfffffffffffffffffffffffffffffff7ffff47ffffffffffffffffffffffffffffffffffffffffe87dffffffffffffffffffffffffffffffffffffff7d1fffffffffffffffffffffffffffffffffffffffffa1fffffffffff7fffffffffffffffffdfffffffffff47ffffffffffffffffffffffffffffffffffffffffe87ffffffffdffffffffffffffffffffff7ffffffffd0fdfffffffffffffffffffffffffffffffffffffdfa3fffffffffffffffffffffffffffffffffffffffff47ffffffffffffffffffffffffffffffffffffffffe87fffffffffffff7ffffffffffffdfffffffffffffd1fffffffffffffffffffffffffffffffffffffffffa1ffffffffffffffffff7fffdffffffffffffffffff43fbffffffffffffffffffffffffffffffffffffefe87ffffffffffffbffffffffffffffbffffffffffffd0ffffffffffffffdfffffffffffdffffffffffffffa3fffffffffffffffffffffffffffffffffffffffff43ffffffbffffffffffffffffffffffffffeffffffe87fffffffffffffffefffffffeffffffffffffffffd0fffff7ffffffffffffffffffffffffffffff7ffffa1feffffffffffffffffffffffffffffffffffffeff47ffffffffffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffffffffffffffffffffd1fffffffffffffffffffffffffffffffffffffffffa3fffffffffffffffffffffffffffffffffffffffff47ffffffffffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffffffffffffffffffffd0ffffffffffffbfffffffffffffffeffffffffffffa1ff7fffffffffffffffffffffffffffffffffffdff43ffffffffffffffeffffffffffbffffffffffffffe8fffffffffffffffffffffffffffffffffffffffffd0ffffffffbfffffffffffffffffffffffeffffffffa1fffffffffffffffffdfffff7fffffffffffffffff47ffffffffffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffffffffffffffffffffd1fffffffffffffffffffffffffffffffffffffffffa3fffffffffffffffffffffffffffffffffffffffff43ff7fffffffffffffffffffffffffffffffffff7fe87fffffffffefffffffffffffffffffeffffffffffd0fffffbfffffffffffffffffffffffffffffefffffa3fffffffffffffffffffffffffffffffffffffffff47ffffffffffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffffffffffffffffffffd0fffffffffdfffffffffffffffffffffdfffffffffa1ffffffeffffffffffffffffffffffffffefffffff47ffffffffffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffffffffffffffffffffd0ffefffffffffffffffffffffffffffffffffffbffa3fffffffffffffffffffffffffffffffffffffffff43fffffffffff7fffffffffffffffff7ffffffffffe8fffffffffffffffffffffffffffffffffffffffffd1fffffffffffffffffffffffffffffffffffffffffa1fffffffffffffffeffffffffeffffffffffffffff45ffffffffffffffffffff7fffffffffffffffffffe8fffffffffffffffffffffffffffffffffffffffffd0ffffffffffffffffffff77fffffffffffffffffffa1fffffffffffffffff7fffffdfffffffffffffffff47ffffffffffffffffffffffffffffffffffffffffe87ffbffffffffffffffffffffffffffffffffffbffd1fffffffffffffffffffffffffffffffffffffffffa1fffffbfffffffffffffffffffffffffffffbfffff43fffffffffffffffffff7f7ffffffffffffffffffe8fffffffffffffffffffffffffffffffffffffffffd1fffffffffffffffffffffffffffffffffffffffffa1ffffffffbfffffffffffffffffffffffbffffffff43fffffffffffffdffffffffffffdfffffffffffffe87ffffffffffffdffffffffffffff7ffffffffffffd1fffffffffffffffffffffffffffffffffffffffffa3fffffffffffffffffffffffffffffffffffffffff47ffffffffffffffffffffffffffffffffffffffffe87ffdffffffffffffffffffffffffffffffffff7ffd0fffffffffffffffffff7ff7ffffffffffffffffffa1fffffff7fffffffffffffffffffffffffdfffffff43ffffffffffffffbffffffffffeffffffffffffffe8fffffffffffffffffffffffffffffffffffffffffd1fffffffffffffffffffffffffffffffffffffffffa1ffffffffffffbfffffffffffffffbffffffffffff47ffffffffffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffffffffffffffffffffd1fffffffffffffffffffffffffffffffffffffffffa1ffffffffffdfffffffffffffffffff7ffffffffff43fffffffffbffffffffffffffffffffefffffffffe87fffff7ffffffffffffffffffffffffffffdfffffd0fffdfffffffffffffffffffffffffffffffffdfffa1ffffffffffffffffdfffffff7ffffffffffffffff43ffffffffffffffffff7fff7fffffffffffffffffe8fffffffffffffffffffffffffffffffffffffffffd1fffffffffffffffffffffffffffffffffffffffffa3fffffffffffffffffffffffffffffffffffffffff47ffffffffffffffffffffffffffffffffffffffffe87ffffffffffffffefffffffffefffffffffffffffd1fffffffffffffffffffffffffffffffffffffffffa3fffffffffffffffffffffffffffffffffffffffff47ffffffffffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffffffffffffffffffffd0fffffffffffefffffffffffffffffbfffffffffffa3fffffffffffffffffffffffffffffffffffffffff43fffbffffffffffffffffffffffffffffffffefffe87ffffffff7ffffffffffffffffffffffdffffffffd1fffffffffffffffffffffffffffffffffffffffffa3fffffffffffffffffffffffffffffffffffffffff43fffffff7fffffffffffffffffffffffff7ffffffe8fffffffffffffffffffffffffffffffffffffffffd0ffffffffffffffffff7ffff7fffffffffffffffffa3fffffffffffffffffffffffffffffffffffffffff43fffffdffffffffffffffffffffffffffffdfffffe8fffffffffffffffffffffffffffffffffffffffffd1fffffffffffffffffffffffffffffffffffffffffa3fffffffffffffffffffffffffffffffffffffffff47ffffffffffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffffffffffffffffffffd1fffffffffffffffffffffffffffffffffffffffffa1fffeffffffffffffffffffffffffffffffffeffff47ffffffffffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffffffffffffffffffffd1fffffffffffffffffffffffffffffffffffffffffa1ffffffffffffffff7fffffffdffffffffffffffff47ffffffffffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffffffffffffffffffffd0fffffffffffffdfffffffffffffdfffffffffffffa1fffffffffeffffffffffffffffffffeffffffffff43fffffffffffffeffffffffffffbfffffffffffffe8fffffffffffffffffffffffffffffffffffffffffd0fffffffffff7ffffffffffffffffff7ffffffffffa3fffffffffffffffffffffffffffffffffffffffff43fffffffffffffffff7fffff7ffffffffffffffffe87ffffffffffff7ffffffffffffffdffffffffffffd1fffffffffffffffffffffffffffffffffffffffffa1ffff7fffffffffffffffffffffffffffffffdffff43fffffeffffffffffffffffffffffffffffbfffffe8fffffffffffffffffffffffffffffffffffffffffd0fffffffefffffffffffffffffffffffffbfffffffa1ffffffffffffffeffffffffffefffffffffffffff43ffffffffdffffffffffffffffffffffdffffffffe8fffffffffffffffffffffffffffffffffffffffffd0ffffffffffffffffffffaffffffffffffffffffffa3fffffffffffffffffffffffffffffffffffffffff47ffffffffffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffffffffffffffffffffd0fffffffffffffffffffefbfffffffffffffffffffa3fffffffffffffffffffffffffffffffffffffffff47ffffffffffffffffffffffffffffffffffffffffe87fffffffffffbffffffffffffffffbfffffffffffd1fffffffffffffffffffffffffffffffffffffffffa3fffffffffffffffffffffffffffffffffffffffff43ffff7fffffffffffffffffffffffffffffff7fffe8fffffffffffffffffffffffffffffffffffffffffd0fffffffffffffffffffbfefffffffffffffffffffa3fffffffffffffffffffffffffffffffffffffffff47ffffffffffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffffffffffffffffffffd0fffffffffffffffff7ffffff7ffffffffffffffffa1fffffffffffffffdfffffffff7fffffffffffffff47ffffffffffffffffffffffffffffffffffffffffe87fffffefffffffffffffffffffffffffffeffffffd0bfffffffffffffffffffffffffffffffffffffffe⟩

def block167 : Block := ⟨167,167,0x14b7ffffffffffffffffffffffffffffffffffffffff69ffffffffffffffffffffffffffffffffffffffffffd2effffffffffffffffffffffffffffffffffffffffba5ffffdffffffffffffffffffffffffffffffff7ffff4ffffffffffffffffffffffffffffffffffffffffffe97bfffffffffffffffffffffffffffffffffffffffbd2ffffffffffffbffffffffffffffffeffffffffffffa5fffffffffffffffff7ffffffdfffffffffffffffff4ffffffffffffffffffffffffffffffffffffffffffe97dfffffffffffffffffffffffffffffffffffffff7d2fffffffffffffffffff7fff7ffffffffffffffffffa5fffffffffffffffefffffffffeffffffffffffffff4ffffffffffffffffffffffffffffffffffffffffffe9ffffffffffffffffffffffffffffffffffffffffffd2fdffffffffffffffffffffffffffffffffffffffdfa7ffffffffffffffffffffffffffffffffffffffffff4bffffffbfffffffffffffffffffffffffffeffffffe9ffffffffffffffffffffffffffffffffffffffffffd3ffffffffffffffffffffffffffffffffffffffffffa7ffffffffffffffffffffffffffffffffffffffffff4bfbfffffffffffffffffffffffffffffffffffffefe9ffffffffffffffffffffffffffffffffffffffffffd2fffff7fffffffffffffffffffffffffffffff7ffffa7ffffffffffffffffffffffffffffffffffffffffff4ffffffffffffffffffffffffffffffffffffffffffe97fffffffffeffffffffffffffffffffeffffffffffd2ffffffffbffffffffffffffffffffffffeffffffffa5fefffffffffffffffffffffffffffffffffffffeff4bffffffffffffffffff7ffff7fffffffffffffffffe9ffffffffffffffffffffffffffffffffffffffffffd3ffffffffffffffffffffffffffffffffffffffffffa7ffffffffffffffffffffffffffffffffffffffffff4bfffffffffff7ffffffffffffffffff7ffffffffffe9ffffffffffffffffffffffffffffffffffffffffffd2fffffffffdffffffffffffffffffffffdfffffffffa5ff7ffffffffffffffffffffffffffffffffffffdff4bfffffffffffffdfffffffffffffdfffffffffffffe9ffffffffffffffffffffffffffffffffffffffffffd3ffffffffffffffffffffffffffffffffffffffffffa5ffffffffffffffffdffffffff7ffffffffffffffff4bffffffffffffffbfffffffffffeffffffffffffffe97ffffffffffffdfffffffffffffff7ffffffffffffd2fffffbffffffffffffffffffffffffffffffefffffa5ffffffefffffffffffffffffffffffffffefffffff4bff7ffffffffffffffffffffffffffffffffffff7fe9ffffffffffffffffffffffffffffffffffffffffffd3ffffffffffffffffffffffffffffffffffffffffffa7ffffffffffffffffffffffffffffffffffffffffff4ffffffffffffffffffffffffffffffffffffffffffe9ffffffffffffffffffffffffffffffffffffffffffd2ffffffffffffffffff7fffff7fffffffffffffffffa7ffffffffffffffffffffffffffffffffffffffffff4ffffffffffffffffffffffffffffffffffffffffffe97ffffffffffffffeffffffffffefffffffffffffffd2ffeffffffffffffffffffffffffffffffffffffbffa5ffffffffffffbffffffffffffffffbffffffffffff4ffffffffffffffffffffffffffffffffffffffffffe9ffffffffffffffffffffffffffffffffffffffffffd3ffffffffffffffffffffffffffffffffffffffffffa5ffffffffbffffffffffffffffffffffffbffffffff4ffffffffffffffffffffffffffffffffffffffffffe9ffffffffffffffffffffffffffffffffffffffffffd2ffffffffffffffffffffebffffffffffffffffffffa5fffffbffffffffffffffffffffffffffffffbfffff4ffffffffffffffffffffffffffffffffffffffffffe97ffbfffffffffffffffffffffffffffffffffffbffd2ffffffffffffffffffffbeffffffffffffffffffffa5ffffffffffdffffffffffffffffffff7ffffffffff4ffffffffffffffffffffffffffffffffffffffffffe9ffffffffffffffffffffffffffffffffffffffffffd3ffffffffffffffffffffffffffffffffffffffffffa5fffffff7ffffffffffffffffffffffffffdfffffff4bfffffffffbfffffffffffffffffffffefffffffffe9ffffffffffffffffffffffffffffffffffffffffffd2fffffffffffffffffffeffbfffffffffffffffffffa5ffffffffffffffff7ffffffffdffffffffffffffff4bfffffffffffffffff7ffffff7ffffffffffffffffe97ffdfffffffffffffffffffffffffffffffffff7ffd2fffffffffffeffffffffffffffffffbfffffffffffa7ffffffffffffffffffffffffffffffffffffffffff4ffffffffffffffffffffffffffffffffffffffffffe9ffffffffffffffffffffffffffffffffffffffffffd3ffffffffffffffffffffffffffffffffffffffffffa7ffffffffffffffffffffffffffffffffffffffffff4ffffffffffffffffffffffffffffffffffffffffffe97fffff7fffffffffffffffffffffffffffffdfffffd2fffffffffffffffffffbffefffffffffffffffffffa7ffffffffffffffffffffffffffffffffffffffffff4ffffffffffffffffffffffffffffffffffffffffffe9ffffffffffffffffffffffffffffffffffffffffffd2fffdffffffffffffffffffffffffffffffffffdfffa7ffffffffffffffffffffffffffffffffffffffffff4bfffffffffffffefffffffffffffbfffffffffffffe97ffffffff7fffffffffffffffffffffffdffffffffd2fffffffffffffdffffffffffffffdfffffffffffffa7ffffffffffffffffffffffffffffffffffffffffff4ffffffffffffffffffffffffffffffffffffffffffe9ffffffffffffffffffffffffffffffffffffffffffd3ffffffffffffffffffffffffffffffffffffffffffa5ffffffffffffffefffffffffffefffffffffffffff4bfffffff7ffffffffffffffffffffffffff7ffffffe9ffffffffffffffffffffffffffffffffffffffffffd2ffffffffffffffffffeffffbffffffffffffffffffa7ffffffffffffffffffffffffffffffffffffffffff4bfffbfffffffffffffffffffffffffffffffffefffe97ffffffffffff7fffffffffffffffdffffffffffffd2fffffffffffffffff7fffffff7ffffffffffffffffa7ffffffffffffffffffffffffffffffffffffffffff4bfffffdfffffffffffffffffffffffffffffdfffffe9ffffffffffffffffffffffffffffffffffffffffffd2fffffffffff7fffffffffffffffffff7ffffffffffa5fffffffffefffffffffffffffffffffeffffffffff4ffffffffffffffffffffffffffffffffffffffffffe9ffffffffffffffffffffffffffffffffffffffffffd3ffffffffffffffffffffffffffffffffffffffffffa5fffffffffffffffdffffffffff7fffffffffffffff4ffffffffffffffffffffffffffffffffffffffffffe9ffffffffffffffffffffffffffffffffffffffffffd3ffffffffffffffffffffffffffffffffffffffffffa5fffefffffffffffffffffffffffffffffffffeffff4ffffffffffffffffffffffffffffffffffffffffffe9ffffffffffffffffffffffffffffffffffffffffffd2ffffffffffffffffffbffffeffffffffffffffffffa7ffffffffffffffffffffffffffffffffffffffffff4ffffffffffffffffffffffffffffffffffffffffffe97fffffffffffbfffffffffffffffffbfffffffffffd3ffffffffffffffffffffffffffffffffffffffffffa7ffffffffffffffffffffffffffffffffffffffffff4bffffffffdfffffffffffffffffffffffdffffffffe9ffffffffffffffffffffffffffffffffffffffffffd2fffffffeffffffffffffffffffffffffffbfffffffa7ffffffffffffffffffffffffffffffffffffffffff4bfffffefffffffffffffffffffffffffffffbfffffe9ffffffffffffffffffffffffffffffffffffffffffd3ffffffffffffffffffffffffffffffffffffffffffa5ffff7ffffffffffffffffffffffffffffffffdffff4ffffffffffffffffffffffffffffffffffffffffffe9ffffffffffffffffffffffffffffffffffffffffffd3ffffffffffffffffffffffffffffffffffffffffffa7ffffffffffffffffffffffffffffffffffffffffff4bffffffffffffffff7ffffffff7fffffffffffffffe9ffffffffffffffffffffffffffffffffffffffffffd3ffffffffffffffffffffffffffffffffffffffffffa7ffffffffffffffffffffffffffffffffffffffffff4ffffffffffffffffffffffffffffffffffffffffffe9bffffffffffffffffffffbffffffffffffffffffffd2fffffffffffffffffeffffffbfffffffffffffffffa5ffffffffffffffffffffbbffffffffffffffffffff4bfffffffffffffbfffffffffffffefffffffffffffe97fffffffffffffeffffffffffffeffffffffffffffd3ffffffffffffffffffffffffffffffffffffffffffa5ffffffffff7ffffffffffffffffffffdffffffffff4bffff7ffffffffffffffffffffffffffffffff7fffe97fffffffffffffffffffbfbfffffffffffffffffffd2fffffffffffbffffffffffffffffffefffffffffffa7ffffffffffffffffffffffffffffffffffffffffff4bffffffffffffdfffffffffffffffdffffffffffffe97fffffeffffffffffffffffffffffffffffeffffffd3ffffffffffffffffffffffffffffffffffffffffffa5fffffffffffffff7ffffffffffdfffffffffffffff4ffffffffffffffffffffffffffffffffffffffffffe97fffffffbfffffffffffffffffffffffffbfffffffd3ffffffffffffffffffffffffffffffffffffffffffa5fffffffffffffffffffbffbfffffffffffffffffff4bffffffffefffffffffffffffffffffffbffffffffe9ffffffffffffffffffffffffffffffffffffffffffd2bffffffffffffffffffffffffffffffffffffffffe⟩

def block173 : Block := ⟨173,173,0x1577fffffffffffffffffffffffffffffffffffffffffdadfffffffffffffffffffffffffffffffffffffffffffd5efffffffffffffffffffffffffffffffffffffffffeeaffffffffffffffffdffffffffffdffffffffffffffff57ffffffbfffffffffffffffffffffffffffffbffffffabefffffffffffffffffffffffffffffffffffffffffbd5ffffffffffffffffffefffffeffffffffffffffffffeb7fffffffffffffffffffffffffffffffffffffffffff57fffffffeffffffffffffffffffffffffffeffffffffabf7ffffffffffffffffffffffffffffffffffffffff7d5fffffffffdffffffffffffffffffffffff7ffffffffeb7fffffffffffffffffffffffffffffffffffffffffff5bfffffffffffffffffffffffffffffffffffffffffffabffffffffffffbfffffffffffffffffeffffffffffffd5fdffffffffffffffffffffffffffffffffffffffff7eb7fffffffffffffffffffffffffffffffffffffffffff57ffffdfffffffffffffffffffffffffffffffff7ffffadfffffffffffffffffffffffffffffffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeb7fffffffffffffffffffffffffffffffffffffffffff57fbfffffffffffffffffffffffffffffffffffffffbfabfffffffffffffffffffffafffffffffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeb7fffffffffffffffffffffffffffffffffffffffffff5bfffffffffffffffffffffffffffffffffffffffffffabffffffffffffffffffffefbffffffffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeaffbffffffffffffffffffffffffffffffffffffffeff57ffffffffffffffffdfffffffff7ffffffffffffffffadfffffffffffffffffffffffffffffffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeafffffffbffffffffffffffffffffffffffffefffffff57fffffffffffffffffeffffffeffffffffffffffffffabffffffffffffffffffffbfeffffffffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeaffdffffffffffffffffffffffffffffffffffffffdff57ffffeffffffffffffffffffffffffffffffffefffffabffffffffffdfffffffffffffffffffffdffffffffffd5ffffffffffffffbffffffffffffffbfffffffffffffeafffffffffffffffbffffffffffffefffffffffffffff5bfffffffffffffffffffffffffffffffffffffffffffabffffffffbfffffffffffffffffffffffffeffffffffd5fffffffffffefffffffffffffffffffefffffffffffeb7fffffffffffffffffffffffffffffffffffffffffff57ff7fffffffffffffffffffffffffffffffffffffdffabfffffffffffffffffffefffbfffffffffffffffffffd5fffffffffffffdffffffffffffffff7ffffffffffffeb7fffffffffffffffffffffffffffffffffffffffffff57fffffffffbfffffffffffffffffffffffbfffffffffabfffffffffffffffdfffffffffffdfffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeb7fffffffffffffffffffffffffffffffffffffffffff5bfffffffffffffffffffffffffffffffffffffffffffadfffffffffffffffffffffffffffffffffffffffffffd5ffefffffffffffffffffffffffffffffffffffffeffeb7fffffffffffffffffffffffffffffffffffffffffff5bfffffffffffffffffffffffffffffffffffffffffffabfffffbfffffffffffffffffffffffffffffffefffffd6fffffffffffffffffffffffffffffffffffffffffffeafffffffdffffffffffffffffffffffffffffdfffffff5bfffffffffffffffffffffffffffffffffffffffffffabfffffffffffffffffffbfffefffffffffffffffffffd5fffffffffffffffffefffffffefffffffffffffffffeafffffffffffff7fffffffffffffffff7ffffffffffff5bfffffffffffffffffffffffffffffffffffffffffffabffefffffffffffffffffffffffffffffffffffffbffd6fffffffffffffffffffffffffffffffffffffffffffeb7fffffffffffffffffffffffffffffffffffffffffff57ffffffffffffffff7fffffffffdffffffffffffffffadfffffffffffffffffffffffffffffffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeb7fffffffffffffffffffffffffffffffffffffffffff5bfffffffffffffffffffffffffffffffffffffffffffadfffffffffffffffffffffffffffffffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeafffffffff7fffffffffffffffffffffffff7ffffffff5bfffffffffffffffffffffffffffffffffffffffffffabfff7ffffffffffffffffffffffffffffffffffff7ffd6fffffffffffffffffffffffffffffffffffffffffffeaffffff7fffffffffffffffffffffffffffffff7fffff57ffffffffffdfffffffffffffffffffff7ffffffffffabffffffffffffffffffefffffbffffffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeb7fffffffffffffffffffffffffffffffffffffffffff5bfffffffffffffffffffffffffffffffffffffffffffadfffffffffffffffffffffffffffffffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeaffffffffffbffffffffffffffffffffffeffffffffff57fffffff7fffffffffffffffffffffffffffdfffffffabfffffffffffefffffffffffffffffffbfffffffffffd5fffdffffffffffffffffffffffffffffffffffff7ffeb7fffffffffffffffffffffffffffffffffffffffffff5bfffffffffffffffffffffffffffffffffffffffffffadfffffffffffffffffffffffffffffffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeaffffffffffffffeffffffffffffffbffffffffffffff57ffffffffffffffffeffffffffefffffffffffffffffadfffffffffffffffffffffffffffffffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeafffffffffffffffdffffffffffffdfffffffffffffff57fffffffffffffbfffffffffffffffbfffffffffffffadfffffffffffffffffffffffffffffffffffffffffffd5ffffff7ffffffffffffffffffffffffffffffdfffffeb7fffffffffffffffffffffffffffffffffffffffffff57fffbfffffffffffffffffffffffffffffffffffbfffabffffffffffffffffffbfffffeffffffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeb3fffffffffffffffffffff7fffffffffffffffffffff5bfffffffffffffffffffffffffffffffffffffffffffabfffffffffffffffffffff77ffffffffffffffffffffd5fffffffff7ffffffffffffffffffffffffdffffffffeb7fffffffffffffffffffffffffffffffffffffffffff57fffffffffffffffdfffffffffff7fffffffffffffffadfffffffffffffffffffffffffffffffffffffffffffd5fffffffffffff7ffffffffffffffffdffffffffffffeafffffffffffffffffffff7f7ffffffffffffffffffff5bfffffffffffffffffffffffffffffffffffffffffffadfffffffffffffffffffffffffffffffffffffffffffd5fffffffefffffffffffffffffffffffffffefffffffeaffffbffffffffffffffffffffffffffffffffffeffff5bfffffffffffffffffffffffffffffffffffffffffffadfffffffffffffffffffffffffffffffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeb7fffffffffffffffffffffffffffffffffffffffffff57ffffffffffeffffffffffffffffffffefffffffffffabffffffffffffffffffff7ff7fffffffffffffffffffd5ffffffbffffffffffffffffffffffffffffffbfffffeaffffffffffdffffffffffffffffffffffdffffffffff5bfffffffffffffffffffffffffffffffffffffffffffadfffffffffffffffffffffffffffffffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeb7fffffffffffffffffffffffffffffffffffffffffff5bfffffffffffffffffffffffffffffffffffffffffffabfffffffffffffffffefffffffbfffffffffffffffffd5ffffffffffffffffefffffffffeffffffffffffffffeaffffdffffffffffffffffffffffffffffffffffdffff5bfffffffffffffffffffffffffffffffffffffffffffabffffffffffff7ffffffffffffffffff7fffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeaffffffffffffffffffff7fff7fffffffffffffffffff5bfffffffffffffffffffffffffffffffffffffffffffadfffffffffffffffffffffffffffffffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeb7fffffffffffffffffffffffffffffffffffffffffff5bfffffffffffffffffffffffffffffffffffffffffffadfffffffffffffffffffffffffffffffffffffffffffd5fffffffffbffffffffffffffffffffffffbffffffffeb7fffffffffffffffffffffffffffffffffffffffffff5bfffffffffffffffffffffffffffffffffffffffffffabfffffffefffffffffffffffffffffffffffbfffffffd6fffffffffffffffffffffffffffffffffffffffffffeaffffffeffffffffffffffffffffffffffffffbffffff57ffff7fffffffffffffffffffffffffffffffffdffffabffffffffffffffdfffffffffffffdffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeaffffffffffffffbffffffffffffffeffffffffffffff5bfffffffffffffffffffffffffffffffffffffffffffabfffffffffffffffffff7ffff7ffffffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeb7fffffffffffffffffffffffffffffffffffffffffff57fffffffffffffff7fffffffffffdfffffffffffffffadfffffffffffffffffffffffffffffffffffffffffffd6fffffffffffffffffffffffffffffffffffffffffffeb7fffffffffffffffffffffffffffffffffffffffffff5bfffffffffffffffffffffffffffffffffffffffffffabfffffffffffffffffbfffffffefffffffffffffffffd5fffffffffffffbffffffffffffffffbffffffffffffeb7fffffffffffffffffffffffffffffffffffffffffff57ffffffffff7fffffffffffffffffffffdffffffffffabfffffffffffbfffffffffffffffffffefffffffffffd5ffffefffffffffffffffffffffffffffffffffeffffeb7fffffffffffffffffffffffffffffffffffffffffff56ffffffffffffffffffffffffffffffffffffffffffe⟩

def block179 : Block := ⟨179,179,0x1637fffffffffffffffffffffffffffffffffffffffffff6c7ffffffffffffffffffff7ffdffffffffffffffffffffd8efffffffffffffffffffffffffffffffffffffffffffbb3fffffffffffffffffffffffffffffffffffffffffffff67ffffffffffffffffffffffffffffffffffffffffffffec7bffffffffffffffffffffffffffffffffffffffffffbd8fffffffffffefffffffffffffffffffffbfffffffffffb1ffffffffffdfffffffffffffffffffffff7ffffffffff67ffffffffffffffffffffffffffffffffffffffffffffec7dffffffffffffffffffffffffffffffffffffffffff7d8fffff7ffffffffffffffffffffffffffffffffff7ffffb3fffffffffffffffffffffffffffffffffffffffffffff67ffffffffffffffffffffffffffffffffffffffffffffecfffffffffffffffffffffffffffffffffffffffffffffd8fdfffffffffffffffffffffffffffffffffffffffffdfb1ffffffffffffffffffbfffffffbffffffffffffffffff67ffffffffffffffffffffffffffffffffffffffffffffec7fffffffffffffffffffdffff7fffffffffffffffffffd8fffffffffffffffffbfffffffffefffffffffffffffffb1ffffffeffffffffffffffffffffffffffffffefffffff63fbffffffffffffffffffffffffffffffffffffffffefec7ffffffffffff7ffffffffffffffffffdffffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb1ffffffffbfffffffffffffffffffffffffffbffffffff63fffffffffbffffffffffffffffffffffffefffffffffecfffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb1feffffffffffffffffffffffffffffffffffffffffeff67ffffffffffffffffffffffffffffffffffffffffffffecfffffffffffffffffffffffffffffffffffffffffffffd8fffffbfffffffffffffffffffffffffffffffffefffffb3fffffffffffffffffffffffffffffffffffffffffffff67ffffffffffffffffffffffffffffffffffffffffffffecfffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb1ff7fffffffffffffffffffffffffffffffffffffffdff67ffffffffffffffffffffffffffffffffffffffffffffec7fffffffffffffffffff7ffffdfffffffffffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb1fffffffffffffff7fffffffffffffdfffffffffffffff67ffffffffffffffffffffffffffffffffffffffffffffec7fffffffffffffefffffffffffffffeffffffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff63ff7fffffffffffffffffffffffffffffffffffffff7fecfffffffffffffffffffffffffffffffffffffffffffffd8ffffffffffffffff7ffffffffffff7fffffffffffffffb1fffffff7fffffffffffffffffffffffffffffdfffffff67ffffffffffffffffffffffffffffffffffffffffffffec7fffffffffffffffffbffffffffbfffffffffffffffffd8fffffffffff7ffffffffffffffffffffff7ffffffffffb1fffffbfffffffffffffffffffffffffffffffffbfffff63fffffffffffffbffffffffffffffffefffffffffffffec7fffffffffffbffffffffffffffffffffbfffffffffffd8ffefffffffffffffffffffffffffffffffffffffffbffb3fffffffffffffffffffffffffffffffffffffffffffff67ffffffffffffffffffffffffffffffffffffffffffffec7ffffffff7ffffffffffffffffffffffffffdffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff67ffffffffffffffffffffffffffffffffffffffffffffec7ffffffffffffffffffdffffff7ffffffffffffffffffd8ffffffffffffffffefffffffffffbffffffffffffffffb1fffffffffeffffffffffffffffffffffffeffffffffff67ffffffffffffffffffffffffffffffffffffffffffffec7ffbffffffffffffffffffffffffffffffffffffffbffd97fffffffffffffffffffffdffffffffffffffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff63fffffffffffffffffffffddfffffffffffffffffffffecfffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff63ffffffffffffdffffffffffffffffffdffffffffffffec7fffff7ffffffffffffffffffffffffffffffffdfffffd8fffffffffffffffffffffdfdfffffffffffffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff63fffffff7fffffffffffffffffffffffffffff7ffffffec7ffdffffffffffffffffffffffffffffffffffffff7ffd9fffffffffffffffffffffffffffffffffffffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff67ffffffffffffffffffffffffffffffffffffffffffffecfffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff63ffffffffffffffffffffdffdffffffffffffffffffffecfffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb1fffffffffffffffffbfffffffffbfffffffffffffffff67ffffffffffffffffffffffffffffffffffffffffffffec7ffffffffffffffffff7ffffffdffffffffffffffffffd8fffdfffffffffffffffffffffffffffffffffffffdfffb3fffffffffffffffffffffffffffffffffffffffffffff63ffffffffdffffffffffffffffffffffffffdffffffffecfffffffffffffffffffffffffffffffffffffffffffffd8fffffffffffbfffffffffffffffffffffefffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff63fffffdffffffffffffffffffffffffffffffffdfffffecfffffffffffffffffffffffffffffffffffffffffffffd8ffffffffffffffffffffdfffdffffffffffffffffffffb1ffffffffffffffdfffffffffffffff7ffffffffffffff63fffffffffffffff7fffffffffffff7ffffffffffffffec7fffffffffffdffffffffffffffffffff7fffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb1ffffffffff7fffffffffffffffffffffffdffffffffff63fffbffffffffffffffffffffffffffffffffffffefffecfffffffffffffffffffffffffffffffffffffffffffffd8fffffffefffffffffffffffffffffffffffffbfffffffb1fffffffffffffeffffffffffffffffeffffffffffffff67ffffffffffffffffffffffffffffffffffffffffffffecfffffffffffffffffffffffffffffffffffffffffffffd8ffffffffffffffffbfffffffffffeffffffffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff67ffffffffffffffffffffffffffffffffffffffffffffecfffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff63fffffffffffffffffffdffffdfffffffffffffffffffecfffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb1fffeffffffffffffffffffffffffffffffffffffeffff63fffffeffffffffffffffffffffffffffffffffbfffffec7fffffffffffffffffdffffffff7fffffffffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff63ffffffffffffeffffffffffffffffffbffffffffffffecfffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff63ffffffffeffffffffffffffffffffffffffbffffffffec7ffffffffffffffffbffffffffffbffffffffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff67ffffffffffffffffffffffffffffffffffffffffffffecfffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb1ffff7fffffffffffffffffffffffffffffffffffdffff67ffffffffffffffffffffffffffffffffffffffffffffec7fffffffbffffffffffffffffffffffffffffbfffffffd8fffffffffffffffffffdfffffdfffffffffffffffffffb1fffffffffffbfffffffffffffffffffffbfffffffffff67ffffffffffffffffffffffffffffffffffffffffffffecfffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff63ffffffffff7fffffffffffffffffffffff7fffffffffec7fffffefffffffffffffffffffffffffffffffeffffffd9fffffffffffffffffffffffffffffffffffffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff67ffffffffffffffffffffffffffffffffffffffffffffecfffffffffffffffffffffffffffffffffffffffffffffd8ffffffffffffdfffffffffffffffffffdffffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff63ffff7fffffffffffffffffffffffffffffffffff7fffecfffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff63fffffffffffffffffffffebfffffffffffffffffffffec7fffffffffffffffff7ffffffffdfffffffffffffffffd8fffffffffffffff7ffffffffffffff7ffffffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff63fffffffffffffffffffffbefffffffffffffffffffffecfffffffffffffffffffffffffffffffffffffffffffffd8fffffffffffffffefffffffffffffbfffffffffffffffb1ffffffffffffff7fffffffffffffffdffffffffffffff63ffffffffffffffffffdffffffdffffffffffffffffffec7ffffffffefffffffffffffffffffffffffefffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb3fffffffffffffffffffffffffffffffffffffffffffff63ffffffffffffffffffffeffbffffffffffffffffffffec7fffffffdffffffffffffffffffffffffffff7fffffffd8ffffefffffffffffffffffffffffffffffffffffbffffb1ffffffdfffffffffffffffffffffffffffffff7ffffff67ffffffffffffffffffffffffffffffffffffffffffffecfffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffb1ffffffffffffffffbfffffffffffbffffffffffffffff67ffffffffffffffffffffffffffffffffffffffffffffec7ffffffffffffefffffffffffffffffefffffffffffffd8bfffffffffffffffffffffffffffffffffffffffffffe⟩

def block181 : Block := ⟨181,181,0x1677fffffffffffffffffffffffffffffffffffffffffffdb5fffffffffffffffffffffffffffffffffffffffffffffd9efffffffffffffffffffffffffffffffffffffffffffeecffffffffffffffffffff7fffff7fffffffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb3efffffffffffffffffffffffffffffffffffffffffffbdafffffffffffffffffffffffffffffffffffffffffffffecfffffffffffff7fffffffffffffffffff7ffffffffffff67ffffdfffffffffffffffffffffffffffffffffff7ffffb3f7ffffffffffffffffffffffffffffffffffffffffff7dafffffffffffffffffffffffffffffffffffffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffd9fdffffffffffffffffffffffffffffffffffffffffff7ecfffffffbffffffffffffffffffffffffffffffefffffff67fffffffffbfffffffffffffffffffffffffbfffffffffb3ffffffffbfffffffffffffffffffffffffffeffffffffdafffffffffffffffffffffffffffffffffffffffffffffecfffffffffffffffdffffffffffffffdfffffffffffffff67fbfffffffffffffffffffffffffffffffffffffffffbfb3fffffffffffffffffefffffffffbfffffffffffffffffd9ffffffffffffffffffffffd7fffffffffffffffffffffecffffffffffffffeffffffffffffffffbffffffffffffff67fffffffffffffffdfffffffffffff7fffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffd9ffffffffffffffffffffff7dfffffffffffffffffffffecffbffffffffffffffffffffffffffffffffffffffffeff67ffffeffffffffffffffffffffffffffffffffffefffffb3fffffffffffffffffff7ffffff7ffffffffffffffffffdafffffffffffffffffffffffffffffffffffffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffffffffffffdff7ffffffffffffffffffffecffdffffffffffffffffffffffffffffffffffffffffdff67fffffffffffffbfffffffffffffffffbfffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffd9ffffffffffffffffefffffffffffeffffffffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff67ffffffffffdfffffffffffffffffffffff7ffffffffffb3fffffffffffefffffffffffffffffffffbfffffffffffdafffffffffffffffffffffffffffffffffffffffffffffecfffffffdffffffffffffffffffffffffffffffdfffffff67ff7fffffffffffffffffffffffffffffffffffffffdffb5fffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffffffffffff7ffdffffffffffffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb3fffffbfffffffffffffffffffffffffffffffffefffffdafffffffffffffffffffffffffffffffffffffffffffffecfffffffff7fffffffffffffffffffffffffff7ffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffd9ffefffffffffffffffffffffffffffffffffffffffeffecffffffffffbffffffffffffffffffffffffeffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffff7ffffffffffffffffffdffffffffffffecfffffffffffffffffff7fffffff7ffffffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb3fffffffffffffffffbfffffffffefffffffffffffffffd9ffffffffffffffffffffdffff7fffffffffffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb3ffefffffffffffffffffffffffffffffffffffffffbffdafffffffffffffffffffffffffffffffffffffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffdafffffffffffffffffffffffffffffffffffffffffffffecffffff7fffffffffffffffffffffffffffffffff7fffff67fffffff7fffffffffffffffffffffffffffffdfffffffb5fffffffffffffffffffffffffffffffffffffffffffffdafffffffffffffffffffffffffffffffffffffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb3fff7ffffffffffffffffffffffffffffffffffffff7ffdafffffffffffffffffffffffffffffffffffffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff67fffffffffffffff7fffffffffffffdfffffffffffffffb3ffffffffffffffdfffffffffffffffdffffffffffffffd9ffffffffffffffffffff7ffffdfffffffffffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff67ffffffffffeffffffffffffffffffffffefffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffd9fffffffff7ffffffffffffffffffffffffffdffffffffed7fffffffffffffffffffffffffffffffffffffffffffff67fffffffffffffffeffffffffffffeffffffffffffffffb3ffffffffffff7ffffffffffffffffffff7fffffffffffd9fffdffffffffffffffffffffffffffffffffffffff7ffecffffffffffffffbffffffffffffffffeffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb3ffffffffffffffffff7ffffffff7fffffffffffffffffd9ffffff7ffffffffffffffffffffffffffffffffdfffffecffffffffffdffffffffffffffffffffffffdffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffdafffffffffffffffffffffffffffffffffffffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffd9fffffffefffffffffffffffffffffffffffffefffffffed7fffffffffffffffffffffffffffffffffffffffffffff67fffbfffffffffffffffffffffffffffffffffffffbfffb3ffffffffffffffffefffffffffffbffffffffffffffffd9fffffffffffffffffffdffffff7ffffffffffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffffbffffffffffffffffffbffffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff69ffffffffffffffffffffffbffffffffffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffd9ffffffffffffffffffffffbbfffffffffffffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffd9ffffffbffffffffffffffffffffffffffffffffbfffffecffffbffffffffffffffffffffffffffffffffffffeffff67fffffffffffffffffffffbfbfffffffffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffd9fffffffffbffffffffffffffffffffffffffbffffffffed7fffffffffffffffffffffffffffffffffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffdafffffffffffffffffffffffffffffffffffffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb3fffffffffffbfffffffffffffffffffffefffffffffffd9fffffffffffffffffffffbffbffffffffffffffffffffecffffffffffffffffff7fffffffff7fffffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb3fffffffefffffffffffffffffffffffffffffbfffffffd9fffffffffffffffffff7ffffffdffffffffffffffffffecffffdffffffffffffffffffffffffffffffffffffdffff67ffffffffff7fffffffffffffffffffffffdffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffd9ffffffffffffdffffffffffffffffffff7fffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff67ffffffffffffffdfffffffffffffff7ffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffffffefffffffffffffefffffffffffffffecffffffeffffffffffffffffffffffffffffffffbffffff67ffffffffffffffffffffbfffbffffffffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffdafffffffffffffffffffffffffffffffffffffffffffffecffffffffffffffdffffffffffffffffdffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffdafffffffffffffffffffffffffffffffffffffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff67ffff7fffffffffffffffffffffffffffffffffffdffffb3ffffffffffffffffbfffffffffffeffffffffffffffffdafffffffffffffffffffffffffffffffffffffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffdafffffffffffffffffffffffffffffffffffffffffffffecfffffffffeffffffffffffffffffffffffffbfffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffd9ffffffffffffffffffffbffffbfffffffffffffffffffecfffffffffffffeffffffffffffffffffbfffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb3ffffffff7ffffffffffffffffffffffffffff7fffffffd9ffffffffffffffffffdffffffff7fffffffffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb3ffffffdfffffffffffffffffffffffffffffffdffffffd9ffffefffffffffffffffffffffffffffffffffffeffffed7fffffffffffffffffffffffffffffffffffffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb3fffffffffffffffff7ffffffffff7ffffffffffffffffdafffffffffffffffffffffffffffffffffffffffffffffecffffffffffff7fffffffffffffffffffff7fffffffffff6bfffffffffffffffffffffffffffffffffffffffffffffb5fffffffffffffffffffffffffffffffffffffffffffffd9ffffffffffefffffffffffffffffffffffeffffffffffed7fffffffffffffffffffffffffffffffffffffffffffff66ffffffffffffffffffffffffffffffffffffffffffffe⟩

def blocks : List Block :=
  [block2,block3,block5,block7,block11,block13,block17,block19,
   block23,block29,block31,block37,block41,block43,block47,block53,
   block59,block61,block67,block71,block73,block79,block83,block89,
   block97,block101,block103,block107,block109,block113,block127,block131,
   block137,block139,block149,block151,block157,block163,block167,block173,
   block179,block181]

def shape : List Block → Bool
  | [] => true
  | b::bs => decide b.p.Prime && (b.d == if b.p = 2 then 4 else b.p) &&
    (b.d.gcd (width bs) == 1) && shape bs

lemma certify {bs : List Block} (h : shape bs = true) (u : bs.all checkBlock = true) :
    proper bs := by
  induction bs with
  | nil => exact True.intro
  | cons b bs ih =>
    simp only [shape, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [List.all_cons, Bool.and_eq_true] at u
    exact ⟨⟨h.1.1.1, h.1.1.2, u.1⟩, h.1.2, ih h.2 u.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma complete : ∀ p : Fin 183, p.val.Prime → p.val ∈ blocks.map Block.p := by
  decide +kernel

theorem splice {xs ys : List Block} (h : xs.all checkBlock = true)
    (g : ys.all checkBlock = true) : (xs ++ ys).all checkBlock = true := by
  rw [List.all_append, h, g]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
private theorem table0 : [block2, block3, block5, block7, block11, block13, block17].all checkBlock = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
private theorem table7 : [block19, block23, block29, block31, block37, block41, block43].all checkBlock = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
private theorem table14 : [block47, block53, block59, block61, block67, block71, block73].all checkBlock = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
private theorem table21 : [block79, block83, block89, block97, block101, block103, block107].all checkBlock = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
private theorem table28 : [block109, block113, block127, block131, block137, block139, block149].all checkBlock = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
private theorem table35 : [block151, block157, block163, block167, block173, block179, block181].all checkBlock = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma blocks_ok : proper blocks := by
  apply certify
  · decide +kernel
  · exact (splice (splice table0 (splice table7 table14)) (splice table21 (splice table28 table35)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
private theorem band16735 : Band blocks 16735 18783 := by
  have b16735 := run_ok blocks 16735 128 (by decide +kernel)
  have b16863 := run_ok blocks 16863 128 (by decide +kernel)
  have b16991 := run_ok blocks 16991 128 (by decide +kernel)
  have b17119 := run_ok blocks 17119 128 (by decide +kernel)
  have b17247 := run_ok blocks 17247 128 (by decide +kernel)
  have b17375 := run_ok blocks 17375 128 (by decide +kernel)
  have b17503 := run_ok blocks 17503 128 (by decide +kernel)
  have b17631 := run_ok blocks 17631 128 (by decide +kernel)
  have b17759 := run_ok blocks 17759 128 (by decide +kernel)
  have b17887 := run_ok blocks 17887 128 (by decide +kernel)
  have b18015 := run_ok blocks 18015 128 (by decide +kernel)
  have b18143 := run_ok blocks 18143 128 (by decide +kernel)
  have b18271 := run_ok blocks 18271 128 (by decide +kernel)
  have b18399 := run_ok blocks 18399 128 (by decide +kernel)
  have b18527 := run_ok blocks 18527 128 (by decide +kernel)
  have b18655 := run_ok blocks 18655 128 (by decide +kernel)
  exact (merge (merge (merge (merge b16735 b16863) (merge b16991 b17119)) (merge (merge b17247 b17375) (merge b17503 b17631))) (merge (merge (merge b17759 b17887) (merge b18015 b18143)) (merge (merge b18271 b18399) (merge b18527 b18655))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
private theorem band18783 : Band blocks 18783 20831 := by
  have b18783 := run_ok blocks 18783 128 (by decide +kernel)
  have b18911 := run_ok blocks 18911 128 (by decide +kernel)
  have b19039 := run_ok blocks 19039 128 (by decide +kernel)
  have b19167 := run_ok blocks 19167 128 (by decide +kernel)
  have b19295 := run_ok blocks 19295 128 (by decide +kernel)
  have b19423 := run_ok blocks 19423 128 (by decide +kernel)
  have b19551 := run_ok blocks 19551 128 (by decide +kernel)
  have b19679 := run_ok blocks 19679 128 (by decide +kernel)
  have b19807 := run_ok blocks 19807 128 (by decide +kernel)
  have b19935 := run_ok blocks 19935 128 (by decide +kernel)
  have b20063 := run_ok blocks 20063 128 (by decide +kernel)
  have b20191 := run_ok blocks 20191 128 (by decide +kernel)
  have b20319 := run_ok blocks 20319 128 (by decide +kernel)
  have b20447 := run_ok blocks 20447 128 (by decide +kernel)
  have b20575 := run_ok blocks 20575 128 (by decide +kernel)
  have b20703 := run_ok blocks 20703 128 (by decide +kernel)
  exact (merge (merge (merge (merge b18783 b18911) (merge b19039 b19167)) (merge (merge b19295 b19423) (merge b19551 b19679))) (merge (merge (merge b19807 b19935) (merge b20063 b20191)) (merge (merge b20319 b20447) (merge b20575 b20703))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
private theorem band20831 : Band blocks 20831 22879 := by
  have b20831 := run_ok blocks 20831 128 (by decide +kernel)
  have b20959 := run_ok blocks 20959 128 (by decide +kernel)
  have b21087 := run_ok blocks 21087 128 (by decide +kernel)
  have b21215 := run_ok blocks 21215 128 (by decide +kernel)
  have b21343 := run_ok blocks 21343 128 (by decide +kernel)
  have b21471 := run_ok blocks 21471 128 (by decide +kernel)
  have b21599 := run_ok blocks 21599 128 (by decide +kernel)
  have b21727 := run_ok blocks 21727 128 (by decide +kernel)
  have b21855 := run_ok blocks 21855 128 (by decide +kernel)
  have b21983 := run_ok blocks 21983 128 (by decide +kernel)
  have b22111 := run_ok blocks 22111 128 (by decide +kernel)
  have b22239 := run_ok blocks 22239 128 (by decide +kernel)
  have b22367 := run_ok blocks 22367 128 (by decide +kernel)
  have b22495 := run_ok blocks 22495 128 (by decide +kernel)
  have b22623 := run_ok blocks 22623 128 (by decide +kernel)
  have b22751 := run_ok blocks 22751 128 (by decide +kernel)
  exact (merge (merge (merge (merge b20831 b20959) (merge b21087 b21215)) (merge (merge b21343 b21471) (merge b21599 b21727))) (merge (merge (merge b21855 b21983) (merge b22111 b22239)) (merge (merge b22367 b22495) (merge b22623 b22751))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
private theorem band22879 : Band blocks 22879 24927 := by
  have b22879 := run_ok blocks 22879 128 (by decide +kernel)
  have b23007 := run_ok blocks 23007 128 (by decide +kernel)
  have b23135 := run_ok blocks 23135 128 (by decide +kernel)
  have b23263 := run_ok blocks 23263 128 (by decide +kernel)
  have b23391 := run_ok blocks 23391 128 (by decide +kernel)
  have b23519 := run_ok blocks 23519 128 (by decide +kernel)
  have b23647 := run_ok blocks 23647 128 (by decide +kernel)
  have b23775 := run_ok blocks 23775 128 (by decide +kernel)
  have b23903 := run_ok blocks 23903 128 (by decide +kernel)
  have b24031 := run_ok blocks 24031 128 (by decide +kernel)
  have b24159 := run_ok blocks 24159 128 (by decide +kernel)
  have b24287 := run_ok blocks 24287 128 (by decide +kernel)
  have b24415 := run_ok blocks 24415 128 (by decide +kernel)
  have b24543 := run_ok blocks 24543 128 (by decide +kernel)
  have b24671 := run_ok blocks 24671 128 (by decide +kernel)
  have b24799 := run_ok blocks 24799 128 (by decide +kernel)
  exact (merge (merge (merge (merge b22879 b23007) (merge b23135 b23263)) (merge (merge b23391 b23519) (merge b23647 b23775))) (merge (merge (merge b23903 b24031) (merge b24159 b24287)) (merge (merge b24415 b24543) (merge b24671 b24799))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
private theorem band24927 : Band blocks 24927 26975 := by
  have b24927 := run_ok blocks 24927 128 (by decide +kernel)
  have b25055 := run_ok blocks 25055 128 (by decide +kernel)
  have b25183 := run_ok blocks 25183 128 (by decide +kernel)
  have b25311 := run_ok blocks 25311 128 (by decide +kernel)
  have b25439 := run_ok blocks 25439 128 (by decide +kernel)
  have b25567 := run_ok blocks 25567 128 (by decide +kernel)
  have b25695 := run_ok blocks 25695 128 (by decide +kernel)
  have b25823 := run_ok blocks 25823 128 (by decide +kernel)
  have b25951 := run_ok blocks 25951 128 (by decide +kernel)
  have b26079 := run_ok blocks 26079 128 (by decide +kernel)
  have b26207 := run_ok blocks 26207 128 (by decide +kernel)
  have b26335 := run_ok blocks 26335 128 (by decide +kernel)
  have b26463 := run_ok blocks 26463 128 (by decide +kernel)
  have b26591 := run_ok blocks 26591 128 (by decide +kernel)
  have b26719 := run_ok blocks 26719 128 (by decide +kernel)
  have b26847 := run_ok blocks 26847 128 (by decide +kernel)
  exact (merge (merge (merge (merge b24927 b25055) (merge b25183 b25311)) (merge (merge b25439 b25567) (merge b25695 b25823))) (merge (merge (merge b25951 b26079) (merge b26207 b26335)) (merge (merge b26463 b26591) (merge b26719 b26847))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
private theorem band26975 : Band blocks 26975 29023 := by
  have b26975 := run_ok blocks 26975 128 (by decide +kernel)
  have b27103 := run_ok blocks 27103 128 (by decide +kernel)
  have b27231 := run_ok blocks 27231 128 (by decide +kernel)
  have b27359 := run_ok blocks 27359 128 (by decide +kernel)
  have b27487 := run_ok blocks 27487 128 (by decide +kernel)
  have b27615 := run_ok blocks 27615 128 (by decide +kernel)
  have b27743 := run_ok blocks 27743 128 (by decide +kernel)
  have b27871 := run_ok blocks 27871 128 (by decide +kernel)
  have b27999 := run_ok blocks 27999 128 (by decide +kernel)
  have b28127 := run_ok blocks 28127 128 (by decide +kernel)
  have b28255 := run_ok blocks 28255 128 (by decide +kernel)
  have b28383 := run_ok blocks 28383 128 (by decide +kernel)
  have b28511 := run_ok blocks 28511 128 (by decide +kernel)
  have b28639 := run_ok blocks 28639 128 (by decide +kernel)
  have b28767 := run_ok blocks 28767 128 (by decide +kernel)
  have b28895 := run_ok blocks 28895 128 (by decide +kernel)
  exact (merge (merge (merge (merge b26975 b27103) (merge b27231 b27359)) (merge (merge b27487 b27615) (merge b27743 b27871))) (merge (merge (merge b27999 b28127) (merge b28255 b28383)) (merge (merge b28511 b28639) (merge b28767 b28895))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
private theorem band29023 : Band blocks 29023 31071 := by
  have b29023 := run_ok blocks 29023 128 (by decide +kernel)
  have b29151 := run_ok blocks 29151 128 (by decide +kernel)
  have b29279 := run_ok blocks 29279 128 (by decide +kernel)
  have b29407 := run_ok blocks 29407 128 (by decide +kernel)
  have b29535 := run_ok blocks 29535 128 (by decide +kernel)
  have b29663 := run_ok blocks 29663 128 (by decide +kernel)
  have b29791 := run_ok blocks 29791 128 (by decide +kernel)
  have b29919 := run_ok blocks 29919 128 (by decide +kernel)
  have b30047 := run_ok blocks 30047 128 (by decide +kernel)
  have b30175 := run_ok blocks 30175 128 (by decide +kernel)
  have b30303 := run_ok blocks 30303 128 (by decide +kernel)
  have b30431 := run_ok blocks 30431 128 (by decide +kernel)
  have b30559 := run_ok blocks 30559 128 (by decide +kernel)
  have b30687 := run_ok blocks 30687 128 (by decide +kernel)
  have b30815 := run_ok blocks 30815 128 (by decide +kernel)
  have b30943 := run_ok blocks 30943 128 (by decide +kernel)
  exact (merge (merge (merge (merge b29023 b29151) (merge b29279 b29407)) (merge (merge b29535 b29663) (merge b29791 b29919))) (merge (merge (merge b30047 b30175) (merge b30303 b30431)) (merge (merge b30559 b30687) (merge b30815 b30943))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
private theorem band31071 : Band blocks 31071 33119 := by
  have b31071 := run_ok blocks 31071 128 (by decide +kernel)
  have b31199 := run_ok blocks 31199 128 (by decide +kernel)
  have b31327 := run_ok blocks 31327 128 (by decide +kernel)
  have b31455 := run_ok blocks 31455 128 (by decide +kernel)
  have b31583 := run_ok blocks 31583 128 (by decide +kernel)
  have b31711 := run_ok blocks 31711 128 (by decide +kernel)
  have b31839 := run_ok blocks 31839 128 (by decide +kernel)
  have b31967 := run_ok blocks 31967 128 (by decide +kernel)
  have b32095 := run_ok blocks 32095 128 (by decide +kernel)
  have b32223 := run_ok blocks 32223 128 (by decide +kernel)
  have b32351 := run_ok blocks 32351 128 (by decide +kernel)
  have b32479 := run_ok blocks 32479 128 (by decide +kernel)
  have b32607 := run_ok blocks 32607 128 (by decide +kernel)
  have b32735 := run_ok blocks 32735 128 (by decide +kernel)
  have b32863 := run_ok blocks 32863 128 (by decide +kernel)
  have b32991 := run_ok blocks 32991 128 (by decide +kernel)
  exact (merge (merge (merge (merge b31071 b31199) (merge b31327 b31455)) (merge (merge b31583 b31711) (merge b31839 b31967))) (merge (merge (merge b32095 b32223) (merge b32351 b32479)) (merge (merge b32607 b32735) (merge b32863 b32991))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
private theorem band33119 : Band blocks 33119 33469 := by
  have b33119 := run_ok blocks 33119 128 (by decide +kernel)
  have b33247 := run_ok blocks 33247 128 (by decide +kernel)
  have b33375 := run_ok blocks 33375 94 (by decide +kernel)
  exact (merge b33119 (merge b33247 b33375))

lemma all_rows : Band blocks 16735 33469 :=
  (merge (merge (merge band16735 band18783) (merge band20831 band22879)) (merge (merge band24927 band26975) (merge band29023 (merge band31071 band33119))))

end TriSieve

theorem OMA.solution : OMA.R_oeis_a249112_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n lo hi
  exact TriSieve.sound TriSieve.blocks_ok TriSieve.complete hi
    (TriSieve.all_rows n lo (Nat.lt_succ_of_le hi))
