import OMAReductions.R_mse_4815847_R1_H2_R1_H1_R1_H2_R1

-- Credit: @YOHSUKE-TAKAHASHI (the finite slice proof and row-prefix bit-packing)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-4815847.R1.H2.R2.lean
-- Credit: @gaogentleman-beep (pivot-chain bit-packing extension through n = 550)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373409
-- Credit: @huurou (extension to n = 552..1100 via 80-bit fixed-point SIMD packed Pascal rows)

/- In each slope cone, both closed sides through a specified pivot contain
strictly more than half the weight. Any integer cut contains one such closed
side in its entirety. Each record stores n-i in four bits and j in ten bits.
Row prefix complements are tracked as rigorous 80-bit fixed-point upper bounds
in 82-bit SIMD lanes (11 KiB per row), advanced across chunked sliding windows
so all 275 even rows 552..1100 verify rapidly with small memory footprint. -/

namespace EvenPascal

open Finset OMA.S_mse_4815847

private def mass (n : ℕ) (u v d : ℤ) : ℕ :=
  ∑ p ∈ (entries n).filter (fun p => u*(p.1:ℤ)+v*p.2 ≤ d), Nat.choose p.1 p.2

private def total (n : ℕ) := 2^(n+1) - 2*(n+1)

private def row (r : ℕ) (u v d : ℤ) : ℕ :=
  ∑ k ∈ Ioc 0 (r-1), if u*(r:ℤ)+v*k ≤ d then Nat.choose r k else 0

private lemma mass_rows (n : ℕ) (u v d : ℤ) :
    mass n u v d = ∑ r ∈ range (n+1), row r u v d := by
  unfold mass entries row
  rw [sum_filter, sum_filter, sum_product]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  have he : ((range (n+1)).filter (fun k => 1 ≤ k ∧ k+1 ≤ r)) = Ioc 0 (r-1) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  rw [← he, sum_filter]

private lemma mass_zero (u v d : ℤ) : mass 0 u v d = 0 := by simp [mass, entries]

private lemma mass_succ (n : ℕ) (u v d : ℤ) :
    mass (n+1) u v d = mass n u v d + row (n+1) u v d := by
  simp only [mass_rows, sum_range_succ _ (n+1)]

private def rowPrefix (r k : ℕ) := ∑ x ∈ Ioc 0 k, r.choose x

private lemma rowPrefix_zero (r : ℕ) : rowPrefix r 0 = 0 := by simp [rowPrefix]
private lemma rowPrefix_step (r k : ℕ) : rowPrefix r (k+1) = rowPrefix r k + r.choose (k+1) := by
  exact sum_Ioc_succ_top (a := 0) (b := k) (by omega) _

private lemma full_row (n : ℕ) : rowPrefix (n+1) n + 2 = 2^(n+1) := by
  have h := Nat.sum_range_choose (n+1)
  rw [sum_range_succ] at h
  have hh : ∑ x ∈ range (n+1), (n+1).choose x = 1 + rowPrefix (n+1) n := by
    have he : range (n+1) = insert 0 (Ioc 0 n) := by ext x; simp
    rw [he, sum_insert (by simp), Nat.choose_zero_right, rowPrefix]
  rw [hh, Nat.choose_self] at h
  omega

private lemma total_eq (n : ℕ) : mass n 0 0 0 = total n := by
  induction n with
  | zero => simp [mass_zero, total]
  | succ n ih =>
    rw [mass_succ, ih]
    have h : row (n+1) 0 0 0 = rowPrefix (n+1) n := by simp [row, rowPrefix]
    rw [h]
    have h₁ := full_row n
    have h₂ : n+1 ≤ 2^n := Nat.lt_two_pow_self (n := n)
    unfold total
    rw [pow_succ 2 (n+1), pow_succ 2 n]
    omega

private lemma complement (n : ℕ) (u v d : ℤ) :
    mass n u v d + mass n (-u) (-v) (-d-1) = total n := by
  rw [← total_eq, mass_rows, mass_rows, mass_rows, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  unfold row
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  simp only [neg_mul, zero_mul, zero_add, le_refl, if_true]
  split_ifs <;> omega

private lemma reflect_mass (n : ℕ) (u v d : ℤ) :
    mass n (u+v) (-v) d = mass n u v d := by
  rw [mass_rows, mass_rows]
  refine sum_congr rfl fun r hr => ?_
  unfold row
  apply sum_nbij' (fun k => r-k) (fun k => r-k)
  · intro k hk; simp only [mem_Ioc] at *; omega
  · intro k hk; simp only [mem_Ioc] at *; omega
  · intro k hk; simp only [mem_Ioc] at hk; omega
  · intro k hk; simp only [mem_Ioc] at hk; omega
  · intro k hk
    simp only [mem_Ioc] at hk
    have hkr : k ≤ r := by omega
    rw [Nat.choose_symm hkr, Nat.cast_sub hkr]
    congr 1
    ring_nf

private lemma rowPrefix_le_row {n k : ℕ} {u v d : ℤ} (hk : k ≤ n-1)
    (H : ∀ x, 0 < x → x ≤ k → u*(n:ℤ)+v*x ≤ d) :
    rowPrefix n k ≤ row n u v d := by
  unfold rowPrefix row
  calc
    _ = ∑ x ∈ Ioc 0 k, (if u*(n:ℤ)+v*x ≤ d then n.choose x else 0) := by
      apply sum_congr rfl
      intro x hx
      rw [if_pos (H x (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2)]
    _ ≤ _ := sum_le_sum_of_subset (fun x hx => mem_Ioc.mpr
      ⟨(mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2.trans hk⟩)

private lemma rowPrefix_pascal (r k : ℕ) :
    rowPrefix (r+1) (k+1) = rowPrefix r k + rowPrefix r (k+1) + 1 := by
  induction k with
  | zero => simp [rowPrefix_step, rowPrefix_zero, Nat.choose_succ_succ, Nat.choose_zero_right]; omega
  | succ k ih =>
    rw [rowPrefix_step (r+1) (k+1), ih, rowPrefix_step r (k+1), Nat.choose_succ_succ]
    rw [rowPrefix_step r k]
    simp only [Nat.succ_eq_add_one]
    omega

private def F (r k : ℕ) := rowPrefix r k + 1
private lemma F_zero (k : ℕ) : F 0 k = 1 := by
  have e : rowPrefix 0 k = 0 := by
    unfold rowPrefix
    apply Finset.sum_eq_zero
    intro i hi
    exact Nat.choose_eq_zero_of_lt (Finset.mem_Ioc.mp hi).1
  simp only [F, e]
private lemma F_first (r : ℕ) : F r 0 = 1 := by simp [F, rowPrefix_zero]
private lemma F_next (r k : ℕ) : F (r+1) (k+1) = F r k + F r (k+1) := by
  simp only [F, rowPrefix_pascal]; omega
private lemma F_bound (r k : ℕ) : F r k ≤ 2^r := by
  induction r generalizing k with
  | zero => simp [F_zero]
  | succ r ih =>
    cases k with
    | zero => rw [F_first]; exact (show 0 < 2^(r+1) by positivity)
    | succ k => rw [F_next, pow_succ]; have := ih k; have := ih (k+1); omega
private def G (r k : ℕ) := 2^r - F r k
private lemma G_zero (k : ℕ) : G 0 k = 0 := by simp [G, F_zero]
private lemma G_first (r : ℕ) : G (r+1) 0 = G r 0 + 2^r := by
  have h := F_bound r 0
  rw [F_first] at h
  simp only [G, F_first, pow_succ]
  omega
private lemma G_next (r k : ℕ) : G (r+1) (k+1) = G r k + G r (k+1) := by
  have h := F_bound r k
  have h' := F_bound r (k+1)
  simp only [G, F_next, pow_succ]
  omega

-- 80-bit fixed-point upper bound GH(r, k) >= 2^80 * G(r, k) / 2^r packed in 82-bit lanes.
private def base82 : ℕ := 2 ^ 82
private def den82 : ℕ := 2 ^ 82 - 1
private def twoP : ℕ := 2 ^ 80
private def lsbMask : ℕ := (2 ^ (82 * 1102) - 1) / (2 ^ 82 - 1)
private def low81Mask : ℕ := lsbMask * (2 ^ 81 - 1)

private def GH : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, 0 => (GH r 0 + twoP + 1) / 2
  | r + 1, k + 1 => (GH r k + GH r (k + 1) + 1) / 2

private lemma GH_le (r k : ℕ) : GH r k ≤ twoP := by
  induction r generalizing k with
  | zero => simp [GH]
  | succ r ih =>
    cases k with
    | zero =>
      have h := ih 0
      dsimp only [GH]
      omega
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      dsimp only [GH]
      omega

private lemma GH_zero_of_le (r k : ℕ) (h : r ≤ k) : GH r k = 0 := by
  induction r generalizing k with
  | zero => simp [GH]
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [GH, ih k (by omega), ih (k + 1) (by omega)]

private lemma GH_sound (r k : ℕ) : twoP * G r k ≤ GH r k * 2 ^ r := by
  induction r generalizing k with
  | zero => simp [GH, G_zero]
  | succ r ih =>
    cases k with
    | zero =>
      have h := ih 0
      have hdiv : GH r 0 + twoP ≤ ((GH r 0 + twoP + 1) / 2) * 2 := by omega
      rw [G_first, mul_add, pow_succ]
      calc twoP * G r 0 + twoP * 2 ^ r
          ≤ GH r 0 * 2 ^ r + twoP * 2 ^ r := Nat.add_le_add_right h _
        _ = (GH r 0 + twoP) * 2 ^ r := by ring
        _ ≤ (((GH r 0 + twoP + 1) / 2) * 2) * 2 ^ r := Nat.mul_le_mul_right _ hdiv
        _ = GH (r + 1) 0 * (2 ^ r * 2) := by dsimp only [GH]; ring
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have hdiv : GH r k + GH r (k + 1) ≤ ((GH r k + GH r (k + 1) + 1) / 2) * 2 := by omega
      rw [G_next, mul_add, pow_succ]
      calc twoP * G r k + twoP * G r (k + 1)
          ≤ GH r k * 2 ^ r + GH r (k + 1) * 2 ^ r := Nat.add_le_add h1 h2
        _ = (GH r k + GH r (k + 1)) * 2 ^ r := by ring
        _ ≤ (((GH r k + GH r (k + 1) + 1) / 2) * 2) * 2 ^ r := Nat.mul_le_mul_right _ hdiv
        _ = GH (r + 1) (k + 1) * (2 ^ r * 2) := by dsimp only [GH]; ring

private lemma H_prefix_bound (r k : ℕ) (hr : 80 ≤ r) :
    (twoP - GH r k - 1) * 2 ^ r ≤ twoP * rowPrefix r k := by
  have hle : GH r k ≤ twoP := GH_le r k
  have hF : F r k ≤ 2 ^ r := F_bound r k
  have hs := GH_sound r k
  have hpow : twoP ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr
  have h1 : (twoP - GH r k) * 2 ^ r ≤ twoP * F r k := by
    have hmul : (twoP - GH r k) * 2 ^ r + GH r k * 2 ^ r = twoP * 2 ^ r := by
      rw [← add_mul, Nat.sub_add_cancel hle]
    have hG : twoP * G r k + twoP * F r k = twoP * 2 ^ r := by
      rw [← mul_add]; dsimp only [G]; rw [Nat.sub_add_cancel hF]
    omega
  by_cases h0 : twoP - GH r k = 0
  · simp [h0]
  · have hsub : (twoP - GH r k - 1) * 2 ^ r + 2 ^ r = (twoP - GH r k) * 2 ^ r := by
      have : twoP - GH r k - 1 + 1 = twoP - GH r k := by omega
      calc (twoP - GH r k - 1) * 2 ^ r + 2 ^ r = (twoP - GH r k - 1 + 1) * 2 ^ r := by ring
        _ = (twoP - GH r k) * 2 ^ r := by rw [this]
    have hF' : twoP * F r k = twoP * rowPrefix r k + twoP := by dsimp only [F]; ring
    omega

private def sumBase (M : ℕ) (f : ℕ → ℕ) : ℕ := ∑ k ∈ range M, f k * base82 ^ k

private lemma sumBase_lt (M : ℕ) (f : ℕ → ℕ) (hf : ∀ k < M, f k < base82) :
    sumBase M f < base82 ^ M := by
  induction M with
  | zero => simp [sumBase]
  | succ M ih =>
    rw [sumBase, sum_range_succ, pow_succ]
    have h1 : sumBase M f < base82 ^ M := ih fun k hk => hf k (by omega)
    have h2 : f M < base82 := hf M (by omega)
    have h3 : f M * base82 ^ M + base82 ^ M ≤ base82 ^ M * base82 := by
      calc f M * base82 ^ M + base82 ^ M = (f M + 1) * base82 ^ M := by ring
        _ ≤ base82 * base82 ^ M := Nat.mul_le_mul_right _ (by omega)
        _ = base82 ^ M * base82 := mul_comm _ _
    rw [sumBase] at h1
    omega

private lemma sumBase_div_mod (M : ℕ) (f : ℕ → ℕ) (hf : ∀ j < M, f j < base82) :
    ∀ k, (sumBase M f / base82 ^ k) % base82 = if k < M then f k else 0 := by
  induction M with
  | zero => intro k; simp [sumBase]
  | succ M ih =>
    intro k
    have hpos : 0 < base82 := by decide +kernel
    have hlt : sumBase M f < base82 ^ M := sumBase_lt M f fun j hj => hf j (by omega)
    have hrec : sumBase (M + 1) f = sumBase M f + f M * base82 ^ M := by
      simp only [sumBase, sum_range_succ]
    rw [hrec]
    rcases lt_trichotomy k M with hlt_k | rfl | hgt_k
    · set d := M - 1 - k
      have hM : M = k + (1 + d) := by omega
      have hpow : base82 ^ M = base82 ^ k * (base82 * base82 ^ d) := by
        rw [hM, pow_add, pow_add, pow_one]
      rw [hpow, show f M * (base82 ^ k * (base82 * base82 ^ d)) =
            base82 ^ k * (base82 * (f M * base82 ^ d)) by ring,
          Nat.add_mul_div_left _ _ (pow_pos hpos k),
          Nat.add_mul_mod_self_left, ih (fun j hj => hf j (by omega)) k,
          if_pos hlt_k, if_pos (by omega)]
    · rw [Nat.mul_comm (f k), Nat.add_mul_div_left _ _ (pow_pos hpos k),
          Nat.div_eq_of_lt hlt, zero_add, Nat.mod_eq_of_lt (hf k (by omega)),
          if_pos (by omega)]
    · have hlt2 : sumBase M f + f M * base82 ^ M < base82 ^ k := by
        calc sumBase M f + f M * base82 ^ M = sumBase (M + 1) f := hrec.symm
          _ < base82 ^ (M + 1) := sumBase_lt (M + 1) f hf
          _ ≤ base82 ^ k := Nat.pow_le_pow_right hpos (by omega)
      rw [Nat.div_eq_of_lt hlt2, Nat.zero_mod, if_neg (by omega)]

private lemma testBit_sumBase (M : ℕ) (f : ℕ → ℕ) (hf : ∀ j < M, f j < base82)
    (k b : ℕ) (hb : b < 82) :
    (sumBase M f).testBit (82 * k + b) = if k < M then (f k).testBit b else false := by
  have h1 : (sumBase M f).testBit (82 * k + b) =
      ((sumBase M f / 2 ^ (82 * k)) % 2 ^ 82).testBit b := by
    rw [Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and,
        Nat.testBit_div_two_pow, Nat.add_comm]
  rw [h1, show (2 : ℕ) ^ (82 * k) = base82 ^ k by simp only [base82, pow_mul],
      show (2 : ℕ) ^ 82 = base82 by rfl, sumBase_div_mod M f hf k]
  split_ifs <;> simp

private lemma geom_sum (M : ℕ) : (base82 - 1) * sumBase M (fun _ => 1) + 1 = base82 ^ M := by
  have hb : 2 ≤ base82 := by decide +kernel
  induction M with
  | zero => simp [sumBase]
  | succ M ih =>
    rw [sumBase, sum_range_succ, mul_add, add_right_comm, ← sumBase, ih, one_mul, pow_succ]
    calc base82 ^ M + (base82 - 1) * base82 ^ M
        = (1 + (base82 - 1)) * base82 ^ M := by ring
      _ = base82 * base82 ^ M := by rw [show 1 + (base82 - 1) = base82 by omega]
      _ = base82 ^ M * base82 := mul_comm _ _

private lemma lsbMask_eq : lsbMask = sumBase 1102 (fun _ => 1) := by
  have hb : 2 ≤ base82 := by decide +kernel
  have hg := geom_sum 1102
  have hpow : (2 : ℕ) ^ (82 * 1102) = base82 ^ 1102 := by simp only [base82, pow_mul]
  dsimp only [lsbMask]
  rw [hpow, show (2 : ℕ) ^ 82 = base82 by rfl,
      show base82 ^ 1102 - 1 = (base82 - 1) * sumBase 1102 (fun _ => 1) by omega]
  exact Nat.mul_div_cancel_left _ (by omega)

private lemma low81Mask_eq : low81Mask = sumBase 1102 (fun _ => 2 ^ 81 - 1) := by
  unfold low81Mask
  rw [lsbMask_eq, sumBase, sumBase, Finset.sum_mul]
  refine sum_congr rfl fun k _ => by ring

private def stepPack (w : ℕ) : ℕ :=
  let s := (w <<< 82) + w + twoP
  ((s >>> 1) &&& low81Mask) + (s &&& lsbMask)

private lemma stepPack_half_and_lsb (a : ℕ → ℕ) (ha : ∀ k < 1102, a k ≤ 2 ^ 81) :
    ((sumBase 1102 a >>> 1) &&& low81Mask) + (sumBase 1102 a &&& lsbMask) =
      sumBase 1102 (fun k => (a k + 1) / 2) := by
  have h281 : 2 ^ 81 < base82 := by decide +kernel
  have h281m : 2 ^ 81 - 1 < base82 := by decide +kernel
  have h1lt : (1 : ℕ) < base82 := by decide +kernel
  have ha_lt : ∀ k < 1102, a k < base82 := fun k hk => lt_of_le_of_lt (ha k hk) h281
  have hdiv_lt : ∀ k < 1102, a k / 2 < base82 := fun k hk => lt_of_le_of_lt (Nat.div_le_self _ 2) (ha_lt k hk)
  have hmod_lt : ∀ k < 1102, a k % 2 < base82 := fun k _ => lt_trans (Nat.mod_lt (a k) (by decide : 0 < 2)) (by decide +kernel : 2 < base82)
  set s := sumBase 1102 a
  have hpart1 : (s >>> 1) &&& low81Mask = sumBase 1102 (fun k => a k / 2) := by
    apply Nat.eq_of_testBit_eq
    intro i
    set k := i / 82
    set b := i % 82
    have hb : b < 82 := Nat.mod_lt i (by decide)
    have hi : i = 82 * k + b := by omega
    rw [hi, Nat.testBit_and, Nat.testBit_shiftRight, low81Mask_eq,
        testBit_sumBase 1102 _ (fun _ _ => h281m) k b hb,
        testBit_sumBase 1102 _ hdiv_lt k b hb]
    by_cases hk : k < 1102
    · rw [if_pos hk, if_pos hk, Nat.testBit_two_pow_sub_one]
      by_cases hb81 : b < 81
      · rw [decide_eq_true hb81, Bool.and_true,
            show 1 + (82 * k + b) = 82 * k + (b + 1) by omega,
            testBit_sumBase 1102 a ha_lt k (b + 1) (by omega), if_pos hk,
            Nat.testBit_add_one]
      · have hb_eq : b = 81 := by omega
        rw [decide_eq_false hb81, Bool.and_false, hb_eq]
        have hlt81 : a k / 2 < 2 ^ 81 := by
          have := ha k hk
          have : 2 ^ 81 > 0 := by decide +kernel
          omega
        exact (Nat.testBit_lt_two_pow hlt81).symm
    · simp [hk]
  have hpart2 : s &&& lsbMask = sumBase 1102 (fun k => a k % 2) := by
    apply Nat.eq_of_testBit_eq
    intro i
    set k := i / 82
    set b := i % 82
    have hb : b < 82 := Nat.mod_lt i (by decide)
    have hi : i = 82 * k + b := by omega
    rw [hi, Nat.testBit_and, lsbMask_eq,
        testBit_sumBase 1102 a ha_lt k b hb,
        testBit_sumBase 1102 _ (fun _ _ => h1lt) k b hb,
        testBit_sumBase 1102 _ hmod_lt k b hb]
    by_cases hk : k < 1102
    · rw [if_pos hk, if_pos hk, if_pos hk]
      cases b with
      | zero =>
        simp only [Nat.testBit_zero]
        have : (a k % 2) % 2 = a k % 2 := by omega
        simp [this]
      | succ b =>
        have h1b : (1 : ℕ) < 2 ^ (b + 1) := by
          calc (1 : ℕ) < 2 ^ 1 := by decide
            _ ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hmb : a k % 2 < 2 ^ (b + 1) := by
          have : a k % 2 < 2 := Nat.mod_lt _ (by decide)
          have : 2 ≤ 2 ^ (b + 1) := by
            calc (2 : ℕ) = 2 ^ 1 := by decide
              _ ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [Nat.testBit_lt_two_pow h1b, Nat.testBit_lt_two_pow hmb, Bool.and_false]
    · simp [hk]
  rw [hpart1, hpart2, sumBase, sumBase, sumBase, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← add_mul]
  congr 1
  omega

private def packAt (r : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun _ w => stepPack w) r

private lemma packAt_eq (r : ℕ) (hr : r ≤ 1101) : packAt r = sumBase 1102 (GH r) := by
  induction r with
  | zero => simp [packAt, sumBase, GH]
  | succ r ih =>
    have hprev := ih (by omega)
    change stepPack (packAt r) = sumBase 1102 (GH (r + 1))
    rw [hprev]
    let a : ℕ → ℕ := fun k => match k with
      | 0 => GH r 0 + twoP
      | k + 1 => GH r k + GH r (k + 1)
    have ha_le : ∀ k < 1102, a k ≤ 2 ^ 81 := by
      intro k _
      cases k with
      | zero =>
        have h := GH_le r 0
        dsimp only [a, twoP] at h ⊢
        omega
      | succ k =>
        have h1 := GH_le r k
        have h2 := GH_le r (k + 1)
        dsimp only [a, twoP] at h1 h2 ⊢
        omega
    have hshift : (sumBase 1102 (GH r) <<< 82) + sumBase 1102 (GH r) + twoP = sumBase 1102 a := by
      have hlast : GH r 1101 = 0 := GH_zero_of_le r 1101 (by omega)
      have hsplit : sumBase 1102 (GH r) = sumBase 1101 (GH r) := by
        rw [sumBase, sum_range_succ, hlast, zero_mul, add_zero]; rfl
      have hsl : sumBase 1102 (GH r) <<< 82 = ∑ k ∈ range 1101, GH r k * base82 ^ (k + 1) := by
        rw [hsplit, Nat.shiftLeft_eq, show (2 : ℕ) ^ 82 = base82 by rfl,
            sumBase, Finset.sum_mul]
        refine sum_congr rfl fun k _ => by rw [pow_succ]; ring
      have ha_split : sumBase 1102 a = a 0 * base82 ^ 0 + ∑ k ∈ range 1101, a (k + 1) * base82 ^ (k + 1) := by
        rw [sumBase, Finset.sum_range_succ', add_comm]
      have hw_split : sumBase 1102 (GH r) = GH r 0 * base82 ^ 0 + ∑ k ∈ range 1101, GH r (k + 1) * base82 ^ (k + 1) := by
        rw [sumBase, Finset.sum_range_succ', add_comm]
      rw [hsl, ha_split, hw_split]
      have hsum : (∑ k ∈ range 1101, GH r k * base82 ^ (k + 1)) +
          (∑ k ∈ range 1101, GH r (k + 1) * base82 ^ (k + 1)) =
          ∑ k ∈ range 1101, a (k + 1) * base82 ^ (k + 1) := by
        rw [← Finset.sum_add_distrib]
        refine sum_congr rfl fun k _ => by dsimp only [a]; ring
      have h0 : GH r 0 * base82 ^ 0 + twoP = a 0 * base82 ^ 0 := by
        dsimp only [a]; simp only [pow_zero, mul_one]
      omega
    dsimp only [stepPack]
    rw [hshift, stepPack_half_and_lsb a ha_le]
    refine sum_congr rfl fun k _ => ?_
    cases k <;> rfl

private def valScaled (w k shift : ℕ) : ℕ :=
  let gh := (w >>> (82 * k)) &&& den82
  let h := twoP - gh
  (h - 1) >>> shift

private lemma valScaled_sound (r k shift n : ℕ) (hr80 : 80 ≤ r) (hr1101 : r ≤ 1101)
    (hk : k < 1102) (hrn : r + shift = n) :
    valScaled (packAt r) k shift * 2 ^ n ≤ twoP * rowPrefix r k := by
  have hlt : ∀ j < 1102, GH r j < base82 := fun j _ =>
    lt_of_le_of_lt (GH_le r j) (by decide +kernel : twoP < base82)
  have hgh : ((packAt r >>> (82 * k)) &&& den82) = GH r k := by
    rw [packAt_eq r hr1101, Nat.shiftRight_eq_div_pow,
        show (2 : ℕ) ^ (82 * k) = base82 ^ k by simp only [base82, pow_mul]]
    have hmask : ∀ x, x &&& den82 = x % base82 := fun x => Nat.and_two_pow_sub_one_eq_mod x 82
    rw [hmask, sumBase_div_mod 1102 (GH r) hlt k, if_pos hk]
  dsimp only [valScaled]
  rw [hgh, Nat.shiftRight_eq_div_pow]
  have hdiv : ((twoP - GH r k - 1) / 2 ^ shift) * 2 ^ shift ≤ twoP - GH r k - 1 :=
    Nat.div_mul_le_self _ _
  have hpow : 2 ^ n = 2 ^ shift * 2 ^ r := by rw [← hrn, pow_add, mul_comm]
  calc ((twoP - GH r k - 1) / 2 ^ shift) * 2 ^ n
      = (((twoP - GH r k - 1) / 2 ^ shift) * 2 ^ shift) * 2 ^ r := by rw [hpow, mul_assoc]
    _ ≤ (twoP - GH r k - 1) * 2 ^ r := Nat.mul_le_mul_right _ hdiv
    _ ≤ twoP * rowPrefix r k := H_prefix_bound r k hr80

private def atPt (s : (ℤ × ℕ)) (r k : ℕ) := s.1*(r:ℤ)+(s.2:ℤ)*k
private def mirror (s : (ℤ × ℕ)) : (ℤ × ℕ) := ⟨-s.1-s.2, s.2⟩
private def det (l h : (ℤ × ℕ)) := h.1*l.2-l.1*h.2
private def loOk (l : (ℤ × ℕ)) (u v : ℤ) := l.1*v ≤ u*l.2
private def hiOk (h : (ℤ × ℕ)) (u v : ℤ) := u*h.2 ≤ h.1*v

private lemma between {l h : (ℤ × ℕ)} {u v X Y : ℤ}
    (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v)
    (h₁ : l.1*X+(l.2:ℤ)*Y ≤ 0) (h₂ : h.1*X+(h.2:ℤ)*Y ≤ 0) :
    u*X+v*Y ≤ 0 := by
  have m₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) h₁
  have m₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) h₂
  apply nonpos_of_mul_nonpos_right _ hd
  dsimp [det]
  linarith only [m₁, m₂]

private lemma location {l h : (ℤ × ℕ)} {u v : ℤ} {i j r x : ℕ}
    (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v)
    (h₁ : atPt l r x ≤ atPt l i j) (h₂ : atPt h r x ≤ atPt h i j) :
    u*(r:ℤ)+v*x ≤ u*i+v*j := by
  unfold atPt at h₁ h₂
  have H := between (X := (r:ℤ)-i) (Y := (x:ℤ)-j) hd hl hh
    (by linarith only [h₁]) (by linarith only [h₂])
  linarith only [H]

private def cap (s : (ℤ × ℕ)) (i j r : ℕ) : ℕ :=
  if s.2 = 0 then
    if s.1*r ≤ s.1*i then r-1 else 0
  else ((atPt s i j - s.1*r) / (s.2:ℤ)).toNat

private lemma cap_safe (s : (ℤ × ℕ)) (i j r x : ℕ) (hx : 0 < x) (h : x ≤ cap s i j r) :
    atPt s r x ≤ atPt s i j := by
  unfold cap at h
  split at h
  next hb =>
    split at h
    next hh => simpa [atPt, hb] using hh
    next => omega
  next hb =>
    have hp : 0 < (s.2:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hb
    have he : (x:ℤ) ≤ (atPt s i j - s.1*r) / (s.2:ℤ) := by omega
    have ht := (Int.le_ediv_iff_mul_le hp).mp he
    unfold atPt
    unfold atPt at ht
    linarith only [ht]

private def roof (s : (ℤ × ℕ)) (i j r : ℕ) : Bool :=
  decide (s.1*2+s.2 ≤ atPt s i j) &&
    decide ((s.1+s.2)*r-s.2 ≤ atPt s i j)

private lemma roof_safe {s : (ℤ × ℕ)} {i j r t x : ℕ} (hr : roof s i j r)
    (ht : t ≤ r) (hx : 0 < x) (hxt : x < t) : atPt s t x ≤ atPt s i j := by
  simp only [roof, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hx' : (x:ℤ) ≤ t-1 := by omega
  have hd := mul_le_mul_of_nonneg_left hx' (Int.natCast_nonneg s.2)
  unfold atPt at hr ⊢
  by_cases h : 0 ≤ s.1+s.2
  · have he := mul_le_mul_of_nonneg_left (show (t:ℤ) ≤ r by exact_mod_cast ht) h
    linarith only [he, hd, hr.2]
  · have he := mul_le_mul_of_nonpos_left (show (2:ℤ) ≤ t by omega) (le_of_not_ge h)
    linarith only [he, hd, hr.1]

private lemma roof_total {l h : (ℤ × ℕ)} {u v : ℤ} {i j r : ℕ}
    (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v)
    (rl : roof l i j r) (rh : roof h i j r) :
    mass r u v (u*i+v*j) = total r := by
  rw [← total_eq r]
  apply congrArg (fun s : Finset (ℕ × ℕ) => ∑ p ∈ s, p.1.choose p.2)
  ext p
  simp only [mem_filter, zero_mul, zero_add, le_refl, and_true]
  constructor
  · exact And.left
  · intro hp
    obtain ⟨⟨hp₁, hp₂⟩, hk, ht⟩ := (show (p.1 < r+1 ∧ p.2 < r+1) ∧
      1 ≤ p.2 ∧ p.2+1 ≤ p.1 by simpa [entries] using hp)
    exact ⟨hp, location hd hl hh (roof_safe rl (by omega) hk (by omega))
      (roof_safe rh (by omega) hk (by omega))⟩

private lemma roof_scaled_bound (r shift n need : ℕ) (hr100 : 100 ≤ r) (hr1101 : r ≤ 1101)
    (hrn : r + shift = n) (hneed : need ≤ (2 * twoP - 1) >>> shift) :
    need * 2 ^ n ≤ twoP * total r := by
  rw [Nat.shiftRight_eq_div_pow] at hneed
  have hdiv : need * 2 ^ shift ≤ 2 * twoP - 1 :=
    (Nat.mul_le_mul_right _ hneed).trans (Nat.div_mul_le_self _ _)
  have hpow : 2 ^ n = 2 ^ shift * 2 ^ r := by rw [← hrn, pow_add, mul_comm]
  have h1 : need * 2 ^ n ≤ (2 * twoP - 1) * 2 ^ r := by
    rw [hpow, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hdiv
  have h2 : twoP * (2 * (r + 1)) ≤ 2 ^ r := by
    have hlt : 2 * (r + 1) ≤ 2 ^ 12 := by omega
    have hmul : twoP * (2 * (r + 1)) ≤ twoP * 2 ^ 12 := Nat.mul_le_mul_left _ hlt
    have h92 : twoP * 2 ^ 12 ≤ 2 ^ r := by
      dsimp only [twoP]
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    exact hmul.trans h92
  have h3 : (2 * twoP - 1) * 2 ^ r + 2 ^ r = twoP * 2 ^ (r + 1) := by
    have htp : 1 ≤ 2 * twoP := by decide +kernel
    calc (2 * twoP - 1) * 2 ^ r + 2 ^ r = (2 * twoP - 1 + 1) * 2 ^ r := by ring
      _ = (2 * twoP) * 2 ^ r := by rw [Nat.sub_add_cancel htp]
      _ = twoP * 2 ^ (r + 1) := by rw [pow_succ]; ring
  have htot : total r + 2 * (r + 1) = 2 ^ (r + 1) := by
    unfold total
    have : 2 * (r + 1) ≤ 2 ^ (r + 1) := by
      have : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
      rw [pow_succ]
      omega
    omega
  have h4 : twoP * total r + twoP * (2 * (r + 1)) = twoP * 2 ^ (r + 1) := by
    rw [← mul_add, htot]
  omega

private def WinOk : ℕ → List ℕ → Prop
  | _, [] => True
  | 0, _ :: _ => False
  | r + 1, w :: ws => w = packAt (r + 1) ∧ WinOk r ws

private def enoughWin (l h : ℤ × ℕ) (i j : ℕ) (win : List ℕ) (r shift need : ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun r shift need =>
      if need == 0 then true
      else if r < 100 then false
      else if roof l i j r && roof h i j r then decide (need ≤ ((2 * twoP - 1) >>> shift))
      else false)
    (fun w _ws prev r shift need =>
      if need == 0 then true
      else if r < 100 then false
      else if roof l i j r && roof h i j r then decide (need ≤ ((2 * twoP - 1) >>> shift))
      else
        let k := min (r - 1) (min (cap l i j r) (cap h i j r))
        prev (r - 1) (shift + 1) (need - valScaled w k shift))
    win r shift need

private lemma enoughWin_sound {l h : ℤ × ℕ} {u v : ℤ} {i j n : ℕ}
    (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v)
    (win : List ℕ) :
    ∀ (r shift need : ℕ),
      r ≤ 1101 → r + shift = n → WinOk r win → enoughWin l h i j win r shift need = true →
      need * 2 ^ n ≤ twoP * mass r u v (u * i + v * j) := by
  induction win with
  | nil =>
    intro r shift need hr1101 hrn _ H
    simp only [enoughWin] at H
    by_cases h0 : need = 0
    · simp [h0]
    · rw [if_neg (by simp [h0])] at H
      by_cases hr100 : r < 100
      · simp [hr100] at H
      · rw [if_neg hr100] at H
        split at H
        next hr' =>
          obtain ⟨rl, rh⟩ := Bool.and_eq_true_iff.mp hr'
          rw [roof_total hd hl hh rl rh]
          exact roof_scaled_bound r shift n need (by omega) hr1101 hrn (of_decide_eq_true H)
        next => simp at H
  | cons w ws ih =>
    intro r shift need hr1101 hrn hok H
    change (if need == 0 then true
      else if r < 100 then false
      else if roof l i j r && roof h i j r then decide (need ≤ ((2 * twoP - 1) >>> shift))
      else
        let k := min (r - 1) (min (cap l i j r) (cap h i j r))
        enoughWin l h i j ws (r - 1) (shift + 1) (need - valScaled w k shift)) = true at H
    by_cases h0 : need = 0
    · simp [h0]
    · rw [if_neg (by simp [h0])] at H
      by_cases hr100 : r < 100
      · simp [hr100] at H
      · rw [if_neg hr100] at H
        split at H
        next hr' =>
          obtain ⟨rl, rh⟩ := Bool.and_eq_true_iff.mp hr'
          rw [roof_total hd hl hh rl rh]
          exact roof_scaled_bound r shift n need (by omega) hr1101 hrn (of_decide_eq_true H)
        next =>
          obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
          obtain ⟨hw, hws⟩ := hok
          let k := min r' (min (cap l i j (r' + 1)) (cap h i j (r' + 1)))
          have hk : k ≤ r' := min_le_left ..
          have HL : k ≤ cap l i j (r' + 1) := (min_le_right ..).trans (min_le_left ..)
          have HH : k ≤ cap h i j (r' + 1) := (min_le_right ..).trans (min_le_right ..)
          have hstep : enoughWin l h i j ws r' (shift + 1) (need - valScaled w k shift) = true := by
            simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, k] using H
          have ha := ih r' (shift + 1) (need - valScaled w k shift) (by omega) (by omega) hws hstep
          have hv := valScaled_sound (r' + 1) k shift n (by omega) hr1101 (by omega) hrn
          rw [← hw] at hv
          have hb : rowPrefix (r' + 1) k ≤ row (r' + 1) u v (u * i + v * j) :=
            rowPrefix_le_row (by omega) fun x hx hxk => location hd hl hh
              (cap_safe _ _ _ _ _ hx (hxk.trans HL)) (cap_safe _ _ _ _ _ hx (hxk.trans HH))
          have hbm : twoP * rowPrefix (r' + 1) k ≤ twoP * row (r' + 1) u v (u * i + v * j) :=
            Nat.mul_le_mul_left _ hb
          have hsub : need * 2 ^ n ≤ (need - valScaled w k shift) * 2 ^ n + valScaled w k shift * 2 ^ n := by
            rw [← add_mul]
            exact Nat.mul_le_mul_right _ (by omega)
          rw [mass_succ, mul_add]
          omega

private def goodWin (n : ℕ) (win : List ℕ) (l h : (ℤ × ℕ)) (i j : ℕ) : Bool :=
  decide (0 < det l h) && decide (j ≤ i) &&
    enoughWin l h i j win n 0 twoP &&
    enoughWin (mirror h) (mirror l) i (i - j) win n 0 twoP

private lemma mass_mono (n : ℕ) (u v : ℤ) {s t : ℤ} (hst : s ≤ t) :
    mass n u v s ≤ mass n u v t := by
  unfold mass
  apply Finset.sum_le_sum_of_subset
  intro p hp
  obtain ⟨hp, h⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hp, h.trans hst⟩

private lemma goodWin_sound (n : ℕ) (hn : n ≤ 1101) (win : List ℕ) (hok : WinOk n win)
    (l h : (ℤ × ℕ)) (i j : ℕ) (u v d : ℤ)
    (hl : loOk l u v) (hh : hiOk h u v) (H : goodWin n win l h i j) :
    2 * mass n u v d ≠ total n := by
  simp only [goodWin, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨hdet, hji⟩, H₁⟩, H₂⟩ := H
  have htp : 0 < twoP := by decide +kernel
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have htot : total n < 2 * 2 ^ n := by
    unfold total; rw [pow_succ]; omega
  by_cases hs : u * (i : ℤ) + v * j ≤ d
  · have h1 := enoughWin_sound (n := n) hdet hl hh win n 0 twoP hn (by omega) hok H₁
    have h2 : 2 ^ n ≤ mass n u v (u * i + v * j) := Nat.le_of_mul_le_mul_left h1 htp
    have hle := h2.trans (mass_mono _ _ _ hs)
    omega
  · let u' := -u - v
    have hd' : 0 < det (mirror h) (mirror l) := by dsimp [det, mirror] at hdet ⊢; linarith
    have hl' : loOk (mirror h) u' v := by dsimp [hiOk, loOk, mirror, u'] at hh ⊢; linarith
    have hh' : hiOk (mirror l) u' v := by dsimp [hiOk, loOk, mirror, u'] at hl ⊢; linarith
    have ht : u' * (i : ℤ) + v * ((i - j : ℕ) : ℤ) ≤ -d - 1 := by
      rw [Nat.cast_sub hji]; dsimp [u']; linarith
    have h1 := enoughWin_sound (n := n) hd' hl' hh' win n 0 twoP hn (by omega) hok H₂
    have h2 : 2 ^ n ≤ mass n u' v (u' * i + v * (i - j : ℕ)) := Nat.le_of_mul_le_mul_left h1 htp
    have hle := h2.trans (mass_mono _ _ _ ht)
    have hr := reflect_mass n (-u) (-v) (-d - 1)
    have hm : mass n u' v (-d - 1) = mass n (-u) (-v) (-d - 1) := by
      simpa [u', sub_eq_add_neg] using hr
    rw [hm] at hle
    have hc := complement n u v d
    omega

private def coverPoints (n : ℕ) (win : List ℕ)
    (ps : List ((ℕ × ℕ) × (ℤ × ℕ))) (l : ℤ × ℕ) : Bool :=
  List.rec (motive := fun _ => (ℤ × ℕ) → Bool)
    (fun left => decide ((n : ℤ) * left.2 ≤ 4 * left.1))
    (fun item _rest ih left =>
      goodWin n win left item.2 item.1.1 item.1.2 && ih item.2)
    ps l

private lemma coverPoints_sound (n : ℕ) (hn : n ≤ 1101) (win : List ℕ) (hok : WinOk n win)
    (ps : List ((ℕ × ℕ) × (ℤ × ℕ))) (l : (ℤ × ℕ)) (u v d : ℤ)
    (hl : loOk l u v) (edge : (n : ℤ) * l.2 ≤ 4 * l.1 → l.1 * v < u * l.2)
    (hv : 0 ≤ v) (cutoff : 4 * u < (n : ℤ) * v)
    (H : coverPoints n win ps l) : 2 * mass n u v d ≠ total n := by
  induction ps generalizing l with
  | nil =>
    have e : decide ((n : ℤ) * l.2 ≤ 4 * l.1) = true := by simpa [coverPoints] using H
    have ht := of_decide_eq_true e
    have ge := mul_le_mul_of_nonneg_right ht hv
    have le := mul_le_mul_of_nonneg_right cutoff.le (Int.natCast_nonneg l.2)
    have he := edge ht
    nlinarith only [ge, le, he]
  | cons p ps ih =>
    obtain ⟨H₁, H₂⟩ := Bool.and_eq_true_iff.mp H
    by_cases hh : hiOk p.2 u v
    · exact goodWin_sound n hn win hok _ _ _ _ u v d hl hh H₁
    · exact ih _ (le_of_not_ge hh) (fun _ => lt_of_not_ge hh) H₂

private def decode (n count bits : ℕ) : List ((ℕ × ℕ) × (ℤ × ℕ)) :=
  let coord := fun (idx : ℕ) =>
    let w := bits >>> (14 * idx)
    (n - w % 16, (w >>> 4) % 1024)
  let gap := fun (x y : ℕ) => (x - y) + (y - x)
  (List.range count).map fun t =>
    let p := coord t
    let q := coord (t + 1)
    let u := if t + 1 < count then gap p.2 q.2 else (n + 3) / 4
    let v := if t + 1 < count then gap p.1 q.1 else 1
    (p, ((u : ℤ), v))

private def buildWinGo (m : ℕ) : ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ)
    (fun w acc => w :: acc)
    (fun _ prev w acc => prev (stepPack w) (w :: acc))
    m

private lemma buildWinGo_ok (m : ℕ) :
    ∀ (t w : ℕ) (acc : List ℕ),
      1 ≤ t → w = packAt t → WinOk (t - 1) acc →
      WinOk (t + m) (buildWinGo m w acc) := by
  induction m with
  | zero =>
    intro t w acc ht hw hacc
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    simpa [buildWinGo, WinOk] using ⟨hw, hacc⟩
  | succ m ih =>
    intro t w acc ht hw hacc
    have hacc' : WinOk t (w :: acc) := by
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      simpa [WinOk] using ⟨hw, hacc⟩
    have hw' : stepPack w = packAt (t + 1) := by rw [hw]; rfl
    have hres := ih (t + 1) (stepPack w) (w :: acc) (by omega) hw' hacc'
    simpa [buildWinGo, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hres

private def checkSpecs (specs : List (ℕ × ℕ)) : ℕ → ℕ → List ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → List ℕ → Bool)
    (fun _ _ _ => true)
    (fun sp _rest ih n w win =>
      coverPoints n win (decode n sp.1 sp.2) ⟨1, 1⟩ &&
      let w1 := stepPack w
      let w2 := stepPack w1
      ih (n + 2) w2 (w2 :: w1 :: win))
    specs

private lemma checkSpecs_sound (specs : List (ℕ × ℕ)) :
    ∀ (n w : ℕ) (win : List ℕ),
      w = packAt n → WinOk n win →
      checkSpecs specs n w win = true →
      ∀ i < specs.length,
        ∃ win' ps, WinOk (n + 2 * i) win' ∧ coverPoints (n + 2 * i) win' ps ⟨1, 1⟩ = true := by
  induction specs with
  | nil => intro _ _ _ _ _ _ i hi; simp at hi
  | cons sp rest ih =>
    intro n w win hw hwin H i hi
    obtain ⟨H1, H2⟩ := Bool.and_eq_true_iff.mp H
    cases i with
    | zero =>
      exact ⟨win, decode n sp.1 sp.2, hwin, H1⟩
    | succ j =>
      have hw1 : stepPack w = packAt (n + 1) := by rw [hw]; rfl
      have hw2 : stepPack (stepPack w) = packAt (n + 2) := by rw [hw1]; rfl
      have hwin2 : WinOk (n + 2) (stepPack (stepPack w) :: stepPack w :: win) :=
        ⟨hw2, hw1, hwin⟩
      have hres := ih (n + 2) (stepPack (stepPack w)) (stepPack (stepPack w) :: stepPack w :: win)
        hw2 hwin2 H2 j (by simpa using hi)
      rwa [show n + 2 + 2 * j = n + 2 * (j + 1) by omega] at hres

private def checkChunk (startN : ℕ) (specs : List (ℕ × ℕ)) : Bool :=
  let w0 := packAt (startN - 28)
  let win := buildWinGo 28 w0 []
  checkSpecs specs startN (win.headD 0) win

private lemma buildWinGo_headD (m : ℕ) :
    ∀ (t w : ℕ) (acc : List ℕ),
      w = packAt t → (buildWinGo m w acc).headD 0 = packAt (t + m) := by
  induction m with
  | zero => intro t w acc hw; simpa [buildWinGo] using hw
  | succ m ih =>
    intro t w acc hw
    have hw' : stepPack w = packAt (t + 1) := by rw [hw]; rfl
    have hres := ih (t + 1) (stepPack w) (w :: acc) hw'
    simpa [buildWinGo, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hres

private lemma checkChunk_sound (startN : ℕ) (specs : List (ℕ × ℕ)) (hs : 29 ≤ startN)
    (H : checkChunk startN specs = true) :
    ∀ i < specs.length,
      ∃ win' ps, WinOk (startN + 2 * i) win' ∧ coverPoints (startN + 2 * i) win' ps ⟨1, 1⟩ = true := by
  have hwin : WinOk startN (buildWinGo 28 (packAt (startN - 28)) []) := by
    have h := buildWinGo_ok 28 (startN - 28) (packAt (startN - 28)) [] (by omega) rfl (by simp [WinOk])
    rwa [Nat.sub_add_cancel (by omega)] at h
  have hhead : (buildWinGo 28 (packAt (startN - 28)) []).headD 0 = packAt startN := by
    have h := buildWinGo_headD 28 (startN - 28) (packAt (startN - 28)) [] rfl
    rwa [Nat.sub_add_cancel (by omega)] at h
  exact checkSpecs_sound specs startN _ _ hhead hwin H


private def specs_0 : List (ℕ × ℕ) := [
  (139, 0x158133c157134015613441551348154134c15313501511354150135814f135c14e136014d136414c136814b136c14a137014913741481378147137c146138014513841441388143138c14213901411394140139813f139c13e13a013d13a413c13a813b13ac13a13b013913b413813b813713bc13613c013413c413313c813213cc13113d013013d412f13d812e13dc12d13e012c13e412b13e812a13ec12813f012713f412613f812513fc124140012314041221408120140c11f141011e141411d1418131241c11a142011914241181428117142c11614301283434115143811a243c11414401172491914144411834481185),
  (140, 0x33c159134015813441571348156134c155135015413541521358151135c150136014f136414e136814d136c14c137014b137414a1378149137c148138014713841461388145138c144139014313941421398141139c14013a013f13a413e13a813d13ac13c13b013b13b413a13b813913bc13813c013613c413513c813413cc13313d013213d413113d813013dc12f13e012e13e412d13e812c13ec12b13f012913f412813f812713fc126140012514041241408123140c1211410120141411f141811e141c131242011b142411a1428119142c118143011714341293438116143c11b2440115144411824959151448119344c1195),
  (140, 0x34015a13441591348158134c157135015613541551358153135c15213601511364150136814f136c14e137014d137414c137814b137c14a138014913841481388147138c146139014513941441398143139c14213a014113a414013a813f13ac13e13b013d13b413c13b813b13bc13a13c013913c413713c813613cc13513d013413d413313d813213dc13113e013013e412f13e812e13ec12d13f012c13f412a13f812913fc128140012714041261408125140c124141012214141211418120141c11f1420132242411c142811b142c11a143011914341181438132443c117144011c244411614481192499916144c11a345011a5),
  (141, 0x15c134415b134815a134c159135015813541571358155135c154136015313641521368151136c150137014f137414e137814d137c14c138014b138414a1388149138c148139014713941461398145139c14413a014313a414213a814113ac14013b013f13b413e13b813d13bc13c13c013b13c413a13c813813cc13713d013613d413513d813413dc13313e013213e413113e813013ec12f13f012e13f412d13f812b13fc12a140012914041281408127140c126141012514141231418122141c1211420120142411e142811d142c11c143011b143411a1438119143c12a3440118144411d2448117144c11a24a9d17145011b345411b5),
  (139, 0x15d134815c134c15b135015a13541591358158135c156136015513641541368153136c15213701511374150137814f137c14e138014d138414c138814b138c14a139014913941481398147139c14613a014513a414413a814313ac14213b014113b414013b813f13bc13e13c013d13c413c13c813b13cc13913d013813d413713d813613dc13513e013413e413313e813213ec13113f013013f412f13f812e13fc12c140012b140412a1408129140c128141012714141261418124141c12314201221424121142811f142c11e143011d143411c143811b143c11a144012b3444119144811e244c118145011b245411c345811c5),
  (140, 0x34815e134c15d135015c135415b135815a135c159136015713641561368155136c154137015313741521378151137c150138014f138414e138814d138c14c139014b139414a1398149139c14813a014713a414613a814513ac14413b014313b414213b814113bc14013c013f13c413e13c813d13cc13c13d013a13d413913d813813dc13713e013613e413513e813413ec13313f013213f413113f813013fc12f140012d140412c140812b140c12a141012914141281418127141c125142012414241231428122142c120143011f143411e143811d143c11c144011b144412c344811a144c11f2450119145411c245811d345c11d5),
  (140, 0x34c15f135015e135415d135815c135c15b136015a13641581368157136c156137015513741541378153137c15213801511384150138814f138c14e139014d139414c139814b139c14a13a014913a414813a814713ac14613b014513b414413b814313bc14213c014113c414013c813f13cc13e13d013d13d413b13d813a13dc13913e013813e413713e813613ec13513f013413f413313f813213fc1311400130140412e140812d140c12c141012b141412a1418129141c127142012614241251428124142c12314301211434120143811f143c11e144011d144411c144812d344c11b1450120245411a145811d245c11e346011e5),
  (141, 0x1611350160135415f135815e135c15d136015c136415b1368159136c158137015713741561378155137c154138015313841521388151138c150139014f139414e139814d139c14c13a014b13a414a13a814913ac14813b014713b414613b814513bc14413c014313c414213c814113cc14013d013f13d413e13d813c13dc13b13e013a13e413913e813813ec13713f013613f413513f813413fc13314001321404131140812f140c12e141012d141412c141812b141c12a142012814241271428126142c125143012414341221438121143c120144011f144411e144811d144c12e345011c1454121245811b145c11e246011f346411f5)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_0 : checkChunk 552 specs_0 = true := by decide +kernel

private def specs_1 : List (ℕ × ℕ) := [
  (141, 0x16213541611358160135c15f136015e136415d136815b136c15a137015913741581378157137c156138015513841541388153138c15213901511394150139814f139c14e13a014d13a414c13a814b13ac14a13b014913b414813b814713bc14613c014513c414413c814313cc14213d014113d414013d813e13dc13d13e013c13e413b13e813a13ec13913f013813f413713f813613fc135140013414041331408131140c130141012f141412e141812d141c12c142012b14241291428128142c127143012614341251438123143c12214401211444120144811f144c11e1450126245411d1458122245c11c146011f246412034681205),
  (142, 0x3541631358162135c1611360160136415f136815e136c15c137015b137415a1378159137c158138015713841561388155138c154139015313941521398151139c15013a014f13a414e13a814d13ac14c13b014b13b414a13b814913bc14813c014713c414613c814513cc14413d014313d414213d814113dc13f13e013e13e413d13e813c13ec13b13f013a13f413913f813813fc137140013614041351408134140c13214101311414130141812f141c12e142012d142412c142812a142c129143012814341271438126143c124144012314441221448121144c120145011f1454127245811e145c123246011d14641202468121346c1215),
  (142, 0x358164135c163136016213641611368160136c15f137015d137415c137815b137c15a138015913841581388157138c156139015513941541398153139c15213a015113a415013a814f13ac14e13b014d13b414c13b814b13bc14a13c014913c414813c814713cc14613d014513d414413d814313dc14213e014013e413f13e813e13ec13d13f013c13f413b13f813a13fc139140013814041371408136140c135141013314141321418131141c130142012f142412e142812d142c12b143012a14341291438128143c127144012514441241448123144c122145012114541201458128245c11f1460124246411e1468121246c12234701225),
  (143, 0x166135c165136016413641631368162136c1611370160137415e137815d137c15c138015b138415a1388159138c158139015713941561398155139c15413a015313a415213a815113ac15013b014f13b414e13b814d13bc14c13c014b13c414a13c814913cc14813d014713d414613d814513dc14413e014313e414113e814013ec13f13f013e13f413d13f813c13fc13b140013a14041391408138140c137141013614141341418133141c13214201311424130142812f142c12e143012c143412b143812a143c129144012814441261448125144c124145012314541221458121145c12924601201464125246811f146c122247012334741235),
  (143, 0x167136016613641651368164136c16313701621374160137815f137c15e138015d138415c138815b138c15a139015913941581398157139c15613a015513a415413a815313ac15213b015113b415013b814f13bc14e13c014d13c414c13c814b13cc14a13d014913d414813d814713dc14613e014513e414413e814213ec14113f014013f413f13f813e13fc13d140013c140413b140813a140c139141013814141371418135141c134142013314241321428131142c130143012f143412d143812c143c12b144012a14441291448127144c126145012514541241458123145c122146012a24641211468126246c1201470123247412434781245),
  (144, 0x36016813641671368166136c165137016413741631378161137c160138015f138415e138815d138c15c139015b139415a1398159139c15813a015713a415613a815513ac15413b015313b415213b815113bc15013c014f13c414e13c814d13cc14c13d014b13d414a13d814913dc14813e014713e414613e814513ec14313f014213f414113f814013fc13f140013e140413d140813c140c13b141013a14141391418138141c136142013514241341428133142c13214301311434130143812e143c12d144012c144412b144812a144c128145012714541261458125145c1241460123146412b2468122146c127247012114741242478125347c1255),
  (144, 0x3641691368168136c167137016613741651378164137c16213801611384160138815f138c15e139015d139415c139815b139c15a13a015913a415813a815713ac15613b015513b415413b815313bc15213c015113c415013c814f13cc14e13d014d13d414c13d814b13dc14a13e014913e414813e814713ec14613f014413f414313f814213fc1411400140140413f140813e140c13d141013c141413b141813a141c139142013714241361428135142c134143013314341321438131143c12f144012e144412d144812c144c12b145012914541281458127145c12614601251464124146812c246c123147012824741221478125247c12634801265),
  (145, 0x16b136816a136c169137016813741671378166137c165138016313841621388161138c160139015f139415e139815d139c15c13a015b13a415a13a815913ac15813b015713b415613b815513bc15413c015313c415213c815113cc15013d014f13d414e13d814d13dc14c13e014b13e414a13e814913ec14813f014613f414513f814413fc143140014214041411408140140c13f141013e141413d141813c141c13b142013a14241381428137142c136143013514341341438133143c1321440130144412f144812e144c12d1450143245412a1458129145c128146012714641261468125146c12d247012414741292478123147c126248012734841275)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_1 : checkChunk 568 specs_1 = true := by decide +kernel

private def specs_2 : List (ℕ × ℕ) := [
  (145, 0x16c136c16b137016a13741691378168137c167138016513841641388163138c16213901611394160139815f139c15e13a015d13a415c13a815b13ac15a13b015913b415813b815713bc15613c015513c415413c815313cc15213d015113d415013d814f13dc14e13e014d13e414c13e814b13ec14a13f014913f414713f814613fc145140014414041431408142140c1411410140141413f141813e141c13d142013c142413b1428139142c138143013714341361438135143c134144013314441311448130144c12f145012e1454143245812b145c12a146012914641281468127146c126147012e2474125147812a247c1241480127248412834881285),
  (146, 0x36c16d137016c137416b137816a137c169138016813841661388165138c164139016313941621398161139c16013a015f13a415e13a815d13ac15c13b015b13b415a13b815913bc15813c015713c415613c815513cc15413d015313d415213d815113dc15013e014f13e414e13e814d13ec14c13f014b13f414a13f814813fc147140014614041451408144140c143141014214141411418140141c13f142013e142413d142813c142c13a143013914341381438137143c136144013514441341448132144c1311450130145412f145812d145c12c146012b146412a1468129146c1281470127147412f2478126147c12b248012514841282488129348c1295),
  (146, 0x37016e137416d137816c137c16b138016a13841691388167138c166139016513941641398163139c16213a016113a416013a815f13ac15e13b015d13b415c13b815b13bc15a13c015913c415813c815713cc15613d015513d415413d815313dc15213e015113e415013e814f13ec14e13f014d13f414c13f814b13fc149140014814041471408146140c145141014414141431418142141c1411420140142413f142813e142c13d143013b143413a1438139143c138144013714441361448135144c133145013214541311458130145c12e146012d146412c146812b146c12a147012914741281478130247c127148012c24841261488129248c12a349012a5),
  (147, 0x170137416f137816e137c16d138016c138416b138816a138c168139016713941661398165139c16413a016313a416213a816113ac16013b015f13b415e13b815d13bc15c13c015b13c415a13c815913cc15813d015713d415613d815513dc15413e015313e415213e815113ec15013f014f13f414e13f814d13fc14c140014a14041491408148140c147141014614141451418144141c143142014214241411428140142c13f143013d143413c143813b143c13a144013914441381448137144c135145013414541331458132145c131146012f146412e146812d146c12c147012b147412a1478129147c1312480128148412d2488127148c12a249012b349412b5),
  (147, 0x1711378170137c16f138016e138416d138816c138c16a139016913941681398167139c16613a016513a416413a816313ac16213b016113b416013b815f13bc15e13c015d13c415c13c815b13cc15a13d015913d415813d815713dc15613e015513e415413e815313ec15213f015113f415013f814f13fc14e140014d140414b140814a140c149141014814141471418146141c145142014414241431428142142c1411430140143413e143813d143c13c144013b144413a1448139144c138145013614541351458134145c13314601321464130146812f146c12e147012d147412c147812b147c12a14801322484129148812e248c128149012b249412c349812c5),
  (148, 0x378172137c1711380170138416f138816e138c16d139016b139416a1398169139c16813a016713a416613a816513ac16413b016313b416213b816113bc16013c015f13c415e13c815d13cc15c13d015b13d415a13d815913dc15813e015713e415613e815513ec15413f015313f415213f815113fc150140014f140414e140814c140c14b141014a14141491418148141c147142014614241451428144142c14314301421434141143813f143c13e144013d144413c144813b144c13a145013914541371458136145c135146013414641331468131146c130147012f147412e147812d147c12c148012b1484133248812a148c12f2490129149412c249812d349c12d5),
  (148, 0x37c173138017213841711388170138c16f139016e139416c139816b139c16a13a016913a416813a816713ac16613b016513b416413b816313bc16213c016113c416013c815f13cc15e13d015d13d415c13d815b13dc15a13e015913e415813e815713ec15613f015513f415413f815313fc15214001511404150140814e140c14d141014c141414b141814a141c149142014814241471428146142c145143014414341431438142143c140144013f144413e144813d144c13c145013b145413a1458138145c137146013614641351468134146c13214701311474130147812f147c12e148012d148412c1488134248c12b1490130249412a149812d249c12e34a012e5),
  (149, 0x175138017413841731388172138c1711390170139416f139816d139c16c13a016b13a416a13a816913ac16813b016713b416613b816513bc16413c016313c416213c816113cc16013d015f13d415e13d815d13dc15c13e015b13e415a13e815913ec15813f015713f415613f815513fc154140015314041521408151140c14f141014e141414d141814c141c14b142014a14241491428148142c147143014614341451438144143c14314401411444140144813f144c13e145013d145413c145813b145c139146013814641371468136146c135147013314741321478131147c130148012f148412e148812d148c135249012c1494131249812b149c12e24a012f34a412f5)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_2 : checkChunk 584 specs_2 = true := by decide +kernel

private def specs_3 : List (ℕ × ℕ) := [
  (149, 0x17613841751388174138c173139017213941711398170139c16e13a016d13a416c13a816b13ac16a13b016913b416813b816713bc16613c016513c416413c816313cc16213d016113d416013d815f13dc15e13e015d13e415c13e815b13ec15a13f015913f415813f815713fc156140015514041541408153140c1521410150141414f141814e141c14d142014c142414b142814a142c149143014814341471438146143c145144014414441421448141144c140145013f145413e145813d145c13c146013a14641391468138146c137147013614741341478133147c13214801311484130148812f148c12e1490136249412d1498132249c12c14a012f24a413034a81305),
  (150, 0x3841771388176138c175139017413941731398172139c17013a016f13a416e13a816d13ac16c13b016b13b416a13b816913bc16813c016713c416613c816513cc16413d016313d416213d816113dc16013e015f13e415e13e815d13ec15c13f015b13f415a13f815913fc158140015714041561408155140c154141015314141511418150141c14f142014e142414d142814c142c14b143014a14341491438148143c147144014614441451448143144c14214501411454140145813f145c13e146013d146413b146813a146c139147013814741371478135147c134148013314841321488131148c130149012f1494137249812e149c13324a012d14a413024a813134ac1315),
  (150, 0x388178138c177139017613941751398174139c17313a017113a417013a816f13ac16e13b016d13b416c13b816b13bc16a13c016913c416813c816713cc16613d016513d416413d816313dc16213e016113e416013e815f13ec15e13f015d13f415c13f815b13fc15a140015914041581408157140c156141015514141541418152141c1511420150142414f142814e142c14d143014c143414b143814a143c149144014814441471448146144c144145014314541421458141145c140146013f146413e146813c146c13b147013a14741391478138147c136148013514841341488133148c132149013114941301498138249c12f14a013424a412e14a813124ac13234b01325),
  (152, 0x5e84e305e44e405e04e505dc4e605d84e705d44e805d04e905c84ea05c44eb05c04ec05bc4ed05b84ee05b44ef05b04f005ac4f105a84f205a44f305a04f4059c4f505984f605944f705904f8058c4f905884fa05844fb05804fc057c4fd05784fe05744ff0570500056c501056850205645030560504055c50505585060554507054c5080548509054450a054050b053c50c053850d053450e053050f052c510052851105245120520513051c51405145150510516050c51705085180504519050051a04fc51b04f451c04f051d04ec51e04e851f04e452004dc52104d852204d452304d052404cc52504c852604c452704e4928051d13014a413524a812f14ac13224b013334b41335),
  (152, 0x5ec4e405e84e505e44e605e04e705dc4e805d84e905d44ea05cc4eb05c84ec05c44ed05c04ee05bc4ef05b84f005b44f105b04f205ac4f305a84f405a44f505a04f6059c4f705984f805944f905904fa058c4fb05884fc05844fd05804fe057c4ff057850005745010570502056c503056850405645050560506055c50705585080550509054c50a054850b054450c054050d053c50e053850f05345100530511052c512052851305245140520515051851605145170510518050c519050851a050451b050051c04f851d04f451e04f051f04ec52004e852104e052204dc52304d852404d452504d052604cc52704c852804e8929052113114a813624ac13014b013324b413434b81345),
  (153, 0xe405f04e505ec4e605e84e705e44e805e04e905dc4ea05d44eb05d04ec05cc4ed05c84ee05c44ef05c04f005bc4f105b84f205b44f305b04f405ac4f505a84f605a44f705a04f8059c4f905984fa05944fb05904fc058c4fd05884fe05844ff0580500057c501057850205745030570504056c505056850605645070560508055c509055450a055050b054c50c054850d054450e054050f053c510053851105345120530513052c51405285150520516051c51705185180514519051051a050c51b050851c050451d04fc51e04f851f04f452004f052104ec52204e452304e052404dc52504d852604d452704d052804cc52904ec92a0504d3214ac13724b013114b413424b813534bc1355),
  (153, 0xe505f44e605f04e705ec4e805e84e905e44ea05e04eb05d84ec05d44ed05d04ee05cc4ef05c84f005c44f105c04f205bc4f305b84f405b44f505b04f605ac4f705a84f805a44f905a04fa059c4fb05984fc05944fd05904fe058c4ff058850005845010580502057c503057850405745050570506056c50705685080564509055c50a055850b055450c055050d054c50e054850f05445100540511053c512053851305345140530515052c51605245170520518051c519051851a051451b051051c050c51d050851e050051f04fc52004f852104f4522055492304e852404e452504e052604dc52704d852804d452904d052a04f092b0508d3314b013824b413214b813524bc13634c01365)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_3 : checkChunk 600 specs_3 = true := by decide +kernel

private def specs_4 : List (ℕ × ℕ) := [
  (154, 0x5fc4e605f84e705f44e805f04e905ec4ea05e84eb05e44ec05dc4ed05d84ee05d44ef05d04f005cc4f105c84f205c44f305c04f405bc4f505b84f605b44f705b04f805ac4f905a84fa05a44fb05a04fc059c4fd05984fe05944ff0590500058c501058850205845030580504057c505057850605745070570508056c509056850a056050b055c50c055850d055450e055050f054c510054851105445120540513053c51405385150534516053051705285180524519052051a051c51b051851c051451d051051e050c51f0504520050052104fc52204f8523055492404ec52504e852604e452704e052804dc52904d852a04d452b04f492c050cd3414b413924b813314bc13624c013734c41375),
  (154, 0x6004e705fc4e805f84e905f44ea05f04eb05ec4ec05e84ed05e04ee05dc4ef05d84f005d44f105d04f205cc4f305c84f405c44f505c04f605bc4f705b84f805b44f905b04fa05ac4fb05a84fc05a44fd05a04fe059c4ff059850005945010590502058c503058850405845050580506057c50705785080574509057050a056c50b056450c056050d055c50e055850f05545100550511054c512054851305445140540515053c51605385170534518052c519052851a052451b052051c051c51d051851e051451f050c52005085210504522050052304fc52404f452504f052604ec52704e852804e452904e052a04dc52b04d852c04f892d0510d3514b813a24bc13414c013724c413834c81385),
  (155, 0xe706044e806004e905fc4ea05f84eb05f44ec05f04ed05e84ee05e44ef05e04f005dc4f105d84f205d44f305d04f405cc4f505c84f605c44f705c04f805bc4f905b84fa05b44fb05b04fc05ac4fd05a84fe05a44ff05a0500059c501059850205945030590504058c505058850605845070580508057c509057850a057450b057050c056850d056450e056050f055c510055851105545120550513054c514054851505445160540517053c5180538519053051a052c51b052851c052451d052051e051c51f05185200510521050c52205085230504524050052504f852604f452704f052804ec52904e852a04e452b04e052c04dc52d04fc92e0514d3614bc13b24c013514c413824c813934cc1395),
  (155, 0xe806084e906044ea06004eb05fc4ec05f84ed05f44ee05ec4ef05e84f005e44f105e04f205dc4f305d84f405d44f505d04f605cc4f705c84f805c44f905c04fa05bc4fb05b84fc05b44fd05b04fe05ac4ff05a850005a450105a0502059c503059850405945050590506058c50705885080584509058050a057c50b057850c057450d056c50e056850f05645100560511055c512055851305545140550515054c516054851705445180540519053c51a053451b053051c052c51d052851e052451f0520520051c52105145220510523050c5240508525050452604fc52704f852804f452904f052a04ec52b04e852c04e452d04e052e050092f0518d3714c013c24c413614c813924cc13a34d013a5),
  (156, 0x6104e9060c4ea06084eb06044ec06004ed05fc4ee05f84ef05f04f005ec4f105e84f205e44f305e04f405dc4f505d84f605d44f705d04f805cc4f905c84fa05c44fb05c04fc05bc4fd05b84fe05b44ff05b050005ac50105a850205a450305a0504059c505059850605945070590508058c509058850a058450b058050c057c50d057850e057050f056c510056851105645120560513055c514055851505545160550517054c5180548519054451a054051b053851c053451d053051e052c51f052852005245210520522051852305145240510525050c5260508527050052804fc52904f852a04f452b04f052c04ec52d04e852e04e452f0504930051cd3814c413d24c813714cc13a24d013b34d413b5),
  (156, 0x6144ea06104eb060c4ec06084ed06044ee06004ef05fc4f005f44f105f04f205ec4f305e84f405e44f505e04f605dc4f705d84f805d44f905d04fa05cc4fb05c84fc05c44fd05c04fe05bc4ff05b850005b450105b050205ac50305a850405a450505a0506059c50705985080594509059050a058c50b058850c058450d058050e057c50f05745100570511056c512056851305645140560515055c516055851705545180550519054c51a054851b054451c053c51d053851e053451f0530520052c52105285220524523051c524051852505145260510527050c5280504529050052a04fc52b04f852c04f452d04f052e04ec52f04e853005089310520d3914c813e24cc13814d013b24d413c34d813c5),
  (157, 0xea06184eb06144ec06104ed060c4ee06084ef06044f005fc4f105f84f205f44f305f04f405ec4f505e84f605e44f705e04f805dc4f905d84fa05d44fb05d04fc05cc4fd05c84fe05c44ff05c050005bc50105b850205b450305b050405ac50505a850605a450705a0508059c509059850a059450b059050c058c50d058850e058450f057c510057851105745120570513056c514056851505645160560517055c5180558519055451a055051b054c51c054851d054051e053c51f053852005345210530522052c52305285240520525051c526051852705145280510529050852a050452b050052c04fc52d04f852e04f452f04f053004ec531050c9320524d3a14cc13f24d013914d413c24d813d34dc13d5)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_4 : checkChunk 614 specs_4 = true := by decide +kernel

private def specs_5 : List (ℕ × ℕ) := [
  (157, 0xeb061c4ec06184ed06144ee06104ef060c4f006084f106004f205fc4f305f84f405f44f505f04f605ec4f705e84f805e44f905e04fa05dc4fb05d84fc05d44fd05d04fe05cc4ff05c850005c450105c050205bc50305b850405b450505b050605ac50705a850805a450905a050a059c50b059850c059450d059050e058c50f05885100580511057c512057851305745140570515056c516056851705645180560519055c51a055851b055451c055051d054c51e054451f0540520053c521053852205345230530524052c52505245260520527051c5280518529051452a050c52b050852c050452d050052e04fc52f04f853004f453104f053205109330528d3b14d014024d413a14d813d24dc13e34e013e5),
  (158, 0x6244ec06204ed061c4ee06184ef06144f006104f1060c4f206044f306004f405fc4f505f84f605f44f705f04f805ec4f905e84fa05e44fb05e04fc05dc4fd05d84fe05d44ff05d050005cc50105c850205c450305c050405bc50505b850605b450705b050805ac50905a850a05a450b05a050c059c50d059850e059450f0590510058c51105845120580513057c514057851505745160570517056c5180568519056451a056051b055c51c055851d055451e054c51f054852005445210540522053c523053852405345250530526052852705245280520529051c52a051852b051052c050c52d050852e050452f050053004fc53104f853204f45330514934052cd3c14d414124d813b14dc13e24e013f34e413f5),
  (158, 0x6284ed06244ee06204ef061c4f006184f106144f206104f306084f406044f506004f605fc4f705f84f805f44f905f04fa05ec4fb05e84fc05e44fd05e04fe05dc4ff05d850005d450105d050205cc50305c850405c450505c050605bc50705b850805b450905b050a05ac50b05a850c05a450d05a050e059c50f059851005945110590512058851305845140580515057c516057851705745180570519056c51a056851b056451c056051d055c51e055851f0550520054c521054852205445230540524053c52505385260534527052c5280528529052452a052052b051c52c051452d051052e050c52f05085300504531050053204fc53304f853405189350530d3d14d814224dc13c14e013f24e414034e81405),
  (159, 0xed062c4ee06284ef06244f006204f1061c4f206184f306144f4060c4f506084f606044f706004f805fc4f905f84fa05f44fb05f04fc05ec4fd05e84fe05e44ff05e050005dc50105d850205d450305d050405cc50505c850605c450705c050805bc50905b850a05b450b05b050c05ac50d05a850e05a450f05a0510059c51105985120594513058c514058851505845160580517057c5180578519057451a057051b056c51c056851d056451e056051f055c52005545210550522054c523054852405445250540526053c52705385280530529052c52a052852b052452c052052d051852e051452f0510530050c53105085320504533050053404fc535051c936055113e14dc14324e013d14e414024e814134ec1415),
  (159, 0xee06304ef062c4f006284f106244f206204f3061c4f406144f506104f6060c4f706084f806044f906004fa05fc4fb05f84fc05f44fd05f04fe05ec4ff05e850005e450105e050205dc50305d850405d450505d050605cc50705c850805c450905c050a05bc50b05b850c05b450d05b050e05ac50f05a851005a451105a0512059c51305985140590515058c516058851705845180580519057c51a057851b057451c057051d056c51e056851f05645200560521055852205545230550524054c525054852605445270540528053c529053452a053052b052c52c052852d052452e051c52f051853005145310510532050c5330508534050453505005360520937055513f14e014424e413e14e814124ec14234f01425),
  (160, 0x6384ef06344f006304f1062c4f206284f306244f406204f506184f606144f706104f8060c4f906084fa06044fb06004fc05fc4fd05f84fe05f44ff05f050005ec50105e850205e450305e050405dc50505d850605d450705d050805cc50905c850a05c450b05c050c05bc50d05b850e05b450f05b051005ac51105a851205a451305a0514059c51505945160590517058c5180588519058451a058051b057c51c057851d057451e057051f056c52005685210564522055c523055852405545250550526054c52705485280544529054052a053852b053452c053052d052c52e052852f0520530051c531051853205145330510534050c535050853605045370524938055914014e414524e813f14ec14224f014334f41435),
  (159, 0x18f13c018e13c418d13c818c13cc18b13d018a13d418913d818713dc18613e018513e418413e818313ec18213f018113f418013f817f13fc17e140017d140417c140817b140c17a141017914141781418177141c176142017514241741428173142c17214301711434170143816f143c16e144016d144416c144816b144c16a145016914541671458166145c165146016414641631468162146c1611470160147415f147815e147c15d148015c148415b148815a148c158149015714941561498155149c15414a015314a415214a815114ac14f14b014e14b414d14b814c14bc14b14c014914c414814c814714cc14614d014514d414414d814314dc14214e014a24e414824e814624ec14014f014324f414434f81445)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_5 : checkChunk 628 specs_5 = true := by decide +kernel

private def specs_6 : List (ℕ × ℕ) := [
  (160, 0x3c019013c418f13c818e13cc18d13d018c13d418b13d818a13dc18813e018713e418613e818513ec18413f018313f418213f818113fc180140017f140417e140817d140c17c141017b141417a1418179141c178142017714241761428175142c174143017314341721438171143c170144016f144416e144816d144c16c145016b145416a1458168145c167146016614641651468164146c163147016214741611478160147c15f148015e148415d148815c148c15b149015914941581498157149c15614a015514a415414a815314ac15214b015014b414f14b814e14bc14d14c014c14c414a14c814914cc14814d014714d414614d814514dc14414e014314e414b24e814924ec14724f014114f414424f814534fc1455),
  (161, 0xf106444f206404f3063c4f406384f506344f606304f706284f806244f906204fa061c4fb06184fc06144fd06104fe060c4ff06085000604501060050205fc50305f850405f450505f050605ec50705e850805e450905e050a05dc50b05d850c05d450d05d050e05cc50f05c851005c451105c051205bc51305b851405b451505b051605ac51705a451805a0519059c51a059851b059451c059051d058c51e058851f05845200580521057c522057852305745240570525056852605645270560528055c529055852a055452b055052c054852d054452e054052f053c5300538531059c932052c533052853405245350520536051c537058cd4614e014514e414414e814c24ec14a24f014824f414214f814524fc14635001465),
  (162, 0x64c4f206484f306444f406404f5063c4f606384f706344f8062c4f906284fa06244fb06204fc061c4fd06184fe06144ff0610500060c50106085020604503060050405fc50505f850605f450705f050805ec50905e850a05e450b05e050c05dc50d05d850e05d450f05d051005cc51105c851205c451305c051405bc51505b851605b451705b051805a851905a451a05a051b059c51c059851d059451e059051f058c520058852105845220580523057c52405785250574526056c52705685280564529056052a055c52b055852c055452d054c52e054852f05445300540531053c53205345330530534052c5350528536052453705205380554939051853a051453b051055e44f014b24f414924f814314fc146250014735041475),
  (162, 0x6504f3064c4f406484f506444f606404f7063c4f806384f906304fa062c4fb06284fc06244fd06204fe061c4ff061850006145010610502060c50306085040604505060050605fc50705f850805f450905f050a05ec50b05e850c05e450d05e050e05dc50f05d851005d451105d051205cc51305c851405c451505c051605bc51705b851805b451905ac51a05a851b05a451c05a051d059c51e059851f05945200590521058c522058852305845240580525057c52605785270570528056c529056852a056452b056052c055c52d055852e055052f054c530054853105445320540533053853405345350530536052c53705285380524539055893a051c53b051853c051455f44f414c24f814a24fc1441500147250414835081485),
  (163, 0xf306544f406504f5064c4f606484f706444f806404f9063c4fa06344fb06304fc062c4fd06284fe06244ff0620500061c501061850206145030610504060c50506085060604507060050805fc50905f850a05f450b05f050c05ec50d05e850e05e450f05e051005dc51105d851205d451305d051405cc51505c851605c451705c051805bc51905b851a05b051b05ac51c05a851d05a451e05a051f059c520059852105945220590523058c52405885250584526058052705785280574529057052a056c52b056852c056452d056052e055c52f05545300550531054c53205485330544534053c535053853605345370530538052c539056893a055c93b052053c051c53d051855734f814d24fc14b250014515041482508149350c1495),
  (163, 0xf406584f506544f606504f7064c4f806484f906444fa063c4fb06384fc06344fd06304fe062c4ff062850006245010620502061c503061850406145050610506060c50706085080604509060050a05fc50b05f850c05f450d05f050e05ec50f05e851005e451105e051205dc51305d851405d451505d051605cc51705c851805c451905c051a05bc51b05b451c05b051d05ac51e05a851f05a452005a0521059c522059852305945240590525058c52605885270584528057c529057852a057452b057052c056c52d056852e056452f0560530055853105545320550533054c53405485350540536053c53705385380534539053053a056c93b056093c052453d052053e051c55834fc14e250014c25041461508149250c14a351014a5),
  (164, 0x6604f5065c4f606584f706544f806504f9064c4fa06484fb06404fc063c4fd06384fe06344ff0630500062c501062850206245030620504061c505061850606145070610508060c509060850a060450b060050c05fc50d05f850e05f450f05f051005ec51105e851205e451305e051405dc51505d851605d451705d051805cc51905c851a05c451b05bc51c05b851d05b451e05b051f05ac52005a852105a452205a0523059c524059852505945260590527058c5280588529058052a057c52b057852c057452d057052e056c52f05685300564531055c532055853305545340550535054c53605445370540538053c539053853a053453b057093c056493d052853e052453f0520559350014f250414d2508147150c14a251014b351414b5)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_6 : checkChunk 642 specs_6 = true := by decide +kernel

private def specs_7 : List (ℕ × ℕ) := [
  (164, 0x6644f606604f7065c4f806584f906544fa06504fb064c4fc06444fd06404fe063c4ff063850006345010630502062c503062850406245050620506061c50706185080614509061050a060c50b060850c060450d060050e05fc50f05f851005f451105f051205ec51305e851405e451505e051605dc51705d851805d451905d051a05cc51b05c851c05c051d05bc51e05b851f05b452005b052105ac52205a852305a452405a0525059c526059852705945280590529058c52a058452b058052c057c52d057852e057452f0570530056c53105685320560533055c53405585350554536055053705485380544539054053a053c53b053853c057493d056893e052c53f0528540052455a3504150250814e250c148151014b251414c351814c5),
  (165, 0xf606684f706644f806604f9065c4fa06584fb06544fc06504fd06484fe06444ff0640500063c501063850206345030630504062c505062850606245070620508061c509061850a061450b061050c060c50d060850e060450f060051005fc51105f851205f451305f051405ec51505e851605e451705e051805dc51905d851a05d451b05d051c05cc51d05c451e05c051f05bc52005b852105b452205b052305ac52405a852505a452605a0527059c5280598529059452a059052b058852c058452d058052e057c52f057853005745310570532056c53305645340560535055c53605585370554538054c539054853a054453b054053c053c53d057893e056c93f0530540052c541052855b3508151250c14f2510149151414c251814d351c14d5),
  (165, 0xf7066c4f806684f906644fa06604fb065c4fc06584fd06504fe064c4ff064850006445010640502063c503063850406345050630506062c50706285080624509062050a061c50b061850c061450d061050e060c50f06085100604511060051205fc51305f851405f451505f051605ec51705e851805e451905e051a05dc51b05d851c05d451d05d051e05c851f05c452005c052105bc52205b852305b452405b052505ac52605a852705a452805a0529059c52a059852b059452c058c52d058852e058452f0580530057c531057853205745330570534056853505645360560537055c5380558539055053a054c53b054853c054453d054053e057c93f057094005345410530542052c55c350c1522510150251414a151814d251c14e352014e5),
  (167, 0x19d13e019c13e419b13e819a13ec19913f019813f419713f819513fc194140019314041921408191140c190141018f141418e141818d141c18c142018b142418a1428189142c188143018714341861438185143c184144018314441821448181144c180145017f145417e145817d145c17c146017b146417a1468179146c178147017714741761478175147c173148017214841711488170148c16f149016e149416d149816c149c16b14a016a14a416914a816814ac16714b016614b416414b816314bc16214c016114c416014c815f14cc15e14d015d14d415b14d815a14dc15914e015814e415714e815514ec15414f015314f415214f815114fc160250015d250416735385420534543053055d35101532514151251814b151c14e252014f352414f5),
  (166, 0x6784f906744fa06704fb066c4fc06684fd06644fe06604ff065850006545010650502064c503064850406445050640506063c50706385080634509063050a062c50b062850c062450d062050e061c50f061851006145110610512060c51306085140604515060051605fc51705f851805f451905f051a05ec51b05e851c05e451d05e051e05dc51f05d852005d052105cc52205c852305c452405c052505bc52605b852705b452805b052905ac52a05a852b05a452c05a052d059c52e059452f0590530058c531058853205845330580534057c53505785360570537056c5380568539056453a056053b055853c055453d055053e054c53f054854005849410578942056c9430538544053455e35141542518152251c14c152014f252415035281505),
  (167, 0xf9067c4fa06784fb06744fc06704fd066c4fe06684ff0664500065c501065850206545030650504064c505064850606445070640508063c509063850a063450b063050c062c50d062850e062450f0620510061c511061851206145130610514060c51506085160604517060051805fc51905f851a05f451b05f051c05ec51d05e851e05e451f05e052005dc52105d452205d052305cc52405c852505c452605c052705bc52805b852905b452a05b052b05ac52c05a852d05a452e05a052f059853005945310590532058c533058853405845350580536057c53705745380570539056c53a056853b056453c055c53d055853e055453f0550540054c5410588942057c9430570944053c545053855f3518155251c153252014d15241502528151352c1515),
  (167, 0xfa06804fb067c4fc06784fd06744fe06704ff066c50006645010660502065c503065850406545050650506064c50706485080644509064050a063c50b063850c063450d063050e062c50f062851006245110620512061c513061851406145150610516060c51706085180604519060051a05fc51b05f851c05f451d05f051e05ec51f05e852005e452105dc52205d852305d452405d052505cc52605c852705c452805c052905bc52a05b852b05b452c05b052d05ac52e05a852f05a4530059c531059853205945330590534058c5350588536058453705805380578539057453a057053b056c53c056853d056053e055c53f05585400554541059894205ccd43058094405749450540546053c560351c1562520154252414e1528151252c15235301525)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_7 : checkChunk 656 specs_7 = true := by decide +kernel

private def specs_8 : List (ℕ × ℕ) := [
  (168, 0x6884fb06844fc06804fd067c4fe06784ff06745000670501066850206645030660504065c505065850606545070650508064c509064850a064450b064050c063c50d063850e063450f0630510062c511062851206245130620514061c515061851606145170610518060c519060851a060451b060051c05fc51d05f851e05f451f05f052005ec52105e852205e052305dc52405d852505d452605d052705cc52805c852905c452a05c052b05bc52c05b852d05b452e05b052f05ac53005a453105a0532059c533059853405945350590536058c53705885380580539057c53a057853b057453c057053d056c53e056453f0560540055c5410558542059c943058c944058494505789460544547054056945201572524155252814f152c152253015335341535),
  (168, 0x68c4fc06884fd06844fe06804ff067c50006785010674502066c503066850406645050660506065c50706585080654509065050a064c50b064850c064450d064050e063c50f063851006345110630512062c513062851406245150620516061c51706185180614519061051a060c51b060851c060451d060051e05fc51f05f852005f452105f052205ec52305e452405e052505dc52605d852705d452805d052905cc52a05c852b05c452c05c052d05bc52e05b852f05b453005b053105a853205a453305a0534059c535059853605945370590538058c539058453a058053b057c53c057853d057453e057053f056854005645410560542055c54305a094405909450588946057c9470548548054456a45241582528156252c1501530153253415435381545),
  (168, 0x3f01a413f41a313f81a213fc1a114001a0140419f140819e140c19c141019b141419a1418199141c198142019714241961428195142c194143019314341921438191143c190144018f144418e144818d144c18c145018b145418a1458189145c188146018714641861468185146c184147018314741821478181147c180148017f148417e148817d148c17c149017a14941791498178149c17714a017614a417514a817414ac17314b017214b417114b817014bc16f14c016e14c416d14c816b14cc16a14d016914d416814d816714dc16614e016514e416414e816214ec16114f016014f415f14f815e14fc15d150015b150415a1508159150c158151016925141652518171351c160252015315241521528159252c157253015115341542538155353c1555),
  (168, 0x3f41a513f81a413fc1a314001a214041a114081a0140c19f141019d141419c141819b141c19a142019914241981428197142c196143019514341941438193143c19214401911444190144818f144c18e145018d145418c145818b145c18a146018914641881468187146c186147018514741841478183147c18214801811484180148817f148c17e149017d149417b149817a149c17914a017814a417714a817614ac17514b017414b417314b817214bc17114c017014c416f14c816e14cc16c14d016b14d416a14d816914dc16814e016714e416614e816514ec16314f016214f416114f816014fc15f150017a250415c150815b150c15a1510159151416a2518166251c171352016125241541528153152c15a253015825341521538155253c15635401565),
  (169, 0x1a713f81a613fc1a514001a414041a314081a2140c1a1141019f141419e141819d141c19c142019b142419a1428199142c198143019714341961438195143c194144019314441921448191144c190145018f145418e145818d145c18c146018b146418a1468189146c188147018714741861478185147c184148018314841821488181148c180149017f149417e149817c149c17b14a017a14a417914a817814ac17714b017614b417514b817414bc17314c017214c417114c817014cc16f14d016d14d416c14d816b14dc16a14e016914e416814e816714ec16614f016414f416314f816214fc1611500160150415e150815d150c15c151015b151415a151816b251c167252016425241622528155152c154153015b25341592538153153c156254015735441575),
  (169, 0x1a813fc1a714001a614041a514081a4140c1a314101a214141a0141819f141c19e142019d142419c142819b142c19a143019914341981438197143c196144019514441941448193144c19214501911454190145818f145c18e146018d146418c146818b146c18a147018914741881478187147c186148018514841841488183148c18214901811494180149817f149c17d14a017c14a417b14a817a14ac17914b017814b417714b817614bc17514c017414c417314c817214cc17114d017014d416e14d816d14dc16c14e016b14e416a14e816914ec16814f016714f416514f816414fc16315001621504161150815f150c15e151015d151415c151815b151c16b252016825241652528163252c1561530155153415c253815a253c1541540157254415835481585),
  (170, 0x3fc1a914001a814041a714081a6140c1a514101a414141a314181a1141c1a0142019f142419e142819d142c19c143019b143419a1438199143c198144019714441961448195144c194145019314541921458191145c190146018f146418e146818d146c18c147018b147418a1478189147c188148018714841861488185148c184149018314941821498181149c18014a017e14a417d14a817c14ac17b14b017a14b417914b817814bc17714c017614c417514c817414cc17314d017214d417114d816f14dc16e14e016d14e416c14e816b14ec16a14f016914f416814f816614fc165150016415041631508162150c160151015f151415e151815d151c15c152016c25241692528166252c16425301571534156153815d253c15b254015515441582548159354c1595)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_8 : checkChunk 670 specs_8 = true := by decide +kernel

private def specs_9 : List (ℕ × ℕ) := [
  (170, 0x4001aa14041a914081a8140c1a714101a614141a514181a4141c1a214201a114241a0142819f142c19e143019d143419c143819b143c19a144019914441981448197144c196145019514541941458193145c19214601911464190146818f146c18e147018d147418c147818b147c18a148018914841881488187148c186149018514941841498183149c18214a018014a417f14a817e14ac17d14b017c14b417b14b817a14bc17914c017814c417714c817614cc17514d017414d417314d817214dc17014e016f14e416e14e816d14ec16c14f016b14f416a14f816914fc167150016615041651508164150c16315101611514160151815f151c15e152015d152416d252816a252c167253016525341581538157153c15e254015c25441561548159254c15a355015a5),
  (173, 0x1ac14041ab14081aa140c1a914101a814141a714181a6141c1a414201a314241a214281a1142c1a0143019f143419e143819d143c19c144019b144419a1448199144c198145019714541961458195145c194146019314641921468191146c190147018f147418e147818d147c18c148018b148418a1488189148c188149018714941861498185149c18414a018314a418114a818014ac17f14b017e14b417d14b817c14bc17b14c017a14c417914c817814cc17714d017614d417514d817414dc17314e017114e417014e816f14ec16e14f016d14f416c14f816b14fc16a150016815041671508166150c165151016415141621518161151c160152015f152415e152816e252c16b253016825341662538159153c158154015f254415715b955d2548157154c15a255015b355415b5),
  (173, 0x1ad14081ac140c1ab14101aa14141a914181a8141c1a714201a514241a414281a3142c1a214301a114341a0143819f143c19e144019d144419c144819b144c19a145019914541981458197145c196146019514641941468193146c19214701911474190147818f147c18e148018d148418c148818b148c18a149018914941881498187149c18614a018514a418414a818214ac18114b018014b417f14b817e14bc17d14c017c14c417b14c817a14cc17914d017814d417714d817614dc17514e017414e417214e817114ec17014f016f14f416e14f816d14fc16c150016b15041691508168150c167151016615141651518163151c16215201611524160152815f152c16f253016c25341692538167253c15a15401591544160254815815bd55e254c158155015b255415c355815c5),
  (173, 0x10206b850306b450406b050506ac50606a850706a450806a0509069850a069450b069050c068c50d068850e068450f0680510067c511067851206745130670514066c515066851606645170660518065c519065851a065451b065051c064c51d064851e064451f0640520063c521063852206345230630524062c525062852606245270620528061c529061852a061452b060c52c060852d060452e060052f05fc53005f853105f453205f053305ec53405e853505e453605e053705dc53805d853905d453a05cc53b05c853c05c453d05c053e05bc53f05b854005b454105b054205a854305a454405a0545059c54605985470590548058c549058854a058454b058054c05c094d05b494e05a894f05a0950056c55105685520584953056456a4550159155415c255815d355c15d5),
  (173, 0x10306bc50406b850506b450606b050706ac50806a850906a450a069c50b069850c069450d069050e068c50f068851006845110680512067c513067851406745150670516066c51706685180664519066051a065c51b065851c065451d065051e064c51f064852006445210640522063c523063852406345250630526062c52706285280624529062052a061c52b061852c061052d060c52e060852f0604530060053105fc53205f853305f453405f053505ec53605e853705e453805e053905dc53a05d453b05d053c05cc53d05c853e05c453f05c054005bc54105b854205b454305ac54405a854505a454605a0547059c5480594549059054a058c54b058854c05d494d05c494e05b894f05ac95005a49510570552056c5530588954056856b455415a155815d255c15e356015e5),
  (174, 0x6c450406c050506bc50606b850706b450806b050906ac50a06a450b06a050c069c50d069850e069450f0690510068c511068851206845130680514067c515067851606745170670518066c519066851a066451b066051c065c51d065851e065451f0650520064c521064852206445230640524063c525063852606345270630528062c529062852a062452b062052c061c52d061452e061052f060c53006085310604532060053305fc53405f853505f453605f053705ec53805e853905e453a05e053b05d853c05d453d05d053e05cc53f05c854005c454105c054205bc54305b854405b054505ac54605a854705a454805a0549059854a059454b059054c058c54d05d894e05c894f057c55005b095105a895205745530570554058c955056c56c455815b155c15e256015f356415f5)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_9 : checkChunk 684 specs_9 = true := by decide +kernel

private def specs_10 : List (ℕ × ℕ) := [
  (174, 0x6c850506c450606c050706bc50806b850906b450a06b050b06a850c06a450d06a050e069c50f069851006945110690512068c513068851406845150680516067c51706785180674519067051a066c51b066851c066451d066051e065c51f065852006545210650522064c523064852406445250640526063c52706385280634529063052a062c52b062852c062452d062052e061852f06145300610531060c53206085330604534060053505fc53605f853705f453805f053905ec53a05e853b05e453c05dc53d05d853e05d453f05d054005cc54105c854205c454305c054405b854505b454605b054705ac54805a854905a454a059c54b059854c059454d059054e05dc94f0584550058055105b495205ac953057855405745550590956057056d455c15c156015f256416035681605),
  (175, 0x10506cc50606c850706c450806c050906bc50a06b850b06b450c06ac50d06a850e06a450f06a0510069c511069851206945130690514068c515068851606845170680518067c519067851a067451b067051c066c51d066851e066451f0660520065c521065852206545230650524064c525064852606445270640528063c529063852a063452b063052c062c52d062852e062052f061c530061853106145320610533060c53406085350604536060053705fc53805f853905f453a05f053b05ec53c05e853d05e053e05dc53f05d854005d454105d054205cc54305c854405c454505bc54605b854705b454805b054905ac54a05a854b05a054c059c54d059854e059454f05e09500588551058455205b895305b0954057c55505785560594957057456e456015d15641602568161356c1615),
  (175, 0x10606d050706cc50806c850906c450a06c050b06bc50c06b850d06b050e06ac50f06a851006a451106a0512069c513069851406945150690516068c51706885180684519068051a067c51b067851c067451d067051e066c51f066852006645210660522065c523065852406545250650526064c52706485280644529064052a063c52b063852c063452d063052e062c52f06245300620531061c532061853306145340610535060c53606085370604538060053905fc53a05f853b05f453c05f053d05ec53e05e453f05e054005dc54105d854205d454305d054405cc54505c854605c054705bc54805b854905b454a05b054b05ac54c05a454d05a054e059c54f059855005e4951058c552058855305bc95405b49550580556057c5570598958057856f456415e1568161256c16235701625),
  (176, 0x6d850706d450806d050906cc50a06c850b06c450c06c050d06b850e06b450f06b051006ac51106a851206a451306a0514069c515069851606945170690518068c519068851a068451b068051c067c51d067851e067451f0670520066c521066852206645230660524065c525065852606545270650528064c529064852a064452b064052c063c52d063852e063452f0630530062853106245320620533061c534061853506145360610537060c5380608539060453a060053b05fc53c05f853d05f453e05f053f05e854005e454105e054205dc54305d854405d454505d054605cc54705c454805c054905bc54a05b854b05b454c05b054d05a854e05a454f05a0550059c55105e49520590553058c55405c095505b895605845570580558059c959057c570456815f156c162257016335741635),
  (176, 0x6dc50806d850906d450a06d050b06cc50c06c850d06c450e06bc50f06b851006b451106b051206ac51306a851406a451506a0516069c51706985180694519069051a068c51b068851c068451d068051e067c51f067852006745210670522066c523066852406645250660526065c52706585280654529065052a064c52b064852c064452d064052e063c52f06385300634531062c532062853306245340620535061c536061853706145380610539060c53a060853b060453c060053d05fc53e05f853f05f454005ec54105e854205e454305e054405dc54505d854605d454705d054805c854905c454a05c054b05bc54c05b854d05b454e05ac54f05a855005a455105a055205e89530594554059055505c495605bc9570588558058455905a095a0580571456c1601570163257416435781645),
  (177, 0x10806e050906dc50a06d850b06d450c06d050d06cc50e06c850f06c051006bc51106b851206b451306b051406ac51506a851606a451706a0518069c519069851a069451b069051c068c51d068851e068451f0680520067c521067852206745230670524066c525066852606645270660528065c529065852a065452b065052c064c52d064852e064452f0640530063c53106385320630533062c534062853506245360620537061c5380618539061453a061053b060c53c060853d060453e060053f05fc54005f854105f054205ec54305e854405e454505e054605dc54705d854805d454905cc54a05c854b05c454c05c054d05bc54e05b854f05b055005ac55105a855205a455305ec9540598555059455605c895705c0958058c559058855a05a495b0584572457016115741642578165357c1655)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_10 : checkChunk 696 specs_10 = true := by decide +kernel

private def specs_11 : List (ℕ × ℕ) := [
  (177, 0x10906e450a06e050b06dc50c06d850d06d450e06d050f06cc51006c451106c051206bc51306b851406b451506b051606ac51706a851806a451906a051a069c51b069851c069451d069051e068c51f068852006845210680522067c523067852406745250670526066c52706685280664529066052a065c52b065852c065452d065052e064c52f064853006445310640532063c53306345340630535062c536062853706245380620539061c53a061853b061453c061053d060c53e060853f0604540060054105fc54205f454305f054405ec54505e854605e454705e054805dc54905d854a05d054b05cc54c05c854d05c454e05c054f063495005b455105b055205ac55305a855405f0955059c556059855705cc95805c4959059055a058c55b05a895c058857345741621578165257c16635801665),
  (178, 0x6ec50a06e850b06e450c06e050d06dc50e06d850f06d451006d051106c851206c451306c051406bc51506b851606b451706b051806ac51906a851a06a451b06a051c069c51d069851e069451f0690520068c521068852206845230680524067c525067852606745270670528066c529066852a066452b066052c065c52d065852e065452f0650530064c531064853206445330640534063853506345360630537062c5380628539062453a062053b061c53c061853d061453e061053f060c54006085410604542060054305f854405f454505f054605ec54705e854805e454905e054a05dc54b05d454c05d054d05cc54e05c854f05c455005bc55105b855205b455305b055405ac55505f495605a0557059c55805d095905f8d5a059455b059055c05ac95d058c5744578163157c166258016735841675),
  (178, 0x6f050b06ec50c06e850d06e450e06e050f06dc51006d851106d051206cc51306c851406c451506c051606bc51706b851806b451906b051a06ac51b06a851c06a451d06a051e069c51f069852006945210690522068c523068852406845250680526067c52706785280674529067052a066c52b066852c066452d066052e065c52f065853006545310650532064c53306485340640535063c536063853706345380630539062c53a062853b062453c062053d061c53e061853f06145400610541060c5420608543060054405fc54505f854605f454705f054805ec54905e854a05e454b05e054c05d854d05d454e05d054f05cc55005c855105c055205bc55305b855405b455505b055605a855705a455805a055905d495a05fcd5b059855c059455d05b095e059057a557c1641580167258416835881685),
  (180, 0x42c1bd14301bc14341bb14381ba143c1b914401b814441b714481b5144c1b414501b314541b214581b1145c1b014601af14641ae14681ad146c1ac14701ab14741aa14781a9147c1a814801a714841a614881a5148c1a414901a314941a214981a1149c1a014a019f14a419e14a819d14ac19c14b019b14b419a14b819914bc19814c019714c419614c819514cc19414d019314d419114d819014dc18f14e018e14e418d14e818c14ec18b14f018a14f418914f818814fc187150018615041851508184150c18315101811514180151817f151c17e152017d152417c152817b152c17a153017915341771538176153c175154017415441731548171154c170155016f155416e155816d155c16b156016a15641691568168160cd5b062d15c059c55d059855e05b495f059457b558016515841682588169358c1695),
  (179, 0x10c06f850d06f450e06f050f06ec51006e851106e451206e051306d851406d451506d051606cc51706c851806c451906c051a06bc51b06b851c06b451d06b051e06ac51f06a852006a452106a0522069c523069852406945250690526068c52706885280684529068052a067c52b067852c067452d067052e066c52f066853006645310660532065c533065853406545350650536064853706445380640539063c53a063853b063453c063053d062c53e062853f06245400620541061c54206185430614544061054506085460604547060054805fc54905f854a05f454b05f054c05ec54d05e854e05e054f05dc55005d855105d455205d055305c855405c455505c055605bc55705b855805b055905ac55a05a855b05a455c0600d5d05a055e059c55f05b8960059857c55841661588169258c16a359016a5),
  (180, 0x70050d06fc50e06f850f06f451006f051106ec51206e851306e451406dc51506d851606d451706d051806cc51906c851a06c451b06c051c06bc51d06b851e06b451f06b052006ac52106a852206a452306a0524069c525069852606945270690528068c529068852a068452b068052c067c52d067852e067452f0670530066c531066853206645330660534065c53506585360654537064c5380648539064453a064053b063c53c063853d063453e063053f062c540062854106245420620543061c54406185450614546060c54706085480604549060054a05fc54b05f854c05f454d05f054e05ec54f05e455005e055105dc55205d855305d455405cc55505c855605c455705c055805bc55905b455a05b055b05ac55c05a855d0604d5e05a455f05a056005bc961059c5723588167158c16a259016b359416b5)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_11 : checkChunk 708 specs_11 = true := by decide +kernel

private def specs_12 : List (ℕ × ℕ) := [
  (180, 0x70450e070050f06fc51006f851106f451206f051306ec51406e451506e051606dc51706d851806d451906d051a06cc51b06c851c06c451d06c051e06bc51f06b852006b452106b052206ac52306a852406a452506a0526069c52706985280694529069052a068c52b068852c068452d068052e067c52f067853006745310670532066c533066853406645350660536065c53706585380650539064c53a064853b064453c064053d063c53e063853f06345400630541062c542062854306245440620545061c54606185470610548060c549060854a060454b060054c05fc54d05f854e05f454f05f055005e855105e455205e055305dc55405d855505d055605cc55705c855805c455905c055a05b855b05b455c05b055d05ac55e0608d5f05a856005a456105c096205a0573358c168159016b259416c359816c5),
  (181, 0x10e070850f0704510070051106fc51206f851306f451406f051506e851606e451706e051806dc51906d851a06d451b06d051c06cc51d06c851e06c451f06c052006bc52106b852206b452306b052406ac52506a852606a452706a0528069c529069852a069452b069052c068c52d068852e068452f0680530067c531067853206745330670534066c535066853606645370660538065c539065453a065053b064c53c064853d064453e064053f063c540063854106345420630543062c544062854506245460620547061c5480614549061054a060c54b060854c060454d060054e05fc54f05f855005f055105ec55205e855305e455405e055505dc55605d455705d055805cc55905c855a061c95b05bc55c05b855d05b455e05b055f05dc96005ac56105a856205c496305a45743590169159416c259816d359c16d5),
  (181, 0x10f070c51007085110704512070051306fc51406f851506f451606ec51706e851806e451906e051a06dc51b06d851c06d451d06d051e06cc51f06c852006c452106c052206bc52306b852406b452506b052606ac52706a852806a452906a052a069c52b069852c069452d069052e068c52f068853006845310680532067c533067853406745350670536066c53706685380664539066053a065853b065453c065053d064c53e064853f06445400640541063c542063854306345440630545062c546062854706245480620549061854a061454b061054c060c54d060854e060454f060055005fc55105f455205f055305ec55405e855505e455605e055705d855805d455905d055a05cc55b062095c05c055d05bc55e05b855f05b456005e096105b056205ac56305c896405a8575359416a159816d259c16e35a016e5),
  (182, 0x7145100710511070c51207085130704514070051506fc51606f851706f051806ec51906e851a06e451b06e051c06dc51d06d851e06d451f06d052006cc52106c852206c452306c052406bc52506b852606b452706b052806ac52906a852a06a452b06a052c069c52d069852e069452f0690530068c531068853206845330680534067c535067853606745370670538066c539066853a066053b065c53c065853d065453e065053f064c540064854106445420640543063c544063854506345460630547062c5480628549062454a061c54b061854c061454d061054e060c54f06085500604551060055205f855305f455405f055505ec55605e855705e455805dc55905d855a05d455b05d055c062495d05c455e05c055f05bc56005b856105e496205b456305b056405cc96505ac576359816b159c16e25a016f35a416f5),
  (183, 0x1c614441c514481c4144c1c314501c214541c114581c0145c1be14601bd14641bc14681bb146c1ba14701b914741b814781b7147c1b614801b514841b414881b3148c1b214901b114941b014981af149c1ae14a01ad14a41ac14a81ab14ac1aa14b01a914b41a814b81a714bc1a614c01a514c41a414c81a314cc1a214d01a114d41a014d819f14dc19e14e019d14e419c14e819b14ec19914f019814f419714f819614fc195150019415041931508192150c1911510190151418f151818e151c18d152018c152418b152818a152c188153018715341861538185153c184154018315441821548181154c17f155017e155417d155817c155c17b156017a15641781568177156c176157017515741892578172157c1711580170158416f158817a258c18335b856405b456505d096605b0577359c16c15a016f25a417035a81705),
  (184, 0x4441c714481c6144c1c514501c414541c314581c2145c1c114601bf14641be14681bd146c1bc14701bb14741ba14781b9147c1b814801b714841b614881b5148c1b414901b314941b214981b1149c1b014a01af14a41ae14a81ad14ac1ac14b01ab14b41aa14b81a914bc1a814c01a714c41a614c81a514cc1a414d01a314d41a214d81a114dc1a014e019f14e419e14e819d14ec19c14f019a14f419914f819814fc197150019615041951508194150c193151019215141911518190151c18f152018e152418d152818c152c18b153018915341881538187153c186154018515441841548183154c1821550180155417f155817e155c17d156017c156417b1568179156c17815701771574176157818a257c173158017215841711588170158c17b259018435bc56505b856605d496705b457835a016d15a417025a817135ac1715)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_12 : checkChunk 720 specs_12 = true := by decide +kernel

private def specs_13 : List (ℕ × ℕ) := [
  (184, 0x4481c8144c1c714501c614541c514581c4145c1c314601c214641c014681bf146c1be14701bd14741bc14781bb147c1ba14801b914841b814881b7148c1b614901b514941b414981b3149c1b214a01b114a41b014a81af14ac1ae14b01ad14b41ac14b81ab14bc1aa14c01a914c41a814c81a714cc1a614d01a514d41a414d81a314dc1a214e01a114e41a014e819f14ec19e14f019d14f419b14f819a14fc199150019815041971508196150c195151019415141931518192151c1911520190152418f152818e152c18d153018b153418a1538189153c188154018715441861548185154c184155018315541811558180155c17f156017e156417d156817c156c17a157017915741781578177157c18b258017415841731588172158c171159017c259418535c056605bc56705d896805b857935a416e15a817125ac17235b01725),
  (185, 0x1ca144c1c914501c814541c714581c6145c1c514601c414641c314681c1146c1c014701bf14741be14781bd147c1bc14801bb14841ba14881b9148c1b814901b714941b614981b5149c1b414a01b314a41b214a81b114ac1b014b01af14b41ae14b81ad14bc1ac14c01ab14c41aa14c81a914cc1a814d01a714d41a614d81a514dc1a414e01a314e41a214e81a114ec1a014f019f14f419e14f819c14fc19b150019a15041991508198150c197151019615141951518194151c193152019215241911528190152c18f153018e153418c153818b153c18a154018915441881548187154c186155018515541841558182155c1811560180156417f156817e156c17d157017b157417a1578179157c178158018c25841751588174158c1731590172159417d259818635c456705c056805dc96905bc57a35a816f15ac17225b017335b41735),
  (185, 0x1cb14501ca14541c914581c8145c1c714601c614641c514681c3146c1c214701c114741c014781bf147c1be14801bd14841bc14881bb148c1ba14901b914941b814981b7149c1b614a01b514a41b414a81b314ac1b214b01b114b41b014b81af14bc1ae14c01ad14c41ac14c81ab14cc1aa14d01a914d41a814d81a714dc1a614e01a514e41a414e81a314ec1a214f01a114f41a014f819f14fc19d150019c150419b150819a150c199151019815141971518196151c195152019415241931528192152c1911530190153418f153818d153c18c154018b154418a1548189154c188155018715541861558185155c183156018215641811568180156c17f157017e157417c157817b157c17a158017915841771588176158c17515901741594173159817e259c18735c856805c456905e096a05c057b35ac17015b017325b417435b81745),
  (186, 0x4501cc14541cb14581ca145c1c914601c814641c714681c6146c1c414701c314741c214781c1147c1c014801bf14841be14881bd148c1bc14901bb14941ba14981b9149c1b814a01b714a41b614a81b514ac1b414b01b314b41b214b81b114bc1b014c01af14c41ae14c81ad14cc1ac14d01ab14d41aa14d81a914dc1a814e01a714e41a614e81a514ec1a414f01a314f41a214f81a114fc1a0150019e150419d150819c150c19b151019a15141991518198151c197152019615241951528194152c193153019215341911538190153c18e154018d154418c154818b154c18a155018915541881558187155c186156018415641831568182156c1811570180157417f157817d157c17c158017b158417a1588178158c177159017615941751598174159c17f25a019245cc56905c856a05e496b05c457c35b017115b417425b817535bc1755),
  (185, 0x11507345160730517072c5180728519072451a072051b071c51c071451d071051e070c51f07085200704521070052206fc52306f852406f452506f052606ec52706e852806e452906e052a06dc52b06d852c06d452d06d052e06cc52f06c853006c453106c053206bc53306b853406b453506b053606ac53706a853806a453906a053a069c53b069853c069453d069053e068c53f06885400680541067c542067854306745440670545066c546066854706645480660549065c54a065854b065454c065054d064c54e064854f0644550063c551063855206345530630554062c555062855606245570620558061c559061455a061055b060c55c060855d060455e068495f05f856005f456105f056205ec56305e456405e056505dc56605d856705d4568060096905f896a05cc56b05e896c05c857d35b417215b817525bc17635c01765),
  (186, 0x73c516073851707345180730519072c51a072851b072451c072051d071851e071451f0710520070c52107085220704523070052406fc52506f852606f452706f052806ec52906e852a06e452b06e052c06dc52d06d852e06d452f06d053006cc53106c853206c453306c053406bc53506b853606b453706b053806ac53906a853a06a453b06a053c069c53d069853e069453f0690540068c54106845420680543067c544067854506745460670547066c5480668549066454a066054b065c54c065854d065454e065054f064c55006485510640552063c553063855406345550630556062c55706285580624559062055a061855b061455c061055d060c55e060855f060056005fc56105f856205f456305f056405e856505e456605e056705dc56805d8569060496a05fc96b05d056c05ec96d05cc57e35b817315bc17625c017735c41775)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_13 : checkChunk 732 specs_13 = true := by decide +kernel

private def specs_14 : List (ℕ × ℕ) := [
  (186, 0x740517073c5180738519073451a073051b072c51c072851d072451e071c51f071852007145210710522070c52307085240704525070052606fc52706f852806f452906f052a06ec52b06e852c06e452d06e052e06dc52f06d853006d453106d053206cc53306c853406c453506c053606bc53706b853806b453906b053a06ac53b06a853c06a453d06a053e069c53f069854006945410690542068854306845440680545067c546067854706745480670549066c54a066854b066454c066054d065c54e065854f06545500650551064c55206445530640554063c555063855606345570630558062c559062855a062455b061c55c061855d061455e061055f060c5600604561060056205fc56305f856405f456505ec56605e856705e456805e056905dc56a060896b060096c05d456d05f096e05d057f35bc17415c017725c417835c81785),
  (187, 0x11707445180740519073c51a073851b073451c073051d072c51e072451f0720520071c521071852207145230710524070c52507085260704527070052806fc52906f852a06f452b06f052c06ec52d06e852e06e452f06e053006dc53106d853206d453306d053406cc53506c853606c453706c053806bc53906b853a06b453b06b053c06ac53d06a853e06a453f06a0540069c54106985420694543068c544068854506845460680547067c5480678549067454a067054b066c54c066854d066454e066054f065c550065855106545520650553064855406445550640556063c55706385580634559063055a062c55b062855c062055d061c55e061855f0614560061056106085620604563060056405fc56505f856605f056705ec56805e856905e456a05e056b060c96c060496d05d856e05f496f05d458035c017515c417825c817935cc1795),
  (187, 0x1180748519074451a074051b073c51c073851d073451e073051f072852007245210720522071c523071852407145250710526070c52707085280704529070052a06fc52b06f852c06f452d06f052e06ec52f06e853006e453106e053206dc53306d853406d453506d053606cc53706c853806c453906c053a06bc53b06b853c06b453d06b053e06ac53f06a854006a454106a0542069c54306985440690545068c546068854706845480680549067c54a067854b067454c067054d066c54e066854f06645500660551065c55206585530654554064c555064855606445570640558063c559063855a063455b063055c062c55d062455e062055f061c56006185610614562060c56306085640604565060056605fc56705f456805f056905ec56a05e856b05e456c061096d060896e05dc56f05f897005d858135c417615c817925cc17a35d017a5),
  (188, 0x750519074c51a074851b074451c074051d073c51e073851f0734520072c521072852207245230720524071c525071852607145270710528070c529070852a070452b070052c06fc52d06f852e06f452f06f053006ec53106e853206e453306e053406dc53506d853606d453706d053806cc53906c853a06c453b06c053c06bc53d06b853e06b453f06b054006ac54106a854206a454306a0544069c54506945460690547068c5480688549068454a068054b067c54c067854d067454e067054f066c550066855106645520660553065c55406585550650556064c55706485580644559064055a063c55b063855c063455d062c55e062855f06245600620561061c56206185630610564060c56506085660604567060056805f856905f456a05f056b05ec56c05e856d061496e060c96f05e057005fc97105dc58235c817715cc17a25d017b35d417b5),
  (188, 0x75451a075051b074c51c074851d074451e074051f073c52007385210730522072c523072852407245250720526071c52707185280714529071052a070c52b070852c070452d070052e06fc52f06f853006f453106f053206ec53306e853406e453506e053606dc53706d853806d453906d053a06cc53b06c853c06c453d06c053e06bc53f06b854006b454106b054206ac54306a854406a454506a0546069854706945480690549068c54a068854b068454c068054d067c54e067854f06745500670551066c552066855306645540660555065855606545570650558064c559064855a064455b064055c063c55d063855e063055f062c560062856106245620620563061c56406145650610566060c5670608568060456905fc56a05f856b05f456c05f056d05ec56e061896f061097005e4571060097205e058335cc17815d017b25d417c35d817c5),
  (189, 0x11a075851b075451c075051d074c51e074851f07445200740521073852207345230730524072c525072852607245270720528071c529071852a071452b071052c070c52d070852e070452f070053006fc53106f853206f453306f053406ec53506e853606e453706e053806dc53906d853a06d453b06d053c06cc53d06c853e06c453f06c054006bc54106b854206b454306b054406ac54506a854606a0547069c5480698549069454a069054b068c54c068854d068454e068054f067c550067855106745520670553066c55406685550664556065c55706585580654559065055a064c55b064855c064455d064055e063c55f06345600630561062c562062856306245640620565061856606145670610568060c569066896a060056b05fc56c05f856d05f456e05f056f061c970061497105e8572060497305e458435d017915d417c25d817d35dc17d5)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_14 : checkChunk 744 specs_14 = true := by decide +kernel

private def specs_15 : List (ℕ × ℕ) := [
  (189, 0x11b075c51c075851d075451e075051f074c52007485210744522073c523073852407345250730526072c52707285280724529072052a071c52b071852c071452d071052e070c52f07085300704531070053206fc53306f853406f453506f053606ec53706e853806e453906e053a06dc53b06d853c06d453d06d053e06cc53f06c854006c454106c054206bc54306b854406b454506b054606ac54706a454806a0549069c54a069854b069454c069054d068c54e068854f06845500680551067c552067855306745540670555066c55606685570660558065c559065855a065455b065055c064c55d064855e064455f0640560063856106345620630563062c56406285650624566061c56706185680614569061056a066c96b060456c060056d05fc56e05f856f05f45700620971061897205ec573060897405e858535d417a15d817d25dc17e35e017e5),
  (190, 0x76451c076051d075c51e075851f07545200750521074c52207485230740524073c525073852607345270730528072c529072852a072452b072052c071c52d071852e071452f0710530070c53107085320704533070053406fc53506f853606f453706f053806ec53906e853a06e453b06e053c06dc53d06d853e06d453f06d054006cc54106c854206c454306c054406bc54506b854606b454706b054806a854906a454a06a054b069c54c069854d069454e069054f068c550068855106845520680553067c554067855506745560670557066c5580664559066055a065c55b065855c065455d065055e064c55f06485600644561063c562063856306345640630565062c56606285670620568061c569061856a061456b067096c060856d060456e060056f05fc57005f85710624972061c97305f0574060c97505ec58635d817b15dc17e25e017f35e417f5),
  (191, 0x1da14741d914781d8147c1d714801d614841d514881d4148c1d314901d114941d014981cf149c1ce14a01cd14a41cc14a81cb14ac1ca14b01c914b41c814b81c714bc1c614c01c514c41c414c81c314cc1c214d01c114d41c014d81bf14dc1be14e01bd14e41bc14e81bb14ec1ba14f01b914f41b814f81b714fc1b615001b515041b415081b3150c1b215101b115141b015181af151c1ae15201ad15241ab15281aa152c1a915301a815341a715381a6153c1a515401a415441a315481a2154c1a115501a0155419f155819e155c19d156019c156419a1568199156c198157019715741961578195157c194158019315841921588190158c18f159018e159418d159818c159c18b15a018915a418815a818715ac18615b019c25b418315b818215bc18115c018015c417f15c818a25cc18825d017d15d418425d817c161cd77065197c15e017f25e418035e81805),
  (192, 0x4741db14781da147c1d914801d814841d714881d6148c1d514901d314941d214981d1149c1d014a01cf14a41ce14a81cd14ac1cc14b01cb14b41ca14b81c914bc1c814c01c714c41c614c81c514cc1c414d01c314d41c214d81c114dc1c014e01bf14e41be14e81bd14ec1bc14f01bb14f41ba14f81b914fc1b815001b715041b615081b5150c1b415101b315141b215181b1151c1b015201af15241ae15281ac152c1ab15301aa15341a915381a8153c1a715401a615441a515481a4154c1a315501a215541a115581a0155c19f156019e156419d156819b156c19a157019915741981578197157c196158019515841941588193158c1911590190159418f159818e159c18d15a018c15a418a15a818915ac18815b018715b419d25b818415bc18315c018215c418115c818015cc18b25d018925d417e15d818525dc17d1620d78064157d15e418025e818135ec1815),
  (193, 0x11e077051f076c520076852107645220760523075c52407585250750526074c52707485280744529074052a073c52b073852c073452d073052e072c52f072853007245310720532071c533071853407145350710536070c53707085380704539070053a06fc53b06f853c06f453d06f053e06ec53f06e854006e454106e054206dc54306d854406d454506d054606cc54706c854806c454906c054a06bc54b06b454c06b054d06ac54e06a854f06a455006a0551069c552069855306945540690555068c556068855706845580680559067c55a067855b067055c066c55d066855e066455f0660560065c561065856206545630650564064856506445660640567063c5680638569063456a062c56b062856c062456d062056e061856f06145700610571060c572060857306045740630975062897605fc577067158625e017e1624d79064557e15e818125ec18235f01825),
  (193, 0x1de147c1dd14801dc14841db14881da148c1d914901d814941d714981d5149c1d414a01d314a41d214a81d114ac1d014b01cf14b41ce14b81cd14bc1cc14c01cb14c41ca14c81c914cc1c814d01c714d41c614d81c514dc1c414e01c314e41c214e81c114ec1c014f01bf14f41be14f81bd14fc1bc15001bb15041ba15081b9150c1b815101b715141b615181b5151c1b415201b315241b215281b1152c1b015301ae15341ad15381ac153c1ab15401aa15441a915481a8154c1a715501a615541a515581a4155c1a315601a215641a115681a0156c19f157019d157419c157819b157c19a158019915841981588197158c196159019515941931598192159c19115a019015a418f15a818e15ac18c15b018b15b418a15b818915bc18715c018615c418515c818415cc18315d018215d418d25d818b25dc18015e018e35e417f1628d7a064957f15ec18225f018335f41835)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_15 : checkChunk 756 specs_15 = true := by decide +kernel

private def specs_16 : List (ℕ × ℕ) := [
  (193, 0x1df14801de14841dd14881dc148c1db14901da14941d914981d8149c1d614a01d514a41d414a81d314ac1d214b01d114b41d014b81cf14bc1ce14c01cd14c41cc14c81cb14cc1ca14d01c914d41c814d81c714dc1c614e01c514e41c414e81c314ec1c214f01c114f41c014f81bf14fc1be15001bd15041bc15081bb150c1ba15101b915141b815181b7151c1b615201b515241b415281b3152c1b215301b115341af15381ae153c1ad15401ac15441ab15481aa154c1a915501a815541a715581a6155c1a515601a415641a315681a2156c1a115701a0157419e157819d157c19c158019b158419a1588199158c198159019715941961598194159c19315a019215a419115a819015ac18f15b018d15b418c15b818b15bc18a15c018815c418715c818615cc18515d018415d418315d818e25dc18c25e018115e418f35e8180162cd7b064d58015f018325f418435f81845),
  (194, 0x4801e014841df14881de148c1dd14901dc14941db14981da149c1d814a01d714a41d614a81d514ac1d414b01d314b41d214b81d114bc1d014c01cf14c41ce14c81cd14cc1cc14d01cb14d41ca14d81c914dc1c814e01c714e41c614e81c514ec1c414f01c314f41c214f81c114fc1c015001bf15041be15081bd150c1bc15101bb15141ba15181b9151c1b815201b715241b615281b5152c1b415301b315341b115381b0153c1af15401ae15441ad15481ac154c1ab15501aa15541a915581a8155c1a715601a615641a515681a4156c1a315701a215741a1157819f157c19e158019d158419c158819b158c19a159019915941981598197159c19515a019415a419315a819215ac19115b019015b418e15b818d15bc18c15c018b15c418915c818815cc18715d018615d418515d818415dc18f25e018d25e418215e819035ec1811630d7c065158115f418425f818535fc1855),
  (194, 0x4841e114881e0148c1df14901de14941dd14981dc149c1db14a01d914a41d814a81d714ac1d614b01d514b41d414b81d314bc1d214c01d114c41d014c81cf14cc1ce14d01cd14d41cc14d81cb14dc1ca14e01c914e41c814e81c714ec1c614f01c514f41c414f81c314fc1c215001c115041c015081bf150c1be15101bd15141bc15181bb151c1ba15201b915241b815281b7152c1b615301b515341b415381b2153c1b115401b015441af15481ae154c1ad15501ac15541ab15581aa155c1a915601a815641a715681a6156c1a515701a415741a315781a1157c1a0158019f158419e158819d158c19c159019b159419a1598199159c19815a019615a419515a819415ac19315b019215b419115b818f15bc18e15c018d15c418c15c818a15cc18915d018815d418715d818615dc18515e019025e418e25e818315ec19135f01821634d7d065558215f818525fc18636001865),
  (195, 0x1e314881e2148c1e114901e014941df14981de149c1dd14a01dc14a41da14a81d914ac1d814b01d714b41d614b81d514bc1d414c01d314c41d214c81d114cc1d014d01cf14d41ce14d81cd14dc1cc14e01cb14e41ca14e81c914ec1c814f01c714f41c614f81c514fc1c415001c315041c215081c1150c1c015101bf15141be15181bd151c1bc15201bb15241ba15281b9152c1b815301b715341b615381b5153c1b315401b215441b115481b0154c1af15501ae15541ad15581ac155c1ab15601aa15641a915681a8156c1a715701a615741a515781a4157c1a215801a115841a0158819f158c19e159019d159419c159819b159c19a15a019915a419715a819615ac19515b019415b419315b819115bc19015c018f15c418e15c818d15cc18b15d018a15d418915d818815dc18715e018615e419125e818f25ec18415f019235f41831638d7e065958315fc186260018736041875),
  (195, 0x1e4148c1e314901e214941e114981e0149c1df14a01de14a41dd14a81db14ac1da14b01d914b41d814b81d714bc1d614c01d514c41d414c81d314cc1d214d01d114d41d014d81cf14dc1ce14e01cd14e41cc14e81cb14ec1ca14f01c914f41c814f81c714fc1c615001c515041c415081c3150c1c215101c115141c015181bf151c1be15201bd15241bc15281bb152c1ba15301b915341b815381b7153c1b615401b415441b315481b2154c1b115501b015541af15581ae155c1ad15601ac15641ab15681aa156c1a915701a815741a715781a6157c1a515801a315841a215881a1158c1a0159019f159419e159819d159c19c15a019b15a419915a819815ac19715b019615b419515b819415bc19215c019115c419015c818f15cc18e15d018c15d418b15d818a15dc18915e018815e418715e819225ec19025f018515f419335f8184163cd7f06491841600187260418836081885),
  (196, 0x48c1e514901e414941e314981e2149c1e114a01e014a41df14a81de14ac1dc14b01db14b41da14b81d914bc1d814c01d714c41d614c81d514cc1d414d01d314d41d214d81d114dc1d014e01cf14e41ce14e81cd14ec1cc14f01cb14f41ca14f81c914fc1c815001c715041c615081c5150c1c415101c315141c215181c1151c1c015201bf15241be15281bd152c1bc15301bb15341ba15381b9153c1b815401b715441b515481b4154c1b315501b215541b115581b0155c1af15601ae15641ad15681ac156c1ab15701aa15741a915781a8157c1a715801a615841a415881a3158c1a215901a115941a0159819f159c19e15a019d15a419c15a819a15ac19915b019815b419715b819615bc19515c019315c419215c819115cc19015d018f15d418d15d818c15dc18b15e018a15e418915e818815ec19325f019125f418615f819435fc1851640d80064d18516041882608189360c1895)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_16 : checkChunk 768 specs_16 = true := by decide +kernel

private def specs_17 : List (ℕ × ℕ) := [
  (196, 0x4901e614941e514981e4149c1e314a01e214a41e114a81e014ac1de14b01dd14b41dc14b81db14bc1da14c01d914c41d814c81d714cc1d614d01d514d41d414d81d314dc1d214e01d114e41d014e81cf14ec1ce14f01cd14f41cc14f81cb14fc1ca15001c915041c815081c7150c1c615101c515141c415181c3151c1c215201c115241c015281bf152c1be15301bd15341bc15381bb153c1ba15401b915441b815481b6154c1b515501b415541b315581b2155c1b115601b015641af15681ae156c1ad15701ac15741ab15781aa157c1a915801a815841a715881a5158c1a415901a315941a215981a1159c1a015a019f15a419e15a819d15ac19b15b019a15b419915b819815bc19715c019615c419415c819315cc19215d019115d419015d818e15dc18d15e018c15e418b15e818a15ec18915f019425f419225f818715fc19536001861644d8106511861608189260c18a361018a5),
  (198, 0x7a0525079c526079852707945280790529078c52a078852b078452c077c52d077852e077452f0770530076c531076853207645330760534075c535075853607545370750538074c539074853a074453b074053c073c53d073853e073453f0730540072c541072854207245430720544071c545071854607145470710548070c549070854a070454b070054c06fc54d06f854e06f454f06f055006ec55106e855206e455306dc55406d855506d455606d055706cc55806c855906c455a06c055b06bc55c06b855d06b455e06b055f06ac56006a856106a456206a0563069856406945650690566068c56706885680684569068056a067c56b067856c067056d066c56e066856f06645700660571065c57206545730650574064c57506485760644577063c5780638579063457a063057b062c57c062857d06245a035f819325fc188160019636041871648d820655187160c18a261018b361418b5),
  (198, 0x7a452607a0527079c5280798529079452a079052b078c52c078852d078052e077c52f077853007745310770532076c533076853407645350760536075c53707585380754539075053a074c53b074853c074453d074053e073c53f073854007345410730542072c543072854407245450720546071c54707185480714549071054a070c54b070854c070454d070054e06fc54f06f855006f455106f055206ec55306e455406e055506dc55606d855706d455806d055906cc55a06c855b06c455c06c055d06bc55e06b855f06b456006b056106ac56206a856306a4564069c565069856606945670690568068c569068856a068456b068056c067c56d067456e067056f066c570066857106645720660573065857406545750650576064c57706485780640579063c57a063857b063457c063057d062c57e06285a135fc194260018916041973608188164cd830659188161018b261418c361818c5),
  (199, 0x12607a852707a452807a0529079c52a079852b079452c079052d078c52e078452f0780530077c531077853207745330770534076c535076853607645370760538075c539075853a075453b075053c074c53d074853e074453f0740540073c541073854207345430730544072c545072854607245470720548071c549071854a071454b071054c070c54d070854e070454f070055006fc55106f855206f455306f055406e855506e455606e055706dc55806d855906d455a06d055b06cc55c06c855d06c455e06c055f06bc56006b856106b456206b056306ac56406a856506a0566069c56706985680694569069056a068c56b068856c068456d068056e067856f06745700670571066c57206685730664574065c575065857606545770650578064c579064457a064057b063c57c063857d063457e063057f062c5a23600195260418a1608198360c1891650d84065d189161418c261818d361c18d5),
  (199, 0x12707ac52807a852907a452a07a052b079c52c079852d079452e078c52f078853007845310780532077c533077853407745350770536076c53707685380764539076053a075c53b075853c075453d075053e074c53f074854007445410740542073c543073854407345450730546072c54707285480724549072054a071c54b071854c071454d071054e070c54f07085500704551070055206fc55306f855406f455506ec55606e855706e455806e055906dc55a06d855b06d455c06d055d06cc55e06c855f06c456006c056106bc56206b856306b456406b056506ac56606a456706a0568069c569069856a069456b069056c068c56d068856e068456f067c570067857106745720670573066c57406685750660576065c57706585780654579065057a064857b064457c064057d063c57e063857f063458006305a33604196260818b160c199361018a1654d85066118a161818d261c18e362018e5),
  (200, 0x7b452807b052907ac52a07a852b07a452c07a052d079c52e079852f0790530078c531078853207845330780534077c535077853607745370770538076c539076853a076453b076053c075c53d075853e075453f0750540074c541074854207445430740544073c545073854607345470730548072c549072854a072454b072054c071c54d071854e071454f0710550070c55107085520704553070055406fc55506f855606f055706ec55806e855906e455a06e055b06dc55c06d855d06d455e06d055f06cc56006c856106c456206c056306bc56406b856506b456606b056706a856806a456906a056a069c56b069856c069456d069056e068c56f06885700680571067c572067857306745740670575066c57606645770660578065c579065857a06bc97b064c57c064857d064457e064057f063c580063858106345a43608197260c18c161019a361418b1658d86066518b161c18e262018f362418f5)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_17 : checkChunk 780 specs_17 = true := by decide +kernel

private def specs_18 : List (ℕ × ℕ) := [
  (199, 0x1ee14a41ed14a81ec14ac1eb14b01ea14b41e914b81e814bc1e714c01e514c41e414c81e314cc1e214d01e114d41e014d81df14dc1de14e01dd14e41dc14e81db14ec1da14f01d914f41d814f81d714fc1d615001d515041d415081d3150c1d215101d115141d015181cf151c1ce15201cd15241cc15281cb152c1ca15301c915341c815381c7153c1c615401c515441c415481c3154c1c215501c115541c015581bf155c1bd15601bc15641bb15681ba156c1b915701b815741b715781b6157c1b515801b415841b315881b2158c1b115901b015941af15981ae159c1ac15a01ab15a41aa15a81a915ac1a815b01a715b41a615b81a515bc1a415c01a315c41a115c81a015cc19f15d019e15d419d15d819c15dc19a15e019915e419815e819715ec1af25f019415f419315f819215fc1911600190160418f160818e160c198261018d161419b361818c165cd87066918c162018f262419036281905),
  (200, 0x4a41ef14a81ee14ac1ed14b01ec14b41eb14b81ea14bc1e914c01e814c41e614c81e514cc1e414d01e314d41e214d81e114dc1e014e01df14e41de14e81dd14ec1dc14f01db14f41da14f81d914fc1d815001d715041d615081d5150c1d415101d315141d215181d1151c1d015201cf15241ce15281cd152c1cc15301cb15341ca15381c9153c1c815401c715441c615481c5154c1c415501c315541c215581c1155c1c015601be15641bd15681bc156c1bb15701ba15741b915781b8157c1b715801b615841b515881b4158c1b315901b215941b115981b0159c1af15a01ad15a41ac15a81ab15ac1aa15b01a915b41a815b81a715bc1a615c01a515c41a415c81a215cc1a115d01a015d419f15d819e15dc19d15e019b15e419a15e819915ec19815f01b025f419515f819415fc193160019216041911608190160c18f1610199261418e161819c361c18d1660d88066d18d16241902628191362c1915),
  (200, 0x4a81f014ac1ef14b01ee14b41ed14b81ec14bc1eb14c01ea14c41e814c81e714cc1e614d01e514d41e414d81e314dc1e214e01e114e41e014e81df14ec1de14f01dd14f41dc14f81db14fc1da15001d915041d815081d7150c1d615101d515141d415181d3151c1d215201d115241d015281cf152c1ce15301cd15341cc15381cb153c1ca15401c915441c815481c7154c1c615501c515541c415581c3155c1c215601c115641bf15681be156c1bd15701bc15741bb15781ba157c1b915801b815841b715881b6158c1b515901b415941b315981b2159c1b115a01b015a41ae15a81ad15ac1ac15b01ab15b41aa15b81a915bc1a815c01a715c41a615c81a515cc1a315d01a215d41a115d81a015dc19f15e019e15e419c15e819b15ec19a15f019915f419715f819615fc195160019416041931608192160c1911610190161419a261818f161c19d362018e1664d89067118e1628191262c19236301925),
  (201, 0x1f214ac1f114b01f014b41ef14b81ee14bc1ed14c01ec14c41eb14c81e914cc1e814d01e714d41e614d81e514dc1e414e01e314e41e214e81e114ec1e014f01df14f41de14f81dd14fc1dc15001db15041da15081d9150c1d815101d715141d615181d5151c1d415201d315241d215281d1152c1d015301cf15341ce15381cd153c1cc15401cb15441ca15481c9154c1c815501c715541c615581c5155c1c415601c315641c115681c0156c1bf15701be15741bd15781bc157c1bb15801ba15841b915881b8158c1b715901b615941b515981b4159c1b315a01b215a41b115a81af15ac1ae15b01ad15b41ac15b81ab15bc1aa15c01a915c41a815c81a715cc1a615d01a415d41a315d81a215dc1a115e01a015e419f15e819d15ec19c15f019b15f419a15f819815fc197160019616041951608194160c19316101921614191161819b261c190162019e362418f1668d8a067518f162c192263019336341935),
  (201, 0x1f314b01f214b41f114b81f014bc1ef14c01ee14c41ed14c81ec14cc1ea14d01e914d41e814d81e714dc1e614e01e514e41e414e81e314ec1e214f01e114f41e014f81df14fc1de15001dd15041dc15081db150c1da15101d915141d815181d7151c1d615201d515241d415281d3152c1d215301d115341d015381cf153c1ce15401cd15441cc15481cb154c1ca15501c915541c815581c7155c1c615601c515641c415681c2156c1c115701c015741bf15781be157c1bd15801bc15841bb15881ba158c1b915901b815941b715981b6159c1b515a01b415a41b315a81b215ac1b015b01af15b41ae15b81ad15bc1ac15c01ab15c41aa15c81a915cc1a815d01a715d41a515d81a415dc1a315e01a215e41a115e81a015ec19e15f019d15f419c15f819b15fc199160019816041971608196160c195161019416141931618192161c19c2620191162419f3628190166cd8b06791901630193263419436381945)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_18 : checkChunk 792 specs_18 = true := by decide +kernel

private def specs_19 : List (ℕ × ℕ) := [
  (202, 0x4b01f414b41f314b81f214bc1f114c01f014c41ef14c81ee14cc1ed14d01eb14d41ea14d81e914dc1e814e01e714e41e614e81e514ec1e414f01e314f41e214f81e114fc1e015001df15041de15081dd150c1dc15101db15141da15181d9151c1d815201d715241d615281d5152c1d415301d315341d215381d1153c1d015401cf15441ce15481cd154c1cc15501cb15541ca15581c9155c1c815601c715641c615681c5156c1c315701c215741c115781c0157c1bf15801be15841bd15881bc158c1bb15901ba15941b915981b8159c1b715a01b615a41b515a81b415ac1b315b01b115b41b015b81af15bc1ae15c01ad15c41ac15c81ab15cc1aa15d01a915d41a715d81a615dc1a515e01a415e41a315e81a215ec1a115f019f15f419e15f819d15fc19c160019a16041991608198160c197161019616141951618194161c193162019d262419216281a0362c1911670d8c067d19116341942638195363c1955),
  (202, 0x4b41f514b81f414bc1f314c01f214c41f114c81f014cc1ef14d01ed14d41ec14d81eb14dc1ea14e01e914e41e814e81e714ec1e614f01e514f41e414f81e314fc1e215001e115041e015081df150c1de15101dd15141dc15181db151c1da15201d915241d815281d7152c1d615301d515341d415381d3153c1d215401d115441d015481cf154c1ce15501cd15541cc15581cb155c1ca15601c915641c815681c7156c1c615701c415741c315781c2157c1c115801c015841bf15881be158c1bd15901bc15941bb15981ba159c1b915a01b815a41b715a81b615ac1b515b01b415b41b215b81b115bc1b015c01af15c41ae15c81ad15cc1ac15d01ab15d41aa15d81a815dc1a715e01a615e41a515e81a415ec1a315f01a215f41a015f819f15fc19e160019d160419b160819a160c199161019816141971618196161c1951620194162419e2628193162c1a136301921674d8d06811921638195263c19636401965),
  (203, 0x1f714b81f614bc1f514c01f414c41f314c81f214cc1f114d01f014d41ee14d81ed14dc1ec14e01eb14e41ea14e81e914ec1e814f01e714f41e614f81e514fc1e415001e315041e215081e1150c1e015101df15141de15181dd151c1dc15201db15241da15281d9152c1d815301d715341d615381d5153c1d415401d315441d215481d1154c1d015501cf15541ce15581cd155c1cc15601cb15641ca15681c9156c1c815701c715741c515781c4157c1c315801c215841c115881c0158c1bf15901be15941bd15981bc159c1bb15a01ba15a41b915a81b815ac1b715b01b615b41b515b81b315bc1b215c01b115c41b015c81af15cc1ae15d01ad15d41ac15d81ab15dc1a915e01a815e41a715e81a615ec1a515f01a415f41a215f81a115fc1a0160019f160419e160819c160c19b161019a16141991618198161c19716201961624195162819f262c19416301a236341931678d8e0685193163c196264019736441975),
  (203, 0x1f814bc1f714c01f614c41f514c81f414cc1f314d01f214d41f114d81ef14dc1ee14e01ed14e41ec14e81eb14ec1ea14f01e914f41e814f81e714fc1e615001e515041e415081e3150c1e215101e115141e015181df151c1de15201dd15241dc15281db152c1da15301d915341d815381d7153c1d615401d515441d415481d3154c1d215501d115541d015581cf155c1ce15601cd15641cc15681cb156c1ca15701c915741c815781c6157c1c515801c415841c315881c2158c1c115901c015941bf15981be159c1bd15a01bc15a41bb15a81ba15ac1b915b01b815b41b715b81b615bc1b415c01b315c41b215c81b115cc1b015d01af15d41ae15d81ad15dc1ac15e01aa15e41a915e81a815ec1a715f01a615f41a515f81a315fc1a216001a116041a0160819f160c19d161019c161419b161819a161c199162019816241971628196162c1a0263019516341a33638194167cd8f06891941640197264419836481985),
  (204, 0x4bc1f914c01f814c41f714c81f614cc1f514d01f414d41f314d81f214dc1f014e01ef14e41ee14e81ed14ec1ec14f01eb14f41ea14f81e914fc1e815001e715041e615081e5150c1e415101e315141e215181e1151c1e015201df15241de15281dd152c1dc15301db15341da15381d9153c1d815401d715441d615481d5154c1d415501d315541d215581d1155c1d015601cf15641ce15681cd156c1cc15701cb15741ca15781c9157c1c715801c615841c515881c4158c1c315901c215941c115981c0159c1bf15a01be15a41bd15a81bc15ac1bb15b01ba15b41b915b81b815bc1b715c01b515c41b415c81b315cc1b215d01b115d41b015d81af15dc1ae15e01ad15e41ab15e81aa15ec1a915f01a815f41a715f81a615fc1a416001a316041a216081a1160c1a0161019e161419d161819c161c19b162019a16241991628198162c19716301a1263419616381a4363c19516c1990068d19516441982648199364c1995)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_19 : checkChunk 802 specs_19 = true := by decide +kernel

private def specs_20 : List (ℕ × ℕ) := [
  (204, 0x4c01fa14c41f914c81f814cc1f714d01f614d41f514d81f414dc1f314e01f114e41f014e81ef14ec1ee14f01ed14f41ec14f81eb14fc1ea15001e915041e815081e7150c1e615101e515141e415181e3151c1e215201e115241e015281df152c1de15301dd15341dc15381db153c1da15401d915441d815481d7154c1d615501d515541d415581d3155c1d215601d115641d015681cf156c1ce15701cd15741cc15781cb157c1c915801c815841c715881c6158c1c515901c415941c315981c2159c1c115a01c015a41bf15a81be15ac1bd15b01bc15b41bb15b81ba15bc1b915c01b715c41b615c81b515cc1b415d01b315d41b215d81b115dc1b015e01af15e41ae15e81ac15ec1ab15f01aa15f41a915f81a815fc1a716001a516041a416081a3160c1a216101a1161419f161819e161c19d162019c162419b162819a162c199163019816341a22638197163c1a53640196169919106911961648199264c19a365019a5),
  (205, 0x1fc14c41fb14c81fa14cc1f914d01f814d41f714d81f614dc1f514e01f314e41f214e81f114ec1f014f01ef14f41ee14f81ed14fc1ec15001eb15041ea15081e9150c1e815101e715141e615181e5151c1e415201e315241e215281e1152c1e015301df15341de15381dd153c1dc15401db15441da15481d9154c1d815501d715541d615581d5155c1d415601d315641d215681d1156c1d015701cf15741ce15781cd157c1cc15801ca15841c915881c8158c1c715901c615941c515981c4159c1c315a01c215a41c115a81c015ac1bf15b01be15b41bd15b81bc15bc1bb15c01ba15c41b815c81b715cc1b615d01b515d41b415d81b315dc1b215e01b115e41b015e81af15ec1ad15f01ac15f41ab15f81aa15fc1a916001a816041a616081a5160c1a416101a316141a216181a0161c19f162019e162419d162819c162c19b163019a163419916381a3263c19816401ad4644197169d1920695197164c19a265019b365419b5),
  (205, 0x1fd14c81fc14cc1fb14d01fa14d41f914d81f814dc1f714e01f614e41f414e81f314ec1f214f01f114f41f014f81ef14fc1ee15001ed15041ec15081eb150c1ea15101e915141e815181e7151c1e615201e515241e415281e3152c1e215301e115341e015381df153c1de15401dd15441dc15481db154c1da15501d915541d815581d7155c1d615601d515641d415681d3156c1d215701d115741d015781cf157c1ce15801cd15841cb15881ca158c1c915901c815941c715981c6159c1c515a01c415a41c315a81c215ac1c115b01c015b41bf15b81be15bc1bd15c01bc15c41bb15c81b915cc1b815d01b715d41b615d81b515dc1b415e01b315e41b215e81b115ec1b015f01ae15f41ad15f81ac15fc1ab16001aa16041a916081a7160c1a616101a516141a416181a3161c1a116201a0162419f162819e162c19d163019c163419b163819a163c1a4264019916441ae464819816a11930699198165019b265419c365819c5),
  (206, 0x4c81fe14cc1fd14d01fc14d41fb14d81fa14dc1f914e01f814e41f714e81f514ec1f414f01f314f41f214f81f114fc1f015001ef15041ee15081ed150c1ec15101eb15141ea15181e9151c1e815201e715241e615281e5152c1e415301e315341e215381e1153c1e015401df15441de15481dd154c1dc15501db15541da15581d9155c1d815601d715641d615681d5156c1d415701d315741d215781d1157c1d015801cf15841ce15881cc158c1cb15901ca15941c915981c8159c1c715a01c615a41c515a81c415ac1c315b01c215b41c115b81c015bc1bf15c01be15c41bd15c81bc15cc1ba15d01b915d41b815d81b715dc1b615e01b515e41b415e81b315ec1b215f01b115f41af15f81ae15fc1ad16001ac16041ab16081aa160c1a816101a716141a616181a5161c1a416201a216241a116281a0162c19f163019e163419d163819c163c19b16401a5264419a16481af464c19916a5194069d199165419c265819d365c19d5),
  (206, 0x4cc1ff14d01fe14d41fd14d81fc14dc1fb14e01fa14e41f914e81f814ec1f614f01f514f41f414f81f314fc1f215001f115041f015081ef150c1ee15101ed15141ec15181eb151c1ea15201e915241e815281e7152c1e615301e515341e415381e3153c1e215401e115441e015481df154c1de15501dd15541dc15581db155c1da15601d915641d815681d7156c1d615701d515741d415781d3157c1d215801d115841d015881cf158c1cd15901cc15941cb15981ca159c1c915a01c815a41c715a81c615ac1c515b01c415b41c315b81c215bc1c115c01c015c41bf15c81be15cc1bd15d01bb15d41ba15d81b915dc1b815e01b715e41b615e81b515ec1b415f01b315f41b215f81b015fc1af16001ae16041ad16081ac160c1ab16101a916141a816181a7161c1a616201a516241a316281a2162c1a116301a0163419f163819e163c19d164019c16441b0364819b164c1b0465019a16a919506a119a165819d265c19e366019e5)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_20 : checkChunk 812 specs_20 = true := by decide +kernel

private def specs_21 : List (ℕ × ℕ) := [
  (207, 0x20114d020014d41ff14d81fe14dc1fd14e01fc14e41fb14e81fa14ec1f814f01f714f41f614f81f514fc1f415001f315041f215081f1150c1f015101ef15141ee15181ed151c1ec15201eb15241ea15281e9152c1e815301e715341e615381e5153c1e415401e315441e215481e1154c1e015501df15541de15581dd155c1dc15601db15641da15681d9156c1d815701d715741d615781d5157c1d415801d315841d215881d1158c1d015901ce15941cd15981cc159c1cb15a01ca15a41c915a81c815ac1c715b01c615b41c515b81c415bc1c315c01c215c41c115c81c015cc1bf15d01be15d41bc15d81bb15dc1ba15e01b915e41b815e81b715ec1b615f01b515f41b415f81b315fc1b116001b016041af16081ae160c1ad16101ac16141aa16181a9161c1a816201a716241a616281a4162c1a316301a216341a116381a0163c19f164019e164419d16481b1364c19c16501b1465419b16ad19606c999b165c19e266019f366419f5),
  (207, 0x20214d420114d820014dc1ff14e01fe14e41fd14e81fc14ec1fb14f01f914f41f814f81f714fc1f615001f515041f415081f3150c1f215101f115141f015181ef151c1ee15201ed15241ec15281eb152c1ea15301e915341e815381e7153c1e615401e515441e415481e3154c1e215501e115541e015581df155c1de15601dd15641dc15681db156c1da15701d915741d815781d7157c1d615801d515841d415881d3158c1d215901d115941cf15981ce159c1cd15a01cc15a41cb15a81ca15ac1c915b01c815b41c715b81c615bc1c515c01c415c41c315c81c215cc1c115d01c015d41bf15d81bd15dc1bc15e01bb15e41ba15e81b915ec1b815f01b715f41b615f81b515fc1b416001b216041b116081b0160c1af16101ae16141ad16181ab161c1aa16201a916241a816281a7162c1a516301a416341a316381a2163c1a116401a0164419f164819e164c1b2365019d16541b2465819c16b119706cd99c166019f26641a036681a05),
  (209, 0x135080c53608085370804538080053907fc53a07f853b07f453c07f053d07e853e07e453f07e054007dc54107d854207d454307d054407cc54507c854607c454707c054807bc54907b854a07b454b07b054c07ac54d07a854e07a454f07a0550079c551079855207945530790554078c555078855607845570780558077c559077855a077455b077055c076c55d076855e076455f0760560075c561075856207545630750564074c56507445660740567073c5680738569073456a073056b072c56c072856d072456e072056f071c570071857107145720710573070c57407085750704576070057706f857806f457906f057a06ec57b06e857c06e457d06e057e06dc57f06d858006d458106cc58206c858306c458406c058506bc58606b858706b058806ac58906a858a06a458b071098c069858d069458e069058f068c590068859106845920680593067c59406ccd95067859606e959706745ad46601a636f619d16641a026681a1366c1a15),
  (208, 0x4d820414dc20314e020214e420114e820014ec1ff14f01fe14f41fd14f81fb14fc1fa15001f915041f815081f7150c1f615101f515141f415181f3151c1f215201f115241f015281ef152c1ee15301ed15341ec15381eb153c1ea15401e915441e815481e7154c1e615501e515541e415581e3155c1e215601e115641e015681df156c1de15701dd15741dc15781db157c1da15801d915841d815881d7158c1d615901d515941d415981d2159c1d115a01d015a41cf15a81ce15ac1cd15b01cc15b41cb15b81ca15bc1c915c01c815c41c715c81c615cc1c515d01c415d41c315d81c215dc1c115e01bf15e41be15e81bd15ec1bc15f01bb15f41ba15f81b915fc1b816001b716041b516081b4160c1b316101b216141b116181b0161c1af16201ad16241ac16281ab162c1aa16301c426341a716381a6163c1a516401a416441a316481a2164c1a116501a016541b4365819f165c1ba566019e16b9199069cd9e16681a1266c1a236701a25),
  (209, 0x20614dc20514e020414e420314e820214ec20114f020014f41ff14f81fd14fc1fc15001fb15041fa15081f9150c1f815101f715141f615181f5151c1f415201f315241f215281f1152c1f015301ef15341ee15381ed153c1ec15401eb15441ea15481e9154c1e815501e715541e615581e5155c1e415601e315641e215681e1156c1e015701df15741de15781dd157c1dc15801db15841da15881d9158c1d815901d715941d615981d5159c1d315a01d215a41d115a81d015ac1cf15b01ce15b41cd15b81cc15bc1cb15c01ca15c41c915c81c815cc1c715d01c615d41c515d81c415dc1c315e01c215e41c015e81bf15ec1be15f01bd15f41bc15f81bb15fc1ba16001b916041b816081b6160c1b516101b416141b316181b2161c1b116201b016241ae16281ad162c1ac16301ab16341a916381a8163c1a716401a616441a516481a4164c1a316501a216541a116581b5365c1a016601bb566419f16bd19a06a0d9f166c1a226701a336741a35)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_21 : checkChunk 822 specs_21 = true := by decide +kernel

private def specs_22 : List (ℕ × ℕ) := [
  (209, 0x20714e020614e420514e820414ec20314f020214f420114f820014fc1fe15001fd15041fc15081fb150c1fa15101f915141f815181f7151c1f615201f515241f415281f3152c1f215301f115341f015381ef153c1ee15401ed15441ec15481eb154c1ea15501e915541e815581e7155c1e615601e515641e415681e3156c1e215701e115741e015781df157c1de15801dd15841dc15881db158c1da15901d915941d815981d7159c1d615a01d415a41d315a81d215ac1d115b01d015b41cf15b81ce15bc1cd15c01cc15c41cb15c81ca15cc1c915d01c815d41c715d81c615dc1c515e01c415e41c315e81c115ec1c015f01bf15f41be15f81bd15fc1bc16001bb16041ba16081b9160c1b716101b616141b516181b4161c1b316201b216241b116281af162c1ae16301ad16341ac16381aa163c1a916401a816441a716481a6164c1a516501a416541a316581a2165c1b636601a116641b546681a016c119b06a4da016701a326741a436781a45),
  (210, 0x4e020814e420714e820614ec20514f020414f420314f820214fc20115001ff15041fe15081fd150c1fc15101fb15141fa15181f9151c1f815201f715241f615281f5152c1f415301f315341f215381f1153c1f015401ef15441ee15481ed154c1ec15501eb15541ea15581e9155c1e815601e715641e615681e5156c1e415701e315741e215781e1157c1e015801df15841de15881dd158c1dc15901db15941da15981d9159c1d815a01d715a41d515a81d415ac1d315b01d215b41d115b81d015bc1cf15c01ce15c41cd15c81cc15cc1cb15d01ca15d41c915d81c815dc1c715e01c615e41c515e81c315ec1c215f01c115f41c015f81bf15fc1be16001bd16041bc16081bb160c1ba16101b816141b716181b6161c1b516201b416241b316281b2162c1b016301af16341ae16381ad163c1ab16401aa16441a916481a8164c1a716501a616541a516581a4165c1a316601b736641a216681b6466c1a116c519c06a8da116741a426781a5367c1a55),
  (210, 0x4e420914e820814ec20714f020614f420514f820414fc2031500202150420015081ff150c1fe15101fd15141fc15181fb151c1fa15201f915241f815281f7152c1f615301f515341f415381f3153c1f215401f115441f015481ef154c1ee15501ed15541ec15581eb155c1ea15601e915641e815681e7156c1e615701e515741e415781e3157c1e215801e115841e015881df158c1de15901dd15941dc15981db159c1da15a01d915a41d815a81d615ac1d515b01d415b41d315b81d215bc1d115c01d015c41cf15c81ce15cc1cd15d01cc15d41cb15d81ca15dc1c915e01c815e41c715e81c615ec1c415f01c315f41c215f81c115fc1c016001bf16041be16081bd160c1bc16101bb16141b916181b8161c1b716201b616241b516281b4162c1b316301b116341b016381af163c1ae16401ac16441ab16481aa164c1a916501a816541a716581a6165c1a516601a416641b836681a3166c1b746701a216c919d06acda216781a5267c1a636801a65),
  (211, 0x20b14e820a14ec20914f020814f420714f820614fc205150020415042021508201150c20015101ff15141fe15181fd151c1fc15201fb15241fa15281f9152c1f815301f715341f615381f5153c1f415401f315441f215481f1154c1f015501ef15541ee15581ed155c1ec15601eb15641ea15681e9156c1e815701e715741e615781e5157c1e415801e315841e215881e1158c1e015901df15941de15981dd159c1dc15a01db15a41da15a81d915ac1d715b01d615b41d515b81d415bc1d315c01d215c41d115c81d015cc1cf15d01ce15d41cd15d81cc15dc1cb15e01ca15e41c915e81c815ec1c715f01c515f41c415f81c315fc1c216001c116041c016081bf160c1be16101bd16141bc16181ba161c1b916201b816241b716281b6162c1b516301b316341b216381b1163c1b016401af16441ad16481ac164c1ab16501aa16541a916581a8165c1a716601a616641a516681c3466c1a416701b846741a316cd19e06b0da3167c1a626801a736841a75),
  (211, 0x20c14ec20b14f020a14f420914f820814fc207150020615042051508203150c2021510201151420015181ff151c1fe15201fd15241fc15281fb152c1fa15301f915341f815381f7153c1f615401f515441f415481f3154c1f215501f115541f015581ef155c1ee15601ed15641ec15681eb156c1ea15701e915741e815781e7157c1e615801e515841e415881e3158c1e215901e115941e015981df159c1de15a01dd15a41dc15a81db15ac1da15b01d815b41d715b81d615bc1d515c01d415c41d315c81d215cc1d115d01d015d41cf15d81ce15dc1cd15e01cc15e41cb15e81ca15ec1c915f01c815f41c615f81c515fc1c416001c316041c216081c1160c1c016101bf16141be16181bd161c1bb16201ba16241b916281b8162c1b716301b616341b416381b3163c1b216401b116441b016481ae164c1ad16501ac16541ab16581aa165c1a916601a816641a716681a6166c1c346701a516741b946781a416d119f06b4da416801a726841a836881a85)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_22 : checkChunk 832 specs_22 = true := by decide +kernel

private def specs_23 : List (ℕ × ℕ) := [
  (212, 0x4ec20d14f020c14f420b14f820a14fc209150020815042071508206150c204151020315142021518201151c20015201ff15241fe15281fd152c1fc15301fb15341fa15381f9153c1f815401f715441f615481f5154c1f415501f315541f215581f1155c1f015601ef15641ee15681ed156c1ec15701eb15741ea15781e9157c1e815801e715841e615881e5158c1e415901e315941e215981e1159c1e015a01df15a41de15a81dd15ac1dc15b01da15b41d915b81d815bc1d715c01d615c41d515c81d415cc1d315d01d215d41d115d81d015dc1cf15e01ce15e41cd15e81cc15ec1cb15f01ca15f41c915f81c715fc1c616001c516041c416081c3160c1c216101c116141c016181bf161c1be16201bc16241bb16281ba162c1b916301b816341b716381b5163c1b416401b316441b216481b1164c1af16501ae16541ad16581ac165c1ab16601aa16641a916681a8166c1a716701ba36741a616781ba467c1a516d51a006b8da516841a826881a9368c1a95),
  (212, 0x4f020e14f420d14f820c14fc20b150020a15042091508208150c207151020515142041518203151c2021520201152420015281ff152c1fe15301fd15341fc15381fb153c1fa15401f915441f815481f7154c1f615501f515541f415581f3155c1f215601f115641f015681ef156c1ee15701ed15741ec15781eb157c1ea15801e915841e815881e7158c1e615901e515941e415981e3159c1e215a01e115a41e015a81df15ac1de15b01dd15b41db15b81da15bc1d915c01d815c41d715c81d615cc1d515d01d415d41d315d81d215dc1d115e01d015e41cf15e81ce15ec1cd15f01cc15f41cb15f81ca15fc1c816001c716041c616081c5160c1c416101c316141c216181c1161c1c016201bf16241bd16281bc162c1bb16301ba16341b916381b8163c1b616401b516441b416481b3164c1b216501b016541af16581ae165c1ad16601ac16641ab16681aa166c1a916701a816741bb36781a7167c1bb46801a616d91a106bcda616881a9268c1aa36901aa5),
  (213, 0x21014f420f14f820e14fc20d150020c150420b150820a150c209151020715142061518205151c204152020315242021528201152c20015301ff15341fe15381fd153c1fc15401fb15441fa15481f9154c1f815501f715541f615581f5155c1f415601f315641f215681f1156c1f015701ef15741ee15781ed157c1ec15801eb15841ea15881e9158c1e815901e715941e615981e5159c1e415a01e315a41e215a81e115ac1e015b01df15b41de15b81dc15bc1db15c01da15c41d915c81d815cc1d715d01d615d41d515d81d415dc1d315e01d215e41d115e81d015ec1cf15f01ce15f41cd15f81cc15fc1cb16001c916041c816081c7160c1c616101c516141c416181c3161c1c216201c116241c016281be162c1bd16301bc16341bb16381ba163c1b916401b716441b616481b5164c1b416501b316541b116581b0165c1af16601ae16641ad16681ac166c1ab16701aa16741a916781bc367c1a816801b536841a716dd1a206c0da7168c1aa26901ab36941ab5),
  (213, 0x21114f821014fc20f150020e150420d150820c150c20b151020a15142081518207151c206152020515242041528203152c2021530201153420015381ff153c1fe15401fd15441fc15481fb154c1fa15501f915541f815581f7155c1f615601f515641f415681f3156c1f215701f115741f015781ef157c1ee15801ed15841ec15881eb158c1ea15901e915941e815981e7159c1e615a01e515a41e415a81e315ac1e215b01e115b41e015b81df15bc1dd15c01dc15c41db15c81da15cc1d915d01d815d41d715d81d615dc1d515e01d415e41d315e81d215ec1d115f01d015f41cf15f81ce15fc1cd16001cc16041ca16081c9160c1c816101c716141c616181c5161c1c416201c316241c216281c1162c1bf16301be16341bd16381bc163c1bb16401ba16441b816481b7164c1b616501b516541b416581b2165c1b116601b016641af16681ae166c1ad16701ac16741ab16781aa167c1bd36801a916841b636881a816f55a306c4da816901ab26941ac36981ac5),
  (214, 0x4f821214fc2111500210150420f150820e150c20d151020c151420b1518209151c208152020715242061528205152c204153020315342021538201153c20015401ff15441fe15481fd154c1fc15501fb15541fa15581f9155c1f815601f715641f615681f5156c1f415701f315741f215781f1157c1f015801ef15841ee15881ed158c1ec15901eb15941ea15981e9159c1e815a01e715a41e615a81e515ac1e415b01e315b41e215b81e115bc1e015c01de15c41dd15c81dc15cc1db15d01da15d41d915d81d815dc1d715e01d615e41d515e81d415ec1d315f01d215f41d115f81d015fc1cf16001ce16041cd16081cb160c1ca16101c916141c816181c7161c1c616201c516241c416281c3162c1c216301c016341bf16381be163c1bd16401bc16441bb16481b9164c1b816501b716541b616581b5165c1b316601b216641b116681b0166c1af16701ae16741ad16781ac167c1ab16801be36841aa16881b7368c1a916f95a406c8da916941ac26981ad369c1ad5)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_23 : checkChunk 842 specs_23 = true := by decide +kernel

private def specs_24 : List (ℕ × ℕ) := [
  (214, 0x4fc213150021215042111508210150c20f151020e151420d151820c151c20a152020915242081528207152c206153020515342041538203153c2021540201154420015481ff154c1fe15501fd15541fc15581fb155c1fa15601f915641f815681f7156c1f615701f515741f415781f3157c1f215801f115841f015881ef158c1ee15901ed15941ec15981eb159c1ea15a01e915a41e815a81e715ac1e615b01e515b41e415b81e315bc1e215c01e115c41df15c81de15cc1dd15d01dc15d41db15d81da15dc1d915e01d815e41d715e81d615ec1d515f01d415f41d315f81d215fc1d116001d016041cf16081ce160c1cc16101cb16141ca16181c9161c1c816201c716241c616281c5162c1c416301c316341c116381c0163c1bf16401be16441bd16481bc164c1ba16501b916541b816581b7165c1b616601b416641b316681b2166c1b116701b016741af16781ae167c1ad16801ac16841bf36881ab168c1b836901aa16fd5a506ccdaa16981ad269c1ae36a01ae5),
  (215, 0x215150021415042131508212150c2111510210151420f151820e151c20d152020b152420a1528209152c208153020715342061538205153c204154020315442021548201154c20015501ff15541fe15581fd155c1fc15601fb15641fa15681f9156c1f815701f715741f615781f5157c1f415801f315841f215881f1158c1f015901ef15941ee15981ed159c1ec15a01eb15a41ea15a81e915ac1e815b01e715b41e615b81e515bc1e415c01e315c41e215c81e015cc1df15d01de15d41dd15d81dc15dc1db15e01da15e41d915e81d815ec1d715f01d615f41d515f81d415fc1d316001d216041d116081d0160c1ce16101cd16141cc16181cb161c1ca16201c916241c816281c7162c1c616301c516341c316381c2163c1c116401c016441bf16481be164c1bd16501bb16541ba16581b9165c1b816601b716641b516681b4166c1b316701b216741b116781b0167c1af16801ae16841ad16881c0368c1ac16901b936941ab17015a606d0dab169c1ae26a01af36a41af5),
  (215, 0x21615042151508214150c213151021215142111518210151c20f152020d152420c152820b152c20a153020915342081538207153c206154020515442041548203154c2021550201155420015581ff155c1fe15601fd15641fc15681fb156c1fa15701f915741f815781f7157c1f615801f515841f415881f3158c1f215901f115941f015981ef159c1ee15a01ed15a41ec15a81eb15ac1ea15b01e915b41e815b81e715bc1e615c01e515c41e415c81e215cc1e115d01e015d41df15d81de15dc1dd15e01dc15e41db15e81da15ec1d915f01d815f41d715f81d615fc1d516001d416041d316081d2160c1d116101cf16141ce16181cd161c1cc16201cb16241ca16281c9162c1c816301c716341c616381c4163c1c316401c216441c116481c0164c1bf16501be16541bc16581bb165c1ba16601b916641b816681b6166c1b516701b416741b316781b2167c1b116801b016841af16881ae168c1c136901ad16941ba36981ac17055a706d4dac16a01af26a41b036a81b05),
  (216, 0x5042171508216150c215151021415142131518212151c2111520210152420e152820d152c20c153020b153420a1538209153c208154020715442061548205154c204155020315542021558201155c20015601ff15641fe15681fd156c1fc15701fb15741fa15781f9157c1f815801f715841f615881f5158c1f415901f315941f215981f1159c1f015a01ef15a41ee15a81ed15ac1ec15b01eb15b41ea15b81e915bc1e815c01e715c41e615c81e515cc1e315d01e215d41e115d81e015dc1df15e01de15e41dd15e81dc15ec1db15f01da15f41d915f81d815fc1d716001d616041d516081d4160c1d316101d216141d016181cf161c1ce16201cd16241cc16281cb162c1ca16301c916341c816381c7163c1c516401c416441c316481c2164c1c116501c016541bf16581bd165c1bc16601bb16641ba16681b9166c1b716701b616741b516781b4167c1b316801b216841b116881b0168c1af16901c236941ae16981bb369c1ad17095a806d8dad16a41b026a81b136ac1b15),
  (216, 0x508218150c217151021615142151518214151c21315202121524211152820f152c20e153020d153420c153820b153c20a154020915442081548207154c206155020515542041558203155c2021560201156420015681ff156c1fe15701fd15741fc15781fb157c1fa15801f915841f815881f7158c1f615901f515941f415981f3159c1f215a01f115a41f015a81ef15ac1ee15b01ed15b41ec15b81eb15bc1ea15c01e915c41e815c81e715cc1e615d01e415d41e315d81e215dc1e115e01e015e41df15e81de15ec1dd15f01dc15f41db15f81da15fc1d916001d816041d716081d6160c1d516101d416141d316181d1161c1d016201cf16241ce16281cd162c1cc16301cb16341ca16381c9163c1c816401c616441c516481c4164c1c316501c216541c116581c0165c1be16601bd16641bc16681bb166c1ba16701b816741b716781b6167c1b516801b416841b316881b2168c1b116901b016941c336981af169c1bc36a01ae17219a906dcdae16a81b126ac1b236b01b25)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_24 : checkChunk 852 specs_24 = true := by decide +kernel

private def specs_25 : List (ℕ × ℕ) := [
  (218, 0x86854308645440860545085c546085854708545480850549084c54a084854b084054c083c54d083854e083454f0830550082c551082855208245530820554081c555081855608145570810558080c559080855a080455b080055c07fc55d07f855e07f455f07f056007ec56107e856207e456307e056407dc56507d856607d456707d056807cc56907c856a07c456b07c056c07bc56d07b856e07b456f07b057007ac57107a857207a457307a0574079c57507945760790577078c5780788579078457a078057b077c57c077857d077457e077057f076c580076858107645820760583075c58407585850754586075058707485880744589074058a073c58b073858c073458d073058e072c58f07285900724591071c592071859307145940710595070c5960708597070459806fc59906f859a06f459b06f059c076499d06e459e06e059f06dc5a006d85a106d45a2075cdb4168c1b316901b216941b116981c4369c1b016a01bd36a41af1739daa06e0daf16ac1b226b01b336b41b35),
  (216, 0x86c544086854508645460860547085c5480858549085454a085054b084854c084454d084054e083c54f083855008345510830552082c553082855408245550820556081c55708185580814559081055a080c55b080855c080455d080055e07fc55f07f856007f456107f056207ec56307e856407e456507e056607dc56707d856807d456907d056a07cc56b07c856c07c456d07c056e07bc56f07b857007b457107b057207ac57307a857407a457507a0576079857707945780790579078c57a078857b078457c078057d077c57e077857f07745800770581076c582076858307645840760585075c58607585870754588074c589074858a074458b074058c073c58d073858e073458f0730590072c59107285920720593071c594071859507145960710597070c5980708599070059a06fc59b06f859c06f459d076499e06e859f06e45a006e05a106dc5a206d85a307189a406d05a506cc5a606c85a706ec9a806c45a906f8daa06c05ab06e4db016b01b326b41b436b81b45),
  (217, 0x1440870545086c546086854708645480860549085c54a085854b085454c084c54d084854e084454f0840550083c551083855208345530830554082c555082855608245570820558081c559081855a081455b081055c080c55d080855e080455f080056007fc56107f856207f456307f056407ec56507e856607e456707e056807dc56907d856a07d456b07d056c07cc56d07c856e07c456f07c057007bc57107b857207b457307b057407ac57507a857607a4577079c5780798579079457a079057b078c57c078857d078457e078057f077c580077858107745820770583076c584076858507645860760587075c5880758589075058a074c58b074858c074458d074058e073c58f073859007345910730592072c59307245940720595071c596071859707145980710599070c59a070459b070059c06fc59d06f859e06f059f06ec5a006e85a106e45a206e05a306dc5a4071c9a506d45a606d05a706cc5a806f09a906c85aa06fcdab06c45ac06e8db116b41b426b81b536bc1b55),
  (217, 0x14508745460870547086c5480868549086454a086054b085c54c085854d085054e084c54f084855008445510840552083c553083855408345550830556082c55708285580824559082055a081c55b081855c081455d081055e080c55f08085600804561080056207fc56307f856407f456507f056607ec56707e856807e456907e056a07dc56b07d856c07d456d07d056e07cc56f07c857007c457107c057207bc57307b857407b457507b057607ac57707a857807a0579079c57a079857b079457c079057d078c57e078857f07845800780581077c582077858307745840770585076c586076858707645880760589075c58a075458b075058c074c58d074858e074458f0740590073c591073859207345930730594072859507245960720597071c5980718599071459a071059b070859c070459d070059e06fc59f06f45a006f05a106ec5a206e85a306e45a406e05a507209a606d85a706d45a806d05a906f49aa06cc5ab0700dac06c85ad06ecdb216b81b526bc1b636c01b65),
  (218, 0x87c546087854708745480870549086c54a086854b086454c086054d085c54e085454f0850550084c551084855208445530840554083c555083855608345570830558082c559082855a082455b082055c081c55d081855e081455f0810560080c56108085620804563080056407fc56507f856607f456707f056807ec56907e856a07e456b07e056c07dc56d07d856e07d456f07d057007cc57107c857207c457307c057407bc57507b857607b457707b057807a857907a457a07a057b079c57c079857d079457e079057f078c580078858107845820780583077c584077858507745860770587076c5880768589076458a076058b075858c075458d075058e074c58f074859007445910740592073c59307385940734595072c596072859707245980720599071c59a071859b07b499c070c59d070859e070459f07005a006f85a106f45a206f05a306ec5a406e85a506e45a607249a706dc5a806d85a906d45aa06f89ab06d05ac0704dad06cc5ae06f0db316bc1b626c01b736c41b75)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_25 : checkChunk 862 specs_25 = true := by decide +kernel

private def specs_26 : List (ℕ × ℕ) := [
  (219, 0x220151c21f152021e152421d152821c152c21b153021a15342191538217153c216154021515442141548213154c21215502111554210155820f155c20e156020d156420c156820b156c20a157020915742081578207157c206158020515842041588203158c2021590201159420015981ff159c1fe15a01fd15a41fc15a81fb15ac1fa15b01f915b41f815b81f715bc1f615c01f515c41f415c81f315cc1f215d01f115d41f015d81ef15dc1ee15e01ed15e41eb15e81ea15ec1e915f01e815f41e715f81e615fc1e516001e416041e316081e2160c1e116101e016141df16181de161c1dd16201dc16241db16281da162c1d916301d716341d616381d5163c1d416401d316441d216481d1164c1d016501cf16541ce16581cc165c1cb16601ca16641c916681c8166c1c716701c516741c416781c3167c1c216801c116841bf16881be168c1bd16901bc16941bb16981cd269c1ca26a01d736e05a906dc5aa06d85ab06fc9ac06d45ad0708dae06d05af06f4db416c01b726c41b836c81b85),
  (220, 0x51c2211520220152421f152821e152c21d153021c153421b153821a153c218154021715442161548215154c214155021315542121558211155c210156020f156420e156820d156c20c157020b157420a1578209157c208158020715842061588205158c204159020315942021598201159c20015a01ff15a41fe15a81fd15ac1fc15b01fb15b41fa15b81f915bc1f815c01f715c41f615c81f515cc1f415d01f315d41f215d81f115dc1f015e01ef15e41ee15e81ec15ec1eb15f01ea15f41e915f81e815fc1e716001e616041e516081e4160c1e316101e216141e116181e0161c1df16201de16241dd16281dc162c1db16301d916341d816381d7163c1d616401d516441d416481d3164c1d216501d116541d016581cf165c1cd16601cc16641cb16681ca166c1c916701c816741c616781c5167c1c416801c316841c216881c0168c1bf16901be16941bd16981bc169c1ce26a01cb26a41c826a81b816ac1b716b01c026b41b616b81c336bc1b516c01be36d45b106e09b206e4db30702db95),
  (220, 0x52022215242211528220152c21f153021e153421d153821c153c21b154021915442181548217154c216155021515542141558213155c21215602111564210156820f156c20e157020d157420c157820b157c20a158020915842081588207158c206159020515942041598203159c20215a020115a420015a81ff15ac1fe15b01fd15b41fc15b81fb15bc1fa15c01f915c41f815c81f715cc1f615d01f515d41f415d81f315dc1f215e01f115e41f015e81ef15ec1ed15f01ec15f41eb15f81ea15fc1e916001e816041e716081e6160c1e516101e416141e316181e2161c1e116201e016241df16281de162c1dd16301dc16341da16381d9163c1d816401d716441d616481d5164c1d416501d316541d216581d1165c1d016601ce16641cd16681cc166c1cb16701ca16741c916781c7167c1c616801c516841c416881c3168c1c116901c016941bf16981be169c1bd16a01cf26a41cc26a81c926ac1b916b01b816b41c126b81b716bc1c436c01b616c41bf36d85b206e49b306e8db40706dba5),
  (221, 0x22415242231528222152c2211530220153421f153821e153c21d154021c154421a1548219154c218155021715542161558215155c214156021315642121568211156c210157020f157420e157820d157c20c158020b158420a1588209158c208159020715942061598205159c20415a020315a420215a820115ac20015b01ff15b41fe15b81fd15bc1fc15c01fb15c41fa15c81f915cc1f815d01f715d41f615d81f515dc1f415e01f315e41f215e81f115ec1f015f01ee15f41ed15f81ec15fc1eb16001ea16041e916081e8160c1e716101e616141e516181e4161c1e316201e216241e116281e0162c1df16301de16341dd16381db163c1da16401d916441d816481d7164c1d616501d516541d416581d3165c1d216601d116641cf16681ce166c1cd16701cc16741cb16781ca167c1c816801c716841c616881c5168c1c416901c216941c116981c0169c1bf16a01be16a41d026a81cd26ac1ca26b01ba16b41b916b81c226bc1b816c01c536c41b716c81c036dc5b306e89b406ecdb5070adbb5),
  (221, 0x2251528224152c223153022215342211538220153c21f154021e154421c154821b154c21a155021915542181558217155c216156021515642141568213156c21215702111574210157820f157c20e158020d158420c158820b158c20a159020915942081598207159c20615a020515a420415a820315ac20215b020115b420015b81ff15bc1fe15c01fd15c41fc15c81fb15cc1fa15d01f915d41f815d81f715dc1f615e01f515e41f415e81f315ec1f215f01f115f41ef15f81ee15fc1ed16001ec16041eb16081ea160c1e916101e816141e716181e6161c1e516201e416241e316281e2162c1e116301e016341df16381de163c1dc16401db16441da16481d9164c1d816501d716541d616581d5165c1d416601d316641d216681d0166c1cf16701ce16741cd16781cc167c1cb16801c916841c816881c7168c1c616901c516941c316981c2169c1c116a01c016a41bf16a81d126ac1ce26b01cb26b41bb16b81ba16bc1c326c01b916c41c636c81b816cc1c136e05b406ec9b506f0db6070edbc5)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_26 : checkChunk 872 specs_26 = true := by decide +kernel

private def specs_27 : List (ℕ × ℕ) := [
  (222, 0x528226152c225153022415342231538222153c2211540220154421f154821d154c21c155021b155421a1558219155c218156021715642161568215156c214157021315742121578211157c210158020f158420e158820d158c20c159020b159420a1598209159c20815a020715a420615a820515ac20415b020315b420215b820115bc20015c01ff15c41fe15c81fd15cc1fc15d01fb15d41fa15d81f915dc1f815e01f715e41f615e81f515ec1f415f01f315f41f215f81f015fc1ef16001ee16041ed16081ec160c1eb16101ea16141e916181e8161c1e716201e616241e516281e4162c1e316301e216341e116381e0163c1df16401dd16441dc16481db164c1da16501d916541d816581d7165c1d616601d516641d416681d2166c1d116701d016741cf16781ce167c1cd16801cc16841ca16881c9168c1c816901c716941c616981c4169c1c316a01c216a41c116a81c016ac1d226b01cf26b41cc26b81bc16bc1bb16c01c426c41ba16c81c736cc1b916d01c236e45b506f09b606f4db707171bd5),
  (222, 0x52c227153022615342251538224153c223154022215442211548220154c21e155021d155421c155821b155c21a156021915642181568217156c216157021515742141578213157c21215802111584210158820f158c20e159020d159420c159820b159c20a15a020915a420815a820715ac20615b020515b420415b820315bc20215c020115c420015c81ff15cc1fe15d01fd15d41fc15d81fb15dc1fa15e01f915e41f815e81f715ec1f615f01f515f41f415f81f215fc1f116001f016041ef16081ee160c1ed16101ec16141eb16181ea161c1e916201e816241e716281e6162c1e516301e416341e316381e2163c1e116401e016441de16481dd164c1dc16501db16541da16581d9165c1d816601d716641d616681d5166c1d316701d216741d116781d0167c1cf16801ce16841cd16881cb168c1ca16901c916941c816981c7169c1c516a01c416a41c316a81c216ac1c116b01d326b41d026b81cd26bc1bd16c01bc16c41c526c81bb16cc1c836d01ba16d41c336e85b606f49b706f8db8071b1be5),
  (224, 0x8a454c08a054d089c54e089854f08945500890551088c55208885530884554087c555087855608745570870558086c559086855a086455b086055c085c55d085855e085455f0850560084c561084856208445630840564083c565083856608345670830568082c569082856a082456b082056c081c56d081856e081456f0810570080c57108085720804573080057407fc57507f857607f457707f057807ec57907e857a07e457b07e057c07dc57d07d857e07d457f07cc58007c858107c458207c058307bc58407b858507b458607b058707ac58807a858907a458a07a058b079c58c079858d079458e079058f078c59007885910784592077c593077859407745950770596076c59707685980764599076059a075c59b075859c075059d074c59e074859f07445a007405a1073c5a207385a307305a4072c5a507285a607245a707205a807185a907145aa07105ab070c5ac07085ad07509ae07449af07389b006f85b106f45b207189b306f05b40724db506ec5b60710dbb16dc1be26e01bf36e41c067235bf5),
  (222, 0x8a854d08a454e08a054f089c550089855108945520890553088c55408885550880556087c55708785580874559087055a086c55b086855c086455d086055e085c55f085856008545610850562084c563084856408445650840566083c56708385680834569083056a082c56b082856c082456d082056e081c56f081857008145710810572080c57308085740804575080057607fc57707f857807f457907f057a07ec57b07e857c07e457d07e057e07dc57f07d858007d058107cc58207c858307c458407c058507bc58607b858707b458807b058907ac58a07a858b07a458c07a058d079c58e079858f07945900790591078c59207885930780594077c595077859607745970770598076c599076859a076459b076059c075c59d075459e075059f074c5a007485a107445a207405a3073c5a407345a507305a6072c5a707285a807245a9071c5aa07185ab07145ac07105ad070c5ae07549af07489b0073c9b106fc5b206f85b3071c9b406f45b50728db606f05b70714dbc16e01bf26e41c036e81c16),
  (223, 0x14d08ac54e08a854f08a455008a0551089c552089855308945540890555088855608845570880558087c559087855a087455b087055c086c55d086855e086455f0860560085c561085856208545630850564084c565084856608445670840568083c569083856a083456b083056c082c56d082856e082456f0820570081c571081857208145730810574080c57508085760804577080057807fc57907f857a07f457b07f057c07ec57d07e857e07e457f07e058007dc58107d458207d058307cc58407c858507c458607c058707bc58807b858907b458a07b058b07ac58c07a858d07a458e07a058f079c590079859107945920790593078c59407845950780596077c59707785980774599077059a076c59b076859c076459d076059e075859f07545a007505a1074c5a207485a307445a407405a507385a607345a707305a8072c5a907285aa07205ab071c5ac07185ad07145ae07105af07589b0074c9b107409b207005b306fc5b407209b506f85b6072cdb706f45b80718dbd16e41c026e81c136ec1c26)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_27 : checkChunk 882 specs_27 = true := by decide +kernel

private def specs_28 : List (ℕ × ℕ) := [
  (223, 0x14e08b054f08ac55008a855108a455208a0553089c55408985550894556088c55708885580884559088055a087c55b087855c087455d087055e086c55f086856008645610860562085c563085856408545650850566084c56708485680844569084056a083c56b083856c083456d083056e082c56f082857008245710820572081c573081857408145750810576080c57708085780804579080057a07fc57b07f857c07f457d07f057e07ec57f07e858007e458107e058207d858307d458407d058507cc58607c858707c458807c058907bc58a07b858b07b458c07b058d07ac58e07a858f07a459007a0591079c592079859307945940790595078859607845970780598077c599077859a077459b077059c076c59d076859e076459f075c5a007585a107545a207505a3074c5a407485a507445a6073c5a707385a807345a907305aa072c5ab07245ac07205ad071c5ae07185af07145b007a4db10794db207449b307045b407005b507249b606fc5b70730db806f85b9071cdbe16e81c126ec1c236f01c36),
  (224, 0x8b854f08b455008b055108ac55208a855308a455408a0555089c55608985570890558088c559088855a088455b088055c087c55d087855e087455f0870560086c561086856208645630860564085c565085856608545670850568084c569084856a084456b084056c083c56d083856e083456f0830570082c571082857208245730820574081c575081857608145770810578080c579080857a080457b080057c07fc57d07f857e07f457f07f058007ec58107e858207e458307dc58407d858507d458607d058707cc58807c858907c458a07c058b07bc58c07b858d07b458e07b058f07ac59007a859107a459207a0593079c59407985950790596078c59707885980784599078059a077c59b077859c077459d077059e076c59f07685a007605a1075c5a207585a307545a407505a5074c5a607485a707405a8073c5a907385aa07345ab07305ac07285ad07245ae07205af071c5b0076c9b1075c9b207509b307489b407085b507045b607289b707005b80734db906fc5ba0720dbf16ec1c226f01c336f41c46),
  (224, 0x8bc55008b855108b455208b055308ac55408a855508a455608a0557089c5580894559089055a088c55b088855c088455d088055e087c55f087856008745610870562086c563086856408645650860566085c56708585680854569085056a084c56b084856c084456d084056e083c56f083857008345710830572082c573082857408245750820576081c57708185780814579081057a080c57b080857c080457d080057e07fc57f07f858007f458107f058207ec58307e858407e058507dc58607d858707d458807d058907cc58a07c858b07c458c07c058d07bc58e07b858f07b459007b059107ac59207a859307a459407a0595079c59607945970790598078c599078859a078459b078059c077c59d077859e077459f07705a0076c5a107645a207605a3075c5a407585a507545a607505a7074c5a807445a907405aa073c5ab07385ac07345ad072c5ae07285af07245b007205b107709b207609b307549b4074c9b5070c5b607085b7072c9b807045b90738dba07005bb0724dc016f01c326f41c436f81c56),
  (225, 0x15008c055108bc55208b855308b455408b055508ac55608a855708a4558089c559089855a089455b089055c088c55d088855e088455f0880560087c561087856208745630870564086c565086856608645670860568085c569085856a085456b085056c084c56d084856e084456f0840570083c571083857208345730830574082c575082857608245770820578081c579081857a081457b081057c080c57d080857e080457f080058007fc58107f858207f458307f058407e858507e458607e058707dc58807d858907d458a07d058b07cc58c07c858d07c458e07c058f07bc59007b859107b459207b059307ac59407a859507a459607a059707985980794599079059a078c59b078859c078459d078059e077c59f07785a007745a107705a207685a307645a407605a5075c5a607585a707545a807505a907485aa07445ab07405ac073c5ad07385ae07305af072c5b007285b107245b207749b307649b407589b507509b607105b7070c5b807309b907085ba073cdbb07045bc0728dc116f41c426f81c536fc1c66),
  (225, 0x15108c455208c055308bc55408b855508b455608b055708ac55808a855908a055a089c55b089855c089455d089055e088c55f088856008845610880562087c563087856408745650870566086c56708685680864569086056a085c56b085856c085456d085056e084c56f084857008445710840572083c573083857408345750830576082c57708285780824579082057a081c57b081857c081457d081057e080c57f08085800804581080058207fc58307f858407f458507ec58607e858707e458807e058907dc58a07d858b07d458c07d058d07cc58e07c858f07c459007c059107bc59207b859307b459407b059507ac59607a859707a4598079c599079859a079459b079059c078c59d078859e078459f07805a0077c5a107785a207745a3076c5a407685a507645a607605a7075c5a807585a907545aa074c5ab07485ac07445ad07405ae07b89af07345b007305b1072c5b207285b307789b407689b5075c9b607549b707145b807105b907349ba070c5bb0740dbc07085bd072cdc216f81c526fc1c637001c76)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_28 : checkChunk 892 specs_28 = true := by decide +kernel

private def specs_29 : List (ℕ × ℕ) := [
  (226, 0x8cc55208c855308c455408c055508bc55608b855708b455808b055908ac55a08a455b08a055c089c55d089855e089455f0890560088c561088856208845630880564087c565087856608745670870568086c569086856a086456b086056c085c56d085856e085456f0850570084c571084857208445730840574083c575083857608345770830578082c579082857a082457b082057c081c57d081857e081457f0810580080c58108085820804583080058407fc58507f858607f058707ec58807e858907e458a07e058b07dc58c07d858d07d458e07d058f07cc59007c859107c459207c059307bc59407b859507b459607b059707ac59807a859907a059a079c59b079859c079459d079059e078c59f07885a007845a107805a2077c5a307785a407705a5076c5a607685a707645a807605a9075c5aa07585ab07505ac074c5ad07485ae07445af073c5b007385b107345b207305b3072c5b4077c9b5076c9b607609b707589b807185b907145ba07389bb07105bc0744dbd070c5be0730dc316fc1c627001c737041c86),
  (226, 0x8d055308cc55408c855508c455608c055708bc55808b855908b455a08b055b08a855c08a455d08a055e089c55f089856008945610890562088c563088856408845650880566087c56708785680874569087056a086c56b086856c086456d086056e085c56f085857008545710850572084c573084857408445750840576083c57708385780834579083057a082c57b082857c082457d082057e081c57f081858008145810810582080c58308085840804585080058607fc58707f458807f058907ec58a07e858b07e458c07e058d07dc58e07d858f07d459007d059107cc59207c859307c459407c059507bc59607b859707b459807b059907ac59a07a459b07a059c079c59d079859e079459f07905a0078c5a107885a207845a307805a4077c5a507745a607705a7076c5a807685a907645aa07605ab07585ac07545ad07505ae074c5af07485b007405b1073c5b207385b307345b407305b507809b607709b707649b8075c9b9071c5ba07185bb073c9bc07145bd0748dbe07105bf0734dc417001c727041c837081c96),
  (227, 0x15308d455408d055508cc55608c855708c455808c055908bc55a08b855b08b055c08ac55d08a855e08a455f08a0560089c561089856208945630890564088c565088856608845670880568087c569087856a087456b087056c086c56d086856e086456f0860570085c571085857208545730850574084c575084857608445770840578083c579083857a083457b083057c082c57d082857e082457f0820580081c581081858208145830810584080c58508085860804587080058807f858907f458a07f058b07ec58c07e858d07e458e07e058f07dc59007d859107d459207d059307cc59407c859507c459607c059707bc59807b859907b459a07b059b07a859c07a459d07a059e079c59f07985a007945a107905a2078c5a307885a407845a507805a607785a707745a807705a9076c5aa07685ab07645ac075c5ad07585ae07545af07505b0074c5b107445b207405b3073c5b407385b507345b607849b707749b807689b907609ba07205bb071c5bc07409bd07185be074cdbf07145c00738dc517041c827081c9370c1ca6),
  (227, 0x15408d855508d455608d055708cc55808c855908c455a08c055b08bc55c08b455d08b055e08ac55f08a856008a456108a0562089c563089856408945650890566088c56708885680884569088056a087c56b087856c087456d087056e086c56f086857008645710860572085c573085857408545750850576084c57708485780844579084057a083c57b083857c083457d083057e082c57f082858008245810820582081c583081858408145850810586080c5870808588080458907fc58a07f858b07f458c07f058d07ec58e07e858f07e459007e059107dc59207d859307d459407d059507cc59607c859707c459807c059907bc59a07b859b07b459c07ac59d07a859e07a459f07a05a0079c5a107985a207945a307905a4078c5a507885a607805a7077c5a807785a907745aa07705ab076c5ac07685ad07605ae075c5af07585b007545b107505b207485b307445b407405b5073c5b607385b707849b807789b9076c9ba07649bb07245bc07205bd07449be071c5bf0750dc007185c1073cdc617081c9270c1ca37101cb6),
  (228, 0x8e055508dc55608d855708d455808d055908cc55a08c855b08c455c08c055d08b855e08b455f08b056008ac56108a856208a456308a0564089c565089856608945670890568088c569088856a088456b088056c087c56d087856e087456f0870570086c571086857208645730860574085c575085857608545770850578084c579084857a084457b084057c083c57d083857e083457f0830580082c581082858208245830820584081c585081858608145870810588080c589080858a080058b07fc58c07f858d07f458e07f058f07ec59007e859107e459207e059307dc59407d859507d459607d059707cc59807c859907c459a07c059b07bc59c07b859d07b059e07ac59f07a85a007a45a107a05a2079c5a307985a407945a507905a6078c5a707845a807805a9077c5aa07785ab07745ac07705ad076c5ae07645af07605b0075c5b107585b207545b3074c5b407485b507445b607405b7073c5b807889b9077c9ba07709bb07689bc07285bd07245be07489bf07205c00754dc1071c5c20740dc7170c1ca27101cb37141cc6)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_29 : checkChunk 902 specs_29 = true := by decide +kernel

private def specs_30 : List (ℕ × ℕ) := [
  (228, 0x8e455608e055708dc55808d855908d455a08d055b08cc55c08c855d08c455e08bc55f08b856008b456108b056208ac56308a856408a456508a0566089c56708985680894569089056a088c56b088856c088456d088056e087c56f087857008745710870572086c573086857408645750860576085c57708585780854579085057a084c57b084857c084457d084057e083c57f083858008345810830582082c583082858408245850820586081c58708185880814589081058a080858b080458c080058d07fc58e07f858f07f459007f059107ec59207e859307e459407e059507dc59607d859707d459807d059907cc59a07c859b07c459c07c059d07bc59e07b459f07b05a007ac5a107a85a207a45a307a05a4079c5a507985a607945a707905a807885a907845aa07805ab077c5ac07785ad07745ae07705af07685b007645b107605b2075c5b307585b407505b5074c5b607485b707445b807405b9078c9ba07809bb07749bc076c9bd072c5be07285bf074c9c007245c10758dc207205c30744dc817101cb27141cc37181cd6),
  (231, 0x15608e855708e455808e055908dc55a08d855b08d455c08d055d08cc55e08c455f08c056008bc56108b856208b456308b056408ac56508a856608a456708a0568089c569089856a089456b089056c088c56d088856e088456f0880570087c571087857208745730870574086c575086857608645770860578085c579085857a085457b085057c084c57d084857e084457f0840580083c581083858208345830830584082c585082858608245870820588081c589081858a081458b080c58c080858d080458e080058f07fc59007f859107f459207f059307ec59407e859507e459607e059707dc59807d859907d459a07d059b07cc59c07c859d07c459e07bc59f07b85a007b45a107b05a207ac5a307a85a407a45a507a05a6079c5a707985a807945a9078c5aa07885ab07845ac07805ad077c5ae07785af07745b0076c5b107685b207645b307605b4075c5b507545b607505b7074c5b807485b907445ba07909bb07849bc07789bd07709be07d51cc16fc1cb17001d427041ca17081d027ad9c307245c40748dc917141cc27181cd371c1ce6),
  (231, 0x15708ec55808e855908e455a08e055b08dc55c08d855d08d455e08d055f08c856008c456108c056208bc56308b856408b456508b056608ac56708a856808a456908a056a089c56b089856c089456d089056e088c56f088857008845710880572087c573087857408745750870576086c57708685780864579086057a085c57b085857c085457d085057e084c57f084858008445810840582083c583083858408345850830586082c58708285880824589082058a081c58b081858c081058d080c58e080858f0804590080059107fc59207f859307f459407f059507ec59607e859707e459807e059907dc59a07d859b07d459c07d059d07cc59e07c859f07c05a007bc5a107b85a207b45a307b05a407ac5a507a85a607a45a707a05a8079c5a907985aa07905ab078c5ac07885ad07845ae07805af077c5b007785b107705b2076c5b307685b407645b507605b607585b707545b807505b9074c5ba07485bb07949bc07889bd077c9be07b0dbf07a0dcd17001cc17041d527081cb170c1d127955c407285c5074cdca17181cd271c1ce37201cf6),
  (233, 0x23d156023c156423b156823a156c239157023815742371578236157c235158023315842321588231158c230159022f159422e159822d159c22c15a022b15a422a15a822915ac22815b022715b422615b822515bc22415c022315c422215c822115cc22015d021f15d421e15d821d15dc21c15e021b15e421a15e821915ec21815f021715f421615f821515fc214160021316042121608211160c210161020f161420e161820d161c20c162020b162420a1628209162c208163020716342051638204163c203164020216442011648200164c1ff16501fe16541fd16581fc165c1fb16601fa16641f916681f8166c1f716701f616741f516781f4167c1f316801f116841f016881ef168c1ee16901ed16941ec16981eb169c1ea16a01e916a41e816a81e716ac1e516b01e416b41e316b81e216bc1e116c01e016c41df16c81dd16cc1dc16d01db16d41da16d81d916dc1d716e01d616e41d516e81d416ec1d316f01e626f41d017d4dbe07809bf07b4dc007a4dce17041cd17081d6270c1cc17101d227995c5072c5c60750dcb171c1ce27201cf37241d06),
  (231, 0x23e156423d156823c156c23b157023a15742391578238157c237158023615842341588233158c23215902311594230159822f159c22e15a022d15a422c15a822b15ac22a15b022915b422815b822715bc22615c022515c422415c822315cc22215d022115d422015d821f15dc21e15e021d15e421c15e821b15ec21a15f021915f421815f821715fc216160021516042141608213160c21216102111614210161820f161c20e162020d162420c162820b162c20a163020916342081638206163c205164020416442031648202164c201165020016541ff16581fe165c1fd16601fc16641fb16681fa166c1f916701f816741f716781f6167c1f516801f416841f216881f1168c1f016901ef16941ee16981ed169c1ec16a01eb16a41ea16a81e916ac1e816b01e616b41e516b81e416bc1e316c01e216c41e116c81e016cc1de16d01dd16d41dc16d81db16dc1da16e01d816e41d716e81d616ec1d516f01d416f41e726f81d116fc1e127001ed37041ea373c5c207385c3075c9c407345c5074c9c607305c70754dcc17201cf27241d037281d16)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_30 : checkChunk 912 specs_30 = true := by decide +kernel

private def specs_31 : List (ℕ × ℕ) := [
  (231, 0x15908fc55a08f855b08f455c08f055d08ec55e08e855f08e456008e056108dc56208d456308d056408cc56508c856608c456708c056808bc56908b856a08b456b08b056c08ac56d08a856e08a456f08a0570089c571089857208945730890574088c575088857608845770880578087c579087857a087457b087057c086c57d086857e086457f0860580085c581085858208545830850584084c585084858608445870840588083c589083858a083458b083058c082c58d082858e082458f081c590081859108145920810593080c59408085950804596080059707fc59807f859907f459a07f059b07ec59c07e859d07e459e07e059f07dc5a007d85a107d45a207cc5a307c85a407c45a507c05a607bc5a707b85a807b45a907b05aa07ac5ab07a85ac07a45ad079c5ae07985af07945b007905b1078c5b207885b307845b4077c5b507785b607745b707705b8076c5b907645ba07605bb075c5bc07585bd07b09be07a09bf07485c007889c107b8dc207749c3073c5c407609c507385c607509c707345c80758dcd17241d027281d1372c1d26),
  (231, 0x15a090055b08fc55c08f855d08f455e08f055f08ec56008e856108e456208dc56308d856408d456508d056608cc56708c856808c456908c056a08bc56b08b856c08b456d08b056e08ac56f08a857008a457108a0572089c573089857408945750890576088c57708885780884579088057a087c57b087857c087457d087057e086c57f086858008645810860582085c583085858408545850850586084c58708485880844589084058a083c58b083858c083458d083058e082c58f08285900820591081c592081859308145940810595080c59608085970804598080059907fc59a07f859b07f459c07f059d07ec59e07e859f07e45a007e05a107dc5a207d85a307d05a407cc5a507c85a607c45a707c05a807bc5a907b85aa07b45ab07b05ac07ac5ad07a85ae07a05af079c5b007985b107945b207905b3078c5b407885b507805b6077c5b707785b807745b907705ba07685bb07645bc07605bd075c5be07b49bf07a49c0074c5c1078c9c207809c307789c407405c507649c6073c5c707549c807385c9075cdce17281d1272c1d237301d36),
  (232, 0x90855b090455c090055d08fc55e08f855f08f456008f056108ec56208e856308e056408dc56508d856608d456708d056808cc56908c856a08c456b08c056c08bc56d08b856e08b456f08b057008ac57108a857208a457308a0574089c575089857608945770890578088c579088857a088457b088057c087c57d087857e087457f0870580086c581086858208645830860584085c585085858608545870850588084c589084858a084458b084058c083c58d083858e083458f0830590082c59108245920820593081c594081859508145960810597080c5980808599080459a080059b07fc59c07f859d07f459e07f059f07ec5a007e85a107e45a207e05a307dc5a407d45a507d05a607cc5a707c85a807c45a907c05aa07bc5ab07b85ac07b45ad07b05ae07ac5af07a45b007a05b1079c5b207985b307945b407905b5078c5b607845b707805b8077c5b907785ba07745bb076c5bc07685bd07645be07605bf07b89c007545c107505c207909c307849c4077c9c507445c607689c707405c807589c9073c5ca0760dcf172c1d227301d337341d46),
  (232, 0x90c55c090855d090455e090055f08fc56008f856108f456208f056308ec56408e456508e056608dc56708d856808d456908d056a08cc56b08c856c08c456d08c056e08bc56f08b857008b457108b057208ac57308a857408a457508a0576089c57708985780894579089057a088c57b088857c088457d088057e087c57f087858008745810870582086c583086858408645850860586085c58708585880854589085058a084c58b084858c084458d084058e083c58f08385900834591082c592082859308245940820595081c596081859708145980810599080c59a080859b080459c080059d07fc59e07f859f07f45a007f05a107ec5a207e85a307e45a407e05a507d85a607d45a707d05a807cc5a907c85aa07c45ab07c05ac07bc5ad07b85ae07b45af07b05b007a85b107a45b207a05b3079c5b407985b507945b607905b707885b807845b907805ba077c5bb07785bc07705bd076c5be07685bf07645c007bc9c107585c207545c307949c407889c507809c607485c7076c9c807445c9075c9ca07405cb0764dd017301d327341d437381d56),
  (234, 0x57024415742431578242157c2411580240158423f158823e158c23d159023c159423a1598239159c23815a023715a423615a823515ac23415b023315b423215b823115bc23015c022f15c422e15c822d15cc22c15d022b15d422a15d822915dc22815e022715e422615e822515ec22415f022315f422215f822115fc220160021f160421e160821d160c21c161021b161421a1618219161c218162021716242161628215162c214163021316342121638211163c210164020f164420e164820c164c20b165020a16542091658208165c207166020616642051668204166c203167020216742011678200167c1ff16801fe16841fd16881fc168c1fb16901fa16941f916981f7169c1f616a01f516a41f416a81f316ac1f216b01f116b41f016b81ef16bc1ee16c01ed16c41eb16c81ea16cc1e916d01e816d41e716d81e616dc1e516e01e316e41e216e81e116ec1e016f01df16f41dd16f81dc16fc1db17001da17041f027081d7170c1d617101d517d8dc5078c9c607849c7074c5c807709c907485ca07609cb07445cc0768dd117341d427381d5373c1d66)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_31 : checkChunk 922 specs_31 = true := by decide +kernel

private def specs_32 : List (ℕ × ℕ) := [
  (233, 0x15d091455e091055f090c56009085610904562090056308fc56408f856508f056608ec56708e856808e456908e056a08dc56b08d856c08d456d08d056e08cc56f08c857008c457108c057208bc57308b857408b457508b057608ac57708a857808a457908a057a089c57b089857c089457d089057e088c57f088858008845810880582087c583087858408745850870586086c58708685880864589086058a085c58b085858c085458d085058e084c58f084859008445910840592083c59308345940830595082c596082859708245980820599081c59a081859b081459c081059d080c59e080859f08045a008005a107fc5a207f85a307f45a407f05a507ec5a607e85a707e05a807dc5a907d85aa07d45ab07d05ac07cc5ad07c85ae07c45af07c05b007bc5b107b85b207b05b307ac5b407a85b507a45b607a05b7079c5b807985b907905ba078c5bb07885bc07845bd07805be07785bf07745c007705c1076c5c207c09c307605c4075c5c507585c607909c707889c807505c907749ca074c5cb07649cc07485cd076cdd217381d5273c1d637401d76),
  (234, 0x91c55e091855f09145600910561090c56209085630904564090056508fc56608f456708f056808ec56908e856a08e456b08e056c08dc56d08d856e08d456f08d057008cc57108c857208c457308c057408bc57508b857608b457708b057808ac57908a857a08a457b08a057c089c57d089857e089457f0890580088c581088858208845830880584087c585087858608745870870588086c589086858a086458b086058c085c58d085858e085458f0850590084c591084859208445930840594083859508345960830597082c5980828599082459a082059b081c59c081859d081459e081059f080c5a008085a108045a208005a307fc5a407f85a507f45a607f05a707e85a807e45a907e05aa07dc5ab07d85ac07d45ad07d05ae07cc5af07c85b007c45b107c05b207b85b307b45b407b05b507ac5b607a85b707a45b807a05b9079c5ba07945bb07905bc078c5bd07885be07845bf077c5c007785c107745c207705c307c49c407645c507605c6075c5c707949c8078c9c907545ca07789cb07505cc07689cd074c5ce0770dd3173c1d627401d737441d86),
  (234, 0x92055f091c560091856109145620910563090c56409085650904566090056708f856808f456908f056a08ec56b08e856c08e456d08e056e08dc56f08d857008d457108d057208cc57308c857408c457508c057608bc57708b857808b457908b057a08ac57b08a857c08a457d08a057e089c57f089858008945810890582088c583088858408845850880586087c58708785880874589087058a086c58b086858c086458d086058e085c58f085859008545910850592084c59308485940844595083c596083859708345980830599082c59a082859b082459c082059d081c59e081859f08145a008105a1080c5a208085a308045a408005a507fc5a607f85a707f45a807ec5a907e85aa07e45ab07e05ac07dc5ad07d85ae07d45af07d05b007cc5b107c85b207c45b307bc5b407b85b507b45b607b05b707ac5b807a85b907a45ba079c5bb07985bc07945bd07905be078c5bf07885c007805c1077c5c207785c307745c407c89c507685c607645c707605c807989c907909ca07585cb077c9cc07545cd076c9ce07505cf0774dd417401d727441d837481d96),
  (235, 0x15f09245600920561091c562091856309145640910565090c5660908567090456808fc56908f856a08f456b08f056c08ec56d08e856e08e456f08e057008dc57108d857208d457308d057408cc57508c857608c457708c057808bc57908b857a08b457b08b057c08ac57d08a857e08a457f08a0580089c581089858208945830890584088c585088858608845870880588087c589087858a087458b087058c086c58d086858e086458f0860590085c591085859208545930850594084c59508485960840597083c5980838599083459a083059b082c59c082859d082459e082059f081c5a008185a108145a208105a3080c5a408085a508045a608005a707fc5a807f85a907f05aa07ec5ab07e85ac07e45ad07e05ae07dc5af07d85b007d45b107d05b207cc5b307c85b407c05b507bc5b607b85b707b45b807b05b907ac5ba07a85bb07a05bc079c5bd07985be07945bf07905c008109c107845c207805c3077c5c407785c507cc9c6076c5c707685c807645c9079c9ca07949cb075c5cc07809cd07585ce07709cf07545d00778dd517441d827481d9374c1da6),
  (235, 0x160092856109245620920563091c564091856509145660910567090c5680904569090056a08fc56b08f856c08f456d08f056e08ec56f08e857008e457108e057208dc57308d857408d457508d057608cc57708c857808c457908c057a08bc57b08b857c08b457d08b057e08ac57f08a858008a458108a0582089c583089858408945850890586088c58708885880884589088058a087c58b087858c087458d087058e086c58f086859008645910860592085c593085859408545950850596084c59708445980840599083c59a083859b083459c083059d082c59e082859f08245a008205a1081c5a208185a308145a408105a5080c5a608085a708045a808005a907fc5aa07f45ab07f05ac07ec5ad07e85ae07e45af07e05b007dc5b107d85b207d45b307d05b407cc5b507c45b607c05b707bc5b807b85b907b45ba07b05bb07ac5bc07a45bd07a05be079c5bf07985c007945c1078c5c207885c307845c407805c5077c5c607d09c707705c8076c5c907685ca07a09cb07989cc07605cd07849ce075c5cf07749d007585d1077cdd617481d9274c1da37501db6)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_32 : checkChunk 932 specs_32 = true := by decide +kernel

private def specs_33 : List (ℕ × ℕ) := [
  (236, 0x930561092c562092856309245640920565091c566091856709145680910569090856a090456b090056c08fc56d08f856e08f456f08f057008ec57108e857208e457308e057408dc57508d857608d457708d057808cc57908c857a08c457b08c057c08bc57d08b857e08b457f08b058008ac58108a858208a458308a0584089c585089858608945870890588088c589088858a088458b088058c087c58d087858e087458f0870590086c591086859208645930860594085c59508585960854597084c5980848599084459a084059b083c59c083859d083459e083059f082c5a008285a108245a208205a3081c5a408185a508145a608105a7080c5a808085a908045aa08005ab07f85ac07f45ad07f05ae07ec5af07e85b007e45b107e05b207dc5b307d85b407d45b507d05b607c85b707c45b807c05b907bc5ba07b85bb07b45bc07b05bd07a85be07a45bf07a05c0079c5c107985c207905c3078c5c407885c507845c607805c707d49c807745c907705ca076c5cb07a49cc079c9cd07645ce07889cf07605d007789d1075c5d20780dd7174c1da27501db37541dc6),
  (237, 0x24d158824c158c24b159024a15942491598248159c24715a024615a424515a824315ac24215b024115b424015b823f15bc23e15c023d15c423c15c823b15cc23a15d023915d423815d823715dc23615e023515e423415e823315ec23215f023115f423015f822f15fc22e160022d160422c160822b160c22a161022916142281618227161c226162022516242241628223162c22216302211634220163821f163c21e164021d164421c164821b164c21a165021916542181658217165c216166021416642131668212166c2111670210167420f167820e167c20d168020c168420b168820a168c209169020816942071698206169c20516a020416a420316a820216ac20116b01ff16b41fe16b81fd16bc1fc16c01fb16c41fa16c81f916cc1f816d01f716d41f616d81f516dc1f316e01f216e41f116e81f016ec1ef16f01ee16f41ed16f81eb16fc1ea17001e917041e817081e7170c1e517101e417141e317181e2171c1e117201df17241de17281dd172c1dc17301ea27341e827381da173c1e327401f347645d1077c9d207605d30784dd817501db27541dc37581dd6),
  (238, 0x58824e158c24d159024c159424b159824a159c24915a024815a424715a824615ac24415b024315b424215b824115bc24015c023f15c423e15c823d15cc23c15d023b15d423a15d823915dc23815e023715e423615e823515ec23415f023315f423215f823115fc230160022f160422e160822d160c22c161022b161422a1618229161c228162022716242261628225162c224163022316342221638221163c220164021f164421e164821d164c21c165021b165421a1658219165c218166021716642151668214166c213167021216742111678210167c20f168020e168420d168820c168c20b169020a16942091698208169c20716a020616a420516a820416ac20316b020216b420016b81ff16bc1fe16c01fd16c41fc16c81fb16cc1fa16d01f916d41f816d81f716dc1f616e01f416e41f316e81f216ec1f116f01f016f41ef16f81ee16fc1ec17001eb17041ea17081e9170c1e817101e617141e517181e4171c1e317201e217241e017281df172c1de17301dd17341eb27381e9273c1db17401e427441f447685d207809d307645d40788dd917541dc27581dd375c1de6),
  (238, 0x58c24f159024e159424d159824c159c24b15a024a15a424915a824815ac24615b024515b424415b824315bc24215c024115c424015c823f15cc23e15d023d15d423c15d823b15dc23a15e023915e423815e823715ec23615f023515f423415f823315fc23216002311604230160822f160c22e161022d161422c161822b161c22a162022916242281628227162c226163022516342241638223163c22216402211644220164821f164c21e165021d165421c165821b165c21a166021916642181668216166c215167021416742131678212167c2111680210168420f168820e168c20d169020c169420b169820a169c20916a020816a420716a820616ac20516b020416b420316b820116bc20016c01ff16c41fe16c81fd16cc1fc16d01fb16d41fa16d81f916dc1f816e01f716e41f516e81f416ec1f316f01f216f41f116f81f016fc1ef17001ed17041ec17081eb170c1ea17101e917141e717181e6171c1e517201e417241e317281e1172c1e017301df17341de17381ec273c1ea27401dc17441e527481f5476c5d307849d407685d5078cdda17581dd275c1de37601df6),
  (239, 0x2511590250159424f159824e159c24d15a024c15a424b15a824a15ac24915b024715b424615b824515bc24415c024315c424215c824115cc24015d023f15d423e15d823d15dc23c15e023b15e423a15e823915ec23815f023715f423615f823515fc234160023316042321608231160c230161022f161422e161822d161c22c162022b162422a1628229162c228163022716342261638225163c224164022316442221648221164c220165021f165421e165821d165c21c166021b166421a1668219166c217167021616742151678214167c213168021216842111688210168c20f169020e169420d169820c169c20b16a020a16a420916a820816ac20716b020616b420516b820416bc20216c020116c420016c81ff16cc1fe16d01fd16d41fc16d81fb16dc1fa16e01f916e41f816e81f616ec1f516f01f416f41f316f81f216fc1f117001f017041ee17081ed170c1ec17101eb17141ea17181e8171c1e717201e617241e517281e4172c1e217301e117341e017381df173c1ed27401eb27441dd17481e6274c1f647705d407889d5076c5d60790ddb175c1de27601df37641e06)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_33 : checkChunk 942 specs_33 = true := by decide +kernel

private def specs_34 : List (ℕ × ℕ) := [
  (239, 0x25215942511598250159c24f15a024e15a424d15a824c15ac24b15b024a15b424815b824715bc24615c024515c424415c824315cc24215d024115d424015d823f15dc23e15e023d15e423c15e823b15ec23a15f023915f423815f823715fc236160023516042341608233160c23216102311614230161822f161c22e162022d162422c162822b162c22a163022916342281638227163c226164022516442241648223164c22216502211654220165821f165c21e166021d166421c166821b166c21a167021816742171678216167c215168021416842131688212168c2111690210169420f169820e169c20d16a020c16a420b16a820a16ac20916b020816b420716b820616bc20516c020316c420216c820116cc20016d01ff16d41fe16d81fd16dc1fc16e01fb16e41fa16e81f916ec1f716f01f616f41f516f81f416fc1f317001f217041f117081ef170c1ee17101ed17141ec17181eb171c1e917201e817241e717281e6172c1e517301e317341e217381e1173c1e017401ee27441ec27481de174c1e727501ee37745d5078c9d607705d70794ddc17601df27641e037681e16),
  (240, 0x5942531598252159c25115a025015a424f15a824e15ac24d15b024c15b424b15b824915bc24815c024715c424615c824515cc24415d024315d424215d824115dc24015e023f15e423e15e823d15ec23c15f023b15f423a15f823915fc238160023716042361608235160c234161023316142321618231161c230162022f162422e162822d162c22c163022b163422a1638229163c228164022716442261648225164c224165022316542221658221165c220166021f166421e166821d166c21c167021b16742191678218167c217168021616842151688214168c213169021216942111698210169c20f16a020e16a420d16a820c16ac20b16b020a16b420916b820816bc20716c020516c420416c820316cc20216d020116d420016d81ff16dc1fe16e01fd16e41fc16e81fb16ec1fa16f01f816f41f716f81f616fc1f517001f417041f317081f2170c1f017101ef17141ee17181ed171c1ec17201ea17241e917281e8172c1e717301ff27341e417381e3173c1e217401e117441ef27481ed274c1df17501e827541ef37785d607909d707745d80798ddd17641e027681e1376c1e26),
  (240, 0x598254159c25315a025215a425115a825015ac24f15b024e15b424d15b824c15bc24a15c024915c424815c824715cc24615d024515d424415d824315dc24215e024115e424015e823f15ec23e15f023d15f423c15f823b15fc23a160023916042381608237160c236161023516142341618233161c23216202311624230162822f162c22e163022d163422c163822b163c22a164022916442281648227164c226165022516542241658223165c22216602211664220166821f166c21e167021d167421b167821a167c219168021816842171688216168c215169021416942131698212169c21116a021016a420f16a820e16ac20d16b020c16b420b16b820a16bc20916c020816c420616c820516cc20416d020316d420216d820116dc20016e01ff16e41fe16e81fd16ec1fc16f01fb16f41f916f81f816fc1f717001f617041f517081f4170c1f317101f117141f017181ef171c1ee17201ed17241eb17281ea172c1e917301e8173420027381e5173c1e417401e317441e217481f0274c1ee27501e017541e927581f0377c5d707949d807785d9079cdde17681e1276c1e237701e36),
  (241, 0x256159c25515a025415a425315a825215ac25115b025015b424f15b824e15bc24c15c024b15c424a15c824915cc24815d024715d424615d824515dc24415e024315e424215e824115ec24015f023f15f423e15f823d15fc23c160023b160423a1608239160c238161023716142361618235161c234162023316242321628231162c230163022f163422e163822d163c22c164022b164422a1648229164c228165022716542261658225165c224166022316642221668221166c220167021f167421e167821c167c21b168021a16842191688218168c217169021616942151698214169c21316a021216a421116a821016ac20f16b020e16b420d16b820c16bc20b16c020a16c420916c820716cc20616d020516d420416d820316dc20216e020116e420016e81ff16ec1fe16f01fd16f41fc16f81fa16fc1f917001f817041f717081f6170c1f517101f417141f217181f1171c1f017201ef17241ee17281ec172c1eb17301ea17341e91738201273c1e617401e517441e417481e3174c1f127501ef27541e117581ea275c1f137805d807989d9077c5da07a0ddf176c1e227701e337741e46)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_34 : checkChunk 952 specs_34 = true := by decide +kernel

private def specs_35 : List (ℕ × ℕ) := [
  (241, 0x25715a025615a425515a825415ac25315b025215b425115b825015bc24f15c024d15c424c15c824b15cc24a15d024915d424815d824715dc24615e024515e424415e824315ec24215f024115f424015f823f15fc23e160023d160423c160823b160c23a161023916142381618237161c236162023516242341628233162c23216302311634230163822f163c22e164022d164422c164822b164c22a165022916542281658227165c226166022516642241668223166c22216702211674220167821f167c21d168021c168421b168821a168c219169021816942171698216169c21516a021416a421316a821216ac21116b021016b420f16b820e16bc20d16c020c16c420b16c820a16cc20816d020716d420616d820516dc20416e020316e420216e820116ec20016f01ff16f41fe16f81fc16fc1fb17001fa17041f917081f8170c1f717101f617141f517181f3171c1f217201f117241f017281ef172c1ed17301ec17341eb17381ea173c20227401e717441e617481e5174c1e417501f227541f027581e2175c1eb27601f237845d9079c9da07805db07a4de017701e327741e437781e56),
  (242, 0x5a025815a425715a825615ac25515b025415b425315b825215bc25115c025015c424e15c824d15cc24c15d024b15d424a15d824915dc24815e024715e424615e824515ec24415f024315f424215f824115fc240160023f160423e160823d160c23c161023b161423a1618239161c238162023716242361628235162c234163023316342321638231163c230164022f164422e164822d164c22c165022b165422a1658229165c228166022716642261668225166c224167022316742221678221167c220168021e168421d168821c168c21b169021a16942191698218169c21716a021616a421516a821416ac21316b021216b421116b821016bc20f16c020e16c420d16c820c16cc20b16d020916d420816d820716dc20616e020516e420416e820316ec20216f020116f420016f81ff16fc1fd17001fc17041fb17081fa170c1f917101f817141f717181f6171c1f417201f317241f217281f1172c1f017301ee17341ed17381ec173c1eb174020227441e817481e7174c1e617501e517541f327581f1275c1e317601ec27641f337885da07a09db07845dc07a8de117741e427781e5377c1e66),
  (242, 0x5a425915a825815ac25715b025615b425515b825415bc25315c025215c425115c824f15cc24e15d024d15d424c15d824b15dc24a15e024915e424815e824715ec24615f024515f424415f824315fc24216002411604240160823f160c23e161023d161423c161823b161c23a162023916242381628237162c236163023516342341638233163c23216402311644230164822f164c22e165022d165422c165822b165c22a166022916642281668227166c226167022516742241678223167c2221680221168421f168821e168c21d169021c169421b169821a169c21916a021816a421716a821616ac21516b021416b421316b821216bc21116c021016c420f16c820e16cc20d16d020c16d420a16d820916dc20816e020716e420616e820516ec20416f020316f420216f820116fc20017001fe17041fd17081fc170c1fb17101fa17141f917181f8171c1f717201f517241f417281f3172c1f217301f117341ef17381ee173c1ed17401ec174420327481e9174c1e817501e717541e617581f4275c1f227601e417641ed27681f4378c5db07a49dc07885dd07acde217781e5277c1e637801e76),
  (243, 0x25b15a825a15ac25915b025815b425715b825615bc25515c025415c425315c825115cc25015d024f15d424e15d824d15dc24c15e024b15e424a15e824915ec24815f024715f424615f824515fc244160024316042421608241160c240161023f161423e161823d161c23c162023b162423a1628239162c238163023716342361638235163c234164023316442321648231164c230165022f165422e165822d165c22c166022b166422a1668229166c228167022716742261678225167c224168022316842221688220168c21f169021e169421d169821c169c21b16a021a16a421916a821816ac21716b021616b421516b821416bc21316c021216c421116c821016cc20f16d020e16d420d16d820b16dc20a16e020916e420816e820716ec20616f020516f420416f820316fc202170020117041ff17081fe170c1fd17101fc17141fb17181fa171c1f917201f817241f617281f5172c1f417301f317341f217381f0173c1ef17401ee17441ed1748204274c1ea17501e917541e817581e7175c1f527601f327641e517681ee276c1f537905dc07a89dd078c5de07b0de3177c1e627801e737841e86)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_35 : checkChunk 960 specs_35 = true := by decide +kernel

private def specs_36 : List (ℕ × ℕ) := [
  (243, 0x25c15ac25b15b025a15b425915b825815bc25715c025615c425515c825415cc25215d025115d425015d824f15dc24e15e024d15e424c15e824b15ec24a15f024915f424815f824715fc246160024516042441608243160c24216102411614240161823f161c23e162023d162423c162823b162c23a163023916342381638237163c236164023516442341648233164c23216502311654230165822f165c22e166022d166422c166822b166c22a167022916742281678227167c226168022516842241688223168c2211690220169421f169821e169c21d16a021c16a421b16a821a16ac21916b021816b421716b821616bc21516c021416c421316c821216cc21116d021016d420f16d820e16dc20c16e020b16e420a16e820916ec20816f020716f420616f820516fc204170020317042021708200170c1ff17101fe17141fd17181fc171c1fb17201fa17241f817281f7172c1f617301f517341f417381f3173c1f117401f017441ef17481ee174c20527501eb17541ea17581e9175c1e817601f627641f427681e6176c1ef27701f637945dd07ac9de07905df07b4de417801e727841e837881e96),
  (245, 0x16b097456c097056d096c56e096856f09645700960571095c57209585730954574094c575094857609445770940578093c579093857a093457b093057c092c57d092857e092457f0920580091c581091858209145830910584090c58509085860904587090058808fc58908f858a08f458b08f058c08ec58d08e858e08e458f08e059008dc59108d859208d459308d059408cc59508c859608c459708c059808bc59908b859a08b459b08b059c08ac59d08a859e08a459f08a05a0089c5a108985a208945a3088c5a408885a508845a608805a7087c5a808785a908745aa08705ab086c5ac08685ad08645ae08605af085c5b008585b108545b208505b3084c5b408485b508445b608405b7083c5b808345b908305ba082c5bb08285bc08245bd08205be081c5bf08185c008145c108105c2080c5c308045c408005c507fc5c607f85c707f45c807f05c907ec5ca07e45cb07e05cc07dc5cd07d85ce07d45cf07d05d007c85d107c45d207c05d307bc5d408189d507b05d607ac5d707a85d807a45d907dc9da07d49db079c5dc07c09dd07dcde617781ec277c1e517801ee37945e107a09e207e69e9378c1ea6),
  (245, 0x16c097856d097456e097056f096c570096857109645720960573095c57409585750950576094c57709485780944579094057a093c57b093857c093457d093057e092c57f092858009245810920582091c583091858409145850910586090c58709085880904589090058a08fc58b08f858c08f458d08f058e08ec58f08e859008e459108e059208dc59308d859408d459508d059608cc59708c859808c459908c059a08bc59b08b859c08b459d08b059e08ac59f08a85a008a45a108a05a2089c5a308985a408905a5088c5a608885a708845a808805a9087c5aa08785ab08745ac08705ad086c5ae08685af08645b008605b1085c5b208585b308545b408505b5084c5b608485b708445b808405b908385ba08345bb08305bc082c5bd08285be08245bf08205c0081c5c108185c208145c308105c408085c508045c608005c707fc5c807f85c907f45ca07f05cb07e85cc07e45cd07e05ce07dc5cf07d85d007d45d107cc5d207c85d307c45d407c05d507b85d607b45d707b05d807ac5d907a85da07e09db07d89dc07a05dd07c49de07e0de7177c1ed27801e617841ef37985e207a49e307cddea37901eb6),
  (246, 0x98056d097c56e097856f09745700970571096c572096857309645740960575095857609545770950578094c579094857a094457b094057c093c57d093857e093457f0930580092c581092858209245830920584091c585091858609145870910588090c589090858a090458b090058c08fc58d08f858e08f458f08f059008ec59108e859208e459308e059408dc59508d859608d459708d059808cc59908c859a08c459b08c059c08bc59d08b859e08b459f08b05a008ac5a108a85a208a45a308a05a4089c5a508945a608905a7088c5a808885a908845aa08805ab087c5ac08785ad08745ae08705af086c5b008685b108645b208605b3085c5b408585b508545b608505b7084c5b808485b908445ba083c5bb08385bc08345bd08305be082c5bf08285c008245c108205c2081c5c308185c408145c5080c5c608085c708045c808005c907fc5ca07f85cb07f45cc07ec5cd07e85ce07e45cf07e05d007dc5d107d85d207d05d307cc5d407c85d507c45d607bc5d707b85d807b45d907b05da07ac5db07e49dc07dc9dd07a45de07c89df07e4de817801ee27841e717881f0379c5e307a89e407d1deb37941ec6)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_36 : checkChunk 968 specs_36 = true := by decide +kernel

private def specs_37 : List (ℕ × ℕ) := [
  (247, 0x26115b826015bc25f15c025e15c425d15c825c15cc25b15d025a15d425915d825715dc25615e025515e425415e825315ec25215f025115f425015f824f15fc24e160024d160424c160824b160c24a161024916142481618247161c246162024516242441628243162c24216302411634240163823f163c23e164023d164423c164823b164c23a165023916542381658237165c236166023516642341668233166c23216702311674230167822f167c22e168022d168422c168822b168c22a169022916942281698226169c22516a022416a422316a822216ac22116b022016b421f16b821e16bc21d16c021c16c421b16c821a16cc21916d021816d421716d821616dc21516e021416e421316e821116ec21016f020f16f420e16f820d16fc20c170020b170420a1708209170c208171020717142061718204171c203172020217242011728200172c1ff17301fe17341fc17381fb173c1fa17401f917441f817481f6174c1f517501f417541f317581f2175c1f017601ef17641ee17681ed176c1ec17701eb1820ddd07e09de07a85df07cc9e007e8de917841ef27881e8178c1f137a05e407ac9e507d5dec37981ed6),
  (248, 0x5b826215bc26115c026015c425f15c825e15cc25d15d025c15d425b15d825a15dc25815e025715e425615e825515ec25415f025315f425215f825115fc250160024f160424e160824d160c24c161024b161424a1618249161c248162024716242461628245162c244163024316342421638241163c240164023f164423e164823d164c23c165023b165423a1658239165c238166023716642361668235166c234167023316742321678231167c230168022f168422e168822d168c22c169022b169422a1698229169c22716a022616a422516a822416ac22316b022216b422116b822016bc21f16c021e16c421d16c821c16cc21b16d021a16d421916d821816dc21716e021616e421516e821416ec21216f021116f421016f820f16fc20e170020d170420c170820b170c20a171020917142081718207171c205172020417242031728202172c201173020017341ff17381fd173c1fc17401fb17441fa17481f9174c1f717501f617541f517581f4175c1f317601f117641f017681ef176c1ee17701ed17741ec1824dde07e49df07ac5e007d09e107ecdea17881f0278c1e917901f237a45e507b09e607d9ded379c1ee6),
  (250, 0x5bc26315c026215c426115c826015cc25f15d025e15d425d15d825c15dc25b15e025915e425815e825715ec25615f025515f425415f825315fc25216002511604250160824f160c24e161024d161424c161824b161c24a162024916242481628247162c246163024516342441638243163c24216402411644240164823f164c23e165023d165423c165823b165c23a166023916642381668237166c236167023516742341678233167c23216802311684230168822f168c22e169022d169422c169822b169c22a16a022816a422716a822616ac22516b022416b422316b822216bc22116c022016c421f16c821e16cc21d16d021c16d421b16d821a16dc21916e021816e421716e821616ec21516f021316f421216f821116fc210170020f170420e170820d170c20c171020b171420a1718209171c208172020617242051728204172c203173020217342011738200173c1fe17401fd17441fc17481fb174c1fa17501f817541f717581f6175c1f517601f417641f217681f1176c1f017701ef17741ee17781ed1828ddf07e89e007b05e107ac61257d49e207f0deb178c1f127901ea17941f337a85e607b49e707dddee37a01ef6),
  (250, 0x9945700990571098c572098857309845740980575097c57609785770974578096c579096857a096457b096057c095c57d095857e095457f0950580094c581094858209445830940584093c585093858609345870930588092c589092858a092458b092058c091c58d091858e091458f0910590090c59109085920904593090059408fc59508f859608f459708f059808ec59908e859a08e459b08e059c08dc59d08d859e08d459f08d05a008cc5a108c85a208c45a308c05a408bc5a508b85a608b45a708b05a808ac5a908a45aa08a05ab089c5ac08985ad08945ae08905af088c5b008885b108845b208805b3087c5b408785b508745b608705b7086c5b808685b908645ba08605bb085c5bc08585bd08505be084c5bf08485c008445c108405c2083c5c308385c408345c508305c6082c5c708285c808245c9081c5ca08185cb08145cc08105cd080c5ce08085cf08045d007fc5d107f85d207f45d307f05d407ec5d507e45d607e05d707dc5d807d85d907d45da07cc5db07c85dc07c45dd07c05de07bc5df07b861947801fb27841ed17881ec18251e307f4dec17901f227941eb17981f437ac5e707b89e807e1def37a41f06)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_37 : checkChunk 976 specs_37 = true := by decide +kernel

private def specs_38 : List (ℕ × ℕ) := [
  (249, 0x26615c426515c826415cc26315d026215d426115d826015dc25f15e025e15e425c15e825b15ec25a15f025915f425815f825715fc256160025516042541608253160c25216102511614250161824f161c24e162024d162424c162824b162c24a163024916342481638247163c246164024516442441648243164c24216502411654240165823f165c23e166023d166423c166823b166c23a167023916742381678237167c236168023516842341688233168c23216902311694230169822f169c22e16a022d16a422b16a822a16ac22916b022816b422716b822616bc22516c022416c422316c822216cc22116d022016d421f16d821e16dc21d16e021c16e421b16e821a16ec21916f021816f421716f821516fc214170021317042121708211170c210171020f171420e171820d171c20c172020b172420a1728208172c207173020617342051738204173c2031740202174420017481ff174c1fe17501fd17541fc17581fa175c1f917601f817641f717681f6176c1f417701f317741f217781f1177c1f017801ef17841fc27881ee178c1ed18291e407f8ded17941f327981ec179c1f537b05e807bc9e907e5df037a81f16),
  (250, 0x5c426715c826615cc26515d026415d426315d826215dc26115e026015e425f15e825d15ec25c15f025b15f425a15f825915fc258160025716042561608255160c254161025316142521618251161c250162024f162424e162824d162c24c163024b163424a1638249163c248164024716442461648245164c244165024316542421658241165c240166023f166423e166823d166c23c167023b167423a1678239167c238168023716842361688235168c234169023316942321698231169c23016a022f16a422e16a822c16ac22b16b022a16b422916b822816bc22716c022616c422516c822416cc22316d022216d422116d822016dc21f16e021e16e421d16e821c16ec21b16f021a16f421916f821816fc216170021517042141708213170c21217102111714210171820f171c20e172020d172420c172820a172c209173020817342071738206173c205174020417442031748201174c20017501ff17541fe17581fd175c1fb17601fa17641f917681f8176c1f717701f517741f417781f3177c1f217801f117841f017881fd278c1ef17901ee18515e507fcdee17981f4279c1ed17a01f637b45e907c09ea07e9df137ac1f26),
  (250, 0x5c826815cc26715d026615d426515d826415dc26315e026215e426115e826015ec25e15f025d15f425c15f825b15fc25a160025916042581608257160c256161025516142541618253161c25216202511624250162824f162c24e163024d163424c163824b163c24a164024916442481648247164c246165024516542441658243165c24216602411664240166823f166c23e167023d167423c167823b167c23a168023916842381688237168c236169023516942341698233169c23216a023116a423016a822f16ac22d16b022c16b422b16b822a16bc22916c022816c422716c822616cc22516d022416d422316d822216dc22116e022016e421f16e821e16ec21d16f021c16f421b16f821a16fc219170021717042161708215170c214171021317142121718211171c210172020f172420e172820d172c20b173020a17342091738208173c207174020617442051748204174c2021750201175420017581ff175c1fe17601fc17641fb17681fa176c1f917701f817741f617781f5177c1f417801f317841f217881f1178c20b37901f017941ef1808de60800def179c1f527a01ee17a41f737b85ea07c49eb07eddf237b01f36),
  (251, 0x26a15cc26915d026815d426715d826615dc26515e026415e426315e826215ec26115f025f15f425e15f825d15fc25c160025b160425a1608259160c258161025716142561618255161c254162025316242521628251162c250163024f163424e163824d163c24c164024b164424a1648249164c248165024716542461658245165c244166024316642421668241166c240167023f167423e167823d167c23c168023b168423a1688239168c238169023716942361698235169c23416a023316a423216a823116ac23016b022e16b422d16b822c16bc22b16c022a16c422916c822816cc22716d022616d422516d822416dc22316e022216e422116e822016ec21f16f021e16f421d16f821c16fc21b170021a17042181708217170c216171021517142141718213171c21217202111724210172820f172c20e173020c173420b173820a173c209174020817442071748206174c205175020317542021758201175c20017601ff17641fd17681fc176c1fb17701fa17741f917781f7177c1f617801f517841f417881f3178c1f2179020c37941f117981f0180cde70804df017a01f627a41ef17a81f837bc5eb07c89ec07f1df337b41f46)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_38 : checkChunk 984 specs_38 = true := by decide +kernel

private def specs_39 : List (ℕ × ℕ) := [
  (251, 0x26b15d026a15d426915d826815dc26715e026615e426515e826415ec26315f026115f426015f825f15fc25e160025d160425c160825b160c25a161025916142581618257161c256162025516242541628253162c25216302511634250163824f163c24e164024d164424c164824b164c24a165024916542481658247165c246166024516642441668243166c24216702411674240167823f167c23e168023d168423c168823b168c23a169023916942381698237169c23616a023516a423416a823316ac23216b023116b422f16b822e16bc22d16c022c16c422b16c822a16cc22916d022816d422716d822616dc22516e022416e422316e822216ec22116f022016f421f16f821e16fc21d170021c170421b1708219170c218171021717142161718215171c214172021317242121728211172c210173020f173420d173820c173c20b174020a17442091748208174c207175020617542041758203175c2021760201176420017681fe176c1fd17701fc17741fb1778215277c1f817801f717841f617881f5178c1f417901f3179420d37981f2179c1f11810de80808df117a41f727a81f017ac1f937c05ec07cc9ed07f5df437b81f56),
  (252, 0x5d026c15d426b15d826a15dc26915e026815e426715e826615ec26515f026415f426215f826115fc260160025f160425e160825d160c25c161025b161425a1618259161c258162025716242561628255162c254163025316342521638251163c250164024f164424e164824d164c24c165024b165424a1658249165c248166024716642461668245166c244167024316742421678241167c240168023f168423e168823d168c23c169023b169423a1698239169c23816a023716a423616a823516ac23416b023316b423216b823016bc22f16c022e16c422d16c822c16cc22b16d022a16d422916d822816dc22716e022616e422516e822416ec22316f022216f422116f822016fc21f170021e170421d170821c170c21a171021917142181718217171c216172021517242141728213172c21217302111734210173820e173c20d174020c174420b174820a174c209175020817542071758205175c204176020317642021768201176c1ff17701fe17741fd17781fc177c21627801f917841f817881f7178c1f617901f517941f4179820e379c1f317a01f21814de9080cdf217a81f827ac1f117b01fa37c45ed07d09ee07f9df537bc1f66),
  (252, 0x5d426d15d826c15dc26b15e026a15e426915e826815ec26715f026615f426515f826315fc26216002611604260160825f160c25e161025d161425c161825b161c25a162025916242581628257162c256163025516342541638253163c25216402511644250164824f164c24e165024d165424c165824b165c24a166024916642481668247166c246167024516742441678243167c24216802411684240168823f168c23e169023d169423c169823b169c23a16a023916a423816a823716ac23616b023516b423416b823316bc23116c023016c422f16c822e16cc22d16d022c16d422b16d822a16dc22916e022816e422716e822616ec22516f022416f422316f822216fc2211700220170421f170821e170c21c171021b171421a1718219171c218172021717242161728215172c214173021317342121738211173c20f174020e174420d174820c174c20b175020a17542091758208175c206176020517642041768203176c202177020017741ff17781fe177c1fd178021627841fa17881f9178c1f817901f717941f617981f5179c21c47a01f417a41f31818dea08311f317ac1f927b01f217b41fb37c85ee07d49ef07fddf637c01f76),
  (253, 0x26f15d826e15dc26d15e026c15e426b15e826a15ec26915f026815f426715f826615fc264160026316042621608261160c260161025f161425e161825d161c25c162025b162425a1628259162c258163025716342561638255163c254164025316442521648251164c250165024f165424e165824d165c24c166024b166424a1668249166c248167024716742461678245167c244168024316842421688241168c240169023f169423e169823d169c23c16a023b16a423a16a823916ac23816b023716b423616b823516bc23316c023216c423116c823016cc22f16d022e16d422d16d822c16dc22b16e022a16e422916e822816ec22716f022616f422516f822416fc223170022217042211708220170c21f171021d171421c171821b171c21a172021917242181728217172c216173021517342141738213173c2121740210174420f174820e174c20d175020c175420b175820a175c209176020717642061768205176c204177020317742011778200177c1ff17801fe178421727881fb178c1fa17901f917941f817981f7179c1f617a020f37a41f517a81f4181cdeb08351f417b01fa27b41f317b81fc37cc5ef07d89f00801df737c41f86)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_39 : checkChunk 992 specs_39 = true := by decide +kernel

private def specs_40 : List (ℕ × ℕ) := [
  (253, 0x27015dc26f15e026e15e426d15e826c15ec26b15f026a15f426915f826815fc266160026516042641608263160c26216102611614260161825f161c25e162025d162425c162825b162c25a163025916342581638257163c256164025516442541648253164c25216502511654250165824f165c24e166024d166424c166824b166c24a167024916742481678247167c246168024516842441688243168c24216902411694240169823f169c23e16a023d16a423c16a823b16ac23a16b023916b423816b823716bc23616c023416c423316c823216cc23116d023016d422f16d822e16dc22d16e022c16e422b16e822a16ec22916f022816f422716f822616fc225170022417042231708222170c2211710220171421e171821d171c21c172021b172421a1728219172c218173021717342161738215173c214174021317442111748210174c20f175020e175420d175820c175c20b176020917642081768207176c206177020517742041778202177c201178020017841ff1788218278c1fc17901fb17941fa17981f9179c1f817a01f717a421037a81f617ac1f51820dec08391f517b41fb27b81f417bc1fd37d05f007dc9f10805df837c81f96),
  (254, 0x5dc27115e027015e426f15e826e15ec26d15f026c15f426b15f826a15fc269160026716042661608265160c264161026316142621618261161c260162025f162425e162825d162c25c163025b163425a1638259163c258164025716442561648255164c254165025316542521658251165c250166024f166424e166824d166c24c167024b167424a1678249167c248168024716842461688245168c244169024316942421698241169c24016a023f16a423e16a823d16ac23c16b023b16b423a16b823916bc23816c023716c423516c823416cc23316d023216d423116d823016dc22f16e022e16e422d16e822c16ec22b16f022a16f422916f822816fc227170022617042251708224170c22317102221714221171821f171c21e172021d172421c172821b172c21a173021917342181738217173c216174021517442141748212174c2111750210175420f175820e175c20d176020c176420a1768209176c208177020717742061778205177c203178020217842011788200178c21927901fd17941fc17981fb179c1fa17a01f917a41f817a821137ac1f717b01f61824ded083d1f617b81fc27bc1f517c020757d45f107e09f20809df937cc1fa6),
  (254, 0x5e027215e427115e827015ec26f15f026e15f426d15f826c15fc26b160026a16042681608267160c266161026516142641618263161c26216202611624260162825f162c25e163025d163425c163825b163c25a164025916442581648257164c256165025516542541658253165c25216602511664250166824f166c24e167024d167424c167824b167c24a168024916842481688247168c246169024516942441698243169c24216a024116a424016a823f16ac23e16b023d16b423c16b823b16bc23a16c023916c423816c823616cc23516d023416d423316d823216dc23116e023016e422f16e822e16ec22d16f022c16f422b16f822a16fc229170022817042271708226170c225171022417142231718222171c220172021f172421e172821d172c21c173021b173421a1738219173c218174021717442161748215174c213175021217542111758210175c20f176020e176420d176820b176c20a177020917742081778207177c206178020417842031788202178c20117901ff17941fe17981fd179c1fc17a01fb17a41fa17a81f917ac21237b01f817b41f71828dee08411f717bc1fd27c01f617c420857d85f207e49f3080ddfa37d01fb6),
  (255, 0x27415e427315e827215ec27115f027015f426f15f826e15fc26d160026c160426b1608269160c268161026716142661618265161c264162026316242621628261162c260163025f163425e163825d163c25c164025b164425a1648259164c258165025716542561658255165c254166025316642521668251166c250167024f167424e167824d167c24c168024b168424a1688249168c248169024716942461698245169c24416a024316a424216a824116ac24016b023f16b423e16b823d16bc23c16c023b16c423a16c823916cc23716d023616d423516d823416dc23316e023216e423116e823016ec22f16f022e16f422d16f822c16fc22b170022a17042291708228170c227171022617142251718224171c22317202211724220172821f172c21e173021d173421c173821b173c21a174021917442181748217174c216175021417542131758212175c2111760210176420f176820e176c20c177020b177420a1778209177c208178020717842051788204178c2031790202179420017981ff179c1fe17a01fd17a41fc17a81fb17ac1fa17b021337b41f917b81f8182cdef08451f817c01fe27c41f717c820957dc5f307e89f40811dfb37d41fc6)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_40 : checkChunk 1000 specs_40 = true := by decide +kernel

private def specs_41 : List (ℕ × ℕ) := [
  (256, 0x9d457a09d057b09cc57c09c857d09c457e09c057f09bc58009b858109b458209ac58309a858409a458509a0586099c58709985880994589099058a098c58b098858c098458d098058e097c58f097859009745910970592096c593096859409645950960596095c59709585980954599095059a094c59b094859c094459d094059e093c59f09385a009345a109305a2092c5a309285a409245a509205a6091c5a709185a809145a909105aa090c5ab09085ac09045ad09005ae08fc5af08f85b008f45b108f05b208ec5b308e85b408e05b508dc5b608d85b708d45b808d05b908cc5ba08c85bb08c45bc08c05bd08bc5be08b85bf08b45c008b05c108ac5c208a85c308a45c408a05c5089c5c608985c708945c808905c908885ca08845cb08805cc087c5cd08785ce08745cf08705d0086c5d108685d208645d308605d4085c5d508545d608505d7084c5d808485d908445da08405db083c5dc08345dd08305de082c5df08285e008245e108205e208185e308145e408105e5080c5e608045e708005e807fc5e907f85ea07f45eb07f05ec07ec5ed0850dee07e85ef07e460c37c020128695f917c41ff27c81f817cc20a57e05f407ec9f50815dfc37d81fd6),
  (255, 0x17a09d857b09d457c09d057d09cc57e09c857f09c458009c058109bc58209b858309b058409ac58509a858609a458709a0588099c589099858a099458b099058c098c58d098858e098458f0980590097c591097859209745930970594096c595096859609645970960598095c599095859a095459b095059c094c59d094859e094459f09405a0093c5a109385a209345a309305a4092c5a509285a609245a709205a8091c5a909185aa09145ab09105ac090c5ad09085ae09045af09005b008fc5b108f85b208f45b308f05b408ec5b508e45b608e05b708dc5b808d85b908d45ba08d05bb08cc5bc08c85bd08c45be08c05bf08bc5c008b85c108b45c208b05c308ac5c408a85c508a45c608a05c7089c5c808985c908945ca088c5cb08885cc08845cd08805ce087c5cf08785d008745d108705d2086c5d308685d408645d508605d608585d708545d808505d9084c5da08485db08445dc08405dd08385de08345df08305e0082c5e108285e208245e3081c5e408185e508145e608105e708085e808045e908005ea07fc5eb07f85ec07f45ed07f05ee08209ef07ec5f007e860d37c420227c820027cc1f917d020b57e45f507f09f6083edfd37dc1fe6),
  (255, 0x17b09dc57c09d857d09d457e09d057f09cc58009c858109c458209c058309bc58409b458509b058609ac58709a858809a458909a058a099c58b099858c099458d099058e098c58f098859009845910980592097c593097859409745950970596096c59709685980964599096059a095c59b095859c095459d095059e094c59f09485a009445a109405a2093c5a309385a409345a509305a6092c5a709285a809245a909205aa091c5ab09185ac09145ad09105ae090c5af09085b009045b109005b208fc5b308f85b408f45b508f05b608e85b708e45b808e05b908dc5ba08d85bb08d45bc08d05bd08cc5be08c85bf08c45c008c05c108bc5c208b85c308b45c408b05c508ac5c608a85c708a45c808a05c9089c5ca08985cb08905cc088c5cd08885ce08845cf08805d0087c5d108785d208745d308705d4086c5d508685d608605d7085c5d808585d908545da08505db084c5dc08485dd08445de083c5df08385e008345e108305e2082c5e308285e408205e5081c5e608185e708145e8080c5e908085ea08045eb08005ec07fc5ed07f85ee07f45ef08249f007f05f107ec60e37c820327cc20127d01fa17d420c57e85f607f49f708261fe37e01ff6),
  (256, 0x9e457c09e057d09dc57e09d857f09d458009d058109cc58209c858309c458409c058509b858609b458709b058809ac58909a858a09a458b09a058c099c58d099858e099458f0990590098c591098859209845930980594097c595097859609745970970598096c599096859a096459b096059c095c59d095859e095459f09505a0094c5a109485a209445a309405a4093c5a509385a609345a709305a8092c5a909285aa09245ab09205ac091c5ad09185ae09145af09105b0090c5b109085b209045b309005b408fc5b508f85b608f05b708ec5b808e85b908e45ba08e05bb08dc5bc08d85bd08d45be08d05bf08cc5c008c85c108c45c208c05c308bc5c408b85c508b45c608b05c708ac5c808a85c908a45ca08a05cb089c5cc08945cd08905ce088c5cf08885d008845d108805d2087c5d308785d408745d508705d6086c5d708645d808605d9085c5da08585db08545dc08505dd084c5de08485df08405e0083c5e108385e208345e308305e408285e508245e608205e7081c5e808185e908105ea080c5eb08085ec08045ed08005ee07fc5ef07f85f008289f107f45f207f060f37cc20427d020227d41fb17d820d57ec5f707f89f8082a1ff37e42006)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_41 : checkChunk 1008 specs_41 = true := by decide +kernel

private def specs_42 : List (ℕ × ℕ) := [
  (256, 0x9e857d09e457e09e057f09dc58009d858109d458209d058309cc58409c858509c058609bc58709b858809b458909b058a09ac58b09a858c09a458d09a058e099c58f099859009945910990592098c593098859409845950980596097c59709785980974599097059a096c59b096859c096459d096059e095c59f09585a009545a109505a2094c5a309485a409445a509405a6093c5a709385a809345a909305aa092c5ab09285ac09245ad09205ae091c5af09185b009145b109105b2090c5b309085b409045b509005b608fc5b708f45b808f05b908ec5ba08e85bb08e45bc08e05bd08dc5be08d85bf08d45c008d05c108cc5c208c85c308c45c408c05c508bc5c608b85c708b45c808b05c908ac5ca08a85cb08a45cc089c5cd08985ce08945cf08905d0088c5d108885d208845d308805d4087c5d508785d608745d708705d808685d908645da08605db085c5dc08585dd08545de08505df084c5e008445e108405e2083c5e308385e408345e5082c5e608285e708245e808205e9081c5ea08145eb08105ec080c5ed08085ee08045ef08005f007fc5f1082c9f207f85f307f461037d020527d420327d81fc17dc20e57f05f807fc9f9082e20037e82016),
  (257, 0x17d09ec57e09e857f09e458009e058109dc58209d858309d458409d058509cc58609c458709c058809bc58909b858a09b458b09b058c09ac58d09a858e09a458f09a0590099c591099859209945930990594098c595098859609845970980598097c599097859a097459b097059c096c59d096859e096459f09605a0095c5a109585a209545a309505a4094c5a509485a609445a709405a8093c5a909385aa09345ab09305ac092c5ad09285ae09245af09205b0091c5b109185b209145b309105b4090c5b509085b609045b709005b808f85b908f45ba08f05bb08ec5bc08e85bd08e45be08e05bf08dc5c008d85c108d45c208d05c308cc5c408c85c508c45c608c05c708bc5c808b85c908b45ca08b05cb08ac5cc08a85cd08a05ce089c5cf08985d008945d108905d2088c5d308885d408845d508805d6087c5d708785d808745d9086c5da08685db08645dc08605dd085c5de08585df08545e008505e108485e208445e308405e4083c5e508385e608305e7082c5e808285e908245ea08205eb08185ec08145ed08105ee080c5ef08085f008045f108005f208309f307fc5f407f861137d420627d820427dc1fd17e020f57f45f908009fa083220137ec2026),
  (257, 0x17e09f057f09ec58009e858109e458209e058309dc58409d858509d458609d058709c858809c458909c058a09bc58b09b858c09b458d09b058e09ac58f09a859009a459109a0592099c593099859409945950990596098c59709885980984599098059a097c59b097859c097459d097059e096c59f09685a009645a109605a2095c5a309585a409545a509505a6094c5a709485a809445a909405aa093c5ab09385ac09345ad09305ae092c5af09285b009245b109205b2091c5b309185b409145b509105b6090c5b709085b809045b908fc5ba08f85bb08f45bc08f05bd08ec5be08e85bf08e45c008e05c108dc5c208d85c308d45c408d05c508cc5c608c85c708c45c808c05c908bc5ca08b85cb08b45cc08b05cd08ac5ce08a45cf08a05d0089c5d108985d208945d308905d4088c5d508885d608845d708805d8087c5d908785da08705db086c5dc08685dd08645de08605df085c5e008585e108545e2084c5e308485e408445e508405e6083c5e708345e808305e9082c5ea08285eb08245ec081c5ed08185ee08145ef08105f0080c5f108085f208045f308349f408005f507fc61237d820727dc20527e01fe17e421057f85fa08049fb083620237f02036),
  (258, 0x9f857f09f458009f058109ec58209e858309e458409e058509dc58609d858709d458809cc58909c858a09c458b09c058c09bc58d09b858e09b458f09b059009ac59109a859209a459309a0594099c595099859609945970990598098c599098859a098459b098059c097c59d097859e097459f09705a0096c5a109685a209645a309605a4095c5a509585a609545a709505a8094c5a909485aa09445ab09405ac093c5ad09385ae09345af09305b0092c5b109285b209245b309205b4091c5b509185b609145b709105b8090c5b909085ba09005bb08fc5bc08f85bd08f45be08f05bf08ec5c008e85c108e45c208e05c308dc5c408d85c508d45c608d05c708cc5c808c85c908c45ca08c05cb08bc5cc08b85cd08b45ce08b05cf08a85d008a45d108a05d2089c5d308985d408945d508905d6088c5d708885d808845d908805da087c5db08745dc08705dd086c5de08685df08645e008605e1085c5e208585e308505e4084c5e508485e608445e708405e808385e908345ea08305eb082c5ec08285ed08205ee081c5ef08185f008145f108105f2080c5f308085f408389f508045f6080061337dc20827e020627e41ff17e821157fc5fb08089fc083a20337f42046)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_42 : checkChunk 1016 specs_42 = true := by decide +kernel

private def specs_43 : List (ℕ × ℕ) := [
  (258, 0x9fc58009f858109f458209f058309ec58409e858509e458609e058709dc58809d458909d058a09cc58b09c858c09c458d09c058e09bc58f09b859009b459109b059209ac59309a859409a459509a0596099c59709985980994599099059a098c59b098859c098459d098059e097c59f09785a009745a109705a2096c5a309685a409645a509605a6095c5a709585a809545a909505aa094c5ab09485ac09445ad09405ae093c5af09385b009345b109305b2092c5b309285b409245b509205b6091c5b709185b809145b909105ba090c5bb09045bc09005bd08fc5be08f85bf08f45c008f05c108ec5c208e85c308e45c408e05c508dc5c608d85c708d45c808d05c908cc5ca08c85cb08c45cc08c05cd08bc5ce08b85cf08b45d008ac5d108a85d208a45d308a05d4089c5d508985d608945d708905d8088c5d908885da08845db08805dc08785dd08745de08705df086c5e008685e108645e208605e3085c5e408545e508505e6084c5e708485e808445e9083c5ea08385eb08345ec08305ed082c5ee08245ef08205f0081c5f108185f208145f308105f4080c5f5083c9f608085f7080461d47e020927e420727e820017ec21258005fc080c9fd083e20437f82056),
  (259, 0x1800a0058109fc58209f858309f458409f058509ec58609e858709e458809e058909d858a09d458b09d058c09cc58d09c858e09c458f09c059009bc59109b859209b459309b059409ac59509a859609a459709a0598099c599099859a099459b099059c098c59d098859e098459f09805a0097c5a109785a209745a309705a4096c5a509685a609645a709605a8095c5a909585aa09545ab09505ac094c5ad09485ae09445af09405b0093c5b109385b209345b309305b4092c5b509285b609245b709205b8091c5b909185ba09145bb09105bc09085bd09045be09005bf08fc5c008f85c108f45c208f05c308ec5c408e85c508e45c608e05c708dc5c808d85c908d45ca08d05cb08cc5cc08c85cd08c45ce08c05cf08bc5d008b85d108b05d208ac5d308a85d408a45d508a05d6089c5d708985d808945d908905da088c5db08885dc08845dd087c5de08785df08745e008705e1086c5e208685e308645e408605e508585e608545e708505e8084c5e908485ea08405eb083c5ec08385ed08345ee08305ef08285f008245f108205f2081c5f308185f408145f508105f608409f7080c5f8080861e47e420a27e820827ec20117f021358045fd08109fe084220537fc2066),
  (260, 0x6042811608280160c27f161027e161427d161827c161c27b162027a16242791628277162c276163027516342741638273163c27216402711644270164826f164c26e165026d165426c165826b165c26a166026916642681668267166c266167026516742641678263167c26216802611684260168825f168c25e169025d169425c169825b169c25a16a025916a425816a825716ac25616b025516b425416b825316bc25216c025116c425016c824f16cc24e16d024d16d424c16d824b16dc24a16e024916e424816e824716ec24616f024416f424316f824216fc2411700240170423f170823e170c23d171023c171423b171823a171c239172023817242371728236172c235173023417342331738232173c2311740230174422f174822d174c22c175022b175422a1758229175c228176022717642261768225176c224177022317742221778220177c21f178021e178421d178821c178c21b179021a17942191798217179c21617a021517a421417a821317ac21117b021017b420f17b820e17bc20d17c020b17c420a17c820917cc20817d020717d420617d820517dc21127e020417e4203187d1fa082c9fb08249fc08085fd085160217f820527fc208484e60638002076),
  (261, 0x2831608282160c2811610280161427f161827e161c27d162027c162427b162827a162c278163027716342761638275163c274164027316442721648271164c270165026f165426e165826d165c26c166026b166426a1668269166c268167026716742661678265167c264168026316842621688261168c260169025f169425e169825d169c25c16a025b16a425a16a825916ac25816b025716b425616b825516bc25416c025316c425216c825116cc25016d024f16d424e16d824d16dc24c16e024b16e424a16e824916ec24816f024716f424516f824416fc243170024217042411708240170c23f171023e171423d171823c171c23b172023a17242391728238172c237173023617342351738234173c233174023217442311748230174c22e175022d175422c175822b175c22a176022917642281768227176c226177022517742241778223177c2211780220178421f178821e178c21d179021c179421b179821a179c21817a021717a421617a821517ac21417b021217b421117b821017bc20f17c022b27c420c17c820b17cc20a17d020917d420817d820717dc20617e021227e420517e820418a55fb08309fc08289fd080c5fe085560317fc2062800209485260738042086)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_43 : checkChunk 1024 specs_43 = true := by decide +kernel

private def specs_44 : List (ℕ × ℕ) := [
  (260, 0xa105830a0c5840a085850a045860a0058709fc58809f858909f458a09f058b09ec58c09e458d09e058e09dc58f09d859009d459109d059209cc59309c859409c459509c059609bc59709b859809b459909b059a09ac59b09a859c09a459d09a059e099c59f09985a009945a109905a2098c5a309885a409845a509805a6097c5a709785a809745a909705aa096c5ab09685ac09645ad09605ae095c5af09585b009545b109505b2094c5b309485b409445b509405b6093c5b709385b809345b909305ba092c5bb09285bc09245bd09205be09185bf09145c009105c1090c5c209085c309045c409005c508fc5c608f85c708f45c808f05c908ec5ca08e85cb08e45cc08e05cd08dc5ce08d85cf08d45d008d05d108cc5d208c85d308c45d408bc5d508b85d608b45d708b05d808ac5d908a85da08a45db08a05dc089c5dd08985de08945df08905e008885e108845e208805e3087c5e408785e508745e608705e7086c5e808645e908605ea085c5eb08585ec08545ed084c5ee08485ef08445f008405f108b09f208345f308305f4082c5f508285f608245f708205f8081c5f9084c9fa08185fb08145fc08349fd082c9fe08105ff087de041800207280420a485660838082096),
  (262, 0x60c285161028416142831618282161c2811620280162427f162827e162c27d163027b163427a1638279163c278164027716442761648275164c274165027316542721658271165c270166026f166426e166826d166c26c167026b167426a1678269167c268168026716842661688265168c264169026316942621698261169c26016a025f16a425e16a825d16ac25c16b025b16b425a16b825916bc25816c025716c425616c825516cc25416d025316d425216d825116dc25016e024f16e424e16e824d16ec24c16f024b16f424a16f824916fc247170024617042451708244170c243171024217142411718240171c23f172023e172423d172823c172c23b173023a17342391738238173c237174023617442351748234174c23317502321754230175822f175c22e176022d176422c176822b176c22a177022917742281778227177c226178022517842231788222178c2211790220179421f179821e179c21d17a021b17a421a17a821917ac21817b021717b421617b821417bc21317c021217c421117c822c27cc20e17d020d17d420c17d820b17dc20a17e020917e420817e821427ec236581c5fc08185fd08389fe08309ff0814600086da051804208280820b485a609380c20a6),
  (262, 0x61028616142851618284161c283162028216242811628280162c27f163027e163427c163827b163c27a164027916442781648277164c276165027516542741658273165c27216602711664270166826f166c26e167026d167426c167826b167c26a168026916842681688267168c266169026516942641698263169c26216a026116a426016a825f16ac25e16b025d16b425c16b825b16bc25a16c025916c425816c825716cc25616d025516d425416d825316dc25216e025116e425016e824f16ec24e16f024d16f424c16f824b16fc24a170024817042471708246170c245171024417142431718242171c2411720240172423f172823e172c23d173023c173423b173823a173c239174023817442371748236174c235175023417542321758231175c230176022f176422e176822d176c22c177022b177422a1778229177c228178022717842261788224178c223179022217942211798220179c21f17a021e17a421c17a821b17ac21a17b021917b421817b821717bc21517c021417c421317c821217cc22d27d020f17d420e17d820d17dc20c17e020b17e420a17e820917ec21527f021f38205fd081c5fe083c9ff0834a0008186010871a061808209280c20c4866a0a381020b6),
  (263, 0x28816142871618286161c285162028416242831628282162c2811630280163427f163827d163c27c164027b164427a1648279164c278165027716542761658275165c274166027316642721668271166c270167026f167426e167826d167c26c168026b168426a1688269168c268169026716942661698265169c26416a026316a426216a826116ac26016b025f16b425e16b825d16bc25c16c025b16c425a16c825916cc25816d025716d425616d825516dc25416e025316e425216e825116ec25016f024f16f424e16f824d16fc24c170024b17042491708248170c247171024617142451718244171c243172024217242411728240172c23f173023e173423d173823c173c23b174023a17442391748238174c237175023617542351758233175c23217602311764230176822f176c22e177022d177422c177822b177c22a178022917842281788226178c225179022417942231798222179c22117a022017a421f17a821d17ac21c17b021b17b421a17b821917bc21817c021617c421517c821417cc21317d021117d421017d820f17dc20e17e020d17e420c17e820b17ec20a17f021627f422038245fe08205ff0840a000838a01081c6020875a07180c20a281020d486aa0b381420c6)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_44 : checkChunk 1032 specs_44 = true := by decide +kernel

private def specs_45 : List (ℕ × ℕ) := [
  (263, 0x2891618288161c287162028616242851628284162c283163028216342811638280163c27e164027d164427c164827b164c27a165027916542781658277165c276166027516642741668273166c27216702711674270167826f167c26e168026d168426c168826b168c26a169026916942681698267169c26616a026516a426416a826316ac26216b026116b426016b825f16bc25e16c025d16c425c16c825b16cc25a16d025916d425816d825716dc25616e025516e425416e825316ec25216f025116f425016f824f16fc24e170024d170424c170824a170c249171024817142471718246171c245172024417242431728242172c2411730240173423f173823e173c23d174023c174423b174823a174c239175023817542371758236175c234176023317642321768231176c230177022f177422e177822d177c22c178022b178422a1788229178c227179022617942251798224179c22317a022217a422117a822017ac21e17b021d17b421c17b821b17bc21a17c021917c421717c821617cc21517d021417d421217d821117dc21017e020f17e420e17e820d17ec20c17f020b17f421727f822138285ff08246000844a01083ca0208206030879a08181020b281420e487f20c381820d6),
  (262, 0x61828a161c289162028816242871628286162c285163028416342831638282163c280164027f164427e164827d164c27c165027b165427a1658279165c278166027716642761668275166c274167027316742721678271167c270168026f168426e168826d168c26c169026b169426a1698269169c26816a026716a426616a826516ac26416b026316b426216b826116bc26016c025f16c425e16c825d16cc25c16d025b16d425a16d825916dc25816e025716e425616e825516ec25416f025316f425216f825116fc250170024f170424e170824c170c24b171024a17142491718248171c247172024617242451728244172c243173024217342411738240173c23f174023e174423d174823c174c23b175023a17542391758238175c237176023517642341768233176c23217702311774230177822f177c22e178022d178422c178822b178c22a179022817942271798226179c22517a022417a422317a822217ac22117b021f17b421e17b821d17bc21c17c021b17c421a17c821817cc21717d021617d421517d821317dc21217e021117e421017e820f17ec20e17f020d17f420c17f821827fc222382c60008286010848a020840a030824604087da09181420c281820f481c20e6),
  (262, 0x61c28b162028a16242891628288162c287163028616342851638284163c28316402811644280164827f164c27e165027d165427c165827b165c27a166027916642781668277166c276167027516742741678273167c27216802711684270168826f168c26e169026d169426c169826b169c26a16a026916a426816a826716ac26616b026516b426416b826316bc26216c026116c426016c825f16cc25e16d025d16d425c16d825b16dc25a16e025916e425816e825716ec25616f025516f425416f825316fc25217002511704250170824f170c24d171024c171424b171824a171c249172024817242471728246172c245173024417342431738242173c2411740240174423f174823e174c23d175023c175423b175823a175c239176023817642361768235176c234177023317742321778231177c230178022f178422e178822d178c22c179022b17942291798228179c22717a022617a422517a822417ac22317b022217b422017b821f17bc21e17c021d17c421c17c821b17cc21917d021817d421717d821617dc21417e021317e421217e821117ec21017f020f17f420e17f820d17fc21928002233830601082c602084ca030844a0408286050881a0a181820d281c210482020f6),
  (263, 0x28d162028c162428b162828a162c289163028816342871638286163c285164028416442821648281164c280165027f165427e165827d165c27c166027b166427a1668279166c278167027716742761678275167c274168027316842721688271168c270169026f169426e169826d169c26c16a026b16a426a16a826916ac26816b026716b426616b826516bc26416c026316c426216c826116cc26016d025f16d425e16d825d16dc25c16e025b16e425a16e825916ec25816f025716f425616f825516fc254170025317042521708251170c250171024e171424d171824c171c24b172024a17242491728248172c247173024617342451738244173c243174024217442411748240174c23f175023e175423d175823c175c23b176023a17642391768237176c236177023517742341778233177c23217802311784230178822f178c22e179022d179422c179822a179c22917a022817a422717a822617ac22517b022417b422317b822117bc22017c021f17c421e17c821d17cc21c17d021a17d421917d821817dc21717e021517e421417e821317ec21217f021117f421017f820f17fc20e180021a2804224383460208306030850a040848a05082c606086120b181c20e282021148242106)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_45 : checkChunk 1040 specs_45 = true := by decide +kernel

private def specs_46 : List (ℕ × ℕ) := [
  (263, 0x28e162428d162828c162c28b163028a16342891638288163c287164028616442851648283164c28216502811654280165827f165c27e166027d166427c166827b166c27a167027916742781678277167c276168027516842741688273168c27216902711694270169826f169c26e16a026d16a426c16a826b16ac26a16b026916b426816b826716bc26616c026516c426416c826316cc26216d026116d426016d825f16dc25e16e025d16e425c16e825b16ec25a16f025916f425816f825716fc256170025517042541708253170c2521710251171424f171824e171c24d172024c172424b172824a172c249173024817342471738246173c245174024417442431748242174c2411750240175423f175823e175c23d176023c176423b176823a176c238177023717742361778235177c234178023317842321788231178c230179022f179422e179822d179c22b17a022a17a422917a822817ac22717b022617b422517b822417bc22217c022117c422017c821f17cc21e17d021d17d421b17d821a17dc21917e021817e421617e821517ec21417f021317f421217f821117fc210180020f180421b2808225383860308346040854a05084ca060830607086520c182020f282421248282116),
  (264, 0x62428f162828e162c28d163028c163428b163828a163c289164028816442871648285164c284165028316542821658281165c280166027f166427e166827d166c27c167027b167427a1678279167c278168027716842761688275168c274169027316942721698271169c27016a026f16a426e16a826d16ac26c16b026b16b426a16b826916bc26816c026716c426616c826516cc26416d026316d426216d826116dc26016e025f16e425e16e825d16ec25c16f025b16f425a16f825916fc258170025717042561708255170c254171025317142521718250171c24f172024e172424d172824c172c24b173024a17342491738248173c247174024617442451748244174c243175024217542411758240175c23f176023e176423d176823c176c23b177023917742381778237177c236178023517842341788233178c23217902311794230179822f179c22e17a022c17a422b17a822a17ac22917b022817b422717b822617bc22517c022317c422217c822117cc22017d021f17d421e17d821c17dc21b17e021a17e421917e821717ec21617f021517f421417f821317fc21218002111804210180821c280c226383c60408386050858a060850a070834608086920d18242102828213482c2126),
  (264, 0x628290162c28f163028e163428d163828c163c28b164028a16442891648288164c286165028516542841658283165c28216602811664280166827f166c27e167027d167427c167827b167c27a168027916842781688277168c276169027516942741698273169c27216a027116a427016a826f16ac26e16b026d16b426c16b826b16bc26a16c026916c426816c826716cc26616d026516d426416d826316dc26216e026116e426016e825f16ec25e16f025d16f425c16f825b16fc25a170025917042581708257170c256171025517142541718253171c2511720250172424f172824e172c24d173024c173424b173824a173c249174024817442471748246174c245175024417542431758242175c2411760240176423f176823e176c23d177023c177423a1778239177c238178023717842361788235178c234179023317942321798231179c23017a022f17a422d17a822c17ac22b17b022a17b422917b822817bc22717c022617c422417c822317cc22217d022117d422017d821e17dc21d17e021c17e421b17e821a17ec21817f021717f421617f821517fc214180021318042121808211180c21d28102273840605083c606085ca070854a080838609086d20e1828211282c21448302136),
  (265, 0x292162c2911630290163428f163828e163c28d164028c164428b164828a164c289165028716542861658285165c284166028316642821668281166c280167027f167427e167827d167c27c168027b168427a1688279168c278169027716942761698275169c27416a027316a427216a827116ac27016b026f16b426e16b826d16bc26c16c026b16c426a16c826916cc26816d026716d426616d826516dc26416e026316e426216e826116ec26016f025f16f425e16f825d16fc25c170025b170425a1708259170c258171025717142561718255171c254172025217242511728250172c24f173024e173424d173824c173c24b174024a17442491748248174c247175024617542451758244175c243176024217642411768240176c23f177023e177423d177823b177c23a178023917842381788237178c236179023517942341798233179c23217a023117a423017a822e17ac22d17b022c17b422b17b822a17bc22917c022817c422717c822517cc22417d022317d422217d822117dc21f17e021e17e421d17e821c17ec21b17f021917f421817f821717fc216180021518042141808213180c212181021e2814228384460608406070860a080858a09083c60a087120f182c212283021548342146)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_46 : checkChunk 1048 specs_46 = true := by decide +kernel

private def specs_47 : List (ℕ × ℕ) := [
  (265, 0x293163029216342911638290163c28f164028e164428d164828c164c28b165028a16542881658287165c286166028516642841668283166c28216702811674280167827f167c27e168027d168427c168827b168c27a169027916942781698277169c27616a027516a427416a827316ac27216b027116b427016b826f16bc26e16c026d16c426c16c826b16cc26a16d026916d426816d826716dc26616e026516e426416e826316ec26216f026116f426016f825f16fc25e170025d170425c170825b170c25a171025917142581718257171c256172025417242531728252172c2511730250173424f173824e173c24d174024c174424b174824a174c249175024817542471758246175c245176024417642431768242176c2411770240177423f177823d177c23c178023b178423a1788239178c238179023717942361798235179c23417a023317a423217a823117ac22f17b022e17b422d17b822c17bc22b17c022a17c422917c822817cc22617d022517d422417d822317dc22217e022017e421f17e821e17ec21d17f021c17f421a17f821917fc218180021718042161808215180c2141810213181421f2818234484860708446080864a09085ca0a084060b08752101830213283421648382156),
  (265, 0x18c0a5058d0a4c58e0a4858f0a445900a405910a3c5920a385930a345940a305950a285960a245970a205980a1c5990a1859a0a1459b0a1059c0a0c59d0a0859e0a0459f0a005a009fc5a109f85a209f45a309f05a409ec5a509e85a609e45a709e05a809dc5a909d85aa09d45ab09d05ac09cc5ad09c85ae09c45af09c05b009bc5b109b85b209b45b309b05b409ac5b509a85b609a45b709a05b8099c5b909985ba09945bb09905bc098c5bd09885be09845bf09805c0097c5c109785c209745c309705c4096c5c509685c609645c709605c8095c5c909545ca09505cb094c5cc09485cd09445ce09405cf093c5d009385d109345d209305d3092c5d409285d509245d609205d7091c5d809185d909145da09105db090c5dc09085dd09045de09005df08f85e008f45e108f05e208ec5e308e85e408e45e508e05e608dc5e708d85e808d45e908d05ea08cc5eb08c85ec08c05ed08bc5ee08b85ef08b45f008b05f108ac5f208a85f308a45f4089c5f508985f608945f708905f8088c5f908845fa08805fb087c5fc08785fd08745fe086c5ff086860008646010860602085c6030858604085460508506060880a070878a0808486090868a0a0860a0b084460c087921118342142838217483c2166),
  (265, 0x18d0a5458e0a5058f0a4c5900a485910a445920a405930a3c5940a385950a345960a2c5970a285980a245990a2059a0a1c59b0a1859c0a1459d0a1059e0a0c59f0a085a00a045a10a005a209fc5a309f85a409f45a509f05a609ec5a709e85a809e45a909e05aa09dc5ab09d85ac09d45ad09d05ae09cc5af09c85b009c45b109c05b209bc5b309b85b409b45b509b05b609ac5b709a85b809a45b909a05ba099c5bb09985bc09945bd09905be098c5bf09885c009845c109805c2097c5c309785c409745c509705c6096c5c709685c809645c909605ca09585cb09545cc09505cd094c5ce09485cf09445d009405d1093c5d209385d309345d409305d5092c5d609285d709245d809205d9091c5da09185db09145dc09105dd090c5de09085df09045e008fc5e108f85e208f45e308f05e408ec5e508e85e608e45e708e05e808dc5e908d85ea08d45eb08d05ec08cc5ed08c45ee08c05ef08bc5f008b85f108b45f208b05f308ac5f408a85f508a05f6089c5f708985f808945f908905fa08885fb08845fc08805fd087c5fe08785ff0870600086c601086860208646030860604085c605085860608546070884a08087ca09084c60a086ca0b0864a0c084860d087d2121838215283c21848402176),
  (266, 0xa5c58e0a5858f0a545900a505910a4c5920a485930a445940a405950a3c5960a385970a305980a2c5990a2859a0a2459b0a2059c0a1c59d0a1859e0a1459f0a105a00a0c5a10a085a20a045a30a005a409fc5a509f85a609f45a709f05a809ec5a909e85aa09e45ab09e05ac09dc5ad09d85ae09d45af09d05b009cc5b109c85b209c45b309c05b409bc5b509b85b609b45b709b05b809ac5b909a85ba09a45bb09a05bc099c5bd09985be09945bf09905c0098c5c109885c209845c309805c4097c5c509785c609745c709705c8096c5c909685ca09645cb095c5cc09585cd09545ce09505cf094c5d009485d109445d209405d3093c5d409385d509345d609305d7092c5d809285d909245da09205db091c5dc09185dd09145de09105df090c5e009085e109005e208fc5e308f85e408f45e508f05e608ec5e708e85e808e45e908e05ea08dc5eb08d85ec08d45ed08d05ee08c85ef08c45f008c05f108bc5f208b85f308b45f408b05f508ac5f608a45f708a05f8089c5f908985fa08945fb088c5fc08885fd08845fe08805ff087c60008746010870602086c603086860408646050860606085c60708586080888a090880a0a085060b0870a0c0868a0d084c60e0881213183c216284021948442186)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_47 : checkChunk 1056 specs_47 = true := by decide +kernel

private def specs_48 : List (ℕ × ℕ) := [
  (266, 0xa6058f0a5c5900a585910a545920a505930a4c5940a485950a445960a405970a3c5980a345990a3059a0a2c59b0a2859c0a2459d0a2059e0a1c59f0a185a00a145a10a105a20a0c5a30a085a40a045a50a005a609fc5a709f85a809f45a909f05aa09ec5ab09e85ac09e45ad09e05ae09dc5af09d85b009d45b109d05b209cc5b309c85b409c45b509c05b609bc5b709b85b809b45b909b05ba09ac5bb09a85bc09a45bd09a05be099c5bf09985c009945c109905c2098c5c309885c409845c509805c6097c5c709785c809745c909705ca096c5cb09685cc09605cd095c5ce09585cf09545d009505d1094c5d209485d309445d409405d5093c5d609385d709345d809305d9092c5da09285db09245dc09205dd091c5de09185df09145e009105e1090c5e209045e309005e408fc5e508f85e608f45e708f05e808ec5e908e85ea08e45eb08e05ec08dc5ed08d85ee08d05ef08cc5f008c85f108c45f208c05f308bc5f408b85f508b45f608b05f708a85f808a45f908a05fa089c5fb08985fc08905fd088c5fe08885ff08846000880601087860208746030870604086c605086860608646070860608085c609088ca0a0884a0b085460c0874a0d086ca0e085060f08852141840217284421a48482196),
  (267, 0x18f0a645900a605910a5c5920a585930a545940a505950a4c5960a485970a445980a405990a3859a0a3459b0a3059c0a2c59d0a2859e0a2459f0a205a00a1c5a10a185a20a145a30a105a40a0c5a50a085a60a045a70a005a809fc5a909f85aa09f45ab09f05ac09ec5ad09e85ae09e45af09e05b009dc5b109d85b209d45b309d05b409cc5b509c85b609c45b709c05b809bc5b909b85ba09b45bb09b05bc09ac5bd09a85be09a45bf09a05c0099c5c109985c209945c309905c4098c5c509885c609845c709805c8097c5c909785ca09745cb09705cc096c5cd09645ce09605cf095c5d009585d109545d209505d3094c5d409485d509445d609405d7093c5d809385d909345da09305db092c5dc09285dd09245de09205df091c5e009185e109145e209105e309085e409045e509005e608fc5e708f85e808f45e908f05ea08ec5eb08e85ec08e45ed08e05ee08dc5ef08d45f008d05f108cc5f208c85f308c45f408c05f508bc5f608b85f708b05f808ac5f908a85fa08a45fb08a05fc089c5fd08945fe08905ff088c60008886010884602087c603087860408746050870606086c60708686080864609086060a0890a0b0888a0c085860d0878a0e0870a0f085461008892151844218284821b484c21a6),
  (267, 0x1900a685910a645920a605930a5c5940a585950a545960a505970a4c5980a485990a4059a0a3c59b0a3859c0a3459d0a3059e0a2c59f0a285a00a245a10a205a20a1c5a30a185a40a145a50a105a60a0c5a70a085a80a045a90a005aa09fc5ab09f85ac09f45ad09f05ae09ec5af09e85b009e45b109e05b209dc5b309d85b409d45b509d05b609cc5b709c85b809c45b909c05ba09bc5bb09b85bc09b45bd09b05be09ac5bf09a85c009a45c109a05c2099c5c309985c409945c509905c6098c5c709885c809845c909805ca097c5cb09785cc09745cd09705ce09685cf09645d009605d1095c5d209585d309545d409505d5094c5d609485d709445d809405d9093c5da09385db09345dc09305dd092c5de09285df09245e009205e1091c5e209185e309145e4090c5e509085e609045e709005e808fc5e908f85ea08f45eb08f05ec08ec5ed08e85ee08e45ef08e05f008d85f108d45f208d05f308cc5f408c85f508c45f608c05f708bc5f808b45f908b05fa08ac5fb08a85fc08a45fd08a05fe08985ff08946000890601088c60208886030880604087c605087860608746070870608086c609086860a086460b0894a0c088ca0d085c60e087ca0f0874a100858611088d2161848219284c21c485021b6),
  (268, 0xa705910a6c5920a685930a645940a605950a5c5960a585970a545980a505990a4c59a0a4459b0a4059c0a3c59d0a3859e0a3459f0a305a00a2c5a10a285a20a245a30a205a40a1c5a50a185a60a145a70a105a80a0c5a90a085aa0a045ab0a005ac09fc5ad09f85ae09f45af09f05b009ec5b109e85b209e45b309e05b409dc5b509d85b609d45b709d05b809cc5b909c85ba09c45bb09c05bc09bc5bd09b85be09b45bf09b05c009ac5c109a85c209a45c309a05c4099c5c509985c609945c709905c8098c5c909885ca09845cb09805cc097c5cd09785ce09705cf096c5d009685d109645d209605d3095c5d409585d509545d609505d7094c5d809485d909445da09405db093c5dc09385dd09345de09305df092c5e009285e109245e209205e3091c5e409185e509105e6090c5e709085e809045e909005ea08fc5eb08f85ec08f45ed08f05ee08ec5ef08e85f008e45f108dc5f208d85f308d45f408d05f508cc5f608c85f708c45f808c05f908b85fa08b45fb08b05fc08ac5fd08a85fe08a45ff089c6000898601089460208906030908a0408846050880606087c60708786080874609087060a086c60b086860c0898a0d0890a0e086060f0880a100878a11085c6120891217184c21a285021d485421c6)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_48 : checkChunk 1064 specs_48 = true := by decide +kernel

private def specs_49 : List (ℕ × ℕ) := [
  (268, 0xa745920a705930a6c5940a685950a645960a605970a5c5980a585990a5459a0a5059b0a4859c0a4459d0a4059e0a3c59f0a385a00a345a10a305a20a2c5a30a285a40a245a50a205a60a1c5a70a185a80a145a90a105aa0a0c5ab0a085ac0a045ad0a005ae09fc5af09f85b009f45b109f05b209ec5b309e85b409e45b509e05b609dc5b709d85b809d45b909d05ba09cc5bb09c85bc09c45bd09c05be09bc5bf09b85c009b45c109b05c209ac5c309a85c409a45c509a05c6099c5c709985c809945c909905ca098c5cb09885cc09845cd09805ce097c5cf09745d009705d1096c5d209685d309645d409605d5095c5d609585d709545d809505d9094c5da09485db09445dc09405dd093c5de09385df09345e009305e1092c5e209285e309245e409205e5091c5e609145e709105e8090c5e909085ea09045eb09005ec08fc5ed08f85ee08f45ef08f05f008ec5f108e85f208e05f308dc5f408d85f508d45f608d05f708cc5f808c85f908c45fa08bc5fb08b85fc08b45fd08b05fe08ac5ff08a860008a0601089c60208986030894604090ca05088860608846070880608087c609087860a087460b087060c086c60d089ca0e0894a0f08646100884a11087ca1208606130895218185021b285421e485821d6),
  (269, 0x1920a785930a745940a705950a6c5960a685970a645980a605990a5c59a0a5859b0a5459c0a4c59d0a4859e0a4459f0a405a00a3c5a10a385a20a345a30a305a40a2c5a50a285a60a245a70a205a80a1c5a90a185aa0a145ab0a105ac0a0c5ad0a085ae0a045af0a005b009fc5b109f85b209f45b309f05b409ec5b509e85b609e45b709e05b809dc5b909d85ba09d45bb09d05bc09cc5bd09c85be09c45bf09c05c009bc5c109b85c209b45c309b05c409ac5c509a85c609a45c709a05c8099c5c909985ca09945cb09905cc098c5cd09885ce09845cf09805d009785d109745d209705d3096c5d409685d509645d609605d7095c5d809585d909545da09505db094c5dc09485dd09445de09405df093c5e009385e109345e209305e3092c5e409285e509245e609205e709185e809145e909105ea090c5eb09085ec09045ed09005ee08fc5ef08f85f008f45f108f05f208ec5f308e45f408e05f508dc5f608d85f708d45f808d05f908cc5fa08c85fb08c05fc08bc5fd08b85fe08b45ff08b060008ac60108a460208a0603089c6040898605090ca06088c60708886080884609088060a087c60b087860c087460d087060e08a0a0f0898a1008686110888a120880a1308646140899219185421c285821f485c21e6),
  (269, 0x1930a7c5940a785950a745960a705970a6c5980a685990a6459a0a6059b0a5c59c0a5459d0a5059e0a4c59f0a485a00a445a10a405a20a3c5a30a385a40a345a50a305a60a2c5a70a285a80a245a90a205aa0a1c5ab0a185ac0a145ad0a105ae0a0c5af0a085b00a045b10a005b209fc5b309f85b409f45b509f05b609ec5b709e85b809e45b909e05ba09dc5bb09d85bc09d45bd09d05be09cc5bf09c85c009c45c109c05c209bc5c309b85c409b45c509b05c609ac5c709a85c809a45c909a05ca099c5cb09985cc09945cd09905ce098c5cf09885d009845d1097c5d209785d309745d409705d5096c5d609685d709645d809605d9095c5da09585db09545dc09505dd094c5de09485df09445e009405e1093c5e209385e309345e409305e5092c5e609285e709205e8091c5e909185ea09145eb09105ec090c5ed09085ee09045ef09005f008fc5f108f85f208f45f308f05f408e85f508e45f608e05f708dc5f808d85f908d45fa08d05fb08cc5fc08c45fd08c05fe08bc5ff08b860008b460108b060208a860308a460408a0605089c6060910a070890608088c609088860a088460b088060c087c60d087860e087460f08a4a10089ca11086c612088ca130884a140868615089d21a185821d285c220486021f6),
  (270, 0xa845940a805950a7c5960a785970a745980a705990a6c59a0a6859b0a6459c0a6059d0a5859e0a5459f0a505a00a4c5a10a485a20a445a30a405a40a3c5a50a385a60a345a70a305a80a2c5a90a285aa0a245ab0a205ac0a1c5ad0a185ae0a145af0a105b00a0c5b10a085b20a045b30a005b409fc5b509f85b609f45b709f05b809ec5b909e85ba09e45bb09e05bc09dc5bd09d85be09d45bf09d05c009cc5c109c85c209c45c309c05c409bc5c509b85c609b45c709b05c809ac5c909a85ca09a45cb09a05cc099c5cd09985ce09945cf09905d0098c5d109885d209805d3097c5d409785d509745d609705d7096c5d809685d909645da09605db095c5dc09585dd09545de09505df094c5e009485e109445e209405e3093c5e409385e509345e609305e7092c5e809245e909205ea091c5eb09185ec09145ed09105ee090c5ef09085f009045f109005f208fc5f308f85f408f45f508ec5f608e85f708e45f808e05f908dc5fa08d85fb08d45fc08d05fd08c85fe08c45ff08c060008bc60108b860208b460308ac60408a860508a460608a060708986080894609089060a088c60b088860c088460d088060e087c60f087861008a8a1108a0a1208706130890a140888a15086c61608a121b185c21e286022148642206)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_49 : checkChunk 1072 specs_49 = true := by decide +kernel

private def specs_50 : List (ℕ × ℕ) := [
  (270, 0xa885950a845960a805970a7c5980a785990a7459a0a7059b0a6c59c0a6859d0a6459e0a5c59f0a585a00a545a10a505a20a4c5a30a485a40a445a50a405a60a3c5a70a385a80a345a90a305aa0a2c5ab0a285ac0a245ad0a205ae0a1c5af0a185b00a145b10a105b20a0c5b30a085b40a045b50a005b609fc5b709f85b809f45b909f05ba09ec5bb09e85bc09e45bd09e05be09dc5bf09d85c009d45c109d05c209cc5c309c85c409c45c509c05c609bc5c709b85c809b45c909b05ca09ac5cb09a85cc09a45cd09a05ce099c5cf09985d009945d109905d2098c5d309845d409805d5097c5d609785d709745d809705d9096c5da09685db09645dc09605dd095c5de09585df09545e009505e1094c5e209485e309445e409405e5093c5e609385e709345e809305e909285ea09245eb09205ec091c5ed09185ee09145ef09105f0090c5f109085f209045f309005f408fc5f508f85f608f05f708ec5f808e85f908e45fa08e05fb08dc5fc08d85fd08d45fe08cc5ff08c860008c460108c060208bc60308b860408b060508ac60608a860708a4608089c609089860a089460b089060c088c60d088860e088460f0880610087c61108aca1208a4a1308746140894a15088ca16087061708a521c186021f286422248682216),
  (271, 0x1950a8c5960a885970a845980a805990a7c59a0a7859b0a7459c0a7059d0a6c59e0a6859f0a605a00a5c5a10a585a20a545a30a505a40a4c5a50a485a60a445a70a405a80a3c5a90a385aa0a345ab0a305ac0a2c5ad0a285ae0a245af0a205b00a1c5b10a185b20a145b30a105b40a0c5b50a085b60a045b70a005b809fc5b909f85ba09f45bb09f05bc09ec5bd09e85be09e45bf09e05c009dc5c109d85c209d45c309d05c409cc5c509c85c609c45c709c05c809bc5c909b85ca09b45cb09b05cc09ac5cd09a85ce09a45cf09a05d0099c5d109985d209945d309905d409885d509845d609805d7097c5d809785d909745da09705db096c5dc09685dd09645de09605df095c5e009585e109545e209505e3094c5e409485e509445e609405e7093c5e809385e909345ea092c5eb09285ec09245ed09205ee091c5ef09185f009145f109105f2090c5f309085f409045f509005f608fc5f708f45f808f05f908ec5fa08e85fb08e45fc08e05fd08dc5fe08d85ff08d060008cc60108c860208c460308c060408bc60508b460608b060708ac60808a860908a060a089c60b089860c089460d089060e088c60f08886100884611088061208b0a1308a8a1408786150898a160890a17087461808a921d18642202868223486c2226),
  (271, 0x1960a905970a8c5980a885990a8459a0a8059b0a7c59c0a7859d0a7459e0a7059f0a685a00a645a10a605a20a5c5a30a585a40a545a50a505a60a4c5a70a485a80a445a90a405aa0a3c5ab0a385ac0a345ad0a305ae0a2c5af0a285b00a245b10a205b20a1c5b30a185b40a145b50a105b60a0c5b70a085b80a045b90a005ba09fc5bb09f85bc09f45bd09f05be09ec5bf09e85c009e45c109e05c209dc5c309d85c409d45c509d05c609cc5c709c85c809c45c909c05ca09bc5cb09b85cc09b45cd09b05ce09ac5cf09a85d009a45d109a05d2099c5d309985d409905d5098c5d609885d709845d809805d9097c5da09785db09745dc09705dd096c5de09685df09645e009605e1095c5e209585e309545e409505e5094c5e609485e709445e809405e9093c5ea09385eb09305ec092c5ed09285ee09245ef09205f0091c5f109185f209145f309105f4090c5f509085f609045f709005f808f85f908f45fa08f05fb08ec5fc08e85fd08e45fe08e05ff08dc60008d460108d060208cc60308c860408c460508c060608b860708b460808b060908ac60a08a460b08a060c089c60d089860e089460f0890610088c6110888612088461308b4a1408aca15087c616089ca170894a18087861908ad21e1868221286c22448702236),
  (272, 0xa985970a945980a905990a8c59a0a8859b0a8459c0a8059d0a7c59e0a7859f0a745a00a6c5a10a685a20a645a30a605a40a5c5a50a585a60a545a70a505a80a4c5a90a485aa0a445ab0a405ac0a3c5ad0a385ae0a345af0a305b00a2c5b10a285b20a245b30a205b40a1c5b50a185b60a145b70a105b80a0c5b90a085ba0a045bb0a005bc09fc5bd09f85be09f45bf09f05c009ec5c109e85c209e45c309e05c409dc5c509d85c609d45c709d05c809cc5c909c85ca09c45cb09c05cc09bc5cd09b85ce09b45cf09b05d009ac5d109a85d209a45d309a05d4099c5d509945d609905d7098c5d809885d909845da09805db097c5dc09785dd09745de09705df096c5e009685e109645e209605e3095c5e409585e509545e609505e7094c5e809485e909445ea09405eb093c5ec09345ed09305ee092c5ef09285f009245f109205f2091c5f309185f409145f509105f6090c5f709085f809045f908fc5fa08f85fb08f45fc08f05fd08ec5fe08e85ff08e460008e060108d860208d460308d060408cc60508c860608c460708bc60808b860908b460a08b060b08a860c08a460d08a060e089c60f089861008946110890612088c613088861408b8a1508b0a16088061708a0a180898a19087c61a08b121f186c222287022548742246)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_50 : checkChunk 1080 specs_50 = true := by decide +kernel

private def specs_51 : List (ℕ × ℕ) := [
  (272, 0xa9c5980a985990a9459a0a9059b0a8c59c0a8859d0a8459e0a8059f0a7c5a00a785a10a705a20a6c5a30a685a40a645a50a605a60a5c5a70a585a80a545a90a505aa0a4c5ab0a485ac0a445ad0a405ae0a3c5af0a385b00a345b10a305b20a2c5b30a285b40a245b50a205b60a1c5b70a185b80a145b90a105ba0a0c5bb0a085bc0a045bd0a005be09fc5bf09f85c009f45c109f05c209ec5c309e85c409e45c509e05c609dc5c709d85c809d45c909d05ca09cc5cb09c85cc09c45cd09c05ce09bc5cf09b85d009b45d109b05d209ac5d309a85d409a45d509a05d609985d709945d809905d9098c5da09885db09845dc09805dd097c5de09785df09745e009705e1096c5e209685e309645e409605e5095c5e609585e709545e809505e9094c5ea09485eb09445ec09405ed09385ee09345ef09305f0092c5f109285f209245f309205f4091c5f509185f609145f709105f8090c5f909085fa09005fb08fc5fc08f85fd08f45fe08f05ff08ec60008e860108e460208dc60308d860408d460508d060608cc60708c860808c060908bc60a08b860b08b460c08ac60d08a860e08a460f08a0610089c611089861208946130890614088c61508bca1608b4a17088461808a4a19089ca1a088061b08b52201870223287422648782256),
  (273, 0x1980aa05990a9c59a0a9859b0a9459c0a9059d0a8c59e0a8859f0a845a00a805a10a7c5a20a745a30a705a40a6c5a50a685a60a645a70a605a80a5c5a90a585aa0a545ab0a505ac0a4c5ad0a485ae0a445af0a405b00a3c5b10a385b20a345b30a305b40a2c5b50a285b60a245b70a205b80a1c5b90a185ba0a145bb0a105bc0a0c5bd0a085be0a045bf0a005c009fc5c109f85c209f45c309f05c409ec5c509e85c609e45c709e05c809dc5c909d85ca09d45cb09d05cc09cc5cd09c85ce09c45cf09c05d009bc5d109b85d209b45d309b05d409ac5d509a85d609a45d7099c5d809985d909945da09905db098c5dc09885dd09845de09805df097c5e009785e109745e209705e3096c5e409685e509645e609605e7095c5e809585e909545ea09505eb094c5ec09485ed09445ee093c5ef09385f009345f109305f2092c5f309285f409245f509205f6091c5f709185f809145f909105fa090c5fb09045fc09005fd08fc5fe08f85ff08f460008f060108ec60208e860308e060408dc60508d860608d460708d06080970a0908c460a08c060b08bc60c08b860d08b060e08ac60f08a861008a461108a0612089c61308986140894615089061608c0a1708b8a18088861908a8a1a08a0a1b088461c08b922118742242878227487c2266),
  (273, 0x1990aa459a0aa059b0a9c59c0a9859d0a9459e0a9059f0a8c5a00a885a10a845a20a7c5a30a785a40a745a50a705a60a6c5a70a685a80a645a90a605aa0a5c5ab0a585ac0a545ad0a505ae0a4c5af0a485b00a445b10a405b20a3c5b30a385b40a345b50a305b60a2c5b70a285b80a245b90a205ba0a1c5bb0a185bc0a145bd0a105be0a0c5bf0a085c00a045c10a005c209fc5c309f85c409f45c509f05c609ec5c709e85c809e45c909e05ca09dc5cb09d85cc09d45cd09d05ce09cc5cf09c85d009c45d109c05d209bc5d309b85d409b45d509b05d609ac5d709a85d809a05d9099c5da09985db09945dc09905dd098c5de09885df09845e009805e1097c5e209785e309745e409705e5096c5e609685e709645e809605e9095c5ea09585eb09545ec09505ed094c5ee09485ef09405f0093c5f109385f209345f309305f4092c5f509285f609245f709205f8091c5f909185fa09145fb090c5fc09085fd09045fe09005ff08fc60008f860108f460208f060308ec60408e460508e060608dc60708d860808d460908cc60a08c860b08c460c08c060d08bc60e08b460f08b061008ac61108a861208a461308a0614089c6150898616089461708c4a1808bca19088c61a08aca1b08a4a1c088861d08bd2221878225287c22848802276),
  (274, 0xaac59a0aa859b0aa459c0aa059d0a9c59e0a9859f0a945a00a905a10a8c5a20a885a30a805a40a7c5a50a785a60a745a70a705a80a6c5a90a685aa0a645ab0a605ac0a5c5ad0a585ae0a545af0a505b00a4c5b10a485b20a445b30a405b40a3c5b50a385b60a345b70a305b80a2c5b90a285ba0a245bb0a205bc0a1c5bd0a185be0a145bf0a105c00a0c5c10a085c20a045c30a005c409fc5c509f85c609f45c709f05c809ec5c909e85ca09e45cb09e05cc09dc5cd09d85ce09d45cf09d05d009cc5d109c85d209c45d309c05d409bc5d509b85d609b45d709b05d809ac5d909a45da09a05db099c5dc09985dd09945de09905df098c5e009885e109845e209805e3097c5e409785e509745e609705e7096c5e809685e909645ea09605eb095c5ec09585ed09545ee09505ef094c5f009445f109405f2093c5f309385f409345f509305f6092c5f709285f809245f909205fa091c5fb09185fc09105fd090c5fe09085ff0904600090060108fc60208f860308f460408f060508e860608e460708e060808dc60908d860a08d060b08cc60c08c860d08c460e08c060f08b861008b461108b061208ac61308a861408a461508a0616089c617089861808c8a1908c0a1a089061b08b0a1c08a8a1d088c61e08c1223187c226288022948842286)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_51 : checkChunk 1088 specs_51 = true := by decide +kernel

private def specs_52 : List (ℕ × ℕ) := [
  (275, 0x2ac166c2ab16702aa16742a916782a8167c2a716802a616842a516882a4168c2a316902a116942a0169829f169c29e16a029d16a429c16a829b16ac29a16b029916b429816b829716bc29616c029516c429416c829316cc29216d029116d429016d828f16dc28e16e028d16e428c16e828b16ec28a16f028916f428816f828716fc286170028517042841708283170c28217102811714280171827f171c27e172027d172427c172827b172c27a173027917342781738277173c276174027517442741748273174c27217502711754270175826f175c26e176026d176426c176826a176c269177026817742671778266177c265178026417842631788262178c2611790260179425f179825e179c25d17a025c17a425b17a825a17ac25917b025817b425717b825617bc25517c025317c425217c825117cc25017d024f17d424e17d824d17dc24c17e024b17e424a17e824917ec24817f024717f424517f824417fc243180024218042411808240180c23f181023e181423d181823b181c23a182023918242381828237182c235183023418342331838232183c231184022f184422e184822d184c22c185022b185422a1858229185c22818602271864226193121a08c4a1b089461c08b4a1d08aca1e089061f08c52241880227288422a48882296),
  (276, 0x66c2ad16702ac16742ab16782aa167c2a916802a816842a716882a6168c2a516902a416942a216982a1169c2a016a029f16a429e16a829d16ac29c16b029b16b429a16b829916bc29816c029716c429616c829516cc29416d029316d429216d829116dc29016e028f16e428e16e828d16ec28c16f028b16f428a16f828916fc288170028717042861708285170c284171028317142821718281171c280172027f172427e172827d172c27c173027b173427a1738279173c278174027717442761748275174c274175027317542721758271175c270176026f176426e176826d176c26b177026a17742691778268177c267178026617842651788264178c263179026217942611798260179c25f17a025e17a425d17a825c17ac25b17b025a17b425917b825817bc25717c025617c425417c825317cc25217d025117d425017d824f17dc24e17e024d17e424c17e824b17ec24a17f024917f424817f824617fc245180024418042431808242180c2411810240181423f181823d181c23c182023b182423a1828239182c238183023618342351838234183c23318402321844230184822f184c22e185022d185422c185822b185c22a1860229186422818682271900e1b08c8a1c089861d08b8a1e08b0a1f089462008c92251884228288822b488c22a6),
  (276, 0x6702ae16742ad16782ac167c2ab16802aa16842a916882a8168c2a716902a616942a516982a3169c2a216a02a116a42a016a829f16ac29e16b029d16b429c16b829b16bc29a16c029916c429816c829716cc29616d029516d429416d829316dc29216e029116e429016e828f16ec28e16f028d16f428c16f828b16fc28a170028917042881708287170c286171028517142841718283171c28217202811724280172827f172c27e173027d173427c173827b173c27a174027917442781748277174c276175027517542741758273175c27217602711764270176826f176c26d177026c177426b177826a177c269178026817842671788266178c265179026417942631798262179c26117a026017a425f17a825e17ac25d17b025c17b425b17b825a17bc25917c025817c425717c825517cc25417d025317d425217d825117dc25017e024f17e424e17e824d17ec24c17f024b17f424a17f824917fc247180024618042451808244180c243181024218142411818240181c23e182023d182423c182823b182c23a183023918342371838236183c235184023418442331848231184c230185022f185422e185822d185c22c186022b186422a1868229186c2281904e1c08cca1d089c61e08bca1f08b4a20089862108cd2261888229288c22c489022b6)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma chunk_52 : checkChunk 1096 specs_52 = true := by decide +kernel

private lemma certificates (r : ℕ) (lo : 552 ≤ r) (hi : r ≤ 1100) (par : r % 2 = 0) :
    ∃ win ps, WinOk r win ∧ coverPoints r win ps ⟨1, 1⟩ = true := by
  by_cases h_0_26 : r ≤ 880
  ·
    by_cases h_0_13 : r ≤ 742
    ·
      by_cases h_0_6 : r ≤ 654
      ·
        by_cases h_0_3 : r ≤ 612
        ·
          by_cases h_0_1 : r ≤ 582
          ·
            by_cases h_0_0 : r ≤ 566
            ·
              have h := checkChunk_sound 552 specs_0 (by omega) chunk_0 ((r - 552) / 2) (by change _ < 8; omega)
              rwa [show 552 + 2 * ((r - 552) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 568 specs_1 (by omega) chunk_1 ((r - 568) / 2) (by change _ < 8; omega)
              rwa [show 568 + 2 * ((r - 568) / 2) = r by omega] at h
          ·
            by_cases h_2_2 : r ≤ 598
            ·
              have h := checkChunk_sound 584 specs_2 (by omega) chunk_2 ((r - 584) / 2) (by change _ < 8; omega)
              rwa [show 584 + 2 * ((r - 584) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 600 specs_3 (by omega) chunk_3 ((r - 600) / 2) (by change _ < 7; omega)
              rwa [show 600 + 2 * ((r - 600) / 2) = r by omega] at h
        ·
          by_cases h_4_5 : r ≤ 640
          ·
            by_cases h_4_4 : r ≤ 626
            ·
              have h := checkChunk_sound 614 specs_4 (by omega) chunk_4 ((r - 614) / 2) (by change _ < 7; omega)
              rwa [show 614 + 2 * ((r - 614) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 628 specs_5 (by omega) chunk_5 ((r - 628) / 2) (by change _ < 7; omega)
              rwa [show 628 + 2 * ((r - 628) / 2) = r by omega] at h
          ·
            have h := checkChunk_sound 642 specs_6 (by omega) chunk_6 ((r - 642) / 2) (by change _ < 7; omega)
            rwa [show 642 + 2 * ((r - 642) / 2) = r by omega] at h
      ·
        by_cases h_7_10 : r ≤ 706
        ·
          by_cases h_7_8 : r ≤ 682
          ·
            by_cases h_7_7 : r ≤ 668
            ·
              have h := checkChunk_sound 656 specs_7 (by omega) chunk_7 ((r - 656) / 2) (by change _ < 7; omega)
              rwa [show 656 + 2 * ((r - 656) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 670 specs_8 (by omega) chunk_8 ((r - 670) / 2) (by change _ < 7; omega)
              rwa [show 670 + 2 * ((r - 670) / 2) = r by omega] at h
          ·
            by_cases h_9_9 : r ≤ 694
            ·
              have h := checkChunk_sound 684 specs_9 (by omega) chunk_9 ((r - 684) / 2) (by change _ < 6; omega)
              rwa [show 684 + 2 * ((r - 684) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 696 specs_10 (by omega) chunk_10 ((r - 696) / 2) (by change _ < 6; omega)
              rwa [show 696 + 2 * ((r - 696) / 2) = r by omega] at h
        ·
          by_cases h_11_12 : r ≤ 730
          ·
            by_cases h_11_11 : r ≤ 718
            ·
              have h := checkChunk_sound 708 specs_11 (by omega) chunk_11 ((r - 708) / 2) (by change _ < 6; omega)
              rwa [show 708 + 2 * ((r - 708) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 720 specs_12 (by omega) chunk_12 ((r - 720) / 2) (by change _ < 6; omega)
              rwa [show 720 + 2 * ((r - 720) / 2) = r by omega] at h
          ·
            have h := checkChunk_sound 732 specs_13 (by omega) chunk_13 ((r - 732) / 2) (by change _ < 6; omega)
            rwa [show 732 + 2 * ((r - 732) / 2) = r by omega] at h
    ·
      by_cases h_14_20 : r ≤ 820
      ·
        by_cases h_14_17 : r ≤ 790
        ·
          by_cases h_14_15 : r ≤ 766
          ·
            by_cases h_14_14 : r ≤ 754
            ·
              have h := checkChunk_sound 744 specs_14 (by omega) chunk_14 ((r - 744) / 2) (by change _ < 6; omega)
              rwa [show 744 + 2 * ((r - 744) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 756 specs_15 (by omega) chunk_15 ((r - 756) / 2) (by change _ < 6; omega)
              rwa [show 756 + 2 * ((r - 756) / 2) = r by omega] at h
          ·
            by_cases h_16_16 : r ≤ 778
            ·
              have h := checkChunk_sound 768 specs_16 (by omega) chunk_16 ((r - 768) / 2) (by change _ < 6; omega)
              rwa [show 768 + 2 * ((r - 768) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 780 specs_17 (by omega) chunk_17 ((r - 780) / 2) (by change _ < 6; omega)
              rwa [show 780 + 2 * ((r - 780) / 2) = r by omega] at h
        ·
          by_cases h_18_19 : r ≤ 810
          ·
            by_cases h_18_18 : r ≤ 800
            ·
              have h := checkChunk_sound 792 specs_18 (by omega) chunk_18 ((r - 792) / 2) (by change _ < 5; omega)
              rwa [show 792 + 2 * ((r - 792) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 802 specs_19 (by omega) chunk_19 ((r - 802) / 2) (by change _ < 5; omega)
              rwa [show 802 + 2 * ((r - 802) / 2) = r by omega] at h
          ·
            have h := checkChunk_sound 812 specs_20 (by omega) chunk_20 ((r - 812) / 2) (by change _ < 5; omega)
            rwa [show 812 + 2 * ((r - 812) / 2) = r by omega] at h
      ·
        by_cases h_21_23 : r ≤ 850
        ·
          by_cases h_21_22 : r ≤ 840
          ·
            by_cases h_21_21 : r ≤ 830
            ·
              have h := checkChunk_sound 822 specs_21 (by omega) chunk_21 ((r - 822) / 2) (by change _ < 5; omega)
              rwa [show 822 + 2 * ((r - 822) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 832 specs_22 (by omega) chunk_22 ((r - 832) / 2) (by change _ < 5; omega)
              rwa [show 832 + 2 * ((r - 832) / 2) = r by omega] at h
          ·
            have h := checkChunk_sound 842 specs_23 (by omega) chunk_23 ((r - 842) / 2) (by change _ < 5; omega)
            rwa [show 842 + 2 * ((r - 842) / 2) = r by omega] at h
        ·
          by_cases h_24_25 : r ≤ 870
          ·
            by_cases h_24_24 : r ≤ 860
            ·
              have h := checkChunk_sound 852 specs_24 (by omega) chunk_24 ((r - 852) / 2) (by change _ < 5; omega)
              rwa [show 852 + 2 * ((r - 852) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 862 specs_25 (by omega) chunk_25 ((r - 862) / 2) (by change _ < 5; omega)
              rwa [show 862 + 2 * ((r - 862) / 2) = r by omega] at h
          ·
            have h := checkChunk_sound 872 specs_26 (by omega) chunk_26 ((r - 872) / 2) (by change _ < 5; omega)
            rwa [show 872 + 2 * ((r - 872) / 2) = r by omega] at h
  ·
    by_cases h_27_39 : r ≤ 998
    ·
      by_cases h_27_33 : r ≤ 950
      ·
        by_cases h_27_30 : r ≤ 920
        ·
          by_cases h_27_28 : r ≤ 900
          ·
            by_cases h_27_27 : r ≤ 890
            ·
              have h := checkChunk_sound 882 specs_27 (by omega) chunk_27 ((r - 882) / 2) (by change _ < 5; omega)
              rwa [show 882 + 2 * ((r - 882) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 892 specs_28 (by omega) chunk_28 ((r - 892) / 2) (by change _ < 5; omega)
              rwa [show 892 + 2 * ((r - 892) / 2) = r by omega] at h
          ·
            by_cases h_29_29 : r ≤ 910
            ·
              have h := checkChunk_sound 902 specs_29 (by omega) chunk_29 ((r - 902) / 2) (by change _ < 5; omega)
              rwa [show 902 + 2 * ((r - 902) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 912 specs_30 (by omega) chunk_30 ((r - 912) / 2) (by change _ < 5; omega)
              rwa [show 912 + 2 * ((r - 912) / 2) = r by omega] at h
        ·
          by_cases h_31_32 : r ≤ 940
          ·
            by_cases h_31_31 : r ≤ 930
            ·
              have h := checkChunk_sound 922 specs_31 (by omega) chunk_31 ((r - 922) / 2) (by change _ < 5; omega)
              rwa [show 922 + 2 * ((r - 922) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 932 specs_32 (by omega) chunk_32 ((r - 932) / 2) (by change _ < 5; omega)
              rwa [show 932 + 2 * ((r - 932) / 2) = r by omega] at h
          ·
            have h := checkChunk_sound 942 specs_33 (by omega) chunk_33 ((r - 942) / 2) (by change _ < 5; omega)
            rwa [show 942 + 2 * ((r - 942) / 2) = r by omega] at h
      ·
        by_cases h_34_36 : r ≤ 974
        ·
          by_cases h_34_35 : r ≤ 966
          ·
            by_cases h_34_34 : r ≤ 958
            ·
              have h := checkChunk_sound 952 specs_34 (by omega) chunk_34 ((r - 952) / 2) (by change _ < 4; omega)
              rwa [show 952 + 2 * ((r - 952) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 960 specs_35 (by omega) chunk_35 ((r - 960) / 2) (by change _ < 4; omega)
              rwa [show 960 + 2 * ((r - 960) / 2) = r by omega] at h
          ·
            have h := checkChunk_sound 968 specs_36 (by omega) chunk_36 ((r - 968) / 2) (by change _ < 4; omega)
            rwa [show 968 + 2 * ((r - 968) / 2) = r by omega] at h
        ·
          by_cases h_37_38 : r ≤ 990
          ·
            by_cases h_37_37 : r ≤ 982
            ·
              have h := checkChunk_sound 976 specs_37 (by omega) chunk_37 ((r - 976) / 2) (by change _ < 4; omega)
              rwa [show 976 + 2 * ((r - 976) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 984 specs_38 (by omega) chunk_38 ((r - 984) / 2) (by change _ < 4; omega)
              rwa [show 984 + 2 * ((r - 984) / 2) = r by omega] at h
          ·
            have h := checkChunk_sound 992 specs_39 (by omega) chunk_39 ((r - 992) / 2) (by change _ < 4; omega)
            rwa [show 992 + 2 * ((r - 992) / 2) = r by omega] at h
    ·
      by_cases h_40_46 : r ≤ 1054
      ·
        by_cases h_40_43 : r ≤ 1030
        ·
          by_cases h_40_41 : r ≤ 1014
          ·
            by_cases h_40_40 : r ≤ 1006
            ·
              have h := checkChunk_sound 1000 specs_40 (by omega) chunk_40 ((r - 1000) / 2) (by change _ < 4; omega)
              rwa [show 1000 + 2 * ((r - 1000) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 1008 specs_41 (by omega) chunk_41 ((r - 1008) / 2) (by change _ < 4; omega)
              rwa [show 1008 + 2 * ((r - 1008) / 2) = r by omega] at h
          ·
            by_cases h_42_42 : r ≤ 1022
            ·
              have h := checkChunk_sound 1016 specs_42 (by omega) chunk_42 ((r - 1016) / 2) (by change _ < 4; omega)
              rwa [show 1016 + 2 * ((r - 1016) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 1024 specs_43 (by omega) chunk_43 ((r - 1024) / 2) (by change _ < 4; omega)
              rwa [show 1024 + 2 * ((r - 1024) / 2) = r by omega] at h
        ·
          by_cases h_44_45 : r ≤ 1046
          ·
            by_cases h_44_44 : r ≤ 1038
            ·
              have h := checkChunk_sound 1032 specs_44 (by omega) chunk_44 ((r - 1032) / 2) (by change _ < 4; omega)
              rwa [show 1032 + 2 * ((r - 1032) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 1040 specs_45 (by omega) chunk_45 ((r - 1040) / 2) (by change _ < 4; omega)
              rwa [show 1040 + 2 * ((r - 1040) / 2) = r by omega] at h
          ·
            have h := checkChunk_sound 1048 specs_46 (by omega) chunk_46 ((r - 1048) / 2) (by change _ < 4; omega)
            rwa [show 1048 + 2 * ((r - 1048) / 2) = r by omega] at h
      ·
        by_cases h_47_49 : r ≤ 1078
        ·
          by_cases h_47_48 : r ≤ 1070
          ·
            by_cases h_47_47 : r ≤ 1062
            ·
              have h := checkChunk_sound 1056 specs_47 (by omega) chunk_47 ((r - 1056) / 2) (by change _ < 4; omega)
              rwa [show 1056 + 2 * ((r - 1056) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 1064 specs_48 (by omega) chunk_48 ((r - 1064) / 2) (by change _ < 4; omega)
              rwa [show 1064 + 2 * ((r - 1064) / 2) = r by omega] at h
          ·
            have h := checkChunk_sound 1072 specs_49 (by omega) chunk_49 ((r - 1072) / 2) (by change _ < 4; omega)
            rwa [show 1072 + 2 * ((r - 1072) / 2) = r by omega] at h
        ·
          by_cases h_50_51 : r ≤ 1094
          ·
            by_cases h_50_50 : r ≤ 1086
            ·
              have h := checkChunk_sound 1080 specs_50 (by omega) chunk_50 ((r - 1080) / 2) (by change _ < 4; omega)
              rwa [show 1080 + 2 * ((r - 1080) / 2) = r by omega] at h
            ·
              have h := checkChunk_sound 1088 specs_51 (by omega) chunk_51 ((r - 1088) / 2) (by change _ < 4; omega)
              rwa [show 1088 + 2 * ((r - 1088) / 2) = r by omega] at h
          ·
            have h := checkChunk_sound 1096 specs_52 (by omega) chunk_52 ((r - 1096) / 2) (by change _ < 3; omega)
            rwa [show 1096 + 2 * ((r - 1096) / 2) = r by omega] at h

theorem finite_slice (n : ℕ) (hl : 552 ≤ n) (hu : n ≤ 1100) (even : n % 2 = 0) (u v d : ℤ)
    (ha : v < u) (hv : 0 < v) (hcut : 4 * u < (n : ℤ) * v) :
    (∑ p ∈ (entries n).filter (fun p => d < u*(p.1:ℤ)+v*p.2), p.1.choose p.2) ≠
     ∑ p ∈ (entries n).filter (fun p => u*(p.1:ℤ)+v*p.2 ≤ d), p.1.choose p.2 := by
  obtain ⟨win, ps, hok, hps⟩ := certificates n hl hu even
  have hb : 2 * mass n u v d ≠ total n :=
    coverPoints_sound n (by omega) win hok ps ⟨1, 1⟩ u v d
      (by dsimp [loOk]; omega) (by simp; omega) hv.le hcut hps
  have hf : (OMA.S_mse_4815847.entries n).filter (fun p => d < u*(p.1:ℤ)+v*p.2) =
      (OMA.S_mse_4815847.entries n).filter (fun p => (-u)*(p.1:ℤ)+(-v)*p.2 ≤ -d-1) := by
    apply Finset.filter_congr
    intro p _
    simp only [neg_mul]
    omega
  rw [hf]
  change mass n (-u) (-v) (-d-1) ≠ mass n u v d
  have hc := complement n u v d
  omega

end EvenPascal

theorem OMA.solution : OMA.R_mse_4815847_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn hmax he a b d _ hb _ _ _ _ hba hq
  have hc : 4 * a < (n : ℤ) * b := by
    by_contra! no
    have h := mul_le_mul_of_nonneg_right no (show 0 ≤ (n : ℤ) * b by positivity)
    nlinarith only [h, hq, sq_nonneg a]
  exact EvenPascal.finite_slice n (by omega) hmax he a b d hba hb hc
