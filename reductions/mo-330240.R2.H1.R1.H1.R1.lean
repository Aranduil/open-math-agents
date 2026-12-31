import OMAReductions.R_mo_330240_R2_H1_R1

/-!
Reduce OMA.R_mo_330240_R2_H1_R1.H1 (the 3 residue classes {26, 42, 58} mod 64)
by proving unconditional monic pivots for 18 residue classes via an O(W) reflected
three-term recurrence certificate over GF(2):

- mod 1024 (k = 10, W = 202): {26, 282, 538, 794} — closes ALL of d % 256 = 26
- mod 2048 (k = 11, W = 485): {58, 314, 1082, 1338, 90, 1114} — closes d % 1024 in {58, 314, 90}
- mod 4096 (k = 12, W = 714): {154, 1178, 2202, 3226} — closes d % 1024 = 154
- mod 4096 (k = 12, W = 982): {346, 2394} — closes d % 2048 = 346
- mod 4096 (k = 12, W = 1333): {218, 2266} — closes d % 2048 = 218

This closes 28/64 (43.75%) of d % 64 = 26 and 8/64 (12.5%) of d % 64 = 58
(36/192 = 18.75% of the parent hypothesis), and splits the remaining problem into:
- H1: remaining d % 64 = 26
- H2: remaining d % 64 = 58
- H3: d % 64 = 42 (the alternating-bits -2/3 core)

Key algebraic identities proved below:
- (1 + X y) factors out of 1 + X y^2 + X^2 y^3 + X^4 y^4 and cancels the numerator, giving
  A (n + 3) = X * A (n + 2) + (X ^ 2 + X) * A (n + 1) + X ^ 3 * A n.
- Its degree-n reflection R n = reflect n (A (n + 2)) satisfies
  R (n + 3) = R (n + 2) + (1 + X) * R (n + 1) + R n,
  so each certificate only checks 3 initial W-bit masks against Lucas' theorem and then
  steps a single W-bit Nat recurrence W times (O(W) kernel work instead of O(W * |s|)).
-/

namespace OMA.R_mo_330240_R2_H1_R1_H1_R1

open Polynomial OMA.S_mo_330240

private lemma char_two : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2

private lemma row4 : A 4 = X := by simp [A]
private lemma row5 : A 5 = 0 := by
  simp [A]
  ring_nf
  simp [char_two]

private lemma rec3 (n : ℕ) :
    A (n + 3) = X * A (n + 2) + (X ^ 2 + X) * A (n + 1) + X ^ 3 * A n := by
  induction n with
  | zero => simp [A]
  | succ n ih =>
    have h4 : A (n + 4) = X ^ 4 * A n + X ^ 2 * A (n + 1) + X * A (n + 2) := rfl
    rw [show n + 1 + 3 = n + 4 by omega, show n + 1 + 2 = n + 3 by omega,
      show n + 1 + 1 = n + 2 by omega, h4, ih]
    have cancel (a b c : (ZMod 2)[X]) : a + b + (a + c) = b + c := by
      calc a + b + (a + c) = (a + a) + (b + c) := by abel
        _ = b + c := by rw [CharTwo.add_self_eq_zero, zero_add]
    have rhs_eq :
        X * (X * A (n + 2) + (X ^ 2 + X) * A (n + 1) + X ^ 3 * A n) +
        (X ^ 2 + X) * A (n + 2) + X ^ 3 * A (n + 1) =
        (X ^ 2 * A (n + 2) + X ^ 3 * A (n + 1)) +
        (X ^ 4 * A n + X ^ 2 * A (n + 1)) +
        ((X ^ 2 * A (n + 2) + X ^ 3 * A (n + 1)) + X * A (n + 2)) := by ring
    rw [rhs_eq, cancel]

private lemma row_degree (n : ℕ) : (A (n + 2)).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [A]
    | 1 => simp [A]
    | 2 => simp [row4]
    | n + 3 =>
      rw [show n + 3 + 2 = (n + 2) + 3 by omega, rec3]
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · apply (Polynomial.natDegree_add_le _ _).trans
        apply max_le
        · apply natDegree_mul_le.trans
          rw [natDegree_X]
          have h : (A (n + 2 + 2)).natDegree ≤ n + 2 := ih (n + 2) (by omega)
          omega
        · apply natDegree_mul_le.trans
          have hdx : (X ^ 2 + X : (ZMod 2)[X]).natDegree ≤ 2 := by
            apply (Polynomial.natDegree_add_le _ _).trans
            simp [natDegree_X]
          have h : (A (n + 2 + 1)).natDegree ≤ n + 1 := ih (n + 1) (by omega)
          omega
      · apply natDegree_mul_le.trans
        rw [natDegree_X_pow]
        have h : (A (n + 2)).natDegree ≤ n := ih n (by omega)
        omega

private lemma reflected_rec3 (n : ℕ) :
    reflect (n + 3) (A (n + 5)) = reflect (n + 2) (A (n + 4)) +
      (1 + X) * reflect (n + 1) (A (n + 3)) + reflect n (A (n + 2)) := by
  rw [show n + 5 = (n + 2) + 3 by omega, rec3, reflect_add, reflect_add]
  have h1 := reflect_mul (X : (ZMod 2)[X]) (A (n + 4)) (F := 1) (by simp) (row_degree (n + 2))
  have h2 := reflect_mul (X ^ 2 + X : (ZMod 2)[X]) (A (n + 3)) (F := 2) (by
    apply (Polynomial.natDegree_add_le _ _).trans; simp [natDegree_X]) (row_degree (n + 1))
  have h3 := reflect_mul (X ^ 3 : (ZMod 2)[X]) (A (n + 2)) (F := 3) (by simp) (row_degree n)
  rw [show 1 + (n + 2) = n + 3 by omega] at h1
  rw [show 2 + (n + 1) = n + 3 by omega] at h2
  rw [show 3 + n = n + 3 by omega] at h3
  rw [h1, h2, h3]
  have rx1 : reflect 1 (X : (ZMod 2)[X]) = 1 := reflect_one_X
  have rx2 : reflect 2 (X ^ 2 + X : (ZMod 2)[X]) = 1 + X := by
    rw [reflect_add]
    have a2 : reflect 2 (X ^ 2 : (ZMod 2)[X]) = 1 := by
      rw [reflect_monomial, show revAt 2 2 = 0 by rfl, pow_zero]
    have a1 : reflect 2 (X : (ZMod 2)[X]) = X := by
      rw [← pow_one (X : (ZMod 2)[X]), reflect_monomial, show revAt 2 1 = 1 by rfl, pow_one]
    rw [a2, a1]
  have rx3 : reflect 3 (X ^ 3 : (ZMod 2)[X]) = 1 := by
    rw [reflect_monomial, show revAt 3 3 = 0 by rfl, pow_zero]
  simp [rx1, rx2, rx3]

private lemma reflected_rec4 (n : ℕ) :
    reflect (n + 4) (A (n + 6)) = reflect n (A (n + 2)) +
      X * reflect (n + 1) (A (n + 3)) + X * reflect (n + 2) (A (n + 4)) := by
  change reflect (n + 4) (X ^ 4 * A (n + 2) + X ^ 2 * A (n + 3) + X * A (n + 4)) = _
  rw [reflect_add, reflect_add]
  have first := reflect_mul (X ^ 4 : (ZMod 2)[X]) (A (n + 2)) (F := 4) (by simp) (row_degree n)
  have mid := reflect_mul (X ^ 2 : (ZMod 2)[X]) (A (n + 3)) (F := 3) (by simp) (row_degree (n + 1))
  have last := reflect_mul (X : (ZMod 2)[X]) (A (n + 4)) (F := 2) (by simp) (row_degree (n + 2))
  rw [show 4 + n = n + 4 by omega] at first
  rw [show 3 + (n + 1) = n + 4 by omega] at mid
  rw [show 2 + (n + 2) = n + 4 by omega] at last
  rw [first, mid, last, reflect_monomial, reflect_monomial]
  have x : reflect 2 (X : (ZMod 2)[X]) = X := by
    simpa using (reflect_monomial (R := ZMod 2) 2 1)
  simp [x, show revAt 4 4 = 0 by rfl, show revAt 3 2 = 1 by rfl]

private lemma choose_four_poly (m r : ℕ) :
    (((m + 4).choose r : ℕ) : ZMod 2) = (m.choose r : ZMod 2) +
      if 4 ≤ r then (m.choose (r - 4) : ZMod 2) else 0 := by
  have four : (1 + X : (ZMod 2)[X]) ^ 4 = 1 + X ^ 4 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, add_pow_char, add_pow_char, ← pow_mul]
    simp [← pow_mul]
  rw [← coeff_one_add_X_pow, pow_add, four, mul_add, mul_one, coeff_add,
    coeff_one_add_X_pow, coeff_mul_X_pow']
  simp [coeff_one_add_X_pow]

private lemma band_recurrence (n k : ℕ) :
    (((n + 4 + (k + 1) + 2).choose (3 * (k + 1) + 2) : ℕ) : ZMod 2) =
      ((n + (k + 1) + 2).choose (3 * (k + 1) + 2) : ZMod 2) +
      ((n + 1 + k + 2).choose (3 * k + 2) : ZMod 2) +
      ((n + 2 + k + 2).choose (3 * k + 2) : ZMod 2) := by
  have p := choose_four_poly (n + k + 3) (3 * k + 5)
  rw [if_pos (by omega), show 3 * k + 5 - 4 = 3 * k + 1 by omega] at p
  have step := Nat.choose_succ_succ (n + k + 3) (3 * k + 1)
  have h : ((n + k + 4).choose (3 * k + 2) : ZMod 2) =
      ((n + k + 3).choose (3 * k + 1) : ZMod 2) + ((n + k + 3).choose (3 * k + 2) : ZMod 2) := by
    rw [← Nat.cast_add]
    exact congrArg (fun z : ℕ => (z : ZMod 2)) step
  rw [show n + 4 + (k + 1) + 2 = n + k + 3 + 4 by omega, show 3 * (k + 1) + 2 = 3 * k + 5 by omega, p,
    show n + (k + 1) + 2 = n + k + 3 by omega,
    show n + 1 + k + 2 = n + k + 3 by omega, show n + 2 + k + 2 = n + k + 4 by omega, h]
  have cancel (a b c : ZMod 2) : a + c = a + b + (c + b) := calc
    a + c = (a + c) + (b + b) := by rw [CharTwo.add_self_eq_zero, add_zero]
    _ = _ := by abel
  exact cancel _ _ _

private lemma start0 : reflect 0 (A 2) = 1 := by change reflect 0 (1 : (ZMod 2)[X]) = 1; simp [reflect_one]
private lemma start1 : reflect 1 (A 3) = 1 := reflect_one_X
private lemma start2 : reflect 2 (A 4) = X := by rw [row4]; simpa using (reflect_monomial (R := ZMod 2) 2 1)
private lemma start3 : reflect 3 (A 5) = 0 := by rw [row5, reflect_zero]

private lemma reflected_coeff (n k : ℕ) :
    (reflect n (A (n + 2))).coeff k = ((n + k + 2).choose (3 * k + 2) : ZMod 2) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      all_goals first | rw [start0] | rw [start1] | rw [start2] | rw [start3]
      all_goals by_cases h : k ≤ 1
      all_goals first
        | interval_cases k <;> norm_num [coeff_X, Nat.choose, coeff_one] <;> decide
        | rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp [coeff_one, coeff_X, show k ≠ 0 by omega, show 1 ≠ k by omega]
    | n + 4 =>
      rw [reflected_rec4, coeff_add, coeff_add]
      cases k with
      | zero =>
        simp only [coeff_X_mul_zero, add_zero, ih n (by omega)]
        have h := choose_four_poly (n + 2) 2
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.symm
      | succ k =>
        rw [coeff_X_mul, coeff_X_mul, ih n (by omega), ih (n + 1) (by omega), ih (n + 2) (by omega)]
        exact (band_recurrence n k).symm

private lemma choose_bits (n k : ℕ) :
    (n.choose k : ZMod 2) = if k &&& n = k then 1 else 0 := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases kz : k = 0
    · simp [kz]
    have lucas : (n.choose k : ZMod 2) =
        ((n % 2).choose (k % 2) : ZMod 2) * ((n / 2).choose (k / 2) : ZMod 2) := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
      exact Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have bit : k &&& n = k ↔ (k % 2 = 0 ∨ n % 2 = 1) ∧ k / 2 &&& (n / 2) = k / 2 := by
      have half := Nat.and_div_two (a := k) (b := n)
      have unit := Nat.and_mod_two_eq_one (a := k) (b := n)
      omega
    rw [lucas, ih (k / 2) (by omega)]
    simp only [bit]
    have nk : n % 2 = 0 ∨ n % 2 = 1 := by omega
    have kk : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases nk with hn | hn <;> rcases kk with hk | hk <;> simp [hn, hk]

private lemma and_small_pow2 (k a n : ℕ) (ha : a < 2 ^ k) : a &&& n = a &&& (n % 2 ^ k) := by
  have eq := Nat.and_mod_two_pow (a := a) (b := n) (n := k)
  have small : a &&& n < 2 ^ k := lt_of_le_of_lt Nat.and_le_left ha
  simpa only [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt ha] using eq

private def bitZ (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma bitZ_xor (a b : Bool) :
    bitZ a + bitZ b = bitZ (a.xor b) := by
  cases a <;> cases b <;> decide

private def checkInitAux (M r j mask : ℕ) : ℕ → Bool
  | 0 => true
  | t + 1 =>
    if mask.testBit t == ((3 * t + 2) &&& ((r + j + t + 2) % M) == 3 * t + 2)
    then checkInitAux M r j mask t else false

private lemma checkInitAux_sound (M r j mask W : ℕ)
    (h : checkInitAux M r j mask W = true) (t : ℕ) (ht : t < W) :
    mask.testBit t = decide ((3 * t + 2) &&& ((r + j + t + 2) % M) = 3 * t + 2) := by
  induction W with
  | zero => omega
  | succ W ih =>
    simp only [checkInitAux] at h
    split at h
    · rename_i heq
      by_cases htw : t = W
      · subst htw
        rw [eq_of_beq heq]
        by_cases hc : (3 * t + 2) &&& ((r + j + t + 2) % M) = 3 * t + 2 <;> simp [hc]
      · exact ih h (by omega)
    · exact Bool.noConfusion h

private def isSortedLt : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: tl => (a < b) && isSortedLt (b :: tl)

private lemma isSortedLt_sound (s : List ℕ) (h : isSortedLt s = true) :
    s.Pairwise (· < ·) := by
  induction s with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    cases tl with
    | nil => exact List.pairwise_singleton _ _
    | cons b rs =>
      simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.mp hpw).1 x hx')

private def runStep (W wmask : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ
  | 0, _, _, _, _, acc, _ => acc
  | n + 1, j, p0, p1, p2, acc, s =>
    let acc' := match s with
      | hd :: _ => if hd == j then acc ^^^ (p0 <<< (W - 1 - j)) else acc
      | [] => acc
    let s' := match s with
      | hd :: tl => if hd == j then tl else s
      | [] => []
    let p3 := (p2 ^^^ p1 ^^^ (p1 <<< 1) ^^^ p0) &&& wmask
    runStep W wmask n (j + 1) p1 p2 p3 acc' s'

private lemma testBit_mask (W x t : ℕ) (ht : t < W) :
    (x &&& (2 ^ W - 1)).testBit t = x.testBit t := by
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true ht, Bool.and_true]

private lemma step_poly_spec (d W j p0 p1 p2 : ℕ)
    (h0 : ∀ t < W, (reflect (d + j) (A (d + j + 2))).coeff t = bitZ (p0.testBit t))
    (h1 : ∀ t < W, (reflect (d + j + 1) (A (d + j + 3))).coeff t = bitZ (p1.testBit t))
    (h2 : ∀ t < W, (reflect (d + j + 2) (A (d + j + 4))).coeff t = bitZ (p2.testBit t))
    (t : ℕ) (ht : t < W) :
    (reflect (d + j + 3) (A (d + j + 5))).coeff t =
      bitZ (((p2 ^^^ p1 ^^^ (p1 <<< 1) ^^^ p0) &&& (2 ^ W - 1)).testBit t) := by
  rw [testBit_mask W _ t ht, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor]
  rw [reflected_rec3 (d + j), coeff_add, coeff_add, add_mul, one_mul, coeff_add]
  rw [h2 t ht, h1 t ht, h0 t ht]
  have hsh : (X * reflect (d + j + 1) (A (d + j + 3))).coeff t =
      bitZ ((p1 <<< 1).testBit t) := by
    cases t with
    | zero => simp [bitZ]
    | succ t =>
      rw [coeff_X_mul, h1 t (by omega)]
      simp [Nat.testBit_shiftLeft]
  rw [hsh, bitZ_xor, bitZ_xor, bitZ_xor]
  congr 1
  cases p2.testBit t <;> cases p1.testBit t <;> cases (p1 <<< 1).testBit t <;> cases p0.testBit t <;> rfl

private lemma runStep_spec (d W n j p0 p1 p2 acc : ℕ) (s : List ℕ)
    (hn : j + n = W)
    (hsort : s.Pairwise (· < ·))
    (hs_ge : ∀ x ∈ s, j ≤ x)
    (hs_lt : ∀ x ∈ s, x < W)
    (h0 : ∀ t < W, (reflect (d + j) (A (d + j + 2))).coeff t = bitZ (p0.testBit t))
    (h1 : ∀ t < W, (reflect (d + j + 1) (A (d + j + 3))).coeff t = bitZ (p1.testBit t))
    (h2 : ∀ t < W, (reflect (d + j + 2) (A (d + j + 4))).coeff t = bitZ (p2.testBit t))
    (i : ℕ) (hi : i < W) :
    ((s.map fun m => A (d + m + 2)).sum).coeff (d + i) + bitZ (acc.testBit (W - 1 - i)) =
      bitZ ((runStep W (2 ^ W - 1) n j p0 p1 p2 acc s).testBit (W - 1 - i)) := by
  induction n generalizing j p0 p1 p2 acc s with
  | zero =>
    have hs_nil : s = [] := by
      cases s with
      | nil => rfl
      | cons x xs =>
        have h1 := hs_ge x (by simp)
        have h2 := hs_lt x (by simp)
        omega
    subst hs_nil
    simp [runStep]
  | succ n ih =>
    have hjW : j < W := by omega
    have h3 := step_poly_spec d W j p0 p1 p2 h0 h1 h2
    have hbit_cur : (A (d + j + 2)).coeff (d + i) =
        bitZ ((p0 <<< (W - 1 - j)).testBit (W - 1 - i)) := by
      by_cases hij : i ≤ j
      · have hr := h0 (j - i) (by omega)
        rw [coeff_reflect, revAt_le (by omega), show d + j - (j - i) = d + i by omega] at hr
        rw [hr, Nat.testBit_shiftLeft]
        simp only [show W - 1 - j ≤ W - 1 - i by omega, decide_true, Bool.true_and,
          show W - 1 - i - (W - 1 - j) = j - i by omega]
      · rw [coeff_eq_zero_of_natDegree_lt ((row_degree (d + j)).trans_lt (by omega))]
        rw [Nat.testBit_shiftLeft]
        have hnot : ¬ (W - 1 - j ≤ W - 1 - i) := by omega
        simp [hnot, bitZ]
    cases s with
    | nil =>
      simp only [runStep, List.map_nil, List.sum_nil, coeff_zero, zero_add]
      have hih := ih (j + 1) p1 p2 ((p2 ^^^ p1 ^^^ (p1 <<< 1) ^^^ p0) &&& (2 ^ W - 1)) acc []
        (by omega) List.Pairwise.nil (by simp) (by simp)
        (by simpa only [Nat.add_assoc] using h1)
        (by simpa only [Nat.add_assoc] using h2)
        (by simpa only [Nat.add_assoc] using h3)
      simpa only [List.map_nil, List.sum_nil, coeff_zero, zero_add] using hih
    | cons hd tl =>
      simp only [runStep]
      have hpw := List.pairwise_cons.mp hsort
      by_cases heq : hd = j
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, coeff_add]
        have hih := ih (hd + 1) p1 p2 ((p2 ^^^ p1 ^^^ (p1 <<< 1) ^^^ p0) &&& (2 ^ W - 1))
          (acc ^^^ (p0 <<< (W - 1 - hd))) tl
          (by omega) hpw.2
          (fun x hx => by have := hpw.1 x hx; omega)
          (fun x hx => hs_lt x (List.mem_cons_of_mem _ hx))
          (by simpa only [Nat.add_assoc] using h1)
          (by simpa only [Nat.add_assoc] using h2)
          (by simpa only [Nat.add_assoc] using h3)
        rw [← hih, hbit_cur, Nat.testBit_xor, ← bitZ_xor]
        abel
      · have hne : (hd == j) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hs_ge' : ∀ x ∈ hd :: tl, j + 1 ≤ x := by
          intro x hx
          have hxj : j ≤ x := hs_ge x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · have hlt : hd < x := hpw.1 x hx'
            have hhdj : j ≤ hd := hs_ge hd (List.mem_cons_self ..)
            omega
        exact ih (j + 1) p1 p2 ((p2 ^^^ p1 ^^^ (p1 <<< 1) ^^^ p0) &&& (2 ^ W - 1)) acc (hd :: tl)
          (by omega) hsort hs_ge' hs_lt
          (by simpa only [Nat.add_assoc] using h1)
          (by simpa only [Nat.add_assoc] using h2)
          (by simpa only [Nat.add_assoc] using h3)

private lemma fast_band_pivot (k W r p0 p1 p2 : ℕ) (s : List ℕ)
    (hWpos : 0 < W) (hW : 3 * (W - 1) + 2 < 2 ^ k)
    (hsort : isSortedLt s = true)
    (hlt : s.all (fun x => x < W) = true)
    (hi0 : checkInitAux (2 ^ k) r 0 p0 W = true)
    (hi1 : checkInitAux (2 ^ k) r 1 p1 W = true)
    (hi2 : checkInitAux (2 ^ k) r 2 p2 W = true)
    (hrun : (runStep W (2 ^ W - 1) W 0 p0 p1 p2 0 s &&& (2 ^ W - 1)) = 2 ^ (W - 1))
    (d : ℕ) (hd : d % 2 ^ k = r) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  have init_ok (j : ℕ) (pj : ℕ) (hchk : checkInitAux (2 ^ k) r j pj W = true) :
      ∀ t < W, (reflect (d + j) (A (d + j + 2))).coeff t = bitZ (pj.testBit t) := by
    intro t ht
    rw [reflected_coeff, choose_bits, and_small_pow2 k (3 * t + 2) _ (by omega)]
    have hmod : (d + j + t + 2) % 2 ^ k = (r + j + t + 2) % 2 ^ k := by
      rw [← hd]
      have : (d % 2 ^ k + (j + t + 2)) % 2 ^ k = (d + (j + t + 2)) % 2 ^ k := by
        simp [Nat.add_mod]
      simpa only [Nat.add_assoc] using this.symm
    rw [hmod, checkInitAux_sound (2 ^ k) r j pj W hchk t ht]
    by_cases hc : (3 * t + 2) &&& ((r + j + t + 2) % 2 ^ k) = 3 * t + 2 <;> simp [hc, bitZ]
  have hs_lt : ∀ x ∈ s, x < W := fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hlt x hx)
  let p := (s.map fun m => A (d + m + 2)).sum
  have hp : p ∈ Submodule.span (ZMod 2) (Set.range A) := by
    change (s.map _).sum ∈ _
    apply list_sum_mem
    intro q hq
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hq
    exact Submodule.subset_span (Set.mem_range_self _)
  have band (i : ℕ) (hi : i < W) : p.coeff (d + i) = if i = 0 then 1 else 0 := by
    have hspec := runStep_spec d W W 0 p0 p1 p2 0 s (by omega)
      (isSortedLt_sound s hsort) (fun _ _ => Nat.zero_le _) hs_lt
      (init_ok 0 p0 hi0) (init_ok 1 p1 hi1) (init_ok 2 p2 hi2) i hi
    simp only [Nat.zero_testBit, bitZ, Bool.false_eq_true, ↓reduceIte, add_zero] at hspec
    rw [show p = (s.map fun m => A (d + m + 2)).sum from rfl, hspec]
    have hmask := testBit_mask W (runStep W (2 ^ W - 1) W 0 p0 p1 p2 0 s) (W - 1 - i) (by omega)
    rw [← hmask, hrun, Nat.testBit_two_pow]
    by_cases hi0' : i = 0
    · simp [hi0']
    · have : W - 1 ≠ W - 1 - i := by omega
      simp [hi0', this]
  have hd0 : p.coeff d = 1 := by simpa using band 0 hWpos
  have above (m : ℕ) (hm : d < m) : p.coeff m = 0 := by
    by_cases near : m - d < W
    · have h := band (m - d) near
      simpa only [show d + (m - d) = m by omega, if_neg (by omega : ¬ m - d = 0)] using h
    · dsimp only [p]
      rw [coeff_list_sum_map]
      apply List.sum_eq_zero
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      have hjW : j < W := hs_lt j hj
      apply coeff_eq_zero_of_natDegree_lt ((row_degree (d + j)).trans_lt ?_)
      omega
  have hdeg : p.natDegree = d :=
    le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr above)
      (le_natDegree_of_ne_zero (by rw [hd0]; decide))
  refine ⟨p, hp, ?_, hdeg⟩
  change p.coeff p.natDegree = 1
  rwa [hdeg]


private lemma pivot_k10_26 (d : ℕ) (hd : d % 1024 = 26) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 10 202 26
    (0x2c0e) (0x404) (0x6403)
    [2,3,7,10,11,14,16,18,22,23,24,27,28,29,32,33,35,38,43,45,47,48,52,54,59,60,61,63,72,81,85,92,93,96,97,99,103,109,120,125,129,132,148,153,157,161,164,168,173,181,184,189,193,197,201]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k10_282 (d : ℕ) (hd : d % 1024 = 282) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 10 202 282
    (0x2c0e0000000e2c2000000000000000002c0e) (0x40400000004040000000000000000000404) (0x640300000003646000000000000000006403)
    [3,7,10,11,14,15,17,18,19,22,24,27,28,31,33,35,38,43,45,47,48,54,59,60,63,65,71,81,84,88,89,92,93,96,97,99,120,125,129,132,148,153,157,161,164,168,173,181,184,189,193,197,201]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k10_538 (d : ℕ) (hd : d % 1024 = 538) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 10 202 538
    (0xe00002c000000000000000000000000000000000000002c0e) (0x4000004000000000000000000000000000000000000000404) (0x3000064000000000000000000000000000000000000006403)
    [2,3,7,10,11,13,14,16,17,18,22,23,27,28,32,35,38,43,45,47,48,52,54,59,60,61,63,72,81,85,92,93,96,97,99,103,109,120,125,129,132,148,153,157,161,164,168,173,181,184,189,193,197,201]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k10_794 (d : ℕ) (hd : d % 1024 = 794) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 10 202 794
    (0xe00002c0000002c0e0000000e2c2000000000000000002c0e) (0x4000004000000040400000004040000000000000000000404) (0x3000064000000640300000003646000000000000000006403)
    [3,7,10,11,13,14,15,18,19,22,27,28,29,31,35,38,43,45,47,48,54,59,60,63,65,71,81,84,88,89,92,93,96,97,99,120,125,129,132,148,153,157,161,164,168,173,181,184,189,193,197,201]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_58 (d : ℕ) (hd : d % 2048 = 58) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 485 58
    (0x2c20000e) (0x4000004) (0x64600003)
    [3,7,10,12,13,14,16,17,18,23,27,28,29,30,33,34,35,38,39,40,42,44,47,48,54,56,57,60,61,62,63,64,65,66,71,74,75,76,78,79,80,82,86,87,91,93,96,97,102,103,108,111,112,113,116,119,125,135,136,141,145,151,152,157,165,171,172,174,176,177,178,188,331,332,334,336,337,338,348,356,459,460,462,464,465,466,476,484]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_314 (d : ℕ) (hd : d % 2048 = 314) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 485 314
    (0x2c20000e000000002c200000000000002c20000e) (0x400000400000000040000000000000004000004) (0x6460000300000000646000000000000064600003)
    [2,6,11,15,17,23,28,29,39,42,43,46,49,50,51,52,55,57,59,60,62,63,64,65,66,67,74,77,79,80,81,86,87,93,94,95,98,99,102,103,106,107,108,110,113,116,117,118,119,121,122,125,126,127,128,130,132,134,138,140,142,143,146,150,152,156,157,158,159,162,163,165,166,167,173,175,176,177,179,181,182,188,190,191,194,195,204,211,214,220,221,222,226,232,234,236,239,241,242,244,246,247,248,250,252,254,255,256,258,262,266,267,269,271,272,278,279,286,287,290,291,292,294,295,299,300,301,302,303,306,307,309,310,318,319,322,323,332,337,339,342,343,347,351,352,355,359,360,365,369,377,385,395,396,398,400,402,405,412,420,459,460,462,464,465,466,476,484]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_1082 (d : ℕ) (hd : d % 2048 = 1082) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 485 1082
    (0xe2c202c002c20000e000000002c2000000000000000000000000000000000000000000000000000000000000000000000000000002c20000e) (0x40400040004000004000000000400000000000000000000000000000000000000000000000000000000000000000000000000000004000004) (0x36460640064600003000000006460000000000000000000000000000000000000000000000000000000000000000000000000000064600003)
    [2,7,10,11,13,14,17,18,22,23,27,28,29,32,39,40,42,44,48,51,55,60,63,67,74,76,77,79,80,81,83,87,92,95,97,99,102,103,104,108,111,112,120,121,125,132,139,140,141,142,144,146,151,152,156,157,164,165,171,172,174,176,177,178,188,331,332,334,336,337,338,348,356,459,460,462,464,465,466,476,484]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_1338 (d : ℕ) (hd : d % 2048 = 1338) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 485 1338
    (0x2c20000e000000002c20000000000000000000000000000000000000000000002c20000e000000002c200000000000002c20000e) (0x4000004000000000400000000000000000000000000000000000000000000000400000400000000040000000000000004000004) (0x64600003000000006460000000000000000000000000000000000000000000006460000300000000646000000000000064600003)
    [11,12,13,17,27,28,30,31,34,38,42,43,46,47,49,50,54,55,59,60,61,63,65,71,74,76,79,81,83,87,91,94,96,98,100,102,103,104,106,107,108,110,117,118,120,122,125,126,127,128,130,134,135,136,138,139,143,144,145,150,152,157,158,159,162,163,164,165,166,167,173,175,176,177,179,181,182,188,190,191,194,195,204,211,214,220,221,222,226,232,234,236,239,241,242,244,246,247,248,250,252,254,255,256,258,262,266,267,269,271,272,278,279,286,287,290,291,292,294,295,299,300,301,302,303,306,307,309,310,318,319,322,323,332,337,339,342,343,347,351,352,355,359,360,365,369,377,385,395,396,398,400,402,405,412,420,459,460,462,464,465,466,476,484]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_90 (d : ℕ) (hd : d % 2048 = 90) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 485 90
    (0x2c0e2c202c0e) (0x40404000404) (0x640364606403)
    [2,3,6,10,11,17,24,27,30,35,38,39,45,46,47,48,49,50,51,61,64,65,71,76,81,84,88,89,100,107,108,109,110,111,114,118,119,120,123,124,125,127,129,131,133,135,136,140,144,148,151,153,156,157,160,167,171,172,173,174,175,176,178,182,187,188,191,193,195,199,200,204,208,209,217,220,221,224,237,240,244,260,292,305,311,328,337,340,345,356,433,439,456,465,468,473,484]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_1114 (d : ℕ) (hd : d % 2048 = 1114) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 485 1114
    (0xe2c202c0e00002c0e2c200000000000000000000000000000000000000000000000000000000000000000000000002c0e2c202c0e) (0x404000404000004040400000000000000000000000000000000000000000000000000000000000000000000000000040404000404) (0x364606403000064036460000000000000000000000000000000000000000000000000000000000000000000000000640364606403)
    [2,3,6,10,11,17,24,27,30,35,38,39,45,46,47,48,50,51,55,61,64,65,71,72,76,88,107,108,109,110,111,114,118,119,120,123,124,125,127,129,131,133,135,136,140,144,148,151,153,156,157,160,167,171,172,173,174,175,176,177,178,182,183,187,188,191,193,195,199,204,208,212,220,221,224,228,237,240,244,260,292,305,311,328,337,340,345,356,433,439,456,465,468,473,484]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_154 (d : ℕ) (hd : d % 4096 = 154) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 714 154
    (0x2c0e00002c0000002c0e) (0x4040000040000000404) (0x64030000640000006403)
    [10,11,14,15,19,22,28,29,31,32,33,34,39,43,45,49,51,63,64,67,71,75,78,79,81,82,83,84,86,88,91,92,97,99,102,103,108,111,112,118,119,123,124,125,127,131,136,140,141,145,147,148,150,151,153,155,156,157,159,160,167,173,174,175,177,178,188,189,192,193,195,198,199,200,204,205,207,211,215,216,223,224,230,231,235,237,238,239,242,243,246,248,251,252,253,255,259,263,268,269,271,275,277,278,279,281,283,284,285,291,294,295,296,300,303,304,308,309,311,312,319,321,323,325,327,335,337,340,345,349,351,355,363,364,365,366,370,374,379,380,383,385,387,391,396,397,401,403,404,406,407,408,411,412,413,417,419,422,428,432,436,439,440,447,451,452,453,461,463,465,468,477,479,483,487,495,513,519,525,548,551,557,561,565,567,568,573,581,585,593,597,599,609,612,615,621,625,631,641,657,661,663,673,679,685,689,696,701,705,709,713]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_1178 (d : ℕ) (hd : d % 4096 = 1178) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 714 1178
    (0x2c0e00002c0000002c0e000000000000000000000000000000000000000e2c2000000000000000000000000000000000000000000000000000000000000000002c0e00002c0000002c0e) (0x404000004000000040400000000000000000000000000000000000000040400000000000000000000000000000000000000000000000000000000000000000004040000040000000404) (0x6403000064000000640300000000000000000000000000000000000000036460000000000000000000000000000000000000000000000000000000000000000064030000640000006403)
    [2,6,7,10,11,14,15,16,19,23,27,29,31,34,35,38,39,43,44,48,54,59,61,63,65,67,68,71,75,77,78,79,80,82,85,86,89,91,92,93,96,97,99,102,103,107,110,111,113,114,115,118,123,125,127,128,129,131,135,136,143,144,147,151,152,157,161,166,167,172,173,174,178,179,188,189,191,192,193,196,197,198,199,200,204,209,211,212,215,216,221,224,227,228,230,235,237,238,241,242,243,246,247,248,251,252,253,255,259,268,271,273,275,278,281,283,284,285,289,291,292,294,295,296,300,303,304,308,312,319,323,325,327,335,340,341,343,345,349,351,353,355,359,363,364,366,370,374,379,380,383,385,387,391,396,397,401,403,404,406,407,408,411,412,413,417,419,422,428,432,436,439,440,447,451,452,453,461,463,465,468,477,479,483,487,495,513,519,525,548,551,557,561,565,567,568,573,581,585,593,597,599,609,612,615,621,625,631,641,657,661,663,673,679,685,689,696,701,705,709,713]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_2202 (d : ℕ) (hd : d % 4096 = 2202) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 714 2202
    (0xe00002c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c0e00002c0000002c0e) (0x400000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004040000040000000404) (0x300006400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064030000640000006403)
    [3,10,11,14,15,17,19,22,24,28,31,32,34,39,43,45,49,51,63,64,67,71,75,78,79,81,82,83,84,86,88,91,92,97,99,102,103,108,111,112,118,119,123,124,125,127,131,136,140,141,145,147,148,150,151,153,155,156,157,159,160,167,173,174,175,177,178,188,189,192,193,195,198,199,200,204,205,207,211,215,216,223,224,230,231,235,237,238,239,242,243,246,248,251,252,253,255,259,263,268,269,271,275,277,278,279,281,283,284,285,291,294,295,296,300,303,304,308,309,311,312,319,321,323,325,327,335,337,340,345,349,351,355,363,364,365,366,370,374,379,380,383,385,387,391,396,397,401,403,404,406,407,408,411,412,413,417,419,422,428,432,436,439,440,447,451,452,453,461,463,465,468,477,479,483,487,495,513,519,525,548,551,557,561,565,567,568,573,581,585,593,597,599,609,612,615,621,625,631,641,657,661,663,673,679,685,689,696,701,705,709,713]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_3226 (d : ℕ) (hd : d % 4096 = 3226) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 714 3226
    (0xe00002c00000000000000000000002c0e00002c0000002c0e000000000000000000000000000000000000000e2c2000000000000000000000000000000000000000000000000000000000000000002c0e00002c0000002c0e) (0x400000400000000000000000000000404000004000000040400000000000000000000000000000000000000040400000000000000000000000000000000000000000000000000000000000000000004040000040000000404) (0x300006400000000000000000000006403000064000000640300000000000000000000000000000000000000036460000000000000000000000000000000000000000000000000000000000000000064030000640000006403)
    [2,3,6,7,10,11,14,15,16,17,19,23,24,27,31,33,34,35,38,39,43,44,48,54,59,61,63,65,67,68,71,75,77,78,79,80,82,85,86,89,91,92,93,96,97,99,102,103,107,110,111,113,114,115,118,123,125,127,128,129,131,135,136,143,144,147,151,152,157,161,166,167,172,173,174,178,179,188,189,191,192,193,196,197,198,199,200,204,209,211,212,215,216,221,224,227,228,230,235,237,238,241,242,243,246,247,248,251,252,253,255,259,268,271,273,275,278,281,283,284,285,289,291,292,294,295,296,300,303,304,308,312,319,323,325,327,335,340,341,343,345,349,351,353,355,359,363,364,366,370,374,379,380,383,385,387,391,396,397,401,403,404,406,407,408,411,412,413,417,419,422,428,432,436,439,440,447,451,452,453,461,463,465,468,477,479,483,487,495,513,519,525,548,551,557,561,565,567,568,573,581,585,593,597,599,609,612,615,621,625,631,641,657,661,663,673,679,685,689,696,701,705,709,713]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_346 (d : ℕ) (hd : d % 4096 = 346) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 982 346
    (0x2c0e2c202c0e00002c0e2c20000000002c0e2c202c0e) (0x4040400040400000404040000000000040404000404) (0x64036460640300006403646000000000640364606403)
    [2,6,7,10,13,16,18,19,24,28,33,34,38,44,45,46,48,49,50,51,54,55,59,60,67,70,72,76,81,86,88,89,92,95,96,97,99,100,107,108,110,111,113,114,116,119,124,125,127,128,131,132,136,139,144,145,146,147,151,152,155,157,161,162,163,171,172,173,175,176,177,178,183,187,189,192,193,195,198,200,211,212,219,220,221,224,230,236,237,238,239,241,242,244,246,251,252,253,256,257,259,261,262,263,264,268,271,272,277,281,287,289,294,300,307,310,311,312,315,317,319,320,321,323,327,333,335,337,340,343,344,353,359,360,367,368,371,373,374,375,376,379,381,383,384,387,389,391,393,397,404,407,420,429,432,433,438,439,443,447,454,455,456,459,460,461,464,465,466,468,470,473,481,482,483,484,493,495,498,499,503,504,507,509,511,512,513,516,518,520,523,525,528,533,534,535,536,539,540,543,544,545,547,550,551,555,561,563,566,571,573,575,576,577,579,580,583,584,585,589,593,596,597,601,605,609,612,616,624,625,627,629,630,632,635,637,639,640,641,643,645,647,648,649,653,657,661,685,687,689,691,704,705,707,710,712,715,716,720,722,726,727,738,739,743,754,755,759,763,767,768,769,772,773,774,776,779,781,784,785,789,790,792,795,796,799,800,803,806,807,811,819,822,823,827,829,831,832,835,836,839,840,845,849,852,853,857,861,865,868,872,880,881,883,885,886,888,891,893,895,896,897,899,901,903,904,905,909,913,917,941,944,945,947,950,955,959,960,963,967,968,973,977,981]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_2394 (d : ℕ) (hd : d % 4096 = 2394) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 982 2394
    (0x2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c0e2c202c0e00002c0e2c20000000002c0e2c202c0e) (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004040400040400000404040000000000040404000404) (0x6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064036460640300006403646000000000640364606403)
    [2,10,14,16,17,18,19,22,24,28,31,33,34,38,45,46,48,49,51,54,55,63,65,75,80,82,84,86,87,89,91,92,97,98,99,103,107,108,110,111,112,116,118,124,125,127,128,129,133,134,135,136,141,144,146,151,155,156,157,161,162,163,166,167,171,174,176,179,187,188,189,192,193,195,198,205,211,212,216,217,219,220,224,225,230,236,238,239,240,242,243,244,252,253,255,257,261,262,268,269,271,272,273,281,287,289,294,300,301,304,305,311,312,317,321,328,335,340,341,343,344,353,359,360,367,368,371,373,374,375,376,379,381,383,384,387,389,391,393,397,404,407,420,429,432,433,438,439,443,447,454,455,456,459,460,461,464,465,466,468,470,473,481,482,483,484,493,495,498,499,503,504,507,509,511,512,513,516,518,520,523,525,528,533,534,535,536,539,540,543,544,545,547,550,551,555,561,563,566,571,573,575,576,577,579,580,583,584,585,589,593,596,597,601,605,609,612,616,624,625,627,629,630,632,635,637,639,640,641,643,645,647,648,649,653,657,661,685,687,689,691,704,705,707,710,712,715,716,720,722,726,727,738,739,743,754,755,759,763,767,768,769,772,773,774,776,779,781,784,785,789,790,792,795,796,799,800,803,806,807,811,819,822,823,827,829,831,832,835,836,839,840,845,849,852,853,857,861,865,868,872,880,881,883,885,886,888,891,893,895,896,897,899,901,903,904,905,909,913,917,941,944,945,947,950,955,959,960,963,967,968,973,977,981]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_218 (d : ℕ) (hd : d % 4096 = 218) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 1333 218
    (0x2c0e2c2000000000000e2c202c0e) (0x404040000000000000404000404) (0x6403646000000000000364606403)
    [3,6,7,10,15,16,17,18,23,24,29,32,38,44,46,47,48,49,51,55,61,66,75,79,81,82,83,87,89,91,93,94,95,96,97,98,99,102,107,112,116,119,123,128,129,132,134,141,148,149,156,159,160,163,166,171,173,175,178,179,182,184,188,189,192,193,196,200,209,210,212,214,215,216,217,223,224,226,227,232,236,237,238,239,241,243,247,248,251,252,256,259,264,265,268,269,271,272,273,277,280,283,284,287,291,295,299,301,303,304,306,315,316,317,319,321,323,327,328,333,337,338,342,344,351,354,355,358,363,365,366,368,369,371,374,380,385,389,395,396,397,400,406,407,411,412,413,415,416,417,419,427,428,431,433,435,439,440,452,456,463,464,465,467,469,472,473,480,484,487,489,493,495,499,501,502,503,504,507,511,512,513,515,517,519,521,525,528,529,531,536,545,547,559,563,575,579,584,587,596,600,601,603,605,614,619,620,624,626,630,636,637,640,644,645,646,647,648,651,652,653,656,657,662,667,671,673,678,679,680,683,684,688,691,692,694,695,699,701,703,704,705,707,711,717,725,729,749,752,753,755,758,763,767,768,771,775,776,784,785,788,789,813,816,819,822,823,827,829,832,839,840,843,849,851,855,856,857,859,864,865,867,870,875,876,877,879,882,883,884,886,892,896,900,902,907,908,909,912,913,918,923,927,929,934,939,940,941,947,950,951,955,957,959,960,961,963,967,973,981,985,1009,1011,1012,1014,1019,1023,1024,1027,1031,1032,1040,1041,1044,1045,1069,1072,1073,1075,1078,1083,1087,1088,1091,1095,1096,1101,1105,1109,1197,1200,1204,1325,1328,1332]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_2266 (d : ℕ) (hd : d % 4096 = 2266) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 1333 2266
    (0x2c0e2c2000000000000e2c202c0e0000000000000000000000000000000000000000000000000000000e2c202c0e00002c0e2c20000000002c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c0e2c2000000000000e2c202c0e) (0x4040400000000000004040004040000000000000000000000000000000000000000000000000000000404000404000004040400000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404040000000000000404000404) (0x64036460000000000003646064030000000000000000000000000000000000000000000000000000000364606403000064036460000000006400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006403646000000000000364606403)
    [2,3,6,7,10,13,15,19,24,31,32,34,35,39,44,45,47,50,51,54,55,59,63,66,70,71,72,77,79,80,86,87,88,89,91,94,95,97,102,103,107,111,114,125,127,129,133,135,139,144,145,149,150,153,155,157,160,176,178,182,183,184,188,189,192,199,205,208,209,210,211,213,214,216,221,223,226,228,231,238,239,245,246,252,253,255,256,257,261,263,264,268,269,271,273,276,280,281,283,284,285,287,288,291,295,299,304,306,307,311,315,316,317,331,337,338,340,342,345,347,351,354,355,359,365,366,367,369,370,372,375,385,388,389,390,392,397,400,404,407,409,412,419,422,429,431,433,438,440,443,445,447,448,449,451,452,455,456,461,463,464,465,467,472,480,484,487,489,495,496,497,501,503,504,513,517,520,521,525,531,532,533,536,545,547,557,559,560,561,566,571,576,583,587,589,593,596,597,600,601,603,605,614,619,620,624,626,630,636,637,640,644,645,646,647,648,651,652,653,656,657,662,667,671,673,678,679,680,683,684,685,691,694,695,699,701,703,704,705,707,711,717,725,729,749,752,753,755,758,763,767,768,771,775,776,784,785,788,789,813,816,819,822,823,827,829,832,839,840,843,849,851,855,856,857,859,864,865,867,870,875,876,877,879,882,883,884,886,892,896,900,902,907,908,909,912,913,918,923,927,929,934,939,940,941,947,950,951,955,957,959,960,961,963,967,973,981,985,1009,1011,1012,1014,1019,1023,1024,1027,1031,1032,1040,1041,1044,1045,1069,1072,1073,1075,1078,1083,1087,1088,1091,1095,1096,1101,1105,1109,1197,1200,1204,1325,1328,1332]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

def H1 : Prop := ∀ d : ℕ, d % 64 = 26 →
  d % 256 ≠ 26 →
  d % 1024 ∉ ({90, 154} : Finset ℕ) →
  d % 2048 ∉ ({218, 346} : Finset ℕ) →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

def H2 : Prop := ∀ d : ℕ, d % 64 = 58 →
  d % 1024 ∉ ({58, 314} : Finset ℕ) →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

def H3 : Prop := ∀ d : ℕ, d % 64 = 42 →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

theorem main : H1 → H2 → H3 → OMA.R_mo_330240_R2_H1_R1.H1 := by
  intro h1 h2 h3 d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with h26 | h42 | h58
  · by_cases c256 : d % 256 = 26
    · have hc : d % 1024 = 26 ∨ d % 1024 = 282 ∨ d % 1024 = 538 ∨ d % 1024 = 794 := by omega
      rcases hc with h | h | h | h
      · exact pivot_k10_26 d h
      · exact pivot_k10_282 d h
      · exact pivot_k10_538 d h
      · exact pivot_k10_794 d h
    · by_cases c90 : d % 1024 = 90
      · have hc : d % 2048 = 90 ∨ d % 2048 = 1114 := by omega
        rcases hc with h | h
        · exact pivot_k11_90 d h
        · exact pivot_k11_1114 d h
      · by_cases c154 : d % 1024 = 154
        · have hc : d % 4096 = 154 ∨ d % 4096 = 1178 ∨ d % 4096 = 2202 ∨ d % 4096 = 3226 := by omega
          rcases hc with h | h | h | h
          · exact pivot_k12_154 d h
          · exact pivot_k12_1178 d h
          · exact pivot_k12_2202 d h
          · exact pivot_k12_3226 d h
        · by_cases c218 : d % 2048 = 218
          · have hc : d % 4096 = 218 ∨ d % 4096 = 2266 := by omega
            rcases hc with h | h
            · exact pivot_k12_218 d h
            · exact pivot_k12_2266 d h
          · by_cases c346 : d % 2048 = 346
            · have hc : d % 4096 = 346 ∨ d % 4096 = 2394 := by omega
              rcases hc with h | h
              · exact pivot_k12_346 d h
              · exact pivot_k12_2394 d h
            · apply h1 d h26 c256
              · simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
              · simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · exact h3 d h42
  · by_cases c58 : d % 1024 = 58
    · have hc : d % 2048 = 58 ∨ d % 2048 = 1082 := by omega
      rcases hc with h | h
      · exact pivot_k11_58 d h
      · exact pivot_k11_1082 d h
    · by_cases c314 : d % 1024 = 314
      · have hc : d % 2048 = 314 ∨ d % 2048 = 1338 := by omega
        rcases hc with h | h
        · exact pivot_k11_314 d h
        · exact pivot_k11_1338 d h
      · apply h2 d h58
        simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

end OMA.R_mo_330240_R2_H1_R1_H1_R1
