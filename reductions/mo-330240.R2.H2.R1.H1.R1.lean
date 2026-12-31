import OMAReductions.R_mo_330240_R2_H2_R1

/-!
Reduce OMA.R_mo_330240_R2_H2_R1.H1 (the 5 residue classes {123, 171, 187, 235, 251} mod 256)
by proving unconditional monic pivots for 18 residue classes via an O(W) reflected
three-term recurrence certificate over GF(2) (reusing fast_band_pivot from
reductions/mo-330240.R2.H1.R1.H1.R1.lean):

- mod 2048 (k = 11, W = 424): {171, 427, 1195, 1451} — closes d % 1024 in {171, 427} (50% of 171 mod 256)
- mod 2048 (k = 11, W = 660): {123, 1147} — closes d % 1024 = 123 (25% of 123 mod 256)
- mod 4096 (k = 12, W = 916): {235, 2283} — closes d % 2048 = 235 (12.5% of 235 mod 256)
- mod 4096 (k = 12, W = 1224): {635, 2683, 187, 2235} — closes d % 2048 in {635, 187}
- mod 4096 (k = 12, W = 1333): {251, 2299} — closes d % 2048 = 251 (12.5% of 251 mod 256)
- mod 8192 (k = 13, W = 1704): {683, 1707, 4779, 5803} — closes d % 4096 in {683, 1707} (extra 12.5% of 171 mod 256)

Altogether this closes 44/160 (27.5%) of the parent hypothesis (62.5% of 171 mod 256,
37.5% of 123 mod 256, and 12.5% each of 187, 235, 251 mod 256), and splits the remainder into:
- H1: remaining d % 256 in {123, 171}
- H2: remaining d % 256 in {187, 235}
- H3: remaining d % 256 = 251 (the 2^k - 5 core)
-/

namespace OMA.R_mo_330240_R2_H2_R1_H1_R1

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

private lemma pivot_k11_171 (d : ℕ) (hd : d % 2048 = 171) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 424 171
    (0x404040004040000040404) (0x6364630063640000636463) (0x4144410041440000414441)
    [1,5,13,14,16,17,21,26,27,29,31,32,33,43,44,47,54,55,59,63,67,70,72,75,76,79,86,92,94,96,101,106,111,118,119,123,126,130,131,134,135,136,139,140,143,156,159,163,179,211,224,230,247,254,255,258,262,263,270,271,272,274,286,287,288,290,291,294,295,352,358,375,382,383,386,390,391,398,399,400,402,414,415,416,418,419,422,423]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_427 (d : ℕ) (hd : d % 2048 = 427) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 424 427
    (0x40404000404000000000000000000000404040004040000040404) (0x636463006364000000000000000000000364630063640000636463) (0x414441004144000000000000000000000144410041440000414441)
    [1,10,13,14,15,17,18,22,26,28,29,31,33,38,43,47,48,51,54,55,62,63,66,67,72,78,82,90,91,92,93,95,96,97,98,101,102,106,107,108,112,124,126,127,128,131,133,135,138,140,146,149,150,155,158,160,163,165,166,170,172,175,176,182,183,192,198,199,207,208,220,222,223,224,226,240,246,252,262,263,268,275,278,284,288,295,300,304,308,312,318,319,320,322,323,326,327,328,334,335,336,338,382,383,384,386,387,390,391,392,398,399,400,402,403,414,415,416,418,419,422,423]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_1195 (d : ℕ) (hd : d % 2048 = 1195) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 424 1195
    (0x404040004040000040404) (0x60000000000000000000000000000000000000000000000000000000000000006364630063640000636463) (0x40000000000000000000000000000000000000000000000000000000000000004144410041440000414441)
    [1,5,13,14,16,17,21,26,27,29,31,33,38,43,44,47,54,59,62,66,67,71,72,75,76,78,80,82,86,92,94,96,101,106,111,118,119,123,126,130,131,134,135,136,139,140,143,156,159,163,179,211,224,230,247,254,255,258,262,263,270,271,272,274,286,287,288,290,291,294,295,352,358,375,382,383,386,390,391,398,399,400,402,414,415,416,418,419,422,423]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_1451 (d : ℕ) (hd : d % 2048 = 1451) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 424 1451
    (0x40404000404000000000000000000000404040004040000040404) (0x60000000000000000000000000000000636463006364000000000000000000000364630063640000636463) (0x40000000000000000000000000000000414441004144000000000000000000000144410041440000414441)
    [1,10,13,14,15,17,18,22,26,28,29,31,33,38,43,47,48,51,54,55,64,70,71,79,80,90,91,92,93,95,96,97,98,101,102,106,107,108,112,124,126,127,128,131,133,135,138,140,146,149,150,155,158,160,163,165,166,170,172,175,176,182,183,192,198,199,207,208,220,222,223,224,226,240,246,252,262,263,268,275,278,284,288,295,300,304,308,312,318,319,320,322,323,326,327,328,334,335,336,338,382,383,384,386,387,390,391,392,398,399,400,402,403,414,415,416,418,419,422,423]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_123 (d : ℕ) (hd : d % 2048 = 123) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 660 123
    (0x400040000000004) (0x6460640000000003) (0x4440440000000001)
    [2,9,11,13,14,16,18,21,22,26,28,34,37,38,39,42,44,45,46,51,53,58,59,60,62,65,74,78,81,85,86,91,94,95,96,99,100,101,103,107,110,112,113,118,119,120,128,129,130,133,134,138,139,141,144,145,146,150,154,158,159,160,162,166,167,170,171,174,175,177,182,184,188,190,193,194,197,198,202,203,206,210,211,213,218,219,220,222,230,235,236,239,240,246,247,251,252,256,258,267,270,271,277,278,279,282,284,287,288,291,298,300,306,309,310,312,318,320,322,323,325,326,327,330,334,335,339,340,341,343,346,348,350,354,358,360,367,371,372,375,380,383,384,398,399,400,405,410,415,423,426,431,432,434,437,438,440,444,446,450,453,454,458,462,469,474,478,480,482,484,486,492,500,503,508,511,512,524,527,531,535,540,544,564,580,588,591,595,652,655,659]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_1147 (d : ℕ) (hd : d % 2048 = 1147) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 660 1147
    (0x40004000000000400000000000000000000000000000004040004000400000000000000000000000000000000000000000000000000000000000000000000000400040000000004) (0x646064000000000300000000000000000000000000000003646064006460000000000000000000000000000000000000000000000000000000000000000000006460640000000003) (0x444044000000000100000000000000000000000000000001444044004440000000000000000000000000000000000000000000000000000000000000000000004440440000000001)
    [2,9,12,13,15,16,21,26,28,30,31,34,37,38,45,46,47,51,58,59,60,63,64,65,66,69,78,79,81,85,86,91,92,94,96,99,101,102,107,110,112,113,114,116,118,119,124,127,128,129,133,134,138,139,140,141,143,145,146,150,154,156,159,160,166,167,171,174,176,177,181,188,192,193,194,203,204,207,210,211,219,220,226,235,239,240,246,247,248,251,255,256,258,267,270,271,277,278,279,282,284,287,288,291,298,300,306,309,310,312,318,320,322,323,325,326,327,330,332,334,340,341,343,346,348,350,354,358,360,367,371,372,375,380,383,384,398,399,400,405,410,415,423,426,431,432,434,437,438,440,444,446,450,453,454,458,462,469,474,478,480,482,484,486,492,500,503,508,511,512,524,527,531,535,540,544,564,580,588,591,595,652,655,659]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_235 (d : ℕ) (hd : d % 4096 = 235) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 916 235
    (0x40400000000000000000000040404) (0x636400006000000000000000036463) (0x414400004000000000000000014441)
    [1,11,16,17,21,26,28,31,34,38,42,44,46,47,48,55,62,63,64,65,67,69,70,71,74,75,81,82,86,90,91,92,93,95,101,107,108,110,112,114,115,116,117,118,122,123,132,136,143,144,146,150,154,159,166,174,183,186,187,188,190,192,194,198,202,203,206,207,208,211,214,218,223,227,231,242,245,246,255,259,260,261,262,266,267,271,274,277,283,284,286,287,293,298,303,306,314,315,323,326,328,330,331,334,335,342,347,348,349,350,353,355,357,358,362,363,364,366,367,370,372,373,374,379,384,390,399,400,402,403,405,406,411,415,416,418,421,426,428,430,431,434,439,446,447,450,451,452,454,455,460,464,471,476,479,483,485,486,490,494,495,498,502,503,511,514,516,519,527,528,530,538,539,541,542,543,544,545,546,555,559,560,567,571,578,579,582,587,588,592,594,604,606,607,610,611,620,627,630,631,659,660,662,663,794,795,797,798,801,805,806,810,811,814,816,818,822,827,831,835,843,844,847,860,863,867,883,915]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_2283 (d : ℕ) (hd : d % 4096 = 2283) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 916 2283
    (0x40404000404000000000000040400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040400000000000000000000040404) (0x36463006364000060000000636400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000636400006000000000000000036463) (0x14441004144000040000000414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000414400004000000000000000014441)
    [1,12,15,16,17,21,27,28,29,33,34,42,43,44,46,47,48,62,63,65,69,70,71,72,74,75,81,82,86,90,91,92,93,95,101,107,108,110,112,114,115,116,117,118,122,123,132,136,143,144,146,150,154,159,166,174,183,186,187,188,190,192,194,198,202,203,206,207,208,211,214,218,223,227,231,242,245,246,255,259,260,261,262,266,267,271,274,277,282,284,285,287,289,294,299,302,303,304,310,314,319,326,328,330,332,334,342,347,349,350,351,353,357,358,362,363,364,366,367,370,371,372,373,374,379,384,390,399,400,402,405,406,411,415,416,418,421,426,428,430,431,434,439,446,447,450,451,452,454,455,460,464,471,476,479,483,485,486,490,494,495,498,502,503,511,514,516,519,527,528,530,538,539,541,542,543,544,545,546,555,559,560,567,571,578,579,582,587,588,592,594,604,606,607,610,611,620,627,630,631,659,660,662,663,794,795,797,798,801,805,806,810,811,814,816,818,822,827,831,835,843,844,847,860,863,867,883,915]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_635 (d : ℕ) (hd : d % 4096 = 635) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 1224 635
    (0x4000400000000040000000000000000040004000000000000000000000000000400040000000004) (0x64606400000000030000000000000000646064000000000000000000000000006460640000000003) (0x44404400000000010000000000000000444044000000000000000000000000004440440000000001)
    [5,6,10,11,12,14,15,17,18,22,31,32,34,37,39,43,46,48,51,56,58,59,63,64,66,70,74,76,77,78,79,80,82,85,92,94,95,96,101,102,103,106,110,112,114,116,118,123,124,133,141,142,144,146,155,157,161,166,169,170,172,179,182,183,185,186,189,190,191,195,197,198,201,203,206,207,208,211,218,219,220,221,223,225,230,231,234,235,236,237,239,240,241,244,245,246,247,248,251,252,253,255,256,257,259,261,266,269,270,271,273,277,282,283,288,295,300,302,306,307,308,312,316,320,325,331,335,337,339,343,346,347,351,352,355,358,362,364,366,368,371,372,375,383,384,390,394,396,399,401,402,406,413,414,415,417,418,422,423,425,426,427,430,431,434,435,437,439,440,441,443,444,445,446,448,450,453,454,457,458,460,462,464,465,467,469,474,476,477,478,479,480,481,484,485,492,493,497,498,499,500,502,503,504,506,507,509,512,513,518,523,524,525,526,527,529,530,533,538,539,540,550,551,556,558,566,567,574,575,578,579,581,587,588,590,593,595,598,599,602,603,604,607,608,611,612,614,615,616,618,631,632,636,639,640,650,652,656,657,666,667,668,671,674,677,683,684,686,691,694,698,700,707,710,714,716,718,719,720,721,723,725,726,731,734,735,739,740,741,746,747,748,752,754,757,758,762,764,768,773,774,778,779,783,784,786,787,790,791,796,800,806,807,812,814,815,820,824,830,831,832,834,835,839,846,848,851,853,854,858,862,863,866,868,870,876,878,880,883,886,887,888,892,896,902,908,910,912,914,917,922,926,927,928,930,934,935,942,943,944,946,947,950,956,958,959,960,962,963,966,972,975,979,981,983,986,988,990,991,994,998,1004,1007,1008,1010,1015,1016,1024,1030,1038,1043,1046,1047,1056,1062,1063,1064,1068,1072,1076,1080,1088,1092,1102,1103,1104,1106,1107,1108,1110,1116,1132,1136,1140,1142,1143,1166,1167,1170,1171,1174,1180,1196,1200,1204,1206,1207,1222,1223]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_2683 (d : ℕ) (hd : d % 4096 = 2683) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 1224 2683
    (0x400040000000000000000000000000004000400000000040000000000000000000000000000000000000000000000000400040000000004000000000000000004000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000400000000040000000000000000040004000000000000000000000000000400040000000004) (0x6460640000000000000000000000000064606400000000030000000000000000000000000000000000000000000000006460640000000003000000000000000064606400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064606400000000030000000000000000646064000000000000000000000000006460640000000003) (0x4440440000000000000000000000000044404400000000010000000000000000000000000000000000000000000000004440440000000001000000000000000044404400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044404400000000010000000000000000444044000000000000000000000000004440440000000001)
    [1,5,10,11,13,14,15,16,18,21,22,26,27,30,31,34,37,43,44,46,47,48,55,56,58,59,69,74,75,76,77,80,81,83,85,86,90,91,94,96,99,100,101,102,103,110,112,115,116,119,120,123,127,128,130,133,138,141,144,145,149,150,157,160,161,162,165,169,171,172,174,175,176,179,181,182,183,185,189,192,201,208,209,211,213,218,220,221,222,225,227,229,230,237,239,241,243,248,250,251,253,255,256,257,259,267,268,269,270,273,277,279,282,283,284,288,295,303,306,307,308,310,311,312,316,318,319,320,322,323,325,326,331,337,338,339,340,341,343,347,348,350,352,354,355,356,362,364,368,375,376,380,383,394,396,398,401,402,406,412,413,415,416,417,423,425,427,431,432,434,438,439,441,443,445,446,448,450,454,457,459,460,465,467,470,476,477,481,482,485,486,487,493,495,497,498,500,504,506,507,509,512,513,518,523,525,527,529,533,534,538,539,550,551,558,560,564,574,575,578,579,581,582,583,587,588,590,593,595,598,599,602,603,604,607,608,611,612,614,615,616,618,631,632,636,639,640,650,652,656,657,666,667,668,671,674,677,683,684,686,691,694,698,700,707,710,714,716,718,719,720,721,723,725,726,731,734,735,739,740,741,746,747,748,752,754,757,758,762,764,768,773,774,778,779,783,784,786,787,790,791,796,800,806,807,812,814,815,820,824,830,831,832,834,835,839,846,848,851,853,854,858,862,863,866,868,870,876,878,880,883,886,887,888,892,896,902,908,910,912,914,917,922,926,927,928,930,934,935,942,943,944,946,947,950,956,958,959,960,962,963,966,972,975,979,981,983,986,988,990,991,994,998,1004,1007,1008,1010,1015,1016,1024,1030,1038,1043,1046,1047,1056,1062,1063,1064,1068,1072,1076,1080,1088,1092,1102,1103,1104,1106,1107,1108,1110,1116,1132,1136,1140,1142,1143,1166,1167,1170,1171,1174,1180,1196,1200,1204,1206,1207,1222,1223]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_187 (d : ℕ) (hd : d % 4096 = 187) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 1224 187
    (0x40000040400040004000004) (0x646000036460640064600003) (0x444000014440440044400001)
    [6,10,11,13,17,18,21,26,30,32,37,38,39,42,44,45,53,58,60,61,62,69,70,76,77,78,79,85,86,92,95,101,102,106,107,108,111,113,114,119,120,123,124,125,127,134,140,142,144,145,146,147,155,156,160,164,166,167,170,172,176,178,179,180,181,183,184,187,194,204,208,210,214,220,226,227,229,231,234,235,238,239,240,242,243,244,247,250,254,255,256,262,263,266,267,269,270,273,277,282,283,284,287,290,292,294,296,299,303,306,311,312,315,316,318,319,322,330,332,335,341,346,348,350,351,354,357,362,363,368,370,371,373,374,375,380,382,383,384,386,389,395,396,399,400,402,403,405,406,410,412,414,415,428,431,434,439,440,446,447,454,460,463,469,470,471,474,478,479,482,486,492,495,496,498,500,502,504,511,514,515,516,518,520,524,527,528,530,532,533,534,535,538,540,542,543,544,546,550,551,552,558,563,564,566,572,574,586,587,588,589,590,593,597,602,603,606,610,614,619,620,622,624,626,628,629,634,635,636,638,639,640,642,643,645,646,650,651,653,655,656,657,659,661,662,663,666,667,668,670,672,674,676,677,678,683,687,688,690,692,694,696,700,703,707,709,711,715,716,732,736,742,743,748,750,755,756,760,764,767,770,774,775,782,783,786,787,789,794,796,798,799,802,804,812,815,818,823,824,828,831,832,834,842,843,844,845,847,848,849,854,859,860,863,870,875,876,880,882,883,885,886,890,891,895,896,898,901,902,906,907,909,913,917,922,923,926,928,930,933,935,939,943,944,946,948,950,952,956,959,963,965,966,971,972,988,992,998,999,1004,1006,1011,1012,1016,1020,1023,1026,1030,1031,1038,1039,1042,1043,1045,1050,1052,1054,1055,1058,1060,1068,1071,1074,1079,1080,1084,1087,1088,1090,1103,1106,1109,1114,1118,1119,1122,1126,1127,1132,1135,1138,1142,1144,1148,1151,1152,1154,1166,1170,1180,1188,1190,1191,1222,1223]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_2235 (d : ℕ) (hd : d % 4096 = 2235) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 1224 2235
    (0x400000404000400040000040000000000000000000000000000000000000000000000040400040004000004000000000400000404000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000040400040004000004) (0x6460000364606400646000030000000000000000000000000000000000000000000000036460640064600003000000006460000364606400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000646000036460640064600003) (0x4440000144404400444000010000000000000000000000000000000000000000000000014440440044400001000000004440000144404400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000444000014440440044400001)
    [6,10,11,13,14,17,22,28,31,32,34,37,42,44,45,53,58,60,61,62,69,70,74,75,76,79,80,81,86,90,91,92,94,95,98,101,106,111,112,113,115,117,120,122,124,125,128,130,133,138,139,140,141,142,144,146,147,149,154,156,158,162,164,165,166,170,171,172,175,179,181,182,183,187,188,191,194,195,197,198,203,208,210,214,224,226,227,229,230,234,235,236,239,240,242,247,248,250,252,254,256,258,266,267,269,271,273,274,275,283,286,294,296,299,300,315,318,320,331,333,336,337,341,342,346,347,350,354,357,358,362,364,375,378,379,380,382,390,394,396,397,399,400,401,402,403,406,411,412,415,416,418,421,423,427,428,432,436,438,439,444,446,451,453,459,463,469,470,471,474,476,478,479,480,482,487,494,495,496,498,499,502,508,515,516,519,520,524,526,528,531,532,534,535,544,548,550,551,552,556,558,559,562,563,564,566,567,568,574,575,576,578,586,587,588,589,590,591,593,594,603,607,615,619,622,623,624,628,629,630,632,634,635,638,643,645,646,650,651,653,654,655,656,657,658,659,661,662,663,666,667,670,672,674,677,679,683,687,688,690,692,694,696,700,703,707,709,710,715,716,732,736,742,743,748,750,755,756,760,764,767,770,774,775,782,783,786,787,789,794,796,798,799,802,804,812,815,818,823,824,828,831,832,834,842,843,844,845,847,848,849,854,859,860,863,870,875,876,880,882,883,885,886,890,891,895,896,898,901,902,906,907,909,913,917,922,923,926,928,930,933,935,939,943,944,946,948,950,952,956,959,963,965,966,971,972,988,992,998,999,1004,1006,1011,1012,1016,1020,1023,1026,1030,1031,1038,1039,1042,1043,1045,1050,1052,1054,1055,1058,1060,1068,1071,1074,1079,1080,1084,1087,1088,1090,1103,1106,1109,1114,1118,1119,1122,1126,1127,1132,1135,1138,1142,1144,1148,1151,1152,1154,1166,1170,1180,1188,1190,1191,1222,1223]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_251 (d : ℕ) (hd : d % 4096 = 251) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 1333 251
    (0x4000400040000000000000000000004) (0x64606400646000000000000000000003) (0x44404400444000000000000000000001)
    [2,6,12,13,14,15,17,27,28,29,33,34,38,41,42,44,45,51,53,54,56,57,63,64,69,73,74,77,80,82,83,85,86,91,93,95,96,97,98,100,101,102,109,110,115,117,119,125,127,133,140,141,142,143,146,149,154,156,159,163,165,166,172,174,175,176,178,180,181,184,189,191,193,194,197,198,202,204,207,209,211,215,222,226,231,232,234,235,239,241,243,246,250,251,255,257,262,266,267,269,270,271,272,273,277,283,284,287,293,294,298,299,300,303,304,306,311,316,317,320,321,325,326,330,331,333,335,339,341,346,347,351,352,354,355,356,359,362,366,368,371,373,376,379,382,384,386,387,389,390,394,395,396,397,399,401,405,406,410,411,412,416,418,422,426,428,431,432,434,435,437,440,447,448,451,454,455,458,460,461,462,463,465,467,470,475,476,478,480,482,483,484,486,487,488,490,492,495,498,501,502,508,510,514,522,524,525,527,528,529,533,538,539,540,546,547,549,550,554,556,557,559,560,563,564,568,570,572,573,574,582,586,587,588,589,591,592,593,595,597,598,603,607,610,611,614,619,622,623,627,629,630,631,639,644,645,652,655,656,658,659,662,677,679,680,682,683,684,688,690,691,692,693,694,702,703,704,706,707,708,714,715,716,717,719,720,721,722,725,726,727,730,731,732,735,736,739,740,746,748,750,751,754,755,756,758,762,766,770,773,778,779,780,782,784,789,790,794,796,798,805,807,812,813,816,822,829,830,832,834,837,844,845,847,849,850,851,853,859,863,866,867,870,875,876,878,880,884,885,888,895,901,908,911,912,917,919,922,924,926,927,930,933,934,938,939,946,947,948,949,950,958,959,960,962,963,970,971,973,977,982,983,987,988,990,992,994,995,996,998,999,1002,1006,1007,1008,1010,1011,1014,1018,1022,1026,1027,1029,1036,1037,1038,1039,1041,1045,1046,1050,1051,1052,1055,1059,1063,1066,1068,1070,1071,1076,1077,1078,1080,1084,1093,1098,1099,1100,1104,1106,1109,1114,1116,1118,1119,1120,1122,1124,1126,1127,1135,1136,1139,1140,1168,1170,1171,1173,1178,1182,1183,1186,1190,1191,1196,1200,1204,1292,1295,1296,1298,1301,1306,1310,1311,1314,1318,1319,1324,1328,1332]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_2299 (d : ℕ) (hd : d % 4096 = 2299) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 1333 2299
    (0x40004000400000000000000000000040000000000000000000000000000000000000000000000000000000000000004040004000400000004000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000400040000000000000000000004) (0x646064006460000000000000000000030000000000000000000000000000000000000000000000000000000000000003646064006460000064606400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064606400646000000000000000000003) (0x444044004440000000000000000000010000000000000000000000000000000000000000000000000000000000000001444044004440000044404400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044404400444000000000000000000001)
    [6,13,17,21,22,26,27,28,29,30,32,33,34,37,38,39,41,42,44,47,48,53,56,57,61,62,63,66,73,74,76,79,81,82,83,85,86,90,93,94,95,96,97,98,99,100,101,102,103,107,109,115,119,120,125,140,141,142,143,149,151,154,159,163,166,167,170,171,174,175,179,180,182,184,189,190,192,193,195,197,198,203,204,205,207,211,214,219,220,224,227,228,230,232,235,238,240,241,242,251,254,255,257,258,261,262,268,269,271,273,278,282,283,286,287,294,295,298,299,301,303,306,310,311,316,318,321,322,326,330,331,332,337,338,346,352,356,358,359,362,363,364,371,372,379,382,383,384,386,387,390,394,395,397,400,401,406,407,411,414,415,416,421,427,428,431,432,436,438,440,446,450,454,455,459,460,462,463,467,471,488,492,494,496,499,501,506,508,515,517,522,524,526,527,530,533,534,538,542,549,556,557,558,563,564,565,566,570,573,574,581,582,589,591,593,594,595,598,602,603,604,606,608,611,612,615,619,622,624,628,629,630,631,639,644,645,652,655,661,662,666,670,671,674,677,678,680,682,683,690,691,693,694,702,703,704,706,707,708,714,715,716,717,719,720,721,722,725,726,727,730,731,732,735,736,739,740,746,748,750,751,754,755,756,758,762,766,770,773,778,779,780,782,784,789,790,794,796,798,805,807,812,813,816,822,829,830,832,834,837,844,845,847,849,850,851,853,859,863,866,867,870,875,876,878,880,884,885,888,895,901,908,911,912,917,919,922,924,926,927,930,933,934,938,939,946,947,948,949,950,958,959,960,962,963,970,971,973,977,982,983,987,988,990,992,994,995,996,998,999,1002,1006,1007,1008,1010,1011,1014,1018,1022,1026,1027,1029,1036,1037,1038,1039,1041,1045,1046,1050,1051,1052,1055,1059,1063,1066,1068,1070,1071,1076,1077,1078,1080,1084,1093,1098,1099,1100,1104,1106,1109,1114,1116,1118,1119,1120,1122,1124,1126,1127,1135,1136,1139,1140,1168,1170,1171,1173,1178,1182,1183,1186,1190,1191,1196,1200,1204,1292,1295,1296,1298,1301,1306,1310,1311,1314,1318,1319,1324,1328,1332]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k13_683 (d : ℕ) (hd : d % 8192 = 683) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 13 1704 683
    (0x4040400040400000404040000000000040404000404000000000000000000000404040004040000040404) (0x63646300636400006364630000000000636463006364000000000000000000006364630063640000636463) (0x41444100414400004144410000000000414441004144000000000000000000004144410041440000414441)
    [2,5,6,10,11,12,16,18,29,33,37,42,43,46,47,48,50,51,54,58,59,60,62,66,72,74,75,79,80,82,86,92,93,97,98,101,102,106,107,108,112,118,122,123,124,127,128,133,134,135,136,139,140,142,143,144,149,150,154,155,156,158,159,165,170,172,174,175,178,179,180,182,188,191,192,196,198,199,200,208,214,224,230,231,236,240,243,246,256,258,260,261,264,266,268,274,275,277,283,284,286,291,292,293,295,298,303,307,308,310,312,318,319,320,322,334,338,348,350,351,354,358,375,382,383,384,386,387,389,390,394,398,400,402,405,414,416,419,421,426,432,436,439,447,454,455,456,464,470,476,478,480,482,487,496,499,502,508,510,511,512,514,516,520,524,526,527,530,531,534,540,542,543,546,547,548,556,560,563,564,567,568,576,579,584,608,614,631,640,643,648,659,723,851,860,862,866,870,876,892,896,898,899,901,902,903,904,906,912,914,917,918,923,926,928,931,933,934,938,940,943,944,950,951,958,959,962,963,968,974,978,988,990,991,992,994,1008,1014,1020,1022,1023,1024,1026,1027,1032,1036,1038,1039,1040,1042,1046,1052,1054,1055,1058,1059,1062,1068,1072,1076,1080,1086,1087,1088,1090,1091,1094,1095,1096,1102,1103,1104,1106,1150,1151,1152,1154,1155,1158,1159,1160,1166,1167,1168,1170,1171,1182,1183,1184,1186,1187,1190,1191,1372,1374,1378,1382,1388,1404,1408,1410,1411,1413,1414,1415,1416,1418,1424,1426,1429,1430,1435,1438,1440,1443,1445,1446,1450,1452,1455,1456,1462,1463,1470,1471,1474,1475,1480,1486,1490,1500,1502,1503,1504,1506,1520,1526,1532,1534,1535,1536,1538,1539,1544,1548,1550,1551,1552,1554,1558,1564,1566,1567,1570,1571,1574,1580,1584,1588,1592,1598,1599,1600,1602,1603,1606,1607,1608,1614,1615,1616,1618,1662,1663,1664,1666,1667,1670,1671,1672,1678,1679,1680,1682,1683,1694,1695,1696,1698,1699,1702,1703]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k13_1707 (d : ℕ) (hd : d % 8192 = 1707) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 13 1704 1707
    (0x404040004040000040404000000000004040400040400000000000000000000000000000000000000000000000000000000000000000000000000000000000004040400040400000404040000000000040404000404000000000000000000000404040004040000040404) (0x6364630063640000636463000000000063646300636400000000000000000000000000000000000000000000000000000000000000000000000000000000000003646300636400006364630000000000636463006364000000000000000000006364630063640000636463) (0x4144410041440000414441000000000041444100414400000000000000000000000000000000000000000000000000000000000000000000000000000000000001444100414400004144410000000000414441004144000000000000000000004144410041440000414441)
    [1,2,5,6,10,11,12,13,14,15,26,28,30,32,33,34,37,38,43,47,48,50,51,53,54,58,61,63,64,66,70,72,75,76,81,86,90,91,92,106,107,108,114,122,123,124,126,128,129,130,133,134,138,144,145,150,154,157,159,160,161,163,166,174,176,178,181,196,198,199,200,203,204,207,208,213,214,218,219,220,221,223,224,225,229,231,234,235,236,239,240,247,250,252,254,255,258,260,262,264,266,268,270,271,274,275,282,283,286,287,288,290,291,300,302,303,306,307,310,316,320,322,324,326,327,342,351,352,357,358,362,367,368,375,379,381,383,385,390,392,396,397,398,399,401,405,406,410,411,413,417,419,421,422,428,430,432,434,436,438,443,444,446,448,450,451,456,458,460,462,463,466,470,475,477,479,481,482,486,492,494,496,499,502,503,507,509,510,511,514,515,516,518,519,524,527,528,529,533,535,538,542,545,546,547,549,551,555,556,559,562,563,564,565,567,571,573,574,575,578,579,582,586,588,591,592,593,602,603,605,608,609,614,618,622,623,631,636,638,639,640,641,643,645,646,647,651,652,654,656,657,658,659,662,667,668,669,670,672,673,674,675,678,687,688,691,693,694,695,700,708,710,715,716,719,723,725,726,730,731,733,736,737,738,747,750,752,754,758,759,762,766,767,768,770,771,776,778,780,782,783,784,786,788,790,794,795,796,798,799,800,802,803,806,807,814,815,818,819,820,822,828,830,831,832,835,836,840,846,847,848,850,854,858,859,861,864,865,869,870,874,875,879,880,883,886,890,892,896,898,899,906,908,910,911,914,915,922,923,927,928,933,938,940,950,958,960,963,964,966,968,974,975,978,979,982,988,990,991,995,998,1014,1020,1043,1046,1048,1055,1056,1059,1060,1062,1063,1068,1076,1080,1088,1092,1094,1104,1110,1116,1122,1123,1125,1126,1130,1134,1135,1138,1142,1148,1150,1151,1152,1154,1156,1158,1159,1166,1167,1168,1170,1182,1183,1186,1187,1191,1200,1208,1216,1248,1278,1279,1280,1282,1283,1286,1287,1294,1295,1296,1298,1299,1310,1311,1312,1314,1315,1318,1319,1342,1343,1344,1346,1347,1350,1351,1352,1358,1359,1360,1362,1372,1375,1376,1378,1381,1386,1390,1391,1392,1394,1398,1404,1406,1407,1410,1415,1422,1423,1426,1430,1436,1438,1439,1440,1442,1443,1452,1460,1472,1504,1534,1535,1536,1538,1539,1542,1543,1550,1551,1552,1554,1555,1566,1567,1568,1570,1571,1574,1575,1598,1599,1600,1602,1603,1606,1607,1608,1614,1615,1616,1618,1619,1662,1663,1664,1666,1667,1670,1671,1672,1678,1679,1680,1682,1683,1694,1695,1696,1698,1699,1702,1703]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k13_4779 (d : ℕ) (hd : d % 8192 = 4779) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 13 1704 4779
    (0x4040400040400000404040000000000040404000404000000000000000000000404040004040000040404) (0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063646300636400006364630000000000636463006364000000000000000000006364630063640000636463) (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041444100414400004144410000000000414441004144000000000000000000004144410041440000414441)
    [2,5,6,10,11,12,16,18,29,33,37,42,43,46,47,48,50,51,54,58,59,60,62,66,72,74,75,79,80,82,86,93,94,97,101,106,107,112,118,122,123,127,130,131,138,139,140,142,143,146,154,156,159,160,163,166,174,176,178,179,180,183,188,190,192,194,195,196,198,199,206,208,210,214,220,222,223,226,230,231,236,243,252,254,255,259,260,261,266,270,271,272,275,277,278,283,287,290,292,293,294,295,298,300,303,304,307,310,323,326,327,328,335,336,348,350,351,354,358,375,382,383,384,386,387,389,390,394,398,400,402,405,414,416,419,421,426,432,436,439,447,454,455,456,464,470,476,478,480,482,487,496,499,502,508,510,511,512,514,516,520,524,526,527,530,531,534,540,542,543,546,547,548,556,560,563,564,567,568,576,579,584,608,614,631,640,643,648,659,723,851,860,862,866,870,876,892,896,898,899,901,902,903,904,906,912,914,917,918,923,926,928,931,933,934,938,940,943,944,950,951,958,959,962,963,968,974,978,988,990,991,992,994,1008,1014,1020,1022,1023,1024,1026,1027,1032,1036,1038,1039,1040,1042,1046,1052,1054,1055,1058,1059,1062,1068,1072,1076,1080,1086,1087,1088,1090,1091,1094,1095,1096,1102,1103,1104,1106,1150,1151,1152,1154,1155,1158,1159,1160,1166,1167,1168,1170,1171,1182,1183,1184,1186,1187,1190,1191,1372,1374,1378,1382,1388,1404,1408,1410,1411,1413,1414,1415,1416,1418,1424,1426,1429,1430,1435,1438,1440,1443,1445,1446,1450,1452,1455,1456,1462,1463,1470,1471,1474,1475,1480,1486,1490,1500,1502,1503,1504,1506,1520,1526,1532,1534,1535,1536,1538,1539,1544,1548,1550,1551,1552,1554,1558,1564,1566,1567,1570,1571,1574,1580,1584,1588,1592,1598,1599,1600,1602,1603,1606,1607,1608,1614,1615,1616,1618,1662,1663,1664,1666,1667,1670,1671,1672,1678,1679,1680,1682,1683,1694,1695,1696,1698,1699,1702,1703]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k13_5803 (d : ℕ) (hd : d % 8192 = 5803) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 13 1704 5803
    (0x404040004040000040404000000000004040400040400000000000000000000000000000000000000000000000000000000000000000000000000000000000004040400040400000404040000000000040404000404000000000000000000000404040004040000040404) (0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006364630063640000636463000000000063646300636400000000000000000000000000000000000000000000000000000000000000000000000000000000000003646300636400006364630000000000636463006364000000000000000000006364630063640000636463) (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004144410041440000414441000000000041444100414400000000000000000000000000000000000000000000000000000000000000000000000000000000000001444100414400004144410000000000414441004144000000000000000000004144410041440000414441)
    [1,2,5,6,10,11,12,13,14,15,26,28,30,32,33,34,37,38,43,47,48,50,51,53,54,58,61,63,64,66,70,72,75,76,81,86,90,91,95,96,98,101,107,108,110,111,112,118,122,123,127,128,129,133,134,135,138,142,143,144,145,146,154,156,157,158,161,162,166,172,174,176,178,180,181,192,196,198,199,200,203,204,207,208,213,214,218,219,220,221,223,225,229,231,234,235,236,239,240,247,250,252,256,259,260,263,264,266,268,272,282,283,294,295,300,302,303,306,307,310,316,318,319,323,324,328,334,335,336,338,342,351,352,357,358,362,367,368,375,379,381,383,385,390,392,396,397,398,399,401,405,406,410,411,413,417,419,421,422,428,430,432,434,436,438,443,444,446,448,450,451,456,458,460,462,463,466,470,475,477,479,481,482,486,492,494,496,499,502,503,507,509,510,511,514,515,516,518,519,524,527,528,529,533,535,538,542,545,546,547,549,551,555,556,559,562,563,564,565,567,571,573,574,575,578,579,582,586,588,591,592,593,602,603,605,608,609,614,618,622,623,631,636,638,639,640,641,643,645,646,647,651,652,654,656,657,658,659,662,667,668,669,670,672,673,674,675,678,687,688,691,693,694,695,700,708,710,715,716,719,723,725,726,730,731,733,736,737,738,747,750,752,754,758,759,762,766,767,768,770,771,776,778,780,782,783,784,786,788,790,794,795,796,798,799,800,802,803,806,807,814,815,818,819,820,822,828,830,831,832,835,836,840,846,847,848,850,854,858,859,861,864,865,869,870,874,875,879,880,883,886,890,892,896,898,899,906,908,910,911,914,915,922,923,927,928,933,938,940,950,958,960,963,964,966,968,974,975,978,979,982,988,990,991,995,998,1014,1020,1043,1046,1048,1055,1056,1059,1060,1062,1063,1068,1076,1080,1088,1092,1094,1104,1110,1116,1122,1123,1125,1126,1130,1134,1135,1138,1142,1148,1150,1151,1152,1154,1156,1158,1159,1166,1167,1168,1170,1182,1183,1186,1187,1191,1200,1208,1216,1248,1278,1279,1280,1282,1283,1286,1287,1294,1295,1296,1298,1299,1310,1311,1312,1314,1315,1318,1319,1342,1343,1344,1346,1347,1350,1351,1352,1358,1359,1360,1362,1372,1375,1376,1378,1381,1386,1390,1391,1392,1394,1398,1404,1406,1407,1410,1415,1422,1423,1426,1430,1436,1438,1439,1440,1442,1443,1452,1460,1472,1504,1534,1535,1536,1538,1539,1542,1543,1550,1551,1552,1554,1555,1566,1567,1568,1570,1571,1574,1575,1598,1599,1600,1602,1603,1606,1607,1608,1614,1615,1616,1618,1619,1662,1663,1664,1666,1667,1670,1671,1672,1678,1679,1680,1682,1683,1694,1695,1696,1698,1699,1702,1703]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

def H1 : Prop := ∀ d : ℕ, d % 256 ∈ ({123, 171} : Finset ℕ) →
  d % 1024 ∉ ({123, 171, 427} : Finset ℕ) →
  d % 2048 ≠ 635 →
  d % 4096 ∉ ({683, 1707} : Finset ℕ) →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

def H2 : Prop := ∀ d : ℕ, d % 256 ∈ ({187, 235} : Finset ℕ) →
  d % 2048 ∉ ({187, 235} : Finset ℕ) →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

def H3 : Prop := ∀ d : ℕ, d % 256 = 251 →
  d % 2048 ≠ 251 →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

theorem main : H1 → H2 → H3 → OMA.R_mo_330240_R2_H2_R1.H1 := by
  intro h1 h2 h3 d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with c123 | c171 | c187 | c235 | c251
  · by_cases a1024 : d % 1024 = 123
    · have hc : d % 2048 = 123 ∨ d % 2048 = 1147 := by omega
      rcases hc with h | h
      · exact pivot_k11_123 d h
      · exact pivot_k11_1147 d h
    · by_cases a2048 : d % 2048 = 635
      · have hc : d % 4096 = 635 ∨ d % 4096 = 2683 := by omega
        rcases hc with h | h
        · exact pivot_k12_635 d h
        · exact pivot_k12_2683 d h
      · apply h1 d
        · simp [c123]
        · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        · exact a2048
        · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · by_cases a171 : d % 1024 = 171
    · have hc : d % 2048 = 171 ∨ d % 2048 = 1195 := by omega
      rcases hc with h | h
      · exact pivot_k11_171 d h
      · exact pivot_k11_1195 d h
    · by_cases a427 : d % 1024 = 427
      · have hc : d % 2048 = 427 ∨ d % 2048 = 1451 := by omega
        rcases hc with h | h
        · exact pivot_k11_427 d h
        · exact pivot_k11_1451 d h
      · by_cases a683 : d % 4096 = 683
        · have hc : d % 8192 = 683 ∨ d % 8192 = 4779 := by omega
          rcases hc with h | h
          · exact pivot_k13_683 d h
          · exact pivot_k13_4779 d h
        · by_cases a1707 : d % 4096 = 1707
          · have hc : d % 8192 = 1707 ∨ d % 8192 = 5803 := by omega
            rcases hc with h | h
            · exact pivot_k13_1707 d h
            · exact pivot_k13_5803 d h
          · apply h1 d
            · simp [c171]
            · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
            · omega
            · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · by_cases a187 : d % 2048 = 187
    · have hc : d % 4096 = 187 ∨ d % 4096 = 2235 := by omega
      rcases hc with h | h
      · exact pivot_k12_187 d h
      · exact pivot_k12_2235 d h
    · apply h2 d
      · simp [c187]
      · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · by_cases a235 : d % 2048 = 235
    · have hc : d % 4096 = 235 ∨ d % 4096 = 2283 := by omega
      rcases hc with h | h
      · exact pivot_k12_235 d h
      · exact pivot_k12_2283 d h
    · apply h2 d
      · simp [c235]
      · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · by_cases a251 : d % 2048 = 251
    · have hc : d % 4096 = 251 ∨ d % 4096 = 2299 := by omega
      rcases hc with h | h
      · exact pivot_k12_251 d h
      · exact pivot_k12_2299 d h
    · exact h3 d c251 a251

end OMA.R_mo_330240_R2_H2_R1_H1_R1
