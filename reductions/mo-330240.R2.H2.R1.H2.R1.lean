import OMAReductions.R_mo_330240_R2_H2_R1

/-!
Reduce OMA.R_mo_330240_R2_H2_R1.H2 (the 6 residue classes {111, 127, 191, 223, 239, 255} mod 256)
by proving unconditional monic pivots for 32/48 (66.7%) residue classes mod 2048 via the O(W)
reflected three-term recurrence certificate over GF(2) (reusing fast_band_pivot verbatim from
reductions/mo-330240.R2.H2.R1.H1.R1.lean, originally from mo-330240.R2.H1.R1.H1.R1.lean):

- mod 1024 (k = 10, 6 certs, W <= 337): closes d % 512 in {111, 127, 191} (50% of each)
- mod 2048 (k = 11, 14 certs, W <= 660): closes d % 1024 in {367, 383, 447, 223, 479, 239, 255}
- mod 4096 (k = 12, 12 certs, W <= 1333): closes d % 2048 in {895, 735, 991, 495, 511, 767}

Coverage by class mod 256: 127 is 87.5% closed, 111/191/223 are 75.0% closed, 255 is 50.0%
closed, and 239 is 37.5% closed (32/48 = 66.7% overall). Splits the remaining 16/48 classes:
- H1: d % 1024 in {879, 959} or d % 2048 = 1919 (5/48: remaining 111, 127, 191 mod 256)
- H2: d % 2048 in {1759, 2015} (2/48: remaining 223 mod 256)
- H3: d % 2048 in {751, 1007, 1519, 1775, 2031} (5/48: remaining 239 mod 256)
- H4: d % 2048 in {1023, 1535, 1791, 2047} (4/48: remaining 255 mod 256, 2^k - 1 core)
-/

namespace OMA.R_mo_330240_R2_H2_R1_H2_R1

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


private lemma pivot_k10_111 (d : ℕ) (hd : d % 1024 = 111) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 10 337 111
    (0x40440000004440) (0x120340000003521) (0x100140000001501)
    [11,18,23,24,26,28,33,34,38,40,42,59,60,62,63,66,68,72,75,76,82,88,90,95,97,102,104,106,107,108,110,115,120,126,131,132,140,142,152,154,161,166,168,170,171,174,179,190,200,204,206,216,219,236,240,256,259,260,268,291,296,300,320,336]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k10_623 (d : ℕ) (hd : d % 1024 = 623) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 10 337 623
    (0x404400000044400000000000000000004044000000000000000000000000000040440000004440) (0x1203400000035210000000000000000012034000000000000000000000000000120340000003521) (0x1001400000015010000000000000000010014000000000000000000000000000100140000001501)
    [1,2,6,10,11,12,22,26,34,42,59,66,68,74,76,82,88,90,92,97,98,102,104,106,107,108,110,112,115,120,126,142,158,161,166,170,171,174,179,190,200,204,206,216,219,236,240,256,259,260,268,291,296,300,320,336]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k10_127 (d : ℕ) (hd : d % 1024 = 127) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 10 192 127
    (0x4440440000000000) (0x13521340000000001) (0x11501140000000001)
    [1,2,7,10,11,14,18,35,44,52,76,82,99,108,111,116,140,146,163,172,175,180,191]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k10_639 (d : ℕ) (hd : d % 1024 = 639) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 10 192 639
    (0x444044000000000000000000000000004440440000000000) (0x352134000000000000000000000000013521340000000001) (0x150114000000000000000000000000011501140000000001)
    [1,6,8,9,10,11,13,14,18,23,35,44,52,76,82,99,108,111,116,140,146,163,172,175,180,191]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k10_191 (d : ℕ) (hd : d % 1024 = 191) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 10 192 191
    (0x444000004440440044400000) (0x1352000003521340135200001) (0x1150000001501140115000001)
    [1,2,6,7,9,10,12,13,17,22,23,26,28,30,34,35,39,43,44,47,52,55,56,59,74,75,81,86,90,92,94,98,99,103,107,108,116,119,120,123,136,139,143,159,191]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k10_703 (d : ℕ) (hd : d % 1024 = 703) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 10 192 703
    (0x444044000000000000000000444000004440440044400000) (0x352134000000000000000001352000003521340135200001) (0x150114000000000000000001150000001501140115000001)
    [1,2,7,8,10,17,22,26,28,30,34,35,39,43,44,47,52,55,56,59,74,75,81,86,90,92,94,98,99,103,107,108,116,119,120,123,136,139,143,159,191]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_367 (d : ℕ) (hd : d % 2048 = 367) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 529 367
    (0x4044000000444000404400004000000040440000004440) (0x12034000000352101203400012000000120340000003521) (0x10014000000150101001400010000000100140000001501)
    [2,8,10,11,18,22,26,28,30,44,46,50,54,59,60,62,65,66,68,72,81,86,90,92,94,97,102,104,106,108,110,114,115,124,128,132,139,146,152,170,172,174,179,182,184,187,193,194,202,209,214,225,226,230,232,234,236,238,240,242,243,248,256,258,267,280,284,300,307,323,328,339,344,354,376,384,388,392,412,418,440,452,456,496,528]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_1391 (d : ℕ) (hd : d % 2048 = 1391) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 529 1391
    (0x444000000000000000000040440000004440004044000040000000000000000000000000000000000000004044000000444000404400004000000040440000004440) (0x352100000000000000000120340000003521012034000120000000000000000000000000000000000000012034000000352101203400012000000120340000003521) (0x150100000000000000000100140000001501010014000100000000000000000000000000000000000000010014000000150101001400010000000100140000001501)
    [1,2,6,10,14,18,22,34,44,46,54,59,62,65,72,81,82,86,88,90,92,94,97,98,102,104,106,108,110,112,114,115,120,124,136,139,146,152,154,155,156,161,162,166,168,171,178,182,187,188,193,194,202,209,214,225,226,230,232,234,236,238,240,242,243,248,256,258,267,280,284,300,307,323,328,339,344,354,376,384,388,392,412,418,440,452,456,496,528]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_383 (d : ℕ) (hd : d % 2048 = 383) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 384 383
    (0x444044000000000044404400444000004440440000000000) (0x1352134000000000035213401352000013521340000000001) (0x1150114000000000015011401150000011501140000000001)
    [1,6,9,10,13,14,18,23,24,27,39,42,44,49,50,52,54,55,56,58,60,65,71,78,79,81,82,86,91,92,96,98,99,106,107,108,110,111,116,122,126,134,135,137,138,139,141,145,150,151,152,154,158,167,170,175,177,178,179,180,182,183,186,193,199,206,207,209,210,214,219,220,223,224,226,227,234,235,236,238,239,244,250,254,264,266,267,270,284,290,296,306,307,308,312,319,322,328,332,339,344,348,352,356,383]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_1407 (d : ℕ) (hd : d % 2048 = 1407) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 384 1407
    (0x444044004440000000000000000000000000000000000000444044000000000044404400444000004440440000000000) (0x352134013520000000000000000000000000000000000001352134000000000035213401352000013521340000000001) (0x150114011500000000000000000000000000000000000001150114000000000015011401150000011501140000000001)
    [1,7,10,12,14,24,27,35,39,42,47,49,50,54,55,56,58,60,65,71,78,79,81,82,86,91,92,96,98,99,106,107,108,110,111,116,122,126,134,135,137,138,139,141,145,150,151,152,154,158,167,170,175,177,178,179,180,182,183,186,193,199,206,207,209,210,214,219,220,223,224,226,227,234,235,236,238,239,244,250,254,264,266,267,270,284,290,296,306,307,308,312,319,322,328,332,339,344,348,352,356,383]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_447 (d : ℕ) (hd : d % 2048 = 447) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 485 447
    (0x44400000444044000000000000000000000000004440440044400000) (0x135200000352134000000000000000000000000003521340135200001) (0x115000000150114000000000000000000000000001501140115000001)
    [2,6,7,9,12,14,17,23,24,27,34,35,38,39,43,44,46,52,55,58,73,77,82,87,88,92,94,97,98,99,103,104,108,109,110,113,114,118,120,122,124,125,134,135,137,138,142,143,145,146,151,152,154,158,160,163,166,167,168,171,172,174,176,177,178,179,180,182,183,186,198,199,200,204,211,220,223,227,234,240,242,243,248,255,258,264,266,267,270,273,274,278,282,283,284,286,290,296,298,299,300,302,307,308,314,315,316,318,330,331,334,337,338,342,346,347,348,350,354,360,362,363,366,371,378,379,382,386,392,395,396,398,399,402,408,416,428,434,444,460,466,476,484]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_1471 (d : ℕ) (hd : d % 2048 = 1471) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 485 1471
    (0x444000004440440000000000000000004440000000000000000000000000000044400000444044000000000000000000000000004440440044400000) (0x1352000003521340000000000000000013520000000000000000000000000000135200000352134000000000000000000000000003521340135200001) (0x1150000001501140000000000000000011500000000000000000000000000000115000000150114000000000000000000000000001501140115000001)
    [6,7,8,9,11,12,22,23,24,26,28,30,35,38,39,40,42,44,50,51,55,59,62,73,74,75,77,78,81,86,87,88,90,91,97,99,103,106,107,109,113,115,118,120,123,125,126,130,134,135,136,137,139,140,145,146,151,154,158,163,166,167,168,171,172,174,176,177,178,179,180,182,183,186,198,199,200,204,211,220,223,227,234,240,242,243,248,255,258,264,266,267,270,273,274,278,282,283,284,286,290,296,298,299,300,302,307,308,314,315,316,318,330,331,334,337,338,342,346,347,348,350,354,360,362,363,366,371,378,379,382,386,392,395,396,398,399,402,408,416,428,434,444,460,466,476,484]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_223 (d : ℕ) (hd : d % 2048 = 223) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 485 223
    (0x4400444000000000000044404400) (0x13400352000000000000035213401) (0x11400150000000000000015011401)
    [1,6,8,11,14,17,22,34,40,42,43,44,50,58,59,62,67,72,74,79,83,88,90,91,92,94,104,106,107,108,110,111,114,120,124,128,140,146,168,171,172,174,177,182,186,187,188,190,194,200,202,203,206,211,218,219,220,222,232,235,238,239,242,248,252,256,268,274,296,299,302,305,306,310,314,315,318,322,328,330,331,334,339,346,347,348,350,360,363,366,367,370,376,380,384,396,402,428,434,444,468,484]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_1247 (d : ℕ) (hd : d % 2048 = 1247) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 485 1247
    (0x44004440000000000000000000000000000000000000000000000000000000004400444000000000000044404400) (0x134003520000000000000000000000000000000000000000000000000000000013400352000000000000035213401) (0x114001500000000000000000000000000000000000000000000000000000000011400150000000000000015011401)
    [1,6,8,11,14,17,18,22,34,44,46,49,54,66,67,75,78,79,82,84,88,98,114,124,140,146,148,168,171,172,174,177,182,186,187,188,190,194,200,202,203,206,211,218,219,220,222,232,235,238,239,242,248,252,256,268,274,296,299,302,305,306,310,314,315,318,322,328,330,331,334,339,346,347,348,350,360,363,366,367,370,376,380,384,396,402,428,434,444,468,484]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_479 (d : ℕ) (hd : d % 2048 = 479) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 485 479
    (0x440044400000000044000000000000000000000000000000000044404400) (0x1340035200000000134000000000000000000000000000000000035213401) (0x1140015000000000114000000000000000000000000000000000015011401)
    [1,8,10,11,18,24,26,28,33,34,38,40,41,42,43,44,45,49,54,55,58,59,62,67,72,74,76,79,81,82,84,86,88,92,94,97,98,104,105,109,113,114,118,119,123,126,127,128,129,130,135,136,138,144,146,152,154,161,167,178,184,188,195,202,207,208,210,216,223,226,227,232,234,236,242,243,248,252,256,259,268,271,274,276,298,316,323,332,335,338,351,354,362,364,370,380,396,402,404,428,434,444,468,484]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_1503 (d : ℕ) (hd : d % 2048 = 1503) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 485 1503
    (0x444000000000440000000000000044004440000000000000000000000000440044400000000044000000000000000000000000000000000044404400) (0x352000000001340000000000000134003520000000000000000000000001340035200000000134000000000000000000000000000000000035213401) (0x150000000001140000000000000114001500000000000000000000000001140015000000000114000000000000000000000000000000000015011401)
    [1,2,7,10,12,18,24,26,28,33,34,38,41,45,46,55,60,66,67,75,76,78,79,81,83,86,88,90,91,97,105,106,107,108,109,110,111,113,114,118,119,120,123,126,127,129,130,135,136,138,144,146,148,152,154,161,167,178,184,188,195,202,207,208,210,216,223,226,227,232,234,236,242,243,248,252,256,259,268,271,274,276,298,316,323,332,335,338,351,354,362,364,370,380,396,402,404,428,434,444,468,484]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_239 (d : ℕ) (hd : d % 2048 = 239) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 660 239
    (0x404400004000000000000000004440) (0x1203400012000000000000000003521) (0x1001400010000000000000000001501)
    [9,10,12,13,14,22,23,24,27,30,38,39,44,49,54,55,57,58,60,61,63,65,66,67,68,70,72,74,75,76,82,87,89,91,92,95,97,104,106,108,111,112,113,118,119,124,127,128,132,136,138,140,142,146,151,153,155,156,157,162,163,167,170,182,183,187,188,190,192,193,199,200,204,209,210,211,217,218,221,222,223,224,231,232,234,235,236,239,241,242,243,244,247,250,251,252,254,255,256,257,258,260,262,264,266,273,278,280,281,282,283,285,289,294,295,296,299,300,302,306,307,310,311,314,315,316,321,323,324,327,328,337,338,345,346,347,349,350,351,359,360,362,364,366,369,371,375,378,379,382,383,386,388,394,395,396,401,402,407,408,410,412,417,422,424,426,427,428,430,434,435,440,442,443,446,447,448,452,460,463,466,467,475,476,479,481,482,483,486,488,490,491,492,494,496,498,499,500,507,510,512,515,523,524,526,527,539,540,542,545,546,550,554,555,558,562,563,571,574,578,587,588,590,602,606,616,626,627,656,658,659]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_1263 (d : ℕ) (hd : d % 2048 = 1263) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 660 1263
    (0x40440000400000000000000000444000000000000000000000000000000000004044000040000000000000000000000000000000000000000000000000000000404400004000000000000000004440) (0x120340001200000000000000000352100000000000000000000000000000000012034000120000000000000000000000000000000000000000000000000000001203400012000000000000000003521) (0x100140001000000000000000000150100000000000000000000000000000000010014000100000000000000000000000000000000000000000000000000000001001400010000000000000000001501)
    [2,7,8,9,12,13,14,17,18,23,24,25,27,29,30,34,38,42,46,49,55,57,58,59,60,61,63,66,67,68,70,74,75,78,81,87,88,91,92,93,95,97,103,104,110,115,118,122,123,124,126,128,130,136,139,142,145,153,154,157,158,163,167,168,170,178,179,182,183,186,187,190,191,193,195,196,199,200,203,204,206,207,209,217,219,220,221,224,225,226,227,230,231,232,238,239,240,241,242,243,247,250,252,255,257,258,259,260,262,264,266,267,268,270,273,278,281,282,283,284,285,289,294,295,296,299,302,310,311,312,314,315,321,322,324,327,328,337,338,345,346,347,349,350,351,359,360,362,364,366,369,371,375,378,379,382,383,386,388,394,395,396,401,402,407,408,410,412,417,422,424,426,427,428,430,434,435,440,442,443,446,447,448,452,460,463,466,467,475,476,479,481,482,483,486,488,490,491,492,494,496,498,499,500,507,510,512,515,523,524,526,527,539,540,542,545,546,550,554,555,558,562,563,571,574,578,587,588,590,602,606,616,626,627,656,658,659]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_255 (d : ℕ) (hd : d % 2048 = 255) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 384 255
    (0x44404400444000000000000000000000) (0x135213401352000000000000000000001) (0x115011401150000000000000000000001)
    [1,10,12,17,18,22,23,24,26,27,28,30,34,39,40,55,56,59,72,75,79,134,135,137,138,141,145,146,150,151,154,156,158,162,167,171,175,183,184,187,200,203,207,223,262,263,265,266,269,273,274,278,279,282,284,286,290,295,299,303,311,312,315,328,331,335,351,383]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_1279 (d : ℕ) (hd : d % 2048 = 1279) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 384 1279
    (0x444044004440000000000000000000000000000000000000000000000000000044404400444000000000000000000000) (0x352134013520000000000000000000000000000000000000000000000000000135213401352000000000000000000001) (0x150114011500000000000000000000000000000000000000000000000000000115011401150000000000000000000001)
    [1,6,7,9,10,11,12,13,17,22,24,26,27,28,30,34,35,39,40,44,47,52,55,56,59,72,75,79,134,135,137,138,141,145,146,150,151,154,156,158,162,167,171,175,183,184,187,200,203,207,223,262,263,265,266,269,273,274,278,279,282,284,286,290,295,299,303,311,312,315,328,331,335,351,383]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_895 (d : ℕ) (hd : d % 4096 = 895) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 916 895
    (0x4440440000000000444044004440000000000000000000000000000000000000000000000000000044404400444000004440440000000000) (0x13521340000000000352134013520000000000000000000000000000000000000000000000000000035213401352000013521340000000001) (0x11501140000000000150114011500000000000000000000000000000000000000000000000000000015011401150000011501140000000001)
    [2,6,8,12,17,22,23,26,28,35,39,41,42,44,46,47,49,50,51,52,54,55,58,61,62,70,71,72,74,78,79,82,88,90,91,92,96,97,98,105,108,113,118,119,122,123,125,134,137,138,142,145,146,153,155,157,158,165,171,172,173,174,177,181,182,184,199,205,206,215,216,219,221,225,226,230,231,232,234,235,236,239,240,241,243,247,248,250,251,252,253,257,258,267,268,273,278,279,280,282,283,284,287,290,294,295,297,298,300,302,305,306,307,308,311,312,314,317,323,326,327,329,330,332,333,335,336,337,338,342,343,344,347,348,350,351,352,353,355,358,361,364,367,368,369,370,371,375,376,378,379,380,381,382,386,391,392,393,394,395,407,408,410,411,414,417,418,422,424,426,428,429,431,433,434,435,436,445,446,447,449,450,454,457,458,459,462,465,471,476,480,486,487,488,497,500,502,503,508,510,514,520,521,522,523,525,531,535,536,538,542,546,550,556,566,568,574,579,582,583,586,587,590,591,592,594,595,600,602,603,604,606,610,611,616,620,624,634,635,636,638,646,647,648,649,653,654,657,662,663,664,667,668,671,678,680,682,683,686,694,696,700,702,703,706,710,711,714,715,716,718,719,722,723,728,730,731,732,734,738,739,744,746,747,750,751,752,754,755,762,763,764,766,842,843,844,846,847,850,851,906,907,908,910,911,914,915]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_2943 (d : ℕ) (hd : d % 4096 = 2943) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 916 2943
    (0x44404400444000000000000000000000000000000000000044404400000000000000000000000000000000000000000000000000000000004440440000000000444044004440000000000000000000000000000000000000000000000000000044404400444000004440440000000000) (0x35213401352000000000000000000000000000000000000135213400000000000000000000000000000000000000000000000000000000013521340000000000352134013520000000000000000000000000000000000000000000000000000035213401352000013521340000000001) (0x15011401150000000000000000000000000000000000000115011400000000000000000000000000000000000000000000000000000000011501140000000000150114011500000000000000000000000000000000000000000000000000000015011401150000011501140000000001)
    [6,8,9,11,12,13,14,17,18,22,28,30,38,39,40,41,42,44,46,47,49,55,56,58,60,61,66,72,74,78,79,82,94,96,97,99,104,105,112,113,118,119,124,125,126,134,137,138,142,145,146,152,153,154,155,156,157,162,163,165,166,168,173,175,179,180,181,182,186,187,188,190,193,198,203,204,205,207,209,214,215,218,220,221,222,224,225,227,230,231,232,234,241,243,247,248,250,251,252,253,257,258,264,266,267,270,273,274,275,278,279,280,282,283,284,287,290,294,295,297,298,300,302,305,306,307,308,311,312,314,317,323,326,327,329,330,332,333,335,336,337,338,342,343,344,347,348,350,351,352,353,355,358,361,364,367,368,369,370,371,375,376,378,379,380,381,382,386,391,392,393,394,395,407,408,410,411,414,417,418,422,424,426,428,429,431,433,434,435,436,445,446,447,449,450,454,457,458,459,462,465,471,476,480,486,487,488,497,500,502,503,508,510,514,520,521,522,523,525,531,535,536,538,542,546,550,556,566,568,574,579,582,583,586,587,590,591,592,594,595,600,602,603,604,606,610,611,616,620,624,634,635,636,638,646,647,648,649,653,654,657,662,663,664,667,668,671,678,680,682,683,686,694,696,700,702,703,706,710,711,714,715,716,718,719,722,723,728,730,731,732,734,738,739,744,746,747,750,751,752,754,755,762,763,764,766,842,843,844,846,847,850,851,906,907,908,910,911,914,915]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_735 (d : ℕ) (hd : d % 4096 = 735) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 961 735
    (0x44004440000000000000444044000000440044400000000044000000000000004400444000000000000044404400) (0x134003520000000000000352134010001340035200000000134000000000000013400352000000000000035213401) (0x114001500000000000000150114010001140015000000000114000000000000011400150000000000000015011401)
    [12,17,18,22,24,28,30,34,40,43,46,49,50,54,56,58,60,66,67,72,76,81,82,83,84,86,90,92,97,102,104,105,106,110,111,113,114,123,130,131,134,136,139,140,145,146,147,148,150,152,154,156,162,166,170,171,174,178,179,184,194,203,204,208,209,210,211,212,214,218,222,227,232,238,239,242,243,248,252,256,260,264,266,273,274,275,278,280,282,284,286,296,299,305,306,310,314,330,332,334,335,337,338,340,342,344,348,354,361,369,370,376,382,384,387,390,392,395,396,400,401,402,404,406,408,410,411,414,418,422,427,433,434,435,438,442,443,444,446,450,460,462,464,465,466,467,468,470,474,475,482,483,488,491,492,494,497,498,502,506,507,508,510,512,516,520,522,523,524,526,529,532,534,538,539,540,546,554,556,561,566,568,570,586,587,588,591,594,595,596,603,604,610,616,618,619,623,632,636,656,659,660,668,682,683,684,689,690,691,694,698,699,700,702,715,716,718,720,724,731,734,736,738,746,751,754,755,786,787,792,810,811,812,817,818,822,824,826,827,830,843,844,846,852,859,862,866,874,879,882,883,914,915,920,946,947,952,960]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_2783 (d : ℕ) (hd : d % 4096 = 2783) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 961 2783
    (0x4400444000000000000044404400000044004440000000004400000000000000000000000000000000000000000000000000000000000000000000000000000044004440000000000000444044000000440044400000000044000000000000004400444000000000000044404400) (0x13400352000000000000035213401000134003520000000013400000000000000000000000000000000000000000000000000000000000000000000000000000134003520000000000000352134010001340035200000000134000000000000013400352000000000000035213401) (0x11400150000000000000015011401000114001500000000011400000000000000000000000000000000000000000000000000000000000000000000000000000114001500000000000000150114010001140015000000000114000000000000011400150000000000000015011401)
    [2,11,12,18,27,28,34,42,46,49,54,58,59,60,62,66,67,72,79,81,86,97,98,102,104,105,106,107,108,111,113,114,123,130,131,134,136,139,140,145,146,147,148,150,152,154,156,162,166,172,174,177,179,182,186,187,190,194,206,208,209,210,211,214,218,219,226,227,232,234,238,248,252,256,260,264,266,273,278,282,284,286,296,299,305,306,310,314,330,332,334,335,337,338,340,342,344,348,354,361,369,370,376,382,384,387,390,392,395,396,400,401,402,404,406,408,410,411,414,418,422,427,433,434,435,438,442,443,444,446,450,460,462,464,465,466,467,468,470,474,475,482,483,488,491,492,494,497,498,502,506,507,508,510,512,516,520,522,523,524,526,529,532,534,538,539,540,546,554,556,561,566,568,570,586,587,588,591,594,595,596,603,604,610,616,618,619,623,632,636,656,659,660,668,682,683,684,689,690,691,694,698,699,700,702,715,716,718,720,724,731,734,736,738,746,751,754,755,786,787,792,810,811,812,817,818,822,824,826,827,830,843,844,846,852,859,862,866,874,879,882,883,914,915,920,946,947,952,960]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_991 (d : ℕ) (hd : d % 4096 = 991) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 961 991
    (0x4400444000000000440000000000000044004440000000000000000000000000000000000000000000000000000000000000000000000000000044404400) (0x13400352000000001340000000000000134003520000000000000000000000000000000000000000000000000000000000000000000000000000035213401) (0x11400150000000001140000000000000114001500000000000000000000000000000000000000000000000000000000000000000000000000000015011401)
    [7,10,14,18,26,30,33,38,41,42,45,50,54,57,58,59,61,65,69,70,78,81,83,84,85,86,87,88,89,90,101,102,107,108,109,110,114,120,121,122,123,124,125,129,136,137,141,142,147,150,151,152,153,154,157,158,167,168,169,173,174,177,178,182,183,184,186,195,200,204,210,212,218,220,223,225,226,227,230,232,233,236,237,240,243,247,248,250,251,255,260,264,266,268,270,272,280,282,286,289,290,294,297,299,301,306,311,315,322,328,331,335,344,346,347,350,354,358,363,367,369,374,379,380,382,384,386,392,400,402,403,404,408,411,418,424,428,440,450,451,458,459,460,462,468,472,474,475,476,479,483,490,494,496,498,499,504,512,514,522,523,524,538,539,540,552,554,555,562,572,579,586,587,590,594,600,602,603,604,607,619,620,622,632,640,642,652,656,660,664,674,680,682,683,684,690,691,706,707,712,716,724,728,736,744,746,747,748,750,751,754,760,770,771,776,780,784,788,810,811,824,828,834,835,840,848,850,851,872,876,878,879,883,888,892,896,898,899,900,914,915,920,930,931,946,947,952,960]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_3039 (d : ℕ) (hd : d % 4096 = 3039) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 961 3039
    (0x44000000000000004400444000000000000000000000000044004440000000004400000000000000000000000000000000000000000000004400444000000000440000000000000044004440000000000000000000000000000000000000000000000000000000000000000000000000000044404400) (0x134000000000000013400352000000000000000000000000134003520000000013400000000000000000000000000000000000000000000013400352000000001340000000000000134003520000000000000000000000000000000000000000000000000000000000000000000000000000035213401) (0x114000000000000011400150000000000000000000000000114001500000000011400000000000000000000000000000000000000000000011400150000000001140000000000000114001500000000000000000000000000000000000000000000000000000000000000000000000000000015011401)
    [1,2,6,7,8,12,18,24,27,28,30,33,38,40,41,43,44,45,49,50,57,61,62,65,66,69,70,72,75,79,81,83,85,86,87,89,90,91,101,102,104,108,109,114,121,122,123,125,129,136,137,140,141,142,147,150,151,153,154,157,158,167,169,170,171,172,173,174,177,178,182,183,186,188,194,204,208,211,212,218,220,223,225,230,233,237,238,239,240,242,243,247,248,250,251,252,255,258,259,264,266,268,270,272,274,275,282,286,289,290,294,297,299,301,306,311,315,322,328,331,335,344,346,347,350,354,358,363,367,369,374,379,380,382,384,386,392,400,402,403,404,408,411,418,424,428,440,450,451,458,459,460,462,468,472,474,475,476,479,483,490,494,496,498,499,504,512,514,522,523,524,538,539,540,552,554,555,562,572,579,586,587,590,594,600,602,603,604,607,619,620,622,632,640,642,652,656,660,664,674,680,682,683,684,690,691,706,707,712,716,724,728,736,744,746,747,748,750,751,754,760,770,771,776,780,784,788,810,811,824,828,834,835,840,848,850,851,872,876,878,879,883,888,892,896,898,899,900,914,915,920,930,931,946,947,952,960]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_495 (d : ℕ) (hd : d % 4096 = 495) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 1333 495
    (0x40440000400000004044000000000000000000000000000000000000004440) (0x120340001200000012034000000000000000000000000000000000000003521) (0x100140001000000010014000000000000000000000000000000000000001501)
    [1,7,9,11,12,13,14,23,24,25,26,28,33,34,40,42,44,49,58,59,60,61,65,68,70,71,73,75,76,78,82,88,89,90,92,98,107,108,118,119,120,122,123,124,126,128,132,134,136,139,150,151,152,153,155,156,157,161,162,163,166,167,170,171,172,182,186,190,191,192,194,195,196,198,215,216,217,218,221,222,223,225,227,230,231,238,239,240,242,243,246,248,252,256,258,259,260,262,264,268,274,279,280,282,283,286,296,299,302,306,307,312,315,316,319,321,322,323,326,328,330,332,334,335,338,342,343,346,347,349,351,353,354,359,360,362,364,367,369,370,374,375,376,378,379,382,383,387,392,396,398,406,410,418,419,424,426,428,433,435,438,439,442,448,449,451,456,459,463,465,467,470,473,474,475,477,478,479,480,483,487,490,492,494,495,498,499,500,502,504,506,511,512,514,515,516,518,524,526,530,535,537,538,539,541,551,556,558,562,566,570,571,575,577,580,584,586,587,594,598,602,604,605,606,614,615,616,623,624,625,626,630,631,632,634,635,636,640,642,651,652,658,662,664,670,674,675,682,684,689,690,691,694,695,698,702,703,704,705,706,708,712,715,718,721,726,729,731,732,733,734,735,736,738,739,743,744,746,750,751,754,756,758,762,764,766,768,771,772,774,776,791,793,794,795,796,797,798,802,807,814,818,819,822,827,830,831,835,838,840,842,844,846,847,854,858,860,862,865,870,872,875,876,882,883,890,891,892,898,899,906,910,914,923,926,930,931,936,947,956,958,959,960,963,964,968,972,974,975,976,984,988,990,994,995,1000,1010,1012,1020,1028,1032,1036,1042,1048,1050,1052,1054,1064,1074,1075,1080,1084,1086,1087,1092,1102,1103,1106,1118,1122,1132,1136,1138,1154,1156,1160,1170,1200,1204,1216,1232,1244,1250,1260,1268,1308,1314,1324,1332]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_2543 (d : ℕ) (hd : d % 4096 = 2543) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 1333 2543
    (0x404400004000000040440000000000000000000000000000000000000044400000000000000000000000000000000000000000000000000000000000000000004044000040000000404400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040440000400000004044000000000000000000000000000000000000004440) (0x1203400012000000120340000000000000000000000000000000000000035210000000000000000000000000000000000000000000000000000000000000000012034000120000001203400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120340001200000012034000000000000000000000000000000000000003521) (0x1001400010000000100140000000000000000000000000000000000000015010000000000000000000000000000000000000000000000000000000000000000010014000100000001001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100140001000000010014000000000000000000000000000000000000001501)
    [8,9,10,12,13,14,17,23,25,28,30,33,42,43,46,51,54,55,56,62,63,70,71,73,76,77,81,82,86,89,90,91,94,98,103,104,107,108,115,118,120,124,126,129,132,135,136,138,142,145,146,150,151,153,154,157,158,162,163,167,170,172,174,175,177,179,183,184,187,188,190,191,192,193,194,195,198,203,204,206,207,209,210,214,215,216,218,225,230,234,240,242,243,244,252,254,260,264,266,280,281,284,285,286,289,290,294,295,298,302,306,307,310,315,318,319,321,322,323,328,331,332,335,338,343,346,347,348,349,358,359,360,362,363,364,367,369,370,371,374,375,376,380,382,383,386,387,388,392,394,396,406,410,411,412,414,419,424,426,433,438,439,442,444,446,447,448,449,452,459,460,462,465,467,470,472,473,474,475,477,479,480,487,488,490,494,495,499,500,502,504,506,508,511,512,514,515,518,520,526,535,537,541,545,550,551,552,554,555,566,568,572,574,575,577,578,579,580,584,588,590,598,600,602,603,605,607,610,614,615,623,625,626,630,631,632,634,635,640,651,658,662,664,670,674,675,682,684,689,690,691,694,695,698,702,703,704,705,706,708,712,715,718,721,726,729,731,732,733,734,735,736,738,739,743,744,746,750,751,754,756,758,762,764,766,768,771,772,774,776,791,793,794,795,796,797,798,802,807,814,818,819,822,827,830,831,835,838,840,842,844,846,847,854,858,860,862,865,870,872,875,876,882,883,890,891,892,898,899,906,910,914,923,926,930,931,936,947,956,958,959,960,963,964,968,972,974,975,976,984,988,990,994,995,1000,1010,1012,1020,1028,1032,1036,1042,1048,1050,1052,1054,1064,1074,1075,1080,1084,1086,1087,1092,1102,1103,1106,1118,1122,1132,1136,1138,1154,1156,1160,1170,1200,1204,1216,1232,1244,1250,1260,1268,1308,1314,1324,1332]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_511 (d : ℕ) (hd : d % 4096 = 511) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 768 511
    (0x4440440044400000444044000000000000000000000000000000000000000000) (0x13521340135200001352134000000000000000000000000000000000000000001) (0x11501140115000001150114000000000000000000000000000000000000000001)
    [2,6,7,8,9,11,13,23,24,26,30,42,44,46,47,49,50,52,54,56,58,59,62,65,66,71,75,76,78,81,86,91,96,99,104,106,107,110,111,114,122,124,126,130,138,139,142,156,162,168,178,179,180,184,194,200,204,211,216,220,224,228,266,267,268,273,274,278,280,282,283,284,286,290,298,299,300,303,305,306,308,310,314,315,316,321,327,328,331,334,337,338,342,347,348,352,354,355,362,363,364,366,367,372,378,382,392,394,395,398,412,418,424,434,435,436,440,447,450,456,460,467,472,476,480,484,522,523,524,529,530,534,536,538,539,540,542,546,554,555,556,559,561,562,564,566,570,571,572,577,583,584,587,590,593,594,598,603,604,608,610,611,618,619,620,622,623,628,634,638,648,650,651,654,668,674,680,690,691,692,696,703,706,712,716,723,728,732,736,740,767]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_2559 (d : ℕ) (hd : d % 4096 = 2559) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 768 2559
    (0x444044004440000044404400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004440440044400000444044000000000000000000000000000000000000000000) (0x352134013520000135213400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013521340135200001352134000000000000000000000000000000000000000001) (0x150114011500000115011400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011501140115000001150114000000000000000000000000000000000000000001)
    [2,8,11,12,18,24,26,27,28,30,34,39,42,43,46,47,49,50,51,52,54,55,56,58,60,62,65,66,71,72,76,78,79,81,86,91,95,96,99,104,106,107,110,111,114,122,124,126,130,138,139,142,156,162,168,178,179,180,184,194,200,204,211,216,220,224,228,266,267,268,273,274,278,280,282,283,284,286,290,298,299,300,303,305,306,308,310,314,315,316,321,327,328,331,334,337,338,342,347,348,352,354,355,362,363,364,366,367,372,378,382,392,394,395,398,412,418,424,434,435,436,440,447,450,456,460,467,472,476,480,484,522,523,524,529,530,534,536,538,539,540,542,546,554,555,556,559,561,562,564,566,570,571,572,577,583,584,587,590,593,594,598,603,604,608,610,611,618,619,620,622,623,628,634,638,648,650,651,654,668,674,680,690,691,692,696,703,706,712,716,723,728,732,736,740,767]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_767 (d : ℕ) (hd : d % 4096 = 767) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 768 767
    (0x444044004440000000000000000000004440440044400000444044000000000044404400444000000000000000000000) (0x1352134013520000000000000000000003521340135200001352134000000000135213401352000000000000000000001) (0x1150114011500000000000000000000001501140115000001150114000000000115011401150000000000000000000001)
    [1,2,6,9,10,13,14,23,27,28,34,35,39,42,46,47,49,50,51,52,54,55,58,59,62,65,72,74,75,76,81,86,92,95,96,99,106,108,110,111,122,123,126,130,136,138,140,142,147,156,159,162,168,175,176,178,179,184,188,191,194,200,204,208,210,211,216,220,223,224,227,228,236,239,244,264,267,270,273,274,278,282,283,286,291,298,299,302,305,306,307,308,310,312,314,318,321,330,332,335,337,342,348,352,355,362,364,366,367,378,379,382,386,392,394,396,398,403,412,415,418,424,431,432,434,435,440,444,450,456,460,464,466,467,472,476,479,480,483,484,492,495,500,524,530,547,556,559,564,575,639,767]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_2815 (d : ℕ) (hd : d % 4096 = 2815) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 768 2815
    (0x444044004440000044404400000000000000000000000000000000000000000000000000000000000000000000000000444044004440000000000000000000004440440044400000444044000000000044404400444000000000000000000000) (0x352134013520000135213400000000000000000000000000000000000000000000000000000000000000000000000001352134013520000000000000000000003521340135200001352134000000000135213401352000000000000000000001) (0x150114011500000115011400000000000000000000000000000000000000000000000000000000000000000000000001150114011500000000000000000000001501140115000001150114000000000115011401150000000000000000000001)
    [1,2,6,9,11,13,14,17,22,23,26,27,30,42,43,44,46,47,49,50,51,54,56,58,62,65,74,76,79,81,86,92,96,99,106,108,110,111,122,123,126,130,136,138,140,142,147,156,159,162,168,175,176,178,179,184,188,191,194,200,204,208,210,211,216,220,223,224,227,228,236,239,244,264,267,270,273,274,278,282,283,286,291,298,299,302,305,306,307,308,310,312,314,318,321,330,332,335,337,342,348,352,355,362,364,366,367,378,379,382,386,392,394,396,398,403,412,415,418,424,431,432,434,435,440,444,450,456,460,464,466,467,472,476,479,480,483,484,492,495,500,524,530,547,556,559,564,575,639,767]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

def H1 : Prop := ∀ d : ℕ,
  (d % 1024 ∈ ({879, 959} : Finset ℕ) ∨ d % 2048 = 1919) →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

def H2 : Prop := ∀ d : ℕ,
  d % 2048 ∈ ({1759, 2015} : Finset ℕ) →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

def H3 : Prop := ∀ d : ℕ,
  d % 2048 ∈ ({751, 1007, 1519, 1775, 2031} : Finset ℕ) →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

def H4 : Prop := ∀ d : ℕ,
  d % 2048 ∈ ({1023, 1535, 1791, 2047} : Finset ℕ) →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_330240_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with c111 | c127 | c191 | c223 | c239 | c255
  · by_cases a111 : d % 512 = 111
    · rcases (show d % 1024 = 111 ∨ d % 1024 = 623 by omega) with h | h
      · exact pivot_k10_111 d h
      · exact pivot_k10_623 d h
    · by_cases a367 : d % 1024 = 367
      · rcases (show d % 2048 = 367 ∨ d % 2048 = 1391 by omega) with h | h
        · exact pivot_k11_367 d h
        · exact pivot_k11_1391 d h
      · exact h1 d (Or.inl (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega))
  · by_cases a127 : d % 512 = 127
    · rcases (show d % 1024 = 127 ∨ d % 1024 = 639 by omega) with h | h
      · exact pivot_k10_127 d h
      · exact pivot_k10_639 d h
    · by_cases a383 : d % 1024 = 383
      · rcases (show d % 2048 = 383 ∨ d % 2048 = 1407 by omega) with h | h
        · exact pivot_k11_383 d h
        · exact pivot_k11_1407 d h
      · by_cases a895 : d % 2048 = 895
        · rcases (show d % 4096 = 895 ∨ d % 4096 = 2943 by omega) with h | h
          · exact pivot_k12_895 d h
          · exact pivot_k12_2943 d h
        · exact h1 d (Or.inr (by omega))
  · by_cases a191 : d % 512 = 191
    · rcases (show d % 1024 = 191 ∨ d % 1024 = 703 by omega) with h | h
      · exact pivot_k10_191 d h
      · exact pivot_k10_703 d h
    · by_cases a447 : d % 1024 = 447
      · rcases (show d % 2048 = 447 ∨ d % 2048 = 1471 by omega) with h | h
        · exact pivot_k11_447 d h
        · exact pivot_k11_1471 d h
      · exact h1 d (Or.inl (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega))
  · by_cases a223 : d % 1024 = 223
    · rcases (show d % 2048 = 223 ∨ d % 2048 = 1247 by omega) with h | h
      · exact pivot_k11_223 d h
      · exact pivot_k11_1247 d h
    · by_cases a479 : d % 1024 = 479
      · rcases (show d % 2048 = 479 ∨ d % 2048 = 1503 by omega) with h | h
        · exact pivot_k11_479 d h
        · exact pivot_k11_1503 d h
      · by_cases a735 : d % 2048 = 735
        · rcases (show d % 4096 = 735 ∨ d % 4096 = 2783 by omega) with h | h
          · exact pivot_k12_735 d h
          · exact pivot_k12_2783 d h
        · by_cases a991 : d % 2048 = 991
          · rcases (show d % 4096 = 991 ∨ d % 4096 = 3039 by omega) with h | h
            · exact pivot_k12_991 d h
            · exact pivot_k12_3039 d h
          · exact h2 d (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  · by_cases a239 : d % 1024 = 239
    · rcases (show d % 2048 = 239 ∨ d % 2048 = 1263 by omega) with h | h
      · exact pivot_k11_239 d h
      · exact pivot_k11_1263 d h
    · by_cases a495 : d % 2048 = 495
      · rcases (show d % 4096 = 495 ∨ d % 4096 = 2543 by omega) with h | h
        · exact pivot_k12_495 d h
        · exact pivot_k12_2543 d h
      · exact h3 d (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  · by_cases a255 : d % 1024 = 255
    · rcases (show d % 2048 = 255 ∨ d % 2048 = 1279 by omega) with h | h
      · exact pivot_k11_255 d h
      · exact pivot_k11_1279 d h
    · by_cases a511 : d % 2048 = 511
      · rcases (show d % 4096 = 511 ∨ d % 4096 = 2559 by omega) with h | h
        · exact pivot_k12_511 d h
        · exact pivot_k12_2559 d h
      · by_cases a767 : d % 2048 = 767
        · rcases (show d % 4096 = 767 ∨ d % 4096 = 2815 by omega) with h | h
          · exact pivot_k12_767 d h
          · exact pivot_k12_2815 d h
        · exact h4 d (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)

end OMA.R_mo_330240_R2_H2_R1_H2_R1
