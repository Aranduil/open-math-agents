import OMAReductions.R_mo_330240_R2_H1_R1

/-!
Reduce OMA.R_mo_330240_R2_H1_R1.H2 (the 20 remaining lifts mod 512 of {14, 30, 46, 62} mod 64)
by proving unconditional monic pivots for 16 residue classes via our O(W) reflected
three-term recurrence certificate fast_band_pivot (reused from
reductions/mo-330240.R2.H1.R1.H1.R1.lean):

- mod 1024 (k = 10, W = 337): {62, 574} — closes d % 512 = 62 (12.5% of 62 mod 64)
- mod 2048 (k = 11, W = 498): {206, 1230, 318, 1342} — closes d % 1024 in {206, 318}
- mod 2048 (k = 11, W = 529): {126, 1150} — closes d % 1024 = 126
- mod 4096 (k = 12, W = 961): {94, 350, 2142, 2398} — closes d % 2048 in {94, 350}
- mod 4096 (k = 12, W = 982): {718, 2766} — closes d % 2048 = 718
- mod 4096 (k = 12, W = 1333): {462, 2510} — closes d % 2048 = 462

Altogether this closes 28/160 (17.5%) of the parent hypothesis (50% of its 14 mod 64 lifts,
25% of 62 mod 64, and 12.5% of its 30 mod 64 lifts), and splits the remainder into:
- H1: remaining d % 64 in {14, 62}
- H2: remaining d % 64 = 30
- H3: remaining d % 64 = 46
-/

namespace OMA.R_mo_330240_R2_H1_R1_H2_R1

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

private lemma pivot_k10_62 (d : ℕ) (hd : d % 1024 = 62) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 10 337 62
    (0xece00000) (0x44400000) (0x135200001)
    [2,3,6,10,11,14,23,24,25,26,28,30,39,45,46,47,48,50,52,58,59,61,62,63,71,76,78,82,88,93,95,96,98,103,104,108,112,114,117,123,124,125,127,131,132,140,141,147,148,153,155,157,159,161,163,164,167,169,171,176,178,179,188,194,199,200,201,203,204,207,211,217,219,223,227,231,235,236,237,242,243,245,249,258,263,264,265,269,271,274,279,281,283,284,285,287,289,291,292,300,301,304,305,329,332,336]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k10_574 (d : ℕ) (hd : d % 1024 = 574) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 10 337 574
    (0xece000000000000000000000ece0ec0000000000000000000000000000000000ece00000) (0x444000000000000000000000444044000000000000000000000000000000000044400000) (0x1352000010000000000000000352134000000000000000000000000000000000135200001)
    [2,6,8,9,10,11,14,19,23,24,25,26,27,29,30,31,35,41,43,46,47,51,52,53,57,58,59,61,62,63,66,72,73,75,78,79,82,83,88,89,91,93,96,98,99,104,107,109,112,115,121,123,124,125,127,130,131,132,135,136,143,144,146,147,148,151,156,167,169,171,172,173,177,178,179,188,194,199,200,201,203,204,207,211,217,219,223,227,231,235,236,237,242,243,245,249,258,263,264,265,269,271,274,279,281,283,284,285,287,289,291,292,300,301,304,305,329,332,336]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_206 (d : ℕ) (hd : d % 2048 = 206) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 498 206
    (0xe000e000000000ece000e000e0) (0x40004000000000444000400040) (0x121012000000000352101200121)
    [2,6,9,10,12,14,18,19,24,25,27,28,32,35,41,44,47,59,60,61,66,67,71,73,77,79,83,91,92,95,96,99,100,105,108,109,123,124,128,131,145,157,163,164,165,189,196,201,211,212,219,220,221,227,235,236,237,249,251,253,255,256,259,265,292,293,301,323,339,340,347,348,349,355,363,364,365,377,379,381,383,384,387,393,420,421,429,452,457,461,481,497]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_1230 (d : ℕ) (hd : d % 2048 = 1230) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 498 1230
    (0xe000e00000000000000000000000000000000000000000000000000000000000e000e000000000ece000e000e0) (0x400040000000000000000000000000000000000000000000000000000000000040004000000000444000400040) (0x1210120000000000000000000000000000000000000000000000000000000000121012000000000352101200121)
    [2,3,6,7,9,10,12,13,14,15,18,24,27,28,31,32,35,41,44,57,60,61,75,76,77,93,96,100,107,109,111,125,127,137,141,157,161,163,164,165,189,196,201,211,212,219,220,221,227,235,236,237,249,251,253,255,256,259,265,292,293,301,323,339,340,347,348,349,355,363,364,365,377,379,381,383,384,387,393,420,421,429,452,457,461,481,497]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_318 (d : ℕ) (hd : d % 2048 = 318) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 498 318
    (0xece0000000000000ece0000000000000ece00000) (0x4440000000000000444000000000000044400000) (0x13520000100000001352000000000000135200001)
    [3,10,11,12,13,14,15,18,19,25,27,28,36,39,41,42,43,48,50,51,52,53,57,59,60,61,63,66,67,71,72,73,75,76,78,79,87,88,91,95,98,100,103,104,108,109,110,112,115,116,119,123,124,126,128,131,137,142,143,147,151,155,156,157,160,161,162,164,167,175,177,180,184,194,195,200,202,206,211,216,220,221,223,226,231,232,233,236,238,242,243,244,245,249,253,254,255,259,265,268,269,270,274,275,285,287,288,289,290,291,295,300,306,308,311,312,315,316,319,322,323,327,329,332,333,339,345,352,368,373,377,381,384,388,396,397,399,401,402,404,407,409,411,412,413,415,417,419,420,421,425,429,433,457,460,461,463,466,471,475,476,479,483,484,489,493,497]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_1342 (d : ℕ) (hd : d % 2048 = 1342) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 498 1342
    (0xece0000000000000ece000000000000000000000000000000000000000000000ece0000000000000ece0000000000000ece00000) (0x44400000000000004440000000000000000000000000000000000000000000004440000000000000444000000000000044400000) (0x135200001000000013520000000000000000000000000000000000000000000013520000100000001352000000000000135200001)
    [6,7,8,12,13,23,25,28,29,34,36,39,40,41,44,46,50,56,59,71,74,76,77,87,91,93,95,96,98,100,103,104,108,109,110,112,115,116,119,123,124,126,128,131,140,141,142,146,147,157,159,160,161,162,163,167,169,173,175,180,184,194,195,200,202,206,211,216,220,221,223,226,231,232,233,236,238,242,243,244,245,249,253,254,255,259,265,268,269,270,274,275,285,287,288,289,290,291,295,300,306,308,311,312,315,316,319,322,323,327,329,332,333,339,345,352,368,373,377,381,384,388,396,397,399,401,402,404,407,409,411,412,413,415,417,419,420,421,425,429,433,457,460,461,463,466,471,475,476,479,483,484,489,493,497]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_126 (d : ℕ) (hd : d % 2048 = 126) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 529 126
    (0xece0ec0000000000) (0x4440440000000000) (0x13521340000000001)
    [3,9,11,12,14,19,25,27,29,31,34,41,42,45,47,53,55,59,60,66,71,74,75,77,80,82,91,92,93,95,96,97,100,103,104,107,109,111,114,115,116,117,120,121,123,124,125,127,130,131,139,143,151,155,156,159,162,169,173,179,183,184,185,187,191,194,199,200,205,207,210,215,217,219,220,221,223,224,225,227,228,233,237,241,256,281,283,285,287,291,292,295,297,300,301,303,304,306,308,309,313,315,316,317,319,322,327,328,331,338,339,340,343,345,347,348,349,351,353,355,356,364,365,368,369,409,411,413,415,419,420,423,425,428,429,431,432,434,436,437,441,443,444,445,447,450,455,456,459,466,467,468,471,473,475,476,477,479,481,483,484,492,493,496,497,521,524,528]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k11_1150 (d : ℕ) (hd : d % 2048 = 1150) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 11 529 1150
    (0xece0ec00ece000000000000000000000000000000000000000000000000000000000000000000000ece0ec0000000000) (0x444044004440000000000000000000000000000000000000000000000000000000000000000000004440440000000000) (0x100000000000000000000000000000000352134013520000000000000000000000000000000000000000000000000000000000000000000013521340000000001)
    [7,9,10,14,15,19,23,25,31,35,40,42,43,44,47,52,53,55,57,59,60,72,74,76,80,87,91,93,95,96,97,100,104,105,107,109,112,113,115,120,121,124,131,135,136,137,140,147,151,155,156,157,159,162,164,172,179,181,183,184,185,187,191,192,194,199,200,201,204,205,207,208,210,215,217,219,220,221,223,224,225,227,228,233,237,241,256,281,283,285,287,291,292,295,297,300,301,303,304,306,308,309,313,315,316,317,319,322,327,328,331,338,339,340,343,345,347,348,349,351,353,355,356,364,365,368,369,409,411,413,415,419,420,423,425,428,429,431,432,434,436,437,441,443,444,445,447,450,455,456,459,466,467,468,471,473,475,476,477,479,481,483,484,492,493,496,497,521,524,528]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_94 (d : ℕ) (hd : d % 4096 = 94) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 961 94
    (0xec00ece0ec00) (0x440044404400) (0x1340035213401)
    [2,3,6,7,8,11,13,24,26,27,30,40,41,42,43,45,47,50,57,60,61,63,67,68,75,76,79,87,88,89,90,92,93,94,103,105,106,108,110,111,114,116,119,120,121,124,128,129,130,136,141,143,144,148,151,152,154,155,158,159,168,169,173,175,178,179,183,188,194,199,202,204,206,207,208,212,216,219,220,221,223,233,235,236,239,240,249,257,359,360,362,364,365,366,376,384,679,680,682,684,685,686,696,704,935,936,938,940,941,942,952,960]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_350 (d : ℕ) (hd : d % 4096 = 350) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 961 350
    (0xec00ece0ec000000ec00ece000000000ec00ece0ec00) (0x44004440440000004400444000000000440044404400) (0x134003521340100013400352000000001340035213401)
    [3,6,7,8,9,10,12,13,14,15,19,23,24,25,26,30,31,38,41,42,43,45,47,50,51,55,66,68,70,73,75,77,78,80,82,83,85,86,89,90,92,94,96,102,106,108,110,116,121,129,130,131,132,134,135,138,139,140,145,147,148,149,150,151,154,155,157,158,162,166,167,173,175,178,179,183,184,187,191,196,198,200,206,207,208,210,211,214,215,216,219,220,223,230,232,234,235,238,240,242,243,248,250,253,254,256,257,258,259,263,264,266,268,269,270,272,274,282,285,286,295,297,298,299,302,306,307,311,312,315,316,317,319,320,324,333,339,340,345,349,352,355,361,369,372,377,381,385,389,416,439,440,441,442,443,444,445,446,447,451,454,456,457,459,461,462,464,466,467,468,470,472,474,475,476,478,482,486,488,489,490,491,493,494,498,499,504,506,507,510,511,514,515,519,520,521,522,523,526,527,529,530,538,539,542,543,551,554,556,558,559,562,563,567,568,571,572,575,576,579,580,585,589,597,605,615,616,618,620,622,625,632,640,695,696,697,698,699,700,701,702,703,707,710,712,713,715,717,718,720,722,723,724,726,728,730,731,732,734,738,742,744,745,746,747,749,750,754,755,760,762,763,766,767,770,771,775,776,777,778,779,782,783,785,786,794,795,798,799,807,810,812,814,815,818,819,823,824,827,828,831,832,835,836,841,845,853,861,871,872,874,876,878,881,888,896,935,936,938,940,941,942,952,960]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_2142 (d : ℕ) (hd : d % 4096 = 2142) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 961 2142
    (0xece0ec000000ec00ece000000000ec00ece0ec0000000000000000000000ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec00ece0ec00) (0x4440440000004400444000000000440044404400000000000000000000004400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440044404400) (0x3521340100013400352000000001340035213401000000000000000000013400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001340035213401)
    [2,3,8,10,11,14,15,19,24,26,30,31,38,42,44,50,51,56,57,59,60,66,72,79,84,85,87,88,90,92,93,94,96,104,111,114,115,119,124,130,135,138,140,142,143,144,148,151,154,155,158,159,168,169,173,175,178,179,183,188,194,199,202,204,206,207,208,212,216,219,220,221,223,233,235,236,239,240,249,257,295,296,298,300,301,302,312,320,359,360,362,364,365,366,376,384,679,680,682,684,685,686,696,704,935,936,938,940,941,942,952,960]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_2398 (d : ℕ) (hd : d % 4096 = 2398) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 961 2398
    (0xec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec00ece0ec000000ec00ece000000000ec00ece0ec00) (0x4400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044004440440000004400444000000000440044404400) (0x13400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000134003521340100013400352000000001340035213401)
    [3,7,10,12,14,15,18,19,24,25,26,28,29,30,31,35,39,44,46,50,51,56,57,58,60,62,68,71,72,74,75,78,80,85,91,96,98,103,106,107,109,110,114,122,123,126,127,128,132,134,135,137,138,141,143,146,147,148,149,150,151,152,157,159,162,166,167,168,173,179,184,188,189,195,198,200,201,206,207,208,210,211,214,215,216,219,220,223,230,231,235,236,237,240,242,243,250,253,254,257,258,259,263,264,266,268,269,270,272,274,282,285,286,296,297,299,300,301,306,307,311,315,316,317,319,324,333,339,340,345,349,352,355,361,369,372,377,381,385,389,416,439,440,441,442,443,444,445,446,447,451,454,456,457,459,461,462,464,466,467,468,470,472,474,475,476,478,482,486,488,489,490,491,493,494,498,499,504,506,507,510,511,514,515,519,520,521,522,523,526,527,529,530,538,539,542,543,551,554,556,558,559,562,563,567,568,571,572,575,576,579,580,585,589,597,605,615,616,618,620,622,625,632,640,695,696,697,698,699,700,701,702,703,707,710,712,713,715,717,718,720,722,723,724,726,728,730,731,732,734,738,742,744,745,746,747,749,750,754,755,760,762,763,766,767,770,771,775,776,777,778,779,782,783,785,786,794,795,798,799,807,810,812,814,815,818,819,823,824,827,828,831,832,835,836,841,845,853,861,871,872,874,876,878,881,888,896,935,936,938,940,941,942,952,960]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_718 (d : ℕ) (hd : d % 4096 = 718) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 982 718
    (0xe000e000000000ece000e000e0000000e000e000000000ec0000000000000000e000e000000000ece000e000e0) (0x400040000000004440004000400000004000400000000044000000000000000040004000000000444000400040) (0x1210120000000003521012001210000012101200000000034000000000000000121012000000000352101200121)
    [6,10,11,12,13,14,15,18,19,23,24,28,29,31,32,34,35,36,41,43,51,55,57,60,61,63,66,67,71,73,76,82,87,88,91,94,99,103,107,109,110,111,114,119,120,124,131,136,137,140,141,148,152,153,157,161,165,168,169,172,173,184,187,188,194,196,199,201,203,204,205,207,208,211,212,221,223,226,229,231,236,237,240,243,244,253,255,258,259,263,265,267,268,271,273,275,277,284,287,290,293,295,297,300,301,313,315,316,317,319,322,327,329,332,338,339,340,344,348,349,350,351,352,356,365,366,371,375,376,377,379,380,381,384,386,391,392,396,399,408,409,411,412,419,421,424,425,427,429,440,441,443,447,461,464,468,473,476,477,482,484,485,487,489,495,496,499,500,505,507,508,509,511,512,521,525,531,541,546,547,548,551,557,559,563,572,573,575,579,585,588,589,591,595,601,603,607,608,611,613,619,621,623,635,637,639,643,653,657,673,676,677,685,699,700,701,706,707,708,711,715,716,717,719,732,735,737,739,741,748,749,751,753,755,768,772,797,804,809,813,827,828,829,834,835,839,841,843,844,847,860,863,867,869,876,877,879,883,896,900,925,932,937,941,957,964,969,973,977,981]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_2766 (d : ℕ) (hd : d % 4096 = 2766) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 982 2766
    (0xe000e000000000ece000e000e0000000e000e000000000ec00000000000000000000000000000000000000000000000000000000000000000000000000000000e000e000000000ece000e000e0000000e000e000000000ec0000000000000000e000e000000000ece000e000e0) (0x40004000000000444000400040000000400040000000004400000000000000000000000000000000000000000000000000000000000000000000000000000000400040000000004440004000400000004000400000000044000000000000000040004000000000444000400040) (0x121012000000000352101200121000001210120000000003400000000000000000000000000000000000000000000000000000000000000000000000000000001210120000000003521012001210000012101200000000034000000000000000121012000000000352101200121)
    [2,3,7,9,10,12,18,19,23,25,28,31,36,39,43,44,45,47,51,55,59,61,63,66,71,79,82,87,88,93,94,96,99,100,101,103,109,110,111,114,115,119,120,123,125,127,136,137,140,141,148,152,153,157,161,165,168,169,172,173,184,189,195,196,205,208,211,212,220,221,226,227,231,239,240,244,253,255,256,258,259,260,263,265,267,268,271,273,275,277,284,285,287,290,292,293,295,300,313,315,316,317,319,322,327,329,332,338,339,340,344,348,349,350,351,352,356,365,366,371,375,376,377,379,380,381,384,386,391,392,396,399,408,409,411,412,419,421,424,425,427,429,440,441,443,447,461,464,468,473,476,477,482,484,485,487,489,495,496,499,500,505,507,508,509,511,512,521,525,531,541,546,547,548,551,557,559,563,572,573,575,579,585,588,589,591,595,601,603,607,608,611,613,619,621,623,635,637,639,643,653,657,673,676,677,685,699,700,701,706,707,708,711,715,716,717,719,732,735,737,739,741,748,749,751,753,755,768,772,797,804,809,813,827,828,829,834,835,839,841,843,844,847,860,863,867,869,876,877,879,883,896,900,925,932,937,941,957,964,969,973,977,981]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_462 (d : ℕ) (hd : d % 4096 = 462) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 1333 462
    (0xe000e000000000ec000000000000000000000000000000ece000e000e0) (0x4000400000000044000000000000000000000000000000444000400040) (0x12101200000000034000000000000000000000000000000352101200121)
    [2,7,9,10,12,18,19,24,25,26,30,32,34,35,36,39,42,43,44,46,47,55,58,60,62,63,67,72,75,76,77,79,82,83,84,88,91,96,98,100,103,104,105,106,108,109,110,124,126,127,130,135,140,141,143,144,145,146,148,151,152,153,157,159,162,163,168,169,171,184,186,189,190,191,195,200,201,205,207,208,212,215,217,220,225,226,227,228,240,242,247,248,250,254,257,258,260,263,264,269,271,272,275,277,279,289,291,295,297,299,303,312,316,317,322,327,329,333,335,339,343,345,351,352,354,355,361,364,368,370,371,375,376,377,378,380,382,383,384,386,391,392,393,395,400,402,403,408,409,412,413,415,416,417,418,419,421,423,428,429,431,435,443,450,451,455,457,466,467,471,472,473,475,481,484,485,487,489,491,492,493,495,496,497,500,501,506,509,510,511,512,513,514,515,519,520,524,528,535,543,544,545,546,547,548,553,555,562,567,568,570,572,574,575,579,584,587,589,607,608,610,613,615,620,626,631,633,634,636,637,638,640,648,649,656,658,664,665,668,669,674,677,679,685,691,697,699,700,701,703,706,708,711,722,724,727,728,731,732,733,736,739,740,743,745,747,751,756,761,762,764,765,766,768,769,770,771,775,776,777,780,784,785,787,788,791,793,796,797,799,801,802,803,809,811,812,813,818,823,824,825,826,828,829,830,831,835,840,847,852,855,857,860,864,866,867,869,876,880,882,889,891,892,895,905,907,908,909,915,916,921,923,924,929,931,933,939,940,941,953,955,956,963,969,973,979,980,985,988,989,992,993,996,1004,1005,1008,1009,1017,1020,1023,1033,1041,1059,1060,1113,1116,1117,1120,1124,1132,1133,1136,1145,1148,1151,1161,1169,1171,1172,1187,1188,1267,1268,1331,1332]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

private lemma pivot_k12_2510 (d : ℕ) (hd : d % 4096 = 2510) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  apply fast_band_pivot 12 1333 2510
    (0xe000e000000000ec000000000000000000000000000000ece000e000e00000000000000000000000000000000000000000000000000000000000000000000000e000e000000000ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000e000000000ec000000000000000000000000000000ece000e000e0) (0x40004000000000440000000000000000000000000000004440004000400000000000000000000000000000000000000000000000000000000000000000000000400040000000004400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000400000000044000000000000000000000000000000444000400040) (0x121012000000000340000000000000000000000000000003521012001210000000000000000000000000000000000000000000000000000000000000000000001210120000000003400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012101200000000034000000000000000000000000000000352101200121)
    [2,3,6,10,11,14,18,19,23,25,26,28,29,30,35,36,39,42,44,46,50,56,73,76,79,82,83,88,91,99,101,104,106,109,110,111,114,119,122,123,124,125,127,128,130,135,136,137,140,141,143,145,148,151,156,159,164,165,167,168,169,171,173,179,184,185,186,187,188,190,194,195,196,199,200,201,205,207,208,210,216,217,219,221,224,225,226,231,233,235,239,240,242,244,247,248,249,252,253,256,259,260,265,268,269,271,273,276,277,281,284,285,287,290,295,300,301,303,306,311,314,316,317,318,323,328,329,331,332,333,335,339,340,348,349,352,355,356,367,368,371,375,376,377,378,380,382,384,386,391,392,396,397,400,402,404,408,411,413,415,416,418,419,420,423,427,431,435,441,444,450,455,461,466,468,471,472,475,476,477,480,485,487,489,491,495,499,501,505,506,508,509,510,512,513,514,515,519,520,521,524,528,529,535,543,544,545,546,553,555,562,567,568,569,570,573,574,578,579,583,584,588,589,591,601,604,608,610,611,615,617,621,623,626,631,633,634,635,636,637,638,639,640,648,656,657,658,659,660,664,665,668,669,674,677,679,685,691,697,699,700,701,703,706,708,711,722,724,727,728,731,732,733,736,739,740,743,745,747,751,756,761,762,764,765,766,768,769,770,771,775,776,777,780,784,785,787,788,791,793,796,797,799,801,802,803,809,811,812,813,818,823,824,825,826,828,829,830,831,835,840,847,852,855,857,860,864,866,867,869,876,880,882,889,891,892,895,905,907,908,909,915,916,921,923,924,929,931,933,939,940,941,953,955,956,963,969,973,979,980,985,988,989,992,993,996,1004,1005,1008,1009,1017,1020,1023,1033,1041,1059,1060,1113,1116,1117,1120,1124,1132,1133,1136,1145,1148,1151,1161,1169,1171,1172,1187,1188,1267,1268,1331,1332]
    (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d hd

def H1 : Prop := ∀ d : ℕ, d % 64 ∈ ({14, 62} : Finset ℕ) →
  d % 256 ∉ ({14, 142} : Finset ℕ) →
  d % 512 ≠ 62 →
  d % 1024 ∉ ({126, 206, 318} : Finset ℕ) →
  d % 2048 ∉ ({462, 718} : Finset ℕ) →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

def H2 : Prop := ∀ d : ℕ, d % 64 = 30 →
  d % 256 ∉ ({30, 158} : Finset ℕ) →
  d % 2048 ∉ ({94, 350} : Finset ℕ) →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

def H3 : Prop := ∀ d : ℕ, d % 64 = 46 →
  d % 512 ∉ ({46, 302} : Finset ℕ) →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

theorem main : H1 → H2 → H3 → OMA.R_mo_330240_R2_H1_R1.H2 := by
  intro h1 h2 h3 d hd h256 h512
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd h256 h512
  rcases hd with c14 | c30 | c46 | c62
  · by_cases a206 : d % 1024 = 206
    · have hc : d % 2048 = 206 ∨ d % 2048 = 1230 := by omega
      rcases hc with h | h
      · exact pivot_k11_206 d h
      · exact pivot_k11_1230 d h
    · by_cases a718 : d % 2048 = 718
      · have hc : d % 4096 = 718 ∨ d % 4096 = 2766 := by omega
        rcases hc with h | h
        · exact pivot_k12_718 d h
        · exact pivot_k12_2766 d h
      · by_cases a462 : d % 2048 = 462
        · have hc : d % 4096 = 462 ∨ d % 4096 = 2510 := by omega
          rcases hc with h | h
          · exact pivot_k12_462 d h
          · exact pivot_k12_2510 d h
        · apply h1 d
          · simp [c14]
          · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          · omega
          · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · by_cases a94 : d % 2048 = 94
    · have hc : d % 4096 = 94 ∨ d % 4096 = 2142 := by omega
      rcases hc with h | h
      · exact pivot_k12_94 d h
      · exact pivot_k12_2142 d h
    · by_cases a350 : d % 2048 = 350
      · have hc : d % 4096 = 350 ∨ d % 4096 = 2398 := by omega
        rcases hc with h | h
        · exact pivot_k12_350 d h
        · exact pivot_k12_2398 d h
      · apply h2 d c30
        · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · apply h3 d c46
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · by_cases a62 : d % 512 = 62
    · have hc : d % 1024 = 62 ∨ d % 1024 = 574 := by omega
      rcases hc with h | h
      · exact pivot_k10_62 d h
      · exact pivot_k10_574 d h
    · by_cases a318 : d % 1024 = 318
      · have hc : d % 2048 = 318 ∨ d % 2048 = 1342 := by omega
        rcases hc with h | h
        · exact pivot_k11_318 d h
        · exact pivot_k11_1342 d h
      · by_cases a126 : d % 1024 = 126
        · have hc : d % 2048 = 126 ∨ d % 2048 = 1150 := by omega
          rcases hc with h | h
          · exact pivot_k11_126 d h
          · exact pivot_k11_1150 d h
        · apply h1 d
          · simp [c62]
          · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          · exact a62
          · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton]; omega

end OMA.R_mo_330240_R2_H1_R1_H2_R1
