import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1_H1

open Finset

-- Part 1: Tightened GP descent for 16 <= l and l^3 <= (k + 1)^2 (handles upper half of 16 <= l < 32)
private lemma prefix_bound_tight (k l : ℕ) (hl : 4 ≤ l) (h : ℝ)
    (hh : ((k : ℝ) + 1) * h = 1) (hh0 : 0 ≤ h) :
    (2 : ℝ) ^ l * ((3 * k + 1).choose k : ℝ) ^ l ≤
      ((2 : ℝ) ^ l - 1 + (l : ℝ) * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h) *
        (∑ i ∈ range (k + 1), ((3 * k + 1).choose i : ℝ) ^ l) := by
  let w (i : ℕ) := ((3 * k + 1).choose i : ℝ) ^ l
  let v (i : ℕ) := if i = 0 then (0 : ℝ) else w (i - 1)
  let u (i : ℕ) := (k : ℝ) + 1 - i
  have w0 (i) : 0 ≤ w i := by unfold w; positivity
  have h2l_gt : (1 : ℝ) < (2 : ℝ) ^ l := by
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ l := by
      have : 2 ^ 4 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
      exact_mod_cast this
    linarith
  have hle1 : h ≤ 1 := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have b (i : ℕ) (hi : i ∈ range (k + 1)) :
      (2 : ℝ) ^ l * v i ≤ w i ∧
        w i - (2 : ℝ) ^ l * v i ≤ (l : ℝ) * h * ((3 / 2 * u i - 1 / 2) * w i) := by
    cases i with
    | zero =>
      have hl4 : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      have hw : (1 : ℝ) ≤ (l : ℝ) * h * (3 / 2 * ((k : ℝ) + 1) - 1 / 2) := by
        have hstep : h * (3 / 2 * ((k : ℝ) + 1) - 1 / 2) = 3 / 2 - h / 2 := by
          linear_combination (3 / 2 : ℝ) * hh
        rw [mul_assoc, hstep]
        nlinarith
      simp only [v, if_true, u, Nat.cast_zero, sub_zero, mul_zero]
      rw [← mul_assoc]
      exact ⟨w0 0, le_mul_of_one_le_left (w0 0) hw⟩
    | succ i =>
      have ik : i + 1 ≤ k := by simpa using hi
      have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast ik
      let q := 2 * ((i : ℝ) + 1) / (3 * k + 1 - i)
      have pos : 0 < 3 * (k : ℝ) + 1 - i := by linarith
      have q0 : 0 ≤ q := div_nonneg (by positivity) pos.le
      have q1 : q ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
      have qa : 1 - q ≤ h * (3 / 2 * u (i + 1) - 1 / 2) := by
        have hsub : 1 - q = (3 * ((k : ℝ) - i) - 1) / (3 * k + 1 - i) := by
          unfold q; field_simp [pos.ne']; ring
        rw [hsub, div_le_iff₀ pos]
        have hu_eq : 3 / 2 * u (i + 1) - 1 / 2 = (3 * ((k : ℝ) - i) - 1) / 2 := by
          unfold u; push_cast; ring
        rw [hu_eq]
        have hnum : 0 ≤ 3 * ((k : ℝ) - i) - 1 := by linarith
        have hden : 2 * ((k : ℝ) + 1) ≤ 3 * (k : ℝ) + 1 - i := by linarith
        have hmul := mul_le_mul_of_nonneg_left hden (mul_nonneg hh0 hnum)
        have hcancel : h * (3 * ((k : ℝ) - i) - 1) * (2 * ((k : ℝ) + 1)) =
            2 * (3 * ((k : ℝ) - i) - 1) := by
          linear_combination 2 * (3 * ((k : ℝ) - i) - 1) * hh
        linarith
      have eq : q * ((3 * k + 1).choose (i + 1) : ℝ) = 2 * ((3 * k + 1).choose i : ℝ) := by
        have ch := congrArg (fun j : ℕ => (j : ℝ)) (Nat.choose_succ_right_eq (3 * k + 1) i)
        push_cast [Nat.cast_sub (show i ≤ 3 * k + 1 by omega)] at ch
        unfold q
        rw [div_mul_eq_mul_div, div_eq_iff pos.ne']
        linarith only [ch]
      have e : (2 : ℝ) ^ l * v (i + 1) = q ^ l * w (i + 1) := by
        simp only [v, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, w, ← mul_pow, eq]
      have hq := one_add_mul_le_pow (a := q - 1) (by linarith) l
      rw [show 1 + (q - 1) = q by ring] at hq
      constructor
      · rw [e]
        exact mul_le_of_le_one_left (w0 _) (pow_le_one₀ q0 q1)
      · rw [e, ← one_sub_mul, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (w0 _)
        linarith only [hq, mul_le_mul_of_nonneg_left qa (Nat.cast_nonneg (α := ℝ) l)]
  have vs : ∑ i ∈ range (k + 1), v i = ∑ i ∈ range k, w i := by
    rw [sum_range_succ']; simp [v]
  have ws : ∑ i ∈ range (k + 1), u i * v i =
      (∑ i ∈ range (k + 1), u i * w i) - ∑ i ∈ range (k + 1), w i := by
    rw [sum_range_succ', ← sum_sub_distrib, sum_range_succ]
    have eq (i : ℕ) : u (i + 1) * v (i + 1) = u i * w i - w i := by
      simp [u, v]; ring
    simp only [eq, v, if_true, mul_zero, add_zero]
    have uk : u k = 1 := by unfold u; ring
    rw [uk, one_mul, sub_self, add_zero]
  have hW : ((2 : ℝ) ^ l - 1) * (∑ i ∈ range (k + 1), u i * w i) ≤
      (2 : ℝ) ^ l * ∑ i ∈ range (k + 1), w i := by
    have h1 : (2 : ℝ) ^ l * ∑ i ∈ range (k + 1), u i * v i ≤ ∑ i ∈ range (k + 1), u i * w i := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hik : (i : ℝ) ≤ k := by exact_mod_cast (show i ≤ k by simpa using hi)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (b i hi).1 (by unfold u; linarith)
    rw [ws] at h1
    linarith
  have hW' : ∑ i ∈ range (k + 1), u i * w i ≤
      ((2 : ℝ) ^ l / ((2 : ℝ) ^ l - 1)) * ∑ i ∈ range (k + 1), w i := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  have hlin : ∑ i ∈ range (k + 1), (3 / 2 * u i - 1 / 2) * w i ≤
      (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * ∑ i ∈ range (k + 1), w i := by
    have hexp : ∑ i ∈ range (k + 1), (3 / 2 * u i - 1 / 2) * w i =
        3 / 2 * (∑ i ∈ range (k + 1), u i * w i) - 1 / 2 * (∑ i ∈ range (k + 1), w i) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => by ring
    rw [hexp]
    have hcoeff : 3 / 2 * ((2 : ℝ) ^ l / ((2 : ℝ) ^ l - 1)) - 1 / 2 =
        ((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1) := by
      field_simp [(show (2 : ℝ) ^ l - 1 ≠ 0 by linarith)]; ring
    linarith [hW', congrArg (fun x => x * ∑ i ∈ range (k + 1), w i) hcoeff]
  have est := sum_le_sum (s := range (k + 1)) (fun i hi => (b i hi).2)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, vs] at est
  have eq := sum_range_succ w k
  change (2 : ℝ) ^ l * w k ≤
    ((2 : ℝ) ^ l - 1 + (l : ℝ) * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h) *
      ∑ i ∈ range (k + 1), w i
  have hscale := mul_le_mul_of_nonneg_left hlin (show 0 ≤ (l : ℝ) * h by positivity)
  linarith only [est, hscale, congrArg (fun a : ℝ => (2 : ℝ) ^ l * a) eq]

private lemma two_pow_16 (l : ℕ) (hl : 16 ≤ l) : 1024 * (l : ℝ) ≤ (2 : ℝ) ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ, Nat.cast_succ]
    have hj16 : (16 : ℝ) ≤ j := by exact_mod_cast hj
    linarith

set_option maxHeartbeats 1000000 in
private lemma cubic_shell_16 (l k : ℕ) (hl : 16 ≤ l) (hk : l ^ 3 ≤ (k + 1) ^ 2) :
    (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
      (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i) ^ l) := by
  let p : ℝ := l
  let h : ℝ := ((k : ℝ) + 1)⁻¹
  let a := (p - 1) * (p - 2) * (p + 1) / 24
  let b := p ^ 4 / 100
  let d := a - 10 * h * b
  let Q := 1 - h / 2
  let C := p * (1 - (p - 1) * h / 2) + d * (3 * h ^ 2 - 2 * p * h ^ 3)
  let U := ∑ i ∈ range (k + 1), ((3 * k + 1).choose i : ℝ) ^ l
  let V := ∑ i ∈ range (k + 1), (k.choose i : ℝ) ^ l
  let W := ∑ i ∈ range (k + 2), ((k + 1).choose i : ℝ) ^ l
  let Y := ∑ i ∈ range (k + 2), ((3 * k + 1).choose i : ℝ) ^ l
  have hl' : 1 ≤ l := by omega
  have hl4 : 4 ≤ l := by omega
  have hp : 0 < p := by unfold p; positivity
  have hh : ((k : ℝ) + 1) * h = 1 := mul_inv_cancel₀ (by positivity)
  have hh0 : 0 < h := by unfold h; positivity
  have hw : p ^ 3 * h ^ 2 ≤ 1 := by
    have hi : p ^ 3 ≤ ((k : ℝ) + 1) ^ 2 := by unfold p; exact_mod_cast hk
    have he : ((k : ℝ) + 1) ^ 2 * h ^ 2 = 1 := by rw [← mul_pow, hh, one_pow]
    linarith only [he, mul_le_mul_of_nonneg_right hi (sq_nonneg h)]
  have hp16 : 16 ≤ p := by unfold p; exact_mod_cast hl
  have hph : p * h ≤ 1 / 4 := by
    have hz : (p * h) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      linarith only [hw, mul_le_mul_of_nonneg_right hp16 (show 0 ≤ p ^ 2 * h ^ 2 by positivity)]
    nlinarith
  have h2 : h ≤ 2 := by nlinarith
  have hd0 : 0 ≤ d := by
    dsimp only [d, a, b]
    linarith only [mul_le_mul_of_nonneg_right hph (show 0 ≤ p ^ 3 by positivity),
      mul_le_mul_of_nonneg_right hp16 (show 0 ≤ p ^ 2 by positivity),
      mul_le_mul_of_nonneg_right hp16 hp.le, hp]
  have ht : 1024 * p ≤ (2 : ℝ) ^ l := two_pow_16 l hl
  have hc : p * (1 + Q ^ l * ((2 : ℝ) ^ l - 1 + p * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h)) <
      C * (2 : ℝ) ^ l := by
    have hq : p * (Q ^ l + 5 * h / 2048) < C := by
      have hq1 := OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2.GP.quadratic l h hh0.le h2
      change Q ^ l ≤ 1 - p * h / 2 + p * (p - 1) * h ^ 2 / 8 at hq1
      have e : 2 * a * p ≤ p ^ 4 / 12 := by
        dsimp only [a]
        linarith only [mul_le_mul_of_nonneg_right hp16 hp.le, show 0 ≤ p ^ 3 by positivity, hp]
      dsimp only [C, d, b, a] at e ⊢
      linarith only [mul_le_mul_of_nonneg_left hq1 hp.le,
        mul_le_mul_of_nonneg_right e (show 0 ≤ h ^ 3 by positivity),
        mul_le_mul_of_nonneg_right hph (show 0 ≤ p * h by positivity),
        mul_le_mul_of_nonneg_right hw (show 0 ≤ p * h by positivity),
        mul_le_mul_of_nonneg_right hp16 (show 0 ≤ p * h ^ 2 by positivity),
        show 0 < p * h by positivity, show 0 ≤ h ^ 2 by positivity,
        show 0 ≤ p ^ 5 * h ^ 4 by positivity]
    have h2l_gt : (16384 : ℝ) ≤ (2 : ℝ) ^ l := by linarith
    have hrat : ((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hb1 : 1 - p * h / 2 ≤ Q ^ l := by
      have eq := one_add_mul_le_pow (a := -h / 2) (by linarith) l
      change 1 + (l : ℝ) * (-h / 2) ≤ (1 + -h / 2) ^ l at eq
      rw [show 1 + -h / 2 = Q by unfold Q; ring] at eq
      change 1 - p * h / 2 ≤ Q ^ l
      unfold p; linarith
    have hb2 : Q ^ l ≤ 1 :=
      pow_le_one₀ (show 0 ≤ Q by unfold Q; linarith) (show Q ≤ 1 by unfold Q; linarith)
    have hrat_mul : p * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h ≤ 2 * p * h := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat hp.le) hh0.le
      linarith
    have hQ_pos : 0 ≤ Q ^ l := pow_nonneg (by unfold Q; linarith) l
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hq (show 0 < (2 : ℝ) ^ l by positivity))
    have hm1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrat_mul hQ_pos) hp.le
    linarith only [hm1, mul_le_mul_of_nonneg_right ht (show 0 ≤ p * h by positivity),
      mul_le_mul_of_nonneg_left hb1 hp.le,
      mul_le_mul_of_nonneg_left hb2 (show 0 ≤ 2 * p ^ 2 * h by positivity)]
  have hg : C * (2 : ℝ) ^ l * V ≤ p * W :=
    OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2.GP.growth
      k l hl' p h a b d rfl hh hh0.le hph rfl rfl rfl hd0
  have hu : 0 < U :=
    OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2.GP.positive_sum _ _ _
  have hv : 0 < V :=
    OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2.GP.positive_sum _ _ _
  have e : ((3 * k + 1).choose (k + 1) : ℝ) = Q * (2 * ((3 * k + 1).choose k : ℝ)) := by
    have ch := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq (3 * k + 1) k)
    push_cast [Nat.cast_sub (show k ≤ 3 * k + 1 by omega)] at ch
    unfold Q
    linear_combination h * ch + (2 * ((3 * k + 1).choose k : ℝ) - ((3 * k + 1).choose (k + 1) : ℝ)) * hh
  have hq : 0 ≤ Q := by
    have h1 : h ≤ 1 := by nlinarith [show (0 : ℝ) ≤ k by positivity]
    unfold Q; linarith
  have hy : Y ≤ (1 + Q ^ l * ((2 : ℝ) ^ l - 1 + p * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h)) * U := by
    unfold Y
    rw [sum_range_succ, e, mul_pow, mul_pow, add_mul, one_mul, mul_assoc (Q ^ l)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (prefix_bound_tight k l hl4 h hh hh0.le) (pow_nonneg hq _))
  have cmp : p * Y < C * (2 : ℝ) ^ l * U := by
    calc p * Y
        ≤ p * ((1 + Q ^ l * ((2 : ℝ) ^ l - 1 + p * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h)) * U) :=
          mul_le_mul_of_nonneg_left hy hp.le
      _ = (p * (1 + Q ^ l * ((2 : ℝ) ^ l - 1 + p * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h))) * U := by ring
      _ < (C * (2 : ℝ) ^ l) * U := mul_lt_mul_of_pos_right hc hu
  have hlt : Y * V < U * W := by
    have h1 : p * (Y * V) < p * (U * W) := by
      calc p * (Y * V) = (p * Y) * V := by ring
        _ < (C * (2 : ℝ) ^ l * U) * V := mul_lt_mul_of_pos_right cmp hv
        _ = U * (C * (2 : ℝ) ^ l * V) := by ring
        _ ≤ U * (p * W) := mul_le_mul_of_nonneg_left hg hu.le
        _ = p * (U * W) := by ring
    exact lt_of_mul_lt_mul_left h1 hp.le
  have hnat : (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i) ^ l) <
      (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) := by
    unfold Y V U W at hlt
    exact_mod_cast hlt
  exact hnat.ne'

-- Part 2: Strict single-pass symmetric Pascal dynamic programming mod 251 (with mod 257 fallback)
private def withStrictNat {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | v + 1 => f (Nat.add v 1)

private lemma withStrictNat_eq {α : Type} (x : ℕ) (f : ℕ → α) :
    withStrictNat x f = f x := by
  cases x <;> rfl

private def nextRow (m : ℕ) (row : List ℕ) : List ℕ :=
  1 :: ((row.zipWith (fun a b => (a + b) % m) (row.drop 1)) ++ [1 % m])

private def pascalRow (m : ℕ) : ℕ → List ℕ
  | 0 => [1 % m]
  | n + 1 => nextRow m (pascalRow m n)

private lemma length_nextRow (m : ℕ) (row : List ℕ) (h : 0 < row.length) :
    (nextRow m row).length = row.length + 1 := by
  cases row with
  | nil => simp at h
  | cons a t => simp [nextRow, List.length_zipWith]

private lemma length_pascalRow (m n : ℕ) : (pascalRow m n).length = n + 1 := by
  induction n with
  | zero => simp [pascalRow]
  | succ n ih => rw [pascalRow, length_nextRow m _ (by omega), ih]

private lemma getD_pascalRow (m n i : ℕ) (hm : 1 < m) :
    (pascalRow m n).getD i 0 = n.choose i % m := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [pascalRow]
    | succ i => simp [pascalRow]
  | succ n ih =>
    cases i with
    | zero =>
      simp [pascalRow, nextRow, Nat.mod_eq_of_lt hm]
    | succ i =>
      by_cases hi : i < n
      · have hlen : (pascalRow m n).length = n + 1 := length_pascalRow m n
        have hzip_len :
            ((pascalRow m n).zipWith (fun a b => (a + b) % m) ((pascalRow m n).drop 1)).length = n := by
          simp [List.length_zipWith, hlen]
        have hget : (nextRow m (pascalRow m n)).getD (i + 1) 0 =
            ((pascalRow m n).getD i 0 + (pascalRow m n).getD (i + 1) 0) % m := by
          simp only [nextRow, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
          rw [List.getElem?_append_left (by omega), List.getElem?_zipWith]
          have h1 : (pascalRow m n)[i]? = some ((pascalRow m n)[i]'(by omega)) :=
            List.getElem?_eq_getElem (by omega)
          have h2 : ((pascalRow m n).drop 1)[i]? = some ((pascalRow m n)[i + 1]'(by omega)) := by
            rw [List.getElem?_drop, Nat.add_comm]
            exact List.getElem?_eq_getElem (l := pascalRow m n) (i := i + 1) (by omega)
          have h3 : (pascalRow m n)[i + 1]? = some ((pascalRow m n)[i + 1]'(by omega)) :=
            List.getElem?_eq_getElem (by omega)
          rw [h1, h2, h3]
          rfl
        rw [pascalRow, hget, ih i, ih (i + 1), Nat.choose_succ_succ, ← Nat.add_mod]
      · by_cases heq : i = n
        · subst heq
          have hlen : (pascalRow m i).length = i + 1 := length_pascalRow m i
          have hzip_len :
              ((pascalRow m i).zipWith (fun a b => (a + b) % m) ((pascalRow m i).drop 1)).length = i := by
            simp [List.length_zipWith, hlen]
          rw [pascalRow]
          simp only [nextRow, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
          rw [List.getElem?_append_right (by omega), hzip_len, Nat.sub_self]
          simp [Nat.choose_self]
        · have hgt : n + 1 < i + 1 := by omega
          have hlen : (pascalRow m (n + 1)).length = n + 2 := length_pascalRow m (n + 1)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          simp [Nat.choose_eq_zero_of_lt hgt]

private lemma pascalRow_reverse (m n : ℕ) (hm : 1 < m) :
    (pascalRow m n).reverse = pascalRow m n := by
  have hlen : (pascalRow m n).length = n + 1 := length_pascalRow m n
  have get_eq (j : ℕ) (hj : j < (pascalRow m n).length) :
      (pascalRow m n)[j] = n.choose j % m := by
    have hd := getD_pascalRow m n j hm
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hd
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 hi2
  rw [List.getElem_reverse, get_eq _ (by omega), get_eq i hi2]
  have hsub : (pascalRow m n).length - 1 - i = n - i := by omega
  rw [hsub, Nat.choose_symm (by omega)]

private def pairSums (m : ℕ) : List ℕ → List ℕ
  | a :: b :: rest => ((a + b) % m) :: pairSums m (b :: rest)
  | _ => []

private lemma pairSums_eq_zipWith (m : ℕ) :
    ∀ row : List ℕ, pairSums m row = row.zipWith (fun a b => (a + b) % m) (row.drop 1)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
      simp only [pairSums, List.drop_succ_cons, List.drop_zero, List.zipWith_cons_cons]
      rw [pairSums_eq_zipWith m (b :: rest)]
      rfl

private def nextRowRev (m : ℕ) : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | [_], acc => 1 :: acc
  | a :: b :: rest, acc =>
      match (a + b) % m with
      | 0 => nextRowRev m (b :: rest) (0 :: acc)
      | v + 1 => nextRowRev m (b :: rest) (Nat.add v 1 :: acc)

private lemma nat_add_one_eq (v : ℕ) : Nat.add v 1 = v + 1 := rfl

private lemma nextRowRev_eq (m : ℕ) :
    ∀ (row : List ℕ) (acc : List ℕ), row ≠ [] →
      nextRowRev m row acc = 1 :: ((pairSums m row).reverse ++ acc)
  | [], _, h => absurd rfl h
  | [_], acc, _ => rfl
  | a :: b :: rest, acc, _ => by
      unfold nextRowRev
      have ih := nextRowRev_eq m (b :: rest) (((a + b) % m) :: acc) (List.cons_ne_nil b rest)
      rcases hmod : (a + b) % m with _ | v
      · dsimp only
        rw [hmod] at ih
        rw [ih, pairSums, hmod, List.reverse_cons, List.append_assoc, List.singleton_append]
      · dsimp only
        rw [nat_add_one_eq]
        rw [hmod] at ih
        rw [ih, pairSums, hmod, List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma nextRowRev_pascal (m n : ℕ) (hm : 1 < m) :
    nextRowRev m (pascalRow m n) [1 % m] = pascalRow m (n + 1) := by
  have hne : pascalRow m n ≠ [] := by
    intro he
    have hl := length_pascalRow m n
    rw [he] at hl; simp at hl
  rw [nextRowRev_eq m (pascalRow m n) [1 % m] hne, pairSums_eq_zipWith]
  set L := (pascalRow m n).zipWith (fun a b => (a + b) % m) ((pascalRow m n).drop 1)
  have hm1 : 1 % m = 1 := Nat.mod_eq_of_lt hm
  have hrev := pascalRow_reverse m (n + 1) hm
  have hp : pascalRow m (n + 1) = 1 :: (L ++ [1]) := by
    simp only [pascalRow, nextRow, L, hm1]
  have hrev2 : (1 :: (L ++ [1])).reverse = 1 :: (L.reverse ++ [1]) := by simp
  rw [hp] at hrev ⊢
  rw [hrev2] at hrev
  rw [hm1]
  exact hrev

private def withNextRow {α : Type} (m : ℕ) (row : List ℕ) (f : List ℕ → α) : α :=
  match nextRowRev m row [1 % m] with
  | [] => f []
  | y :: ys => f (y :: ys)

private lemma withNextRow_pascal {α : Type} (m n : ℕ) (hm : 1 < m) (f : List ℕ → α) :
    withNextRow m (pascalRow m n) f = f (pascalRow m (n + 1)) := by
  unfold withNextRow
  rw [nextRowRev_pascal m n hm]
  cases pascalRow m (n + 1) <;> rfl

private def pascalIter (m : ℕ) : ℕ → List ℕ → List ℕ
  | 0, row => row
  | n + 1, row => withNextRow m row (pascalIter m n)

private lemma pascalIter_pascal (m n : ℕ) (hm : 1 < m) :
    ∀ k, pascalIter m n (pascalRow m k) = pascalRow m (k + n) := by
  induction n with
  | zero => intro k; simp [pascalIter]
  | succ n ih =>
    intro k
    rw [pascalIter, withNextRow_pascal m k hm, ih (k + 1)]
    congr 1; omega

private lemma pascalIter_one (m n : ℕ) (hm : 1 < m) :
    pascalIter m n [1] = pascalRow m n := by
  have h0 : pascalRow m 0 = [1] := by simp [pascalRow, Nat.mod_eq_of_lt hm]
  have h := pascalIter_pascal m n hm 0
  rw [h0, Nat.zero_add] at h
  exact h

private def withList {α : Type} (xs : List ℕ) (f : List ℕ → α) : α :=
  match xs with
  | [] => f []
  | y :: ys => f (y :: ys)

private lemma withList_eq {α : Type} (xs : List ℕ) (f : List ℕ → α) :
    withList xs f = f xs := by
  cases xs <;> rfl

private def dupSqMod (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (Nat.add n 1 * Nat.add n 1) % m

private lemma dupSqMod_eq (m x : ℕ) : dupSqMod m x = (x * x) % m := by
  cases x <;> rfl

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, m, _, _ => 1 % m
  | fuel + 1, m, base, exp =>
      if exp == 0 then 1 % m
      else
        let sq := dupSqMod m (powModAux fuel m base (exp / 2))
        if exp % 2 == 1 then (sq * base) % m else sq

private lemma powModAux_eq (fuel m base exp : ℕ) (hexp : exp < 2 ^ fuel) :
    powModAux fuel m base exp = base ^ exp % m := by
  induction fuel generalizing exp with
  | zero =>
    have : exp = 0 := by simpa using hexp
    subst this; simp [powModAux]
  | succ fuel ih =>
    unfold powModAux
    by_cases h0 : exp = 0
    · subst h0; simp
    · have h0b : (exp == 0) = false := beq_false_of_ne h0
      have hlt : exp / 2 < 2 ^ fuel := by
        rw [pow_succ] at hexp; omega
      have hdiv : exp = 2 * (exp / 2) + exp % 2 := (Nat.div_add_mod exp 2).symm
      rcases (by omega : exp % 2 = 0 ∨ exp % 2 = 1) with hm0 | hm1
      · have hb : (exp % 2 == 1) = false := by rw [hm0]; rfl
        simp only [h0b, hb, Bool.false_eq_true, ite_false, dupSqMod_eq, ih (exp / 2) hlt]
        have he : base ^ exp = base ^ (exp / 2) * base ^ (exp / 2) := by
          conv_lhs => rw [hdiv, hm0, add_zero, two_mul, pow_add]
        rw [← Nat.mul_mod, ← he]
      · have hb : (exp % 2 == 1) = true := by rw [hm1]; rfl
        simp only [h0b, hb, Bool.false_eq_true, ite_false, ite_true, dupSqMod_eq, ih (exp / 2) hlt]
        have he : base ^ exp = (base ^ (exp / 2) * base ^ (exp / 2)) * base := by
          conv_lhs => rw [hdiv, hm1, pow_add, pow_one, two_mul, pow_add]
        rw [he, Nat.mul_mod (base ^ (exp / 2) * base ^ (exp / 2)) base,
          Nat.mul_mod (base ^ (exp / 2)),
          Nat.mul_mod ((base ^ (exp / 2) % m * (base ^ (exp / 2) % m)) % m) base,
          Nat.mod_mod]

private def sumFirst (m l : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | _, [], acc => acc
  | c + 1, x :: xs, acc =>
      withStrictNat ((acc + powModAux 5 m x l) % m) (sumFirst m l c xs)

private lemma sumFirst_eq_foldl (m l cnt : ℕ) (row : List ℕ) (acc : ℕ) :
    sumFirst m l cnt row acc =
      (row.take cnt).foldl (fun a x => (a + powModAux 5 m x l) % m) acc := by
  induction cnt generalizing row acc with
  | zero => simp [sumFirst]
  | succ c ih =>
    cases row with
    | nil => simp [sumFirst]
    | cons x xs => simp [sumFirst, withStrictNat_eq, List.take_succ_cons, ih]

private def sumFirstAndNext (m l : ℕ) : ℕ → List ℕ → ℕ → ℕ × ℕ
  | 0, [], acc => (acc, acc)
  | 0, x :: _, acc =>
      withStrictNat ((acc + powModAux 5 m x l) % m) (fun acc2 => (acc, acc2))
  | _ + 1, [], acc => (acc, acc)
  | c + 1, x :: xs, acc =>
      withStrictNat ((acc + powModAux 5 m x l) % m) (sumFirstAndNext m l c xs)

private lemma sumFirstAndNext_eq (m l cnt : ℕ) (row : List ℕ) (acc : ℕ) :
    sumFirstAndNext m l cnt row acc = (sumFirst m l cnt row acc, sumFirst m l (cnt + 1) row acc) := by
  induction cnt generalizing row acc with
  | zero =>
    cases row with
    | nil => rfl
    | cons x xs => simp [sumFirstAndNext, sumFirst, withStrictNat_eq]
  | succ c ih =>
    cases row with
    | nil => rfl
    | cons x xs =>
      simp only [sumFirstAndNext, sumFirst, withStrictNat_eq]
      exact ih xs _

private lemma foldl_sum_mod (m l : ℕ) (hl : l < 32) (xs : List ℕ) (init : ℕ) :
    xs.foldl (fun acc x => (acc + powModAux 5 m x l) % m) init % m =
      (init + (xs.map (fun x => x ^ l)).sum) % m := by
  induction xs generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hl25 : l < 2 ^ 5 := by
      have : (2 : ℕ) ^ 5 = 32 := by norm_num
      omega
    rw [ih, powModAux_eq 5 m a l hl25, Nat.mod_add_mod, Nat.add_assoc]
    calc (init + (a ^ l % m + (t.map (fun x => x ^ l)).sum)) % m
        = (init % m + (a ^ l % m + (t.map (fun x => x ^ l)).sum) % m) % m := Nat.add_mod _ _ _
      _ = (init % m + (a ^ l + (t.map (fun x => x ^ l)).sum) % m) % m := by
            rw [Nat.mod_add_mod (a ^ l)]
      _ = (init + (a ^ l + (t.map (fun x => x ^ l)).sum)) % m := (Nat.add_mod _ _ _).symm

private lemma sumFirst_pascal_eq (m l cnt n : ℕ) (hm : 1 < m) (hl : l < 32) (hcnt : cnt ≤ n + 1) :
    sumFirst m l cnt (pascalRow m n) 0 % m =
      (∑ i ∈ range cnt, (n.choose i) ^ l) % m := by
  rw [sumFirst_eq_foldl, foldl_sum_mod m l hl, zero_add]
  have hlen : (pascalRow m n).length = n + 1 := length_pascalRow m n
  have hmap : (((pascalRow m n).take cnt).map (fun x => x ^ l)).sum =
      ∑ i ∈ range cnt, ((pascalRow m n).getD i 0) ^ l := by
    rw [Finset.sum_range, ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem (by simp [hlen, hcnt])
    intro i hi1 hi2
    have hi_lt : i < (pascalRow m n).length := by simp at hi1; omega
    simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
    rfl
  rw [hmap]
  have hcongr : ∀ i ∈ range cnt, ((pascalRow m n).getD i 0) ^ l % m = (n.choose i) ^ l % m := by
    intro i _
    rw [getD_pascalRow m n i hm, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
  conv_lhs => rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  exact Finset.sum_congr rfl hcongr

private lemma mod_ne_sound (m l k : ℕ) (hm : 1 < m) (hl : l < 32)
    (h : ((sumFirst m l (k + 1) (pascalRow m (3 * k + 1)) 0 *
            sumFirst m l (k + 2) (pascalRow m (k + 1)) 0) % m !=
          (sumFirst m l (k + 2) (pascalRow m (3 * k + 1)) 0 *
            sumFirst m l (k + 1) (pascalRow m k) 0) % m) = true) :
    (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
      (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i) ^ l) := by
  intro heq
  have hne : (sumFirst m l (k + 1) (pascalRow m (3 * k + 1)) 0 *
      sumFirst m l (k + 2) (pascalRow m (k + 1)) 0) % m ≠
    (sumFirst m l (k + 2) (pascalRow m (3 * k + 1)) 0 *
      sumFirst m l (k + 1) (pascalRow m k) 0) % m := by
    simpa using h
  have hmod := congrArg (· % m) heq
  conv_lhs at hmod => rw [Nat.mul_mod]
  conv_rhs at hmod => rw [Nat.mul_mod]
  conv_lhs at hne =>
    rw [Nat.mul_mod,
      sumFirst_pascal_eq m l (k + 1) (3 * k + 1) hm hl (by omega),
      sumFirst_pascal_eq m l (k + 2) (k + 1) hm hl (by omega)]
  conv_rhs at hne =>
    rw [Nat.mul_mod,
      sumFirst_pascal_eq m l (k + 2) (3 * k + 1) hm hl (by omega),
      sumFirst_pascal_eq m l (k + 1) k hm hl (by omega)]
  exact hne hmod

private def checkFallback257 (l k : ℕ) : Bool :=
  withList (pascalIter 257 k [1]) fun rk =>
  withNextRow 257 rk fun rk1 =>
  withList (pascalIter 257 (2 * k) rk1) fun r3 =>
    let AB := sumFirstAndNext 257 l (k + 1) r3 0
    let C := sumFirst 257 l (k + 1) rk 0
    let D := sumFirst 257 l (k + 2) rk1 0
    (AB.1 * D) % 257 != (AB.2 * C) % 257

private lemma checkFallback257_sound (l k : ℕ) (hl : l < 32)
    (h : checkFallback257 l k = true) :
    (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
      (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i) ^ l) := by
  have hm : 1 < 257 := by norm_num
  unfold checkFallback257 at h
  rw [withList_eq, pascalIter_one 257 k hm, withNextRow_pascal 257 k hm,
    withList_eq, pascalIter_pascal 257 (2 * k) hm (k + 1),
    show k + 1 + 2 * k = 3 * k + 1 by omega] at h
  dsimp only at h
  rw [sumFirstAndNext_eq] at h
  exact mod_ne_sound 257 l k hm hl h

private def checkRangeUncond (l k : ℕ) : ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, r3, rk1, C1 =>
      withStrictNat (sumFirst 251 l (k + 2) rk1 0) fun D1 =>
        let AB := sumFirstAndNext 251 l (k + 1) r3 0
        let ok := ((AB.1 * D1) % 251 != (AB.2 * C1) % 251) || checkFallback257 l k
        ok &&
          withNextRow 251 r3 fun r3a =>
          withNextRow 251 r3a fun r3b =>
          withNextRow 251 r3b fun r3c =>
          withNextRow 251 rk1 fun rk2 =>
            checkRangeUncond l (k + 1) rem r3c rk2 D1

private lemma checkRangeUncond_sound (l k0 rem : ℕ) (hl : l < 32)
    (h : checkRangeUncond l k0 rem
      (pascalRow 251 (3 * k0 + 1)) (pascalRow 251 (k0 + 1))
      (sumFirst 251 l (k0 + 1) (pascalRow 251 k0) 0) = true) :
    ∀ k, k0 ≤ k → k < k0 + rem →
      (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
          (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
        (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
          (∑ i ∈ range (k + 1), (k.choose i) ^ l) := by
  have hm : 1 < 251 := by norm_num
  induction rem generalizing k0 with
  | zero => intro k hk1 hk2; omega
  | succ rem ih =>
    rw [checkRangeUncond, withStrictNat_eq] at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨hstep, hrest⟩
    rw [withNextRow_pascal 251 (3 * k0 + 1) hm,
      withNextRow_pascal 251 (3 * k0 + 2) hm,
      withNextRow_pascal 251 (3 * k0 + 3) hm,
      withNextRow_pascal 251 (k0 + 1) hm] at hrest
    intro k hk1 hk2
    by_cases hkeq : k = k0
    · subst hkeq
      rw [Bool.or_eq_true] at hstep
      rcases hstep with hm1 | hm2
      · rw [sumFirstAndNext_eq] at hm1
        exact mod_ne_sound 251 l k hm hl hm1
      · exact checkFallback257_sound l k hl hm2
    · have hp1 : 3 * k0 + 4 = 3 * (k0 + 1) + 1 := by omega
      rw [hp1] at hrest
      exact ih (k0 + 1) hrest k (by omega) (by omega)

private def exactMaxK : ℕ → ℕ
  | 8 => 30 | 9 => 37 | 10 => 43 | 11 => 50
  | 12 => 57 | 13 => 65 | 14 => 73 | 15 => 81
  | 16 => 62 | 17 => 69 | 18 => 75 | 19 => 81
  | 20 => 88 | 21 => 95 | 22 => 102 | 23 => 109
  | 24 => 116 | 25 => 123 | 26 => 131 | 27 => 139
  | 28 => 147 | 29 => 155 | 30 => 163 | _ => 171

private lemma exactMaxK_lt_16 (l k : ℕ) (h8 : 8 ≤ l) (h16 : l < 16)
    (hcub : (k + 1) ^ 2 < 2 * l ^ 3) : k < 1 + exactMaxK l := by
  interval_cases l <;> simp only [exactMaxK] <;> nlinarith

private lemma exactMaxK_ge_16 (l k : ℕ) (h16 : 16 ≤ l) (h32 : l < 32)
    (hcub : (k + 1) ^ 2 < l ^ 3) : k < 1 + exactMaxK l := by
  interval_cases l <;> simp only [exactMaxK] <;> nlinarith

private def checkExponent (l : ℕ) : Bool :=
  withList (pascalIter 251 4 [1]) fun r3 =>
  withList (pascalIter 251 2 [1]) fun rk1 =>
  withStrictNat (sumFirst 251 l 2 (pascalIter 251 1 [1]) 0) fun C1 =>
    checkRangeUncond l 1 (exactMaxK l) r3 rk1 C1

set_option maxRecDepth 200000 in
private lemma c8 : checkExponent 8 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c9 : checkExponent 9 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c10 : checkExponent 10 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c11 : checkExponent 11 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c12 : checkExponent 12 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c13 : checkExponent 13 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c14 : checkExponent 14 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c15 : checkExponent 15 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c16 : checkExponent 16 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c17 : checkExponent 17 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c18 : checkExponent 18 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c19 : checkExponent 19 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c20 : checkExponent 20 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c21 : checkExponent 21 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c22 : checkExponent 22 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c23 : checkExponent 23 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c24 : checkExponent 24 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c25 : checkExponent 25 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c26 : checkExponent 26 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c27 : checkExponent 27 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c28 : checkExponent 28 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c29 : checkExponent 29 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c30 : checkExponent 30 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma c31 : checkExponent 31 = true := by decide +kernel

private lemma checkExponent_all (l : ℕ) (h8 : 8 ≤ l) (h32 : l < 32) :
    checkExponent l = true := by
  interval_cases l
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31

private lemma checkExponent_sound (l k : ℕ) (h8 : 8 ≤ l) (h32 : l < 32)
    (hk1 : 1 ≤ k) (hkmax : k < 1 + exactMaxK l) :
    (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
      (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i) ^ l) := by
  have hm : 1 < 251 := by norm_num
  have hchk := checkExponent_all l h8 h32
  unfold checkExponent at hchk
  rw [withList_eq, withList_eq, withStrictNat_eq] at hchk
  rw [pascalIter_one 251 4 hm, pascalIter_one 251 2 hm, pascalIter_one 251 1 hm] at hchk
  exact checkRangeUncond_sound l 1 (exactMaxK l) h32 hchk k hk1 hkmax

end OMA.P_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1_H1

theorem OMA.solution :
    OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1.H1 := by
  intro l k h8 h32 hk1 hcub
  by_cases h16 : 16 ≤ l
  · rcases le_or_gt (l ^ 3) ((k + 1) ^ 2) with hshell | hshell
    · exact OMA.P_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1_H1.cubic_shell_16
        l k h16 hshell
    · exact OMA.P_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1_H1.checkExponent_sound
        l k h8 h32 hk1
        (OMA.P_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1_H1.exactMaxK_ge_16
          l k h16 h32 hshell)
  · exact OMA.P_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1_H1.checkExponent_sound
      l k h8 h32 hk1
      (OMA.P_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1_H1.exactMaxK_lt_16
        l k h8 (by omega) hcub)
