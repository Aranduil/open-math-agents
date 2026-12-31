import OMAStatements.S_oeis_a238923
import Mathlib

namespace OMA.S_oeis_a238923

open Finset PowerSeries

-- An unmet constraint at the first row is recorded by b.
private def Valid {n : ℕ} (w : Fin (n+1) → Fin 4) (b : Bool) : Prop :=
  ∀ i, (i=0 → b=true) → ¬∀ j, vnb i j → w j = w i

private theorem valid_tail {n : ℕ} (c : Fin 4) (w : Fin (n+1) → Fin 4) (b : Bool) :
    Valid (Fin.cons c w) b ↔ (b=true → w 0 ≠ c) ∧ Valid w (decide (w 0 = c)) := by
  simp [Valid, Fin.forall_fin_succ (n:=n+1), vnb]
  apply and_congr
  · simp [show ∀ x : Fin (n+1), 0 = x.val ↔ x = 0 from fun x => by rw [Fin.ext_iff, Fin.val_zero, eq_comm]]
  · apply forall_congr'; intro i
    by_cases h : i = 0 <;> simp [h,eq_comm]

private theorem row : ∀ x : Fin 2 → Fin 4, (∀ j, ¬∀ l, hnb j l → x l < x j) ↔
    ∀ j, x j = x 0 := by decide +kernel

private theorem grid {n : ℕ} (w : Fin (n+1) → Fin 2 → Fin 4) :
    good w ↔ (∀ i j, w i j=w i 0) ∧ Valid (fun i => w i 0) true := by
  constructor
  · intro h
    exact ⟨fun i => (row _).mp (fun j => (h i j).1), fun i _ => (h i 0).2⟩
  · rintro ⟨h,v⟩ i j
    exact ⟨(row _).mpr (h i) j, fun r => v i (by simp) fun l hl =>
      (h l j).symm.trans ((r l hl).trans (h i j))⟩

private noncomputable def stateCount (n : ℕ) (c : Fin 4) (b : Bool) : ℕ := by
  classical
  exact ∑ w : Fin n → Fin 4, if Valid (Fin.cons c w) b then 1 else 0

private theorem state_step (n : ℕ) (c : Fin 4) (b : Bool) :
    stateCount (n + 1) c b =
      ∑ d : Fin 4, if d = c then (if b then 0 else stateCount n c true)
        else stateCount n d false := by
  classical
  rw [stateCount,← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,valid_tail,Fin.cons_zero]
  by_cases h : d=c
  · subst d; cases b <;> simp [stateCount]
  · simp [h,stateCount]

private theorem sum_color (c : Fin 4) (x y : ℕ) :
    (∑ d : Fin 4, if d = c then x else y) = x + 3 * y := by
  fin_cases c <;> simp [Fin.sum_univ_succ] <;> omega

private def totals : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => (3 * (totals n).2, 3 * (totals n).2 + (totals n).1)

private theorem state_totals (n : ℕ) (c : Fin 4) (b : Bool) :
    stateCount n c b = if b then (totals n).1 else (totals n).2 := by
  classical
  induction n generalizing c b with
  | zero =>
    cases b <;> simp [stateCount, Valid, totals]
  | succ n ih =>
    rw [state_step]
    simp only [ih]
    cases b <;> simp [sum_color, totals, add_comm]

private theorem count_words (n : ℕ) : a n = 4 * (totals n).1 := by
  classical
  have he : a n = #((univ : Finset (Fin (n+1) → Fin 4)).filter (fun w => Valid w true)) := by
    unfold a
    apply card_bij' (fun w _ i => w i 0) (fun w _ i _ => w i)
    · intro w hw; funext i j
      exact (((grid _).mp (mem_filter.mp hw).2).1 i j).symm
    · intros; rfl
    · simp [grid]
    · simp [grid]
  rw [he,card_filter,← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type]
  change (∑ c : Fin 4, stateCount n c true) = _
  simp [state_totals]

private theorem a_zero : a 0 = 0 := by simp [count_words, totals]

private theorem a_one : a 1 = 12 := by simp [count_words, totals]

private theorem a_step (n : ℕ) : a (n + 2) = 3 * a (n + 1) + 3 * a n := by
  simp only [count_words, totals]
  omega

private theorem series_identity :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - 3 * X - 3 * X ^ 2) =
      12 * X := by
  have hoff (n : ℕ) : (if n = 0 then (0 : ℚ) else (a n : ℚ)) = (a n : ℚ) := by
    by_cases h : n = 0 <;> simp [h, a_zero]
  simp only [hoff]
  ext (_|_|n) <;> simp [←map_ofNat C,mul_sub,←mul_assoc,coeff_mul_X_pow',coeff_X,a_zero,a_one]
  rw [a_step];push_cast;ring

private theorem root_step (r : ℝ) (h : r ^ 2 = 3 * r + 3) (n : ℕ) :
    r ^ (n + 2) = 3 * r ^ (n + 1) + 3 * r ^ n := by
  rw [pow_add r n 2, h, pow_succ r n]
  ring

private theorem explicit_formula (n : ℕ) :
    (a n : ℝ) = (-4) * (Real.sqrt (3 / 7) *
      (((3 - Real.sqrt 21) / 2) ^ n - ((3 + Real.sqrt 21) / 2) ^ n)) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 21 by norm_num)
  have hp : Real.sqrt (3 / 7) * Real.sqrt 21 = 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 7),
      show (3 : ℝ) / 7 * 21 = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain (_ | _ | k) := n
    · simp [a_zero]
    · have he : (3 - Real.sqrt 21) / 2 - (3 + Real.sqrt 21) / 2 = -Real.sqrt 21 := by ring
      rw [a_one, pow_one, pow_one, he, mul_neg, hp]
      norm_num
    · have hr : (a (k + 2) : ℝ) = 3 * (a (k + 1) : ℝ) + 3 * (a k : ℝ) := by
        exact_mod_cast a_step k
      rw [hr, ih (k + 1) (by omega), ih k (by omega),
        root_step ((3 - Real.sqrt 21) / 2) (by nlinarith),
        root_step ((3 + Real.sqrt 21) / 2) (by nlinarith)]
      ring

end OMA.S_oeis_a238923

open OMA.S_oeis_a238923 in
theorem OMA.solution : type_of% @OMA.S_oeis_a238923.main := by
  exact ⟨series_identity, fun n _ => explicit_formula n⟩