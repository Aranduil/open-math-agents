import OMAStatements.S_oeis_a338076
import Mathlib

open OMA.S_oeis_a338076


namespace P338076

open MvPowerSeries

noncomputable abbrev idx (i j k : ℕ) : Fin 3 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k

theorem G_eq : G = 1 + G * X 0 + 2 * (G * X 1) + 3 * (G * X 2) := by
  have h : G * (1 - X 0 - 2 * X 1 - 3 * X 2 : MvPowerSeries (Fin 3) ℚ) = 1 := by
    apply MvPowerSeries.inv_mul_cancel
    simp
  linear_combination h

theorem coeff_mulX (φ : MvPowerSeries (Fin 3) ℚ) (s : Fin 3) (e : Fin 3 →₀ ℕ) :
    coeff e (φ * X s) = if e s = 0 then 0 else coeff (e - Finsupp.single s 1) φ := by
  rw [X_def, coeff_mul_monomial, mul_one]
  by_cases h : e s = 0
  · rw [if_pos h, if_neg]
    intro hle
    have := hle s
    simp [h] at this
  · rw [if_neg h, if_pos]
    intro t
    rw [Finsupp.single_apply]
    split_ifs with ht
    · subst ht; omega
    · exact Nat.zero_le _

theorem c_rec (i j k : ℕ) :
    c i j k = (if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0) +
      (if i = 0 then 0 else c (i - 1) j k) + 2 * (if j = 0 then 0 else c i (j - 1) k) +
      3 * (if k = 0 then 0 else c i j (k - 1)) := by
  have e0 : (idx i j k) 0 = i := by simp [idx]
  have e1 : (idx i j k) 1 = j := by simp [idx]
  have e2 : (idx i j k) 2 = k := by simp [idx]
  have s0 : idx i j k - Finsupp.single 0 1 = idx (i - 1) j k := by
    ext t; fin_cases t <;> simp [idx]
  have s1 : idx i j k - Finsupp.single 1 1 = idx i (j - 1) k := by
    ext t; fin_cases t <;> simp [idx]
  have s2 : idx i j k - Finsupp.single 2 1 = idx i j (k - 1) := by
    ext t; fin_cases t <;> simp [idx]
  have hz : (idx i j k = 0) ↔ (i = 0 ∧ j = 0 ∧ k = 0) := by
    constructor
    · intro e
      rw [e] at e0 e1 e2
      exact ⟨e0.symm,e1.symm,e2.symm⟩
    · rintro ⟨rfl,rfl,rfl⟩; simp [idx]
  change coeff (idx i j k) G = _
  conv_lhs => rw [G_eq]
  simp only [map_add,coeff_one,←map_ofNat (C (σ := Fin 3)),coeff_C_mul,
    coeff_mulX,e0,e1,e2,s0,s1,s2,hz]
  rfl

noncomputable def f (i j k : ℕ) : ℚ :=
  ((i + j + k).factorial : ℚ) / ((i.factorial : ℚ) * j.factorial * k.factorial) * 2 ^ j * 3 ^ k

theorem fne (n : ℕ) : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n

set_option maxHeartbeats 2000000 in
theorem c_eq (N i j k : ℕ) (h : i+j+k=N) : c i j k = f i j k := by
  induction N using Nat.strong_induction_on generalizing i j k with
  | _ N ih =>
    have u (x y z : ℕ) (e : x+y+z < N) := ih _ e x y z rfl
    rw [c_rec]
    cases i <;> cases j <;> cases k <;>
      simp (disch := omega) only [Nat.succ_ne_zero,not_false_eq_true, ↓reduceIte,
        and_false,false_and,true_and,Nat.add_sub_cancel,u] <;>
      simp only [f, Nat.zero_add, Nat.add_zero, Nat.succ_add, Nat.add_succ] <;>
      simp [Nat.factorial_succ,pow_succ] <;>
      field_simp <;> ring

theorem a_eq (n : ℕ) : a n = ((3 * n).factorial : ℚ) / (n.factorial : ℚ) ^ 3 * 6 ^ n := by
  rw [a, c_eq _ n n n rfl, f, show n + n + n = 3 * n by ring, mul_assoc, ← mul_pow]
  norm_num; ring

theorem ratio (n : ℕ) : ((n : ℚ) + 1) ^ 2 * a (n + 1) = 18 * (3 * (n : ℚ) + 1) * (3 * (n : ℚ) + 2) * a n := by
  simp only [a_eq,show 3*(n+1) = 3*n+2+1 by ring,Nat.factorial_succ]
  have := fne n; have := fne (3 * n)
  push_cast
  field_simp
  ring

noncomputable def h (n : ℕ) : ℚ := rf (1 / 3) n * rf (2 / 3) n / (rf 1 n * (n.factorial : ℚ)) * 162 ^ n

theorem rf_succ (x : ℚ) (n : ℕ) : rf x (n + 1) = rf x n * (x + n) := by
  rw [rf, rf, ascPochhammer_succ_eval]

theorem rf_one (n : ℕ) : rf 1 n = n.factorial := by
  induction n with
  | zero => simp [rf]
  | succ n ih => rw [rf_succ, ih, Nat.factorial_succ]; push_cast; ring

theorem hratio (n : ℕ) : ((n : ℚ) + 1) ^ 2 * h (n + 1) = 18 * (3 * (n : ℚ) + 1) * (3 * (n : ℚ) + 2) * h n := by
  rw [h, h, rf_succ, rf_succ, rf_one, rf_one, Nat.factorial_succ]
  have := fne n
  push_cast
  field_simp
  ring

theorem a_eq_h (n : ℕ) : a n = h n := by
  induction n with
  | zero => rw [a_eq, h, rf_one]; simp [rf]
  | succ n ih =>
    have e1 := ratio n
    have e2 := hratio n
    rw [ih] at e1
    have hn : ((n : ℚ) + 1) ^ 2 ≠ 0 := by positivity
    exact mul_left_cancel₀ hn (e1.trans e2.symm)

end P338076

theorem OMA.solution : type_of% @OMA.S_oeis_a338076.main := by
  refine ⟨fun n => ?_, ?_⟩
  · have hn : ((n : ℚ) + 1) ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hn, mul_comm]
    exact P338076.ratio n
  · ext n
    simp only [PowerSeries.coeff_mk]
    exact P338076.a_eq_h n
