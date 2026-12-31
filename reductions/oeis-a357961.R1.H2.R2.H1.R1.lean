import OMAReductions.R_oeis_a357961_R1_H2_R2
import Mathlib

/-!
# A reciprocal record test for visits to powers of two
Credit: @Zihanbubu. Source: https://oeis.org/A357961.
The parent displacement estimate gives a double logarithmic bound
paid for only by new record values. The proposed boundedness of the
reciprocal sums at first visits is open.
Credit: @flash631 for the parent displacement theorem.
Source: https://github.com/lefttosolve2/open-math-agents/pull/390064
-/

namespace OMA.R_oeis_a357961_R1_H2_R2_H1_R1
open OMA.S_oeis_a357961
open Finset Real
open OMA.R_oeis_a357961_R1_H2_R2 (displacement a_pos)

/-- The cost of one upward jump whose displacement is logarithmic. -/
def H1 : Prop := ∀ x y : ℕ, 0 < x → x < y → y ≤ x + Nat.log 2 x →
  log 2 * log (log 2 + log y) ≤ log 2 * log (log 2 + log x) + 2 / (y:ℝ)

/-- Charge only strict record highs, stopping when a power of two
is visited for the first time. The time and exponent are unrestricted. -/
def H2 : Prop := ∀ e : ℕ, ∃ C : ℝ, ∀ t m : ℕ,
  let z := fun j => a^[j] (2^e)
  z t = 2^m → (∀ j < t, z j ≠ z t) →
  (∑ i ∈ range t, if ∀ j ≤ i, z j < z (i+1) then 2 / (z (i+1):ℝ) else 0) ≤ C

theorem jump : H1 := by
  intro x y hx hxy hy
  have X : 0 < (x:ℝ) := by exact_mod_cast hx
  have Y : 0 < (y:ℝ) := by exact_mod_cast (hx.trans hxy)
  have L : 0 < log 2 := log_pos (by norm_num)
  have A : 0 < log 2 + log x := add_pos_of_pos_of_nonneg L
    (log_nonneg (by exact_mod_cast hx))
  have B : 0 < log 2 + log y := add_pos_of_pos_of_nonneg L
    (log_nonneg (by exact_mod_cast hx.trans hxy))
  have l : (Nat.log 2 x:ℝ)*log 2 ≤ log x := by
    rw [← log_pow]
    apply log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 hx.ne'
  have d : (y:ℝ) - x ≤ Nat.log 2 x := by
    apply sub_le_iff_le_add'.mpr
    exact_mod_cast hy
  have f := log_le_sub_one_of_pos (div_pos Y X)
  rw [log_div Y.ne' X.ne'] at f
  have g := log_le_sub_one_of_pos (div_pos B A)
  rw [log_div B.ne' A.ne'] at g
  have first := (le_div_iff₀ X).mp (le_sub_iff_add_le.mp f)
  have u : (log y - log x)*x ≤ Nat.log 2 x := by linarith
  have v : (log (log 2+log y) - log (log 2+log x))*(log 2+log x) ≤
      log y - log x := by
    have gg := (le_div_iff₀ A).mp (le_sub_iff_add_le.mp g)
    linarith
  have unit : log 2 * (log (log 2+log y) - log (log 2+log x)) ≤ 1/(x:ℝ) := by
    rw [le_div_iff₀ X]
    apply le_of_mul_le_mul_right _ A
    have r := mul_le_mul_of_nonneg_right v X.le
    have p := mul_le_mul_of_nonneg_left (r.trans u) L.le
    linarith
  have half : 1/(x:ℝ) ≤ 2/(y:ℝ) := by
    rw [div_le_div_iff₀ X Y, one_mul]
    exact_mod_cast (show y ≤ 2*x by have := Nat.log_le_self 2 x; omega)
  linarith

/-- Necessity: each bounded target value has at most one first visit. -/
theorem necessary (h : OMA.R_oeis_a357961_R1_H2_R2.H1) : H2 := by
  intro e
  obtain ⟨M,hm⟩ := h e
  let z := fun i : ℕ => a^[i] (2^e)
  let S := fun t : ℕ => ∑ i ∈ range t,
    if ∀ j ≤ i, z j < z (i+1) then 2 / (z (i+1):ℝ) else 0
  have bound (k : ℕ) : ∃ C : ℝ, ∀ t, z t < k → (∀ j < t, z j ≠ z t) → S t ≤ C := by
    induction k with
    | zero => exact ⟨0,fun t ht => absurd ht (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨B,hB⟩ := ih
      by_cases ex : ∃ u, z u = k
      · let u := Nat.find ex
        have hu : z u = k := Nat.find_spec ex
        refine ⟨max B (S u),fun t ht first => ?_⟩
        rcases Nat.lt_succ_iff.mp ht |>.eq_or_lt with eq|lt
        · have ut : u ≤ t := Nat.find_min' ex eq
          have same : u = t := ut.eq_or_lt.resolve_right (fun s =>
            first u s (hu.trans eq.symm))
          rw [same]
          exact le_max_right _ _
        exact le_max_of_le_left (hB t lt first)
      · refine ⟨B,fun t ht first => hB t ?_ first⟩
        exact lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) (fun eq => ex ⟨t,eq⟩)
  obtain ⟨C,hC⟩ := bound (M+1)
  refine ⟨C,fun t m hit first => hC t ?_ first⟩
  change z t = 2^m at hit
  rw [hit]
  exact Nat.lt_succ_of_le (hm t m hit)

theorem main : H1 → H2 → OMA.R_oeis_a357961_R1_H2_R2.H1 := by
  intro step cost e
  obtain ⟨C,budget⟩ := cost e
  let z := fun i : ℕ => a^[i] (2^e)
  let P := fun x : ℕ => log 2 * log (log 2 + log x)
  let R := fun i : ℕ => if ∀ j ≤ i, z j < z (i+1) then 2 / (z (i+1):ℝ) else 0
  let S := fun t : ℕ => ∑ i ∈ range t, R i
  have L : 0 < log 2 := log_pos (by norm_num)
  have recu (i : ℕ) : z (i+1) = a (z i) := Function.iterate_succ_apply' a i _
  have pos (i : ℕ) : 0 < z i := by
    cases i with
    | zero => change 0 < 2^e; positivity
    | succ i => rw [recu]; exact a_pos _
  have A (i : ℕ) : 0 < log 2 + log (z i) :=
    add_pos_of_pos_of_nonneg L (log_nonneg (by exact_mod_cast pos i))
  have sm : Monotone S := by
    apply monotone_nat_of_le_succ
    intro i
    unfold S
    rw [sum_range_succ]
    have non : 0 ≤ R i := by unfold R; split <;> positivity
    exact le_add_of_nonneg_right non
  have height (t : ℕ) : P (z t) ≤ P (z 0)+S t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      cases t with
      | zero => simp [S]
      | succ i =>
        by_cases high : ∀ j ≤ i, z j < z (i+1)
        · have d : z (i+1) ≤ z i + Nat.log 2 (z i) := by
            rw [recu]; exact displacement (pos i)
          have k : P (z (i+1)) ≤ P (z i) + R i := by
            unfold R
            rw [if_pos high]
            exact step _ _ (pos i) (high i le_rfl) d
          have s : S (i+1) = S i + R i := sum_range_succ _ _
          rw [s]
          linarith [ih i (by omega)]
        push Not at high
        obtain ⟨j,hj,large⟩ := high
        have cmp : P (z (i+1)) ≤ P (z j) := by
          apply mul_le_mul_of_nonneg_left _ L.le
          apply log_le_log (A _)
          exact add_le_add le_rfl (log_le_log (by exact_mod_cast pos (i+1))
            (by exact_mod_cast large))
        exact cmp.trans ((ih j (by omega)).trans (add_le_add le_rfl (sm (by omega))))
  obtain ⟨M,hM⟩ := exists_nat_gt (exp (exp ((P (z 0)+C) / log 2)))
  refine ⟨M, ?_⟩
  intro t m hit
  have reached : ∃ j, z j = 2^m := ⟨t,hit⟩
  let j := Nat.find reached
  have hj : z j = 2^m := Nat.find_spec reached
  have b : S j ≤ C := budget j m hj (fun i hi eq => Nat.find_min reached hi (eq.trans hj))
  have p := (height j).trans (add_le_add le_rfl b)
  have lt : log (log 2 + log (z j)) ≤ (P (z 0)+C) / log 2 := by
    rw [le_div_iff₀ L,mul_comm]
    exact p
  have zz : (0 : ℝ) < z j := by exact_mod_cast pos j
  have mono := Real.exp_le_exp.mpr lt
  rw [Real.exp_log (A j)] at mono
  have q := Real.exp_le_exp.mpr ((le_add_of_nonneg_left L.le).trans mono)
  rw [Real.exp_log zz] at q
  rw [← hj]
  exact_mod_cast (q.trans hM.le)

end OMA.R_oeis_a357961_R1_H2_R2_H1_R1
