import OMAStatements.S_oeis_a283351
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.A283351

open OMA.S_oeis_a283351 PowerSeries

private abbrev p (t : ℕ) (x y : ℤ) := cell 619 t x y

private theorem step (t : ℕ) (x y : ℤ) : p (t + 1) x y =
    Nat.testBit 619 ((p t x y).toNat + 2 * ((p t (x + 1) y).toNat +
      (p t (x - 1) y).toNat + (p t x (y + 1)).toNat + (p t x (y - 1)).toNat)) := rfl

private theorem symm (t : ℕ) (x y : ℤ) : p t (-x) y = p t x y ∧ p t x (-y) = p t x y := by
  induction t generalizing x y with
  | zero => simp [p, cell]
  | succ t ih =>
    simp only [step, show -x + 1 = -(x - 1) by omega, show -x - 1 = -(x + 1) by omega,
      show -y + 1 = -(y - 1) by omega, show -y - 1 = -(y + 1) by omega, ih]
    constructor <;> congr 2 <;> omega

private theorem far (t : ℕ) (x y : ℤ) (h : t < x.natAbs + y.natAbs) :
    p t x y = decide (0 < t) := by
  induction t generalizing x y with
  | zero => simp [p,cell]; omega
  | succ t ih =>
    simp (disch := omega) only [step,ih]
    cases t <;> simp <;> decide

private def axis (t : ℕ) (x : ℤ) : Bool :=
  decide (x ≠ (t : ℤ) ∧ (t % 2 = 1 ∨ x ≠ (t : ℤ) - 1))

set_option maxHeartbeats 1100000 in
private theorem pattern (t : ℕ) (ht : 2 ≤ t) :
    (∀ x : ℤ, 0 ≤ x → p t x 0 = axis t x) ∧
    p t ((t : ℤ) - 1) 1 = decide (t % 2 = 0) ∧
    p t ((t : ℤ) - 2) 1 = decide (t % 2 = 1) := by
  induction t,ht using Nat.le_induction with
  | base =>
    refine ⟨?_, by decide, by decide⟩
    intro x hx
    by_cases xx : 2 < x
    · rw [far _ _ _ (by omega)]
      simp [axis, show x ≠ 2 by omega, show x ≠ 1 by omega]
    · interval_cases x <;> decide
  | succ t ht ih =>
    obtain ⟨main, edge, near⟩ := ih
    have ext (x y : ℤ) (h : t < x.natAbs + y.natAbs) : p t x y = true := by
      rw [far _ _ _ h,decide_eq_true (by omega)]
    have e0 := Nat.mod_two_eq_zero_or_one t
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      by_cases outside : (t : ℤ) + 1 < x
      · rw [far _ _ _ (by omega)]
        simp (disch := omega) only [axis, decide_eq_true]
      rw [step,zero_add,zero_sub,(symm t x 1).2, main _ hx,main _ (by omega)]
      have left : p t (x-1) 0 = axis t (x-1).natAbs := by
        rcases (x-1).natAbs_eq with h|h
        · rw [←h, main _ (by omega)]
        · conv_lhs => rw [h,(symm _ _ _).1,main _ (by omega)]
      rw [left]
      have hcases : x = (t : ℤ)+1 ∨ x = t ∨ x = (t : ℤ)-1 ∨ x = (t : ℤ)-2 ∨ x < (t : ℤ)-2 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | l
      · rw [ext _ 1 (by omega)]
        simp (disch := omega) only [axis, decide_eq_true, decide_eq_false]
        decide
      case inr.inr.inr.inr =>
        cases p t x 1 <;> simp (disch := omega) only [axis,decide_eq_true,decide_eq_false] <;> decide
      all_goals
        first | rw [ext _ 1 (by omega)] | rw [edge] | (by_cases tz : t = 2; subst t; decide; rw [near])
        rcases e0 with e|e <;> simp (disch := omega) only [axis, decide_eq_true, decide_eq_false] <;> decide
    · rw [show (↑(t+1) : ℤ) - 1 = t by omega,step,edge,show (1:ℤ)-1=0 by decide]
      rcases e0 with e|e <;> simp (disch := omega) only [ext,main,axis,decide_eq_true,decide_eq_false] <;> decide
    · rw [show (↑(t+1) : ℤ) - 2 = (t:ℤ)-1 by omega, step,edge,
        show (t:ℤ)-1-1 = (t:ℤ)-2 by omega,near,show (1:ℤ)-1 = 0 by decide]
      rcases e0 with e|e <;> simp (disch := omega) only [ext,main,axis,decide_eq_true,decide_eq_false] <;> decide

private theorem repunit (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) = ((10 : ℚ) ^ (if n % 2 = 0 then n - 1 else n) - 1) / 9 := by
  let m := if n % 2 = 0 then n - 1 else n
  have hm : m ≤ n + 1 := by dsimp [m]; split <;> omega
  have hsum : a n = ∑ k ∈ Finset.range m, (10 : ℤ) ^ k := by
    unfold a
    let F : ℕ → ℤ := fun k => if cell 619 n ((k : ℤ) - n) 0 then (10 : ℤ) ^ (n - k) else 0
    change ∑ k ∈ Finset.range (n + 1), F k = _
    rw [← Finset.sum_range_reflect F (n + 1)]
    calc
      _ = ∑ k ∈ Finset.range (n + 1), if k < m then (10 : ℤ) ^ k else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkn : k ≤ n := by simpa using Finset.mem_range.mp hk
        have eq : ((n - k : ℕ) : ℤ) - (n : ℤ) = -(k : ℤ) := by omega
        have sub : n - (n - k) = k := by omega
        dsimp [F]
        rw [eq, sub, show cell 619 n (-(k : ℤ)) 0 = p n k 0 from (symm _ _ _).1, (pattern n hn).1 _ (by omega)]
        have eqcond : ((k : ℤ) ≠ (n : ℤ) ∧ (n % 2 = 1 ∨ (k : ℤ) ≠ (n : ℤ) - 1)) ↔ k < m := by
          dsimp [m]
          split <;> omega
        simp only [axis, decide_eq_true_eq, eqcond]
      _ = _ := by
        rw [← Finset.sum_filter]
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
  rw [hsum, Int.cast_sum]
  push_cast
  have h := geom_sum_mul (10 : ℚ) m
  linarith

private theorem closed (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = (-20 - 9 * (-10 : ℚ) ^ n + 11 * (10 : ℚ) ^ n) / 180 := by
  by_cases small : n = 1
  · subst n
    norm_num [show a 1 = 1 by decide]
  · rw [repunit n (by omega)]
    by_cases even : n % 2 = 0
    · have e : Even n := ⟨n / 2, by omega⟩
      rw [if_pos even, e.neg_pow]
      have h : (10 : ℚ) ^ n = (10 : ℚ) ^ (n - 1) * 10 := by
        rw [← pow_succ, show n - 1 + 1 = n by omega]
      rw [h]
      ring
    · have o : Odd n := ⟨n / 2, by omega⟩
      rw [if_neg even, o.neg_pow]
      ring

private theorem recurrence (n : ℕ) (hn : 4 ≤ n) :
    (a n : ℚ) = a (n - 1) + 100 * a (n - 2) - 100 * a (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp (disch := omega) only [closed, show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
    show k + 4 - 3 = k + 1 by omega]
  ring

private theorem series :
    PowerSeries.mk (fun n => (a n : ℚ)) *
      ((1 - PowerSeries.X) * (1 - 10 * PowerSeries.X) * (1 + 10 * PowerSeries.X) : PowerSeries ℚ) =
      1 - 100 * PowerSeries.X ^ 2 + 110 * PowerSeries.X ^ 3 := by
  let A : PowerSeries ℚ := mk (fun n => (a n : ℚ))
  change A * _ = _
  have expand : A * ((1-X)*(1-10*X)*(1+10*X)) = A - A*X^1 - 100*(A*X^2) + 100*(A*X^3) := by ring
  rw [expand]
  ext n
  have mulC (c : ℚ) (P : PowerSeries ℚ) : coeff n (C c * P) = c * coeff n P := coeff_C_mul _ _ _
  have c100 : (100 : PowerSeries ℚ) = C (100 : ℚ) := by exact (map_ofNat C 100).symm
  have c110 : (110 : PowerSeries ℚ) = C (110 : ℚ) := by exact (map_ofNat C 110).symm
  have shift (d : ℕ) : coeff n (A * X ^ d) = if d ≤ n then (a (n - d) : ℚ) else 0 := by
    rw [coeff_mul_X_pow']
    split <;> simp [A]
  simp only [map_add, map_sub, c100, c110, mulC, shift, coeff_X_pow, coeff_one, A, coeff_mk]
  by_cases h : 4 ≤ n
  · simp [show n ≠ 0 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega]
    linarith [recurrence n h]
  · interval_cases n <;> norm_num [show a 0 = 1 by decide, show a 1 = 1 by decide,
      show a 2 = 1 by decide, show a 3 = 111 by decide]

end OMA.A283351

theorem OMA.solution : type_of% @OMA.S_oeis_a283351.main :=
  ⟨OMA.A283351.series, OMA.A283351.closed, OMA.A283351.recurrence⟩
