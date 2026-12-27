import OMAStatements.S_oeis_a206261
import Mathlib

open OMA.S_oeis_a206261 Finset PowerSeries Matrix

abbrev R := Fin 3 → Fin 2

abbrev b (j : Fin 2) (r s : R) := incr (r j.castSucc) (r j.succ) (s j.castSucc) (s j.succ)

abbrev Y {n} (x : Fin (n + 1) → R) := (∀ i i' : Fin (n + 1), i'.val = i.val + 1 → b 0 (x i) (x i') = b 1 (x i) (x i')) ∧
  ∀ i i' i'' : Fin (n + 1), i'.val = i.val + 1 → i''.val = i'.val + 1 → ∀ j, b j (x i) (x i') = b j (x i') (x i'')

def u : ℕ → R → R → ℕ
  | 0, r, s => if b 0 r s = b 1 r s then 1 else 0
  | n + 1, r, s => ∑ t, (if b 0 r s = b 1 r s ∧ b 0 r s = b 0 s t then 1 else 0) * u n s t

theorem Y0 {n} (r) (x : Fin (n + 2) → R) : Y (vecCons r x) ↔ (b 0 r (x 0) = b 1 r (x 0) ∧ b 0 r (x 0) = b 0 (x 0) (x 1)) ∧ Y x := by
  have k (i : Fin (n + 2)) : (i : ℕ) = 0 + 1 ↔ i = 1 := by simp [Fin.ext_iff]
  simp [Y, Fin.forall_fin_succ (n := n + 2)]
  grind

theorem K : ∀ n r s, #{x : Fin n → R | Y (vecCons r (vecCons s x))} = u n r s
  | 0, r, s => by
    simp [Y, u, Fin.forall_fin_succ, Fin.cons, filter_eq_empty_iff]
    grind
  | n + 1, r, s => by
    rw [card_filter, ← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type, u]
    congr with t
    rw [← K, card_filter, mul_sum]
    congr with y
    simp [Fin.consEquiv, ← vecCons.eq_1, Y0]
    grind

theorem H : ∀ n r s, u (n + 6) r s + 2 * u (n + 4) r s + 2 * u (n + 3) r s + u (n + 1) r s = 3 * u (n + 5) r s + 3 * u (n + 2) r s
  | 0 => by decide +kernel
  | n + 1 => fun r s => by
    have := sum_congr (s₁ := univ) rfl fun t _ => congrArg ((if b 0 r s = b 1 r s ∧ b 0 r s = b 0 s t then 1 else 0) * ·) (H n s t)
    simp only [mul_add, sum_add_distrib, mul_left_comm _ 2, mul_left_comm _ 3, ← mul_sum] at this
    exact this

theorem A (n) : a (n + 1) = ∑ r, ∑ s, u n r s := by
  have : a (n + 1) = #{x : Fin (n + 2) → R | Y x} := by
    unfold a
    congr! 7 <;> simp [Fin.forall_fin_succ, b]
  rw [this, card_filter, ← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type]
  congr with r
  rw [← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type]
  congr with s
  rw [← K, card_filter]
  rfl

theorem B (n) : a (n + 7) + 2 * a (n + 5) + 2 * a (n + 4) + a (n + 2) = 3 * a (n + 6) + 3 * a (n + 3) := by
  simp only [A, mul_sum, ← sum_add_distrib, H]

theorem k : a 1 = 24 ∧ a 2 = 28 ∧ a 3 = 44 ∧ a 4 = 64 ∧ a 5 = 93 ∧ a 6 = 128 := by
  rw [A 0, A 1, A 2, A 3, A 4, A 5]
  decide +kernel

theorem L : ∀ n, 6 * a (n + 2) = 72 + 26 * (n + 2) + 9 * (n + 2) ^ 2 + (n + 2) ^ 3 + 6 * (n % 2)
  | 0 | 1 | 2 | 3 | 4 => by
    simp [k]
  | n + 5 => by
    have := B n
    have := L n
    have := L (n + 1)
    have := L (n + 2)
    have := L (n + 3)
    have := L (n + 4)
    generalize a = f at *
    grind

theorem OMA.solution : type_of% @OMA.S_oeis_a206261.main := by
  have h := L
  have k := k
  have g n := congrArg (Nat.cast (R := ℚ)) (B n)
  push_cast at g
  generalize a = f at *
  refine ⟨?_, fun n i j => ?_, fun n i j => ?_⟩
  · ext (_ | _ | _ | _ | _ | _ | _ | n) <;> simp [k, pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, -eq_ratCast, ← map_ofNat C] <;> grind
  all_goals
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' i
    rw [eq_div_iff (by simp)]
    norm_cast
    grind
