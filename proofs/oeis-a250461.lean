import OMAStatements.S_oeis_a250461
import Mathlib

open OMA.S_oeis_a250461 Finset PowerSeries Matrix

def u : ℕ → (Fin 2 → Fin 2) → ℕ
  | 0, _ => 1
  | n + 1, r => ∑ s, (if okBlock (r 0) (r 1) (s 0) (s 1) then 1 else 0) * u n s

theorem K : ∀ n r, #{x : Fin n → Fin 2 → Fin 2 | isValid n (vecCons r x)} = u n r
  | 0, r => by simp [isValid, u]
  | n + 1, r => by
    rw [card_filter, ← (Fin.consEquiv fun _ => Fin 2 → Fin 2).sum_comp, Fintype.sum_prod_type, u]
    congr with s
    rw [← K, card_filter, mul_sum]
    congr with y
    simp [isValid, Fin.forall_fin_succ, Fin.consEquiv, ← vecCons.eq_1, -cons_val']
    grind

theorem H : ∀ n r, u (n + 4) r + 2 * u (n + 1) r = 3 * u (n + 3) r
  | 0 => by decide +kernel
  | n + 1 => fun r => by
    have := sum_congr (s₁ := univ) rfl fun s _ => congrArg ((if okBlock (r 0) (r 1) (s 0) (s 1) then 1 else 0) * ·) (H n s)
    simp only [mul_add, sum_add_distrib, mul_left_comm _ 2, mul_left_comm _ 3, ← mul_sum] at this
    exact this

theorem A (n) : a (n + 1) = ∑ r, u (n + 1) r := by
  rw [a, card_filter, ← (Fin.consEquiv fun _ => Fin 2 → Fin 2).sum_comp, Fintype.sum_prod_type]
  congr with r
  rw [← K, card_filter]
  rfl

theorem B (n) : a (n + 4) + 2 * a (n + 1) = 3 * a (n + 3) := by
  simp only [A, mul_sum, ← sum_add_distrib, H]

theorem k : a 0 = 0 ∧ a 1 = 11 ∧ a 2 = 31 ∧ a 3 = 85 := by
  rw [A 0, A 1, A 2]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a250461.main := by
  have b := B
  have k := k
  generalize a = f at *
  refine ⟨fun n h => ?_, ?_, fun n h => ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    grind
  · have g n := congrArg (Nat.cast (R := ℚ)) (b n)
    push_cast at g
    ext (_ | _ | _ | _ | n) <;> simp [k, mul_add, mul_sub, sub_mul, pow_succ, ← mul_assoc, coeff_X, -eq_ratCast, ← map_ofNat C] <;> grind
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    have s : √(3 : ℝ) ^ 2 = 3 := by simp
    induction n using Nat.strong_induction_on with | _ n i
    obtain _ | _ | _ | n := n
    iterate 3 simp [k]; grind
    have := i n
    have := i (n + 2)
    have g := congrArg (Nat.cast (R := ℝ)) (b n)
    push_cast at g
    grind
