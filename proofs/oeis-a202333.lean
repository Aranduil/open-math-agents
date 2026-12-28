import OMAStatements.S_oeis_a202333
import Mathlib

open OMA.S_oeis_a202333 Finset PowerSeries Matrix

abbrev R := Fin 7 → Fin 2

abbrev T (r s : R) := isValid 0 ![s] ∧ ∀ c, r c = 1 → s c = 1

def u : ℕ → R → ℕ
  | 0, r => #{s | T r s} ^ 2
  | n + 1, r => ∑ s with T r s, u n s

theorem w : ∀ a b c, win2Ok a b c ↔ (a = 1 → b = 1 ∧ c = 1) := by
  unfold win2Ok
  decide

theorem Z {n r} {x : Fin (n + 2) → R} : isValid (n + 2) (vecCons r x) ↔ isValid 0 ![r] ∧ (∀ c, r c = 1 → x 0 c = 1 ∧ x 1 c = 1) ∧ isValid (n + 1) x := by
  simp only [isValid, w]
  rw [Fin.forall_fin_succ (n := n + 2)]
  simp [Fin.forall_fin_succ (n := n), forall_and]
  grind

theorem K : ∀ n r, isValid 0 ![r] → #{x : Fin (n + 2) → R | isValid (n + 2) (vecCons r x)} = u n r
  | 0, r, h => by
    rw [u, sq, ← card_product, card_equiv (finTwoArrowEquiv R)]
    simp [Z, h]
    simp [T, isValid, Fin.forall_fin_two, forall_and]
    grind
  | n + 1, r, h => by
    rw [card_filter, ← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type, u, sum_filter]
    congr with s
    split_ifs with g
    · rw [← K _ _ g.1, card_filter]
      congr with y
      simp [Fin.consEquiv, Z, h, ← vecCons.eq_1]
      grind
    · simp [Fin.consEquiv, Z, h, ← vecCons.eq_1]
      grind

theorem H : ∀ n r, isValid 0 ![r] → u (n + 8) r + 28 * u (n + 6) r + 70 * u (n + 4) r + 28 * u (n + 2) r + u n r = 8 * u (n + 7) r + 56 * u (n + 5) r + 56 * u (n + 3) r + 8 * u (n + 1) r
  | 0 => by decide +kernel
  | n + 1 => fun r _ => by
    have := sum_congr (s₁ := {s | T r s}) rfl fun s h => H n s (by simp at h; exact h.1)
    simp only [sum_add_distrib, ← mul_sum] at this
    exact this

theorem A n : a (n + 1) = u n 0 := by
  rw [← K _ _ (by decide), a, if_neg n.succ_ne_zero, Fintype.card_subtype]
  congr with x
  simp [isValid, w, Fin.forall_fin_succ]

theorem B n : a (n + 9) + 28 * a (n + 7) + 70 * a (n + 5) + 28 * a (n + 3) + a (n + 1) = 8 * a (n + 8) + 56 * a (n + 6) + 56 * a (n + 4) + 8 * a (n + 2) := by
  simp only [A, H _ 0 (by decide)]

theorem k : a 1 = 81 ∧ a 2 = 270 ∧ a 3 = 746 ∧ a 4 = 1796 ∧ a 5 = 3896 ∧ a 6 = 7790 ∧ a 7 = 14588 ∧ a 8 = 25885 := by
  rw [A 0, A 1, A 2, A 3, A 4, A 5, A 6, A 7]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a202333.main := by
  have b := B
  have k := k
  have z : a 0 = 0 := rfl
  generalize @a = f at *
  constructor
  · have g n := congrArg (Nat.cast (R := ℚ)) (b n)
    push_cast at g
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [k, z, pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, -eq_ratCast, ← map_ofNat C] <;> grind
  · intro n h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    grind
