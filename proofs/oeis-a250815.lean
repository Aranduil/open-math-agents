import OMAStatements.S_oeis_a250815
import Mathlib

open OMA.S_oeis_a250815 Finset PowerSeries Matrix

abbrev R := Fin 4 → Fin 3

abbrev T (r s : R) := ∀ i : Fin 3, CellOK (r i.castSucc) (s i.castSucc) (r i.succ) (s i.succ)

instance (a b c d) : Decidable (CellOK a b c d) := by
  unfold CellOK
  infer_instance

def u : ℕ → R → ℕ
  | 0, _ => 1
  | n + 1, r => ∑ s, (if T r s then 1 else 0) * u n s

theorem K : ∀ n r, #{x : Fin n → R | ∀ i : Fin n, T ((vecCons r x : Fin (n + 1) → R) i.castSucc) (x i)} = u n r
  | 0, r => by simp [u]
  | n + 1, r => by
    rw [card_filter, ← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type, u]
    congr with s
    rw [← K, card_filter, mul_sum]
    congr with y
    simp only [Fin.forall_fin_succ (n := n), Fin.consEquiv]
    simp [← vecCons.eq_1, -cons_val']
    grind

theorem H : ∀ n r, u (n + 5) r + 10 * u (n + 3) r + 5 * u (n + 1) r = 5 * u (n + 4) r + 10 * u (n + 2) r + u n r
  | 0 => by decide +kernel
  | n + 1 => fun r => by
    have := sum_congr (s₁ := univ) rfl fun (s : R) _ => congrArg ((if T r s then 1 else 0) * ·) (H n s)
    simp only [mul_add, sum_add_distrib, mul_left_comm _ 5, mul_left_comm _ 10, ← mul_sum] at this
    exact this

theorem A (n) : a n = ∑ r, u n r := by
  trans Nat.card {x : Fin (n + 1) → R // ∀ i : Fin n, T (x i.castSucc) (x i.succ)}
  · exact Nat.card_congr ((Equiv.piComm _).subtypeEquiv fun x => forall_comm)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, ← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type]
  congr with r
  rw [← K, card_filter]
  rfl

theorem B (n) : a (n + 5) + 10 * a (n + 3) + 5 * a (n + 1) = 5 * a (n + 4) + 10 * a (n + 2) + a n := by
  simp only [A, mul_sum, ← sum_add_distrib, H]

theorem k : a 0 = 81 ∧ a 1 = 432 ∧ a 2 = 1315 ∧ a 3 = 3081 ∧ a 4 = 6171 := by
  rw [A 0, A 1, A 2, A 3, A 4]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a250815.main := by
  have b := B
  have k := k
  unfold G
  generalize a = f at *
  have L (n : ℕ) : (f n : ℚ) = (15 / 4) * (n : ℚ) ^ 4 + 36 * (n : ℚ) ^ 3 + (527 / 4) * (n : ℚ) ^ 2 + (359 / 2) * (n : ℚ) + 81 := by
    induction n using Nat.strong_induction_on with | _ n i
    obtain _ | _ | _ | _ | _ | n := n
    iterate 5 norm_num [k]
    have := congrArg (Nat.cast (R := ℚ)) (b n)
    push_cast at *
    grind [i n, i (n + 1), i (n + 2), i (n + 3), i (n + 4)]
  refine ⟨fun n h => ?_, ?_, fun n _ => L n⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    grind
  · rw [eq_mul_inv_iff_mul_eq (by simp)]
    ext (_ | _ | _ | _ | _ | _ | n) <;> simp [L, pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, -eq_ratCast, ← map_ofNat C] <;> ring
