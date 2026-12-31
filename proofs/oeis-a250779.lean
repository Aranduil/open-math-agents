import OMAStatements.S_oeis_a250779
import Mathlib

open OMA.S_oeis_a250779 Finset PowerSeries Matrix

abbrev R := Fin 5 → Fin 2

abbrev T (r s : R) := ∀ i : Fin 4, CellOK (r i.castSucc) (r i.succ) (s i.castSucc) (s i.succ)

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

theorem H : ∀ n r, u (n + 8) r + 27 * u (n + 6) r + 55 * u (n + 4) r + 13 * u (n + 2) r = 8 * u (n + 7) r + 50 * u (n + 5) r + 36 * u (n + 3) r + 2 * u (n + 1) r
  | 0 => by decide +kernel
  | n + 1 => fun r => by
    have := sum_congr (s₁ := univ) rfl fun (s : R) _ => congrArg ((if T r s then 1 else 0) * ·) (H n s)
    simp only [mul_add, sum_add_distrib, mul_left_comm _ 2, mul_left_comm _ 8, mul_left_comm _ 13, mul_left_comm _ 27, mul_left_comm _ 36, mul_left_comm _ 50, mul_left_comm _ 55, ← mul_sum] at this
    exact this

theorem A (n) : a n = ∑ r, u n r := by
  change Nat.card {x : Fin (n + 1) → R // ∀ i : Fin n, T (x i.castSucc) (x i.succ)} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, ← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type]
  congr with r
  rw [← K, card_filter]
  rfl

theorem B (n) : a (n + 8) + 27 * a (n + 6) + 55 * a (n + 4) + 13 * a (n + 2) = 8 * a (n + 7) + 50 * a (n + 5) + 36 * a (n + 3) + 2 * a (n + 1) := by
  simp only [A, mul_sum, ← sum_add_distrib, H]

theorem k : a 1 = 99 ∧ a 2 = 238 ∧ a 3 = 534 ∧ a 4 = 1152 ∧ a 5 = 2426 ∧ a 6 = 5028 ∧ a 7 = 10306 := by
  rw [A 1, A 2, A 3, A 4, A 5, A 6, A 7]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a250779.main := by
  have b := B
  have k := k
  unfold G
  generalize a = f at *
  have L (n : ℕ) : (f (n + 1) : ℚ) = (-288 + 507 * 2 ^ (n + 1) - 116 * (n + 1 : ℚ) - 12 * (n + 1 : ℚ) ^ 2 - 4 * (n + 1 : ℚ) ^ 3) / 6 := by
    induction n using Nat.strong_induction_on with | _ n i
    obtain _ | _ | _ | _ | _ | _ | _ | n := n
    iterate 7 norm_num [k]
    have := congrArg (Nat.cast (R := ℚ)) (b n)
    push_cast at *
    grind [i n, i (n + 1), i (n + 2), i (n + 3), i (n + 4), i (n + 5), i (n + 6)]
  refine ⟨fun n h => ?_, ?_, fun n h => ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    qify
    simp [L]
    ring
  · rw [eq_mul_inv_iff_mul_eq (by simp)]
    ext (_ | _ | _ | _ | _ | _ | n) <;> simp [L, pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, -eq_ratCast, ← map_ofNat C] <;> ring
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp [L]
