import OMAStatements.S_oeis_a250854
import Mathlib

open OMA.S_oeis_a250854 Finset PowerSeries Matrix

abbrev R := Fin 3 → Fin 4

abbrev T (r s : R) := ∀ i : Fin 2, Blk (r i.castSucc) (s i.castSucc) (r i.succ) (s i.succ)

instance (a b c d) : Decidable (Blk a b c d) := by
  unfold Blk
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

theorem H : ∀ n r, u (n + 7) r + 21 * u (n + 5) r + 35 * u (n + 3) r + 7 * u (n + 1) r = 7 * u (n + 6) r + 35 * u (n + 4) r + 21 * u (n + 2) r + u n r
  | 0 => by decide +kernel
  | n + 1 => fun r => by
    have := sum_congr (s₁ := univ) rfl fun (s : R) _ => congrArg ((if T r s then 1 else 0) * ·) (H n s)
    simp only [mul_add, sum_add_distrib, mul_left_comm _ 7, mul_left_comm _ 21, mul_left_comm _ 35, ← mul_sum] at this
    exact this

theorem A (n) : a n = ∑ r, u n r := by
  trans Nat.card {x : Fin (n + 1) → R // ∀ i : Fin n, T (x i.castSucc) (x i.succ)}
  · exact Nat.card_congr ((Equiv.piComm _).subtypeEquiv fun x => forall_comm)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, ← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type]
  congr with r
  rw [← K, card_filter]
  rfl

theorem B (n) : a (n + 7) + 21 * a (n + 5) + 35 * a (n + 3) + 7 * a (n + 1) = 7 * a (n + 6) + 35 * a (n + 4) + 21 * a (n + 2) + a n := by
  simp only [A, mul_sum, ← sum_add_distrib, H]

theorem k : a 0 = 64 ∧ a 1 = 543 ∧ a 2 = 2457 ∧ a 3 = 8037 ∧ a 4 = 21436 ∧ a 5 = 49599 ∧ a 6 = 103293 := by
  rw [A 0, A 1, A 2, A 3, A 4, A 5, A 6]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a250854.main := by
  have b := B
  have k := k
  generalize a = f at *
  have L (n : ℕ) : 36 * (f n : ℤ) = 8 * (n : ℤ) ^ 6 + 141 * n ^ 5 + 953 * n ^ 4 + 3423 * n ^ 3 + 6527 * n ^ 2 + 6192 * n + 2304 := by
    induction n using Nat.strong_induction_on with | _ n i
    obtain _ | _ | _ | _ | _ | _ | _ | n := n
    iterate 7 simp [k]
    have := b n
    grind [i n, i (n + 1), i (n + 2), i (n + 3), i (n + 4), i (n + 5), i (n + 6)]
  refine ⟨k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2.1, k.2.2.2.2.2.2, ?_, fun n _ => ?_, fun n _ => L n⟩ <;> grind
