import OMAStatements.S_oeis_a250878
import Mathlib

open OMA.S_oeis_a250878 Finset Matrix

instance (a b c d) : Decidable (Blk a b c d) := by
  unfold Blk
  infer_instance

def u : ℕ → (Fin 2 → Fin 4) → ℕ
  | 0, _ => 1
  | n + 1, r => ∑ s, (if Blk (r 0) (s 0) (r 1) (s 1) then 1 else 0) * u n s

theorem K : ∀ n r, #{x : Fin n → Fin 2 → Fin 4 | ∀ i : Fin n, Blk ((vecCons r x : Fin (n + 1) → _) i.castSucc 0) (x i 0) ((vecCons r x : Fin (n + 1) → _) i.castSucc 1) (x i 1)} = u n r
  | 0, r => by simp [u]
  | n + 1, r => by
    rw [card_filter, ← (Fin.consEquiv fun _ => Fin 2 → Fin 4).sum_comp, Fintype.sum_prod_type, u]
    congr with s
    rw [← K, card_filter, mul_sum]
    congr with y
    simp [Fin.forall_fin_succ, Fin.consEquiv, ← vecCons.eq_1, -cons_val']
    grind

theorem H : ∀ n r, u (n + 5) r + 6 * u (n + 3) r + u (n + 1) r = 4 * u (n + 4) r + 4 * u (n + 2) r
  | 0 => by decide +kernel
  | n + 1 => fun r => by
    have := sum_congr (s₁ := univ) rfl fun (s : Fin 2 → Fin 4) _ => congrArg ((if Blk (r 0) (s 0) (r 1) (s 1) then 1 else 0) * ·) (H n s)
    simp only [mul_add, sum_add_distrib, mul_left_comm _ 4, mul_left_comm _ 6, ← mul_sum] at this
    exact this

theorem A (n) : a n = ∑ r, u n r := by
  classical
  rw [a, Nat.card_congr ((Equiv.piComm _).subtypeEquiv fun x => by simp [Good, Equiv.piComm, Fin.forall_fin_one] : _ ≃ {x : Fin (n + 1) → Fin 2 → Fin 4 // ∀ i : Fin n, Blk (x i.castSucc 0) (x i.succ 0) (x i.castSucc 1) (x i.succ 1)}), Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, ← (Fin.consEquiv fun _ => Fin 2 → Fin 4).sum_comp, Fintype.sum_prod_type]
  congr with r
  rw [← K, card_filter]
  rfl

theorem B (n) : a (n + 5) + 6 * a (n + 3) + a (n + 1) = 4 * a (n + 4) + 4 * a (n + 2) := by
  simp only [A, mul_sum, ← sum_add_distrib, H]

theorem k : a 1 = 90 ∧ a 2 = 288 ∧ a 3 = 678 ∧ a 4 = 1328 := by
  simp only [A]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a250878.main := by
  have b := B
  have k := k
  generalize a = f at *
  refine ⟨k.1, k.2.1, k.2.2.1, k.2.2.2, fun n h => ?_, fun n h => ?_⟩ <;> obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  · grind
  · induction n using Nat.strong_induction_on with | _ n i
    obtain _ | _ | _ | _ | n := n
    iterate 4 simp [k]
    grind [i n, i (n + 1), i (n + 2), i (n + 3)]
