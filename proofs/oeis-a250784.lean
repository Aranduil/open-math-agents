import OMAStatements.S_oeis_a250784
import Mathlib

open OMA.S_oeis_a250784 Finset PowerSeries Matrix

abbrev R := Fin 3 → Fin 2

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

theorem H : ∀ n r, u (n + 4) r + 4 * u (n + 2) r + u (n + 1) r = 4 * u (n + 3) r + 2 * u n r
  | 0 => by decide +kernel
  | n + 1 => fun r => by
    have := sum_congr (s₁ := univ) rfl fun (s : R) _ => congrArg ((if T r s then 1 else 0) * ·) (H n s)
    simp only [mul_add, sum_add_distrib, mul_left_comm _ 2, mul_left_comm _ 4, ← mul_sum] at this
    exact this

theorem A (n) : a n = ∑ r, u n r := by
  trans Nat.card {x : Fin (n + 1) → R // ∀ i : Fin n, T (x i.castSucc) (x i.succ)}
  · exact Nat.card_congr ((Equiv.piComm _).subtypeEquiv fun x => forall_comm)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, ← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type]
  congr with r
  rw [← K, card_filter]
  rfl

theorem B (n) : a (n + 4) + 4 * a (n + 2) + a (n + 1) = 4 * a (n + 3) + 2 * a n := by
  simp only [A, mul_sum, ← sum_add_distrib, H]

theorem k : a 1 = 18 ∧ a 2 = 46 ∧ a 3 = 106 ∧ a 4 = 238 := by
  rw [A 1, A 2, A 3, A 4]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a250784.main := by
  have b := B
  have k := k
  generalize a = f at *
  refine ⟨k.1, k.2.1, k.2.2.1, k.2.2.2, ?_⟩
  grind
