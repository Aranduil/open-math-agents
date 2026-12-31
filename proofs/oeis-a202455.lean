import OMAStatements.S_oeis_a202455
import Mathlib

open OMA.S_oeis_a202455 Finset PowerSeries

abbrev R := Fin 4 → Bool

abbrev T (r s : R) := (s 0 → s 1 ∧ s 2 ∧ s 3) ∧ ∀ j, r j → s j

def u : ℕ → R → ℕ
  | 0, r => #{s | T r s} ^ 3
  | n + 1, r => ∑ s, (if T r s then 1 else 0) * u n s

theorem w : ∀ a b c d, win a b c ≤ win b c d ↔ (a → b ∧ c ∧ d) := by decide

theorem K : ∀ n r, #{x : Fin (n + 3) → R | (∀ i, windowsOK (List.ofFn (x i))) ∧ ∀ j, windowsOK (r j :: List.ofFn fun i => x i j)} = u n r
  | 0, r => by
    rw [u, ← Fintype.card_piFinset_const]
    congr with x
    simp [windowsOK, w, List.ofFn_succ, forall_and, Fin.forall_fin_succ (n := 2), imp_iff_not_or, or_and_left]
  | n + 1, r => by
    rw [card_filter, ← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type, u]
    congr with s
    rw [← K, card_filter, mul_sum]
    congr with y
    simp [Fin.consEquiv, Fin.forall_fin_succ (n := n + 3), List.ofFn_succ, windowsOK, w]
    grind

theorem H : ∀ n r, u (n + 5) r + 10 * u (n + 3) r + 5 * u (n + 1) r = 5 * u (n + 4) r + 10 * u (n + 2) r + u n r
  | 0 => by decide +kernel
  | n + 1 => fun r => by
    have := sum_congr (s₁ := univ) rfl fun (s : R) _ => congrArg ((if T r s then 1 else 0) * ·) (H n s)
    simp only [mul_add, sum_add_distrib, mul_left_comm _ 5, mul_left_comm _ 10, ← mul_sum] at this
    exact this

theorem A n : a (n + 1) = u n fun _ => false := by
  rw [← K, a]
  congr with x
  simp [good, List.ofFn_succ, windowsOK, w]

theorem B n : a (n + 6) + 10 * a (n + 4) + 5 * a (n + 2) = 5 * a (n + 5) + 10 * a (n + 3) + a (n + 1) := by
  simp only [A, H]

theorem k : a 1 = 729 ∧ a 2 = 1194 ∧ a 3 = 1876 ∧ a 4 = 2835 ∧ a 5 = 4137 := by
  rw [A 0, A 1, A 2, A 3, A 4]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a202455.main := by
  have b := B
  have k := k
  generalize @a = f at *
  constructor
  · intro n h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    grind
  · ext (_ | _ | _ | _ | _ | _ | n) <;> simp [k, pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, -eq_intCast, ← map_ofNat C] <;> grind
