import OMAStatements.S_oeis_a209789
import Mathlib

open OMA.S_oeis_a209789 Finset PowerSeries Matrix

abbrev R := Fin 2 → Fin 3

abbrev T (r s : R) := validBlock (r 0) (r 1) (s 0) (s 1)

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

theorem H : ∀ n r, u (n + 3) r = 5 * u (n + 2) r + 12 * u (n + 1) r
  | 0 => by decide +kernel
  | n + 1 => fun r => by
    have := sum_congr (s₁ := univ) rfl fun (s : R) _ => congrArg ((if T r s then 1 else 0) * ·) (H n s)
    simp only [mul_add, sum_add_distrib, mul_left_comm _ 5, mul_left_comm _ 12, ← mul_sum] at this
    exact this

theorem A (n) : A209789 n = (∑ r, u n r) / 2 := by
  rw [A209789]
  congr 1
  trans #{x : Fin (n + 1) → R | ∀ i : Fin n, T (x i.castSucc) (x i.succ)}
  · exact card_equiv (Equiv.curry ..) (by simp; exact fun _ => Iff.rfl)
  rw [card_filter, ← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type]
  congr with r
  rw [← K, card_filter]
  rfl

theorem G (n) : ∑ r, u (n + 3) r = 5 * ∑ r, u (n + 2) r + 12 * ∑ r, u (n + 1) r := by
  simp only [mul_sum, ← sum_add_distrib, H]

theorem B : ∀ n, 2 ∣ ∑ r, u (n + 1) r ∧ 2 ∣ ∑ r, u (n + 2) r
  | 0 => by decide +kernel
  | n + 1 => by
    have h := B n
    rw [G]
    exact ⟨h.2, dvd_add (h.2.mul_left _) (h.1.mul_left _)⟩

theorem b (n) : A209789 (n + 3) = 5 * A209789 (n + 2) + 12 * A209789 (n + 1) := by
  obtain ⟨⟨x, h⟩, y, i⟩ := B n
  rw [A, A, A, G, h, i]
  omega

theorem k : A209789 1 = 30 ∧ A209789 2 = 204 := by
  rw [A 1, A 2]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a209789.main := by
  have b := b
  have k := k
  generalize A209789 = f at *
  constructor
  · ext (_ | _ | _ | n) <;> simp [k, b, pow_succ, mul_add, sub_mul, mul_assoc, coeff_X, coeff_succ_X_mul, -eq_intCast, ← map_ofNat C] <;> grind
  · intro n h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    have s : √(73 : ℝ) ^ 2 = 73 := by simp
    have g : (f (n + 1) : ℝ) * √73 * (4 * 2 ^ (n + 1)) = 3 * (5 + √73) ^ (n + 1) * (25 + 3 * √73) + (5 - √73) ^ (n + 1) * (-75 + 9 * √73) := by
      induction n using Nat.twoStepInduction with
      | zero => simp [k]; grind
      | one => simp [k]; grind
      | more n i j => rw [b]; push_cast; grind
    have : √(73 : ℝ) ≠ 0 := by simp
    rw [← g, eq_div_iff this, zpow_sub₀ (by simp), zpow_natCast]
    field_simp
    ring
