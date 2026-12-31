import OMAStatements.S_oeis_a221464
import Mathlib

open PowerSeries

/-!
Proof sketch. The neighbor condition with `x 0 = 0` reduces to `x 1 ≠ 0`, `x 3 ≠ x 4` and
`¬(x 2 = x 1 ∧ x 2 = x 3)`. The map `x ↦ (x 1, (x 2 - x 1, x 3 - x 1), x 4 - x 3)` is a bijection
onto `{b ≠ 0} × {(u, v) ≠ (0, 0)} × {w ≠ 0}`, so `a n = n * (n * (n + 2)) * n = n ^ 4 + 2 n ^ 3`.
The recurrence and the coefficients of the g.f. after multiplication by `(1 - X)^5`
reduce to polynomial identities, separating off the first five coefficients.
-/

namespace R221464
open OMA.S_oeis_a221464

theorem v0 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 0 = a := rfl
theorem v1 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 1 = b := rfl
theorem v2 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 2 = c := rfl
theorem v3 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 3 = d := rfl
theorem v4 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 4 = e := rfl

theorem fin5_cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  decide

theorem cond_iff {n : ℕ} (x : Fin 5 → Fin (n + 1)) :
    (x 0 = 0 ∧ ∀ i : Fin 5, ∃ j : Fin 5, (j.val + 1 = i.val ∨ i.val + 1 = j.val) ∧ x i ≠ x j) ↔
    (x 0 = 0 ∧ x 1 ≠ 0 ∧ x 3 ≠ x 4 ∧ ¬(x 2 = x 1 ∧ x 2 = x 3)) := by
  have k0 : ∀ j : Fin 5, (j.val + 1 = (0 : Fin 5).val ∨ (0 : Fin 5).val + 1 = j.val) → j = 1 := by
    decide
  have k2 : ∀ j : Fin 5, (j.val + 1 = (2 : Fin 5).val ∨ (2 : Fin 5).val + 1 = j.val) →
      j = 1 ∨ j = 3 := by
    decide
  have k4 : ∀ j : Fin 5, (j.val + 1 = (4 : Fin 5).val ∨ (4 : Fin 5).val + 1 = j.val) → j = 3 := by
    decide
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, ?_, ?_, ?_⟩
    · obtain ⟨j, hj, hx⟩ := h 0
      rw [k0 j hj, h0] at hx
      exact fun e => hx e.symm
    · obtain ⟨j, hj, hx⟩ := h 4
      rw [k4 j hj] at hx
      exact fun e => hx e.symm
    · obtain ⟨j, hj, hx⟩ := h 2
      rcases k2 j hj with rfl | rfl
      · exact fun e => hx e.1
      · exact fun e => hx e.2
  · rintro ⟨h0, h1, h34, h2⟩
    refine ⟨h0, fun i => ?_⟩
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, by rw [h0]; exact fun e => h1 e.symm⟩
    · exact ⟨0, by decide, by rw [h0]; exact h1⟩
    · by_cases e : x 2 = x 1
      · exact ⟨3, by decide, fun e' => h2 ⟨e, e'⟩⟩
      · exact ⟨1, by decide, e⟩
    · by_cases e : x 3 = x 2
      · exact ⟨4, by decide, h34⟩
      · exact ⟨2, by decide, e⟩
    · exact ⟨3, by decide, fun e => h34 e.symm⟩

theorem card_a (n : ℕ) : a n = n * (n * (n + 2) * n) := by
  have hsq : (n + 1) * (n + 1) - 1 = n * (n + 2) := by
    rw [show (n + 1) * (n + 1) = n * (n + 2) + 1 by ring, Nat.add_sub_cancel]
  have hT : (((Finset.univ : Finset (Fin (n + 1))).erase 0) ×ˢ
      (((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).erase (0, 0)) ×ˢ
        ((Finset.univ : Finset (Fin (n + 1))).erase 0))).card = n * (n * (n + 2) * n) := by
    rw [Finset.card_product, Finset.card_product,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (n + 1))),
      Finset.card_erase_of_mem (Finset.mem_univ ((0, 0) : Fin (n + 1) × Fin (n + 1))),
      Finset.card_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.add_sub_cancel,
      hsq]
  rw [← hT]
  unfold a
  refine Finset.card_nbij'
    (fun x : Fin 5 → Fin (n + 1) =>
      ((x 1, (x 2 - x 1, x 3 - x 1), x 4 - x 3) : Fin (n + 1) × (Fin (n + 1) × Fin (n + 1)) × Fin (n + 1)))
    (fun p : Fin (n + 1) × (Fin (n + 1) × Fin (n + 1)) × Fin (n + 1) =>
      (![0, p.1, p.2.1.1 + p.1, p.2.1.2 + p.1, p.2.2 + (p.2.1.2 + p.1)] : Fin 5 → Fin (n + 1)))
    ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h0, h1, h34, h2⟩ := (cond_iff x).1 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_erase.2 ⟨h1, Finset.mem_univ _⟩,
      Finset.mem_product.2 ⟨Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩,
        Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩⟩)
    · show (x 2 - x 1, x 3 - x 1) ≠ (0, 0)
      intro e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact h2 ⟨sub_eq_zero.1 e1, (sub_eq_zero.1 e1).trans (sub_eq_zero.1 e2).symm⟩
    · show x 4 - x 3 ≠ 0
      exact fun e => h34 (sub_eq_zero.1 e).symm
  · rintro ⟨b, ⟨u, v⟩, w⟩ hp
    obtain ⟨hb, huvw⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hp)
    obtain ⟨huv, hw⟩ := Finset.mem_product.1 huvw
    have hb' : b ≠ 0 := (Finset.mem_erase.1 hb).1
    have huv' : (u, v) ≠ (0, 0) := (Finset.mem_erase.1 huv).1
    have hw' : w ≠ 0 := (Finset.mem_erase.1 hw).1
    refine Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_univ _, (cond_iff _).2 ⟨rfl, hb', ?_, ?_⟩⟩)
    · show v + b ≠ w + (v + b)
      intro e
      apply hw'
      have h : w = w + (v + b) - (v + b) := (add_sub_cancel_right w (v + b)).symm
      rw [h, ← e, sub_self]
    · show ¬(u + b = b ∧ u + b = v + b)
      rintro ⟨e1, e2⟩
      apply huv'
      have hu : u = 0 := add_right_cancel (e1.trans (zero_add b).symm)
      have hv : v = 0 := add_right_cancel ((e2.symm.trans e1).trans (zero_add b).symm)
      rw [hu, hv]
  · intro x hx
    have h0 : x 0 = 0 := ((cond_iff x).1 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2).1
    funext k
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
      simp only [v0, v1, v2, v3, v4, sub_add_cancel, h0]
  · rintro ⟨b, ⟨u, v⟩, w⟩ _
    simp only [v1, v2, v3, v4, add_sub_cancel_right]

theorem a_eq (n : ℕ) : (a n : ℤ) = (n : ℤ) ^ 4 + 2 * (n : ℤ) ^ 3 := by
  rw [card_a]
  push_cast
  ring

end R221464

theorem OMA.solution : type_of% @OMA.S_oeis_a221464.main := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simp [R221464.a_eq]
    ring
  · rw [mul_comm]
    ring_nf
    ext (_|_|_|_|_|n) <;>
      simp [← map_ofNat C, coeff_mul_X_pow', coeff_X_pow, coeff_X, -eq_intCast, R221464.a_eq] <;> ring
