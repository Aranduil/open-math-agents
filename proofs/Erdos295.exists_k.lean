import FormalConjectures.ErdosProblems.«295»

/-!
Erdős 295, existence of a finite unit fraction expansion.
Original formalization by @eitanteperman (#343), previously shortened by
@jacklarmer. This version combines the harmonic and greedy steps.
SPDX-License-Identifier: Apache-2.0
-/
-- Source: https://www.erdosproblems.com/295
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6ee252fc1cd5daa6afcc490941cb7c02eb80c7ba/proofs/Erdos295.exists_k.lean (via LTS Wiki)

open Finset

/-- Expand a/b using distinct denominators greater than k. When a/b ≥ 1/k,
the harmonic tail must cover the remainder. Once a/b < 1/k, taking the
ceiling of b/a gives a smaller numerator and keeps us below the new threshold. -/
private lemma expandUnit (m a b k : ℕ) (hk : 0 < k) (hb : 0 < b)
    (h : a * k < b ∨ (a : ℝ) / b ≤ ∑ i ∈ Ico (k + 1) m, (1 / i : ℝ)) :
    ∃ S : Finset ℕ, (∀ i ∈ S, k < i) ∧ ∑ i ∈ S, (1 / i : ℝ) = a / b := by
  by_cases ha : a = 0
  · exact ⟨∅, by simp [ha]⟩
  obtain ⟨d, hd, he, step⟩ : ∃ d : ℕ, k < d ∧ b ≤ a * d ∧
      (a * d - b < a ∧ a * d - b < b ∨ d = k + 1 ∧ k + 1 < m ∧ ¬ a * k < b) := by
    by_cases ht : a * k < b
    · have := Nat.div_add_mod (b + a - 1) a
      have := Nat.mod_lt (b + a - 1) (by omega : 0 < a)
      set d := (b + a - 1) / a
      have hkd : k < d := by
        by_contra! h'
        have := Nat.mul_le_mul_left a h'
        omega
      have := Nat.le_mul_of_pos_right a hk
      exact ⟨d, hkd, by omega, .inl (by omega)⟩
    · have hm : k + 1 < m := by
        by_contra! h'
        have hs := h.resolve_left ht
        rw [Ico_eq_empty_of_le h', sum_empty] at hs
        exact (not_lt_of_ge hs) (by positivity)
      exact ⟨k + 1, by omega, by rw [Nat.mul_succ]; omega, .inr ⟨rfl, hm, ht⟩⟩
  have hd0 := hk.trans hd
  have eq : (a : ℝ) / b = 1 / d + ((a * d - b : ℕ) : ℝ) / (↑(b * d : ℕ)) := by
    rw [Nat.cast_sub he]
    push_cast
    field_simp
    ring
  obtain ⟨S, hS, e⟩ := expandUnit m (a * d - b) (b * d) d hd0 (by positivity)
    (by
      rcases step with hs | ⟨rfl, hm, ht⟩
      · exact .inl (Nat.mul_lt_mul_of_pos_right hs.2 hd0)
      · have hs := h.resolve_left ht
        rw [eq, sum_eq_sum_Ico_succ_bot hm] at hs
        exact .inr (le_of_add_le_add_left hs))
  exact ⟨insert d S, fun i hi => (mem_insert.mp hi).elim (· ▸ hd) (hd.trans <| hS i ·),
    by rw [sum_insert (fun h => lt_irrefl d (hS d h)), e, ← eq]⟩
termination_by (m - k, a)
decreasing_by
  by_cases hm : k < m
  · exact Prod.Lex.left _ _ (by omega)
  · rw [show m - d = m - k by omega]
    exact Prod.Lex.right _ (by omega)

theorem OMA.solution : type_of% @Erdos295.exists_k := by
  intro N
  obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.1
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ => by positivity).1
      fun h => Real.not_summable_one_div_natCast ((summable_nat_add_iff (N + 2)).1 h)) 1).exists
  obtain ⟨S, hS, hs⟩ := expandUnit (N + 2 + m) 1 1 (N + 1) (by omega) (by decide)
    (.inr (by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      simpa [add_comm, add_left_comm, add_assoc] using hm))
  let e := S.orderIsoOfFin rfl
  refine ⟨_, fun i => e i, fun i => (Nat.le_succ N).trans (hS _ (e i).2).le, e.strictMono, ?_⟩
  simpa using (Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl).trans ((sum_coe_sort _ _).trans hs)
