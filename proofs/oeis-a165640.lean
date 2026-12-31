import OMAStatements.S_oeis_a165640
import Mathlib

-- A shorter proof, written independently of the proof that was merged first.

open OMA.S_oeis_a165640 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a165640.main := by
  intro n hn
  by_cases h3 : 3 ≤ n
  · have hT : (S n).card = ((range ((2 * n + 3) / 5 + 1)).filter fun z => z % 3 = n % 3).card := by
      refine card_bij (fun t _ => t.2.2) (fun ⟨x, y, z⟩ h => ?_) (fun ⟨x, y, z⟩ h ⟨x', y', z'⟩ h' hz => ?_) (fun z hz => ?_)
      · simp only [S, mem_filter, mem_product, mem_range] at h ⊢; omega
      · simp only [S, mem_filter, mem_product, mem_range] at h h' hz
        have : x = x' := by omega
        have : y = y' := by omega
        simp_all
      · simp only [mem_filter, mem_range] at hz
        refine ⟨((n + 2 * z - 3) / 3, (2 * n + 3 - 5 * z) / 3, z), ?_, rfl⟩
        simp only [S, mem_filter, mem_product, mem_range]
        refine ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
    have cm (v b : ℕ) : ((range b).filter fun z => z % 3 = v % 3).card = b / 3 + if v % 3 < b % 3 then 1 else 0 := by
      induction b with
      | zero => simp
      | succ b ih =>
        rw [range_add_one, filter_insert]
        by_cases h : b % 3 = v % 3
        · rw [if_pos h, card_insert_of_notMem (by simp), ih]; split_ifs <;> omega
        · rw [if_neg h, ih]; split_ifs <;> omega
    rw [a, hT, cm]
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 15 ∧ n = 15 * q + r :=
      ⟨n / 15, n % 15, Nat.mod_lt _ (by decide), (Nat.div_add_mod n 15).symm⟩
    interval_cases r <;> split_ifs <;> omega
  · rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl <;> decide
