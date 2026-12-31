import OMAReductions.R_mo_269814_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_269814_R1.H1 := by
  rintro n h ⟨k, rfl⟩ _
  have := (by decide +kernel : ∀ k < 101, 0 < k → (List.range 30).any fun i => [1, 3, 7, 11, 13, 17, 19, 23].any fun x => i ≤ k + k && k + k == x.totient + (k + k + 1 - i).totient) k (by omega) (by omega)
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  obtain ⟨i, -, x, hx, hi, e⟩ := this
  exact ⟨x, _, by simp at hx; omega, by omega, e⟩
