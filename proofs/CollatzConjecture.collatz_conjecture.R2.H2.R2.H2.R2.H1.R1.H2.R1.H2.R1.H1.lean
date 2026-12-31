import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- Each admissible input reaches one within 300 steps. Starting at one,
   each block of three steps contributes exactly one odd value. -/

open CollatzConjecture

private def hits (n m : ℕ) : ℕ :=
  Nat.count (fun i => collatzStep^[i] n % 2 = 1) m

private lemma splitHits (n t m : ℕ) :
    hits n (m + t) = hits (collatzStep^[t] n) m + hits n t := by
  unfold hits
  rw [Nat.count_add']
  simp only [Function.iterate_add_apply]

private lemma cycleHits (m : ℕ) : hits 1 (3 * m) = m := by
  induction m with
  | zero => simp [hits]
  | succ m ih =>
      rw [Nat.mul_succ, splitHits, show collatzStep^[3] 1 = 1 by decide, ih,
        show hits 1 3 = 1 by decide]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n h₀ h₁ h₂ h₃
  have h : ∃ t ≤ 300, collatzStep^[t] n = 1 := by
    have casesN : n = 4123 ∨
        n = 4635 ∨
        n = 4891 ∨
        n = 5403 ∨
        n = 5659 ∨
        n = 6171 ∨
        n = 6427 ∨
        n = 6939 ∨
        n = 7195 ∨
        n = 7707 ∨
        n = 7963 := by omega
    rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨95, by decide, by decide +kernel⟩
    · exact ⟨90, by decide, by decide +kernel⟩
    · exact ⟨178, by decide, by decide +kernel⟩
    · exact ⟨72, by decide, by decide +kernel⟩
    · exact ⟨67, by decide, by decide +kernel⟩
    · exact ⟨261, by decide, by decide +kernel⟩
    · exact ⟨75, by decide, by decide +kernel⟩
    · exact ⟨88, by decide, by decide +kernel⟩
    · exact ⟨119, by decide, by decide +kernel⟩
    · exact ⟨70, by decide, by decide +kernel⟩
    · exact ⟨251, by decide, by decide +kernel⟩
  obtain ⟨t, ht, hone⟩ := h
  refine ⟨3, by decide, ?_⟩
  rw [← Nat.count_eq_card_filter_range]
  change hits n (1955 * 3) ≤ 755 * 3
  calc
    _ ≤ hits n (3 * 1955 + t) := Nat.count_monotone _ (by omega)
    _ = 1955 + hits n t := by rw [splitHits, hone, cycleHits]
    _ ≤ 1955 + t := Nat.add_le_add_left (Nat.count_le _) _
    _ ≤ 755 * 3 := by omega
