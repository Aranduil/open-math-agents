import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- A common horizon works for all 25 starts, even without the bit test. -/

open CollatzConjecture

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hm _ _
  have table : ∀ q : Fin 5, ∀ r : Fin 5,
      let y := 256 * (5 + q.val) + ([91,103,111,127,155] : List ℕ)[r.val]!
      27 * 132 ≤ 44 * ((Finset.range 132).filter
        (fun i => collatzStep^[i] y % 2 = 0)).card := by
    decide +kernel
  have hr : ∃ r : Fin 5, n % 256 = ([91,103,111,127,155] : List ℕ)[r.val]! := by
    simp only [List.mem_cons, List.not_mem_nil] at hm
    rcases hm with h | h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · contradiction
  obtain ⟨r, hr⟩ := hr
  have bounds : 91 ≤ n % 256 ∧ n % 256 ≤ 155 := by
    rw [hr]
    fin_cases r <;> decide +kernel
  let q : Fin 5 := ⟨n / 256 - 5, by omega⟩
  have hn : n = 256 * (5 + q.val) + ([91,103,111,127,155] : List ℕ)[r.val]! := by
    rw [← hr]
    dsimp [q]
    omega
  refine ⟨132, by decide, ?_⟩
  rw [hn]
  exact table q r
