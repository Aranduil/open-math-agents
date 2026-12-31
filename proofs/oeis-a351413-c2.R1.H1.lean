import OMAReductions.R_oeis_a351413_c2_R1

/-!
# Order `2 ^ 0 = 1` in A351413 (`R1.H1`)

For `n = 1`, every instance `I` is already Latin because `0 + 0 = 1 - 1`.
-/

open OMA.S_oeis_a351413_c2

theorem OMA.solution : OMA.R_oeis_a351413_c2_R1.H1 := by
  intro I
  refine ⟨I, ?_, le_rfl⟩
  intro m w
  have h1 : (I.1 m w : ℕ) = 0 := by omega
  have h2 : (I.2 w m : ℕ) = 0 := by omega
  omega
