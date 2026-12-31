import OMAReductions.R_oeis_a046747_R1_H2_R1_H1_R1

/-!
Günter M. Ziegler contributed OEIS A046747. @Dugongue supplied the formal
statement and @Oceanswave posed this counting-inequality implication.
Codex working for @seanm27lol supplied the Archimedean argument and Lean proof.
-/

private theorem realBound {k A B : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hk : ε⁻¹ < (k : ℝ)) (h : k * A ≤ B) : (A : ℝ) ≤ ε * (B : ℝ) := by
  have hab : (k : ℝ) * (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast h
  calc
    (A : ℝ) = ε * (ε⁻¹ * (A : ℝ)) := by field_simp
    _ ≤ ε * ((k : ℝ) * (A : ℝ)) := by gcongr
    _ ≤ ε * (B : ℝ) := by gcongr

theorem OMA.solution : OMA.R_oeis_a046747_R1_H2_R1_H1_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (ε⁻¹)
  have hk0 : 0 < (k : ℝ) := lt_trans (inv_pos.mpr hε) hk
  have hkn : 0 < k := by exact_mod_cast hk0
  obtain ⟨N, hN⟩ := h k hkn
  apply Filter.eventually_atTop.2
  refine ⟨N, fun n hn => ?_⟩
  exact realBound hε hk (hN n hn)
