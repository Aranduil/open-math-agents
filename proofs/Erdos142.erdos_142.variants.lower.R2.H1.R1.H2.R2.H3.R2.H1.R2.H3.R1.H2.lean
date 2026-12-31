import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2_H1_R2_H3_R1

-- Shorter proof: adapts the merged proof of the sibling step
-- Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R3.H1.R2.H2.R1.H1 (same lifting argument);
-- original author credit stays with that proof.
open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2_H1_R2_H3_R1.H2 := by
  classical
  intro k N p hk _ hp S hS hS'
  have b x (h : x ∈ S) := mem_Icc.1 (hS h)
  rintro ⟨a, d, hd, h⟩
  choose! f m e using fun i j => mem_image.1 (h i j)
  have e0 := e 0 (by omega)
  have e1 := e 1 (by omega)
  have b0 := b _ (m 0 (by omega))
  have b1 := b _ (m 1 (by omega))
  have key i : i < k → (f i : ℤ) = f 0 + i * (f 1 - f 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro j
      have c := ih (by omega)
      have := b _ (m i (by omega))
      have := b _ (m _ j)
      have z : (p : ℤ) ∣ f (i + 1) - f i - (f 1 - f 0) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [e _ j, e i (by omega), e1, e0]
        push_cast
        ring
      have := Int.eq_zero_of_abs_lt_dvd z (by rw [abs_lt]; omega)
      push_cast
      linarith
  rcases lt_trichotomy (f 0) (f 1) with l | l | l
  · refine hS' ⟨f 0, f 1 - f 0, by omega, fun i j => ?_⟩
    convert m i j
    zify [l.le]
    rw [key i j]
  · exact hd (by simpa [← l, e0] using e1)
  · refine hS' ⟨f (k - 1), f 0 - f 1, by omega, fun i j => ?_⟩
    convert m (k - 1 - i) (by omega)
    zify [l.le]
    rw [key _ (by omega), key (k - 1 - i) (by omega), (by omega : ((k - 1 - i : ℕ) : ℤ) = (k - 1 : ℕ) - i)]
    ring
