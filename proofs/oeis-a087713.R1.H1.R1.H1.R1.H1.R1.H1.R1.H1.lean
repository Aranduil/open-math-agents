import OMAReductions.R_oeis_a087713_R1_H1_R1_H1_R1_H1_R1_H1_R1

private lemma a087713_check_h1 :
    ∀ p ∈ Finset.Icc 4 150, p.Prime →
      ∀ q ∈ Finset.Icc 5 (p + 1), q ∣ p + 1 → q.Prime →
        ∃ r ∈ Finset.Icc q ((p + 1) / 2), r.Prime ∧
          ((2 * r - 1 ≤ p ∧ (2 * r - 1).Prime) ∨ (2 * r + 1 ≤ p ∧ (2 * r + 1).Prime)) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a087713_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro p q hle hp hq hq5 hdvd
  have hqle : q ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hdvd
  have hp4 : 4 ≤ p := by omega
  obtain ⟨r, hr, hrp, hcase⟩ :=
    a087713_check_h1 p (Finset.mem_Icc.mpr ⟨hp4, hle⟩) hp q (Finset.mem_Icc.mpr ⟨hq5, hqle⟩) hdvd hq
  have hqr : q ≤ r := (Finset.mem_Icc.mp hr).1
  rcases hcase with ⟨hsle, hsp⟩ | ⟨hsle, hsp⟩
  · exact ⟨r, 2 * r - 1, hrp, hqr, hsp, hsle, Or.inl (by omega)⟩
  · exact ⟨r, 2 * r + 1, hrp, hqr, hsp, hsle, Or.inr rfl⟩
