import OMAReductions.R_oeis_a375345_R3_H2_R1_H1_R1

private lemma a375345_check1_h1 :
    ∀ k ∈ Finset.Icc 1 150, (3 * k + 1) % 2 = 1 →
      ((List.range k).foldl (fun z i => z + Nat.gcd z (k - i)) (2 * k + 1)).Prime := by
  decide +kernel

private lemma a375345_check2_h1 :
    ∀ k ∈ Finset.Icc 1 150, (3 * k + 2) % 2 = 1 →
      ((List.range k).foldl (fun z i => z + Nat.gcd z (k - i)) (2 * k + 2)).Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a375345_R3_H2_R1_H1_R1.H1 := by
  intro k c hle hk hc hodd
  have hmod : (3 * k + c) % 2 = 1 := Nat.odd_iff.mp hodd
  rcases hc with rfl | rfl
  · exact a375345_check1_h1 k (Finset.mem_Icc.mpr ⟨hk, hle⟩) hmod
  · exact a375345_check2_h1 k (Finset.mem_Icc.mpr ⟨hk, hle⟩) hmod
