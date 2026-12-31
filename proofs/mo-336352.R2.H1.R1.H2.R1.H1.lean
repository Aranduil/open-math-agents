import OMAReductions.R_mo_336352_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336352_R2_H1_R1_H2_R1_H1

private def cover : List (ℕ × ℕ) :=
  [(1, 2), (1, 5), (2, 19), (4, 26), (1, 17), (3, 19), (1, 29), (4, 116), (3, 217),
   (4, 41), (1, 89), (2, 89), (5, 109), (3, 129), (12, 129), (19, 131), (3, 349),
   (97, 677), (17, 787), (52, 2846), (18, 6017)]

private def checkPair (n : ℕ) (w : ℕ × ℕ) : Bool :=
  0 < w.1 && 0 < w.2 && (n * n + w.1) % w.2 == 0 && (w.2 + w.1) % (4 * w.1 - 1) == 0

private def checkRange : Bool :=
  (List.range 100).all fun i =>
    let n := 3 * (101 + i)
    cover.any (checkPair n)

private theorem checkRange_eq_true : checkRange = true := by
  decide +kernel

theorem covered (i : ℕ) (hi : i < 100) :
    ∃ w ∈ cover, 0 < w.1 ∧ 0 < w.2 ∧
      w.2 ∣ (3 * (101 + i)) ^ 2 + w.1 ∧ 4 * w.1 - 1 ∣ w.2 + w.1 := by
  have h1 := List.all_eq_true.mp checkRange_eq_true i (List.mem_range.mpr hi)
  obtain ⟨w, hw, hpair⟩ := List.any_eq_true.mp h1
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpair
  rcases hpair with ⟨⟨⟨hb, hd⟩, hdiv⟩, hmod⟩
  refine ⟨w, hw, hb, hd, ?_, ?_⟩
  · rw [sq]
    exact Nat.dvd_of_mod_eq_zero hdiv
  · exact Nat.dvd_of_mod_eq_zero hmod

end OMA.P_mo_336352_R2_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_336352_R2_H1_R1_H2_R1.H1 := by
  rintro n hlo hhi ⟨k, rfl⟩ h
  have hkhi : k - 101 < 100 := by omega
  have hkeq : 3 * (101 + (k - 101)) = 3 * k := by omega
  obtain ⟨⟨b, d⟩, _, hb, hd, hdiv, hmod⟩ :=
    OMA.P_mo_336352_R2_H1_R1_H2_R1_H1.covered (k - 101) hkhi
  rw [hkeq] at hdiv
  exact ⟨b, d, hb, hd, fun hp => h b d hb hp hdiv hmod, hdiv, hmod⟩
