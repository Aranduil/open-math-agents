import OMAReductions.R_oeis_a308376_R2_H1_R1

-- Proof oeis-a308376.R2.H1.R1.H1:
-- Explicit witnesses (k, m, s) with 1 ≤ k, m ≤ p - 1, k * m ≡ 1 [MOD p],
-- and k + m = s^2 for all 56 primes p ≤ 300 outside {2, 5, 7, 11, 43, 79}.
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_oeis_a308376_R2_H1_R1_H1

private def wits : List (ℕ × ℕ × ℕ × ℕ) := [
  (3, 2, 2, 2), (13, 2, 7, 3), (17, 3, 6, 3), (19, 3, 13, 4), (23, 17, 19, 6), (29, 16, 20, 6), (31, 7, 9, 4), (37, 10, 26, 6),
  (41, 12, 24, 6), (47, 4, 12, 4), (53, 28, 36, 8), (59, 6, 10, 4), (61, 19, 45, 8), (67, 2, 34, 6), (71, 22, 42, 8), (73, 5, 44, 7),
  (83, 4, 21, 5), (89, 12, 52, 8), (97, 11, 53, 8), (101, 7, 29, 6), (103, 18, 63, 9), (107, 19, 62, 9), (109, 8, 41, 7), (113, 6, 19, 5),
  (127, 4, 32, 6), (131, 45, 99, 12), (137, 3, 46, 7), (139, 11, 38, 7), (149, 8, 56, 8), (151, 58, 138, 14), (157, 2, 79, 9), (163, 11, 89, 10),
  (167, 43, 101, 12), (173, 37, 159, 14), (179, 4, 45, 7), (181, 17, 32, 7), (191, 28, 116, 12), (193, 5, 116, 11), (197, 27, 73, 10), (199, 7, 57, 8),
  (211, 3, 141, 12), (223, 8, 28, 6), (227, 10, 159, 13), (229, 69, 156, 15), (233, 3, 78, 9), (239, 4, 60, 8), (241, 14, 155, 13), (251, 38, 218, 16),
  (257, 6, 43, 7), (263, 30, 114, 12), (269, 12, 157, 13), (271, 48, 96, 12), (277, 49, 147, 14), (281, 27, 229, 16), (283, 2, 142, 12), (293, 7, 42, 7)
]

private lemma wits_ok :
    wits.all (fun t =>
      1 ≤ t.2.1 && t.2.1 ≤ t.1 - 1 && 1 ≤ t.2.2.1 && t.2.2.1 ≤ t.1 - 1 &&
      (t.2.1 * t.2.2.1) % t.1 == 1 % t.1 &&
      t.2.1 + t.2.2.1 == t.2.2.2 * t.2.2.2) = true := by
  decide

private def isP (n : ℕ) : Bool :=
  2 ≤ n && (List.range 18).all fun d => d < 2 || n ≤ d || n % d != 0

private lemma isP_complete {n : ℕ} (hp : n.Prime) : isP n = true := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hp.two_le, fun d _ => ?_⟩
  by_cases h2 : d < 2
  · exact Or.inl (Or.inl h2)
  · by_cases hle : n ≤ d
    · exact Or.inl (Or.inr hle)
    · right
      intro hmod
      have hdiv : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdiv with rfl | rfl <;> omega

private def isExcl (p : ℕ) : Bool :=
  p == 2 || p == 5 || p == 7 || p == 11 || p == 43 || p == 79

private def checkP (p : ℕ) : Bool :=
  !(isP p && !isExcl p) || wits.any fun t => t.1 == p

private lemma cov0 : (List.range 100).all (fun p => checkP p) = true := by decide
private lemma cov1 : (List.range 100).all (fun p => checkP (p + 100)) = true := by decide
private lemma cov2 : (List.range 101).all (fun p => checkP (p + 200)) = true := by decide

end OMA.P_oeis_a308376_R2_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a308376_R2_H1_R1.H1 := by
  intro p hle hp hexcl _
  have hpe : OMA.P_oeis_a308376_R2_H1_R1_H1.isExcl p = false := by
    simp only [OMA.P_oeis_a308376_R2_H1_R1_H1.isExcl, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hexcl
    exact ⟨⟨⟨⟨⟨hexcl.1, hexcl.2.1⟩, hexcl.2.2.1⟩, hexcl.2.2.2.1⟩, hexcl.2.2.2.2.1⟩, hexcl.2.2.2.2.2⟩
  have hchk : OMA.P_oeis_a308376_R2_H1_R1_H1.checkP p = true := by
    by_cases h1 : p < 100
    · exact List.all_eq_true.mp OMA.P_oeis_a308376_R2_H1_R1_H1.cov0 p (List.mem_range.mpr h1)
    · by_cases h2 : p < 200
      · have := List.all_eq_true.mp OMA.P_oeis_a308376_R2_H1_R1_H1.cov1 (p - 100) (List.mem_range.mpr (by omega))
        simpa [show p - 100 + 100 = p by omega] using this
      · have := List.all_eq_true.mp OMA.P_oeis_a308376_R2_H1_R1_H1.cov2 (p - 200) (List.mem_range.mpr (by omega))
        simpa [show p - 200 + 200 = p by omega] using this
  unfold OMA.P_oeis_a308376_R2_H1_R1_H1.checkP at hchk
  simp only [OMA.P_oeis_a308376_R2_H1_R1_H1.isP_complete hp, hpe, Bool.not_false, Bool.and_true,
    Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨p', k, m, s⟩, htw, hpeq⟩ := hchk
  dsimp at hpeq; subst hpeq
  have hok := List.all_eq_true.mp OMA.P_oeis_a308376_R2_H1_R1_H1.wits_ok (p', k, m, s) htw
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  exact ⟨k, m, hok.1.1.1.1.1, hok.1.1.1.1.2, hok.1.1.1.2, hok.1.1.2, hok.1.2, ⟨s, hok.2⟩⟩
