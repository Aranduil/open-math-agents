import OMAReductions.R_oeis_a274334_R1_H1_R1_H2_R1

-- Proof oeis-a274334.R1.H1.R1.H2.R1.H1:
-- Explicit witnesses (first, second, total, quotient, gap) for all 22 primes
-- p ∈ [73, 300] with p ≡ 2 (mod 3).
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_oeis_a274334_R1_H1_R1_H2_R1_H1

private def wits : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (83, 5, 7, 119, 4801, 41),
  (89, 5, 28, 116, 5887, 58),
  (101, 12, 13, 142, 7228, 54),
  (107, 19, 56, 152, 6859, 38),
  (113, 32, 32, 157, 8773, 59),
  (131, 6, 20, 165, 13575, 95),
  (137, 9, 9, 215, 11953, 23),
  (149, 29, 39, 201, 16041, 89),
  (167, 5, 42, 210, 21825, 120),
  (173, 19, 41, 263, 19399, 53),
  (179, 11, 78, 276, 19056, 4),
  (191, 14, 57, 294, 23061, 44),
  (197, 5, 78, 282, 25428, 86),
  (227, 3, 105, 347, 30373, 19),
  (233, 14, 73, 302, 40588, 154),
  (239, 7, 32, 314, 43372, 158),
  (251, 1, 35, 395, 39925, 35),
  (257, 4, 17, 404, 42004, 40),
  (263, 4, 95, 362, 47884, 142),
  (269, 6, 140, 399, 41907, 53),
  (281, 2, 18, 381, 58221, 171),
  (293, 5, 90, 438, 55764, 102)
]

private lemma wits_ok :
    wits.all (fun t =>
      0 < t.2.1 && 0 < t.2.2.1 && t.2.2.2.2.2 < t.2.2.2.1 &&
      t.2.2.2.1 ^ 2 + 3 * t.2.2.2.2.2 ^ 2 == 4 * t.2.2.2.2.1 &&
      t.1 ^ 3 == t.2.1 ^ 3 + t.2.2.1 ^ 3 + t.2.2.2.1 * t.2.2.2.2.1) = true := by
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

private lemma primes_covered :
    ((List.range 301).filter fun p => 73 ≤ p && p % 3 == 2 && isP p).all
      (fun p => wits.any fun t => t.1 == p) = true := by
  decide

end OMA.P_oeis_a274334_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a274334_R1_H1_R1_H2_R1.H1 := by
  intro p hle hp h73 h3 _
  have hmem : p ∈ (List.range 301).filter (fun p => 73 ≤ p && p % 3 == 2 && OMA.P_oeis_a274334_R1_H1_R1_H2_R1_H1.isP p) := by
    rw [List.mem_filter]
    refine ⟨List.mem_range.mpr (by omega), ?_⟩
    simp [h73, h3, OMA.P_oeis_a274334_R1_H1_R1_H2_R1_H1.isP_complete hp]
  have hcov := List.all_eq_true.mp OMA.P_oeis_a274334_R1_H1_R1_H2_R1_H1.primes_covered p hmem
  rw [List.any_eq_true] at hcov
  obtain ⟨⟨p', f, s, tot, q, g⟩, htw, hpeq⟩ := hcov
  simp only [beq_iff_eq] at hpeq
  subst hpeq
  have hok := List.all_eq_true.mp OMA.P_oeis_a274334_R1_H1_R1_H2_R1_H1.wits_ok (p', f, s, tot, q, g) htw
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  exact ⟨f, s, tot, q, g, hok.1.1.1.1, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2⟩
