import OMAReductions.R_oeis_a274334_R1_H1_R1_H1_R1

-- Proof oeis-a274334.R1.H1.R1.H1.R1.H1:
-- Explicit witnesses (first, second, total, quotient, gap) for all 19 primes
-- p ∈ (73, 300] with p ≡ 1 (mod 3); p = 73 is excluded by (left, right) = (1, 0).
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_oeis_a274334_R1_H1_R1_H1_R1_H1

private def wits : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (79, 7, 25, 119, 4009, 25),
  (97, 1, 20, 136, 6652, 52),
  (103, 5, 19, 163, 6661, 5),
  (109, 14, 16, 163, 7903, 41),
  (127, 3, 79, 183, 8499, 13),
  (139, 7, 63, 213, 11433, 11),
  (151, 1, 31, 239, 14281, 1),
  (157, 6, 21, 196, 19696, 116),
  (163, 1, 1, 215, 20143, 107),
  (181, 7, 56, 262, 21961, 80),
  (193, 1, 31, 305, 23473, 17),
  (199, 7, 74, 298, 25084, 62),
  (211, 4, 6, 261, 35991, 159),
  (223, 7, 42, 264, 41724, 180),
  (229, 3, 37, 363, 32943, 1),
  (241, 1, 112, 368, 34219, 22),
  (271, 4, 97, 398, 47713, 104),
  (277, 16, 21, 336, 63216, 216),
  (283, 4, 91, 416, 52672, 112)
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
    ((List.range 301).filter fun p => 74 ≤ p && p % 3 == 1 && isP p).all
      (fun p => wits.any fun t => t.1 == p) = true := by
  decide

end OMA.P_oeis_a274334_R1_H1_R1_H1_R1_H1

open OMA.P_oeis_a274334_R1_H1_R1_H1_R1_H1
theorem OMA.solution : OMA.R_oeis_a274334_R1_H1_R1_H1_R1.H1 := by
  intro p hle hp hge hmod hnot
  by_cases h73 : p = 73
  · subst h73
    exact absurd (by norm_num : 73 = 73 * 1 ^ 2 + 730 * 1 * 0 + 1831 * 0 ^ 2) (hnot 1 0 (by norm_num))
  · have hm : p ∈ (List.range 301).filter fun p => 74 ≤ p && p % 3 == 1 && isP p := by
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨by omega, ⟨by omega, hmod⟩, isP_complete hp⟩
    have hc := List.all_eq_true.mp primes_covered p hm
    obtain ⟨t, ht_mem, ht_p⟩ := List.any_eq_true.mp hc
    have hteq : t.1 = p := beq_iff_eq.mp ht_p
    have hok := List.all_eq_true.mp wits_ok t ht_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2, h1, h2, h3, h4, hteq ▸ h5⟩
