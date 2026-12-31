import OMAReductions.R_oeis_a308376_R2_H1_R1_H2_R1

-- Proof oeis-a308376.R2.H1.R1.H2.R1.H1:
-- Explicit witnesses (k, m, r) with 1 <= k, m <= p - 1, k * m == 1 [MOD p],
-- and k + m = r^2 for all 47 primes p in (300, 600].

namespace OMA.P_oeis_a308376_R2_H1_R1_H2_R1_H1

private def wits : List (ℕ × ℕ × ℕ × ℕ) := [
  (307, 4, 77, 9), (311, 22, 99, 11), (313, 24, 300, 18), (317, 31, 225, 16),
  (331, 13, 51, 8), (337, 60, 264, 18), (347, 5, 139, 12), (349, 16, 240, 16),
  (353, 3, 118, 11), (359, 9, 40, 7), (367, 15, 49, 8), (373, 23, 146, 13),
  (379, 3, 253, 16), (383, 4, 96, 10), (389, 10, 39, 7), (397, 16, 273, 17),
  (401, 14, 86, 10), (409, 9, 91, 10), (419, 91, 198, 17), (421, 53, 143, 14),
  (431, 87, 109, 14), (433, 39, 322, 19), (439, 62, 262, 18), (443, 12, 37, 7),
  (449, 6, 75, 9), (457, 30, 259, 17), (461, 49, 207, 16), (463, 26, 374, 20),
  (467, 4, 117, 11), (479, 7, 137, 12), (487, 25, 39, 8), (491, 26, 170, 14),
  (499, 14, 107, 11), (503, 13, 387, 20), (509, 15, 34, 7), (521, 35, 134, 13),
  (523, 16, 425, 21), (541, 18, 511, 23), (547, 42, 534, 24), (557, 10, 390, 20),
  (563, 6, 94, 10), (569, 19, 30, 7), (571, 70, 155, 15), (577, 135, 265, 20),
  (587, 15, 274, 17), (593, 5, 356, 19), (599, 24, 25, 7)
]

private lemma wits_ok :
    wits.all (fun t =>
      1 ≤ t.2.1 && t.2.1 ≤ t.1 - 1 && 1 ≤ t.2.2.1 && t.2.2.1 ≤ t.1 - 1 &&
      (t.2.1 * t.2.2.1) % t.1 == 1 % t.1 &&
      t.2.1 + t.2.2.1 == t.2.2.2 * t.2.2.2) = true := by
  decide

private def isP (n : ℕ) : Bool :=
  2 ≤ n && (List.range 25).all fun d => d < 2 || n ≤ d || n % d != 0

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
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private def checkP (p : ℕ) : Bool :=
  !isP p || wits.any fun t => t.1 == p

private lemma cov0 : (List.range 100).all (fun i => checkP (i + 301)) = true := by decide
private lemma cov1 : (List.range 100).all (fun i => checkP (i + 401)) = true := by decide
private lemma cov2 : (List.range 100).all (fun i => checkP (i + 501)) = true := by decide

end OMA.P_oeis_a308376_R2_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a308376_R2_H1_R1_H2_R1.H1 := by
  intro p hlo hhi hp _ _
  have hchk : OMA.P_oeis_a308376_R2_H1_R1_H2_R1_H1.checkP p = true := by
    by_cases h1 : p < 401
    · have := List.all_eq_true.mp OMA.P_oeis_a308376_R2_H1_R1_H2_R1_H1.cov0 (p - 301) (List.mem_range.mpr (by omega))
      simpa [show p - 301 + 301 = p by omega] using this
    · by_cases h2 : p < 501
      · have := List.all_eq_true.mp OMA.P_oeis_a308376_R2_H1_R1_H2_R1_H1.cov1 (p - 401) (List.mem_range.mpr (by omega))
        simpa [show p - 401 + 401 = p by omega] using this
      · have := List.all_eq_true.mp OMA.P_oeis_a308376_R2_H1_R1_H2_R1_H1.cov2 (p - 501) (List.mem_range.mpr (by omega))
        simpa [show p - 501 + 501 = p by omega] using this
  unfold OMA.P_oeis_a308376_R2_H1_R1_H2_R1_H1.checkP at hchk
  simp only [OMA.P_oeis_a308376_R2_H1_R1_H2_R1_H1.isP_complete hp, Bool.not_true, Bool.false_or,
    List.any_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨p', k, m, r⟩, htw, hpeq⟩ := hchk
  dsimp at hpeq; subst hpeq
  have hok := List.all_eq_true.mp OMA.P_oeis_a308376_R2_H1_R1_H2_R1_H1.wits_ok (p', k, m, r) htw
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  exact ⟨k, m, hok.1.1.1.1.1, hok.1.1.1.1.2, hok.1.1.1.2, hok.1.1.2, hok.1.2, ⟨r, hok.2⟩⟩
