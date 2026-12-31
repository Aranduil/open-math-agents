import OMAReductions.R_oeis_a157996_R1_H2_R1

-- Proof oeis-a157996.R1.H2.R1.H1:
-- For even q = 1 + p₁ + p₂ (p₁ + 2 < p₂), necessarily p₁ = 2 and p₂ ≥ 5, so r = 3
-- lies strictly between p₁ and p₂. For odd q ≤ 300, q ≥ 11 and q ≠ 13; an explicit
-- verified witness table supplies primes (a, b, r) with a + 2 < b, a < r < b, and
-- q = 1 + a + b for every odd q ∈ [11, 299] \ {13}.
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_oeis_a157996_R1_H2_R1_H1

private def isP (n : ℕ) : Bool :=
  2 ≤ n && (List.range 18).all fun d => d < 2 || n ≤ d || n % d != 0

private lemma isP_sound {n : ℕ} (hn : n ≤ 300) (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨h2, hall⟩
  by_contra hnp
  have hm := Nat.minFac_prime (by omega : n ≠ 1)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hlt18 : n.minFac < 18 := by nlinarith
  have hm2 : 2 ≤ n.minFac := hm.two_le
  have hmlt : n.minFac < n := by nlinarith
  have hmdvd : n.minFac ∣ n := Nat.minFac_dvd n
  rcases hall n.minFac hlt18 with (hbad | hbad) | hne
  · omega
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hmdvd)

private def wits : List (ℕ × ℕ × ℕ × ℕ) := [
  (11, 3, 7, 5), (15, 3, 11, 5), (17, 3, 13, 5), (19, 5, 13, 7),
  (21, 3, 17, 5), (23, 3, 19, 5), (25, 5, 19, 7), (27, 3, 23, 5),
  (29, 5, 23, 7), (31, 7, 23, 11), (33, 3, 29, 5), (35, 3, 31, 5),
  (37, 5, 31, 7), (39, 7, 31, 11), (41, 3, 37, 5), (43, 5, 37, 7),
  (45, 3, 41, 5), (47, 3, 43, 5), (49, 5, 43, 7), (51, 3, 47, 5),
  (53, 5, 47, 7), (55, 7, 47, 11), (57, 3, 53, 5), (59, 5, 53, 7),
  (61, 7, 53, 11), (63, 3, 59, 5), (65, 3, 61, 5), (67, 5, 61, 7),
  (69, 7, 61, 11), (71, 3, 67, 5), (73, 5, 67, 7), (75, 3, 71, 5),
  (77, 3, 73, 5), (79, 5, 73, 7), (81, 7, 73, 11), (83, 3, 79, 5),
  (85, 5, 79, 7), (87, 3, 83, 5), (89, 5, 83, 7), (91, 7, 83, 11),
  (93, 3, 89, 5), (95, 5, 89, 7), (97, 7, 89, 11), (99, 19, 79, 23),
  (101, 3, 97, 5), (103, 5, 97, 7), (105, 3, 101, 5), (107, 3, 103, 5),
  (109, 5, 103, 7), (111, 3, 107, 5), (113, 3, 109, 5), (115, 5, 109, 7),
  (117, 3, 113, 5), (119, 5, 113, 7), (121, 7, 113, 11), (123, 13, 109, 17),
  (125, 11, 113, 13), (127, 13, 113, 17), (129, 19, 109, 23), (131, 3, 127, 5),
  (133, 5, 127, 7), (135, 3, 131, 5), (137, 5, 131, 7), (139, 7, 131, 11),
  (141, 3, 137, 5), (143, 3, 139, 5), (145, 5, 139, 7), (147, 7, 139, 11),
  (149, 11, 137, 13), (151, 11, 139, 13), (153, 3, 149, 5), (155, 3, 151, 5),
  (157, 5, 151, 7), (159, 7, 151, 11), (161, 3, 157, 5), (163, 5, 157, 7),
  (165, 7, 157, 11), (167, 3, 163, 5), (169, 5, 163, 7), (171, 3, 167, 5),
  (173, 5, 167, 7), (175, 7, 167, 11), (177, 3, 173, 5), (179, 5, 173, 7),
  (181, 7, 173, 11), (183, 3, 179, 5), (185, 3, 181, 5), (187, 5, 181, 7),
  (189, 7, 181, 11), (191, 11, 179, 13), (193, 11, 181, 13), (195, 3, 191, 5),
  (197, 3, 193, 5), (199, 5, 193, 7), (201, 3, 197, 5), (203, 3, 199, 5),
  (205, 5, 199, 7), (207, 7, 199, 11), (209, 11, 197, 13), (211, 11, 199, 13),
  (213, 13, 199, 17), (215, 3, 211, 5), (217, 5, 211, 7), (219, 7, 211, 11),
  (221, 23, 197, 29), (223, 11, 211, 13), (225, 13, 211, 17), (227, 3, 223, 5),
  (229, 5, 223, 7), (231, 3, 227, 5), (233, 3, 229, 5), (235, 5, 229, 7),
  (237, 3, 233, 5), (239, 5, 233, 7), (241, 7, 233, 11), (243, 3, 239, 5),
  (245, 3, 241, 5), (247, 5, 241, 7), (249, 7, 241, 11), (251, 11, 239, 13),
  (253, 11, 241, 13), (255, 3, 251, 5), (257, 5, 251, 7), (259, 7, 251, 11),
  (261, 3, 257, 5), (263, 5, 257, 7), (265, 7, 257, 11), (267, 3, 263, 5),
  (269, 5, 263, 7), (271, 7, 263, 11), (273, 3, 269, 5), (275, 3, 271, 5),
  (277, 5, 271, 7), (279, 7, 271, 11), (281, 3, 277, 5), (283, 5, 277, 7),
  (285, 3, 281, 5), (287, 3, 283, 5), (289, 5, 283, 7), (291, 7, 283, 11),
  (293, 11, 281, 13), (295, 11, 283, 13), (297, 3, 293, 5), (299, 5, 293, 7)
]

private lemma wits_ok :
    wits.all (fun t => isP t.2.1 && isP t.2.2.1 && isP t.2.2.2 &&
      (t.2.1 + 2 < t.2.2.1) && (t.2.1 < t.2.2.2) && (t.2.2.2 < t.2.2.1) &&
      (t.1 == 1 + t.2.1 + t.2.2.1) && (t.2.1 ≤ 300) && (t.2.2.1 ≤ 300) && (t.2.2.2 ≤ 300)) = true := by
  decide

private def isCovered : List ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [], _ => true
  | q :: qs, (q', _, _, _) :: ts => (q == q') && isCovered qs ts
  | _, [] => false

private lemma odd_covered_eq :
    isCovered (((List.range 150).filter (fun k => 5 ≤ k && k ≠ 6)).map (fun k => 2 * k + 1)) wits = true := by
  decide

private lemma mem_wits_of_isCovered : ∀ (qs : List ℕ) (ts : List (ℕ × ℕ × ℕ × ℕ)),
    isCovered qs ts = true → ∀ q ∈ qs, ∃ t ∈ ts, t.1 = q
  | [], _, _, _, h => by cases h
  | q :: qs, [], h, _, _ => by simp [isCovered] at h
  | q :: qs, t :: ts, h, x, hx => by
    simp only [isCovered, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact ⟨t, List.mem_cons_self .., h.1.symm⟩
    · obtain ⟨t', ht', heq⟩ := mem_wits_of_isCovered qs ts h.2 x hxs
      exact ⟨t', List.mem_cons_of_mem _ ht', heq⟩

end OMA.P_oeis_a157996_R1_H2_R1_H1

open OMA.P_oeis_a157996_R1_H2_R1_H1
theorem OMA.solution : OMA.R_oeis_a157996_R1_H2_R1.H1 := by
  intro q hq ⟨p1, p2, hp1, hp2, hgap, hqeq⟩
  by_cases hev : q % 2 = 0
  · -- One of p1, p2 must be 2; since p1 + 2 < p2, p1 = 2 and p2 ≥ 5, so r = 3 works!
    have hp1_eq : p1 = 2 := by
      rcases hp1.eq_two_or_odd with h | h
      · exact h
      · rcases hp2.eq_two_or_odd with h2 | h2
        · omega
        · omega
    exact ⟨p1, p2, hp1, hp2, hgap, ⟨3, by norm_num, by omega, by omega⟩, hqeq⟩
  · -- q is odd, q ≥ 11, q ≠ 13, q ≤ 299.
    have hp1_odd : p1 % 2 = 1 := by
      rcases hp1.eq_two_or_odd with h | h
      · rcases hp2.eq_two_or_odd with h2 | h2 <;> omega
      · exact h
    have hp2_odd : p2 % 2 = 1 := by
      rcases hp2.eq_two_or_odd with h | h <;> omega
    have hge11 : 11 ≤ q := by
      have h3 : 3 ≤ p1 := by have := hp1.two_le; omega
      omega
    have hne13 : q ≠ 13 := by
      intro h13
      have h3 : 3 ≤ p1 := by have := hp1.two_le; omega
      have hle4 : p1 ≤ 4 := by omega
      interval_cases p1
      · have hp2_eq : p2 = 9 := by omega
        subst hp2_eq; norm_num at hp2
      · omega
    let k := q / 2
    have hk_eq : q = 2 * k + 1 := by omega
    have hk_mem : q ∈ ((List.range 150).filter (fun k => 5 ≤ k && k ≠ 6)).map (fun k => 2 * k + 1) := by
      refine List.mem_map.mpr ⟨k, ?_, hk_eq.symm⟩
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, ne_eq]
      omega
    obtain ⟨t, ht_mem, ht_eq⟩ := mem_wits_of_isCovered _ _ odd_covered_eq q hk_mem
    have hok := List.all_eq_true.mp wits_ok t ht_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hr⟩, hgb⟩, har⟩, hrb⟩, hq1⟩, ha_le⟩, hb_le⟩, hr_le⟩
    exact ⟨t.2.1, t.2.2.1, isP_sound ha_le ha, isP_sound hb_le hb, hgb,
      ⟨t.2.2.2, isP_sound hr_le hr, har, hrb⟩, ht_eq.symm.trans hq1⟩
