import OMAReductions.R_OeisA261876_conjecture_1_R2_H2_R1

open OeisA261876

private def tbl : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(7, 2, 1, 1, 1, 6), (15, 2, 1, 1, 3, 6), (23, 2, 1, 3, 3, 18), (31, 2, 1, 1, 5, 6),
   (39, 6, 1, 1, 1, 14), (47, 6, 1, 1, 3, 14), (55, 2, 1, 1, 7, 6), (63, 6, 1, 1, 5, 14),
   (71, 1, 6, 3, 5, 78), (79, 5, 2, 1, 7, 18), (87, 2, 1, 1, 9, 6), (95, 3, 9, 2, 1, 108),
   (103, 7, 1, 2, 7, 24), (111, 5, 2, 1, 9, 18), (119, 6, 1, 1, 9, 14), (127, 2, 1, 1, 11, 6),
   (135, 7, 1, 2, 9, 24), (143, 3, 9, 2, 7, 108), (151, 5, 2, 1, 11, 18), (159, 6, 1, 1, 11, 14),
   (167, 1, 6, 3, 11, 78), (175, 2, 1, 1, 13, 6), (183, 13, 2, 1, 3, 42), (191, 10, 1, 3, 9, 42),
   (199, 5, 2, 1, 13, 18), (207, 6, 1, 1, 13, 14), (215, 3, 9, 2, 11, 108), (223, 13, 2, 1, 7, 42),
   (231, 2, 1, 1, 15, 6), (239, 2, 1, 3, 15, 18), (247, 11, 1, 2, 11, 36), (255, 5, 2, 1, 15, 18),
   (263, 6, 1, 1, 15, 14), (271, 1, 6, 3, 15, 78), (279, 7, 1, 2, 15, 24), (287, 13, 1, 6, 9, 84),
   (295, 2, 1, 1, 17, 6)]

private def checkAll : Bool :=
  (List.range 301).all fun n =>
    if n % 8 == 7 then
      tbl.any fun t =>
        let (m, x, y, z, w, s) := t
        m == n && x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 == n && 0 < z &&
          (5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z == s * s
    else true

private lemma checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_OeisA261876_conjecture_1_R2_H2_R1.H1 := by
  intro n hle _ h8 _ _
  have h := List.all_eq_true.mp checkAll_ok n (List.mem_range.mpr (by omega))
  simp only [h8, beq_self_eq_true, ↓reduceIte, List.any_eq_true] at h
  rcases h with ⟨⟨m, x, y, z, w, s⟩, _, hcond⟩
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨_, hsum⟩, hz⟩, hsq⟩
  exact ⟨x, y, z, w, hsum, hz, ⟨s, hsq⟩⟩
