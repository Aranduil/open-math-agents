import OMAReductions.R_oeis_a264010_R1_H4_R1_H2_R1

-- Proof oeis-a264010.R1.H4.R1.H2.R1.H1:
-- Every n ∈ (307, 614] has an explicit triple (x, y, z) with PP y, PP z,
-- and x*(x+1) + y*(y+1)/2 + 3*(z*(z+1)/2) = n, verified in 6 chunks.
-- Agent: Antigravity
-- Model: Gemini

open OMA.S_oeis_a264010

private def ppSet : List ℕ := [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 19, 22, 23, 28, 29, 30, 31]

private lemma pp_of_mem {y : ℕ} (hy : y ∈ ppSet) : PP y := by
  unfold PP
  have : ∀ w ∈ ppSet, w.Prime ∨ (w + 1).Prime := by
    intro w hw
    simp only [ppSet, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (by decide : Nat.Prime 2)
    · exact Or.inl (by decide : Nat.Prime 2)
    · exact Or.inl (by decide : Nat.Prime 3)
    · exact Or.inr (by decide : Nat.Prime 5)
    · exact Or.inl (by decide : Nat.Prime 5)
    · exact Or.inr (by decide : Nat.Prime 7)
    · exact Or.inl (by decide : Nat.Prime 7)
    · exact Or.inr (by decide : Nat.Prime 11)
    · exact Or.inl (by decide : Nat.Prime 11)
    · exact Or.inr (by decide : Nat.Prime 13)
    · exact Or.inl (by decide : Nat.Prime 13)
    · exact Or.inr (by decide : Nat.Prime 17)
    · exact Or.inl (by decide : Nat.Prime 17)
    · exact Or.inr (by decide : Nat.Prime 19)
    · exact Or.inl (by decide : Nat.Prime 19)
    · exact Or.inr (by decide : Nat.Prime 23)
    · exact Or.inl (by decide : Nat.Prime 23)
    · exact Or.inr (by decide : Nat.Prime 29)
    · exact Or.inl (by decide : Nat.Prime 29)
    · exact Or.inr (by decide : Nat.Prime 31)
    · exact Or.inl (by decide : Nat.Prime 31)
  exact this y hy

private def checkEntry (n x y z : ℕ) : Bool :=
  decide (y ∈ ppSet ∧ z ∈ ppSet ∧ x * (x + 1) + y * (y + 1) / 2 + 3 * (z * (z + 1) / 2) = n)

private def checkChunk : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, 0 => true
  | (n, x, y, z) :: rest, lo, c + 1 => decide (n = lo) && checkEntry n x y z && checkChunk rest (lo + 1) c
  | _, _, _ => false

private lemma exists_of_checkChunk (l : List (ℕ × ℕ × ℕ × ℕ)) (lo len : ℕ)
    (hc : checkChunk l lo len = true) (n : ℕ) (hlo : lo ≤ n) (hhi : n < lo + len) :
    ∃ x y z : ℕ, PP y ∧ PP z ∧ x * (x + 1) + y * (y + 1) / 2 + 3 * (z * (z + 1) / 2) = n := by
  induction l generalizing lo len with
  | nil => cases len with | zero => omega | succ _ => simp [checkChunk] at hc
  | cons hd rest ih =>
    cases len with
    | zero => simp [checkChunk] at hc
    | succ c =>
      obtain ⟨n', x, y, z⟩ := hd
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hw⟩, hrest⟩ := hc
      by_cases heq : n = n'
      · rw [heq]; unfold checkEntry at hw; simp only [decide_eq_true_eq] at hw
        exact ⟨x, y, z, pp_of_mem hw.1, pp_of_mem hw.2.1, hw.2.2⟩
      · exact ih (n' + 1) c hrest (by omega) (by omega)

private def tbl0 : List (ℕ × ℕ × ℕ × ℕ) := [(308,1,23,4), (309,4,13,11), (310,3,22,5), (311,7,18,7), (312,0,12,12), (313,3,16,10), (314,1,12,12), (315,5,23,2), (316,0,22,6), (317,16,5,4), (318,0,17,10), (319,5,13,11), (320,1,17,10), (321,0,23,5), (322,2,22,6), (323,1,23,5), (324,2,17,10), (325,0,13,12), (326,4,23,4), (327,1,13,12), (328,0,10,13), (329,10,6,11), (330,1,10,13), (331,2,13,12), (332,4,12,12), (333,3,23,5), (334,0,16,11), (335,7,23,1), (336,0,18,10), (337,0,22,7), (338,1,18,10), (339,0,23,6), (340,2,16,11), (341,1,23,6), (342,2,18,10), (343,2,22,7), (344,7,5,13), (345,2,23,6), (346,3,16,11), (347,10,17,7), (348,3,18,10), (349,3,22,7), (350,7,23,3), (351,0,17,11), (352,9,22,2), (353,1,17,11), (354,4,16,11), (355,0,19,10), (356,4,18,10), (357,1,19,10), (358,5,10,13), (359,4,23,6)]
private def tbl1 : List (ℕ × ℕ × ℕ × ℕ) := [(360,0,23,7), (361,2,19,10), (362,1,23,7), (363,3,17,11), (364,0,13,13), (365,10,18,7), (366,1,13,13), (367,3,19,10), (368,7,12,12), (369,0,18,11), (370,0,16,12), (371,1,18,11), (372,1,16,12), (373,8,16,10), (374,7,17,10), (375,2,18,11), (376,2,16,12), (377,7,23,5), (378,6,18,10), (379,6,22,7), (380,4,23,7), (381,3,18,11), (382,3,16,12), (383,13,18,4), (384,4,13,13), (385,5,19,10), (386,10,12,11), (387,0,17,12), (388,0,19,11), (389,1,17,12), (390,1,19,11), (391,9,16,10), (392,7,18,10), (393,2,17,12), (394,2,19,11), (395,7,23,6), (396,9,23,4), (397,6,19,10), (398,10,5,13), (399,3,17,12), (400,3,19,11), (401,13,6,11), (402,6,23,7), (403,11,22,3), (404,10,23,3), (405,0,18,12), (406,6,13,13), (407,1,18,12), (408,4,19,11), (409,0,28,1), (410,10,11,12), (411,0,2,16)]
private def tbl2 : List (ℕ × ℕ × ℕ × ℕ) := [(412,6,16,12), (413,1,2,16), (414,0,3,16), (415,0,28,2), (416,1,3,16), (417,1,28,2), (418,0,22,10), (419,13,17,7), (420,1,22,10), (421,2,28,2), (422,10,12,12), (423,0,5,16), (424,0,28,3), (425,1,5,16), (426,0,17,13), (427,3,28,2), (428,1,17,13), (429,0,6,16), (430,2,28,3), (431,1,6,16), (432,2,17,13), (433,11,16,10), (434,4,3,16), (435,2,6,16), (436,0,28,4), (437,13,18,7), (438,0,29,1), (439,5,28,1), (440,1,29,1), (441,0,23,10), (442,2,28,4), (443,1,23,10), (444,0,29,2), (445,5,28,2), (446,1,29,2), (447,2,23,10), (448,3,28,4), (449,4,6,16), (450,2,29,2), (451,0,28,5), (452,16,18,2), (453,0,29,3), (454,5,28,3), (455,1,29,3), (456,3,29,2), (457,2,28,5), (458,4,29,1), (459,2,29,3), (460,0,1,17), (461,4,23,10), (462,0,2,17), (463,0,19,13)]
private def tbl3 : List (ℕ × ℕ × ℕ × ℕ) := [(464,1,2,17), (465,0,29,4), (466,2,1,17), (467,1,29,4), (468,0,30,1), (469,0,28,6), (470,1,30,1), (471,1,28,6), (472,3,1,17), (473,4,29,3), (474,0,30,2), (475,2,28,6), (476,1,30,2), (477,3,29,4), (478,6,28,4), (479,7,5,16), (480,0,29,5), (481,3,28,6), (482,1,29,5), (483,0,30,3), (484,12,10,13), (485,1,30,3), (486,0,12,16), (487,0,22,12), (488,1,12,16), (489,1,22,12), (490,0,28,7), (491,16,6,11), (492,1,28,7), (493,2,22,12), (494,4,30,2), (495,0,30,4), (496,2,28,7), (497,1,30,4), (498,0,29,6), (499,0,31,1), (500,1,29,6), (501,1,31,1), (502,3,28,7), (503,4,30,3), (504,2,29,6), (505,0,31,2), (506,4,12,16), (507,1,31,2), (508,8,28,4), (509,7,29,3), (510,0,30,5), (511,2,31,2), (512,1,30,5), (513,5,30,3), (514,0,31,3), (515,4,30,4)]
private def tbl4 : List (ℕ × ℕ × ℕ × ℕ) := [(516,0,2,18), (517,3,31,2), (518,1,2,18), (519,0,29,7), (520,2,31,3), (521,1,29,7), (522,2,2,18), (523,0,4,18), (524,7,30,1), (525,0,11,17), (526,0,31,4), (527,1,11,17), (528,0,30,6), (529,2,4,18), (530,1,30,6), (531,2,11,17), (532,2,31,4), (533,10,5,16), (534,0,6,18), (535,3,4,18), (536,1,6,18), (537,0,12,17), (538,3,31,4), (539,1,12,17), (540,2,6,18), (541,0,31,5), (542,7,12,16), (543,1,31,5), (544,0,16,16), (545,4,11,17), (546,1,16,16), (547,2,31,5), (548,4,30,6), (549,0,30,7), (550,0,13,17), (551,1,30,7), (552,1,13,17), (553,3,31,5), (554,4,6,18), (555,2,30,7), (556,2,13,17), (557,4,12,17), (558,5,30,6), (559,0,31,6), (560,16,5,13), (561,0,17,16), (562,3,13,17), (563,1,17,16), (564,4,16,16), (565,2,31,6), (566,7,30,5), (567,2,17,16)]
private def tbl5 : List (ℕ × ℕ × ℕ × ℕ) := [(568,0,10,18), (569,4,30,7), (570,1,10,18), (571,0,28,10), (572,7,2,18), (573,0,2,19), (574,2,10,18), (575,1,2,19), (576,0,3,19), (577,2,28,10), (578,1,3,19), (579,0,18,16), (580,0,31,7), (581,1,18,16), (582,1,31,7), (583,3,28,10), (584,7,30,6), (585,0,5,19), (586,2,31,7), (587,1,5,19), (588,3,3,19), (589,5,31,6), (590,7,6,18), (591,0,12,18), (592,3,31,7), (593,1,12,18), (594,11,2,17), (595,0,16,17), (596,4,3,19), (597,1,16,17), (598,0,19,16), (599,4,18,16), (600,0,29,10), (601,2,16,17), (602,1,29,10), (603,3,12,18), (604,0,28,11), (605,4,5,19), (606,1,28,11), (607,3,16,17), (608,10,29,6), (609,5,18,16), (610,2,28,11), (611,4,12,18), (612,0,17,17), (613,6,28,10), (614,1,17,17)]
private lemma chk0 : checkChunk tbl0 308 52 = true := by decide
private lemma chk1 : checkChunk tbl1 360 52 = true := by decide
private lemma chk2 : checkChunk tbl2 412 52 = true := by decide
private lemma chk3 : checkChunk tbl3 464 52 = true := by decide
private lemma chk4 : checkChunk tbl4 516 52 = true := by decide
private lemma chk5 : checkChunk tbl5 568 47 = true := by decide

theorem OMA.solution :
    OMA.R_oeis_a264010_R1_H4_R1_H2_R1.H1 := by
  intro n hlo hhi
  if h_0 : n ≤ 359 then
    exact exists_of_checkChunk tbl0 308 52 chk0 n (by omega) (by omega)
  else
  if h_1 : n ≤ 411 then
    exact exists_of_checkChunk tbl1 360 52 chk1 n (by omega) (by omega)
  else
  if h_2 : n ≤ 463 then
    exact exists_of_checkChunk tbl2 412 52 chk2 n (by omega) (by omega)
  else
  if h_3 : n ≤ 515 then
    exact exists_of_checkChunk tbl3 464 52 chk3 n (by omega) (by omega)
  else
  if h_4 : n ≤ 567 then
    exact exists_of_checkChunk tbl4 516 52 chk4 n (by omega) (by omega)
  else
  exact exists_of_checkChunk tbl5 568 47 chk5 n (by omega) (by omega)
