import OMAReductions.R_oeis_a233547_R1_H3_R1_H2_R1

-- Step oeis-a233547.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a233547.R1.H3.R1.H2.R1
-- Credit: @damred


-- A structurally recursive prefix of the usual least-factor computation.
private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, d => Nat.minFacAux n d
  | t+1, d => if n < d*d then n else if d ∣ n then d else trial n t (d+2)

private theorem trial_eq (n t d : ℕ) : trial n t d = Nat.minFacAux n d := by
  induction t generalizing d with
  | zero => rfl
  | succ t ih =>
    rw [trial, Nat.minFacAux, ih]

private def least (n : ℕ) := if 2 ∣ n then 2 else trial n 2000 3

private theorem least_eq (n : ℕ) : least n = n.minFac := by
  rw [least, Nat.minFac, trial_eq]

private def phiCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => phiCount n k + if n.gcd k == 1 then 1 else 0

private theorem phi_spec (n k : ℕ) : phiCount n k =
    ((Finset.range k).filter (fun j => n.Coprime j)).card := by
  induction k with
  | zero => simp [phiCount]
  | succ k ih =>
    rw [phiCount, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : n.Coprime k
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
      simp [show n.gcd k = 1 from h]
    · rw [if_neg h]
      simp [show n.gcd k ≠ 1 from h]

private def test (x : ℕ) := decide (2 ≤ x) && least x == x

private theorem sound (x : ℕ) (h : test x = true) : x.Prime := by
  simpa only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    least_eq, Nat.prime_def_minFac] using h

private def checkPair (t : ℕ × ℕ) : Bool :=
  let q := phiCount t.2 t.2 * phiCount (t.1 - t.2) (t.1 - t.2) - 1
  decide (0 < t.2) && decide (t.2 < t.1) && test q && test (2*q+1)

private def pairs : List (ℕ × ℕ) :=
  [(306, 1), (307, 2), (308, 7), (309, 3), (310, 4), (311, 3),
   (312, 4), (313, 3), (314, 4), (315, 3), (316, 4), (317, 7),
   (318, 6), (319, 9), (320, 11), (321, 13), (322, 14), (323, 1),
   (324, 2), (325, 11), (326, 1), (327, 2), (328, 18), (329, 5),
   (330, 3), (331, 4), (332, 7), (333, 6), (334, 3), (335, 4),
   (336, 3), (337, 4), (338, 19), (339, 3), (340, 4), (341, 12),
   (342, 6), (343, 18), (344, 1), (345, 2), (346, 27), (347, 5),
   (348, 11), (349, 11), (350, 8), (351, 43), (352, 10), (353, 3),
   (354, 3), (355, 4), (356, 6), (357, 6), (358, 1), (359, 2),
   (360, 14), (361, 20), (362, 60), (363, 1), (364, 2), (365, 3),
   (366, 4), (367, 5), (368, 6), (369, 3), (370, 1), (371, 2),
   (372, 6), (373, 7), (374, 12), (375, 3), (376, 3), (377, 4),
   (378, 6), (379, 6), (380, 11), (381, 9), (382, 1), (383, 2),
   (384, 5), (385, 9), (386, 1), (387, 1), (388, 1), (389, 1),
   (390, 2), (391, 11), (392, 7), (393, 3), (394, 4), (395, 14),
   (396, 6), (397, 25), (398, 26), (399, 3), (400, 4), (401, 14),
   (402, 3), (403, 1), (404, 1), (405, 2), (406, 3), (407, 4),
   (408, 1), (409, 2), (410, 3), (411, 4), (412, 5), (413, 6),
   (414, 16), (415, 1), (416, 2), (417, 1), (418, 2), (419, 1),
   (420, 2), (421, 3), (422, 1), (423, 2), (424, 4), (425, 3),
   (426, 4), (427, 10), (428, 1), (429, 2), (430, 1), (431, 2),
   (432, 5), (433, 6), (434, 1), (435, 1), (436, 2), (437, 3),
   (438, 4), (439, 3), (440, 4), (441, 13), (442, 1), (443, 1),
   (444, 2), (445, 8), (446, 12), (447, 10), (448, 7), (449, 1),
   (450, 2), (451, 22), (452, 6), (453, 3), (454, 4), (455, 11),
   (456, 6), (457, 7), (458, 7), (459, 9), (460, 3), (461, 4),
   (462, 21), (463, 5), (464, 14), (465, 3), (466, 1), (467, 2),
   (468, 6), (469, 7), (470, 12), (471, 9), (472, 7), (473, 20),
   (474, 1), (475, 2), (476, 1), (477, 1), (478, 2), (479, 4),
   (480, 5), (481, 6), (482, 1), (483, 1), (484, 2), (485, 10),
   (486, 13), (487, 12), (488, 15), (489, 1), (490, 2), (491, 9),
   (492, 9), (493, 11), (494, 21), (495, 7), (496, 1), (497, 1),
   (498, 1), (499, 2), (500, 6), (501, 18), (502, 7), (503, 7),
   (504, 9), (505, 9), (506, 11), (507, 11), (508, 25), (509, 1),
   (510, 2), (511, 9), (512, 1), (513, 2), (514, 9), (515, 7),
   (516, 14), (517, 9), (518, 21), (519, 14), (520, 18), (521, 1),
   (522, 2), (523, 18), (524, 6), (525, 28), (526, 1), (527, 2),
   (528, 9), (529, 21), (530, 31), (531, 7), (532, 7), (533, 9),
   (534, 9), (535, 3), (536, 4), (537, 18), (538, 6), (539, 14),
   (540, 1), (541, 2), (542, 7), (543, 7), (544, 1), (545, 2),
   (546, 1), (547, 2), (548, 5), (549, 6), (550, 1), (551, 2),
   (552, 3), (553, 4), (554, 5), (555, 6), (556, 66), (557, 8),
   (558, 7), (559, 1), (560, 2), (561, 1), (562, 2), (563, 5),
   (564, 6), (565, 14), (566, 7), (567, 1), (568, 2), (569, 18),
   (570, 11), (571, 7), (572, 39), (573, 1), (574, 2), (575, 1),
   (576, 2), (577, 1), (578, 2), (579, 7), (580, 31), (581, 7),
   (582, 1), (583, 1), (584, 2), (585, 11), (586, 14), (587, 19),
   (588, 13), (589, 21), (590, 18), (591, 25), (592, 11), (593, 46),
   (594, 13), (595, 1), (596, 2), (597, 3), (598, 4), (599, 5),
   (600, 6), (601, 26), (602, 5), (603, 1), (604, 2), (605, 7),
   (606, 5), (607, 9), (608, 5), (609, 7), (610, 16)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem verified : pairs.all checkPair = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem coverage : pairs.map Prod.fst = List.range' 306 305 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a233547_R1_H3_R1_H2_R1.H1 := by
  intro n lo hi _
  have mem : n ∈ pairs.map Prod.fst := by
    rw [coverage]
    exact List.mem_range'.mpr ⟨n-306, by omega, by omega⟩
  obtain ⟨⟨m,k⟩, hm, e⟩ := List.mem_map.mp mem
  change m = n at e
  subst m
  have h := List.all_eq_true.mp verified (n,k) hm
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [phi_spec, phi_spec] at h
  exact ⟨k, h.1.1.1, h.1.1.2, sound _ h.1.2, sound _ h.2⟩
