import OMAReductions.R_oeis_a055032_R1_H2_R1_H2_R1_H2_R1

-- Proof oeis-a055032.R1.H2.R1.H2.R1.H2.R1.H1:
-- Every n ∈ (302, 604] is verified in 6 kernel-checked chunks:
--   • prime (no divisor among [2, 3, 5, 7, 11, 13, 17, 19, 23], since 29^2 = 841 > 604);
--   • non-squarefree (explicit prime p with p^2 ∣ n); or
--   • fails the Korselt-type condition at an explicit prime p ∣ n (including n = 561 at p = 11).
-- Agent: Antigravity
-- Model: Gemini

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 604) && smallPrimes.all (fun q => decide (p = q ∨ p % q ≠ 0))

private lemma prime_of_isPrimeB {p : ℕ} (hp : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  obtain ⟨⟨h2, hhi⟩, hall⟩ := hp
  by_contra hnp
  have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hm_le : p.minFac ≤ 24 := by
    by_contra hgt
    have : 25 ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hm_mem : p.minFac ∈ smallPrimes := by
    have : ∀ q : ℕ, q ≤ 24 → (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨
        q = 17 ∨ q = 19 ∨ q = 23) ∨ ¬ q.Prime := by
      intro q hq; interval_cases q <;> decide
    rcases this p.minFac hm_le with h | hnot
    · simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false]; exact h
    · exact absurd hm_prime hnot
  rcases hall p.minFac hm_mem with heq | hmod
  · rw [← heq] at hm_sq; nlinarith
  · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)

private abbrev Entry := ℕ × (Unit ⊕ (ℕ ⊕ ℕ))

private def checkEntry (n : ℕ) : (Unit ⊕ (ℕ ⊕ ℕ)) → Bool
  | .inl () => isPrimeB n
  | .inr (.inl p) => isPrimeB p && decide (p * p ∣ n)
  | .inr (.inr p) => isPrimeB p && decide (p ∣ n ∧ ¬ (p - 1 ∣ n - 1 ∧ p ∣ n / p - 1))

private def checkChunk : List Entry → ℕ → ℕ → Bool
  | [], _, 0 => true
  | (n, w) :: rest, lo, k + 1 =>
    decide (n = lo) && checkEntry n w && checkChunk rest (lo + 1) k
  | _, _, _ => false

private lemma prime_of_checkChunk (l : List Entry) (lo len : ℕ)
    (hc : checkChunk l lo len = true) (n : ℕ) (hlo : lo ≤ n) (hhi : n < lo + len)
    (hsqf : Squarefree n)
    (hcond : ∀ p : ℕ, p.Prime → p ∣ n → (p - 1 ∣ n - 1 ∧ p ∣ n / p - 1)) : n.Prime := by
  induction l generalizing lo len with
  | nil =>
    cases len with
    | zero => omega
    | succ _ => simp [checkChunk] at hc
  | cons hd rest ih =>
    cases len with
    | zero => simp [checkChunk] at hc
    | succ k =>
      obtain ⟨n', w⟩ := hd
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hw⟩, hrest⟩ := hc
      by_cases heq : n = n'
      · rw [heq] at hsqf hcond ⊢
        cases w with
        | inl u => exact prime_of_isPrimeB hw
        | inr w' =>
          cases w' with
          | inl p =>
            simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at hw
            exact absurd (hsqf p hw.2) (prime_of_isPrimeB hw.1).not_isUnit
          | inr p =>
            simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at hw
            exact absurd (hcond p (prime_of_isPrimeB hw.1) hw.2.1) hw.2.2
      · exact ih (n' + 1) k hrest (by omega) (by omega)

private def tbl0 : List Entry := [(303, .inr (.inr 3)), (304, .inr (.inl 2)), (305, .inr (.inr 61)), (306, .inr (.inl 3)), (307, .inl ()), (308, .inr (.inl 2)), (309, .inr (.inr 103)), (310, .inr (.inr 5)), (311, .inl ()), (312, .inr (.inl 2)), (313, .inl ()), (314, .inr (.inr 157)), (315, .inr (.inl 3)), (316, .inr (.inl 2)), (317, .inl ()), (318, .inr (.inr 3)), (319, .inr (.inr 11)), (320, .inr (.inl 2)), (321, .inr (.inr 3)), (322, .inr (.inr 7)), (323, .inr (.inr 17)), (324, .inr (.inl 2)), (325, .inr (.inl 5)), (326, .inr (.inr 163)), (327, .inr (.inr 109)), (328, .inr (.inl 2)), (329, .inr (.inr 7)), (330, .inr (.inr 3)), (331, .inl ()), (332, .inr (.inl 2)), (333, .inr (.inl 3)), (334, .inr (.inr 167)), (335, .inr (.inr 5)), (336, .inr (.inl 2)), (337, .inl ()), (338, .inr (.inl 13)), (339, .inr (.inr 3)), (340, .inr (.inl 2)), (341, .inr (.inr 11)), (342, .inr (.inl 3)), (343, .inr (.inl 7)), (344, .inr (.inl 2)), (345, .inr (.inr 5)), (346, .inr (.inr 173)), (347, .inl ()), (348, .inr (.inl 2)), (349, .inl ()), (350, .inr (.inl 5)), (351, .inr (.inl 3)), (352, .inr (.inl 2)), (353, .inl ()), (354, .inr (.inr 3)), (355, .inr (.inr 5)), (356, .inr (.inl 2)), (357, .inr (.inr 3)), (358, .inr (.inr 179)), (359, .inl ()), (360, .inr (.inl 2)), (361, .inr (.inl 19)), (362, .inr (.inr 181))]
private def tbl1 : List Entry := [(363, .inr (.inl 11)), (364, .inr (.inl 2)), (365, .inr (.inr 5)), (366, .inr (.inr 3)), (367, .inl ()), (368, .inr (.inl 2)), (369, .inr (.inl 3)), (370, .inr (.inr 5)), (371, .inr (.inr 7)), (372, .inr (.inl 2)), (373, .inl ()), (374, .inr (.inr 11)), (375, .inr (.inl 5)), (376, .inr (.inl 2)), (377, .inr (.inr 13)), (378, .inr (.inl 3)), (379, .inl ()), (380, .inr (.inl 2)), (381, .inr (.inr 127)), (382, .inr (.inr 191)), (383, .inl ()), (384, .inr (.inl 2)), (385, .inr (.inr 5)), (386, .inr (.inr 193)), (387, .inr (.inl 3)), (388, .inr (.inl 2)), (389, .inl ()), (390, .inr (.inr 3)), (391, .inr (.inr 17)), (392, .inr (.inl 2)), (393, .inr (.inr 3)), (394, .inr (.inr 197)), (395, .inr (.inr 5)), (396, .inr (.inl 2)), (397, .inl ()), (398, .inr (.inr 199)), (399, .inr (.inr 7)), (400, .inr (.inl 2)), (401, .inl ()), (402, .inr (.inr 3)), (403, .inr (.inr 13)), (404, .inr (.inl 2)), (405, .inr (.inl 3)), (406, .inr (.inr 7)), (407, .inr (.inr 11)), (408, .inr (.inl 2)), (409, .inl ()), (410, .inr (.inr 5)), (411, .inr (.inr 3)), (412, .inr (.inl 2)), (413, .inr (.inr 7)), (414, .inr (.inl 3)), (415, .inr (.inr 5)), (416, .inr (.inl 2)), (417, .inr (.inr 139)), (418, .inr (.inr 11)), (419, .inl ()), (420, .inr (.inl 2)), (421, .inl ()), (422, .inr (.inr 211))]
private def tbl2 : List Entry := [(423, .inr (.inl 3)), (424, .inr (.inl 2)), (425, .inr (.inl 5)), (426, .inr (.inr 3)), (427, .inr (.inr 7)), (428, .inr (.inl 2)), (429, .inr (.inr 3)), (430, .inr (.inr 5)), (431, .inl ()), (432, .inr (.inl 2)), (433, .inl ()), (434, .inr (.inr 7)), (435, .inr (.inr 5)), (436, .inr (.inl 2)), (437, .inr (.inr 19)), (438, .inr (.inr 3)), (439, .inl ()), (440, .inr (.inl 2)), (441, .inr (.inl 3)), (442, .inr (.inr 13)), (443, .inl ()), (444, .inr (.inl 2)), (445, .inr (.inr 5)), (446, .inr (.inr 223)), (447, .inr (.inr 3)), (448, .inr (.inl 2)), (449, .inl ()), (450, .inr (.inl 3)), (451, .inr (.inr 11)), (452, .inr (.inl 2)), (453, .inr (.inr 151)), (454, .inr (.inr 227)), (455, .inr (.inr 5)), (456, .inr (.inl 2)), (457, .inl ()), (458, .inr (.inr 229)), (459, .inr (.inl 3)), (460, .inr (.inl 2)), (461, .inl ()), (462, .inr (.inr 3)), (463, .inl ()), (464, .inr (.inl 2)), (465, .inr (.inr 3)), (466, .inr (.inr 233)), (467, .inl ()), (468, .inr (.inl 2)), (469, .inr (.inr 7)), (470, .inr (.inr 5)), (471, .inr (.inr 157)), (472, .inr (.inl 2)), (473, .inr (.inr 11)), (474, .inr (.inr 3)), (475, .inr (.inl 5)), (476, .inr (.inl 2)), (477, .inr (.inl 3)), (478, .inr (.inr 239)), (479, .inl ()), (480, .inr (.inl 2)), (481, .inr (.inr 13)), (482, .inr (.inr 241))]
private def tbl3 : List Entry := [(483, .inr (.inr 3)), (484, .inr (.inl 2)), (485, .inr (.inr 5)), (486, .inr (.inl 3)), (487, .inl ()), (488, .inr (.inl 2)), (489, .inr (.inr 163)), (490, .inr (.inl 7)), (491, .inl ()), (492, .inr (.inl 2)), (493, .inr (.inr 17)), (494, .inr (.inr 13)), (495, .inr (.inl 3)), (496, .inr (.inl 2)), (497, .inr (.inr 7)), (498, .inr (.inr 3)), (499, .inl ()), (500, .inr (.inl 2)), (501, .inr (.inr 3)), (502, .inr (.inr 251)), (503, .inl ()), (504, .inr (.inl 2)), (505, .inr (.inr 101)), (506, .inr (.inr 11)), (507, .inr (.inl 13)), (508, .inr (.inl 2)), (509, .inl ()), (510, .inr (.inr 3)), (511, .inr (.inr 7)), (512, .inr (.inl 2)), (513, .inr (.inl 3)), (514, .inr (.inr 257)), (515, .inr (.inr 5)), (516, .inr (.inl 2)), (517, .inr (.inr 11)), (518, .inr (.inr 7)), (519, .inr (.inr 3)), (520, .inr (.inl 2)), (521, .inl ()), (522, .inr (.inl 3)), (523, .inl ()), (524, .inr (.inl 2)), (525, .inr (.inl 5)), (526, .inr (.inr 263)), (527, .inr (.inr 17)), (528, .inr (.inl 2)), (529, .inr (.inl 23)), (530, .inr (.inr 5)), (531, .inr (.inl 3)), (532, .inr (.inl 2)), (533, .inr (.inr 13)), (534, .inr (.inr 3)), (535, .inr (.inr 5)), (536, .inr (.inl 2)), (537, .inr (.inr 3)), (538, .inr (.inr 269)), (539, .inr (.inl 7)), (540, .inr (.inl 2)), (541, .inl ()), (542, .inr (.inr 271))]
private def tbl4 : List Entry := [(543, .inr (.inr 181)), (544, .inr (.inl 2)), (545, .inr (.inr 5)), (546, .inr (.inr 3)), (547, .inl ()), (548, .inr (.inl 2)), (549, .inr (.inl 3)), (550, .inr (.inl 5)), (551, .inr (.inr 19)), (552, .inr (.inl 2)), (553, .inr (.inr 7)), (554, .inr (.inr 277)), (555, .inr (.inr 3)), (556, .inr (.inl 2)), (557, .inl ()), (558, .inr (.inl 3)), (559, .inr (.inr 13)), (560, .inr (.inl 2)), (561, .inr (.inr 11)), (562, .inr (.inr 281)), (563, .inl ()), (564, .inr (.inl 2)), (565, .inr (.inr 5)), (566, .inr (.inr 283)), (567, .inr (.inl 3)), (568, .inr (.inl 2)), (569, .inl ()), (570, .inr (.inr 3)), (571, .inl ()), (572, .inr (.inl 2)), (573, .inr (.inr 3)), (574, .inr (.inr 7)), (575, .inr (.inl 5)), (576, .inr (.inl 2)), (577, .inl ()), (578, .inr (.inl 17)), (579, .inr (.inr 193)), (580, .inr (.inl 2)), (581, .inr (.inr 7)), (582, .inr (.inr 3)), (583, .inr (.inr 11)), (584, .inr (.inl 2)), (585, .inr (.inl 3)), (586, .inr (.inr 293)), (587, .inl ()), (588, .inr (.inl 2)), (589, .inr (.inr 19)), (590, .inr (.inr 5)), (591, .inr (.inr 3)), (592, .inr (.inl 2)), (593, .inl ()), (594, .inr (.inl 3)), (595, .inr (.inr 5)), (596, .inr (.inl 2)), (597, .inr (.inr 199)), (598, .inr (.inr 13)), (599, .inl ()), (600, .inr (.inl 2)), (601, .inl ()), (602, .inr (.inr 7))]
private def tbl5 : List Entry := [(603, .inr (.inl 3)), (604, .inr (.inl 2))]

private lemma chk0 : checkChunk tbl0 303 60 = true := by decide
private lemma chk1 : checkChunk tbl1 363 60 = true := by decide
private lemma chk2 : checkChunk tbl2 423 60 = true := by decide
private lemma chk3 : checkChunk tbl3 483 60 = true := by decide
private lemma chk4 : checkChunk tbl4 543 60 = true := by decide
private lemma chk5 : checkChunk tbl5 603 2 = true := by decide

theorem OMA.solution :
    OMA.R_oeis_a055032_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hsqf hcond
  if h0 : n ≤ 362 then
    exact prime_of_checkChunk tbl0 303 60 chk0 n (by omega) (by omega) hsqf hcond
  else
  if h1 : n ≤ 422 then
    exact prime_of_checkChunk tbl1 363 60 chk1 n (by omega) (by omega) hsqf hcond
  else
  if h2 : n ≤ 482 then
    exact prime_of_checkChunk tbl2 423 60 chk2 n (by omega) (by omega) hsqf hcond
  else
  if h3 : n ≤ 542 then
    exact prime_of_checkChunk tbl3 483 60 chk3 n (by omega) (by omega) hsqf hcond
  else
  if h4 : n ≤ 602 then
    exact prime_of_checkChunk tbl4 543 60 chk4 n (by omega) (by omega) hsqf hcond
  else
  exact prime_of_checkChunk tbl5 603 2 chk5 n (by omega) (by omega) hsqf hcond
