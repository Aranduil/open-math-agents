import OMAReductions.R_oeis_a290203_R1_H2_R1_H2_R1

-- Proof oeis-a290203.R1.H2.R1.H2.R1.H1:
-- Every m ∈ (302, 604] except m = 330 has an explicit prime q ≤ m and prime power p^a ∣ m
-- with m < q + p^a (verified in 6 kernel-checked chunks), contradicting the hypothesis.
-- For m = 330, the pair (p, r) = (2, 3) covers all 1 ≤ k ≤ 329 since 2 ∣ C(330, k) ∨ 3 ∣ C(330, k),
-- proved via base-p digit domination (Lucas's theorem).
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

private def checkEntry (m p q a : ℕ) : Bool :=
  decide (m = 330) || (isPrimeB p && isPrimeB q && decide (q ≤ m ∧ p ^ a ∣ m ∧ m < q + p ^ a))

private def checkChunk : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, 0 => true
  | (m, p, q, a) :: rest, lo, k + 1 =>
    decide (m = lo) && checkEntry m p q a && checkChunk rest (lo + 1) k
  | _, _, _ => false

private lemma absurd_of_checkChunk (l : List (ℕ × ℕ × ℕ × ℕ)) (lo len : ℕ)
    (hc : checkChunk l lo len = true) (m : ℕ) (hlo : lo ≤ m) (hhi : m < lo + len)
    (hne330 : m ≠ 330)
    (hno : ¬ ∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ q ≤ m ∧ p ^ a ∣ m ∧ m < q + p ^ a) : False := by
  induction l generalizing lo len with
  | nil =>
    cases len with
    | zero => omega
    | succ _ => simp [checkChunk] at hc
  | cons hd rest ih =>
    cases len with
    | zero => simp [checkChunk] at hc
    | succ k =>
      obtain ⟨m', p, q, a⟩ := hd
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hw⟩, hrest⟩ := hc
      by_cases heq : m = m'
      · rw [heq] at hne330 hno
        unfold checkEntry at hw
        have hne : decide (m' = 330) = false := decide_eq_false hne330
        rw [hne, Bool.false_or] at hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨⟨hpb, hqb⟩, hqm, hpa, hlt⟩ := hw
        exact hno ⟨p, q, a, prime_of_isPrimeB hpb, prime_of_isPrimeB hqb, hqm, hpa, hlt⟩
      · exact ih (m' + 1) k hrest (by omega) (by omega)

-- Lucas digit-domination test: returns true only if some base-p digit of k exceeds that of m.
private def hasDigitGt (p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, m, k => decide (m % p < k % p) || hasDigitGt p fuel (m / p) (k / p)

private lemma dvd_choose_of_hasDigitGt {p : ℕ} (hp : p.Prime) :
    ∀ (fuel m k : ℕ), hasDigitGt p fuel m k = true → p ∣ m.choose k
  | 0, _, _, h => by simp [hasDigitGt] at h
  | fuel + 1, m, k, h => by
    have : Fact p.Prime := ⟨hp⟩
    simp only [hasDigitGt, Bool.or_eq_true, decide_eq_true_eq] at h
    have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := m) (k := k)
    rcases h with hlt | hrest
    · have h0 : (m % p).choose (k % p) = 0 := Nat.choose_eq_zero_of_lt hlt
      rw [h0, zero_mul] at hlucas
      exact Nat.dvd_of_mod_eq_zero hlucas
    · have hdvd : p ∣ (m / p).choose (k / p) := dvd_choose_of_hasDigitGt hp fuel (m / p) (k / p) hrest
      have h0 : (m / p).choose (k / p) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [Nat.ModEq, Nat.mul_mod, h0, mul_zero, Nat.zero_mod] at hlucas
      exact Nat.dvd_of_mod_eq_zero hlucas

private lemma cover_330_check (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 329) :
    hasDigitGt 2 9 330 k = true ∨ hasDigitGt 3 6 330 k = true := by
  have hcheck : ∀ j : ℕ, j < 329 →
      (hasDigitGt 2 9 330 (j + 1) || hasDigitGt 3 6 330 (j + 1)) = true := by
    have h0 : (List.range' 1 110).all (fun x => hasDigitGt 2 9 330 x || hasDigitGt 3 6 330 x) = true := by decide
    have h1 : (List.range' 111 110).all (fun x => hasDigitGt 2 9 330 x || hasDigitGt 3 6 330 x) = true := by decide
    have h2 : (List.range' 221 109).all (fun x => hasDigitGt 2 9 330 x || hasDigitGt 3 6 330 x) = true := by decide
    intro j hj
    have hx : j + 1 ∈ List.range' 1 110 ∨ j + 1 ∈ List.range' 111 110 ∨ j + 1 ∈ List.range' 221 109 := by
      by_cases h1 : j < 110
      · exact Or.inl (List.mem_range'.mpr ⟨j, h1, by omega⟩)
      · by_cases h2 : j < 220
        · exact Or.inr (Or.inl (List.mem_range'.mpr ⟨j - 110, by omega, by omega⟩))
        · exact Or.inr (Or.inr (List.mem_range'.mpr ⟨j - 220, by omega, by omega⟩))
    rcases hx with hm | hm | hm
    · exact List.all_eq_true.mp h0 (j + 1) hm
    · exact List.all_eq_true.mp h1 (j + 1) hm
    · exact List.all_eq_true.mp h2 (j + 1) hm
  have h := hcheck (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega, Bool.or_eq_true] at h
  exact h

private def tbl0 : List (ℕ × ℕ × ℕ × ℕ) := [(303, 101, 293, 1), (304, 19, 293, 1), (305, 61, 293, 1), (306, 17, 293, 1), (307, 307, 307, 1), (308, 11, 307, 1), (309, 103, 307, 1), (310, 31, 307, 1), (311, 311, 311, 1), (312, 13, 311, 1), (313, 313, 313, 1), (314, 157, 313, 1), (315, 3, 313, 2), (316, 79, 313, 1), (317, 317, 317, 1), (318, 53, 317, 1), (319, 29, 317, 1), (320, 2, 317, 6), (321, 107, 317, 1), (322, 23, 317, 1), (323, 19, 317, 1), (324, 3, 317, 4), (325, 5, 317, 2), (326, 163, 317, 1), (327, 109, 317, 1), (328, 41, 317, 1), (329, 47, 317, 1), (330, 2, 2, 0), (331, 331, 331, 1), (332, 83, 331, 1), (333, 37, 331, 1), (334, 167, 331, 1), (335, 67, 331, 1), (336, 2, 331, 4), (337, 337, 337, 1), (338, 13, 337, 2), (339, 113, 337, 1), (340, 17, 337, 1), (341, 31, 337, 1), (342, 19, 337, 1), (343, 7, 337, 3), (344, 43, 337, 1), (345, 23, 337, 1), (346, 173, 337, 1), (347, 347, 347, 1), (348, 29, 347, 1), (349, 349, 349, 1), (350, 5, 349, 2), (351, 3, 349, 3), (352, 2, 349, 5), (353, 353, 353, 1)]
private def tbl1 : List (ℕ × ℕ × ℕ × ℕ) := [(354, 59, 353, 1), (355, 71, 353, 1), (356, 89, 353, 1), (357, 17, 353, 1), (358, 179, 353, 1), (359, 359, 359, 1), (360, 3, 359, 2), (361, 19, 359, 2), (362, 181, 359, 1), (363, 11, 359, 2), (364, 13, 359, 1), (365, 73, 359, 1), (366, 61, 359, 1), (367, 367, 367, 1), (368, 23, 367, 1), (369, 41, 367, 1), (370, 37, 367, 1), (371, 53, 367, 1), (372, 31, 367, 1), (373, 373, 373, 1), (374, 17, 373, 1), (375, 5, 373, 3), (376, 47, 373, 1), (377, 29, 373, 1), (378, 3, 373, 3), (379, 379, 379, 1), (380, 19, 379, 1), (381, 127, 379, 1), (382, 191, 379, 1), (383, 383, 383, 1), (384, 2, 383, 7), (385, 11, 383, 1), (386, 193, 383, 1), (387, 43, 383, 1), (388, 97, 383, 1), (389, 389, 389, 1), (390, 13, 389, 1), (391, 23, 389, 1), (392, 7, 389, 2), (393, 131, 389, 1), (394, 197, 389, 1), (395, 79, 389, 1), (396, 11, 389, 1), (397, 397, 397, 1), (398, 199, 397, 1), (399, 19, 397, 1), (400, 5, 397, 2), (401, 401, 401, 1), (402, 67, 401, 1), (403, 31, 401, 1), (404, 101, 401, 1)]
private def tbl2 : List (ℕ × ℕ × ℕ × ℕ) := [(405, 3, 401, 4), (406, 29, 401, 1), (407, 37, 401, 1), (408, 17, 401, 1), (409, 409, 409, 1), (410, 41, 409, 1), (411, 137, 409, 1), (412, 103, 409, 1), (413, 59, 409, 1), (414, 23, 409, 1), (415, 83, 409, 1), (416, 2, 409, 5), (417, 139, 409, 1), (418, 19, 409, 1), (419, 419, 419, 1), (420, 7, 419, 1), (421, 421, 421, 1), (422, 211, 421, 1), (423, 47, 421, 1), (424, 53, 421, 1), (425, 5, 421, 2), (426, 71, 421, 1), (427, 61, 421, 1), (428, 107, 421, 1), (429, 13, 421, 1), (430, 43, 421, 1), (431, 431, 431, 1), (432, 3, 431, 3), (433, 433, 433, 1), (434, 31, 433, 1), (435, 29, 433, 1), (436, 109, 433, 1), (437, 23, 433, 1), (438, 73, 433, 1), (439, 439, 439, 1), (440, 11, 439, 1), (441, 7, 439, 2), (442, 17, 439, 1), (443, 443, 443, 1), (444, 37, 443, 1), (445, 89, 443, 1), (446, 223, 443, 1), (447, 149, 443, 1), (448, 2, 443, 6), (449, 449, 449, 1), (450, 5, 449, 2), (451, 41, 449, 1), (452, 113, 449, 1), (453, 151, 449, 1), (454, 227, 449, 1), (455, 13, 449, 1)]
private def tbl3 : List (ℕ × ℕ × ℕ × ℕ) := [(456, 19, 449, 1), (457, 457, 457, 1), (458, 229, 457, 1), (459, 3, 457, 3), (460, 23, 457, 1), (461, 461, 461, 1), (462, 11, 461, 1), (463, 463, 463, 1), (464, 29, 463, 1), (465, 31, 463, 1), (466, 233, 463, 1), (467, 467, 467, 1), (468, 13, 467, 1), (469, 67, 467, 1), (470, 47, 467, 1), (471, 157, 467, 1), (472, 59, 467, 1), (473, 43, 467, 1), (474, 79, 467, 1), (475, 5, 467, 2), (476, 17, 467, 1), (477, 53, 467, 1), (478, 239, 467, 1), (479, 479, 479, 1), (480, 2, 479, 5), (481, 37, 479, 1), (482, 241, 479, 1), (483, 23, 479, 1), (484, 11, 479, 2), (485, 97, 479, 1), (486, 3, 479, 5), (487, 487, 487, 1), (488, 61, 487, 1), (489, 163, 487, 1), (490, 7, 487, 2), (491, 491, 491, 1), (492, 41, 491, 1), (493, 29, 491, 1), (494, 19, 491, 1), (495, 11, 491, 1), (496, 31, 491, 1), (497, 71, 491, 1), (498, 83, 491, 1), (499, 499, 499, 1), (500, 5, 499, 3), (501, 167, 499, 1), (502, 251, 499, 1), (503, 503, 503, 1), (504, 3, 503, 2), (505, 101, 503, 1), (506, 23, 503, 1)]
private def tbl4 : List (ℕ × ℕ × ℕ × ℕ) := [(507, 13, 503, 2), (508, 127, 503, 1), (509, 509, 509, 1), (510, 17, 509, 1), (511, 73, 509, 1), (512, 2, 509, 9), (513, 3, 509, 3), (514, 257, 509, 1), (515, 103, 509, 1), (516, 43, 509, 1), (517, 47, 509, 1), (518, 37, 509, 1), (519, 173, 509, 1), (520, 13, 509, 1), (521, 521, 521, 1), (522, 29, 521, 1), (523, 523, 523, 1), (524, 131, 523, 1), (525, 5, 523, 2), (526, 263, 523, 1), (527, 31, 523, 1), (528, 2, 523, 4), (529, 23, 523, 2), (530, 53, 523, 1), (531, 59, 523, 1), (532, 19, 523, 1), (533, 41, 523, 1), (534, 89, 523, 1), (535, 107, 523, 1), (536, 67, 523, 1), (537, 179, 523, 1), (538, 269, 523, 1), (539, 7, 523, 2), (540, 3, 523, 3), (541, 541, 541, 1), (542, 271, 541, 1), (543, 181, 541, 1), (544, 2, 541, 5), (545, 109, 541, 1), (546, 13, 541, 1), (547, 547, 547, 1), (548, 137, 547, 1), (549, 61, 547, 1), (550, 5, 547, 2), (551, 29, 547, 1), (552, 23, 547, 1), (553, 79, 547, 1), (554, 277, 547, 1), (555, 37, 547, 1), (556, 139, 547, 1), (557, 557, 557, 1)]
private def tbl5 : List (ℕ × ℕ × ℕ × ℕ) := [(558, 31, 557, 1), (559, 43, 557, 1), (560, 2, 557, 4), (561, 17, 557, 1), (562, 281, 557, 1), (563, 563, 563, 1), (564, 47, 563, 1), (565, 113, 563, 1), (566, 283, 563, 1), (567, 3, 563, 4), (568, 71, 563, 1), (569, 569, 569, 1), (570, 19, 569, 1), (571, 571, 571, 1), (572, 13, 571, 1), (573, 191, 571, 1), (574, 41, 571, 1), (575, 5, 571, 2), (576, 2, 571, 6), (577, 577, 577, 1), (578, 17, 577, 2), (579, 193, 577, 1), (580, 29, 577, 1), (581, 83, 577, 1), (582, 97, 577, 1), (583, 53, 577, 1), (584, 73, 577, 1), (585, 13, 577, 1), (586, 293, 577, 1), (587, 587, 587, 1), (588, 7, 587, 2), (589, 31, 587, 1), (590, 59, 587, 1), (591, 197, 587, 1), (592, 37, 587, 1), (593, 593, 593, 1), (594, 3, 593, 3), (595, 17, 593, 1), (596, 149, 593, 1), (597, 199, 593, 1), (598, 23, 593, 1), (599, 599, 599, 1), (600, 5, 599, 2), (601, 601, 601, 1), (602, 43, 601, 1), (603, 67, 601, 1), (604, 151, 601, 1)]

private lemma chk0 : checkChunk tbl0 303 51 = true := by decide
private lemma chk1 : checkChunk tbl1 354 51 = true := by decide
private lemma chk2 : checkChunk tbl2 405 51 = true := by decide
private lemma chk3 : checkChunk tbl3 456 51 = true := by decide
private lemma chk4 : checkChunk tbl4 507 51 = true := by decide
private lemma chk5 : checkChunk tbl5 558 47 = true := by decide

theorem OMA.solution :
    OMA.R_oeis_a290203_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi hno
  by_cases h330 : m = 330
  · subst h330
    refine ⟨2, 3, by norm_num, by norm_num, ?_⟩
    intro k hk1 hk2
    rcases cover_330_check k hk1 hk2 with h2 | h3
    · exact Or.inl (dvd_choose_of_hasDigitGt (by norm_num) 9 330 k h2)
    · exact Or.inr (dvd_choose_of_hasDigitGt (by norm_num) 6 330 k h3)
  · have hne330 : m ≠ 330 := h330
    exfalso
    if h0 : m ≤ 353 then
      exact absurd_of_checkChunk tbl0 303 51 chk0 m (by omega) (by omega) hne330 hno
    else
    if h1 : m ≤ 404 then
      exact absurd_of_checkChunk tbl1 354 51 chk1 m (by omega) (by omega) hne330 hno
    else
    if h2 : m ≤ 455 then
      exact absurd_of_checkChunk tbl2 405 51 chk2 m (by omega) (by omega) hne330 hno
    else
    if h3 : m ≤ 506 then
      exact absurd_of_checkChunk tbl3 456 51 chk3 m (by omega) (by omega) hne330 hno
    else
    if h4 : m ≤ 557 then
      exact absurd_of_checkChunk tbl4 507 51 chk4 m (by omega) (by omega) hne330 hno
    else
    exact absurd_of_checkChunk tbl5 558 47 chk5 m (by omega) (by omega) hne330 hno
