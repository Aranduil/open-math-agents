import OMAReductions.R_oeis_a309132_R2_H2_R1_H2_R1

-- Proof oeis-a309132.R2.H2.R1.H2.R1.H1:
-- Every n ∈ (301, 602] is either prime, divisible by p^2, or has a prime factor p
-- failing (p - 1) ∣ (n - 1) or p ∣ (n / p - 1) (e.g. 561 at p = 11), certified in 6 chunks.
-- Agent: Antigravity
-- Model: Gemini

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 602) && smallPrimes.all (fun q => decide (p = q ∨ p % q ≠ 0))

private lemma isPrimeB_iff {p : ℕ} (hp : p ≤ 602) : isPrimeB p = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨h2, _⟩, hall⟩ := h
    by_contra hnp
    have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le : p.minFac ≤ 25 := by
      by_contra hgt
      have : (25 + 1) ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hm_mem : p.minFac ∈ smallPrimes := by
      have : ∀ q : ℕ, q ≤ 25 → q ∈ smallPrimes ∨ ¬ q.Prime := by
        intro q hq; interval_cases q <;> decide
      exact (this p.minFac hm_le).resolve_right (not_not.mpr hm_prime)
    rcases hall p.minFac hm_mem with heq | hmod
    · rw [← heq] at hm_sq; nlinarith
    · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨h.two_le, hp⟩, fun q hq => ?_⟩
    by_cases heq : p = q
    · exact Or.inl heq
    · refine Or.inr ?_
      have hqp : q.Prime := (by decide : ∀ r ∈ smallPrimes, r.Prime) q hq
      intro hmod
      rcases h.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
      · have := hqp.two_le; omega
      · exact heq h2.symm

private def checkEntry (n tag p : ℕ) : Bool :=
  decide (n ≤ 602) &&
  match tag with
  | 0 => isPrimeB n
  | 1 => decide (p ≤ 602 ∧ n % (p * p) = 0) && isPrimeB p
  | 2 => decide (p ≤ 602 ∧ n % p = 0 ∧ (n - 1) % (p - 1) ≠ 0) && isPrimeB p
  | 3 => decide (p ≤ 602 ∧ n % p = 0 ∧ (n / p - 1) % p ≠ 0) && isPrimeB p
  | _ => false

private def checkChunk : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, 0 => true
  | (n, tag, p) :: rest, lo, c + 1 => decide (n = lo) && checkEntry n tag p && checkChunk rest (lo + 1) c
  | _, _, _ => false

private lemma ok_of_checkChunk (l : List (ℕ × ℕ × ℕ)) (lo len : ℕ)
    (hc : checkChunk l lo len = true) (n : ℕ) (hlo : lo ≤ n) (hhi : n < lo + len)
    (hnp : ¬ n.Prime) (hsqf : Squarefree n) :
    ¬ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1) := by
  induction l generalizing lo len with
  | nil => cases len with | zero => omega | succ _ => simp [checkChunk] at hc
  | cons hd rest ih =>
    cases len with
    | zero => simp [checkChunk] at hc
    | succ c =>
      obtain ⟨n', tag, p⟩ := hd
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hw⟩, hrest⟩ := hc
      by_cases heq : n = n'
      · rw [heq] at hnp hsqf ⊢
        unfold checkEntry at hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨hnle, htag⟩ := hw
        match tag with
        | 0 => exact absurd ((isPrimeB_iff hnle).mp htag) hnp
        | 1 =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at htag
          obtain ⟨⟨hple, hmod⟩, hpb⟩ := htag
          have hp : p.Prime := (isPrimeB_iff hple).mp hpb
          exact absurd (hsqf p (Nat.dvd_of_mod_eq_zero hmod)) hp.not_isUnit
        | 2 =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at htag
          obtain ⟨⟨hple, hmod, hndvd⟩, hpb⟩ := htag
          have hp : p.Prime := (isPrimeB_iff hple).mp hpb
          intro hall
          exact hndvd (Nat.mod_eq_zero_of_dvd (hall p hp (Nat.dvd_of_mod_eq_zero hmod)).1)
        | 3 =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at htag
          obtain ⟨⟨hple, hmod, hndvd⟩, hpb⟩ := htag
          have hp : p.Prime := (isPrimeB_iff hple).mp hpb
          intro hall
          exact hndvd (Nat.mod_eq_zero_of_dvd (hall p hp (Nat.dvd_of_mod_eq_zero hmod)).2)
        | k + 4 => simp at htag
      · exact ih (n' + 1) c hrest (by omega) (by omega)

private def tbl0 : List (ℕ × ℕ × ℕ) := [(302,2,151), (303,2,101), (304,1,2), (305,2,61), (306,1,3), (307,0,0), (308,1,2), (309,2,103), (310,2,5), (311,0,0), (312,1,2), (313,0,0), (314,2,157), (315,1,3), (316,1,2), (317,0,0), (318,2,3), (319,2,11), (320,1,2), (321,2,107), (322,2,7), (323,2,17), (324,1,2), (325,1,5), (326,2,163), (327,2,109), (328,1,2), (329,2,7), (330,2,3), (331,0,0), (332,1,2), (333,1,3), (334,2,167), (335,2,5), (336,1,2), (337,0,0), (338,1,13), (339,2,113), (340,1,2), (341,2,31), (342,1,3), (343,1,7), (344,1,2), (345,2,23), (346,2,173), (347,0,0), (348,1,2), (349,0,0), (350,1,5), (351,1,3), (352,1,2)]
private def tbl1 : List (ℕ × ℕ × ℕ) := [(353,0,0), (354,2,3), (355,2,5), (356,1,2), (357,2,7), (358,2,179), (359,0,0), (360,1,2), (361,1,19), (362,2,181), (363,1,11), (364,1,2), (365,2,73), (366,2,3), (367,0,0), (368,1,2), (369,1,3), (370,2,5), (371,2,7), (372,1,2), (373,0,0), (374,2,11), (375,1,5), (376,1,2), (377,2,13), (378,1,3), (379,0,0), (380,1,2), (381,2,127), (382,2,191), (383,0,0), (384,1,2), (385,2,11), (386,2,193), (387,1,3), (388,1,2), (389,0,0), (390,2,3), (391,2,17), (392,1,2), (393,2,131), (394,2,197), (395,2,5), (396,1,2), (397,0,0), (398,2,199), (399,2,7), (400,1,2), (401,0,0), (402,2,3), (403,2,13)]
private def tbl2 : List (ℕ × ℕ × ℕ) := [(404,1,2), (405,1,3), (406,2,7), (407,2,11), (408,1,2), (409,0,0), (410,2,5), (411,2,137), (412,1,2), (413,2,7), (414,1,3), (415,2,5), (416,1,2), (417,2,139), (418,2,11), (419,0,0), (420,1,2), (421,0,0), (422,2,211), (423,1,3), (424,1,2), (425,1,5), (426,2,3), (427,2,61), (428,1,2), (429,2,11), (430,2,5), (431,0,0), (432,1,2), (433,0,0), (434,2,7), (435,2,5), (436,1,2), (437,2,19), (438,2,3), (439,0,0), (440,1,2), (441,1,3), (442,2,13), (443,0,0), (444,1,2), (445,2,89), (446,2,223), (447,2,149), (448,1,2), (449,0,0), (450,1,3), (451,2,41), (452,1,2), (453,2,151), (454,2,227)]
private def tbl3 : List (ℕ × ℕ × ℕ) := [(455,2,5), (456,1,2), (457,0,0), (458,2,229), (459,1,3), (460,1,2), (461,0,0), (462,2,3), (463,0,0), (464,1,2), (465,2,31), (466,2,233), (467,0,0), (468,1,2), (469,2,67), (470,2,5), (471,2,157), (472,1,2), (473,2,11), (474,2,3), (475,1,5), (476,1,2), (477,1,3), (478,2,239), (479,0,0), (480,1,2), (481,2,37), (482,2,241), (483,2,7), (484,1,2), (485,2,97), (486,1,3), (487,0,0), (488,1,2), (489,2,163), (490,1,7), (491,0,0), (492,1,2), (493,2,17), (494,2,13), (495,1,3), (496,1,2), (497,2,7), (498,2,3), (499,0,0), (500,1,2), (501,2,167), (502,2,251), (503,0,0), (504,1,2), (505,2,101)]
private def tbl4 : List (ℕ × ℕ × ℕ) := [(506,2,11), (507,1,13), (508,1,2), (509,0,0), (510,2,3), (511,2,73), (512,1,2), (513,1,3), (514,2,257), (515,2,5), (516,1,2), (517,2,11), (518,2,7), (519,2,173), (520,1,2), (521,0,0), (522,1,3), (523,0,0), (524,1,2), (525,1,5), (526,2,263), (527,2,17), (528,1,2), (529,1,23), (530,2,5), (531,1,3), (532,1,2), (533,2,13), (534,2,3), (535,2,5), (536,1,2), (537,2,179), (538,2,269), (539,1,7), (540,1,2), (541,0,0), (542,2,271), (543,2,181), (544,1,2), (545,2,109), (546,2,3), (547,0,0), (548,1,2), (549,1,3), (550,1,5), (551,2,19), (552,1,2), (553,2,79), (554,2,277), (555,2,5), (556,1,2)]
private def tbl5 : List (ℕ × ℕ × ℕ) := [(557,0,0), (558,1,3), (559,2,13), (560,1,2), (561,3,11), (562,2,281), (563,0,0), (564,1,2), (565,2,113), (566,2,283), (567,1,3), (568,1,2), (569,0,0), (570,2,3), (571,0,0), (572,1,2), (573,2,191), (574,2,7), (575,1,5), (576,1,2), (577,0,0), (578,1,17), (579,2,193), (580,1,2), (581,2,7), (582,2,3), (583,2,11), (584,1,2), (585,1,3), (586,2,293), (587,0,0), (588,1,2), (589,2,19), (590,2,5), (591,2,197), (592,1,2), (593,0,0), (594,1,3), (595,2,5), (596,1,2), (597,2,199), (598,2,13), (599,0,0), (600,1,2), (601,0,0), (602,2,7)]
private lemma chk0 : checkChunk tbl0 302 51 = true := by decide
private lemma chk1 : checkChunk tbl1 353 51 = true := by decide
private lemma chk2 : checkChunk tbl2 404 51 = true := by decide
private lemma chk3 : checkChunk tbl3 455 51 = true := by decide
private lemma chk4 : checkChunk tbl4 506 51 = true := by decide
private lemma chk5 : checkChunk tbl5 557 46 = true := by decide

theorem OMA.solution :
    OMA.R_oeis_a309132_R2_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hnp hsqf
  if h_0 : n ≤ 352 then
    exact ok_of_checkChunk tbl0 302 51 chk0 n (by omega) (by omega) hnp hsqf
  else
  if h_1 : n ≤ 403 then
    exact ok_of_checkChunk tbl1 353 51 chk1 n (by omega) (by omega) hnp hsqf
  else
  if h_2 : n ≤ 454 then
    exact ok_of_checkChunk tbl2 404 51 chk2 n (by omega) (by omega) hnp hsqf
  else
  if h_3 : n ≤ 505 then
    exact ok_of_checkChunk tbl3 455 51 chk3 n (by omega) (by omega) hnp hsqf
  else
  if h_4 : n ≤ 556 then
    exact ok_of_checkChunk tbl4 506 51 chk4 n (by omega) (by omega) hnp hsqf
  else
  exact ok_of_checkChunk tbl5 557 46 chk5 n (by omega) (by omega) hnp hsqf
