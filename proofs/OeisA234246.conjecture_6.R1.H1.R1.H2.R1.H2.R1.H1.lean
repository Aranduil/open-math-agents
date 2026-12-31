import OMAReductions.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H2_R1

-- Proof OeisA234246.conjecture_6.R1.H1.R1.H2.R1.H2.R1.H1:
-- Every even n ∈ (307, 614] outside the excluded list (154 even values, 3 excluded:
-- 312, 326, 394) has an explicit witness (v, m) with v odd, v < n, n - v prime,
-- and (v - φ(v)) + 1 + m*(m+1) = n, verified via certified prime factorizations of v
-- in 3 kernel-checked chunks (zero native_decide, zero set_option).
-- Agent: Antigravity
-- Model: Gemini

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 614) && smallPrimes.all (fun q => decide (p = q ∨ p % q ≠ 0))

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
    rcases this p.minFac hm_le with hm | hnot
    · simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false]; exact hm
    · exact absurd hm_prime hnot
  rcases hall p.minFac hm_mem with heq | hmod
  · rw [← heq] at hm_sq; nlinarith
  · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)

private def prodList : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodList rest

private def phiList : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => (p - 1) * p ^ (e - 1) * phiList rest

private def sortedFrom (lo : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: rest => isPrimeB p && decide (lo < p ∧ 1 ≤ e) && sortedFrom p rest

private lemma coprime_prodList {p lo : ℕ} (hp : p.Prime) (hple : p ≤ lo) :
    ∀ fs : List (ℕ × ℕ), sortedFrom lo fs = true → p.Coprime (prodList fs)
  | [], _ => Nat.coprime_one_right p
  | (q, e) :: rest, hs => by
    simp only [sortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨hqb, hloq, _⟩, hrest⟩ := hs
    have hq : q.Prime := prime_of_isPrimeB hqb
    exact (((Nat.coprime_primes hp hq).mpr (by omega)).pow_right e).mul_right
      (coprime_prodList hp (by omega) rest hrest)

private lemma totient_prodList :
    ∀ (lo : ℕ) (fs : List (ℕ × ℕ)), sortedFrom lo fs = true →
      (prodList fs).totient = phiList fs
  | _, [], _ => Nat.totient_one
  | _, (p, e) :: rest, hs => by
    simp only [sortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨hpb, _, he⟩, hrest⟩ := hs
    have hp : p.Prime := prime_of_isPrimeB hpb
    have hcop : (p ^ e).Coprime (prodList rest) :=
      (coprime_prodList hp le_rfl rest hrest).pow_left e
    rw [prodList, Nat.totient_mul hcop, Nat.totient_prime_pow hp (by omega),
        totient_prodList p rest hrest, phiList]
    ring

private abbrev Entry := ℕ × (Unit ⊕ (ℕ × ℕ × List (ℕ × ℕ)))

private def checkEntry (t : ℕ) : (Unit ⊕ (ℕ × ℕ × List (ℕ × ℕ))) → Bool
  | .inl () => decide (2 * t = 312 ∨ 2 * t = 326 ∨ 2 * t = 394)
  | .inr (v, m, fs) =>
    let n := 2 * t
    decide (v % 2 = 1 ∧ v < n) && isPrimeB (n - v) && sortedFrom 0 fs &&
    decide (prodList fs = v ∧ (v - phiList fs) + 1 + m * (m + 1) = n)

private def checkChunk : List Entry → ℕ → ℕ → Bool
  | [], _, 0 => true
  | (t, w) :: rest, lo, k + 1 =>
    decide (t = lo) && checkEntry t w && checkChunk rest (lo + 1) k
  | _, _, _ => false

private lemma exists_of_checkChunk (l : List Entry) (lo len : ℕ)
    (hc : checkChunk l lo len = true) (t : ℕ) (hlo : lo ≤ t) (hhi : t < lo + len)
    (hnot : 2 * t ∉ (([10, 12, 24, 26, 34, 50, 60, 68, 128, 142, 186, 312] : List ℕ) ++
      [18, 66, 88, 120, 122, 140, 200, 204, 206, 264, 272, 294, 302,
      326, 394, 660, 666, 680, 866, 1062, 1322, 1622, 1748, 2222])) :
    ∃ v m : ℕ, Odd v ∧ v < 2 * t ∧ (2 * t - v).Prime ∧
      (v - v.totient) + 1 + m * (m + 1) = 2 * t := by
  induction l generalizing lo len with
  | nil =>
    cases len with
    | zero => omega
    | succ _ => simp [checkChunk] at hc
  | cons hd rest ih =>
    cases len with
    | zero => simp [checkChunk] at hc
    | succ k =>
      obtain ⟨t', w⟩ := hd
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hw⟩, hrest⟩ := hc
      by_cases heq : t = t'
      · rw [heq] at hnot ⊢
        cases w with
        | inl u =>
          unfold checkEntry at hw
          have he : 2 * t' = 312 ∨ 2 * t' = 326 ∨ 2 * t' = 394 := decide_eq_true_eq.mp hw
          exfalso
          rcases he with h | h | h <;> (rw [h] at hnot; exact hnot (by decide))
        | inr triple =>
          obtain ⟨v, m, fs⟩ := triple
          unfold checkEntry at hw
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          obtain ⟨⟨⟨⟨hvodd, hvlt⟩, hpr⟩, hsf⟩, hprod, heqn⟩ := hw
          have hphi : Nat.totient v = phiList fs := by rw [← hprod]; exact totient_prodList 0 fs hsf
          refine ⟨v, m, Nat.odd_iff.mpr hvodd, hvlt, prime_of_isPrimeB hpr, ?_⟩
          rw [hphi]; exact heqn
      · exact ih (t' + 1) k hrest (by omega) (by omega)

private def tbl0 : List Entry := [(154, .inr (31,17,[(31,1)])), (155, .inr (201,15,[(3,1),(67,1)])), (156, .inl ()), (157, .inr (213,15,[(3,1),(71,1)])), (158, .inr (123,16,[(3,1),(41,1)])), (159, .inr (35,17,[(5,1),(7,1)])), (160, .inr (169,17,[(13,2)])), (161, .inr (39,17,[(3,1),(13,1)])), (162, .inr (235,16,[(5,1),(47,1)])), (163, .inl ()), (164, .inr (45,17,[(3,2),(5,1)])), (165, .inr (119,17,[(7,1),(17,1)])), (166, .inr (69,17,[(3,1),(23,1)])), (167, .inr (63,17,[(3,2),(7,1)])), (168, .inr (209,17,[(11,1),(19,1)])), (169, .inr (87,17,[(3,1),(29,1)])), (170, .inr (273,14,[(3,1),(7,1),(13,1)])), (171, .inr (203,17,[(7,1),(29,1)])), (172, .inr (7,18,[(7,1)])), (173, .inr (9,18,[(3,2)])), (174, .inr (185,17,[(5,1),(37,1)])), (175, .inr (123,17,[(3,1),(41,1)])), (176, .inr (21,18,[(3,1),(7,1)])), (177, .inr (121,18,[(11,2)])), (178, .inr (339,15,[(3,1),(113,1)])), (179, .inr (165,16,[(3,1),(5,1),(11,1)])), (180, .inr (77,18,[(7,1),(11,1)])), (181, .inr (51,18,[(3,1),(17,1)])), (182, .inr (57,18,[(3,1),(19,1)])), (183, .inr (95,18,[(5,1),(19,1)])), (184, .inr (177,17,[(3,1),(59,1)])), (185, .inr (63,18,[(3,2),(7,1)])), (186, .inr (161,18,[(7,1),(23,1)])), (187, .inr (247,18,[(13,1),(19,1)])), (188, .inr (93,18,[(3,1),(31,1)])), (189, .inr (155,18,[(5,1),(31,1)])), (190, .inr (213,17,[(3,1),(71,1)])), (191, .inr (3,19,[(3,1)])), (192, .inr (185,18,[(5,1),(37,1)])), (193, .inr (123,18,[(3,1),(41,1)])), (194, .inr (15,19,[(3,1),(5,1)])), (195, .inr (287,18,[(7,1),(41,1)])), (196, .inr (121,19,[(11,2)])), (197, .inl ()), (198, .inr (329,18,[(7,1),(47,1)])), (199, .inr (159,18,[(3,1),(53,1)])), (200, .inr (51,19,[(3,1),(17,1)])), (201, .inr (85,19,[(5,1),(17,1)])), (202, .inr (177,18,[(3,1),(59,1)])), (203, .inr (69,19,[(3,1),(23,1)])), (204, .inr (115,19,[(5,1),(23,1)])), (205, .inr (303,17,[(3,1),(101,1)]))]
private def tbl1 : List Entry := [(206, .inr (201,18,[(3,1),(67,1)])), (207, .inr (145,19,[(5,1),(29,1)])), (208, .inr (363,16,[(3,1),(11,2)])), (209, .inr (207,18,[(3,2),(23,1)])), (210, .inr (319,19,[(11,1),(29,1)])), (211, .inr (3,20,[(3,1)])), (212, .inr (243,18,[(3,5)])), (213, .inr (25,20,[(5,2)])), (214, .inr (49,20,[(7,2)])), (215, .inr (21,20,[(3,1),(7,1)])), (216, .inr (35,20,[(5,1),(7,1)])), (217, .inr (33,20,[(3,1),(11,1)])), (218, .inr (39,20,[(3,1),(13,1)])), (219, .inr (65,20,[(5,1),(13,1)])), (220, .inr (51,20,[(3,1),(17,1)])), (221, .inr (45,20,[(3,2),(5,1)])), (222, .inr (95,20,[(5,1),(19,1)])), (223, .inr (133,20,[(7,1),(19,1)])), (224, .inr (81,20,[(3,4)])), (225, .inr (209,20,[(11,1),(19,1)])), (226, .inr (321,18,[(3,1),(107,1)])), (227, .inr (213,19,[(3,1),(71,1)])), (228, .inr (275,19,[(5,2),(11,1)])), (229, .inr (217,20,[(7,1),(31,1)])), (230, .inr (111,20,[(3,1),(37,1)])), (231, .inr (185,20,[(5,1),(37,1)])), (232, .inr (3,21,[(3,1)])), (233, .inr (9,21,[(3,2)])), (234, .inr (25,21,[(5,2)])), (235, .inr (49,21,[(7,2)])), (236, .inr (273,18,[(3,1),(7,1),(13,1)])), (237, .inr (35,21,[(5,1),(7,1)])), (238, .inr (33,21,[(3,1),(11,1)])), (239, .inr (39,21,[(3,1),(13,1)])), (240, .inr (289,21,[(17,2)])), (241, .inr (51,21,[(3,1),(17,1)])), (242, .inr (45,21,[(3,2),(5,1)])), (243, .inr (119,21,[(7,1),(17,1)])), (244, .inr (69,21,[(3,1),(23,1)])), (245, .inr (81,21,[(3,4)])), (246, .inr (161,21,[(7,1),(23,1)])), (247, .inr (213,20,[(3,1),(71,1)])), (248, .inr (219,20,[(3,1),(73,1)])), (249, .inr (299,21,[(13,1),(23,1)])), (250, .inr (217,21,[(7,1),(31,1)])), (251, .inr (189,20,[(3,3),(7,1)])), (252, .inr (341,21,[(11,1),(31,1)])), (253, .inr (123,21,[(3,1),(41,1)])), (254, .inr (5,22,[(5,1)])), (255, .inr (287,21,[(7,1),(41,1)])), (256, .inr (25,22,[(5,2)])), (257, .inr (15,22,[(3,1),(5,1)]))]
private def tbl2 : List Entry := [(258, .inr (473,21,[(11,1),(43,1)])), (259, .inr (121,22,[(11,2)])), (260, .inr (33,22,[(3,1),(11,1)])), (261, .inr (55,22,[(5,1),(11,1)])), (262, .inr (177,21,[(3,1),(59,1)])), (263, .inr (147,21,[(3,1),(7,2)])), (264, .inr (85,22,[(5,1),(17,1)])), (265, .inr (427,21,[(7,1),(61,1)])), (266, .inr (69,22,[(3,1),(23,1)])), (267, .inr (115,22,[(5,1),(23,1)])), (268, .inr (339,20,[(3,1),(113,1)])), (269, .inr (207,21,[(3,2),(23,1)])), (270, .inr (497,21,[(7,1),(71,1)])), (271, .inr (75,22,[(3,1),(5,2)])), (272, .inr (237,21,[(3,1),(79,1)])), (273, .inr (319,22,[(11,1),(29,1)])), (274, .inr (165,21,[(3,1),(5,1),(11,1)])), (275, .inr (273,20,[(3,1),(7,1),(13,1)])), (276, .inr (205,22,[(5,1),(41,1)])), (277, .inr (7,23,[(7,1)])), (278, .inr (9,23,[(3,2)])), (279, .inr (451,22,[(11,1),(41,1)])), (280, .inr (411,20,[(3,1),(137,1)])), (281, .inr (21,23,[(3,1),(7,1)])), (282, .inr (121,23,[(11,2)])), (283, .inr (169,23,[(13,2)])), (284, .inr (465,18,[(3,1),(5,1),(31,1)])), (285, .inr (289,23,[(17,2)])), (286, .inr (51,23,[(3,1),(17,1)])), (287, .inr (555,17,[(3,1),(5,1),(37,1)])), (288, .inr (119,23,[(7,1),(17,1)])), (289, .inr (69,23,[(3,1),(23,1)])), (290, .inr (81,23,[(3,4)])), (291, .inr (161,23,[(7,1),(23,1)])), (292, .inr (247,23,[(13,1),(19,1)])), (293, .inr (357,20,[(3,1),(7,1),(17,1)])), (294, .inr (155,23,[(5,1),(31,1)])), (295, .inr (217,23,[(7,1),(31,1)])), (296, .inr (315,20,[(3,2),(5,1),(7,1)])), (297, .inr (185,23,[(5,1),(37,1)])), (298, .inr (259,23,[(7,1),(37,1)])), (299, .inr (267,22,[(3,1),(89,1)])), (300, .inr (287,23,[(7,1),(41,1)])), (301, .inr (3,24,[(3,1)])), (302, .inr (531,20,[(3,2),(59,1)])), (303, .inr (329,23,[(7,1),(47,1)])), (304, .inr (15,24,[(3,1),(5,1)])), (305, .inr (153,23,[(3,2),(17,1)])), (306, .inr (35,24,[(5,1),(7,1)])), (307, .inr (447,21,[(3,1),(149,1)]))]

private lemma chk0 : checkChunk tbl0 154 52 = true := by decide
private lemma chk1 : checkChunk tbl1 206 52 = true := by decide
private lemma chk2 : checkChunk tbl2 258 50 = true := by decide

theorem OMA.solution :
    OMA.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hev hnot
  have heq : n = 2 * (n / 2) := by
    obtain ⟨k, rfl⟩ := hev; omega
  rw [heq] at hnot ⊢
  if h0 : n / 2 ≤ 205 then
    exact exists_of_checkChunk tbl0 154 52 chk0 (n / 2) (by omega) (by omega) hnot
  else
  if h1 : n / 2 ≤ 257 then
    exact exists_of_checkChunk tbl1 206 52 chk1 (n / 2) (by omega) (by omega) hnot
  else
  exact exists_of_checkChunk tbl2 258 50 chk2 (n / 2) (by omega) (by omega) hnot
