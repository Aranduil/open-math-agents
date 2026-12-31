import OMAReductions.R_oeis_a354732_R1_H4_R1_H2_R1

/-!
# Prime order at each prefix through 600 in A354732

The second index is arbitrary. At every prime output we certify membership
of all smaller primes in the prefix. A positive value of the next infimum
is always fresh, even without a global existence theorem for windows.

The certificate keeps a lower bound b for the first unused positive label.
A row (x,g) gives the next term and the increment of b. The verifier checks
the interval [b,x) for minimality and the interval [b,b+g) for coverage.
No asserted entry or gap of the sequence is taken on trust.

The bounded Euclidean algorithm and window count adapt
https://github.com/lefttosolve2/open-math-agents/blob/760d0c7177972da7b25087f4501647472b156986/proofs/oeis-a354732.R1.H4.R1.H1.lean
The bit marks, below and its specification adapt @qwe75983's
https://github.com/lefttosolve2/open-math-agents/blob/760d0c7177972da7b25087f4501647472b156986/proofs/oeis-a358026.R1.H4.R1.H1.lean
-/

namespace FourWindow
open OMA.S_oeis_a354732

private def gcdAux : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | f + 1, a, b => if b == 0 then a else gcdAux f b (a % b)

private theorem gcdAux_eq_gcd :
    ∀ (k a b : ℕ), b < 2 ^ k → gcdAux (2 * k + 1) a b = Nat.gcd a b := by
  intro k
  induction k with
  | zero =>
    intro a b hb
    have hb0 : b = 0 := by omega
    subst hb0; simp [gcdAux]
  | succ k ih =>
    intro a b hb
    have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [heq]
    unfold gcdAux
    by_cases hb0 : b = 0
    · subst hb0; simp
    · have hb_ne : (b == 0) = false := beq_false_of_ne hb0
      simp only [hb_ne, Bool.false_eq_true, ↓reduceIte]
      unfold gcdAux
      by_cases hr0 : a % b = 0
      · simp only [hr0, beq_self_eq_true, ↓reduceIte]
        rw [Nat.gcd_comm, Nat.gcd_rec, hr0, Nat.gcd_zero_left]
      · have hr_ne : (a % b == 0) = false := beq_false_of_ne hr0
        simp only [hr_ne, Bool.false_eq_true, ↓reduceIte]
        have hlt : b % (a % b) < 2 ^ k := by
          set r := a % b
          have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
          have hrb : r < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
          have h2k : b < 2 * 2 ^ k := by rw [pow_succ'] at hb; exact hb
          by_cases h2 : 2 * r ≤ b
          · have h1 : b % r < r := Nat.mod_lt b hrpos
            omega
          · have hdiv : b / r = 1 := by apply Nat.div_eq_of_lt_le <;> omega
            have hrem : b % r = b - r := by
              have h := Nat.div_add_mod b r; rw [hdiv, mul_one] at h; omega
            omega
        rw [ih (a % b) (b % (a % b)) hlt]
        have h1 : Nat.gcd (a % b) (b % (a % b)) = Nat.gcd b (a % b) := by
          rw [Nat.gcd_comm (a % b), ← Nat.gcd_rec, Nat.gcd_comm]
        have h2 : Nat.gcd b (a % b) = Nat.gcd a b := by
          rw [Nat.gcd_comm b, ← Nat.gcd_rec, Nat.gcd_comm]
        rw [h1, h2]

private def badPairs4 (x0 x1 x2 x3 : ℕ) : ℕ :=
  (if 1 < Nat.gcd x0 x1 then 1 else 0) +
  (if 1 < Nat.gcd x0 x2 then 1 else 0) +
  (if 1 < Nat.gcd x0 x3 then 1 else 0) +
  (if 1 < Nat.gcd x1 x2 then 1 else 0) +
  (if 1 < Nat.gcd x1 x3 then 1 else 0) +
  (if 1 < Nat.gcd x2 x3 then 1 else 0)

private def badPairsFast (x0 x1 x2 x3 : ℕ) : ℕ :=
  (if 1 < gcdAux 21 x0 x1 then 1 else 0) +
  (if 1 < gcdAux 21 x0 x2 then 1 else 0) +
  (if 1 < gcdAux 21 x0 x3 then 1 else 0) +
  (if 1 < gcdAux 21 x1 x2 then 1 else 0) +
  (if 1 < gcdAux 21 x1 x3 then 1 else 0) +
  (if 1 < gcdAux 21 x2 x3 then 1 else 0)

private theorem badPairs_eq_badPairs4 (x0 x1 x2 x3 : ℕ) :
    badPairs [x0, x1, x2, x3] = badPairs4 x0 x1 x2 x3 := by
  unfold badPairs badPairs4
  rw [Finset.card_filter]
  simp only [Fin.sum_univ_four, Fintype.sum_prod_type]
  simp [Fin.lt_def]
  omega

private theorem badPairsFast_eq {x0 x1 x2 x3 : ℕ}
    (h1 : x1 < 1024) (h2 : x2 < 1024) (h3 : x3 < 1024) :
    badPairsFast x0 x1 x2 x3 = badPairs [x0, x1, x2, x3] := by
  rw [badPairs_eq_badPairs4]
  unfold badPairsFast badPairs4
  rw [gcdAux_eq_gcd 10 x0 x1 (by omega),
      gcdAux_eq_gcd 10 x0 x2 (by omega),
      gcdAux_eq_gcd 10 x0 x3 (by omega),
      gcdAux_eq_gcd 10 x1 x2 (by omega),
      gcdAux_eq_gcd 10 x1 x3 (by omega),
      gcdAux_eq_gcd 10 x2 x3 (by omega)]

def below (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && below f n

lemma below_iff {f : ℕ → Bool} {n : ℕ} :
    below f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [below]
  | succ n ih =>
    rw [below, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h,g⟩ i hi => (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)).elim
      (fun e => e.symm ▸ h) (g i), fun h => ⟨h _ (by omega), fun i hi => h i (by omega)⟩⟩

def Marks (s : ℕ) (l : List ℕ) : Prop := ∀ y, s.testBit y = true ↔ y ∈ l

lemma mark_cons {s : ℕ} {l : List ℕ} (h : Marks s l) (x : ℕ) :
    Marks (s ||| 2^x) (x :: l) := by
  intro y
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, h y, decide_eq_true_eq,
    List.mem_cons]
  rw [or_comm, eq_comm (a := x)]

def bounded : List ℕ → Bool
  | u :: v :: w :: _ => decide (u < 1024 ∧ v < 1024 ∧ w < 1024)
  | _ => true

def fits (m : ℕ) : List ℕ → Bool
  | u :: v :: w :: _ => badPairsFast m u v w == 1
  | _ => true

lemma fits_iff {l : List ℕ} (hb : bounded l = true) (m : ℕ) :
    fits m l = true ↔ (3 ≤ l.length → badPairs (m :: l.take 3) = 1) := by
  rcases l with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩
  · simp [fits]
  · simp [fits]
  · simp [fits]
  · simp only [bounded, decide_eq_true_eq] at hb
    have h : 3 ≤ (u :: v :: w :: l).length := by simp
    rw [fits, beq_iff_eq, badPairsFast_eq hb.1 hb.2.1 hb.2.2]
    exact ⟨fun he _ => he, fun f => f h⟩

-- Only the implication from primality is needed, so this filter is
-- sound without any restriction on the size of its argument.
def survives (m : ℕ) : Bool :=
  decide (2 ≤ m) && below (fun i => decide (m ≤ i+2) || m % (i+2) != 0) 25

lemma survives_prime {m : ℕ} (hp : m.Prime) : survives m = true := by
  rw [survives, Bool.and_eq_true, decide_eq_true_eq, below_iff]
  refine ⟨hp.two_le, fun i _ => ?_⟩
  rw [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  by_cases h : m ≤ i + 2
  · exact Or.inl h
  · exact Or.inr (fun e => (Nat.prime_def_lt'.mp hp).2 (i+2) (by omega)
      (by omega) (Nat.dvd_iff_mod_eq_zero.mpr e))

def testRow (s b : ℕ) (l : List ℕ) (x : ℕ) : Bool :=
  decide (0 < x) && !(s.testBit x) && bounded l && fits x l &&
    below (fun r => let y := b + r
                    s.testBit y || (!fits y l && (!survives x || !survives y))) (x-b)

def Filled (b : ℕ) (l : List ℕ) : Prop := ∀ y, 0 < y → y < b → y ∈ l

lemma row {s b x : ℕ} {l : List ℕ} (marks : Marks s l) (full : Filled b l)
    (ok : testRow s b l x = true) :
    OMA.S_oeis_a354732.next l = x ∧
    (x.Prime → ∀ q : ℕ, q.Prime → q ≤ x → q ∈ x :: l) := by
  simp only [testRow, Bool.and_eq_true, and_assoc, decide_eq_true_eq, Bool.not_eq_true'] at ok
  obtain ⟨pos,free,hb,fit,h⟩ := ok
  have excl (y : ℕ) (hy : 0 < y) (hlt : y < x) (hm : y ∉ l) :
      fits y l = false ∧ (survives x = false ∨ survives y = false) := by
    have hby : b ≤ y := le_of_not_gt (fun e => hm (full y hy e))
    have h' := below_iff.mp h (y-b) (by omega)
    have hu : s.testBit y = false := Bool.eq_false_iff.mpr (fun ht => hm ((marks y).mp ht))
    simpa only [Nat.add_sub_of_le hby, hu, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] using h'
  constructor
  · let S := {y : ℕ | 0 < y ∧ y ∉ l ∧ (3 ≤ l.length → badPairs (y :: l.take 3) = 1)}
    have mem : x ∈ S := ⟨pos, fun hx => Bool.false_ne_true (free.symm.trans ((marks x).mpr hx)),
      (fits_iff hb x).mp fit⟩
    have minimal : ∀ y ∈ S, x ≤ y := by
      rintro y ⟨hy,hm,hw⟩
      by_contra! hlt
      exact Bool.false_ne_true ((excl y hy hlt hm).1.symm.trans ((fits_iff hb y).mpr hw))
    exact le_antisymm (Nat.sInf_le (s := S) mem)
      (minimal _ (Nat.sInf_mem (s := S) ⟨x,mem⟩))
  · intro hx q hq hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact List.mem_cons_self
    apply List.mem_cons_of_mem
    by_contra hmiss
    have he := (excl q hq.pos hlt hmiss).2
    simp [survives_prime hx, survives_prime hq] at he

def audit (s b : ℕ) (l : List ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (x,g) :: rows =>
    testRow s b l x &&
    below (fun r => (s ||| 2^x).testBit (b+r)) g &&
    audit (s ||| 2^x) (b+g) (x :: l) rows

lemma sound {rows : List (ℕ × ℕ)} {s b n i : ℕ}
    (ok : audit s b (terms n) rows = true) (marks : Marks s (terms n))
    (full : Filled b (terms n)) (lo : n < i) (hi : i ≤ n + rows.length) :
    (a i).Prime → ∀ q : ℕ, q.Prime → q ≤ a i → q ∈ terms i := by
  induction rows generalizing s b n with
  | nil => simp at hi; omega
  | cons pair rows ih =>
    obtain ⟨x,g⟩ := pair
    rw [audit, Bool.and_eq_true, Bool.and_eq_true] at ok
    obtain ⟨⟨step,gap⟩,tail⟩ := ok
    obtain ⟨he,cov⟩ := row marks full step
    have nextTerms : terms (n+1) = x :: terms n := by rw [terms, he]
    by_cases here : i = n+1
    · subst i
      unfold a
      rw [nextTerms]
      exact cov
    have marks' := mark_cons marks x
    have full' : Filled (b+g) (x :: terms n) := by
      intro y hy hlt
      by_cases h : y < b
      · exact List.mem_cons_of_mem _ (full y hy h)
      · have t := below_iff.mp gap (y-b) (by omega)
        rw [Nat.add_sub_of_le (by omega : b ≤ y)] at t
        exact (marks' y).mp t
    rw [← nextTerms] at tail marks' full'
    rw [List.length_cons] at hi
    exact ih tail marks' full' (by omega) (by omega)

def traceRows : List (ℕ × ℕ) :=
  [(1,1), (2,1), (3,1), (4,1), (5,1), (8,0), (7,0), (6,3), (11,0), (9,1),
   (13,0), (12,0), (17,0), (10,4), (19,0), (14,1), (23,0), (16,0), (15,3), (21,0),
   (29,0), (22,0), (20,0), (27,0), (31,0), (25,0), (18,6), (24,2), (37,0), (35,0),
   (26,2), (32,0), (33,0), (41,0), (28,2), (34,0), (39,0), (43,0), (38,0), (40,0),
   (47,0), (49,0), (30,6), (36,6), (53,0), (59,0), (42,2), (44,1), (61,0), (65,0),
   (45,1), (46,2), (67,0), (51,0), (50,0), (52,0), (71,0), (57,0), (56,0), (58,0),
   (55,0), (69,0), (62,0), (63,0), (73,0), (64,0), (68,0), (75,0), (77,0), (74,0),
   (76,0), (79,0), (81,0), (70,0), (80,0), (83,0), (87,0), (82,0), (86,0), (85,0),
   (89,0), (48,6), (54,6), (91,0), (95,0), (66,0), (72,0), (97,0), (101,0), (60,18),
   (78,6), (103,0), (107,0), (84,4), (88,2), (109,0), (113,0), (90,2), (92,1), (119,0),
   (121,0), (94,0), (96,0), (115,0), (127,0), (93,5), (99,0), (98,2), (125,0), (104,0),
   (111,0), (106,0), (131,0), (100,2), (117,0), (110,0), (133,0), (116,0), (123,0), (118,0),
   (137,0), (105,0), (122,0), (124,0), (139,0), (129,0), (112,0), (128,0), (143,0), (135,0),
   (134,0), (136,0), (149,0), (141,0), (130,0), (140,0), (151,0), (153,0), (142,0), (146,0),
   (145,0), (147,0), (148,0), (152,0), (155,0), (157,0), (102,6), (108,6), (161,0), (163,0),
   (114,6), (120,6), (167,0), (169,0), (126,6), (132,6), (173,0), (179,0), (138,6), (144,6),
   (175,0), (181,0), (156,0), (158,0), (185,0), (187,0), (162,0), (159,0), (191,0), (193,0),
   (150,4), (154,6), (197,0), (199,0), (160,4), (164,1), (171,0), (203,0), (165,1), (166,2),
   (172,0), (211,0), (177,0), (170,0), (176,0), (217,0), (183,0), (178,0), (184,0), (205,0),
   (189,0), (188,0), (194,0), (209,0), (195,0), (196,0), (201,0), (223,0), (182,0), (190,0),
   (207,0), (227,0), (200,0), (202,0), (213,0), (221,0), (206,0), (212,0), (215,0), (219,0),
   (208,0), (214,0), (229,0), (225,0), (218,0), (224,0), (233,0), (235,0), (168,6), (174,6),
   (239,0), (241,0), (180,6), (186,6), (247,0), (251,0), (192,6), (198,6), (245,0), (257,0),
   (204,6), (216,0), (253,0), (259,0), (226,0), (228,0), (263,0), (265,0), (222,0), (231,0),
   (269,0), (271,0), (210,10), (220,10), (277,0), (281,0), (230,2), (232,2), (237,0), (283,0),
   (236,0), (238,0), (243,0), (275,0), (244,0), (248,0), (249,0), (287,0), (242,0), (250,0),
   (261,0), (289,0), (254,0), (256,0), (267,0), (293,0), (255,0), (262,0), (266,0), (299,0),
   (279,0), (268,0), (272,0), (295,0), (273,0), (274,0), (278,0), (305,0), (291,0), (284,0),
   (286,0), (301,0), (285,0), (292,0), (296,0), (307,0), (297,0), (260,0), (280,0), (311,0),
   (303,0), (290,0), (298,0), (313,0), (309,0), (302,0), (304,0), (317,0), (315,0), (314,0),
   (316,0), (319,0), (321,0), (310,0), (320,0), (323,0), (327,0), (308,0), (322,0), (325,0),
   (331,0), (246,0), (252,0), (335,0), (337,0), (234,6), (258,0), (329,0), (341,0), (240,24),
   (270,0), (343,0), (347,0), (264,12), (276,6), (349,0), (353,0), (282,6), (288,6), (355,0),
   (359,0), (294,6), (306,0), (361,0), (365,0), (312,0), (318,0), (367,0), (373,0), (300,24),
   (324,2), (371,0), (377,0), (326,2), (328,2), (333,0), (379,0), (332,0), (334,0), (339,0),
   (383,0), (338,0), (340,0), (363,0), (389,0), (344,0), (345,0), (346,0), (397,0), (351,0),
   (350,0), (352,0), (391,0), (369,0), (356,0), (358,0), (385,0), (381,0), (362,0), (368,0),
   (395,0), (357,0), (376,0), (382,0), (401,0), (375,0), (364,0), (374,0), (409,0), (387,0),
   (370,0), (380,0), (403,0), (393,0), (386,0), (388,0), (407,0), (399,0), (394,0), (398,0),
   (415,0), (411,0), (392,0), (404,0), (419,0), (405,0), (406,0), (412,0), (421,0), (417,0),
   (400,0), (410,0), (413,0), (423,0), (416,0), (418,0), (425,0), (427,0), (342,0), (348,0),
   (431,0), (433,0), (330,6), (336,18), (437,0), (439,0), (354,6), (360,6), (443,0), (449,0),
   (366,6), (372,6), (445,0), (451,0), (378,6), (384,6), (457,0), (461,0), (390,6), (396,6),
   (463,0), (467,0), (402,6), (408,6), (455,0), (473,0), (414,6), (422,0), (469,0), (475,0),
   (424,0), (426,0), (479,0), (481,0), (420,8), (428,1), (487,0), (491,0), (430,0), (432,0),
   (493,0), (497,0), (429,5), (434,1), (485,0), (436,0), (447,0), (441,0), (499,0), (440,0),
   (442,0), (453,0), (503,0), (435,3), (446,0), (448,0), (509,0), (459,0), (452,0), (454,0),
   (505,0), (471,0), (458,0), (464,0), (511,0), (465,0), (466,0), (472,0), (517,0), (477,0),
   (460,0), (476,0), (521,0), (489,0), (470,0), (478,0), (523,0), (483,0), (482,0), (484,0),
   (515,0), (501,0), (488,0), (494,0), (527,0), (495,0), (502,0), (507,0), (529,0), (490,0),
   (496,0), (513,0), (533,0), (500,0), (506,0), (519,0), (541,0), (508,0), (512,0), (525,0),
   (547,0), (514,0), (524,0), (531,0), (535,0), (518,0), (526,0), (537,0), (545,0), (532,0),
   (536,0), (543,0), (557,0), (520,0), (530,0), (539,0), (549,0), (538,0), (542,0), (551,0),
   (553,0), (438,6), (444,6), (559,0), (563,0), (450,6), (456,6), (569,0), (571,0), (462,6),
   (468,6), (565,0), (577,0), (474,6), (486,0), (575,0), (581,0), (492,0), (516,0), (583,0),
   (587,0), (480,18), (498,6), (589,0), (593,0), (504,6), (510,12), (599,0), (601,0), (522,6),
   (528,6), (595,0), (607,0), (534,6), (548,0), (605,0), (611,0), (544,0), (552,0), (613,0),
   (617,0), (540,6), (546,4), (619,0), (629,0), (550,4), (554,1), (567,0), (631,0), (555,1),
   (556,2), (561,0), (623,0), (562,0), (566,0), (573,0), (625,0), (568,0), (572,0), (579,0),
   (635,0), (574,0), (578,0), (591,0), (641,0), (560,0), (580,0), (597,0), (643,0), (584,0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem checked : audit 0 1 [] traceRows = true := by decide +kernel

theorem covered {i : ℕ} (hi : 0 < i) (h : i ≤ 600) :
    (a i).Prime → ∀ q : ℕ, q.Prime → q ≤ a i → q ∈ terms i := by
  have hlen : traceRows.length = 600 := by decide +kernel
  have start : Marks 0 [] := by intro y; simp
  have base : Filled 1 [] := by intro y hy hlt; omega
  exact sound (n := 0) (rows := traceRows) checked start base hi (by rw [hlen]; omega)

lemma persists {i k x : ℕ} (hik : i ≤ k) (hx : x ∈ terms i) : x ∈ terms k := by
  induction k, hik using Nat.le_induction with
  | base => exact hx
  | succ k _ ih => rw [terms]; exact List.mem_cons_of_mem _ ih

lemma fresh {k : ℕ} (hp : (a (k+1)).Prime) : a (k+1) ∉ terms k := by
  let l := terms k
  let S := {y : ℕ | 0 < y ∧ y ∉ l ∧ (3 ≤ l.length → badPairs (y :: l.take 3) = 1)}
  have eq : a (k+1) = sInf S := by rw [a, terms]; rfl
  rw [eq] at hp ⊢
  by_cases h : S.Nonempty
  · exact (Nat.sInf_mem h).2.1
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hp
    exact (hp.ne_zero rfl).elim

end FourWindow

theorem OMA.solution : OMA.R_oeis_a354732_R1_H4_R1_H2_R1.H1 := by
  intro i j _ hi hpos hij hp hq
  cases j with
  | zero => omega
  | succ k =>
    by_contra! le
    exact FourWindow.fresh hq
      (FourWindow.persists (by omega : i ≤ k) (FourWindow.covered hpos hi hp _ hq le))

