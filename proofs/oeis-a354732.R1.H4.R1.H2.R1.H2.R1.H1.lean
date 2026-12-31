import OMAReductions.R_oeis_a354732_R1_H4_R1_H2_R1_H2_R1

/-!
# A354732, prime order with the first index through 1200

For an unused positive q, ask that every earlier label be strictly below 2q.
At a prime choice p, both p and any other unused prime are then coprime to
all earlier labels. Substitution in the four-term window preserves its
number of non-coprime pairs. Greediness orders the primes, with no upper
bound on the second index. Counting also gives a coverage theorem.

The rows certify the new label and the advance of a lower bound on the least
unused label. The kernel checks minimality, every advance, and the local
inequality. No primality tests or assumptions on the infinite tail are
needed for the requested step. The separate theorem tail_suffices records
a sufficient condition for both original conjectures beyond this prefix.

Credit: David James Sycamore (OEIS A354732), Sudharsan Rajendiran (statement).
Source: https://oeis.org/A354732
The prefix checks, bit marks and persistence argument adapt the earlier
600-term proof, including its references for the bit marks and pair count.
Source: https://github.com/lefttosolve2/open-math-agents/blob/effa8f1dab8d5018e4f0a8d1908d2c6174e1bda7/proofs/oeis-a354732.R1.H4.R1.H2.R1.H1.lean
Credit: @qwe75983 for the bit marks used there.
Source: https://github.com/lefttosolve2/open-math-agents/blob/760d0c7177972da7b25087f4501647472b156986/proofs/oeis-a358026.R1.H4.R1.H1.lean
Source: https://github.com/lefttosolve2/open-math-agents/blob/760d0c7177972da7b25087f4501647472b156986/proofs/oeis-a354732.R1.H4.R1.H1.lean
-/

namespace LocalWindow
open OMA.S_oeis_a354732

def clashes (x y : ℕ) : ℕ := if 1 < Nat.gcd x y then 1 else 0

def count4 (x u v w : ℕ) : ℕ :=
  clashes x u + clashes x v + clashes x w + clashes u v + clashes u w + clashes v w

def fits (x : ℕ) : List ℕ → Bool
  | u :: v :: w :: _ => count4 x u v w == 1
  | _ => true

def below (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && below f n

def audit (s b : ℕ) (l : List ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (x,g) :: rows =>
    let t := s ||| 2^x
    decide (0 < x ∧ x < 2 * (b+g)) && !(s.testBit x) && fits x l &&
    below (fun r => s.testBit (b+r) || !fits (b+r) l) (x-b) &&
    below (fun r => t.testBit (b+r)) g &&
    audit t (b+g) (x :: l) rows

lemma count4_eq (x u v w : ℕ) : count4 x u v w = badPairs [x,u,v,w] := by
  unfold badPairs count4 clashes
  rw [Finset.card_filter]
  simp only [Fin.sum_univ_four, Fintype.sum_prod_type]
  simp [Fin.lt_def]
  omega

lemma fits_iff (l : List ℕ) (x : ℕ) :
    fits x l = true ↔ (3 ≤ l.length → badPairs (x :: l.take 3) = 1) := by
  rcases l with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩
  · simp [fits]
  · simp [fits]
  · simp [fits]
  · simp [fits, count4_eq, show 3 ≤ l.length + 1 + 1 + 1 by omega]

/-- Every label seen so far is positive, and is less than twice any positive
label still missing. -/
def Short (l : List ℕ) : Prop :=
  (∀ z ∈ l, 0 < z) ∧ ∀ q : ℕ, 0 < q → q ∉ l → ∀ z ∈ l, z < 2 * q

lemma short_coprime {x z : ℕ} (hx : x.Prime) (hz : 0 < z)
    (hlt : z < 2 * x) (hne : x ≠ z) : Nat.gcd x z = 1 := by
  apply hx.coprime_iff_not_dvd.mpr
  rintro ⟨k,rfl⟩
  have hk : k < 2 := Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm 2 x] at hlt)
  interval_cases k <;> simp_all

lemma unused_clash {l : List ℕ} (hs : Short l) {p : ℕ} (hp : p.Prime)
    (fresh : p ∉ l) (z : ℕ) (hz : z ∈ l) : clashes p z = 0 := by
  have g := short_coprime hp (hs.1 _ hz) (hs.2 _ hp.pos fresh z hz) (by rintro rfl; contradiction)
  simp [clashes, g]

lemma replace_prime {p q : ℕ} {l : List ℕ} (hs : Short l)
    (hp : p.Prime) (hq : q.Prime) (fp : p ∉ l) (fq : q ∉ l) :
    fits q l = fits p l := by
  rcases l with _ | ⟨u, _ | ⟨v, _ | ⟨w,l⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · have hp' := unused_clash hs hp fp
    have hq' := unused_clash hs hq fq
    simp only [fits, count4, hp' u (by simp), hp' v (by simp), hp' w (by simp),
      hq' u (by simp), hq' v (by simp), hq' w (by simp)]

def allowed (l : List ℕ) : Set ℕ :=
  {y : ℕ | 0 < y ∧ y ∉ l ∧ (3 ≤ l.length → badPairs (y :: l.take 3) = 1)}

lemma step (n : ℕ) : a (n+1) = sInf (allowed (terms n)) := by
  rw [a, terms]
  rfl

lemma extend (n : ℕ) : terms (n+1) = a (n+1) :: terms n := by
  rw [step, terms]
  rfl

lemma valid_of_pos {n : ℕ} (hn : 0 < a (n+1)) : a (n+1) ∈ allowed (terms n) := by
  rw [step] at hn ⊢
  by_cases h : (allowed (terms n)).Nonempty
  · exact Nat.sInf_mem h
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hn
    omega

lemma persists {i k x : ℕ} (hik : i ≤ k) (hx : x ∈ terms i) : x ∈ terms k := by
  induction k, hik using Nat.le_induction with
  | base => exact hx
  | succ k _ ih => rw [extend]; exact List.mem_cons_of_mem _ ih

lemma present {i : ℕ} (hi : 1 ≤ i) : a i ∈ terms i := by
  obtain _ | i := i
  · omega
  rw [extend]
  exact List.mem_cons_self

/-- The later index is unrestricted. Only the prefix just before the first
prime has to satisfy the local bound. -/
theorem ordered {n j : ℕ} (hs : Short (terms n)) (hlt : n + 1 < j)
    (hp : (a (n+1)).Prime) (hq : (a j).Prime) : a (n+1) < a j := by
  obtain _ | k := j
  · omega
  have fq := (valid_of_pos hq.pos).2.1
  have f : a (k+1) ∉ terms n := fun h => fq (persists (by omega : n ≤ k) h)
  have h := valid_of_pos hp.pos
  have hw : a (k+1) ∈ allowed (terms n) := by
    refine ⟨hq.pos, f, (fits_iff _ _).mp ?_⟩
    rw [replace_prime hs hp hq h.2.1 f]
    exact (fits_iff _ _).mpr h.2.2
  have le : a (n+1) ≤ a (k+1) := by rw [step n]; exact Nat.sInf_le hw
  exact le.lt_of_ne fun e => fq (e ▸ persists (by omega : n+1 ≤ k) (present (by omega : 1 ≤ n+1)))

lemma earlier {i j : ℕ} (hi : 1 ≤ i) (h : i < j) (hj : 0 < a j) : a i ≠ a j := by
  obtain _ | k := j
  · omega
  intro e
  exact (valid_of_pos hj).2.1 (e ▸ persists (by omega : i ≤ k) (present hi))

lemma nodup_of_pos {n : ℕ} (h : ∀ z ∈ terms n, 0 < z) : (terms n).Nodup := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [extend] at h ⊢
    simp only [List.forall_mem_cons] at h
    exact List.nodup_cons.mpr ⟨(valid_of_pos h.1).2.1, ih h.2⟩

lemma length_terms (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [extend, List.length_cons, ih]

/-- At a single good prefix, every label through half its length has appeared. -/
theorem covered {n m : ℕ} (hs : Short (terms n)) (hm : 1 ≤ m) (h : 2*m ≤ n) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ a i = m := by
  have mem : m ∈ terms n := by
    by_contra missing
    have sub : (terms n).toFinset ⊆ Finset.Ico 1 (2*m) := by
      intro z hz
      have h' := List.mem_toFinset.mp hz
      exact Finset.mem_Ico.mpr ⟨hs.1 _ h', hs.2 m hm missing _ h'⟩
    have small := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup (nodup_of_pos hs.1), length_terms, Nat.card_Ico] at small
    omega
  clear hs h
  induction n with
  | zero => simp [terms] at mem
  | succ n ih =>
    rw [extend, List.mem_cons] at mem
    rcases mem with he | prev
    · exact ⟨n+1,by omega,le_rfl,he.symm⟩
    · obtain ⟨i,hi,le,e⟩ := ih prev
      exact ⟨i,hi,by omega,e⟩

/-- One uniform estimate suffices for both parts of the original conjecture. -/
theorem sufficient (hs : ∀ n, Short (terms n)) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    ∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j := by
  have pos (i) (hi : 1 ≤ i) : 0 < a i := (hs i).1 _ (present hi)
  refine ⟨⟨fun i hi => pos i hi, ?_, ?_⟩, ?_⟩
  · intro i hi j hj e
    rcases lt_trichotomy i j with h|h|h
    · exact (earlier hi h (pos j hj) e).elim
    · exact h
    · exact (earlier hj h (pos i hi) e.symm).elim
  · intro m hm
    obtain ⟨i,hi,_,e⟩ := covered (hs (2*m)) hm le_rfl
    exact ⟨i,hi,e⟩
  · rintro (_|n) j hi h hp hq
    · omega
    · exact ordered (hs n) h hp hq

lemma below_iff {f : ℕ → Bool} {n : ℕ} :
    below f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [below]
  | succ n ih =>
    rw [below, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h,g⟩ i hi => (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)).elim
      (fun e => e.symm ▸ h) (g i), fun h => ⟨h _ (by omega), fun i hi => h i (by omega)⟩⟩

def Marks (s : ℕ) (l : List ℕ) : Prop := ∀ y, s.testBit y = true ↔ y ∈ l
def Filled (b : ℕ) (l : List ℕ) : Prop := ∀ y, 0 < y → y < b → y ∈ l

lemma mark_cons {s : ℕ} {l : List ℕ} (h : Marks s l) (x : ℕ) :
    Marks (s ||| 2^x) (x :: l) := by
  intro y
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, h y, decide_eq_true_eq,
    List.mem_cons]
  rw [or_comm, eq_comm (a := x)]

lemma greedy {s b x n : ℕ} (marks : Marks s (terms n)) (full : Filled b (terms n))
    (pos : 0 < x) (free : s.testBit x = false) (fit : fits x (terms n) = true)
    (skip : below (fun r => s.testBit (b+r) || !fits (b+r) (terms n)) (x-b) = true) :
    a (n+1) = x := by
  have mem : x ∈ allowed (terms n) := ⟨pos,
    fun hx => Bool.false_ne_true (free.symm.trans ((marks x).mpr hx)), (fits_iff _ _).mp fit⟩
  have least : ∀ y ∈ allowed (terms n), x ≤ y := by
    rintro y ⟨hy,hm,hw⟩
    by_contra! hlt
    have hby : b ≤ y := le_of_not_gt (fun e => hm (full y hy e))
    have h := below_iff.mp skip (y-b) (by omega)
    have hu : s.testBit y = false := Bool.eq_false_iff.mpr (fun ht => hm ((marks y).mp ht))
    simp [Nat.add_sub_of_le hby, hu, (fits_iff _ _).mpr hw] at h
  rw [step]
  exact le_antisymm (Nat.sInf_le mem) (least _ (Nat.sInf_mem ⟨x,mem⟩))

lemma push {x : ℕ} {l : List ℕ} (hs : Short l) (hx : 0 < x)
    (bound : ∀ q : ℕ, 0 < q → q ∉ x :: l → x < 2*q) : Short (x :: l) := by
  refine ⟨List.forall_mem_cons.mpr ⟨hx,hs.1⟩, ?_⟩
  intro q hq fq
  exact List.forall_mem_cons.mpr ⟨bound q hq fq,
    hs.2 q hq (fun he => fq (List.mem_cons_of_mem _ he))⟩

lemma sound {rows : List (ℕ × ℕ)} {s b n i : ℕ}
    (ok : audit s b (terms n) rows = true) (marks : Marks s (terms n))
    (full : Filled b (terms n)) (hs : Short (terms n)) (lo : n ≤ i)
    (hi : i ≤ n + rows.length) : Short (terms i) := by
  induction rows generalizing s b n with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hi
    exact (le_antisymm hi lo).symm ▸ hs
  | cons pair rows ih =>
    obtain ⟨x,g⟩ := pair
    rcases lo.eq_or_lt with rfl | lt
    · exact hs
    simp only [audit, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨⟨⟨pos,small⟩,free⟩,fit⟩,skip⟩,gap⟩,tail⟩ := ok
    have he := greedy marks full pos free fit skip
    have nextTerms : terms (n+1) = x :: terms n := by rw [extend, he]
    have marks' := mark_cons marks x
    have full' : Filled (b+g) (x :: terms n) := by
      intro y hy hlt
      by_cases h : y < b
      · exact List.mem_cons_of_mem _ (full y hy h)
      · have t := below_iff.mp gap (y-b) (by omega)
        rw [Nat.add_sub_of_le (by omega : b ≤ y)] at t
        exact (marks' y).mp t
    have hs' := push hs pos (fun q hq fq => by
      have bq : b+g ≤ q := le_of_not_gt (fun h => fq (full' q hq h))
      omega)
    rw [← nextTerms] at tail marks' full' hs'
    rw [List.length_cons] at hi
    exact ih tail marks' full' hs' (by omega) (by omega)

def entries : List (ℕ × ℕ) :=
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
   (635,0), (574,0), (578,0), (591,0), (641,0), (560,0), (580,0), (597,0), (643,0), (584,0),
   (585,0), (586,0), (647,0), (592,0), (603,0), (590,0), (637,0), (596,0), (621,0), (604,0),
   (649,0), (602,0), (615,0), (598,0), (653,0), (608,0), (609,0), (610,0), (659,0), (614,0),
   (627,0), (620,0), (661,0), (622,0), (633,0), (616,0), (655,0), (626,0), (639,0), (628,0),
   (665,0), (632,0), (657,0), (634,0), (667,0), (640,0), (651,0), (646,0), (671,0), (645,0),
   (644,0), (652,0), (673,0), (663,0), (638,0), (656,0), (677,0), (669,0), (650,0), (658,0),
   (683,0), (681,0), (662,0), (664,0), (679,0), (675,0), (668,0), (674,0), (689,0), (685,0),
   (558,6), (564,6), (691,0), (695,0), (576,0), (582,0), (697,0), (701,0), (570,18), (588,6),
   (709,0), (713,0), (594,6), (600,6), (703,0), (707,0), (612,0), (618,0), (715,0), (719,0),
   (606,18), (636,0), (721,0), (725,0), (624,6), (642,0), (727,0), (731,0), (630,18), (648,6),
   (733,0), (737,0), (654,6), (666,0), (739,0), (743,0), (660,10), (670,2), (749,0), (751,0),
   (676,0), (678,0), (745,0), (757,0), (672,8), (682,0), (755,0), (761,0), (684,0), (686,0),
   (767,0), (769,0), (680,7), (688,0), (687,3), (763,0), (692,0), (694,0), (699,0), (773,0),
   (693,0), (698,0), (705,0), (779,0), (704,0), (706,0), (711,0), (775,0), (712,0), (716,0),
   (717,0), (781,0), (700,0), (718,0), (723,0), (787,0), (710,0), (722,0), (729,0), (791,0),
   (724,0), (730,0), (741,0), (797,0), (734,0), (735,0), (736,0), (793,0), (746,0), (747,0),
   (740,0), (799,0), (728,0), (753,0), (742,0), (785,0), (748,0), (771,0), (752,0), (805,0),
   (754,0), (789,0), (758,0), (803,0), (760,0), (777,0), (764,0), (809,0), (759,0), (765,0),
   (766,0), (811,0), (772,0), (783,0), (770,0), (817,0), (776,0), (801,0), (778,0), (815,0),
   (782,0), (807,0), (784,0), (821,0), (788,0), (795,0), (794,0), (823,0), (796,0), (813,0),
   (790,0), (827,0), (800,0), (819,0), (802,0), (829,0), (808,0), (825,0), (806,0), (833,0),
   (818,0), (831,0), (814,0), (835,0), (812,0), (837,0), (824,0), (839,0), (820,0), (841,0),
   (690,6), (847,0), (702,0), (853,0), (696,12), (851,0), (708,6), (845,0), (714,6), (857,0),
   (726,0), (859,0), (720,12), (863,0), (732,6), (869,0), (738,6), (865,0), (744,6), (871,0),
   (756,0), (877,0), (750,12), (881,0), (762,6), (883,0), (768,6), (875,0), (774,6), (887,0),
   (786,0), (889,0), (780,12), (893,0), (792,6), (899,0), (804,0), (895,0), (798,12), (901,0),
   (822,0), (905,0), (826,0), (907,0), (816,0), (911,0), (810,18), (913,0), (828,2), (917,0),
   (832,0), (919,0), (830,4), (843,0), (836,0), (923,0), (838,0), (849,0), (842,0), (925,0),
   (844,0), (861,0), (848,0), (929,0), (850,0), (873,0), (854,0), (937,0), (855,0), (856,0),
   (862,0), (941,0), (867,0), (860,0), (866,0), (931,0), (879,0), (872,0), (878,0), (935,0),
   (897,0), (868,0), (886,0), (947,0), (885,0), (874,0), (884,0), (953,0), (891,0), (890,0),
   (892,0), (943,0), (903,0), (880,0), (898,0), (949,0), (909,0), (896,0), (902,0), (955,0),
   (921,0), (904,0), (908,0), (959,0), (915,0), (914,0), (916,0), (961,0), (927,0), (910,0),
   (920,0), (967,0), (933,0), (922,0), (926,0), (965,0), (939,0), (928,0), (932,0), (971,0),
   (945,0), (934,0), (944,0), (977,0), (951,0), (938,0), (940,0), (979,0), (963,0), (950,0),
   (952,0), (983,0), (957,0), (956,0), (958,0), (973,0), (969,0), (946,0), (962,0), (985,0),
   (981,0), (964,0), (968,0), (989,0), (975,0), (974,0), (976,0), (991,0), (987,0), (970,0),
   (982,0), (997,0), (993,0), (980,0), (986,0), (1007,0), (999,0), (992,0), (994,0), (995,0),
   (1003,0), (834,6), (846,0), (1001,0), (1009,0), (852,0), (864,0), (1013,0), (1015,0), (858,0),
   (876,0), (1019,0), (1021,0), (840,30), (870,12), (1027,0), (1031,0), (882,6), (888,6), (1025,0),
   (1033,0), (894,6), (906,0), (1037,0), (1039,0), (900,12), (912,6), (1043,0), (1049,0), (918,6),
   (930,0), (1051,0), (1057,0), (936,0), (942,0), (1045,0), (1061,0), (948,0), (954,0), (1055,0),
   (1063,0), (924,36), (966,0), (1069,0), (1073,0), (960,12), (972,6), (1067,0), (1079,0), (978,6),
   (984,4), (1075,0), (1081,0), (988,2), (996,0), (1085,0), (1087,0), (998,0), (1002,0), (1091,0),
   (1093,0), (990,10), (1000,4), (1097,0), (1099,0), (1004,1), (1006,0), (1005,3), (1103,0), (1011,0),
   (1012,0), (1010,0), (1109,0), (1017,0), (1016,0), (1018,0), (1105,0), (1023,0), (1022,0), (1024,0),
   (1115,0), (1041,0), (1028,0), (1029,0), (1111,0), (1030,0), (1040,0), (1047,0), (1117,0), (1034,0),
   (1035,0), (1036,0), (1121,0), (1042,0), (1053,0), (1046,0), (1123,0), (1048,0), (1059,0), (1052,0),
   (1127,0), (1054,0), (1065,0), (1066,0), (1129,0), (1058,0), (1071,0), (1060,0), (1133,0), (1070,0),
   (1077,0), (1064,0), (1139,0), (1076,0), (1089,0), (1082,0), (1135,0), (1072,0), (1083,0), (1078,0),
   (1145,0), (1084,0), (1101,0), (1088,0), (1141,0), (1090,0), (1107,0), (1094,0), (1147,0), (1095,0),
   (1096,0), (1102,0), (1151,0), (1113,0), (1100,0), (1108,0), (1153,0), (1119,0), (1106,0), (1112,0),
   (1157,0), (1125,0), (1114,0), (1124,0), (1159,0), (1131,0), (1120,0), (1126,0), (1163,0), (1137,0),
   (1118,0), (1130,0), (1169,0), (1143,0), (1132,0), (1136,0), (1165,0), (1149,0), (1138,0), (1142,0),
   (1171,0), (1155,0), (1154,0), (1156,0), (1181,0), (1161,0), (1144,0), (1148,0), (1175,0), (1167,0),
   (1162,0), (1166,0), (1187,0), (1173,0), (1160,0), (1168,0), (1177,0), (1179,0), (1150,0), (1172,0),
   (1183,0), (1189,0), (1020,0), (1026,0), (1193,0), (1199,0), (1008,6), (1014,18), (1195,0), (1201,0),
   (1032,6), (1038,6), (1205,0), (1207,0), (1044,6), (1056,0), (1211,0), (1213,0), (1062,0), (1068,0),
   (1217,0), (1219,0), (1050,24), (1074,6), (1223,0), (1229,0), (1080,6), (1086,6), (1231,0), (1237,0),
   (1092,6), (1098,6), (1241,0), (1243,0), (1104,6), (1110,6), (1247,0), (1249,0), (1116,6), (1122,6),
   (1225,0), (1259,0), (1128,6), (1146,0), (1235,0), (1253,0), (1152,0), (1158,0), (1255,0), (1261,0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checked : audit 0 1 [] entries = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem through_1200 {i : ℕ} (hi : i ≤ 1200) : Short (terms i) := by
  have len : entries.length = 1200 := by decide +kernel
  have marks : Marks 0 [] := by intro y; simp
  have full : Filled 1 [] := by intro y hy hlt; omega
  have hs : Short [] := by simp [Short]
  exact sound (n := 0) (rows := entries) checked marks full hs (Nat.zero_le i) (by rw [len]; omega)

/-- For the original conjecture it now suffices to bound just the newly
chosen label at each subsequent step. -/
theorem tail_suffices
    (bound : ∀ n : ℕ, 1200 < n → 0 < a n ∧ ∀ q : ℕ, 0 < q → q ∉ terms n → a n < 2*q) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    ∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j := by
  apply sufficient
  intro n
  induction n with
  | zero => exact through_1200 (by omega)
  | succ n ih =>
    rcases le_or_gt (n+1) 1200 with h | h
    · exact through_1200 h
    obtain ⟨pos,hb⟩ := bound (n+1) h
    rw [extend] at hb ⊢
    exact push ih pos hb

end LocalWindow

theorem OMA.solution : OMA.R_oeis_a354732_R1_H4_R1_H2_R1_H2_R1.H1 := by
  rintro (_|n) j hlo hi _ h hp hq
  · omega
  · exact LocalWindow.ordered (LocalWindow.through_1200 (i := n) (by omega)) h hp hq
