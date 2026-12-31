import OMAReductions.R_oeis_a381464_R1_H2_R1_H2_R1

-- Credit: @yi908478-oss
/-!
For a free position, a jump over both of the next two places forces two
consecutive values of i * a i. This works even before we know how big a v
is, since v+2 itself is small. Thus a free v is ruled out by v < q < r < t.

For forced v, record its source i. Then a v = i*v and r < t < 600^2.
If q is forced, its source is also below 600, even with no input bound
on q. If it is free, its jump is 1 or 2. One checked traversal of the
OEIS recurrence up to index 599 supplies all three facts needed here:
separation of the products, distinctness of a i * (i*a i)^2, and gaps
between consecutive values of the two cubics q * (q+s)^2.

This combines and extends the forward verification in my R2 submissions
401138 and 401153. The forced/free split follows the R2 work of @MBimrose.
For the earlier R1 range v <= 300 see @bdolan02 in PR 380066.
See https://oeis.org/A381464 for the sequence and recording rule.
-/

namespace SeedSource
open OMA.S_oeis_a381464

/-- A nonzero entry beyond the current index came from a previous recording step. -/
theorem source {n x : ℕ} (hx : n + 1 < x) (hf : st n x ≠ 0) :
    ∃ i : ℕ, 2 ≤ i ∧ i ≤ n + 1 ∧ a i = x ∧ st n x = i*x := by
  induction n with
  | zero =>
    simp [st, show x ≠ 1 by omega] at hf
  | succ n ih =>
    by_cases h : fill (st n) (n+2) (n+2) = x
    · refine ⟨n+2, by omega, le_rfl, ?_, ?_⟩
      · change step (st n) (n+2) (n+2) = x
        rw [step, h, Function.update_of_ne (show n+2 ≠ x by omega), h]
      · rw [st, step, h, Function.update_self]
    · have hs : st (n+1) x = st n x := by
        rw [st, step, Function.update_of_ne (Ne.symm h)]
        unfold fill
        split
        · rw [Function.update_of_ne (show x ≠ n+2 by omega)]
        · rfl
      rw [hs] at hf
      obtain ⟨i, hi, hi', ha, hv⟩ := ih (by omega) hf
      exact ⟨i, hi, by omega, ha, hs.trans hv⟩

/-- At the recorded index the value is larger than the index itself.
The next recording therefore leaves that value intact. -/
theorem forced {k : ℕ} (hk : 2 ≤ k) (hf : st (k-2) k ≠ 0) :
    ∃ i : ℕ, 2 ≤ i ∧ i < k ∧ a i = k ∧ a k = i*k := by
  obtain ⟨i, hi, hi', ha, hv⟩ := source (by omega : k-2+1 < k) hf
  refine ⟨i, hi, by omega, ha, ?_⟩
  have ht : k < i*k := by
    simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < i from hi)
      (show 0 < k by omega)
  have he : fill (st (k-2)) k k = i*k := by
    rw [fill, if_neg hf, hv]
  rw [a, show k-1 = k-2+1 by omega, st, show k-2+2 = k by omega, step, he,
    Function.update_of_ne ht.ne, he]

end SeedSource

namespace FreeSeed
open OMA.S_oeis_a381464

/-- If two positions are free, the earlier one can choose no further than the later one. -/
private theorem free_le {k x : ℕ} (hk : 2 ≤ k) (hx : k < x)
    (hf : st (k-2) k = 0) (hz : st (k-2) x = 0) : a k ≤ x := by
  let S := {t : ℕ | 1 ≤ t ∧ st (k-2) (k+t) = 0}
  have h : x-k ∈ S := by
    change 1 ≤ x-k ∧ st (k-2) (k+(x-k)) = 0
    exact ⟨by omega, by rw [Nat.add_sub_of_le hx.le, hz]⟩
  have lo : 1 ≤ sInf S := (Nat.sInf_mem ⟨_, h⟩).1
  have hi := Nat.sInf_le h
  have eq : fill (st (k-2)) k k = k + sInf S := by
    rw [fill, if_pos hf, Function.update_self]
  rw [a, show k-1 = k-2+1 by omega, st, show k-2+2 = k by omega, step,
    eq, Function.update_of_ne (show k ≠ k + sInf S by omega), eq]
  omega

/-- Any earlier step would have recorded a positive value in this position. -/
private theorem empty_before {n r q : ℕ} (hq : n+1 < q) (hf : st n q = 0)
    (hr : r ≤ n) : st r q = 0 := by
  induction n with
  | zero => simpa only [show r = 0 by omega] using hf
  | succ n ih =>
    rcases hr.eq_or_lt with he | hl
    · exact he.symm ▸ hf
    have missed : fill (st n) (n+2) (n+2) ≠ q := by
      intro he
      rw [st, step, he, Function.update_self] at hf
      exact Nat.mul_ne_zero (by omega : n+2 ≠ 0) (by omega : q ≠ 0) hf
    rw [st, step, Function.update_of_ne missed.symm] at hf
    apply ih (by omega) _ (by omega)
    unfold fill at hf
    split at hf
    · rwa [Function.update_of_ne (show q ≠ n+2 by omega)] at hf
    · exact hf

theorem bound {q : ℕ}
    (source : ∀ {n x : ℕ}, n + 1 < x → st n x ≠ 0 →
      ∃ i : ℕ, 2 ≤ i ∧ i ≤ n + 1 ∧ a i = x ∧ st n x = i*x)
    (forced : ∀ {k : ℕ}, 2 ≤ k → st (k-2) k ≠ 0 →
      ∃ i : ℕ, 2 ≤ i ∧ i < k ∧ a i = k ∧ a k = i*k)
    (hq : 2 ≤ q) (hf : st (q-2) q = 0) (hr : q+2 < 600*600 ∨ a q < 600*600)
    (sep : ∀ i j : ℕ, 2 ≤ i → i < 600 → 2 ≤ j → j < 600 → i*a i+1 ≠ j*a j) :
    a q ≤ q+2 := by
  by_contra bad
  have witness (x : ℕ) (lo : q < x) (hi : x ≤ q+2) :
      ∃ i : ℕ, 2 ≤ i ∧ i < 600 ∧ i*a i = x := by
    have occupied : st (q-2) x ≠ 0 := by
      intro free
      exact bad ((free_le hq lo hf free).trans hi)
    obtain ⟨k, hk, hk', ha, _⟩ := source (by omega : q-2+1 < x) occupied
    have nz : st (k-2) k ≠ 0 := by
      intro free
      have prev := empty_before (by omega : q-2+1 < q) hf (by omega : k-2 ≤ q-2)
      have hu := free_le hk (by omega : k < q) free prev
      omega
    obtain ⟨i, hi', hik, he, prod⟩ := forced hk nz
    refine ⟨i, hi', ?_, by rw [he, ← prod, ha]⟩
    by_contra large
    have lower := Nat.mul_le_mul (by omega : 600 ≤ i) (by omega : 600 ≤ k)
    omega
  obtain ⟨i, hi, hi', ei⟩ := witness (q+1) (by omega) (by omega)
  obtain ⟨j, hj, hj', ej⟩ := witness (q+2) (by omega) le_rfl
  exact sep i j hi hi' hj hj' (by rw [ei, ej])

end FreeSeed

namespace SeedChecks
open OMA.S_oeis_a381464

private def chosen (v : ℕ → ℕ) (k r : ℕ) : Prop :=
  k < r ∧ (v k = r ∨ (v k = 0 ∧
    ((r = k+1 ∧ v (k+1) = 0) ∨ (r = k+2 ∧ v (k+1) ≠ 0 ∧ v (k+2) = 0))))

private instance (v : ℕ → ℕ) (k r : ℕ) : Decidable (chosen v k r) := by
  unfold chosen
  infer_instance

private def push (v : ℕ → ℕ) (k r : ℕ) (i : ℕ) :=
  if i = r then k*r else if i = k then r else v i

private theorem advance {v : ℕ → ℕ} {k r : ℕ} (h : chosen v k r) :
    step v k = push v k r ∧ step v k k = r := by
  obtain ⟨lt,h⟩ := h
  have f : fill v k = Function.update v k r := by
    rcases h with eq | ⟨free,u⟩
    · have nz : v k ≠ 0 := by omega
      rw [fill, if_neg nz, ← eq, Function.update_eq_self]
    let S := {t : ℕ | 1 ≤ t ∧ v (k+t) = 0}
    have mk : r-k ∈ S := by
      change 1 ≤ r-k ∧ v (k+(r-k)) = 0
      rw [Nat.add_sub_of_le lt.le]
      rcases u with ⟨e,z⟩ | ⟨e,_,z⟩ <;> exact ⟨by omega,e.symm ▸ z⟩
    have lo : r-k ≤ sInf S := by
      have ok : 1 ≤ sInf S ∧ v (k+sInf S) = 0 := Nat.sInf_mem ⟨_,mk⟩
      rcases u with ⟨e,_⟩ | ⟨e,nz,_⟩
      · omega
      have ne : sInf S ≠ 1 := fun he => nz (he ▸ ok.2)
      omega
    have hi : sInf S ≤ r-k := Nat.sInf_le mk
    rw [fill, if_pos free]
    change Function.update v k (k+sInf S) = _
    rw [show k+sInf S = r by omega]
  have u : step v k = push v k r := by
    rw [step, f, Function.update_self]
    funext i
    by_cases ei : i = r
    · subst i
      simp [push]
    by_cases ek : i = k
    · subst i
      simp [push,ei]
    simp [push,ei,ek]
  exact ⟨u,by rw [u]; simp [push,lt.ne]⟩

/- The list stores the unprocessed positions up to 601, starting at k.
Only these can be queried when checking an offset of at most two. -/
private def get : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::_, 0 => x
  | _::xs, j+1 => get xs j

private def put : ℕ → ℕ → List ℕ → List ℕ
  | 0, x, xs => x :: xs.tail
  | j+1, x, xs => get xs 0 :: put j x xs.tail

private theorem get_put (j x : ℕ) (xs : List ℕ) (i : ℕ) :
    get (put j x xs) i = if i=j then x else get xs i := by
  induction j generalizing xs i with
  | zero =>
    cases i with
    | zero => simp [put,get]
    | succ i => cases xs <;> simp [put,get]
  | succ j ih =>
    cases i with
    | zero => simp [put,get]
    | succ i =>
      rw [put,get,ih]
      cases xs <;> simp [get]

private def window (xs : List ℕ) (k i : ℕ) := get xs (i-k)

private def shift (xs : List ℕ) (k r : ℕ) :=
  if r ≤ 601 then put (r-(k+1)) (k*r) xs.tail else xs.tail

private def valid (xs : List ℕ) (k : ℕ) : Prop :=
  ∀ i, k ≤ i → i ≤ 601 → window xs k i = st (k-2) i

private theorem next_row {k r : ℕ} {xs : List ℕ} (lo : 2 ≤ k) (hi : k < 600)
    (h : valid xs k) (hc : chosen (window xs k) k r) :
    a k = r ∧ valid (shift xs k r) (k+1) := by
  have c : chosen (st (k-2)) k r := by
    unfold chosen at hc ⊢
    rw [h k le_rfl (by omega),h (k+1) (by omega) (by omega),h (k+2) (by omega) (by omega)] at hc
    exact hc
  obtain ⟨update,term⟩ := advance c
  have stp : st (k-1) = step (st (k-2)) k := by
    rw [show k-1 = k-2+1 by omega, st, show k-2+2 = k by omega]
  refine ⟨by rw [a,stp,term], ?_⟩
  intro i il iu
  have back : get xs.tail (i-(k+1)) = st (k-2) i := by
    rw [← h i (by omega) iu,window,show i-k=i-(k+1)+1 by omega]
    cases xs <;> simp [get]
  have kr := c.1
  change window _ _ _ = st (k+1-2) i
  rw [show k+1-2=k-1 by omega,stp,update,push,if_neg (show i ≠ k by omega)]
  unfold window shift
  split
  · rw [get_put,back]
    split <;> split <;> first | rfl | omega
  · rw [back,if_neg (by omega : i ≠ r)]

private theorem initial : valid [] 2 := by
  intro i h _
  simp [window,get,st,show i ≠ 1 by omega]

private def arrange : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs => xs
  | n+1, xs =>
    if xs.isEmpty then [] else
    let b := (xs[xs.length/2]?.getD (0,0)).1
    arrange n (xs.filter fun p => decide (p.1 < b)) ++
      (xs.filter fun p => decide (p.1 = b)) ++
      arrange n (xs.filter fun p => decide (b < p.1))

private theorem arrange_mem {x : ℕ × ℕ} {xs : List (ℕ × ℕ)} (n : ℕ) (h : x ∈ xs) :
    x ∈ arrange n xs := by
  induction n generalizing xs with
  | zero => exact h
  | succ n ih =>
    have ne : xs.isEmpty = false := by cases xs <;> simp_all
    rw [arrange, ne, if_neg (by decide : (false : Bool) ≠ true)]
    let b := (xs[xs.length/2]?.getD (0,0)).1
    simp only [List.mem_append]
    rcases lt_trichotomy x.1 b with lt | eq | gt
    · exact .inl (.inl (ih (List.mem_filter.mpr ⟨h, decide_eq_true lt⟩)))
    · exact .inl (.inr (List.mem_filter.mpr ⟨h, decide_eq_true eq⟩))
    · exact .inr (ih (List.mem_filter.mpr ⟨h, decide_eq_true gt⟩))

private def cubic (s q : ℕ) := q*(q+s)^2

private def trapped (s b n : ℕ) : Bool :=
  decide (cubic s b < n ∧ n < cubic s (b+1))

private theorem absent {s b n : ℕ} (h : trapped s b n = true) (q : ℕ) : n ≠ cubic s q := by
  have e : cubic s b < n ∧ n < cubic s (b+1) := of_decide_eq_true h
  have mono : ∀ {x y : ℕ}, x ≤ y → cubic s x ≤ cubic s y := fun {_ _} le =>
    Nat.mul_le_mul le (Nat.pow_le_pow_left (Nat.add_le_add_right le _) _)
  rcases le_or_gt q b with lo | hi
  · exact (lt_of_le_of_lt (mono lo) e.1).ne'
  · exact (lt_of_lt_of_le e.2 (mono (show b+1 ≤ q from hi))).ne

private def scores : List (ℕ × ℕ × ℕ) → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | (r,_,_)::ys, k => (r*(k*r)^2,k) :: scores ys (k+1)

private def cols : List (ℕ × ℕ × ℕ) → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | (r,_,_)::ys, k => (k*r,k) :: cols ys (k+1)

private def states : List (ℕ × ℕ × ℕ) → ℕ → List ℕ → Bool
  | [], _, _ => true
  | (r,b,c)::ys, k, v =>
    decide (chosen (window v k) k r) && trapped 1 b (r*(k*r)^2) &&
    trapped 2 c (r*(k*r)^2) && states ys (k+1) (shift v k r)

private def rs : List (ℕ × ℕ × ℕ) :=
  [ (3,4,3), (6,11,11), (5,11,11), (20,57,57), (18,58,58), (8,28,27), (56,223,222),
    (10,42,41), (90,417,416), (12,58,58), (132,691,690), (14,76,76), (182,1056,1055), (16,96,95),
    (240,1523,1522), (19,124,124), (108,741,740), (323,2299,2298), (100,736,735), (22,166,166), (462,3626,3626),
    (24,193,192), (552,4592,4591), (26,221,220), (650,5703,5703), (28,251,250), (756,6970,6969), (30,282,281),
    (870,8399,8398), (32,315,314), (992,9998,9997), (34,349,348), (1122,11774,11774), (36,384,383), (1260,13736,13736),
    (38,421,420), (1406,15891,15890), (40,459,458), (1560,18245,18244), (42,498,498), (1722,20805,20805), (44,539,538),
    (1892,23580,23579), (46,581,580), (2070,26574,26573), (48,624,623), (2256,29795,29795), (50,668,668), (2450,33250,33250),
    (52,714,713), (2652,36946,36945), (54,761,760), (2862,40887,40886), (57,823,823), (448,6556,6556), (3135,46431,46431),
    (59,883,882), (3422,51861,51860), (61,934,933), (3660,56714,56714), (63,986,985), (3906,61842,61841), (65,1039,1038),
    (4160,67250,67250), (67,1093,1092), (4422,72945,72944), (69,1148,1148), (4692,78932,78931), (71,1205,1204), (4970,85216,85216),
    (73,1262,1262), (5256,91805,91804), (75,1321,1320), (5550,98703,98702), (77,1380,1380), (5852,105916,105915), (79,1441,1440),
    (6162,113449,113449), (81,1503,1502), (6480,121309,121309), (83,1565,1565), (6806,129501,129500), (85,1629,1628), (7140,138030,138029),
    (87,1694,1693), (7482,146902,146901), (89,1760,1759), (7832,156122,156121), (900,18074,18073), (92,1860,1859), (8372,170615,170615),
    (94,1928,1928), (8742,180728,180728), (96,1998,1997), (9120,191208,191207), (98,2068,2067), (9506,202060,202059), (101,2160,2160),
    (2000,43088,43087), (9999,216855,216854), (103,2247,2247), (10506,230848,230848), (105,2321,2320), (10920,243041,243041), (107,2395,2395),
    (11342,255629,255628), (1944,44086,44085), (110,2509,2508), (11990,275262,275261), (112,2586,2585), (12432,288858,288857), (114,2663,2663),
    (12882,302867,302866), (116,2742,2741), (13340,317292,317292), (118,2822,2821), (13806,332140,332139), (120,2902,2901), (14280,347414,347414),
    (122,2983,2983), (14762,363120,363119), (124,3066,3065), (15252,379263,379262), (126,3149,3148), (15750,395846,395845), (128,3233,3232),
    (16256,412875,412875), (130,3318,3317), (16770,430356,430355), (133,3429,3429), (1584,41064,41063), (17423,453966,453965), (135,3534,3533),
    (18090,476058,476057), (137,3622,3621), (18632,495152,495152), (139,3711,3710), (19182,514718,514717), (141,3800,3800), (19740,534760,534759),
    (143,3891,3890), (20306,555283,555282), (145,3982,3982), (20880,576291,576290), (147,4075,4074), (21462,597789,597788), (149,4168,4167),
    (22052,619781,619780), (151,4262,4261), (22650,642272,642271), (153,4356,4356), (23256,665266,665265), (155,4452,4451), (23870,688768,688767),
    (157,4549,4548), (24492,712782,712781), (159,4646,4645), (25122,737313,737312), (161,4744,4743), (25760,762364,762363), (163,4843,4842),
    (26406,787941,787940), (165,4942,4942), (27060,814048,814047), (167,5043,5042), (27722,840688,840688), (169,5144,5144), (28392,867867,867866),
    (171,5246,5246), (29070,895589,895588), (173,5349,5349), (29756,923857,923856), (175,5453,5452), (30450,952677,952676), (177,5558,5557),
    (31152,982051,982051), (179,5663,5662), (31862,1011986,1011985), (181,5769,5768), (32580,1042485,1042484), (2548,81829,81828), (184,5930,5929),
    (33672,1089299,1089298), (186,6038,6037), (34410,1121225,1121225), (188,6147,6146), (35156,1153730,1153730), (190,6256,6256), (35910,1186818,1186817),
    (192,6367,6366), (36672,1220492,1220492), (194,6478,6477), (37442,1254757,1254757), (196,6590,6589), (38220,1289618,1289617), (198,6702,6702),
    (39006,1325077,1325076), (200,6816,6815), (39800,1361140,1361139), (202,6930,6929), (40602,1397809,1397809), (204,7045,7044), (41412,1435091,1435090),
    (206,7161,7160), (42230,1472987,1472986), (208,7277,7277), (43056,1511503,1511502), (210,7395,7394), (43890,1550642,1550641), (212,7513,7512),
    (44732,1590408,1590407), (214,7631,7631), (45582,1630806,1630805), (216,7751,7750), (46440,1671839,1671838), (218,7871,7870), (47306,1713511,1713510),
    (220,7992,7991), (48180,1755827,1755826), (222,8114,8113), (49062,1798789,1798789), (224,8236,8235), (49952,1842403,1842402), (226,8359,8359),
    (50850,1886672,1886671), (228,8483,8483), (51756,1931599,1931598), (230,8608,8607), (52670,1977189,1977189), (232,8733,8732), (53592,2023446,2023446),
    (234,8859,8859), (54522,2070374,2070373), (236,8986,8985), (55460,2117976,2117975), (238,9114,9113), (56406,2166256,2166255), (241,9280,9280),
    (3840,148298,148297), (57599,2230622,2230622), (243,9435,9435), (58806,2289948,2289947), (245,9565,9565), (59780,2340632,2340631), (247,9696,9696),
    (60762,2392011,2392010), (249,9828,9827), (61752,2444089,2444089), (251,9960,9959), (62750,2496870,2496870), (253,10093,10092), (63756,2550358,2550358),
    (255,10226,10226), (64770,2604557,2604556), (257,10360,10360), (65792,2659469,2659469), (259,10495,10495), (66822,2715100,2715099), (261,10631,10630),
    (67860,2771452,2771451), (263,10767,10767), (68906,2828529,2828529), (265,10904,10904), (69960,2886336,2886335), (267,11042,11041), (71022,2944875,2944875),
    (269,11181,11180), (72092,3004151,3004150), (271,11320,11319), (73170,3064167,3064166), (273,11459,11459), (74256,3124927,3124926), (275,11600,11599),
    (75350,3186434,3186433), (277,11741,11740), (76452,3248692,3248691), (279,11883,11882), (77562,3311705,3311704), (281,12025,12025), (78680,3375476,3375476),
    (283,12169,12168), (79806,3440010,3440009), (285,12313,12312), (80940,3505309,3505308), (287,12457,12456), (82082,3571377,3571377), (289,12602,12602),
    (83232,3638218,3638218), (291,12748,12748), (84390,3705836,3705835), (293,12895,12894), (85556,3774233,3774233), (295,13042,13041), (86730,3843415,3843414),
    (297,13190,13189), (87912,3913383,3913382), (299,13339,13338), (89102,3984142,3984141), (301,13488,13487), (90300,4055695,4055694), (303,13638,13637),
    (91506,4128046,4128045), (305,13788,13788), (92720,4201198,4201198), (307,13940,13939), (93942,4275156,4275155), (309,14091,14091), (95172,4349921,4349921),
    (311,14244,14243), (96410,4425499,4425498), (313,14397,14397), (97656,4501892,4501891), (315,14551,14550), (98910,4579104,4579103), (317,14706,14705),
    (100172,4657138,4657137), (319,14861,14860), (101442,4735998,4735997), (321,15017,15016), (102720,4815687,4815686), (324,15220,15219), (6137,288906,288905),
    (104328,4921500,4921499), (326,15409,15408), (105950,5018562,5018561), (328,15567,15566), (107256,5101181,5101180), (330,15726,15725), (108570,5184645,5184644),
    (332,15885,15884), (109892,5268958,5268957), (334,16045,16045), (111222,5354122,5354121), (336,16206,16205), (112560,5440141,5440141), (338,16367,16366),
    (113906,5527019,5527019), (340,16529,16528), (115260,5614759,5614759), (342,16692,16691), (116622,5703365,5703364), (344,16855,16854), (117992,5792839,5792838),
    (346,17019,17018), (119370,5883185,5883184), (348,17183,17182), (120756,5974407,5974406), (350,17348,17348), (122150,6066508,6066507), (352,17514,17513),
    (123552,6159491,6159490), (354,17680,17680), (124962,6253359,6253359), (356,17847,17847), (126380,6348117,6348117), (358,18015,18014), (127806,6443767,6443767),
    (360,18183,18183), (129240,6540313,6540312), (362,18352,18351), (130682,6637758,6637757), (364,18522,18521), (132132,6736105,6736104), (366,18692,18691),
    (133590,6835358,6835357), (368,18862,18862), (135056,6935520,6935519), (370,19034,19033), (136530,7036594,7036593), (372,19206,19205), (138012,7138584,7138583),
    (374,19378,19378), (139502,7241493,7241492), (376,19552,19551), (141000,7345324,7345323), (378,19725,19725), (142506,7450080,7450080), (380,19900,19899),
    (144020,7555765,7555765), (382,20075,20074), (145542,7662383,7662382), (384,20251,20250), (147072,7769936,7769935), (386,20427,20426), (148610,7878427,7878426),
    (388,20604,20603), (150156,7987860,7987859), (390,20781,20781), (151710,8098238,8098238), (392,20959,20959), (153272,8209565,8209564), (394,21138,21137),
    (154842,8321843,8321842), (396,21317,21317), (156420,8435076,8435076), (398,21497,21497), (158006,8549267,8549267), (400,21678,21677), (159600,8664420,8664419),
    (402,21859,21858), (161202,8780537,8780536), (404,22041,22040), (162812,8897622,8897621), (406,22223,22223), (164430,9015677,9015677), (408,22406,22405),
    (166056,9134707,9134706), (410,22590,22589), (167690,9254714,9254714), (412,22774,22773), (169332,9375702,9375701), (414,22959,22958), (170982,9497673,9497673),
    (416,23144,23143), (172640,9620632,9620631), (418,23330,23329), (174306,9744580,9744580), (420,23516,23516), (175980,9869522,9869521), (422,23703,23703),
    (177662,9995460,9995460), (424,23891,23891), (179352,10122398,10122397), (426,24080,24079), (181050,10250339,10250338), (428,24268,24268), (182756,10379285,10379284),
    (430,24458,24457), (184470,10509241,10509240), (432,24648,24647), (186192,10640208,10640208), (434,24839,24838), (187922,10772191,10772191), (436,25030,25029),
    (189660,10905193,10905192), (438,25222,25221), (191406,11039216,11039216), (440,25414,25413), (193160,11174264,11174264), (442,25607,25607), (194922,11310340,11310339),
    (444,25801,25800), (196692,11447447,11447446), (446,25995,25994), (198470,11585588,11585587), (449,26248,26247), (25088,1468873,1468873), (200703,11768417,11768416),
    (451,26483,26482), (202950,11935484,11935484), (453,26679,26678), (204756,12077269,12077268), (455,26876,26875), (206570,12220101,12220101), (457,27073,27073),
    (208392,12363985,12363984), (459,27271,27271), (210222,12508923,12508922), (461,27470,27469), (212060,12654918,12654917), (10164,607424,607423), (464,27769,27768),
    (214832,12875900,12875899), (466,27969,27968), (216690,13024551,13024551), (468,28169,28168), (218556,13174271,13174270), (470,28370,28370), (220430,13325062,13325061),
    (472,28572,28571), (222312,13476927,13476926), (474,28774,28773), (224202,13629869,13629868), (476,28977,28976), (226100,13783891,13783890), (478,29180,29180),
    (228006,13938996,13938996), (480,29384,29384), (229920,14095188,14095187), (482,29589,29588), (231842,14252469,14252468), (484,29794,29793), (233772,14410842,14410842),
    (486,29999,29999), (235710,14570311,14570310), (488,30206,30205), (237656,14730878,14730877), (490,30412,30412), (239610,14892546,14892546), (492,30620,30619),
    (241572,15055319,15055318), (494,30828,30827), (243542,15219199,15219199), (496,31036,31036), (245520,15384190,15384189), (498,31245,31245), (247506,15550294,15550293),
    (500,31455,31454), (249500,15717514,15717513), (502,31665,31664), (251502,15885854,15885853), (504,31876,31875), (253512,16055316,16055315), (506,32087,32086),
    (255530,16225903,16225902), (508,32299,32298), (257556,16397619,16397618), (510,32511,32511), (259590,16570466,16570465), (512,32724,32723), (261632,16744447,16744446),
    (514,32938,32937), (263682,16919565,16919565), (516,33152,33151), (265740,17095824,17095823), (518,33366,33366), (267806,17273226,17273225), (520,33581,33581),
    (269880,17451774,17451773), (522,33797,33797), (271962,17631470,17631470), (524,34013,34013), (274052,17812319,17812319), (526,34230,34230), (276150,17994323,17994322),
    (528,34448,34447), (278256,18177485,18177484), (530,34666,34665), (280370,18361807,18361807), (532,34884,34883), (282492,18547294,18547293), (534,35103,35102),
    (284622,18733947,18733946), (536,35323,35322), (286760,18921769,18921768), (538,35543,35542), (288906,19110764,19110763), (540,35763,35763), (291060,19300935,19300934),
    (542,35985,35984), (293222,19492283,19492283), (544,36206,36206), (295392,19684813,19684813), (546,36429,36428), (297570,19878528,19878527), (548,36651,36651),
    (299756,20073429,20073428), (550,36875,36874), (301950,20269520,20269520), (553,37166,37165), (13248,891475,891474), (304703,20528638,20528637), (555,37436,37435),
    (307470,20764973,20764973), (557,37661,37660), (309692,20965252,20965252), (559,37887,37886), (311922,21166734,21166733), (561,38113,38112), (314160,21369422,21369421),
    (563,38340,38339), (316406,21573318,21573318), (565,38567,38567), (318660,21778426,21778426), (567,38795,38795), (320922,21984749,21984748), (569,39024,39023),
    (323192,22192289,22192288), (571,39253,39252), (325470,22401049,22401048), (573,39483,39482), (327756,22611032,22611031), (575,39713,39712), (330050,22822241,22822240),
    (577,39943,39943), (332352,23034678,23034678), (579,40175,40174), (334662,23248348,23248347), (581,40406,40406), (336980,23463251,23463251), (583,40639,40638),
    (339306,23679392,23679392), (585,40871,40871), (341640,23896774,23896773), (587,41105,41104), (343982,24115398,24115397), (589,41338,41338), (346332,24335268,24335267),
    (591,41573,41572), (348690,24556386,24556386), (593,41808,41807), (351056,24778757,24778756), (595,42043,42043), (353430,25002381,25002380), (597,42279,42279),
    (355812,25227262,25227262), (599,42516,42515), (358202,25453404,25453403) ]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem evaluated : states rs 2 [] = true := by decide +kernel

private theorem locate (ys : List (ℕ × ℕ × ℕ)) (k : ℕ) (lo : 2 ≤ k) (hi : k+ys.length ≤ 600)
    (xs : List ℕ) (h : valid xs k) (ok : states ys k xs = true)
    (j : ℕ) (jl : k ≤ j) (ju : j < k+ys.length) :
    (j*a j,j) ∈ cols ys k ∧ (a j*(j*a j)^2,j) ∈ scores ys k ∧
      ∀ q : ℕ, a j * (j*a j)^2 ≠ q*(q+1)^2 ∧ a j * (j*a j)^2 ≠ q*(q+2)^2 := by
  induction ys generalizing k xs with
  | nil => simp at ju; omega
  | cons row ys ih =>
    obtain ⟨r,b,c⟩ := row
    simp only [states, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [List.length_cons] at hi ju
    obtain ⟨⟨⟨choice,hb⟩,hc⟩,tail⟩ := ok
    obtain ⟨ha,hn⟩ := next_row lo (by omega) h choice
    rw [cols, scores, List.mem_cons, List.mem_cons]
    rcases jl.eq_or_lt with eq | lt
    · subst j
      rw [ha]
      exact ⟨.inl rfl, .inl rfl, fun q => ⟨absent hb q, absent hc q⟩⟩
    · obtain ⟨mem,sc,other⟩ := ih (k+1) (by omega) (by omega) _ hn tail (by omega) (by omega)
      exact ⟨.inr mem,.inr sc,other⟩

private def orderedBy (x y : ℕ × ℕ) : Prop := x.1+1 < y.1

private instance : DecidableRel orderedBy := fun x y => inferInstanceAs (Decidable (x.1+1 < y.1))

private instance : Trans orderedBy orderedBy orderedBy :=
  ⟨fun h u => Nat.lt_trans h (Nat.lt_trans (Nat.lt_succ_self _) u)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem ordered :
    (arrange 40 (cols rs 2)).IsChain orderedBy := by decide +kernel

theorem gaps (i : ℕ) (lo : 2 ≤ i) (hi : i < 600) (q : ℕ) :
    a i * (i*a i)^2 ≠ q*(q+1)^2 ∧ a i * (i*a i)^2 ≠ q*(q+2)^2 := by
  have len : rs.length = 598 := by decide +kernel
  exact (locate rs 2 le_rfl (by omega) [] initial evaluated i lo (by omega)).2.2 q

theorem separate (i j : ℕ) (li : 2 ≤ i) (hi : i < 600) (lj : 2 ≤ j) (hj : j < 600) :
    i*a i+1 ≠ j*a j := by
  have len : rs.length = 598 := by decide +kernel
  have mem := locate rs 2 le_rfl (by omega) [] initial evaluated
  have u := arrange_mem 40 (mem i li (by omega)).1
  have v := arrange_mem 40 (mem j lj (by omega)).1
  let rel := fun (x y : ℕ × ℕ) => x.1+1 ≠ y.1
  have all := ordered.pairwise
  have fwd : List.Pairwise rel (arrange 40 (cols rs 2)) :=
    all.imp fun {_ _} h => Nat.ne_of_lt h
  have rev : List.Pairwise (flip rel) (arrange 40 (cols rs 2)) := by
    refine all.imp ?_
    intro x y h
    change x.1+1 < y.1 at h
    change y.1+1 ≠ x.1
    omega
  have diag : ∀ x ∈ arrange 40 (cols rs 2), rel x x := by
    intro x _
    exact Nat.succ_ne_self x.1
  exact List.Pairwise.forall_of_forall_of_flip diag fwd rev u v

private def increasing (x y : ℕ × ℕ) : Prop := x.1 < y.1

private instance : DecidableRel increasing := fun x y => inferInstanceAs (Decidable (x.1 < y.1))

private instance : Trans increasing increasing increasing :=
  ⟨fun h u => Nat.lt_trans h u⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem scores_sorted :
    (arrange 40 (scores rs 2)).IsChain increasing := by decide +kernel

theorem distinct (i j : ℕ) (li : 2 ≤ i) (hi : i < 600) (lj : 2 ≤ j) (hj : j < 600)
    (eq : a i * (i*a i)^2 = a j * (j*a j)^2) : i = j := by
  have len : rs.length = 598 := by decide +kernel
  have mem := locate rs 2 le_rfl (by omega) [] initial evaluated
  have u := arrange_mem 40 (mem i li (by omega)).2.1
  have v := arrange_mem 40 (mem j lj (by omega)).2.1
  let rel := fun (x y : ℕ × ℕ) => x.1 = y.1 → x.2 = y.2
  have all := scores_sorted.pairwise
  have fwd : List.Pairwise rel (arrange 40 (scores rs 2)) :=
    all.imp fun {_ _} h bad => False.elim ((Nat.ne_of_lt h) bad)
  have rev : List.Pairwise (flip rel) (arrange 40 (scores rs 2)) :=
    all.imp fun {_ _} h bad => False.elim ((Nat.ne_of_lt h) bad.symm)
  exact List.Pairwise.forall_of_forall_of_flip (fun _ _ _ => rfl) fwd rev u v eq

end SeedChecks

namespace SeedFinal
open OMA.S_oeis_a381464

theorem product_eq {v q r t d : ℕ} (hq : q = d*(t/r.gcd t)^2)
    (hv : v = d*(r/r.gcd t)^2) : v*t^2 = q*r^2 := by
  calc
    v*t^2 = v*((t/r.gcd t)*r.gcd t)^2 := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_right r t)]
    _ = q*((r/r.gcd t)*r.gcd t)^2 := by
      rw [hq, hv, Nat.mul_pow, Nat.mul_pow, Nat.mul_assoc d,
        Nat.mul_assoc d ((t/r.gcd t)^2), Nat.mul_left_comm ((r/r.gcd t)^2)]
    _ = q*r^2 := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left r t)]

theorem separate_scores {v q r t : ℕ} (hv' : 2 ≤ v) (hv : v ≤ 600)
    (hvq : v < q) (hqr : q < r) (hrt : r < t) (ha : a q = r) (hb : a v = t) :
    v*t^2 ≠ q*r^2 := by
  intro he
  by_cases hf : st (v-2) v = 0
  · have h := FreeSeed.bound SeedSource.source SeedSource.forced hv' hf
      (.inl (by omega)) SeedChecks.separate
    omega
  obtain ⟨i, hi, hiv, hai, hav⟩ := SeedSource.forced hv' hf
  have hi' : i < 600 := by omega
  have hit : i*v = t := hav.symm.trans hb
  have hr : r < 600*600 := by
    apply Nat.lt_trans hrt
    rw [← hit]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hi' (by omega))
      (Nat.mul_le_mul_left 600 hv)
  have hx : a i * (i*a i)^2 = q*r^2 := by
    rw [hai, hit]
    exact he
  have hq : 2 ≤ q := by omega
  by_cases hg : st (q-2) q = 0
  · have hh := FreeSeed.bound SeedSource.source SeedSource.forced hq hg
      (.inr (ha.symm ▸ hr)) SeedChecks.separate
    rcases (show r = q+1 ∨ r = q+2 by omega) with h | h
    · exact (SeedChecks.gaps i hi hi' q).1 (by rw [hx, h])
    · exact (SeedChecks.gaps i hi hi' q).2 (by rw [hx, h])
  obtain ⟨j, hj, hjq, haj, haq⟩ := SeedSource.forced hq hg
  have hjr : j*q = r := haq.symm.trans ha
  have hj' : j < 600 := by
    by_contra hn
    have hl : 600*600 ≤ j*q := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hij := SeedChecks.distinct i j hi hi' hj hj' (by rw [haj, hjr, hx])
  subst j
  exact hvq.ne (hai.symm.trans haj)

end SeedFinal

theorem OMA.solution : OMA.R_oeis_a381464_R1_H2_R1_H2_R1.H1 := by
  intro v q r t d _ hu _ hqr hrt hv _ ha _ hb _ hprod _ hq he
  have hvq : v < q := by
    by_contra h
    exact hprod.not_ge (Nat.mul_le_mul (Nat.le_of_not_gt h) hrt.le)
  exact SeedFinal.separate_scores hv hu hvq hqr hrt ha hb (SeedFinal.product_eq hq he)
