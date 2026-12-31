import OMAReductions.R_oeis_a124129_R1_H2_R1

-- Reduction oeis-a124129.R1.H2.R1.H1.R2 of step oeis-a124129.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

/-!
Write m = n(n+1). A pair of primes r ≤ m < t with t ≤ r+n suffices by
consecutivity. For 6 ≤ n ≤ 512 the table below supplies such pairs.
Each entry has its size and its gcd with n! checked by the kernel.

For larger n use the interval (p,p+n]. Sieve out the prime factors whose
cube is at most n. If there were no prime, every survivor would be covered by
one of three sets. Strip the least prime factor repeatedly to obtain

* a prime cofactor after one division,
* a prime cofactor after two divisions, with multiplicities allowed, or
* four factors, each at most n, with no need to test the fourth for primality.

In the last case the first three factors have product at least n+1 and every
integer considered is below (n+1)^2. Counting distinct products avoids any
multiplicity loss in this case. The two sums use only prime counts on
quotients. All four estimates are open. Their constants are in units of
n divided by the integer base-two logarithm of n. The lower bound is strict
because 127 + 58 + 12 = 197.
-/

namespace OMA.R_oeis_a124129_R1_H2_R1_H1_R2

open Finset

/-- Lower sieve bound. Only divisibility by primes up to the cube root of n matters. -/
def H1 : Prop :=
  ∀ n p : ℕ, 512 < n → n^2 < p → p ≤ n^2+n → p.Prime → p % 4 = 3 →
    (∀ r : ℕ, p < r → r ≤ n^2+n → ¬r.Prime) →
    197 * n < 100 * Nat.log 2 n * ((Ioc p (p+n)).filter (fun x => n < x.minFac^3)).card

/-- Average upper bound for primes in the quotient intervals indexed by one prime. -/
def H2 : Prop :=
  ∀ n p : ℕ, 512 < n → n^2 < p → p ≤ n^2+n → p.Prime → p % 4 = 3 →
    (∀ r : ℕ, p < r → r ≤ n^2+n → ¬r.Prime) →
    let A := (Icc 2 n).filter (fun a => a.Prime ∧ n < a^3)
    100 * Nat.log 2 n * (∑ a ∈ A, (((p+n)/a).primeCounting - (p/a).primeCounting)) ≤ 127 * n

/-- Two prime indices. The lower endpoint enforces that the last prime is at least b. -/
def H3 : Prop :=
  ∀ n p : ℕ, 512 < n → n^2 < p → p ≤ n^2+n → p.Prime → p % 4 = 3 →
    (∀ r : ℕ, p < r → r ≤ n^2+n → ¬r.Prime) →
    let A := (Icc 2 n).filter (fun a => a.Prime ∧ n < a^3)
    100 * Nat.log 2 n *
      (∑ a ∈ A, ∑ b ∈ A.filter (fun b => a ≤ b),
      (((p+n)/(a*b)).primeCounting - (max (p/(a*b)) (b-1)).primeCounting)) ≤ 58 * n

/-- Count distinct products of four small sifted integers, allowing repetitions. -/
def H4 : Prop :=
  ∀ n p : ℕ, 512 < n → n^2 < p → p ≤ n^2+n → p.Prime → p % 4 = 3 →
    (∀ r : ℕ, p < r → r ≤ n^2+n → ¬r.Prime) →
    let B := (Icc 2 n).filter (fun b => n < b.minFac^3)
    let B₂ := image₂ (· * ·) B B
    100 * Nat.log 2 n * (Ioc p (p+n) ∩ image₂ (· * ·) B₂ B₂).card ≤ 12 * n

lemma via_witness {n p q r : ℕ} (hnp : n^2 < p) (hmq : n^2+n < q)
    (hgap : ∀ x : ℕ, p < x → x < q → ¬ x.Prime)
    (hr : r.Prime) (hpr : p < r) (hrb : r ≤ p+n) :
    q - (n^2+n) ≤ p - n^2 := by
  have hqr : q ≤ r := le_of_not_gt fun h => hgap r hpr h hr
  omega

lemma via_pair {n p q r t : ℕ} (hnp : n^2 < p) (hpm : p ≤ n^2+n)
    (hmq : n^2+n < q) (hgap : ∀ x : ℕ, p < x → x < q → ¬ x.Prime)
    (hr : r.Prime) (hrm : r ≤ n^2+n) (ht : t.Prime) (hmt : n^2+n < t)
    (htr : t ≤ r+n) :
    q - (n^2+n) ≤ p - n^2 := by
  have hrp : r ≤ p := le_of_not_gt fun h => hgap r h (by omega) hr
  exact via_witness hnp hmq hgap ht (by omega) (by omega)

lemma coprime_prime {x n : ℕ} (hx : 1 < x) (hsq : x < (n+1)^2)
    (hc : Nat.gcd x n.factorial = 1) : x.Prime := by
  by_contra h
  have hd := Nat.minFac_prime (show x ≠ 1 by omega)
  have hb := Nat.minFac_sq_le_self (by omega : 0 < x) h
  have hle : x.minFac ≤ n := by
    by_contra! hn
    exact (Nat.pow_le_pow_left hn 2).not_gt (hb.trans_lt hsq)
  exact hd.not_dvd_one (hc ▸ Nat.dvd_gcd (Nat.minFac_dvd x) (hd.dvd_factorial.mpr hle))

lemma pair_cert {n p q : ℕ} (hnp : n^2 < p) (hpm : p ≤ n^2+n)
    (hmq : n^2+n < q) (hgap : ∀ x : ℕ, p < x → x < q → ¬ x.Prime)
    (h : ∃ r t : ℕ, 1 < r ∧ r ≤ n^2+n ∧ n^2+n < t ∧ t ≤ r+n ∧
        Nat.gcd r n.factorial = 1 ∧ Nat.gcd t n.factorial = 1) :
    q - (n^2+n) ≤ p - n^2 := by
  obtain ⟨r, t, hr, hrm, hmt, htr, hcr, hct⟩ := h
  have htop : (n+1)^2 = n^2+n+n+1 := by ring
  exact via_pair hnp hpm hmq hgap (coprime_prime hr (by omega) hcr)
    hrm (coprime_prime (by omega) (by omega) hct) hmt htr

/- Witnesses indexed by n starting at 6, checked against the actual cut. -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma finite_pairs {n : ℕ} (hn : 6 ≤ n) (hb : n ≤ 512) :
    ∃ r t : ℕ, 1 < r ∧ r ≤ n^2+n ∧ n^2+n < t ∧ t ≤ r+n ∧
        Nat.gcd r n.factorial = 1 ∧ Nat.gcd t n.factorial = 1 := by
  let pairs : List (ℕ × ℕ) :=
    [(41,43), (53,59), (71,73), (89,97), (109,113), (131,137), (151,157), (181,191),
     (199,211), (239,241), (271,277), (293,307), (337,347), (379,383), (419,421), (461,463),
     (503,509), (547,557), (599,601), (647,653), (701,709), (751,757), (811,821), (863,877),
     (929,937), (991,997), (1051,1061), (1117,1123), (1187,1193), (1259,1277), (1327,1361), (1399,1409),
     (1481,1483), (1559,1567), (1637,1657), (1721,1723), (1801,1811), (1889,1901), (1979,1987), (2069,2081),
     (2161,2179), (2251,2267), (2351,2357), (2447,2459), (2549,2551), (2647,2657), (2753,2767), (2861,2879),
     (2969,2971), (3079,3083), (3191,3203), (3301,3307), (3413,3433), (3539,3541), (3659,3671), (3779,3793),
     (3889,3907), (4027,4049), (4159,4177), (4289,4297), (4421,4423), (4549,4561), (4691,4703), (4817,4831),
     (4969,4973), (5107,5113), (5237,5261), (5399,5407), (5531,5557), (5693,5701), (5851,5857), (5987,6007),
     (6151,6163), (6317,6323), (6473,6481), (6637,6653), (6803,6823), (6971,6977), (7129,7151), (7309,7321),
     (7481,7487), (7649,7669), (7829,7841), (8009,8011), (8179,8191), (8369,8377), (8543,8563), (8741,8747),
     (8929,8933), (9109,9127), (9311,9319), (9497,9511), (9697,9719), (9887,9901), (10099,10103), (10301,10303),
     (10501,10513), (10711,10723), (10909,10937), (11119,11131), (11329,11351), (11551,11579), (11743,11777), (11987,12007),
     (12203,12211), (12421,12433), (12653,12659), (12853,12889), (13109,13121), (13339,13367), (13567,13577), (13799,13807),
     (14033,14051), (14251,14281), (14519,14533), (14759,14767), (14983,15013), (15241,15259), (15497,15511), (15749,15761),
     (16001,16007), (16253,16267), (16493,16519), (16763,16787), (17029,17033), (17291,17293), (17551,17569), (17807,17827),
     (18089,18097), (18353,18367), (18617,18637), (18899,18911), (19181,19183), (19457,19463), (19739,19751), (20021,20023),
     (20297,20323), (20563,20593), (20879,20887), (21169,21179), (21433,21467), (21751,21757), (22051,22063), (22349,22367),
     (22643,22651), (22943,22961), (23251,23269), (23561,23563), (23869,23873), (24179,24181), (24481,24499), (24799,24809),
     (25121,25127), (25439,25447), (25759,25763), (26053,26083), (26399,26407), (26731,26737), (27059,27061), (27367,27397),
     (27701,27733), (28051,28057), (28387,28393), (28729,28751), (29063,29077), (29411,29423), (29753,29759), (30097,30103),
     (30449,30467), (30781,30803), (31151,31153), (31489,31511), (31859,31873), (32213,32233), (32579,32587), (32941,32957),
     (33301,33311), (33647,33679), (34039,34057), (34403,34421), (34781,34807), (35153,35159), (35531,35533), (35899,35911),
     (36277,36293), (36671,36677), (37049,37057), (37441,37447), (37813,37831), (38219,38231), (38611,38629), (38993,39019),
     (39397,39409), (39799,39821), (40193,40213), (40597,40609), (40993,41011), (41411,41413), (41813,41843), (42227,42239),
     (42641,42643), (43051,43063), (43457,43481), (43889,43891), (44293,44351), (44729,44741), (45139,45161), (45569,45587),
     (45989,46021), (46439,46441), (46867,46877), (47303,47309), (47741,47743), (48179,48187), (48619,48623), (49057,49069),
     (49499,49523), (49943,49957), (50387,50411), (50849,50857), (51287,51307), (51749,51767), (52201,52223), (52667,52673),
     (53129,53147), (53591,53593), (54049,54059), (54521,54539), (54983,55001), (55457,55469), (55931,55933), (56401,56417),
     (56873,56891), (57349,57367), (57839,57847), (58321,58337), (58789,58831), (59281,59333), (59779,59791), (60259,60271),
     (60761,60763), (61253,61261), (61751,61757), (62233,62273), (62743,62753), (63247,63277), (63743,63761), (64237,64271),
     (64763,64781), (65269,65287), (65789,65809), (66301,66337), (66821,66841), (67339,67343), (67853,67867), (68371,68389),
     (68903,68909), (69431,69439), (69959,69991), (70489,70501), (71011,71023), (71551,71563), (72091,72101), (72623,72643),
     (73141,73181), (73709,73721), (74231,74257), (74797,74821), (75347,75353), (75883,75913), (76441,76463), (77003,77017),
     (77557,77563), (78101,78121), (78653,78691), (79241,79259), (79801,79811), (80369,80387), (80933,80953), (81509,81517),
     (82073,82129), (82651,82657), (83231,83233), (83791,83813), (84389,84391), (84967,84977), (85549,85571), (86137,86143),
     (86729,86743), (87317,87323), (87911,87917), (88499,88513), (89101,89107), (89689,89753), (90289,90313), (90901,90907),
     (91499,91513), (92111,92119), (92717,92723), (93329,93337), (93941,93949), (94547,94559), (95153,95177), (95789,95791),
     (96401,96419), (97021,97039), (97651,97673), (98269,98297), (98909,98911), (99529,99551), (100169,100183), (100801,100811),
     (101429,101449), (102079,102101), (102701,102761), (103357,103387), (104003,104009), (104651,104659), (105277,105319), (105943,105953),
     (106591,106619), (107251,107269), (107903,107923), (108557,108571), (109229,109253), (109891,109897), (110543,110557), (111217,111227),
     (111871,111893), (112559,112571), (113227,113233), (113903,113909), (114577,114593), (115259,115279), (115933,115963), (116593,116639),
     (117281,117307), (117991,118033), (118673,118681), (119363,119389), (120049,120067), (120749,120763), (121447,121453), (122149,122167),
     (122849,122861), (123551,123553), (124249,124277), (124951,124979), (125669,125683), (126359,126397), (127081,127103), (127781,127807),
     (128521,128549), (129229,129263), (129959,129967), (130681,130687), (131381,131413), (132113,132137), (132859,132863), (133583,133597),
     (134293,134327), (135049,135059), (135787,135799), (136523,136531), (137251,137273), (138007,138041), (138739,138763), (139501,139511),
     (140249,140263), (140989,141023), (141731,141761), (142501,142529), (143261,143263), (144013,144031), (144779,144791), (145531,145543),
     (146299,146309), (147047,147073), (147827,147853), (148609,148627), (149381,149393), (150151,150169), (150929,150959), (151703,151717),
     (152461,152501), (153271,153277), (154043,154057), (154841,154849), (155627,155653), (156419,156421), (157211,157217), (158003,158009),
     (158791,158803), (159589,159617), (160397,160403), (161201,161221), (161999,162007), (162791,162821), (163613,163621), (164429,164431),
     (165233,165247), (166043,166063), (166871,166909), (167683,167711), (168499,168523), (169327,169339), (170141,170167), (170971,171007),
     (171803,171811), (172633,172643), (173431,173473), (174299,174311), (175141,175211), (175979,175991), (176819,176849), (177647,177677),
     (178501,178513), (179351,179357), (180181,180211), (181039,181061), (181891,181903), (182747,182773), (183611,183637), (184463,184477),
     (185327,185359), (186191,186211), (187049,187067), (187921,187927), (188779,188791), (189653,189661), (190529,190537), (191353,191413),
     (192271,192307), (193153,193163), (194027,194057), (194917,194933), (195791,195809), (196687,196699), (197573,197597), (198469,198479),
     (199357,199373), (200237,200257), (201151,201163), (202049,202061), (202949,202967), (203843,203857), (204751,204781), (205661,205663),
     (206551,206593), (207479,207481), (208391,208393), (209299,209311), (210209,210229), (211129,211151), (212057,212081), (212981,212987),
     (213901,213919), (214831,214849), (215753,215767), (216679,216703), (217619,217643), (218551,218579), (219491,219503), (220421,220447),
     (221327,221393), (222311,222317), (223253,223259), (224201,224209), (225149,225157), (226099,226103), (227027,227053), (227993,228013),
     (228961,228983), (229903,229937), (230873,230891), (231841,231859), (232801,232811), (233759,233777), (234733,234743), (235699,235723),
     (236681,236699), (237631,237673), (238627,238639), (239597,239611), (240589,240599), (241567,241589), (242551,242591), (243539,243553),
     (244529,244547), (245519,245521), (246511,246523), (247501,247519), (248483,248509), (249499,249503), (250499,250501), (251501,251513),
     (252481,252509), (253507,253531), (254519,254537), (255523,255551), (256541,256561), (257539,257561), (258569,258581), (259583,259603),
     (260609,260629), (261631,261637), (262651,262657)]
  let good := fun (e : (ℕ × ℕ) × ℕ) =>
    let (r,t) := e.1
    let k := e.2
    1 < r ∧ r ≤ k^2+k ∧ k^2+k < t ∧ t ≤ r+k ∧
      Nat.gcd r k.factorial = 1 ∧ Nat.gcd t k.factorial = 1
  have chk : (pairs.zipIdx 6).all (fun e => decide (good e)) = true := by
    decide +kernel
  have allPairs : ∀ e ∈ pairs.zipIdx 6, good e := by
    intro e he
    exact of_decide_eq_true (List.all_eq_true.mp chk e he)
  have len : pairs.length = 507 := by decide +kernel
  have i : n - 6 < pairs.length := by omega
  have ht := List.forall_mem_zipIdx.mp allPairs (n - 6) i
  rw [Nat.add_sub_of_le hn] at ht
  exact ⟨_, _, ht⟩

/-- Strip the least prime factor while preserving the lower bound on all factors. -/
lemma split_rough {n x : ℕ} (hx : 1 < x) (ht : x < (n+1)^2)
    (hr : n < x.minFac^3) (hc : ¬x.Prime) :
    ∃ a y : ℕ, x = a*y ∧ a.Prime ∧ a ≤ n ∧ n < a^3 ∧
      1 < y ∧ y < (n+1)^2 ∧ a ≤ y ∧ a ≤ y.minFac ∧ n < y.minFac^3 ∧ a = x.minFac := by
  let a := x.minFac
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have ha2 : 2 ≤ a := ha.two_le
  have hax : a^2 ≤ x := Nat.minFac_sq_le_self (by omega) hc
  have han : a ≤ n := by
    by_contra! h
    exact (Nat.pow_le_pow_left h 2).not_gt (hax.trans_lt ht)
  obtain ⟨y, he⟩ := Nat.minFac_dvd x
  change x = a * y at he
  have hay : a ≤ y := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left h ha.pos
    rw [← he, ← pow_two] at hh
    exact hax.not_gt hh
  have hym : a ≤ y.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : y ≠ 1)).two_le
      ((Nat.minFac_dvd y).trans (show y ∣ x by rw [he]; exact dvd_mul_left _ _))
  have hyx := Nat.le_of_dvd (by omega : 0 < x) (show y ∣ x by rw [he]; exact dvd_mul_left _ _)
  exact ⟨a, y, he, ha, han, hr, by omega, by omega, hay, hym,
    hr.trans_le (Nat.pow_le_pow_left hym 3), rfl⟩

lemma last_factor_le {n a b c d : ℕ} (ht : a*(b*(c*d)) < (n+1)^2)
    (ha : n < a^3) (hab : a ≤ b) (hbc : b ≤ c) : d ≤ n := by
  by_contra! hd
  have h : n + 1 ≤ a * (b*c) := calc
    _ ≤ a^3 := ha
    _ = a * (a*a) := by ring
    _ ≤ _ := Nat.mul_le_mul_left a (Nat.mul_le_mul hab (hab.trans hbc))
  have hn := Nat.mul_le_mul h hd
  rw [← pow_two, mul_assoc, mul_assoc b c d] at hn
  exact ht.not_ge hn

lemma primes_in_interval (L U : ℕ) :
    ((Ioc L U).filter Nat.Prime).card ≤ U.primeCounting - L.primeCounting := by
  by_cases h : L ≤ U
  · have sub : (range (L+1)).filter Nat.Prime ⊆ (range (U+1)).filter Nat.Prime := by
      intro a ha
      simp only [mem_filter, mem_range] at ha ⊢
      exact ⟨by omega, ha.2⟩
    have cut : (Ioc L U).filter Nat.Prime =
        (range (U+1)).filter Nat.Prime \ (range (L+1)).filter Nat.Prime := by
      ext i
      simp only [mem_filter, mem_Ioc, mem_sdiff, mem_range]
      by_cases hi : Nat.Prime i
      · simp [hi]
        omega
      · simp [hi]
    rw [cut, card_sdiff_of_subset sub]
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    exact le_rfl
  · have hem : Ioc L U = ∅ := by
      ext i
      simp only [mem_Ioc, notMem_empty, iff_false]
      omega
    simp [hem]

/- Upper bound for the number of sifted integers if the interval contains no prime. -/

lemma count_composites {n p : ℕ} (hp : 32 ≤ p) (hpm : p ≤ n^2+n)
    (hno : ∀ x : ℕ, p < x → x ≤ p+n → ¬x.Prime) :
    let A := (Icc 2 n).filter (fun a => a.Prime ∧ n < a^3)
    let B := (Icc 2 n).filter (fun b => n < b.minFac^3)
    let B₂ := image₂ (· * ·) B B
    ((Ioc p (p+n)).filter (fun x => n < x.minFac^3)).card ≤
      (∑ a ∈ A, (((p+n)/a).primeCounting - (p/a).primeCounting)) +
      (∑ a ∈ A, ∑ b ∈ A.filter (fun b => a ≤ b),
      (((p+n)/(a*b)).primeCounting - (max (p/(a*b)) (b-1)).primeCounting)) +
      (Ioc p (p+n) ∩ image₂ (· * ·) B₂ B₂).card := by
  intro A B B₂
  let V := fun (d l u : ℕ) => ((Ioc l u).filter Nat.Prime).image (fun y => y*d)
  let E := A.biUnion (fun a => V a (p/a) ((p+n)/a))
  let F := A.biUnion (fun a => (A.filter (fun b => a ≤ b)).biUnion
    (fun b => V (a*b) (max (p/(a*b)) (b-1)) ((p+n)/(a*b))))
  let G := Ioc p (p+n) ∩ image₂ (· * ·) B₂ B₂
  have bound (d l u : ℕ) : (V d l u).card ≤ u.primeCounting - l.primeCounting :=
    card_image_le.trans (primes_in_interval l u)
  have hE : E.card ≤ (∑ a ∈ A, (((p+n)/a).primeCounting - (p/a).primeCounting)) :=
    card_biUnion_le.trans (sum_le_sum fun a _ => bound _ _ _)
  have hF : F.card ≤ (∑ a ∈ A, ∑ b ∈ A.filter (fun b => a ≤ b),
      (((p+n)/(a*b)).primeCounting - (max (p/(a*b)) (b-1)).primeCounting)) :=
    card_biUnion_le.trans (sum_le_sum fun a _ =>
      card_biUnion_le.trans (sum_le_sum fun b _ => bound _ _ _))
  have sm {a : ℕ} (ha : a.Prime) (han : a ≤ n) (har : n < a^3) : a ∈ A :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.two_le, han⟩, ha, har⟩
  have sub : A ⊆ B := by
    intro a ha
    obtain ⟨hi, hpr, hr⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hi, by rw [Nat.Prime.minFac_eq hpr]; exact hr⟩
  have cover : (Ioc p (p+n)).filter (fun x => n < x.minFac^3) ⊆ (E ∪ F) ∪ G := by
    intro x hx
    obtain ⟨hi, hr⟩ := mem_filter.mp hx
    obtain ⟨hpx, hxn⟩ := mem_Ioc.mp hi
    have ht : x < (n+1)^2 := by nlinarith
    obtain ⟨a,y,ex,ha,han,har,hy,hyt,_,hay,hyr,_⟩ :=
      split_rough (by omega) ht hr (hno x hpx hxn)
    have ma := sm ha han har
    by_cases hpy : y.Prime
    · have he : y*a = x := (Nat.mul_comm _ _).trans ex.symm
      have hyi : y ∈ Ioc (p/a) ((p+n)/a) :=
        mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul ha.pos).mpr (he.symm ▸ hpx),
          (Nat.le_div_iff_mul_le ha.pos).mpr (he.symm ▸ hxn)⟩
      exact mem_union_left _ (mem_union_left _
        (mem_biUnion.mpr ⟨a, ma, mem_image.mpr ⟨y, mem_filter.mpr ⟨hyi,hpy⟩, he⟩⟩))
    obtain ⟨b,z,ey,hb,hbn,hbr,hz,hzt,hbz,hbm,hzr,eb⟩ := split_rough hy hyt hyr hpy
    have mb := sm hb hbn hbr
    have hab : a ≤ b := eb.symm ▸ hay
    by_cases hpz : z.Prime
    · have he : z*(a*b) = x := by rw [ex, ey]; ring
      have hd := Nat.mul_pos ha.pos hb.pos
      have hzi : z ∈ Ioc (max (p/(a*b)) (b-1)) ((p+n)/(a*b)) :=
        mem_Ioc.mpr ⟨max_lt ((Nat.div_lt_iff_lt_mul hd).mpr (he.symm ▸ hpx)) (by omega),
          (Nat.le_div_iff_mul_le hd).mpr (he.symm ▸ hxn)⟩
      exact mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨a, ma, mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mb,hab⟩,
          mem_image.mpr ⟨z, mem_filter.mpr ⟨hzi,hpz⟩, he⟩⟩⟩))
    obtain ⟨c,d,ez,hc,hcn,hcr,hd,_,_,_,hdr,ec⟩ := split_rough hz hzt hzr hpz
    have mc := sm hc hcn hcr
    have hbc : b ≤ c := ec.symm ▸ hbm
    have hdn := last_factor_le (show a*(b*(c*d)) < (n+1)^2 by rwa [ex, ey, ez] at ht)
      har hab hbc
    have md : d ∈ B := mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,hdn⟩,hdr⟩
    have mab : a*b ∈ B₂ := mem_image₂.mpr ⟨a, sub ma, b, sub mb, rfl⟩
    have mcd : c*d ∈ B₂ := mem_image₂.mpr ⟨c, sub mc, d, md, rfl⟩
    exact mem_union_right _ (mem_inter.mpr ⟨hi, mem_image₂.mpr
      ⟨a*b, mab, c*d, mcd, by rw [ex, ey, ez, mul_assoc a b]⟩⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hE hF)) le_rfl))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a124129_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ h₄ n p q hp hp' hm _ hlo hpm hmq hgap
  by_cases h : n ≤ 512
  · have hn : 6 ≤ n := by
      by_contra! hsmall
      have := Nat.pow_le_pow_left (by omega : n ≤ 5) 2
      omega
    exact pair_cert hlo hpm hmq hgap (finite_pairs hn h)
  have hn := Nat.lt_of_not_ge h
  have hc : ∀ r : ℕ, p < r → r ≤ n^2+n → ¬r.Prime :=
    fun r hr hrm => hgap r hr (hrm.trans_lt hmq)
  have h₁' := h₁ n p hn hlo hpm hp' hm hc
  have h₂' := h₂ n p hn hlo hpm hp' hm hc
  have h₃' := h₃ n p hn hlo hpm hp' hm hc
  have h₄' := h₄ n p hn hlo hpm hp' hm hc
  by_contra hbad
  have hno : ∀ r : ℕ, p < r → r ≤ p+n → ¬r.Prime :=
    fun r hpr hr hprime => hbad (via_witness hlo hmq hgap hprime hpr hr)
  have he := Nat.mul_le_mul_left (100 * Nat.log 2 n) (count_composites hp hpm hno)
  dsimp only at h₂' h₃' h₄' he
  rw [Nat.mul_add, Nat.mul_add] at he
  have hub := he.trans (Nat.add_le_add (Nat.add_le_add h₂' h₃') h₄')
  omega

end OMA.R_oeis_a124129_R1_H2_R1_H1_R2
