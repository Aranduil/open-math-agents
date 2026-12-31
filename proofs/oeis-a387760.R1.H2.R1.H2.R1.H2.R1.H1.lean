import OMAReductions.R_oeis_a387760_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Joint returns for the twins around 64·3^k

Ken Clements's OEIS A387760 and A387761. The formal statement is due to
Sudharsan Rajendiran. @MarkClaf supplied R1 including the initial range,
@zepedroc the 192 classes and @walterreade the finite splits.
The Number Rosette construction of Justin Dehorty motivates observing
both neighboring moduli at the same step. The signed residue construction
uses the product identity in @zepedroc's reduction. The radix-16 walk
adapts Justin's proof https://github.com/lefttosolve2/open-math-agents/pull/388061.

For 8 ≤ k ≤ 1112 a table of 86 periodic conditions suffices except at
13 exponents. For those, Fermat's theorem requires a single simultaneous
residue 4n+5 modulo n²−1 at step n, where n = 64·3^k. It fails every time.
The finite proof assumes none of the 192 earlier exclusions.
Each of 24 further classes certifies its own infinite progression beyond
1112 outside those earlier exclusions. The unbounded question stays open.
-/

namespace SignedRosette

def center (k : ℕ) : ℕ := 64 * 3^k
def Twin (k : ℕ) : Prop := (center k-1).Prime ∧ (center k+1).Prime
def sides (n : ℕ) : ℕ := (n-1)*(n+1)

lemma large (k : ℕ) : 64 ≤ center k := by
  simpa [center] using Nat.mul_le_mul_left 64 (Nat.one_le_pow k 3 (by decide))

/-- At time n, the two walks step to 9 and 1 respectively. These are
the two projections of 4n+5. The condition is necessary only. -/
theorem joint {n : ℕ} (h : 4 < n) (l : (n-1).Prime) (r : (n+1).Prime) :
    3^n ≡ 4*n+5 [MOD sides n] := by
  have cop : (n-1).Coprime (n+1) := (Nat.coprime_primes l r).2 (by omega)
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  constructor
  · have c : Nat.Coprime 3 (n-1) :=
      (l.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega))).symm
    have s := (Nat.ModEq.pow_card_sub_one_eq_one l c).mul_right (3^2)
    rw [← pow_add, show n-1-1+2=n by omega, one_mul] at s
    rw [show 4*n+5=3^2+4*(n-1) by omega, Nat.modEq_add_mul_modulus_iff]
    exact s
  · have c : Nat.Coprime 3 (n+1) :=
      (r.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega))).symm
    have s := Nat.ModEq.pow_card_sub_one_eq_one r c
    rw [show 4*n+5=1+4*(n+1) by omega, Nat.modEq_add_mul_modulus_iff]
    simpa using s

lemma product (k : ℕ) : 4096*9^k = sides (center k)+1 := by
  have hs : (center k)^2 = 4096*9^k := by
    unfold center
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  rw [← hs]
  have h := large k
  unfold sides
  generalize center k = n at h ⊢
  cases n with
  | zero => omega
  | succ n => rw [Nat.succ_sub_one]; ring

/-- A proper divisor of the product which is too small to equal either
of the two primes disproves simultaneous primality. -/
lemma small {k q : ℕ} (h : 1 < q) (hs : q < center k-1)
    (hd : q ∣ sides (center k)) : ¬ Twin k := by
  intro ht
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd h.ne'
  have hle := Nat.le_of_dvd (by omega : 0 < q) hpq
  unfold sides at hd
  rcases hp.dvd_mul.mp (hpq.trans hd) with hm|hm
  · have := (Nat.prime_dvd_prime_iff_eq hp ht.1).mp hm
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hp ht.2).mp hm
    omega

/-- Squaring the signed conditions replaces multiplication by 3 on
the labels ±1 with multiplication by 9 and a single return to 1. -/
theorem signed {s q d : ℕ} (hq : 1 < q) (hs : q < center s-1)
    (ha : 4096*9^s ≡ 1 [MOD q]) (hd : 9^d ≡ 1 [MOD q])
    (k : ℕ) (hle : s ≤ k) (he : s ≡ k [MOD d]) : ¬ Twin k := by
  have m : center s ≤ center k :=
    Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by decide : 0 < 3) hle)
  apply small hq (by omega)
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).mp he
  have hk : k = s+d*j := by omega
  have ret : 4096*9^k ≡ 1 [MOD q] := by
    rw [hk,pow_add,pow_mul,← mul_assoc]
    simpa only [one_pow,one_mul] using ha.mul (hd.pow j)
  rw [product] at ret
  simpa using (Nat.modEq_iff_dvd' (show 1 ≤ sides (center k)+1 by omega)).mp ret.symm

abbrev Ray := ℕ × ℕ × ℕ

def valid (r : Ray) : Bool :=
  let s := r.1
  let q := r.2.1
  let d := r.2.2
  decide (0 < d ∧ 1 < q ∧ q < center s-1) &&
    4096*9^s % q == 1 && 9^d % q == 1

def hits (k : ℕ) (r : Ray) : Bool :=
  decide (r.1 ≤ k) && r.1 % r.2.2 == k % r.2.2

theorem exclude {k : ℕ} {r : Ray} (hu : valid r = true)
    (hh : hits k r = true) : ¬ Twin k := by
  simp only [valid,hits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hu hh
  obtain ⟨⟨⟨_,hq,hs⟩,ha⟩,hd⟩ := hu
  exact signed hq hs (by simpa [Nat.ModEq,Nat.mod_eq_of_lt hq] using ha)
    (d:=r.2.2) (by simpa [Nat.ModEq,Nat.mod_eq_of_lt hq] using hd) k hh.1 hh.2



/-- Exponent read in radix 16. The bound is checked in the certificate. -/
def walk (n b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h+1, t => ((walk n b h (t/16))^16 * b^(t%16)) % n

lemma walk_spec (n b h t : ℕ) (ht : t < 16^h) :
    (walk n b h t : ZMod n) = (b : ZMod n)^t := by
  induction h generalizing t with
  | zero =>
    simp only [pow_zero] at ht
    have he : t = 0 := by omega
    simp [he, walk]
  | succ h ih =>
    have hv : t/16 < 16^h := by
      rw [pow_succ] at ht
      omega
    rw [walk, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ih _ hv,
        ← pow_mul, ← pow_add, show t/16*16+t%16=t by omega]




/-- The bound on the exponent is independently checked for each walk. -/
def misses (k h : ℕ) : Bool :=
  let n := center k
  let m := sides n
  decide (n < 16^h) && walk m 3 h n % m != (4*n+5) % m

theorem missed (k h : ℕ) (hm : misses k h = true) : ¬ Twin k := by
  intro ht
  simp only [misses, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hm
  have h₀ := large k
  have h₁ := joint (by omega : 4 < center k) ht.1 ht.2
  apply hm.2
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [walk_spec _ _ _ _ hm.1]
  have h₂ := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h₁
  rw [Nat.cast_pow,Nat.cast_ofNat] at h₂
  exact h₂


/-- Each triple is the starting exponent, divisor and period. -/
def rays : List Ray := [
  (8, 5, 2), (9, 7, 3), (11, 839, 419), (13, 11, 5), (17, 83, 41),
  (19, 61, 5), (25, 193, 8), (31, 167, 83), (35, 23, 11), (37, 59, 29),
  (47, 1117, 93), (55, 151, 25), (59, 47, 23), (61, 7177, 299), (65, 67, 11),
  (67, 991, 165), (71, 419, 209), (77, 1321, 55), (85, 727, 121), (91, 245149, 20429),
  (107, 103, 17), (115, 107, 53), (125, 3373, 281), (127, 1451, 725), (157, 131, 65),
  (191, 191, 95), (215, 5471, 2735), (235, 10079, 5039), (247, 13477, 1123), (251, 18119, 9059),
  (271, 132313, 5513), (275, 227, 113), (301, 307, 17), (317, 2029, 169), (331, 647, 323),
  (341, 4099, 683), (347, 311, 155), (371, 347, 173), (391, 123397, 10283), (407, 587, 293),
  (421, 45691, 7615), (445, 967, 161), (451, 10831, 1805), (467, 443, 221), (485, 205477, 17123),
  (491, 6553, 39), (511, 367, 61), (557, 10567, 1761), (581, 1867, 311), (587, 10891, 1815),
  (595, 8191, 455), (635, 21577, 899), (661, 743, 371), (667, 42859, 2381), (671, 431, 43),
  (691, 28513, 594), (701, 853, 71), (707, 179, 89), (715, 1543, 257), (731, 6637, 553),
  (775, 911, 455), (781, 3253, 271), (797, 15427, 2571), (815, 643, 107), (847, 499, 83),
  (851, 11471, 5735), (875, 613, 51), (895, 38713, 1613), (911, 35797, 2983), (917, 6563, 193),
  (925, 19843, 3307), (931, 563, 281), (935, 439, 73), (941, 15391, 2565), (971, 100103, 50051),
  (995, 4057, 169), (997, 112237, 9353), (1007, 164581, 2743), (1021, 11677, 973), (1031, 1523, 761),
  (1037, 1283, 641), (1045, 52957, 1471), (1051, 5531, 395), (1075, 2179, 121), (1085, 1879, 313),
  (1087, 2671, 445)]

def exceptions : List ℕ := [227, 245, 295, 325, 367, 415, 487, 535, 551, 575, 631, 1061, 1111]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem rays_ok : rays.all valid = true := by decide +kernel

/-- These congruence classes exclude every later occurrence, with no
upper bound on k. -/
theorem periodic {k : ℕ} (hit : rays.any (hits k) = true) : ¬ Twin k := by
  obtain ⟨r, hr, hh⟩ := List.any_eq_true.mp hit
  exact exclude (List.all_eq_true.mp rays_ok r hr) hh

def accounted (k : ℕ) : Bool :=
  decide (k < 8) || rays.any (hits k) || decide (k ∈ exceptions)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem total : (List.range 1113).all accounted = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem at227 : ¬ Twin 227 := missed 227 92 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem at245 : ¬ Twin 245 := missed 245 99 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem at295 : ¬ Twin 295 := missed 295 119 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem at325 : ¬ Twin 325 := missed 325 131 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem at367 : ¬ Twin 367 := missed 367 147 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem at415 : ¬ Twin 415 := missed 415 166 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem at487 : ¬ Twin 487 := missed 487 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem at535 : ¬ Twin 535 := missed 535 214 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem at551 : ¬ Twin 551 := missed 551 220 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem at575 : ¬ Twin 575 := missed 575 230 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem at631 : ¬ Twin 631 := missed 631 252 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem at1061 : ¬ Twin 1061 := missed 1061 422 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem at1111 : ¬ Twin 1111 := missed 1111 442 (by decide +kernel)

theorem exceptional {k : ℕ} (hx : k ∈ exceptions) : ¬ Twin k := by
  simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact at227
  · exact at245
  · exact at295
  · exact at325
  · exact at367
  · exact at415
  · exact at487
  · exact at535
  · exact at551
  · exact at575
  · exact at631
  · exact at1061
  · exact at1111

/-- No earlier covering-class hypothesis is required. -/
theorem interval {k : ℕ} (h : 8 ≤ k) (hb : k ≤ 1112) : ¬ Twin k := by
  have ht := List.all_eq_true.mp total k (List.mem_range.mpr (by omega))
  simp only [accounted, Bool.or_eq_true, decide_eq_true_eq] at ht
  rcases ht with (hl|hr)|he
  · omega
  · exact periodic hr
  · exact exceptional he

/-- The exact conjectured classification on the full initial interval. -/
theorem through1112 (k : ℕ) (hb : k ≤ 1112) :
    ((64*3^k-1).Prime ∧ (64*3^k+1).Prime) ↔ k ∈ ({1,7} : Set ℕ) := by
  by_cases hl : k < 8
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    interval_cases k <;> norm_num
  · have hn := interval (by omega : 8 ≤ k) hb
    change Twin k ↔ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact iff_of_false hn (by omega)


/-- The 192 earlier classes in the exact step, supplied by @zepedroc. -/
def earlier : List (ℕ × ℕ) := [
  (2,0),(3,0),(5,3),(5,4),(8,1),(11,2),(11,10),(17,5),(17,12),(23,13),(25,5),(29,8),(39,23),(41,17),
  (43,26),(51,8),(53,9),(55,22),(61,23),(65,27),(71,62),(73,59),(83,17),(83,31),(83,48),(89,84),
  (93,47),(95,1),(103,37),(107,66),(113,49),(119,104),(121,85),(121,107),(125,115),(129,32),
  (131,82),(131,113),(139,101),(147,64),(155,37),(161,102),(161,123),(165,67),(169,148),(169,150),
  (173,25),(179,140),(191,110),(193,145),(199,57),(207,166),(209,71),(217,88),(221,25),(233,52),
  (233,146),(239,38),(241,118),(247,44),(251,166),(257,201),(259,175),(271,239),(281,88),(281,125),
  (293,114),(293,188),(293,252),(297,248),(299,61),(299,246),(307,224),(311,48),(311,164),(311,270),
  (313,146),(321,158),(323,8),(329,191),(337,301),(341,170),(359,16),(367,173),(371,290),(389,28),
  (395,261),(397,65),(413,100),(413,264),(419,11),(423,32),(431,176),(433,133),(439,186),(443,53),
  (445,197),(455,140),(455,320),(463,176),(467,28),(473,66),(473,148),(485,15),(485,206),(486,7),
  (491,76),(497,242),(503,222),(503,277),(503,447),(509,51),(511,269),(551,133),(553,178),(553,256),
  (557,321),(559,111),(563,11),(569,370),(575,166),(581,112),(583,14),(593,481),(594,97),(601,63),
  (601,512),(623,462),(631,300),(639,160),(641,396),(641,540),(643,206),(651,224),(651,542),
  (653,225),(655,175),(659,476),(661,622),(671,160),(671,634),(683,341),(683,345),(685,76),
  (685,287),(685,661),(705,205),(713,495),(719,249),(719,661),(723,76),(725,127),(729,14),(738,479),
  (743,211),(747,532),(749,253),(752,355),(761,184),(761,270),(763,196),(767,476),(773,599),
  (775,435),(785,86),(801,520),(803,349),(815,586),(825,767),(833,446),(835,572),(843,331),
  (843,820),(867,358),(869,677),(873,283),(905,120),(913,705),(915,596),(921,562),(933,647),
  (965,236),(985,947),(1045,402),(1105,1082),(1118,773),(1175,725),(1235,87),(1265,927),(1375,366),
  (1705,671),(1815,587)]

/-- A positive common period for the old and new lists. -/
def stride : ℕ := 113246722950948124160798436527040782710596618370583749419705651781788690146351880549360821854976663026144661327589283158714733224703821031794972802347643786363984204691545323151687295174345666778580563295042127550572715360555179277815752506000

/-- Each entry has its own witness beyond 1112. -/
def further : List (ℕ × Ray) := [
  (9871, 1045, 52957, 1471), (14891, 451, 10831, 1805), (16331, 941, 15391, 2565),
  (20251, 895, 38713, 1613), (20461, 247, 13477, 1123), (22951, 1007, 164581, 2743),
  (23791, 851, 11471, 5735), (24775, 911, 35797, 2983), (36595, 635, 21577, 899),
  (43975, 215, 5471, 2735), (48287, 667, 42859, 2381), (53387, 557, 10567, 1761),
  (66427, 271, 132313, 5513), (71077, 1021, 11677, 973), (139631, 797, 15427, 2571),
  (145195, 251, 18119, 9059), (171715, 485, 205477, 17123), (183181, 421, 45691, 7615),
  (192731, 925, 19843, 3307), (221951, 235, 10079, 5039), (244175, 997, 112237, 9353),
  (301277, 971, 100103, 50051), (823031, 391, 123397, 10283), (898967, 91, 245149, 20429)]

theorem count_further : further.length = 24 ∧ (further.map Prod.snd).Nodup ∧ 0 < stride :=
  by decide +kernel

set_option maxRecDepth 4096 in
theorem earlier_period : earlier.all (fun c => decide (c.1 ∣ stride)) = true := by
  decide +kernel

theorem later_period :
    rays.all (fun r => decide (r.1 ≤ 1112 ∧ r.2.2 ∣ stride)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem witnesses :
    further.all (fun p => decide (1112 < p.1) &&
      earlier.all (fun c => decide (p.1 % c.1 ≠ c.2)) &&
      decide (rays.filter (hits p.1) = [p.2])) = true := by
  decide +kernel

lemma same_place {d : ℕ} (hd : d ∣ stride) (s j : ℕ) :
    (s+j*stride) % d = s % d := by
  have hm : s ≡ s+j*stride [MOD stride] := Nat.modEq_add_mul_modulus_iff.mpr rfl
  exact (hm.of_dvd hd).symm

/-- Each of the 24 selected conditions excludes an infinite progression
which avoids every old class and every other condition of this table.
This is a contribution to the remaining tail, without a claim to exhaust it. -/
theorem beyond {s : ℕ} {r : Ray} (hs : (s,r) ∈ further) (j : ℕ) :
    let k := s+j*stride
    1112 < k ∧ (∀ c ∈ earlier, k % c.1 ≠ c.2) ∧
      rays.filter (hits k) = [r] ∧ ¬ Twin k := by
  have he := List.all_eq_true.mp witnesses _ hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
  obtain ⟨⟨hl,ha⟩,hu⟩ := he
  dsimp only
  have unique : rays.filter (hits (s+j*stride)) = [r] := by
    refine Eq.trans (List.filter_congr ?_) hu
    intro t ht
    obtain ⟨hlo,hd⟩ := of_decide_eq_true (List.all_eq_true.mp later_period t ht)
    have hst : t.1 ≤ s := by omega
    have hkt : t.1 ≤ s+j*stride := by omega
    simp only [hits, hst, hkt, same_place hd]
  refine ⟨by omega, ?_, unique, ?_⟩
  · intro c hc
    have hd := of_decide_eq_true (List.all_eq_true.mp earlier_period c hc)
    rw [same_place hd]
    exact ha c hc
  · have hm : r ∈ rays.filter (hits (s+j*stride)) := by rw [unique]; simp
    obtain ⟨hr,hk⟩ := List.mem_filter.mp hm
    exact periodic (List.any_eq_true.mpr ⟨r,hr,hk⟩)


end SignedRosette

theorem OMA.solution : OMA.R_oeis_a387760_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi _
  exact SignedRosette.interval (by omega) hhi
