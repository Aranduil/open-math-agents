import OMAReductions.R_oeis_a020735_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# An explicit quadratic average of local divisor weights

Source: https://oeis.org/A020735. The reduction by @Falcury gives the
two local factors for the slope and intercept. We prove the bound on
arbitrary arithmetic progressions whose step is prime to every modulus
remaining in the product.

For h+1 terms, measure the span h. Each of at most two classes modulo p
can be covered by a progression of span floor(h/p). Keeping the fixed
error separate at every stage gives slope factor 1+2(C-1)/p and fixed
error factor 2C-1, including when h is smaller than p.

For each prime in the given range the table supplies a numerator m with
denominator 10^6. All six inequalities ((e+1)D)^12 ≤ m^12 p^e, the prime
list, and both product bounds are checked on integers in the kernel.
The resulting bound is 1.74233 w + 3.205 × 10^21 for all n and w.
-/

namespace QuadraticAverage
open Finset

def poly (n x : ℕ) := 4*(n+x^2)+1

def primes := (range 4096).filter (fun p => 13 ≤ p ∧ p % 4 = 1 ∧ p.Prime)

noncomputable def localMax (p : ℕ) :=
  ⨆ e : Fin 6, ((e.val : ℝ) + 1) / (p : ℝ) ^ ((e.val : ℝ) / 12)

noncomputable def weight (s : Finset ℕ) (C : ℕ → ℝ) (q : ℕ) :=
  ∏ p ∈ s.filter (fun p => p ∣ q), C p

noncomputable def slope (s : Finset ℕ) (C : ℕ → ℝ) :=
  ∏ p ∈ s, (1 + 2*(C p - 1)/(p:ℝ))

noncomputable def intercept (s : Finset ℕ) (C : ℕ → ℝ) :=
  ∏ p ∈ s, (2*C p - 1)


-- A fixed value of the affine form determines one residue class for b.
private lemma fibre_bound (p a c h : ℕ) (hp : p.Prime) (ha : ¬ p ∣ a)
    (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) (B : ℝ) (hB : 0 ≤ B)
    (bound : ∀ r : ℕ, (∑ j ∈ range (h / p + 1), f (p*j+r)) ≤ B) (z : ZMod p) :
    (∑ b ∈ (range (h+1)).filter (fun b => ((a*b+c : ℕ) : ZMod p) = z), f b) ≤ B := by
  let : Fact p.Prime := ⟨hp⟩
  have hne : (a : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a p).mp ha
  let s := (range (h+1)).filter (fun b => ((a*b+c : ℕ) : ZMod p) = z)
  obtain hs | hs := s.eq_empty_or_nonempty
  · change ∑ b ∈ s, f b ≤ B
    rw [hs, sum_empty]
    exact hB
  obtain ⟨t, ht⟩ := hs
  let index (j : ℕ) := p*j + t%p
  have inj : Function.Injective index := by
    intro j k he
    exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel he)
  have sub : s ⊆ (range (h/p+1)).image index := by
    intro b hb
    obtain ⟨hb', hz⟩ := mem_filter.mp hb
    have he := hz.trans (mem_filter.mp ht).2.symm
    push_cast at he
    have hr : b%p = t%p :=
      (ZMod.natCast_eq_natCast_iff' b t p).mp (mul_left_cancel₀ hne (add_right_cancel he))
    refine mem_image.mpr ⟨b/p, mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp hb')))
    · unfold index
      rw [← hr, Nat.div_add_mod]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hf i)).trans ?_
  rw [sum_image inj.injOn]
  exact bound (t%p)

lemma hit_sum (p n a c h : ℕ) (hp : p.Prime) (hodd : 2 < p) (ha : ¬ p ∣ a)
    (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) (B : ℝ) (hB : 0 ≤ B)
    (bound : ∀ r : ℕ, (∑ j ∈ range (h / p + 1), f (p*j+r)) ≤ B) :
    (∑ b ∈ (range (h+1)).filter (fun b => p ∣ poly n (a*b+c)), f b) ≤ 2*B := by
  let : Fact p.Prime := ⟨hp⟩
  let s := (range (h+1)).filter (fun b => p ∣ poly n (a*b+c))
  change (∑ b ∈ s, f b) ≤ 2*B
  obtain hs | hs := s.eq_empty_or_nonempty
  · rw [hs, sum_empty]
    positivity
  obtain ⟨t, ht⟩ := hs
  let z (b : ℕ) := ((a*b+c : ℕ) : ZMod p)
  let fibre (u : ZMod p) := (range (h+1)).filter (fun b => z b = u)
  have htwo : (2 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hodd
    simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hfour : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero htwo htwo
  have zero (b : ℕ) (hb : b ∈ s) : 4 * ((n : ZMod p) + (z b)^2) + 1 = 0 := by
    have hi := (ZMod.natCast_eq_zero_iff _ p).mpr (mem_filter.mp hb).2
    simpa only [poly, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, z] using hi
  have sub : s ⊆ fibre (z t) ∪ fibre (-z t) := by
    intro b hb
    have he : z b ^ 2 = z t ^ 2 :=
      add_left_cancel (mul_left_cancel₀ hfour (add_right_cancel ((zero b hb).trans (zero t ht).symm)))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨(mem_filter.mp hb).1,he⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨(mem_filter.mp hb).1,he⟩))
  have hsingle := fibre_bound p a c h hp ha f hf B hB bound
  calc
    _ ≤ ∑ b ∈ fibre (z t) ∪ fibre (-z t), f b :=
      sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => hf b)
    _ ≤ (∑ b ∈ fibre (z t), f b) + ∑ b ∈ fibre (-z t), f b := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg (fun b _ => hf b))
    _ ≤ 2*B := by
      rw [two_mul]
      exact add_le_add (hsingle _) (hsingle _)

lemma average (s : Finset ℕ) (C : ℕ → ℝ) (hs : ∀ p ∈ s, p.Prime ∧ 2 < p)
    (hC : ∀ p ∈ s, 1 ≤ C p) (n w : ℕ) :
    (∑ b ∈ range w, weight s C (poly n b)) ≤ slope s C * (w:ℝ) + intercept s C := by
  have hSlope (t : Finset ℕ) (ht : ∀ p ∈ t, 1 ≤ C p) : 0 ≤ slope t C := by
    apply prod_nonneg
    intro p hp
    have : 0 ≤ C p - 1 := sub_nonneg.mpr (ht p hp)
    positivity
  have hIntercept (t : Finset ℕ) (ht : ∀ p ∈ t, 1 ≤ C p) : 0 ≤ intercept t C := by
    apply prod_nonneg
    intro p hp
    linarith [ht p hp]
  -- On an arithmetic progression of h+1 terms we charge the slope for h gaps.
  have ap (a c h : ℕ) (ha : ∀ p ∈ s, ¬ p ∣ a) :
      (∑ b ∈ range (h+1), weight s C (poly n (a*b+c))) ≤
        slope s C * (h:ℝ) + intercept s C := by
    induction s using Finset.induction_on generalizing a c h with
    | empty => simp [weight, slope, intercept]
    | @insert p t hp ih =>
      have hpt := hs p (mem_insert_self p t)
      have ht : ∀ q ∈ t, Nat.Prime q ∧ 2 < q := fun q hq => hs q (mem_insert_of_mem hq)
      have hCt : ∀ q ∈ t, 1 ≤ C q := fun q hq => hC q (mem_insert_of_mem hq)
      have hAt : ∀ q ∈ t, ¬ q ∣ a := fun q hq => ha q (mem_insert_of_mem hq)
      have hCp := sub_nonneg.mpr (hC p (mem_insert_self p t))
      have hS := hSlope t hCt
      have hI := hIntercept t hCt
      let f := fun b => weight t C (poly n (a*b+c))
      have hf (b : ℕ) : 0 ≤ f b := by
        apply prod_nonneg
        intro q hq
        exact zero_le_one.trans (hCt q (mem_filter.mp hq).1)
      have hAll : (∑ b ∈ range (h+1), f b) ≤ slope t C * (h:ℝ) + intercept t C :=
        ih ht hCt a c h hAt
      let B := slope t C * ((h:ℝ)/p) + intercept t C
      have hB : 0 ≤ B := by unfold B; positivity
      have hBound (r : ℕ) : (∑ j ∈ range (h / p + 1), f (p*j+r)) ≤ B := by
        have hStep : ∀ q ∈ t, ¬ q ∣ a*p := by
          intro q hq hd
          rcases (ht q hq).1.dvd_mul.mp hd with hqa | hqp
          · exact hAt q hq hqa
          · have he := (Nat.prime_dvd_prime_iff_eq (ht q hq).1 hpt.1).mp hqp
            exact hp (he ▸ hq)
        have hDiv : ((h/p : ℕ):ℝ) ≤ (h:ℝ)/p := by
          apply (le_div_iff₀ (by exact_mod_cast hpt.1.pos : 0 < (p:ℝ))).mpr
          exact_mod_cast Nat.div_mul_le_self h p
        calc
          _ = ∑ j ∈ range (h / p + 1), weight t C (poly n (a*p*j+(a*r+c))) := by
            apply sum_congr rfl
            intro j _
            unfold f
            rw [mul_add, ← mul_assoc, add_assoc]
          _ ≤ _ := (ih ht hCt (a*p) (a*r+c) (h/p) hStep).trans
            (add_le_add_left (mul_le_mul_of_nonneg_left hDiv hS) _)
      have hHit := hit_sum p n a c h hpt.1 hpt.2 (ha p (mem_insert_self p t)) f hf B hB hBound
      calc
        _ = ∑ b ∈ range (h+1), (f b + (C p - 1) *
              (if p ∣ poly n (a*b+c) then f b else 0)) := by
          apply sum_congr rfl
          intro b _
          have hnot : p ∉ t.filter (fun q => q ∣ poly n (a*b+c)) :=
            fun hmem => hp (mem_filter.mp hmem).1
          by_cases hd : p ∣ poly n (a*b+c)
          · simp only [weight, filter_insert, hd, if_true, prod_insert hnot, f]
            ring
          · simp [weight, filter_insert, hd, f]
        _ = (∑ b ∈ range (h+1), f b) + (C p - 1) *
              ∑ b ∈ (range (h+1)).filter (fun b => p ∣ poly n (a*b+c)), f b := by
          rw [sum_add_distrib, ← mul_sum, sum_filter]
        _ ≤ slope t C * (h:ℝ) + intercept t C + (C p - 1) * (2*B) :=
          add_le_add hAll (mul_le_mul_of_nonneg_left hHit hCp)
        _ = _ := by
          unfold B slope intercept
          rw [prod_insert hp, prod_insert hp]
          ring
  cases w with
  | zero => simpa using hIntercept s hC
  | succ h =>
    have ha : ∀ p ∈ s, ¬ p ∣ 1 := fun p hp => (hs p hp).1.not_dvd_one
    have H := ap 1 0 h ha
    simp only [one_mul, add_zero] at H
    exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.le_succ h) (hSlope s hC)) _)

/- Integer certificate for the two products. -/
abbrev Row := ℕ × ℕ

def D : ℕ := 1000000

def valid (t : Row) : Bool :=
  decide (13 ≤ t.1 ∧ D ≤ t.2 ∧ ∀ e : Fin 6, ((e.val+1)*D)^12 ≤ t.2^12*t.1^e.val)

def A (t : Row) := t.1*D+2*(t.2-D)
def B (t : Row) := t.1*D
def E (t : Row) := 2*t.2-D

def rows : List Row := [
  (13,2126452), (17,1969917), (29,1723696), (37,1643442), (41,1615564), (53,1547897),
  (61,1512051), (73,1467464), (89,1419787), (97,1399564), (101,1390170), (109,1372620),
  (113,1364400), (137,1327303), (149,1318048), (157,1312316), (173,1301746), (181,1296852),
  (193,1289933), (197,1287730), (229,1271678), (233,1269844), (241,1266277), (257,1259512),
  (269,1254732), (277,1251671), (281,1250176), (293,1245827), (313,1238991), (317,1237681),
  (337,1231386), (349,1227801), (353,1226636), (373,1221015), (389,1216749), (397,1214687),
  (401,1213672), (409,1211676), (421,1208760), (433,1205932), (449,1202291), (457,1200523),
  (461,1199651), (509,1189790), (521,1187482), (541,1183760), (557,1180889), (569,1178793),
  (577,1177422), (593,1174741), (601,1173430), (613,1171499), (617,1170864), (641,1167146),
  (653,1165344), (661,1164162), (673,1162418), (677,1161844), (701,1158476), (709,1157381),
  (733,1154175), (757,1151080), (761,1150575), (769,1149572), (773,1149075), (797,1146151),
  (809,1144725), (821,1143321), (829,1142398), (853,1139684), (857,1139240), (877,1137052),
  (881,1136621), (929,1131607), (937,1130798), (941,1130397), (953,1129204), (977,1126866),
  (997,1124965), (1009,1123844), (1013,1123473), (1021,1122737), (1033,1121644), (1049,1120209),
  (1061,1119147), (1069,1118447), (1093,1116379), (1097,1116040), (1109,1115028), (1117,1114361),
  (1129,1113369), (1153,1111419), (1181,1109199), (1193,1108265), (1201,1107648), (1213,1106730),
  (1217,1106427), (1229,1105522), (1237,1104925), (1249,1104036), (1277,1101998), (1289,1101140),
  (1297,1100572), (1301,1100290), (1321,1098892), (1361,1096164), (1373,1095362), (1381,1094832),
  (1409,1093002), (1429,1091719), (1433,1091465), (1453,1090205), (1481,1088472), (1489,1087983),
  (1493,1087740), (1549,1084408), (1553,1084175), (1597,1081653), (1601,1081428), (1609,1080979),
  (1613,1080755), (1621,1080310), (1637,1079426), (1657,1078334), (1669,1077686), (1693,1076404),
  (1697,1076193), (1709,1075561), (1721,1074934), (1733,1074312), (1741,1073899), (1753,1073285),
  (1777,1072069), (1789,1071468), (1801,1070872), (1861,1067951), (1873,1067379), (1877,1067189),
  (1889,1066623), (1901,1066060), (1913,1065501), (1933,1064578), (1949,1063847), (1973,1062763),
  (1993,1061870), (1997,1061692), (2017,1060811), (2029,1060287), (2053,1059248), (2069,1058563),
  (2081,1058053), (2089,1057715), (2113,1056709), (2129,1056045), (2137,1055715), (2141,1055550),
  (2153,1055058), (2161,1054732), (2213,1052645), (2221,1052328), (2237,1051699), (2269,1050455),
  (2273,1050301), (2281,1049993), (2293,1049534), (2297,1049382), (2309,1048926), (2333,1048023),
  (2341,1047724), (2357,1047129), (2377,1046392), (2381,1046245), (2389,1045953), (2393,1045807),
  (2417,1044938), (2437,1044221), (2441,1044078), (2473,1042945), (2477,1042805), (2521,1041276),
  (2549,1040318), (2557,1040046), (2593,1038835), (2609,1038303), (2617,1038038), (2621,1037906),
  (2633,1037511), (2657,1036727), (2677,1036079), (2689,1035693), (2693,1035565), (2713,1034926),
  (2729,1034419), (2741,1034041), (2749,1033790), (2753,1033665), (2777,1032917), (2789,1032546),
  (2797,1032300), (2801,1032177), (2833,1031200), (2837,1031079), (2857,1030476), (2861,1030355),
  (2897,1029282), (2909,1028928), (2917,1028692), (2953,1027641), (2957,1027525), (2969,1027179),
  (3001,1026262), (3037,1025242), (3041,1025130), (3049,1024905), (3061,1024570), (3089,1023793),
  (3109,1023242), (3121,1022914), (3137,1022478), (3169,1021614), (3181,1021292), (3209,1020546),
  (3217,1020335), (3221,1020229), (3229,1020018), (3253,1019389), (3257,1019284), (3301,1018145),
  (3313,1017837), (3329,1017429), (3361,1016618), (3373,1016316), (3389,1015915), (3413,1015318),
  (3433,1014824), (3449,1014431), (3457,1014235), (3461,1014137), (3469,1013942), (3517,1012782),
  (3529,1012494), (3533,1012399), (3541,1012208), (3557,1011828), (3581,1011261), (3593,1010979),
  (3613,1010511), (3617,1010418), (3637,1009954), (3673,1009125), (3677,1009034), (3697,1008578),
  (3701,1008487), (3709,1008306), (3733,1007764), (3761,1007136), (3769,1006958), (3793,1006426),
  (3797,1006337), (3821,1005809), (3833,1005546), (3853,1005110), (3877,1004590), (3881,1004504),
  (3889,1004331), (3917,1003731), (3929,1003475), (3989,1002209), (4001,1001958), (4013,1001708),
  (4021,1001542), (4049,1000963), (4057,1000798), (4073,1000470), (4093,1000062)]

def mulRows (l : List Row) (f : Row → ℕ) := (l.map f).prod

-- Use a factorial sieve for the primes up to 4095.
-- See also @PythonProgrammer77 in proofs/oeis-a231903.R2.H2.R1.H1.lean.
def screen (p : ℕ) : Bool :=
  if 63 < p then decide (p.gcd (Nat.factorial 63) = 1) else decide p.Prime

lemma screen_ok (p : ℕ) (hp : p < 4096) : screen p = true ↔ p.Prime := by
  unfold screen
  split_ifs with h
  · rw [decide_eq_true_eq, ← Nat.coprime_iff_gcd_eq_one]
    refine ⟨fun hc => Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩,
      fun hpr => hpr.coprime_factorial_of_lt h⟩
    intro m hm he hd
    have ht : p.sqrt < 64 := by rw [Nat.sqrt_lt]; omega
    have hh := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (show m ≤ 63 by omega))
    rw [hc.gcd_eq_one] at hh
    have := Nat.dvd_one.mp hh
    omega
  · simp

def keep (p : ℕ) := decide (13 ≤ p) && decide (p%4 = 1) && screen p

def enum : ℕ → ℕ → List ℕ
  | s, 0 => if keep s then [s] else []
  | s, k+1 => enum s k ++ enum (s+2^k) k

lemma mem_enum (p s k : ℕ) : p ∈ enum s k ↔ s ≤ p ∧ p < s + 2^k ∧ keep p = true := by
  induction k generalizing s with
  | zero =>
    rw [enum, pow_zero, ← and_assoc, show (s ≤ p ∧ p < s+1) ↔ p = s by omega]
    by_cases he : p = s
    · subst p
      split <;> simp_all
    · split <;> simp [he]
  | succ k ih =>
    rw [enum, List.mem_append, ih, ih, pow_succ]
    constructor
    · rintro (⟨a,b,h⟩|⟨a,b,h⟩) <;> exact ⟨by omega,by omega,h⟩
    · rintro ⟨a,b,h⟩
      by_cases e : p < s + 2^k
      · exact Or.inl ⟨a,e,h⟩
      · exact Or.inr ⟨by omega,by omega,h⟩

lemma enum_nodup (s k : ℕ) : (enum s k).Nodup := by
  induction k generalizing s with
  | zero => rw [enum]; split <;> simp
  | succ k ih =>
    rw [enum, List.nodup_append]
    refine ⟨ih s, ih _, ?_⟩
    intro p h1 q h2
    rw [mem_enum] at h1 h2
    omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
lemma enumerated : rows.map Prod.fst = enum 0 12 := by decide +kernel

lemma row_set : primes = (rows.map Prod.fst).toFinset := by
  rw [enumerated]
  ext p
  rw [primes, mem_filter, mem_range, List.mem_toFinset, mem_enum]
  simp only [zero_add, Nat.zero_le, true_and, show (2:ℕ)^12 = 4096 by decide]
  by_cases h : p < 4096
  · simp [keep,screen_ok p h,and_assoc]
  · simp [h]

lemma unique_rows : (rows.map Prod.fst).Nodup := by
  rw [enumerated]
  exact enum_nodup _ _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma checked :
    rows.all valid = true ∧
    100000 * mulRows rows A ≤ 174233 * mulRows rows B ∧
    mulRows rows E ≤ (3205 * 10^18) * mulRows rows (fun _ => D) := by
  decide +kernel

lemma row_data :
    (rows.map Prod.fst).Nodup ∧
    (∀ t ∈ rows, valid t = true) ∧
    100000 * mulRows rows A ≤ 174233 * mulRows rows B ∧
    mulRows rows E ≤ (3205 * 10^18) * mulRows rows (fun _ => D) :=
  ⟨unique_rows, List.all_eq_true.mp checked.1, checked.2⟩

lemma one_le_localMax (p : ℕ) : 1 ≤ localMax p := by
  unfold localMax
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove (0 : Fin 6))
  norm_num

lemma local_bound (t : Row) (ht : valid t = true) :
    0 < (t.1 : ℝ) ∧ D ≤ t.2 ∧ localMax t.1 * (D:ℝ) ≤ t.2 := by
  rw [valid, decide_eq_true_eq] at ht
  have hp : 0 < (t.1 : ℝ) := by exact_mod_cast (show 0 < t.1 by omega)
  have hd : 0 < (D : ℝ) := by norm_num [D]
  refine ⟨hp,ht.2.1,(le_div_iff₀ hd).mp ?_⟩
  apply ciSup_le
  intro e
  apply (div_le_div_iff₀ (by positivity) hd).mpr
  apply le_of_pow_le_pow_left₀ (n:=12) (by decide) (by positivity)
  rw [mul_pow (t.2:ℝ), ← Real.rpow_mul_natCast hp.le]
  rw [show (e.val:ℝ) / 12 * ↑(12:ℕ) = ↑e.val by push_cast; ring, Real.rpow_natCast]
  exact_mod_cast ht.2.2 e

lemma majorant (l : List Row) (g : ℕ → ℝ) (u v : Row → ℕ)
    (h : ∀ t ∈ l, 0 ≤ g t.1 ∧ 0 < v t ∧ g t.1 * (v t : ℝ) ≤ u t) :
    0 < (mulRows l v : ℝ) ∧
      ((l.map Prod.fst).map g).prod * (mulRows l v : ℝ) ≤ (mulRows l u : ℝ) := by
  induction l with
  | nil => simp [mulRows]
  | cons t l ih =>
    obtain ⟨_,hv,ht⟩ := h t (by simp)
    obtain ⟨hv',hl⟩ := ih (fun r hr => h r (by simp [hr]))
    have pos : 0 < (v t : ℝ) := by exact_mod_cast hv
    have step (f : Row → ℕ) : (mulRows (t::l) f : ℝ) = f t * (mulRows l f : ℝ) := by
      simp [mulRows]
    rw [step v,step u, List.map_cons, List.map_cons, List.prod_cons]
    refine ⟨mul_pos pos hv', ?_⟩
    rw [mul_mul_mul_comm]
    apply mul_le_mul ht hl _ (Nat.cast_nonneg _)
    apply mul_nonneg _ hv'.le
    apply List.prod_nonneg
    intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact (h r (by simp [hr])).1

lemma slope_bound : slope primes localMax ≤ (174233 : ℝ) / 100000 := by
  let g := fun p : ℕ => 1 + 2*(localMax p - 1)/(p:ℝ)
  have h (t : Row) (ht : t ∈ rows) : 0 ≤ g t.1 ∧ 0 < B t ∧ g t.1 * (B t : ℝ) ≤ A t := by
    obtain ⟨hp,hd,hm⟩ := local_bound t (row_data.2.1 t ht)
    have h0 := sub_nonneg.mpr (one_le_localMax t.1)
    have hp' : 0 < t.1 := by exact_mod_cast hp
    refine ⟨by unfold g; positivity, Nat.mul_pos hp' (by decide), ?_⟩
    unfold g A B
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd]
    rw [Nat.cast_ofNat]
    rw [add_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ hp.ne']
    linarith only [hm]
  obtain ⟨hv,hu⟩ := majorant rows g A B h
  have hcert : (100000:ℝ) * mulRows rows A ≤ 174233 * (mulRows rows B : ℝ) := by
    exact_mod_cast row_data.2.2.1
  change primes.prod g ≤ _
  rw [row_set,List.prod_toFinset g row_data.1]
  apply le_of_mul_le_mul_right _ hv
  linarith only [hu,hcert]

lemma intercept_bound : intercept primes localMax ≤ (3205:ℝ) * 10^18 := by
  let g := fun p : ℕ => 2*localMax p - 1
  have h (t : Row) (ht : t ∈ rows) : 0 ≤ g t.1 ∧ 0 < D ∧ g t.1 * (D:ℝ) ≤ E t := by
    obtain ⟨_,hd,hm⟩ := local_bound t (row_data.2.1 t ht)
    unfold g E
    refine ⟨by linarith [one_le_localMax t.1], by decide, ?_⟩
    rw [Nat.cast_sub (by omega : D ≤ 2*t.2), Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hm]
  obtain ⟨hv,hu⟩ := majorant rows g E (fun _ => D) h
  have hcert : (mulRows rows E:ℝ) ≤ (3205:ℝ)*10^18 * (mulRows rows (fun _ => D):ℝ) := by
    exact_mod_cast row_data.2.2.2
  change primes.prod g ≤ _
  rw [row_set,List.prod_toFinset g row_data.1]
  exact le_of_mul_le_mul_right (hu.trans hcert) hv

theorem uniform (n w : ℕ) :
    (∑ b ∈ range w, weight primes localMax (poly n b)) ≤
      (174233:ℝ)/100000 * w + 3205 * 10^18 := by
  have hs (p : ℕ) (hp : p ∈ primes) : p.Prime ∧ 2 < p := by
    obtain ⟨_,h,_,hprime⟩ := mem_filter.mp hp
    exact ⟨hprime,by omega⟩
  exact (average primes localMax hs (fun p _ => one_le_localMax p) n w).trans
    (add_le_add (mul_le_mul_of_nonneg_right slope_bound (Nat.cast_nonneg _)) intercept_bound)

lemma weight_eq (q : ℕ) :
    weight primes localMax q =
      ∏ p ∈ (range 4096).filter (fun p => 13 ≤ p ∧ p % 4 = 1 ∧ p.Prime ∧ p ∣ q),
        (⨆ e : Fin 6, ((e.val : ℝ) + 1) / (p : ℝ) ^ ((e.val : ℝ) / 12)) := by
  unfold weight primes
  refine prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [mem_filter, and_assoc]

end QuadraticAverage

open QuadraticAverage

theorem OMA.solution : OMA.R_oeis_a020735_R2_H2_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_oeis_a020735_R2_H2_R1_H2_R1_H2_R1.H2]
  intro n w
  have h := (uniform n w).trans (show (174233:ℝ)/100000 * w + 3205 * 10^18 ≤
      7/4 * (w:ℝ) + 4*10^21 from
    add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) (by norm_num))
  simp only [weight_eq] at h
  exact h
