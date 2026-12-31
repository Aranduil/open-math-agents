import OMAReductions.R_oeis_a364246_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a364246.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @charlesbreeze
-- Credit: Sudharsan Rajendiran (statement and recurrence)
-- Source: https://oeis.org/A364246
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d67b81c43b48e38495b1aa5d75348fa1e69c6d73/statements/oeis-a364246.lean
-- Credit: @walterreade (bounded split)
-- Source: https://lefttosolve.com/r/168226
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d67b81c43b48e38495b1aa5d75348fa1e69c6d73/reductions/oeis-a364246.R1.H2.R1.H2.R1.lean
-- Credit: GPT-6 (primorial quotient and greedy prefix certificate)

open OMA.S_oeis_a364246

namespace Greedy364246

-- Factorials give a small primality test on the primes used in the table.
private def prime (n : ℕ) : Bool :=
  1 < n && Nat.gcd n (Nat.factorial (n - 1)) == 1

private lemma prime_spec {n : ℕ} : prime n = true ↔ Nat.Prime n := by
  simp only [prime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hn, h⟩
    apply Nat.prime_def_lt.mpr
    refine ⟨hn, fun d hd hdn => ?_⟩
    have hpos := Nat.pos_of_dvd_of_pos hdn (show 0 < n by omega)
    apply Nat.eq_one_of_dvd_one
    rw [← h]
    exact Nat.dvd_gcd hdn (Nat.dvd_factorial hpos (by omega))
  · intro h
    exact ⟨h.one_lt, h.coprime_factorial_of_lt (by have := h.pos; omega)⟩

private def wheel : ℕ → ℕ
  | 0 => 1
  | d+1 => Nat.mul (wheel d) (if prime (d+1) then d+1 else 1)

private lemma wheel_eq (n : ℕ) : wheel n = primorial n := by
  induction n with
  | zero => simp [wheel]
  | succ d ih =>
    rw [wheel, ih]
    change primorial d * _ = _
    simp only [primorial, Finset.prod_filter, Finset.prod_range_succ, prime_spec]

-- A row stores a greatest prime factor, the next missing prime (zero
-- unless in the primorial case), and the greedy multiplier.
private def correctTop (x g : ℕ) : Bool :=
  0 < x && ((g == 0) || (prime g && x % g == 0)) &&
    (wheel g)^9 % x == 0

private lemma top_spec {x g : ℕ} (v : correctTop x g = true) :
    0 < x ∧ gpf x = g := by
  simp only [correctTop, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, ← Nat.dvd_iff_mod_eq_zero, wheel_eq, prime_spec] at v
  obtain ⟨⟨hx,hg⟩,e⟩ := v
  refine ⟨hx, le_antisymm (Finset.sup_le ?_) ?_⟩
  · intro q hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact hp.dvd_primorial_iff.mp (hp.dvd_of_dvd_pow (hd.trans e))
  · rcases hg with rfl | ⟨h,d⟩
    · exact Nat.zero_le _
    · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨h,d,hx.ne'⟩)

private def rest (x g : ℕ) : ℕ :=
  let u := wheel (g-1)
  u / Nat.gcd u x

private lemma rest_spec {x g : ℕ} (hx : 0 < x) :
    rest x g = ((Finset.range g).filter fun q => q.Prime ∧ ¬ q ∣ x).prod id := by
  unfold rest
  rw [wheel_eq]
  let u := primorial (g-1)
  have hu : Squarefree u := squarefree_primorial _
  have hq : Squarefree (u / u.gcd x) :=
    hu.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left u x))
  change u / u.gcd x = _
  rw [← Nat.prod_primeFactors_of_squarefree hq, Nat.primeFactors_div_gcd hu hx.ne']
  have hset : u.primeFactors \ x.primeFactors =
      (Finset.range g).filter fun q => q.Prime ∧ ¬ q ∣ x := by
    ext q
    simp only [u, primeFactors_primorial, Finset.mem_sdiff, Nat.mem_primesLE,
      Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range]
    by_cases hp : Nat.Prime q
    · have := hp.two_le
      simp only [hp, true_and, and_true]
      omega
    · simp [hp]
  rw [hset]
  rfl

private def correctKernel (x g b : ℕ) : Bool :=
  correctTop x g &&
    (if b == 0 then decide (1 < rest x g)
     else (wheel (g-1) ∣ x) && prime b && !(x % b == 0) && (wheel (b-1) ∣ x))

private def kernel (x g b : ℕ) : ℕ := if b == 0 then rest x g else b

private lemma kernel_spec {x g b : ℕ} (v : correctKernel x g b = true) :
    kOf x = kernel x g b ∧ 0 < kernel x g b ∧
      (∀ q : ℕ, q.Prime → q < b → q ∣ x) := by
  simp only [correctKernel, Bool.and_eq_true, beq_iff_eq] at v
  obtain ⟨hx,hg⟩ := top_spec v.1
  have h := v.2
  unfold kOf kernel
  rw [hg]
  by_cases hb : b = 0
  · simp only [hb, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h ⊢
    have hne : ¬ ∀ q ∈ Finset.range g, Nat.Prime q → q ∣ x := by
      intro H
      have e : ((Finset.range g).filter fun q => q.Prime ∧ ¬ q ∣ x) = ∅ := by
        ext q
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        exact fun hq => hq.2.2 (H q hq.1 hq.2.1)
      rw [rest_spec hx, e, Finset.prod_empty] at h
      exact lt_irrefl _ h
    rw [if_neg hne]
    exact ⟨(rest_spec hx).symm, by omega, fun q _ hq => by omega⟩
  · simp only [hb, beq_iff_eq, ↓reduceIte, wheel_eq] at h ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, prime_spec, Bool.not_eq_true',
      beq_eq_false_iff_ne] at h
    obtain ⟨⟨⟨hdiv,hp⟩,hnd⟩,hpr⟩ := h
    have hnd : ¬ b ∣ x := fun he => hnd (Nat.mod_eq_zero_of_dvd he)
    have cover : ∀ q : ℕ, q.Prime → q < b → q ∣ x :=
      fun q hq hlt => (hq.dvd_primorial_iff.mpr (show q ≤ b-1 by omega)).trans hpr
    have hall : ∀ q ∈ Finset.range g, Nat.Prime q → q ∣ x := by
      intro q hq primeq
      rw [Finset.mem_range] at hq
      exact (primeq.dvd_primorial_iff.mpr (show q ≤ g-1 by omega)).trans hdiv
    rw [if_pos hall]
    refine ⟨le_antisymm (Nat.sInf_le (show b ∈ {q : ℕ | q.Prime ∧ ¬ q ∣ x} from ⟨hp,hnd⟩)) ?_, hp.pos, cover⟩
    by_contra! he
    have hmin := Nat.sInf_mem (s := {q : ℕ | q.Prime ∧ ¬ q ∣ x}) ⟨b,hp,hnd⟩
    exact hmin.2 (cover _ hmin.1 he)

-- The low five bits after reduction modulo 337 choose a bucket.
-- Hash equality is never evidence of membership.
private inductive Tree where
  | bucket (L : List ℕ)
  | fork (l r : Tree)

private def fresh : ℕ → Tree
  | 0 => .bucket []
  | n+1 => .fork (fresh n) (fresh n)

private def left (d x : ℕ) := (x % 337).testBit d

private def search (x : ℕ) : ℕ → Tree → Bool
  | _, .bucket L => L.contains x
  | d, .fork l r => if left d x then search x (d+1) l else search x (d+1) r

private def push (x : ℕ) : ℕ → Tree → Tree
  | _, .bucket L => .bucket (x :: L)
  | d, .fork l r => if left d x then .fork (push x (d+1) l) r else .fork l (push x (d+1) r)

private lemma search_fresh (x n d : ℕ) : search x d (fresh n) = false := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp [fresh, search, ih]

private lemma search_push (x y d : ℕ) (T : Tree) :
    search x d (push y d T) = true ↔ search x d T = true ∨ x = y := by
  induction T generalizing d with
  | bucket L => simp [search, push, or_comm]
  | fork l r hl hr =>
    by_cases a : left d x = true <;> by_cases b : left d y = true
    · simp [push, b, search, a, hl]
    · have h : x ≠ y := by intro e; exact b (e ▸ a)
      simp [push, b, search, a, h]
    · have h : x ≠ y := by intro e; exact a (e.symm ▸ b)
      simp [push, b, search, a, h]
    · simp [push, b, search, a, hr]

-- Small previously chosen terms are indexed by bit position. Only the
-- larger values need exact list membership checks.
private def seen (s : ℕ) (L : Tree) (y : ℕ) : Bool :=
  if y ≤ 2048 then s.testBit y else search y 0 L

private def mark (s y : ℕ) := if y ≤ 2048 then s ||| 2^y else s
private def addBig (L : Tree) (y : ℕ) := if y ≤ 2048 then L else push y 0 L

private def below (s : ℕ) (L : Tree) (k : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => seen s L (Nat.mul k (d+1)) && below s L k d

-- Each row packs the top prime, missing prime flag and multiplier in
-- mixed radix 256, 512. The last test supplies a cover for every p ≤ 150.
private def replay : List ℕ → ℕ → ℕ → ℕ → Tree → Bool
  | [], x, _, _, _ => x % wheel 149 == 0
  | r :: rs, x, b, s, L =>
    let g := r / 131072
    let f := r / 512 % 256
    let d := r % 512
    let c := max b f
    let k := kernel x g f
    let y := k*d
    correctKernel x g f && (0 < d && d ≤ c*c) &&
      (!seen s L y && below s L k (d-1)) &&
      replay rs y c (mark s y) (addBig L y)

private lemma seen_mark (s : ℕ) (L : Tree) (y z : ℕ) :
    seen (mark s y) (addBig L y) z = true ↔ seen s L z = true ∨ z = y := by
  by_cases hy : y ≤ 2048 <;> by_cases hz : z ≤ 2048
  · simp only [seen, mark, hy, hz, ↓reduceIte, Nat.testBit_or,
      Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm (a := y)]
  · simp [seen, addBig, hz, hy, show z ≠ y by omega]
  · simp [seen, mark, hz, hy, show z ≠ y by omega]
  · simp [seen, addBig, hz, hy, search_push]

private lemma below_spec {s k : ℕ} {L : Tree} {d : ℕ}
    (h : below s L k d = true) {v : ℕ} (hv : 0 < v) (hvd : v ≤ d) :
    seen s L (k*v) = true := by
  induction d with
  | zero => omega
  | succ n ih =>
    rw [below, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hvd with rfl | lt
    · exact h.1
    · exact ih h.2 (by omega)

private lemma len (j : ℕ) : (tab j).length = j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [tab, ih]

private lemma current (j : ℕ) : (tab j).getD ((tab j).length-1) 0 = a (j+1) := by
  unfold a
  rw [tab, List.getD_append _ _ _ _ (by rw [len]; omega), len]

private lemma next_eq (j : ℕ) : OMA.S_oeis_a364246.next (tab j) = a (j+2) := by
  rw [← current (j+1), tab, List.getD_eq_getElem]
  · simp [len]
  · simp [len]

private lemma greedy {s j k d : ℕ} {L : Tree}
    (ok : ∀ z, seen s L z = true ↔ z ∈ tab j)
    (hk : kOf (a (j+1)) = k) (hk0 : 0 < k) (hd : 0 < d)
    (hn : seen s L (k*d) = false) (hb : below s L k (d-1) = true) :
    a (j+2) = k*d := by
  rw [← next_eq]
  unfold OMA.S_oeis_a364246.next
  rw [current j, hk]
  let S := {m : ℕ | 0 < m ∧ m ∉ tab j ∧ k ∣ m}
  have hmem : k*d ∈ S := by
    refine ⟨Nat.mul_pos hk0 hd, fun h => ?_, dvd_mul_right _ _⟩
    have he := (ok _).mpr h
    simp [hn] at he
  apply le_antisymm (Nat.sInf_le hmem)
  obtain ⟨hp,hfresh,v,hv⟩ := Nat.sInf_mem (s := S) ⟨_,hmem⟩
  change k*d ≤ sInf S
  rw [hv]
  apply Nat.mul_le_mul_left
  by_contra! h
  apply hfresh
  rw [hv]
  rw [hv] at hp
  exact (ok _).mp (below_spec hb (Nat.pos_of_ne_zero (by intro e; simp [e] at hp)) (by omega))

-- b is a lower bound on p from previously certified covers. Seeing
-- every prime less than f at the current term forces p to exceed f.
private lemma bound {p i m : ℕ} (hhi : p ≤ 150)
    (gap : ∀ j, 0 < j → j ≤ i+2 → ¬ (∀ q : ℕ, q.Prime → q < p → q ∣ a j))
    (hm : a (i+2) = kOf (a (i+1)) * m)
    (rs : List ℕ) (j b s : ℕ) (L : Tree) (hj : j ≤ i) (hbp : b ≤ p)
    (ok : ∀ z, seen s L z = true ↔ z ∈ tab j)
    (check : replay rs (a (j+1)) b s L = true) : m ≤ p*p := by
  induction rs generalizing j b s L with
  | nil =>
    rw [replay, beq_iff_eq, wheel_eq] at check
    exfalso
    apply gap (j+1) (by omega) (by omega)
    intro q hq hlt
    exact (hq.dvd_primorial_iff.mpr (show q ≤ 149 by omega)).trans (Nat.dvd_of_mod_eq_zero check)
  | cons r rs ih =>
    let g := r / 131072
    let f := r / 512 % 256
    let d := r % 512
    let c := max b f
    let k := kernel (a (j+1)) g f
    simp only [replay, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at check
    obtain ⟨⟨⟨vc,hd,hsize⟩,hn,hb⟩,tail⟩ := check
    have hs : d ≤ c*c := hsize
    obtain ⟨hk,hk0,cov⟩ := kernel_spec vc
    have hc : c ≤ p := by
      apply max_le hbp
      by_contra! h
      apply gap (j+1) (by omega) (by omega)
      exact fun q hq hl => cov q hq (hl.trans h)
    have hx : a (j+2) = k*d := greedy ok hk hk0 hd hn hb
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · rw [hk] at hm
      have hev : m = d := Nat.eq_of_mul_eq_mul_left hk0 (hm.symm.trans hx)
      exact hev ▸ hs.trans (Nat.mul_le_mul hc hc)
    · change replay rs (k*d) c (mark s (k*d)) (addBig L (k*d)) = true at tail
      apply ih (j+1) c (mark s (k*d)) (addBig L (k*d)) hlt hc
      · intro z
        rw [seen_mark, ok, tab, List.mem_append, List.mem_singleton, next_eq, hx]
      · rw [show j+1+1=j+2 by omega, hx]
        exact tail

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private def table : List ℕ :=
  [[1025,263681,393218,263682,395777,655362,395778,655363,393220,263685,655367,917506,658945,917506,658947,917506,655366,395781,655364,395783,917510,395784,655369,393224,263691,1441793,917517,1703937,1441806,917513,655371,1441793,917517,1703937,1441806,917509,655376,263696,395786,655377,2228225,1703954,395787,1441794,917517,1703937,1441808,655379,2490369,2228245],
   [917513,658951,917508,658952,917513,655377,2228225,1703955,2490369,2228246,1441794,923137,1441794,923142,1441796,917527,3014657,2490392,395793,2228225,1703955,2490369,2228244,655386,1703937,1441808,395798,1441798,917527,3014657,2490393,655377,2228225,1703954,395802,1703937,1441807,658955,1441798,658957,1703937,1441806,917515,1441800,917517,1703937,1441807,655383,3014657,2490394],
   [1703938,1448449,1703938,1448456,1703939,1441821,3801089,3014687,4063233,3801120,263707,393250,2228226,1712641,2228226,1712647,2228225,1703955,2490369,2228245,917520,655389,3801089,3014687,4063233,3801121,1441796,917541,4849665,4063270,2490369,2228246,1441797,917527,3014657,2490392,395805,3801089,3014687,4063233,3801122,2228225,1703955,2490369,2228244,655399,1703938,1441833,5373953,4849707],
   [5636097,5373999,6160385,5636147,2228226,1703988,1703941,1441819,395813,4849665,4063273,5373953,4849707,5636097,5373996,1441800,917550,3014657,2490392,658967,3014657,2490394,1703939,1441806,917521,2228225,1703954,658971,917529,655413,6946817,6160441,2490370,2228282,3801089,3014687,4063233,3801120,395823,6160385,5636145,917537,1441801,917541,4849665,4063270,2490370,2237953,2490370,2237960],
   [2490371,2228265,5373953,4849707,5636097,5373996,1441797,917550,3014658,2502145,3014658,2502152,3014659,2490415,6160385,5636149,6946817,6160442,3801090,3029505,3801090,3029511,3801089,3014687,4063233,3801120,917523,2490369,2228244,658978,2228225,1703954,917556,1703939,1441821,3801089,3014687,4063233,3801120,655419,7733249,6946877,7995393,7733315,8781825,7995460,2228229,1703972,395829,6946817],
   [6160439,1441799,917563,7733249,6946877,7995393,7733313,1703938,1441859,8781825,7995460,2228227,1703971,917573,3014658,2490439,9306113,8781897,9568257,9306186,4849665,4063270,2490373,2228263,1703943,1441833,5373953,4849707,5636097,5373996,1441805,1703942,1441806,917583,10354689,9568337,393275,7733249,6946877,7995393,7733310,4063234,3816961,4063234,3816968,4063235,3801152,263763,10878977,10354775],
   [3801090,3014745,11665409,10879067,1703940,1441808,917573,3014657,2490392,658981,4849665,4063270,2490369,2228246,1441817,655427,8781825,7995460,2228227,1704007,9306113,8781897,9568257,9306186,4849666,4082177,4849666,4082184,4849667,4063311,10354689,9568338,5373954,4870657,5373954,4870663,5373953,4849707,5636097,5373998,3014657,2490394,1703940,1441839,6160385,5636145,917517,1703943,1441807,658995],
   [2228225,1703954,917575,9306113,8781897,9568257,9306186,4849665,4063270,2490371,2228264,655452,3014661,2490415,6160385,5636144,395855,10354689,9568337,655443,10878977,10354774,5636098,5395969,5636098,5395976,5636099,5374040,1441798,923147,1441796,923149,1703941,923153,2228225,1703955,2490369,2228246,1441799,917593,11665409,10879070,6160386,5660161,6160386,5660168,6160387,5636193,12713985,11665509],
   [13238273,12714087,13500417,13238376,1703941,1441898,6946818,6187521,6946818,6187526,6946817,6160435,2228231,1703988,1703944,1441885,4063234,3801185,12713985,11665507,1441800,917605,13238273,12714087,13500417,13238379,14024705,13500524,395858,5373953,4849707,5636097,5373998,3014659,2490415,6160385,5636144,658997,6946817,6160440,917533,3801089,3014687,4063233,3801122,2228225,1703954,659001,2490369,2228245],
   [917554,655469,14286849,14024815,4849666,4063345,14811137,14286962,2490375,2228282,3801093,3014715,7733249,6946877,7995393,7733310,4063237,3801152,395859,10878977,10354773,2228226,1704025,11665409,10879071,2490370,2228321,12713985,11665509,13238273,12714087,13500417,13238376,1703942,1441898,6946817,6160439,1441815,3014657,2490392,917611,14024705,13500525,14286849,14024815,4849665,4063270,2490369,2228244,659002],
   [3801089,3014687,4063233,3801120,917543,1703940,1441833,5373953,4849707,5636097,5373997,655467,14024705,13500525,14286849,14024817,14811137,14286964,3801091,3014774,7733250,6977025,7733250,6977031,7733249,6946877,7995393,7733315,8781825,7995460,2228227,1703973,4849665,4063270,2490371,2228263,1703947,1441806,917617,14811137,14286963,3014658,2490484,3801091,3014715,7733249,6946877,7995393,7733310,4063235],
   [3801152,655477,1703941,1441913,1441802,917627,5373954,4849791,16646145,14811265,5636098,5374083,17170433,16646278,8781825,7995460,2228232,1704073,17956865,17170570,3014663,2490439,9306113,8781896,395895,2228225,1703955,2490369,2228247,3014657,2490393,917577,9568257,9306186,4849669,4063308,2490376,2228363,18219009,17957005,6160386,5636239,1703949,1703952,1441819,917626,7995394,7764481,7995394,7764488],
   [7995395,7733375,16646145,14811264,263829,19529729,18219159,19791873,19529881,2228229,1704092,1703947,1441871,10354689,9568337,395901,655442,5373957,4849747,10878977,10354774,5636101,5374039,3801095,3014745,11665409,10879068,3014664,2490525,20578305,19792031,6946818,6160547,21364737,20578471,21889025,21364905,1703943,1441963,2490373,2228397,22675457,21889201,7733250,6946995,23461889,22675637,23724033,23462071,7995394],
   [7733434,4063239,3801182,6160389,5636192,395903,16646145,14811266,1703943,1441859,8781825,7995460,2228230,1704067,17170433,16646281,17956865,17170570,3014657,2490392,659015,9306113,8781897,9568257,9306191,10354689,9568337,917575,9306113,8781897,9568257,9306186,4849667,4063307,659026,5373953,4849707,5636097,5373998,3014659,2490415,6160385,5636144,917643,18219009,17957005,6160385,5636147,2228226,1703988],
   [1703947,1441819,659027,10878977,10354775,3801089,3014687,4063233,3801122,2228225,1703954,917649,3801090,3014805,19529729,18219159,19791873,19529880,2490374,2228379,4063234,3801245,20578305,19792030,10354689,9568336,655547,2228226,1703954,1441820,917695,25034753,23724225,25296897,25034946,12713985,11665509,13238273,12714086,2228235,1704039,13500417,13238376,1703952,1441989,25821185,25297095,26083329,25821385,8781826],
   [7995599,3014661,2490577,2490369,2228246,1441821,3801089,3014687,4063233,3801120,917715,27656193,26083540,6946821,6160491,14024705,13500524,395935,6946817,6160439,1441841,917561,2490370,2228282,3801089,3014686,659033,11665409,10879067,1703939,1441889,12713985,11665509,13238273,12714087,13500417,13238376,1703944,1441898,6946817,6160440,917563,7733249,6946877,7995393,7733310,4063233,3801120,659051,14024705],
   [13500525,14286849,14024815,4849665,4063270,2490369,2228245,917667,21364737,20578468,5373955,4849747,10878977,10354773,2228231,1704022,5636099,5374040,1441831,1703946,1441833,5373953,4849707,5636097,5373998,3014657,2490392,917671,21889025,21364905,1703940,1441965,22675457,21889202,11665409,10879068,3014662,2490547,23461889,22675637,23724033,23462073,4849666,4063419,2228226,1703955,2490369,2228246,1441839,6160385],
   [5636145,917598,6160387,5636191,2490375,2228321,12713985,11665508,655573,9306114,8782042,14286849,14024815,4849671,4063345,14811137,14286962,2490379,2228340,3801096,3014875,9568258,9306333,2228233,1448461,1703940,1448465,2228229,1448467,2490369,2228246,1703948,923159,3014657,2490397,3801089,3014687,4063233,3801120,1441805,1703953,2228227,1703955,2490369,2228246,1441806,923173,4849665,4063273,5373953],
   [4849707,5636097,5373998,3014657,2490394,1703951,917635,17170433,16646278,8781826,8029697,8781826,8029704,8781827,7995528,2228229,1704073,17956865,17170571,18219009,17957006,9306114,8818177,9306114,8818184,9306115,8781970,9568258,9343489,9568258,9343496,9568259,9306261,19529729,18219159,19791873,19529880,2490373,2228381,20578305,19792030,10354690,9608705,10354690,9608712,10354691,9568419,21364737,20578468,5373955],
   [4849830,10878978,10397185,10878978,10397192,10878979,10354855,21889025,21364905,1703943,1441965,22675457,21889202,11665410,10924545,11665410,10924552,11665411,10879155,23461889,22675637,23724033,23462072,3014661,2490559,25034753,23724225,25296897,25034946,12713986,11715073,12713986,11715080,12713987,11665605,25821185,25297095,26083329,25821386,13238274,12765697,13238274,12765704,13238275,12714190,13500418,13291009,13500418,13291016,13500419],
   [13238480,1703945,1442003,27656193,26083540,6946819,6160598,14024706,13555201,14024706,13555208,14024707,13500634,14286850,14080513,14286850,14080520,14286851,14024925,2228235,1442015,29229057,27656418,14811138,14344705,14811138,14344711,14811137,14286964,3801091,3014715,7733249,6946877,7995393,7733310,4063235,3801152,917569,1703943,1441859,8781825,7995460,2228231,1703972,659063,2228226,1704063,16646145,14811267,17170433],
   [16646277,2490370,2228358,8781825,7995460,2228229,1704007,9306113,8781897,9568257,9306186,4849667,4063308,2490373,2228303,10354689,9568337,917695,25034753,23724225,25296897,25034949,25821185,25297095,26083329,25821386,13238273,12714087,13500417,13238376,1703945,1441898,6946819,6160491,14024705,13500525,14286849,14024815,4849665,4063270,2490375,2228263,1703952,1441861,3014658,2490439,9306113,8781897,9568257,9306187],
   [655587,29753345,29229285,30015489,29753576,3801093,3014889,30539777,30015724,7733251,6947055,31326209,30540017,31588353,31326455,2490369,2228247,3014657,2490394,1703948,1448471,3014657,2490397,3801089,3014687,4063233,3801125,4849665,4063273,5373953,4849707,5636097,5373999,6160385,5636149,6946817,6160438,1703953,2228236,1703955,2490369,2228244,1442015,29229057,27656419,29753345,29229285,30015489,29753577,30539777],
   [30015724,7733253,6946938,7995397,7733371,5373959,4849788,4063240,3801325,10354690,9568495,31326209,30540017,31588353,31326451,393464,4063237,3801339,32899073,31588606,16646146,14876161,16646146,14876166,16646145,14811264,395981,5373954,4849875,27656193,26083543,5636098,5374173,2228230,1442015,29229057,27656418,14811137,14286963,3014663,2490484,3801094,3014883,29753345,29229285,30015489,29753577,30539777,30015723,6160386],
   [5636332,7733251,6946935,2228227,1703955,2490369,2228244,917751,2490369,2228247,3014657,2490394,1703958,1442041,10878978,10354939,32899073,31588605,3014657,2490392,1441827,917633,5636103,5374083,17170433,16646278,8781829,7995528,2228237,1704073,17956865,17170570,3014667,2490507,18219009,17957005,6160391,5636238,9306117,8781968,396013,10354689,9568336,659081,17956865,17170571,18219009,17957013,19529729,18219159],
   [19791873,19529881,2228226,1703989,6946817,6160440,917743,31326209,30540017,31588353,31326451,655616,263937,33685505,32899333,3801093,3014919,34471937,33685771,11665410,10879245,35258369,34472207,35520513,35258645,36306945,35520791,4063237,3801369,36831233,36307227,37093377,36831521,2228231,1704227,12713986,11665700,9568261,9306260,4849672,4063525,38404097,37093673,1441815,3014657,2490392,923183,6160385,5636149,6946817],
   [6160442,3801089,3014687,4063233,3801120,1441809,2228228,1703954,923195,7733249,6946877,7995393,7733315,8781825,7995460,2228228,1704007,9306113,8781897,9568257,9306186,4849665,4063270,2490371,2228265,5373953,4849707,5636097,5373996,1441811,2490369,2228244,923215,10354689,9568339,10878977,10354775,3801089,3014687,4063233,3801120,1441829,4849665,4063273,5373953,4849707,5636097,5373999,6160385,5636145],
   [917653,19529729,18219159,19791873,19529880,2490381,2228377,2228240,1704239,13238274,12714291,40239105,38404405,13500418,13238583,40763393,40239417,41025537,40763706,20578305,19792030,10354693,9568415,6946823,6160546,396020,7995395,7733371,5373953,4849707,5636097,5373997,659101,20578305,19792033,3014658,2490531,21364737,20578468,5373955,4849747,10878977,10354774,5636099,5374039,3801089,3014687,4063233,3801120,917751],
   [2490369,2228244,1703947,1441916,4063238,3801337,10878977,10354773,2228228,1704023,3801090,3014745,11665409,10879068,3014663,2490415,6160385,5636144,659111,21889025,21364905,1703941,1441963,2490370,2228283,7733249,6946877,7995393,7733311,917629,655677,41549825,41025857,14024706,13500739,2490377,1712657,2228228,1712659,2490373,1712663,3014657,2490397,3801089,3014687,4063233,3801120,2228231,1704193,33685505],
   [32899334,17170434,16713217,17170434,16713224,17170435,16646407,34471937,33685773,35258369,34472207,35520513,35258642,17956866,17240577,17956866,17240584,17956867,17170709,36306945,35520790,18219010,18028033,18219010,18028040,18219011,17957145,36831233,36307227,37093377,36831521,2228233,1704229,38404097,37093672,4849669,4063530,19529730,18295297,19529730,18295304,19529731,18219310,19791874]].flatten

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem replay_ok : replay table 1 1 2 (fresh 5) = true := by
  decide +kernel

end Greedy364246

open Greedy364246

theorem OMA.solution : OMA.R_oeis_a364246_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro p i m hhi hp gap hm _
  refine bound hhi gap hm table 0 1 2 (fresh 5) (Nat.zero_le i) hp.one_lt.le ?_ ?_
  · intro z
    change seen (mark 0 1) (addBig (fresh 5) 1) z = true ↔ z ∈ ([1] : List ℕ)
    rw [seen_mark]
    by_cases h : z ≤ 2048 <;> simp [seen, h, search_fresh]
  · exact replay_ok
