import OMAStatements.S_oeis_a384004
import Mathlib

/-! First occurrences of smooth-number ranks. Numerical candidates in the hint table are from Michael De Vlieger's OEIS A384004 b-file. All positive ranks, minimality tests, and square-cube coverage used below are verified in the kernel. -/

namespace PowerfulSmoothMinima
open OMA.S_oeis_a384004

private def powers (p t : ℕ) := (Finset.range (t+1)).image (fun i => p^i)

private theorem in_powers {p t m : ℕ} :
    m ∈ powers p t ↔ ∃ i ≤ t, p^i=m := by simp [powers]

private theorem power_factors {p i : ℕ} (pp : p.Prime) : (p^i).primeFactors ⊆ {p} := by
  cases i with
  | zero => simp
  | succ i => simp [Nat.primeFactors_pow _ (Nat.succ_ne_zero _),pp.primeFactors]

theorem rank_prime_power {p : ℕ} (pp : p.Prime) (e : ℕ) : A010846 (p^e)=e+1 := by
  by_cases ez : e=0
  · subst e; rw [pow_zero]; decide +kernel
  have hset : (Finset.Icc 1 (p^e)).filter (fun m => m.primeFactors ⊆ (p^e).primeFactors) =
      powers p e := by
    ext m
    rw [Finset.mem_filter,Finset.mem_Icc,in_powers,Nat.primeFactors_pow _ ez,pp.primeFactors]
    constructor
    · rintro ⟨⟨mp,le⟩,hs⟩
      have form := Nat.eq_prime_pow_of_unique_prime_dvd (p:=p) (by omega : m≠0) (by
        intro d pd dd
        exact Finset.mem_singleton.mp (hs (Nat.mem_primeFactors.mpr ⟨pd,dd,by omega⟩)))
      exact ⟨_,(Nat.pow_le_pow_iff_right pp.one_lt).mp (form ▸ le : p^m.primeFactorsList.length ≤ p^e),form.symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨pow_pos pp.pos _,Nat.pow_le_pow_right pp.pos hi⟩,power_factors pp⟩
  unfold A010846
  rw [hset,powers,Finset.card_image_of_injective _ (Nat.pow_right_injective pp.two_le)]
  simp

/-- If 2^b < p < 2^(b+1), the {2,p}-smooth integers through 2p are
the powers 1,...,2^(b+1) together with p and 2p. -/
theorem rank_twice_prime {p b : ℕ} (pp : p.Prime) (hp : 2 < p)
    (lo : 2^b < p) (hi : p < 2^(b+1)) : A010846 (2*p)=b+4 := by
  have fs : (2*p).primeFactors = {2,p} := by
    simp [Nat.primeFactors_mul (by decide : 2≠0) pp.ne_zero,Nat.prime_two.primeFactors,pp.primeFactors]
  have hset : (Finset.Icc 1 (2*p)).filter (fun m => m.primeFactors ⊆ (2*p).primeFactors) =
      insert p (insert (2*p) (powers 2 (b+1))) := by
    ext m
    rw [Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_insert,in_powers]
    constructor
    · rintro ⟨⟨mp,ml⟩,hs⟩
      by_cases div : p ∣ m
      · obtain ⟨q,hq⟩ := div
        have q0 : q≠0 := by rintro rfl; simp_all
        have qle : q ≤ 2 := by nlinarith
        have cases : q=1 ∨ q=2 := by omega
        rcases cases with rfl | rfl <;> simp_all [Nat.mul_comm]
      · have form := Nat.eq_prime_pow_of_unique_prime_dvd (p:=2) (by omega : m≠0) (by
          intro d pd hd
          have hm := hs (Nat.mem_primeFactors.mpr ⟨pd,hd,by omega⟩)
          rw [fs,Finset.mem_insert,Finset.mem_singleton] at hm
          rcases hm with h | rfl
          · exact h
          · exact False.elim (div hd))
        refine Or.inr (Or.inr ⟨_,?_,form.symm⟩)
        have bound : 2^m.primeFactorsList.length < 2^((b+1)+1) := by
          rw [← form,pow_succ (2:ℕ) (b+1)]; omega
        have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp bound
        omega
    · rintro (rfl | rfl | ⟨i,hi',rfl⟩)
      · exact ⟨⟨pp.pos,by omega⟩,Nat.primeFactors_mono (by simp) (by positivity)⟩
      · exact ⟨⟨by omega,le_rfl⟩,fun _ h => h⟩
      · have lb := Nat.pow_le_pow_right (by decide : 0 < 2) hi'
        rw [pow_succ (2:ℕ) b] at lb
        refine ⟨⟨pow_pos (by decide : 0 < (2:ℕ)) _,by omega⟩,?_⟩
        rw [fs]
        exact (power_factors Nat.prime_two).trans (by simp)
  have not_pow {i : ℕ} : ¬ p ∣ 2^i := by
    intro h
    have d := pp.dvd_of_dvd_pow h
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega
  have np : p ∉ powers 2 (b+1) := by
    rintro hm; obtain ⟨i,_,he⟩ := in_powers.mp hm; exact not_pow (he ▸ dvd_rfl : p ∣ 2^i)
  have n2p : 2*p ∉ powers 2 (b+1) := by
    intro hm; obtain ⟨i,_,he⟩ := in_powers.mp hm; exact not_pow (by rw [he]; simp)
  unfold A010846
  rw [hset,Finset.card_insert_of_notMem (by simp [np,show p ≠ 2*p by omega]),Finset.card_insert_of_notMem n2p,
    powers,Finset.card_image_of_injective _ (Nat.pow_right_injective (by decide : 2≤2))]
  simp [Nat.add_assoc]

/-- No prime power with exponent at least four is a first occurrence. -/
theorem earlier_prime_power {p e : ℕ} (pp : p.Prime) (he : 4 ≤ e) :
    ∃ k, 0 < k ∧ k < p^e ∧ A010846 k=A010846 (p^e) := by
  let b:=e-3
  have bp : 1 ≤ b := by dsimp [b]; omega
  have lo : 2 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0<2) bp
  obtain ⟨q,pq,ql,qu⟩ := Nat.exists_prime_lt_and_le_two_mul (2^b) (by positivity)
  have qlt : q < 2^(b+1) := by
    rw [pow_succ]
    have ne : q ≠ 2*2^b := by
      rintro rfl
      exact (Nat.not_prime_mul (by decide : 2≠1) (by omega)) pq
    omega
  refine ⟨2*q,by omega,?_,?_⟩
  · have eq : b+3=e := by dsimp [b]; omega
    have l : 2*q < 2^(b+3) := by
      rw [show b+3=b+1+1+1 by omega,pow_succ (2:ℕ) (b+1+1),pow_succ (2:ℕ) (b+1)]
      omega
    rw [eq] at l
    exact l.trans_le (Nat.pow_le_pow_left pp.two_le _)
  · rw [rank_twice_prime pq (by omega) ql qlt,rank_prime_power pp]; dsimp [b]; omega

end PowerfulSmoothMinima

namespace PowerfulSmoothMinima
open OMA.S_oeis_a384004

private def row (s : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun m => m.primeFactors ⊆ s)

private theorem in_row {s : Finset ℕ} {m n : ℕ} :
    m ∈ row s n ↔ (1 ≤ m ∧ m ≤ n) ∧ m.primeFactors ⊆ s := by simp [row]

private theorem row_insert {p n : ℕ} {s : Finset ℕ} (pp : p.Prime) (fresh : p ∉ s) :
    (row (insert p s) n).card = (row s n).card + (row (insert p s) (n/p)).card := by
  let a := row s n
  let b := row (insert p s) (n/p)
  have image_mem (v : ℕ) (hv : v ∈ b) : v*p ∈ row (insert p s) n := by
    obtain ⟨⟨vp,vl⟩,sup⟩ := in_row.mp hv
    apply in_row.mpr
    refine ⟨⟨Nat.mul_pos vp pp.pos,(Nat.le_div_iff_mul_le pp.pos).mp vl⟩,?_⟩
    rw [Nat.primeFactors_mul (by omega) pp.ne_zero,pp.primeFactors]
    exact Finset.union_subset sup (by simp)
  have eq : row (insert p s) n = a ∪ b.image (fun v => v*p) := by
    ext m
    rw [Finset.mem_union,Finset.mem_image]
    constructor
    · intro hm
      obtain ⟨⟨mp,ml⟩,sup⟩ := in_row.mp hm
      by_cases divides : p ∣ m
      · obtain ⟨v,rfl⟩ := divides
        have vp : 0<v := by by_contra! h; simp_all
        right
        refine ⟨v,in_row.mpr ⟨⟨vp,(Nat.le_div_iff_mul_le pp.pos).mpr (by simpa [Nat.mul_comm] using ml)⟩,?_⟩,Nat.mul_comm _ _⟩
        exact (Nat.primeFactors_mono (by simp) (by omega : p*v ≠ 0)).trans sup
      · left
        refine in_row.mpr ⟨⟨mp,ml⟩,?_⟩
        intro q hq
        rcases Finset.mem_insert.mp (sup hq) with rfl | h
        · exact False.elim (divides (Nat.mem_primeFactors.mp hq).2.1)
        · exact h
    · rintro (h | ⟨v,h,rfl⟩)
      · have hm := in_row.mp h
        exact in_row.mpr ⟨hm.1,hm.2.trans (Finset.subset_insert _ _)⟩
      · exact image_mem _ h
  have dis : Disjoint a (b.image fun v => v*p) := by
    apply Finset.disjoint_left.mpr
    intro m hm hv
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hv
    have hh := in_row.mp hm
    exact fresh (hh.2 (Nat.mem_primeFactors.mpr ⟨pp,by simp,by omega⟩))
  rw [eq,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective]
  exact fun u v h => Nat.eq_of_mul_eq_mul_right pp.pos h

private theorem row_empty {n : ℕ} (hn : 0<n) : row ∅ n={1} := by
  ext m; rw [Finset.mem_singleton,in_row]
  constructor
  · rintro ⟨⟨hp,_⟩,sub⟩
    by_contra hm
    have pr := Nat.minFac_prime hm
    exact Finset.notMem_empty _ (sub (Nat.mem_primeFactors.mpr ⟨pr,Nat.minFac_dvd _,by omega⟩))
  · rintro rfl; exact ⟨⟨by decide,hn⟩,by simp⟩

private def count : ℕ → List ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _+1, _, 0 => 0
  | _+1, [], _+1 => 1
  | f+1, p::ps, n+1 => count f ps (n+1) + count f (p::ps) ((n+1)/p)

private theorem count_eq (fuel : ℕ) (ps : List ℕ) (n : ℕ)
    (enough : ps.length+n < fuel) (pr : ∀ p ∈ ps, Nat.Prime p) (distinct : ps.Nodup) :
    count fuel ps n=(row ps.toFinset n).card := by
  induction fuel generalizing ps n with
  | zero => omega
  | succ fuel ih =>
    cases n with
    | zero => simp [count,row]
    | succ n =>
      cases ps with
      | nil => simp [count,row_empty]
      | cons p ps =>
        have pp := pr p (by simp)
        have sub : ∀ q ∈ ps, Nat.Prime q := fun q h => pr q (List.mem_cons_of_mem _ h)
        have divlt : (n+1)/p < n+1 := Nat.div_lt_self (Nat.zero_lt_succ n) pp.one_lt
        simp only [List.length_cons] at enough
        rw [count,List.toFinset_cons,row_insert pp (by simpa using (List.nodup_cons.mp distinct).1)]
        rw [ih ps (n+1) (by omega) sub (List.nodup_cons.mp distinct).2,
            ih (p::ps) ((n+1)/p) (by simp only [List.length_cons];omega) pr distinct]
        simp

private def fastRank (k : ℕ) : ℕ :=
  let ps := k.primeFactorsList.dedup
  count (ps.length+k+1) ps k

theorem fastRank_eq (k : ℕ) : fastRank k=A010846 k := by
  unfold fastRank
  rw [count_eq _ _ _ (by omega) (by simpa using (fun p h => Nat.prime_of_mem_primeFactorsList h : ∀ p ∈ k.primeFactorsList, Nat.Prime p)) (List.nodup_dedup _)]
  have s : k.primeFactorsList.dedup.toFinset=k.primeFactors := by
    ext p
    change p ∈ k.primeFactorsList.dedup.toFinset ↔ p ∈ k.primeFactorsList.toFinset
    simp only [List.mem_toFinset,List.mem_dedup]
  rw [s]; rfl
end PowerfulSmoothMinima
namespace PowerfulSmoothMinima
open OMA.S_oeis_a384004

private def known (n : ℕ) : ℕ :=
  match n with
  | 1 => 1 | 3 => 4 | 4 => 8 | 14 => 36 | 21 => 108 | 83 => 900 | 104 => 1800
  | _ => 0

private def checkMin (k : ℕ) : Bool := decide (known (fastRank k) ≤ k)

private theorem block_true {f : ℕ → Bool} {start size k : ℕ}
    (h : (List.range size).all (fun j => f (start+j)) = true)
    (lower : start ≤ k) (upper : k < start+size) : f k = true := by
  have hj : k-start ∈ List.range size := List.mem_range.mpr (by omega)
  simpa only [Nat.add_sub_of_le lower] using List.all_eq_true.mp h (k-start) hj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem first_known {k : ℕ} (hk : k ≤ 1800) (pos : 0<k) :
    known (fastRank k) ≤ k := by
  apply of_decide_eq_true
  change checkMin k = true
  -- MIN_CHECKS
  by_cases h1 : k < 81
  · exact block_true (start:=1) (size:=80) (by decide +kernel) (by omega) h1
  by_cases h81 : k < 161
  · exact block_true (start:=81) (size:=80) (by decide +kernel) (by omega) h81
  by_cases h161 : k < 241
  · exact block_true (start:=161) (size:=80) (by decide +kernel) (by omega) h161
  by_cases h241 : k < 321
  · exact block_true (start:=241) (size:=80) (by decide +kernel) (by omega) h241
  by_cases h321 : k < 401
  · exact block_true (start:=321) (size:=80) (by decide +kernel) (by omega) h321
  by_cases h401 : k < 481
  · exact block_true (start:=401) (size:=80) (by decide +kernel) (by omega) h401
  by_cases h481 : k < 561
  · exact block_true (start:=481) (size:=80) (by decide +kernel) (by omega) h481
  by_cases h561 : k < 641
  · exact block_true (start:=561) (size:=80) (by decide +kernel) (by omega) h561
  by_cases h641 : k < 721
  · exact block_true (start:=641) (size:=80) (by decide +kernel) (by omega) h641
  by_cases h721 : k < 801
  · exact block_true (start:=721) (size:=80) (by decide +kernel) (by omega) h721
  by_cases h801 : k < 881
  · exact block_true (start:=801) (size:=80) (by decide +kernel) (by omega) h801
  by_cases h881 : k < 961
  · exact block_true (start:=881) (size:=80) (by decide +kernel) (by omega) h881
  by_cases h961 : k < 1041
  · exact block_true (start:=961) (size:=80) (by decide +kernel) (by omega) h961
  by_cases h1041 : k < 1121
  · exact block_true (start:=1041) (size:=80) (by decide +kernel) (by omega) h1041
  by_cases h1121 : k < 1201
  · exact block_true (start:=1121) (size:=80) (by decide +kernel) (by omega) h1121
  by_cases h1201 : k < 1281
  · exact block_true (start:=1201) (size:=80) (by decide +kernel) (by omega) h1201
  by_cases h1281 : k < 1361
  · exact block_true (start:=1281) (size:=80) (by decide +kernel) (by omega) h1281
  by_cases h1361 : k < 1441
  · exact block_true (start:=1361) (size:=80) (by decide +kernel) (by omega) h1361
  by_cases h1441 : k < 1521
  · exact block_true (start:=1441) (size:=80) (by decide +kernel) (by omega) h1441
  by_cases h1521 : k < 1601
  · exact block_true (start:=1521) (size:=80) (by decide +kernel) (by omega) h1521
  by_cases h1601 : k < 1681
  · exact block_true (start:=1601) (size:=80) (by decide +kernel) (by omega) h1601
  by_cases h1681 : k < 1761
  · exact block_true (start:=1681) (size:=80) (by decide +kernel) (by omega) h1681
  by_cases h1761 : k < 1801
  · exact block_true (start:=1761) (size:=40) (by decide +kernel) (by omega) h1761
  omega
end PowerfulSmoothMinima

namespace PowerfulSmoothMinima
open OMA.S_oeis_a384004

/- Candidate witnesses from Michael De Vlieger's OEIS b-file. Every rank is checked below. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private def hint (n : ℕ) : ℕ := (#[0,1,2,4,8,6,10,22,12,44,18,24,50,98,36,48,54,224,30,42,70,108,66,78,162,102,60,138,84,174,260,132,90,126,228,354,120,234,168,350,306,150,516,408,180,252,552,696,294,240,336,612,378,270,1416,300,702,1332,360,504,1155,792,1365,588,450,480,1656,1056,210,540,1188,600,882,2052,770,1008,720,330,750,462,390,810,546,900,960,3264,510,714,570,3042,3465,798,2030,966,690,1254,420,1440,1482,1500,1218,870,1620,1914,1800,660,1110,924,2418,780,1092,1806,1290,2250,1410,630,1428,3102,1140,4116,1596,1770,1830,1932,990,2964,1386,3080,1170,1638,2190,840,2370,2574,2490,2142,1530,2670,1710,2220,1320,1848,2898,2184,1560,1050,3390,2820,5382,3432,3810,2040,3180,4956,1650,2280,1260,1950,3864,4710,6132,2760,5010,4260,1980,2550,1470,2850,3276,2340,3720,5148,5340,8484,1680,3450,3060,4788,4440,5310,3420,4920,3696,1890,4350,8310,4650,3120,7620,9330,6570,4158,2100,7812,4914,4080,5220,3510,7320,4560,6426,3300,8040,5082,3900,5520,2520,3630,5130,7380,9438,5544,5100,3960,5700,6210,7440,13620,2940,9540,7098,8568,6468,6900,5070,3150,10980,8370,3360,6840,12060,4950,7392,9990,8736,5280,8280,13728,14220,11070,3780,11424,11100,7650,15444,12690,5940,11160,17460,8160,4200,12852,7020,14100,4410,9702,13320,6600,9180,11040,7800,15480,18090,22860,10260,7260,5040,10830,10200,13920,12420,5250,7920,20286,21300,16650,9360,12474,5670,13800,12936,5880,16740,2310,8910,10140,28890,19278,12750,10530,6300,18600,14250,27456,9900,2730,13770,25440,11700,10560,13090,22848,25380,10890,16632,15300,7350,14630,7560,17100,21750,11880,16320,3570,17290,4290,6006,14040,17340,8400,29520,22932,3990,15210,13200,8820,15600,29970,26100,20520,32890,41184,5610,7854,21660,20400,14850,34830,22800,4830,17550,6270,28210,6630,35520,10500,18720,22950,25872,30576,7410,10374,41280,10626,11340,33670,7590,11760,31050,6090,41070,21060,12558,34398,29568,8970,6510,27540,12600,19800,34500,42770,13398,13230,13440,40810,9570,14322,24960,15834,21780,25350,4620,18354,26180,45430,11310,42588,15120,12090,13110,28842,44226,26598,8610,5460,24750,44160,40656,9030,22134,32538,14790,23142,18942,17010,31200,14430,24738,9870,17640,13530,45276,14190,12012,8580,7140,21714,29700,54740,18900,25662,11130,15510,20010,52780,31680,7980,20160,54834,21090,18330,20580,15708,21000,11220,12390,17490,27258,21930,12810,28182,17556,18564,20670,22680,9660,13260,19470,29172,14070,30954,6930,20130,28290,14820,14910,32604,23790,15330,25200,33726,32190,8190,25116,30210,26250,26460,26880,23430,12180,16590,17940,24090,56994,38346,33630,13020,37410,32844,28470,18018,29400,28644,12870,51612,52360,18690,10710,30870,23460,40710,20460,31500,42090,22620,29370,11970,26220,20370,23562,54450,33600,56238,34710,9240,44268,16830,21630,40404,26334,48990,17220,37830,22890,33330,18810,18060,23730,10920,14490,28860,35310,46956,27060,31878,35340,22230,28380,19740,42510,31980,58548,24024,22770,41160,26670,37740,59202,31020,17160,104040,58710,41910,14280,22260,18270,28770,36660,41820,29190,11550,51090,43860,19530,45870,15960,47250,64428,28710,24780,49020,22440,35112,25620,92130,30690,13650,49830,32970,58110,51030,33930,25080,26520,23310,52500,28140,35070,19320,60606,55110,89166,29820,29640,44220,50232,21450,30660,36630,60180,25830,17850,13860,47430,76692,27090,43290,67260,40110,70590,35880,33180,53592,41370,19950,16380,47970,28050,57288,92106,98154,60030,54780,50310,26040,69630,36036,38280,37380,31350,98430,46830,86814,82824,25740,24150,45240,48090,16170,48930,52440,40740,21420,88530,50190,84660,31080,42420,93210,37950,71910,80910,19110,37170,23940,52668,44940,42042,33660,79380,55230,63240,34440,71940,97812,30450,56910,81090,84000,18480,37620,59010,59430,90630,145140,32550,66330,54978,96690,24990,44460,78390,39480,21840,51150,53340,85560,48048,64974,45540,55020,27930,60450,65730,98532,66570,49770,80388,57540,38850,20790,58380,34320,110124,70770,52290,92430,61050,62832,36540,28560,73290,82650,24570,43050,54054,33810,39060,88350,70224,77070,45150,125070,31920,61380,44880,23100,70950,80430,67860,38610,81690,93786,70140,117600,49350,53040,84210,50160,63630,72660,27300,101970,64890,134316,75180,42630,59280,38640,67410,73260,90930,25410,126060,35910,50490,93030,60720,80220,42900,51660,95970,119658,82740,96810,54180,56430,71760,35700,114576,85140,122094,61950,184440,69720,27720,102270,88620,64050,43470,54390,100650,56100,39900,82530,86394,74760,72072,93840,109410,32760,120582,96180,70350,66300,90480,62700,60270,80730,128040,66780,81480,96720,74100,143820,118230,51480,48300,94248,93870,84840,54810,155430,107940,35490,86520,62160,105336,75900,42840,32340,161370,82950,120780,76860,112980,84084,102690,55770,115440,67320,105210,47880,135030,118860,38220,108240,108990,120666,147378,72240,34650,75240,142170,93450,95700,133110,114030,69930,134160,89460,106680,65100,144540,88920,40950,78960,122892,120330,36960,86730,153930,96096,49980,86190,77490,125370,115080,158970,64350,116760,99540,116280,43680,96330,143910,89040,145740,55860,77700,104580,122100,165360,98490,53550,172410,126840,68640,176220,88830,154140,118650,148512,73080,84150,114840,41580,107310,59850,197370,165984,159900,57120,78120,90300,67620,94050,166740,140280,122220,49140,167700,89760,116130,186030,111150,158130,63840,127260,98700,112560,60690,122010,106080,129780,72450,113850,147030,46200,95370,134820,93240,170730,118560,145350,122640,160440,115290,162120,64260,173160,126126,54600,77280,170610,121440,48510,100980,91140,229152,158550,103320,204540,132720,126630,71820,132132,85800,108360,57330,91350,50820,123900,216810,134190,192390,151410,218820,128100,169650,137970,75810,133380,71400,157290,118440,119130,97440,153120,221100,181650,112200,172620,86940,136620,94380,166110,140700,55440,221430,74970,132600,274470,125400,193440,210840,120540,149100,284700,183150,187740,116550,57750,65520,153300,126420,236640,173040,206850,208950,123420,186690,168210,102960,202950,96600,162162,148680,109620,124320,68250,138180,264990,137940,189840,153720,117180,168168,107250,135450,62370,246120,70980,101430,85680,241332,255840,134640,272790,227040,111540,64680,194670,234600,73710,148050,155820,95760,166980,89250,150480,115830,121800,219780,253050,76440,294210,220080,139860,204600,177840,165750,312840,99750,203700,130200,230160,173460,69300,127890,212100,245490,192192,179340,96390,172380,115920,151470,199080,136710,210540,81900,198198,224700,301860,352440,228900,99960,107730,189750,73920,120750,266070,196980,247590,286020,155400,192150,288540,297024,200070,76230,111720,208740,419100,87360,283710,229680,301140,137280,198240,107100,216216,146160,168300,172200,204930,204960,268620,130410,242190,141570,239250,80850,180600,281610,156240,119700,310200,152250,275100,180810,135240,83160,222300,114240,179520,244020,95550,341460,162750,197400,387240,269640,291900,212160,333690,98280,185130,227700,127680,314340,223020,245280,261660,164430,207270,121380,230580,206910,326970,312900,305250,261450,324720,222600,252252,225420,175770,170520,30030,194250,277530,265440,92400,310080,190190,106470,399420,128520,154560,182280,167310,264264,499950,139650,238680,109200,302820,268380,225720,339300,171600,215250,97020,143640,182700,275940,305550,209790,225750,266760,345240,345576,375900,236880,260190,195300,114660,419520,332220,217560,101640,169050,258570,151620,327360,194880,315810,142800,201810,103950,337050,519960,173880,265200,293930,188760,267120,208320,250800,376992,241080,39270,346080,122850,296400,505920,149940,233100,465360,312312,359520,252840,301070,278250,366240,110880,266490,344520,349830,246840,297360,213150,167580,400554,113190,324324,355810,290290,131040,205920,43890,115500,219240,275880,46410,482664,336336,298350,270900,133770,489300,234360,282150,508410,320250,214500,136500,373800,443940,333450,179550,337680,691110,202860,437850,296100,382800,439560,412020,171360,318240,223080,51870,519480,124740,334530,271950,102102,367920,174930,127050,243600,355680,345870,191520,349140,279720,129360,217350,424200,584100,315840,72930,53130,313500,182070,260400,301350,222180,501410,370500,114114,364320,199500,526260,513450,561960,445410,309960,302940,572040,430650,396396,231840,273420,308550,371700,192780,81510,138600,502656,544950,471870,338580,236670,563040,62790,480690,430430,67830,563850,163800,525420,199920,561120,498330,459360,466440,355320,554730,145530,292950,704970,467250,357390,534072,138138,223440,409920,344400,563220,484380,389550,149226,171990,274560,417450,464520,562870,447300,152460,728700,214200,66990,298410,260820,376200,488040,98670,177450,361620,827610,106590,304500,504630,176358,349650,318990,239400,394800,631260,668640,540750,82110,71610,325500,161700,388290,277134,228480,455400,526350,430950,370260,180642,79170,474240,387450,166320,191100,125970,675906,308880,562650,381480,328860,174174,255360,492450,196560,91770,703800,450840,590590,620160,655980,84630,351540,201894,129030,341040,606690,321750,413280,692370,186186,583050,467460,528528,249900,495600,177870,536760,364560,433440,124410,340340,750720,309120,238602,334620,451440,546546,257040,85470,430500,144210,152490,420750,670670,374946,343200,103530,520380,132990,473760,347490,287280,218400,470250,729750,538020,267750,483630,390600,576576,546480,221130,243474,170430,194040,333270,835800,563160,110670,101010,222222,338100,312018,115710,422994,534240,229320,94710,410130,162690,487620,821520,347760,285600,576450,672840,507870,203280,287742,272118,626220,289170,579462,460460,99330,466200,123690,386100,207900,173910,532980] : Array ℕ)[n]?.getD 0
private theorem square_cube {k : ℕ} (h : Powerful k) : ∃ u v, 0 < u ∧ 0 < v ∧ k=u^2*v^3 := by
  let exp := fun p => k.factorization p
  let ue := fun p => (exp p - 3*(exp p % 2))/2
  let ve := fun p => exp p % 2
  let u := ∏ p ∈ k.primeFactors,p^ue p
  let v := ∏ p ∈ k.primeFactors,p^ve p
  refine ⟨u,v,?_,?_,?_⟩
  · exact Finset.prod_pos fun p hp => pow_pos (Nat.pos_of_mem_primeFactors hp) _
  · exact Finset.prod_pos fun p hp => pow_pos (Nat.pos_of_mem_primeFactors hp) _
  calc
    k = ∏ p ∈ k.primeFactors,p^exp p := Nat.prod_primeFactors_pow_factorization h.1.ne'
    _ = u^2*v^3 := by
      dsimp only [u,v]
      rw [← Finset.prod_pow,← Finset.prod_pow,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have mem := Nat.mem_primeFactors.mp hp
      have n2 := (mem.1.pow_dvd_iff_le_factorization h.1.ne').mp (h.2 p mem.1 mem.2.1)
      rw [←pow_mul,←pow_mul,←pow_add]
      congr 1
      dsimp [ue,ve,exp]
      omega

private theorem realises (n : ℕ) (hn : 0<n) : 0 < a n ∧ A010846 (a n)=n := by
  have cap : A010846 (2^(n-1))=n := by rw [rank_prime_power Nat.prime_two]; omega
  exact Nat.sInf_mem (s:={k : ℕ | 0<k ∧ A010846 k=n}) ⟨2^(n-1),by positivity,cap⟩

private theorem first_le {k n : ℕ} (pos : 0<k) (hit : A010846 k=n) : a n ≤ k :=
  Nat.sInf_le ⟨pos,hit⟩

private def smallIndices : Finset ℕ := {1,3,4,14,21,83,104}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem seven_values {n : ℕ} (hn : n ∈ smallIndices) :
    a n=known n ∧ Powerful (known n) := by
  have h : 0 < n ∧ 0 < known n ∧ known n ≤ 1800 ∧ fastRank (known n)=n ∧
      (∀ p ∈ (known n).primeFactors, p^2 ∣ known n) := by
    simp only [smallIndices,Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨pos,kpos,ub,hit,all⟩ := h
  have le := first_le kpos ((fastRank_eq _).symm.trans hit)
  have real := realises n pos
  have lo := first_known (k:=a n) (by omega) real.1
  rw [fastRank_eq,real.2] at lo
  refine ⟨by omega,kpos,?_⟩
  intro p pp dp
  exact all p (Nat.mem_primeFactors.mpr ⟨pp,dp,kpos.ne'⟩)

private def checkHint (n : ℕ) : Bool :=
  let k := hint n
  decide (0<k ∧ k ≤ 1000000 ∧ fastRank k=n)

private def checkPair (u v : ℕ) : Bool :=
  let k := u^2*v^3
  let n := fastRank k
  decide (0<n ∧ n ≤ 1519 ∧ (n ∈ smallIndices ∨ hint n < k))

private def checkRow (v : ℕ) : Bool :=
  (List.range (Nat.sqrt (1000000/v^3))).all (fun i => checkPair (i+1) v)


/- Each certificate covers a separate interval so that the kernel can replay
   the finite arithmetic without retaining the whole search in one term. -/
private def Covers (f : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ k, lo ≤ k → k < hi → f k = true

private theorem combine {f : ℕ → Bool} {lo mid hi : ℕ}
    (left : Covers f lo mid) (right : Covers f mid hi) : Covers f lo hi := by
  intro n lower upper
  by_cases h : n < mid
  · exact left n lower h
  · exact right n (Nat.le_of_not_gt h) upper


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_1 : Covers (checkHint) 1 33 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=1) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_33 : Covers (checkHint) 33 65 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=33) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_65 : Covers (checkHint) 65 97 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=65) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_97 : Covers (checkHint) 97 129 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=97) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_129 : Covers (checkHint) 129 161 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=129) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_161 : Covers (checkHint) 161 193 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=161) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_193 : Covers (checkHint) 193 225 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=193) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_225 : Covers (checkHint) 225 257 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=225) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_257 : Covers (checkHint) 257 289 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=257) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_289 : Covers (checkHint) 289 321 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=289) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_321 : Covers (checkHint) 321 353 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=321) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_353 : Covers (checkHint) 353 385 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=353) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_385 : Covers (checkHint) 385 417 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=385) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_417 : Covers (checkHint) 417 449 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=417) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_449 : Covers (checkHint) 449 481 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=449) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_481 : Covers (checkHint) 481 513 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=481) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_513 : Covers (checkHint) 513 545 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=513) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_545 : Covers (checkHint) 545 577 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=545) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_577 : Covers (checkHint) 577 609 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=577) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_609 : Covers (checkHint) 609 641 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=609) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_641 : Covers (checkHint) 641 673 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=641) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_673 : Covers (checkHint) 673 705 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=673) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_705 : Covers (checkHint) 705 737 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=705) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_737 : Covers (checkHint) 737 769 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=737) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_769 : Covers (checkHint) 769 801 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=769) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_801 : Covers (checkHint) 801 833 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=801) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_833 : Covers (checkHint) 833 865 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=833) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_865 : Covers (checkHint) 865 897 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=865) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_897 : Covers (checkHint) 897 929 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=897) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_929 : Covers (checkHint) 929 961 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=929) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_961 : Covers (checkHint) 961 993 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=961) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_993 : Covers (checkHint) 993 1025 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=993) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_1025 : Covers (checkHint) 1025 1057 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=1025) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_1057 : Covers (checkHint) 1057 1089 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=1057) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_1089 : Covers (checkHint) 1089 1121 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=1089) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_1121 : Covers (checkHint) 1121 1153 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=1121) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_1153 : Covers (checkHint) 1153 1185 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=1153) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_1185 : Covers (checkHint) 1185 1217 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=1185) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_1217 : Covers (checkHint) 1217 1249 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=1217) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_1249 : Covers (checkHint) 1249 1281 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=1249) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_1281 : Covers (checkHint) 1281 1313 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=1281) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_1313 : Covers (checkHint) 1313 1345 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=1313) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_1345 : Covers (checkHint) 1345 1377 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=1345) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_1377 : Covers (checkHint) 1377 1409 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=1377) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_1409 : Covers (checkHint) 1409 1441 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=1409) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_1441 : Covers (checkHint) 1441 1473 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=1441) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_1473 : Covers (checkHint) 1473 1505 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=1473) (size:=32) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem hintBlock_1505 : Covers (checkHint) 1505 1520 :=
  fun k lo hi => block_true (f:=(checkHint)) (k:=k) (start:=1505) (size:=15) (by decide +kernel) lo hi

private theorem checkedHint (n : ℕ) (pos : 0<n) (bound : n ≤ 1519) : 0 < hint n ∧ hint n ≤ 1000000 ∧ fastRank (hint n)=n := by
  apply of_decide_eq_true
  change checkHint n=true
  exact (combine (combine (combine (combine (combine hintBlock_1 (combine hintBlock_33 hintBlock_65)) (combine hintBlock_97 (combine hintBlock_129 hintBlock_161))) (combine (combine hintBlock_193 (combine hintBlock_225 hintBlock_257)) (combine hintBlock_289 (combine hintBlock_321 hintBlock_353)))) (combine (combine (combine hintBlock_385 (combine hintBlock_417 hintBlock_449)) (combine hintBlock_481 (combine hintBlock_513 hintBlock_545))) (combine (combine hintBlock_577 (combine hintBlock_609 hintBlock_641)) (combine hintBlock_673 (combine hintBlock_705 hintBlock_737))))) (combine (combine (combine (combine hintBlock_769 (combine hintBlock_801 hintBlock_833)) (combine hintBlock_865 (combine hintBlock_897 hintBlock_929))) (combine (combine hintBlock_961 (combine hintBlock_993 hintBlock_1025)) (combine hintBlock_1057 (combine hintBlock_1089 hintBlock_1121)))) (combine (combine (combine hintBlock_1153 (combine hintBlock_1185 hintBlock_1217)) (combine hintBlock_1249 (combine hintBlock_1281 hintBlock_1313))) (combine (combine hintBlock_1345 (combine hintBlock_1377 hintBlock_1409)) (combine hintBlock_1441 (combine hintBlock_1473 hintBlock_1505)))))) n pos (Nat.lt_succ_of_le bound)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair1_1 : Covers (fun u => checkPair u 1) 1 65 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 1)) (k:=k) (start:=1) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair1_65 : Covers (fun u => checkPair u 1) 65 129 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 1)) (k:=k) (start:=65) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair1_129 : Covers (fun u => checkPair u 1) 129 193 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 1)) (k:=k) (start:=129) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair1_193 : Covers (fun u => checkPair u 1) 193 257 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 1)) (k:=k) (start:=193) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair1_257 : Covers (fun u => checkPair u 1) 257 321 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 1)) (k:=k) (start:=257) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair1_321 : Covers (fun u => checkPair u 1) 321 385 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 1)) (k:=k) (start:=321) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair1_385 : Covers (fun u => checkPair u 1) 385 449 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 1)) (k:=k) (start:=385) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair1_449 : Covers (fun u => checkPair u 1) 449 513 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 1)) (k:=k) (start:=449) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair1_513 : Covers (fun u => checkPair u 1) 513 577 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 1)) (k:=k) (start:=513) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair1_577 : Covers (fun u => checkPair u 1) 577 641 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 1)) (k:=k) (start:=577) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair1_641 : Covers (fun u => checkPair u 1) 641 705 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 1)) (k:=k) (start:=641) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair1_705 : Covers (fun u => checkPair u 1) 705 769 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 1)) (k:=k) (start:=705) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair1_769 : Covers (fun u => checkPair u 1) 769 833 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 1)) (k:=k) (start:=769) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair1_833 : Covers (fun u => checkPair u 1) 833 897 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 1)) (k:=k) (start:=833) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair1_897 : Covers (fun u => checkPair u 1) 897 961 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 1)) (k:=k) (start:=897) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair1_961 : Covers (fun u => checkPair u 1) 961 1001 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 1)) (k:=k) (start:=961) (size:=40) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
private theorem row1 : checkRow 1 = true := by
  unfold checkRow
  rw [show Nat.sqrt (1000000/1^3) = 1000 by decide +kernel]
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 1000 := List.mem_range.mp hi
  exact (combine (combine (combine (combine pair1_1 pair1_65) (combine pair1_129 pair1_193)) (combine (combine pair1_257 pair1_321) (combine pair1_385 pair1_449))) (combine (combine (combine pair1_513 pair1_577) (combine pair1_641 pair1_705)) (combine (combine pair1_769 pair1_833) (combine pair1_897 pair1_961)))) (i+1) (by omega) (by omega)

private theorem rowCover1 : Covers checkRow 1 2 := by
  intro n lo hi
  have eq : n = 1 := by omega
  exact eq ▸ row1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair2_1 : Covers (fun u => checkPair u 2) 1 65 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 2)) (k:=k) (start:=1) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair2_65 : Covers (fun u => checkPair u 2) 65 129 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 2)) (k:=k) (start:=65) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair2_129 : Covers (fun u => checkPair u 2) 129 193 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 2)) (k:=k) (start:=129) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair2_193 : Covers (fun u => checkPair u 2) 193 257 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 2)) (k:=k) (start:=193) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair2_257 : Covers (fun u => checkPair u 2) 257 321 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 2)) (k:=k) (start:=257) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair2_321 : Covers (fun u => checkPair u 2) 321 354 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 2)) (k:=k) (start:=321) (size:=33) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
private theorem row2 : checkRow 2 = true := by
  unfold checkRow
  rw [show Nat.sqrt (1000000/2^3) = 353 by decide +kernel]
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 353 := List.mem_range.mp hi
  exact (combine (combine pair2_1 (combine pair2_65 pair2_129)) (combine pair2_193 (combine pair2_257 pair2_321))) (i+1) (by omega) (by omega)

private theorem rowCover2 : Covers checkRow 2 3 := by
  intro n lo hi
  have eq : n = 2 := by omega
  exact eq ▸ row2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair3_1 : Covers (fun u => checkPair u 3) 1 65 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 3)) (k:=k) (start:=1) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair3_65 : Covers (fun u => checkPair u 3) 65 129 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 3)) (k:=k) (start:=65) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair3_129 : Covers (fun u => checkPair u 3) 129 193 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 3)) (k:=k) (start:=129) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
private theorem row3 : checkRow 3 = true := by
  unfold checkRow
  rw [show Nat.sqrt (1000000/3^3) = 192 by decide +kernel]
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 192 := List.mem_range.mp hi
  exact (combine pair3_1 (combine pair3_65 pair3_129)) (i+1) (by omega) (by omega)

private theorem rowCover3 : Covers checkRow 3 4 := by
  intro n lo hi
  have eq : n = 3 := by omega
  exact eq ▸ row3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair4_1 : Covers (fun u => checkPair u 4) 1 65 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 4)) (k:=k) (start:=1) (size:=64) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem pair4_65 : Covers (fun u => checkPair u 4) 65 126 :=
  fun k lo hi => block_true (f:=(fun u => checkPair u 4)) (k:=k) (start:=65) (size:=61) (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
private theorem row4 : checkRow 4 = true := by
  unfold checkRow
  rw [show Nat.sqrt (1000000/4^3) = 125 by decide +kernel]
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 125 := List.mem_range.mp hi
  exact (combine pair4_1 pair4_65) (i+1) (by omega) (by omega)

private theorem rowCover4 : Covers checkRow 4 5 := by
  intro n lo hi
  have eq : n = 4 := by omega
  exact eq ▸ row4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row5 : checkRow 5 = true := by decide +kernel

private theorem rowCover5 : Covers checkRow 5 6 := by
  intro n lo hi
  have eq : n = 5 := by omega
  exact eq ▸ row5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row6 : checkRow 6 = true := by decide +kernel

private theorem rowCover6 : Covers checkRow 6 7 := by
  intro n lo hi
  have eq : n = 6 := by omega
  exact eq ▸ row6

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row7 : checkRow 7 = true := by decide +kernel

private theorem rowCover7 : Covers checkRow 7 8 := by
  intro n lo hi
  have eq : n = 7 := by omega
  exact eq ▸ row7

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row8 : checkRow 8 = true := by decide +kernel

private theorem rowCover8 : Covers checkRow 8 9 := by
  intro n lo hi
  have eq : n = 8 := by omega
  exact eq ▸ row8

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row9 : checkRow 9 = true := by decide +kernel

private theorem rowCover9 : Covers checkRow 9 10 := by
  intro n lo hi
  have eq : n = 9 := by omega
  exact eq ▸ row9

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row10 : checkRow 10 = true := by decide +kernel

private theorem rowCover10 : Covers checkRow 10 11 := by
  intro n lo hi
  have eq : n = 10 := by omega
  exact eq ▸ row10

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row11 : checkRow 11 = true := by decide +kernel

private theorem rowCover11 : Covers checkRow 11 12 := by
  intro n lo hi
  have eq : n = 11 := by omega
  exact eq ▸ row11

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row12 : checkRow 12 = true := by decide +kernel

private theorem rowCover12 : Covers checkRow 12 13 := by
  intro n lo hi
  have eq : n = 12 := by omega
  exact eq ▸ row12

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row13 : checkRow 13 = true := by decide +kernel

private theorem rowCover13 : Covers checkRow 13 14 := by
  intro n lo hi
  have eq : n = 13 := by omega
  exact eq ▸ row13

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row14 : checkRow 14 = true := by decide +kernel

private theorem rowCover14 : Covers checkRow 14 15 := by
  intro n lo hi
  have eq : n = 14 := by omega
  exact eq ▸ row14

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row15 : checkRow 15 = true := by decide +kernel

private theorem rowCover15 : Covers checkRow 15 16 := by
  intro n lo hi
  have eq : n = 15 := by omega
  exact eq ▸ row15

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row16 : checkRow 16 = true := by decide +kernel

private theorem rowCover16 : Covers checkRow 16 17 := by
  intro n lo hi
  have eq : n = 16 := by omega
  exact eq ▸ row16

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row17 : checkRow 17 = true := by decide +kernel

private theorem rowCover17 : Covers checkRow 17 18 := by
  intro n lo hi
  have eq : n = 17 := by omega
  exact eq ▸ row17

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row18 : checkRow 18 = true := by decide +kernel

private theorem rowCover18 : Covers checkRow 18 19 := by
  intro n lo hi
  have eq : n = 18 := by omega
  exact eq ▸ row18

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row19 : checkRow 19 = true := by decide +kernel

private theorem rowCover19 : Covers checkRow 19 20 := by
  intro n lo hi
  have eq : n = 19 := by omega
  exact eq ▸ row19

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row20 : checkRow 20 = true := by decide +kernel

private theorem rowCover20 : Covers checkRow 20 21 := by
  intro n lo hi
  have eq : n = 20 := by omega
  exact eq ▸ row20

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row21 : checkRow 21 = true := by decide +kernel

private theorem rowCover21 : Covers checkRow 21 22 := by
  intro n lo hi
  have eq : n = 21 := by omega
  exact eq ▸ row21

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row22 : checkRow 22 = true := by decide +kernel

private theorem rowCover22 : Covers checkRow 22 23 := by
  intro n lo hi
  have eq : n = 22 := by omega
  exact eq ▸ row22

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row23 : checkRow 23 = true := by decide +kernel

private theorem rowCover23 : Covers checkRow 23 24 := by
  intro n lo hi
  have eq : n = 23 := by omega
  exact eq ▸ row23

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row24 : checkRow 24 = true := by decide +kernel

private theorem rowCover24 : Covers checkRow 24 25 := by
  intro n lo hi
  have eq : n = 24 := by omega
  exact eq ▸ row24

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row25 : checkRow 25 = true := by decide +kernel

private theorem rowCover25 : Covers checkRow 25 26 := by
  intro n lo hi
  have eq : n = 25 := by omega
  exact eq ▸ row25

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row26 : checkRow 26 = true := by decide +kernel

private theorem rowCover26 : Covers checkRow 26 27 := by
  intro n lo hi
  have eq : n = 26 := by omega
  exact eq ▸ row26

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row27 : checkRow 27 = true := by decide +kernel

private theorem rowCover27 : Covers checkRow 27 28 := by
  intro n lo hi
  have eq : n = 27 := by omega
  exact eq ▸ row27

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row28 : checkRow 28 = true := by decide +kernel

private theorem rowCover28 : Covers checkRow 28 29 := by
  intro n lo hi
  have eq : n = 28 := by omega
  exact eq ▸ row28

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row29 : checkRow 29 = true := by decide +kernel

private theorem rowCover29 : Covers checkRow 29 30 := by
  intro n lo hi
  have eq : n = 29 := by omega
  exact eq ▸ row29

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row30 : checkRow 30 = true := by decide +kernel

private theorem rowCover30 : Covers checkRow 30 31 := by
  intro n lo hi
  have eq : n = 30 := by omega
  exact eq ▸ row30

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row31 : checkRow 31 = true := by decide +kernel

private theorem rowCover31 : Covers checkRow 31 32 := by
  intro n lo hi
  have eq : n = 31 := by omega
  exact eq ▸ row31

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row32 : checkRow 32 = true := by decide +kernel

private theorem rowCover32 : Covers checkRow 32 33 := by
  intro n lo hi
  have eq : n = 32 := by omega
  exact eq ▸ row32

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row33 : checkRow 33 = true := by decide +kernel

private theorem rowCover33 : Covers checkRow 33 34 := by
  intro n lo hi
  have eq : n = 33 := by omega
  exact eq ▸ row33

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row34 : checkRow 34 = true := by decide +kernel

private theorem rowCover34 : Covers checkRow 34 35 := by
  intro n lo hi
  have eq : n = 34 := by omega
  exact eq ▸ row34

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row35 : checkRow 35 = true := by decide +kernel

private theorem rowCover35 : Covers checkRow 35 36 := by
  intro n lo hi
  have eq : n = 35 := by omega
  exact eq ▸ row35

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row36 : checkRow 36 = true := by decide +kernel

private theorem rowCover36 : Covers checkRow 36 37 := by
  intro n lo hi
  have eq : n = 36 := by omega
  exact eq ▸ row36

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row37 : checkRow 37 = true := by decide +kernel

private theorem rowCover37 : Covers checkRow 37 38 := by
  intro n lo hi
  have eq : n = 37 := by omega
  exact eq ▸ row37

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row38 : checkRow 38 = true := by decide +kernel

private theorem rowCover38 : Covers checkRow 38 39 := by
  intro n lo hi
  have eq : n = 38 := by omega
  exact eq ▸ row38

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row39 : checkRow 39 = true := by decide +kernel

private theorem rowCover39 : Covers checkRow 39 40 := by
  intro n lo hi
  have eq : n = 39 := by omega
  exact eq ▸ row39

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row40 : checkRow 40 = true := by decide +kernel

private theorem rowCover40 : Covers checkRow 40 41 := by
  intro n lo hi
  have eq : n = 40 := by omega
  exact eq ▸ row40

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row41 : checkRow 41 = true := by decide +kernel

private theorem rowCover41 : Covers checkRow 41 42 := by
  intro n lo hi
  have eq : n = 41 := by omega
  exact eq ▸ row41

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row42 : checkRow 42 = true := by decide +kernel

private theorem rowCover42 : Covers checkRow 42 43 := by
  intro n lo hi
  have eq : n = 42 := by omega
  exact eq ▸ row42

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row43 : checkRow 43 = true := by decide +kernel

private theorem rowCover43 : Covers checkRow 43 44 := by
  intro n lo hi
  have eq : n = 43 := by omega
  exact eq ▸ row43

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row44 : checkRow 44 = true := by decide +kernel

private theorem rowCover44 : Covers checkRow 44 45 := by
  intro n lo hi
  have eq : n = 44 := by omega
  exact eq ▸ row44

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row45 : checkRow 45 = true := by decide +kernel

private theorem rowCover45 : Covers checkRow 45 46 := by
  intro n lo hi
  have eq : n = 45 := by omega
  exact eq ▸ row45

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row46 : checkRow 46 = true := by decide +kernel

private theorem rowCover46 : Covers checkRow 46 47 := by
  intro n lo hi
  have eq : n = 46 := by omega
  exact eq ▸ row46

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row47 : checkRow 47 = true := by decide +kernel

private theorem rowCover47 : Covers checkRow 47 48 := by
  intro n lo hi
  have eq : n = 47 := by omega
  exact eq ▸ row47

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row48 : checkRow 48 = true := by decide +kernel

private theorem rowCover48 : Covers checkRow 48 49 := by
  intro n lo hi
  have eq : n = 48 := by omega
  exact eq ▸ row48

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row49 : checkRow 49 = true := by decide +kernel

private theorem rowCover49 : Covers checkRow 49 50 := by
  intro n lo hi
  have eq : n = 49 := by omega
  exact eq ▸ row49

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row50 : checkRow 50 = true := by decide +kernel

private theorem rowCover50 : Covers checkRow 50 51 := by
  intro n lo hi
  have eq : n = 50 := by omega
  exact eq ▸ row50

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row51 : checkRow 51 = true := by decide +kernel

private theorem rowCover51 : Covers checkRow 51 52 := by
  intro n lo hi
  have eq : n = 51 := by omega
  exact eq ▸ row51

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row52 : checkRow 52 = true := by decide +kernel

private theorem rowCover52 : Covers checkRow 52 53 := by
  intro n lo hi
  have eq : n = 52 := by omega
  exact eq ▸ row52

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row53 : checkRow 53 = true := by decide +kernel

private theorem rowCover53 : Covers checkRow 53 54 := by
  intro n lo hi
  have eq : n = 53 := by omega
  exact eq ▸ row53

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row54 : checkRow 54 = true := by decide +kernel

private theorem rowCover54 : Covers checkRow 54 55 := by
  intro n lo hi
  have eq : n = 54 := by omega
  exact eq ▸ row54

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row55 : checkRow 55 = true := by decide +kernel

private theorem rowCover55 : Covers checkRow 55 56 := by
  intro n lo hi
  have eq : n = 55 := by omega
  exact eq ▸ row55

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row56 : checkRow 56 = true := by decide +kernel

private theorem rowCover56 : Covers checkRow 56 57 := by
  intro n lo hi
  have eq : n = 56 := by omega
  exact eq ▸ row56

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row57 : checkRow 57 = true := by decide +kernel

private theorem rowCover57 : Covers checkRow 57 58 := by
  intro n lo hi
  have eq : n = 57 := by omega
  exact eq ▸ row57

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row58 : checkRow 58 = true := by decide +kernel

private theorem rowCover58 : Covers checkRow 58 59 := by
  intro n lo hi
  have eq : n = 58 := by omega
  exact eq ▸ row58

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row59 : checkRow 59 = true := by decide +kernel

private theorem rowCover59 : Covers checkRow 59 60 := by
  intro n lo hi
  have eq : n = 59 := by omega
  exact eq ▸ row59

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row60 : checkRow 60 = true := by decide +kernel

private theorem rowCover60 : Covers checkRow 60 61 := by
  intro n lo hi
  have eq : n = 60 := by omega
  exact eq ▸ row60

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row61 : checkRow 61 = true := by decide +kernel

private theorem rowCover61 : Covers checkRow 61 62 := by
  intro n lo hi
  have eq : n = 61 := by omega
  exact eq ▸ row61

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row62 : checkRow 62 = true := by decide +kernel

private theorem rowCover62 : Covers checkRow 62 63 := by
  intro n lo hi
  have eq : n = 62 := by omega
  exact eq ▸ row62

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row63 : checkRow 63 = true := by decide +kernel

private theorem rowCover63 : Covers checkRow 63 64 := by
  intro n lo hi
  have eq : n = 63 := by omega
  exact eq ▸ row63

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row64 : checkRow 64 = true := by decide +kernel

private theorem rowCover64 : Covers checkRow 64 65 := by
  intro n lo hi
  have eq : n = 64 := by omega
  exact eq ▸ row64

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row65 : checkRow 65 = true := by decide +kernel

private theorem rowCover65 : Covers checkRow 65 66 := by
  intro n lo hi
  have eq : n = 65 := by omega
  exact eq ▸ row65

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row66 : checkRow 66 = true := by decide +kernel

private theorem rowCover66 : Covers checkRow 66 67 := by
  intro n lo hi
  have eq : n = 66 := by omega
  exact eq ▸ row66

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row67 : checkRow 67 = true := by decide +kernel

private theorem rowCover67 : Covers checkRow 67 68 := by
  intro n lo hi
  have eq : n = 67 := by omega
  exact eq ▸ row67

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row68 : checkRow 68 = true := by decide +kernel

private theorem rowCover68 : Covers checkRow 68 69 := by
  intro n lo hi
  have eq : n = 68 := by omega
  exact eq ▸ row68

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row69 : checkRow 69 = true := by decide +kernel

private theorem rowCover69 : Covers checkRow 69 70 := by
  intro n lo hi
  have eq : n = 69 := by omega
  exact eq ▸ row69

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row70 : checkRow 70 = true := by decide +kernel

private theorem rowCover70 : Covers checkRow 70 71 := by
  intro n lo hi
  have eq : n = 70 := by omega
  exact eq ▸ row70

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row71 : checkRow 71 = true := by decide +kernel

private theorem rowCover71 : Covers checkRow 71 72 := by
  intro n lo hi
  have eq : n = 71 := by omega
  exact eq ▸ row71

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row72 : checkRow 72 = true := by decide +kernel

private theorem rowCover72 : Covers checkRow 72 73 := by
  intro n lo hi
  have eq : n = 72 := by omega
  exact eq ▸ row72

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row73 : checkRow 73 = true := by decide +kernel

private theorem rowCover73 : Covers checkRow 73 74 := by
  intro n lo hi
  have eq : n = 73 := by omega
  exact eq ▸ row73

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row74 : checkRow 74 = true := by decide +kernel

private theorem rowCover74 : Covers checkRow 74 75 := by
  intro n lo hi
  have eq : n = 74 := by omega
  exact eq ▸ row74

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row75 : checkRow 75 = true := by decide +kernel

private theorem rowCover75 : Covers checkRow 75 76 := by
  intro n lo hi
  have eq : n = 75 := by omega
  exact eq ▸ row75

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row76 : checkRow 76 = true := by decide +kernel

private theorem rowCover76 : Covers checkRow 76 77 := by
  intro n lo hi
  have eq : n = 76 := by omega
  exact eq ▸ row76

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row77 : checkRow 77 = true := by decide +kernel

private theorem rowCover77 : Covers checkRow 77 78 := by
  intro n lo hi
  have eq : n = 77 := by omega
  exact eq ▸ row77

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row78 : checkRow 78 = true := by decide +kernel

private theorem rowCover78 : Covers checkRow 78 79 := by
  intro n lo hi
  have eq : n = 78 := by omega
  exact eq ▸ row78

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row79 : checkRow 79 = true := by decide +kernel

private theorem rowCover79 : Covers checkRow 79 80 := by
  intro n lo hi
  have eq : n = 79 := by omega
  exact eq ▸ row79

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row80 : checkRow 80 = true := by decide +kernel

private theorem rowCover80 : Covers checkRow 80 81 := by
  intro n lo hi
  have eq : n = 80 := by omega
  exact eq ▸ row80

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row81 : checkRow 81 = true := by decide +kernel

private theorem rowCover81 : Covers checkRow 81 82 := by
  intro n lo hi
  have eq : n = 81 := by omega
  exact eq ▸ row81

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row82 : checkRow 82 = true := by decide +kernel

private theorem rowCover82 : Covers checkRow 82 83 := by
  intro n lo hi
  have eq : n = 82 := by omega
  exact eq ▸ row82

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row83 : checkRow 83 = true := by decide +kernel

private theorem rowCover83 : Covers checkRow 83 84 := by
  intro n lo hi
  have eq : n = 83 := by omega
  exact eq ▸ row83

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row84 : checkRow 84 = true := by decide +kernel

private theorem rowCover84 : Covers checkRow 84 85 := by
  intro n lo hi
  have eq : n = 84 := by omega
  exact eq ▸ row84

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row85 : checkRow 85 = true := by decide +kernel

private theorem rowCover85 : Covers checkRow 85 86 := by
  intro n lo hi
  have eq : n = 85 := by omega
  exact eq ▸ row85

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row86 : checkRow 86 = true := by decide +kernel

private theorem rowCover86 : Covers checkRow 86 87 := by
  intro n lo hi
  have eq : n = 86 := by omega
  exact eq ▸ row86

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row87 : checkRow 87 = true := by decide +kernel

private theorem rowCover87 : Covers checkRow 87 88 := by
  intro n lo hi
  have eq : n = 87 := by omega
  exact eq ▸ row87

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row88 : checkRow 88 = true := by decide +kernel

private theorem rowCover88 : Covers checkRow 88 89 := by
  intro n lo hi
  have eq : n = 88 := by omega
  exact eq ▸ row88

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row89 : checkRow 89 = true := by decide +kernel

private theorem rowCover89 : Covers checkRow 89 90 := by
  intro n lo hi
  have eq : n = 89 := by omega
  exact eq ▸ row89

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row90 : checkRow 90 = true := by decide +kernel

private theorem rowCover90 : Covers checkRow 90 91 := by
  intro n lo hi
  have eq : n = 90 := by omega
  exact eq ▸ row90

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row91 : checkRow 91 = true := by decide +kernel

private theorem rowCover91 : Covers checkRow 91 92 := by
  intro n lo hi
  have eq : n = 91 := by omega
  exact eq ▸ row91

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row92 : checkRow 92 = true := by decide +kernel

private theorem rowCover92 : Covers checkRow 92 93 := by
  intro n lo hi
  have eq : n = 92 := by omega
  exact eq ▸ row92

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row93 : checkRow 93 = true := by decide +kernel

private theorem rowCover93 : Covers checkRow 93 94 := by
  intro n lo hi
  have eq : n = 93 := by omega
  exact eq ▸ row93

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row94 : checkRow 94 = true := by decide +kernel

private theorem rowCover94 : Covers checkRow 94 95 := by
  intro n lo hi
  have eq : n = 94 := by omega
  exact eq ▸ row94

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row95 : checkRow 95 = true := by decide +kernel

private theorem rowCover95 : Covers checkRow 95 96 := by
  intro n lo hi
  have eq : n = 95 := by omega
  exact eq ▸ row95

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row96 : checkRow 96 = true := by decide +kernel

private theorem rowCover96 : Covers checkRow 96 97 := by
  intro n lo hi
  have eq : n = 96 := by omega
  exact eq ▸ row96

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row97 : checkRow 97 = true := by decide +kernel

private theorem rowCover97 : Covers checkRow 97 98 := by
  intro n lo hi
  have eq : n = 97 := by omega
  exact eq ▸ row97

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row98 : checkRow 98 = true := by decide +kernel

private theorem rowCover98 : Covers checkRow 98 99 := by
  intro n lo hi
  have eq : n = 98 := by omega
  exact eq ▸ row98

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row99 : checkRow 99 = true := by decide +kernel

private theorem rowCover99 : Covers checkRow 99 100 := by
  intro n lo hi
  have eq : n = 99 := by omega
  exact eq ▸ row99

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem row100 : checkRow 100 = true := by decide +kernel

private theorem rowCover100 : Covers checkRow 100 101 := by
  intro n lo hi
  have eq : n = 100 := by omega
  exact eq ▸ row100

private theorem checkedRow (n : ℕ) (pos : 0<n) (bound : n ≤ 100) : checkRow n=true :=
  (combine (combine (combine (combine (combine (combine rowCover1 (combine rowCover2 rowCover3)) (combine rowCover4 (combine rowCover5 rowCover6))) (combine (combine rowCover7 (combine rowCover8 rowCover9)) (combine rowCover10 (combine rowCover11 rowCover12)))) (combine (combine (combine rowCover13 (combine rowCover14 rowCover15)) (combine rowCover16 (combine rowCover17 rowCover18))) (combine (combine rowCover19 (combine rowCover20 rowCover21)) (combine (combine rowCover22 rowCover23) (combine rowCover24 rowCover25))))) (combine (combine (combine (combine rowCover26 (combine rowCover27 rowCover28)) (combine rowCover29 (combine rowCover30 rowCover31))) (combine (combine rowCover32 (combine rowCover33 rowCover34)) (combine rowCover35 (combine rowCover36 rowCover37)))) (combine (combine (combine rowCover38 (combine rowCover39 rowCover40)) (combine rowCover41 (combine rowCover42 rowCover43))) (combine (combine rowCover44 (combine rowCover45 rowCover46)) (combine (combine rowCover47 rowCover48) (combine rowCover49 rowCover50)))))) (combine (combine (combine (combine (combine rowCover51 (combine rowCover52 rowCover53)) (combine rowCover54 (combine rowCover55 rowCover56))) (combine (combine rowCover57 (combine rowCover58 rowCover59)) (combine rowCover60 (combine rowCover61 rowCover62)))) (combine (combine (combine rowCover63 (combine rowCover64 rowCover65)) (combine rowCover66 (combine rowCover67 rowCover68))) (combine (combine rowCover69 (combine rowCover70 rowCover71)) (combine (combine rowCover72 rowCover73) (combine rowCover74 rowCover75))))) (combine (combine (combine (combine rowCover76 (combine rowCover77 rowCover78)) (combine rowCover79 (combine rowCover80 rowCover81))) (combine (combine rowCover82 (combine rowCover83 rowCover84)) (combine rowCover85 (combine rowCover86 rowCover87)))) (combine (combine (combine rowCover88 (combine rowCover89 rowCover90)) (combine rowCover91 (combine rowCover92 rowCover93))) (combine (combine rowCover94 (combine rowCover95 rowCover96)) (combine (combine rowCover97 rowCover98) (combine rowCover99 rowCover100))))))) n pos (Nat.lt_succ_of_le bound)

private theorem tail_bounds {n : ℕ} (hn : 0 < n) (power : Powerful (a n))
    (outside : n ∉ smallIndices) :
    1519 < n ∧ 1000000 < a n ∧ ¬ ∃ p e : ℕ, p.Prime ∧ a n=p^e := by
  have real := realises n hn
  have big : 1000000 < a n := by
    by_contra! small
    obtain ⟨u,v,up,vp,shape⟩ := square_cube power
    have vcap : v ≤ 100 := by
      apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
      have := Nat.le_mul_of_pos_left (v^3) (pow_pos up 2)
      change v^3 ≤ 1000000; omega
    have ucap : u ≤ Nat.sqrt (1000000/v^3) :=
      Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le (pow_pos vp _)).mpr (by omega))
    have check := checkedRow v vp vcap
    have good := List.all_eq_true.mp check (u-1) (List.mem_range.mpr (by omega))
    have eq : u-1+1=u := by omega
    simp only [eq] at good
    unfold checkPair at good
    simp only [←shape,fastRank_eq,real.2,decide_eq_true_eq] at good
    rcases good.2.2 with inc | earlier
    · exact outside inc
    obtain ⟨pos,_,hit⟩ := checkedHint n hn good.2.1
    exact Nat.not_le_of_lt earlier (first_le pos ((fastRank_eq _).symm.trans hit))
  refine ⟨?_,big,?_⟩
  · by_contra! hlo
    obtain ⟨pos,ub,hit⟩ := checkedHint n hn hlo
    have := first_le pos ((fastRank_eq _).symm.trans hit)
    omega
  · rintro ⟨p,e,pp,eq⟩
    have hit : A010846 (p^e)=n := eq ▸ real.2
    by_cases high : 4 ≤ e
    · obtain ⟨t,tp,tl,tr⟩ := earlier_prime_power pp high
      have := first_le tp (tr.trans hit)
      omega
    · have low : n ≤ 4 := by rw [rank_prime_power pp] at hit; omega
      have t := checkedHint n hn (by omega)
      have := first_le t.1 ((fastRank_eq _).symm.trans t.2.2)
      omega

end PowerfulSmoothMinima
namespace OMA.R_oeis_a384004_R1
open OMA.S_oeis_a384004 PowerfulSmoothMinima

/-- An eighth powerful first occurrence would have to have this form. -/
private def eligible (n k : ℕ) : Prop :=
  1519 < n ∧ 1000000 < k ∧ Powerful k ∧ (¬ ∃ p e : ℕ, p.Prime ∧ k=p^e) ∧ A010846 k=n

/-- Find a new powerful number and rule out smaller sources of its rank. -/
def H1 : Prop := ∃ n k, eligible n k ∧ ∀ t, 0<t → t<k → A010846 t≠n

/-- For two eligible numbers with distinct ranks, exhibit a strictly smaller
source of at least one rank. -/
def H2 : Prop := ∀ n k m l, eligible n k → eligible m l → n≠m →
  (∃ t, 0<t ∧ t<k ∧ A010846 t=n) ∨ (∃ t, 0<t ∧ t<l ∧ A010846 t=m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a384004.main := by
  rintro ⟨n,k,hk,earlier⟩ unique
  obtain ⟨hn,big,pow,np,rank⟩ := hk
  have hp : 0<n := by omega
  have kn : a n=k := by
    have upper := first_le (by omega : 0<k) rank
    have exactRank := realises n hp
    by_contra ne
    exact earlier _ exactRank.1 (by omega) exactRank.2
  have nout : n ∉ smallIndices := by
    simp only [smallIndices,Finset.mem_insert,Finset.mem_singleton]
    omega
  have eq : {m : ℕ | 1 ≤ m ∧ Powerful (a m)} =
      ((insert n smallIndices : Finset ℕ) : Set ℕ) := by
    ext m
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_insert]
    constructor
    · rintro ⟨mp,pm⟩
      by_cases old : m ∈ smallIndices
      · exact Or.inr old
      left
      by_contra ne
      obtain ⟨lb,size,mixed⟩ := tail_bounds mp pm old
      have rm := realises m mp
      rcases unique n k m (a m) ⟨hn,big,pow,np,rank⟩ ⟨lb,size,pm,mixed,rm.2⟩ (fun e => ne e.symm) with
        ⟨t,tp,tl,tr⟩ | ⟨t,tp,tl,tr⟩
      · exact earlier t tp tl tr
      · exact (Nat.not_le_of_lt tl) (first_le tp tr)
    · rintro (rfl | old)
      · exact ⟨hp,kn ▸ pow⟩
      · obtain ⟨e,v⟩ := seven_values old
        refine ⟨?_,e ▸ v⟩
        simp only [smallIndices,Finset.mem_insert,Finset.mem_singleton] at old
        omega
  rw [eq,Set.ncard_coe_finset,Finset.card_insert_of_notMem nout]
  decide +kernel
end OMA.R_oeis_a384004_R1
