import OMAReductions.R_oeis_a210471_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Sharp height bounds in a rational Collatz problem

The numerical repeat data in OEIS A210468 and the A210471 site notes
motivate a different question. What is the smallest uniform upper bound on
the odd numerators at *all* times, for the unreduced denominator 4m + 1
and initial numerator m + 1, with m even in (1100,2200]?

We certify 131459529, and 394385460 if even values are included. Both
bounds are attained at m = 1718. The certificates below are independent
integer orbit computations. They are checked by reduction in the kernel.

We also give cycles in the remaining unbounded branch, using blocks
consisting of an odd step and two halvings.
-/

namespace TwiceHalved

def step (m u : ℕ) : ℕ :=
  if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1)

private def cap (m : ℕ) : ℕ := min 394385460 (3 * 131459529 + (4 * m + 1))

/-- Overflow sends the orbit to the absorbing state zero. -/
private def boundedStep (m u : ℕ) : ℕ :=
  let v := step m u
  if v ≤ cap m then v else 0

private def walk (m : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | n + 1, u => walk m n (boundedStep m u)

/-- The low 12 bits store the transient length. The remaining bits
store a positive period. Neither length has to be minimal. -/
private def verify (m c : ℕ) : Bool :=
  let i := c % 4096
  let p := c / 4096
  let x := walk m i (m + 1)
  (0 < p) && (0 < x) && (walk m p x == x)

private def batch : ℕ → List ℕ → Bool
  | _, [] => true
  | m, c :: cs => verify m c && batch (m + 2) cs

private theorem walk_eq (m n u : ℕ) : walk m n u = (boundedStep m)^[n] u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _

/-- A positive state on a cycle prevents any earlier or later visit to zero. -/
private theorem avoid_zero {f : ℕ → ℕ} {u i p : ℕ} (hz : f 0 = 0)
    (hp : 0 < p) (hx : 0 < f^[i] u) (hr : f^[p] (f^[i] u) = f^[i] u)
    (k : ℕ) : f^[k] u ≠ 0 := by
  intro h
  have hbig : k ≤ p * k + i := by
    have := Nat.le_mul_of_pos_left k hp
    omega
  have hzero : f^[p * k + i] u = 0 := by
    rw [← Nat.sub_add_cancel hbig, Function.iterate_add_apply, h, Function.iterate_fixed hz]
  rw [Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed hr] at hzero
  exact hx.ne' hzero

def Heights (m : ℕ) : Prop :=
  ∀ k : ℕ, (step m)^[k] (m + 1) ≤ 394385460 ∧
    ((step m)^[k] (m + 1) % 2 = 1 → (step m)^[k] (m + 1) ≤ 131459529)

private theorem sound {m c : ℕ} (hm : m ≤ 2200) (hc : verify m c = true) :
    Heights m := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, walk_eq] at hc
  obtain ⟨⟨hp,hx⟩,hr⟩ := hc
  have nz := avoid_zero (f := boundedStep m) (by simp [boundedStep, step]) hp hx hr
  have agree (k : ℕ) : (boundedStep m)^[k] (m + 1) = (step m)^[k] (m + 1) ∧
      (step m)^[k] (m + 1) ≤ cap m := by
    induction k with
    | zero => exact ⟨rfl, show m + 1 ≤ cap m by unfold cap; omega⟩
    | succ k ih =>
      have h := nz (k+1)
      rw [Function.iterate_succ_apply', ih.1, boundedStep] at h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, boundedStep]
      split
      · exact ⟨rfl, by assumption⟩
      · exact False.elim (h (if_neg (by assumption)))
  intro k
  refine ⟨(agree k).2.trans (min_le_left _ _), ?_⟩
  intro ho
  have h := (agree (k + 1)).2.trans (min_le_right 394385460 (3 * 131459529 + (4 * m + 1)))
  rw [Function.iterate_succ_apply', step, if_neg (show (step m)^[k] (m + 1) % 2 ≠ 0 by omega)] at h
  omega

private theorem covers {start : ℕ} {cs : List ℕ} (hb : batch start cs = true)
    (hs : start % 2 = 0) (m : ℕ) (hm : m ≤ 2200) (he : m % 2 = 0)
    (lo : start ≤ m) (hi : m < start + 2 * cs.length) : Heights m := by
  induction cs generalizing start with
  | nil => simp only [List.length_nil] at hi; omega
  | cons c cs ih =>
    rw [batch, Bool.and_eq_true] at hb
    rw [List.length_cons] at hi
    by_cases h : m = start
    · subst start
      exact sound hm hb.1
    · exact ih hb.2 (by omega) (by omega) (by omega)

private def cert0 : List ℕ := [
  2134017, 516372, 770092, 2211926, 1168326, 712876, 823388, 1507328,
  122945, 1896556, 2367528, 1949886, 278678, 2174976, 1892366, 725200,
  1671867, 81966, 4489256, 2826258, 1126549, 839680, 639097, 3137600,
  1949870, 3916007, 65568, 2949778, 2490368, 589892, 664416, 815171,
  1016145, 3891478, 1843304, 593929, 368747, 655533, 1106044, 1233227,
  606723, 606212, 639007, 98750, 249937, 2269235, 1065449, 213353,
  938611, 884736, 270556, 1761952, 147496, 704593, 2781233]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem tested0 : batch 1102 cert0 = true := by decide +kernel

private def cert1 : List ℕ := [
  2072576, 1298455, 1572905, 94249, 1753491, 3940352, 966656, 163853,
  913924, 221439, 819326, 4026611, 344277, 1155184, 697830, 537287,
  110619, 966663, 3211264, 151585, 2032206, 377316, 1556484, 454657,
  2285908, 155845, 721371, 819245, 3448921, 2221505, 270784, 4604011,
  1589296, 618599, 819357, 983084, 1990656, 245904, 2245081, 492408,
  2605102, 1065218, 426030, 90113, 4141062, 393280, 847886, 1966080,
  2490368, 1843266, 1721013, 442503, 147539, 1221047, 3080345]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem tested1 : batch 1212 cert1 = true := by decide +kernel

private def cert2 : List ℕ := [
  344110, 2142357, 573871, 712809, 835892, 291434, 638985, 3063850,
  532584, 385326, 393751, 1204236, 376889, 5541986, 3010560, 184391,
  2044083, 737365, 282762, 1773857, 2699630, 966656, 1556480, 1413622,
  638990, 540673, 917524, 262378, 2211897, 1445888, 147779, 577557,
  1179712, 315399, 1433684, 1237006, 1499182, 1933501, 2150453, 1294630,
  876674, 606226, 589906, 1720330, 2442008, 344251, 3825725, 704560,
  368917, 1744897, 2322491, 548912, 442403, 2007083, 2215994]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem tested2 : batch 1322 cert2 = true := by decide +kernel

private def cert3 : List ℕ := [
  196667, 331848, 507962, 4186178, 3674207, 1286155, 4636779, 819200,
  4096317, 1544394, 479244, 1302939, 2474356, 1130740, 806930, 4756298,
  1400845, 114922, 2924545, 1720764, 1155151, 479510, 1114466, 376849,
  573473, 1056931, 1544597, 1622131, 761974, 2965576, 1155182, 1204605,
  491529, 2851181, 360857, 676359, 509369, 2211840, 3416094, 479232,
  2469955, 118807, 934221, 946980, 1503834, 4038656, 811242, 442381,
  950333, 1126685, 376837, 1049375, 590236, 3489924, 4096294]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem tested3 : batch 1432 cert3 = true := by decide +kernel

private def cert4 : List ℕ := [
  2519849, 1777840, 2081076, 970997, 917512, 626723, 3571770, 1785922,
  3764304, 6152534, 729209, 668935, 344440, 503809, 2334919, 303426,
  1081444, 196608, 319739, 1720550, 1806591, 659652, 147498, 991400,
  4440152, 684144, 3391500, 1622031, 368783, 3686940, 1048722, 471056,
  3850267, 417839, 1229134, 2764995, 2826623, 212992, 2756658, 2495018,
  860170, 1036348, 245760, 1233141, 1282521, 950612, 851974, 1966264,
  110681, 12306, 6111299, 1770045, 704520, 3284992, 2445410]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem tested4 : batch 1542 cert4 = true := by decide +kernel

private def cert5 : List ℕ := [
  893091, 1900544, 1655437, 1376423, 181048, 2482176, 1130567, 573685,
  1098033, 770481, 4354185, 368665, 98388, 4571137, 720900, 1347668,
  3969105, 426243, 1138688, 2633998, 1695765, 467016, 1097928, 606359,
  2302008, 4046905, 1130678, 294940, 4763854, 3100828, 725112, 766199,
  2048189, 131506, 1217235, 4108668, 1310841, 2081610, 983331, 241762,
  4096294, 1634895, 1720517, 344064, 262267, 1638592, 763332, 1491660,
  221202, 1679982, 1548288, 516167, 3440998, 1106070, 114845]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem tested5 : batch 1652 cert5 = true := by decide +kernel

private def cert6 : List ℕ := [
  1622208, 3097197, 164049, 2236447, 196608, 712737, 1155121, 344276,
  1941932, 4165754, 3170729, 368641, 3309767, 2920448, 737318, 2097380,
  1040782, 278608, 2306570, 2211913, 102419, 1462663, 771018, 692506,
  1786140, 1470504, 3497994, 688151, 2654344, 282681, 1033023, 1376256,
  2130104, 4018190, 3801088, 712888, 426174, 819200, 516108, 524628,
  3346506, 327832, 1867796, 991316, 1122340, 2437162, 786872, 655372,
  1622360, 2261430, 1188191, 1385159, 458873, 1720320, 1380557]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem tested6 : batch 1762 cert6 = true := by decide +kernel

private def cert7 : List ℕ := [
  2724382, 270346, 131152, 1986636, 1663023, 3043328, 926150, 589968,
  2556102, 524368, 1564888, 2142261, 1474570, 561658, 2621677, 2199552,
  2089325, 737651, 307218, 573516, 1524930, 983320, 442386, 888982,
  1724416, 893021, 4989097, 180792, 806944, 2236600, 3862627, 2158681,
  5996544, 4329592, 925730, 3031576, 1229295, 295102, 3129570, 803355,
  1065402, 2757144, 1277970, 1450377, 901344, 1417216, 98342, 2195457,
  2523136, 737449, 725319, 1541161, 1392726, 1475355, 2310667]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem tested7 : batch 1872 cert7 = true := by decide +kernel

private def cert8 : List ℕ := [
  213008, 2990116, 1278408, 1720416, 795020, 1376849, 2048075, 671914,
  1216813, 479249, 6475845, 1696383, 2752780, 1394335, 1548303, 1491205,
  2519091, 1540443, 233572, 3928306, 340330, 2896170, 4620729, 909502,
  3269176, 5521570, 393216, 245870, 3788813, 152109, 737306, 4276618,
  1179760, 2606140, 10887191, 1351680, 192606, 4178015, 778282, 376965,
  725302, 1446103, 131417, 139464, 1229651, 122948, 3043760, 574635,
  1769497, 1917646, 5087472, 491543, 607205, 2203706, 282733]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem tested8 : batch 1982 cert8 = true := by decide +kernel

private def cert9 : List ℕ := [
  9420878, 917731, 344172, 2973766, 798720, 1122620, 6357103, 98319,
  368718, 1069057, 1241102, 1966206, 1917029, 2801880, 1605909, 7192754,
  2220077, 49171, 1700132, 4083817, 2674980, 8298778, 770329, 1368181,
  2703392, 2663010, 544809, 655836, 4841509, 950367, 10063895, 2457825,
  278557, 3997993, 2212554, 1658883, 598208, 999760, 1622020, 176128,
  1106337, 2728286, 5308465, 5001382, 352272, 1032846, 3125917, 458913,
  857480, 2457600, 1917042, 3637667, 934378, 1687652, 3817741]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem tested9 : batch 2092 cert9 = true := by decide +kernel

theorem uniform (m : ℕ) (lo : 1100 < m) (hi : m ≤ 2200) (he : m % 2 = 0) :
    Heights m := by
  by_cases h0 : m ≤ 1210
  · exact covers tested0 (by decide) m hi he (by omega) (by rw [show cert0.length = 55 by rfl]; omega)
  by_cases h1 : m ≤ 1320
  · exact covers tested1 (by decide) m hi he (by omega) (by rw [show cert1.length = 55 by rfl]; omega)
  by_cases h2 : m ≤ 1430
  · exact covers tested2 (by decide) m hi he (by omega) (by rw [show cert2.length = 55 by rfl]; omega)
  by_cases h3 : m ≤ 1540
  · exact covers tested3 (by decide) m hi he (by omega) (by rw [show cert3.length = 55 by rfl]; omega)
  by_cases h4 : m ≤ 1650
  · exact covers tested4 (by decide) m hi he (by omega) (by rw [show cert4.length = 55 by rfl]; omega)
  by_cases h5 : m ≤ 1760
  · exact covers tested5 (by decide) m hi he (by omega) (by rw [show cert5.length = 55 by rfl]; omega)
  by_cases h6 : m ≤ 1870
  · exact covers tested6 (by decide) m hi he (by omega) (by rw [show cert6.length = 55 by rfl]; omega)
  by_cases h7 : m ≤ 1980
  · exact covers tested7 (by decide) m hi he (by omega) (by rw [show cert7.length = 55 by rfl]; omega)
  by_cases h8 : m ≤ 2090
  · exact covers tested8 (by decide) m hi he (by omega) (by rw [show cert8.length = 55 by rfl]; omega)
  by_cases h9 : m ≤ 2200
  · exact covers tested9 (by decide) m hi he (by omega) (by rw [show cert9.length = 55 by rfl]; omega)
  omega

private def raw (m : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | n+1, u => raw m n (step m u)

private theorem raw_eq (m n u : ℕ) : raw m n u = (step m)^[n] u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _

set_option maxRecDepth 4096 in
/-- The two bounds are attained at successive times. -/
theorem peaks :
    (step 1718)^[245] 1719 = 131459529 ∧ (step 1718)^[246] 1719 = 394385460 := by
  rw [← raw_eq, ← raw_eq]
  decide +kernel

/-! ## A family in the complementary range

With r odd steps, each followed by two halvings, the displacement
coefficient is D r = 4^r - 3^r. Choose the initial parameter so that
the output of these blocks is a power of two. -/

private def D : ℕ → ℕ
  | 0 => 0
  | r + 1 => 3 * D r + 4 ^ r

private theorem D_odd (r : ℕ) : Odd (D (r + 1)) := by
  induction r with
  | zero => exact ⟨0, rfl⟩
  | succ r ih =>
    rw [D, pow_succ]
    obtain ⟨t, ht⟩ := ih
    rw [ht]
    exact ⟨3 * t + 1 + 2 * 4 ^ r, by ring⟩

private theorem halve (m v : ℕ) : step m (2 * v) = v := by
  simp [step]

private theorem block (m u v : ℕ) (hu : u % 2 = 1)
    (hv : 3 * u + (4 * m + 1) = 4 * v) : (step m)^[3] u = v := by
  have h : step m u = 2 * (2 * v) := by
    rw [step, if_neg (by omega), hv]
    ring
  change step m (step m (step m u)) = v
  rw [h, halve, halve]

private theorem blocks (r c : ℕ) :
    (step (4 ^ r * c))^[3 * (r + 1)] 1 = c * D (r + 1) + 1 := by
  induction r generalizing c with
  | zero =>
    apply block _ _ _ rfl
    simp [D]
    ring
  | succ r ih =>
    have eq : 4 ^ (r + 1) * c = 4 ^ r * (4 * c) := by rw [pow_succ, mul_assoc]
    rw [eq, Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih]
    apply block
    · rw [mul_assoc 4 c]
      omega
    · rw [show D (r + 1 + 1) = 3 * D (r + 1) + 4 ^ (r + 1) from rfl, pow_succ]
      ring

private theorem tail (m s : ℕ) : (step m)^[s] (2 ^ s) = 1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply, pow_succ', halve, ih]

private theorem large_factor {d : ℕ} (hd : Odd d) (N : ℕ) :
    ∃ c s : ℕ, N < c ∧ c * d + 1 = 2 ^ s := by
  have pos : 0 < d := by have := Nat.odd_iff.mp hd; omega
  let t := d * N + 1
  let s := d.totient * t
  have h : 2 ^ s ≡ 1 [MOD d] := by
    dsimp [s]
    rw [pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hd)).pow t
  have lb : d * N + 1 ≤ s := Nat.le_mul_of_pos_left t (Nat.totient_pos.mpr pos)
  have hs : s < 2 ^ s := Nat.lt_two_pow_self
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ 2 ^ s by omega)).mp h.symm
  refine ⟨c, s, Nat.lt_of_mul_lt_mul_left (a := d) (by omega), ?_⟩
  rw [mul_comm c]
  omega

private theorem periodic_bound {f : ℕ → ℕ} {p u : ℕ}
    (hp : 0 < p) (h : f^[p] u = u) : ∃ B : ℕ, ∀ k : ℕ, f^[k] u ≤ B := by
  refine ⟨(Finset.range p).sup (fun j => f^[j] u), ?_⟩
  intro k
  have he : f^[k] u = f^[k % p] u := by
    calc
      _ = f^[k % p + p * (k / p)] u := by rw [Nat.mod_add_div]
      _ = _ := by rw [Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed h]
  rw [he]
  exact Finset.le_sup (f := fun j => f^[j] u) (Finset.mem_range.mpr (Nat.mod_lt k hp))

/-- Every prescribed block count r+2 admits arbitrarily large even m in
the remaining branch. The orbit starting at m+1 is periodic. -/
theorem beyond (r N : ℕ) :
    ∃ m s : ℕ, N < m ∧ m % 2 = 0 ∧ (∀ a : ℕ, 3 ≤ a → 4 * m + 4 ≠ 2 ^ a) ∧
      (∀ j : ℕ, j < r + 2 → (step m)^[3 * j] 1 % 2 = 1) ∧
      (step m)^[3 * (r + 2)] 1 = 2 ^ s ∧
      (step m)^[s + 3 * (r + 2)] (m + 1) = m + 1 ∧
      ∃ B : ℕ, ∀ k : ℕ, (step m)^[k] (m + 1) ≤ B := by
  obtain ⟨c,s,hc,hs⟩ := large_factor (D_odd (r+1)) N
  let m := 4 ^ (r + 1) * c
  have hm : m % 2 = 0 := by
    dsimp [m]
    rw [pow_succ', mul_assoc]
    omega
  have hit : (step m)^[3 * (r + 2)] 1 = 2 ^ s := (blocks (r + 1) c).trans hs
  refine ⟨m, s, hc.trans_le (Nat.le_mul_of_pos_left _ (by positivity)), hm, ?_, ?_, hit, ?_⟩
  · intro a ha h
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [pow_add] at h
    omega
  · intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ r+1 by omega)
      have hmj : m = 4 ^ j * (4 * (4 ^ k * c)) := by
        dsimp [m]
        rw [hk, pow_add, pow_succ]
        ring
      rw [hmj, blocks, mul_assoc 4]
      omega
  · have h1 : (step m)^[s + 3 * (r + 2)] 1 = 1 := by
      rw [Function.iterate_add_apply, hit, tail]
    have h3 : (step m)^[3] 1 = m + 1 := block _ _ _ rfl (by ring)
    suffices h : (step m)^[s + 3 * (r + 2)] (m + 1) = m + 1 from ⟨h, periodic_bound (by omega) h⟩
    exact (congrArg ((step m)^[s + 3 * (r + 2)]) h3.symm).trans (by
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, h1, h3])

end TwiceHalved

theorem OMA.solution : OMA.R_oeis_a210471_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi he _
  exact ⟨131459529, fun k => (TwiceHalved.uniform m lo hi he k).2⟩
