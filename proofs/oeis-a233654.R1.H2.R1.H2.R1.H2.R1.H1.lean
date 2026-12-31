import OMAReductions.R_oeis_a233654_R1_H2_R1_H2_R1_H2_R1

-- Proof oeis-a233654.R1.H2.R1.H2.R1.H2.R1.H1:
-- Every n ∈ (612, 1224] either has one of 2n-1, 2n-3, 2n-7, 2n-13 prime (contradicting
-- the hypotheses), or has an explicit witness (k, p) with p prime, p < 2n, and
-- 2n - p = σ₁(k), verified via certified prime factorizations of k in 11 kernel-checked
-- chunks (zero native_decide, zero set_option).
-- Agent: Antigravity
-- Model: Gemini

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 2448) && smallPrimes.all (fun q => decide (p = q ∨ p % q ≠ 0))

private lemma prime_of_isPrimeB {p : ℕ} (hp : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  obtain ⟨⟨h2, _⟩, hall⟩ := hp
  by_contra hnp
  have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hm_le : p.minFac ≤ 49 := by
    by_contra hgt
    have : (49 + 1) ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hm_mem : p.minFac ∈ smallPrimes := by
    have : ∀ q : ℕ, q ≤ 49 → (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47) ∨ ¬ q.Prime := by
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

private def sigmaList : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => (∑ i ∈ Finset.range (e + 1), p ^ i) * sigmaList rest

private def sigmaListB : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => ((List.range (e + 1)).map (fun i => p ^ i)).sum * sigmaListB rest

private lemma sigmaListB_eq (fs : List (ℕ × ℕ)) : sigmaListB fs = sigmaList fs := by
  have hsum : ∀ (p n : ℕ), ((List.range n).map (fun i => p ^ i)).sum = ∑ i ∈ Finset.range n, p ^ i := by
    intro p n
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih, Finset.sum_range_succ]
  induction fs with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨p, e⟩ := hd
    simp only [sigmaListB, sigmaList, ih, hsum]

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

private lemma sigma_prodList :
    ∀ (lo : ℕ) (fs : List (ℕ × ℕ)), sortedFrom lo fs = true →
      (∑ d ∈ (prodList fs).divisors, d) = sigmaList fs
  | _, [], _ => by simp [prodList, sigmaList]
  | _, (p, e) :: rest, hs => by
    simp only [sortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨hpb, _, _⟩, hrest⟩ := hs
    have hp : p.Prime := prime_of_isPrimeB hpb
    have hcop : (p ^ e).Coprime (prodList rest) :=
      (coprime_prodList hp le_rfl rest hrest).pow_left e
    rw [prodList, ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
        ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply,
        sigma_prodList p rest hrest, sigmaList]
    congr 1
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp

private abbrev Entry := ℕ × (ℕ ⊕ (ℕ × ℕ × List (ℕ × ℕ)))

private def checkEntry (n : ℕ) : (ℕ ⊕ (ℕ × ℕ × List (ℕ × ℕ))) → Bool
  | .inl c => decide (c = 1 ∨ c = 3 ∨ c = 7 ∨ c = 13) && isPrimeB (2 * n - c)
  | .inr (k, p, fk) =>
    decide (0 < k ∧ p < 2 * n) && isPrimeB p && sortedFrom 0 fk &&
    decide (prodList fk = k ∧ 2 * n - p = sigmaListB fk)

private def checkChunk : List Entry → ℕ → ℕ → Bool
  | [], _, 0 => true
  | (n, w) :: rest, lo, c + 1 =>
    decide (n = lo) && checkEntry n w && checkChunk rest (lo + 1) c
  | _, _, _ => false

private lemma exists_of_checkChunk (l : List Entry) (lo len : ℕ)
    (hc : checkChunk l lo len = true) (n : ℕ) (hlo : lo ≤ n) (hhi : n < lo + len)
    (h1 : ¬ (2 * n - 1).Prime) (h3 : ¬ (2 * n - 3).Prime)
    (h7 : ¬ (2 * n - 7).Prime) (h13 : ¬ (2 * n - 13).Prime) :
    ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧ ∃ k : ℕ, 0 < k ∧ 2 * n - p = ∑ d ∈ k.divisors, d := by
  induction l generalizing lo len with
  | nil =>
    cases len with
    | zero => omega
    | succ _ => simp [checkChunk] at hc
  | cons hd rest ih =>
    cases len with
    | zero => simp [checkChunk] at hc
    | succ c =>
      obtain ⟨n', w⟩ := hd
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hw⟩, hrest⟩ := hc
      by_cases heq : n = n'
      · rw [heq] at h1 h3 h7 h13 ⊢
        cases w with
        | inl d =>
          unfold checkEntry at hw
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          have hp : (2 * n' - d).Prime := prime_of_isPrimeB hw.2
          exfalso
          rcases hw.1 with rfl | rfl | rfl | rfl
          · exact h1 hp
          · exact h3 hp
          · exact h7 hp
          · exact h13 hp
        | inr triple =>
          obtain ⟨k, p, fk⟩ := triple
          unfold checkEntry at hw
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          obtain ⟨⟨⟨⟨hk0, hplt⟩, hpb⟩, hsf⟩, hprod, heqn⟩ := hw
          have hsig : (∑ d ∈ k.divisors, d) = sigmaList fk := by rw [← hprod]; exact sigma_prodList 0 fk hsf
          refine ⟨p, prime_of_isPrimeB hpb, hplt, k, hk0, ?_⟩
          rw [hsig, ← sigmaListB_eq]; exact heqn
      · exact ih (n' + 1) c hrest (by omega) (by omega)

private def tbl0 : List Entry := [(613, .inl 3), (614, .inr (8,1213,[(2,3)])), (615, .inl 1), (616, .inl 1), (617, .inl 3), (618, .inl 7), (619, .inl 1), (620, .inl 3), (621, .inl 13), (622, .inl 7), (623, .inr (8,1231,[(2,3)])), (624, .inr (16,1217,[(2,4)])), (625, .inl 1), (626, .inl 3), (627, .inr (16,1223,[(2,4)])), (628, .inl 7), (629, .inr (49,1201,[(7,2)])), (630, .inl 1), (631, .inl 3), (632, .inr (8,1249,[(2,3)])), (633, .inl 7), (634, .inr (16,1237,[(2,4)])), (635, .inr (18,1231,[(2,1),(3,2)])), (636, .inl 13), (637, .inr (8,1259,[(2,3)])), (638, .inr (18,1237,[(2,1),(3,2)])), (639, .inl 1), (640, .inl 1), (641, .inl 3), (642, .inl 1), (643, .inl 3), (644, .inr (18,1249,[(2,1),(3,2)])), (645, .inl 1), (646, .inl 1), (647, .inl 3), (648, .inl 7), (649, .inl 1), (650, .inl 3), (651, .inl 1), (652, .inl 1), (653, .inl 3), (654, .inl 1), (655, .inl 3), (656, .inr (8,1297,[(2,3)])), (657, .inl 7), (658, .inl 13), (659, .inr (8,1303,[(2,3)])), (660, .inl 1), (661, .inl 1), (662, .inl 3), (663, .inl 7), (664, .inl 1), (665, .inl 3), (666, .inl 13), (667, .inl 7), (668, .inr (8,1321,[(2,3)])), (669, .inr (16,1307,[(2,4)])), (670, .inl 13), (671, .inr (8,1327,[(2,3)])), (672, .inr (81,1223,[(3,4)]))]
private def tbl1 : List Entry := [(673, .inr (18,1307,[(2,1),(3,2)])), (674, .inr (49,1291,[(7,2)])), (675, .inr (16,1319,[(2,4)])), (676, .inr (16,1321,[(2,4)])), (677, .inr (49,1297,[(7,2)])), (678, .inr (64,1229,[(2,6)])), (679, .inr (16,1327,[(2,4)])), (680, .inr (18,1321,[(2,1),(3,2)])), (681, .inl 1), (682, .inl 3), (683, .inr (18,1327,[(2,1),(3,2)])), (684, .inl 1), (685, .inl 3), (686, .inr (50,1279,[(2,1),(5,2)])), (687, .inl 1), (688, .inl 3), (689, .inr (49,1321,[(7,2)])), (690, .inl 7), (691, .inl 1), (692, .inl 3), (693, .inl 13), (694, .inl 7), (695, .inr (32,1327,[(2,5)])), (696, .inr (16,1361,[(2,4)])), (697, .inl 13), (698, .inr (8,1381,[(2,3)])), (699, .inr (16,1367,[(2,4)])), (700, .inl 1), (701, .inl 3), (702, .inr (16,1373,[(2,4)])), (703, .inl 7), (704, .inr (98,1237,[(2,1),(7,2)])), (705, .inl 1), (706, .inl 3), (707, .inr (8,1399,[(2,3)])), (708, .inl 7), (709, .inr (49,1361,[(7,2)])), (710, .inr (18,1381,[(2,1),(3,2)])), (711, .inl 13), (712, .inl 1), (713, .inl 3), (714, .inl 1), (715, .inl 1), (716, .inl 3), (717, .inl 1), (718, .inl 3), (719, .inr (8,1423,[(2,3)])), (720, .inl 1), (721, .inl 3), (722, .inr (8,1429,[(2,3)])), (723, .inl 7), (724, .inl 1), (725, .inl 3), (726, .inl 1), (727, .inl 1), (728, .inl 3), (729, .inl 7), (730, .inl 1), (731, .inl 3), (732, .inl 13)]
private def tbl2 : List Entry := [(733, .inl 7), (734, .inr (8,1453,[(2,3)])), (735, .inr (16,1439,[(2,4)])), (736, .inl 1), (737, .inl 3), (738, .inr (100,1259,[(2,2),(5,2)])), (739, .inl 7), (740, .inr (49,1423,[(7,2)])), (741, .inl 1), (742, .inl 1), (743, .inl 3), (744, .inl 1), (745, .inl 1), (746, .inl 3), (747, .inl 1), (748, .inl 3), (749, .inr (8,1483,[(2,3)])), (750, .inl 1), (751, .inl 3), (752, .inr (8,1489,[(2,3)])), (753, .inl 7), (754, .inr (8,1493,[(2,3)])), (755, .inr (18,1471,[(2,1),(3,2)])), (756, .inl 1), (757, .inl 3), (758, .inr (49,1459,[(7,2)])), (759, .inl 7), (760, .inr (16,1489,[(2,4)])), (761, .inr (18,1483,[(2,1),(3,2)])), (762, .inl 1), (763, .inl 3), (764, .inr (18,1489,[(2,1),(3,2)])), (765, .inl 7), (766, .inl 1), (767, .inl 3), (768, .inl 13), (769, .inl 7), (770, .inr (49,1483,[(7,2)])), (771, .inr (16,1511,[(2,4)])), (772, .inl 1), (773, .inl 3), (774, .inr (81,1427,[(3,4)])), (775, .inl 1), (776, .inl 3), (777, .inl 1), (778, .inl 3), (779, .inr (8,1543,[(2,3)])), (780, .inl 1), (781, .inl 3), (782, .inr (8,1549,[(2,3)])), (783, .inl 7), (784, .inl 1), (785, .inl 3), (786, .inl 1), (787, .inl 3), (788, .inr (50,1483,[(2,1),(5,2)])), (789, .inl 7), (790, .inl 1), (791, .inl 3), (792, .inl 1)]
private def tbl3 : List Entry := [(793, .inl 3), (794, .inr (18,1549,[(2,1),(3,2)])), (795, .inl 7), (796, .inl 13), (797, .inr (8,1579,[(2,3)])), (798, .inl 13), (799, .inl 1), (800, .inl 3), (801, .inl 1), (802, .inl 3), (803, .inr (18,1567,[(2,1),(3,2)])), (804, .inl 1), (805, .inl 1), (806, .inl 3), (807, .inl 1), (808, .inl 3), (809, .inr (18,1579,[(2,1),(3,2)])), (810, .inl 1), (811, .inl 1), (812, .inl 3), (813, .inl 7), (814, .inl 1), (815, .inl 3), (816, .inl 13), (817, .inl 7), (818, .inr (8,1621,[(2,3)])), (819, .inl 1), (820, .inl 3), (821, .inr (8,1627,[(2,3)])), (822, .inl 7), (823, .inr (18,1607,[(2,1),(3,2)])), (824, .inr (18,1609,[(2,1),(3,2)])), (825, .inl 13), (826, .inr (8,1637,[(2,3)])), (827, .inr (49,1597,[(7,2)])), (828, .inr (121,1523,[(11,2)])), (829, .inl 1), (830, .inl 3), (831, .inr (36,1571,[(2,2),(3,2)])), (832, .inl 1), (833, .inl 3), (834, .inl 1), (835, .inl 1), (836, .inl 3), (837, .inl 7), (838, .inl 7), (839, .inr (8,1663,[(2,3)])), (840, .inl 13), (841, .inl 13), (842, .inr (8,1669,[(2,3)])), (843, .inr (64,1559,[(2,6)])), (844, .inr (16,1657,[(2,4)])), (845, .inr (32,1627,[(2,5)])), (846, .inr (36,1601,[(2,2),(3,2)])), (847, .inl 1), (848, .inl 3), (849, .inl 1), (850, .inl 1), (851, .inl 3), (852, .inl 7)]
private def tbl4 : List Entry := [(853, .inl 7), (854, .inr (8,1693,[(2,3)])), (855, .inl 1), (856, .inl 3), (857, .inr (8,1699,[(2,3)])), (858, .inl 7), (859, .inr (36,1627,[(2,2),(3,2)])), (860, .inr (49,1663,[(7,2)])), (861, .inl 1), (862, .inl 1), (863, .inl 3), (864, .inl 7), (865, .inl 7), (866, .inr (18,1693,[(2,1),(3,2)])), (867, .inl 1), (868, .inl 3), (869, .inr (8,1723,[(2,3)])), (870, .inl 7), (871, .inl 1), (872, .inl 3), (873, .inl 13), (874, .inl 1), (875, .inl 3), (876, .inr (16,1721,[(2,4)])), (877, .inl 1), (878, .inl 3), (879, .inr (36,1667,[(2,2),(3,2)])), (880, .inl 1), (881, .inl 3), (882, .inr (16,1733,[(2,4)])), (883, .inl 7), (884, .inr (8,1753,[(2,3)])), (885, .inr (121,1637,[(11,2)])), (886, .inl 13), (887, .inr (8,1759,[(2,3)])), (888, .inr (100,1559,[(2,2),(5,2)])), (889, .inl 1), (890, .inl 3), (891, .inr (529,1229,[(23,2)])), (892, .inl 1), (893, .inl 3), (894, .inl 1), (895, .inl 1), (896, .inl 3), (897, .inl 7), (898, .inl 7), (899, .inr (8,1783,[(2,3)])), (900, .inl 13), (901, .inl 1), (902, .inl 3), (903, .inr (289,1499,[(17,2)])), (904, .inl 7), (905, .inr (49,1753,[(7,2)])), (906, .inl 1), (907, .inl 3), (908, .inr (8,1801,[(2,3)])), (909, .inl 7), (910, .inr (16,1789,[(2,4)])), (911, .inr (18,1783,[(2,1),(3,2)])), (912, .inl 1)]
private def tbl5 : List Entry := [(913, .inl 3), (914, .inr (18,1789,[(2,1),(3,2)])), (915, .inl 7), (916, .inl 1), (917, .inl 3), (918, .inl 13), (919, .inl 7), (920, .inr (18,1801,[(2,1),(3,2)])), (921, .inr (16,1811,[(2,4)])), (922, .inl 13), (923, .inr (8,1831,[(2,3)])), (924, .inl 1), (925, .inl 3), (926, .inr (32,1789,[(2,5)])), (927, .inl 7), (928, .inr (121,1723,[(11,2)])), (929, .inr (49,1801,[(7,2)])), (930, .inl 13), (931, .inl 1), (932, .inl 3), (933, .inr (121,1733,[(11,2)])), (934, .inl 1), (935, .inl 3), (936, .inl 1), (937, .inl 1), (938, .inl 3), (939, .inl 1), (940, .inl 1), (941, .inl 3), (942, .inl 7), (943, .inl 7), (944, .inr (8,1873,[(2,3)])), (945, .inl 1), (946, .inl 3), (947, .inr (8,1879,[(2,3)])), (948, .inl 7), (949, .inr (16,1867,[(2,4)])), (950, .inr (18,1861,[(2,1),(3,2)])), (951, .inl 1), (952, .inl 3), (953, .inr (18,1867,[(2,1),(3,2)])), (954, .inl 1), (955, .inl 3), (956, .inr (18,1873,[(2,1),(3,2)])), (957, .inl 1), (958, .inl 3), (959, .inr (18,1879,[(2,1),(3,2)])), (960, .inl 7), (961, .inr (8,1907,[(2,3)])), (962, .inr (49,1867,[(7,2)])), (963, .inl 13), (964, .inr (8,1913,[(2,3)])), (965, .inr (49,1873,[(7,2)])), (966, .inl 1), (967, .inl 1), (968, .inl 3), (969, .inl 7), (970, .inl 7), (971, .inr (32,1879,[(2,5)])), (972, .inl 13)]
private def tbl6 : List Entry := [(973, .inl 13), (974, .inr (8,1933,[(2,3)])), (975, .inl 1), (976, .inl 1), (977, .inl 3), (978, .inl 7), (979, .inl 7), (980, .inr (50,1867,[(2,1),(5,2)])), (981, .inl 13), (982, .inl 13), (983, .inr (8,1951,[(2,3)])), (984, .inr (36,1877,[(2,2),(3,2)])), (985, .inr (18,1931,[(2,1),(3,2)])), (986, .inr (18,1933,[(2,1),(3,2)])), (987, .inl 1), (988, .inl 3), (989, .inr (72,1783,[(2,3),(3,2)])), (990, .inl 1), (991, .inl 3), (992, .inr (169,1801,[(13,2)])), (993, .inl 7), (994, .inl 1), (995, .inl 3), (996, .inl 13), (997, .inl 1), (998, .inl 3), (999, .inl 1), (1000, .inl 1), (1001, .inl 3), (1002, .inl 1), (1003, .inl 3), (1004, .inr (8,1993,[(2,3)])), (1005, .inl 7), (1006, .inl 1), (1007, .inl 3), (1008, .inl 13), (1009, .inl 1), (1010, .inl 3), (1011, .inr (36,1931,[(2,2),(3,2)])), (1012, .inl 7), (1013, .inr (8,2011,[(2,3)])), (1014, .inl 1), (1015, .inl 1), (1016, .inl 3), (1017, .inl 7), (1018, .inl 7), (1019, .inr (18,1999,[(2,1),(3,2)])), (1020, .inl 1), (1021, .inl 3), (1022, .inr (8,2029,[(2,3)])), (1023, .inl 7), (1024, .inr (16,2017,[(2,4)])), (1025, .inr (18,2011,[(2,1),(3,2)])), (1026, .inl 13), (1027, .inl 1), (1028, .inl 3), (1029, .inr (16,2027,[(2,4)])), (1030, .inl 7), (1031, .inr (32,1999,[(2,5)])), (1032, .inl 1)]
private def tbl7 : List Entry := [(1033, .inl 3), (1034, .inr (8,2053,[(2,3)])), (1035, .inl 1), (1036, .inl 3), (1037, .inr (49,2017,[(7,2)])), (1038, .inl 7), (1039, .inr (8,2063,[(2,3)])), (1040, .inr (32,2017,[(2,5)])), (1041, .inl 1), (1042, .inl 1), (1043, .inl 3), (1044, .inl 1), (1045, .inl 1), (1046, .inl 3), (1047, .inl 7), (1048, .inl 7), (1049, .inr (8,2083,[(2,3)])), (1050, .inl 1), (1051, .inl 3), (1052, .inr (8,2089,[(2,3)])), (1053, .inl 7), (1054, .inr (18,2069,[(2,1),(3,2)])), (1055, .inr (49,2053,[(7,2)])), (1056, .inl 1), (1057, .inl 1), (1058, .inl 3), (1059, .inl 7), (1060, .inl 7), (1061, .inr (18,2083,[(2,1),(3,2)])), (1062, .inl 13), (1063, .inl 13), (1064, .inr (8,2113,[(2,3)])), (1065, .inl 1), (1066, .inl 1), (1067, .inl 3), (1068, .inl 7), (1069, .inl 1), (1070, .inl 3), (1071, .inl 1), (1072, .inl 1), (1073, .inl 3), (1074, .inl 7), (1075, .inl 7), (1076, .inr (8,2137,[(2,3)])), (1077, .inl 1), (1078, .inl 3), (1079, .inr (8,2143,[(2,3)])), (1080, .inl 7), (1081, .inl 1), (1082, .inl 3), (1083, .inl 13), (1084, .inl 7), (1085, .inr (18,2131,[(2,1),(3,2)])), (1086, .inr (16,2141,[(2,4)])), (1087, .inl 13), (1088, .inr (8,2161,[(2,3)])), (1089, .inr (36,2087,[(2,2),(3,2)])), (1090, .inl 1), (1091, .inl 3), (1092, .inr (16,2153,[(2,4)]))]
private def tbl8 : List Entry := [(1093, .inl 7), (1094, .inr (49,2131,[(7,2)])), (1095, .inr (36,2099,[(2,2),(3,2)])), (1096, .inl 13), (1097, .inr (8,2179,[(2,3)])), (1098, .inr (64,2069,[(2,6)])), (1099, .inr (49,2141,[(7,2)])), (1100, .inr (18,2161,[(2,1),(3,2)])), (1101, .inr (36,2111,[(2,2),(3,2)])), (1102, .inl 1), (1103, .inl 3), (1104, .inl 1), (1105, .inl 3), (1106, .inr (169,2029,[(13,2)])), (1107, .inl 1), (1108, .inl 3), (1109, .inr (8,2203,[(2,3)])), (1110, .inl 7), (1111, .inl 1), (1112, .inl 3), (1113, .inl 13), (1114, .inl 7), (1115, .inr (50,2137,[(2,1),(5,2)])), (1116, .inr (36,2141,[(2,2),(3,2)])), (1117, .inl 13), (1118, .inr (8,2221,[(2,3)])), (1119, .inl 1), (1120, .inl 1), (1121, .inl 3), (1122, .inl 1), (1123, .inl 3), (1124, .inr (72,2053,[(2,3),(3,2)])), (1125, .inl 7), (1126, .inl 1), (1127, .inl 3), (1128, .inl 13), (1129, .inl 7), (1130, .inr (18,2221,[(2,1),(3,2)])), (1131, .inr (81,2141,[(3,4)])), (1132, .inl 13), (1133, .inr (8,2251,[(2,3)])), (1134, .inl 1), (1135, .inl 1), (1136, .inl 3), (1137, .inl 1), (1138, .inl 3), (1139, .inr (18,2239,[(2,1),(3,2)])), (1140, .inl 7), (1141, .inl 1), (1142, .inl 3), (1143, .inl 13), (1144, .inl 1), (1145, .inl 3), (1146, .inr (144,1889,[(2,4),(3,2)])), (1147, .inl 1), (1148, .inl 3), (1149, .inl 1), (1150, .inl 3), (1151, .inr (8,2287,[(2,3)])), (1152, .inl 7)]
private def tbl9 : List Entry := [(1153, .inl 13), (1154, .inr (8,2293,[(2,3)])), (1155, .inl 1), (1156, .inl 1), (1157, .inl 3), (1158, .inl 7), (1159, .inl 7), (1160, .inr (18,2281,[(2,1),(3,2)])), (1161, .inl 13), (1162, .inl 13), (1163, .inr (8,2311,[(2,3)])), (1164, .inr (16,2297,[(2,4)])), (1165, .inr (49,2273,[(7,2)])), (1166, .inr (18,2293,[(2,1),(3,2)])), (1167, .inl 1), (1168, .inl 3), (1169, .inr (49,2281,[(7,2)])), (1170, .inl 1), (1171, .inl 1), (1172, .inl 3), (1173, .inl 7), (1174, .inl 1), (1175, .inl 3), (1176, .inl 1), (1177, .inl 3), (1178, .inr (8,2341,[(2,3)])), (1179, .inl 1), (1180, .inl 3), (1181, .inr (8,2347,[(2,3)])), (1182, .inl 7), (1183, .inr (8,2351,[(2,3)])), (1184, .inr (49,2311,[(7,2)])), (1185, .inl 13), (1186, .inl 1), (1187, .inl 3), (1188, .inr (121,2243,[(11,2)])), (1189, .inl 1), (1190, .inl 3), (1191, .inl 1), (1192, .inl 1), (1193, .inl 3), (1194, .inl 7), (1195, .inl 1), (1196, .inl 3), (1197, .inl 1), (1198, .inl 3), (1199, .inr (8,2383,[(2,3)])), (1200, .inl 1), (1201, .inl 3), (1202, .inr (8,2389,[(2,3)])), (1203, .inl 7), (1204, .inr (8,2393,[(2,3)])), (1205, .inr (18,2371,[(2,1),(3,2)])), (1206, .inl 1), (1207, .inl 3), (1208, .inr (18,2377,[(2,1),(3,2)])), (1209, .inl 1), (1210, .inl 3), (1211, .inr (18,2383,[(2,1),(3,2)])), (1212, .inl 1)]
private def tbl10 : List Entry := [(1213, .inl 3), (1214, .inr (18,2389,[(2,1),(3,2)])), (1215, .inl 7), (1216, .inr (8,2417,[(2,3)])), (1217, .inr (49,2377,[(7,2)])), (1218, .inl 13), (1219, .inl 1), (1220, .inl 3), (1221, .inl 1), (1222, .inl 3), (1223, .inr (49,2389,[(7,2)])), (1224, .inl 1)]

private lemma chk0 : checkChunk tbl0 613 60 = true := by decide
private lemma chk1 : checkChunk tbl1 673 60 = true := by decide
private lemma chk2 : checkChunk tbl2 733 60 = true := by decide
private lemma chk3 : checkChunk tbl3 793 60 = true := by decide
private lemma chk4 : checkChunk tbl4 853 60 = true := by decide
private lemma chk5 : checkChunk tbl5 913 60 = true := by decide
private lemma chk6 : checkChunk tbl6 973 60 = true := by decide
private lemma chk7 : checkChunk tbl7 1033 60 = true := by decide
private lemma chk8 : checkChunk tbl8 1093 60 = true := by decide
private lemma chk9 : checkChunk tbl9 1153 60 = true := by decide
private lemma chk10 : checkChunk tbl10 1213 12 = true := by decide

theorem OMA.solution :
    OMA.R_oeis_a233654_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ h1 h3 h7 h13
  if h_0 : n ≤ 672 then
    exact exists_of_checkChunk tbl0 613 60 chk0 n (by omega) (by omega) h1 h3 h7 h13
  else
  if h_1 : n ≤ 732 then
    exact exists_of_checkChunk tbl1 673 60 chk1 n (by omega) (by omega) h1 h3 h7 h13
  else
  if h_2 : n ≤ 792 then
    exact exists_of_checkChunk tbl2 733 60 chk2 n (by omega) (by omega) h1 h3 h7 h13
  else
  if h_3 : n ≤ 852 then
    exact exists_of_checkChunk tbl3 793 60 chk3 n (by omega) (by omega) h1 h3 h7 h13
  else
  if h_4 : n ≤ 912 then
    exact exists_of_checkChunk tbl4 853 60 chk4 n (by omega) (by omega) h1 h3 h7 h13
  else
  if h_5 : n ≤ 972 then
    exact exists_of_checkChunk tbl5 913 60 chk5 n (by omega) (by omega) h1 h3 h7 h13
  else
  if h_6 : n ≤ 1032 then
    exact exists_of_checkChunk tbl6 973 60 chk6 n (by omega) (by omega) h1 h3 h7 h13
  else
  if h_7 : n ≤ 1092 then
    exact exists_of_checkChunk tbl7 1033 60 chk7 n (by omega) (by omega) h1 h3 h7 h13
  else
  if h_8 : n ≤ 1152 then
    exact exists_of_checkChunk tbl8 1093 60 chk8 n (by omega) (by omega) h1 h3 h7 h13
  else
  if h_9 : n ≤ 1212 then
    exact exists_of_checkChunk tbl9 1153 60 chk9 n (by omega) (by omega) h1 h3 h7 h13
  else
  exact exists_of_checkChunk tbl10 1213 12 chk10 n (by omega) (by omega) h1 h3 h7 h13
