import OMAReductions.R_OeisA234694_conjecture_6_R1_H2_R1_H1_R1
import Mathlib

-- Step OeisA234694.conjecture_6.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction OeisA234694.conjecture_6.R1.H2.R1.H1.R1
-- Credit: @huurou

namespace OeisA234694C6Band2501To3000

private def hasNoOddDiv (n d : ℕ) : ℕ → Bool
  | 0 => true
  | steps + 1 => (n % d != 0) && hasNoOddDiv n (d + 2) steps

private theorem hasNoOddDiv_spec (n d steps : ℕ) :
    hasNoOddDiv n d steps = true ↔ ∀ i : ℕ, i < steps → ¬ (d + 2 * i) ∣ n := by
  induction steps generalizing d with
  | zero =>
    simp only [hasNoOddDiv, true_iff]
    intro i hi
    omega
  | succ steps ih =>
    simp only [hasNoOddDiv, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨hd, hrest⟩ i hi
      cases i with
      | zero => simpa using hd
      | succ i =>
        rw [show d + 2 * (i + 1) = (d + 2) + 2 * i by omega]
        exact hrest i (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
      rw [show (d + 2) + 2 * i = d + 2 * (i + 1) by omega]
      exact h (i + 1) (by omega)

private def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else hasNoOddDiv n 3 ((n.sqrt - 1) / 2)

private theorem isPrimeB_spec (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  split_ifs with h1 h2 h3
  · simp only [false_iff]
    intro hp
    have := hp.two_le
    omega
  · subst h2
    simp [Nat.prime_two]
  · simp only [false_iff]
    intro hp
    have h2dvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero h3
    exact (Nat.prime_def_lt'.mp hp).2 2 (by omega) (by omega) h2dvd
  · rw [hasNoOddDiv_spec]
    constructor
    · intro h
      by_contra notPrime
      have fac := Nat.minFac_prime (show n ≠ 1 by omega)
      have hdvd := Nat.minFac_dvd n
      have hle := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) notPrime)
      have hne2 : n.minFac ≠ 2 := by
        intro h2eq
        rw [h2eq] at hdvd
        exact h3 (Nat.mod_eq_zero_of_dvd hdvd)
      have hodd : n.minFac % 2 = 1 := by
        by_contra heven
        have h2dvd : 2 ∣ n.minFac := Nat.dvd_of_mod_eq_zero (by omega)
        exact (Nat.prime_def_lt'.mp fac).2 2 (by omega) (by have := fac.two_le; omega) h2dvd
      have hge3 : 3 ≤ n.minFac := by have := fac.two_le; omega
      have hi : (n.minFac - 3) / 2 < (n.sqrt - 1) / 2 := by omega
      have heq : 3 + 2 * ((n.minFac - 3) / 2) = n.minFac := by omega
      exact h ((n.minFac - 3) / 2) hi (by rw [heq]; exact hdvd)
    · intro hp i hi
      have hsq := Nat.sqrt_lt_self hp.one_lt
      exact (Nat.prime_def_lt'.mp hp).2 (3 + 2 * i) (by omega) (by omega)

private def countScan (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => (if isPrimeB a then 1 else 0) + countScan (a + 1) len

private theorem countScan_spec (a len : ℕ) :
    Nat.count Nat.Prime (a + len) = Nat.count Nat.Prime a + countScan a len := by
  induction len generalizing a with
  | zero => simp [countScan]
  | succ len ih =>
    rw [show a + (len + 1) = a + 1 + len by omega, ih, Nat.count_succ]
    by_cases h : Nat.Prime a
    · simp [countScan, isPrimeB_spec, h]; omega
    · simp [countScan, isPrimeB_spec, h]

private def scan (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | len + 1 => if isPrimeB a then a :: scan (a + 1) len else scan (a + 1) len

private theorem scan_count (a len : ℕ) :
    Nat.count Nat.Prime (a + len) = Nat.count Nat.Prime a + (scan a len).length := by
  induction len generalizing a with
  | zero => simp [scan]
  | succ len ih =>
    rw [show a + (len + 1) = a + 1 + len by omega, ih, Nat.count_succ]
    by_cases h : Nat.Prime a
    · simp [scan, isPrimeB_spec, h]; omega
    · simp [scan, isPrimeB_spec, h]

private theorem scan_rank (a len i : ℕ) (hi : i < (scan a len).length) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime a + i) = (scan a len).getD i 0 := by
  induction len generalizing a i with
  | zero => simp [scan] at hi
  | succ len ih =>
    by_cases hp : a.Prime
    · cases i with
      | zero => simp [scan, isPrimeB_spec, hp]
      | succ i =>
        have h : i < (scan (a + 1) len).length := by simpa [scan, isPrimeB_spec, hp] using hi
        have e := ih (a + 1) i h
        rw [Nat.count_succ, if_pos hp] at e
        simpa [scan, isPrimeB_spec, hp, Nat.add_assoc, Nat.add_comm 1 i] using e
    · have h : i < (scan (a + 1) len).length := by simpa [scan, isPrimeB_spec, hp] using hi
      simpa [scan, isPrimeB_spec, hp, Nat.count_succ] using ih (a + 1) i h

private def countStart (c : ℕ) : ℕ := min (c * 500) 22367

private def countCum : ℕ → ℕ
  | 0 => 0
  | 1 => 95
  | 2 => 168
  | 3 => 239
  | 4 => 303
  | 5 => 367
  | 6 => 430
  | 7 => 489
  | 8 => 550
  | 9 => 610
  | 10 => 669
  | 11 => 725
  | 12 => 783
  | 13 => 842
  | 14 => 900
  | 15 => 950
  | 16 => 1007
  | 17 => 1059
  | 18 => 1117
  | 19 => 1177
  | 20 => 1229
  | 21 => 1284
  | 22 => 1335
  | 23 => 1387
  | 24 => 1438
  | 25 => 1492
  | 26 => 1547
  | 27 => 1600
  | 28 => 1652
  | 29 => 1698
  | 30 => 1754
  | 31 => 1810
  | 32 => 1862
  | 33 => 1912
  | 34 => 1960
  | 35 => 2014
  | 36 => 2064
  | 37 => 2118
  | 38 => 2158
  | 39 => 2212
  | 40 => 2262
  | 41 => 2313
  | 42 => 2360
  | 43 => 2412
  | 44 => 2464
  | 45 => 2502
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_count_chunk (c : Fin 45) :
    countStart c.val ≤ countStart (c.val + 1) ∧
      countCum c.val ≤ countCum (c.val + 1) ∧
      countScan (countStart c.val) (countStart (c.val + 1) - countStart c.val) =
        countCum (c.val + 1) - countCum c.val := by
  fin_cases c <;> decide +kernel

private theorem count_at_chunk (c : ℕ) (hc : c ≤ 45) :
    Nat.count Nat.Prime (countStart c) = countCum c := by
  induction c with
  | zero => simp [countStart, countCum]
  | succ c ih =>
    obtain ⟨hs, hcum, hscan⟩ := checked_count_chunk ⟨c, by omega⟩
    dsimp only at hs hcum hscan
    have raw := countScan_spec (countStart c) (countStart (c + 1) - countStart c)
    rw [Nat.add_sub_of_le hs, hscan, ih (by omega)] at raw
    omega

private theorem count_base : Nat.count Nat.Prime 22367 = 2502 := by
  have h := count_at_chunk 45 (le_refl _)
  have hs : countStart 45 = 22367 := by decide
  have hc : countCum 45 = 2502 := rfl
  rw [hs, hc] at h
  exact h

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_small :
    scan 0 380 = smallPrimes ∧ smallPrimes.length = 75 := by
  decide +kernel

private theorem nth_small (i : ℕ) (hi : i < 75) :
    Nat.nth Nat.Prime i = smallPrimes.getD i 0 := by
  obtain ⟨eq, len⟩ := checked_small
  have lt : i < (scan 0 380).length := by rw [eq, len]; exact hi
  have e := scan_rank 0 380 i lt
  simpa [eq] using e

private def hiStart : ℕ → ℕ
  | 0 => 22367
  | 1 => 23017
  | 2 => 23633
  | 3 => 24223
  | 4 => 24971
  | 5 => 25633
  | 6 => 26263
  | 7 => 26893
  | 8 => 27631
  | 9 => 28279
  | _ => 0

private def hiBlock : ℕ → List ℕ
  | 0 => [22367, 22369, 22381, 22391, 22397, 22409, 22433, 22441, 22447, 22453, 22469, 22481, 22483, 22501, 22511, 22531, 22541, 22543, 22549, 22567, 22571, 22573, 22613, 22619, 22621, 22637, 22639, 22643, 22651, 22669, 22679, 22691, 22697, 22699, 22709, 22717, 22721, 22727, 22739, 22741, 22751, 22769, 22777, 22783, 22787, 22807, 22811, 22817, 22853, 22859, 22861, 22871, 22877, 22901, 22907, 22921, 22937, 22943, 22961, 22963, 22973, 22993, 23003, 23011]
  | 1 => [23017, 23021, 23027, 23029, 23039, 23041, 23053, 23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131, 23143, 23159, 23167, 23173, 23189, 23197, 23201, 23203, 23209, 23227, 23251, 23269, 23279, 23291, 23293, 23297, 23311, 23321, 23327, 23333, 23339, 23357, 23369, 23371, 23399, 23417, 23431, 23447, 23459, 23473, 23497, 23509, 23531, 23537, 23539, 23549, 23557, 23561, 23563, 23567, 23581, 23593, 23599, 23603, 23609, 23623, 23627, 23629]
  | 2 => [23633, 23663, 23669, 23671, 23677, 23687, 23689, 23719, 23741, 23743, 23747, 23753, 23761, 23767, 23773, 23789, 23801, 23813, 23819, 23827, 23831, 23833, 23857, 23869, 23873, 23879, 23887, 23893, 23899, 23909, 23911, 23917, 23929, 23957, 23971, 23977, 23981, 23993, 24001, 24007, 24019, 24023, 24029, 24043, 24049, 24061, 24071, 24077, 24083, 24091, 24097, 24103, 24107, 24109, 24113, 24121, 24133, 24137, 24151, 24169, 24179, 24181, 24197, 24203]
  | 3 => [24223, 24229, 24239, 24247, 24251, 24281, 24317, 24329, 24337, 24359, 24371, 24373, 24379, 24391, 24407, 24413, 24419, 24421, 24439, 24443, 24469, 24473, 24481, 24499, 24509, 24517, 24527, 24533, 24547, 24551, 24571, 24593, 24611, 24623, 24631, 24659, 24671, 24677, 24683, 24691, 24697, 24709, 24733, 24749, 24763, 24767, 24781, 24793, 24799, 24809, 24821, 24841, 24847, 24851, 24859, 24877, 24889, 24907, 24917, 24919, 24923, 24943, 24953, 24967]
  | 4 => [24971, 24977, 24979, 24989, 25013, 25031, 25033, 25037, 25057, 25073, 25087, 25097, 25111, 25117, 25121, 25127, 25147, 25153, 25163, 25169, 25171, 25183, 25189, 25219, 25229, 25237, 25243, 25247, 25253, 25261, 25301, 25303, 25307, 25309, 25321, 25339, 25343, 25349, 25357, 25367, 25373, 25391, 25409, 25411, 25423, 25439, 25447, 25453, 25457, 25463, 25469, 25471, 25523, 25537, 25541, 25561, 25577, 25579, 25583, 25589, 25601, 25603, 25609, 25621]
  | 5 => [25633, 25639, 25643, 25657, 25667, 25673, 25679, 25693, 25703, 25717, 25733, 25741, 25747, 25759, 25763, 25771, 25793, 25799, 25801, 25819, 25841, 25847, 25849, 25867, 25873, 25889, 25903, 25913, 25919, 25931, 25933, 25939, 25943, 25951, 25969, 25981, 25997, 25999, 26003, 26017, 26021, 26029, 26041, 26053, 26083, 26099, 26107, 26111, 26113, 26119, 26141, 26153, 26161, 26171, 26177, 26183, 26189, 26203, 26209, 26227, 26237, 26249, 26251, 26261]
  | 6 => [26263, 26267, 26293, 26297, 26309, 26317, 26321, 26339, 26347, 26357, 26371, 26387, 26393, 26399, 26407, 26417, 26423, 26431, 26437, 26449, 26459, 26479, 26489, 26497, 26501, 26513, 26539, 26557, 26561, 26573, 26591, 26597, 26627, 26633, 26641, 26647, 26669, 26681, 26683, 26687, 26693, 26699, 26701, 26711, 26713, 26717, 26723, 26729, 26731, 26737, 26759, 26777, 26783, 26801, 26813, 26821, 26833, 26839, 26849, 26861, 26863, 26879, 26881, 26891]
  | 7 => [26893, 26903, 26921, 26927, 26947, 26951, 26953, 26959, 26981, 26987, 26993, 27011, 27017, 27031, 27043, 27059, 27061, 27067, 27073, 27077, 27091, 27103, 27107, 27109, 27127, 27143, 27179, 27191, 27197, 27211, 27239, 27241, 27253, 27259, 27271, 27277, 27281, 27283, 27299, 27329, 27337, 27361, 27367, 27397, 27407, 27409, 27427, 27431, 27437, 27449, 27457, 27479, 27481, 27487, 27509, 27527, 27529, 27539, 27541, 27551, 27581, 27583, 27611, 27617]
  | 8 => [27631, 27647, 27653, 27673, 27689, 27691, 27697, 27701, 27733, 27737, 27739, 27743, 27749, 27751, 27763, 27767, 27773, 27779, 27791, 27793, 27799, 27803, 27809, 27817, 27823, 27827, 27847, 27851, 27883, 27893, 27901, 27917, 27919, 27941, 27943, 27947, 27953, 27961, 27967, 27983, 27997, 28001, 28019, 28027, 28031, 28051, 28057, 28069, 28081, 28087, 28097, 28099, 28109, 28111, 28123, 28151, 28163, 28181, 28183, 28201, 28211, 28219, 28229, 28277]
  | _ => []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_hi_block (b : Fin 9) :
    hiStart b.val ≤ hiStart (b.val + 1) ∧
      scan (hiStart b.val) (hiStart (b.val + 1) - hiStart b.val) = hiBlock b.val ∧
      (hiBlock b.val).length = 64 := by
  fin_cases b <;> decide +kernel

private theorem hi_rank_start (b : ℕ) (hb : b ≤ 9) :
    Nat.count Nat.Prime (hiStart b) = 2502 + b * 64 := by
  induction b with
  | zero => simpa [hiStart] using count_base
  | succ b ih =>
    obtain ⟨le, scan_eq, len⟩ := checked_hi_block ⟨b, by omega⟩
    dsimp only at le scan_eq len
    have raw := scan_count (hiStart b) (hiStart (b + 1) - hiStart b)
    rw [Nat.add_sub_of_le le, scan_eq, len, ih (by omega)] at raw
    omega

private def hiValue (r : ℕ) : ℕ := (hiBlock (r / 64)).getD (r % 64) 0

private theorem nth_hi (i : ℕ) (hlo : 2502 ≤ i) (hhi : i < 3078) :
    Nat.nth Nat.Prime i = hiValue (i - 2502) := by
  let r := i - 2502
  let b := r / 64
  have hb : b < 9 := by dsimp [b, r]; omega
  obtain ⟨_, eq, len⟩ := checked_hi_block ⟨b, hb⟩
  dsimp only at eq len
  have lt : r % 64 < (scan (hiStart b) (hiStart (b + 1) - hiStart b)).length := by
    rw [eq, len]
    omega
  have e := scan_rank (hiStart b) _ (r % 64) lt
  rw [hi_rank_start b hb.le, eq, show 2502 + b * 64 + r % 64 = i by dsimp [b, r]; omega] at e
  exact e

private def witnessBlock : ℕ → List ℕ
  | 0 => [3, 1, 8, 7, 9, 11, 6, 5, 7, 12, 4, 3, 1, 9, 8, 4, 3, 1, 6, 4, 3, 1, 4, 3, 1, 3, 1, 6, 5, 8, 7, 4, 3, 1, 5, 12, 15, 4, 3, 1, 8, 7, 13, 12, 6, 5, 9, 19, 4, 3, 1, 10, 18, 6, 5, 23, 9, 4, 3, 1, 7, 6, 5, 6]
  | 1 => [5, 4, 3, 1, 3, 1, 4, 3, 1, 17, 9, 11, 10, 8, 7, 12, 19, 6, 5, 15, 8, 4, 3, 1, 6, 5, 9, 13, 4, 3, 1, 11, 10, 6, 5, 11, 10, 4, 3, 1, 8, 7, 14, 12, 6, 5, 12, 19, 4, 3, 1, 11, 4, 3, 1, 10, 42, 6, 5, 75, 8, 4, 3, 1]
  | 2 => [6, 4, 3, 1, 4, 3, 1, 4, 3, 1, 21, 8, 7, 44, 19, 6, 5, 9, 54, 4, 3, 1, 15, 42, 6, 5, 13, 33, 4, 3, 1, 20, 32, 14, 11, 10, 32, 12, 43, 16, 9, 30, 11, 8, 7, 16, 35, 6, 5, 26, 15, 4, 3, 1, 13, 6, 5, 10, 33, 4, 3, 1, 9, 10]
  | 3 => [23, 8, 7, 22, 9, 6, 5, 8, 7, 4, 3, 1, 5, 25, 22, 4, 3, 1, 17, 19, 20, 26, 27, 16, 18, 17, 25, 32, 15, 17, 16, 14, 13, 21, 16, 12, 23, 19, 14, 13, 11, 10, 12, 13, 21, 20, 9, 11, 10, 8, 7, 11, 10, 6, 5, 18, 8, 4, 3, 1, 6, 5, 23, 31]
  | 4 => [4, 3, 1, 14, 4, 3, 1, 9, 26, 12, 8, 7, 11, 10, 6, 5, 13, 31, 4, 3, 1, 8, 7, 8, 7, 6, 5, 6, 5, 4, 3, 1, 3, 1, 7, 19, 20, 6, 5, 10, 18, 4, 3, 1, 9, 6, 5, 8, 7, 4, 3, 1, 5, 17, 14, 4, 3, 1, 12, 4, 3, 1, 12, 11]
  | 5 => [10, 16, 14, 11, 10, 9, 12, 17, 8, 7, 13, 11, 6, 5, 20, 19, 4, 3, 1, 10, 4, 3, 1, 17, 6, 5, 16, 8, 4, 3, 1, 6, 5, 15, 14, 4, 3, 1, 8, 7, 12, 25, 6, 5, 10, 11, 4, 3, 1, 9, 22, 9, 8, 7, 8, 7, 6, 5, 6, 5, 4, 3, 1, 3]
  | 6 => [1, 17, 16, 17, 22, 23, 16, 15, 16, 21, 14, 13, 16, 15, 12, 13, 14, 13, 12, 11, 10, 13, 18, 11, 10, 9, 10, 26, 8, 7, 10, 9, 6, 5, 8, 7, 4, 3, 1, 5, 4, 3, 1, 3, 1, 11, 4, 3, 1, 9, 8, 7, 8, 7, 6, 5, 6, 5, 4, 3, 1, 3, 1, 3]
  | 7 => [1, 5, 20, 9, 4, 3, 1, 7, 20, 14, 6, 5, 11, 8, 4, 3, 1, 6, 5, 10, 16, 4, 3, 1, 9, 6, 5, 8, 7, 4, 3, 1, 5, 11, 10, 4, 3, 1, 10, 6, 5, 14, 8, 4, 3, 1, 6, 5, 8, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | _ => []

private def witness (n : ℕ) : ℕ :=
  (witnessBlock ((n - 2501) / 64)).getD ((n - 2501) % 64) 0

private def checked (n : ℕ) : Prop :=
  let j := witness n
  0 < j ∧ j < 76 ∧ j < n ∧
    let m := n - j + smallPrimes.getD (j - 1) 0
    2502 ≤ m - 1 ∧ m - 1 < 3078 ∧
      isPrimeB (hiValue (m - 1 - 2502) + 2) = true

private instance (n : ℕ) : Decidable (checked n) := by unfold checked; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_witness (b : Fin 8) :
    ∀ r : Fin 64, 2501 + 64 * b.val + r.val ≤ 3000 → checked (2501 + 64 * b.val + r.val) := by
  fin_cases b <;> decide +kernel

end OeisA234694C6Band2501To3000

open OeisA234694C6Band2501To3000

theorem OMA.solution : OMA.R_OeisA234694_conjecture_6_R1_H2_R1_H1_R1.H2 := by
  intro n hn hcap
  let b : Fin 8 := ⟨(n - 2501) / 64, by omega⟩
  let r : Fin 64 := ⟨(n - 2501) % 64, by omega⟩
  have eq : 2501 + 64 * b.val + r.val = n := by dsimp [b, r]; omega
  have h := checked_witness b r (eq.symm ▸ hcap)
  rw [eq] at h
  obtain ⟨jpos, j76, jlt, hmlo, hmhi, hp⟩ := h
  let j := witness n
  change 0 < j at jpos
  change j < 76 at j76
  change j < n at jlt
  refine ⟨n - j, by omega, by omega, ?_⟩
  dsimp only
  rw [show n - (n - j) - 1 = j - 1 by omega,
    nth_small (j - 1) (by omega : j - 1 < 75)]
  change 2502 ≤ n - j + smallPrimes.getD (j - 1) 0 - 1 at hmlo
  change n - j + smallPrimes.getD (j - 1) 0 - 1 < 3078 at hmhi
  rw [nth_hi _ hmlo hmhi]
  exact (isPrimeB_spec _).mp hp
