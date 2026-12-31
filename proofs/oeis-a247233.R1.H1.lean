import OMAReductions.R_oeis_a247233_R1

/- A075323 pairs unused odd primes at successively increasing even distances.
In position 2n the only possible partner of 2683 is 2683 - 2n.

Check the first 1006 pairs with bit masks. Bit i of the current mask indicates
that i is an unused odd prime, in the range i < 20000. A shift and intersection
thus produce precisely the candidates for the next pair, up to the cutoff.
For each proposed p we check every bit through p at once. The last mask
certifies that all odd primes below 671 are already used, excluding every
later pair. This needs no assumption about existence of later pairs. -/

namespace PairBits
def erase (m b : ℕ) := m ^^^ (m &&& b)

/-- Bits at the first 2^k multiples of d, including zero. -/
def multiples (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let a := multiples d k
    a ||| (a <<< (d * 2 ^ k))

/-- Start with 3 through 19999, then strike proper multiples of 2 through k+1. -/
def sieve : ℕ → ℕ
  | 0 => erase (2 ^ 20000 - 1) (2 ^ 3 - 1)
  | k + 1 => erase (sieve k) (erase (multiples (k + 2) 14) (2 ^ (k + 2)))

def check : List ℕ → ℕ → ℕ → Bool
  | [], n, a => a % 2 ^ (2683 - 2 * n) == 0
  | p :: ps, n, a =>
    let q := p + 2 * (n + 1)
    decide (q < 20000) && !(q == 2683) &&
      ((a &&& (a >>> (2 * (n + 1)))) % 2 ^ (p + 1) == 2 ^ p) &&
      check ps (n + 1) (erase a (2 ^ p ||| 2 ^ q))


theorem erase_bit (a b k : ℕ) :
    (erase a b).testBit k = true ↔ a.testBit k = true ∧ ¬ b.testBit k = true := by
  rw [erase, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit k <;> cases b.testBit k <;> decide

theorem multiples_bit {d : ℕ} (hd : 0 < d) (k i : ℕ) :
    (multiples d k).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ k := by
  induction k generalizing i with
  | zero =>
    rw [multiples, show (1 : ℕ) = 2 ^ (0 : ℕ) by decide, Nat.testBit_two_pow,
      decide_eq_true_eq, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨h,lt⟩
      by_contra hn
      have := Nat.le_of_dvd (show 0 < i by omega) h
      omega
  | succ k ih =>
    simp only [multiples, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih]
    rw [pow_succ, ← Nat.mul_assoc]
    by_cases h : d * 2 ^ k ≤ i
    · rw [Nat.dvd_sub_iff_left h (dvd_mul_right d (2 ^ k))]
      omega
    · omega

theorem sieve_bit {i : ℕ} (hi : i < 20000) (k : ℕ) :
    (sieve k).testBit i = true ↔ 3 ≤ i ∧
      ∀ d : ℕ, 2 ≤ d → d ≤ k + 1 → d ∣ i → d = i := by
  induction k with
  | zero =>
    simp only [sieve, erase_bit, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact ⟨fun ⟨_,h⟩ => ⟨by omega, fun d hd h1 => by omega⟩, fun h => ⟨hi, by omega⟩⟩
  | succ k ih =>
    have hb : i < (k + 2) * 2 ^ 14 := by omega
    rw [sieve, erase_bit, ih, erase_bit, multiples_bit (by omega), Nat.testBit_two_pow,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h3, h⟩, hn⟩
      refine ⟨h3, fun d hd hk hdiv => ?_⟩
      by_cases hl : d ≤ k + 1
      · exact h d hd hl hdiv
      · have : d = k + 2 := by omega
        subst d
        exact by_contra fun neq => hn ⟨⟨hdiv, hb⟩,neq⟩
    · rintro ⟨h3,h⟩
      exact ⟨⟨h3, fun d hd hk => h d hd (by omega)⟩,
        fun ⟨⟨hdiv,_⟩,neq⟩ => neq (h _ (by omega) (by omega) hdiv)⟩

theorem initial_bit {i : ℕ} (hi : i < 20000) :
    (sieve 141).testBit i = true ↔ i.Prime ∧ i ≠ 2 := by
  rw [sieve_bit hi]
  constructor
  · rintro ⟨h3, h⟩
    refine ⟨?_, by omega⟩
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < i) hn
    have h2 := (Nat.minFac_prime (by omega : i ≠ 1)).two_le
    have hb : i.minFac ≤ 141 + 1 := by nlinarith
    have he := h _ h2 hb (Nat.minFac_dvd i)
    rw [he] at hs
    nlinarith
  · rintro ⟨hp, hne⟩
    have := hp.two_le
    exact ⟨by omega, fun d hd _ h => ((hp.dvd_iff_eq (by omega : d ≠ 1)).mp h).symm⟩

open OMA.S_oeis_a247233

def Valid (n a : ℕ) : Prop :=
  ∀ i < 20000, a.testBit i = true ↔ i.Prime ∧ i ≠ 2 ∧ i ∉ used n

def Choice (n p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ p ∉ used n ∧ (p + 2 * (n + 1)).Prime ∧ p + 2 * (n + 1) ∉ used n

theorem choice_bit {a n : ℕ} (h : Valid n a) {p : ℕ} (hp : p + 2 * (n + 1) < 20000) :
    (a &&& (a >>> (2 * (n + 1)))).testBit p = true ↔ Choice n p := by
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm _ p, Bool.and_eq_true,
    h p (by omega), h _ hp]
  constructor
  · rintro ⟨⟨h1,h2,h3⟩,h4,_,h5⟩
    exact ⟨h1,h2,h3,h4,h5⟩
  · rintro ⟨h1,h2,h3,h4,h5⟩
    have := h1.two_le
    exact ⟨⟨h1,h2,h3⟩,h4,by omega,h5⟩

theorem least_choice {a n p : ℕ} (h : Valid n a) (hp : p + 2 * (n + 1) < 20000)
    (ht : (a &&& (a >>> (2 * (n + 1)))) % 2 ^ (p + 1) = 2 ^ p) :
    lo (n + 1) (used n) = p := by
  have hb (i : ℕ) (hi : i ≤ p) : Choice n i ↔ p = i := by
    have e := congrArg (fun w : ℕ => w.testBit i) ht
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow, decide_eq_true (by omega : i < p + 1), Bool.true_and] at e
    rw [← choice_bit h (by omega), e, decide_eq_true_eq]
  have hl : IsLeast {i | Choice n i} p := by
    refine ⟨(hb p le_rfl).mpr rfl, fun i hi => ?_⟩
    by_cases hle : i ≤ p
    · exact le_of_eq ((hb i hle).mp hi)
    · omega
  exact hl.csInf_eq

theorem next_valid {a n p : ℕ} (h : Valid n a) (hp : lo (n + 1) (used n) = p) :
    Valid (n + 1) (erase a (2 ^ p ||| 2 ^ (p + 2 * (n + 1)))) := by
  intro i hi
  rw [erase_bit, h i hi, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    Nat.testBit_two_pow, decide_eq_true_eq, decide_eq_true_eq, used, hp,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem used_mono : Monotone used := by
  apply monotone_nat_of_le_succ
  intro n
  rw [used]
  exact Finset.subset_union_left

theorem tail_safe {a n : ℕ} (h : Valid n a) (ht : a % 2 ^ (2683 - 2 * n) = 0)
    {k : ℕ} (hk : n ≤ k) : lo (k + 1) (used k) + 2 * (k + 1) ≠ 2683 := by
  change sInf {i | Choice k i} + 2 * (k + 1) ≠ 2683
  intro he
  have hn : {i | Choice k i}.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Nat.sInf_empty] at he
    omega
  let p := sInf {i | Choice k i}
  change p + 2 * (k + 1) = 2683 at he
  have hc : Choice k p := Nat.sInf_mem hn
  have hm : p ∉ used n := fun hu => hc.2.2.1 (used_mono hk hu)
  have hb := (h p (by omega)).mpr ⟨hc.1,hc.2.1,hm⟩
  have hl : p < 2683 - 2 * n := by omega
  have eq := congrArg (fun w : ℕ => w.testBit p) ht
  simp [Nat.testBit_mod_two_pow,hl,hb] at eq

theorem sound (ps : List ℕ) {n a : ℕ} (h : Valid n a) (ht : check ps n a = true)
    {k : ℕ} (hk : n ≤ k) : lo (k + 1) (used k) + 2 * (k + 1) ≠ 2683 := by
  induction ps generalizing n a with
  | nil =>
    simp only [check, beq_iff_eq] at ht
    exact tail_safe h ht hk
  | cons p ps ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne, beq_iff_eq] at ht
    obtain ⟨⟨⟨hbound,hne⟩,hb⟩,ht⟩ := ht
    have hl := least_choice h hbound hb
    rcases eq_or_lt_of_le hk with rfl | lt
    · rw [hl]
      exact hne
    · exact ih (next_valid h hl) ht lt

/- Explicit lower members of the prefix. All candidate and boundary tests are checked in Lean. -/

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem verified : ∃ ps, check ps 0 (sieve 141) = true := by
  refine ⟨[3, 7, 13, 23, 37, 17, 53, 43, 61, 83, 109, 73, 101, 139, 41, 149, 157, 137, 113, 193, 197, 179,
    211, 229, 263, 199, 227, 107, 331, 293, 311, 283, 241, 269, 349, 359, 383, 367, 401, 317, 379,
    439, 491, 421, 409, 449, 463, 467, 503, 487, 571, 647, 547, 569, 521, 607, 613, 593, 643, 619,
    701, 733, 617, 641, 691, 787, 773, 661, 809, 827, 811, 839, 683, 883, 859, 881, 757, 863, 929,
    853, 271, 887, 937, 941, 1061, 877, 977, 1223, 1039, 991, 971, 997, 1063, 1091, 1069, 1021,
    1097, 1093, 1123, 1229, 1117, 1163, 1277, 1201, 1237, 1451, 1297, 1283, 1361, 1303, 1327, 1307,
    1381, 1373, 1193, 1489, 1433, 1487, 1459, 1187, 1301, 1567, 1453, 1493, 1597, 1481, 1439, 1621,
    1609, 1571, 1627, 1559, 1613, 1759, 1637, 1871, 1657, 1471, 1583, 1669, 1619, 1709, 1753, 1801,
    1913, 1777, 1787, 1973, 1789, 1783, 1979, 1933, 1873, 2003, 1987, 1997, 2063, 1951, 2029, 2153,
    2011, 2017, 2111, 2053, 2129, 2207, 2113, 2131, 2213, 1999, 2099, 2273, 2287, 2243, 2357, 2389,
    2239, 2393, 2221, 2161, 2141, 2293, 2411, 2351, 2251, 2417, 2423, 2647, 2531, 2477, 2371, 2383,
    2663, 2731, 2549, 2399, 2689, 2557, 2711, 2803, 2609, 2897, 2137, 2659, 2819, 2677, 2837, 2801,
    2971, 2833, 2699, 1129, 2887, 2843, 2917, 2927, 2729, 3181, 2861, 2879, 3019, 2693, 3167, 3001,
    2957, 3191, 3037, 2713, 2903, 3079, 3209, 2969, 3061, 2999, 3041, 2851, 3259, 3221, 3343, 3371,
    3257, 3463, 3187, 3533, 3307, 3331, 2963, 3517, 3391, 3557, 3499, 3329, 3413, 3373, 89, 3581,
    3559, 3583, 3593, 3469, 3529, 3677, 3607, 3631, 3623, 3547, 3709, 3761, 3691, 3637, 3719, 3727,
    3793, 3779, 3541, 3659, 3803, 3571, 3701, 3863, 3847, 3877, 3917, 3769, 3911, 4019, 3943, 3931,
    4253, 3967, 3767, 3929, 3907, 4049, 4007, 4129, 3853, 3923, 4219, 4003, 4157, 4273, 4283, 4391,
    4363, 4027, 4289, 4621, 4421, 4241, 4549, 4397, 4451, 4561, 4373, 4649, 4663, 4463, 4793, 4231,
    4567, 4139, 4657, 4583, 4457, 4729, 4679, 4523, 4651, 4691, 4751, 4723, 4733, 5081, 4801, 4909,
    4673, 4993, 4799, 4643, 4957, 4967, 4937, 4813, 4703, 4787, 4789, 4951, 4943, 5011, 4217, 5087,
    4987, 5009, 5147, 5101, 4969, 5153, 5023, 4933, 5441, 5059, 4931, 5051, 5113, 5119, 5273, 5167,
    5519, 5507, 5197, 5407, 5531, 5233, 5261, 5591, 5419, 5443, 5279, 5227, 5449, 5573, 5437, 5503,
    5801, 5527, 5807, 5861, 5743, 5417, 5879, 5569, 5821, 6053, 5521, 5659, 5897, 5563, 5881, 6029,
    5689, 5557, 5867, 5953, 5737, 6317, 5839, 6047, 6089, 6079, 6217, 6143, 6043, 5701, 6131, 5827,
    6113, 5927, 6073, 5849, 6551, 6133, 6263, 6101, 6067, 6269, 6323, 5923, 6221, 6449, 6121, 6287,
    6737, 6091, 6367, 6701, 6229, 6421, 6329, 6373, 6469, 6803, 6301, 6481, 6569, 6781, 6389, 6827,
    6553, 6577, 6719, 6427, 6733, 6599, 6397, 6791, 7013, 6991, 6563, 6833, 6619, 6793, 7127, 7159,
    6971, 6857, 6709, 6823, 6473, 6883, 6379, 7019, 6703, 7001, 7043, 7057, 6997, 7211, 6871, 7219,
    7229, 7333, 7243, 7193, 7069, 7247, 7457, 7537, 7489, 7349, 7561, 7027, 7433, 7549, 7583, 7529,
    7669, 7681, 7691, 7699, 7499, 7523, 7417, 7213, 7589, 7741, 7727, 7547, 7591, 7577, 7517, 8017,
    7757, 7793, 7933, 7817, 7607, 8101, 8089, 7853, 8269, 7879, 7841, 8233, 7883, 7877, 8287, 8117,
    8093, 8263, 7937, 7559, 8311, 7873, 8111, 8389, 8059, 8081, 8293, 8123, 7919, 7867, 8171, 8231,
    8377, 8069, 7487, 8317, 8669, 8237, 8647, 8369, 8243, 8443, 8353, 8291, 8629, 8363, 8273, 8713,
    8681, 8387, 8461, 8731, 8147, 8707, 8737, 8693, 8719, 8747, 8627, 8779, 8761, 8819, 9013, 9007,
    8447, 9067, 9011, 9209, 8971, 9029, 8807, 8839, 8867, 8837, 9283, 8863, 9221, 9091, 8969, 8429,
    9103, 9059, 9239, 9109, 9049, 9431, 9433, 8861, 9437, 9187, 9227, 9293, 9043, 9241, 9497, 9343,
    9439, 9533, 9631, 9547, 9677, 9199, 9421, 9491, 9649, 8831, 9623, 9619, 9539, 9419, 9643, 9661,
    9689, 9697, 9719, 9791, 9679, 9733, 9629, 9739, 8803, 9521, 9397, 9787, 10079, 9781, 9883, 9851,
    9811, 9929, 10181, 10111, 9949, 10091, 10099, 9817, 10139, 10321, 9941, 10313, 9721, 10103,
    10529, 10177, 10273, 10211, 10459, 9931, 10499, 10333, 10267, 10613, 10093, 10357, 10343, 10477,
    10259, 10487, 10141, 10337, 10607, 11149, 10513, 10691, 10687, 9901, 10601, 10567, 10709, 10733,
    10531, 10331, 10463, 10597, 10739, 11171, 10729, 10831, 10589, 10867, 10957, 11069, 10837,
    10847, 10979, 11083, 10303, 11087, 11071, 10799, 11177, 11119, 11159, 11351, 10987, 11173,
    11279, 11491, 11117, 11549, 11287, 11261, 11273, 11311, 11519, 11321, 11503, 11197, 11447,
    11719, 11471, 11801, 11443, 11329, 11369, 11551, 11579, 11633, 11497, 11867, 11717, 12109,
    11789, 11909, 11317, 11743, 11831, 11887, 11939, 11783, 11731, 11923, 11807, 12007, 11903,
    11981, 12253, 11299, 12011, 12049, 12143, 11933, 12289, 11779, 12119, 12163, 12073, 12149,
    12241, 12157, 12101, 12301, 12037, 12161, 12379, 11987, 12269, 12391, 12421, 12329, 12451,
    12503, 12281, 12601, 12323, 12347, 12409, 12197, 12437, 12277, 12491, 12653, 12511, 12577,
    12983, 12433, 12619, 12671, 12721, 12659, 12821, 12739, 12517, 12809, 12613, 12263, 12413,
    12919, 12541, 12899, 12553, 12641, 12923, 12979, 13043, 13121, 12829, 12841, 13109, 13003,
    12853, 13001, 12907, 13127, 12647, 13033, 13103, 13187, 13171, 13009, 13151, 13099, 13049,
    12377, 12967, 13241, 13229, 13063, 13159, 13457, 13177, 13463, 13313, 13597, 13339, 13613,
    13399, 13337, 12611, 13147, 13451, 13619, 13417, 13469, 13697, 13537, 13729, 13487, 13711,
    13327, 13901, 13759, 13691, 13781, 13933, 13723, 13883, 13921, 13721, 14177, 14071, 14033,
    14087, 14341, 14173, 13907, 13789, 13879, 13709, 14323, 14437, 14321, 14347, 14387, 14879,
    14431, 14369, 14489, 14767, 14683, 14423, 14449, 14549, 14561, 13687, 14083, 14633, 14713,
    14411, 14783, 14563, 14551, 14771, 14869, 14639, 14951, 14851, 14753, 14717, 14419, 14867,
    14891, 15061, 14929, 15149, 14947, 14543, 14939, 15199, 14593, 15053, 14779, 14957, 15359,
    15193, 15091, 15083, 14389, 14969, 15263, 15271, 15139, 15227, 15241, 15313, 15173, 15073,
    15277, 15377, 15259, 15511, 15473, 15319, 15287, 15329, 15331, 15101, 15551, 15217, 15299,
    15497, 15583, 15559, 15731, 15679, 15361, 15569, 14923, 15541, 15803, 15823, 15383, 15581,
    15667, 15683, 15767, 15739, 15373, 15629, 15913, 15733, 15671, 15877, 15649, 16547, 15973,
    15809, 15773, 15727, 15737, 15791, 15661, 15349, 15887, 15937, 16001, 15923, 16087, 15787,
    15959, 16111, 15971, 15881, 16369, 15889, 16253, 16063, 15991, 16007, 15919, 16057, 16061,
    16141, 16231, 16103, 16273, 16091, 16301, 16729, 16363, 16421, 16453, 16573, 659], ?_⟩
  decide +kernel
theorem safe (k : ℕ) : lo (k + 1) (used k) + 2 * (k + 1) ≠ 2683 := by
  obtain ⟨ps,ht⟩ := verified
  have h : Valid 0 (sieve 141) := by
    intro i hi
    simp [initial_bit hi, used]
  exact sound ps h ht (Nat.zero_le k)

end PairBits

theorem OMA.solution : OMA.R_oeis_a247233_R1.H1 := by
  intro m he _
  simpa only [OMA.S_oeis_a247233.A, he, Nat.zero_ne_one, if_false] using
    PairBits.safe ((m - 1) / 2)
