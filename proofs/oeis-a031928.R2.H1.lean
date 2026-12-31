import OMAReductions.R_oeis_a031928_R2
import Mathlib

/-!
We check the entire list of starting primes for gaps of ten through 110251.
Each entry certifies the next set bit, so the prime indices do not require
a separate enumeration. The sieve uses the geometric masks from my proof of
OeisA262403.conjecture_4.R2.H1.
-/

namespace GapI
open OMA.S_oeis_a031928

def quickRep (p m : ℕ) : ℕ := ((1 <<< (p*m))-1) / ((1 <<< p)-1)
def testMask (N : ℕ) : ℕ → ℕ
  | 0 => 3
  | p+1 =>
    let u := testMask N p
    if u.testBit (p+1) then u else
      u ||| (quickRep (p+1) (N/(p+1)+1) <<< (2*(p+1)))


theorem cutdvd {p i a : ℕ} (hp : p ∣ a) (he : a ≤ i) :
    p ∣ i-a ↔ p ∣ i := by
  constructor
  · intro h
    simpa only [Nat.sub_add_cancel he] using dvd_add h hp
  · exact fun h => Nat.dvd_sub h hp


def rp (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => 2^p * rp p m + 1

theorem qr (p m : ℕ) (hp : 0 < p) : quickRep p m = rp p m := by
  have hh : 1 < 2^p := Nat.one_lt_two_pow hp.ne'
  have h : (2^p-1)*rp p m + 1 = 2^(p*m) := by
    induction m with
    | zero => simp [rp]
    | succ m ih =>
      rw [rp, Nat.mul_succ p m, pow_add, ← ih]
      nlinarith [Nat.sub_add_cancel (le_of_lt hh)]
  simp only [quickRep, Nat.shiftLeft_eq, one_mul, ← h, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel_left _ (by omega)

theorem repBits (p m i : ℕ) (hp : 0 < p) :
    (quickRep p m).testBit i = true ↔ p ∣ i ∧ i < p*m := by
  rw [qr p m hp]
  induction m generalizing i with
  | zero => simp [rp]
  | succ m ih =>
    rw [rp, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow hp.ne'), Nat.mul_succ]
    by_cases he : i < p
    · rw [if_pos he, show (1 : ℕ) = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro rfl
        exact ⟨dvd_zero _, by omega⟩
      · rintro ⟨hd,_⟩
        by_contra ne
        exact he.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero (Ne.symm ne)) hd)
    · rw [if_neg he, ih, cutdvd (dvd_refl p) (by omega)]
      omega

def sieve (N : ℕ) : ℕ → ℕ
  | 0 => 3
  | p+1 => if (p+1).Prime then
      sieve N p ||| (quickRep (p+1) (N/(p+1)+1) <<< (2*(p+1)))
    else sieve N p

theorem hit (p N i : ℕ) (hp : 0 < p) (hi : i ≤ N) :
    (quickRep p (N/p+1) <<< (2*p)).testBit i = true ↔ 2*p ≤ i ∧ p ∣ i := by
  rw [Nat.testBit_shiftLeft]
  rw [Bool.and_eq_true, decide_eq_true_eq, repBits _ _ _ hp]
  have lt : i - 2*p < p * (N/p+1) := by
    apply lt_of_le_of_lt (Nat.sub_le i _ |>.trans hi)
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul hp]
    omega
  by_cases he : 2*p ≤ i
  · rw [cutdvd (dvd_mul_left p _) he]
    omega
  · omega

theorem sieveSpec (N k i : ℕ) (hi : i ≤ N) :
    (sieve N k).testBit i = true ↔
    i < 2 ∨ ∃ p, p ≤ k ∧ p.Prime ∧ 2*p ≤ i ∧ p ∣ i := by
  induction k with
  | zero =>
    have h : (3 : ℕ).testBit i = true ↔ i < 2 := by
      by_cases small : i < 2
      · interval_cases i <;> decide
      · have hle : 3 < 2^i := lt_of_lt_of_le (by decide : 3 < 2^2)
          (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow hle, small]
    simp [sieve, h, Nat.not_prime_zero]
  | succ k ih =>
    rw [sieve]
    by_cases pp : (k+1).Prime
    · rw [if_pos pp, Nat.testBit_or, Bool.or_eq_true, ih, hit _ _ _ pp.pos hi]
      constructor
      · rintro ((h|⟨p,l,a,b,c⟩)|⟨b,c⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p, by omega, a,b,c⟩
        · exact Or.inr ⟨_, le_rfl,pp,b,c⟩
      · rintro (h|⟨p,l,a,b,c⟩)
        · exact Or.inl (Or.inl h)
        by_cases e : p = k+1
        · subst p; exact Or.inr ⟨b,c⟩
        · exact Or.inl (Or.inr ⟨p, by omega,a,b,c⟩)
    · rw [if_neg pp, ih]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨p,l,a,b,c⟩
        exact ⟨p, by omega,a,b,c⟩
      · rintro ⟨p,l,a,b,c⟩
        have ne : p ≠ k+1 := fun e => pp (e ▸ a)
        exact ⟨p, by omega,a,b,c⟩

theorem spec (i : ℕ) (hi : i ≤ 110261) :
    (sieve 110261 333).testBit i = true ↔ ¬ i.Prime := by
  rw [sieveSpec _ _ _ hi]
  constructor
  · rintro (h|⟨p,_,pp,le,hd⟩)
    · exact fun a => h.not_ge a.two_le
    · exact Nat.not_prime_of_dvd_of_lt hd pp.two_le (by have := pp.two_le; omega)
  · intro h
    by_cases small : i < 2
    · exact Or.inl small
    have pp := Nat.minFac_prime (by omega : i ≠ 1)
    have sq := Nat.minFac_sq_le_self (by omega : 0 < i) h
    have lo := pp.two_le
    right
    exact ⟨i.minFac, by nlinarith, pp, by nlinarith, Nat.minFac_dvd _⟩

theorem sievePartial (N k : ℕ) (hk : k ≤ N) : testMask N k = sieve N k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [testMask, sieve, ih (by omega)]
    by_cases pp : (k+1).Prime
    · have h : (sieve N k).testBit (k+1) ≠ true := by
        rw [ne_eq, sieveSpec _ _ _ hk]
        rintro (e|⟨p,_,ph,le,hd⟩)
        · exact e.not_ge pp.two_le
        · exact Nat.not_prime_of_dvd_of_lt hd ph.two_le (by have := ph.two_le; omega) pp
      rw [if_neg h, if_pos pp]
    · have h : (sieve N k).testBit (k+1) = true := by
        rw [sieveSpec _ _ _ hk]
        by_cases hs : k+1 < 2
        · exact Or.inl hs
        have p := Nat.minFac_prime (by omega : k+1 ≠ 1)
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < k+1) pp
        have lo := p.two_le
        exact Or.inr ⟨(k+1).minFac, by nlinarith, p, by nlinarith, Nat.minFac_dvd _⟩
      rw [if_pos h, if_neg pp]

def bad := testMask 110261 333
def bits := (bad ^^^ ((1 <<< 110262) - 1)) &&&
  ((bad >>> 10) ^^^ ((1 <<< 110262) - 1)) &&&
  (bad >>> 1) &&&
  (bad >>> 2) &&&
  (bad >>> 3) &&&
  (bad >>> 4) &&&
  (bad >>> 5) &&&
  (bad >>> 6) &&&
  (bad >>> 7) &&&
  (bad >>> 8) &&&
  (bad >>> 9)

def firstAt (lo y : ℕ) : Bool :=
  decide (lo ≤ y ∧ y ≤ 110251 ∧
    (bits >>> lo) % (1 <<< (y-lo+1)) = 1 <<< (y-lo))

def chain (n x : ℕ) : List ℕ → Bool
  | [] => true
  | y :: ys => firstAt (x+1) y && decide (y^n < x^(n+1)) && chain (n+1) y ys

theorem entered {p : ℕ} (hp : p ≤ 110261) : bad.testBit p = true ↔ ¬ p.Prime := by
  rw [bad, sievePartial _ _ (by decide)]
  exact spec p hp

theorem mask {p : ℕ} (h : p ≤ 110251) : bits.testBit p = true ↔ P p := by
  have top : ((1 <<< 110262) - 1 : ℕ).testBit p = true := by
    have shape (n : ℕ) : ((1 <<< n) - 1 : ℕ).testBit p = decide (p < n) := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    rw [shape, decide_eq_true_eq]
    omega
  simp only [bits, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor, top, Bool.xor_true,
    Nat.testBit_shiftRight, Bool.not_eq_true', Bool.eq_false_iff]
  simp only [ne_eq]
  rw [entered (p := p) (by omega),
      entered (p := 10+p) (by omega),
      entered (p := 1+p) (by omega),
      entered (p := 2+p) (by omega),
      entered (p := 3+p) (by omega),
      entered (p := 4+p) (by omega),
      entered (p := 5+p) (by omega),
      entered (p := 6+p) (by omega),
      entered (p := 7+p) (by omega),
      entered (p := 8+p) (by omega),
      entered (p := 9+p) (by omega)]
  simp only [not_not, P, Nat.add_comm _ p]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩,j⟩,k⟩,l⟩
    refine ⟨a,b,?_⟩
    intro q hq hq'
    have : q = p+1 ∨ q = p+2 ∨ q = p+3 ∨ q = p+4 ∨ q = p+5 ∨ q = p+6 ∨ q = p+7 ∨ q = p+8 ∨ q = p+9 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · rintro ⟨hp,hq,hn⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp,hq⟩,hn _ (by omega) (by omega)⟩,hn _ (by omega) (by omega)⟩,hn _ (by omega) (by omega)⟩,hn _ (by omega) (by omega)⟩,hn _ (by omega) (by omega)⟩,hn _ (by omega) (by omega)⟩,hn _ (by omega) (by omega)⟩,hn _ (by omega) (by omega)⟩,hn _ (by omega) (by omega)⟩

theorem seen (lo y : ℕ) (a : firstAt lo y = true) :
    lo ≤ y ∧ P y ∧ ∀ i : ℕ, lo ≤ i → i < y → ¬ P i := by
  simp only [firstAt, decide_eq_true_eq] at a
  obtain ⟨le, upper, eq⟩ := a
  have f (i : ℕ) (l : lo ≤ i) (u : i ≤ y) : P i ↔ i = y := by
    have t := congrArg (fun z : ℕ => z.testBit (i-lo)) eq
    simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_two_pow, show lo + (i-lo) = i by omega,
      decide_eq_true (show i-lo < y-lo+1 by omega), Bool.true_and] at t
    rw [← mask (by omega : i ≤ 110251), t, decide_eq_true_eq]
    omega
  exact ⟨le, (f y le le_rfl).2 rfl, fun i l u h => u.ne ((f i l u.le).1 h)⟩

theorem tally [DecidablePred P] (lo y : ℕ) (h : firstAt lo y = true) :
    P y ∧ Nat.count P y = Nat.count P lo := by
  obtain ⟨le,hy,hn⟩ := seen lo y h
  refine ⟨hy, ?_⟩
  have zero : Nat.count (fun k => P (lo+k)) (y-lo) = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero]
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
    exact fun ⟨lt,p⟩ => hn _ (by omega) (by omega) p
  simpa only [Nat.add_sub_of_le le, zero, add_zero] using Nat.count_add P lo (y-lo)

theorem raise {x y n : ℕ} (hn : 0 < n) (h : y^n < x^(n+1)) :
    (y:ℝ) < (x:ℝ) ^ (1 + 1/(n:ℝ)) := by
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) hn.ne').mp
  rw [← Real.rpow_mul_natCast (by positivity),
    show (1 + 1/(n:ℝ)) * n = ((n+1:ℕ):ℝ) by push_cast; field_simp,
    Real.rpow_natCast]
  exact_mod_cast h

theorem validate [DecidablePred P] (ys : List ℕ) (n x : ℕ)
    (hn : 0 < n) (hx : P x) (hc : Nat.count P x = n-1)
    (check : chain n x ys = true) :
    ∀ k, n ≤ k → k < n + ys.length →
    (a (k+1) : ℝ) < (a k : ℝ) ^ (1 + 1 / (k : ℝ)) := by
  induction ys generalizing n x with
  | nil =>
    intro k hk hl
    rw [List.length_nil] at hl
    omega
  | cons y ys ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨next, lt⟩, tail⟩ := check
    obtain ⟨hy, hcy⟩ := tally (x+1) y next
    rw [Nat.count_succ, if_pos hx, hc, Nat.sub_add_cancel hn] at hcy
    intro k hk upper
    rw [List.length_cons] at upper
    rcases hk.eq_or_lt with e|e
    · subst k
      have valx : a n = x := by rw [a, ← hc, Nat.nth_count hx]
      have valy : a (n+1) = y := by rw [a, Nat.add_sub_cancel, ← hcy, Nat.nth_count hy]
      rw [valx, valy]
      exact raise hn lt
    · exact ih (n+1) y (by omega) hy (by omega) tail k e (by omega)


def rest : List ℕ :=
  [181, 241, 283, 337, 409, 421, 547, 577, 631, 691,
   709, 787, 811, 829, 919, 1021, 1039, 1051, 1153, 1171,
   1249, 1399, 1471, 1627, 1699, 1723, 1801, 1879, 2017, 2029,
   2053, 2089, 2143, 2521, 2647, 2719, 2731, 2767, 2887, 2917,
   3001, 3109, 3361, 3517, 3547, 3571, 3583, 3709, 3769, 3823,
   3853, 4201, 4219, 4231, 4243, 4261, 4273, 4327, 4339, 4363,
   4483, 4663, 4861, 4909, 4957, 5011, 5179, 5323, 5581, 5659,
   5701, 5791, 5869, 6079, 6091, 6121, 6133, 6163, 6247, 6277,
   6301, 6343, 6379, 6481, 6553, 6679, 6691, 6709, 6781, 6793,
   6949, 7069, 7177, 7219, 7297, 7321, 7489, 7507, 7549, 8059,
   8101, 8209, 8221, 8353, 8377, 8527, 8563, 8599, 8821, 8839,
   8941, 9049, 9283, 9403, 9421, 9511, 9679, 9931, 10069, 10141,
   10303, 10321, 10477, 10771, 10789, 10837, 10939, 10993, 11047, 11059,
   11149, 11161, 11383, 11689, 11887, 11959, 11971, 12241, 12253, 12391,
   12517, 12601, 12703, 12781, 12799, 13219, 13249, 13441, 13477, 13513,
   13567, 13669, 13711, 13789, 13831, 13921, 13999, 14071, 14197, 14293,
   14437, 14479, 14869, 14929, 15091, 15121, 15139, 15217, 15277, 15289,
   15319, 15349, 15391, 15451, 15541, 15559, 15619, 15739, 15991, 16339,
   16519, 17011, 17107, 17341, 17509, 17599, 17659, 17737, 17827, 17881,
   17911, 17929, 18049, 18133, 18181, 18493, 18661, 18691, 18859, 19249,
   19309, 19447, 19531, 19543, 19687, 19699, 19717, 19843, 19927, 19963,
   20011, 20287, 20359, 20431, 20533, 20707, 20887, 20929, 21001, 21169,
   21211, 21577, 21589, 21601, 21673, 21727, 21757, 21841, 21871, 22003,
   22381, 22501, 22531, 22669, 22699, 22741, 22861, 22963, 22993, 23029,
   23071, 23269, 23311, 23539, 23677, 23899, 24061, 24169, 24229, 24499,
   24517, 24799, 24907, 24943, 24979, 25087, 25153, 25219, 25357, 25657,
   25693, 25903, 26161, 26227, 26251, 26347, 26407, 26449, 26479, 26701,
   26839, 26881, 26893, 27397, 27529, 27541, 27883, 28087, 28099, 28201,
   28219, 28297, 28309, 28393, 28549, 28687, 29137, 29191, 29221, 29287,
   29389, 29401, 29443, 29473, 30187, 30259, 30529, 30661, 30763, 30829,
   30841, 30859, 30871, 31069, 31081, 31237, 31531, 31573, 31741, 31849,
   31873, 31963, 31981, 32089, 32173, 32203, 32401, 32413, 32611, 33013,
   33073, 33151, 33181, 33301, 33469, 33493, 33589, 33703, 33739, 33757,
   34147, 34273, 34303, 34327, 34351, 34429, 34501, 34693, 34729, 34747,
   34939, 35059, 35089, 35257, 35281, 35353, 35437, 35869, 35923, 35983,
   36073, 36097, 36151, 36241, 36343, 36373, 36457, 36541, 36643, 36739,
   36847, 36877, 37003, 37039, 37087, 37171, 37189, 37243, 37369, 37537,
   37579, 37633, 37861, 37879, 37897, 38167, 38593, 38629, 38713, 38737,
   38851, 38923, 39079, 39181, 39199, 39217, 39241, 39373, 39409, 39451,
   39511, 39541, 39709, 39769, 39829, 39847, 40153, 40519, 40627, 40699,
   40939, 41131, 41203, 41233, 41341, 41389, 41443, 41659, 41719, 41761,
   41959, 42061, 42073, 42169, 42283, 42349, 42499, 42667, 42709, 42727,
   42829, 42943, 42979, 43003, 43093, 43261, 43321, 43441, 43597, 43651,
   43933, 43951, 44101, 44179, 44371, 44623, 44701, 44809, 44917, 45181,
   45307, 45319, 45403, 45481, 45523, 45589, 45631, 45697, 45853, 45979,
   46051, 46171, 46219, 46261, 46327, 46489, 46549, 46591, 46819, 46867,
   47041, 47269, 47353, 47407, 47431, 47533, 47581, 47599, 47629, 47701,
   47797, 47809, 48109, 48121, 48271, 48397, 48463, 48799, 48847, 48859,
   49009, 49297, 49537, 49549, 49603, 49747, 49843, 49927, 50023, 50077,
   50101, 50263, 50311, 50503, 50839, 50857, 51061, 51229, 51439, 51637,
   51787, 51817, 51829, 51859, 52057, 52153, 52291, 52369, 52501, 52543,
   52711, 52747, 53077, 53161, 53269, 53299, 54001, 54049, 54091, 54277,
   54907, 54949, 55117, 55219, 55249, 55501, 55579, 55609, 55621, 55681,
   55987, 56113, 56197, 56239, 56359, 56383, 56443, 56479, 56509, 56533,
   56671, 56701, 56737, 56911, 56941, 57097, 57163, 57193, 57241, 57259,
   57373, 57457, 57493, 57679, 57793, 57829, 58099, 58369, 58393, 58417,
   58441, 58603, 59011, 59053, 59083, 59149, 59197, 59209, 59263, 59341,
   59359, 59377, 59407, 59971, 60091, 60139, 60343, 60373, 60637, 60649,
   60679, 60763, 60811, 60859, 60889, 60943, 61141, 61657, 61861, 62071,
   62119, 62191, 62539, 62581, 62617, 62743, 62791, 62851, 62929, 62971,
   63103, 63337, 63367, 63409, 63577, 63589, 63649, 63709, 63727, 63997,
   64081, 64489, 64567, 64591, 64783, 64891, 64927, 65053, 65089, 65101,
   65203, 65257, 65371, 65437, 65599, 65677, 65719, 65983, 66403, 66499,
   66643, 66739, 66841, 66853, 66949, 67033, 67129, 67261, 67399, 67411,
   67537, 67567, 67579, 67699, 67723, 67741, 67819, 67843, 67891, 68161,
   68389, 68491, 68521, 68659, 68881, 68917, 69001, 69019, 69109, 69247,
   69481, 69847, 69931, 70009, 70051, 70429, 70573, 70783, 70867, 70891,
   70969, 70981, 71059, 71119, 71317, 71389, 71419, 71443, 71527, 71899,
   72091, 72211, 72277, 72421, 72661, 72679, 72859, 73351, 73369, 73561,
   73597, 73699, 73849, 73867, 73897, 73951, 74149, 74167, 74209, 74551,
   74587, 74719, 74761, 75337, 75367, 75391, 75511, 75619, 75721, 76081,
   76147, 76333, 76369, 76471, 76819, 76837, 76873, 77191, 77269, 77359,
   77479, 77689, 77773, 77839, 78007, 78031, 78049, 78193, 78427, 78487,
   78583, 78697, 78877, 78919, 78979, 79231, 79309, 79357, 79549, 79579,
   79801, 79987, 80221, 80263, 80527, 80557, 80611, 80737, 80809, 80953,
   81031, 81163, 81223, 81283, 81517, 81619, 81637, 81727, 81919, 81943,
   82021, 82129, 82153, 82207, 82339, 82351, 82549, 82591, 82837, 82903,
   83233, 83257, 83389, 83407, 83449, 83653, 83833, 83911, 84181, 84211,
   84229, 84391, 84421, 84523, 84751, 84859, 84967, 85027, 85093, 85213,
   85303, 85429, 85819, 86017, 86161, 86341, 86371, 86389, 86413, 86467,
   86491, 86719, 86743, 86929, 86959, 87211, 87433, 87481, 87613, 87631,
   87991, 88069, 88327, 88513, 88843, 88873, 89041, 89293, 89371, 89449,
   89491, 89659, 89671, 89809, 89839, 89899, 90163, 90217, 90271, 90631,
   90793, 90823, 91009, 91129, 91141, 91183, 91423, 91621, 91771, 91813,
   92041, 92143, 92179, 92479, 92557, 92647, 92671, 92683, 92707, 92779,
   92791, 92821, 92941, 93103, 93169, 93229, 93241, 93901, 93913, 93997,
   94099, 94219, 94531, 94573, 94603, 94951, 95143, 95203, 95317, 95383,
   95419, 95539, 95737, 95773, 95791, 95803, 95881, 95947, 96043, 96157,
   96211, 96223, 96469, 96517, 96739, 96769, 96787, 96979, 97117, 97159,
   97177, 97231, 97387, 97501, 97561, 97777, 97849, 97861, 98047, 98377,
   98419, 98443, 98533, 98563, 98899, 98929, 98953, 99109, 99139, 99181,
   99223, 99241, 99487, 99679, 99961, 100333, 100393, 100459, 100483, 100501,
   100537, 100549, 100801, 100999, 101149, 101173, 101323, 101419, 101467, 101503,
   101653, 101797, 101929, 101977, 102061, 102139, 102181, 102241, 102397, 102451,
   102523, 103069, 103399, 103801, 103903, 103969, 103981, 104287, 104383, 104527,
   104551, 104683, 104779, 104869, 105097, 105229, 105253, 105379, 105517, 105673,
   105691, 105751, 105943, 106321, 106417, 106441, 106627, 107089, 107827, 107857,
   107941, 107971, 108013, 108079, 108193, 108223, 108751, 108907, 108949, 108991,
   109063, 109111, 109159, 109201, 109303, 109321, 109423, 109441, 109471, 109507,
   109609, 109663, 109741, 109819, 109831, 109849, 109873, 109903, 110119, 110251]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem checked :
    firstAt 0 139 = true ∧ chain 1 139 rest = true ∧ rest.length = 1000 := by
  decide +kernel

end GapI

open GapI

theorem OMA.solution : OMA.R_oeis_a031928_R2.H1 := by
  classical
  intro n hn upper
  obtain ⟨h0, h1, len⟩ := checked
  obtain ⟨hp, hc⟩ := tally 0 139 h0
  rw [Nat.count_zero] at hc
  exact validate rest 1 139 (by decide) hp hc h1 n hn (by omega)
