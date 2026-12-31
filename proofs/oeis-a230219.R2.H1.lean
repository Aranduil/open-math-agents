import OMAReductions.R_oeis_a230219_R2
import Mathlib

/-!
Bit i stands for the odd number 2i+1. A sieve marks the forbidden
progressions for 2i+1 and 6i+11. A shift by three also tests 2i+7.
A first set of shifts produces pair sums and a second one adds the
third prime. Every shift is guarded by its own primality tests.

The geometric masks use the same method as my proof of
OeisA262403.conjecture_4.R2.H1.
-/

namespace TripleI

open OMA.S_oeis_a230219

def quickRep (p m : ℕ) : ℕ := ((1 <<< (p*m))-1) / ((1 <<< p)-1)
def testMask (N : ℕ) : ℕ → ℕ
  | 0 => 3
  | p+1 =>
    let u := testMask N p
    if u.testBit (p+1) then u else
      u ||| (quickRep (p+1) (N/(p+1)+1) <<< (2*(p+1)))


def N : ℕ := 4194312

def small := testMask 5020 71

def build (start : ℕ → ℕ) (seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | p+1 =>
    let u := build start seed p
    if small.testBit (p+1) then u else
      u ||| (quickRep (p+1) (N/(p+1)+1) <<< start (p+1))

def start1 (p : ℕ) := if p ≤ 2 then N+1 else (3*p-1)/2
def start3 (p : ℕ) :=
  if p ≤ 3 then N+1 else if p%6 = 1 then (5*p-11)/6 else (7*p-11)/6
def bad := build start1 1 2897
def bad3 := build start3 0 5017
def width := (1 <<< (N+1)) - 1
def invMask (x : ℕ) := width &&& (width ^^^ x)
def primeMask := invMask bad
def legal := invMask (bad ||| (bad >>> 3) ||| bad3)

def picks : List ℕ :=
  [2, 3, 5, 6, 8, 15, 20, 23, 26, 30,
   36, 41, 50, 51, 65, 75, 78, 83, 96, 111,
   125, 131, 135, 138, 153, 155, 173, 183, 216, 281,
   285, 296, 300, 306, 320, 323, 338, 366, 411, 428,
   488, 548, 558, 608, 611, 615, 645, 650, 680, 713,
   723, 740, 741, 771, 810, 846, 870, 930, 950, 986,
   996, 1031, 1041, 1118, 1143, 1185, 1196, 1220, 1338, 1343,
   1346, 1356, 1448, 1541, 1581, 1590, 1626, 1653, 1730, 1763,
   1766, 1770, 1808, 1898, 1923, 1961, 2000, 2010, 2025, 2036,
   2105, 2220, 2280, 2295, 2298, 2361, 2393, 2396, 2435, 2451,
   2493, 2501, 2553, 2696, 2703, 2715, 2718, 2735, 2820, 2910,
   3018, 3023, 3131, 3158, 3281, 3351, 3411, 3485, 3488, 3495,
   3551, 3593, 3606, 3788, 3821, 3858, 3908, 3933, 3936, 3963,
   4040, 4058, 4181, 4230, 4320, 4331, 4373, 4415, 4430, 4443,
   4461, 4500, 4590, 4601, 4668, 4695, 4716, 4733, 4766, 4866,
   5081, 5133, 5168, 5228, 5451, 5493, 5556, 5585, 5636, 5655,
   5718, 5741, 5748, 5888, 5916, 5990, 6021, 6078, 6098, 6225,
   6273, 6306, 6326, 6476, 6518, 6551, 6560, 6585, 6705, 6725,
   6806, 6840, 6845, 6861, 6936, 6953, 7071, 7076, 7121, 7275,
   7313, 7358, 7365, 7373, 7376, 7461, 7593, 7596, 7635, 7800,
   7863, 7866, 7883, 7895, 7901, 7908, 7950, 8028, 8031, 8045,
   8048, 8111, 8133, 8240, 8346, 8370, 8490, 8493, 8510, 8520,
   8546, 8660, 8741, 8786, 8853, 8951, 8961, 8990, 9060, 9071,
   9371, 9393, 9456, 9540, 9633, 9690, 9710, 9728, 9738, 9750,
   9840, 9906, 9956, 9995, 10011, 10088, 10170, 10271, 10436, 10508,
   10550, 10610, 10638, 10740, 10761, 10778, 10883, 10995, 11061, 11073,
   11076, 11135, 11195, 11223, 11283, 11360, 11426, 11450, 11468, 11811,
   11831, 11873, 11955, 12011, 12035, 12186, 12263, 12335, 12420, 12458,
   12591, 12728, 12791, 12816, 12956, 12998, 13056, 13088, 13130, 13196,
   13208, 13215, 13313, 13340, 13355, 13361, 13473, 13505, 13638, 13715,
   13866, 13868, 13901, 13908, 13980, 14141, 14246, 14295, 14460, 14510,
   14583, 14666, 14831, 14936, 15045, 15066, 15098, 15156, 15426, 15465,
   15485, 15506, 15591, 15615, 15660, 15693, 15755, 15783, 15800, 15861,
   16001, 16028, 16091, 16248, 16353, 16416, 16466, 16556, 16673, 16743,
   16806, 16820, 16925, 16980, 17016, 17180, 17268, 17333, 17421, 17438,
   17526, 17555, 17576, 17625, 17768, 17795, 17835, 17981, 18005, 18030,
   18065, 18146, 18153, 18156, 18318, 18338, 18380, 18461, 18486, 18608,
   18681, 18720, 18780, 18828, 18993, 19361, 19416, 19476, 19553, 19658,
   20175, 20243, 20246, 20411, 20463, 20508, 20753, 20798, 20943, 21006,
   21041, 21090, 21201, 21348, 21468, 21698, 21803, 21876, 21891, 22010,
   22100, 22191, 22245, 22443, 22476, 22503, 22595, 22745, 22878, 22931,
   22976, 23010, 23073, 23225, 23283, 23316, 23525, 23543, 23651, 23690,
   23753, 23763, 23781, 23855, 23918, 23966, 24078, 24093, 24240, 24263,
   24380, 24473, 24831, 24900, 24960, 25061, 25205, 25248, 25271, 25293,
   25296, 25461, 25703, 25706, 25796, 25836, 25898, 25985, 26010, 26060,
   26088, 26333, 26363, 26403, 26441, 26483, 26616, 26795, 26805, 26811,
   26816, 26846, 26888, 26993, 27221, 27246, 27308, 27383, 27525, 27551,
   27600, 27770, 27833, 27845, 27903, 27921, 27960, 28043, 28218, 28233,
   28236, 28386, 28461, 28491, 28520, 28691, 28923, 29021, 29283, 29286,
   29346, 29450, 29468, 29538, 29556, 29693, 29696, 29723, 29780, 29895]

def shifted (src offset : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => if legal.testBit p then
      (src <<< (p+offset)) ||| shifted src offset ps
    else shifted src offset ps

def both := shifted legal 1 picks &&& (primeMask >>> 4)
def cover := shifted both 0 (picks.take 325)
def need := ((1 <<< 4194298) - 1) <<< 7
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

theorem primeSmall (p : ℕ) (hp : p.Prime) (hl : p ≤ 5020) : small.testBit p ≠ true := by
  rw [small, sievePartial _ _ (by decide), ne_eq, sieveSpec _ _ _ hl]
  rintro (lt|⟨d,_,hd,le,dv⟩)
  · exact lt.not_ge hp.two_le
  · exact Nat.not_prime_of_dvd_of_lt dv hd.two_le (by have := hd.two_le; omega) hp

theorem mark (a : ℕ → ℕ) (seed k i : ℕ) (hi : i ≤ N) (hk : k ≤ 5020)
    (p : ℕ) (pp : p.Prime) (pk : p ≤ k) (lo : a p ≤ i) (dv : p ∣ i - a p) :
    (build a seed k).testBit i = true := by
  induction k with
  | zero => have := pp.two_le; omega
  | succ k ih =>
    simp only [build]
    by_cases e : p = k+1
    · subst p
      rw [if_neg (primeSmall _ pp hk), Nat.testBit_or, Bool.or_eq_true]
      right
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, repBits _ _ _ pp.pos]
      refine ⟨lo, dv, ?_⟩
      apply lt_of_le_of_lt ((Nat.sub_le _ _).trans hi)
      rw [mul_comm, ← Nat.div_lt_iff_lt_mul pp.pos]
      omega
    · have h := ih (by omega) (by omega)
      split
      · exact h
      · rw [Nat.testBit_or, h, Bool.true_or]

theorem seedBit (a : ℕ → ℕ) (k : ℕ) : (build a 1 k).testBit 0 = true := by
  induction k with
  | zero => rw [build]; decide
  | succ k ih =>
    simp only [build]
    split
    · exact ih
    · rw [Nat.testBit_or, ih, Bool.true_or]

theorem inv {x i : ℕ} (h : (invMask x).testBit i = true) : x.testBit i ≠ true := by
  rw [invMask, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at h
  intro e
  simp [h.1, e] at h

theorem prime1 {i : ℕ} (hi : i ≤ N) (ok : bad.testBit i ≠ true) : (2*i+1).Prime := by
  have nz : i ≠ 0 := by
    rintro rfl
    exact ok (seedBit _ _)
  by_contra np
  let p := (2*i+1).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have dp : p ∣ 2*i+1 := Nat.minFac_dvd _
  have sq : p^2 ≤ 2*i+1 := Nat.minFac_sq_le_self (by omega) np
  have gt : 2 < p := by
    have : p ≠ 2 := by rintro h; rw [h] at dp; omega
    have := hp.two_le
    omega
  have bound : p ≤ 2897 := by unfold N at hi; nlinarith
  have first : 2*start1 p+1 = 3*p := by
    have po := hp.eq_two_or_odd.resolve_left (by omega)
    unfold start1
    rw [if_neg (by omega)]
    omega
  have le : start1 p ≤ i := by nlinarith
  apply ok
  apply mark _ _ _ _ hi (by decide) p hp bound le
  have d : p ∣ 2*(i-start1 p) := by
    rw [show 2*(i-start1 p) = (2*i+1) - 3*p by omega]
    exact Nat.dvd_sub dp (dvd_mul_left _ _)
  exact (hp.dvd_mul.mp d).resolve_left fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega

theorem prime3 {i : ℕ} (hi : i ≤ N) (ok : bad3.testBit i ≠ true) : (6*i+11).Prime := by
  by_contra np
  let p := (6*i+11).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have dp : p ∣ 6*i+11 := Nat.minFac_dvd _
  have sq : p^2 ≤ 6*i+11 := Nat.minFac_sq_le_self (by omega) np
  have gt : 3 < p := by
    have := hp.two_le
    have h2 : p ≠ 2 := by intro h; rw [h] at dp; omega
    have h3 : p ≠ 3 := by intro h; rw [h] at dp; omega
    omega
  have bound : p ≤ 5017 := by unfold N at hi; nlinarith
  have nd : ¬ 3 ∣ p := fun h => Nat.not_prime_of_dvd_of_lt h (by decide) gt hp
  have po := hp.eq_two_or_odd.resolve_left (by omega)
  have top : 7*p ≤ 6*i+11 := by
    by_cases h : p < 7
    · have h5 : p = 5 := by omega
      rw [h5] at sq dp ⊢
      norm_num at sq
      omega
    · nlinarith
  have residues : p%6 = 1 ∨ p%6 = 5 := by
    have h2 : (p%6)%2 = 1 := by rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)]; exact po
    have h3 : (p%6)%3 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)]
      exact fun h => nd (Nat.dvd_of_mod_eq_zero h)
    have h6 := Nat.mod_lt p (by decide : 0 < 6)
    interval_cases p%6 <;> omega
  have fst : 6*start3 p+11 = 5*p ∨ 6*start3 p+11 = 7*p := by
    unfold start3
    rw [if_neg (by omega)]
    rcases residues with h | h
    · rw [if_pos h]; left; omega
    · rw [if_neg (by omega)]; right; omega
  have le : start3 p ≤ i := by omega
  apply ok
  apply mark _ _ _ _ hi (by decide) p hp bound le
  have d : p ∣ 6*(i-start3 p) := by
    rw [show 6*(i-start3 p) = (6*i+11) - (6*start3 p+11) by omega]
    apply Nat.dvd_sub dp
    rcases fst with e | e <;> rw [e] <;> exact dvd_mul_left _ _
  apply (hp.dvd_mul.mp d).resolve_left
  intro h
  have h' : p ∣ 2*3 := h
  rcases hp.dvd_mul.mp h' with h2|h3
  · have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h3; omega

theorem shiftSpec (src off : ℕ) (ps : List ℕ) (n : ℕ)
    (h : (shifted src off ps).testBit n = true) :
    ∃ p i : ℕ, legal.testBit p = true ∧ src.testBit i = true ∧ n = p+off+i := by
  induction ps with
  | nil => simp [shifted] at h
  | cons p ps ih =>
    rw [shifted] at h
    split at h
    · rename_i hp
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq] at h
      rcases h with ⟨le,e⟩ | h
      · exact ⟨p,_,hp,e,by omega⟩
      · exact ih h
    · exact ih h

theorem good {i : ℕ} (hi : i ≤ 4194304) (h : legal.testBit i = true) :
    InA230217 (2*i+1) := by
  have v : (bad ||| (bad >>> 3) ||| bad3).testBit i ≠ true := inv h
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight, ne_eq, not_or] at v
  refine ⟨prime1 (by unfold N; omega) v.1.1, ?_, ?_⟩
  · rw [show 2*i+1+6 = 2*(3+i)+1 by omega]
    exact prime1 (by unfold N; omega) v.1.2
  · rw [show 3*(2*i+1)+8 = 6*i+11 by omega]
    exact prime3 (by unfold N; omega) v.2

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
theorem complete : cover &&& need = need := by decide +kernel

theorem onesBit (m i : ℕ) : ((1 <<< m) - 1 : ℕ).testBit i = decide (i < m) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

theorem contains {n : ℕ} (hl : 6 < n) (hh : n ≤ 4194304) : cover.testBit n = true := by
  have t : need.testBit n = true := by
    rw [need, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      onesBit, decide_eq_true_eq]
    omega
  have h := congrArg (fun x : ℕ => x.testBit n) complete
  change (cover &&& need).testBit n = need.testBit n at h
  rw [Nat.testBit_and, t, Bool.and_true] at h
  exact h

end TripleI

open TripleI

theorem OMA.solution : OMA.R_oeis_a230219_R2.H1 := by
  intro n hl hh
  obtain ⟨r,j,hr,hj,er⟩ := shiftSpec both 0 (picks.take 325) n (contains hl hh)
  rw [both, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at hj
  obtain ⟨p,q,hp,hq,ep⟩ := shiftSpec legal 1 picks j hj.1
  have ap := good (by omega) hp
  have aq := good (by omega) hq
  have ar := good (by omega) hr
  have hP : (2*(4+j)+1).Prime := prime1 (by unfold N; omega) (inv hj.2)
  rcases le_total p q with le | le
  · refine ⟨2*p+1, 2*q+1, 2*r+1, by omega, ap, aq, ar, ?_, by omega⟩
    rwa [show 2*p+1+(2*q+1)+9 = 2*(4+j)+1 by omega]
  · refine ⟨2*q+1, 2*p+1, 2*r+1, by omega, aq, ap, ar, ?_, by omega⟩
    rwa [show 2*q+1+(2*p+1)+9 = 2*(4+j)+1 by omega]
