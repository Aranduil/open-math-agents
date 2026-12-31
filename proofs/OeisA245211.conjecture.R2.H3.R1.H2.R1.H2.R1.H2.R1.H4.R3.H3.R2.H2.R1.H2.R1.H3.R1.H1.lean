import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H3_R1
import Mathlib
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Squarefree fixed points with three non-doubling steps, 201, 203, 213, 217, 219, 237, 245, 247, 249, 253, 261, 267, 275, 279, 285, 287, 291 prime factors

If the prime cycle has at most three multipliers other than one, one of four disjoint blocks of
27 positions is all unit steps, which forces minus one modulo 3, 5, 11, 13, 19, 29. The kernel
checks the table of (unused product, residues) states after the first multiplier other than one;
after the second, a short run of unit steps must die before a last step by the whole remaining
product could return to minus one. Prime factors of `2^r + 1` (with multiplicity):

* 201: 3, 3, 2011, 9649, 6324667, 7327657, 6713103182899, 59151549118532676874448563
* 203: 3, 43, 59, 3033169, 596834617, 3692022713, 252715814615565962418688965855731
* 213: 3, 3, 5113, 17467, 102241, 56409643, 13952598148481, 203525545766301306933226271929
* 217: 3, 43, 16233337, 715827883, 140508608590164280225934233098866842745808905947
* 219: 3, 3, 1753, 9070197542196643, 1795918038741070627, 3278244690156222434135906137
* 237: 3, 3, 647011, 13664473, 201487636602438195784363, 13775694692898492184744709216599873
* 245: 3, 11, 43, 281, 491, 86171, 4363953127297, 15162868758218274451, 50647282035796125885000330641
* 247: 3, 2731, 174763, 207481, 10049443, 355011619, 213379941663827592701819558102368170760508803
* 249: 3, 3, 499, 1163, 2657, 155377, 13455809771, 9202419446683, 3388098290567587377052016525627948593
* 253: 3, 683, 4049, 85009, 2796203, 31797547, 81776791273, 2822551529460330847604262086149015242689
* 261: 3, 3, 3, 19, 59, 523, 3033169, 6929826139, 96076791871613611, 3453412901832690553, 33563856450515702761
* 267: 3, 3, 179, 3739, 4273, 62020897, 18584774046020617, 7993364465170792998716337691033251350895453313
* 275: 3, 11, 11, 251, 683, 2971, 4051, 48912491, 1657154808755021818820630633083400618861135574408955395309601
* 279: 3, 3, 3, 19, 26227, 529510939, 715827883, 2903110321, 119232435043, 85384915399027, 6444365376140611199022187
* 285: 3, 3, 11, 331, 571, 2281, 174763, 1101811, 160465489, 3011347479614249131, 15653990705896313547269237220041169361
* 287: 3, 43, 83, 1723, 8831418697, 84413238703660609, 4336790831080504259, 4169136946773000713270790657459827
* 291: 3, 3, 971, 1553, 25609, 31817, 5636963037465601, 581546606903256979, 1100876018364883721, 99695503427255026561
-/

namespace BlockK3A

open Finset Function
open OMA.R_OeisA245211_conjecture_R2
  (baseProduct_lt large_prime squarefree_fixed_point_product)

-- Cycle extraction follows the length-independent argument of reduction
-- OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R2.
section FiniteProducts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- No nonempty proper subset can be closed under a prime-divisibility map:
its integer product quotient is already too large. -/
private theorem closed_subset_is_all (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Injective p)
    (hbalance : (∏ i, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    (f : ι → ι) (hf : ∀ i, p i ∣ 2 * p (f i) + 1)
    (S : Finset ι) (hS : S.Nonempty) (hclosed : ∀ i ∈ S, f i ∈ S) :
    S = univ := by
  have hdiv : (∏ i ∈ S, p i) ∣ ∏ i ∈ S, (2 * p i + 1) := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i _ j _ hij
      apply Nat.coprime_iff_isRelPrime.mp
      exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hij (hi h))
    · intro i him
      exact (hf i).trans (dvd_prod_of_mem _ (hclosed i him))
  obtain ⟨k, hk⟩ := hdiv
  have hSpos : 0 < ∏ i ∈ S, p i := prod_pos fun i _ => (hp i).pos
  have hkmin : 2 ^ S.card + 1 ≤ k := by
    have hstrict := baseProduct_lt p S hS hp
    rw [hk, mul_comm (∏ i ∈ S, p i) k] at hstrict
    exact Nat.succ_le_of_lt ((Nat.mul_lt_mul_right hSpos).mp hstrict)

  let T : Finset ι := univ \ S
  have hdisj : Disjoint T S := disjoint_sdiff_self_left
  have hcover : T ∪ S = univ := sdiff_union_of_subset (subset_univ S)
  have hcard : Fintype.card ι = T.card + S.card := by
    rw [← card_union_of_disjoint hdisj, hcover, card_univ]
  have hremaining : k * (∏ i ∈ T, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i ∈ T, p i := by
    have htotal := hbalance
    rw [← hcover, prod_union hdisj, prod_union hdisj, hk] at htotal
    apply Nat.eq_of_mul_eq_mul_right hSpos
    nlinarith only [htotal]
  by_contra hproper
  have hT : T.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro hempty
    apply hproper
    simpa only [hempty, empty_union] using hcover
  have hTpos : 0 < ∏ i ∈ T, p i := prod_pos fun i _ => (hp i).pos
  have hTbound : 2 ^ T.card * (∏ i ∈ T, p i) ≤
      ∏ i ∈ T, (2 * p i + 1) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_le_prod' fun _ _ => Nat.le_succ _
  have hineq := Nat.mul_le_mul hkmin hTbound
  rw [hremaining, hcard, pow_add, ← mul_assoc] at hineq
  have hcancel : (2 ^ S.card + 1) * 2 ^ T.card ≤
      2 ^ T.card * 2 ^ S.card + 1 := le_of_mul_le_mul_right hineq hTpos
  have htwo : 2 ≤ 2 ^ T.card := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (card_pos.mpr hT)
  rw [add_mul, one_mul, mul_comm (2 ^ S.card)] at hcancel
  omega

/-- A finite function with no nonempty proper closed subset has an enumeration
in which it is exactly cyclic successor. -/
private theorem enumerate_cycle [Nonempty ι] (f : ι → ι)
    (hfull : ∀ S : Finset ι, S.Nonempty →
      (∀ i ∈ S, f i ∈ S) → S = univ) :
    Bijective f ∧ ∃ e : Fin (Fintype.card ι) ≃ ι,
      ∀ i, e ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) = f (e i) := by
  have hsurj : Surjective f := by
    have himage : univ.image f = univ := by
      apply hfull _ (univ_nonempty.image f)
      intro i _
      exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
    intro y
    have hy : y ∈ univ.image f := by rw [himage]; exact mem_univ y
    obtain ⟨x, _, hxy⟩ := mem_image.mp hy
    exact ⟨x, hxy⟩
  have hinj : Injective f := Finite.injective_iff_surjective.mpr hsurj
  classical
  let x : ι := Classical.choice inferInstance
  let period : ℕ := minimalPeriod f x
  have hperiodpos : 0 < period :=
    minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts x)
  let orbit : Finset ι := (range period).image (fun j => f^[j] x)
  have horbit : orbit = univ := by
    apply hfull
    · exact ⟨x, mem_image.mpr ⟨0, mem_range.mpr hperiodpos, rfl⟩⟩
    · intro y hy
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨(j + 1) % period,
        mem_range.mpr (Nat.mod_lt _ hperiodpos), ?_⟩
      dsimp only [period]
      rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']
  have horbitcard : orbit.card = period := by
    dsimp only [orbit]
    rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (mem_range.mp hi) (mem_range.mp hj)).mp hij
  have hperiod : minimalPeriod f x = Fintype.card ι := by
    rw [horbit, card_univ] at horbitcard
    exact horbitcard.symm
  let enumerate : Fin (Fintype.card ι) → ι := fun i => f^[i.val] x
  have heinj : Injective enumerate := by
    intro i j hij
    apply Fin.ext
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (by rw [hperiod]; exact i.isLt)
      (by rw [hperiod]; exact j.isLt)).mp hij
  have hesurj : Surjective enumerate := by
    intro y
    have hy : y ∈ orbit := by rw [horbit]; exact mem_univ y
    obtain ⟨j, hj, hjy⟩ := mem_image.mp hy
    refine ⟨⟨j, ?_⟩, hjy⟩
    have hjlt : j < minimalPeriod f x := mem_range.mp hj
    rwa [hperiod] at hjlt
  refine ⟨⟨hinj, hsurj⟩, Equiv.ofBijective enumerate ⟨heinj, hesurj⟩, ?_⟩
  intro i
  change f^[((i.val + 1) % Fintype.card ι)] x = f (f^[i.val] x)
  have hindex : (i.val + 1) % Fintype.card ι =
      (i.val + 1) % minimalPeriod f x :=
    congrArg (fun k : ℕ => (i.val + 1) % k) hperiod.symm
  rw [hindex, iterate_mod_minimalPeriod_eq, iterate_succ_apply']

private theorem prime_product_cycle [Nonempty ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Injective p)
    (hsize : 2 ≤ Fintype.card ι)
    (hbalance : (∏ i, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i, p i) :
    ∃ P d : Fin (Fintype.card ι) → ℕ,
      (∀ i, (P i).Prime ∧ 2 ^ (Fintype.card ι - 1) < P i) ∧
      (∀ i, 2 * P ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) + 1 = d i * P i) ∧
      (∏ i, d i) = 2 ^ Fintype.card ι + 1 := by
  classical
  have hfactor (i : ι) : ∃ j, p i ∣ 2 * p j + 1 := by
    have hdiv : p i ∣ ∏ j, (2 * p j + 1) := by
      rw [hbalance]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem p (mem_univ i)) _
    obtain ⟨j, _, hj⟩ := ((hp i).prime.dvd_finsetProd_iff
      (fun j => 2 * p j + 1)).mp hdiv
    exact ⟨j, hj⟩
  choose f hf using hfactor
  obtain ⟨hbij, e, he⟩ := enumerate_cycle f
    (closed_subset_is_all p hp hi hbalance f hf)
  choose coefficient hc using hf
  have hcoeff : (∏ i, coefficient i) = 2 ^ Fintype.card ι + 1 := by
    apply Nat.eq_of_mul_eq_mul_left
      (show 0 < ∏ i, p i from prod_pos fun i _ => (hp i).pos)
    calc
      (∏ i, p i) * (∏ i, coefficient i) = ∏ i, (2 * p (f i) + 1) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ => (hc i).symm
      _ = ∏ i, (2 * p i + 1) :=
        Fintype.prod_equiv (Equiv.ofBijective f hbij) _ _ (fun _ => rfl)
      _ = (∏ i, p i) * (2 ^ Fintype.card ι + 1) := by rw [hbalance]; ring
  refine ⟨fun i => p (e i), fun i => coefficient (e i), ?_, ?_, ?_⟩
  · intro i
    exact ⟨hp _, large_prime p hp hsize hbalance _⟩
  · intro i
    change 2 * p (e ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩))) + 1 = coefficient (e i) * p (e i)
    rw [he i, hc (e i), mul_comm]
  · calc
      (∏ i, coefficient (e i)) = ∏ i, coefficient i :=
        Fintype.prod_equiv e _ _ (fun _ => rfl)
      _ = 2 ^ Fintype.card ι + 1 := hcoeff

end FiniteProducts

/-- Every squarefree fixed point with at least three distinct prime factors
produces one complete cycle of large primes with the prescribed multiplier
product.  The recurrence has a unique next residue modulo every odd modulus. -/
theorem squarefree_cycle {n r : ℕ} (hs : Squarefree n)
    (ha : OeisA245211.a n = n) (hr : n.primeFactors.card = r) (hr3 : 3 ≤ r) :
    ∃ p d : Fin r → ℕ,
      (∀ i, (p i).Prime ∧ 2 ^ (r - 1) < p i) ∧
      (∀ i, 2 * p ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) + 1 = d i * p i) ∧
      (∏ i, d i) = 2 ^ r + 1 := by
  classical
  let S := n.primeFactors
  have hcard : Fintype.card S = r := by simpa [S] using hr
  have hnonempty : S.Nonempty := card_pos.mp (by dsimp [S]; omega)
  let inst : Nonempty S := hnonempty.to_subtype
  have hbalance : (∏ i : S, (2 * (i : ℕ) + 1)) =
      (2 ^ Fintype.card S + 1) * ∏ i : S, (i : ℕ) := by
    calc
      (∏ i : S, (2 * (i : ℕ) + 1)) = ∏ p ∈ S, (2 * p + 1) :=
        prod_coe_sort S (fun p => 2 * p + 1)
      _ = (2 ^ S.card + 1) * ∏ p ∈ S, p := squarefree_fixed_point_product hs ha
      _ = (2 ^ Fintype.card S + 1) * ∏ i : S, (i : ℕ) := by
        rw [Fintype.card_coe]
        exact congrArg (fun v : ℕ => (2 ^ S.card + 1) * v)
          (prod_coe_sort S (fun p => p)).symm
  have hcycle := prime_product_cycle (fun i : S => (i : ℕ))
    (fun i => Nat.prime_of_mem_primeFactors i.property) Subtype.val_injective
    (by omega) hbalance
  cases hcard
  exact hcycle

/-- A fixed point forces a nonzero cyclic walk modulo each of the five primes. -/
def MultiplierTest (r : ℕ) [NeZero r] : Prop :=
  ∀ d : Fin r → ℕ, (∏ i, d i) = 2 ^ r + 1 →
    (∀ q ∈ ({3, 5, 11, 13, 19, 29} : Finset ℕ), ∃ x : Fin r → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i + 1) + 1 = (d i : ZMod q) * x i)) → False

private theorem fixed_point_impossible {n r : ℕ} [NeZero r] (hr : 6 ≤ r)
    (test : MultiplierTest r) (hs : Squarefree n) (hcard : n.primeFactors.card = r) :
    OeisA245211.a n ≠ n := by
  intro ha
  obtain ⟨p, d, hp, hrec, hd⟩ := squarefree_cycle hs ha hcard (by omega)
  apply test d hd
  intro q hq
  have casesQ : q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 13 ∨ q = 19 ∨ q = 29 := by
    simpa only [mem_insert, mem_singleton] using hq
  have primeQ : q.Prime := by
    rcases casesQ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have boundQ : q < 2 ^ (r-1) := by
    calc
      q < 2 ^ 5 := by rcases casesQ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      _ ≤ 2 ^ (r-1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨fun i => (p i : ZMod q), ?_, ?_⟩
  · intro i h
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp h
    have heq := (Nat.prime_dvd_prime_iff_eq primeQ (hp i).1).mp hdiv
    exact (boundQ.trans (hp i).2).ne heq
  · intro i
    have he := congrArg (Nat.cast : ℕ → ZMod q) (hrec i)
    push_cast at he
    have idx : i + 1 = ⟨(i.val + 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩ := by
      apply Fin.ext
      change (i.val + (1 % r)) % r = (i.val + 1) % r
      rw [Nat.mod_eq_of_lt (by omega : 1 < r)]
    simpa only [idx] using he

end BlockK3A
namespace BlockK3A

private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_comm 2 n, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [Nat.bit_true, if_true]
      rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
      rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

private def checkAll : List Certificate → List ℕ → Bool
  | [], _ => true
  | c :: cs, verified => check c verified && checkAll cs (c.prime :: verified)

private theorem checkAll_sound (cs : List Certificate) (verified : List ℕ)
    (hv : ∀ p ∈ verified, Nat.Prime p) (h : checkAll cs verified = true) :
    ∀ p ∈ cs.map Certificate.prime, Nat.Prime p := by
  induction cs generalizing verified with
  | nil => simp
  | cons c cs ih =>
    change (check c verified && checkAll cs (c.prime :: verified)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    have hp := check_sound hv hc
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hp
    · refine ih (c.prime :: verified) (fun r hr => ?_) hs p hmem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hv r hr

private def certificates : List Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨281, 3, [2, 2, 2, 5, 7]⟩,
  ⟨331, 3, [2, 3, 5, 11]⟩,
  ⟨491, 2, [2, 5, 7, 7]⟩,
  ⟨499, 7, [2, 3, 83]⟩,
  ⟨523, 2, [2, 3, 3, 29]⟩,
  ⟨571, 3, [2, 3, 5, 19]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨971, 6, [2, 5, 97]⟩,
  ⟨1163, 5, [2, 7, 83]⟩,
  ⟨1553, 3, [2, 2, 2, 2, 97]⟩,
  ⟨1723, 3, [2, 3, 7, 41]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨1753, 7, [2, 2, 2, 3, 73]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨2011, 3, [2, 3, 5, 67]⟩,
  ⟨2281, 7, [2, 2, 2, 3, 5, 19]⟩,
  ⟨2657, 3, [2, 2, 2, 2, 2, 83]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨2731, 3, [2, 3, 5, 7, 13]⟩,
  ⟨2971, 10, [2, 3, 3, 3, 5, 11]⟩,
  ⟨3739, 7, [2, 3, 7, 89]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨4049, 3, [2, 2, 2, 2, 11, 23]⟩,
  ⟨4051, 10, [2, 3, 3, 3, 3, 5, 5]⟩,
  ⟨4273, 5, [2, 2, 2, 2, 3, 89]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨5113, 19, [2, 2, 2, 3, 3, 71]⟩,
  ⟨9649, 7, [2, 2, 2, 2, 3, 3, 67]⟩,
  ⟨17467, 3, [2, 3, 41, 71]⟩,
  ⟨25609, 7, [2, 2, 2, 3, 11, 97]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨26227, 3, [2, 3, 3, 31, 47]⟩,
  ⟨31817, 3, [2, 2, 2, 41, 97]⟩,
  ⟨85009, 13, [2, 2, 2, 2, 3, 7, 11, 23]⟩,
  ⟨1231, 3, [2, 3, 5, 41]⟩,
  ⟨86171, 7, [2, 5, 7, 1231]⟩,
  ⟨102241, 11, [2, 2, 2, 2, 2, 3, 3, 5, 71]⟩,
  ⟨155377, 5, [2, 2, 2, 2, 3, 3, 13, 83]⟩,
  ⟨174763, 17, [2, 3, 3, 7, 19, 73]⟩,
  ⟨207481, 31, [2, 2, 2, 3, 5, 7, 13, 19]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨647011, 7, [2, 3, 3, 5, 7, 13, 79]⟩,
  ⟨1933, 5, [2, 2, 3, 7, 23]⟩,
  ⟨1101811, 3, [2, 3, 5, 19, 1933]⟩,
  ⟨2796203, 5, [2, 23, 89, 683]⟩,
  ⟨2179, 7, [2, 3, 3, 11, 11]⟩,
  ⟨3033169, 7, [2, 2, 2, 2, 3, 29, 2179]⟩,
  ⟨15733, 6, [2, 2, 3, 3, 19, 23]⟩,
  ⟨6324667, 12, [2, 3, 67, 15733]⟩,
  ⟨7327657, 19, [2, 2, 2, 3, 3, 7, 7, 31, 67]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨6781, 2, [2, 2, 3, 5, 113]⟩,
  ⟨10049443, 3, [2, 3, 13, 19, 6781]⟩,
  ⟨1201, 11, [2, 2, 2, 2, 3, 5, 5]⟩,
  ⟨7207, 3, [2, 3, 1201]⟩,
  ⟨13664473, 5, [2, 2, 2, 3, 79, 7207]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨1039, 3, [2, 3, 173]⟩,
  ⟨16233337, 5, [2, 2, 2, 3, 3, 7, 31, 1039]⟩,
  ⟨349, 2, [2, 2, 3, 29]⟩,
  ⟨3491, 2, [2, 5, 349]⟩,
  ⟨20947, 3, [2, 3, 3491]⟩,
  ⟨31797547, 3, [2, 3, 11, 23, 20947]⟩,
  ⟨19333, 2, [2, 2, 3, 3, 3, 179]⟩,
  ⟨48912491, 10, [2, 5, 11, 23, 19333]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨613, 2, [2, 2, 3, 3, 17]⟩,
  ⟨14713, 5, [2, 2, 2, 3, 613]⟩,
  ⟨56409643, 3, [2, 3, 3, 3, 71, 14713]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨62020897, 15, [2, 2, 2, 2, 2, 3, 7, 17, 61, 89]⟩,
  ⟨733, 6, [2, 2, 3, 61]⟩,
  ⟨7331, 2, [2, 5, 733]⟩,
  ⟨43987, 2, [2, 3, 7331]⟩,
  ⟨175949, 2, [2, 2, 43987]⟩,
  ⟨160465489, 17, [2, 2, 2, 2, 3, 19, 175949]⟩,
  ⟨421, 2, [2, 2, 3, 5, 7]⟩,
  ⟨569, 3, [2, 2, 2, 71]⟩,
  ⟨355011619, 7, [2, 3, 13, 19, 421, 569]⟩,
  ⟨647, 5, [2, 17, 19]⟩,
  ⟨129401, 3, [2, 2, 2, 5, 5, 647]⟩,
  ⟨258803, 2, [2, 129401]⟩,
  ⟨529510939, 3, [2, 3, 11, 31, 258803]⟩,
  ⟨122503, 5, [2, 3, 17, 1201]⟩,
  ⟨596834617, 5, [2, 2, 2, 3, 7, 29, 122503]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨715827883, 5, [2, 3, 7, 11, 31, 151, 331]⟩,
  ⟨311, 17, [2, 5, 31]⟩,
  ⟨1867, 2, [2, 3, 311]⟩,
  ⟨2903110321, 7, [2, 2, 2, 2, 3, 5, 11, 19, 31, 1867]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨20857, 10, [2, 2, 2, 3, 11, 79]⟩,
  ⟨3692022713, 6, [2, 2, 2, 7, 29, 109, 20857]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨863, 5, [2, 431]⟩,
  ⟨769, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨7691, 2, [2, 5, 769]⟩,
  ⟨15383, 5, [2, 7691]⟩,
  ⟨6929826139, 10, [2, 3, 3, 29, 863, 15383]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨1123, 2, [2, 3, 11, 17]⟩,
  ⟨2991673, 7, [2, 2, 2, 3, 3, 37, 1123]⟩,
  ⟨8831418697, 15, [2, 2, 2, 3, 3, 41, 2991673]⟩,
  ⟨271, 6, [2, 3, 3, 3, 5]⟩,
  ⟨2711, 7, [2, 5, 271]⟩,
  ⟨623531, 2, [2, 5, 23, 2711]⟩,
  ⟨1247063, 5, [2, 623531]⟩,
  ⟨13455809771, 6, [2, 5, 13, 83, 1247063]⟩,
  ⟨1151, 17, [2, 5, 5, 23]⟩,
  ⟨11701, 6, [2, 2, 3, 3, 5, 5, 13]⟩,
  ⟨81776791273, 5, [2, 2, 2, 3, 11, 23, 1151, 11701]⟩,
  ⟨829, 2, [2, 2, 3, 3, 23]⟩,
  ⟨1606603, 3, [2, 3, 17, 19, 829]⟩,
  ⟨119232435043, 3, [2, 3, 3, 7, 19, 31, 1606603]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨337, 10, [2, 2, 2, 2, 3, 7]⟩,
  ⟨5419, 3, [2, 3, 3, 7, 43]⟩,
  ⟨4363953127297, 5, [2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 127, 337, 5419]⟩,
  ⟨991, 6, [2, 3, 3, 5, 11]⟩,
  ⟨1058389, 2, [2, 2, 3, 89, 991]⟩,
  ⟨2385608807, 5, [2, 7, 7, 23, 1058389]⟩,
  ⟨6713103182899, 19, [2, 3, 7, 67, 2385608807]⟩,
  ⟨563, 2, [2, 281]⟩,
  ⟨9202419446683, 7, [2, 3, 7, 11, 23, 43, 83, 431, 563]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨797, 2, [2, 2, 199]⟩,
  ⟨38381927, 5, [2, 11, 11, 199, 797]⟩,
  ⟨307055417, 3, [2, 2, 2, 38381927]⟩,
  ⟨13952598148481, 3, [2, 2, 2, 2, 2, 2, 2, 5, 71, 307055417]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨2113, 5, [2, 2, 2, 2, 2, 2, 3, 11]⟩,
  ⟨25357, 2, [2, 2, 3, 2113]⟩,
  ⟨23227013, 2, [2, 2, 229, 25357]⟩,
  ⟨51006520549, 6, [2, 2, 3, 3, 61, 23227013]⟩,
  ⟨85384915399027, 3, [2, 3, 3, 3, 31, 51006520549]⟩,
  ⟨149, 2, [2, 2, 37]⟩,
  ⟨239, 7, [2, 7, 17]⟩,
  ⟨479, 13, [2, 239]⟩,
  ⟨163819, 2, [2, 3, 3, 19, 479]⟩,
  ⟨5636963037465601, 29, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 31, 97, 149, 163819]⟩,
  ⟨2399, 11, [2, 11, 109]⟩,
  ⟨4799, 7, [2, 2399]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨7297, 5, [2, 2, 2, 2, 2, 2, 2, 3, 19]⟩,
  ⟨1438370047, 3, [2, 3, 3, 47, 233, 7297]⟩,
  ⟨9070197542196643, 3, [2, 3, 3, 73, 4799, 1438370047]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨2663, 5, [2, 11, 11, 11]⟩,
  ⟨283, 3, [2, 3, 47]⟩,
  ⟨91127, 5, [2, 7, 23, 283]⟩,
  ⟨2369303, 5, [2, 13, 91127]⟩,
  ⟨18584774046020617, 13, [2, 2, 2, 3, 7, 89, 197, 2663, 2369303]⟩,
  ⟨487, 3, [2, 3, 3, 3, 3, 3]⟩,
  ⟨4871, 11, [2, 5, 487]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩,
  ⟨1229, 2, [2, 2, 307]⟩,
  ⟨607127, 5, [2, 13, 19, 1229]⟩,
  ⟨314491787, 5, [2, 7, 37, 607127]⟩,
  ⟨84413238703660609, 11, [2, 2, 2, 2, 2, 2, 3, 7, 41, 4871, 314491787]⟩,
  ⟨96076791871613611, 13, [2, 3, 5, 29, 43, 59, 113, 127, 3033169]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨2341, 7, [2, 2, 3, 3, 5, 13]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨2749, 6, [2, 2, 3, 229]⟩,
  ⟨86544019, 2, [2, 3, 3, 3, 11, 53, 2749]⟩,
  ⟨1038528229, 6, [2, 2, 3, 86544019]⟩,
  ⟨581546606903256979, 3, [2, 3, 3, 97, 137, 2341, 1038528229]⟩,
  ⟨617, 3, [2, 2, 2, 7, 11]⟩,
  ⟨1217, 3, [2, 2, 2, 2, 2, 2, 19]⟩,
  ⟨370451, 7, [2, 5, 5, 31, 239]⟩,
  ⟨27050332021, 2, [2, 2, 3, 5, 1217, 370451]⟩,
  ⟨1100876018364883721, 3, [2, 2, 2, 5, 17, 97, 617, 27050332021]⟩,
  ⟨811, 3, [2, 3, 3, 3, 3, 5]⟩,
  ⟨12377, 6, [2, 2, 2, 7, 13, 17]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨643, 11, [2, 3, 107]⟩,
  ⟨2647, 3, [2, 3, 3, 3, 7, 7]⟩,
  ⟨408485041, 14, [2, 2, 2, 2, 3, 5, 643, 2647]⟩,
  ⟨1795918038741070627, 3, [2, 3, 73, 811, 12377, 408485041]⟩,
  ⟨1153, 5, [2, 2, 2, 2, 2, 2, 2, 3, 3]⟩,
  ⟨59957, 2, [2, 2, 13, 1153]⟩,
  ⟨983, 5, [2, 491]⟩,
  ⟨414991, 6, [2, 3, 3, 3, 5, 29, 53]⟩,
  ⟨2489947, 3, [2, 3, 414991]⟩,
  ⟨88114244437, 2, [2, 2, 3, 3, 983, 2489947]⟩,
  ⟨3011347479614249131, 11, [2, 3, 5, 19, 59957, 88114244437]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨13183, 3, [2, 3, 13, 13, 13]⟩,
  ⟨52733, 2, [2, 2, 13183]⟩,
  ⟨62501, 2, [2, 2, 5, 5, 5, 5, 5, 5]⟩,
  ⟨125003, 2, [2, 62501]⟩,
  ⟨750019, 3, [2, 3, 125003]⟩,
  ⟨43501103, 5, [2, 29, 750019]⟩,
  ⟨3453412901832690553, 10, [2, 2, 2, 3, 3, 7, 29, 103, 52733, 43501103]⟩,
  ⟨70951, 6, [2, 3, 5, 5, 11, 43]⟩,
  ⟨1279, 3, [2, 3, 3, 71]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨11399, 11, [2, 41, 139]⟩,
  ⟨4840334573, 2, [2, 2, 83, 1279, 11399]⟩,
  ⟨9680669147, 2, [2, 4840334573]⟩,
  ⟨4336790831080504259, 6, [2, 7, 11, 41, 70951, 9680669147]⟩,
  ⟨449, 3, [2, 2, 2, 2, 2, 2, 7]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨52183, 3, [2, 3, 3, 13, 223]⟩,
  ⟨75769717, 2, [2, 2, 3, 11, 11, 52183]⟩,
  ⟨15162868758218274451, 12, [2, 3, 3, 5, 5, 7, 7, 17, 29, 41, 449, 75769717]⟩,
  ⟨673, 5, [2, 2, 2, 2, 2, 3, 7]⟩,
  ⟨6151, 3, [2, 3, 5, 5, 41]⟩,
  ⟨61511, 7, [2, 5, 6151]⟩,
  ⟨894739007, 5, [2, 7, 1039, 61511]⟩,
  ⟨33563856450515702761, 11, [2, 2, 2, 3, 3, 5, 19, 29, 281, 673, 894739007]⟩,
  ⟨751, 3, [2, 3, 5, 5, 5]⟩,
  ⟨52571, 2, [2, 5, 7, 751]⟩,
  ⟨3823, 3, [2, 3, 7, 7, 13]⟩,
  ⟨19176169, 14, [2, 2, 2, 3, 11, 19, 3823]⟩,
  ⟨99695503427255026561, 11, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 59, 97, 52571, 19176169]⟩,
  ⟨8191, 17, [2, 3, 3, 5, 7, 13]⟩,
  ⟨389, 2, [2, 2, 97]⟩,
  ⟨121369, 7, [2, 2, 2, 3, 13, 389]⟩,
  ⟨22366891, 3, [2, 3, 3, 5, 7, 13, 2731]⟩,
  ⟨201487636602438195784363, 3, [2, 3, 7, 79, 2731, 8191, 121369, 22366891]⟩,
  ⟨1051, 7, [2, 3, 5, 5, 7]⟩,
  ⟨12613, 2, [2, 2, 3, 1051]⟩,
  ⟨428843, 2, [2, 17, 12613]⟩,
  ⟨330209111, 7, [2, 5, 7, 11, 428843]⟩,
  ⟨967, 5, [2, 3, 7, 23]⟩,
  ⟨1021, 10, [2, 2, 3, 5, 17]⟩,
  ⟨61261, 2, [2, 2, 3, 5, 1021]⟩,
  ⟨8885908051, 10, [2, 3, 5, 5, 967, 61261]⟩,
  ⟨5868415595896905323, 2, [2, 330209111, 8885908051]⟩,
  ⟨3849680630908369891889, 3, [2, 2, 2, 2, 41, 5868415595896905323]⟩,
  ⟨6444365376140611199022187, 3, [2, 3, 3, 3, 31, 3849680630908369891889]⟩,
  ⟨1381, 2, [2, 2, 3, 5, 23]⟩,
  ⟨2861, 2, [2, 2, 5, 11, 13]⟩,
  ⟨34351, 3, [2, 3, 5, 5, 229]⟩,
  ⟨412213, 5, [2, 2, 3, 34351]⟩,
  ⟨147636559229, 2, [2, 2, 17, 23, 229, 412213]⟩,
  ⟨6496008606077, 2, [2, 2, 11, 147636559229]⟩,
  ⟨59151549118532676874448563, 3, [2, 3, 3, 3, 7, 7, 13, 67, 1381, 2861, 6496008606077]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨31231, 6, [2, 3, 3, 5, 347]⟩,
  ⟨2061247, 6, [2, 3, 11, 31231]⟩,
  ⟨8244989, 2, [2, 2, 2061247]⟩,
  ⟨32563, 2, [2, 3, 3, 3, 3, 3, 67]⟩,
  ⟨521009, 3, [2, 2, 2, 2, 32563]⟩,
  ⟨11831, 7, [2, 5, 7, 13, 13]⟩,
  ⟨94649, 3, [2, 2, 2, 11831]⟩,
  ⟨1703683, 3, [2, 3, 3, 94649]⟩,
  ⟨21303220227529, 13, [2, 2, 2, 3, 521009, 1703683]⟩,
  ⟨3278244690156222434135906137, 5, [2, 2, 2, 3, 3, 53, 67, 73, 8244989, 21303220227529]⟩,
  ⟨1297, 10, [2, 2, 2, 2, 3, 3, 3, 3]⟩,
  ⟨709, 2, [2, 2, 3, 59]⟩,
  ⟨397, 5, [2, 2, 3, 3, 11]⟩,
  ⟨26899927, 3, [2, 3, 23, 397, 491]⟩,
  ⟨1291196497, 5, [2, 2, 2, 2, 3, 26899927]⟩,
  ⟨23241536947, 13, [2, 3, 3, 1291196497]⟩,
  ⟨13805472946519, 3, [2, 3, 3, 3, 11, 23241536947]⟩,
  ⟨321342676875461107931, 2, [2, 5, 7, 7, 67, 709, 13805472946519]⟩,
  ⟨50647282035796125885000330641, 6, [2, 2, 2, 2, 5, 7, 7, 31, 1297, 321342676875461107931]⟩,
  ⟨379, 2, [2, 3, 3, 3, 7]⟩,
  ⟨10613, 2, [2, 2, 7, 379]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨1931, 2, [2, 5, 193]⟩,
  ⟨139033, 5, [2, 2, 2, 3, 3, 1931]⟩,
  ⟨521, 3, [2, 2, 2, 5, 13]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨1213, 2, [2, 2, 3, 101]⟩,
  ⟨632278874933, 3, [2, 2, 17, 521, 1213, 14713]⟩,
  ⟨1420098353099519, 7, [2, 1123, 632278874933]⟩,
  ⟨203525545766301306933226271929, 13, [2, 2, 2, 3, 3, 19, 71, 10613, 139033, 1420098353099519]⟩,
  ⟨8297, 3, [2, 2, 2, 17, 61]⟩,
  ⟨293, 2, [2, 2, 73]⟩,
  ⟨1095821, 3, [2, 2, 5, 11, 17, 293]⟩,
  ⟨4001, 3, [2, 2, 2, 2, 2, 5, 5, 5]⟩,
  ⟨80021, 2, [2, 2, 5, 4001]⟩,
  ⟨3841009, 22, [2, 2, 2, 2, 3, 80021]⟩,
  ⟨761, 6, [2, 2, 2, 5, 19]⟩,
  ⟨5355919, 3, [2, 3, 3, 17, 23, 761]⟩,
  ⟨59479478772913220568370987, 2, [2, 3, 53, 8297, 1095821, 3841009, 5355919]⟩,
  ⟨252715814615565962418688965855731, 6, [2, 5, 7, 7, 13, 23, 29, 59479478772913220568370987]⟩,
  ⟨4447, 3, [2, 3, 3, 13, 19]⟩,
  ⟨9769, 13, [2, 2, 2, 3, 11, 37]⟩,
  ⟨468913, 10, [2, 2, 2, 2, 3, 9769]⟩,
  ⟨24383477, 2, [2, 2, 13, 468913]⟩,
  ⟨12011, 2, [2, 5, 1201]⟩,
  ⟨24023, 5, [2, 12011]⟩,
  ⟨576553, 5, [2, 2, 2, 3, 24023]⟩,
  ⟨88789163, 2, [2, 7, 11, 576553]⟩,
  ⟨1182083728567424047, 6, [2, 3, 7, 13, 24383477, 88789163]⟩,
  ⟨8475540333828430416991, 3, [2, 3, 5, 239, 1182083728567424047]⟩,
  ⟨2695221826157440872603139, 3, [2, 3, 53, 8475540333828430416991]⟩,
  ⟨7263304785318816573642492434599, 6, [2, 3, 101, 4447, 2695221826157440872603139]⟩,
  ⟨4169136946773000713270790657459827, 5, [2, 7, 41, 7263304785318816573642492434599]⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨46171, 3, [2, 3, 3, 3, 3, 3, 5, 19]⟩,
  ⟨317, 2, [2, 2, 79]⟩,
  ⟨467, 2, [2, 233]⟩,
  ⟨5921561, 3, [2, 2, 2, 5, 317, 467]⟩,
  ⟨45667, 2, [2, 3, 3, 43, 59]⟩,
  ⟨19489, 19, [2, 2, 2, 2, 2, 3, 7, 29]⟩,
  ⟨10991797, 2, [2, 2, 3, 47, 19489]⟩,
  ⟨18352749034766639, 11, [2, 101, 181, 45667, 10991797]⟩,
  ⟨13775694692898492184744709216599873, 5, [2, 2, 2, 2, 2, 2, 3, 79, 181, 46171, 5921561, 18352749034766639]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨383, 5, [2, 191]⟩,
  ⟨67409, 3, [2, 2, 2, 2, 11, 383]⟩,
  ⟨263071, 3, [2, 3, 3, 5, 37, 79]⟩,
  ⟨1471, 6, [2, 3, 5, 7, 7]⟩,
  ⟨85091, 6, [2, 5, 67, 127]⟩,
  ⟨4756416719, 13, [2, 19, 1471, 85091]⟩,
  ⟨5003, 2, [2, 41, 61]⟩,
  ⟨27016201, 17, [2, 2, 2, 3, 3, 3, 5, 5, 5003]⟩,
  ⟨2701620101, 7, [2, 2, 5, 5, 27016201]⟩,
  ⟨32419441213, 2, [2, 2, 3, 2701620101]⟩,
  ⟨3388098290567587377052016525627948593, 5, [2, 2, 2, 2, 3, 83, 311, 67409, 263071, 4756416719, 32419441213]⟩,
  ⟨1013, 3, [2, 2, 11, 23]⟩,
  ⟨1823401, 13, [2, 2, 2, 3, 3, 5, 5, 1013]⟩,
  ⟨10940407, 3, [2, 3, 1823401]⟩,
  ⟨227, 2, [2, 113]⟩,
  ⟨73607021, 2, [2, 2, 5, 31, 227, 523]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨378361, 23, [2, 2, 2, 3, 3, 5, 1051]⟩,
  ⟨79455811, 7, [2, 3, 5, 7, 378361]⟩,
  ⟨1347252731317, 2, [2, 2, 3, 3, 3, 157, 79455811]⟩,
  ⟨2220272501210417, 3, [2, 2, 2, 2, 103, 1347252731317]⟩,
  ⟨3432892698661472269137990618430081, 11, [2, 2, 2, 2, 2, 2, 2, 3, 5, 10940407, 73607021, 2220272501210417]⟩,
  ⟨15653990705896313547269237220041169361, 11, [2, 2, 2, 2, 3, 5, 19, 3432892698661472269137990618430081]⟩,
  ⟨773, 2, [2, 2, 193]⟩,
  ⟨4268507, 2, [2, 11, 251, 773]⟩,
  ⟨2662501, 2, [2, 2, 3, 5, 5, 5, 5, 5, 71]⟩,
  ⟨15975007, 3, [2, 3, 2662501]⟩,
  ⟨17316907589, 2, [2, 2, 271, 15975007]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨11411, 7, [2, 5, 7, 163]⟩,
  ⟨3769, 7, [2, 2, 2, 3, 157]⟩,
  ⟨4481, 3, [2, 2, 2, 2, 2, 2, 2, 5, 7]⟩,
  ⟨53773, 2, [2, 2, 3, 4481]⟩,
  ⟨2026704371, 2, [2, 5, 3769, 53773]⟩,
  ⟨1202589626029013, 2, [2, 2, 13, 11411, 2026704371]⟩,
  ⟨2822551529460330847604262086149015242689, 3, [2, 2, 2, 2, 2, 2, 11, 23, 37, 53, 4268507, 17316907589, 1202589626029013]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨953, 3, [2, 2, 2, 7, 17]⟩,
  ⟨1907, 2, [2, 953]⟩,
  ⟨1960397, 2, [2, 2, 257, 1907]⟩,
  ⟨11762383, 3, [2, 3, 1960397]⟩,
  ⟨4789, 2, [2, 2, 3, 3, 7, 19]⟩,
  ⟨105359, 7, [2, 11, 4789]⟩,
  ⟨210719, 11, [2, 105359]⟩,
  ⟨109152443, 2, [2, 7, 37, 210719]⟩,
  ⟨1528134203, 2, [2, 7, 109152443]⟩,
  ⟨1481, 3, [2, 2, 2, 5, 37]⟩,
  ⟨2963, 2, [2, 1481]⟩,
  ⟨5927, 5, [2, 2963]⟩,
  ⟨55057, 10, [2, 2, 2, 2, 3, 31, 37]⟩,
  ⟨963305020729, 23, [2, 2, 2, 3, 3, 41, 5927, 55057]⟩,
  ⟨57131, 2, [2, 5, 29, 197]⟩,
  ⟨82699, 3, [2, 3, 7, 11, 179]⟩,
  ⟨8315430761441, 3, [2, 2, 2, 2, 2, 5, 11, 57131, 82699]⟩,
  ⟨213379941663827592701819558102368170760508803, 3, [2, 3, 13, 19, 11762383, 1528134203, 963305020729, 8315430761441]⟩,
  ⟨2221, 2, [2, 2, 3, 5, 37]⟩,
  ⟨1373, 2, [2, 2, 7, 7, 7]⟩,
  ⟨1657, 11, [2, 2, 2, 3, 3, 23]⟩,
  ⟨536869, 2, [2, 2, 3, 3, 3, 3, 1657]⟩,
  ⟨367, 6, [2, 3, 61]⟩,
  ⟨947, 2, [2, 11, 43]⟩,
  ⟨695099, 2, [2, 367, 947]⟩,
  ⟨1390199, 13, [2, 695099]⟩,
  ⟨336181, 2, [2, 2, 3, 5, 13, 431]⟩,
  ⟨316010141, 2, [2, 2, 5, 47, 336181]⟩,
  ⟨461, 2, [2, 2, 5, 23]⟩,
  ⟨1683397, 2, [2, 2, 3, 3, 3, 11, 13, 109]⟩,
  ⟨30301147, 3, [2, 3, 3, 1683397]⟩,
  ⟨162597166847881, 7, [2, 2, 2, 3, 5, 97, 461, 30301147]⟩,
  ⟨105307626864685948568012499365432914247, 5, [2, 1373, 536869, 1390199, 316010141, 162597166847881]⟩,
  ⟨7993364465170792998716337691033251350895453313, 5, [2, 2, 2, 2, 2, 2, 2, 3, 89, 2221, 105307626864685948568012499365432914247]⟩,
  ⟨607, 3, [2, 3, 101]⟩,
  ⟨1423, 3, [2, 3, 3, 79]⟩,
  ⟨71761, 44, [2, 2, 2, 2, 3, 5, 13, 23]⟩,
  ⟨1148177, 3, [2, 2, 2, 2, 71761]⟩,
  ⟨9241, 13, [2, 2, 2, 3, 5, 7, 11]⟩,
  ⟨480533, 2, [2, 2, 13, 9241]⟩,
  ⟨20182387, 2, [2, 3, 7, 480533]⟩,
  ⟨18969061487985344196150301, 2, [2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 13, 607, 1423, 1148177, 20182387]⟩,
  ⟨20800486436527353207600220260949, 6, [2, 2, 3, 23, 29, 137, 18969061487985344196150301]⟩,
  ⟨1383024343164703714773338645150499011, 6, [2, 5, 61, 109, 20800486436527353207600220260949]⟩,
  ⟨140508608590164280225934233098866842745808905947, 3, [2, 3, 3, 7, 19, 31, 41, 173, 193, 1383024343164703714773338645150499011]⟩,
  ⟨601, 7, [2, 2, 2, 3, 5, 5]⟩,
  ⟨1721, 3, [2, 2, 2, 5, 43]⟩,
  ⟨1801, 11, [2, 2, 2, 3, 3, 5, 5]⟩,
  ⟨3389, 3, [2, 2, 7, 11, 11]⟩,
  ⟨18544609, 11, [2, 2, 2, 2, 2, 3, 3, 19, 3389]⟩,
  ⟨185446091, 2, [2, 5, 18544609]⟩,
  ⟨38201894747, 2, [2, 103, 185446091]⟩,
  ⟨211, 2, [2, 3, 5, 7]⟩,
  ⟨313, 10, [2, 2, 2, 3, 13]⟩,
  ⟨57593, 3, [2, 2, 2, 23, 313]⟩,
  ⟨531047775101, 3, [2, 2, 5, 5, 19, 23, 211, 57593]⟩,
  ⟨187123, 2, [2, 3, 13, 2399]⟩,
  ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨401, 3, [2, 2, 2, 2, 5, 5]⟩,
  ⟨296741, 2, [2, 2, 5, 37, 401]⟩,
  ⟨23127993541, 2, [2, 2, 3, 3, 5, 433, 296741]⟩,
  ⟨5608802277842815729, 11, [2, 2, 2, 2, 3, 3, 3, 3, 187123, 23127993541]⟩,
  ⟨1657154808755021818820630633083400618861135574408955395309601, 37, [2, 2, 2, 2, 2, 3, 5, 5, 11, 31, 41, 233, 601, 1721, 1801, 38201894747, 531047775101, 5608802277842815729]⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem certificates_valid : checkAll certificates [] = true := by decide +kernel
theorem certified {factors : List ℕ}
    (h : factors.all (fun p => (certificates.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound certificates [] (by simp) certificates_valid
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)


end BlockK3A

namespace BlockK3A
open Finset

/-- The product of all prime tokens assigned to one position. -/
def tokenMultiplier {ι : Type*} [DecidableEq ι] (L : List ℕ)
    (pos : Fin L.length → ι) (i : ι) : ℕ :=
  ∏ j : Fin L.length, if pos j = i then L[j] else 1

/-- Every factorization of a finite product of prime occurrences allocates
each occurrence to exactly one factor.  Repeated primes remain distinct
because the allocation is indexed by positions in the list. -/
theorem allocate_prime_tokens {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List ℕ) (hL : ∀ q ∈ L, Nat.Prime q)
    (d : ι → ℕ) (hprod : (∏ i, d i) = L.prod) :
    ∃ pos : Fin L.length → ι, ∀ i, d i = tokenMultiplier L pos i := by
  classical
  revert hprod
  revert d
  revert hL
  induction L with
  | nil =>
      intro hL d hprod
      refine ⟨Fin.elim0, ?_⟩
      intro i
      have hdiv : d i ∣ 1 := by
        simpa only [hprod, List.prod_nil] using
          (dvd_prod_of_mem d (mem_univ i))
      simpa [tokenMultiplier] using hdiv
  | cons q L ih =>
      intro hL d hprod
      have hq : q.Prime := hL q (by simp)
      have htailprime : ∀ t ∈ L, t.Prime := by
        intro t ht
        exact hL t (by simp [ht])
      have hqdiv : q ∣ ∏ i, d i := by
        rw [hprod, List.prod_cons]
        exact dvd_mul_right q L.prod
      obtain ⟨a, _, ha⟩ := (hq.prime.dvd_finsetProd_iff d).mp hqdiv
      obtain ⟨c, hc⟩ := ha
      let rest : ι → ℕ := fun i => if a = i then c else d i
      have hpoint (i : ι) : d i = (if a = i then q else 1) * rest i := by
        by_cases hai : a = i
        · subst i
          simpa [rest] using hc
        · simp [rest, hai]
      have hsplit : (∏ i, d i) = q * ∏ i, rest i := by
        calc
          (∏ i, d i) = ∏ i, ((if a = i then q else 1) * rest i) :=
            prod_congr rfl fun i _ => hpoint i
          _ = (∏ i : ι, if a = i then q else 1) * ∏ i, rest i :=
            prod_mul_distrib
          _ = q * ∏ i, rest i := by simp
      have hrest : (∏ i, rest i) = L.prod := by
        apply Nat.eq_of_mul_eq_mul_left hq.pos
        rw [← hsplit, hprod, List.prod_cons]
      obtain ⟨pos, hpos⟩ := ih htailprime rest hrest
      refine ⟨Fin.cons a pos, ?_⟩
      intro i
      rw [hpoint i, hpos i]
      simp [tokenMultiplier, Fin.prod_univ_succ]


open Finset Function
open OMA.R_OeisA245211_conjecture_R2
  (baseProduct_lt large_prime squarefree_fixed_point_product)

/-- As `prime_product_cycle`, but each prime that is twice another prime of the set plus one
is sent to that prime, so a step with multiplier other than one starts at a prime that is not
of the form `2q + 1` inside the set. -/
private theorem prime_product_cycle3 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hi : Injective p)
    (hsize : 2 ≤ Fintype.card ι)
    (hbalance : (∏ i, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i, p i) :
    ∃ (e : Fin (Fintype.card ι) ≃ ι) (d : Fin (Fintype.card ι) → ℕ),
      (∀ i, 2 ^ (Fintype.card ι - 1) < p (e i)) ∧
      (∀ i, 2 * p (e ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩))) + 1 =
        d i * p (e i)) ∧
      (∏ i, d i) = 2 ^ Fintype.card ι + 1 ∧
      (∀ i, d i ≠ 1 → ∀ j, p (e i) ≠ 2 * p j + 1) := by
  classical
  have hfactor (i : ι) : ∃ j, p i ∣ 2 * p j + 1 ∧
      ((∃ k, p i = 2 * p k + 1) → p i = 2 * p j + 1) := by
    by_cases h : ∃ k, p i = 2 * p k + 1
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, ⟨1, by rw [mul_one]; exact hk.symm⟩, fun _ => hk⟩
    · have hdiv : p i ∣ ∏ j, (2 * p j + 1) := by
        rw [hbalance]
        exact dvd_mul_of_dvd_right (dvd_prod_of_mem p (mem_univ i)) _
      obtain ⟨j, _, hj⟩ := ((hp i).prime.dvd_finsetProd_iff
        (fun j => 2 * p j + 1)).mp hdiv
      exact ⟨j, hj, fun h' => absurd h' h⟩
  choose f hf hf2 using hfactor
  obtain ⟨hbij, e, he⟩ := enumerate_cycle f
    (closed_subset_is_all p hp hi hbalance f hf)
  choose coefficient hc using hf
  have hcoeff : (∏ i, coefficient i) = 2 ^ Fintype.card ι + 1 := by
    apply Nat.eq_of_mul_eq_mul_left
      (show 0 < ∏ i, p i from prod_pos fun i _ => (hp i).pos)
    calc
      (∏ i, p i) * (∏ i, coefficient i) = ∏ i, (2 * p (f i) + 1) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ => (hc i).symm
      _ = ∏ i, (2 * p i + 1) :=
        Fintype.prod_equiv (Equiv.ofBijective f hbij) _ _ (fun _ => rfl)
      _ = (∏ i, p i) * (2 ^ Fintype.card ι + 1) := by rw [hbalance]; ring
  refine ⟨e, fun i => coefficient (e i), ?_, ?_, ?_, ?_⟩
  · intro i
    exact large_prime p hp hsize hbalance _
  · intro i
    change 2 * p (e ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩))) + 1 =
      coefficient (e i) * p (e i)
    rw [he i, hc (e i), mul_comm]
  · calc
      (∏ i, coefficient (e i)) = ∏ i, coefficient i :=
        Fintype.prod_equiv e _ _ (fun _ => rfl)
      _ = 2 ^ Fintype.card ι + 1 := hcoeff
  · intro i hi1 j hj
    apply hi1
    have h1 := hf2 (e i) ⟨j, hj⟩
    have h2 := hc (e i)
    rw [← h1] at h2
    have h3 : p (e i) * 1 = p (e i) * coefficient (e i) := by rw [mul_one]; exact h2
    exact (Nat.eq_of_mul_eq_mul_left (hp _).pos h3).symm

/-- The cycle of `squarefree_cycle`, with at most as many multipliers other than one as there
are prime factors that are not twice another prime factor plus one. -/
theorem squarefree_cycle3 {n r : ℕ} (hs : Squarefree n)
    (ha : OeisA245211.a n = n) (hr : n.primeFactors.card = r) (hr3 : 3 ≤ r) :
    ∃ p d : Fin r → ℕ,
      (∀ i, (p i).Prime ∧ 2 ^ (r - 1) < p i) ∧
      (∀ i, 2 * p ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) + 1 = d i * p i) ∧
      (∏ i, d i) = 2 ^ r + 1 ∧
      (univ.filter (fun i => d i ≠ 1)).card ≤
        (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card := by
  classical
  let S := n.primeFactors
  have hcard : Fintype.card S = r := by simpa [S] using hr
  have hnonempty : S.Nonempty := card_pos.mp (by dsimp [S]; omega)
  let inst : Nonempty S := hnonempty.to_subtype
  have hbalance : (∏ i : S, (2 * (i : ℕ) + 1)) =
      (2 ^ Fintype.card S + 1) * ∏ i : S, (i : ℕ) := by
    calc
      (∏ i : S, (2 * (i : ℕ) + 1)) = ∏ p ∈ S, (2 * p + 1) :=
        prod_coe_sort S (fun p => 2 * p + 1)
      _ = (2 ^ S.card + 1) * ∏ p ∈ S, p := squarefree_fixed_point_product hs ha
      _ = (2 ^ Fintype.card S + 1) * ∏ i : S, (i : ℕ) := by
        rw [Fintype.card_coe]
        exact congrArg (fun v : ℕ => (2 ^ S.card + 1) * v)
          (prod_coe_sort S (fun p => p)).symm
  obtain ⟨e, d, hbig, hrec, hprod, hpref⟩ := prime_product_cycle3 (fun i : S => (i : ℕ))
    (fun i => Nat.prime_of_mem_primeFactors i.property) Subtype.val_injective
    (by omega) hbalance
  subst hcard
  refine ⟨fun i => ((e i : S) : ℕ), d,
    fun i => ⟨Nat.prime_of_mem_primeFactors (e i).property, hbig i⟩, hrec, hprod, ?_⟩
  apply Finset.card_le_card_of_injOn (fun i => ((e i : S) : ℕ))
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi ⊢
    exact ⟨(e i).property, fun q hq => hpref i hi.2 ⟨q, hq⟩⟩
  · intro i _ j _ hij
    exact e.injective (Subtype.val_injective hij)

/-- The product of the six moduli 3, 5, 11, 13, 19, 29. -/
abbrev Mq : ℕ := 1181895

/-- A fixed point whose cycle has at most three multipliers other than one gives a cycle of
primes coprime to `Mq`. -/
def MultiplierTestM (r : ℕ) [NeZero r] : Prop :=
  ∀ P d : Fin r → ℕ, (∀ i, Nat.Coprime (P i) Mq) → (∀ i, 2 * P (i + 1) + 1 = d i * P i) →
    (∏ i, d i) = 2 ^ r + 1 → (univ.filter (fun i => d i ≠ 1)).card ≤ 3 → False

private theorem fixed_point_impossibleM {n r : ℕ} [NeZero r] (hr : 22 ≤ r)
    (test : MultiplierTestM r) (hs : Squarefree n) (hcard : n.primeFactors.card = r)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n := by
  intro ha
  obtain ⟨p, d, hp, hrec, hd, hc⟩ := squarefree_cycle3 hs ha hcard (by omega)
  have boundM : Mq < 2 ^ (r-1) :=
    calc
      Mq < 2 ^ 21 := by norm_num
      _ ≤ 2 ^ (r-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine test p d (fun i => ?_) (fun i => ?_) hd (hc.trans hK.le)
  · exact (Nat.Prime.coprime_iff_not_dvd (hp i).1).2 (fun h =>
      absurd (Nat.le_of_dvd (by norm_num) h) (Nat.not_le.mpr (boundM.trans (hp i).2)))
  · have idx : i + 1 = ⟨(i.val + 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩ := by
      apply Fin.ext
      change (i.val + (1 % r)) % r = (i.val + 1) % r
      rw [Nat.mod_eq_of_lt (by omega : 1 < r)]
    rw [idx]
    exact hrec i


namespace Common

abbrev State := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- One step of the residue recurrence `2 x' + 1 = d x` modulo `q`; `m` is the inverse of two. -/
def stepq (q m d x : ℕ) : ℕ := (d % q * x + (q - 1)) * m % q

def advance (d : ℕ) (s : State) : State :=
  (stepq 3 2 d s.1, stepq 5 3 d s.2.1, stepq 11 6 d s.2.2.1, stepq 13 7 d s.2.2.2.1, stepq 19 10 d s.2.2.2.2.1, stepq 29 15 d s.2.2.2.2.2)
def live (s : State) : Bool :=
  s.1 != 0 && s.2.1 != 0 && s.2.2.1 != 0 && s.2.2.2.1 != 0 && s.2.2.2.2.1 != 0 && s.2.2.2.2.2 != 0
def reduced (s : State) : Bool :=
  decide (s.1 < 3) && (decide (s.2.1 < 5) && (decide (s.2.2.1 < 11) && (decide (s.2.2.2.1 < 13) && (decide (s.2.2.2.2.1 < 19) && (decide (s.2.2.2.2.2 < 29))))))
abbrev base : State := (2,4,10,12,18,28)

/-- The position of a state in the lexicographic order used by the search trees. -/
def key (s : State) : ℕ :=
  s.1 + 3 * (s.2.1 + 5 * (s.2.2.1 + 11 * (s.2.2.2.1 + 13 * (s.2.2.2.2.1 + 19 * s.2.2.2.2.2))))

/-- Binary search trees of state keys. -/
inductive Tree where
  | z
  | n (c : ℕ) (l r : Tree)

def Tree.memk : Tree → ℕ → Bool
  | .z, _ => false
  | .n c l r, k => if k < c then l.memk k else if c < k then r.memk k else true

def Tree.toList : Tree → List ℕ
  | .z => []
  | .n c l r => c :: (l.toList ++ r.toList)

theorem Tree.mem_toList : ∀ (t : Tree) (k : ℕ), t.memk k = true → k ∈ t.toList
  | .z, _, h => by simp [Tree.memk] at h
  | .n c l r, k, h => by
      simp only [Tree.memk] at h
      simp only [Tree.toList, List.mem_cons, List.mem_append]
      split at h
      · exact Or.inr (Or.inl (Tree.mem_toList l k h))
      · split at h
        · exact Or.inr (Or.inr (Tree.mem_toList r k h))
        · exact Or.inl (by omega)

/-- The state with a given key. -/
def decode (k : ℕ) : State :=
  (k % 3, k / 3 % 5, k / 15 % 11, k / 165 % 13, k / 2145 % 19, k / 40755 % 29)

theorem decode_key (s : State) (h : reduced s = true) : decode (key s) = s := by
  obtain ⟨a, b, c, e, f, g⟩ := s
  simp only [reduced, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ha, hb, hc, he, hf, hg⟩ := h
  simp only [decode, key, Prod.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem advance_reduced (d : ℕ) (s : State) : reduced (advance d s) = true := by
  simp [reduced, advance, stepq, Nat.mod_lt]

theorem unit_ne (s : State) (hr : reduced s = true) (hs : s ≠ base) : advance 1 s ≠ base := by
  intro h
  apply hs
  obtain ⟨a, b, c, e, f, g⟩ := s
  simp only [reduced, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨ra, rb, rc, re, rf, rg⟩ := hr
  simp only [advance, Prod.mk.injEq] at h
  obtain ⟨ha, hb, hc, he, hf, hg⟩ := h
  have ka : ∀ x, x < 3 → stepq 3 2 1 x = 2 → x = 2 := by decide
  have kb : ∀ x, x < 5 → stepq 5 3 1 x = 4 → x = 4 := by decide
  have kc : ∀ x, x < 11 → stepq 11 6 1 x = 10 → x = 10 := by decide
  have ke : ∀ x, x < 13 → stepq 13 7 1 x = 12 → x = 12 := by decide
  have kf : ∀ x, x < 19 → stepq 19 10 1 x = 18 → x = 18 := by decide
  have kg : ∀ x, x < 29 → stepq 29 15 1 x = 28 → x = 28 := by decide
  rw [ka a ra ha, kb b rb hb, kc c rc hc, ke e re he, kf f rf hf, kg g rg hg]

def unitRun (k : ℕ) (s : State) : Bool :=
  match k with
  | 0 => live s
  | k+1 => live s && unitRun k (advance 1 s)

theorem unitRun_sound (f : ℕ → State) (k : ℕ)
    (hl : ∀ i, live (f i) = true) (h : ∀ j < k, f (j+1) = advance 1 (f j)) :
    unitRun k (f 0) = true := by
  induction k generalizing f with
  | zero => exact hl 0
  | succ k ih =>
    simp only [unitRun, hl, Bool.true_and]
    rw [← h 0 (by omega)]
    exact ih (fun i => f (i+1)) (fun i => hl _) (fun j hj => h (j+1) (by omega))

/-- The unit walk in one coordinate. -/
def run (q m : ℕ) : ℕ → ℕ → Bool
  | 0, x => x != 0
  | k+1, x => x != 0 && run q m k (stepq q m 1 x)

theorem unitRun_split : ∀ (k : ℕ) (s : State), unitRun k s = true →
    run 3 2 k s.1 = true ∧ run 5 3 k s.2.1 = true ∧ run 11 6 k s.2.2.1 = true ∧ run 13 7 k s.2.2.2.1 = true ∧ run 19 10 k s.2.2.2.2.1 = true ∧ run 29 15 k s.2.2.2.2.2 = true
  | 0, s, h => by
      simp only [unitRun, live, Bool.and_eq_true] at h
      simp only [run]
      tauto
  | k+1, s, h => by
      simp only [unitRun, live, Bool.and_eq_true] at h
      obtain ⟨hl, hr⟩ := h
      have ih := unitRun_split k _ hr
      simp only [advance] at ih
      simp only [run, Bool.and_eq_true]
      tauto

/-- Enough nonzero values of a unit walk force minus one in every coordinate,
since two generates the units modulo each prime of the state. -/
theorem unitRun_base : ∀ s : State, reduced s = true → unitRun 27 s = true → s = base := by
  intro s hr h
  obtain ⟨h3, h5, h11, h13, h19, h29⟩ := unitRun_split 27 s h
  obtain ⟨a, b, c, e, f, g⟩ := s
  simp only [reduced, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨ra, rb, rc, re, rf, rg⟩ := hr
  have k3 : ∀ x, x < 3 → run 3 2 27 x = true → x = 2 := by decide
  have k5 : ∀ x, x < 5 → run 5 3 27 x = true → x = 4 := by decide
  have k11 : ∀ x, x < 11 → run 11 6 27 x = true → x = 10 := by decide
  have k13 : ∀ x, x < 13 → run 13 7 27 x = true → x = 12 := by decide
  have k19 : ∀ x, x < 19 → run 19 10 27 x = true → x = 18 := by decide
  have k29 : ∀ x, x < 29 → run 29 15 27 x = true → x = 28 := by decide
  simp only at h3 h5 h11 h13 h19 h29
  rw [k3 a ra h3, k5 b rb h5, k11 c rc h11, k13 e re h13, k19 f rf h19, k29 g rg h29]

theorem step_val {q : ℕ} [NeZero q] (m : ℕ) (hm : (2 * m : ZMod q) = 1) (d : ℕ) (x x' : ZMod q)
    (h : 2 * x' + 1 = (d : ZMod q) * x) : stepq q m d x.val = x'.val := by
  have e1 : (((d % q * x.val + (q - 1)) * m : ℕ) : ZMod q) = ((d : ZMod q) * x - 1) * m := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_zmod_val,
      Nat.cast_sub (NeZero.pos q), ZMod.natCast_self, Nat.cast_one]
    ring
  unfold stepq
  rw [← ZMod.val_natCast, e1, ← h, add_sub_cancel_right, mul_comm 2 x', mul_assoc]
  norm_cast at hm ⊢
  rw [hm, mul_one]

end Common

open Common

namespace K3

/-- Product of a list of prime powers. -/
def ppProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, a) :: L => p ^ a * ppProd L

/-- All divisors of `ppProd L` (for distinct primes). -/
def gen : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, a) :: L => (List.range (a + 1)).flatMap fun f => (gen L).map fun m => p ^ f * m

/-- All divisors of `ppProd L` with their exponent lists. -/
def genE : List (ℕ × ℕ) → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | (p, a) :: L => (List.range (a + 1)).flatMap fun f =>
      (genE L).map fun m => (p ^ f * m.1, f :: m.2)

theorem not_dvd_ppProd {p : ℕ} (hp : p.Prime) :
    ∀ L : List (ℕ × ℕ), (∀ x ∈ L, x.1.Prime ∧ x.1 ≠ p) → ¬ p ∣ ppProd L
  | [], _ => by
      simp only [ppProd, Nat.dvd_one]
      exact hp.ne_one
  | (q, b) :: L, h => by
      simp only [ppProd]
      intro hd
      have hq := h (q, b) (by simp)
      rcases (Nat.Prime.dvd_mul hp).mp hd with h1 | h1
      · exact hq.2 ((Nat.prime_dvd_prime_iff_eq hp hq.1).mp (hp.dvd_of_dvd_pow h1)).symm
      · exact not_dvd_ppProd hp L (fun x hx => h x (by simp [hx])) h1

theorem split_dvd {p a : ℕ} {L : List (ℕ × ℕ)} (hp : ∀ x ∈ (p, a) :: L, x.1.Prime)
    (hnd : (((p, a) :: L).map Prod.fst).Nodup) {d : ℕ} (hd : d ∣ ppProd ((p, a) :: L)) :
    ∃ f ≤ a, d = p ^ f * Nat.gcd d (ppProd L) := by
  have hp0 : p.Prime := hp (p, a) (by simp)
  simp only [List.map_cons, List.nodup_cons] at hnd
  have hnot : ¬ p ∣ ppProd L := not_dvd_ppProd hp0 L (fun x hx =>
    ⟨hp x (by simp [hx]), fun h => hnd.1 (List.mem_map.mpr ⟨x, hx, h⟩)⟩)
  have hcop : Nat.Coprime (p ^ a) (ppProd L) :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp0).mpr hnot)
  simp only [ppProd] at hd
  have hsplit : d = Nat.gcd d (p ^ a) * Nat.gcd d (ppProd L) := by
    rw [← Nat.Coprime.gcd_mul d hcop, Nat.gcd_eq_left hd]
  obtain ⟨f, hf, hfe⟩ := (Nat.dvd_prime_pow hp0).mp (Nat.gcd_dvd_right d (p ^ a))
  exact ⟨f, hf, by rw [← hfe]; exact hsplit⟩

theorem gen_complete : ∀ L : List (ℕ × ℕ), (∀ x ∈ L, x.1.Prime) → (L.map Prod.fst).Nodup →
    ∀ d, d ∣ ppProd L → d ∈ gen L
  | [], _, _, d, hd => by
      simp only [ppProd, Nat.dvd_one] at hd
      simp [gen, hd]
  | (p, a) :: L, hp, hnd, d, hd => by
      obtain ⟨f, hf, he⟩ := split_dvd hp hnd hd
      simp only [List.map_cons, List.nodup_cons] at hnd
      have ih := gen_complete L (fun x hx => hp x (by simp [hx])) hnd.2 _
        (Nat.gcd_dvd_right d (ppProd L))
      simp only [gen, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨f, by omega, _, ih, he.symm⟩

theorem genE_complete : ∀ L : List (ℕ × ℕ), (∀ x ∈ L, x.1.Prime) → (L.map Prod.fst).Nodup →
    ∀ d, d ∣ ppProd L → ∃ fs, (d, fs) ∈ genE L
  | [], _, _, d, hd => by
      simp only [ppProd, Nat.dvd_one] at hd
      exact ⟨[], by simp [genE, hd]⟩
  | (p, a) :: L, hp, hnd, d, hd => by
      obtain ⟨f, hf, he⟩ := split_dvd hp hnd hd
      simp only [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨fs, ih⟩ := genE_complete L (fun x hx => hp x (by simp [hx])) hnd.2 _
        (Nat.gcd_dvd_right d (ppProd L))
      refine ⟨f :: fs, ?_⟩
      simp only [genE, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨f, by omega, _, ih, by rw [← he]⟩

theorem zip_prime {ps e : List ℕ} (hps : ∀ p ∈ ps, p.Prime) : ∀ x ∈ ps.zip e, x.1.Prime :=
  fun x hx => hps x.1 (List.of_mem_zip hx).1

theorem zip_nodup {ps e : List ℕ} (hnd : ps.Nodup) (hl : ps.length ≤ e.length) :
    ((ps.zip e).map Prod.fst).Nodup := by
  rw [List.map_fst_zip hl]
  exact hnd

/- Residues modulo 3, 5, 11, 13, 19, 29 packed into one residue modulo `Mq`. -/

abbrev I2 : ℕ := 590948
abbrev bM : ℕ := 1181894

def advM (d x : ℕ) : ℕ := stepq Mq I2 d x
def liveM (x : ℕ) : Bool := Nat.gcd x Mq == 1
def tup (x : ℕ) : State := (x % 3, x % 5, x % 11, x % 13, x % 19, x % 29)

theorem stepq_mod {q M m I : ℕ} (hq : q ∣ M) (h1 : (M - 1) % q = (q - 1) % q)
    (hm : I % q = m % q) (d x : ℕ) : stepq M I d x % q = stepq q m d (x % q) := by
  unfold stepq
  rw [Nat.mod_mod_of_dvd _ hq]
  have e1 : d % M % q = d % q % q := by rw [Nat.mod_mod_of_dvd _ hq, Nat.mod_mod]
  have e2 : x % q = x % q % q := (Nat.mod_mod _ _).symm
  have H := (((Nat.ModEq.mul (e1 : Nat.ModEq q (d % M) (d % q))
    (e2 : Nat.ModEq q x (x % q))).add (h1 : Nat.ModEq q (M - 1) (q - 1))).mul
    (hm : Nat.ModEq q I m))
  exact H

theorem tup_adv (d x : ℕ) : tup (advM d x) = advance d (tup x) := by
  simp only [tup, advM, advance, Prod.mk.injEq]
  exact ⟨stepq_mod (by decide) (by decide) (by decide) d x,
    stepq_mod (by decide) (by decide) (by decide) d x,
    stepq_mod (by decide) (by decide) (by decide) d x,
    stepq_mod (by decide) (by decide) (by decide) d x,
    stepq_mod (by decide) (by decide) (by decide) d x,
    stepq_mod (by decide) (by decide) (by decide) d x⟩

theorem mod_ne_of_live {x q : ℕ} (h : liveM x = true) (hq : q ∣ Mq) (hq1 : q ≠ 1) :
    x % q ≠ 0 := by
  intro h0
  have hg : q ∣ Nat.gcd x Mq := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) hq
  simp only [liveM, beq_iff_eq] at h
  rw [h] at hg
  exact hq1 (Nat.dvd_one.mp hg)

theorem live_tup {x : ℕ} (h : liveM x = true) : live (tup x) = true := by
  have h3 := mod_ne_of_live (q := 3) h (by decide) (by decide)
  have h5 := mod_ne_of_live (q := 5) h (by decide) (by decide)
  have h11 := mod_ne_of_live (q := 11) h (by decide) (by decide)
  have h13 := mod_ne_of_live (q := 13) h (by decide) (by decide)
  have h19 := mod_ne_of_live (q := 19) h (by decide) (by decide)
  have h29 := mod_ne_of_live (q := 29) h (by decide) (by decide)
  simp [live, tup, h3, h5, h11, h13, h19, h29]

theorem reduced_tup (x : ℕ) : reduced (tup x) = true := by
  dsimp only [reduced, tup]
  simp only [decide_eq_true (Nat.mod_lt x (by norm_num : (0:ℕ) < 3)),
    decide_eq_true (Nat.mod_lt x (by norm_num : (0:ℕ) < 5)),
    decide_eq_true (Nat.mod_lt x (by norm_num : (0:ℕ) < 11)),
    decide_eq_true (Nat.mod_lt x (by norm_num : (0:ℕ) < 13)),
    decide_eq_true (Nat.mod_lt x (by norm_num : (0:ℕ) < 19)),
    decide_eq_true (Nat.mod_lt x (by norm_num : (0:ℕ) < 29)), Bool.and_self]

theorem tup_base {x : ℕ} (hx : x < Mq) (h : tup x = base) : x = bM := by
  simp only [tup, base, Prod.mk.injEq] at h
  obtain ⟨h3, h5, h11, h13, h19, h29⟩ := h
  have d3 : 3 ∣ x + 1 := by rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h3]
  have d5 : 5 ∣ x + 1 := by rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h5]
  have d11 : 11 ∣ x + 1 := by rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h11]
  have d13 : 13 ∣ x + 1 := by rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h13]
  have d19 : 19 ∣ x + 1 := by rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h19]
  have d29 : 29 ∣ x + 1 := by rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h29]
  have hall : 3 * 5 * 11 * 13 * 19 * 29 ∣ x + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
          (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
            (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d3 d5) d11) d13) d19) d29
  clear h3 h5 h11 h13 h19 h29 d3 d5 d11 d13 d19 d29
  obtain ⟨c, hc⟩ := hall
  simp only [Mq] at hx
  simp only [bM]
  have : c = 1 := by omega
  omega

theorem adv_back (d x : ℕ) : ((2 * advM d x + 1 : ℕ) : ZMod Mq) = ((d * x : ℕ) : ZMod Mq) := by
  have h2 : (2 * (I2 : ZMod Mq)) = 1 := by decide
  have hM : ((Mq : ℕ) : ZMod Mq) = 0 := ZMod.natCast_self _
  unfold advM stepq
  push_cast [ZMod.natCast_mod]
  rw [Nat.cast_sub (by norm_num : 1 ≤ Mq)]
  push_cast
  linear_combination ((d : ZMod Mq) * (x : ZMod Mq) + ((Mq : ℕ) : ZMod Mq) - 1) * h2 + hM

theorem unit_neM {x : ℕ} (hx : x < Mq) (hb : x ≠ bM) : advM 1 x ≠ bM := by
  intro h
  have e := adv_back 1 x
  rw [h] at e
  have e2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp e
  simp only [Mq, bM] at e2 hx hb
  omega

theorem advM_lt (d x : ℕ) : advM d x < Mq := Nat.mod_lt _ (by norm_num)

theorem stepM {P P' d : ℕ} (h : 2 * P' + 1 = d * P) : advM d (P % Mq) = P' % Mq := by
  haveI : NeZero Mq := ⟨by norm_num⟩
  have H := step_val (q := Mq) I2 (by decide) d (P : ZMod Mq) (P' : ZMod Mq)
    (by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod Mq) h)
  simpa [ZMod.val_natCast, advM] using H

theorem liveM_of {P : ℕ} (h : Nat.Coprime P Mq) : liveM (P % Mq) = true := by
  unfold liveM
  rw [← Nat.gcd_rec, Nat.gcd_comm, Nat.Coprime.gcd_eq_one h]
  rfl

/-- Unit steps from `x` until it dies: no state on the way has a step by `R` to `bM`. -/
def tailM (R : ℕ) : ℕ → ℕ → Bool
  | 0, x => !(liveM x) || (x == bM && !(advM R x == bM))
  | n + 1, x => !(liveM x) || (if x == bM then !(advM R x == bM)
      else (!(advM R x == bM) && tailM R n (advM 1 x)))

theorem unit_baseM : advM 1 bM = bM := by decide

theorem tail_now {R n x : ℕ} (h : tailM R n x = true) (hl : liveM x = true) :
    advM R x ≠ bM := by
  cases n with
  | zero =>
    simp [tailM, hl] at h
    exact h.2
  | succ n =>
    by_cases hb : x = bM
    · simp_all [tailM]
    · simp_all [tailM]

theorem tail_next {R n x : ℕ} (h : tailM R n x = true) (hl : liveM x = true) :
    ∃ m, tailM R m (advM 1 x) = true := by
  by_cases hb : x = bM
  · subst hb
    rw [unit_baseM]
    exact ⟨n, h⟩
  · cases n with
    | zero => simp [tailM, hl, hb] at h
    | succ n =>
      simp [tailM, hl, hb] at h
      exact ⟨n, h.2⟩

def _root_.BlockK3A.Common.Tree.allk : Tree → (ℕ → Bool) → Bool
  | .z, _ => true
  | .n c l r, f => f c && l.allk f && r.allk f

theorem _root_.BlockK3A.Common.Tree.allk_mem (t : Tree) : ∀ (f : ℕ → Bool) (k : ℕ),
    t.allk f = true → t.memk k = true → f k = true := by
  induction t with
  | z => intro f k _ h; simp [Tree.memk] at h
  | n c l r ihl ihr =>
      intro f k ha h
      simp only [Tree.allk, Bool.and_eq_true] at ha
      simp only [Tree.memk] at h
      split at h
      · exact ihl f k ha.1.2 h
      · split at h
        · exact ihr f k ha.2 h
        · have hk : k = c := by omega
          subst hk
          exact ha.1.1

/-- Search tree from codes of unused products to (exponents, residue table). -/
inductive Grp where
  | z : Grp
  | n : ℕ → List ℕ → Tree → Grp → Grp → Grp

def Grp.find : Grp → ℕ → Option (List ℕ × Tree)
  | .z, _ => none
  | .n c e t l r, k => if k < c then l.find k else if c < k then r.find k else some (e, t)

def Grp.allg : Grp → (List ℕ → Tree → Bool) → Bool
  | .z, _ => true
  | .n _ e t l r, f => f e t && l.allg f && r.allg f

theorem Grp.allg_find : ∀ (g : Grp) (f : List ℕ → Tree → Bool) (k : ℕ) (e : List ℕ) (t : Tree),
    g.allg f = true → g.find k = some (e, t) → f e t = true
  | .z, _, _, _, _, _, h => by simp [Grp.find] at h
  | .n c e' t' l r, f, k, e, t, ha, h => by
    simp only [Grp.allg, Bool.and_eq_true] at ha
    simp only [Grp.find] at h
    split_ifs at h with h1 h2
    · exact Grp.allg_find l f k e t ha.1.2 h
    · exact Grp.allg_find r f k e t ha.2 h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ha.1.1

theorem Grp.allg_of {f : List ℕ → Tree → Bool} {c : ℕ} {e : List ℕ} {t : Tree} {l r : Grp}
    (h0 : f e t = true) (hl : l.allg f = true) (hr : r.allg f = true) :
    (Grp.n c e t l r).allg f = true := by
  simp only [Grp.allg, h0, hl, hr, Bool.and_self]

/-- Mixed-radix code of an exponent list (radices `n + 1`). -/
def codeOf : List ℕ → List ℕ → ℕ
  | n :: ns, f :: fs => f + (n + 1) * codeOf ns fs
  | _, _ => 0

/-- One step from a state with one multiplier other than one already used. -/
def transM (R : ℕ) (t : Tree) (d x : ℕ) : Bool :=
  !(liveM (advM d x)) || (if d == 1 then t.memk (advM d x)
    else if R / d == 1 then !(advM d x == bM)
    else tailM (R / d) 29 (advM d x))

def rowOK (ps : List ℕ) (e : List ℕ) (t : Tree) : Bool :=
  (e.length == ps.length) && (ppProd (ps.zip e) != 1) &&
    (gen (ps.zip e)).all fun d => t.allk fun x => transM (ppProd (ps.zip e)) t d x

def initOK (ps NE : List ℕ) (N : ℕ) (G : Grp) : Bool :=
  (NE.length == ps.length) && (ppProd (ps.zip NE) == N) &&
    (genE (ps.zip NE)).all fun df => df.1 == 1 || !(liveM (advM df.1 bM)) ||
      (if N / df.1 == 1 then !(advM df.1 bM == bM) else
        match G.find (codeOf NE (List.zipWith (· - ·) NE df.2)) with
        | some (e, t) => (ppProd (ps.zip e) == N / df.1) && t.memk (advM df.1 bM)
        | none => false)

/-- The walk invariant after `c` multipliers other than one. -/
def inv (ps : List ℕ) (N : ℕ) (G : Grp) (c R x : ℕ) : Prop :=
  if c = 0 then R = N ∧ x = bM
  else if c = 1 then (R = 1 ∧ x ≠ bM) ∨
    (∃ k e t, G.find k = some (e, t) ∧ ppProd (ps.zip e) = R ∧ t.memk x = true)
  else if c = 2 then (R = 1 ∧ x ≠ bM) ∨ (R ≠ 1 ∧ ∃ n, tailM R n x = true)
  else R ≠ 1 ∨ x ≠ bM

theorem row_use {ps : List ℕ} {G : Grp} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (hrows : G.allg (rowOK ps) = true)
    {k : ℕ} {e : List ℕ} {t : Tree} (hf : G.find k = some (e, t)) {x : ℕ}
    (hm : t.memk x = true) {d : ℕ} (hdiv : d ∣ ppProd (ps.zip e)) :
    ppProd (ps.zip e) ≠ 1 ∧ transM (ppProd (ps.zip e)) t d x = true := by
  have hrow := Grp.allg_find G _ k e t hrows hf
  simp only [rowOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hrow
  obtain ⟨⟨hlen, h1⟩, hall⟩ := hrow
  have hmem : d ∈ gen (ps.zip e) :=
    gen_complete _ (zip_prime hps) (zip_nodup (e := e) hnd (by omega)) d hdiv
  exact ⟨h1, Tree.allk_mem t _ x (List.all_eq_true.mp hall d hmem) hm⟩

theorem inv_step {ps NE : List ℕ} {N : ℕ} {G : Grp}
    (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (hinit : initOK ps NE N G = true)
    (hrows : G.allg (rowOK ps) = true)
    {c R d x : ℕ} (h : inv ps N G c R x) (hxM : x < Mq)
    (hlx : liveM x = true) (hdiv : d ∣ R) (hdpos : 0 < d)
    (hlive : liveM (advM d x) = true)
    (hc : (c + if d = 1 then 0 else 1) ≤ 3) :
    inv ps N G (c + if d = 1 then 0 else 1) (R / d) (advM d x) := by
  obtain ⟨k, rfl⟩ := hdiv
  rw [Nat.mul_div_cancel_left k hdpos]
  by_cases hd1 : d = 1
  · subst hd1
    simp only [one_mul] at h
    simp only [if_true, add_zero, one_mul] at hc ⊢
    rcases c with _ | _ | _ | c
    · simp only [inv, if_true] at h ⊢
      obtain ⟨h1, rfl⟩ := h
      exact ⟨h1, unit_baseM⟩
    · simp only [inv, one_ne_zero, if_false, if_true] at h ⊢
      rcases h with ⟨h1, hb⟩ | ⟨j, e, t, hf, hR, hm⟩
      · exact Or.inl ⟨h1, unit_neM hxM hb⟩
      · refine Or.inr ⟨j, e, t, hf, hR, ?_⟩
        have H := (row_use hps hnd hrows hf hm (hR ▸ one_dvd k)).2
        simpa [transM, hlive] using H
    · simp only [inv, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, if_true] at h ⊢
      rcases h with ⟨h1, hb⟩ | ⟨h1, n, hn⟩
      · exact Or.inl ⟨h1, unit_neM hxM hb⟩
      · exact Or.inr ⟨h1, tail_next hn hlx⟩
    · have h3 : c + 1 + 1 + 1 ≠ 0 := by omega
      have h4 : c + 1 + 1 + 1 ≠ 1 := by omega
      have h5 : c + 1 + 1 + 1 ≠ 2 := by omega
      simp only [inv, h3, h4, h5, if_false] at h ⊢
      rcases h with h1 | hb
      · exact Or.inl h1
      · exact Or.inr (unit_neM hxM hb)
  · simp only [hd1, if_false] at hc ⊢
    rcases c with _ | _ | _ | c
    · simp only [inv, if_true] at h
      obtain ⟨hN, rfl⟩ := h
      simp only [zero_add, inv, one_ne_zero, if_false, if_true]
      have hinit' := hinit
      simp only [initOK, Bool.and_eq_true, beq_iff_eq] at hinit'
      obtain ⟨⟨hlen, hpp⟩, hall⟩ := hinit'
      obtain ⟨fs, hmem⟩ := genE_complete _ (zip_prime hps) (zip_nodup (e := NE) hnd (by omega)) d
        (by rw [hpp, ← hN]; exact ⟨k, rfl⟩)
      have H := List.all_eq_true.mp hall _ hmem
      have hq : d * k / d = k := Nat.mul_div_cancel_left k hdpos
      rw [← hN, hq] at H
      by_cases hk1 : k = 1
      · simp [hd1, hlive, hk1] at H
        exact Or.inl ⟨hk1, H⟩
      · refine Or.inr ?_
        revert H
        cases hG : G.find (codeOf NE (List.zipWith (· - ·) NE fs)) with
        | none => simp [hd1, hlive, hk1]
        | some v =>
          rcases v with ⟨e, t⟩
          intro H
          simp [hd1, hlive, hk1] at H
          exact ⟨_, e, t, hG, H.1, H.2⟩
    · simp only [inv, one_ne_zero, if_false, if_true] at h
      have h2 : 1 + 1 = 2 := rfl
      simp only [h2, inv, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, if_true]
      rcases h with ⟨h1, _⟩ | ⟨j, e, t, hf, hR, hm⟩
      · exact absurd (Nat.eq_one_of_mul_eq_one_right h1) hd1
      · have H := (row_use hps hnd hrows hf hm (hR ▸ Dvd.intro k rfl)).2
        rw [hR] at H
        have hq : d * k / d = k := Nat.mul_div_cancel_left k hdpos
        by_cases hk1 : k = 1
        · simp [transM, hlive, hd1, hq, hk1, Nat.div_self hdpos] at H
          exact Or.inl ⟨hk1, H⟩
        · simp [transM, hlive, hd1, hq, hk1] at H
          exact Or.inr ⟨hk1, 29, H⟩
    · simp only [inv, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, if_true] at h
      have h3 : 0 + 1 + 1 + 1 = 3 := rfl
      simp only [h3, inv, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false]
      have h32 : (3 : ℕ) ≠ 2 := by decide
      simp only [h32, if_false]
      rcases h with ⟨h1, _⟩ | ⟨_, n, hn⟩
      · exact absurd (Nat.eq_one_of_mul_eq_one_right h1) hd1
      · by_cases hk1 : k = 1
        · subst hk1
          rw [mul_one] at hn
          exact Or.inr (tail_now hn hlx)
        · exact Or.inl hk1
    · omega

theorem inv_final {ps : List ℕ} {N : ℕ} {G : Grp} {c : ℕ} (hN : N ≠ 1) (hc : c ≤ 3)
    (hrows : G.allg (rowOK ps) = true) : ¬ inv ps N G c 1 bM := by
  intro h
  rcases c with _ | _ | _ | _ | c
  · simp only [inv, if_true] at h
    exact hN h.1.symm
  · simp only [inv, one_ne_zero, if_false, if_true] at h
    rcases h with ⟨_, h⟩ | ⟨k, e, t, hf, hR, _⟩
    · exact h rfl
    · have hrow := Grp.allg_find G _ k e t hrows hf
      simp only [rowOK, Bool.and_eq_true, bne_iff_ne] at hrow
      exact hrow.1.2 hR
  · simp [inv] at h
  · simp [inv] at h
  · omega

theorem total_ne_one (r : ℕ) : 2 ^ r + 1 ≠ 1 := by simp

end K3

open K3

theorem quietBlockG {r : ℕ} (d : Fin r → ℕ) (hK : (univ.filter (fun i => d i ≠ 1)).card ≤ 3) :
    ∃ t : ℕ, t < 4 ∧ ∀ i : Fin r, d i ≠ 1 → i.val / 27 ≠ t := by
  let used := (univ.filter (fun i : Fin r => d i ≠ 1)).image (fun i => i.val / 27)
  have size : used.card ≤ 3 := Finset.card_image_le.trans hK
  by_contra! h
  have sub : Finset.range 4 ⊆ used := by
    intro t ht
    obtain ⟨i, hi, hit⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hit⟩
  have := Finset.card_le_card sub
  simp at this
  omega

theorem obstructionG {r : ℕ} [NeZero r] (hr : 108 ≤ r) (ps NE : List ℕ) (G : Grp)
    (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) (hinit : initOK ps NE (2 ^ r + 1) G = true)
    (hrows : G.allg (rowOK ps) = true) : MultiplierTestM r := by
  intro P d hcop hrec hprod hK
  obtain ⟨t, ht, hquiet⟩ := quietBlockG d hK
  let s : Fin r := ⟨27*t, by omega⟩
  let idx (j : ℕ) : Fin r := ⟨(27*t+j)%r, Nat.mod_lt _ (NeZero.pos r)⟩
  have quiet (j : ℕ) (hj : j < 27) : d (idx j) = 1 := by
    by_contra hne
    have hh := hquiet (idx j) hne
    have v : (idx j).val = 27*t+j := Nat.mod_eq_of_lt (by omega)
    rw [v] at hh
    omega
  let X (i : ℕ) : ℕ := P (idx i) % Mq
  have hl (i : ℕ) : liveM (X i) = true := liveM_of (hcop _)
  have hxM (i : ℕ) : X i < Mq := Nat.mod_lt _ (by norm_num)
  have step (i : ℕ) : X (i+1) = advM (d (idx i)) (X i) := by
    have succ_idx : idx (i+1) = idx i + 1 := by
      apply Fin.ext
      show (27*t+(i+1))%r = (idx i + 1).val
      rw [Fin.val_add, Fin.val_one']
      show _ = ((27*t+i)%r + 1 % r) % r
      rw [← Nat.add_mod, Nat.add_assoc]
    simp only [X, succ_idx]
    exact (stepM (hrec (idx i))).symm
  have seed : X 0 = bM := by
    apply tup_base (hxM 0)
    apply unitRun_base _ (reduced_tup _)
    apply unitRun_sound (fun i => tup (X i)) 27 (fun i => live_tup (hl i))
    intro j hj
    show tup (X (j+1)) = advance 1 (tup (X j))
    rw [step j, quiet j hj, tup_adv]
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k r, d (idx j)
  have rzero : rem 0 = 2 ^ r + 1 := by
    change (∏ j ∈ Finset.Ico 0 r, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin r, d (s+j) := by rfl
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  let cnt (k : ℕ) := ((Finset.range k).filter (fun j => d (idx j) ≠ 1)).card
  have cnt_succ (k : ℕ) : cnt (k+1) = cnt k + if d (idx k) = 1 then 0 else 1 := by
    simp only [cnt, Finset.range_add_one, Finset.filter_insert]
    by_cases h1 : d (idx k) = 1
    · simp [h1]
    · rw [if_pos h1, Finset.card_insert_of_notMem (by simp)]
      simp [h1]
  have cnt_le (k : ℕ) (hk : k ≤ r) : cnt k ≤ 3 := by
    refine le_trans (Finset.card_le_card_of_injOn idx ?_ ?_) hK
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, hj.2⟩
    · intro j hj j' hj' h
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj hj'
      have hv := congrArg Fin.val h
      change (27*t+j)%r = (27*t+j')%r at hv
      have hm := Nat.ModEq.add_left_cancel' (27*t) (hv : Nat.ModEq r (27*t+j) (27*t+j'))
      have hk1 : j < r := by omega
      have hk2 : j' < r := by omega
      unfold Nat.ModEq at hm
      rwa [Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk2] at hm
  have trace (k : ℕ) (hk : k ≤ r) : inv ps (2 ^ r + 1) G (cnt k) (rem k) (X k) := by
    induction k with
    | zero =>
      have h0 : cnt 0 = 0 := by simp [cnt]
      rw [h0, rzero, seed]
      simp [inv]
    | succ k ih =>
      have hk' : k < r := by omega
      have eq : rem k = d (idx k) * rem (k+1) := Finset.prod_eq_prod_Ico_succ_bot hk' _
      have dpos : 0 < d (idx k) := by
        by_contra! hz
        have hzero := Finset.prod_eq_zero (Finset.mem_univ (idx k)) (Nat.eq_zero_of_le_zero hz)
        rw [hprod] at hzero
        exact (Nat.add_one_ne_zero _ : 2 ^ r + 1 ≠ 0) hzero
      have hd : d (idx k) ∣ rem k := ⟨_,eq⟩
      have hl' : liveM (advM (d (idx k)) (X k)) = true := by rw [← step k]; exact hl _
      have hc : cnt k + (if d (idx k) = 1 then 0 else 1) ≤ 3 := by
        rw [← cnt_succ]; exact cnt_le _ hk
      have h := inv_step hps hnd hinit hrows (ih (by omega)) (hxM k) (hl k)
        hd dpos hl' hc
      rwa [← cnt_succ, eq, Nat.mul_div_cancel_left _ dpos, ← step k] at h
  have last := trace r (by omega)
  have endx : X r = X 0 := by simp [X, idx, Nat.add_mod_right]
  have endr : rem r = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact inv_final (total_ne_one r) (cnt_le r le_rfl) hrows last



namespace Case201

private abbrev ps : List ℕ := [3, 2011, 9649, 6324667, 7327657, 6713103182899, 59151549118532676874448563]
private abbrev NE : List ℕ := [2, 1, 1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^201+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 9 [0, 1, 1, 0, 0, 0, 0] (.n 1038976 .z .z) (.n 5 [2, 1, 0, 0, 0, 0, 0] (.n 290516 .z .z) (.n 2 [2, 0, 0, 0, 0, 0, 0] (.n 372551 .z .z) (.n 1 [1, 0, 0, 0, 0, 0, 0] (.n 1117654 .z .z) .z .z) (.n 3 [0, 1, 0, 0, 0, 0, 0] (.n 250858 .z .z) .z .z)) (.n 8 [2, 0, 1, 0, 0, 0, 0] (.n 907661 (.n 633428 .z .z) .z) (.n 6 [0, 0, 1, 0, 0, 0, 0] (.n 973276 .z .z) .z .z) .z)) (.n 21 [0, 1, 1, 1, 0, 0, 0] (.n 258454 .z .z) (.n 16 [1, 1, 0, 1, 0, 0, 0] (.n 9673 .z .z) (.n 14 [2, 0, 0, 1, 0, 0, 0] (.n 803069 (.n 515084 (.n 424244 .z .z) (.n 574994 .z .z)) (.n 878444 (.n 848489 .z .z) (.n 1030169 .z .z))) .z .z) (.n 19 [1, 0, 1, 1, 0, 0, 0] (.n 300031 .z .z) .z .z)) (.n 28 [1, 1, 0, 0, 1, 0, 0] (.n 603313 .z .z) (.n 25 [1, 0, 0, 0, 1, 0, 0] (.n 639178 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 41 [2, 1, 0, 1, 1, 0, 0] (.n 903746 (.n 625598 .z .z) .z) (.n 36 [0, 0, 0, 1, 1, 0, 0] (.n 153151 .z .z) (.n 33 [0, 1, 1, 0, 1, 0, 0] (.n 501289 .z .z) (.n 31 [1, 0, 1, 0, 1, 0, 0] (.n 766846 .z .z) .z .z) (.n 34 [1, 1, 1, 0, 1, 0, 0] (.n 561061 .z .z) .z .z)) (.n 39 [0, 1, 0, 1, 1, 0, 0] (.n 902806 .z .z) (.n 38 [2, 0, 0, 1, 1, 0, 0] (.n 542303 (.n 271151 .z .z) .z) .z .z) .z)) (.n 45 [0, 1, 1, 1, 1, 0, 0] (.n 83263 .z .z) (.n 44 [2, 0, 1, 1, 1, 0, 0] (.n 876341 .z .z) (.n 42 [0, 0, 1, 1, 1, 0, 0] (.n 795703 .z .z) .z .z) .z) (.n 48 [0, 0, 0, 0, 0, 1, 0] (.n 134716 .z .z) (.n 46 [1, 1, 1, 1, 1, 0, 0] (.n 27754 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 59 [2, 1, 1, 0, 0, 1, 0] (.n 665111 .z .z) (.n 55 [1, 0, 1, 0, 0, 1, 0] (.n 84154 .z .z) (.n 53 [2, 1, 0, 0, 0, 1, 0] (.n 1167401 (.n 1152908 .z .z) .z) (.n 51 [0, 1, 0, 0, 0, 1, 0] (.n 921016 .z .z) .z .z) (.n 54 [0, 0, 1, 0, 0, 1, 0] (.n 252463 .z .z) .z .z)) (.n 57 [0, 1, 1, 0, 0, 1, 0] (.n 76528 .z .z) (.n 56 [2, 0, 1, 0, 0, 1, 0] (.n 815981 .z .z) .z .z) .z)) (.n 64 [1, 1, 0, 1, 0, 1, 0] (.n 415471 .z .z) (.n 61 [1, 0, 0, 1, 0, 1, 0] (.n 1095316 .z .z) (.n 60 [0, 0, 0, 1, 0, 1, 0] (.n 922159 .z .z) .z .z) .z) (.n 72 [0, 0, 0, 0, 1, 1, 0] (.n 100024 .z .z) (.n 68 [2, 0, 1, 1, 0, 1, 0] (.n 373064 (.n 238259 (.n 119129 (.n 59564 .z .z) .z) (.n 310364 .z .z)) (.n 746129 (.n 620729 (.n 476519 .z .z) .z) (.n 777479 .z .z))) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 85 [1, 0, 0, 1, 1, 1, 0] (.n 1014544 .z .z) (.n 82 [1, 1, 1, 0, 1, 1, 0] (.n 629638 .z .z) (.n 79 [1, 0, 1, 0, 1, 1, 0] (.n 393478 .z .z) (.n 76 [1, 1, 0, 0, 1, 1, 0] (.n 441586 .z .z) .z .z) (.n 80 [2, 0, 1, 0, 1, 1, 0] (.n 65579 (.n 32789 (.n 16394 .z .z) .z) (.n 131159 .z .z)) .z .z)) (.n 84 [0, 0, 0, 1, 1, 1, 0] (.n 679843 .z .z) (.n 83 [2, 1, 1, 0, 1, 1, 0] (.n 104939 (.n 52469 .z .z) (.n 209879 .z .z)) .z .z) .z)) (.n 89 [2, 1, 0, 1, 1, 1, 0] (.n 430571 .z .z) (.n 88 [1, 1, 0, 1, 1, 1, 0] (.n 109819 .z .z) (.n 87 [0, 1, 0, 1, 1, 1, 0] (.n 329458 .z .z) .z .z) .z) (.n 92 [2, 0, 1, 1, 1, 1, 0] (.n 273593 .z .z) (.n 90 [0, 0, 1, 1, 1, 1, 0] (.n 98551 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 108 [0, 0, 0, 1, 0, 0, 1] (.n 376858 .z .z) (.n 103 [1, 0, 1, 0, 0, 0, 1] (.n 1153903 .z .z) (.n 97 [1, 0, 0, 0, 0, 0, 1] (.n 563971 .z .z) (.n 96 [0, 0, 0, 0, 0, 0, 1] (.n 510019 .z .z) .z .z) (.n 100 [1, 1, 0, 0, 0, 0, 1] (.n 365251 .z .z) .z .z)) (.n 106 [1, 1, 1, 0, 0, 0, 1] (.n 1174828 .z .z) (.n 104 [2, 0, 1, 0, 0, 0, 1] (.n 1177229 (.n 1172564 .z .z) .z) .z .z) .z)) (.n 116 [2, 0, 1, 1, 0, 0, 1] (.n 849083 .z .z) (.n 111 [0, 1, 0, 1, 0, 0, 1] (.n 1150933 .z .z) (.n 110 [2, 0, 0, 1, 0, 0, 1] (.n 1092446 .z .z) .z .z) (.n 112 [1, 1, 0, 1, 0, 0, 1] (.n 383644 .z .z) .z .z)) (.n 121 [1, 0, 0, 0, 1, 0, 1] (.n 673459 .z .z) (.n 120 [0, 0, 0, 0, 1, 0, 1] (.n 838483 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 131 [2, 1, 1, 0, 1, 0, 1] (.n 672536 (.n 163178 .z .z) .z) (.n 126 [0, 0, 1, 0, 1, 0, 1] (.n 993961 .z .z) (.n 124 [1, 1, 0, 0, 1, 0, 1] (.n 675619 .z .z) (.n 123 [0, 1, 0, 0, 1, 0, 1] (.n 844963 .z .z) .z .z) (.n 125 [2, 1, 0, 0, 1, 0, 1] (.n 225206 .z .z) .z .z)) (.n 129 [0, 1, 1, 0, 1, 0, 1] (.n 286711 .z .z) (.n 128 [2, 0, 1, 0, 1, 0, 1] (.n 974471 (.n 767048 .z .z) .z) .z .z) .z)) (.n 137 [2, 1, 0, 1, 1, 0, 1] (.n 995084 (.n 544244 .z .z) (.n 1088489 .z .z)) (.n 136 [1, 1, 0, 1, 1, 0, 1] (.n 621463 .z .z) (.n 133 [1, 0, 0, 1, 1, 0, 1] (.n 500083 .z .z) .z .z) .z) (.n 139 [1, 0, 1, 1, 1, 0, 1] (.n 1158061 .z .z) (.n 138 [0, 0, 1, 1, 1, 0, 1] (.n 1110394 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 154 [1, 1, 1, 0, 0, 1, 1] (.n 447346 .z .z) (.n 149 [2, 1, 0, 0, 0, 1, 1] (.n 843209 (.n 421604 .z .z) .z) (.n 146 [2, 0, 0, 0, 0, 1, 1] (.n 1019384 (.n 856874 .z .z) (.n 1100639 .z .z)) (.n 142 [1, 1, 1, 1, 1, 0, 1] (.n 801631 .z .z) .z .z) (.n 148 [1, 1, 0, 0, 0, 1, 1] (.n 165838 .z .z) .z .z)) (.n 153 [0, 1, 1, 0, 0, 1, 1] (.n 160144 .z .z) (.n 151 [1, 0, 1, 0, 0, 1, 1] (.n 191716 .z .z) .z .z) .z)) (.n 162 [0, 0, 1, 1, 0, 1, 1] (.n 950743 .z .z) (.n 161 [2, 1, 0, 1, 0, 1, 1] (.n 562043 .z .z) (.n 156 [0, 0, 0, 1, 0, 1, 1] (.n 1036936 .z .z) .z .z) .z) (.n 165 [0, 1, 1, 1, 0, 1, 1] (.n 118603 .z .z) (.n 164 [2, 0, 1, 1, 0, 1, 1] (.n 1156211 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g7 : Grp :=
  (.n 180 [0, 0, 0, 1, 1, 1, 1] (.n 141604 .z .z) (.n 176 [2, 0, 1, 0, 1, 1, 1] (.n 324326 .z .z) (.n 171 [0, 1, 0, 0, 1, 1, 1] (.n 191146 .z .z) (.n 170 [2, 0, 0, 0, 1, 1, 1] (.n 950333 (.n 475166 .z .z) .z) .z .z) (.n 173 [2, 1, 0, 0, 1, 1, 1] (.n 995531 (.n 809168 .z .z) .z) .z .z)) (.n 178 [1, 1, 1, 0, 1, 1, 1] (.n 1150054 .z .z) (.n 177 [0, 1, 1, 0, 1, 1, 1] (.n 1086373 .z .z) .z .z) .z)) (.n 187 [1, 0, 1, 1, 1, 1, 1] (.n 1178878 .z .z) (.n 184 [1, 1, 0, 1, 1, 1, 1] (.n 1167421 .z .z) (.n 183 [0, 1, 0, 1, 1, 1, 1] (.n 1138474 .z .z) .z .z) .z) (.n 190 [1, 1, 1, 1, 1, 1, 1] (.n 1181893 .z .z) (.n 188 [2, 0, 1, 1, 1, 1, 1] (.n 1180889 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 95 [2, 1, 1, 1, 1, 1, 0] (.n 232283 (.n 116141 .z .z) .z) (.n 50 [2, 0, 0, 0, 0, 1, 0] (.n 992396 (.n 802898 .z .z) .z) (.n 29 [2, 1, 0, 0, 1, 0, 0] (.n 345749 (.n 201104 .z .z) (.n 691499 .z .z)) g0 g1) (.n 75 [0, 1, 0, 0, 1, 1, 0] (.n 142864 .z .z) g2 g3)) (.n 141 [0, 1, 1, 1, 1, 0, 1] (.n 41104 .z .z) (.n 122 [2, 0, 0, 0, 1, 0, 1] (.n 224486 .z .z) g4 g5) (.n 168 [0, 0, 0, 0, 1, 1, 1] (.n 279736 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowOK ps [2, 1, 1, 1, 1, 1, 0] (.n 232283 (.n 116141 .z .z) .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [2, 0, 0, 0, 0, 1, 0] (.n 992396 (.n 802898 .z .z) .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [2, 1, 0, 0, 1, 0, 0] (.n 345749 (.n 201104 .z .z) (.n 691499 .z .z)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [0, 1, 0, 0, 1, 1, 0] (.n 142864 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [0, 1, 1, 1, 1, 0, 1] (.n 41104 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [2, 0, 0, 0, 1, 0, 1] (.n 224486 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [0, 0, 0, 0, 1, 1, 1] (.n 279736 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 c_g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 201 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 201)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case201


namespace Case203

private abbrev ps : List ℕ := [3, 43, 59, 3033169, 596834617, 3692022713, 252715814615565962418688965855731]
private abbrev NE : List ℕ := [1, 1, 1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^203+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 8 [0, 0, 0, 1, 0, 0, 0] (.n 151054 .z .z) (.n 5 [1, 0, 1, 0, 0, 0, 0] (.n 296126 .z .z) (.n 4 [0, 0, 1, 0, 0, 0, 0] (.n 888379 .z .z) .z .z) (.n 6 [0, 1, 1, 0, 0, 0, 0] (.n 213061 .z .z) .z .z)) (.n 13 [1, 0, 1, 1, 0, 0, 0] (.n 915653 (.n 457826 .z .z) .z) (.n 10 [0, 1, 0, 1, 0, 0, 0] (.n 553231 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 26 [0, 1, 0, 1, 1, 0, 0] (.n 80299 .z .z) (.n 21 [1, 0, 1, 0, 1, 0, 0] (.n 1048589 (.n 524294 .z .z) .z) (.n 20 [0, 0, 1, 0, 1, 0, 0] (.n 781978 .z .z) .z .z) (.n 23 [1, 1, 1, 0, 1, 0, 0] (.n 931421 .z .z) .z .z)) (.n 31 [1, 1, 1, 1, 1, 0, 0] (.n 661286 (.n 140678 .z .z) .z) (.n 28 [0, 0, 1, 1, 1, 0, 0] (.n 419101 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 36 [0, 0, 1, 0, 0, 1, 0] (.n 570481 .z .z) (.n 34 [0, 1, 0, 0, 0, 1, 0] (.n 68119 .z .z) (.n 33 [1, 0, 0, 0, 0, 1, 0] (.n 976379 .z .z) .z .z) (.n 35 [1, 1, 0, 0, 0, 1, 0] (.n 22706 .z .z) .z .z)) (.n 44 [0, 0, 1, 1, 0, 1, 0] (.n 132958 .z .z) (.n 43 [1, 1, 0, 1, 0, 1, 0] (.n 445613 (.n 222806 .z .z) .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 52 [0, 0, 1, 0, 1, 1, 0] (.n 594754 .z .z) (.n 50 [0, 1, 0, 0, 1, 1, 0] (.n 816058 .z .z) (.n 49 [1, 0, 0, 0, 1, 1, 0] (.n 271853 .z .z) .z .z) .z) (.n 57 [1, 0, 0, 1, 1, 1, 0] (.n 483176 .z .z) (.n 54 [0, 1, 1, 0, 1, 1, 0] (.n 13831 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 70 [0, 1, 1, 0, 0, 0, 1] (.n 829456 .z .z) (.n 65 [1, 0, 0, 0, 0, 0, 1] (.n 973943 (.n 486971 .z .z) .z) (.n 62 [0, 1, 1, 1, 1, 1, 0] (.n 865213 .z .z) .z .z) (.n 67 [1, 1, 0, 0, 0, 0, 1] (.n 80039 (.n 40019 .z .z) (.n 160079 .z .z)) .z .z)) (.n 74 [0, 1, 0, 1, 0, 0, 1] (.n 558886 .z .z) (.n 72 [0, 0, 0, 1, 0, 0, 1] (.n 394219 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 86 [0, 1, 1, 0, 1, 0, 1] (.n 317374 .z .z) (.n 84 [0, 0, 1, 0, 1, 0, 1] (.n 646258 .z .z) (.n 83 [1, 1, 0, 0, 1, 0, 1] (.n 726188 .z .z) .z .z) .z) (.n 91 [1, 1, 0, 1, 1, 0, 1] (.n 499901 .z .z) (.n 90 [0, 1, 0, 1, 1, 0, 1] (.n 317809 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 103 [1, 1, 1, 0, 0, 1, 1] (.n 1001543 (.n 500771 .z .z) .z) (.n 98 [0, 1, 0, 0, 0, 1, 1] (.n 1170844 .z .z) (.n 96 [0, 0, 0, 0, 0, 1, 1] (.n 706723 .z .z) .z .z) (.n 100 [0, 0, 1, 0, 0, 1, 1] (.n 372556 .z .z) .z .z)) (.n 110 [0, 1, 1, 1, 0, 1, 1] (.n 624484 .z .z) (.n 109 [1, 0, 1, 1, 0, 1, 1] (.n 1071644 (.n 563384 .z .z) (.n 1126769 .z .z)) .z .z) .z))

set_option maxRecDepth 100000 in
private def g7 : Grp :=
  (.n 117 [1, 0, 1, 0, 1, 1, 1] (.n 972986 .z .z) (.n 116 [0, 0, 1, 0, 1, 1, 1] (.n 555169 .z .z) (.n 114 [0, 1, 0, 0, 1, 1, 1] (.n 1036603 .z .z) .z .z) .z) (.n 126 [0, 1, 1, 1, 1, 1, 1] (.n 1181893 .z .z) (.n 122 [0, 1, 0, 1, 1, 1, 1] (.n 1181806 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 58 [0, 1, 0, 1, 1, 1, 0] (.n 226111 .z .z) (.n 32 [0, 0, 0, 0, 0, 1, 0] (.n 565348 .z .z) (.n 15 [1, 1, 1, 1, 0, 0, 0] (.n 161819 (.n 80909 (.n 40454 .z .z) .z) (.n 611174 (.n 323639 .z .z) .z)) g0 g1) (.n 46 [0, 1, 1, 1, 0, 1, 0] (.n 222979 .z .z) g2 g3)) (.n 92 [0, 0, 1, 1, 1, 0, 1] (.n 1012876 .z .z) (.n 80 [0, 0, 0, 0, 1, 0, 1] (.n 308611 .z .z) g4 g5) (.n 111 [1, 1, 1, 1, 0, 1, 1] (.n 602126 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowOK ps [0, 1, 0, 1, 1, 1, 0] (.n 226111 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [0, 0, 0, 0, 0, 1, 0] (.n 565348 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [1, 1, 1, 1, 0, 0, 0] (.n 161819 (.n 80909 (.n 40454 .z .z) .z) (.n 611174 (.n 323639 .z .z) .z)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [0, 1, 1, 1, 0, 1, 0] (.n 222979 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [0, 0, 1, 1, 1, 0, 1] (.n 1012876 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [0, 0, 0, 0, 1, 0, 1] (.n 308611 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [1, 1, 1, 1, 0, 1, 1] (.n 602126 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 c_g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 203 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 203)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case203


namespace Case213

private abbrev ps : List ℕ := [3, 5113, 17467, 102241, 56409643, 13952598148481, 203525545766301306933226271929]
private abbrev NE : List ℕ := [2, 1, 1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^213+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 15 [0, 1, 0, 1, 0, 0, 0] (.n 885424 .z .z) (.n 7 [1, 0, 1, 0, 0, 0, 0] (.n 887173 .z .z) (.n 3 [0, 1, 0, 0, 0, 0, 0] (.n 620674 .z .z) (.n 1 [1, 0, 0, 0, 0, 0, 0] (.n 434179 .z .z) .z .z) .z) (.n 12 [0, 0, 0, 1, 0, 0, 0] (.n 517618 .z .z) (.n 10 [1, 1, 1, 0, 0, 0, 0] (.n 638854 .z .z) .z .z) .z)) (.n 22 [1, 1, 1, 1, 0, 0, 0] (.n 93664 .z .z) (.n 21 [0, 1, 1, 1, 0, 0, 0] (.n 280993 .z .z) (.n 19 [1, 0, 1, 1, 0, 0, 0] (.n 239113 .z .z) .z .z) .z) (.n 24 [0, 0, 0, 0, 1, 0, 0] (.n 165349 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 37 [1, 0, 0, 1, 1, 0, 0] (.n 1016446 .z .z) (.n 31 [1, 0, 1, 0, 1, 0, 0] (.n 1123819 .z .z) (.n 30 [0, 0, 1, 0, 1, 0, 0] (.n 1007668 .z .z) (.n 27 [0, 1, 0, 0, 1, 0, 0] (.n 491236 .z .z) .z .z) .z) (.n 36 [0, 0, 0, 1, 1, 0, 0] (.n 685549 .z .z) (.n 33 [0, 1, 1, 0, 1, 0, 0] (.n 447019 .z .z) .z .z) .z)) (.n 45 [0, 1, 1, 1, 1, 0, 0] (.n 654814 .z .z) (.n 43 [1, 0, 1, 1, 1, 0, 0] (.n 1101229 .z .z) (.n 42 [0, 0, 1, 1, 1, 0, 0] (.n 939898 .z .z) .z .z) .z) (.n 46 [1, 1, 1, 1, 1, 0, 0] (.n 1006201 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 58 [1, 1, 1, 0, 0, 1, 0] (.n 469504 .z .z) (.n 52 [1, 1, 0, 0, 0, 1, 0] (.n 847591 .z .z) (.n 50 [2, 0, 0, 0, 0, 1, 0] (.n 302756 .z .z) (.n 49 [1, 0, 0, 0, 0, 1, 0] (.n 908269 .z .z) .z .z) .z) (.n 57 [0, 1, 1, 0, 0, 1, 0] (.n 226618 .z .z) (.n 56 [2, 0, 1, 0, 0, 1, 0] (.n 221609 (.n 110804 .z .z) (.n 443219 .z .z)) .z .z) .z)) (.n 61 [1, 0, 0, 1, 0, 1, 0] (.n 1115434 .z .z) (.n 60 [0, 0, 0, 1, 0, 1, 0] (.n 982513 .z .z) (.n 59 [2, 1, 1, 0, 0, 1, 0] (.n 550466 .z .z) .z .z) .z) (.n 67 [1, 0, 1, 1, 0, 1, 0] (.n 744643 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 75 [0, 1, 0, 0, 1, 1, 0] (.n 394756 .z .z) (.n 71 [2, 1, 1, 1, 0, 1, 0] (.n 958031 .z .z) (.n 70 [1, 1, 1, 1, 0, 1, 0] (.n 510304 .z .z) (.n 69 [0, 1, 1, 1, 0, 1, 0] (.n 349018 .z .z) .z .z) .z) (.n 73 [1, 0, 0, 0, 1, 1, 0] (.n 692371 .z .z) .z .z)) (.n 79 [1, 0, 1, 0, 1, 1, 0] (.n 238624 .z .z) (.n 78 [0, 0, 1, 0, 1, 1, 0] (.n 715873 .z .z) (.n 77 [2, 1, 0, 0, 1, 1, 0] (.n 963113 (.n 481556 .z .z) .z) .z .z) .z) (.n 82 [1, 1, 1, 0, 1, 1, 0] (.n 975751 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 94 [1, 1, 1, 1, 1, 1, 0] (.n 970936 .z .z) (.n 91 [1, 0, 1, 1, 1, 1, 0] (.n 439324 .z .z) (.n 89 [2, 1, 0, 1, 1, 1, 0] (.n 112163 (.n 56081 .z .z) .z) (.n 87 [0, 1, 0, 1, 1, 1, 0] (.n 1009471 .z .z) .z .z) .z) (.n 93 [0, 1, 1, 1, 1, 1, 0] (.n 549019 .z .z) (.n 92 [2, 0, 1, 1, 1, 1, 0] (.n 146441 .z .z) .z .z) .z)) (.n 105 [0, 1, 1, 0, 0, 0, 1] (.n 1169521 .z .z) (.n 103 [1, 0, 1, 0, 0, 0, 1] (.n 973471 .z .z) (.n 96 [0, 0, 0, 0, 0, 0, 1] (.n 291871 .z .z) .z .z) .z) (.n 108 [0, 0, 0, 1, 0, 0, 1] (.n 637831 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 126 [0, 0, 1, 0, 1, 0, 1] (.n 416236 .z .z) (.n 121 [1, 0, 0, 0, 1, 0, 1] (.n 582898 .z .z) (.n 117 [0, 1, 1, 1, 0, 0, 1] (.n 243601 .z .z) (.n 115 [1, 0, 1, 1, 0, 0, 1] (.n 726976 .z .z) .z .z) .z) (.n 124 [1, 1, 0, 0, 1, 0, 1] (.n 615679 .z .z) (.n 123 [0, 1, 0, 0, 1, 0, 1] (.n 665143 .z .z) .z .z) .z)) (.n 138 [0, 0, 1, 1, 1, 0, 1] (.n 1006246 .z .z) (.n 136 [1, 1, 0, 1, 1, 0, 1] (.n 599779 .z .z) (.n 130 [1, 1, 1, 0, 1, 0, 1] (.n 552718 .z .z) .z .z) .z) (.n 142 [1, 1, 1, 1, 1, 0, 1] (.n 158098 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 161 [2, 1, 0, 1, 0, 1, 1] (.n 403289 (.n 201644 .z .z) .z) (.n 150 [0, 0, 1, 0, 0, 1, 1] (.n 559684 .z .z) (.n 148 [1, 1, 0, 0, 0, 1, 1] (.n 1034608 .z .z) (.n 146 [2, 0, 0, 0, 0, 1, 1] (.n 718343 (.n 359171 .z .z) .z) .z .z) .z) (.n 156 [0, 0, 0, 1, 0, 1, 1] (.n 57631 .z .z) (.n 155 [2, 1, 1, 0, 0, 1, 1] (.n 1090883 .z .z) .z .z) .z)) (.n 165 [0, 1, 1, 1, 0, 1, 1] (.n 264031 .z .z) (.n 163 [1, 0, 1, 1, 0, 1, 1] (.n 89656 .z .z) (.n 162 [0, 0, 1, 1, 0, 1, 1] (.n 268969 .z .z) .z .z) .z) (.n 167 [2, 1, 1, 1, 0, 1, 1] (.n 671276 (.n 160658 .z .z) .z) .z .z)))

set_option maxRecDepth 100000 in
private def g7 : Grp :=
  (.n 181 [1, 0, 0, 1, 1, 1, 1] (.n 772873 .z .z) (.n 172 [1, 1, 0, 0, 1, 1, 1] (.n 590644 .z .z) (.n 171 [0, 1, 0, 0, 1, 1, 1] (.n 590038 .z .z) (.n 170 [2, 0, 0, 0, 1, 1, 1] (.n 905054 (.n 628214 (.n 74534 .z .z) .z) (.n 1112684 (.n 1043474 .z .z) .z)) .z .z) .z) (.n 179 [2, 1, 1, 0, 1, 1, 1] (.n 1156334 (.n 1130774 .z .z) (.n 1169114 .z .z)) .z .z)) (.n 188 [2, 0, 1, 1, 1, 1, 1] (.n 1180616 (.n 1179338 .z .z) .z) (.n 183 [0, 1, 0, 1, 1, 1, 1] (.n 1103293 .z .z) (.n 182 [2, 0, 0, 1, 1, 1, 1] (.n 719759 (.n 257624 .z .z) .z) .z .z) .z) (.n 190 [1, 1, 1, 1, 1, 1, 1] (.n 1181893 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 84 [0, 0, 0, 1, 1, 1, 0] (.n 92314 .z .z) (.n 48 [0, 0, 0, 0, 0, 1, 0] (.n 361018 .z .z) (.n 25 [1, 0, 0, 0, 1, 0, 0] (.n 843046 .z .z) g0 g1) (.n 68 [2, 0, 1, 1, 0, 1, 0] (.n 642179 (.n 321089 .z .z) .z) g2 g3)) (.n 144 [0, 0, 0, 0, 0, 1, 1] (.n 555616 .z .z) (.n 114 [0, 0, 1, 1, 0, 0, 1] (.n 999034 .z .z) g4 g5) (.n 169 [1, 0, 0, 0, 1, 1, 1] (.n 223603 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowOK ps [0, 0, 0, 1, 1, 1, 0] (.n 92314 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [0, 0, 0, 0, 0, 1, 0] (.n 361018 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [1, 0, 0, 0, 1, 0, 0] (.n 843046 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [2, 0, 1, 1, 0, 1, 0] (.n 642179 (.n 321089 .z .z) .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [0, 0, 0, 0, 0, 1, 1] (.n 555616 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [0, 0, 1, 1, 0, 0, 1] (.n 999034 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [1, 0, 0, 0, 1, 1, 1] (.n 223603 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 c_g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 213 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 213)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case213


namespace Case217

private abbrev ps : List ℕ := [3, 43, 16233337, 715827883, 140508608590164280225934233098866842745808905947]
private abbrev NE : List ℕ := [1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^217+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 2 [0, 1, 0, 0, 0] (.n 154834 .z .z) .z .z)

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 5 [1, 0, 1, 0, 0] (.n 1137146 (.n 1092398 .z .z) .z) .z .z)

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 10 [0, 1, 0, 1, 0] (.n 803581 .z .z) .z .z)

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 14 [0, 1, 1, 1, 0] (.n 405439 .z .z) .z .z)

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 18 [0, 1, 0, 0, 1] (.n 95668 .z .z) .z .z)

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 23 [1, 1, 1, 0, 1] (.n 200243 (.n 100121 .z .z) .z) .z .z)

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 26 [0, 1, 0, 1, 1] (.n 469789 .z .z) .z .z)

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 17 [1, 0, 0, 0, 1] (.n 189353 (.n 94676 .z .z) .z) (.n 8 [0, 0, 0, 1, 0] (.n 279049 .z .z) (.n 3 [1, 1, 0, 0, 0] (.n 51611 .z .z) g0 g1) (.n 12 [0, 0, 1, 1, 0] (.n 887368 .z .z) g2 g3)) (.n 24 [0, 0, 0, 1, 1] (.n 108733 .z .z) (.n 20 [0, 0, 1, 0, 1] (.n 1011616 .z .z) g4 g5) (.n 30 [0, 1, 1, 1, 1] (.n 1181893 .z .z) g6 .z)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowOK ps [1, 0, 0, 0, 1] (.n 189353 (.n 94676 .z .z) .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [0, 0, 0, 1, 0] (.n 279049 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [1, 1, 0, 0, 0] (.n 51611 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [0, 0, 1, 1, 0] (.n 887368 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [0, 0, 0, 1, 1] (.n 108733 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [0, 0, 1, 0, 1] (.n 1011616 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [0, 1, 1, 1, 1] (.n 1181893 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 rfl)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 217 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 217)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case217


namespace Case219

private abbrev ps : List ℕ := [3, 1753, 9070197542196643, 1795918038741070627, 3278244690156222434135906137]
private abbrev NE : List ℕ := [2, 1, 1, 1, 1]
private abbrev total : ℕ := 2^219+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 2 [2, 0, 0, 0, 0] (.n 1085564 (.n 989234 (.n 566864 .z .z) .z) (.n 1133729 .z .z)) (.n 1 [1, 0, 0, 0, 0] (.n 603913 .z .z) .z .z) (.n 4 [1, 1, 0, 0, 0] (.n 1023799 .z .z) .z .z))

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 7 [1, 0, 1, 0, 0] (.n 405514 .z .z) (.n 6 [0, 0, 1, 0, 0] (.n 34648 .z .z) .z .z) (.n 8 [2, 0, 1, 0, 0] (.n 529136 .z .z) .z .z))

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 16 [1, 1, 0, 1, 0] (.n 233413 .z .z) (.n 12 [0, 0, 0, 1, 0] (.n 714586 .z .z) .z .z) (.n 17 [2, 1, 0, 1, 0] (.n 77804 .z .z) .z .z))

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 21 [0, 1, 1, 1, 0] (.n 909028 .z .z) (.n 20 [2, 0, 1, 1, 0] (.n 609419 (.n 152354 (.n 36944 .z .z) (.n 304709 .z .z)) (.n 924509 (.n 667124 .z .z) .z)) .z .z) .z)

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 24 [0, 0, 0, 0, 1] (.n 673201 .z .z) (.n 23 [2, 1, 1, 1, 0] (.n 1151576 .z .z) .z .z) (.n 26 [2, 0, 0, 0, 1] (.n 956651 (.n 731408 .z .z) .z) .z .z))

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 32 [2, 0, 1, 0, 1] (.n 852149 (.n 633554 (.n 522404 .z .z) .z) (.n 1044809 (.n 907724 .z .z) .z)) (.n 31 [1, 0, 1, 0, 1] (.n 718768 .z .z) .z .z) (.n 33 [0, 1, 1, 0, 1] (.n 477898 .z .z) .z .z))

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 37 [1, 0, 0, 1, 1] (.n 742876 .z .z) (.n 35 [2, 1, 1, 0, 1] (.n 184421 .z .z) .z .z) (.n 41 [2, 1, 0, 1, 1] (.n 808451 (.n 435008 .z .z) .z) .z .z))

set_option maxRecDepth 100000 in
private def g7 : Grp :=
  (.n 46 [1, 1, 1, 1, 1] (.n 1181893 .z .z) (.n 44 [2, 0, 1, 1, 1] (.n 1181456 (.n 1181018 .z .z) .z) .z .z) .z)

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 22 [1, 1, 1, 1, 0] (.n 1090939 .z .z) (.n 9 [0, 1, 1, 0, 0] (.n 629734 .z .z) (.n 5 [2, 1, 0, 0, 0] (.n 1129196 .z .z) g0 g1) (.n 19 [1, 0, 1, 1, 0] (.n 110833 .z .z) g2 g3)) (.n 34 [1, 1, 1, 0, 1] (.n 553264 .z .z) (.n 28 [1, 1, 0, 0, 1] (.n 856153 .z .z) g4 g5) (.n 42 [0, 0, 1, 1, 1] (.n 1174006 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowOK ps [1, 1, 1, 1, 0] (.n 1090939 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [0, 1, 1, 0, 0] (.n 629734 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [2, 1, 0, 0, 0] (.n 1129196 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [1, 0, 1, 1, 0] (.n 110833 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [1, 1, 1, 0, 1] (.n 553264 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [1, 1, 0, 0, 1] (.n 856153 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [0, 0, 1, 1, 1] (.n 1174006 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 c_g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 219 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 219)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case219


namespace Case237

private abbrev ps : List ℕ := [3, 647011, 13664473, 201487636602438195784363, 13775694692898492184744709216599873]
private abbrev NE : List ℕ := [2, 1, 1, 1, 1]
private abbrev total : ℕ := 2^237+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 3 [0, 1, 0, 0, 0] (.n 245248 .z .z) (.n 2 [2, 0, 0, 0, 0] (.n 1139486 .z .z) .z .z) (.n 4 [1, 1, 0, 0, 0] (.n 475714 .z .z) .z .z))

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 7 [1, 0, 1, 0, 0] (.n 921241 .z .z) (.n 6 [0, 0, 1, 0, 0] (.n 399934 .z .z) .z .z) .z)

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 12 [0, 0, 0, 1, 0] (.n 1124164 .z .z) (.n 10 [1, 1, 1, 0, 0] (.n 611191 .z .z) .z .z) (.n 13 [1, 0, 0, 1, 0] (.n 1162651 .z .z) .z .z))

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 21 [0, 1, 1, 1, 0] (.n 400561 .z .z) (.n 18 [0, 0, 1, 1, 0] (.n 579181 .z .z) .z .z) .z)

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 25 [1, 0, 0, 0, 1] (.n 675826 .z .z) (.n 24 [0, 0, 0, 0, 1] (.n 845584 .z .z) .z .z) (.n 27 [0, 1, 0, 0, 1] (.n 542359 .z .z) .z .z))

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 35 [2, 1, 1, 0, 1] (.n 772481 (.n 363068 .z .z) .z) (.n 32 [2, 0, 1, 0, 1] (.n 590633 (.n 295316 .z .z) .z) .z .z) .z)

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 39 [0, 1, 0, 1, 1] (.n 1150306 .z .z) (.n 38 [2, 0, 0, 1, 1] (.n 1072976 (.n 964058 .z .z) .z) .z .z) (.n 41 [2, 1, 0, 1, 1] (.n 259133 (.n 129566 .z .z) .z) .z .z))

set_option maxRecDepth 100000 in
private def g7 : Grp :=
  (.n 46 [1, 1, 1, 1, 1] (.n 1181893 .z .z) (.n 44 [2, 0, 1, 1, 1] (.n 805544 (.n 429194 .z .z) (.n 858389 .z .z)) .z .z) .z)

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 23 [2, 1, 1, 1, 0] (.n 963758 .z .z) (.n 9 [0, 1, 1, 0, 0] (.n 651679 .z .z) (.n 5 [2, 1, 0, 0, 0] (.n 552536 .z .z) g0 g1) (.n 15 [0, 1, 0, 1, 0] (.n 867934 .z .z) g2 g3)) (.n 36 [0, 0, 0, 1, 1] (.n 403261 .z .z) (.n 30 [0, 0, 1, 0, 1] (.n 588121 .z .z) g4 g5) (.n 43 [1, 0, 1, 1, 1] (.n 211378 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowOK ps [2, 1, 1, 1, 0] (.n 963758 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [0, 1, 1, 0, 0] (.n 651679 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [2, 1, 0, 0, 0] (.n 552536 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [0, 1, 0, 1, 0] (.n 867934 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [0, 0, 0, 1, 1] (.n 403261 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [0, 0, 1, 0, 1] (.n 588121 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [1, 0, 1, 1, 1] (.n 211378 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 c_g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 237 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 237)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case237


namespace Case245

private abbrev ps : List ℕ := [3, 11, 43, 281, 491, 86171, 4363953127297, 15162868758218274451, 50647282035796125885000330641]
private abbrev NE : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^245+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 27 [1, 1, 0, 1, 1, 0, 0, 0, 0] (.n 732164 (.n 282434 .z .z) .z) (.n 13 [1, 0, 1, 1, 0, 0, 0, 0, 0] (.n 155666 .z .z) (.n 7 [1, 1, 1, 0, 0, 0, 0, 0, 0] (.n 538331 .z .z) (.n 4 [0, 0, 1, 0, 0, 0, 0, 0, 0] (.n 36514 .z .z) (.n 3 [1, 1, 0, 0, 0, 0, 0, 0, 0] (.n 692249 (.n 346124 .z .z) .z) .z .z) (.n 6 [0, 1, 1, 0, 0, 0, 0, 0, 0] (.n 433099 .z .z) .z .z)) (.n 9 [1, 0, 0, 1, 0, 0, 0, 0, 0] (.n 491519 (.n 122879 (.n 61439 .z .z) (.n 245759 .z .z)) (.n 983039 (.n 784184 .z .z) .z)) (.n 8 [0, 0, 0, 1, 0, 0, 0, 0, 0] (.n 1170658 .z .z) .z .z) (.n 10 [0, 1, 0, 1, 0, 0, 0, 0, 0] (.n 1180873 .z .z) .z .z))) (.n 20 [0, 0, 1, 0, 1, 0, 0, 0, 0] (.n 960514 .z .z) (.n 16 [0, 0, 0, 0, 1, 0, 0, 0, 0] (.n 1117693 .z .z) (.n 14 [0, 1, 1, 1, 0, 0, 0, 0, 0] (.n 687124 .z .z) .z .z) (.n 17 [1, 0, 0, 0, 1, 0, 0, 0, 0] (.n 766529 .z .z) .z .z)) (.n 24 [0, 0, 0, 1, 1, 0, 0, 0, 0] (.n 1047073 .z .z) (.n 21 [1, 0, 1, 0, 1, 0, 0, 0, 0] (.n 320171 .z .z) .z .z) (.n 26 [0, 1, 0, 1, 1, 0, 0, 0, 0] (.n 847303 .z .z) .z .z)))) (.n 40 [0, 0, 0, 1, 0, 1, 0, 0, 0] (.n 897088 .z .z) (.n 33 [1, 0, 0, 0, 0, 1, 0, 0, 0] (.n 900674 (.n 847289 (.n 555794 (.n 512684 .z .z) .z) (.n 868844 .z .z)) (.n 1041284 (.n 1025369 .z .z) (.n 1111589 .z .z))) (.n 31 [1, 1, 1, 1, 1, 0, 0, 0, 0] (.n 693716 .z .z) (.n 30 [0, 1, 1, 1, 1, 0, 0, 0, 0] (.n 899254 .z .z) .z .z) (.n 32 [0, 0, 0, 0, 0, 1, 0, 0, 0] (.n 338233 .z .z) .z .z)) (.n 36 [0, 0, 1, 0, 0, 1, 0, 0, 0] (.n 557584 .z .z) (.n 34 [0, 1, 0, 0, 0, 1, 0, 0, 0] (.n 460528 .z .z) .z .z) (.n 38 [0, 1, 1, 0, 0, 1, 0, 0, 0] (.n 587914 .z .z) .z .z))) (.n 47 [1, 1, 1, 1, 0, 1, 0, 0, 0] (.n 1063421 .z .z) (.n 43 [1, 1, 0, 1, 0, 1, 0, 0, 0] (.n 815114 .z .z) (.n 42 [0, 1, 0, 1, 0, 1, 0, 0, 0] (.n 81553 .z .z) .z .z) (.n 44 [0, 0, 1, 1, 0, 1, 0, 0, 0] (.n 817954 .z .z) .z .z)) (.n 50 [0, 1, 0, 0, 1, 1, 0, 0, 0] (.n 154993 .z .z) (.n 48 [0, 0, 0, 0, 1, 1, 0, 0, 0] (.n 523033 .z .z) .z .z) (.n 51 [1, 1, 0, 0, 1, 1, 0, 0, 0] (.n 1010744 (.n 839594 .z .z) .z) .z .z)))))

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 85 [1, 0, 1, 0, 1, 0, 1, 0, 0] (.n 312824 (.n 69404 .z .z) (.n 625649 .z .z)) (.n 62 [0, 1, 1, 1, 1, 1, 0, 0, 0] (.n 88339 .z .z) (.n 57 [1, 0, 0, 1, 1, 1, 0, 0, 0] (.n 533384 (.n 428819 .z .z) (.n 857639 .z .z)) (.n 55 [1, 1, 1, 0, 1, 1, 0, 0, 0] (.n 789131 .z .z) (.n 54 [0, 1, 1, 0, 1, 1, 0, 0, 0] (.n 3604 .z .z) .z .z) (.n 56 [0, 0, 0, 1, 1, 1, 0, 0, 0] (.n 418258 .z .z) .z .z)) (.n 60 [0, 0, 1, 1, 1, 1, 0, 0, 0] (.n 971734 .z .z) (.n 58 [0, 1, 0, 1, 1, 1, 0, 0, 0] (.n 252913 .z .z) .z .z) (.n 61 [1, 0, 1, 1, 1, 1, 0, 0, 0] (.n 1111841 .z .z) .z .z))) (.n 76 [0, 0, 1, 1, 0, 0, 1, 0, 0] (.n 1099873 .z .z) (.n 68 [0, 0, 1, 0, 0, 0, 1, 0, 0] (.n 589858 .z .z) (.n 67 [1, 1, 0, 0, 0, 0, 1, 0, 0] (.n 410453 (.n 205226 .z .z) .z) .z .z) (.n 70 [0, 1, 1, 0, 0, 0, 1, 0, 0] (.n 1128073 .z .z) .z .z)) (.n 81 [1, 0, 0, 0, 1, 0, 1, 0, 0] (.n 620603 (.n 310301 .z .z) .z) (.n 78 [0, 1, 1, 1, 0, 0, 1, 0, 0] (.n 529768 .z .z) .z .z) (.n 84 [0, 0, 1, 0, 1, 0, 1, 0, 0] (.n 208213 .z .z) .z .z)))) (.n 107 [1, 1, 0, 1, 0, 1, 1, 0, 0] (.n 666626 (.n 151358 .z .z) .z) (.n 97 [1, 0, 0, 0, 0, 1, 1, 0, 0] (.n 1000598 .z .z) (.n 94 [0, 1, 1, 1, 1, 0, 1, 0, 0] (.n 949483 .z .z) (.n 92 [0, 0, 1, 1, 1, 0, 1, 0, 0] (.n 989158 .z .z) .z .z) (.n 95 [1, 1, 1, 1, 1, 0, 1, 0, 0] (.n 679754 (.n 355229 (.n 264089 (.n 177614 .z .z) .z) (.n 528179 .z .z)) (.n 930824 (.n 710459 .z .z) (.n 1056359 .z .z))) .z .z)) (.n 101 [1, 0, 1, 0, 0, 1, 1, 0, 0] (.n 703799 (.n 451409 (.n 225704 .z .z) .z) (.n 902819 .z .z)) (.n 100 [0, 0, 1, 0, 0, 1, 1, 0, 0] (.n 344668 .z .z) .z .z) (.n 102 [0, 1, 1, 0, 0, 1, 1, 0, 0] (.n 246223 .z .z) .z .z))) (.n 115 [1, 1, 0, 0, 1, 1, 1, 0, 0] (.n 907466 (.n 633038 .z .z) .z) (.n 110 [0, 1, 1, 1, 0, 1, 1, 0, 0] (.n 560278 .z .z) (.n 108 [0, 0, 1, 1, 0, 1, 1, 0, 0] (.n 253588 .z .z) .z .z) (.n 111 [1, 1, 1, 1, 0, 1, 1, 0, 0] (.n 580724 .z .z) .z .z)) (.n 121 [1, 0, 0, 1, 1, 1, 1, 0, 0] (.n 710591 (.n 239288 .z .z) .z) (.n 116 [0, 0, 1, 0, 1, 1, 1, 0, 0] (.n 1172968 .z .z) .z .z) (.n 124 [0, 0, 1, 1, 1, 1, 1, 0, 0] (.n 428983 .z .z) .z .z)))))

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 154 [0, 1, 0, 1, 1, 0, 0, 1, 0] (.n 709408 .z .z) (.n 140 [0, 0, 1, 1, 0, 0, 0, 1, 0] (.n 1122544 .z .z) (.n 135 [1, 1, 1, 0, 0, 0, 0, 1, 0] (.n 497441 .z .z) (.n 132 [0, 0, 1, 0, 0, 0, 0, 1, 0] (.n 1050934 .z .z) (.n 128 [0, 0, 0, 0, 0, 0, 0, 1, 0] (.n 278173 .z .z) .z .z) (.n 134 [0, 1, 1, 0, 0, 0, 0, 1, 0] (.n 310429 .z .z) .z .z)) (.n 137 [1, 0, 0, 1, 0, 0, 0, 1, 0] (.n 1150514 (.n 1119134 .z .z) .z) (.n 136 [0, 0, 0, 1, 0, 0, 0, 1, 0] (.n 993613 .z .z) .z .z) (.n 138 [0, 1, 0, 1, 0, 0, 0, 1, 0] (.n 842443 .z .z) .z .z))) (.n 146 [0, 1, 0, 0, 1, 0, 0, 1, 0] (.n 785428 .z .z) (.n 144 [0, 0, 0, 0, 1, 0, 0, 1, 0] (.n 366448 .z .z) (.n 141 [1, 0, 1, 1, 0, 0, 0, 1, 0] (.n 768146 .z .z) .z .z) (.n 145 [1, 0, 0, 0, 1, 0, 0, 1, 0] (.n 910079 .z .z) .z .z)) (.n 149 [1, 0, 1, 0, 1, 0, 0, 1, 0] (.n 76136 .z .z) (.n 148 [0, 0, 1, 0, 1, 0, 0, 1, 0] (.n 228409 .z .z) .z .z) (.n 152 [0, 0, 0, 1, 1, 0, 0, 1, 0] (.n 712123 .z .z) .z .z)))) (.n 168 [0, 0, 0, 1, 0, 1, 0, 1, 0] (.n 791818 .z .z) (.n 159 [1, 1, 1, 1, 1, 0, 0, 1, 0] (.n 317006 .z .z) (.n 156 [0, 0, 1, 1, 1, 0, 0, 1, 0] (.n 1006054 .z .z) (.n 155 [1, 1, 0, 1, 1, 0, 0, 1, 0] (.n 906164 (.n 630434 .z .z) .z) .z .z) (.n 158 [0, 1, 1, 1, 1, 0, 0, 1, 0] (.n 951019 .z .z) .z .z)) (.n 161 [1, 0, 0, 0, 0, 1, 0, 1, 0] (.n 446384 (.n 50789 (.n 25394 .z .z) (.n 101579 .z .z)) (.n 814139 (.n 603644 .z .z) (.n 892769 .z .z))) (.n 160 [0, 0, 0, 0, 0, 1, 0, 1, 0] (.n 304738 .z .z) .z .z) (.n 164 [0, 0, 1, 0, 0, 1, 0, 1, 0] (.n 969094 .z .z) .z .z))) (.n 174 [0, 1, 1, 1, 0, 1, 0, 1, 0] (.n 391474 .z .z) (.n 171 [1, 1, 0, 1, 0, 1, 0, 1, 0] (.n 95624 .z .z) (.n 170 [0, 1, 0, 1, 0, 1, 0, 1, 0] (.n 286873 .z .z) .z .z) (.n 172 [0, 0, 1, 1, 0, 1, 0, 1, 0] (.n 760534 .z .z) .z .z)) (.n 176 [0, 0, 0, 0, 1, 1, 0, 1, 0] (.n 140233 .z .z) (.n 175 [1, 1, 1, 1, 0, 1, 0, 1, 0] (.n 524456 .z .z) .z .z) (.n 178 [0, 1, 0, 0, 1, 1, 0, 1, 0] (.n 335083 .z .z) .z .z)))))

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 214 [0, 1, 1, 0, 1, 0, 1, 1, 0] (.n 482203 .z .z) (.n 198 [0, 1, 1, 0, 0, 0, 1, 1, 0] (.n 382918 .z .z) (.n 186 [0, 1, 0, 1, 1, 1, 0, 1, 0] (.n 5398 .z .z) (.n 184 [0, 0, 0, 1, 1, 1, 0, 1, 0] (.n 59383 .z .z) (.n 183 [1, 1, 1, 0, 1, 1, 0, 1, 0] (.n 20921 .z .z) .z .z) (.n 185 [1, 0, 0, 1, 1, 1, 0, 1, 0] (.n 206879 (.n 103439 (.n 51719 .z .z) .z) (.n 413759 .z .z)) .z .z)) (.n 195 [1, 1, 0, 0, 0, 0, 1, 1, 0] (.n 366953 (.n 183476 .z .z) .z) (.n 188 [0, 0, 1, 1, 1, 1, 0, 1, 0] (.n 990874 .z .z) .z .z) (.n 196 [0, 0, 1, 0, 0, 0, 1, 1, 0] (.n 666418 .z .z) .z .z))) (.n 205 [1, 0, 1, 1, 0, 0, 1, 1, 0] (.n 983204 (.n 784514 .z .z) .z) (.n 201 [1, 0, 0, 1, 0, 0, 1, 1, 0] (.n 641063 (.n 320531 .z .z) .z) (.n 199 [1, 1, 1, 0, 0, 0, 1, 1, 0] (.n 457784 (.n 409919 (.n 204959 .z .z) .z) (.n 915569 (.n 819839 .z .z) .z)) .z .z) (.n 204 [0, 0, 1, 1, 0, 0, 1, 1, 0] (.n 1171648 .z .z) .z .z)) (.n 212 [0, 0, 1, 0, 1, 0, 1, 1, 0] (.n 576658 .z .z) (.n 209 [1, 0, 0, 0, 1, 0, 1, 1, 0] (.n 386138 .z .z) .z .z) (.n 213 [1, 0, 1, 0, 1, 0, 1, 1, 0] (.n 586184 .z .z) .z .z)))) (.n 238 [0, 1, 1, 1, 0, 1, 1, 1, 0] (.n 482848 .z .z) (.n 225 [1, 0, 0, 0, 0, 1, 1, 1, 0] (.n 1172591 (.n 1163288 .z .z) .z) (.n 222 [0, 1, 1, 1, 1, 0, 1, 1, 0] (.n 195193 .z .z) (.n 220 [0, 0, 1, 1, 1, 0, 1, 1, 0] (.n 965233 .z .z) .z .z) (.n 223 [1, 1, 1, 1, 1, 0, 1, 1, 0] (.n 471899 (.n 235949 (.n 229514 (.n 117974 .z .z) .z) (.n 459029 .z .z)) (.n 705704 (.n 649934 .z .z) (.n 943799 .z .z))) .z .z)) (.n 235 [1, 1, 0, 1, 0, 1, 1, 1, 0] (.n 1011353 (.n 505676 .z .z) .z) (.n 229 [1, 0, 1, 0, 0, 1, 1, 1, 0] (.n 876059 (.n 438029 (.n 219014 .z .z) (.n 570224 .z .z)) (.n 1140449 (.n 1099004 .z .z) .z)) .z .z) (.n 236 [0, 0, 1, 1, 0, 1, 1, 1, 0] (.n 583753 .z .z) .z .z))) (.n 252 [0, 0, 1, 1, 1, 1, 1, 1, 0] (.n 318928 .z .z) (.n 247 [1, 1, 1, 0, 1, 1, 1, 1, 0] (.n 1053434 (.n 574889 (.n 287444 .z .z) (.n 924974 .z .z)) (.n 1149779 (.n 1117664 .z .z) .z)) (.n 244 [0, 0, 1, 0, 1, 1, 1, 1, 0] (.n 976783 .z .z) .z .z) (.n 249 [1, 0, 0, 1, 1, 1, 1, 1, 0] (.n 631658 .z .z) .z .z)) (.n 256 [0, 0, 0, 0, 0, 0, 0, 0, 1] (.n 229828 .z .z) (.n 253 [1, 0, 1, 1, 1, 1, 1, 1, 0] (.n 302459 (.n 111779 (.n 55889 (.n 27944 .z .z) .z) (.n 223559 .z .z)) (.n 604919 (.n 447119 .z .z) (.n 894239 .z .z))) .z .z) .z))))

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 286 [0, 1, 1, 1, 1, 0, 0, 0, 1] (.n 447004 .z .z) (.n 272 [0, 0, 0, 0, 1, 0, 0, 0, 1] (.n 29353 .z .z) (.n 266 [0, 1, 0, 1, 0, 0, 0, 0, 1] (.n 174433 .z .z) (.n 262 [0, 1, 1, 0, 0, 0, 0, 0, 1] (.n 12979 .z .z) (.n 261 [1, 0, 1, 0, 0, 0, 0, 0, 1] (.n 47591 .z .z) .z .z) (.n 264 [0, 0, 0, 1, 0, 0, 0, 0, 1] (.n 736873 .z .z) .z .z)) (.n 268 [0, 0, 1, 1, 0, 0, 0, 0, 1] (.n 841714 .z .z) (.n 267 [1, 1, 0, 1, 0, 0, 0, 0, 1] (.n 846074 (.n 548969 (.n 274484 .z .z) .z) (.n 1097939 (.n 1013984 .z .z) .z)) .z .z) (.n 270 [0, 1, 1, 1, 0, 0, 0, 0, 1] (.n 828634 .z .z) .z .z))) (.n 280 [0, 0, 0, 1, 1, 0, 0, 0, 1] (.n 1055818 .z .z) (.n 276 [0, 0, 1, 0, 1, 0, 0, 0, 1] (.n 55654 .z .z) (.n 275 [1, 1, 0, 0, 1, 0, 0, 0, 1] (.n 179519 (.n 89759 (.n 44879 .z .z) .z) (.n 359039 .z .z)) .z .z) (.n 278 [0, 1, 1, 0, 1, 0, 0, 0, 1] (.n 327394 .z .z) .z .z)) (.n 282 [0, 1, 0, 1, 1, 0, 0, 0, 1] (.n 310873 .z .z) (.n 281 [1, 0, 0, 1, 1, 0, 0, 0, 1] (.n 963899 (.n 745904 .z .z) .z) .z .z) (.n 284 [0, 0, 1, 1, 1, 0, 0, 0, 1] (.n 189469 .z .z) .z .z)))) (.n 298 [0, 1, 0, 1, 0, 1, 0, 0, 1] (.n 475168 .z .z) (.n 294 [0, 1, 1, 0, 0, 1, 0, 0, 1] (.n 109204 .z .z) (.n 291 [1, 1, 0, 0, 0, 1, 0, 0, 1] (.n 686789 (.n 343394 (.n 191684 .z .z) (.n 383369 .z .z)) (.n 972269 (.n 762644 .z .z) .z)) (.n 288 [0, 0, 0, 0, 0, 1, 0, 0, 1] (.n 832243 .z .z) .z .z) (.n 292 [0, 0, 1, 0, 0, 1, 0, 0, 1] (.n 19354 .z .z) .z .z)) (.n 296 [0, 0, 0, 1, 0, 1, 0, 0, 1] (.n 499273 .z .z) (.n 295 [1, 1, 1, 0, 0, 1, 0, 0, 1] (.n 36401 .z .z) .z .z) (.n 297 [1, 0, 0, 1, 0, 1, 0, 0, 1] (.n 674159 (.n 166424 .z .z) .z) .z .z))) (.n 305 [1, 0, 0, 0, 1, 1, 0, 0, 1] (.n 350399 .z .z) (.n 302 [0, 1, 1, 1, 0, 1, 0, 0, 1] (.n 1165459 .z .z) (.n 301 [1, 0, 1, 1, 0, 1, 0, 0, 1] (.n 333701 .z .z) .z .z) (.n 304 [0, 0, 0, 0, 1, 1, 0, 0, 1] (.n 1051198 .z .z) .z .z)) (.n 310 [0, 1, 1, 0, 1, 1, 0, 0, 1] (.n 144649 .z .z) (.n 308 [0, 0, 1, 0, 1, 1, 0, 0, 1] (.n 409249 .z .z) .z .z) (.n 312 [0, 0, 0, 1, 1, 1, 0, 0, 1] (.n 605203 .z .z) .z .z)))))

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 345 [1, 0, 0, 1, 1, 0, 1, 0, 1] (.n 1014293 (.n 507146 .z .z) .z) (.n 331 [1, 1, 0, 1, 0, 0, 1, 0, 1] (.n 899588 .z .z) (.n 319 [1, 1, 1, 1, 1, 1, 0, 0, 1] (.n 1039061 .z .z) (.n 316 [0, 0, 1, 1, 1, 1, 0, 0, 1] (.n 14074 .z .z) (.n 315 [1, 1, 0, 1, 1, 1, 0, 0, 1] (.n 798029 (.n 474764 (.n 414164 .z .z) .z) (.n 949529 (.n 828329 .z .z) .z)) .z .z) (.n 318 [0, 1, 1, 1, 1, 1, 0, 0, 1] (.n 753394 .z .z) .z .z)) (.n 324 [0, 0, 1, 0, 0, 0, 1, 0, 1] (.n 386413 .z .z) (.n 321 [1, 0, 0, 0, 0, 0, 1, 0, 1] (.n 811013 (.n 405506 .z .z) .z) .z .z) (.n 326 [0, 1, 1, 0, 0, 0, 1, 0, 1] (.n 787243 .z .z) .z .z))) (.n 339 [1, 1, 0, 0, 1, 0, 1, 0, 1] (.n 875903 (.n 437951 .z .z) .z) (.n 334 [0, 1, 1, 1, 0, 0, 1, 0, 1] (.n 255163 .z .z) (.n 332 [0, 0, 1, 1, 0, 0, 1, 0, 1] (.n 443008 .z .z) .z .z) (.n 335 [1, 1, 1, 1, 0, 0, 1, 0, 1] (.n 623054 (.n 256859 (.n 128429 (.n 64214 .z .z) .z) (.n 513719 .z .z)) (.n 902474 (.n 872984 .z .z) (.n 1027439 .z .z))) .z .z)) (.n 342 [0, 1, 1, 0, 1, 0, 1, 0, 1] (.n 473398 .z .z) (.n 340 [0, 0, 1, 0, 1, 0, 1, 0, 1] (.n 479803 .z .z) .z .z) (.n 343 [1, 1, 1, 0, 1, 0, 1, 0, 1] (.n 78899 (.n 39449 (.n 19724 .z .z) .z) (.n 157799 .z .z)) .z .z)))) (.n 365 [1, 0, 1, 1, 0, 1, 1, 0, 1] (.n 719804 (.n 475424 (.n 257714 .z .z) (.n 515429 .z .z)) (.n 1030859 (.n 950849 .z .z) .z)) (.n 355 [1, 1, 0, 0, 0, 1, 1, 0, 1] (.n 311783 (.n 155891 .z .z) .z) (.n 349 [1, 0, 1, 1, 1, 0, 1, 0, 1] (.n 1095539 (.n 547769 .z .z) .z) (.n 348 [0, 0, 1, 1, 1, 0, 1, 0, 1] (.n 922828 .z .z) .z .z) (.n 350 [0, 1, 1, 1, 1, 0, 1, 0, 1] (.n 1158343 .z .z) .z .z)) (.n 358 [0, 1, 1, 0, 0, 1, 1, 0, 1] (.n 351583 .z .z) (.n 356 [0, 0, 1, 0, 0, 1, 1, 0, 1] (.n 321733 .z .z) .z .z) (.n 364 [0, 0, 1, 1, 0, 1, 1, 0, 1] (.n 728788 .z .z) .z .z))) (.n 379 [1, 1, 0, 1, 1, 1, 1, 0, 1] (.n 50003 (.n 25001 .z .z) .z) (.n 372 [0, 0, 1, 0, 1, 1, 1, 0, 1] (.n 311173 .z .z) (.n 369 [1, 0, 0, 0, 1, 1, 1, 0, 1] (.n 1048181 (.n 914468 .z .z) .z) .z .z) (.n 373 [1, 0, 1, 0, 1, 1, 1, 0, 1] (.n 642809 (.n 103724 .z .z) .z) .z .z)) (.n 382 [0, 1, 1, 1, 1, 1, 1, 0, 1] (.n 443263 .z .z) (.n 380 [0, 0, 1, 1, 1, 1, 1, 0, 1] (.n 148318 .z .z) .z .z) (.n 383 [1, 1, 1, 1, 1, 1, 1, 0, 1] (.n 855644 (.n 529394 (.n 509384 (.n 422819 .z .z) .z) (.n 845639 .z .z)) (.n 1018769 (.n 935684 .z .z) (.n 1058789 .z .z))) .z .z)))))

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 412 [0, 0, 1, 1, 1, 0, 0, 1, 1] (.n 443074 .z .z) (.n 398 [0, 1, 1, 1, 0, 0, 0, 1, 1] (.n 114799 .z .z) (.n 390 [0, 1, 1, 0, 0, 0, 0, 1, 1] (.n 347494 .z .z) (.n 386 [0, 1, 0, 0, 0, 0, 0, 1, 1] (.n 759523 .z .z) (.n 385 [1, 0, 0, 0, 0, 0, 0, 1, 1] (.n 302264 (.n 27164 .z .z) (.n 604529 .z .z)) .z .z) (.n 389 [1, 0, 1, 0, 0, 0, 0, 1, 1] (.n 880181 .z .z) .z .z)) (.n 394 [0, 1, 0, 1, 0, 0, 0, 1, 1] (.n 208798 .z .z) (.n 392 [0, 0, 0, 1, 0, 0, 0, 1, 1] (.n 1114888 .z .z) .z .z) (.n 395 [1, 1, 0, 1, 0, 0, 0, 1, 1] (.n 17399 (.n 4349 (.n 2174 .z .z) (.n 8699 .z .z)) (.n 69599 (.n 34799 .z .z) (.n 592034 .z .z))) .z .z))) (.n 406 [0, 1, 1, 0, 1, 0, 0, 1, 1] (.n 36814 .z .z) (.n 403 [1, 1, 0, 0, 1, 0, 0, 1, 1] (.n 624374 (.n 133709 (.n 66854 .z .z) .z) (.n 903134 .z .z)) (.n 400 [0, 0, 0, 0, 1, 0, 0, 1, 1] (.n 866728 .z .z) .z .z) (.n 404 [0, 0, 1, 0, 1, 0, 0, 1, 1] (.n 404959 .z .z) .z .z)) (.n 408 [0, 0, 0, 1, 1, 0, 0, 1, 1] (.n 141883 .z .z) (.n 407 [1, 1, 1, 0, 1, 0, 0, 1, 1] (.n 800201 .z .z) .z .z) (.n 410 [0, 1, 0, 1, 1, 0, 0, 1, 1] (.n 657568 .z .z) .z .z)))) (.n 425 [1, 0, 0, 1, 0, 1, 0, 1, 1] (.n 1061219 (.n 530609 .z .z) .z) (.n 420 [0, 0, 1, 0, 0, 1, 0, 1, 1] (.n 162904 .z .z) (.n 416 [0, 0, 0, 0, 0, 1, 0, 1, 1] (.n 1095418 .z .z) (.n 413 [1, 0, 1, 1, 1, 0, 0, 1, 1] (.n 935621 .z .z) .z .z) (.n 418 [0, 1, 0, 0, 0, 1, 0, 1, 1] (.n 851698 .z .z) .z .z)) (.n 423 [1, 1, 1, 0, 0, 1, 0, 1, 1] (.n 1115201 .z .z) (.n 422 [0, 1, 1, 0, 0, 1, 0, 1, 1] (.n 981814 .z .z) .z .z) (.n 424 [0, 0, 0, 1, 0, 1, 0, 1, 1] (.n 819868 .z .z) .z .z))) (.n 430 [0, 1, 1, 1, 0, 1, 0, 1, 1] (.n 331564 .z .z) (.n 428 [0, 0, 1, 1, 0, 1, 0, 1, 1] (.n 101524 .z .z) (.n 426 [0, 1, 0, 1, 0, 1, 0, 1, 1] (.n 74533 .z .z) .z .z) (.n 429 [1, 0, 1, 1, 0, 1, 0, 1, 1] (.n 821771 .z .z) .z .z)) (.n 433 [1, 0, 0, 0, 1, 1, 0, 1, 1] (.n 58514 .z .z) (.n 432 [0, 0, 0, 0, 1, 1, 0, 1, 1] (.n 175543 .z .z) .z .z) (.n 434 [0, 1, 0, 0, 1, 1, 0, 1, 1] (.n 875518 .z .z) .z .z)))))

set_option maxRecDepth 100000 in
private def g7 : Grp :=
  (.n 473 [1, 0, 0, 1, 1, 0, 1, 1, 1] (.n 1038281 (.n 894668 .z .z) .z) (.n 453 [1, 0, 1, 0, 0, 0, 1, 1, 1] (.n 329969 (.n 164984 .z .z) (.n 659939 .z .z)) (.n 444 [0, 0, 1, 1, 1, 1, 0, 1, 1] (.n 707899 .z .z) (.n 442 [0, 1, 0, 1, 1, 1, 0, 1, 1] (.n 1155568 .z .z) (.n 440 [0, 0, 0, 1, 1, 1, 0, 1, 1] (.n 892303 .z .z) .z .z) (.n 443 [1, 1, 0, 1, 1, 1, 0, 1, 1] (.n 146639 (.n 36659 (.n 18329 .z .z) (.n 73319 .z .z)) (.n 586559 (.n 293279 .z .z) (.n 1173119 .z .z))) .z .z)) (.n 449 [1, 0, 0, 0, 0, 0, 1, 1, 1] (.n 596906 (.n 11918 .z .z) .z) (.n 446 [0, 1, 1, 1, 1, 1, 0, 1, 1] (.n 494134 .z .z) .z .z) (.n 452 [0, 0, 1, 0, 0, 0, 1, 1, 1] (.n 797923 .z .z) .z .z))) (.n 463 [1, 1, 1, 1, 0, 0, 1, 1, 1] (.n 373064 (.n 119129 (.n 59564 .z .z) (.n 310364 .z .z)) (.n 746129 (.n 620729 .z .z) (.n 777479 .z .z))) (.n 460 [0, 0, 1, 1, 0, 0, 1, 1, 1] (.n 385588 .z .z) (.n 454 [0, 1, 1, 0, 0, 0, 1, 1, 1] (.n 1146988 .z .z) .z .z) (.n 462 [0, 1, 1, 1, 0, 0, 1, 1, 1] (.n 357388 .z .z) .z .z)) (.n 468 [0, 0, 1, 0, 1, 0, 1, 1, 1] (.n 1130563 .z .z) (.n 467 [1, 1, 0, 0, 1, 0, 1, 1, 1] (.n 897746 (.n 613598 .z .z) .z) .z .z) (.n 471 [1, 1, 1, 0, 1, 0, 1, 1, 1] (.n 893819 (.n 446909 .z .z) .z) .z .z)))) (.n 493 [1, 0, 1, 1, 0, 1, 1, 1, 1] (.n 1180544 (.n 1179194 .z .z) .z) (.n 486 [0, 1, 1, 0, 0, 1, 1, 1, 1] (.n 974938 .z .z) (.n 483 [1, 1, 0, 0, 0, 1, 1, 1, 1] (.n 880601 (.n 579308 .z .z) .z) (.n 476 [0, 0, 1, 1, 1, 0, 1, 1, 1] (.n 941968 .z .z) .z .z) (.n 484 [0, 0, 1, 0, 0, 1, 1, 1, 1] (.n 87268 .z .z) .z .z)) (.n 489 [1, 0, 0, 1, 0, 1, 1, 1, 1] (.n 1065773 (.n 532886 .z .z) .z) (.n 487 [1, 1, 1, 0, 0, 1, 1, 1, 1] (.n 1112909 (.n 556454 .z .z) .z) .z .z) (.n 492 [0, 0, 1, 1, 0, 1, 1, 1, 1] (.n 1173793 .z .z) .z .z))) (.n 502 [0, 1, 1, 0, 1, 1, 1, 1, 1] (.n 1181473 .z .z) (.n 500 [0, 0, 1, 0, 1, 1, 1, 1, 1] (.n 1177258 .z .z) (.n 497 [1, 0, 0, 0, 1, 1, 1, 1, 1] (.n 1148666 (.n 1115438 .z .z) .z) .z .z) (.n 501 [1, 0, 1, 0, 1, 1, 1, 1, 1] (.n 1180349 .z .z) .z .z)) (.n 510 [0, 1, 1, 1, 1, 1, 1, 1, 1] (.n 1181893 .z .z) (.n 508 [0, 0, 1, 1, 1, 1, 1, 1, 1] (.n 1181878 .z .z) .z .z) .z))))

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 260 [0, 0, 1, 0, 0, 0, 0, 0, 1] (.n 142774 .z .z) (.n 126 [0, 1, 1, 1, 1, 1, 1, 0, 0] (.n 253888 .z .z) (.n 52 [0, 0, 1, 0, 1, 1, 0, 0, 0] (.n 39649 .z .z) g0 g1) (.n 180 [0, 0, 1, 0, 1, 1, 0, 1, 0] (.n 690409 .z .z) g2 g3)) (.n 384 [0, 0, 0, 0, 0, 0, 0, 1, 1] (.n 81493 .z .z) (.n 314 [0, 1, 0, 1, 1, 1, 0, 0, 1] (.n 484798 .z .z) g4 g5) (.n 438 [0, 1, 1, 0, 1, 1, 0, 1, 1] (.n 570079 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowOK ps [0, 0, 1, 0, 0, 0, 0, 0, 1] (.n 142774 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [0, 1, 1, 1, 1, 1, 1, 0, 0] (.n 253888 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [0, 0, 1, 0, 1, 1, 0, 0, 0] (.n 39649 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [0, 0, 1, 0, 1, 1, 0, 1, 0] (.n 690409 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [0, 0, 0, 0, 0, 0, 0, 1, 1] (.n 81493 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [0, 1, 0, 1, 1, 1, 0, 0, 1] (.n 484798 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [0, 1, 1, 0, 1, 1, 0, 1, 1] (.n 570079 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 c_g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 245 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 245)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case245


namespace Case247

private abbrev ps : List ℕ := [3, 2731, 174763, 207481, 10049443, 355011619, 213379941663827592701819558102368170760508803]
private abbrev NE : List ℕ := [1, 1, 1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^247+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 7 [1, 1, 1, 0, 0, 0, 0] (.n 663194 (.n 526109 (.n 144494 .z .z) .z) (.n 1052219 (.n 922544 .z .z) .z)) (.n 5 [1, 0, 1, 0, 0, 0, 0] (.n 1025504 (.n 556334 (.n 551849 .z .z) (.n 869114 .z .z)) (.n 1103699 (.n 1043444 .z .z) (.n 1112669 .z .z))) (.n 4 [0, 0, 1, 0, 0, 0, 0] (.n 766543 .z .z) (.n 3 [1, 1, 0, 0, 0, 0, 0] (.n 1143761 (.n 1105628 .z .z) .z) .z .z) .z) (.n 6 [0, 1, 1, 0, 0, 0, 0] (.n 433483 .z .z) .z .z)) (.n 11 [1, 1, 0, 1, 0, 0, 0] (.n 739916 (.n 297938 .z .z) .z) (.n 9 [1, 0, 0, 1, 0, 0, 0] (.n 526283 (.n 263141 .z .z) .z) .z .z) (.n 12 [0, 0, 1, 1, 0, 0, 0] (.n 1103698 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 19 [1, 1, 0, 0, 1, 0, 0] (.n 330029 (.n 165014 (.n 138224 .z .z) (.n 276449 .z .z)) (.n 673454 (.n 660059 .z .z) .z)) (.n 15 [1, 1, 1, 1, 0, 0, 0] (.n 281579 .z .z) (.n 14 [0, 1, 1, 1, 0, 0, 0] (.n 844738 .z .z) .z .z) (.n 17 [1, 0, 0, 0, 1, 0, 0] (.n 1058234 (.n 934574 .z .z) .z) .z .z)) (.n 21 [1, 0, 1, 0, 1, 0, 0] (.n 396551 .z .z) (.n 20 [0, 0, 1, 0, 1, 0, 0] (.n 7759 .z .z) .z .z) (.n 22 [0, 1, 1, 0, 1, 0, 0] (.n 715804 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 30 [0, 1, 1, 1, 1, 0, 0] (.n 1108534 .z .z) (.n 28 [0, 0, 1, 1, 1, 0, 0] (.n 574624 .z .z) (.n 27 [1, 1, 0, 1, 1, 0, 0] (.n 371924 (.n 165299 (.n 82649 (.n 41324 .z .z) .z) (.n 305804 .z .z)) (.n 743849 (.n 611609 .z .z) (.n 776909 .z .z))) .z .z) (.n 29 [1, 0, 1, 1, 1, 0, 0] (.n 585506 .z .z) .z .z)) (.n 33 [1, 0, 0, 0, 0, 1, 0] (.n 435881 .z .z) (.n 31 [1, 1, 1, 1, 1, 0, 0] (.n 1157441 .z .z) .z .z) (.n 35 [1, 1, 0, 0, 0, 1, 0] (.n 1044866 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 46 [0, 1, 1, 1, 0, 1, 0] (.n 1176706 .z .z) (.n 43 [1, 1, 0, 1, 0, 1, 0] (.n 1100441 .z .z) (.n 41 [1, 0, 0, 1, 0, 1, 0] (.n 928646 .z .z) .z .z) (.n 44 [0, 0, 1, 1, 0, 1, 0] (.n 12946 .z .z) .z .z)) (.n 55 [1, 1, 1, 0, 1, 1, 0] (.n 936623 (.n 468311 .z .z) .z) (.n 53 [1, 0, 1, 0, 1, 1, 0] (.n 739946 (.n 297998 .z .z) .z) .z .z) (.n 61 [1, 0, 1, 1, 1, 1, 0] (.n 806636 (.n 431378 .z .z) .z) .z .z)))

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 71 [1, 1, 1, 0, 0, 0, 1] (.n 449786 .z .z) (.n 67 [1, 1, 0, 0, 0, 0, 1] (.n 70679 (.n 17669 (.n 8834 .z .z) (.n 35339 .z .z)) (.n 282719 (.n 141359 .z .z) (.n 565439 .z .z))) (.n 65 [1, 0, 0, 0, 0, 0, 1] (.n 921149 (.n 660404 (.n 460574 .z .z) (.n 821234 .z .z)) (.n 1091729 (.n 1001564 .z .z) .z)) .z .z) (.n 68 [0, 0, 1, 0, 0, 0, 1] (.n 1134079 .z .z) .z .z)) (.n 75 [1, 1, 0, 1, 0, 0, 1] (.n 723044 (.n 528389 (.n 264194 .z .z) .z) (.n 952469 .z .z)) (.n 73 [1, 0, 0, 1, 0, 0, 1] (.n 830534 (.n 575429 (.n 479174 (.n 287714 .z .z) .z) (.n 734804 .z .z)) (.n 1119824 (.n 958349 .z .z) (.n 1150859 .z .z))) .z .z) (.n 76 [0, 0, 1, 1, 0, 0, 1] (.n 141139 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 83 [1, 1, 0, 0, 1, 0, 1] (.n 163076 .z .z) (.n 79 [1, 1, 1, 1, 0, 0, 1] (.n 1150031 .z .z) (.n 78 [0, 1, 1, 1, 0, 0, 1] (.n 1086304 .z .z) .z .z) (.n 81 [1, 0, 0, 0, 1, 0, 1] (.n 969401 .z .z) .z .z)) (.n 86 [0, 1, 1, 0, 1, 0, 1] (.n 76321 .z .z) (.n 84 [0, 0, 1, 0, 1, 0, 1] (.n 420496 .z .z) .z .z) (.n 89 [1, 0, 0, 1, 1, 0, 1] (.n 598901 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 109 [1, 0, 1, 1, 0, 1, 1] (.n 825161 (.n 468428 .z .z) .z) (.n 101 [1, 0, 1, 0, 0, 1, 1] (.n 802931 (.n 423968 .z .z) .z) (.n 94 [0, 1, 1, 1, 1, 0, 1] (.n 517216 .z .z) .z .z) (.n 103 [1, 1, 1, 0, 0, 1, 1] (.n 1168556 (.n 1155218 .z .z) .z) .z .z)) (.n 113 [1, 0, 0, 0, 1, 1, 1] (.n 1156046 (.n 1130198 .z .z) .z) (.n 111 [1, 1, 1, 1, 0, 1, 1] (.n 884753 .z .z) .z .z) (.n 115 [1, 1, 0, 0, 1, 1, 1] (.n 725096 (.n 268298 .z .z) .z) .z .z)))

set_option maxRecDepth 100000 in
private def g7 : Grp :=
  (.n 123 [1, 1, 0, 1, 1, 1, 1] (.n 1094513 (.n 547256 .z .z) .z) (.n 118 [0, 1, 1, 0, 1, 1, 1] (.n 870673 .z .z) (.n 117 [1, 0, 1, 0, 1, 1, 1] (.n 339494 .z .z) .z .z) (.n 121 [1, 0, 0, 1, 1, 1, 1] (.n 103913 (.n 51956 .z .z) .z) .z .z)) (.n 125 [1, 0, 1, 1, 1, 1, 1] (.n 590264 (.n 443039 (.n 221519 .z .z) .z) (.n 1180529 (.n 886079 .z .z) .z)) (.n 124 [0, 0, 1, 1, 1, 1, 1] (.n 1177798 .z .z) .z .z) (.n 126 [0, 1, 1, 1, 1, 1, 1] (.n 1181893 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 63 [1, 1, 1, 1, 1, 1, 0] (.n 653561 (.n 125228 .z .z) .z) (.n 25 [1, 0, 0, 1, 1, 0, 0] (.n 565469 (.n 282734 .z .z) (.n 1130939 .z .z)) (.n 13 [1, 0, 1, 1, 0, 0, 0] (.n 761864 (.n 485939 (.n 242969 .z .z) .z) (.n 971879 .z .z)) g0 g1) (.n 38 [0, 1, 1, 0, 0, 1, 0] (.n 191176 .z .z) g2 g3)) (.n 91 [1, 1, 0, 1, 1, 0, 1] (.n 841091 .z .z) (.n 77 [1, 0, 1, 1, 0, 0, 1] (.n 441011 .z .z) g4 g5) (.n 116 [0, 0, 1, 0, 1, 1, 1] (.n 1018483 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowOK ps [1, 1, 1, 1, 1, 1, 0] (.n 653561 (.n 125228 .z .z) .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [1, 0, 0, 1, 1, 0, 0] (.n 565469 (.n 282734 .z .z) (.n 1130939 .z .z)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [1, 0, 1, 1, 0, 0, 0] (.n 761864 (.n 485939 (.n 242969 .z .z) .z) (.n 971879 .z .z)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [0, 1, 1, 0, 0, 1, 0] (.n 191176 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [1, 1, 0, 1, 1, 0, 1] (.n 841091 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [1, 0, 1, 1, 0, 0, 1] (.n 441011 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [0, 0, 1, 0, 1, 1, 1] (.n 1018483 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 c_g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 247 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 247)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case247


namespace Case249

private abbrev ps : List ℕ := [3, 499, 1163, 2657, 155377, 13455809771, 9202419446683, 3388098290567587377052016525627948593]
private abbrev NE : List ℕ := [2, 1, 1, 1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^249+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 30 [0, 0, 1, 0, 1, 0, 0, 0] (.n 272713 .z .z) (.n 15 [0, 1, 0, 1, 0, 0, 0, 0] (.n 369859 .z .z) (.n 7 [1, 0, 1, 0, 0, 0, 0, 0] (.n 823246 .z .z) (.n 6 [0, 0, 1, 0, 0, 0, 0, 0] (.n 105949 .z .z) (.n 1 [1, 0, 0, 0, 0, 0, 0, 0] (.n 100729 .z .z) .z .z) .z) (.n 13 [1, 0, 0, 1, 0, 0, 0, 0] (.n 61423 .z .z) (.n 10 [1, 1, 1, 0, 0, 0, 0, 0] (.n 413773 .z .z) .z .z) .z)) (.n 27 [0, 1, 0, 0, 1, 0, 0, 0] (.n 1002724 .z .z) (.n 25 [1, 0, 0, 0, 1, 0, 0, 0] (.n 533278 .z .z) (.n 16 [1, 1, 0, 1, 0, 0, 0, 0] (.n 123286 .z .z) .z .z) .z) (.n 28 [1, 1, 0, 0, 1, 0, 0, 0] (.n 728206 .z .z) .z .z))) (.n 41 [2, 1, 0, 1, 1, 0, 0, 0] (.n 242816 .z .z) (.n 36 [0, 0, 0, 1, 1, 0, 0, 0] (.n 781711 .z .z) (.n 33 [0, 1, 1, 0, 1, 0, 0, 0] (.n 611626 .z .z) (.n 32 [2, 0, 1, 0, 1, 0, 0, 0] (.n 818231 .z .z) .z .z) .z) (.n 40 [1, 1, 0, 1, 1, 0, 0, 0] (.n 728449 .z .z) (.n 38 [2, 0, 0, 1, 1, 0, 0, 0] (.n 612143 .z .z) .z .z) .z)) (.n 48 [0, 0, 0, 0, 0, 1, 0, 0] (.n 86908 .z .z) (.n 46 [1, 1, 1, 1, 1, 0, 0, 0] (.n 742486 .z .z) (.n 43 [1, 0, 1, 1, 1, 0, 0, 0] (.n 567628 .z .z) .z .z) .z) (.n 49 [1, 0, 0, 0, 0, 1, 0, 0] (.n 28969 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 74 [2, 0, 0, 0, 1, 1, 0, 0] (.n 805724 (.n 496904 .z .z) (.n 993809 .z .z)) (.n 63 [0, 1, 0, 1, 0, 1, 0, 0] (.n 656899 .z .z) (.n 55 [1, 0, 1, 0, 0, 1, 0, 0] (.n 286606 .z .z) (.n 54 [0, 0, 1, 0, 0, 1, 0, 0] (.n 859819 .z .z) (.n 53 [2, 1, 0, 0, 0, 1, 0, 0] (.n 1151123 (.n 575561 .z .z) .z) .z .z) .z) (.n 61 [1, 0, 0, 1, 0, 1, 0, 0] (.n 923908 .z .z) (.n 58 [1, 1, 1, 0, 0, 1, 0, 0] (.n 275323 .z .z) .z .z) .z)) (.n 68 [2, 0, 1, 1, 0, 1, 0, 0] (.n 1042256 .z .z) (.n 67 [1, 0, 1, 1, 0, 1, 0, 0] (.n 762979 .z .z) (.n 66 [0, 0, 1, 1, 0, 1, 0, 0] (.n 1107043 .z .z) .z .z) .z) (.n 71 [2, 1, 1, 1, 0, 1, 0, 0] (.n 1079768 .z .z) .z .z))) (.n 84 [0, 0, 0, 1, 1, 1, 0, 0] (.n 135286 .z .z) (.n 78 [0, 0, 1, 0, 1, 1, 0, 0] (.n 143428 .z .z) (.n 76 [1, 1, 0, 0, 1, 1, 0, 0] (.n 483286 .z .z) (.n 75 [0, 1, 0, 0, 1, 1, 0, 0] (.n 267964 .z .z) .z .z) .z) (.n 81 [0, 1, 1, 0, 1, 1, 0, 0] (.n 50026 .z .z) (.n 79 [1, 0, 1, 0, 1, 1, 0, 0] (.n 47809 .z .z) .z .z) .z)) (.n 91 [1, 0, 1, 1, 1, 1, 0, 0] (.n 86758 .z .z) (.n 88 [1, 1, 0, 1, 1, 1, 0, 0] (.n 974344 .z .z) (.n 87 [0, 1, 0, 1, 1, 1, 0, 0] (.n 559243 .z .z) .z .z) .z) (.n 94 [1, 1, 1, 1, 1, 1, 0, 0] (.n 12016 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 120 [0, 0, 0, 0, 1, 0, 1, 0] (.n 404278 .z .z) (.n 109 [1, 0, 0, 1, 0, 0, 1, 0] (.n 130954 .z .z) (.n 104 [2, 0, 1, 0, 0, 0, 1, 0] (.n 1129286 (.n 1076678 .z .z) .z) (.n 102 [0, 0, 1, 0, 0, 0, 1, 0] (.n 234946 .z .z) (.n 97 [1, 0, 0, 0, 0, 0, 1, 0] (.n 468976 .z .z) .z .z) .z) (.n 107 [2, 1, 1, 0, 0, 0, 1, 0] (.n 293486 .z .z) (.n 106 [1, 1, 1, 0, 0, 0, 1, 0] (.n 880459 .z .z) .z .z) .z)) (.n 113 [2, 1, 0, 1, 0, 0, 1, 0] (.n 767051 (.n 352208 .z .z) .z) (.n 111 [0, 1, 0, 1, 0, 0, 1, 0] (.n 806086 .z .z) (.n 110 [2, 0, 0, 1, 0, 0, 1, 0] (.n 831581 .z .z) .z .z) .z) (.n 115 [1, 0, 1, 1, 0, 0, 1, 0] (.n 740956 .z .z) .z .z))) (.n 134 [2, 0, 0, 1, 1, 0, 1, 0] (.n 750449 (.n 375224 (.n 319004 .z .z) .z) (.n 778559 .z .z)) (.n 126 [0, 0, 1, 0, 1, 0, 1, 0] (.n 588754 .z .z) (.n 123 [0, 1, 0, 0, 1, 0, 1, 0] (.n 1035856 .z .z) (.n 121 [1, 0, 0, 0, 1, 0, 1, 0] (.n 528724 .z .z) .z .z) .z) (.n 133 [1, 0, 0, 1, 1, 0, 1, 0] (.n 957013 .z .z) (.n 130 [1, 1, 1, 0, 1, 0, 1, 0] (.n 281458 .z .z) .z .z) .z)) (.n 141 [0, 1, 1, 1, 1, 0, 1, 0] (.n 745396 .z .z) (.n 139 [1, 0, 1, 1, 1, 0, 1, 0] (.n 279274 .z .z) (.n 138 [0, 0, 1, 1, 1, 0, 1, 0] (.n 837823 .z .z) .z .z) .z) (.n 144 [0, 0, 0, 0, 0, 1, 1, 0] (.n 95554 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 174 [0, 0, 1, 0, 1, 1, 1, 0] (.n 536689 .z .z) (.n 159 [0, 1, 0, 1, 0, 1, 1, 0] (.n 584761 .z .z) (.n 153 [0, 1, 1, 0, 0, 1, 1, 0] (.n 233323 .z .z) (.n 150 [0, 0, 1, 0, 0, 1, 1, 0] (.n 602716 .z .z) (.n 148 [1, 1, 0, 0, 0, 1, 1, 0] (.n 233758 .z .z) .z .z) .z) (.n 157 [1, 0, 0, 1, 0, 1, 1, 0] (.n 349939 .z .z) (.n 154 [1, 1, 1, 0, 0, 1, 1, 0] (.n 471739 .z .z) .z .z) .z)) (.n 167 [2, 1, 1, 1, 0, 1, 1, 0] (.n 797174 (.n 412454 .z .z) (.n 824909 .z .z)) (.n 166 [1, 1, 1, 1, 0, 1, 1, 0] (.n 110938 .z .z) (.n 163 [1, 0, 1, 1, 0, 1, 1, 0] (.n 991141 .z .z) .z .z) .z) (.n 168 [0, 0, 0, 0, 1, 1, 1, 0] (.n 129328 .z .z) .z .z))) (.n 187 [1, 0, 1, 1, 1, 1, 1, 0] (.n 401149 .z .z) (.n 183 [0, 1, 0, 1, 1, 1, 1, 0] (.n 933694 .z .z) (.n 178 [1, 1, 1, 0, 1, 1, 1, 0] (.n 1093828 .z .z) (.n 175 [1, 0, 1, 0, 1, 1, 1, 0] (.n 966826 .z .z) .z .z) .z) (.n 186 [0, 0, 1, 1, 1, 1, 1, 0] (.n 21553 .z .z) (.n 184 [1, 1, 0, 1, 1, 1, 1, 0] (.n 705196 .z .z) .z .z) .z)) (.n 196 [1, 1, 0, 0, 0, 0, 0, 1] (.n 1162873 .z .z) (.n 191 [2, 1, 1, 1, 1, 1, 1, 0] (.n 747143 .z .z) (.n 189 [0, 1, 1, 1, 1, 1, 1, 0] (.n 814816 .z .z) .z .z) .z) (.n 202 [1, 1, 1, 0, 0, 0, 0, 1] (.n 518269 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 223 [1, 0, 1, 0, 1, 0, 0, 1] (.n 377941 .z .z) (.n 211 [1, 0, 1, 1, 0, 0, 0, 1] (.n 518581 .z .z) (.n 207 [0, 1, 0, 1, 0, 0, 0, 1] (.n 646306 .z .z) (.n 206 [2, 0, 0, 1, 0, 0, 0, 1] (.n 114611 .z .z) (.n 205 [1, 0, 0, 1, 0, 0, 0, 1] (.n 343834 .z .z) .z .z) .z) (.n 210 [0, 0, 1, 1, 0, 0, 0, 1] (.n 373849 .z .z) (.n 209 [2, 1, 0, 1, 0, 0, 0, 1] (.n 889496 (.n 597098 .z .z) .z) .z .z) .z)) (.n 219 [0, 1, 0, 0, 1, 0, 0, 1] (.n 1162231 .z .z) (.n 216 [0, 0, 0, 0, 1, 0, 0, 1] (.n 824968 .z .z) (.n 214 [1, 1, 1, 1, 0, 0, 0, 1] (.n 154993 .z .z) .z .z) .z) (.n 222 [0, 0, 1, 0, 1, 0, 0, 1] (.n 1133824 .z .z) .z .z))) (.n 232 [1, 1, 0, 1, 1, 0, 0, 1] (.n 1113241 .z .z) (.n 229 [1, 0, 0, 1, 1, 0, 0, 1] (.n 16858 .z .z) (.n 227 [2, 1, 1, 0, 1, 0, 0, 1] (.n 701999 (.n 222104 .z .z) .z) (.n 226 [1, 1, 1, 0, 1, 0, 0, 1] (.n 666313 .z .z) .z .z) .z) (.n 231 [0, 1, 0, 1, 1, 0, 0, 1] (.n 975934 .z .z) (.n 230 [2, 0, 0, 1, 1, 0, 0, 1] (.n 790739 (.n 399584 .z .z) .z) .z .z) .z)) (.n 237 [0, 1, 1, 1, 1, 0, 0, 1] (.n 442906 .z .z) (.n 235 [1, 0, 1, 1, 1, 0, 0, 1] (.n 786589 .z .z) (.n 234 [0, 0, 1, 1, 1, 0, 0, 1] (.n 1177873 .z .z) .z .z) .z) (.n 240 [0, 0, 0, 0, 0, 1, 0, 1] (.n 436099 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 267 [0, 1, 0, 0, 1, 1, 0, 1] (.n 995311 .z .z) (.n 258 [0, 0, 1, 1, 0, 1, 0, 1] (.n 490459 .z .z) (.n 250 [1, 1, 1, 0, 0, 1, 0, 1] (.n 233374 .z .z) (.n 249 [0, 1, 1, 0, 0, 1, 0, 1] (.n 700123 .z .z) (.n 245 [2, 1, 0, 0, 0, 1, 0, 1] (.n 253529 .z .z) .z .z) .z) (.n 253 [1, 0, 0, 1, 0, 1, 0, 1] (.n 1031599 .z .z) (.n 252 [0, 0, 0, 1, 0, 1, 0, 1] (.n 731008 .z .z) .z .z) .z)) (.n 263 [2, 1, 1, 1, 0, 1, 0, 1] (.n 1133564 (.n 1085234 (.n 988574 .z .z) .z) (.n 1157729 .z .z)) (.n 262 [1, 1, 1, 1, 0, 1, 0, 1] (.n 601933 .z .z) (.n 259 [1, 0, 1, 1, 0, 1, 0, 1] (.n 163486 .z .z) .z .z) .z) (.n 266 [2, 0, 0, 0, 1, 1, 0, 1] (.n 1079966 .z .z) .z .z))) (.n 280 [1, 1, 0, 1, 1, 1, 0, 1] (.n 968356 .z .z) (.n 271 [1, 0, 1, 0, 1, 1, 0, 1] (.n 573916 .z .z) (.n 270 [0, 0, 1, 0, 1, 1, 0, 1] (.n 539854 .z .z) (.n 269 [2, 1, 0, 0, 1, 1, 0, 1] (.n 974546 (.n 767198 .z .z) .z) .z .z) .z) (.n 279 [0, 1, 0, 1, 1, 1, 0, 1] (.n 541279 .z .z) (.n 277 [1, 0, 0, 1, 1, 1, 0, 1] (.n 996733 .z .z) .z .z) .z)) (.n 284 [2, 0, 1, 1, 1, 1, 0, 1] (.n 135446 .z .z) (.n 283 [1, 0, 1, 1, 1, 1, 0, 1] (.n 406339 .z .z) (.n 282 [0, 0, 1, 1, 1, 1, 0, 1] (.n 37123 .z .z) .z .z) .z) (.n 285 [0, 1, 1, 1, 1, 1, 0, 1] (.n 840901 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 318 [0, 0, 1, 0, 1, 0, 1, 1] (.n 1054096 .z .z) (.n 305 [2, 1, 0, 1, 0, 0, 1, 1] (.n 1068239 (.n 534119 .z .z) .z) (.n 295 [1, 0, 1, 0, 0, 0, 1, 1] (.n 417418 .z .z) (.n 291 [0, 1, 0, 0, 0, 0, 1, 1] (.n 514528 .z .z) (.n 288 [0, 0, 0, 0, 0, 0, 1, 1] (.n 278506 .z .z) .z .z) .z) (.n 298 [1, 1, 1, 0, 0, 0, 1, 1] (.n 306376 .z .z) (.n 297 [0, 1, 1, 0, 0, 0, 1, 1] (.n 919129 .z .z) .z .z) .z)) (.n 310 [1, 1, 1, 1, 0, 0, 1, 1] (.n 731404 .z .z) (.n 309 [0, 1, 1, 1, 0, 0, 1, 1] (.n 1012318 .z .z) (.n 306 [0, 0, 1, 1, 0, 0, 1, 1] (.n 477766 .z .z) .z .z) .z) (.n 312 [0, 0, 0, 0, 1, 0, 1, 1] (.n 289114 .z .z) .z .z))) (.n 327 [0, 1, 0, 1, 1, 0, 1, 1] (.n 538816 .z .z) (.n 323 [2, 1, 1, 0, 1, 0, 1, 1] (.n 404726 .z .z) (.n 322 [1, 1, 1, 0, 1, 0, 1, 1] (.n 32284 .z .z) (.n 321 [0, 1, 1, 0, 1, 0, 1, 1] (.n 96853 .z .z) .z .z) .z) (.n 326 [2, 0, 0, 1, 1, 0, 1, 1] (.n 720971 .z .z) (.n 324 [0, 0, 0, 1, 1, 0, 1, 1] (.n 579268 .z .z) .z .z) .z)) (.n 334 [1, 1, 1, 1, 1, 0, 1, 1] (.n 688153 .z .z) (.n 330 [0, 0, 1, 1, 1, 0, 1, 1] (.n 735244 .z .z) (.n 329 [2, 1, 0, 1, 1, 0, 1, 1] (.n 453833 (.n 226916 .z .z) .z) .z .z) .z) (.n 336 [0, 0, 0, 0, 0, 1, 1, 1] (.n 118606 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g7 : Grp :=
  (.n 360 [0, 0, 0, 0, 1, 1, 1, 1] (.n 106204 .z .z) (.n 352 [1, 1, 0, 1, 0, 1, 1, 1] (.n 780673 .z .z) (.n 345 [0, 1, 1, 0, 0, 1, 1, 1] (.n 173839 .z .z) (.n 343 [1, 0, 1, 0, 0, 1, 1, 1] (.n 549823 .z .z) (.n 341 [2, 1, 0, 0, 0, 1, 1, 1] (.n 795851 .z .z) .z .z) .z) (.n 348 [0, 0, 0, 1, 0, 1, 1, 1] (.n 955969 .z .z) (.n 346 [1, 1, 1, 0, 0, 1, 1, 1] (.n 57946 .z .z) .z .z) .z)) (.n 358 [1, 1, 1, 1, 0, 1, 1, 1] (.n 948829 .z .z) (.n 357 [0, 1, 1, 1, 0, 1, 1, 1] (.n 482698 .z .z) (.n 354 [0, 0, 1, 1, 0, 1, 1, 1] (.n 941866 .z .z) .z .z) .z) (.n 359 [2, 1, 1, 1, 0, 1, 1, 1] (.n 1104206 .z .z) .z .z))) (.n 372 [0, 0, 0, 1, 1, 1, 1, 1] (.n 934168 .z .z) (.n 366 [0, 0, 1, 0, 1, 1, 1, 1] (.n 1125076 .z .z) (.n 365 [2, 1, 0, 0, 1, 1, 1, 1] (.n 1000319 (.n 818744 .z .z) .z) (.n 361 [1, 0, 0, 0, 1, 1, 1, 1] (.n 35401 .z .z) .z .z) .z) (.n 370 [1, 1, 1, 0, 1, 1, 1, 1] (.n 1177909 .z .z) .z .z)) (.n 379 [1, 0, 1, 1, 1, 1, 1, 1] (.n 1181146 .z .z) (.n 378 [0, 0, 1, 1, 1, 1, 1, 1] (.n 1179649 .z .z) (.n 375 [0, 1, 0, 1, 1, 1, 1, 1] (.n 1176661 .z .z) .z .z) .z) (.n 382 [1, 1, 1, 1, 1, 1, 1, 1] (.n 1181893 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 203 [2, 1, 1, 0, 0, 0, 0, 1] (.n 960686 .z .z) (.n 96 [0, 0, 0, 0, 0, 0, 1, 0] (.n 225034 .z .z) (.n 50 [2, 0, 0, 0, 0, 1, 0, 0] (.n 9656 .z .z) g0 g1) (.n 145 [1, 0, 0, 0, 0, 1, 1, 0] (.n 819781 .z .z) g2 g3)) (.n 287 [2, 1, 1, 1, 1, 1, 0, 1] (.n 881363 (.n 440681 .z .z) .z) (.n 244 [1, 1, 0, 0, 0, 1, 0, 1] (.n 760588 .z .z) g4 g5) (.n 339 [0, 1, 0, 0, 0, 1, 1, 1] (.n 71293 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowOK ps [2, 1, 1, 0, 0, 0, 0, 1] (.n 960686 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [0, 0, 0, 0, 0, 0, 1, 0] (.n 225034 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [2, 0, 0, 0, 0, 1, 0, 0] (.n 9656 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [1, 0, 0, 0, 0, 1, 1, 0] (.n 819781 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [2, 1, 1, 1, 1, 1, 0, 1] (.n 881363 (.n 440681 .z .z) .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [1, 1, 0, 0, 0, 1, 0, 1] (.n 760588 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [0, 1, 0, 0, 0, 1, 1, 1] (.n 71293 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 c_g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 249 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 249)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case249


namespace Case253

private abbrev ps : List ℕ := [3, 683, 4049, 85009, 2796203, 31797547, 81776791273, 2822551529460330847604262086149015242689]
private abbrev NE : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^253+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 15 [1, 1, 1, 1, 0, 0, 0, 0] (.n 194786 .z .z) (.n 7 [1, 1, 1, 0, 0, 0, 0, 0] (.n 719261 (.n 256628 .z .z) .z) (.n 2 [0, 1, 0, 0, 0, 0, 0, 0] (.n 609274 .z .z) (.n 1 [1, 0, 0, 0, 0, 0, 0, 0] (.n 322334 (.n 214889 (.n 107444 .z .z) .z) (.n 644669 (.n 429779 .z .z) .z)) .z .z) (.n 4 [0, 0, 1, 0, 0, 0, 0, 0] (.n 1070416 .z .z) .z .z)) (.n 12 [0, 0, 1, 1, 0, 0, 0, 0] (.n 818923 .z .z) (.n 8 [0, 0, 0, 1, 0, 0, 0, 0] (.n 605776 .z .z) .z .z) (.n 14 [0, 1, 1, 1, 0, 0, 0, 0] (.n 584359 .z .z) .z .z))) (.n 28 [0, 0, 1, 1, 1, 0, 0, 0] (.n 479059 .z .z) (.n 21 [1, 0, 1, 0, 1, 0, 0, 0] (.n 725603 (.n 362801 .z .z) .z) (.n 16 [0, 0, 0, 0, 1, 0, 0, 0] (.n 514699 .z .z) .z .z) (.n 27 [1, 1, 0, 1, 1, 0, 0, 0] (.n 428339 (.n 214169 .z .z) (.n 856679 .z .z)) .z .z)) (.n 30 [0, 1, 1, 1, 1, 0, 0, 0] (.n 78571 .z .z) (.n 29 [1, 0, 1, 1, 1, 0, 0, 0] (.n 159686 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 48 [0, 0, 0, 0, 1, 1, 0, 0] (.n 793648 .z .z) (.n 40 [0, 0, 0, 1, 0, 1, 0, 0] (.n 77809 .z .z) (.n 36 [0, 0, 1, 0, 0, 1, 0, 0] (.n 839944 .z .z) (.n 34 [0, 1, 0, 0, 0, 1, 0, 0] (.n 120313 .z .z) .z .z) (.n 38 [0, 1, 1, 0, 0, 1, 0, 0] (.n 220996 .z .z) .z .z)) (.n 42 [0, 1, 0, 1, 0, 1, 0, 0] (.n 1017616 .z .z) (.n 41 [1, 0, 0, 1, 0, 1, 0, 0] (.n 813866 .z .z) .z .z) (.n 46 [0, 1, 1, 1, 0, 1, 0, 0] (.n 821068 .z .z) .z .z))) (.n 59 [1, 1, 0, 1, 1, 1, 0, 0] (.n 979406 (.n 776918 .z .z) .z) (.n 52 [0, 0, 1, 0, 1, 1, 0, 0] (.n 585451 .z .z) (.n 51 [1, 1, 0, 0, 1, 1, 0, 0] (.n 772166 .z .z) .z .z) (.n 56 [0, 0, 0, 1, 1, 1, 0, 0] (.n 1075336 .z .z) .z .z)) (.n 62 [0, 1, 1, 1, 1, 1, 0, 0] (.n 779359 .z .z) (.n 60 [0, 0, 1, 1, 1, 1, 0, 0] (.n 449788 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 80 [0, 0, 0, 0, 1, 0, 1, 0] (.n 469291 .z .z) (.n 73 [1, 0, 0, 1, 0, 0, 1, 0] (.n 1171856 (.n 1161818 .z .z) .z) (.n 70 [0, 1, 1, 0, 0, 0, 1, 0] (.n 945643 .z .z) (.n 66 [0, 1, 0, 0, 0, 0, 1, 0] (.n 752626 .z .z) .z .z) (.n 71 [1, 1, 1, 0, 0, 0, 1, 0] (.n 1142519 (.n 1103144 .z .z) .z) .z .z)) (.n 76 [0, 0, 1, 1, 0, 0, 1, 0] (.n 499714 .z .z) (.n 74 [0, 1, 0, 1, 0, 0, 1, 0] (.n 1013953 .z .z) .z .z) (.n 78 [0, 1, 1, 1, 0, 0, 1, 0] (.n 426421 .z .z) .z .z))) (.n 90 [0, 1, 0, 1, 1, 0, 1, 0] (.n 508759 .z .z) (.n 85 [1, 0, 1, 0, 1, 0, 1, 0] (.n 997259 (.n 498629 .z .z) .z) (.n 83 [1, 1, 0, 0, 1, 0, 1, 0] (.n 805463 (.n 402731 .z .z) .z) .z .z) (.n 88 [0, 0, 0, 1, 1, 0, 1, 0] (.n 5608 .z .z) .z .z)) (.n 92 [0, 0, 1, 1, 1, 0, 1, 0] (.n 683626 .z .z) (.n 91 [1, 1, 0, 1, 1, 0, 1, 0] (.n 169586 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 114 [0, 1, 0, 0, 1, 1, 1, 0] (.n 664486 .z .z) (.n 104 [0, 0, 0, 1, 0, 1, 1, 0] (.n 682171 .z .z) (.n 100 [0, 0, 1, 0, 0, 1, 1, 0] (.n 54841 .z .z) (.n 98 [0, 1, 0, 0, 0, 1, 1, 0] (.n 925579 .z .z) .z .z) (.n 103 [1, 1, 1, 0, 0, 1, 1, 0] (.n 116543 (.n 58271 .z .z) .z) .z .z)) (.n 111 [1, 1, 1, 1, 0, 1, 1, 0] (.n 1076051 .z .z) (.n 110 [0, 1, 1, 1, 0, 1, 1, 0] (.n 864364 .z .z) .z .z) .z)) (.n 123 [1, 1, 0, 1, 1, 1, 1, 0] (.n 1111934 (.n 902054 (.n 586574 .z .z) (.n 1041974 .z .z)) (.n 1164404 (.n 1146914 .z .z) (.n 1173149 .z .z))) (.n 118 [0, 1, 1, 0, 1, 1, 1, 0] (.n 745963 .z .z) (.n 117 [1, 0, 1, 0, 1, 1, 1, 0] (.n 607001 (.n 32108 .z .z) .z) .z .z) (.n 122 [0, 1, 0, 1, 1, 1, 1, 0] (.n 342373 .z .z) .z .z)) (.n 125 [1, 0, 1, 1, 1, 1, 1, 0] (.n 1060256 .z .z) (.n 124 [0, 0, 1, 1, 1, 1, 1, 0] (.n 816979 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 145 [1, 0, 0, 0, 1, 0, 0, 1] (.n 962543 (.n 481271 .z .z) .z) (.n 133 [1, 0, 1, 0, 0, 0, 0, 1] (.n 596369 (.n 298184 (.n 10844 .z .z) .z) (.n 740039 .z .z)) (.n 131 [1, 1, 0, 0, 0, 0, 0, 1] (.n 663023 (.n 331511 .z .z) .z) (.n 128 [0, 0, 0, 0, 0, 0, 0, 1] (.n 537796 .z .z) .z .z) (.n 132 [0, 0, 1, 0, 0, 0, 0, 1] (.n 32533 .z .z) .z .z)) (.n 138 [0, 1, 0, 1, 0, 0, 0, 1] (.n 686659 .z .z) (.n 134 [0, 1, 1, 0, 0, 0, 0, 1] (.n 1072924 .z .z) .z .z) (.n 139 [1, 1, 0, 1, 0, 0, 0, 1] (.n 1016816 .z .z) .z .z))) (.n 154 [0, 1, 0, 1, 1, 0, 0, 1] (.n 1036066 .z .z) (.n 152 [0, 0, 0, 1, 1, 0, 0, 1] (.n 860209 .z .z) (.n 146 [0, 1, 0, 0, 1, 0, 0, 1] (.n 161698 .z .z) .z .z) (.n 153 [1, 0, 0, 1, 1, 0, 0, 1] (.n 286736 .z .z) .z .z)) (.n 160 [0, 0, 0, 0, 0, 1, 0, 1] (.n 166084 .z .z) (.n 158 [0, 1, 1, 1, 1, 0, 0, 1] (.n 41413 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 180 [0, 0, 1, 0, 1, 1, 0, 1] (.n 750913 .z .z) (.n 171 [1, 1, 0, 1, 0, 1, 0, 1] (.n 806969 .z .z) (.n 166 [0, 1, 1, 0, 0, 1, 0, 1] (.n 1004218 .z .z) (.n 165 [1, 0, 1, 0, 0, 1, 0, 1] (.n 1048601 (.n 915308 .z .z) .z) .z .z) (.n 170 [0, 1, 0, 1, 0, 1, 0, 1] (.n 57118 .z .z) .z .z)) (.n 173 [1, 0, 1, 1, 0, 1, 0, 1] (.n 725756 .z .z) (.n 172 [0, 0, 1, 1, 0, 1, 0, 1] (.n 995374 .z .z) .z .z) .z)) (.n 185 [1, 0, 0, 1, 1, 1, 0, 1] (.n 675344 (.n 464309 .z .z) (.n 928619 .z .z)) (.n 183 [1, 1, 1, 0, 1, 1, 0, 1] (.n 685046 .z .z) (.n 182 [0, 1, 1, 0, 1, 1, 0, 1] (.n 873244 .z .z) .z .z) (.n 184 [0, 0, 0, 1, 1, 1, 0, 1] (.n 844138 .z .z) .z .z)) (.n 194 [0, 1, 0, 0, 0, 0, 1, 1] (.n 557233 .z .z) (.n 186 [0, 1, 0, 1, 1, 1, 0, 1] (.n 15079 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 215 [1, 1, 1, 0, 1, 0, 1, 1] (.n 913076 (.n 644258 .z .z) .z) (.n 206 [0, 1, 1, 1, 0, 0, 1, 1] (.n 742363 .z .z) (.n 198 [0, 1, 1, 0, 0, 0, 1, 1] (.n 295246 .z .z) (.n 197 [1, 0, 1, 0, 0, 0, 1, 1] (.n 1031666 .z .z) .z .z) (.n 205 [1, 0, 1, 1, 0, 0, 1, 1] (.n 394403 .z .z) .z .z)) (.n 210 [0, 1, 0, 0, 1, 0, 1, 1] (.n 481204 .z .z) (.n 208 [0, 0, 0, 0, 1, 0, 1, 1] (.n 95863 .z .z) .z .z) (.n 212 [0, 0, 1, 0, 1, 0, 1, 1] (.n 1090846 .z .z) .z .z))) (.n 223 [1, 1, 1, 1, 1, 0, 1, 1] (.n 647756 .z .z) (.n 220 [0, 0, 1, 1, 1, 0, 1, 1] (.n 1166878 .z .z) (.n 216 [0, 0, 0, 1, 1, 0, 1, 1] (.n 656731 .z .z) .z .z) (.n 222 [0, 1, 1, 1, 1, 0, 1, 1] (.n 761374 .z .z) .z .z)) (.n 227 [1, 1, 0, 0, 0, 1, 1, 1] (.n 929306 (.n 676718 .z .z) .z) (.n 224 [0, 0, 0, 0, 0, 1, 1, 1] (.n 233371 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g7 : Grp :=
  (.n 241 [1, 0, 0, 0, 1, 1, 1, 1] (.n 575123 (.n 287561 .z .z) .z) (.n 234 [0, 1, 0, 1, 0, 1, 1, 1] (.n 1092229 .z .z) (.n 230 [0, 1, 1, 0, 0, 1, 1, 1] (.n 452359 .z .z) (.n 229 [1, 0, 1, 0, 0, 1, 1, 1] (.n 162314 .z .z) .z .z) (.n 232 [0, 0, 0, 1, 0, 1, 1, 1] (.n 217003 .z .z) .z .z)) (.n 236 [0, 0, 1, 1, 0, 1, 1, 1] (.n 203506 .z .z) (.n 235 [1, 1, 0, 1, 0, 1, 1, 1] (.n 364076 .z .z) .z .z) .z)) (.n 249 [1, 0, 0, 1, 1, 1, 1, 1] (.n 981056 .z .z) (.n 246 [0, 1, 1, 0, 1, 1, 1, 1] (.n 1054381 .z .z) (.n 244 [0, 0, 1, 0, 1, 1, 1, 1] (.n 368509 .z .z) .z .z) (.n 248 [0, 0, 0, 1, 1, 1, 1, 1] (.n 579379 .z .z) .z .z)) (.n 254 [0, 1, 1, 1, 1, 1, 1, 1] (.n 1181893 .z .z) (.n 250 [0, 1, 0, 1, 1, 1, 1, 1] (.n 1175821 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 126 [0, 1, 1, 1, 1, 1, 1, 0] (.n 913141 .z .z) (.n 64 [0, 0, 0, 0, 0, 0, 1, 0] (.n 1101469 .z .z) (.n 33 [1, 0, 0, 0, 0, 1, 0, 0] (.n 694841 (.n 207788 .z .z) .z) g0 g1) (.n 96 [0, 0, 0, 0, 0, 1, 1, 0] (.n 1038868 .z .z) g2 g3)) (.n 196 [0, 0, 1, 0, 0, 0, 1, 1] (.n 731209 .z .z) (.n 162 [0, 1, 0, 0, 0, 1, 0, 1] (.n 361906 .z .z) g4 g5) (.n 228 [0, 0, 1, 0, 0, 1, 1, 1] (.n 486943 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowOK ps [0, 1, 1, 1, 1, 1, 1, 0] (.n 913141 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [0, 0, 0, 0, 0, 0, 1, 0] (.n 1101469 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [1, 0, 0, 0, 0, 1, 0, 0] (.n 694841 (.n 207788 .z .z) .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [0, 0, 0, 0, 0, 1, 1, 0] (.n 1038868 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [0, 0, 1, 0, 0, 0, 1, 1] (.n 731209 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [0, 1, 0, 0, 0, 1, 0, 1] (.n 361906 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [0, 0, 1, 0, 0, 1, 1, 1] (.n 486943 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 c_g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 253 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 253)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case253


namespace Case261

private abbrev ps : List ℕ := [3, 19, 59, 523, 3033169, 6929826139, 96076791871613611, 3453412901832690553, 33563856450515702761]
private abbrev NE : List ℕ := [3, 1, 1, 1, 1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^261+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 69 [1, 1, 0, 0, 0, 1, 0, 0, 0] (.n 203314 .z .z) (.n 36 [0, 1, 0, 0, 1, 0, 0, 0, 0] (.n 1145428 .z .z) (.n 22 [2, 1, 0, 1, 0, 0, 0, 0, 0] (.n 333904 .z .z) (.n 14 [2, 1, 1, 0, 0, 0, 0, 0, 0] (.n 796396 .z .z) (.n 6 [2, 1, 0, 0, 0, 0, 0, 0, 0] (.n 893488 .z .z) (.n 1 [1, 0, 0, 0, 0, 0, 0, 0, 0] (.n 107359 .z .z) .z .z) (.n 12 [0, 1, 1, 0, 0, 0, 0, 0, 0] (.n 76198 .z .z) .z .z)) (.n 17 [1, 0, 0, 1, 0, 0, 0, 0, 0] (.n 122236 .z .z) (.n 16 [0, 0, 0, 1, 0, 0, 0, 0, 0] (.n 366709 .z .z) .z .z) (.n 21 [1, 1, 0, 1, 0, 0, 0, 0, 0] (.n 1001713 .z .z) .z .z))) (.n 29 [1, 1, 1, 1, 0, 0, 0, 0, 0] (.n 237331 .z .z) (.n 27 [3, 0, 1, 1, 0, 0, 0, 0, 0] (.n 763676 .z .z) (.n 25 [1, 0, 1, 1, 0, 0, 0, 0, 0] (.n 963613 .z .z) .z .z) (.n 28 [0, 1, 1, 1, 0, 0, 0, 0, 0] (.n 711994 .z .z) .z .z)) (.n 32 [0, 0, 0, 0, 1, 0, 0, 0, 0] (.n 489031 .z .z) (.n 31 [3, 1, 1, 1, 0, 0, 0, 0, 0] (.n 289013 (.n 144506 .z .z) .z) .z .z) .z))) (.n 52 [0, 1, 0, 1, 1, 0, 0, 0, 0] (.n 1123069 .z .z) (.n 44 [0, 1, 1, 0, 1, 0, 0, 0, 0] (.n 940891 .z .z) (.n 38 [2, 1, 0, 0, 1, 0, 0, 0, 0] (.n 1046521 .z .z) (.n 37 [1, 1, 0, 0, 1, 0, 0, 0, 0] (.n 775774 .z .z) .z .z) (.n 40 [0, 0, 1, 0, 1, 0, 0, 0, 0] (.n 148513 .z .z) .z .z)) (.n 47 [3, 1, 1, 0, 1, 0, 0, 0, 0] (.n 166169 (.n 83084 .z .z) .z) (.n 46 [2, 1, 1, 0, 1, 0, 0, 0, 0] (.n 498508 .z .z) .z .z) (.n 49 [1, 0, 0, 1, 1, 0, 0, 0, 0] (.n 21403 .z .z) .z .z))) (.n 62 [2, 1, 1, 1, 1, 0, 0, 0, 0] (.n 816754 .z .z) (.n 57 [1, 0, 1, 1, 1, 0, 0, 0, 0] (.n 461101 .z .z) (.n 53 [1, 1, 0, 1, 1, 0, 0, 0, 0] (.n 374356 .z .z) .z .z) (.n 61 [1, 1, 1, 1, 1, 0, 0, 0, 0] (.n 86473 .z .z) .z .z)) (.n 68 [0, 1, 0, 0, 0, 1, 0, 0, 0] (.n 609943 .z .z) (.n 64 [0, 0, 0, 0, 0, 1, 0, 0, 0] (.n 951871 .z .z) .z .z) .z)))) (.n 102 [2, 1, 0, 0, 1, 1, 0, 0, 0] (.n 1038343 .z .z) (.n 91 [3, 0, 1, 1, 0, 1, 0, 0, 0] (.n 861203 (.n 430601 .z .z) .z) (.n 78 [2, 1, 1, 0, 0, 1, 0, 0, 0] (.n 141373 .z .z) (.n 73 [1, 0, 1, 0, 0, 1, 0, 0, 0] (.n 966919 .z .z) (.n 72 [0, 0, 1, 0, 0, 1, 0, 0, 0] (.n 536968 .z .z) .z .z) (.n 76 [0, 1, 1, 0, 0, 1, 0, 0, 0] (.n 90466 .z .z) .z .z)) (.n 84 [0, 1, 0, 1, 0, 1, 0, 0, 0] (.n 233929 .z .z) (.n 81 [1, 0, 0, 1, 0, 1, 0, 0, 0] (.n 1087588 .z .z) .z .z) (.n 88 [0, 0, 1, 1, 0, 1, 0, 0, 0] (.n 796489 .z .z) .z .z))) (.n 96 [0, 0, 0, 0, 1, 1, 0, 0, 0] (.n 272488 .z .z) (.n 94 [2, 1, 1, 1, 0, 1, 0, 0, 0] (.n 11569 .z .z) (.n 93 [1, 1, 1, 1, 0, 1, 0, 0, 0] (.n 34708 .z .z) .z .z) (.n 95 [3, 1, 1, 1, 0, 1, 0, 0, 0] (.n 791786 .z .z) .z .z)) (.n 100 [0, 1, 0, 0, 1, 1, 0, 0, 0] (.n 1071826 .z .z) (.n 97 [1, 0, 0, 0, 1, 1, 0, 0, 0] (.n 90829 .z .z) .z .z) .z))) (.n 117 [1, 1, 0, 1, 1, 1, 0, 0, 0] (.n 598033 .z .z) (.n 110 [2, 1, 1, 0, 1, 1, 0, 0, 0] (.n 939076 .z .z) (.n 108 [0, 1, 1, 0, 1, 1, 0, 0, 0] (.n 178423 .z .z) (.n 107 [3, 0, 1, 0, 1, 1, 0, 0, 0] (.n 300224 (.n 38009 (.n 19004 .z .z) .z) (.n 600449 .z .z)) .z .z) (.n 109 [1, 1, 1, 0, 1, 1, 0, 0, 0] (.n 453439 .z .z) .z .z)) (.n 113 [1, 0, 0, 1, 1, 1, 0, 0, 0] (.n 725581 .z .z) (.n 112 [0, 0, 0, 1, 1, 1, 0, 0, 0] (.n 994849 .z .z) .z .z) .z)) (.n 124 [0, 1, 1, 1, 1, 1, 0, 0, 0] (.n 370954 .z .z) (.n 121 [1, 0, 1, 1, 1, 1, 0, 0, 0] (.n 773518 .z .z) (.n 118 [2, 1, 0, 1, 1, 1, 0, 0, 0] (.n 987274 .z .z) .z .z) (.n 123 [3, 0, 1, 1, 1, 1, 0, 0, 0] (.n 85946 .z .z) .z .z)) (.n 128 [0, 0, 0, 0, 0, 0, 1, 0, 0] (.n 619618 .z .z) (.n 127 [3, 1, 1, 1, 1, 1, 0, 0, 0] (.n 626573 (.n 313286 .z .z) .z) .z .z) .z)))))

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 189 [1, 1, 1, 1, 1, 0, 1, 0, 0] (.n 973438 .z .z) (.n 160 [0, 0, 0, 0, 1, 0, 1, 0, 0] (.n 414646 .z .z) (.n 145 [1, 0, 0, 1, 0, 0, 1, 0, 0] (.n 47851 .z .z) (.n 139 [3, 0, 1, 0, 0, 0, 1, 0, 0] (.n 795914 (.n 542699 (.n 409934 .z .z) .z) (.n 1085399 (.n 988904 .z .z) .z)) (.n 134 [2, 1, 0, 0, 0, 0, 1, 0, 0] (.n 273178 .z .z) (.n 132 [0, 1, 0, 0, 0, 0, 1, 0, 0] (.n 94816 .z .z) .z .z) (.n 136 [0, 0, 1, 0, 0, 0, 1, 0, 0] (.n 431176 .z .z) .z .z)) (.n 142 [2, 1, 1, 0, 0, 0, 1, 0, 0] (.n 64726 .z .z) (.n 141 [1, 1, 1, 0, 0, 0, 1, 0, 0] (.n 194179 .z .z) .z .z) (.n 144 [0, 0, 0, 1, 0, 0, 1, 0, 0] (.n 143554 .z .z) .z .z))) (.n 156 [0, 1, 1, 1, 0, 0, 1, 0, 0] (.n 270034 .z .z) (.n 150 [2, 1, 0, 1, 0, 0, 1, 0, 0] (.n 457009 .z .z) (.n 149 [1, 1, 0, 1, 0, 0, 1, 0, 0] (.n 189133 .z .z) .z .z) (.n 153 [1, 0, 1, 1, 0, 0, 1, 0, 0] (.n 922288 .z .z) .z .z)) (.n 159 [3, 1, 1, 1, 0, 0, 1, 0, 0] (.n 749156 (.n 316418 .z .z) .z) (.n 157 [1, 1, 1, 1, 0, 0, 1, 0, 0] (.n 483976 .z .z) .z .z) .z))) (.n 175 [3, 1, 1, 0, 1, 0, 1, 0, 0] (.n 180959 (.n 90479 .z .z) (.n 361919 .z .z)) (.n 168 [0, 0, 1, 0, 1, 0, 1, 0, 0] (.n 107188 .z .z) (.n 165 [1, 1, 0, 0, 1, 0, 1, 0, 0] (.n 712264 .z .z) (.n 164 [0, 1, 0, 0, 1, 0, 1, 0, 0] (.n 954898 .z .z) .z .z) (.n 166 [2, 1, 0, 0, 1, 0, 1, 0, 0] (.n 237421 .z .z) .z .z)) (.n 172 [0, 1, 1, 0, 1, 0, 1, 0, 0] (.n 316666 .z .z) (.n 169 [1, 0, 1, 0, 1, 0, 1, 0, 0] (.n 429694 .z .z) .z .z) (.n 174 [2, 1, 1, 0, 1, 0, 1, 0, 0] (.n 1085758 .z .z) .z .z))) (.n 184 [0, 0, 1, 1, 1, 0, 1, 0, 0] (.n 1118824 .z .z) (.n 180 [0, 1, 0, 1, 1, 0, 1, 0, 0] (.n 923839 .z .z) (.n 177 [1, 0, 0, 1, 1, 0, 1, 0, 0] (.n 335473 .z .z) .z .z) (.n 181 [1, 1, 0, 1, 1, 0, 1, 0, 0] (.n 701911 .z .z) .z .z)) (.n 187 [3, 0, 1, 1, 1, 0, 1, 0, 0] (.n 216533 (.n 108266 .z .z) .z) (.n 185 [1, 0, 1, 1, 1, 0, 1, 0, 0] (.n 766906 .z .z) .z .z) .z)))) (.n 223 [3, 1, 1, 1, 0, 1, 1, 0, 0] (.n 904451 .z .z) (.n 209 [1, 0, 0, 1, 0, 1, 1, 0, 0] (.n 781783 .z .z) (.n 200 [0, 0, 1, 0, 0, 1, 1, 0, 0] (.n 297283 .z .z) (.n 192 [0, 0, 0, 0, 0, 1, 1, 0, 0] (.n 993196 .z .z) (.n 190 [2, 1, 1, 1, 1, 0, 1, 0, 0] (.n 718444 .z .z) .z .z) (.n 198 [2, 1, 0, 0, 0, 1, 1, 0, 0] (.n 538006 .z .z) .z .z)) (.n 204 [0, 1, 1, 0, 0, 1, 1, 0, 0] (.n 202261 .z .z) (.n 201 [1, 0, 1, 0, 0, 1, 1, 0, 0] (.n 99094 .z .z) .z .z) (.n 207 [3, 1, 1, 0, 0, 1, 1, 0, 0] (.n 726014 (.n 270134 .z .z) (.n 953954 .z .z)) .z .z))) (.n 219 [3, 0, 1, 1, 0, 1, 1, 0, 0] (.n 909971 (.n 638048 .z .z) .z) (.n 213 [1, 1, 0, 1, 0, 1, 1, 0, 0] (.n 414376 .z .z) (.n 212 [0, 1, 0, 1, 0, 1, 1, 0, 0] (.n 61234 .z .z) .z .z) (.n 217 [1, 0, 1, 1, 0, 1, 1, 0, 0] (.n 1014856 .z .z) .z .z)) (.n 222 [2, 1, 1, 1, 0, 1, 1, 0, 0] (.n 349564 .z .z) (.n 221 [1, 1, 1, 1, 0, 1, 1, 0, 0] (.n 1048693 .z .z) .z .z) .z))) (.n 236 [0, 1, 1, 0, 1, 1, 1, 0, 0] (.n 632563 .z .z) (.n 230 [2, 1, 0, 0, 1, 1, 1, 0, 0] (.n 469798 .z .z) (.n 225 [1, 0, 0, 0, 1, 1, 1, 0, 0] (.n 776824 .z .z) (.n 224 [0, 0, 0, 0, 1, 1, 1, 0, 0] (.n 1148578 .z .z) .z .z) (.n 228 [0, 1, 0, 0, 1, 1, 1, 0, 0] (.n 682501 .z .z) .z .z)) (.n 235 [3, 0, 1, 0, 1, 1, 1, 0, 0] (.n 1145519 .z .z) (.n 232 [0, 0, 1, 0, 1, 1, 1, 0, 0] (.n 199756 .z .z) .z .z) .z)) (.n 241 [1, 0, 0, 1, 1, 1, 1, 0, 0] (.n 1097506 .z .z) (.n 238 [2, 1, 1, 0, 1, 1, 1, 0, 0] (.n 989536 .z .z) (.n 237 [1, 1, 1, 0, 1, 1, 1, 0, 0] (.n 604819 .z .z) .z .z) (.n 240 [0, 0, 0, 1, 1, 1, 1, 0, 0] (.n 928729 .z .z) .z .z)) (.n 246 [2, 1, 0, 1, 1, 1, 1, 0, 0] (.n 122929 .z .z) (.n 245 [1, 1, 0, 1, 1, 1, 1, 0, 0] (.n 368788 .z .z) .z .z) .z)))))

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 315 [3, 0, 1, 1, 1, 0, 0, 1, 0] (.n 457049 (.n 383624 (.n 352604 (.n 228524 .z .z) .z) (.n 391379 .z .z)) (.n 782759 (.n 767249 (.n 705209 .z .z) .z) (.n 914099 .z .z))) (.n 277 [1, 1, 0, 1, 0, 0, 0, 1, 0] (.n 425164 .z .z) (.n 265 [1, 0, 1, 0, 0, 0, 0, 1, 0] (.n 533833 .z .z) (.n 256 [0, 0, 0, 0, 0, 0, 0, 1, 0] (.n 1118824 .z .z) (.n 253 [1, 1, 1, 1, 1, 1, 1, 0, 0] (.n 487021 .z .z) (.n 251 [3, 0, 1, 1, 1, 1, 1, 0, 0] (.n 1028156 .z .z) .z .z) (.n 255 [3, 1, 1, 1, 1, 1, 1, 0, 0] (.n 54113 .z .z) .z .z)) (.n 261 [1, 1, 0, 0, 0, 0, 0, 1, 0] (.n 164773 .z .z) (.n 257 [1, 0, 0, 0, 0, 0, 0, 1, 0] (.n 766906 .z .z) .z .z) (.n 262 [2, 1, 0, 0, 0, 0, 0, 1, 0] (.n 842854 .z .z) .z .z))) (.n 271 [3, 1, 1, 0, 0, 0, 0, 1, 0] (.n 51503 .z .z) (.n 268 [0, 1, 1, 0, 0, 0, 0, 1, 0] (.n 208699 .z .z) (.n 267 [3, 0, 1, 0, 0, 0, 0, 1, 0] (.n 978566 .z .z) .z .z) (.n 269 [1, 1, 1, 0, 0, 0, 0, 1, 0] (.n 463531 .z .z) .z .z)) (.n 276 [0, 1, 0, 1, 0, 0, 0, 1, 0] (.n 93598 .z .z) (.n 272 [0, 0, 0, 1, 0, 0, 0, 1, 0] (.n 596476 .z .z) .z .z) .z))) (.n 301 [1, 1, 1, 0, 1, 0, 0, 1, 0] (.n 278743 .z .z) (.n 287 [3, 1, 1, 1, 0, 0, 0, 1, 0] (.n 688169 (.n 194444 .z .z) .z) (.n 284 [0, 1, 1, 1, 0, 0, 0, 1, 0] (.n 522421 .z .z) (.n 280 [0, 0, 1, 1, 0, 0, 0, 1, 0] (.n 470848 .z .z) .z .z) (.n 286 [2, 1, 1, 1, 0, 0, 0, 1, 0] (.n 583333 .z .z) .z .z)) (.n 292 [0, 1, 0, 0, 1, 0, 0, 1, 0] (.n 879904 .z .z) (.n 289 [1, 0, 0, 0, 1, 0, 0, 1, 0] (.n 451183 .z .z) .z .z) (.n 293 [1, 1, 0, 0, 1, 0, 0, 1, 0] (.n 1081231 .z .z) .z .z))) (.n 305 [1, 0, 0, 1, 1, 0, 0, 1, 0] (.n 809884 .z .z) (.n 303 [3, 1, 1, 0, 1, 0, 0, 1, 0] (.n 30971 .z .z) (.n 302 [2, 1, 1, 0, 1, 0, 0, 1, 0] (.n 92914 .z .z) .z .z) (.n 304 [0, 0, 0, 1, 1, 0, 0, 1, 0] (.n 65863 .z .z) .z .z)) (.n 312 [0, 0, 1, 1, 1, 0, 0, 1, 0] (.n 1042786 .z .z) (.n 310 [2, 1, 0, 1, 1, 0, 0, 1, 0] (.n 55678 .z .z) .z .z) .z)))) (.n 347 [3, 0, 1, 1, 0, 1, 0, 1, 0] (.n 145454 .z .z) (.n 334 [2, 1, 1, 0, 0, 1, 0, 1, 0] (.n 627964 .z .z) (.n 325 [1, 1, 0, 0, 0, 1, 0, 1, 0] (.n 51586 .z .z) (.n 317 [1, 1, 1, 1, 1, 0, 0, 1, 0] (.n 744019 .z .z) (.n 316 [0, 1, 1, 1, 1, 0, 0, 1, 0] (.n 1050163 .z .z) .z .z) (.n 321 [1, 0, 0, 0, 0, 1, 0, 1, 0] (.n 980143 .z .z) .z .z)) (.n 329 [1, 0, 1, 0, 0, 1, 0, 1, 0] (.n 337126 .z .z) (.n 328 [0, 0, 1, 0, 0, 1, 0, 1, 0] (.n 1011379 .z .z) .z .z) (.n 331 [3, 0, 1, 0, 0, 1, 0, 1, 0] (.n 431423 (.n 215711 .z .z) .z) .z .z))) (.n 340 [0, 1, 0, 1, 0, 1, 0, 1, 0] (.n 687286 .z .z) (.n 336 [0, 0, 0, 1, 0, 1, 0, 1, 0] (.n 57598 .z .z) (.n 335 [3, 1, 1, 0, 0, 1, 0, 1, 0] (.n 209321 .z .z) .z .z) (.n 337 [1, 0, 0, 1, 0, 1, 0, 1, 0] (.n 413164 .z .z) .z .z)) (.n 344 [0, 0, 1, 1, 0, 1, 0, 1, 0] (.n 381586 .z .z) (.n 342 [2, 1, 0, 1, 0, 1, 0, 1, 0] (.n 732973 .z .z) .z .z) .z))) (.n 361 [1, 0, 1, 0, 1, 1, 0, 1, 0] (.n 558628 .z .z) (.n 353 [1, 0, 0, 0, 1, 1, 0, 1, 0] (.n 1047916 .z .z) (.n 349 [1, 1, 1, 1, 0, 1, 0, 1, 0] (.n 317719 .z .z) (.n 348 [0, 1, 1, 1, 0, 1, 0, 1, 0] (.n 953158 .z .z) .z .z) (.n 352 [0, 0, 0, 0, 1, 1, 0, 1, 0] (.n 779959 .z .z) .z .z)) (.n 358 [2, 1, 0, 0, 1, 1, 0, 1, 0] (.n 992929 .z .z) (.n 357 [1, 1, 0, 0, 1, 1, 0, 1, 0] (.n 614998 .z .z) .z .z) .z)) (.n 368 [0, 0, 0, 1, 1, 1, 0, 1, 0] (.n 555151 .z .z) (.n 365 [1, 1, 1, 0, 1, 1, 0, 1, 0] (.n 651451 .z .z) (.n 364 [0, 1, 1, 0, 1, 1, 0, 1, 0] (.n 772459 .z .z) .z .z) (.n 367 [3, 1, 1, 0, 1, 1, 0, 1, 0] (.n 72383 (.n 36191 .z .z) .z) .z .z)) (.n 373 [1, 1, 0, 1, 1, 1, 0, 1, 0] (.n 507379 .z .z) (.n 372 [0, 1, 0, 1, 1, 1, 0, 1, 0] (.n 340243 .z .z) .z .z) .z)))))

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 440 [0, 0, 1, 1, 1, 0, 1, 1, 0] (.n 811366 .z .z) (.n 412 [0, 1, 1, 1, 0, 0, 1, 1, 0] (.n 11296 .z .z) (.n 393 [1, 0, 1, 0, 0, 0, 1, 1, 0] (.n 385063 .z .z) (.n 383 [3, 1, 1, 1, 1, 1, 0, 1, 0] (.n 54374 .z .z) (.n 377 [1, 0, 1, 1, 1, 1, 0, 1, 0] (.n 1024774 .z .z) (.n 376 [0, 0, 1, 1, 1, 1, 0, 1, 0] (.n 710533 .z .z) .z .z) (.n 382 [2, 1, 1, 1, 1, 1, 0, 1, 0] (.n 163123 .z .z) .z .z)) (.n 385 [1, 0, 0, 0, 0, 0, 1, 1, 0] (.n 262741 .z .z) (.n 384 [0, 0, 0, 0, 0, 0, 1, 1, 0] (.n 788224 .z .z) .z .z) (.n 389 [1, 1, 0, 0, 0, 0, 1, 1, 0] (.n 760288 .z .z) .z .z))) (.n 405 [1, 1, 0, 1, 0, 0, 1, 1, 0] (.n 616129 .z .z) (.n 397 [1, 1, 1, 0, 0, 0, 1, 1, 0] (.n 393496 .z .z) (.n 395 [3, 0, 1, 0, 0, 0, 1, 1, 0] (.n 962036 .z .z) .z .z) (.n 404 [0, 1, 0, 1, 0, 0, 1, 1, 0] (.n 666493 .z .z) .z .z)) (.n 408 [0, 0, 1, 1, 0, 0, 1, 1, 0] (.n 214633 .z .z) (.n 406 [2, 1, 0, 1, 0, 0, 1, 1, 0] (.n 599341 .z .z) .z .z) .z))) (.n 427 [3, 0, 1, 0, 1, 0, 1, 1, 0] (.n 1643 (.n 821 .z .z) .z) (.n 420 [0, 1, 0, 0, 1, 0, 1, 1, 0] (.n 75589 .z .z) (.n 415 [3, 1, 1, 1, 0, 0, 1, 1, 0] (.n 339299 (.n 169649 (.n 84824 .z .z) (.n 175304 .z .z)) (.n 633359 (.n 350609 .z .z) (.n 678599 .z .z))) (.n 414 [2, 1, 1, 1, 0, 0, 1, 1, 0] (.n 1051828 .z .z) .z .z) (.n 417 [1, 0, 0, 0, 1, 0, 1, 1, 0] (.n 872698 .z .z) .z .z)) (.n 425 [1, 0, 1, 0, 1, 0, 1, 1, 0] (.n 14791 .z .z) (.n 421 [1, 1, 0, 0, 1, 0, 1, 1, 0] (.n 419161 .z .z) .z .z) .z)) (.n 432 [0, 0, 0, 1, 1, 0, 1, 1, 0] (.n 594823 .z .z) (.n 430 [2, 1, 1, 0, 1, 0, 1, 1, 0] (.n 62464 .z .z) (.n 429 [1, 1, 1, 0, 1, 0, 1, 1, 0] (.n 187393 .z .z) .z .z) (.n 431 [3, 1, 1, 0, 1, 0, 1, 1, 0] (.n 808751 .z .z) .z .z)) (.n 438 [2, 1, 0, 1, 1, 0, 1, 1, 0] (.n 190093 .z .z) (.n 433 [1, 0, 0, 1, 1, 0, 1, 1, 0] (.n 198274 .z .z) .z .z) .z)))) (.n 468 [0, 1, 0, 1, 0, 1, 1, 1, 0] (.n 1072696 .z .z) (.n 457 [1, 0, 1, 0, 0, 1, 1, 1, 0] (.n 907411 .z .z) (.n 449 [1, 0, 0, 0, 0, 1, 1, 1, 0] (.n 352003 .z .z) (.n 444 [0, 1, 1, 1, 1, 0, 1, 1, 0] (.n 229318 .z .z) (.n 443 [3, 0, 1, 1, 1, 0, 1, 1, 0] (.n 467789 (.n 233894 .z .z) .z) .z .z) (.n 446 [2, 1, 1, 1, 1, 0, 1, 1, 0] (.n 944731 .z .z) .z .z)) (.n 453 [1, 1, 0, 0, 0, 1, 1, 1, 0] (.n 267346 .z .z) (.n 452 [0, 1, 0, 0, 0, 1, 1, 1, 0] (.n 802039 .z .z) .z .z) (.n 456 [0, 0, 1, 0, 0, 1, 1, 1, 0] (.n 358444 .z .z) .z .z))) (.n 463 [3, 1, 1, 0, 0, 1, 1, 1, 0] (.n 191921 .z .z) (.n 461 [1, 1, 1, 0, 0, 1, 1, 1, 0] (.n 545398 .z .z) (.n 459 [3, 0, 1, 0, 0, 1, 1, 1, 0] (.n 100823 (.n 50411 .z .z) .z) .z .z) (.n 462 [2, 1, 1, 0, 0, 1, 1, 1, 0] (.n 575764 .z .z) .z .z)) (.n 465 [1, 0, 0, 1, 0, 1, 1, 1, 0] (.n 884269 .z .z) (.n 464 [0, 0, 0, 1, 0, 1, 1, 1, 0] (.n 289018 .z .z) .z .z) .z))) (.n 485 [1, 1, 0, 0, 1, 1, 1, 1, 0] (.n 125623 .z .z) (.n 477 [1, 1, 1, 1, 0, 1, 1, 1, 0] (.n 186349 .z .z) (.n 472 [0, 0, 1, 1, 0, 1, 1, 1, 0] (.n 1166761 .z .z) (.n 470 [2, 1, 0, 1, 0, 1, 1, 1, 0] (.n 119188 .z .z) .z .z) (.n 476 [0, 1, 1, 1, 0, 1, 1, 1, 0] (.n 559048 .z .z) .z .z)) (.n 480 [0, 0, 0, 0, 1, 1, 1, 1, 0] (.n 69169 .z .z) (.n 478 [2, 1, 1, 1, 0, 1, 1, 1, 0] (.n 62116 .z .z) .z .z) .z)) (.n 492 [0, 1, 1, 0, 1, 1, 1, 1, 0] (.n 827704 .z .z) (.n 489 [1, 0, 1, 0, 1, 1, 1, 1, 0] (.n 120583 .z .z) (.n 486 [2, 1, 0, 0, 1, 1, 1, 1, 0] (.n 829804 .z .z) .z .z) (.n 491 [3, 0, 1, 0, 1, 1, 1, 1, 0] (.n 276041 .z .z) .z .z)) (.n 495 [3, 1, 1, 0, 1, 1, 1, 1, 0] (.n 847031 (.n 512168 .z .z) .z) (.n 493 [1, 1, 1, 0, 1, 1, 1, 1, 0] (.n 1063831 .z .z) .z .z) .z)))))

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 576 [0, 0, 0, 0, 0, 1, 0, 0, 1] (.n 1075846 .z .z) (.n 537 [1, 0, 1, 1, 0, 0, 0, 0, 1] (.n 839638 .z .z) (.n 518 [2, 1, 0, 0, 0, 0, 0, 0, 1] (.n 587683 .z .z) (.n 508 [0, 1, 1, 1, 1, 1, 1, 1, 0] (.n 851281 .z .z) (.n 504 [0, 0, 1, 1, 1, 1, 1, 1, 0] (.n 809713 .z .z) (.n 500 [0, 1, 0, 1, 1, 1, 1, 1, 0] (.n 586018 .z .z) .z .z) (.n 505 [1, 0, 1, 1, 1, 1, 1, 1, 0] (.n 1057834 .z .z) .z .z)) (.n 512 [0, 0, 0, 0, 0, 0, 0, 0, 1] (.n 32803 .z .z) (.n 510 [2, 1, 1, 1, 1, 1, 1, 1, 0] (.n 619873 .z .z) .z .z) (.n 516 [0, 1, 0, 0, 0, 0, 0, 0, 1] (.n 561571 .z .z) .z .z))) (.n 526 [2, 1, 1, 0, 0, 0, 0, 0, 1] (.n 1151791 .z .z) (.n 523 [3, 0, 1, 0, 0, 0, 0, 0, 1] (.n 203309 (.n 101654 .z .z) (.n 641774 .z .z)) (.n 520 [0, 0, 1, 0, 0, 0, 0, 0, 1] (.n 761776 .z .z) .z .z) (.n 524 [0, 1, 1, 0, 0, 0, 0, 0, 1] (.n 910963 .z .z) .z .z)) (.n 533 [1, 1, 0, 1, 0, 0, 0, 0, 1] (.n 803353 .z .z) (.n 528 [0, 0, 0, 1, 0, 0, 0, 0, 1] (.n 879139 .z .z) .z .z) .z))) (.n 559 [3, 1, 1, 0, 1, 0, 0, 0, 1] (.n 629009 (.n 314504 .z .z) (.n 748199 .z .z)) (.n 550 [2, 1, 0, 0, 1, 0, 0, 0, 1] (.n 236551 .z .z) (.n 541 [1, 1, 1, 1, 0, 0, 0, 0, 1] (.n 915061 .z .z) (.n 539 [3, 0, 1, 1, 0, 0, 0, 0, 1] (.n 1143866 .z .z) .z .z) (.n 548 [0, 1, 0, 0, 1, 0, 0, 0, 1] (.n 947068 .z .z) .z .z)) (.n 553 [1, 0, 1, 0, 1, 0, 0, 0, 1] (.n 8179 .z .z) (.n 552 [0, 0, 1, 0, 1, 0, 0, 0, 1] (.n 24538 .z .z) .z .z) (.n 556 [0, 1, 1, 0, 1, 0, 0, 0, 1] (.n 436726 .z .z) .z .z))) (.n 569 [1, 0, 1, 1, 1, 0, 0, 0, 1] (.n 196621 .z .z) (.n 564 [0, 1, 0, 1, 1, 0, 0, 0, 1] (.n 89944 .z .z) (.n 561 [1, 0, 0, 1, 1, 0, 0, 0, 1] (.n 963613 .z .z) .z .z) (.n 565 [1, 1, 0, 1, 1, 0, 0, 0, 1] (.n 423946 .z .z) .z .z)) (.n 574 [2, 1, 1, 1, 1, 0, 0, 0, 1] (.n 957259 .z .z) (.n 571 [3, 0, 1, 1, 1, 0, 0, 0, 1] (.n 547133 (.n 273566 .z .z) .z) .z .z) .z)))) (.n 607 [3, 1, 1, 1, 0, 1, 0, 0, 1] (.n 196706 .z .z) (.n 591 [3, 1, 1, 0, 0, 1, 0, 0, 1] (.n 617264 (.n 224894 (.n 52634 .z .z) (.n 449789 .z .z)) (.n 899579 (.n 703394 .z .z) (.n 942644 .z .z))) (.n 584 [0, 0, 1, 0, 0, 1, 0, 0, 1] (.n 999808 .z .z) (.n 581 [1, 1, 0, 0, 0, 1, 0, 0, 1] (.n 765334 .z .z) (.n 580 [0, 1, 0, 0, 0, 1, 0, 0, 1] (.n 1114108 .z .z) .z .z) (.n 582 [2, 1, 0, 0, 0, 1, 0, 0, 1] (.n 1043041 .z .z) .z .z)) (.n 588 [0, 1, 1, 0, 0, 1, 0, 0, 1] (.n 239236 .z .z) (.n 585 [1, 0, 1, 0, 0, 1, 0, 0, 1] (.n 727234 .z .z) .z .z) (.n 590 [2, 1, 1, 0, 0, 1, 0, 0, 1] (.n 157903 .z .z) .z .z))) (.n 603 [3, 0, 1, 1, 0, 1, 0, 0, 1] (.n 191738 .z .z) (.n 596 [0, 1, 0, 1, 0, 1, 0, 0, 1] (.n 151279 .z .z) (.n 593 [1, 0, 0, 1, 0, 1, 0, 0, 1] (.n 170173 .z .z) .z .z) (.n 600 [0, 0, 1, 1, 0, 1, 0, 0, 1] (.n 449359 .z .z) .z .z)) (.n 606 [2, 1, 1, 1, 0, 1, 0, 0, 1] (.n 590119 .z .z) (.n 605 [1, 1, 1, 1, 0, 1, 0, 0, 1] (.n 588463 .z .z) .z .z) .z))) (.n 622 [2, 1, 1, 0, 1, 1, 0, 0, 1] (.n 343996 .z .z) (.n 614 [2, 1, 0, 0, 1, 1, 0, 0, 1] (.n 203578 .z .z) (.n 609 [1, 0, 0, 0, 1, 1, 0, 0, 1] (.n 966919 .z .z) (.n 608 [0, 0, 0, 0, 1, 1, 0, 0, 1] (.n 536968 .z .z) .z .z) (.n 612 [0, 1, 0, 0, 1, 1, 0, 0, 1] (.n 650311 .z .z) .z .z)) (.n 621 [1, 1, 1, 0, 1, 1, 0, 0, 1] (.n 1031989 .z .z) (.n 620 [0, 1, 1, 0, 1, 1, 0, 0, 1] (.n 732178 .z .z) .z .z) .z)) (.n 633 [1, 0, 1, 1, 1, 1, 0, 0, 1] (.n 211498 .z .z) (.n 629 [1, 1, 0, 1, 1, 1, 0, 0, 1] (.n 407938 .z .z) (.n 624 [0, 0, 0, 1, 1, 1, 0, 0, 1] (.n 796489 .z .z) .z .z) (.n 630 [2, 1, 0, 1, 1, 1, 0, 0, 1] (.n 135979 .z .z) .z .z)) (.n 636 [0, 1, 1, 1, 1, 1, 0, 0, 1] (.n 842059 .z .z) (.n 635 [3, 0, 1, 1, 1, 1, 0, 0, 1] (.n 548786 .z .z) .z .z) .z)))))

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 701 [1, 1, 1, 1, 1, 0, 1, 0, 1] (.n 22963 .z .z) (.n 669 [1, 1, 1, 1, 0, 0, 1, 0, 1] (.n 740191 .z .z) (.n 653 [1, 1, 1, 0, 0, 0, 1, 0, 1] (.n 640489 .z .z) (.n 646 [2, 1, 0, 0, 0, 0, 1, 0, 1] (.n 777343 .z .z) (.n 641 [1, 0, 0, 0, 0, 0, 1, 0, 1] (.n 578464 .z .z) (.n 639 [3, 1, 1, 1, 1, 1, 0, 0, 1] (.n 775343 (.n 387671 .z .z) .z) .z .z) (.n 644 [0, 1, 0, 0, 0, 0, 1, 0, 1] (.n 1086616 .z .z) .z .z)) (.n 651 [3, 0, 1, 0, 0, 0, 1, 0, 1] (.n 170249 .z .z) (.n 648 [0, 0, 1, 0, 0, 0, 1, 0, 1] (.n 1051051 .z .z) .z .z) (.n 652 [0, 1, 1, 0, 0, 0, 1, 0, 1] (.n 739573 .z .z) .z .z))) (.n 662 [2, 1, 0, 1, 0, 0, 1, 0, 1] (.n 374359 .z .z) (.n 656 [0, 0, 0, 1, 0, 0, 1, 0, 1] (.n 193144 .z .z) (.n 654 [2, 1, 1, 0, 0, 0, 1, 0, 1] (.n 213496 .z .z) .z .z) (.n 657 [1, 0, 0, 1, 0, 0, 1, 0, 1] (.n 64381 .z .z) .z .z)) (.n 668 [0, 1, 1, 1, 0, 0, 1, 0, 1] (.n 1038679 .z .z) (.n 665 [1, 0, 1, 1, 0, 0, 1, 0, 1] (.n 1062793 .z .z) .z .z) .z))) (.n 686 [2, 1, 1, 0, 1, 0, 1, 0, 1] (.n 457618 .z .z) (.n 678 [2, 1, 0, 0, 1, 0, 1, 0, 1] (.n 997801 .z .z) (.n 672 [0, 0, 0, 0, 1, 0, 1, 0, 1] (.n 431176 .z .z) (.n 671 [3, 1, 1, 1, 0, 0, 1, 0, 1] (.n 870173 (.n 435086 .z .z) .z) .z .z) (.n 677 [1, 1, 0, 0, 1, 0, 1, 0, 1] (.n 629614 .z .z) .z .z)) (.n 681 [1, 0, 1, 0, 1, 0, 1, 0, 1] (.n 82564 .z .z) (.n 680 [0, 0, 1, 0, 1, 0, 1, 0, 1] (.n 247693 .z .z) .z .z) (.n 684 [0, 1, 1, 0, 1, 0, 1, 0, 1] (.n 572881 .z .z) .z .z))) (.n 693 [1, 1, 0, 1, 1, 0, 1, 0, 1] (.n 172951 .z .z) (.n 689 [1, 0, 0, 1, 1, 0, 1, 0, 1] (.n 922288 .z .z) (.n 687 [3, 1, 1, 0, 1, 0, 1, 0, 1] (.n 826064 (.n 470234 .z .z) (.n 940469 .z .z)) .z .z) (.n 692 [0, 1, 0, 1, 1, 0, 1, 0, 1] (.n 518854 .z .z) .z .z)) (.n 699 [3, 0, 1, 1, 1, 0, 1, 0, 1] (.n 836408 .z .z) (.n 696 [0, 0, 1, 1, 1, 0, 1, 0, 1] (.n 127024 .z .z) .z .z) .z)))) (.n 728 [0, 0, 1, 1, 0, 1, 1, 0, 1] (.n 837814 .z .z) (.n 713 [1, 0, 1, 0, 0, 1, 1, 0, 1] (.n 685909 .z .z) (.n 708 [0, 1, 0, 0, 0, 1, 1, 0, 1] (.n 1040158 .z .z) (.n 703 [3, 1, 1, 1, 1, 0, 1, 0, 1] (.n 790481 .z .z) (.n 702 [2, 1, 1, 1, 1, 0, 1, 0, 1] (.n 7654 .z .z) .z .z) (.n 704 [0, 0, 0, 0, 0, 1, 1, 0, 1] (.n 852691 .z .z) .z .z)) (.n 710 [2, 1, 0, 0, 0, 1, 1, 0, 1] (.n 1166146 .z .z) (.n 709 [1, 1, 0, 0, 0, 1, 1, 0, 1] (.n 1134649 .z .z) .z .z) (.n 712 [0, 0, 1, 0, 0, 1, 1, 0, 1] (.n 875833 .z .z) .z .z))) (.n 721 [1, 0, 0, 1, 0, 1, 1, 0, 1] (.n 1112383 .z .z) (.n 718 [2, 1, 1, 0, 0, 1, 1, 0, 1] (.n 240118 .z .z) (.n 716 [0, 1, 1, 0, 0, 1, 1, 0, 1] (.n 979171 .z .z) .z .z) (.n 719 [3, 1, 1, 0, 0, 1, 1, 0, 1] (.n 80039 (.n 40019 .z .z) .z) .z .z)) (.n 725 [1, 1, 0, 1, 0, 1, 1, 0, 1] (.n 182956 .z .z) (.n 724 [0, 1, 0, 1, 0, 1, 1, 0, 1] (.n 548869 .z .z) .z .z) .z))) (.n 737 [1, 0, 0, 0, 1, 1, 1, 0, 1] (.n 99094 .z .z) (.n 734 [2, 1, 1, 1, 0, 1, 1, 0, 1] (.n 481804 .z .z) (.n 731 [3, 0, 1, 1, 0, 1, 1, 0, 1] (.n 934766 (.n 687638 .z .z) .z) (.n 729 [1, 0, 1, 1, 0, 1, 1, 0, 1] (.n 279271 .z .z) .z .z) (.n 733 [1, 1, 1, 1, 0, 1, 1, 0, 1] (.n 263518 .z .z) .z .z)) (.n 736 [0, 0, 0, 0, 1, 1, 1, 0, 1] (.n 297283 .z .z) (.n 735 [3, 1, 1, 1, 0, 1, 1, 0, 1] (.n 160601 .z .z) .z .z) .z)) (.n 748 [0, 1, 1, 0, 1, 1, 1, 0, 1] (.n 1029283 .z .z) (.n 744 [0, 0, 1, 0, 1, 1, 1, 0, 1] (.n 646066 .z .z) (.n 740 [0, 1, 0, 0, 1, 1, 1, 0, 1] (.n 451081 .z .z) .z .z) (.n 747 [3, 0, 1, 0, 1, 1, 1, 0, 1] (.n 581024 (.n 440729 (.n 220364 .z .z) .z) (.n 1162049 (.n 881459 .z .z) .z)) .z .z)) (.n 750 [2, 1, 1, 0, 1, 1, 1, 0, 1] (.n 245686 .z .z) (.n 749 [1, 1, 1, 0, 1, 1, 1, 0, 1] (.n 737059 .z .z) .z .z) .z)))))

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 830 [2, 1, 1, 1, 1, 0, 0, 1, 1] (.n 617176 .z .z) (.n 793 [1, 0, 1, 1, 0, 0, 0, 1, 1] (.n 1082629 .z .z) (.n 773 [1, 1, 0, 0, 0, 0, 0, 1, 1] (.n 396193 .z .z) (.n 764 [0, 1, 1, 1, 1, 1, 1, 0, 1] (.n 1163524 .z .z) (.n 758 [2, 1, 0, 1, 1, 1, 1, 0, 1] (.n 536179 .z .z) (.n 757 [1, 1, 0, 1, 1, 1, 1, 0, 1] (.n 426643 .z .z) .z .z) (.n 763 [3, 0, 1, 1, 1, 1, 1, 0, 1] (.n 424811 .z .z) .z .z)) (.n 767 [3, 1, 1, 1, 1, 1, 1, 0, 1] (.n 831023 .z .z) (.n 765 [1, 1, 1, 1, 1, 1, 1, 0, 1] (.n 387841 .z .z) .z .z) (.n 768 [0, 0, 0, 0, 0, 0, 0, 1, 1] (.n 127024 .z .z) .z .z))) (.n 781 [1, 1, 1, 0, 0, 0, 0, 1, 1] (.n 66811 .z .z) (.n 777 [1, 0, 1, 0, 0, 0, 0, 1, 1] (.n 87523 .z .z) (.n 774 [2, 1, 0, 0, 0, 0, 0, 1, 1] (.n 132064 .z .z) .z .z) (.n 779 [3, 0, 1, 0, 0, 0, 0, 1, 1] (.n 928976 .z .z) .z .z)) (.n 792 [0, 0, 1, 1, 0, 0, 0, 1, 1] (.n 884098 .z .z) (.n 789 [1, 1, 0, 1, 0, 0, 0, 1, 1] (.n 251599 .z .z) .z .z) .z))) (.n 811 [3, 0, 1, 0, 1, 0, 0, 1, 1] (.n 595901 (.n 9908 .z .z) .z) (.n 804 [0, 1, 0, 0, 1, 0, 0, 1, 1] (.n 706339 .z .z) (.n 799 [3, 1, 1, 1, 0, 0, 0, 1, 1] (.n 679034 (.n 352349 (.n 227504 (.n 176174 .z .z) .z) (.n 528089 .z .z)) (.n 930464 (.n 704699 .z .z) (.n 1056179 .z .z))) (.n 796 [0, 1, 1, 1, 0, 0, 0, 1, 1] (.n 233146 .z .z) .z .z) (.n 801 [1, 0, 0, 0, 1, 0, 0, 1, 1] (.n 533833 .z .z) .z .z)) (.n 808 [0, 0, 1, 0, 1, 0, 0, 1, 1] (.n 267529 .z .z) (.n 805 [1, 1, 0, 0, 1, 0, 0, 1, 1] (.n 1023376 .z .z) .z .z) (.n 809 [1, 0, 1, 0, 1, 0, 0, 1, 1] (.n 89176 .z .z) .z .z))) (.n 822 [2, 1, 0, 1, 1, 0, 0, 1, 1] (.n 956563 .z .z) (.n 815 [3, 1, 1, 0, 1, 0, 0, 1, 1] (.n 435956 .z .z) (.n 814 [2, 1, 1, 0, 1, 0, 0, 1, 1] (.n 125974 .z .z) .z .z) (.n 816 [0, 0, 0, 1, 1, 0, 0, 1, 1] (.n 470848 .z .z) .z .z)) (.n 829 [1, 1, 1, 1, 1, 0, 0, 1, 1] (.n 669634 .z .z) (.n 824 [0, 0, 1, 1, 1, 0, 0, 1, 1] (.n 348526 .z .z) .z .z) .z)))) (.n 870 [2, 1, 0, 0, 1, 1, 0, 1, 1] (.n 1001194 .z .z) (.n 848 [0, 0, 0, 1, 0, 1, 0, 1, 1] (.n 751858 .z .z) (.n 843 [3, 0, 1, 0, 0, 1, 0, 1, 1] (.n 621518 .z .z) (.n 837 [1, 1, 0, 0, 0, 1, 0, 1, 1] (.n 1134301 .z .z) (.n 836 [0, 1, 0, 0, 0, 1, 0, 1, 1] (.n 1039114 .z .z) .z .z) (.n 840 [0, 0, 1, 0, 0, 1, 0, 1, 1] (.n 234469 .z .z) .z .z)) (.n 846 [2, 1, 1, 0, 0, 1, 0, 1, 1] (.n 346954 .z .z) (.n 845 [1, 1, 1, 0, 0, 1, 0, 1, 1] (.n 1040863 .z .z) .z .z) (.n 847 [3, 1, 1, 0, 0, 1, 0, 1, 1] (.n 903581 .z .z) .z .z))) (.n 861 [1, 1, 1, 1, 0, 1, 0, 1, 1] (.n 359044 .z .z) (.n 852 [0, 1, 0, 1, 0, 1, 0, 1, 1] (.n 910441 .z .z) (.n 849 [1, 0, 0, 1, 0, 1, 0, 1, 1] (.n 644584 .z .z) .z .z) (.n 860 [0, 1, 1, 1, 0, 1, 0, 1, 1] (.n 1077133 .z .z) .z .z)) (.n 865 [1, 0, 0, 0, 1, 1, 0, 1, 1] (.n 337126 .z .z) (.n 864 [0, 0, 0, 0, 1, 1, 0, 1, 1] (.n 1011379 .z .z) .z .z) .z))) (.n 884 [0, 1, 0, 1, 1, 1, 0, 1, 1] (.n 579928 .z .z) (.n 877 [1, 1, 1, 0, 1, 1, 0, 1, 1] (.n 271261 .z .z) (.n 875 [3, 0, 1, 0, 1, 1, 0, 1, 1] (.n 441341 .z .z) (.n 873 [1, 0, 1, 0, 1, 1, 0, 1, 1] (.n 426388 .z .z) .z .z) (.n 876 [0, 1, 1, 0, 1, 1, 0, 1, 1] (.n 813784 .z .z) .z .z)) (.n 880 [0, 0, 0, 1, 1, 1, 0, 1, 1] (.n 381586 .z .z) (.n 879 [3, 1, 1, 0, 1, 1, 0, 1, 1] (.n 1080713 (.n 540356 .z .z) .z) .z .z) .z)) (.n 895 [3, 1, 1, 1, 1, 1, 0, 1, 1] (.n 1070969 (.n 535484 .z .z) .z) (.n 886 [2, 1, 0, 1, 1, 1, 0, 1, 1] (.n 458401 .z .z) (.n 885 [1, 1, 0, 1, 1, 1, 0, 1, 1] (.n 193309 .z .z) .z .z) (.n 894 [2, 1, 1, 1, 1, 1, 0, 1, 1] (.n 849118 .z .z) .z .z)) (.n 897 [1, 0, 0, 0, 0, 0, 1, 1, 1] (.n 1031386 .z .z) (.n 896 [0, 0, 0, 0, 0, 0, 1, 1, 1] (.n 730369 .z .z) .z .z) .z)))))

set_option maxRecDepth 100000 in
private def g7 : Grp :=
  (.n 965 [1, 1, 0, 0, 0, 1, 1, 1, 1] (.n 143371 .z .z) (.n 933 [1, 1, 0, 0, 1, 0, 1, 1, 1] (.n 642316 .z .z) (.n 918 [2, 1, 0, 1, 0, 0, 1, 1, 1] (.n 822496 .z .z) (.n 911 [3, 1, 1, 0, 0, 0, 1, 1, 1] (.n 847901 (.n 513908 .z .z) .z) (.n 905 [1, 0, 1, 0, 0, 0, 1, 1, 1] (.n 418123 .z .z) (.n 902 [2, 1, 0, 0, 0, 0, 1, 1, 1] (.n 1137784 .z .z) .z .z) (.n 909 [1, 1, 1, 0, 0, 0, 1, 1, 1] (.n 1079491 .z .z) .z .z)) (.n 916 [0, 1, 0, 1, 0, 0, 1, 1, 1] (.n 311098 .z .z) (.n 912 [0, 0, 0, 1, 0, 0, 1, 1, 1] (.n 1396 .z .z) .z .z) (.n 917 [1, 1, 0, 1, 0, 0, 1, 1, 1] (.n 103699 .z .z) .z .z))) (.n 927 [3, 1, 1, 1, 0, 0, 1, 1, 1] (.n 984404 (.n 786914 (.n 391934 .z .z) .z) (.n 1083149 .z .z)) (.n 921 [1, 0, 1, 1, 0, 0, 1, 1, 1] (.n 834679 .z .z) (.n 920 [0, 0, 1, 1, 0, 0, 1, 1, 1] (.n 140248 .z .z) .z .z) (.n 926 [2, 1, 1, 1, 0, 0, 1, 1, 1] (.n 1175803 .z .z) .z .z)) (.n 932 [0, 1, 0, 0, 1, 0, 1, 1, 1] (.n 745054 .z .z) (.n 929 [1, 0, 0, 0, 1, 0, 1, 1, 1] (.n 385063 .z .z) .z .z) .z))) (.n 948 [0, 1, 0, 1, 1, 0, 1, 1, 1] (.n 322321 .z .z) (.n 942 [2, 1, 1, 0, 1, 0, 1, 1, 1] (.n 103789 .z .z) (.n 939 [3, 0, 1, 0, 1, 0, 1, 1, 1] (.n 1051298 .z .z) (.n 936 [0, 0, 1, 0, 1, 0, 1, 1, 1] (.n 19579 .z .z) .z .z) (.n 941 [1, 1, 1, 0, 1, 0, 1, 1, 1] (.n 311368 .z .z) .z .z)) (.n 944 [0, 0, 0, 1, 1, 0, 1, 1, 1] (.n 214633 .z .z) (.n 943 [3, 1, 1, 0, 1, 0, 1, 1, 1] (.n 428561 .z .z) .z .z) .z)) (.n 958 [2, 1, 1, 1, 1, 0, 1, 1, 1] (.n 27316 .z .z) (.n 956 [0, 1, 1, 1, 1, 0, 1, 1, 1] (.n 245848 .z .z) (.n 950 [2, 1, 0, 1, 1, 0, 1, 1, 1] (.n 429778 .z .z) .z .z) (.n 957 [1, 1, 1, 1, 1, 0, 1, 1, 1] (.n 81949 .z .z) .z .z)) (.n 964 [0, 1, 0, 0, 0, 1, 1, 1, 1] (.n 430114 .z .z) (.n 961 [1, 0, 0, 0, 0, 1, 1, 1, 1] (.n 360268 .z .z) .z .z) .z)))) (.n 993 [1, 0, 0, 0, 1, 1, 1, 1, 1] (.n 907411 .z .z) (.n 980 [0, 1, 0, 1, 0, 1, 1, 1, 1] (.n 1056166 .z .z) (.n 974 [2, 1, 1, 0, 0, 1, 1, 1, 1] (.n 815449 .z .z) (.n 971 [3, 0, 1, 0, 0, 1, 1, 1, 1] (.n 612431 (.n 42968 .z .z) .z) (.n 968 [0, 0, 1, 0, 0, 1, 1, 1, 1] (.n 1160149 .z .z) .z .z) (.n 973 [1, 1, 1, 0, 0, 1, 1, 1, 1] (.n 82558 .z .z) .z .z)) (.n 976 [0, 0, 0, 1, 0, 1, 1, 1, 1] (.n 1156843 .z .z) (.n 975 [3, 1, 1, 0, 0, 1, 1, 1, 1] (.n 1059746 .z .z) .z .z) (.n 977 [1, 0, 0, 1, 0, 1, 1, 1, 1] (.n 1173544 .z .z) .z .z))) (.n 988 [0, 1, 1, 1, 0, 1, 1, 1, 1] (.n 418543 .z .z) (.n 984 [0, 0, 1, 1, 0, 1, 1, 1, 1] (.n 860956 .z .z) (.n 982 [2, 1, 0, 1, 0, 1, 1, 1, 1] (.n 1036603 .z .z) .z .z) (.n 987 [3, 0, 1, 1, 0, 1, 1, 1, 1] (.n 774014 (.n 732269 (.n 366134 .z .z) .z) (.n 1079924 (.n 977954 .z .z) .z)) .z .z)) (.n 992 [0, 0, 0, 0, 1, 1, 1, 1, 1] (.n 358444 .z .z) (.n 989 [1, 1, 1, 1, 0, 1, 1, 1, 1] (.n 533479 .z .z) .z .z) .z))) (.n 1008 [0, 0, 0, 1, 1, 1, 1, 1, 1] (.n 1166761 .z .z) (.n 1003 [3, 0, 1, 0, 1, 1, 1, 1, 1] (.n 1176926 .z .z) (.n 998 [2, 1, 0, 0, 1, 1, 1, 1, 1] (.n 1135609 .z .z) (.n 997 [1, 1, 0, 0, 1, 1, 1, 1, 1] (.n 1043038 .z .z) .z .z) (.n 1001 [1, 0, 1, 0, 1, 1, 1, 1, 1] (.n 1137178 .z .z) .z .z)) (.n 1007 [3, 1, 1, 0, 1, 1, 1, 1, 1] (.n 1181633 (.n 590816 .z .z) .z) (.n 1004 [0, 1, 1, 0, 1, 1, 1, 1, 1] (.n 1174834 .z .z) .z .z) .z)) (.n 1017 [1, 0, 1, 1, 1, 1, 1, 1, 1] (.n 1181809 .z .z) (.n 1014 [2, 1, 0, 1, 1, 1, 1, 1, 1] (.n 1181806 .z .z) (.n 1012 [0, 1, 0, 1, 1, 1, 1, 1, 1] (.n 1181098 .z .z) .z .z) (.n 1016 [0, 0, 1, 1, 1, 1, 1, 1, 1] (.n 1181638 .z .z) .z .z)) (.n 1022 [2, 1, 1, 1, 1, 1, 1, 1, 1] (.n 1181893 .z .z) (.n 1020 [0, 1, 1, 1, 1, 1, 1, 1, 1] (.n 1181881 .z .z) .z .z) .z)))))

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 496 [0, 0, 0, 1, 1, 1, 1, 1, 0] (.n 497296 .z .z) (.n 249 [1, 0, 1, 1, 1, 1, 1, 0, 0] (.n 980143 .z .z) (.n 129 [1, 0, 0, 0, 0, 0, 1, 0, 0] (.n 206539 .z .z) g0 g1) (.n 374 [2, 1, 0, 1, 1, 1, 0, 1, 0] (.n 169126 .z .z) g2 g3)) (.n 753 [1, 0, 0, 1, 1, 1, 1, 0, 1] (.n 1014856 .z .z) (.n 637 [1, 1, 1, 1, 1, 1, 0, 0, 1] (.n 1068616 .z .z) g4 g5) (.n 901 [1, 1, 0, 0, 0, 0, 1, 1, 1] (.n 1049563 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowOK ps [0, 0, 0, 1, 1, 1, 1, 1, 0] (.n 497296 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [1, 0, 1, 1, 1, 1, 1, 0, 0] (.n 980143 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [1, 0, 0, 0, 0, 0, 1, 0, 0] (.n 206539 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [2, 1, 0, 1, 1, 1, 0, 1, 0] (.n 169126 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [1, 0, 0, 1, 1, 1, 1, 0, 1] (.n 1014856 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [1, 1, 1, 1, 1, 1, 0, 0, 1] (.n 1068616 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [1, 1, 0, 0, 0, 0, 1, 1, 1] (.n 1049563 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 c_g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 261 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 261)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case261


namespace Case267

private abbrev ps : List ℕ := [3, 179, 3739, 4273, 62020897, 18584774046020617, 7993364465170792998716337691033251350895453313]
private abbrev NE : List ℕ := [2, 1, 1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^267+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 15 [0, 1, 0, 1, 0, 0, 0] (.n 295156 .z .z) (.n 10 [1, 1, 1, 0, 0, 0, 0] (.n 294088 .z .z) (.n 7 [1, 0, 1, 0, 0, 0, 0] (.n 638461 .z .z) (.n 6 [0, 0, 1, 0, 0, 0, 0] (.n 733489 .z .z) .z .z) .z) (.n 12 [0, 0, 0, 1, 0, 0, 0] (.n 829633 .z .z) (.n 11 [2, 1, 1, 0, 0, 0, 0] (.n 442979 (.n 221489 (.n 110744 .z .z) (.n 323159 .z .z)) (.n 885959 (.n 646319 .z .z) .z)) .z .z) .z)) (.n 22 [1, 1, 1, 1, 0, 0, 0] (.n 304324 .z .z) (.n 21 [0, 1, 1, 1, 0, 0, 0] (.n 912973 .z .z) (.n 18 [0, 0, 1, 1, 0, 0, 0] (.n 320746 .z .z) .z .z) .z) (.n 29 [2, 1, 0, 0, 1, 0, 0] (.n 1152191 .z .z) (.n 24 [0, 0, 0, 0, 1, 0, 0] (.n 605356 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 43 [1, 0, 1, 1, 1, 0, 0] (.n 586396 .z .z) (.n 35 [2, 1, 1, 0, 1, 0, 0] (.n 552533 (.n 276266 .z .z) .z) (.n 33 [0, 1, 1, 0, 1, 0, 0] (.n 245221 .z .z) (.n 31 [1, 0, 1, 0, 1, 0, 0] (.n 54844 .z .z) .z .z) .z) (.n 42 [0, 0, 1, 1, 1, 0, 0] (.n 577294 .z .z) (.n 37 [1, 0, 0, 1, 1, 0, 0] (.n 121288 .z .z) .z .z) .z)) (.n 48 [0, 0, 0, 0, 0, 1, 0] (.n 115156 .z .z) (.n 47 [2, 1, 1, 1, 1, 0, 0] (.n 809384 (.n 436874 .z .z) (.n 995639 .z .z)) (.n 46 [1, 1, 1, 1, 1, 0, 0] (.n 128728 .z .z) .z .z) .z) (.n 51 [0, 1, 0, 0, 0, 1, 0] (.n 502453 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 63 [0, 1, 0, 1, 0, 1, 0] (.n 906799 .z .z) (.n 55 [1, 0, 1, 0, 0, 1, 0] (.n 1059469 .z .z) (.n 54 [0, 0, 1, 0, 0, 1, 0] (.n 814618 .z .z) (.n 53 [2, 1, 0, 0, 0, 1, 0] (.n 712436 .z .z) .z .z) .z) (.n 61 [1, 0, 0, 1, 0, 1, 0] (.n 920428 .z .z) (.n 57 [0, 1, 1, 0, 0, 1, 0] (.n 889321 .z .z) .z .z) .z)) (.n 70 [1, 1, 1, 1, 0, 1, 0] (.n 343048 .z .z) (.n 67 [1, 0, 1, 1, 0, 1, 0] (.n 1129036 .z .z) (.n 64 [1, 1, 0, 1, 0, 1, 0] (.n 302266 .z .z) .z .z) .z) (.n 73 [1, 0, 0, 0, 1, 1, 0] (.n 357871 .z .z) (.n 71 [2, 1, 1, 1, 0, 1, 0] (.n 902279 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 88 [1, 1, 0, 1, 1, 1, 0] (.n 528949 .z .z) (.n 81 [0, 1, 1, 0, 1, 1, 0] (.n 392614 .z .z) (.n 79 [1, 0, 1, 0, 1, 1, 0] (.n 576028 .z .z) (.n 77 [2, 1, 0, 0, 1, 1, 0] (.n 1054574 (.n 927254 .z .z) .z) .z .z) .z) (.n 87 [0, 1, 0, 1, 1, 1, 0] (.n 404953 .z .z) (.n 84 [0, 0, 0, 1, 1, 1, 0] (.n 391081 .z .z) .z .z) .z)) (.n 96 [0, 0, 0, 0, 0, 0, 1] (.n 1037638 .z .z) (.n 90 [0, 0, 1, 1, 1, 1, 0] (.n 487213 .z .z) (.n 89 [2, 1, 0, 1, 1, 1, 0] (.n 570281 .z .z) .z .z) .z) (.n 97 [1, 0, 0, 0, 0, 0, 1] (.n 1133809 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 112 [1, 1, 0, 1, 0, 0, 1] (.n 32953 .z .z) (.n 105 [0, 1, 1, 0, 0, 0, 1] (.n 867508 .z .z) (.n 102 [0, 0, 1, 0, 0, 0, 1] (.n 455776 .z .z) (.n 101 [2, 1, 0, 0, 0, 0, 1] (.n 815396 (.n 448898 .z .z) .z) .z .z) .z) (.n 109 [1, 0, 0, 1, 0, 0, 1] (.n 1171096 .z .z) (.n 106 [1, 1, 1, 0, 0, 0, 1] (.n 683134 .z .z) .z .z) .z)) (.n 117 [0, 1, 1, 1, 0, 0, 1] (.n 627799 .z .z) (.n 115 [1, 0, 1, 1, 0, 0, 1] (.n 819958 .z .z) (.n 113 [2, 1, 0, 1, 0, 0, 1] (.n 862484 (.n 543074 (.n 511094 .z .z) (.n 798914 .z .z)) (.n 1022189 (.n 990404 .z .z) (.n 1086149 .z .z))) .z .z) .z) (.n 124 [1, 1, 0, 0, 1, 0, 1] (.n 295576 .z .z) (.n 123 [0, 1, 0, 0, 1, 0, 1] (.n 886729 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 137 [2, 1, 0, 1, 1, 0, 1] (.n 559853 (.n 279926 .z .z) .z) (.n 132 [0, 0, 0, 1, 1, 0, 1] (.n 138103 .z .z) (.n 131 [2, 1, 1, 0, 1, 0, 1] (.n 876569 .z .z) (.n 130 [1, 1, 1, 0, 1, 0, 1] (.n 265918 .z .z) .z .z) .z) (.n 135 [0, 1, 0, 1, 1, 0, 1] (.n 311101 .z .z) (.n 133 [1, 0, 0, 1, 1, 0, 1] (.n 439999 .z .z) .z .z) .z)) (.n 143 [2, 1, 1, 1, 1, 0, 1] (.n 706631 .z .z) (.n 142 [1, 1, 1, 1, 1, 0, 1] (.n 937999 .z .z) (.n 138 [0, 0, 1, 1, 1, 0, 1] (.n 218461 .z .z) .z .z) .z) (.n 145 [1, 0, 0, 0, 0, 1, 1] (.n 96268 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 157 [1, 0, 0, 1, 0, 1, 1] (.n 593044 .z .z) (.n 154 [1, 1, 1, 0, 0, 1, 1] (.n 352558 .z .z) (.n 151 [1, 0, 1, 0, 0, 1, 1] (.n 467536 .z .z) (.n 148 [1, 1, 0, 0, 0, 1, 1] (.n 403306 .z .z) .z .z) .z) (.n 156 [0, 0, 0, 1, 0, 1, 1] (.n 597238 .z .z) (.n 155 [2, 1, 1, 0, 0, 1, 1] (.n 511484 (.n 401309 (.n 200654 .z .z) (.n 423344 .z .z)) (.n 802619 (.n 691274 .z .z) (.n 846689 .z .z))) .z .z) .z)) (.n 162 [0, 0, 1, 1, 0, 1, 1] (.n 869116 .z .z) (.n 161 [2, 1, 0, 1, 0, 1, 1] (.n 871016 (.n 560138 .z .z) .z) (.n 159 [0, 1, 0, 1, 0, 1, 1] (.n 313666 .z .z) .z .z) .z) (.n 166 [1, 1, 1, 1, 0, 1, 1] (.n 338359 .z .z) (.n 165 [0, 1, 1, 1, 0, 1, 1] (.n 1015078 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g7 : Grp :=
  (.n 179 [2, 1, 1, 0, 1, 1, 1] (.n 1180826 (.n 1179758 .z .z) .z) (.n 174 [0, 0, 1, 0, 1, 1, 1] (.n 103783 .z .z) (.n 173 [2, 1, 0, 0, 1, 1, 1] (.n 284891 .z .z) (.n 172 [1, 1, 0, 0, 1, 1, 1] (.n 854674 .z .z) .z .z) .z) (.n 177 [0, 1, 1, 0, 1, 1, 1] (.n 1162666 .z .z) (.n 175 [1, 0, 1, 0, 1, 1, 1] (.n 34594 .z .z) .z .z) .z)) (.n 187 [1, 0, 1, 1, 1, 1, 1] (.n 1181626 .z .z) (.n 184 [1, 1, 0, 1, 1, 1, 1] (.n 1176286 .z .z) (.n 183 [0, 1, 0, 1, 1, 1, 1] (.n 1165069 .z .z) .z .z) .z) (.n 190 [1, 1, 1, 1, 1, 1, 1] (.n 1181893 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 99 [0, 1, 0, 0, 0, 0, 1] (.n 494401 .z .z) (.n 52 [1, 1, 0, 0, 0, 1, 0] (.n 955414 .z .z) (.n 30 [0, 0, 1, 0, 1, 0, 0] (.n 164533 .z .z) g0 g1) (.n 76 [1, 1, 0, 0, 1, 1, 0] (.n 417973 .z .z) g2 g3)) (.n 147 [0, 1, 0, 0, 0, 1, 1] (.n 28024 .z .z) (.n 126 [0, 0, 1, 0, 1, 0, 1] (.n 970834 .z .z) g4 g5) (.n 167 [2, 1, 1, 1, 0, 1, 1] (.n 900716 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowOK ps [0, 1, 0, 0, 0, 0, 1] (.n 494401 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [1, 1, 0, 0, 0, 1, 0] (.n 955414 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [0, 0, 1, 0, 1, 0, 0] (.n 164533 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [1, 1, 0, 0, 1, 1, 0] (.n 417973 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [0, 1, 0, 0, 0, 1, 1] (.n 28024 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [0, 0, 1, 0, 1, 0, 1] (.n 970834 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [2, 1, 1, 1, 0, 1, 1] (.n 900716 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 c_g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 267 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 267)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case267


namespace Case275

private abbrev ps : List ℕ := [3, 11, 251, 683, 2971, 4051, 48912491, 1657154808755021818820630633083400618861135574408955395309601]
private abbrev NE : List ℕ := [1, 2, 1, 1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^275+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 21 [1, 1, 1, 1, 0, 0, 0, 0] (.n 1118354 (.n 1054814 (.n 927734 .z .z) .z) (.n 1150124 .z .z)) (.n 14 [0, 1, 0, 1, 0, 0, 0, 0] (.n 84133 .z .z) (.n 11 [1, 2, 1, 0, 0, 0, 0, 0] (.n 228248 .z .z) (.n 7 [1, 0, 1, 0, 0, 0, 0, 0] (.n 434483 (.n 217241 .z .z) .z) (.n 3 [1, 1, 0, 0, 0, 0, 0, 0] (.n 244073 (.n 122036 .z .z) .z) .z .z) .z) (.n 13 [1, 0, 0, 1, 0, 0, 0, 0] (.n 484964 (.n 334034 (.n 308489 (.n 154244 .z .z) .z) (.n 416714 .z .z)) (.n 833429 (.n 757964 (.n 668069 .z .z) .z) (.n 969929 .z .z))) (.n 12 [0, 0, 0, 1, 0, 0, 0, 0] (.n 925468 .z .z) .z .z) .z)) (.n 18 [0, 0, 1, 1, 0, 0, 0, 0] (.n 1067863 .z .z) (.n 17 [1, 2, 0, 1, 0, 0, 0, 0] (.n 2549 .z .z) (.n 16 [0, 2, 0, 1, 0, 0, 0, 0] (.n 7648 .z .z) .z .z) .z) (.n 20 [0, 1, 1, 1, 0, 0, 0, 0] (.n 419413 .z .z) .z .z))) (.n 36 [0, 0, 0, 1, 1, 0, 0, 0] (.n 348793 .z .z) (.n 31 [1, 0, 1, 0, 1, 0, 0, 0] (.n 919088 .z .z) (.n 27 [1, 1, 0, 0, 1, 0, 0, 0] (.n 664823 (.n 332411 .z .z) .z) (.n 22 [0, 2, 1, 1, 0, 0, 0, 0] (.n 682798 .z .z) .z .z) .z) (.n 35 [1, 2, 1, 0, 1, 0, 0, 0] (.n 662033 (.n 331016 .z .z) .z) .z .z)) (.n 40 [0, 2, 0, 1, 1, 0, 0, 0] (.n 686623 .z .z) (.n 38 [0, 1, 0, 1, 1, 0, 0, 0] (.n 461488 .z .z) (.n 37 [1, 0, 0, 1, 1, 0, 0, 0] (.n 649079 (.n 116264 .z .z) .z) .z .z) .z) (.n 42 [0, 0, 1, 1, 1, 0, 0, 0] (.n 1056148 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 68 [0, 1, 1, 1, 0, 1, 0, 0] (.n 841813 .z .z) (.n 60 [0, 0, 0, 1, 0, 1, 0, 0] (.n 641503 .z .z) (.n 51 [1, 1, 0, 0, 0, 1, 0, 0] (.n 562853 (.n 281426 .z .z) .z) (.n 46 [0, 2, 1, 1, 1, 0, 0, 0] (.n 760843 .z .z) (.n 45 [1, 1, 1, 1, 1, 0, 0, 0] (.n 348719 (.n 174359 (.n 87179 .z .z) (.n 212984 .z .z)) (.n 697439 (.n 425969 .z .z) .z)) .z .z) .z) (.n 59 [1, 2, 1, 0, 0, 1, 0, 0] (.n 124343 (.n 62171 .z .z) .z) .z .z)) (.n 65 [1, 2, 0, 1, 0, 1, 0, 0] (.n 998819 (.n 815744 .z .z) .z) (.n 64 [0, 2, 0, 1, 0, 1, 0, 0] (.n 83443 .z .z) (.n 61 [1, 0, 0, 1, 0, 1, 0, 0] (.n 607799 (.n 151949 (.n 75974 .z .z) (.n 303899 .z .z)) (.n 905414 (.n 628934 .z .z) (.n 1043654 .z .z))) .z .z) .z) (.n 66 [0, 0, 1, 1, 0, 1, 0, 0] (.n 986683 .z .z) .z .z))) (.n 84 [0, 0, 0, 1, 1, 1, 0, 0] (.n 855508 .z .z) (.n 79 [1, 0, 1, 0, 1, 1, 0, 0] (.n 1092731 (.n 1003568 .z .z) .z) (.n 75 [1, 1, 0, 0, 1, 1, 0, 0] (.n 873383 (.n 436691 .z .z) .z) (.n 70 [0, 2, 1, 1, 0, 1, 0, 0] (.n 183973 .z .z) .z .z) .z) (.n 83 [1, 2, 1, 0, 1, 1, 0, 0] (.n 800216 (.n 418538 .z .z) .z) .z .z)) (.n 88 [0, 2, 0, 1, 1, 1, 0, 0] (.n 788488 .z .z) (.n 86 [0, 1, 0, 1, 1, 1, 0, 0] (.n 400108 .z .z) (.n 85 [1, 0, 0, 1, 1, 1, 0, 0] (.n 1073099 .z .z) .z .z) .z) (.n 89 [1, 2, 0, 1, 1, 1, 0, 0] (.n 656654 (.n 262829 (.n 131414 .z .z) .z) (.n 1050584 (.n 919274 .z .z) .z)) .z .z))))

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 114 [0, 0, 1, 1, 0, 0, 1, 0] (.n 634243 .z .z) (.n 105 [1, 1, 1, 0, 0, 0, 1, 0] (.n 994226 (.n 806558 .z .z) .z) (.n 94 [0, 2, 1, 1, 1, 1, 0, 0] (.n 370423 .z .z) (.n 93 [1, 1, 1, 1, 1, 1, 0, 0] (.n 679109 (.n 339554 (.n 176324 .z .z) .z) (.n 971309 (.n 760724 .z .z) .z)) (.n 92 [0, 1, 1, 1, 1, 1, 0, 0] (.n 528973 .z .z) .z .z) .z) (.n 97 [1, 0, 0, 0, 0, 0, 1, 0] (.n 699866 (.n 217838 .z .z) .z) .z .z)) (.n 111 [1, 1, 0, 1, 0, 0, 1, 0] (.n 1161254 (.n 1140614 (.n 1099334 .z .z) .z) (.n 1171574 .z .z)) (.n 110 [0, 1, 0, 1, 0, 0, 1, 0] (.n 934213 .z .z) (.n 108 [0, 0, 0, 1, 0, 0, 1, 0] (.n 821188 .z .z) .z .z) .z) (.n 112 [0, 2, 0, 1, 0, 0, 1, 0] (.n 1051933 .z .z) .z .z))) (.n 129 [1, 1, 1, 0, 1, 0, 1, 0] (.n 1167311 (.n 1152728 .z .z) .z) (.n 118 [0, 2, 1, 1, 0, 0, 1, 0] (.n 1157833 .z .z) (.n 116 [0, 1, 1, 1, 0, 0, 1, 0] (.n 917218 .z .z) (.n 115 [1, 0, 1, 1, 0, 0, 1, 0] (.n 999344 .z .z) .z .z) .z) (.n 125 [1, 2, 0, 0, 1, 0, 1, 0] (.n 838703 (.n 419351 .z .z) .z) .z .z)) (.n 135 [1, 1, 0, 1, 1, 0, 1, 0] (.n 601859 (.n 300929 (.n 150464 .z .z) .z) (.n 666179 .z .z)) (.n 134 [0, 1, 0, 1, 1, 0, 1, 0] (.n 623683 .z .z) (.n 132 [0, 0, 0, 1, 1, 0, 1, 0] (.n 951043 .z .z) .z .z) .z) (.n 136 [0, 2, 0, 1, 1, 0, 1, 0] (.n 486478 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 163 [1, 0, 1, 1, 0, 1, 1, 0] (.n 923939 (.n 461969 .z .z) .z) (.n 153 [1, 1, 1, 0, 0, 1, 1, 0] (.n 1178201 (.n 1174508 .z .z) .z) (.n 143 [1, 2, 1, 1, 1, 0, 1, 0] (.n 143939 (.n 71969 .z .z) (.n 287879 .z .z)) (.n 142 [0, 2, 1, 1, 1, 0, 1, 0] (.n 863638 .z .z) (.n 139 [1, 0, 1, 1, 1, 0, 1, 0] (.n 435089 (.n 217544 (.n 174929 .z .z) (.n 349859 .z .z)) (.n 699719 (.n 558464 .z .z) (.n 870179 .z .z))) .z .z) .z) (.n 149 [1, 2, 0, 0, 0, 1, 1, 0] (.n 1013348 .z .z) .z .z)) (.n 160 [0, 2, 0, 1, 0, 1, 1, 0] (.n 944083 .z .z) (.n 159 [1, 1, 0, 1, 0, 1, 1, 0] (.n 548924 (.n 403649 (.n 345929 (.n 201824 .z .z) .z) (.n 432704 .z .z)) (.n 865409 (.n 807299 (.n 691859 .z .z) .z) (.n 1097849 .z .z))) (.n 158 [0, 1, 0, 1, 0, 1, 1, 0] (.n 929758 .z .z) .z .z) .z) (.n 162 [0, 0, 1, 1, 0, 1, 1, 0] (.n 408028 .z .z) .z .z))) (.n 177 [1, 1, 1, 0, 1, 1, 1, 0] (.n 52508 .z .z) (.n 169 [1, 0, 0, 0, 1, 1, 1, 0] (.n 983336 (.n 784778 .z .z) .z) (.n 167 [1, 2, 1, 1, 0, 1, 1, 0] (.n 1007984 (.n 834074 (.n 486254 .z .z) .z) (.n 1094939 .z .z)) (.n 164 [0, 1, 1, 1, 0, 1, 1, 0] (.n 681763 .z .z) .z .z) .z) (.n 173 [1, 2, 0, 0, 1, 1, 1, 0] (.n 16253 (.n 8126 .z .z) .z) .z .z)) (.n 183 [1, 1, 0, 1, 1, 1, 1, 0] (.n 688979 .z .z) (.n 182 [0, 1, 0, 1, 1, 1, 1, 0] (.n 885043 .z .z) (.n 180 [0, 0, 0, 1, 1, 1, 1, 0] (.n 280318 .z .z) .z .z) .z) (.n 184 [0, 2, 0, 1, 1, 1, 1, 0] (.n 725128 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 212 [0, 1, 1, 1, 0, 0, 0, 1] (.n 507028 .z .z) (.n 204 [0, 0, 0, 1, 0, 0, 0, 1] (.n 542008 .z .z) (.n 195 [1, 1, 0, 0, 0, 0, 0, 1] (.n 809756 (.n 437618 .z .z) .z) (.n 191 [1, 2, 1, 1, 1, 1, 1, 0] (.n 756854 (.n 331814 (.n 145364 .z .z) (.n 663629 .z .z)) (.n 1075634 (.n 969374 .z .z) .z)) (.n 190 [0, 2, 1, 1, 1, 1, 1, 0] (.n 436093 .z .z) .z .z) .z) (.n 203 [1, 2, 1, 0, 0, 0, 0, 1] (.n 698471 (.n 215048 .z .z) .z) (.n 199 [1, 0, 1, 0, 0, 0, 0, 1] (.n 600536 (.n 19178 .z .z) .z) .z .z) .z)) (.n 208 [0, 2, 0, 1, 0, 0, 0, 1] (.n 1147303 .z .z) (.n 206 [0, 1, 0, 1, 0, 0, 0, 1] (.n 801388 .z .z) (.n 205 [1, 0, 0, 1, 0, 0, 0, 1] (.n 515039 (.n 128759 (.n 64379 (.n 32189 .z .z) .z) (.n 257519 .z .z)) (.n 878264 (.n 574634 .z .z) (.n 1030079 .z .z))) .z .z) .z) (.n 210 [0, 0, 1, 1, 0, 0, 0, 1] (.n 849733 .z .z) .z .z))) (.n 228 [0, 0, 0, 1, 1, 0, 0, 1] (.n 783073 .z .z) (.n 219 [1, 1, 0, 0, 1, 0, 0, 1] (.n 1129133 .z .z) (.n 214 [0, 2, 1, 1, 0, 0, 0, 1] (.n 1120543 .z .z) (.n 213 [1, 1, 1, 1, 0, 0, 0, 1] (.n 710564 (.n 478469 (.n 473114 (.n 239234 .z .z) .z) (.n 502349 .z .z)) (.n 956939 (.n 946229 (.n 827504 .z .z) .z) (.n 1004699 .z .z))) .z .z) .z) (.n 227 [1, 2, 1, 0, 1, 0, 0, 1] (.n 648503 (.n 324251 .z .z) .z) .z .z)) (.n 233 [1, 2, 0, 1, 1, 0, 0, 1] (.n 461789 (.n 230894 .z .z) (.n 923579 .z .z)) (.n 232 [0, 2, 0, 1, 1, 0, 0, 1] (.n 406948 .z .z) (.n 229 [1, 0, 0, 1, 1, 0, 0, 1] (.n 968294 (.n 654989 (.n 327494 .z .z) (.n 754694 .z .z)) (.n 1128494 (.n 1075094 .z .z) (.n 1155194 .z .z))) .z .z) .z) (.n 234 [0, 0, 1, 1, 1, 0, 0, 1] (.n 64333 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 257 [1, 2, 0, 1, 0, 1, 0, 1] (.n 528899 (.n 264449 (.n 132224 .z .z) .z) (.n 1057799 .z .z)) (.n 251 [1, 2, 1, 0, 0, 1, 0, 1] (.n 803516 (.n 425138 .z .z) .z) (.n 243 [1, 1, 0, 0, 0, 1, 0, 1] (.n 185663 (.n 92831 .z .z) .z) (.n 238 [0, 2, 1, 1, 1, 0, 0, 1] (.n 293563 .z .z) (.n 237 [1, 1, 1, 1, 1, 0, 0, 1] (.n 451619 (.n 225809 (.n 134549 (.n 67274 .z .z) .z) (.n 269099 .z .z)) (.n 903239 (.n 624584 (.n 538199 .z .z) .z) (.n 1076399 .z .z))) .z .z) .z) (.n 247 [1, 0, 1, 0, 0, 1, 0, 1] (.n 620273 (.n 310136 .z .z) .z) .z .z)) (.n 254 [0, 1, 0, 1, 0, 1, 0, 1] (.n 632428 .z .z) (.n 253 [1, 0, 0, 1, 0, 1, 0, 1] (.n 349079 (.n 174539 .z .z) .z) (.n 252 [0, 0, 0, 1, 0, 1, 0, 1] (.n 1047238 .z .z) .z .z) .z) (.n 256 [0, 2, 0, 1, 0, 1, 0, 1] (.n 809608 .z .z) .z .z))) (.n 267 [1, 1, 0, 0, 1, 1, 0, 1] (.n 545858 .z .z) (.n 261 [1, 1, 1, 1, 0, 1, 0, 1] (.n 752669 (.n 376334 .z .z) .z) (.n 260 [0, 1, 1, 1, 0, 1, 0, 1] (.n 1076113 .z .z) (.n 258 [0, 0, 1, 1, 0, 1, 0, 1] (.n 18298 .z .z) .z .z) .z) (.n 262 [0, 2, 1, 1, 0, 1, 0, 1] (.n 742498 .z .z) .z .z)) (.n 276 [0, 0, 0, 1, 1, 1, 0, 1] (.n 296323 .z .z) (.n 275 [1, 2, 1, 0, 1, 1, 0, 1] (.n 644126 (.n 106358 .z .z) .z) (.n 271 [1, 0, 1, 0, 1, 1, 0, 1] (.n 1116161 (.n 1050428 .z .z) .z) .z .z) .z) (.n 278 [0, 1, 0, 1, 1, 1, 0, 1] (.n 993943 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 304 [0, 2, 0, 1, 0, 0, 1, 1] (.n 11773 .z .z) (.n 293 [1, 2, 0, 0, 0, 0, 1, 1] (.n 316643 (.n 158321 .z .z) .z) (.n 284 [0, 1, 1, 1, 1, 1, 0, 1] (.n 178183 .z .z) (.n 282 [0, 0, 1, 1, 1, 1, 0, 1] (.n 778123 .z .z) (.n 281 [1, 2, 0, 1, 1, 1, 0, 1] (.n 245009 (.n 122504 (.n 81524 .z .z) (.n 163049 .z .z)) (.n 652199 (.n 326099 .z .z) .z)) .z .z) .z) (.n 289 [1, 0, 0, 0, 0, 0, 1, 1] (.n 493223 (.n 246611 .z .z) .z) .z .z)) (.n 302 [0, 1, 0, 1, 0, 0, 1, 1] (.n 129508 .z .z) (.n 300 [0, 0, 0, 1, 0, 0, 1, 1] (.n 242698 .z .z) (.n 297 [1, 1, 1, 0, 0, 0, 1, 1] (.n 776693 (.n 388346 .z .z) .z) .z .z) .z) (.n 303 [1, 1, 0, 1, 0, 0, 1, 1] (.n 43169 .z .z) .z .z))) (.n 324 [0, 0, 0, 1, 1, 0, 1, 1] (.n 1008133 .z .z) (.n 317 [1, 2, 0, 0, 1, 0, 1, 1] (.n 710741 (.n 239588 .z .z) .z) (.n 308 [0, 1, 1, 1, 0, 0, 1, 1] (.n 1154158 .z .z) (.n 307 [1, 0, 1, 1, 0, 0, 1, 1] (.n 1080194 (.n 880064 (.n 578234 .z .z) .z) (.n 1156469 (.n 1131044 .z .z) .z)) .z .z) .z) (.n 321 [1, 1, 1, 0, 1, 0, 1, 1] (.n 147053 (.n 73526 .z .z) .z) .z .z)) (.n 328 [0, 2, 0, 1, 1, 0, 1, 1] (.n 838588 .z .z) (.n 327 [1, 1, 0, 1, 1, 0, 1, 1] (.n 1053974 (.n 670214 (.n 317069 (.n 158534 .z .z) .z) (.n 926054 .z .z)) (.n 1165904 (.n 1149914 (.n 1117934 .z .z) .z) (.n 1173899 .z .z))) (.n 326 [0, 1, 0, 1, 1, 0, 1, 1] (.n 951208 .z .z) .z .z) .z) (.n 330 [0, 0, 1, 1, 1, 0, 1, 1] (.n 446638 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g7 : Grp :=
  (.n 356 [0, 1, 1, 1, 0, 1, 1, 1] (.n 1132873 .z .z) (.n 350 [0, 1, 0, 1, 0, 1, 1, 1] (.n 696448 .z .z) (.n 337 [1, 0, 0, 0, 0, 1, 1, 1] (.n 619016 (.n 56138 .z .z) .z) (.n 335 [1, 2, 1, 1, 1, 0, 1, 1] (.n 885914 (.n 589934 .z .z) (.n 1179869 .z .z)) (.n 334 [0, 2, 1, 1, 1, 0, 1, 1] (.n 1175818 .z .z) .z .z) .z) (.n 341 [1, 2, 0, 0, 0, 1, 1, 1] (.n 903746 (.n 625598 .z .z) .z) .z .z)) (.n 354 [0, 0, 1, 1, 0, 1, 1, 1] (.n 642658 .z .z) (.n 352 [0, 2, 0, 1, 0, 1, 1, 1] (.n 63313 .z .z) (.n 351 [1, 1, 0, 1, 0, 1, 1, 1] (.n 904004 (.n 626114 .z .z) (.n 1042949 .z .z)) .z .z) .z) (.n 355 [1, 0, 1, 1, 0, 1, 1, 1] (.n 841484 (.n 505844 (.n 501074 .z .z) .z) (.n 1011689 (.n 1002149 .z .z) .z)) .z .z))) (.n 372 [0, 0, 0, 1, 1, 1, 1, 1] (.n 1136338 .z .z) (.n 361 [1, 0, 0, 0, 1, 1, 1, 1] (.n 723626 (.n 265358 .z .z) .z) (.n 359 [1, 2, 1, 1, 0, 1, 1, 1] (.n 886049 (.n 590204 (.n 443024 .z .z) .z) (.n 1180409 .z .z)) (.n 358 [0, 2, 1, 1, 0, 1, 1, 1] (.n 1177438 .z .z) .z .z) .z) (.n 365 [1, 2, 0, 0, 1, 1, 1, 1] (.n 1139036 (.n 1096178 .z .z) .z) .z .z)) (.n 380 [0, 1, 1, 1, 1, 1, 1, 1] (.n 1181878 .z .z) (.n 379 [1, 0, 1, 1, 1, 1, 1, 1] (.n 1181864 (.n 1181834 (.n 590939 .z .z) .z) (.n 1181879 .z .z)) (.n 375 [1, 1, 0, 1, 1, 1, 1, 1] (.n 1180514 (.n 886334 (.n 590774 .z .z) (.n 1034114 .z .z)) (.n 1181549 (.n 1181204 .z .z) .z)) .z .z) .z) (.n 382 [0, 2, 1, 1, 1, 1, 1, 1] (.n 1181893 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 188 [0, 1, 1, 1, 1, 1, 1, 0] (.n 69448 .z .z) (.n 90 [0, 0, 1, 1, 1, 1, 0, 0] (.n 1091128 .z .z) (.n 44 [0, 1, 1, 1, 1, 0, 0, 0] (.n 96013 .z .z) g0 g1) (.n 138 [0, 0, 1, 1, 1, 0, 1, 0] (.n 493498 .z .z) g2 g3)) (.n 280 [0, 2, 0, 1, 1, 1, 0, 1] (.n 735028 .z .z) (.n 236 [0, 1, 1, 1, 1, 0, 0, 1] (.n 865408 .z .z) g4 g5) (.n 331 [1, 0, 1, 1, 1, 0, 1, 1] (.n 936809 (.n 468404 .z .z) .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowOK ps [0, 1, 1, 1, 1, 1, 1, 0] (.n 69448 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [0, 0, 1, 1, 1, 1, 0, 0] (.n 1091128 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [0, 1, 1, 1, 1, 0, 0, 0] (.n 96013 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [0, 0, 1, 1, 1, 0, 1, 0] (.n 493498 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [0, 2, 0, 1, 1, 1, 0, 1] (.n 735028 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [0, 1, 1, 1, 1, 0, 0, 1] (.n 865408 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [1, 0, 1, 1, 1, 0, 1, 1] (.n 936809 (.n 468404 .z .z) .z) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 c_g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 275 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 275)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case275


namespace Case279

private abbrev ps : List ℕ := [3, 19, 26227, 529510939, 715827883, 2903110321, 119232435043, 85384915399027, 6444365376140611199022187]
private abbrev NE : List ℕ := [3, 1, 1, 1, 1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^279+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 54 [2, 1, 0, 1, 1, 0, 0, 0, 0] (.n 1171531 .z .z) (.n 26 [2, 0, 1, 1, 0, 0, 0, 0, 0] (.n 452266 .z .z) (.n 14 [2, 1, 1, 0, 0, 0, 0, 0, 0] (.n 966151 .z .z) (.n 5 [1, 1, 0, 0, 0, 0, 0, 0, 0] (.n 643561 .z .z) (.n 3 [3, 0, 0, 0, 0, 0, 0, 0, 0] (.n 1095986 .z .z) (.n 2 [2, 0, 0, 0, 0, 0, 0, 0, 0] (.n 924169 .z .z) (.n 1 [1, 0, 0, 0, 0, 0, 0, 0, 0] (.n 408718 .z .z) .z .z) .z) (.n 4 [0, 1, 0, 0, 0, 0, 0, 0, 0] (.n 748789 .z .z) .z .z)) (.n 10 [2, 0, 1, 0, 0, 0, 0, 0, 0] (.n 628453 .z .z) (.n 8 [0, 0, 1, 0, 0, 0, 0, 0, 0] (.n 928501 .z .z) (.n 7 [3, 1, 0, 0, 0, 0, 0, 0, 0] (.n 1086326 (.n 990758 .z .z) .z) .z .z) .z) (.n 12 [0, 1, 1, 0, 0, 0, 0, 0, 0] (.n 422098 .z .z) .z .z))) (.n 22 [2, 1, 0, 1, 0, 0, 0, 0, 0] (.n 813679 .z .z) (.n 19 [3, 0, 0, 1, 0, 0, 0, 0, 0] (.n 425723 .z .z) (.n 17 [1, 0, 0, 1, 0, 0, 0, 0, 0] (.n 285826 .z .z) (.n 16 [0, 0, 0, 1, 0, 0, 0, 0, 0] (.n 857479 .z .z) .z .z) .z) (.n 21 [1, 1, 0, 1, 0, 0, 0, 0, 0] (.n 77248 .z .z) .z .z)) (.n 24 [0, 0, 1, 1, 0, 0, 0, 0, 0] (.n 524713 .z .z) (.n 23 [3, 1, 0, 1, 0, 0, 0, 0, 0] (.n 271226 .z .z) .z .z) (.n 25 [1, 0, 1, 1, 0, 0, 0, 0, 0] (.n 174904 .z .z) .z .z)))) (.n 42 [2, 0, 1, 0, 1, 0, 0, 0, 0] (.n 385804 .z .z) (.n 36 [0, 1, 0, 0, 1, 0, 0, 0, 0] (.n 573526 .z .z) (.n 33 [1, 0, 0, 0, 1, 0, 0, 0, 0] (.n 874579 .z .z) (.n 31 [3, 1, 1, 1, 0, 0, 0, 0, 0] (.n 1030349 (.n 878804 .z .z) .z) (.n 28 [0, 1, 1, 1, 0, 0, 0, 0, 0] (.n 89821 .z .z) .z .z) .z) (.n 34 [2, 0, 0, 0, 1, 0, 0, 0, 0] (.n 291526 .z .z) .z .z)) (.n 39 [3, 1, 0, 0, 1, 0, 0, 0, 0] (.n 842324 (.n 506054 (.n 502754 .z .z) .z) (.n 1012109 (.n 843974 .z .z) .z)) (.n 38 [2, 1, 0, 0, 1, 0, 0, 0, 0] (.n 326368 .z .z) .z .z) (.n 41 [1, 0, 1, 0, 1, 0, 0, 0, 0] (.n 1157413 .z .z) .z .z))) (.n 50 [2, 0, 0, 1, 1, 0, 0, 0, 0] (.n 984988 .z .z) (.n 47 [3, 1, 1, 0, 1, 0, 0, 0, 0] (.n 698006 (.n 214118 .z .z) .z) (.n 45 [1, 1, 1, 0, 1, 0, 0, 0, 0] (.n 745171 .z .z) (.n 44 [0, 1, 1, 0, 1, 0, 0, 0, 0] (.n 1053619 .z .z) .z .z) .z) (.n 48 [0, 0, 0, 1, 1, 0, 0, 0, 0] (.n 591631 .z .z) .z .z)) (.n 52 [0, 1, 0, 1, 1, 0, 0, 0, 0] (.n 1088623 .z .z) (.n 51 [3, 0, 0, 1, 1, 0, 0, 0, 0] (.n 722294 .z .z) .z .z) (.n 53 [1, 1, 0, 1, 1, 0, 0, 0, 0] (.n 1150804 .z .z) .z .z))))) (.n 85 [1, 1, 0, 1, 0, 1, 0, 0, 0] (.n 560038 .z .z) (.n 71 [3, 1, 0, 0, 0, 1, 0, 0, 0] (.n 617693 (.n 308846 .z .z) .z) (.n 65 [1, 0, 0, 0, 0, 1, 0, 0, 0] (.n 436933 .z .z) (.n 61 [1, 1, 1, 1, 1, 0, 0, 0, 0] (.n 865093 .z .z) (.n 57 [1, 0, 1, 1, 1, 0, 0, 0, 0] (.n 1072141 .z .z) (.n 56 [0, 0, 1, 1, 1, 0, 0, 0, 0] (.n 852634 .z .z) .z .z) .z) (.n 62 [2, 1, 1, 1, 1, 0, 0, 0, 0] (.n 288364 .z .z) .z .z)) (.n 68 [0, 1, 0, 0, 0, 1, 0, 0, 0] (.n 131194 .z .z) (.n 67 [3, 0, 0, 0, 0, 1, 0, 0, 0] (.n 1099121 .z .z) (.n 66 [2, 0, 0, 0, 0, 1, 0, 0, 0] (.n 933574 .z .z) .z .z) .z) (.n 69 [1, 1, 0, 0, 0, 1, 0, 0, 0] (.n 831661 .z .z) .z .z))) (.n 78 [2, 1, 1, 0, 0, 1, 0, 0, 0] (.n 922261 .z .z) (.n 76 [0, 1, 1, 0, 0, 1, 0, 0, 0] (.n 27088 .z .z) (.n 74 [2, 0, 1, 0, 0, 1, 0, 0, 0] (.n 976438 .z .z) (.n 72 [0, 0, 1, 0, 0, 1, 0, 0, 0] (.n 514681 .z .z) .z .z) .z) (.n 77 [1, 1, 1, 0, 0, 1, 0, 0, 0] (.n 402994 .z .z) .z .z)) (.n 81 [1, 0, 0, 1, 0, 1, 0, 0, 0] (.n 3676 .z .z) (.n 80 [0, 0, 0, 1, 0, 1, 0, 0, 0] (.n 11029 .z .z) .z .z) (.n 83 [3, 0, 0, 1, 0, 1, 0, 0, 0] (.n 394373 .z .z) .z .z)))) (.n 96 [0, 0, 0, 0, 1, 1, 0, 0, 0] (.n 1106398 .z .z) (.n 90 [2, 0, 1, 1, 0, 1, 0, 0, 0] (.n 518101 .z .z) (.n 88 [0, 0, 1, 1, 0, 1, 0, 0, 0] (.n 1117228 .z .z) (.n 87 [3, 1, 0, 1, 0, 1, 0, 0, 0] (.n 456191 .z .z) (.n 86 [2, 1, 0, 1, 0, 1, 0, 0, 0] (.n 186679 .z .z) .z .z) .z) (.n 89 [1, 0, 1, 1, 0, 1, 0, 0, 0] (.n 372409 .z .z) .z .z)) (.n 94 [2, 1, 1, 1, 0, 1, 0, 0, 0] (.n 711523 .z .z) (.n 92 [0, 1, 1, 1, 0, 1, 0, 0, 0] (.n 494236 .z .z) .z .z) (.n 95 [3, 1, 1, 1, 0, 1, 0, 0, 0] (.n 631139 (.n 315569 .z .z) .z) .z .z))) (.n 105 [1, 0, 1, 0, 1, 1, 0, 0, 0] (.n 959908 .z .z) (.n 100 [0, 1, 0, 0, 1, 1, 0, 0, 0] (.n 307051 .z .z) (.n 98 [2, 0, 0, 0, 1, 1, 0, 0, 0] (.n 385576 .z .z) (.n 97 [1, 0, 0, 0, 1, 1, 0, 0, 0] (.n 1156729 .z .z) .z .z) .z) (.n 103 [3, 1, 0, 0, 1, 1, 0, 0, 0] (.n 317789 (.n 158894 .z .z) (.n 670394 .z .z)) .z .z)) (.n 109 [1, 1, 1, 0, 1, 1, 0, 0, 0] (.n 610366 .z .z) (.n 108 [0, 1, 1, 0, 1, 1, 0, 0, 0] (.n 649204 .z .z) .z .z) (.n 111 [3, 1, 1, 0, 1, 1, 0, 0, 0] (.n 461783 (.n 230891 .z .z) .z) .z .z))))))

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 172 [0, 1, 1, 0, 1, 0, 1, 0, 0] (.n 1039711 .z .z) (.n 144 [0, 0, 0, 1, 0, 0, 1, 0, 0] (.n 1020271 .z .z) (.n 130 [2, 0, 0, 0, 0, 0, 1, 0, 0] (.n 575671 .z .z) (.n 121 [1, 0, 1, 1, 1, 1, 0, 0, 0] (.n 683401 .z .z) (.n 117 [1, 1, 0, 1, 1, 1, 0, 0, 0] (.n 69229 .z .z) (.n 115 [3, 0, 0, 1, 1, 1, 0, 0, 0] (.n 408794 .z .z) (.n 114 [2, 0, 0, 1, 1, 1, 0, 0, 0] (.n 44488 .z .z) .z .z) .z) (.n 118 [2, 1, 0, 1, 1, 1, 0, 0, 0] (.n 811006 .z .z) .z .z)) (.n 128 [0, 0, 0, 0, 0, 0, 1, 0, 0] (.n 453463 .z .z) (.n 126 [2, 1, 1, 1, 1, 1, 0, 0, 0] (.n 1131679 .z .z) (.n 125 [1, 1, 1, 1, 1, 1, 0, 0, 0] (.n 1031248 .z .z) .z .z) .z) (.n 129 [1, 0, 0, 0, 0, 0, 1, 0, 0] (.n 545119 .z .z) .z .z))) (.n 138 [2, 0, 1, 0, 0, 0, 1, 0, 0] (.n 262114 .z .z) (.n 135 [3, 1, 0, 0, 0, 0, 1, 0, 0] (.n 51569 .z .z) (.n 134 [2, 1, 0, 0, 0, 0, 1, 0, 0] (.n 154708 .z .z) (.n 132 [0, 1, 0, 0, 0, 0, 1, 0, 0] (.n 210481 .z .z) .z .z) .z) (.n 137 [1, 0, 1, 0, 0, 0, 1, 0, 0] (.n 786343 .z .z) .z .z)) (.n 140 [0, 1, 1, 0, 0, 0, 1, 0, 0] (.n 124159 .z .z) (.n 139 [3, 0, 1, 0, 0, 0, 1, 0, 0] (.n 87371 .z .z) .z .z) (.n 141 [1, 1, 1, 0, 0, 0, 1, 0, 0] (.n 41386 .z .z) .z .z)))) (.n 157 [1, 1, 1, 1, 0, 0, 1, 0, 0] (.n 313933 .z .z) (.n 150 [2, 1, 0, 1, 0, 0, 1, 0, 0] (.n 151111 .z .z) (.n 148 [0, 1, 0, 1, 0, 0, 1, 0, 0] (.n 178108 .z .z) (.n 147 [3, 0, 0, 1, 0, 0, 1, 0, 0] (.n 453779 (.n 169109 (.n 84554 .z .z) .z) (.n 907559 (.n 633224 .z .z) .z)) (.n 146 [2, 0, 0, 1, 0, 0, 1, 0, 0] (.n 507328 .z .z) .z .z) .z) (.n 149 [1, 1, 0, 1, 0, 0, 1, 0, 0] (.n 453334 .z .z) .z .z)) (.n 153 [1, 0, 1, 1, 0, 0, 1, 0, 0] (.n 55261 .z .z) (.n 152 [0, 0, 1, 1, 0, 0, 1, 0, 0] (.n 165784 .z .z) .z .z) (.n 155 [3, 0, 1, 1, 0, 0, 1, 0, 0] (.n 1056713 (.n 528356 .z .z) .z) .z .z))) (.n 165 [1, 1, 0, 0, 1, 0, 1, 0, 0] (.n 731953 .z .z) (.n 161 [1, 0, 0, 0, 1, 0, 1, 0, 0] (.n 906271 .z .z) (.n 160 [0, 0, 0, 0, 1, 0, 1, 0, 0] (.n 355024 .z .z) (.n 158 [2, 1, 1, 1, 0, 0, 1, 0, 0] (.n 104644 .z .z) .z .z) .z) (.n 163 [3, 0, 0, 0, 1, 0, 1, 0, 0] (.n 1100921 (.n 1019948 .z .z) .z) .z .z)) (.n 168 [0, 0, 1, 0, 1, 0, 1, 0, 0] (.n 844198 .z .z) (.n 167 [3, 1, 0, 0, 1, 0, 1, 0, 0] (.n 737936 .z .z) .z .z) (.n 169 [1, 0, 1, 0, 1, 0, 1, 0, 0] (.n 675364 .z .z) .z .z))))) (.n 204 [0, 1, 1, 0, 0, 1, 1, 0, 0] (.n 393769 .z .z) (.n 190 [2, 1, 1, 1, 1, 0, 1, 0, 0] (.n 1144276 .z .z) (.n 181 [1, 1, 0, 1, 1, 0, 1, 0, 0] (.n 785776 .z .z) (.n 178 [2, 0, 0, 1, 1, 0, 1, 0, 0] (.n 249004 .z .z) (.n 177 [1, 0, 0, 1, 1, 0, 1, 0, 0] (.n 747013 .z .z) (.n 174 [2, 1, 1, 0, 1, 0, 1, 0, 0] (.n 509488 .z .z) .z .z) .z) (.n 179 [3, 0, 0, 1, 1, 0, 1, 0, 0] (.n 476966 .z .z) .z .z)) (.n 188 [0, 1, 1, 1, 1, 0, 1, 0, 0] (.n 843328 .z .z) (.n 186 [2, 0, 1, 1, 1, 0, 1, 0, 0] (.n 467143 .z .z) .z .z) (.n 189 [1, 1, 1, 1, 1, 0, 1, 0, 0] (.n 1069039 .z .z) .z .z))) (.n 199 [3, 1, 0, 0, 0, 1, 1, 0, 0] (.n 568844 .z .z) (.n 196 [0, 1, 0, 0, 0, 1, 1, 0, 0] (.n 1176061 .z .z) (.n 194 [2, 0, 0, 0, 0, 1, 1, 0, 0] (.n 512971 .z .z) (.n 192 [0, 0, 0, 0, 0, 1, 1, 0, 0] (.n 1071058 .z .z) .z .z) .z) (.n 198 [2, 1, 0, 0, 0, 1, 1, 0, 0] (.n 524638 .z .z) .z .z)) (.n 202 [2, 0, 1, 0, 0, 1, 1, 0, 0] (.n 306004 .z .z) (.n 201 [1, 0, 1, 0, 0, 1, 1, 0, 0] (.n 918013 .z .z) .z .z) (.n 203 [3, 0, 1, 0, 0, 1, 1, 0, 0] (.n 889931 .z .z) .z .z)))) (.n 221 [1, 1, 1, 1, 0, 1, 1, 0, 0] (.n 991093 .z .z) (.n 214 [2, 1, 0, 1, 0, 1, 1, 0, 0] (.n 1179391 .z .z) (.n 211 [3, 0, 0, 1, 0, 1, 1, 0, 0] (.n 583019 (.n 291509 .z .z) (.n 1166039 .z .z)) (.n 208 [0, 0, 0, 1, 0, 1, 1, 0, 0] (.n 753796 .z .z) (.n 205 [1, 1, 1, 0, 0, 1, 1, 0, 0] (.n 919186 .z .z) .z .z) .z) (.n 212 [0, 1, 0, 1, 0, 1, 1, 0, 0] (.n 1159363 .z .z) .z .z)) (.n 217 [1, 0, 1, 1, 0, 1, 1, 0, 0] (.n 1102351 .z .z) (.n 216 [0, 0, 1, 1, 0, 1, 1, 0, 0] (.n 943264 .z .z) .z .z) (.n 219 [3, 0, 1, 1, 0, 1, 1, 0, 0] (.n 122483 (.n 61241 .z .z) .z) .z .z))) (.n 230 [2, 1, 0, 0, 1, 1, 1, 0, 0] (.n 3634 .z .z) (.n 227 [3, 0, 0, 0, 1, 1, 1, 0, 0] (.n 602456 (.n 23018 .z .z) .z) (.n 225 [1, 0, 0, 0, 1, 1, 1, 0, 0] (.n 207166 .z .z) (.n 222 [2, 1, 1, 1, 0, 1, 1, 0, 0] (.n 330364 .z .z) .z .z) .z) (.n 229 [1, 1, 0, 0, 1, 1, 1, 0, 0] (.n 10903 .z .z) .z .z)) (.n 232 [0, 0, 1, 0, 1, 1, 1, 0, 0] (.n 66718 .z .z) (.n 231 [3, 1, 0, 0, 1, 1, 1, 0, 0] (.n 1211 .z .z) .z .z) (.n 233 [1, 0, 1, 0, 1, 1, 1, 0, 0] (.n 810169 .z .z) .z .z))))))

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 296 [0, 0, 1, 0, 1, 0, 0, 1, 0] (.n 569116 .z .z) (.n 267 [3, 0, 1, 0, 0, 0, 0, 1, 0] (.n 831026 (.n 480158 .z .z) .z) (.n 251 [3, 0, 1, 1, 1, 1, 1, 0, 0] (.n 725234 (.n 268574 .z .z) (.n 953564 .z .z)) (.n 243 [3, 0, 0, 1, 1, 1, 1, 0, 0] (.n 991106 .z .z) (.n 241 [1, 0, 0, 1, 1, 1, 1, 0, 0] (.n 646693 .z .z) (.n 238 [2, 1, 1, 0, 1, 1, 1, 0, 0] (.n 283768 .z .z) (.n 236 [0, 1, 1, 0, 1, 1, 1, 0, 0] (.n 190126 .z .z) .z .z) .z) (.n 242 [2, 0, 0, 1, 1, 1, 1, 0, 0] (.n 609529 .z .z) .z .z)) (.n 248 [0, 0, 1, 1, 1, 1, 1, 0, 0] (.n 160141 .z .z) (.n 247 [3, 1, 0, 1, 1, 1, 1, 0, 0] (.n 363188 .z .z) (.n 245 [1, 1, 0, 1, 1, 1, 1, 0, 0] (.n 904906 .z .z) .z .z) .z) (.n 250 [2, 0, 1, 1, 1, 1, 1, 0, 0] (.n 805723 .z .z) .z .z))) (.n 259 [3, 0, 0, 0, 0, 0, 0, 1, 0] (.n 25754 .z .z) (.n 256 [0, 0, 0, 0, 0, 0, 0, 1, 0] (.n 695371 .z .z) (.n 253 [1, 1, 1, 1, 1, 1, 1, 0, 0] (.n 749269 .z .z) (.n 252 [0, 1, 1, 1, 1, 1, 1, 0, 0] (.n 1065913 .z .z) .z .z) .z) (.n 258 [2, 0, 0, 0, 0, 0, 0, 1, 0] (.n 77263 .z .z) .z .z)) (.n 264 [0, 0, 1, 0, 0, 0, 0, 1, 0] (.n 1145329 .z .z) (.n 262 [2, 1, 0, 0, 0, 0, 0, 1, 0] (.n 377296 .z .z) .z .z) (.n 265 [1, 0, 1, 0, 0, 0, 0, 1, 0] (.n 775741 .z .z) .z .z)))) (.n 282 [2, 0, 1, 1, 0, 0, 0, 1, 0] (.n 1078069 .z .z) (.n 273 [1, 0, 0, 1, 0, 0, 0, 1, 0] (.n 164074 .z .z) (.n 271 [3, 1, 1, 0, 0, 0, 0, 1, 0] (.n 585116 .z .z) (.n 270 [2, 1, 1, 0, 0, 0, 0, 1, 0] (.n 573454 .z .z) (.n 269 [1, 1, 1, 0, 0, 0, 0, 1, 0] (.n 538468 .z .z) .z .z) .z) (.n 272 [0, 0, 0, 1, 0, 0, 0, 1, 0] (.n 492223 .z .z) .z .z)) (.n 279 [3, 1, 0, 1, 0, 0, 0, 1, 0] (.n 809624 (.n 497879 (.n 248939 .z .z) .z) (.n 995759 .z .z)) (.n 278 [2, 1, 0, 1, 0, 0, 0, 1, 0] (.n 65083 .z .z) .z .z) (.n 281 [1, 0, 1, 1, 0, 0, 0, 1, 0] (.n 870418 .z .z) .z .z))) (.n 290 [2, 0, 0, 0, 1, 0, 0, 1, 0] (.n 138709 .z .z) (.n 287 [3, 1, 1, 1, 0, 0, 0, 1, 0] (.n 184793 (.n 92396 .z .z) .z) (.n 285 [1, 1, 1, 1, 0, 0, 0, 1, 0] (.n 481246 .z .z) (.n 283 [3, 0, 1, 1, 0, 0, 0, 1, 0] (.n 1147286 .z .z) .z .z) .z) (.n 289 [1, 0, 0, 0, 1, 0, 0, 1, 0] (.n 416128 .z .z) .z .z)) (.n 292 [0, 1, 0, 0, 1, 0, 0, 1, 0] (.n 314524 .z .z) (.n 291 [3, 0, 0, 0, 1, 0, 0, 1, 0] (.n 440201 .z .z) .z .z) (.n 295 [3, 1, 0, 0, 1, 0, 0, 1, 0] (.n 1100171 (.n 1018448 .z .z) .z) .z .z))))) (.n 335 [3, 1, 1, 0, 0, 1, 0, 1, 0] (.n 1083581 .z .z) (.n 313 [1, 0, 1, 1, 1, 0, 0, 1, 0] (.n 978889 .z .z) (.n 305 [1, 0, 0, 1, 1, 0, 0, 1, 0] (.n 211726 .z .z) (.n 302 [2, 1, 1, 0, 1, 0, 0, 1, 0] (.n 183031 .z .z) (.n 299 [3, 0, 1, 0, 1, 0, 0, 1, 0] (.n 579599 (.n 289799 (.n 144899 .z .z) .z) (.n 1159199 .z .z)) (.n 298 [2, 0, 1, 0, 1, 0, 0, 1, 0] (.n 1113808 .z .z) .z .z) .z) (.n 304 [0, 0, 0, 1, 1, 0, 0, 1, 0] (.n 635179 .z .z) .z .z)) (.n 311 [3, 1, 0, 1, 1, 0, 0, 1, 0] (.n 180941 .z .z) (.n 310 [2, 1, 0, 1, 1, 0, 0, 1, 0] (.n 542824 .z .z) (.n 307 [3, 0, 0, 1, 1, 0, 0, 1, 0] (.n 1127996 (.n 1074098 .z .z) .z) .z .z) .z) (.n 312 [0, 0, 1, 1, 1, 0, 0, 1, 0] (.n 572878 .z .z) .z .z))) (.n 323 [3, 0, 0, 0, 0, 1, 0, 1, 0] (.n 1099154 (.n 1016414 .z .z) .z) (.n 320 [0, 0, 0, 0, 0, 1, 0, 1, 0] (.n 259606 .z .z) (.n 319 [3, 1, 1, 1, 1, 0, 0, 1, 0] (.n 26459 (.n 13229 (.n 6614 .z .z) .z) (.n 594254 .z .z)) (.n 314 [2, 0, 1, 1, 1, 0, 0, 1, 0] (.n 326296 .z .z) .z .z) .z) (.n 322 [2, 0, 0, 0, 0, 1, 0, 1, 0] (.n 685453 .z .z) .z .z)) (.n 333 [1, 1, 1, 0, 0, 1, 0, 1, 0] (.n 297073 .z .z) (.n 329 [1, 0, 1, 0, 0, 1, 0, 1, 0] (.n 916816 .z .z) .z .z) (.n 334 [2, 1, 1, 0, 0, 1, 0, 1, 0] (.n 886954 .z .z) .z .z)))) (.n 353 [1, 0, 0, 0, 1, 1, 0, 1, 0] (.n 933403 .z .z) (.n 346 [2, 0, 1, 1, 0, 1, 0, 1, 0] (.n 607819 .z .z) (.n 342 [2, 1, 0, 1, 0, 1, 0, 1, 0] (.n 491443 .z .z) (.n 338 [2, 0, 0, 1, 0, 1, 0, 1, 0] (.n 1064161 .z .z) (.n 337 [1, 0, 0, 1, 0, 1, 0, 1, 0] (.n 828694 .z .z) .z .z) .z) (.n 343 [3, 1, 0, 1, 0, 1, 0, 1, 0] (.n 163814 .z .z) .z .z)) (.n 349 [1, 1, 1, 1, 0, 1, 0, 1, 0] (.n 531406 .z .z) (.n 347 [3, 0, 1, 1, 0, 1, 0, 1, 0] (.n 990536 .z .z) .z .z) (.n 351 [3, 1, 1, 1, 0, 1, 0, 1, 0] (.n 1145756 (.n 1109618 .z .z) .z) .z .z))) (.n 360 [0, 0, 1, 0, 1, 1, 0, 1, 0] (.n 73786 .z .z) (.n 356 [0, 1, 0, 0, 1, 1, 0, 1, 0] (.n 22969 .z .z) (.n 355 [3, 0, 0, 0, 1, 1, 0, 1, 0] (.n 891641 .z .z) (.n 354 [2, 0, 0, 0, 1, 1, 0, 1, 0] (.n 311134 .z .z) .z .z) .z) (.n 359 [3, 1, 0, 0, 1, 1, 0, 1, 0] (.n 482363 (.n 241181 .z .z) .z) .z .z)) (.n 363 [3, 0, 1, 0, 1, 1, 0, 1, 0] (.n 1050914 (.n 657974 (.n 134054 .z .z) (.n 919934 .z .z)) (.n 1149149 (.n 1116404 .z .z) .z)) (.n 362 [2, 0, 1, 0, 1, 1, 0, 1, 0] (.n 402163 .z .z) .z .z) (.n 365 [1, 1, 1, 0, 1, 1, 0, 1, 0] (.n 498934 .z .z) .z .z))))))

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 437 [1, 1, 0, 1, 1, 0, 1, 1, 0] (.n 85369 .z .z) (.n 407 [3, 1, 0, 1, 0, 0, 1, 1, 0] (.n 972986 .z .z) (.n 383 [3, 1, 1, 1, 1, 1, 0, 1, 0] (.n 1001444 (.n 863864 (.n 545834 .z .z) .z) (.n 1091669 .z .z)) (.n 375 [3, 1, 0, 1, 1, 1, 0, 1, 0] (.n 814211 .z .z) (.n 371 [3, 0, 0, 1, 1, 1, 0, 1, 0] (.n 105383 (.n 52691 .z .z) .z) (.n 369 [1, 0, 0, 1, 1, 1, 0, 1, 0] (.n 948451 .z .z) (.n 368 [0, 0, 0, 1, 1, 1, 0, 1, 0] (.n 481564 .z .z) .z .z) .z) (.n 374 [2, 1, 0, 1, 1, 1, 0, 1, 0] (.n 78844 .z .z) .z .z)) (.n 378 [2, 0, 1, 1, 1, 1, 0, 1, 0] (.n 351376 .z .z) (.n 377 [1, 0, 1, 1, 1, 1, 0, 1, 0] (.n 1054129 .z .z) (.n 376 [0, 0, 1, 1, 1, 1, 0, 1, 0] (.n 798598 .z .z) .z .z) .z) (.n 382 [2, 1, 1, 1, 1, 1, 0, 1, 0] (.n 640543 .z .z) .z .z))) (.n 398 [2, 1, 1, 0, 0, 0, 1, 1, 0] (.n 840271 .z .z) (.n 396 [0, 1, 1, 0, 0, 0, 1, 1, 0] (.n 471073 .z .z) (.n 386 [2, 0, 0, 0, 0, 0, 1, 1, 0] (.n 1178959 .z .z) (.n 385 [1, 0, 0, 0, 0, 0, 1, 1, 0] (.n 1173088 .z .z) .z .z) .z) (.n 397 [1, 1, 1, 0, 0, 0, 1, 1, 0] (.n 157024 .z .z) .z .z)) (.n 401 [1, 0, 0, 1, 0, 0, 1, 1, 0] (.n 915391 .z .z) (.n 400 [0, 0, 0, 1, 0, 0, 1, 1, 0] (.n 382384 .z .z) .z .z) (.n 406 [2, 1, 0, 1, 0, 0, 1, 1, 0] (.n 555169 .z .z) .z .z)))) (.n 423 [3, 1, 0, 0, 1, 0, 1, 1, 0] (.n 825089 (.n 468284 .z .z) .z) (.n 416 [0, 0, 0, 0, 1, 0, 1, 1, 0] (.n 305263 .z .z) (.n 414 [2, 1, 1, 1, 0, 0, 1, 1, 0] (.n 722758 .z .z) (.n 412 [0, 1, 1, 1, 0, 0, 1, 1, 0] (.n 595351 .z .z) (.n 408 [0, 0, 1, 1, 0, 0, 1, 1, 0] (.n 674623 .z .z) .z .z) .z) (.n 415 [3, 1, 1, 1, 0, 0, 1, 1, 0] (.n 1028849 (.n 514424 .z .z) .z) .z .z)) (.n 418 [2, 0, 0, 0, 1, 0, 1, 1, 0] (.n 690526 .z .z) (.n 417 [1, 0, 0, 0, 1, 0, 1, 1, 0] (.n 889684 .z .z) .z .z) (.n 422 [2, 1, 0, 0, 1, 0, 1, 1, 0] (.n 222958 .z .z) .z .z))) (.n 431 [3, 1, 1, 0, 1, 0, 1, 1, 0] (.n 742673 .z .z) (.n 428 [0, 1, 1, 0, 1, 0, 1, 1, 0] (.n 1141864 .z .z) (.n 427 [3, 0, 1, 0, 1, 0, 1, 1, 0] (.n 1109951 .z .z) (.n 425 [1, 0, 1, 0, 1, 0, 1, 1, 0] (.n 534403 .z .z) .z .z) .z) (.n 429 [1, 1, 1, 0, 1, 0, 1, 1, 0] (.n 774586 .z .z) .z .z)) (.n 434 [2, 0, 0, 1, 1, 0, 1, 1, 0] (.n 540673 .z .z) (.n 432 [0, 0, 0, 1, 1, 0, 1, 1, 0] (.n 138481 .z .z) .z .z) (.n 436 [0, 1, 0, 1, 1, 0, 1, 1, 0] (.n 256108 .z .z) .z .z))))) (.n 470 [2, 1, 0, 1, 0, 1, 1, 1, 0] (.n 470524 .z .z) (.n 450 [2, 0, 0, 0, 0, 1, 1, 1, 0] (.n 276079 .z .z) (.n 445 [1, 1, 1, 1, 1, 0, 1, 1, 0] (.n 819763 .z .z) (.n 441 [1, 0, 1, 1, 1, 0, 1, 1, 0] (.n 210871 .z .z) (.n 440 [0, 0, 1, 1, 1, 0, 1, 1, 0] (.n 632614 .z .z) (.n 438 [2, 1, 0, 1, 1, 0, 1, 1, 0] (.n 28456 .z .z) .z .z) .z) (.n 443 [3, 0, 1, 1, 1, 0, 1, 1, 0] (.n 286073 (.n 143036 .z .z) .z) .z .z)) (.n 447 [3, 1, 1, 1, 1, 0, 1, 1, 0] (.n 1010336 .z .z) (.n 446 [2, 1, 1, 1, 1, 0, 1, 1, 0] (.n 667219 .z .z) .z .z) (.n 449 [1, 0, 0, 0, 0, 1, 1, 1, 0] (.n 828238 .z .z) .z .z))) (.n 460 [0, 1, 1, 0, 0, 1, 1, 1, 0] (.n 571393 .z .z) (.n 456 [0, 0, 1, 0, 0, 1, 1, 1, 0] (.n 219421 .z .z) (.n 453 [1, 1, 0, 0, 0, 1, 1, 1, 0] (.n 230206 .z .z) (.n 452 [0, 1, 0, 0, 0, 1, 1, 1, 0] (.n 690619 .z .z) .z .z) .z) (.n 459 [3, 0, 1, 0, 0, 1, 1, 1, 0] (.n 1032749 (.n 883604 .z .z) .z) .z .z)) (.n 464 [0, 0, 0, 1, 0, 1, 1, 1, 0] (.n 90829 .z .z) (.n 461 [1, 1, 1, 0, 0, 1, 1, 1, 0] (.n 978394 .z .z) .z .z) (.n 469 [1, 1, 0, 1, 0, 1, 1, 1, 0] (.n 229678 .z .z) .z .z)))) (.n 489 [1, 0, 1, 0, 1, 1, 1, 1, 0] (.n 584563 .z .z) (.n 480 [0, 0, 0, 0, 1, 1, 1, 1, 0] (.n 596818 .z .z) (.n 473 [1, 0, 1, 1, 0, 1, 1, 1, 0] (.n 962644 .z .z) (.n 472 [0, 0, 1, 1, 0, 1, 1, 1, 0] (.n 524143 .z .z) (.n 471 [3, 1, 0, 1, 0, 1, 1, 1, 0] (.n 944771 .z .z) .z .z) .z) (.n 478 [2, 1, 1, 1, 0, 1, 1, 1, 0] (.n 1136578 .z .z) .z .z)) (.n 484 [0, 1, 0, 0, 1, 1, 1, 1, 0] (.n 404641 .z .z) (.n 482 [2, 0, 0, 0, 1, 1, 1, 1, 0] (.n 1116886 .z .z) .z .z) (.n 487 [3, 1, 0, 0, 1, 1, 1, 1, 0] (.n 496499 (.n 248249 .z .z) .z) .z .z))) (.n 500 [0, 1, 0, 1, 1, 1, 1, 1, 0] (.n 911323 .z .z) (.n 493 [1, 1, 1, 0, 1, 1, 1, 1, 0] (.n 715021 .z .z) (.n 492 [0, 1, 1, 0, 1, 1, 1, 1, 0] (.n 963169 .z .z) (.n 491 [3, 0, 1, 0, 1, 1, 1, 1, 0] (.n 852881 .z .z) .z .z) .z) (.n 495 [3, 1, 1, 0, 1, 1, 1, 1, 0] (.n 604733 .z .z) .z .z)) (.n 502 [2, 1, 0, 1, 1, 1, 1, 1, 0] (.n 363901 .z .z) (.n 501 [1, 1, 0, 1, 1, 1, 1, 1, 0] (.n 1091704 .z .z) .z .z) (.n 504 [0, 0, 1, 1, 1, 1, 1, 1, 0] (.n 309709 .z .z) .z .z))))))

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 570 [2, 0, 1, 1, 1, 0, 0, 0, 1] (.n 13081 .z .z) (.n 535 [3, 1, 0, 1, 0, 0, 0, 0, 1] (.n 1146044 (.n 1110194 (.n 1038494 .z .z) .z) (.n 1163969 .z .z)) (.n 518 [2, 1, 0, 0, 0, 0, 0, 0, 1] (.n 943126 .z .z) (.n 512 [0, 0, 0, 0, 0, 0, 0, 0, 1] (.n 536911 .z .z) (.n 510 [2, 1, 1, 1, 1, 1, 1, 1, 0] (.n 77839 .z .z) (.n 509 [1, 1, 1, 1, 1, 1, 1, 1, 0] (.n 233518 .z .z) (.n 507 [3, 0, 1, 1, 1, 1, 1, 1, 0] (.n 492983 (.n 246491 .z .z) .z) .z .z) .z) (.n 511 [3, 1, 1, 1, 1, 1, 1, 1, 0] (.n 25946 .z .z) .z .z)) (.n 516 [0, 1, 0, 0, 0, 0, 0, 0, 1] (.n 214873 .z .z) (.n 515 [3, 0, 0, 0, 0, 0, 0, 0, 1] (.n 445199 (.n 31829 (.n 15914 .z .z) (.n 63659 .z .z)) (.n 890399 (.n 598904 .z .z) .z)) (.n 514 [2, 0, 0, 0, 0, 0, 0, 0, 1] (.n 190978 .z .z) .z .z) .z) (.n 517 [1, 1, 0, 0, 0, 0, 0, 0, 1] (.n 465589 .z .z) .z .z))) (.n 528 [0, 0, 0, 1, 0, 0, 0, 0, 1] (.n 894928 .z .z) (.n 525 [1, 1, 1, 0, 0, 0, 0, 0, 1] (.n 767368 .z .z) (.n 523 [3, 0, 1, 0, 0, 0, 0, 0, 1] (.n 941321 (.n 700748 .z .z) .z) (.n 521 [1, 0, 1, 0, 0, 0, 0, 0, 1] (.n 397261 .z .z) .z .z) .z) (.n 526 [2, 1, 1, 0, 0, 0, 0, 0, 1] (.n 1043719 .z .z) .z .z)) (.n 532 [0, 1, 0, 1, 0, 0, 0, 0, 1] (.n 855766 .z .z) (.n 530 [2, 0, 0, 1, 0, 0, 0, 0, 1] (.n 99436 .z .z) .z .z) (.n 534 [2, 1, 0, 1, 0, 0, 0, 0, 1] (.n 751693 .z .z) .z .z)))) (.n 554 [2, 0, 1, 0, 1, 0, 0, 0, 1] (.n 317803 .z .z) (.n 547 [3, 0, 0, 0, 1, 0, 0, 0, 1] (.n 496916 .z .z) (.n 539 [3, 0, 1, 1, 0, 0, 0, 0, 1] (.n 123281 .z .z) (.n 538 [2, 0, 1, 1, 0, 0, 0, 0, 1] (.n 369844 .z .z) (.n 537 [1, 0, 1, 1, 0, 0, 0, 0, 1] (.n 1109533 .z .z) .z .z) .z) (.n 543 [3, 1, 1, 1, 0, 0, 0, 0, 1] (.n 1001768 .z .z) .z .z)) (.n 549 [1, 1, 0, 0, 1, 0, 0, 0, 1] (.n 48766 .z .z) (.n 548 [0, 1, 0, 0, 1, 0, 0, 0, 1] (.n 146299 .z .z) .z .z) (.n 551 [3, 1, 0, 0, 1, 0, 0, 0, 1] (.n 399383 (.n 199691 .z .z) .z) .z .z))) (.n 565 [1, 1, 0, 1, 1, 0, 0, 0, 1] (.n 115723 .z .z) (.n 557 [1, 1, 1, 0, 1, 0, 0, 0, 1] (.n 983254 .z .z) (.n 556 [0, 1, 1, 0, 1, 0, 0, 0, 1] (.n 585973 .z .z) (.n 555 [3, 0, 1, 0, 1, 0, 0, 0, 1] (.n 893864 (.n 518939 (.n 259469 .z .z) .z) (.n 1037879 .z .z)) .z .z) .z) (.n 558 [2, 1, 1, 0, 1, 0, 0, 0, 1] (.n 327751 .z .z) .z .z)) (.n 567 [3, 1, 0, 1, 1, 0, 0, 0, 1] (.n 275501 .z .z) (.n 566 [2, 1, 0, 1, 1, 0, 0, 0, 1] (.n 826504 .z .z) .z .z) (.n 569 [1, 0, 1, 1, 1, 0, 0, 0, 1] (.n 39244 .z .z) .z .z))))) (.n 599 [3, 1, 0, 1, 0, 1, 0, 0, 1] (.n 257879 (.n 64469 (.n 32234 .z .z) (.n 128939 .z .z)) (.n 894479 (.n 607064 .z .z) .z)) (.n 585 [1, 0, 1, 0, 0, 1, 0, 0, 1] (.n 378451 .z .z) (.n 578 [2, 0, 0, 0, 0, 1, 0, 0, 1] (.n 31093 .z .z) (.n 575 [3, 1, 1, 1, 1, 0, 0, 0, 1] (.n 518489 (.n 360284 (.n 259244 .z .z) .z) (.n 1036979 (.n 720569 .z .z) .z)) (.n 574 [2, 1, 1, 1, 1, 0, 0, 0, 1] (.n 747148 .z .z) (.n 572 [0, 1, 1, 1, 1, 0, 0, 0, 1] (.n 814861 .z .z) .z .z) .z) (.n 576 [0, 0, 0, 0, 0, 1, 0, 0, 1] (.n 279841 .z .z) .z .z)) (.n 581 [1, 1, 0, 0, 0, 1, 0, 0, 1] (.n 813574 .z .z) (.n 580 [0, 1, 0, 0, 0, 1, 0, 0, 1] (.n 76933 .z .z) (.n 579 [3, 0, 0, 0, 0, 1, 0, 0, 1] (.n 596129 (.n 10364 .z .z) .z) .z .z) .z) (.n 582 [2, 1, 0, 0, 0, 1, 0, 0, 1] (.n 1059121 .z .z) .z .z))) (.n 592 [0, 0, 0, 1, 0, 1, 0, 0, 1] (.n 1101838 .z .z) (.n 590 [2, 1, 1, 0, 0, 1, 0, 0, 1] (.n 607954 .z .z) (.n 589 [1, 1, 1, 0, 0, 1, 0, 0, 1] (.n 641968 .z .z) (.n 587 [3, 0, 1, 0, 0, 1, 0, 0, 1] (.n 1092623 (.n 546311 .z .z) .z) .z .z) .z) (.n 591 [3, 1, 1, 0, 0, 1, 0, 0, 1] (.n 990581 .z .z) .z .z)) (.n 596 [0, 1, 0, 1, 0, 1, 0, 0, 1] (.n 1053271 .z .z) (.n 594 [2, 0, 0, 1, 0, 1, 0, 0, 1] (.n 516391 .z .z) .z .z) (.n 598 [2, 1, 0, 1, 0, 1, 0, 0, 1] (.n 773638 .z .z) .z .z)))) (.n 612 [0, 1, 0, 0, 1, 1, 0, 0, 1] (.n 1130689 .z .z) (.n 605 [1, 1, 1, 1, 0, 1, 0, 0, 1] (.n 814756 .z .z) (.n 603 [3, 0, 1, 1, 0, 1, 0, 0, 1] (.n 932111 .z .z) (.n 602 [2, 0, 1, 1, 0, 1, 0, 0, 1] (.n 432544 .z .z) (.n 601 [1, 0, 1, 1, 0, 1, 0, 0, 1] (.n 115738 .z .z) .z .z) .z) (.n 604 [0, 1, 1, 1, 0, 1, 0, 0, 1] (.n 80479 .z .z) .z .z)) (.n 610 [2, 0, 0, 0, 1, 1, 0, 0, 1] (.n 1073794 .z .z) (.n 607 [3, 1, 1, 1, 0, 1, 0, 0, 1] (.n 484493 (.n 242246 .z .z) .z) .z .z) (.n 611 [3, 0, 0, 0, 1, 1, 0, 0, 1] (.n 1145861 .z .z) .z .z))) (.n 621 [1, 1, 1, 0, 1, 1, 0, 0, 1] (.n 911149 .z .z) (.n 619 [3, 0, 1, 0, 1, 1, 0, 0, 1] (.n 85034 .z .z) (.n 618 [2, 0, 1, 0, 1, 1, 0, 0, 1] (.n 255103 .z .z) (.n 615 [3, 1, 0, 0, 1, 1, 0, 0, 1] (.n 1179998 .z .z) .z .z) .z) (.n 620 [0, 1, 1, 0, 1, 1, 0, 0, 1] (.n 369658 .z .z) .z .z)) (.n 624 [0, 0, 0, 1, 1, 1, 0, 0, 1] (.n 392074 .z .z) (.n 622 [2, 1, 1, 0, 1, 1, 0, 0, 1] (.n 697681 .z .z) .z .z) (.n 627 [3, 0, 0, 1, 1, 1, 0, 0, 1] (.n 1145381 (.n 1108868 .z .z) .z) .z .z))))))

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 691 [3, 0, 0, 1, 1, 0, 1, 0, 1] (.n 995699 (.n 809504 .z .z) .z) (.n 662 [2, 1, 0, 1, 0, 0, 1, 0, 1] (.n 518734 .z .z) (.n 647 [3, 1, 0, 0, 0, 0, 1, 0, 1] (.n 1023398 .z .z) (.n 639 [3, 1, 1, 1, 1, 1, 0, 0, 1] (.n 369449 (.n 295904 (.n 184724 .z .z) .z) (.n 738899 (.n 591809 .z .z) .z)) (.n 636 [0, 1, 1, 1, 1, 1, 0, 0, 1] (.n 614221 .z .z) (.n 633 [1, 0, 1, 1, 1, 1, 0, 0, 1] (.n 738349 .z .z) (.n 631 [3, 1, 0, 1, 1, 1, 0, 0, 1] (.n 742616 .z .z) .z .z) .z) (.n 638 [2, 1, 1, 1, 1, 1, 0, 0, 1] (.n 593533 .z .z) .z .z)) (.n 643 [3, 0, 0, 0, 0, 0, 1, 0, 1] (.n 534251 .z .z) (.n 642 [2, 0, 0, 0, 0, 0, 1, 0, 1] (.n 420859 .z .z) (.n 641 [1, 0, 0, 0, 0, 0, 1, 0, 1] (.n 80683 .z .z) .z .z) .z) (.n 644 [0, 1, 0, 0, 0, 0, 1, 0, 1] (.n 448174 .z .z) .z .z))) (.n 654 [2, 1, 1, 0, 0, 0, 1, 0, 1] (.n 794686 .z .z) (.n 651 [3, 0, 1, 0, 0, 0, 1, 0, 1] (.n 1093364 (.n 875354 (.n 568814 .z .z) (.n 1028624 .z .z)) (.n 1137629 (.n 1105259 .z .z) .z)) (.n 650 [2, 0, 1, 0, 0, 0, 1, 0, 1] (.n 916303 .z .z) (.n 648 [0, 0, 1, 0, 0, 0, 1, 0, 1] (.n 1155361 .z .z) .z .z) .z) (.n 653 [1, 1, 1, 0, 0, 0, 1, 0, 1] (.n 20269 .z .z) .z .z)) (.n 657 [1, 0, 0, 1, 0, 0, 1, 0, 1] (.n 20491 .z .z) (.n 656 [0, 0, 0, 1, 0, 0, 1, 0, 1] (.n 61474 .z .z) .z .z) (.n 659 [3, 0, 0, 1, 0, 0, 1, 0, 1] (.n 657746 (.n 133598 .z .z) .z) .z .z)))) (.n 674 [2, 0, 0, 0, 1, 0, 1, 0, 1] (.n 738121 .z .z) (.n 670 [2, 1, 1, 1, 0, 0, 1, 0, 1] (.n 58918 .z .z) (.n 665 [1, 0, 1, 1, 0, 0, 1, 0, 1] (.n 994564 .z .z) (.n 664 [0, 0, 1, 1, 0, 0, 1, 0, 1] (.n 619903 .z .z) (.n 663 [3, 1, 0, 1, 0, 0, 1, 0, 1] (.n 566876 .z .z) .z .z) .z) (.n 666 [2, 0, 1, 1, 0, 0, 1, 0, 1] (.n 1119451 .z .z) .z .z)) (.n 672 [0, 0, 0, 0, 1, 0, 1, 0, 1] (.n 733618 .z .z) (.n 671 [3, 1, 1, 1, 0, 0, 1, 0, 1] (.n 792839 (.n 403784 (.n 396419 .z .z) .z) (.n 807569 .z .z)) .z .z) (.n 673 [1, 0, 0, 0, 1, 0, 1, 0, 1] (.n 1032469 .z .z) .z .z))) (.n 683 [3, 0, 1, 0, 1, 0, 1, 0, 1] (.n 909026 .z .z) (.n 679 [3, 1, 0, 0, 1, 0, 1, 0, 1] (.n 54419 .z .z) (.n 678 [2, 1, 0, 0, 1, 0, 1, 0, 1] (.n 163258 .z .z) (.n 676 [0, 1, 0, 0, 1, 0, 1, 0, 1] (.n 287431 .z .z) .z .z) .z) (.n 682 [2, 0, 1, 0, 1, 0, 1, 0, 1] (.n 363289 .z .z) .z .z)) (.n 688 [0, 0, 0, 1, 1, 0, 1, 0, 1] (.n 582511 .z .z) (.n 685 [1, 1, 1, 0, 1, 0, 1, 0, 1] (.n 990436 .z .z) .z .z) (.n 690 [2, 0, 0, 1, 1, 0, 1, 0, 1] (.n 64723 .z .z) .z .z))))) (.n 726 [2, 1, 0, 1, 0, 1, 1, 0, 1] (.n 766399 .z .z) (.n 706 [2, 0, 0, 0, 0, 1, 1, 0, 1] (.n 304864 .z .z) (.n 701 [1, 1, 1, 1, 1, 0, 1, 0, 1] (.n 278593 .z .z) (.n 697 [1, 0, 1, 1, 1, 0, 1, 0, 1] (.n 565696 .z .z) (.n 696 [0, 0, 1, 1, 1, 0, 1, 0, 1] (.n 515194 .z .z) (.n 692 [0, 1, 0, 1, 1, 0, 1, 0, 1] (.n 590503 .z .z) .z .z) .z) (.n 699 [3, 0, 1, 1, 1, 0, 1, 0, 1] (.n 1147661 (.n 1113428 .z .z) .z) .z .z)) (.n 703 [3, 1, 1, 1, 1, 0, 1, 0, 1] (.n 556241 .z .z) (.n 702 [2, 1, 1, 1, 1, 0, 1, 0, 1] (.n 486829 .z .z) .z .z) (.n 705 [1, 0, 0, 0, 0, 1, 1, 0, 1] (.n 914593 .z .z) .z .z))) (.n 717 [1, 1, 1, 0, 0, 1, 1, 0, 1] (.n 462304 .z .z) (.n 712 [0, 0, 1, 0, 0, 1, 1, 0, 1] (.n 349666 .z .z) (.n 711 [3, 1, 0, 0, 0, 1, 1, 0, 1] (.n 502988 .z .z) (.n 708 [0, 1, 0, 0, 0, 1, 1, 0, 1] (.n 579844 .z .z) .z .z) .z) (.n 714 [2, 0, 1, 0, 0, 1, 1, 0, 1] (.n 170173 .z .z) .z .z)) (.n 720 [0, 0, 0, 1, 0, 1, 1, 0, 1] (.n 1045864 .z .z) (.n 718 [2, 1, 1, 0, 0, 1, 1, 0, 1] (.n 942031 .z .z) .z .z) (.n 723 [3, 0, 0, 1, 0, 1, 1, 0, 1] (.n 914213 .z .z) .z .z)))) (.n 740 [0, 1, 0, 0, 1, 1, 1, 0, 1] (.n 422236 .z .z) (.n 734 [2, 1, 1, 1, 0, 1, 1, 0, 1] (.n 949258 .z .z) (.n 729 [1, 0, 1, 1, 0, 1, 1, 0, 1] (.n 922459 .z .z) (.n 728 [0, 0, 1, 1, 0, 1, 1, 0, 1] (.n 403588 .z .z) (.n 727 [3, 1, 0, 1, 0, 1, 1, 0, 1] (.n 1043396 .z .z) .z .z) .z) (.n 730 [2, 0, 1, 1, 0, 1, 1, 0, 1] (.n 307486 .z .z) .z .z)) (.n 737 [1, 0, 0, 0, 1, 1, 1, 0, 1] (.n 1098304 .z .z) (.n 736 [0, 0, 0, 0, 1, 1, 1, 0, 1] (.n 931123 .z .z) .z .z) (.n 738 [2, 0, 0, 0, 1, 1, 1, 0, 1] (.n 760066 .z .z) .z .z))) (.n 749 [1, 1, 1, 0, 1, 1, 1, 0, 1] (.n 683206 .z .z) (.n 745 [1, 0, 1, 0, 1, 1, 1, 0, 1] (.n 1161973 .z .z) (.n 743 [3, 1, 0, 0, 1, 1, 1, 0, 1] (.n 970844 (.n 759794 .z .z) .z) (.n 742 [2, 1, 0, 0, 1, 1, 1, 0, 1] (.n 1097488 .z .z) .z .z) .z) (.n 747 [3, 0, 1, 0, 1, 1, 1, 0, 1] (.n 391751 .z .z) .z .z)) (.n 754 [2, 0, 0, 1, 1, 1, 1, 0, 1] (.n 1027168 .z .z) (.n 752 [0, 0, 0, 1, 1, 1, 1, 0, 1] (.n 971251 .z .z) .z .z) (.n 755 [3, 0, 0, 1, 1, 1, 1, 0, 1] (.n 342389 (.n 171194 .z .z) .z) .z .z))))))

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 827 [3, 0, 1, 1, 1, 0, 0, 1, 1] (.n 478961 .z .z) (.n 795 [3, 0, 1, 1, 0, 0, 0, 1, 1] (.n 670229 (.n 158564 .z .z) .z) (.n 777 [1, 0, 1, 0, 0, 0, 0, 1, 1] (.n 672799 .z .z) (.n 767 [3, 1, 1, 1, 1, 1, 1, 0, 1] (.n 766286 .z .z) (.n 761 [1, 0, 1, 1, 1, 1, 1, 0, 1] (.n 1026541 .z .z) (.n 760 [0, 0, 1, 1, 1, 1, 1, 0, 1] (.n 715834 .z .z) (.n 758 [2, 1, 0, 1, 1, 1, 1, 0, 1] (.n 178471 .z .z) .z .z) .z) (.n 763 [3, 0, 1, 1, 1, 1, 1, 0, 1] (.n 376703 (.n 188351 .z .z) .z) .z .z)) (.n 774 [2, 1, 0, 0, 0, 0, 0, 1, 1] (.n 162724 .z .z) (.n 773 [1, 1, 0, 0, 0, 0, 0, 1, 1] (.n 488173 .z .z) (.n 769 [1, 0, 0, 0, 0, 0, 0, 1, 1] (.n 1002031 .z .z) .z .z) .z) (.n 776 [0, 0, 1, 0, 0, 0, 0, 1, 1] (.n 836503 .z .z) .z .z))) (.n 787 [3, 0, 0, 1, 0, 0, 0, 1, 1] (.n 764531 .z .z) (.n 783 [3, 1, 1, 0, 0, 0, 0, 1, 1] (.n 1049084 (.n 916274 .z .z) (.n 1115489 .z .z)) (.n 780 [0, 1, 1, 0, 0, 0, 0, 1, 1] (.n 1101511 .z .z) (.n 778 [2, 0, 1, 0, 0, 0, 0, 1, 1] (.n 224266 .z .z) .z .z) .z) (.n 786 [2, 0, 0, 1, 0, 0, 0, 1, 1] (.n 1111699 .z .z) .z .z)) (.n 789 [1, 1, 0, 1, 0, 0, 0, 1, 1] (.n 424351 .z .z) (.n 788 [0, 1, 0, 1, 0, 0, 0, 1, 1] (.n 91159 .z .z) .z .z) (.n 794 [2, 0, 1, 1, 0, 0, 0, 1, 1] (.n 475693 .z .z) .z .z)))) (.n 808 [0, 0, 1, 0, 1, 0, 0, 1, 1] (.n 1176964 .z .z) (.n 803 [3, 0, 0, 0, 1, 0, 0, 1, 1] (.n 682394 (.n 528509 (.n 264254 .z .z) .z) (.n 1057019 (.n 932144 .z .z) .z)) (.n 800 [0, 0, 0, 0, 1, 0, 0, 1, 1] (.n 696226 .z .z) (.n 797 [1, 1, 1, 1, 0, 0, 0, 1, 1] (.n 12904 .z .z) (.n 796 [0, 1, 1, 1, 0, 0, 0, 1, 1] (.n 38713 .z .z) .z .z) .z) (.n 802 [2, 0, 0, 0, 1, 0, 0, 1, 1] (.n 865288 .z .z) .z .z)) (.n 805 [1, 1, 0, 0, 1, 0, 0, 1, 1] (.n 883084 .z .z) (.n 804 [0, 1, 0, 0, 1, 0, 0, 1, 1] (.n 285463 .z .z) .z .z) (.n 806 [2, 1, 0, 0, 1, 0, 0, 1, 1] (.n 294361 .z .z) .z .z))) (.n 818 [2, 0, 0, 1, 1, 0, 0, 1, 1] (.n 447706 .z .z) (.n 816 [0, 0, 0, 1, 1, 0, 0, 1, 1] (.n 483673 .z .z) (.n 811 [3, 0, 1, 0, 1, 0, 0, 1, 1] (.n 1159916 (.n 1137938 .z .z) .z) (.n 809 [1, 0, 1, 0, 1, 0, 0, 1, 1] (.n 786286 .z .z) .z .z) .z) (.n 817 [1, 0, 0, 1, 1, 0, 0, 1, 1] (.n 161224 .z .z) .z .z)) (.n 825 [1, 0, 1, 1, 1, 0, 0, 1, 1] (.n 764968 .z .z) (.n 822 [2, 1, 0, 1, 1, 0, 0, 1, 1] (.n 894433 .z .z) .z .z) (.n 826 [2, 0, 1, 1, 1, 0, 0, 1, 1] (.n 254989 .z .z) .z .z))))) (.n 867 [3, 0, 0, 0, 1, 1, 0, 1, 1] (.n 640589 (.n 99284 .z .z) .z) (.n 847 [3, 1, 1, 0, 0, 1, 0, 1, 1] (.n 715634 .z .z) (.n 835 [3, 0, 0, 0, 0, 1, 0, 1, 1] (.n 341933 (.n 170966 .z .z) .z) (.n 832 [0, 0, 0, 0, 0, 1, 0, 1, 1] (.n 958939 .z .z) (.n 831 [3, 1, 1, 1, 1, 0, 0, 1, 1] (.n 958283 .z .z) (.n 828 [0, 1, 1, 1, 1, 0, 0, 1, 1] (.n 1053859 .z .z) .z .z) .z) (.n 833 [1, 0, 0, 0, 0, 1, 0, 1, 1] (.n 713611 .z .z) .z .z)) (.n 841 [1, 0, 1, 0, 0, 1, 0, 1, 1] (.n 638314 .z .z) (.n 840 [0, 0, 1, 0, 0, 1, 0, 1, 1] (.n 733048 .z .z) (.n 837 [1, 1, 0, 0, 0, 1, 0, 1, 1] (.n 535198 .z .z) .z .z) .z) (.n 844 [0, 1, 1, 0, 0, 1, 0, 1, 1] (.n 411811 .z .z) .z .z))) (.n 860 [0, 1, 1, 1, 0, 1, 0, 1, 1] (.n 1026238 .z .z) (.n 851 [3, 0, 0, 1, 0, 1, 0, 1, 1] (.n 165746 .z .z) (.n 850 [2, 0, 0, 1, 0, 1, 0, 1, 1] (.n 497239 .z .z) (.n 849 [1, 0, 0, 1, 0, 1, 0, 1, 1] (.n 309823 .z .z) .z .z) .z) (.n 853 [1, 1, 0, 1, 0, 1, 0, 1, 1] (.n 1135996 .z .z) .z .z)) (.n 864 [0, 0, 0, 0, 1, 1, 0, 1, 1] (.n 316891 .z .z) (.n 861 [1, 1, 1, 1, 0, 1, 0, 1, 1] (.n 342079 .z .z) .z .z) (.n 866 [2, 0, 0, 0, 1, 1, 0, 1, 1] (.n 297853 .z .z) .z .z)))) (.n 881 [1, 0, 0, 1, 1, 1, 0, 1, 1] (.n 637744 .z .z) (.n 873 [1, 0, 1, 0, 1, 1, 0, 1, 1] (.n 441436 .z .z) (.n 870 [2, 1, 0, 0, 1, 1, 0, 1, 1] (.n 451111 .z .z) (.n 869 [1, 1, 0, 0, 1, 1, 0, 1, 1] (.n 171439 .z .z) (.n 868 [0, 1, 0, 0, 1, 1, 0, 1, 1] (.n 514318 .z .z) .z .z) .z) (.n 872 [0, 0, 1, 0, 1, 1, 0, 1, 1] (.n 142414 .z .z) .z .z)) (.n 877 [1, 1, 1, 0, 1, 1, 0, 1, 1] (.n 458668 .z .z) (.n 875 [3, 0, 1, 0, 1, 1, 0, 1, 1] (.n 1009436 (.n 836978 .z .z) .z) .z .z) (.n 880 [0, 0, 0, 1, 1, 1, 0, 1, 1] (.n 731338 .z .z) .z .z))) (.n 892 [0, 1, 1, 1, 1, 1, 0, 1, 1] (.n 292054 .z .z) (.n 890 [2, 0, 1, 1, 1, 1, 0, 1, 1] (.n 1010524 .z .z) (.n 886 [2, 1, 0, 1, 1, 1, 0, 1, 1] (.n 508828 .z .z) (.n 882 [2, 0, 0, 1, 1, 1, 0, 1, 1] (.n 212581 .z .z) .z .z) .z) (.n 891 [3, 0, 1, 1, 1, 1, 0, 1, 1] (.n 1124771 .z .z) .z .z)) (.n 895 [3, 1, 1, 1, 1, 1, 0, 1, 1] (.n 1055981 (.n 930068 .z .z) .z) (.n 893 [1, 1, 1, 1, 1, 1, 0, 1, 1] (.n 97351 .z .z) .z .z) (.n 898 [2, 0, 0, 0, 0, 0, 1, 1, 1] (.n 1016908 .z .z) .z .z))))))

set_option maxRecDepth 100000 in
private def g7 : Grp :=
  (.n 965 [1, 1, 0, 0, 0, 1, 1, 1, 1] (.n 344704 .z .z) (.n 935 [3, 1, 0, 0, 1, 0, 1, 1, 1] (.n 911156 (.n 640418 .z .z) .z) (.n 922 [2, 0, 1, 1, 0, 0, 1, 1, 1] (.n 886549 .z .z) (.n 909 [1, 1, 1, 0, 0, 0, 1, 1, 1] (.n 118498 .z .z) (.n 905 [1, 0, 1, 0, 0, 0, 1, 1, 1] (.n 1069576 .z .z) (.n 904 [0, 0, 1, 0, 0, 0, 1, 1, 1] (.n 844939 .z .z) (.n 901 [1, 1, 0, 0, 0, 0, 1, 1, 1] (.n 658204 .z .z) .z .z) .z) (.n 907 [3, 0, 1, 0, 0, 0, 1, 1, 1] (.n 250163 .z .z) .z .z)) (.n 914 [2, 0, 0, 1, 0, 0, 1, 1, 1] (.n 113401 .z .z) (.n 913 [1, 0, 0, 1, 0, 0, 1, 1, 1] (.n 340204 .z .z) (.n 910 [2, 1, 1, 0, 0, 0, 1, 1, 1] (.n 39499 .z .z) .z .z) .z) (.n 918 [2, 1, 0, 1, 0, 0, 1, 1, 1] (.n 441403 .z .z) .z .z))) (.n 930 [2, 0, 0, 0, 1, 0, 1, 1, 1] (.n 1047004 .z .z) (.n 927 [3, 1, 1, 1, 0, 0, 1, 1, 1] (.n 181433 (.n 90716 .z .z) .z) (.n 925 [1, 1, 1, 1, 0, 0, 1, 1, 1] (.n 451006 .z .z) (.n 924 [0, 1, 1, 1, 0, 0, 1, 1, 1] (.n 171124 .z .z) .z .z) .z) (.n 929 [1, 0, 0, 0, 1, 0, 1, 1, 1] (.n 777223 .z .z) .z .z)) (.n 932 [0, 1, 0, 0, 1, 0, 1, 1, 1] (.n 744769 .z .z) (.n 931 [3, 0, 0, 0, 1, 0, 1, 1, 1] (.n 349001 .z .z) .z .z) (.n 933 [1, 1, 0, 0, 1, 0, 1, 1, 1] (.n 1036186 .z .z) .z .z)))) (.n 950 [2, 1, 0, 1, 1, 0, 1, 1, 1] (.n 935644 .z .z) (.n 941 [1, 1, 1, 0, 1, 0, 1, 1, 1] (.n 70384 .z .z) (.n 939 [3, 0, 1, 0, 1, 0, 1, 1, 1] (.n 148589 .z .z) (.n 938 [2, 0, 1, 0, 1, 0, 1, 1, 1] (.n 445768 .z .z) (.n 936 [0, 0, 1, 0, 1, 0, 1, 1, 1] (.n 466231 .z .z) .z .z) .z) (.n 940 [0, 1, 1, 0, 1, 0, 1, 1, 1] (.n 211153 .z .z) .z .z)) (.n 947 [3, 0, 0, 1, 1, 0, 1, 1, 1] (.n 804203 (.n 402101 .z .z) .z) (.n 945 [1, 0, 0, 1, 1, 0, 1, 1, 1] (.n 146461 .z .z) .z .z) (.n 949 [1, 1, 0, 1, 1, 0, 1, 1, 1] (.n 443143 .z .z) .z .z))) (.n 958 [2, 1, 1, 1, 1, 0, 1, 1, 1] (.n 617593 .z .z) (.n 954 [2, 0, 1, 1, 1, 0, 1, 1, 1] (.n 1097221 .z .z) (.n 953 [1, 0, 1, 1, 1, 0, 1, 1, 1] (.n 927874 .z .z) (.n 951 [3, 1, 0, 1, 1, 0, 1, 1, 1] (.n 1099811 .z .z) .z .z) .z) (.n 956 [0, 1, 1, 1, 1, 0, 1, 1, 1] (.n 830761 .z .z) .z .z)) (.n 962 [2, 0, 0, 0, 0, 1, 1, 1, 1] (.n 1001233 .z .z) (.n 959 [3, 1, 1, 1, 1, 0, 1, 1, 1] (.n 874664 (.n 514139 (.n 257069 (.n 128534 .z .z) .z) (.n 655214 (.n 567434 .z .z) .z)) (.n 1087844 (.n 1028279 (.n 993794 .z .z) .z) (.n 1134869 .z .z))) .z .z) (.n 963 [3, 0, 0, 0, 0, 1, 1, 1, 1] (.n 772874 (.n 727709 (.n 363854 .z .z) .z) (.n 977384 .z .z)) .z .z))))) (.n 994 [2, 0, 0, 0, 1, 1, 1, 1, 1] (.n 890254 .z .z) (.n 980 [0, 1, 0, 1, 0, 1, 1, 1, 1] (.n 376786 .z .z) (.n 974 [2, 1, 1, 0, 0, 1, 1, 1, 1] (.n 506614 .z .z) (.n 969 [1, 0, 1, 0, 0, 1, 1, 1, 1] (.n 511546 .z .z) (.n 968 [0, 0, 1, 0, 0, 1, 1, 1, 1] (.n 352744 .z .z) (.n 966 [2, 1, 0, 0, 0, 1, 1, 1, 1] (.n 114901 .z .z) .z .z) .z) (.n 971 [3, 0, 1, 0, 0, 1, 1, 1, 1] (.n 450803 .z .z) .z .z)) (.n 977 [1, 0, 0, 1, 0, 1, 1, 1, 1] (.n 810454 .z .z) (.n 975 [3, 1, 1, 0, 0, 1, 1, 1, 1] (.n 956801 .z .z) .z .z) (.n 978 [2, 0, 0, 1, 0, 1, 1, 1, 1] (.n 270151 .z .z) .z .z))) (.n 988 [0, 1, 1, 1, 0, 1, 1, 1, 1] (.n 678994 .z .z) (.n 985 [1, 0, 1, 1, 0, 1, 1, 1, 1] (.n 1148578 .z .z) (.n 983 [3, 1, 0, 1, 0, 1, 1, 1, 1] (.n 626789 (.n 313394 .z .z) (.n 747644 .z .z)) (.n 982 [2, 1, 0, 1, 0, 1, 1, 1, 1] (.n 698473 .z .z) .z .z) .z) (.n 986 [2, 0, 1, 1, 0, 1, 1, 1, 1] (.n 776824 .z .z) .z .z)) (.n 991 [3, 1, 1, 1, 0, 1, 1, 1, 1] (.n 200243 (.n 100121 .z .z) .z) (.n 989 [1, 1, 1, 1, 0, 1, 1, 1, 1] (.n 620296 .z .z) .z .z) (.n 993 [1, 0, 0, 0, 1, 1, 1, 1, 1] (.n 306973 .z .z) .z .z)))) (.n 1006 [2, 1, 1, 0, 1, 1, 1, 1, 1] (.n 1148926 .z .z) (.n 1002 [2, 0, 1, 0, 1, 1, 1, 1, 1] (.n 555493 .z .z) (.n 999 [3, 1, 0, 0, 1, 1, 1, 1, 1] (.n 160763 (.n 80381 .z .z) .z) (.n 997 [1, 1, 0, 0, 1, 1, 1, 1, 1] (.n 264976 .z .z) (.n 996 [0, 1, 0, 0, 1, 1, 1, 1, 1] (.n 794929 .z .z) .z .z) .z) (.n 1000 [0, 0, 1, 0, 1, 1, 1, 1, 1] (.n 271861 .z .z) .z .z)) (.n 1004 [0, 1, 1, 0, 1, 1, 1, 1, 1] (.n 885178 .z .z) (.n 1003 [3, 0, 1, 0, 1, 1, 1, 1, 1] (.n 973094 .z .z) .z .z) (.n 1005 [1, 1, 1, 0, 1, 1, 1, 1, 1] (.n 1082989 .z .z) .z .z))) (.n 1016 [0, 0, 1, 1, 1, 1, 1, 1, 1] (.n 1181638 .z .z) (.n 1014 [2, 1, 0, 1, 1, 1, 1, 1, 1] (.n 1142554 .z .z) (.n 1013 [1, 1, 0, 1, 1, 1, 1, 1, 1] (.n 1063873 .z .z) (.n 1011 [3, 0, 0, 1, 1, 1, 1, 1, 1] (.n 932738 .z .z) .z .z) .z) (.n 1015 [3, 1, 0, 1, 1, 1, 1, 1, 1] (.n 1168781 .z .z) .z .z)) (.n 1020 [0, 1, 1, 1, 1, 1, 1, 1, 1] (.n 1181881 .z .z) (.n 1017 [1, 0, 1, 1, 1, 1, 1, 1, 1] (.n 1181809 .z .z) .z .z) (.n 1022 [2, 1, 1, 1, 1, 1, 1, 1, 1] (.n 1181893 .z .z) .z .z))))))

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 505 [1, 0, 1, 1, 1, 1, 1, 1, 0] (.n 891166 .z .z) (.n 234 [2, 0, 1, 0, 1, 1, 1, 0, 0] (.n 664021 .z .z) (.n 112 [0, 0, 0, 1, 1, 1, 0, 0, 0] (.n 400396 .z .z) g0 g1) (.n 366 [2, 1, 1, 0, 1, 1, 0, 1, 0] (.n 954241 .z .z) g2 g3)) (.n 756 [0, 1, 0, 1, 1, 1, 1, 0, 1] (.n 424348 .z .z) (.n 629 [1, 1, 0, 1, 1, 1, 0, 0, 1] (.n 774073 .z .z) g4 g5) (.n 899 [3, 0, 0, 0, 0, 0, 1, 1, 1] (.n 338969 (.n 169484 .z .z) (.n 675689 .z .z)) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowOK ps [1, 0, 1, 1, 1, 1, 1, 1, 0] (.n 891166 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [2, 0, 1, 0, 1, 1, 1, 0, 0] (.n 664021 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [0, 0, 0, 1, 1, 1, 0, 0, 0] (.n 400396 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [2, 1, 1, 0, 1, 1, 0, 1, 0] (.n 954241 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [0, 1, 0, 1, 1, 1, 1, 0, 1] (.n 424348 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [1, 1, 0, 1, 1, 1, 0, 0, 1] (.n 774073 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [3, 0, 0, 0, 0, 0, 1, 1, 1] (.n 338969 (.n 169484 .z .z) (.n 675689 .z .z)) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 c_g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 279 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 279)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case279


namespace Case285

private abbrev ps : List ℕ := [3, 11, 331, 571, 2281, 174763, 1101811, 160465489, 3011347479614249131, 15653990705896313547269237220041169361]
private abbrev NE : List ℕ := [2, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^285+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 79 [1, 0, 1, 0, 1, 1, 0, 0, 0, 0] (.n 1118551 .z .z) (.n 35 [2, 1, 1, 0, 1, 0, 0, 0, 0, 0] (.n 1024346 .z .z) (.n 17 [2, 1, 0, 1, 0, 0, 0, 0, 0, 0] (.n 637151 .z .z) (.n 10 [1, 1, 1, 0, 0, 0, 0, 0, 0, 0] (.n 965749 .z .z) (.n 6 [0, 0, 1, 0, 0, 0, 0, 0, 0, 0] (.n 1140463 .z .z) (.n 3 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0] (.n 472408 .z .z) (.n 1 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0] (.n 156304 .z .z) .z .z) (.n 5 [2, 1, 0, 0, 0, 0, 0, 0, 0, 0] (.n 971741 .z .z) .z .z)) (.n 9 [0, 1, 1, 0, 0, 0, 0, 0, 0, 0] (.n 533458 .z .z) (.n 7 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0] (.n 1168084 .z .z) .z .z) .z)) (.n 13 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0] (.n 933784 .z .z) (.n 12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 0] (.n 437563 .z .z) (.n 11 [2, 1, 1, 0, 0, 0, 0, 0, 0, 0] (.n 1109846 .z .z) .z .z) .z) (.n 16 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0] (.n 729559 .z .z) (.n 15 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0] (.n 1006783 .z .z) .z .z) .z))) (.n 25 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0] (.n 1118749 .z .z) (.n 22 [1, 1, 1, 1, 0, 0, 0, 0, 0, 0] (.n 109324 .z .z) (.n 21 [0, 1, 1, 1, 0, 0, 0, 0, 0, 0] (.n 327973 .z .z) (.n 19 [1, 0, 1, 1, 0, 0, 0, 0, 0, 0] (.n 20674 .z .z) .z .z) .z) (.n 24 [0, 0, 0, 0, 1, 0, 0, 0, 0, 0] (.n 992458 .z .z) (.n 23 [2, 1, 1, 1, 0, 0, 0, 0, 0, 0] (.n 430406 .z .z) .z .z) .z)) (.n 31 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0] (.n 710374 .z .z) (.n 28 [1, 1, 0, 0, 1, 0, 0, 0, 0, 0] (.n 746374 .z .z) (.n 27 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0] (.n 1057228 .z .z) .z .z) .z) (.n 34 [1, 1, 1, 0, 1, 0, 0, 0, 0, 0] (.n 709249 .z .z) (.n 33 [0, 1, 1, 0, 1, 0, 0, 0, 0, 0] (.n 945853 .z .z) .z .z) .z)))) (.n 54 [0, 0, 1, 0, 0, 1, 0, 0, 0, 0] (.n 295894 .z .z) (.n 46 [1, 1, 1, 1, 1, 0, 0, 0, 0, 0] (.n 121294 .z .z) (.n 41 [2, 1, 0, 1, 1, 0, 0, 0, 0, 0] (.n 775946 .z .z) (.n 39 [0, 1, 0, 1, 1, 0, 0, 0, 0, 0] (.n 1074043 .z .z) (.n 37 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0] (.n 786439 .z .z) .z .z) (.n 40 [1, 1, 0, 1, 1, 0, 0, 0, 0, 0] (.n 1145944 .z .z) .z .z)) (.n 43 [1, 0, 1, 1, 1, 0, 0, 0, 0, 0] (.n 152344 .z .z) (.n 42 [0, 0, 1, 1, 1, 0, 0, 0, 0, 0] (.n 457033 .z .z) .z .z) .z)) (.n 49 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0] (.n 341896 .z .z) (.n 48 [0, 0, 0, 0, 0, 1, 0, 0, 0, 0] (.n 1025689 .z .z) (.n 47 [2, 1, 1, 1, 1, 0, 0, 0, 0, 0] (.n 434396 .z .z) .z .z) .z) (.n 52 [1, 1, 0, 0, 0, 1, 0, 0, 0, 0] (.n 138526 .z .z) (.n 51 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0] (.n 415579 .z .z) .z .z) .z))) (.n 66 [0, 0, 1, 1, 0, 1, 0, 0, 0, 0] (.n 1004404 .z .z) (.n 60 [0, 0, 0, 1, 0, 1, 0, 0, 0, 0] (.n 345394 .z .z) (.n 58 [1, 1, 1, 0, 0, 1, 0, 0, 0, 0] (.n 725266 .z .z) (.n 57 [0, 1, 1, 0, 0, 1, 0, 0, 0, 0] (.n 993904 .z .z) .z .z) .z) (.n 64 [1, 1, 0, 1, 0, 1, 0, 0, 0, 0] (.n 726766 .z .z) (.n 61 [1, 0, 0, 1, 0, 1, 0, 0, 0, 0] (.n 903061 .z .z) .z .z) .z)) (.n 72 [0, 0, 0, 0, 1, 1, 0, 0, 0, 0] (.n 922234 .z .z) (.n 70 [1, 1, 1, 1, 0, 1, 0, 0, 0, 0] (.n 137881 .z .z) (.n 67 [1, 0, 1, 1, 0, 1, 0, 0, 0, 0] (.n 334801 .z .z) .z .z) .z) (.n 78 [0, 0, 1, 0, 1, 1, 0, 0, 0, 0] (.n 991864 .z .z) (.n 76 [1, 1, 0, 0, 1, 1, 0, 0, 0, 0] (.n 672616 .z .z) .z .z) .z))))) (.n 121 [1, 0, 0, 0, 1, 0, 1, 0, 0, 0] (.n 839734 .z .z) (.n 103 [1, 0, 1, 0, 0, 0, 1, 0, 0, 0] (.n 1052089 .z .z) (.n 93 [0, 1, 1, 1, 1, 1, 0, 0, 0, 0] (.n 698644 .z .z) (.n 87 [0, 1, 0, 1, 1, 1, 0, 0, 0, 0] (.n 781804 .z .z) (.n 84 [0, 0, 0, 1, 1, 1, 0, 0, 0, 0] (.n 326584 .z .z) (.n 81 [0, 1, 1, 0, 1, 1, 0, 0, 0, 0] (.n 627394 .z .z) .z .z) (.n 85 [1, 0, 0, 1, 1, 1, 0, 0, 0, 0] (.n 896791 .z .z) .z .z)) (.n 91 [1, 0, 1, 1, 1, 1, 0, 0, 0, 0] (.n 591871 .z .z) (.n 90 [0, 0, 1, 1, 1, 1, 0, 0, 0, 0] (.n 593719 .z .z) .z .z) .z)) (.n 99 [0, 1, 0, 0, 0, 0, 1, 0, 0, 0] (.n 638278 .z .z) (.n 97 [1, 0, 0, 0, 0, 0, 1, 0, 0, 0] (.n 764494 .z .z) (.n 96 [0, 0, 0, 0, 0, 0, 1, 0, 0, 0] (.n 1111588 .z .z) .z .z) .z) (.n 102 [0, 0, 1, 0, 0, 0, 1, 0, 0, 0] (.n 792478 .z .z) (.n 100 [1, 1, 0, 0, 0, 0, 1, 0, 0, 0] (.n 606724 .z .z) .z .z) .z))) (.n 111 [0, 1, 0, 1, 0, 0, 1, 0, 0, 0] (.n 148078 .z .z) (.n 107 [2, 1, 1, 0, 0, 0, 1, 0, 0, 0] (.n 318401 .z .z) (.n 106 [1, 1, 1, 0, 0, 0, 1, 0, 0, 0] (.n 955204 .z .z) (.n 105 [0, 1, 1, 0, 0, 0, 1, 0, 0, 0] (.n 501823 .z .z) .z .z) .z) (.n 109 [1, 0, 0, 1, 0, 0, 1, 0, 0, 0] (.n 936919 .z .z) (.n 108 [0, 0, 0, 1, 0, 0, 1, 0, 0, 0] (.n 446968 .z .z) .z .z) .z)) (.n 118 [1, 1, 1, 1, 0, 0, 1, 0, 0, 0] (.n 527419 .z .z) (.n 117 [0, 1, 1, 1, 0, 0, 1, 0, 0, 0] (.n 400363 .z .z) (.n 112 [1, 1, 0, 1, 0, 0, 1, 0, 0, 0] (.n 837289 .z .z) .z .z) .z) (.n 120 [0, 0, 0, 0, 1, 0, 1, 0, 0, 0] (.n 155413 .z .z) (.n 119 [2, 1, 1, 1, 0, 0, 1, 0, 0, 0] (.n 569771 .z .z) .z .z) .z)))) (.n 139 [1, 0, 1, 1, 1, 0, 1, 0, 0, 0] (.n 83374 .z .z) (.n 130 [1, 1, 1, 0, 1, 0, 1, 0, 0, 0] (.n 244984 .z .z) (.n 126 [0, 0, 1, 0, 1, 0, 1, 0, 0, 0] (.n 993118 .z .z) (.n 124 [1, 1, 0, 0, 1, 0, 1, 0, 0, 0] (.n 721009 .z .z) (.n 123 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0] (.n 981133 .z .z) .z .z) (.n 125 [2, 1, 0, 0, 1, 0, 1, 0, 0, 0] (.n 634301 .z .z) .z .z)) (.n 129 [0, 1, 1, 0, 1, 0, 1, 0, 0, 0] (.n 734953 .z .z) (.n 127 [1, 0, 1, 0, 1, 0, 1, 0, 0, 0] (.n 331039 .z .z) .z .z) .z)) (.n 136 [1, 1, 0, 1, 1, 0, 1, 0, 0, 0] (.n 682249 .z .z) (.n 132 [0, 0, 0, 1, 1, 0, 1, 0, 0, 0] (.n 58228 .z .z) (.n 131 [2, 1, 1, 0, 1, 0, 1, 0, 0, 0] (.n 869591 .z .z) .z .z) .z) (.n 138 [0, 0, 1, 1, 1, 0, 1, 0, 0, 0] (.n 250123 .z .z) (.n 137 [2, 1, 0, 1, 1, 0, 1, 0, 0, 0] (.n 1015346 .z .z) .z .z) .z))) (.n 151 [1, 0, 1, 0, 0, 1, 1, 0, 0, 0] (.n 378691 .z .z) (.n 145 [1, 0, 0, 0, 0, 1, 1, 0, 0, 0] (.n 66016 .z .z) (.n 144 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0] (.n 198049 .z .z) (.n 143 [2, 1, 1, 1, 1, 0, 1, 0, 0, 0] (.n 181601 .z .z) .z .z) .z) (.n 150 [0, 0, 1, 0, 0, 1, 1, 0, 0, 0] (.n 1136074 .z .z) (.n 147 [0, 1, 0, 0, 0, 1, 1, 0, 0, 0] (.n 662674 .z .z) .z .z) .z)) (.n 157 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0] (.n 852901 .z .z) (.n 156 [0, 0, 0, 1, 0, 1, 1, 0, 0, 0] (.n 194914 .z .z) (.n 153 [0, 1, 1, 0, 0, 1, 1, 0, 0, 0] (.n 855394 .z .z) .z .z) .z) (.n 162 [0, 0, 1, 1, 0, 1, 1, 0, 0, 0] (.n 82714 .z .z) (.n 160 [1, 1, 0, 1, 0, 1, 1, 0, 0, 0] (.n 399871 .z .z) .z .z) .z))))))

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 265 [1, 0, 0, 0, 1, 1, 0, 1, 0, 0] (.n 145018 .z .z) (.n 207 [0, 1, 0, 1, 0, 0, 0, 1, 0, 0] (.n 1044916 .z .z) (.n 184 [1, 1, 0, 1, 1, 1, 1, 0, 0, 0] (.n 839056 .z .z) (.n 174 [0, 0, 1, 0, 1, 1, 1, 0, 0, 0] (.n 289624 .z .z) (.n 169 [1, 0, 0, 0, 1, 1, 1, 0, 0, 0] (.n 44071 .z .z) (.n 166 [1, 1, 1, 1, 0, 1, 1, 0, 0, 0] (.n 754621 .z .z) (.n 165 [0, 1, 1, 1, 0, 1, 1, 0, 0, 0] (.n 1081969 .z .z) .z .z) (.n 168 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0] (.n 132214 .z .z) .z .z)) (.n 172 [1, 1, 0, 0, 1, 1, 1, 0, 0, 0] (.n 433786 .z .z) (.n 171 [0, 1, 0, 0, 1, 1, 1, 0, 0, 0] (.n 119464 .z .z) .z .z) .z)) (.n 180 [0, 0, 0, 1, 1, 1, 1, 0, 0, 0] (.n 505279 .z .z) (.n 178 [1, 1, 1, 0, 1, 1, 1, 0, 0, 0] (.n 1083226 .z .z) (.n 177 [0, 1, 1, 0, 1, 1, 1, 0, 0, 0] (.n 885889 .z .z) .z .z) .z) (.n 183 [0, 1, 0, 1, 1, 1, 1, 0, 0, 0] (.n 153379 .z .z) (.n 181 [1, 0, 0, 1, 1, 1, 1, 0, 0, 0] (.n 956356 .z .z) .z .z) .z))) (.n 195 [0, 1, 0, 0, 0, 0, 0, 1, 0, 0] (.n 972241 .z .z) (.n 189 [0, 1, 1, 1, 1, 1, 1, 0, 0, 0] (.n 32599 .z .z) (.n 187 [1, 0, 1, 1, 1, 1, 1, 0, 0, 0] (.n 513496 .z .z) (.n 186 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0] (.n 358594 .z .z) .z .z) .z) (.n 192 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0] (.n 57601 .z .z) (.n 190 [1, 1, 1, 1, 1, 1, 1, 0, 0, 0] (.n 798796 .z .z) .z .z) .z)) (.n 201 [0, 1, 1, 0, 0, 0, 0, 1, 0, 0] (.n 970591 .z .z) (.n 198 [0, 0, 1, 0, 0, 0, 0, 1, 0, 0] (.n 39451 .z .z) (.n 197 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0] (.n 710621 (.n 239348 .z .z) .z) .z .z) .z) (.n 204 [0, 0, 0, 1, 0, 0, 0, 1, 0, 0] (.n 857026 .z .z) (.n 203 [2, 1, 1, 0, 0, 0, 0, 1, 0, 0] (.n 107843 (.n 53921 .z .z) .z) .z .z) .z)))) (.n 239 [2, 1, 1, 1, 1, 0, 0, 1, 0, 0] (.n 677843 .z .z) (.n 227 [2, 1, 1, 0, 1, 0, 0, 1, 0, 0] (.n 568973 (.n 284486 .z .z) .z) (.n 219 [0, 1, 0, 0, 1, 0, 0, 1, 0, 0] (.n 134626 .z .z) (.n 213 [0, 1, 1, 1, 0, 0, 0, 1, 0, 0] (.n 999376 .z .z) (.n 210 [0, 0, 1, 1, 0, 0, 0, 1, 0, 0] (.n 356086 .z .z) .z .z) (.n 216 [0, 0, 0, 0, 1, 0, 0, 1, 0, 0] (.n 298996 .z .z) .z .z)) (.n 225 [0, 1, 1, 0, 1, 0, 0, 1, 0, 0] (.n 393181 .z .z) (.n 221 [2, 1, 0, 0, 1, 0, 0, 1, 0, 0] (.n 408923 (.n 204461 .z .z) .z) .z .z) .z)) (.n 233 [2, 1, 0, 1, 1, 0, 0, 1, 0, 0] (.n 988043 .z .z) (.n 231 [0, 1, 0, 1, 1, 0, 0, 1, 0, 0] (.n 619126 .z .z) (.n 228 [0, 0, 0, 1, 1, 0, 0, 1, 0, 0] (.n 900916 .z .z) .z .z) .z) (.n 237 [0, 1, 1, 1, 1, 0, 0, 1, 0, 0] (.n 191116 .z .z) (.n 234 [0, 0, 1, 1, 1, 0, 0, 1, 0, 0] (.n 920386 .z .z) .z .z) .z))) (.n 253 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0] (.n 320578 .z .z) (.n 245 [2, 1, 0, 0, 0, 1, 0, 1, 0, 0] (.n 1090184 (.n 998474 (.n 568019 .z .z) .z) (.n 1136039 .z .z)) (.n 244 [1, 1, 0, 0, 0, 1, 0, 1, 0, 0] (.n 631633 .z .z) (.n 241 [1, 0, 0, 0, 0, 1, 0, 1, 0, 0] (.n 1038493 .z .z) .z .z) .z) (.n 250 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0] (.n 1158808 .z .z) (.n 247 [1, 0, 1, 0, 0, 1, 0, 1, 0, 0] (.n 927943 .z .z) .z .z) .z)) (.n 259 [1, 0, 1, 1, 0, 1, 0, 1, 0, 0] (.n 815083 .z .z) (.n 257 [2, 1, 0, 1, 0, 1, 0, 1, 0, 0] (.n 618569 (.n 309284 .z .z) .z) (.n 256 [1, 1, 0, 1, 0, 1, 0, 1, 0, 0] (.n 673813 .z .z) .z .z) .z) (.n 263 [2, 1, 1, 1, 0, 1, 0, 1, 0, 0] (.n 318629 (.n 159314 (.n 92624 .z .z) (.n 185249 .z .z)) (.n 637259 (.n 370499 .z .z) (.n 740999 .z .z))) (.n 262 [1, 1, 1, 1, 0, 1, 0, 1, 0, 0] (.n 1041103 .z .z) .z .z) .z))))) (.n 323 [2, 1, 1, 0, 1, 0, 1, 1, 0, 0] (.n 619076 (.n 56258 .z .z) .z) (.n 294 [0, 0, 1, 0, 0, 0, 1, 1, 0, 0] (.n 48856 .z .z) (.n 281 [2, 1, 0, 1, 1, 1, 0, 1, 0, 0] (.n 730859 .z .z) (.n 275 [2, 1, 1, 0, 1, 1, 0, 1, 0, 0] (.n 350264 (.n 191519 (.n 95759 .z .z) .z) (.n 766079 (.n 383039 .z .z) .z)) (.n 271 [1, 0, 1, 0, 1, 1, 0, 1, 0, 0] (.n 921673 .z .z) (.n 268 [1, 1, 0, 0, 1, 1, 0, 1, 0, 0] (.n 335518 .z .z) .z .z) (.n 274 [1, 1, 1, 0, 1, 1, 0, 1, 0, 0] (.n 1050793 .z .z) .z .z)) (.n 280 [1, 1, 0, 1, 1, 1, 0, 1, 0, 0] (.n 1010683 .z .z) (.n 277 [1, 0, 0, 1, 1, 1, 0, 1, 0, 0] (.n 480463 .z .z) .z .z) .z)) (.n 288 [0, 0, 0, 0, 0, 0, 1, 1, 0, 0] (.n 806866 .z .z) (.n 287 [2, 1, 1, 1, 1, 1, 0, 1, 0, 0] (.n 110009 (.n 55004 .z .z) (.n 220019 .z .z)) (.n 286 [1, 1, 1, 1, 1, 1, 0, 1, 0, 0] (.n 660058 .z .z) .z .z) .z) (.n 293 [2, 1, 0, 0, 0, 0, 1, 1, 0, 0] (.n 843833 .z .z) (.n 291 [0, 1, 0, 0, 0, 0, 1, 1, 0, 0] (.n 503131 .z .z) .z .z) .z))) (.n 309 [0, 1, 1, 1, 0, 0, 1, 1, 0, 0] (.n 120436 .z .z) (.n 303 [0, 1, 0, 1, 0, 0, 1, 1, 0, 0] (.n 861946 .z .z) (.n 300 [0, 0, 0, 1, 0, 0, 1, 1, 0, 0] (.n 26251 .z .z) (.n 297 [0, 1, 1, 0, 0, 0, 1, 1, 0, 0] (.n 219331 .z .z) .z .z) .z) (.n 306 [0, 0, 1, 1, 0, 0, 1, 1, 0, 0] (.n 142906 .z .z) (.n 305 [2, 1, 0, 1, 0, 0, 1, 1, 0, 0] (.n 227093 (.n 113546 .z .z) .z) .z .z) .z)) (.n 317 [2, 1, 0, 0, 1, 0, 1, 1, 0, 0] (.n 1037516 (.n 893138 .z .z) .z) (.n 315 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0] (.n 946876 .z .z) (.n 312 [0, 0, 0, 0, 1, 0, 1, 1, 0, 0] (.n 960481 .z .z) .z .z) .z) (.n 321 [0, 1, 1, 0, 1, 0, 1, 1, 0, 0] (.n 506326 .z .z) (.n 318 [0, 0, 1, 0, 1, 0, 1, 1, 0, 0] (.n 842011 .z .z) .z .z) .z)))) (.n 352 [1, 1, 0, 1, 0, 1, 1, 1, 0, 0] (.n 790093 .z .z) (.n 340 [1, 1, 0, 0, 0, 1, 1, 1, 0, 0] (.n 841393 .z .z) (.n 333 [0, 1, 1, 1, 1, 0, 1, 1, 0, 0] (.n 240991 .z .z) (.n 327 [0, 1, 0, 1, 1, 0, 1, 1, 0, 0] (.n 581221 .z .z) (.n 324 [0, 0, 0, 1, 1, 0, 1, 1, 0, 0] (.n 483961 .z .z) .z .z) (.n 330 [0, 0, 1, 1, 1, 0, 1, 1, 0, 0] (.n 287116 .z .z) .z .z)) (.n 337 [1, 0, 0, 0, 0, 1, 1, 1, 0, 0] (.n 982063 .z .z) (.n 335 [2, 1, 1, 1, 1, 0, 1, 1, 0, 0] (.n 1063961 (.n 946028 .z .z) .z) .z .z) .z)) (.n 346 [1, 1, 1, 0, 0, 1, 1, 1, 0, 0] (.n 509578 .z .z) (.n 343 [1, 0, 1, 0, 0, 1, 1, 1, 0, 0] (.n 877783 .z .z) (.n 341 [2, 1, 0, 0, 0, 1, 1, 1, 0, 0] (.n 759554 (.n 674429 (.n 337214 .z .z) .z) (.n 970724 .z .z)) .z .z) .z) (.n 349 [1, 0, 0, 1, 0, 1, 1, 1, 0, 0] (.n 417763 .z .z) (.n 347 [2, 1, 1, 0, 0, 1, 1, 1, 0, 0] (.n 169859 .z .z) .z .z) .z))) (.n 364 [1, 1, 0, 0, 1, 1, 1, 1, 0, 0] (.n 945988 .z .z) (.n 358 [1, 1, 1, 1, 0, 1, 1, 1, 0, 0] (.n 141643 .z .z) (.n 355 [1, 0, 1, 1, 0, 1, 1, 1, 0, 0] (.n 376183 .z .z) (.n 353 [2, 1, 0, 1, 0, 1, 1, 1, 0, 0] (.n 657329 (.n 377639 (.n 328664 .z .z) .z) (.n 755279 .z .z)) .z .z) .z) (.n 361 [1, 0, 0, 0, 1, 1, 1, 1, 0, 0] (.n 950713 .z .z) (.n 359 [2, 1, 1, 1, 0, 1, 1, 1, 0, 0] (.n 441179 (.n 220589 (.n 110294 .z .z) .z) (.n 913994 (.n 646094 .z .z) .z)) .z .z) .z)) (.n 370 [1, 1, 1, 0, 1, 1, 1, 1, 0, 0] (.n 1056208 .z .z) (.n 367 [1, 0, 1, 0, 1, 1, 1, 1, 0, 0] (.n 981238 .z .z) (.n 365 [2, 1, 0, 0, 1, 1, 1, 1, 0, 0] (.n 315329 .z .z) .z .z) .z) (.n 373 [1, 0, 0, 1, 1, 1, 1, 1, 0, 0] (.n 734398 .z .z) (.n 371 [2, 1, 1, 0, 1, 1, 1, 1, 0, 0] (.n 1139999 (.n 569999 .z .z) .z) .z .z) .z))))))

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 460 [1, 1, 0, 0, 1, 1, 0, 0, 1, 0] (.n 951916 .z .z) (.n 418 [1, 1, 1, 0, 1, 0, 0, 0, 1, 0] (.n 538534 .z .z) (.n 397 [1, 0, 0, 1, 0, 0, 0, 0, 1, 0] (.n 109279 .z .z) (.n 390 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0] (.n 472708 .z .z) (.n 387 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0] (.n 41488 .z .z) (.n 383 [2, 1, 1, 1, 1, 1, 1, 1, 0, 0] (.n 1080434 (.n 978974 .z .z) (.n 1131164 .z .z)) (.n 379 [1, 0, 1, 1, 1, 1, 1, 1, 0, 0] (.n 394993 .z .z) .z .z) (.n 385 [1, 0, 0, 0, 0, 0, 0, 0, 1, 0] (.n 940054 .z .z) .z .z)) (.n 389 [2, 1, 0, 0, 0, 0, 0, 0, 1, 0] (.n 923861 .z .z) (.n 388 [1, 1, 0, 0, 0, 0, 0, 0, 1, 0] (.n 407794 .z .z) .z .z) .z)) (.n 394 [1, 1, 1, 0, 0, 0, 0, 0, 1, 0] (.n 408289 .z .z) (.n 393 [0, 1, 1, 0, 0, 0, 0, 0, 1, 0] (.n 42973 .z .z) (.n 391 [1, 0, 1, 0, 0, 0, 0, 0, 1, 0] (.n 945499 .z .z) .z .z) .z) (.n 396 [0, 0, 0, 1, 0, 0, 0, 0, 1, 0] (.n 327838 .z .z) (.n 395 [2, 1, 1, 0, 0, 0, 0, 0, 1, 0] (.n 924026 .z .z) .z .z) .z))) (.n 406 [1, 1, 1, 1, 0, 0, 0, 0, 1, 0] (.n 1033579 .z .z) (.n 401 [2, 1, 0, 1, 0, 0, 0, 0, 1, 0] (.n 970316 .z .z) (.n 400 [1, 1, 0, 1, 0, 0, 0, 0, 1, 0] (.n 547159 .z .z) (.n 399 [0, 1, 0, 1, 0, 0, 0, 0, 1, 0] (.n 459583 .z .z) .z .z) .z) (.n 403 [1, 0, 1, 1, 0, 0, 0, 0, 1, 0] (.n 732319 .z .z) (.n 402 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0] (.n 1015063 .z .z) .z .z) .z)) (.n 412 [1, 1, 0, 0, 1, 0, 0, 0, 1, 0] (.n 970669 .z .z) (.n 409 [1, 0, 0, 0, 1, 0, 0, 0, 1, 0] (.n 40309 .z .z) (.n 408 [0, 0, 0, 0, 1, 0, 0, 0, 1, 0] (.n 120928 .z .z) .z .z) .z) (.n 414 [0, 0, 1, 0, 1, 0, 0, 0, 1, 0] (.n 43213 .z .z) (.n 413 [2, 1, 0, 0, 1, 0, 0, 0, 1, 0] (.n 717521 .z .z) .z .z) .z)))) (.n 436 [1, 1, 0, 0, 0, 1, 0, 0, 1, 0] (.n 180421 .z .z) (.n 427 [1, 0, 1, 1, 1, 0, 0, 0, 1, 0] (.n 563029 .z .z) (.n 423 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0] (.n 971728 .z .z) (.n 420 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0] (.n 51958 .z .z) (.n 419 [2, 1, 1, 0, 1, 0, 0, 0, 1, 0] (.n 573476 .z .z) .z .z) (.n 421 [1, 0, 0, 1, 1, 0, 0, 0, 1, 0] (.n 805249 .z .z) .z .z)) (.n 426 [0, 0, 1, 1, 1, 0, 0, 0, 1, 0] (.n 507193 .z .z) (.n 424 [1, 1, 0, 1, 1, 0, 0, 0, 1, 0] (.n 717874 .z .z) .z .z) .z)) (.n 431 [2, 1, 1, 1, 1, 0, 0, 0, 1, 0] (.n 518471 .z .z) (.n 430 [1, 1, 1, 1, 1, 0, 0, 0, 1, 0] (.n 373519 .z .z) (.n 429 [0, 1, 1, 1, 1, 0, 0, 0, 1, 0] (.n 1120558 .z .z) .z .z) .z) (.n 435 [0, 1, 0, 0, 0, 1, 0, 0, 1, 0] (.n 541264 .z .z) (.n 433 [1, 0, 0, 0, 0, 1, 0, 0, 1, 0] (.n 802741 .z .z) .z .z) .z))) (.n 447 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0] (.n 1158004 .z .z) (.n 442 [1, 1, 1, 0, 0, 1, 0, 0, 1, 0] (.n 296911 .z .z) (.n 439 [1, 0, 1, 0, 0, 1, 0, 0, 1, 0] (.n 902236 .z .z) (.n 438 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0] (.n 342919 .z .z) .z .z) .z) (.n 445 [1, 0, 0, 1, 0, 1, 0, 0, 1, 0] (.n 1094296 .z .z) (.n 444 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0] (.n 919099 .z .z) .z .z) .z)) (.n 453 [0, 1, 1, 1, 0, 1, 0, 0, 1, 0] (.n 639079 .z .z) (.n 451 [1, 0, 1, 1, 0, 1, 0, 0, 1, 0] (.n 767431 .z .z) (.n 450 [0, 0, 1, 1, 0, 1, 0, 0, 1, 0] (.n 1120399 .z .z) .z .z) .z) (.n 457 [1, 0, 0, 0, 1, 1, 0, 0, 1, 0] (.n 1015921 .z .z) (.n 456 [0, 0, 0, 0, 1, 1, 0, 0, 1, 0] (.n 683974 .z .z) .z .z) .z))))) (.n 498 [0, 0, 1, 1, 0, 0, 1, 0, 1, 0] (.n 497788 .z .z) (.n 481 [1, 0, 0, 0, 0, 0, 1, 0, 1, 0] (.n 833464 .z .z) (.n 472 [1, 1, 0, 1, 1, 1, 0, 0, 1, 0] (.n 483946 .z .z) (.n 468 [0, 0, 0, 1, 1, 1, 0, 0, 1, 0] (.n 605599 .z .z) (.n 463 [1, 0, 1, 0, 1, 1, 0, 0, 1, 0] (.n 435121 .z .z) (.n 462 [0, 0, 1, 0, 1, 1, 0, 0, 1, 0] (.n 123469 .z .z) .z .z) (.n 465 [0, 1, 1, 0, 1, 1, 0, 0, 1, 0] (.n 333559 .z .z) .z .z)) (.n 471 [0, 1, 0, 1, 1, 1, 0, 0, 1, 0] (.n 269944 .z .z) (.n 469 [1, 0, 0, 1, 1, 1, 0, 0, 1, 0] (.n 595831 .z .z) .z .z) .z)) (.n 477 [0, 1, 1, 1, 1, 1, 0, 0, 1, 0] (.n 625684 .z .z) (.n 475 [1, 0, 1, 1, 1, 1, 0, 0, 1, 0] (.n 1112281 .z .z) (.n 474 [0, 0, 1, 1, 1, 1, 0, 0, 1, 0] (.n 973054 .z .z) .z .z) .z) (.n 480 [0, 0, 0, 0, 0, 0, 1, 0, 1, 0] (.n 136603 .z .z) (.n 478 [1, 1, 1, 1, 1, 1, 0, 0, 1, 0] (.n 208561 .z .z) .z .z) .z))) (.n 489 [0, 1, 1, 0, 0, 0, 1, 0, 1, 0] (.n 267838 .z .z) (.n 485 [2, 1, 0, 0, 0, 0, 1, 0, 1, 0] (.n 132701 .z .z) (.n 484 [1, 1, 0, 0, 0, 0, 1, 0, 1, 0] (.n 398104 .z .z) (.n 483 [0, 1, 0, 0, 0, 0, 1, 0, 1, 0] (.n 12418 .z .z) .z .z) .z) (.n 487 [1, 0, 1, 0, 0, 0, 1, 0, 1, 0] (.n 588109 .z .z) (.n 486 [0, 0, 1, 0, 0, 0, 1, 0, 1, 0] (.n 582433 .z .z) .z .z) .z)) (.n 493 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0] (.n 949459 .z .z) (.n 491 [2, 1, 1, 0, 0, 0, 1, 0, 1, 0] (.n 161081 .z .z) (.n 490 [1, 1, 1, 0, 0, 0, 1, 0, 1, 0] (.n 483244 .z .z) .z .z) .z) (.n 497 [2, 1, 0, 1, 0, 0, 1, 0, 1, 0] (.n 172031 .z .z) (.n 496 [1, 1, 0, 1, 0, 0, 1, 0, 1, 0] (.n 516094 .z .z) .z .z) .z)))) (.n 515 [2, 1, 1, 0, 1, 0, 1, 0, 1, 0] (.n 1002686 .z .z) (.n 508 [1, 1, 0, 0, 1, 0, 1, 0, 1, 0] (.n 512104 .z .z) (.n 504 [0, 0, 0, 0, 1, 0, 1, 0, 1, 0] (.n 352918 .z .z) (.n 502 [1, 1, 1, 1, 0, 0, 1, 0, 1, 0] (.n 265789 .z .z) (.n 499 [1, 0, 1, 1, 0, 0, 1, 0, 1, 0] (.n 559894 .z .z) .z .z) (.n 503 [2, 1, 1, 1, 0, 0, 1, 0, 1, 0] (.n 482561 .z .z) .z .z)) (.n 507 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0] (.n 354418 .z .z) (.n 505 [1, 0, 0, 0, 1, 0, 1, 0, 1, 0] (.n 905569 .z .z) .z .z) .z)) (.n 511 [1, 0, 1, 0, 1, 0, 1, 0, 1, 0] (.n 1177489 .z .z) (.n 510 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0] (.n 1168678 .z .z) (.n 509 [2, 1, 0, 0, 1, 0, 1, 0, 1, 0] (.n 958631 .z .z) .z .z) .z) (.n 514 [1, 1, 1, 0, 1, 0, 1, 0, 1, 0] (.n 644269 .z .z) (.n 513 [0, 1, 1, 0, 1, 0, 1, 0, 1, 0] (.n 750913 .z .z) .z .z) .z))) (.n 525 [0, 1, 1, 1, 1, 0, 1, 0, 1, 0] (.n 1129393 .z .z) (.n 521 [2, 1, 0, 1, 1, 0, 1, 0, 1, 0] (.n 38936 .z .z) (.n 517 [1, 0, 0, 1, 1, 0, 1, 0, 1, 0] (.n 103009 .z .z) (.n 516 [0, 0, 0, 1, 1, 0, 1, 0, 1, 0] (.n 309028 .z .z) .z .z) .z) (.n 523 [1, 0, 1, 1, 1, 0, 1, 0, 1, 0] (.n 989389 .z .z) (.n 522 [0, 0, 1, 1, 1, 0, 1, 0, 1, 0] (.n 604378 .z .z) .z .z) .z)) (.n 531 [0, 1, 0, 0, 0, 1, 1, 0, 1, 0] (.n 254269 .z .z) (.n 528 [0, 0, 0, 0, 0, 1, 1, 0, 1, 0] (.n 433174 .z .z) (.n 527 [2, 1, 1, 1, 1, 0, 1, 0, 1, 0] (.n 782096 .z .z) .z .z) .z) (.n 534 [0, 0, 1, 0, 0, 1, 1, 0, 1, 0] (.n 951109 .z .z) (.n 532 [1, 1, 0, 0, 0, 1, 1, 0, 1, 0] (.n 872686 .z .z) .z .z) .z))))))

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 641 [2, 1, 0, 1, 0, 1, 0, 1, 1, 0] (.n 1140014 (.n 1014374 (.n 846854 .z .z) (.n 1098134 .z .z)) (.n 1171424 (.n 1160954 .z .z) .z)) (.n 582 [0, 0, 1, 0, 0, 0, 0, 1, 1, 0] (.n 1111621 .z .z) (.n 559 [1, 0, 1, 0, 1, 1, 1, 0, 1, 0] (.n 736081 .z .z) (.n 547 [1, 0, 1, 1, 0, 1, 1, 0, 1, 0] (.n 1162441 .z .z) (.n 543 [0, 1, 0, 1, 0, 1, 1, 0, 1, 0] (.n 1037449 .z .z) (.n 540 [0, 0, 0, 1, 0, 1, 1, 0, 1, 0] (.n 774889 .z .z) (.n 537 [0, 1, 1, 0, 0, 1, 1, 0, 1, 0] (.n 86464 .z .z) .z .z) (.n 541 [1, 0, 0, 1, 0, 1, 1, 0, 1, 0] (.n 652261 .z .z) .z .z)) (.n 546 [0, 0, 1, 1, 0, 1, 1, 0, 1, 0] (.n 1123534 .z .z) (.n 544 [1, 1, 0, 1, 0, 1, 1, 0, 1, 0] (.n 1133746 .z .z) .z .z) .z)) (.n 553 [1, 0, 0, 0, 1, 1, 1, 0, 1, 0] (.n 172606 .z .z) (.n 552 [0, 0, 0, 0, 1, 1, 1, 0, 1, 0] (.n 517819 .z .z) (.n 549 [0, 1, 1, 1, 0, 1, 1, 0, 1, 0] (.n 424474 .z .z) .z .z) .z) (.n 558 [0, 0, 1, 0, 1, 1, 1, 0, 1, 0] (.n 1026349 .z .z) (.n 555 [0, 1, 0, 0, 1, 1, 1, 0, 1, 0] (.n 154519 .z .z) .z .z) .z))) (.n 571 [1, 0, 1, 1, 1, 1, 1, 0, 1, 0] (.n 199996 .z .z) (.n 565 [1, 0, 0, 1, 1, 1, 1, 0, 1, 0] (.n 12721 .z .z) (.n 562 [1, 1, 1, 0, 1, 1, 1, 0, 1, 0] (.n 819031 .z .z) (.n 561 [0, 1, 1, 0, 1, 1, 1, 0, 1, 0] (.n 93304 .z .z) .z .z) .z) (.n 568 [1, 1, 0, 1, 1, 1, 1, 0, 1, 0] (.n 216046 .z .z) (.n 567 [0, 1, 0, 1, 1, 1, 1, 0, 1, 0] (.n 648139 .z .z) .z .z) .z)) (.n 576 [0, 0, 0, 0, 0, 0, 0, 1, 1, 0] (.n 377371 .z .z) (.n 574 [1, 1, 1, 1, 1, 1, 1, 0, 1, 0] (.n 125626 .z .z) (.n 573 [0, 1, 1, 1, 1, 1, 1, 0, 1, 0] (.n 376879 .z .z) .z .z) .z) (.n 581 [2, 1, 0, 0, 0, 0, 0, 1, 1, 0] (.n 923063 (.n 461531 .z .z) .z) (.n 579 [0, 1, 0, 0, 0, 0, 0, 1, 1, 0] (.n 34306 .z .z) .z .z) .z)))) (.n 612 [0, 0, 0, 1, 1, 0, 0, 1, 1, 0] (.n 643846 .z .z) (.n 599 [2, 1, 1, 1, 0, 0, 0, 1, 1, 0] (.n 605738 .z .z) (.n 593 [2, 1, 0, 1, 0, 0, 0, 1, 1, 0] (.n 759188 .z .z) (.n 587 [2, 1, 1, 0, 0, 0, 0, 1, 1, 0] (.n 763343 (.n 381671 .z .z) .z) (.n 585 [0, 1, 1, 0, 0, 0, 0, 1, 1, 0] (.n 960616 .z .z) .z .z) (.n 588 [0, 0, 0, 1, 0, 0, 0, 1, 1, 0] (.n 700276 .z .z) .z .z)) (.n 597 [0, 1, 1, 1, 0, 0, 0, 1, 1, 0] (.n 724066 .z .z) (.n 594 [0, 0, 1, 1, 0, 0, 0, 1, 1, 0] (.n 873361 .z .z) .z .z) .z)) (.n 605 [2, 1, 0, 0, 1, 0, 0, 1, 1, 0] (.n 1027373 (.n 513686 .z .z) .z) (.n 603 [0, 1, 0, 0, 1, 0, 0, 1, 1, 0] (.n 973096 .z .z) (.n 600 [0, 0, 0, 0, 1, 0, 0, 1, 1, 0] (.n 67006 .z .z) .z .z) .z) (.n 609 [0, 1, 1, 0, 1, 0, 0, 1, 1, 0] (.n 720646 .z .z) (.n 606 [0, 0, 1, 0, 1, 0, 0, 1, 1, 0] (.n 835741 .z .z) .z .z) .z))) (.n 625 [1, 0, 0, 0, 0, 1, 0, 1, 1, 0] (.n 514948 .z .z) (.n 618 [0, 0, 1, 1, 1, 0, 0, 1, 1, 0] (.n 823201 .z .z) (.n 617 [2, 1, 0, 1, 1, 0, 0, 1, 1, 0] (.n 755366 (.n 328838 .z .z) .z) (.n 615 [0, 1, 0, 1, 1, 0, 0, 1, 1, 0] (.n 595756 .z .z) .z .z) .z) (.n 623 [2, 1, 1, 1, 1, 0, 0, 1, 1, 0] (.n 736553 (.n 368276 .z .z) .z) (.n 621 [0, 1, 1, 1, 1, 0, 0, 1, 1, 0] (.n 719506 .z .z) .z .z) .z)) (.n 634 [1, 1, 1, 0, 0, 1, 0, 1, 1, 0] (.n 1176193 .z .z) (.n 631 [1, 0, 1, 0, 0, 1, 0, 1, 1, 0] (.n 1119178 .z .z) (.n 629 [2, 1, 0, 0, 0, 1, 0, 1, 1, 0] (.n 335189 (.n 167594 (.n 158864 .z .z) .z) (.n 674744 (.n 670379 .z .z) .z)) .z .z) .z) (.n 640 [1, 1, 0, 1, 0, 1, 0, 1, 1, 0] (.n 176773 .z .z) (.n 635 [2, 1, 1, 0, 0, 1, 0, 1, 1, 0] (.n 787454 (.n 566294 (.n 393014 .z .z) (.n 786029 .z .z)) (.n 1083284 (.n 984674 .z .z) (.n 1132589 .z .z))) .z .z) .z))))) (.n 701 [2, 1, 0, 0, 1, 0, 1, 1, 1, 0] (.n 1003433 (.n 501716 .z .z) .z) (.n 671 [2, 1, 1, 1, 1, 1, 0, 1, 1, 0] (.n 892334 .z .z) (.n 659 [2, 1, 1, 0, 1, 1, 0, 1, 1, 0] (.n 654074 (.n 126254 .z .z) (.n 917984 .z .z)) (.n 649 [1, 0, 0, 0, 1, 1, 0, 1, 1, 0] (.n 988333 .z .z) (.n 646 [1, 1, 1, 1, 0, 1, 0, 1, 1, 0] (.n 575413 .z .z) (.n 643 [1, 0, 1, 1, 0, 1, 0, 1, 1, 0] (.n 420073 .z .z) .z .z) (.n 647 [2, 1, 1, 1, 0, 1, 0, 1, 1, 0] (.n 686849 (.n 343424 (.n 191804 .z .z) .z) (.n 762659 .z .z)) .z .z)) (.n 655 [1, 0, 1, 0, 1, 1, 0, 1, 1, 0] (.n 620713 .z .z) (.n 653 [2, 1, 0, 0, 1, 1, 0, 1, 1, 0] (.n 802904 (.n 423914 .z .z) (.n 992399 .z .z)) .z .z) .z)) (.n 665 [2, 1, 0, 1, 1, 1, 0, 1, 1, 0] (.n 1126379 (.n 1070864 .z .z) .z) (.n 664 [1, 1, 0, 1, 1, 1, 0, 1, 1, 0] (.n 848803 .z .z) (.n 661 [1, 0, 0, 1, 1, 1, 0, 1, 1, 0] (.n 1063573 .z .z) .z .z) .z) (.n 670 [1, 1, 1, 1, 1, 1, 0, 1, 1, 0] (.n 313213 .z .z) (.n 667 [1, 0, 1, 1, 1, 1, 0, 1, 1, 0] (.n 1081558 .z .z) .z .z) .z))) (.n 684 [0, 0, 0, 1, 0, 0, 1, 1, 1, 0] (.n 248836 .z .z) (.n 677 [2, 1, 0, 0, 0, 0, 1, 1, 1, 0] (.n 683093 (.n 341546 .z .z) .z) (.n 675 [0, 1, 0, 0, 0, 0, 1, 1, 1, 0] (.n 238366 .z .z) (.n 672 [0, 0, 0, 0, 0, 0, 1, 1, 1, 0] (.n 258241 .z .z) .z .z) .z) (.n 683 [2, 1, 1, 0, 0, 0, 1, 1, 1, 0] (.n 788366 (.n 394838 .z .z) .z) (.n 681 [0, 1, 1, 0, 0, 0, 1, 1, 1, 0] (.n 7861 .z .z) .z .z) .z)) (.n 690 [0, 0, 1, 1, 0, 0, 1, 1, 1, 0] (.n 472081 .z .z) (.n 689 [2, 1, 0, 1, 0, 0, 1, 1, 1, 0] (.n 968261 (.n 754628 .z .z) .z) (.n 687 [0, 1, 0, 1, 0, 0, 1, 1, 1, 0] (.n 882181 .z .z) .z .z) .z) (.n 695 [2, 1, 1, 1, 0, 0, 1, 1, 1, 0] (.n 772406 (.n 362918 .z .z) .z) (.n 693 [0, 1, 1, 1, 0, 0, 1, 1, 1, 0] (.n 902476 .z .z) .z .z) .z)))) (.n 731 [2, 1, 1, 0, 0, 1, 1, 1, 1, 0] (.n 450299 (.n 225149 .z .z) .z) (.n 717 [0, 1, 1, 1, 1, 0, 1, 1, 1, 0] (.n 333046 .z .z) (.n 711 [0, 1, 0, 1, 1, 0, 1, 1, 1, 0] (.n 322156 .z .z) (.n 707 [2, 1, 1, 0, 1, 0, 1, 1, 1, 0] (.n 906413 .z .z) (.n 702 [0, 0, 1, 0, 1, 0, 1, 1, 1, 0] (.n 1092811 .z .z) .z .z) (.n 708 [0, 0, 0, 1, 1, 0, 1, 1, 1, 0] (.n 1179931 .z .z) .z .z)) (.n 714 [0, 0, 1, 1, 1, 0, 1, 1, 1, 0] (.n 117826 .z .z) (.n 713 [2, 1, 0, 1, 1, 0, 1, 1, 1, 0] (.n 1134131 (.n 1086368 .z .z) .z) .z .z) .z)) (.n 724 [1, 1, 0, 0, 0, 1, 1, 1, 1, 0] (.n 391093 .z .z) (.n 721 [1, 0, 0, 0, 0, 1, 1, 1, 1, 0] (.n 756343 .z .z) (.n 719 [2, 1, 1, 1, 1, 0, 1, 1, 1, 0] (.n 740771 (.n 299648 .z .z) .z) .z .z) .z) (.n 730 [1, 1, 1, 0, 0, 1, 1, 1, 1, 0] (.n 169003 .z .z) (.n 727 [1, 0, 1, 0, 0, 1, 1, 1, 1, 0] (.n 677143 .z .z) .z .z) .z))) (.n 751 [1, 0, 1, 0, 1, 1, 1, 1, 1, 0] (.n 37603 .z .z) (.n 743 [2, 1, 1, 1, 0, 1, 1, 1, 1, 0] (.n 1017734 (.n 853574 .z .z) (.n 1099814 .z .z)) (.n 737 [2, 1, 0, 1, 0, 1, 1, 1, 1, 0] (.n 621074 (.n 60254 .z .z) (.n 901484 .z .z)) (.n 733 [1, 0, 0, 1, 0, 1, 1, 1, 1, 0] (.n 806503 .z .z) .z .z) .z) (.n 748 [1, 1, 0, 0, 1, 1, 1, 1, 1, 0] (.n 701743 .z .z) (.n 745 [1, 0, 0, 0, 1, 1, 1, 1, 1, 0] (.n 627808 .z .z) .z .z) .z)) (.n 760 [1, 1, 0, 1, 1, 1, 1, 1, 1, 0] (.n 481438 .z .z) (.n 755 [2, 1, 1, 0, 1, 1, 1, 1, 1, 0] (.n 376199 (.n 188099 (.n 94049 (.n 47024 .z .z) .z) (.n 322904 .z .z)) (.n 645809 (.n 614459 .z .z) (.n 752399 .z .z))) (.n 754 [1, 1, 1, 0, 1, 1, 1, 1, 1, 0] (.n 755533 .z .z) .z .z) .z) (.n 768 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1] (.n 487723 .z .z) (.n 763 [1, 0, 1, 1, 1, 1, 1, 1, 1, 0] (.n 115978 .z .z) .z .z) .z))))))

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 847 [1, 0, 1, 0, 1, 1, 0, 0, 0, 1] (.n 961801 .z .z) (.n 808 [1, 1, 0, 1, 1, 0, 0, 0, 0, 1] (.n 498709 .z .z) (.n 789 [0, 1, 1, 1, 0, 0, 0, 0, 0, 1] (.n 198013 .z .z) (.n 780 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1] (.n 11203 .z .z) (.n 777 [0, 1, 1, 0, 0, 0, 0, 0, 0, 1] (.n 785683 .z .z) (.n 773 [2, 1, 0, 0, 0, 0, 0, 0, 0, 1] (.n 398891 .z .z) (.n 772 [1, 1, 0, 0, 0, 0, 0, 0, 0, 1] (.n 14779 .z .z) .z .z) (.n 774 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1] (.n 369253 .z .z) .z .z)) (.n 779 [2, 1, 1, 0, 0, 0, 0, 0, 0, 1] (.n 743906 .z .z) (.n 778 [1, 1, 1, 0, 0, 0, 0, 0, 0, 1] (.n 1049824 .z .z) .z .z) .z)) (.n 784 [1, 1, 0, 1, 0, 0, 0, 0, 0, 1] (.n 573379 .z .z) (.n 783 [0, 1, 0, 1, 0, 0, 0, 0, 0, 1] (.n 538243 .z .z) (.n 781 [1, 0, 0, 1, 0, 0, 0, 0, 0, 1] (.n 397699 .z .z) .z .z) .z) (.n 787 [1, 0, 1, 1, 0, 0, 0, 0, 0, 1] (.n 726049 .z .z) (.n 786 [0, 0, 1, 1, 0, 0, 0, 0, 0, 1] (.n 996253 .z .z) .z .z) .z))) (.n 798 [0, 0, 1, 0, 1, 0, 0, 0, 0, 1] (.n 535408 .z .z) (.n 795 [0, 1, 0, 0, 1, 0, 0, 0, 0, 1] (.n 961183 .z .z) (.n 792 [0, 0, 0, 0, 1, 0, 0, 0, 0, 1] (.n 1117858 .z .z) (.n 791 [2, 1, 1, 1, 0, 0, 0, 0, 0, 1] (.n 22001 .z .z) .z .z) .z) (.n 797 [2, 1, 0, 0, 1, 0, 0, 0, 0, 1] (.n 763406 .z .z) (.n 796 [1, 1, 0, 0, 1, 0, 0, 0, 0, 1] (.n 1108324 .z .z) .z .z) .z)) (.n 803 [2, 1, 1, 0, 1, 0, 0, 0, 0, 1] (.n 948536 .z .z) (.n 801 [0, 1, 1, 0, 1, 0, 0, 0, 0, 1] (.n 263563 .z .z) (.n 799 [1, 0, 1, 0, 1, 0, 0, 0, 0, 1] (.n 572434 .z .z) .z .z) .z) (.n 807 [0, 1, 0, 1, 1, 0, 0, 0, 0, 1] (.n 314233 .z .z) (.n 805 [1, 0, 0, 1, 1, 0, 0, 0, 0, 1] (.n 758224 .z .z) .z .z) .z)))) (.n 828 [0, 0, 0, 1, 0, 1, 0, 0, 0, 1] (.n 75784 .z .z) (.n 816 [0, 0, 0, 0, 0, 1, 0, 0, 0, 1] (.n 724729 .z .z) (.n 813 [0, 1, 1, 1, 1, 0, 0, 0, 0, 1] (.n 679378 .z .z) (.n 810 [0, 0, 1, 1, 1, 0, 0, 0, 0, 1] (.n 381793 .z .z) (.n 809 [2, 1, 0, 1, 1, 0, 0, 0, 0, 1] (.n 560201 .z .z) .z .z) (.n 811 [1, 0, 1, 1, 1, 0, 0, 0, 0, 1] (.n 127264 .z .z) .z .z)) (.n 815 [2, 1, 1, 1, 1, 0, 0, 0, 0, 1] (.n 469451 .z .z) (.n 814 [1, 1, 1, 1, 1, 0, 0, 0, 0, 1] (.n 226459 .z .z) .z .z) .z)) (.n 822 [0, 0, 1, 0, 0, 1, 0, 0, 0, 1] (.n 816304 .z .z) (.n 820 [1, 1, 0, 0, 0, 1, 0, 0, 0, 1] (.n 344296 .z .z) (.n 817 [1, 0, 0, 0, 0, 1, 0, 0, 0, 1] (.n 241576 .z .z) .z .z) .z) (.n 826 [1, 1, 1, 0, 0, 1, 0, 0, 0, 1] (.n 454516 .z .z) (.n 823 [1, 0, 1, 0, 0, 1, 0, 0, 0, 1] (.n 272101 .z .z) .z .z) .z))) (.n 837 [0, 1, 1, 1, 0, 1, 0, 0, 0, 1] (.n 451549 .z .z) (.n 832 [1, 1, 0, 1, 0, 1, 0, 0, 0, 1] (.n 969301 .z .z) (.n 831 [0, 1, 0, 1, 0, 1, 0, 0, 0, 1] (.n 544114 .z .z) (.n 829 [1, 0, 0, 1, 0, 1, 0, 0, 0, 1] (.n 25261 .z .z) .z .z) .z) (.n 835 [1, 0, 1, 1, 0, 1, 0, 0, 0, 1] (.n 867751 .z .z) (.n 834 [0, 0, 1, 1, 0, 1, 0, 0, 0, 1] (.n 239464 .z .z) .z .z) .z)) (.n 841 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1] (.n 426541 .z .z) (.n 840 [0, 0, 0, 0, 1, 1, 0, 0, 0, 1] (.n 97729 .z .z) (.n 838 [1, 1, 1, 1, 0, 1, 0, 0, 0, 1] (.n 938446 .z .z) .z .z) .z) (.n 846 [0, 0, 1, 0, 1, 1, 0, 0, 0, 1] (.n 521614 .z .z) (.n 843 [0, 1, 0, 0, 1, 1, 0, 0, 0, 1] (.n 223774 .z .z) .z .z) .z))))) (.n 883 [1, 0, 1, 1, 0, 0, 1, 0, 0, 1] (.n 663349 .z .z) (.n 868 [1, 1, 0, 0, 0, 0, 1, 0, 0, 1] (.n 812209 .z .z) (.n 859 [1, 0, 1, 1, 1, 1, 0, 0, 0, 1] (.n 993151 .z .z) (.n 855 [0, 1, 0, 1, 1, 1, 0, 0, 0, 1] (.n 904924 .z .z) (.n 852 [0, 0, 0, 1, 1, 1, 0, 0, 0, 1] (.n 499009 .z .z) (.n 849 [0, 1, 1, 0, 1, 1, 0, 0, 0, 1] (.n 1121869 .z .z) .z .z) (.n 853 [1, 0, 0, 1, 1, 1, 0, 0, 0, 1] (.n 166336 .z .z) .z .z)) (.n 858 [0, 0, 1, 1, 1, 1, 0, 0, 0, 1] (.n 615664 .z .z) (.n 856 [1, 1, 0, 1, 1, 1, 0, 0, 0, 1] (.n 1089571 .z .z) .z .z) .z)) (.n 864 [0, 0, 0, 0, 0, 0, 1, 0, 0, 1] (.n 801223 .z .z) (.n 862 [1, 1, 1, 1, 1, 1, 0, 0, 0, 1] (.n 842401 .z .z) (.n 861 [0, 1, 1, 1, 1, 1, 0, 0, 0, 1] (.n 163414 .z .z) .z .z) .z) (.n 867 [0, 1, 0, 0, 0, 0, 1, 0, 0, 1] (.n 72838 .z .z) (.n 865 [1, 0, 0, 0, 0, 0, 1, 0, 0, 1] (.n 661039 .z .z) .z .z) .z))) (.n 875 [2, 1, 1, 0, 0, 0, 1, 0, 0, 1] (.n 124601 .z .z) (.n 871 [1, 0, 1, 0, 0, 0, 1, 0, 0, 1] (.n 566164 .z .z) (.n 870 [0, 0, 1, 0, 0, 0, 1, 0, 0, 1] (.n 516598 .z .z) (.n 869 [2, 1, 0, 0, 0, 0, 1, 0, 0, 1] (.n 1058666 .z .z) .z .z) .z) (.n 874 [1, 1, 1, 0, 0, 0, 1, 0, 0, 1] (.n 373804 .z .z) (.n 873 [0, 1, 1, 0, 0, 0, 1, 0, 0, 1] (.n 1121413 .z .z) .z .z) .z)) (.n 880 [1, 1, 0, 1, 0, 0, 1, 0, 0, 1] (.n 835579 .z .z) (.n 877 [1, 0, 0, 1, 0, 0, 1, 0, 0, 1] (.n 918109 .z .z) (.n 876 [0, 0, 0, 1, 0, 0, 1, 0, 0, 1] (.n 390538 .z .z) .z .z) .z) (.n 882 [0, 0, 1, 1, 0, 0, 1, 0, 0, 1] (.n 808153 .z .z) (.n 881 [2, 1, 0, 1, 0, 0, 1, 0, 0, 1] (.n 672491 .z .z) .z .z) .z)))) (.n 903 [0, 1, 0, 1, 1, 0, 1, 0, 0, 1] (.n 830653 .z .z) (.n 893 [2, 1, 0, 0, 1, 0, 1, 0, 0, 1] (.n 40361 .z .z) (.n 888 [0, 0, 0, 0, 1, 0, 1, 0, 0, 1] (.n 450103 .z .z) (.n 886 [1, 1, 1, 1, 0, 0, 1, 0, 0, 1] (.n 1027309 .z .z) (.n 885 [0, 1, 1, 1, 0, 0, 1, 0, 0, 1] (.n 718138 .z .z) .z .z) (.n 887 [2, 1, 1, 1, 0, 0, 1, 0, 0, 1] (.n 1130366 .z .z) .z .z)) (.n 892 [1, 1, 0, 0, 1, 0, 1, 0, 0, 1] (.n 121084 .z .z) (.n 889 [1, 0, 0, 0, 1, 0, 1, 0, 0, 1] (.n 150034 .z .z) .z .z) .z)) (.n 898 [1, 1, 1, 0, 1, 0, 1, 0, 0, 1] (.n 1096564 .z .z) (.n 895 [1, 0, 1, 0, 1, 0, 1, 0, 0, 1] (.n 243259 .z .z) (.n 894 [0, 0, 1, 0, 1, 0, 1, 0, 0, 1] (.n 729778 .z .z) .z .z) .z) (.n 901 [1, 0, 0, 1, 1, 0, 1, 0, 0, 1] (.n 287974 .z .z) (.n 900 [0, 0, 0, 1, 1, 0, 1, 0, 0, 1] (.n 863923 .z .z) .z .z) .z))) (.n 910 [1, 1, 1, 1, 1, 0, 1, 0, 0, 1] (.n 1119649 .z .z) (.n 906 [0, 0, 1, 1, 1, 0, 1, 0, 0, 1] (.n 309688 .z .z) (.n 905 [2, 1, 0, 1, 1, 0, 1, 0, 0, 1] (.n 223616 .z .z) (.n 904 [1, 1, 0, 1, 1, 0, 1, 0, 0, 1] (.n 670849 .z .z) .z .z) .z) (.n 909 [0, 1, 1, 1, 1, 0, 1, 0, 0, 1] (.n 995158 .z .z) (.n 907 [1, 0, 1, 1, 1, 0, 1, 0, 0, 1] (.n 497194 .z .z) .z .z) .z)) (.n 913 [1, 0, 0, 0, 0, 1, 1, 0, 0, 1] (.n 539401 .z .z) (.n 912 [0, 0, 0, 0, 0, 1, 1, 0, 0, 1] (.n 436309 .z .z) (.n 911 [2, 1, 1, 1, 1, 0, 1, 0, 0, 1] (.n 1161146 .z .z) .z .z) .z) (.n 918 [0, 0, 1, 0, 0, 1, 1, 0, 0, 1] (.n 822574 .z .z) (.n 915 [0, 1, 0, 0, 0, 1, 1, 0, 0, 1] (.n 39664 .z .z) .z .z) .z))))))

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 1027 [1, 0, 1, 1, 0, 1, 0, 1, 0, 1] (.n 225703 .z .z) (.n 972 [0, 0, 0, 1, 0, 0, 0, 1, 0, 1] (.n 1092151 .z .z) (.n 943 [1, 0, 1, 0, 1, 1, 1, 0, 0, 1] (.n 319126 .z .z) (.n 933 [0, 1, 1, 1, 0, 1, 1, 0, 0, 1] (.n 940039 .z .z) (.n 925 [1, 0, 0, 1, 0, 1, 1, 0, 0, 1] (.n 1153861 .z .z) (.n 922 [1, 1, 1, 0, 0, 1, 1, 0, 0, 1] (.n 848671 .z .z) (.n 921 [0, 1, 1, 0, 0, 1, 1, 0, 0, 1] (.n 182224 .z .z) .z .z) (.n 924 [0, 0, 0, 1, 0, 1, 1, 0, 0, 1] (.n 1097794 .z .z) .z .z)) (.n 931 [1, 0, 1, 1, 0, 1, 1, 0, 0, 1] (.n 689056 .z .z) (.n 927 [0, 1, 0, 1, 0, 1, 1, 0, 0, 1] (.n 314689 .z .z) .z .z) .z)) (.n 939 [0, 1, 0, 0, 1, 1, 1, 0, 0, 1] (.n 1087609 .z .z) (.n 937 [1, 0, 0, 0, 1, 1, 1, 0, 0, 1] (.n 442216 .z .z) (.n 936 [0, 0, 0, 0, 1, 1, 1, 0, 0, 1] (.n 144754 .z .z) .z .z) .z) (.n 942 [0, 0, 1, 0, 1, 1, 1, 0, 0, 1] (.n 957379 .z .z) (.n 940 [1, 1, 0, 0, 1, 1, 1, 0, 0, 1] (.n 362536 .z .z) .z .z) .z))) (.n 955 [1, 0, 1, 1, 1, 1, 1, 0, 0, 1] (.n 983746 .z .z) (.n 951 [0, 1, 0, 1, 1, 1, 1, 0, 0, 1] (.n 163354 .z .z) (.n 946 [1, 1, 1, 0, 1, 1, 1, 0, 0, 1] (.n 243901 .z .z) (.n 945 [0, 1, 1, 0, 1, 1, 1, 0, 0, 1] (.n 731704 .z .z) .z .z) .z) (.n 954 [0, 0, 1, 1, 1, 1, 1, 0, 0, 1] (.n 587449 .z .z) (.n 952 [1, 1, 0, 1, 1, 1, 1, 0, 0, 1] (.n 54451 .z .z) .z .z) .z)) (.n 963 [0, 1, 0, 0, 0, 0, 0, 1, 0, 1] (.n 176521 .z .z) (.n 960 [0, 0, 0, 0, 0, 0, 0, 1, 0, 1] (.n 759841 .z .z) (.n 958 [1, 1, 1, 1, 1, 1, 1, 0, 0, 1] (.n 89431 .z .z) .z .z) .z) (.n 969 [0, 1, 1, 0, 0, 0, 0, 1, 0, 1] (.n 1146721 .z .z) (.n 966 [0, 0, 1, 0, 0, 0, 0, 1, 0, 1] (.n 794986 .z .z) .z .z) .z)))) (.n 1002 [0, 0, 1, 1, 1, 0, 0, 1, 0, 1] (.n 475216 .z .z) (.n 987 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1] (.n 1133266 .z .z) (.n 981 [0, 1, 1, 1, 0, 0, 0, 1, 0, 1] (.n 660226 .z .z) (.n 977 [2, 1, 0, 1, 0, 0, 0, 1, 0, 1] (.n 643763 (.n 321881 .z .z) .z) (.n 975 [0, 1, 0, 1, 0, 0, 0, 1, 0, 1] (.n 1066291 .z .z) .z .z) (.n 978 [0, 0, 1, 1, 0, 0, 0, 1, 0, 1] (.n 171121 .z .z) .z .z)) (.n 984 [0, 0, 0, 0, 1, 0, 0, 1, 0, 1] (.n 646981 .z .z) (.n 983 [2, 1, 1, 1, 0, 0, 0, 1, 0, 1] (.n 627626 (.n 73358 .z .z) .z) .z .z) .z)) (.n 996 [0, 0, 0, 1, 1, 0, 0, 1, 0, 1] (.n 104626 .z .z) (.n 995 [2, 1, 1, 0, 1, 0, 0, 1, 0, 1] (.n 568118 .z .z) (.n 993 [0, 1, 1, 0, 1, 0, 0, 1, 0, 1] (.n 385486 .z .z) .z .z) .z) (.n 1001 [2, 1, 0, 1, 1, 0, 0, 1, 0, 1] (.n 741233 (.n 370616 .z .z) .z) (.n 999 [0, 1, 0, 1, 1, 0, 0, 1, 0, 1] (.n 761626 .z .z) .z .z) .z))) (.n 1015 [1, 0, 1, 0, 0, 1, 0, 1, 0, 1] (.n 50143 .z .z) (.n 1009 [1, 0, 0, 0, 0, 1, 0, 1, 0, 1] (.n 50968 .z .z) (.n 1007 [2, 1, 1, 1, 1, 0, 0, 1, 0, 1] (.n 1127003 (.n 563501 .z .z) .z) (.n 1005 [0, 1, 1, 1, 1, 0, 0, 1, 0, 1] (.n 687871 .z .z) .z .z) .z) (.n 1013 [2, 1, 0, 0, 0, 1, 0, 1, 0, 1] (.n 161939 (.n 80969 .z .z) (.n 323879 .z .z)) (.n 1012 [1, 1, 0, 0, 0, 1, 0, 1, 0, 1] (.n 971638 .z .z) .z .z) .z)) (.n 1021 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1] (.n 248473 .z .z) (.n 1019 [2, 1, 1, 0, 0, 1, 0, 1, 0, 1] (.n 716489 (.n 358244 (.n 251084 .z .z) (.n 502169 .z .z)) (.n 1004339 (.n 770069 .z .z) .z)) (.n 1018 [1, 1, 1, 0, 0, 1, 0, 1, 0, 1] (.n 649228 .z .z) .z .z) .z) (.n 1025 [2, 1, 0, 1, 0, 1, 0, 1, 0, 1] (.n 700274 (.n 437309 (.n 218654 .z .z) .z) (.n 941084 .z .z)) (.n 1024 [1, 1, 0, 1, 0, 1, 0, 1, 0, 1] (.n 130033 .z .z) .z .z) .z))))) (.n 1086 [0, 0, 1, 0, 1, 0, 1, 1, 0, 1] (.n 465811 .z .z) (.n 1054 [1, 1, 1, 1, 1, 1, 0, 1, 0, 1] (.n 267043 .z .z) (.n 1042 [1, 1, 1, 0, 1, 1, 0, 1, 0, 1] (.n 17383 .z .z) (.n 1036 [1, 1, 0, 0, 1, 1, 0, 1, 0, 1] (.n 1026358 .z .z) (.n 1031 [2, 1, 1, 1, 0, 1, 0, 1, 0, 1] (.n 544064 .z .z) (.n 1030 [1, 1, 1, 1, 0, 1, 0, 1, 0, 1] (.n 450298 .z .z) .z .z) (.n 1033 [1, 0, 0, 0, 1, 1, 0, 1, 0, 1] (.n 652888 .z .z) .z .z)) (.n 1039 [1, 0, 1, 0, 1, 1, 0, 1, 0, 1] (.n 191218 .z .z) (.n 1037 [2, 1, 0, 0, 1, 1, 0, 1, 0, 1] (.n 306164 (.n 85529 (.n 42764 .z .z) (.n 171059 .z .z)) (.n 612329 (.n 342119 .z .z) .z)) .z .z) .z)) (.n 1048 [1, 1, 0, 1, 1, 1, 0, 1, 0, 1] (.n 931168 .z .z) (.n 1045 [1, 0, 0, 1, 1, 1, 0, 1, 0, 1] (.n 787693 .z .z) (.n 1043 [2, 1, 1, 0, 1, 1, 0, 1, 0, 1] (.n 793724 (.n 418949 (.n 209474 .z .z) (.n 493904 .z .z)) (.n 987809 (.n 837899 .z .z) .z)) .z .z) .z) (.n 1051 [1, 0, 1, 1, 1, 1, 0, 1, 0, 1] (.n 573688 .z .z) (.n 1049 [2, 1, 0, 1, 1, 1, 0, 1, 0, 1] (.n 704354 .z .z) .z .z) .z))) (.n 1068 [0, 0, 0, 1, 0, 0, 1, 1, 0, 1] (.n 283321 .z .z) (.n 1061 [2, 1, 0, 0, 0, 0, 1, 1, 0, 1] (.n 440273 (.n 220136 .z .z) .z) (.n 1059 [0, 1, 0, 0, 0, 0, 1, 1, 0, 1] (.n 416776 .z .z) (.n 1055 [2, 1, 1, 1, 1, 1, 0, 1, 0, 1] (.n 1029419 (.n 876944 .z .z) .z) .z .z) .z) (.n 1067 [2, 1, 1, 0, 0, 0, 1, 1, 0, 1] (.n 465518 .z .z) (.n 1062 [0, 0, 1, 0, 0, 0, 1, 1, 0, 1] (.n 1174321 .z .z) .z .z) .z)) (.n 1079 [2, 1, 1, 1, 0, 0, 1, 1, 0, 1] (.n 659033 .z .z) (.n 1077 [0, 1, 1, 1, 0, 0, 1, 1, 0, 1] (.n 21826 .z .z) (.n 1071 [0, 1, 0, 1, 0, 0, 1, 1, 0, 1] (.n 133201 .z .z) .z .z) .z) (.n 1085 [2, 1, 0, 0, 1, 0, 1, 1, 0, 1] (.n 566528 .z .z) (.n 1080 [0, 0, 0, 0, 1, 0, 1, 1, 0, 1] (.n 537256 .z .z) .z .z) .z)))) (.n 1114 [1, 1, 1, 0, 0, 1, 1, 1, 0, 1] (.n 107158 .z .z) (.n 1101 [0, 1, 1, 1, 1, 0, 1, 1, 0, 1] (.n 371521 .z .z) (.n 1095 [0, 1, 0, 1, 1, 0, 1, 1, 0, 1] (.n 56536 .z .z) (.n 1091 [2, 1, 1, 0, 1, 0, 1, 1, 0, 1] (.n 1082771 (.n 983648 .z .z) .z) (.n 1089 [0, 1, 1, 0, 1, 0, 1, 1, 0, 1] (.n 579571 .z .z) .z .z) (.n 1092 [0, 0, 0, 1, 1, 0, 1, 1, 0, 1] (.n 621901 .z .z) .z .z)) (.n 1098 [0, 0, 1, 1, 1, 0, 1, 1, 0, 1] (.n 541051 .z .z) (.n 1097 [2, 1, 0, 1, 1, 0, 1, 1, 0, 1] (.n 137603 (.n 68801 .z .z) .z) .z .z) .z)) (.n 1108 [1, 1, 0, 0, 0, 1, 1, 1, 0, 1] (.n 12613 .z .z) (.n 1105 [1, 0, 0, 0, 0, 1, 1, 1, 0, 1] (.n 138748 .z .z) (.n 1103 [2, 1, 1, 1, 1, 0, 1, 1, 0, 1] (.n 303923 (.n 151961 .z .z) .z) .z .z) .z) (.n 1111 [1, 0, 1, 0, 0, 1, 1, 1, 0, 1] (.n 1178743 .z .z) (.n 1109 [2, 1, 0, 0, 0, 1, 1, 1, 0, 1] (.n 1084454 (.n 987014 (.n 792134 .z .z) .z) (.n 1157534 (.n 1133174 .z .z) .z)) .z .z) .z))) (.n 1129 [1, 0, 0, 0, 1, 1, 1, 1, 0, 1] (.n 844123 .z .z) (.n 1121 [2, 1, 0, 1, 0, 1, 1, 1, 0, 1] (.n 534719 (.n 267359 .z .z) (.n 1069439 .z .z)) (.n 1120 [1, 1, 0, 1, 0, 1, 1, 1, 0, 1] (.n 844528 .z .z) (.n 1115 [2, 1, 1, 0, 0, 1, 1, 1, 0, 1] (.n 796859 (.n 411824 (.n 398429 (.n 199214 .z .z) .z) (.n 690554 .z .z)) (.n 936224 (.n 823649 .z .z) (.n 1059059 .z .z))) .z .z) .z) (.n 1127 [2, 1, 1, 1, 0, 1, 1, 1, 0, 1] (.n 520979 (.n 260489 (.n 130244 .z .z) (.n 328034 .z .z)) (.n 754964 (.n 656069 .z .z) .z)) (.n 1123 [1, 0, 1, 1, 0, 1, 1, 1, 0, 1] (.n 645793 .z .z) .z .z) .z)) (.n 1141 [1, 0, 0, 1, 1, 1, 1, 1, 0, 1] (.n 392683 .z .z) (.n 1139 [2, 1, 1, 0, 1, 1, 1, 1, 0, 1] (.n 779474 (.n 377054 .z .z) (.n 980684 .z .z)) (.n 1133 [2, 1, 0, 0, 1, 1, 1, 1, 0, 1] (.n 706064 .z .z) .z .z) .z) (.n 1147 [1, 0, 1, 1, 1, 1, 1, 1, 0, 1] (.n 222568 .z .z) (.n 1145 [2, 1, 0, 1, 1, 1, 1, 1, 0, 1] (.n 584939 (.n 292469 .z .z) .z) .z .z) .z))))))

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 1228 [1, 1, 0, 0, 1, 1, 0, 0, 1, 1] (.n 1060786 .z .z) (.n 1183 [1, 0, 1, 0, 1, 0, 0, 0, 1, 1] (.n 867124 .z .z) (.n 1168 [1, 1, 0, 1, 0, 0, 0, 0, 1, 1] (.n 379579 .z .z) (.n 1159 [1, 0, 1, 0, 0, 0, 0, 0, 1, 1] (.n 600649 .z .z) (.n 1156 [1, 1, 0, 0, 0, 0, 0, 0, 1, 1] (.n 453109 .z .z) (.n 1153 [1, 0, 0, 0, 0, 0, 0, 0, 1, 1] (.n 256624 .z .z) (.n 1151 [2, 1, 1, 1, 1, 1, 1, 1, 0, 1] (.n 952469 (.n 723044 .z .z) .z) .z .z) (.n 1155 [0, 1, 0, 0, 0, 0, 0, 0, 1, 1] (.n 177433 .z .z) .z .z)) (.n 1158 [0, 0, 1, 0, 0, 0, 0, 0, 1, 1] (.n 620053 .z .z) (.n 1157 [2, 1, 0, 0, 0, 0, 0, 0, 1, 1] (.n 938966 .z .z) .z .z) .z)) (.n 1164 [0, 0, 0, 1, 0, 0, 0, 0, 1, 1] (.n 707173 .z .z) (.n 1163 [2, 1, 1, 0, 0, 0, 0, 0, 1, 1] (.n 841946 .z .z) (.n 1162 [1, 1, 1, 0, 0, 0, 0, 0, 1, 1] (.n 162049 .z .z) .z .z) .z) (.n 1167 [0, 1, 0, 1, 0, 0, 0, 0, 1, 1] (.n 1138738 .z .z) (.n 1165 [1, 0, 0, 1, 0, 0, 0, 0, 1, 1] (.n 629689 .z .z) .z .z) .z))) (.n 1175 [2, 1, 1, 1, 0, 0, 0, 0, 1, 1] (.n 127736 .z .z) (.n 1171 [1, 0, 1, 1, 0, 0, 0, 0, 1, 1] (.n 669619 .z .z) (.n 1170 [0, 0, 1, 1, 0, 0, 0, 0, 1, 1] (.n 826963 .z .z) (.n 1169 [2, 1, 0, 1, 0, 0, 0, 0, 1, 1] (.n 914456 .z .z) .z .z) .z) (.n 1174 [1, 1, 1, 1, 0, 0, 0, 0, 1, 1] (.n 383209 .z .z) (.n 1173 [0, 1, 1, 1, 0, 0, 0, 0, 1, 1] (.n 1149628 .z .z) .z .z) .z)) (.n 1180 [1, 1, 0, 0, 1, 0, 0, 0, 1, 1] (.n 90874 .z .z) (.n 1177 [1, 0, 0, 0, 1, 0, 0, 0, 1, 1] (.n 999619 .z .z) (.n 1176 [0, 0, 0, 0, 1, 0, 0, 0, 1, 1] (.n 635068 .z .z) .z .z) .z) (.n 1182 [0, 0, 1, 0, 1, 0, 0, 0, 1, 1] (.n 237583 .z .z) (.n 1181 [2, 1, 0, 0, 1, 0, 0, 0, 1, 1] (.n 424256 .z .z) .z .z) .z)))) (.n 1203 [0, 1, 0, 0, 0, 1, 0, 0, 1, 1] (.n 944824 .z .z) (.n 1193 [2, 1, 0, 1, 1, 0, 0, 0, 1, 1] (.n 654821 .z .z) (.n 1188 [0, 0, 0, 1, 1, 0, 0, 0, 1, 1] (.n 1004998 .z .z) (.n 1186 [1, 1, 1, 0, 1, 0, 0, 0, 1, 1] (.n 78829 .z .z) (.n 1185 [0, 1, 1, 0, 1, 0, 0, 0, 1, 1] (.n 236488 .z .z) .z .z) (.n 1187 [2, 1, 1, 0, 1, 0, 0, 0, 1, 1] (.n 26276 .z .z) .z .z)) (.n 1192 [1, 1, 0, 1, 1, 0, 0, 0, 1, 1] (.n 782569 .z .z) (.n 1189 [1, 0, 0, 1, 1, 0, 0, 0, 1, 1] (.n 334999 .z .z) .z .z) .z)) (.n 1199 [2, 1, 1, 1, 1, 0, 0, 0, 1, 1] (.n 780386 .z .z) (.n 1198 [1, 1, 1, 1, 1, 0, 0, 0, 1, 1] (.n 1159264 .z .z) (.n 1194 [0, 0, 1, 1, 1, 0, 0, 0, 1, 1] (.n 435088 .z .z) .z .z) .z) (.n 1201 [1, 0, 0, 0, 0, 1, 0, 0, 1, 1] (.n 1100566 .z .z) (.n 1200 [0, 0, 0, 0, 0, 1, 0, 0, 1, 1] (.n 937909 .z .z) .z .z) .z))) (.n 1218 [0, 0, 1, 1, 0, 1, 0, 0, 1, 1] (.n 584314 .z .z) (.n 1212 [0, 0, 0, 1, 0, 1, 0, 0, 1, 1] (.n 759214 .z .z) (.n 1209 [0, 1, 1, 0, 0, 1, 0, 0, 1, 1] (.n 1106194 .z .z) (.n 1207 [1, 0, 1, 0, 0, 1, 0, 0, 1, 1] (.n 510361 .z .z) .z .z) .z) (.n 1216 [1, 1, 0, 1, 0, 1, 0, 0, 1, 1] (.n 631861 .z .z) (.n 1215 [0, 1, 0, 1, 0, 1, 0, 0, 1, 1] (.n 713689 .z .z) .z .z) .z)) (.n 1224 [0, 0, 0, 0, 1, 1, 0, 0, 1, 1] (.n 730999 .z .z) (.n 1221 [0, 1, 1, 1, 0, 1, 0, 0, 1, 1] (.n 912679 .z .z) (.n 1219 [1, 0, 1, 1, 0, 1, 0, 0, 1, 1] (.n 588736 .z .z) .z .z) .z) (.n 1227 [0, 1, 0, 0, 1, 1, 0, 0, 1, 1] (.n 818569 .z .z) (.n 1225 [1, 0, 0, 0, 1, 1, 0, 0, 1, 1] (.n 1031596 .z .z) .z .z) .z))))) (.n 1270 [1, 1, 1, 1, 0, 0, 1, 0, 1, 1] (.n 897064 .z .z) (.n 1253 [2, 1, 0, 0, 0, 0, 1, 0, 1, 1] (.n 689306 .z .z) (.n 1242 [0, 0, 1, 1, 1, 1, 0, 0, 1, 1] (.n 944839 .z .z) (.n 1236 [0, 0, 0, 1, 1, 1, 0, 0, 1, 1] (.n 721594 .z .z) (.n 1233 [0, 1, 1, 0, 1, 1, 0, 0, 1, 1] (.n 588064 .z .z) (.n 1231 [1, 0, 1, 0, 1, 1, 0, 0, 1, 1] (.n 974341 .z .z) .z .z) (.n 1234 [1, 1, 1, 0, 1, 1, 0, 0, 1, 1] (.n 196021 .z .z) .z .z)) (.n 1239 [0, 1, 0, 1, 1, 1, 0, 0, 1, 1] (.n 65599 .z .z) (.n 1237 [1, 0, 0, 1, 1, 1, 0, 0, 1, 1] (.n 1028461 .z .z) .z .z) .z)) (.n 1246 [1, 1, 1, 1, 1, 1, 0, 0, 1, 1] (.n 422596 .z .z) (.n 1245 [0, 1, 1, 1, 1, 1, 0, 0, 1, 1] (.n 85894 .z .z) (.n 1243 [1, 0, 1, 1, 1, 1, 0, 0, 1, 1] (.n 1102876 .z .z) .z .z) .z) (.n 1252 [1, 1, 0, 0, 0, 0, 1, 0, 1, 1] (.n 886024 .z .z) (.n 1248 [0, 0, 0, 0, 0, 0, 1, 0, 1, 1] (.n 873328 .z .z) .z .z) .z))) (.n 1263 [0, 1, 0, 1, 0, 0, 1, 0, 1, 1] (.n 818113 .z .z) (.n 1259 [2, 1, 1, 0, 0, 0, 1, 0, 1, 1] (.n 548396 .z .z) (.n 1255 [1, 0, 1, 0, 0, 0, 1, 0, 1, 1] (.n 368659 .z .z) (.n 1254 [0, 0, 1, 0, 0, 0, 1, 0, 1, 1] (.n 1105978 .z .z) .z .z) .z) (.n 1261 [1, 0, 0, 1, 0, 0, 1, 0, 1, 1] (.n 635959 .z .z) (.n 1260 [0, 0, 0, 1, 0, 0, 1, 0, 1, 1] (.n 725983 .z .z) .z .z) .z)) (.n 1266 [0, 0, 1, 1, 0, 0, 1, 0, 1, 1] (.n 55753 .z .z) (.n 1265 [2, 1, 0, 1, 0, 0, 1, 0, 1, 1] (.n 878831 .z .z) (.n 1264 [1, 1, 0, 1, 0, 0, 1, 0, 1, 1] (.n 272704 .z .z) .z .z) .z) (.n 1269 [0, 1, 1, 1, 0, 0, 1, 0, 1, 1] (.n 327403 .z .z) (.n 1267 [1, 0, 1, 1, 0, 0, 1, 0, 1, 1] (.n 412549 .z .z) .z .z) .z)))) (.n 1288 [1, 1, 0, 1, 1, 0, 1, 0, 1, 1] (.n 70069 .z .z) (.n 1279 [1, 0, 1, 0, 1, 0, 1, 0, 1, 1] (.n 108454 .z .z) (.n 1275 [0, 1, 0, 0, 1, 0, 1, 0, 1, 1] (.n 657658 .z .z) (.n 1272 [0, 0, 0, 0, 1, 0, 1, 0, 1, 1] (.n 142873 .z .z) (.n 1271 [2, 1, 1, 1, 0, 0, 1, 0, 1, 1] (.n 299021 .z .z) .z .z) (.n 1273 [1, 0, 0, 0, 1, 0, 1, 0, 1, 1] (.n 441589 .z .z) .z .z)) (.n 1278 [0, 0, 1, 0, 1, 0, 1, 0, 1, 1] (.n 325363 .z .z) (.n 1277 [2, 1, 0, 0, 1, 0, 1, 0, 1, 1] (.n 1123646 .z .z) .z .z) .z)) (.n 1284 [0, 0, 0, 1, 1, 0, 1, 0, 1, 1] (.n 1130398 .z .z) (.n 1283 [2, 1, 1, 0, 1, 0, 1, 0, 1, 1] (.n 39101 .z .z) (.n 1281 [0, 1, 1, 0, 1, 0, 1, 0, 1, 1] (.n 351913 .z .z) .z .z) .z) (.n 1287 [0, 1, 0, 1, 1, 0, 1, 0, 1, 1] (.n 210208 .z .z) (.n 1285 [1, 0, 0, 1, 1, 0, 1, 0, 1, 1] (.n 770764 .z .z) .z .z) .z))) (.n 1296 [0, 0, 0, 0, 0, 1, 1, 0, 1, 1] (.n 464524 .z .z) (.n 1293 [0, 1, 1, 1, 1, 0, 1, 0, 1, 1] (.n 754048 .z .z) (.n 1291 [1, 0, 1, 1, 1, 0, 1, 0, 1, 1] (.n 795019 .z .z) (.n 1289 [2, 1, 0, 1, 1, 0, 1, 0, 1, 1] (.n 811286 .z .z) .z .z) .z) (.n 1295 [2, 1, 1, 1, 1, 0, 1, 0, 1, 1] (.n 1134356 .z .z) (.n 1294 [1, 1, 1, 1, 1, 0, 1, 0, 1, 1] (.n 1039279 .z .z) .z .z) .z)) (.n 1300 [1, 1, 0, 0, 0, 1, 1, 0, 1, 1] (.n 1124341 .z .z) (.n 1299 [0, 1, 0, 0, 0, 1, 1, 0, 1, 1] (.n 1009234 .z .z) (.n 1297 [1, 0, 0, 0, 0, 1, 1, 0, 1, 1] (.n 548806 .z .z) .z .z) .z) (.n 1303 [1, 0, 1, 0, 0, 1, 1, 0, 1, 1] (.n 676516 .z .z) (.n 1302 [0, 0, 1, 0, 0, 1, 1, 0, 1, 1] (.n 847654 .z .z) .z .z) .z))))))

set_option maxRecDepth 100000 in
private def g7 : Grp :=
  (.n 1408 [1, 1, 0, 1, 0, 1, 0, 1, 1, 1] (.n 783823 .z .z) (.n 1347 [0, 1, 0, 0, 0, 0, 0, 1, 1, 1] (.n 1026676 .z .z) (.n 1324 [1, 1, 0, 0, 1, 1, 1, 0, 1, 1] (.n 153346 .z .z) (.n 1315 [1, 0, 1, 1, 0, 1, 1, 0, 1, 1] (.n 1156171 .z .z) (.n 1311 [0, 1, 0, 1, 0, 1, 1, 0, 1, 1] (.n 363994 .z .z) (.n 1308 [0, 0, 0, 1, 0, 1, 1, 0, 1, 1] (.n 458254 .z .z) (.n 1306 [1, 1, 1, 0, 0, 1, 1, 0, 1, 1] (.n 921061 .z .z) .z .z) (.n 1309 [1, 0, 0, 1, 0, 1, 1, 0, 1, 1] (.n 940681 .z .z) .z .z)) (.n 1314 [0, 0, 1, 1, 0, 1, 1, 0, 1, 1] (.n 1104724 .z .z) (.n 1312 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1] (.n 515296 .z .z) .z .z) .z)) (.n 1320 [0, 0, 0, 0, 1, 1, 1, 0, 1, 1] (.n 332854 .z .z) (.n 1318 [1, 1, 1, 1, 0, 1, 1, 0, 1, 1] (.n 105106 .z .z) (.n 1317 [0, 1, 1, 1, 0, 1, 1, 0, 1, 1] (.n 315319 .z .z) .z .z) .z) (.n 1323 [0, 1, 0, 0, 1, 1, 1, 0, 1, 1] (.n 460039 .z .z) (.n 1321 [1, 0, 0, 0, 1, 1, 1, 0, 1, 1] (.n 504916 .z .z) .z .z) .z))) (.n 1335 [0, 1, 0, 1, 1, 1, 1, 0, 1, 1] (.n 98089 .z .z) (.n 1330 [1, 1, 1, 0, 1, 1, 1, 0, 1, 1] (.n 332536 .z .z) (.n 1329 [0, 1, 1, 0, 1, 1, 1, 0, 1, 1] (.n 997609 .z .z) (.n 1326 [0, 0, 1, 0, 1, 1, 1, 0, 1, 1] (.n 336649 .z .z) .z .z) .z) (.n 1333 [1, 0, 0, 1, 1, 1, 1, 0, 1, 1] (.n 1147591 .z .z) (.n 1332 [0, 0, 0, 1, 1, 1, 1, 0, 1, 1] (.n 1078984 .z .z) .z .z) .z)) (.n 1339 [1, 0, 1, 1, 1, 1, 1, 0, 1, 1] (.n 946126 .z .z) (.n 1338 [0, 0, 1, 1, 1, 1, 1, 0, 1, 1] (.n 474589 .z .z) (.n 1336 [1, 1, 0, 1, 1, 1, 1, 0, 1, 1] (.n 426661 .z .z) .z .z) .z) (.n 1342 [1, 1, 1, 1, 1, 1, 1, 0, 1, 1] (.n 408346 .z .z) (.n 1341 [0, 1, 1, 1, 1, 1, 1, 0, 1, 1] (.n 43144 .z .z) .z .z) .z)))) (.n 1377 [0, 1, 1, 0, 1, 0, 0, 1, 1, 1] (.n 807286 .z .z) (.n 1361 [2, 1, 0, 1, 0, 0, 0, 1, 1, 1] (.n 571943 (.n 285971 .z .z) .z) (.n 1355 [2, 1, 1, 0, 0, 0, 0, 1, 1, 1] (.n 922373 .z .z) (.n 1350 [0, 0, 1, 0, 0, 0, 0, 1, 1, 1] (.n 309061 .z .z) (.n 1349 [2, 1, 0, 0, 0, 0, 0, 1, 1, 1] (.n 376718 .z .z) .z .z) (.n 1353 [0, 1, 1, 0, 0, 0, 0, 1, 1, 1] (.n 28096 .z .z) .z .z)) (.n 1359 [0, 1, 0, 1, 0, 0, 0, 1, 1, 1] (.n 419911 .z .z) (.n 1356 [0, 0, 0, 1, 0, 0, 0, 1, 1, 1] (.n 1073341 .z .z) .z .z) .z)) (.n 1371 [0, 1, 0, 0, 1, 0, 0, 1, 1, 1] (.n 103561 .z .z) (.n 1368 [0, 0, 0, 0, 1, 0, 0, 1, 1, 1] (.n 1139176 .z .z) (.n 1367 [2, 1, 1, 1, 0, 0, 0, 1, 1, 1] (.n 976523 (.n 488261 .z .z) .z) .z .z) .z) (.n 1374 [0, 0, 1, 0, 1, 0, 0, 1, 1, 1] (.n 606886 .z .z) (.n 1373 [2, 1, 0, 0, 1, 0, 0, 1, 1, 1] (.n 1056326 (.n 930758 .z .z) .z) .z .z) .z))) (.n 1393 [1, 0, 0, 0, 0, 1, 0, 1, 1, 1] (.n 602728 .z .z) (.n 1385 [2, 1, 0, 1, 1, 0, 0, 1, 1, 1] (.n 262433 (.n 131216 .z .z) .z) (.n 1383 [0, 1, 0, 1, 1, 0, 0, 1, 1, 1] (.n 1180006 .z .z) (.n 1379 [2, 1, 1, 0, 1, 0, 0, 1, 1, 1] (.n 877628 .z .z) .z .z) .z) (.n 1391 [2, 1, 1, 1, 1, 0, 0, 1, 1, 1] (.n 450698 .z .z) (.n 1386 [0, 0, 1, 1, 1, 0, 0, 1, 1, 1] (.n 889036 .z .z) .z .z) .z)) (.n 1402 [1, 1, 1, 0, 0, 1, 0, 1, 1, 1] (.n 741568 .z .z) (.n 1397 [2, 1, 0, 0, 0, 1, 0, 1, 1, 1] (.n 528449 (.n 264224 (.n 180764 .z .z) (.n 361529 .z .z)) (.n 1056899 (.n 723059 .z .z) .z)) (.n 1396 [1, 1, 0, 0, 0, 1, 0, 1, 1, 1] (.n 806908 .z .z) .z .z) .z) (.n 1405 [1, 0, 0, 1, 0, 1, 0, 1, 1, 1] (.n 348793 .z .z) (.n 1403 [2, 1, 1, 0, 0, 1, 0, 1, 1, 1] (.n 517559 (.n 258779 .z .z) (.n 1035119 .z .z)) .z .z) .z))))) (.n 1469 [2, 1, 0, 0, 1, 0, 1, 1, 1, 1] (.n 895871 (.n 609848 .z .z) .z) (.n 1443 [0, 1, 0, 0, 0, 0, 1, 1, 1, 1] (.n 948016 .z .z) (.n 1427 [2, 1, 1, 0, 1, 1, 0, 1, 1, 1] (.n 1090409 (.n 998924 .z .z) .z) (.n 1420 [1, 1, 0, 0, 1, 1, 0, 1, 1, 1] (.n 322123 .z .z) (.n 1414 [1, 1, 1, 1, 0, 1, 0, 1, 1, 1] (.n 398713 .z .z) (.n 1411 [1, 0, 1, 1, 0, 1, 0, 1, 1, 1] (.n 840163 .z .z) .z .z) (.n 1415 [2, 1, 1, 1, 0, 1, 0, 1, 1, 1] (.n 920834 (.n 870104 (.n 558314 .z .z) .z) (.n 1116629 (.n 1051364 .z .z) .z)) .z .z)) (.n 1423 [1, 0, 1, 0, 1, 1, 0, 1, 1, 1] (.n 1053343 .z .z) (.n 1421 [2, 1, 0, 0, 1, 1, 0, 1, 1, 1] (.n 1038599 (.n 895304 .z .z) .z) .z .z) .z)) (.n 1435 [1, 0, 1, 1, 1, 1, 0, 1, 1, 1] (.n 730438 .z .z) (.n 1433 [2, 1, 0, 1, 1, 1, 0, 1, 1, 1] (.n 844004 (.n 506474 .z .z) (.n 1012949 .z .z)) (.n 1429 [1, 0, 0, 1, 1, 1, 0, 1, 1, 1] (.n 668563 .z .z) .z .z) .z) (.n 1440 [0, 0, 0, 0, 0, 0, 1, 1, 1, 1] (.n 973021 .z .z) (.n 1439 [2, 1, 1, 1, 1, 1, 0, 1, 1, 1] (.n 630989 (.n 315494 .z .z) (.n 748694 .z .z)) .z .z) .z))) (.n 1457 [2, 1, 0, 1, 0, 0, 1, 1, 1, 1] (.n 874496 (.n 567098 .z .z) .z) (.n 1451 [2, 1, 1, 0, 0, 0, 1, 1, 1, 1] (.n 819431 (.n 456968 .z .z) .z) (.n 1449 [0, 1, 1, 0, 0, 0, 1, 1, 1, 1] (.n 567031 .z .z) (.n 1446 [0, 0, 1, 0, 0, 0, 1, 1, 1, 1] (.n 327871 .z .z) .z .z) .z) (.n 1455 [0, 1, 0, 1, 0, 0, 1, 1, 1, 1] (.n 376306 .z .z) (.n 1452 [0, 0, 0, 1, 0, 0, 1, 1, 1, 1] (.n 593686 .z .z) .z .z) .z)) (.n 1463 [2, 1, 1, 1, 0, 0, 1, 1, 1, 1] (.n 423053 .z .z) (.n 1461 [0, 1, 1, 1, 0, 0, 1, 1, 1, 1] (.n 261796 .z .z) (.n 1458 [0, 0, 1, 1, 0, 0, 1, 1, 1, 1] (.n 515971 .z .z) .z .z) .z) (.n 1467 [0, 1, 0, 0, 1, 0, 1, 1, 1, 1] (.n 761056 .z .z) (.n 1464 [0, 0, 0, 0, 1, 0, 1, 1, 1, 1] (.n 98356 .z .z) .z .z) .z)))) (.n 1505 [2, 1, 0, 1, 0, 1, 1, 1, 1, 1] (.n 804389 .z .z) (.n 1487 [2, 1, 1, 1, 1, 0, 1, 1, 1, 1] (.n 1094513 (.n 547256 .z .z) .z) (.n 1476 [0, 0, 0, 1, 1, 0, 1, 1, 1, 1] (.n 327211 .z .z) (.n 1473 [0, 1, 1, 0, 1, 0, 1, 1, 1, 1] (.n 66571 .z .z) (.n 1470 [0, 0, 1, 0, 1, 0, 1, 1, 1, 1] (.n 732286 .z .z) .z .z) (.n 1475 [2, 1, 1, 0, 1, 0, 1, 1, 1, 1] (.n 1054271 (.n 926648 .z .z) .z) .z .z)) (.n 1482 [0, 0, 1, 1, 1, 0, 1, 1, 1, 1] (.n 804391 .z .z) (.n 1481 [2, 1, 0, 1, 1, 0, 1, 1, 1, 1] (.n 902996 (.n 624098 .z .z) .z) .z .z) .z)) (.n 1499 [2, 1, 1, 0, 0, 1, 1, 1, 1, 1] (.n 530669 (.n 265334 .z .z) (.n 723614 .z .z)) (.n 1495 [1, 0, 1, 0, 0, 1, 1, 1, 1, 1] (.n 965563 .z .z) (.n 1493 [2, 1, 0, 0, 0, 1, 1, 1, 1, 1] (.n 731144 (.n 478259 .z .z) (.n 956519 .z .z)) .z .z) .z) (.n 1504 [1, 1, 0, 1, 0, 1, 1, 1, 1, 1] (.n 49378 .z .z) (.n 1501 [1, 0, 0, 1, 0, 1, 1, 1, 1, 1] (.n 543163 .z .z) .z .z) .z))) (.n 1522 [1, 1, 1, 0, 1, 1, 1, 1, 1, 1] (.n 1181038 .z .z) (.n 1513 [1, 0, 0, 0, 1, 1, 1, 1, 1, 1] (.n 427168 .z .z) (.n 1511 [2, 1, 1, 1, 0, 1, 1, 1, 1, 1] (.n 1181324 (.n 1180754 .z .z) .z) (.n 1507 [1, 0, 1, 1, 0, 1, 1, 1, 1, 1] (.n 1144258 .z .z) .z .z) .z) (.n 1519 [1, 0, 1, 0, 1, 1, 1, 1, 1, 1] (.n 1172473 .z .z) (.n 1516 [1, 1, 0, 0, 1, 1, 1, 1, 1, 1] (.n 898393 .z .z) .z .z) .z)) (.n 1529 [2, 1, 0, 1, 1, 1, 1, 1, 1, 1] (.n 1181729 (.n 590864 .z .z) .z) (.n 1528 [1, 1, 0, 1, 1, 1, 1, 1, 1, 1] (.n 1181398 .z .z) (.n 1525 [1, 0, 0, 1, 1, 1, 1, 1, 1, 1] (.n 1176433 .z .z) .z .z) .z) (.n 1534 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (.n 1181893 .z .z) (.n 1531 [1, 0, 1, 1, 1, 1, 1, 1, 1, 1] (.n 1181878 .z .z) .z .z) .z))))))

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 771 [0, 1, 0, 0, 0, 0, 0, 0, 0, 1] (.n 44338 .z .z) (.n 377 [2, 1, 0, 1, 1, 1, 1, 1, 0, 0] (.n 201329 (.n 100664 .z .z) (.n 641279 .z .z)) (.n 163 [1, 0, 1, 1, 0, 1, 1, 0, 0, 0] (.n 27571 .z .z) g0 g1) (.n 535 [1, 0, 1, 0, 0, 1, 1, 0, 1, 0] (.n 711001 .z .z) g2 g3)) (.n 1150 [1, 1, 1, 1, 1, 1, 1, 1, 0, 1] (.n 987238 .z .z) (.n 919 [1, 0, 1, 0, 0, 1, 1, 0, 0, 1] (.n 1062121 .z .z) g4 g5) (.n 1305 [0, 1, 1, 0, 0, 1, 1, 0, 1, 1] (.n 399394 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowOK ps [0, 1, 0, 0, 0, 0, 0, 0, 0, 1] (.n 44338 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [2, 1, 0, 1, 1, 1, 1, 1, 0, 0] (.n 201329 (.n 100664 .z .z) (.n 641279 .z .z)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [1, 0, 1, 1, 0, 1, 1, 0, 0, 0] (.n 27571 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [1, 0, 1, 0, 0, 1, 1, 0, 1, 0] (.n 711001 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [1, 1, 1, 1, 1, 1, 1, 1, 0, 1] (.n 987238 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [1, 0, 1, 0, 0, 1, 1, 0, 0, 1] (.n 1062121 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [0, 1, 1, 0, 0, 1, 1, 0, 1, 1] (.n 399394 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 c_g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 285 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 285)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case285


namespace Case287

private abbrev ps : List ℕ := [3, 43, 83, 1723, 8831418697, 84413238703660609, 4336790831080504259, 4169136946773000713270790657459827]
private abbrev NE : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^287+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 13 [1, 0, 1, 1, 0, 0, 0, 0] (.n 691121 .z .z) (.n 7 [1, 1, 1, 0, 0, 0, 0, 0] (.n 619436 .z .z) (.n 5 [1, 0, 1, 0, 0, 0, 0, 0] (.n 158519 (.n 39629 (.n 19814 .z .z) (.n 79259 .z .z)) (.n 600854 (.n 317039 .z .z) (.n 634079 .z .z))) (.n 2 [0, 1, 0, 0, 0, 0, 0, 0] (.n 593338 .z .z) .z .z) (.n 6 [0, 1, 1, 0, 0, 0, 0, 0] (.n 676414 .z .z) .z .z)) (.n 12 [0, 0, 1, 1, 0, 0, 0, 0] (.n 891469 .z .z) (.n 8 [0, 0, 0, 1, 0, 0, 0, 0] (.n 714478 .z .z) .z .z) .z)) (.n 26 [0, 1, 0, 1, 1, 0, 0, 0] (.n 275923 .z .z) (.n 16 [0, 0, 0, 0, 1, 0, 0, 0] (.n 840271 .z .z) (.n 14 [0, 1, 1, 1, 0, 0, 0, 0] (.n 158161 .z .z) .z .z) (.n 23 [1, 1, 1, 0, 1, 0, 0, 0] (.n 776654 (.n 371414 (.n 282809 .z .z) (.n 565619 .z .z)) (.n 1080584 (.n 979274 .z .z) (.n 1131239 .z .z))) .z .z)) (.n 29 [1, 0, 1, 1, 1, 0, 0, 0] (.n 517559 (.n 258779 .z .z) .z) (.n 28 [0, 0, 1, 1, 1, 0, 0, 0] (.n 370783 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 46 [0, 1, 1, 1, 0, 1, 0, 0] (.n 1121638 .z .z) (.n 39 [1, 1, 1, 0, 0, 1, 0, 0] (.n 849533 (.n 424766 .z .z) .z) (.n 32 [0, 0, 0, 0, 0, 1, 0, 0] (.n 91264 .z .z) (.n 31 [1, 1, 1, 1, 1, 0, 0, 0] (.n 314381 .z .z) .z .z) (.n 34 [0, 1, 0, 0, 0, 1, 0, 0] (.n 1156531 .z .z) .z .z)) (.n 45 [1, 0, 1, 1, 0, 1, 0, 0] (.n 318218 .z .z) (.n 40 [0, 0, 0, 1, 0, 1, 0, 0] (.n 49441 .z .z) .z .z) .z)) (.n 53 [1, 0, 1, 0, 1, 1, 0, 0] (.n 600056 .z .z) (.n 50 [0, 1, 0, 0, 1, 1, 0, 0] (.n 39004 .z .z) (.n 48 [0, 0, 0, 0, 1, 1, 0, 0] (.n 495298 .z .z) .z .z) (.n 52 [0, 0, 1, 0, 1, 1, 0, 0] (.n 618274 .z .z) .z .z)) (.n 58 [0, 1, 0, 1, 1, 1, 0, 0] (.n 229816 .z .z) (.n 54 [0, 1, 1, 0, 1, 1, 0, 0] (.n 399181 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 80 [0, 0, 0, 0, 1, 0, 1, 0] (.n 207133 .z .z) (.n 68 [0, 0, 1, 0, 0, 0, 1, 0] (.n 361831 .z .z) (.n 64 [0, 0, 0, 0, 0, 0, 1, 0] (.n 484639 .z .z) (.n 63 [1, 1, 1, 1, 1, 1, 0, 0] (.n 933161 (.n 684428 .z .z) .z) .z .z) (.n 66 [0, 1, 0, 0, 0, 0, 1, 0] (.n 478531 .z .z) .z .z)) (.n 78 [0, 1, 1, 1, 0, 0, 1, 0] (.n 535318 .z .z) (.n 75 [1, 1, 0, 1, 0, 0, 1, 0] (.n 1021703 .z .z) .z .z) .z)) (.n 84 [0, 0, 1, 0, 1, 0, 1, 0] (.n 999274 .z .z) (.n 82 [0, 1, 0, 0, 1, 0, 1, 0] (.n 224704 .z .z) (.n 81 [1, 0, 0, 0, 1, 0, 1, 0] (.n 69044 .z .z) .z .z) (.n 83 [1, 1, 0, 0, 1, 0, 1, 0] (.n 468866 .z .z) .z .z)) (.n 90 [0, 1, 0, 1, 1, 0, 1, 0] (.n 426106 .z .z) (.n 89 [1, 0, 0, 1, 1, 0, 1, 0] (.n 592016 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 112 [0, 0, 0, 0, 1, 1, 1, 0] (.n 173581 .z .z) (.n 105 [1, 0, 0, 1, 0, 1, 1, 0] (.n 6404 .z .z) (.n 102 [0, 1, 1, 0, 0, 1, 1, 0] (.n 597739 .z .z) (.n 99 [1, 1, 0, 0, 0, 1, 1, 0] (.n 778859 (.n 389429 .z .z) .z) .z .z) (.n 104 [0, 0, 0, 1, 0, 1, 1, 0] (.n 19213 .z .z) .z .z)) (.n 108 [0, 0, 1, 1, 0, 1, 1, 0] (.n 1039729 .z .z) (.n 106 [0, 1, 0, 1, 0, 1, 1, 0] (.n 522679 .z .z) .z .z) .z)) (.n 122 [0, 1, 0, 1, 1, 1, 1, 0] (.n 336868 .z .z) (.n 118 [0, 1, 1, 0, 1, 1, 1, 0] (.n 699118 .z .z) (.n 115 [1, 1, 0, 0, 1, 1, 1, 0] (.n 825923 (.n 412961 .z .z) .z) .z .z) (.n 121 [1, 0, 0, 1, 1, 1, 1, 0] (.n 100868 .z .z) .z .z)) (.n 124 [0, 0, 1, 1, 1, 1, 1, 0] (.n 587473 .z .z) (.n 123 [1, 1, 0, 1, 1, 1, 1, 0] (.n 112289 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 145 [1, 0, 0, 0, 1, 0, 0, 1] (.n 344816 .z .z) (.n 138 [0, 1, 0, 1, 0, 0, 0, 1] (.n 1166128 .z .z) (.n 131 [1, 1, 0, 0, 0, 0, 0, 1] (.n 793898 .z .z) (.n 128 [0, 0, 0, 0, 0, 0, 0, 1] (.n 769936 .z .z) .z .z) (.n 137 [1, 0, 0, 1, 0, 0, 0, 1] (.n 674936 (.n 167978 .z .z) .z) .z .z)) (.n 140 [0, 0, 1, 1, 0, 0, 0, 1] (.n 148468 .z .z) (.n 139 [1, 1, 0, 1, 0, 0, 0, 1] (.n 388709 (.n 194354 .z .z) (.n 688124 .z .z)) .z .z) .z)) (.n 155 [1, 1, 0, 1, 1, 0, 0, 1] (.n 1159316 (.n 1136738 .z .z) .z) (.n 148 [0, 0, 1, 0, 1, 0, 0, 1] (.n 567811 .z .z) (.n 146 [0, 1, 0, 0, 1, 0, 0, 1] (.n 601261 .z .z) .z .z) (.n 152 [0, 0, 0, 1, 1, 0, 0, 1] (.n 84286 .z .z) .z .z)) (.n 160 [0, 0, 0, 0, 0, 1, 0, 1] (.n 48388 .z .z) (.n 158 [0, 1, 1, 1, 1, 0, 0, 1] (.n 439798 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 178 [0, 1, 0, 0, 1, 1, 0, 1] (.n 208678 .z .z) (.n 170 [0, 1, 0, 1, 0, 1, 0, 1] (.n 426391 .z .z) (.n 166 [0, 1, 1, 0, 0, 1, 0, 1] (.n 108301 .z .z) (.n 163 [1, 1, 0, 0, 0, 1, 0, 1] (.n 238586 .z .z) .z .z) (.n 168 [0, 0, 0, 1, 0, 1, 0, 1] (.n 606409 .z .z) .z .z)) (.n 177 [1, 0, 0, 0, 1, 1, 0, 1] (.n 233303 (.n 116651 .z .z) .z) (.n 172 [0, 0, 1, 1, 0, 1, 0, 1] (.n 462976 .z .z) .z .z) .z)) (.n 187 [1, 1, 0, 1, 1, 1, 0, 1] (.n 273506 .z .z) (.n 185 [1, 0, 0, 1, 1, 1, 0, 1] (.n 1152809 (.n 1123724 .z .z) .z) (.n 180 [0, 0, 1, 0, 1, 1, 0, 1] (.n 677698 .z .z) .z .z) (.n 186 [0, 1, 0, 1, 1, 1, 0, 1] (.n 820519 .z .z) .z .z)) (.n 192 [0, 0, 0, 0, 0, 0, 1, 1] (.n 564478 .z .z) (.n 190 [0, 1, 1, 1, 1, 1, 0, 1] (.n 921226 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 213 [1, 0, 1, 0, 1, 0, 1, 1] (.n 794369 .z .z) (.n 202 [0, 1, 0, 1, 0, 0, 1, 1] (.n 206686 .z .z) (.n 197 [1, 0, 1, 0, 0, 0, 1, 1] (.n 182636 .z .z) (.n 196 [0, 0, 1, 0, 0, 0, 1, 1] (.n 547909 .z .z) .z .z) (.n 200 [0, 0, 0, 1, 0, 0, 1, 1] (.n 614254 .z .z) .z .z)) (.n 210 [0, 1, 0, 0, 1, 0, 1, 1] (.n 312148 .z .z) (.n 207 [1, 1, 1, 1, 0, 0, 1, 1] (.n 784013 (.n 392006 .z .z) .z) .z .z) .z)) (.n 220 [0, 0, 1, 1, 1, 0, 1, 1] (.n 351904 .z .z) (.n 215 [1, 1, 1, 0, 1, 0, 1, 1] (.n 100931 .z .z) (.n 214 [0, 1, 1, 0, 1, 0, 1, 1] (.n 302794 .z .z) .z .z) (.n 218 [0, 1, 0, 1, 1, 0, 1, 1] (.n 294454 .z .z) .z .z)) (.n 222 [0, 1, 1, 1, 1, 0, 1, 1] (.n 530416 .z .z) (.n 221 [1, 0, 1, 1, 1, 0, 1, 1] (.n 905231 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def g7 : Grp :=
  (.n 239 [1, 1, 1, 1, 0, 1, 1, 1] (.n 1032266 .z .z) (.n 236 [0, 0, 1, 1, 0, 1, 1, 1] (.n 790138 .z .z) (.n 231 [1, 1, 1, 0, 0, 1, 1, 1] (.n 512549 (.n 256274 .z .z) (.n 1025099 .z .z)) (.n 230 [0, 1, 1, 0, 0, 1, 1, 1] (.n 711508 .z .z) .z .z) (.n 234 [0, 1, 0, 1, 0, 1, 1, 1] (.n 563143 .z .z) .z .z)) (.n 238 [0, 1, 1, 1, 0, 1, 1, 1] (.n 733009 .z .z) (.n 237 [1, 0, 1, 1, 0, 1, 1, 1] (.n 657344 .z .z) .z .z) .z)) (.n 247 [1, 1, 1, 0, 1, 1, 1, 1] (.n 1181033 (.n 590516 .z .z) .z) (.n 242 [0, 1, 0, 0, 1, 1, 1, 1] (.n 967381 .z .z) (.n 240 [0, 0, 0, 0, 1, 1, 1, 1] (.n 231079 .z .z) .z .z) (.n 244 [0, 0, 1, 0, 1, 1, 1, 1] (.n 1070761 .z .z) .z .z)) (.n 254 [0, 1, 1, 1, 1, 1, 1, 1] (.n 1181893 .z .z) (.n 248 [0, 0, 0, 1, 1, 1, 1, 1] (.n 1176541 .z .z) .z .z) .z)))

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 126 [0, 1, 1, 1, 1, 1, 1, 0] (.n 673324 .z .z) (.n 60 [0, 0, 1, 1, 1, 1, 0, 0] (.n 831046 .z .z) (.n 30 [0, 1, 1, 1, 1, 0, 0, 0] (.n 943144 .z .z) g0 g1) (.n 98 [0, 1, 0, 0, 0, 1, 1, 0] (.n 1154683 .z .z) g2 g3)) (.n 194 [0, 1, 0, 0, 0, 0, 1, 1] (.n 370444 .z .z) (.n 161 [1, 0, 0, 0, 0, 1, 0, 1] (.n 804059 (.n 402029 .z .z) .z) g4 g5) (.n 224 [0, 0, 0, 0, 0, 1, 1, 1] (.n 663376 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowOK ps [0, 1, 1, 1, 1, 1, 1, 0] (.n 673324 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [0, 0, 1, 1, 1, 1, 0, 0] (.n 831046 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [0, 1, 1, 1, 1, 0, 0, 0] (.n 943144 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [0, 1, 0, 0, 0, 1, 1, 0] (.n 1154683 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [0, 1, 0, 0, 0, 0, 1, 1] (.n 370444 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [1, 0, 0, 0, 0, 1, 0, 1] (.n 804059 (.n 402029 .z .z) .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [0, 0, 0, 0, 0, 1, 1, 1] (.n 663376 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 c_g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 287 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 287)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case287


namespace Case291

private abbrev ps : List ℕ := [3, 971, 1553, 25609, 31817, 5636963037465601, 581546606903256979, 1100876018364883721, 99695503427255026561]
private abbrev NE : List ℕ := [2, 1, 1, 1, 1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^291+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 42 [0, 0, 1, 1, 1, 0, 0, 0, 0] (.n 932449 .z .z) (.n 21 [0, 1, 1, 1, 0, 0, 0, 0, 0] (.n 895666 .z .z) (.n 9 [0, 1, 1, 0, 0, 0, 0, 0, 0] (.n 87133 .z .z) (.n 4 [1, 1, 0, 0, 0, 0, 0, 0, 0] (.n 194098 .z .z) (.n 2 [2, 0, 0, 0, 0, 0, 0, 0, 0] (.n 970709 (.n 485354 .z .z) .z) (.n 1 [1, 0, 0, 0, 0, 0, 0, 0, 0] (.n 548338 .z .z) .z .z) .z) (.n 7 [1, 0, 1, 0, 0, 0, 0, 0, 0] (.n 1018624 .z .z) (.n 6 [0, 0, 1, 0, 0, 0, 0, 0, 0] (.n 692083 .z .z) .z .z) .z)) (.n 12 [0, 0, 0, 1, 0, 0, 0, 0, 0] (.n 156979 .z .z) (.n 11 [2, 1, 1, 0, 0, 0, 0, 0, 0] (.n 403646 .z .z) (.n 10 [1, 1, 1, 0, 0, 0, 0, 0, 0] (.n 29044 .z .z) .z .z) .z) (.n 18 [0, 0, 1, 1, 0, 0, 0, 0, 0] (.n 999346 .z .z) (.n 16 [1, 1, 0, 1, 0, 0, 0, 0, 0] (.n 353851 .z .z) .z .z) .z))) (.n 34 [1, 1, 1, 0, 1, 0, 0, 0, 0] (.n 605788 .z .z) (.n 27 [0, 1, 0, 0, 1, 0, 0, 0, 0] (.n 3361 .z .z) (.n 24 [0, 0, 0, 0, 1, 0, 0, 0, 0] (.n 900226 .z .z) (.n 23 [2, 1, 1, 1, 0, 0, 0, 0, 0] (.n 99518 .z .z) .z .z) .z) (.n 32 [2, 0, 1, 0, 1, 0, 0, 0, 0] (.n 136469 (.n 68234 .z .z) (.n 272939 .z .z)) (.n 29 [2, 1, 0, 0, 1, 0, 0, 0, 0] (.n 788303 (.n 394151 .z .z) .z) .z .z) .z)) (.n 40 [1, 1, 0, 1, 1, 0, 0, 0, 0] (.n 466684 .z .z) (.n 37 [1, 0, 0, 1, 1, 0, 0, 0, 0] (.n 484864 .z .z) (.n 36 [0, 0, 0, 1, 1, 0, 0, 0, 0] (.n 272698 .z .z) .z .z) .z) (.n 41 [2, 1, 0, 1, 1, 0, 0, 0, 0] (.n 155561 .z .z) .z .z)))) (.n 66 [0, 0, 1, 1, 0, 1, 0, 0, 0] (.n 506086 .z .z) (.n 58 [1, 1, 1, 0, 0, 1, 0, 0, 0] (.n 673819 .z .z) (.n 52 [1, 1, 0, 0, 0, 1, 0, 0, 0] (.n 464608 .z .z) (.n 50 [2, 0, 0, 0, 0, 1, 0, 0, 0] (.n 277619 .z .z) (.n 46 [1, 1, 1, 1, 1, 0, 0, 0, 0] (.n 838966 .z .z) .z .z) .z) (.n 57 [0, 1, 1, 0, 0, 1, 0, 0, 0] (.n 839563 .z .z) (.n 55 [1, 0, 1, 0, 0, 1, 0, 0, 0] (.n 690799 .z .z) .z .z) .z)) (.n 61 [1, 0, 0, 1, 0, 1, 0, 0, 0] (.n 391351 .z .z) (.n 60 [0, 0, 0, 1, 0, 1, 0, 0, 0] (.n 1174054 .z .z) (.n 59 [2, 1, 1, 0, 0, 1, 0, 0, 0] (.n 224606 .z .z) .z .z) .z) (.n 64 [1, 1, 0, 1, 0, 1, 0, 0, 0] (.n 751411 .z .z) (.n 63 [0, 1, 0, 1, 0, 1, 0, 0, 0] (.n 1072339 .z .z) .z .z) .z))) (.n 82 [1, 1, 1, 0, 1, 1, 0, 0, 0] (.n 442363 .z .z) (.n 75 [0, 1, 0, 0, 1, 1, 0, 0, 0] (.n 928561 .z .z) (.n 71 [2, 1, 1, 1, 0, 1, 0, 0, 0] (.n 214013 (.n 107006 .z .z) .z) (.n 69 [0, 1, 1, 1, 0, 1, 0, 0, 0] (.n 744226 .z .z) .z .z) .z) (.n 79 [1, 0, 1, 0, 1, 1, 0, 0, 0] (.n 507073 .z .z) (.n 77 [2, 1, 0, 0, 1, 1, 0, 0, 0] (.n 839516 (.n 497138 .z .z) .z) .z .z) .z)) (.n 88 [1, 1, 0, 1, 1, 1, 0, 0, 0] (.n 407299 .z .z) (.n 87 [0, 1, 0, 1, 1, 1, 0, 0, 0] (.n 40003 .z .z) (.n 85 [1, 0, 0, 1, 1, 1, 0, 0, 0] (.n 734884 .z .z) .z .z) .z) (.n 89 [2, 1, 0, 1, 1, 1, 0, 0, 0] (.n 923696 .z .z) .z .z)))))

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 145 [1, 0, 0, 0, 0, 1, 1, 0, 0] (.n 784831 .z .z) (.n 119 [2, 1, 1, 1, 0, 0, 1, 0, 0] (.n 697496 .z .z) (.n 107 [2, 1, 1, 0, 0, 0, 1, 0, 0] (.n 208733 (.n 104366 .z .z) .z) (.n 99 [0, 1, 0, 0, 0, 0, 1, 0, 0] (.n 551269 .z .z) (.n 96 [0, 0, 0, 0, 0, 0, 1, 0, 0] (.n 1066144 .z .z) (.n 93 [0, 1, 1, 1, 1, 1, 0, 0, 0] (.n 185719 .z .z) .z .z) .z) (.n 105 [0, 1, 1, 0, 0, 0, 1, 0, 0] (.n 696706 .z .z) (.n 100 [1, 1, 0, 0, 0, 0, 1, 0, 0] (.n 971686 .z .z) .z .z) .z)) (.n 114 [0, 0, 1, 1, 0, 0, 1, 0, 0] (.n 389398 .z .z) (.n 112 [1, 1, 0, 1, 0, 0, 1, 0, 0] (.n 606838 .z .z) (.n 110 [2, 0, 0, 1, 0, 0, 1, 0, 0] (.n 1006754 .z .z) .z .z) .z) (.n 117 [0, 1, 1, 1, 0, 0, 1, 0, 0] (.n 367993 .z .z) (.n 115 [1, 0, 1, 1, 0, 0, 1, 0, 0] (.n 129799 .z .z) .z .z) .z))) (.n 130 [1, 1, 1, 0, 1, 0, 1, 0, 0] (.n 402466 .z .z) (.n 125 [2, 1, 0, 0, 1, 0, 1, 0, 0] (.n 1117901 .z .z) (.n 124 [1, 1, 0, 0, 1, 0, 1, 0, 0] (.n 989914 .z .z) (.n 123 [0, 1, 0, 0, 1, 0, 1, 0, 0] (.n 605953 .z .z) .z .z) .z) (.n 129 [0, 1, 1, 0, 1, 0, 1, 0, 0] (.n 25504 .z .z) (.n 127 [1, 0, 1, 0, 1, 0, 1, 0, 0] (.n 769621 .z .z) .z .z) .z)) (.n 140 [2, 0, 1, 1, 1, 0, 1, 0, 0] (.n 1037804 .z .z) (.n 139 [1, 0, 1, 1, 1, 0, 1, 0, 0] (.n 749623 .z .z) (.n 135 [0, 1, 0, 1, 1, 0, 1, 0, 0] (.n 27991 .z .z) .z .z) .z) (.n 144 [0, 0, 0, 0, 0, 1, 1, 0, 0] (.n 1172599 .z .z) .z .z)))) (.n 169 [1, 0, 0, 0, 1, 1, 1, 0, 0] (.n 655774 .z .z) (.n 162 [0, 0, 1, 1, 0, 1, 1, 0, 0] (.n 976318 .z .z) (.n 150 [0, 0, 1, 0, 0, 1, 1, 0, 0] (.n 733636 .z .z) (.n 148 [1, 1, 0, 0, 0, 1, 1, 0, 0] (.n 643486 .z .z) (.n 147 [0, 1, 0, 0, 0, 1, 1, 0, 0] (.n 748564 .z .z) .z .z) .z) (.n 158 [2, 0, 0, 1, 0, 1, 1, 0, 0] (.n 508769 .z .z) (.n 153 [0, 1, 1, 0, 0, 1, 1, 0, 0] (.n 314791 .z .z) .z .z) .z)) (.n 166 [1, 1, 1, 1, 0, 1, 1, 0, 0] (.n 532654 .z .z) (.n 165 [0, 1, 1, 1, 0, 1, 1, 0, 0] (.n 416068 .z .z) (.n 163 [1, 0, 1, 1, 0, 1, 1, 0, 0] (.n 719404 .z .z) .z .z) .z) (.n 168 [0, 0, 0, 0, 1, 1, 1, 0, 0] (.n 785428 .z .z) .z .z))) (.n 185 [2, 1, 0, 1, 1, 1, 1, 0, 0] (.n 847883 (.n 423941 .z .z) .z) (.n 175 [1, 0, 1, 0, 1, 1, 1, 0, 0] (.n 424321 .z .z) (.n 173 [2, 1, 0, 0, 1, 1, 1, 0, 0] (.n 855506 .z .z) (.n 172 [1, 1, 0, 0, 1, 1, 1, 0, 0] (.n 202729 .z .z) .z .z) .z) (.n 180 [0, 0, 0, 1, 1, 1, 1, 0, 0] (.n 354151 .z .z) (.n 178 [1, 1, 1, 0, 1, 1, 1, 0, 0] (.n 399676 .z .z) .z .z) .z)) (.n 190 [1, 1, 1, 1, 1, 1, 1, 0, 0] (.n 737563 .z .z) (.n 188 [2, 0, 1, 1, 1, 1, 1, 0, 0] (.n 676844 (.n 343589 (.n 192464 (.n 171794 .z .z) .z) (.n 384929 .z .z)) (.n 769859 (.n 687179 .z .z) (.n 929369 .z .z))) (.n 187 [1, 0, 1, 1, 1, 1, 1, 0, 0] (.n 1127683 .z .z) .z .z) .z) (.n 193 [1, 0, 0, 0, 0, 0, 0, 1, 0] (.n 915253 .z .z) .z .z)))))

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 245 [2, 1, 0, 0, 0, 1, 0, 1, 0] (.n 221519 .z .z) (.n 218 [2, 0, 0, 0, 1, 0, 0, 1, 0] (.n 1149761 (.n 1117628 .z .z) .z) (.n 205 [1, 0, 0, 1, 0, 0, 0, 1, 0] (.n 595021 .z .z) (.n 200 [2, 0, 1, 0, 0, 0, 0, 1, 0] (.n 280766 .z .z) (.n 199 [1, 0, 1, 0, 0, 0, 0, 1, 0] (.n 842299 .z .z) (.n 197 [2, 1, 0, 0, 0, 0, 0, 1, 0] (.n 641369 .z .z) .z .z) .z) (.n 204 [0, 0, 0, 1, 0, 0, 0, 1, 0] (.n 603169 .z .z) (.n 201 [0, 1, 1, 0, 0, 0, 0, 1, 0] (.n 663538 .z .z) .z .z) .z)) (.n 212 [2, 0, 1, 1, 0, 0, 0, 1, 0] (.n 536153 .z .z) (.n 208 [1, 1, 0, 1, 0, 0, 0, 1, 0] (.n 552001 .z .z) (.n 207 [0, 1, 0, 1, 0, 0, 0, 1, 0] (.n 474109 .z .z) .z .z) .z) (.n 216 [0, 0, 0, 0, 1, 0, 0, 1, 0] (.n 603496 .z .z) (.n 213 [0, 1, 1, 1, 0, 0, 0, 1, 0] (.n 652516 .z .z) .z .z) .z))) (.n 230 [2, 0, 0, 1, 1, 0, 0, 1, 0] (.n 182111 .z .z) (.n 227 [2, 1, 1, 0, 1, 0, 0, 1, 0] (.n 925664 (.n 669434 .z .z) (.n 1053779 .z .z)) (.n 223 [1, 0, 1, 0, 1, 0, 0, 1, 0] (.n 1117843 .z .z) (.n 219 [0, 1, 0, 0, 1, 0, 0, 1, 0] (.n 805186 .z .z) .z .z) .z) (.n 229 [1, 0, 0, 1, 1, 0, 0, 1, 0] (.n 546334 .z .z) (.n 228 [0, 0, 0, 1, 1, 0, 0, 1, 0] (.n 457108 .z .z) .z .z) .z)) (.n 234 [0, 0, 1, 1, 1, 0, 0, 1, 0] (.n 384619 .z .z) (.n 232 [1, 1, 0, 1, 1, 0, 0, 1, 0] (.n 181924 .z .z) (.n 231 [0, 1, 0, 1, 1, 0, 0, 1, 0] (.n 545773 .z .z) .z .z) .z) (.n 244 [1, 1, 0, 0, 0, 1, 0, 1, 0] (.n 664558 .z .z) .z .z)))) (.n 264 [0, 0, 0, 0, 1, 1, 0, 1, 0] (.n 1082896 .z .z) (.n 255 [0, 1, 0, 1, 0, 1, 0, 1, 0] (.n 778054 .z .z) (.n 248 [2, 0, 1, 0, 0, 1, 0, 1, 0] (.n 506846 .z .z) (.n 247 [1, 0, 1, 0, 0, 1, 0, 1, 0] (.n 338644 .z .z) (.n 246 [0, 0, 1, 0, 0, 1, 0, 1, 0] (.n 1015933 .z .z) .z .z) .z) (.n 250 [1, 1, 1, 0, 0, 1, 0, 1, 0] (.n 583384 .z .z) (.n 249 [0, 1, 1, 0, 0, 1, 0, 1, 0] (.n 568258 .z .z) .z .z) .z)) (.n 260 [2, 0, 1, 1, 0, 1, 0, 1, 0] (.n 704351 (.n 226808 .z .z) .z) (.n 258 [0, 0, 1, 1, 0, 1, 0, 1, 0] (.n 859381 .z .z) (.n 256 [1, 1, 0, 1, 0, 1, 0, 1, 0] (.n 259351 .z .z) .z .z) .z) (.n 261 [0, 1, 1, 1, 0, 1, 0, 1, 0] (.n 600961 .z .z) .z .z))) (.n 282 [0, 0, 1, 1, 1, 1, 0, 1, 0] (.n 1094404 .z .z) (.n 276 [0, 0, 0, 1, 1, 1, 0, 1, 0] (.n 45178 .z .z) (.n 271 [1, 0, 1, 0, 1, 1, 0, 1, 0] (.n 503533 .z .z) (.n 266 [2, 0, 0, 0, 1, 1, 0, 1, 0] (.n 913751 (.n 645608 .z .z) .z) .z .z) .z) (.n 280 [1, 1, 0, 1, 1, 1, 0, 1, 0] (.n 27199 .z .z) (.n 278 [2, 0, 0, 1, 1, 1, 0, 1, 0] (.n 530306 .z .z) .z .z) .z)) (.n 286 [1, 1, 1, 1, 1, 1, 0, 1, 0] (.n 533506 .z .z) (.n 285 [0, 1, 1, 1, 1, 1, 0, 1, 0] (.n 418624 .z .z) (.n 283 [1, 0, 1, 1, 1, 1, 0, 1, 0] (.n 364801 .z .z) .z .z) .z) (.n 288 [0, 0, 0, 0, 0, 0, 1, 1, 0] (.n 144844 .z .z) .z .z)))))

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 344 [2, 0, 1, 0, 0, 1, 1, 1, 0] (.n 736061 (.n 290228 .z .z) .z) (.n 314 [2, 0, 0, 0, 1, 0, 1, 1, 0] (.n 148826 .z .z) (.n 304 [1, 1, 0, 1, 0, 0, 1, 1, 0] (.n 472993 .z .z) (.n 294 [0, 0, 1, 0, 0, 0, 1, 1, 0] (.n 862351 .z .z) (.n 292 [1, 1, 0, 0, 0, 0, 1, 1, 0] (.n 830581 .z .z) (.n 291 [0, 1, 0, 0, 0, 0, 1, 1, 0] (.n 127954 .z .z) .z .z) .z) (.n 297 [0, 1, 1, 0, 0, 0, 1, 1, 0] (.n 116521 .z .z) (.n 296 [2, 0, 1, 0, 0, 0, 1, 1, 0] (.n 704516 (.n 227138 .z .z) .z) .z .z) .z)) (.n 309 [0, 1, 1, 1, 0, 0, 1, 1, 0] (.n 816748 .z .z) (.n 308 [2, 0, 1, 1, 0, 0, 1, 1, 0] (.n 920501 .z .z) (.n 307 [1, 0, 1, 1, 0, 0, 1, 1, 0] (.n 397714 .z .z) .z .z) .z) (.n 312 [0, 0, 0, 0, 1, 0, 1, 1, 0] (.n 157543 .z .z) (.n 310 [1, 1, 1, 1, 0, 0, 1, 1, 0] (.n 666214 .z .z) .z .z) .z))) (.n 334 [1, 1, 1, 1, 1, 0, 1, 1, 0] (.n 444703 .z .z) (.n 321 [0, 1, 1, 0, 1, 0, 1, 1, 0] (.n 197029 .z .z) (.n 319 [1, 0, 1, 0, 1, 0, 1, 1, 0] (.n 343516 .z .z) (.n 316 [1, 1, 0, 0, 1, 0, 1, 1, 0] (.n 746599 .z .z) .z .z) .z) (.n 331 [1, 0, 1, 1, 1, 0, 1, 1, 0] (.n 415423 .z .z) (.n 326 [2, 0, 0, 1, 1, 0, 1, 1, 0] (.n 1127903 (.n 563951 .z .z) .z) .z .z) .z)) (.n 339 [0, 1, 0, 0, 0, 1, 1, 1, 0] (.n 261964 .z .z) (.n 337 [1, 0, 0, 0, 0, 1, 1, 1, 0] (.n 86701 .z .z) (.n 335 [2, 1, 1, 1, 1, 0, 1, 1, 0] (.n 936164 (.n 855704 (.n 529514 .z .z) .z) (.n 1059029 .z .z)) .z .z) .z) (.n 342 [0, 0, 1, 0, 0, 1, 1, 1, 0] (.n 248266 .z .z) .z .z)))) (.n 361 [1, 0, 0, 0, 1, 1, 1, 1, 0] (.n 730714 .z .z) (.n 355 [1, 0, 1, 1, 0, 1, 1, 1, 0] (.n 824254 .z .z) (.n 352 [1, 1, 0, 1, 0, 1, 1, 1, 0] (.n 322633 .z .z) (.n 349 [1, 0, 0, 1, 0, 1, 1, 1, 0] (.n 74953 .z .z) (.n 345 [0, 1, 1, 0, 0, 1, 1, 1, 0] (.n 225436 .z .z) .z .z) .z) (.n 354 [0, 0, 1, 1, 0, 1, 1, 1, 0] (.n 108973 .z .z) (.n 353 [2, 1, 0, 1, 0, 1, 1, 1, 0] (.n 716324 (.n 474554 (.n 250754 .z .z) (.n 501509 .z .z)) (.n 949109 (.n 828224 .z .z) .z)) .z .z) .z)) (.n 358 [1, 1, 1, 1, 0, 1, 1, 1, 0] (.n 872359 .z .z) (.n 357 [0, 1, 1, 1, 0, 1, 1, 1, 0] (.n 253288 .z .z) (.n 356 [2, 0, 1, 1, 0, 1, 1, 1, 0] (.n 274751 .z .z) .z .z) .z) (.n 360 [0, 0, 0, 0, 1, 1, 1, 1, 0] (.n 1010248 .z .z) .z .z))) (.n 374 [2, 0, 0, 1, 1, 1, 1, 1, 0] (.n 12593 (.n 6296 .z .z) .z) (.n 366 [0, 0, 1, 0, 1, 1, 1, 1, 0] (.n 534139 .z .z) (.n 364 [1, 1, 0, 0, 1, 1, 1, 1, 0] (.n 1075534 .z .z) (.n 363 [0, 1, 0, 0, 1, 1, 1, 1, 0] (.n 862813 .z .z) .z .z) .z) (.n 372 [0, 0, 0, 1, 1, 1, 1, 1, 0] (.n 113341 .z .z) (.n 370 [1, 1, 1, 0, 1, 1, 1, 1, 0] (.n 914701 .z .z) .z .z) .z)) (.n 383 [2, 1, 1, 1, 1, 1, 1, 1, 0] (.n 264629 .z .z) (.n 382 [1, 1, 1, 1, 1, 1, 1, 1, 0] (.n 793888 .z .z) (.n 375 [0, 1, 0, 1, 1, 1, 1, 1, 0] (.n 577066 .z .z) .z .z) .z) (.n 386 [2, 0, 0, 0, 0, 0, 0, 0, 1] (.n 260459 .z .z) .z .z)))))

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 433 [1, 0, 0, 0, 0, 1, 0, 0, 1] (.n 593068 .z .z) (.n 411 [0, 1, 0, 0, 1, 0, 0, 0, 1] (.n 632551 .z .z) (.n 397 [1, 0, 0, 1, 0, 0, 0, 0, 1] (.n 490021 .z .z) (.n 393 [0, 1, 1, 0, 0, 0, 0, 0, 1] (.n 1107688 .z .z) (.n 391 [1, 0, 1, 0, 0, 0, 0, 0, 1] (.n 407659 .z .z) (.n 390 [0, 0, 1, 0, 0, 0, 0, 0, 1] (.n 41083 .z .z) .z .z) .z) (.n 396 [0, 0, 0, 1, 0, 0, 0, 0, 1] (.n 288169 .z .z) (.n 394 [1, 1, 1, 0, 0, 0, 0, 0, 1] (.n 369229 .z .z) .z .z) .z)) (.n 402 [0, 0, 1, 1, 0, 0, 0, 0, 1] (.n 952246 .z .z) (.n 400 [1, 1, 0, 1, 0, 0, 0, 0, 1] (.n 678481 .z .z) (.n 399 [0, 1, 0, 1, 0, 0, 0, 0, 1] (.n 853549 .z .z) .z .z) .z) (.n 407 [2, 1, 1, 1, 0, 0, 0, 0, 1] (.n 1025066 (.n 868238 .z .z) .z) (.n 405 [0, 1, 1, 1, 0, 0, 0, 0, 1] (.n 722776 .z .z) .z .z) .z))) (.n 423 [0, 1, 0, 1, 1, 0, 0, 0, 1] (.n 16408 .z .z) (.n 416 [2, 0, 1, 0, 1, 0, 0, 0, 1] (.n 902114 (.n 622334 (.n 555974 .z .z) .z) (.n 1111949 (.n 1042004 .z .z) .z)) (.n 415 [1, 0, 1, 0, 1, 0, 0, 0, 1] (.n 685108 .z .z) (.n 413 [2, 1, 0, 0, 1, 0, 0, 0, 1] (.n 70283 (.n 35141 .z .z) .z) .z .z) .z) (.n 421 [1, 0, 0, 1, 1, 0, 0, 0, 1] (.n 977269 .z .z) (.n 418 [1, 1, 1, 0, 1, 0, 0, 0, 1] (.n 1081573 .z .z) .z .z) .z)) (.n 427 [1, 0, 1, 1, 1, 0, 0, 0, 1] (.n 576736 .z .z) (.n 425 [2, 1, 0, 1, 1, 0, 0, 0, 1] (.n 1052396 .z .z) (.n 424 [1, 1, 0, 1, 1, 0, 0, 0, 1] (.n 793399 .z .z) .z .z) .z) (.n 429 [0, 1, 1, 1, 1, 0, 0, 0, 1] (.n 646894 .z .z) .z .z)))) (.n 461 [2, 1, 0, 0, 1, 1, 0, 0, 1] (.n 595103 (.n 297551 .z .z) .z) (.n 442 [1, 1, 1, 0, 0, 1, 0, 0, 1] (.n 132529 .z .z) (.n 438 [0, 0, 1, 0, 0, 1, 0, 0, 1] (.n 760663 .z .z) (.n 436 [1, 1, 0, 0, 0, 1, 0, 0, 1] (.n 168583 .z .z) (.n 434 [2, 0, 0, 0, 0, 1, 0, 0, 1] (.n 714149 (.n 357074 (.n 246404 .z .z) (.n 492809 .z .z)) (.n 985619 (.n 769484 .z .z) .z)) .z .z) .z) (.n 441 [0, 1, 1, 0, 0, 1, 0, 0, 1] (.n 397588 .z .z) (.n 439 [1, 0, 1, 0, 0, 1, 0, 0, 1] (.n 1041484 .z .z) .z .z) .z)) (.n 453 [0, 1, 1, 1, 0, 1, 0, 0, 1] (.n 513451 .z .z) (.n 447 [0, 1, 0, 1, 0, 1, 0, 0, 1] (.n 792949 .z .z) (.n 445 [1, 0, 0, 1, 0, 1, 0, 0, 1] (.n 180106 .z .z) .z .z) .z) (.n 459 [0, 1, 0, 0, 1, 1, 0, 0, 1] (.n 628351 .z .z) (.n 456 [0, 0, 0, 0, 1, 1, 0, 0, 1] (.n 271486 .z .z) .z .z) .z))) (.n 473 [2, 1, 0, 1, 1, 1, 0, 0, 1] (.n 27206 .z .z) (.n 468 [0, 0, 0, 1, 1, 1, 0, 0, 1] (.n 196708 .z .z) (.n 466 [1, 1, 1, 0, 1, 1, 0, 0, 1] (.n 476038 .z .z) (.n 463 [1, 0, 1, 0, 1, 1, 0, 0, 1] (.n 112438 .z .z) .z .z) .z) (.n 472 [1, 1, 0, 1, 1, 1, 0, 0, 1] (.n 81619 .z .z) (.n 471 [0, 1, 0, 1, 1, 1, 0, 0, 1] (.n 244858 .z .z) .z .z) .z)) (.n 478 [1, 1, 1, 1, 1, 1, 0, 0, 1] (.n 551806 .z .z) (.n 477 [0, 1, 1, 1, 1, 1, 0, 0, 1] (.n 473524 .z .z) (.n 475 [1, 0, 1, 1, 1, 1, 0, 0, 1] (.n 405676 .z .z) .z .z) .z) (.n 480 [0, 0, 0, 0, 0, 0, 1, 0, 1] (.n 1005289 .z .z) .z .z)))))

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 528 [0, 0, 0, 0, 0, 1, 1, 0, 1] (.n 75079 .z .z) (.n 507 [0, 1, 0, 0, 1, 0, 1, 0, 1] (.n 878458 .z .z) (.n 494 [2, 0, 0, 1, 0, 0, 1, 0, 1] (.n 478739 .z .z) (.n 486 [0, 0, 1, 0, 0, 0, 1, 0, 1] (.n 995326 .z .z) (.n 484 [1, 1, 0, 0, 0, 0, 1, 0, 1] (.n 941641 .z .z) (.n 483 [0, 1, 0, 0, 0, 0, 1, 0, 1] (.n 461134 .z .z) .z .z) .z) (.n 493 [1, 0, 0, 1, 0, 0, 1, 0, 1] (.n 254323 .z .z) (.n 489 [0, 1, 1, 0, 0, 0, 1, 0, 1] (.n 1097716 .z .z) .z .z) .z)) (.n 502 [1, 1, 1, 1, 0, 0, 1, 0, 1] (.n 590569 .z .z) (.n 501 [0, 1, 1, 1, 0, 0, 1, 0, 1] (.n 589813 .z .z) (.n 498 [0, 0, 1, 1, 0, 0, 1, 0, 1] (.n 671728 .z .z) .z .z) .z) (.n 505 [1, 0, 0, 0, 1, 0, 1, 0, 1] (.n 672934 .z .z) (.n 504 [0, 0, 0, 0, 1, 0, 1, 0, 1] (.n 836908 .z .z) .z .z) .z))) (.n 519 [0, 1, 0, 1, 1, 0, 1, 0, 1] (.n 612511 .z .z) (.n 511 [1, 0, 1, 0, 1, 0, 1, 0, 1] (.n 518701 .z .z) (.n 509 [2, 1, 0, 0, 1, 0, 1, 0, 1] (.n 885536 .z .z) (.n 508 [1, 1, 0, 0, 1, 0, 1, 0, 1] (.n 292819 .z .z) .z .z) .z) (.n 516 [0, 0, 0, 1, 1, 0, 1, 0, 1] (.n 255481 .z .z) (.n 514 [1, 1, 1, 0, 1, 0, 1, 0, 1] (.n 895171 .z .z) .z .z) .z)) (.n 524 [2, 0, 1, 1, 1, 0, 1, 0, 1] (.n 683084 (.n 466244 (.n 184274 .z .z) .z) (.n 932489 (.n 824069 .z .z) .z)) (.n 523 [1, 0, 1, 1, 1, 0, 1, 0, 1] (.n 552823 .z .z) (.n 521 [2, 1, 0, 1, 1, 0, 1, 0, 1] (.n 1084601 (.n 987308 .z .z) .z) .z .z) .z) (.n 526 [1, 1, 1, 1, 1, 0, 1, 0, 1] (.n 83338 .z .z) .z .z)))) (.n 552 [0, 0, 0, 0, 1, 1, 1, 0, 1] (.n 206983 .z .z) (.n 546 [0, 0, 1, 1, 0, 1, 1, 0, 1] (.n 955723 .z .z) (.n 537 [0, 1, 1, 0, 0, 1, 1, 0, 1] (.n 1055761 .z .z) (.n 534 [0, 0, 1, 0, 0, 1, 1, 0, 1] (.n 441451 .z .z) (.n 529 [1, 0, 0, 0, 0, 1, 1, 0, 1] (.n 812956 .z .z) .z .z) .z) (.n 541 [1, 0, 0, 1, 0, 1, 1, 0, 1] (.n 714088 .z .z) (.n 539 [2, 1, 1, 0, 0, 1, 1, 0, 1] (.n 642593 (.n 321296 .z .z) .z) .z .z) .z)) (.n 550 [1, 1, 1, 1, 0, 1, 1, 0, 1] (.n 1027639 .z .z) (.n 549 [0, 1, 1, 1, 0, 1, 1, 0, 1] (.n 719128 .z .z) (.n 547 [1, 0, 1, 1, 0, 1, 1, 0, 1] (.n 318574 .z .z) .z .z) .z) (.n 551 [2, 1, 1, 1, 0, 1, 1, 0, 1] (.n 736511 .z .z) .z .z))) (.n 562 [1, 1, 1, 0, 1, 1, 1, 0, 1] (.n 246751 .z .z) (.n 556 [1, 1, 0, 0, 1, 1, 1, 0, 1] (.n 271099 .z .z) (.n 555 [0, 1, 0, 0, 1, 1, 1, 0, 1] (.n 813298 .z .z) (.n 553 [1, 0, 0, 0, 1, 1, 1, 0, 1] (.n 856924 .z .z) .z .z) .z) (.n 559 [1, 0, 1, 0, 1, 1, 1, 0, 1] (.n 852916 .z .z) (.n 557 [2, 1, 0, 0, 1, 1, 1, 0, 1] (.n 484331 .z .z) .z .z) .z)) (.n 569 [2, 1, 0, 1, 1, 1, 1, 0, 1] (.n 649463 .z .z) (.n 567 [0, 1, 0, 1, 1, 1, 1, 0, 1] (.n 1117591 .z .z) (.n 564 [0, 0, 0, 1, 1, 1, 1, 0, 1] (.n 201736 .z .z) .z .z) .z) (.n 572 [2, 0, 1, 1, 1, 1, 1, 0, 1] (.n 1051214 (.n 920534 .z .z) .z) .z .z)))))

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 629 [2, 1, 0, 0, 0, 1, 0, 1, 1] (.n 747404 (.n 312914 .z .z) .z) (.n 597 [0, 1, 1, 1, 0, 0, 0, 1, 1] (.n 53986 .z .z) (.n 585 [0, 1, 1, 0, 0, 0, 0, 1, 1] (.n 905023 .z .z) (.n 582 [0, 0, 1, 0, 0, 0, 0, 1, 1] (.n 629833 .z .z) (.n 581 [2, 1, 0, 0, 0, 0, 0, 1, 1] (.n 288014 .z .z) (.n 580 [1, 1, 0, 0, 0, 0, 0, 1, 1] (.n 864043 .z .z) .z .z) .z) (.n 584 [2, 0, 1, 0, 0, 0, 0, 1, 1] (.n 463946 .z .z) (.n 583 [1, 0, 1, 0, 0, 0, 0, 1, 1] (.n 209944 .z .z) .z .z) .z)) (.n 592 [1, 1, 0, 1, 0, 0, 0, 1, 1] (.n 763426 .z .z) (.n 588 [0, 0, 0, 1, 0, 0, 0, 1, 1] (.n 716899 .z .z) (.n 586 [1, 1, 1, 0, 0, 0, 0, 1, 1] (.n 1089604 .z .z) .z .z) .z) (.n 596 [2, 0, 1, 1, 0, 0, 0, 1, 1] (.n 942446 (.n 702998 .z .z) .z) (.n 594 [0, 0, 1, 1, 0, 0, 0, 1, 1] (.n 417511 .z .z) .z .z) .z))) (.n 614 [2, 0, 0, 1, 1, 0, 0, 1, 1] (.n 817736 .z .z) (.n 607 [1, 0, 1, 0, 1, 0, 0, 1, 1] (.n 906793 .z .z) (.n 602 [2, 0, 0, 0, 1, 0, 0, 1, 1] (.n 890156 (.n 598418 .z .z) .z) (.n 600 [0, 0, 0, 0, 1, 0, 0, 1, 1] (.n 658186 .z .z) .z .z) .z) (.n 612 [0, 0, 0, 1, 1, 0, 0, 1, 1] (.n 268258 .z .z) (.n 611 [2, 1, 1, 0, 1, 0, 0, 1, 1] (.n 659624 .z .z) .z .z) .z)) (.n 621 [0, 1, 1, 1, 1, 0, 0, 1, 1] (.n 950584 .z .z) (.n 619 [1, 0, 1, 1, 1, 0, 0, 1, 1] (.n 379816 .z .z) (.n 616 [1, 1, 0, 1, 1, 0, 0, 1, 1] (.n 417589 .z .z) .z .z) .z) (.n 622 [1, 1, 1, 1, 1, 0, 0, 1, 1] (.n 316861 .z .z) .z .z)))) (.n 648 [0, 0, 0, 0, 1, 1, 0, 1, 1] (.n 1141951 .z .z) (.n 637 [1, 0, 0, 1, 0, 1, 0, 1, 1] (.n 258136 .z .z) (.n 633 [0, 1, 1, 0, 0, 1, 0, 1, 1] (.n 327538 .z .z) (.n 631 [1, 0, 1, 0, 0, 1, 0, 1, 1] (.n 36709 .z .z) (.n 630 [0, 0, 1, 0, 0, 1, 0, 1, 1] (.n 110128 .z .z) .z .z) .z) (.n 636 [0, 0, 0, 1, 0, 1, 0, 1, 1] (.n 774409 .z .z) (.n 634 [1, 1, 1, 0, 0, 1, 0, 1, 1] (.n 897109 .z .z) .z .z) .z)) (.n 644 [2, 0, 1, 1, 0, 1, 0, 1, 1] (.n 1112921 (.n 1043948 .z .z) .z) (.n 640 [1, 1, 0, 1, 0, 1, 0, 1, 1] (.n 752491 .z .z) (.n 639 [0, 1, 0, 1, 0, 1, 0, 1, 1] (.n 1075579 .z .z) .z .z) .z) (.n 645 [0, 1, 1, 1, 0, 1, 0, 1, 1] (.n 18196 .z .z) .z .z))) (.n 662 [2, 0, 0, 1, 1, 1, 0, 1, 1] (.n 787796 .z .z) (.n 659 [2, 1, 1, 0, 1, 1, 0, 1, 1] (.n 908234 (.n 556739 (.n 87254 .z .z) (.n 634574 .z .z)) (.n 1113479 (.n 1045064 .z .z) .z)) (.n 651 [0, 1, 0, 0, 1, 1, 0, 1, 1] (.n 1022401 .z .z) (.n 650 [2, 0, 0, 0, 1, 1, 0, 1, 1] (.n 914813 .z .z) .z .z) .z) (.n 661 [1, 0, 0, 1, 1, 1, 0, 1, 1] (.n 1181494 .z .z) (.n 660 [0, 0, 0, 1, 1, 1, 0, 1, 1] (.n 1180693 .z .z) .z .z) .z)) (.n 666 [0, 0, 1, 1, 1, 1, 0, 1, 1] (.n 62404 .z .z) (.n 664 [1, 1, 0, 1, 1, 1, 0, 1, 1] (.n 169189 .z .z) (.n 663 [0, 1, 0, 1, 1, 1, 0, 1, 1] (.n 507568 .z .z) .z .z) .z) (.n 670 [1, 1, 1, 1, 1, 1, 0, 1, 1] (.n 430096 .z .z) .z .z)))))

set_option maxRecDepth 100000 in
private def g7 : Grp :=
  (.n 723 [0, 1, 0, 0, 0, 1, 1, 1, 1] (.n 630304 .z .z) (.n 698 [2, 0, 0, 0, 1, 0, 1, 1, 1] (.n 1177361 .z .z) (.n 690 [0, 0, 1, 1, 0, 0, 1, 1, 1] (.n 615193 .z .z) (.n 681 [0, 1, 1, 0, 0, 0, 1, 1, 1] (.n 688756 .z .z) (.n 680 [2, 0, 1, 0, 0, 0, 1, 1, 1] (.n 909806 (.n 637718 .z .z) .z) (.n 678 [0, 0, 1, 0, 0, 0, 1, 1, 1] (.n 1011886 .z .z) .z .z) .z) (.n 688 [1, 1, 0, 1, 0, 0, 1, 1, 1] (.n 376258 .z .z) (.n 685 [1, 0, 0, 1, 0, 0, 1, 1, 1] (.n 141448 .z .z) .z .z) .z)) (.n 693 [0, 1, 1, 1, 0, 0, 1, 1, 1] (.n 547153 .z .z) (.n 692 [2, 0, 1, 1, 0, 0, 1, 1, 1] (.n 199676 .z .z) (.n 691 [1, 0, 1, 1, 0, 0, 1, 1, 1] (.n 599029 .z .z) .z .z) .z) (.n 696 [0, 0, 0, 0, 1, 0, 1, 1, 1] (.n 1141093 .z .z) (.n 694 [1, 1, 1, 1, 0, 0, 1, 1, 1] (.n 576349 .z .z) .z .z) .z))) (.n 711 [0, 1, 0, 1, 1, 0, 1, 1, 1] (.n 72991 .z .z) (.n 706 [1, 1, 1, 0, 1, 0, 1, 1, 1] (.n 1139926 .z .z) (.n 702 [0, 0, 1, 0, 1, 0, 1, 1, 1] (.n 662839 .z .z) (.n 700 [1, 1, 0, 0, 1, 0, 1, 1, 1] (.n 1009039 .z .z) .z .z) .z) (.n 710 [2, 0, 0, 1, 1, 0, 1, 1, 1] (.n 851426 (.n 520958 .z .z) .z) (.n 708 [0, 0, 0, 1, 1, 0, 1, 1, 1] (.n 1142941 .z .z) .z .z) .z)) (.n 720 [0, 0, 0, 0, 0, 1, 1, 1, 1] (.n 985954 .z .z) (.n 719 [2, 1, 1, 1, 1, 0, 1, 1, 1] (.n 22244 .z .z) (.n 718 [1, 1, 1, 1, 1, 0, 1, 1, 1] (.n 66733 .z .z) .z .z) .z) (.n 721 [1, 0, 0, 0, 0, 1, 1, 1, 1] (.n 328651 .z .z) .z .z)))) (.n 742 [1, 1, 1, 1, 0, 1, 1, 1, 1] (.n 1134169 .z .z) (.n 736 [1, 1, 0, 1, 0, 1, 1, 1, 1] (.n 341683 .z .z) (.n 728 [2, 0, 1, 0, 0, 1, 1, 1, 1] (.n 11993 (.n 5996 .z .z) .z) (.n 726 [0, 0, 1, 0, 0, 1, 1, 1, 1] (.n 107941 .z .z) (.n 724 [1, 1, 0, 0, 0, 1, 1, 1, 1] (.n 604066 .z .z) .z .z) .z) (.n 733 [1, 0, 0, 1, 0, 1, 1, 1, 1] (.n 844078 .z .z) (.n 729 [0, 1, 1, 0, 0, 1, 1, 1, 1] (.n 813196 .z .z) .z .z) .z)) (.n 740 [2, 0, 1, 1, 0, 1, 1, 1, 1] (.n 1099376 .z .z) (.n 739 [1, 0, 1, 1, 0, 1, 1, 1, 1] (.n 934339 .z .z) (.n 738 [0, 0, 1, 1, 0, 1, 1, 1, 1] (.n 439228 .z .z) .z .z) .z) (.n 741 [0, 1, 1, 1, 0, 1, 1, 1, 1] (.n 1038718 .z .z) .z .z))) (.n 753 [0, 1, 1, 0, 1, 1, 1, 1, 1] (.n 1066654 .z .z) (.n 747 [0, 1, 0, 0, 1, 1, 1, 1, 1] (.n 679543 .z .z) (.n 746 [2, 0, 0, 0, 1, 1, 1, 1, 1] (.n 1088276 .z .z) (.n 745 [1, 0, 0, 0, 1, 1, 1, 1, 1] (.n 901039 .z .z) .z .z) .z) (.n 750 [0, 0, 1, 0, 1, 1, 1, 1, 1] (.n 381499 .z .z) (.n 748 [1, 1, 0, 0, 1, 1, 1, 1, 1] (.n 620479 .z .z) .z .z) .z)) (.n 763 [1, 0, 1, 1, 1, 1, 1, 1, 1] (.n 1180438 .z .z) (.n 758 [2, 0, 0, 1, 1, 1, 1, 1, 1] (.n 427913 (.n 213956 .z .z) .z) (.n 754 [1, 1, 1, 0, 1, 1, 1, 1, 1] (.n 1143481 .z .z) .z .z) .z) (.n 766 [1, 1, 1, 1, 1, 1, 1, 1, 1] (.n 1181893 .z .z) .z .z)))))

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 388 [1, 1, 0, 0, 0, 0, 0, 0, 1] (.n 194338 .z .z) (.n 196 [1, 1, 0, 0, 0, 0, 0, 1, 0] (.n 742213 .z .z) (.n 91 [1, 0, 1, 1, 1, 1, 0, 0, 0] (.n 1016461 .z .z) g0 g1) (.n 289 [1, 0, 0, 0, 0, 0, 1, 1, 0] (.n 442246 .z .z) g2 g3)) (.n 577 [1, 0, 0, 0, 0, 0, 0, 1, 1] (.n 1022683 .z .z) (.n 481 [1, 0, 0, 0, 0, 0, 1, 0, 1] (.n 729061 .z .z) g4 g5) (.n 675 [0, 1, 0, 0, 0, 0, 1, 1, 1] (.n 23869 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowOK ps) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowOK ps [1, 1, 0, 0, 0, 0, 0, 0, 1] (.n 194338 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [1, 1, 0, 0, 0, 0, 0, 1, 0] (.n 742213 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [1, 0, 1, 1, 1, 1, 0, 0, 0] (.n 1016461 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [1, 0, 0, 0, 0, 0, 1, 1, 0] (.n 442246 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [1, 0, 0, 0, 0, 0, 0, 1, 1] (.n 1022683 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [1, 0, 0, 0, 0, 0, 1, 0, 1] (.n 729061 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [0, 1, 0, 0, 0, 0, 1, 1, 1] (.n 23869 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 c_g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 291 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 291)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case291


end BlockK3A

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H3_R1.H1 := by
  intro n hs h hK
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact BlockK3A.Case201.family hs h hK
  · exact BlockK3A.Case203.family hs h hK
  · exact BlockK3A.Case213.family hs h hK
  · exact BlockK3A.Case217.family hs h hK
  · exact BlockK3A.Case219.family hs h hK
  · exact BlockK3A.Case237.family hs h hK
  · exact BlockK3A.Case245.family hs h hK
  · exact BlockK3A.Case247.family hs h hK
  · exact BlockK3A.Case249.family hs h hK
  · exact BlockK3A.Case253.family hs h hK
  · exact BlockK3A.Case261.family hs h hK
  · exact BlockK3A.Case267.family hs h hK
  · exact BlockK3A.Case275.family hs h hK
  · exact BlockK3A.Case279.family hs h hK
  · exact BlockK3A.Case285.family hs h hK
  · exact BlockK3A.Case287.family hs h hK
  · exact BlockK3A.Case291.family hs h hK
