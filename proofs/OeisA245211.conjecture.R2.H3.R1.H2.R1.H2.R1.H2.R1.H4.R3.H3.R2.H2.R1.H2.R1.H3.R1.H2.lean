import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H3_R1
import Mathlib
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Squarefree fixed points with three non-doubling steps, 225, 231 prime factors

If the prime cycle has at most three multipliers other than one, one of four disjoint blocks of
27 positions is all unit steps, which forces minus one modulo 3, 5, 11, 13, 19, 29. The kernel
checks the table of (unused product, residues) states after the first multiplier other than one;
after the second, a short run of unit steps must die before a last step by the whole remaining
product could return to minus one. Prime factors of `2^r + 1` (with multiplicity):

* 225: 3, 3, 3, 11, 19, 251, 331, 4051, 18837001, 4714696801, 1133836730401, 281941472953710177758647201
* 231: 3, 3, 43, 67, 617, 683, 5419, 14323, 20857, 78233, 35532364099, 70180796165277040349245703851057
-/

namespace BlockK3B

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

end BlockK3B
namespace BlockK3B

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
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨331, 3, [2, 3, 5, 11]⟩,
  ⟨617, 3, [2, 2, 2, 7, 11]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨4051, 10, [2, 3, 3, 3, 3, 5, 5]⟩,
  ⟨5419, 3, [2, 3, 3, 7, 43]⟩,
  ⟨14323, 5, [2, 3, 7, 11, 31]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨20857, 10, [2, 2, 2, 3, 11, 79]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨78233, 3, [2, 2, 2, 7, 11, 127]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨18837001, 19, [2, 2, 2, 3, 3, 5, 5, 5, 7, 13, 23]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨3307, 2, [2, 3, 19, 29]⟩,
  ⟨19843, 19, [2, 3, 3307]⟩,
  ⟨4714696801, 35, [2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 11, 19843]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨263, 5, [2, 131]⟩,
  ⟨1277, 2, [2, 2, 11, 29]⟩,
  ⟨35532364099, 10, [2, 3, 7, 11, 229, 263, 1277]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨33791, 7, [2, 5, 31, 109]⟩,
  ⟨1133836730401, 13, [2, 2, 2, 2, 2, 3, 5, 5, 11, 31, 41, 33791]⟩,
  ⟨947, 2, [2, 11, 43]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨971, 6, [2, 5, 97]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨1446251, 6, [2, 5, 5, 5, 5, 13, 89]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨383, 5, [2, 191]⟩,
  ⟨3405637, 2, [2, 2, 3, 3, 13, 19, 383]⟩,
  ⟨28695414871783663, 5, [2, 3, 971, 1446251, 3405637]⟩,
  ⟨281941472953710177758647201, 19, [2, 2, 2, 2, 2, 3, 3, 5, 5, 11, 131, 947, 28695414871783663]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨12781, 2, [2, 2, 3, 3, 5, 71]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨1049, 3, [2, 2, 2, 131]⟩,
  ⟨2099, 2, [2, 1049]⟩,
  ⟨948749, 2, [2, 2, 113, 2099]⟩,
  ⟨212519777, 3, [2, 2, 2, 2, 2, 7, 948749]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨158747, 5, [2, 7, 17, 23, 29]⟩,
  ⟨6967, 5, [2, 3, 3, 3, 3, 43]⟩,
  ⟨1072919, 7, [2, 7, 11, 6967]⟩,
  ⟨681290689973, 2, [2, 2, 158747, 1072919]⟩,
  ⟨70180796165277040349245703851057, 5, [2, 2, 2, 2, 3, 7, 11, 31, 331, 12781, 212519777, 681290689973]⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem certificates_valid : checkAll certificates [] = true := by decide +kernel
theorem certified {factors : List ℕ}
    (h : factors.all (fun p => (certificates.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound certificates [] (by simp) certificates_valid
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)


end BlockK3B

namespace BlockK3B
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

def _root_.BlockK3B.Common.Tree.allk : Tree → (ℕ → Bool) → Bool
  | .z, _ => true
  | .n c l r, f => f c && l.allk f && r.allk f

theorem _root_.BlockK3B.Common.Tree.allk_mem (t : Tree) : ∀ (f : ℕ → Bool) (k : ℕ),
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



namespace Case225

private abbrev ps : List ℕ := [3, 11, 19, 251, 331, 4051, 18837001, 4714696801, 1133836730401, 281941472953710177758647201]
private abbrev NE : List ℕ := [3, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^225+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 129 [1, 0, 0, 0, 0, 0, 1, 0, 0, 0] (.n 55489 .z .z) (.n 64 [0, 0, 0, 0, 0, 1, 0, 0, 0, 0] (.n 147658 .z .z) (.n 33 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0] (.n 488119 .z .z) (.n 17 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0] (.n 347044 .z .z) (.n 8 [0, 0, 1, 0, 0, 0, 0, 0, 0, 0] (.n 6616 .z .z) (.n 4 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0] (.n 441208 .z .z) (.n 2 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0] (.n 670576 .z .z) (.n 1 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0] (.n 829834 .z .z) .z .z) .z) (.n 6 [2, 1, 0, 0, 0, 0, 0, 0, 0, 0] (.n 705631 .z .z) .z .z)) (.n 14 [2, 1, 1, 0, 0, 0, 0, 0, 0, 0] (.n 596983 .z .z) (.n 11 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0] (.n 613079 (.n 153269 (.n 76634 .z .z) (.n 306539 .z .z)) (.n 905579 (.n 629264 .z .z) .z)) .z .z) (.n 16 [0, 0, 0, 1, 0, 0, 0, 0, 0, 0] (.n 1041133 .z .z) .z .z))) (.n 26 [2, 0, 1, 1, 0, 0, 0, 0, 0, 0] (.n 379318 .z .z) (.n 22 [2, 1, 0, 1, 0, 0, 0, 0, 0, 0] (.n 977521 .z .z) (.n 21 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0] (.n 568774 .z .z) (.n 20 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0] (.n 524428 .z .z) .z .z) .z) (.n 24 [0, 0, 1, 1, 0, 0, 0, 0, 0, 0] (.n 1050076 .z .z) .z .z)) (.n 30 [2, 1, 1, 1, 0, 0, 0, 0, 0, 0] (.n 1108933 .z .z) (.n 28 [0, 1, 1, 1, 0, 0, 0, 0, 0, 0] (.n 525241 .z .z) .z .z) (.n 32 [0, 0, 0, 0, 1, 0, 0, 0, 0, 0] (.n 282463 .z .z) .z .z)))) (.n 48 [0, 0, 0, 1, 1, 0, 0, 0, 0, 0] (.n 570883 .z .z) (.n 40 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0] (.n 139276 .z .z) (.n 37 [1, 1, 0, 0, 1, 0, 0, 0, 0, 0] (.n 474154 .z .z) (.n 36 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0] (.n 240568 .z .z) (.n 34 [2, 0, 0, 0, 1, 0, 0, 0, 0, 0] (.n 162706 .z .z) .z .z) .z) (.n 38 [2, 1, 0, 0, 1, 0, 0, 0, 0, 0] (.n 552016 .z .z) .z .z)) (.n 43 [3, 0, 1, 0, 1, 0, 0, 0, 0, 0] (.n 355349 (.n 177674 .z .z) (.n 679784 .z .z)) (.n 42 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0] (.n 1066048 .z .z) .z .z) (.n 46 [2, 1, 1, 0, 1, 0, 0, 0, 0, 0] (.n 526693 .z .z) .z .z))) (.n 56 [0, 0, 1, 1, 1, 0, 0, 0, 0, 0] (.n 838711 .z .z) (.n 53 [1, 1, 0, 1, 1, 0, 0, 0, 0, 0] (.n 769414 .z .z) (.n 52 [0, 1, 0, 1, 1, 0, 0, 0, 0, 0] (.n 1126348 .z .z) (.n 50 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0] (.n 457396 .z .z) .z .z) .z) (.n 54 [2, 1, 0, 1, 1, 0, 0, 0, 0, 0] (.n 256471 .z .z) .z .z)) (.n 60 [0, 1, 1, 1, 1, 0, 0, 0, 0, 0] (.n 183691 .z .z) (.n 58 [2, 0, 1, 1, 1, 0, 0, 0, 0, 0] (.n 1143763 .z .z) .z .z) (.n 62 [2, 1, 1, 1, 1, 0, 0, 0, 0, 0] (.n 1070983 .z .z) .z .z))))) (.n 95 [3, 1, 1, 1, 0, 1, 0, 0, 0, 0] (.n 333059 (.n 150344 .z .z) (.n 666119 .z .z)) (.n 80 [0, 0, 0, 1, 0, 1, 0, 0, 0, 0] (.n 975298 .z .z) (.n 72 [0, 0, 1, 0, 0, 1, 0, 0, 0, 0] (.n 1003051 .z .z) (.n 69 [1, 1, 0, 0, 0, 1, 0, 0, 0, 0] (.n 971479 .z .z) (.n 68 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0] (.n 550648 .z .z) (.n 65 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0] (.n 49219 .z .z) .z .z) .z) (.n 70 [2, 1, 0, 0, 0, 1, 0, 0, 0, 0] (.n 1111756 .z .z) .z .z)) (.n 75 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0] (.n 128009 (.n 64004 .z .z) (.n 256019 .z .z)) (.n 74 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0] (.n 768058 .z .z) .z .z) (.n 76 [0, 1, 1, 0, 0, 1, 0, 0, 0, 0] (.n 91186 .z .z) .z .z))) (.n 86 [2, 1, 0, 1, 0, 1, 0, 0, 0, 0] (.n 296371 .z .z) (.n 84 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0] (.n 303553 .z .z) (.n 82 [2, 0, 0, 1, 0, 1, 0, 0, 0, 0] (.n 896296 .z .z) (.n 81 [1, 0, 0, 1, 0, 1, 0, 0, 0, 0] (.n 325099 .z .z) .z .z) .z) (.n 85 [1, 1, 0, 1, 0, 1, 0, 0, 0, 0] (.n 889114 .z .z) .z .z)) (.n 90 [2, 0, 1, 1, 0, 1, 0, 0, 0, 0] (.n 233788 .z .z) (.n 88 [0, 0, 1, 1, 0, 1, 0, 0, 0, 0] (.n 922201 .z .z) .z .z) (.n 92 [0, 1, 1, 1, 0, 1, 0, 0, 0, 0] (.n 513616 .z .z) .z .z)))) (.n 112 [0, 0, 0, 1, 1, 1, 0, 0, 0, 0] (.n 906328 .z .z) (.n 101 [1, 1, 0, 0, 1, 1, 0, 0, 0, 0] (.n 52924 .z .z) (.n 98 [2, 0, 0, 0, 1, 1, 0, 0, 0, 0] (.n 194056 .z .z) (.n 97 [1, 0, 0, 0, 1, 1, 0, 0, 0, 0] (.n 582169 .z .z) (.n 96 [0, 0, 0, 0, 1, 1, 0, 0, 0, 0] (.n 564613 .z .z) .z .z) .z) (.n 100 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0] (.n 158773 .z .z) .z .z)) (.n 106 [2, 0, 1, 0, 1, 1, 0, 0, 0, 0] (.n 570058 .z .z) (.n 104 [0, 0, 1, 0, 1, 1, 0, 0, 0, 0] (.n 402946 .z .z) .z .z) (.n 108 [0, 1, 1, 0, 1, 1, 0, 0, 0, 0] (.n 1003636 .z .z) .z .z))) (.n 120 [0, 0, 1, 1, 1, 1, 0, 0, 0, 0] (.n 109906 .z .z) (.n 116 [0, 1, 0, 1, 1, 1, 0, 0, 0, 0] (.n 297283 .z .z) (.n 114 [2, 0, 0, 1, 1, 1, 0, 0, 0, 0] (.n 363346 .z .z) (.n 113 [1, 0, 0, 1, 1, 1, 0, 0, 0, 0] (.n 1090039 .z .z) .z .z) .z) (.n 117 [1, 1, 0, 1, 1, 1, 0, 0, 0, 0] (.n 99094 .z .z) .z .z)) (.n 127 [3, 1, 1, 1, 1, 1, 0, 0, 0, 0] (.n 539399 (.n 269699 .z .z) (.n 1078799 .z .z)) (.n 124 [0, 1, 1, 1, 1, 1, 0, 0, 0, 0] (.n 762106 .z .z) .z .z) (.n 128 [0, 0, 0, 0, 0, 0, 1, 0, 0, 0] (.n 166468 .z .z) .z .z)))))) (.n 192 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0] (.n 799738 .z .z) (.n 160 [0, 0, 0, 0, 1, 0, 1, 0, 0, 0] (.n 975298 .z .z) (.n 145 [1, 0, 0, 1, 0, 0, 1, 0, 0, 0] (.n 306289 .z .z) (.n 139 [3, 0, 1, 0, 0, 0, 1, 0, 0, 0] (.n 580904 (.n 220349 (.n 110174 .z .z) (.n 440699 .z .z)) (.n 881399 (.n 646034 .z .z) .z)) (.n 136 [0, 0, 1, 0, 0, 0, 1, 0, 0, 0] (.n 319786 .z .z) (.n 132 [0, 1, 0, 0, 0, 0, 1, 0, 0, 0] (.n 552358 .z .z) (.n 130 [2, 0, 0, 0, 0, 0, 1, 0, 0, 0] (.n 18496 .z .z) .z .z) .z) (.n 138 [2, 0, 1, 0, 0, 0, 1, 0, 0, 0] (.n 560818 .z .z) .z .z)) (.n 142 [2, 1, 1, 0, 0, 0, 1, 0, 0, 0] (.n 265873 .z .z) (.n 140 [0, 1, 1, 0, 0, 0, 1, 0, 0, 0] (.n 29071 .z .z) .z .z) (.n 144 [0, 0, 0, 1, 0, 0, 1, 0, 0, 0] (.n 918868 .z .z) .z .z))) (.n 154 [2, 0, 1, 1, 0, 0, 1, 0, 0, 0] (.n 793303 .z .z) (.n 150 [2, 1, 0, 1, 0, 0, 1, 0, 0, 0] (.n 618136 .z .z) (.n 149 [1, 1, 0, 1, 0, 0, 1, 0, 0, 0] (.n 672514 .z .z) (.n 146 [2, 0, 0, 1, 0, 0, 1, 0, 0, 0] (.n 890026 .z .z) .z .z) .z) (.n 152 [0, 0, 1, 1, 0, 0, 1, 0, 0, 0] (.n 48361 .z .z) .z .z)) (.n 158 [2, 1, 1, 1, 0, 0, 1, 0, 0, 0] (.n 716788 .z .z) (.n 156 [0, 1, 1, 1, 0, 0, 1, 0, 0, 0] (.n 541621 .z .z) .z .z) (.n 159 [3, 1, 1, 1, 0, 0, 1, 0, 0, 0] (.n 1044644 (.n 907394 (.n 632894 .z .z) .z) (.n 1113269 .z .z)) .z .z)))) (.n 174 [2, 1, 1, 0, 1, 0, 1, 0, 0, 0] (.n 343588 .z .z) (.n 168 [0, 0, 1, 0, 1, 0, 1, 0, 0, 0] (.n 922201 .z .z) (.n 164 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0] (.n 840778 .z .z) (.n 162 [2, 0, 0, 0, 1, 0, 1, 0, 0, 0] (.n 896296 .z .z) (.n 161 [1, 0, 0, 0, 1, 0, 1, 0, 0, 0] (.n 325099 .z .z) .z .z) .z) (.n 165 [1, 1, 0, 0, 1, 0, 1, 0, 0, 0] (.n 674224 .z .z) .z .z)) (.n 171 [3, 0, 1, 0, 1, 0, 1, 0, 0, 0] (.n 432929 (.n 216464 .z .z) (.n 865859 .z .z)) (.n 170 [2, 0, 1, 0, 1, 0, 1, 0, 0, 0] (.n 233788 .z .z) .z .z) (.n 172 [0, 1, 1, 0, 1, 0, 1, 0, 0, 0] (.n 728506 .z .z) .z .z))) (.n 184 [0, 0, 1, 1, 1, 0, 1, 0, 0, 0] (.n 107266 .z .z) (.n 181 [1, 1, 0, 1, 1, 0, 1, 0, 0, 0] (.n 384094 .z .z) (.n 178 [2, 0, 0, 1, 1, 0, 1, 0, 0, 0] (.n 620416 .z .z) (.n 176 [0, 0, 0, 1, 1, 0, 1, 0, 0, 0] (.n 856168 .z .z) .z .z) .z) (.n 182 [2, 1, 0, 1, 1, 0, 1, 0, 0, 0] (.n 915961 .z .z) .z .z)) (.n 188 [0, 1, 1, 1, 1, 0, 1, 0, 0, 0] (.n 869311 .z .z) (.n 186 [2, 0, 1, 1, 1, 0, 1, 0, 0, 0] (.n 405883 .z .z) .z .z) (.n 191 [3, 1, 1, 1, 1, 0, 1, 0, 0, 0] (.n 119744 .z .z) .z .z))))) (.n 225 [1, 0, 0, 0, 1, 1, 1, 0, 0, 0] (.n 337639 .z .z) (.n 210 [2, 0, 0, 1, 0, 1, 1, 0, 0, 0] (.n 284971 .z .z) (.n 203 [3, 0, 1, 0, 0, 1, 1, 0, 0, 0] (.n 930584 (.n 679274 (.n 176654 .z .z) .z) (.n 1056239 .z .z)) (.n 200 [0, 0, 1, 0, 0, 1, 1, 0, 0, 0] (.n 42091 .z .z) (.n 198 [2, 1, 0, 0, 0, 1, 1, 0, 0, 0] (.n 807946 .z .z) (.n 193 [1, 0, 0, 0, 0, 1, 1, 0, 0, 0] (.n 660544 .z .z) .z .z) .z) (.n 202 [2, 0, 1, 0, 0, 1, 1, 0, 0, 0] (.n 529963 .z .z) .z .z)) (.n 208 [0, 0, 0, 1, 0, 1, 1, 0, 0, 0] (.n 200953 .z .z) (.n 204 [0, 1, 1, 0, 0, 1, 1, 0, 0, 0] (.n 755941 .z .z) .z .z) (.n 209 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0] (.n 854914 .z .z) .z .z))) (.n 218 [2, 0, 1, 1, 0, 1, 1, 0, 0, 0] (.n 388228 .z .z) (.n 214 [2, 1, 0, 1, 0, 1, 1, 0, 0, 0] (.n 1100356 .z .z) (.n 213 [1, 1, 0, 1, 0, 1, 1, 0, 0, 0] (.n 937279 .z .z) (.n 212 [0, 1, 0, 1, 0, 1, 1, 0, 0, 0] (.n 448048 .z .z) .z .z) .z) (.n 216 [0, 0, 1, 1, 0, 1, 1, 0, 0, 0] (.n 1130266 .z .z) .z .z)) (.n 223 [3, 1, 1, 1, 0, 1, 1, 0, 0, 0] (.n 1098239 (.n 1014584 .z .z) .z) (.n 220 [0, 1, 1, 1, 0, 1, 1, 0, 0, 0] (.n 210196 .z .z) .z .z) (.n 224 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0] (.n 1012918 .z .z) .z .z)))) (.n 242 [2, 0, 0, 1, 1, 1, 1, 0, 0, 0] (.n 607876 .z .z) (.n 235 [3, 0, 1, 0, 1, 1, 1, 0, 0, 0] (.n 582554 (.n 516029 (.n 258014 .z .z) .z) (.n 1032059 (.n 882224 .z .z) .z)) (.n 232 [0, 0, 1, 0, 1, 1, 1, 0, 0, 0] (.n 364336 .z .z) (.n 228 [0, 1, 0, 0, 1, 1, 1, 0, 0, 0] (.n 521863 .z .z) (.n 226 [2, 0, 0, 0, 1, 1, 1, 0, 0, 0] (.n 112546 .z .z) .z .z) .z) (.n 234 [2, 0, 1, 0, 1, 1, 1, 0, 0, 0] (.n 565768 .z .z) .z .z)) (.n 240 [0, 0, 0, 1, 1, 1, 1, 0, 0, 0] (.n 743308 .z .z) (.n 236 [0, 1, 1, 0, 1, 1, 1, 0, 0, 0] (.n 462901 .z .z) .z .z) (.n 241 [1, 0, 0, 1, 1, 1, 1, 0, 0, 0] (.n 641734 .z .z) .z .z))) (.n 252 [0, 1, 1, 1, 1, 1, 1, 0, 0, 0] (.n 218446 .z .z) (.n 245 [1, 1, 0, 1, 1, 1, 1, 0, 0, 0] (.n 595564 .z .z) (.n 244 [0, 1, 0, 1, 1, 1, 1, 0, 0, 0] (.n 604798 .z .z) .z .z) (.n 246 [2, 1, 0, 1, 1, 1, 1, 0, 0, 0] (.n 592486 .z .z) .z .z)) (.n 255 [3, 1, 1, 1, 1, 1, 1, 0, 0, 0] (.n 445829 (.n 222914 .z .z) (.n 702404 .z .z)) (.n 254 [2, 1, 1, 1, 1, 1, 1, 0, 0, 0] (.n 155593 .z .z) .z .z) (.n 256 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0] (.n 75553 .z .z) .z .z)))))))

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 385 [1, 0, 0, 0, 0, 0, 1, 1, 0, 0] (.n 867454 .z .z) (.n 325 [1, 1, 0, 0, 0, 1, 0, 1, 0, 0] (.n 225349 .z .z) (.n 289 [1, 0, 0, 0, 1, 0, 0, 1, 0, 0] (.n 779674 .z .z) (.n 273 [1, 0, 0, 1, 0, 0, 0, 1, 0, 0] (.n 397204 .z .z) (.n 266 [2, 0, 1, 0, 0, 0, 0, 1, 0, 0] (.n 546463 .z .z) (.n 261 [1, 1, 0, 0, 0, 0, 0, 1, 0, 0] (.n 467884 .z .z) (.n 260 [0, 1, 0, 0, 0, 0, 0, 1, 0, 0] (.n 221758 .z .z) (.n 258 [2, 0, 0, 0, 0, 0, 0, 1, 0, 0] (.n 927646 .z .z) .z .z) .z) (.n 264 [0, 0, 1, 0, 0, 0, 0, 1, 0, 0] (.n 190591 .z .z) .z .z)) (.n 270 [2, 1, 1, 0, 0, 0, 0, 1, 0, 0] (.n 49678 .z .z) (.n 267 [3, 0, 1, 0, 0, 0, 0, 1, 0, 0] (.n 576119 .z .z) .z .z) (.n 272 [0, 0, 0, 1, 0, 0, 0, 1, 0, 0] (.n 9718 .z .z) .z .z))) (.n 280 [0, 0, 1, 1, 0, 0, 0, 1, 0, 0] (.n 311536 .z .z) (.n 277 [1, 1, 0, 1, 0, 0, 0, 1, 0, 0] (.n 788224 .z .z) (.n 276 [0, 1, 0, 1, 0, 0, 0, 1, 0, 0] (.n 883 .z .z) (.n 274 [2, 0, 0, 1, 0, 0, 0, 1, 0, 0] (.n 526366 .z .z) .z .z) .z) (.n 278 [2, 1, 0, 1, 0, 0, 0, 1, 0, 0] (.n 262741 .z .z) .z .z)) (.n 286 [2, 1, 1, 1, 0, 0, 0, 1, 0, 0] (.n 635878 .z .z) (.n 284 [0, 1, 1, 1, 0, 0, 0, 1, 0, 0] (.n 995326 .z .z) .z .z) (.n 288 [0, 0, 0, 0, 1, 0, 0, 1, 0, 0] (.n 1157128 .z .z) .z .z)))) (.n 304 [0, 0, 0, 1, 1, 0, 0, 1, 0, 0] (.n 310678 .z .z) (.n 296 [0, 0, 1, 0, 1, 0, 0, 1, 0, 0] (.n 371926 .z .z) (.n 293 [1, 1, 0, 0, 1, 0, 0, 1, 0, 0] (.n 715549 .z .z) (.n 292 [0, 1, 0, 0, 1, 0, 0, 1, 0, 0] (.n 964753 .z .z) (.n 290 [2, 0, 0, 0, 1, 0, 0, 1, 0, 0] (.n 259891 .z .z) .z .z) .z) (.n 294 [2, 1, 0, 0, 1, 0, 0, 1, 0, 0] (.n 238516 .z .z) .z .z)) (.n 299 [3, 0, 1, 0, 1, 0, 0, 1, 0, 0] (.n 373799 (.n 186899 (.n 93449 (.n 46724 .z .z) .z) (.n 313304 .z .z)) (.n 626609 (.n 614309 .z .z) (.n 747599 .z .z))) (.n 298 [2, 0, 1, 0, 1, 0, 0, 1, 0, 0] (.n 697933 .z .z) .z .z) (.n 302 [2, 1, 1, 0, 1, 0, 0, 1, 0, 0] (.n 385783 .z .z) .z .z))) (.n 314 [2, 0, 1, 1, 1, 0, 0, 1, 0, 0] (.n 817393 .z .z) (.n 310 [2, 1, 0, 1, 1, 0, 0, 1, 0, 0] (.n 15076 .z .z) (.n 309 [1, 1, 0, 1, 1, 0, 0, 1, 0, 0] (.n 45229 .z .z) (.n 308 [0, 1, 0, 1, 1, 0, 0, 1, 0, 0] (.n 135688 .z .z) .z .z) .z) (.n 312 [0, 0, 1, 1, 1, 0, 0, 1, 0, 0] (.n 265171 .z .z) .z .z)) (.n 321 [1, 0, 0, 0, 0, 1, 0, 1, 0, 0] (.n 115054 .z .z) (.n 316 [0, 1, 1, 1, 1, 0, 0, 1, 0, 0] (.n 131551 .z .z) .z .z) (.n 322 [2, 0, 0, 0, 0, 1, 0, 1, 0, 0] (.n 432316 .z .z) .z .z))))) (.n 357 [1, 1, 0, 0, 1, 1, 0, 1, 0, 0] (.n 1096879 .z .z) (.n 340 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0] (.n 1109248 .z .z) (.n 334 [2, 1, 1, 0, 0, 1, 0, 1, 0, 0] (.n 149098 .z .z) (.n 330 [2, 0, 1, 0, 0, 1, 0, 1, 0, 0] (.n 458188 .z .z) (.n 328 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0] (.n 578011 .z .z) (.n 326 [2, 1, 0, 0, 0, 1, 0, 1, 0, 0] (.n 469081 .z .z) .z .z) .z) (.n 331 [3, 0, 1, 0, 0, 1, 0, 1, 0, 0] (.n 152729 (.n 76364 .z .z) (.n 629129 .z .z)) .z .z)) (.n 337 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0] (.n 127594 .z .z) (.n 336 [0, 0, 0, 1, 0, 1, 0, 1, 0, 0] (.n 382783 .z .z) .z .z) (.n 338 [2, 0, 0, 1, 0, 1, 0, 1, 0, 0] (.n 830461 .z .z) .z .z))) (.n 351 [3, 1, 1, 1, 0, 1, 0, 1, 0, 0] (.n 278699 (.n 139349 .z .z) (.n 557399 .z .z)) (.n 344 [0, 0, 1, 1, 0, 1, 0, 1, 0, 0] (.n 82351 .z .z) (.n 342 [2, 1, 0, 1, 0, 1, 0, 1, 0, 0] (.n 1042501 .z .z) (.n 341 [1, 1, 0, 1, 0, 1, 0, 1, 0, 0] (.n 763714 .z .z) .z .z) .z) (.n 346 [2, 0, 1, 1, 0, 1, 0, 1, 0, 0] (.n 665758 .z .z) .z .z)) (.n 353 [1, 0, 0, 0, 1, 1, 0, 1, 0, 0] (.n 246724 .z .z) (.n 352 [0, 0, 0, 0, 1, 1, 0, 1, 0, 0] (.n 740173 .z .z) .z .z) (.n 354 [2, 0, 0, 0, 1, 1, 0, 1, 0, 0] (.n 476206 .z .z) .z .z)))) (.n 370 [2, 0, 0, 1, 1, 1, 0, 1, 0, 0] (.n 698791 .z .z) (.n 364 [0, 1, 1, 0, 1, 1, 0, 1, 0, 0] (.n 857446 .z .z) (.n 362 [2, 0, 1, 0, 1, 1, 0, 1, 0, 0] (.n 522703 .z .z) (.n 360 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0] (.n 1158646 .z .z) (.n 358 [2, 1, 0, 0, 1, 1, 0, 1, 0, 0] (.n 365626 .z .z) .z .z) .z) (.n 363 [3, 0, 1, 0, 1, 1, 0, 1, 0, 0] (.n 284099 (.n 142049 (.n 71024 .z .z) .z) (.n 626459 (.n 568199 .z .z) .z)) .z .z)) (.n 368 [0, 0, 0, 1, 1, 1, 0, 1, 0, 0] (.n 379648 .z .z) (.n 366 [2, 1, 1, 0, 1, 1, 0, 1, 0, 0] (.n 1014523 .z .z) .z .z) (.n 369 [1, 0, 0, 1, 1, 1, 0, 1, 0, 0] (.n 914479 .z .z) .z .z))) (.n 378 [2, 0, 1, 1, 1, 1, 0, 1, 0, 0] (.n 223393 .z .z) (.n 373 [1, 1, 0, 1, 1, 1, 0, 1, 0, 0] (.n 512914 .z .z) (.n 372 [0, 1, 0, 1, 1, 1, 0, 1, 0, 0] (.n 356848 .z .z) .z .z) (.n 374 [2, 1, 0, 1, 1, 1, 0, 1, 0, 0] (.n 170971 .z .z) .z .z)) (.n 383 [3, 1, 1, 1, 1, 1, 0, 1, 0, 0] (.n 934574 (.n 687254 .z .z) (.n 1058234 .z .z)) (.n 380 [0, 1, 1, 1, 1, 1, 0, 1, 0, 0] (.n 827446 .z .z) .z .z) (.n 384 [0, 0, 0, 0, 0, 0, 1, 1, 0, 0] (.n 238573 .z .z) .z .z)))))) (.n 454 [2, 1, 0, 0, 0, 1, 1, 1, 0, 0] (.n 328291 .z .z) (.n 416 [0, 0, 0, 0, 1, 0, 1, 1, 0, 0] (.n 382783 .z .z) (.n 400 [0, 0, 0, 1, 0, 0, 1, 1, 0, 0] (.n 702553 .z .z) (.n 394 [2, 0, 1, 0, 0, 0, 1, 1, 0, 0] (.n 533593 .z .z) (.n 389 [1, 1, 0, 0, 0, 0, 1, 1, 0, 0] (.n 830974 .z .z) (.n 388 [0, 1, 0, 0, 0, 0, 1, 1, 0, 0] (.n 129133 .z .z) (.n 386 [2, 0, 0, 0, 0, 0, 1, 1, 0, 0] (.n 683116 .z .z) .z .z) .z) (.n 392 [0, 0, 1, 0, 0, 0, 1, 1, 0, 0] (.n 74761 .z .z) .z .z)) (.n 396 [0, 1, 1, 0, 0, 0, 1, 1, 0, 0] (.n 6796 .z .z) (.n 395 [3, 0, 1, 0, 0, 0, 1, 1, 0, 0] (.n 571829 (.n 285914 .z .z) (.n 733904 .z .z)) .z .z) (.n 398 [2, 1, 1, 0, 0, 0, 1, 1, 0, 0] (.n 263398 .z .z) .z .z))) (.n 408 [0, 0, 1, 1, 0, 0, 1, 1, 0, 0] (.n 99181 .z .z) (.n 405 [1, 1, 0, 1, 0, 0, 1, 1, 0, 0] (.n 1095739 .z .z) (.n 402 [2, 0, 0, 1, 0, 0, 1, 1, 0, 0] (.n 78061 .z .z) (.n 401 [1, 0, 0, 1, 0, 0, 1, 1, 0, 0] (.n 234184 .z .z) .z .z) .z) (.n 406 [2, 1, 0, 1, 0, 0, 1, 1, 0, 0] (.n 759211 .z .z) .z .z)) (.n 414 [2, 1, 1, 1, 0, 0, 1, 1, 0, 0] (.n 848623 .z .z) (.n 412 [0, 1, 1, 1, 0, 0, 1, 1, 0, 0] (.n 546241 .z .z) .z .z) (.n 415 [3, 1, 1, 1, 0, 0, 1, 1, 0, 0] (.n 1070804 (.n 563174 .z .z) (.n 1126349 .z .z)) .z .z)))) (.n 433 [1, 0, 0, 1, 1, 0, 1, 1, 0, 0] (.n 89974 .z .z) (.n 424 [0, 0, 1, 0, 1, 0, 1, 1, 0, 0] (.n 82351 .z .z) (.n 420 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0] (.n 464578 .z .z) (.n 418 [2, 0, 0, 0, 1, 0, 1, 1, 0, 0] (.n 830461 .z .z) (.n 417 [1, 0, 0, 0, 1, 0, 1, 1, 0, 0] (.n 127594 .z .z) .z .z) .z) (.n 421 [1, 1, 0, 0, 1, 0, 1, 1, 0, 0] (.n 548824 .z .z) .z .z)) (.n 427 [3, 0, 1, 0, 1, 0, 1, 1, 0, 0] (.n 794864 (.n 449444 (.n 407834 .z .z) (.n 615884 .z .z)) (.n 898889 (.n 815669 .z .z) (.n 988379 .z .z))) (.n 426 [2, 0, 1, 0, 1, 0, 1, 1, 0, 0] (.n 665758 .z .z) .z .z) (.n 432 [0, 0, 0, 1, 1, 0, 1, 1, 0, 0] (.n 269923 .z .z) .z .z))) (.n 447 [3, 1, 1, 1, 1, 0, 1, 1, 0, 0] (.n 578114 .z .z) (.n 442 [2, 0, 1, 1, 1, 0, 1, 1, 0, 0] (.n 167458 .z .z) (.n 440 [0, 0, 1, 1, 1, 0, 1, 1, 0, 0] (.n 325231 .z .z) (.n 437 [1, 1, 0, 1, 1, 0, 1, 1, 0, 0] (.n 760294 .z .z) .z .z) .z) (.n 444 [0, 1, 1, 1, 1, 0, 1, 1, 0, 0] (.n 244456 .z .z) .z .z)) (.n 450 [2, 0, 0, 0, 0, 1, 1, 1, 0, 0] (.n 65521 .z .z) (.n 449 [1, 0, 0, 0, 0, 1, 1, 1, 0, 0] (.n 196564 .z .z) .z .z) (.n 452 [0, 1, 0, 0, 0, 1, 1, 1, 0, 0] (.n 590833 .z .z) .z .z))))) (.n 482 [2, 0, 0, 0, 1, 1, 1, 1, 0, 0] (.n 150166 .z .z) (.n 469 [1, 1, 0, 1, 0, 1, 1, 1, 0, 0] (.n 526594 .z .z) (.n 464 [0, 0, 0, 1, 0, 1, 1, 1, 0, 0] (.n 831088 .z .z) (.n 459 [3, 0, 1, 0, 0, 1, 1, 1, 0, 0] (.n 228659 (.n 114329 (.n 57164 .z .z) .z) (.n 619529 (.n 457319 .z .z) .z)) (.n 458 [2, 0, 1, 0, 0, 1, 1, 1, 0, 0] (.n 190063 .z .z) (.n 456 [0, 0, 1, 0, 0, 1, 1, 1, 0, 0] (.n 528676 .z .z) .z .z) .z) (.n 462 [2, 1, 1, 0, 0, 1, 1, 1, 0, 0] (.n 17278 .z .z) .z .z)) (.n 466 [2, 0, 0, 1, 0, 1, 1, 1, 0, 0] (.n 748951 .z .z) (.n 465 [1, 0, 0, 1, 0, 1, 1, 1, 0, 0] (.n 1064959 .z .z) .z .z) (.n 468 [0, 1, 0, 1, 0, 1, 1, 1, 0, 0] (.n 397888 .z .z) .z .z))) (.n 478 [2, 1, 1, 1, 0, 1, 1, 1, 0, 0] (.n 320263 .z .z) (.n 474 [2, 0, 1, 1, 0, 1, 1, 1, 0, 0] (.n 1159108 .z .z) (.n 472 [0, 0, 1, 1, 0, 1, 1, 1, 0, 0] (.n 976816 .z .z) (.n 470 [2, 1, 0, 1, 0, 1, 1, 1, 0, 0] (.n 175531 .z .z) .z .z) .z) (.n 476 [0, 1, 1, 1, 0, 1, 1, 1, 0, 0] (.n 518581 .z .z) .z .z)) (.n 480 [0, 0, 0, 0, 1, 1, 1, 1, 0, 0] (.n 169603 .z .z) (.n 479 [3, 1, 1, 1, 0, 1, 1, 1, 0, 0] (.n 644324 (.n 456554 (.n 106754 .z .z) .z) (.n 913109 (.n 819224 .z .z) .z)) .z .z) (.n 481 [1, 0, 0, 0, 1, 1, 1, 1, 0, 0] (.n 450499 .z .z) .z .z)))) (.n 498 [2, 0, 0, 1, 1, 1, 1, 1, 0, 0] (.n 495016 .z .z) (.n 492 [0, 1, 1, 0, 1, 1, 1, 1, 0, 0] (.n 1007401 .z .z) (.n 490 [2, 0, 1, 0, 1, 1, 1, 1, 0, 0] (.n 443338 .z .z) (.n 488 [0, 0, 1, 0, 1, 1, 1, 1, 0, 0] (.n 444361 .z .z) (.n 486 [2, 1, 0, 0, 1, 1, 1, 1, 0, 0] (.n 550876 .z .z) .z .z) .z) (.n 491 [3, 0, 1, 0, 1, 1, 1, 1, 0, 0] (.n 304709 (.n 147779 (.n 73889 (.n 36944 .z .z) .z) (.n 152354 .z .z)) (.n 667124 (.n 609419 .z .z) (.n 924509 .z .z))) .z .z)) (.n 496 [0, 0, 0, 1, 1, 1, 1, 1, 0, 0] (.n 909463 .z .z) (.n 494 [2, 1, 1, 0, 1, 1, 1, 1, 0, 0] (.n 899863 .z .z) .z .z) (.n 497 [1, 0, 0, 1, 1, 1, 1, 1, 0, 0] (.n 303154 .z .z) .z .z))) (.n 508 [0, 1, 1, 1, 1, 1, 1, 1, 0, 0] (.n 762121 .z .z) (.n 501 [1, 1, 0, 1, 1, 1, 1, 1, 0, 0] (.n 887119 .z .z) (.n 500 [0, 1, 0, 1, 1, 1, 1, 1, 0, 0] (.n 297568 .z .z) .z .z) (.n 502 [2, 1, 0, 1, 1, 1, 1, 1, 0, 0] (.n 689671 .z .z) .z .z)) (.n 511 [3, 1, 1, 1, 1, 1, 1, 1, 0, 0] (.n 903704 (.n 521399 .z .z) (.n 1042799 .z .z)) (.n 510 [2, 1, 1, 1, 1, 1, 1, 1, 0, 0] (.n 347323 .z .z) .z .z) (.n 512 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0] (.n 693148 .z .z) .z .z)))))))

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 639 [3, 1, 1, 1, 1, 1, 0, 0, 1, 0] (.n 527864 (.n 427439 .z .z) (.n 854879 .z .z)) (.n 577 [1, 0, 0, 0, 0, 1, 0, 0, 1, 0] (.n 560224 .z .z) (.n 544 [0, 0, 0, 0, 1, 0, 0, 0, 1, 0] (.n 655528 .z .z) (.n 529 [1, 0, 0, 1, 0, 0, 0, 0, 1, 0] (.n 961504 .z .z) (.n 522 [2, 0, 1, 0, 0, 0, 0, 0, 1, 0] (.n 543163 .z .z) (.n 518 [2, 1, 0, 0, 0, 0, 0, 0, 1, 0] (.n 78631 .z .z) (.n 517 [1, 1, 0, 0, 0, 0, 0, 0, 1, 0] (.n 235894 .z .z) (.n 516 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0] (.n 707683 .z .z) .z .z) .z) (.n 520 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0] (.n 160891 .z .z) .z .z)) (.n 526 [2, 1, 1, 0, 0, 0, 0, 0, 1, 0] (.n 1123828 .z .z) (.n 523 [3, 0, 1, 0, 0, 0, 0, 0, 1, 0] (.n 1075439 (.n 968984 .z .z) .z) .z .z) (.n 528 [0, 0, 0, 1, 0, 0, 0, 0, 1, 0] (.n 520723 .z .z) .z .z))) (.n 536 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0] (.n 711661 .z .z) (.n 533 [1, 1, 0, 1, 0, 0, 0, 0, 1, 0] (.n 302299 .z .z) (.n 532 [0, 1, 0, 1, 0, 0, 0, 0, 1, 0] (.n 906898 .z .z) (.n 530 [2, 0, 0, 1, 0, 0, 0, 0, 1, 0] (.n 714466 .z .z) .z .z) .z) (.n 534 [2, 1, 0, 1, 0, 0, 0, 0, 1, 0] (.n 494731 .z .z) .z .z)) (.n 540 [0, 1, 1, 1, 0, 0, 0, 0, 1, 0] (.n 172141 .z .z) (.n 538 [2, 0, 1, 1, 0, 0, 0, 0, 1, 0] (.n 473038 .z .z) .z .z) (.n 542 [2, 1, 1, 1, 0, 0, 0, 0, 1, 0] (.n 150448 .z .z) .z .z)))) (.n 561 [1, 0, 0, 1, 1, 0, 0, 0, 1, 0] (.n 999124 .z .z) (.n 552 [0, 0, 1, 0, 1, 0, 0, 0, 1, 0] (.n 843166 .z .z) (.n 548 [0, 1, 0, 0, 1, 0, 0, 0, 1, 0] (.n 1134043 .z .z) (.n 546 [2, 0, 0, 0, 1, 0, 0, 0, 1, 0] (.n 466801 .z .z) (.n 545 [1, 0, 0, 0, 1, 0, 0, 0, 1, 0] (.n 218509 .z .z) .z .z) .z) (.n 550 [2, 1, 0, 0, 1, 0, 0, 0, 1, 0] (.n 257326 .z .z) .z .z)) (.n 555 [3, 0, 1, 0, 1, 0, 0, 0, 1, 0] (.n 381419 (.n 190709 (.n 95354 .z .z) (.n 227564 .z .z)) (.n 638624 (.n 455129 .z .z) (.n 910259 .z .z))) (.n 554 [2, 0, 1, 0, 1, 0, 0, 0, 1, 0] (.n 1144258 .z .z) .z .z) (.n 560 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0] (.n 633583 .z .z) .z .z))) (.n 570 [2, 0, 1, 1, 1, 0, 0, 0, 1, 0] (.n 287083 .z .z) (.n 565 [1, 1, 0, 1, 1, 0, 0, 0, 1, 0] (.n 1057834 .z .z) (.n 564 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0] (.n 809713 .z .z) (.n 562 [2, 0, 0, 1, 1, 0, 0, 0, 1, 0] (.n 727006 .z .z) .z .z) .z) (.n 568 [0, 0, 1, 1, 1, 0, 0, 0, 1, 0] (.n 219961 .z .z) .z .z)) (.n 574 [2, 1, 1, 1, 1, 0, 0, 0, 1, 0] (.n 993103 .z .z) (.n 572 [0, 1, 1, 1, 1, 0, 0, 0, 1, 0] (.n 664666 .z .z) .z .z) (.n 576 [0, 0, 0, 0, 0, 1, 0, 0, 1, 0] (.n 498778 .z .z) .z .z))))) (.n 608 [0, 0, 0, 0, 1, 1, 0, 0, 1, 0] (.n 351433 .z .z) (.n 592 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0] (.n 1103833 .z .z) (.n 584 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0] (.n 959326 .z .z) (.n 581 [1, 1, 0, 0, 0, 1, 0, 0, 1, 0] (.n 695599 .z .z) (.n 580 [0, 1, 0, 0, 0, 1, 0, 0, 1, 0] (.n 904903 .z .z) (.n 578 [2, 0, 0, 0, 0, 1, 0, 0, 1, 0] (.n 974671 .z .z) .z .z) .z) (.n 582 [2, 1, 0, 0, 0, 1, 0, 0, 1, 0] (.n 625831 .z .z) .z .z)) (.n 588 [0, 1, 1, 0, 0, 1, 0, 0, 1, 0] (.n 731881 .z .z) (.n 587 [3, 0, 1, 0, 0, 1, 0, 0, 1, 0] (.n 157649 (.n 79304 (.n 78824 (.n 78794 .z .z) .z) (.n 157589 .z .z)) (.n 630359 (.n 315299 (.n 315179 .z .z) .z) (.n 630599 .z .z))) .z .z) (.n 590 [2, 1, 1, 0, 0, 1, 0, 0, 1, 0] (.n 343963 .z .z) .z .z))) (.n 600 [0, 0, 1, 1, 0, 1, 0, 0, 1, 0] (.n 493531 .z .z) (.n 596 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0] (.n 422683 .z .z) (.n 594 [2, 0, 0, 1, 0, 1, 0, 0, 1, 0] (.n 385291 .z .z) (.n 593 [1, 0, 0, 1, 0, 1, 0, 0, 1, 0] (.n 1155874 .z .z) .z .z) .z) (.n 598 [2, 1, 0, 1, 0, 1, 0, 0, 1, 0] (.n 572251 .z .z) .z .z)) (.n 604 [0, 1, 1, 1, 0, 1, 0, 0, 1, 0] (.n 582091 .z .z) (.n 602 [2, 0, 1, 1, 0, 1, 0, 0, 1, 0] (.n 580123 .z .z) .z .z) (.n 607 [3, 1, 1, 1, 0, 1, 0, 0, 1, 0] (.n 1083239 (.n 984584 .z .z) .z) .z .z)))) (.n 624 [0, 0, 0, 1, 1, 1, 0, 0, 1, 0] (.n 363973 .z .z) (.n 616 [0, 0, 1, 0, 1, 1, 0, 0, 1, 0] (.n 702751 .z .z) (.n 613 [1, 1, 0, 0, 1, 1, 0, 0, 1, 0] (.n 726949 .z .z) (.n 612 [0, 1, 0, 0, 1, 1, 0, 0, 1, 0] (.n 998953 .z .z) (.n 609 [1, 0, 0, 0, 1, 1, 0, 0, 1, 0] (.n 905074 .z .z) .z .z) .z) (.n 614 [2, 1, 0, 0, 1, 1, 0, 0, 1, 0] (.n 1030246 .z .z) .z .z)) (.n 619 [3, 0, 1, 0, 1, 1, 0, 0, 1, 0] (.n 453044 (.n 157349 (.n 78674 .z .z) (.n 408734 .z .z)) (.n 817469 (.n 630284 .z .z) (.n 906089 .z .z))) (.n 618 [2, 0, 1, 0, 1, 1, 0, 0, 1, 0] (.n 472048 .z .z) .z .z) (.n 620 [0, 1, 1, 0, 1, 1, 0, 0, 1, 0] (.n 923446 .z .z) .z .z))) (.n 630 [2, 1, 0, 1, 1, 1, 0, 0, 1, 0] (.n 540901 .z .z) (.n 628 [0, 1, 0, 1, 1, 1, 0, 0, 1, 0] (.n 140533 .z .z) (.n 626 [2, 0, 0, 1, 1, 1, 0, 0, 1, 0] (.n 40441 .z .z) (.n 625 [1, 0, 0, 1, 1, 1, 0, 0, 1, 0] (.n 121324 .z .z) .z .z) .z) (.n 629 [1, 1, 0, 1, 1, 1, 0, 0, 1, 0] (.n 440809 .z .z) .z .z)) (.n 634 [2, 0, 1, 1, 1, 1, 0, 0, 1, 0] (.n 872998 .z .z) (.n 632 [0, 0, 1, 1, 1, 1, 0, 0, 1, 0] (.n 765616 .z .z) .z .z) (.n 636 [0, 1, 1, 1, 1, 1, 0, 0, 1, 0] (.n 69601 .z .z) .z .z)))))) (.n 705 [1, 0, 0, 0, 0, 1, 1, 0, 1, 0] (.n 886264 .z .z) (.n 673 [1, 0, 0, 0, 1, 0, 1, 0, 1, 0] (.n 1155874 .z .z) (.n 657 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0] (.n 309424 .z .z) (.n 651 [3, 0, 1, 0, 0, 0, 1, 0, 1, 0] (.n 880244 (.n 578594 .z .z) .z) (.n 645 [1, 1, 0, 0, 0, 0, 1, 0, 1, 0] (.n 721249 .z .z) (.n 642 [2, 0, 0, 0, 0, 0, 1, 0, 1, 0] (.n 1068721 .z .z) (.n 640 [0, 0, 0, 0, 0, 0, 1, 0, 1, 0] (.n 163333 .z .z) .z .z) .z) (.n 648 [0, 0, 1, 0, 0, 0, 1, 0, 1, 0] (.n 257416 .z .z) .z .z)) (.n 654 [2, 1, 1, 0, 0, 0, 1, 0, 1, 0] (.n 157798 .z .z) (.n 652 [0, 1, 1, 0, 0, 0, 1, 0, 1, 0] (.n 238291 .z .z) .z .z) (.n 656 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0] (.n 928273 .z .z) .z .z))) (.n 666 [2, 0, 1, 1, 0, 0, 1, 0, 1, 0] (.n 689683 .z .z) (.n 662 [2, 1, 0, 1, 0, 0, 1, 0, 1, 0] (.n 868936 .z .z) (.n 661 [1, 1, 0, 1, 0, 0, 1, 0, 1, 0] (.n 243019 .z .z) (.n 658 [2, 0, 0, 1, 0, 0, 1, 0, 1, 0] (.n 103141 .z .z) .z .z) .z) (.n 664 [0, 0, 1, 1, 0, 0, 1, 0, 1, 0] (.n 297676 .z .z) .z .z)) (.n 671 [3, 1, 1, 1, 0, 0, 1, 0, 1, 0] (.n 450299 (.n 225149 (.n 56714 .z .z) .z) (.n 900599 (.n 619304 .z .z) .z)) (.n 668 [0, 1, 1, 1, 0, 0, 1, 0, 1, 0] (.n 349396 .z .z) .z .z) (.n 672 [0, 0, 0, 0, 1, 0, 1, 0, 1, 0] (.n 1103833 .z .z) .z .z)))) (.n 689 [1, 0, 0, 1, 1, 0, 1, 0, 1, 0] (.n 550819 .z .z) (.n 683 [3, 0, 1, 0, 1, 0, 1, 0, 1, 0] (.n 587339 (.n 293669 (.n 146834 .z .z) .z) (.n 923129 (.n 664364 .z .z) .z)) (.n 680 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0] (.n 493531 .z .z) (.n 676 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0] (.n 959908 .z .z) (.n 674 [2, 0, 0, 0, 1, 0, 1, 0, 1, 0] (.n 385291 .z .z) .z .z) .z) (.n 682 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0] (.n 580123 .z .z) .z .z)) (.n 686 [2, 1, 1, 0, 1, 0, 1, 0, 1, 0] (.n 482518 .z .z) (.n 684 [0, 1, 1, 0, 1, 0, 1, 0, 1, 0] (.n 796981 .z .z) .z .z) (.n 688 [0, 0, 0, 1, 1, 0, 1, 0, 1, 0] (.n 470563 .z .z) .z .z))) (.n 700 [0, 1, 1, 1, 1, 0, 1, 0, 1, 0] (.n 1161526 .z .z) (.n 694 [2, 1, 0, 1, 1, 0, 1, 0, 1, 0] (.n 88321 .z .z) (.n 693 [1, 1, 0, 1, 1, 0, 1, 0, 1, 0] (.n 264964 .z .z) (.n 690 [2, 0, 0, 1, 1, 0, 1, 0, 1, 0] (.n 971536 .z .z) .z .z) .z) (.n 698 [2, 0, 1, 1, 1, 0, 1, 0, 1, 0] (.n 237748 .z .z) .z .z)) (.n 703 [3, 1, 1, 1, 1, 0, 1, 0, 1, 0] (.n 43019 (.n 21509 .z .z) .z) (.n 702 [2, 1, 1, 1, 1, 0, 1, 0, 1, 0] (.n 129058 .z .z) .z .z) (.n 704 [0, 0, 0, 0, 0, 1, 1, 0, 1, 0] (.n 295003 .z .z) .z .z))))) (.n 736 [0, 0, 0, 0, 1, 1, 1, 0, 1, 0] (.n 432943 .z .z) (.n 721 [1, 0, 0, 1, 0, 1, 1, 0, 1, 0] (.n 177754 .z .z) (.n 715 [3, 0, 1, 0, 0, 1, 1, 0, 1, 0] (.n 613409 .z .z) (.n 710 [2, 1, 0, 0, 0, 1, 1, 0, 1, 0] (.n 1137121 .z .z) (.n 708 [0, 1, 0, 0, 0, 1, 1, 0, 1, 0] (.n 778933 .z .z) (.n 706 [2, 0, 0, 0, 0, 1, 1, 0, 1, 0] (.n 689386 .z .z) .z .z) .z) (.n 712 [0, 0, 1, 0, 0, 1, 1, 0, 1, 0] (.n 15526 .z .z) .z .z)) (.n 718 [2, 1, 1, 0, 0, 1, 1, 0, 1, 0] (.n 59848 .z .z) (.n 716 [0, 1, 1, 0, 0, 1, 1, 0, 1, 0] (.n 538636 .z .z) .z .z) (.n 720 [0, 0, 0, 1, 0, 1, 1, 0, 1, 0] (.n 533263 .z .z) .z .z))) (.n 730 [2, 0, 1, 1, 0, 1, 1, 0, 1, 0] (.n 562963 .z .z) (.n 726 [2, 1, 0, 1, 0, 1, 1, 0, 1, 0] (.n 112831 .z .z) (.n 724 [0, 1, 0, 1, 0, 1, 1, 0, 1, 0] (.n 1015483 .z .z) (.n 722 [2, 0, 0, 1, 0, 1, 1, 0, 1, 0] (.n 59251 .z .z) .z .z) .z) (.n 728 [0, 0, 1, 1, 0, 1, 1, 0, 1, 0] (.n 339091 .z .z) .z .z)) (.n 734 [2, 1, 1, 1, 0, 1, 1, 0, 1, 0] (.n 1125628 .z .z) (.n 732 [0, 1, 1, 1, 0, 1, 1, 0, 1, 0] (.n 675496 .z .z) .z .z) (.n 735 [3, 1, 1, 1, 0, 1, 1, 0, 1, 0] (.n 375209 (.n 187604 .z .z) .z) .z .z)))) (.n 754 [2, 0, 0, 1, 1, 1, 1, 0, 1, 0] (.n 407236 .z .z) (.n 746 [2, 0, 1, 0, 1, 1, 1, 0, 1, 0] (.n 341203 .z .z) (.n 742 [2, 1, 0, 0, 1, 1, 1, 0, 1, 0] (.n 481906 .z .z) (.n 740 [0, 1, 0, 0, 1, 1, 1, 0, 1, 0] (.n 791473 .z .z) (.n 737 [1, 0, 0, 0, 1, 1, 1, 0, 1, 0] (.n 538279 .z .z) .z .z) .z) (.n 744 [0, 0, 1, 0, 1, 1, 1, 0, 1, 0] (.n 707041 .z .z) .z .z)) (.n 752 [0, 0, 0, 1, 1, 1, 1, 0, 1, 0] (.n 119443 .z .z) (.n 748 [0, 1, 1, 0, 1, 1, 1, 0, 1, 0] (.n 601501 .z .z) .z .z) (.n 753 [1, 0, 0, 1, 1, 1, 1, 0, 1, 0] (.n 39814 .z .z) .z .z))) (.n 760 [0, 0, 1, 1, 1, 1, 1, 0, 1, 0] (.n 379516 .z .z) (.n 757 [1, 1, 0, 1, 1, 1, 1, 0, 1, 0] (.n 325954 .z .z) (.n 756 [0, 1, 0, 1, 1, 1, 1, 0, 1, 0] (.n 977863 .z .z) .z .z) (.n 758 [2, 1, 0, 1, 1, 1, 1, 0, 1, 0] (.n 896581 .z .z) .z .z)) (.n 764 [0, 1, 1, 1, 1, 1, 1, 0, 1, 0] (.n 1108951 .z .z) (.n 762 [2, 0, 1, 1, 1, 1, 1, 0, 1, 0] (.n 830098 .z .z) .z .z) (.n 766 [2, 1, 1, 1, 1, 1, 1, 0, 1, 0] (.n 1042468 .z .z) .z .z)))))))

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 897 [1, 0, 0, 0, 0, 0, 1, 1, 1, 0] (.n 742054 .z .z) (.n 836 [0, 1, 0, 0, 0, 1, 0, 1, 1, 0] (.n 638428 .z .z) (.n 801 [1, 0, 0, 0, 1, 0, 0, 1, 1, 0] (.n 337639 .z .z) (.n 785 [1, 0, 0, 1, 0, 0, 0, 1, 1, 0] (.n 854914 .z .z) (.n 776 [0, 0, 1, 0, 0, 0, 0, 1, 1, 0] (.n 726346 .z .z) (.n 773 [1, 1, 0, 0, 0, 0, 0, 1, 1, 0] (.n 489829 .z .z) (.n 769 [1, 0, 0, 0, 0, 0, 0, 1, 1, 0] (.n 660544 .z .z) (.n 768 [0, 0, 0, 0, 0, 0, 0, 1, 1, 0] (.n 799738 .z .z) .z .z) .z) (.n 774 [2, 1, 0, 0, 0, 0, 0, 1, 1, 0] (.n 163276 .z .z) .z .z)) (.n 779 [3, 0, 1, 0, 0, 0, 0, 1, 1, 0] (.n 309779 (.n 114449 (.n 57224 .z .z) .z) (.n 619559 .z .z)) (.n 778 [2, 0, 1, 0, 0, 0, 0, 1, 1, 0] (.n 343348 .z .z) .z .z) (.n 784 [0, 0, 0, 1, 0, 0, 0, 1, 1, 0] (.n 200953 .z .z) .z .z))) (.n 792 [0, 0, 1, 1, 0, 0, 0, 1, 1, 0] (.n 1005856 .z .z) (.n 789 [1, 1, 0, 1, 0, 0, 0, 1, 1, 0] (.n 722389 .z .z) (.n 788 [0, 1, 0, 1, 0, 0, 0, 1, 1, 0] (.n 985273 .z .z) (.n 786 [2, 0, 0, 1, 0, 0, 0, 1, 1, 0] (.n 284971 .z .z) .z .z) .z) (.n 790 [2, 1, 0, 1, 0, 0, 0, 1, 1, 0] (.n 240796 .z .z) .z .z)) (.n 796 [0, 1, 1, 1, 0, 0, 0, 1, 1, 0] (.n 736111 .z .z) (.n 794 [2, 0, 1, 1, 0, 0, 0, 1, 1, 0] (.n 637048 .z .z) .z .z) (.n 800 [0, 0, 0, 0, 1, 0, 0, 1, 1, 0] (.n 1012918 .z .z) .z .z)))) (.n 817 [1, 0, 0, 1, 1, 0, 0, 1, 1, 0] (.n 641734 .z .z) (.n 810 [2, 0, 1, 0, 1, 0, 0, 1, 1, 0] (.n 690178 .z .z) (.n 805 [1, 1, 0, 0, 1, 0, 0, 1, 1, 0] (.n 997699 .z .z) (.n 804 [0, 1, 0, 0, 1, 0, 0, 1, 1, 0] (.n 629308 .z .z) (.n 802 [2, 0, 0, 0, 1, 0, 0, 1, 1, 0] (.n 112546 .z .z) .z .z) .z) (.n 808 [0, 0, 1, 0, 1, 0, 0, 1, 1, 0] (.n 302131 .z .z) .z .z)) (.n 814 [2, 1, 1, 0, 1, 0, 0, 1, 1, 0] (.n 1137193 .z .z) (.n 811 [3, 0, 1, 0, 1, 0, 0, 1, 1, 0] (.n 845444 (.n 508994 .z .z) (.n 1017989 .z .z)) .z .z) (.n 816 [0, 0, 0, 1, 1, 0, 0, 1, 1, 0] (.n 743308 .z .z) .z .z))) (.n 830 [2, 1, 1, 1, 1, 0, 0, 1, 1, 0] (.n 856813 .z .z) (.n 821 [1, 1, 0, 1, 1, 0, 0, 1, 1, 0] (.n 380674 .z .z) (.n 820 [0, 1, 0, 1, 1, 0, 0, 1, 1, 0] (.n 1142023 .z .z) (.n 818 [2, 0, 0, 1, 1, 0, 0, 1, 1, 0] (.n 607876 .z .z) .z .z) .z) (.n 822 [2, 1, 0, 1, 1, 0, 0, 1, 1, 0] (.n 914821 .z .z) .z .z)) (.n 833 [1, 0, 0, 0, 0, 1, 0, 1, 1, 0] (.n 1159009 .z .z) (.n 832 [0, 0, 0, 0, 0, 1, 0, 1, 1, 0] (.n 1113238 .z .z) .z .z) (.n 834 [2, 0, 0, 0, 0, 1, 0, 1, 1, 0] (.n 780301 .z .z) .z .z))))) (.n 869 [1, 1, 0, 0, 1, 1, 0, 1, 1, 0] (.n 429124 .z .z) (.n 852 [0, 1, 0, 1, 0, 1, 0, 1, 1, 0] (.n 40213 .z .z) (.n 846 [2, 1, 1, 0, 0, 1, 0, 1, 1, 0] (.n 501373 .z .z) (.n 842 [2, 0, 1, 0, 0, 1, 0, 1, 1, 0] (.n 787528 .z .z) (.n 838 [2, 1, 0, 0, 0, 1, 0, 1, 1, 0] (.n 70936 .z .z) (.n 837 [1, 1, 0, 0, 0, 1, 0, 1, 1, 0] (.n 212809 .z .z) .z .z) .z) (.n 844 [0, 1, 1, 0, 0, 1, 0, 1, 1, 0] (.n 966676 .z .z) .z .z)) (.n 849 [1, 0, 0, 1, 0, 1, 0, 1, 1, 0] (.n 541414 .z .z) (.n 848 [0, 0, 0, 1, 0, 1, 0, 1, 1, 0] (.n 442348 .z .z) .z .z) (.n 850 [2, 0, 0, 1, 0, 1, 0, 1, 1, 0] (.n 968401 .z .z) .z .z))) (.n 863 [3, 1, 1, 1, 0, 1, 0, 1, 1, 0] (.n 631304 (.n 80714 .z .z) (.n 906599 .z .z)) (.n 858 [2, 0, 1, 1, 0, 1, 0, 1, 1, 0] (.n 299788 .z .z) (.n 856 [0, 0, 1, 1, 0, 1, 0, 1, 1, 0] (.n 334306 .z .z) (.n 853 [1, 1, 0, 1, 0, 1, 0, 1, 1, 0] (.n 801334 .z .z) .z .z) .z) (.n 860 [0, 1, 1, 1, 0, 1, 0, 1, 1, 0] (.n 997396 .z .z) .z .z)) (.n 866 [2, 0, 0, 0, 1, 1, 0, 1, 1, 0] (.n 391561 .z .z) (.n 865 [1, 0, 0, 0, 1, 1, 0, 1, 1, 0] (.n 1174684 .z .z) .z .z) (.n 868 [0, 1, 0, 0, 1, 1, 0, 1, 1, 0] (.n 105478 .z .z) .z .z)))) (.n 884 [0, 1, 0, 1, 1, 1, 0, 1, 1, 0] (.n 457168 .z .z) (.n 878 [2, 1, 1, 0, 1, 1, 0, 1, 1, 0] (.n 940603 .z .z) (.n 874 [2, 0, 1, 0, 1, 1, 0, 1, 1, 0] (.n 891478 .z .z) (.n 872 [0, 0, 1, 0, 1, 1, 0, 1, 1, 0] (.n 931936 .z .z) (.n 870 [2, 1, 0, 0, 1, 1, 0, 1, 1, 0] (.n 143041 .z .z) .z .z) .z) (.n 875 [3, 0, 1, 0, 1, 1, 0, 1, 1, 0] (.n 825074 (.n 691124 (.n 468254 .z .z) .z) (.n 1003484 (.n 936509 .z .z) .z)) .z .z)) (.n 881 [1, 0, 0, 1, 1, 1, 0, 1, 1, 0] (.n 494389 .z .z) (.n 880 [0, 0, 0, 1, 1, 1, 0, 1, 1, 0] (.n 301273 .z .z) .z .z) (.n 882 [2, 0, 0, 1, 1, 1, 0, 1, 1, 0] (.n 952726 .z .z) .z .z))) (.n 890 [2, 0, 1, 1, 1, 1, 0, 1, 1, 0] (.n 672193 .z .z) (.n 886 [2, 1, 0, 1, 1, 1, 0, 1, 1, 0] (.n 838726 .z .z) (.n 885 [1, 1, 0, 1, 1, 1, 0, 1, 1, 0] (.n 152389 .z .z) .z .z) (.n 888 [0, 0, 1, 1, 1, 1, 0, 1, 1, 0] (.n 140266 .z .z) .z .z)) (.n 895 [3, 1, 1, 1, 1, 1, 0, 1, 1, 0] (.n 450149 .z .z) (.n 892 [0, 1, 1, 1, 1, 1, 0, 1, 1, 0] (.n 335086 .z .z) .z .z) (.n 896 [0, 0, 0, 0, 0, 0, 1, 1, 1, 0] (.n 1044268 .z .z) .z .z)))))) (.n 960 [0, 0, 0, 0, 0, 1, 1, 1, 1, 0] (.n 298138 .z .z) (.n 929 [1, 0, 0, 0, 1, 0, 1, 1, 1, 0] (.n 541414 .z .z) (.n 914 [2, 0, 0, 1, 0, 0, 1, 1, 1, 0] (.n 203461 .z .z) (.n 907 [3, 0, 1, 0, 0, 0, 1, 1, 1, 0] (.n 1165499 .z .z) (.n 904 [0, 0, 1, 0, 0, 0, 1, 1, 1, 0] (.n 739216 .z .z) (.n 901 [1, 1, 0, 0, 0, 0, 1, 1, 1, 0] (.n 282349 .z .z) (.n 900 [0, 1, 0, 0, 0, 0, 1, 1, 1, 0] (.n 847048 .z .z) .z .z) .z) (.n 906 [2, 0, 1, 0, 0, 0, 1, 1, 1, 0] (.n 1132708 .z .z) .z .z)) (.n 912 [0, 0, 0, 1, 0, 0, 1, 1, 1, 0] (.n 649258 .z .z) (.n 908 [0, 1, 1, 0, 0, 0, 1, 1, 1, 0] (.n 604426 .z .z) .z .z) (.n 913 [1, 0, 0, 1, 0, 0, 1, 1, 1, 0] (.n 610384 .z .z) .z .z))) (.n 924 [0, 1, 1, 1, 0, 0, 1, 1, 1, 0] (.n 308476 .z .z) (.n 920 [0, 0, 1, 1, 0, 0, 1, 1, 1, 0] (.n 1029451 .z .z) (.n 918 [2, 1, 0, 1, 0, 0, 1, 1, 1, 0] (.n 125941 .z .z) (.n 917 [1, 1, 0, 1, 0, 0, 1, 1, 1, 0] (.n 377824 .z .z) .z .z) .z) (.n 922 [2, 0, 1, 1, 0, 0, 1, 1, 1, 0] (.n 508348 .z .z) .z .z)) (.n 927 [3, 1, 1, 1, 0, 0, 1, 1, 1, 0] (.n 943994 (.n 706094 (.n 230294 .z .z) .z) (.n 1122419 (.n 1062944 .z .z) .z)) (.n 926 [2, 1, 1, 1, 0, 0, 1, 1, 1, 0] (.n 690883 .z .z) .z .z) (.n 928 [0, 0, 0, 0, 1, 0, 1, 1, 1, 0] (.n 442348 .z .z) .z .z)))) (.n 944 [0, 0, 0, 1, 1, 0, 1, 1, 1, 0] (.n 91228 .z .z) (.n 938 [2, 0, 1, 0, 1, 0, 1, 1, 1, 0] (.n 299788 .z .z) (.n 933 [1, 1, 0, 0, 1, 0, 1, 1, 1, 0] (.n 586444 .z .z) (.n 932 [0, 1, 0, 0, 1, 0, 1, 1, 1, 0] (.n 577438 .z .z) (.n 930 [2, 0, 0, 0, 1, 0, 1, 1, 1, 0] (.n 968401 .z .z) .z .z) .z) (.n 936 [0, 0, 1, 0, 1, 0, 1, 1, 1, 0] (.n 334306 .z .z) .z .z)) (.n 940 [0, 1, 1, 0, 1, 0, 1, 1, 1, 0] (.n 30391 .z .z) (.n 939 [3, 0, 1, 0, 1, 0, 1, 1, 1, 0] (.n 372464 (.n 99929 (.n 49964 .z .z) (.n 307964 .z .z)) (.n 744929 (.n 615929 .z .z) .z)) .z .z) (.n 942 [2, 1, 1, 0, 1, 0, 1, 1, 1, 0] (.n 134698 .z .z) .z .z))) (.n 952 [0, 0, 1, 1, 1, 0, 1, 1, 1, 0] (.n 378031 .z .z) (.n 949 [1, 1, 0, 1, 1, 0, 1, 1, 1, 0] (.n 647434 .z .z) (.n 946 [2, 0, 0, 1, 1, 0, 1, 1, 1, 0] (.n 404101 .z .z) (.n 945 [1, 0, 0, 1, 1, 0, 1, 1, 1, 0] (.n 30409 .z .z) .z .z) .z) (.n 950 [2, 1, 0, 1, 1, 0, 1, 1, 1, 0] (.n 1003741 .z .z) .z .z)) (.n 958 [2, 1, 1, 1, 1, 0, 1, 1, 1, 0] (.n 612673 .z .z) (.n 956 [0, 1, 1, 1, 1, 0, 1, 1, 1, 0] (.n 786481 .z .z) .z .z) (.n 959 [3, 1, 1, 1, 1, 0, 1, 1, 1, 0] (.n 346529 (.n 204224 .z .z) (.n 693059 .z .z)) .z .z))))) (.n 994 [2, 0, 0, 0, 1, 1, 1, 1, 1, 0] (.n 1084396 .z .z) (.n 977 [1, 0, 0, 1, 0, 1, 1, 1, 1, 0] (.n 174619 .z .z) (.n 970 [2, 0, 1, 0, 0, 1, 1, 1, 1, 0] (.n 292033 .z .z) (.n 964 [0, 1, 0, 0, 0, 1, 1, 1, 1, 0] (.n 349438 .z .z) (.n 962 [2, 0, 0, 0, 0, 1, 1, 1, 1, 0] (.n 821056 .z .z) (.n 961 [1, 0, 0, 0, 0, 1, 1, 1, 1, 0] (.n 99379 .z .z) .z .z) .z) (.n 966 [2, 1, 0, 0, 0, 1, 1, 1, 1, 0] (.n 826756 .z .z) .z .z)) (.n 974 [2, 1, 1, 0, 0, 1, 1, 1, 1, 0] (.n 1100998 .z .z) (.n 972 [0, 1, 1, 0, 0, 1, 1, 1, 1, 0] (.n 453826 .z .z) .z .z) (.n 976 [0, 0, 0, 1, 0, 1, 1, 1, 1, 0] (.n 523858 .z .z) .z .z))) (.n 986 [2, 0, 1, 1, 0, 1, 1, 1, 1, 0] (.n 1164223 .z .z) (.n 981 [1, 1, 0, 1, 0, 1, 1, 1, 1, 0] (.n 767989 .z .z) (.n 980 [0, 1, 0, 1, 0, 1, 1, 1, 1, 0] (.n 1122073 .z .z) (.n 978 [2, 0, 0, 1, 0, 1, 1, 1, 1, 0] (.n 846136 .z .z) .z .z) .z) (.n 984 [0, 0, 1, 1, 0, 1, 1, 1, 1, 0] (.n 1022851 .z .z) .z .z)) (.n 991 [3, 1, 1, 1, 0, 1, 1, 1, 1, 0] (.n 662309 (.n 331154 (.n 142724 .z .z) .z) (.n 756524 .z .z)) (.n 990 [2, 1, 1, 1, 0, 1, 1, 1, 1, 0] (.n 428173 .z .z) .z .z) (.n 993 [1, 0, 0, 0, 1, 1, 1, 1, 1, 0] (.n 889399 .z .z) .z .z)))) (.n 1012 [0, 1, 0, 1, 1, 1, 1, 1, 1, 0] (.n 153358 .z .z) (.n 1006 [2, 1, 1, 0, 1, 1, 1, 1, 1, 0] (.n 881713 .z .z) (.n 1000 [0, 0, 1, 0, 1, 1, 1, 1, 1, 0] (.n 1011301 .z .z) (.n 998 [2, 1, 0, 0, 1, 1, 1, 1, 1, 0] (.n 206026 .z .z) (.n 996 [0, 1, 0, 0, 1, 1, 1, 1, 1, 0] (.n 672343 .z .z) .z .z) .z) (.n 1002 [2, 0, 1, 0, 1, 1, 1, 1, 1, 0] (.n 243688 .z .z) .z .z)) (.n 1009 [1, 0, 0, 1, 1, 1, 1, 1, 1, 0] (.n 168349 .z .z) (.n 1008 [0, 0, 0, 1, 1, 1, 1, 1, 1, 0] (.n 505048 .z .z) .z .z) (.n 1010 [2, 0, 0, 1, 1, 1, 1, 1, 1, 0] (.n 56116 .z .z) .z .z))) (.n 1018 [2, 0, 1, 1, 1, 1, 1, 1, 1, 0] (.n 1060438 .z .z) (.n 1014 [2, 1, 0, 1, 1, 1, 1, 1, 1, 0] (.n 542326 .z .z) (.n 1013 [1, 1, 0, 1, 1, 1, 1, 1, 1, 0] (.n 445084 .z .z) .z .z) (.n 1016 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0] (.n 88786 .z .z) .z .z)) (.n 1022 [2, 1, 1, 1, 1, 1, 1, 1, 1, 0] (.n 526183 .z .z) (.n 1020 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0] (.n 8071 .z .z) .z .z) (.n 1023 [3, 1, 1, 1, 1, 1, 1, 1, 1, 0] (.n 678644 (.n 465134 (.n 175394 .z .z) .z) (.n 930269 (.n 823514 .z .z) .z)) .z .z)))))))

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 1154 [2, 0, 0, 0, 0, 0, 1, 0, 0, 1] (.n 679981 .z .z) (.n 1093 [1, 1, 0, 0, 0, 1, 0, 0, 0, 1] (.n 106219 .z .z) (.n 1057 [1, 0, 0, 0, 1, 0, 0, 0, 0, 1] (.n 716974 .z .z) (.n 1040 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1] (.n 53608 .z .z) (.n 1032 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1] (.n 894811 .z .z) (.n 1029 [1, 1, 0, 0, 0, 0, 0, 0, 0, 1] (.n 85414 .z .z) (.n 1026 [2, 0, 0, 0, 0, 0, 0, 0, 0, 1] (.n 313186 .z .z) (.n 1025 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1] (.n 939559 .z .z) .z .z) .z) (.n 1030 [2, 1, 0, 0, 0, 0, 0, 0, 0, 1] (.n 28471 .z .z) .z .z)) (.n 1035 [3, 0, 1, 0, 0, 0, 0, 0, 0, 1] (.n 454754 (.n 295784 (.n 184709 (.n 92354 .z .z) .z) (.n 369419 .z .z)) (.n 738839 (.n 637124 .z .z) (.n 909509 .z .z))) (.n 1034 [2, 0, 1, 0, 0, 0, 0, 0, 0, 1] (.n 887353 .z .z) .z .z) (.n 1038 [2, 1, 1, 0, 0, 0, 0, 0, 0, 1] (.n 188113 .z .z) .z .z))) (.n 1050 [2, 0, 1, 1, 0, 0, 0, 0, 0, 1] (.n 497953 .z .z) (.n 1044 [0, 1, 0, 1, 0, 0, 0, 0, 0, 1] (.n 1079323 .z .z) (.n 1042 [2, 0, 0, 1, 0, 0, 0, 0, 0, 1] (.n 5956 .z .z) (.n 1041 [1, 0, 0, 1, 0, 0, 0, 0, 0, 1] (.n 17869 .z .z) .z .z) .z) (.n 1046 [2, 1, 0, 1, 0, 0, 0, 0, 0, 1] (.n 645211 .z .z) .z .z)) (.n 1054 [2, 1, 1, 1, 0, 0, 0, 0, 0, 1] (.n 904828 .z .z) (.n 1052 [0, 1, 1, 1, 0, 0, 0, 0, 0, 1] (.n 1052086 .z .z) .z .z) (.n 1056 [0, 0, 0, 0, 1, 0, 0, 0, 0, 1] (.n 969028 .z .z) .z .z)))) (.n 1074 [2, 0, 0, 1, 1, 0, 0, 0, 0, 1] (.n 228541 .z .z) (.n 1064 [0, 0, 1, 0, 1, 0, 0, 0, 0, 1] (.n 859666 .z .z) (.n 1061 [1, 1, 0, 0, 1, 0, 0, 0, 0, 1] (.n 1032184 .z .z) (.n 1060 [0, 1, 0, 0, 1, 0, 0, 0, 0, 1] (.n 732763 .z .z) (.n 1058 [2, 0, 0, 0, 1, 0, 0, 0, 0, 1] (.n 632956 .z .z) .z .z) .z) (.n 1062 [2, 1, 0, 0, 1, 0, 0, 0, 0, 1] (.n 1131991 .z .z) .z .z)) (.n 1067 [3, 0, 1, 0, 1, 0, 0, 0, 0, 1] (.n 791909 (.n 425804 (.n 401924 .z .z) .z) (.n 803849 .z .z)) (.n 1066 [2, 0, 1, 0, 1, 0, 0, 0, 0, 1] (.n 95518 .z .z) .z .z) (.n 1073 [1, 0, 0, 1, 1, 0, 0, 0, 0, 1] (.n 685624 .z .z) .z .z))) (.n 1086 [2, 1, 1, 1, 1, 0, 0, 0, 0, 1] (.n 606178 .z .z) (.n 1078 [2, 1, 0, 1, 1, 0, 0, 0, 0, 1] (.n 880336 .z .z) (.n 1077 [1, 1, 0, 1, 1, 0, 0, 0, 0, 1] (.n 277219 .z .z) (.n 1076 [0, 1, 0, 1, 1, 0, 0, 0, 0, 1] (.n 831658 .z .z) .z .z) .z) (.n 1082 [2, 0, 1, 1, 1, 0, 0, 0, 0, 1] (.n 758488 .z .z) .z .z)) (.n 1090 [2, 0, 0, 0, 0, 1, 0, 0, 0, 1] (.n 783436 .z .z) (.n 1088 [0, 0, 0, 0, 0, 1, 0, 0, 0, 1] (.n 1141453 .z .z) .z .z) (.n 1092 [0, 1, 0, 0, 0, 1, 0, 0, 0, 1] (.n 318658 .z .z) .z .z))))) (.n 1124 [0, 1, 0, 0, 1, 1, 0, 0, 0, 1] (.n 215203 .z .z) (.n 1108 [0, 1, 0, 1, 0, 1, 0, 0, 0, 1] (.n 999523 .z .z) (.n 1102 [2, 1, 1, 0, 0, 1, 0, 0, 0, 1] (.n 229948 .z .z) (.n 1098 [2, 0, 1, 0, 0, 1, 0, 0, 0, 1] (.n 165643 .z .z) (.n 1096 [0, 0, 1, 0, 0, 1, 0, 0, 0, 1] (.n 308896 .z .z) (.n 1094 [2, 1, 0, 0, 0, 1, 0, 0, 0, 1] (.n 823336 .z .z) .z .z) .z) (.n 1100 [0, 1, 1, 0, 0, 1, 0, 0, 0, 1] (.n 887641 .z .z) .z .z)) (.n 1105 [1, 0, 0, 1, 0, 1, 0, 0, 0, 1] (.n 513199 .z .z) (.n 1104 [0, 0, 0, 1, 0, 1, 0, 0, 0, 1] (.n 357703 .z .z) .z .z) (.n 1106 [2, 0, 0, 1, 0, 1, 0, 0, 0, 1] (.n 958996 .z .z) .z .z))) (.n 1119 [3, 1, 1, 1, 0, 1, 0, 0, 0, 1] (.n 611504 (.n 41114 .z .z) (.n 896699 .z .z)) (.n 1112 [0, 0, 1, 1, 0, 1, 0, 0, 0, 1] (.n 392056 .z .z) (.n 1110 [2, 1, 0, 1, 0, 1, 0, 0, 0, 1] (.n 1161631 .z .z) (.n 1109 [1, 1, 0, 1, 0, 1, 0, 0, 0, 1] (.n 1121104 .z .z) .z .z) .z) (.n 1114 [2, 0, 1, 1, 0, 1, 0, 0, 0, 1] (.n 174883 .z .z) .z .z)) (.n 1121 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1] (.n 789079 .z .z) (.n 1120 [0, 0, 0, 0, 1, 1, 0, 0, 0, 1] (.n 3448 .z .z) .z .z) (.n 1122 [2, 0, 0, 0, 1, 1, 0, 0, 0, 1] (.n 263026 .z .z) .z .z)))) (.n 1140 [0, 1, 0, 1, 1, 1, 0, 0, 0, 1] (.n 127993 .z .z) (.n 1134 [2, 1, 1, 0, 1, 1, 0, 0, 0, 1] (.n 125668 .z .z) (.n 1131 [3, 0, 1, 0, 1, 1, 0, 0, 0, 1] (.n 821339 (.n 460784 .z .z) .z) (.n 1130 [2, 0, 1, 0, 1, 1, 0, 0, 0, 1] (.n 200458 .z .z) (.n 1126 [2, 1, 0, 0, 1, 1, 0, 0, 0, 1] (.n 23911 .z .z) .z .z) .z) (.n 1132 [0, 1, 1, 0, 1, 1, 0, 0, 0, 1] (.n 1131016 .z .z) .z .z)) (.n 1137 [1, 0, 0, 1, 1, 1, 0, 0, 0, 1] (.n 469309 .z .z) (.n 1136 [0, 0, 0, 1, 1, 1, 0, 0, 0, 1] (.n 226033 .z .z) .z .z) (.n 1138 [2, 0, 0, 1, 1, 1, 0, 0, 0, 1] (.n 156436 .z .z) .z .z))) (.n 1148 [0, 1, 1, 1, 1, 1, 0, 0, 0, 1] (.n 753196 .z .z) (.n 1144 [0, 0, 1, 1, 1, 1, 0, 0, 0, 1] (.n 11896 .z .z) (.n 1142 [2, 1, 0, 1, 1, 1, 0, 0, 0, 1] (.n 14221 .z .z) (.n 1141 [1, 1, 0, 1, 1, 1, 0, 0, 0, 1] (.n 42664 .z .z) .z .z) .z) (.n 1146 [2, 0, 1, 1, 1, 1, 0, 0, 0, 1] (.n 132643 .z .z) .z .z)) (.n 1152 [0, 0, 0, 0, 0, 0, 1, 0, 0, 1] (.n 210358 .z .z) (.n 1151 [3, 1, 1, 1, 1, 1, 0, 0, 0, 1] (.n 860564 (.n 539234 .z .z) (.n 1078469 .z .z)) .z .z) (.n 1153 [1, 0, 0, 0, 0, 0, 1, 0, 0, 1] (.n 858049 .z .z) .z .z)))))) (.n 1226 [2, 0, 1, 0, 0, 1, 1, 0, 0, 1] (.n 39088 .z .z) (.n 1188 [0, 1, 0, 0, 1, 0, 1, 0, 0, 1] (.n 354853 .z .z) (.n 1170 [2, 0, 0, 1, 0, 0, 1, 0, 0, 1] (.n 87466 .z .z) (.n 1164 [0, 1, 1, 0, 0, 0, 1, 0, 0, 1] (.n 85831 .z .z) (.n 1162 [2, 0, 1, 0, 0, 0, 1, 0, 0, 1] (.n 1155478 .z .z) (.n 1160 [0, 0, 1, 0, 0, 0, 1, 0, 0, 1] (.n 944146 .z .z) (.n 1157 [1, 1, 0, 0, 0, 0, 1, 0, 0, 1] (.n 937564 .z .z) .z .z) .z) (.n 1163 [3, 0, 1, 0, 0, 0, 1, 0, 0, 1] (.n 884219 (.n 586544 (.n 442109 (.n 221054 .z .z) .z) (.n 701474 .z .z)) (.n 1061789 (.n 941684 .z .z) (.n 1173089 .z .z))) .z .z)) (.n 1168 [0, 0, 0, 1, 0, 0, 1, 0, 0, 1] (.n 787198 .z .z) (.n 1166 [2, 1, 1, 0, 0, 0, 1, 0, 0, 1] (.n 534823 .z .z) .z .z) (.n 1169 [1, 0, 0, 1, 0, 0, 1, 0, 0, 1] (.n 262399 .z .z) .z .z))) (.n 1183 [3, 1, 1, 1, 0, 0, 1, 0, 0, 1] (.n 1029689 (.n 877484 (.n 573074 .z .z) .z) (.n 1146149 (.n 1110404 .z .z) .z)) (.n 1178 [2, 0, 1, 1, 0, 0, 1, 0, 0, 1] (.n 4603 .z .z) (.n 1174 [2, 1, 0, 1, 0, 0, 1, 0, 0, 1] (.n 652621 .z .z) (.n 1173 [1, 1, 0, 1, 0, 0, 1, 0, 0, 1] (.n 775969 .z .z) .z .z) .z) (.n 1180 [0, 1, 1, 1, 0, 0, 1, 0, 0, 1] (.n 433546 .z .z) .z .z)) (.n 1185 [1, 0, 0, 0, 1, 0, 1, 0, 0, 1] (.n 513199 .z .z) (.n 1184 [0, 0, 0, 0, 1, 0, 1, 0, 0, 1] (.n 357703 .z .z) .z .z) (.n 1186 [2, 0, 0, 0, 1, 0, 1, 0, 0, 1] (.n 958996 .z .z) .z .z)))) (.n 1206 [2, 1, 0, 1, 1, 0, 1, 0, 0, 1] (.n 683971 .z .z) (.n 1198 [2, 1, 1, 0, 1, 0, 1, 0, 0, 1] (.n 15898 .z .z) (.n 1194 [2, 0, 1, 0, 1, 0, 1, 0, 0, 1] (.n 174883 .z .z) (.n 1192 [0, 0, 1, 0, 1, 0, 1, 0, 0, 1] (.n 392056 .z .z) (.n 1189 [1, 1, 0, 0, 1, 0, 1, 0, 0, 1] (.n 906214 .z .z) .z .z) .z) (.n 1195 [3, 0, 1, 0, 1, 0, 1, 0, 0, 1] (.n 846224 (.n 507029 (.n 253514 .z .z) .z) (.n 1014059 .z .z)) .z .z)) (.n 1202 [2, 0, 0, 1, 1, 0, 1, 0, 0, 1] (.n 432316 .z .z) (.n 1201 [1, 0, 0, 1, 1, 0, 1, 0, 0, 1] (.n 115054 .z .z) .z .z) (.n 1205 [1, 1, 0, 1, 1, 0, 1, 0, 0, 1] (.n 870019 .z .z) .z .z))) (.n 1218 [2, 0, 0, 0, 0, 1, 1, 0, 0, 1] (.n 742681 .z .z) (.n 1214 [2, 1, 1, 1, 1, 0, 1, 0, 0, 1] (.n 1031278 .z .z) (.n 1210 [2, 0, 1, 1, 1, 0, 1, 0, 0, 1] (.n 707008 .z .z) (.n 1208 [0, 0, 1, 1, 1, 0, 1, 0, 0, 1] (.n 453601 .z .z) .z .z) .z) (.n 1216 [0, 0, 0, 0, 0, 1, 1, 0, 0, 1] (.n 774658 .z .z) .z .z)) (.n 1222 [2, 1, 0, 0, 0, 1, 1, 0, 0, 1] (.n 927076 .z .z) (.n 1220 [0, 1, 0, 0, 0, 1, 1, 0, 0, 1] (.n 70423 .z .z) .z .z) (.n 1224 [0, 0, 1, 0, 0, 1, 1, 0, 0, 1] (.n 351796 .z .z) .z .z))))) (.n 1258 [2, 0, 1, 0, 1, 1, 1, 0, 0, 1] (.n 475018 .z .z) (.n 1242 [2, 0, 1, 1, 0, 1, 1, 0, 0, 1] (.n 927778 .z .z) (.n 1234 [2, 0, 0, 1, 0, 1, 1, 0, 0, 1] (.n 1081261 .z .z) (.n 1232 [0, 0, 0, 1, 0, 1, 1, 0, 0, 1] (.n 276193 .z .z) (.n 1228 [0, 1, 1, 0, 0, 1, 1, 0, 0, 1] (.n 998986 .z .z) (.n 1227 [3, 0, 1, 0, 0, 1, 1, 0, 0, 1] (.n 794444 (.n 406994 .z .z) .z) .z .z) .z) (.n 1233 [1, 0, 0, 1, 0, 1, 1, 0, 0, 1] (.n 879994 .z .z) .z .z)) (.n 1237 [1, 1, 0, 1, 0, 1, 1, 0, 0, 1] (.n 1047004 .z .z) (.n 1236 [0, 1, 0, 1, 0, 1, 1, 0, 0, 1] (.n 777223 .z .z) .z .z) (.n 1238 [2, 1, 0, 1, 0, 1, 1, 0, 0, 1] (.n 742966 .z .z) .z .z))) (.n 1249 [1, 0, 0, 0, 1, 1, 1, 0, 0, 1] (.n 1074364 .z .z) (.n 1247 [3, 1, 1, 1, 0, 1, 1, 0, 0, 1] (.n 386264 (.n 98009 (.n 49004 .z .z) (.n 196019 .z .z)) (.n 615449 (.n 392039 .z .z) (.n 784079 .z .z))) (.n 1246 [2, 1, 1, 1, 0, 1, 1, 0, 0, 1] (.n 1158793 .z .z) (.n 1244 [0, 1, 1, 1, 0, 1, 1, 0, 0, 1] (.n 973981 .z .z) .z .z) .z) (.n 1248 [0, 0, 0, 0, 1, 1, 1, 0, 0, 1] (.n 859303 .z .z) .z .z)) (.n 1254 [2, 1, 0, 0, 1, 1, 1, 0, 0, 1] (.n 820486 .z .z) (.n 1252 [0, 1, 0, 0, 1, 1, 1, 0, 0, 1] (.n 293008 .z .z) .z .z) (.n 1256 [0, 0, 1, 0, 1, 1, 1, 0, 0, 1] (.n 729481 .z .z) .z .z)))) (.n 1270 [2, 1, 0, 1, 1, 1, 1, 0, 0, 1] (.n 1062736 .z .z) (.n 1265 [1, 0, 0, 1, 1, 1, 1, 0, 0, 1] (.n 795349 .z .z) (.n 1262 [2, 1, 1, 0, 1, 1, 1, 0, 0, 1] (.n 43183 .z .z) (.n 1260 [0, 1, 1, 0, 1, 1, 1, 0, 0, 1] (.n 388651 .z .z) (.n 1259 [3, 0, 1, 0, 1, 1, 1, 0, 0, 1] (.n 158339 (.n 79169 (.n 39584 .z .z) .z) (.n 610739 (.n 305369 .z .z) .z)) .z .z) .z) (.n 1264 [0, 0, 0, 1, 1, 1, 1, 0, 0, 1] (.n 22258 .z .z) .z .z)) (.n 1268 [0, 1, 0, 1, 1, 1, 1, 0, 0, 1] (.n 109468 .z .z) (.n 1266 [2, 0, 0, 1, 1, 1, 1, 0, 0, 1] (.n 1053046 .z .z) .z .z) (.n 1269 [1, 1, 0, 1, 1, 1, 1, 0, 0, 1] (.n 824419 .z .z) .z .z))) (.n 1278 [2, 1, 1, 1, 1, 1, 1, 0, 0, 1] (.n 989008 .z .z) (.n 1274 [2, 0, 1, 1, 1, 1, 1, 0, 0, 1] (.n 242038 .z .z) (.n 1272 [0, 0, 1, 1, 1, 1, 1, 0, 0, 1] (.n 996451 .z .z) .z .z) (.n 1276 [0, 1, 1, 1, 1, 1, 1, 0, 0, 1] (.n 627811 .z .z) .z .z)) (.n 1281 [1, 0, 0, 0, 0, 0, 0, 1, 0, 1] (.n 585304 .z .z) (.n 1280 [0, 0, 0, 0, 0, 0, 0, 1, 0, 1] (.n 574018 .z .z) .z .z) (.n 1282 [2, 0, 0, 0, 0, 0, 0, 1, 0, 1] (.n 589066 .z .z) .z .z)))))))

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 1410 [2, 0, 0, 0, 0, 0, 1, 1, 0, 1] (.n 874351 .z .z) (.n 1349 [1, 1, 0, 0, 0, 1, 0, 1, 0, 1] (.n 400909 .z .z) (.n 1314 [2, 0, 0, 0, 1, 0, 0, 1, 0, 1] (.n 1140826 .z .z) (.n 1300 [0, 1, 0, 1, 0, 0, 0, 1, 0, 1] (.n 402163 .z .z) (.n 1294 [2, 1, 1, 0, 0, 0, 0, 1, 0, 1] (.n 1122508 .z .z) (.n 1290 [2, 0, 1, 0, 0, 0, 0, 1, 0, 1] (.n 528643 .z .z) (.n 1288 [0, 0, 1, 0, 0, 0, 0, 1, 0, 1] (.n 30211 .z .z) (.n 1286 [2, 1, 0, 0, 0, 0, 0, 1, 0, 1] (.n 53551 .z .z) .z .z) .z) (.n 1291 [3, 0, 1, 0, 0, 0, 0, 1, 0, 1] (.n 570179 (.n 285089 (.n 165554 (.n 142544 .z .z) .z) (.n 331109 .z .z)) (.n 673724 (.n 662219 .z .z) (.n 927809 .z .z))) .z .z)) (.n 1297 [1, 0, 0, 1, 0, 0, 0, 1, 0, 1] (.n 1080634 .z .z) (.n 1296 [0, 0, 0, 1, 0, 0, 0, 1, 0, 1] (.n 878113 .z .z) .z .z) (.n 1298 [2, 0, 0, 1, 0, 0, 0, 1, 0, 1] (.n 360211 .z .z) .z .z))) (.n 1308 [0, 1, 1, 1, 0, 0, 0, 1, 0, 1] (.n 332191 .z .z) (.n 1304 [0, 0, 1, 1, 0, 0, 0, 1, 0, 1] (.n 108421 .z .z) (.n 1302 [2, 1, 0, 1, 0, 0, 0, 1, 0, 1] (.n 569971 .z .z) (.n 1301 [1, 1, 0, 1, 0, 0, 0, 1, 0, 1] (.n 528019 .z .z) .z .z) .z) (.n 1306 [2, 0, 1, 1, 0, 0, 0, 1, 0, 1] (.n 143368 .z .z) .z .z)) (.n 1312 [0, 0, 0, 0, 1, 0, 0, 1, 0, 1] (.n 812278 .z .z) (.n 1310 [2, 1, 1, 1, 0, 0, 0, 1, 0, 1] (.n 1087483 .z .z) .z .z) (.n 1313 [1, 0, 0, 0, 1, 0, 0, 1, 0, 1] (.n 1058689 .z .z) .z .z)))) (.n 1330 [2, 0, 0, 1, 1, 0, 0, 1, 0, 1] (.n 1068721 .z .z) (.n 1322 [2, 0, 1, 0, 1, 0, 0, 1, 0, 1] (.n 744298 .z .z) (.n 1318 [2, 1, 0, 0, 1, 0, 0, 1, 0, 1] (.n 103711 .z .z) (.n 1317 [1, 1, 0, 0, 1, 0, 0, 1, 0, 1] (.n 311134 .z .z) (.n 1316 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1] (.n 933403 .z .z) .z .z) .z) (.n 1320 [0, 0, 1, 0, 1, 0, 0, 1, 0, 1] (.n 789211 .z .z) .z .z)) (.n 1326 [2, 1, 1, 0, 1, 0, 0, 1, 0, 1] (.n 67663 .z .z) (.n 1323 [3, 0, 1, 0, 1, 0, 0, 1, 0, 1] (.n 124049 (.n 62024 .z .z) (.n 248099 .z .z)) .z .z) (.n 1328 [0, 0, 0, 1, 1, 0, 0, 1, 0, 1] (.n 163333 .z .z) .z .z))) (.n 1342 [2, 1, 1, 1, 1, 0, 0, 1, 0, 1] (.n 1017358 .z .z) (.n 1336 [0, 0, 1, 1, 1, 0, 0, 1, 0, 1] (.n 257416 .z .z) (.n 1334 [2, 1, 0, 1, 1, 0, 0, 1, 0, 1] (.n 419491 .z .z) (.n 1333 [1, 1, 0, 1, 1, 0, 0, 1, 0, 1] (.n 76579 .z .z) .z .z) .z) (.n 1340 [0, 1, 1, 1, 1, 0, 0, 1, 0, 1] (.n 882961 .z .z) .z .z)) (.n 1345 [1, 0, 0, 0, 0, 1, 0, 1, 0, 1] (.n 864319 .z .z) (.n 1344 [0, 0, 0, 0, 0, 1, 0, 1, 0, 1] (.n 229168 .z .z) .z .z) (.n 1348 [0, 1, 0, 0, 0, 1, 0, 1, 0, 1] (.n 20833 .z .z) .z .z))))) (.n 1380 [0, 1, 0, 0, 1, 1, 0, 1, 0, 1] (.n 607078 .z .z) (.n 1364 [0, 1, 0, 1, 0, 1, 0, 1, 0, 1] (.n 711103 .z .z) (.n 1356 [0, 1, 1, 0, 0, 1, 0, 1, 0, 1] (.n 1120786 .z .z) (.n 1354 [2, 0, 1, 0, 0, 1, 0, 1, 0, 1] (.n 450598 .z .z) (.n 1352 [0, 0, 1, 0, 0, 1, 0, 1, 0, 1] (.n 509701 .z .z) (.n 1350 [2, 1, 0, 0, 0, 1, 0, 1, 0, 1] (.n 133636 .z .z) .z .z) .z) (.n 1355 [3, 0, 1, 0, 0, 1, 0, 1, 0, 1] (.n 469064 (.n 206369 (.n 103184 .z .z) (.n 412739 .z .z)) (.n 825479 (.n 642539 .z .z) (.n 938129 .z .z))) .z .z)) (.n 1361 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1] (.n 243589 .z .z) (.n 1360 [0, 0, 0, 1, 0, 1, 0, 1, 0, 1] (.n 730768 .z .z) .z .z) (.n 1362 [2, 0, 0, 1, 0, 1, 0, 1, 0, 1] (.n 81196 .z .z) .z .z))) (.n 1372 [0, 1, 1, 1, 0, 1, 0, 1, 0, 1] (.n 37426 .z .z) (.n 1368 [0, 0, 1, 1, 0, 1, 0, 1, 0, 1] (.n 411691 .z .z) (.n 1366 [2, 1, 0, 1, 0, 1, 0, 1, 0, 1] (.n 866941 .z .z) (.n 1365 [1, 1, 0, 1, 0, 1, 0, 1, 0, 1] (.n 237034 .z .z) .z .z) .z) (.n 1370 [2, 0, 1, 1, 0, 1, 0, 1, 0, 1] (.n 439708 .z .z) .z .z)) (.n 1376 [0, 0, 0, 0, 1, 1, 0, 1, 0, 1] (.n 768388 .z .z) (.n 1375 [3, 1, 1, 1, 0, 1, 0, 1, 0, 1] (.n 264029 (.n 132014 .z .z) (.n 656954 .z .z)) .z .z) (.n 1377 [1, 0, 0, 0, 1, 1, 0, 1, 0, 1] (.n 256129 .z .z) .z .z)))) (.n 1396 [0, 1, 0, 1, 1, 1, 0, 1, 0, 1] (.n 134263 .z .z) (.n 1390 [2, 1, 1, 0, 1, 1, 0, 1, 0, 1] (.n 1054123 .z .z) (.n 1387 [3, 0, 1, 0, 1, 1, 0, 1, 0, 1] (.n 635534 (.n 178349 (.n 89174 .z .z) (.n 356699 .z .z)) (.n 908714 (.n 713399 .z .z) .z)) (.n 1384 [0, 0, 1, 0, 1, 1, 0, 1, 0, 1] (.n 351466 .z .z) (.n 1381 [1, 1, 0, 0, 1, 1, 0, 1, 0, 1] (.n 990289 .z .z) .z .z) .z) (.n 1388 [0, 1, 1, 0, 1, 1, 0, 1, 0, 1] (.n 31951 .z .z) .z .z)) (.n 1393 [1, 0, 0, 1, 1, 1, 0, 1, 0, 1] (.n 886264 .z .z) (.n 1392 [0, 0, 0, 1, 1, 1, 0, 1, 0, 1] (.n 295003 .z .z) .z .z) (.n 1394 [2, 0, 0, 1, 1, 1, 0, 1, 0, 1] (.n 689386 .z .z) .z .z))) (.n 1404 [0, 1, 1, 1, 1, 1, 0, 1, 0, 1] (.n 753526 .z .z) (.n 1398 [2, 1, 0, 1, 1, 1, 0, 1, 0, 1] (.n 277561 .z .z) (.n 1397 [1, 1, 0, 1, 1, 1, 0, 1, 0, 1] (.n 832684 .z .z) .z .z) (.n 1400 [0, 0, 1, 1, 1, 1, 0, 1, 0, 1] (.n 15526 .z .z) .z .z)) (.n 1408 [0, 0, 0, 0, 0, 0, 1, 1, 0, 1] (.n 777793 .z .z) (.n 1407 [3, 1, 1, 1, 1, 1, 0, 1, 0, 1] (.n 772064 (.n 488489 .z .z) (.n 976979 .z .z)) .z .z) (.n 1409 [1, 0, 0, 0, 0, 0, 1, 1, 0, 1] (.n 259264 .z .z) .z .z)))))) (.n 1476 [0, 1, 0, 0, 0, 1, 1, 1, 0, 1] (.n 424678 .z .z) (.n 1444 [0, 1, 0, 0, 1, 0, 1, 1, 0, 1] (.n 66433 .z .z) (.n 1429 [1, 1, 0, 1, 0, 0, 1, 1, 0, 1] (.n 509494 .z .z) (.n 1422 [2, 1, 1, 0, 0, 0, 1, 1, 0, 1] (.n 875053 .z .z) (.n 1418 [2, 0, 1, 0, 0, 0, 1, 1, 0, 1] (.n 170428 .z .z) (.n 1416 [0, 0, 1, 0, 0, 0, 1, 1, 0, 1] (.n 351961 .z .z) (.n 1412 [0, 1, 0, 0, 0, 0, 1, 1, 0, 1] (.n 715378 .z .z) .z .z) .z) (.n 1419 [3, 0, 1, 0, 0, 0, 1, 1, 0, 1] (.n 678014 (.n 348269 (.n 211184 (.n 174134 .z .z) .z) (.n 422369 .z .z)) (.n 929954 (.n 844739 (.n 696539 .z .z) .z) (.n 1055924 .z .z))) .z .z)) (.n 1425 [1, 0, 0, 1, 0, 0, 1, 1, 0, 1] (.n 876859 .z .z) (.n 1424 [0, 0, 0, 1, 0, 0, 1, 1, 0, 1] (.n 266788 .z .z) .z .z) (.n 1426 [2, 0, 0, 1, 0, 0, 1, 1, 0, 1] (.n 686251 .z .z) .z .z))) (.n 1439 [3, 1, 1, 1, 0, 0, 1, 1, 0, 1] (.n 85919 .z .z) (.n 1434 [2, 0, 1, 1, 0, 0, 1, 1, 0, 1] (.n 471553 .z .z) (.n 1432 [0, 0, 1, 1, 0, 0, 1, 1, 0, 1] (.n 698296 .z .z) (.n 1430 [2, 1, 0, 1, 0, 0, 1, 1, 0, 1] (.n 169831 .z .z) .z .z) .z) (.n 1438 [2, 1, 1, 1, 0, 0, 1, 1, 0, 1] (.n 257758 .z .z) .z .z)) (.n 1441 [1, 0, 0, 0, 1, 0, 1, 1, 0, 1] (.n 243589 .z .z) (.n 1440 [0, 0, 0, 0, 1, 0, 1, 1, 0, 1] (.n 730768 .z .z) .z .z) (.n 1442 [2, 0, 0, 0, 1, 0, 1, 1, 0, 1] (.n 81196 .z .z) .z .z)))) (.n 1461 [1, 1, 0, 1, 1, 0, 1, 1, 0, 1] (.n 1158439 .z .z) (.n 1452 [0, 1, 1, 0, 1, 0, 1, 1, 0, 1] (.n 252316 .z .z) (.n 1450 [2, 0, 1, 0, 1, 0, 1, 1, 0, 1] (.n 439708 .z .z) (.n 1448 [0, 0, 1, 0, 1, 0, 1, 1, 0, 1] (.n 411691 .z .z) (.n 1445 [1, 1, 0, 0, 1, 0, 1, 1, 0, 1] (.n 22144 .z .z) .z .z) .z) (.n 1451 [3, 0, 1, 0, 1, 0, 1, 1, 0, 1] (.n 934499 (.n 467249 .z .z) .z) .z .z)) (.n 1456 [0, 0, 0, 1, 1, 0, 1, 1, 0, 1] (.n 407863 .z .z) (.n 1454 [2, 1, 1, 0, 1, 0, 1, 1, 0, 1] (.n 684643 .z .z) .z .z) (.n 1458 [2, 0, 0, 1, 1, 0, 1, 1, 0, 1] (.n 701926 .z .z) .z .z))) (.n 1470 [2, 1, 1, 1, 1, 0, 1, 1, 0, 1] (.n 393553 .z .z) (.n 1466 [2, 0, 1, 1, 1, 0, 1, 1, 0, 1] (.n 783403 .z .z) (.n 1464 [0, 0, 1, 1, 1, 0, 1, 1, 0, 1] (.n 1141156 .z .z) (.n 1462 [2, 1, 0, 1, 1, 0, 1, 1, 0, 1] (.n 386146 .z .z) .z .z) .z) (.n 1468 [0, 1, 1, 1, 1, 0, 1, 1, 0, 1] (.n 1178191 .z .z) .z .z)) (.n 1472 [0, 0, 0, 0, 0, 1, 1, 1, 0, 1] (.n 1125778 .z .z) (.n 1471 [3, 1, 1, 1, 1, 0, 1, 1, 0, 1] (.n 525149 .z .z) .z .z) (.n 1473 [1, 0, 0, 0, 0, 1, 1, 1, 0, 1] (.n 375259 .z .z) .z .z))))) (.n 1512 [0, 0, 1, 0, 1, 1, 1, 1, 0, 1] (.n 1153696 .z .z) (.n 1494 [2, 1, 0, 1, 0, 1, 1, 1, 0, 1] (.n 1018846 .z .z) (.n 1488 [0, 0, 0, 1, 0, 1, 1, 1, 0, 1] (.n 404728 .z .z) (.n 1483 [3, 0, 1, 0, 0, 1, 1, 1, 0, 1] (.n 339809 (.n 177344 (.n 169904 .z .z) (.n 337949 .z .z)) (.n 675899 (.n 354689 .z .z) (.n 679619 .z .z))) (.n 1480 [0, 0, 1, 0, 0, 1, 1, 1, 0, 1] (.n 121456 .z .z) (.n 1478 [2, 1, 0, 0, 0, 1, 1, 1, 0, 1] (.n 441151 .z .z) .z .z) .z) (.n 1484 [0, 1, 1, 0, 0, 1, 1, 1, 0, 1] (.n 333376 .z .z) .z .z)) (.n 1492 [0, 1, 0, 1, 0, 1, 1, 1, 0, 1] (.n 896353 .z .z) (.n 1489 [1, 0, 0, 1, 0, 1, 1, 1, 0, 1] (.n 528874 .z .z) .z .z) (.n 1493 [1, 1, 0, 1, 0, 1, 1, 1, 0, 1] (.n 692749 .z .z) .z .z))) (.n 1504 [0, 0, 0, 0, 1, 1, 1, 1, 0, 1] (.n 646123 .z .z) (.n 1502 [2, 1, 1, 1, 0, 1, 1, 1, 0, 1] (.n 178033 .z .z) (.n 1500 [0, 1, 1, 1, 0, 1, 1, 1, 0, 1] (.n 420406 .z .z) (.n 1496 [0, 0, 1, 1, 0, 1, 1, 1, 0, 1] (.n 1078786 .z .z) .z .z) .z) (.n 1503 [3, 1, 1, 1, 0, 1, 1, 1, 0, 1] (.n 1014584 (.n 847274 .z .z) (.n 1098239 .z .z)) .z .z)) (.n 1506 [2, 0, 0, 0, 1, 1, 1, 1, 0, 1] (.n 71791 .z .z) (.n 1505 [1, 0, 0, 0, 1, 1, 1, 1, 0, 1] (.n 215374 .z .z) .z .z) (.n 1508 [0, 1, 0, 0, 1, 1, 1, 1, 0, 1] (.n 1133188 .z .z) .z .z)))) (.n 1525 [1, 1, 0, 1, 1, 1, 1, 1, 0, 1] (.n 1166134 .z .z) (.n 1520 [0, 0, 0, 1, 1, 1, 1, 1, 0, 1] (.n 661798 .z .z) (.n 1516 [0, 1, 1, 0, 1, 1, 1, 1, 0, 1] (.n 1179331 .z .z) (.n 1515 [3, 0, 1, 0, 1, 1, 1, 1, 0, 1] (.n 995594 (.n 567659 (.n 436694 .z .z) (.n 809294 .z .z)) (.n 1135319 (.n 1088744 .z .z) .z)) (.n 1514 [2, 0, 1, 0, 1, 1, 1, 1, 0, 1] (.n 128188 .z .z) .z .z) .z) (.n 1518 [2, 1, 1, 0, 1, 1, 1, 1, 0, 1] (.n 656323 .z .z) .z .z)) (.n 1522 [2, 0, 0, 1, 1, 1, 1, 1, 0, 1] (.n 730141 .z .z) (.n 1521 [1, 0, 0, 1, 1, 1, 1, 1, 0, 1] (.n 1008529 .z .z) .z .z) (.n 1524 [0, 1, 0, 1, 1, 1, 1, 1, 0, 1] (.n 1134613 .z .z) .z .z))) (.n 1534 [2, 1, 1, 1, 1, 1, 1, 1, 0, 1] (.n 82663 .z .z) (.n 1528 [0, 0, 1, 1, 1, 1, 1, 1, 0, 1] (.n 1092316 .z .z) (.n 1526 [2, 1, 0, 1, 1, 1, 1, 1, 0, 1] (.n 388711 .z .z) .z .z) (.n 1532 [0, 1, 1, 1, 1, 1, 1, 1, 0, 1] (.n 743971 .z .z) .z .z)) (.n 1537 [1, 0, 0, 0, 0, 0, 0, 0, 1, 1] (.n 441094 .z .z) (.n 1535 [3, 1, 1, 1, 1, 1, 1, 1, 0, 1] (.n 604724 (.n 27554 .z .z) (.n 893309 .z .z)) .z .z) (.n 1538 [2, 0, 0, 0, 0, 0, 0, 0, 1, 1] (.n 147031 .z .z) .z .z)))))))

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 1665 [1, 0, 0, 0, 0, 0, 1, 0, 1, 1] (.n 318829 .z .z) (.n 1604 [0, 1, 0, 0, 0, 1, 0, 0, 1, 1] (.n 1102408 .z .z) (.n 1570 [2, 0, 0, 0, 1, 0, 0, 0, 1, 1] (.n 353941 .z .z) (.n 1554 [2, 0, 0, 1, 0, 0, 0, 0, 1, 1] (.n 504421 .z .z) (.n 1547 [3, 0, 1, 0, 0, 0, 0, 0, 1, 1] (.n 311669 (.n 155834 (.n 64784 .z .z) .z) (.n 668864 (.n 623339 .z .z) .z)) (.n 1544 [0, 0, 1, 0, 0, 0, 0, 0, 1, 1] (.n 567286 .z .z) (.n 1542 [2, 1, 0, 0, 0, 0, 0, 0, 1, 1] (.n 335701 .z .z) (.n 1541 [1, 1, 0, 0, 0, 0, 0, 0, 1, 1] (.n 1007104 .z .z) .z .z) .z) (.n 1546 [2, 0, 1, 0, 0, 0, 0, 0, 1, 1] (.n 194353 .z .z) .z .z)) (.n 1552 [0, 0, 0, 1, 0, 0, 0, 0, 1, 1] (.n 994108 .z .z) (.n 1550 [2, 1, 1, 0, 0, 0, 0, 0, 1, 1] (.n 17668 .z .z) .z .z) (.n 1553 [1, 0, 0, 1, 0, 0, 0, 0, 1, 1] (.n 331369 .z .z) .z .z))) (.n 1562 [2, 0, 1, 1, 0, 0, 0, 0, 1, 1] (.n 773008 .z .z) (.n 1558 [2, 1, 0, 1, 0, 0, 0, 0, 1, 1] (.n 905416 .z .z) (.n 1557 [1, 1, 0, 1, 0, 0, 0, 0, 1, 1] (.n 352459 .z .z) (.n 1556 [0, 1, 0, 1, 0, 0, 0, 0, 1, 1] (.n 1057378 .z .z) .z .z) .z) (.n 1560 [0, 0, 1, 1, 0, 0, 0, 0, 1, 1] (.n 1047601 .z .z) .z .z)) (.n 1568 [0, 0, 0, 0, 1, 0, 0, 0, 1, 1] (.n 821683 .z .z) (.n 1566 [2, 1, 1, 1, 0, 0, 0, 0, 1, 1] (.n 607498 .z .z) .z .z) (.n 1569 [1, 0, 0, 0, 1, 0, 0, 0, 1, 1] (.n 1061824 .z .z) .z .z)))) (.n 1588 [0, 1, 0, 1, 1, 0, 0, 0, 1, 1] (.n 549508 .z .z) (.n 1582 [2, 1, 1, 0, 1, 0, 0, 0, 1, 1] (.n 578503 .z .z) (.n 1576 [0, 0, 1, 0, 1, 0, 0, 0, 1, 1] (.n 540886 .z .z) (.n 1574 [2, 1, 0, 0, 1, 0, 0, 0, 1, 1] (.n 354511 .z .z) (.n 1573 [1, 1, 0, 0, 1, 0, 0, 0, 1, 1] (.n 1063534 .z .z) .z .z) .z) (.n 1578 [2, 0, 1, 0, 1, 0, 0, 0, 1, 1] (.n 454063 .z .z) .z .z)) (.n 1585 [1, 0, 0, 1, 1, 0, 0, 0, 1, 1] (.n 832969 .z .z) (.n 1584 [0, 0, 0, 1, 1, 0, 0, 0, 1, 1] (.n 135118 .z .z) .z .z) (.n 1586 [2, 0, 0, 1, 1, 0, 0, 0, 1, 1] (.n 1065586 .z .z) .z .z))) (.n 1598 [2, 1, 1, 1, 1, 0, 0, 0, 1, 1] (.n 44683 .z .z) (.n 1594 [2, 0, 1, 1, 1, 0, 0, 0, 1, 1] (.n 491518 .z .z) (.n 1590 [2, 1, 0, 1, 1, 0, 0, 0, 1, 1] (.n 848986 .z .z) (.n 1589 [1, 1, 0, 1, 1, 0, 0, 0, 1, 1] (.n 183169 .z .z) .z .z) .z) (.n 1596 [0, 1, 1, 1, 1, 0, 0, 0, 1, 1] (.n 402151 .z .z) .z .z)) (.n 1601 [1, 0, 0, 0, 0, 1, 0, 0, 1, 1] (.n 102514 .z .z) (.n 1600 [0, 0, 0, 0, 0, 1, 0, 0, 1, 1] (.n 307543 .z .z) .z .z) (.n 1602 [2, 0, 0, 0, 0, 1, 0, 0, 1, 1] (.n 34171 .z .z) .z .z))))) (.n 1637 [1, 1, 0, 0, 1, 1, 0, 0, 1, 1] (.n 391504 .z .z) (.n 1621 [1, 1, 0, 1, 0, 1, 0, 0, 1, 1] (.n 337354 .z .z) (.n 1612 [0, 1, 1, 0, 0, 1, 0, 0, 1, 1] (.n 431251 .z .z) (.n 1608 [0, 0, 1, 0, 0, 1, 0, 0, 1, 1] (.n 16186 .z .z) (.n 1606 [2, 1, 0, 0, 0, 1, 0, 0, 1, 1] (.n 647776 .z .z) (.n 1605 [1, 1, 0, 0, 0, 1, 0, 0, 1, 1] (.n 761434 .z .z) .z .z) .z) (.n 1611 [3, 0, 1, 0, 0, 1, 0, 0, 1, 1] (.n 599 .z .z) .z .z)) (.n 1616 [0, 0, 0, 1, 0, 1, 0, 0, 1, 1] (.n 495643 .z .z) (.n 1614 [2, 1, 1, 0, 0, 1, 0, 0, 1, 1] (.n 967168 .z .z) .z .z) (.n 1617 [1, 0, 0, 1, 0, 1, 0, 0, 1, 1] (.n 165214 .z .z) .z .z))) (.n 1631 [3, 1, 1, 1, 0, 1, 0, 0, 1, 1] (.n 553919 (.n 276959 .z .z) (.n 1107839 .z .z)) (.n 1626 [2, 0, 1, 1, 0, 1, 0, 0, 1, 1] (.n 1101853 .z .z) (.n 1624 [0, 0, 1, 1, 0, 1, 0, 0, 1, 1] (.n 461521 .z .z) (.n 1622 [2, 1, 0, 1, 0, 1, 0, 0, 1, 1] (.n 506416 .z .z) .z .z) .z) (.n 1628 [0, 1, 1, 1, 0, 1, 0, 0, 1, 1] (.n 364291 .z .z) .z .z)) (.n 1634 [2, 0, 0, 0, 1, 1, 0, 0, 1, 1] (.n 253621 .z .z) (.n 1632 [0, 0, 0, 0, 1, 1, 0, 0, 1, 1] (.n 1100698 .z .z) .z .z) (.n 1636 [0, 1, 0, 0, 1, 1, 0, 0, 1, 1] (.n 1174513 .z .z) .z .z)))) (.n 1650 [2, 0, 0, 1, 1, 1, 0, 0, 1, 1] (.n 184651 .z .z) (.n 1644 [0, 1, 1, 0, 1, 1, 0, 0, 1, 1] (.n 808276 .z .z) (.n 1642 [2, 0, 1, 0, 1, 1, 0, 0, 1, 1] (.n 199963 .z .z) (.n 1640 [0, 0, 1, 0, 1, 1, 0, 0, 1, 1] (.n 617776 .z .z) (.n 1638 [2, 1, 0, 0, 1, 1, 0, 0, 1, 1] (.n 130501 .z .z) .z .z) .z) (.n 1643 [3, 0, 1, 0, 1, 1, 0, 0, 1, 1] (.n 460619 (.n 230309 .z .z) .z) .z .z)) (.n 1648 [0, 0, 0, 1, 1, 1, 0, 0, 1, 1] (.n 479968 .z .z) (.n 1646 [2, 1, 1, 0, 1, 1, 0, 0, 1, 1] (.n 877738 .z .z) .z .z) (.n 1649 [1, 0, 0, 1, 1, 1, 0, 0, 1, 1] (.n 553954 .z .z) .z .z))) (.n 1656 [0, 0, 1, 1, 1, 1, 0, 0, 1, 1] (.n 958336 .z .z) (.n 1653 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1] (.n 265249 .z .z) (.n 1652 [0, 1, 0, 1, 1, 1, 0, 0, 1, 1] (.n 795748 .z .z) .z .z) (.n 1654 [2, 1, 0, 1, 1, 1, 0, 0, 1, 1] (.n 876346 .z .z) .z .z)) (.n 1660 [0, 1, 1, 1, 1, 1, 0, 0, 1, 1] (.n 1161571 .z .z) (.n 1658 [2, 0, 1, 1, 1, 1, 0, 0, 1, 1] (.n 631768 .z .z) .z .z) (.n 1663 [3, 1, 1, 1, 1, 1, 0, 0, 1, 1] (.n 699629 (.n 349814 .z .z) (.n 765854 .z .z)) .z .z)))))) (.n 1730 [2, 0, 0, 0, 0, 1, 1, 0, 1, 1] (.n 563986 .z .z) (.n 1696 [0, 0, 0, 0, 1, 0, 1, 0, 1, 1] (.n 495643 .z .z) (.n 1681 [1, 0, 0, 1, 0, 0, 1, 0, 1, 1] (.n 698164 .z .z) (.n 1674 [2, 0, 1, 0, 0, 0, 1, 0, 1, 1] (.n 689848 .z .z) (.n 1669 [1, 1, 0, 0, 0, 0, 1, 0, 1, 1] (.n 351319 .z .z) (.n 1668 [0, 1, 0, 0, 0, 0, 1, 0, 1, 1] (.n 1053958 .z .z) (.n 1666 [2, 0, 0, 0, 0, 0, 1, 0, 1, 1] (.n 106276 .z .z) .z .z) .z) (.n 1672 [0, 0, 1, 0, 0, 0, 1, 0, 1, 1] (.n 299161 .z .z) .z .z)) (.n 1678 [2, 1, 1, 0, 0, 0, 1, 0, 1, 1] (.n 814828 .z .z) (.n 1675 [3, 0, 1, 0, 0, 0, 1, 0, 1, 1] (.n 648434 (.n 229949 (.n 114974 .z .z) .z) (.n 1048529 (.n 915164 .z .z) .z)) .z .z) (.n 1680 [0, 0, 0, 1, 0, 0, 1, 0, 1, 1] (.n 912598 .z .z) .z .z))) (.n 1690 [2, 0, 1, 1, 0, 0, 1, 0, 1, 1] (.n 1090468 .z .z) (.n 1686 [2, 1, 0, 1, 0, 0, 1, 0, 1, 1] (.n 56971 .z .z) (.n 1685 [1, 1, 0, 1, 0, 0, 1, 0, 1, 1] (.n 170914 .z .z) (.n 1682 [2, 0, 0, 1, 0, 0, 1, 0, 1, 1] (.n 626686 .z .z) .z .z) .z) (.n 1688 [0, 0, 1, 1, 0, 0, 1, 0, 1, 1] (.n 359056 .z .z) .z .z)) (.n 1694 [2, 1, 1, 1, 0, 0, 1, 0, 1, 1] (.n 314023 .z .z) (.n 1692 [0, 1, 1, 1, 0, 0, 1, 0, 1, 1] (.n 462421 .z .z) .z .z) (.n 1695 [3, 1, 1, 1, 0, 0, 1, 0, 1, 1] (.n 1037249 (.n 892604 .z .z) .z) .z .z)))) (.n 1714 [2, 0, 0, 1, 1, 0, 1, 0, 1, 1] (.n 780301 .z .z) (.n 1707 [3, 0, 1, 0, 1, 0, 1, 0, 1, 1] (.n 688604 (.n 390629 (.n 380624 (.n 195314 .z .z) .z) (.n 467624 .z .z)) (.n 781259 (.n 761249 .z .z) (.n 935249 .z .z))) (.n 1704 [0, 0, 1, 0, 1, 0, 1, 0, 1, 1] (.n 461521 .z .z) (.n 1701 [1, 1, 0, 0, 1, 0, 1, 0, 1, 1] (.n 122464 .z .z) (.n 1697 [1, 0, 0, 0, 1, 0, 1, 0, 1, 1] (.n 165214 .z .z) .z .z) .z) (.n 1706 [2, 0, 1, 0, 1, 0, 1, 0, 1, 1] (.n 1101853 .z .z) .z .z)) (.n 1712 [0, 0, 0, 1, 1, 0, 1, 0, 1, 1] (.n 1113238 .z .z) (.n 1708 [0, 1, 1, 0, 1, 0, 1, 0, 1, 1] (.n 579181 .z .z) .z .z) (.n 1713 [1, 0, 0, 1, 1, 0, 1, 0, 1, 1] (.n 1159009 .z .z) .z .z))) (.n 1726 [2, 1, 1, 1, 1, 0, 1, 0, 1, 1] (.n 761503 .z .z) (.n 1722 [2, 0, 1, 1, 1, 0, 1, 0, 1, 1] (.n 103273 .z .z) (.n 1718 [2, 1, 0, 1, 1, 0, 1, 0, 1, 1] (.n 285826 .z .z) (.n 1717 [1, 1, 0, 1, 1, 0, 1, 0, 1, 1] (.n 857479 .z .z) .z .z) .z) (.n 1724 [0, 1, 1, 1, 1, 0, 1, 0, 1, 1] (.n 944056 .z .z) .z .z)) (.n 1728 [0, 0, 0, 0, 0, 1, 1, 0, 1, 1] (.n 348298 .z .z) (.n 1727 [3, 1, 1, 1, 1, 0, 1, 0, 1, 1] (.n 1025399 (.n 868904 (.n 555914 .z .z) .z) (.n 1111829 (.n 1041764 .z .z) .z)) .z .z) (.n 1729 [1, 0, 0, 0, 0, 1, 1, 0, 1, 1] (.n 510064 .z .z) .z .z))))) (.n 1762 [2, 0, 0, 0, 1, 1, 1, 0, 1, 1] (.n 987211 .z .z) (.n 1746 [2, 0, 0, 1, 0, 1, 1, 0, 1, 1] (.n 435451 .z .z) (.n 1740 [0, 1, 1, 0, 0, 1, 1, 0, 1, 1] (.n 1087426 .z .z) (.n 1736 [0, 0, 1, 0, 0, 1, 1, 0, 1, 1] (.n 142741 .z .z) (.n 1734 [2, 1, 0, 0, 0, 1, 1, 0, 1, 1] (.n 588496 .z .z) (.n 1732 [0, 1, 0, 0, 0, 1, 1, 0, 1, 1] (.n 568888 .z .z) .z .z) .z) (.n 1738 [2, 0, 1, 0, 0, 1, 1, 0, 1, 1] (.n 278503 .z .z) .z .z)) (.n 1744 [0, 0, 0, 1, 0, 1, 1, 0, 1, 1] (.n 373378 .z .z) (.n 1742 [2, 1, 1, 0, 0, 1, 1, 0, 1, 1] (.n 777433 .z .z) .z .z) (.n 1745 [1, 0, 0, 1, 0, 1, 1, 0, 1, 1] (.n 124459 .z .z) .z .z))) (.n 1756 [0, 1, 1, 1, 0, 1, 1, 0, 1, 1] (.n 833071 .z .z) (.n 1752 [0, 0, 1, 1, 0, 1, 1, 0, 1, 1] (.n 890521 .z .z) (.n 1750 [2, 1, 0, 1, 0, 1, 1, 0, 1, 1] (.n 576811 .z .z) (.n 1749 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1] (.n 548539 .z .z) .z .z) .z) (.n 1754 [2, 0, 1, 1, 0, 1, 1, 0, 1, 1] (.n 1018198 .z .z) .z .z)) (.n 1759 [3, 1, 1, 1, 0, 1, 1, 0, 1, 1] (.n 894134 (.n 606374 (.n 30854 .z .z) .z) (.n 1109954 (.n 1038014 .z .z) .z)) (.n 1758 [2, 1, 1, 1, 0, 1, 1, 0, 1, 1] (.n 92563 .z .z) .z .z) (.n 1760 [0, 0, 0, 0, 1, 1, 1, 0, 1, 1] (.n 611638 .z .z) .z .z)))) (.n 1780 [0, 1, 0, 1, 1, 1, 1, 0, 1, 1] (.n 1144018 .z .z) (.n 1772 [0, 1, 1, 0, 1, 1, 1, 0, 1, 1] (.n 246091 .z .z) (.n 1770 [2, 0, 1, 0, 1, 1, 1, 0, 1, 1] (.n 300778 .z .z) (.n 1766 [2, 1, 0, 0, 1, 1, 1, 0, 1, 1] (.n 519526 .z .z) (.n 1764 [0, 1, 0, 0, 1, 1, 1, 0, 1, 1] (.n 1130053 .z .z) .z .z) .z) (.n 1771 [3, 0, 1, 0, 1, 1, 1, 0, 1, 1] (.n 100259 (.n 50129 .z .z) .z) .z .z)) (.n 1776 [0, 0, 0, 1, 1, 1, 1, 0, 1, 1] (.n 765253 .z .z) (.n 1774 [2, 1, 1, 0, 1, 1, 1, 0, 1, 1] (.n 27343 .z .z) .z .z) (.n 1778 [2, 0, 0, 1, 1, 1, 1, 0, 1, 1] (.n 347671 .z .z) .z .z))) (.n 1786 [2, 0, 1, 1, 1, 1, 1, 0, 1, 1] (.n 1013578 .z .z) (.n 1782 [2, 1, 0, 1, 1, 1, 1, 0, 1, 1] (.n 783721 .z .z) (.n 1781 [1, 1, 0, 1, 1, 1, 1, 0, 1, 1] (.n 1169269 .z .z) .z .z) (.n 1784 [0, 0, 1, 1, 1, 1, 1, 0, 1, 1] (.n 848941 .z .z) .z .z)) (.n 1790 [2, 1, 1, 1, 1, 1, 1, 0, 1, 1] (.n 414478 .z .z) (.n 1788 [0, 1, 1, 1, 1, 1, 1, 0, 1, 1] (.n 184621 .z .z) .z .z) (.n 1791 [3, 1, 1, 1, 1, 1, 1, 0, 1, 1] (.n 857009 (.n 532124 .z .z) .z) .z .z)))))))

set_option maxRecDepth 100000 in
private def g7 : Grp :=
  (.n 1919 [3, 1, 1, 1, 1, 1, 0, 1, 1, 1] (.n 36659 (.n 18329 .z .z) .z) (.n 1856 [0, 0, 0, 0, 0, 1, 0, 1, 1, 1] (.n 621043 .z .z) (.n 1824 [0, 0, 0, 0, 1, 0, 0, 1, 1, 1] (.n 859303 .z .z) (.n 1808 [0, 0, 0, 1, 0, 0, 0, 1, 1, 1] (.n 276193 .z .z) (.n 1800 [0, 0, 1, 0, 0, 0, 0, 1, 1, 1] (.n 289591 .z .z) (.n 1797 [1, 1, 0, 0, 0, 0, 0, 1, 1, 1] (.n 847219 .z .z) (.n 1796 [0, 1, 0, 0, 0, 0, 0, 1, 1, 1] (.n 177868 .z .z) (.n 1794 [2, 0, 0, 0, 0, 0, 0, 1, 1, 1] (.n 742681 .z .z) .z .z) .z) (.n 1798 [2, 1, 0, 0, 0, 0, 0, 1, 1, 1] (.n 282406 .z .z) .z .z)) (.n 1803 [3, 0, 1, 0, 0, 0, 0, 1, 1, 1] (.n 842429 (.n 421214 .z .z) .z) (.n 1802 [2, 0, 1, 0, 0, 0, 0, 1, 1, 1] (.n 163498 .z .z) .z .z) (.n 1806 [2, 1, 1, 0, 0, 0, 0, 1, 1, 1] (.n 14863 .z .z) .z .z))) (.n 1814 [2, 1, 0, 1, 0, 0, 0, 1, 1, 1] (.n 1065301 .z .z) (.n 1812 [0, 1, 0, 1, 0, 0, 0, 1, 1, 1] (.n 132553 .z .z) (.n 1810 [2, 0, 0, 1, 0, 0, 0, 1, 1, 1] (.n 1081261 .z .z) (.n 1809 [1, 0, 0, 1, 0, 0, 0, 1, 1, 1] (.n 879994 .z .z) .z .z) .z) (.n 1813 [1, 1, 0, 1, 0, 0, 0, 1, 1, 1] (.n 832114 .z .z) .z .z)) (.n 1818 [2, 0, 1, 1, 0, 0, 0, 1, 1, 1] (.n 367933 .z .z) (.n 1816 [0, 0, 1, 1, 0, 0, 0, 1, 1, 1] (.n 947611 .z .z) .z .z) (.n 1822 [2, 1, 1, 1, 0, 0, 0, 1, 1, 1] (.n 678118 .z .z) .z .z)))) (.n 1841 [1, 0, 0, 1, 1, 0, 0, 1, 1, 1] (.n 795349 .z .z) (.n 1834 [2, 0, 1, 0, 1, 0, 0, 1, 1, 1] (.n 786043 .z .z) (.n 1830 [2, 1, 0, 0, 1, 0, 0, 1, 1, 1] (.n 175816 .z .z) (.n 1828 [0, 1, 0, 0, 1, 0, 0, 1, 1, 1] (.n 400453 .z .z) (.n 1825 [1, 0, 0, 0, 1, 0, 0, 1, 1, 1] (.n 1074364 .z .z) .z .z) .z) (.n 1832 [0, 0, 1, 0, 1, 0, 0, 1, 1, 1] (.n 1164916 .z .z) .z .z)) (.n 1838 [2, 1, 1, 0, 1, 0, 0, 1, 1, 1] (.n 71458 .z .z) (.n 1835 [3, 0, 1, 0, 1, 0, 0, 1, 1, 1] (.n 655979 (.n 327989 (.n 231854 (.n 163994 .z .z) .z) (.n 463709 .z .z)) (.n 927419 (.n 706874 (.n 672944 .z .z) .z) (.n 944384 .z .z))) .z .z) (.n 1840 [0, 0, 0, 1, 1, 0, 0, 1, 1, 1] (.n 22258 .z .z) .z .z))) (.n 1848 [0, 0, 1, 1, 1, 0, 0, 1, 1, 1] (.n 809836 .z .z) (.n 1845 [1, 1, 0, 1, 1, 0, 0, 1, 1, 1] (.n 609529 .z .z) (.n 1844 [0, 1, 0, 1, 1, 0, 0, 1, 1, 1] (.n 646693 .z .z) (.n 1842 [2, 0, 0, 1, 1, 0, 0, 1, 1, 1] (.n 1053046 .z .z) .z .z) .z) (.n 1846 [2, 1, 0, 1, 1, 0, 0, 1, 1, 1] (.n 203176 .z .z) .z .z)) (.n 1852 [0, 1, 1, 1, 1, 0, 0, 1, 1, 1] (.n 718291 .z .z) (.n 1850 [2, 0, 1, 1, 1, 0, 0, 1, 1, 1] (.n 615268 .z .z) .z .z) (.n 1854 [2, 1, 1, 1, 1, 0, 0, 1, 1, 1] (.n 1130383 .z .z) .z .z))))) (.n 1888 [0, 0, 0, 0, 1, 1, 0, 1, 1, 1] (.n 66148 .z .z) (.n 1872 [0, 0, 0, 1, 0, 1, 0, 1, 1, 1] (.n 737038 .z .z) (.n 1862 [2, 1, 0, 0, 0, 1, 0, 1, 1, 1] (.n 340546 .z .z) (.n 1860 [0, 1, 0, 0, 0, 1, 0, 1, 1, 1] (.n 701128 .z .z) (.n 1858 [2, 0, 0, 0, 0, 1, 0, 1, 1, 1] (.n 200326 .z .z) (.n 1857 [1, 0, 0, 0, 0, 1, 0, 1, 1, 1] (.n 600979 .z .z) .z .z) .z) (.n 1861 [1, 1, 0, 0, 0, 1, 0, 1, 1, 1] (.n 1021639 .z .z) .z .z)) (.n 1867 [3, 0, 1, 0, 0, 1, 0, 1, 1, 1] (.n 986669 (.n 791444 (.n 493334 .z .z) (.n 837614 .z .z)) (.n 1095824 (.n 1009754 .z .z) .z)) (.n 1864 [0, 0, 1, 0, 0, 1, 0, 1, 1, 1] (.n 94891 .z .z) .z .z) (.n 1870 [2, 1, 1, 0, 0, 1, 0, 1, 1, 1] (.n 1075408 .z .z) .z .z))) (.n 1880 [0, 0, 1, 1, 0, 1, 0, 1, 1, 1] (.n 287611 .z .z) (.n 1876 [0, 1, 0, 1, 0, 1, 0, 1, 1, 1] (.n 1034008 .z .z) (.n 1874 [2, 0, 0, 1, 0, 1, 0, 1, 1, 1] (.n 344536 .z .z) (.n 1873 [1, 0, 0, 1, 0, 1, 0, 1, 1, 1] (.n 1033609 .z .z) .z .z) .z) (.n 1878 [2, 1, 0, 1, 0, 1, 0, 1, 1, 1] (.n 246211 .z .z) .z .z)) (.n 1884 [0, 1, 1, 1, 0, 1, 0, 1, 1, 1] (.n 241036 .z .z) (.n 1882 [2, 0, 1, 1, 0, 1, 0, 1, 1, 1] (.n 951208 .z .z) .z .z) (.n 1887 [3, 1, 1, 1, 0, 1, 0, 1, 1, 1] (.n 315344 .z .z) .z .z)))) (.n 1904 [0, 0, 0, 1, 1, 1, 0, 1, 1, 1] (.n 37933 .z .z) (.n 1896 [0, 0, 1, 0, 1, 1, 0, 1, 1, 1] (.n 314506 .z .z) (.n 1893 [1, 1, 0, 0, 1, 1, 0, 1, 1, 1] (.n 360154 .z .z) (.n 1892 [0, 1, 0, 0, 1, 1, 0, 1, 1, 1] (.n 1080463 .z .z) (.n 1889 [1, 0, 0, 0, 1, 1, 0, 1, 1, 1] (.n 416014 .z .z) .z .z) .z) (.n 1894 [2, 1, 0, 0, 1, 1, 0, 1, 1, 1] (.n 907981 .z .z) .z .z)) (.n 1899 [3, 0, 1, 0, 1, 1, 0, 1, 1, 1] (.n 968849 (.n 755804 .z .z) .z) (.n 1898 [2, 0, 1, 0, 1, 1, 0, 1, 1, 1] (.n 1085518 .z .z) .z .z) (.n 1900 [0, 1, 1, 0, 1, 1, 0, 1, 1, 1] (.n 243481 .z .z) .z .z))) (.n 1910 [2, 1, 0, 1, 1, 1, 0, 1, 1, 1] (.n 907696 .z .z) (.n 1908 [0, 1, 0, 1, 1, 1, 0, 1, 1, 1] (.n 1077898 .z .z) (.n 1906 [2, 0, 0, 1, 1, 1, 0, 1, 1, 1] (.n 529501 .z .z) .z .z) (.n 1909 [1, 1, 0, 1, 1, 1, 0, 1, 1, 1] (.n 359299 .z .z) .z .z)) (.n 1914 [2, 0, 1, 1, 1, 1, 0, 1, 1, 1] (.n 27868 .z .z) (.n 1912 [0, 0, 1, 1, 1, 1, 0, 1, 1, 1] (.n 250816 .z .z) .z .z) (.n 1916 [0, 1, 1, 1, 1, 1, 0, 1, 1, 1] (.n 989806 .z .z) .z .z)))))) (.n 1984 [0, 0, 0, 0, 0, 1, 1, 1, 1, 1] (.n 784063 .z .z) (.n 1952 [0, 0, 0, 0, 1, 0, 1, 1, 1, 1] (.n 737038 .z .z) (.n 1936 [0, 0, 0, 1, 0, 0, 1, 1, 1, 1] (.n 1132048 .z .z) (.n 1928 [0, 0, 1, 0, 0, 0, 1, 1, 1, 1] (.n 647806 .z .z) (.n 1924 [0, 1, 0, 0, 0, 0, 1, 1, 1, 1] (.n 44488 .z .z) (.n 1922 [2, 0, 0, 0, 0, 0, 1, 1, 1, 1] (.n 579661 .z .z) (.n 1920 [0, 0, 0, 0, 0, 0, 1, 1, 1, 1] (.n 489373 .z .z) .z .z) .z) (.n 1925 [1, 1, 0, 0, 0, 0, 1, 1, 1, 1] (.n 802759 .z .z) .z .z)) (.n 1932 [0, 1, 1, 0, 0, 0, 1, 1, 1, 1] (.n 811006 .z .z) (.n 1931 [3, 0, 1, 0, 0, 0, 1, 1, 1, 1] (.n 1062569 (.n 943244 .z .z) .z) .z .z) (.n 1934 [2, 1, 1, 0, 0, 0, 1, 1, 1, 1] (.n 1009363 .z .z) .z .z))) (.n 1946 [2, 0, 1, 1, 0, 0, 1, 1, 1, 1] (.n 331468 .z .z) (.n 1942 [2, 1, 0, 1, 0, 0, 1, 1, 1, 1] (.n 787426 .z .z) (.n 1941 [1, 1, 0, 1, 0, 0, 1, 1, 1, 1] (.n 1180384 .z .z) (.n 1937 [1, 0, 0, 1, 0, 0, 1, 1, 1, 1] (.n 1165279 .z .z) .z .z) .z) (.n 1944 [0, 0, 1, 1, 0, 0, 1, 1, 1, 1] (.n 619426 .z .z) .z .z)) (.n 1950 [2, 1, 1, 1, 0, 0, 1, 1, 1, 1] (.n 352468 .z .z) (.n 1948 [0, 1, 1, 1, 0, 0, 1, 1, 1, 1] (.n 808426 .z .z) .z .z) (.n 1951 [3, 1, 1, 1, 0, 0, 1, 1, 1, 1] (.n 846674 (.n 549044 (.n 511454 .z .z) .z) (.n 1098089 (.n 1014284 .z .z) .z)) .z .z)))) (.n 1968 [0, 0, 0, 1, 1, 0, 1, 1, 1, 1] (.n 389053 .z .z) (.n 1962 [2, 0, 1, 0, 1, 0, 1, 1, 1, 1] (.n 951208 .z .z) (.n 1956 [0, 1, 0, 0, 1, 0, 1, 1, 1, 1] (.n 389338 .z .z) (.n 1954 [2, 0, 0, 0, 1, 0, 1, 1, 1, 1] (.n 344536 .z .z) (.n 1953 [1, 0, 0, 0, 1, 0, 1, 1, 1, 1] (.n 1033609 .z .z) .z .z) .z) (.n 1960 [0, 0, 1, 0, 1, 0, 1, 1, 1, 1] (.n 287611 .z .z) .z .z)) (.n 1964 [0, 1, 1, 0, 1, 0, 1, 1, 1, 1] (.n 455926 .z .z) (.n 1963 [3, 0, 1, 0, 1, 0, 1, 1, 1, 1] (.n 1053974 (.n 670214 (.n 317069 (.n 158534 .z .z) .z) (.n 926054 .z .z)) (.n 1165904 (.n 1149914 (.n 1117934 .z .z) .z) (.n 1173899 .z .z))) .z .z) (.n 1966 [2, 1, 1, 0, 1, 0, 1, 1, 1, 1] (.n 838588 .z .z) .z .z))) (.n 1976 [0, 0, 1, 1, 1, 0, 1, 1, 1, 1] (.n 580321 .z .z) (.n 1973 [1, 1, 0, 1, 1, 0, 1, 1, 1, 1] (.n 835534 .z .z) (.n 1970 [2, 0, 0, 1, 1, 0, 1, 1, 1, 1] (.n 1093801 .z .z) (.n 1969 [1, 0, 0, 1, 1, 0, 1, 1, 1, 1] (.n 917614 .z .z) .z .z) .z) (.n 1974 [2, 1, 0, 1, 1, 0, 1, 1, 1, 1] (.n 1066441 .z .z) .z .z)) (.n 1982 [2, 1, 1, 1, 1, 0, 1, 1, 1, 1] (.n 1175818 .z .z) (.n 1980 [0, 1, 1, 1, 1, 0, 1, 1, 1, 1] (.n 1127206 .z .z) .z .z) (.n 1983 [3, 1, 1, 1, 1, 0, 1, 1, 1, 1] (.n 885914 (.n 589934 .z .z) (.n 1179869 .z .z)) .z .z))))) (.n 2015 [3, 1, 1, 1, 0, 1, 1, 1, 1, 1] (.n 1181729 (.n 590864 .z .z) .z) (.n 2000 [0, 0, 0, 1, 0, 1, 1, 1, 1, 1] (.n 247978 .z .z) (.n 1992 [0, 0, 1, 0, 0, 1, 1, 1, 1, 1] (.n 663316 .z .z) (.n 1988 [0, 1, 0, 0, 0, 1, 1, 1, 1, 1] (.n 1145728 .z .z) (.n 1986 [2, 0, 0, 0, 0, 1, 1, 1, 1, 1] (.n 1137691 .z .z) (.n 1985 [1, 0, 0, 0, 0, 1, 1, 1, 1, 1] (.n 1049284 .z .z) .z .z) .z) (.n 1990 [2, 1, 0, 0, 0, 1, 1, 1, 1, 1] (.n 1177876 .z .z) .z .z)) (.n 1996 [0, 1, 1, 0, 0, 1, 1, 1, 1, 1] (.n 60301 .z .z) (.n 1995 [3, 0, 1, 0, 0, 1, 1, 1, 1, 1] (.n 724949 (.n 362474 .z .z) (.n 772184 .z .z)) .z .z) (.n 1998 [2, 1, 1, 0, 0, 1, 1, 1, 1, 1] (.n 1057273 .z .z) .z .z))) (.n 2008 [0, 0, 1, 1, 0, 1, 1, 1, 1, 1] (.n 1132741 .z .z) (.n 2004 [0, 1, 0, 1, 0, 1, 1, 1, 1, 1] (.n 1096993 .z .z) (.n 2002 [2, 0, 0, 1, 0, 1, 1, 1, 1, 1] (.n 1078126 .z .z) (.n 2001 [1, 0, 0, 1, 0, 1, 1, 1, 1, 1] (.n 870589 .z .z) .z .z) .z) (.n 2006 [2, 1, 0, 1, 0, 1, 1, 1, 1, 1] (.n 1172461 .z .z) .z .z)) (.n 2012 [0, 1, 1, 1, 0, 1, 1, 1, 1, 1] (.n 1177426 .z .z) (.n 2010 [2, 0, 1, 1, 0, 1, 1, 1, 1, 1] (.n 1176433 .z .z) .z .z) (.n 2014 [2, 1, 1, 1, 0, 1, 1, 1, 1, 1] (.n 1181398 .z .z) .z .z)))) (.n 2033 [1, 0, 0, 1, 1, 1, 1, 1, 1, 1] (.n 1180954 .z .z) (.n 2024 [0, 0, 1, 0, 1, 1, 1, 1, 1, 1] (.n 1144621 .z .z) (.n 2020 [0, 1, 0, 0, 1, 1, 1, 1, 1, 1] (.n 1117513 .z .z) (.n 2017 [1, 0, 0, 0, 1, 1, 1, 1, 1, 1] (.n 945829 .z .z) (.n 2016 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1] (.n 473698 .z .z) .z .z) .z) (.n 2022 [2, 1, 0, 0, 1, 1, 1, 1, 1, 1] (.n 1174741 .z .z) .z .z)) (.n 2028 [0, 1, 1, 0, 1, 1, 1, 1, 1, 1] (.n 1178506 .z .z) (.n 2027 [3, 0, 1, 0, 1, 1, 1, 1, 1, 1] (.n 1180514 (.n 886334 (.n 590774 .z .z) (.n 1034114 .z .z)) (.n 1181549 (.n 1181204 .z .z) .z)) .z .z) (.n 2032 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1] (.n 1179073 .z .z) .z .z))) (.n 2040 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1] (.n 1181746 .z .z) (.n 2036 [0, 1, 0, 1, 1, 1, 1, 1, 1, 1] (.n 1181638 .z .z) (.n 2034 [2, 0, 0, 1, 1, 1, 1, 1, 1, 1] (.n 1181581 .z .z) .z .z) (.n 2037 [1, 1, 0, 1, 1, 1, 1, 1, 1, 1] (.n 1181809 .z .z) .z .z)) (.n 2044 [0, 1, 1, 1, 1, 1, 1, 1, 1, 1] (.n 1181881 .z .z) (.n 2042 [2, 0, 1, 1, 1, 1, 1, 1, 1, 1] (.n 1181878 .z .z) .z .z) (.n 2046 [2, 1, 1, 1, 1, 1, 1, 1, 1, 1] (.n 1181893 .z .z) .z .z)))))))

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 1024 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1] (.n 454888 .z .z) (.n 514 [2, 0, 0, 0, 0, 0, 0, 0, 1, 0] (.n 864946 .z .z) (.n 257 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0] (.n 419149 .z .z) g0 g1) (.n 767 [3, 1, 1, 1, 1, 1, 1, 0, 1, 0] (.n 347489 (.n 173744 (.n 169454 .z .z) (.n 338909 .z .z)) (.n 677819 (.n 675674 .z .z) (.n 928784 .z .z))) g2 g3)) (.n 1540 [0, 1, 0, 0, 0, 0, 0, 0, 1, 1] (.n 657523 .z .z) (.n 1284 [0, 1, 0, 0, 0, 0, 0, 1, 0, 1] (.n 481963 .z .z) g4 g5) (.n 1792 [0, 0, 0, 0, 0, 0, 0, 1, 1, 1] (.n 774658 .z .z) g6 g7)))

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
private theorem r_0 : rowOK ps [0, 0, 0, 0, 0, 0, 0, 0, 0, 1] (.n 454888 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [2, 0, 0, 0, 0, 0, 0, 0, 1, 0] (.n 864946 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [1, 0, 0, 0, 0, 0, 0, 1, 0, 0] (.n 419149 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [3, 1, 1, 1, 1, 1, 1, 0, 1, 0] (.n 347489 (.n 173744 (.n 169454 .z .z) (.n 338909 .z .z)) (.n 677819 (.n 675674 .z .z) (.n 928784 .z .z))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [0, 1, 0, 0, 0, 0, 0, 0, 1, 1] (.n 657523 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [0, 1, 0, 0, 0, 0, 0, 1, 0, 1] (.n 481963 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [0, 0, 0, 0, 0, 0, 0, 1, 1, 1] (.n 774658 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 c_g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 225 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 225)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case225


namespace Case231

private abbrev ps : List ℕ := [3, 43, 67, 617, 683, 5419, 14323, 20857, 78233, 35532364099, 70180796165277040349245703851057]
private abbrev NE : List ℕ := [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^231+1

set_option maxRecDepth 100000 in
private def g0 : Grp :=
  (.n 217 [1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0] (.n 649813 .z .z) (.n 105 [0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0] (.n 229483 .z .z) (.n 60 [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0] (.n 778903 .z .z) (.n 27 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0] (.n 1097779 .z .z) (.n 19 [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0] (.n 366211 .z .z) (.n 12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] (.n 331021 .z .z) (.n 6 [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] (.n 631651 .z .z) (.n 1 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (.n 1106038 .z .z) .z .z) .z) (.n 18 [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0] (.n 1098634 .z .z) (.n 14 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] (.n 299423 (.n 149711 .z .z) .z) .z .z) .z)) (.n 25 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] (.n 370204 .z .z) (.n 23 [2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] (.n 534233 (.n 267116 .z .z) .z) (.n 21 [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] (.n 80521 .z .z) .z .z) .z) (.n 26 [2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] (.n 123401 .z .z) .z .z))) (.n 48 [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] (.n 734089 .z .z) (.n 37 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] (.n 169168 .z .z) (.n 32 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] (.n 697709 (.n 213524 .z .z) .z) (.n 31 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] (.n 640573 .z .z) .z .z) .z) (.n 42 [0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0] (.n 148696 .z .z) (.n 39 [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0] (.n 781408 .z .z) .z .z) .z)) (.n 54 [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0] (.n 557803 .z .z) (.n 51 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0] (.n 154501 .z .z) (.n 49 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] (.n 244696 .z .z) .z .z) .z) (.n 57 [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0] (.n 672634 .z .z) .z .z)))) (.n 79 [1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0] (.n 158896 .z .z) (.n 71 [2, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0] (.n 1077086 .z .z) (.n 67 [1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0] (.n 662443 .z .z) (.n 64 [1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] (.n 207601 .z .z) (.n 61 [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0] (.n 653599 .z .z) .z .z) .z) (.n 70 [1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0] (.n 867469 .z .z) (.n 69 [0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0] (.n 238618 .z .z) .z .z) .z)) (.n 77 [2, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0] (.n 531464 (.n 428339 (.n 214169 .z .z) .z) (.n 856679 .z .z)) (.n 76 [1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0] (.n 412498 .z .z) (.n 72 [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] (.n 27031 .z .z) .z .z) .z) (.n 78 [0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0] (.n 476689 .z .z) .z .z))) (.n 90 [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0] (.n 560113 .z .z) (.n 84 [0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0] (.n 888859 .z .z) (.n 83 [2, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0] (.n 889943 (.n 444971 .z .z) .z) (.n 81 [0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0] (.n 918121 .z .z) .z .z) .z) (.n 87 [0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0] (.n 1065136 .z .z) .z .z)) (.n 96 [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] (.n 462658 .z .z) (.n 94 [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] (.n 975511 .z .z) (.n 91 [1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0] (.n 580669 .z .z) .z .z) .z) (.n 103 [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0] (.n 531508 .z .z) .z .z))))) (.n 159 [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0] (.n 480046 .z .z) (.n 129 [0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0] (.n 323929 .z .z) (.n 121 [1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0] (.n 1029841 .z .z) (.n 113 [2, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0] (.n 264986 .z .z) (.n 111 [0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0] (.n 21088 .z .z) (.n 109 [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0] (.n 1090198 .z .z) .z .z) .z) (.n 120 [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0] (.n 725734 .z .z) (.n 116 [2, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0] (.n 1157918 .z .z) .z .z) .z)) (.n 126 [0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] (.n 928123 .z .z) (.n 125 [2, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0] (.n 310328 .z .z) (.n 123 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0] (.n 429166 .z .z) .z .z) .z) (.n 128 [2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] (.n 234446 .z .z) .z .z))) (.n 144 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0] (.n 13171 .z .z) (.n 139 [1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0] (.n 847813 .z .z) (.n 135 [0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0] (.n 692209 .z .z) (.n 133 [1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0] (.n 72544 .z .z) .z .z) .z) (.n 141 [0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0] (.n 169093 .z .z) .z .z)) (.n 151 [1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] (.n 864436 .z .z) (.n 150 [0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] (.n 229519 .z .z) (.n 148 [1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0] (.n 632278 .z .z) .z .z) .z) (.n 153 [0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0] (.n 857401 .z .z) .z .z)))) (.n 180 [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0] (.n 355546 .z .z) (.n 169 [1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0] (.n 240538 .z .z) (.n 163 [1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0] (.n 1125829 .z .z) (.n 162 [0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0] (.n 1013698 .z .z) (.n 161 [2, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0] (.n 1011581 (.n 841268 .z .z) .z) .z .z) .z) (.n 166 [1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0] (.n 1043161 .z .z) (.n 165 [0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0] (.n 765694 .z .z) .z .z) .z)) (.n 178 [1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0] (.n 284788 .z .z) (.n 172 [1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0] (.n 170509 .z .z) (.n 171 [0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0] (.n 511528 .z .z) .z .z) .z) (.n 179 [2, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0] (.n 835394 (.n 488894 .z .z) .z) .z .z))) (.n 201 [0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0] (.n 370261 .z .z) (.n 192 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] (.n 654091 .z .z) (.n 189 [0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0] (.n 894031 .z .z) (.n 186 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0] (.n 622714 .z .z) .z .z) .z) (.n 198 [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0] (.n 556609 .z .z) .z .z)) (.n 211 [1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0] (.n 986809 .z .z) (.n 207 [0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0] (.n 352441 .z .z) (.n 205 [1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] (.n 1112011 .z .z) .z .z) .z) (.n 212 [2, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0] (.n 1116866 .z .z) .z .z)))))) (.n 305 [2, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0] (.n 1090844 .z .z) (.n 262 [1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0] (.n 1010293 .z .z) (.n 243 [0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0] (.n 880039 .z .z) (.n 228 [0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0] (.n 826846 .z .z) (.n 222 [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0] (.n 452461 .z .z) (.n 221 [2, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0] (.n 325706 .z .z) (.n 218 [2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0] (.n 1093214 (.n 1004534 .z .z) .z) .z .z) .z) (.n 227 [2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0] (.n 1113764 (.n 1045634 .z .z) (.n 1147829 .z .z)) (.n 224 [2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0] (.n 50273 (.n 25136 .z .z) .z) .z .z) .z)) (.n 240 [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0] (.n 21058 .z .z) (.n 237 [0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0] (.n 620566 .z .z) (.n 235 [1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0] (.n 1015486 .z .z) .z .z) .z) (.n 241 [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0] (.n 400984 .z .z) .z .z))) (.n 253 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0] (.n 830083 .z .z) (.n 249 [0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0] (.n 295378 .z .z) (.n 247 [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0] (.n 1082038 .z .z) (.n 244 [1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0] (.n 1081276 .z .z) .z .z) .z) (.n 250 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0] (.n 492424 .z .z) .z .z)) (.n 257 [2, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0] (.n 107216 .z .z) (.n 256 [1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0] (.n 321649 .z .z) (.n 255 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0] (.n 964948 .z .z) .z .z) .z) (.n 258 [0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0] (.n 319411 .z .z) .z .z)))) (.n 277 [1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0] (.n 579184 .z .z) (.n 270 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0] (.n 724618 .z .z) (.n 265 [1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0] (.n 424546 .z .z) (.n 264 [0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0] (.n 91744 .z .z) (.n 263 [2, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0] (.n 688544 (.n 379664 (.n 336764 (.n 195194 .z .z) .z) (.n 390389 .z .z)) (.n 780779 (.n 759329 .z .z) (.n 935219 .z .z))) .z .z) .z) (.n 269 [2, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0] (.n 702536 (.n 223178 .z .z) .z) (.n 267 [0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0] (.n 826711 .z .z) .z .z) .z)) (.n 274 [1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0] (.n 1068406 .z .z) (.n 273 [0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0] (.n 841429 .z .z) (.n 271 [1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0] (.n 1029469 .z .z) .z .z) .z) (.n 276 [0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0] (.n 555658 .z .z) .z .z))) (.n 289 [1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0] (.n 397693 .z .z) (.n 285 [0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0] (.n 104803 .z .z) (.n 283 [1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0] (.n 714253 .z .z) (.n 279 [0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0] (.n 1112359 .z .z) .z .z) .z) (.n 286 [1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0] (.n 428899 .z .z) .z .z)) (.n 300 [0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0] (.n 220306 .z .z) (.n 294 [0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0] (.n 1146781 .z .z) (.n 291 [0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0] (.n 247633 .z .z) .z .z) .z) (.n 302 [2, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0] (.n 997151 (.n 812408 .z .z) .z) .z .z))))) (.n 349 [1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0] (.n 282019 .z .z) (.n 325 [1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0] (.n 1166428 .z .z) (.n 313 [1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0] (.n 1094224 .z .z) (.n 309 [0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0] (.n 552256 .z .z) (.n 307 [1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0] (.n 36376 .z .z) (.n 306 [0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0] (.n 109129 .z .z) .z .z) .z) (.n 312 [0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0] (.n 918883 .z .z) (.n 311 [2, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0] (.n 192683 (.n 96341 .z .z) .z) .z .z) .z)) (.n 321 [0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0] (.n 258358 .z .z) (.n 320 [2, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0] (.n 617189 (.n 52484 .z .z) .z) (.n 315 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0] (.n 763489 .z .z) .z .z) .z) (.n 323 [2, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0] (.n 28706 .z .z) .z .z))) (.n 342 [0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0] (.n 594103 .z .z) (.n 337 [1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0] (.n 267466 .z .z) (.n 330 [0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0] (.n 316831 .z .z) (.n 327 [0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0] (.n 960928 .z .z) .z .z) .z) (.n 339 [0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0] (.n 788266 .z .z) .z .z)) (.n 346 [1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0] (.n 774211 .z .z) (.n 345 [0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0] (.n 1140739 .z .z) (.n 343 [1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0] (.n 198034 .z .z) .z .z) .z) (.n 348 [0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0] (.n 846058 .z .z) .z .z)))) (.n 373 [1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0] (.n 208066 .z .z) (.n 364 [1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0] (.n 951553 .z .z) (.n 357 [0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0] (.n 1095628 .z .z) (.n 355 [1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0] (.n 339373 .z .z) (.n 351 [0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0] (.n 129619 .z .z) .z .z) .z) (.n 360 [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0] (.n 1015216 .z .z) (.n 359 [2, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0] (.n 121736 .z .z) .z .z) .z)) (.n 371 [2, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0] (.n 1160741 (.n 1139588 .z .z) .z) (.n 369 [0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0] (.n 801136 .z .z) (.n 365 [2, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0] (.n 768734 (.n 565124 (.n 355574 .z .z) (.n 711149 .z .z)) (.n 1078604 (.n 975314 .z .z) (.n 1130249 .z .z))) .z .z) .z) (.n 372 [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0] (.n 624199 .z .z) .z .z))) (.n 382 [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] (.n 7456 .z .z) (.n 379 [1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0] (.n 320629 .z .z) (.n 378 [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0] (.n 961888 .z .z) (.n 375 [0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0] (.n 316861 .z .z) .z .z) .z) (.n 381 [0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] (.n 22369 .z .z) .z .z)) (.n 387 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0] (.n 1046629 .z .z) (.n 385 [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] (.n 424984 .z .z) (.n 384 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] (.n 93058 .z .z) .z .z) .z) (.n 391 [1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0] (.n 41623 .z .z) .z .z)))))))

set_option maxRecDepth 100000 in
private def g1 : Grp :=
  (.n 581 [2, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] (.n 1151 .z .z) (.n 486 [0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0] (.n 345178 .z .z) (.n 444 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0] (.n 609184 .z .z) (.n 422 [2, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0] (.n 11366 .z .z) (.n 411 [0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0] (.n 1083061 .z .z) (.n 402 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0] (.n 848791 .z .z) (.n 399 [0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0] (.n 965218 .z .z) (.n 395 [2, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0] (.n 852386 .z .z) .z .z) .z) (.n 409 [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0] (.n 947176 .z .z) (.n 408 [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0] (.n 477739 .z .z) .z .z) .z)) (.n 417 [0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0] (.n 757054 .z .z) (.n 415 [1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0] (.n 1001989 .z .z) (.n 414 [0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0] (.n 642178 .z .z) .z .z) .z) (.n 420 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0] (.n 102298 .z .z) .z .z))) (.n 436 [1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0] (.n 119293 .z .z) (.n 429 [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0] (.n 1014553 .z .z) (.n 428 [2, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0] (.n 776339 (.n 388169 .z .z) .z) (.n 427 [1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0] (.n 1147123 .z .z) .z .z) .z) (.n 432 [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0] (.n 24226 .z .z) (.n 431 [2, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0] (.n 375371 .z .z) .z .z) .z)) (.n 441 [0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0] (.n 5341 .z .z) (.n 439 [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0] (.n 76561 .z .z) (.n 437 [2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0] (.n 743654 (.n 305414 (.n 39764 .z .z) (.n 610829 .z .z)) (.n 1072334 (.n 962774 .z .z) .z)) .z .z) .z) (.n 443 [2, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0] (.n 593 (.n 296 .z .z) .z) .z .z)))) (.n 468 [0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0] (.n 289876 .z .z) (.n 454 [1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0] (.n 116851 .z .z) (.n 450 [0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0] (.n 891103 .z .z) (.n 447 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0] (.n 1031146 .z .z) (.n 445 [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0] (.n 990991 .z .z) .z .z) .z) (.n 453 [0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0] (.n 350554 .z .z) (.n 451 [1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0] (.n 297034 .z .z) .z .z) .z)) (.n 462 [0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0] (.n 446791 .z .z) (.n 460 [1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0] (.n 232054 .z .z) (.n 457 [1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0] (.n 523183 .z .z) .z .z) .z) (.n 466 [1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0] (.n 3463 .z .z) .z .z))) (.n 477 [0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0] (.n 381211 .z .z) (.n 474 [0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0] (.n 1027459 .z .z) (.n 473 [2, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0] (.n 1090649 (.n 999404 .z .z) .z) (.n 472 [1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0] (.n 634423 .z .z) .z .z) .z) (.n 475 [1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0] (.n 1130416 .z .z) .z .z)) (.n 481 [1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0] (.n 223651 .z .z) (.n 480 [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0] (.n 670954 .z .z) (.n 479 [2, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0] (.n 677786 (.n 173678 .z .z) .z) .z .z) .z) (.n 483 [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0] (.n 840181 .z .z) .z .z))))) (.n 533 [2, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0] (.n 220736 .z .z) (.n 513 [0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0] (.n 936706 .z .z) (.n 495 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0] (.n 236974 .z .z) (.n 489 [0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0] (.n 365344 .z .z) (.n 488 [2, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0] (.n 694961 .z .z) (.n 487 [1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0] (.n 902989 .z .z) .z .z) .z) (.n 493 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0] (.n 1032844 .z .z) (.n 492 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0] (.n 734743 .z .z) .z .z) .z)) (.n 510 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0] (.n 93949 .z .z) (.n 504 [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0] (.n 385141 .z .z) (.n 501 [0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0] (.n 127018 .z .z) .z .z) .z) (.n 511 [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0] (.n 425281 .z .z) .z .z))) (.n 524 [2, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0] (.n 46841 .z .z) (.n 519 [0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0] (.n 986701 .z .z) (.n 517 [1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0] (.n 1141876 .z .z) (.n 516 [0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0] (.n 1061839 .z .z) .z .z) .z) (.n 521 [2, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0] (.n 897563 (.n 448781 .z .z) .z) .z .z)) (.n 531 [0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0] (.n 804733 .z .z) (.n 529 [1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0] (.n 109528 .z .z) (.n 525 [0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0] (.n 614494 .z .z) .z .z) .z) (.n 532 [1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0] (.n 662209 .z .z) .z .z)))) (.n 559 [1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0] (.n 587863 .z .z) (.n 546 [0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0] (.n 906349 .z .z) (.n 539 [2, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0] (.n 391379 .z .z) (.n 538 [1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0] (.n 1174138 .z .z) (.n 534 [0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0] (.n 181306 .z .z) .z .z) .z) (.n 544 [1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0] (.n 140908 .z .z) (.n 540 [0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0] (.n 448771 .z .z) .z .z) .z)) (.n 555 [0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0] (.n 219214 .z .z) (.n 549 [0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0] (.n 570796 .z .z) (.n 547 [1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0] (.n 302116 .z .z) .z .z) .z) (.n 556 [1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0] (.n 861001 .z .z) .z .z))) (.n 568 [1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0] (.n 884464 .z .z) (.n 565 [1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0] (.n 211333 .z .z) (.n 562 [1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0] (.n 700819 .z .z) (.n 561 [0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0] (.n 920563 .z .z) .z .z) .z) (.n 567 [0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0] (.n 289603 .z .z) .z .z)) (.n 577 [1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0] (.n 148543 .z .z) (.n 570 [0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0] (.n 309346 .z .z) (.n 569 [2, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0] (.n 294821 .z .z) .z .z) .z) (.n 579 [0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] (.n 10363 .z .z) .z .z)))))) (.n 680 [2, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0] (.n 345359 .z .z) (.n 634 [1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0] (.n 178726 .z .z) (.n 614 [2, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0] (.n 741029 (.n 370514 .z .z) .z) (.n 601 [1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] (.n 647404 .z .z) (.n 594 [0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] (.n 847999 .z .z) (.n 584 [2, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0] (.n 353543 (.n 176771 .z .z) .z) (.n 582 [0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0] (.n 818101 .z .z) .z .z) .z) (.n 597 [0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0] (.n 184636 .z .z) (.n 595 [1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] (.n 1070596 .z .z) .z .z) .z)) (.n 609 [0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0] (.n 801868 .z .z) (.n 607 [1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0] (.n 856393 .z .z) (.n 603 [0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0] (.n 539914 .z .z) .z .z) .z) (.n 613 [1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0] (.n 1041193 .z .z) .z .z))) (.n 624 [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0] (.n 1178269 .z .z) (.n 620 [2, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0] (.n 275663 (.n 137831 .z .z) .z) (.n 618 [0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0] (.n 117181 .z .z) (.n 615 [0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0] (.n 429958 .z .z) .z .z) .z) (.n 623 [2, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0] (.n 649124 (.n 116354 .z .z) (.n 915509 .z .z)) .z .z)) (.n 631 [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0] (.n 593869 .z .z) (.n 630 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0] (.n 599713 .z .z) (.n 627 [0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0] (.n 467176 .z .z) .z .z) .z) (.n 633 [0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0] (.n 536179 .z .z) .z .z)))) (.n 665 [2, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0] (.n 768503 (.n 384251 .z .z) .z) (.n 646 [1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0] (.n 781834 .z .z) (.n 640 [1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] (.n 379531 .z .z) (.n 637 [1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0] (.n 955219 .z .z) (.n 636 [0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0] (.n 501868 .z .z) .z .z) .z) (.n 645 [0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0] (.n 1163608 .z .z) (.n 643 [1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0] (.n 525823 .z .z) .z .z) .z)) (.n 661 [1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0] (.n 1039666 .z .z) (.n 652 [1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0] (.n 680293 .z .z) (.n 648 [0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0] (.n 297631 .z .z) .z .z) .z) (.n 663 [0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0] (.n 1007056 .z .z) .z .z))) (.n 672 [0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0] (.n 238258 .z .z) (.n 669 [0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0] (.n 314914 .z .z) (.n 667 [1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0] (.n 968089 .z .z) (.n 666 [0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0] (.n 540478 .z .z) .z .z) .z) (.n 670 [1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0] (.n 104971 .z .z) .z .z)) (.n 675 [0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0] (.n 555259 .z .z) (.n 674 [2, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0] (.n 683081 .z .z) (.n 673 [1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0] (.n 867349 .z .z) .z .z) .z) (.n 679 [1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0] (.n 1036078 .z .z) .z .z))))) (.n 733 [1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0] (.n 476686 .z .z) (.n 709 [1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0] (.n 175834 .z .z) (.n 696 [0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0] (.n 448534 .z .z) (.n 685 [1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0] (.n 723568 .z .z) (.n 683 [2, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0] (.n 447806 .z .z) (.n 681 [0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0] (.n 484573 .z .z) .z .z) .z) (.n 690 [0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0] (.n 261721 .z .z) (.n 687 [0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0] (.n 847573 .z .z) .z .z) .z)) (.n 705 [0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0] (.n 291424 .z .z) (.n 703 [1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0] (.n 631399 .z .z) (.n 702 [0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0] (.n 712303 .z .z) .z .z) .z) (.n 708 [0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0] (.n 527503 .z .z) .z .z))) (.n 720 [0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0] (.n 653041 .z .z) (.n 715 [1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0] (.n 1113958 .z .z) (.n 711 [0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0] (.n 809359 .z .z) (.n 710 [2, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0] (.n 452576 .z .z) .z .z) .z) (.n 717 [0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0] (.n 682408 .z .z) .z .z)) (.n 731 [2, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0] (.n 684881 (.n 187868 .z .z) .z) (.n 727 [1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0] (.n 597136 .z .z) (.n 726 [0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0] (.n 609514 .z .z) .z .z) .z) (.n 732 [0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0] (.n 248164 .z .z) .z .z)))) (.n 763 [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0] (.n 472396 .z .z) (.n 750 [0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0] (.n 985516 .z .z) (.n 742 [1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0] (.n 1071706 .z .z) (.n 741 [0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0] (.n 851329 .z .z) (.n 735 [0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0] (.n 308116 .z .z) .z .z) .z) (.n 747 [0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0] (.n 243733 .z .z) (.n 745 [1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0] (.n 1129723 .z .z) .z .z) .z)) (.n 761 [2, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0] (.n 923339 .z .z) (.n 760 [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0] (.n 406228 .z .z) (.n 756 [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0] (.n 400096 .z .z) .z .z) .z) (.n 762 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0] (.n 235294 .z .z) .z .z))) (.n 774 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] (.n 575353 .z .z) (.n 768 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] (.n 728044 .z .z) (.n 767 [2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] (.n 983993 (.n 491996 .z .z) .z) (.n 765 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] (.n 582676 .z .z) .z .z) .z) (.n 769 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] (.n 636646 .z .z) .z .z)) (.n 780 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0] (.n 865093 .z .z) (.n 777 [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0] (.n 728014 .z .z) (.n 775 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] (.n 979714 .z .z) .z .z) .z) (.n 781 [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0] (.n 288364 .z .z) .z .z)))))))

set_option maxRecDepth 100000 in
private def g2 : Grp :=
  (.n 985 [1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] (.n 554806 .z .z) (.n 889 [1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0] (.n 319318 .z .z) (.n 839 [2, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0] (.n 680723 (.n 340361 .z .z) .z) (.n 807 [0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0] (.n 835231 .z .z) (.n 799 [1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0] (.n 241966 .z .z) (.n 791 [2, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0] (.n 146351 .z .z) (.n 789 [0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0] (.n 135268 .z .z) (.n 788 [2, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0] (.n 383639 (.n 191819 .z .z) .z) .z .z) .z) (.n 797 [2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0] (.n 658364 (.n 134834 .z .z) (.n 920129 .z .z)) (.n 792 [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0] (.n 177571 .z .z) .z .z) .z)) (.n 804 [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0] (.n 458104 .z .z) (.n 803 [2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0] (.n 478298 .z .z) (.n 801 [0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0] (.n 759001 .z .z) .z .z) .z) (.n 805 [1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0] (.n 152701 .z .z) .z .z))) (.n 826 [1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0] (.n 119128 .z .z) (.n 819 [0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0] (.n 306928 .z .z) (.n 817 [1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0] (.n 459658 .z .z) (.n 811 [1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0] (.n 425644 .z .z) .z .z) .z) (.n 822 [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0] (.n 2941 .z .z) (.n 820 [1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0] (.n 890239 .z .z) .z .z) .z)) (.n 834 [0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0] (.n 1059304 .z .z) (.n 832 [1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0] (.n 907498 .z .z) (.n 828 [0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0] (.n 59701 .z .z) .z .z) .z) (.n 835 [1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0] (.n 353101 .z .z) .z .z)))) (.n 858 [0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0] (.n 81151 .z .z) (.n 849 [0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0] (.n 834598 .z .z) (.n 843 [0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0] (.n 369034 .z .z) (.n 841 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0] (.n 955879 .z .z) (.n 840 [0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0] (.n 503848 .z .z) .z .z) .z) (.n 847 [1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0] (.n 931558 .z .z) (.n 844 [1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0] (.n 516976 .z .z) .z .z) .z)) (.n 855 [0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0] (.n 71473 .z .z) (.n 853 [1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0] (.n 1024453 .z .z) (.n 850 [1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0] (.n 1066129 .z .z) .z .z) .z) (.n 856 [1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0] (.n 23824 .z .z) .z .z))) (.n 879 [0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0] (.n 925816 .z .z) (.n 870 [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0] (.n 116224 .z .z) (.n 864 [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0] (.n 695671 .z .z) (.n 862 [1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0] (.n 229678 .z .z) .z .z) .z) (.n 876 [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0] (.n 807574 .z .z) .z .z)) (.n 883 [1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0] (.n 533224 .z .z) (.n 882 [0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0] (.n 417778 .z .z) (.n 881 [2, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0] (.n 1036346 (.n 890798 .z .z) .z) .z .z) .z) (.n 885 [0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0] (.n 119659 .z .z) .z .z))))) (.n 936 [0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0] (.n 247504 .z .z) (.n 916 [1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0] (.n 1035571 .z .z) (.n 900 [0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0] (.n 1179616 .z .z) (.n 894 [0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] (.n 1090351 .z .z) (.n 891 [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0] (.n 626968 .z .z) (.n 890 [2, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0] (.n 106439 .z .z) .z .z) .z) (.n 899 [2, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0] (.n 778649 (.n 375404 .z .z) .z) (.n 896 [2, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] (.n 979826 (.n 777758 .z .z) .z) .z .z) .z)) (.n 912 [0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0] (.n 34588 .z .z) (.n 909 [0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0] (.n 702736 .z .z) (.n 906 [0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0] (.n 670294 .z .z) .z .z) .z) (.n 913 [1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0] (.n 799459 .z .z) .z .z))) (.n 928 [1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0] (.n 5509 .z .z) (.n 925 [1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0] (.n 236908 .z .z) (.n 921 [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0] (.n 804898 .z .z) (.n 919 [1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0] (.n 505858 .z .z) .z .z) .z) (.n 927 [0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0] (.n 16528 .z .z) .z .z)) (.n 934 [1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0] (.n 494008 .z .z) (.n 930 [0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0] (.n 1086661 .z .z) (.n 929 [2, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0] (.n 395801 .z .z) .z .z) .z) (.n 935 [2, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0] (.n 164669 (.n 82334 .z .z) (.n 632114 .z .z)) .z .z)))) (.n 960 [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0] (.n 997423 .z .z) (.n 946 [1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0] (.n 582976 .z .z) (.n 941 [2, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0] (.n 412928 .z .z) (.n 939 [0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0] (.n 170671 .z .z) (.n 937 [1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0] (.n 82501 .z .z) .z .z) .z) (.n 943 [1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0] (.n 248194 .z .z) (.n 942 [0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0] (.n 744583 .z .z) .z .z) .z)) (.n 955 [1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0] (.n 891133 .z .z) (.n 951 [0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0] (.n 427444 .z .z) (.n 949 [1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0] (.n 611194 .z .z) .z .z) .z) (.n 957 [0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0] (.n 694348 .z .z) .z .z))) (.n 974 [2, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0] (.n 1023419 (.n 864944 .z .z) .z) (.n 967 [1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0] (.n 99043 .z .z) (.n 963 [0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0] (.n 572914 .z .z) (.n 961 [1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0] (.n 726439 .z .z) .z .z) .z) (.n 969 [0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0] (.n 996403 .z .z) .z .z)) (.n 978 [0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] (.n 504271 .z .z) (.n 977 [2, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0] (.n 212516 .z .z) (.n 975 [0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0] (.n 730753 .z .z) .z .z) .z) (.n 980 [2, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] (.n 1106603 (.n 553301 .z .z) .z) .z .z)))))) (.n 1076 [2, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0] (.n 882269 (.n 441134 .z .z) .z) (.n 1030 [1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0] (.n 1002076 .z .z) (.n 1005 [0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0] (.n 1028908 .z .z) (.n 993 [0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0] (.n 158929 .z .z) (.n 990 [0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0] (.n 924493 .z .z) (.n 989 [2, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0] (.n 1051196 (.n 920498 .z .z) .z) (.n 987 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0] (.n 11221 .z .z) .z .z) .z) (.n 992 [2, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0] (.n 890651 .z .z) (.n 991 [1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0] (.n 308164 .z .z) .z .z) .z)) (.n 999 [0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0] (.n 386959 .z .z) (.n 997 [1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0] (.n 818839 .z .z) (.n 996 [0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0] (.n 92728 .z .z) .z .z) .z) (.n 1003 [1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0] (.n 170983 .z .z) .z .z))) (.n 1020 [0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] (.n 20629 .z .z) (.n 1014 [0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] (.n 454579 .z .z) (.n 1012 [1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0] (.n 602578 .z .z) (.n 1008 [0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0] (.n 909451 .z .z) .z .z) .z) (.n 1015 [1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] (.n 545491 .z .z) .z .z)) (.n 1027 [1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0] (.n 541069 .z .z) (.n 1023 [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] (.n 495226 .z .z) (.n 1021 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] (.n 794806 .z .z) .z .z) .z) (.n 1029 [0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0] (.n 642439 .z .z) .z .z)))) (.n 1057 [1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0] (.n 123166 .z .z) (.n 1044 [0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0] (.n 605686 .z .z) (.n 1038 [0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0] (.n 585556 .z .z) (.n 1037 [2, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0] (.n 67781 .z .z) (.n 1036 [1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0] (.n 203344 .z .z) .z .z) .z) (.n 1043 [2, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0] (.n 309209 (.n 154604 .z .z) (.n 618419 .z .z)) (.n 1042 [1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0] (.n 673363 .z .z) .z .z) .z)) (.n 1051 [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0] (.n 249976 .z .z) (.n 1050 [0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0] (.n 749929 .z .z) (.n 1048 [1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0] (.n 691843 .z .z) .z .z) .z) (.n 1053 [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0] (.n 1089391 .z .z) .z .z))) (.n 1068 [0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0] (.n 155758 .z .z) (.n 1063 [1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0] (.n 883849 .z .z) (.n 1062 [0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0] (.n 287758 .z .z) (.n 1059 [0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0] (.n 998086 .z .z) .z .z) .z) (.n 1065 [0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0] (.n 226579 .z .z) .z .z)) (.n 1071 [0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0] (.n 1103059 .z .z) (.n 1070 [2, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0] (.n 17306 .z .z) (.n 1069 [1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0] (.n 51919 .z .z) .z .z) .z) (.n 1075 [1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0] (.n 283018 .z .z) .z .z))))) (.n 1123 [1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0] (.n 220771 .z .z) (.n 1099 [1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0] (.n 465904 .z .z) (.n 1089 [0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0] (.n 348151 .z .z) (.n 1082 [2, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0] (.n 1136963 (.n 568481 .z .z) .z) (.n 1080 [0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0] (.n 777511 .z .z) (.n 1079 [2, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0] (.n 570236 .z .z) .z .z) .z) (.n 1087 [1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0] (.n 262591 .z .z) (.n 1085 [2, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0] (.n 1098914 (.n 1015934 .z .z) (.n 1140404 .z .z)) .z .z) .z)) (.n 1093 [1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0] (.n 486331 .z .z) (.n 1092 [0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0] (.n 277099 .z .z) (.n 1091 [2, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0] (.n 826613 (.n 413306 .z .z) .z) .z .z) .z) (.n 1095 [0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0] (.n 666106 .z .z) .z .z))) (.n 1110 [0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0] (.n 894271 .z .z) (.n 1107 [0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0] (.n 321448 .z .z) (.n 1105 [1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0] (.n 1061743 .z .z) (.n 1101 [0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0] (.n 609709 .z .z) .z .z) .z) (.n 1108 [1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0] (.n 107149 .z .z) .z .z)) (.n 1121 [2, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0] (.n 874829 (.n 809654 (.n 567764 (.n 437414 .z .z) .z) (.n 810974 .z .z)) (.n 1089164 (.n 996434 .z .z) (.n 1135529 .z .z))) (.n 1120 [1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0] (.n 69133 .z .z) (.n 1114 [1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0] (.n 336763 .z .z) .z .z) .z) (.n 1122 [0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0] (.n 662314 .z .z) .z .z)))) (.n 1144 [1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0] (.n 865324 .z .z) (.n 1137 [0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0] (.n 250663 .z .z) (.n 1128 [0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0] (.n 23698 .z .z) (.n 1127 [2, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0] (.n 752993 (.n 376496 .z .z) .z) (.n 1125 [0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0] (.n 867466 .z .z) .z .z) .z) (.n 1131 [0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0] (.n 247924 .z .z) (.n 1129 [1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0] (.n 795829 .z .z) .z .z) .z)) (.n 1141 [1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0] (.n 570208 .z .z) (.n 1139 [2, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0] (.n 27851 .z .z) (.n 1138 [1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0] (.n 83554 .z .z) .z .z) .z) (.n 1143 [0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0] (.n 232183 .z .z) .z .z))) (.n 1159 [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0] (.n 899656 .z .z) (.n 1154 [2, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0] (.n 113 (.n 56 .z .z) .z) (.n 1152 [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0] (.n 1021 .z .z) (.n 1150 [1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0] (.n 1053688 .z .z) .z .z) .z) (.n 1157 [2, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0] (.n 618434 (.n 54974 .z .z) (.n 900164 .z .z)) .z .z)) (.n 1164 [0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] (.n 444409 .z .z) (.n 1163 [2, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0] (.n 1023953 (.n 511976 .z .z) .z) (.n 1161 [0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0] (.n 942316 .z .z) .z .z) .z) (.n 1165 [1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] (.n 542101 .z .z) .z .z)))))))

set_option maxRecDepth 100000 in
private def g3 : Grp :=
  (.n 1359 [0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0] (.n 925849 .z .z) (.n 1272 [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0] (.n 840178 .z .z) (.n 1225 [1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0] (.n 28051 .z .z) (.n 1200 [0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0] (.n 746563 .z .z) (.n 1193 [2, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0] (.n 596339 (.n 298169 .z .z) .z) (.n 1177 [1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0] (.n 728518 .z .z) (.n 1173 [0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0] (.n 1173844 .z .z) (.n 1170 [0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0] (.n 835723 .z .z) .z .z) .z) (.n 1190 [2, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0] (.n 822803 (.n 411401 .z .z) .z) (.n 1182 [0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0] (.n 526546 .z .z) .z .z) .z)) (.n 1197 [0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0] (.n 962116 .z .z) (.n 1195 [1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0] (.n 1561 .z .z) (.n 1194 [0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0] (.n 4684 .z .z) .z .z) .z) (.n 1199 [2, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0] (.n 238223 .z .z) .z .z))) (.n 1213 [1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0] (.n 400753 .z .z) (.n 1207 [1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0] (.n 338878 .z .z) (.n 1203 [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0] (.n 979369 .z .z) (.n 1201 [1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0] (.n 248854 .z .z) .z .z) .z) (.n 1211 [2, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0] (.n 973796 .z .z) (.n 1210 [1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0] (.n 557599 .z .z) .z .z) .z)) (.n 1222 [1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0] (.n 1042963 .z .z) (.n 1216 [1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0] (.n 146749 .z .z) (.n 1215 [0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0] (.n 440248 .z .z) .z .z) .z) (.n 1224 [0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0] (.n 84154 .z .z) .z .z)))) (.n 1250 [2, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0] (.n 463169 (.n 231584 .z .z) .z) (.n 1237 [1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0] (.n 883114 .z .z) (.n 1231 [1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0] (.n 459064 .z .z) (.n 1230 [0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0] (.n 195298 .z .z) (.n 1227 [0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0] (.n 1018936 .z .z) .z .z) .z) (.n 1236 [0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0] (.n 285553 .z .z) (.n 1233 [0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0] (.n 526774 .z .z) .z .z) .z)) (.n 1246 [1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0] (.n 747349 .z .z) (.n 1243 [1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0] (.n 224863 .z .z) (.n 1240 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0] (.n 432826 .z .z) .z .z) .z) (.n 1247 [2, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0] (.n 249116 .z .z) .z .z))) (.n 1259 [2, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0] (.n 981449 .z .z) (.n 1254 [0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0] (.n 432661 .z .z) (.n 1253 [2, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0] (.n 752891 .z .z) (.n 1251 [0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0] (.n 866548 .z .z) .z .z) .z) (.n 1256 [2, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0] (.n 836003 (.n 418001 .z .z) .z) .z .z)) (.n 1267 [1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] (.n 9811 .z .z) (.n 1266 [0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] (.n 29434 .z .z) (.n 1260 [0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0] (.n 790216 .z .z) .z .z) .z) (.n 1269 [0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0] (.n 797776 .z .z) .z .z))))) (.n 1318 [1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0] (.n 354319 .z .z) (.n 1301 [2, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0] (.n 390323 (.n 195161 .z .z) .z) (.n 1289 [2, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0] (.n 966401 .z .z) (.n 1285 [1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0] (.n 566818 .z .z) (.n 1279 [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] (.n 280543 .z .z) (.n 1275 [0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0] (.n 624229 .z .z) .z .z) .z) (.n 1287 [0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0] (.n 424348 .z .z) (.n 1286 [2, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0] (.n 188939 (.n 94469 .z .z) .z) .z .z) .z)) (.n 1297 [1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0] (.n 712141 .z .z) (.n 1296 [0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0] (.n 954529 .z .z) (.n 1290 [0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0] (.n 148861 .z .z) .z .z) .z) (.n 1299 [0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0] (.n 1149121 .z .z) .z .z))) (.n 1308 [0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0] (.n 93493 .z .z) (.n 1305 [0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0] (.n 1075564 .z .z) (.n 1303 [1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0] (.n 839719 .z .z) (.n 1302 [0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0] (.n 155368 .z .z) .z .z) .z) (.n 1306 [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0] (.n 1146451 .z .z) .z .z)) (.n 1312 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0] (.n 101506 .z .z) (.n 1311 [0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0] (.n 304519 .z .z) (.n 1309 [1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0] (.n 819094 .z .z) .z .z) .z) (.n 1315 [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0] (.n 1052998 .z .z) .z .z)))) (.n 1342 [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0] (.n 689236 .z .z) (.n 1332 [0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0] (.n 320269 .z .z) (.n 1326 [0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0] (.n 744319 .z .z) (.n 1324 [1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0] (.n 404908 .z .z) (.n 1320 [0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0] (.n 229816 .z .z) .z .z) .z) (.n 1329 [0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0] (.n 512056 .z .z) (.n 1327 [1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0] (.n 1036036 .z .z) .z .z) .z)) (.n 1338 [0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0] (.n 269383 .z .z) (.n 1337 [2, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0] (.n 28313 (.n 14156 .z .z) .z) (.n 1335 [0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0] (.n 254821 .z .z) .z .z) .z) (.n 1341 [0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0] (.n 885814 .z .z) .z .z))) (.n 1351 [1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0] (.n 213619 .z .z) (.n 1349 [2, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0] (.n 875471 (.n 569048 .z .z) .z) (.n 1347 [0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0] (.n 393856 .z .z) (.n 1344 [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0] (.n 389299 .z .z) .z .z) .z) (.n 1350 [0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0] (.n 640858 .z .z) .z .z)) (.n 1356 [0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0] (.n 808993 .z .z) (.n 1353 [0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0] (.n 482164 .z .z) (.n 1352 [2, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0] (.n 859136 .z .z) .z .z) .z) (.n 1357 [1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0] (.n 1057594 .z .z) .z .z)))))) (.n 1451 [2, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0] (.n 158033 (.n 79016 .z .z) .z) (.n 1411 [1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0] (.n 286276 .z .z) (.n 1389 [0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0] (.n 1155364 .z .z) (.n 1383 [0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0] (.n 586246 .z .z) (.n 1368 [0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0] (.n 1149586 .z .z) (.n 1365 [0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0] (.n 789988 .z .z) (.n 1363 [1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0] (.n 686113 .z .z) .z .z) .z) (.n 1377 [0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0] (.n 177211 .z .z) (.n 1374 [0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0] (.n 528724 .z .z) .z .z) .z)) (.n 1387 [1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0] (.n 407659 .z .z) (.n 1386 [0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0] (.n 41083 .z .z) (.n 1385 [2, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0] (.n 623516 (.n 65138 .z .z) .z) .z .z) .z) (.n 1388 [2, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0] (.n 923816 .z .z) .z .z))) (.n 1398 [0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0] (.n 408841 .z .z) (.n 1396 [1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0] (.n 29104 .z .z) (.n 1395 [0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0] (.n 87313 .z .z) (.n 1393 [1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0] (.n 69598 .z .z) .z .z) .z) (.n 1397 [2, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0] (.n 9701 .z .z) .z .z)) (.n 1408 [1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0] (.n 143713 .z .z) (.n 1403 [2, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0] (.n 683594 (.n 370589 (.n 185294 .z .z) (.n 528659 .z .z)) (.n 1057319 (.n 932744 .z .z) .z)) (.n 1402 [1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0] (.n 1111768 .z .z) .z .z) .z) (.n 1410 [0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0] (.n 858829 .z .z) .z .z)))) (.n 1432 [1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0] (.n 887929 .z .z) (.n 1423 [1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0] (.n 125368 .z .z) (.n 1417 [1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0] (.n 126424 .z .z) (.n 1416 [0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0] (.n 379273 .z .z) (.n 1413 [0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0] (.n 129916 .z .z) .z .z) .z) (.n 1420 [1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0] (.n 635116 .z .z) (.n 1419 [0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0] (.n 723454 .z .z) .z .z) .z)) (.n 1429 [1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0] (.n 360328 .z .z) (.n 1426 [1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0] (.n 415204 .z .z) (.n 1425 [0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0] (.n 63718 .z .z) .z .z) .z) (.n 1431 [0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0] (.n 299998 .z .z) .z .z))) (.n 1440 [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0] (.n 20656 .z .z) (.n 1438 [1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0] (.n 471898 .z .z) (.n 1434 [0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0] (.n 598261 .z .z) (.n 1433 [2, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0] (.n 295976 .z .z) .z .z) .z) (.n 1439 [2, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0] (.n 866579 (.n 551264 .z .z) .z) .z .z)) (.n 1447 [1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0] (.n 294106 .z .z) (.n 1446 [0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0] (.n 882319 .z .z) (.n 1442 [2, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0] (.n 723416 (.n 264938 .z .z) .z) .z .z) .z) (.n 1449 [0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0] (.n 240406 .z .z) .z .z))))) (.n 1501 [1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0] (.n 547438 .z .z) (.n 1482 [0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0] (.n 688279 .z .z) (.n 1467 [0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0] (.n 1013398 .z .z) (.n 1459 [1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0] (.n 688159 .z .z) (.n 1453 [1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0] (.n 12781 .z .z) (.n 1452 [0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0] (.n 38344 .z .z) .z .z) .z) (.n 1465 [1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0] (.n 736603 .z .z) (.n 1461 [0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0] (.n 295384 .z .z) .z .z) .z)) (.n 1478 [2, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0] (.n 789086 (.n 396278 .z .z) .z) (.n 1476 [0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0] (.n 20821 .z .z) (.n 1470 [0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0] (.n 368146 .z .z) .z .z) .z) (.n 1481 [2, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0] (.n 119159 .z .z) .z .z))) (.n 1491 [0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0] (.n 422164 .z .z) (.n 1487 [2, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0] (.n 591836 (.n 1778 .z .z) .z) (.n 1485 [0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0] (.n 16006 .z .z) (.n 1483 [1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0] (.n 229426 .z .z) .z .z) .z) (.n 1488 [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0] (.n 424648 .z .z) .z .z)) (.n 1497 [0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0] (.n 994153 .z .z) (.n 1495 [1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0] (.n 66793 .z .z) (.n 1492 [1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0] (.n 928651 .z .z) .z .z) .z) (.n 1498 [1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0] (.n 331384 .z .z) .z .z)))) (.n 1527 [0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0] (.n 745234 .z .z) (.n 1519 [1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0] (.n 122959 .z .z) (.n 1510 [1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0] (.n 109723 .z .z) (.n 1506 [0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0] (.n 1153486 .z .z) (.n 1503 [0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0] (.n 780313 .z .z) .z .z) .z) (.n 1518 [0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0] (.n 368878 .z .z) (.n 1515 [0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0] (.n 52531 .z .z) .z .z) .z)) (.n 1524 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0] (.n 133918 .z .z) (.n 1522 [1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0] (.n 799951 .z .z) (.n 1521 [0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0] (.n 36064 .z .z) .z .z) .z) (.n 1525 [1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0] (.n 438604 .z .z) .z .z))) (.n 1543 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] (.n 125806 .z .z) (.n 1533 [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] (.n 452128 .z .z) (.n 1531 [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0] (.n 571033 .z .z) (.n 1528 [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0] (.n 642376 .z .z) .z .z) .z) (.n 1542 [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] (.n 377419 .z .z) .z .z)) (.n 1549 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1] (.n 883321 .z .z) (.n 1548 [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1] (.n 286174 .z .z) (.n 1545 [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1] (.n 283636 .z .z) .z .z) .z) (.n 1551 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1] (.n 1078606 .z .z) .z .z)))))))

set_option maxRecDepth 100000 in
private def g4 : Grp :=
  (.n 1740 [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1] (.n 156583 .z .z) (.n 1649 [2, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1] (.n 1063949 (.n 531974 .z .z) .z) (.n 1601 [2, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1] (.n 949541 .z .z) (.n 1578 [0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1] (.n 794539 .z .z) (.n 1563 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1] (.n 976108 .z .z) (.n 1556 [2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1] (.n 939326 .z .z) (.n 1555 [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1] (.n 454189 .z .z) (.n 1554 [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1] (.n 180673 .z .z) .z .z) .z) (.n 1562 [2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] (.n 755954 (.n 330014 .z .z) .z) (.n 1561 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] (.n 990043 .z .z) .z .z) .z)) (.n 1571 [2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1] (.n 30209 (.n 15104 .z .z) (.n 60419 .z .z)) (.n 1568 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] (.n 234248 .z .z) (.n 1565 [2, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1] (.n 502421 .z .z) .z .z) .z) (.n 1572 [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1] (.n 48871 .z .z) .z .z))) (.n 1588 [1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1] (.n 123451 .z .z) (.n 1584 [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1] (.n 560608 .z .z) (.n 1581 [0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1] (.n 870541 .z .z) (.n 1579 [1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1] (.n 1052776 .z .z) .z .z) .z) (.n 1587 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1] (.n 370354 .z .z) (.n 1585 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1] (.n 580834 .z .z) .z .z) .z)) (.n 1599 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1] (.n 272608 .z .z) (.n 1594 [1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1] (.n 548689 .z .z) (.n 1593 [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1] (.n 464173 .z .z) .z .z) .z) (.n 1600 [1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1] (.n 484834 .z .z) .z .z)))) (.n 1621 [1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1] (.n 904399 .z .z) (.n 1613 [2, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1] (.n 1026761 (.n 871628 .z .z) .z) (.n 1607 [2, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1] (.n 686234 (.n 190574 .z .z) (.n 934064 .z .z)) (.n 1606 [1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1] (.n 571723 .z .z) (.n 1602 [0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1] (.n 474841 .z .z) .z .z) .z) (.n 1611 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1] (.n 753286 .z .z) (.n 1608 [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1] (.n 480154 .z .z) .z .z) .z)) (.n 1618 [1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1] (.n 303631 .z .z) (.n 1617 [0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1] (.n 910894 .z .z) (.n 1614 [0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1] (.n 165928 .z .z) .z .z) .z) (.n 1620 [0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1] (.n 349408 .z .z) .z .z))) (.n 1630 [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1] (.n 165229 .z .z) (.n 1627 [1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1] (.n 13498 .z .z) (.n 1624 [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1] (.n 433321 .z .z) (.n 1623 [0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1] (.n 118069 .z .z) .z .z) .z) (.n 1629 [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1] (.n 495688 .z .z) .z .z)) (.n 1644 [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1] (.n 448996 .z .z) (.n 1638 [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1] (.n 24616 .z .z) (.n 1633 [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1] (.n 155803 .z .z) .z .z) .z) (.n 1646 [2, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1] (.n 1009856 (.n 837818 .z .z) .z) .z .z))))) (.n 1693 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] (.n 700789 .z .z) (.n 1667 [2, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1] (.n 751076 .z .z) (.n 1657 [1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1] (.n 586849 .z .z) (.n 1653 [0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1] (.n 372241 .z .z) (.n 1651 [1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1] (.n 213916 .z .z) (.n 1650 [0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1] (.n 641749 .z .z) .z .z) .z) (.n 1656 [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1] (.n 578653 .z .z) (.n 1655 [2, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1] (.n 1091933 (.n 545966 .z .z) .z) .z .z) .z)) (.n 1663 [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1] (.n 1155373 .z .z) (.n 1659 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1] (.n 233344 .z .z) (.n 1658 [2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1] (.n 983546 .z .z) .z .z) .z) (.n 1664 [2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1] (.n 783509 (.n 385124 .z .z) .z) .z .z))) (.n 1681 [1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1] (.n 995446 .z .z) (.n 1674 [0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1] (.n 279541 .z .z) (.n 1671 [0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1] (.n 105733 .z .z) (.n 1669 [1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1] (.n 1121548 .z .z) .z .z) .z) (.n 1680 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1] (.n 622549 .z .z) .z .z)) (.n 1689 [0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1] (.n 1084474 .z .z) (.n 1687 [1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1] (.n 967429 .z .z) (.n 1683 [0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1] (.n 564196 .z .z) .z .z) .z) (.n 1692 [0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1] (.n 920473 .z .z) .z .z)))) (.n 1715 [2, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1] (.n 612281 (.n 42668 .z .z) .z) (.n 1708 [1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1] (.n 303103 .z .z) (.n 1702 [1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1] (.n 511399 .z .z) (.n 1701 [0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1] (.n 352303 .z .z) (.n 1696 [1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1] (.n 1170706 .z .z) .z .z) .z) (.n 1704 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1] (.n 97816 .z .z) (.n 1703 [2, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1] (.n 564431 .z .z) .z .z) .z)) (.n 1711 [1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1] (.n 776656 .z .z) (.n 1710 [0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1] (.n 1148074 .z .z) (.n 1709 [2, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1] (.n 494999 (.n 123749 (.n 61874 .z .z) (.n 247499 .z .z)) (.n 901889 (.n 621884 .z .z) .z)) .z .z) .z) (.n 1713 [0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1] (.n 384016 .z .z) .z .z))) (.n 1726 [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1] (.n 883276 .z .z) (.n 1722 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1] (.n 480748 .z .z) (.n 1719 [0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1] (.n 254326 .z .z) (.n 1717 [1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1] (.n 99661 .z .z) .z .z) .z) (.n 1723 [1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1] (.n 160249 .z .z) .z .z)) (.n 1734 [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] (.n 895123 .z .z) (.n 1729 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] (.n 686806 .z .z) (.n 1728 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] (.n 878524 .z .z) .z .z) .z) (.n 1735 [1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] (.n 1086304 .z .z) .z .z)))))) (.n 1841 [2, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1] (.n 599243 (.n 299621 .z .z) .z) (.n 1782 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] (.n 332116 .z .z) (.n 1761 [0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1] (.n 878131 .z .z) (.n 1751 [2, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1] (.n 970856 .z .z) (.n 1747 [1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1] (.n 1141513 .z .z) (.n 1743 [0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1] (.n 388444 .z .z) (.n 1741 [1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1] (.n 840124 .z .z) .z .z) .z) (.n 1749 [0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1] (.n 464443 .z .z) (.n 1748 [2, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1] (.n 781199 (.n 380504 .z .z) .z) .z .z) .z)) (.n 1757 [2, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] (.n 813539 (.n 445184 .z .z) (.n 890369 .z .z)) (.n 1754 [2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1] (.n 465248 .z .z) (.n 1752 [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1] (.n 641551 .z .z) .z .z) .z) (.n 1758 [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] (.n 1120909 .z .z) .z .z))) (.n 1771 [1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1] (.n 692119 .z .z) (.n 1765 [1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1] (.n 278101 .z .z) (.n 1764 [0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1] (.n 834304 .z .z) (.n 1763 [2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1] (.n 968036 (.n 754178 .z .z) .z) .z .z) .z) (.n 1767 [0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1] (.n 1173811 .z .z) .z .z)) (.n 1779 [0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] (.n 654913 .z .z) (.n 1777 [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1] (.n 719863 .z .z) (.n 1773 [0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1] (.n 405604 .z .z) .z .z) .z) (.n 1780 [1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] (.n 1006234 .z .z) .z .z)))) (.n 1809 [0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1] (.n 122953 .z .z) (.n 1800 [0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1] (.n 842428 .z .z) (.n 1794 [0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1] (.n 1134544 .z .z) (.n 1792 [1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] (.n 1001548 .z .z) (.n 1786 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1] (.n 808828 .z .z) .z .z) .z) (.n 1799 [2, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1] (.n 451868 .z .z) (.n 1795 [1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1] (.n 378181 .z .z) .z .z) .z)) (.n 1804 [1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1] (.n 382171 .z .z) (.n 1803 [0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1] (.n 1146514 .z .z) (.n 1801 [1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1] (.n 1068739 .z .z) .z .z) .z) (.n 1807 [1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1] (.n 580438 .z .z) .z .z))) (.n 1822 [1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1] (.n 772033 .z .z) (.n 1816 [1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1] (.n 904759 .z .z) (.n 1815 [0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1] (.n 350488 .z .z) (.n 1810 [1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1] (.n 40984 .z .z) .z .z) .z) (.n 1818 [0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1] (.n 313141 .z .z) .z .z)) (.n 1837 [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1] (.n 479236 .z .z) (.n 1833 [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1] (.n 220111 .z .z) (.n 1830 [0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1] (.n 9634 .z .z) .z .z) .z) (.n 1839 [0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1] (.n 665611 .z .z) .z .z))))) (.n 1885 [1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1] (.n 70753 .z .z) (.n 1859 [2, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1] (.n 1126634 (.n 1071374 .z .z) (.n 1154264 .z .z)) (.n 1850 [2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1] (.n 702089 .z .z) (.n 1844 [2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] (.n 966716 .z .z) (.n 1843 [1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] (.n 536359 .z .z) (.n 1842 [0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] (.n 427183 .z .z) .z .z) .z) (.n 1849 [1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1] (.n 924373 .z .z) (.n 1845 [0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1] (.n 9934 .z .z) .z .z) .z)) (.n 1854 [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1] (.n 958681 .z .z) (.n 1853 [2, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1] (.n 868391 .z .z) (.n 1851 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1] (.n 724153 .z .z) .z .z) .z) (.n 1856 [2, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1] (.n 1157093 (.n 578546 .z .z) .z) .z .z))) (.n 1873 [1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] (.n 1106689 .z .z) (.n 1869 [0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1] (.n 1053856 .z .z) (.n 1867 [1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1] (.n 528571 .z .z) (.n 1860 [0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1] (.n 1054216 .z .z) .z .z) .z) (.n 1872 [0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] (.n 956278 .z .z) .z .z)) (.n 1879 [1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1] (.n 863248 .z .z) (.n 1876 [1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1] (.n 602941 .z .z) (.n 1875 [0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1] (.n 626929 .z .z) .z .z) .z) (.n 1881 [0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1] (.n 115198 .z .z) .z .z)))) (.n 1902 [0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1] (.n 1095703 .z .z) (.n 1895 [2, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1] (.n 317459 (.n 158729 (.n 79364 .z .z) .z) (.n 634919 .z .z)) (.n 1889 [2, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1] (.n 1173281 .z .z) (.n 1888 [1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1] (.n 1156054 .z .z) (.n 1887 [0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1] (.n 1104373 .z .z) .z .z) .z) (.n 1894 [1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1] (.n 722863 .z .z) (.n 1890 [0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1] (.n 1061581 .z .z) .z .z) .z)) (.n 1899 [0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1] (.n 305476 .z .z) (.n 1897 [1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1] (.n 44881 .z .z) (.n 1896 [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1] (.n 134644 .z .z) .z .z) .z) (.n 1901 [2, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1] (.n 165263 .z .z) .z .z))) (.n 1911 [0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1] (.n 728404 .z .z) (.n 1906 [1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1] (.n 924691 .z .z) (.n 1905 [0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1] (.n 410284 .z .z) (.n 1903 [1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1] (.n 759199 .z .z) .z .z) .z) (.n 1908 [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1] (.n 592123 .z .z) .z .z)) (.n 1918 [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1] (.n 838594 .z .z) (.n 1917 [0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1] (.n 151993 .z .z) (.n 1915 [1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1] (.n 602713 .z .z) .z .z) .z) (.n 1921 [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] (.n 370963 .z .z) .z .z)))))))

set_option maxRecDepth 100000 in
private def g5 : Grp :=
  (.n 2114 [2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] (.n 934343 (.n 467171 .z .z) .z) (.n 2019 [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1] (.n 330199 .z .z) (.n 1977 [0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1] (.n 1002304 .z .z) (.n 1951 [1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1] (.n 1098118 .z .z) (.n 1939 [1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1] (.n 826726 .z .z) (.n 1928 [2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] (.n 625133 (.n 312566 .z .z) .z) (.n 1926 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] (.n 898621 .z .z) (.n 1923 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1] (.n 685543 .z .z) .z .z) .z) (.n 1932 [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1] (.n 706726 .z .z) (.n 1931 [2, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1] (.n 103469 (.n 51734 .z .z) (.n 206939 .z .z)) .z .z) .z)) (.n 1945 [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1] (.n 296449 .z .z) (.n 1944 [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1] (.n 889348 .z .z) (.n 1941 [0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1] (.n 882256 .z .z) .z .z) .z) (.n 1947 [0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1] (.n 817774 .z .z) .z .z))) (.n 1968 [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1] (.n 269779 .z .z) (.n 1961 [2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] (.n 746786 .z .z) (.n 1958 [2, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1] (.n 691274 (.n 200654 .z .z) .z) (.n 1957 [1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1] (.n 601963 .z .z) .z .z) .z) (.n 1967 [2, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1] (.n 534779 (.n 267389 .z .z) (.n 1069559 .z .z)) (.n 1962 [0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1] (.n 256276 .z .z) .z .z) .z)) (.n 1974 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] (.n 550873 .z .z) (.n 1973 [2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1] (.n 632873 (.n 316436 .z .z) .z) (.n 1969 [1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1] (.n 89926 .z .z) .z .z) .z) (.n 1975 [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] (.n 971554 .z .z) .z .z)))) (.n 2001 [0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1] (.n 908221 .z .z) (.n 1989 [0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1] (.n 1127968 .z .z) (.n 1981 [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1] (.n 1003894 .z .z) (.n 1980 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1] (.n 647893 .z .z) (.n 1978 [1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1] (.n 1122031 .z .z) .z .z) .z) (.n 1987 [1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1] (.n 14983 .z .z) (.n 1983 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] (.n 1114504 .z .z) .z .z) .z)) (.n 1998 [0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1] (.n 50989 .z .z) (.n 1996 [1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1] (.n 191398 .z .z) (.n 1990 [1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1] (.n 769954 .z .z) .z .z) .z) (.n 1999 [1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1] (.n 16996 .z .z) .z .z))) (.n 2010 [0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1] (.n 107353 .z .z) (.n 2007 [0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1] (.n 1046821 .z .z) (.n 2005 [1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1] (.n 821701 .z .z) (.n 2004 [0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1] (.n 101314 .z .z) .z .z) .z) (.n 2009 [2, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1] (.n 846086 (.n 510278 .z .z) .z) .z .z)) (.n 2016 [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1] (.n 15838 .z .z) (.n 2013 [0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1] (.n 827074 .z .z) (.n 2011 [1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1] (.n 823714 .z .z) .z .z) .z) (.n 2017 [1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1] (.n 399244 .z .z) .z .z))))) (.n 2068 [1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1] (.n 541858 .z .z) (.n 2046 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] (.n 470578 .z .z) (.n 2031 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] (.n 238063 .z .z) (.n 2025 [0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] (.n 410653 .z .z) (.n 2024 [2, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1] (.n 648794 .z .z) (.n 2023 [1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1] (.n 764488 .z .z) .z .z) .z) (.n 2029 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1] (.n 1048453 .z .z) (.n 2027 [2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1] (.n 702236 .z .z) .z .z) .z)) (.n 2041 [1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1] (.n 1054426 .z .z) (.n 2040 [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1] (.n 799489 .z .z) (.n 2034 [0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1] (.n 505591 .z .z) .z .z) .z) (.n 2043 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] (.n 128536 .z .z) .z .z))) (.n 2055 [0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1] (.n 682144 .z .z) (.n 2052 [0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1] (.n 966733 .z .z) (.n 2049 [0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1] (.n 478204 .z .z) (.n 2047 [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] (.n 156859 .z .z) .z .z) .z) (.n 2054 [2, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1] (.n 238736 .z .z) .z .z)) (.n 2061 [0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1] (.n 186583 .z .z) (.n 2060 [2, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1] (.n 497489 (.n 248744 .z .z) .z) (.n 2059 [1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1] (.n 310573 .z .z) .z .z) .z) (.n 2063 [2, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1] (.n 808661 .z .z) .z .z)))) (.n 2089 [1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1] (.n 651883 .z .z) (.n 2077 [1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1] (.n 66496 .z .z) (.n 2073 [0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1] (.n 747511 .z .z) (.n 2071 [1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1] (.n 471241 .z .z) (.n 2069 [2, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1] (.n 833084 (.n 484274 .z .z) (.n 968549 .z .z)) .z .z) .z) (.n 2076 [0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1] (.n 199489 .z .z) (.n 2075 [2, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1] (.n 1002308 .z .z) .z .z) .z)) (.n 2083 [1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1] (.n 159754 .z .z) (.n 2082 [0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1] (.n 479263 .z .z) (.n 2079 [0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1] (.n 1104076 .z .z) .z .z) .z) (.n 2085 [0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1] (.n 863209 .z .z) .z .z))) (.n 2105 [2, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1] (.n 615449 .z .z) (.n 2100 [0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1] (.n 618061 .z .z) (.n 2098 [1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1] (.n 1073818 .z .z) (.n 2094 [0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1] (.n 240871 .z .z) .z .z) .z) (.n 2104 [1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1] (.n 664453 .z .z) .z .z)) (.n 2111 [2, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1] (.n 701381 (.n 220868 .z .z) .z) (.n 2109 [0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1] (.n 805921 .z .z) (.n 2106 [0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1] (.n 379669 .z .z) .z .z) .z) (.n 2112 [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1] (.n 135826 .z .z) .z .z)))))) (.n 2216 [2, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1] (.n 666713 (.n 333356 .z .z) .z) (.n 2171 [2, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1] (.n 227666 .z .z) (.n 2150 [2, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1] (.n 988241 (.n 794588 .z .z) .z) (.n 2131 [1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1] (.n 97789 .z .z) (.n 2124 [0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1] (.n 745369 .z .z) (.n 2123 [2, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1] (.n 1095086 (.n 1008278 .z .z) .z) (.n 2119 [1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1] (.n 59476 .z .z) .z .z) .z) (.n 2130 [0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1] (.n 293368 .z .z) (.n 2127 [0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1] (.n 676996 .z .z) .z .z) .z)) (.n 2139 [0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1] (.n 502558 .z .z) (.n 2137 [1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] (.n 505933 .z .z) (.n 2133 [0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1] (.n 803914 .z .z) .z .z) .z) (.n 2142 [0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1] (.n 1028146 .z .z) .z .z))) (.n 2160 [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1] (.n 781048 .z .z) (.n 2157 [0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1] (.n 18481 .z .z) (.n 2154 [0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1] (.n 794704 .z .z) (.n 2153 [2, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1] (.n 1053704 (.n 925514 .z .z) (.n 1117799 .z .z)) .z .z) .z) (.n 2159 [2, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1] (.n 789983 .z .z) .z .z)) (.n 2167 [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1] (.n 1003498 .z .z) (.n 2164 [1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1] (.n 848956 .z .z) (.n 2161 [1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1] (.n 1048279 .z .z) .z .z) .z) (.n 2170 [1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1] (.n 682999 .z .z) .z .z)))) (.n 2194 [1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1] (.n 956206 .z .z) (.n 2184 [0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1] (.n 682939 .z .z) (.n 2176 [1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1] (.n 378739 .z .z) (.n 2175 [0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1] (.n 1136218 .z .z) (.n 2173 [1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1] (.n 921163 .z .z) .z .z) .z) (.n 2182 [1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1] (.n 58573 .z .z) (.n 2178 [0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1] (.n 464611 .z .z) .z .z) .z)) (.n 2190 [0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1] (.n 433558 .z .z) (.n 2187 [0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1] (.n 730516 .z .z) (.n 2185 [1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1] (.n 1015576 .z .z) .z .z) .z) (.n 2191 [1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1] (.n 932449 .z .z) .z .z))) (.n 2207 [2, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1] (.n 747581 .z .z) (.n 2203 [1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1] (.n 704518 .z .z) (.n 2200 [1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1] (.n 163216 .z .z) (.n 2197 [1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1] (.n 1108834 .z .z) .z .z) .z) (.n 2205 [0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1] (.n 818758 .z .z) .z .z)) (.n 2213 [2, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1] (.n 709001 .z .z) (.n 2211 [0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1] (.n 471538 .z .z) (.n 2210 [2, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1] (.n 939689 (.n 469844 .z .z) .z) .z .z) .z) (.n 2214 [0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1] (.n 90946 .z .z) .z .z))))) (.n 2265 [0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1] (.n 950164 .z .z) (.n 2247 [0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1] (.n 618718 .z .z) (.n 2235 [0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1] (.n 1179124 .z .z) (.n 2227 [1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1] (.n 332716 .z .z) (.n 2226 [0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1] (.n 998149 .z .z) (.n 2220 [0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1] (.n 689896 .z .z) .z .z) .z) (.n 2233 [1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1] (.n 748219 .z .z) (.n 2229 [0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1] (.n 133156 .z .z) .z .z) .z)) (.n 2245 [1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1] (.n 595033 .z .z) (.n 2241 [0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1] (.n 776128 .z .z) (.n 2239 [1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1] (.n 487453 .z .z) .z .z) .z) (.n 2246 [2, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1] (.n 690119 (.n 198344 .z .z) .z) .z .z))) (.n 2256 [0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1] (.n 155104 .z .z) (.n 2252 [2, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1] (.n 249923 .z .z) (.n 2250 [0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1] (.n 1067416 .z .z) (.n 2249 [2, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1] (.n 856676 .z .z) .z .z) .z) (.n 2255 [2, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] (.n 923684 (.n 665474 .z .z) (.n 1052789 .z .z)) .z .z)) (.n 2262 [0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1] (.n 672643 .z .z) (.n 2261 [2, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1] (.n 1041611 (.n 901328 .z .z) .z) (.n 2259 [0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1] (.n 1020586 .z .z) .z .z) .z) (.n 2263 [1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1] (.n 1012144 .z .z) .z .z)))) (.n 2289 [0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1] (.n 913336 .z .z) (.n 2277 [0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1] (.n 865453 .z .z) (.n 2269 [1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1] (.n 251659 .z .z) (.n 2268 [0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1] (.n 754978 .z .z) (.n 2266 [1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1] (.n 710686 .z .z) .z .z) .z) (.n 2275 [1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1] (.n 585883 .z .z) (.n 2272 [1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1] (.n 418141 .z .z) .z .z) .z)) (.n 2284 [1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1] (.n 699598 .z .z) (.n 2280 [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1] (.n 424186 .z .z) (.n 2278 [1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1] (.n 288484 .z .z) .z .z) .z) (.n 2286 [0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1] (.n 270934 .z .z) .z .z))) (.n 2301 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1] (.n 572314 .z .z) (.n 2297 [2, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1] (.n 948386 (.n 714878 .z .z) .z) (.n 2295 [0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1] (.n 524431 .z .z) (.n 2293 [1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1] (.n 31516 .z .z) .z .z) .z) (.n 2298 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1] (.n 971623 .z .z) .z .z)) (.n 2305 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] (.n 644599 .z .z) (.n 2304 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] (.n 751903 .z .z) (.n 2302 [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1] (.n 190771 .z .z) .z .z) .z) (.n 2307 [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1] (.n 264859 .z .z) .z .z)))))))

set_option maxRecDepth 100000 in
private def g6 : Grp :=
  (.n 2502 [0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1] (.n 817276 .z .z) (.n 2407 [1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] (.n 713734 .z .z) (.n 2361 [0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1] (.n 931156 .z .z) (.n 2335 [1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1] (.n 590974 .z .z) (.n 2327 [2, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1] (.n 439589 (.n 219794 .z .z) (.n 700844 .z .z)) (.n 2319 [0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1] (.n 327988 .z .z) (.n 2318 [2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1] (.n 647804 .z .z) (.n 2317 [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1] (.n 761518 .z .z) .z .z) .z) (.n 2324 [2, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1] (.n 1173923 (.n 586961 .z .z) .z) (.n 2321 [2, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1] (.n 1087016 .z .z) .z .z) .z)) (.n 2333 [2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1] (.n 1087991 (.n 994088 .z .z) .z) (.n 2329 [1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1] (.n 592756 .z .z) (.n 2328 [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1] (.n 596374 .z .z) .z .z) .z) (.n 2334 [0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1] (.n 591028 .z .z) .z .z))) (.n 2349 [0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1] (.n 881398 .z .z) (.n 2341 [1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1] (.n 987469 .z .z) (.n 2337 [0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1] (.n 151174 .z .z) (.n 2336 [2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1] (.n 196991 .z .z) .z .z) .z) (.n 2347 [1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1] (.n 420463 .z .z) (.n 2343 [0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1] (.n 1140844 .z .z) .z .z) .z)) (.n 2358 [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1] (.n 1037194 .z .z) (.n 2356 [1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1] (.n 1097578 .z .z) (.n 2352 [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1] (.n 942121 .z .z) .z .z) .z) (.n 2359 [1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1] (.n 739696 .z .z) .z .z)))) (.n 2382 [0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1] (.n 749071 .z .z) (.n 2374 [1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1] (.n 504931 .z .z) (.n 2367 [0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1] (.n 1030156 .z .z) (.n 2365 [1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1] (.n 976801 .z .z) (.n 2364 [0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1] (.n 566614 .z .z) .z .z) .z) (.n 2370 [0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1] (.n 131938 .z .z) (.n 2369 [2, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1] (.n 245783 (.n 122891 .z .z) .z) .z .z) .z)) (.n 2380 [1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1] (.n 50059 .z .z) (.n 2379 [0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1] (.n 150178 .z .z) (.n 2377 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1] (.n 970663 .z .z) .z .z) .z) (.n 2381 [2, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1] (.n 410651 .z .z) .z .z))) (.n 2397 [0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1] (.n 985111 .z .z) (.n 2394 [0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1] (.n 993469 .z .z) (.n 2388 [0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1] (.n 376336 .z .z) (.n 2386 [1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1] (.n 106588 .z .z) .z .z) .z) (.n 2395 [1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1] (.n 331156 .z .z) .z .z)) (.n 2403 [0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1] (.n 312841 .z .z) (.n 2401 [1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] (.n 544411 .z .z) (.n 2400 [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1] (.n 451339 .z .z) .z .z) .z) (.n 2406 [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] (.n 959308 .z .z) .z .z))))) (.n 2454 [0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1] (.n 700066 .z .z) (.n 2433 [0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1] (.n 1138666 .z .z) (.n 2421 [0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1] (.n 894598 .z .z) (.n 2414 [2, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1] (.n 877616 .z .z) (.n 2412 [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1] (.n 807178 .z .z) (.n 2409 [0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1] (.n 22309 .z .z) .z .z) .z) (.n 2420 [2, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1] (.n 859829 (.n 429914 .z .z) .z) (.n 2419 [1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1] (.n 215698 .z .z) .z .z) .z)) (.n 2429 [2, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1] (.n 692684 (.n 203474 .z .z) .z) (.n 2424 [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1] (.n 739561 .z .z) (.n 2423 [2, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1] (.n 624686 .z .z) .z .z) .z) (.n 2430 [0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1] (.n 504964 .z .z) .z .z))) (.n 2442 [0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1] (.n 1148233 .z .z) (.n 2437 [1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1] (.n 824086 .z .z) (.n 2436 [0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1] (.n 108469 .z .z) (.n 2435 [2, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1] (.n 654206 (.n 126518 .z .z) .z) .z .z) .z) (.n 2439 [0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1] (.n 414811 .z .z) .z .z)) (.n 2451 [0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1] (.n 1008343 .z .z) (.n 2449 [1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1] (.n 1058113 .z .z) (.n 2443 [1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1] (.n 382744 .z .z) .z .z) .z) (.n 2452 [1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1] (.n 1124044 .z .z) .z .z)))) (.n 2479 [1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1] (.n 1079563 .z .z) (.n 2471 [2, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1] (.n 863741 (.n 545588 .z .z) .z) (.n 2466 [0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1] (.n 765439 .z .z) (.n 2465 [2, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1] (.n 728144 (.n 548789 (.n 274394 .z .z) .z) (.n 1097579 .z .z)) (.n 2460 [0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1] (.n 462961 .z .z) .z .z) .z) (.n 2469 [0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1] (.n 182716 .z .z) (.n 2467 [1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1] (.n 649111 .z .z) .z .z) .z)) (.n 2475 [0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1] (.n 401209 .z .z) (.n 2473 [1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1] (.n 235159 .z .z) (.n 2472 [0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1] (.n 705478 .z .z) .z .z) .z) (.n 2476 [1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1] (.n 527701 .z .z) .z .z))) (.n 2488 [1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1] (.n 328414 .z .z) (.n 2485 [1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1] (.n 1120978 .z .z) (.n 2483 [2, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1] (.n 878756 .z .z) (.n 2481 [0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1] (.n 817438 .z .z) .z .z) .z) (.n 2487 [0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1] (.n 985243 .z .z) .z .z)) (.n 2497 [1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1] (.n 524083 .z .z) (.n 2494 [1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1] (.n 146023 .z .z) (.n 2490 [0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1] (.n 1108606 .z .z) .z .z) .z) (.n 2499 [0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1] (.n 613768 .z .z) .z .z)))))) (.n 2592 [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1] (.n 1044613 .z .z) (.n 2556 [0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1] (.n 236383 .z .z) (.n 2527 [1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1] (.n 1064623 .z .z) (.n 2519 [2, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1] (.n 645113 .z .z) (.n 2513 [2, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1] (.n 674384 (.n 464069 .z .z) (.n 928139 .z .z)) (.n 2510 [2, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1] (.n 633053 (.n 316526 .z .z) .z) (.n 2508 [0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1] (.n 969901 .z .z) .z .z) .z) (.n 2515 [1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1] (.n 486991 .z .z) (.n 2514 [0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1] (.n 279079 .z .z) .z .z) .z)) (.n 2522 [2, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1] (.n 926621 .z .z) (.n 2521 [1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1] (.n 416074 .z .z) (.n 2520 [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1] (.n 66328 .z .z) .z .z) .z) (.n 2523 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1] (.n 798634 .z .z) .z .z))) (.n 2544 [0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1] (.n 475534 .z .z) (.n 2535 [0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1] (.n 849883 .z .z) (.n 2531 [2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1] (.n 164006 .z .z) (.n 2529 [0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1] (.n 294163 .z .z) .z .z) .z) (.n 2538 [0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1] (.n 457246 .z .z) .z .z)) (.n 2553 [0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1] (.n 102724 .z .z) (.n 2551 [1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1] (.n 684454 .z .z) (.n 2545 [1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1] (.n 946441 .z .z) .z .z) .z) (.n 2554 [1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1] (.n 428206 .z .z) .z .z)))) (.n 2574 [0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1] (.n 1003204 .z .z) (.n 2566 [1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] (.n 975709 .z .z) (.n 2560 [1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1] (.n 368311 .z .z) (.n 2559 [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1] (.n 1104934 .z .z) (.n 2557 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1] (.n 472759 .z .z) .z .z) .z) (.n 2565 [0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] (.n 563338 .z .z) (.n 2563 [1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1] (.n 589183 .z .z) .z .z) .z)) (.n 2572 [1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1] (.n 401938 .z .z) (.n 2568 [0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1] (.n 1028581 .z .z) (.n 2567 [2, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] (.n 719201 .z .z) .z .z) .z) (.n 2573 [2, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1] (.n 133979 .z .z) .z .z))) (.n 2581 [1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1] (.n 443686 .z .z) (.n 2579 [2, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1] (.n 301883 (.n 150941 .z .z) .z) (.n 2577 [0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1] (.n 353161 .z .z) (.n 2575 [1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1] (.n 1122331 .z .z) .z .z) .z) (.n 2580 [0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1] (.n 149164 .z .z) .z .z)) (.n 2589 [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] (.n 755299 .z .z) (.n 2587 [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1] (.n 976834 .z .z) (.n 2583 [0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1] (.n 965476 .z .z) .z .z) .z) (.n 2590 [1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] (.n 1039696 .z .z) .z .z))))) (.n 2631 [0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1] (.n 275419 .z .z) (.n 2616 [0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1] (.n 679864 .z .z) (.n 2606 [2, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1] (.n 914024 (.n 646154 .z .z) .z) (.n 2599 [1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1] (.n 510883 .z .z) (.n 2595 [0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1] (.n 354124 .z .z) (.n 2593 [1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1] (.n 1136134 .z .z) .z .z) .z) (.n 2605 [1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1] (.n 756568 .z .z) (.n 2601 [0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1] (.n 640333 .z .z) .z .z) .z)) (.n 2612 [2, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1] (.n 750533 (.n 375266 .z .z) .z) (.n 2610 [0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1] (.n 845326 .z .z) (.n 2607 [0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1] (.n 190213 .z .z) .z .z) .z) (.n 2615 [2, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1] (.n 159899 (.n 79949 .z .z) (.n 319799 .z .z)) .z .z))) (.n 2623 [1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1] (.n 955954 .z .z) (.n 2621 [2, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1] (.n 1036181 (.n 890468 .z .z) .z) (.n 2619 [0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1] (.n 922846 .z .z) (.n 2617 [1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1] (.n 226621 .z .z) .z .z) .z) (.n 2622 [0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1] (.n 504073 .z .z) .z .z)) (.n 2628 [0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1] (.n 24088 .z .z) (.n 2625 [0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1] (.n 66694 .z .z) (.n 2624 [2, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1] (.n 712616 .z .z) .z .z) .z) (.n 2629 [1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1] (.n 8029 .z .z) .z .z)))) (.n 2662 [1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1] (.n 219151 .z .z) (.n 2653 [1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1] (.n 243541 .z .z) (.n 2644 [1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1] (.n 278683 .z .z) (.n 2640 [0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1] (.n 493321 .z .z) (.n 2635 [1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1] (.n 1076173 .z .z) .z .z) .z) (.n 2652 [0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1] (.n 730624 .z .z) (.n 2646 [0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1] (.n 518929 .z .z) .z .z) .z)) (.n 2659 [1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1] (.n 1150249 .z .z) (.n 2658 [0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1] (.n 1086958 .z .z) (.n 2655 [0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1] (.n 319336 .z .z) .z .z) .z) (.n 2661 [0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1] (.n 657454 .z .z) .z .z))) (.n 2675 [2, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1] (.n 528824 (.n 106919 (.n 53459 (.n 26729 .z .z) .z) (.n 427679 (.n 213839 .z .z) .z)) (.n 933404 (.n 855359 (.n 684914 .z .z) .z) (.n 1057649 .z .z))) (.n 2670 [0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1] (.n 317431 .z .z) (.n 2669 [2, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1] (.n 977261 .z .z) (.n 2667 [0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1] (.n 522088 .z .z) .z .z) .z) (.n 2674 [1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1] (.n 872848 .z .z) .z .z)) (.n 2682 [0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1] (.n 226549 .z .z) (.n 2680 [1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1] (.n 410848 .z .z) (.n 2676 [0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1] (.n 996076 .z .z) .z .z) .z) (.n 2685 [0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1] (.n 829846 .z .z) .z .z)))))))

set_option maxRecDepth 100000 in
private def g7 : Grp :=
  (.n 2879 [2, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1] (.n 1171466 .z .z) (.n 2783 [2, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1] (.n 366629 (.n 183314 .z .z) (.n 733259 .z .z)) (.n 2739 [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1] (.n 1013293 .z .z) (.n 2709 [0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1] (.n 771508 .z .z) (.n 2696 [2, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1] (.n 92711 .z .z) (.n 2693 [2, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1] (.n 914063 (.n 457031 .z .z) .z) (.n 2691 [0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1] (.n 1135201 .z .z) (.n 2689 [1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1] (.n 906586 .z .z) .z .z) .z) (.n 2695 [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1] (.n 278134 .z .z) (.n 2694 [0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1] (.n 834403 .z .z) .z .z) .z)) (.n 2703 [0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1] (.n 869584 .z .z) (.n 2701 [1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1] (.n 645094 .z .z) (.n 2697 [0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1] (.n 898954 .z .z) .z .z) .z) (.n 2707 [1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1] (.n 27268 .z .z) .z .z))) (.n 2729 [2, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1] (.n 150113 (.n 75056 .z .z) .z) (.n 2724 [0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1] (.n 181069 .z .z) (.n 2721 [0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1] (.n 622546 .z .z) (.n 2719 [1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1] (.n 1043866 .z .z) .z .z) .z) (.n 2727 [0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1] (.n 169126 .z .z) (.n 2725 [1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1] (.n 454321 .z .z) .z .z) .z)) (.n 2732 [2, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1] (.n 96341 .z .z) (.n 2731 [1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1] (.n 289024 .z .z) (.n 2730 [0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1] (.n 867073 .z .z) .z .z) .z) (.n 2733 [0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1] (.n 20164 .z .z) .z .z)))) (.n 2761 [1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1] (.n 878989 .z .z) (.n 2752 [1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1] (.n 884893 .z .z) (.n 2746 [1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1] (.n 969373 .z .z) (.n 2742 [0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1] (.n 950206 .z .z) (.n 2740 [1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1] (.n 1125694 .z .z) .z .z) .z) (.n 2748 [0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1] (.n 689341 .z .z) (.n 2747 [2, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1] (.n 467279 (.n 233639 (.n 192554 (.n 116819 .z .z) .z) (.n 385109 (.n 358544 .z .z) .z)) (.n 770219 (.n 717089 (.n 687224 .z .z) .z) (.n 934559 .z .z))) .z .z) .z)) (.n 2757 [0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1] (.n 780511 .z .z) (.n 2755 [1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1] (.n 550276 .z .z) (.n 2754 [0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1] (.n 468934 .z .z) .z .z) .z) (.n 2760 [0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1] (.n 273178 .z .z) .z .z))) (.n 2775 [0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1] (.n 126748 .z .z) (.n 2770 [1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1] (.n 447874 .z .z) (.n 2764 [1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1] (.n 460216 .z .z) (.n 2763 [0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1] (.n 198754 .z .z) .z .z) .z) (.n 2773 [1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1] (.n 240868 .z .z) .z .z)) (.n 2778 [0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1] (.n 116626 .z .z) (.n 2777 [2, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1] (.n 670691 .z .z) (.n 2776 [1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1] (.n 830179 .z .z) .z .z) .z) (.n 2782 [1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1] (.n 1017883 .z .z) .z .z))))) (.n 2833 [1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1] (.n 182359 .z .z) (.n 2803 [1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1] (.n 907774 .z .z) (.n 2795 [2, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1] (.n 667883 (.n 333941 .z .z) .z) (.n 2789 [2, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1] (.n 509039 (.n 254519 .z .z) (.n 1018079 .z .z)) (.n 2786 [2, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1] (.n 47303 (.n 23651 .z .z) .z) (.n 2784 [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1] (.n 425731 .z .z) .z .z) .z) (.n 2793 [0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1] (.n 101476 .z .z) (.n 2791 [1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1] (.n 1060531 .z .z) .z .z) .z)) (.n 2799 [0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1] (.n 505231 .z .z) (.n 2797 [1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1] (.n 544246 .z .z) (.n 2796 [0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1] (.n 450844 .z .z) .z .z) .z) (.n 2802 [0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1] (.n 359533 .z .z) .z .z))) (.n 2825 [2, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1] (.n 484799 (.n 242399 .z .z) .z) (.n 2820 [0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1] (.n 877996 .z .z) (.n 2814 [0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1] (.n 288451 .z .z) (.n 2805 [0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1] (.n 695509 .z .z) .z .z) .z) (.n 2822 [2, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1] (.n 754163 (.n 377081 .z .z) .z) .z .z)) (.n 2829 [0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] (.n 788371 .z .z) (.n 2827 [1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1] (.n 1056901 .z .z) (.n 2826 [0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1] (.n 806914 .z .z) .z .z) .z) (.n 2832 [0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1] (.n 547078 .z .z) .z .z)))) (.n 2859 [0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1] (.n 227431 .z .z) (.n 2845 [1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1] (.n 166948 .z .z) (.n 2841 [0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1] (.n 1136548 .z .z) (.n 2839 [1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1] (.n 531928 .z .z) (.n 2835 [0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1] (.n 507469 .z .z) .z .z) .z) (.n 2843 [2, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1] (.n 782891 .z .z) (.n 2842 [1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1] (.n 1166779 .z .z) .z .z) .z)) (.n 2854 [1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1] (.n 1088008 .z .z) (.n 2848 [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1] (.n 800974 .z .z) (.n 2847 [0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1] (.n 39133 .z .z) .z .z) .z) (.n 2857 [1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1] (.n 502096 .z .z) .z .z))) (.n 2869 [1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1] (.n 872389 .z .z) (.n 2865 [0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1] (.n 3394 .z .z) (.n 2863 [1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1] (.n 836584 .z .z) (.n 2862 [0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1] (.n 145963 .z .z) .z .z) .z) (.n 2868 [0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1] (.n 253378 .z .z) .z .z)) (.n 2877 [0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1] (.n 1088038 .z .z) (.n 2875 [1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] (.n 1018513 .z .z) (.n 2872 [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1] (.n 267661 .z .z) .z .z) .z) (.n 2878 [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1] (.n 1150609 .z .z) .z .z)))))) (.n 2976 [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1] (.n 646699 .z .z) (.n 2927 [2, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1] (.n 194366 .z .z) (.n 2907 [0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1] (.n 5116 .z .z) (.n 2893 [1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1] (.n 540913 .z .z) (.n 2887 [1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1] (.n 1065118 .z .z) (.n 2882 [2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1] (.n 937676 .z .z) (.n 2880 [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1] (.n 165823 .z .z) .z .z) .z) (.n 2889 [0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1] (.n 898888 .z .z) (.n 2888 [2, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1] (.n 1142969 (.n 571484 .z .z) .z) .z .z) .z)) (.n 2904 [0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1] (.n 220009 .z .z) (.n 2898 [0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1] (.n 535786 .z .z) (.n 2895 [0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1] (.n 1082203 .z .z) .z .z) .z) (.n 2905 [1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1] (.n 73336 .z .z) .z .z))) (.n 2918 [2, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1] (.n 933551 .z .z) (.n 2916 [0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1] (.n 128698 .z .z) (.n 2911 [1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1] (.n 389179 .z .z) (.n 2910 [0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1] (.n 1167538 .z .z) .z .z) .z) (.n 2917 [1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1] (.n 436864 .z .z) .z .z)) (.n 2924 [2, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1] (.n 84494 .z .z) (.n 2923 [1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1] (.n 253483 .z .z) (.n 2919 [0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1] (.n 195394 .z .z) .z .z) .z) (.n 2925 [0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1] (.n 567403 .z .z) .z .z)))) (.n 2949 [0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1] (.n 890269 .z .z) (.n 2939 [2, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1] (.n 624953 (.n 312476 .z .z) .z) (.n 2933 [2, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1] (.n 252779 (.n 126389 .z .z) (.n 505559 .z .z)) (.n 2932 [1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1] (.n 334783 .z .z) (.n 2928 [0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1] (.n 638851 .z .z) .z .z) .z) (.n 2937 [0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1] (.n 897001 .z .z) (.n 2935 [1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1] (.n 250141 .z .z) .z .z) .z)) (.n 2946 [0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1] (.n 460948 .z .z) (.n 2941 [1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1] (.n 839356 .z .z) (.n 2940 [0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1] (.n 154279 .z .z) .z .z) .z) (.n 2947 [1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1] (.n 153649 .z .z) .z .z))) (.n 2962 [1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1] (.n 926803 .z .z) (.n 2956 [1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1] (.n 637294 .z .z) (.n 2953 [1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1] (.n 220078 .z .z) (.n 2950 [1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1] (.n 690721 .z .z) .z .z) .z) (.n 2958 [0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1] (.n 186256 .z .z) .z .z)) (.n 2971 [1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1] (.n 258061 .z .z) (.n 2969 [2, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1] (.n 723689 (.n 385934 (.n 361844 (.n 265484 .z .z) .z) (.n 702074 (.n 530969 .z .z) .z)) (.n 941984 (.n 783914 (.n 771869 .z .z) .z) (.n 1061939 .z .z))) (.n 2968 [1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1] (.n 924328 .z .z) .z .z) .z) (.n 2975 [2, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] (.n 1174733 .z .z) .z .z))))) (.n 3029 [2, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] (.n 65471 .z .z) (.n 3000 [0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1] (.n 77086 .z .z) (.n 2988 [0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1] (.n 1027783 .z .z) (.n 2982 [0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1] (.n 503578 .z .z) (.n 2981 [2, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1] (.n 701726 (.n 221558 .z .z) .z) (.n 2979 [0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1] (.n 812131 .z .z) .z .z) .z) (.n 2984 [2, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1] (.n 318596 .z .z) (.n 2983 [1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1] (.n 955789 .z .z) .z .z) .z)) (.n 2995 [1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1] (.n 16873 .z .z) (.n 2991 [0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1] (.n 985909 .z .z) (.n 2989 [1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1] (.n 1130524 .z .z) .z .z) .z) (.n 2997 [0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1] (.n 1073128 .z .z) .z .z))) (.n 3019 [1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] (.n 832369 .z .z) (.n 3017 [2, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1] (.n 1091126 (.n 1000358 .z .z) .z) (.n 3013 [1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1] (.n 219691 .z .z) (.n 3009 [0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1] (.n 318781 .z .z) .z .z) .z) (.n 3018 [0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] (.n 133318 .z .z) .z .z)) (.n 3027 [0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] (.n 589243 .z .z) (.n 3021 [0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] (.n 1157509 .z .z) (.n 3020 [2, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] (.n 1065386 .z .z) .z .z) .z) (.n 3028 [1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] (.n 196414 .z .z) .z .z)))) (.n 3052 [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1] (.n 1119886 .z .z) (.n 3042 [0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1] (.n 1049734 .z .z) (.n 3035 [2, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1] (.n 833744 (.n 485594 (.n 251954 .z .z) (.n 503909 .z .z)) (.n 1007819 (.n 971189 .z .z) .z)) (.n 3034 [1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1] (.n 549778 .z .z) (.n 3030 [0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1] (.n 7726 .z .z) .z .z) .z) (.n 3040 [1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1] (.n 1113253 .z .z) (.n 3036 [0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] (.n 600406 .z .z) .z .z) .z)) (.n 3049 [1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] (.n 879319 .z .z) (.n 3048 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] (.n 274168 .z .z) (.n 3043 [1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1] (.n 1137841 .z .z) .z .z) .z) (.n 3051 [0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1] (.n 995869 .z .z) .z .z))) (.n 3063 [0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1] (.n 1181593 .z .z) (.n 3058 [1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] (.n 1180969 .z .z) (.n 3057 [0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] (.n 1179118 .z .z) (.n 3055 [1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] (.n 1142098 .z .z) .z .z) .z) (.n 3061 [1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] (.n 1177573 .z .z) .z .z)) (.n 3066 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] (.n 1181701 .z .z) (.n 3065 [2, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1] (.n 1181861 .z .z) (.n 3064 [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1] (.n 1181794 .z .z) .z .z) .z) (.n 3070 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (.n 1181893 .z .z) .z .z)))))))

set_option maxRecDepth 100000 in
private def G : Grp :=
  (.n 1553 [2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1] (.n 776453 (.n 388226 .z .z) .z) (.n 787 [1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0] (.n 1150918 .z .z) (.n 392 [2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0] (.n 597884 (.n 13874 .z .z) .z) g0 g1) (.n 1167 [0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] (.n 642511 .z .z) g2 g3)) (.n 2313 [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1] (.n 427318 .z .z) (.n 1922 [2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] (.n 517619 (.n 258809 .z .z) .z) g4 g5) (.n 2688 [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1] (.n 355969 .z .z) g6 g7)))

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
private theorem r_0 : rowOK ps [2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1] (.n 776453 (.n 388226 .z .z) .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowOK ps [1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0] (.n 1150918 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowOK ps [2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0] (.n 597884 (.n 13874 .z .z) .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowOK ps [0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] (.n 642511 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowOK ps [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1] (.n 427318 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowOK ps [2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] (.n 517619 (.n 258809 .z .z) .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowOK ps [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1] (.n 355969 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowOK ps) = true :=
  (Grp.allg_of r_0 (Grp.allg_of r_1 (Grp.allg_of r_2 c_g0 c_g1) (Grp.allg_of r_3 c_g2 c_g3)) (Grp.allg_of r_4 (Grp.allg_of r_5 c_g4 c_g5) (Grp.allg_of r_6 c_g6 c_g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initOK ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point with 231 prime factors has exactly three non-doubling primes. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 231)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleM (by decide)
    (obstructionG (by norm_num) ps NE G (certified (by decide)) hnd hinit hrows) hs h hK

end Case231


end BlockK3B

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H3_R1.H2 := by
  intro n hs h hK
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · exact BlockK3B.Case225.family hs h hK
  · exact BlockK3B.Case231.family hs h hK
