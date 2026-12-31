import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H4_R1
import Mathlib
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# No squarefree fixed point with 203, 217, 219, 237, 253 prime factors

The prime cycle has at most `B = Ω(2^r + 1)` multipliers other than one, so after one of them some
window of `L = (r - 1) / B` positions is all unit steps, which forces minus one modulo
3, 5, 11, 13, 19, 29. The last multiplier is followed by at least `L` unit steps, so it has no
prime factor `l` with `2^o = 1 (mod l)` for some `o ≤ L` (else `l` divides a prime of the cycle).
The kernel checks a closed table of (unused product, residues) states, entered after each
multiplier other than one (packed 21 bits per residue), whose unit runs die; no step by the
whole remaining product returns to minus one.
Prime factors of `2^r + 1` (with multiplicity):

* 203: 3, 43, 59, 3033169, 596834617, 3692022713, 252715814615565962418688965855731
* 217: 3, 43, 16233337, 715827883, 140508608590164280225934233098866842745808905947
* 219: 3, 3, 1753, 9070197542196643, 1795918038741070627, 3278244690156222434135906137
* 237: 3, 3, 647011, 13664473, 201487636602438195784363, 13775694692898492184744709216599873
* 253: 3, 683, 4049, 85009, 2796203, 31797547, 81776791273, 2822551529460330847604262086149015242689
-/

namespace BlockKG1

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

end BlockKG1
namespace BlockKG1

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
  ⟨7, 3, [2, 3]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨1753, 7, [2, 2, 2, 3, 73]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨4049, 3, [2, 2, 2, 2, 11, 23]⟩,
  ⟨85009, 13, [2, 2, 2, 2, 3, 7, 11, 23]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨647011, 7, [2, 3, 3, 5, 7, 13, 79]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨2796203, 5, [2, 23, 89, 683]⟩,
  ⟨2179, 7, [2, 3, 3, 11, 11]⟩,
  ⟨3033169, 7, [2, 2, 2, 2, 3, 29, 2179]⟩,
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
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨122503, 5, [2, 3, 17, 1201]⟩,
  ⟨596834617, 5, [2, 2, 2, 3, 7, 29, 122503]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨331, 3, [2, 3, 5, 11]⟩,
  ⟨715827883, 5, [2, 3, 7, 11, 31, 151, 331]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨20857, 10, [2, 2, 2, 3, 11, 79]⟩,
  ⟨3692022713, 6, [2, 2, 2, 7, 29, 109, 20857]⟩,
  ⟨1151, 17, [2, 5, 5, 23]⟩,
  ⟨11701, 6, [2, 2, 3, 3, 5, 5, 13]⟩,
  ⟨81776791273, 5, [2, 2, 2, 3, 11, 23, 1151, 11701]⟩,
  ⟨2399, 11, [2, 11, 109]⟩,
  ⟨4799, 7, [2, 2399]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨7297, 5, [2, 2, 2, 2, 2, 2, 2, 3, 19]⟩,
  ⟨1438370047, 3, [2, 3, 3, 47, 233, 7297]⟩,
  ⟨9070197542196643, 3, [2, 3, 3, 73, 4799, 1438370047]⟩,
  ⟨811, 3, [2, 3, 3, 3, 3, 5]⟩,
  ⟨12377, 6, [2, 2, 2, 7, 13, 17]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨643, 11, [2, 3, 107]⟩,
  ⟨2647, 3, [2, 3, 3, 3, 7, 7]⟩,
  ⟨408485041, 14, [2, 2, 2, 2, 3, 5, 643, 2647]⟩,
  ⟨1795918038741070627, 3, [2, 3, 73, 811, 12377, 408485041]⟩,
  ⟨2731, 3, [2, 3, 5, 7, 13]⟩,
  ⟨8191, 17, [2, 3, 3, 5, 7, 13]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨389, 2, [2, 2, 97]⟩,
  ⟨121369, 7, [2, 2, 2, 3, 13, 389]⟩,
  ⟨22366891, 3, [2, 3, 3, 5, 7, 13, 2731]⟩,
  ⟨201487636602438195784363, 3, [2, 3, 7, 79, 2731, 8191, 121369, 22366891]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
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
  ⟨61, 2, [2, 2, 3, 5]⟩,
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
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨46171, 3, [2, 3, 3, 3, 3, 3, 5, 19]⟩,
  ⟨317, 2, [2, 2, 79]⟩,
  ⟨467, 2, [2, 233]⟩,
  ⟨5921561, 3, [2, 2, 2, 5, 317, 467]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨45667, 2, [2, 3, 3, 43, 59]⟩,
  ⟨19489, 19, [2, 2, 2, 2, 2, 3, 7, 29]⟩,
  ⟨10991797, 2, [2, 2, 3, 47, 19489]⟩,
  ⟨18352749034766639, 11, [2, 101, 181, 45667, 10991797]⟩,
  ⟨13775694692898492184744709216599873, 5, [2, 2, 2, 2, 2, 2, 3, 79, 181, 46171, 5921561, 18352749034766639]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨773, 2, [2, 2, 193]⟩,
  ⟨4268507, 2, [2, 11, 251, 773]⟩,
  ⟨271, 6, [2, 3, 3, 3, 5]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨2662501, 2, [2, 2, 3, 5, 5, 5, 5, 5, 71]⟩,
  ⟨15975007, 3, [2, 3, 2662501]⟩,
  ⟨17316907589, 2, [2, 2, 271, 15975007]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨11411, 7, [2, 5, 7, 163]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨3769, 7, [2, 2, 2, 3, 157]⟩,
  ⟨4481, 3, [2, 2, 2, 2, 2, 2, 2, 5, 7]⟩,
  ⟨53773, 2, [2, 2, 3, 4481]⟩,
  ⟨2026704371, 2, [2, 5, 3769, 53773]⟩,
  ⟨1202589626029013, 2, [2, 2, 13, 11411, 2026704371]⟩,
  ⟨2822551529460330847604262086149015242689, 3, [2, 2, 2, 2, 2, 2, 11, 23, 37, 53, 4268507, 17316907589, 1202589626029013]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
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
  ⟨140508608590164280225934233098866842745808905947, 3, [2, 3, 3, 7, 19, 31, 41, 173, 193, 1383024343164703714773338645150499011]⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem certificates_valid : checkAll certificates [] = true := by decide +kernel
theorem certified {factors : List ℕ}
    (h : factors.all (fun p => (certificates.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound certificates [] (by simp) certificates_valid
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)


end BlockKG1

namespace BlockKG1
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

/-- As `MultiplierTestM`, and no prime of `S` divides a prime of the cycle. -/
def MultiplierTestB (r : ℕ) [NeZero r] (S : List ℕ) : Prop :=
  ∀ P d : Fin r → ℕ, (∀ i, Nat.Coprime (P i) Mq) → (∀ i, ∀ ℓ ∈ S, ¬ ℓ ∣ P i) →
    (∀ i, 2 * P (i + 1) + 1 = d i * P i) →
    (∏ i, d i) = 2 ^ r + 1 → (univ.filter (fun i => d i ≠ 1)).card ≤ 3 → False

private theorem fixed_point_impossibleB {n r : ℕ} [NeZero r] (hr : 22 ≤ r) {S : List ℕ}
    (hSb : ∀ ℓ ∈ S, 2 ≤ ℓ ∧ ℓ < 2 ^ (r - 1))
    (test : MultiplierTestB r S) (hs : Squarefree n) (hcard : n.primeFactors.card = r)
    (hK : (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3) :
    OeisA245211.a n ≠ n := by
  intro ha
  obtain ⟨p, d, hp, hrec, hd, hc⟩ := squarefree_cycle3 hs ha hcard (by omega)
  have boundM : Mq < 2 ^ (r-1) :=
    calc
      Mq < 2 ^ 21 := by norm_num
      _ ≤ 2 ^ (r-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine test p d (fun i => ?_) (fun i ℓ hℓ hdv => ?_) (fun i => ?_) hd (hc.trans hK.le)
  · exact (Nat.Prime.coprime_iff_not_dvd (hp i).1).2 (fun h =>
      absurd (Nat.le_of_dvd (by norm_num) h) (Nat.not_le.mpr (boundM.trans (hp i).2)))
  · rcases (Nat.Prime.eq_one_or_self_of_dvd (hp i).1 ℓ hdv) with h1 | h1
    · have := (hSb ℓ hℓ).1
      omega
    · have := (hSb ℓ hℓ).2
      have := (hp i).2
      omega
  · have idx : i + 1 = ⟨(i.val + 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩ := by
      apply Fin.ext
      change (i.val + (1 % r)) % r = (i.val + 1) % r
      rw [Nat.mod_eq_of_lt (by omega : 1 < r)]
    rw [idx]
    exact hrec i

/-- The number of multipliers other than one is at most the number of prime factors of their
product, counted with multiplicity. -/
theorem card_nonunit_le {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (s : Finset ι) :
    (∀ i ∈ s, d i ≠ 0) →
      (s.filter (fun i => d i ≠ 1)).card ≤ ArithmeticFunction.cardFactors (∏ i ∈ s, d i) := by
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih h0
  have hda : d a ≠ 0 := h0 a (by simp)
  have hs0 : (∏ i ∈ s, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => h0 i (by simp [hi])
  have ih' := ih (fun i hi => h0 i (by simp [hi]))
  rw [Finset.filter_insert, Finset.prod_insert ha, ArithmeticFunction.cardFactors_mul hda hs0]
  by_cases h1 : d a = 1
  · rw [if_neg (by simp [h1])]
    omega
  · rw [if_pos h1, Finset.card_insert_of_notMem (by simp [ha])]
    have : 0 < ArithmeticFunction.cardFactors (d a) :=
      ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)
    omega

theorem cardFactors_list_prod {L : List ℕ} (hL : ∀ q ∈ L, q.Prime) :
    ArithmeticFunction.cardFactors L.prod = L.length := by
  rw [ArithmeticFunction.cardFactors_apply]
  exact ((Nat.primeFactorsList_unique rfl hL).length_eq).symm

/-- A prime cycle with multiplier product `2^r + 1`, at most `B` multipliers other than one,
primes coprime to `Mq` and to every prime of `S`. -/
def MultiplierTestC (r : ℕ) [NeZero r] (S : List ℕ) (B : ℕ) : Prop :=
  ∀ P d : Fin r → ℕ, (∀ i, Nat.Coprime (P i) Mq) → (∀ i, ∀ ℓ ∈ S, ¬ ℓ ∣ P i) →
    (∀ i, 2 * P (i + 1) + 1 = d i * P i) →
    (∏ i, d i) = 2 ^ r + 1 → (univ.filter (fun i => d i ≠ 1)).card ≤ B → False

private theorem fixed_point_impossibleC {n r : ℕ} [NeZero r] (hr : 22 ≤ r) {S : List ℕ} {B : ℕ}
    (hSb : ∀ ℓ ∈ S, 2 ≤ ℓ ∧ ℓ < 2 ^ (r - 1)) (TL : List ℕ) (hTL : ∀ q ∈ TL, q.Prime)
    (hTp : TL.prod = 2 ^ r + 1) (hTB : TL.length = B)
    (test : MultiplierTestC r S B) (hs : Squarefree n) (hcard : n.primeFactors.card = r) :
    OeisA245211.a n ≠ n := by
  intro ha
  obtain ⟨p, d, hp, hrec, hd, -⟩ := squarefree_cycle3 hs ha hcard (by omega)
  have boundM : Mq < 2 ^ (r-1) :=
    calc
      Mq < 2 ^ 21 := by norm_num
      _ ≤ 2 ^ (r-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h0 : ∀ i ∈ (univ : Finset (Fin r)), d i ≠ 0 := by
    intro i _ hz
    have hzero := Finset.prod_eq_zero (Finset.mem_univ i) hz
    rw [hd] at hzero
    exact absurd hzero (Nat.add_one_ne_zero _)
  have hcardB : (univ.filter (fun i => d i ≠ 1)).card ≤ B :=
    calc
      _ ≤ ArithmeticFunction.cardFactors (∏ i, d i) := card_nonunit_le d univ h0
      _ = B := by rw [hd, ← hTp, cardFactors_list_prod hTL, hTB]
  refine test p d (fun i => ?_) (fun i ℓ hℓ hdv => ?_) (fun i => ?_) hd hcardB
  · exact (Nat.Prime.coprime_iff_not_dvd (hp i).1).2 (fun h =>
      absurd (Nat.le_of_dvd (by norm_num) h) (Nat.not_le.mpr (boundM.trans (hp i).2)))
  · rcases (Nat.Prime.eq_one_or_self_of_dvd (hp i).1 ℓ hdv) with h1 | h1
    · have := (hSb ℓ hℓ).1
      omega
    · have := (hSb ℓ hℓ).2
      have := (hp i).2
      omega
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

def _root_.BlockKG1.Common.Tree.allk : Tree → (ℕ → Bool) → Bool
  | .z, _ => true
  | .n c l r, f => f c && l.allk f && r.allk f

theorem _root_.BlockKG1.Common.Tree.allk_mem (t : Tree) : ∀ (f : ℕ → Bool) (k : ℕ),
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

/- Variant: the last multiplier has no prime of small order. -/

theorem ppProd_pos : ∀ L : List (ℕ × ℕ), (∀ x ∈ L, x.1.Prime) → 0 < ppProd L
  | [], _ => by simp [ppProd]
  | (p, a) :: L, h => by
      simp only [ppProd]
      exact Nat.mul_pos (pow_pos (h (p, a) (by simp)).pos a)
        (ppProd_pos L (fun x hx => h x (by simp [hx])))

/-- Divisors of `ppProd L` with no prime factor in `S`. -/
def genB (S : List ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, a) :: L => if p ∈ S then genB S L else
      (List.range (a + 1)).flatMap fun f => (genB S L).map fun m => p ^ f * m

theorem genB_complete (S : List ℕ) : ∀ L : List (ℕ × ℕ), (∀ x ∈ L, x.1.Prime) →
    (L.map Prod.fst).Nodup → ∀ d, d ∣ ppProd L → (∀ ℓ ∈ S, ¬ ℓ ∣ d) → d ∈ genB S L
  | [], _, _, d, hd, _ => by
      simp only [ppProd, Nat.dvd_one] at hd
      simp [genB, hd]
  | (p, a) :: L, hp, hnd, d, hd, hS => by
      obtain ⟨f, hf, he⟩ := split_dvd hp hnd hd
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hS' : ∀ ℓ ∈ S, ¬ ℓ ∣ Nat.gcd d (ppProd L) := fun ℓ hℓ h =>
        hS ℓ hℓ (h.trans (Nat.gcd_dvd_left _ _))
      have ih := genB_complete S L (fun x hx => hp x (by simp [hx])) hnd.2 _
        (Nat.gcd_dvd_right d (ppProd L)) hS'
      by_cases hpS : p ∈ S
      · have hf0 : f = 0 := by
          by_contra hf0
          have hpd : p ∣ d := by
            rw [he]
            exact Dvd.dvd.mul_right (dvd_pow_self p hf0) _
          exact hS p hpS hpd
        subst hf0
        have hdg : d = Nat.gcd d (ppProd L) := by
          rw [pow_zero, one_mul] at he
          exact he
        simp only [genB, hpS, if_true]
        rw [hdg]
        exact ih
      · simp only [genB, hpS, if_false, List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨f, by omega, _, ih, he.symm⟩

/-- Second multiplier `R / k`, leaving `k` for the last step. -/
def trans2 (R k x : ℕ) : Bool :=
  (k == R) || !(liveM (advM (R / k) x)) ||
    (if k == 1 then !(advM (R / k) x == bM) else tailM k 29 (advM (R / k) x))

def rowB (S ps : List ℕ) (e : List ℕ) (t : Tree) : Bool :=
  (e.length == ps.length) && (ppProd (ps.zip e) != 1) &&
    (t.allk fun x => !(liveM (advM 1 x)) || t.memk (advM 1 x)) &&
    (genB S (ps.zip e)).all fun k => t.allk fun x => trans2 (ppProd (ps.zip e)) k x

def invB (S ps : List ℕ) (N : ℕ) (G : Grp) (c R x : ℕ) : Prop :=
  if c = 0 then R = N ∧ x = bM
  else if c = 1 then (R = 1 ∧ x ≠ bM) ∨
    (∃ k e t, G.find k = some (e, t) ∧ ppProd (ps.zip e) = R ∧ t.memk x = true)
  else if c = 2 then (R = 1 ∧ x ≠ bM) ∨
    (R ≠ 1 ∧ ((∃ ℓ ∈ S, ℓ ∣ R) ∨ ∃ n, tailM R n x = true))
  else R ≠ 1 ∨ x ≠ bM

theorem row_unit {S ps : List ℕ} {G : Grp} (hrows : G.allg (rowB S ps) = true)
    {k : ℕ} {e : List ℕ} {t : Tree} (hf : G.find k = some (e, t)) {x : ℕ}
    (hm : t.memk x = true) :
    ppProd (ps.zip e) ≠ 1 ∧ (!(liveM (advM 1 x)) || t.memk (advM 1 x)) = true := by
  have hrow := Grp.allg_find G _ k e t hrows hf
  simp only [rowB, Bool.and_eq_true, bne_iff_ne] at hrow
  obtain ⟨⟨⟨_, h1⟩, hu⟩, _⟩ := hrow
  exact ⟨h1, Tree.allk_mem t _ x hu hm⟩

theorem row_two {S ps : List ℕ} {G : Grp} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (hrows : G.allg (rowB S ps) = true)
    {k : ℕ} {e : List ℕ} {t : Tree} (hf : G.find k = some (e, t)) {x : ℕ}
    (hm : t.memk x = true) {k3 : ℕ} (hdiv : k3 ∣ ppProd (ps.zip e)) (hS : ∀ ℓ ∈ S, ¬ ℓ ∣ k3) :
    trans2 (ppProd (ps.zip e)) k3 x = true := by
  have hrow := Grp.allg_find G _ k e t hrows hf
  simp only [rowB, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hrow
  obtain ⟨⟨⟨hlen, _⟩, _⟩, hall⟩ := hrow
  have hmem : k3 ∈ genB S (ps.zip e) :=
    genB_complete S _ (zip_prime hps) (zip_nodup (e := e) hnd (by omega)) k3 hdiv hS
  exact Tree.allk_mem t _ x (List.all_eq_true.mp hall k3 hmem) hm

theorem inv_stepB {S ps NE : List ℕ} {N : ℕ} {G : Grp}
    (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) (hS2 : ∀ ℓ ∈ S, 2 ≤ ℓ)
    (hinit : initOK ps NE N G = true)
    (hrows : G.allg (rowB S ps) = true)
    {c R d x : ℕ} (h : invB S ps N G c R x) (hxM : x < Mq)
    (hlx : liveM x = true) (hdiv : d ∣ R) (hdpos : 0 < d)
    (hlive : liveM (advM d x) = true)
    (hc : (c + if d = 1 then 0 else 1) ≤ 3)
    (hsm3 : c = 2 → d ≠ 1 → ∀ ℓ ∈ S, ¬ ℓ ∣ d) :
    invB S ps N G (c + if d = 1 then 0 else 1) (R / d) (advM d x) := by
  obtain ⟨k, rfl⟩ := hdiv
  rw [Nat.mul_div_cancel_left k hdpos]
  by_cases hd1 : d = 1
  · subst hd1
    simp only [one_mul] at h
    simp only [if_true, add_zero, one_mul] at hc ⊢
    rcases c with _ | _ | _ | c
    · simp only [invB, if_true] at h ⊢
      obtain ⟨h1, rfl⟩ := h
      exact ⟨h1, unit_baseM⟩
    · simp only [invB, one_ne_zero, if_false, if_true] at h ⊢
      rcases h with ⟨h1, hb⟩ | ⟨j, e, t, hf, hR, hm⟩
      · exact Or.inl ⟨h1, unit_neM hxM hb⟩
      · refine Or.inr ⟨j, e, t, hf, hR, ?_⟩
        have H := (row_unit hrows hf hm).2
        simpa [hlive] using H
    · simp only [invB, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, if_true] at h ⊢
      rcases h with ⟨h1, hb⟩ | ⟨h1, hs | ⟨n, hn⟩⟩
      · exact Or.inl ⟨h1, unit_neM hxM hb⟩
      · exact Or.inr ⟨h1, Or.inl hs⟩
      · exact Or.inr ⟨h1, Or.inr (tail_next hn hlx)⟩
    · have h3 : c + 1 + 1 + 1 ≠ 0 := by omega
      have h4 : c + 1 + 1 + 1 ≠ 1 := by omega
      have h5 : c + 1 + 1 + 1 ≠ 2 := by omega
      simp only [invB, h3, h4, h5, if_false] at h ⊢
      rcases h with h1 | hb
      · exact Or.inl h1
      · exact Or.inr (unit_neM hxM hb)
  · simp only [hd1, if_false] at hc ⊢
    rcases c with _ | _ | _ | c
    · simp only [invB, if_true] at h
      obtain ⟨hN, rfl⟩ := h
      simp only [zero_add, invB, one_ne_zero, if_false, if_true]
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
    · simp only [invB, one_ne_zero, if_false, if_true] at h
      have h2 : 1 + 1 = 2 := rfl
      simp only [h2, invB, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, if_true]
      rcases h with ⟨h1, _⟩ | ⟨j, e, t, hf, hR, hm⟩
      · exact absurd (Nat.eq_one_of_mul_eq_one_right h1) hd1
      · have hkpos : 0 < k := by
          have hp0 := ppProd_pos _ (zip_prime (e := e) hps)
          rw [hR] at hp0
          rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · rw [hk0, mul_zero] at hp0
            exact absurd hp0 (lt_irrefl 0)
          · exact hk0
        have hq2 : d * k / k = d := Nat.mul_div_cancel d hkpos
        have hkR : k ≠ d * k := by
          intro hk
          apply hd1
          have : 1 * k = d * k := by rw [one_mul]; exact hk
          exact (Nat.eq_of_mul_eq_mul_right hkpos this).symm
        by_cases hk1 : k = 1
        · have hS1 : ∀ ℓ ∈ S, ¬ ℓ ∣ k := fun ℓ hℓ hdv => by
            have h2l := hS2 ℓ hℓ
            rw [hk1] at hdv
            have := Nat.le_of_dvd one_pos hdv
            omega
          have H := row_two hps hnd hrows hf hm (k3 := k) (hR ▸ Dvd.intro_left d rfl) hS1
          rw [hR] at H
          simp [trans2, hq2, hkR, hlive, hk1] at H
          exact Or.inl ⟨hk1, H.resolve_left (fun h => hd1 h.symm)⟩
        · by_cases hsk : ∃ ℓ ∈ S, ℓ ∣ k
          · exact Or.inr ⟨hk1, Or.inl hsk⟩
          · simp only [not_exists, not_and] at hsk
            have H := row_two hps hnd hrows hf hm (k3 := k) (hR ▸ Dvd.intro_left d rfl) hsk
            rw [hR] at H
            simp [trans2, hq2, hkR, hlive, hk1] at H
            exact Or.inr ⟨hk1, Or.inr ⟨29, H⟩⟩
    · simp only [invB, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, if_true] at h
      have h3 : 0 + 1 + 1 + 1 = 3 := rfl
      simp only [h3, invB, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false]
      have h32 : (3 : ℕ) ≠ 2 := by decide
      simp only [h32, if_false]
      rcases h with ⟨h1, _⟩ | ⟨_, hs | ⟨n, hn⟩⟩
      · exact absurd (Nat.eq_one_of_mul_eq_one_right h1) hd1
      · by_cases hk1 : k = 1
        · obtain ⟨ℓ, hℓ, hdv⟩ := hs
          rw [hk1, mul_one] at hdv
          exact absurd hdv (hsm3 rfl hd1 ℓ hℓ)
        · exact Or.inl hk1
      · by_cases hk1 : k = 1
        · subst hk1
          rw [mul_one] at hn
          exact Or.inr (tail_now hn hlx)
        · exact Or.inl hk1
    · omega

theorem inv_finalB {S ps : List ℕ} {N : ℕ} {G : Grp} {c : ℕ} (hN : N ≠ 1) (hc : c ≤ 3)
    (hrows : G.allg (rowB S ps) = true) : ¬ invB S ps N G c 1 bM := by
  intro h
  rcases c with _ | _ | _ | _ | c
  · simp only [invB, if_true] at h
    exact hN h.1.symm
  · simp only [invB, one_ne_zero, if_false, if_true] at h
    rcases h with ⟨_, h⟩ | ⟨k, e, t, hf, hR, _⟩
    · exact h rfl
    · have hrow := Grp.allg_find G _ k e t hrows hf
      simp only [rowB, Bool.and_eq_true, bne_iff_ne] at hrow
      exact hrow.1.1.2 hR
  · simp [invB] at h
  · simp [invB] at h
  · omega

/-- Certificates `(ℓ, o)`: `2 ^ o ≡ 1 (mod ℓ)`, `1 ≤ o ≤ L`, `ℓ ≥ 2`. -/
def ordOK (L : ℕ) (SO : List (ℕ × ℕ)) : Bool :=
  SO.all fun lo => (2 ^ lo.2 % lo.1 == 1) && (1 ≤ lo.2) && (lo.2 ≤ L) && (2 ≤ lo.1)

/- Variant for every number of multipliers: packed tables of states. -/

/-- Entry `i` of a packed table (21 bits per entry). -/
def getP (B i : ℕ) : ℕ := (B >>> (21 * i)) % 2097152

/-- Binary search for `x` among entries `lo ≤ i < hi` of a sorted packed table. -/
def memP (B x : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, lo, hi =>
    if lo < hi then
      (if x < getP B ((lo + hi) / 2) then memP B x f lo ((lo + hi) / 2)
       else if getP B ((lo + hi) / 2) < x then memP B x f ((lo + hi) / 2 + 1) hi
       else true)
    else false

theorem memP_sound (B x : ℕ) : ∀ (f lo hi : ℕ), memP B x f lo hi = true →
    ∃ i, lo ≤ i ∧ i < hi ∧ getP B i = x
  | 0, _, _, h => by simp [memP] at h
  | f + 1, lo, hi, h => by
    simp only [memP] at h
    split_ifs at h with h1 h2 h3
    · obtain ⟨i, hi1, hi2, hi3⟩ := memP_sound B x f _ _ h
      exact ⟨i, hi1, by omega, hi3⟩
    · obtain ⟨i, hi1, hi2, hi3⟩ := memP_sound B x f _ _ h
      exact ⟨i, by omega, hi2, hi3⟩
    · exact ⟨(lo + hi) / 2, by omega, by omega, by omega⟩

/-- Search tree of packed chunks: entries of a chunk lie in `[lo, hi]`, smaller ones go left. -/
inductive PTree where
  | z : PTree
  | n : ℕ → ℕ → ℕ → ℕ → PTree → PTree → PTree

def PTree.memT : PTree → ℕ → Bool
  | .z, _ => false
  | .n lo hi b m l r, x => if x < lo then l.memT x else if hi < x then r.memT x else memP b x 25 0 m

def PTree.allT : PTree → (ℕ → Bool) → Bool
  | .z, _ => true
  | .n _ _ b m l r, f => ((List.range m).all fun i => f (getP b i)) && l.allT f && r.allT f

theorem PTree.allT_mem (t : PTree) : ∀ (f : ℕ → Bool) (x : ℕ),
    t.allT f = true → t.memT x = true → f x = true := by
  induction t with
  | z => intro f x _ h; simp [PTree.memT] at h
  | n lo hi b m l r ihl ihr =>
    intro f x ha h
    simp only [PTree.allT, Bool.and_eq_true] at ha
    simp only [PTree.memT] at h
    split at h
    · exact ihl f x ha.1.2 h
    · split at h
      · exact ihr f x ha.2 h
      · obtain ⟨i, _, hi, hx⟩ := memP_sound b x 25 0 m h
        have := List.all_eq_true.mp ha.1.1 i (List.mem_range.mpr hi)
        rwa [hx] at this

/-- Check `f` along the run of unit steps from `y`, which must die within the fuel
(or sit at the fixed point `bM`). -/
def chainOK (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, y => !(liveM y)
  | n + 1, y => !(liveM y) || (f y && (y == bM || chainOK f n (advM 1 y)))

theorem chainOK_mem (f : ℕ → Bool) : ∀ (n y : ℕ), chainOK f n y = true →
    ∀ j, (∀ j' ≤ j, liveM ((advM 1)^[j'] y) = true) → f ((advM 1)^[j] y) = true
  | 0, y, h, j, hl => by
    have := hl 0 (Nat.zero_le _)
    simp only [chainOK, Function.iterate_zero, id] at h this
    simp [this] at h
  | n + 1, y, h, j, hl => by
    have h0 := hl 0 (Nat.zero_le _)
    simp only [Function.iterate_zero, id] at h0
    simp only [chainOK, h0, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq] at h
    obtain ⟨hf, hb | hc⟩ := h
    · subst hb
      rw [Function.iterate_fixed unit_baseM]
      exact hf
    · cases j with
      | zero => simpa using hf
      | succ j =>
        rw [Function.iterate_succ_apply]
        exact chainOK_mem f n _ hc j (fun j' hj' => by
          have := hl (j' + 1) (by omega)
          rwa [Function.iterate_succ_apply] at this)

/-- Search tree from codes of unused products to (exponents, table of entry states). -/
inductive GrpP where
  | z : GrpP
  | n : ℕ → List ℕ → PTree → GrpP → GrpP → GrpP

def GrpP.find : GrpP → ℕ → Option (List ℕ × PTree)
  | .z, _ => none
  | .n c e t l r, k => if k < c then l.find k else if c < k then r.find k else some (e, t)

def GrpP.allg : GrpP → (List ℕ → PTree → Bool) → Bool
  | .z, _ => true
  | .n _ e t l r, f => f e t && l.allg f && r.allg f

theorem GrpP.allg_find : ∀ (g : GrpP) (f : List ℕ → PTree → Bool) (k : ℕ) (e : List ℕ) (t : PTree),
    g.allg f = true → g.find k = some (e, t) → f e t = true
  | .z, _, _, _, _, _, h => by simp [GrpP.find] at h
  | .n c e' t' l r, f, k, e, t, ha, h => by
    simp only [GrpP.allg, Bool.and_eq_true] at ha
    simp only [GrpP.find] at h
    split_ifs at h with h1 h2
    · exact GrpP.allg_find l f k e t ha.1.2 h
    · exact GrpP.allg_find r f k e t ha.2 h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ha.1.1

theorem GrpP.allg_of {f : List ℕ → PTree → Bool} {c : ℕ} {e : List ℕ} {t : PTree} {l r : GrpP}
    (h0 : f e t = true) (hl : l.allg f = true) (hr : r.allg f = true) :
    (GrpP.n c e t l r).allg f = true := by
  simp only [GrpP.allg, h0, hl, hr, Bool.and_self]

def hasSmall (S : List ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (p, a) :: L => (a != 0 && decide (p ∈ S)) || hasSmall S L

theorem hasSmall_dvd (S : List ℕ) : ∀ L : List (ℕ × ℕ), hasSmall S L = true →
    ∃ ℓ ∈ S, ℓ ∣ ppProd L
  | [], h => by simp [hasSmall] at h
  | (p, a) :: L, h => by
    simp only [hasSmall, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at h
    rcases h with ⟨ha, hp⟩ | h
    · exact ⟨p, hp, by simp only [ppProd]; exact Dvd.dvd.mul_right (dvd_pow_self p ha) _⟩
    · obtain ⟨ℓ, hℓ, hd⟩ := hasSmall_dvd S L h
      exact ⟨ℓ, hℓ, by simp only [ppProd]; exact Dvd.dvd.mul_left hd _⟩

/-- One step by a multiplier `df.1 ≠ 1` (with exponents `df.2`) from state `y` of row `e`. -/
def stepP (S ps NE : List ℕ) (G : GrpP) (e : List ℕ) (y : ℕ) (df : ℕ × List ℕ) : Bool :=
  (df.1 == 1) || ((df.1 == ppProd (ps.zip e)) && hasSmall S (ps.zip e)) ||
    !(liveM (advM df.1 y)) ||
    (if df.1 == ppProd (ps.zip e) then !(advM df.1 y == bM) else
      match G.find (codeOf NE (List.zipWith (· - ·) e df.2)) with
      | some (e2, t2) => (ppProd (ps.zip e2) == ppProd (ps.zip e) / df.1) &&
          t2.memT (advM df.1 y)
      | none => false)

def rowP (S ps NE : List ℕ) (G : GrpP) (e : List ℕ) (t : PTree) : Bool :=
  (e.length == ps.length) && (ppProd (ps.zip e) != 1) &&
    t.allT fun y => chainOK (fun y => (genE (ps.zip e)).all fun df => stepP S ps NE G e y df) 29 y

def initP (ps NE : List ℕ) (N : ℕ) (G : GrpP) : Bool :=
  match G.find (codeOf NE NE) with
  | some (e, t) => (ppProd (ps.zip e) == N) && t.memT bM
  | none => false

def invP (ps : List ℕ) (G : GrpP) (R x : ℕ) : Prop :=
  (R = 1 ∧ x ≠ bM) ∨ ∃ k e t, G.find k = some (e, t) ∧ ppProd (ps.zip e) = R ∧
    ∃ y, t.memT y = true ∧ ∃ j, (∀ j' ≤ j, liveM ((advM 1)^[j'] y) = true) ∧
      x = (advM 1)^[j] y

theorem invP_entry {ps : List ℕ} {G : GrpP} {k : ℕ} {e : List ℕ} {t : PTree} {R x : ℕ}
    (hf : G.find k = some (e, t)) (hR : ppProd (ps.zip e) = R)
    (hm : t.memT x = true) (hl : liveM x = true) : invP ps G R x := by
  refine Or.inr ⟨k, e, t, hf, hR, x, hm, 0, fun j' hj' => ?_, ?_⟩
  · rw [Nat.le_zero.mp hj']
    simpa using hl
  · simp

theorem init_invP {ps NE : List ℕ} {N : ℕ} {G : GrpP} (h : initP ps NE N G = true) :
    invP ps G N bM := by
  unfold initP at h
  revert h
  cases hG : G.find (codeOf NE NE) with
  | none => simp
  | some v =>
    rcases v with ⟨e, t⟩
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact invP_entry hG h.1 h.2 (by decide)

theorem inv_stepP {S ps NE : List ℕ} {G : GrpP}
    (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (hrows : G.allg (rowP S ps NE G) = true)
    {R d x : ℕ} (h : invP ps G R x) (hxM : x < Mq) (hdiv : d ∣ R) (hdpos : 0 < d)
    (hlive : liveM (advM d x) = true)
    (hsm : d ≠ 1 → R / d = 1 → ∀ ℓ ∈ S, ¬ ℓ ∣ d) :
    invP ps G (R / d) (advM d x) := by
  rcases h with ⟨hR1, hb⟩ | ⟨k, e, t, hf, hR, y, hmy, j, hch, hx⟩
  · subst hR1
    have hd1 : d = 1 := Nat.dvd_one.mp hdiv
    subst hd1
    exact Or.inl ⟨rfl, unit_neM hxM hb⟩
  · by_cases hd1 : d = 1
    · subst hd1
      rw [Nat.div_one]
      refine Or.inr ⟨k, e, t, hf, hR, y, hmy, j + 1, fun j' hj' => ?_, ?_⟩
      · rcases Nat.lt_or_ge j' (j + 1) with hj | hj
        · exact hch j' (by omega)
        · have : j' = j + 1 := by omega
          subst this
          rw [Function.iterate_succ_apply', ← hx]
          exact hlive
      · rw [Function.iterate_succ_apply', ← hx]
    · have hrow := GrpP.allg_find G _ k e t hrows hf
      simp only [rowP, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hrow
      obtain ⟨⟨hlen, _⟩, hall⟩ := hrow
      have hc := PTree.allT_mem t _ y hall hmy
      have H0 := chainOK_mem _ 29 _ hc j hch
      rw [← hx] at H0
      obtain ⟨fs, hmem⟩ := genE_complete _ (zip_prime hps) (zip_nodup (e := e) hnd (by omega)) d
        (hR ▸ hdiv)
      have H := List.all_eq_true.mp H0 _ hmem
      simp only [stepP, hR] at H
      have hd1' : (d == 1) = false := by simpa using hd1
      by_cases hdR : d = R
      · subst hdR
        have hq : d / d = 1 := Nat.div_self hdpos
        rw [hq]
        by_cases hsmall : hasSmall S (ps.zip e) = true
        · obtain ⟨ℓ, hℓ, hdv⟩ := hasSmall_dvd S _ hsmall
          rw [hR] at hdv
          exact absurd hdv (hsm hd1 hq ℓ hℓ)
        · simp only [Bool.not_eq_true] at hsmall
          simp [hd1', hsmall, hlive] at H
          exact Or.inl ⟨rfl, H⟩
      · have hdR' : (d == R) = false := by simpa using hdR
        simp only [hd1', hdR', hlive, Bool.false_or, Bool.false_and, Bool.not_true,
          Bool.false_eq_true, if_false] at H
        revert H
        cases hG : G.find (codeOf NE (List.zipWith (· - ·) e fs)) with
        | none => simp
        | some v =>
          rcases v with ⟨e2, t2⟩
          intro H
          simp only [Bool.and_eq_true, beq_iff_eq] at H
          exact invP_entry hG H.1 H.2 hlive

theorem inv_finalP {S ps NE : List ℕ} {G : GrpP}
    (hrows : G.allg (rowP S ps NE G) = true) : ¬ invP ps G 1 bM := by
  rintro (⟨_, h⟩ | ⟨k, e, t, hf, hR, _⟩)
  · exact h rfl
  · have hrow := GrpP.allg_find G _ k e t hrows hf
    simp only [rowP, Bool.and_eq_true, bne_iff_ne] at hrow
    exact hrow.1.2 hR

theorem total_ne_one (r : ℕ) : 2 ^ r + 1 ≠ 1 := by simp

end K3

open K3

theorem quietBlockN {r : ℕ} (L B : ℕ) (d : Fin r → ℕ)
    (hK : (univ.filter (fun i => d i ≠ 1)).card ≤ B) :
    ∃ t : ℕ, t < B + 1 ∧ ∀ i : Fin r, d i ≠ 1 → i.val / L ≠ t := by
  let used := (univ.filter (fun i : Fin r => d i ≠ 1)).image (fun i => i.val / L)
  have size : used.card ≤ B := Finset.card_image_le.trans hK
  by_contra! h
  have sub : Finset.range (B + 1) ⊆ used := by
    intro t ht
    obtain ⟨i, hi, hit⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hit⟩
  have := Finset.card_le_card sub
  simp at this
  omega

/-- A prime `ℓ` of a multiplier followed by `o - 1` unit steps, with `2 ^ o ≡ 1 (mod ℓ)`,
divides the prime `o` steps later. -/
theorem order_kill (Pw : ℕ → ℕ) (dw : ℕ → ℕ) (hrec : ∀ i, 2 * Pw (i + 1) + 1 = dw i * Pw i)
    {k o ℓ : ℕ} (ho : 1 ≤ o) (h2 : 2 ≤ ℓ) (hpow : 2 ^ o % ℓ = 1) (hℓ : ℓ ∣ dw k)
    (hunit : ∀ i, k < i → i < k + o → dw i = 1) : ℓ ∣ Pw (k + o) := by
  have claim : ∀ m, 1 ≤ m → m ≤ o → 2 ^ m * (Pw (k + m) + 1) = 2 * (Pw (k + 1) + 1) := by
    intro m hm1 hmo
    induction m, hm1 using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have e := hrec (k + m)
      rw [hunit (k + m) (by omega) (by omega), one_mul] at e
      rw [← ih (by omega), ← e, pow_succ, ← Nat.add_assoc]
      ring
  have e1 := claim o ho le_rfl
  have e2 := hrec k
  have hmod1 : 2 ^ o * (Pw (k + o) + 1) ≡ 1 * (Pw (k + o) + 1) [MOD ℓ] := by
    apply Nat.ModEq.mul_right
    show 2 ^ o % ℓ = 1 % ℓ
    rw [hpow, Nat.mod_eq_of_lt (by omega)]
  have hmod2 : dw k * Pw k + 1 ≡ 0 + 1 [MOD ℓ] :=
    Nat.ModEq.add_right 1 ((Nat.modEq_zero_iff_dvd).2 (Dvd.dvd.mul_right hℓ _))
  have heq : 2 ^ o * (Pw (k + o) + 1) = dw k * Pw k + 1 := by omega
  rw [heq, one_mul] at hmod1
  have h3 : Pw (k + o) + 1 ≡ 0 + 1 [MOD ℓ] := hmod1.symm.trans hmod2
  exact (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_right_cancel' 1 h3)

/-- Some window of `L` consecutive positions (cyclically) has only unit multipliers, when at most
`B` multipliers differ from one and `L * B < r`: cut the positions after one non-unit multiplier
into `B` blocks of length `L`; the other `B - 1` non-units miss one of them. -/
theorem quietGap {r : ℕ} [NeZero r] (L B : ℕ) (d : Fin r → ℕ) (hr : L * B + 1 ≤ r)
    (hK : (univ.filter (fun i => d i ≠ 1)).card ≤ B) :
    ∃ s0 : ℕ, ∀ j < L, d ⟨(s0 + j) % r, Nat.mod_lt _ (NeZero.pos r)⟩ = 1 := by
  by_cases hall : ∀ i, d i = 1
  · exact ⟨0, fun j _ => hall _⟩
  simp only [not_forall] at hall
  obtain ⟨k0, hk0⟩ := hall
  have hrpos : 0 < r := NeZero.pos r
  have hk0r : k0.val < r := k0.isLt
  have hmod : ∀ a, a < 2 * r → a % r = if a < r then a else a - r := by
    intro a ha
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  let rel (i : Fin r) : ℕ := (i.val + r - (k0.val + 1)) % r
  let used := ((univ.filter (fun i => d i ≠ 1)).erase k0).image (fun i => rel i / L)
  have hmem : k0 ∈ univ.filter (fun i => d i ≠ 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0⟩
  have hB : 1 ≤ B := le_trans (Finset.card_pos.mpr ⟨k0, hmem⟩) hK
  have size : used.card ≤ B - 1 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_erase_of_mem hmem]
    omega
  obtain ⟨t, ht, htu⟩ : ∃ t, t < B ∧ t ∉ used := by
    by_contra! h
    have sub : Finset.range B ⊆ used := fun t ht => h t (Finset.mem_range.mp ht)
    have := Finset.card_le_card sub
    simp only [Finset.card_range] at this
    omega
  refine ⟨k0.val + 1 + L * t, fun j hj => ?_⟩
  by_contra hne
  apply htu
  have hLt : L * t + L ≤ L * B := by
    have := Nat.mul_le_mul_left L (show t + 1 ≤ B by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    exact this
  have ha : k0.val + 1 + L * t + j < 2 * r := by omega
  refine Finset.mem_image.mpr ⟨⟨(k0.val + 1 + L * t + j) % r, Nat.mod_lt _ hrpos⟩,
    Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩, ?_⟩
  · intro heq
    have hv := congrArg Fin.val heq
    simp only at hv
    rw [hmod _ ha] at hv
    split at hv <;> omega
  · show ((k0.val + 1 + L * t + j) % r + r - (k0.val + 1)) % r / L = t
    have hrel : ((k0.val + 1 + L * t + j) % r + r - (k0.val + 1)) % r = L * t + j := by
      rw [hmod _ ha]
      split
      · rw [hmod _ (by omega)]
        split <;> omega
      · rw [hmod _ (by omega)]
        split <;> omega
    rw [hrel, Nat.mul_add_div (by omega : 0 < L), Nat.div_eq_of_lt hj, Nat.add_zero]

theorem obstructionP2 {r : ℕ} [NeZero r] (L B : ℕ) (hL : 27 ≤ L) (hr : L * B + 1 ≤ r)
    (ps NE : List ℕ) (G : GrpP) (SO : List (ℕ × ℕ))
    (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) (hord : ordOK L SO = true)
    (hinit : initP ps NE (2 ^ r + 1) G = true)
    (hrows : G.allg (rowP (SO.map Prod.fst) ps NE G) = true) :
    MultiplierTestC r (SO.map Prod.fst) B := by
  intro P d hcop hsmP hrec hprod hK
  have hordA := List.all_eq_true.mp hord
  obtain ⟨s0, hquiet⟩ := quietGap L B d hr hK
  let idx (j : ℕ) : Fin r := ⟨(s0+j)%r, Nat.mod_lt _ (NeZero.pos r)⟩
  have quiet (j : ℕ) (hj : j < L) : d (idx j) = 1 := hquiet j hj
  have succ_idx (i : ℕ) : idx (i+1) = idx i + 1 := by
    apply Fin.ext
    show (s0+(i+1))%r = (idx i + 1).val
    rw [Fin.val_add, Fin.val_one']
    show _ = ((s0+i)%r + 1 % r) % r
    rw [← Nat.add_mod, Nat.add_assoc]
  have idx_r (i : ℕ) (hi : r ≤ i) : idx i = idx (i - r) := by
    apply Fin.ext
    show (s0+i)%r = (s0+(i-r))%r
    have : s0+i = (s0+(i-r)) + r := by omega
    rw [this, Nat.add_mod_right]
  let X (i : ℕ) : ℕ := P (idx i) % Mq
  have hl (i : ℕ) : liveM (X i) = true := liveM_of (hcop _)
  have hxM (i : ℕ) : X i < Mq := Nat.mod_lt _ (by norm_num)
  have step (i : ℕ) : X (i+1) = advM (d (idx i)) (X i) := by
    simp only [X, succ_idx]
    exact (stepM (hrec (idx i))).symm
  have hrecW (i : ℕ) : 2 * P (idx (i+1)) + 1 = d (idx i) * P (idx i) := by
    rw [succ_idx]; exact hrec (idx i)
  have seed : X 0 = bM := by
    apply tup_base (hxM 0)
    apply unitRun_base _ (reduced_tup _)
    apply unitRun_sound (fun i => tup (X i)) 27 (fun i => live_tup (hl i))
    intro j hj
    show tup (X (j+1)) = advance 1 (tup (X j))
    rw [step j, quiet j (by omega), tup_adv]
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k r, d (idx j)
  have rzero : rem 0 = 2 ^ r + 1 := by
    change (∏ j ∈ Finset.Ico 0 r, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    let s : Fin r := ⟨s0 % r, Nat.mod_lt _ (NeZero.pos r)⟩
    calc
      _ = ∏ j : Fin r, d (s+j) := Finset.prod_congr rfl (fun j _ => congrArg d (Fin.ext (by
            show (s0 + j.val) % r = (s0 % r + j.val) % r
            rw [Nat.mod_add_mod])))
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  -- the last multiplier has no small-order prime
  have hsmC (k : ℕ) (hk : k < r) (hdk : d (idx k) ≠ 1) (h1 : rem (k+1) = 1) :
      ∀ ℓ ∈ SO.map Prod.fst, ¬ ℓ ∣ d (idx k) := by
    intro ℓ hℓ hdv
    obtain ⟨lo, hlo, hl1⟩ := List.mem_map.mp hℓ
    have hc := hordA lo hlo
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hpow, ho1⟩, hoL⟩, h2⟩ := hc
    subst hl1
    have hunit : ∀ i, k < i → i < k + lo.2 → d (idx i) = 1 := by
      intro i hki hio
      by_cases hir : i < r
      · have hdvd : d (idx i) ∣ rem (k+1) :=
          Finset.dvd_prod_of_mem _ (Finset.mem_Ico.mpr ⟨by omega, hir⟩)
        rw [h1] at hdvd
        exact Nat.dvd_one.mp hdvd
      · rw [idx_r i (by omega)]
        exact quiet (i - r) (by omega)
    have hk := order_kill (fun i => P (idx i)) (fun i => d (idx i)) hrecW ho1 h2 hpow hdv hunit
    exact hsmP _ lo.1 hℓ hk
  have trace (k : ℕ) (hk : k ≤ r) : invP ps G (rem k) (X k) := by
    induction k with
    | zero =>
      rw [rzero, seed]
      exact init_invP hinit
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
      have hq : rem k / d (idx k) = rem (k+1) := by rw [eq, Nat.mul_div_cancel_left _ dpos]
      have h := inv_stepP hps hnd hrows (ih (by omega)) (hxM k) hd dpos hl'
        (fun hdk h1 => hsmC k hk' hdk (hq ▸ h1))
      rwa [hq, ← step k] at h
  have last := trace r (by omega)
  have endx : X r = X 0 := by simp [X, idx, Nat.add_mod_right]
  have endr : rem r = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact inv_finalP hrows last



namespace Case203

private abbrev ps : List ℕ := [3, 43, 59, 3033169, 596834617, 3692022713, 252715814615565962418688965855731]
private abbrev NE : List ℕ := [1, 1, 1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^203+1
private abbrev SO : List (ℕ × ℕ) := [(3, 2), (43, 14)]
private abbrev TL : List ℕ := [3, 43, 59, 3033169, 596834617, 3692022713, 252715814615565962418688965855731]

set_option maxRecDepth 100000 in
private def g0 : GrpP :=
  (.n 8 [0, 0, 0, 1, 0, 0, 0] (.n 766666 1178504 102892950411415850444391391983079252883367900197877719813136124081190283221923530670459525750110620907543684335158250084597258549768595623376453456900339990020224291533148221878208130995339630903947394337100161715179221488997253542238887414914087895918355604500743932937287300445166924342453414080140757367696905033856034857575221430235897936134580775294252270085480412946192579793745004984888177354 63 (.n 5411 738641 51931641703926586825342987588446380885003529674444329281581530117200052535158542163207479053746779716803120909251089668075659845195108872527752961870686367271346930173663906974299544839875597153595670075011917768565684109391263788715721893458736362069628440891564037215406600405533954066975258243380495618303473551114137903786974340164467431657492188044357945884919301294104502922018526596156716106736341010200324883432433916479725038124871462357364709424694150206625769729462887444448861634823557856295418114774011400803826792218258585919883830446158388962162867747409311449875983469558023385870087689639372550524967793512350463740769448388176369453939014799611474034592138179976538097717588261256933291916914059972979918400422056220790406193318669863068024554148860662418471967725465744150017092130900546851 128 .z .z) .z) (.n 5 [1, 0, 1, 0, 0, 0, 0] (.n 22826 1162613 129366120686166253642717553487282224426075040060529932491140738398873269262462405346855341557674741170024441936257360284549638385936223355657923988002917830028861561062519900945402586978225293905352740834680367901820785681393027257986749367643086908620737196149008344863798405052875387963761311605927208280345383677759368711057796541962017066 54 .z .z) (.n 4 [0, 0, 1, 0, 0, 0, 0] (.n 971551 1170341 128546527719715542860589887738316253024046157384907753352957717531124208686130172282880615378487854559019122966958042670093438336760836581850370599530366605550605087 26 (.n 19759 962746 67687794336261515677464305928227975759013473716079610002810858691543387582735342292222465569595903619079724285615357675385103477690294244005220896909852546316203027504423406888528899949592290574374755602285622912665618470449407273771684310604583212479641281196763182746326421999689484117653390386777106882712400683542401199622737872750764619317739228675808714600362444528432383788337358616416510340407621589760811926535884840241042253865932076943039666017536449290852980400590771503733607202740400498609803664465208160235061417339362720552319821735885955272356895624123290886124562544837392975395257667403923608026249648547530391329332863515436111968795037902459440027013526594148851965483054096872818271935207854861731269552185427823488749828062038384597926714369749588908251808663774803160650478775804382511 128 .z .z) .z) (.n 2 [0, 1, 0, 0, 0, 0, 0] (.n 667201 1171613 357606324849531007892897073880605896504756943001439704200783680538607472432786767796214382484287258512307578891615507337008989625626638150115706862036674574959556226871306325340540635303164081229834315845950860620398347269273228361138597009187087110595554636528059192431096426406812424274980945533914811361817943183242395247776686461698361412161553578506392319424560514283805953295631019041680223568469100216223132869433158196232649591118354458828907888635938052780836301727982369327300564241776355145024792779666869666762984154605606425949668908230712285146848847544738958436313772603651594470894164098092571966799464156838627845214172829331009 102 (.n 4421 661478 46506541796006883232502281211902864467195807339022779331127728015455769014659153758607603292334183734149250057394117961289594728469343668094696700454031816066586984946980867485501739792793446274556807411841442483584393490981986460354742360443849547191162434224482830793477472486962212274095617210922106877381554807361387451802619323119019691447356321668611179052609277401112703786554679588799496062168134348208280365176951322889327973503613826364804182026829201887747153644203545115455986898271323358368583741531354703848987924575271505077358044178054195055359127875601617516295390425961247004544822053588363038729509998513331050536067273565376306039123242520736500412834664481697696062117367344587464813065720296787442787886112504652871382102210652663066847839552958069872675789038599480651512398544713552197 128 .z .z) .z) .z .z) .z) (.n 7 [1, 1, 1, 0, 0, 0, 0] (.n 45326 1166669 436502843767879953239824619188805349227741410105378255118 9 .z .z) (.n 6 [0, 1, 1, 0, 0, 0, 0] (.n 5653 1176151 8623024895724682866618115712287567626506407124322476937793428980920953925902285171789095325389572005069496778554898421723770595285561228382395803825893653392622094781220526194017898282986679346341770247473971465752697602238503983370297750937263115401552729621 41 .z .z) .z .z) .z)) (.n 13 [1, 0, 1, 1, 0, 0, 0] (.n 278813 1119113 199656525771710380327356617193083998394257424793885 8 .z .z) (.n 12 [0, 0, 1, 1, 0, 0, 0] (.n 26209 1142039 125437925765281876053950855143882927385716139550919306081301064378907208760317027397924068324350517999257161330305421221212976176627807716397551844752244312398390881 26 .z .z) (.n 10 [0, 1, 0, 1, 0, 0, 0] (.n 713 1179109 350671160181123700329593594154568629767628140706221336268880825386800422866940190679914130855241045962643372366532652127217778422186491483952862073653513403129293344166824438270869714150137558018605129364850334962434100565111052890776817065748277611674051557698415609316271961312848055894729 46 .z .z) .z .z) .z) (.n 14 [0, 1, 1, 1, 0, 0, 0] (.n 105529 1181879 8553268291795831855869115953034751775159338148315759420200921001654154575369837625 13 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g1 : GrpP :=
  (.n 23 [1, 1, 1, 0, 1, 0, 0] (.n 868259 931421 4096434744444403619 3 .z .z) (.n 20 [0, 0, 1, 0, 1, 0, 0] (.n 11059 1136243 59509902434258647751684909274438694430937128260468173879322296738143485327728432350855610847951560658522492053877839234824916203895962986237411301740381219635 25 .z .z) (.n 18 [0, 1, 0, 0, 1, 0, 0] (.n 8858 1068971 92126172655708847315237211785975874412982993270213135207492231297204525971439925689223290667543770649329520844205371870949405846953759886413413637464749183006921487129695350851011048344879880700682626285677565790509867674 35 .z .z) (.n 16 [0, 0, 0, 0, 1, 0, 0] (.n 4409 1175588 82652079719598732145574209853274784763312198444859252548884897713504649263819058593112985659324598321369145217194535420679054328655140656778453309221795608184613192614783021534063634707184733649355014403156240036270837298769080826512436134816238402775360872319204315922347660626205737578525543100481802183639872935396925434913344703715926913386966616153008076060365686828409220722815734108796108259004055638036306060396703657294717000344246263166784311429565712675324868569662874554785511688265390776300261847246648524009618186759908313507564106480006947101329676026398380909192031191430413139886710195773143036555933843939726388755775087484332328839991406303716063940217961341081858772609465074509983074968170872935500625075635037522789386848236450128159290815597114810837638597075658322376639170439494504761 128 .z .z) .z .z) .z) (.n 22 [0, 1, 1, 0, 1, 0, 0] (.n 76036 916543 77970890262286491192037452453574749582338308 7 .z .z) (.n 21 [1, 0, 1, 0, 1, 0, 0] (.n 209909 1060508 90218085630489025443616440615267547062940661 7 .z .z) .z .z) .z)) (.n 28 [0, 0, 1, 1, 1, 0, 0] (.n 209518 784013 15165023354278349803792588026478 5 .z .z) (.n 26 [0, 1, 0, 1, 1, 0, 0] (.n 9989 1169264 99470027551352875461980818038414869421631237 7 .z .z) (.n 24 [0, 0, 0, 1, 1, 0, 0] (.n 5048 1141711 1474092216981940916818029884161113556636086068323158710937358134148355691641878620463273852081431780113974284837898496122033080 20 .z .z) .z .z) .z) (.n 30 [0, 1, 1, 1, 1, 0, 0] (.n 265334 801964 3527075813149379702 3 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g2 : GrpP :=
  (.n 38 [0, 1, 1, 0, 0, 1, 0] (.n 44546 1136006 17241285436339142712907742888524333992145874688717497522234972723004995651704159524138498 14 .z .z) (.n 34 [0, 1, 0, 0, 0, 1, 0] (.n 7691 1164841 925920045183896485581657706318821256400885677517229833303317756261528918674912056894212082868526729976734931808092717805340697769105576663582286500719923084963847129850805447223622660802539771037228699708592982440456490807052617798815587851 38 .z .z) (.n 33 [1, 0, 0, 0, 0, 1, 0] (.n 37034 1079126 248570732901607680138689894287207120788407196821807859919646195726661607584256682737919159196410993594826951392244585158551022503372273403023018603806846462290259125244074 27 .z .z) (.n 32 [0, 0, 0, 0, 0, 1, 0] (.n 18113 1174174 11407019785033869568220561079865497342920923009229598007517436375911368005029316769657292123451368740495442110420553360934167461900444685874912145476805115927015828285494619914817460352144639705603811362840657207029215714862605316138256123555654431556577180588467418765283527765072484780832199223912845748992594345960297641241876206002624168858122081719334506127413741247700771112983243584240376377184616016371824961484313090544161337682064665226865195044795636558321621816219337509471800918232716209245920090357425413649938961908841918543162666250263148615490315398752216002623566369910462815008740647583536031778358177945862913597209791051730658794253589650658428652558114276060885467815393972974641893298177431560717783924855555777 116 .z .z) .z .z) .z) (.n 36 [0, 0, 1, 0, 0, 1, 0] (.n 40024 1169123 79058122079705241780618686906860259861589101458333780460032670432073656178516352149223891257712334938238186231211399619266707470692459378807152691572452789914287555497553147492188836643625868946589142732807018268455028658313602653018916293996396829021261962438636219317094489176 44 .z .z) (.n 35 [1, 1, 0, 0, 0, 1, 0] (.n 22706 1025903 9462289161733607677515954 4 .z .z) .z .z) .z)) (.n 42 [0, 1, 0, 1, 0, 1, 0] (.n 95263 925156 725912575478218532869344583034871345906935388085535856738268191 10 .z .z) (.n 41 [1, 0, 0, 1, 0, 1, 0] (.n 79583 653696 512914772985387421438171662762014073749128322780834895216326367 10 .z .z) (.n 40 [0, 0, 0, 1, 0, 1, 0] (.n 4913 1178416 271441627668719557568968507630785222282929754298945675554499148608610530672846880717559555149413881389387007845621766680824954515432535222848666182938235513412163184104241 27 .z .z) .z .z) .z) (.n 43 [1, 1, 0, 1, 0, 1, 0] (.n 63509 445613 934518257685 2 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g3 : GrpP :=
  (.n 54 [0, 1, 1, 0, 1, 1, 0] (.n 13831 994133 4372245103006201351 3 .z .z) (.n 49 [1, 0, 0, 0, 1, 1, 0] (.n 271853 1158524 5095243609647883757 3 .z .z) (.n 48 [0, 0, 0, 0, 1, 1, 0] (.n 407779 1162688 77608989465069991436864639743455867153356168101475618333644215389197094347435886201987908135519926499 16 .z .z) (.n 46 [0, 1, 1, 1, 0, 1, 0] (.n 58709 1064828 9821307192219979340637525 4 .z .z) .z .z) .z) (.n 52 [0, 0, 1, 0, 1, 1, 0] (.n 139036 1098698 1807913376625727563387884683086341666676706094357321855894158533861148 11 .z .z) (.n 50 [0, 1, 0, 0, 1, 1, 0] (.n 408014 946196 18302099923867413662708047165902 5 .z .z) .z .z) .z)) (.n 58 [0, 1, 0, 1, 1, 1, 0] (.n 226111 226111 226111 1 .z .z) (.n 57 [1, 0, 0, 1, 1, 1, 0] (.n 483176 483176 483176 1 .z .z) (.n 56 [0, 0, 0, 1, 1, 1, 0] (.n 133816 133816 133816 1 .z .z) .z .z) .z) (.n 60 [0, 0, 1, 1, 1, 1, 0] (.n 483941 483941 483941 1 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g4 : GrpP :=
  (.n 70 [0, 1, 1, 0, 0, 0, 1] (.n 270641 829456 70562341253868708622012626680115773311295793 7 .z .z) (.n 66 [0, 1, 0, 0, 0, 0, 1] (.n 1564 1109756 2357735397531805954769426142245827931366053867650239621792977752404012805861353520518892062576985110597670040565017151545022081822395057517309686987977407614982308246249916445621855715329564 30 .z .z) (.n 65 [1, 0, 0, 0, 0, 0, 1] (.n 11201 1181171 8659829360356414543686233150587016235595105762218375737709843278223844911084474627902291157171410649081307400002110420886404991887949054411600000778699104116533027349470913779068798301753822753318322967439405384117933820850759936183461232008319587768789380033 41 .z .z) (.n 64 [0, 0, 0, 0, 0, 0, 1] (.n 1103944 1180028 210524129656296106142263650040174921785029914843208 8 (.n 11468 1101181 77420745862599603947679502543818041456791972812825703663757407333347007799306144959888588920997813993490521365609508746316252483234683403737114981822351552648791092779934430055733472721552402565722843820600630497756337505039524276577478695518014573810288049195969036642694560423264206845318478777736261216600876965026289298707266561666145863586093353235457101559304576405432204246245294742095997439122128798300626014625164895327681156723506074786734893780735777346670319412902437556422990793548171251376714579540937289898750291877730306068670399742678282347978221412904700185082200387981111228059528669774822781496247587728395442337193844885667723378338925487344725461740260890548465455863551184291734588926483948751042682494626180562489492443686554221817024390144667445291991060759957434882624144829409406156 128 .z .z) .z) .z .z) .z) (.n 68 [0, 0, 1, 0, 0, 0, 1] (.n 115061 1167596 61151992906083384760924641657302123246613551171461714421549473260035348742661479086155974723314352014386530658834571297553256999527826649987668428007225278837 25 .z .z) (.n 67 [1, 1, 0, 0, 0, 0, 1] (.n 521 1034081 811379331303224575792153523559822759149321776099055598215102985 10 .z .z) .z .z) .z)) (.n 74 [0, 1, 0, 1, 0, 0, 1] (.n 552796 1105594 21385306300964977378782714818396 5 .z .z) (.n 73 [1, 0, 0, 1, 0, 0, 1] (.n 103769 1097216 195749946332679452309260714725661956554845459682649 8 .z .z) (.n 72 [0, 0, 0, 1, 0, 0, 1] (.n 132349 1097039 252696891045109269557256107987609775183637817914538291299723019542571727789519835356989946159701598210538979542767992699338074365801108961538021507897289168605132787680509 27 .z .z) .z .z) .z) (.n 75 [1, 1, 0, 1, 0, 0, 1] (.n 197228 737063 1545733341804 2 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g5 : GrpP :=
  (.n 84 [0, 0, 1, 0, 1, 0, 1] (.n 297356 968393 4259038810329090444 3 .z .z) (.n 81 [1, 0, 0, 0, 1, 0, 1] (.n 165713 839354 16235473772995509674627561588561 5 .z .z) (.n 80 [0, 0, 0, 0, 1, 0, 1] (.n 42914 1148891 337277585767731899570885398928180250349758136126247392005278450186962908359122502781301648397998539836655897978786 18 .z .z) (.n 78 [0, 1, 1, 1, 0, 0, 1] (.n 299438 999019 2095094993326 2 .z .z) .z .z) .z) (.n 83 [1, 1, 0, 0, 1, 0, 1] (.n 195749 726188 1522926812325 2 .z .z) (.n 82 [0, 1, 0, 0, 1, 0, 1] (.n 184438 1143599 97286673559135824244172866013057839572111478 7 .z .z) .z .z) .z)) (.n 89 [1, 0, 0, 1, 1, 0, 1] (.n 110816 110816 110816 1 .z .z) (.n 88 [0, 0, 0, 1, 1, 0, 1] (.n 757171 1038566 4567663509391510963 3 .z .z) (.n 86 [0, 1, 1, 0, 1, 0, 1] (.n 317374 317374 317374 1 .z .z) .z .z) .z) (.n 90 [0, 1, 0, 1, 1, 0, 1] (.n 213221 749851 3297880240891838693 3 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g6 : GrpP :=
  (.n 102 [0, 1, 1, 0, 0, 1, 1] (.n 409333 751156 1575288717045 2 .z .z) (.n 98 [0, 1, 0, 0, 0, 1, 1] (.n 201614 1170844 47495089845469472882818197265448113038 6 .z .z) (.n 96 [0, 0, 0, 0, 0, 1, 1] (.n 48869 1170971 29625910136906060381779541670728769914840349832315754038708581267014432361837863311966822869833910163324267110474421153439936821906231113572271532369494502609026776692864172361718170832689380864216696739210759394603614781081339148237216200537308657948899487408674412372178841909660861838519752220961676209174186020552966852886245 52 .z .z) (.n 92 [0, 0, 1, 1, 1, 0, 1] (.n 1012876 1012876 1012876 1 .z .z) .z .z) .z) (.n 101 [1, 0, 1, 0, 0, 1, 1] (.n 129521 745568 3279043915885443569 3 .z .z) (.n 100 [0, 0, 1, 0, 0, 1, 1] (.n 194281 777193 290782551220738606545455498398951356675897913583025190633 9 .z .z) .z .z) .z)) (.n 106 [0, 1, 0, 1, 0, 1, 1] (.n 728174 937844 1966802148462 2 .z .z) (.n 104 [0, 0, 0, 1, 0, 1, 1] (.n 20678 1106918 2997186871921948698478288653317787434776982996671164505895659507658925119916442715952092310871915600914983875758295199112339644240070 21 .z .z) (.n 103 [1, 1, 1, 0, 0, 1, 1] (.n 1001543 1001543 1001543 1 .z .z) .z .z) .z) (.n 108 [0, 0, 1, 1, 0, 1, 1] (.n 254128 1016518 19662325113822293226612616061104 5 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def g7 : GrpP :=
  (.n 117 [1, 0, 1, 0, 1, 1, 1] (.n 972986 972986 972986 1 .z .z) (.n 112 [0, 0, 0, 0, 1, 1, 1] (.n 421873 801869 3526658685785239537 3 .z .z) (.n 111 [1, 1, 1, 1, 0, 1, 1] (.n 602126 602126 602126 1 .z .z) (.n 110 [0, 1, 1, 1, 0, 1, 1] (.n 312241 624484 1309638181809 2 .z .z) .z .z) .z) (.n 116 [0, 0, 1, 0, 1, 1, 1] (.n 555169 868531 1821442078881 2 .z .z) (.n 114 [0, 1, 0, 0, 1, 1, 1] (.n 100121 1036603 4559029200893347609 3 .z .z) .z .z) .z)) (.n 126 [0, 1, 1, 1, 1, 1, 1] (.n 1181893 1181893 1181893 1 .z .z) (.n 122 [0, 1, 0, 1, 1, 1, 1] (.n 590888 1181806 2478427407400 2 .z .z) (.n 120 [0, 0, 0, 1, 1, 1, 1] (.n 294194 294194 294194 1 .z .z) .z .z) .z) (.n 127 [1, 1, 1, 1, 1, 1, 1] (.n 1181894 1181894 1181894 1 .z .z) .z .z)))

set_option maxRecDepth 100000 in
private def G : GrpP :=
  (.n 62 [0, 1, 1, 1, 1, 1, 0] (.n 379826 865213 1814483553202 2 .z .z) (.n 31 [1, 1, 1, 1, 1, 0, 0] (.n 140678 140678 140678 1 .z .z) (.n 15 [1, 1, 1, 1, 0, 0, 0] (.n 323639 827978 3641487480349585463 3 .z .z) g0 g1) (.n 44 [0, 0, 1, 1, 0, 1, 0] (.n 80348 1090033 3761567330619310728014068672754268471083068567575377166802019320846891432412 12 .z .z) g2 g3)) (.n 91 [1, 1, 0, 1, 1, 0, 1] (.n 499901 499901 499901 1 .z .z) (.n 76 [0, 0, 1, 1, 0, 0, 1] (.n 152324 1150631 97884905440980436741839553979207291513230084 7 .z .z) g4 g5) (.n 109 [1, 0, 1, 1, 0, 1, 1] (.n 535811 1071644 2247400893699 2 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowP (SO.map Prod.fst) ps NE G [0, 1, 1, 1, 1, 1, 0] (.n 379826 865213 1814483553202 2 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowP (SO.map Prod.fst) ps NE G [1, 1, 1, 1, 1, 0, 0] (.n 140678 140678 140678 1 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowP (SO.map Prod.fst) ps NE G [1, 1, 1, 1, 0, 0, 0] (.n 323639 827978 3641487480349585463 3 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowP (SO.map Prod.fst) ps NE G [0, 0, 1, 1, 0, 1, 0] (.n 80348 1090033 3761567330619310728014068672754268471083068567575377166802019320846891432412 12 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowP (SO.map Prod.fst) ps NE G [1, 1, 0, 1, 1, 0, 1] (.n 499901 499901 499901 1 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowP (SO.map Prod.fst) ps NE G [0, 0, 1, 1, 0, 0, 1] (.n 152324 1150631 97884905440980436741839553979207291513230084 7 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowP (SO.map Prod.fst) ps NE G [1, 0, 1, 1, 0, 1, 1] (.n 535811 1071644 2247400893699 2 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowP (SO.map Prod.fst) ps NE G) = true :=
  (GrpP.allg_of r_0 (GrpP.allg_of r_1 (GrpP.allg_of r_2 c_g0 c_g1) (GrpP.allg_of r_3 c_g2 c_g3)) (GrpP.allg_of r_4 (GrpP.allg_of r_5 c_g4 c_g5) (GrpP.allg_of r_6 c_g6 c_g7)))

private theorem hord : ordOK 28 SO = true := by decide +kernel

private theorem hSb : ∀ ℓ ∈ SO.map Prod.fst, 2 ≤ ℓ ∧ ℓ < 2 ^ (203 - 1) := by decide +kernel

private theorem hTp : TL.prod = 2 ^ 203 + 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initP ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point has 203 prime factors. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 203) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleC (by decide) hSb TL (certified (by decide)) hTp rfl
    (obstructionP2 28 7 (by norm_num) (by norm_num) ps NE G SO (certified (by decide)) hnd hord
      hinit hrows) hs h

end Case203


namespace Case217

private abbrev ps : List ℕ := [3, 43, 16233337, 715827883, 140508608590164280225934233098866842745808905947]
private abbrev NE : List ℕ := [1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^217+1
private abbrev SO : List (ℕ × ℕ) := [(3, 2), (43, 14)]
private abbrev TL : List ℕ := [3, 43, 16233337, 715827883, 140508608590164280225934233098866842745808905947]

set_option maxRecDepth 100000 in
private def g0 : GrpP :=
  (.n 3 [1, 1, 0, 0, 0] (.n 51611 1100219 4838815908696738203 3 .z .z) (.n 2 [0, 1, 0, 0, 0] (.n 77416 1126024 95791565986342705182477378359005277174443624 7 .z .z) .z .z) .z)

set_option maxRecDepth 100000 in
private def g1 : GrpP :=
  (.n 5 [1, 0, 1, 0, 0] (.n 497111 1092398 2290925147607 2 .z .z) .z .z)

set_option maxRecDepth 100000 in
private def g2 : GrpP :=
  (.n 10 [0, 1, 0, 1, 0] (.n 803581 803581 803581 1 .z .z) (.n 8 [0, 0, 0, 1, 0] (.n 279049 279049 279049 1 .z .z) .z .z) .z)

set_option maxRecDepth 100000 in
private def g3 : GrpP :=
  (.n 14 [0, 1, 1, 1, 0] (.n 405439 405439 405439 1 .z .z) .z .z)

set_option maxRecDepth 100000 in
private def g4 : GrpP :=
  (.n 18 [0, 1, 0, 0, 1] (.n 95668 873676 1832231466420 2 .z .z) (.n 17 [1, 0, 0, 0, 1] (.n 189353 1097711 2302067008425 2 .z .z) .z .z) .z)

set_option maxRecDepth 100000 in
private def g5 : GrpP :=
  (.n 22 [0, 1, 1, 0, 1] (.n 150181 300364 629909113509 2 .z .z) .z .z)

set_option maxRecDepth 100000 in
private def g6 : GrpP :=
  (.n 26 [0, 1, 0, 1, 1] (.n 469789 469789 469789 1 .z .z) (.n 24 [0, 0, 0, 1, 1] (.n 108733 108733 108733 1 .z .z) .z .z) .z)

set_option maxRecDepth 100000 in
private def g7 : GrpP :=
  (.n 31 [1, 1, 1, 1, 1] (.n 1181894 1181894 1181894 1 .z .z) .z .z)

set_option maxRecDepth 100000 in
private def G : GrpP :=
  (.n 16 [0, 0, 0, 0, 1] (.n 284029 1109986 10237817057297828491318653 4 .z .z) (.n 6 [0, 1, 1, 0, 0] (.n 309541 309541 309541 1 .z .z) (.n 4 [0, 0, 1, 0, 0] (.n 7456 1114771 10281952276507228368805152 4 .z .z) g0 g1) (.n 12 [0, 0, 1, 1, 0] (.n 887368 887368 887368 1 .z .z) g2 g3)) (.n 23 [1, 1, 1, 0, 1] (.n 200243 200243 200243 1 .z .z) (.n 20 [0, 0, 1, 0, 1] (.n 548329 1096723 4823440885310578153 3 .z .z) g4 g5) (.n 30 [0, 1, 1, 1, 1] (.n 1181893 1181893 1181893 1 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowP (SO.map Prod.fst) ps NE G [0, 0, 0, 0, 1] (.n 284029 1109986 10237817057297828491318653 4 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowP (SO.map Prod.fst) ps NE G [0, 1, 1, 0, 0] (.n 309541 309541 309541 1 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowP (SO.map Prod.fst) ps NE G [0, 0, 1, 0, 0] (.n 7456 1114771 10281952276507228368805152 4 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowP (SO.map Prod.fst) ps NE G [0, 0, 1, 1, 0] (.n 887368 887368 887368 1 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowP (SO.map Prod.fst) ps NE G [1, 1, 1, 0, 1] (.n 200243 200243 200243 1 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowP (SO.map Prod.fst) ps NE G [0, 0, 1, 0, 1] (.n 548329 1096723 4823440885310578153 3 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowP (SO.map Prod.fst) ps NE G [0, 1, 1, 1, 1] (.n 1181893 1181893 1181893 1 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowP (SO.map Prod.fst) ps NE G) = true :=
  (GrpP.allg_of r_0 (GrpP.allg_of r_1 (GrpP.allg_of r_2 c_g0 c_g1) (GrpP.allg_of r_3 c_g2 c_g3)) (GrpP.allg_of r_4 (GrpP.allg_of r_5 c_g4 c_g5) (GrpP.allg_of r_6 c_g6 c_g7)))

private theorem hord : ordOK 43 SO = true := by decide +kernel

private theorem hSb : ∀ ℓ ∈ SO.map Prod.fst, 2 ≤ ℓ ∧ ℓ < 2 ^ (217 - 1) := by decide +kernel

private theorem hTp : TL.prod = 2 ^ 217 + 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initP ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point has 217 prime factors. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 217) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleC (by decide) hSb TL (certified (by decide)) hTp rfl
    (obstructionP2 43 5 (by norm_num) (by norm_num) ps NE G SO (certified (by decide)) hnd hord
      hinit hrows) hs h

end Case217


namespace Case219

private abbrev ps : List ℕ := [3, 1753, 9070197542196643, 1795918038741070627, 3278244690156222434135906137]
private abbrev NE : List ℕ := [2, 1, 1, 1, 1]
private abbrev total : ℕ := 2^219+1
private abbrev SO : List (ℕ × ℕ) := [(3, 2)]
private abbrev TL : List ℕ := [3, 3, 1753, 9070197542196643, 1795918038741070627, 3278244690156222434135906137]

set_option maxRecDepth 100000 in
private def g0 : GrpP :=
  (.n 3 [0, 1, 0, 0, 0] (.n 167113 1163956 22808349280797158657448016384676785006598992063080778444363704131556554101344323090697311487337323437582933329393641796556494234334465582642975837361537765853837365176083582348159248608139998640204088149707977 33 .z .z) (.n 2 [2, 0, 0, 0, 0] (.n 356 1158464 4102859478076249979525462930970545735177314756861626895873356940940824905387230301022596030146375916395950203708760187892610306604969825934488961588080116175846357944116188768558579968022320673425017679782353943309851142807519790622332619300307891775626099407231188363148442161523121752479963888013307252958592839162948614645363234497640146891079349515978201837428374593792201662153253182371150162286226495462315802337515854102884 68 .z .z) (.n 1 [1, 0, 0, 0, 0] (.n 871594 1161811 3186921163356701539581062015595176774051172310209736535273803608695343038701466218992441690757049644028883581038570517958039162222925819624478708585101701298178368083011490109749349442959496658448290979299552006812061005649732535060159324941760669785531428329516192062894342402034406745019211054747545114594474 49 (.n 1069 870673 61214417190975745583765940108688033705598236042022719854629567153696733513168706084021810402405023368336528979320524018643967383815258029672121201778620780903177733666699325625307850595711933755398845965793205310600780144462054627006653018163840687808485669041549063096365280957229538308375680204887588426590772367258646181551832729714077841541077942246897350795326172963606458490650089530249114462220207473678054514811560089235675915879259569395029489837662091471551431933114253122597931939110141686022072767527217784558780017519760971181582867439332980184046929470238549972552704907713373713878980853302069986540984993367802853409211933489197859024664612847843607410954630777653957993093478459611540507359625819410848873985398268187329526859080989100651558978386733011588339803308888545658917879171776513069 128 .z .z) .z) .z .z) .z) (.n 5 [2, 1, 0, 0, 0] (.n 65861 1129196 201455376953523940291507449277549878331870743167301 8 .z .z) (.n 4 [1, 1, 0, 0, 0] (.n 111409 1102846 73614556292981028546038078045051837784701857292157081289123377821440199283779249069788564194521625393 16 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g1 : GrpP :=
  (.n 9 [0, 1, 1, 0, 0] (.n 192343 769381 65451722481056938941162772654626395457253207 7 .z .z) (.n 8 [2, 0, 1, 0, 0] (.n 171188 1157021 77230717185744052656460435257236404647903729920606351598148126517953698013566993269339891564510616756 16 .z .z) (.n 7 [1, 0, 1, 0, 0] (.n 73081 1145233 1160196391061356780953545374102251158685339329288904237709870501779989974477513598605178651736950127698222453684251081430510763920594887766568868414237971133725808270670649246741503353 29 .z .z) .z .z) .z) (.n 11 [2, 1, 1, 0, 0] (.n 1004738 1004738 1004738 1 .z .z) (.n 10 [1, 1, 1, 0, 0] (.n 916159 916159 916159 1 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g2 : GrpP :=
  (.n 15 [0, 1, 0, 1, 0] (.n 33499 1125763 883316507263397102400677868553965960841563549351433125691949787 10 .z .z) (.n 14 [2, 0, 0, 1, 0] (.n 47798 1143881 17360805158797981577192715328040604856852472147452894639461172468872960070110083503143606 14 .z .z) (.n 13 [1, 0, 0, 1, 0] (.n 11359 1131688 260678101977809414832787437807798785172126626216866694335389725136497313903302635748201139664268154344837448142958862813341197676815407255773163924294913763136303192353887 27 .z .z) .z .z) .z) (.n 17 [2, 1, 0, 1, 0] (.n 77804 883133 3884060547213242348 3 .z .z) (.n 16 [1, 1, 0, 1, 0] (.n 233413 975556 8997919043078094074384325 4 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g3 : GrpP :=
  (.n 21 [0, 1, 1, 1, 0] (.n 409036 1113676 21541636380023572398855344766412 5 .z .z) (.n 20 [2, 0, 1, 1, 0] (.n 36944 872918 3839135241505640528 3 .z .z) (.n 19 [1, 0, 1, 1, 0] (.n 110833 718429 61117206365771439198563418874564223170621681 7 .z .z) .z .z) .z) (.n 23 [2, 1, 1, 1, 0] (.n 1151576 1151576 1151576 1 .z .z) (.n 22 [1, 1, 1, 1, 0] (.n 1090939 1136416 2383238178171 2 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g4 : GrpP :=
  (.n 27 [0, 1, 0, 0, 1] (.n 170641 1121359 200057218297763246402662867194557296226717847952017 8 .z .z) (.n 26 [2, 0, 0, 0, 1] (.n 114431 1130741 696148177164919368649871004491221292823390629243187609646410582043185301298927477953106186434597461569503302374217858815 19 .z .z) (.n 25 [1, 0, 0, 0, 1] (.n 8776 1128466 5027892078325536633490045641611783076188691632399773780892162668606811034007550367386338576494033597259365072342373643491862290112200904397180893889856898031335993029621807077946212889791245066824 31 .z .z) .z .z) .z) (.n 29 [2, 1, 0, 0, 1] (.n 308153 1148126 2407795045305 2 .z .z) (.n 28 [1, 1, 0, 0, 1] (.n 113761 1080589 9966678131334549321399393 4 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g5 : GrpP :=
  (.n 33 [0, 1, 1, 0, 1] (.n 238948 477898 1002224985444 2 .z .z) (.n 32 [2, 0, 1, 0, 1] (.n 592178 907286 3990287355533134130 3 .z .z) (.n 31 [1, 0, 1, 0, 1] (.n 96328 769981 288084225956884378204913324031805247380557870525120084040 9 .z .z) .z .z) .z) (.n 35 [2, 1, 1, 0, 1] (.n 184421 184421 184421 1 .z .z) (.n 34 [1, 1, 1, 0, 1] (.n 553264 553264 553264 1 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g6 : GrpP :=
  (.n 39 [0, 1, 0, 1, 1] (.n 46171 837208 7721881668519711079445595 4 .z .z) (.n 38 [2, 0, 0, 1, 1] (.n 123374 932264 8598620715230673133232622 4 .z .z) (.n 37 [1, 0, 0, 1, 1] (.n 387346 807448 144053603648527552858503305009906729886248509761810 8 .z .z) .z .z) .z) (.n 41 [2, 1, 0, 1, 1] (.n 435008 435008 435008 1 .z .z) (.n 40 [1, 1, 0, 1, 1] (.n 30781 61564 129109096509 2 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g7 : GrpP :=
  (.n 45 [0, 1, 1, 1, 1] (.n 590944 590944 590944 1 .z .z) (.n 44 [2, 0, 1, 1, 1] (.n 1181018 1181018 1181018 1 .z .z) (.n 43 [1, 0, 1, 1, 1] (.n 1180579 1181236 2477232620451 2 .z .z) .z .z) .z) (.n 47 [2, 1, 1, 1, 1] (.n 1181894 1181894 1181894 1 .z .z) (.n 46 [1, 1, 1, 1, 1] (.n 1181893 1181893 1181893 1 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def G : GrpP :=
  (.n 24 [0, 0, 0, 0, 1] (.n 26329 1174363 14352761333049920304846724726946442803332428967294018238852379268171883410020334786676851406787443550111453892443542339591463969332734547852877204948828198366523157764169912397557253060246126216857593893545963434327583646723998971289735734439295757112598141826799207889760889954448269531011118774521678722252560966209128279713111262670146186762124219995188603899580380167208500021519168388052011744485534782981177771377686922747635505123290720052648462274626878480072244990910483978434173153438623449 79 .z .z) (.n 12 [0, 0, 0, 1, 0] (.n 15601 1132936 4012448594570074456288866260662524260037005051657938465791675513847683264059480009344824848400272629348574790737004305874277170482771374842110820576478856160849192918636796218928597246705266984470031650253559843484936740656203300029075479677230417180803002742777230333588205093258534244875639073823058873868033173442718702010258232107394576362264832814379876883544190104020817480114354498412513664744041802950590112822772971355377 68 .z .z) (.n 6 [0, 0, 1, 0, 0] (.n 17323 1153741 443019359655824067917130249992593442665775634358536826014666458036800338168602266127809981932568397640422504643153268353050816872997472769363667878401752206294861776360672687410622543291415582323493624397498268488711350970193422781758306153449621961146075425552370320318575588670898414022205719232223006187633660466664671953776332370771241747261698872758512704165975448853779264663841911093147998710726494536619 65 .z .z) g0 g1) (.n 18 [0, 0, 1, 1, 0] (.n 23659 1077643 1773267231426520381691273796874416318128862865601338397529564310953067 11 .z .z) g2 g3)) (.n 36 [0, 0, 0, 1, 1] (.n 60811 1171966 8481528488494873033108012551227971568601283418339347503136162855920193050884763019 13 .z .z) (.n 30 [0, 0, 1, 0, 1] (.n 363076 1168924 8459513493137744840587892302230491711393092316215066104095329434395228910014270020 13 .z .z) g4 g5) (.n 42 [0, 0, 1, 1, 1] (.n 585688 1180906 10891940559226579611873240 4 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowP (SO.map Prod.fst) ps NE G [0, 0, 0, 0, 1] (.n 26329 1174363 14352761333049920304846724726946442803332428967294018238852379268171883410020334786676851406787443550111453892443542339591463969332734547852877204948828198366523157764169912397557253060246126216857593893545963434327583646723998971289735734439295757112598141826799207889760889954448269531011118774521678722252560966209128279713111262670146186762124219995188603899580380167208500021519168388052011744485534782981177771377686922747635505123290720052648462274626878480072244990910483978434173153438623449 79 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowP (SO.map Prod.fst) ps NE G [0, 0, 0, 1, 0] (.n 15601 1132936 4012448594570074456288866260662524260037005051657938465791675513847683264059480009344824848400272629348574790737004305874277170482771374842110820576478856160849192918636796218928597246705266984470031650253559843484936740656203300029075479677230417180803002742777230333588205093258534244875639073823058873868033173442718702010258232107394576362264832814379876883544190104020817480114354498412513664744041802950590112822772971355377 68 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowP (SO.map Prod.fst) ps NE G [0, 0, 1, 0, 0] (.n 17323 1153741 443019359655824067917130249992593442665775634358536826014666458036800338168602266127809981932568397640422504643153268353050816872997472769363667878401752206294861776360672687410622543291415582323493624397498268488711350970193422781758306153449621961146075425552370320318575588670898414022205719232223006187633660466664671953776332370771241747261698872758512704165975448853779264663841911093147998710726494536619 65 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowP (SO.map Prod.fst) ps NE G [0, 0, 1, 1, 0] (.n 23659 1077643 1773267231426520381691273796874416318128862865601338397529564310953067 11 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowP (SO.map Prod.fst) ps NE G [0, 0, 0, 1, 1] (.n 60811 1171966 8481528488494873033108012551227971568601283418339347503136162855920193050884763019 13 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowP (SO.map Prod.fst) ps NE G [0, 0, 1, 0, 1] (.n 363076 1168924 8459513493137744840587892302230491711393092316215066104095329434395228910014270020 13 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowP (SO.map Prod.fst) ps NE G [0, 0, 1, 1, 1] (.n 585688 1180906 10891940559226579611873240 4 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowP (SO.map Prod.fst) ps NE G) = true :=
  (GrpP.allg_of r_0 (GrpP.allg_of r_1 (GrpP.allg_of r_2 c_g0 c_g1) (GrpP.allg_of r_3 c_g2 c_g3)) (GrpP.allg_of r_4 (GrpP.allg_of r_5 c_g4 c_g5) (GrpP.allg_of r_6 c_g6 c_g7)))

private theorem hord : ordOK 36 SO = true := by decide +kernel

private theorem hSb : ∀ ℓ ∈ SO.map Prod.fst, 2 ≤ ℓ ∧ ℓ < 2 ^ (219 - 1) := by decide +kernel

private theorem hTp : TL.prod = 2 ^ 219 + 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initP ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point has 219 prime factors. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 219) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleC (by decide) hSb TL (certified (by decide)) hTp rfl
    (obstructionP2 36 6 (by norm_num) (by norm_num) ps NE G SO (certified (by decide)) hnd hord
      hinit hrows) hs h

end Case219


namespace Case237

private abbrev ps : List ℕ := [3, 647011, 13664473, 201487636602438195784363, 13775694692898492184744709216599873]
private abbrev NE : List ℕ := [2, 1, 1, 1, 1]
private abbrev total : ℕ := 2^237+1
private abbrev SO : List (ℕ × ℕ) := [(3, 2)]
private abbrev TL : List ℕ := [3, 3, 647011, 13664473, 201487636602438195784363, 13775694692898492184744709216599873]

set_option maxRecDepth 100000 in
private def g0 : GrpP :=
  (.n 3 [0, 1, 0, 0, 0] (.n 32788 1158169 37832562738515823371674194711794532655605639772593984269844589091137798508688647964191910059067038293835996526256751538855573880636096887944909021151649345473323888433850967136447011212295860820228346162629815084804663712369447223681863237464518122317386194632005868531280360965039797449455973157864513957818691030250683668764406312239117620416434970009762924491360468512620703504742332701428608921888671459607767379499449421224620240204182503587860 71 .z .z) (.n 2 [2, 0, 0, 0, 0] (.n 1008281 1178381 61716849873869587962077790227736038425831046075372071462783401625545400981429267922489210244254592372119033011304995652169382810021510572216660954055277765273 25 (.n 2906 1007936 70864968628961824855984993472122169867338481679143257787331377651915752463915099513708002424925398127213141298047263557744217006122295164064304944737540086627463867006681055153218538192635250367571300541403611293108635882710915614442392606478648883006110187164985058919073392429158388997589625997578087452073395575252477758888677982684100115727179125207110146713587591182463103230295309233337142695212373901423177567826274121350437446650085592974271244431065234611232317148939919454989062672767670644893180701321287286859839232512724140998256247361051433467278789472941103648928231015897902399263285729229959329500373271484750881005384106630389724931332924974301734445048499536679377718016916147647519853318082985084419617987857236609138666709125410627439017411659825657744165622461792658057910154814845619034 128 .z .z) .z) (.n 1 [1, 0, 0, 0, 0] (.n 556018 1171354 39269638034308787410845406129946878180917641922237175907120098300164819994665792102551265881995848404074749806650986970668564437023179763106765927455804562313069870225632273781482518046122140242265704785705373003400315603983106826319193032321754757888334518482121807381920659208766726878870257316932755111511928078341749324140764125436603124691820262100133924334809941205413586339673337173582342412581255517972388855828716955437052365214106808736462557438739383996289128618992563418216317299550014241851392077376296825701157844502532074945817242051063331549475588070891465746737194379679109425498680481586893506842739189454057472226767652413704476093283213511125345908867246508529667652618033748835688034943724550934910859490948546563073303633758156153373898365121235902924885791104921372957252881251314 127 (.n 5836 554329 38973215783608067094942488128899971105680609841185595629642113867872343916795858471271955391907641680121068909394802626433599538350120817717590805067158925846506579804232190887242992606784906286678325123853419883939085611122398461097498878953642913005819967646558145451539006396108346155920811737484125201862513974485161421392679930448201759000004846921934256376949653563763748510627097730284146470902489705781563689344443314568682992770484281862632532682501538796246858397598689492217936396320303008006842283373563175151927053761733004119842311039726723548391553381191124562194385734100521155281740096149299935163767687585866268897177018324465675261293781370280307362238658402360589079987650091391585985407758107887157134132628897188589215627234498723642478341935893168000100243851996746814201947209844397772 128 .z .z) .z) .z .z) .z) (.n 5 [2, 1, 0, 0, 0] (.n 331871 1166063 342318728771421771861732351744240864620588643141781394971155668153559873197484154822650853554052643639377455812703 18 .z .z) (.n 4 [1, 1, 0, 0, 0] (.n 5053 1108054 1122531588410072070518493160572601885820446753898788587156518387374769234453013315759806399012219704837595426793649701996982437197745957708962697583766101352779369345748588894330295229 29 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g1 : GrpP :=
  (.n 9 [0, 1, 1, 0, 0] (.n 46699 1054288 394456152992138269219067077884575333045107591399902066283 9 .z .z) (.n 8 [2, 0, 1, 0, 0] (.n 39194 1170629 6647334997541889059638608258767953619485492434920059736521498423893480424324924294197118362792020784105373876204882816191795568915058301210 22 .z .z) (.n 7 [1, 0, 1, 0, 0] (.n 2533 1167973 4136536941461145402866270457676243422399824089737240456749348878211976880393022209795439194108263196614288898599546576885752984886588212950891089436532889515032060365684854455155263861272023893855215526146108535057266992822954430183679666407706697016622376214433972369298714927812005727712205642312521664445670019870953508917451734635507836463783480812300969727662173961474140080127075039952577331911933886206429897546462878763493 68 .z .z) .z .z) .z) (.n 11 [2, 1, 1, 0, 0] (.n 189779 1071329 2246739944787 2 .z .z) (.n 10 [1, 1, 1, 0, 0] (.n 106273 850198 318096983027164389565961591510520158921405421444673937185 9 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g2 : GrpP :=
  (.n 15 [0, 1, 0, 1, 0] (.n 21649 997384 19292220320008655578454135166097 5 .z .z) (.n 14 [2, 0, 0, 1, 0] (.n 272666 1069769 3691638903893622702479708002295649187591465193417224212135558513058254170394 12 .z .z) (.n 13 [1, 0, 0, 1, 0] (.n 52843 1163548 22800354377069568446335240977317892474275372842795808103495933408948088117853624422681803756644702763473054228443743169484997567028884228815408542463336393658224183586753501632089891450691616143179671234727531 33 .z .z) .z .z) .z) (.n 17 [2, 1, 0, 1, 0] (.n 112124 1009571 2117223953916 2 .z .z) (.n 16 [1, 1, 0, 1, 0] (.n 332461 802363 3528830498214580909 3 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g3 : GrpP :=
  (.n 21 [0, 1, 1, 1, 0] (.n 400561 464023 973127163057 2 .z .z) (.n 20 [2, 0, 1, 1, 0] (.n 67406 900578 8306369625123443747915598 4 .z .z) (.n 19 [1, 0, 1, 1, 0] (.n 202219 970906 18780060318118758687837008369131 5 .z .z) .z .z) .z) (.n 24 [0, 0, 0, 0, 1] (.n 469 1155343 10936434751150779446475175321993488657427571501072361752982896416811560068504201250059876678505320858817555313605564692832341421494353588759452663085770218813415101256273965079862924881891205545449330912104508707757972164123050226486998080910177701579931949609507602524088723453671444922379267448492060141721287200516772335670418177024831742188549984537307106994724985186459582933 60 .z .z) (.n 23 [2, 1, 1, 1, 0] (.n 963758 963758 963758 1 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g4 : GrpP :=
  (.n 28 [1, 1, 0, 0, 1] (.n 436528 873058 16887405342935387501684167452976 5 .z .z) (.n 27 [0, 1, 0, 0, 1] (.n 33034 1108933 870111068551605585119564364946750137344371786354331768575787274 10 .z .z) (.n 26 [2, 0, 0, 0, 1] (.n 3719 1090241 152616418460938684100405352957224610181048489333647629325499837406409051632404082678970131606337216017600135 17 .z .z) .z .z) .z) (.n 30 [0, 0, 1, 0, 1] (.n 15841 1065574 514744077693177471509372020769458056251351561439640568627589262881388527389454371278517659119580784673675870514307690756210516197163617275390518050139452941110987667155323993569 28 .z .z) (.n 29 [2, 1, 0, 0, 1] (.n 539969 1078949 9951552620607780829019457 4 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g5 : GrpP :=
  (.n 34 [1, 1, 1, 0, 1] (.n 1135549 1158721 2430015198141 2 .z .z) (.n 33 [0, 1, 1, 0, 1] (.n 405568 1042858 9618669761743288128647232 4 .z .z) (.n 32 [2, 0, 1, 0, 1] (.n 590633 1130198 21861218544330435267945208283945 5 .z .z) .z .z) .z) (.n 36 [0, 0, 0, 1, 1] (.n 79558 1181278 1525178186833342870126393333045348328692943536899255336166282486170268682974598942295813429983878791770123989663141872388880070 20 .z .z) (.n 35 [2, 1, 1, 0, 1] (.n 363068 363068 363068 1 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g6 : GrpP :=
  (.n 40 [1, 1, 0, 1, 1] (.n 388699 785296 1646885465691 2 .z .z) (.n 39 [0, 1, 0, 1, 1] (.n 583048 1173994 22708357294123255946081420764552 5 .z .z) (.n 38 [2, 0, 0, 1, 1] (.n 730838 1085933 4775985863719593686 3 .z .z) .z .z) .z) (.n 42 [0, 0, 1, 1, 1] (.n 79264 1013704 4458319244735624608 3 .z .z) (.n 41 [2, 1, 0, 1, 1] (.n 259133 259133 259133 1 .z .z) .z .z) .z))

set_option maxRecDepth 100000 in
private def g7 : GrpP :=
  (.n 46 [1, 1, 1, 1, 1] (.n 1181893 1181893 1181893 1 .z .z) (.n 45 [0, 1, 1, 1, 1] (.n 590944 590944 590944 1 .z .z) (.n 44 [2, 0, 1, 1, 1] (.n 858389 858389 858389 1 .z .z) .z .z) .z) (.n 47 [2, 1, 1, 1, 1] (.n 1181894 1181894 1181894 1 .z .z) .z .z))

set_option maxRecDepth 100000 in
private def G : GrpP :=
  (.n 25 [1, 0, 0, 0, 1] (.n 5578 954253 460968524526223885584915718756796628037537218895744262167878005557893099222150158542648221153723776468430919015734719683699337726638175331959595069757741530276632529169050244554 28 .z .z) (.n 12 [0, 0, 0, 1, 0] (.n 23299 1153909 17741814294044680136280181907600143069088850783918637842202312788852062148604844171672289027140604601663779473693647749231159291936769579223873468906412538274003934058512919523229270999690956896195153673618000134727704228069524133239484744817980947799307709889665795 42 .z .z) (.n 6 [0, 0, 1, 0, 0] (.n 17839 1176529 6856552899500262680940892516000557163601550899903418466009643587465750338384714370226321424764891813845560627667509547876676059744616389938275815917701476283873636342875635269592977057080826205457610056072757683004799710843049980933288950710731863156072805705864988628034241104355075306581779357626666607268571082539947963528687117524729959383964599120237657865249886949467528633801710931031507256899872767322588718459213890838322705076477590117299449077890477451193689663330492264647864894895 78 .z .z) g0 g1) (.n 18 [0, 0, 1, 1, 0] (.n 303328 1139878 1875675289079204188253913622413794707244924473291124732691465023824096 11 .z .z) g2 g3)) (.n 37 [1, 0, 0, 1, 1] (.n 223501 1177051 100132466382600369728945262732321971132131597 7 .z .z) (.n 31 [1, 0, 1, 0, 1] (.n 10561 1143121 203939697135639325999447221310937910767015765748033 8 .z .z) g4 g5) (.n 43 [1, 0, 1, 1, 1] (.n 52843 617368 2715213621759102571 3 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowP (SO.map Prod.fst) ps NE G [1, 0, 0, 0, 1] (.n 5578 954253 460968524526223885584915718756796628037537218895744262167878005557893099222150158542648221153723776468430919015734719683699337726638175331959595069757741530276632529169050244554 28 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowP (SO.map Prod.fst) ps NE G [0, 0, 0, 1, 0] (.n 23299 1153909 17741814294044680136280181907600143069088850783918637842202312788852062148604844171672289027140604601663779473693647749231159291936769579223873468906412538274003934058512919523229270999690956896195153673618000134727704228069524133239484744817980947799307709889665795 42 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowP (SO.map Prod.fst) ps NE G [0, 0, 1, 0, 0] (.n 17839 1176529 6856552899500262680940892516000557163601550899903418466009643587465750338384714370226321424764891813845560627667509547876676059744616389938275815917701476283873636342875635269592977057080826205457610056072757683004799710843049980933288950710731863156072805705864988628034241104355075306581779357626666607268571082539947963528687117524729959383964599120237657865249886949467528633801710931031507256899872767322588718459213890838322705076477590117299449077890477451193689663330492264647864894895 78 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowP (SO.map Prod.fst) ps NE G [0, 0, 1, 1, 0] (.n 303328 1139878 1875675289079204188253913622413794707244924473291124732691465023824096 11 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowP (SO.map Prod.fst) ps NE G [1, 0, 0, 1, 1] (.n 223501 1177051 100132466382600369728945262732321971132131597 7 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowP (SO.map Prod.fst) ps NE G [1, 0, 1, 0, 1] (.n 10561 1143121 203939697135639325999447221310937910767015765748033 8 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowP (SO.map Prod.fst) ps NE G [1, 0, 1, 1, 1] (.n 52843 617368 2715213621759102571 3 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowP (SO.map Prod.fst) ps NE G) = true :=
  (GrpP.allg_of r_0 (GrpP.allg_of r_1 (GrpP.allg_of r_2 c_g0 c_g1) (GrpP.allg_of r_3 c_g2 c_g3)) (GrpP.allg_of r_4 (GrpP.allg_of r_5 c_g4 c_g5) (GrpP.allg_of r_6 c_g6 c_g7)))

private theorem hord : ordOK 39 SO = true := by decide +kernel

private theorem hSb : ∀ ℓ ∈ SO.map Prod.fst, 2 ≤ ℓ ∧ ℓ < 2 ^ (237 - 1) := by decide +kernel

private theorem hTp : TL.prod = 2 ^ 237 + 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initP ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point has 237 prime factors. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 237) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleC (by decide) hSb TL (certified (by decide)) hTp rfl
    (obstructionP2 39 6 (by norm_num) (by norm_num) ps NE G SO (certified (by decide)) hnd hord
      hinit hrows) hs h

end Case237


namespace Case253

private abbrev ps : List ℕ := [3, 683, 4049, 85009, 2796203, 31797547, 81776791273, 2822551529460330847604262086149015242689]
private abbrev NE : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1]
private abbrev total : ℕ := 2^253+1
private abbrev SO : List (ℕ × ℕ) := [(3, 2), (683, 22)]
private abbrev TL : List ℕ := [3, 683, 4049, 85009, 2796203, 31797547, 81776791273, 2822551529460330847604262086149015242689]

set_option maxRecDepth 100000 in
private def g0 : GrpP :=
  (.n 16 [0, 0, 0, 0, 1, 0, 0, 0] (.n 605779 673259 47334828776470029429391069202022899021941864326963541042532714461353336289359583934659702554277718218856831270126122522692367809092419143761043532492518365786080934521324978619855039571486119851865420963082904548375691825979071913264350159807573584543182111015536306243911122684018117475263399984670166312172116459446799668936232970121007502559742190515704818686614964332378677561640061049104732818528833835061594836799705765945557081214620771096092515563588886629278395222003843291223505090867720604881335170195983876831201464379100583584939955114635466983362287731521700987414364718175828094433362435091454737516411877033702955234232271015871571895273313177010127408646394152380473367255233525666649199886860002526605532203498015959642131122368774678413558046767116233753811556582852414493114758074219445843 128 (.n 295571 377873 26567121573653600948834043696691715000741237748706052802954934487564897178449070193899012552791006660119330828330208393072435410308373679666653469568477287452811140738977543758522809176128680503966475307741524811511466656841478905784433474403947263626363102375305744053326800651031056813049381452954838167831131224204363998104242996010082353788028429613130470225567988021472090880221538202650487768616430340315584943405117099754410340613477094787481956031309033046272804897479758729241754987297389652249989205818766730207341332426070932713000194388773862128924919871919844605155976413941495917575335960404266973422758829607198488799403280310886332683730110775140713981528656598090999535345548093547534916819916023785171587875494538418267816727503810320788599171167652841615281230463548505360631789711041790611 128 (.n 154994 220586 15508742609794148047882269760373418625756118453874952788519950439195692250455705456188239823444083736516389043555481063240493561116861320497318343863731142623465713743096311080752795354156640210249053088670431643777937256977906585283444056589696120996971480811836229146219739664067703736659982853513586210138227267203805104423665408374570300919621965497159134093410276931451480251877024576388067963360953034296011415011333855001809539130752790028050240066658892835327941045007224062698279241022898829087014858324334501725702586262606572604515050321194505254373255353942914488868031142040007447837883639654534151731640468829440714702326678832049202961845670292451745895187492519318964189861688991106637139351771853521653533638234583703660378565998522664191191334767332232321384539876730281888764576892555779442 128 (.n 73901 154829 10885564381146298654752174204211251304563450618476175781112200731344208932974945844540293161686693018168450456863388739700318191391164582911994016304769189545728879413795766500370801669165108153520605628027043199181402579947559705270533998248629594578888923781284851057422683906381112284223637449973351219177200965968746692438405369618463754349064646964948872403688070851538452845530430922446156811397230479244795750388408937063285600888550901579167167436655680013831399323322509098471865028501775821220298403421237919459248634508813085166250015462941801752205885738309918086066996626420401817855583309431750822392170649358701069892308566182662069562149653424619656975765285217356232832191604746558070150503168406357305761425086553892035819989859431161338816404003354834297435894816290541317881087703411400877 128 (.n 1214 73481 5166229568442105891269383941831663383105131423753391326820228728303931737474355515821197575376592873479786295633976794001876168000629174904073839814739971337878159997233212747578138882676374356803062604961739943574501286347505477539308154435136508405186301548822514027566402917270554465650594841063892913045925529410468312245749224826434120186334433366112118089279894416711242891980051973123520353327231116603193382426622536260325235215168578375557005795261548742546984136586429745660031137422149535458873980113269808889884374446264018924211502535942977987640683035093326346868462597995571744547668534311071091236907604416638342819309233126933506107768493669292014070208831714211869382069726357528152159511405747094836570128819255756021906751718359529261181979819750983045145502424500199808045253519493563582 128 .z .z) .z) (.n 220631 295216 20755754935831593079176645371013310554087532921166777989643771445830946375676733344924449405469694468366192386063692068927794960767426552286195923294419030022249722097645766033364560004248068198941702137171504646119635784232178328472575698721525833420891755761219259229686266658141792478409026553299000207040502987955717309777767986099089798188512777637854742802653493704169289383803522832152239177991064438363228098661922172713563181850102236422211315973090461551059614267994233016550372785278285286463088126173075560875089256735049450732330383705502415313308746935849359545479298999995933776206792203273012733074503267873048314736953310211646519726200245568652695787011535457849401522802748237280754509801008047477684170520263228127460006585880455271239395714877853983026618566637613316414533656657638153687 128 .z .z)) (.n 475193 546308 38409283267968094262049127398373648737517132294733814845977036126838282809457045688887542564301541163034299940894846820219933124197187781618514958097993530037618247327240926523389399769378942651272686484298433319599674282970281486870664409256481513592008202764761467871379675227639114611384204444516310052285263150829668209110600936173424226592955371911017734187534915408827329704347319921619204846334055661347582950719969991372378859750390520731441733009385523917252189476239609835781464838488228922717554065806697825698702977509458927023378700809122247778498161705898167427101587121961760243023681577148147474856140253131355870885393683646495160201919436220008631901731984669890620969007068016889126866015633515688539050862631356491971424333962491101820417750446969612954270737282335488466664948442111361081 128 (.n 378409 474983 33394635613070480022144758318714216913359004523114285750896695573722995268653138624670782938632436101273811347060864538105703331772719817048366427906688860850981358816588368700081553170677886294742122788426527865685819906572537566538205505450477958500921084299799225871376056261791901152781020230111077572125033162647232119518613496359893770585706462420452768065371693883053930489308788411079385499213336064817319978141815984476013183043906907680229056471375648295372172758928808153291564700427325307570217802989935884962532165760247156143268152090959034929567652763123147879676051732484577008749152359715889750655049915342691586759079418305394965849458918533137857872527025499598640893170229341224820697177732900041048518126209394608651611221347063657224831319045400794372391893007302099383105823356605548073 128 .z .z) (.n 546608 605746 42588191463031624693624362891092489796982143567976350835261961127208131189112251770478755480032835246616516045155503865917577211171745620323680121592624451977185521354213981582309081894310487399652890845495863068755019224237540224749534932803698232942321640480344706959035856721131838937740382084028953142655563956209031058927698282484741280288389921112596038847917572011475519454149227267120949327622759546320224760366084322805922763540820442679413085662473669919455413112107053702877509312432170181817583252359109998268042530867431508885025169795908933392702243983964214448985351851851932319400135862960762009106639033530786196436375987789346177364949178650179274253811298903568791042014382396212117419432936310623692912232368886069453556080468380939846209245224817469111473167591005102499062506186298906416 128 .z .z))) (.n 892478 958016 67355242663442186194575701851871897264130970083674425869706424758227254287601617007646089030339636165080820012642233386447585345928962797972138597406945696613474672697183438049566999900198988702499628002607582736772008855607121689171092648114992329196901852605062730163920132584194190200940006208304501979272928341344496453270017913458541295890259386510950502587592272200212350940941050824479614605926496494945793894125627151839341479642184994114313350309432387303748589818676686525170122175309344070663612539425702085692266894494846129322208582782412262194896128999004273107736324999619222396083002617475067470698933424551437643828928940884651546620871088755908362066302842222425261001736170189969910085900449145039627319030371772026400032143023572590699894190478429894655676612533639950181248864670601551422 128 (.n 754733 822836 57851140757409615226442781025155316597862031010229455140726582581393215049883642185212763123821679716584245157300518933611246077756779099215574494383918184801473663091225586786505862313850194012500651859845959971756864155018834926703762289741251403621022477264971546071781665581983869580446601946920011974602617029871861194690398817037236635635040485788968616140242734405692943562009434503905732616754015858691424443678482609921297586624652998309247881730657742751331716552930114681410603927853551761125396853772157854192092091464624514035625171758225068555901386145580276109028868728447844315390467255384590116878640016146314899750237771618845554664452581859615497931325948674424331137601373886875075331967995334464157642084909374432167787003780667499050260765525472987951832481629663065510973601772531844141 128 (.n 673528 754703 53060913050922462248186011560476729615046906652143892245690295882587790629568739643308094001216389117083331621795262940076997962081780752206033794360502919997252425910001128768658911702250362901731816240702135416868705484221420835753572629248264586429024493398626674735776249235221893947892908940150319399038876702559959486962901420759586427566474784964533613392469967022954857095679145441134879016040734568443691815457815999785876335270465220738219122899425884642253119841118024045505559715994181832205529052467872295565376323557759458632053495401354013586114861393352297841504248208369540761195659731710150170660671312639934474988190606798305196676566286447729703704565637391636045361827844314764842185170491567780472545571574055240879620398395886866939743050075047986955818914255848552890480909069692061432 128 .z .z) (.n 822881 892049 62717299996709772017714578692280922375157418815662772412881991723792967815418202316973832649165792492605753540303657767428566494737303054488577974093454156318087878294140385186461710029839610743983075839099332369334942308666037345850668057970010739484069538516406975329441814989140530241876608663711879121766177681076861665318788423252665878701639102433668449930908407539631935462672476604080918784161526470468431294203918867009815463830032898957200938627554966532613753987199971309110876308672111884824707363734946185252566283959652161322237672591497416709018189382057922765036148536557471000504089805617453831963187736635710094756737257515730383483965714386937354276830555624565437706403685286996485502374723913275700247575500960806831361421124511139337460998798839073091947530834572678284203124545083444833 128 .z .z)) (.n 1049348 1120673 78791170366764931713997467675554949140042144542905356924493375455647557282148938015557150701262309538835463930122189731990377853459515654134419124067783809235776631547501751712948603780323316351355941676864873942950664602096231074122810988744250904970788702590809266604773824322374211150754301782637358261684191722446305040405872015918293298758512140404548313882219353133283004193032196375813205356007100020420195187796639750857581121993885153101372820604478705374725312696569575876091420282802821901236051616452976844922698698109128656028288670059351895314351538211473059841098614543439715901432066759890703113654942693908016911179793110047214392354496353720462549383428949748023766905919532494942143560292077994118445617323953071765208317617032168273755598607073439984272075972147883501870425346367613305604 128 (.n 959831 1048634 73726323471027893193178004143939919432678878197182100642418134871158394838718197914063051833353321017239154938044624536171594961963011123465080487677281300308778945680802621526429031639824958339545629111653230126671283978321674066133011289732146768407549824013930535446490311291111191435802995138472623682830960127647647061182605986270541271640487472181730040519459805365333166075932163597350815037613105694366546970937794824922755317498925210269444880623411021045889505053708946931537237930773061010067006146600361484845170264574043336825208840350173677109134219216855274273927131143672182456576402338488576390529161043715881113510287126915434515744119079932542843137372390797380935472600660238916655715196021213994285816069966154364281660744650171416967482372082992755458515841329838275106244920570968712535 128 .z .z) (.n 1120958 1181761 39618532731762284801213445865944393119170182994711697821898323825267146798351053541903050598563681777722258560616293323711755585073601062166672738797258765750939120771048121194657911223358865905942161981009870215235015935355328394517511844883641233757521173625366155195697776038882932285737569534056784389975622042491040074884914893544901260879157469974792052990285313627237665193530568448245550857598306907635595457019082231600824066151670157857495411061902123742022310679266149468225331738054448051624175752374893966749190138157692249468522782532150931634769252832234553419589963051372256092595177571153390226869318918895359285304646655420598763932141204012358715543344881022470708997184179985500185352084695153073027537884363347336932648644296708914692252480228112180356582034761108874020854592248510 127 .z .z)))) (.n 8 [0, 0, 0, 1, 0, 0, 0, 0] (.n 570044 771583 54247695455224660123807372785162199677819472990985000378209808484814577953642957348039052104979235164021146664262116261769679170005299725416509460335857556656011970270015750157044445158427833493237194014648554109031693065866430747912694123065265026571846907571707041520600294232473754531790303123571411826581576029957509465942921923875503101067033167259208901474471115871857818890718587882888003956211364156041063933800441473757134980815699566689675151812010638382854891119543893819194133566204402289249114886815811639207541410933351534451286595764806501234504006454070197471976872976867349349839653884342226749572933529455493915986731562741949718763282830790065190986528166259409313676723690013417641296288364386993920114689244755704852160104159114444686675100270727082851289660003083585473058242040030606012 128 (.n 189191 372646 26199626878658451652530978680683923312508366957953639278248383543470445336759525286589544789529489057460019005962348212369158285654213224169802439220461855480857278415497182957816047220899514373887453807562159809221038491649476831104107461319516347337803012874368374270738704190533258387981957758979068717863956685145602847261495110625508894798205878975975577869885308702905547712161499627753581919811131906182975041618554847018822163568917299885935587052475389331793106349691974291459894046332863908300472206065760442520341607771305185203655062456999847173509306166080020191640694887748233857410434182207776232203684261830094091876167986173649874840462104182131084912405110287323990734791006313805588050125386991276867027676185335263767238453074830222735256551653041125530763262016445487534289599447095763719 128 (.n 644 188953 13284720818518527391285851740293375641186115351202123843861902100345531715053015368701532259104203283129970632457609692748910807117700490019920137511063607440070870200408159213160926259765519397469521085187010052643612134552087654773326064660092120057043030616625660148563900088475243168660699424946809775884233800931842943130779361808930110421047976242575758191039632671992431673925244684261209101890536533653691584171094217080096819578253071438883579604451189837703163865688915329041977834443247696370670643095155498849240630605321858485783248741981358305307805954100584174719534866412805248606176024087066309012018777683852995877467025464230313300756399016520693650466638789377718143121378845899390540837427061046780299065728089712670761943651300164721709544217564264025797786965503224800652042327306535556 128 .z .z) (.n 373291 569674 40052076880054021557736545147375704747118692025904488877051109745324568976358969016290467578787780253373913353217767441039160348540396874160796241662629326866788678987225770387691804820304460921479870129748784431832914356180365167983575645968133224559299313182310426828025081179942524623716633023389019892928021472381352506483059110977917098691269945888555301861505204383025911883658481377080535962253587698942674931593134290497143948255151958539307704975235863229260534269388979153672101034242571090760876916476222915831847620713760792191303944439106999813744385264722601591441989780324682801833725172580387657634065088007117122666455526777448371293604945083508367650334236354938906021345422564984054793760724307580218174740322336465316413394550221750758189332324864247872592076458341498149846506381198602795 128 .z .z)) (.n 977239 1179251 82909614528506396244270921996448653627893427000329284343425132219971061945898909364053358928075226140150837193537410327133690138805489799135231439745138015196797003001702840755020949263677501041179757422582732822480571745085021893728248800874650496219169092254746173158443273315407954608742886498336173228080604977268979476206896588203135127124302798344498363054274199992943511235857857115114841283298479892101550822301819055332240861746542285372914768912878403083898947487555070165084910028930122224911772011679330639663273469401730484333940818129395268261955771910007333610986792285123292994920218623696432373575888930793852540242206232537046212232618572597586105899812734230811474775488107287613914048986403111783295124269137069247943433931566733767124607449744550125762588276348864044450527609039900043607 128 (.n 772448 976738 68671530477445437434363605235038345412670358987296062700962443601062589014123622598665875599319650008705184869500568967526294618766911067647883291979337490735035093473500965361403269116771715540944783358057693460971301669402991955622545626457911816184043364619699830774368482514143642236089598070618378505375525827805055303287844929612515366196256756904107442921697392695437526176784542228367854782945144051324977801431054734339104578123683060959554920272616417369249217311083452026504318466690903389436008337785421310287895000639092139805215862465989812229097183894483590379102952119576498803210339949508018466482933560541330450641335010176972197848196059203049105011237043909212607811874706906416253700834444091647336493581565648288758742120754781752325974331146627613425802508204686248647669703962237061472 128 .z .z) (.n 1179911 1180799 2476316164359 2 .z .z))) (.n 4 [0, 0, 1, 0, 0, 0, 0, 0] (.n 603698 684119 48098362936622472871788927166200528295956384745090317545490451565478242151826221902498630096242367756496381101486931457865859570757167141215985661808546951005515404782177018557924631663229337978199148779164743412167086334237378768472906333590834353260878261433182510515865515495087224334690703614788290523100223797909548625815914039229248644284979111350510865019147956986820862956852748499366037314267537601821650315511032503498285643215803770410264321305875768332105120274205911291358862120702126963438540405291134156198740927470022050545008453555898743331613841637190083316980302601989917752679831352375409174021973237782549343456264843681669651081733599212956404687384598537437537855937238125707568126543335550129660216523152859640866296197067105293157010576759456584551441752188470748291471567357060134450 128 (.n 255239 338606 23806376200951084364283709349193541568355242197717701110500532555736413503279176885480073423455461388659676887433015594276102056470864674980605666157991783323115926514877521701883238409034890886269696487686108980483264048514195351270083335223962765399459496941835708981020229692184228273748230404551442517162742086977695250443273265858570404297415109201225647646958240219193285306404893528111497148029324199416958734848580332778858800387106593674009071376214609769073847995422354213173705634742491213240031242186050009111771958572152304668167787678417724580197674037972292411827733215251984243797261528020921297539323421609824981971158982026843541766710534823884538577458893172034327572673591444544148827611691885453846858781541115039716540792793252830236448114464859106012351177923912080259469479725356016903 128 (.n 77081 160541 11287158022999776851779059856399788963737769476437189688952017376005426359156493972428424475908579469856496864009460541774079924984777352012291176514990060123068141978577699609574949254461426490082489331410904218486630881114311787413481560489350899618291822508552792953714420850920117034125403061510410781667477917886714121480148557716249119677533552985115348722200363232486891951720329983971321032606997499152009542647629046616820822152908607150351112518940551917959503449592182535061079517637068049795472768103293957436827152631914995273029683615705528893270758690166630212373895269989238931046624006022391377621230232064918581350084622091025964787241933205963955804741629572937731110166148807231534124273730807930709331919592441046057643174535515162388690451842425543742444423503462920527606498776477412633 128 (.n 386 77068 5418420808332344860550490512552781065050369713701729659522564055604116271655964072263193879028054333090656601109521993665049646269042454765022481495121459054472887009505890580640268511812077530141422016963907615755096946663697624669933214397359600316149985619940715103054041523962900813198872528731252143518014168716424320800997197623209540464967154458995516474004316334229359099428988215360501344882516183432486770153769965930329962209997774411062372550229919547466654295560676902888018364774505331546796522075756992552910545385613441383896117342007117469283702565341438929997784014574998975104773920486456779147945741934820447944617939288734219411329958327433351517182872390382677198028684575700537037463002930872748538349673691117704614245055823937504443811489683433122807684412072773598014793355171463554 128 .z .z) (.n 160613 254984 17927163180972760924026882956387566613597027470590225628685383998941372293771736608156501148850903760172060347137937405120687266915527898089336115615266290874843337733595128220807690352597673939177194891271307443074693280466210795150816532242573025098892586498266640465180322889925842633620867372866496189940427591689642649350368534197291079245496864588270510556183729343710192527182007605623545856315255565100651643276609533458473048127058552302684388047906131406599918573424583515497957677378485481893660524689249245959492578061879104342487610297788362816261981813922469270857162179479972643608553022270169336350241125990977792599060126633176360756558978200834266974708662739048590907279130833326902762644672587978731933236260517563960297474919448850982512481121101443961709422987449034515933102311567684453 128 .z .z)) (.n 425378 515159 36219290082376553697289694572249358508857043553183078861427151068290597851282454824304536307043004936972425698041256589551456751227249567403875798668766295587426380133606151870268775090740366044236029283070091662948161817926448971949017610671266683650857593817707105022391077566339377768734728391063339337534020818131528299541440777957264653412295478653528734286574149302726457764147804934430633774609592283474463508555607103498087653337517424209829364748481319015881030207677280951738907643018260650606937978847827951478945718889688705519459111863766303132289195491254197044041129719057362231097500161550067300419573848583322085223619790878186779026162302947733402695904552303604858741254933124222216918679546828886128625419538800789594551094711638931415101642736135440045191400903211494294913280393819356578 128 (.n 340298 424133 29819524011260493459078164329228015086015391398053442460592514302840477315976965542772448748085601109500359827026300146022978340918034541407230447612562654223508933023845363848126244256656218457461482070928685564343837483101300545616557418563483212494161481431674557139143840964304496651730696585457350789446589502834744095193839155553893577059068857273890924148402148113024155853779854091859350539890881147473711632911216571133399833732153296337478163380896447463368550548486382731064088508941086645248287608961966379281032817666510399006731994057702504929227417444209128420745590905067778660490434462820057473282223754427145250345470092560419064658806813140474960837813790461135562821135794652786504350810204764273807963314889565930735751672165692853382680039918016447499562799091728041124099435187988148554 128 .z .z) (.n 515258 603404 42423532429745378618054862828455044389886943122766051488530861340028147594839156107884143353268601756593229333645694218362202868078948745359868888996759905157559784215123050965775051099212049560690466414218790490592652435044302108888089600090767584528951324910451864676628408771517680996139466673749368164161649739768313503727382644606311680490379393518633819322378412330227147822837126710482174444260801028103612366379780241713340435109088353680554318704203320642707000797601765145718772570579181632745345168668852871414288839544207544308748716685839510642827198271973005810953361675641273583883404225845942619002551545660624692769317591904260381422682542107221990035840661856631113079936010127151114218010610058838923374269599559369341017445427627947334497691677954112461128317980779340871490541407714139322 128 .z .z))) (.n 969668 1073021 75440900621684569398641633969858603162458088964596226736098805791671297737436473315687717836969964683595419665660750296869135762909006096218997514313045536697300879693949976613474122246183514442622403507017077776449108792594984477518015273804220930713152780445975711194824537275546403058499296676668662902556120484886496887190402321609997335784077560283969063843510554660790698884971779637166765221569361276554476015274732015653567746019784934377716591416307018379585290230009084952636607390661813176369660505512312778958221502359975800287398080275288472227587184579126643259059310241552177205234855262509921010629005901861026066631557052101005218481651219278027305176277513285822024320402729221315703630753084415690852595899666593652332602068308774598458441912008058037362087230642829757470376377868826364868 128 (.n 793436 877109 61666913230520771446384821443410609571763576803297097546007564014784439751203542465089845623693404188236543836693424420577996291355067137153679824773800840397223969046789558263691786028969266576564024942571548624133557655312006870210384773825293443643319976511931268077176777223454987694769959196166210445031880948283628660449882929939495719663695616299202676300110577310449777611943433547269473512837290563457816484063622656010538025989556497528835079076706555156258658377042391195146703758246303800005066434064061683309126591612610654881240294405764572198267429203250883805265515980160313336198437071171363401142002527000719491337510448816205068401880224307809220530804389777743652998233460795027772708061859133368345627964919619148045458840549669377405076983674234681534613865924958261983878017784226782044 128 (.n 684383 792989 55752687370920117417725806663825846670071112846672400638023349739038620747421274859344795835144569837472457496170469615518695963960496791063718846535353559398163259878981159593035246829976336286002754817858154168485714108284859466693915248494122589546356305413684990011157105839702965278908071434632371585236758949714434369976214864509429328681917653118717726408086127077553930995568337185132799634879161635925241762118152205013081852862296975678346614282964272697000385372475725669089265867460379287648025261620588421857589865323009852894767201705376126812576487195617166752563009529109789784505677854929124035491141878654182441221442056734827684115584768394821815145355852212390916624945103961076715432444326829980633723790945876261324129200379759160641160234459836704424073230859536849748747580439909790047 128 .z .z) (.n 877373 969203 68141767234617705470521984200240941166337701238652355416087320534466579035709543184764003743183371421578098059112488812068811575723600793581756762340915413370008207970393879850912910309756311237883069973843418933750493757231395924826926694017066398631280813980952836447864543466967733109075971057721096291625294794590328155340600606040914121466623987371460045712771359764483137239807826964762821286223498538457613226597610948411166407699188440786254231164649365178356518605379184921774193795355454879682379262847241391247116913758576024139539937050659224827040079419445174851009176004833679028570602189789260841955281694369901876954355425636118565663264389919091267026163928695667790251249199831933925337734957750564347717249102023212798551126664451405098512386345670837963144758609863613116541386983354491709 128 .z .z)) (.n 1164448 1180904 1196333464208137435388220991369978955861869159015780155096428796552689221237506959577366329634936103895812000671883365738773195614441018878272240151510263966039796086461637188287317152 29 (.n 1074409 1163234 81783507125397573252483815266686459039613249203650744243392645587061085287108816049625872796352507131241490412996233711353718710415076902631013180638756729979204372101771842052059562575350134337843878080806004956138378265639392551001909247531449952853465407132613596649587317829140493567545092660834504383545641615617547042924563419592548135369579133674733662149185168158993991820657524990173346377571706431967734669677138627218081108040847671866763143731607009573584669780628717710206360288459256864551750465148658175669421839162612616432325347224638431568585154663753652220729994113543276769441792988801715897789384411045482628979982465570608002846097186055131982487393180909769498407655843295733097550095463968314524267540439793191545903147770601452085702849940415825493513100988943850315460795162319414505 128 .z .z) .z))) (.n 2 [0, 1, 0, 0, 0, 0, 0, 0] (.n 589709 648016 45560068877700647140699246280382844389482687619255908379398378478637071725937576490404617452451314439656961382923044801843182544529333330265681053607128988383444115607051685940712517524923263084500108221694715768839609848759387900204525658359094803584721428432138201458980656213285006254018482156805638912925041644704682894229276835969107953832141224461749514314499819443382069320169645303559435882158050326847131745182675529039554057892235628388759233733457769147694275610040027644656183010197197327890668752337493460808890994767493380598215485198751661653109736038482289990956110870511456786846741670409175103484444129601130102744441001729966363567668448237664736168554384609915376531896926137762595218519350068992402859958623976005087676862733743772197523691524810512787112003008942076011212293762196242317 128 (.n 299828 351023 24679378365165018256339759868425227812932078211053264282399468684328034416501332568076478941022013999701447416351007671936738154356382225293081874103974216481045678444055491689098370020375819482031555340192625490115926323005524979499393981670377201785881918347563902253113617806737546478766123106790450390487059564554983748181213451424971047205301547454787615702976470819905793505879596263052220612751052954273763983723531181542702219179963026758140905312105420092620027563255834974569246527425174547575239702707783626431877296133467558210239710931017893327762671033409286533028815248650553275236885117444025471690253183828820523731533952192914322437342196384955385508067455106094249879407885872373766223134800073483632787166883530582529473008619516240670944096648785154729461479071280636474131831088757379892 128 (.n 115133 178643 12559855591933643710425950806522274586947136290222741204893145073140978391113840279729363798318134593642789561810943652651793920498403065572205246820026592897655242630804907674987184100845492977762769231752356094560358389620095867849098696535492107124207563231979884464418410232877917774815821038257693100556979621435098677477794544384973397023338568740135682839191174263722646900995182914420171259430332177026199862823916703350828286953519034402739898665583178507633785166284529966957145790073030032592010248453499504699880020880764475344399194050994478765676858008103097547824703565774428382066326934985533213618052150735119842349425548412921639720064297485219465907199936369814981793347111382091497394590799276516628780404747559933988983782357386887996083363128288655388920144491005743774070915038024155581 128 (.n 54608 113621 7988353020138100953776775115400057193004954407221354401689624296023557491505811828369320016199130120465561823668385129353196294951452829005125867138997898950163427493665401119193195684466088747373490259768555765059616536600283720383124082140542732846367155045608463360381811889829576768287709025699131966027068063210379490737059548406733151353766360136967536721230558661901137519806638091954235996173140005431766859200397553718999162606570446850022473132439678928526990153561857566267392891434187723055769322555944067215273891381248954560276038853728247542908593421668071718976099435813557768294742830186829122366664843310719389338496854295666541052068604344280231779633517208618225598403760651046033250393421127232420970215299871925012362757957884602163265684444797555736255642791911115278190054315611182416 128 (.n 158 53873 3787649667053637849150165585170339681401439121238664421604636032554287635187067605660739722153385085485308958969925249590140269784973621351397357142119434541885616571796051131979645947410739284732835069144035583280589034110606794862239403825737659762339645370385081821373851553923173797245254319118759904118869636743389166826431377982861795515259357850475424055795684405980673424637935280853120063173402052145016971687602843244061797571031708037296801317687402399491111216052443808934372062637282138299289996516688250219870815393322449333049197762538428924650679944618417190127811445292348367110003130998966692828814631933360936184274334335631918148058596690916958028573595817433705940921206002708742507666369537846842096324728150648271741920983039071881286282700875195733620008757846403641134162884780097694 128 .z .z) .z) (.n 243566 298678 20999157816014645841735556154622482136142754821872759235560767712722980699699315735360777887046507783557324810948815968529241165079449833449761100684483072403831993486279466264349324464986687849884143083939220963623487635193628761423301047230408387938320452574122456089211010103881862277091196825331238047468011036956904877111252424790429445194763751201108242328537464044992426587575339239344253533428300911659456835210268875055471813043599981206836940159261555039747349937277546161758799064235478198672393779667131295080568748415891948216785215773551465150889373571805015504296705728137835520544999613467975565819108986340126456164890137517078511409666459965710000144663644247103866044409145502143184977219779762218061967994370553500508592261151075228002061372681885128038784896626883707537612617872197269358 128 (.n 178861 243449 17116171809748851001598287119124407474470831252966755370861959409934226871365988790725383850304759656589195222045928419176537344411845851384621657501240535789234166148377488430603778259378849309093972463884213076504682977306785233689581519167305975497642739889208382592132951320141344250610409187114857801166958812240720034509103519728898423600173867331460053959507321115926614664490785401391264612456881213293696047688056735979335522652409166068586994660270509496572625849164314967791320164722738501758085570670972010480453349681927079221790544937076373881277075094511592001862126440025834307919438499266593634313286315987693101878479432681640074889554375734476690953713213289908054332488766796762253463042553111996446374692615579869061717796929082228228594607779115783996393601389885319983639031600447142573 128 .z .z) .z)) (.n 472223 533176 37486011578833533695960987428705984322796568492175574242039494476089653434480071944621391939403286355723243116552353156405059787248545804805037120635710192924046144942415982802212290836192142609625079215223558449515385227907956580092989954550405818979878144671407206833791357929101232185163881080020727621232688549580029076539377741465736285804026547287233062091499916320424524076820588043752668850332180498956809695596630467141194115495252477904242776747367380959986134634692381437622612501466464859876330851745929174542891059801798785147233738468718748795077091972666863579622551213339341005277272927876257335271527268135420229088876426606752649767957791595121672351317479262401847471408195010201221467414821211564742319634020915493947583528051263134118326856051909158494188997114719334197897172303105963167 128 (.n 409328 471089 33120860081751583114124556628368682111866235171233748100281301566718049832716030046484774451830005610825424827012780580209130600705397781706129741071893398661525379267888071894512554515442743577384245239150367633853051817090916215459871955419831759763740141354390239059696755433294254013917255600398124082159079717679725332918337159975686378748567696872174577160419566617255985441918335595107471980832412035948966591165916902445312073085475407137041071827924588589801649162962560447621397200210740259299183426069530410545652162376389415457961016771789406030887554518890742695645270451851387336786441108528549493011053453079719119137969912894575467782425730082917213873945975256092853786183411823034605904805817426191193746121316974201629407444718110742848962611676438208129377732710025860165252152702924111600 128 (.n 352351 409004 28755849212908802074846913871989271868273816673219283194687268616658037974695335723315955651424671988969321650296680424441353248636336349508118808304779807379816376593827867758154870180154846902936182368564375350584963350412972249853583173911787223345435495697202784606150564794585867303452556327410409211706548369479807844740320078591888378293800286895529227608953932911211413144248840769533629040272125885304148266015125815689090790364777940792742812356582444005328111016759155992485001272246512469484477937344573695146459295626979142045089128012873380722010145440411079591410631094741561679971051485175663883774613816716956001082778315426851055402859936068327748142532859660558008007091258003407987095372112343608519729616580354849786233470513434144168875107158650510904083547292392832785540520024180351071 128 .z .z) .z) (.n 533726 589103 41418071835025369693839551941665358997797300056776895987824050545030110423142460582902020389486812323858524231417938299137121524897830559425196301575325459916616562212254053537430080419670471419663057286440230065776411113094152565745479110452412629732144483908038386985466235838440989250873674296462614404706696305789416171595363844544271299972546116469791047875748799428870938419317067590134291288136238373034238862797097540274489542129933439407668745694034771946450557102857464272777022615019029519395684738930207307641461741658576008732278601256469028503478054778126110016959773068246181423160850462093412004908547481147026198084632221502018668898216116360418322315543843605829764988024205378890616045937061476754509651268868617319077189038782679114820552380664297575867581617392016433417548012676815791326 128 .z .z))) (.n 891428 956368 67239376714959225430253008041323061965105761252693796509170923909295428057783394412249800012485455159028384581987677114062272340453819824645794671828334978792319778667598459635409237907399305306743816590550224354722219098422837230481544922660015722118733843638286586617512771976764685271735735624272525412142596190178532248162448060700586231035493125429226971607963792417969200606825524758915170394265741577578539441863434690949124723384978921965659716693705332184144355260119618570766227804523844783172334438760170612553087271307353057841217946229065833328136842704546843546336197507290832748767980485942629707141885585086088558056936017686940339107295165803133329393890804920589112499700584185934559582364729127169362657074123954456588814344465503980869756762457855705889853278698131530178221753580301163044 128 (.n 775733 832948 58562085263850674865842765626557457215186688295809336822056826846755028590723198979572281937396525008874452303708140695688426458923540297422398590085659567503092786122791094306436489484258092124887717509389147321346055312257254857482026138570839669977233569461049177657465491287115804476617841855619050298574882348187333189512267996775013022774610788398829595407438505550449947535462834903831704133997571607077810441009942210419126263537027285785189133422413139914773708018440033048376226728394582706880771664224006198459684376489556582701281547047164420732243863816088626767440485075952296133621202175939443842433929274537311025617241218310178395885639181530841916742122481777311957485717259080779617908277058836424909961030247648276889731821510242160045727721901776833362192068211935030780550980624790050357 128 (.n 716246 774173 54429790623771484875387003208329465247168682219080678269486009888574121835709830420469945756445230502531148881811009033033419799205413061732601093395138132048806025754498313930947787185951020810484663056860090120033914984472823044688294101532941523019278474344615587304831992891406691623907801228186961800782413002617811134394944088422005330948687517767873776901870088701376543521439003285336968652786072945192035250608950099576237879306311936498966365156613156262090222022307788547875426860452692470459538844535927597115343676682299269613188465896476964052089315759214459092405658623937746465017690725583066368061153186413403840429895571796977032350721506151611789874295491010537740865165321202590708714258117256633425991015084440768534125797708463772901631571283788475673222552708661395748482392901995392470 128 (.n 648233 715823 50327376444037023172885612986695363401810593940070621931839429912104064812784778171240839475804370864808357033037860822952594895645293539753419145056119675271932390182223436113112995329586023961972290603077302636012232980791969368321946356829037648955677014457057194110886805783263678228805105682368356728451405086700670356683162950511241046116053144910984404860690411288079698988818919863159861932585445973882730876310201811884396899162615328854472000906280870067756961918019306040698856946991799188596343718323048818088714077581515550835997260829973939593568047637319147668793438921221003936586731066680470713756531071343090491605730498793699195772213868959814834259249380808408611917243311056729801457771893305884296831429108686182956135116409028590664309333982931665730957165538463848958760669889350460457 128 .z .z) .z) (.n 834068 891041 62646430541190872104370236673352515634001051177027456775984677525128054040972724533093582495066342565549791057613660357262343602198395304956609717324313781509575049690323441768596684656384533255047723670505516027697182895544067180936101144841976739950073075604916684136363874526877567874873222166524624200815132606438278186812700815208596936445571558835725916413059875401687507120853699330545605728101849388081606058289423938789444534851750516626261539893916169160190553144721437104392735324625425468934777425297291178894038550378383959104697601201784753225380805247755744974480896803675954994551291717957663856158997880894554333652923360173880647520888988619676926530163887594874296481654674030008787310891166588819690958278115712788136052098930990719632332040341142485819664666105199730535597186726503430676 128 .z .z)) (.n 1075004 1134938 79794099893453261571442483925115915701310745139064947231713041910588717603708386279193588216329377639080492624898748115220764196648265515414933359188644323660722947338106162425072228634033236829725762199078401665790698448254246685032662432664793096685732936070321896448349925634180083592012715915367691940015560214768967009361197088996082336276597652299749479506415488341196248577261114064871451363403890369042472196496907023090276469963634495771696361962258820067572658966511132843579800036471078641454314203202880834839104329834831671456595901938232820071025493705572017261332266422745528899509689068825905200555535812201735541052294324348385796187653435609643745149649332275122512749319295949190983117773248421687711451807193428404900230860113849055812148098256059852098285222457715095411397910377192777532 128 (.n 1017584 1074503 75545095574479106800273932137926962057941443144372629495067790544131847145982733659867305308757660505593939874778979960571638659173292924566831783218218887927230201785256280453629531638912358938495254495905300681540340683530787744345346516822308260581321523829540547484322040159631030248627055378224458735509385114380968689740446909654696242256534585020792639891328320847566939562143035293228973992331253156127504587899865175174587477175384465907871175797994398500738438433133181976648516761379826102590091880321844296873745624817757088195660848701120263131312330154505414785060820678377814744938771503574031670679582604908979605757217197447258582239176225620947163276058371858618580322513686355164053560254461919608510200910242534624106148120968390259956968087014282792682905927611744908988486138706621597424 128 (.n 957773 1016693 71480647217892198171610117327810329132887768188037039144543344319370355085940126929043482662893275704182869952114582643678690444727071261329267569026504644212550476203602475622515576516022734856633310959802863393698712446677854343538333647834612999308624874758363546687580798711717180303142621286401308665790570731154322172515328422858549695741494755089112401202385160030630301998668398822927924054927336175222432881482877416617201218756925879292432726058785938082047075954924898149278811590667212740006907861137189302108808704334165124529006295607952739847110381027752405506407919452125576251942554141895064064814700666915946282130144654809853952395819795453916886989205915049614301190359263210084716807874470116719279440969954730659252626476223928950967624294440958820017701848091033909603005621127420484941 128 .z .z) .z) (.n 1135196 1181593 5403066159693533513636041515215937036779819966502417787250106328014844560000917585403133558796625312732381121067976401330549337321277652420151493431255651771123090370293049180254199976570750985552284027883401904515606369349623432694292303148656897635572891817584189414193466207847995195739443664414498235230518778853393595597516395033942701096249355145108613081837496196778688611938345704171621368119273802804580265782311923670305004004962947040282440828453891930568493573916173331251173868048077909817830281611505370514916411218583835169518110462556 87 .z .z)))) (.n 1 [1, 0, 0, 0, 0, 0, 0, 0] (.n 647804 760631 53477693058657643460160131095848946113486561418196599417891338496572054246286820352200939664471828892421963531025325782792799516074608866592702735696868544296257521315213647664067431494169275048516210583691233906722592634605021630032822024487689839397610850113116258931450446553945179261065811503936267027918564122981138665850023978727057248293400201242002963241021961940277279590572320795412998717251717894540655386547256924657658205177365063608799549571557924270406771269810775443071196464737776693398492243162193364732503087922716916315907205463224117741610912773636448951655190026172534340841731890557814590926359884844390557466931566511309665430518943355317787006747029557941414997990580133202816761516770425851670022256812579501034301257060083715093689376970430514313924445285458091184787577966066000508 128 (.n 270851 375923 26430022948458872317754167748102463839157596463801475062329288373719861687781612834684095856612566811507433957273338039484915911703694717180021156894852096953796490607237894611195099588720792554294709374521987951962932287461870394164342968467259492940789161046014811269635936716712109376769129883618925340639861877585196598628245269111318354294482745451006897130083673826136999595544330189247269084732511866579199030459655861845358322148596806227667355396431968191032114457909554515597104641254858000806958766810189823012921536203981502139540109157756458034314604843302860885934911359130525233618102243683760359676327821874672688917435098383513411127866778947235735732956373199169522455470098754088980127644983139711891336274091675617003406606584903954825713283221697139317278677107842552896983304668170166787 128 (.n 123083 270449 19014461072193622841230129996961798561385923781902535769009209519736895777108289875958898966855953823208477492362356792715139760387579685435370073826308564669320299985957028323783042811334319741822933965815189756441313713934177737985251358636320447224273409630278826913873131785408781001647656264599952343895816380908472572682809556883608795729135826143627157869853169250424441094997767996367728099541136668496532531475935804325515732379133407958185165840259481874574349458092220248868813627754923906195552917018884296904067060443536534447868377971181448659727557536885119410308459714547013774686162304882622169954339832427024456827572018681265513453561869859814124726576866008039299655711703806664449307910670005992304295967222496618031449326656545120773011868362194321744690889337099685976729403211450015947 128 (.n 1409 122576 8617952330318474075908250955800775162079625836354102097696212725876269244882757925293430499799084071769877903802152275248883577811978828763886129613995262403352126931624650935541917080055116380903100132966008404964216110775650178860367313413540460429611918162993228701444970075060206047162827197798187821670322417189967050805811806430650748930118013163686198097072362153483029203937929240223562251322424490696028851230126779687911159029493276413267410199334181504033094442923703907987037083704238196536282119584736890612870429697804913576268038189090216268336192461006707670011821668395179546838281308914759420259107433877673837291591201953740414750204384899942868714402857092856196931649044734030198189007189452406600098826292755999775163516920518416401463541366049014652527654736726228175985734371512419713 128 .z .z) .z) (.n 503543 647513 45524704375286585094023144499537683724872019623626002237309466551880355670626322024986962930162090060875268289053618219180048732800924451280547736272628833744940038683824340247275699759458069721452819765260898573355662470523622352755358490841161112541239224873807422745088699332396848506795520116258854852303423870274297409433648025179546769102352950388220780513264321031795334751171154492267931562664310346352603367597178999016114570679633812182577022779412072451639477997768667636021615143368795493502657306216439049082133679563150707937396435449583271503488294828710919951430337439602493832030814321643091032543349235022368739519949115859431261557648069963992410653091911638317172056550158109957869892381824559116211682353914274588440243388514911002368365253903277794831063260122287576120539588416021966583 128 (.n 376781 502718 35344600597540076103012649070286100812737276024164626273756095574681613483327703932481235862416362683329338720197527180227173544079926484926637074740230025122706116747122145395833528142620769190796473203558287834411899828977628947156094098652618090983931600927596390567389197364277982759323720844703001172514683258745800534304736765635363101626045478831970756281327592037179052483264438720974949879009458731038214430784717511917330790393892906923927894801814086700019159244537032562542650118070908272342900537551829170294031055139350517406907970515177400857577929066991449634223361837220278396989881234361532768535242967553140181154606742113058702726231988439494764975371471559572234589402284990631711475392293773185443929345379758303332834956848883128279562731641886799285702667442806943653523013726378508237 128 .z .z) .z)) (.n 1020671 1160228 81572164235880981399755243010080823795466503703993665310542283001204237034164654254602628608162433991704179795669483354948639757902468275267966639879649809681069086988808350289902517551426393494737308166346562677165275599896784990543391615079133261968456289430040157896066627724928128381919162961962566854482758124369586742145893079510947549816670453663351651479914622768670728651558683380739261058165327407729042895210926855892668788069137560155326255350703815866520523423144676134564600305036802087245754517902474879280593978662882303545288226304285502901943721093493837284154567739208866520925341912044050487503890733515094072314284357980319994034069887639674033055037364693499519131296375931703871759735153545407292462434403889007830209435499542847399933676158480065482229411970730657812712462923307389695 128 (.n 909731 1020251 71730799586945188937118022106323514754712216355642679558964397419687667559942560046473639517589151134995918527290912652715511116690544794612971806873177525933576642550061502598037126826083569334894370619904402386381673523464127097399561159502850741333340733647275087844251042854243257464935598258020807032447286130873362425174171264340268698007214647546779855960116765473669482963876632269502603118578411492037118962143488688865837276927212383850117224413568913345411528183439804337169616856775633393173410823963904735981008543970790125767296638034720900324621111226128518150392090365121533036554681226589765749193913781830028944606958104285238563023452465224851271055458365400368182178149570704888596898795540918258505998785079780987307791706724096053132018227991625601369501652177488318069079913267853124003 128 (.n 761204 909008 63909636611467776918081100860933224400245583374844096636455459034396331464308467108382247458056876343576981644500478902505883668289109892720315143670406715642630733516585796268049773382466244469214221470748555237957252988400816824392946302515673662042822431791203051741347844558585711841738719203753092775364507754254493270924742735400537195427488441081525865392676757238807554992644723074467814363847091257734717070925134537230886235783283013624127822874666508827022247471657412350508013586279369216956641569894369481154816481517263205756478161488128943302221772233003112775943369455665271451156150674777158865787127652334928856525816777661888615222240546299782158378387005911014813324381691647805953535088329747824725639458639964053220949857869646231153827459167604426471524801044068574675999382023036444020 128 .z .z) .z) (.n 1161191 1181156 8548036635410384016799162136173846854031368262517135806875895522558808149086812135 13 .z .z))) .z .z) .z) (.n 7 [1, 1, 1, 0, 0, 0, 0, 0] (.n 66026 1179416 18133994764478601906490265889015496030934673973288989195065156163501907949390088485257064210841670169779596529121812957211141214721993066353955918478896129746118419445212093559119980985367852374910381054527008629152930471729196051187052410107503835232728652802228714 42 .z .z) (.n 6 [0, 1, 1, 0, 0, 0, 0, 0] (.n 704063 1178176 1561182049789508445827664292077990250539303074634757743407206011377592876295166210952395185866833041990396263858796913713186004457195752809509976684550841492557246764335593144072697995966474233911848656192730923455897944761897623281738102420699754358308741580966451255704824432281910573580190191426609230501858004178379668286408579620556998035275789350231145366247463793287879010679305111975474427995038407526319423343883876505051952354313698943282618338993455448461219470028488255 76 (.n 4286 697403 49032321227291261813363353008162414763025440262500111244979096072950373907010045306165050012664565989870930461093747766361048072642648662854427602602395997634783839764865484327430148673747103530106619163653304253982750559778572592765194025662506047383524945898043721584156311545961211325595674499374313982720773351168393769719701532151929538536021082406500782828796532822725668177744664834162663810534505170252891884030173170024688731315232984911211075323491426486868052837131339484702239446358693944965871812558127068711631362794248567693666000601654062303841663292530204276248556303104429432116046470168425981711610228058866094764147267425733478383782218887191983240082067817723770428310763820080082059161859044519221941116254462092510754052247309504729361848930423122082650646944977312251580353704468943038 128 .z .z) .z) .z .z) .z)) (.n 12 [0, 0, 1, 1, 0, 0, 0, 0] (.n 795251 1178759 3275656152864661027533299323285784356625594016604429478460750839932854939650142643417830044625182633216120218189279218155568624233786360308883572880235784333322099757153567686473424176349061177874753704138881643120283371457050594866033845965686624486394594994381173412259621254927115715120420159288913484230800247235298658648585622486208162822923509010365517764386929450564852402460721005161638532427819305200532435752769199962921537656374773197535930915314610822336777018795836371116659 77 (.n 2153 790643 55587746429932387601270342642335370564995648112167483776524607656492874286542732081327823732725540670741506340416555325209303971568763560074017634848130801118123878371061517109549623977754638664841791091057175513892964489933688250133546191496883199150880773166713453774078924156898371432597967839975763915885914252867840756093311222681887998879912325514331721990639496665721603188765724086902868520047347284952252053362455603228301103889396454855624345658506701409547962108191953741674073110452194858071860856628522099503493573295907634990284974211332419692462279220717319790409044635520330986283897306846216178967791826664417557587464667409018825719724171031172315797978894702341341994444923313232251101818586282524885095302677677312121488936032821977764213577421061339779423873060262252407370633928230570089 128 .z .z) .z) (.n 10 [0, 1, 0, 1, 0, 0, 0, 0] (.n 337484 740474 52060514019055413364685565394452179709547774148781638618288174677129456256839707868663184758492708849842053291214481773788434302379937840950357680902327858831475037666605797844328558411690862207835520219466753752936280696918692965384675701111239410261655055505784814455465679426612874911055578735792076398661263556458046834636043061934238048220651479831256573204684883665772826715944576355048854699830713046664767011664185850087052124774286755048795248955706871041823980018009268044064489941820239982466279391720319258632830851604131669374992146379406061172716407102999364076302325514526341033194113365828296603156261764894445682436228407714392313266175142042976978520782410255973893763366676261445572075453369417918946620779010805140092799967546596331730273772343907580066997551059372138973758287607134234188 128 (.n 12689 335459 23585119857322209850828047373753406834653239302613068580091975767953696435090667771216062217963259800687803315720664573785453990161944162166120486983113489536643434969650684474422641654146260465251007334436330406044105655537413216354124078999557212203294115438410397521881633310553100992499974203708759481736285683210337077736605745291094373010940941759443151436280563530423570990045497661073574643107672897046468106928781538376249161177205736562526539472345817415800552407208535514553557819100319859378171732808613168170674443626614084674885251933723410415296450378349766008971782742446170574995991466089841694377822431627758199038363891423581737118144049735141704656849656766553590172231250003690930016806445481938153094727478242008547697656397683367588980892910313374566200846208340495145629806055619834257 128 .z .z) (.n 741023 1180181 30644256059529238707836557375630997440320694193417202640752133717028031296678614133795222040003334973471133752250551100602080312431438109624591259462772869457299384473661094214764530333156305268241322057792691268318106949753355845175292785532654016841684254051550522263156371939337950415698983690232294399634134317015107777388367410748534101989231816048766689826881899293882761689656172302659212166008536955380914287509802832511796383647115710185158588639181005639730251879133975913551808782552751502725802311611380863502317844984205271896685591508635230896693812723968554852337414389951160003236973710515905423993761039163329013391831628072079295578467382127870733145062922064187039 108 .z .z)) (.n 9 [1, 0, 0, 1, 0, 0, 0, 0] (.n 1058693 1178543 4067004348733239485714039460670036922151559937329892686082712304670666139525 12 (.n 1373 1045124 73479545623133354048421276980967074011943449717736870724224603488306772697986103234090650768658829689352631416011332800634064060974296244834521256318874232462830064856762199006221560131519522661586526682890075448491774856841613540690653436518723234035713183399140046305087777684633617643258424417263752729099099110793251085082891305694764899500326338391228542303833536772182302502850604634585519569640893989153788919243966255524371548796105996404461271047444494995359611653514117650948588185258406897695786566279710306260144450423729125758632011857273396191613644475052948669332690073088372955264341783493083690480610080121356032947707678044246933376928622359188712687513342144236775271534888807861627204061922093392261074748081580679934096608856932911694152087389527946988980433087960970961901042971998946653 128 .z .z) .z) .z .z) .z) (.n 15 [1, 1, 1, 1, 0, 0, 0, 0] (.n 194786 1061969 9794938489791496189049058 4 .z .z) (.n 14 [0, 1, 1, 1, 0, 0, 0, 0] (.n 68006 1093766 251942976269624593785020200094390541289512210516994639383844489660417533849045557866745160248980175145931705002032145348192614248580082023398881880171063813386983608224166 27 .z .z) .z .z) .z))) (.n 24 [0, 0, 0, 1, 1, 0, 0, 0] (.n 590789 1181018 2046942366012891017794358622186392598514115304946558650666129247479108912775877682425192568247108013901049476344503859544243254853498154092359661259673368581086025296571983123529942332502223975699725935563420390184726732941241816860760071049853971214319574154031448024844517730738632170077028758974118762168234593469853225404933050314739325906612970046494351290709688664976304167378792702456427947370844154799659257618480118609004253519140651561738373945360190654338868637218187975853805575525437243567646503631414720439391085482498664114097674307404295191721825013056344562930642686973991506165407995637587416423298863154558430323380150161714913587764299558764066522606676953863614610784418618682497545597354427097293528472043287403814161130955759093276852414643462022013453253 123 (.n 491 581524 40885215006280788591939985272084595464055772473306301080762747300548256594461859342840667962380284099731184403498042578402654113880053364919958634160943551891043086812330725684552112898888158594981977654926716686602089632068784979727663417446134646609220144477587151256028529499414804522055859516152239103989422188863576277698956107938479245108522652904780457363973467460775669189621495467034563033209221878423524181153473508932472182951001122850277748306468506575525729527294769918052566382697814663166980707893893432908730688092713052538776045583123194903588634602468672210832302157790220926634277599932168972410920484519916014683297303467801483826854476442457462340964489987948185554734208220481142324492537195982992131547116695653360088104447531358543136264005246635365605364156682471398151295524776444395 128 .z .z) .z) (.n 20 [0, 0, 1, 0, 1, 0, 0, 0] (.n 749956 1181266 459514831869143406270332635889790215708493888647980886721541840010270213230875488827647963232197120393512158996573431956704167661848400923260048657440955012168033826093711114781076464894170309564552035843675502309548496259571698666763822073698864394977430945093384447508167730609704001340319625645037741231148474884586460490994370652613625100191876975414357805212707442734089266613206019138215550981260182684150082158168972791798471898022408211485690381735412714725072773367995242344570421033952367691402461717048252117089834529309407371334582369184819624709781032120085504826761187914116 93 (.n 3628 748463 52622197326390851864874380059576024715913507794061561421720238996266138376090337678931029280715593222118426045160761024276333446874189627023470040817225336070209319898642285978922627713073577681872550903816732493936311088970657575251895150387770708981746330142201815342785473724954466231408334888982129622134670369340479756179209849442996463038307196572291601168425217383068913835057490352762910668487997230551889636829749365699916486339933402569374018766644883959828310157469740112773150420820172741973039946973430689776709981120775535513937296226018138838501729043941589753507717039083703922940122887645475945445961302298269513172155155848193680682889930253489261300034859109824086648968759367478571037999697209360885287235203541128645281263081307090409065084939975370310025041246318936661195409721772740140 128 .z .z) .z) (.n 19 [1, 1, 0, 0, 1, 0, 0, 0] (.n 6368 1176548 753113733069123557985846637442079604365146738741846891376908164748753084410767415804527685373506800276551313429045989164199055389010621755173877325571705270424691994007252882704378245923262293649676782108522283357186238157279256282695862907026144088742731509533546465293553101396449850912771701053019418097819218335640606435068987470723713663048675916957873467659666817948893700018450971205028113050648785866181731233423323609048187063553875558821811301519433204579965689787869970107527551619674056427782865299872717217023195854009812236277121364631330539895365742489930580674431212567344147580837688130498788690305887722843182475471423631358919973088 103 .z .z) (.n 18 [0, 1, 0, 0, 1, 0, 0, 0] (.n 446323 825823 58061147737456731061663361447935627244972910475986072930876215360727126644207321262602674210332329401338839696794218428577182582190768598869110842882294311787967933545219099924093485504913536537792195102340378797193750942877003256327421238170615055685174876280910373912284703847090220078394139206142011548560364667986972270835349298733656391204207273881764850036900610399260689982216858525083748051918416390390349314087249793494822208254329128697784225386027329627924928615987011402229693949814239052312077027656300383365386259361707141008096516330806756402302515857474059534761671618565577259031118794757975706654320126423761746001253646471840606422549653422149638695995321388510150019040575702380236790025704079357318205804178706200907552521536617050703052120585786362620169894997092066561694627628556144499 128 (.n 2803 445463 31319172326693269848227178005581938027766078988704314850607462057952125899959325492128684885998818461884250460275141906284181979375202062534104964193725584332618092250027196215904506063486834586696809785058004395913664989072379857564307294159153801769407181242171117451263827747341580106141258940028039768836106002421102774851108713009926091951754045991414446029747155241139928291493364969531485843538387592240635653598167092557369258789171170399318816539961719388225639140813114214508563810853716158161008849572071655809118355843028195651799922608253790789710678632820878778971573448111061232721018306847534787150079921121983137769774032414094857727839863971769867285882682949460650474332098205510285581820754853957261052410923991725340862815274962302525698883805244450091170516395931121978510692908577852147 128 .z .z) (.n 830608 1175458 6939812894050916238649344132113540953589412147746175472501934892094315106975969438541167737752341596650843663148952722179209706707199662564946817072198034898608603722497640563532406042038322543046567399905476424867037687874337273954521010954291391386655919548221782230353718122391476790288128193105301689894748405210934998990971981832877831443008842710150317025969264582422528547116933778809526551246349221776510733951680097328081762695954639766738760207529623021967048879995101389042488573240451912415605098506699190563539733927580653180209773856819356587030562711357138960730145881712506612482001317584635811495504641557989721316513057059345226986364640618238310132880 106 .z .z)) .z .z) .z) (.n 22 [0, 1, 1, 0, 1, 0, 0, 0] (.n 18404 1178626 355107279341894565469404978386002970875187418821609566085607861933317860425688011374740858371149641838311620230650113939273799506689868789371534484085528592821383761675384515077007025998277799117314199115972082778559082288297708172446804033600206463074499100781070831335633901342969821125181220268820697549044385630190127341939723989732553099575563076564541718004914537652643454462606004530970443172721848180459006602808592271917750275856823682436189653372892977580004 74 .z .z) (.n 21 [1, 0, 1, 0, 1, 0, 0, 0] (.n 145166 1138268 709938196362280328805314231794744235092236280769119185243118706626446858306559744622445756361372640339839593523928266249721178156420105019888830429976969082547299476314066810093398173107701737499577854650851661086333338675258558321759921056848026220836555622275706890353167149110656844720150558478 47 .z .z) .z .z) .z)) (.n 28 [0, 0, 1, 1, 1, 0, 0, 0] (.n 206243 1065386 71114117473952341319516808124253654434954548605644803492638378612240602224134554972400663103503803811 16 .z .z) (.n 27 [1, 1, 0, 1, 1, 0, 0, 0] (.n 186416 1180739 165284698764055840079377566870489985707297722729748196942976952204210825398477843826119092071431993146136624 17 .z .z) (.n 26 [0, 1, 0, 1, 1, 0, 0, 0] (.n 25276 1178428 948958760162581324659932608861485967107986057090248525863649491917306316175400778542284960344184037938608962116662458917037307286360034876354295431310454970005772858347592960389697898255060784713894118588179564305642920866754685007328848334739924216712709005268989439751205800499862234551891815271352317821172426242469824041267214209947366587795495863096825156262753594199867031168392291196736088053469780066470748860 66 .z .z) .z .z) .z) (.n 30 [0, 1, 1, 1, 1, 0, 0, 0] (.n 78571 1083518 3739084845283901191949891544488023216086850825059413188974694028735401767659 12 .z .z) (.n 29 [1, 0, 1, 1, 1, 0, 0, 0] (.n 157541 1053194 4631996532101637989 3 .z .z) .z .z) .z))))

set_option maxRecDepth 100000 in
private def g1 : GrpP :=
  (.n 48 [0, 0, 0, 0, 1, 1, 0, 0] (.n 591176 1134554 79767101964827028385396228282637742999486701118854722008485520760855366221959327485968518874177957404763142631771904555591236497104919503340736111512681128009402521118916300017656330285203225208324619195258216921074312334233316606065645943555348463614763892453438372140746501764885134070792080913733627536307470226819075891263022214540039010210826265644249912009377031259518141173994497617765561375486510546084172820593793307458859221296811728587955899577050904664470464697193336057422884526958219997575904953251690972660363444086081572511297206832266326831337802658505551627753814549054212762611327226380510615692459783003744201868691377090609620811645339391536798032547851909707871380427133980055667977562499532911050239183160337494252046453671522345732644783506082021867193393424362136649361153099186111816 128 (.n 8429 588053 41344249200899277960094987704293109678496765305100314865886106656850178900986444709083285571554883315021497173133586841392749494295210055132904464750468866190702045319477755017959046214838319342642355376928753730348126248214506539812909015670952151910332132517476265256553800567046257660833435330219026535268888957767847266215806164884534880563025667193013074548782333315730003351013628801399970582663965661926351149565139696579588703095825659992230845430264836350621493899300229027278283497275806492243409825181476917411967947111054070808471794931139269214376261389078771705723488467420090777544437424794384653498342374470147005140844361694123765196056048902776297902699283848669359439362143307192767375447630911290096780273905480093977323194323918044888890689335067174875317215953997659049618533893562966253 128 .z .z) (.n 1135919 1180106 17910596152848134717046596335742755057803020745942241832924280302660321659015122656515375 14 .z .z)) (.n 40 [0, 0, 0, 1, 0, 1, 0, 0] (.n 1154546 1168886 47415671739108267636579258233655500274 6 (.n 27413 1127539 79273898089028396088531840647561381094832247227006184338036418015414238004312732723841510647215116805471602254748193554611127715405300682589475160678413544499779457532734577939854635626260058099673002696384795567440827750341396308630188214338610785065831357642471574031568804641770529393530118364042252530791400198664754563141053695354598411028865790656120819256417881716776930218280650377330949325862052095137031382758791033805328504770393950851180741006004972063987723982796191105343221766138269674050845841697538212816559988036482162773452409563918293587877279481806846916746148632822699326454726602024832208007243881790531806955818864037793488126065857736626493407158760493725842997229363305947657039160130480792569617371432257739023953084117652834179708546736019050347045581639357910457949766380758788885 128 .z .z) .z) (.n 36 [0, 0, 1, 0, 0, 1, 0, 0] (.n 667286 1176146 752856414168633477338207530377152510294364015843460121172268495091130351207280067469613230164652718903833821447994321753408526252115038006555499947452712263111585823291036605145160498891386772996292150673654938224447388496705259708240818456846784334033321407735745323903190875246808992376370106444223811669895235905653681321628120493201451890365906106450042008433169268944382921419108713876277373102750295794796762862570623334528513299361770106150237657799615255701634875883893408049041692581085871760067829329678919588025799964394633782104583792636632421854063363303092700520393428237792127461317158218980594185229601868099826753506846646328892206742 103 (.n 7118 662144 46553366335222765558243807365178081582159636955156591121662649413963531512087953130595831850394338004667146014990948051166892811416814325450582987778055855903896333695385872532847931165253559727604498583859537061124845276803688334548172098169094459718023971255725464545993760172356092377924496601385007200304859447464059738832637741676067351665928090308581279599529885916399677277407368022268737021811428186304706954286785671073650192660057521316041624483142069092173620647881537257118295873478780854494800798648862743624648800117598275912595532527535477161935755879289232637998499718843458241888095294480843833874314702938017904764732730769982977980612745750993002091094295255793972219731989908314621532133478267148283260453235345134909964010030424337680582863234654199469665604915854144922933190488670346190 128 .z .z) .z) (.n 34 [0, 1, 0, 0, 0, 1, 0, 0] (.n 501089 893534 62821705809592643612656525317271383171090335554243191616826796944562060302137731369192242587811292575208946406197008092664527006833011491998378331543783612911099367612316810538962848268603314309645033699048172824561469075276939535765117728872666079077894217074966118351711785403025771712206859238745970326789228616848736680784983852253115085771090562432655771715465036808388717646588072121316867153743205239946390334013897794350257346051146595262551314887724773296540297442960088371525157049231159474987209129543087883112156062963408921267393639024250278835923262129083840524429269440872431464641439832738247510625090748874689904765208010287008005510971756877309966994532256271173917705535982211814844273688703715209665184722626254247428562479765360496980369642111946300284861010924935293573280861563763795297 128 (.n 8549 498761 35066395712679443587578549323784232159682919924514815372347021328313682686364772382921195698705474155010419110841926438879330565087331885217331606573302551893102389158458279064423055626165250270425176855846584142260308357305739845809288453264272313370219837217111623864124766043462229428697428984965873860421504439709744483961140943105241627927797892784552326769145628745184847015765826708943561824084533744856891180244442284171096045044580530162065511878935807323886388598260370669128883764501673842868622392350997747970174608231587367868421122300720753079036819211418595566801145750975258431101030707699723772406989395039932556097505759598871581916108883924100170584650862998891657781585261441104627948479506769964363567798374998281926679186040518342333165993839083772667249054324415810309239854040935833957 128 .z .z) (.n 894323 1179679 14417732113724040954011849197880150182625008391898247741300428409326980268142693911855239502745039211433483489659687142207370013738208335612165547370155546728927914602779542544772205785088992028102107589838757479241226848194923406920274333821909204441232452610975996079052181492994596135451862147826626024278074713061998732831324338899688021249817793156561070699918056019111731320828973470098667516160181363516971118224877679903084193412542862714524504487307770549588193432960830598582883822794024307 79 .z .z)) (.n 33 [1, 0, 0, 0, 0, 1, 0, 0] (.n 915773 1181348 48547296453336319537108529570322563103632056420608290730431097884878461912916931536854654918261559976053688344212371373795848531761357010081360750632558736621529848756062791058773313637410559921558587910500719130941 34 (.n 158 911324 64072467481365833254618784405957978726675282907669980989950443310107033311266541800232347369732676515172047441215583066684221352385313872792823067014911221795491985203494177390663570338433768868786146783851638848768184767213885871389919478708693762379810192759382276470380968884861392133167524321002479186119708668396033189357106729996334734891612290961512404109923821931835182822500463228761472979015823515610691010949110449194669989327938972074997372785063192005324288044784061795847950025549959287338760060480415977381017879822000047474410848020253723749610385367898021672413751325004651525528961532531723431655245141975399688549783476036489484720635593767632664249421461589453881090683328738868292732349807521069749982787409966878427789683679563536394212848178919969137652276414424310811467621340737962142 128 .z .z) .z) .z .z) .z) (.n 39 [1, 1, 1, 0, 0, 1, 0, 0] (.n 180893 1101008 93663444517069914004249675871663615385977501 7 .z .z) (.n 38 [0, 1, 1, 0, 0, 1, 0, 0] (.n 14594 1060564 12629759446111421657419193632904752336773908159934957039166712412515227317127257772697950331290870817726260679208240737992726826045651721832642818 23 .z .z) .z .z) .z)) (.n 44 [0, 0, 1, 1, 0, 1, 0, 0] (.n 22043 1180466 23131871377412888012374822819509028482885521584669483350301035255622303732203654984531133258558246062457612963596747603623200269350239724383968041333688190589317060204102183931869457643312584928074319297271323 33 .z .z) (.n 42 [0, 1, 0, 1, 0, 1, 0, 0] (.n 3128 1142633 444486509726958221950786337412087736544358962849880825634956737102405442611263306257943413662863980850181335660702980627976750667317019482039682326875639262416799257656010672265545642862140739554241757653749646699654307357696839935044887165018058950443105871097719855493309793145427805685503728749105499354827475996349915446762532689438201444008578987551510069733541972854080427202726700125277412355493339414517133793060204399495349222110614731452871030149278307789443486134132880235777764686553985177295664186294078774187583062273469752992078616705993508780673555323892787581233873816632 93 .z .z) (.n 41 [1, 0, 0, 1, 0, 1, 0, 0] (.n 75689 1140764 551065916031055605341318386994630085429033064408832574945364793189108680312033049137112438823840310149605244465595824216947901347675492229819821196486855443774293493958943254441 28 .z .z) .z .z) .z) (.n 47 [1, 1, 1, 1, 0, 1, 0, 0] (.n 358736 358736 358736 1 .z .z) (.n 46 [0, 1, 1, 1, 0, 1, 0, 0] (.n 96989 1076209 20816917798387521828767465044701 5 .z .z) .z .z) .z))) (.n 56 [0, 0, 0, 1, 1, 1, 0, 0] (.n 33823 1154828 8577314130536479939925547788065138038385074328233780354256604994976892670405749852978246648580947091059450069438987899081116724856391404803432513486867571415575223224601441498683221368225383090813811720020543479045745690712367003217061141688353780609062579480056972859087792397142976577237261954297774949685251066908771460303486809237132640806496878508273432859242646798208226226010364426771979815065656710058982703279865386981899928607 69 .z .z) (.n 52 [0, 0, 1, 0, 1, 1, 0, 0] (.n 73951 1080088 118633423876610295235380947972825700216355490097452532189944687270189070482036938537417535409776963755721075315220214859771164050149348471999308555133385042737307871 26 .z .z) (.n 51 [1, 1, 0, 0, 1, 1, 0, 0] (.n 96821 1036694 69198937330097675127488458106952131858536881484317612718272647513073286310513229979390631771757443637 16 .z .z) (.n 50 [0, 1, 0, 0, 1, 1, 0, 0] (.n 24913 1127443 5088965623635626179622104099389570367353446429609453996121160569987830340725289073324636453790349205636081854910747457184696343004383970212854506241586443618613334969588331214636339393093158864635448786201558095232358366655775698738358101574129543527458007779986075158509069214399382550490559258596814574216033150521000170125961087032388695717118857078353158280224392110417 59 .z .z) .z .z) .z) (.n 54 [0, 1, 1, 0, 1, 1, 0, 0] (.n 120506 1161989 911740783932457845197205839673255269204869749232858562205701818 10 .z .z) (.n 53 [1, 0, 1, 0, 1, 1, 0, 0] (.n 46133 935318 18091686039407394085341461787701 5 .z .z) .z .z) .z)) (.n 60 [0, 0, 1, 1, 1, 1, 0, 0] (.n 224723 890569 3916764826621406675 3 .z .z) (.n 59 [1, 1, 0, 1, 1, 1, 0, 0] (.n 19403 1101968 44701151680751619741740138223439465419 6 .z .z) (.n 58 [0, 1, 0, 1, 1, 1, 0, 0] (.n 14551 1062004 148663681813075411827980692583879572202279257423951547235085385261115589230725041919681288223514304180140247 17 .z .z) .z .z) .z) (.n 62 [0, 1, 1, 1, 1, 1, 0, 0] (.n 511976 779359 3427658347550593000 3 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g2 : GrpP :=
  (.n 80 [0, 0, 0, 0, 1, 0, 1, 0] (.n 493046 969071 68132486421149281108284750575572409253880796123639561463988924861934669524478930600087691931524546312078338879745269369137107376747723684679651723791962079946837544333178600296678009047368986441258021978393114973161648687007912981285247207367035972377394853622139022516106745245128507519038273320373419575685887730997679315080008674487976630786986861920187084288665634689861019952656949349969039098517319690558681795255604165462950430166635581306436099216031834472012394856521195596800402191814761853201296757806083924948960436152529569033567371556097387128135650150697904164584721085372551437569454227592248166703277999036511946152793959429105210333442714096641191944397476272146127809016943534299435381686353311163251898278099111520042137382938071380451127660395901885343582767052090067699611888333940557302 128 (.n 7649 493013 34662271008091181778362040000893254501869804854990866816507234064112680244300327835086550017489172453035990686639646168579844065625637267678259017448119112709033219183782809356069492862245563565131703391838502077862683345479238137747062229663953626408444911031901516356855005817210364763907250151662914496604111997120559302144399240143669504240628719053965528671052826198789644651311249231967602807993142174715432065931870214066359359892472101132003644795055562157435545726342238911909257268855066545721840807046935081251395125317803419580184560138131812276602270722463417275172196697988341276174998175558883219557628102720618012976294166509048226858253811615024843059990036856811782509780952262513713891282190818297019480565111131768460615362690856921496656178953742363595174578044622434259694624831992503777 128 .z .z) (.n 977783 1180073 49128502474214927560698061602989530001868023198328661876046013582180567441765380920486736086960996820660340247995534778029881809278656449939289898147395309459336756129432557389827526685584256829343049962463973267089083116448065514744997207393751207092290560730714420186230460062414531469752365032167333813587838056236580103686808160213907614857055231239619933028459098998732326810436657671031 62 .z .z)) (.n 72 [0, 0, 0, 1, 0, 0, 1, 0] (.n 1053329 1151779 1895258481245208481614627842640357972354112236021121253854096674263697 11 (.n 1948 1051928 73957914458647505622645340879910595244560019212572413002059584794598197790621478032585736733372870820725752341472286049114131207251054131024319464903186606952036172445712895514009514269663200320387201636132053796436675453308512834595385269733615766933775242721055295599879325889871084249885169919594806641645265818472532930904465026189823942858437964552208270601214655536621399881994863859922965058984471375585379996889072300701182074525268447015808857110649486743852185407893235253192440462307826162925197625010783579379968402697272344689342349820677356611862979291477413855640099986236759182539417221217705226376643769499312160617891585315067950656290657487679718966709001318237627704640493573906289674177931308746766385137221103646791711105096145945395691337997627621937442719498411384129951860900247898012 128 .z .z) .z) (.n 68 [0, 0, 1, 0, 0, 0, 1, 0] (.n 427543 918233 64558218494133302634620164111763956652712175132182044066050810595984544082658224985859863527553352255553252486460264760673418078163290103116979284325073561062158032731048246552525009849688040975348832856048851536040642296757167833904824666392081199265053115691443530439255092449081640450296012340821818511901380147459648901482520528183232996674844605121409874943355664439090235138612857847652713991748630753768737406199258913132849631750847452941578467476389542906689634085031866830915059126810461153331736702304582785729600134541840155573064384403537284498362165873459248548917979194147422086764649264888615063410041308886385243770287804089488905377590529312420857206020500039335205386924505622174417581482616783434155769917395779825131897446140391880332346219852338071173813567331329538699756686551904847383 128 (.n 2369 417011 29318797199054139785773541280327865595578057171561840251274328807522191690767897985735552543545246818822279311128175056079564407135613059443740074412668410915127233072690517648261798396323511884931693312284792126677461927102892811325134617072825807578564718615153611952685845000605894466014431627091086620679509306207157711734364451508843647216935429395254241480203806189308660350915625220706558651148165911953598235842303630939341559838088453083386625798906715987376639898480534393108886122400969928423383057812151691123797649499395539750809180179203001728429843622598821805731650117878063804715912304733581442747217386751015858184863015382780251502557368556877102170538914054548058733175527583521519247537403920891749518877725910251675846234826398541464232466078426019419591613284569781039680863285719075137 128 .z .z) (.n 923843 1178981 1991044666049840861250372205253411110330456074222885966798997219118925863765432214382351387100910442467619450419339221314119816176533498602780810631399449249245591885656907499066043544227283501652611393155694556887644012231840270021943883276869968602466436937645443836104457179218571348887220340186562278584318424708593112223871538461080334127978525924213228196689727527389841818470449149175548602371324576009283645733738691 67 .z .z)) (.n 66 [0, 1, 0, 0, 0, 0, 1, 0] (.n 454073 842168 59210315859539740191012970982574224343813902890886848759208503956186231013563504170261298609793824274547789760990913459489185618060335956152040262166152186696562704364699616230957736437651164217101518849041965759861612286994561729092922710047069978553164897625811401364384258616430871023785310013684278097418586491938849918713224857170756912981999045768554266914956694744733072418476190680362333543207469155377664298464108963001806630983495997151693076251493062765367137110945591276110717364856387216462647235824266084160744339044028356031251748367538204036450867587958375364431966532403676157268342123728955228359821385923699919272398633845475003885067417371920707591217193531902228111123224954921801465434876896360132706586606359402061803503734265344118894609267317727806311867225821254719002895004289396153 128 (.n 6074 447614 31470402830056897611757747546260691503292372113372754028394593061993529766249180740440757590448741007427562160253859936387131904534041159529442846370196010588128285985985589735450750786146415796200133856248199825145657813754920366074827539779780696600503588316923163036772616447394285088175555432482989355696658096474351891443078744999762390863453050261979969809748705635357953540594057509909770422056451306704586722369265345209578034467927892747355592309384826590719607297746547318526371935088103395648334495255078407278110489379126679660087448980654426016354437712629221324969357772287018325904083108182265119829388175244063352315539763866904200047210802676346266437960267503814010479228566967610712370323632499832793450507752589327478569075825986053854584304937021100976083985864625970166000070936588457914 128 .z .z) (.n 847838 1180178 14612282783594136212922485038676650135523632835421755012690172296338074292721271533528396069368744616491632595444047223720990150745373515181464105662172848500354943224282701362486147478357327415506097173138323011886852530575797816741332435282085893989844478358390200484366374287640950381747076897124058862429598773360866924664017442323493244523829637981185890635573624377938441832073715202892812188589789433414609233536803557741632309445842686733366207121674999167012368394476791769162139794167060296586123100172730460632309231400405798051923318352358012655002789245470378318501266055213473167964743239191341020270024692977484842802922086848757463520096990060511519488214888414 107 .z .z)) (.n 65 [1, 0, 0, 0, 0, 0, 1, 0] (.n 1100168 1178258 3190353325082674244400604365851347978988677293925655944177200601633362340512892778151804281312102483920418793581586959340578664401288 21 (.n 8108 1093376 76871999784517811970099769561732347644840595730992341106877010804889136631133027973286062265755339289637402056006315014491460687826924423407302698156876369658086412695423451479287581522186208488340175400797564076157234369713539607779698430277410734736609277536693884742091524592859504329771695464153342222883300796339174397951493395896975157200691581743015841456533964317834940896641366549657043461170484130534917046320296533451693874349105105267914476223089610588302633659316214366159115269897152947630681292504341826842912029999910808555502098607053565707769652690917673409920512056550397070202800420984505394183176536710206265306261833205744137320443541602052202697352727038615582972751590527812806966107420081132926794296283873373781414371881097008043111905245605667404679851368200453247804062265738534828 128 .z .z) .z) .z .z) .z) (.n 71 [1, 1, 1, 0, 0, 0, 1, 0] (.n 18896 1138421 8238762933163852311777984376178768776031623387559338744550998998097287236101884368 13 .z .z) (.n 70 [0, 1, 1, 0, 0, 0, 1, 0] (.n 32449 1174091 18052120698874853610241961170143550426057264039484343507279503318050120926152818898337852892405868997866321353111938769387436734553883183979139140317579929507830536403265793930402772628293056940935302168089403756860207228119127540157336278305318593843937883384217281 42 .z .z) .z .z) .z)) (.n 76 [0, 0, 1, 1, 0, 0, 1, 0] (.n 28673 1084013 195921231201911381032162631490174683000675116706346714354702874463075209629459960007525518480948145992535613888556396705663464995359503015563116352029196013163089070687548201712630597166044720011299333207416965886068835229921281 36 .z .z) (.n 74 [0, 1, 0, 1, 0, 0, 1, 0] (.n 29531 1173836 217735549577454697874662617344624673116454759703240127961295511244097999271501634337036506259706253384829459961746953216894448489851566429684377497317147809301108887114807990233691331625600321159710006657170509884840821251543918091591822207428071857347597138380355671497039222596131542824614736456113109001715662741377923942090692419203078569855514017978955556588149067682096015247809363955333337822164207779108698515486560394970746952967584478844958292146043589285008717833256959731848422366880609130589700532942990215582454923756920943305603199074364434761932927493498872954647387 92 .z .z) (.n 73 [1, 0, 0, 1, 0, 0, 1, 0] (.n 23879 1161818 13835545944534772409144682223627193262110184251590176471457377543274327406785845018000610582688317752624510868020258836449160617224003083260943687 23 .z .z) .z .z) .z) (.n 79 [1, 1, 1, 1, 0, 0, 1, 0] (.n 983 983 983 1 .z .z) (.n 78 [0, 1, 1, 1, 0, 0, 1, 0] (.n 736 984803 9083208658074572850987744 4 .z .z) .z .z) .z))) (.n 88 [0, 0, 0, 1, 1, 0, 1, 0] (.n 2633 1158626 1956669425422705059956844451100813412594851024730540520513750373124740218944992806301509378212650352206482870408898869418256461226687240602131867618025609491351443972726183419374551289241829316127419450212572868566157490940422878160270043780559149940609749693520175994083099907401729463836451362318562514335755947754875849419569825423347877488218865416921855078461682107795324197998238549539134396508555007947946568347290185 67 .z .z) (.n 84 [0, 0, 1, 0, 1, 0, 1, 0] (.n 6296 1146484 8405519478621804587667852092644047826313474309682492136716498441376740117841257690069156100952791244963265972013717249293252700892526403045756714786874275583555281931514985992623996793058502328610949995562941104449609067668315827129844776285400320967448729752 41 .z .z) (.n 83 [1, 1, 0, 0, 1, 0, 1, 0] (.n 428 1100384 323037475330127568318525444070747453328775837475968819534910818876400917539530011589731587229839836983968483246508 18 .z .z) (.n 82 [0, 1, 0, 0, 1, 0, 1, 0] (.n 14023 1156351 8700839225972662376897692201903928847851808806281596235827620077097022290128145844306087453208912298658880088066225195592579647350792897673722467681107307210154446415632398392748972606571665844015577131887088495193653640394373510888603620018893105795858607001811374690576952650295182362904014130297128498607235964756685591050205137898208856153455043151919409000126333466010508231482449747985635485387757713676712197745620227609922314260199537142050441864636568490146944375075474940916501405551345593314951279079244839896818208788720281583141277848848434460383251584505314609959645684466514207964991037159715649223 97 .z .z) .z .z) .z) (.n 86 [0, 1, 1, 0, 1, 0, 1, 0] (.n 23789 1158359 713151409313443824236777068782162044670022798826176470401103578349106032568327481621041945530769968083843933699022281965 19 .z .z) (.n 85 [1, 0, 1, 0, 1, 0, 1, 0] (.n 93653 1105631 16780280498894502336594832566672946800272089723423693968900529225767951516123232668315093 14 .z .z) .z .z) .z)) (.n 92 [0, 0, 1, 1, 1, 0, 1, 0] (.n 361249 887498 17166714258241387368488630584097 5 .z .z) (.n 91 [1, 1, 0, 1, 1, 0, 1, 0] (.n 169586 1119161 21647731720114396768984765732466 5 .z .z) (.n 90 [0, 1, 0, 1, 1, 0, 1, 0] (.n 44119 1050611 1356470583763940156416310986816423347465453849028823470903369848771524478791979319675029257496748690336638602567003971350735959 20 .z .z) .z .z) .z) (.n 93 [1, 0, 1, 1, 1, 0, 1, 0] (.n 240833 240833 240833 1 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g3 : GrpP :=
  (.n 111 [1, 1, 1, 1, 0, 1, 1, 0] (.n 1076051 1076051 1076051 1 .z .z) (.n 103 [1, 1, 1, 0, 0, 1, 1, 0] (.n 37019 116543 244408422555 2 .z .z) (.n 98 [0, 1, 0, 0, 0, 1, 1, 0] (.n 64156 1124569 2389206423996796079352499271332383773225830098389878687034306552241564317237146919180204523671464894940044453964381976645873464622662838248162354331827414349481232648349260898913558659660444 30 .z .z) (.n 97 [1, 0, 0, 0, 0, 1, 1, 0] (.n 29591 1177238 48378396710399441336901188751621634823485697431168787312468080398106722127218931074083269086187260468711888680402019183285427901163414480241339938225879932132600474255596736510063025716450774179768044107071303480215 34 .z .z) (.n 96 [0, 0, 0, 0, 0, 1, 1, 0] (.n 1041809 1178401 1521463642634272092310697622422276225311867982183567329539381212291366194060926363451074615679161386456226072240356966299329937 20 (.n 9866 1038868 73039705209715084187190479789777799827919454948644761725105563275300559786814518596637512008948640536498139755347418078686136418180999478421671194162849092104712436233139517290794727278774160246965074895300166719856849316303323355706574137719168661287644440527884049195525092493779444778963087058037509212150697479365412949520735394283697785958794094110617428414230240146787358411197468738094663517013501254083040688682758249695450152408174467455581390000287325014848783433202552485379623035951528585006844557535016740502203803948309883898770987410805434998341406860877805209794342662212158560870610174954268438037262845089625350759434676387980718166356886154408651258271535518641866116818610465156916792155600784394654031591593068815466618880554712746905319115843657570909608034105071253499800706946883921546 128 .z .z) .z) .z .z) .z) (.n 102 [0, 1, 1, 0, 0, 1, 1, 0] (.n 27763 694799 59106988741405415002157918423086309843168371 7 .z .z) (.n 100 [0, 0, 1, 0, 0, 1, 1, 0] (.n 13283 1058234 16270772659773603655469446762013165835746926503848242067212593542754853906474841567216711788413679607750487965499217203643157971753059068707495048106010401103846328388656980632065240776561107876095800596158651606321248862014139749133125331283309700710366584181371875 42 .z .z) .z .z) .z)) (.n 106 [0, 1, 0, 1, 0, 1, 1, 0] (.n 2279 1058054 651397948089325227156418254980129411529282799779509715099382041688565510742162009911728346359335513555449017695941429479 19 .z .z) (.n 105 [1, 0, 0, 1, 0, 1, 1, 0] (.n 60773 643823 5938221712285429600939365 4 .z .z) (.n 104 [0, 0, 0, 1, 0, 1, 1, 0] (.n 91159 965564 30732648520950328510411005012294119229150181844666359081652806953063999894045897462857072731159 15 .z .z) .z .z) .z) (.n 110 [0, 1, 1, 1, 0, 1, 1, 0] (.n 432181 915026 4024328719572572213 3 .z .z) (.n 108 [0, 0, 1, 1, 0, 1, 1, 0] (.n 199916 1155259 711242873903812351628341610256844966149532486408487240644622929274615724925375015478081779521077185233367333907573443820 19 .z .z) .z .z) .z))) (.n 120 [0, 0, 0, 1, 1, 1, 1, 0] (.n 41474 1094669 16613909570011937365136327846263675385459956445332715506458997391669348085039709265371650 14 .z .z) (.n 116 [0, 0, 1, 0, 1, 1, 1, 0] (.n 132029 1030258 183804246630876584058274979078437917828384836158397 8 .z .z) (.n 114 [0, 1, 0, 0, 1, 1, 1, 0] (.n 268486 1153381 98118847935184281548875784427209786006968518 7 .z .z) (.n 112 [0, 0, 0, 0, 1, 1, 1, 0] (.n 20288 1172849 18033024215430886782510366073850553065209803407635878465081946116232397465638813499951304228474487577887644391024063219994630424965779707558717807459146748782368299336758980444188202376720123185949927602817680660007316430187657158397947446791101646993348273324969792 42 .z .z) .z .z) .z) (.n 118 [0, 1, 1, 0, 1, 1, 1, 0] (.n 719858 1116119 4908744838325402610 3 .z .z) (.n 117 [1, 0, 1, 0, 1, 1, 1, 0] (.n 32108 585749 1228404718956 2 .z .z) .z .z) .z)) (.n 124 [0, 0, 1, 1, 1, 1, 1, 0] (.n 816979 999436 4395568108485244755 3 .z .z) (.n 123 [1, 1, 0, 1, 1, 1, 1, 0] (.n 902054 902054 902054 1 .z .z) (.n 122 [0, 1, 0, 1, 1, 1, 1, 0] (.n 170174 1155658 432383192649694462738052149359830661985513785349390899390 9 .z .z) .z .z) .z) (.n 125 [1, 0, 1, 1, 1, 1, 1, 0] (.n 1060256 1060256 1060256 1 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g4 : GrpP :=
  (.n 142 [0, 1, 1, 1, 0, 0, 0, 1] (.n 64556 1042754 15825989159006438154876349519282608338079572678410195464611215129152390103815520878918700 14 .z .z) (.n 134 [0, 1, 1, 0, 0, 0, 0, 1] (.n 14318 1181864 976757351691009687078876626074900979205168089827406166199395073898320953461877254654041161649142885221867473279255847562632933934301790010229091476401281616962608707351174482149767969738778333452681641525636899524340248961842545896268967715351164876602632938683682114321357506370298081812390161966770295594619020152366234331300847358548863842251031580968631606039103403659152225888193554629336685638704287754317206502852563606740087584908170195457712550100306697101172736944834660377854084749623338617992091805150517380976870863854243738390613509312459462321643133129435554717466354931576412706470177317769539673381979294887805866138052426071943260992700461160337853248162234704742768488638502805884583028151720645252839030801286879317056714089330389384903327483235940334 122 .z .z) (.n 131 [1, 1, 0, 0, 0, 0, 0, 1] (.n 62693 1176146 6765921881454392657865974848215142318316282931824855602443562838686157233236359636348227889236868575655944650256103437889332897217011927423061878148793328986358380905794489103427166208665040251086532034034403241142144301193846436269134478642651035509447772477353104899734884732614445281428520422140105513869458339045 50 .z .z) (.n 130 [0, 1, 0, 0, 0, 0, 0, 1] (.n 813194 1177679 18343865389982292499841282700302348667319624011546497071207195595497889312342224955799703069987419225747421830609327087503746643673214922226612010520358715090533366417597693521483145938909485334186738440676771500480646128720537691021421662152275860763303926630102492339288618141106681535235025831889670641888760275475535631204920629366270310705183387838807057829651757368741980836539155008460932487306471104085678486729269286847660698540730506 70 (.n 29273 807464 56770381279035591405225995343845174740515387072536789026884432980323277670857709814748251324169672017942101817215345511678479379739284159307862441141632468994047308862038904456896313687075609550734766990763357917453707794902590692912044869541179012928027898264852439072646717776700411562687526842903334102367902710403767554648384139499272062266170079232017655807728079773506994495432183580918601830970061041728839026103863847911332183137979818229184112692395195826194894922876291926359085626693424032523104002152803062597084083430001674744370119355539881329144064562674820073304556102256088636459527202861310395821803054984661545815876029186761604791369390986595079615272936838562916112925571268011607988107836600106128037607822694990310707262293013130452950436035936805360166038595586085266438077244581638745 128 .z .z) .z) (.n 128 [0, 0, 0, 0, 0, 0, 0, 1] (.n 608018 696818 48991191679409680524645830076454760375045581044342138768193376013281545753021219127871629585996918894045149735227013549815129827606884904930495038788109073938809980692409270963848929789514066503574087024510820678760879572237059173066668208862066631094190776676815992752029395148189557444647263299492066435656906609609825035561113801900547907500677322268633024305154678802766351198551632713409765264678522764261176560109955368036622901240389414070085633819118222448446410093995489832319385113668405314116188001985880395152122148529220919196177066745369979882731567756680520174184486735643661690500727436218067394681282979308905529123999553569004892700824248415020616802388234922473286685918491770782636644552234636951844399043781640516258591223532201607641325277239253162278653511973878345347460095074189788946 128 (.n 272351 353066 24823015585046318479659154122118821492801396021761695938861252544948989357257380355022536470611480320835225101483895560640197020724891159104545432238215407127595034131035932773541360162021972840070817782943650142099835994925586765806070749396856786792965078471663462008583919858549277173572141050501844390748979332665112016560526782379387156557413957563330512113755608000774733667517960948026022630523359146431745900919284779368312669113828416494989525826519064282339873371344202693478768784175571996721123499281485814342585321733845411640157645947339844366863344445167792164096074726326219716216729721248577979314990743932906541929050543258630640933888551833355609717533595157697919008406143159866878543544321938669718139102130714431050871595373143809788073952257577064426922906757968285637745664491417511903 128 (.n 104276 179779 12639724355418961697797466755379457460402317032996077707061649378241701068755686615351976928522161427699580879910806084307475765861342266718052167608390471158294188581593392301925915784013582624856419354104967322171859347133721673231579495940870041924120041318773428126604988378138877230865477228246559582330218556398265341480033595963186376905358268339109300561670245605694928486367267394421455074153918454432127555300446834260495369492554380174735642651205242787503336057794530665671045602921107200231479532043359058973158372650180483137314763397251303938131272470007873156363751295139676585548047733614517378172267866362463826973240389311473253889964303116373150458723614487827175227545272935706294495722471978260948812146672285435816572879561783916375329108839942154436911535685795536816358989403426756436 128 (.n 281 101864 7161753496610185472836217527998561270067984276850095877247630451652141616826604389730192139462081037870154818496545084903471338981720374019227097577102177952635638927921111035767809009427661259036228522689523020507623574710709669811530931778972082522251592337887672430980674998464526015315995652175806017472025242694237280423385539410784767783194685671770660925878983998663002940611475322381408699256568000778148086295429710629251594525161655539654062636363125510039252183191056956379224651993471798828557429170999757980628383666315852295907709310238000517502701850351067785636505062820875253449053897208716298000197852751207829222145660349160024633305974899258420357558974262884956083062752704062194223166932106076420655298688340606659063798254732953656451577187300665020901462003644308658410657677693681945 128 .z .z) (.n 180788 272093 19130045868997356280135310775295847649894766763342815633487358790317817776720583577045248417544170900052746248248610226009469022993317677078824666342426625231748477948930613223639809319612812108580770667135064768790272831458214016363865244134818444369767871695637732327266017011909913550649456406211368041286440912967691816516946772831680441081179214539643439463846161882667570994143186042259918184664636834781192076366443606259072400503952905666794679157485532425122036480083986417598479858712962797890274444726937180790025256923154267579010713679166140029546931168146903671094612186487720525188209451403446811956275356801594887568770533174270868944057250251178821071686148144163165925240136173501854734588689600650335604365561875261264696381987593489313105781370199811609789372852356899989888724799838143028 128 .z .z)) (.n 446843 525539 36949076908811834600526650294840791799829944661047758294922362786818764725862187696001934159967912445711143427253497383967244814313062382741604603327062417113869099581837965510715092093655776590146677470907460737825702833415055855038137156233262456440498164135889856975438859923199685267921100704842894858370055335038550567044719910878518933756945424713998213108799222267641777880385453907211259655843500344845259145818122878461838332006538829297393805818916227116209226459366328966300980711876448851544531658724804086705805786745481089542720273855711444094685732951196234837964945287329561065966042819745895673592218828775228890115956285269542974026270342181034355420967121767769834168924264297734428963734008143992921108118732105370338982827235792967171247159784521863302564519450506279879317147845636051323 128 (.n 353168 445964 31354396393033422190762719653871112526145163145470187933434315831217814342087202157290434181282049009548149287417544092439955246726741197058781308129082586793252377195737094865905669343698385283232181784911991141519230252899331504584638539274735593303860172299681640520317991442406112479388548576034700397936456638420781560537175315124987536802769375081839689783598418049296054680372564820695627901818262436755908140172955523411898355810252561555065507211905849628105497723900586185868228150794453697221334905987457573160904746746354634505648389001261157066503440063424238440305087852624732004055521965707814227231076541237629283757307077798606682398561382840969428633609776099473391163609176373250095771826040665890459865153650809102909277057463148952204635579516124581056729211219894335793484896435360326544 128 .z .z) (.n 525788 607058 42680434258199857836459664760108959534917764088230973803345996142295505246929109616623303942528375691062892047836236083164073977769757508506244227483127578444810401275865753148271603014362505687828325307961122650389064747452108407490902521340667252767316125499970656932131782780311209285715446084582148047803783378716071067250648862874422741431788686236530387376972182795395919858253567050577228709005036195058331543919273035446185616980555367088456467878689963590899710038773050703854920930950726129532952502266696580738886520224052760447025263741620336083631821277426742170968401755449819213805421705566762064552543779923259589740843012069060976942066191156779653006318212828664805699763505206188971614452591182345934766586667693083948534397960164711426785984641280608321022807268911268961922323911694353884 128 .z .z))) (.n 944618 1039781 73103895499837223033570360337788025703983403570821568878207875585727840508719799090080257012018220410466321585335260552716310631435675338840033264067482950640930466187485555270425250975133620757337535884096091402189999355425972334948786508298326266049285085034720867890195323667222145655714190649614736772202824334173588054271787215442391611298390313210617981728136430590898024220975340637371874463432742821831211891719516072476289551810289678443245855212055493063324445455761702812526055410037496564782455165266210086041177008684404715832522393565148269085100715407991862227747260024786965036109813233878023634046999841888409655786840912553385994482658252822560535943155275290013037990413954055930302140598768617665602554951823119450997954175114564586917222573116303630276190152967375420972701400609336486378 128 (.n 777431 858944 60389786364266516648594496217937637825695403666248143369361740481087179134036535349330676434099960043869798684870296276913255910556430884577731638167580442055506692339445116153144626118367683490463043203064223427962510084374276651974023070073357404307991245213111578866250567527743803380809486990481603181522729140729662594202197574699175818977276422887928590862405923117362552509747959487707416852142363705783063825111468630718158636235883792754754810007762495227189844740965614951260835242087431449901318693764944475479558164272872224386218415707679059652895767559199390426866330626643468359337773384416889551568495608131921814768508217908090337185799020786742480061453339279239987129053906585242002453526996280272902202497416916426113737384132055674823651805309428041403880897892120917192812016281695542487 128 (.n 697016 776954 54625314429286233210408968981656546076136108713763115373666217778459650666386587597773442172561154882042747564029833089598195306517822683905045536048719341657389584658076227475925982670932439672664638761710637179344257354918266131361638165089884440150467503844182820022527317957654465608334054875299157484949106553164122796483269922366450004675970523037471864394175693370224871683095051852504239709065121673744645079974407960785361291108688669643125011484183397894015691735122350145513952874771167648667487395595498896302750612795384461352591329156811442683045063208836136119600475845183617035967901052508315510920651335971888868631242680095479875875470754171232655546936690547955897094927120410406490505954913757611648970844393052543586236623284652917678246106239610705650487260574999276592684636887367459512 128 .z .z) (.n 859333 942611 66272163133016283601643856085702853063782562686169939214606239703863673697066962340592291424729923061623053987264962057614257393335275284525252785237416621395721402538665570269295355191455904061833372075327142935238063452874168684408384590540380479413014012918475954740035292383343440931004423470903609469723331361950667986360772272926103951342676213426322578540731259022857131933850187498173274972066278243979358352521137871683715409177992918501732378430150234950824966547826719540996218309286488412920728992260597640541058040450358313803115670212374674078621422349910553261590890805189709606059989744196390823801028918641392405616684960912370973590614168352613777127290247871141448720793564412041662145276176309422056280421274299398617219330650710938690952321697257594556840271237455958718185893364054695109 128 .z .z)) (.n 1119674 1181659 2021639966590216217500723959748463799861770747200841127653781404100044920978160974500285976030531888401774570823524479453075224217138649912967091521247279329519876559968652493838179766135152686987161586028962801406838001379845380893723109926631707961468110759769963513246943930719025454615698613049452709065954209067142274675393158291999371110781678326042498172983951798326264176897235003759331527856124415779350287284697573328227814787130087838129988411921869133713608852568573647877132247517572016809033299963525975578994118352426956122822103219941041816628682938547234601357148817855105493183305146 95 (.n 1039871 1119539 78711442229239111376578838048311375563812862927539836794937007297931136784528033220811952052572409804236607127423869297976035389332007777637847550642623993944590777415266079924343623344592478527162933073527670153906593558099792415260880621981453104802899405800422983630246701372148682484548011545395061381000667403044487926317572318168033919909117266184266260869466525074768488034188617373603502435672845769694953010635208890627057768636334495145911645570474739355675585776420465483646812145226471527578062715963281181042018594906726906588458782380401479738671116038411991319666485458132519524001851598957733122156198662853189630015037464774652647244554467405991016560764284707884263060444203410092323095241874710805852645184589054714915615729326482888277196020032761117295260152852536126050663821445434433023 128 .z .z) .z))) .z .z) .z) (.n 133 [1, 0, 1, 0, 0, 0, 0, 1] (.n 10844 1013021 9465549133645831823008928230344551367454241381600748064067948517253669694051121407195359753657498477428025212340877335202524097670480544361859456684488749156550722538931907743560740624287015068036508252 32 .z .z) (.n 132 [0, 0, 1, 0, 0, 0, 0, 1] (.n 1110058 1179746 8537832450351267662731920431415540447449666290672242503022483809821411229022875690 13 (.n 521 1104901 77682287719458553300923981428481526059203530463531032400740854611967261513730987582213053744808539659620726717670417835157845273589008286882170026597806429555198224373949172730266037442385847174069863122068030563853097388020041353803091507780846300653081817071397651673901924701920315742905674968974520348688708056287752064005075141973467268091081487462609232047829747649736141523499614198714432141057425980872417183939604689519191230936900608851195382286609876805208141036028431396739053249553271551825338970559298083405249148049620664726729239287435402879607999314605217339151999394242011084078144291823874935901550746517351160354940132657510995973642859826048963099897982173824967254173099125780674209938714654168073964958641526036980626669599130355469644701273150835588692149144700789115708417346373681673 128 .z .z) .z) .z .z) .z)) (.n 139 [1, 1, 0, 1, 0, 0, 0, 1] (.n 382364 1016816 19668091119618491684680265749916 5 .z .z) (.n 138 [0, 1, 0, 1, 0, 0, 0, 1] (.n 50894 1179718 29462277673061100333306562137743142603343404812123650923703225679229552423802367665998539523464122344688314915483104757746779232978651853462475194287822 24 .z .z) (.n 136 [0, 0, 0, 1, 0, 0, 0, 1] (.n 621728 1172744 280862275066885963898684014432118231906858031979207730137336735246459665924302289393549180415365182941464786256203186256868828975680882655378860440290163600463868098829222023475138487376114581255552366505588025830886897880247165431277391666963424401141769724551221734678425124191359102747213211806163665270287277531750907581429276564906123863509566820456307374377939752140333587283665743738131925869104599224819917837924633506345061621053129885179941061403126920023099087096818937148078080167023970647674362563357472472983175757017246816087552425576395302445432875402133712647986552641668714314041892623432605296054795919533854320851715693159284127222554587277439418172948145383142138559645677622230176 111 (.n 3974 621583 43701643310483231895437375625438987679762227371296532304787448596163259088190288787005713137397389438547943856541045471314289141545650432988627161711762688080997824957710960552084737573674986297633908791757728450622598920373425673204237497121986791276940915639510178505067957628231226732513471936946299553609477338507215262934504296732325615115094084279227591000840754805166253814023897726170878394886945889844867698494527723312306067810462384375515758982983390826844227937519626767303029284355115696903891781331456915222687757370651729160624714890999078108082154837453798926863319800764060665095893978479084179432865418131464219507259442724631213953589100215062915851711187595855847992952966559498083474972554917610318005346225367108538932325145661022431326812540272192994450516517088006100197589551138475910 128 .z .z) .z) .z .z) .z) (.n 141 [1, 0, 1, 1, 0, 0, 0, 1] (.n 343523 832484 7678311531152005912673763 4 .z .z) (.n 140 [0, 0, 1, 1, 0, 0, 0, 1] (.n 51754 919388 3172692797244891544134949062789493881071537017254048985694578960265700756010 12 .z .z) .z .z) .z))) (.n 151 [1, 1, 1, 0, 1, 0, 0, 1] (.n 69398 717023 127921227171137485719661769470886775872714564505366 8 .z .z) (.n 146 [0, 1, 0, 0, 1, 0, 0, 1] (.n 35174 1155559 2487122272602699662704046650549632047257375530207296607936707351882572702507429242124272172751498906301801105442065975729682616371835409182409327410602805278679291431143319252232520071763303694643163593206340035427214991000353656727430410684738352109777188278351804976909690124168839068628477271209462080869786402831610068888729886531307916974469048654881751283304806 58 .z .z) (.n 145 [1, 0, 0, 0, 1, 0, 0, 1] (.n 3134 1121999 1151509629068838827554329304717352412544937155059847853020292537491885460198712237463188785549130422640825699199048411276489580289778897659419118711019776923164787459425609715522504688251144776516421933593431912346671535098179441143639879569436090868631664677344012004739462354569814717663896785601681691133006307190445122109927904180035032470781065544612187198 57 .z .z) (.n 144 [0, 0, 0, 0, 1, 0, 0, 1] (.n 661148 1181393 593354845171133154143056238211742907011015261267071994431183750467063839082322271833935583734158274806670747701976447619319888135936316107387832621228238393194101544766420433674171236943082728355739347436309699646779081243973204372253655502352329353545339013313943647881024471965762546751598315068499902694008462445956638194190376328742970393044734713524317093478332209434294175989769656575804982068934240728652036124018519678834931105153787667312675627937215987457656429052248527307062662337643008213962259530936652546535072980574959362545584113364473718791527772084033676425513581080855595503775767135304946827520495970584185391292896764826943800509940114902286034162093442051102846922753791481123151943324 112 (.n 1219 656368 46147272785501383272443906643819379015501235866652909203699223476261166394626713144772206983139068697147699995883763176816815319667851178349149235913961644021776575756897024208276835149371377257317935281664442794552636168732649538461203902787622733942716408325678160308798395888394985568075837209611059446650631386144714515248174978567577419312039925781974532622577115089312203569754495860872976973444787402507024716036995165228164536128205013187742911122704112233421903447645239559868583188683327583123679213705863104569383809686600729488594947250635043555714011483172139433546455930386436865851721899370262638925736917854081878125091149715673793936439847120591553824559484740363830752053641238183077772938379487782730470845177207111912513642871702776543291362738973957572059573734971751468530601545099642051 128 .z .z) .z) .z .z) .z) (.n 150 [0, 1, 1, 0, 1, 0, 0, 1] (.n 66031 1075534 71791489805122427482382530147077004257186614688919102809343682141476915946938277625604802996470874607 16 .z .z) (.n 148 [0, 0, 1, 0, 1, 0, 0, 1] (.n 3166 1181294 1228204138542224305345319268436299051536734008918582897370881342291671540371778924494714917508762684426828805781549978653011556728482932931792215738671711568840957882009924616716636277801070766263005285488985511550646232781488803344958455316123830399857702049372540302902478739227192221908476170239755670131631353960013335470524995382469580069169124390751760618520932145127137106536796256846505595431112688029231349375131060108910765285634049225420203776147245074048285227656877050758167650846757567966809603026723898994237111742482091102 85 .z .z) .z .z) .z)) (.n 154 [0, 1, 0, 1, 1, 0, 0, 1] (.n 887693 1107968 10219205625598248374602637 4 .z .z) (.n 153 [1, 0, 0, 1, 1, 0, 0, 1] (.n 5048 1053359 20374931420815533762292438012856 5 .z .z) (.n 152 [0, 0, 0, 1, 1, 0, 0, 1] (.n 17521 1120958 541498268120273030566203562088961241146987608111559618441179648954127665683037132257077259403573868315508418800670421969886923633259649226901143957325266918140837232389776229489 28 .z .z) .z .z) .z) (.n 156 [0, 0, 1, 1, 1, 0, 0, 1] (.n 88598 1162679 912282223233334566234001836705148060417432901629802466613746198 10 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g5 : GrpP :=
  (.n 174 [0, 1, 1, 1, 0, 1, 0, 1] (.n 444368 518663 92532612193188034281702172696689955140244364249040 8 .z .z) (.n 166 [0, 1, 1, 0, 0, 1, 0, 1] (.n 40961 1181123 346739870382461149923212040991123568439491743562879344629293999095864685193879310858891711223293065378704239140865 18 .z .z) (.n 163 [1, 1, 0, 0, 0, 1, 0, 1] (.n 69323 1066589 190285920706613410399534938225437823312655085014731 8 .z .z) (.n 162 [0, 1, 0, 0, 0, 1, 0, 1] (.n 68059 1135441 261542573251663501967899353126884312936902213739225073217636102809134145155631534038028112347495835809910535296490945503207420732358136646698562598063733878412899575204315 27 .z .z) (.n 160 [0, 0, 0, 0, 0, 1, 0, 1] (.n 676463 1181588 6976003945225353347750503359218066589394643229570745098868795012593527648235453752514286776130771176909436138149152012288628901864250932277798933286990823952337651563569423029898026384144885053434797482545348610754741796728632394553936457535325838758738227791170731037648707984470046188545677758824143649982900313414777298050331451689343541533036789835351598803235680759155769715931962768225745871983804464494733005037689028687224080190227097154010110924104613816481070068838158229658620269619073958235882015645450337095778706031775626296736566314369304872440724473165947648925203661578981908347641007433073827625407374295359473774430318933055606528033798416319977771631 106 (.n 4523 676264 47546101319582460301129562922096481193923827572522735550355661149825436484204978182702930367808645377264197118038852468908365906508344884783173666959846960621596836465922296595971073503678197804282518024856946775781917208951110333427033401362391708657630341887790279023666216317491660094546150753368123320434768382537150019078355588778115897956079526793335513936882351928668101923713661702102472071727210960962326218963494103094794504043189607986352772289938868797129989275371770236041814292667960157022020354289121301235834743305707029401659266093391685616980112001726543233503397726199659936646174522864790822274370759413166236024928220267493447193518423319688524370996601395482468653295919982131726121755274038015632297155157151228060092215973863942851030734038071996026603662139019503088919140976967029163 128 .z .z) .z) .z .z) .z) (.n 165 [1, 0, 1, 0, 0, 1, 0, 1] (.n 88598 1082519 4760970830693882390 3 .z .z) (.n 164 [0, 0, 1, 0, 0, 1, 0, 1] (.n 82964 924728 345981979431809682086696374819253947608057171492969989140 9 .z .z) .z .z) .z)) (.n 171 [1, 1, 0, 1, 0, 1, 0, 1] (.n 625376 806969 1692337277664 2 .z .z) (.n 170 [0, 1, 0, 1, 0, 1, 0, 1] (.n 28558 694234 13428444702122280119318725291918 5 .z .z) (.n 168 [0, 0, 0, 1, 0, 1, 0, 1] (.n 1663 1178591 350517095137990172485284717141222300985466495874138551828047088671370820417484837839090681128804018023537867412771073046075044838643495502723263874118410401498034378072128222432131235455777876850432485310201628949008593936995023928667369788698501326346365185378871222440454402539011987998335 46 .z .z) .z .z) .z) (.n 173 [1, 0, 1, 1, 0, 1, 0, 1] (.n 725756 725756 725756 1 .z .z) (.n 172 [0, 0, 1, 1, 0, 1, 0, 1] (.n 995374 995374 995374 1 .z .z) .z .z) .z))) (.n 183 [1, 1, 1, 0, 1, 1, 0, 1] (.n 685046 685046 685046 1 .z .z) (.n 178 [0, 1, 0, 0, 1, 1, 0, 1] (.n 162713 1063649 90485292965517462583431474929785698078849945 7 .z .z) (.n 177 [1, 0, 0, 0, 1, 1, 0, 1] (.n 50423 989174 370094107755075029870609692596316016585717307474173805815 9 .z .z) (.n 176 [0, 0, 0, 0, 1, 1, 0, 1] (.n 95533 1145758 60008243329674169995992159358939777136656676836068702147279243668122440883376472720719745702364123515980202512869824921157091960029021258562605337995737396525 25 .z .z) .z .z) .z) (.n 182 [0, 1, 1, 0, 1, 1, 0, 1] (.n 436621 873244 1831325837709 2 .z .z) (.n 180 [0, 0, 1, 0, 1, 1, 0, 1] (.n 46421 966233 6992636508205859051506273287541269351750091698952480215503044796861832284176692565 13 .z .z) .z .z) .z)) (.n 186 [0, 1, 0, 1, 1, 1, 0, 1] (.n 15079 15079 15079 1 .z .z) (.n 185 [1, 0, 0, 1, 1, 1, 0, 1] (.n 675344 1150511 2412797120016 2 .z .z) (.n 184 [0, 0, 0, 1, 1, 1, 0, 1] (.n 421898 1158626 98565043538189843881144179642069051511304202 7 .z .z) .z .z) .z) (.n 188 [0, 0, 1, 1, 1, 1, 0, 1] (.n 465428 1045553 9643527578335142207756820 4 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g6 : GrpP :=
  (.n 208 [0, 0, 0, 0, 1, 0, 1, 1] (.n 26921 1143646 3998142520284515028752788193276407713920644287193384891531116119031919836687074827469605294994666268196385755313006265343528778792831591864598003654889079619441937805508909527219679067689362790293532897686258394830520196260238239591740613401484342618409 40 .z .z) (.n 200 [0, 0, 0, 1, 0, 0, 1, 1] (.n 35936 1164413 1941081546686584364419657653877901793865177455923926248366190766775384977322771970984946544060341073466759970295394718427360538434369067626222482517934168715607751651090389654081478105449966530473489201563849731822691798562275702268164094440803424 39 .z .z) (.n 196 [0, 0, 1, 0, 0, 0, 1, 1] (.n 19808 1119929 328775252174857926889986876762342040618304453341606460259674004175226188090540155844711545172162562185023654481248 18 .z .z) (.n 195 [1, 1, 0, 0, 0, 0, 1, 1] (.n 75929 1180826 37584158902706879786743039748575925985865813636906789609839092582987751413499573568757462804633 15 .z .z) (.n 194 [0, 1, 0, 0, 0, 0, 1, 1] (.n 63109 1180291 79813321903728163800621173973597306192490392960113405292659276566732779668442034311918569704936897468537759074495582670563891111609337387209606048946223238545192092982116007792982696746212607788104843282614396280650189350857153514092509270220626478124663817856676357337962837637 44 .z .z) .z .z) .z) (.n 198 [0, 1, 1, 0, 0, 0, 1, 1] (.n 6524 1152824 2449235520065837625975110835527895369078886660588466797279853478831197077933538929593686990934517228653578986657917597238150765365964736439204433243455664236102087545977709980019185730722172 30 .z .z) (.n 197 [1, 0, 1, 0, 0, 0, 1, 1] (.n 839711 1031666 2163561254943 2 .z .z) .z .z) .z)) (.n 204 [0, 0, 1, 1, 0, 0, 1, 1] (.n 346678 1074449 9910045911048550185519670 4 .z .z) (.n 203 [1, 1, 0, 1, 0, 0, 1, 1] (.n 818123 959963 2013189143499 2 .z .z) (.n 202 [0, 1, 0, 1, 0, 0, 1, 1] (.n 45289 719971 6640562711504390633599209 4 .z .z) .z .z) .z) (.n 206 [0, 1, 1, 1, 0, 0, 1, 1] (.n 146411 1151246 1894381329073938800517830046130279414826490019319628565083472611392491 11 .z .z) (.n 205 [1, 0, 1, 1, 0, 0, 1, 1] (.n 231119 394403 827123271375 2 .z .z) .z .z) .z))) (.n 216 [0, 0, 0, 1, 1, 0, 1, 1] (.n 656731 1176248 10848976869735754145334619 4 .z .z) (.n 212 [0, 0, 1, 0, 1, 0, 1, 1] (.n 28109 1158364 713154468763686998370484695222425765511661254734528400026914763349099447234676374870094682601097322716524008118643879373 19 .z .z) (.n 210 [0, 1, 0, 0, 1, 0, 1, 1] (.n 54113 1059524 311042301224853210758333411527031440847457942289691466887187482579974735482170118820388716729316286975272158286689 18 .z .z) (.n 209 [1, 0, 0, 0, 1, 0, 1, 1] (.n 98966 940763 14278061134844656153116797123980099738697614481896234560920841154079467713590790096781974 14 .z .z) .z .z) .z) (.n 215 [1, 1, 1, 0, 1, 0, 1, 1] (.n 644258 891824 1870291129506 2 .z .z) (.n 214 [0, 1, 1, 0, 1, 0, 1, 1] (.n 311683 979768 366574878395801228816671806853552225318852415716942201219 9 .z .z) .z .z) .z)) (.n 220 [0, 0, 1, 1, 1, 0, 1, 1] (.n 186971 1166878 47334206456690167013576459426623314523 6 .z .z) (.n 218 [0, 1, 0, 1, 1, 0, 1, 1] (.n 208558 694214 1455872487086 2 .z .z) (.n 217 [1, 0, 0, 1, 1, 0, 1, 1] (.n 206018 206018 206018 1 .z .z) .z .z) .z) (.n 222 [0, 1, 1, 1, 1, 0, 1, 1] (.n 380686 761374 1596717387534 2 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def g7 : GrpP :=
  (.n 240 [0, 0, 0, 0, 1, 1, 1, 1] (.n 98833 862684 153908039580693045569894219520348066731042581611025 8 .z .z) (.n 230 [0, 1, 1, 0, 0, 1, 1, 1] (.n 118076 452359 948665699644 2 .z .z) (.n 227 [1, 1, 0, 0, 0, 1, 1, 1] (.n 676718 908054 1904327938926 2 .z .z) (.n 226 [0, 1, 0, 0, 0, 1, 1, 1] (.n 228509 1130548 45860496100009325022866573225191767197 6 .z .z) (.n 224 [0, 0, 0, 0, 0, 1, 1, 1] (.n 30359 1060154 191609030957323920577258156150141936596742195148045652133701242355042956943570134824363932964471306594913880016445745650437989022856003202977116047339700709777435276911094647079305495882665587371837817632638711936195059561559703 36 .z .z) .z .z) .z) (.n 229 [1, 0, 1, 0, 0, 1, 1, 1] (.n 162314 162314 162314 1 .z .z) (.n 228 [0, 0, 1, 0, 0, 1, 1, 1] (.n 135368 834248 3669062526989111496 3 .z .z) .z .z) .z)) (.n 235 [1, 1, 0, 1, 0, 1, 1, 1] (.n 364076 364076 364076 1 .z .z) (.n 234 [0, 1, 0, 1, 0, 1, 1, 1] (.n 438011 1092229 2290570669819 2 .z .z) (.n 232 [0, 0, 0, 1, 0, 1, 1, 1] (.n 398 782156 229615931934309208682206433216803668735272222442270125255832924139061407195547943640350926953969877229447308902798 18 .z .z) .z .z) .z) (.n 238 [0, 1, 1, 1, 0, 1, 1, 1] (.n 158534 158534 158534 1 .z .z) (.n 236 [0, 0, 1, 1, 0, 1, 1, 1] (.n 203506 203506 203506 1 .z .z) .z .z) .z))) (.n 249 [1, 0, 0, 1, 1, 1, 1, 1] (.n 981056 981056 981056 1 .z .z) (.n 244 [0, 0, 1, 0, 1, 1, 1, 1] (.n 368509 775031 1625358180221 2 .z .z) (.n 242 [0, 1, 0, 0, 1, 1, 1, 1] (.n 91964 320951 673083123516 2 .z .z) (.n 241 [1, 0, 0, 0, 1, 1, 1, 1] (.n 266309 575123 1206120616005 2 .z .z) .z .z) .z) (.n 248 [0, 0, 0, 1, 1, 1, 1, 1] (.n 579379 880636 3873079933824194355 3 .z .z) (.n 246 [0, 1, 1, 0, 1, 1, 1, 1] (.n 1054381 1054381 1054381 1 .z .z) .z .z) .z)) (.n 254 [0, 1, 1, 1, 1, 1, 1, 1] (.n 1181893 1181893 1181893 1 .z .z) (.n 252 [0, 0, 1, 1, 1, 1, 1, 1] (.n 590264 590264 590264 1 .z .z) (.n 250 [0, 1, 0, 1, 1, 1, 1, 1] (.n 1175821 1175821 1175821 1 .z .z) .z .z) .z) (.n 255 [1, 1, 1, 1, 1, 1, 1, 1] (.n 1181894 1181894 1181894 1 .z .z) .z .z))))

set_option maxRecDepth 100000 in
private def G : GrpP :=
  (.n 126 [0, 1, 1, 1, 1, 1, 1, 0] (.n 17813 913141 1914995492245 2 .z .z) (.n 64 [0, 0, 0, 0, 0, 0, 1, 0] (.n 606773 845866 59470311225936582294006928819590284090027230922588272412630876424023160217935662837047037531018369488139232031591154107879152574729860203049602348214966963148230762805495975225867453993684898391930134488073984663016241687618325703177863951833355136909074575583857317274214410404368935378816051692526881062913195194820393468135418483718965432908611574726747435774133669095346732284348366592098141032289177798424674061931161619903153003490163416728900782649327496775517699683299054869733197694175160272191237744838548939644448572122505080707784370619657744330900770372492933547770108430066594700002394252279300474514088309952038022501772582028615759402601854431686677842369275887263284356741349376598278006509639605599013021196105843179717608198780382282932390958095190639899685862124859742461467972013583319605 128 (.n 237521 430931 30297471111310352022934040446664741921333348655720789325901281378964863174361671560738458252323948221496794429333366328978862433812158567297932203227748753701072664644995193557111308480045727988118506997388641639740478295961198933920653227667627633767253627971521160468058735330812715878821816949780726235693486401422593790859755182517974665657249211394876689410058748812738739978113234819522447071742118835534295440558423511981405467693204251496593090293724918518739490709962958997799433689510660204523150544880435828350743283466384355086001412369889283903911397728091294033741324945250536749147339091749760125377223968522782119960071796025867356712245788386394884935560160371598811085816127544349857375953318929473349972184528663995234064684963519092200014518795486225102032199964246744663143485395106504657 128 (.n 3056 237511 16698688761526780102851337066314420764252425820680728182956067247869588976021858556288443116627227069070450370176923924468918147729002464621782487617934202965122580065542059306257523122407651822626858298805557172710825468049419254616824644772285284014090110738958469782300745880405590937380505439970077332251466775081259552500192827751278932542368560303993094494592691200741843282030441307142630363366788188555189159619581381315046734598348809220177491946475986393340800129694624451340472760285820288334367494099629828774513891591087205666351936501027325025778401068346777132802141073203082769981979275320665845219515020609953673915301978494087181479005436431955775560565527177431053517289475305616331931280040855579474628895920155987514522673370811752986522902477060043563062524577858961836422977995908582384 128 .z .z) (.n 430988 604306 42486949293215737984273273989059051973901434104132398538770333273198247669053194147567512054295541617930307853435960271333245303085700086488274345839738240225324852457647829458129106948147876033581324683344140902515700468383342775382582681230549889000764096441365240003703653453012514939163259137581746448274260211694687876323889644941510010251061295718428611874708975911583420074390703206533109284233493510268350223705542681321474977540120566469816492544371544985386885275897669256317240194210190172712330114552265083117162771460464826004732833668906979089218477870079810859351756928909009223067730141334142223566900357490839193958058676863778074798995446937142724020786920889875525463588472072078186204229684896789616979480591035097903325782095726695860402220168208380990926891398770561052826773302546961292 128 .z .z)) (.n 1064036 1181626 6886257110669987878978326871940587612592014843177155087468759978624121658545913346941367487081289272442257321064800987948892299092498342410570174620157346171826228439676999658605771127217348645579375932702525097342169256192994049544740510215553385600242067475462806083688315699376749946660201578156179947108158485313091581844557468705466235685458799753781016581763337040763527511393963774447265996255724481434000236676627753001912273168179217964864561573116600479712054474883683091377130847332 78 (.n 846239 1063141 74746267339413752706741625873807793516764154501516098155409633837594794155208590281180146082436284884223801330815669263161429487939234585748081944887553098040238131659492616402856227025296817223173833319681837084295736151891500614452382973838091591910954893419235474595961727308195770236400222911835721607588888317008636971161449366784600849067739432966318405805293509209920741820825124798549136678009762047162896779776558310385314539696638154514242092005154868316888694671793423850760377571422359042349285544431225026750088266856891343660625038334879670220131189685661018950606908063066024387725970265684511148242229811917072208705017950012276303715792535665438206985502033777609811013704912010433358855023851053892073348778040499262680961740202287941055305061657923291003905570720890670444512084496376195487 128 .z .z) .z)) (.n 32 [0, 0, 0, 0, 0, 1, 0, 0] (.n 583571 740438 52057983562519647625374579681466019471275069269271600632199704495190683699253261778578113407132998732555410513364034434924288582751117385175863285756893368937407783444598525283290060053056054775480040822348952485767058700108483501568966690756440878141787954225931857581877951822292254588038457708774305848786683711697095486916006931639246517445350472370492566403784221676389426850013852703509467394134105154240338343079558241820610016573052285766540133031357303546750359416173450045758206024712684497151791330932111184754452392507804288955380756856811723567538812412214236352578630815393155680011688404126976404176477998858428484881008910923474125053629829463751393867420673969897583668056043324595590838358882579564844624278272389236270386778509391011203786996835119368363576902668684551236285168482385454995 128 (.n 186388 372778 26208907426307262895999025425160510117041960359308111815138676388990051231753009928504246877298976381739108288277400544750530693457799635035190668542837073475033412642922138597870806339380911854547036345051102368013202551982349291295062401556173547668996530773986060583473530136081243017033201805779446398973622147072596250624814031568153878415560481825916361582482023160008269010028445888660746943007148636051130293719805445214236168166747148853261561114631822592994195526744603816013949522393277558695898488608101194709099262608909753566107738041146202826132824692619357682846506074570957314034526111225609500412332383109307390311963768845746831607189568145201307710000795600269554361162763628663975877742076209405252458942389505229978868529048605300435661146911662153472325447724188776266067227896392636436 128 (.n 661 185819 13064378700858557697610047246185722389261873519551283594585391527734945981924488225076710785239365289004852291190504771420418961126994334029739004085155545945673687955630149170553747544309456214952618309728446278189647783699531972034724775653839227832231899215766321031341979022983057662005897713610302431626888316802403006783737765631887281184138666576735669884390107637475550111781506284536238025808483262012065521115635208952771524334722471581635582166678917611370045269173228923765942549950484727962446499992498284597133137004006378408076857116753298662708035198135862040528222790969960330847022185886746450468031722403902433605955981082750462746060141252117498610776115182253646915495718924606898670013966048166892219542193000512681612085587475418592428334549487259853267121489241928123447355436347425429 128 .z .z) (.n 375553 581354 40873262822739852957084264333695968307193525131848560777126977890862966631157515530287808095215469312808090130142082745775247902159700550334182454740307573825815723737392527930803263431249927644444451185013822970836574700874954745102983252514486149163781749714093264647993910433904832739268112256336385515396454976502399766664196743571546866777880497950815897306322274120114978619713959750369798174900637545673572347354072384336067681087240708092842075212136639260232101081945159864005895350769515336417371870417360302968071070612681224928951258228210649597701868297767048975590128153015526102487053904594300889131323825580744292811218994565821925299899836783370897895448686833954050105075115770212415108807148797076916346470301914002423160064431730512046572906305726833504514775955238502604749034020558715649 128 .z .z)) (.n 925283 1088518 76530448317083264612478515949349017607515877187549256739950341622135163691515151041709787824363871747315381706389742996968543689330538896271317591681737962690295554663930518225043461110048958908043407966724931213468285746186830238282545836060898655605604514601999626323555004367650690912330659321998181098288443668500043375014964100249183864677052070708120511747691347621131486235258221653281782960633274960249424257107373237669227481387570818140311611093992771852445678029294879794460145052568582527807324859403959242229859187234117613192727507764320667617656307594837486992862593744082389779155362206882323545525678173341683028462287007546727246575429376082193169804531871687581973622158337025795281498991917263395587636473758969580411240305624870558808150837351046872474295769799349684414244122021870837347 128 (.n 741844 923564 64933025334274458248616766874625456550454930053835979758716137860283390928847431227784149186830331532941935196913135787122789141789159753900247873216004385489984196469189692545435876507627541664742643804765749966656412445982687725545394827466048507917947891138930831283604298002509806278165688511256010150436735014616708497896089818779900778531071130561101928037480362917708840077483618054884524177637872635290427184041768812442314015623947005400211999335883372311311278497258380656446674084853640822893223945150132684011998934332781370813971334630712267672458696771627828808699762918679028415911104429161879492578924729286280403127531516396833875627072935802666863967815612614145055439125629196871838979605724602338107845044167041436243947682507714557810453728540681695456072019232919055378899815235156922836 128 .z .z) (.n 1088764 1181278 951253798902775394359389565032481789793256742397993283247961912678299647393768115524474218862312198686860673626757692636720247240850168405592629081249687621840382515327629746783099492633387253616689173026822205795742355219338589346854205948134438969818073307232999905675410031708552885786936958333537778654751985805271105763215080242490518637957894204504440998838497117453104983192201291711140736995099611582939831548 66 .z .z))) g0 g1) (.n 94 [0, 1, 1, 1, 1, 0, 1, 0] (.n 59068 501053 2203654779631101628 3 .z .z) g2 g3)) (.n 192 [0, 0, 0, 0, 0, 0, 1, 1] (.n 510956 1003784 70573053983313361898411052349399567106757817004478640724896452440089605138782899409621931628355243083885282424046293170397816805400071776888992150441763058802243387800479653274240357224601260117783554823540108539684424214396568324788574407079420624164948745831642007902834423410718982089331249022432348629500100105609616869927728654350391593953158531948161339412883733074515318008487955236738645303611401194222390279675877214763942712491736670516810887227551582984744827949911570082196457787261315788861002354823644535875651955852105045175550936086426611825529806112568981250568080922318881349168948144210676350066849356368791080081797707325187170775831248929340475499661780861653843356722415333317668245003552426561273876103115730076315031799283543864803050606561842034253372556969010061445939703788943690732 128 (.n 1091 509081 35791964039123918286680412037909731588528751163774668007918839890583676594884530891626188325638929392920121119056291798073915820393229032437727401017146999095055852675905739934023174096961692827697492567070035199023519788975798789529250249020969281553274948024044745071909466147342279054988844884418340618154005894807926566799484213535739526782892147535530523810316519524298473825272899923563700115457244998871475960046849975633356788531657804820073992286584586102423409581646653433553304629490022076976404249832871397394927786762435851145920754190547285940863339936333495517226878703588859419779020679993889265032153322580079062672470964429229988605836357581528679066220991230533135849339287547399798246425899797951740057603371810331608508140227251630537730852049530087994685544776046959506918131998935483459 128 .z .z) (.n 1003829 1179806 1210837069316464813016793008737993668109596201525394778949420933623315127323700756289869909229765151180971771152005098620579649268750025228514321079775978200522024984231434543985578854264001541638748762964291447330568581073139143151401076336094567556470667527513721642874506259570355056689457301747968358636346411642846992886410101185424351053942050596991226165 57 .z .z)) (.n 158 [0, 1, 1, 1, 1, 0, 0, 1] (.n 41413 95434 200139645381 2 .z .z) g4 g5) (.n 223 [1, 1, 1, 1, 1, 0, 1, 1] (.n 647756 647756 647756 1 .z .z) g6 g7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g0 : g0.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g1 : g1.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g2 : g2.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g3 : g3.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g4 : g4.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g5 : g5.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g6 : g6.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_g7 : g7.allg (rowP (SO.map Prod.fst) ps NE G) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_0 : rowP (SO.map Prod.fst) ps NE G [0, 1, 1, 1, 1, 1, 1, 0] (.n 17813 913141 1914995492245 2 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_1 : rowP (SO.map Prod.fst) ps NE G [0, 0, 0, 0, 0, 0, 1, 0] (.n 606773 845866 59470311225936582294006928819590284090027230922588272412630876424023160217935662837047037531018369488139232031591154107879152574729860203049602348214966963148230762805495975225867453993684898391930134488073984663016241687618325703177863951833355136909074575583857317274214410404368935378816051692526881062913195194820393468135418483718965432908611574726747435774133669095346732284348366592098141032289177798424674061931161619903153003490163416728900782649327496775517699683299054869733197694175160272191237744838548939644448572122505080707784370619657744330900770372492933547770108430066594700002394252279300474514088309952038022501772582028615759402601854431686677842369275887263284356741349376598278006509639605599013021196105843179717608198780382282932390958095190639899685862124859742461467972013583319605 128 (.n 237521 430931 30297471111310352022934040446664741921333348655720789325901281378964863174361671560738458252323948221496794429333366328978862433812158567297932203227748753701072664644995193557111308480045727988118506997388641639740478295961198933920653227667627633767253627971521160468058735330812715878821816949780726235693486401422593790859755182517974665657249211394876689410058748812738739978113234819522447071742118835534295440558423511981405467693204251496593090293724918518739490709962958997799433689510660204523150544880435828350743283466384355086001412369889283903911397728091294033741324945250536749147339091749760125377223968522782119960071796025867356712245788386394884935560160371598811085816127544349857375953318929473349972184528663995234064684963519092200014518795486225102032199964246744663143485395106504657 128 (.n 3056 237511 16698688761526780102851337066314420764252425820680728182956067247869588976021858556288443116627227069070450370176923924468918147729002464621782487617934202965122580065542059306257523122407651822626858298805557172710825468049419254616824644772285284014090110738958469782300745880405590937380505439970077332251466775081259552500192827751278932542368560303993094494592691200741843282030441307142630363366788188555189159619581381315046734598348809220177491946475986393340800129694624451340472760285820288334367494099629828774513891591087205666351936501027325025778401068346777132802141073203082769981979275320665845219515020609953673915301978494087181479005436431955775560565527177431053517289475305616331931280040855579474628895920155987514522673370811752986522902477060043563062524577858961836422977995908582384 128 .z .z) (.n 430988 604306 42486949293215737984273273989059051973901434104132398538770333273198247669053194147567512054295541617930307853435960271333245303085700086488274345839738240225324852457647829458129106948147876033581324683344140902515700468383342775382582681230549889000764096441365240003703653453012514939163259137581746448274260211694687876323889644941510010251061295718428611874708975911583420074390703206533109284233493510268350223705542681321474977540120566469816492544371544985386885275897669256317240194210190172712330114552265083117162771460464826004732833668906979089218477870079810859351756928909009223067730141334142223566900357490839193958058676863778074798995446937142724020786920889875525463588472072078186204229684896789616979480591035097903325782095726695860402220168208380990926891398770561052826773302546961292 128 .z .z)) (.n 1064036 1181626 6886257110669987878978326871940587612592014843177155087468759978624121658545913346941367487081289272442257321064800987948892299092498342410570174620157346171826228439676999658605771127217348645579375932702525097342169256192994049544740510215553385600242067475462806083688315699376749946660201578156179947108158485313091581844557468705466235685458799753781016581763337040763527511393963774447265996255724481434000236676627753001912273168179217964864561573116600479712054474883683091377130847332 78 (.n 846239 1063141 74746267339413752706741625873807793516764154501516098155409633837594794155208590281180146082436284884223801330815669263161429487939234585748081944887553098040238131659492616402856227025296817223173833319681837084295736151891500614452382973838091591910954893419235474595961727308195770236400222911835721607588888317008636971161449366784600849067739432966318405805293509209920741820825124798549136678009762047162896779776558310385314539696638154514242092005154868316888694671793423850760377571422359042349285544431225026750088266856891343660625038334879670220131189685661018950606908063066024387725970265684511148242229811917072208705017950012276303715792535665438206985502033777609811013704912010433358855023851053892073348778040499262680961740202287941055305061657923291003905570720890670444512084496376195487 128 .z .z) .z)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_2 : rowP (SO.map Prod.fst) ps NE G [0, 0, 0, 0, 0, 1, 0, 0] (.n 583571 740438 52057983562519647625374579681466019471275069269271600632199704495190683699253261778578113407132998732555410513364034434924288582751117385175863285756893368937407783444598525283290060053056054775480040822348952485767058700108483501568966690756440878141787954225931857581877951822292254588038457708774305848786683711697095486916006931639246517445350472370492566403784221676389426850013852703509467394134105154240338343079558241820610016573052285766540133031357303546750359416173450045758206024712684497151791330932111184754452392507804288955380756856811723567538812412214236352578630815393155680011688404126976404176477998858428484881008910923474125053629829463751393867420673969897583668056043324595590838358882579564844624278272389236270386778509391011203786996835119368363576902668684551236285168482385454995 128 (.n 186388 372778 26208907426307262895999025425160510117041960359308111815138676388990051231753009928504246877298976381739108288277400544750530693457799635035190668542837073475033412642922138597870806339380911854547036345051102368013202551982349291295062401556173547668996530773986060583473530136081243017033201805779446398973622147072596250624814031568153878415560481825916361582482023160008269010028445888660746943007148636051130293719805445214236168166747148853261561114631822592994195526744603816013949522393277558695898488608101194709099262608909753566107738041146202826132824692619357682846506074570957314034526111225609500412332383109307390311963768845746831607189568145201307710000795600269554361162763628663975877742076209405252458942389505229978868529048605300435661146911662153472325447724188776266067227896392636436 128 (.n 661 185819 13064378700858557697610047246185722389261873519551283594585391527734945981924488225076710785239365289004852291190504771420418961126994334029739004085155545945673687955630149170553747544309456214952618309728446278189647783699531972034724775653839227832231899215766321031341979022983057662005897713610302431626888316802403006783737765631887281184138666576735669884390107637475550111781506284536238025808483262012065521115635208952771524334722471581635582166678917611370045269173228923765942549950484727962446499992498284597133137004006378408076857116753298662708035198135862040528222790969960330847022185886746450468031722403902433605955981082750462746060141252117498610776115182253646915495718924606898670013966048166892219542193000512681612085587475418592428334549487259853267121489241928123447355436347425429 128 .z .z) (.n 375553 581354 40873262822739852957084264333695968307193525131848560777126977890862966631157515530287808095215469312808090130142082745775247902159700550334182454740307573825815723737392527930803263431249927644444451185013822970836574700874954745102983252514486149163781749714093264647993910433904832739268112256336385515396454976502399766664196743571546866777880497950815897306322274120114978619713959750369798174900637545673572347354072384336067681087240708092842075212136639260232101081945159864005895350769515336417371870417360302968071070612681224928951258228210649597701868297767048975590128153015526102487053904594300889131323825580744292811218994565821925299899836783370897895448686833954050105075115770212415108807148797076916346470301914002423160064431730512046572906305726833504514775955238502604749034020558715649 128 .z .z)) (.n 925283 1088518 76530448317083264612478515949349017607515877187549256739950341622135163691515151041709787824363871747315381706389742996968543689330538896271317591681737962690295554663930518225043461110048958908043407966724931213468285746186830238282545836060898655605604514601999626323555004367650690912330659321998181098288443668500043375014964100249183864677052070708120511747691347621131486235258221653281782960633274960249424257107373237669227481387570818140311611093992771852445678029294879794460145052568582527807324859403959242229859187234117613192727507764320667617656307594837486992862593744082389779155362206882323545525678173341683028462287007546727246575429376082193169804531871687581973622158337025795281498991917263395587636473758969580411240305624870558808150837351046872474295769799349684414244122021870837347 128 (.n 741844 923564 64933025334274458248616766874625456550454930053835979758716137860283390928847431227784149186830331532941935196913135787122789141789159753900247873216004385489984196469189692545435876507627541664742643804765749966656412445982687725545394827466048507917947891138930831283604298002509806278165688511256010150436735014616708497896089818779900778531071130561101928037480362917708840077483618054884524177637872635290427184041768812442314015623947005400211999335883372311311278497258380656446674084853640822893223945150132684011998934332781370813971334630712267672458696771627828808699762918679028415911104429161879492578924729286280403127531516396833875627072935802666863967815612614145055439125629196871838979605724602338107845044167041436243947682507714557810453728540681695456072019232919055378899815235156922836 128 .z .z) (.n 1088764 1181278 951253798902775394359389565032481789793256742397993283247961912678299647393768115524474218862312198686860673626757692636720247240850168405592629081249687621840382515327629746783099492633387253616689173026822205795742355219338589346854205948134438969818073307232999905675410031708552885786936958333537778654751985805271105763215080242490518637957894204504440998838497117453104983192201291711140736995099611582939831548 66 .z .z))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_3 : rowP (SO.map Prod.fst) ps NE G [0, 1, 1, 1, 1, 0, 1, 0] (.n 59068 501053 2203654779631101628 3 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_4 : rowP (SO.map Prod.fst) ps NE G [0, 0, 0, 0, 0, 0, 1, 1] (.n 510956 1003784 70573053983313361898411052349399567106757817004478640724896452440089605138782899409621931628355243083885282424046293170397816805400071776888992150441763058802243387800479653274240357224601260117783554823540108539684424214396568324788574407079420624164948745831642007902834423410718982089331249022432348629500100105609616869927728654350391593953158531948161339412883733074515318008487955236738645303611401194222390279675877214763942712491736670516810887227551582984744827949911570082196457787261315788861002354823644535875651955852105045175550936086426611825529806112568981250568080922318881349168948144210676350066849356368791080081797707325187170775831248929340475499661780861653843356722415333317668245003552426561273876103115730076315031799283543864803050606561842034253372556969010061445939703788943690732 128 (.n 1091 509081 35791964039123918286680412037909731588528751163774668007918839890583676594884530891626188325638929392920121119056291798073915820393229032437727401017146999095055852675905739934023174096961692827697492567070035199023519788975798789529250249020969281553274948024044745071909466147342279054988844884418340618154005894807926566799484213535739526782892147535530523810316519524298473825272899923563700115457244998871475960046849975633356788531657804820073992286584586102423409581646653433553304629490022076976404249832871397394927786762435851145920754190547285940863339936333495517226878703588859419779020679993889265032153322580079062672470964429229988605836357581528679066220991230533135849339287547399798246425899797951740057603371810331608508140227251630537730852049530087994685544776046959506918131998935483459 128 .z .z) (.n 1003829 1179806 1210837069316464813016793008737993668109596201525394778949420933623315127323700756289869909229765151180971771152005098620579649268750025228514321079775978200522024984231434543985578854264001541638748762964291447330568581073139143151401076336094567556470667527513721642874506259570355056689457301747968358636346411642846992886410101185424351053942050596991226165 57 .z .z)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_5 : rowP (SO.map Prod.fst) ps NE G [0, 1, 1, 1, 1, 0, 0, 1] (.n 41413 95434 200139645381 2 .z .z) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r_6 : rowP (SO.map Prod.fst) ps NE G [1, 1, 1, 1, 1, 0, 1, 1] (.n 647756 647756 647756 1 .z .z) = true := by decide +kernel

private theorem hrows : G.allg (rowP (SO.map Prod.fst) ps NE G) = true :=
  (GrpP.allg_of r_0 (GrpP.allg_of r_1 (GrpP.allg_of r_2 c_g0 c_g1) (GrpP.allg_of r_3 c_g2 c_g3)) (GrpP.allg_of r_4 (GrpP.allg_of r_5 c_g4 c_g5) (GrpP.allg_of r_6 c_g6 c_g7)))

private theorem hord : ordOK 31 SO = true := by decide +kernel

private theorem hSb : ∀ ℓ ∈ SO.map Prod.fst, 2 ≤ ℓ ∧ ℓ < 2 ^ (253 - 1) := by decide +kernel

private theorem hTp : TL.prod = 2 ^ 253 + 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hinit : initP ps NE total G = true := by decide +kernel

private theorem hnd : ps.Nodup := by decide

/-- No squarefree fixed point has 253 prime factors. -/
theorem family {n : ℕ} (hs : Squarefree n) (h : n.primeFactors.card = 253) :
    OeisA245211.a n ≠ n :=
  fixed_point_impossibleC (by decide) hSb TL (certified (by decide)) hTp rfl
    (obstructionP2 31 8 (by norm_num) (by norm_num) ps NE G SO (certified (by decide)) hnd hord
      hinit hrows) hs h

end Case253


end BlockKG1

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H4_R1.H1 := by
  intro n hs h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h
  · exact BlockKG1.Case203.family hs h
  · exact BlockKG1.Case217.family hs h
  · exact BlockKG1.Case219.family hs h
  · exact BlockKG1.Case237.family hs h
  · exact BlockKG1.Case253.family hs h
