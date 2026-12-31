import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1
import Mathlib
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Squarefree fixed points with 209, 215, 221, 235, 259, 265 or 299 prime factors

For each of these seven counts `r`, the product `2^r + 1` has at most seven
distinct prime factors, certified below by Lucas primality certificates:

* 209: 3, 419, 683, 174763, 3410623284654639440707, 1607792018780394024095514317003
* 215: 3, 11, 9084611, 2932031007403, 59904608378705661377430182608711698924130721
* 221: 3, 443, 2731, 43691, 4714692062809, 4507513575406446515845401458366741487526913
* 235: 3, 11, 283, 165768537521, 328006342451, 461797907949997211, 235457374510092115086834691
* 259: 3, 43, 1777, 25781083, 1456235596904319041738812533139, 107636344217840413139193500838915409
* 265: 3, 11, 107, 28059810762433, 593783678966863030035641, 1007715965875748226745472989687556259131
* 299: 3, 2393, 2731, 2796203, 834490119087067, 22263485343435683412693923533443917032613157943146077977190561

By pigeonhole on `k + 1` disjoint blocks of length `L` (`L = 17` for the six
counts using moduli 3, 5, 11, 13, 19; `L = 27` for 235 using moduli 3, 5, 11,
13, 19, 29), some block carries only unit multipliers. Since 2 is a primitive
root modulo each prime in the modulus set, a nonzero unit walk of length `L`
must start that block at minus one in every coordinate. Tracking the bitmask
of unused prime factors together with the packed residue tuple, the kernel
checks that each reachable table of binary search trees is closed under all
submask transitions and never returns to minus one with mask zero.

The cycle extraction, prime-token allocation, Lucas primality verifier and
block-table argument are adapted from the merged proofs `.H4.R2.H1` (119
factors, by @n1stal, PR #175486), `.H4.R1.H1` (209 and 221 factors),
`.H4.R1.H2.R1.H1` (145, 159 and 215 factors) and `.H4.R3.H2` (141 factors)
in this reduction tree, together with the cycle argument of `.H4.R2`.
-/

namespace CountsSeven

open Finset Function
open OMA.R_OeisA245211_conjecture_R2
  (baseProduct_lt large_prime squarefree_fixed_point_product)

section FiniteProducts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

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

def Q5 : Finset ℕ := {3, 5, 11, 13, 19}
def Q6 : Finset ℕ := {3, 5, 11, 13, 19, 29}

def MultiplierTest (Q : Finset ℕ) (r : ℕ) [NeZero r] : Prop :=
  ∀ d : Fin r → ℕ, (∏ i, d i) = 2 ^ r + 1 →
    (∀ q ∈ Q, ∃ x : Fin r → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i + 1) + 1 = (d i : ZMod q) * x i)) → False

private theorem fixed_point_impossible {Q : Finset ℕ} {n r : ℕ} [NeZero r] (hr : 6 ≤ r)
    (hQp : ∀ q ∈ Q, q.Prime ∧ q < 2 ^ 5)
    (test : MultiplierTest Q r) (hs : Squarefree n) (hcard : n.primeFactors.card = r) :
    OeisA245211.a n ≠ n := by
  intro ha
  obtain ⟨p, d, hp, hrec, hd⟩ := squarefree_cycle hs ha hcard (by omega)
  apply test d hd
  intro q hq
  obtain ⟨primeQ, hqlt⟩ := hQp q hq
  have boundQ : q < 2 ^ (r - 1) :=
    hqlt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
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

private theorem Q5_valid : ∀ q ∈ Q5, q.Prime ∧ q < 2 ^ 5 := by
  intro q hq
  simp only [Q5, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem Q6_valid : ∀ q ∈ Q6, q.Prime ∧ q < 2 ^ 5 := by
  intro q hq
  simp only [Q6, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- Lucas primality certificate verifier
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
  ⟨419, 2, [2, 11, 19]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨174763, 17, [2, 3, 3, 7, 19, 73]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨3331, 3, [2, 3, 3, 5, 37]⟩,
  ⟨9901, 2, [2, 2, 3, 3, 5, 5, 11]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨911, 17, [2, 5, 7, 13]⟩,
  ⟨1823, 5, [2, 911]⟩,
  ⟨25523, 2, [2, 7, 1823]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨4049, 3, [2, 2, 2, 2, 11, 23]⟩,
  ⟨3231103, 3, [2, 3, 7, 19, 4049]⟩,
  ⟨3410623284654639440707, 5, [2, 3, 11, 19, 3331, 9901, 25523, 3231103]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨1567, 3, [2, 3, 3, 3, 29]⟩,
  ⟨1203457, 10, [2, 2, 2, 2, 2, 2, 2, 2, 3, 1567]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨239, 7, [2, 7, 17]⟩,
  ⟨479, 13, [2, 239]⟩,
  ⟨89683171, 2, [2, 3, 5, 79, 79, 479]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨8669, 2, [2, 2, 11, 197]⟩,
  ⟨20828694217, 10, [2, 2, 2, 3, 11, 19, 479, 8669]⟩,
  ⟨1607792018780394024095514317003, 7, [2, 11, 19, 29, 59, 1203457, 89683171, 20828694217]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨571, 3, [2, 3, 5, 19]⟩,
  ⟨9084611, 6, [2, 5, 37, 43, 571]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨337, 10, [2, 2, 2, 2, 3, 7]⟩,
  ⟨5419, 3, [2, 3, 3, 7, 43]⟩,
  ⟨2932031007403, 3, [2, 3, 7, 7, 43, 127, 337, 5419]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨601, 7, [2, 2, 2, 3, 5, 5]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩,
  ⟨1229, 2, [2, 2, 307]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨641, 3, [2, 2, 2, 2, 2, 2, 2, 5]⟩,
  ⟨2012741, 7, [2, 2, 5, 157, 641]⟩,
  ⟨4424004719, 7, [2, 7, 157, 2012741]⟩,
  ⟨1043923545532993, 5, [2, 2, 2, 2, 2, 2, 3, 1229, 4424004719]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨1543, 5, [2, 3, 257]⟩,
  ⟨757, 2, [2, 2, 3, 3, 3, 7]⟩,
  ⟨18169, 11, [2, 2, 2, 3, 757]⟩,
  ⟨661, 2, [2, 2, 3, 5, 11]⟩,
  ⟨89897, 3, [2, 2, 2, 17, 661]⟩,
  ⟨217900075680453541, 13, [2, 2, 3, 5, 11, 131, 1543, 18169, 89897]⟩,
  ⟨71907024974549668531, 2, [2, 3, 5, 11, 217900075680453541]⟩,
  ⟨59904608378705661377430182608711698924130721, 3, [2, 2, 2, 2, 2, 5, 43, 193, 601, 1043923545532993, 71907024974549668531]⟩,
  ⟨443, 2, [2, 13, 17]⟩,
  ⟨2731, 3, [2, 3, 5, 7, 13]⟩,
  ⟨43691, 6, [2, 5, 17, 257]⟩,
  ⟨317, 2, [2, 2, 79]⟩,
  ⟨509, 2, [2, 2, 127]⟩,
  ⟨787, 2, [2, 3, 131]⟩,
  ⟨4714692062809, 23, [2, 2, 2, 3, 7, 13, 17, 317, 509, 787]⟩,
  ⟨211, 2, [2, 3, 5, 7]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨10529, 3, [2, 2, 2, 2, 2, 7, 47]⟩,
  ⟨19604999, 13, [2, 7, 7, 19, 10529]⟩,
  ⟨33093238313, 3, [2, 2, 2, 211, 19604999]⟩,
  ⟨198559429879, 3, [2, 3, 33093238313]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨2797, 2, [2, 2, 3, 233]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨91291, 2, [2, 3, 5, 17, 179]⟩,
  ⟨547747, 2, [2, 3, 91291]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨27064603, 2, [2, 3, 3, 61, 157, 157]⟩,
  ⟨30517710531268447073, 3, [2, 2, 2, 2, 2, 23, 2797, 547747, 27064603]⟩,
  ⟨224915526615448454928011, 2, [2, 5, 11, 67, 30517710531268447073]⟩,
  ⟨100312324870490010897892907, 2, [2, 223, 224915526615448454928011]⟩,
  ⟨4507513575406446515845401458366741487526913, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 17, 198559429879, 100312324870490010897892907]⟩,
  ⟨283, 3, [2, 3, 47]⟩,
  ⟨2887, 5, [2, 3, 13, 37]⟩,
  ⟨15271, 11, [2, 3, 5, 509]⟩,
  ⟨165768537521, 3, [2, 2, 2, 2, 5, 47, 2887, 15271]⟩,
  ⟨1151, 17, [2, 5, 5, 23]⟩,
  ⟨421, 2, [2, 2, 3, 5, 7]⟩,
  ⟨6737, 3, [2, 2, 2, 2, 421]⟩,
  ⟨139577167, 3, [2, 3, 3, 1151, 6737]⟩,
  ⟨328006342451, 6, [2, 5, 5, 47, 139577167]⟩,
  ⟨773, 2, [2, 2, 193]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨4241, 3, [2, 2, 2, 2, 5, 53]⟩,
  ⟨161159, 11, [2, 19, 4241]⟩,
  ⟨5851, 2, [2, 3, 3, 5, 5, 13]⟩,
  ⟨7887149, 2, [2, 2, 337, 5851]⟩,
  ⟨461797907949997211, 6, [2, 5, 47, 773, 161159, 7887149]⟩,
  ⟨3889, 11, [2, 2, 2, 2, 3, 3, 3, 3, 3]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨52691, 2, [2, 5, 11, 479]⟩,
  ⟨440391379, 2, [2, 3, 7, 199, 52691]⟩,
  ⟨647, 5, [2, 17, 19]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨270071, 7, [2, 5, 113, 239]⟩,
  ⟨1048415623, 13, [2, 3, 647, 270071]⟩,
  ⟨235457374510092115086834691, 10, [2, 3, 3, 5, 31, 47, 3889, 440391379, 1048415623]⟩,
  ⟨1777, 5, [2, 2, 2, 2, 3, 37]⟩,
  ⟨116131, 2, [2, 3, 5, 7, 7, 79]⟩,
  ⟨25781083, 5, [2, 3, 37, 116131]⟩,
  ⟨1223, 5, [2, 13, 47]⟩,
  ⟨44029, 6, [2, 2, 3, 3, 1223]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨97547, 2, [2, 17, 19, 151]⟩,
  ⟨373, 2, [2, 2, 3, 31]⟩,
  ⟨725113, 5, [2, 2, 2, 3, 3, 3, 3, 3, 373]⟩,
  ⟨2377, 5, [2, 2, 2, 3, 3, 3, 11]⟩,
  ⟨736871, 7, [2, 5, 31, 2377]⟩,
  ⟨1473743, 5, [2, 736871]⟩,
  ⟨79582123, 2, [2, 3, 3, 3, 1473743]⟩,
  ⟨1456235596904319041738812533139, 3, [2, 3, 7, 19, 37, 199, 44029, 97547, 725113, 79582123]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨2399, 11, [2, 11, 109]⟩,
  ⟨367, 6, [2, 3, 61]⟩,
  ⟨27893, 2, [2, 2, 19, 367]⟩,
  ⟨55228141, 7, [2, 2, 3, 3, 5, 11, 27893]⟩,
  ⟨2319581923, 2, [2, 3, 7, 55228141]⟩,
  ⟨311, 17, [2, 5, 31]⟩,
  ⟨8087, 5, [2, 13, 311]⟩,
  ⟨523, 2, [2, 3, 3, 29]⟩,
  ⟨4639, 3, [2, 3, 773]⟩,
  ⟨9704789, 2, [2, 2, 523, 4639]⟩,
  ⟨184434177311051, 6, [2, 5, 5, 47, 8087, 9704789]⟩,
  ⟨5133722204089087772772877, 2, [2, 2, 3, 2319581923, 184434177311051]⟩,
  ⟨107636344217840413139193500838915409, 53, [2, 2, 2, 2, 3, 7, 19, 37, 37, 2399, 5133722204089087772772877]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨1097, 3, [2, 2, 2, 137]⟩,
  ⟨67254877, 2, [2, 2, 3, 3, 13, 131, 1097]⟩,
  ⟨28059810762433, 5, [2, 2, 2, 2, 2, 2, 3, 41, 53, 67254877]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨2557, 2, [2, 2, 3, 3, 71]⟩,
  ⟨3457, 7, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨1583, 5, [2, 7, 113]⟩,
  ⟨151969, 7, [2, 2, 2, 2, 2, 3, 1583]⟩,
  ⟨2621, 2, [2, 2, 5, 131]⟩,
  ⟨5635151, 7, [2, 5, 5, 43, 2621]⟩,
  ⟨593783678966863030035641, 3, [2, 2, 2, 5, 37, 53, 2557, 3457, 151969, 5635151]⟩,
  ⟨7329169, 19, [2, 2, 2, 2, 3, 3, 7, 11, 661]⟩,
  ⟨131925043, 2, [2, 3, 3, 7329169]⟩,
  ⟨25561, 11, [2, 2, 2, 3, 3, 5, 71]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨4933, 2, [2, 2, 3, 3, 137]⟩,
  ⟨29599, 13, [2, 3, 4933]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨635917, 5, [2, 2, 3, 197, 269]⟩,
  ⟨2898666121583, 5, [2, 7, 11, 29599, 635917]⟩,
  ⟨102978012635357659, 2, [2, 3, 31, 191, 2898666121583]⟩,
  ⟨62816587707568171991, 13, [2, 5, 61, 102978012635357659]⟩,
  ⟨211946433387895805842577533, 5, [2, 2, 3, 11, 25561, 62816587707568171991]⟩,
  ⟨7206178735188457398647636123, 2, [2, 17, 211946433387895805842577533]⟩,
  ⟨14412357470376914797295272247, 5, [2, 7206178735188457398647636123]⟩,
  ⟨1007715965875748226745472989687556259131, 10, [2, 5, 53, 131925043, 14412357470376914797295272247]⟩,
  ⟨2393, 3, [2, 2, 2, 13, 23]⟩,
  ⟨2796203, 5, [2, 23, 89, 683]⟩,
  ⟨4447, 3, [2, 3, 3, 13, 19]⟩,
  ⟨1049, 3, [2, 2, 2, 131]⟩,
  ⟨593, 3, [2, 2, 2, 2, 37]⟩,
  ⟨1187, 2, [2, 593]⟩,
  ⟨16619, 2, [2, 7, 1187]⟩,
  ⟨104599987, 2, [2, 3, 1049, 16619]⟩,
  ⟨834490119087067, 5, [2, 3, 13, 23, 4447, 104599987]⟩,
  ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨2273, 3, [2, 2, 2, 2, 2, 71]⟩,
  ⟨10093, 2, [2, 2, 3, 29, 29]⟩,
  ⟨17321, 3, [2, 2, 2, 5, 433]⟩,
  ⟨6091, 7, [2, 3, 5, 7, 29]⟩,
  ⟨9635963, 2, [2, 7, 113, 6091]⟩,
  ⟨208903749939098359960627, 2, [2, 3, 3, 7, 433, 2273, 10093, 17321, 9635963]⟩,
  ⟨677, 2, [2, 2, 13, 13]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨719, 11, [2, 359]⟩,
  ⟨2459, 2, [2, 1229]⟩,
  ⟨1297, 10, [2, 2, 2, 2, 3, 3, 3, 3]⟩,
  ⟨5189, 2, [2, 2, 1297]⟩,
  ⟨6481953509, 2, [2, 2, 127, 2459, 5189]⟩,
  ⟨1399, 13, [2, 3, 233]⟩,
  ⟨659, 2, [2, 7, 47]⟩,
  ⟨4282183, 3, [2, 3, 3, 19, 19, 659]⟩,
  ⟨1893084589373, 2, [2, 2, 79, 1399, 4282183]⟩,
  ⟨40862051368744071061323811, 3, [2, 3, 3, 5, 37, 6481953509, 1893084589373]⟩,
  ⟨2227695087565244669346594167944817, 3, [2, 2, 2, 2, 7, 677, 719, 40862051368744071061323811]⟩,
  ⟨22263485343435683412693923533443917032613157943146077977190561, 15, [2, 2, 2, 2, 2, 5, 13, 23, 208903749939098359960627, 2227695087565244669346594167944817]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem certificates_valid : checkAll certificates [] = true := by decide +kernel

theorem certified {factors : List ℕ}
    (h : factors.all (fun p => (certificates.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound certificates [] (by simp) certificates_valid
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)

def tokenMultiplier {ι : Type*} [DecidableEq ι] (L : List ℕ)
    (pos : Fin L.length → ι) (i : ι) : ℕ :=
  ∏ j : Fin L.length, if pos j = i then L[j] else 1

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

namespace Engine

inductive NTree where
  | nil
  | leaf (v : ℕ)
  | node (p : ℕ) (l r : NTree)

def NTree.mem : NTree → ℕ → Bool
  | .nil, _ => false
  | .leaf c, x => x == c
  | .node p l r, x => if x < p then l.mem x else r.mem x

def NTree.all (f : ℕ → Bool) : NTree → Bool
  | .nil => true
  | .leaf c => f c
  | .node _ l r => l.all f && r.all f

theorem NTree.all_of_mem {f : ℕ → Bool} : ∀ (t : NTree) (x : ℕ),
    t.all f = true → t.mem x = true → f x = true
  | .nil, _, _, hm => by simp [NTree.mem] at hm
  | .leaf c, x, ha, hm => by
      simp only [NTree.mem, beq_iff_eq] at hm
      simpa [NTree.all, hm] using ha
  | .node p l r, x, ha, hm => by
      simp only [NTree.all, Bool.and_eq_true] at ha
      simp only [NTree.mem] at hm
      split at hm
      · exact NTree.all_of_mem l x ha.1 hm
      · exact NTree.all_of_mem r x ha.2 hm

theorem split_range {P : ℕ → Prop} (a b c : ℕ)
    (h1 : ∀ m, a ≤ m → m < b → P m) (h2 : ∀ m, b ≤ m → m < c → P m) :
    ∀ m, a ≤ m → m < c → P m := fun m ha hc =>
  if h : m < b then h1 m ha h else h2 m (by omega) hc

theorem single_range {P : ℕ → Prop} (a : ℕ) (h : P a) :
    ∀ m, a ≤ m → m < a + 1 → P m := fun m ha hc => by
  have hm : m = a := by omega
  rwa [hm]

def encode : {k : ℕ} → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * encode (fun i => f i.succ)

theorem encode_lt : ∀ {k : ℕ} (f : Fin k → Bool), encode f < 2 ^ k
  | 0, _ => by simp [encode]
  | k + 1, f => by
      have ih := encode_lt (fun i : Fin k => f i.succ)
      simp only [encode, pow_succ]
      cases f 0 <;> simp <;> omega

theorem encode_true : ∀ (k : ℕ), encode (fun _ : Fin k => true) = 2 ^ k - 1
  | 0 => rfl
  | k + 1 => by
      simp only [encode, ite_true, encode_true k, pow_succ]
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega

theorem encode_false : ∀ (k : ℕ), encode (fun _ : Fin k => false) = 0
  | 0 => rfl
  | k + 1 => by simp [encode, encode_false k]

theorem encode_le : ∀ {k : ℕ} (u m : Fin k → Bool),
    (∀ i, u i = true → m i = true) → encode u ≤ encode m
  | 0, _, _, _ => le_rfl
  | k + 1, u, m, h => by
      have ih := encode_le (fun i : Fin k => u i.succ) (fun i => m i.succ)
        (fun i hi => h i.succ hi)
      have h0 := h 0
      simp only [encode]
      cases hm0 : m 0 <;> cases hu0 : u 0
      · simp; omega
      · exact absurd (h0 hu0) (by simp [hm0])
      · simp; omega
      · simp; omega

def submasks : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | k + 1, m =>
    let rest := submasks k (m / 2)
    if m % 2 = 1 then rest.map (2 * ·) ++ rest.map (2 * · + 1)
    else rest.map (2 * ·)

theorem encode_sub_mem : ∀ {k : ℕ} (u m : Fin k → Bool),
    (∀ i, u i = true → m i = true) → encode u ∈ submasks k (encode m)
  | 0, _, _, _ => by simp [encode, submasks]
  | k + 1, u, m, h => by
      have ih := encode_sub_mem (fun i : Fin k => u i.succ) (fun i => m i.succ)
        (fun i hi => h i.succ hi)
      have h0 := h 0
      simp only [encode, submasks]
      by_cases hm0 : m 0 = true <;> by_cases hu0 : u 0 = true
      · simp only [if_pos hm0, if_pos hu0]
        have hmod : (1 + 2 * encode fun i => m i.succ) % 2 = 1 := by omega
        have hdiv : (1 + 2 * encode fun i => m i.succ) / 2 = encode fun i => m i.succ := by omega
        simp only [hmod, ite_true, hdiv, List.mem_append, List.mem_map]
        exact Or.inr ⟨_, ih, by omega⟩
      · simp only [if_pos hm0, if_neg hu0, zero_add]
        have hmod : (1 + 2 * encode fun i => m i.succ) % 2 = 1 := by omega
        have hdiv : (1 + 2 * encode fun i => m i.succ) / 2 = encode fun i => m i.succ := by omega
        simp only [hmod, ite_true, hdiv, List.mem_append, List.mem_map]
        exact Or.inl ⟨_, ih, rfl⟩
      · exact absurd (h0 hu0) hm0
      · simp only [if_neg hm0, if_neg hu0, zero_add]
        have hmod : (2 * encode fun i => m i.succ) % 2 = 0 := by omega
        have hdiv : (2 * encode fun i => m i.succ) / 2 = encode fun i => m i.succ := by omega
        simp only [hmod, zero_ne_one, ite_false, hdiv, List.mem_map]
        exact ⟨_, ih, rfl⟩

theorem encode_sdiff : ∀ {k : ℕ} (u m : Fin k → Bool),
    (∀ i, u i = true → m i = true) →
    encode (fun i => m i && !u i) = encode m - encode u
  | 0, _, _, _ => rfl
  | k + 1, u, m, h => by
      have ih := encode_sdiff (fun i : Fin k => u i.succ) (fun i => m i.succ)
        (fun i hi => h i.succ hi)
      have hle := encode_le (fun i : Fin k => u i.succ) (fun i => m i.succ)
        (fun i hi => h i.succ hi)
      have h0 := h 0
      simp only [encode]
      by_cases hm0 : m 0 = true <;> by_cases hu0 : u 0 = true
      · simp only [hm0, hu0, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, ih]
        omega
      · have huf : u 0 = false := Bool.eq_false_iff.mpr hu0
        simp only [hm0, huf, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_true, ite_false, ih]
        omega
      · exact absurd (h0 hu0) hm0
      · have hmf : m 0 = false := Bool.eq_false_iff.mpr hm0
        have huf : u 0 = false := Bool.eq_false_iff.mpr hu0
        simp only [hmf, huf, Bool.false_and, Bool.false_eq_true, ite_false, ih]
        omega

def maskMod (q : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 1 % q
  | p :: ps, u => (if u % 2 = 1 then p % q else 1) * maskMod q ps (u / 2) % q

theorem maskMod_encode (q : ℕ) : ∀ (ps : List ℕ) (u : Fin ps.length → Bool),
    ((∏ l : Fin ps.length, if u l then ps[l] else 1 : ℕ) : ZMod q) =
      (maskMod q ps (encode u) : ZMod q)
  | [], _ => by simp [maskMod]
  | p :: ps, u => by
      change ((∏ l : Fin (ps.length + 1), if u l then (p :: ps)[l.val] else 1 : ℕ) : ZMod q) =
        (maskMod q (p :: ps) (encode (k := ps.length + 1) u) : ZMod q)
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, encode, maskMod]
      have ih : ((∏ x : Fin ps.length, if u x.succ = true then ps[x.val] else 1 : ℕ) : ZMod q) =
          (maskMod q ps (encode fun i : Fin ps.length => u i.succ) : ZMod q) :=
        maskMod_encode q ps (fun i : Fin ps.length => u i.succ)
      by_cases hu0 : u 0 = true
      · simp only [if_pos hu0]
        have hmod : (1 + 2 * encode fun i => u i.succ) % 2 = 1 := by omega
        have hdiv : (1 + 2 * encode fun i => u i.succ) / 2 = encode fun i => u i.succ := by omega
        simp only [hmod, ite_true, hdiv]
        rw [Nat.cast_mul, ih, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod]
      · simp only [if_neg hu0, one_mul, zero_add]
        have hmod : (2 * encode fun i => u i.succ) % 2 = 0 := by omega
        have hdiv : (2 * encode fun i => u i.succ) / 2 = encode fun i => u i.succ := by omega
        simp only [hmod, zero_ne_one, ite_false, one_mul, hdiv]
        rw [ih, ZMod.natCast_mod]

theorem zmod_step_val {q : ℕ} [NeZero q] (inv2 : ℕ)
    (hinv : (2 * inv2 : ZMod q) = 1) (hq : 1 ≤ q)
    (d : ℕ) (x y : ZMod q) (heq : 2 * y + 1 = (d : ZMod q) * x) :
    y.val = (d * x.val + (q - 1)) * inv2 % q := by
  have hq1 : ((q - 1 : ℕ) : ZMod q) = -1 := by
    have hcast : ((q - 1 : ℕ) : ZMod q) + ((1 : ℕ) : ZMod q) = (q : ZMod q) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hq]
    simp only [Nat.cast_one, ZMod.natCast_self] at hcast
    linear_combination hcast
  have hy : y = (((d * x.val + (q - 1)) * inv2 : ℕ) : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val, hq1]
    have h2 : (2 : ZMod q) * y = (d : ZMod q) * x + (-1) := by linear_combination heq
    calc y = 1 * y := (one_mul y).symm
      _ = (2 * inv2 : ZMod q) * y := by rw [hinv]
      _ = (2 * y) * inv2 := by ring
      _ = ((d : ZMod q) * x + (-1)) * inv2 := by rw [h2]
  rw [hy, ZMod.val_natCast]

def runN (q inv2 : ℕ) : ℕ → ℕ → Bool
  | 0, x => x != 0
  | k + 1, x => x != 0 && runN q inv2 k ((x + (q - 1)) * inv2 % q)

theorem quietBlock_gen {r k L B : ℕ} (pos : Fin k → Fin r) (hk : k < B) :
    ∃ t : ℕ, t < B ∧ ∀ j : Fin k, (pos j).val / L ≠ t := by
  let used := Finset.univ.image (fun i : Fin k => (pos i).val / L)
  have size : used.card ≤ k := (Finset.card_image_le.trans (by simp))
  by_contra! h
  have sub : Finset.range B ⊆ used := by
    intro t ht
    obtain ⟨j, hj⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have := Finset.card_le_card sub
  simp at this
  omega

theorem encode_pos_of_true {k : ℕ} (f : Fin k → Bool) (l : Fin k) (hl : f l = true) :
    0 < encode f := by
  induction k with
  | zero => exact l.elim0
  | succ k ih =>
    cases l using Fin.cases with
    | zero =>
      simp only [encode, hl, ite_true]
      omega
    | succ l' =>
      have := ih (fun i => f i.succ) l' hl
      simp only [encode]
      omega

-- 5-modulus packed engine: {3, 5, 11, 13, 19}, block length 17
def pack5 (a b c e f : ℕ) : ℕ := a + 3 * (b + 5 * (c + 11 * (e + 13 * f)))
abbrev base5 : ℕ := 40754
abbrev Mod5 := ℕ × ℕ × ℕ × ℕ × ℕ

theorem pack5_unpack5 (x : ℕ) :
    pack5 (x % 3) (x / 3 % 5) (x / 3 / 5 % 11) (x / 3 / 5 / 11 % 13) (x / 3 / 5 / 11 / 13) = x := by
  unfold pack5
  have h4 := Nat.mod_add_div (x / 3 / 5 / 11) 13
  have h3 := Nat.mod_add_div (x / 3 / 5) 11
  have h2 := Nat.mod_add_div (x / 3) 5
  have h1 := Nat.mod_add_div x 3
  omega

theorem unpack5_pack5 (a b c e f : ℕ)
    (ha : a < 3) (hb : b < 5) (hc : c < 11) (he : e < 13) :
    pack5 a b c e f % 3 = a ∧
    pack5 a b c e f / 3 % 5 = b ∧
    pack5 a b c e f / 3 / 5 % 11 = c ∧
    pack5 a b c e f / 3 / 5 / 11 % 13 = e ∧
    pack5 a b c e f / 3 / 5 / 11 / 13 = f := by
  unfold pack5
  have d1 : (a + 3 * (b + 5 * (c + 11 * (e + 13 * f)))) / 3 =
      b + 5 * (c + 11 * (e + 13 * f)) := by omega
  have d2 : (b + 5 * (c + 11 * (e + 13 * f))) / 5 = c + 11 * (e + 13 * f) := by omega
  have d3 : (c + 11 * (e + 13 * f)) / 11 = e + 13 * f := by omega
  have d4 : (e + 13 * f) / 13 = f := by omega
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · rw [d1]; omega
  · rw [d1, d2]; omega
  · rw [d1, d2, d3]; omega
  · rw [d1, d2, d3, d4]

def maskMod5 (ps : List ℕ) (u : ℕ) : Mod5 :=
  (maskMod 3 ps u, maskMod 5 ps u, maskMod 11 ps u, maskMod 13 ps u, maskMod 19 ps u)

def live5 (x : ℕ) : Bool :=
  let a := x % 3; let x1 := x / 3
  let b := x1 % 5; let x2 := x1 / 5
  let c := x2 % 11; let x3 := x2 / 11
  let e := x3 % 13; let f := x3 / 13
  a != 0 && b != 0 && c != 0 && e != 0 && f != 0

def advance5 (dm : Mod5) (x : ℕ) : ℕ :=
  let a := x % 3; let x1 := x / 3
  let b := x1 % 5; let x2 := x1 / 5
  let c := x2 % 11; let x3 := x2 / 11
  let e := x3 % 13; let f := x3 / 13
  pack5 ((dm.1 * a + 2) * 2 % 3) ((dm.2.1 * b + 4) * 3 % 5)
    ((dm.2.2.1 * c + 10) * 6 % 11) ((dm.2.2.2.1 * e + 12) * 7 % 13)
    ((dm.2.2.2.2 * f + 18) * 10 % 19)

theorem pack5_lt {a b c e f : ℕ}
    (ha : a < 3) (hb : b < 5) (hc : c < 11) (he : e < 13) (hf : f < 19) :
    pack5 a b c e f < 40755 := by
  unfold pack5; omega

theorem unit_ne5 (x : ℕ) (hbound : x < 40755) (hne : x ≠ base5) :
    advance5 (1, 1, 1, 1, 1) x ≠ base5 := by
  intro h
  apply hne
  set a := x % 3; set x1 := x / 3
  set b := x1 % 5; set x2 := x1 / 5
  set c := x2 % 11; set x3 := x2 / 11
  set e := x3 % 13; set f := x3 / 13
  have ha : a < 3 := Nat.mod_lt _ (by decide)
  have hb : b < 5 := Nat.mod_lt _ (by decide)
  have hc : c < 11 := Nat.mod_lt _ (by decide)
  have he : e < 13 := Nat.mod_lt _ (by decide)
  have hf : f < 19 := by omega
  have hu := unpack5_pack5 ((a + 2) * 2 % 3) ((b + 4) * 3 % 5) ((c + 10) * 6 % 11)
    ((e + 12) * 7 % 13) ((f + 18) * 10 % 19)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have h' : pack5 ((a + 2) * 2 % 3) ((b + 4) * 3 % 5) ((c + 10) * 6 % 11)
      ((e + 12) * 7 % 13) ((f + 18) * 10 % 19) = base5 := by
    simpa only [advance5, one_mul] using h
  rw [h'] at hu
  have h1 : (a + 2) * 2 % 3 = 2 := by simpa [base5] using hu.1.symm
  have h2 : (b + 4) * 3 % 5 = 4 := by simpa [base5] using hu.2.1.symm
  have h3 : (c + 10) * 6 % 11 = 10 := by simpa [base5] using hu.2.2.1.symm
  have h4 : (e + 12) * 7 % 13 = 12 := by simpa [base5] using hu.2.2.2.1.symm
  have h5 : (f + 18) * 10 % 19 = 18 := by simpa [base5] using hu.2.2.2.2.symm
  have ka : ∀ t : Fin 3, (t.val + 2) * 2 % 3 = 2 → t.val = 2 := by decide
  have kb : ∀ t : Fin 5, (t.val + 4) * 3 % 5 = 4 → t.val = 4 := by decide
  have kc : ∀ t : Fin 11, (t.val + 10) * 6 % 11 = 10 → t.val = 10 := by decide
  have ke : ∀ t : Fin 13, (t.val + 12) * 7 % 13 = 12 → t.val = 12 := by decide
  have kf : ∀ t : Fin 19, (t.val + 18) * 10 % 19 = 18 → t.val = 18 := by decide
  have ea : x % 3 = 2 := ka ⟨a, ha⟩ h1
  have eb : x / 3 % 5 = 4 := kb ⟨b, hb⟩ h2
  have ec : x / 3 / 5 % 11 = 10 := kc ⟨c, hc⟩ h3
  have ee : x / 3 / 5 / 11 % 13 = 12 := ke ⟨e, he⟩ h4
  have ef : x / 3 / 5 / 11 / 13 = 18 := kf ⟨f, hf⟩ h5
  rw [← pack5_unpack5 x, ea, eb, ec, ee, ef]
  rfl

def unitRun5 : ℕ → ℕ → Bool
  | 0, x => live5 x
  | k + 1, x => live5 x && unitRun5 k (advance5 (1, 1, 1, 1, 1) x)

theorem unitRun5_sound (f : ℕ → ℕ) (k : ℕ)
    (hl : ∀ i, live5 (f i) = true) (h : ∀ j < k, f (j + 1) = advance5 (1, 1, 1, 1, 1) (f j)) :
    unitRun5 k (f 0) = true := by
  induction k generalizing f with
  | zero => exact hl 0
  | succ k ih =>
    simp only [unitRun5, hl, Bool.true_and]
    rw [← h 0 (by omega)]
    exact ih (fun i => f (i + 1)) (fun i => hl _) (fun j hj => h (j + 1) (by omega))

theorem unitRun5_split : ∀ (k : ℕ) (x : ℕ), x < 40755 → unitRun5 k x = true →
    runN 3 2 k (x % 3) = true ∧
    runN 5 3 k (x / 3 % 5) = true ∧
    runN 11 6 k (x / 3 / 5 % 11) = true ∧
    runN 13 7 k (x / 3 / 5 / 11 % 13) = true ∧
    runN 19 10 k (x / 3 / 5 / 11 / 13) = true
  | 0, x, _, h => by
      simp only [unitRun5, live5, Bool.and_eq_true] at h
      simp only [runN]
      exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  | k + 1, x, _, h => by
      simp only [unitRun5, live5, Bool.and_eq_true] at h
      obtain ⟨hl, hr⟩ := h
      have heq : advance5 (1, 1, 1, 1, 1) x = pack5
        ((x % 3 + 2) * 2 % 3)
        ((x / 3 % 5 + 4) * 3 % 5)
        ((x / 3 / 5 % 11 + 10) * 6 % 11)
        ((x / 3 / 5 / 11 % 13 + 12) * 7 % 13)
        ((x / 3 / 5 / 11 / 13 + 18) * 10 % 19) := by
        simp only [advance5, one_mul]
      have hlt : advance5 (1, 1, 1, 1, 1) x < 40755 := by
        rw [heq]
        exact pack5_lt (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
          (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      have ih := unitRun5_split k _ hlt hr
      have hu := unpack5_pack5
        ((x % 3 + 2) * 2 % 3)
        ((x / 3 % 5 + 4) * 3 % 5)
        ((x / 3 / 5 % 11 + 10) * 6 % 11)
        ((x / 3 / 5 / 11 % 13 + 12) * 7 % 13)
        ((x / 3 / 5 / 11 / 13 + 18) * 10 % 19)
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      rw [heq, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2] at ih
      simp only [runN, Bool.and_eq_true]
      exact ⟨⟨hl.1.1.1.1, ih.1⟩, ⟨hl.1.1.1.2, ih.2.1⟩, ⟨hl.1.1.2, ih.2.2.1⟩,
        ⟨hl.1.2, ih.2.2.2.1⟩, ⟨hl.2, ih.2.2.2.2⟩⟩

theorem unitRun5_base (x : ℕ) (hbound : x < 40755) (h : unitRun5 17 x = true) : x = base5 := by
  obtain ⟨h3, h5, h11, h13, h19⟩ := unitRun5_split 17 x hbound h
  have k3 : ∀ t : Fin 3, runN 3 2 17 t.val = true → t.val = 2 := by decide
  have k5 : ∀ t : Fin 5, runN 5 3 17 t.val = true → t.val = 4 := by decide
  have k11 : ∀ t : Fin 11, runN 11 6 17 t.val = true → t.val = 10 := by decide
  have k13 : ∀ t : Fin 13, runN 13 7 17 t.val = true → t.val = 12 := by decide
  have k19 : ∀ t : Fin 19, runN 19 10 17 t.val = true → t.val = 18 := by decide
  have e3 : x % 3 = 2 := k3 ⟨x % 3, Nat.mod_lt _ (by decide)⟩ h3
  have e5 : x / 3 % 5 = 4 := k5 ⟨x / 3 % 5, Nat.mod_lt _ (by decide)⟩ h5
  have e11 : x / 3 / 5 % 11 = 10 := k11 ⟨x / 3 / 5 % 11, Nat.mod_lt _ (by decide)⟩ h11
  have e13 : x / 3 / 5 / 11 % 13 = 12 := k13 ⟨x / 3 / 5 / 11 % 13, Nat.mod_lt _ (by decide)⟩ h13
  have e19 : x / 3 / 5 / 11 / 13 = 18 := k19 ⟨x / 3 / 5 / 11 / 13, by omega⟩ h19
  rw [← pack5_unpack5 x, e3, e5, e11, e13, e19]
  rfl

def closedRow5 (k : ℕ) (dmod : ℕ → Mod5) (tree : ℕ → NTree) (m : ℕ) (x : ℕ) : Bool :=
  (submasks k m).all fun u =>
    let nx := advance5 (dmod u) x
    !live5 nx || (if m - u == 0 then nx != base5 else (tree (m - u)).mem nx)

theorem obstruction5 {r k B : ℕ} [NeZero r]
    (primes : List ℕ) (dmod : ℕ → Mod5) (tree : ℕ → NTree)
    (hlen : primes.length = k)
    (hprod_p : primes.prod = 2 ^ r + 1)
    (hprime : ∀ p ∈ primes, Nat.Prime p)
    (hkB : k < B) (hBr : 17 * B ≤ r)
    (hdmod : ∀ u : Fin (2 ^ k), dmod u.val = maskMod5 primes u.val)
    (hinit : (tree (2 ^ k - 1)).mem base5 = true)
    (hclosed : ∀ m, 1 ≤ m → m < 2 ^ k → (tree m).all (closedRow5 k dmod tree m) = true) :
    MultiplierTest Q5 r := by
  intro d hprod xs
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes hprime d (hprod.trans hprod_p.symm)
  have hlen' : k = primes.length := hlen.symm
  subst hlen'
  obtain ⟨t, ht, hquiet⟩ := quietBlock_gen (L := 17) (B := B) pos hkB
  let s : Fin r := ⟨17 * t, by omega⟩
  let idx (j : ℕ) : Fin r := ⟨(17 * t + j) % r, Nat.mod_lt _ (NeZero.pos r)⟩
  have quiet (j : ℕ) (hj : j < 17) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 17 * t + j := Nat.mod_eq_of_lt (by omega)
      rw [v] at hh
      omega
    simp [ne]
  rcases xs 3 (by decide) with ⟨a, ha, ea⟩
  rcases xs 5 (by decide) with ⟨b, hb, eb⟩
  rcases xs 11 (by decide) with ⟨c, hc, ec⟩
  rcases xs 13 (by decide) with ⟨g, hg, eg⟩
  rcases xs 19 (by decide) with ⟨e, he, ee⟩
  let X (i : ℕ) : ℕ := pack5 (a (idx i)).val (b (idx i)).val (c (idx i)).val (g (idx i)).val (e (idx i)).val
  have hbound (i : ℕ) : X i < 40755 := by
    have h1 := (a (idx i)).val_lt; have h2 := (b (idx i)).val_lt
    have h3 := (c (idx i)).val_lt; have h4 := (g (idx i)).val_lt
    have h5 := (e (idx i)).val_lt
    simp only [X, pack5]; omega
  have hl (i : ℕ) : live5 (X i) = true := by
    have hu := unpack5_pack5 (a (idx i)).val (b (idx i)).val (c (idx i)).val (g (idx i)).val (e (idx i)).val
      (a (idx i)).val_lt (b (idx i)).val_lt (c (idx i)).val_lt (g (idx i)).val_lt
    have n1 : (a (idx i)).val ≠ 0 := fun hz => ha _ ((ZMod.val_eq_zero _).mp hz)
    have n2 : (b (idx i)).val ≠ 0 := fun hz => hb _ ((ZMod.val_eq_zero _).mp hz)
    have n3 : (c (idx i)).val ≠ 0 := fun hz => hc _ ((ZMod.val_eq_zero _).mp hz)
    have n4 : (g (idx i)).val ≠ 0 := fun hz => hg _ ((ZMod.val_eq_zero _).mp hz)
    have n5 : (e (idx i)).val ≠ 0 := fun hz => he _ ((ZMod.val_eq_zero _).mp hz)
    simp only [live5, X, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2,
      Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩
  have succ_idx (i : ℕ) : idx (i + 1) = idx i + 1 := by
    apply Fin.ext
    change (17 * t + (i + 1)) % r = ((17 * t + i) % r + 1 % r) % r
    have h1r : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1r]
    conv_lhs => rw [show 17 * t + (i + 1) = (17 * t + i) + 1 by omega]
    rw [Nat.add_mod]
    simp [h1r]
  have step_gen (i : ℕ) (dm : Mod5)
      (h3 : (d (idx i) : ZMod 3) = (dm.1 : ZMod 3))
      (h5 : (d (idx i) : ZMod 5) = (dm.2.1 : ZMod 5))
      (h11 : (d (idx i) : ZMod 11) = (dm.2.2.1 : ZMod 11))
      (h13 : (d (idx i) : ZMod 13) = (dm.2.2.2.1 : ZMod 13))
      (h19 : (d (idx i) : ZMod 19) = (dm.2.2.2.2 : ZMod 19)) :
      X (i + 1) = advance5 dm (X i) := by
    have hu := unpack5_pack5 (a (idx i)).val (b (idx i)).val (c (idx i)).val (g (idx i)).val (e (idx i)).val
      (a (idx i)).val_lt (b (idx i)).val_lt (c (idx i)).val_lt (g (idx i)).val_lt
    have s3 := zmod_step_val (q := 3) 2 (by decide) (by decide) dm.1 (a (idx i)) (a (idx (i + 1))) (by rw [succ_idx, ea, h3])
    have s5 := zmod_step_val (q := 5) 3 (by decide) (by decide) dm.2.1 (b (idx i)) (b (idx (i + 1))) (by rw [succ_idx, eb, h5])
    have s11 := zmod_step_val (q := 11) 6 (by decide) (by decide) dm.2.2.1 (c (idx i)) (c (idx (i + 1))) (by rw [succ_idx, ec, h11])
    have s13 := zmod_step_val (q := 13) 7 (by decide) (by decide) dm.2.2.2.1 (g (idx i)) (g (idx (i + 1))) (by rw [succ_idx, eg, h13])
    have s19 := zmod_step_val (q := 19) 10 (by decide) (by decide) dm.2.2.2.2 (e (idx i)) (e (idx (i + 1))) (by rw [succ_idx, ee, h19])
    simp only [X, advance5, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2]
    rw [s3, s5, s11, s13, s19]
  have seed : X 0 = base5 := unitRun5_base (X 0) (hbound 0) (unitRun5_sound X 17 hl (by
    intro j hj
    apply step_gen j (1, 1, 1, 1, 1) <;> simp [quiet j hj]))
  let offset (l : Fin primes.length) : ℕ := (pos l - s).val
  let remF (j : ℕ) : Fin primes.length → Bool := fun l => decide (j ≤ offset l)
  let stepF (j : ℕ) : Fin primes.length → Bool := fun l => decide (offset l = j)
  have pos_eq_iff (j : ℕ) (hj : j < r) (l : Fin primes.length) :
      pos l = idx j ↔ offset l = j := by
    have hsidx : idx j = s + ⟨j, hj⟩ := by
      apply Fin.ext
      change (17 * t + j) % r = (17 * t + j) % r
      rfl
    rw [hsidx]
    constructor
    · intro h
      simp only [offset, h, add_sub_cancel_left]
    · intro h
      have hfin : pos l - s = ⟨j, hj⟩ := Fin.ext h
      rw [← hfin, add_sub_cancel]
  let allowed (m x : ℕ) : Prop := if m = 0 then x ≠ base5 else (tree m).mem x = true
  have trace (j : ℕ) (hj : j ≤ r) : allowed (encode (remF j)) (X j) := by
    induction j with
    | zero =>
      have hrem0 : remF 0 = fun _ => true := by ext l; simp [remF]
      rw [hrem0, encode_true, seed]
      have hpos : 2 ^ primes.length - 1 ≠ 0 := by
        have : primes.length ≠ 0 := by
          intro hz
          have : primes = [] := List.eq_nil_of_length_eq_zero hz
          rw [this] at hprod_p
          simp at hprod_p
        have : 2 ≤ 2 ^ primes.length := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ primes.length := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      simpa [allowed, hpos] using hinit
    | succ j ih =>
      have hj' : j < r := by omega
      have hprev := ih (by omega)
      have hsub : ∀ l, stepF j l = true → remF j l = true := by
        intro l hl'; simp only [stepF, remF, decide_eq_true_eq] at hl' ⊢; omega
      have hnextF : remF (j + 1) = fun l => remF j l && !stepF j l := by
        ext l; simp only [remF, stepF]
        by_cases h1 : j ≤ offset l <;> by_cases h2 : offset l = j <;> simp [h1, h2] <;> omega
      have hnextM : encode (remF (j + 1)) = encode (remF j) - encode (stepF j) := by
        rw [hnextF]; exact encode_sdiff (stepF j) (remF j) hsub
      have hd_eq : d (idx j) = ∏ l : Fin primes.length, if stepF j l then primes[l] else 1 := by
        rw [alloc, tokenMultiplier]
        apply Finset.prod_congr rfl
        intro l _
        simp only [stepF, decide_eq_true_eq, pos_eq_iff j hj' l]
      have hu_lt : encode (stepF j) < 2 ^ primes.length := encode_lt (stepF j)
      have hm_lt : encode (remF j) < 2 ^ primes.length := encode_lt (remF j)
      have hdm : dmod (encode (stepF j)) = maskMod5 primes (encode (stepF j)) :=
        hdmod ⟨encode (stepF j), hu_lt⟩
      have hXstep : X (j + 1) = advance5 (dmod (encode (stepF j))) (X j) := by
        apply step_gen j (dmod (encode (stepF j)))
        · rw [hd_eq, hdm]; exact maskMod_encode 3 primes (stepF j)
        · rw [hd_eq, hdm]; exact maskMod_encode 5 primes (stepF j)
        · rw [hd_eq, hdm]; exact maskMod_encode 11 primes (stepF j)
        · rw [hd_eq, hdm]; exact maskMod_encode 13 primes (stepF j)
        · rw [hd_eq, hdm]; exact maskMod_encode 19 primes (stepF j)
      rw [hnextM, hXstep]
      by_cases hm0 : encode (remF j) = 0
      · have hu0 : encode (stepF j) = 0 := by
          have := encode_le (stepF j) (remF j) hsub; omega
        have hd1 : d (idx j) = 1 := by
          rw [hd_eq]
          apply Finset.prod_eq_one
          intro l _
          have hsf : stepF j l = false := by
            by_contra hst
            have hst' : stepF j l = true := Bool.eq_true_of_not_eq_false hst
            have hpos := encode_pos_of_true (remF j) l (hsub l hst')
            omega
          simp [hsf]
        have hX1 : X (j + 1) = advance5 (1, 1, 1, 1, 1) (X j) := by
          apply step_gen j (1, 1, 1, 1, 1) <;> simp [hd1]
        rw [← hXstep, hX1, hm0, hu0]
        simp only [Nat.sub_self, allowed, ite_true]
        simp only [allowed, hm0, ite_true] at hprev
        exact unit_ne5 (X j) (hbound j) hprev
      · simp only [allowed, hm0, ite_false] at hprev
        have hrow := NTree.all_of_mem (tree (encode (remF j))) (X j)
          (hclosed (encode (remF j)) (by omega) hm_lt) hprev
        have hmem := encode_sub_mem (stepF j) (remF j) hsub
        have H := List.all_eq_true.mp hrow (encode (stepF j)) hmem
        have hlive : live5 (advance5 (dmod (encode (stepF j))) (X j)) = true := by
          rw [← hXstep]; exact hl (j + 1)
        simp only [hlive, Bool.not_true, Bool.false_or] at H
        by_cases hq0 : encode (remF j) - encode (stepF j) = 0
        · simp only [allowed, hq0, beq_self_eq_true, ite_true, bne_iff_ne, ne_eq] at H ⊢
          exact H
        · have hqb : (encode (remF j) - encode (stepF j) == 0) = false := beq_false_of_ne hq0
          simp only [allowed, hq0, hqb, Bool.false_eq_true, ite_false] at H ⊢
          exact H
  have last := trace r le_rfl
  have hremr : remF r = fun _ => false := by
    ext l; simp only [remF, decide_eq_false_iff_not, not_le]; exact (pos l - s).isLt
  have hXr : X r = X 0 := by
    have hidx : idx r = idx 0 := by
      apply Fin.ext; change (17 * t + r) % r = (17 * t + 0) % r; simp
    simp [X, hidx]
  rw [hremr, encode_false, hXr, seed] at last
  simp [allowed] at last

-- 6-modulus packed engine: {3, 5, 11, 13, 19, 29}, block length 27
def pack6 (a b c e f g : ℕ) : ℕ := a + 3 * (b + 5 * (c + 11 * (e + 13 * (f + 19 * g))))
abbrev base6 : ℕ := 1181894
abbrev Mod6 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

theorem pack6_unpack6 (x : ℕ) :
    pack6 (x % 3) (x / 3 % 5) (x / 3 / 5 % 11) (x / 3 / 5 / 11 % 13)
      (x / 3 / 5 / 11 / 13 % 19) (x / 3 / 5 / 11 / 13 / 19) = x := by
  unfold pack6
  have h5 := Nat.mod_add_div (x / 3 / 5 / 11 / 13) 19
  have h4 := Nat.mod_add_div (x / 3 / 5 / 11) 13
  have h3 := Nat.mod_add_div (x / 3 / 5) 11
  have h2 := Nat.mod_add_div (x / 3) 5
  have h1 := Nat.mod_add_div x 3
  omega

theorem unpack6_pack6 (a b c e f g : ℕ)
    (ha : a < 3) (hb : b < 5) (hc : c < 11) (he : e < 13) (hf : f < 19) :
    pack6 a b c e f g % 3 = a ∧
    pack6 a b c e f g / 3 % 5 = b ∧
    pack6 a b c e f g / 3 / 5 % 11 = c ∧
    pack6 a b c e f g / 3 / 5 / 11 % 13 = e ∧
    pack6 a b c e f g / 3 / 5 / 11 / 13 % 19 = f ∧
    pack6 a b c e f g / 3 / 5 / 11 / 13 / 19 = g := by
  unfold pack6
  have d1 : (a + 3 * (b + 5 * (c + 11 * (e + 13 * (f + 19 * g))))) / 3 =
      b + 5 * (c + 11 * (e + 13 * (f + 19 * g))) := by omega
  have d2 : (b + 5 * (c + 11 * (e + 13 * (f + 19 * g)))) / 5 =
      c + 11 * (e + 13 * (f + 19 * g)) := by omega
  have d3 : (c + 11 * (e + 13 * (f + 19 * g))) / 11 = e + 13 * (f + 19 * g) := by omega
  have d4 : (e + 13 * (f + 19 * g)) / 13 = f + 19 * g := by omega
  have d5 : (f + 19 * g) / 19 = g := by omega
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [d1]; omega
  · rw [d1, d2]; omega
  · rw [d1, d2, d3]; omega
  · rw [d1, d2, d3, d4]; omega
  · rw [d1, d2, d3, d4, d5]

def maskMod6 (ps : List ℕ) (u : ℕ) : Mod6 :=
  (maskMod 3 ps u, maskMod 5 ps u, maskMod 11 ps u, maskMod 13 ps u, maskMod 19 ps u, maskMod 29 ps u)

def live6 (x : ℕ) : Bool :=
  let a := x % 3; let x1 := x / 3
  let b := x1 % 5; let x2 := x1 / 5
  let c := x2 % 11; let x3 := x2 / 11
  let e := x3 % 13; let x4 := x3 / 13
  let f := x4 % 19; let g := x4 / 19
  a != 0 && b != 0 && c != 0 && e != 0 && f != 0 && g != 0

def advance6 (dm : Mod6) (x : ℕ) : ℕ :=
  let a := x % 3; let x1 := x / 3
  let b := x1 % 5; let x2 := x1 / 5
  let c := x2 % 11; let x3 := x2 / 11
  let e := x3 % 13; let x4 := x3 / 13
  let f := x4 % 19; let g := x4 / 19
  pack6 ((dm.1 * a + 2) * 2 % 3) ((dm.2.1 * b + 4) * 3 % 5)
    ((dm.2.2.1 * c + 10) * 6 % 11) ((dm.2.2.2.1 * e + 12) * 7 % 13)
    ((dm.2.2.2.2.1 * f + 18) * 10 % 19) ((dm.2.2.2.2.2 * g + 28) * 15 % 29)

theorem pack6_lt {a b c e f g : ℕ}
    (ha : a < 3) (hb : b < 5) (hc : c < 11) (he : e < 13) (hf : f < 19) (hg : g < 29) :
    pack6 a b c e f g < 1181895 := by
  unfold pack6; omega

theorem unit_ne6 (x : ℕ) (hbound : x < 1181895) (hne : x ≠ base6) :
    advance6 (1, 1, 1, 1, 1, 1) x ≠ base6 := by
  intro h
  apply hne
  set a := x % 3; set x1 := x / 3
  set b := x1 % 5; set x2 := x1 / 5
  set c := x2 % 11; set x3 := x2 / 11
  set e := x3 % 13; set x4 := x3 / 13
  set f := x4 % 19; set g := x4 / 19
  have ha : a < 3 := Nat.mod_lt _ (by decide)
  have hb : b < 5 := Nat.mod_lt _ (by decide)
  have hc : c < 11 := Nat.mod_lt _ (by decide)
  have he : e < 13 := Nat.mod_lt _ (by decide)
  have hf : f < 19 := Nat.mod_lt _ (by decide)
  have hg : g < 29 := by omega
  have hu := unpack6_pack6 ((a + 2) * 2 % 3) ((b + 4) * 3 % 5) ((c + 10) * 6 % 11)
    ((e + 12) * 7 % 13) ((f + 18) * 10 % 19) ((g + 28) * 15 % 29)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have h' : pack6 ((a + 2) * 2 % 3) ((b + 4) * 3 % 5) ((c + 10) * 6 % 11)
      ((e + 12) * 7 % 13) ((f + 18) * 10 % 19) ((g + 28) * 15 % 29) = base6 := by
    simpa only [advance6, one_mul] using h
  rw [h'] at hu
  have h1 : (a + 2) * 2 % 3 = 2 := by simpa [base6] using hu.1.symm
  have h2 : (b + 4) * 3 % 5 = 4 := by simpa [base6] using hu.2.1.symm
  have h3 : (c + 10) * 6 % 11 = 10 := by simpa [base6] using hu.2.2.1.symm
  have h4 : (e + 12) * 7 % 13 = 12 := by simpa [base6] using hu.2.2.2.1.symm
  have h5 : (f + 18) * 10 % 19 = 18 := by simpa [base6] using hu.2.2.2.2.1.symm
  have h6 : (g + 28) * 15 % 29 = 28 := by simpa [base6] using hu.2.2.2.2.2.symm
  have ka : ∀ t : Fin 3, (t.val + 2) * 2 % 3 = 2 → t.val = 2 := by decide
  have kb : ∀ t : Fin 5, (t.val + 4) * 3 % 5 = 4 → t.val = 4 := by decide
  have kc : ∀ t : Fin 11, (t.val + 10) * 6 % 11 = 10 → t.val = 10 := by decide
  have ke : ∀ t : Fin 13, (t.val + 12) * 7 % 13 = 12 → t.val = 12 := by decide
  have kf : ∀ t : Fin 19, (t.val + 18) * 10 % 19 = 18 → t.val = 18 := by decide
  have kg : ∀ t : Fin 29, (t.val + 28) * 15 % 29 = 28 → t.val = 28 := by decide
  have ea : x % 3 = 2 := ka ⟨a, ha⟩ h1
  have eb : x / 3 % 5 = 4 := kb ⟨b, hb⟩ h2
  have ec : x / 3 / 5 % 11 = 10 := kc ⟨c, hc⟩ h3
  have ee : x / 3 / 5 / 11 % 13 = 12 := ke ⟨e, he⟩ h4
  have ef : x / 3 / 5 / 11 / 13 % 19 = 18 := kf ⟨f, hf⟩ h5
  have eg : x / 3 / 5 / 11 / 13 / 19 = 28 := kg ⟨g, hg⟩ h6
  rw [← pack6_unpack6 x, ea, eb, ec, ee, ef, eg]
  rfl

def unitRun6 : ℕ → ℕ → Bool
  | 0, x => live6 x
  | k + 1, x => live6 x && unitRun6 k (advance6 (1, 1, 1, 1, 1, 1) x)

theorem unitRun6_sound (f : ℕ → ℕ) (k : ℕ)
    (hl : ∀ i, live6 (f i) = true) (h : ∀ j < k, f (j + 1) = advance6 (1, 1, 1, 1, 1, 1) (f j)) :
    unitRun6 k (f 0) = true := by
  induction k generalizing f with
  | zero => exact hl 0
  | succ k ih =>
    simp only [unitRun6, hl, Bool.true_and]
    rw [← h 0 (by omega)]
    exact ih (fun i => f (i + 1)) (fun i => hl _) (fun j hj => h (j + 1) (by omega))

theorem unitRun6_split : ∀ (k : ℕ) (x : ℕ), x < 1181895 → unitRun6 k x = true →
    runN 3 2 k (x % 3) = true ∧
    runN 5 3 k (x / 3 % 5) = true ∧
    runN 11 6 k (x / 3 / 5 % 11) = true ∧
    runN 13 7 k (x / 3 / 5 / 11 % 13) = true ∧
    runN 19 10 k (x / 3 / 5 / 11 / 13 % 19) = true ∧
    runN 29 15 k (x / 3 / 5 / 11 / 13 / 19) = true
  | 0, x, _, h => by
      simp only [unitRun6, live6, Bool.and_eq_true] at h
      simp only [runN]
      exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  | k + 1, x, _, h => by
      simp only [unitRun6, live6, Bool.and_eq_true] at h
      obtain ⟨hl, hr⟩ := h
      have heq : advance6 (1, 1, 1, 1, 1, 1) x = pack6
        ((x % 3 + 2) * 2 % 3)
        ((x / 3 % 5 + 4) * 3 % 5)
        ((x / 3 / 5 % 11 + 10) * 6 % 11)
        ((x / 3 / 5 / 11 % 13 + 12) * 7 % 13)
        ((x / 3 / 5 / 11 / 13 % 19 + 18) * 10 % 19)
        ((x / 3 / 5 / 11 / 13 / 19 + 28) * 15 % 29) := by
        simp only [advance6, one_mul]
      have hlt : advance6 (1, 1, 1, 1, 1, 1) x < 1181895 := by
        rw [heq]
        exact pack6_lt (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
          (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
          (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      have ih := unitRun6_split k _ hlt hr
      have hu := unpack6_pack6
        ((x % 3 + 2) * 2 % 3)
        ((x / 3 % 5 + 4) * 3 % 5)
        ((x / 3 / 5 % 11 + 10) * 6 % 11)
        ((x / 3 / 5 / 11 % 13 + 12) * 7 % 13)
        ((x / 3 / 5 / 11 / 13 % 19 + 18) * 10 % 19)
        ((x / 3 / 5 / 11 / 13 / 19 + 28) * 15 % 29)
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      rw [heq, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2] at ih
      simp only [runN, Bool.and_eq_true]
      exact ⟨⟨hl.1.1.1.1.1, ih.1⟩, ⟨hl.1.1.1.1.2, ih.2.1⟩, ⟨hl.1.1.1.2, ih.2.2.1⟩,
        ⟨hl.1.1.2, ih.2.2.2.1⟩, ⟨hl.1.2, ih.2.2.2.2.1⟩, ⟨hl.2, ih.2.2.2.2.2⟩⟩

theorem unitRun6_base (x : ℕ) (hbound : x < 1181895) (h : unitRun6 27 x = true) : x = base6 := by
  obtain ⟨h3, h5, h11, h13, h19, h29⟩ := unitRun6_split 27 x hbound h
  have k3 : ∀ t : Fin 3, runN 3 2 27 t.val = true → t.val = 2 := by decide
  have k5 : ∀ t : Fin 5, runN 5 3 27 t.val = true → t.val = 4 := by decide
  have k11 : ∀ t : Fin 11, runN 11 6 27 t.val = true → t.val = 10 := by decide
  have k13 : ∀ t : Fin 13, runN 13 7 27 t.val = true → t.val = 12 := by decide
  have k19 : ∀ t : Fin 19, runN 19 10 27 t.val = true → t.val = 18 := by decide
  have k29 : ∀ t : Fin 29, runN 29 15 27 t.val = true → t.val = 28 := by decide
  have e3 : x % 3 = 2 := k3 ⟨x % 3, Nat.mod_lt _ (by decide)⟩ h3
  have e5 : x / 3 % 5 = 4 := k5 ⟨x / 3 % 5, Nat.mod_lt _ (by decide)⟩ h5
  have e11 : x / 3 / 5 % 11 = 10 := k11 ⟨x / 3 / 5 % 11, Nat.mod_lt _ (by decide)⟩ h11
  have e13 : x / 3 / 5 / 11 % 13 = 12 := k13 ⟨x / 3 / 5 / 11 % 13, Nat.mod_lt _ (by decide)⟩ h13
  have e19 : x / 3 / 5 / 11 / 13 % 19 = 18 := k19 ⟨x / 3 / 5 / 11 / 13 % 19, Nat.mod_lt _ (by decide)⟩ h19
  have e29 : x / 3 / 5 / 11 / 13 / 19 = 28 := k29 ⟨x / 3 / 5 / 11 / 13 / 19, by omega⟩ h29
  rw [← pack6_unpack6 x, e3, e5, e11, e13, e19, e29]
  rfl

def closedRow6 (k : ℕ) (dmod : ℕ → Mod6) (tree : ℕ → NTree) (m : ℕ) (x : ℕ) : Bool :=
  (submasks k m).all fun u =>
    let nx := advance6 (dmod u) x
    !live6 nx || (if m - u == 0 then nx != base6 else (tree (m - u)).mem nx)

theorem obstruction6 {r k B : ℕ} [NeZero r]
    (primes : List ℕ) (dmod : ℕ → Mod6) (tree : ℕ → NTree)
    (hlen : primes.length = k)
    (hprod_p : primes.prod = 2 ^ r + 1)
    (hprime : ∀ p ∈ primes, Nat.Prime p)
    (hkB : k < B) (hBr : 27 * B ≤ r)
    (hdmod : ∀ u : Fin (2 ^ k), dmod u.val = maskMod6 primes u.val)
    (hinit : (tree (2 ^ k - 1)).mem base6 = true)
    (hclosed : ∀ m, 1 ≤ m → m < 2 ^ k → (tree m).all (closedRow6 k dmod tree m) = true) :
    MultiplierTest Q6 r := by
  intro d hprod xs
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes hprime d (hprod.trans hprod_p.symm)
  have hlen' : k = primes.length := hlen.symm
  subst hlen'
  obtain ⟨t, ht, hquiet⟩ := quietBlock_gen (L := 27) (B := B) pos hkB
  let s : Fin r := ⟨27 * t, by omega⟩
  let idx (j : ℕ) : Fin r := ⟨(27 * t + j) % r, Nat.mod_lt _ (NeZero.pos r)⟩
  have quiet (j : ℕ) (hj : j < 27) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 27 * t + j := Nat.mod_eq_of_lt (by omega)
      rw [v] at hh
      omega
    simp [ne]
  rcases xs 3 (by decide) with ⟨a, ha, ea⟩
  rcases xs 5 (by decide) with ⟨b, hb, eb⟩
  rcases xs 11 (by decide) with ⟨c, hc, ec⟩
  rcases xs 13 (by decide) with ⟨g, hg, eg⟩
  rcases xs 19 (by decide) with ⟨e, he, ee⟩
  rcases xs 29 (by decide) with ⟨w29, hw29, ew29⟩
  let X (i : ℕ) : ℕ := pack6 (a (idx i)).val (b (idx i)).val (c (idx i)).val (g (idx i)).val (e (idx i)).val (w29 (idx i)).val
  have hbound (i : ℕ) : X i < 1181895 := by
    have h1 := (a (idx i)).val_lt; have h2 := (b (idx i)).val_lt
    have h3 := (c (idx i)).val_lt; have h4 := (g (idx i)).val_lt
    have h5 := (e (idx i)).val_lt; have h6 := (w29 (idx i)).val_lt
    simp only [X, pack6]; omega
  have hl (i : ℕ) : live6 (X i) = true := by
    have hu := unpack6_pack6 (a (idx i)).val (b (idx i)).val (c (idx i)).val (g (idx i)).val (e (idx i)).val (w29 (idx i)).val
      (a (idx i)).val_lt (b (idx i)).val_lt (c (idx i)).val_lt (g (idx i)).val_lt (e (idx i)).val_lt
    have n1 : (a (idx i)).val ≠ 0 := fun hz => ha _ ((ZMod.val_eq_zero _).mp hz)
    have n2 : (b (idx i)).val ≠ 0 := fun hz => hb _ ((ZMod.val_eq_zero _).mp hz)
    have n3 : (c (idx i)).val ≠ 0 := fun hz => hc _ ((ZMod.val_eq_zero _).mp hz)
    have n4 : (g (idx i)).val ≠ 0 := fun hz => hg _ ((ZMod.val_eq_zero _).mp hz)
    have n5 : (e (idx i)).val ≠ 0 := fun hz => he _ ((ZMod.val_eq_zero _).mp hz)
    have n6 : (w29 (idx i)).val ≠ 0 := fun hz => hw29 _ ((ZMod.val_eq_zero _).mp hz)
    simp only [live6, X, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2,
      Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩
  have succ_idx (i : ℕ) : idx (i + 1) = idx i + 1 := by
    apply Fin.ext
    change (27 * t + (i + 1)) % r = ((27 * t + i) % r + 1 % r) % r
    have h1r : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1r]
    conv_lhs => rw [show 27 * t + (i + 1) = (27 * t + i) + 1 by omega]
    rw [Nat.add_mod]
    simp [h1r]
  have step_gen (i : ℕ) (dm : Mod6)
      (h3 : (d (idx i) : ZMod 3) = (dm.1 : ZMod 3))
      (h5 : (d (idx i) : ZMod 5) = (dm.2.1 : ZMod 5))
      (h11 : (d (idx i) : ZMod 11) = (dm.2.2.1 : ZMod 11))
      (h13 : (d (idx i) : ZMod 13) = (dm.2.2.2.1 : ZMod 13))
      (h19 : (d (idx i) : ZMod 19) = (dm.2.2.2.2.1 : ZMod 19))
      (h29 : (d (idx i) : ZMod 29) = (dm.2.2.2.2.2 : ZMod 29)) :
      X (i + 1) = advance6 dm (X i) := by
    have hu := unpack6_pack6 (a (idx i)).val (b (idx i)).val (c (idx i)).val (g (idx i)).val (e (idx i)).val (w29 (idx i)).val
      (a (idx i)).val_lt (b (idx i)).val_lt (c (idx i)).val_lt (g (idx i)).val_lt (e (idx i)).val_lt
    have s3 := zmod_step_val (q := 3) 2 (by decide) (by decide) dm.1 (a (idx i)) (a (idx (i + 1))) (by rw [succ_idx, ea, h3])
    have s5 := zmod_step_val (q := 5) 3 (by decide) (by decide) dm.2.1 (b (idx i)) (b (idx (i + 1))) (by rw [succ_idx, eb, h5])
    have s11 := zmod_step_val (q := 11) 6 (by decide) (by decide) dm.2.2.1 (c (idx i)) (c (idx (i + 1))) (by rw [succ_idx, ec, h11])
    have s13 := zmod_step_val (q := 13) 7 (by decide) (by decide) dm.2.2.2.1 (g (idx i)) (g (idx (i + 1))) (by rw [succ_idx, eg, h13])
    have s19 := zmod_step_val (q := 19) 10 (by decide) (by decide) dm.2.2.2.2.1 (e (idx i)) (e (idx (i + 1))) (by rw [succ_idx, ee, h19])
    have s29 := zmod_step_val (q := 29) 15 (by decide) (by decide) dm.2.2.2.2.2 (w29 (idx i)) (w29 (idx (i + 1))) (by rw [succ_idx, ew29, h29])
    simp only [X, advance6, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2]
    rw [s3, s5, s11, s13, s19, s29]
  have seed : X 0 = base6 := unitRun6_base (X 0) (hbound 0) (unitRun6_sound X 27 hl (by
    intro j hj
    apply step_gen j (1, 1, 1, 1, 1, 1) <;> simp [quiet j hj]))
  let offset (l : Fin primes.length) : ℕ := (pos l - s).val
  let remF (j : ℕ) : Fin primes.length → Bool := fun l => decide (j ≤ offset l)
  let stepF (j : ℕ) : Fin primes.length → Bool := fun l => decide (offset l = j)
  have pos_eq_iff (j : ℕ) (hj : j < r) (l : Fin primes.length) :
      pos l = idx j ↔ offset l = j := by
    have hsidx : idx j = s + ⟨j, hj⟩ := by
      apply Fin.ext
      change (27 * t + j) % r = (27 * t + j) % r
      rfl
    rw [hsidx]
    constructor
    · intro h
      simp only [offset, h, add_sub_cancel_left]
    · intro h
      have hfin : pos l - s = ⟨j, hj⟩ := Fin.ext h
      rw [← hfin, add_sub_cancel]
  let allowed (m x : ℕ) : Prop := if m = 0 then x ≠ base6 else (tree m).mem x = true
  have trace (j : ℕ) (hj : j ≤ r) : allowed (encode (remF j)) (X j) := by
    induction j with
    | zero =>
      have hrem0 : remF 0 = fun _ => true := by ext l; simp [remF]
      rw [hrem0, encode_true, seed]
      have hpos : 2 ^ primes.length - 1 ≠ 0 := by
        have : primes.length ≠ 0 := by
          intro hz
          have : primes = [] := List.eq_nil_of_length_eq_zero hz
          rw [this] at hprod_p
          simp at hprod_p
        have : 2 ≤ 2 ^ primes.length := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ primes.length := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      simpa [allowed, hpos] using hinit
    | succ j ih =>
      have hj' : j < r := by omega
      have hprev := ih (by omega)
      have hsub : ∀ l, stepF j l = true → remF j l = true := by
        intro l hl'; simp only [stepF, remF, decide_eq_true_eq] at hl' ⊢; omega
      have hnextF : remF (j + 1) = fun l => remF j l && !stepF j l := by
        ext l; simp only [remF, stepF]
        by_cases h1 : j ≤ offset l <;> by_cases h2 : offset l = j <;> simp [h1, h2] <;> omega
      have hnextM : encode (remF (j + 1)) = encode (remF j) - encode (stepF j) := by
        rw [hnextF]; exact encode_sdiff (stepF j) (remF j) hsub
      have hd_eq : d (idx j) = ∏ l : Fin primes.length, if stepF j l then primes[l] else 1 := by
        rw [alloc, tokenMultiplier]
        apply Finset.prod_congr rfl
        intro l _
        simp only [stepF, decide_eq_true_eq, pos_eq_iff j hj' l]
      have hu_lt : encode (stepF j) < 2 ^ primes.length := encode_lt (stepF j)
      have hm_lt : encode (remF j) < 2 ^ primes.length := encode_lt (remF j)
      have hdm : dmod (encode (stepF j)) = maskMod6 primes (encode (stepF j)) :=
        hdmod ⟨encode (stepF j), hu_lt⟩
      have hXstep : X (j + 1) = advance6 (dmod (encode (stepF j))) (X j) := by
        apply step_gen j (dmod (encode (stepF j)))
        · rw [hd_eq, hdm]; exact maskMod_encode 3 primes (stepF j)
        · rw [hd_eq, hdm]; exact maskMod_encode 5 primes (stepF j)
        · rw [hd_eq, hdm]; exact maskMod_encode 11 primes (stepF j)
        · rw [hd_eq, hdm]; exact maskMod_encode 13 primes (stepF j)
        · rw [hd_eq, hdm]; exact maskMod_encode 19 primes (stepF j)
        · rw [hd_eq, hdm]; exact maskMod_encode 29 primes (stepF j)
      rw [hnextM, hXstep]
      by_cases hm0 : encode (remF j) = 0
      · have hu0 : encode (stepF j) = 0 := by
          have := encode_le (stepF j) (remF j) hsub; omega
        have hd1 : d (idx j) = 1 := by
          rw [hd_eq]
          apply Finset.prod_eq_one
          intro l _
          have hsf : stepF j l = false := by
            by_contra hst
            have hst' : stepF j l = true := Bool.eq_true_of_not_eq_false hst
            have hpos := encode_pos_of_true (remF j) l (hsub l hst')
            omega
          simp [hsf]
        have hX1 : X (j + 1) = advance6 (1, 1, 1, 1, 1, 1) (X j) := by
          apply step_gen j (1, 1, 1, 1, 1, 1) <;> simp [hd1]
        rw [← hXstep, hX1, hm0, hu0]
        simp only [Nat.sub_self, allowed, ite_true]
        simp only [allowed, hm0, ite_true] at hprev
        exact unit_ne6 (X j) (hbound j) hprev
      · simp only [allowed, hm0, ite_false] at hprev
        have hrow := NTree.all_of_mem (tree (encode (remF j))) (X j)
          (hclosed (encode (remF j)) (by omega) hm_lt) hprev
        have hmem := encode_sub_mem (stepF j) (remF j) hsub
        have H := List.all_eq_true.mp hrow (encode (stepF j)) hmem
        have hlive : live6 (advance6 (dmod (encode (stepF j))) (X j)) = true := by
          rw [← hXstep]; exact hl (j + 1)
        simp only [hlive, Bool.not_true, Bool.false_or] at H
        by_cases hq0 : encode (remF j) - encode (stepF j) = 0
        · simp only [allowed, hq0, beq_self_eq_true, ite_true, bne_iff_ne, ne_eq] at H ⊢
          exact H
        · have hqb : (encode (remF j) - encode (stepF j) == 0) = false := beq_false_of_ne hq0
          simp only [allowed, hq0, hqb, Bool.false_eq_true, ite_false] at H ⊢
          exact H
  have last := trace r le_rfl
  have hremr : remF r = fun _ => false := by
    ext l; simp only [remF, decide_eq_false_iff_not, not_le]; exact (pos l - s).isLt
  have hXr : X r = X 0 := by
    have hidx : idx r = idx 0 := by
      apply Fin.ext; change (27 * t + r) % r = (27 * t + 0) % r; simp
    simp [X, hidx]
  rw [hremr, encode_false, hXr, seed] at last
  simp [allowed] at last

end Engine

open Engine

namespace Case209

private abbrev primes : List ℕ := [3, 419, 683, 174763, 3410623284654639440707, 1607792018780394024095514317003]

private def dmod (u : ℕ) : Mod5 :=
  if u < 32 then
    if u < 16 then
      if u < 8 then
        if u < 4 then
          if u < 2 then
            if u < 1 then
              (1,1,1,1,1)
            else
              (0,3,3,3,3)
          else
            if u < 3 then
              (2,4,1,3,1)
            else
              (0,2,3,9,3)
        else
          if u < 6 then
            if u < 5 then
              (2,3,1,7,18)
            else
              (0,4,3,8,16)
          else
            if u < 7 then
              (1,2,1,8,18)
            else
              (0,1,3,11,16)
      else
        if u < 12 then
          if u < 10 then
            if u < 9 then
              (1,3,6,4,1)
            else
              (0,4,7,12,3)
          else
            if u < 11 then
              (2,2,6,12,1)
            else
              (0,1,7,10,3)
        else
          if u < 14 then
            if u < 13 then
              (2,4,6,2,18)
            else
              (0,2,7,6,16)
          else
            if u < 15 then
              (1,1,6,6,18)
            else
              (0,3,7,5,16)
    else
      if u < 24 then
        if u < 20 then
          if u < 18 then
            if u < 17 then
              (1,2,1,8,1)
            else
              (0,1,3,11,3)
          else
            if u < 19 then
              (2,3,1,11,1)
            else
              (0,4,3,7,3)
        else
          if u < 22 then
            if u < 21 then
              (2,1,1,4,18)
            else
              (0,3,3,12,16)
          else
            if u < 23 then
              (1,4,1,12,18)
            else
              (0,2,3,10,16)
      else
        if u < 28 then
          if u < 26 then
            if u < 25 then
              (1,1,6,6,1)
            else
              (0,3,7,5,3)
          else
            if u < 27 then
              (2,4,6,5,1)
            else
              (0,2,7,2,3)
        else
          if u < 30 then
            if u < 29 then
              (2,3,6,3,18)
            else
              (0,4,7,9,16)
          else
            if u < 31 then
              (1,2,6,9,18)
            else
              (0,1,7,1,16)
  else
    if u < 48 then
      if u < 40 then
        if u < 36 then
          if u < 34 then
            if u < 33 then
              (2,3,1,7,1)
            else
              (0,4,3,8,3)
          else
            if u < 35 then
              (1,2,1,8,1)
            else
              (0,1,3,11,3)
        else
          if u < 38 then
            if u < 37 then
              (1,4,1,10,18)
            else
              (0,2,3,4,16)
          else
            if u < 39 then
              (2,1,1,4,18)
            else
              (0,3,3,12,16)
      else
        if u < 44 then
          if u < 42 then
            if u < 41 then
              (2,4,6,2,1)
            else
              (0,2,7,6,3)
          else
            if u < 43 then
              (1,1,6,6,1)
            else
              (0,3,7,5,3)
        else
          if u < 46 then
            if u < 45 then
              (1,2,6,1,18)
            else
              (0,1,7,3,16)
          else
            if u < 47 then
              (2,3,6,3,18)
            else
              (0,4,7,9,16)
    else
      if u < 56 then
        if u < 52 then
          if u < 50 then
            if u < 49 then
              (2,1,1,4,1)
            else
              (0,3,3,12,3)
          else
            if u < 51 then
              (1,4,1,12,1)
            else
              (0,2,3,10,3)
        else
          if u < 54 then
            if u < 53 then
              (1,3,1,2,18)
            else
              (0,4,3,6,16)
          else
            if u < 55 then
              (2,2,1,6,18)
            else
              (0,1,3,5,16)
      else
        if u < 60 then
          if u < 58 then
            if u < 57 then
              (2,3,6,3,1)
            else
              (0,4,7,9,3)
          else
            if u < 59 then
              (1,2,6,9,1)
            else
              (0,1,7,1,3)
        else
          if u < 62 then
            if u < 61 then
              (1,4,6,8,18)
            else
              (0,2,7,11,16)
          else
            if u < 63 then
              (2,1,6,11,18)
            else
              (0,3,7,7,16)

private def t2 : NTree :=
  (.node 23411 (.node 14909 (.node 3409 (.node 2863 (.leaf 2845) (.node 3100 (.leaf 2863) (.leaf 3100))) (.node 3514 (.leaf 3409) (.node 4249 (.leaf 3514) (.leaf 4249)))) (.node 22139 (.node 18005 (.leaf 14909) (.node 19214 (.leaf 18005) (.leaf 19214))) (.node 22994 (.node 22751 (.leaf 22139) (.leaf 22751)) (.node 23405 (.leaf 22994) (.leaf 23405))))) (.node 31211 (.node 30590 (.node 27749 (.leaf 23411) (.node 29984 (.leaf 27749) (.leaf 29984))) (.node 30719 (.leaf 30590) (.node 30920 (.leaf 30719) (.leaf 30920)))) (.node 35705 (.node 32114 (.leaf 31211) (.node 34595 (.leaf 32114) (.leaf 34595))) (.node 37835 (.node 36434 (.leaf 35705) (.leaf 36434)) (.node 38594 (.leaf 37835) (.leaf 38594))))))

private def t4 : NTree :=
  (.node 28784 (.node 18674 (.node 17705 (.node 13814 (.node 13496 (.node 13319 (.leaf 6959) (.leaf 13319)) (.node 13604 (.leaf 13496) (.leaf 13604))) (.node 14834 (.node 14309 (.leaf 13814) (.leaf 14309)) (.node 16229 (.leaf 14834) (.node 16859 (.leaf 16229) (.leaf 16859))))) (.node 18341 (.node 18140 (.node 17870 (.leaf 17705) (.leaf 17870)) (.node 18335 (.leaf 18140) (.leaf 18335))) (.node 18539 (.node 18506 (.leaf 18341) (.leaf 18506)) (.node 18584 (.leaf 18539) (.node 18641 (.leaf 18584) (.leaf 18641)))))) (.node 26129 (.node 19031 (.node 18794 (.node 18776 (.leaf 18674) (.leaf 18776)) (.node 18959 (.leaf 18794) (.leaf 18959))) (.node 19160 (.node 19124 (.leaf 19031) (.leaf 19124)) (.node 19295 (.leaf 19160) (.node 26045 (.leaf 19295) (.leaf 26045))))) (.node 27179 (.node 26639 (.node 26450 (.leaf 26129) (.leaf 26450)) (.node 26954 (.leaf 26639) (.leaf 26954))) (.node 28619 (.node 27449 (.leaf 27179) (.leaf 27449)) (.node 28685 (.leaf 28619) (.node 28730 (.leaf 28685) (.leaf 28730))))))) (.node 37384 (.node 33884 (.node 29690 (.node 29564 (.node 29390 (.leaf 28784) (.leaf 29390)) (.node 29669 (.leaf 29564) (.leaf 29669))) (.node 32624 (.node 29774 (.leaf 29690) (.leaf 29774)) (.node 32699 (.leaf 32624) (.node 33359 (.leaf 32699) (.leaf 33359))))) (.node 37060 (.node 36655 (.node 34019 (.leaf 33884) (.leaf 34019)) (.node 36790 (.leaf 36655) (.leaf 36790))) (.node 37195 (.node 37093 (.leaf 37060) (.leaf 37093)) (.node 37219 (.leaf 37195) (.node 37348 (.leaf 37219) (.leaf 37348)))))) (.node 38050 (.node 37669 (.node 37420 (.node 37414 (.leaf 37384) (.leaf 37414)) (.node 37660 (.leaf 37420) (.leaf 37660))) (.node 37714 (.node 37675 (.leaf 37669) (.leaf 37675)) (.node 37840 (.leaf 37714) (.node 37879 (.leaf 37840) (.leaf 37879))))) (.node 38275 (.node 38173 (.node 38155 (.leaf 38050) (.leaf 38155)) (.node 38269 (.leaf 38173) (.leaf 38269))) (.node 38503 (.node 38389 (.leaf 38275) (.leaf 38389)) (.node 38560 (.leaf 38503) (.node 38563 (.leaf 38560) (.leaf 38563))))))))

private def t5 : NTree :=
  (.node 39584 (.node 39164 (.node 39011 (.node 38894 (.leaf 38804) (.leaf 38894)) (.node 39014 (.leaf 39011) (.node 39074 (.leaf 39014) (.leaf 39074)))) (.node 39230 (.node 39179 (.leaf 39164) (.leaf 39179)) (.node 39371 (.leaf 39230) (.node 39530 (.leaf 39371) (.leaf 39530))))) (.node 39965 (.node 39875 (.node 39866 (.leaf 39584) (.leaf 39866)) (.node 39884 (.leaf 39875) (.node 39914 (.leaf 39884) (.leaf 39914)))) (.node 40364 (.node 39974 (.leaf 39965) (.node 40055 (.leaf 39974) (.leaf 40055))) (.node 40385 (.leaf 40364) (.node 40559 (.leaf 40385) (.leaf 40559))))))

private def t6 : NTree :=
  (.node 26450 (.node 17549 (.node 14159 (.node 13169 (.node 8486 (.leaf 4235) (.node 13154 (.leaf 8486) (.leaf 13154))) (.node 13439 (.node 13430 (.leaf 13169) (.leaf 13430)) (.node 13529 (.leaf 13439) (.leaf 13529)))) (.node 14639 (.node 14471 (.leaf 14159) (.node 14585 (.leaf 14471) (.leaf 14585))) (.node 15329 (.node 15011 (.leaf 14639) (.leaf 15011)) (.node 17015 (.leaf 15329) (.leaf 17015))))) (.node 18620 (.node 17819 (.node 17654 (.leaf 17549) (.node 17684 (.leaf 17654) (.leaf 17684))) (.node 17969 (.node 17876 (.leaf 17819) (.leaf 17876)) (.node 18464 (.leaf 17969) (.leaf 18464)))) (.node 26024 (.node 19235 (.leaf 18620) (.node 19271 (.leaf 19235) (.leaf 19271))) (.node 26294 (.node 26069 (.leaf 26024) (.leaf 26069)) (.node 26384 (.leaf 26294) (.leaf 26384)))))) (.node 29630 (.node 28454 (.node 27866 (.node 27440 (.leaf 26450) (.node 27614 (.leaf 27440) (.leaf 27614))) (.node 28214 (.node 27875 (.leaf 27866) (.leaf 27875)) (.node 28319 (.leaf 28214) (.leaf 28319)))) (.node 29069 (.node 28475 (.leaf 28454) (.node 28484 (.leaf 28475) (.leaf 28484))) (.node 29225 (.node 29204 (.leaf 29069) (.leaf 29204)) (.node 29279 (.leaf 29225) (.leaf 29279))))) (.node 34211 (.node 32414 (.node 30005 (.leaf 29630) (.node 32369 (.leaf 30005) (.leaf 32369))) (.node 33029 (.node 32804 (.leaf 32414) (.leaf 32804)) (.node 33950 (.leaf 33029) (.leaf 33950)))) (.node 36895 (.node 36838 (.node 34220 (.leaf 34211) (.leaf 34220)) (.node 36844 (.leaf 36838) (.leaf 36844))) (.node 37753 (.node 37258 (.leaf 36895) (.leaf 37258)) (.node 38560 (.leaf 37753) (.leaf 38560)))))))

private def t8 : NTree :=
  (.node 22679 (.node 12329 (.node 4511 (.node 3940 (.leaf 3109) (.node 3943 (.leaf 3940) (.leaf 3943))) (.node 5009 (.leaf 4511) (.node 11006 (.leaf 5009) (.leaf 11006)))) (.node 22010 (.node 13061 (.leaf 12329) (.node 13556 (.leaf 13061) (.leaf 13556))) (.node 22016 (.leaf 22010) (.node 22631 (.leaf 22016) (.leaf 22631))))) (.node 30644 (.node 26945 (.node 22799 (.leaf 22679) (.node 25961 (.leaf 22799) (.leaf 25961))) (.node 30305 (.leaf 26945) (.node 30311 (.leaf 30305) (.leaf 30311)))) (.node 34541 (.node 32366 (.leaf 30644) (.node 34010 (.leaf 32366) (.leaf 34010))) (.node 34544 (.leaf 34541) (.node 36656 (.leaf 34544) (.leaf 36656))))))

private def t10 : NTree :=
  (.node 22016 (.leaf 3940) (.node 30305 (.leaf 22016) (.leaf 30305)))

private def t12 : NTree :=
  (.node 36769 (.node 29981 (.leaf 14900) (.leaf 29981)) (.node 36778 (.leaf 36769) (.leaf 36778)))

private def t13 : NTree :=
  (.leaf 38936)

private def t14 : NTree :=
  (.node 26090 (.node 18050 (.node 17555 (.leaf 13250) (.leaf 17555)) (.node 19046 (.leaf 18050) (.leaf 19046))) (.node 28820 (.node 28325 (.leaf 26090) (.leaf 28325)) (.node 36778 (.leaf 28820) (.leaf 36778))))

private def t16 : NTree :=
  (.node 27515 (.node 17354 (.node 6740 (.node 3433 (.node 2524 (.node 2518 (.leaf 2459) (.leaf 2518)) (.node 2575 (.leaf 2524) (.node 2938 (.leaf 2575) (.leaf 2938)))) (.node 4589 (.node 4145 (.leaf 3433) (.node 4240 (.leaf 4145) (.leaf 4240))) (.node 5849 (.leaf 4589) (.node 6005 (.leaf 5849) (.leaf 6005))))) (.node 14144 (.node 8471 (.node 7064 (.leaf 6740) (.leaf 7064)) (.node 11324 (.leaf 8471) (.node 13424 (.leaf 11324) (.leaf 13424)))) (.node 15641 (.node 14921 (.leaf 14144) (.node 14996 (.leaf 14921) (.leaf 14996))) (.node 16190 (.leaf 15641) (.node 17105 (.leaf 16190) (.leaf 17105)))))) (.node 22166 (.node 19196 (.node 17789 (.node 17399 (.leaf 17354) (.leaf 17399)) (.node 18014 (.leaf 17789) (.node 18935 (.leaf 18014) (.leaf 18935)))) (.node 21944 (.node 19205 (.leaf 19196) (.node 21839 (.leaf 19205) (.leaf 21839))) (.node 21974 (.leaf 21944) (.node 22109 (.leaf 21974) (.leaf 22109))))) (.node 23525 (.node 22259 (.node 22229 (.leaf 22166) (.leaf 22229)) (.node 22754 (.leaf 22259) (.node 22910 (.leaf 22754) (.leaf 22910)))) (.node 26294 (.node 23561 (.leaf 23525) (.node 25934 (.leaf 23561) (.leaf 25934))) (.node 26309 (.leaf 26294) (.node 27341 (.leaf 26309) (.leaf 27341))))))) (.node 33875 (.node 31214 (.node 29885 (.node 27830 (.node 27785 (.leaf 27515) (.leaf 27785)) (.node 27881 (.leaf 27830) (.node 28199 (.leaf 27881) (.leaf 28199)))) (.node 30599 (.node 30359 (.leaf 29885) (.node 30464 (.leaf 30359) (.leaf 30464))) (.node 30620 (.leaf 30599) (.node 30629 (.leaf 30620) (.leaf 30629))))) (.node 31775 (.node 31370 (.node 31349 (.leaf 31214) (.leaf 31349)) (.node 31409 (.leaf 31370) (.node 31424 (.leaf 31409) (.leaf 31424)))) (.node 32459 (.node 32150 (.leaf 31775) (.node 32369 (.leaf 32150) (.leaf 32369))) (.node 32561 (.leaf 32459) (.node 32885 (.leaf 32561) (.leaf 32885)))))) (.node 36035 (.node 34880 (.node 34310 (.node 34226 (.leaf 33875) (.leaf 34226)) (.node 34604 (.leaf 34310) (.node 34619 (.leaf 34604) (.leaf 34619)))) (.node 35609 (.node 34889 (.leaf 34880) (.node 34979 (.leaf 34889) (.leaf 34979))) (.node 35921 (.leaf 35609) (.node 35999 (.leaf 35921) (.leaf 35999))))) (.node 37109 (.node 36749 (.node 36089 (.leaf 36035) (.node 36461 (.leaf 36089) (.leaf 36461))) (.node 36794 (.leaf 36749) (.node 37019 (.leaf 36794) (.leaf 37019)))) (.node 38339 (.node 37175 (.leaf 37109) (.node 38165 (.leaf 37175) (.leaf 38165))) (.node 38591 (.leaf 38339) (.node 38600 (.leaf 38591) (.leaf 38600))))))))

private def t18 : NTree :=
  (.node 22961 (.node 17354 (.node 4078 (.leaf 3685) (.leaf 4078)) (.node 22424 (.leaf 17354) (.leaf 22424))) (.node 30434 (.node 23150 (.leaf 22961) (.leaf 23150)) (.node 35594 (.leaf 30434) (.node 37019 (.leaf 35594) (.leaf 37019)))))

private def t20 : NTree :=
  (.node 36685 (.node 18839 (.node 17711 (.leaf 17489) (.node 17879 (.leaf 17711) (.leaf 17879))) (.node 29234 (.node 28070 (.leaf 18839) (.leaf 28070)) (.node 29465 (.leaf 29234) (.leaf 29465)))) (.node 37909 (.node 37255 (.node 36919 (.leaf 36685) (.leaf 36919)) (.node 37408 (.leaf 37255) (.leaf 37408))) (.node 38314 (.node 38230 (.leaf 37909) (.leaf 38230)) (.node 38383 (.leaf 38314) (.leaf 38383)))))

private def t21 : NTree :=
  (.node 40295 (.node 39149 (.leaf 38879) (.leaf 39149)) (.node 40721 (.leaf 40295) (.node 40730 (.leaf 40721) (.leaf 40730))))

private def t22 : NTree :=
  (.node 28610 (.node 17981 (.node 16475 (.node 14315 (.leaf 13601) (.leaf 14315)) (.node 17840 (.leaf 16475) (.leaf 17840))) (.node 26456 (.node 18791 (.leaf 17981) (.leaf 18791)) (.node 27170 (.leaf 26456) (.leaf 27170)))) (.node 33515 (.node 29360 (.node 28646 (.leaf 28610) (.leaf 28646)) (.node 32966 (.leaf 29360) (.leaf 32966))) (.node 38080 (.node 37069 (.leaf 33515) (.leaf 37069)) (.node 38503 (.leaf 38080) (.leaf 38503)))))

private def t24 : NTree :=
  (.node 23336 (.node 12161 (.node 5990 (.leaf 2458) (.node 11165 (.leaf 5990) (.leaf 11165))) (.node 21845 (.node 13220 (.leaf 12161) (.leaf 13220)) (.node 22340 (.leaf 21845) (.leaf 22340)))) (.node 30965 (.node 27614 (.node 26120 (.leaf 23336) (.leaf 26120)) (.node 30470 (.leaf 27614) (.leaf 30470))) (.node 34700 (.node 33029 (.leaf 30965) (.leaf 33029)) (.node 36815 (.leaf 34700) (.leaf 36815)))))

private def t26 : NTree :=
  (.leaf 2944)

private def t28 : NTree :=
  (.node 37768 (.leaf 18545) (.node 38089 (.leaf 37768) (.leaf 38089)))

private def t29 : NTree :=
  (.leaf 39095)

private def t30 : NTree :=
  (.node 27749 (.node 19214 (.leaf 14909) (.leaf 19214)) (.node 29984 (.leaf 27749) (.leaf 29984)))

private def t32 : NTree :=
  (.node 23414 (.node 18869 (.node 4069 (.node 3355 (.node 3028 (.leaf 2773) (.leaf 3028)) (.node 3394 (.leaf 3355) (.leaf 3394))) (.node 13394 (.node 4243 (.leaf 4069) (.leaf 4243)) (.node 17609 (.leaf 13394) (.node 17684 (.leaf 17609) (.leaf 17684))))) (.node 22796 (.node 22160 (.node 19004 (.leaf 18869) (.leaf 19004)) (.node 22430 (.leaf 22160) (.node 22625 (.leaf 22430) (.leaf 22625)))) (.node 22874 (.node 22829 (.leaf 22796) (.leaf 22829)) (.node 22931 (.leaf 22874) (.node 23084 (.leaf 22931) (.leaf 23084)))))) (.node 34946 (.node 30929 (.node 29099 (.node 23450 (.leaf 23414) (.leaf 23450)) (.node 29729 (.leaf 29099) (.node 30764 (.leaf 29729) (.leaf 30764)))) (.node 31814 (.node 31709 (.leaf 30929) (.leaf 31709)) (.node 31835 (.leaf 31814) (.node 34769 (.leaf 31835) (.leaf 34769))))) (.node 37175 (.node 35759 (.node 35054 (.leaf 34946) (.leaf 35054)) (.node 36284 (.leaf 35759) (.node 36770 (.leaf 36284) (.leaf 36770)))) (.node 37679 (.node 37364 (.leaf 37175) (.leaf 37364)) (.node 37904 (.leaf 37679) (.node 38174 (.leaf 37904) (.leaf 38174)))))))

private def t34 : NTree :=
  (.node 30464 (.node 21839 (.node 17354 (.node 2938 (.node 2524 (.leaf 2518) (.node 2575 (.leaf 2524) (.leaf 2575))) (.node 4240 (.node 3433 (.leaf 2938) (.leaf 3433)) (.node 14921 (.leaf 4240) (.leaf 14921)))) (.node 18014 (.node 17399 (.leaf 17354) (.node 17789 (.leaf 17399) (.leaf 17789))) (.node 19196 (.node 18935 (.leaf 18014) (.leaf 18935)) (.node 19205 (.leaf 19196) (.leaf 19205))))) (.node 22910 (.node 22109 (.node 21944 (.leaf 21839) (.node 21974 (.leaf 21944) (.leaf 21974))) (.node 22259 (.node 22166 (.leaf 22109) (.leaf 22166)) (.node 22754 (.leaf 22259) (.leaf 22754)))) (.node 27830 (.node 23525 (.leaf 22910) (.node 23561 (.leaf 23525) (.leaf 23561))) (.node 29885 (.node 28199 (.leaf 27830) (.leaf 28199)) (.node 30359 (.leaf 29885) (.leaf 30359)))))) (.node 34979 (.node 31424 (.node 30629 (.node 30599 (.leaf 30464) (.node 30620 (.leaf 30599) (.leaf 30620))) (.node 31349 (.node 31214 (.leaf 30629) (.leaf 31214)) (.node 31370 (.leaf 31349) (.leaf 31370)))) (.node 34604 (.node 31775 (.leaf 31424) (.node 32150 (.leaf 31775) (.leaf 32150))) (.node 34880 (.node 34619 (.leaf 34604) (.leaf 34619)) (.node 34889 (.leaf 34880) (.leaf 34889))))) (.node 36794 (.node 36035 (.node 35609 (.leaf 34979) (.node 35921 (.leaf 35609) (.leaf 35921))) (.node 36461 (.node 36089 (.leaf 36035) (.leaf 36089)) (.node 36749 (.leaf 36461) (.leaf 36749)))) (.node 38165 (.node 37109 (.node 37019 (.leaf 36794) (.leaf 37019)) (.node 37175 (.leaf 37109) (.leaf 37175))) (.node 38591 (.node 38339 (.leaf 38165) (.leaf 38339)) (.node 38600 (.leaf 38591) (.leaf 38600)))))))

private def t36 : NTree :=
  (.node 27836 (.node 17759 (.node 14309 (.node 13325 (.node 6815 (.leaf 2495) (.leaf 6815)) (.node 13655 (.leaf 13325) (.node 14144 (.leaf 13655) (.leaf 14144)))) (.node 17345 (.node 15320 (.leaf 14309) (.node 15455 (.leaf 15320) (.leaf 15455))) (.node 17351 (.leaf 17345) (.node 17486 (.leaf 17351) (.leaf 17486))))) (.node 18800 (.node 18536 (.node 18134 (.leaf 17759) (.node 18461 (.leaf 18134) (.leaf 18461))) (.node 18641 (.leaf 18536) (.node 18794 (.leaf 18641) (.leaf 18794)))) (.node 26210 (.node 19286 (.leaf 18800) (.node 26126 (.leaf 19286) (.leaf 26126))) (.node 26294 (.leaf 26210) (.node 27449 (.leaf 26294) (.leaf 27449)))))) (.node 32570 (.node 28619 (.node 28289 (.node 28184 (.leaf 27836) (.leaf 28184)) (.node 28310 (.leaf 28289) (.node 28445 (.leaf 28310) (.leaf 28445)))) (.node 29690 (.node 29471 (.leaf 28619) (.node 29555 (.leaf 29471) (.leaf 29555))) (.node 29930 (.leaf 29690) (.node 32369 (.leaf 29930) (.leaf 32369))))) (.node 37174 (.node 33350 (.node 32630 (.leaf 32570) (.node 32801 (.leaf 32630) (.leaf 32801))) (.node 34019 (.leaf 33350) (.node 34205 (.leaf 34019) (.leaf 34205)))) (.node 37825 (.node 37399 (.leaf 37174) (.node 37750 (.leaf 37399) (.leaf 37750))) (.node 37843 (.leaf 37825) (.node 38575 (.leaf 37843) (.leaf 38575)))))))

private def t38 : NTree :=
  (.node 37909 (.node 37255 (.node 36919 (.leaf 36685) (.leaf 36919)) (.node 37408 (.leaf 37255) (.leaf 37408))) (.node 38314 (.node 38230 (.leaf 37909) (.leaf 38230)) (.node 38383 (.leaf 38314) (.leaf 38383))))

private def t39 : NTree :=
  (.node 40295 (.node 39149 (.leaf 38879) (.leaf 39149)) (.node 40721 (.leaf 40295) (.node 40730 (.leaf 40721) (.leaf 40730))))

private def t40 : NTree :=
  (.node 32126 (.leaf 2449) (.node 36350 (.leaf 32126) (.leaf 36350)))

private def t42 : NTree :=
  (.node 30470 (.node 22340 (.node 21845 (.leaf 2458) (.leaf 21845)) (.node 23336 (.leaf 22340) (.leaf 23336))) (.node 34700 (.node 30965 (.leaf 30470) (.leaf 30965)) (.node 36815 (.leaf 34700) (.leaf 36815))))

private def t44 : NTree :=
  (.node 26594 (.node 14744 (.leaf 14576) (.node 18554 (.leaf 14744) (.leaf 18554))) (.node 29654 (.node 27575 (.leaf 26594) (.leaf 27575)) (.node 36940 (.leaf 29654) (.leaf 36940))))

private def t46 : NTree :=
  (.node 38089 (.leaf 37768) (.leaf 38089))

private def t47 : NTree :=
  (.leaf 39095)

private def t48 : NTree :=
  (.node 22001 (.node 3910 (.leaf 2599) (.node 21779 (.leaf 3910) (.leaf 21779))) (.node 30215 (.node 23129 (.leaf 22001) (.leaf 23129)) (.node 31610 (.leaf 30215) (.leaf 31610))))

private def t50 : NTree :=
  (.node 29345 (.node 18500 (.node 4183 (.node 3760 (.leaf 2749) (.leaf 3760)) (.node 17951 (.leaf 4183) (.leaf 17951))) (.node 22271 (.node 22130 (.leaf 18500) (.leaf 22130)) (.node 23081 (.leaf 22271) (.leaf 23081)))) (.node 35051 (.node 30791 (.node 30755 (.leaf 29345) (.leaf 30755)) (.node 31505 (.leaf 30791) (.leaf 31505))) (.node 37181 (.node 35765 (.leaf 35051) (.leaf 35765)) (.node 37895 (.leaf 37181) (.leaf 37895)))))

private def t52 : NTree :=
  (.node 18344 (.node 14255 (.node 8474 (.leaf 4154) (.leaf 8474)) (.node 14984 (.leaf 14255) (.node 17114 (.leaf 14984) (.leaf 17114)))) (.node 34229 (.node 27869 (.leaf 18344) (.node 29969 (.leaf 27869) (.leaf 29969))) (.node 36748 (.leaf 34229) (.node 37015 (.leaf 36748) (.leaf 37015)))))

private def t54 : NTree :=
  (.node 38578 (.leaf 37339) (.leaf 38578))

private def t55 : NTree :=
  (.node 40025 (.leaf 39311) (.leaf 40025))

private def t56 : NTree :=
  (.node 22835 (.leaf 3448) (.leaf 22835))

private def t58 : NTree :=
  (.node 36359 (.node 32129 (.leaf 23504) (.leaf 32129)) (.node 38474 (.leaf 36359) (.leaf 38474)))

private def t60 : NTree :=
  (.node 28160 (.leaf 17726) (.node 37924 (.leaf 28160) (.leaf 37924)))

private def t62 : NTree :=
  (.leaf 38425)

private def t63 : NTree :=
  (.leaf 40754)

private def tree (m : ℕ) : NTree :=
  if m < 32 then
    if m < 16 then
      if m < 8 then
        if m < 4 then
          if m < 2 then
            if m < 1 then
              .nil
            else
              .nil
          else
            if m < 3 then
              t2
            else
              .nil
        else
          if m < 6 then
            if m < 5 then
              t4
            else
              t5
          else
            if m < 7 then
              t6
            else
              .nil
      else
        if m < 12 then
          if m < 10 then
            if m < 9 then
              t8
            else
              .nil
          else
            if m < 11 then
              t10
            else
              .nil
        else
          if m < 14 then
            if m < 13 then
              t12
            else
              t13
          else
            if m < 15 then
              t14
            else
              .nil
    else
      if m < 24 then
        if m < 20 then
          if m < 18 then
            if m < 17 then
              t16
            else
              .nil
          else
            if m < 19 then
              t18
            else
              .nil
        else
          if m < 22 then
            if m < 21 then
              t20
            else
              t21
          else
            if m < 23 then
              t22
            else
              .nil
      else
        if m < 28 then
          if m < 26 then
            if m < 25 then
              t24
            else
              .nil
          else
            if m < 27 then
              t26
            else
              .nil
        else
          if m < 30 then
            if m < 29 then
              t28
            else
              t29
          else
            if m < 31 then
              t30
            else
              .nil
  else
    if m < 48 then
      if m < 40 then
        if m < 36 then
          if m < 34 then
            if m < 33 then
              t32
            else
              .nil
          else
            if m < 35 then
              t34
            else
              .nil
        else
          if m < 38 then
            if m < 37 then
              t36
            else
              .nil
          else
            if m < 39 then
              t38
            else
              t39
      else
        if m < 44 then
          if m < 42 then
            if m < 41 then
              t40
            else
              .nil
          else
            if m < 43 then
              t42
            else
              .nil
        else
          if m < 46 then
            if m < 45 then
              t44
            else
              .nil
          else
            if m < 47 then
              t46
            else
              t47
    else
      if m < 56 then
        if m < 52 then
          if m < 50 then
            if m < 49 then
              t48
            else
              .nil
          else
            if m < 51 then
              t50
            else
              .nil
        else
          if m < 54 then
            if m < 53 then
              t52
            else
              .nil
          else
            if m < 55 then
              t54
            else
              t55
      else
        if m < 60 then
          if m < 58 then
            if m < 57 then
              t56
            else
              .nil
          else
            if m < 59 then
              t58
            else
              .nil
        else
          if m < 62 then
            if m < 61 then
              t60
            else
              .nil
          else
            if m < 63 then
              t62
            else
              t63

private theorem hdmod : ∀ u : Fin 64, dmod u.val = maskMod5 primes u.val := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s2 : (tree 2).all (closedRow5 6 dmod tree 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : (tree 4).all (closedRow5 6 dmod tree 4) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s5 : (tree 5).all (closedRow5 6 dmod tree 5) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : (tree 6).all (closedRow5 6 dmod tree 6) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : (tree 8).all (closedRow5 6 dmod tree 8) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : (tree 10).all (closedRow5 6 dmod tree 10) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : (tree 12).all (closedRow5 6 dmod tree 12) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s13 : (tree 13).all (closedRow5 6 dmod tree 13) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : (tree 14).all (closedRow5 6 dmod tree 14) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : (tree 16).all (closedRow5 6 dmod tree 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : (tree 18).all (closedRow5 6 dmod tree 18) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : (tree 20).all (closedRow5 6 dmod tree 20) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s21 : (tree 21).all (closedRow5 6 dmod tree 21) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : (tree 22).all (closedRow5 6 dmod tree 22) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : (tree 24).all (closedRow5 6 dmod tree 24) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : (tree 26).all (closedRow5 6 dmod tree 26) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : (tree 28).all (closedRow5 6 dmod tree 28) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s29 : (tree 29).all (closedRow5 6 dmod tree 29) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : (tree 30).all (closedRow5 6 dmod tree 30) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : (tree 32).all (closedRow5 6 dmod tree 32) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s34 : (tree 34).all (closedRow5 6 dmod tree 34) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : (tree 36).all (closedRow5 6 dmod tree 36) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : (tree 38).all (closedRow5 6 dmod tree 38) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s39 : (tree 39).all (closedRow5 6 dmod tree 39) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : (tree 40).all (closedRow5 6 dmod tree 40) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : (tree 42).all (closedRow5 6 dmod tree 42) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : (tree 44).all (closedRow5 6 dmod tree 44) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s46 : (tree 46).all (closedRow5 6 dmod tree 46) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s47 : (tree 47).all (closedRow5 6 dmod tree 47) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : (tree 48).all (closedRow5 6 dmod tree 48) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : (tree 50).all (closedRow5 6 dmod tree 50) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s52 : (tree 52).all (closedRow5 6 dmod tree 52) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s54 : (tree 54).all (closedRow5 6 dmod tree 54) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s55 : (tree 55).all (closedRow5 6 dmod tree 55) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : (tree 56).all (closedRow5 6 dmod tree 56) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : (tree 58).all (closedRow5 6 dmod tree 58) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : (tree 60).all (closedRow5 6 dmod tree 60) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s62 : (tree 62).all (closedRow5 6 dmod tree 62) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : (tree 63).all (closedRow5 6 dmod tree 63) = true := by decide +kernel

private theorem hclosed : ∀ m, 1 ≤ m → m < 64 → (tree m).all (closedRow5 6 dmod tree m) = true :=
  (split_range 1 32 64 (split_range 1 16 32 (split_range 1 8 16 (split_range 1 4 8 (split_range 1 2 4 (single_range 1 rfl) (split_range 2 3 4 (single_range 2 s2) (single_range 3 rfl))) (split_range 4 6 8 (split_range 4 5 6 (single_range 4 s4) (single_range 5 s5)) (split_range 6 7 8 (single_range 6 s6) (single_range 7 rfl)))) (split_range 8 12 16 (split_range 8 10 12 (split_range 8 9 10 (single_range 8 s8) (single_range 9 rfl)) (split_range 10 11 12 (single_range 10 s10) (single_range 11 rfl))) (split_range 12 14 16 (split_range 12 13 14 (single_range 12 s12) (single_range 13 s13)) (split_range 14 15 16 (single_range 14 s14) (single_range 15 rfl))))) (split_range 16 24 32 (split_range 16 20 24 (split_range 16 18 20 (split_range 16 17 18 (single_range 16 s16) (single_range 17 rfl)) (split_range 18 19 20 (single_range 18 s18) (single_range 19 rfl))) (split_range 20 22 24 (split_range 20 21 22 (single_range 20 s20) (single_range 21 s21)) (split_range 22 23 24 (single_range 22 s22) (single_range 23 rfl)))) (split_range 24 28 32 (split_range 24 26 28 (split_range 24 25 26 (single_range 24 s24) (single_range 25 rfl)) (split_range 26 27 28 (single_range 26 s26) (single_range 27 rfl))) (split_range 28 30 32 (split_range 28 29 30 (single_range 28 s28) (single_range 29 s29)) (split_range 30 31 32 (single_range 30 s30) (single_range 31 rfl)))))) (split_range 32 48 64 (split_range 32 40 48 (split_range 32 36 40 (split_range 32 34 36 (split_range 32 33 34 (single_range 32 s32) (single_range 33 rfl)) (split_range 34 35 36 (single_range 34 s34) (single_range 35 rfl))) (split_range 36 38 40 (split_range 36 37 38 (single_range 36 s36) (single_range 37 rfl)) (split_range 38 39 40 (single_range 38 s38) (single_range 39 s39)))) (split_range 40 44 48 (split_range 40 42 44 (split_range 40 41 42 (single_range 40 s40) (single_range 41 rfl)) (split_range 42 43 44 (single_range 42 s42) (single_range 43 rfl))) (split_range 44 46 48 (split_range 44 45 46 (single_range 44 s44) (single_range 45 rfl)) (split_range 46 47 48 (single_range 46 s46) (single_range 47 s47))))) (split_range 48 56 64 (split_range 48 52 56 (split_range 48 50 52 (split_range 48 49 50 (single_range 48 s48) (single_range 49 rfl)) (split_range 50 51 52 (single_range 50 s50) (single_range 51 rfl))) (split_range 52 54 56 (split_range 52 53 54 (single_range 52 s52) (single_range 53 rfl)) (split_range 54 55 56 (single_range 54 s54) (single_range 55 s55)))) (split_range 56 60 64 (split_range 56 58 60 (split_range 56 57 58 (single_range 56 s56) (single_range 57 rfl)) (split_range 58 59 60 (single_range 58 s58) (single_range 59 rfl))) (split_range 60 62 64 (split_range 60 61 62 (single_range 60 s60) (single_range 61 rfl)) (split_range 62 63 64 (single_range 62 s62) (single_range 63 s63)))))))

theorem test : MultiplierTest Q5 209 :=
  obstruction5 (r := 209) (k := 6) (B := 7) primes dmod tree
    rfl (by decide +kernel) (certified (by decide)) (by decide) (by decide)
    hdmod (by decide +kernel) hclosed

end Case209

namespace Case215

private abbrev primes : List ℕ := [3, 11, 9084611, 2932031007403, 59904608378705661377430182608711698924130721]

private def dmod (u : ℕ) : Mod5 :=
  if u < 16 then
    if u < 8 then
      if u < 4 then
        if u < 2 then
          if u < 1 then
            (1,1,1,1,1)
          else
            (0,3,3,3,3)
        else
          if u < 3 then
            (2,1,0,11,11)
          else
            (0,3,0,7,14)
      else
        if u < 6 then
          if u < 5 then
            (2,1,8,3,8)
          else
            (0,3,2,9,5)
        else
          if u < 7 then
            (1,1,0,7,12)
          else
            (0,3,0,8,17)
    else
      if u < 12 then
        if u < 10 then
          if u < 9 then
            (1,3,3,4,5)
          else
            (0,4,9,12,15)
        else
          if u < 11 then
            (2,3,0,5,17)
          else
            (0,4,0,2,13)
      else
        if u < 14 then
          if u < 13 then
            (2,3,2,12,2)
          else
            (0,4,6,10,6)
        else
          if u < 15 then
            (1,3,0,2,3)
          else
            (0,4,0,6,9)
  else
    if u < 24 then
      if u < 20 then
        if u < 18 then
          if u < 17 then
            (2,1,5,10,16)
          else
            (0,3,4,4,10)
        else
          if u < 19 then
            (1,1,0,6,5)
          else
            (0,3,0,5,15)
      else
        if u < 22 then
          if u < 21 then
            (1,1,7,4,14)
          else
            (0,3,10,12,4)
        else
          if u < 23 then
            (2,1,0,5,2)
          else
            (0,3,0,2,6)
    else
      if u < 28 then
        if u < 26 then
          if u < 25 then
            (2,3,4,1,4)
          else
            (0,4,1,3,12)
        else
          if u < 27 then
            (1,3,0,11,6)
          else
            (0,4,0,7,18)
      else
        if u < 30 then
          if u < 29 then
            (1,3,10,3,13)
          else
            (0,4,8,9,1)
        else
          if u < 31 then
            (2,3,0,7,10)
          else
            (0,4,0,8,11)

private def t2 : NTree :=
  (.node 15899 (.node 8129 (.node 6794 (.node 5894 (.leaf 4064) (.leaf 5894)) (.node 7198 (.leaf 6794) (.leaf 7198))) (.node 11104 (.node 8894 (.leaf 8129) (.leaf 8894)) (.node 11435 (.leaf 11104) (.node 14339 (.leaf 11435) (.leaf 14339))))) (.node 23908 (.node 22169 (.node 21649 (.leaf 15899) (.leaf 21649)) (.node 23584 (.leaf 22169) (.leaf 23584))) (.node 28679 (.node 27464 (.leaf 23908) (.leaf 27464)) (.node 31379 (.leaf 28679) (.node 34109 (.leaf 31379) (.leaf 34109))))))

private def t3 : NTree :=
  (.node 30356 (.node 15785 (.leaf 15320) (.leaf 15785)) (.node 33731 (.leaf 30356) (.leaf 33731)))

private def t4 : NTree :=
  (.node 28619 (.node 16894 (.node 11309 (.node 4499 (.leaf 3905) (.leaf 4499)) (.node 11405 (.leaf 11309) (.node 14309 (.leaf 11405) (.leaf 14309)))) (.node 17944 (.node 17519 (.leaf 16894) (.node 17789 (.leaf 17519) (.leaf 17789))) (.node 27449 (.leaf 17944) (.node 28199 (.leaf 27449) (.leaf 28199))))) (.node 34694 (.node 32758 (.node 30944 (.leaf 28619) (.leaf 30944)) (.node 33103 (.leaf 32758) (.node 34019 (.leaf 33103) (.leaf 34019)))) (.node 36298 (.node 35584 (.leaf 34694) (.node 35674 (.leaf 35584) (.leaf 35674))) (.node 37724 (.leaf 36298) (.node 40378 (.leaf 37724) (.leaf 40378))))))

private def t5 : NTree :=
  (.node 24500 (.node 12755 (.leaf 10031) (.node 14111 (.leaf 12755) (.leaf 14111))) (.node 25691 (.node 25385 (.leaf 24500) (.leaf 25385)) (.node 26270 (.leaf 25691) (.leaf 26270))))

private def t6 : NTree :=
  (.node 28078 (.node 15344 (.leaf 11579) (.leaf 15344)) (.node 40129 (.leaf 28078) (.leaf 40129)))

private def t8 : NTree :=
  (.node 17405 (.node 9820 (.node 8330 (.leaf 7840) (.node 9355 (.leaf 8330) (.leaf 9355))) (.node 13780 (.node 12610 (.leaf 9820) (.leaf 12610)) (.node 15260 (.leaf 13780) (.leaf 15260)))) (.node 30340 (.node 28400 (.node 26155 (.leaf 17405) (.leaf 26155)) (.node 30260 (.leaf 28400) (.leaf 30260))) (.node 36680 (.node 33545 (.leaf 30340) (.leaf 33545)) (.node 39845 (.leaf 36680) (.leaf 39845)))))

private def t10 : NTree :=
  (.node 14945 (.node 11620 (.leaf 9800) (.leaf 11620)) (.node 24940 (.leaf 14945) (.node 27880 (.leaf 24940) (.leaf 27880))))

private def t11 : NTree :=
  (.node 22829 (.leaf 5069) (.node 31709 (.leaf 22829) (.leaf 31709)))

private def t12 : NTree :=
  (.node 25330 (.node 14870 (.leaf 13165) (.leaf 14870)) (.node 26150 (.leaf 25330) (.node 30805 (.leaf 26150) (.leaf 30805))))

private def t13 : NTree :=
  (.node 36674 (.leaf 34904) (.leaf 36674))

private def t14 : NTree :=
  (.leaf 9295)

private def t16 : NTree :=
  (.node 22439 (.node 12484 (.node 6269 (.node 5899 (.leaf 3839) (.leaf 5899)) (.node 7844 (.leaf 6269) (.node 9799 (.leaf 7844) (.leaf 9799)))) (.node 14143 (.node 12539 (.leaf 12484) (.leaf 12539)) (.node 17489 (.leaf 14143) (.node 22108 (.leaf 17489) (.leaf 22108))))) (.node 30470 (.node 25654 (.node 25079 (.leaf 22439) (.leaf 25079)) (.node 26008 (.leaf 25654) (.node 27313 (.leaf 26008) (.leaf 27313)))) (.node 37124 (.node 30524 (.leaf 30470) (.node 35639 (.leaf 30524) (.leaf 35639))) (.node 40319 (.leaf 37124) (.node 40454 (.leaf 40319) (.leaf 40454))))))

private def t17 : NTree :=
  (.node 17525 (.node 7310 (.leaf 4586) (.node 16946 (.leaf 7310) (.leaf 16946))) (.node 22685 (.leaf 17525) (.node 37376 (.leaf 22685) (.leaf 37376))))

private def t18 : NTree :=
  (.node 16229 (.node 9214 (.node 6959 (.leaf 6365) (.leaf 6959)) (.node 13334 (.leaf 9214) (.node 15299 (.leaf 13334) (.leaf 15299)))) (.node 27044 (.node 19019 (.leaf 16229) (.node 25468 (.leaf 19019) (.leaf 25468))) (.node 28814 (.leaf 27044) (.node 32744 (.leaf 28814) (.leaf 32744)))))

private def t20 : NTree :=
  (.node 23849 (.node 16258 (.leaf 10175) (.node 22694 (.leaf 16258) (.leaf 22694))) (.node 31429 (.node 30569 (.leaf 23849) (.leaf 30569)) (.node 34589 (.leaf 31429) (.leaf 34589))))

private def t22 : NTree :=
  (.leaf 32053)

private def t23 : NTree :=
  (.node 37850 (.leaf 35126) (.leaf 37850))

private def t24 : NTree :=
  (.node 6185 (.leaf 4255) (.node 21865 (.leaf 6185) (.leaf 21865)))

private def t25 : NTree :=
  (.node 8009 (.leaf 2849) (.leaf 8009))

private def t26 : NTree :=
  (.node 35710 (.leaf 2765) (.leaf 35710))

private def t28 : NTree :=
  (.node 37865 (.leaf 5860) (.leaf 37865))

private def t30 : NTree :=
  (.leaf 38425)

private def t31 : NTree :=
  (.leaf 40754)

private def tree (m : ℕ) : NTree :=
  if m < 16 then
    if m < 8 then
      if m < 4 then
        if m < 2 then
          if m < 1 then
            .nil
          else
            .nil
        else
          if m < 3 then
            t2
          else
            t3
      else
        if m < 6 then
          if m < 5 then
            t4
          else
            t5
        else
          if m < 7 then
            t6
          else
            .nil
    else
      if m < 12 then
        if m < 10 then
          if m < 9 then
            t8
          else
            .nil
        else
          if m < 11 then
            t10
          else
            t11
      else
        if m < 14 then
          if m < 13 then
            t12
          else
            t13
        else
          if m < 15 then
            t14
          else
            .nil
  else
    if m < 24 then
      if m < 20 then
        if m < 18 then
          if m < 17 then
            t16
          else
            t17
        else
          if m < 19 then
            t18
          else
            .nil
      else
        if m < 22 then
          if m < 21 then
            t20
          else
            .nil
        else
          if m < 23 then
            t22
          else
            t23
    else
      if m < 28 then
        if m < 26 then
          if m < 25 then
            t24
          else
            t25
        else
          if m < 27 then
            t26
          else
            .nil
      else
        if m < 30 then
          if m < 29 then
            t28
          else
            .nil
        else
          if m < 31 then
            t30
          else
            t31

private theorem hdmod : ∀ u : Fin 32, dmod u.val = maskMod5 primes u.val := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s2 : (tree 2).all (closedRow5 5 dmod tree 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s3 : (tree 3).all (closedRow5 5 dmod tree 3) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : (tree 4).all (closedRow5 5 dmod tree 4) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s5 : (tree 5).all (closedRow5 5 dmod tree 5) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : (tree 6).all (closedRow5 5 dmod tree 6) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : (tree 8).all (closedRow5 5 dmod tree 8) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : (tree 10).all (closedRow5 5 dmod tree 10) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s11 : (tree 11).all (closedRow5 5 dmod tree 11) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : (tree 12).all (closedRow5 5 dmod tree 12) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s13 : (tree 13).all (closedRow5 5 dmod tree 13) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : (tree 14).all (closedRow5 5 dmod tree 14) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : (tree 16).all (closedRow5 5 dmod tree 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s17 : (tree 17).all (closedRow5 5 dmod tree 17) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : (tree 18).all (closedRow5 5 dmod tree 18) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : (tree 20).all (closedRow5 5 dmod tree 20) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : (tree 22).all (closedRow5 5 dmod tree 22) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s23 : (tree 23).all (closedRow5 5 dmod tree 23) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : (tree 24).all (closedRow5 5 dmod tree 24) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s25 : (tree 25).all (closedRow5 5 dmod tree 25) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : (tree 26).all (closedRow5 5 dmod tree 26) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : (tree 28).all (closedRow5 5 dmod tree 28) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : (tree 30).all (closedRow5 5 dmod tree 30) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s31 : (tree 31).all (closedRow5 5 dmod tree 31) = true := by decide +kernel

private theorem hclosed : ∀ m, 1 ≤ m → m < 32 → (tree m).all (closedRow5 5 dmod tree m) = true :=
  (split_range 1 16 32 (split_range 1 8 16 (split_range 1 4 8 (split_range 1 2 4 (single_range 1 rfl) (split_range 2 3 4 (single_range 2 s2) (single_range 3 s3))) (split_range 4 6 8 (split_range 4 5 6 (single_range 4 s4) (single_range 5 s5)) (split_range 6 7 8 (single_range 6 s6) (single_range 7 rfl)))) (split_range 8 12 16 (split_range 8 10 12 (split_range 8 9 10 (single_range 8 s8) (single_range 9 rfl)) (split_range 10 11 12 (single_range 10 s10) (single_range 11 s11))) (split_range 12 14 16 (split_range 12 13 14 (single_range 12 s12) (single_range 13 s13)) (split_range 14 15 16 (single_range 14 s14) (single_range 15 rfl))))) (split_range 16 24 32 (split_range 16 20 24 (split_range 16 18 20 (split_range 16 17 18 (single_range 16 s16) (single_range 17 s17)) (split_range 18 19 20 (single_range 18 s18) (single_range 19 rfl))) (split_range 20 22 24 (split_range 20 21 22 (single_range 20 s20) (single_range 21 rfl)) (split_range 22 23 24 (single_range 22 s22) (single_range 23 s23)))) (split_range 24 28 32 (split_range 24 26 28 (split_range 24 25 26 (single_range 24 s24) (single_range 25 s25)) (split_range 26 27 28 (single_range 26 s26) (single_range 27 rfl))) (split_range 28 30 32 (split_range 28 29 30 (single_range 28 s28) (single_range 29 rfl)) (split_range 30 31 32 (single_range 30 s30) (single_range 31 s31))))))

theorem test : MultiplierTest Q5 215 :=
  obstruction5 (r := 215) (k := 5) (B := 6) primes dmod tree
    rfl (by decide +kernel) (certified (by decide)) (by decide) (by decide)
    hdmod (by decide +kernel) hclosed

end Case215

namespace Case221

private abbrev primes : List ℕ := [3, 443, 2731, 43691, 4714692062809, 4507513575406446515845401458366741487526913]

private def dmod (u : ℕ) : Mod5 :=
  if u < 32 then
    if u < 16 then
      if u < 8 then
        if u < 4 then
          if u < 2 then
            if u < 1 then
              (1,1,1,1,1)
            else
              (0,3,3,3,3)
          else
            if u < 3 then
              (2,3,3,1,6)
            else
              (0,4,9,3,18)
        else
          if u < 6 then
            if u < 5 then
              (1,1,3,1,14)
            else
              (0,3,9,3,4)
          else
            if u < 7 then
              (2,3,9,1,8)
            else
              (0,4,5,3,5)
      else
        if u < 12 then
          if u < 10 then
            if u < 9 then
              (2,1,10,11,10)
            else
              (0,3,8,7,11)
          else
            if u < 11 then
              (1,3,8,11,3)
            else
              (0,4,2,7,9)
        else
          if u < 14 then
            if u < 13 then
              (2,1,8,11,7)
            else
              (0,3,2,7,2)
          else
            if u < 15 then
              (1,3,2,11,4)
            else
              (0,4,6,7,12)
    else
      if u < 24 then
        if u < 20 then
          if u < 18 then
            if u < 17 then
              (1,4,3,1,5)
            else
              (0,2,9,3,15)
          else
            if u < 19 then
              (2,2,9,1,11)
            else
              (0,1,5,3,14)
        else
          if u < 22 then
            if u < 21 then
              (1,4,9,1,13)
            else
              (0,2,5,3,1)
          else
            if u < 23 then
              (2,2,5,1,2)
            else
              (0,1,4,3,6)
      else
        if u < 28 then
          if u < 26 then
            if u < 25 then
              (2,4,8,11,12)
            else
              (0,2,2,7,17)
          else
            if u < 27 then
              (1,2,2,11,15)
            else
              (0,1,6,7,7)
        else
          if u < 30 then
            if u < 29 then
              (2,4,2,11,16)
            else
              (0,2,6,7,10)
          else
            if u < 31 then
              (1,2,6,11,1)
            else
              (0,1,7,7,3)
  else
    if u < 48 then
      if u < 40 then
        if u < 36 then
          if u < 34 then
            if u < 33 then
              (2,3,2,1,11)
            else
              (0,4,6,3,14)
          else
            if u < 35 then
              (1,4,6,1,9)
            else
              (0,2,7,3,8)
        else
          if u < 38 then
            if u < 37 then
              (2,3,6,1,2)
            else
              (0,4,7,3,6)
          else
            if u < 39 then
              (1,4,7,1,12)
            else
              (0,2,10,3,17)
      else
        if u < 44 then
          if u < 42 then
            if u < 41 then
              (1,3,9,11,15)
            else
              (0,4,5,7,7)
          else
            if u < 43 then
              (2,4,5,11,14)
            else
              (0,2,4,7,4)
        else
          if u < 46 then
            if u < 45 then
              (1,3,5,11,1)
            else
              (0,4,4,7,3)
          else
            if u < 47 then
              (2,4,4,11,6)
            else
              (0,2,1,7,18)
    else
      if u < 56 then
        if u < 52 then
          if u < 50 then
            if u < 49 then
              (2,2,6,1,17)
            else
              (0,1,7,3,13)
          else
            if u < 51 then
              (1,1,7,1,7)
            else
              (0,3,10,3,2)
        else
          if u < 54 then
            if u < 53 then
              (2,2,7,1,10)
            else
              (0,1,10,3,11)
          else
            if u < 55 then
              (1,1,10,1,3)
            else
              (0,3,8,3,9)
      else
        if u < 60 then
          if u < 58 then
            if u < 57 then
              (1,2,5,11,18)
            else
              (0,1,4,7,16)
          else
            if u < 59 then
              (2,1,4,11,13)
            else
              (0,3,1,7,1)
        else
          if u < 62 then
            if u < 61 then
              (1,2,4,11,5)
            else
              (0,1,1,7,15)
          else
            if u < 63 then
              (2,1,1,11,11)
            else
              (0,3,3,7,14)

private def t2 : NTree :=
  (.node 25243 (.node 14383 (.node 11425 (.node 6074 (.node 3949 (.leaf 2999) (.node 5005 (.leaf 3949) (.leaf 5005))) (.node 8309 (.node 6739 (.leaf 6074) (.leaf 6739)) (.node 11413 (.leaf 8309) (.leaf 11413)))) (.node 13105 (.node 12149 (.leaf 11425) (.node 12499 (.leaf 12149) (.leaf 12499))) (.node 13364 (.node 13129 (.leaf 13105) (.leaf 13129)) (.node 13573 (.leaf 13364) (.leaf 13573))))) (.node 17860 (.node 15344 (.node 14804 (.leaf 14383) (.node 15325 (.leaf 14804) (.leaf 15325))) (.node 16784 (.node 16633 (.leaf 15344) (.leaf 16633)) (.node 17684 (.leaf 16784) (.leaf 17684)))) (.node 22205 (.node 18629 (.node 17968 (.leaf 17860) (.leaf 17968)) (.node 19139 (.leaf 18629) (.leaf 19139))) (.node 24370 (.node 23414 (.leaf 22205) (.leaf 23414)) (.node 24403 (.leaf 24370) (.leaf 24403)))))) (.node 30850 (.node 28874 (.node 27059 (.node 26510 (.leaf 25243) (.node 26624 (.leaf 26510) (.leaf 26624))) (.node 27439 (.node 27343 (.leaf 27059) (.leaf 27343)) (.node 28595 (.leaf 27439) (.leaf 28595)))) (.node 30325 (.node 29413 (.leaf 28874) (.node 29609 (.leaf 29413) (.leaf 29609))) (.node 30355 (.node 30334 (.leaf 30325) (.leaf 30334)) (.node 30748 (.leaf 30355) (.leaf 30748))))) (.node 34769 (.node 32534 (.node 30929 (.leaf 30850) (.node 31744 (.leaf 30929) (.leaf 31744))) (.node 33569 (.node 32834 (.leaf 32534) (.leaf 32834)) (.node 34549 (.leaf 33569) (.leaf 34549)))) (.node 37679 (.node 36664 (.node 35125 (.leaf 34769) (.leaf 35125)) (.node 37228 (.leaf 36664) (.leaf 37228))) (.node 39305 (.node 38279 (.leaf 37679) (.leaf 38279)) (.node 39959 (.leaf 39305) (.leaf 39959)))))))

private def t3 : NTree :=
  (.node 30686 (.node 21971 (.node 9800 (.node 5540 (.leaf 3410) (.leaf 5540)) (.node 11054 (.leaf 9800) (.node 17390 (.leaf 11054) (.leaf 17390)))) (.node 26396 (.node 22640 (.leaf 21971) (.leaf 22640)) (.node 28184 (.leaf 26396) (.node 30269 (.leaf 28184) (.leaf 30269))))) (.node 34916 (.node 32495 (.node 32414 (.leaf 30686) (.leaf 32414)) (.node 34529 (.leaf 32495) (.node 34640 (.leaf 34529) (.leaf 34640)))) (.node 36755 (.node 35525 (.leaf 34916) (.node 36689 (.leaf 35525) (.leaf 36689))) (.node 38915 (.leaf 36755) (.node 39236 (.leaf 38915) (.leaf 39236))))))

private def t4 : NTree :=
  (.node 25978 (.node 13754 (.node 6884 (.node 5660 (.node 3089 (.leaf 2345) (.node 3359 (.leaf 3089) (.leaf 3359))) (.node 6140 (.leaf 5660) (.node 6155 (.leaf 6140) (.leaf 6155)))) (.node 11425 (.node 8324 (.leaf 6884) (.node 8375 (.leaf 8324) (.leaf 8375))) (.node 13514 (.node 12491 (.leaf 11425) (.leaf 12491)) (.node 13646 (.leaf 13514) (.leaf 13646))))) (.node 17594 (.node 15914 (.node 14291 (.leaf 13754) (.node 14294 (.leaf 14291) (.leaf 14294))) (.node 16814 (.leaf 15914) (.node 17519 (.leaf 16814) (.leaf 17519)))) (.node 22919 (.node 18875 (.leaf 17594) (.node 18884 (.leaf 18875) (.leaf 18884))) (.node 23203 (.node 22925 (.leaf 22919) (.leaf 22925)) (.node 23239 (.leaf 23203) (.leaf 23239)))))) (.node 33515 (.node 27515 (.node 26471 (.node 25979 (.leaf 25978) (.node 26099 (.leaf 25979) (.leaf 26099))) (.node 26495 (.leaf 26471) (.node 27110 (.leaf 26495) (.leaf 27110)))) (.node 29174 (.node 27524 (.leaf 27515) (.node 28175 (.leaf 27524) (.leaf 28175))) (.node 31391 (.node 29819 (.leaf 29174) (.leaf 29819)) (.node 31754 (.leaf 31391) (.leaf 31754))))) (.node 36254 (.node 34139 (.node 33605 (.leaf 33515) (.node 33874 (.leaf 33605) (.leaf 33874))) (.node 35950 (.leaf 34139) (.node 36065 (.leaf 35950) (.leaf 36065)))) (.node 37931 (.node 36785 (.leaf 36254) (.node 37349 (.leaf 36785) (.leaf 37349))) (.node 39410 (.node 39400 (.leaf 37931) (.leaf 39400)) (.node 40255 (.leaf 39410) (.leaf 40255)))))))

private def t6 : NTree :=
  (.node 17380 (.node 15815 (.node 5023 (.leaf 3688) (.leaf 5023)) (.node 16859 (.leaf 15815) (.leaf 16859))) (.node 33884 (.node 27179 (.leaf 17380) (.leaf 27179)) (.node 39400 (.leaf 33884) (.leaf 39400))))

private def t7 : NTree :=
  (.node 26009 (.leaf 17711) (.node 28070 (.leaf 26009) (.leaf 28070)))

private def t8 : NTree :=
  (.node 22391 (.node 10435 (.node 4760 (.node 3985 (.node 2615 (.leaf 2600) (.leaf 2615)) (.node 4090 (.leaf 3985) (.node 4105 (.leaf 4090) (.leaf 4105)))) (.node 7361 (.node 6250 (.leaf 4760) (.node 6265 (.leaf 6250) (.leaf 6265))) (.node 8395 (.leaf 7361) (.node 9536 (.leaf 8395) (.leaf 9536))))) (.node 12565 (.node 10540 (.node 10465 (.leaf 10435) (.node 10510 (.leaf 10465) (.leaf 10510))) (.node 11105 (.leaf 10540) (.node 11681 (.leaf 11105) (.leaf 11681)))) (.node 16990 (.node 13841 (.leaf 12565) (.node 14830 (.leaf 13841) (.leaf 14830))) (.node 19015 (.leaf 16990) (.node 19120 (.leaf 19015) (.leaf 19120)))))) (.node 34060 (.node 25510 (.node 23425 (.node 23410 (.leaf 22391) (.leaf 23410)) (.node 24065 (.leaf 23425) (.node 24536 (.leaf 24065) (.leaf 24536)))) (.node 30410 (.node 26135 (.leaf 25510) (.node 27625 (.leaf 26135) (.leaf 27625))) (.node 31870 (.leaf 30410) (.node 31885 (.leaf 31870) (.leaf 31885))))) (.node 36905 (.node 35291 (.node 34775 (.leaf 34060) (.node 35216 (.leaf 34775) (.leaf 35216))) (.node 36160 (.leaf 35291) (.node 36860 (.leaf 36160) (.leaf 36860)))) (.node 40450 (.node 39035 (.leaf 36905) (.node 39476 (.leaf 39035) (.leaf 39476))) (.node 40525 (.leaf 40450) (.node 40570 (.leaf 40525) (.leaf 40570)))))))

private def t9 : NTree :=
  (.node 19259 (.node 8579 (.node 4289 (.node 4169 (.leaf 4154) (.node 4199 (.leaf 4169) (.leaf 4199))) (.node 6329 (.leaf 4289) (.node 8474 (.leaf 6329) (.leaf 8474)))) (.node 15014 (.node 14879 (.leaf 8579) (.node 14984 (.leaf 14879) (.leaf 14984))) (.node 17114 (.leaf 15014) (.node 17159 (.leaf 17114) (.leaf 17159))))) (.node 29924 (.node 25604 (.node 19304 (.leaf 19259) (.node 23459 (.leaf 19304) (.leaf 23459))) (.node 27869 (.leaf 25604) (.node 27884 (.leaf 27869) (.leaf 27884)))) (.node 34319 (.node 30029 (.leaf 29924) (.node 34229 (.leaf 30029) (.leaf 34229))) (.node 36449 (.leaf 34319) (.node 38519 (.leaf 36449) (.leaf 38519))))))

private def t10 : NTree :=
  (.node 28745 (.node 12583 (.node 8398 (.leaf 2990) (.leaf 8398)) (.node 13805 (.leaf 12583) (.node 18005 (.leaf 13805) (.leaf 18005)))) (.node 34048 (.node 30995 (.leaf 28745) (.node 33095 (.leaf 30995) (.leaf 33095))) (.node 38413 (.leaf 34048) (.node 40588 (.leaf 38413) (.leaf 40588)))))

private def t12 : NTree :=
  (.node 10420 (.node 6920 (.leaf 3011) (.node 8410 (.leaf 6920) (.leaf 8410))) (.node 16001 (.leaf 10420) (.node 23335 (.leaf 16001) (.leaf 23335))))

private def t13 : NTree :=
  (.node 17054 (.leaf 8444) (.node 34274 (.leaf 17054) (.leaf 34274)))

private def t14 : NTree :=
  (.leaf 27673)

private def t16 : NTree :=
  (.node 21641 (.node 11261 (.node 7325 (.node 3611 (.node 3110 (.node 2699 (.node 2471 (.leaf 2426) (.leaf 2471)) (.node 2990 (.leaf 2699) (.leaf 2990))) (.node 3530 (.node 3515 (.leaf 3110) (.leaf 3515)) (.node 3605 (.leaf 3530) (.leaf 3605)))) (.node 4550 (.node 4079 (.node 3895 (.leaf 3611) (.leaf 3895)) (.node 4151 (.leaf 4079) (.leaf 4151))) (.node 5261 (.node 4769 (.leaf 4550) (.leaf 4769)) (.node 6416 (.leaf 5261) (.node 7211 (.leaf 6416) (.leaf 7211)))))) (.node 8381 (.node 7880 (.node 7781 (.node 7709 (.leaf 7325) (.leaf 7709)) (.node 7850 (.leaf 7781) (.leaf 7850))) (.node 8159 (.node 8140 (.leaf 7880) (.leaf 8140)) (.node 8306 (.leaf 8159) (.leaf 8306)))) (.node 9283 (.node 8906 (.node 8555 (.leaf 8381) (.leaf 8555)) (.node 9266 (.leaf 8906) (.leaf 9266))) (.node 10274 (.node 9935 (.leaf 9283) (.leaf 9935)) (.node 11021 (.leaf 10274) (.node 11246 (.leaf 11021) (.leaf 11246))))))) (.node 14624 (.node 13466 (.node 12319 (.node 11684 (.node 11615 (.leaf 11261) (.leaf 11615)) (.node 12200 (.leaf 11684) (.leaf 12200))) (.node 13076 (.node 12445 (.leaf 12319) (.leaf 12445)) (.node 13145 (.leaf 13076) (.leaf 13145)))) (.node 13678 (.node 13631 (.node 13556 (.leaf 13466) (.leaf 13556)) (.node 13661 (.leaf 13631) (.leaf 13661))) (.node 14330 (.node 13745 (.leaf 13678) (.leaf 13745)) (.node 14560 (.leaf 14330) (.node 14615 (.leaf 14560) (.leaf 14615)))))) (.node 17126 (.node 15793 (.node 15326 (.node 14714 (.leaf 14624) (.leaf 14714)) (.node 15419 (.leaf 15326) (.leaf 15419))) (.node 16976 (.node 15980 (.leaf 15793) (.leaf 15980)) (.node 17021 (.leaf 16976) (.node 17090 (.leaf 17021) (.leaf 17090))))) (.node 18605 (.node 18056 (.node 17863 (.leaf 17126) (.leaf 17863)) (.node 18131 (.leaf 18056) (.leaf 18131))) (.node 18965 (.node 18955 (.leaf 18605) (.leaf 18955)) (.node 19121 (.leaf 18965) (.node 19205 (.leaf 19121) (.leaf 19205)))))))) (.node 32456 (.node 27131 (.node 25300 (.node 22969 (.node 22679 (.node 21845 (.leaf 21641) (.leaf 21845)) (.node 22901 (.leaf 22679) (.leaf 22901))) (.node 24328 (.node 23495 (.leaf 22969) (.leaf 23495)) (.node 24416 (.leaf 24328) (.leaf 24416)))) (.node 26030 (.node 25556 (.node 25514 (.leaf 25300) (.leaf 25514)) (.node 25976 (.leaf 25556) (.leaf 25976))) (.node 26458 (.node 26396 (.leaf 26030) (.leaf 26396)) (.node 26533 (.leaf 26458) (.node 27125 (.leaf 26533) (.leaf 27125)))))) (.node 28775 (.node 27584 (.node 27200 (.node 27185 (.leaf 27131) (.leaf 27185)) (.node 27415 (.leaf 27200) (.leaf 27415))) (.node 28280 (.node 27689 (.leaf 27584) (.leaf 27689)) (.node 28325 (.leaf 28280) (.node 28451 (.leaf 28325) (.leaf 28451))))) (.node 29695 (.node 29389 (.node 29246 (.leaf 28775) (.leaf 29246)) (.node 29594 (.leaf 29389) (.leaf 29594))) (.node 30326 (.node 29816 (.leaf 29695) (.leaf 29816)) (.node 30644 (.leaf 30326) (.node 31820 (.leaf 30644) (.leaf 31820))))))) (.node 37946 (.node 34544 (.node 33935 (.node 32998 (.node 32495 (.leaf 32456) (.leaf 32495)) (.node 33149 (.leaf 32998) (.leaf 33149))) (.node 34121 (.node 34016 (.leaf 33935) (.leaf 34016)) (.node 34196 (.leaf 34121) (.leaf 34196)))) (.node 36176 (.node 35750 (.node 35051 (.leaf 34544) (.leaf 35051)) (.node 36115 (.leaf 35750) (.leaf 36115))) (.node 37228 (.node 37226 (.leaf 36176) (.leaf 37226)) (.node 37385 (.leaf 37228) (.node 37895 (.leaf 37385) (.leaf 37895)))))) (.node 40085 (.node 39464 (.node 38591 (.node 38230 (.leaf 37946) (.leaf 38230)) (.node 39341 (.leaf 38591) (.leaf 39341))) (.node 39560 (.node 39485 (.leaf 39464) (.leaf 39485)) (.node 39980 (.leaf 39560) (.node 40040 (.leaf 39980) (.leaf 40040))))) (.node 40526 (.node 40379 (.node 40219 (.leaf 40085) (.leaf 40219)) (.node 40484 (.leaf 40379) (.leaf 40484))) (.node 40655 (.node 40640 (.leaf 40526) (.leaf 40640)) (.node 40706 (.leaf 40655) (.node 40736 (.leaf 40706) (.leaf 40736)))))))))

private def t18 : NTree :=
  (.node 22159 (.node 11429 (.node 5968 (.node 4019 (.node 3614 (.leaf 3119) (.leaf 3614)) (.node 5609 (.leaf 4019) (.node 5714 (.leaf 5609) (.leaf 5714)))) (.node 8218 (.node 7229 (.leaf 5968) (.node 8204 (.leaf 7229) (.leaf 8204))) (.node 8384 (.leaf 8218) (.node 11219 (.leaf 8384) (.leaf 11219))))) (.node 16769 (.node 13154 (.node 11449 (.leaf 11429) (.leaf 11449)) (.node 13484 (.leaf 13154) (.node 16409 (.leaf 13484) (.leaf 16409)))) (.node 18464 (.node 16828 (.leaf 16769) (.node 18374 (.leaf 16828) (.leaf 18374))) (.node 18509 (.leaf 18464) (.node 22109 (.leaf 18509) (.leaf 22109)))))) (.node 31994 (.node 27553 (.node 25964 (.node 23234 (.leaf 22159) (.leaf 23234)) (.node 26464 (.leaf 25964) (.node 27119 (.leaf 26464) (.leaf 27119)))) (.node 29114 (.node 28409 (.leaf 27553) (.node 28454 (.leaf 28409) (.leaf 28454))) (.node 30359 (.leaf 29114) (.node 31889 (.leaf 30359) (.leaf 31889))))) (.node 36929 (.node 35219 (.node 32984 (.leaf 31994) (.node 33854 (.leaf 32984) (.leaf 33854))) (.node 35249 (.leaf 35219) (.node 36914 (.leaf 35249) (.leaf 36914)))) (.node 37184 (.node 36989 (.leaf 36929) (.node 37159 (.leaf 36989) (.leaf 37159))) (.node 38218 (.leaf 37184) (.node 39424 (.leaf 38218) (.leaf 39424)))))))

private def t19 : NTree :=
  (.node 21995 (.node 13475 (.node 11996 (.leaf 4835) (.leaf 11996)) (.node 15605 (.leaf 13475) (.node 18341 (.leaf 15605) (.leaf 18341)))) (.node 33371 (.node 29111 (.leaf 21995) (.leaf 29111)) (.node 39245 (.leaf 33371) (.node 39896 (.leaf 39245) (.leaf 39896)))))

private def t20 : NTree :=
  (.node 22835 (.node 10496 (.node 6656 (.leaf 5096) (.node 7910 (.leaf 6656) (.leaf 7910))) (.node 15836 (.node 13136 (.leaf 10496) (.leaf 13136)) (.node 16549 (.leaf 15836) (.leaf 16549)))) (.node 29695 (.node 24545 (.leaf 22835) (.node 24965 (.leaf 24545) (.leaf 24965))) (.node 31810 (.node 31709 (.leaf 29695) (.leaf 31709)) (.node 35113 (.leaf 31810) (.leaf 35113)))))

private def t22 : NTree :=
  (.node 28829 (.node 19049 (.node 15769 (.leaf 13259) (.leaf 15769)) (.node 26924 (.leaf 19049) (.leaf 26924))) (.node 35774 (.node 30794 (.leaf 28829) (.leaf 30794)) (.node 36028 (.leaf 35774) (.node 38264 (.leaf 36028) (.leaf 38264)))))

private def t23 : NTree :=
  (.node 24851 (.leaf 11345) (.leaf 24851))

private def t24 : NTree :=
  (.node 25534 (.node 19009 (.leaf 4009) (.leaf 19009)) (.node 36289 (.leaf 25534) (.node 38419 (.leaf 36289) (.leaf 38419))))

private def t26 : NTree :=
  (.node 18344 (.node 7334 (.node 4859 (.node 3464 (.leaf 2594) (.leaf 3464)) (.node 6929 (.leaf 4859) (.leaf 6929))) (.node 12029 (.node 9509 (.leaf 7334) (.leaf 9509)) (.node 16004 (.leaf 12029) (.node 17354 (.leaf 16004) (.leaf 17354))))) (.node 35594 (.node 22424 (.node 21734 (.leaf 18344) (.leaf 21734)) (.node 24059 (.leaf 22424) (.node 30434 (.leaf 24059) (.leaf 30434)))) (.node 38999 (.node 37019 (.leaf 35594) (.leaf 37019)) (.node 39554 (.leaf 38999) (.node 39794 (.leaf 39554) (.leaf 39794))))))

private def t28 : NTree :=
  (.leaf 12649)

private def t30 : NTree :=
  (.node 37349 (.leaf 17519) (.leaf 37349))

private def t32 : NTree :=
  (.node 19034 (.node 9265 (.node 5908 (.node 3703 (.node 2863 (.leaf 2549) (.node 3614 (.leaf 2863) (.leaf 3614))) (.node 3914 (.leaf 3703) (.node 5075 (.leaf 3914) (.leaf 5075)))) (.node 7240 (.node 5969 (.leaf 5908) (.node 5974 (.leaf 5969) (.leaf 5974))) (.node 7829 (.node 7409 (.leaf 7240) (.leaf 7409)) (.node 8179 (.leaf 7829) (.leaf 8179))))) (.node 15770 (.node 12104 (.node 9290 (.leaf 9265) (.node 11485 (.leaf 9290) (.leaf 11485))) (.node 14309 (.node 13565 (.leaf 12104) (.leaf 13565)) (.node 14458 (.leaf 14309) (.leaf 14458)))) (.node 16964 (.node 15808 (.leaf 15770) (.node 16729 (.leaf 15808) (.leaf 16729))) (.node 17863 (.node 17344 (.leaf 16964) (.leaf 17344)) (.node 18703 (.leaf 17863) (.leaf 18703)))))) (.node 33929 (.node 25954 (.node 23800 (.node 21760 (.leaf 19034) (.node 21769 (.leaf 21760) (.leaf 21769))) (.node 24275 (.leaf 23800) (.node 24320 (.leaf 24275) (.leaf 24320)))) (.node 27449 (.node 27104 (.leaf 25954) (.node 27409 (.leaf 27104) (.leaf 27409))) (.node 28739 (.node 28565 (.leaf 27449) (.leaf 28565)) (.node 32965 (.leaf 28739) (.leaf 32965))))) (.node 37198 (.node 35714 (.node 34019 (.leaf 33929) (.node 34540 (.leaf 34019) (.leaf 34540))) (.node 36649 (.node 35968 (.leaf 35714) (.leaf 35968)) (.node 36760 (.leaf 36649) (.leaf 36760)))) (.node 38234 (.node 37240 (.leaf 37198) (.node 38068 (.leaf 37240) (.leaf 38068))) (.node 38800 (.node 38239 (.leaf 38234) (.leaf 38239)) (.node 39343 (.leaf 38800) (.leaf 39343)))))))

private def t33 : NTree :=
  (.node 25925 (.node 13421 (.node 11261 (.node 4550 (.leaf 2741) (.leaf 4550)) (.node 11930 (.leaf 11261) (.node 13064 (.leaf 11930) (.leaf 13064)))) (.node 15344 (.node 15290 (.leaf 13421) (.leaf 15290)) (.node 18455 (.leaf 15344) (.node 23864 (.leaf 18455) (.leaf 23864))))) (.node 32741 (.node 29135 (.node 26381 (.leaf 25925) (.leaf 26381)) (.node 30344 (.leaf 29135) (.node 32405 (.leaf 30344) (.leaf 32405)))) (.node 38795 (.node 33455 (.leaf 32741) (.leaf 33455)) (.node 38819 (.leaf 38795) (.node 39800 (.leaf 38819) (.leaf 39800))))))

private def t34 : NTree :=
  (.node 23339 (.node 12509 (.node 6929 (.node 6035 (.node 3029 (.leaf 2534) (.node 3464 (.leaf 3029) (.leaf 3464))) (.node 6089 (.leaf 6035) (.node 6254 (.leaf 6089) (.leaf 6254)))) (.node 8369 (.node 7379 (.leaf 6929) (.node 8150 (.leaf 7379) (.leaf 8150))) (.node 10099 (.leaf 8369) (.node 12086 (.leaf 10099) (.leaf 12086))))) (.node 16739 (.node 16004 (.node 13424 (.leaf 12509) (.node 14570 (.leaf 13424) (.leaf 14570))) (.node 16481 (.leaf 16004) (.node 16549 (.leaf 16481) (.leaf 16549)))) (.node 17564 (.node 16760 (.leaf 16739) (.node 16904 (.leaf 16760) (.leaf 16904))) (.node 18965 (.leaf 17564) (.node 22349 (.leaf 18965) (.leaf 22349)))))) (.node 31784 (.node 29159 (.node 27116 (.node 25174 (.leaf 23339) (.node 25934 (.leaf 25174) (.leaf 25934))) (.node 27349 (.leaf 27116) (.node 27554 (.leaf 27349) (.leaf 27554)))) (.node 30884 (.node 29321 (.leaf 29159) (.node 30479 (.leaf 29321) (.leaf 30479))) (.node 30974 (.leaf 30884) (.node 31534 (.leaf 30974) (.leaf 31534))))) (.node 36989 (.node 34709 (.node 33845 (.leaf 31784) (.node 34154 (.leaf 33845) (.leaf 34154))) (.node 35534 (.leaf 34709) (.node 36269 (.leaf 35534) (.leaf 36269)))) (.node 37946 (.node 37439 (.leaf 36989) (.node 37649 (.leaf 37439) (.leaf 37649))) (.node 39956 (.leaf 37946) (.node 40234 (.leaf 39956) (.leaf 40234)))))))

private def t36 : NTree :=
  (.node 33703 (.leaf 32863) (.leaf 33703))

private def t37 : NTree :=
  (.node 24815 (.leaf 9101) (.leaf 24815))

private def t38 : NTree :=
  (.node 36029 (.node 35771 (.leaf 22999) (.leaf 35771)) (.node 38255 (.leaf 36029) (.node 38309 (.leaf 38255) (.leaf 38309))))

private def t40 : NTree :=
  (.node 27658 (.node 13790 (.node 11705 (.leaf 8323) (.leaf 11705)) (.node 14743 (.leaf 13790) (.node 16948 (.leaf 14743) (.leaf 16948)))) (.node 31888 (.node 30875 (.leaf 27658) (.leaf 30875)) (.node 33155 (.leaf 31888) (.node 35270 (.leaf 33155) (.leaf 35270)))))

private def t42 : NTree :=
  (.node 29764 (.node 18994 (.leaf 12649) (.leaf 18994)) (.node 34024 (.leaf 29764) (.node 40549 (.leaf 34024) (.leaf 40549))))

private def t44 : NTree :=
  (.node 9455 (.leaf 6238) (.leaf 9455))

private def t46 : NTree :=
  (.leaf 25504)

private def t48 : NTree :=
  (.node 16813 (.node 8324 (.node 6134 (.node 3569 (.leaf 3089) (.node 6059 (.leaf 3569) (.leaf 6059))) (.node 7139 (.node 7129 (.leaf 6134) (.leaf 7129)) (.node 7784 (.leaf 7139) (.leaf 7784)))) (.node 12119 (.node 9314 (.leaf 8324) (.node 9394 (.leaf 9314) (.leaf 9394))) (.node 12448 (.node 12434 (.leaf 12119) (.leaf 12434)) (.node 16364 (.leaf 12448) (.leaf 16364))))) (.node 25303 (.node 23324 (.node 16814 (.leaf 16813) (.node 18913 (.leaf 16814) (.leaf 18913))) (.node 24404 (.node 24274 (.leaf 23324) (.leaf 24274)) (.node 25034 (.leaf 24404) (.leaf 25034)))) (.node 30884 (.node 26539 (.node 26504 (.leaf 25303) (.leaf 26504)) (.node 30784 (.leaf 26539) (.leaf 30784))) (.node 33629 (.node 32894 (.leaf 30884) (.leaf 32894)) (.node 40303 (.leaf 33629) (.leaf 40303))))))

private def t49 : NTree :=
  (.node 26300 (.node 12041 (.node 7040 (.leaf 4940) (.leaf 7040)) (.node 14171 (.leaf 12041) (.node 16241 (.leaf 14171) (.leaf 16241)))) (.node 31286 (.node 27026 (.leaf 26300) (.node 30545 (.leaf 27026) (.leaf 30545))) (.node 32810 (.leaf 31286) (.node 34940 (.leaf 32810) (.leaf 34940)))))

private def t50 : NTree :=
  (.node 14225 (.node 5735 (.node 3760 (.leaf 3620) (.leaf 3760)) (.node 5875 (.leaf 5735) (.node 7805 (.leaf 5875) (.leaf 7805)))) (.node 18715 (.node 16660 (.leaf 14225) (.leaf 16660)) (.node 27125 (.leaf 18715) (.node 38095 (.leaf 27125) (.leaf 38095)))))

private def t52 : NTree :=
  (.node 22139 (.leaf 14548) (.leaf 22139))

private def t53 : NTree :=
  (.leaf 37646)

private def t54 : NTree :=
  (.node 40025 (.leaf 29395) (.leaf 40025))

private def t56 : NTree :=
  (.node 15974 (.node 6914 (.node 4844 (.node 3374 (.leaf 3089) (.leaf 3374)) (.node 4859 (.leaf 4844) (.leaf 4859))) (.node 11084 (.node 9554 (.leaf 6914) (.leaf 9554)) (.node 11999 (.leaf 11084) (.node 12029 (.leaf 11999) (.leaf 12029))))) (.node 23999 (.node 21644 (.node 18014 (.leaf 15974) (.leaf 18014)) (.node 21734 (.leaf 21644) (.leaf 21734))) (.node 24479 (.node 24059 (.leaf 23999) (.leaf 24059)) (.node 35534 (.leaf 24479) (.node 36989 (.leaf 35534) (.leaf 36989))))))

private def t58 : NTree :=
  (.node 25570 (.node 16930 (.leaf 14710) (.leaf 16930)) (.node 27595 (.leaf 25570) (.node 31915 (.leaf 27595) (.leaf 31915))))

private def t59 : NTree :=
  (.node 32129 (.node 23504 (.leaf 6419) (.leaf 23504)) (.node 36359 (.leaf 32129) (.node 38474 (.leaf 36359) (.leaf 38474))))

private def t60 : NTree :=
  (.node 7304 (.leaf 2579) (.leaf 7304))

private def t62 : NTree :=
  (.leaf 38425)

private def t63 : NTree :=
  (.leaf 40754)

private def tree (m : ℕ) : NTree :=
  if m < 32 then
    if m < 16 then
      if m < 8 then
        if m < 4 then
          if m < 2 then
            if m < 1 then
              .nil
            else
              .nil
          else
            if m < 3 then
              t2
            else
              t3
        else
          if m < 6 then
            if m < 5 then
              t4
            else
              .nil
          else
            if m < 7 then
              t6
            else
              t7
      else
        if m < 12 then
          if m < 10 then
            if m < 9 then
              t8
            else
              t9
          else
            if m < 11 then
              t10
            else
              .nil
        else
          if m < 14 then
            if m < 13 then
              t12
            else
              t13
          else
            if m < 15 then
              t14
            else
              .nil
    else
      if m < 24 then
        if m < 20 then
          if m < 18 then
            if m < 17 then
              t16
            else
              .nil
          else
            if m < 19 then
              t18
            else
              t19
        else
          if m < 22 then
            if m < 21 then
              t20
            else
              .nil
          else
            if m < 23 then
              t22
            else
              t23
      else
        if m < 28 then
          if m < 26 then
            if m < 25 then
              t24
            else
              .nil
          else
            if m < 27 then
              t26
            else
              .nil
        else
          if m < 30 then
            if m < 29 then
              t28
            else
              .nil
          else
            if m < 31 then
              t30
            else
              .nil
  else
    if m < 48 then
      if m < 40 then
        if m < 36 then
          if m < 34 then
            if m < 33 then
              t32
            else
              t33
          else
            if m < 35 then
              t34
            else
              .nil
        else
          if m < 38 then
            if m < 37 then
              t36
            else
              t37
          else
            if m < 39 then
              t38
            else
              .nil
      else
        if m < 44 then
          if m < 42 then
            if m < 41 then
              t40
            else
              .nil
          else
            if m < 43 then
              t42
            else
              .nil
        else
          if m < 46 then
            if m < 45 then
              t44
            else
              .nil
          else
            if m < 47 then
              t46
            else
              .nil
    else
      if m < 56 then
        if m < 52 then
          if m < 50 then
            if m < 49 then
              t48
            else
              t49
          else
            if m < 51 then
              t50
            else
              .nil
        else
          if m < 54 then
            if m < 53 then
              t52
            else
              t53
          else
            if m < 55 then
              t54
            else
              .nil
      else
        if m < 60 then
          if m < 58 then
            if m < 57 then
              t56
            else
              .nil
          else
            if m < 59 then
              t58
            else
              t59
        else
          if m < 62 then
            if m < 61 then
              t60
            else
              .nil
          else
            if m < 63 then
              t62
            else
              t63

private theorem hdmod : ∀ u : Fin 64, dmod u.val = maskMod5 primes u.val := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s2 : (tree 2).all (closedRow5 6 dmod tree 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s3 : (tree 3).all (closedRow5 6 dmod tree 3) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : (tree 4).all (closedRow5 6 dmod tree 4) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : (tree 6).all (closedRow5 6 dmod tree 6) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s7 : (tree 7).all (closedRow5 6 dmod tree 7) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : (tree 8).all (closedRow5 6 dmod tree 8) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s9 : (tree 9).all (closedRow5 6 dmod tree 9) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : (tree 10).all (closedRow5 6 dmod tree 10) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : (tree 12).all (closedRow5 6 dmod tree 12) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s13 : (tree 13).all (closedRow5 6 dmod tree 13) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : (tree 14).all (closedRow5 6 dmod tree 14) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : (tree 16).all (closedRow5 6 dmod tree 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : (tree 18).all (closedRow5 6 dmod tree 18) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s19 : (tree 19).all (closedRow5 6 dmod tree 19) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : (tree 20).all (closedRow5 6 dmod tree 20) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : (tree 22).all (closedRow5 6 dmod tree 22) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s23 : (tree 23).all (closedRow5 6 dmod tree 23) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : (tree 24).all (closedRow5 6 dmod tree 24) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : (tree 26).all (closedRow5 6 dmod tree 26) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : (tree 28).all (closedRow5 6 dmod tree 28) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : (tree 30).all (closedRow5 6 dmod tree 30) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : (tree 32).all (closedRow5 6 dmod tree 32) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s33 : (tree 33).all (closedRow5 6 dmod tree 33) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s34 : (tree 34).all (closedRow5 6 dmod tree 34) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : (tree 36).all (closedRow5 6 dmod tree 36) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s37 : (tree 37).all (closedRow5 6 dmod tree 37) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : (tree 38).all (closedRow5 6 dmod tree 38) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : (tree 40).all (closedRow5 6 dmod tree 40) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : (tree 42).all (closedRow5 6 dmod tree 42) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : (tree 44).all (closedRow5 6 dmod tree 44) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s46 : (tree 46).all (closedRow5 6 dmod tree 46) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : (tree 48).all (closedRow5 6 dmod tree 48) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s49 : (tree 49).all (closedRow5 6 dmod tree 49) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : (tree 50).all (closedRow5 6 dmod tree 50) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s52 : (tree 52).all (closedRow5 6 dmod tree 52) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s53 : (tree 53).all (closedRow5 6 dmod tree 53) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s54 : (tree 54).all (closedRow5 6 dmod tree 54) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : (tree 56).all (closedRow5 6 dmod tree 56) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : (tree 58).all (closedRow5 6 dmod tree 58) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s59 : (tree 59).all (closedRow5 6 dmod tree 59) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : (tree 60).all (closedRow5 6 dmod tree 60) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s62 : (tree 62).all (closedRow5 6 dmod tree 62) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : (tree 63).all (closedRow5 6 dmod tree 63) = true := by decide +kernel

private theorem hclosed : ∀ m, 1 ≤ m → m < 64 → (tree m).all (closedRow5 6 dmod tree m) = true :=
  (split_range 1 32 64 (split_range 1 16 32 (split_range 1 8 16 (split_range 1 4 8 (split_range 1 2 4 (single_range 1 rfl) (split_range 2 3 4 (single_range 2 s2) (single_range 3 s3))) (split_range 4 6 8 (split_range 4 5 6 (single_range 4 s4) (single_range 5 rfl)) (split_range 6 7 8 (single_range 6 s6) (single_range 7 s7)))) (split_range 8 12 16 (split_range 8 10 12 (split_range 8 9 10 (single_range 8 s8) (single_range 9 s9)) (split_range 10 11 12 (single_range 10 s10) (single_range 11 rfl))) (split_range 12 14 16 (split_range 12 13 14 (single_range 12 s12) (single_range 13 s13)) (split_range 14 15 16 (single_range 14 s14) (single_range 15 rfl))))) (split_range 16 24 32 (split_range 16 20 24 (split_range 16 18 20 (split_range 16 17 18 (single_range 16 s16) (single_range 17 rfl)) (split_range 18 19 20 (single_range 18 s18) (single_range 19 s19))) (split_range 20 22 24 (split_range 20 21 22 (single_range 20 s20) (single_range 21 rfl)) (split_range 22 23 24 (single_range 22 s22) (single_range 23 s23)))) (split_range 24 28 32 (split_range 24 26 28 (split_range 24 25 26 (single_range 24 s24) (single_range 25 rfl)) (split_range 26 27 28 (single_range 26 s26) (single_range 27 rfl))) (split_range 28 30 32 (split_range 28 29 30 (single_range 28 s28) (single_range 29 rfl)) (split_range 30 31 32 (single_range 30 s30) (single_range 31 rfl)))))) (split_range 32 48 64 (split_range 32 40 48 (split_range 32 36 40 (split_range 32 34 36 (split_range 32 33 34 (single_range 32 s32) (single_range 33 s33)) (split_range 34 35 36 (single_range 34 s34) (single_range 35 rfl))) (split_range 36 38 40 (split_range 36 37 38 (single_range 36 s36) (single_range 37 s37)) (split_range 38 39 40 (single_range 38 s38) (single_range 39 rfl)))) (split_range 40 44 48 (split_range 40 42 44 (split_range 40 41 42 (single_range 40 s40) (single_range 41 rfl)) (split_range 42 43 44 (single_range 42 s42) (single_range 43 rfl))) (split_range 44 46 48 (split_range 44 45 46 (single_range 44 s44) (single_range 45 rfl)) (split_range 46 47 48 (single_range 46 s46) (single_range 47 rfl))))) (split_range 48 56 64 (split_range 48 52 56 (split_range 48 50 52 (split_range 48 49 50 (single_range 48 s48) (single_range 49 s49)) (split_range 50 51 52 (single_range 50 s50) (single_range 51 rfl))) (split_range 52 54 56 (split_range 52 53 54 (single_range 52 s52) (single_range 53 s53)) (split_range 54 55 56 (single_range 54 s54) (single_range 55 rfl)))) (split_range 56 60 64 (split_range 56 58 60 (split_range 56 57 58 (single_range 56 s56) (single_range 57 rfl)) (split_range 58 59 60 (single_range 58 s58) (single_range 59 s59))) (split_range 60 62 64 (split_range 60 61 62 (single_range 60 s60) (single_range 61 rfl)) (split_range 62 63 64 (single_range 62 s62) (single_range 63 s63)))))))

theorem test : MultiplierTest Q5 221 :=
  obstruction5 (r := 221) (k := 6) (B := 7) primes dmod tree
    rfl (by decide +kernel) (certified (by decide)) (by decide) (by decide)
    hdmod (by decide +kernel) hclosed

end Case221

namespace Case235

private abbrev primes : List ℕ := [3, 11, 283, 165768537521, 328006342451, 461797907949997211, 235457374510092115086834691]

private def dmod (u : ℕ) : Mod6 :=
  if u < 64 then
    if u < 32 then
      if u < 16 then
        if u < 8 then
          if u < 4 then
            if u < 2 then
              if u < 1 then
                (1,1,1,1,1,1)
              else
                (0,3,3,3,3,3)
            else
              if u < 3 then
                (2,1,0,11,11,11)
              else
                (0,3,0,7,14,4)
          else
            if u < 6 then
              if u < 5 then
                (1,3,8,10,17,22)
              else
                (0,4,2,4,13,8)
            else
              if u < 7 then
                (2,3,0,6,16,10)
              else
                (0,4,0,5,10,1)
        else
          if u < 12 then
            if u < 10 then
              if u < 9 then
                (2,1,4,2,10,7)
              else
                (0,3,1,6,11,21)
            else
              if u < 11 then
                (1,1,0,9,15,19)
              else
                (0,3,0,1,7,28)
          else
            if u < 14 then
              if u < 13 then
                (2,3,10,7,18,9)
              else
                (0,4,8,8,16,27)
            else
              if u < 15 then
                (1,3,0,12,8,12)
              else
                (0,4,0,10,5,7)
      else
        if u < 24 then
          if u < 20 then
            if u < 18 then
              if u < 17 then
                (2,1,7,8,18,23)
              else
                (0,3,10,11,16,11)
            else
              if u < 19 then
                (1,1,0,10,8,21)
              else
                (0,3,0,4,5,5)
          else
            if u < 22 then
              if u < 21 then
                (2,3,1,2,2,13)
              else
                (0,4,3,6,6,10)
            else
              if u < 23 then
                (1,3,0,9,3,27)
              else
                (0,4,0,1,9,23)
        else
          if u < 28 then
            if u < 26 then
              if u < 25 then
                (1,1,6,3,9,16)
              else
                (0,3,7,9,8,19)
            else
              if u < 27 then
                (2,1,0,7,4,2)
              else
                (0,3,0,8,12,6)
          else
            if u < 30 then
              if u < 29 then
                (1,3,4,4,1,4)
              else
                (0,4,1,12,3,12)
            else
              if u < 31 then
                (2,3,0,5,11,15)
              else
                (0,4,0,2,14,16)
    else
      if u < 48 then
        if u < 40 then
          if u < 36 then
            if u < 34 then
              if u < 33 then
                (2,1,10,8,4,5)
              else
                (0,3,8,11,12,15)
            else
              if u < 35 then
                (1,1,0,10,6,26)
              else
                (0,3,0,4,18,20)
          else
            if u < 38 then
              if u < 37 then
                (2,3,3,2,11,23)
              else
                (0,4,9,6,14,11)
            else
              if u < 39 then
                (1,3,0,9,7,21)
              else
                (0,4,0,1,2,5)
        else
          if u < 44 then
            if u < 42 then
              if u < 41 then
                (1,1,7,3,2,6)
              else
                (0,3,10,9,6,18)
            else
              if u < 43 then
                (2,1,0,7,3,8)
              else
                (0,3,0,8,9,24)
          else
            if u < 46 then
              if u < 45 then
                (1,3,1,4,15,16)
              else
                (0,4,3,12,7,19)
            else
              if u < 47 then
                (2,3,0,5,13,2)
              else
                (0,4,0,2,1,6)
      else
        if u < 56 then
          if u < 52 then
            if u < 50 then
              if u < 49 then
                (1,1,4,12,15,28)
              else
                (0,3,1,10,7,26)
            else
              if u < 51 then
                (2,1,0,2,13,18)
              else
                (0,3,0,6,1,25)
          else
            if u < 54 then
              if u < 53 then
                (1,3,10,3,8,7)
              else
                (0,4,8,9,5,21)
            else
              if u < 55 then
                (2,3,0,7,12,19)
              else
                (0,4,0,8,17,28)
        else
          if u < 60 then
            if u < 58 then
              if u < 57 then
                (2,1,5,11,17,22)
              else
                (0,3,4,7,13,8)
            else
              if u < 59 then
                (1,1,0,4,16,10)
              else
                (0,3,0,12,10,1)
          else
            if u < 62 then
              if u < 61 then
                (2,3,7,6,4,20)
              else
                (0,4,10,5,12,2)
            else
              if u < 63 then
                (1,3,0,1,6,17)
              else
                (0,4,0,3,18,22)
  else
    if u < 96 then
      if u < 80 then
        if u < 72 then
          if u < 68 then
            if u < 66 then
              if u < 65 then
                (1,1,2,4,16,18)
              else
                (0,3,6,12,10,25)
            else
              if u < 67 then
                (2,1,0,5,5,24)
              else
                (0,3,0,2,15,14)
          else
            if u < 70 then
              if u < 69 then
                (1,3,5,1,6,19)
              else
                (0,4,4,3,18,28)
            else
              if u < 71 then
                (2,3,0,11,9,6)
              else
                (0,4,0,7,8,18)
        else
          if u < 76 then
            if u < 74 then
              if u < 73 then
                (2,1,8,8,8,10)
              else
                (0,3,2,11,5,1)
            else
              if u < 75 then
                (1,1,0,10,12,23)
              else
                (0,3,0,4,17,11)
          else
            if u < 78 then
              if u < 77 then
                (2,3,9,2,3,17)
              else
                (0,4,5,6,9,22)
            else
              if u < 79 then
                (1,3,0,9,14,13)
              else
                (0,4,0,1,4,10)
      else
        if u < 88 then
          if u < 84 then
            if u < 82 then
              if u < 81 then
                (2,1,3,6,3,8)
              else
                (0,3,9,5,9,24)
            else
              if u < 83 then
                (1,1,0,1,14,1)
              else
                (0,3,0,3,4,3)
          else
            if u < 86 then
              if u < 85 then
                (2,3,2,8,13,2)
              else
                (0,4,6,11,1,6)
            else
              if u < 87 then
                (1,3,0,10,10,22)
              else
                (0,4,0,4,11,8)
        else
          if u < 92 then
            if u < 90 then
              if u < 89 then
                (1,1,1,12,11,27)
              else
                (0,3,3,10,14,23)
            else
              if u < 91 then
                (2,1,0,2,7,7)
              else
                (0,3,0,6,2,21)
          else
            if u < 94 then
              if u < 93 then
                (1,3,8,3,16,14)
              else
                (0,4,2,9,10,13)
            else
              if u < 95 then
                (2,3,0,7,5,9)
              else
                (0,4,0,8,15,27)
    else
      if u < 112 then
        if u < 104 then
          if u < 100 then
            if u < 98 then
              if u < 97 then
                (2,1,9,6,7,3)
              else
                (0,3,5,5,2,9)
            else
              if u < 99 then
                (1,1,0,1,1,4)
              else
                (0,3,0,3,3,12)
          else
            if u < 102 then
              if u < 101 then
                (2,3,6,8,5,8)
              else
                (0,4,7,11,15,24)
            else
              if u < 103 then
                (1,3,0,10,17,1)
              else
                (0,4,0,4,13,3)
        else
          if u < 108 then
            if u < 106 then
              if u < 105 then
                (1,1,3,12,13,21)
              else
                (0,3,9,10,1,5)
            else
              if u < 107 then
                (2,1,0,2,10,28)
              else
                (0,3,0,6,11,26)
          else
            if u < 110 then
              if u < 109 then
                (1,3,2,3,12,27)
              else
                (0,4,6,9,17,23)
            else
              if u < 111 then
                (2,3,0,7,18,7)
              else
                (0,4,0,8,16,21)
      else
        if u < 120 then
          if u < 116 then
            if u < 114 then
              if u < 113 then
                (1,1,8,9,12,11)
              else
                (0,3,2,1,17,4)
            else
              if u < 115 then
                (2,1,0,8,18,5)
              else
                (0,3,0,11,16,15)
          else
            if u < 118 then
              if u < 117 then
                (1,3,9,12,14,10)
              else
                (0,4,5,10,4,1)
            else
              if u < 119 then
                (2,3,0,2,2,23)
              else
                (0,4,0,6,6,11)
        else
          if u < 124 then
            if u < 122 then
              if u < 121 then
                (2,1,10,5,6,19)
              else
                (0,3,8,2,18,28)
            else
              if u < 123 then
                (1,1,0,3,9,6)
              else
                (0,3,0,9,8,18)
          else
            if u < 126 then
              if u < 125 then
                (2,3,3,11,7,12)
              else
                (0,4,9,7,2,7)
            else
              if u < 127 then
                (1,3,0,4,1,16)
              else
                (0,4,0,12,3,19)

private def t1 : NTree :=
  (.node 556961 (.node 278390 (.node 169841 (.node 113096 (.node 73151 (.node 53846 (.node 48656 (.node 45356 (.node 43496 (.leaf 43265) (.node 45341 (.leaf 43496) (.leaf 45341))) (.node 46235 (.leaf 45356) (.node 47645 (.leaf 46235) (.leaf 47645)))) (.node 50741 (.node 49061 (.leaf 48656) (.node 50510 (.leaf 49061) (.leaf 50510))) (.node 52235 (.node 50966 (.leaf 50741) (.leaf 50966)) (.node 53375 (.leaf 52235) (.leaf 53375))))) (.node 65585 (.node 62696 (.node 55271 (.leaf 53846) (.node 59585 (.leaf 55271) (.leaf 59585))) (.node 63626 (.leaf 62696) (.node 65270 (.leaf 63626) (.leaf 65270)))) (.node 71135 (.node 69935 (.leaf 65585) (.node 71045 (.leaf 69935) (.leaf 71045))) (.node 71990 (.node 71750 (.leaf 71135) (.leaf 71750)) (.node 72545 (.leaf 71990) (.leaf 72545)))))) (.node 89375 (.node 81260 (.node 79235 (.node 74846 (.leaf 73151) (.node 75515 (.leaf 74846) (.leaf 75515))) (.node 79595 (.leaf 79235) (.node 80141 (.leaf 79595) (.leaf 80141)))) (.node 86216 (.node 84515 (.leaf 81260) (.node 84860 (.leaf 84515) (.leaf 84860))) (.node 89165 (.node 88151 (.leaf 86216) (.leaf 88151)) (.node 89195 (.leaf 89165) (.leaf 89195))))) (.node 98396 (.node 94706 (.node 90800 (.leaf 89375) (.node 93185 (.leaf 90800) (.leaf 93185))) (.node 97700 (.node 96230 (.leaf 94706) (.leaf 96230)) (.node 98240 (.leaf 97700) (.leaf 98240)))) (.node 104921 (.node 98876 (.leaf 98396) (.node 100091 (.leaf 98876) (.leaf 100091))) (.node 107681 (.node 105755 (.leaf 104921) (.leaf 105755)) (.node 108920 (.leaf 107681) (.leaf 108920))))))) (.node 144011 (.node 132701 (.node 121430 (.node 118490 (.node 114125 (.leaf 113096) (.node 114161 (.leaf 114125) (.leaf 114161))) (.node 119660 (.leaf 118490) (.node 120110 (.leaf 119660) (.leaf 120110)))) (.node 125255 (.node 121586 (.leaf 121430) (.node 121955 (.leaf 121586) (.leaf 121955))) (.node 129005 (.node 126365 (.leaf 125255) (.leaf 126365)) (.node 129980 (.leaf 129005) (.leaf 129980))))) (.node 138170 (.node 133406 (.node 133205 (.leaf 132701) (.node 133385 (.leaf 133205) (.leaf 133385))) (.node 137540 (.leaf 133406) (.node 137600 (.leaf 137540) (.leaf 137600)))) (.node 141050 (.node 138206 (.leaf 138170) (.node 139886 (.leaf 138206) (.leaf 139886))) (.node 143981 (.node 143951 (.leaf 141050) (.leaf 143951)) (.node 143996 (.leaf 143981) (.leaf 143996)))))) (.node 146405 (.node 144605 (.node 144161 (.node 144026 (.leaf 144011) (.node 144041 (.leaf 144026) (.leaf 144041))) (.node 144251 (.leaf 144161) (.node 144596 (.leaf 144251) (.leaf 144596)))) (.node 145661 (.node 144905 (.leaf 144605) (.node 145106 (.leaf 144905) (.leaf 145106))) (.node 146105 (.node 146045 (.leaf 145661) (.leaf 146045)) (.node 146150 (.leaf 146105) (.leaf 146150))))) (.node 156440 (.node 151775 (.node 146420 (.leaf 146405) (.node 147755 (.leaf 146420) (.leaf 147755))) (.node 155045 (.node 154835 (.leaf 151775) (.leaf 154835)) (.node 155285 (.leaf 155045) (.leaf 155285)))) (.node 161516 (.node 157295 (.leaf 156440) (.node 160106 (.leaf 157295) (.leaf 160106))) (.node 165521 (.node 162350 (.leaf 161516) (.leaf 162350)) (.node 167531 (.leaf 165521) (.leaf 167531)))))))) (.node 221291 (.node 201821 (.node 191225 (.node 180701 (.node 177200 (.node 170816 (.leaf 169841) (.node 176645 (.leaf 170816) (.leaf 176645))) (.node 178505 (.leaf 177200) (.node 179720 (.leaf 178505) (.leaf 179720)))) (.node 182036 (.node 181085 (.leaf 180701) (.node 181661 (.leaf 181085) (.leaf 181661))) (.node 187241 (.node 187175 (.leaf 182036) (.leaf 187175)) (.node 189686 (.leaf 187241) (.leaf 189686))))) (.node 195416 (.node 193640 (.node 191606 (.leaf 191225) (.node 192776 (.leaf 191606) (.leaf 192776))) (.node 194285 (.leaf 193640) (.node 195071 (.leaf 194285) (.leaf 195071)))) (.node 196646 (.node 195671 (.leaf 195416) (.node 196016 (.leaf 195671) (.leaf 196016))) (.node 198731 (.node 197150 (.leaf 196646) (.leaf 197150)) (.node 198761 (.leaf 198731) (.leaf 198761)))))) (.node 210521 (.node 203246 (.node 203060 (.node 202391 (.leaf 201821) (.node 202895 (.leaf 202391) (.leaf 202895))) (.node 203066 (.leaf 203060) (.node 203090 (.leaf 203066) (.leaf 203090)))) (.node 207206 (.node 206321 (.leaf 203246) (.node 206516 (.leaf 206321) (.leaf 206516))) (.node 208385 (.node 207815 (.leaf 207206) (.leaf 207815)) (.node 209570 (.leaf 208385) (.leaf 209570))))) (.node 218021 (.node 212111 (.node 210656 (.leaf 210521) (.node 210845 (.leaf 210656) (.leaf 210845))) (.node 214790 (.node 213671 (.leaf 212111) (.leaf 213671)) (.node 217496 (.leaf 214790) (.leaf 217496)))) (.node 219266 (.node 218420 (.leaf 218021) (.node 219161 (.leaf 218420) (.leaf 219161))) (.node 220475 (.node 219521 (.leaf 219266) (.leaf 219521)) (.node 220550 (.leaf 220475) (.leaf 220550))))))) (.node 247520 (.node 236375 (.node 230411 (.node 227891 (.node 221300 (.leaf 221291) (.node 227810 (.leaf 221300) (.leaf 227810))) (.node 229286 (.leaf 227891) (.node 230000 (.leaf 229286) (.leaf 230000)))) (.node 232040 (.node 231605 (.leaf 230411) (.node 231911 (.leaf 231605) (.leaf 231911))) (.node 236276 (.node 232955 (.leaf 232040) (.leaf 232955)) (.node 236336 (.leaf 236276) (.leaf 236336))))) (.node 239405 (.node 238325 (.node 236765 (.leaf 236375) (.node 237416 (.leaf 236765) (.leaf 237416))) (.node 238880 (.leaf 238325) (.node 239306 (.leaf 238880) (.leaf 239306)))) (.node 242780 (.node 239501 (.leaf 239405) (.node 240236 (.leaf 239501) (.leaf 240236))) (.node 243800 (.node 242876 (.leaf 242780) (.leaf 242876)) (.node 244091 (.leaf 243800) (.leaf 244091)))))) (.node 261215 (.node 250070 (.node 249251 (.node 248480 (.leaf 247520) (.node 248570 (.leaf 248480) (.leaf 248570))) (.node 249536 (.leaf 249251) (.node 249761 (.leaf 249536) (.leaf 249761)))) (.node 254366 (.node 251621 (.leaf 250070) (.node 252836 (.leaf 251621) (.leaf 252836))) (.node 257795 (.node 255956 (.leaf 254366) (.leaf 255956)) (.node 258350 (.leaf 257795) (.leaf 258350))))) (.node 273146 (.node 262601 (.node 261245 (.leaf 261215) (.node 262451 (.leaf 261245) (.leaf 262451))) (.node 263531 (.node 262916 (.leaf 262601) (.leaf 262916)) (.node 271046 (.leaf 263531) (.leaf 271046)))) (.node 276176 (.node 274766 (.leaf 273146) (.node 276011 (.leaf 274766) (.leaf 276011))) (.node 277511 (.node 276206 (.leaf 276176) (.leaf 276206)) (.node 278111 (.leaf 277511) (.leaf 278111))))))))) (.node 418535 (.node 356591 (.node 313985 (.node 292325 (.node 287726 (.node 279815 (.node 279155 (.leaf 278390) (.node 279536 (.leaf 279155) (.leaf 279536))) (.node 283886 (.leaf 279815) (.node 284366 (.leaf 283886) (.leaf 284366)))) (.node 288011 (.node 287861 (.leaf 287726) (.node 287906 (.leaf 287861) (.leaf 287906))) (.node 291086 (.node 289991 (.leaf 288011) (.leaf 289991)) (.node 291536 (.leaf 291086) (.leaf 291536))))) (.node 295166 (.node 294416 (.node 293501 (.leaf 292325) (.node 293591 (.leaf 293501) (.leaf 293591))) (.node 294461 (.leaf 294416) (.node 295136 (.leaf 294461) (.leaf 295136)))) (.node 309491 (.node 298676 (.leaf 295166) (.node 300926 (.leaf 298676) (.leaf 300926))) (.node 311996 (.node 311876 (.leaf 309491) (.leaf 311876)) (.node 312830 (.leaf 311996) (.leaf 312830)))))) (.node 330626 (.node 319865 (.node 317996 (.node 316205 (.leaf 313985) (.node 316916 (.leaf 316205) (.leaf 316916))) (.node 318116 (.leaf 317996) (.node 319421 (.leaf 318116) (.leaf 319421)))) (.node 322235 (.node 320825 (.leaf 319865) (.node 322055 (.leaf 320825) (.leaf 322055))) (.node 325115 (.node 324716 (.leaf 322235) (.leaf 324716)) (.node 330521 (.leaf 325115) (.leaf 330521))))) (.node 339890 (.node 334550 (.node 334331 (.leaf 330626) (.node 334385 (.leaf 334331) (.leaf 334385))) (.node 336695 (.node 335831 (.leaf 334550) (.leaf 335831)) (.node 338480 (.leaf 336695) (.leaf 338480)))) (.node 351506 (.node 348056 (.leaf 339890) (.node 350285 (.leaf 348056) (.leaf 350285))) (.node 352721 (.node 352691 (.leaf 351506) (.leaf 352691)) (.node 353450 (.leaf 352721) (.leaf 353450))))))) (.node 389150 (.node 371900 (.node 361280 (.node 358685 (.node 356600 (.leaf 356591) (.node 357020 (.leaf 356600) (.leaf 357020))) (.node 360635 (.leaf 358685) (.node 361055 (.leaf 360635) (.leaf 361055)))) (.node 362795 (.node 361550 (.leaf 361280) (.node 362231 (.leaf 361550) (.leaf 362231))) (.node 365471 (.node 362975 (.leaf 362795) (.leaf 362975)) (.node 369785 (.leaf 365471) (.leaf 369785))))) (.node 378290 (.node 375071 (.node 374015 (.leaf 371900) (.node 374615 (.leaf 374015) (.leaf 374615))) (.node 376676 (.leaf 375071) (.node 378215 (.leaf 376676) (.leaf 378215)))) (.node 383420 (.node 381011 (.leaf 378290) (.node 383180 (.leaf 381011) (.leaf 383180))) (.node 384665 (.node 384611 (.leaf 383420) (.leaf 384611)) (.node 389045 (.leaf 384665) (.leaf 389045)))))) (.node 400976 (.node 396206 (.node 393485 (.node 392810 (.leaf 389150) (.node 393290 (.leaf 392810) (.leaf 393290))) (.node 394250 (.leaf 393485) (.node 395171 (.leaf 394250) (.leaf 395171)))) (.node 399950 (.node 399455 (.leaf 396206) (.node 399926 (.leaf 399455) (.leaf 399926))) (.node 400775 (.node 400376 (.leaf 399950) (.leaf 400376)) (.node 400811 (.leaf 400775) (.leaf 400811))))) (.node 406136 (.node 403520 (.node 401795 (.leaf 400976) (.node 402575 (.leaf 401795) (.leaf 402575))) (.node 405731 (.node 405710 (.leaf 403520) (.leaf 405710)) (.node 405806 (.leaf 405731) (.leaf 405806)))) (.node 410021 (.node 406196 (.leaf 406136) (.node 406805 (.leaf 406196) (.leaf 406805))) (.node 410975 (.node 410450 (.leaf 410021) (.leaf 410450)) (.node 418175 (.leaf 410975) (.leaf 418175)))))))) (.node 492476 (.node 453446 (.node 435911 (.node 426395 (.node 423185 (.node 419195 (.leaf 418535) (.node 423125 (.leaf 419195) (.leaf 423125))) (.node 425915 (.leaf 423185) (.node 426011 (.leaf 425915) (.leaf 426011)))) (.node 431801 (.node 426566 (.leaf 426395) (.node 431765 (.leaf 426566) (.leaf 431765))) (.node 434666 (.node 434171 (.leaf 431801) (.leaf 434171)) (.node 435671 (.leaf 434666) (.leaf 435671))))) (.node 446846 (.node 440441 (.node 436055 (.leaf 435911) (.node 440135 (.leaf 436055) (.leaf 440135))) (.node 445460 (.leaf 440441) (.node 445490 (.leaf 445460) (.leaf 445490)))) (.node 450725 (.node 446945 (.leaf 446846) (.node 447905 (.leaf 446945) (.leaf 447905))) (.node 451406 (.node 451331 (.leaf 450725) (.leaf 451331)) (.node 451871 (.leaf 451406) (.leaf 451871)))))) (.node 474911 (.node 464606 (.node 462161 (.node 454490 (.leaf 453446) (.node 457781 (.leaf 454490) (.leaf 457781))) (.node 462755 (.leaf 462161) (.node 463595 (.leaf 462755) (.leaf 463595)))) (.node 466406 (.node 465005 (.leaf 464606) (.node 465926 (.leaf 465005) (.leaf 465926))) (.node 472211 (.node 472136 (.leaf 466406) (.leaf 472136)) (.node 472496 (.leaf 472211) (.leaf 472496))))) (.node 479921 (.node 476876 (.node 475691 (.leaf 474911) (.node 476135 (.leaf 475691) (.leaf 476135))) (.node 478826 (.node 477611 (.leaf 476876) (.leaf 477611)) (.node 479846 (.leaf 478826) (.leaf 479846)))) (.node 485681 (.node 481886 (.leaf 479921) (.node 484415 (.leaf 481886) (.leaf 484415))) (.node 487886 (.node 487616 (.leaf 485681) (.leaf 487616)) (.node 491651 (.leaf 487886) (.leaf 491651))))))) (.node 521675 (.node 503360 (.node 499511 (.node 494915 (.node 493100 (.leaf 492476) (.node 494036 (.leaf 493100) (.leaf 494036))) (.node 495761 (.leaf 494915) (.node 496301 (.leaf 495761) (.leaf 496301)))) (.node 500390 (.node 499991 (.leaf 499511) (.node 500276 (.leaf 499991) (.leaf 500276))) (.node 502256 (.node 500426 (.leaf 500390) (.leaf 500426)) (.node 502805 (.leaf 502256) (.leaf 502805))))) (.node 516695 (.node 515240 (.node 506570 (.leaf 503360) (.node 511100 (.leaf 506570) (.leaf 511100))) (.node 515651 (.leaf 515240) (.node 516185 (.leaf 515651) (.leaf 516185)))) (.node 519941 (.node 518576 (.leaf 516695) (.node 519455 (.leaf 518576) (.leaf 519455))) (.node 520760 (.node 520061 (.leaf 519941) (.leaf 520061)) (.node 520940 (.leaf 520760) (.leaf 520940)))))) (.node 532760 (.node 524321 (.node 523235 (.node 522656 (.leaf 521675) (.node 522665 (.leaf 522656) (.leaf 522665))) (.node 523775 (.leaf 523235) (.node 524030 (.leaf 523775) (.leaf 524030)))) (.node 526775 (.node 525710 (.leaf 524321) (.node 525980 (.leaf 525710) (.leaf 525980))) (.node 529025 (.node 528650 (.leaf 526775) (.leaf 528650)) (.node 529055 (.leaf 529025) (.leaf 529055))))) (.node 545675 (.node 538121 (.node 532925 (.leaf 532760) (.node 536540 (.leaf 532925) (.leaf 536540))) (.node 541910 (.node 539915 (.leaf 538121) (.leaf 539915)) (.node 543065 (.leaf 541910) (.leaf 543065)))) (.node 552560 (.node 546935 (.leaf 545675) (.node 547550 (.leaf 546935) (.leaf 547550))) (.node 554360 (.node 552890 (.leaf 552560) (.leaf 552890)) (.node 555785 (.leaf 554360) (.leaf 555785)))))))))) (.node 889745 (.node 736226 (.node 668315 (.node 630131 (.node 614816 (.node 559775 (.node 557936 (.node 557015 (.leaf 556961) (.node 557891 (.leaf 557015) (.leaf 557891))) (.node 559115 (.leaf 557936) (.node 559616 (.leaf 559115) (.leaf 559616)))) (.node 563366 (.node 561620 (.leaf 559775) (.node 561791 (.leaf 561620) (.leaf 561791))) (.node 569195 (.node 565040 (.leaf 563366) (.leaf 565040)) (.node 569276 (.leaf 569195) (.leaf 569276))))) (.node 618605 (.node 615146 (.node 615026 (.leaf 614816) (.node 615065 (.leaf 615026) (.leaf 615065))) (.node 615365 (.leaf 615146) (.node 615971 (.leaf 615365) (.leaf 615971)))) (.node 625676 (.node 619400 (.leaf 618605) (.node 622295 (.leaf 619400) (.leaf 622295))) (.node 627560 (.node 626636 (.leaf 625676) (.leaf 626636)) (.node 627566 (.leaf 627560) (.leaf 627566)))))) (.node 651650 (.node 644780 (.node 636761 (.node 633965 (.leaf 630131) (.node 634736 (.leaf 633965) (.leaf 634736))) (.node 640985 (.leaf 636761) (.node 642245 (.leaf 640985) (.leaf 642245)))) (.node 646415 (.node 644846 (.leaf 644780) (.node 646271 (.leaf 644846) (.leaf 646271))) (.node 650411 (.node 646631 (.leaf 646415) (.leaf 646631)) (.node 651140 (.leaf 650411) (.leaf 651140))))) (.node 660386 (.node 655970 (.node 654986 (.leaf 651650) (.node 655400 (.leaf 654986) (.leaf 655400))) (.node 657770 (.node 656726 (.leaf 655970) (.leaf 656726)) (.node 659321 (.leaf 657770) (.leaf 659321)))) (.node 662621 (.node 660401 (.leaf 660386) (.node 661391 (.leaf 660401) (.leaf 661391))) (.node 665795 (.node 663110 (.leaf 662621) (.leaf 663110)) (.node 666365 (.leaf 665795) (.leaf 666365))))))) (.node 707135 (.node 690305 (.node 680885 (.node 674486 (.node 668570 (.leaf 668315) (.node 668885 (.leaf 668570) (.leaf 668885))) (.node 677306 (.leaf 674486) (.node 678446 (.leaf 677306) (.leaf 678446)))) (.node 683741 (.node 681770 (.leaf 680885) (.node 683480 (.leaf 681770) (.leaf 683480))) (.node 684710 (.node 684071 (.leaf 683741) (.leaf 684071)) (.node 688475 (.leaf 684710) (.leaf 688475))))) (.node 692390 (.node 691061 (.node 690320 (.leaf 690305) (.node 690470 (.leaf 690320) (.leaf 690470))) (.node 691490 (.leaf 691061) (.node 692135 (.leaf 691490) (.leaf 692135)))) (.node 698540 (.node 695300 (.leaf 692390) (.node 695825 (.leaf 695300) (.leaf 695825))) (.node 703205 (.node 702731 (.leaf 698540) (.leaf 702731)) (.node 707081 (.leaf 703205) (.leaf 707081)))))) (.node 721325 (.node 715685 (.node 714665 (.node 709235 (.leaf 707135) (.node 709535 (.leaf 709235) (.leaf 709535))) (.node 715565 (.leaf 714665) (.node 715625 (.leaf 715565) (.leaf 715625)))) (.node 717050 (.node 716201 (.leaf 715685) (.node 716726 (.leaf 716201) (.leaf 716726))) (.node 719531 (.node 717896 (.leaf 717050) (.leaf 717896)) (.node 721085 (.leaf 719531) (.leaf 721085))))) (.node 727751 (.node 723281 (.node 722165 (.leaf 721325) (.node 722696 (.leaf 722165) (.leaf 722696))) (.node 726380 (.node 724436 (.leaf 723281) (.leaf 724436)) (.node 727436 (.leaf 726380) (.leaf 727436)))) (.node 728945 (.node 727955 (.leaf 727751) (.node 727970 (.leaf 727955) (.leaf 727970))) (.node 732050 (.node 730970 (.leaf 728945) (.leaf 730970)) (.node 732800 (.leaf 732050) (.leaf 732800)))))))) (.node 790166 (.node 763895 (.node 749180 (.node 740576 (.node 739136 (.node 736655 (.leaf 736226) (.node 737630 (.leaf 736655) (.leaf 737630))) (.node 739481 (.leaf 739136) (.node 740231 (.leaf 739481) (.leaf 740231)))) (.node 744956 (.node 740936 (.leaf 740576) (.node 742001 (.leaf 740936) (.leaf 742001))) (.node 745886 (.node 745160 (.leaf 744956) (.leaf 745160)) (.node 746666 (.leaf 745886) (.leaf 746666))))) (.node 757826 (.node 757466 (.node 755456 (.leaf 749180) (.node 755726 (.leaf 755456) (.leaf 755726))) (.node 757700 (.leaf 757466) (.node 757766 (.leaf 757700) (.leaf 757766)))) (.node 763421 (.node 760895 (.leaf 757826) (.node 761246 (.leaf 760895) (.leaf 761246))) (.node 763541 (.node 763436 (.leaf 763421) (.leaf 763436)) (.node 763811 (.leaf 763541) (.leaf 763811)))))) (.node 769841 (.node 766130 (.node 765251 (.node 764606 (.leaf 763895) (.node 764891 (.leaf 764606) (.leaf 764891))) (.node 765356 (.leaf 765251) (.node 765506 (.leaf 765356) (.leaf 765506)))) (.node 768176 (.node 766145 (.leaf 766130) (.node 767111 (.leaf 766145) (.leaf 767111))) (.node 769085 (.node 768230 (.leaf 768176) (.leaf 768230)) (.node 769271 (.leaf 769085) (.leaf 769271))))) (.node 785390 (.node 773786 (.node 770900 (.leaf 769841) (.node 773675 (.leaf 770900) (.leaf 773675))) (.node 780251 (.node 779270 (.leaf 773786) (.leaf 779270)) (.node 782651 (.leaf 780251) (.leaf 782651)))) (.node 788435 (.node 786716 (.leaf 785390) (.node 787781 (.leaf 786716) (.leaf 787781))) (.node 788741 (.node 788681 (.leaf 788435) (.leaf 788681)) (.node 789131 (.leaf 788741) (.leaf 789131))))))) (.node 828161 (.node 803150 (.node 800351 (.node 793130 (.node 790700 (.leaf 790166) (.node 790946 (.leaf 790700) (.leaf 790946))) (.node 799496 (.leaf 793130) (.node 799511 (.leaf 799496) (.leaf 799511)))) (.node 801566 (.node 800366 (.leaf 800351) (.node 801071 (.leaf 800366) (.leaf 801071))) (.node 802061 (.node 802025 (.leaf 801566) (.leaf 802025)) (.node 802790 (.leaf 802061) (.leaf 802790))))) (.node 809846 (.node 805916 (.node 803741 (.leaf 803150) (.node 805166 (.leaf 803741) (.leaf 805166))) (.node 806870 (.leaf 805916) (.node 808190 (.leaf 806870) (.leaf 808190)))) (.node 813641 (.node 812411 (.leaf 809846) (.node 813581 (.leaf 812411) (.leaf 813581))) (.node 819620 (.node 818630 (.leaf 813641) (.leaf 818630)) (.node 820700 (.leaf 819620) (.leaf 820700)))))) (.node 847175 (.node 833666 (.node 828785 (.node 828296 (.leaf 828161) (.node 828695 (.leaf 828296) (.leaf 828695))) (.node 830816 (.leaf 828785) (.node 831890 (.leaf 830816) (.leaf 831890)))) (.node 839261 (.node 837011 (.leaf 833666) (.node 839246 (.leaf 837011) (.leaf 839246))) (.node 840161 (.node 839540 (.leaf 839261) (.leaf 839540)) (.node 841196 (.leaf 840161) (.leaf 841196))))) (.node 874271 (.node 860441 (.node 849815 (.leaf 847175) (.node 851945 (.leaf 849815) (.leaf 851945))) (.node 863816 (.node 860870 (.leaf 860441) (.leaf 860870)) (.node 865670 (.leaf 863816) (.leaf 865670)))) (.node 884921 (.node 879986 (.leaf 874271) (.node 881306 (.leaf 879986) (.leaf 881306))) (.node 889286 (.node 887396 (.leaf 884921) (.leaf 887396)) (.node 889331 (.leaf 889286) (.leaf 889331))))))))) (.node 1035650 (.node 954710 (.node 928640 (.node 902126 (.node 896051 (.node 892145 (.node 890936 (.leaf 889745) (.node 890996 (.leaf 890936) (.leaf 890996))) (.node 893726 (.leaf 892145) (.node 894770 (.leaf 893726) (.leaf 894770)))) (.node 899690 (.node 899120 (.leaf 896051) (.node 899600 (.leaf 899120) (.leaf 899600))) (.node 900161 (.node 900140 (.leaf 899690) (.leaf 900140)) (.node 901826 (.leaf 900161) (.leaf 901826))))) (.node 921095 (.node 910691 (.node 905006 (.leaf 902126) (.node 908060 (.leaf 905006) (.leaf 908060))) (.node 910991 (.leaf 910691) (.node 920726 (.leaf 910991) (.leaf 920726)))) (.node 923546 (.node 921635 (.leaf 921095) (.node 922871 (.leaf 921635) (.leaf 922871))) (.node 925061 (.node 924860 (.leaf 923546) (.leaf 924860)) (.node 927110 (.leaf 925061) (.leaf 927110)))))) (.node 940490 (.node 931655 (.node 930176 (.node 929090 (.leaf 928640) (.node 929516 (.leaf 929090) (.leaf 929516))) (.node 931145 (.leaf 930176) (.node 931241 (.leaf 931145) (.leaf 931241)))) (.node 936470 (.node 931820 (.leaf 931655) (.node 933356 (.leaf 931820) (.leaf 933356))) (.node 939875 (.node 939695 (.leaf 936470) (.leaf 939695)) (.node 939926 (.leaf 939875) (.leaf 939926))))) (.node 948320 (.node 942350 (.node 941885 (.leaf 940490) (.node 941945 (.leaf 941885) (.leaf 941945))) (.node 946145 (.node 945470 (.leaf 942350) (.leaf 945470)) (.node 948290 (.leaf 946145) (.leaf 948290)))) (.node 951125 (.node 948440 (.leaf 948320) (.node 950540 (.leaf 948440) (.leaf 950540))) (.node 952250 (.node 951200 (.leaf 951125) (.leaf 951200)) (.node 953891 (.leaf 952250) (.leaf 953891))))))) (.node 990560 (.node 972170 (.node 968585 (.node 959525 (.node 959090 (.leaf 954710) (.node 959435 (.leaf 959090) (.leaf 959435))) (.node 963335 (.leaf 959525) (.node 965510 (.leaf 963335) (.leaf 965510)))) (.node 971885 (.node 970490 (.leaf 968585) (.node 970946 (.leaf 970490) (.leaf 970946))) (.node 971966 (.node 971930 (.leaf 971885) (.leaf 971930)) (.node 972005 (.leaf 971966) (.leaf 972005))))) (.node 974705 (.node 972620 (.node 972230 (.leaf 972170) (.node 972410 (.leaf 972230) (.leaf 972410))) (.node 973535 (.leaf 972620) (.node 974300 (.leaf 973535) (.leaf 974300)))) (.node 976760 (.node 975575 (.leaf 974705) (.node 975770 (.leaf 975575) (.leaf 975770))) (.node 989030 (.node 985970 (.leaf 976760) (.leaf 985970)) (.node 989120 (.leaf 989030) (.leaf 989120)))))) (.node 1009586 (.node 1001630 (.node 994751 (.node 992336 (.leaf 990560) (.node 992741 (.leaf 992336) (.leaf 992741))) (.node 996680 (.leaf 994751) (.node 1000226 (.leaf 996680) (.leaf 1000226)))) (.node 1006640 (.node 1002206 (.leaf 1001630) (.node 1002311 (.leaf 1002206) (.leaf 1002311))) (.node 1008725 (.node 1007690 (.leaf 1006640) (.leaf 1007690)) (.node 1009445 (.leaf 1008725) (.leaf 1009445))))) (.node 1021910 (.node 1017140 (.node 1011200 (.leaf 1009586) (.node 1011926 (.leaf 1011200) (.leaf 1011926))) (.node 1021346 (.node 1021256 (.leaf 1017140) (.leaf 1021256)) (.node 1021406 (.leaf 1021346) (.leaf 1021406)))) (.node 1032110 (.node 1027151 (.leaf 1021910) (.node 1032020 (.leaf 1027151) (.leaf 1032020))) (.node 1032641 (.node 1032551 (.leaf 1032110) (.leaf 1032551)) (.node 1035320 (.leaf 1032641) (.leaf 1035320)))))))) (.node 1095650 (.node 1055525 (.node 1046651 (.node 1041236 (.node 1040765 (.node 1035785 (.leaf 1035650) (.node 1036316 (.leaf 1035785) (.leaf 1036316))) (.node 1040780 (.leaf 1040765) (.node 1040930 (.leaf 1040780) (.leaf 1040930)))) (.node 1043696 (.node 1041701 (.leaf 1041236) (.node 1041836 (.leaf 1041701) (.leaf 1041836))) (.node 1045130 (.node 1044806 (.leaf 1043696) (.leaf 1044806)) (.node 1045346 (.leaf 1045130) (.leaf 1045346))))) (.node 1052810 (.node 1049876 (.node 1047071 (.leaf 1046651) (.node 1048691 (.leaf 1047071) (.leaf 1048691))) (.node 1050221 (.leaf 1049876) (.node 1051640 (.leaf 1050221) (.leaf 1051640)))) (.node 1053566 (.node 1052960 (.leaf 1052810) (.node 1053476 (.leaf 1052960) (.leaf 1053476))) (.node 1054100 (.node 1053746 (.leaf 1053566) (.leaf 1053746)) (.node 1054121 (.leaf 1054100) (.leaf 1054121)))))) (.node 1075370 (.node 1066865 (.node 1058291 (.node 1056221 (.leaf 1055525) (.node 1058231 (.leaf 1056221) (.leaf 1058231))) (.node 1062146 (.leaf 1058291) (.node 1062236 (.leaf 1062146) (.leaf 1062236)))) (.node 1070645 (.node 1067735 (.leaf 1066865) (.node 1068980 (.leaf 1067735) (.leaf 1068980))) (.node 1073906 (.node 1071665 (.leaf 1070645) (.leaf 1071665)) (.node 1074305 (.leaf 1073906) (.leaf 1074305))))) (.node 1086296 (.node 1076981 (.node 1076375 (.leaf 1075370) (.node 1076441 (.leaf 1076375) (.leaf 1076441))) (.node 1082915 (.node 1082561 (.leaf 1076981) (.leaf 1082561)) (.node 1084571 (.leaf 1082915) (.leaf 1084571)))) (.node 1089980 (.node 1087310 (.leaf 1086296) (.node 1089410 (.leaf 1087310) (.leaf 1089410))) (.node 1094801 (.node 1092590 (.leaf 1089980) (.leaf 1092590)) (.node 1095206 (.leaf 1094801) (.leaf 1095206))))))) (.node 1134431 (.node 1113896 (.node 1107230 (.node 1102886 (.node 1099031 (.leaf 1095650) (.node 1099841 (.leaf 1099031) (.leaf 1099841))) (.node 1105040 (.leaf 1102886) (.node 1105136 (.leaf 1105040) (.leaf 1105136)))) (.node 1108715 (.node 1108436 (.leaf 1107230) (.node 1108700 (.leaf 1108436) (.leaf 1108700))) (.node 1109201 (.node 1108766 (.leaf 1108715) (.leaf 1108766)) (.node 1110881 (.leaf 1109201) (.leaf 1110881))))) (.node 1123595 (.node 1118246 (.node 1114046 (.leaf 1113896) (.node 1115996 (.leaf 1114046) (.leaf 1115996))) (.node 1119566 (.node 1118396 (.leaf 1118246) (.leaf 1118396)) (.node 1123256 (.leaf 1119566) (.leaf 1123256)))) (.node 1127471 (.node 1124336 (.leaf 1123595) (.node 1124756 (.leaf 1124336) (.leaf 1124756))) (.node 1132220 (.node 1127810 (.leaf 1127471) (.leaf 1127810)) (.node 1133015 (.leaf 1132220) (.leaf 1133015)))))) (.node 1159745 (.node 1146086 (.node 1139705 (.node 1134890 (.leaf 1134431) (.node 1137470 (.leaf 1134890) (.leaf 1137470))) (.node 1140455 (.leaf 1139705) (.node 1143761 (.leaf 1140455) (.leaf 1143761)))) (.node 1156505 (.node 1146275 (.leaf 1146086) (.node 1153736 (.leaf 1146275) (.leaf 1153736))) (.node 1157840 (.node 1157435 (.leaf 1156505) (.leaf 1157435)) (.node 1158566 (.leaf 1157840) (.leaf 1158566))))) (.node 1173746 (.node 1162910 (.node 1160141 (.leaf 1159745) (.node 1160426 (.leaf 1160141) (.leaf 1160426))) (.node 1169291 (.node 1168766 (.leaf 1162910) (.leaf 1168766)) (.node 1171070 (.leaf 1169291) (.leaf 1171070)))) (.node 1174721 (.node 1173845 (.leaf 1173746) (.node 1174250 (.leaf 1173845) (.leaf 1174250))) (.node 1180235 (.node 1178366 (.leaf 1174721) (.leaf 1178366)) (.node 1180736 (.leaf 1180235) (.leaf 1180736)))))))))))

private def t2 : NTree :=
  (.node 645539 (.node 323624 (.node 185129 (.node 111869 (.node 75029 (.node 63149 (.node 56449 (.node 49064 (.node 48089 (.leaf 47519) (.leaf 48089)) (.node 49289 (.leaf 49064) (.node 54479 (.leaf 49289) (.leaf 54479)))) (.node 58274 (.node 57059 (.leaf 56449) (.leaf 57059)) (.node 59699 (.leaf 58274) (.node 62969 (.leaf 59699) (.leaf 62969))))) (.node 69494 (.node 65279 (.node 64348 (.leaf 63149) (.leaf 64348)) (.node 67348 (.leaf 65279) (.node 67724 (.leaf 67348) (.leaf 67724)))) (.node 72509 (.node 70364 (.leaf 69494) (.node 71999 (.leaf 70364) (.leaf 71999))) (.node 73814 (.leaf 72509) (.node 73819 (.leaf 73814) (.leaf 73819)))))) (.node 93434 (.node 81134 (.node 76289 (.node 75869 (.leaf 75029) (.leaf 75869)) (.node 76964 (.leaf 76289) (.node 77624 (.leaf 76964) (.leaf 77624)))) (.node 91894 (.node 87164 (.leaf 81134) (.node 91694 (.leaf 87164) (.leaf 91694))) (.node 92759 (.leaf 91894) (.node 92834 (.leaf 92759) (.leaf 92834))))) (.node 107549 (.node 95369 (.node 94019 (.leaf 93434) (.leaf 94019)) (.node 96269 (.leaf 95369) (.node 104309 (.leaf 96269) (.leaf 104309)))) (.node 109124 (.node 107849 (.leaf 107549) (.node 109094 (.leaf 107849) (.leaf 109094))) (.node 109349 (.leaf 109124) (.node 110339 (.leaf 109349) (.leaf 110339))))))) (.node 152024 (.node 137939 (.node 116639 (.node 112934 (.node 111964 (.leaf 111869) (.leaf 111964)) (.node 113249 (.leaf 112934) (.node 116450 (.leaf 113249) (.leaf 116450)))) (.node 128444 (.node 119294 (.leaf 116639) (.leaf 119294)) (.node 132704 (.leaf 128444) (.node 135614 (.leaf 132704) (.leaf 135614))))) (.node 140894 (.node 139049 (.node 138464 (.leaf 137939) (.leaf 138464)) (.node 139334 (.leaf 139049) (.node 140279 (.leaf 139334) (.leaf 140279)))) (.node 145363 (.node 141299 (.leaf 140894) (.node 145184 (.leaf 141299) (.leaf 145184))) (.node 149939 (.leaf 145363) (.node 150059 (.leaf 149939) (.leaf 150059)))))) (.node 170024 (.node 158954 (.node 154094 (.node 152744 (.leaf 152024) (.leaf 152744)) (.node 154874 (.leaf 154094) (.node 157559 (.leaf 154874) (.leaf 157559)))) (.node 166139 (.node 159614 (.leaf 158954) (.node 161224 (.leaf 159614) (.leaf 161224))) (.node 167834 (.leaf 166139) (.node 168209 (.leaf 167834) (.leaf 168209))))) (.node 178559 (.node 175424 (.node 174599 (.leaf 170024) (.leaf 174599)) (.node 177074 (.leaf 175424) (.node 177410 (.leaf 177074) (.leaf 177410)))) (.node 180704 (.node 178979 (.leaf 178559) (.node 180584 (.leaf 178979) (.leaf 180584))) (.node 180719 (.leaf 180704) (.node 181594 (.leaf 180719) (.leaf 181594)))))))) (.node 261329 (.node 218699 (.node 198734 (.node 191549 (.node 186494 (.node 186224 (.leaf 185129) (.leaf 186224)) (.node 186854 (.leaf 186494) (.node 187424 (.leaf 186854) (.leaf 187424)))) (.node 193573 (.node 193019 (.leaf 191549) (.leaf 193019)) (.node 196574 (.leaf 193573) (.node 196904 (.leaf 196574) (.leaf 196904))))) (.node 206474 (.node 201299 (.node 199844 (.leaf 198734) (.leaf 199844)) (.node 201824 (.leaf 201299) (.node 202069 (.leaf 201824) (.leaf 202069)))) (.node 213995 (.node 208784 (.leaf 206474) (.node 210148 (.leaf 208784) (.leaf 210148))) (.node 218354 (.leaf 213995) (.node 218414 (.leaf 218354) (.leaf 218414)))))) (.node 251294 (.node 228794 (.node 225884 (.node 222824 (.leaf 218699) (.leaf 222824)) (.node 226664 (.leaf 225884) (.node 228569 (.leaf 226664) (.leaf 228569)))) (.node 238589 (.node 233459 (.leaf 228794) (.node 233639 (.leaf 233459) (.leaf 233639))) (.node 248564 (.leaf 238589) (.node 249509 (.leaf 248564) (.leaf 249509))))) (.node 257849 (.node 254789 (.node 254624 (.leaf 251294) (.leaf 254624)) (.node 255899 (.leaf 254789) (.node 257189 (.leaf 255899) (.leaf 257189)))) (.node 259753 (.node 258299 (.leaf 257849) (.node 259349 (.leaf 258299) (.leaf 259349))) (.node 260894 (.leaf 259753) (.node 260924 (.leaf 260894) (.leaf 260924))))))) (.node 300724 (.node 280529 (.node 271124 (.node 261464 (.node 261389 (.leaf 261329) (.leaf 261389)) (.node 262079 (.leaf 261464) (.node 270884 (.leaf 262079) (.leaf 270884)))) (.node 275789 (.node 274304 (.leaf 271124) (.leaf 274304)) (.node 277694 (.leaf 275789) (.node 278549 (.leaf 277694) (.leaf 278549))))) (.node 285059 (.node 282764 (.node 281585 (.leaf 280529) (.leaf 281585)) (.node 282869 (.leaf 282764) (.node 283379 (.leaf 282869) (.leaf 283379)))) (.node 296959 (.node 285089 (.leaf 285059) (.node 292244 (.leaf 285089) (.leaf 292244))) (.node 297359 (.leaf 296959) (.node 299879 (.leaf 297359) (.leaf 299879)))))) (.node 317264 (.node 308189 (.node 304214 (.node 302309 (.leaf 300724) (.leaf 302309)) (.node 307034 (.leaf 304214) (.node 307634 (.leaf 307034) (.leaf 307634)))) (.node 313484 (.node 310879 (.leaf 308189) (.node 312209 (.leaf 310879) (.leaf 312209))) (.node 313499 (.leaf 313484) (.node 314129 (.leaf 313499) (.leaf 314129))))) (.node 320593 (.node 318094 (.node 317849 (.leaf 317264) (.leaf 317849)) (.node 318779 (.leaf 318094) (.node 320219 (.leaf 318779) (.leaf 320219)))) (.node 321658 (.node 321529 (.leaf 320593) (.node 321539 (.leaf 321529) (.leaf 321539))) (.node 322544 (.leaf 321658) (.node 323519 (.leaf 322544) (.leaf 323519))))))))) (.node 486284 (.node 401384 (.node 365539 (.node 347849 (.node 333794 (.node 328664 (.node 324245 (.leaf 323624) (.leaf 324245)) (.node 329084 (.leaf 328664) (.node 333734 (.leaf 329084) (.leaf 333734)))) (.node 339404 (.node 338249 (.leaf 333794) (.leaf 338249)) (.node 339794 (.leaf 339404) (.node 341699 (.leaf 339794) (.leaf 341699))))) (.node 358994 (.node 354779 (.node 352169 (.leaf 347849) (.leaf 352169)) (.node 358619 (.leaf 354779) (.node 358739 (.leaf 358619) (.leaf 358739)))) (.node 362729 (.node 359429 (.leaf 358994) (.node 359729 (.leaf 359429) (.leaf 359729))) (.node 365054 (.leaf 362729) (.node 365129 (.leaf 365054) (.leaf 365129)))))) (.node 385244 (.node 372404 (.node 369389 (.node 366598 (.leaf 365539) (.leaf 366598)) (.node 369599 (.leaf 369389) (.node 370168 (.leaf 369599) (.leaf 370168)))) (.node 379484 (.node 376994 (.leaf 372404) (.node 378734 (.leaf 376994) (.leaf 378734))) (.node 383114 (.leaf 379484) (.node 383489 (.leaf 383114) (.leaf 383489))))) (.node 393433 (.node 389750 (.node 386039 (.leaf 385244) (.leaf 386039)) (.node 392264 (.leaf 389750) (.node 393314 (.leaf 392264) (.leaf 393314)))) (.node 395069 (.node 393974 (.leaf 393433) (.node 394904 (.leaf 393974) (.leaf 394904))) (.node 400184 (.leaf 395069) (.node 400859 (.leaf 400184) (.leaf 400859))))))) (.node 439334 (.node 421319 (.node 404474 (.node 402599 (.node 401999 (.leaf 401384) (.leaf 401999)) (.node 403534 (.leaf 402599) (.node 404234 (.leaf 403534) (.leaf 404234)))) (.node 417674 (.node 412169 (.leaf 404474) (.leaf 412169)) (.node 420314 (.leaf 417674) (.node 421064 (.leaf 420314) (.leaf 421064))))) (.node 431338 (.node 424684 (.node 424529 (.leaf 421319) (.leaf 424529)) (.node 425323 (.leaf 424684) (.node 430724 (.leaf 425323) (.leaf 430724)))) (.node 432134 (.node 431339 (.leaf 431338) (.node 431570 (.leaf 431339) (.leaf 431570))) (.node 438005 (.leaf 432134) (.node 438479 (.leaf 438005) (.leaf 438479)))))) (.node 466919 (.node 456014 (.node 450644 (.node 445244 (.leaf 439334) (.leaf 445244)) (.node 451274 (.leaf 450644) (.node 453914 (.leaf 451274) (.leaf 453914)))) (.node 463649 (.node 461554 (.leaf 456014) (.node 462049 (.leaf 461554) (.leaf 462049))) (.node 463844 (.leaf 463649) (.node 466814 (.leaf 463844) (.leaf 466814))))) (.node 477043 (.node 467279 (.node 467075 (.leaf 466919) (.leaf 467075)) (.node 470353 (.leaf 467279) (.node 471628 (.leaf 470353) (.leaf 471628)))) (.node 477629 (.node 477463 (.leaf 477043) (.node 477584 (.leaf 477463) (.leaf 477584))) (.node 478319 (.leaf 477629) (.node 479324 (.leaf 478319) (.leaf 479324)))))))) (.node 548774 (.node 516119 (.node 499145 (.node 491504 (.node 487109 (.node 486569 (.leaf 486284) (.leaf 486569)) (.node 487139 (.leaf 487109) (.node 491399 (.leaf 487139) (.leaf 491399)))) (.node 495449 (.node 493019 (.leaf 491504) (.leaf 493019)) (.node 495719 (.leaf 495449) (.node 496844 (.leaf 495719) (.leaf 496844))))) (.node 506114 (.node 501569 (.node 500174 (.leaf 499145) (.leaf 500174)) (.node 503189 (.leaf 501569) (.node 504554 (.leaf 503189) (.leaf 504554)))) (.node 507989 (.node 506819 (.leaf 506114) (.node 507494 (.leaf 506819) (.leaf 507494))) (.node 508274 (.leaf 507989) (.node 510935 (.leaf 508274) (.leaf 510935)))))) (.node 523334 (.node 519944 (.node 517589 (.node 517229 (.leaf 516119) (.leaf 517229)) (.node 519389 (.leaf 517589) (.node 519494 (.leaf 519389) (.leaf 519494)))) (.node 522419 (.node 521504 (.leaf 519944) (.node 522005 (.leaf 521504) (.leaf 522005))) (.node 523154 (.leaf 522419) (.node 523214 (.leaf 523154) (.leaf 523214))))) (.node 539915 (.node 527234 (.node 526468 (.leaf 523334) (.leaf 526468)) (.node 528944 (.leaf 527234) (.node 533654 (.leaf 528944) (.leaf 533654)))) (.node 544559 (.node 542999 (.leaf 539915) (.node 543914 (.leaf 542999) (.leaf 543914))) (.node 545024 (.leaf 544559) (.node 545489 (.leaf 545024) (.leaf 545489))))))) (.node 615914 (.node 561224 (.node 557234 (.node 552439 (.node 551744 (.leaf 548774) (.leaf 551744)) (.node 554699 (.leaf 552439) (.node 556189 (.leaf 554699) (.leaf 556189)))) (.node 559049 (.node 557534 (.leaf 557234) (.leaf 557534)) (.node 559664 (.leaf 559049) (.node 560159 (.leaf 559664) (.leaf 560159))))) (.node 565529 (.node 562709 (.node 562319 (.leaf 561224) (.leaf 562319)) (.node 562769 (.leaf 562709) (.node 563699 (.leaf 562769) (.leaf 563699)))) (.node 568949 (.node 566804 (.leaf 565529) (.node 567224 (.leaf 566804) (.leaf 567224))) (.node 570119 (.leaf 568949) (.node 570179 (.leaf 570119) (.leaf 570179)))))) (.node 630404 (.node 624584 (.node 616894 (.node 616214 (.leaf 615914) (.leaf 616214)) (.node 617579 (.leaf 616894) (.node 623690 (.leaf 617579) (.leaf 623690)))) (.node 629144 (.node 627554 (.leaf 624584) (.node 629114 (.leaf 627554) (.leaf 629114))) (.node 629999 (.leaf 629144) (.node 630335 (.leaf 629999) (.leaf 630335))))) (.node 638009 (.node 634529 (.node 633464 (.leaf 630404) (.leaf 633464)) (.node 635639 (.leaf 634529) (.node 637559 (.leaf 635639) (.leaf 637559)))) (.node 643709 (.node 643079 (.leaf 638009) (.node 643280 (.leaf 643079) (.leaf 643280))) (.node 643799 (.leaf 643709) (.node 644354 (.leaf 643799) (.leaf 644354)))))))))) (.node 920819 (.node 787454 (.node 711869 (.node 681239 (.node 664199 (.node 650464 (.node 647414 (.node 647039 (.leaf 645539) (.leaf 647039)) (.node 647489 (.leaf 647414) (.node 649184 (.leaf 647489) (.leaf 649184)))) (.node 654989 (.node 654509 (.leaf 650464) (.leaf 654509)) (.node 658904 (.leaf 654989) (.node 661889 (.leaf 658904) (.leaf 661889))))) (.node 668939 (.node 667079 (.node 665189 (.leaf 664199) (.leaf 665189)) (.node 668774 (.leaf 667079) (.node 668864 (.leaf 668774) (.leaf 668864)))) (.node 675404 (.node 671219 (.leaf 668939) (.node 673979 (.leaf 671219) (.leaf 673979))) (.node 679759 (.leaf 675404) (.node 680234 (.leaf 679759) (.leaf 680234)))))) (.node 698009 (.node 684659 (.node 682634 (.node 682439 (.leaf 681239) (.leaf 682439)) (.node 684059 (.leaf 682634) (.node 684194 (.leaf 684059) (.leaf 684194)))) (.node 690314 (.node 687614 (.leaf 684659) (.node 687919 (.leaf 687614) (.leaf 687919))) (.node 690959 (.leaf 690314) (.node 697364 (.leaf 690959) (.leaf 697364))))) (.node 704518 (.node 700949 (.node 700229 (.leaf 698009) (.leaf 700229)) (.node 701234 (.leaf 700949) (.node 701638 (.leaf 701234) (.leaf 701638)))) (.node 708344 (.node 706649 (.leaf 704518) (.node 707630 (.leaf 706649) (.leaf 707630))) (.node 709144 (.leaf 708344) (.node 710849 (.leaf 709144) (.leaf 710849))))))) (.node 749984 (.node 727769 (.node 719789 (.node 717254 (.node 716900 (.leaf 711869) (.leaf 716900)) (.node 719024 (.leaf 717254) (.node 719549 (.leaf 719024) (.leaf 719549)))) (.node 723179 (.node 721904 (.leaf 719789) (.leaf 721904)) (.node 725234 (.leaf 723179) (.node 725884 (.leaf 725234) (.leaf 725884))))) (.node 736394 (.node 732404 (.node 729650 (.leaf 727769) (.leaf 729650)) (.node 732419 (.leaf 732404) (.node 736364 (.leaf 732419) (.leaf 736364)))) (.node 741809 (.node 739694 (.leaf 736394) (.node 740264 (.leaf 739694) (.leaf 740264))) (.node 749129 (.leaf 741809) (.node 749879 (.leaf 749129) (.leaf 749879)))))) (.node 773429 (.node 766949 (.node 760085 (.node 759689 (.leaf 749984) (.leaf 759689)) (.node 760649 (.leaf 760085) (.node 764384 (.leaf 760649) (.leaf 764384)))) (.node 771689 (.node 768734 (.leaf 766949) (.node 768859 (.leaf 768734) (.leaf 768859))) (.node 772055 (.leaf 771689) (.node 772889 (.leaf 772055) (.leaf 772889))))) (.node 781679 (.node 777374 (.node 773474 (.leaf 773429) (.leaf 773474)) (.node 778334 (.leaf 777374) (.node 780644 (.leaf 778334) (.leaf 780644)))) (.node 783614 (.node 782099 (.leaf 781679) (.node 783163 (.leaf 782099) (.leaf 783163))) (.node 784694 (.leaf 783614) (.node 785564 (.leaf 784694) (.leaf 785564)))))))) (.node 844859 (.node 810614 (.node 798545 (.node 790138 (.node 788720 (.node 787949 (.leaf 787454) (.leaf 787949)) (.node 788774 (.leaf 788720) (.node 789725 (.leaf 788774) (.leaf 789725)))) (.node 791360 (.node 790205 (.leaf 790138) (.leaf 790205)) (.node 792119 (.leaf 791360) (.node 792449 (.leaf 792119) (.leaf 792449))))) (.node 801884 (.node 799724 (.node 798629 (.leaf 798545) (.leaf 798629)) (.node 800324 (.leaf 799724) (.node 800534 (.leaf 800324) (.leaf 800534)))) (.node 806984 (.node 804914 (.leaf 801884) (.node 806309 (.leaf 804914) (.leaf 806309))) (.node 807899 (.leaf 806984) (.node 809114 (.leaf 807899) (.leaf 809114)))))) (.node 828209 (.node 821354 (.node 815090 (.node 812834 (.leaf 810614) (.leaf 812834)) (.node 820115 (.leaf 815090) (.node 820574 (.leaf 820115) (.leaf 820574)))) (.node 823544 (.node 822764 (.leaf 821354) (.node 823064 (.leaf 822764) (.leaf 823064))) (.node 823919 (.leaf 823544) (.node 827869 (.leaf 823919) (.leaf 827869))))) (.node 834104 (.node 831074 (.node 830924 (.leaf 828209) (.leaf 830924)) (.node 831104 (.leaf 831074) (.node 832154 (.leaf 831104) (.leaf 832154)))) (.node 841469 (.node 838589 (.leaf 834104) (.node 841304 (.leaf 838589) (.leaf 841304))) (.node 843284 (.leaf 841469) (.node 843539 (.leaf 843284) (.leaf 843539))))))) (.node 885704 (.node 854264 (.node 850220 (.node 845084 (.node 844964 (.leaf 844859) (.leaf 844964)) (.node 847544 (.leaf 845084) (.node 847934 (.leaf 847544) (.leaf 847934)))) (.node 850979 (.node 850694 (.leaf 850220) (.leaf 850694)) (.node 851114 (.leaf 850979) (.node 853919 (.leaf 851114) (.leaf 853919))))) (.node 871730 (.node 864784 (.node 859199 (.leaf 854264) (.leaf 859199)) (.node 864989 (.leaf 864784) (.node 867239 (.leaf 864989) (.leaf 867239)))) (.node 880954 (.node 873958 (.leaf 871730) (.node 879269 (.leaf 873958) (.leaf 879269))) (.node 884924 (.leaf 880954) (.node 885613 (.leaf 884924) (.leaf 885613)))))) (.node 905834 (.node 899939 (.node 889814 (.node 886594 (.leaf 885704) (.leaf 886594)) (.node 891755 (.leaf 889814) (.node 893009 (.leaf 891755) (.leaf 893009)))) (.node 902849 (.node 901228 (.leaf 899939) (.node 902669 (.leaf 901228) (.leaf 902669))) (.node 903524 (.leaf 902849) (.node 904919 (.leaf 903524) (.leaf 904919))))) (.node 912449 (.node 907234 (.node 905894 (.leaf 905834) (.leaf 905894)) (.node 910034 (.leaf 907234) (.node 912193 (.leaf 910034) (.leaf 912193)))) (.node 915644 (.node 912899 (.leaf 912449) (.node 913219 (.leaf 912899) (.leaf 913219))) (.node 915853 (.leaf 915644) (.node 918433 (.leaf 915853) (.leaf 918433))))))))) (.node 1044809 (.node 991184 (.node 955334 (.node 933359 (.node 930014 (.node 925484 (.node 924404 (.leaf 920819) (.leaf 924404)) (.node 927494 (.leaf 925484) (.node 927854 (.leaf 927494) (.leaf 927854)))) (.node 931739 (.node 930389 (.leaf 930014) (.leaf 930389)) (.node 931904 (.leaf 931739) (.node 933044 (.leaf 931904) (.leaf 933044))))) (.node 944354 (.node 933599 (.node 933509 (.leaf 933359) (.leaf 933509)) (.node 941099 (.leaf 933599) (.node 941474 (.leaf 941099) (.leaf 941474)))) (.node 948868 (.node 945479 (.leaf 944354) (.node 948584 (.leaf 945479) (.leaf 948584))) (.node 952784 (.leaf 948868) (.node 955259 (.leaf 952784) (.leaf 955259)))))) (.node 974549 (.node 964063 (.node 960794 (.node 956639 (.leaf 955334) (.leaf 956639)) (.node 961319 (.leaf 960794) (.node 963650 (.leaf 961319) (.leaf 963650)))) (.node 973139 (.node 970199 (.leaf 964063) (.node 971008 (.leaf 970199) (.leaf 971008))) (.node 974039 (.leaf 973139) (.node 974099 (.leaf 974039) (.leaf 974099))))) (.node 980879 (.node 975314 (.node 974594 (.leaf 974549) (.leaf 974594)) (.node 976529 (.leaf 975314) (.node 976589 (.leaf 976529) (.leaf 976589)))) (.node 985049 (.node 981029 (.leaf 980879) (.node 985034 (.leaf 981029) (.leaf 985034))) (.node 985949 (.leaf 985049) (.node 986564 (.leaf 985949) (.leaf 986564))))))) (.node 1015799 (.node 1006604 (.node 994664 (.node 991979 (.node 991844 (.leaf 991184) (.leaf 991844)) (.node 993029 (.leaf 991979) (.node 993464 (.leaf 993029) (.leaf 993464)))) (.node 1001024 (.node 1000469 (.leaf 994664) (.leaf 1000469)) (.node 1004210 (.leaf 1001024) (.node 1004803 (.leaf 1004210) (.leaf 1004803))))) (.node 1011599 (.node 1010159 (.node 1009528 (.leaf 1006604) (.leaf 1009528)) (.node 1010609 (.leaf 1010159) (.node 1011238 (.leaf 1010609) (.leaf 1011238)))) (.node 1015139 (.node 1013144 (.leaf 1011599) (.node 1014959 (.leaf 1013144) (.leaf 1014959))) (.node 1015364 (.leaf 1015139) (.node 1015394 (.leaf 1015364) (.leaf 1015394)))))) (.node 1032379 (.node 1022249 (.node 1016924 (.node 1016504 (.leaf 1015799) (.leaf 1016504)) (.node 1017089 (.leaf 1016924) (.node 1021874 (.leaf 1017089) (.leaf 1021874)))) (.node 1026794 (.node 1022639 (.leaf 1022249) (.node 1025864 (.leaf 1022639) (.leaf 1025864))) (.node 1029824 (.leaf 1026794) (.node 1032239 (.leaf 1029824) (.leaf 1032239))))) (.node 1041299 (.node 1034609 (.node 1034504 (.leaf 1032379) (.leaf 1034504)) (.node 1036604 (.leaf 1034609) (.node 1037324 (.leaf 1036604) (.leaf 1037324)))) (.node 1042709 (.node 1041674 (.leaf 1041299) (.node 1042199 (.leaf 1041674) (.leaf 1042199))) (.node 1043414 (.leaf 1042709) (.node 1043894 (.leaf 1043414) (.leaf 1043894)))))))) (.node 1090109 (.node 1065179 (.node 1052009 (.node 1046669 (.node 1045924 (.node 1045603 (.leaf 1044809) (.leaf 1045603)) (.node 1046240 (.leaf 1045924) (.node 1046309 (.leaf 1046240) (.leaf 1046309)))) (.node 1051364 (.node 1047614 (.leaf 1046669) (.leaf 1047614)) (.node 1051370 (.leaf 1051364) (.node 1051409 (.leaf 1051370) (.leaf 1051409))))) (.node 1056734 (.node 1053719 (.node 1053149 (.leaf 1052009) (.leaf 1053149)) (.node 1055654 (.leaf 1053719) (.node 1055744 (.leaf 1055654) (.leaf 1055744)))) (.node 1063004 (.node 1057469 (.leaf 1056734) (.node 1057889 (.leaf 1057469) (.leaf 1057889))) (.node 1063094 (.leaf 1063004) (.node 1063544 (.leaf 1063094) (.leaf 1063544)))))) (.node 1078169 (.node 1072799 (.node 1066370 (.node 1065479 (.leaf 1065179) (.leaf 1065479)) (.node 1066829 (.leaf 1066370) (.node 1069858 (.leaf 1066829) (.leaf 1069858)))) (.node 1077314 (.node 1075214 (.leaf 1072799) (.node 1076984 (.leaf 1075214) (.leaf 1076984))) (.node 1077749 (.leaf 1077314) (.node 1078049 (.leaf 1077749) (.leaf 1078049))))) (.node 1085864 (.node 1081640 (.node 1078184 (.leaf 1078169) (.leaf 1078184)) (.node 1083434 (.leaf 1081640) (.node 1084700 (.leaf 1083434) (.leaf 1084700)))) (.node 1088465 (.node 1087379 (.leaf 1085864) (.node 1088293 (.leaf 1087379) (.leaf 1088293))) (.node 1088999 (.leaf 1088465) (.node 1089605 (.leaf 1088999) (.leaf 1089605))))))) (.node 1129454 (.node 1114634 (.node 1099430 (.node 1093025 (.node 1091459 (.leaf 1090109) (.leaf 1091459)) (.node 1097519 (.leaf 1093025) (.node 1097699 (.leaf 1097519) (.leaf 1097699)))) (.node 1107104 (.node 1103984 (.leaf 1099430) (.node 1105634 (.leaf 1103984) (.leaf 1105634))) (.node 1110268 (.leaf 1107104) (.node 1110545 (.leaf 1110268) (.leaf 1110545))))) (.node 1122614 (.node 1118264 (.node 1115069 (.leaf 1114634) (.leaf 1115069)) (.node 1119329 (.leaf 1118264) (.node 1122464 (.leaf 1119329) (.leaf 1122464)))) (.node 1127729 (.node 1127564 (.leaf 1122614) (.node 1127684 (.leaf 1127564) (.leaf 1127684))) (.node 1128749 (.leaf 1127729) (.node 1128899 (.leaf 1128749) (.leaf 1128899)))))) (.node 1148009 (.node 1135919 (.node 1130039 (.node 1129949 (.leaf 1129454) (.leaf 1129949)) (.node 1131224 (.leaf 1130039) (.node 1133879 (.leaf 1131224) (.leaf 1133879)))) (.node 1140209 (.node 1136594 (.leaf 1135919) (.node 1138304 (.leaf 1136594) (.leaf 1138304))) (.node 1140359 (.leaf 1140209) (.node 1144574 (.leaf 1140359) (.leaf 1144574))))) (.node 1167599 (.node 1160354 (.node 1156049 (.leaf 1148009) (.leaf 1156049)) (.node 1165333 (.leaf 1160354) (.node 1166374 (.leaf 1165333) (.leaf 1166374)))) (.node 1171124 (.node 1168889 (.leaf 1167599) (.node 1169540 (.leaf 1168889) (.leaf 1169540))) (.node 1171775 (.leaf 1171124) (.node 1174664 (.leaf 1171775) (.leaf 1174664)))))))))))

private def t4 : NTree :=
  (.node 563800 (.node 290770 (.node 169645 (.node 78200 (.node 59695 (.node 50680 (.node 47410 (.node 46810 (.node 44770 (.leaf 43835) (.leaf 44770)) (.node 46960 (.leaf 46810) (.leaf 46960))) (.node 50195 (.node 49030 (.leaf 47410) (.leaf 49030)) (.node 50590 (.leaf 50195) (.leaf 50590)))) (.node 52885 (.node 52355 (.node 51275 (.leaf 50680) (.leaf 51275)) (.node 52825 (.leaf 52355) (.leaf 52825))) (.node 54575 (.node 54550 (.leaf 52885) (.leaf 54550)) (.node 59140 (.leaf 54575) (.node 59515 (.leaf 59140) (.leaf 59515)))))) (.node 69260 (.node 65240 (.node 63050 (.node 59785 (.leaf 59695) (.leaf 59785)) (.node 64300 (.leaf 63050) (.leaf 64300))) (.node 65530 (.node 65335 (.leaf 65240) (.leaf 65335)) (.node 67400 (.leaf 65530) (.leaf 67400)))) (.node 72745 (.node 72205 (.node 69560 (.leaf 69260) (.leaf 69560)) (.node 72430 (.leaf 72205) (.leaf 72430))) (.node 76345 (.node 73340 (.leaf 72745) (.leaf 73340)) (.node 77860 (.leaf 76345) (.node 77995 (.leaf 77860) (.leaf 77995))))))) (.node 120400 (.node 90620 (.node 88180 (.node 79675 (.node 78460 (.leaf 78200) (.leaf 78460)) (.node 80330 (.leaf 79675) (.leaf 80330))) (.node 89860 (.node 89525 (.leaf 88180) (.leaf 89525)) (.node 89905 (.leaf 89860) (.leaf 89905)))) (.node 109385 (.node 105310 (.node 93535 (.leaf 90620) (.leaf 93535)) (.node 108125 (.leaf 105310) (.leaf 108125))) (.node 112070 (.node 110015 (.leaf 109385) (.leaf 110015)) (.node 112285 (.leaf 112070) (.node 117895 (.leaf 112285) (.leaf 117895)))))) (.node 145555 (.node 132775 (.node 128110 (.node 126440 (.leaf 120400) (.leaf 126440)) (.node 132655 (.leaf 128110) (.leaf 132655))) (.node 137800 (.node 134365 (.leaf 132775) (.leaf 134365)) (.node 138025 (.leaf 137800) (.node 138155 (.leaf 138025) (.leaf 138155))))) (.node 158645 (.node 146435 (.node 145570 (.leaf 145555) (.leaf 145570)) (.node 147505 (.leaf 146435) (.leaf 147505))) (.node 161155 (.node 159460 (.leaf 158645) (.leaf 159460)) (.node 161560 (.leaf 161155) (.node 167930 (.leaf 161560) (.leaf 167930)))))))) (.node 207310 (.node 188575 (.node 180400 (.node 175765 (.node 173545 (.node 169660 (.leaf 169645) (.leaf 169660)) (.node 174310 (.leaf 173545) (.leaf 174310))) (.node 177460 (.node 177400 (.leaf 175765) (.leaf 177400)) (.node 177760 (.leaf 177460) (.leaf 177760)))) (.node 185365 (.node 182065 (.node 180970 (.leaf 180400) (.leaf 180970)) (.node 185020 (.leaf 182065) (.leaf 185020))) (.node 187030 (.node 186880 (.leaf 185365) (.leaf 186880)) (.node 187135 (.leaf 187030) (.node 187495 (.leaf 187135) (.leaf 187495)))))) (.node 200950 (.node 195085 (.node 192085 (.node 190025 (.leaf 188575) (.leaf 190025)) (.node 193285 (.leaf 192085) (.leaf 193285))) (.node 196705 (.node 195775 (.leaf 195085) (.leaf 195775)) (.node 199670 (.leaf 196705) (.leaf 199670)))) (.node 203230 (.node 202285 (.node 201220 (.leaf 200950) (.leaf 201220)) (.node 202870 (.leaf 202285) (.leaf 202870))) (.node 206230 (.node 203575 (.leaf 203230) (.leaf 203575)) (.node 206845 (.leaf 206230) (.node 207160 (.leaf 206845) (.leaf 207160))))))) (.node 233450 (.node 226045 (.node 217565 (.node 215425 (.node 211630 (.leaf 207310) (.leaf 211630)) (.node 215905 (.leaf 215425) (.leaf 215905))) (.node 220270 (.node 219685 (.leaf 217565) (.leaf 219685)) (.node 222400 (.leaf 220270) (.leaf 222400)))) (.node 227905 (.node 226660 (.node 226435 (.leaf 226045) (.leaf 226435)) (.node 226945 (.leaf 226660) (.leaf 226945))) (.node 229315 (.node 228070 (.leaf 227905) (.leaf 228070)) (.node 229345 (.leaf 229315) (.node 233020 (.leaf 229345) (.leaf 233020)))))) (.node 262510 (.node 242210 (.node 236570 (.node 235180 (.leaf 233450) (.leaf 235180)) (.node 237400 (.leaf 236570) (.leaf 237400))) (.node 244510 (.node 242665 (.leaf 242210) (.leaf 242665)) (.node 250555 (.leaf 244510) (.node 257990 (.leaf 250555) (.leaf 257990))))) (.node 274475 (.node 270910 (.node 263560 (.leaf 262510) (.leaf 263560)) (.node 271220 (.leaf 270910) (.leaf 271220))) (.node 289120 (.node 288640 (.leaf 274475) (.leaf 288640)) (.node 289240 (.leaf 289120) (.node 290305 (.leaf 289240) (.leaf 290305))))))))) (.node 421945 (.node 344765 (.node 309445 (.node 297460 (.node 293000 (.node 292070 (.node 290845 (.leaf 290770) (.leaf 290845)) (.node 292450 (.leaf 292070) (.leaf 292450))) (.node 296885 (.node 293185 (.leaf 293000) (.leaf 293185)) (.node 297190 (.leaf 296885) (.leaf 297190)))) (.node 299995 (.node 299710 (.node 298480 (.leaf 297460) (.leaf 298480)) (.node 299800 (.leaf 299710) (.leaf 299800))) (.node 301555 (.node 300070 (.leaf 299995) (.leaf 300070)) (.node 302060 (.leaf 301555) (.node 308035 (.leaf 302060) (.leaf 308035)))))) (.node 328495 (.node 320845 (.node 311890 (.node 309520 (.leaf 309445) (.leaf 309520)) (.node 316600 (.leaf 311890) (.leaf 316600))) (.node 321655 (.node 320920 (.leaf 320845) (.leaf 320920)) (.node 321665 (.leaf 321655) (.leaf 321665)))) (.node 332005 (.node 330245 (.node 330070 (.leaf 328495) (.leaf 330070)) (.node 331150 (.leaf 330245) (.leaf 331150))) (.node 337400 (.node 334360 (.leaf 332005) (.leaf 334360)) (.node 339650 (.leaf 337400) (.node 340225 (.leaf 339650) (.leaf 340225))))))) (.node 398140 (.node 380075 (.node 364315 (.node 358495 (.node 356335 (.leaf 344765) (.leaf 356335)) (.node 361750 (.leaf 358495) (.leaf 361750))) (.node 372475 (.node 365930 (.leaf 364315) (.leaf 365930)) (.node 379300 (.leaf 372475) (.leaf 379300)))) (.node 390040 (.node 382000 (.node 380185 (.leaf 380075) (.leaf 380185)) (.node 383230 (.leaf 382000) (.leaf 383230))) (.node 390910 (.node 390580 (.leaf 390040) (.leaf 390580)) (.node 393425 (.leaf 390910) (.node 396065 (.leaf 393425) (.leaf 396065)))))) (.node 413635 (.node 405685 (.node 404455 (.node 398350 (.leaf 398140) (.leaf 398350)) (.node 405670 (.leaf 404455) (.leaf 405670))) (.node 406750 (.node 405730 (.leaf 405685) (.leaf 405730)) (.node 409990 (.leaf 406750) (.node 411325 (.leaf 409990) (.leaf 411325))))) (.node 418810 (.node 415435 (.node 414265 (.leaf 413635) (.leaf 414265)) (.node 416125 (.leaf 415435) (.leaf 416125))) (.node 419665 (.node 418990 (.leaf 418810) (.leaf 418990)) (.node 420235 (.leaf 419665) (.node 420385 (.leaf 420235) (.leaf 420385)))))))) (.node 497140 (.node 457115 (.node 438805 (.node 431855 (.node 425470 (.node 425440 (.leaf 421945) (.leaf 425440)) (.node 430930 (.leaf 425470) (.leaf 430930))) (.node 434770 (.node 431965 (.leaf 431855) (.leaf 431965)) (.node 438200 (.leaf 434770) (.leaf 438200)))) (.node 448135 (.node 447860 (.node 446950 (.leaf 438805) (.leaf 446950)) (.node 447925 (.leaf 447860) (.leaf 447925))) (.node 451765 (.node 451345 (.leaf 448135) (.leaf 451345)) (.node 454405 (.leaf 451765) (.node 455710 (.leaf 454405) (.leaf 455710)))))) (.node 472540 (.node 463285 (.node 461470 (.node 459595 (.leaf 457115) (.leaf 459595)) (.node 462790 (.leaf 461470) (.leaf 462790))) (.node 466855 (.node 465380 (.leaf 463285) (.leaf 465380)) (.node 471610 (.leaf 466855) (.leaf 471610)))) (.node 483370 (.node 478120 (.node 474965 (.leaf 472540) (.leaf 474965)) (.node 483095 (.leaf 478120) (.leaf 483095))) (.node 487540 (.node 484085 (.leaf 483370) (.leaf 484085)) (.node 491530 (.leaf 487540) (.node 496120 (.leaf 491530) (.leaf 496120))))))) (.node 534710 (.node 516835 (.node 501535 (.node 501145 (.node 498445 (.leaf 497140) (.leaf 498445)) (.node 501205 (.leaf 501145) (.leaf 501205))) (.node 508130 (.node 504925 (.leaf 501535) (.leaf 504925)) (.node 515660 (.leaf 508130) (.leaf 515660)))) (.node 527980 (.node 522845 (.node 522470 (.leaf 516835) (.leaf 522470)) (.node 525520 (.leaf 522845) (.leaf 525520))) (.node 533900 (.node 533885 (.leaf 527980) (.leaf 533885)) (.node 533920 (.leaf 533900) (.node 533935 (.leaf 533920) (.leaf 533935)))))) (.node 547870 (.node 537680 (.node 535885 (.node 535795 (.leaf 534710) (.leaf 535795)) (.node 536245 (.leaf 535885) (.leaf 536245))) (.node 541090 (.node 539140 (.leaf 537680) (.leaf 539140)) (.node 541900 (.leaf 541090) (.node 543490 (.leaf 541900) (.leaf 543490))))) (.node 555910 (.node 553325 (.node 548275 (.leaf 547870) (.leaf 548275)) (.node 554395 (.leaf 553325) (.leaf 554395))) (.node 561070 (.node 558545 (.leaf 555910) (.leaf 558545)) (.node 563375 (.leaf 561070) (.node 563540 (.leaf 563375) (.leaf 563540)))))))))) (.node 892555 (.node 724045 (.node 676285 (.node 647750 (.node 622735 (.node 619700 (.node 614785 (.node 614200 (.leaf 563800) (.leaf 614200)) (.node 615415 (.leaf 614785) (.leaf 615415))) (.node 621845 (.node 619880 (.leaf 619700) (.leaf 619880)) (.node 622340 (.leaf 621845) (.leaf 622340)))) (.node 636530 (.node 634510 (.node 623285 (.leaf 622735) (.leaf 623285)) (.node 635515 (.leaf 634510) (.leaf 635515))) (.node 638045 (.node 637345 (.leaf 636530) (.leaf 637345)) (.node 643075 (.leaf 638045) (.node 647705 (.leaf 643075) (.leaf 647705)))))) (.node 662245 (.node 659155 (.node 648610 (.node 647980 (.leaf 647750) (.leaf 647980)) (.node 651880 (.leaf 648610) (.leaf 651880))) (.node 661285 (.node 660895 (.leaf 659155) (.leaf 660895)) (.node 661345 (.leaf 661285) (.leaf 661345)))) (.node 665530 (.node 664285 (.node 664270 (.leaf 662245) (.leaf 664270)) (.node 664330 (.leaf 664285) (.leaf 664330))) (.node 670210 (.node 665545 (.leaf 665530) (.leaf 665545)) (.node 671050 (.leaf 670210) (.node 674065 (.leaf 671050) (.leaf 674065))))))) (.node 698980 (.node 683980 (.node 678635 (.node 678380 (.node 677035 (.leaf 676285) (.leaf 677035)) (.node 678385 (.leaf 678380) (.leaf 678385))) (.node 680585 (.node 679165 (.leaf 678635) (.leaf 679165)) (.node 683425 (.leaf 680585) (.leaf 683425)))) (.node 696625 (.node 686950 (.node 683995 (.leaf 683980) (.leaf 683995)) (.node 690970 (.leaf 686950) (.leaf 690970))) (.node 698695 (.node 697055 (.leaf 696625) (.leaf 697055)) (.node 698800 (.leaf 698695) (.node 698845 (.leaf 698800) (.leaf 698845)))))) (.node 709450 (.node 707245 (.node 705620 (.node 703045 (.leaf 698980) (.leaf 703045)) (.node 707020 (.leaf 705620) (.leaf 707020))) (.node 708700 (.node 707785 (.leaf 707245) (.leaf 707785)) (.node 708730 (.leaf 708700) (.node 709405 (.leaf 708730) (.leaf 709405))))) (.node 716980 (.node 714925 (.node 714475 (.leaf 709450) (.leaf 714475)) (.node 716020 (.leaf 714925) (.leaf 716020))) (.node 720575 (.node 720100 (.leaf 716980) (.leaf 720100)) (.node 721340 (.leaf 720575) (.node 723685 (.leaf 721340) (.leaf 723685)))))))) (.node 805675 (.node 779045 (.node 742975 (.node 733510 (.node 731725 (.node 724165 (.leaf 724045) (.leaf 724165)) (.node 731815 (.leaf 731725) (.leaf 731815))) (.node 739525 (.node 737300 (.leaf 733510) (.leaf 737300)) (.node 742570 (.leaf 739525) (.leaf 742570)))) (.node 759865 (.node 752725 (.node 748015 (.leaf 742975) (.leaf 748015)) (.node 757900 (.leaf 752725) (.leaf 757900))) (.node 762220 (.node 761945 (.leaf 759865) (.leaf 761945)) (.node 763370 (.leaf 762220) (.node 766750 (.leaf 763370) (.leaf 766750)))))) (.node 792715 (.node 781300 (.node 780340 (.node 779515 (.leaf 779045) (.leaf 779515)) (.node 780995 (.leaf 780340) (.leaf 780995))) (.node 786620 (.node 781435 (.leaf 781300) (.leaf 781435)) (.node 789640 (.leaf 786620) (.leaf 789640)))) (.node 799120 (.node 797260 (.node 792740 (.leaf 792715) (.leaf 792740)) (.node 797860 (.leaf 797260) (.leaf 797860))) (.node 800035 (.node 799240 (.leaf 799120) (.leaf 799240)) (.node 802850 (.leaf 800035) (.node 804700 (.leaf 802850) (.leaf 804700))))))) (.node 846520 (.node 822880 (.node 814300 (.node 808465 (.node 808030 (.leaf 805675) (.leaf 808030)) (.node 809075 (.leaf 808465) (.leaf 809075))) (.node 817525 (.node 814840 (.leaf 814300) (.leaf 814840)) (.node 819700 (.leaf 817525) (.leaf 819700)))) (.node 828955 (.node 827495 (.node 823165 (.leaf 822880) (.leaf 823165)) (.node 828545 (.leaf 827495) (.leaf 828545))) (.node 830345 (.node 829480 (.leaf 828955) (.leaf 829480)) (.node 839950 (.leaf 830345) (.node 842440 (.leaf 839950) (.leaf 842440)))))) (.node 870580 (.node 859280 (.node 851890 (.node 850150 (.leaf 846520) (.leaf 850150)) (.node 852965 (.leaf 851890) (.leaf 852965))) (.node 860720 (.node 859975 (.leaf 859280) (.leaf 859975)) (.node 865210 (.leaf 860720) (.node 869410 (.leaf 865210) (.leaf 869410))))) (.node 874885 (.node 871100 (.node 870725 (.leaf 870580) (.leaf 870725)) (.node 874570 (.leaf 871100) (.leaf 874570))) (.node 880030 (.node 877505 (.leaf 874885) (.leaf 877505)) (.node 881185 (.leaf 880030) (.node 887080 (.leaf 881185) (.leaf 887080))))))))) (.node 1024960 (.node 946585 (.node 922295 (.node 907780 (.node 902650 (.node 901765 (.node 900550 (.leaf 892555) (.leaf 900550)) (.node 902455 (.leaf 901765) (.leaf 902455))) (.node 905965 (.node 904945 (.leaf 902650) (.leaf 904945)) (.node 906490 (.leaf 905965) (.leaf 906490)))) (.node 914515 (.node 911110 (.node 909715 (.leaf 907780) (.leaf 909715)) (.node 913175 (.leaf 911110) (.leaf 913175))) (.node 918680 (.node 914710 (.leaf 914515) (.leaf 914710)) (.node 920615 (.leaf 918680) (.node 920860 (.leaf 920615) (.leaf 920860)))))) (.node 929150 (.node 924025 (.node 923255 (.node 922760 (.leaf 922295) (.leaf 922760)) (.node 923770 (.leaf 923255) (.leaf 923770))) (.node 926030 (.node 924130 (.leaf 924025) (.leaf 924130)) (.node 927895 (.leaf 926030) (.leaf 927895)))) (.node 937060 (.node 936925 (.node 935470 (.leaf 929150) (.leaf 935470)) (.node 937030 (.leaf 936925) (.leaf 937030))) (.node 942400 (.node 941485 (.leaf 937060) (.leaf 941485)) (.node 945385 (.leaf 942400) (.node 945805 (.leaf 945385) (.leaf 945805))))))) (.node 981115 (.node 965870 (.node 956365 (.node 951865 (.node 946885 (.leaf 946585) (.leaf 946885)) (.node 953315 (.leaf 951865) (.leaf 953315))) (.node 960040 (.node 959740 (.leaf 956365) (.leaf 959740)) (.node 964070 (.leaf 960040) (.leaf 964070)))) (.node 973555 (.node 969025 (.node 968350 (.leaf 965870) (.leaf 968350)) (.node 972505 (.leaf 969025) (.leaf 972505))) (.node 975890 (.node 975640 (.leaf 973555) (.leaf 975640)) (.node 976165 (.leaf 975890) (.node 980560 (.leaf 976165) (.leaf 980560)))))) (.node 996530 (.node 986230 (.node 984550 (.node 984460 (.leaf 981115) (.leaf 984460)) (.node 986000 (.leaf 984550) (.leaf 986000))) (.node 988840 (.node 986470 (.leaf 986230) (.leaf 986470)) (.node 990310 (.leaf 988840) (.node 993725 (.leaf 990310) (.leaf 993725))))) (.node 1015205 (.node 1008925 (.node 1005340 (.leaf 996530) (.leaf 1005340)) (.node 1009420 (.leaf 1008925) (.leaf 1009420))) (.node 1018490 (.node 1017715 (.leaf 1015205) (.leaf 1017715)) (.node 1022320 (.leaf 1018490) (.node 1022470 (.leaf 1022320) (.leaf 1022470)))))))) (.node 1112620 (.node 1064725 (.node 1046170 (.node 1033540 (.node 1028965 (.node 1028815 (.leaf 1024960) (.leaf 1028815)) (.node 1033120 (.leaf 1028965) (.leaf 1033120))) (.node 1035805 (.node 1034125 (.leaf 1033540) (.leaf 1034125)) (.node 1042015 (.leaf 1035805) (.leaf 1042015)))) (.node 1056070 (.node 1049710 (.node 1047725 (.leaf 1046170) (.leaf 1047725)) (.node 1052330 (.leaf 1049710) (.leaf 1052330))) (.node 1058020 (.node 1057690 (.leaf 1056070) (.leaf 1057690)) (.node 1064395 (.leaf 1058020) (.node 1064515 (.leaf 1064395) (.leaf 1064515)))))) (.node 1082875 (.node 1072810 (.node 1069445 (.node 1068755 (.leaf 1064725) (.leaf 1068755)) (.node 1072030 (.leaf 1069445) (.leaf 1072030))) (.node 1078220 (.node 1074110 (.leaf 1072810) (.leaf 1074110)) (.node 1078315 (.leaf 1078220) (.leaf 1078315)))) (.node 1096285 (.node 1087225 (.node 1086295 (.leaf 1082875) (.leaf 1086295)) (.node 1096000 (.leaf 1087225) (.leaf 1096000))) (.node 1109585 (.node 1104220 (.leaf 1096285) (.leaf 1104220)) (.node 1111025 (.leaf 1109585) (.node 1111685 (.leaf 1111025) (.leaf 1111685))))))) (.node 1138825 (.node 1137610 (.node 1127350 (.node 1115695 (.node 1113230 (.leaf 1112620) (.leaf 1113230)) (.node 1116055 (.leaf 1115695) (.leaf 1116055))) (.node 1135480 (.node 1134295 (.leaf 1127350) (.leaf 1134295)) (.node 1137055 (.leaf 1135480) (.leaf 1137055)))) (.node 1138690 (.node 1138465 (.node 1138120 (.leaf 1137610) (.leaf 1138120)) (.node 1138555 (.leaf 1138465) (.leaf 1138555))) (.node 1138720 (.node 1138705 (.leaf 1138690) (.leaf 1138705)) (.node 1138735 (.leaf 1138720) (.node 1138765 (.leaf 1138735) (.leaf 1138765)))))) (.node 1165390 (.node 1154695 (.node 1151680 (.node 1144030 (.leaf 1138825) (.leaf 1144030)) (.node 1152845 (.leaf 1151680) (.leaf 1152845))) (.node 1155595 (.node 1155245 (.leaf 1154695) (.leaf 1155245)) (.node 1155610 (.leaf 1155595) (.node 1160030 (.leaf 1155610) (.leaf 1160030))))) (.node 1172075 (.node 1168775 (.node 1168330 (.leaf 1165390) (.leaf 1168330)) (.node 1168820 (.leaf 1168775) (.leaf 1168820))) (.node 1173725 (.node 1172965 (.leaf 1172075) (.leaf 1172965)) (.node 1179295 (.leaf 1173725) (.node 1181890 (.leaf 1179295) (.leaf 1181890)))))))))))

private def t5 : NTree :=
  (.node 482864 (.node 228089 (.node 118409 (.node 78674 (.node 68579 (.node 59159 (.node 48869 (.node 48149 (.leaf 44984) (.leaf 48149)) (.node 53954 (.leaf 48869) (.node 56519 (.leaf 53954) (.leaf 56519)))) (.node 66914 (.node 60029 (.leaf 59159) (.node 65264 (.leaf 60029) (.leaf 65264))) (.node 67379 (.leaf 66914) (.node 67694 (.leaf 67379) (.leaf 67694))))) (.node 73199 (.node 71639 (.node 69254 (.leaf 68579) (.leaf 69254)) (.node 72179 (.leaf 71639) (.node 72224 (.leaf 72179) (.leaf 72224)))) (.node 76649 (.node 74939 (.leaf 73199) (.node 75524 (.leaf 74939) (.leaf 75524))) (.node 76859 (.leaf 76649) (.node 77219 (.leaf 76859) (.leaf 77219)))))) (.node 98504 (.node 88439 (.node 81344 (.node 79949 (.leaf 78674) (.leaf 79949)) (.node 84104 (.leaf 81344) (.node 86279 (.leaf 84104) (.leaf 86279)))) (.node 93584 (.node 92624 (.leaf 88439) (.node 92654 (.leaf 92624) (.leaf 92654))) (.node 94634 (.leaf 93584) (.node 96719 (.leaf 94634) (.leaf 96719))))) (.node 109769 (.node 100799 (.node 99854 (.leaf 98504) (.node 99884 (.leaf 99854) (.leaf 99884))) (.node 104684 (.leaf 100799) (.node 109589 (.leaf 104684) (.leaf 109589)))) (.node 116444 (.node 109799 (.leaf 109769) (.node 113459 (.leaf 109799) (.leaf 113459))) (.node 116684 (.leaf 116444) (.node 116819 (.leaf 116684) (.leaf 116819))))))) (.node 159089 (.node 148544 (.node 137159 (.node 130724 (.node 118919 (.leaf 118409) (.leaf 118919)) (.node 135374 (.leaf 130724) (.node 137069 (.leaf 135374) (.leaf 137069)))) (.node 140654 (.node 138659 (.leaf 137159) (.node 139199 (.leaf 138659) (.leaf 139199))) (.node 145589 (.leaf 140654) (.node 148274 (.leaf 145589) (.leaf 148274))))) (.node 154139 (.node 152594 (.node 150044 (.leaf 148544) (.node 150809 (.leaf 150044) (.leaf 150809))) (.node 153194 (.leaf 152594) (.node 153719 (.leaf 153194) (.leaf 153719)))) (.node 154754 (.node 154439 (.leaf 154139) (.node 154634 (.leaf 154439) (.leaf 154634))) (.node 156809 (.leaf 154754) (.node 157349 (.leaf 156809) (.leaf 157349)))))) (.node 199049 (.node 191504 (.node 180509 (.node 165419 (.leaf 159089) (.leaf 165419)) (.node 187169 (.leaf 180509) (.node 191474 (.leaf 187169) (.leaf 191474)))) (.node 194939 (.node 192284 (.leaf 191504) (.node 194009 (.leaf 192284) (.leaf 194009))) (.node 195689 (.leaf 194939) (.node 196874 (.leaf 195689) (.leaf 196874))))) (.node 211109 (.node 201914 (.node 199844 (.leaf 199049) (.node 200924 (.leaf 199844) (.leaf 200924))) (.node 206849 (.leaf 201914) (.node 207224 (.leaf 206849) (.leaf 207224)))) (.node 221849 (.node 215459 (.leaf 211109) (.node 219779 (.leaf 215459) (.leaf 219779))) (.node 221909 (.leaf 221849) (.node 226079 (.leaf 221909) (.leaf 226079)))))))) (.node 319154 (.node 274199 (.node 240689 (.node 236504 (.node 235034 (.node 228314 (.leaf 228089) (.leaf 228314)) (.node 235679 (.leaf 235034) (.node 235784 (.leaf 235679) (.leaf 235784)))) (.node 239984 (.node 237764 (.leaf 236504) (.node 238964 (.leaf 237764) (.leaf 238964))) (.node 240524 (.leaf 239984) (.node 240629 (.leaf 240524) (.leaf 240629))))) (.node 257594 (.node 248774 (.node 242249 (.leaf 240689) (.node 242354 (.leaf 242249) (.leaf 242354))) (.node 252374 (.leaf 248774) (.node 252944 (.leaf 252374) (.leaf 252944)))) (.node 270209 (.node 260429 (.leaf 257594) (.node 268739 (.leaf 260429) (.leaf 268739))) (.node 272279 (.leaf 270209) (.node 273044 (.leaf 272279) (.leaf 273044)))))) (.node 303764 (.node 287639 (.node 279344 (.node 277169 (.leaf 274199) (.leaf 277169)) (.node 280214 (.leaf 279344) (.node 281489 (.leaf 280214) (.leaf 281489)))) (.node 298694 (.node 287924 (.leaf 287639) (.node 291344 (.leaf 287924) (.leaf 291344))) (.node 300254 (.leaf 298694) (.node 302369 (.leaf 300254) (.leaf 302369))))) (.node 314354 (.node 311579 (.node 307334 (.leaf 303764) (.node 308699 (.leaf 307334) (.leaf 308699))) (.node 311654 (.leaf 311579) (.node 313814 (.leaf 311654) (.leaf 313814)))) (.node 316844 (.node 314894 (.leaf 314354) (.node 315929 (.leaf 314894) (.leaf 315929))) (.node 317714 (.leaf 316844) (.node 318239 (.leaf 317714) (.leaf 318239))))))) (.node 405974 (.node 354584 (.node 333044 (.node 322229 (.node 320489 (.leaf 319154) (.leaf 320489)) (.node 330074 (.leaf 322229) (.node 332459 (.leaf 330074) (.leaf 332459)))) (.node 348674 (.node 343859 (.leaf 333044) (.node 345149 (.leaf 343859) (.leaf 345149))) (.node 350354 (.leaf 348674) (.node 352679 (.leaf 350354) (.leaf 352679))))) (.node 385154 (.node 371039 (.node 362834 (.leaf 354584) (.node 364844 (.leaf 362834) (.leaf 364844))) (.node 371084 (.leaf 371039) (.node 376649 (.leaf 371084) (.leaf 376649)))) (.node 393914 (.node 385259 (.leaf 385154) (.node 390164 (.leaf 385259) (.leaf 390164))) (.node 401999 (.leaf 393914) (.node 403919 (.leaf 401999) (.leaf 403919)))))) (.node 455264 (.node 438074 (.node 420629 (.node 419684 (.leaf 405974) (.leaf 419684)) (.node 424694 (.leaf 420629) (.node 424709 (.leaf 424694) (.leaf 424709)))) (.node 454469 (.node 444269 (.leaf 438074) (.node 454274 (.leaf 444269) (.leaf 454274))) (.node 454964 (.leaf 454469) (.node 455204 (.leaf 454964) (.leaf 455204))))) (.node 473819 (.node 458774 (.node 456599 (.leaf 455264) (.node 458489 (.leaf 456599) (.leaf 458489))) (.node 461429 (.leaf 458774) (.node 465284 (.leaf 461429) (.leaf 465284)))) (.node 480134 (.node 475319 (.leaf 473819) (.node 475529 (.leaf 475319) (.leaf 475529))) (.node 480239 (.leaf 480134) (.node 482459 (.leaf 480239) (.leaf 482459))))))))) (.node 811229 (.node 643289 (.node 556484 (.node 506609 (.node 486719 (.node 483569 (.node 483524 (.leaf 482864) (.leaf 483524)) (.node 484664 (.leaf 483569) (.node 484709 (.leaf 484664) (.leaf 484709)))) (.node 502184 (.node 496769 (.leaf 486719) (.node 501629 (.leaf 496769) (.leaf 501629))) (.node 502454 (.leaf 502184) (.node 506084 (.leaf 502454) (.leaf 506084))))) (.node 540794 (.node 528224 (.node 517169 (.leaf 506609) (.node 519539 (.leaf 517169) (.leaf 519539))) (.node 538304 (.leaf 528224) (.node 540419 (.leaf 538304) (.leaf 540419)))) (.node 546644 (.node 544364 (.leaf 540794) (.node 544724 (.leaf 544364) (.leaf 544724))) (.node 548234 (.leaf 546644) (.node 548399 (.leaf 548234) (.leaf 548399)))))) (.node 618749 (.node 565124 (.node 560699 (.node 558254 (.leaf 556484) (.leaf 558254)) (.node 563834 (.leaf 560699) (.node 563924 (.leaf 563834) (.leaf 563924)))) (.node 616814 (.node 614789 (.leaf 565124) (.node 616799 (.leaf 614789) (.leaf 616799))) (.node 617399 (.leaf 616814) (.node 618344 (.leaf 617399) (.leaf 618344))))) (.node 634004 (.node 628874 (.node 625454 (.leaf 618749) (.node 625469 (.leaf 625454) (.leaf 625469))) (.node 629774 (.leaf 628874) (.node 629954 (.leaf 629774) (.leaf 629954)))) (.node 639734 (.node 638474 (.leaf 634004) (.node 638624 (.leaf 638474) (.leaf 638624))) (.node 640454 (.leaf 639734) (.node 641264 (.leaf 640454) (.leaf 641264))))))) (.node 707669 (.node 674729 (.node 665204 (.node 648014 (.node 646604 (.leaf 643289) (.leaf 646604)) (.node 648284 (.leaf 648014) (.node 662999 (.leaf 648284) (.leaf 662999)))) (.node 666629 (.node 665234 (.leaf 665204) (.node 665249 (.leaf 665234) (.leaf 665249))) (.node 668414 (.leaf 666629) (.node 670949 (.leaf 668414) (.leaf 670949))))) (.node 699629 (.node 690389 (.node 686879 (.leaf 674729) (.node 687344 (.leaf 686879) (.leaf 687344))) (.node 695969 (.leaf 690389) (.node 696674 (.leaf 695969) (.leaf 696674)))) (.node 703784 (.node 701069 (.leaf 699629) (.node 703019 (.leaf 701069) (.leaf 703019))) (.node 705674 (.leaf 703784) (.node 706019 (.leaf 705674) (.leaf 706019)))))) (.node 756839 (.node 731054 (.node 711314 (.node 709154 (.leaf 707669) (.leaf 709154)) (.node 720974 (.leaf 711314) (.node 730619 (.leaf 720974) (.leaf 730619)))) (.node 740684 (.node 731999 (.leaf 731054) (.node 736019 (.leaf 731999) (.leaf 736019))) (.node 745664 (.leaf 740684) (.node 746789 (.leaf 745664) (.leaf 746789))))) (.node 766994 (.node 762449 (.node 757094 (.leaf 756839) (.node 761804 (.leaf 757094) (.leaf 761804))) (.node 763124 (.leaf 762449) (.node 766214 (.leaf 763124) (.leaf 766214)))) (.node 782924 (.node 780329 (.leaf 766994) (.node 782834 (.leaf 780329) (.leaf 782834))) (.node 806309 (.leaf 782924) (.node 809984 (.leaf 806309) (.leaf 809984)))))))) (.node 1021349 (.node 927239 (.node 850634 (.node 819269 (.node 814259 (.node 811274 (.leaf 811229) (.leaf 811274)) (.node 817799 (.leaf 814259) (.node 818189 (.leaf 817799) (.leaf 818189)))) (.node 829994 (.node 819644 (.leaf 819269) (.node 823589 (.leaf 819644) (.leaf 823589))) (.node 844169 (.leaf 829994) (.node 847079 (.leaf 844169) (.leaf 847079))))) (.node 888254 (.node 868979 (.node 853904 (.leaf 850634) (.node 854324 (.leaf 853904) (.leaf 854324))) (.node 878294 (.leaf 868979) (.node 884324 (.leaf 878294) (.leaf 884324)))) (.node 903704 (.node 890144 (.leaf 888254) (.node 902864 (.leaf 890144) (.leaf 902864))) (.node 906629 (.leaf 903704) (.node 926339 (.leaf 906629) (.leaf 926339)))))) (.node 953594 (.node 949469 (.node 934304 (.node 933464 (.leaf 927239) (.leaf 933464)) (.node 935624 (.leaf 934304) (.node 939839 (.leaf 935624) (.leaf 939839)))) (.node 951059 (.node 950489 (.leaf 949469) (.node 950639 (.leaf 950489) (.leaf 950639))) (.node 952994 (.leaf 951059) (.node 953309 (.leaf 952994) (.leaf 953309))))) (.node 982364 (.node 969284 (.node 960269 (.leaf 953594) (.node 968039 (.leaf 960269) (.leaf 968039))) (.node 969359 (.leaf 969284) (.node 969494 (.leaf 969359) (.leaf 969494)))) (.node 1013414 (.node 985139 (.leaf 982364) (.node 1005944 (.leaf 985139) (.leaf 1005944))) (.node 1015109 (.leaf 1013414) (.node 1016954 (.leaf 1015109) (.leaf 1016954))))))) (.node 1118819 (.node 1061984 (.node 1041224 (.node 1027709 (.node 1022534 (.leaf 1021349) (.leaf 1022534)) (.node 1036649 (.leaf 1027709) (.node 1037219 (.leaf 1036649) (.leaf 1037219)))) (.node 1053089 (.node 1044179 (.leaf 1041224) (.node 1047974 (.leaf 1044179) (.leaf 1047974))) (.node 1053494 (.leaf 1053089) (.node 1058759 (.leaf 1053494) (.leaf 1058759))))) (.node 1094534 (.node 1078844 (.node 1065689 (.leaf 1061984) (.node 1077509 (.leaf 1065689) (.leaf 1077509))) (.node 1092989 (.leaf 1078844) (.node 1093919 (.leaf 1092989) (.leaf 1093919)))) (.node 1103909 (.node 1094864 (.leaf 1094534) (.node 1096499 (.leaf 1094864) (.leaf 1096499))) (.node 1115114 (.leaf 1103909) (.node 1117529 (.leaf 1115114) (.leaf 1117529)))))) (.node 1162949 (.node 1130369 (.node 1127834 (.node 1123709 (.leaf 1118819) (.leaf 1123709)) (.node 1129619 (.leaf 1127834) (.node 1129649 (.leaf 1129619) (.leaf 1129649)))) (.node 1137224 (.node 1132394 (.leaf 1130369) (.node 1137059 (.leaf 1132394) (.leaf 1137059))) (.node 1146314 (.leaf 1137224) (.node 1152074 (.leaf 1146314) (.leaf 1152074))))) (.node 1181759 (.node 1180124 (.node 1165319 (.leaf 1162949) (.node 1180064 (.leaf 1165319) (.leaf 1180064))) (.node 1180379 (.leaf 1180124) (.node 1181009 (.leaf 1180379) (.leaf 1181009)))) (.node 1181849 (.node 1181789 (.leaf 1181759) (.node 1181804 (.leaf 1181789) (.leaf 1181804))) (.node 1181864 (.leaf 1181849) (.node 1181879 (.leaf 1181864) (.leaf 1181879))))))))))

private def t6 : NTree :=
  (.node 656245 (.node 399610 (.node 217840 (.node 158285 (.node 104270 (.node 76910 (.leaf 56080) (.leaf 76910)) (.node 147500 (.leaf 104270) (.leaf 147500))) (.node 206440 (.node 170740 (.leaf 158285) (.leaf 170740)) (.node 207875 (.leaf 206440) (.leaf 207875)))) (.node 336500 (.node 328385 (.node 293570 (.leaf 217840) (.leaf 293570)) (.node 333730 (.leaf 328385) (.leaf 333730))) (.node 381665 (.node 356330 (.leaf 336500) (.leaf 356330)) (.node 389600 (.leaf 381665) (.node 396125 (.leaf 389600) (.leaf 396125)))))) (.node 456710 (.node 405145 (.node 400550 (.node 399935 (.leaf 399610) (.leaf 399935)) (.node 403820 (.leaf 400550) (.leaf 403820))) (.node 453575 (.node 430300 (.leaf 405145) (.leaf 430300)) (.node 454235 (.leaf 453575) (.leaf 454235)))) (.node 542510 (.node 497965 (.node 471305 (.leaf 456710) (.leaf 471305)) (.node 498460 (.leaf 497965) (.leaf 498460))) (.node 561115 (.node 559445 (.leaf 542510) (.leaf 559445)) (.node 569630 (.leaf 561115) (.node 623930 (.leaf 569630) (.leaf 623930))))))) (.node 873805 (.node 801755 (.node 732670 (.node 705425 (.node 659740 (.leaf 656245) (.leaf 659740)) (.node 716210 (.leaf 705425) (.leaf 716210))) (.node 774170 (.node 748585 (.leaf 732670) (.leaf 748585)) (.node 777775 (.leaf 774170) (.leaf 777775)))) (.node 847705 (.node 827620 (.node 820705 (.leaf 801755) (.leaf 820705)) (.node 841310 (.leaf 827620) (.leaf 841310))) (.node 868105 (.node 865870 (.leaf 847705) (.leaf 865870)) (.node 868430 (.leaf 868105) (.node 872740 (.leaf 868430) (.leaf 872740)))))) (.node 1015760 (.node 932240 (.node 890170 (.node 883975 (.leaf 873805) (.leaf 883975)) (.node 931720 (.leaf 890170) (.leaf 931720))) (.node 984815 (.node 961340 (.leaf 932240) (.leaf 961340)) (.node 1003025 (.leaf 984815) (.leaf 1003025)))) (.node 1105535 (.node 1078870 (.node 1053835 (.leaf 1015760) (.leaf 1053835)) (.node 1097300 (.leaf 1078870) (.leaf 1097300))) (.node 1127990 (.node 1108135 (.leaf 1105535) (.leaf 1108135)) (.node 1178405 (.leaf 1127990) (.node 1178860 (.leaf 1178405) (.leaf 1178860))))))))

private def t8 : NTree :=
  (.node 675944 (.node 348119 (.node 226124 (.node 128939 (.node 98474 (.node 72104 (.node 59954 (.node 55769 (.node 51869 (.leaf 50744) (.leaf 51869)) (.node 56369 (.leaf 55769) (.node 59879 (.leaf 56369) (.leaf 59879)))) (.node 67784 (.node 67049 (.leaf 59954) (.node 67124 (.leaf 67049) (.leaf 67124))) (.node 70204 (.leaf 67784) (.node 71774 (.leaf 70204) (.leaf 71774))))) (.node 81329 (.node 73814 (.node 72629 (.leaf 72104) (.node 73319 (.leaf 72629) (.leaf 73319))) (.node 74294 (.leaf 73814) (.node 76034 (.leaf 74294) (.leaf 76034)))) (.node 88439 (.node 85694 (.leaf 81329) (.node 88334 (.leaf 85694) (.leaf 88334))) (.node 91274 (.leaf 88439) (.node 96854 (.leaf 91274) (.leaf 96854)))))) (.node 115049 (.node 107894 (.node 99959 (.node 99464 (.leaf 98474) (.node 99569 (.leaf 99464) (.leaf 99569))) (.node 106739 (.leaf 99959) (.node 106874 (.leaf 106739) (.leaf 106874)))) (.node 111899 (.node 110339 (.leaf 107894) (.node 111854 (.leaf 110339) (.leaf 111854))) (.node 111989 (.leaf 111899) (.node 114509 (.leaf 111989) (.leaf 114509))))) (.node 119864 (.node 118204 (.node 115154 (.leaf 115049) (.node 117974 (.leaf 115154) (.leaf 117974))) (.node 118664 (.leaf 118204) (.node 118954 (.leaf 118664) (.leaf 118954)))) (.node 125384 (.node 119924 (.leaf 119864) (.node 125294 (.leaf 119924) (.leaf 125294))) (.node 126389 (.leaf 125384) (.node 126424 (.leaf 126389) (.leaf 126424))))))) (.node 178349 (.node 149939 (.node 145424 (.node 136394 (.node 135569 (.leaf 128939) (.node 136319 (.leaf 135569) (.leaf 136319))) (.node 136409 (.leaf 136394) (.node 137549 (.leaf 136409) (.leaf 137549)))) (.node 148529 (.node 145694 (.leaf 145424) (.node 146804 (.leaf 145694) (.leaf 146804))) (.node 148754 (.leaf 148529) (.node 148949 (.leaf 148754) (.leaf 148949))))) (.node 162659 (.node 154214 (.node 151018 (.leaf 149939) (.node 152294 (.leaf 151018) (.leaf 152294))) (.node 160514 (.leaf 154214) (.node 160829 (.leaf 160514) (.leaf 160829)))) (.node 172139 (.node 169768 (.leaf 162659) (.node 170444 (.leaf 169768) (.leaf 170444))) (.node 173084 (.leaf 172139) (.node 175439 (.leaf 173084) (.leaf 175439)))))) (.node 200054 (.node 185939 (.node 181499 (.node 178859 (.leaf 178349) (.node 180779 (.leaf 178859) (.leaf 180779))) (.node 185090 (.leaf 181499) (.node 185429 (.leaf 185090) (.leaf 185429)))) (.node 196109 (.node 190814 (.leaf 185939) (.node 191399 (.leaf 190814) (.leaf 191399))) (.node 196619 (.leaf 196109) (.node 196979 (.leaf 196619) (.leaf 196979))))) (.node 219734 (.node 207614 (.node 201209 (.leaf 200054) (.node 207179 (.leaf 201209) (.leaf 207179))) (.node 212309 (.leaf 207614) (.node 217934 (.leaf 212309) (.leaf 217934)))) (.node 222824 (.node 219779 (.leaf 219734) (.node 221264 (.leaf 219779) (.leaf 221264))) (.node 225854 (.leaf 222824) (.node 226109 (.leaf 225854) (.leaf 226109)))))))) (.node 277064 (.node 247874 (.node 236675 (.node 231929 (.node 230264 (.node 229724 (.leaf 226124) (.node 230098 (.leaf 229724) (.leaf 230098))) (.node 230309 (.leaf 230264) (.node 231164 (.leaf 230309) (.leaf 231164)))) (.node 234014 (.node 232633 (.leaf 231929) (.node 233669 (.leaf 232633) (.leaf 233669))) (.node 235949 (.leaf 234014) (.node 236609 (.leaf 235949) (.leaf 236609))))) (.node 240674 (.node 239639 (.node 237704 (.leaf 236675) (.node 239435 (.leaf 237704) (.leaf 239435))) (.node 239849 (.leaf 239639) (.node 239894 (.leaf 239849) (.leaf 239894)))) (.node 243569 (.node 241969 (.leaf 240674) (.node 242204 (.leaf 241969) (.leaf 242204))) (.node 246869 (.leaf 243569) (.node 247079 (.leaf 246869) (.leaf 247079)))))) (.node 263669 (.node 258704 (.node 255629 (.node 250904 (.leaf 247874) (.node 252419 (.leaf 250904) (.leaf 252419))) (.node 257069 (.leaf 255629) (.node 257774 (.leaf 257069) (.leaf 257774)))) (.node 260759 (.node 259739 (.leaf 258704) (.node 259934 (.leaf 259739) (.leaf 259934))) (.node 261359 (.leaf 260759) (.node 262904 (.leaf 261359) (.leaf 262904))))) (.node 273059 (.node 270884 (.node 266414 (.leaf 263669) (.node 270734 (.leaf 266414) (.leaf 270734))) (.node 271454 (.leaf 270884) (.node 272894 (.leaf 271454) (.leaf 272894)))) (.node 274919 (.node 273314 (.leaf 273059) (.node 273358 (.leaf 273314) (.leaf 273358))) (.node 275834 (.leaf 274919) (.node 276989 (.leaf 275834) (.leaf 276989))))))) (.node 299879 (.node 287834 (.node 282629 (.node 281414 (.node 280334 (.leaf 277064) (.node 280529 (.leaf 280334) (.leaf 280529))) (.node 281609 (.leaf 281414) (.node 281969 (.leaf 281609) (.leaf 281969)))) (.node 283904 (.node 283379 (.leaf 282629) (.node 283634 (.leaf 283379) (.leaf 283634))) (.node 284720 (.leaf 283904) (.node 284924 (.leaf 284720) (.leaf 284924))))) (.node 293534 (.node 290429 (.node 288704 (.leaf 287834) (.node 288794 (.leaf 288704) (.leaf 288794))) (.node 291014 (.leaf 290429) (.node 291389 (.leaf 291014) (.leaf 291389)))) (.node 294149 (.node 293654 (.leaf 293534) (.node 293669 (.leaf 293654) (.leaf 293669))) (.node 298394 (.leaf 294149) (.node 299369 (.leaf 298394) (.leaf 299369)))))) (.node 322274 (.node 313559 (.node 304589 (.node 300044 (.leaf 299879) (.node 300944 (.leaf 300044) (.leaf 300944))) (.node 312209 (.leaf 304589) (.node 313544 (.leaf 312209) (.leaf 313544)))) (.node 321029 (.node 313574 (.leaf 313559) (.node 314039 (.leaf 313574) (.leaf 314039))) (.node 321035 (.leaf 321029) (.node 321470 (.leaf 321035) (.leaf 321470))))) (.node 339404 (.node 329174 (.node 325319 (.leaf 322274) (.node 328769 (.leaf 325319) (.leaf 328769))) (.node 333854 (.leaf 329174) (.node 339200 (.leaf 333854) (.leaf 339200)))) (.node 341759 (.node 341624 (.leaf 339404) (.node 341639 (.leaf 341624) (.leaf 341639))) (.node 343484 (.leaf 341759) (.node 345179 (.leaf 343484) (.leaf 345179))))))))) (.node 511229 (.node 423374 (.node 370709 (.node 357779 (.node 354524 (.node 349934 (.node 348479 (.leaf 348119) (.node 348764 (.leaf 348479) (.leaf 348764))) (.node 352394 (.leaf 349934) (.node 352994 (.leaf 352394) (.leaf 352994)))) (.node 356444 (.node 355199 (.leaf 354524) (.node 355364 (.leaf 355199) (.leaf 355364))) (.node 356548 (.leaf 356444) (.node 357005 (.leaf 356548) (.leaf 357005))))) (.node 362084 (.node 358844 (.node 358199 (.leaf 357779) (.node 358499 (.leaf 358199) (.leaf 358499))) (.node 359654 (.leaf 358844) (.node 361004 (.leaf 359654) (.leaf 361004)))) (.node 365549 (.node 362699 (.leaf 362084) (.node 365309 (.leaf 362699) (.leaf 365309))) (.node 366275 (.leaf 365549) (.node 366449 (.leaf 366275) (.leaf 366449)))))) (.node 393239 (.node 383789 (.node 381794 (.node 373004 (.leaf 370709) (.node 374579 (.leaf 373004) (.leaf 374579))) (.node 382489 (.leaf 381794) (.node 382664 (.leaf 382489) (.leaf 382664)))) (.node 385198 (.node 384194 (.leaf 383789) (.node 384944 (.leaf 384194) (.leaf 384944))) (.node 391799 (.leaf 385198) (.node 392390 (.leaf 391799) (.leaf 392390))))) (.node 402419 (.node 399599 (.node 393959 (.leaf 393239) (.node 397154 (.leaf 393959) (.leaf 397154))) (.node 400348 (.leaf 399599) (.node 400814 (.leaf 400348) (.leaf 400814)))) (.node 413159 (.node 403754 (.leaf 402419) (.node 404459 (.leaf 403754) (.leaf 404459))) (.node 415394 (.leaf 413159) (.node 420794 (.leaf 415394) (.leaf 420794))))))) (.node 471899 (.node 444734 (.node 432554 (.node 426794 (.node 423749 (.leaf 423374) (.node 425279 (.leaf 423749) (.leaf 425279))) (.node 429545 (.leaf 426794) (.node 429929 (.leaf 429545) (.leaf 429929)))) (.node 439559 (.node 437009 (.leaf 432554) (.node 439033 (.leaf 437009) (.leaf 439033))) (.node 443159 (.leaf 439559) (.node 443684 (.leaf 443159) (.leaf 443684))))) (.node 463649 (.node 455114 (.node 447710 (.leaf 444734) (.node 454529 (.leaf 447710) (.leaf 454529))) (.node 456149 (.leaf 455114) (.node 462764 (.leaf 456149) (.leaf 462764)))) (.node 466004 (.node 465374 (.leaf 463649) (.node 465779 (.leaf 465374) (.leaf 465779))) (.node 467504 (.leaf 466004) (.node 470339 (.leaf 467504) (.leaf 470339)))))) (.node 487304 (.node 477073 (.node 476473 (.node 472109 (.leaf 471899) (.node 475364 (.leaf 472109) (.leaf 475364))) (.node 476549 (.leaf 476473) (.node 476624 (.leaf 476549) (.leaf 476624)))) (.node 484409 (.node 482459 (.leaf 477073) (.node 483494 (.leaf 482459) (.leaf 483494))) (.node 485429 (.leaf 484409) (.node 486569 (.leaf 485429) (.leaf 486569))))) (.node 501839 (.node 491969 (.node 487439 (.leaf 487304) (.node 488435 (.leaf 487439) (.leaf 488435))) (.node 496964 (.leaf 491969) (.node 498539 (.leaf 496964) (.leaf 498539)))) (.node 506579 (.node 502634 (.leaf 501839) (.node 506444 (.leaf 502634) (.leaf 506444))) (.node 510824 (.leaf 506579) (.node 511004 (.leaf 510824) (.leaf 511004)))))))) (.node 567154 (.node 542564 (.node 527279 (.node 522524 (.node 518699 (.node 514064 (.leaf 511229) (.node 514994 (.leaf 514064) (.leaf 514994))) (.node 518729 (.leaf 518699) (.node 520349 (.leaf 518729) (.leaf 520349)))) (.node 525149 (.node 524609 (.leaf 522524) (.node 524684 (.leaf 524609) (.leaf 524684))) (.node 526154 (.leaf 525149) (.node 526229 (.leaf 526154) (.leaf 526229))))) (.node 536774 (.node 533234 (.node 529799 (.leaf 527279) (.node 532409 (.leaf 529799) (.leaf 532409))) (.node 534974 (.leaf 533234) (.node 536669 (.leaf 534974) (.leaf 536669)))) (.node 540439 (.node 536804 (.leaf 536774) (.node 537224 (.leaf 536804) (.leaf 537224))) (.node 540809 (.leaf 540439) (.node 540854 (.leaf 540809) (.leaf 540854)))))) (.node 554894 (.node 547934 (.node 543914 (.node 543074 (.leaf 542564) (.node 543614 (.leaf 543074) (.leaf 543614))) (.node 545594 (.leaf 543914) (.node 547829 (.leaf 545594) (.leaf 547829)))) (.node 551669 (.node 548264 (.leaf 547934) (.node 548939 (.leaf 548264) (.leaf 548939))) (.node 552149 (.leaf 551669) (.node 554324 (.leaf 552149) (.leaf 554324))))) (.node 562934 (.node 558614 (.node 556124 (.leaf 554894) (.node 558164 (.leaf 556124) (.leaf 558164))) (.node 562439 (.leaf 558614) (.node 562544 (.leaf 562439) (.leaf 562544)))) (.node 566084 (.node 563474 (.leaf 562934) (.node 565364 (.leaf 563474) (.leaf 565364))) (.node 566729 (.leaf 566084) (.node 566923 (.leaf 566729) (.leaf 566923))))))) (.node 639659 (.node 623534 (.node 569849 (.node 569069 (.node 568094 (.leaf 567154) (.node 568784 (.leaf 568094) (.leaf 568784))) (.node 569414 (.leaf 569069) (.node 569609 (.leaf 569414) (.leaf 569609)))) (.node 614789 (.node 569954 (.leaf 569849) (.node 614654 (.leaf 569954) (.leaf 614654))) (.node 618734 (.leaf 614789) (.node 622784 (.leaf 618734) (.leaf 622784))))) (.node 628094 (.node 624584 (.node 623719 (.leaf 623534) (.node 623924 (.leaf 623719) (.leaf 623924))) (.node 627824 (.leaf 624584) (.node 628064 (.leaf 627824) (.leaf 628064)))) (.node 629459 (.node 629399 (.leaf 628094) (.node 629429 (.leaf 629399) (.leaf 629429))) (.node 630389 (.leaf 629459) (.node 638744 (.leaf 630389) (.leaf 638744)))))) (.node 658289 (.node 643739 (.node 641008 (.node 639854 (.leaf 639659) (.node 640679 (.leaf 639854) (.leaf 640679))) (.node 641009 (.leaf 641008) (.node 642059 (.leaf 641009) (.leaf 642059)))) (.node 649934 (.node 644789 (.leaf 643739) (.node 646859 (.leaf 644789) (.leaf 646859))) (.node 650639 (.leaf 649934) (.node 654719 (.leaf 650639) (.leaf 654719))))) (.node 667469 (.node 659999 (.node 658844 (.leaf 658289) (.node 659924 (.leaf 658844) (.leaf 659924))) (.node 660659 (.leaf 659999) (.node 666269 (.leaf 660659) (.leaf 666269)))) (.node 669524 (.node 668879 (.leaf 667469) (.node 669059 (.leaf 668879) (.leaf 669059))) (.node 669964 (.leaf 669524) (.node 671174 (.leaf 669964) (.leaf 671174)))))))))) (.node 970199 (.node 804734 (.node 741449 (.node 710219 (.node 695474 (.node 680549 (.node 677489 (.node 676049 (.leaf 675944) (.leaf 676049)) (.node 678599 (.leaf 677489) (.node 680264 (.leaf 678599) (.leaf 680264)))) (.node 683834 (.node 680624 (.leaf 680549) (.node 682589 (.leaf 680624) (.leaf 682589))) (.node 685034 (.leaf 683834) (.node 686354 (.leaf 685034) (.leaf 686354))))) (.node 700454 (.node 698384 (.node 696779 (.leaf 695474) (.node 697529 (.leaf 696779) (.leaf 697529))) (.node 699104 (.leaf 698384) (.node 699794 (.leaf 699104) (.leaf 699794)))) (.node 706154 (.node 701249 (.leaf 700454) (.node 705944 (.leaf 701249) (.leaf 705944))) (.node 706934 (.leaf 706154) (.node 708629 (.leaf 706934) (.leaf 708629)))))) (.node 726314 (.node 719144 (.node 711194 (.node 710399 (.leaf 710219) (.node 710729 (.leaf 710399) (.leaf 710729))) (.node 715199 (.leaf 711194) (.node 716399 (.leaf 715199) (.leaf 716399)))) (.node 721709 (.node 719834 (.leaf 719144) (.node 721244 (.leaf 719834) (.leaf 721244))) (.node 724154 (.leaf 721709) (.node 725234 (.leaf 724154) (.leaf 725234))))) (.node 733409 (.node 731114 (.node 727709 (.leaf 726314) (.node 730534 (.leaf 727709) (.leaf 730534))) (.node 732764 (.leaf 731114) (.node 732899 (.leaf 732764) (.leaf 732899)))) (.node 740234 (.node 735989 (.leaf 733409) (.node 737414 (.leaf 735989) (.leaf 737414))) (.node 740279 (.leaf 740234) (.node 740309 (.leaf 740279) (.leaf 740309))))))) (.node 769169 (.node 760649 (.node 748919 (.node 746759 (.node 742424 (.leaf 741449) (.node 744275 (.leaf 742424) (.leaf 744275))) (.node 747014 (.leaf 746759) (.node 748169 (.leaf 747014) (.leaf 748169)))) (.node 751100 (.node 750314 (.leaf 748919) (.node 751004 (.leaf 750314) (.leaf 751004))) (.node 757439 (.leaf 751100) (.node 758654 (.leaf 757439) (.leaf 758654))))) (.node 764114 (.node 762464 (.node 761444 (.leaf 760649) (.node 762059 (.leaf 761444) (.leaf 762059))) (.node 763874 (.leaf 762464) (.node 763934 (.leaf 763874) (.leaf 763934)))) (.node 765989 (.node 764174 (.leaf 764114) (.node 764384 (.leaf 764174) (.leaf 764384))) (.node 766289 (.leaf 765989) (.node 768164 (.leaf 766289) (.leaf 768164)))))) (.node 786643 (.node 772529 (.node 770294 (.node 769754 (.leaf 769169) (.node 769964 (.leaf 769754) (.leaf 769964))) (.node 771959 (.leaf 770294) (.node 771989 (.leaf 771959) (.leaf 771989)))) (.node 778184 (.node 772649 (.leaf 772529) (.node 774089 (.leaf 772649) (.leaf 774089))) (.node 782174 (.leaf 778184) (.node 785345 (.leaf 782174) (.leaf 785345))))) (.node 792854 (.node 787954 (.node 786764 (.leaf 786643) (.node 787919 (.leaf 786764) (.leaf 787919))) (.node 788789 (.leaf 787954) (.node 790079 (.leaf 788789) (.leaf 790079)))) (.node 801794 (.node 796454 (.leaf 792854) (.node 801344 (.leaf 796454) (.leaf 801344))) (.node 802514 (.leaf 801794) (.node 804344 (.leaf 802514) (.leaf 804344)))))))) (.node 901814 (.node 839144 (.node 827519 (.node 812539 (.node 809084 (.node 804839 (.leaf 804734) (.node 808394 (.leaf 804839) (.leaf 808394))) (.node 809654 (.leaf 809084) (.node 811454 (.leaf 809654) (.leaf 811454)))) (.node 821489 (.node 812789 (.leaf 812539) (.node 818969 (.leaf 812789) (.leaf 818969))) (.node 822269 (.leaf 821489) (.node 824474 (.leaf 822269) (.leaf 824474))))) (.node 832574 (.node 830759 (.node 829919 (.leaf 827519) (.node 829934 (.leaf 829919) (.leaf 829934))) (.node 830804 (.leaf 830759) (.node 830864 (.leaf 830804) (.leaf 830864)))) (.node 833684 (.node 832889 (.leaf 832574) (.node 833024 (.leaf 832889) (.leaf 833024))) (.node 834209 (.leaf 833684) (.node 837269 (.leaf 834209) (.leaf 837269)))))) (.node 855305 (.node 850049 (.node 846449 (.node 842264 (.leaf 839144) (.node 843569 (.leaf 842264) (.leaf 843569))) (.node 846479 (.leaf 846449) (.node 847964 (.leaf 846479) (.leaf 847964)))) (.node 852179 (.node 851114 (.leaf 850049) (.node 852134 (.leaf 851114) (.leaf 852134))) (.node 853439 (.leaf 852179) (.node 854534 (.leaf 853439) (.leaf 854534))))) (.node 886739 (.node 859814 (.node 855614 (.leaf 855305) (.node 855764 (.leaf 855614) (.leaf 855764))) (.node 860069 (.leaf 859814) (.node 862004 (.leaf 860069) (.leaf 862004)))) (.node 900449 (.node 892040 (.leaf 886739) (.node 893624 (.leaf 892040) (.leaf 893624))) (.node 900569 (.leaf 900449) (.node 900899 (.leaf 900569) (.leaf 900899))))))) (.node 927389 (.node 910349 (.node 907649 (.node 904304 (.node 903913 (.leaf 901814) (.node 903944 (.leaf 903913) (.leaf 903944))) (.node 905009 (.leaf 904304) (.node 907304 (.leaf 905009) (.leaf 907304)))) (.node 909314 (.node 908323 (.leaf 907649) (.node 908594 (.leaf 908323) (.leaf 908594))) (.node 909689 (.leaf 909314) (.node 909809 (.leaf 909689) (.leaf 909809))))) (.node 919019 (.node 914713 (.node 913004 (.leaf 910349) (.node 913664 (.leaf 913004) (.leaf 913664))) (.node 918869 (.leaf 914713) (.node 919018 (.leaf 918869) (.leaf 919018)))) (.node 925379 (.node 923009 (.leaf 919019) (.node 925049 (.leaf 923009) (.leaf 925049))) (.node 925408 (.leaf 925379) (.node 925423 (.leaf 925408) (.leaf 925423)))))) (.node 941294 (.node 933359 (.node 930164 (.node 927523 (.leaf 927389) (.node 929638 (.leaf 927523) (.leaf 929638))) (.node 932159 (.leaf 930164) (.node 932864 (.leaf 932159) (.leaf 932864)))) (.node 936118 (.node 933779 (.leaf 933359) (.node 933824 (.leaf 933779) (.leaf 933824))) (.node 937304 (.leaf 936118) (.node 939694 (.leaf 937304) (.leaf 939694))))) (.node 955394 (.node 949814 (.node 945644 (.leaf 941294) (.node 946529 (.leaf 945644) (.leaf 946529))) (.node 950444 (.leaf 949814) (.node 950729 (.leaf 950444) (.leaf 950729)))) (.node 964949 (.node 955409 (.leaf 955394) (.node 963299 (.leaf 955409) (.leaf 963299))) (.node 966208 (.leaf 964949) (.node 969299 (.leaf 966208) (.leaf 969299))))))))) (.node 1071905 (.node 1016504 (.node 996134 (.node 981704 (.node 973813 (.node 971999 (.node 971669 (.leaf 970199) (.node 971879 (.leaf 971669) (.leaf 971879))) (.node 973004 (.leaf 971999) (.node 973139 (.leaf 973004) (.leaf 973139)))) (.node 976919 (.node 974459 (.leaf 973813) (.node 975929 (.leaf 974459) (.leaf 975929))) (.node 977189 (.leaf 976919) (.node 977984 (.leaf 977189) (.leaf 977984))))) (.node 986249 (.node 984329 (.node 982034 (.leaf 981704) (.node 982790 (.leaf 982034) (.leaf 982790))) (.node 984794 (.leaf 984329) (.node 985919 (.leaf 984794) (.leaf 985919)))) (.node 991199 (.node 990059 (.leaf 986249) (.node 990524 (.leaf 990059) (.leaf 990524))) (.node 995504 (.leaf 991199) (.node 995564 (.leaf 995504) (.leaf 995564)))))) (.node 1006979 (.node 1003469 (.node 1001354 (.node 996479 (.leaf 996134) (.node 1001279 (.leaf 996479) (.leaf 1001279))) (.node 1001609 (.leaf 1001354) (.node 1003184 (.leaf 1001609) (.leaf 1003184)))) (.node 1006213 (.node 1004759 (.leaf 1003469) (.node 1004834 (.leaf 1004759) (.leaf 1004834))) (.node 1006319 (.leaf 1006213) (.node 1006933 (.leaf 1006319) (.leaf 1006933))))) (.node 1010054 (.node 1008044 (.node 1007459 (.leaf 1006979) (.node 1007789 (.leaf 1007459) (.leaf 1007789))) (.node 1009499 (.leaf 1008044) (.node 1009559 (.leaf 1009499) (.leaf 1009559)))) (.node 1014179 (.node 1012079 (.leaf 1010054) (.node 1013099 (.leaf 1012079) (.leaf 1013099))) (.node 1014899 (.leaf 1014179) (.node 1016384 (.leaf 1014899) (.leaf 1016384))))))) (.node 1040699 (.node 1024769 (.node 1021469 (.node 1018295 (.node 1017599 (.leaf 1016504) (.node 1018214 (.leaf 1017599) (.leaf 1018214))) (.node 1018454 (.leaf 1018295) (.node 1018829 (.leaf 1018454) (.leaf 1018829)))) (.node 1023545 (.node 1021649 (.leaf 1021469) (.node 1021919 (.leaf 1021649) (.leaf 1021919))) (.node 1023794 (.leaf 1023545) (.node 1024154 (.leaf 1023794) (.leaf 1024154))))) (.node 1032104 (.node 1027319 (.node 1026839 (.leaf 1024769) (.node 1026989 (.leaf 1026839) (.leaf 1026989))) (.node 1030999 (.leaf 1027319) (.node 1031939 (.leaf 1030999) (.leaf 1031939)))) (.node 1035569 (.node 1032299 (.leaf 1032104) (.node 1034684 (.leaf 1032299) (.leaf 1034684))) (.node 1037399 (.leaf 1035569) (.node 1037459 (.leaf 1037399) (.leaf 1037459)))))) (.node 1055954 (.node 1049384 (.node 1045049 (.node 1042004 (.leaf 1040699) (.node 1044599 (.leaf 1042004) (.leaf 1044599))) (.node 1047658 (.leaf 1045049) (.node 1048334 (.leaf 1047658) (.leaf 1048334)))) (.node 1051624 (.node 1050299 (.leaf 1049384) (.node 1051379 (.leaf 1050299) (.leaf 1051379))) (.node 1054559 (.leaf 1051624) (.node 1054769 (.leaf 1054559) (.leaf 1054769))))) (.node 1064444 (.node 1059599 (.node 1056224 (.leaf 1055954) (.node 1058195 (.leaf 1056224) (.leaf 1058195))) (.node 1063529 (.leaf 1059599) (.node 1063694 (.leaf 1063529) (.leaf 1063694)))) (.node 1067570 (.node 1065500 (.leaf 1064444) (.node 1065830 (.leaf 1065500) (.leaf 1065830))) (.node 1069454 (.leaf 1067570) (.node 1069469 (.leaf 1069454) (.leaf 1069469)))))))) (.node 1117349 (.node 1094819 (.node 1078679 (.node 1074464 (.node 1072904 (.node 1072079 (.leaf 1071905) (.node 1072304 (.leaf 1072079) (.leaf 1072304))) (.node 1074149 (.leaf 1072904) (.node 1074299 (.leaf 1074149) (.leaf 1074299)))) (.node 1076609 (.node 1074509 (.leaf 1074464) (.node 1076285 (.leaf 1074509) (.leaf 1076285))) (.node 1077749 (.leaf 1076609) (.node 1078529 (.leaf 1077749) (.leaf 1078529))))) (.node 1091504 (.node 1087979 (.node 1082039 (.leaf 1078679) (.node 1082600 (.leaf 1082039) (.leaf 1082600))) (.node 1088114 (.leaf 1087979) (.node 1089418 (.leaf 1088114) (.leaf 1089418)))) (.node 1092209 (.node 1091624 (.leaf 1091504) (.node 1091669 (.leaf 1091624) (.leaf 1091669))) (.node 1092254 (.leaf 1092209) (.node 1093370 (.leaf 1092254) (.leaf 1093370)))))) (.node 1100174 (.node 1097954 (.node 1095644 (.node 1095374 (.leaf 1094819) (.node 1095560 (.leaf 1095374) (.leaf 1095560))) (.node 1095719 (.leaf 1095644) (.node 1096424 (.leaf 1095719) (.leaf 1096424)))) (.node 1099775 (.node 1098674 (.leaf 1097954) (.node 1099745 (.leaf 1098674) (.leaf 1099745))) (.node 1099814 (.leaf 1099775) (.node 1100054 (.leaf 1099814) (.leaf 1100054))))) (.node 1110500 (.node 1106609 (.node 1100279 (.leaf 1100174) (.node 1105649 (.leaf 1100279) (.leaf 1105649))) (.node 1107719 (.leaf 1106609) (.node 1109789 (.leaf 1107719) (.leaf 1109789)))) (.node 1114559 (.node 1113014 (.leaf 1110500) (.node 1113554 (.leaf 1113014) (.leaf 1113554))) (.node 1116614 (.leaf 1114559) (.node 1116674 (.leaf 1116614) (.leaf 1116674))))))) (.node 1140284 (.node 1130129 (.node 1126949 (.node 1124519 (.node 1118150 (.leaf 1117349) (.node 1118474 (.leaf 1118150) (.leaf 1118474))) (.node 1124609 (.leaf 1124519) (.node 1126049 (.leaf 1124609) (.leaf 1126049)))) (.node 1128014 (.node 1127024 (.leaf 1126949) (.node 1127399 (.leaf 1127024) (.leaf 1127399))) (.node 1128749 (.leaf 1128014) (.node 1129214 (.leaf 1128749) (.leaf 1129214))))) (.node 1138634 (.node 1132169 (.node 1130173 (.leaf 1130129) (.node 1130894 (.leaf 1130173) (.leaf 1130894))) (.node 1135604 (.leaf 1132169) (.node 1137284 (.leaf 1135604) (.leaf 1137284)))) (.node 1139384 (.node 1138724 (.leaf 1138634) (.node 1138769 (.leaf 1138724) (.leaf 1138769))) (.node 1139699 (.leaf 1139384) (.node 1139879 (.leaf 1139699) (.leaf 1139879)))))) (.node 1156394 (.node 1144574 (.node 1143659 (.node 1140974 (.leaf 1140284) (.node 1141004 (.leaf 1140974) (.leaf 1141004))) (.node 1143734 (.leaf 1143659) (.node 1144229 (.leaf 1143734) (.leaf 1144229)))) (.node 1148489 (.node 1148009 (.leaf 1144574) (.node 1148474 (.leaf 1148009) (.leaf 1148474))) (.node 1149464 (.leaf 1148489) (.node 1154444 (.leaf 1149464) (.leaf 1154444))))) (.node 1168304 (.node 1158119 (.node 1157024 (.leaf 1156394) (.node 1157954 (.leaf 1157024) (.leaf 1157954))) (.node 1160204 (.leaf 1158119) (.node 1168169 (.leaf 1160204) (.leaf 1168169)))) (.node 1173959 (.node 1169878 (.leaf 1168304) (.node 1169894 (.leaf 1169878) (.leaf 1169894))) (.node 1174004 (.leaf 1173959) (.node 1175099 (.leaf 1174004) (.leaf 1175099)))))))))))

private def t10 : NTree :=
  (.node 639439 (.node 314924 (.node 137084 (.node 119294 (.node 84599 (.leaf 67469) (.leaf 84599)) (.node 121933 (.leaf 119294) (.leaf 121933))) (.node 212099 (.node 171239 (.leaf 137084) (.leaf 171239)) (.node 238589 (.leaf 212099) (.node 313499 (.leaf 238589) (.leaf 313499))))) (.node 465119 (.node 348044 (.node 338249 (.leaf 314924) (.leaf 338249)) (.node 383234 (.leaf 348044) (.node 385969 (.leaf 383234) (.leaf 385969)))) (.node 506459 (.node 479324 (.leaf 465119) (.leaf 479324)) (.node 629144 (.leaf 506459) (.node 629849 (.leaf 629144) (.leaf 629849)))))) (.node 970994 (.node 787025 (.node 739694 (.node 656189 (.leaf 639439) (.leaf 656189)) (.node 763814 (.leaf 739694) (.leaf 763814))) (.node 852959 (.node 836915 (.leaf 787025) (.leaf 836915)) (.node 944024 (.leaf 852959) (.node 960794 (.leaf 944024) (.leaf 960794))))) (.node 1070150 (.node 997049 (.node 977668 (.leaf 970994) (.leaf 977668)) (.node 1035169 (.leaf 997049) (.node 1055984 (.leaf 1035169) (.leaf 1055984)))) (.node 1100074 (.node 1089389 (.leaf 1070150) (.leaf 1089389)) (.node 1108580 (.leaf 1100074) (.node 1114109 (.leaf 1108580) (.leaf 1114109)))))))

private def t11 : NTree :=
  (.node 678620 (.node 433835 (.node 340910 (.leaf 258701) (.leaf 340910)) (.node 506951 (.leaf 433835) (.leaf 506951))) (.node 722756 (.node 719135 (.leaf 678620) (.leaf 719135)) (.node 844415 (.leaf 722756) (.node 869996 (.leaf 844415) (.leaf 869996)))))

private def t12 : NTree :=
  (.node 458960 (.node 329425 (.node 134615 (.node 107495 (.node 57005 (.leaf 44095) (.node 106510 (.leaf 57005) (.leaf 106510))) (.node 107840 (.leaf 107495) (.node 125665 (.leaf 107840) (.leaf 125665)))) (.node 247975 (.node 145640 (.leaf 134615) (.node 227075 (.leaf 145640) (.leaf 227075))) (.node 324365 (.node 322435 (.leaf 247975) (.leaf 322435)) (.node 329410 (.leaf 324365) (.leaf 329410))))) (.node 390215 (.node 377315 (.node 356425 (.leaf 329425) (.node 372965 (.leaf 356425) (.leaf 372965))) (.node 383675 (.node 381635 (.leaf 377315) (.leaf 381635)) (.node 390140 (.leaf 383675) (.leaf 390140)))) (.node 407255 (.node 394490 (.leaf 390215) (.node 398750 (.leaf 394490) (.leaf 398750))) (.node 432550 (.node 430835 (.leaf 407255) (.leaf 430835)) (.node 438500 (.leaf 432550) (.leaf 438500)))))) (.node 872125 (.node 705455 (.node 533170 (.node 483040 (.leaf 458960) (.node 492385 (.leaf 483040) (.leaf 492385))) (.node 640985 (.leaf 533170) (.node 695405 (.leaf 640985) (.leaf 695405)))) (.node 797705 (.node 737005 (.leaf 705455) (.node 771695 (.leaf 737005) (.leaf 771695))) (.node 861355 (.node 859240 (.leaf 797705) (.leaf 859240)) (.node 867880 (.leaf 861355) (.leaf 867880))))) (.node 922540 (.node 891460 (.node 878530 (.leaf 872125) (.node 882790 (.leaf 878530) (.leaf 882790))) (.node 900040 (.node 893590 (.leaf 891460) (.leaf 893590)) (.node 912860 (.leaf 900040) (.leaf 912860)))) (.node 1022530 (.node 943000 (.leaf 922540) (.node 960680 (.leaf 943000) (.leaf 960680))) (.node 1098650 (.node 1083020 (.leaf 1022530) (.leaf 1083020)) (.node 1126370 (.leaf 1098650) (.leaf 1126370)))))))

private def t14 : NTree :=
  (.node 512560 (.node 457070 (.node 377825 (.leaf 213205) (.leaf 377825)) (.node 457765 (.leaf 457070) (.leaf 457765))) (.node 798215 (.node 777910 (.leaf 512560) (.leaf 777910)) (.node 814145 (.leaf 798215) (.node 1001680 (.leaf 814145) (.leaf 1001680)))))

private def t15 : NTree :=
  (.node 1075349 (.node 945149 (.leaf 533744) (.leaf 945149)) (.node 1108244 (.leaf 1075349) (.leaf 1108244)))

private def t16 : NTree :=
  (.node 624749 (.node 300719 (.node 162089 (.node 109394 (.node 73154 (.node 56369 (.node 49064 (.node 47429 (.node 44384 (.node 43499 (.leaf 43349) (.leaf 43499)) (.node 45044 (.leaf 44384) (.leaf 45044))) (.node 48554 (.node 47684 (.leaf 47429) (.leaf 47684)) (.node 48614 (.leaf 48554) (.leaf 48614)))) (.node 53405 (.node 49334 (.node 49199 (.leaf 49064) (.leaf 49199)) (.node 50084 (.leaf 49334) (.leaf 50084))) (.node 54944 (.node 54239 (.leaf 53405) (.leaf 54239)) (.node 55739 (.leaf 54944) (.node 55978 (.leaf 55739) (.leaf 55978)))))) (.node 65645 (.node 63194 (.node 58469 (.node 57869 (.leaf 56369) (.leaf 57869)) (.node 59444 (.leaf 58469) (.leaf 59444))) (.node 63464 (.node 63434 (.leaf 63194) (.leaf 63434)) (.node 64069 (.leaf 63464) (.leaf 64069)))) (.node 69584 (.node 68894 (.node 67019 (.leaf 65645) (.leaf 67019)) (.node 69134 (.leaf 68894) (.leaf 69134))) (.node 70079 (.node 69869 (.leaf 69584) (.leaf 69869)) (.node 72418 (.leaf 70079) (.node 73124 (.leaf 72418) (.leaf 73124))))))) (.node 88169 (.node 78149 (.node 76469 (.node 74204 (.node 73805 (.leaf 73154) (.leaf 73805)) (.node 74249 (.leaf 74204) (.leaf 74249))) (.node 77159 (.node 76709 (.leaf 76469) (.leaf 76709)) (.node 77174 (.leaf 77159) (.leaf 77174)))) (.node 79934 (.node 79844 (.node 79364 (.leaf 78149) (.leaf 79364)) (.node 79889 (.leaf 79844) (.leaf 79889))) (.node 81089 (.node 80564 (.leaf 79934) (.leaf 80564)) (.node 84104 (.leaf 81089) (.node 86294 (.leaf 84104) (.leaf 86294)))))) (.node 98249 (.node 96509 (.node 94574 (.node 89789 (.leaf 88169) (.leaf 89789)) (.node 96419 (.leaf 94574) (.leaf 96419))) (.node 96884 (.node 96524 (.leaf 96509) (.leaf 96524)) (.node 97349 (.leaf 96884) (.node 97949 (.leaf 97349) (.leaf 97949))))) (.node 104909 (.node 99629 (.node 98534 (.leaf 98249) (.leaf 98534)) (.node 104219 (.leaf 99629) (.leaf 104219))) (.node 108674 (.node 108524 (.leaf 104909) (.leaf 108524)) (.node 109144 (.leaf 108674) (.node 109259 (.leaf 109144) (.leaf 109259)))))))) (.node 136349 (.node 122084 (.node 115363 (.node 112169 (.node 110009 (.node 109709 (.leaf 109394) (.leaf 109709)) (.node 111479 (.leaf 110009) (.leaf 111479))) (.node 113234 (.node 113024 (.leaf 112169) (.leaf 113024)) (.node 115109 (.leaf 113234) (.leaf 115109)))) (.node 116309 (.node 115589 (.node 115544 (.leaf 115363) (.leaf 115544)) (.node 116234 (.leaf 115589) (.leaf 116234))) (.node 119939 (.node 117644 (.leaf 116309) (.leaf 117644)) (.node 120314 (.leaf 119939) (.node 120449 (.leaf 120314) (.leaf 120449)))))) (.node 128939 (.node 126134 (.node 125699 (.node 125309 (.leaf 122084) (.leaf 125309)) (.node 125714 (.leaf 125699) (.leaf 125714))) (.node 127034 (.node 126809 (.leaf 126134) (.leaf 126809)) (.node 127340 (.leaf 127034) (.node 128534 (.leaf 127340) (.leaf 128534))))) (.node 129899 (.node 129524 (.node 129050 (.leaf 128939) (.leaf 129050)) (.node 129599 (.leaf 129524) (.leaf 129599))) (.node 130844 (.node 130205 (.leaf 129899) (.leaf 130205)) (.node 133844 (.leaf 130844) (.node 135350 (.leaf 133844) (.leaf 135350))))))) (.node 148619 (.node 139424 (.node 138269 (.node 137984 (.node 137924 (.leaf 136349) (.leaf 137924)) (.node 138029 (.leaf 137984) (.leaf 138029))) (.node 139049 (.node 138883 (.leaf 138269) (.leaf 138883)) (.node 139319 (.leaf 139049) (.leaf 139319)))) (.node 140414 (.node 139904 (.node 139694 (.leaf 139424) (.leaf 139694)) (.node 140159 (.leaf 139904) (.leaf 140159))) (.node 145640 (.node 141314 (.leaf 140414) (.leaf 141314)) (.node 148364 (.leaf 145640) (.node 148559 (.leaf 148364) (.leaf 148559)))))) (.node 155129 (.node 151379 (.node 150374 (.node 150344 (.leaf 148619) (.leaf 150344)) (.node 150644 (.leaf 150374) (.leaf 150644))) (.node 154319 (.node 152234 (.leaf 151379) (.leaf 152234)) (.node 154349 (.leaf 154319) (.node 154964 (.leaf 154349) (.leaf 154964))))) (.node 158444 (.node 156494 (.node 155639 (.leaf 155129) (.leaf 155639)) (.node 156914 (.leaf 156494) (.leaf 156914))) (.node 160004 (.node 158729 (.leaf 158444) (.leaf 158729)) (.node 161294 (.leaf 160004) (.node 161834 (.leaf 161294) (.leaf 161834))))))))) (.node 233804 (.node 196094 (.node 179578 (.node 172424 (.node 170084 (.node 166079 (.node 162920 (.leaf 162089) (.leaf 162920)) (.node 169829 (.leaf 166079) (.leaf 169829))) (.node 170744 (.node 170429 (.leaf 170084) (.leaf 170429)) (.node 171374 (.leaf 170744) (.leaf 171374)))) (.node 175664 (.node 174659 (.node 174014 (.leaf 172424) (.leaf 174014)) (.node 175424 (.leaf 174659) (.leaf 175424))) (.node 177809 (.node 175724 (.leaf 175664) (.leaf 175724)) (.node 178004 (.leaf 177809) (.node 179294 (.leaf 178004) (.leaf 179294)))))) (.node 188489 (.node 182099 (.node 179954 (.node 179714 (.leaf 179578) (.leaf 179714)) (.node 180584 (.leaf 179954) (.leaf 180584))) (.node 184859 (.node 182219 (.leaf 182099) (.leaf 182219)) (.node 187139 (.leaf 184859) (.leaf 187139)))) (.node 194744 (.node 190679 (.node 188645 (.leaf 188489) (.leaf 188645)) (.node 194414 (.leaf 190679) (.leaf 194414))) (.node 195508 (.node 194969 (.leaf 194744) (.leaf 194969)) (.node 195584 (.leaf 195508) (.node 195599 (.leaf 195584) (.leaf 195599))))))) (.node 212929 (.node 202619 (.node 199964 (.node 197960 (.node 196499 (.leaf 196094) (.leaf 196499)) (.node 199183 (.leaf 197960) (.leaf 199183))) (.node 201388 (.node 200849 (.leaf 199964) (.leaf 200849)) (.node 202214 (.leaf 201388) (.leaf 202214)))) (.node 209819 (.node 203354 (.node 203054 (.leaf 202619) (.leaf 203054)) (.node 208439 (.leaf 203354) (.leaf 208439))) (.node 210494 (.node 209938 (.leaf 209819) (.leaf 209938)) (.node 211109 (.leaf 210494) (.node 211783 (.leaf 211109) (.leaf 211783)))))) (.node 222164 (.node 218684 (.node 217049 (.node 215489 (.leaf 212929) (.leaf 215489)) (.node 217349 (.leaf 217049) (.leaf 217349))) (.node 219404 (.node 218789 (.leaf 218684) (.leaf 218789)) (.node 220499 (.leaf 219404) (.node 221564 (.leaf 220499) (.leaf 221564))))) (.node 231254 (.node 226183 (.node 226018 (.leaf 222164) (.leaf 226018)) (.node 230219 (.leaf 226183) (.leaf 230219))) (.node 232214 (.node 231545 (.leaf 231254) (.leaf 231545)) (.node 232514 (.leaf 232214) (.node 233774 (.leaf 232514) (.leaf 233774)))))))) (.node 261133 (.node 248684 (.node 239879 (.node 236834 (.node 235289 (.node 234779 (.leaf 233804) (.leaf 234779)) (.node 236480 (.leaf 235289) (.leaf 236480))) (.node 237989 (.node 237599 (.leaf 236834) (.leaf 237599)) (.node 238394 (.leaf 237989) (.leaf 238394)))) (.node 243044 (.node 241978 (.node 241424 (.leaf 239879) (.leaf 241424)) (.node 242939 (.leaf 241978) (.leaf 242939))) (.node 247258 (.node 244169 (.leaf 243044) (.leaf 244169)) (.node 248639 (.leaf 247258) (.node 248654 (.leaf 248639) (.leaf 248654)))))) (.node 254323 (.node 252373 (.node 250184 (.node 249268 (.leaf 248684) (.leaf 249268)) (.node 251294 (.leaf 250184) (.leaf 251294))) (.node 252974 (.node 252539 (.leaf 252373) (.leaf 252539)) (.node 253019 (.leaf 252974) (.node 253649 (.leaf 253019) (.leaf 253649))))) (.node 258314 (.node 257809 (.node 256559 (.leaf 254323) (.leaf 256559)) (.node 257999 (.leaf 257809) (.leaf 257999))) (.node 259529 (.node 258709 (.leaf 258314) (.leaf 258709)) (.node 259865 (.leaf 259529) (.node 260779 (.leaf 259865) (.leaf 260779))))))) (.node 280874 (.node 272054 (.node 268004 (.node 263639 (.node 261944 (.leaf 261133) (.leaf 261944)) (.node 266189 (.leaf 263639) (.leaf 266189))) (.node 270584 (.node 268889 (.leaf 268004) (.leaf 268889)) (.node 271649 (.leaf 270584) (.leaf 271649)))) (.node 276359 (.node 274544 (.node 272714 (.leaf 272054) (.leaf 272714)) (.node 274949 (.leaf 274544) (.leaf 274949))) (.node 277979 (.node 276599 (.leaf 276359) (.leaf 276599)) (.node 278189 (.leaf 277979) (.node 280574 (.leaf 278189) (.leaf 280574)))))) (.node 289394 (.node 282404 (.node 282184 (.node 281489 (.leaf 280874) (.leaf 281489)) (.node 282314 (.leaf 282184) (.leaf 282314))) (.node 284129 (.node 283409 (.leaf 282404) (.leaf 283409)) (.node 288314 (.leaf 284129) (.node 289244 (.leaf 288314) (.leaf 289244))))) (.node 297824 (.node 292184 (.node 292154 (.leaf 289394) (.leaf 292154)) (.node 293684 (.leaf 292184) (.leaf 293684))) (.node 299384 (.node 299039 (.leaf 297824) (.leaf 299039)) (.node 299429 (.leaf 299384) (.node 300494 (.leaf 299429) (.leaf 300494)))))))))) (.node 450719 (.node 372029 (.node 332129 (.node 317054 (.node 304469 (.node 302444 (.node 301949 (.node 300944 (.leaf 300719) (.leaf 300944)) (.node 302264 (.leaf 301949) (.leaf 302264))) (.node 303059 (.node 302999 (.leaf 302444) (.leaf 302999)) (.node 303434 (.leaf 303059) (.leaf 303434)))) (.node 310754 (.node 308804 (.node 306929 (.leaf 304469) (.leaf 306929)) (.node 308864 (.leaf 308804) (.leaf 308864))) (.node 313154 (.node 311219 (.leaf 310754) (.leaf 311219)) (.node 313619 (.leaf 313154) (.node 315974 (.leaf 313619) (.leaf 315974)))))) (.node 320009 (.node 319439 (.node 318749 (.node 317459 (.leaf 317054) (.leaf 317459)) (.node 319034 (.leaf 318749) (.leaf 319034))) (.node 319604 (.node 319559 (.leaf 319439) (.leaf 319559)) (.node 319919 (.leaf 319604) (.leaf 319919)))) (.node 323549 (.node 322709 (.node 322289 (.leaf 320009) (.leaf 322289)) (.node 323384 (.leaf 322709) (.leaf 323384))) (.node 324344 (.node 323729 (.leaf 323549) (.leaf 323729)) (.node 325814 (.leaf 324344) (.node 329759 (.leaf 325814) (.leaf 329759))))))) (.node 353419 (.node 341954 (.node 337243 (.node 333014 (.node 332669 (.leaf 332129) (.leaf 332669)) (.node 334454 (.leaf 333014) (.leaf 334454))) (.node 339119 (.node 338134 (.leaf 337243) (.leaf 338134)) (.node 339314 (.leaf 339119) (.leaf 339314)))) (.node 345314 (.node 343685 (.node 341990 (.leaf 341954) (.leaf 341990)) (.node 344084 (.leaf 343685) (.leaf 344084))) (.node 350384 (.node 347774 (.leaf 345314) (.leaf 347774)) (.node 352439 (.leaf 350384) (.node 353099 (.leaf 352439) (.leaf 353099)))))) (.node 359474 (.node 355844 (.node 354254 (.node 353879 (.leaf 353419) (.leaf 353879)) (.node 354584 (.leaf 354254) (.leaf 354584))) (.node 358019 (.node 356879 (.leaf 355844) (.leaf 356879)) (.node 358214 (.leaf 358019) (.node 358919 (.leaf 358214) (.leaf 358919))))) (.node 363449 (.node 362474 (.node 360314 (.leaf 359474) (.leaf 360314)) (.node 363404 (.leaf 362474) (.leaf 363404))) (.node 364604 (.node 363809 (.leaf 363449) (.leaf 363809)) (.node 365969 (.leaf 364604) (.node 369929 (.leaf 365969) (.leaf 369929)))))))) (.node 404234 (.node 389939 (.node 381359 (.node 373454 (.node 372665 (.node 372500 (.leaf 372029) (.leaf 372500)) (.node 372838 (.leaf 372665) (.leaf 372838))) (.node 377144 (.node 375674 (.leaf 373454) (.leaf 375674)) (.node 377714 (.leaf 377144) (.leaf 377714)))) (.node 383069 (.node 382139 (.node 382040 (.leaf 381359) (.leaf 382040)) (.node 382244 (.leaf 382139) (.leaf 382244))) (.node 383759 (.node 383504 (.leaf 383069) (.leaf 383504)) (.node 384149 (.leaf 383759) (.node 389654 (.leaf 384149) (.leaf 389654)))))) (.node 394499 (.node 392084 (.node 390929 (.node 390254 (.leaf 389939) (.leaf 390254)) (.node 391309 (.leaf 390929) (.leaf 391309))) (.node 392944 (.node 392204 (.leaf 392084) (.leaf 392204)) (.node 393479 (.leaf 392944) (.node 393509 (.leaf 393479) (.leaf 393509))))) (.node 399269 (.node 396374 (.node 394979 (.leaf 394499) (.leaf 394979)) (.node 396764 (.leaf 396374) (.leaf 396764))) (.node 400349 (.node 399344 (.leaf 399269) (.leaf 399344)) (.node 400664 (.leaf 400349) (.node 401864 (.leaf 400664) (.leaf 401864))))))) (.node 434204 (.node 411719 (.node 406874 (.node 405359 (.node 404954 (.leaf 404234) (.leaf 404954)) (.node 406109 (.leaf 405359) (.leaf 406109))) (.node 410354 (.node 407384 (.leaf 406874) (.leaf 407384)) (.node 410624 (.leaf 410354) (.leaf 410624)))) (.node 421619 (.node 418579 (.node 412024 (.leaf 411719) (.leaf 412024)) (.node 420959 (.leaf 418579) (.leaf 420959))) (.node 424078 (.node 423194 (.leaf 421619) (.leaf 423194)) (.node 430544 (.leaf 424078) (.node 432944 (.leaf 430544) (.leaf 432944)))))) (.node 440909 (.node 437189 (.node 434654 (.node 434609 (.leaf 434204) (.leaf 434609)) (.node 435194 (.leaf 434654) (.leaf 435194))) (.node 439334 (.node 437234 (.leaf 437189) (.leaf 437234)) (.node 439709 (.leaf 439334) (.node 440344 (.leaf 439709) (.leaf 440344))))) (.node 444433 (.node 442184 (.node 440954 (.leaf 440909) (.leaf 440954)) (.node 443144 (.leaf 442184) (.leaf 443144))) (.node 446084 (.node 445214 (.leaf 444433) (.leaf 445214)) (.node 447644 (.leaf 446084) (.node 447749 (.leaf 447644) (.leaf 447749))))))))) (.node 515204 (.node 486029 (.node 471704 (.node 463514 (.node 459944 (.node 459254 (.node 452414 (.leaf 450719) (.leaf 452414)) (.node 459799 (.leaf 459254) (.leaf 459799))) (.node 461699 (.node 460394 (.leaf 459944) (.leaf 460394)) (.node 462749 (.leaf 461699) (.leaf 462749)))) (.node 467549 (.node 466739 (.node 463889 (.leaf 463514) (.leaf 463889)) (.node 467339 (.leaf 466739) (.leaf 467339))) (.node 470009 (.node 467609 (.leaf 467549) (.leaf 467609)) (.node 470579 (.leaf 470009) (.node 470960 (.leaf 470579) (.leaf 470960)))))) (.node 478334 (.node 476144 (.node 473879 (.node 472445 (.leaf 471704) (.leaf 472445)) (.node 475979 (.leaf 473879) (.leaf 475979))) (.node 477764 (.node 477164 (.leaf 476144) (.leaf 477164)) (.node 478289 (.leaf 477764) (.leaf 478289)))) (.node 481919 (.node 479759 (.node 478934 (.leaf 478334) (.leaf 478934)) (.node 481709 (.leaf 479759) (.leaf 481709))) (.node 483014 (.node 482984 (.leaf 481919) (.leaf 482984)) (.node 483605 (.leaf 483014) (.node 485249 (.leaf 483605) (.leaf 485249))))))) (.node 503174 (.node 492464 (.node 488234 (.node 487318 (.node 486364 (.leaf 486029) (.leaf 486364)) (.node 488189 (.leaf 487318) (.leaf 488189))) (.node 491669 (.node 488339 (.leaf 488234) (.leaf 488339)) (.node 491819 (.leaf 491669) (.leaf 491819)))) (.node 497534 (.node 495749 (.node 493634 (.leaf 492464) (.leaf 493634)) (.node 496109 (.leaf 495749) (.leaf 496109))) (.node 501044 (.node 497624 (.leaf 497534) (.leaf 497624)) (.node 501239 (.leaf 501044) (.node 502859 (.leaf 501239) (.leaf 502859)))))) (.node 506444 (.node 504659 (.node 503744 (.node 503219 (.leaf 503174) (.leaf 503219)) (.node 504359 (.leaf 503744) (.leaf 504359))) (.node 505633 (.node 505528 (.leaf 504659) (.leaf 505528)) (.node 505859 (.leaf 505633) (.node 506189 (.leaf 505859) (.leaf 506189))))) (.node 511499 (.node 507929 (.node 506624 (.leaf 506444) (.leaf 506624)) (.node 508334 (.leaf 507929) (.leaf 508334))) (.node 512864 (.node 511784 (.leaf 511499) (.leaf 511784)) (.node 513194 (.leaf 512864) (.node 514490 (.leaf 513194) (.leaf 514490)))))))) (.node 545489 (.node 524129 (.node 521099 (.node 517559 (.node 516314 (.node 515294 (.leaf 515204) (.leaf 515294)) (.node 517349 (.leaf 516314) (.leaf 517349))) (.node 518204 (.node 518174 (.leaf 517559) (.leaf 518174)) (.node 519029 (.leaf 518204) (.leaf 519029)))) (.node 522479 (.node 521849 (.node 521789 (.leaf 521099) (.leaf 521789)) (.node 521998 (.leaf 521849) (.leaf 521998))) (.node 523694 (.node 522629 (.leaf 522479) (.leaf 522629)) (.node 523994 (.leaf 523694) (.node 524039 (.leaf 523994) (.leaf 524039)))))) (.node 536609 (.node 532274 (.node 527999 (.node 525479 (.leaf 524129) (.leaf 525479)) (.node 528119 (.leaf 527999) (.leaf 528119))) (.node 533699 (.node 532619 (.leaf 532274) (.leaf 532619)) (.node 534019 (.leaf 533699) (.node 534689 (.leaf 534019) (.leaf 534689))))) (.node 539924 (.node 538289 (.node 538064 (.leaf 536609) (.leaf 538064)) (.node 539038 (.leaf 538289) (.leaf 539038))) (.node 543314 (.node 541289 (.leaf 539924) (.leaf 541289)) (.node 543464 (.leaf 543314) (.node 545159 (.leaf 543464) (.leaf 545159))))))) (.node 560039 (.node 552719 (.node 547274 (.node 546869 (.node 546839 (.leaf 545489) (.leaf 546839)) (.node 546959 (.leaf 546869) (.leaf 546959))) (.node 548975 (.node 547574 (.leaf 547274) (.leaf 547574)) (.node 549089 (.leaf 548975) (.leaf 549089)))) (.node 555959 (.node 553364 (.node 553100 (.leaf 552719) (.leaf 553100)) (.node 553874 (.leaf 553364) (.leaf 553874))) (.node 557930 (.node 557074 (.leaf 555959) (.leaf 557074)) (.node 558899 (.leaf 557930) (.node 559814 (.leaf 558899) (.leaf 559814)))))) (.node 568964 (.node 564629 (.node 561314 (.node 560699 (.leaf 560039) (.leaf 560699)) (.node 562249 (.leaf 561314) (.leaf 562249))) (.node 566269 (.node 565124 (.leaf 564629) (.leaf 565124)) (.node 567464 (.leaf 566269) (.node 568034 (.leaf 567464) (.leaf 568034))))) (.node 619244 (.node 614203 (.node 570404 (.leaf 568964) (.leaf 570404)) (.node 616169 (.leaf 614203) (.leaf 616169))) (.node 619694 (.node 619544 (.leaf 619244) (.leaf 619544)) (.node 621674 (.leaf 619694) (.node 624419 (.leaf 621674) (.leaf 624419))))))))))) (.node 914639 (.node 759794 (.node 688154 (.node 651733 (.node 639868 (.node 634919 (.node 628124 (.node 627209 (.node 626309 (.leaf 624749) (.leaf 626309)) (.node 627269 (.leaf 627209) (.leaf 627269))) (.node 634094 (.node 629384 (.leaf 628124) (.leaf 629384)) (.node 634894 (.leaf 634094) (.leaf 634894)))) (.node 638879 (.node 636988 (.node 636404 (.leaf 634919) (.leaf 636404)) (.node 637534 (.leaf 636988) (.leaf 637534))) (.node 639119 (.node 639074 (.leaf 638879) (.leaf 639074)) (.node 639209 (.leaf 639119) (.node 639689 (.leaf 639209) (.leaf 639689)))))) (.node 646889 (.node 644054 (.node 641984 (.node 641144 (.leaf 639868) (.leaf 641144)) (.node 642329 (.leaf 641984) (.leaf 642329))) (.node 645644 (.node 645284 (.leaf 644054) (.leaf 645284)) (.node 645959 (.leaf 645644) (.leaf 645959)))) (.node 649064 (.node 647564 (.node 647459 (.leaf 646889) (.leaf 647459)) (.node 649019 (.leaf 647564) (.leaf 649019))) (.node 649859 (.node 649769 (.leaf 649064) (.leaf 649769)) (.node 650834 (.leaf 649859) (.node 651629 (.leaf 650834) (.leaf 651629))))))) (.node 668279 (.node 657329 (.node 655184 (.node 654629 (.node 654539 (.leaf 651733) (.leaf 654539)) (.node 654869 (.leaf 654629) (.leaf 654869))) (.node 656164 (.node 655484 (.leaf 655184) (.leaf 655484)) (.node 656744 (.leaf 656164) (.leaf 656744)))) (.node 663659 (.node 659144 (.node 657359 (.leaf 657329) (.leaf 657359)) (.node 659474 (.leaf 659144) (.leaf 659474))) (.node 667019 (.node 666524 (.leaf 663659) (.leaf 666524)) (.node 667544 (.leaf 667019) (.node 667664 (.leaf 667544) (.leaf 667664)))))) (.node 680924 (.node 670994 (.node 669899 (.node 668369 (.leaf 668279) (.leaf 668369)) (.node 670469 (.leaf 669899) (.leaf 670469))) (.node 678269 (.node 677159 (.leaf 670994) (.leaf 677159)) (.node 678779 (.leaf 678269) (.node 679949 (.leaf 678779) (.leaf 679949))))) (.node 683294 (.node 681974 (.node 681239 (.leaf 680924) (.leaf 681239)) (.node 682589 (.leaf 681974) (.leaf 682589))) (.node 685214 (.node 683864 (.leaf 683294) (.leaf 683864)) (.node 686189 (.leaf 685214) (.node 687359 (.leaf 686189) (.leaf 687359)))))))) (.node 724949 (.node 709094 (.node 697694 (.node 692474 (.node 690899 (.node 688319 (.leaf 688154) (.leaf 688319)) (.node 691184 (.leaf 690899) (.leaf 691184))) (.node 695684 (.node 692624 (.leaf 692474) (.leaf 692624)) (.node 697079 (.leaf 695684) (.leaf 697079)))) (.node 706199 (.node 705014 (.node 703273 (.leaf 697694) (.leaf 703273)) (.node 705289 (.leaf 705014) (.leaf 705289))) (.node 707759 (.node 707024 (.leaf 706199) (.leaf 707024)) (.node 708404 (.leaf 707759) (.node 708628 (.leaf 708404) (.leaf 708628)))))) (.node 716039 (.node 710654 (.node 709664 (.node 709483 (.leaf 709094) (.leaf 709483)) (.node 710608 (.leaf 709664) (.leaf 710608))) (.node 711314 (.node 710938 (.leaf 710654) (.leaf 710938)) (.node 711689 (.leaf 711314) (.node 715904 (.leaf 711689) (.leaf 715904))))) (.node 718949 (.node 716699 (.node 716429 (.leaf 716039) (.leaf 716429)) (.node 718874 (.leaf 716699) (.leaf 718874))) (.node 720629 (.node 720149 (.leaf 718949) (.leaf 720149)) (.node 721304 (.leaf 720629) (.node 721694 (.leaf 721304) (.leaf 721694))))))) (.node 740609 (.node 731234 (.node 728339 (.node 726689 (.node 726275 (.leaf 724949) (.leaf 726275)) (.node 726974 (.leaf 726689) (.leaf 726974))) (.node 729119 (.node 729044 (.leaf 728339) (.leaf 729044)) (.node 729164 (.leaf 729119) (.leaf 729164)))) (.node 736004 (.node 731689 (.node 731384 (.leaf 731234) (.leaf 731384)) (.node 731939 (.leaf 731689) (.leaf 731939))) (.node 738299 (.node 736724 (.leaf 736004) (.leaf 736724)) (.node 739984 (.leaf 738299) (.node 740474 (.leaf 739984) (.leaf 740474)))))) (.node 750029 (.node 747044 (.node 745679 (.node 743399 (.leaf 740609) (.leaf 743399)) (.node 746789 (.leaf 745679) (.leaf 746789))) (.node 748859 (.node 747419 (.leaf 747044) (.leaf 747419)) (.node 749234 (.leaf 748859) (.node 749849 (.leaf 749234) (.leaf 749849))))) (.node 751199 (.node 750644 (.node 750133 (.leaf 750029) (.leaf 750133)) (.node 751139 (.leaf 750644) (.leaf 751139))) (.node 752789 (.node 751319 (.leaf 751199) (.leaf 751319)) (.node 756929 (.leaf 752789) (.node 756974 (.leaf 756929) (.leaf 756974))))))))) (.node 821189 (.node 789974 (.node 771269 (.node 765539 (.node 763604 (.node 761834 (.node 760604 (.leaf 759794) (.leaf 760604)) (.node 762944 (.leaf 761834) (.leaf 762944))) (.node 764534 (.node 764000 (.leaf 763604) (.leaf 764000)) (.node 765184 (.leaf 764534) (.leaf 765184)))) (.node 767804 (.node 766424 (.node 766094 (.leaf 765539) (.leaf 766094)) (.node 767114 (.leaf 766424) (.leaf 767114))) (.node 769304 (.node 768884 (.leaf 767804) (.leaf 768884)) (.node 769979 (.leaf 769304) (.node 770054 (.leaf 769979) (.leaf 770054)))))) (.node 782759 (.node 772724 (.node 772184 (.node 771809 (.leaf 771269) (.leaf 771809)) (.node 772460 (.leaf 772184) (.leaf 772460))) (.node 780044 (.node 772859 (.leaf 772724) (.leaf 772859)) (.node 781094 (.leaf 780044) (.leaf 781094)))) (.node 786959 (.node 784334 (.node 784169 (.leaf 782759) (.leaf 784169)) (.node 784790 (.leaf 784334) (.leaf 784790))) (.node 788999 (.node 787114 (.leaf 786959) (.leaf 787114)) (.node 789104 (.leaf 788999) (.node 789164 (.leaf 789104) (.leaf 789164))))))) (.node 807179 (.node 800833 (.node 796070 (.node 792914 (.node 792104 (.leaf 789974) (.leaf 792104)) (.node 793529 (.leaf 792914) (.leaf 793529))) (.node 800354 (.node 798494 (.leaf 796070) (.leaf 798494)) (.node 800684 (.leaf 800354) (.leaf 800684)))) (.node 801494 (.node 800999 (.node 800864 (.leaf 800833) (.leaf 800864)) (.node 801440 (.leaf 800999) (.leaf 801440))) (.node 803824 (.node 803639 (.leaf 801494) (.leaf 803639)) (.node 805064 (.leaf 803824) (.node 806894 (.leaf 805064) (.leaf 806894)))))) (.node 813749 (.node 808274 (.node 807409 (.node 807389 (.leaf 807179) (.leaf 807389)) (.node 807929 (.leaf 807409) (.leaf 807929))) (.node 810614 (.node 810074 (.leaf 808274) (.leaf 810074)) (.node 810719 (.leaf 810614) (.node 811364 (.leaf 810719) (.leaf 811364))))) (.node 817469 (.node 814769 (.node 814529 (.leaf 813749) (.leaf 814529)) (.node 817439 (.leaf 814769) (.leaf 817439))) (.node 819299 (.node 819254 (.leaf 817469) (.leaf 819254)) (.node 819649 (.leaf 819299) (.node 820019 (.leaf 819649) (.leaf 820019)))))))) (.node 854924 (.node 841304 (.node 829244 (.node 826094 (.node 823499 (.node 821744 (.leaf 821189) (.leaf 821744)) (.node 823664 (.leaf 823499) (.leaf 823664))) (.node 828584 (.node 828194 (.leaf 826094) (.leaf 828194)) (.node 828599 (.leaf 828584) (.leaf 828599)))) (.node 830654 (.node 830309 (.node 830084 (.leaf 829244) (.leaf 830084)) (.node 830339 (.leaf 830309) (.leaf 830339))) (.node 831689 (.node 831479 (.leaf 830654) (.leaf 831479)) (.node 831884 (.leaf 831689) (.node 838604 (.leaf 831884) (.leaf 838604)))))) (.node 845624 (.node 842819 (.node 841484 (.node 841379 (.leaf 841304) (.leaf 841379)) (.node 841754 (.leaf 841484) (.leaf 841754))) (.node 844829 (.node 844259 (.leaf 842819) (.leaf 844259)) (.node 845054 (.leaf 844829) (.node 845114 (.leaf 845054) (.leaf 845114))))) (.node 848594 (.node 846529 (.node 845684 (.leaf 845624) (.leaf 845684)) (.node 848549 (.leaf 846529) (.leaf 848549))) (.node 851894 (.node 851789 (.leaf 848594) (.leaf 851789)) (.node 852929 (.leaf 851894) (.node 853604 (.leaf 852929) (.leaf 853604))))))) (.node 889289 (.node 874379 (.node 859355 (.node 858749 (.node 855089 (.leaf 854924) (.leaf 855089)) (.node 859280 (.leaf 858749) (.leaf 859280))) (.node 864359 (.node 864149 (.leaf 859355) (.leaf 864149)) (.node 869474 (.leaf 864359) (.leaf 869474)))) (.node 884159 (.node 879419 (.node 878669 (.leaf 874379) (.leaf 878669)) (.node 882944 (.leaf 879419) (.leaf 882944))) (.node 886139 (.node 884984 (.leaf 884159) (.leaf 884984)) (.node 886514 (.leaf 886139) (.node 886850 (.leaf 886514) (.leaf 886850)))))) (.node 909149 (.node 903329 (.node 899069 (.node 890594 (.leaf 889289) (.leaf 890594)) (.node 899234 (.leaf 899069) (.leaf 899234))) (.node 904259 (.node 903599 (.leaf 903329) (.leaf 903599)) (.node 906719 (.leaf 904259) (.node 907820 (.leaf 906719) (.leaf 907820))))) (.node 910664 (.node 909959 (.node 909884 (.leaf 909149) (.leaf 909884)) (.node 910034 (.leaf 909959) (.leaf 910034))) (.node 912509 (.node 912104 (.leaf 910664) (.leaf 912104)) (.node 912809 (.leaf 912509) (.node 913243 (.leaf 912809) (.leaf 913243)))))))))) (.node 1042364 (.node 975958 (.node 944339 (.node 931664 (.node 921884 (.node 918554 (.node 915673 (.node 915509 (.leaf 914639) (.leaf 915509)) (.node 918539 (.leaf 915673) (.leaf 918539))) (.node 920189 (.node 919319 (.leaf 918554) (.leaf 919319)) (.node 921050 (.leaf 920189) (.leaf 921050)))) (.node 925109 (.node 924374 (.node 923054 (.leaf 921884) (.leaf 923054)) (.node 924824 (.leaf 924374) (.leaf 924824))) (.node 929264 (.node 926444 (.leaf 925109) (.leaf 926444)) (.node 929999 (.leaf 929264) (.node 930839 (.leaf 929999) (.leaf 930839)))))) (.node 936104 (.node 933554 (.node 932879 (.node 932159 (.leaf 931664) (.leaf 932159)) (.node 932954 (.leaf 932879) (.leaf 932954))) (.node 935024 (.node 934034 (.leaf 933554) (.leaf 934034)) (.node 935144 (.leaf 935024) (.leaf 935144)))) (.node 940004 (.node 937184 (.node 936539 (.leaf 936104) (.leaf 936539)) (.node 939719 (.leaf 937184) (.leaf 939719))) (.node 943304 (.node 940724 (.leaf 940004) (.leaf 940724)) (.node 943409 (.leaf 943304) (.node 944114 (.leaf 943409) (.leaf 944114))))))) (.node 961709 (.node 954389 (.node 951959 (.node 945809 (.node 945584 (.leaf 944339) (.leaf 945584)) (.node 947759 (.leaf 945809) (.leaf 947759))) (.node 952709 (.node 952289 (.leaf 951959) (.leaf 952289)) (.node 954229 (.leaf 952709) (.leaf 954229)))) (.node 956669 (.node 956474 (.node 955049 (.leaf 954389) (.leaf 955049)) (.node 956579 (.leaf 956474) (.leaf 956579))) (.node 959519 (.node 959128 (.leaf 956669) (.leaf 959128)) (.node 960014 (.leaf 959519) (.node 961574 (.leaf 960014) (.leaf 961574)))))) (.node 968339 (.node 965534 (.node 963584 (.node 963314 (.leaf 961709) (.leaf 963314)) (.node 964669 (.leaf 963584) (.leaf 964669))) (.node 966464 (.node 966434 (.leaf 965534) (.leaf 966434)) (.node 967259 (.leaf 966464) (.node 968279 (.leaf 967259) (.leaf 968279))))) (.node 972059 (.node 970844 (.node 970094 (.leaf 968339) (.leaf 970094)) (.node 971969 (.leaf 970844) (.leaf 971969))) (.node 974234 (.node 972644 (.leaf 972059) (.leaf 972644)) (.node 975599 (.leaf 974234) (.node 975854 (.leaf 975599) (.leaf 975854)))))))) (.node 1008569 (.node 993014 (.node 984358 (.node 976679 (.node 976304 (.node 975974 (.leaf 975958) (.leaf 975974)) (.node 976469 (.leaf 976304) (.leaf 976469))) (.node 981164 (.node 977953 (.leaf 976679) (.leaf 977953)) (.node 982319 (.leaf 981164) (.leaf 982319)))) (.node 986309 (.node 985259 (.node 984824 (.leaf 984358) (.leaf 984824)) (.node 986129 (.leaf 985259) (.leaf 986129))) (.node 989249 (.node 986429 (.leaf 986309) (.leaf 986429)) (.node 989629 (.leaf 989249) (.node 991544 (.leaf 989629) (.leaf 991544)))))) (.node 1000154 (.node 994708 (.node 993689 (.node 993044 (.leaf 993014) (.leaf 993044)) (.node 993794 (.leaf 993689) (.leaf 993794))) (.node 997034 (.node 994783 (.leaf 994708) (.leaf 994783)) (.node 997289 (.leaf 997034) (.node 999884 (.leaf 997289) (.leaf 999884))))) (.node 1004174 (.node 1003064 (.node 1001459 (.leaf 1000154) (.leaf 1001459)) (.node 1004084 (.leaf 1003064) (.leaf 1004084))) (.node 1005980 (.node 1004414 (.leaf 1004174) (.leaf 1004414)) (.node 1005989 (.leaf 1005980) (.node 1006819 (.leaf 1005989) (.leaf 1006819))))))) (.node 1025144 (.node 1012634 (.node 1010564 (.node 1010249 (.node 1010219 (.leaf 1008569) (.leaf 1010219)) (.node 1010534 (.leaf 1010249) (.leaf 1010534))) (.node 1011284 (.node 1010669 (.leaf 1010564) (.leaf 1010669)) (.node 1011599 (.leaf 1011284) (.leaf 1011599)))) (.node 1015099 (.node 1013759 (.node 1012694 (.leaf 1012634) (.leaf 1012694)) (.node 1014509 (.leaf 1013759) (.leaf 1014509))) (.node 1018409 (.node 1017254 (.leaf 1015099) (.leaf 1017254)) (.node 1021214 (.leaf 1018409) (.node 1021544 (.leaf 1021214) (.leaf 1021544)))))) (.node 1032734 (.node 1026539 (.node 1025684 (.node 1025669 (.leaf 1025144) (.leaf 1025669)) (.node 1026239 (.leaf 1025684) (.leaf 1026239))) (.node 1028699 (.node 1028039 (.leaf 1026539) (.leaf 1028039)) (.node 1031969 (.leaf 1028699) (.node 1032719 (.leaf 1031969) (.leaf 1032719))))) (.node 1036004 (.node 1035119 (.node 1034414 (.leaf 1032734) (.leaf 1034414)) (.node 1035989 (.leaf 1035119) (.leaf 1035989))) (.node 1037009 (.node 1036514 (.leaf 1036004) (.leaf 1036514)) (.node 1037264 (.leaf 1037009) (.node 1038059 (.leaf 1037264) (.leaf 1038059))))))))) (.node 1116884 (.node 1075139 (.node 1056314 (.node 1048244 (.node 1044809 (.node 1042858 (.node 1042844 (.leaf 1042364) (.leaf 1042844)) (.node 1043234 (.leaf 1042858) (.leaf 1043234))) (.node 1045889 (.node 1045844 (.leaf 1044809) (.leaf 1045844)) (.node 1047194 (.leaf 1045889) (.leaf 1047194)))) (.node 1050224 (.node 1049534 (.node 1048619 (.leaf 1048244) (.leaf 1048619)) (.node 1050134 (.leaf 1049534) (.leaf 1050134))) (.node 1052474 (.node 1050959 (.leaf 1050224) (.leaf 1050959)) (.node 1053134 (.leaf 1052474) (.node 1055954 (.leaf 1053134) (.leaf 1055954)))))) (.node 1062629 (.node 1058144 (.node 1057424 (.node 1056779 (.leaf 1056314) (.leaf 1056779)) (.node 1057844 (.leaf 1057424) (.leaf 1057844))) (.node 1058384 (.node 1058195 (.leaf 1058144) (.leaf 1058195)) (.node 1062479 (.leaf 1058384) (.leaf 1062479)))) (.node 1065394 (.node 1063724 (.node 1063199 (.leaf 1062629) (.leaf 1063199)) (.node 1065194 (.leaf 1063724) (.leaf 1065194))) (.node 1066259 (.node 1065509 (.leaf 1065394) (.leaf 1065509)) (.node 1066394 (.leaf 1066259) (.node 1071884 (.leaf 1066394) (.leaf 1071884))))))) (.node 1093859 (.node 1086689 (.node 1082894 (.node 1075904 (.node 1075214 (.leaf 1075139) (.leaf 1075214)) (.node 1078699 (.leaf 1075904) (.leaf 1078699))) (.node 1085555 (.node 1083059 (.leaf 1082894) (.leaf 1083059)) (.node 1085564 (.leaf 1085555) (.leaf 1085564)))) (.node 1088818 (.node 1087454 (.node 1087424 (.leaf 1086689) (.leaf 1087424)) (.node 1087469 (.leaf 1087454) (.leaf 1087469))) (.node 1089869 (.node 1089464 (.leaf 1088818) (.leaf 1089464)) (.node 1090604 (.leaf 1089869) (.node 1091999 (.leaf 1090604) (.leaf 1091999)))))) (.node 1107104 (.node 1096754 (.node 1095974 (.node 1095149 (.leaf 1093859) (.leaf 1095149)) (.node 1095989 (.leaf 1095974) (.leaf 1095989))) (.node 1099724 (.node 1098119 (.leaf 1096754) (.leaf 1098119)) (.node 1104149 (.leaf 1099724) (.node 1105439 (.leaf 1104149) (.leaf 1105439))))) (.node 1109263 (.node 1108139 (.node 1107449 (.leaf 1107104) (.leaf 1107449)) (.node 1108550 (.leaf 1108139) (.leaf 1108550))) (.node 1114229 (.node 1109894 (.leaf 1109263) (.leaf 1109894)) (.node 1114993 (.leaf 1114229) (.node 1116284 (.leaf 1114993) (.leaf 1116284)))))))) (.node 1153919 (.node 1138049 (.node 1124234 (.node 1119629 (.node 1117874 (.node 1117499 (.leaf 1116884) (.leaf 1117499)) (.node 1117964 (.leaf 1117874) (.leaf 1117964))) (.node 1122629 (.node 1122389 (.leaf 1119629) (.leaf 1122389)) (.node 1123709 (.leaf 1122629) (.leaf 1123709)))) (.node 1134599 (.node 1132394 (.node 1131404 (.leaf 1124234) (.leaf 1131404)) (.node 1133219 (.leaf 1132394) (.leaf 1133219))) (.node 1134674 (.node 1134659 (.leaf 1134599) (.leaf 1134659)) (.node 1135094 (.leaf 1134674) (.node 1137449 (.leaf 1135094) (.leaf 1137449)))))) (.node 1145429 (.node 1140809 (.node 1138934 (.node 1138859 (.leaf 1138049) (.leaf 1138859)) (.node 1140239 (.leaf 1138934) (.leaf 1140239))) (.node 1144859 (.node 1144633 (.leaf 1140809) (.leaf 1144633)) (.node 1145069 (.leaf 1144859) (.node 1145324 (.leaf 1145069) (.leaf 1145324))))) (.node 1148999 (.node 1147445 (.node 1145975 (.leaf 1145429) (.leaf 1145975)) (.node 1147529 (.leaf 1147445) (.leaf 1147529))) (.node 1149674 (.node 1149584 (.leaf 1148999) (.leaf 1149584)) (.node 1151834 (.leaf 1149674) (.node 1153279 (.leaf 1151834) (.leaf 1153279))))))) (.node 1168759 (.node 1158194 (.node 1156139 (.node 1155299 (.node 1154294 (.leaf 1153919) (.leaf 1154294)) (.node 1156094 (.leaf 1155299) (.leaf 1156094))) (.node 1157504 (.node 1156859 (.leaf 1156139) (.leaf 1156859)) (.node 1157578 (.leaf 1157504) (.leaf 1157578)))) (.node 1160353 (.node 1158659 (.node 1158209 (.leaf 1158194) (.leaf 1158209)) (.node 1159514 (.leaf 1158659) (.leaf 1159514))) (.node 1164629 (.node 1160369 (.leaf 1160353) (.leaf 1160369)) (.node 1166864 (.leaf 1164629) (.node 1167524 (.leaf 1166864) (.leaf 1167524)))))) (.node 1173554 (.node 1169594 (.node 1168994 (.node 1168934 (.leaf 1168759) (.leaf 1168934)) (.node 1169549 (.leaf 1168994) (.leaf 1169549))) (.node 1171049 (.node 1170214 (.leaf 1169594) (.leaf 1170214)) (.node 1171139 (.leaf 1171049) (.node 1173179 (.leaf 1171139) (.leaf 1173179))))) (.node 1175444 (.node 1174889 (.node 1174664 (.leaf 1173554) (.leaf 1174664)) (.node 1175414 (.leaf 1174889) (.leaf 1175414))) (.node 1179050 (.node 1176199 (.leaf 1175444) (.leaf 1176199)) (.node 1181129 (.leaf 1179050) (.node 1181429 (.leaf 1181129) (.leaf 1181429))))))))))))

private def t18 : NTree :=
  (.node 492455 (.node 255614 (.node 147334 (.node 97228 (.node 69629 (.leaf 45650) (.node 80654 (.leaf 69629) (.leaf 80654))) (.node 120479 (.node 98399 (.leaf 97228) (.leaf 98399)) (.node 141404 (.leaf 120479) (.leaf 141404)))) (.node 178589 (.node 161309 (.leaf 147334) (.node 176824 (.leaf 161309) (.leaf 176824))) (.node 229084 (.node 200414 (.leaf 178589) (.leaf 200414)) (.node 243269 (.leaf 229084) (.leaf 243269))))) (.node 400244 (.node 342469 (.node 266509 (.leaf 255614) (.node 317203 (.leaf 266509) (.leaf 317203))) (.node 358144 (.node 347818 (.leaf 342469) (.leaf 347818)) (.node 399334 (.leaf 358144) (.leaf 399334)))) (.node 421670 (.node 403499 (.leaf 400244) (.node 411004 (.leaf 403499) (.leaf 411004))) (.node 466813 (.node 438869 (.leaf 421670) (.leaf 438869)) (.node 488849 (.leaf 466813) (.leaf 488849)))))) (.node 851849 (.node 707539 (.node 523949 (.node 501433 (.leaf 492455) (.node 515084 (.leaf 501433) (.leaf 515084))) (.node 658709 (.node 618614 (.leaf 523949) (.leaf 618614)) (.node 669704 (.leaf 658709) (.leaf 669704)))) (.node 800489 (.node 742484 (.leaf 707539) (.node 749885 (.leaf 742484) (.leaf 749885))) (.node 812150 (.node 809309 (.leaf 800489) (.leaf 809309)) (.node 821173 (.leaf 812150) (.leaf 821173))))) (.node 1086884 (.node 925799 (.node 874693 (.leaf 851849) (.node 877739 (.leaf 874693) (.leaf 877739))) (.node 1032314 (.node 977699 (.leaf 925799) (.leaf 977699)) (.node 1043683 (.leaf 1032314) (.leaf 1043683)))) (.node 1166614 (.node 1154444 (.node 1091239 (.leaf 1086884) (.leaf 1091239)) (.node 1156394 (.leaf 1154444) (.leaf 1156394))) (.node 1169894 (.node 1168169 (.leaf 1166614) (.leaf 1168169)) (.node 1173959 (.leaf 1169894) (.leaf 1173959)))))))

private def t19 : NTree :=
  (.node 680555 (.node 412070 (.node 288365 (.node 181376 (.leaf 119975) (.leaf 181376)) (.node 360815 (.leaf 288365) (.leaf 360815))) (.node 520850 (.node 433931 (.leaf 412070) (.leaf 433931)) (.node 619646 (.leaf 520850) (.leaf 619646)))) (.node 806750 (.node 755486 (.node 723791 (.leaf 680555) (.leaf 723791)) (.node 806405 (.leaf 755486) (.leaf 806405))) (.node 1034171 (.node 968600 (.leaf 806750) (.leaf 968600)) (.node 1041716 (.leaf 1034171) (.leaf 1041716)))))

private def t20 : NTree :=
  (.node 639575 (.node 352135 (.node 191425 (.node 145745 (.node 56710 (.node 53605 (.leaf 52780) (.leaf 53605)) (.node 63935 (.leaf 56710) (.node 69220 (.leaf 63935) (.leaf 69220)))) (.node 153530 (.node 146170 (.leaf 145745) (.leaf 146170)) (.node 187535 (.leaf 153530) (.node 189505 (.leaf 187535) (.leaf 189505))))) (.node 243785 (.node 201245 (.node 192280 (.leaf 191425) (.leaf 192280)) (.node 232285 (.leaf 201245) (.node 240650 (.leaf 232285) (.leaf 240650)))) (.node 309565 (.node 254330 (.leaf 243785) (.node 281975 (.leaf 254330) (.leaf 281975))) (.node 311495 (.leaf 309565) (.node 323315 (.leaf 311495) (.leaf 323315)))))) (.node 479320 (.node 423325 (.node 406205 (.node 396265 (.leaf 352135) (.leaf 396265)) (.node 410915 (.leaf 406205) (.node 412760 (.leaf 410915) (.leaf 412760)))) (.node 446945 (.node 423820 (.leaf 423325) (.node 431680 (.leaf 423820) (.leaf 431680))) (.node 459275 (.leaf 446945) (.node 466345 (.leaf 459275) (.leaf 466345))))) (.node 517850 (.node 487670 (.node 483155 (.leaf 479320) (.leaf 483155)) (.node 488990 (.leaf 487670) (.node 497900 (.leaf 488990) (.leaf 497900)))) (.node 569150 (.node 526865 (.leaf 517850) (.node 566600 (.leaf 526865) (.leaf 566600))) (.node 629950 (.leaf 569150) (.node 633710 (.leaf 629950) (.leaf 633710))))))) (.node 943700 (.node 797680 (.node 729745 (.node 650675 (.node 647210 (.leaf 639575) (.leaf 647210)) (.node 658105 (.leaf 650675) (.node 662230 (.leaf 658105) (.leaf 662230)))) (.node 750470 (.node 749150 (.leaf 729745) (.leaf 749150)) (.node 772970 (.leaf 750470) (.node 785855 (.leaf 772970) (.leaf 785855))))) (.node 884335 (.node 821290 (.node 802780 (.leaf 797680) (.leaf 802780)) (.node 843595 (.leaf 821290) (.node 851035 (.leaf 843595) (.leaf 851035)))) (.node 932435 (.node 890135 (.leaf 884335) (.node 925060 (.leaf 890135) (.leaf 925060))) (.node 935875 (.leaf 932435) (.node 935930 (.leaf 935875) (.leaf 935930)))))) (.node 1088155 (.node 1006540 (.node 973030 (.node 969505 (.leaf 943700) (.leaf 969505)) (.node 976790 (.leaf 973030) (.node 984085 (.leaf 976790) (.leaf 984085)))) (.node 1032475 (.node 1007420 (.leaf 1006540) (.node 1011070 (.leaf 1007420) (.leaf 1011070))) (.node 1041835 (.leaf 1032475) (.node 1043105 (.leaf 1041835) (.leaf 1043105))))) (.node 1149635 (.node 1119005 (.node 1117750 (.leaf 1088155) (.leaf 1117750)) (.node 1129535 (.leaf 1119005) (.node 1131260 (.leaf 1129535) (.leaf 1131260)))) (.node 1157945 (.node 1155320 (.leaf 1149635) (.node 1155980 (.leaf 1155320) (.leaf 1155980))) (.node 1164200 (.leaf 1157945) (.node 1176865 (.leaf 1164200) (.leaf 1176865))))))))

private def t22 : NTree :=
  (.node 504500 (.node 201190 (.node 77980 (.leaf 68365) (.node 128015 (.leaf 77980) (.leaf 128015))) (.node 410650 (.leaf 201190) (.node 472550 (.leaf 410650) (.leaf 472550)))) (.node 1009660 (.node 548345 (.leaf 504500) (.node 880675 (.leaf 548345) (.leaf 880675))) (.node 1067435 (.leaf 1009660) (.node 1098505 (.leaf 1067435) (.leaf 1098505)))))

private def t23 : NTree :=
  (.node 1094309 (.leaf 79994) (.leaf 1094309))

private def t24 : NTree :=
  (.node 760894 (.node 440264 (.node 190844 (.node 95684 (.node 54373 (.leaf 51718) (.node 92503 (.leaf 54373) (.leaf 92503))) (.node 133243 (.node 119984 (.leaf 95684) (.leaf 119984)) (.node 133303 (.leaf 133243) (.leaf 133303)))) (.node 302923 (.node 212968 (.node 193694 (.leaf 190844) (.leaf 193694)) (.node 232124 (.leaf 212968) (.leaf 232124))) (.node 381689 (.node 317744 (.leaf 302923) (.leaf 317744)) (.node 432724 (.leaf 381689) (.leaf 432724))))) (.node 637634 (.node 466394 (.node 451934 (.leaf 440264) (.node 459253 (.leaf 451934) (.leaf 459253))) (.node 505559 (.node 493304 (.leaf 466394) (.leaf 493304)) (.node 506099 (.leaf 505559) (.leaf 506099)))) (.node 686639 (.node 666170 (.node 655504 (.leaf 637634) (.leaf 655504)) (.node 686369 (.leaf 666170) (.leaf 686369))) (.node 700009 (.node 697049 (.leaf 686639) (.leaf 697049)) (.node 703858 (.leaf 700009) (.leaf 703858)))))) (.node 982379 (.node 823619 (.node 804299 (.node 769649 (.leaf 760894) (.node 789629 (.leaf 769649) (.leaf 789629))) (.node 812489 (.node 806149 (.leaf 804299) (.leaf 806149)) (.node 823349 (.leaf 812489) (.leaf 823349)))) (.node 913754 (.node 907543 (.node 904979 (.leaf 823619) (.leaf 904979)) (.node 908548 (.leaf 907543) (.leaf 908548))) (.node 975689 (.node 915479 (.leaf 913754) (.leaf 915479)) (.node 982244 (.leaf 975689) (.leaf 982244))))) (.node 1053119 (.node 1027364 (.node 1009444 (.leaf 982379) (.node 1021904 (.leaf 1009444) (.leaf 1021904))) (.node 1048604 (.node 1029928 (.leaf 1027364) (.leaf 1029928)) (.node 1048790 (.leaf 1048604) (.leaf 1048790)))) (.node 1176029 (.node 1111393 (.node 1081295 (.leaf 1053119) (.leaf 1081295)) (.node 1172474 (.leaf 1111393) (.leaf 1172474))) (.node 1177889 (.node 1176089 (.leaf 1176029) (.leaf 1176089)) (.node 1177919 (.leaf 1177889) (.leaf 1177919)))))))

private def t25 : NTree :=
  (.node 510836 (.node 315770 (.node 103166 (.leaf 62426) (.node 115325 (.leaf 103166) (.leaf 115325))) (.node 429236 (.leaf 315770) (.node 451310 (.leaf 429236) (.leaf 451310)))) (.node 877601 (.node 633086 (.leaf 510836) (.node 714566 (.leaf 633086) (.leaf 714566))) (.node 1122101 (.node 945701 (.leaf 877601) (.leaf 945701)) (.node 1162841 (.leaf 1122101) (.leaf 1162841)))))

private def t26 : NTree :=
  (.node 959474 (.node 532424 (.node 378799 (.node 315554 (.node 255089 (.leaf 232019) (.leaf 255089)) (.node 337259 (.leaf 315554) (.leaf 337259))) (.node 478664 (.node 441404 (.leaf 378799) (.leaf 441404)) (.node 502169 (.leaf 478664) (.leaf 502169)))) (.node 739199 (.node 717419 (.node 633419 (.leaf 532424) (.leaf 633419)) (.node 718354 (.leaf 717419) (.leaf 718354))) (.node 853124 (.node 841124 (.leaf 739199) (.leaf 841124)) (.node 915059 (.leaf 853124) (.leaf 915059))))) (.node 1114934 (.node 1076504 (.node 1047404 (.node 996059 (.leaf 959474) (.leaf 996059)) (.node 1075873 (.leaf 1047404) (.leaf 1075873))) (.node 1107749 (.node 1088894 (.leaf 1076504) (.leaf 1088894)) (.node 1112075 (.leaf 1107749) (.leaf 1112075)))) (.node 1171124 (.node 1160354 (.node 1156049 (.leaf 1114934) (.leaf 1156049)) (.node 1168889 (.leaf 1160354) (.leaf 1168889))) (.node 1177574 (.node 1173254 (.leaf 1171124) (.leaf 1173254)) (.node 1179734 (.leaf 1177574) (.leaf 1179734))))))

private def t28 : NTree :=
  (.node 649735 (.node 283390 (.node 160660 (.leaf 74495) (.node 219530 (.leaf 160660) (.leaf 219530))) (.node 486625 (.node 364405 (.leaf 283390) (.leaf 364405)) (.node 493330 (.leaf 486625) (.leaf 493330)))) (.node 975805 (.node 659960 (.leaf 649735) (.node 894190 (.leaf 659960) (.leaf 894190))) (.node 1057225 (.node 1016500 (.leaf 975805) (.leaf 1016500)) (.node 1097935 (.leaf 1057225) (.leaf 1097935)))))

private def t29 : NTree :=
  (.node 733484 (.node 529739 (.node 366659 (.leaf 285239) (.leaf 366659)) (.node 570479 (.leaf 529739) (.leaf 570479))) (.node 1018814 (.node 855734 (.leaf 733484) (.leaf 855734)) (.node 1100354 (.leaf 1018814) (.node 1141124 (.leaf 1100354) (.leaf 1141124)))))

private def t30 : NTree :=
  (.node 997060 (.leaf 358705) (.leaf 997060))

private def t32 : NTree :=
  (.node 545248 (.node 266674 (.node 148649 (.node 94874 (.node 72719 (.node 57254 (.node 49139 (.node 45965 (.node 43439 (.node 43154 (.leaf 43124) (.leaf 43154)) (.node 44984 (.leaf 43439) (.leaf 44984))) (.node 48149 (.node 46394 (.leaf 45965) (.leaf 46394)) (.node 48944 (.leaf 48149) (.leaf 48944)))) (.node 54149 (.node 50534 (.node 49304 (.leaf 49139) (.leaf 49304)) (.node 53489 (.leaf 50534) (.leaf 53489))) (.node 56039 (.node 55304 (.leaf 54149) (.leaf 55304)) (.node 56264 (.leaf 56039) (.node 57194 (.leaf 56264) (.leaf 57194)))))) (.node 65555 (.node 59984 (.node 58469 (.node 58124 (.leaf 57254) (.leaf 58124)) (.node 59234 (.leaf 58469) (.leaf 59234))) (.node 62954 (.node 60014 (.leaf 59984) (.leaf 60014)) (.node 63479 (.leaf 62954) (.node 63724 (.leaf 63479) (.leaf 63724))))) (.node 70424 (.node 67124 (.node 67094 (.leaf 65555) (.leaf 67094)) (.node 69194 (.leaf 67124) (.leaf 69194))) (.node 71194 (.node 70739 (.leaf 70424) (.leaf 70739)) (.node 72149 (.leaf 71194) (.node 72359 (.leaf 72149) (.leaf 72359))))))) (.node 85634 (.node 76889 (.node 73829 (.node 73169 (.node 72839 (.leaf 72719) (.leaf 72839)) (.node 73499 (.leaf 73169) (.leaf 73499))) (.node 75299 (.node 74939 (.leaf 73829) (.leaf 74939)) (.node 75344 (.leaf 75299) (.node 75719 (.leaf 75344) (.leaf 75719))))) (.node 79364 (.node 78179 (.node 77099 (.leaf 76889) (.leaf 77099)) (.node 78989 (.leaf 78179) (.leaf 78989))) (.node 84869 (.node 81104 (.leaf 79364) (.leaf 81104)) (.node 85019 (.leaf 84869) (.node 85304 (.leaf 85019) (.leaf 85304)))))) (.node 88769 (.node 87358 (.node 85694 (.node 85664 (.leaf 85634) (.leaf 85664)) (.node 86099 (.leaf 85694) (.leaf 86099))) (.node 87944 (.node 87854 (.leaf 87358) (.leaf 87854)) (.node 88244 (.leaf 87944) (.node 88364 (.leaf 88244) (.leaf 88364))))) (.node 90014 (.node 89578 (.node 88874 (.leaf 88769) (.leaf 88874)) (.node 89924 (.leaf 89578) (.leaf 89924))) (.node 91304 (.node 90674 (.leaf 90014) (.leaf 90674)) (.node 92714 (.leaf 91304) (.node 93883 (.leaf 92714) (.leaf 93883)))))))) (.node 117950 (.node 105044 (.node 99379 (.node 96434 (.node 96269 (.node 95639 (.leaf 94874) (.leaf 95639)) (.node 96298 (.leaf 96269) (.leaf 96298))) (.node 98654 (.node 97079 (.leaf 96434) (.leaf 97079)) (.node 99254 (.leaf 98654) (.node 99374 (.leaf 99254) (.leaf 99374))))) (.node 103319 (.node 99569 (.node 99524 (.leaf 99379) (.leaf 99524)) (.node 100529 (.leaf 99569) (.leaf 100529))) (.node 104503 (.node 103714 (.leaf 103319) (.leaf 103714)) (.node 104774 (.leaf 104503) (.node 104909 (.leaf 104774) (.leaf 104909)))))) (.node 110714 (.node 108209 (.node 107129 (.node 106694 (.leaf 105044) (.leaf 106694)) (.node 107504 (.leaf 107129) (.leaf 107504))) (.node 109349 (.node 108778 (.leaf 108209) (.leaf 108778)) (.node 109799 (.leaf 109349) (.node 110609 (.leaf 109799) (.leaf 110609))))) (.node 114179 (.node 113489 (.node 110983 (.leaf 110714) (.leaf 110983)) (.node 113570 (.leaf 113489) (.leaf 113570))) (.node 115754 (.node 115499 (.leaf 114179) (.leaf 115499)) (.node 116489 (.leaf 115754) (.node 117448 (.leaf 116489) (.leaf 117448))))))) (.node 136394 (.node 126469 (.node 119324 (.node 118469 (.node 118304 (.leaf 117950) (.leaf 118304)) (.node 119279 (.leaf 118469) (.leaf 119279))) (.node 124739 (.node 121723 (.leaf 119324) (.leaf 121723)) (.node 124904 (.leaf 124739) (.node 126119 (.leaf 124904) (.leaf 126119))))) (.node 130724 (.node 129283 (.node 126524 (.leaf 126469) (.leaf 126524)) (.node 129314 (.leaf 129283) (.leaf 129314))) (.node 133709 (.node 131225 (.leaf 130724) (.leaf 131225)) (.node 135464 (.leaf 133709) (.node 136334 (.leaf 135464) (.leaf 136334)))))) (.node 140699 (.node 139034 (.node 137609 (.node 136708 (.leaf 136394) (.leaf 136708)) (.node 138464 (.leaf 137609) (.leaf 138464))) (.node 139289 (.node 139199 (.leaf 139034) (.leaf 139199)) (.node 139364 (.leaf 139289) (.node 140644 (.leaf 139364) (.leaf 140644))))) (.node 145439 (.node 141479 (.node 140849 (.leaf 140699) (.leaf 140849)) (.node 145309 (.leaf 141479) (.leaf 145309))) (.node 147899 (.node 145844 (.leaf 145439) (.leaf 145844)) (.node 148400 (.leaf 147899) (.node 148529 (.leaf 148400) (.leaf 148529))))))))) (.node 210089 (.node 166049 (.node 154979 (.node 152519 (.node 150080 (.node 149969 (.node 149309 (.leaf 148649) (.leaf 149309)) (.node 150044 (.leaf 149969) (.leaf 150044))) (.node 151529 (.node 151364 (.leaf 150080) (.leaf 151364)) (.node 151984 (.leaf 151529) (.node 152090 (.leaf 151984) (.leaf 152090))))) (.node 153584 (.node 152834 (.node 152594 (.leaf 152519) (.leaf 152594)) (.node 152909 (.leaf 152834) (.leaf 152909))) (.node 154303 (.node 153779 (.leaf 153584) (.leaf 153779)) (.node 154364 (.leaf 154303) (.node 154634 (.leaf 154364) (.leaf 154634)))))) (.node 159314 (.node 157979 (.node 155264 (.node 155144 (.leaf 154979) (.leaf 155144)) (.node 155429 (.leaf 155264) (.leaf 155429))) (.node 158594 (.node 158504 (.leaf 157979) (.leaf 158504)) (.node 158729 (.leaf 158594) (.node 159224 (.leaf 158729) (.leaf 159224))))) (.node 162884 (.node 160784 (.node 160004 (.leaf 159314) (.leaf 160004)) (.node 162554 (.leaf 160784) (.leaf 162554))) (.node 165644 (.node 165494 (.leaf 162884) (.leaf 165494)) (.node 165719 (.leaf 165644) (.node 165815 (.leaf 165719) (.leaf 165815))))))) (.node 191399 (.node 180479 (.node 168584 (.node 166574 (.node 166469 (.leaf 166049) (.leaf 166469)) (.node 167024 (.leaf 166574) (.leaf 167024))) (.node 170699 (.node 170339 (.leaf 168584) (.leaf 170339)) (.node 173630 (.leaf 170699) (.node 174605 (.leaf 173630) (.leaf 174605))))) (.node 185774 (.node 181154 (.node 180959 (.leaf 180479) (.leaf 180959)) (.node 181364 (.leaf 181154) (.leaf 181364))) (.node 189074 (.node 188054 (.leaf 185774) (.leaf 188054)) (.node 189389 (.leaf 189074) (.node 191159 (.leaf 189389) (.leaf 191159)))))) (.node 200084 (.node 193964 (.node 191894 (.node 191834 (.leaf 191399) (.leaf 191834)) (.node 193469 (.leaf 191894) (.leaf 193469))) (.node 198089 (.node 194264 (.leaf 193964) (.leaf 194264)) (.node 198239 (.leaf 198089) (.node 198809 (.leaf 198239) (.leaf 198809))))) (.node 201524 (.node 200969 (.node 200684 (.leaf 200084) (.leaf 200684)) (.node 201379 (.leaf 200969) (.leaf 201379))) (.node 203594 (.node 202529 (.leaf 201524) (.leaf 202529)) (.node 208274 (.leaf 203594) (.node 209819 (.leaf 208274) (.leaf 209819)))))))) (.node 240104 (.node 220649 (.node 215099 (.node 210959 (.node 210659 (.node 210434 (.leaf 210089) (.leaf 210434)) (.node 210734 (.leaf 210659) (.leaf 210734))) (.node 212249 (.node 212024 (.leaf 210959) (.leaf 212024)) (.node 212309 (.leaf 212249) (.node 214424 (.leaf 212309) (.leaf 214424))))) (.node 218564 (.node 216644 (.node 216629 (.leaf 215099) (.leaf 216629)) (.node 216914 (.leaf 216644) (.leaf 216914))) (.node 219389 (.node 218699 (.leaf 218564) (.leaf 218699)) (.node 220439 (.leaf 219389) (.node 220604 (.leaf 220439) (.leaf 220604)))))) (.node 232034 (.node 226979 (.node 221429 (.node 221384 (.leaf 220649) (.leaf 221384)) (.node 221909 (.leaf 221429) (.leaf 221909))) (.node 228575 (.node 228329 (.leaf 226979) (.leaf 228329)) (.node 230504 (.leaf 228575) (.node 230999 (.leaf 230504) (.leaf 230999))))) (.node 237224 (.node 233789 (.node 233459 (.leaf 232034) (.leaf 233459)) (.node 235124 (.leaf 233789) (.leaf 235124))) (.node 238559 (.node 238064 (.leaf 237224) (.leaf 238064)) (.node 238754 (.leaf 238559) (.node 239084 (.leaf 238754) (.leaf 239084))))))) (.node 253364 (.node 246869 (.node 242114 (.node 241814 (.node 240599 (.leaf 240104) (.leaf 240599)) (.node 241979 (.leaf 241814) (.leaf 241979))) (.node 242579 (.node 242204 (.leaf 242114) (.leaf 242204)) (.node 242909 (.leaf 242579) (.node 243619 (.leaf 242909) (.leaf 243619))))) (.node 249178 (.node 247574 (.node 247544 (.leaf 246869) (.leaf 247544)) (.node 248789 (.leaf 247574) (.leaf 248789))) (.node 252694 (.node 250019 (.leaf 249178) (.leaf 250019)) (.node 252839 (.leaf 252694) (.node 252989 (.leaf 252839) (.leaf 252989)))))) (.node 260759 (.node 257774 (.node 255449 (.node 254594 (.leaf 253364) (.leaf 254594)) (.node 256829 (.leaf 255449) (.leaf 256829))) (.node 258314 (.node 257924 (.leaf 257774) (.leaf 257924)) (.node 258614 (.leaf 258314) (.node 259829 (.leaf 258614) (.leaf 259829))))) (.node 263264 (.node 262904 (.node 260849 (.leaf 260759) (.leaf 260849)) (.node 263114 (.leaf 262904) (.leaf 263114))) (.node 263609 (.node 263384 (.leaf 263264) (.leaf 263384)) (.node 263624 (.leaf 263609) (.node 266609 (.leaf 263624) (.leaf 266609)))))))))) (.node 397079 (.node 322454 (.node 299939 (.node 287804 (.node 275369 (.node 271145 (.node 268400 (.node 267659 (.leaf 266674) (.leaf 267659)) (.node 268934 (.leaf 268400) (.leaf 268934))) (.node 273794 (.node 272789 (.leaf 271145) (.leaf 272789)) (.node 274514 (.leaf 273794) (.leaf 274514)))) (.node 280169 (.node 278639 (.node 277364 (.leaf 275369) (.leaf 277364)) (.node 279599 (.leaf 278639) (.leaf 279599))) (.node 281879 (.node 280880 (.leaf 280169) (.leaf 280880)) (.node 284894 (.leaf 281879) (.node 284924 (.leaf 284894) (.leaf 284924)))))) (.node 292379 (.node 289784 (.node 289169 (.node 288710 (.leaf 287804) (.leaf 288710)) (.node 289529 (.leaf 289169) (.leaf 289529))) (.node 291388 (.node 291044 (.leaf 289784) (.leaf 291044)) (.node 291689 (.leaf 291388) (.node 292303 (.leaf 291689) (.leaf 292303))))) (.node 296449 (.node 293804 (.node 292709 (.leaf 292379) (.leaf 292709)) (.node 295843 (.leaf 293804) (.leaf 295843))) (.node 299360 (.node 298619 (.leaf 296449) (.leaf 298619)) (.node 299369 (.leaf 299360) (.node 299444 (.leaf 299369) (.leaf 299444))))))) (.node 313544 (.node 307979 (.node 302894 (.node 302309 (.node 301529 (.leaf 299939) (.leaf 301529)) (.node 302369 (.leaf 302309) (.leaf 302369))) (.node 303224 (.node 302998 (.leaf 302894) (.leaf 302998)) (.node 307334 (.leaf 303224) (.node 307349 (.leaf 307334) (.leaf 307349))))) (.node 311579 (.node 310484 (.node 309568 (.leaf 307979) (.leaf 309568)) (.node 311354 (.leaf 310484) (.leaf 311354))) (.node 312599 (.node 312269 (.leaf 311579) (.leaf 312269)) (.node 313004 (.leaf 312599) (.node 313454 (.leaf 313004) (.leaf 313454)))))) (.node 318119 (.node 317324 (.node 313654 (.node 313589 (.leaf 313544) (.leaf 313589)) (.node 313829 (.leaf 313654) (.leaf 313829))) (.node 317459 (.node 317354 (.leaf 317324) (.leaf 317354)) (.node 317774 (.leaf 317459) (.node 317849 (.leaf 317774) (.leaf 317849))))) (.node 319499 (.node 319154 (.node 318824 (.leaf 318119) (.leaf 318824)) (.node 319484 (.leaf 319154) (.leaf 319484))) (.node 320594 (.node 320009 (.leaf 319499) (.leaf 320009)) (.node 321734 (.leaf 320594) (.node 322154 (.leaf 321734) (.leaf 322154)))))))) (.node 358844 (.node 341549 (.node 332099 (.node 328469 (.node 325274 (.node 323879 (.leaf 322454) (.leaf 323879)) (.node 325934 (.leaf 325274) (.leaf 325934))) (.node 329999 (.node 328550 (.leaf 328469) (.leaf 328550)) (.node 330239 (.leaf 329999) (.node 331904 (.leaf 330239) (.leaf 331904))))) (.node 339389 (.node 338744 (.node 332834 (.leaf 332099) (.leaf 332834)) (.node 339269 (.leaf 338744) (.leaf 339269))) (.node 339869 (.node 339434 (.leaf 339389) (.leaf 339434)) (.node 340334 (.leaf 339869) (.node 340874 (.leaf 340334) (.leaf 340874)))))) (.node 350489 (.node 344719 (.node 343604 (.node 343529 (.leaf 341549) (.leaf 343529)) (.node 344608 (.leaf 343604) (.leaf 344608))) (.node 348239 (.node 344954 (.leaf 344719) (.leaf 344954)) (.node 348914 (.leaf 348239) (.node 349489 (.leaf 348914) (.leaf 349489))))) (.node 353789 (.node 352409 (.node 351449 (.leaf 350489) (.leaf 351449)) (.node 352514 (.leaf 352409) (.leaf 352514))) (.node 356369 (.node 354644 (.leaf 353789) (.leaf 354644)) (.node 356849 (.leaf 356369) (.node 357245 (.leaf 356849) (.leaf 357245))))))) (.node 374504 (.node 366614 (.node 363349 (.node 359459 (.node 359414 (.leaf 358844) (.leaf 359414)) (.node 359474 (.leaf 359459) (.leaf 359474))) (.node 365279 (.node 364274 (.leaf 363349) (.leaf 364274)) (.node 365549 (.leaf 365279) (.node 365624 (.leaf 365549) (.leaf 365624))))) (.node 371339 (.node 370619 (.node 369164 (.leaf 366614) (.leaf 369164)) (.node 370919 (.leaf 370619) (.leaf 370919))) (.node 371549 (.node 371414 (.leaf 371339) (.leaf 371414)) (.node 373889 (.leaf 371549) (.node 374189 (.leaf 373889) (.leaf 374189)))))) (.node 383744 (.node 376109 (.node 375164 (.node 374969 (.leaf 374504) (.leaf 374969)) (.node 375703 (.leaf 375164) (.leaf 375703))) (.node 379979 (.node 377924 (.leaf 376109) (.leaf 377924)) (.node 380294 (.leaf 379979) (.node 380924 (.leaf 380294) (.leaf 380924))))) (.node 385934 (.node 384644 (.node 383953 (.leaf 383744) (.leaf 383953)) (.node 384944 (.leaf 384644) (.leaf 384944))) (.node 390634 (.node 388694 (.leaf 385934) (.leaf 388694)) (.node 392729 (.leaf 390634) (.node 392744 (.leaf 392729) (.leaf 392744))))))))) (.node 479264 (.node 440699 (.node 418684 (.node 407189 (.node 402314 (.node 398789 (.node 397094 (.leaf 397079) (.leaf 397094)) (.node 399494 (.leaf 398789) (.leaf 399494))) (.node 403843 (.node 403214 (.leaf 402314) (.leaf 403214)) (.node 403859 (.leaf 403843) (.node 405209 (.leaf 403859) (.leaf 405209))))) (.node 412535 (.node 411425 (.node 407369 (.leaf 407189) (.leaf 407369)) (.node 412139 (.leaf 411425) (.leaf 412139))) (.node 413264 (.node 413084 (.leaf 412535) (.leaf 413084)) (.node 414359 (.leaf 413264) (.node 418079 (.leaf 414359) (.leaf 418079)))))) (.node 429950 (.node 424049 (.node 423344 (.node 420869 (.leaf 418684) (.leaf 420869)) (.node 423794 (.leaf 423344) (.leaf 423794))) (.node 425339 (.node 425084 (.leaf 424049) (.leaf 425084)) (.node 425624 (.leaf 425339) (.node 425969 (.leaf 425624) (.leaf 425969))))) (.node 437999 (.node 433004 (.node 431369 (.leaf 429950) (.leaf 431369)) (.node 436709 (.leaf 433004) (.leaf 436709))) (.node 438944 (.node 438785 (.leaf 437999) (.leaf 438785)) (.node 439993 (.leaf 438944) (.node 440219 (.leaf 439993) (.leaf 440219))))))) (.node 463544 (.node 451634 (.node 443354 (.node 441419 (.node 441194 (.leaf 440699) (.leaf 441194)) (.node 442154 (.leaf 441419) (.leaf 442154))) (.node 446864 (.node 446414 (.leaf 443354) (.leaf 446414)) (.node 447584 (.leaf 446864) (.node 450749 (.leaf 447584) (.leaf 450749))))) (.node 456584 (.node 453959 (.node 451679 (.leaf 451634) (.leaf 451679)) (.node 454934 (.leaf 453959) (.leaf 454934))) (.node 459778 (.node 459614 (.leaf 456584) (.leaf 459614)) (.node 460394 (.leaf 459778) (.node 463154 (.leaf 460394) (.leaf 463154)))))) (.node 470249 (.node 464804 (.node 464219 (.node 463934 (.leaf 463544) (.leaf 463934)) (.node 464534 (.leaf 464219) (.leaf 464534))) (.node 466379 (.node 465419 (.leaf 464804) (.leaf 465419)) (.node 466919 (.leaf 466379) (.node 469955 (.leaf 466919) (.leaf 469955))))) (.node 474014 (.node 473099 (.node 471635 (.leaf 470249) (.leaf 471635)) (.node 473638 (.leaf 473099) (.leaf 473638))) (.node 474449 (.node 474239 (.leaf 474014) (.leaf 474239)) (.node 476474 (.leaf 474449) (.node 476729 (.leaf 476474) (.leaf 476729)))))))) (.node 504404 (.node 492659 (.node 484744 (.node 481679 (.node 480314 (.node 479654 (.leaf 479264) (.leaf 479654)) (.node 480995 (.leaf 480314) (.leaf 480995))) (.node 483509 (.node 482219 (.leaf 481679) (.leaf 482219)) (.node 484394 (.leaf 483509) (.node 484409 (.leaf 484394) (.leaf 484409))))) (.node 487439 (.node 485759 (.node 485669 (.leaf 484744) (.leaf 485669)) (.node 486719 (.leaf 485759) (.leaf 486719))) (.node 488129 (.node 487469 (.leaf 487439) (.leaf 487469)) (.node 491579 (.leaf 488129) (.node 491834 (.leaf 491579) (.leaf 491834)))))) (.node 500194 (.node 495959 (.node 493739 (.node 492779 (.leaf 492659) (.leaf 492779)) (.node 495185 (.leaf 493739) (.leaf 495185))) (.node 497879 (.node 496445 (.leaf 495959) (.leaf 496445)) (.node 498185 (.leaf 497879) (.node 499994 (.leaf 498185) (.leaf 499994))))) (.node 502303 (.node 501785 (.node 500699 (.leaf 500194) (.leaf 500699)) (.node 502289 (.leaf 501785) (.leaf 502289))) (.node 502904 (.node 502513 (.leaf 502303) (.leaf 502513)) (.node 503504 (.leaf 502904) (.node 504359 (.leaf 503504) (.leaf 504359))))))) (.node 522523 (.node 511214 (.node 505814 (.node 505294 (.node 504569 (.leaf 504404) (.leaf 504569)) (.node 505439 (.leaf 505294) (.leaf 505439))) (.node 506744 (.node 506669 (.leaf 505814) (.leaf 506669)) (.node 506849 (.leaf 506744) (.node 507989 (.leaf 506849) (.leaf 507989))))) (.node 518699 (.node 516224 (.node 515294 (.leaf 511214) (.leaf 515294)) (.node 517259 (.leaf 516224) (.leaf 517259))) (.node 519965 (.node 519344 (.leaf 518699) (.leaf 519344)) (.node 521429 (.leaf 519965) (.node 521804 (.leaf 521429) (.leaf 521804)))))) (.node 535364 (.node 527264 (.node 525995 (.node 524294 (.leaf 522523) (.leaf 524294)) (.node 526229 (.leaf 525995) (.leaf 526229))) (.node 528194 (.node 528125 (.leaf 527264) (.leaf 528125)) (.node 532859 (.leaf 528194) (.node 532934 (.leaf 532859) (.leaf 532934))))) (.node 536804 (.node 536015 (.node 535484 (.leaf 535364) (.leaf 535484)) (.node 536444 (.leaf 536015) (.leaf 536444))) (.node 538214 (.node 538154 (.leaf 536804) (.leaf 538154)) (.node 538334 (.leaf 538214) (.node 540014 (.leaf 538334) (.leaf 540014))))))))))) (.node 849059 (.node 718949 (.node 643469 (.node 618674 (.node 562454 (.node 553964 (.node 547889 (.node 546899 (.node 546599 (.leaf 545248) (.leaf 546599)) (.node 547754 (.leaf 546899) (.leaf 547754))) (.node 551584 (.node 549029 (.leaf 547889) (.leaf 549029)) (.node 552884 (.leaf 551584) (.leaf 552884)))) (.node 558149 (.node 557279 (.node 556874 (.leaf 553964) (.leaf 556874)) (.node 557894 (.leaf 557279) (.leaf 557894))) (.node 558914 (.node 558614 (.leaf 558149) (.leaf 558614)) (.node 559709 (.leaf 558914) (.node 562439 (.leaf 559709) (.leaf 562439)))))) (.node 613934 (.node 566984 (.node 566069 (.node 562559 (.leaf 562454) (.leaf 562559)) (.node 566869 (.leaf 566069) (.leaf 566869))) (.node 568004 (.node 567974 (.leaf 566984) (.leaf 567974)) (.node 569789 (.leaf 568004) (.node 569849 (.leaf 569789) (.leaf 569849))))) (.node 614954 (.node 614459 (.node 614054 (.leaf 613934) (.leaf 614054)) (.node 614669 (.leaf 614459) (.leaf 614669))) (.node 616844 (.node 615494 (.leaf 614954) (.leaf 615494)) (.node 617954 (.leaf 616844) (.node 618343 (.leaf 617954) (.leaf 618343))))))) (.node 634874 (.node 626269 (.node 624134 (.node 622634 (.node 619814 (.leaf 618674) (.leaf 619814)) (.node 622844 (.leaf 622634) (.leaf 622844))) (.node 624854 (.node 624719 (.leaf 624134) (.leaf 624719)) (.node 625469 (.leaf 624854) (.node 626009 (.leaf 625469) (.leaf 626009))))) (.node 629054 (.node 628319 (.node 627659 (.leaf 626269) (.leaf 627659)) (.node 628364 (.leaf 628319) (.leaf 628364))) (.node 629804 (.node 629399 (.leaf 629054) (.leaf 629399)) (.node 629959 (.leaf 629804) (.node 634814 (.leaf 629959) (.leaf 634814)))))) (.node 639164 (.node 637694 (.node 635129 (.node 634919 (.leaf 634874) (.leaf 634919)) (.node 635444 (.leaf 635129) (.leaf 635444))) (.node 638009 (.node 637814 (.leaf 637694) (.leaf 637814)) (.node 638384 (.leaf 638009) (.node 639134 (.leaf 638384) (.leaf 639134))))) (.node 640139 (.node 639644 (.node 639419 (.leaf 639164) (.leaf 639419)) (.node 639659 (.leaf 639644) (.leaf 639659))) (.node 642289 (.node 640634 (.leaf 640139) (.leaf 640634)) (.node 642329 (.leaf 642289) (.node 643334 (.leaf 642329) (.leaf 643334)))))))) (.node 685169 (.node 669499 (.node 662009 (.node 646619 (.node 645229 (.node 643979 (.leaf 643469) (.leaf 643979)) (.node 645539 (.leaf 645229) (.leaf 645539))) (.node 648119 (.node 647759 (.leaf 646619) (.leaf 647759)) (.node 654584 (.leaf 648119) (.node 654764 (.leaf 654584) (.leaf 654764))))) (.node 664699 (.node 662459 (.node 662039 (.leaf 662009) (.leaf 662039)) (.node 664514 (.leaf 662459) (.leaf 664514))) (.node 665444 (.node 665414 (.leaf 664699) (.leaf 665414)) (.node 666269 (.leaf 665444) (.node 668300 (.leaf 666269) (.leaf 668300)))))) (.node 681344 (.node 671249 (.node 669839 (.node 669539 (.leaf 669499) (.leaf 669539)) (.node 671054 (.leaf 669839) (.leaf 671054))) (.node 678509 (.node 674084 (.leaf 671249) (.leaf 674084)) (.node 680369 (.leaf 678509) (.node 681199 (.leaf 680369) (.leaf 681199))))) (.node 683009 (.node 682693 (.node 682679 (.leaf 681344) (.leaf 682679)) (.node 682955 (.leaf 682693) (.leaf 682955))) (.node 683729 (.node 683509 (.leaf 683009) (.leaf 683509)) (.node 683894 (.leaf 683729) (.node 684569 (.leaf 683894) (.leaf 684569))))))) (.node 699839 (.node 691139 (.node 688129 (.node 686924 (.node 686774 (.leaf 685169) (.leaf 686774)) (.node 687599 (.leaf 686924) (.leaf 687599))) (.node 689119 (.node 688994 (.leaf 688129) (.leaf 688994)) (.node 689909 (.leaf 689119) (.node 690269 (.leaf 689909) (.leaf 690269))))) (.node 696704 (.node 695834 (.node 691589 (.leaf 691139) (.leaf 691589)) (.node 695945 (.leaf 695834) (.leaf 695945))) (.node 697829 (.node 697064 (.leaf 696704) (.leaf 697064)) (.node 698309 (.leaf 697829) (.node 699794 (.leaf 698309) (.leaf 699794)))))) (.node 708179 (.node 704954 (.node 702899 (.node 700754 (.leaf 699839) (.leaf 700754)) (.node 703289 (.leaf 702899) (.leaf 703289))) (.node 707339 (.node 706964 (.leaf 704954) (.leaf 706964)) (.node 707384 (.leaf 707339) (.node 707744 (.leaf 707384) (.leaf 707744))))) (.node 711599 (.node 710354 (.node 708734 (.leaf 708179) (.leaf 708734)) (.node 711313 (.leaf 710354) (.leaf 711313))) (.node 715625 (.node 714884 (.leaf 711599) (.leaf 714884)) (.node 715844 (.leaf 715625) (.node 718244 (.leaf 715844) (.leaf 718244))))))))) (.node 772783 (.node 747809 (.node 730664 (.node 722504 (.node 721244 (.node 719099 (.node 718994 (.leaf 718949) (.leaf 718994)) (.node 719834 (.leaf 719099) (.leaf 719834))) (.node 721604 (.node 721424 (.leaf 721244) (.leaf 721424)) (.node 721679 (.leaf 721604) (.node 721934 (.leaf 721679) (.leaf 721934))))) (.node 724819 (.node 723179 (.node 722639 (.leaf 722504) (.leaf 722639)) (.node 723439 (.leaf 723179) (.leaf 723439))) (.node 727768 (.node 727019 (.leaf 724819) (.leaf 727019)) (.node 728549 (.leaf 727768) (.node 729959 (.leaf 728549) (.leaf 729959)))))) (.node 739559 (.node 738095 (.node 733409 (.node 733394 (.leaf 730664) (.leaf 733394)) (.node 736499 (.leaf 733409) (.leaf 736499))) (.node 738515 (.node 738404 (.leaf 738095) (.leaf 738404)) (.node 738869 (.leaf 738515) (.node 739364 (.leaf 738869) (.leaf 739364))))) (.node 743750 (.node 741673 (.node 741344 (.leaf 739559) (.leaf 741344)) (.node 742595 (.leaf 741673) (.leaf 742595))) (.node 746294 (.node 744109 (.leaf 743750) (.leaf 744109)) (.node 746405 (.leaf 746294) (.node 746869 (.leaf 746405) (.leaf 746869))))))) (.node 761459 (.node 755744 (.node 749234 (.node 749144 (.node 748919 (.leaf 747809) (.leaf 748919)) (.node 749204 (.leaf 749144) (.leaf 749204))) (.node 751505 (.node 749549 (.leaf 749234) (.leaf 749549)) (.node 752234 (.leaf 751505) (.node 752624 (.leaf 752234) (.leaf 752624))))) (.node 760229 (.node 759809 (.node 756914 (.leaf 755744) (.leaf 756914)) (.node 759875 (.leaf 759809) (.leaf 759875))) (.node 760700 (.node 760559 (.leaf 760229) (.leaf 760559)) (.node 760979 (.leaf 760700) (.node 761114 (.leaf 760979) (.leaf 761114)))))) (.node 767039 (.node 763424 (.node 762749 (.node 762089 (.leaf 761459) (.leaf 762089)) (.node 763010 (.leaf 762749) (.leaf 763010))) (.node 765404 (.node 764984 (.leaf 763424) (.leaf 764984)) (.node 765434 (.leaf 765404) (.node 766079 (.leaf 765434) (.leaf 766079))))) (.node 769289 (.node 767630 (.node 767204 (.leaf 767039) (.leaf 767204)) (.node 768620 (.leaf 767630) (.leaf 768620))) (.node 772514 (.node 771454 (.leaf 769289) (.leaf 771454)) (.node 772604 (.leaf 772514) (.node 772649 (.leaf 772604) (.leaf 772649)))))))) (.node 814739 (.node 791279 (.node 783688 (.node 777749 (.node 777073 (.node 773099 (.leaf 772783) (.leaf 773099)) (.node 777344 (.leaf 777073) (.leaf 777344))) (.node 781394 (.node 778499 (.leaf 777749) (.leaf 778499)) (.node 782159 (.leaf 781394) (.node 782594 (.leaf 782159) (.leaf 782594))))) (.node 789163 (.node 785999 (.node 783853 (.leaf 783688) (.leaf 783853)) (.node 787769 (.leaf 785999) (.leaf 787769))) (.node 790679 (.node 789764 (.leaf 789163) (.leaf 789764)) (.node 790768 (.leaf 790679) (.node 791084 (.leaf 790768) (.leaf 791084)))))) (.node 805813 (.node 801299 (.node 797579 (.node 796334 (.leaf 791279) (.leaf 796334)) (.node 798914 (.leaf 797579) (.leaf 798914))) (.node 802604 (.node 802544 (.leaf 801299) (.leaf 802544)) (.node 802859 (.leaf 802604) (.node 803489 (.leaf 802859) (.leaf 803489))))) (.node 810419 (.node 808244 (.node 807754 (.leaf 805813) (.leaf 807754)) (.node 809864 (.leaf 808244) (.leaf 809864))) (.node 812624 (.node 812354 (.leaf 810419) (.leaf 812354)) (.node 812789 (.leaf 812624) (.node 814379 (.leaf 812789) (.leaf 814379))))))) (.node 840598 (.node 826370 (.node 820634 (.node 818549 (.node 817859 (.leaf 814739) (.leaf 817859)) (.node 819764 (.leaf 818549) (.leaf 819764))) (.node 823289 (.node 822854 (.leaf 820634) (.leaf 822854)) (.node 823394 (.leaf 823289) (.node 824428 (.leaf 823394) (.leaf 824428))))) (.node 830399 (.node 829768 (.node 826738 (.leaf 826370) (.leaf 826738)) (.node 829919 (.leaf 829768) (.leaf 829919))) (.node 833684 (.node 831358 (.leaf 830399) (.leaf 831358)) (.node 834119 (.leaf 833684) (.node 837734 (.leaf 834119) (.leaf 837734)))))) (.node 844199 (.node 841544 (.node 841244 (.node 840734 (.leaf 840598) (.leaf 840734)) (.node 841520 (.leaf 841244) (.leaf 841520))) (.node 842879 (.node 841589 (.leaf 841544) (.leaf 841589)) (.node 843299 (.leaf 842879) (.node 843359 (.leaf 843299) (.leaf 843359))))) (.node 846554 (.node 844859 (.node 844723 (.leaf 844199) (.leaf 844723)) (.node 846344 (.leaf 844859) (.leaf 846344))) (.node 847544 (.node 847259 (.leaf 846554) (.leaf 847259)) (.node 847754 (.leaf 847544) (.node 848594 (.leaf 847754) (.leaf 848594)))))))))) (.node 1032269 (.node 950459 (.node 921410 (.node 888854 (.node 871784 (.node 859394 (.node 851939 (.node 849839 (.leaf 849059) (.leaf 849839)) (.node 854674 (.leaf 851939) (.leaf 854674))) (.node 866174 (.node 865049 (.leaf 859394) (.leaf 865049)) (.node 867179 (.leaf 866174) (.node 867284 (.leaf 867179) (.leaf 867284))))) (.node 882584 (.node 878054 (.node 877559 (.leaf 871784) (.leaf 877559)) (.node 881509 (.leaf 878054) (.leaf 881509))) (.node 885289 (.node 883624 (.leaf 882584) (.leaf 883624)) (.node 886454 (.leaf 885289) (.node 888688 (.leaf 886454) (.leaf 888688)))))) (.node 910754 (.node 893234 (.node 892624 (.node 889589 (.leaf 888854) (.leaf 889589)) (.node 892694 (.leaf 892624) (.leaf 892694))) (.node 902744 (.node 896039 (.leaf 893234) (.leaf 896039)) (.node 906754 (.leaf 902744) (.node 907724 (.leaf 906754) (.leaf 907724))))) (.node 914354 (.node 911915 (.node 911159 (.leaf 910754) (.leaf 911159)) (.node 911999 (.leaf 911915) (.leaf 911999))) (.node 914984 (.node 914645 (.leaf 914354) (.leaf 914645)) (.node 915524 (.leaf 914984) (.node 915704 (.leaf 915524) (.leaf 915704))))))) (.node 932894 (.node 926474 (.node 923654 (.node 922094 (.node 921884 (.leaf 921410) (.leaf 921884)) (.node 923009 (.leaf 922094) (.leaf 923009))) (.node 924329 (.node 923669 (.leaf 923654) (.leaf 923669)) (.node 924794 (.leaf 924329) (.node 926069 (.leaf 924794) (.leaf 926069))))) (.node 930673 (.node 927178 (.node 926834 (.leaf 926474) (.leaf 926834)) (.node 927508 (.leaf 927178) (.leaf 927508))) (.node 931379 (.node 931214 (.leaf 930673) (.leaf 931214)) (.node 931739 (.leaf 931379) (.node 932405 (.leaf 931739) (.leaf 932405)))))) (.node 942644 (.node 935669 (.node 934334 (.node 933674 (.leaf 932894) (.leaf 933674)) (.node 935405 (.leaf 934334) (.leaf 935405))) (.node 937250 (.node 936434 (.leaf 935669) (.leaf 936434)) (.node 940169 (.leaf 937250) (.node 941399 (.leaf 940169) (.leaf 941399))))) (.node 944114 (.node 944069 (.node 944054 (.leaf 942644) (.leaf 944054)) (.node 944099 (.leaf 944069) (.leaf 944099))) (.node 944399 (.node 944189 (.leaf 944114) (.leaf 944189)) (.node 946364 (.leaf 944399) (.node 948839 (.leaf 946364) (.leaf 948839)))))))) (.node 991844 (.node 970364 (.node 962345 (.node 954089 (.node 951209 (.node 950789 (.leaf 950459) (.leaf 950789)) (.node 952934 (.leaf 951209) (.leaf 952934))) (.node 959309 (.node 955769 (.leaf 954089) (.leaf 955769)) (.node 960629 (.leaf 959309) (.node 961709 (.leaf 960629) (.leaf 961709))))) (.node 968249 (.node 966104 (.node 963524 (.leaf 962345) (.leaf 963524)) (.node 967064 (.leaf 966104) (.leaf 967064))) (.node 968819 (.node 968789 (.leaf 968249) (.leaf 968789)) (.node 969989 (.leaf 968819) (.node 970154 (.leaf 969989) (.leaf 970154)))))) (.node 977189 (.node 973439 (.node 971504 (.node 970769 (.leaf 970364) (.leaf 970769)) (.node 971594 (.leaf 971504) (.leaf 971594))) (.node 973664 (.node 973649 (.leaf 973439) (.leaf 973649)) (.node 975509 (.leaf 973664) (.node 976424 (.leaf 975509) (.leaf 976424))))) (.node 981194 (.node 980669 (.node 977249 (.leaf 977189) (.leaf 977249)) (.node 980924 (.leaf 980669) (.leaf 980924))) (.node 982214 (.node 981239 (.leaf 981194) (.leaf 981239)) (.node 990854 (.leaf 982214) (.node 991514 (.leaf 990854) (.leaf 991514))))))) (.node 1010899 (.node 1000829 (.node 995099 (.node 993794 (.node 992249 (.leaf 991844) (.leaf 992249)) (.node 994364 (.leaf 993794) (.leaf 994364))) (.node 996224 (.node 995825 (.leaf 995099) (.leaf 995825)) (.node 996539 (.leaf 996224) (.node 1000109 (.leaf 996539) (.leaf 1000109))))) (.node 1004834 (.node 1002920 (.node 1000978 (.leaf 1000829) (.leaf 1000978)) (.node 1004480 (.leaf 1002920) (.leaf 1004480))) (.node 1007744 (.node 1006934 (.leaf 1004834) (.leaf 1006934)) (.node 1007789 (.leaf 1007744) (.node 1010015 (.leaf 1007789) (.leaf 1010015)))))) (.node 1015784 (.node 1011719 (.node 1011569 (.node 1011539 (.leaf 1010899) (.leaf 1011539)) (.node 1011659 (.leaf 1011569) (.leaf 1011659))) (.node 1012964 (.node 1012304 (.leaf 1011719) (.leaf 1012304)) (.node 1014224 (.leaf 1012964) (.node 1014494 (.leaf 1014224) (.leaf 1014494))))) (.node 1024349 (.node 1022225 (.node 1017193 (.leaf 1015784) (.leaf 1017193)) (.node 1023020 (.leaf 1022225) (.leaf 1023020))) (.node 1026224 (.node 1024739 (.leaf 1024349) (.leaf 1024739)) (.node 1026569 (.leaf 1026224) (.node 1030544 (.leaf 1026569) (.leaf 1030544))))))))) (.node 1118099 (.node 1075199 (.node 1052675 (.node 1046969 (.node 1036664 (.node 1032734 (.node 1032449 (.leaf 1032269) (.leaf 1032449)) (.node 1036334 (.leaf 1032734) (.leaf 1036334))) (.node 1043054 (.node 1042363 (.leaf 1036664) (.leaf 1042363)) (.node 1045169 (.leaf 1043054) (.node 1045799 (.leaf 1045169) (.leaf 1045799))))) (.node 1051379 (.node 1047644 (.node 1047284 (.leaf 1046969) (.leaf 1047284)) (.node 1048709 (.leaf 1047644) (.leaf 1048709))) (.node 1051709 (.node 1051619 (.leaf 1051379) (.leaf 1051619)) (.node 1051799 (.leaf 1051709) (.node 1052039 (.leaf 1051799) (.leaf 1052039)))))) (.node 1066394 (.node 1056734 (.node 1056554 (.node 1056239 (.leaf 1052675) (.leaf 1056239)) (.node 1056599 (.leaf 1056554) (.leaf 1056599))) (.node 1058699 (.node 1058009 (.leaf 1056734) (.leaf 1058009)) (.node 1062179 (.leaf 1058699) (.node 1066370 (.leaf 1062179) (.leaf 1066370))))) (.node 1072964 (.node 1066679 (.node 1066648 (.leaf 1066394) (.leaf 1066648)) (.node 1066964 (.leaf 1066679) (.leaf 1066964))) (.node 1074359 (.node 1073210 (.leaf 1072964) (.leaf 1073210)) (.node 1074464 (.leaf 1074359) (.node 1075184 (.leaf 1074464) (.leaf 1075184))))))) (.node 1098059 (.node 1088144 (.node 1081430 (.node 1076429 (.node 1076399 (.leaf 1075199) (.leaf 1076399)) (.node 1077389 (.leaf 1076429) (.leaf 1077389))) (.node 1084430 (.node 1084139 (.leaf 1081430) (.leaf 1084139)) (.node 1085999 (.leaf 1084430) (.node 1087904 (.leaf 1085999) (.leaf 1087904))))) (.node 1093229 (.node 1090289 (.node 1089929 (.leaf 1088144) (.leaf 1089929)) (.node 1092209 (.leaf 1090289) (.leaf 1092209))) (.node 1095299 (.node 1094524 (.leaf 1093229) (.leaf 1094524)) (.node 1096423 (.leaf 1095299) (.node 1097369 (.leaf 1096423) (.leaf 1097369)))))) (.node 1111484 (.node 1102979 (.node 1099814 (.node 1098194 (.leaf 1098059) (.leaf 1098194)) (.node 1102754 (.leaf 1099814) (.leaf 1102754))) (.node 1107089 (.node 1107014 (.leaf 1102979) (.leaf 1107014)) (.node 1108769 (.leaf 1107089) (.node 1108784 (.leaf 1108769) (.leaf 1108784))))) (.node 1115954 (.node 1114439 (.node 1113569 (.leaf 1111484) (.leaf 1113569)) (.node 1114724 (.leaf 1114439) (.leaf 1114724))) (.node 1117184 (.node 1116674 (.leaf 1115954) (.leaf 1116674)) (.node 1117424 (.leaf 1117184) (.node 1118069 (.leaf 1117424) (.leaf 1118069)))))))) (.node 1151084 (.node 1138199 (.node 1128569 (.node 1123279 (.node 1119584 (.node 1118444 (.leaf 1118099) (.leaf 1118444)) (.node 1122328 (.leaf 1119584) (.leaf 1122328))) (.node 1127024 (.node 1126708 (.leaf 1123279) (.leaf 1126708)) (.node 1127054 (.leaf 1127024) (.node 1127429 (.leaf 1127054) (.leaf 1127429))))) (.node 1135019 (.node 1132474 (.node 1129804 (.leaf 1128569) (.leaf 1129804)) (.node 1132874 (.leaf 1132474) (.leaf 1132874))) (.node 1136174 (.node 1136114 (.leaf 1135019) (.leaf 1136114)) (.node 1136279 (.leaf 1136174) (.node 1137103 (.leaf 1136279) (.leaf 1137103)))))) (.node 1145969 (.node 1140200 (.node 1139699 (.node 1138979 (.leaf 1138199) (.leaf 1138979)) (.node 1139744 (.leaf 1139699) (.leaf 1139744))) (.node 1143539 (.node 1140304 (.leaf 1140200) (.leaf 1140304)) (.node 1143854 (.leaf 1143539) (.node 1144244 (.leaf 1143854) (.leaf 1144244))))) (.node 1148099 (.node 1146629 (.node 1146404 (.leaf 1145969) (.leaf 1146404)) (.node 1146659 (.leaf 1146629) (.leaf 1146659))) (.node 1148879 (.node 1148158 (.leaf 1148099) (.leaf 1148158)) (.node 1149305 (.leaf 1148879) (.node 1149494 (.leaf 1149305) (.leaf 1149494))))))) (.node 1170284 (.node 1160339 (.node 1154639 (.node 1153814 (.node 1153109 (.leaf 1151084) (.leaf 1153109)) (.node 1154249 (.leaf 1153814) (.leaf 1154249))) (.node 1157849 (.node 1157369 (.leaf 1154639) (.leaf 1157369)) (.node 1158839 (.leaf 1157849) (.node 1159589 (.leaf 1158839) (.leaf 1159589))))) (.node 1163204 (.node 1162994 (.node 1162859 (.leaf 1160339) (.leaf 1162859)) (.node 1163189 (.leaf 1162994) (.leaf 1163189))) (.node 1167194 (.node 1166489 (.leaf 1163204) (.leaf 1166489)) (.node 1169294 (.leaf 1167194) (.node 1169669 (.leaf 1169294) (.leaf 1169669)))))) (.node 1177528 (.node 1172354 (.node 1171394 (.node 1171034 (.leaf 1170284) (.leaf 1171034)) (.node 1171469 (.leaf 1171394) (.leaf 1171469))) (.node 1173299 (.node 1172444 (.leaf 1172354) (.leaf 1172444)) (.node 1176014 (.leaf 1173299) (.node 1177514 (.leaf 1176014) (.leaf 1177514))))) (.node 1178954 (.node 1178413 (.node 1177799 (.leaf 1177528) (.leaf 1177799)) (.node 1178849 (.leaf 1178413) (.leaf 1178849))) (.node 1180079 (.node 1179704 (.leaf 1178954) (.leaf 1179704)) (.node 1180409 (.leaf 1180079) (.node 1181069 (.leaf 1180409) (.leaf 1181069))))))))))))

private def t34 : NTree :=
  (.node 533234 (.node 194924 (.node 105328 (.node 69089 (.node 54499 (.node 53119 (.leaf 43579) (.leaf 53119)) (.node 58114 (.leaf 54499) (.leaf 58114))) (.node 81409 (.node 73904 (.leaf 69089) (.leaf 73904)) (.node 95029 (.leaf 81409) (.node 99043 (.leaf 95029) (.leaf 99043))))) (.node 140324 (.node 131299 (.node 116144 (.leaf 105328) (.leaf 116144)) (.node 139633 (.leaf 131299) (.leaf 139633))) (.node 168943 (.node 149954 (.leaf 140324) (.leaf 149954)) (.node 171199 (.leaf 168943) (.node 173323 (.leaf 171199) (.leaf 173323)))))) (.node 337444 (.node 212053 (.node 195163 (.node 194939 (.leaf 194924) (.leaf 194939)) (.node 202393 (.leaf 195163) (.leaf 202393))) (.node 270734 (.node 234434 (.leaf 212053) (.leaf 234434)) (.node 299909 (.leaf 270734) (.node 320473 (.leaf 299909) (.leaf 320473))))) (.node 418483 (.node 379864 (.node 341624 (.leaf 337444) (.leaf 341624)) (.node 410218 (.leaf 379864) (.leaf 410218))) (.node 463745 (.node 426253 (.leaf 418483) (.leaf 426253)) (.node 471014 (.leaf 463745) (.node 498199 (.leaf 471014) (.leaf 498199))))))) (.node 850019 (.node 687344 (.node 551914 (.node 544115 (.node 540808 (.leaf 533234) (.leaf 540808)) (.node 546748 (.leaf 544115) (.leaf 546748))) (.node 651478 (.node 640574 (.leaf 551914) (.leaf 640574)) (.node 663028 (.leaf 651478) (.node 687254 (.leaf 663028) (.leaf 687254))))) (.node 740309 (.node 725278 (.node 710869 (.leaf 687344) (.leaf 710869)) (.node 726314 (.leaf 725278) (.leaf 726314))) (.node 783643 (.node 761053 (.leaf 740309) (.leaf 761053)) (.node 811049 (.leaf 783643) (.node 842689 (.leaf 811049) (.leaf 842689)))))) (.node 1014884 (.node 939769 (.node 925174 (.node 874759 (.leaf 850019) (.leaf 874759)) (.node 933464 (.leaf 925174) (.leaf 933464))) (.node 948403 (.node 942029 (.leaf 939769) (.leaf 942029)) (.node 977599 (.leaf 948403) (.node 983278 (.leaf 977599) (.leaf 983278))))) (.node 1073944 (.node 1040638 (.node 1037219 (.leaf 1014884) (.leaf 1037219)) (.node 1048849 (.leaf 1040638) (.node 1049848 (.leaf 1048849) (.leaf 1049848)))) (.node 1107224 (.node 1075619 (.leaf 1073944) (.leaf 1075619)) (.node 1115728 (.leaf 1107224) (.node 1118765 (.leaf 1115728) (.leaf 1118765))))))))

private def t35 : NTree :=
  (.node 266306 (.node 129911 (.node 77456 (.node 62645 (.node 54335 (.leaf 43415) (.leaf 54335)) (.node 66800 (.leaf 62645) (.node 69950 (.leaf 66800) (.leaf 69950)))) (.node 90386 (.node 78635 (.leaf 77456) (.leaf 78635)) (.node 93950 (.leaf 90386) (.node 127451 (.leaf 93950) (.leaf 127451))))) (.node 157286 (.node 139916 (.node 135761 (.leaf 129911) (.leaf 135761)) (.node 151751 (.leaf 139916) (.node 155720 (.leaf 151751) (.leaf 155720)))) (.node 228836 (.node 169430 (.leaf 157286) (.leaf 169430)) (.node 246965 (.leaf 228836) (.node 257885 (.leaf 246965) (.leaf 257885)))))) (.node 558686 (.node 383735 (.node 307046 (.node 289271 (.leaf 266306) (.leaf 289271)) (.node 311456 (.leaf 307046) (.node 364190 (.leaf 311456) (.leaf 364190)))) (.node 441275 (.node 388541 (.leaf 383735) (.leaf 388541)) (.node 470021 (.leaf 441275) (.node 515111 (.leaf 470021) (.leaf 515111))))) (.node 894245 (.node 708176 (.node 633011 (.leaf 558686) (.leaf 633011)) (.node 828401 (.leaf 708176) (.node 886151 (.leaf 828401) (.leaf 886151)))) (.node 1078256 (.node 1005140 (.leaf 894245) (.node 1040840 (.leaf 1005140) (.leaf 1040840))) (.node 1129985 (.leaf 1078256) (.node 1152146 (.leaf 1129985) (.leaf 1152146)))))))

private def t36 : NTree :=
  (.node 439055 (.node 251785 (.node 150395 (.node 100130 (.node 70475 (.node 59315 (.leaf 46615) (.node 68080 (.leaf 59315) (.leaf 68080))) (.node 89345 (.node 87370 (.leaf 70475) (.leaf 87370)) (.node 98005 (.leaf 89345) (.leaf 98005)))) (.node 134855 (.node 132425 (.node 118675 (.leaf 100130) (.leaf 118675)) (.node 134195 (.leaf 132425) (.leaf 134195))) (.node 139340 (.node 137630 (.leaf 134855) (.leaf 137630)) (.node 149735 (.leaf 139340) (.leaf 149735))))) (.node 173705 (.node 158320 (.node 156995 (.node 156335 (.leaf 150395) (.leaf 156335)) (.node 157160 (.leaf 156995) (.leaf 157160))) (.node 161155 (.node 158695 (.leaf 158320) (.leaf 158695)) (.node 173170 (.leaf 161155) (.leaf 173170)))) (.node 228310 (.node 198580 (.node 176075 (.leaf 173705) (.leaf 176075)) (.node 201955 (.leaf 198580) (.leaf 201955))) (.node 247580 (.node 232145 (.leaf 228310) (.leaf 232145)) (.node 250940 (.leaf 247580) (.leaf 250940)))))) (.node 309650 (.node 290315 (.node 275515 (.node 267545 (.node 251845 (.leaf 251785) (.leaf 251845)) (.node 270830 (.leaf 267545) (.leaf 270830))) (.node 284710 (.node 282395 (.leaf 275515) (.leaf 282395)) (.node 288230 (.leaf 284710) (.leaf 288230)))) (.node 294725 (.node 292475 (.node 291145 (.leaf 290315) (.leaf 291145)) (.node 294560 (.leaf 292475) (.leaf 294560))) (.node 298880 (.node 297575 (.leaf 294725) (.leaf 297575)) (.node 302840 (.leaf 298880) (.leaf 302840))))) (.node 375310 (.node 334045 (.node 316795 (.node 311810 (.leaf 309650) (.leaf 311810)) (.node 318275 (.leaf 316795) (.leaf 318275))) (.node 348245 (.node 336460 (.leaf 334045) (.leaf 336460)) (.node 374960 (.leaf 348245) (.leaf 374960)))) (.node 425900 (.node 389815 (.node 381665 (.leaf 375310) (.leaf 381665)) (.node 404660 (.leaf 389815) (.leaf 404660))) (.node 434860 (.node 431140 (.leaf 425900) (.leaf 431140)) (.node 437815 (.leaf 434860) (.leaf 437815))))))) (.node 756355 (.node 568990 (.node 524755 (.node 491950 (.node 464890 (.leaf 439055) (.node 482240 (.leaf 464890) (.leaf 482240))) (.node 508030 (.node 504950 (.leaf 491950) (.leaf 504950)) (.node 518350 (.leaf 508030) (.leaf 518350)))) (.node 540950 (.node 525940 (.node 525280 (.leaf 524755) (.leaf 525280)) (.node 526925 (.leaf 525940) (.leaf 526925))) (.node 554585 (.node 543650 (.leaf 540950) (.leaf 543650)) (.node 560750 (.leaf 554585) (.leaf 560750))))) (.node 736270 (.node 657770 (.node 649190 (.node 643090 (.leaf 568990) (.leaf 643090)) (.node 656920 (.leaf 649190) (.leaf 656920))) (.node 726910 (.node 715685 (.leaf 657770) (.leaf 715685)) (.node 726940 (.leaf 726910) (.leaf 726940)))) (.node 749200 (.node 739450 (.node 738520 (.leaf 736270) (.leaf 738520)) (.node 742690 (.leaf 739450) (.leaf 742690))) (.node 751330 (.node 750505 (.leaf 749200) (.leaf 750505)) (.node 755665 (.leaf 751330) (.leaf 755665)))))) (.node 964670 (.node 846695 (.node 770620 (.node 764170 (.node 757180 (.leaf 756355) (.leaf 757180)) (.node 766375 (.leaf 764170) (.leaf 766375))) (.node 833890 (.node 783335 (.leaf 770620) (.leaf 783335)) (.node 842345 (.leaf 833890) (.leaf 842345)))) (.node 931400 (.node 871085 (.node 861715 (.leaf 846695) (.leaf 861715)) (.node 911995 (.leaf 871085) (.leaf 911995))) (.node 962860 (.node 934475 (.leaf 931400) (.leaf 934475)) (.node 964090 (.leaf 962860) (.leaf 964090))))) (.node 1076330 (.node 991730 (.node 983980 (.node 975905 (.leaf 964670) (.leaf 975905)) (.node 989530 (.leaf 983980) (.leaf 989530))) (.node 1017380 (.node 996125 (.leaf 991730) (.leaf 996125)) (.node 1033315 (.leaf 1017380) (.leaf 1033315)))) (.node 1153100 (.node 1091060 (.node 1078240 (.leaf 1076330) (.leaf 1078240)) (.node 1099205 (.leaf 1091060) (.leaf 1099205))) (.node 1176740 (.node 1173620 (.leaf 1153100) (.leaf 1173620)) (.node 1176995 (.leaf 1176740) (.leaf 1176995))))))))

private def t38 : NTree :=
  (.node 731140 (.node 527380 (.node 360085 (.node 310525 (.leaf 158500) (.node 323635 (.leaf 310525) (.leaf 323635))) (.node 396355 (.leaf 360085) (.node 473785 (.leaf 396355) (.leaf 473785)))) (.node 690520 (.node 532645 (.leaf 527380) (.node 628195 (.leaf 532645) (.leaf 628195))) (.node 697435 (.node 696425 (.leaf 690520) (.leaf 696425)) (.node 724585 (.leaf 697435) (.leaf 724585))))) (.node 1098010 (.node 860050 (.node 763420 (.leaf 731140) (.node 806215 (.leaf 763420) (.leaf 806215))) (.node 910165 (.node 862880 (.leaf 860050) (.leaf 862880)) (.node 990820 (.leaf 910165) (.leaf 990820)))) (.node 1118995 (.node 1107370 (.leaf 1098010) (.node 1110490 (.leaf 1107370) (.leaf 1110490))) (.node 1139935 (.node 1123090 (.leaf 1118995) (.leaf 1123090)) (.node 1151440 (.leaf 1139935) (.leaf 1151440))))))

private def t39 : NTree :=
  (.node 827954 (.node 489014 (.node 244424 (.node 122129 (.leaf 117044) (.leaf 122129)) (.node 369464 (.leaf 244424) (.node 423014 (.leaf 369464) (.leaf 423014)))) (.node 648314 (.node 514769 (.leaf 489014) (.node 566144 (.leaf 514769) (.leaf 566144))) (.node 774329 (.leaf 648314) (.node 781994 (.leaf 774329) (.leaf 781994))))) (.node 1132454 (.node 984464 (.node 978029 (.leaf 827954) (.leaf 978029)) (.node 1029539 (.leaf 984464) (.node 1083179 (.leaf 1029539) (.leaf 1083179)))) (.node 1157114 (.node 1144514 (.leaf 1132454) (.node 1148054 (.leaf 1144514) (.leaf 1148054))) (.node 1168574 (.leaf 1157114) (.node 1175234 (.leaf 1168574) (.leaf 1175234))))))

private def t40 : NTree :=
  (.node 660329 (.node 270884 (.node 179519 (.node 148604 (.node 55649 (.node 52004 (.leaf 46814) (.leaf 52004)) (.node 73229 (.leaf 55649) (.node 147074 (.leaf 73229) (.leaf 147074)))) (.node 165478 (.node 152219 (.leaf 148604) (.leaf 152219)) (.node 171823 (.leaf 165478) (.node 177914 (.leaf 171823) (.leaf 177914))))) (.node 193258 (.node 184723 (.node 184708 (.leaf 179519) (.leaf 184708)) (.node 186943 (.leaf 184723) (.node 190829 (.leaf 186943) (.leaf 190829)))) (.node 197608 (.node 195478 (.leaf 193258) (.leaf 195478)) (.node 199783 (.leaf 197608) (.node 261319 (.leaf 199783) (.leaf 261319)))))) (.node 495134 (.node 356375 (.node 319468 (.node 294314 (.leaf 270884) (.leaf 294314)) (.node 349909 (.leaf 319468) (.node 350323 (.leaf 349909) (.leaf 350323)))) (.node 422098 (.node 381344 (.leaf 356375) (.leaf 381344)) (.node 423859 (.leaf 422098) (.node 493334 (.leaf 423859) (.leaf 493334))))) (.node 547499 (.node 526708 (.node 497549 (.leaf 495134) (.leaf 497549)) (.node 532573 (.leaf 526708) (.node 543914 (.leaf 532573) (.leaf 543914)))) (.node 568949 (.node 568903 (.leaf 547499) (.leaf 568903)) (.node 640774 (.leaf 568949) (.node 656084 (.leaf 640774) (.leaf 656084))))))) (.node 1041674 (.node 900734 (.node 803609 (.node 686279 (.node 679904 (.leaf 660329) (.leaf 679904)) (.node 725234 (.leaf 686279) (.node 745063 (.leaf 725234) (.leaf 745063)))) (.node 838514 (.node 819344 (.leaf 803609) (.leaf 819344)) (.node 851114 (.leaf 838514) (.node 899494 (.leaf 851114) (.leaf 899494))))) (.node 1016504 (.node 930899 (.node 913709 (.leaf 900734) (.leaf 913709)) (.node 994874 (.leaf 930899) (.node 1009049 (.leaf 994874) (.leaf 1009049)))) (.node 1031024 (.node 1027424 (.leaf 1016504) (.leaf 1027424)) (.node 1036019 (.leaf 1031024) (.node 1041538 (.leaf 1036019) (.leaf 1041538)))))) (.node 1140209 (.node 1094399 (.node 1067924 (.node 1066724 (.leaf 1041674) (.leaf 1066724)) (.node 1069789 (.leaf 1067924) (.node 1077749 (.leaf 1069789) (.leaf 1077749)))) (.node 1103459 (.node 1102859 (.leaf 1094399) (.leaf 1102859)) (.node 1128749 (.leaf 1103459) (.node 1138064 (.leaf 1128749) (.leaf 1138064))))) (.node 1167074 (.node 1154564 (.node 1146179 (.leaf 1140209) (.leaf 1146179)) (.node 1158704 (.leaf 1154564) (.node 1163954 (.leaf 1158704) (.leaf 1163954)))) (.node 1177409 (.node 1170299 (.leaf 1167074) (.node 1172924 (.leaf 1170299) (.leaf 1172924))) (.node 1178579 (.leaf 1177409) (.node 1181780 (.leaf 1178579) (.leaf 1181780))))))))

private def t41 : NTree :=
  (.node 179546 (.node 146156 (.node 131096 (.node 128966 (.leaf 124736) (.leaf 128966)) (.node 137501 (.leaf 131096) (.leaf 137501))) (.node 152576 (.node 148241 (.leaf 146156) (.leaf 148241)) (.node 156896 (.leaf 152576) (.node 161081 (.leaf 156896) (.leaf 161081))))) (.node 332930 (.node 213041 (.node 190400 (.leaf 179546) (.leaf 190400)) (.node 322931 (.leaf 213041) (.leaf 322931))) (.node 773051 (.node 370841 (.leaf 332930) (.leaf 370841)) (.node 1049150 (.leaf 773051) (.node 1049426 (.leaf 1049150) (.leaf 1049426))))))

private def t42 : NTree :=
  (.node 837799 (.node 523109 (.node 189194 (.leaf 57284) (.leaf 189194)) (.node 685544 (.leaf 523109) (.node 830969 (.leaf 685544) (.leaf 830969)))) (.node 937069 (.node 890578 (.leaf 837799) (.node 912269 (.leaf 890578) (.leaf 912269))) (.node 954839 (.leaf 937069) (.node 1025549 (.leaf 954839) (.leaf 1025549)))))

private def t44 : NTree :=
  (.node 1041890 (.node 319585 (.node 175045 (.node 159470 (.leaf 65980) (.leaf 159470)) (.node 190025 (.leaf 175045) (.leaf 190025))) (.node 493600 (.node 433930 (.leaf 319585) (.leaf 433930)) (.node 728125 (.leaf 493600) (.node 913090 (.leaf 728125) (.leaf 913090))))) (.node 1119385 (.node 1115110 (.node 1113055 (.leaf 1041890) (.leaf 1113055)) (.node 1117300 (.leaf 1115110) (.leaf 1117300))) (.node 1128055 (.node 1125850 (.leaf 1119385) (.leaf 1125850)) (.node 1132330 (.leaf 1128055) (.node 1140880 (.leaf 1132330) (.leaf 1140880))))))

private def t45 : NTree :=
  (.node 1160354 (.node 291554 (.node 106589 (.leaf 71279) (.node 144704 (.leaf 106589) (.leaf 144704))) (.node 1147499 (.node 623864 (.leaf 291554) (.leaf 623864)) (.node 1156049 (.leaf 1147499) (.leaf 1156049)))) (.node 1171124 (.node 1164614 (.leaf 1160354) (.node 1168889 (.leaf 1164614) (.leaf 1168889))) (.node 1177574 (.node 1173254 (.leaf 1171124) (.leaf 1173254)) (.node 1179734 (.leaf 1177574) (.leaf 1179734)))))

private def t46 : NTree :=
  (.node 1137235 (.leaf 113290) (.leaf 1137235))

private def t48 : NTree :=
  (.node 630229 (.node 338209 (.node 221159 (.node 131563 (.node 110189 (.node 74699 (.leaf 56654) (.node 85213 (.leaf 74699) (.leaf 85213))) (.node 129658 (.leaf 110189) (.node 131068 (.leaf 129658) (.leaf 131068)))) (.node 162418 (.node 149399 (.leaf 131563) (.node 156374 (.leaf 149399) (.leaf 156374))) (.node 211408 (.node 209524 (.leaf 162418) (.leaf 209524)) (.node 216899 (.leaf 211408) (.leaf 216899))))) (.node 303049 (.node 256949 (.node 244229 (.leaf 221159) (.node 248624 (.leaf 244229) (.leaf 248624))) (.node 261344 (.node 259760 (.leaf 256949) (.leaf 259760)) (.node 298964 (.leaf 261344) (.leaf 298964)))) (.node 329129 (.node 304453 (.leaf 303049) (.node 312749 (.leaf 304453) (.leaf 312749))) (.node 330050 (.node 329404 (.leaf 329129) (.leaf 329404)) (.node 333163 (.leaf 330050) (.leaf 333163)))))) (.node 463963 (.node 410279 (.node 362774 (.node 342784 (.leaf 338209) (.node 348449 (.leaf 342784) (.leaf 348449))) (.node 375694 (.node 375629 (.leaf 362774) (.leaf 375629)) (.node 394219 (.leaf 375694) (.leaf 394219)))) (.node 439934 (.node 432823 (.leaf 410279) (.node 438763 (.leaf 432823) (.leaf 438763))) (.node 458638 (.node 447109 (.leaf 439934) (.leaf 447109)) (.node 459949 (.leaf 458638) (.leaf 459949))))) (.node 511724 (.node 487483 (.node 471694 (.leaf 463963) (.node 485384 (.leaf 471694) (.leaf 485384))) (.node 492388 (.node 488624 (.leaf 487483) (.leaf 488624)) (.node 502903 (.leaf 492388) (.leaf 502903)))) (.node 554819 (.node 517499 (.leaf 511724) (.node 551624 (.leaf 517499) (.leaf 551624))) (.node 613729 (.node 563444 (.leaf 554819) (.leaf 563444)) (.node 625664 (.leaf 613729) (.leaf 625664))))))) (.node 845119 (.node 737099 (.node 677639 (.node 670759 (.node 634144 (.leaf 630229) (.node 640829 (.leaf 634144) (.leaf 640829))) (.node 676474 (.leaf 670759) (.node 677090 (.leaf 676474) (.leaf 677090)))) (.node 698765 (.node 678688 (.leaf 677639) (.node 692098 (.leaf 678688) (.leaf 692098))) (.node 701159 (.node 699044 (.leaf 698765) (.leaf 699044)) (.node 727694 (.leaf 701159) (.leaf 727694))))) (.node 777184 (.node 760273 (.node 742828 (.leaf 737099) (.node 748954 (.leaf 742828) (.leaf 748954))) (.node 764099 (.node 763828 (.leaf 760273) (.leaf 763828)) (.node 765148 (.leaf 764099) (.leaf 765148)))) (.node 801379 (.node 792679 (.leaf 777184) (.node 800008 (.leaf 792679) (.leaf 800008))) (.node 828164 (.node 827824 (.leaf 801379) (.leaf 827824)) (.node 831703 (.leaf 828164) (.leaf 831703)))))) (.node 1003654 (.node 908234 (.node 882179 (.node 845654 (.leaf 845119) (.node 879314 (.leaf 845654) (.leaf 879314))) (.node 900569 (.node 888410 (.leaf 882179) (.leaf 888410)) (.node 903859 (.leaf 900569) (.leaf 903859)))) (.node 970888 (.node 933479 (.leaf 908234) (.node 968329 (.leaf 933479) (.leaf 968329))) (.node 977263 (.node 972914 (.leaf 970888) (.leaf 972914)) (.node 986488 (.leaf 977263) (.leaf 986488))))) (.node 1055278 (.node 1023614 (.node 1005898 (.leaf 1003654) (.node 1008064 (.leaf 1005898) (.leaf 1008064))) (.node 1037309 (.node 1031939 (.leaf 1023614) (.leaf 1031939)) (.node 1037569 (.leaf 1037309) (.leaf 1037569)))) (.node 1144559 (.node 1075504 (.leaf 1055278) (.node 1105559 (.leaf 1075504) (.leaf 1105559))) (.node 1150609 (.node 1146253 (.leaf 1144559) (.leaf 1146253)) (.node 1164433 (.leaf 1150609) (.leaf 1164433))))))))

private def t49 : NTree :=
  (.node 658790 (.node 372626 (.node 231410 (.node 188126 (.node 174206 (.leaf 108476) (.node 185150 (.leaf 174206) (.leaf 185150))) (.node 226940 (.leaf 188126) (.node 230201 (.leaf 226940) (.leaf 230201)))) (.node 280250 (.node 254786 (.leaf 231410) (.node 258266 (.leaf 254786) (.leaf 258266))) (.node 316496 (.node 299510 (.leaf 280250) (.leaf 299510)) (.node 338225 (.leaf 316496) (.leaf 338225))))) (.node 522596 (.node 463715 (.node 394895 (.leaf 372626) (.node 411341 (.leaf 394895) (.leaf 411341))) (.node 495761 (.leaf 463715) (.node 496091 (.leaf 495761) (.leaf 496091)))) (.node 556400 (.node 532595 (.leaf 522596) (.node 535085 (.leaf 532595) (.leaf 535085))) (.node 644105 (.node 639956 (.leaf 556400) (.leaf 639956)) (.node 657665 (.leaf 644105) (.leaf 657665)))))) (.node 931241 (.node 792116 (.node 736586 (.node 717221 (.leaf 658790) (.node 719000 (.leaf 717221) (.leaf 719000))) (.node 771536 (.leaf 736586) (.node 791366 (.leaf 771536) (.leaf 791366)))) (.node 842120 (.node 817535 (.leaf 792116) (.node 831860 (.leaf 817535) (.leaf 831860))) (.node 902306 (.node 858386 (.leaf 842120) (.leaf 858386)) (.node 904976 (.leaf 902306) (.leaf 904976))))) (.node 1051571 (.node 970511 (.node 931406 (.leaf 931241) (.node 956330 (.leaf 931406) (.leaf 956330))) (.node 1021895 (.leaf 970511) (.node 1042010 (.leaf 1021895) (.leaf 1042010)))) (.node 1113086 (.node 1056560 (.leaf 1051571) (.node 1064681 (.leaf 1056560) (.leaf 1064681))) (.node 1117415 (.node 1115126 (.leaf 1113086) (.leaf 1115126)) (.node 1123280 (.leaf 1117415) (.leaf 1123280)))))))

private def t50 : NTree :=
  (.node 340265 (.node 172319 (.node 117614 (.node 73858 (.node 54839 (.leaf 48614) (.node 57779 (.leaf 54839) (.leaf 57779))) (.node 111524 (.leaf 73858) (.node 113429 (.leaf 111524) (.leaf 113429)))) (.node 140609 (.node 122054 (.leaf 117614) (.node 137984 (.leaf 122054) (.leaf 137984))) (.node 150599 (.leaf 140609) (.node 156479 (.leaf 150599) (.leaf 156479))))) (.node 244109 (.node 227024 (.node 179804 (.leaf 172319) (.node 223049 (.leaf 179804) (.leaf 223049))) (.node 235229 (.leaf 227024) (.node 237134 (.leaf 235229) (.leaf 237134)))) (.node 322139 (.node 303344 (.leaf 244109) (.node 313124 (.leaf 303344) (.leaf 313124))) (.node 324254 (.leaf 322139) (.node 324454 (.leaf 324254) (.leaf 324454)))))) (.node 677024 (.node 565319 (.node 514109 (.node 400364 (.leaf 340265) (.node 488384 (.leaf 400364) (.leaf 488384))) (.node 524069 (.leaf 514109) (.node 563669 (.leaf 524069) (.leaf 563669)))) (.node 649754 (.node 626249 (.leaf 565319) (.node 646589 (.leaf 626249) (.leaf 646589))) (.node 650819 (.leaf 649754) (.node 660389 (.leaf 650819) (.leaf 660389))))) (.node 1008934 (.node 899609 (.node 800894 (.leaf 677024) (.node 827624 (.leaf 800894) (.leaf 827624))) (.node 976769 (.leaf 899609) (.node 984299 (.leaf 976769) (.leaf 984299)))) (.node 1073279 (.node 1028098 (.leaf 1008934) (.node 1028219 (.leaf 1028098) (.leaf 1028219))) (.node 1127504 (.node 1082024 (.leaf 1073279) (.leaf 1082024)) (.node 1130804 (.leaf 1127504) (.leaf 1130804)))))))

private def t52 : NTree :=
  (.node 814510 (.node 441415 (.node 219265 (.node 168610 (.node 147895 (.leaf 56095) (.leaf 147895)) (.node 213640 (.leaf 168610) (.leaf 213640))) (.node 421060 (.node 298135 (.leaf 219265) (.leaf 298135)) (.node 424955 (.leaf 421060) (.leaf 424955)))) (.node 642280 (.node 511120 (.node 454360 (.leaf 441415) (.leaf 454360)) (.node 552655 (.leaf 511120) (.leaf 552655))) (.node 689090 (.node 655765 (.leaf 642280) (.leaf 655765)) (.node 717400 (.leaf 689090) (.leaf 717400))))) (.node 956365 (.node 926080 (.node 824200 (.node 814840 (.leaf 814510) (.leaf 814840)) (.node 870085 (.leaf 824200) (.leaf 870085))) (.node 943715 (.node 928105 (.leaf 926080) (.leaf 928105)) (.node 956200 (.leaf 943715) (.leaf 956200)))) (.node 1027735 (.node 976195 (.node 959560 (.leaf 956365) (.leaf 959560)) (.node 995015 (.leaf 976195) (.leaf 995015))) (.node 1129505 (.node 1067470 (.leaf 1027735) (.leaf 1067470)) (.node 1148560 (.leaf 1129505) (.leaf 1148560))))))

private def t53 : NTree :=
  (.node 383519 (.node 226049 (.node 140414 (.node 69134 (.leaf 51764) (.node 113024 (.leaf 69134) (.leaf 113024))) (.node 146429 (.leaf 140414) (.node 171299 (.leaf 146429) (.leaf 171299)))) (.node 272279 (.node 257669 (.leaf 226049) (.node 271454 (.leaf 257669) (.leaf 271454))) (.node 295169 (.leaf 272279) (.node 323729 (.leaf 295169) (.leaf 323729))))) (.node 699524 (.node 543074 (.node 450884 (.leaf 383519) (.node 454244 (.leaf 450884) (.leaf 454244))) (.node 558239 (.leaf 543074) (.node 647459 (.leaf 558239) (.leaf 647459)))) (.node 944669 (.node 750509 (.leaf 699524) (.node 850874 (.leaf 750509) (.leaf 850874))) (.node 1078679 (.node 1016384 (.leaf 944669) (.leaf 1016384)) (.node 1129214 (.leaf 1078679) (.leaf 1129214))))))

private def t54 : NTree :=
  (.node 949030 (.leaf 167105) (.node 1176685 (.leaf 949030) (.leaf 1176685)))

private def t56 : NTree :=
  (.node 626819 (.node 262933 (.node 160294 (.node 125024 (.leaf 114644) (.leaf 125024)) (.node 189179 (.leaf 160294) (.node 231434 (.leaf 189179) (.leaf 231434)))) (.node 403589 (.node 292949 (.leaf 262933) (.node 378919 (.leaf 292949) (.leaf 378919))) (.node 462869 (.leaf 403589) (.node 529439 (.leaf 462869) (.leaf 529439))))) (.node 912224 (.node 809324 (.node 685454 (.leaf 626819) (.leaf 685454)) (.node 827690 (.leaf 809324) (.node 855584 (.leaf 827690) (.leaf 855584)))) (.node 1017584 (.node 966659 (.leaf 912224) (.node 966823 (.leaf 966659) (.leaf 966823))) (.node 1025609 (.leaf 1017584) (.node 1149245 (.leaf 1025609) (.leaf 1149245))))))

private def t58 : NTree :=
  (.node 548824 (.leaf 332443) (.node 1181668 (.leaf 548824) (.leaf 1181668)))

private def t59 : NTree :=
  (.node 518360 (.leaf 394655) (.node 789326 (.leaf 518360) (.leaf 789326)))

private def t60 : NTree :=
  (.node 783170 (.leaf 309790) (.node 1013680 (.leaf 783170) (.leaf 1013680)))

private def t63 : NTree :=
  (.leaf 206654)

private def t64 : NTree :=
  (.node 617954 (.node 297424 (.node 170083 (.node 108674 (.node 72719 (.node 53615 (.node 49079 (.node 47113 (.node 44914 (.leaf 43349) (.leaf 44914)) (.node 47128 (.leaf 47113) (.leaf 47128))) (.node 52099 (.node 49604 (.leaf 49079) (.leaf 49604)) (.node 52739 (.leaf 52099) (.leaf 52739)))) (.node 68639 (.node 62534 (.node 59749 (.leaf 53615) (.leaf 59749)) (.node 63409 (.leaf 62534) (.leaf 63409))) (.node 71269 (.node 69298 (.leaf 68639) (.leaf 69298)) (.node 72464 (.leaf 71269) (.leaf 72464))))) (.node 86729 (.node 78974 (.node 75299 (.node 74578 (.leaf 72719) (.leaf 74578)) (.node 77504 (.leaf 75299) (.leaf 77504))) (.node 80759 (.node 80729 (.leaf 78974) (.leaf 80729)) (.node 86699 (.leaf 80759) (.leaf 86699)))) (.node 91079 (.node 88214 (.node 87703 (.leaf 86729) (.leaf 87703)) (.node 88859 (.leaf 88214) (.leaf 88859))) (.node 94904 (.node 93194 (.leaf 91079) (.leaf 93194)) (.node 97079 (.leaf 94904) (.node 97994 (.leaf 97079) (.leaf 97994))))))) (.node 137279 (.node 122159 (.node 117119 (.node 114674 (.node 114509 (.leaf 108674) (.leaf 114509)) (.node 115379 (.leaf 114674) (.leaf 115379))) (.node 120119 (.node 119189 (.leaf 117119) (.leaf 119189)) (.node 121439 (.leaf 120119) (.leaf 121439)))) (.node 126389 (.node 124889 (.node 124654 (.leaf 122159) (.leaf 124654)) (.node 125069 (.leaf 124889) (.leaf 125069))) (.node 129599 (.node 127214 (.leaf 126389) (.leaf 127214)) (.node 132619 (.leaf 129599) (.node 136384 (.leaf 132619) (.leaf 136384)))))) (.node 152909 (.node 145439 (.node 141049 (.node 139079 (.leaf 137279) (.leaf 139079)) (.node 145094 (.leaf 141049) (.leaf 145094))) (.node 148648 (.node 146234 (.leaf 145439) (.leaf 146234)) (.node 152489 (.leaf 148648) (.leaf 152489)))) (.node 158263 (.node 157154 (.node 157109 (.leaf 152909) (.leaf 157109)) (.node 157949 (.leaf 157154) (.leaf 157949))) (.node 161684 (.node 160333 (.leaf 158263) (.leaf 160333)) (.node 166739 (.leaf 161684) (.node 167729 (.leaf 166739) (.leaf 167729)))))))) (.node 242879 (.node 206444 (.node 185744 (.node 179674 (.node 175799 (.node 173074 (.leaf 170083) (.leaf 173074)) (.node 179414 (.leaf 175799) (.leaf 179414))) (.node 181519 (.node 179789 (.leaf 179674) (.leaf 179789)) (.node 182059 (.leaf 181519) (.leaf 182059)))) (.node 194819 (.node 190198 (.node 186179 (.leaf 185744) (.leaf 186179)) (.node 193514 (.leaf 190198) (.leaf 193514))) (.node 197174 (.node 195644 (.leaf 194819) (.leaf 195644)) (.node 200174 (.leaf 197174) (.node 203518 (.leaf 200174) (.leaf 203518)))))) (.node 230924 (.node 216514 (.node 216359 (.node 209878 (.leaf 206444) (.leaf 209878)) (.node 216464 (.leaf 216359) (.leaf 216464))) (.node 219335 (.node 217349 (.leaf 216514) (.leaf 217349)) (.node 229289 (.leaf 219335) (.leaf 229289)))) (.node 234989 (.node 231494 (.node 231164 (.leaf 230924) (.leaf 231164)) (.node 234239 (.leaf 231494) (.leaf 234239))) (.node 237224 (.node 236744 (.leaf 234989) (.leaf 236744)) (.node 238544 (.leaf 237224) (.node 240239 (.leaf 238544) (.leaf 240239))))))) (.node 284789 (.node 259289 (.node 251519 (.node 244484 (.node 243569 (.leaf 242879) (.leaf 243569)) (.node 247949 (.leaf 244484) (.leaf 247949))) (.node 254684 (.node 252515 (.leaf 251519) (.leaf 252515)) (.node 257204 (.leaf 254684) (.leaf 257204)))) (.node 269564 (.node 267224 (.node 266954 (.leaf 259289) (.leaf 266954)) (.node 268745 (.leaf 267224) (.leaf 268745))) (.node 277979 (.node 273839 (.leaf 269564) (.leaf 273839)) (.node 279224 (.leaf 277979) (.node 279599 (.leaf 279224) (.leaf 279599)))))) (.node 290450 (.node 289364 (.node 288193 (.node 285209 (.leaf 284789) (.leaf 285209)) (.node 288898 (.leaf 288193) (.leaf 288898))) (.node 290203 (.node 289460 (.leaf 289364) (.leaf 289460)) (.node 290354 (.leaf 290203) (.leaf 290354)))) (.node 293039 (.node 291044 (.node 290974 (.leaf 290450) (.leaf 290974)) (.node 292679 (.leaf 291044) (.leaf 292679))) (.node 293764 (.node 293534 (.leaf 293039) (.leaf 293534)) (.node 294779 (.leaf 293764) (.node 297329 (.leaf 294779) (.leaf 297329))))))))) (.node 437179 (.node 360629 (.node 330539 (.node 316064 (.node 307289 (.node 302264 (.node 297784 (.leaf 297424) (.leaf 297784)) (.node 302684 (.leaf 302264) (.leaf 302684))) (.node 308569 (.node 307964 (.leaf 307289) (.leaf 307964)) (.node 315314 (.leaf 308569) (.leaf 315314)))) (.node 317128 (.node 316619 (.node 316529 (.leaf 316064) (.leaf 316529)) (.node 317074 (.leaf 316619) (.leaf 317074))) (.node 322348 (.node 321319 (.leaf 317128) (.leaf 321319)) (.node 324224 (.leaf 322348) (.leaf 324224))))) (.node 343829 (.node 338189 (.node 332174 (.node 332128 (.leaf 330539) (.leaf 332128)) (.node 332669 (.leaf 332174) (.leaf 332669))) (.node 339539 (.node 338909 (.leaf 338189) (.leaf 338909)) (.node 343814 (.leaf 339539) (.leaf 343814)))) (.node 351434 (.node 347894 (.node 344954 (.leaf 343829) (.leaf 344954)) (.node 348779 (.leaf 347894) (.leaf 348779))) (.node 356623 (.node 353744 (.leaf 351434) (.leaf 353744)) (.node 357409 (.leaf 356623) (.node 358604 (.leaf 357409) (.leaf 358604))))))) (.node 393434 (.node 379565 (.node 366734 (.node 365953 (.node 361634 (.leaf 360629) (.leaf 361634)) (.node 366134 (.leaf 365953) (.leaf 366134))) (.node 372524 (.node 370199 (.leaf 366734) (.leaf 370199)) (.node 379535 (.leaf 372524) (.leaf 379535)))) (.node 389174 (.node 384644 (.node 380390 (.leaf 379565) (.leaf 380390)) (.node 385799 (.leaf 384644) (.leaf 385799))) (.node 390034 (.node 389639 (.leaf 389174) (.leaf 389639)) (.node 391123 (.leaf 390034) (.node 393073 (.leaf 391123) (.leaf 393073)))))) (.node 410105 (.node 399749 (.node 399209 (.node 394349 (.leaf 393434) (.leaf 394349)) (.node 399284 (.leaf 399209) (.leaf 399284))) (.node 402659 (.node 400334 (.leaf 399749) (.leaf 400334)) (.node 406384 (.leaf 402659) (.leaf 406384)))) (.node 420629 (.node 416714 (.node 414599 (.leaf 410105) (.leaf 414599)) (.node 419894 (.leaf 416714) (.leaf 419894))) (.node 431134 (.node 421709 (.leaf 420629) (.leaf 421709)) (.node 431369 (.leaf 431134) (.node 432779 (.leaf 431369) (.leaf 432779)))))))) (.node 516689 (.node 474643 (.node 456358 (.node 447058 (.node 443309 (.node 440269 (.leaf 437179) (.leaf 440269)) (.node 446698 (.leaf 443309) (.leaf 446698))) (.node 452593 (.node 451814 (.leaf 447058) (.leaf 451814)) (.node 455954 (.leaf 452593) (.leaf 455954)))) (.node 473435 (.node 466093 (.node 462989 (.leaf 456358) (.leaf 462989)) (.node 470144 (.leaf 466093) (.leaf 470144))) (.node 473684 (.node 473639 (.leaf 473435) (.leaf 473639)) (.node 474359 (.leaf 473684) (.node 474449 (.leaf 474359) (.leaf 474449)))))) (.node 488969 (.node 480479 (.node 477764 (.node 477044 (.leaf 474643) (.leaf 477044)) (.node 479234 (.leaf 477764) (.leaf 479234))) (.node 487304 (.node 484964 (.leaf 480479) (.leaf 484964)) (.node 487904 (.leaf 487304) (.leaf 487904)))) (.node 499589 (.node 494810 (.node 491909 (.leaf 488969) (.leaf 491909)) (.node 499199 (.leaf 494810) (.leaf 499199))) (.node 511469 (.node 502574 (.leaf 499589) (.leaf 502574)) (.node 512029 (.leaf 511469) (.node 515174 (.leaf 512029) (.leaf 515174))))))) (.node 546104 (.node 526250 (.node 522860 (.node 518479 (.node 516905 (.leaf 516689) (.leaf 516905)) (.node 520309 (.leaf 518479) (.leaf 520309))) (.node 525299 (.node 524129 (.leaf 522860) (.leaf 524129)) (.node 526109 (.leaf 525299) (.leaf 526109)))) (.node 534463 (.node 527254 (.node 526874 (.leaf 526250) (.leaf 526874)) (.node 534319 (.leaf 527254) (.leaf 534319))) (.node 536654 (.node 536054 (.leaf 534463) (.leaf 536054)) (.node 539129 (.leaf 536654) (.node 539653 (.leaf 539129) (.leaf 539653)))))) (.node 560405 (.node 555959 (.node 555164 (.node 547679 (.leaf 546104) (.leaf 547679)) (.node 555779 (.leaf 555164) (.leaf 555779))) (.node 559499 (.node 557119 (.leaf 555959) (.leaf 557119)) (.node 560039 (.leaf 559499) (.leaf 560039)))) (.node 613844 (.node 560719 (.node 560533 (.leaf 560405) (.leaf 560533)) (.node 560759 (.leaf 560719) (.leaf 560759))) (.node 615044 (.node 613874 (.leaf 613844) (.leaf 613874)) (.node 616094 (.leaf 615044) (.node 616889 (.leaf 616094) (.leaf 616889)))))))))) (.node 899729 (.node 740024 (.node 674990 (.node 637745 (.node 627824 (.node 623344 (.node 620713 (.node 619484 (.leaf 617954) (.leaf 619484)) (.node 622844 (.leaf 620713) (.leaf 622844))) (.node 626330 (.node 623609 (.leaf 623344) (.leaf 623609)) (.node 626834 (.leaf 626330) (.leaf 626834)))) (.node 630629 (.node 628265 (.node 628259 (.leaf 627824) (.leaf 628259)) (.node 629009 (.leaf 628265) (.leaf 629009))) (.node 633239 (.node 633224 (.leaf 630629) (.leaf 633224)) (.node 635414 (.leaf 633239) (.leaf 635414))))) (.node 651944 (.node 649564 (.node 645284 (.node 643724 (.leaf 637745) (.leaf 643724)) (.node 648434 (.leaf 645284) (.leaf 648434))) (.node 651868 (.node 650594 (.leaf 649564) (.leaf 650594)) (.node 651934 (.leaf 651868) (.leaf 651934)))) (.node 660403 (.node 658469 (.node 651994 (.leaf 651944) (.leaf 651994)) (.node 660194 (.leaf 658469) (.leaf 660194))) (.node 668084 (.node 660464 (.leaf 660403) (.leaf 660464)) (.node 668309 (.leaf 668084) (.node 674729 (.leaf 668309) (.leaf 674729))))))) (.node 707489 (.node 688274 (.node 682664 (.node 678703 (.node 677248 (.leaf 674990) (.leaf 677248)) (.node 679423 (.leaf 678703) (.leaf 679423))) (.node 685903 (.node 683954 (.leaf 682664) (.leaf 683954)) (.node 687704 (.leaf 685903) (.leaf 687704)))) (.node 696379 (.node 691213 (.node 689414 (.leaf 688274) (.leaf 689414)) (.node 695174 (.leaf 691213) (.leaf 695174))) (.node 700558 (.node 698099 (.leaf 696379) (.leaf 698099)) (.node 705269 (.leaf 700558) (.node 706429 (.leaf 705269) (.leaf 706429)))))) (.node 723404 (.node 718574 (.node 709918 (.node 708404 (.leaf 707489) (.leaf 708404)) (.node 717134 (.leaf 709918) (.leaf 717134))) (.node 721979 (.node 719519 (.leaf 718574) (.leaf 719519)) (.node 723269 (.leaf 721979) (.leaf 723269)))) (.node 732269 (.node 730559 (.node 730489 (.leaf 723404) (.leaf 730489)) (.node 730664 (.leaf 730559) (.leaf 730664))) (.node 733469 (.node 733183 (.leaf 732269) (.leaf 733183)) (.node 737743 (.leaf 733469) (.node 739664 (.leaf 737743) (.leaf 739664)))))))) (.node 800834 (.node 766664 (.node 759644 (.node 749789 (.node 746204 (.node 741499 (.leaf 740024) (.leaf 741499)) (.node 747830 (.leaf 746204) (.leaf 747830))) (.node 751574 (.node 751535 (.leaf 749789) (.leaf 751535)) (.node 758083 (.leaf 751574) (.leaf 758083)))) (.node 763424 (.node 761789 (.node 761699 (.leaf 759644) (.leaf 761699)) (.node 762734 (.leaf 761789) (.leaf 762734))) (.node 764264 (.node 763804 (.leaf 763424) (.leaf 763804)) (.node 764894 (.leaf 764264) (.node 766640 (.leaf 764894) (.leaf 766640)))))) (.node 779489 (.node 774064 (.node 771824 (.node 770609 (.leaf 766664) (.leaf 770609)) (.node 774014 (.leaf 771824) (.leaf 774014))) (.node 776714 (.node 774314 (.leaf 774064) (.leaf 774314)) (.node 779444 (.leaf 776714) (.leaf 779444)))) (.node 786259 (.node 781984 (.node 780494 (.leaf 779489) (.leaf 780494)) (.node 785804 (.leaf 781984) (.leaf 785804))) (.node 797494 (.node 796505 (.leaf 786259) (.leaf 796505)) (.node 798149 (.leaf 797494) (.node 800729 (.leaf 798149) (.leaf 800729))))))) (.node 846854 (.node 828389 (.node 811768 (.node 806419 (.node 804298 (.leaf 800834) (.leaf 804298)) (.node 807463 (.leaf 806419) (.leaf 807463))) (.node 818764 (.node 812519 (.leaf 811768) (.leaf 812519)) (.node 823168 (.leaf 818764) (.leaf 823168)))) (.node 839594 (.node 837134 (.node 832469 (.leaf 828389) (.leaf 832469)) (.node 839474 (.leaf 837134) (.leaf 839474))) (.node 841079 (.node 839669 (.leaf 839594) (.leaf 839669)) (.node 844739 (.leaf 841079) (.node 845609 (.leaf 844739) (.leaf 845609)))))) (.node 866074 (.node 852929 (.node 848534 (.node 848219 (.leaf 846854) (.leaf 848219)) (.node 852524 (.leaf 848534) (.leaf 852524))) (.node 858304 (.node 858200 (.leaf 852929) (.leaf 858200)) (.node 858764 (.leaf 858304) (.leaf 858764)))) (.node 884174 (.node 874633 (.node 872099 (.leaf 866074) (.leaf 872099)) (.node 874954 (.leaf 874633) (.leaf 874954))) (.node 885620 (.node 884324 (.leaf 884174) (.leaf 884324)) (.node 886199 (.leaf 885620) (.node 890773 (.leaf 886199) (.leaf 890773))))))))) (.node 1032659 (.node 970474 (.node 932345 (.node 919594 (.node 906373 (.node 903569 (.node 903539 (.leaf 899729) (.leaf 903539)) (.node 905489 (.leaf 903569) (.leaf 905489))) (.node 914204 (.node 906664 (.leaf 906373) (.leaf 906664)) (.node 914539 (.leaf 914204) (.leaf 914539)))) (.node 925949 (.node 921679 (.node 920099 (.leaf 919594) (.leaf 920099)) (.node 923284 (.leaf 921679) (.leaf 923284))) (.node 927239 (.node 926030 (.leaf 925949) (.leaf 926030)) (.node 928244 (.leaf 927239) (.node 931124 (.leaf 928244) (.leaf 931124)))))) (.node 951209 (.node 944383 (.node 933929 (.node 933644 (.leaf 932345) (.leaf 933644)) (.node 942599 (.leaf 933929) (.leaf 942599))) (.node 947369 (.node 944549 (.leaf 944383) (.leaf 944549)) (.node 950864 (.leaf 947369) (.leaf 950864)))) (.node 956399 (.node 953608 (.node 952829 (.leaf 951209) (.leaf 952829)) (.node 954719 (.leaf 953608) (.leaf 954719))) (.node 960959 (.node 960779 (.leaf 956399) (.leaf 960779)) (.node 966734 (.leaf 960959) (.node 968203 (.leaf 966734) (.leaf 968203))))))) (.node 993524 (.node 978104 (.node 975199 (.node 972239 (.node 971924 (.leaf 970474) (.leaf 971924)) (.node 973129 (.leaf 972239) (.leaf 973129))) (.node 976919 (.node 975553 (.leaf 975199) (.leaf 975553)) (.node 977954 (.leaf 976919) (.leaf 977954)))) (.node 987449 (.node 986908 (.node 986254 (.leaf 978104) (.leaf 986254)) (.node 987305 (.leaf 986908) (.leaf 987305))) (.node 989294 (.node 989249 (.leaf 987449) (.leaf 989249)) (.node 990224 (.leaf 989294) (.node 992939 (.leaf 990224) (.leaf 992939)))))) (.node 1013969 (.node 997034 (.node 994324 (.node 993764 (.leaf 993524) (.leaf 993764)) (.node 995759 (.leaf 994324) (.leaf 995759))) (.node 1008359 (.node 1005059 (.leaf 997034) (.leaf 1005059)) (.node 1013669 (.leaf 1008359) (.leaf 1013669)))) (.node 1023965 (.node 1022339 (.node 1014374 (.leaf 1013969) (.leaf 1014374)) (.node 1023359 (.leaf 1022339) (.leaf 1023359))) (.node 1028278 (.node 1026884 (.leaf 1023965) (.leaf 1026884)) (.node 1030198 (.leaf 1028278) (.node 1032049 (.leaf 1030198) (.leaf 1032049)))))))) (.node 1113869 (.node 1067249 (.node 1053494 (.node 1046119 (.node 1036319 (.node 1033544 (.leaf 1032659) (.leaf 1033544)) (.node 1041589 (.leaf 1036319) (.leaf 1041589))) (.node 1050599 (.node 1048049 (.leaf 1046119) (.leaf 1048049)) (.node 1050914 (.leaf 1050599) (.leaf 1050914)))) (.node 1062004 (.node 1055938 (.node 1053914 (.leaf 1053494) (.leaf 1053914)) (.node 1056019 (.leaf 1055938) (.leaf 1056019))) (.node 1065194 (.node 1065134 (.leaf 1062004) (.leaf 1065134)) (.node 1065599 (.leaf 1065194) (.node 1066379 (.leaf 1065599) (.leaf 1066379)))))) (.node 1092404 (.node 1084589 (.node 1083883 (.node 1067323 (.leaf 1067249) (.leaf 1067323)) (.node 1084414 (.leaf 1083883) (.leaf 1084414))) (.node 1088744 (.node 1086344 (.leaf 1084589) (.leaf 1086344)) (.node 1089464 (.leaf 1088744) (.leaf 1089464)))) (.node 1096979 (.node 1096709 (.node 1095349 (.leaf 1092404) (.leaf 1095349)) (.node 1096859 (.leaf 1096709) (.leaf 1096859))) (.node 1104889 (.node 1097284 (.leaf 1096979) (.leaf 1097284)) (.node 1110329 (.leaf 1104889) (.node 1112864 (.leaf 1110329) (.leaf 1112864))))))) (.node 1135693 (.node 1117904 (.node 1115720 (.node 1114229 (.node 1114048 (.leaf 1113869) (.leaf 1114048)) (.node 1115699 (.leaf 1114229) (.leaf 1115699))) (.node 1116784 (.node 1116349 (.leaf 1115720) (.leaf 1116349)) (.node 1117769 (.leaf 1116784) (.leaf 1117769)))) (.node 1122359 (.node 1118809 (.node 1118359 (.leaf 1117904) (.leaf 1118359)) (.node 1118999 (.leaf 1118809) (.leaf 1118999))) (.node 1127015 (.node 1122389 (.leaf 1122359) (.leaf 1122389)) (.node 1131599 (.leaf 1127015) (.node 1132964 (.leaf 1131599) (.leaf 1132964)))))) (.node 1154803 (.node 1144529 (.node 1138424 (.node 1136803 (.leaf 1135693) (.leaf 1136803)) (.node 1139578 (.leaf 1138424) (.leaf 1139578))) (.node 1145174 (.node 1144723 (.leaf 1144529) (.leaf 1144723)) (.node 1149374 (.leaf 1145174) (.leaf 1149374)))) (.node 1166848 (.node 1157690 (.node 1155814 (.leaf 1154803) (.leaf 1155814)) (.node 1166464 (.leaf 1157690) (.leaf 1166464))) (.node 1172459 (.node 1167733 (.leaf 1166848) (.leaf 1167733)) (.node 1176104 (.leaf 1172459) (.node 1177844 (.leaf 1176104) (.leaf 1177844)))))))))))

private def t65 : NTree :=
  (.node 526475 (.node 254510 (.node 137171 (.node 97916 (.node 56690 (.node 44786 (.node 44441 (.leaf 43700) (.leaf 44441)) (.node 49781 (.leaf 44786) (.leaf 49781))) (.node 64055 (.node 58706 (.leaf 56690) (.leaf 58706)) (.node 68495 (.leaf 64055) (.leaf 68495)))) (.node 118520 (.node 110315 (.node 104351 (.leaf 97916) (.leaf 104351)) (.node 114551 (.leaf 110315) (.leaf 114551))) (.node 128291 (.node 121085 (.leaf 118520) (.leaf 121085)) (.node 130460 (.leaf 128291) (.node 133430 (.leaf 130460) (.leaf 133430)))))) (.node 220790 (.node 181751 (.node 149675 (.node 148895 (.leaf 137171) (.leaf 148895)) (.node 165635 (.leaf 149675) (.leaf 165635))) (.node 191636 (.node 181766 (.leaf 181751) (.leaf 181766)) (.node 195686 (.leaf 191636) (.node 206546 (.leaf 195686) (.leaf 206546))))) (.node 228575 (.node 226415 (.node 222791 (.leaf 220790) (.leaf 222791)) (.node 227000 (.leaf 226415) (.leaf 227000))) (.node 239330 (.node 236660 (.leaf 228575) (.leaf 236660)) (.node 239366 (.leaf 239330) (.node 244331 (.leaf 239366) (.leaf 244331))))))) (.node 374186 (.node 300116 (.node 279506 (.node 269810 (.node 256136 (.leaf 254510) (.leaf 256136)) (.node 272771 (.leaf 269810) (.leaf 272771))) (.node 284885 (.node 284351 (.leaf 279506) (.leaf 284351)) (.node 299531 (.leaf 284885) (.leaf 299531)))) (.node 328400 (.node 301691 (.node 301070 (.leaf 300116) (.leaf 301070)) (.node 309776 (.leaf 301691) (.leaf 309776))) (.node 358001 (.node 357035 (.leaf 328400) (.leaf 357035)) (.node 359171 (.leaf 358001) (.node 365615 (.leaf 359171) (.leaf 365615)))))) (.node 457331 (.node 422210 (.node 401636 (.node 384215 (.leaf 374186) (.leaf 384215)) (.node 402530 (.leaf 401636) (.leaf 402530))) (.node 442271 (.node 437495 (.leaf 422210) (.leaf 437495)) (.node 453011 (.leaf 442271) (.node 454016 (.leaf 453011) (.leaf 454016))))) (.node 482516 (.node 475646 (.node 463016 (.leaf 457331) (.leaf 463016)) (.node 476735 (.leaf 475646) (.leaf 476735))) (.node 513836 (.node 495326 (.leaf 482516) (.leaf 495326)) (.node 515285 (.leaf 513836) (.node 517595 (.leaf 515285) (.leaf 517595)))))))) (.node 812075 (.node 680660 (.node 619520 (.node 562910 (.node 546080 (.node 528086 (.leaf 526475) (.leaf 528086)) (.node 552230 (.leaf 546080) (.leaf 552230))) (.node 617015 (.node 569786 (.leaf 562910) (.leaf 569786)) (.node 618611 (.leaf 617015) (.leaf 618611)))) (.node 645056 (.node 637640 (.node 626765 (.leaf 619520) (.leaf 626765)) (.node 643115 (.leaf 637640) (.leaf 643115))) (.node 666380 (.node 658331 (.leaf 645056) (.leaf 658331)) (.node 668405 (.leaf 666380) (.node 679211 (.leaf 668405) (.leaf 679211)))))) (.node 731960 (.node 697475 (.node 681986 (.node 680750 (.leaf 680660) (.leaf 680750)) (.node 682661 (.leaf 681986) (.leaf 682661))) (.node 708755 (.node 699881 (.leaf 697475) (.leaf 699881)) (.node 716231 (.leaf 708755) (.node 729620 (.leaf 716231) (.leaf 729620))))) (.node 768785 (.node 739496 (.node 733391 (.leaf 731960) (.leaf 733391)) (.node 749075 (.leaf 739496) (.leaf 749075))) (.node 779981 (.node 778226 (.leaf 768785) (.leaf 778226)) (.node 805076 (.leaf 779981) (.node 811346 (.leaf 805076) (.leaf 811346))))))) (.node 1032731 (.node 918950 (.node 854900 (.node 830036 (.node 822191 (.leaf 812075) (.leaf 822191)) (.node 837530 (.leaf 830036) (.leaf 837530))) (.node 899441 (.node 885191 (.leaf 854900) (.leaf 885191)) (.node 911555 (.leaf 899441) (.leaf 911555)))) (.node 959615 (.node 930545 (.node 928016 (.leaf 918950) (.leaf 928016)) (.node 931115 (.leaf 930545) (.leaf 931115))) (.node 1003661 (.node 980585 (.leaf 959615) (.leaf 980585)) (.node 1004231 (.leaf 1003661) (.node 1005875 (.leaf 1004231) (.leaf 1005875)))))) (.node 1153220 (.node 1071320 (.node 1055111 (.node 1054865 (.leaf 1032731) (.leaf 1054865)) (.node 1066376 (.leaf 1055111) (.leaf 1066376))) (.node 1103306 (.node 1093055 (.leaf 1071320) (.leaf 1093055)) (.node 1127981 (.leaf 1103306) (.node 1134071 (.leaf 1127981) (.leaf 1134071))))) (.node 1165481 (.node 1155236 (.node 1153565 (.leaf 1153220) (.leaf 1153565)) (.node 1158560 (.leaf 1155236) (.leaf 1158560))) (.node 1167485 (.node 1166171 (.leaf 1165481) (.leaf 1166171)) (.node 1167785 (.leaf 1167485) (.node 1178141 (.leaf 1167785) (.leaf 1178141)))))))))

private def t66 : NTree :=
  (.node 546185 (.node 236435 (.node 126980 (.node 80714 (.node 51749 (.node 51178 (.leaf 43694) (.leaf 51178)) (.node 56324 (.leaf 51749) (.node 72764 (.leaf 56324) (.leaf 72764)))) (.node 113893 (.node 95639 (.leaf 80714) (.node 106754 (.leaf 95639) (.leaf 106754))) (.node 115529 (.leaf 113893) (.node 124889 (.leaf 115529) (.leaf 124889))))) (.node 146399 (.node 130289 (.node 127739 (.leaf 126980) (.leaf 127739)) (.node 138134 (.leaf 130289) (.node 145529 (.leaf 138134) (.leaf 145529)))) (.node 186029 (.node 157550 (.leaf 146399) (.node 161594 (.leaf 157550) (.leaf 161594))) (.node 231224 (.leaf 186029) (.node 231524 (.leaf 231224) (.leaf 231524)))))) (.node 341714 (.node 270764 (.node 247994 (.node 241933 (.leaf 236435) (.leaf 241933)) (.node 251324 (.leaf 247994) (.node 252674 (.leaf 251324) (.leaf 252674)))) (.node 296399 (.node 288059 (.leaf 270764) (.node 291059 (.leaf 288059) (.leaf 291059))) (.node 317774 (.leaf 296399) (.node 325499 (.leaf 317774) (.leaf 325499))))) (.node 463214 (.node 397423 (.node 364634 (.leaf 341714) (.node 389134 (.leaf 364634) (.leaf 389134))) (.node 399703 (.leaf 397423) (.node 416884 (.leaf 399703) (.leaf 416884)))) (.node 536744 (.node 473084 (.leaf 463214) (.node 477694 (.leaf 473084) (.leaf 477694))) (.node 543674 (.leaf 536744) (.node 545714 (.leaf 543674) (.leaf 545714))))))) (.node 932309 (.node 699703 (.node 622874 (.node 546344 (.node 546269 (.leaf 546185) (.leaf 546269)) (.node 547304 (.leaf 546344) (.node 551704 (.leaf 547304) (.leaf 551704)))) (.node 682889 (.node 628814 (.leaf 622874) (.node 637694 (.leaf 628814) (.leaf 637694))) (.node 689419 (.leaf 682889) (.node 696824 (.leaf 689419) (.leaf 696824))))) (.node 752804 (.node 729269 (.node 726329 (.leaf 699703) (.leaf 726329)) (.node 736160 (.leaf 729269) (.node 740354 (.leaf 736160) (.leaf 740354)))) (.node 829454 (.node 777929 (.leaf 752804) (.node 782734 (.leaf 777929) (.leaf 782734))) (.node 843779 (.leaf 829454) (.node 929329 (.leaf 843779) (.leaf 929329)))))) (.node 1078604 (.node 1005674 (.node 967349 (.node 946334 (.leaf 932309) (.leaf 946334)) (.node 990980 (.leaf 967349) (.node 992459 (.leaf 990980) (.leaf 992459)))) (.node 1057019 (.node 1007309 (.leaf 1005674) (.node 1016069 (.leaf 1007309) (.leaf 1016069))) (.node 1058143 (.leaf 1057019) (.node 1073069 (.leaf 1058143) (.leaf 1073069))))) (.node 1118224 (.node 1093784 (.node 1087004 (.leaf 1078604) (.node 1087094 (.leaf 1087004) (.leaf 1087094))) (.node 1096708 (.leaf 1093784) (.node 1116389 (.leaf 1096708) (.leaf 1116389)))) (.node 1133294 (.node 1126409 (.leaf 1118224) (.node 1130249 (.leaf 1126409) (.leaf 1130249))) (.node 1134494 (.leaf 1133294) (.node 1137509 (.leaf 1134494) (.leaf 1137509))))))))

private def t68 : NTree :=
  (.node 570265 (.node 315865 (.node 185005 (.node 126820 (.node 97430 (.node 58150 (.leaf 57440) (.node 93025 (.leaf 58150) (.leaf 93025))) (.node 100235 (.leaf 97430) (.node 125770 (.leaf 100235) (.leaf 125770)))) (.node 138985 (.node 127165 (.leaf 126820) (.node 129275 (.leaf 127165) (.leaf 129275))) (.node 151055 (.leaf 138985) (.node 172040 (.leaf 151055) (.leaf 172040))))) (.node 270815 (.node 215440 (.node 202450 (.leaf 185005) (.node 212005 (.leaf 202450) (.leaf 212005))) (.node 237220 (.leaf 215440) (.node 242135 (.leaf 237220) (.leaf 242135)))) (.node 302005 (.node 278600 (.leaf 270815) (.node 294175 (.leaf 278600) (.leaf 294175))) (.node 307465 (.leaf 302005) (.node 308470 (.leaf 307465) (.leaf 308470)))))) (.node 415405 (.node 362165 (.node 339625 (.node 330590 (.leaf 315865) (.node 335545 (.leaf 330590) (.leaf 335545))) (.node 340315 (.leaf 339625) (.node 361975 (.leaf 340315) (.leaf 361975)))) (.node 397585 (.node 388435 (.leaf 362165) (.node 391990 (.leaf 388435) (.leaf 391990))) (.node 410260 (.leaf 397585) (.node 410275 (.leaf 410260) (.leaf 410275))))) (.node 516865 (.node 488645 (.node 455440 (.leaf 415405) (.node 479270 (.leaf 455440) (.leaf 479270))) (.node 499190 (.leaf 488645) (.node 507850 (.leaf 499190) (.leaf 507850)))) (.node 534055 (.node 517525 (.leaf 516865) (.node 528865 (.leaf 517525) (.leaf 528865))) (.node 548785 (.node 545345 (.leaf 534055) (.leaf 545345)) (.node 559535 (.leaf 548785) (.leaf 559535))))))) (.node 822265 (.node 702190 (.node 674335 (.node 648550 (.node 616025 (.leaf 570265) (.node 637825 (.leaf 616025) (.leaf 637825))) (.node 656785 (.leaf 648550) (.node 660325 (.leaf 656785) (.leaf 660325)))) (.node 691205 (.node 677125 (.leaf 674335) (.node 688015 (.leaf 677125) (.leaf 688015))) (.node 699170 (.leaf 691205) (.node 701605 (.leaf 699170) (.leaf 701605))))) (.node 743690 (.node 728105 (.node 706960 (.leaf 702190) (.node 719335 (.leaf 706960) (.leaf 719335))) (.node 733555 (.leaf 728105) (.node 741800 (.leaf 733555) (.leaf 741800)))) (.node 757075 (.node 743780 (.leaf 743690) (.node 746665 (.leaf 743780) (.leaf 746665))) (.node 786805 (.node 765400 (.leaf 757075) (.leaf 765400)) (.node 788185 (.leaf 786805) (.leaf 788185)))))) (.node 943120 (.node 896005 (.node 866785 (.node 827065 (.leaf 822265) (.node 832705 (.leaf 827065) (.leaf 832705))) (.node 886340 (.leaf 866785) (.node 892525 (.leaf 886340) (.leaf 892525)))) (.node 907540 (.node 899050 (.leaf 896005) (.node 902425 (.leaf 899050) (.leaf 902425))) (.node 907760 (.leaf 907540) (.node 914650 (.leaf 907760) (.leaf 914650))))) (.node 1025060 (.node 974300 (.node 952175 (.leaf 943120) (.node 961735 (.leaf 952175) (.leaf 961735))) (.node 997030 (.leaf 974300) (.node 1024540 (.leaf 997030) (.leaf 1024540)))) (.node 1104640 (.node 1049200 (.leaf 1025060) (.node 1099540 (.leaf 1049200) (.leaf 1099540))) (.node 1122250 (.node 1119560 (.leaf 1104640) (.leaf 1119560)) (.node 1132850 (.leaf 1122250) (.leaf 1132850))))))))

private def t69 : NTree :=
  (.node 508124 (.node 263504 (.node 135749 (.node 88139 (.node 66719 (.leaf 48089) (.node 86429 (.leaf 66719) (.leaf 86429))) (.node 95084 (.node 88529 (.leaf 88139) (.leaf 88529)) (.node 118934 (.leaf 95084) (.leaf 118934)))) (.node 215759 (.node 195749 (.node 139244 (.leaf 135749) (.leaf 139244)) (.node 210539 (.leaf 195749) (.leaf 210539))) (.node 233234 (.node 219344 (.leaf 215759) (.leaf 219344)) (.node 240014 (.leaf 233234) (.leaf 240014))))) (.node 437849 (.node 339899 (.node 314399 (.node 275144 (.leaf 263504) (.leaf 275144)) (.node 319244 (.leaf 314399) (.leaf 319244))) (.node 369689 (.node 355874 (.leaf 339899) (.leaf 355874)) (.node 393809 (.leaf 369689) (.leaf 393809)))) (.node 481754 (.node 472274 (.node 463979 (.leaf 437849) (.leaf 463979)) (.node 480029 (.leaf 472274) (.leaf 480029))) (.node 501044 (.node 493004 (.leaf 481754) (.leaf 493004)) (.node 506519 (.leaf 501044) (.leaf 506519)))))) (.node 912389 (.node 685784 (.node 633089 (.node 613679 (.node 545069 (.leaf 508124) (.leaf 545069)) (.node 628964 (.leaf 613679) (.leaf 628964))) (.node 667289 (.node 638489 (.leaf 633089) (.leaf 638489)) (.node 682529 (.leaf 667289) (.leaf 682529)))) (.node 759824 (.node 727364 (.node 722699 (.leaf 685784) (.leaf 722699)) (.node 747434 (.leaf 727364) (.leaf 747434))) (.node 820019 (.node 787619 (.leaf 759824) (.leaf 787619)) (.node 843854 (.leaf 820019) (.leaf 843854))))) (.node 999884 (.node 960224 (.node 933389 (.node 932129 (.leaf 912389) (.leaf 932129)) (.node 946859 (.leaf 933389) (.leaf 946859))) (.node 970859 (.node 963509 (.leaf 960224) (.leaf 963509)) (.node 991424 (.leaf 970859) (.leaf 991424)))) (.node 1086659 (.node 1026764 (.node 1017044 (.leaf 999884) (.leaf 1017044)) (.node 1055939 (.leaf 1026764) (.leaf 1055939))) (.node 1143989 (.node 1133204 (.leaf 1086659) (.leaf 1133204)) (.node 1149149 (.leaf 1143989) (.leaf 1149149)))))))

private def t70 : NTree :=
  (.node 640430 (.node 203090 (.node 117265 (.leaf 78580) (.node 140630 (.leaf 117265) (.leaf 140630))) (.node 434830 (.leaf 203090) (.node 470035 (.leaf 434830) (.leaf 470035)))) (.node 996215 (.node 687130 (.leaf 640430) (.node 860675 (.leaf 687130) (.leaf 860675))) (.node 1139305 (.node 1124635 (.leaf 996215) (.leaf 1124635)) (.node 1167725 (.leaf 1139305) (.leaf 1167725)))))

private def t72 : NTree :=
  (.node 656009 (.node 360314 (.node 226919 (.node 140654 (.node 84194 (.node 78664 (.leaf 69254) (.leaf 78664)) (.node 113459 (.leaf 84194) (.node 125294 (.leaf 113459) (.leaf 125294)))) (.node 202049 (.node 166394 (.leaf 140654) (.node 170879 (.leaf 166394) (.leaf 170879))) (.node 211454 (.leaf 202049) (.node 220520 (.leaf 211454) (.leaf 220520))))) (.node 260069 (.node 250769 (.node 234659 (.leaf 226919) (.node 248804 (.leaf 234659) (.leaf 248804))) (.node 252539 (.leaf 250769) (.node 259529 (.leaf 252539) (.leaf 259529)))) (.node 322229 (.node 262904 (.leaf 260069) (.node 275834 (.leaf 262904) (.leaf 275834))) (.node 356474 (.leaf 322229) (.node 357643 (.leaf 356474) (.leaf 357643)))))) (.node 465659 (.node 410645 (.node 382514 (.node 362699 (.leaf 360314) (.node 373709 (.leaf 362699) (.leaf 373709))) (.node 398248 (.leaf 382514) (.node 399179 (.leaf 398248) (.leaf 399179)))) (.node 426274 (.node 420959 (.leaf 410645) (.node 426259 (.leaf 420959) (.leaf 426259))) (.node 454004 (.leaf 426274) (.node 455615 (.leaf 454004) (.leaf 455615))))) (.node 544730 (.node 526949 (.node 471629 (.leaf 465659) (.node 523169 (.leaf 471629) (.leaf 523169))) (.node 538364 (.leaf 526949) (.node 542294 (.leaf 538364) (.leaf 542294)))) (.node 563204 (.node 551669 (.leaf 544730) (.node 559814 (.leaf 551669) (.leaf 559814))) (.node 646604 (.leaf 563204) (.node 650239 (.leaf 646604) (.leaf 650239))))))) (.node 974384 (.node 800669 (.node 721244 (.node 697094 (.node 691889 (.leaf 656009) (.node 695684 (.leaf 691889) (.leaf 695684))) (.node 715259 (.leaf 697094) (.node 720629 (.leaf 715259) (.leaf 720629)))) (.node 769184 (.node 727709 (.leaf 721244) (.node 750644 (.leaf 727709) (.leaf 750644))) (.node 790319 (.leaf 769184) (.node 800354 (.leaf 790319) (.leaf 800354))))) (.node 887353 (.node 834044 (.node 808094 (.leaf 800669) (.node 830999 (.leaf 808094) (.leaf 830999))) (.node 870455 (.leaf 834044) (.node 884984 (.leaf 870455) (.leaf 884984)))) (.node 935819 (.node 928214 (.leaf 887353) (.node 933394 (.leaf 928214) (.leaf 933394))) (.node 943424 (.leaf 935819) (.node 945809 (.leaf 943424) (.leaf 945809)))))) (.node 1105649 (.node 1055068 (.node 1014509 (.node 984914 (.leaf 974384) (.node 1007969 (.leaf 984914) (.leaf 1007969))) (.node 1046339 (.leaf 1014509) (.node 1053899 (.leaf 1046339) (.leaf 1053899)))) (.node 1073399 (.node 1057784 (.leaf 1055068) (.node 1068959 (.leaf 1057784) (.leaf 1068959))) (.node 1093753 (.leaf 1073399) (.node 1098119 (.leaf 1093753) (.leaf 1098119))))) (.node 1159769 (.node 1125344 (.node 1117484 (.leaf 1105649) (.node 1119629 (.leaf 1117484) (.leaf 1119629))) (.node 1126574 (.leaf 1125344) (.node 1155944 (.leaf 1126574) (.leaf 1155944)))) (.node 1173674 (.node 1167764 (.leaf 1159769) (.node 1170749 (.leaf 1167764) (.leaf 1170749))) (.node 1177049 (.leaf 1173674) (.node 1178399 (.leaf 1177049) (.leaf 1178399))))))))

private def t74 : NTree :=
  (.node 1084475 (.leaf 454564) (.leaf 1084475))

private def t75 : NTree :=
  (.leaf 1119635)

private def t76 : NTree :=
  (.node 691270 (.node 217550 (.leaf 166045) (.node 621665 (.leaf 217550) (.leaf 621665))) (.node 863900 (.leaf 691270) (.node 1051790 (.leaf 863900) (.leaf 1051790))))

private def t78 : NTree :=
  (.node 404630 (.leaf 73255) (.leaf 404630))

private def t80 : NTree :=
  (.node 618059 (.node 298574 (.node 214154 (.node 89744 (.node 70754 (.node 65759 (.node 56354 (.leaf 52904) (.leaf 56354)) (.node 70544 (.leaf 65759) (.leaf 70544))) (.node 75494 (.node 73529 (.leaf 70754) (.leaf 73529)) (.node 81269 (.leaf 75494) (.leaf 81269)))) (.node 144899 (.node 106994 (.node 97124 (.leaf 89744) (.leaf 97124)) (.node 141509 (.leaf 106994) (.leaf 141509))) (.node 149204 (.node 146564 (.leaf 144899) (.leaf 146564)) (.node 189059 (.leaf 149204) (.leaf 189059))))) (.node 262889 (.node 230699 (.node 221264 (.node 220244 (.leaf 214154) (.leaf 220244)) (.node 222305 (.leaf 221264) (.leaf 222305))) (.node 255659 (.node 237149 (.leaf 230699) (.leaf 237149)) (.node 258704 (.leaf 255659) (.leaf 258704)))) (.node 275324 (.node 266929 (.node 266384 (.leaf 262889) (.leaf 266384)) (.node 274933 (.leaf 266929) (.leaf 274933))) (.node 289964 (.node 282254 (.leaf 275324) (.leaf 282254)) (.node 295439 (.leaf 289964) (.leaf 295439)))))) (.node 433874 (.node 358499 (.node 342989 (.node 331544 (.node 323774 (.leaf 298574) (.leaf 323774)) (.node 339209 (.leaf 331544) (.leaf 339209))) (.node 348479 (.node 348044 (.leaf 342989) (.leaf 348044)) (.node 354239 (.leaf 348479) (.leaf 354239)))) (.node 396200 (.node 364304 (.node 360914 (.leaf 358499) (.leaf 360914)) (.node 380264 (.leaf 364304) (.leaf 380264))) (.node 413084 (.node 397094 (.leaf 396200) (.leaf 397094)) (.node 430235 (.leaf 413084) (.leaf 430235))))) (.node 511109 (.node 481244 (.node 474464 (.node 461564 (.leaf 433874) (.leaf 461564)) (.node 476444 (.leaf 474464) (.leaf 476444))) (.node 492449 (.node 485429 (.leaf 481244) (.leaf 485429)) (.node 506849 (.leaf 492449) (.leaf 506849)))) (.node 552794 (.node 529229 (.node 521489 (.leaf 511109) (.leaf 521489)) (.node 535079 (.leaf 529229) (.leaf 535079))) (.node 558164 (.node 554384 (.leaf 552794) (.leaf 554384)) (.node 566699 (.leaf 558164) (.node 615359 (.leaf 566699) (.leaf 615359)))))))) (.node 849994 (.node 740353 (.node 699104 (.node 647714 (.node 644255 (.node 622994 (.leaf 618059) (.leaf 622994)) (.node 645395 (.leaf 644255) (.leaf 645395))) (.node 683024 (.node 654584 (.leaf 647714) (.leaf 654584)) (.node 698399 (.leaf 683024) (.leaf 698399)))) (.node 724139 (.node 719144 (.node 710624 (.leaf 699104) (.leaf 710624)) (.node 721319 (.leaf 719144) (.leaf 721319))) (.node 728609 (.node 726734 (.leaf 724139) (.leaf 726734)) (.node 740279 (.leaf 728609) (.leaf 740279))))) (.node 764114 (.node 744710 (.node 740909 (.node 740489 (.leaf 740353) (.leaf 740489)) (.node 744620 (.leaf 740909) (.leaf 744620))) (.node 755564 (.node 752639 (.leaf 744710) (.leaf 752639)) (.node 763814 (.leaf 755564) (.leaf 763814)))) (.node 806729 (.node 788614 (.node 770249 (.leaf 764114) (.leaf 770249)) (.node 796334 (.leaf 788614) (.leaf 796334))) (.node 843299 (.node 810748 (.leaf 806729) (.leaf 810748)) (.node 845429 (.leaf 843299) (.leaf 845429)))))) (.node 964634 (.node 907754 (.node 866434 (.node 854489 (.node 852133 (.leaf 849994) (.leaf 852133)) (.node 858254 (.leaf 854489) (.leaf 858254))) (.node 891913 (.node 867268 (.leaf 866434) (.leaf 867268)) (.node 903260 (.leaf 891913) (.leaf 903260)))) (.node 939869 (.node 929495 (.node 927590 (.leaf 907754) (.leaf 927590)) (.node 931304 (.leaf 929495) (.leaf 931304))) (.node 945314 (.node 940814 (.leaf 939869) (.leaf 940814)) (.node 959054 (.leaf 945314) (.leaf 959054))))) (.node 1056599 (.node 1014179 (.node 973004 (.node 966194 (.leaf 964634) (.leaf 966194)) (.node 1008404 (.leaf 973004) (.leaf 1008404))) (.node 1024364 (.node 1018109 (.leaf 1014179) (.leaf 1018109)) (.node 1054670 (.leaf 1024364) (.leaf 1054670)))) (.node 1113059 (.node 1097954 (.node 1082323 (.leaf 1056599) (.leaf 1082323)) (.node 1099919 (.leaf 1097954) (.leaf 1099919))) (.node 1122089 (.node 1118474 (.leaf 1113059) (.leaf 1118474)) (.node 1166473 (.leaf 1122089) (.node 1181674 (.leaf 1166473) (.leaf 1181674)))))))))

private def t82 : NTree :=
  (.node 416833 (.node 190604 (.node 111239 (.leaf 69134) (.node 140414 (.leaf 111239) (.leaf 140414))) (.node 308314 (.node 222644 (.leaf 190604) (.leaf 222644)) (.node 323729 (.leaf 308314) (.leaf 323729)))) (.node 765254 (.node 492028 (.node 486209 (.leaf 416833) (.leaf 486209)) (.node 659728 (.leaf 492028) (.leaf 659728))) (.node 973813 (.node 972419 (.leaf 765254) (.leaf 972419)) (.node 1034854 (.leaf 973813) (.leaf 1034854)))))

private def t83 : NTree :=
  (.node 292361 (.node 219245 (.leaf 124640) (.node 268946 (.leaf 219245) (.leaf 268946))) (.node 481406 (.leaf 292361) (.node 705035 (.leaf 481406) (.leaf 705035))))

private def t84 : NTree :=
  (.node 355625 (.node 241030 (.node 132125 (.node 111955 (.leaf 67055) (.leaf 111955)) (.node 132845 (.leaf 132125) (.leaf 132845))) (.node 274145 (.node 259460 (.leaf 241030) (.leaf 259460)) (.node 275525 (.leaf 274145) (.node 304510 (.leaf 275525) (.leaf 304510))))) (.node 614045 (.node 417655 (.node 370465 (.leaf 355625) (.leaf 370465)) (.node 553405 (.leaf 417655) (.leaf 553405))) (.node 759565 (.node 617050 (.leaf 614045) (.leaf 617050)) (.node 989590 (.leaf 759565) (.node 1100110 (.leaf 989590) (.leaf 1100110))))))

private def t86 : NTree :=
  (.node 732955 (.leaf 657025) (.leaf 732955))

private def t87 : NTree :=
  (.node 232544 (.leaf 94739) (.node 467399 (.leaf 232544) (.leaf 467399)))

private def t88 : NTree :=
  (.node 333704 (.node 226669 (.node 148220 (.leaf 125584) (.node 152549 (.leaf 148220) (.leaf 152549))) (.node 277664 (.node 237335 (.leaf 226669) (.leaf 237335)) (.node 287879 (.leaf 277664) (.leaf 287879)))) (.node 708329 (.node 496438 (.node 335188 (.leaf 333704) (.leaf 335188)) (.node 621313 (.leaf 496438) (.leaf 621313))) (.node 813209 (.node 736349 (.leaf 708329) (.leaf 736349)) (.node 858604 (.leaf 813209) (.leaf 858604)))))

private def t89 : NTree :=
  (.node 954065 (.node 767171 (.leaf 492050) (.leaf 767171)) (.node 982160 (.leaf 954065) (.node 1027181 (.leaf 982160) (.leaf 1027181))))

private def t90 : NTree :=
  (.node 923323 (.node 556454 (.node 332999 (.leaf 277154) (.leaf 332999)) (.node 709064 (.leaf 556454) (.node 852269 (.leaf 709064) (.leaf 852269)))) (.node 1069805 (.node 996704 (.leaf 923323) (.leaf 996704)) (.node 1089299 (.leaf 1069805) (.node 1115219 (.leaf 1089299) (.leaf 1115219)))))

private def t92 : NTree :=
  (.node 639830 (.leaf 79645) (.node 1177520 (.leaf 639830) (.leaf 1177520)))

private def t93 : NTree :=
  (.leaf 53879)

private def t94 : NTree :=
  (.node 863470 (.leaf 379430) (.leaf 863470))

private def t96 : NTree :=
  (.node 645244 (.node 372328 (.node 236825 (.node 128404 (.node 88199 (.node 54470 (.node 52190 (.leaf 49550) (.leaf 52190)) (.node 56293 (.leaf 54470) (.node 75724 (.leaf 56293) (.leaf 75724)))) (.node 118619 (.node 115754 (.leaf 88199) (.leaf 115754)) (.node 120599 (.leaf 118619) (.node 126524 (.leaf 120599) (.leaf 126524))))) (.node 176669 (.node 161099 (.node 137854 (.leaf 128404) (.leaf 137854)) (.node 167114 (.leaf 161099) (.node 170444 (.leaf 167114) (.leaf 170444)))) (.node 198209 (.node 197264 (.leaf 176669) (.leaf 197264)) (.node 201959 (.leaf 198209) (.node 210509 (.leaf 201959) (.leaf 210509)))))) (.node 289004 (.node 261944 (.node 243344 (.node 239384 (.leaf 236825) (.leaf 239384)) (.node 250679 (.leaf 243344) (.node 260779 (.leaf 250679) (.leaf 260779)))) (.node 272609 (.node 267179 (.leaf 261944) (.leaf 267179)) (.node 276944 (.leaf 272609) (.node 277169 (.leaf 276944) (.leaf 277169))))) (.node 340280 (.node 323645 (.node 293804 (.leaf 289004) (.leaf 293804)) (.node 324509 (.leaf 323645) (.node 333044 (.leaf 324509) (.leaf 333044)))) (.node 356534 (.node 353908 (.leaf 340280) (.leaf 353908)) (.node 360659 (.leaf 356534) (.node 371279 (.leaf 360659) (.leaf 371279))))))) (.node 498559 (.node 442124 (.node 400430 (.node 396239 (.node 383789 (.leaf 372328) (.leaf 383789)) (.node 398729 (.leaf 396239) (.node 399785 (.leaf 398729) (.leaf 399785)))) (.node 416384 (.node 406064 (.leaf 400430) (.leaf 406064)) (.node 432419 (.leaf 416384) (.node 440339 (.leaf 432419) (.leaf 440339))))) (.node 465749 (.node 446654 (.node 444763 (.leaf 442124) (.leaf 444763)) (.node 451649 (.leaf 446654) (.node 463919 (.leaf 451649) (.leaf 463919)))) (.node 488834 (.node 478769 (.leaf 465749) (.leaf 478769)) (.node 495104 (.leaf 488834) (.node 495898 (.leaf 495104) (.leaf 495898)))))) (.node 556199 (.node 523634 (.node 504539 (.node 502169 (.leaf 498559) (.leaf 502169)) (.node 505379 (.leaf 504539) (.node 516599 (.leaf 505379) (.leaf 516599)))) (.node 534524 (.node 526228 (.leaf 523634) (.leaf 526228)) (.node 542279 (.leaf 534524) (.node 547529 (.leaf 542279) (.leaf 547529))))) (.node 613904 (.node 568640 (.node 556484 (.leaf 556199) (.leaf 556484)) (.node 613693 (.leaf 568640) (.node 613724 (.leaf 613693) (.leaf 613724)))) (.node 628364 (.node 614759 (.leaf 613904) (.leaf 614759)) (.node 628724 (.leaf 628364) (.node 634513 (.leaf 628724) (.leaf 634513)))))))) (.node 925259 (.node 777259 (.node 709154 (.node 670769 (.node 654719 (.node 651164 (.leaf 645244) (.leaf 651164)) (.node 666689 (.leaf 654719) (.node 669119 (.leaf 666689) (.leaf 669119)))) (.node 679199 (.node 679130 (.leaf 670769) (.leaf 679130)) (.node 688979 (.leaf 679199) (.node 689789 (.leaf 688979) (.leaf 689789))))) (.node 758420 (.node 723464 (.node 715214 (.leaf 709154) (.leaf 715214)) (.node 736019 (.leaf 723464) (.node 739784 (.leaf 736019) (.leaf 739784)))) (.node 769214 (.node 759749 (.leaf 758420) (.leaf 759749)) (.node 773609 (.leaf 769214) (.node 776899 (.leaf 773609) (.leaf 776899)))))) (.node 849164 (.node 822104 (.node 789584 (.node 785624 (.leaf 777259) (.leaf 785624)) (.node 808334 (.leaf 789584) (.node 814274 (.leaf 808334) (.leaf 814274)))) (.node 826469 (.node 822839 (.leaf 822104) (.leaf 822839)) (.node 833810 (.leaf 826469) (.node 838499 (.leaf 833810) (.leaf 838499))))) (.node 911354 (.node 862685 (.node 858725 (.leaf 849164) (.leaf 858725)) (.node 895454 (.leaf 862685) (.node 905129 (.leaf 895454) (.leaf 905129)))) (.node 915059 (.node 914309 (.leaf 911354) (.leaf 914309)) (.node 920954 (.leaf 915059) (.node 924209 (.leaf 920954) (.leaf 924209))))))) (.node 1024564 (.node 974399 (.node 959684 (.node 934754 (.node 930464 (.leaf 925259) (.leaf 930464)) (.node 944219 (.leaf 934754) (.node 952634 (.leaf 944219) (.leaf 952634)))) (.node 964843 (.node 961214 (.leaf 959684) (.leaf 961214)) (.node 970739 (.leaf 964843) (.node 972139 (.leaf 970739) (.leaf 972139))))) (.node 994079 (.node 980549 (.node 977669 (.leaf 974399) (.leaf 977669)) (.node 980834 (.leaf 980549) (.node 982649 (.leaf 980834) (.leaf 982649)))) (.node 997310 (.node 995519 (.leaf 994079) (.leaf 995519)) (.node 1009124 (.leaf 997310) (.node 1023134 (.leaf 1009124) (.leaf 1023134)))))) (.node 1094264 (.node 1047404 (.node 1033199 (.node 1030964 (.leaf 1024564) (.leaf 1030964)) (.node 1045469 (.leaf 1033199) (.node 1047029 (.leaf 1045469) (.leaf 1047029)))) (.node 1056703 (.node 1051979 (.leaf 1047404) (.leaf 1051979)) (.node 1066454 (.leaf 1056703) (.node 1089254 (.leaf 1066454) (.leaf 1089254))))) (.node 1115114 (.node 1103714 (.node 1094354 (.leaf 1094264) (.leaf 1094354)) (.node 1104065 (.leaf 1103714) (.node 1114544 (.leaf 1104065) (.leaf 1114544)))) (.node 1146944 (.node 1138124 (.leaf 1115114) (.leaf 1138124)) (.node 1154584 (.leaf 1146944) (.node 1177859 (.leaf 1154584) (.leaf 1177859)))))))))

private def t98 : NTree :=
  (.node 560104 (.node 422884 (.node 288254 (.leaf 160783) (.node 358099 (.leaf 288254) (.leaf 358099))) (.node 527399 (.node 466783 (.leaf 422884) (.leaf 466783)) (.node 533548 (.leaf 527399) (.leaf 533548)))) (.node 833114 (.node 648634 (.node 619409 (.leaf 560104) (.leaf 619409)) (.node 782329 (.leaf 648634) (.leaf 782329))) (.node 1041784 (.node 944773 (.leaf 833114) (.leaf 944773)) (.node 1165453 (.leaf 1041784) (.leaf 1165453)))))

private def t99 : NTree :=
  (.node 635486 (.node 401405 (.node 296285 (.leaf 278186) (.node 369401 (.leaf 296285) (.leaf 369401))) (.node 528386 (.leaf 401405) (.node 562370 (.leaf 528386) (.leaf 562370)))) (.node 928166 (.node 709655 (.leaf 635486) (.node 855050 (.leaf 709655) (.leaf 855050))) (.node 1053950 (.leaf 928166) (.node 1127066 (.leaf 1053950) (.leaf 1127066)))))

private def t100 : NTree :=
  (.node 711890 (.node 496475 (.node 313750 (.node 218240 (.leaf 93970) (.node 299515 (.leaf 218240) (.leaf 299515))) (.node 414560 (.node 361330 (.leaf 313750) (.leaf 361330)) (.node 455155 (.leaf 414560) (.leaf 455155)))) (.node 639400 (.node 499370 (.leaf 496475) (.node 501845 (.leaf 499370) (.leaf 501845))) (.node 687785 (.node 640115 (.leaf 639400) (.leaf 640115)) (.node 699070 (.leaf 687785) (.leaf 699070))))) (.node 874915 (.node 790105 (.node 761990 (.leaf 711890) (.node 763190 (.leaf 761990) (.leaf 763190))) (.node 840250 (.node 790120 (.leaf 790105) (.leaf 790120)) (.node 866470 (.leaf 840250) (.leaf 866470)))) (.node 922960 (.node 879365 (.leaf 874915) (.node 900320 (.leaf 879365) (.leaf 900320))) (.node 1114535 (.node 1087435 (.leaf 922960) (.leaf 1087435)) (.node 1119320 (.leaf 1114535) (.leaf 1119320))))))

private def t102 : NTree :=
  (.node 786505 (.node 691015 (.leaf 495040) (.node 760265 (.leaf 691015) (.leaf 760265))) (.node 1050115 (.node 961585 (.leaf 786505) (.leaf 961585)) (.node 1074085 (.leaf 1050115) (.leaf 1074085))))

private def t103 : NTree :=
  (.node 728084 (.node 362969 (.leaf 276419) (.node 461459 (.leaf 362969) (.leaf 461459))) (.node 752054 (.leaf 728084) (.node 965819 (.leaf 752054) (.leaf 965819))))

private def t104 : NTree :=
  (.node 616244 (.node 318868 (.node 227744 (.node 166595 (.leaf 93494) (.leaf 166595)) (.node 307049 (.leaf 227744) (.leaf 307049))) (.node 526454 (.node 413284 (.leaf 318868) (.leaf 413284)) (.node 562558 (.leaf 526454) (.leaf 562558)))) (.node 850594 (.node 727759 (.node 641609 (.leaf 616244) (.leaf 641609)) (.node 832724 (.leaf 727759) (.leaf 832724))) (.node 1007309 (.node 910423 (.leaf 850594) (.leaf 910423)) (.node 1073069 (.leaf 1007309) (.node 1126409 (.leaf 1073069) (.leaf 1126409))))))

private def t105 : NTree :=
  (.node 304130 (.node 187460 (.leaf 107000) (.leaf 187460)) (.node 377246 (.leaf 304130) (.node 649196 (.leaf 377246) (.leaf 649196))))

private def t106 : NTree :=
  (.node 121730 (.node 117539 (.leaf 56504) (.leaf 117539)) (.node 649634 (.leaf 121730) (.node 680953 (.leaf 649634) (.leaf 680953))))

private def t108 : NTree :=
  (.node 504355 (.leaf 303035) (.node 1094695 (.leaf 504355) (.leaf 1094695)))

private def t109 : NTree :=
  (.leaf 744569)

private def t110 : NTree :=
  (.leaf 838505)

private def t112 : NTree :=
  (.node 771694 (.node 483499 (.node 380894 (.node 276239 (.leaf 189374) (.node 365849 (.leaf 276239) (.leaf 365849))) (.node 425669 (.leaf 380894) (.node 438950 (.leaf 425669) (.leaf 438950)))) (.node 684479 (.node 552644 (.leaf 483499) (.node 625918 (.leaf 552644) (.leaf 625918))) (.node 695533 (.leaf 684479) (.node 731864 (.leaf 695533) (.leaf 731864))))) (.node 1008349 (.node 860824 (.node 772799 (.leaf 771694) (.node 802709 (.leaf 772799) (.leaf 802709))) (.node 880213 (.leaf 860824) (.node 976274 (.leaf 880213) (.leaf 976274)))) (.node 1105454 (.node 1012408 (.leaf 1008349) (.node 1071914 (.leaf 1012408) (.leaf 1071914))) (.node 1108609 (.node 1106764 (.leaf 1105454) (.leaf 1106764)) (.node 1119178 (.leaf 1108609) (.leaf 1119178))))))

private def t113 : NTree :=
  (.node 1068911 (.node 935660 (.node 691586 (.leaf 85571) (.node 852776 (.leaf 691586) (.leaf 852776))) (.node 995795 (.leaf 935660) (.node 1008776 (.leaf 995795) (.leaf 1008776)))) (.node 1159040 (.node 1094255 (.leaf 1068911) (.node 1125395 (.leaf 1094255) (.leaf 1125395))) (.node 1167371 (.leaf 1159040) (.node 1174625 (.leaf 1167371) (.leaf 1174625)))))

private def t114 : NTree :=
  (.node 323804 (.node 141524 (.node 113654 (.leaf 70679) (.leaf 113654)) (.node 227309 (.leaf 141524) (.leaf 227309))) (.node 1147769 (.node 647774 (.leaf 323804) (.leaf 647774)) (.node 1156709 (.leaf 1147769) (.node 1174589 (.leaf 1156709) (.leaf 1174589)))))

private def t116 : NTree :=
  (.node 758710 (.node 546280 (.node 378775 (.leaf 135955) (.leaf 378775)) (.node 615850 (.leaf 546280) (.leaf 615850))) (.node 1090235 (.node 841390 (.leaf 758710) (.leaf 841390)) (.node 1176400 (.leaf 1090235) (.leaf 1176400))))

private def t117 : NTree :=
  (.node 799349 (.node 526139 (.node 379214 (.leaf 169229) (.leaf 379214)) (.node 674489 (.leaf 526139) (.leaf 674489))) (.node 927119 (.node 832484 (.leaf 799349) (.leaf 832484)) (.node 1054424 (.leaf 927119) (.leaf 1054424))))

private def t118 : NTree :=
  (.node 762130 (.leaf 324575) (.leaf 762130))

private def t120 : NTree :=
  (.node 303359 (.node 150524 (.leaf 54884) (.leaf 150524)) (.node 758390 (.leaf 303359) (.node 822118 (.leaf 758390) (.leaf 822118))))

private def t122 : NTree :=
  (.leaf 173938)

private def t123 : NTree :=
  (.leaf 143906)

private def t124 : NTree :=
  (.node 494920 (.leaf 160130) (.leaf 494920))

private def t126 : NTree :=
  (.leaf 1138810)

private def t127 : NTree :=
  (.leaf 1181894)

private def tree (m : ℕ) : NTree :=
  if m < 64 then
    if m < 32 then
      if m < 16 then
        if m < 8 then
          if m < 4 then
            if m < 2 then
              if m < 1 then
                .nil
              else
                t1
            else
              if m < 3 then
                t2
              else
                .nil
          else
            if m < 6 then
              if m < 5 then
                t4
              else
                t5
            else
              if m < 7 then
                t6
              else
                .nil
        else
          if m < 12 then
            if m < 10 then
              if m < 9 then
                t8
              else
                .nil
            else
              if m < 11 then
                t10
              else
                t11
          else
            if m < 14 then
              if m < 13 then
                t12
              else
                .nil
            else
              if m < 15 then
                t14
              else
                t15
      else
        if m < 24 then
          if m < 20 then
            if m < 18 then
              if m < 17 then
                t16
              else
                .nil
            else
              if m < 19 then
                t18
              else
                t19
          else
            if m < 22 then
              if m < 21 then
                t20
              else
                .nil
            else
              if m < 23 then
                t22
              else
                t23
        else
          if m < 28 then
            if m < 26 then
              if m < 25 then
                t24
              else
                t25
            else
              if m < 27 then
                t26
              else
                .nil
          else
            if m < 30 then
              if m < 29 then
                t28
              else
                t29
            else
              if m < 31 then
                t30
              else
                .nil
    else
      if m < 48 then
        if m < 40 then
          if m < 36 then
            if m < 34 then
              if m < 33 then
                t32
              else
                .nil
            else
              if m < 35 then
                t34
              else
                t35
          else
            if m < 38 then
              if m < 37 then
                t36
              else
                .nil
            else
              if m < 39 then
                t38
              else
                t39
        else
          if m < 44 then
            if m < 42 then
              if m < 41 then
                t40
              else
                t41
            else
              if m < 43 then
                t42
              else
                .nil
          else
            if m < 46 then
              if m < 45 then
                t44
              else
                t45
            else
              if m < 47 then
                t46
              else
                .nil
      else
        if m < 56 then
          if m < 52 then
            if m < 50 then
              if m < 49 then
                t48
              else
                t49
            else
              if m < 51 then
                t50
              else
                .nil
          else
            if m < 54 then
              if m < 53 then
                t52
              else
                t53
            else
              if m < 55 then
                t54
              else
                .nil
        else
          if m < 60 then
            if m < 58 then
              if m < 57 then
                t56
              else
                .nil
            else
              if m < 59 then
                t58
              else
                t59
          else
            if m < 62 then
              if m < 61 then
                t60
              else
                .nil
            else
              if m < 63 then
                .nil
              else
                t63
  else
    if m < 96 then
      if m < 80 then
        if m < 72 then
          if m < 68 then
            if m < 66 then
              if m < 65 then
                t64
              else
                t65
            else
              if m < 67 then
                t66
              else
                .nil
          else
            if m < 70 then
              if m < 69 then
                t68
              else
                t69
            else
              if m < 71 then
                t70
              else
                .nil
        else
          if m < 76 then
            if m < 74 then
              if m < 73 then
                t72
              else
                .nil
            else
              if m < 75 then
                t74
              else
                t75
          else
            if m < 78 then
              if m < 77 then
                t76
              else
                .nil
            else
              if m < 79 then
                t78
              else
                .nil
      else
        if m < 88 then
          if m < 84 then
            if m < 82 then
              if m < 81 then
                t80
              else
                .nil
            else
              if m < 83 then
                t82
              else
                t83
          else
            if m < 86 then
              if m < 85 then
                t84
              else
                .nil
            else
              if m < 87 then
                t86
              else
                t87
        else
          if m < 92 then
            if m < 90 then
              if m < 89 then
                t88
              else
                t89
            else
              if m < 91 then
                t90
              else
                .nil
          else
            if m < 94 then
              if m < 93 then
                t92
              else
                t93
            else
              if m < 95 then
                t94
              else
                .nil
    else
      if m < 112 then
        if m < 104 then
          if m < 100 then
            if m < 98 then
              if m < 97 then
                t96
              else
                .nil
            else
              if m < 99 then
                t98
              else
                t99
          else
            if m < 102 then
              if m < 101 then
                t100
              else
                .nil
            else
              if m < 103 then
                t102
              else
                t103
        else
          if m < 108 then
            if m < 106 then
              if m < 105 then
                t104
              else
                t105
            else
              if m < 107 then
                t106
              else
                .nil
          else
            if m < 110 then
              if m < 109 then
                t108
              else
                t109
            else
              if m < 111 then
                t110
              else
                .nil
      else
        if m < 120 then
          if m < 116 then
            if m < 114 then
              if m < 113 then
                t112
              else
                t113
            else
              if m < 115 then
                t114
              else
                .nil
          else
            if m < 118 then
              if m < 117 then
                t116
              else
                t117
            else
              if m < 119 then
                t118
              else
                .nil
        else
          if m < 124 then
            if m < 122 then
              if m < 121 then
                t120
              else
                .nil
            else
              if m < 123 then
                t122
              else
                t123
          else
            if m < 126 then
              if m < 125 then
                t124
              else
                .nil
            else
              if m < 127 then
                t126
              else
                t127

private theorem hdmod : ∀ u : Fin 128, dmod u.val = maskMod6 primes u.val := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s1 : (tree 1).all (closedRow6 7 dmod tree 1) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s2 : (tree 2).all (closedRow6 7 dmod tree 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : (tree 4).all (closedRow6 7 dmod tree 4) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s5 : (tree 5).all (closedRow6 7 dmod tree 5) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : (tree 6).all (closedRow6 7 dmod tree 6) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : (tree 8).all (closedRow6 7 dmod tree 8) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : (tree 10).all (closedRow6 7 dmod tree 10) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s11 : (tree 11).all (closedRow6 7 dmod tree 11) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : (tree 12).all (closedRow6 7 dmod tree 12) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : (tree 14).all (closedRow6 7 dmod tree 14) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s15 : (tree 15).all (closedRow6 7 dmod tree 15) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : (tree 16).all (closedRow6 7 dmod tree 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : (tree 18).all (closedRow6 7 dmod tree 18) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s19 : (tree 19).all (closedRow6 7 dmod tree 19) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : (tree 20).all (closedRow6 7 dmod tree 20) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : (tree 22).all (closedRow6 7 dmod tree 22) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s23 : (tree 23).all (closedRow6 7 dmod tree 23) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : (tree 24).all (closedRow6 7 dmod tree 24) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s25 : (tree 25).all (closedRow6 7 dmod tree 25) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : (tree 26).all (closedRow6 7 dmod tree 26) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : (tree 28).all (closedRow6 7 dmod tree 28) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s29 : (tree 29).all (closedRow6 7 dmod tree 29) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : (tree 30).all (closedRow6 7 dmod tree 30) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : (tree 32).all (closedRow6 7 dmod tree 32) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s34 : (tree 34).all (closedRow6 7 dmod tree 34) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s35 : (tree 35).all (closedRow6 7 dmod tree 35) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : (tree 36).all (closedRow6 7 dmod tree 36) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : (tree 38).all (closedRow6 7 dmod tree 38) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s39 : (tree 39).all (closedRow6 7 dmod tree 39) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : (tree 40).all (closedRow6 7 dmod tree 40) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s41 : (tree 41).all (closedRow6 7 dmod tree 41) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : (tree 42).all (closedRow6 7 dmod tree 42) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : (tree 44).all (closedRow6 7 dmod tree 44) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s45 : (tree 45).all (closedRow6 7 dmod tree 45) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s46 : (tree 46).all (closedRow6 7 dmod tree 46) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : (tree 48).all (closedRow6 7 dmod tree 48) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s49 : (tree 49).all (closedRow6 7 dmod tree 49) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : (tree 50).all (closedRow6 7 dmod tree 50) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s52 : (tree 52).all (closedRow6 7 dmod tree 52) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s53 : (tree 53).all (closedRow6 7 dmod tree 53) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s54 : (tree 54).all (closedRow6 7 dmod tree 54) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : (tree 56).all (closedRow6 7 dmod tree 56) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : (tree 58).all (closedRow6 7 dmod tree 58) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s59 : (tree 59).all (closedRow6 7 dmod tree 59) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : (tree 60).all (closedRow6 7 dmod tree 60) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : (tree 63).all (closedRow6 7 dmod tree 63) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s64 : (tree 64).all (closedRow6 7 dmod tree 64) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s65 : (tree 65).all (closedRow6 7 dmod tree 65) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s66 : (tree 66).all (closedRow6 7 dmod tree 66) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s68 : (tree 68).all (closedRow6 7 dmod tree 68) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s69 : (tree 69).all (closedRow6 7 dmod tree 69) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s70 : (tree 70).all (closedRow6 7 dmod tree 70) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s72 : (tree 72).all (closedRow6 7 dmod tree 72) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s74 : (tree 74).all (closedRow6 7 dmod tree 74) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s75 : (tree 75).all (closedRow6 7 dmod tree 75) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s76 : (tree 76).all (closedRow6 7 dmod tree 76) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s78 : (tree 78).all (closedRow6 7 dmod tree 78) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s80 : (tree 80).all (closedRow6 7 dmod tree 80) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s82 : (tree 82).all (closedRow6 7 dmod tree 82) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s83 : (tree 83).all (closedRow6 7 dmod tree 83) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s84 : (tree 84).all (closedRow6 7 dmod tree 84) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s86 : (tree 86).all (closedRow6 7 dmod tree 86) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s87 : (tree 87).all (closedRow6 7 dmod tree 87) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s88 : (tree 88).all (closedRow6 7 dmod tree 88) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s89 : (tree 89).all (closedRow6 7 dmod tree 89) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s90 : (tree 90).all (closedRow6 7 dmod tree 90) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s92 : (tree 92).all (closedRow6 7 dmod tree 92) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s93 : (tree 93).all (closedRow6 7 dmod tree 93) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s94 : (tree 94).all (closedRow6 7 dmod tree 94) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s96 : (tree 96).all (closedRow6 7 dmod tree 96) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s98 : (tree 98).all (closedRow6 7 dmod tree 98) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s99 : (tree 99).all (closedRow6 7 dmod tree 99) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s100 : (tree 100).all (closedRow6 7 dmod tree 100) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s102 : (tree 102).all (closedRow6 7 dmod tree 102) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s103 : (tree 103).all (closedRow6 7 dmod tree 103) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s104 : (tree 104).all (closedRow6 7 dmod tree 104) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s105 : (tree 105).all (closedRow6 7 dmod tree 105) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s106 : (tree 106).all (closedRow6 7 dmod tree 106) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s108 : (tree 108).all (closedRow6 7 dmod tree 108) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s109 : (tree 109).all (closedRow6 7 dmod tree 109) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s110 : (tree 110).all (closedRow6 7 dmod tree 110) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s112 : (tree 112).all (closedRow6 7 dmod tree 112) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s113 : (tree 113).all (closedRow6 7 dmod tree 113) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s114 : (tree 114).all (closedRow6 7 dmod tree 114) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s116 : (tree 116).all (closedRow6 7 dmod tree 116) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s117 : (tree 117).all (closedRow6 7 dmod tree 117) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s118 : (tree 118).all (closedRow6 7 dmod tree 118) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s120 : (tree 120).all (closedRow6 7 dmod tree 120) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s122 : (tree 122).all (closedRow6 7 dmod tree 122) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s123 : (tree 123).all (closedRow6 7 dmod tree 123) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s124 : (tree 124).all (closedRow6 7 dmod tree 124) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s126 : (tree 126).all (closedRow6 7 dmod tree 126) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s127 : (tree 127).all (closedRow6 7 dmod tree 127) = true := by decide +kernel

private theorem hclosed : ∀ m, 1 ≤ m → m < 128 → (tree m).all (closedRow6 7 dmod tree m) = true :=
  (split_range 1 64 128 (split_range 1 32 64 (split_range 1 16 32 (split_range 1 8 16 (split_range 1 4 8 (split_range 1 2 4 (single_range 1 s1) (split_range 2 3 4 (single_range 2 s2) (single_range 3 rfl))) (split_range 4 6 8 (split_range 4 5 6 (single_range 4 s4) (single_range 5 s5)) (split_range 6 7 8 (single_range 6 s6) (single_range 7 rfl)))) (split_range 8 12 16 (split_range 8 10 12 (split_range 8 9 10 (single_range 8 s8) (single_range 9 rfl)) (split_range 10 11 12 (single_range 10 s10) (single_range 11 s11))) (split_range 12 14 16 (split_range 12 13 14 (single_range 12 s12) (single_range 13 rfl)) (split_range 14 15 16 (single_range 14 s14) (single_range 15 s15))))) (split_range 16 24 32 (split_range 16 20 24 (split_range 16 18 20 (split_range 16 17 18 (single_range 16 s16) (single_range 17 rfl)) (split_range 18 19 20 (single_range 18 s18) (single_range 19 s19))) (split_range 20 22 24 (split_range 20 21 22 (single_range 20 s20) (single_range 21 rfl)) (split_range 22 23 24 (single_range 22 s22) (single_range 23 s23)))) (split_range 24 28 32 (split_range 24 26 28 (split_range 24 25 26 (single_range 24 s24) (single_range 25 s25)) (split_range 26 27 28 (single_range 26 s26) (single_range 27 rfl))) (split_range 28 30 32 (split_range 28 29 30 (single_range 28 s28) (single_range 29 s29)) (split_range 30 31 32 (single_range 30 s30) (single_range 31 rfl)))))) (split_range 32 48 64 (split_range 32 40 48 (split_range 32 36 40 (split_range 32 34 36 (split_range 32 33 34 (single_range 32 s32) (single_range 33 rfl)) (split_range 34 35 36 (single_range 34 s34) (single_range 35 s35))) (split_range 36 38 40 (split_range 36 37 38 (single_range 36 s36) (single_range 37 rfl)) (split_range 38 39 40 (single_range 38 s38) (single_range 39 s39)))) (split_range 40 44 48 (split_range 40 42 44 (split_range 40 41 42 (single_range 40 s40) (single_range 41 s41)) (split_range 42 43 44 (single_range 42 s42) (single_range 43 rfl))) (split_range 44 46 48 (split_range 44 45 46 (single_range 44 s44) (single_range 45 s45)) (split_range 46 47 48 (single_range 46 s46) (single_range 47 rfl))))) (split_range 48 56 64 (split_range 48 52 56 (split_range 48 50 52 (split_range 48 49 50 (single_range 48 s48) (single_range 49 s49)) (split_range 50 51 52 (single_range 50 s50) (single_range 51 rfl))) (split_range 52 54 56 (split_range 52 53 54 (single_range 52 s52) (single_range 53 s53)) (split_range 54 55 56 (single_range 54 s54) (single_range 55 rfl)))) (split_range 56 60 64 (split_range 56 58 60 (split_range 56 57 58 (single_range 56 s56) (single_range 57 rfl)) (split_range 58 59 60 (single_range 58 s58) (single_range 59 s59))) (split_range 60 62 64 (split_range 60 61 62 (single_range 60 s60) (single_range 61 rfl)) (split_range 62 63 64 (single_range 62 rfl) (single_range 63 s63))))))) (split_range 64 96 128 (split_range 64 80 96 (split_range 64 72 80 (split_range 64 68 72 (split_range 64 66 68 (split_range 64 65 66 (single_range 64 s64) (single_range 65 s65)) (split_range 66 67 68 (single_range 66 s66) (single_range 67 rfl))) (split_range 68 70 72 (split_range 68 69 70 (single_range 68 s68) (single_range 69 s69)) (split_range 70 71 72 (single_range 70 s70) (single_range 71 rfl)))) (split_range 72 76 80 (split_range 72 74 76 (split_range 72 73 74 (single_range 72 s72) (single_range 73 rfl)) (split_range 74 75 76 (single_range 74 s74) (single_range 75 s75))) (split_range 76 78 80 (split_range 76 77 78 (single_range 76 s76) (single_range 77 rfl)) (split_range 78 79 80 (single_range 78 s78) (single_range 79 rfl))))) (split_range 80 88 96 (split_range 80 84 88 (split_range 80 82 84 (split_range 80 81 82 (single_range 80 s80) (single_range 81 rfl)) (split_range 82 83 84 (single_range 82 s82) (single_range 83 s83))) (split_range 84 86 88 (split_range 84 85 86 (single_range 84 s84) (single_range 85 rfl)) (split_range 86 87 88 (single_range 86 s86) (single_range 87 s87)))) (split_range 88 92 96 (split_range 88 90 92 (split_range 88 89 90 (single_range 88 s88) (single_range 89 s89)) (split_range 90 91 92 (single_range 90 s90) (single_range 91 rfl))) (split_range 92 94 96 (split_range 92 93 94 (single_range 92 s92) (single_range 93 s93)) (split_range 94 95 96 (single_range 94 s94) (single_range 95 rfl)))))) (split_range 96 112 128 (split_range 96 104 112 (split_range 96 100 104 (split_range 96 98 100 (split_range 96 97 98 (single_range 96 s96) (single_range 97 rfl)) (split_range 98 99 100 (single_range 98 s98) (single_range 99 s99))) (split_range 100 102 104 (split_range 100 101 102 (single_range 100 s100) (single_range 101 rfl)) (split_range 102 103 104 (single_range 102 s102) (single_range 103 s103)))) (split_range 104 108 112 (split_range 104 106 108 (split_range 104 105 106 (single_range 104 s104) (single_range 105 s105)) (split_range 106 107 108 (single_range 106 s106) (single_range 107 rfl))) (split_range 108 110 112 (split_range 108 109 110 (single_range 108 s108) (single_range 109 s109)) (split_range 110 111 112 (single_range 110 s110) (single_range 111 rfl))))) (split_range 112 120 128 (split_range 112 116 120 (split_range 112 114 116 (split_range 112 113 114 (single_range 112 s112) (single_range 113 s113)) (split_range 114 115 116 (single_range 114 s114) (single_range 115 rfl))) (split_range 116 118 120 (split_range 116 117 118 (single_range 116 s116) (single_range 117 s117)) (split_range 118 119 120 (single_range 118 s118) (single_range 119 rfl)))) (split_range 120 124 128 (split_range 120 122 124 (split_range 120 121 122 (single_range 120 s120) (single_range 121 rfl)) (split_range 122 123 124 (single_range 122 s122) (single_range 123 s123))) (split_range 124 126 128 (split_range 124 125 126 (single_range 124 s124) (single_range 125 rfl)) (split_range 126 127 128 (single_range 126 s126) (single_range 127 s127))))))))

theorem test : MultiplierTest Q6 235 :=
  obstruction6 (r := 235) (k := 7) (B := 8) primes dmod tree
    rfl (by decide +kernel) (certified (by decide)) (by decide) (by decide)
    hdmod (by decide +kernel) hclosed

end Case235

namespace Case259

private abbrev primes : List ℕ := [3, 43, 1777, 25781083, 1456235596904319041738812533139, 107636344217840413139193500838915409]

private def dmod (u : ℕ) : Mod5 :=
  if u < 32 then
    if u < 16 then
      if u < 8 then
        if u < 4 then
          if u < 2 then
            if u < 1 then
              (1,1,1,1,1)
            else
              (0,3,3,3,3)
          else
            if u < 3 then
              (1,3,10,4,5)
            else
              (0,4,8,12,15)
        else
          if u < 6 then
            if u < 5 then
              (1,2,6,9,10)
            else
              (0,1,7,1,11)
          else
            if u < 7 then
              (1,1,5,10,12)
            else
              (0,3,4,4,17)
      else
        if u < 12 then
          if u < 10 then
            if u < 9 then
              (1,3,9,3,2)
            else
              (0,4,5,9,6)
          else
            if u < 11 then
              (1,4,2,12,10)
            else
              (0,2,6,10,11)
        else
          if u < 14 then
            if u < 13 then
              (1,1,10,1,1)
            else
              (0,3,8,3,3)
          else
            if u < 15 then
              (1,3,1,4,5)
            else
              (0,4,3,12,15)
    else
      if u < 24 then
        if u < 20 then
          if u < 18 then
            if u < 17 then
              (1,4,7,10,1)
            else
              (0,2,10,4,3)
          else
            if u < 19 then
              (1,2,4,1,5)
            else
              (0,1,1,3,15)
        else
          if u < 22 then
            if u < 21 then
              (1,3,9,12,10)
            else
              (0,4,5,10,11)
          else
            if u < 23 then
              (1,4,2,9,12)
            else
              (0,2,6,1,17)
      else
        if u < 28 then
          if u < 26 then
            if u < 25 then
              (1,2,8,4,2)
            else
              (0,1,2,12,6)
          else
            if u < 27 then
              (1,1,3,3,10)
            else
              (0,3,9,9,11)
        else
          if u < 30 then
            if u < 29 then
              (1,4,4,10,1)
            else
              (0,2,1,4,3)
          else
            if u < 31 then
              (1,2,7,1,5)
            else
              (0,1,10,3,15)
  else
    if u < 48 then
      if u < 40 then
        if u < 36 then
          if u < 34 then
            if u < 33 then
              (1,4,4,4,1)
            else
              (0,2,1,12,3)
          else
            if u < 35 then
              (1,2,7,3,5)
            else
              (0,1,10,9,15)
        else
          if u < 38 then
            if u < 37 then
              (1,3,2,10,10)
            else
              (0,4,6,4,11)
          else
            if u < 39 then
              (1,4,9,1,12)
            else
              (0,2,5,3,17)
      else
        if u < 44 then
          if u < 42 then
            if u < 41 then
              (1,2,3,12,2)
            else
              (0,1,9,10,6)
          else
            if u < 43 then
              (1,1,8,9,10)
            else
              (0,3,2,1,11)
        else
          if u < 46 then
            if u < 45 then
              (1,4,7,4,1)
            else
              (0,2,10,12,3)
          else
            if u < 47 then
              (1,2,4,3,5)
            else
              (0,1,1,9,15)
    else
      if u < 56 then
        if u < 52 then
          if u < 50 then
            if u < 49 then
              (1,1,6,1,1)
            else
              (0,3,7,3,3)
          else
            if u < 51 then
              (1,3,5,4,5)
            else
              (0,4,4,12,15)
        else
          if u < 54 then
            if u < 53 then
              (1,2,3,9,10)
            else
              (0,1,9,1,11)
          else
            if u < 55 then
              (1,1,8,10,12)
            else
              (0,3,2,4,17)
      else
        if u < 60 then
          if u < 58 then
            if u < 57 then
              (1,3,10,3,2)
            else
              (0,4,8,9,6)
          else
            if u < 59 then
              (1,4,1,12,10)
            else
              (0,2,3,10,11)
        else
          if u < 62 then
            if u < 61 then
              (1,1,5,1,1)
            else
              (0,3,4,3,3)
          else
            if u < 63 then
              (1,3,6,4,5)
            else
              (0,4,7,12,15)

private def t1 : NTree :=
  (.node 21884 (.node 11246 (.node 5684 (.node 3935 (.node 3419 (.node 2705 (.node 2474 (.node 2414 (.node 2384 (.leaf 2369) (.leaf 2384)) (.node 2420 (.leaf 2414) (.leaf 2420))) (.node 2669 (.node 2540 (.leaf 2474) (.leaf 2540)) (.node 2690 (.leaf 2669) (.node 2699 (.leaf 2690) (.leaf 2699))))) (.node 2954 (.node 2759 (.node 2714 (.leaf 2705) (.leaf 2714)) (.node 2804 (.leaf 2759) (.node 2849 (.leaf 2804) (.leaf 2849)))) (.node 3035 (.node 2966 (.leaf 2954) (.leaf 2966)) (.node 3071 (.leaf 3035) (.node 3104 (.leaf 3071) (.leaf 3104)))))) (.node 3560 (.node 3500 (.node 3434 (.node 3431 (.leaf 3419) (.leaf 3431)) (.node 3461 (.leaf 3434) (.node 3485 (.leaf 3461) (.leaf 3485)))) (.node 3515 (.node 3506 (.leaf 3500) (.leaf 3506)) (.node 3524 (.leaf 3515) (.node 3530 (.leaf 3524) (.leaf 3530))))) (.node 3620 (.node 3590 (.node 3575 (.leaf 3560) (.leaf 3575)) (.node 3599 (.leaf 3590) (.node 3611 (.leaf 3599) (.leaf 3611)))) (.node 3740 (.node 3656 (.leaf 3620) (.leaf 3656)) (.node 3851 (.leaf 3740) (.node 3896 (.leaf 3851) (.leaf 3896))))))) (.node 4715 (.node 4244 (.node 4070 (.node 4016 (.node 3944 (.leaf 3935) (.leaf 3944)) (.node 4064 (.leaf 4016) (.leaf 4064))) (.node 4124 (.node 4079 (.leaf 4070) (.leaf 4079)) (.node 4181 (.leaf 4124) (.node 4199 (.leaf 4181) (.leaf 4199))))) (.node 4655 (.node 4580 (.node 4274 (.leaf 4244) (.leaf 4274)) (.node 4589 (.leaf 4580) (.node 4640 (.leaf 4589) (.leaf 4640)))) (.node 4670 (.node 4664 (.leaf 4655) (.leaf 4664)) (.node 4685 (.leaf 4670) (.node 4694 (.leaf 4685) (.leaf 4694)))))) (.node 5225 (.node 5099 (.node 4769 (.node 4745 (.leaf 4715) (.leaf 4745)) (.node 4775 (.leaf 4769) (.node 5015 (.leaf 4775) (.leaf 5015)))) (.node 5144 (.node 5105 (.leaf 5099) (.leaf 5105)) (.node 5165 (.leaf 5144) (.node 5180 (.leaf 5165) (.leaf 5180))))) (.node 5519 (.node 5471 (.node 5240 (.leaf 5225) (.leaf 5240)) (.node 5474 (.leaf 5471) (.node 5504 (.leaf 5474) (.leaf 5504)))) (.node 5594 (.node 5579 (.leaf 5519) (.leaf 5579)) (.node 5609 (.leaf 5594) (.node 5675 (.leaf 5609) (.leaf 5675)))))))) (.node 7664 (.node 6830 (.node 6176 (.node 5765 (.node 5714 (.node 5711 (.leaf 5684) (.leaf 5711)) (.node 5759 (.leaf 5714) (.leaf 5759))) (.node 6086 (.node 6014 (.leaf 5765) (.leaf 6014)) (.node 6125 (.leaf 6086) (.node 6170 (.leaf 6125) (.leaf 6170))))) (.node 6380 (.node 6224 (.node 6179 (.leaf 6176) (.leaf 6179)) (.node 6260 (.leaf 6224) (.node 6296 (.leaf 6260) (.leaf 6296)))) (.node 6650 (.node 6425 (.leaf 6380) (.leaf 6425)) (.node 6725 (.leaf 6650) (.node 6764 (.leaf 6725) (.leaf 6764)))))) (.node 7214 (.node 7001 (.node 6869 (.node 6839 (.leaf 6830) (.leaf 6839)) (.node 6959 (.leaf 6869) (.node 6980 (.leaf 6959) (.leaf 6980)))) (.node 7079 (.node 7025 (.leaf 7001) (.leaf 7025)) (.node 7094 (.leaf 7079) (.node 7199 (.leaf 7094) (.leaf 7199))))) (.node 7355 (.node 7295 (.node 7220 (.leaf 7214) (.leaf 7220)) (.node 7310 (.leaf 7295) (.node 7325 (.leaf 7310) (.leaf 7325)))) (.node 7385 (.node 7370 (.leaf 7355) (.leaf 7370)) (.node 7619 (.leaf 7385) (.node 7649 (.leaf 7619) (.leaf 7649))))))) (.node 8795 (.node 8180 (.node 7889 (.node 7739 (.node 7709 (.leaf 7664) (.leaf 7709)) (.node 7754 (.leaf 7739) (.node 7886 (.leaf 7754) (.leaf 7886)))) (.node 8129 (.node 8054 (.leaf 7889) (.leaf 8054)) (.node 8150 (.leaf 8129) (.node 8159 (.leaf 8150) (.leaf 8159))))) (.node 8354 (.node 8240 (.node 8195 (.leaf 8180) (.leaf 8195)) (.node 8249 (.leaf 8240) (.node 8279 (.leaf 8249) (.leaf 8279)))) (.node 8489 (.node 8396 (.leaf 8354) (.leaf 8396)) (.node 8549 (.leaf 8489) (.node 8564 (.leaf 8549) (.leaf 8564)))))) (.node 10544 (.node 10424 (.node 9341 (.node 9056 (.leaf 8795) (.leaf 9056)) (.node 10016 (.leaf 9341) (.node 10025 (.leaf 10016) (.leaf 10025)))) (.node 10454 (.node 10439 (.leaf 10424) (.leaf 10439)) (.node 10469 (.leaf 10454) (.node 10499 (.leaf 10469) (.leaf 10499))))) (.node 11159 (.node 10925 (.node 10559 (.leaf 10544) (.leaf 10559)) (.node 10931 (.leaf 10925) (.node 11114 (.leaf 10931) (.leaf 11114)))) (.node 11189 (.node 11174 (.leaf 11159) (.leaf 11174)) (.node 11204 (.leaf 11189) (.node 11219 (.leaf 11204) (.leaf 11219))))))))) (.node 15884 (.node 14240 (.node 12599 (.node 12095 (.node 11435 (.node 11324 (.node 11321 (.leaf 11246) (.leaf 11321)) (.node 11429 (.leaf 11324) (.leaf 11429))) (.node 11684 (.node 11531 (.leaf 11435) (.leaf 11531)) (.node 11990 (.leaf 11684) (.node 12080 (.leaf 11990) (.leaf 12080))))) (.node 12260 (.node 12140 (.node 12110 (.leaf 12095) (.leaf 12110)) (.node 12170 (.leaf 12140) (.node 12194 (.leaf 12170) (.leaf 12194)))) (.node 12449 (.node 12356 (.leaf 12260) (.leaf 12356)) (.node 12470 (.leaf 12449) (.node 12524 (.leaf 12470) (.leaf 12524)))))) (.node 13361 (.node 13094 (.node 12725 (.node 12686 (.leaf 12599) (.leaf 12686)) (.node 12776 (.leaf 12725) (.node 12866 (.leaf 12776) (.leaf 12866)))) (.node 13184 (.node 13136 (.leaf 13094) (.leaf 13136)) (.node 13199 (.leaf 13184) (.node 13316 (.leaf 13199) (.leaf 13316))))) (.node 14051 (.node 13499 (.node 13469 (.leaf 13361) (.leaf 13469)) (.node 13754 (.leaf 13499) (.node 13805 (.leaf 13754) (.leaf 13805)))) (.node 14135 (.node 14126 (.leaf 14051) (.leaf 14126)) (.node 14141 (.leaf 14135) (.node 14225 (.leaf 14141) (.leaf 14225))))))) (.node 14654 (.node 14456 (.node 14315 (.node 14264 (.node 14255 (.leaf 14240) (.leaf 14255)) (.node 14285 (.leaf 14264) (.leaf 14285))) (.node 14381 (.node 14345 (.leaf 14315) (.leaf 14345)) (.node 14396 (.leaf 14381) (.node 14426 (.leaf 14396) (.leaf 14426))))) (.node 14579 (.node 14486 (.node 14471 (.leaf 14456) (.leaf 14471)) (.node 14516 (.leaf 14486) (.node 14549 (.leaf 14516) (.leaf 14549)))) (.node 14594 (.node 14585 (.leaf 14579) (.leaf 14585)) (.node 14624 (.leaf 14594) (.node 14639 (.leaf 14624) (.leaf 14639)))))) (.node 15404 (.node 14849 (.node 14684 (.node 14669 (.leaf 14654) (.leaf 14669)) (.node 14744 (.leaf 14684) (.node 14804 (.leaf 14744) (.leaf 14804)))) (.node 15221 (.node 14906 (.leaf 14849) (.leaf 14906)) (.node 15290 (.leaf 15221) (.node 15374 (.leaf 15290) (.leaf 15374))))) (.node 15626 (.node 15464 (.node 15419 (.leaf 15404) (.leaf 15419)) (.node 15494 (.leaf 15464) (.node 15509 (.leaf 15494) (.leaf 15509)))) (.node 15779 (.node 15674 (.leaf 15626) (.leaf 15674)) (.node 15815 (.leaf 15779) (.node 15869 (.leaf 15815) (.leaf 15869)))))))) (.node 17930 (.node 16790 (.node 16400 (.node 16211 (.node 15986 (.node 15935 (.leaf 15884) (.leaf 15935)) (.node 15989 (.leaf 15986) (.leaf 15989))) (.node 16286 (.node 16229 (.leaf 16211) (.leaf 16229)) (.node 16334 (.leaf 16286) (.node 16355 (.leaf 16334) (.leaf 16355))))) (.node 16544 (.node 16484 (.node 16481 (.leaf 16400) (.leaf 16481)) (.node 16496 (.leaf 16484) (.node 16499 (.leaf 16496) (.leaf 16499)))) (.node 16694 (.node 16655 (.leaf 16544) (.leaf 16655)) (.node 16709 (.leaf 16694) (.node 16724 (.leaf 16709) (.leaf 16724)))))) (.node 17444 (.node 17144 (.node 16985 (.node 16859 (.leaf 16790) (.leaf 16859)) (.node 17099 (.leaf 16985) (.node 17129 (.leaf 17099) (.leaf 17129)))) (.node 17390 (.node 17360 (.leaf 17144) (.leaf 17360)) (.node 17420 (.leaf 17390) (.node 17435 (.leaf 17420) (.leaf 17435))))) (.node 17849 (.node 17465 (.node 17450 (.leaf 17444) (.leaf 17450)) (.node 17480 (.leaf 17465) (.node 17534 (.leaf 17480) (.leaf 17534)))) (.node 17879 (.node 17864 (.leaf 17849) (.leaf 17864)) (.node 17894 (.leaf 17879) (.node 17924 (.leaf 17894) (.leaf 17924))))))) (.node 18674 (.node 18479 (.node 18080 (.node 17960 (.node 17954 (.leaf 17930) (.leaf 17954)) (.node 17969 (.leaf 17960) (.node 17984 (.leaf 17969) (.leaf 17984)))) (.node 18335 (.node 18101 (.leaf 18080) (.leaf 18101)) (.node 18374 (.leaf 18335) (.node 18389 (.leaf 18374) (.leaf 18389))))) (.node 18590 (.node 18530 (.node 18515 (.leaf 18479) (.leaf 18515)) (.node 18545 (.leaf 18530) (.node 18575 (.leaf 18545) (.leaf 18575)))) (.node 18629 (.node 18605 (.leaf 18590) (.leaf 18605)) (.node 18635 (.leaf 18629) (.node 18644 (.leaf 18635) (.leaf 18644)))))) (.node 21665 (.node 19190 (.node 18884 (.node 18881 (.leaf 18674) (.leaf 18881)) (.node 18920 (.leaf 18884) (.node 19136 (.leaf 18920) (.leaf 19136)))) (.node 19235 (.node 19205 (.leaf 19190) (.leaf 19205)) (.node 21635 (.leaf 19235) (.node 21650 (.leaf 21635) (.leaf 21650))))) (.node 21809 (.node 21725 (.node 21710 (.leaf 21665) (.leaf 21710)) (.node 21761 (.leaf 21725) (.node 21770 (.leaf 21761) (.leaf 21770)))) (.node 21839 (.node 21824 (.leaf 21809) (.leaf 21824)) (.node 21851 (.leaf 21839) (.node 21854 (.leaf 21851) (.leaf 21854)))))))))) (.node 31295 (.node 26936 (.node 25049 (.node 22844 (.node 22109 (.node 21974 (.node 21929 (.node 21914 (.leaf 21884) (.leaf 21914)) (.node 21971 (.leaf 21929) (.leaf 21971))) (.node 22064 (.node 22019 (.leaf 21974) (.leaf 22019)) (.node 22094 (.leaf 22064) (.node 22106 (.leaf 22094) (.leaf 22106))))) (.node 22394 (.node 22184 (.node 22166 (.leaf 22109) (.leaf 22166)) (.node 22334 (.leaf 22184) (.node 22385 (.leaf 22334) (.leaf 22385)))) (.node 22709 (.node 22679 (.leaf 22394) (.leaf 22679)) (.node 22724 (.leaf 22709) (.node 22811 (.leaf 22724) (.leaf 22811)))))) (.node 24449 (.node 23234 (.node 23174 (.node 22991 (.leaf 22844) (.leaf 22991)) (.node 23219 (.leaf 23174) (.node 23225 (.leaf 23219) (.leaf 23225)))) (.node 23360 (.node 23330 (.leaf 23234) (.leaf 23330)) (.node 23384 (.leaf 23360) (.node 24281 (.leaf 23384) (.leaf 24281))))) (.node 24554 (.node 24524 (.node 24494 (.leaf 24449) (.leaf 24494)) (.node 24539 (.leaf 24524) (.node 24545 (.leaf 24539) (.leaf 24545)))) (.node 24815 (.node 24584 (.leaf 24554) (.leaf 24584)) (.node 24956 (.leaf 24815) (.node 25040 (.leaf 24956) (.leaf 25040))))))) (.node 26264 (.node 25976 (.node 25631 (.node 25295 (.node 25064 (.leaf 25049) (.leaf 25064)) (.node 25514 (.leaf 25295) (.leaf 25514))) (.node 25934 (.node 25931 (.leaf 25631) (.leaf 25931)) (.node 25946 (.leaf 25934) (.node 25961 (.leaf 25946) (.leaf 25961))))) (.node 26054 (.node 26021 (.node 26006 (.leaf 25976) (.leaf 26006)) (.node 26039 (.leaf 26021) (.node 26051 (.leaf 26039) (.leaf 26051)))) (.node 26099 (.node 26066 (.leaf 26054) (.leaf 26066)) (.node 26141 (.leaf 26099) (.node 26225 (.leaf 26141) (.leaf 26225)))))) (.node 26510 (.node 26450 (.node 26339 (.node 26285 (.leaf 26264) (.leaf 26285)) (.node 26360 (.leaf 26339) (.node 26390 (.leaf 26360) (.leaf 26390)))) (.node 26474 (.node 26471 (.leaf 26450) (.leaf 26471)) (.node 26495 (.leaf 26474) (.node 26501 (.leaf 26495) (.leaf 26501))))) (.node 26594 (.node 26525 (.node 26519 (.leaf 26510) (.leaf 26519)) (.node 26540 (.leaf 26525) (.node 26555 (.leaf 26540) (.leaf 26555)))) (.node 26624 (.node 26615 (.leaf 26594) (.leaf 26615)) (.node 26639 (.leaf 26624) (.node 26729 (.leaf 26639) (.leaf 26729)))))))) (.node 28865 (.node 27659 (.node 27170 (.node 27080 (.node 27041 (.node 26945 (.leaf 26936) (.leaf 26945)) (.node 27050 (.leaf 27041) (.leaf 27050))) (.node 27110 (.node 27095 (.leaf 27080) (.leaf 27095)) (.node 27125 (.leaf 27110) (.node 27155 (.leaf 27125) (.leaf 27155))))) (.node 27509 (.node 27179 (.node 27176 (.leaf 27170) (.leaf 27176)) (.node 27185 (.leaf 27179) (.node 27215 (.leaf 27185) (.leaf 27215)))) (.node 27584 (.node 27521 (.leaf 27509) (.leaf 27521)) (.node 27614 (.leaf 27584) (.node 27629 (.leaf 27614) (.leaf 27629)))))) (.node 28409 (.node 27740 (.node 27689 (.node 27674 (.leaf 27659) (.leaf 27674)) (.node 27704 (.leaf 27689) (.node 27719 (.leaf 27704) (.leaf 27719)))) (.node 28241 (.node 28154 (.leaf 27740) (.leaf 28154)) (.node 28265 (.leaf 28241) (.node 28400 (.leaf 28265) (.leaf 28400))))) (.node 28490 (.node 28430 (.node 28415 (.leaf 28409) (.leaf 28415)) (.node 28445 (.leaf 28430) (.node 28475 (.leaf 28445) (.leaf 28475)))) (.node 28535 (.node 28499 (.leaf 28490) (.leaf 28499)) (.node 28544 (.leaf 28535) (.node 28661 (.leaf 28544) (.leaf 28661))))))) (.node 30305 (.node 29369 (.node 29279 (.node 29144 (.node 29084 (.leaf 28865) (.leaf 29084)) (.node 29234 (.leaf 29144) (.node 29249 (.leaf 29234) (.leaf 29249)))) (.node 29324 (.node 29309 (.leaf 29279) (.leaf 29309)) (.node 29339 (.leaf 29324) (.node 29354 (.leaf 29339) (.leaf 29354))))) (.node 29810 (.node 29609 (.node 29435 (.leaf 29369) (.leaf 29435)) (.node 29699 (.leaf 29609) (.node 29771 (.leaf 29699) (.leaf 29771)))) (.node 29990 (.node 29819 (.leaf 29810) (.leaf 29819)) (.node 30254 (.leaf 29990) (.node 30269 (.leaf 30254) (.leaf 30269)))))) (.node 30566 (.node 30359 (.node 30314 (.node 30311 (.leaf 30305) (.leaf 30311)) (.node 30341 (.leaf 30314) (.node 30350 (.leaf 30341) (.leaf 30350)))) (.node 30419 (.node 30389 (.leaf 30359) (.leaf 30389)) (.node 30485 (.leaf 30419) (.node 30521 (.leaf 30485) (.leaf 30521))))) (.node 30710 (.node 30596 (.node 30584 (.leaf 30566) (.leaf 30584)) (.node 30644 (.leaf 30596) (.node 30659 (.leaf 30644) (.leaf 30659)))) (.node 31214 (.node 30914 (.leaf 30710) (.leaf 30914)) (.node 31259 (.leaf 31214) (.node 31289 (.leaf 31259) (.leaf 31289))))))))) (.node 35006 (.node 33134 (.node 32036 (.node 31469 (.node 31334 (.node 31310 (.node 31304 (.leaf 31295) (.leaf 31304)) (.node 31319 (.leaf 31310) (.leaf 31319))) (.node 31385 (.node 31370 (.leaf 31334) (.leaf 31370)) (.node 31400 (.leaf 31385) (.node 31415 (.leaf 31400) (.leaf 31415))))) (.node 31799 (.node 31619 (.node 31475 (.leaf 31469) (.leaf 31475)) (.node 31730 (.leaf 31619) (.node 31775 (.leaf 31730) (.leaf 31775)))) (.node 31964 (.node 31904 (.leaf 31799) (.leaf 31904)) (.node 31994 (.leaf 31964) (.node 32009 (.leaf 31994) (.leaf 32009)))))) (.node 32696 (.node 32474 (.node 32171 (.node 32051 (.leaf 32036) (.leaf 32051)) (.node 32366 (.leaf 32171) (.node 32414 (.leaf 32366) (.leaf 32414)))) (.node 32600 (.node 32534 (.leaf 32474) (.leaf 32534)) (.node 32624 (.leaf 32600) (.node 32669 (.leaf 32624) (.leaf 32669))))) (.node 32999 (.node 32765 (.node 32735 (.leaf 32696) (.leaf 32735)) (.node 32891 (.leaf 32765) (.node 32900 (.leaf 32891) (.leaf 32900)))) (.node 33059 (.node 33029 (.leaf 32999) (.leaf 33029)) (.node 33074 (.leaf 33059) (.node 33119 (.leaf 33074) (.leaf 33119))))))) (.node 34031 (.node 33605 (.node 33470 (.node 33164 (.node 33149 (.leaf 33134) (.leaf 33149)) (.node 33440 (.leaf 33164) (.leaf 33440))) (.node 33545 (.node 33494 (.leaf 33470) (.leaf 33494)) (.node 33554 (.leaf 33545) (.node 33596 (.leaf 33554) (.leaf 33596))))) (.node 33725 (.node 33620 (.node 33614 (.leaf 33605) (.leaf 33614)) (.node 33695 (.leaf 33620) (.node 33704 (.leaf 33695) (.leaf 33704)))) (.node 33875 (.node 33851 (.leaf 33725) (.leaf 33851)) (.node 33884 (.leaf 33875) (.node 34010 (.leaf 33884) (.leaf 34010)))))) (.node 34595 (.node 34289 (.node 34130 (.node 34049 (.leaf 34031) (.leaf 34049)) (.node 34199 (.leaf 34130) (.node 34259 (.leaf 34199) (.leaf 34259)))) (.node 34514 (.node 34295 (.leaf 34289) (.leaf 34295)) (.node 34544 (.leaf 34514) (.node 34580 (.leaf 34544) (.leaf 34580))))) (.node 34874 (.node 34619 (.node 34604 (.leaf 34595) (.leaf 34604)) (.node 34634 (.leaf 34619) (.node 34679 (.leaf 34634) (.leaf 34679)))) (.node 34934 (.node 34889 (.leaf 34874) (.leaf 34889)) (.node 34949 (.leaf 34934) (.node 34964 (.leaf 34949) (.leaf 34964)))))))) (.node 37319 (.node 36029 (.node 35141 (.node 35081 (.node 35036 (.node 35021 (.leaf 35006) (.leaf 35021)) (.node 35051 (.leaf 35036) (.leaf 35051))) (.node 35111 (.node 35096 (.leaf 35081) (.leaf 35096)) (.node 35114 (.leaf 35111) (.node 35126 (.leaf 35114) (.leaf 35126))))) (.node 35309 (.node 35204 (.node 35174 (.leaf 35141) (.leaf 35174)) (.node 35219 (.leaf 35204) (.node 35276 (.leaf 35219) (.leaf 35276)))) (.node 35570 (.node 35504 (.leaf 35309) (.leaf 35504)) (.node 35630 (.leaf 35570) (.node 36011 (.leaf 35630) (.leaf 36011)))))) (.node 36779 (.node 36686 (.node 36395 (.node 36194 (.leaf 36029) (.leaf 36194)) (.node 36455 (.leaf 36395) (.node 36659 (.leaf 36455) (.leaf 36659)))) (.node 36704 (.node 36689 (.leaf 36686) (.leaf 36689)) (.node 36749 (.leaf 36704) (.node 36764 (.leaf 36749) (.leaf 36764))))) (.node 36959 (.node 36851 (.node 36824 (.leaf 36779) (.leaf 36824)) (.node 36914 (.leaf 36851) (.node 36935 (.leaf 36914) (.leaf 36935)))) (.node 37235 (.node 37034 (.leaf 36959) (.leaf 37034)) (.node 37259 (.leaf 37235) (.node 37289 (.leaf 37259) (.leaf 37289))))))) (.node 38969 (.node 37940 (.node 37880 (.node 37820 (.node 37805 (.leaf 37319) (.leaf 37805)) (.node 37835 (.leaf 37820) (.node 37850 (.leaf 37835) (.leaf 37850)))) (.node 37910 (.node 37895 (.leaf 37880) (.leaf 37895)) (.node 37925 (.leaf 37910) (.node 37934 (.leaf 37925) (.leaf 37934))))) (.node 38309 (.node 38081 (.node 38021 (.leaf 37940) (.leaf 38021)) (.node 38084 (.leaf 38081) (.node 38114 (.leaf 38084) (.leaf 38114)))) (.node 38510 (.node 38375 (.leaf 38309) (.leaf 38375)) (.node 38561 (.leaf 38510) (.node 38591 (.leaf 38561) (.leaf 38591)))))) (.node 39401 (.node 39305 (.node 39125 (.node 38990 (.leaf 38969) (.leaf 38990)) (.node 39155 (.leaf 39125) (.node 39290 (.leaf 39155) (.leaf 39290)))) (.node 39335 (.node 39320 (.leaf 39305) (.leaf 39320)) (.node 39365 (.leaf 39335) (.node 39395 (.leaf 39365) (.leaf 39395))))) (.node 40070 (.node 39494 (.node 39425 (.leaf 39401) (.leaf 39425)) (.node 39821 (.leaf 39494) (.node 39881 (.leaf 39821) (.leaf 39881)))) (.node 40256 (.node 40205 (.leaf 40070) (.leaf 40205)) (.node 40370 (.leaf 40256) (.node 40451 (.leaf 40370) (.leaf 40451)))))))))))

private def t2 : NTree :=
  (.node 17395 (.node 8815 (.node 5920 (.node 4843 (.node 2905 (.node 2698 (.leaf 2443) (.node 2734 (.leaf 2698) (.leaf 2734))) (.node 3700 (.leaf 2905) (.node 4828 (.leaf 3700) (.leaf 4828)))) (.node 4903 (.node 4858 (.leaf 4843) (.node 4888 (.leaf 4858) (.leaf 4888))) (.node 4933 (.node 4918 (.leaf 4903) (.leaf 4918)) (.node 5470 (.leaf 4933) (.leaf 5470))))) (.node 6424 (.node 6319 (.node 6289 (.leaf 5920) (.node 6304 (.leaf 6289) (.leaf 6304))) (.node 6364 (.leaf 6319) (.node 6409 (.leaf 6364) (.leaf 6409)))) (.node 8074 (.node 7414 (.leaf 6424) (.node 7795 (.leaf 7414) (.leaf 7795))) (.node 8344 (.node 8245 (.leaf 8074) (.leaf 8245)) (.node 8770 (.leaf 8344) (.leaf 8770)))))) (.node 13180 (.node 9895 (.node 8968 (.node 8818 (.leaf 8815) (.node 8869 (.leaf 8818) (.leaf 8869))) (.node 8983 (.leaf 8968) (.node 9424 (.leaf 8983) (.leaf 9424)))) (.node 10714 (.node 9958 (.leaf 9895) (.node 10285 (.leaf 9958) (.leaf 10285))) (.node 11533 (.node 10930 (.leaf 10714) (.leaf 10930)) (.node 12310 (.leaf 11533) (.leaf 12310))))) (.node 16213 (.node 14170 (.node 13195 (.leaf 13180) (.node 13435 (.leaf 13195) (.leaf 13435))) (.node 14725 (.leaf 14170) (.node 15640 (.leaf 14725) (.leaf 15640)))) (.node 16720 (.node 16369 (.leaf 16213) (.node 16648 (.leaf 16369) (.leaf 16648))) (.node 16984 (.node 16735 (.leaf 16720) (.leaf 16735)) (.node 17380 (.leaf 16984) (.leaf 17380))))))) (.node 33034 (.node 25399 (.node 19033 (.node 18139 (.node 17470 (.leaf 17395) (.node 18085 (.leaf 17470) (.leaf 18085))) (.node 18685 (.leaf 18139) (.node 19000 (.leaf 18685) (.leaf 19000)))) (.node 22270 (.node 19294 (.leaf 19033) (.node 22180 (.leaf 19294) (.leaf 22180))) (.node 23899 (.node 23419 (.leaf 22270) (.leaf 23419)) (.node 25285 (.leaf 23899) (.leaf 25285))))) (.node 29143 (.node 26950 (.node 26425 (.leaf 25399) (.node 26500 (.leaf 26425) (.leaf 26500))) (.node 27529 (.leaf 26950) (.node 27874 (.leaf 27529) (.leaf 27874)))) (.node 31945 (.node 30268 (.leaf 29143) (.node 30670 (.leaf 30268) (.leaf 30670))) (.node 32533 (.node 32473 (.leaf 31945) (.leaf 32473)) (.node 33019 (.leaf 32533) (.leaf 33019)))))) (.node 38350 (.node 33694 (.node 33124 (.node 33049 (.leaf 33034) (.node 33109 (.leaf 33049) (.leaf 33109))) (.node 33139 (.leaf 33124) (.node 33154 (.leaf 33139) (.leaf 33154)))) (.node 35959 (.node 35248 (.leaf 33694) (.node 35755 (.leaf 35248) (.leaf 35755))) (.node 38320 (.node 38305 (.leaf 35959) (.leaf 38305)) (.node 38335 (.leaf 38320) (.leaf 38335))))) (.node 39400 (.node 38410 (.node 38380 (.leaf 38350) (.node 38395 (.leaf 38380) (.leaf 38395))) (.node 38440 (.node 38425 (.leaf 38410) (.leaf 38425)) (.node 39148 (.leaf 38440) (.leaf 39148)))) (.node 39865 (.node 39415 (.leaf 39400) (.node 39805 (.leaf 39415) (.leaf 39805))) (.node 40495 (.node 40414 (.leaf 39865) (.leaf 40414)) (.node 40645 (.leaf 40495) (.leaf 40645))))))))

private def t3 : NTree :=
  (.node 26510 (.node 14831 (.node 6629 (.node 4085 (.node 3650 (.node 2774 (.leaf 2534) (.leaf 2774)) (.node 3755 (.leaf 3650) (.node 4061 (.leaf 3755) (.leaf 4061)))) (.node 4919 (.node 4685 (.leaf 4085) (.node 4814 (.leaf 4685) (.leaf 4814))) (.node 5219 (.leaf 4919) (.node 5600 (.leaf 5219) (.leaf 5600))))) (.node 12515 (.node 9050 (.node 6659 (.leaf 6629) (.node 7379 (.leaf 6659) (.leaf 7379))) (.node 11216 (.leaf 9050) (.node 11696 (.leaf 11216) (.leaf 11696)))) (.node 13634 (.node 12584 (.leaf 12515) (.node 13529 (.leaf 12584) (.leaf 13529))) (.node 13844 (.leaf 13634) (.node 14255 (.leaf 13844) (.leaf 14255)))))) (.node 17960 (.node 17654 (.node 15569 (.node 14909 (.leaf 14831) (.leaf 14909)) (.node 15629 (.leaf 15569) (.node 16904 (.leaf 15629) (.leaf 16904)))) (.node 17915 (.node 17840 (.leaf 17654) (.node 17885 (.leaf 17840) (.leaf 17885))) (.node 17930 (.leaf 17915) (.node 17945 (.leaf 17930) (.leaf 17945))))) (.node 25046 (.node 19214 (.node 17975 (.leaf 17960) (.node 18014 (.leaf 17975) (.leaf 18014))) (.node 21764 (.leaf 19214) (.node 21914 (.leaf 21764) (.leaf 21914)))) (.node 26144 (.node 26009 (.leaf 25046) (.node 26069 (.leaf 26009) (.leaf 26069))) (.node 26219 (.leaf 26144) (.node 26471 (.leaf 26219) (.leaf 26471))))))) (.node 33974 (.node 28820 (.node 27821 (.node 27194 (.node 26630 (.leaf 26510) (.leaf 26630)) (.node 27251 (.leaf 27194) (.node 27749 (.leaf 27251) (.leaf 27749)))) (.node 28745 (.node 28691 (.leaf 27821) (.node 28730 (.leaf 28691) (.leaf 28730))) (.node 28775 (.leaf 28745) (.node 28805 (.leaf 28775) (.leaf 28805))))) (.node 30350 (.node 28865 (.node 28835 (.leaf 28820) (.node 28850 (.leaf 28835) (.leaf 28850))) (.node 29204 (.leaf 28865) (.node 29984 (.leaf 29204) (.leaf 29984)))) (.node 33404 (.node 31295 (.leaf 30350) (.node 31334 (.leaf 31295) (.leaf 31334))) (.node 33449 (.leaf 33404) (.node 33605 (.leaf 33449) (.leaf 33605)))))) (.node 38081 (.node 37454 (.node 34889 (.node 34280 (.leaf 33974) (.node 34541 (.leaf 34280) (.leaf 34541))) (.node 36749 (.leaf 34889) (.node 37190 (.leaf 36749) (.leaf 37190)))) (.node 38006 (.node 37976 (.leaf 37454) (.node 37991 (.leaf 37976) (.leaf 37991))) (.node 38021 (.leaf 38006) (.node 38051 (.leaf 38021) (.leaf 38051))))) (.node 40664 (.node 40619 (.node 38111 (.leaf 38081) (.node 38594 (.leaf 38111) (.leaf 38594))) (.node 40634 (.leaf 40619) (.node 40649 (.leaf 40634) (.leaf 40649)))) (.node 40724 (.node 40694 (.leaf 40664) (.node 40709 (.leaf 40694) (.leaf 40709))) (.node 40739 (.leaf 40724) (.node 40754 (.leaf 40739) (.leaf 40754))))))))

private def t4 : NTree :=
  (.node 19015 (.node 9805 (.node 6973 (.node 4504 (.node 3664 (.node 3124 (.node 2998 (.leaf 2929) (.leaf 2998)) (.node 3604 (.leaf 3124) (.node 3655 (.leaf 3604) (.leaf 3655)))) (.node 4030 (.node 3985 (.leaf 3664) (.leaf 3985)) (.node 4105 (.leaf 4030) (.node 4120 (.leaf 4105) (.leaf 4120))))) (.node 6058 (.node 5965 (.node 5899 (.leaf 4504) (.leaf 5899)) (.node 5968 (.leaf 5965) (.node 6043 (.leaf 5968) (.leaf 6043)))) (.node 6088 (.node 6073 (.leaf 6058) (.leaf 6073)) (.node 6103 (.leaf 6088) (.node 6244 (.leaf 6103) (.leaf 6244)))))) (.node 7423 (.node 7063 (.node 7003 (.node 6988 (.leaf 6973) (.leaf 6988)) (.node 7033 (.leaf 7003) (.node 7048 (.leaf 7033) (.leaf 7048)))) (.node 7084 (.node 7078 (.leaf 7063) (.leaf 7078)) (.node 7120 (.leaf 7084) (.node 7249 (.leaf 7120) (.leaf 7249))))) (.node 8350 (.node 8275 (.node 8179 (.leaf 7423) (.leaf 8179)) (.node 8290 (.leaf 8275) (.node 8320 (.leaf 8290) (.leaf 8320)))) (.node 8410 (.node 8395 (.leaf 8350) (.leaf 8395)) (.node 8815 (.leaf 8410) (.node 8908 (.leaf 8815) (.leaf 8908))))))) (.node 13105 (.node 12235 (.node 10540 (.node 10348 (.node 9838 (.leaf 9805) (.leaf 9838)) (.node 10420 (.leaf 10348) (.node 10465 (.leaf 10420) (.leaf 10465)))) (.node 10669 (.node 10555 (.leaf 10540) (.leaf 10555)) (.node 11455 (.leaf 10669) (.node 12085 (.leaf 11455) (.leaf 12085))))) (.node 12370 (.node 12265 (.node 12250 (.leaf 12235) (.leaf 12250)) (.node 12280 (.leaf 12265) (.node 12355 (.leaf 12280) (.leaf 12355)))) (.node 12613 (.node 12400 (.leaf 12370) (.leaf 12400)) (.node 12865 (.leaf 12613) (.node 13060 (.leaf 12865) (.leaf 13060)))))) (.node 16708 (.node 14899 (.node 13195 (.node 13180 (.leaf 13105) (.leaf 13180)) (.node 14425 (.leaf 13195) (.node 14833 (.leaf 14425) (.leaf 14833)))) (.node 15823 (.node 15244 (.leaf 14899) (.leaf 15244)) (.node 15889 (.leaf 15823) (.node 16330 (.leaf 15889) (.leaf 16330))))) (.node 17959 (.node 16963 (.node 16900 (.leaf 16708) (.leaf 16900)) (.node 17050 (.leaf 16963) (.node 17674 (.leaf 17050) (.leaf 17674)))) (.node 18685 (.node 18025 (.leaf 17959) (.leaf 18025)) (.node 18880 (.leaf 18685) (.node 19000 (.leaf 18880) (.leaf 19000)))))))) (.node 27295 (.node 23425 (.node 22654 (.node 19135 (.node 19045 (.node 19030 (.leaf 19015) (.leaf 19030)) (.node 19075 (.leaf 19045) (.node 19120 (.leaf 19075) (.leaf 19120)))) (.node 22270 (.node 22105 (.leaf 19135) (.leaf 22105)) (.node 22624 (.leaf 22270) (.node 22639 (.leaf 22624) (.leaf 22639))))) (.node 22834 (.node 22729 (.node 22699 (.leaf 22654) (.leaf 22699)) (.node 22744 (.leaf 22729) (.node 22759 (.leaf 22744) (.leaf 22759)))) (.node 23305 (.node 23290 (.leaf 22834) (.leaf 23290)) (.node 23335 (.leaf 23305) (.node 23410 (.leaf 23335) (.leaf 23410)))))) (.node 26428 (.node 25345 (.node 24490 (.node 23785 (.leaf 23425) (.leaf 23785)) (.node 25270 (.leaf 24490) (.node 25315 (.leaf 25270) (.leaf 25315)))) (.node 25405 (.node 25390 (.leaf 25345) (.leaf 25390)) (.node 25429 (.leaf 25405) (.node 26044 (.leaf 25429) (.leaf 26044))))) (.node 26995 (.node 26920 (.node 26665 (.leaf 26428) (.leaf 26665)) (.node 26935 (.leaf 26920) (.node 26965 (.leaf 26935) (.leaf 26965)))) (.node 27040 (.node 27025 (.leaf 26995) (.leaf 27025)) (.node 27055 (.leaf 27040) (.node 27244 (.leaf 27055) (.leaf 27244))))))) (.node 33814 (.node 28189 (.node 28099 (.node 27580 (.node 27550 (.leaf 27295) (.leaf 27550)) (.node 27604 (.leaf 27580) (.node 28069 (.leaf 27604) (.leaf 28069)))) (.node 28144 (.node 28114 (.leaf 28099) (.leaf 28114)) (.node 28159 (.leaf 28144) (.node 28174 (.leaf 28159) (.leaf 28174))))) (.node 30835 (.node 30715 (.node 28204 (.leaf 28189) (.leaf 28204)) (.node 30730 (.leaf 30715) (.node 30760 (.leaf 30730) (.leaf 30760)))) (.node 31345 (.node 30850 (.leaf 30835) (.leaf 30850)) (.node 31375 (.leaf 31345) (.node 33394 (.leaf 31375) (.leaf 33394)))))) (.node 40003 (.node 38959 (.node 35515 (.node 35143 (.leaf 33814) (.leaf 35143)) (.node 36079 (.leaf 35515) (.node 36295 (.leaf 36079) (.leaf 36295)))) (.node 39379 (.node 38974 (.leaf 38959) (.leaf 38974)) (.node 39865 (.leaf 39379) (.node 39994 (.leaf 39865) (.leaf 39994))))) (.node 40495 (.node 40450 (.node 40255 (.leaf 40003) (.leaf 40255)) (.node 40465 (.leaf 40450) (.node 40480 (.leaf 40465) (.leaf 40480)))) (.node 40570 (.node 40525 (.leaf 40495) (.node 40555 (.leaf 40525) (.leaf 40555))) (.node 40585 (.leaf 40570) (.node 40690 (.leaf 40585) (.leaf 40690)))))))))

private def t5 : NTree :=
  (.node 21899 (.node 14576 (.node 6365 (.node 4289 (.node 3575 (.node 2675 (.node 2615 (.leaf 2504) (.leaf 2615)) (.node 3491 (.leaf 2675) (.leaf 3491))) (.node 4184 (.node 4154 (.leaf 3575) (.leaf 4154)) (.node 4244 (.leaf 4184) (.leaf 4244)))) (.node 4850 (.node 4679 (.node 4610 (.leaf 4289) (.leaf 4610)) (.node 4811 (.leaf 4679) (.leaf 4811))) (.node 5744 (.node 5564 (.leaf 4850) (.leaf 5564)) (.node 6299 (.leaf 5744) (.leaf 6299))))) (.node 8579 (.node 8444 (.node 7319 (.node 6659 (.leaf 6365) (.leaf 6659)) (.node 7391 (.leaf 7319) (.leaf 7391))) (.node 8489 (.node 8474 (.leaf 8444) (.leaf 8474)) (.node 8534 (.leaf 8489) (.leaf 8534)))) (.node 12026 (.node 11129 (.node 10940 (.leaf 8579) (.leaf 10940)) (.node 11381 (.leaf 11129) (.leaf 11381))) (.node 12764 (.node 12746 (.leaf 12026) (.leaf 12746)) (.node 14570 (.leaf 12764) (.leaf 14570)))))) (.node 15965 (.node 14999 (.node 14924 (.node 14894 (.node 14879 (.leaf 14576) (.leaf 14879)) (.node 14909 (.leaf 14894) (.leaf 14909))) (.node 14969 (.node 14954 (.leaf 14924) (.leaf 14954)) (.node 14984 (.leaf 14969) (.leaf 14984)))) (.node 15875 (.node 15629 (.node 15014 (.leaf 14999) (.leaf 15014)) (.node 15860 (.leaf 15629) (.leaf 15860))) (.node 15935 (.node 15905 (.leaf 15875) (.leaf 15905)) (.node 15950 (.leaf 15935) (.leaf 15950))))) (.node 17114 (.node 16949 (.node 15995 (.node 15980 (.leaf 15965) (.leaf 15980)) (.node 16715 (.leaf 15995) (.leaf 16715))) (.node 17054 (.node 17024 (.leaf 16949) (.leaf 17024)) (.node 17069 (.leaf 17054) (.leaf 17069)))) (.node 19295 (.node 17159 (.node 17144 (.leaf 17114) (.leaf 17144)) (.node 18344 (.leaf 17159) (.leaf 18344))) (.node 21839 (.node 21809 (.leaf 19295) (.leaf 21809)) (.node 21854 (.leaf 21839) (.node 21884 (.leaf 21854) (.leaf 21884)))))))) (.node 31319 (.node 27839 (.node 26954 (.node 22634 (.node 21944 (.node 21929 (.leaf 21899) (.leaf 21929)) (.node 22004 (.leaf 21944) (.leaf 22004))) (.node 23486 (.node 23249 (.leaf 22634) (.leaf 23249)) (.node 26219 (.leaf 23486) (.leaf 26219)))) (.node 27749 (.node 27461 (.node 27209 (.leaf 26954) (.leaf 27209)) (.node 27575 (.leaf 27461) (.leaf 27575))) (.node 27794 (.node 27779 (.leaf 27749) (.leaf 27779)) (.node 27824 (.leaf 27794) (.leaf 27824))))) (.node 28520 (.node 28415 (.node 27869 (.node 27854 (.leaf 27839) (.leaf 27854)) (.node 27884 (.leaf 27869) (.leaf 27884))) (.node 28475 (.node 28430 (.leaf 28415) (.leaf 28430)) (.node 28490 (.leaf 28475) (.leaf 28490)))) (.node 31214 (.node 29321 (.node 28535 (.leaf 28520) (.leaf 28535)) (.node 30224 (.leaf 29321) (.leaf 30224))) (.node 31259 (.node 31244 (.leaf 31214) (.leaf 31244)) (.node 31304 (.leaf 31259) (.leaf 31304)))))) (.node 34319 (.node 33899 (.node 32030 (.node 31409 (.node 31349 (.leaf 31319) (.leaf 31349)) (.node 31919 (.leaf 31409) (.leaf 31919))) (.node 33404 (.node 32699 (.leaf 32030) (.leaf 32699)) (.node 33611 (.leaf 33404) (.leaf 33611)))) (.node 34229 (.node 34184 (.node 34100 (.leaf 33899) (.leaf 34100)) (.node 34214 (.leaf 34184) (.leaf 34214))) (.node 34289 (.node 34274 (.leaf 34229) (.leaf 34274)) (.node 34304 (.leaf 34289) (.leaf 34304))))) (.node 35999 (.node 34964 (.node 34874 (.node 34844 (.leaf 34319) (.leaf 34844)) (.node 34934 (.leaf 34874) (.leaf 34934))) (.node 35264 (.node 34979 (.leaf 34964) (.leaf 34979)) (.node 35846 (.leaf 35264) (.leaf 35846)))) (.node 36749 (.node 36689 (.node 36659 (.leaf 35999) (.leaf 36659)) (.node 36704 (.leaf 36689) (.leaf 36704))) (.node 36854 (.node 36794 (.leaf 36749) (.leaf 36794)) (.node 37220 (.leaf 36854) (.node 38606 (.leaf 37220) (.leaf 38606)))))))))

private def t6 : NTree :=
  (.node 4948 (.node 4888 (.node 4828 (.leaf 4813) (.node 4858 (.leaf 4828) (.leaf 4858))) (.node 4918 (.leaf 4888) (.node 4933 (.leaf 4918) (.leaf 4933)))) (.node 18364 (.node 17425 (.leaf 4948) (.node 17479 (.leaf 17425) (.leaf 17479))) (.node 39325 (.node 39238 (.leaf 18364) (.leaf 39238)) (.node 39790 (.leaf 39325) (.leaf 39790)))))

private def t7 : NTree :=
  (.node 26015 (.node 19046 (.node 19001 (.node 14726 (.leaf 13436) (.leaf 14726)) (.node 19016 (.leaf 19001) (.node 19031 (.leaf 19016) (.leaf 19031)))) (.node 19106 (.node 19091 (.leaf 19046) (.leaf 19091)) (.node 19121 (.leaf 19106) (.node 19136 (.leaf 19121) (.leaf 19136))))) (.node 28760 (.node 26660 (.node 26039 (.leaf 26015) (.leaf 26039)) (.node 28169 (.leaf 26660) (.node 28730 (.leaf 28169) (.leaf 28730)))) (.node 28820 (.node 28775 (.leaf 28760) (.node 28805 (.leaf 28775) (.leaf 28805))) (.node 28850 (.leaf 28820) (.node 28865 (.leaf 28850) (.leaf 28865))))))

private def t8 : NTree :=
  (.node 18109 (.node 7078 (.node 5644 (.node 2608 (.node 2548 (.node 2503 (.leaf 2419) (.leaf 2503)) (.node 2578 (.leaf 2548) (.node 2593 (.leaf 2578) (.leaf 2593)))) (.node 4099 (.node 2623 (.leaf 2608) (.node 2638 (.leaf 2623) (.leaf 2638))) (.node 5008 (.leaf 4099) (.node 5629 (.leaf 5008) (.leaf 5629))))) (.node 5749 (.node 5674 (.node 5659 (.leaf 5644) (.leaf 5659)) (.node 5719 (.leaf 5674) (.node 5734 (.leaf 5719) (.leaf 5734)))) (.node 5878 (.node 5764 (.leaf 5749) (.node 5800 (.leaf 5764) (.leaf 5800))) (.node 6289 (.leaf 5878) (.node 6664 (.leaf 6289) (.leaf 6664)))))) (.node 9940 (.node 8800 (.node 8470 (.node 8080 (.leaf 7078) (.leaf 8080)) (.node 8770 (.leaf 8470) (.node 8785 (.leaf 8770) (.leaf 8785)))) (.node 8890 (.node 8815 (.leaf 8800) (.node 8875 (.leaf 8815) (.leaf 8875))) (.node 8905 (.leaf 8890) (.node 9265 (.leaf 8905) (.leaf 9265))))) (.node 14095 (.node 13243 (.node 10543 (.leaf 9940) (.node 11608 (.leaf 10543) (.leaf 11608))) (.node 13684 (.leaf 13243) (.node 13858 (.leaf 13684) (.leaf 13858)))) (.node 17869 (.node 14734 (.leaf 14095) (.node 16264 (.leaf 14734) (.leaf 16264))) (.node 17983 (.leaf 17869) (.node 18019 (.leaf 17983) (.leaf 18019))))))) (.node 36664 (.node 22270 (.node 22150 (.node 18529 (.node 18508 (.leaf 18109) (.leaf 18508)) (.node 19000 (.leaf 18529) (.node 22135 (.leaf 19000) (.leaf 22135)))) (.node 22225 (.node 22180 (.leaf 22150) (.node 22210 (.leaf 22180) (.leaf 22210))) (.node 22240 (.leaf 22225) (.node 22255 (.leaf 22240) (.leaf 22255))))) (.node 30340 (.node 22744 (.node 22375 (.leaf 22270) (.leaf 22375)) (.node 23170 (.leaf 22744) (.node 25009 (.leaf 23170) (.leaf 25009)))) (.node 34834 (.node 31978 (.leaf 30340) (.node 33568 (.leaf 31978) (.leaf 33568))) (.node 34873 (.leaf 34834) (.node 36649 (.leaf 34873) (.leaf 36649)))))) (.node 37273 (.node 36784 (.node 36694 (.node 36679 (.leaf 36664) (.leaf 36679)) (.node 36724 (.leaf 36694) (.node 36769 (.leaf 36724) (.leaf 36769)))) (.node 37198 (.node 37153 (.leaf 36784) (.node 37183 (.leaf 37153) (.leaf 37183))) (.node 37228 (.leaf 37198) (.node 37258 (.leaf 37228) (.leaf 37258))))) (.node 40159 (.node 39289 (.node 37288 (.leaf 37273) (.node 39055 (.leaf 37288) (.leaf 39055))) (.node 39568 (.leaf 39289) (.node 39919 (.leaf 39568) (.leaf 39919)))) (.node 40693 (.node 40393 (.leaf 40159) (.node 40495 (.leaf 40393) (.leaf 40495))) (.node 40708 (.leaf 40693) (.node 40744 (.leaf 40708) (.leaf 40744))))))))

private def t9 : NTree :=
  (.node 27200 (.node 13640 (.node 6719 (.node 6644 (.node 4280 (.leaf 4034) (.node 6629 (.leaf 4280) (.leaf 6629))) (.node 6674 (.node 6659 (.leaf 6644) (.leaf 6659)) (.node 6704 (.leaf 6674) (.leaf 6704)))) (.node 8234 (.node 6764 (.node 6749 (.leaf 6719) (.leaf 6749)) (.node 6959 (.leaf 6764) (.leaf 6959))) (.node 13250 (.node 11675 (.leaf 8234) (.leaf 11675)) (.node 13385 (.leaf 13250) (.leaf 13385))))) (.node 17519 (.node 14909 (.node 13661 (.leaf 13640) (.node 13805 (.leaf 13661) (.leaf 13805))) (.node 16229 (.node 15995 (.leaf 14909) (.leaf 15995)) (.node 16469 (.leaf 16229) (.leaf 16469)))) (.node 25430 (.node 18710 (.node 17840 (.leaf 17519) (.leaf 17840)) (.node 18860 (.leaf 18710) (.leaf 18860))) (.node 26351 (.node 26330 (.leaf 25430) (.leaf 26330)) (.node 27095 (.leaf 26351) (.leaf 27095)))))) (.node 38540 (.node 29441 (.node 27749 (.node 27269 (.leaf 27200) (.node 27485 (.leaf 27269) (.leaf 27485))) (.node 29096 (.node 28175 (.leaf 27749) (.leaf 28175)) (.node 29180 (.leaf 29096) (.leaf 29180)))) (.node 32939 (.node 32390 (.node 31805 (.leaf 29441) (.leaf 31805)) (.node 32624 (.leaf 32390) (.leaf 32624))) (.node 36341 (.node 34151 (.leaf 32939) (.leaf 34151)) (.node 37070 (.leaf 36341) (.leaf 37070))))) (.node 39131 (.node 38885 (.node 38825 (.node 38795 (.leaf 38540) (.leaf 38795)) (.node 38870 (.leaf 38825) (.leaf 38870))) (.node 38915 (.node 38900 (.leaf 38885) (.leaf 38900)) (.node 38930 (.leaf 38915) (.leaf 38930)))) (.node 39206 (.node 39161 (.node 39146 (.leaf 39131) (.leaf 39146)) (.node 39176 (.leaf 39161) (.leaf 39176))) (.node 39236 (.node 39221 (.leaf 39206) (.leaf 39221)) (.node 39266 (.leaf 39236) (.leaf 39266)))))))

private def t10 : NTree :=
  (.node 30013 (.node 29908 (.node 24079 (.node 16204 (.leaf 15229) (.leaf 16204)) (.node 27334 (.leaf 24079) (.node 29893 (.leaf 27334) (.leaf 29893)))) (.node 29938 (.node 29923 (.leaf 29908) (.leaf 29923)) (.node 29968 (.leaf 29938) (.node 29998 (.leaf 29968) (.leaf 29998))))) (.node 33064 (.node 33019 (.node 30028 (.leaf 30013) (.leaf 30028)) (.node 33034 (.leaf 33019) (.node 33049 (.leaf 33034) (.leaf 33049)))) (.node 33154 (.node 33094 (.leaf 33064) (.node 33139 (.leaf 33094) (.leaf 33139))) (.node 34918 (.leaf 33154) (.node 36229 (.leaf 34918) (.leaf 36229))))))

private def t11 : NTree :=
  (.node 10025 (.node 9965 (.node 9950 (.leaf 9920) (.leaf 9950)) (.node 9995 (.leaf 9965) (.node 10010 (.leaf 9995) (.leaf 10010)))) (.node 10055 (.node 10040 (.leaf 10025) (.leaf 10040)) (.node 11690 (.leaf 10055) (.node 25541 (.leaf 11690) (.leaf 25541)))))

private def t12 : NTree :=
  (.node 23005 (.node 13744 (.node 10255 (.node 7750 (.leaf 6325) (.leaf 7750)) (.node 13714 (.leaf 10255) (.node 13729 (.leaf 13714) (.leaf 13729)))) (.node 13789 (.node 13759 (.leaf 13744) (.leaf 13759)) (.node 13834 (.leaf 13789) (.node 13849 (.leaf 13834) (.leaf 13849))))) (.node 32083 (.node 32038 (.node 30475 (.leaf 23005) (.leaf 30475)) (.node 32053 (.leaf 32038) (.node 32068 (.leaf 32053) (.leaf 32068)))) (.node 32158 (.node 32113 (.leaf 32083) (.node 32143 (.leaf 32113) (.leaf 32143))) (.node 32173 (.leaf 32158) (.node 39970 (.leaf 32173) (.leaf 39970))))))

private def t13 : NTree :=
  (.node 35096 (.node 33119 (.node 17924 (.node 14669 (.leaf 7619) (.node 15404 (.leaf 14669) (.leaf 15404))) (.node 27629 (.leaf 17924) (.node 29339 (.leaf 27629) (.leaf 29339)))) (.node 35036 (.node 35006 (.leaf 33119) (.node 35021 (.leaf 35006) (.leaf 35021))) (.node 35051 (.leaf 35036) (.node 35081 (.leaf 35051) (.leaf 35081))))) (.node 37850 (.node 35141 (.node 35111 (.leaf 35096) (.node 35126 (.leaf 35111) (.leaf 35126))) (.node 37805 (.leaf 35141) (.node 37835 (.leaf 37805) (.leaf 37835)))) (.node 37910 (.node 37880 (.leaf 37850) (.node 37895 (.leaf 37880) (.leaf 37895))) (.node 37940 (.node 37925 (.leaf 37910) (.leaf 37925)) (.node 37994 (.leaf 37940) (.leaf 37994))))))

private def t14 : NTree :=
  (.node 38380 (.node 38335 (.node 38320 (.leaf 38305) (.leaf 38320)) (.node 38350 (.leaf 38335) (.leaf 38350))) (.node 38410 (.node 38395 (.leaf 38380) (.leaf 38395)) (.node 38440 (.leaf 38410) (.leaf 38440))))

private def t15 : NTree :=
  (.node 40694 (.node 40649 (.node 40634 (.leaf 40619) (.leaf 40634)) (.node 40664 (.leaf 40649) (.leaf 40664))) (.node 40724 (.node 40709 (.leaf 40694) (.leaf 40709)) (.node 40739 (.leaf 40724) (.leaf 40739))))

private def t16 : NTree :=
  (.node 18913 (.node 10954 (.node 7408 (.node 5005 (.node 3775 (.node 3364 (.leaf 2965) (.node 3484 (.leaf 3364) (.leaf 3484))) (.node 4120 (.leaf 3775) (.node 4600 (.leaf 4120) (.leaf 4600)))) (.node 5269 (.node 5185 (.leaf 5005) (.node 5209 (.leaf 5185) (.leaf 5209))) (.node 6073 (.node 5914 (.leaf 5269) (.leaf 5914)) (.node 7129 (.leaf 6073) (.leaf 7129))))) (.node 9430 (.node 7900 (.node 7693 (.leaf 7408) (.node 7744 (.leaf 7693) (.leaf 7744))) (.node 8569 (.node 8470 (.leaf 7900) (.leaf 8470)) (.node 9283 (.leaf 8569) (.leaf 9283)))) (.node 9880 (.node 9445 (.leaf 9430) (.node 9478 (.leaf 9445) (.leaf 9478))) (.node 10324 (.node 9940 (.leaf 9880) (.leaf 9940)) (.node 10603 (.leaf 10324) (.leaf 10603)))))) (.node 13744 (.node 12583 (.node 11479 (.node 10960 (.leaf 10954) (.node 11050 (.leaf 10960) (.leaf 11050))) (.node 11599 (.leaf 11479) (.node 12235 (.leaf 11599) (.leaf 12235)))) (.node 13060 (.node 12688 (.leaf 12583) (.node 12775 (.leaf 12688) (.leaf 12775))) (.node 13360 (.node 13108 (.leaf 13060) (.leaf 13108)) (.node 13675 (.leaf 13360) (.leaf 13675))))) (.node 15973 (.node 14908 (.node 14173 (.leaf 13744) (.node 14650 (.leaf 14173) (.leaf 14650))) (.node 15724 (.node 15610 (.leaf 14908) (.leaf 15610)) (.node 15790 (.leaf 15724) (.leaf 15790)))) (.node 17620 (.node 16705 (.leaf 15973) (.node 16714 (.leaf 16705) (.leaf 16714))) (.node 18130 (.node 18049 (.leaf 17620) (.leaf 18049)) (.node 18544 (.leaf 18130) (.leaf 18544))))))) (.node 30589 (.node 25405 (.node 22993 (.node 22375 (.node 19024 (.leaf 18913) (.node 22090 (.leaf 19024) (.leaf 22090))) (.node 22909 (.leaf 22375) (.node 22969 (.leaf 22909) (.leaf 22969)))) (.node 23530 (.node 23059 (.leaf 22993) (.node 23500 (.leaf 23059) (.leaf 23500))) (.node 25078 (.node 24445 (.leaf 23530) (.leaf 24445)) (.node 25099 (.leaf 25078) (.leaf 25099))))) (.node 26965 (.node 26035 (.node 25549 (.leaf 25405) (.node 25639 (.leaf 25549) (.leaf 25639))) (.node 26563 (.node 26560 (.leaf 26035) (.leaf 26560)) (.node 26935 (.leaf 26563) (.leaf 26935)))) (.node 27499 (.node 27109 (.leaf 26965) (.node 27448 (.leaf 27109) (.leaf 27448))) (.node 28159 (.node 28150 (.leaf 27499) (.leaf 28150)) (.node 29578 (.leaf 28159) (.leaf 29578)))))) (.node 36700 (.node 33928 (.node 31873 (.node 30760 (.leaf 30589) (.node 31825 (.leaf 30760) (.leaf 31825))) (.node 33379 (.node 32143 (.leaf 31873) (.leaf 32143)) (.node 33385 (.leaf 33379) (.leaf 33385)))) (.node 35695 (.node 34528 (.leaf 33928) (.node 35014 (.leaf 34528) (.leaf 35014))) (.node 35938 (.node 35905 (.leaf 35695) (.leaf 35905)) (.node 35989 (.leaf 35938) (.leaf 35989))))) (.node 39979 (.node 37639 (.node 37033 (.leaf 36700) (.node 37285 (.leaf 37033) (.leaf 37285))) (.node 39598 (.node 39409 (.leaf 37639) (.leaf 39409)) (.node 39814 (.leaf 39598) (.leaf 39814)))) (.node 40549 (.node 40069 (.leaf 39979) (.node 40450 (.leaf 40069) (.leaf 40450))) (.node 40735 (.node 40558 (.leaf 40549) (.leaf 40558)) (.node 40753 (.leaf 40735) (.leaf 40753))))))))

private def t17 : NTree :=
  (.node 21665 (.node 12029 (.node 4904 (.node 3869 (.node 2759 (.node 2639 (.leaf 2375) (.leaf 2639)) (.node 3530 (.leaf 2759) (.node 3815 (.leaf 3530) (.leaf 3815)))) (.node 4499 (.node 4034 (.leaf 3869) (.leaf 4034)) (.node 4859 (.leaf 4499) (.node 4901 (.leaf 4859) (.leaf 4901))))) (.node 7784 (.node 6035 (.node 5264 (.leaf 4904) (.leaf 5264)) (.node 7424 (.leaf 6035) (.node 7715 (.leaf 7424) (.leaf 7715)))) (.node 8234 (.node 7904 (.leaf 7784) (.leaf 7904)) (.node 9140 (.leaf 8234) (.node 11975 (.leaf 9140) (.leaf 11975)))))) (.node 15809 (.node 14615 (.node 13520 (.node 12674 (.leaf 12029) (.leaf 12674)) (.node 13694 (.leaf 13520) (.node 13790 (.leaf 13694) (.leaf 13790)))) (.node 14879 (.node 14675 (.leaf 14615) (.leaf 14675)) (.node 14885 (.leaf 14879) (.node 15485 (.leaf 14885) (.leaf 15485))))) (.node 17645 (.node 16820 (.node 16469 (.leaf 15809) (.leaf 16469)) (.node 16994 (.leaf 16820) (.node 17489 (.leaf 16994) (.leaf 17489)))) (.node 18590 (.node 17759 (.leaf 17645) (.leaf 17759)) (.node 18605 (.leaf 18590) (.node 18704 (.leaf 18605) (.leaf 18704))))))) (.node 29366 (.node 27110 (.node 22070 (.node 21734 (.node 21674 (.leaf 21665) (.leaf 21674)) (.node 21809 (.leaf 21734) (.node 21854 (.leaf 21809) (.leaf 21854)))) (.node 23591 (.node 23576 (.leaf 22070) (.leaf 23576)) (.node 24059 (.leaf 23591) (.node 24230 (.leaf 24059) (.leaf 24230))))) (.node 28184 (.node 27335 (.node 27224 (.leaf 27110) (.leaf 27224)) (.node 27440 (.leaf 27335) (.node 27815 (.leaf 27440) (.leaf 27815)))) (.node 28574 (.node 28475 (.leaf 28184) (.leaf 28475)) (.node 29201 (.leaf 28574) (.node 29246 (.leaf 29201) (.leaf 29246)))))) (.node 33764 (.node 32075 (.node 30740 (.node 29564 (.leaf 29366) (.leaf 29564)) (.node 31304 (.leaf 30740) (.node 31379 (.leaf 31304) (.leaf 31379)))) (.node 32810 (.node 32165 (.leaf 32075) (.leaf 32165)) (.node 33131 (.leaf 32810) (.node 33656 (.leaf 33131) (.leaf 33656))))) (.node 36686 (.node 34874 (.node 33989 (.leaf 33764) (.leaf 33989)) (.node 36185 (.leaf 34874) (.node 36659 (.leaf 36185) (.leaf 36659)))) (.node 38834 (.node 37124 (.leaf 36686) (.node 37880 (.leaf 37124) (.leaf 37880))) (.node 39455 (.leaf 38834) (.node 40481 (.leaf 39455) (.leaf 40481))))))))

private def t18 : NTree :=
  (.node 25438 (.node 5020 (.node 4888 (.leaf 3463) (.node 4975 (.leaf 4888) (.leaf 4975))) (.node 14149 (.node 8863 (.leaf 5020) (.leaf 8863)) (.node 19264 (.leaf 14149) (.leaf 19264)))) (.node 32530 (.node 30643 (.leaf 25438) (.node 31249 (.leaf 30643) (.leaf 31249))) (.node 35518 (.node 34639 (.leaf 32530) (.leaf 34639)) (.node 40294 (.leaf 35518) (.leaf 40294)))))

private def t19 : NTree :=
  (.node 24566 (.node 14165 (.node 9146 (.leaf 3086) (.node 11120 (.leaf 9146) (.leaf 11120))) (.node 19106 (.leaf 14165) (.node 23870 (.leaf 19106) (.leaf 23870)))) (.node 28346 (.node 26435 (.leaf 24566) (.node 28079 (.leaf 26435) (.leaf 28079))) (.node 32036 (.node 28850 (.leaf 28346) (.leaf 28850)) (.node 37325 (.leaf 32036) (.leaf 37325)))))

private def t20 : NTree :=
  (.node 19045 (.node 9400 (.node 7960 (.node 5230 (.leaf 2380) (.leaf 5230)) (.node 8275 (.leaf 7960) (.leaf 8275))) (.node 14914 (.node 11644 (.leaf 9400) (.leaf 11644)) (.node 16684 (.leaf 14914) (.node 18415 (.leaf 16684) (.leaf 18415))))) (.node 33025 (.node 27424 (.node 25204 (.leaf 19045) (.leaf 25204)) (.node 29935 (.leaf 27424) (.node 31984 (.leaf 29935) (.leaf 31984)))) (.node 39160 (.node 35878 (.leaf 33025) (.leaf 35878)) (.node 39304 (.leaf 39160) (.node 40585 (.leaf 39304) (.leaf 40585))))))

private def t21 : NTree :=
  (.node 14969 (.node 11900 (.node 7049 (.leaf 2369) (.node 9929 (.leaf 7049) (.leaf 9929))) (.node 13505 (.leaf 11900) (.node 14789 (.leaf 13505) (.leaf 14789)))) (.node 27779 (.node 16244 (.leaf 14969) (.node 26699 (.leaf 16244) (.leaf 26699))) (.node 32654 (.node 29579 (.leaf 27779) (.leaf 29579)) (.node 34184 (.leaf 32654) (.leaf 34184)))))

private def t22 : NTree :=
  (.node 39415 (.node 17470 (.leaf 13138) (.leaf 17470)) (.node 40354 (.leaf 39415) (.leaf 40354)))

private def t23 : NTree :=
  (.node 26069 (.node 14150 (.leaf 13529) (.leaf 14150)) (.node 28316 (.leaf 26069) (.leaf 28316)))

private def t24 : NTree :=
  (.node 18949 (.node 10699 (.node 4843 (.leaf 4285) (.leaf 4843)) (.node 17398 (.leaf 10699) (.leaf 17398))) (.node 32074 (.node 23389 (.leaf 18949) (.leaf 23389)) (.node 39259 (.leaf 32074) (.node 40243 (.leaf 39259) (.leaf 40243)))))

private def t25 : NTree :=
  (.node 27050 (.node 19076 (.node 14795 (.leaf 13361) (.leaf 14795)) (.node 25961 (.leaf 19076) (.leaf 25961))) (.node 29606 (.node 28835 (.leaf 27050) (.leaf 28835)) (.node 31631 (.leaf 29606) (.node 35030 (.leaf 31631) (.leaf 35030)))))

private def t26 : NTree :=
  (.node 26725 (.node 24115 (.leaf 12115) (.leaf 24115)) (.node 32605 (.leaf 26725) (.leaf 32605)))

private def t27 : NTree :=
  (.node 23159 (.node 8816 (.leaf 5729) (.node 11459 (.leaf 8816) (.leaf 11459))) (.node 25229 (.leaf 23159) (.node 31874 (.leaf 25229) (.leaf 31874))))

private def t28 : NTree :=
  (.leaf 30679)

private def t29 : NTree :=
  (.leaf 36245)

private def t32 : NTree :=
  (.node 17050 (.node 9865 (.node 5965 (.node 3685 (.node 2869 (.node 2803 (.leaf 2419) (.leaf 2803)) (.node 3370 (.leaf 2869) (.node 3433 (.leaf 3370) (.leaf 3433)))) (.node 4885 (.node 4264 (.leaf 3685) (.leaf 4264)) (.node 5650 (.leaf 4885) (.node 5800 (.leaf 5650) (.leaf 5800))))) (.node 6898 (.node 6100 (.node 6010 (.leaf 5965) (.leaf 6010)) (.node 6724 (.leaf 6100) (.node 6889 (.leaf 6724) (.leaf 6889)))) (.node 8110 (.node 7090 (.leaf 6898) (.node 7165 (.leaf 7090) (.leaf 7165))) (.node 8968 (.leaf 8110) (.node 9235 (.leaf 8968) (.leaf 9235)))))) (.node 13390 (.node 12085 (.node 10393 (.node 10090 (.leaf 9865) (.leaf 10090)) (.node 10609 (.leaf 10393) (.node 11599 (.leaf 10609) (.leaf 11599)))) (.node 12229 (.node 12145 (.leaf 12085) (.node 12184 (.leaf 12145) (.leaf 12184))) (.node 12400 (.leaf 12229) (.node 12484 (.leaf 12400) (.leaf 12484))))) (.node 14515 (.node 14245 (.node 14095 (.leaf 13390) (.leaf 14095)) (.node 14254 (.leaf 14245) (.node 14425 (.leaf 14254) (.leaf 14425)))) (.node 15340 (.node 15238 (.leaf 14515) (.node 15304 (.leaf 15238) (.leaf 15304))) (.node 16330 (.leaf 15340) (.node 16819 (.leaf 16330) (.leaf 16819))))))) (.node 31018 (.node 24130 (.node 19069 (.node 18358 (.node 17869 (.leaf 17050) (.leaf 17869)) (.node 18715 (.leaf 18358) (.node 18970 (.leaf 18715) (.leaf 18970)))) (.node 22060 (.node 19183 (.leaf 19069) (.node 21640 (.leaf 19183) (.leaf 21640))) (.node 22429 (.leaf 22060) (.node 22675 (.leaf 22429) (.leaf 22675))))) (.node 26713 (.node 24889 (.node 24580 (.leaf 24130) (.leaf 24580)) (.node 26284 (.leaf 24889) (.node 26665 (.leaf 26284) (.leaf 26665)))) (.node 27853 (.node 26968 (.leaf 26713) (.node 27295 (.leaf 26968) (.leaf 27295))) (.node 28123 (.leaf 27853) (.node 30985 (.leaf 28123) (.leaf 30985)))))) (.node 34954 (.node 31939 (.node 31345 (.node 31294 (.leaf 31018) (.leaf 31294)) (.node 31393 (.leaf 31345) (.node 31420 (.leaf 31393) (.leaf 31420)))) (.node 32614 (.node 31999 (.leaf 31939) (.node 32164 (.leaf 31999) (.leaf 32164))) (.node 32620 (.leaf 32614) (.node 34033 (.leaf 32620) (.leaf 34033))))) (.node 39475 (.node 38344 (.node 35098 (.leaf 34954) (.leaf 35098)) (.node 38443 (.leaf 38344) (.node 38800 (.leaf 38443) (.leaf 38800)))) (.node 40393 (.node 39799 (.leaf 39475) (.node 39925 (.leaf 39799) (.leaf 39925))) (.node 40483 (.leaf 40393) (.node 40633 (.leaf 40483) (.leaf 40633))))))))

private def t33 : NTree :=
  (.node 23255 (.node 13274 (.node 5171 (.node 3029 (.node 2960 (.node 2690 (.leaf 2579) (.leaf 2690)) (.node 3011 (.leaf 2960) (.leaf 3011))) (.node 4679 (.node 3755 (.leaf 3029) (.leaf 3755)) (.node 4991 (.leaf 4679) (.leaf 4991)))) (.node 7304 (.node 6794 (.node 5744 (.leaf 5171) (.leaf 5744)) (.node 7190 (.leaf 6794) (.leaf 7190))) (.node 10925 (.node 8081 (.leaf 7304) (.leaf 8081)) (.node 11489 (.leaf 10925) (.node 13064 (.leaf 11489) (.leaf 13064)))))) (.node 18344 (.node 15209 (.node 13835 (.node 13814 (.leaf 13274) (.leaf 13814)) (.node 14339 (.leaf 13835) (.leaf 14339))) (.node 16445 (.node 15899 (.leaf 15209) (.leaf 15899)) (.node 16595 (.leaf 16445) (.node 17519 (.leaf 16595) (.leaf 17519))))) (.node 21800 (.node 18434 (.node 18374 (.leaf 18344) (.leaf 18374)) (.node 19109 (.leaf 18434) (.leaf 19109))) (.node 22634 (.node 22184 (.leaf 21800) (.leaf 22184)) (.node 22865 (.leaf 22634) (.node 23249 (.leaf 22865) (.leaf 23249))))))) (.node 32570 (.node 28409 (.node 26330 (.node 25640 (.node 25124 (.leaf 23255) (.leaf 25124)) (.node 26129 (.leaf 25640) (.leaf 26129))) (.node 27125 (.node 27014 (.leaf 26330) (.leaf 27014)) (.node 27464 (.leaf 27125) (.node 27845 (.leaf 27464) (.leaf 27845))))) (.node 29774 (.node 28580 (.node 28439 (.leaf 28409) (.leaf 28439)) (.node 28859 (.leaf 28580) (.leaf 28859))) (.node 31469 (.node 29831 (.leaf 29774) (.leaf 29831)) (.node 31919 (.leaf 31469) (.node 31994 (.leaf 31919) (.leaf 31994)))))) (.node 36410 (.node 33560 (.node 32906 (.node 32729 (.leaf 32570) (.leaf 32729)) (.node 33359 (.leaf 32906) (.leaf 33359))) (.node 35219 (.node 34109 (.leaf 33560) (.leaf 34109)) (.node 35264 (.leaf 35219) (.node 36029 (.leaf 35264) (.leaf 36029))))) (.node 38219 (.node 36914 (.node 36854 (.leaf 36410) (.leaf 36854)) (.node 38165 (.leaf 36914) (.leaf 38165))) (.node 38345 (.node 38309 (.leaf 38219) (.leaf 38309)) (.node 40640 (.leaf 38345) (.node 40706 (.leaf 40640) (.leaf 40706))))))))

private def t34 : NTree :=
  (.node 26050 (.node 14284 (.node 8230 (.node 6238 (.leaf 4600) (.leaf 6238)) (.node 8890 (.leaf 8230) (.leaf 8890))) (.node 16204 (.node 15820 (.leaf 14284) (.leaf 15820)) (.node 18790 (.leaf 16204) (.node 22255 (.leaf 18790) (.leaf 22255))))) (.node 34918 (.node 30913 (.node 30814 (.leaf 26050) (.leaf 30814)) (.node 33805 (.leaf 30913) (.leaf 33805))) (.node 37279 (.node 36115 (.leaf 34918) (.leaf 36115)) (.node 39910 (.leaf 37279) (.node 40639 (.leaf 39910) (.leaf 40639))))))

private def t35 : NTree :=
  (.node 15674 (.node 11384 (.node 4619 (.node 4031 (.leaf 3866) (.leaf 4031)) (.node 6764 (.leaf 4619) (.leaf 6764))) (.node 13625 (.node 11690 (.leaf 11384) (.leaf 11690)) (.node 13859 (.leaf 13625) (.leaf 13859)))) (.node 26234 (.node 24914 (.node 19181 (.leaf 15674) (.leaf 19181)) (.node 25541 (.leaf 24914) (.leaf 25541))) (.node 29960 (.node 29411 (.leaf 26234) (.leaf 29411)) (.node 33494 (.leaf 29960) (.node 38240 (.leaf 33494) (.leaf 38240))))))

private def t36 : NTree :=
  (.node 26359 (.node 14284 (.node 11410 (.node 11029 (.leaf 5770) (.leaf 11029)) (.node 12439 (.leaf 11410) (.leaf 12439))) (.node 16660 (.node 15334 (.leaf 14284) (.leaf 15334)) (.node 18505 (.leaf 16660) (.node 24784 (.leaf 18505) (.leaf 24784))))) (.node 32710 (.node 27460 (.node 26548 (.leaf 26359) (.leaf 26548)) (.node 29305 (.leaf 27460) (.node 32029 (.leaf 29305) (.leaf 32029)))) (.node 39505 (.node 39229 (.leaf 32710) (.leaf 39229)) (.node 39790 (.leaf 39505) (.node 40399 (.leaf 39790) (.leaf 40399))))))

private def t37 : NTree :=
  (.node 14720 (.node 11174 (.node 10544 (.leaf 5504) (.node 11000 (.leaf 10544) (.leaf 11000))) (.node 14180 (.node 13724 (.leaf 11174) (.leaf 13724)) (.node 14249 (.leaf 14180) (.leaf 14249)))) (.node 24494 (.node 21770 (.leaf 14720) (.node 21974 (.leaf 21770) (.leaf 21974))) (.node 28376 (.node 27419 (.leaf 24494) (.leaf 27419)) (.node 29759 (.leaf 28376) (.leaf 29759)))))

private def t38 : NTree :=
  (.node 40744 (.leaf 6289) (.leaf 40744))

private def t39 : NTree :=
  (.node 17840 (.leaf 13640) (.node 29441 (.leaf 17840) (.leaf 29441)))

private def t40 : NTree :=
  (.node 23464 (.node 9919 (.leaf 6088) (.leaf 9919)) (.node 39949 (.leaf 23464) (.leaf 39949)))

private def t41 : NTree :=
  (.node 28535 (.node 18476 (.leaf 14540) (.leaf 18476)) (.node 29261 (.leaf 28535) (.leaf 29261)))

private def t42 : NTree :=
  (.node 35995 (.leaf 33730) (.leaf 35995))

private def t43 : NTree :=
  (.leaf 24779)

private def t44 : NTree :=
  (.node 31909 (.leaf 25573) (.leaf 31909))

private def t45 : NTree :=
  (.leaf 36350)

private def t48 : NTree :=
  (.node 22018 (.node 12370 (.node 9754 (.node 6043 (.leaf 2578) (.leaf 6043)) (.node 10924 (.leaf 9754) (.leaf 10924))) (.node 16198 (.node 13834 (.leaf 12370) (.leaf 13834)) (.node 16525 (.leaf 16198) (.node 17428 (.leaf 16525) (.leaf 17428))))) (.node 32158 (.node 26503 (.node 25315 (.leaf 22018) (.leaf 25315)) (.node 30715 (.leaf 26503) (.leaf 30715))) (.node 32830 (.node 32824 (.leaf 32158) (.leaf 32824)) (.node 35545 (.leaf 32830) (.node 38584 (.leaf 35545) (.leaf 38584))))))

private def t49 : NTree :=
  (.node 26036 (.node 21755 (.node 10514 (.leaf 7280) (.node 11084 (.leaf 10514) (.leaf 11084))) (.node 21899 (.leaf 21755) (.node 24479 (.leaf 21899) (.leaf 24479)))) (.node 34844 (.node 28520 (.leaf 26036) (.node 31244 (.leaf 28520) (.leaf 31244))) (.node 37940 (.node 35141 (.leaf 34844) (.leaf 35141)) (.node 39425 (.leaf 37940) (.leaf 39425)))))

private def t50 : NTree :=
  (.node 33064 (.node 6334 (.leaf 4948) (.leaf 6334)) (.node 38305 (.leaf 33064) (.leaf 38305)))

private def t51 : NTree :=
  (.node 28760 (.leaf 17870) (.node 38066 (.leaf 28760) (.leaf 38066)))

private def t52 : NTree :=
  (.node 25300 (.node 12340 (.leaf 6013) (.node 13075 (.leaf 12340) (.leaf 13075))) (.node 28084 (.node 27010 (.leaf 25300) (.leaf 27010)) (.node 30790 (.leaf 28084) (.leaf 30790))))

private def t53 : NTree :=
  (.node 31289 (.node 28400 (.leaf 21824) (.leaf 28400)) (.node 34949 (.leaf 31289) (.node 36779 (.leaf 34949) (.leaf 36779))))

private def t54 : NTree :=
  (.leaf 4843)

private def t55 : NTree :=
  (.node 28835 (.leaf 19076) (.leaf 28835))

private def t56 : NTree :=
  (.node 8845 (.leaf 2518) (.node 22165 (.leaf 8845) (.leaf 22165)))

private def t57 : NTree :=
  (.leaf 6734)

private def t58 : NTree :=
  (.node 33124 (.leaf 29983) (.leaf 33124))

private def t59 : NTree :=
  (.leaf 9935)

private def t62 : NTree :=
  (.leaf 38425)

private def t63 : NTree :=
  (.leaf 40754)

private def tree (m : ℕ) : NTree :=
  if m < 32 then
    if m < 16 then
      if m < 8 then
        if m < 4 then
          if m < 2 then
            if m < 1 then
              .nil
            else
              t1
          else
            if m < 3 then
              t2
            else
              t3
        else
          if m < 6 then
            if m < 5 then
              t4
            else
              t5
          else
            if m < 7 then
              t6
            else
              t7
      else
        if m < 12 then
          if m < 10 then
            if m < 9 then
              t8
            else
              t9
          else
            if m < 11 then
              t10
            else
              t11
        else
          if m < 14 then
            if m < 13 then
              t12
            else
              t13
          else
            if m < 15 then
              t14
            else
              t15
    else
      if m < 24 then
        if m < 20 then
          if m < 18 then
            if m < 17 then
              t16
            else
              t17
          else
            if m < 19 then
              t18
            else
              t19
        else
          if m < 22 then
            if m < 21 then
              t20
            else
              t21
          else
            if m < 23 then
              t22
            else
              t23
      else
        if m < 28 then
          if m < 26 then
            if m < 25 then
              t24
            else
              t25
          else
            if m < 27 then
              t26
            else
              t27
        else
          if m < 30 then
            if m < 29 then
              t28
            else
              t29
          else
            if m < 31 then
              .nil
            else
              .nil
  else
    if m < 48 then
      if m < 40 then
        if m < 36 then
          if m < 34 then
            if m < 33 then
              t32
            else
              t33
          else
            if m < 35 then
              t34
            else
              t35
        else
          if m < 38 then
            if m < 37 then
              t36
            else
              t37
          else
            if m < 39 then
              t38
            else
              t39
      else
        if m < 44 then
          if m < 42 then
            if m < 41 then
              t40
            else
              t41
          else
            if m < 43 then
              t42
            else
              t43
        else
          if m < 46 then
            if m < 45 then
              t44
            else
              t45
          else
            if m < 47 then
              .nil
            else
              .nil
    else
      if m < 56 then
        if m < 52 then
          if m < 50 then
            if m < 49 then
              t48
            else
              t49
          else
            if m < 51 then
              t50
            else
              t51
        else
          if m < 54 then
            if m < 53 then
              t52
            else
              t53
          else
            if m < 55 then
              t54
            else
              t55
      else
        if m < 60 then
          if m < 58 then
            if m < 57 then
              t56
            else
              t57
          else
            if m < 59 then
              t58
            else
              t59
        else
          if m < 62 then
            if m < 61 then
              .nil
            else
              .nil
          else
            if m < 63 then
              t62
            else
              t63

private theorem hdmod : ∀ u : Fin 64, dmod u.val = maskMod5 primes u.val := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s1 : (tree 1).all (closedRow5 6 dmod tree 1) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s2 : (tree 2).all (closedRow5 6 dmod tree 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s3 : (tree 3).all (closedRow5 6 dmod tree 3) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : (tree 4).all (closedRow5 6 dmod tree 4) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s5 : (tree 5).all (closedRow5 6 dmod tree 5) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : (tree 6).all (closedRow5 6 dmod tree 6) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s7 : (tree 7).all (closedRow5 6 dmod tree 7) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : (tree 8).all (closedRow5 6 dmod tree 8) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s9 : (tree 9).all (closedRow5 6 dmod tree 9) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : (tree 10).all (closedRow5 6 dmod tree 10) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s11 : (tree 11).all (closedRow5 6 dmod tree 11) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : (tree 12).all (closedRow5 6 dmod tree 12) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s13 : (tree 13).all (closedRow5 6 dmod tree 13) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : (tree 14).all (closedRow5 6 dmod tree 14) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s15 : (tree 15).all (closedRow5 6 dmod tree 15) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : (tree 16).all (closedRow5 6 dmod tree 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s17 : (tree 17).all (closedRow5 6 dmod tree 17) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : (tree 18).all (closedRow5 6 dmod tree 18) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s19 : (tree 19).all (closedRow5 6 dmod tree 19) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : (tree 20).all (closedRow5 6 dmod tree 20) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s21 : (tree 21).all (closedRow5 6 dmod tree 21) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : (tree 22).all (closedRow5 6 dmod tree 22) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s23 : (tree 23).all (closedRow5 6 dmod tree 23) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : (tree 24).all (closedRow5 6 dmod tree 24) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s25 : (tree 25).all (closedRow5 6 dmod tree 25) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : (tree 26).all (closedRow5 6 dmod tree 26) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s27 : (tree 27).all (closedRow5 6 dmod tree 27) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : (tree 28).all (closedRow5 6 dmod tree 28) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s29 : (tree 29).all (closedRow5 6 dmod tree 29) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : (tree 32).all (closedRow5 6 dmod tree 32) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s33 : (tree 33).all (closedRow5 6 dmod tree 33) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s34 : (tree 34).all (closedRow5 6 dmod tree 34) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s35 : (tree 35).all (closedRow5 6 dmod tree 35) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : (tree 36).all (closedRow5 6 dmod tree 36) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s37 : (tree 37).all (closedRow5 6 dmod tree 37) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : (tree 38).all (closedRow5 6 dmod tree 38) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s39 : (tree 39).all (closedRow5 6 dmod tree 39) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : (tree 40).all (closedRow5 6 dmod tree 40) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s41 : (tree 41).all (closedRow5 6 dmod tree 41) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : (tree 42).all (closedRow5 6 dmod tree 42) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s43 : (tree 43).all (closedRow5 6 dmod tree 43) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : (tree 44).all (closedRow5 6 dmod tree 44) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s45 : (tree 45).all (closedRow5 6 dmod tree 45) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : (tree 48).all (closedRow5 6 dmod tree 48) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s49 : (tree 49).all (closedRow5 6 dmod tree 49) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : (tree 50).all (closedRow5 6 dmod tree 50) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s51 : (tree 51).all (closedRow5 6 dmod tree 51) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s52 : (tree 52).all (closedRow5 6 dmod tree 52) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s53 : (tree 53).all (closedRow5 6 dmod tree 53) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s54 : (tree 54).all (closedRow5 6 dmod tree 54) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s55 : (tree 55).all (closedRow5 6 dmod tree 55) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : (tree 56).all (closedRow5 6 dmod tree 56) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s57 : (tree 57).all (closedRow5 6 dmod tree 57) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : (tree 58).all (closedRow5 6 dmod tree 58) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s59 : (tree 59).all (closedRow5 6 dmod tree 59) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s62 : (tree 62).all (closedRow5 6 dmod tree 62) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : (tree 63).all (closedRow5 6 dmod tree 63) = true := by decide +kernel

private theorem hclosed : ∀ m, 1 ≤ m → m < 64 → (tree m).all (closedRow5 6 dmod tree m) = true :=
  (split_range 1 32 64 (split_range 1 16 32 (split_range 1 8 16 (split_range 1 4 8 (split_range 1 2 4 (single_range 1 s1) (split_range 2 3 4 (single_range 2 s2) (single_range 3 s3))) (split_range 4 6 8 (split_range 4 5 6 (single_range 4 s4) (single_range 5 s5)) (split_range 6 7 8 (single_range 6 s6) (single_range 7 s7)))) (split_range 8 12 16 (split_range 8 10 12 (split_range 8 9 10 (single_range 8 s8) (single_range 9 s9)) (split_range 10 11 12 (single_range 10 s10) (single_range 11 s11))) (split_range 12 14 16 (split_range 12 13 14 (single_range 12 s12) (single_range 13 s13)) (split_range 14 15 16 (single_range 14 s14) (single_range 15 s15))))) (split_range 16 24 32 (split_range 16 20 24 (split_range 16 18 20 (split_range 16 17 18 (single_range 16 s16) (single_range 17 s17)) (split_range 18 19 20 (single_range 18 s18) (single_range 19 s19))) (split_range 20 22 24 (split_range 20 21 22 (single_range 20 s20) (single_range 21 s21)) (split_range 22 23 24 (single_range 22 s22) (single_range 23 s23)))) (split_range 24 28 32 (split_range 24 26 28 (split_range 24 25 26 (single_range 24 s24) (single_range 25 s25)) (split_range 26 27 28 (single_range 26 s26) (single_range 27 s27))) (split_range 28 30 32 (split_range 28 29 30 (single_range 28 s28) (single_range 29 s29)) (split_range 30 31 32 (single_range 30 rfl) (single_range 31 rfl)))))) (split_range 32 48 64 (split_range 32 40 48 (split_range 32 36 40 (split_range 32 34 36 (split_range 32 33 34 (single_range 32 s32) (single_range 33 s33)) (split_range 34 35 36 (single_range 34 s34) (single_range 35 s35))) (split_range 36 38 40 (split_range 36 37 38 (single_range 36 s36) (single_range 37 s37)) (split_range 38 39 40 (single_range 38 s38) (single_range 39 s39)))) (split_range 40 44 48 (split_range 40 42 44 (split_range 40 41 42 (single_range 40 s40) (single_range 41 s41)) (split_range 42 43 44 (single_range 42 s42) (single_range 43 s43))) (split_range 44 46 48 (split_range 44 45 46 (single_range 44 s44) (single_range 45 s45)) (split_range 46 47 48 (single_range 46 rfl) (single_range 47 rfl))))) (split_range 48 56 64 (split_range 48 52 56 (split_range 48 50 52 (split_range 48 49 50 (single_range 48 s48) (single_range 49 s49)) (split_range 50 51 52 (single_range 50 s50) (single_range 51 s51))) (split_range 52 54 56 (split_range 52 53 54 (single_range 52 s52) (single_range 53 s53)) (split_range 54 55 56 (single_range 54 s54) (single_range 55 s55)))) (split_range 56 60 64 (split_range 56 58 60 (split_range 56 57 58 (single_range 56 s56) (single_range 57 s57)) (split_range 58 59 60 (single_range 58 s58) (single_range 59 s59))) (split_range 60 62 64 (split_range 60 61 62 (single_range 60 rfl) (single_range 61 rfl)) (split_range 62 63 64 (single_range 62 s62) (single_range 63 s63)))))))

theorem test : MultiplierTest Q5 259 :=
  obstruction5 (r := 259) (k := 6) (B := 7) primes dmod tree
    rfl (by decide +kernel) (certified (by decide)) (by decide) (by decide)
    hdmod (by decide +kernel) hclosed

end Case259

namespace Case265

private abbrev primes : List ℕ := [3, 11, 107, 28059810762433, 593783678966863030035641, 1007715965875748226745472989687556259131]

private def dmod (u : ℕ) : Mod5 :=
  if u < 32 then
    if u < 16 then
      if u < 8 then
        if u < 4 then
          if u < 2 then
            if u < 1 then
              (1,1,1,1,1)
            else
              (0,3,3,3,3)
          else
            if u < 3 then
              (2,1,0,11,11)
            else
              (0,3,0,7,14)
        else
          if u < 6 then
            if u < 5 then
              (2,2,8,3,12)
            else
              (0,1,2,9,17)
          else
            if u < 7 then
              (1,2,0,7,18)
            else
              (0,1,0,8,16)
      else
        if u < 12 then
          if u < 10 then
            if u < 9 then
              (1,3,10,8,4)
            else
              (0,4,8,11,12)
          else
            if u < 11 then
              (2,3,0,10,6)
            else
              (0,4,0,4,18)
        else
          if u < 14 then
            if u < 13 then
              (2,1,3,11,10)
            else
              (0,3,9,7,11)
          else
            if u < 15 then
              (1,1,0,4,15)
            else
              (0,3,0,12,7)
    else
      if u < 24 then
        if u < 20 then
          if u < 18 then
            if u < 17 then
              (2,1,9,4,17)
            else
              (0,3,5,12,13)
          else
            if u < 19 then
              (1,1,0,5,16)
            else
              (0,3,0,2,10)
        else
          if u < 22 then
            if u < 21 then
              (1,2,6,12,14)
            else
              (0,1,7,10,4)
          else
            if u < 23 then
              (2,2,0,2,2)
            else
              (0,1,0,6,6)
      else
        if u < 28 then
          if u < 26 then
            if u < 25 then
              (2,3,2,6,11)
            else
              (0,4,6,5,14)
          else
            if u < 27 then
              (1,3,0,1,7)
            else
              (0,4,0,3,2)
        else
          if u < 30 then
            if u < 29 then
              (1,1,5,5,18)
            else
              (0,3,4,2,16)
          else
            if u < 31 then
              (2,1,0,3,8)
            else
              (0,3,0,9,5)
  else
    if u < 48 then
      if u < 40 then
        if u < 36 then
          if u < 34 then
            if u < 33 then
              (2,1,4,9,16)
            else
              (0,3,1,1,10)
          else
            if u < 35 then
              (1,1,0,8,5)
            else
              (0,3,0,11,15)
        else
          if u < 38 then
            if u < 37 then
              (1,2,10,1,2)
            else
              (0,1,8,3,6)
          else
            if u < 39 then
              (2,2,0,11,3)
            else
              (0,1,0,7,9)
      else
        if u < 44 then
          if u < 42 then
            if u < 41 then
              (2,3,7,7,7)
            else
              (0,4,10,8,2)
          else
            if u < 43 then
              (1,3,0,12,1)
            else
              (0,4,0,10,3)
        else
          if u < 46 then
            if u < 45 then
              (1,1,1,8,8)
            else
              (0,3,3,11,5)
          else
            if u < 47 then
              (2,1,0,10,12)
            else
              (0,3,0,4,17)
    else
      if u < 56 then
        if u < 52 then
          if u < 50 then
            if u < 49 then
              (1,1,3,10,6)
            else
              (0,3,9,4,18)
          else
            if u < 51 then
              (2,1,0,6,9)
            else
              (0,3,0,5,8)
        else
          if u < 54 then
            if u < 53 then
              (2,2,2,4,15)
            else
              (0,1,6,12,7)
          else
            if u < 55 then
              (1,2,0,5,13)
            else
              (0,1,0,2,1)
      else
        if u < 60 then
          if u < 58 then
            if u < 57 then
              (1,3,8,2,5)
            else
              (0,4,2,6,15)
          else
            if u < 59 then
              (2,3,0,9,17)
            else
              (0,4,0,1,13)
        else
          if u < 62 then
            if u < 61 then
              (2,1,9,6,3)
            else
              (0,3,5,5,9)
          else
            if u < 63 then
              (1,1,0,1,14)
            else
              (0,3,0,3,4)

private def t1 : NTree :=
  (.node 23474 (.node 13409 (.node 6929 (.node 4724 (.node 3464 (.node 2744 (.leaf 2549) (.leaf 2744)) (.node 3734 (.leaf 3464) (.node 3989 (.leaf 3734) (.leaf 3989)))) (.node 4934 (.node 4859 (.leaf 4724) (.leaf 4859)) (.node 5240 (.leaf 4934) (.node 6359 (.leaf 5240) (.leaf 6359))))) (.node 11594 (.node 7634 (.node 7409 (.leaf 6929) (.leaf 7409)) (.node 8816 (.leaf 7634) (.node 10646 (.leaf 8816) (.leaf 10646)))) (.node 12029 (.node 12014 (.leaf 11594) (.leaf 12014)) (.node 13304 (.leaf 12029) (.node 13349 (.leaf 13304) (.leaf 13349)))))) (.node 16964 (.node 14909 (.node 13619 (.node 13469 (.leaf 13409) (.leaf 13469)) (.node 14189 (.leaf 13619) (.node 14840 (.leaf 14189) (.leaf 14840)))) (.node 15254 (.node 15239 (.leaf 14909) (.leaf 15239)) (.node 15434 (.leaf 15254) (.node 16364 (.leaf 15434) (.leaf 16364))))) (.node 21689 (.node 18149 (.node 18014 (.leaf 16964) (.leaf 18014)) (.node 19079 (.leaf 18149) (.node 19214 (.leaf 19079) (.leaf 19214)))) (.node 22739 (.node 21734 (.leaf 21689) (.node 22274 (.leaf 21734) (.leaf 22274))) (.node 23285 (.leaf 22739) (.node 23294 (.leaf 23285) (.leaf 23294))))))) (.node 31424 (.node 27749 (.node 26129 (.node 25610 (.node 25499 (.leaf 23474) (.leaf 25499)) (.node 26009 (.leaf 25610) (.node 26039 (.leaf 26009) (.leaf 26039)))) (.node 26969 (.node 26399 (.leaf 26129) (.leaf 26399)) (.node 27029 (.leaf 26969) (.node 27104 (.leaf 27029) (.leaf 27104))))) (.node 29129 (.node 28754 (.node 28379 (.leaf 27749) (.leaf 28379)) (.node 28844 (.leaf 28754) (.node 29084 (.leaf 28844) (.leaf 29084)))) (.node 30296 (.node 29984 (.leaf 29129) (.leaf 29984)) (.node 30674 (.leaf 30296) (.node 31310 (.leaf 30674) (.leaf 31310)))))) (.node 35729 (.node 32819 (.node 32114 (.node 31514 (.leaf 31424) (.leaf 31514)) (.node 32504 (.leaf 32114) (.node 32789 (.leaf 32504) (.leaf 32789)))) (.node 33359 (.node 32894 (.leaf 32819) (.leaf 32894)) (.node 33929 (.leaf 33359) (.node 34559 (.leaf 33929) (.leaf 34559))))) (.node 37316 (.node 36134 (.node 36089 (.leaf 35729) (.leaf 36089)) (.node 36371 (.leaf 36134) (.node 36434 (.leaf 36371) (.leaf 36434)))) (.node 38444 (.node 38159 (.leaf 37316) (.node 38339 (.leaf 38159) (.leaf 38339))) (.node 38555 (.leaf 38444) (.node 38594 (.leaf 38555) (.leaf 38594))))))))

private def t2 : NTree :=
  (.node 21965 (.node 9190 (.node 6215 (.node 5501 (.node 4550 (.leaf 2921) (.leaf 4550)) (.node 6134 (.leaf 5501) (.leaf 6134))) (.node 8855 (.node 8050 (.leaf 6215) (.leaf 8050)) (.node 8906 (.leaf 8855) (.leaf 8906)))) (.node 12404 (.node 11261 (.node 9530 (.leaf 9190) (.leaf 9530)) (.node 11645 (.leaf 11261) (.leaf 11645))) (.node 12434 (.node 12425 (.leaf 12404) (.leaf 12425)) (.node 12835 (.leaf 12434) (.node 14381 (.leaf 12835) (.leaf 14381)))))) (.node 31961 (.node 27266 (.node 25034 (.node 25031 (.leaf 21965) (.leaf 25031)) (.node 27005 (.leaf 25034) (.leaf 27005))) (.node 28840 (.node 27319 (.leaf 27266) (.leaf 27319)) (.node 31810 (.leaf 28840) (.leaf 31810)))) (.node 36401 (.node 32930 (.node 32396 (.leaf 31961) (.leaf 32396)) (.node 35195 (.leaf 32930) (.leaf 35195))) (.node 38255 (.node 37895 (.leaf 36401) (.leaf 37895)) (.node 38410 (.leaf 38255) (.node 38570 (.leaf 38410) (.leaf 38570)))))))

private def t4 : NTree :=
  (.node 23429 (.node 11654 (.node 6899 (.node 4754 (.node 3074 (.node 2429 (.leaf 2384) (.node 2714 (.leaf 2429) (.leaf 2714))) (.node 3449 (.node 3104 (.leaf 3074) (.leaf 3104)) (.node 3899 (.leaf 3449) (.leaf 3899)))) (.node 6179 (.node 5219 (.node 4769 (.leaf 4754) (.leaf 4769)) (.node 6104 (.leaf 5219) (.leaf 6104))) (.node 6694 (.node 6344 (.leaf 6179) (.leaf 6344)) (.node 6764 (.leaf 6694) (.leaf 6764))))) (.node 8998 (.node 7799 (.node 7079 (.node 7004 (.leaf 6899) (.leaf 7004)) (.node 7739 (.leaf 7079) (.leaf 7739))) (.node 8494 (.node 8294 (.leaf 7799) (.leaf 8294)) (.node 8795 (.leaf 8494) (.leaf 8795)))) (.node 10319 (.node 10274 (.node 9344 (.leaf 8998) (.leaf 9344)) (.node 10295 (.leaf 10274) (.leaf 10295))) (.node 11570 (.node 10664 (.leaf 10319) (.leaf 10664)) (.node 11630 (.leaf 11570) (.leaf 11630)))))) (.node 15944 (.node 14609 (.node 12524 (.node 11684 (.leaf 11654) (.node 12209 (.leaf 11684) (.leaf 12209))) (.node 12854 (.node 12584 (.leaf 12524) (.leaf 12584)) (.node 13394 (.leaf 12854) (.leaf 13394)))) (.node 14969 (.node 14774 (.node 14729 (.leaf 14609) (.leaf 14729)) (.node 14944 (.leaf 14774) (.leaf 14944))) (.node 15658 (.node 15479 (.leaf 14969) (.leaf 15479)) (.node 15763 (.leaf 15658) (.leaf 15763))))) (.node 19289 (.node 17609 (.node 16319 (.node 16304 (.leaf 15944) (.leaf 16304)) (.node 16754 (.leaf 16319) (.leaf 16754))) (.node 18839 (.node 17819 (.leaf 17609) (.leaf 17819)) (.node 19183 (.leaf 18839) (.leaf 19183)))) (.node 22679 (.node 22394 (.node 21914 (.leaf 19289) (.leaf 21914)) (.node 22634 (.leaf 22394) (.leaf 22634))) (.node 22754 (.node 22739 (.leaf 22679) (.leaf 22739)) (.node 23263 (.leaf 22754) (.leaf 23263))))))) (.node 32609 (.node 28288 (.node 25514 (.node 24559 (.node 23519 (.leaf 23429) (.node 23549 (.leaf 23519) (.leaf 23549))) (.node 25334 (.node 25049 (.leaf 24559) (.leaf 25049)) (.node 25454 (.leaf 25334) (.leaf 25454)))) (.node 27479 (.node 26609 (.node 25709 (.leaf 25514) (.leaf 25709)) (.node 26669 (.leaf 26609) (.leaf 26669))) (.node 27779 (.node 27599 (.leaf 27479) (.leaf 27599)) (.node 28214 (.leaf 27779) (.leaf 28214))))) (.node 30674 (.node 29939 (.node 29624 (.node 29099 (.leaf 28288) (.leaf 29099)) (.node 29780 (.leaf 29624) (.leaf 29780))) (.node 30599 (.node 30419 (.leaf 29939) (.leaf 30419)) (.node 30644 (.leaf 30599) (.leaf 30644)))) (.node 31814 (.node 31334 (.node 31019 (.leaf 30674) (.leaf 31019)) (.node 31589 (.leaf 31334) (.leaf 31589))) (.node 32069 (.node 32054 (.leaf 31814) (.leaf 32054)) (.node 32404 (.leaf 32069) (.leaf 32404)))))) (.node 36749 (.node 34604 (.node 34034 (.node 32720 (.node 32639 (.leaf 32609) (.leaf 32639)) (.node 33104 (.leaf 32720) (.leaf 33104))) (.node 34544 (.node 34184 (.leaf 34034) (.leaf 34184)) (.node 34559 (.leaf 34544) (.leaf 34559)))) (.node 35504 (.node 34889 (.node 34814 (.leaf 34604) (.leaf 34814)) (.node 35099 (.leaf 34889) (.leaf 35099))) (.node 36329 (.node 36284 (.leaf 35504) (.leaf 36284)) (.node 36404 (.leaf 36329) (.leaf 36404))))) (.node 39254 (.node 38579 (.node 37784 (.node 37364 (.leaf 36749) (.leaf 37364)) (.node 37844 (.leaf 37784) (.leaf 37844))) (.node 38849 (.node 38818 (.leaf 38579) (.leaf 38818)) (.node 39044 (.leaf 38849) (.leaf 39044)))) (.node 40520 (.node 39899 (.node 39479 (.leaf 39254) (.leaf 39479)) (.node 40514 (.leaf 39899) (.leaf 40514))) (.node 40649 (.node 40619 (.leaf 40520) (.leaf 40619)) (.node 40709 (.leaf 40649) (.leaf 40709))))))))

private def t6 : NTree :=
  (.node 27118 (.node 26309 (.leaf 11314) (.leaf 26309)) (.node 31213 (.leaf 27118) (.node 32459 (.leaf 31213) (.leaf 32459))))

private def t7 : NTree :=
  (.node 23390 (.leaf 6041) (.node 35171 (.leaf 23390) (.leaf 35171)))

private def t8 : NTree :=
  (.node 29834 (.node 17399 (.node 11444 (.node 7033 (.node 5639 (.leaf 4804) (.node 6629 (.leaf 5639) (.leaf 6629))) (.node 11083 (.leaf 7033) (.node 11314 (.leaf 11083) (.leaf 11314)))) (.node 14263 (.node 13844 (.leaf 11444) (.node 14144 (.leaf 13844) (.leaf 14144))) (.node 15569 (.node 14975 (.leaf 14263) (.leaf 14975)) (.node 16984 (.leaf 15569) (.leaf 16984))))) (.node 25199 (.node 18134 (.node 17759 (.leaf 17399) (.node 17885 (.leaf 17759) (.leaf 17885))) (.node 18914 (.node 18589 (.leaf 18134) (.leaf 18589)) (.node 22639 (.leaf 18914) (.leaf 22639)))) (.node 27118 (.node 26144 (.leaf 25199) (.node 26294 (.leaf 26144) (.leaf 26294))) (.node 28184 (.node 28109 (.leaf 27118) (.leaf 28109)) (.node 28289 (.leaf 28184) (.leaf 28289)))))) (.node 37829 (.node 35561 (.node 33449 (.node 29966 (.leaf 29834) (.node 32369 (.leaf 29966) (.leaf 32369))) (.node 34904 (.node 34739 (.leaf 33449) (.leaf 34739)) (.node 35069 (.leaf 34904) (.leaf 35069)))) (.node 36674 (.node 35699 (.leaf 35561) (.node 36074 (.leaf 35699) (.leaf 36074))) (.node 37109 (.node 36995 (.leaf 36674) (.leaf 36995)) (.node 37664 (.leaf 37109) (.leaf 37664))))) (.node 39149 (.node 38414 (.node 38096 (.leaf 37829) (.node 38144 (.leaf 38096) (.leaf 38144))) (.node 38879 (.node 38834 (.leaf 38414) (.leaf 38834)) (.node 39089 (.leaf 38879) (.leaf 39089)))) (.node 39523 (.node 39224 (.leaf 39149) (.node 39379 (.leaf 39224) (.leaf 39379))) (.node 39839 (.node 39569 (.leaf 39523) (.leaf 39569)) (.node 39854 (.leaf 39839) (.leaf 39854)))))))

private def t9 : NTree :=
  (.node 18995 (.node 13445 (.leaf 12815) (.node 15980 (.leaf 13445) (.leaf 15980))) (.node 23390 (.leaf 18995) (.node 27470 (.leaf 23390) (.leaf 27470))))

private def t10 : NTree :=
  (.node 15374 (.node 6839 (.node 3419 (.leaf 3416) (.leaf 3419)) (.node 7153 (.leaf 6839) (.node 14594 (.leaf 7153) (.leaf 14594)))) (.node 29354 (.node 17954 (.leaf 15374) (.node 27674 (.leaf 17954) (.leaf 27674))) (.node 33059 (.leaf 29354) (.node 36761 (.leaf 33059) (.leaf 36761)))))

private def t12 : NTree :=
  (.node 28790 (.node 15215 (.node 10540 (.leaf 7985) (.node 12460 (.leaf 10540) (.leaf 12460))) (.node 19195 (.leaf 15215) (.node 28465 (.leaf 19195) (.leaf 28465)))) (.node 33820 (.node 31885 (.leaf 28790) (.node 31985 (.leaf 31885) (.leaf 31985))) (.node 37085 (.leaf 33820) (.node 39460 (.leaf 37085) (.leaf 39460)))))

private def t14 : NTree :=
  (.node 38815 (.leaf 11480) (.leaf 38815))

private def t15 : NTree :=
  (.leaf 13184)

private def t16 : NTree :=
  (.node 19280 (.node 9214 (.node 6191 (.node 5260 (.node 3725 (.node 3710 (.leaf 2525) (.leaf 3710)) (.node 5255 (.leaf 3725) (.leaf 5255))) (.node 6101 (.node 5855 (.leaf 5260) (.leaf 5855)) (.node 6170 (.leaf 6101) (.leaf 6170)))) (.node 7376 (.node 6835 (.node 6350 (.leaf 6191) (.leaf 6350)) (.node 7340 (.leaf 6835) (.leaf 7340))) (.node 8150 (.node 8029 (.leaf 7376) (.leaf 8029)) (.node 8170 (.leaf 8150) (.node 8240 (.leaf 8170) (.leaf 8240)))))) (.node 13564 (.node 10480 (.node 10025 (.node 9764 (.leaf 9214) (.leaf 9764)) (.node 10145 (.leaf 10025) (.leaf 10145))) (.node 11576 (.node 10946 (.leaf 10480) (.leaf 10946)) (.node 12521 (.leaf 11576) (.leaf 12521)))) (.node 17105 (.node 14720 (.node 14306 (.leaf 13564) (.leaf 14306)) (.node 16375 (.leaf 14720) (.leaf 16375))) (.node 18725 (.node 17570 (.leaf 17105) (.leaf 17570)) (.node 18731 (.leaf 18725) (.node 18800 (.leaf 18731) (.leaf 18800))))))) (.node 30655 (.node 24980 (.node 22835 (.node 22195 (.node 21716 (.leaf 19280) (.leaf 21716)) (.node 22310 (.leaf 22195) (.leaf 22310))) (.node 23420 (.node 23015 (.leaf 22835) (.leaf 23015)) (.node 23785 (.leaf 23420) (.leaf 23785)))) (.node 27440 (.node 26525 (.node 26320 (.leaf 24980) (.leaf 26320)) (.node 26966 (.leaf 26525) (.leaf 26966))) (.node 28580 (.node 27814 (.leaf 27440) (.leaf 27814)) (.node 29155 (.leaf 28580) (.node 30305 (.leaf 29155) (.leaf 30305)))))) (.node 35885 (.node 33925 (.node 32474 (.node 32036 (.leaf 30655) (.leaf 32036)) (.node 32780 (.leaf 32474) (.leaf 32780))) (.node 34085 (.node 33985 (.leaf 33925) (.leaf 33985)) (.node 35291 (.leaf 34085) (.leaf 35291)))) (.node 38576 (.node 37430 (.node 36860 (.leaf 35885) (.leaf 36860)) (.node 38335 (.leaf 37430) (.leaf 38335))) (.node 39986 (.node 39160 (.leaf 38576) (.leaf 39160)) (.node 40175 (.leaf 39986) (.node 40280 (.leaf 40175) (.leaf 40280))))))))

private def t18 : NTree :=
  (.node 23905 (.node 16645 (.node 11530 (.leaf 5981) (.node 14321 (.leaf 11530) (.leaf 14321))) (.node 22745 (.leaf 16645) (.node 23360 (.leaf 22745) (.leaf 23360)))) (.node 35216 (.node 27530 (.leaf 23905) (.node 27535 (.leaf 27530) (.leaf 27535))) (.node 36905 (.node 35620 (.leaf 35216) (.leaf 35620)) (.node 38870 (.leaf 36905) (.leaf 38870)))))

private def t19 : NTree :=
  (.node 22109 (.node 11219 (.leaf 5609) (.leaf 11219)) (.node 30359 (.leaf 22109) (.leaf 30359)))

private def t20 : NTree :=
  (.node 27214 (.node 13154 (.node 5990 (.leaf 4544) (.node 8848 (.leaf 5990) (.leaf 8848))) (.node 18464 (.leaf 13154) (.node 18694 (.leaf 18464) (.leaf 18694)))) (.node 31475 (.node 28454 (.leaf 27214) (.node 31378 (.leaf 28454) (.leaf 31378))) (.node 36929 (.node 35249 (.leaf 31475) (.leaf 35249)) (.node 39898 (.leaf 36929) (.leaf 39898)))))

private def t21 : NTree :=
  (.node 13736 (.node 6731 (.leaf 6050) (.node 12116 (.leaf 6731) (.leaf 12116))) (.node 26165 (.leaf 13736) (.node 35996 (.leaf 26165) (.leaf 35996))))

private def t22 : NTree :=
  (.node 32129 (.node 23504 (.leaf 6419) (.node 31340 (.leaf 23504) (.leaf 31340))) (.node 36359 (.leaf 32129) (.node 38474 (.leaf 36359) (.leaf 38474))))

private def t24 : NTree :=
  (.node 24538 (.node 12644 (.node 6851 (.node 5249 (.leaf 3335) (.leaf 5249)) (.node 8390 (.leaf 6851) (.node 9989 (.leaf 8390) (.leaf 9989)))) (.node 16796 (.node 13064 (.leaf 12644) (.leaf 13064)) (.node 18434 (.leaf 16796) (.node 21929 (.leaf 18434) (.leaf 21929))))) (.node 31603 (.node 26233 (.node 25289 (.leaf 24538) (.leaf 25289)) (.node 28439 (.leaf 26233) (.node 31259 (.leaf 28439) (.leaf 31259)))) (.node 34934 (.node 32878 (.leaf 31603) (.leaf 32878)) (.node 36689 (.leaf 34934) (.node 36869 (.leaf 36689) (.leaf 36869))))))

private def t26 : NTree :=
  (.node 14713 (.leaf 13139) (.node 28424 (.leaf 14713) (.leaf 28424)))

private def t28 : NTree :=
  (.node 24835 (.node 13100 (.leaf 5005) (.node 14650 (.leaf 13100) (.leaf 14650))) (.node 26975 (.leaf 24835) (.node 31630 (.leaf 26975) (.leaf 31630))))

private def t29 : NTree :=
  (.node 34739 (.node 28184 (.leaf 17759) (.leaf 28184)) (.node 37664 (.leaf 34739) (.leaf 37664)))

private def t30 : NTree :=
  (.node 27410 (.leaf 10720) (.leaf 27410))

private def t32 : NTree :=
  (.node 25055 (.node 10715 (.node 6745 (.node 4910 (.node 2720 (.leaf 2345) (.leaf 2720)) (.node 6425 (.leaf 4910) (.leaf 6425))) (.node 7805 (.node 7016 (.leaf 6745) (.leaf 7016)) (.node 10510 (.leaf 7805) (.leaf 10510)))) (.node 14945 (.node 11585 (.node 10970 (.leaf 10715) (.leaf 10970)) (.node 12866 (.leaf 11585) (.leaf 12866))) (.node 19180 (.node 15200 (.leaf 14945) (.leaf 15200)) (.node 21725 (.leaf 19180) (.node 22880 (.leaf 21725) (.leaf 22880)))))) (.node 32450 (.node 28375 (.node 26306 (.node 25496 (.leaf 25055) (.leaf 25496)) (.node 26540 (.leaf 26306) (.leaf 26540))) (.node 29906 (.node 29359 (.leaf 28375) (.leaf 29359)) (.node 30715 (.leaf 29906) (.node 32000 (.leaf 30715) (.leaf 32000))))) (.node 37324 (.node 35725 (.node 33760 (.leaf 32450) (.leaf 33760)) (.node 35840 (.leaf 35725) (.leaf 35840))) (.node 37675 (.node 37670 (.leaf 37324) (.leaf 37670)) (.node 38879 (.leaf 37675) (.node 39505 (.leaf 38879) (.leaf 39505)))))))

private def t34 : NTree :=
  (.node 15671 (.node 6755 (.leaf 3025) (.node 7820 (.leaf 6755) (.leaf 7820))) (.node 15821 (.leaf 15671) (.node 34145 (.leaf 15821) (.leaf 34145))))

private def t36 : NTree :=
  (.node 15709 (.node 8368 (.leaf 3464) (.leaf 8368)) (.node 23389 (.leaf 15709) (.node 36073 (.leaf 23389) (.leaf 36073))))

private def t37 : NTree :=
  (.node 24881 (.node 17030 (.leaf 11360) (.leaf 17030)) (.node 34241 (.leaf 24881) (.leaf 34241)))

private def t38 : NTree :=
  (.leaf 26015)

private def t40 : NTree :=
  (.node 30506 (.node 19303 (.leaf 13453) (.leaf 19303)) (.node 35540 (.leaf 30506) (.leaf 35540)))

private def t42 : NTree :=
  (.node 40124 (.leaf 15298) (.leaf 40124))

private def t44 : NTree :=
  (.node 9490 (.leaf 3580) (.leaf 9490))

private def t45 : NTree :=
  (.leaf 3884)

private def t46 : NTree :=
  (.leaf 24035)

private def t48 : NTree :=
  (.node 23801 (.node 11320 (.node 5020 (.leaf 3386) (.node 10526 (.leaf 5020) (.leaf 10526))) (.node 14680 (.leaf 11320) (.node 15970 (.leaf 14680) (.leaf 15970)))) (.node 27115 (.node 24560 (.leaf 23801) (.node 24790 (.leaf 24560) (.leaf 24790))) (.node 31760 (.leaf 27115) (.node 36415 (.leaf 31760) (.leaf 36415)))))

private def t49 : NTree :=
  (.node 24344 (.node 17714 (.node 12089 (.leaf 6044) (.leaf 12089)) (.node 23399 (.leaf 17714) (.leaf 23399))) (.node 31004 (.node 28079 (.leaf 24344) (.leaf 28079)) (.node 34724 (.leaf 31004) (.node 37739 (.leaf 34724) (.leaf 37739)))))

private def t50 : NTree :=
  (.node 39965 (.leaf 29470) (.leaf 39965))

private def t52 : NTree :=
  (.node 8009 (.leaf 2849) (.node 12830 (.leaf 8009) (.leaf 12830)))

private def t56 : NTree :=
  (.node 7304 (.node 2579 (.leaf 2563) (.leaf 2579)) (.node 16919 (.leaf 7304) (.leaf 16919)))

private def t58 : NTree :=
  (.leaf 22843)

private def t60 : NTree :=
  (.node 37865 (.leaf 5860) (.leaf 37865))

private def t62 : NTree :=
  (.leaf 38425)

private def t63 : NTree :=
  (.leaf 40754)

private def tree (m : ℕ) : NTree :=
  if m < 32 then
    if m < 16 then
      if m < 8 then
        if m < 4 then
          if m < 2 then
            if m < 1 then
              .nil
            else
              t1
          else
            if m < 3 then
              t2
            else
              .nil
        else
          if m < 6 then
            if m < 5 then
              t4
            else
              .nil
          else
            if m < 7 then
              t6
            else
              t7
      else
        if m < 12 then
          if m < 10 then
            if m < 9 then
              t8
            else
              t9
          else
            if m < 11 then
              t10
            else
              .nil
        else
          if m < 14 then
            if m < 13 then
              t12
            else
              .nil
          else
            if m < 15 then
              t14
            else
              t15
    else
      if m < 24 then
        if m < 20 then
          if m < 18 then
            if m < 17 then
              t16
            else
              .nil
          else
            if m < 19 then
              t18
            else
              t19
        else
          if m < 22 then
            if m < 21 then
              t20
            else
              t21
          else
            if m < 23 then
              t22
            else
              .nil
      else
        if m < 28 then
          if m < 26 then
            if m < 25 then
              t24
            else
              .nil
          else
            if m < 27 then
              t26
            else
              .nil
        else
          if m < 30 then
            if m < 29 then
              t28
            else
              t29
          else
            if m < 31 then
              t30
            else
              .nil
  else
    if m < 48 then
      if m < 40 then
        if m < 36 then
          if m < 34 then
            if m < 33 then
              t32
            else
              .nil
          else
            if m < 35 then
              t34
            else
              .nil
        else
          if m < 38 then
            if m < 37 then
              t36
            else
              t37
          else
            if m < 39 then
              t38
            else
              .nil
      else
        if m < 44 then
          if m < 42 then
            if m < 41 then
              t40
            else
              .nil
          else
            if m < 43 then
              t42
            else
              .nil
        else
          if m < 46 then
            if m < 45 then
              t44
            else
              t45
          else
            if m < 47 then
              t46
            else
              .nil
    else
      if m < 56 then
        if m < 52 then
          if m < 50 then
            if m < 49 then
              t48
            else
              t49
          else
            if m < 51 then
              t50
            else
              .nil
        else
          if m < 54 then
            if m < 53 then
              t52
            else
              .nil
          else
            if m < 55 then
              .nil
            else
              .nil
      else
        if m < 60 then
          if m < 58 then
            if m < 57 then
              t56
            else
              .nil
          else
            if m < 59 then
              t58
            else
              .nil
        else
          if m < 62 then
            if m < 61 then
              t60
            else
              .nil
          else
            if m < 63 then
              t62
            else
              t63

private theorem hdmod : ∀ u : Fin 64, dmod u.val = maskMod5 primes u.val := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s1 : (tree 1).all (closedRow5 6 dmod tree 1) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s2 : (tree 2).all (closedRow5 6 dmod tree 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : (tree 4).all (closedRow5 6 dmod tree 4) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : (tree 6).all (closedRow5 6 dmod tree 6) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s7 : (tree 7).all (closedRow5 6 dmod tree 7) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : (tree 8).all (closedRow5 6 dmod tree 8) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s9 : (tree 9).all (closedRow5 6 dmod tree 9) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : (tree 10).all (closedRow5 6 dmod tree 10) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : (tree 12).all (closedRow5 6 dmod tree 12) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : (tree 14).all (closedRow5 6 dmod tree 14) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s15 : (tree 15).all (closedRow5 6 dmod tree 15) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : (tree 16).all (closedRow5 6 dmod tree 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : (tree 18).all (closedRow5 6 dmod tree 18) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s19 : (tree 19).all (closedRow5 6 dmod tree 19) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : (tree 20).all (closedRow5 6 dmod tree 20) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s21 : (tree 21).all (closedRow5 6 dmod tree 21) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : (tree 22).all (closedRow5 6 dmod tree 22) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : (tree 24).all (closedRow5 6 dmod tree 24) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : (tree 26).all (closedRow5 6 dmod tree 26) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : (tree 28).all (closedRow5 6 dmod tree 28) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s29 : (tree 29).all (closedRow5 6 dmod tree 29) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : (tree 30).all (closedRow5 6 dmod tree 30) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : (tree 32).all (closedRow5 6 dmod tree 32) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s34 : (tree 34).all (closedRow5 6 dmod tree 34) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : (tree 36).all (closedRow5 6 dmod tree 36) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s37 : (tree 37).all (closedRow5 6 dmod tree 37) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : (tree 38).all (closedRow5 6 dmod tree 38) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : (tree 40).all (closedRow5 6 dmod tree 40) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : (tree 42).all (closedRow5 6 dmod tree 42) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : (tree 44).all (closedRow5 6 dmod tree 44) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s45 : (tree 45).all (closedRow5 6 dmod tree 45) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s46 : (tree 46).all (closedRow5 6 dmod tree 46) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : (tree 48).all (closedRow5 6 dmod tree 48) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s49 : (tree 49).all (closedRow5 6 dmod tree 49) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : (tree 50).all (closedRow5 6 dmod tree 50) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s52 : (tree 52).all (closedRow5 6 dmod tree 52) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : (tree 56).all (closedRow5 6 dmod tree 56) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : (tree 58).all (closedRow5 6 dmod tree 58) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : (tree 60).all (closedRow5 6 dmod tree 60) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s62 : (tree 62).all (closedRow5 6 dmod tree 62) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : (tree 63).all (closedRow5 6 dmod tree 63) = true := by decide +kernel

private theorem hclosed : ∀ m, 1 ≤ m → m < 64 → (tree m).all (closedRow5 6 dmod tree m) = true :=
  (split_range 1 32 64 (split_range 1 16 32 (split_range 1 8 16 (split_range 1 4 8 (split_range 1 2 4 (single_range 1 s1) (split_range 2 3 4 (single_range 2 s2) (single_range 3 rfl))) (split_range 4 6 8 (split_range 4 5 6 (single_range 4 s4) (single_range 5 rfl)) (split_range 6 7 8 (single_range 6 s6) (single_range 7 s7)))) (split_range 8 12 16 (split_range 8 10 12 (split_range 8 9 10 (single_range 8 s8) (single_range 9 s9)) (split_range 10 11 12 (single_range 10 s10) (single_range 11 rfl))) (split_range 12 14 16 (split_range 12 13 14 (single_range 12 s12) (single_range 13 rfl)) (split_range 14 15 16 (single_range 14 s14) (single_range 15 s15))))) (split_range 16 24 32 (split_range 16 20 24 (split_range 16 18 20 (split_range 16 17 18 (single_range 16 s16) (single_range 17 rfl)) (split_range 18 19 20 (single_range 18 s18) (single_range 19 s19))) (split_range 20 22 24 (split_range 20 21 22 (single_range 20 s20) (single_range 21 s21)) (split_range 22 23 24 (single_range 22 s22) (single_range 23 rfl)))) (split_range 24 28 32 (split_range 24 26 28 (split_range 24 25 26 (single_range 24 s24) (single_range 25 rfl)) (split_range 26 27 28 (single_range 26 s26) (single_range 27 rfl))) (split_range 28 30 32 (split_range 28 29 30 (single_range 28 s28) (single_range 29 s29)) (split_range 30 31 32 (single_range 30 s30) (single_range 31 rfl)))))) (split_range 32 48 64 (split_range 32 40 48 (split_range 32 36 40 (split_range 32 34 36 (split_range 32 33 34 (single_range 32 s32) (single_range 33 rfl)) (split_range 34 35 36 (single_range 34 s34) (single_range 35 rfl))) (split_range 36 38 40 (split_range 36 37 38 (single_range 36 s36) (single_range 37 s37)) (split_range 38 39 40 (single_range 38 s38) (single_range 39 rfl)))) (split_range 40 44 48 (split_range 40 42 44 (split_range 40 41 42 (single_range 40 s40) (single_range 41 rfl)) (split_range 42 43 44 (single_range 42 s42) (single_range 43 rfl))) (split_range 44 46 48 (split_range 44 45 46 (single_range 44 s44) (single_range 45 s45)) (split_range 46 47 48 (single_range 46 s46) (single_range 47 rfl))))) (split_range 48 56 64 (split_range 48 52 56 (split_range 48 50 52 (split_range 48 49 50 (single_range 48 s48) (single_range 49 s49)) (split_range 50 51 52 (single_range 50 s50) (single_range 51 rfl))) (split_range 52 54 56 (split_range 52 53 54 (single_range 52 s52) (single_range 53 rfl)) (split_range 54 55 56 (single_range 54 rfl) (single_range 55 rfl)))) (split_range 56 60 64 (split_range 56 58 60 (split_range 56 57 58 (single_range 56 s56) (single_range 57 rfl)) (split_range 58 59 60 (single_range 58 s58) (single_range 59 rfl))) (split_range 60 62 64 (split_range 60 61 62 (single_range 60 s60) (single_range 61 rfl)) (split_range 62 63 64 (single_range 62 s62) (single_range 63 s63)))))))

theorem test : MultiplierTest Q5 265 :=
  obstruction5 (r := 265) (k := 6) (B := 7) primes dmod tree
    rfl (by decide +kernel) (certified (by decide)) (by decide) (by decide)
    hdmod (by decide +kernel) hclosed

end Case265

namespace Case299

private abbrev primes : List ℕ := [3, 2393, 2731, 2796203, 834490119087067, 22263485343435683412693923533443917032613157943146077977190561]

private def dmod (u : ℕ) : Mod5 :=
  if u < 32 then
    if u < 16 then
      if u < 8 then
        if u < 4 then
          if u < 2 then
            if u < 1 then
              (1,1,1,1,1)
            else
              (0,3,3,3,3)
          else
            if u < 3 then
              (2,3,6,1,18)
            else
              (0,4,7,3,16)
        else
          if u < 6 then
            if u < 5 then
              (1,1,3,1,14)
            else
              (0,3,9,3,4)
          else
            if u < 7 then
              (2,3,7,1,5)
            else
              (0,4,10,3,15)
      else
        if u < 12 then
          if u < 10 then
            if u < 9 then
              (2,3,3,7,11)
            else
              (0,4,9,8,14)
          else
            if u < 11 then
              (1,4,7,7,8)
            else
              (0,2,10,8,5)
        else
          if u < 14 then
            if u < 13 then
              (2,3,9,7,2)
            else
              (0,4,5,8,6)
          else
            if u < 15 then
              (1,4,10,7,17)
            else
              (0,2,8,8,13)
    else
      if u < 24 then
        if u < 20 then
          if u < 18 then
            if u < 17 then
              (1,2,3,1,16)
            else
              (0,1,9,3,10)
          else
            if u < 19 then
              (2,1,7,1,3)
            else
              (0,3,10,3,9)
        else
          if u < 22 then
            if u < 21 then
              (1,2,9,1,15)
            else
              (0,1,5,3,7)
          else
            if u < 23 then
              (2,1,10,1,4)
            else
              (0,3,8,3,12)
      else
        if u < 28 then
          if u < 26 then
            if u < 25 then
              (2,1,9,7,5)
            else
              (0,3,5,8,15)
          else
            if u < 27 then
              (1,3,10,7,14)
            else
              (0,4,8,8,4)
        else
          if u < 30 then
            if u < 29 then
              (2,1,5,7,13)
            else
              (0,3,4,8,1)
          else
            if u < 31 then
              (1,3,8,7,6)
            else
              (0,4,2,8,18)
  else
    if u < 48 then
      if u < 40 then
        if u < 36 then
          if u < 34 then
            if u < 33 then
              (2,1,9,1,3)
            else
              (0,3,5,3,9)
          else
            if u < 35 then
              (1,3,10,1,16)
            else
              (0,4,8,3,10)
        else
          if u < 38 then
            if u < 37 then
              (2,1,5,1,4)
            else
              (0,3,4,3,12)
          else
            if u < 39 then
              (1,3,8,1,15)
            else
              (0,4,2,3,7)
      else
        if u < 44 then
          if u < 42 then
            if u < 41 then
              (1,3,5,7,14)
            else
              (0,4,4,8,4)
          else
            if u < 43 then
              (2,4,8,7,5)
            else
              (0,2,2,8,15)
        else
          if u < 46 then
            if u < 45 then
              (1,3,4,7,6)
            else
              (0,4,1,8,18)
          else
            if u < 47 then
              (2,4,2,7,13)
            else
              (0,2,6,8,1)
    else
      if u < 56 then
        if u < 52 then
          if u < 50 then
            if u < 49 then
              (2,2,5,1,10)
            else
              (0,1,4,3,11)
          else
            if u < 51 then
              (1,1,8,1,9)
            else
              (0,3,2,3,8)
        else
          if u < 54 then
            if u < 53 then
              (2,2,4,1,7)
            else
              (0,1,1,3,2)
          else
            if u < 55 then
              (1,1,2,1,12)
            else
              (0,3,6,3,17)
      else
        if u < 60 then
          if u < 58 then
            if u < 57 then
              (1,1,4,7,15)
            else
              (0,3,1,8,7)
          else
            if u < 59 then
              (2,3,2,7,4)
            else
              (0,4,6,8,12)
        else
          if u < 62 then
            if u < 61 then
              (1,1,1,7,1)
            else
              (0,3,3,8,3)
          else
            if u < 63 then
              (2,3,6,7,18)
            else
              (0,4,7,8,16)

private def t2 : NTree :=
  (.node 24580 (.node 12731 (.node 7318 (.node 4768 (.node 3484 (.node 2774 (.leaf 2530) (.node 3464 (.leaf 2774) (.leaf 3464))) (.node 3820 (.leaf 3484) (.node 4220 (.leaf 3820) (.leaf 4220)))) (.node 5465 (.node 4919 (.leaf 4768) (.node 5278 (.leaf 4919) (.leaf 5278))) (.node 5764 (.node 5749 (.leaf 5465) (.leaf 5749)) (.node 6305 (.leaf 5764) (.leaf 6305))))) (.node 8540 (.node 8450 (.node 7694 (.leaf 7318) (.node 7730 (.leaf 7694) (.leaf 7730))) (.node 8456 (.leaf 8450) (.node 8510 (.leaf 8456) (.leaf 8510)))) (.node 10135 (.node 8968 (.leaf 8540) (.node 9478 (.leaf 8968) (.leaf 9478))) (.node 11578 (.node 10685 (.leaf 10135) (.leaf 10685)) (.node 11984 (.leaf 11578) (.leaf 11984)))))) (.node 17515 (.node 14870 (.node 13390 (.node 12755 (.leaf 12731) (.node 13315 (.leaf 12755) (.leaf 13315))) (.node 13843 (.leaf 13390) (.node 14054 (.leaf 13843) (.leaf 14054)))) (.node 17015 (.node 15005 (.leaf 14870) (.node 16429 (.leaf 15005) (.leaf 16429))) (.node 17060 (.node 17030 (.leaf 17015) (.leaf 17030)) (.node 17096 (.leaf 17060) (.leaf 17096))))) (.node 19295 (.node 18520 (.node 17774 (.leaf 17515) (.node 18010 (.leaf 17774) (.leaf 18010))) (.node 19265 (.node 19175 (.leaf 18520) (.leaf 19175)) (.node 19280 (.leaf 19265) (.leaf 19280)))) (.node 22864 (.node 21764 (.leaf 19295) (.node 22765 (.leaf 21764) (.leaf 22765))) (.node 23480 (.node 23450 (.leaf 22864) (.leaf 23450)) (.node 23570 (.leaf 23480) (.leaf 23570))))))) (.node 36440 (.node 32060 (.node 27875 (.node 26279 (.node 25595 (.leaf 24580) (.node 26173 (.leaf 25595) (.leaf 26173))) (.node 26945 (.leaf 26279) (.node 27860 (.leaf 26945) (.leaf 27860)))) (.node 29930 (.node 28109 (.leaf 27875) (.node 29885 (.leaf 28109) (.leaf 29885))) (.node 31420 (.node 30478 (.leaf 29930) (.leaf 30478)) (.node 31504 (.leaf 31420) (.leaf 31504))))) (.node 34265 (.node 32444 (.node 32075 (.leaf 32060) (.node 32150 (.leaf 32075) (.leaf 32150))) (.node 33073 (.leaf 32444) (.node 34250 (.leaf 33073) (.leaf 34250)))) (.node 34720 (.node 34295 (.leaf 34265) (.node 34301 (.leaf 34295) (.leaf 34301))) (.node 35659 (.node 35203 (.leaf 34720) (.leaf 35203)) (.node 36365 (.leaf 35659) (.leaf 36365)))))) (.node 38465 (.node 37435 (.node 36940 (.node 36775 (.leaf 36440) (.node 36838 (.leaf 36775) (.leaf 36838))) (.node 37105 (.leaf 36940) (.node 37270 (.leaf 37105) (.leaf 37270)))) (.node 37765 (.node 37655 (.leaf 37435) (.node 37694 (.leaf 37655) (.leaf 37694))) (.node 38095 (.node 37930 (.leaf 37765) (.leaf 37930)) (.node 38260 (.leaf 38095) (.leaf 38260))))) (.node 39460 (.node 38590 (.node 38540 (.leaf 38465) (.node 38585 (.leaf 38540) (.leaf 38585))) (.node 38606 (.node 38600 (.leaf 38590) (.leaf 38600)) (.node 39013 (.leaf 38606) (.leaf 39013)))) (.node 40660 (.node 39535 (.leaf 39460) (.node 40610 (.leaf 39535) (.leaf 40610))) (.node 40730 (.node 40685 (.leaf 40660) (.leaf 40685)) (.node 40745 (.leaf 40730) (.leaf 40745))))))))

private def t3 : NTree :=
  (.node 28649 (.node 15959 (.node 9956 (.node 3815 (.node 3755 (.leaf 3329) (.leaf 3755)) (.node 6824 (.leaf 3815) (.node 7811 (.leaf 6824) (.leaf 7811)))) (.node 13589 (.node 12239 (.leaf 9956) (.node 12500 (.leaf 12239) (.leaf 12500))) (.node 14219 (.leaf 13589) (.node 14324 (.leaf 14219) (.leaf 14324))))) (.node 22796 (.node 18689 (.node 16790 (.leaf 15959) (.node 18596 (.leaf 16790) (.leaf 18596))) (.node 18965 (.leaf 18689) (.node 22184 (.leaf 18965) (.leaf 22184)))) (.node 27089 (.node 23075 (.leaf 22796) (.node 25265 (.leaf 23075) (.leaf 25265))) (.node 27245 (.leaf 27089) (.node 27539 (.leaf 27245) (.leaf 27539)))))) (.node 38309 (.node 33596 (.node 29585 (.node 29489 (.leaf 28649) (.node 29525 (.leaf 29489) (.leaf 29525))) (.node 31421 (.leaf 29585) (.node 31469 (.leaf 31421) (.leaf 31469)))) (.node 36080 (.node 34064 (.leaf 33596) (.node 36029 (.leaf 34064) (.leaf 36029))) (.node 37946 (.leaf 36080) (.node 37985 (.leaf 37946) (.leaf 37985))))) (.node 39929 (.node 39269 (.node 38939 (.leaf 38309) (.node 39104 (.leaf 38939) (.leaf 39104))) (.node 39434 (.leaf 39269) (.node 39599 (.leaf 39434) (.leaf 39599)))) (.node 40259 (.node 40094 (.leaf 39929) (.node 40160 (.leaf 40094) (.leaf 40160))) (.node 40424 (.leaf 40259) (.node 40589 (.leaf 40424) (.leaf 40589)))))))

private def t4 : NTree :=
  (.node 23531 (.node 13505 (.node 8474 (.node 4589 (.node 4199 (.node 4154 (.leaf 2849) (.node 4160 (.leaf 4154) (.leaf 4160))) (.node 4244 (.leaf 4199) (.node 4289 (.leaf 4244) (.leaf 4289)))) (.node 6311 (.node 4715 (.leaf 4589) (.node 6299 (.leaf 4715) (.leaf 6299))) (.node 6314 (.leaf 6311) (.node 8444 (.leaf 6314) (.leaf 8444))))) (.node 10280 (.node 8579 (.node 8489 (.leaf 8474) (.node 8525 (.leaf 8489) (.leaf 8525))) (.node 9446 (.leaf 8579) (.node 10250 (.leaf 9446) (.leaf 10250)))) (.node 10706 (.node 10625 (.leaf 10280) (.node 10700 (.leaf 10625) (.leaf 10700))) (.node 11324 (.node 10955 (.leaf 10706) (.leaf 10955)) (.node 12764 (.leaf 11324) (.leaf 12764)))))) (.node 17144 (.node 15014 (.node 14879 (.node 13795 (.leaf 13505) (.node 14714 (.leaf 13795) (.leaf 14714))) (.node 14924 (.leaf 14879) (.node 14969 (.leaf 14924) (.leaf 14969)))) (.node 16460 (.node 15400 (.leaf 15014) (.node 15869 (.leaf 15400) (.leaf 15869))) (.node 17024 (.node 17021 (.leaf 16460) (.leaf 17021)) (.node 17114 (.leaf 17024) (.leaf 17114))))) (.node 19211 (.node 17879 (.node 17150 (.leaf 17144) (.node 17159 (.leaf 17150) (.leaf 17159))) (.node 19070 (.leaf 17879) (.node 19169 (.leaf 19070) (.leaf 19169)))) (.node 22010 (.node 19259 (.leaf 19211) (.node 19289 (.leaf 19259) (.leaf 19289))) (.node 23450 (.node 22885 (.leaf 22010) (.leaf 22885)) (.node 23525 (.leaf 23450) (.leaf 23525))))))) (.node 30523 (.node 27779 (.node 25640 (.node 24020 (.node 23534 (.leaf 23531) (.node 23579 (.leaf 23534) (.leaf 23579))) (.node 24794 (.leaf 24020) (.node 25595 (.leaf 24794) (.leaf 25595)))) (.node 27050 (.node 26275 (.leaf 25640) (.node 26294 (.leaf 26275) (.leaf 26294))) (.node 27650 (.leaf 27050) (.node 27776 (.leaf 27650) (.leaf 27776))))) (.node 29234 (.node 27884 (.node 27824 (.leaf 27779) (.node 27839 (.leaf 27824) (.leaf 27839))) (.node 28655 (.leaf 27884) (.node 29171 (.leaf 28655) (.leaf 29171)))) (.node 29939 (.node 29594 (.leaf 29234) (.node 29924 (.leaf 29594) (.leaf 29924))) (.node 30014 (.node 29975 (.leaf 29939) (.leaf 29975)) (.node 30401 (.leaf 30014) (.leaf 30401)))))) (.node 34319 (.node 34049 (.node 32144 (.node 32084 (.leaf 30523) (.node 32135 (.leaf 32084) (.leaf 32135))) (.node 32360 (.leaf 32144) (.node 32369 (.leaf 32360) (.leaf 32369)))) (.node 34214 (.node 34175 (.leaf 34049) (.node 34184 (.leaf 34175) (.leaf 34184))) (.node 34310 (.node 34289 (.leaf 34214) (.leaf 34289)) (.node 34316 (.leaf 34310) (.leaf 34316))))) (.node 36449 (.node 36350 (.node 35180 (.leaf 34319) (.node 35570 (.leaf 35180) (.leaf 35570))) (.node 36394 (.leaf 36350) (.node 36419 (.leaf 36394) (.leaf 36419)))) (.node 38515 (.node 38156 (.leaf 36449) (.node 38504 (.leaf 38156) (.leaf 38504))) (.node 38579 (.node 38519 (.leaf 38515) (.leaf 38519)) (.node 39460 (.leaf 38579) (.leaf 39460))))))))

private def t6 : NTree :=
  (.node 32665 (.node 23953 (.node 17020 (.node 14975 (.leaf 10595) (.leaf 14975)) (.node 17090 (.leaf 17020) (.leaf 17090))) (.node 31334 (.node 29915 (.leaf 23953) (.leaf 29915)) (.node 32081 (.leaf 31334) (.leaf 32081)))) (.node 36455 (.node 35600 (.node 34889 (.leaf 32665) (.leaf 34889)) (.node 36410 (.leaf 35600) (.leaf 36410))) (.node 39979 (.node 36749 (.leaf 36455) (.leaf 36749)) (.node 40655 (.leaf 39979) (.leaf 40655)))))

private def t7 : NTree :=
  (.node 25139 (.node 14615 (.leaf 11414) (.leaf 14615)) (.node 29246 (.leaf 25139) (.leaf 29246)))

private def t8 : NTree :=
  (.node 23305 (.node 11645 (.node 7370 (.node 4724 (.node 4114 (.node 4060 (.leaf 4003) (.node 4105 (.leaf 4060) (.leaf 4105))) (.node 4640 (.node 4120 (.leaf 4114) (.leaf 4120)) (.node 4715 (.leaf 4640) (.leaf 4715)))) (.node 5264 (.node 4904 (.leaf 4724) (.node 4925 (.leaf 4904) (.leaf 4925))) (.node 6250 (.node 6130 (.leaf 5264) (.leaf 6130)) (.node 7325 (.leaf 6250) (.leaf 7325))))) (.node 9521 (.node 8293 (.node 7400 (.leaf 7370) (.node 7730 (.leaf 7400) (.leaf 7730))) (.node 8395 (.node 8308 (.leaf 8293) (.leaf 8308)) (.node 9470 (.leaf 8395) (.leaf 9470)))) (.node 10540 (.node 9560 (.node 9539 (.leaf 9521) (.leaf 9539)) (.node 10459 (.leaf 9560) (.leaf 10459))) (.node 11591 (.node 11195 (.leaf 10540) (.leaf 11195)) (.node 11594 (.leaf 11591) (.leaf 11594)))))) (.node 16885 (.node 14189 (.node 12598 (.node 11954 (.leaf 11645) (.node 12580 (.leaf 11954) (.leaf 12580))) (.node 12694 (.node 12679 (.leaf 12598) (.leaf 12679)) (.node 13355 (.leaf 12694) (.leaf 13355)))) (.node 14824 (.node 14713 (.leaf 14189) (.node 14755 (.leaf 14713) (.leaf 14755))) (.node 15875 (.node 14830 (.leaf 14824) (.leaf 14830)) (.node 15950 (.leaf 15875) (.leaf 15950))))) (.node 19120 (.node 17489 (.node 16894 (.leaf 16885) (.node 16948 (.leaf 16894) (.leaf 16948))) (.node 18350 (.node 17774 (.leaf 17489) (.leaf 17774)) (.node 19000 (.leaf 18350) (.leaf 19000)))) (.node 22310 (.node 21674 (.node 21635 (.leaf 19120) (.leaf 21635)) (.node 21854 (.leaf 21674) (.leaf 21854))) (.node 22439 (.node 22346 (.leaf 22310) (.leaf 22346)) (.node 22739 (.leaf 22439) (.leaf 22739))))))) (.node 31990 (.node 27050 (.node 24074 (.node 23410 (.node 23359 (.leaf 23305) (.node 23374 (.leaf 23359) (.leaf 23374))) (.node 23900 (.node 23428 (.leaf 23410) (.leaf 23428)) (.node 23975 (.leaf 23900) (.leaf 23975)))) (.node 25555 (.node 24545 (.leaf 24074) (.node 25504 (.leaf 24545) (.leaf 25504))) (.node 26399 (.node 26135 (.leaf 25555) (.leaf 26135)) (.node 26594 (.leaf 26399) (.leaf 26594))))) (.node 28865 (.node 27679 (.node 27649 (.leaf 27050) (.node 27655 (.leaf 27649) (.leaf 27655))) (.node 28109 (.node 27703 (.leaf 27679) (.leaf 27703)) (.node 28379 (.leaf 28109) (.leaf 28379)))) (.node 30674 (.node 30470 (.node 28871 (.leaf 28865) (.leaf 28871)) (.node 30524 (.leaf 30470) (.leaf 30524))) (.node 30980 (.node 30890 (.leaf 30674) (.leaf 30890)) (.node 31304 (.leaf 30980) (.leaf 31304)))))) (.node 37445 (.node 35495 (.node 32504 (.node 31999 (.leaf 31990) (.node 32005 (.leaf 31999) (.leaf 32005))) (.node 34874 (.node 34559 (.leaf 32504) (.leaf 34559)) (.node 34880 (.leaf 34874) (.leaf 34880)))) (.node 36785 (.node 36265 (.node 35639 (.leaf 35495) (.leaf 35639)) (.node 36659 (.leaf 36265) (.leaf 36659))) (.node 36860 (.node 36845 (.leaf 36785) (.leaf 36845)) (.node 37124 (.leaf 36860) (.leaf 37124))))) (.node 38380 (.node 38314 (.node 37694 (.leaf 37445) (.node 38305 (.leaf 37694) (.leaf 38305))) (.node 38335 (.node 38320 (.leaf 38314) (.leaf 38320)) (.node 38350 (.leaf 38335) (.leaf 38350)))) (.node 39455 (.node 38795 (.node 38440 (.leaf 38380) (.leaf 38440)) (.node 39080 (.leaf 38795) (.leaf 39080))) (.node 40495 (.node 39566 (.leaf 39455) (.leaf 39566)) (.node 40570 (.leaf 40495) (.leaf 40570))))))))

private def t9 : NTree :=
  (.node 27884 (.node 17060 (.node 8465 (.node 6305 (.node 4289 (.leaf 4244) (.leaf 4289)) (.node 6404 (.leaf 6305) (.leaf 6404))) (.node 8579 (.node 8489 (.leaf 8465) (.leaf 8489)) (.node 12809 (.leaf 8579) (.node 15014 (.leaf 12809) (.leaf 15014))))) (.node 19304 (.node 17159 (.node 17120 (.leaf 17060) (.leaf 17120)) (.node 19169 (.leaf 17159) (.leaf 19169))) (.node 23579 (.node 23531 (.leaf 19304) (.leaf 23531)) (.node 23585 (.leaf 23579) (.node 27749 (.leaf 23585) (.leaf 27749)))))) (.node 36464 (.node 32135 (.node 32081 (.node 30029 (.leaf 27884) (.leaf 30029)) (.node 32084 (.leaf 32081) (.leaf 32084))) (.node 34319 (.node 34301 (.leaf 32135) (.leaf 34301)) (.node 36410 (.leaf 34319) (.node 36419 (.leaf 36410) (.leaf 36419))))) (.node 40649 (.node 38609 (.node 38504 (.leaf 36464) (.leaf 38504)) (.node 40619 (.leaf 38609) (.leaf 40619))) (.node 40709 (.node 40664 (.leaf 40649) (.leaf 40664)) (.node 40724 (.leaf 40709) (.node 40739 (.leaf 40724) (.leaf 40739)))))))

private def t10 : NTree :=
  (.node 23984 (.node 11909 (.node 6959 (.node 3988 (.node 3449 (.leaf 2624) (.leaf 3449)) (.node 4646 (.leaf 3988) (.leaf 4646))) (.node 8966 (.node 7394 (.leaf 6959) (.leaf 7394)) (.node 9524 (.leaf 8966) (.node 10964 (.leaf 9524) (.leaf 10964))))) (.node 16873 (.node 14090 (.node 13424 (.leaf 11909) (.leaf 13424)) (.node 14719 (.leaf 14090) (.node 16229 (.leaf 14719) (.leaf 16229)))) (.node 19039 (.node 17564 (.leaf 16873) (.leaf 17564)) (.node 19138 (.leaf 19039) (.node 23398 (.leaf 19138) (.leaf 23398)))))) (.node 34009 (.node 26639 (.node 24770 (.node 24239 (.leaf 23984) (.leaf 24239)) (.node 25549 (.leaf 24770) (.node 25934 (.leaf 25549) (.leaf 25934)))) (.node 28361 (.node 27679 (.leaf 26639) (.leaf 27679)) (.node 29159 (.leaf 28361) (.node 32624 (.leaf 29159) (.leaf 32624))))) (.node 37439 (.node 34721 (.node 34634 (.leaf 34009) (.leaf 34634)) (.node 34796 (.leaf 34721) (.node 37319 (.leaf 34796) (.leaf 37319)))) (.node 37730 (.node 37685 (.leaf 37439) (.leaf 37685)) (.node 38398 (.leaf 37730) (.node 38434 (.leaf 38398) (.leaf 38434)))))))

private def t12 : NTree :=
  (.node 26129 (.node 14734 (.node 13355 (.leaf 12610) (.node 13814 (.leaf 13355) (.leaf 13814))) (.node 15530 (.leaf 14734) (.node 25435 (.leaf 15530) (.leaf 25435)))) (.node 31978 (.node 26621 (.leaf 26129) (.node 29105 (.leaf 26621) (.leaf 29105))) (.node 32525 (.leaf 31978) (.node 33359 (.leaf 32525) (.leaf 33359)))))

private def t13 : NTree :=
  (.node 38540 (.leaf 32039) (.leaf 38540))

private def t14 : NTree :=
  (.node 15509 (.node 7754 (.leaf 2804) (.leaf 7754)) (.node 29758 (.leaf 15509) (.node 33164 (.leaf 29758) (.leaf 33164))))

private def t16 : NTree :=
  (.node 23456 (.node 11000 (.node 6296 (.node 4166 (.node 3065 (.node 2711 (.node 2534 (.leaf 2405) (.node 2620 (.leaf 2534) (.leaf 2620))) (.node 2741 (.leaf 2711) (.node 2861 (.leaf 2741) (.leaf 2861)))) (.node 3896 (.node 3524 (.leaf 3065) (.node 3629 (.leaf 3524) (.leaf 3629))) (.node 3980 (.leaf 3896) (.node 4151 (.leaf 3980) (.leaf 4151))))) (.node 4280 (.node 4226 (.node 4181 (.leaf 4166) (.node 4190 (.leaf 4181) (.leaf 4190))) (.node 4241 (.leaf 4226) (.node 4271 (.leaf 4241) (.leaf 4271)))) (.node 5765 (.node 4286 (.leaf 4280) (.node 5759 (.leaf 4286) (.leaf 5759))) (.node 5969 (.leaf 5765) (.node 6290 (.leaf 5969) (.leaf 6290)))))) (.node 8435 (.node 7214 (.node 6341 (.node 6320 (.leaf 6296) (.node 6335 (.leaf 6320) (.leaf 6335))) (.node 6431 (.leaf 6341) (.node 6971 (.leaf 6431) (.leaf 6971)))) (.node 8141 (.node 7259 (.leaf 7214) (.node 7379 (.leaf 7259) (.leaf 7379))) (.node 8279 (.leaf 8141) (.node 8360 (.leaf 8279) (.leaf 8360))))) (.node 10346 (.node 8561 (.node 8480 (.leaf 8435) (.node 8488 (.leaf 8480) (.leaf 8488))) (.node 8576 (.leaf 8561) (.node 9386 (.leaf 8576) (.leaf 9386)))) (.node 10661 (.node 10625 (.leaf 10346) (.node 10633 (.leaf 10625) (.leaf 10633))) (.node 10721 (.node 10676 (.leaf 10661) (.leaf 10676)) (.node 10940 (.leaf 10721) (.leaf 10940))))))) (.node 17015 (.node 14210 (.node 12800 (.node 11519 (.node 11095 (.leaf 11000) (.node 11104 (.leaf 11095) (.leaf 11104))) (.node 11546 (.leaf 11519) (.node 12104 (.leaf 11546) (.leaf 12104)))) (.node 13094 (.node 12830 (.leaf 12800) (.node 12851 (.leaf 12830) (.leaf 12851))) (.node 13529 (.leaf 13094) (.node 14159 (.leaf 13529) (.leaf 14159))))) (.node 14981 (.node 14945 (.node 14786 (.leaf 14210) (.node 14876 (.leaf 14786) (.leaf 14876))) (.node 14960 (.leaf 14945) (.node 14975 (.leaf 14960) (.leaf 14975)))) (.node 16724 (.node 15011 (.leaf 14981) (.node 16364 (.leaf 15011) (.leaf 16364))) (.node 16736 (.leaf 16724) (.node 16904 (.leaf 16736) (.leaf 16904)))))) (.node 18869 (.node 17420 (.node 17090 (.node 17021 (.leaf 17015) (.node 17051 (.leaf 17021) (.leaf 17051))) (.node 17120 (.leaf 17090) (.node 17141 (.leaf 17120) (.leaf 17141)))) (.node 18005 (.node 17444 (.leaf 17420) (.node 17629 (.leaf 17444) (.leaf 17629))) (.node 18029 (.leaf 18005) (.node 18389 (.leaf 18029) (.leaf 18389))))) (.node 19205 (.node 19175 (.node 19160 (.leaf 18869) (.node 19166 (.leaf 19160) (.leaf 19166))) (.node 19190 (.leaf 19175) (.node 19196 (.leaf 19190) (.leaf 19196)))) (.node 19295 (.node 19243 (.leaf 19205) (.node 19256 (.leaf 19243) (.leaf 19256))) (.node 21850 (.node 21808 (.leaf 19295) (.leaf 21808)) (.node 23174 (.leaf 21850) (.leaf 23174)))))))) (.node 32894 (.node 27866 (.node 25625 (.node 24206 (.node 23585 (.node 23488 (.leaf 23456) (.node 23540 (.leaf 23488) (.leaf 23540))) (.node 23968 (.leaf 23585) (.node 24161 (.leaf 23968) (.leaf 24161)))) (.node 25010 (.node 24374 (.leaf 24206) (.node 24980 (.leaf 24374) (.leaf 24980))) (.node 25460 (.leaf 25010) (.node 25616 (.leaf 25460) (.leaf 25616))))) (.node 27194 (.node 26069 (.node 25700 (.leaf 25625) (.node 25730 (.leaf 25700) (.leaf 25730))) (.node 26384 (.leaf 26069) (.node 26690 (.leaf 26384) (.leaf 26690)))) (.node 27776 (.node 27650 (.leaf 27194) (.node 27740 (.leaf 27650) (.leaf 27740))) (.node 27836 (.leaf 27776) (.node 27860 (.leaf 27836) (.leaf 27860)))))) (.node 29915 (.node 28499 (.node 28309 (.node 27875 (.leaf 27866) (.node 28288 (.leaf 27875) (.leaf 28288))) (.node 28319 (.leaf 28309) (.node 28375 (.leaf 28319) (.leaf 28375)))) (.node 29729 (.node 28601 (.leaf 28499) (.node 29204 (.leaf 28601) (.leaf 29204))) (.node 29885 (.leaf 29729) (.node 29906 (.leaf 29885) (.leaf 29906))))) (.node 31964 (.node 30581 (.node 29936 (.leaf 29915) (.node 29966 (.leaf 29936) (.leaf 29966))) (.node 30626 (.leaf 30581) (.node 31949 (.leaf 30626) (.leaf 31949)))) (.node 32156 (.node 32111 (.leaf 31964) (.node 32126 (.leaf 32111) (.leaf 32126))) (.node 32414 (.node 32173 (.leaf 32156) (.leaf 32173)) (.node 32629 (.leaf 32414) (.leaf 32629))))))) (.node 36944 (.node 35279 (.node 34220 (.node 34196 (.node 33974 (.leaf 32894) (.node 34175 (.leaf 33974) (.leaf 34175))) (.node 34205 (.leaf 34196) (.node 34211 (.leaf 34205) (.leaf 34211)))) (.node 34610 (.node 34256 (.leaf 34220) (.node 34505 (.leaf 34256) (.leaf 34505))) (.node 35054 (.leaf 34610) (.node 35204 (.leaf 35054) (.leaf 35204))))) (.node 36425 (.node 36350 (.node 36206 (.leaf 35279) (.node 36335 (.leaf 36206) (.leaf 36335))) (.node 36365 (.leaf 36350) (.node 36416 (.leaf 36365) (.leaf 36416)))) (.node 36461 (.node 36431 (.leaf 36425) (.node 36446 (.leaf 36431) (.leaf 36446))) (.node 36895 (.node 36824 (.leaf 36461) (.leaf 36824)) (.node 36928 (.leaf 36895) (.leaf 36928)))))) (.node 38591 (.node 38488 (.node 37904 (.node 37034 (.leaf 36944) (.node 37400 (.leaf 37034) (.leaf 37400))) (.node 38336 (.leaf 37904) (.node 38465 (.leaf 38336) (.leaf 38465)))) (.node 38510 (.node 38495 (.leaf 38488) (.node 38501 (.leaf 38495) (.leaf 38501))) (.node 38561 (.leaf 38510) (.node 38585 (.leaf 38561) (.leaf 38585))))) (.node 40655 (.node 38974 (.node 38600 (.leaf 38591) (.node 38606 (.leaf 38600) (.leaf 38606))) (.node 39055 (.leaf 38974) (.node 40625 (.leaf 39055) (.leaf 40625)))) (.node 40700 (.node 40661 (.leaf 40655) (.node 40685 (.leaf 40661) (.leaf 40685))) (.node 40745 (.node 40736 (.leaf 40700) (.leaf 40736)) (.node 40751 (.leaf 40745) (.leaf 40751)))))))))

private def t18 : NTree :=
  (.node 17159 (.node 8519 (.node 4289 (.node 4259 (.node 4244 (.leaf 4154) (.leaf 4244)) (.node 4279 (.leaf 4259) (.leaf 4279))) (.node 8474 (.node 6389 (.leaf 4289) (.leaf 6389)) (.node 8489 (.leaf 8474) (.node 8509 (.leaf 8489) (.leaf 8509))))) (.node 12779 (.node 10624 (.node 8579 (.leaf 8519) (.leaf 8579)) (.node 10694 (.leaf 10624) (.leaf 10694))) (.node 15014 (.node 14909 (.leaf 12779) (.leaf 14909)) (.node 17039 (.leaf 15014) (.node 17144 (.leaf 17039) (.leaf 17144)))))) (.node 27884 (.node 23489 (.node 19199 (.node 19159 (.leaf 17159) (.leaf 19159)) (.node 19304 (.leaf 19199) (.leaf 19304))) (.node 25724 (.node 23539 (.leaf 23489) (.leaf 23539)) (.node 27749 (.leaf 25724) (.node 27824 (.leaf 27749) (.leaf 27824))))) (.node 34204 (.node 30029 (.node 29894 (.leaf 27884) (.leaf 29894)) (.node 32039 (.leaf 30029) (.node 32059 (.leaf 32039) (.leaf 32059)))) (.node 34319 (.node 34289 (.leaf 34204) (.leaf 34289)) (.node 36374 (.leaf 34319) (.node 38564 (.leaf 36374) (.leaf 38564)))))))

private def t19 : NTree :=
  (.node 16616 (.node 7991 (.node 7145 (.leaf 2915) (.leaf 7145)) (.node 9335 (.leaf 7991) (.node 14411 (.leaf 9335) (.leaf 14411)))) (.node 31556 (.node 26420 (.leaf 16616) (.node 27326 (.leaf 26420) (.leaf 27326))) (.node 32960 (.leaf 31556) (.node 35075 (.leaf 32960) (.leaf 35075)))))

private def t20 : NTree :=
  (.node 28784 (.node 19124 (.node 13319 (.node 7400 (.node 7226 (.leaf 3605) (.leaf 7226)) (.node 10691 (.leaf 7400) (.leaf 10691))) (.node 17045 (.node 16961 (.leaf 13319) (.leaf 16961)) (.node 17786 (.leaf 17045) (.leaf 17786)))) (.node 25715 (.node 23486 (.node 19286 (.leaf 19124) (.leaf 19286)) (.node 23989 (.leaf 23486) (.leaf 23989))) (.node 27791 (.node 26954 (.leaf 25715) (.leaf 26954)) (.node 28190 (.leaf 27791) (.leaf 28190))))) (.node 34265 (.node 31811 (.node 30013 (.node 29930 (.leaf 28784) (.leaf 29930)) (.node 30734 (.leaf 30013) (.leaf 30734))) (.node 32171 (.node 32030 (.leaf 31811) (.leaf 32030)) (.node 32699 (.leaf 32171) (.leaf 32699)))) (.node 36341 (.node 35744 (.node 34271 (.leaf 34265) (.leaf 34271)) (.node 36275 (.leaf 35744) (.leaf 36275))) (.node 38249 (.node 36455 (.leaf 36341) (.leaf 36455)) (.node 38540 (.leaf 38249) (.node 40616 (.leaf 38540) (.leaf 40616)))))))

private def t22 : NTree :=
  (.node 29924 (.node 19259 (.node 14879 (.leaf 12739) (.leaf 14879)) (.node 23534 (.leaf 19259) (.leaf 23534))) (.node 36449 (.node 32144 (.leaf 29924) (.leaf 32144)) (.node 38519 (.leaf 36449) (.leaf 38519))))

private def t23 : NTree :=
  (.node 22250 (.leaf 5906) (.leaf 22250))

private def t24 : NTree :=
  (.node 23428 (.node 10459 (.node 7664 (.node 3074 (.leaf 2759) (.node 4619 (.leaf 3074) (.leaf 4619))) (.node 8389 (.leaf 7664) (.node 9074 (.leaf 8389) (.leaf 9074)))) (.node 18374 (.node 11384 (.leaf 10459) (.node 17519 (.leaf 11384) (.leaf 17519))) (.node 19069 (.leaf 18374) (.node 19123 (.leaf 19069) (.leaf 19123))))) (.node 35219 (.node 26264 (.node 24449 (.leaf 23428) (.node 24914 (.leaf 24449) (.leaf 24914))) (.node 28409 (.leaf 26264) (.node 34033 (.leaf 28409) (.leaf 34033)))) (.node 37349 (.node 36163 (.leaf 35219) (.node 36914 (.leaf 36163) (.leaf 36914))) (.node 40444 (.leaf 37349) (.node 40483 (.leaf 40444) (.leaf 40483))))))

private def t25 : NTree :=
  (.node 25601 (.node 14870 (.node 10706 (.leaf 8465) (.leaf 10706)) (.node 14951 (.leaf 14870) (.node 17111 (.leaf 14951) (.leaf 17111)))) (.node 27881 (.node 25640 (.leaf 25601) (.node 27845 (.leaf 25640) (.leaf 27845))) (.node 29921 (.leaf 27881) (.node 34310 (.leaf 29921) (.leaf 34310)))))

private def t26 : NTree :=
  (.node 24440 (.node 18035 (.node 12655 (.leaf 8305) (.leaf 12655)) (.node 22430 (.leaf 18035) (.leaf 22430))) (.node 35240 (.node 34090 (.leaf 24440) (.leaf 34090)) (.node 36205 (.leaf 35240) (.node 39500 (.leaf 36205) (.leaf 39500)))))

private def t28 : NTree :=
  (.node 21839 (.leaf 5234) (.node 31214 (.leaf 21839) (.leaf 31214)))

private def t30 : NTree :=
  (.node 31975 (.leaf 13805) (.leaf 31975))

private def t32 : NTree :=
  (.node 17150 (.node 8579 (.node 4930 (.node 4154 (.node 3490 (.node 3325 (.leaf 2635) (.leaf 3325)) (.node 3505 (.leaf 3490) (.node 4144 (.leaf 3505) (.leaf 4144)))) (.node 4514 (.node 4289 (.leaf 4154) (.leaf 4289)) (.node 4619 (.leaf 4514) (.node 4919 (.leaf 4619) (.leaf 4919))))) (.node 7240 (.node 6295 (.node 6010 (.leaf 4930) (.leaf 6010)) (.node 6344 (.leaf 6295) (.node 7090 (.leaf 6344) (.leaf 7090)))) (.node 8474 (.node 8465 (.leaf 7240) (.leaf 8465)) (.node 8479 (.leaf 8474) (.node 8525 (.leaf 8479) (.leaf 8525)))))) (.node 12145 (.node 11125 (.node 9475 (.node 9145 (.leaf 8579) (.leaf 9145)) (.node 9776 (.leaf 9475) (.node 10090 (.leaf 9776) (.leaf 10090)))) (.node 11339 (.node 11315 (.leaf 11125) (.leaf 11315)) (.node 11384 (.leaf 11339) (.node 11984 (.leaf 11384) (.leaf 11984))))) (.node 14984 (.node 14335 (.node 13330 (.leaf 12145) (.leaf 13330)) (.node 14515 (.leaf 14335) (.node 14879 (.leaf 14515) (.leaf 14879)))) (.node 17111 (.node 15014 (.leaf 14984) (.node 17066 (.leaf 15014) (.leaf 17066))) (.node 17114 (.leaf 17111) (.node 17125 (.leaf 17114) (.leaf 17125))))))) (.node 28124 (.node 22930 (.node 19184 (.node 17530 (.node 17159 (.leaf 17150) (.leaf 17159)) (.node 18955 (.leaf 17530) (.node 19180 (.leaf 18955) (.leaf 19180)))) (.node 21764 (.node 21760 (.leaf 19184) (.leaf 21760)) (.node 22675 (.leaf 21764) (.node 22706 (.leaf 22675) (.leaf 22706))))) (.node 24791 (.node 23590 (.node 23549 (.leaf 22930) (.leaf 23549)) (.node 24130 (.leaf 23590) (.node 24185 (.leaf 24130) (.leaf 24185)))) (.node 26951 (.node 24824 (.leaf 24791) (.node 26620 (.leaf 24824) (.leaf 26620))) (.node 27869 (.leaf 26951) (.node 27884 (.leaf 27869) (.leaf 27884)))))) (.node 34316 (.node 32069 (.node 29969 (.node 29924 (.leaf 28124) (.leaf 29924)) (.node 30650 (.leaf 29969) (.node 31000 (.leaf 30650) (.leaf 31000)))) (.node 32149 (.node 32135 (.leaf 32069) (.leaf 32135)) (.node 32690 (.leaf 32149) (.node 34229 (.leaf 32690) (.leaf 34229))))) (.node 37315 (.node 36329 (.node 34319 (.leaf 34316) (.leaf 34319)) (.node 36394 (.leaf 36329) (.node 36401 (.leaf 36394) (.leaf 36401)))) (.node 39475 (.node 38515 (.leaf 37315) (.node 38570 (.leaf 38515) (.leaf 38570))) (.node 39791 (.leaf 39475) (.node 40240 (.leaf 39791) (.leaf 40240))))))))

private def t33 : NTree :=
  (.node 23234 (.node 13364 (.node 7160 (.node 3824 (.node 2999 (.leaf 2825) (.leaf 2999)) (.node 5714 (.leaf 3824) (.node 6794 (.leaf 5714) (.leaf 6794)))) (.node 8309 (.node 7814 (.leaf 7160) (.node 7976 (.leaf 7814) (.leaf 7976))) (.node 10166 (.leaf 8309) (.node 11429 (.leaf 10166) (.leaf 11429))))) (.node 15899 (.node 14489 (.node 14339 (.leaf 13364) (.node 14381 (.leaf 14339) (.leaf 14381))) (.node 15344 (.leaf 14489) (.node 15794 (.leaf 15344) (.leaf 15794)))) (.node 18374 (.node 16646 (.leaf 15899) (.node 16784 (.leaf 16646) (.leaf 16784))) (.node 18749 (.leaf 18374) (.node 19139 (.leaf 18749) (.leaf 19139)))))) (.node 32834 (.node 28409 (.node 27059 (.node 24380 (.leaf 23234) (.node 26549 (.leaf 24380) (.leaf 26549))) (.node 27341 (.leaf 27059) (.node 27464 (.leaf 27341) (.leaf 27464)))) (.node 31544 (.node 28679 (.leaf 28409) (.node 28874 (.leaf 28679) (.leaf 28874))) (.node 31676 (.leaf 31544) (.node 31994 (.leaf 31676) (.leaf 31994))))) (.node 35219 (.node 33734 (.node 32885 (.leaf 32834) (.node 33569 (.leaf 32885) (.leaf 33569))) (.node 34109 (.leaf 33734) (.node 35135 (.leaf 34109) (.leaf 35135)))) (.node 39329 (.node 36914 (.leaf 35219) (.node 38279 (.leaf 36914) (.leaf 38279))) (.node 39959 (.leaf 39329) (.node 40214 (.leaf 39959) (.leaf 40214)))))))

private def t34 : NTree :=
  (.node 27845 (.node 10715 (.node 6290 (.node 4175 (.node 4151 (.node 4145 (.leaf 2578) (.leaf 4145)) (.node 4160 (.leaf 4151) (.leaf 4160))) (.node 4220 (.node 4190 (.leaf 4175) (.leaf 4190)) (.node 4280 (.leaf 4220) (.leaf 4280)))) (.node 8480 (.node 6395 (.node 6335 (.leaf 6290) (.leaf 6335)) (.node 8435 (.leaf 6395) (.leaf 8435))) (.node 10580 (.node 8570 (.leaf 8480) (.leaf 8570)) (.node 10595 (.leaf 10580) (.leaf 10595))))) (.node 17560 (.node 14951 (.node 14870 (.node 12770 (.leaf 10715) (.leaf 12770)) (.node 14945 (.leaf 14870) (.leaf 14945))) (.node 17030 (.node 15005 (.leaf 14951) (.leaf 15005)) (.node 17090 (.leaf 17030) (.leaf 17090)))) (.node 23480 (.node 19295 (.node 19235 (.leaf 17560) (.leaf 19235)) (.node 21943 (.leaf 19295) (.leaf 21943))) (.node 25625 (.node 23525 (.leaf 23480) (.leaf 23525)) (.node 27785 (.leaf 25625) (.leaf 27785)))))) (.node 36341 (.node 32045 (.node 29900 (.node 28255 (.node 27875 (.leaf 27845) (.leaf 27875)) (.node 28273 (.leaf 28255) (.leaf 28273))) (.node 29960 (.node 29915 (.leaf 29900) (.leaf 29915)) (.node 30026 (.leaf 29960) (.leaf 30026)))) (.node 32620 (.node 32141 (.node 32075 (.leaf 32045) (.leaf 32075)) (.node 32165 (.leaf 32141) (.leaf 32165))) (.node 34190 (.node 34175 (.leaf 32620) (.leaf 34175)) (.node 36320 (.leaf 34190) (.leaf 36320))))) (.node 38540 (.node 36455 (.node 36410 (.node 36365 (.leaf 36341) (.leaf 36365)) (.node 36440 (.leaf 36410) (.leaf 36440))) (.node 38465 (.node 36868 (.leaf 36455) (.leaf 36868)) (.node 38510 (.leaf 38465) (.leaf 38510)))) (.node 38995 (.node 38600 (.node 38585 (.leaf 38540) (.leaf 38585)) (.node 38968 (.leaf 38600) (.leaf 38968))) (.node 40655 (.node 40610 (.leaf 38995) (.leaf 40610)) (.node 40715 (.leaf 40655) (.leaf 40715)))))))

private def t36 : NTree :=
  (.node 19235 (.node 7825 (.node 4720 (.leaf 3371) (.leaf 4720)) (.node 13424 (.leaf 7825) (.node 18145 (.leaf 13424) (.leaf 18145)))) (.node 25934 (.node 21970 (.leaf 19235) (.leaf 21970)) (.node 29159 (.leaf 25934) (.node 38486 (.leaf 29159) (.leaf 38486)))))

private def t37 : NTree :=
  (.node 27179 (.node 16859 (.leaf 13604) (.leaf 16859)) (.node 29519 (.leaf 27179) (.node 33884 (.leaf 29519) (.leaf 33884))))

private def t38 : NTree :=
  (.node 32030 (.node 24055 (.node 12830 (.leaf 10670) (.node 19205 (.leaf 12830) (.leaf 19205))) (.node 27776 (.leaf 24055) (.node 27845 (.leaf 27776) (.leaf 27845)))) (.node 34768 (.node 34175 (.leaf 32030) (.node 34310 (.leaf 34175) (.leaf 34310))) (.node 36350 (.leaf 34768) (.node 40685 (.leaf 36350) (.leaf 40685)))))

private def t40 : NTree :=
  (.node 21980 (.node 12685 (.node 8275 (.node 5135 (.node 3020 (.leaf 2495) (.leaf 3020)) (.node 6178 (.leaf 5135) (.node 6800 (.leaf 6178) (.leaf 6800)))) (.node 11105 (.node 8383 (.leaf 8275) (.node 9560 (.leaf 8383) (.leaf 9560))) (.node 11645 (.leaf 11105) (.node 11675 (.leaf 11645) (.leaf 11675))))) (.node 17480 (.node 15545 (.node 13100 (.leaf 12685) (.node 13250 (.leaf 13100) (.leaf 13250))) (.node 16933 (.leaf 15545) (.node 17360 (.leaf 16933) (.leaf 17360)))) (.node 18005 (.node 17585 (.leaf 17480) (.node 17645 (.leaf 17585) (.leaf 17645))) (.node 18116 (.leaf 18005) (.node 19093 (.leaf 18116) (.leaf 19093)))))) (.node 29135 (.node 24245 (.node 22340 (.node 22040 (.leaf 21980) (.leaf 22040)) (.node 22640 (.leaf 22340) (.node 23323 (.leaf 22640) (.leaf 23323)))) (.node 28145 (.node 24536 (.leaf 24245) (.node 24545 (.leaf 24536) (.leaf 24545))) (.node 28355 (.leaf 28145) (.node 28775 (.leaf 28355) (.leaf 28775))))) (.node 35255 (.node 32525 (.node 31220 (.leaf 29135) (.node 32375 (.leaf 31220) (.leaf 32375))) (.node 32765 (.leaf 32525) (.node 34105 (.leaf 32765) (.leaf 34105)))) (.node 39065 (.node 36190 (.leaf 35255) (.node 37451 (.leaf 36190) (.leaf 37451))) (.node 39485 (.leaf 39065) (.node 40525 (.leaf 39485) (.leaf 40525)))))))

private def t42 : NTree :=
  (.node 29743 (.node 18994 (.node 8398 (.leaf 6133) (.leaf 8398)) (.node 23404 (.leaf 18994) (.node 25519 (.leaf 23404) (.leaf 25519)))) (.node 36184 (.node 34123 (.leaf 29743) (.leaf 34123)) (.node 40498 (.leaf 36184) (.node 40549 (.leaf 40498) (.leaf 40549)))))

private def t43 : NTree :=
  (.node 17150 (.node 14885 (.leaf 10625) (.leaf 14885)) (.node 25670 (.leaf 17150) (.node 27740 (.leaf 25670) (.leaf 27740))))

private def t44 : NTree :=
  (.node 16310 (.node 13835 (.leaf 9215) (.node 15866 (.leaf 13835) (.leaf 15866))) (.node 28355 (.node 26045 (.leaf 16310) (.leaf 26045)) (.node 38428 (.leaf 28355) (.leaf 38428))))

private def t46 : NTree :=
  (.node 10498 (.leaf 3994) (.leaf 10498))

private def t47 : NTree :=
  (.leaf 4265)

private def t48 : NTree :=
  (.node 26089 (.node 13309 (.leaf 9064) (.node 24064 (.leaf 13309) (.leaf 24064))) (.node 30454 (.leaf 26089) (.node 32554 (.leaf 30454) (.leaf 32554))))

private def t50 : NTree :=
  (.node 25604 (.node 12809 (.node 8474 (.node 4199 (.node 4184 (.leaf 4154) (.leaf 4184)) (.node 6404 (.leaf 4199) (.leaf 6404))) (.node 8564 (.node 8534 (.leaf 8474) (.leaf 8534)) (.node 10589 (.leaf 8564) (.leaf 10589)))) (.node 17114 (.node 14954 (.node 14879 (.leaf 12809) (.leaf 14879)) (.node 17069 (.leaf 14954) (.leaf 17069))) (.node 19199 (.node 19169 (.leaf 17114) (.leaf 19169)) (.node 19259 (.leaf 19199) (.node 23579 (.leaf 19259) (.leaf 23579)))))) (.node 36449 (.node 29924 (.node 29894 (.node 27854 (.leaf 25604) (.leaf 27854)) (.node 29909 (.leaf 29894) (.leaf 29909))) (.node 32144 (.node 32084 (.leaf 29924) (.leaf 32084)) (.node 34304 (.leaf 32144) (.node 36419 (.leaf 34304) (.leaf 36419))))) (.node 40649 (.node 38519 (.node 38504 (.leaf 36449) (.leaf 38504)) (.node 40619 (.leaf 38519) (.leaf 40619))) (.node 40709 (.node 40664 (.leaf 40649) (.leaf 40664)) (.node 40724 (.leaf 40709) (.node 40739 (.leaf 40724) (.leaf 40739)))))))

private def t54 : NTree :=
  (.node 27794 (.node 17054 (.node 14999 (.leaf 8444) (.leaf 14999)) (.node 19244 (.leaf 17054) (.leaf 19244))) (.node 34274 (.node 29999 (.leaf 27794) (.leaf 29999)) (.node 38489 (.leaf 34274) (.leaf 38489))))

private def t56 : NTree :=
  (.node 21644 (.node 11999 (.node 6659 (.node 4844 (.leaf 3374) (.node 5219 (.leaf 4844) (.leaf 5219))) (.node 6914 (.node 6674 (.leaf 6659) (.leaf 6674)) (.node 9554 (.leaf 6914) (.leaf 9554)))) (.node 15254 (.node 13304 (.leaf 11999) (.node 13829 (.leaf 13304) (.leaf 13829))) (.node 15629 (.node 15299 (.leaf 15254) (.leaf 15299)) (.node 15659 (.leaf 15629) (.leaf 15659))))) (.node 30344 (.node 26219 (.node 21914 (.leaf 21644) (.node 23999 (.leaf 21914) (.leaf 23999))) (.node 27044 (.node 27029 (.leaf 26219) (.leaf 27029)) (.node 28754 (.leaf 27044) (.leaf 28754)))) (.node 33029 (.node 32744 (.node 31334 (.leaf 30344) (.leaf 31334)) (.node 32819 (.leaf 32744) (.leaf 32819))) (.node 34889 (.node 33404 (.leaf 33029) (.leaf 33404)) (.node 36749 (.leaf 34889) (.leaf 36749))))))

private def t58 : NTree :=
  (.node 25570 (.node 16930 (.leaf 14710) (.leaf 16930)) (.node 27595 (.leaf 25570) (.node 31915 (.leaf 27595) (.leaf 31915))))

private def t59 : NTree :=
  (.node 32129 (.node 23504 (.leaf 6419) (.leaf 23504)) (.node 36359 (.leaf 32129) (.node 38474 (.leaf 36359) (.leaf 38474))))

private def t60 : NTree :=
  (.node 30524 (.node 22439 (.leaf 17489) (.leaf 22439)) (.node 35639 (.leaf 30524) (.node 37124 (.leaf 35639) (.leaf 37124))))

private def t62 : NTree :=
  (.leaf 38425)

private def t63 : NTree :=
  (.leaf 40754)

private def tree (m : ℕ) : NTree :=
  if m < 32 then
    if m < 16 then
      if m < 8 then
        if m < 4 then
          if m < 2 then
            if m < 1 then
              .nil
            else
              .nil
          else
            if m < 3 then
              t2
            else
              t3
        else
          if m < 6 then
            if m < 5 then
              t4
            else
              .nil
          else
            if m < 7 then
              t6
            else
              t7
      else
        if m < 12 then
          if m < 10 then
            if m < 9 then
              t8
            else
              t9
          else
            if m < 11 then
              t10
            else
              .nil
        else
          if m < 14 then
            if m < 13 then
              t12
            else
              t13
          else
            if m < 15 then
              t14
            else
              .nil
    else
      if m < 24 then
        if m < 20 then
          if m < 18 then
            if m < 17 then
              t16
            else
              .nil
          else
            if m < 19 then
              t18
            else
              t19
        else
          if m < 22 then
            if m < 21 then
              t20
            else
              .nil
          else
            if m < 23 then
              t22
            else
              t23
      else
        if m < 28 then
          if m < 26 then
            if m < 25 then
              t24
            else
              t25
          else
            if m < 27 then
              t26
            else
              .nil
        else
          if m < 30 then
            if m < 29 then
              t28
            else
              .nil
          else
            if m < 31 then
              t30
            else
              .nil
  else
    if m < 48 then
      if m < 40 then
        if m < 36 then
          if m < 34 then
            if m < 33 then
              t32
            else
              t33
          else
            if m < 35 then
              t34
            else
              .nil
        else
          if m < 38 then
            if m < 37 then
              t36
            else
              t37
          else
            if m < 39 then
              t38
            else
              .nil
      else
        if m < 44 then
          if m < 42 then
            if m < 41 then
              t40
            else
              .nil
          else
            if m < 43 then
              t42
            else
              t43
        else
          if m < 46 then
            if m < 45 then
              t44
            else
              .nil
          else
            if m < 47 then
              t46
            else
              t47
    else
      if m < 56 then
        if m < 52 then
          if m < 50 then
            if m < 49 then
              t48
            else
              .nil
          else
            if m < 51 then
              t50
            else
              .nil
        else
          if m < 54 then
            if m < 53 then
              .nil
            else
              .nil
          else
            if m < 55 then
              t54
            else
              .nil
      else
        if m < 60 then
          if m < 58 then
            if m < 57 then
              t56
            else
              .nil
          else
            if m < 59 then
              t58
            else
              t59
        else
          if m < 62 then
            if m < 61 then
              t60
            else
              .nil
          else
            if m < 63 then
              t62
            else
              t63

private theorem hdmod : ∀ u : Fin 64, dmod u.val = maskMod5 primes u.val := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s2 : (tree 2).all (closedRow5 6 dmod tree 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s3 : (tree 3).all (closedRow5 6 dmod tree 3) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : (tree 4).all (closedRow5 6 dmod tree 4) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : (tree 6).all (closedRow5 6 dmod tree 6) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s7 : (tree 7).all (closedRow5 6 dmod tree 7) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : (tree 8).all (closedRow5 6 dmod tree 8) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s9 : (tree 9).all (closedRow5 6 dmod tree 9) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : (tree 10).all (closedRow5 6 dmod tree 10) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : (tree 12).all (closedRow5 6 dmod tree 12) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s13 : (tree 13).all (closedRow5 6 dmod tree 13) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : (tree 14).all (closedRow5 6 dmod tree 14) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : (tree 16).all (closedRow5 6 dmod tree 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : (tree 18).all (closedRow5 6 dmod tree 18) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s19 : (tree 19).all (closedRow5 6 dmod tree 19) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : (tree 20).all (closedRow5 6 dmod tree 20) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : (tree 22).all (closedRow5 6 dmod tree 22) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s23 : (tree 23).all (closedRow5 6 dmod tree 23) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : (tree 24).all (closedRow5 6 dmod tree 24) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s25 : (tree 25).all (closedRow5 6 dmod tree 25) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : (tree 26).all (closedRow5 6 dmod tree 26) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : (tree 28).all (closedRow5 6 dmod tree 28) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : (tree 30).all (closedRow5 6 dmod tree 30) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : (tree 32).all (closedRow5 6 dmod tree 32) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s33 : (tree 33).all (closedRow5 6 dmod tree 33) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s34 : (tree 34).all (closedRow5 6 dmod tree 34) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : (tree 36).all (closedRow5 6 dmod tree 36) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s37 : (tree 37).all (closedRow5 6 dmod tree 37) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : (tree 38).all (closedRow5 6 dmod tree 38) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : (tree 40).all (closedRow5 6 dmod tree 40) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : (tree 42).all (closedRow5 6 dmod tree 42) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s43 : (tree 43).all (closedRow5 6 dmod tree 43) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : (tree 44).all (closedRow5 6 dmod tree 44) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s46 : (tree 46).all (closedRow5 6 dmod tree 46) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s47 : (tree 47).all (closedRow5 6 dmod tree 47) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : (tree 48).all (closedRow5 6 dmod tree 48) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : (tree 50).all (closedRow5 6 dmod tree 50) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s54 : (tree 54).all (closedRow5 6 dmod tree 54) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : (tree 56).all (closedRow5 6 dmod tree 56) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : (tree 58).all (closedRow5 6 dmod tree 58) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s59 : (tree 59).all (closedRow5 6 dmod tree 59) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : (tree 60).all (closedRow5 6 dmod tree 60) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s62 : (tree 62).all (closedRow5 6 dmod tree 62) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : (tree 63).all (closedRow5 6 dmod tree 63) = true := by decide +kernel

private theorem hclosed : ∀ m, 1 ≤ m → m < 64 → (tree m).all (closedRow5 6 dmod tree m) = true :=
  (split_range 1 32 64 (split_range 1 16 32 (split_range 1 8 16 (split_range 1 4 8 (split_range 1 2 4 (single_range 1 rfl) (split_range 2 3 4 (single_range 2 s2) (single_range 3 s3))) (split_range 4 6 8 (split_range 4 5 6 (single_range 4 s4) (single_range 5 rfl)) (split_range 6 7 8 (single_range 6 s6) (single_range 7 s7)))) (split_range 8 12 16 (split_range 8 10 12 (split_range 8 9 10 (single_range 8 s8) (single_range 9 s9)) (split_range 10 11 12 (single_range 10 s10) (single_range 11 rfl))) (split_range 12 14 16 (split_range 12 13 14 (single_range 12 s12) (single_range 13 s13)) (split_range 14 15 16 (single_range 14 s14) (single_range 15 rfl))))) (split_range 16 24 32 (split_range 16 20 24 (split_range 16 18 20 (split_range 16 17 18 (single_range 16 s16) (single_range 17 rfl)) (split_range 18 19 20 (single_range 18 s18) (single_range 19 s19))) (split_range 20 22 24 (split_range 20 21 22 (single_range 20 s20) (single_range 21 rfl)) (split_range 22 23 24 (single_range 22 s22) (single_range 23 s23)))) (split_range 24 28 32 (split_range 24 26 28 (split_range 24 25 26 (single_range 24 s24) (single_range 25 s25)) (split_range 26 27 28 (single_range 26 s26) (single_range 27 rfl))) (split_range 28 30 32 (split_range 28 29 30 (single_range 28 s28) (single_range 29 rfl)) (split_range 30 31 32 (single_range 30 s30) (single_range 31 rfl)))))) (split_range 32 48 64 (split_range 32 40 48 (split_range 32 36 40 (split_range 32 34 36 (split_range 32 33 34 (single_range 32 s32) (single_range 33 s33)) (split_range 34 35 36 (single_range 34 s34) (single_range 35 rfl))) (split_range 36 38 40 (split_range 36 37 38 (single_range 36 s36) (single_range 37 s37)) (split_range 38 39 40 (single_range 38 s38) (single_range 39 rfl)))) (split_range 40 44 48 (split_range 40 42 44 (split_range 40 41 42 (single_range 40 s40) (single_range 41 rfl)) (split_range 42 43 44 (single_range 42 s42) (single_range 43 s43))) (split_range 44 46 48 (split_range 44 45 46 (single_range 44 s44) (single_range 45 rfl)) (split_range 46 47 48 (single_range 46 s46) (single_range 47 s47))))) (split_range 48 56 64 (split_range 48 52 56 (split_range 48 50 52 (split_range 48 49 50 (single_range 48 s48) (single_range 49 rfl)) (split_range 50 51 52 (single_range 50 s50) (single_range 51 rfl))) (split_range 52 54 56 (split_range 52 53 54 (single_range 52 rfl) (single_range 53 rfl)) (split_range 54 55 56 (single_range 54 s54) (single_range 55 rfl)))) (split_range 56 60 64 (split_range 56 58 60 (split_range 56 57 58 (single_range 56 s56) (single_range 57 rfl)) (split_range 58 59 60 (single_range 58 s58) (single_range 59 s59))) (split_range 60 62 64 (split_range 60 61 62 (single_range 60 s60) (single_range 61 rfl)) (split_range 62 63 64 (single_range 62 s62) (single_range 63 s63)))))))

theorem test : MultiplierTest Q5 299 :=
  obstruction5 (r := 299) (k := 6) (B := 7) primes dmod tree
    rfl (by decide +kernel) (certified (by decide)) (by decide) (by decide)
    hdmod (by decide +kernel) hclosed

end Case299

theorem join : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1.H1 := by
  intro n hs hcard
  simp only [mem_insert, mem_singleton] at hcard
  rcases hcard with h | h | h | h | h | h | h
  · exact fixed_point_impossible (by decide) Q5_valid Case209.test hs h
  · exact fixed_point_impossible (by decide) Q5_valid Case215.test hs h
  · exact fixed_point_impossible (by decide) Q5_valid Case221.test hs h
  · exact fixed_point_impossible (by decide) Q6_valid Case235.test hs h
  · exact fixed_point_impossible (by decide) Q5_valid Case259.test hs h
  · exact fixed_point_impossible (by decide) Q5_valid Case265.test hs h
  · exact fixed_point_impossible (by decide) Q5_valid Case299.test hs h

end CountsSeven

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1.H1 := by
  exact CountsSeven.join
