import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1
import Mathlib
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-
# Squarefree fixed points with 207 prime factors

For 207 prime factors, `2^207 + 1` factors into eight prime occurrences:
`3, 3, 3, 19, 139, 2796203, 168749965921, 6113142872404227834840443898241613032969`.
Eight tokens meet at most eight of nine disjoint blocks of 17 positions inside the
207-cycle, so one block has every multiplier equal to one. Eighteen consecutive
nonzero values of a unit walk modulo 3, 5, 11, 13 and 19 force that block to start
at minus one in each modulus.

Rather than storing all forward-reachable states for every divisor of `2^207 + 1`,
we split the 128-element divisor poset into an upper set `U` (48 divisors, storing
246 forward-reachable states) and a downward-closed lower set `L` (80 divisors,
storing 311 backward-reachable forbidden states), for 557 states in total. The
kernel verifies forward closure on `U`, backward closure on `L`, and downward
closure of `L`, ruling out any return to minus one with all tokens spent.
-/

namespace Count207

open Finset Function
open OMA.R_OeisA245211_conjecture_R2
  (baseProduct_lt large_prime squarefree_fixed_point_product)
open OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1
  (closed_eq_univ)

section FiniteProducts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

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
    (closed_eq_univ p hp hi f hf hbalance)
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

private theorem squarefree_cycle {n r : ℕ} (hs : Squarefree n)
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

def MultiplierTest (r : ℕ) [NeZero r] : Prop :=
  ∀ d : Fin r → ℕ, (∏ i, d i) = 2 ^ r + 1 →
    (∀ q ∈ ({3, 5, 11, 13, 19} : Finset ℕ), ∃ x : Fin r → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i + 1) + 1 = (d i : ZMod q) * x i)) → False

private theorem fixed_point_impossible {n r : ℕ} [NeZero r] (hr : 6 ≤ r)
    (test : MultiplierTest r) (hs : Squarefree n) (hcard : n.primeFactors.card = r) :
    OeisA245211.a n ≠ n := by
  intro ha
  obtain ⟨p, d, hp, hrec, hd⟩ := squarefree_cycle hs ha hcard (by omega)
  apply test d hd
  intro q hq
  have casesQ : q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 13 ∨ q = 19 := by
    simpa only [mem_insert, mem_singleton] using hq
  have primeQ : q.Prime := by
    rcases casesQ with rfl | rfl | rfl | rfl | rfl <;> decide
  have boundQ : q < 2 ^ (r - 1) := by
    calc
      q < 2 ^ 5 := by rcases casesQ with rfl | rfl | rfl | rfl | rfl <;> decide
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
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
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨2796203, 5, [2, 23, 89, 683]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨1709, 3, [2, 2, 7, 61]⟩,
  ⟨587897, 3, [2, 2, 2, 43, 1709]⟩,
  ⟨15285323, 2, [2, 13, 587897]⟩,
  ⟨168749965921, 17, [2, 2, 2, 2, 2, 3, 5, 23, 15285323]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨509, 2, [2, 2, 127]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨20857, 10, [2, 2, 2, 3, 11, 79]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨293, 2, [2, 2, 73]⟩,
  ⟨599479, 6, [2, 3, 11, 31, 293]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨619, 2, [2, 3, 103]⟩,
  ⟨1933, 5, [2, 2, 3, 7, 23]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨1951, 3, [2, 3, 5, 5, 13]⟩,
  ⟨2834022601, 17, [2, 2, 2, 3, 3, 3, 5, 5, 269, 1951]⟩,
  ⟨20345907364240363, 2, [2, 3, 619, 1933, 2834022601]⟩,
  ⟨6113142872404227834840443898241613032969, 11, [2, 2, 2, 3, 3, 7, 23, 67, 89, 509, 683, 20857, 599479, 20345907364240363]⟩
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem certificates_valid : checkAll certificates [] = true := by decide +kernel

theorem certified {factors : List ℕ}
    (h : factors.all (fun p => (certificates.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound certificates [] (by simp) certificates_valid
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)

private def tokenMultiplier {ι : Type*} [DecidableEq ι] (L : List ℕ)
    (pos : Fin L.length → ι) (i : ι) : ℕ :=
  ∏ j : Fin L.length, if pos j = i then L[j] else 1

private theorem allocate_prime_tokens {ι : Type*} [Fintype ι] [DecidableEq ι]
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

namespace Case207

private abbrev primes : List ℕ :=
  [3, 3, 3, 19, 139, 2796203, 168749965921, 6113142872404227834840443898241613032969]
private abbrev total : ℕ := 2 ^ 207 + 1
private abbrev State := ZMod 3 × ZMod 5 × ZMod 11 × ZMod 13 × ZMod 19
private abbrev base : State := (2, 4, 10, 12, 18)

private def live (s : State) : Bool :=
  s.1 != 0 && s.2.1 != 0 && s.2.2.1 != 0 && s.2.2.2.1 != 0 && s.2.2.2.2 != 0

private def advance (d : ℕ) (s : State) : State :=
  ((d * s.1 - 1) * 2, (d * s.2.1 - 1) * 3, (d * s.2.2.1 - 1) * 6,
   (d * s.2.2.2.1 - 1) * 7, (d * s.2.2.2.2 - 1) * 10)

private def modPow3 (e q : ℕ) : ℕ :=
  match e with
  | 0 => 1 % q
  | 1 => 3 % q
  | 2 => 9 % q
  | _ => 27 % q

private def divMod (d q r0 r1 r2 r3 r4 : ℕ) : ℕ :=
  let m := d % 32
  let v := modPow3 (d / 32) q
  let v := if m &&& 1 != 0 then (v * r0) % q else v
  let v := if m &&& 2 != 0 then (v * r1) % q else v
  let v := if m &&& 4 != 0 then (v * r2) % q else v
  let v := if m &&& 8 != 0 then (v * r3) % q else v
  let v := if m &&& 16 != 0 then (v * r4) % q else v
  v

private def advanceIdx (d : ℕ) (s : State) : State :=
  ((divMod d 3 1 1 2 1 1 * s.1 - 1) * 2,
   (divMod d 5 4 4 3 1 4 * s.2.1 - 1) * 3,
   (divMod d 11 8 7 3 9 10 * s.2.2.1 - 1) * 6,
   (divMod d 13 6 9 7 4 12 * s.2.2.2.1 - 1) * 7,
   (divMod d 19 0 6 11 14 13 * s.2.2.2.2 - 1) * 10)

private def validSplit (r d : ℕ) : Bool :=
  decide (d ≤ r) && decide (d / 32 ≤ r / 32) && ((d % 32) &&& (r % 32) == d % 32)

private def isUpper : ℕ → Bool
  | 13 | 15 | 23 | 25 | 27 | 29 | 30 | 31 | 45 | 46 | 47 | 53 | 54 | 55 | 57 | 59 | 60 | 61 | 62 | 63 | 76 | 77 | 78 | 79 | 85 | 86 | 87 | 89 | 91 | 92 | 93 | 94 | 95 | 101 | 103 | 108 | 109 | 110 | 111 | 117 | 118 | 119 | 121 | 123 | 124 | 125 | 126 | 127 => true
  | _ => false

private def table : ℕ → List State
  | 0 => [(2,4,10,12,18)]
  | 2 => [(2,1,3,10,3), (2,2,4,4,15), (2,3,7,8,7)]
  | 4 => [(1,3,7,11,12)]
  | 6 => [(1,1,6,3,11), (1,2,1,7,2), (1,4,5,8,10)]
  | 8 => [(2,4,2,7,9), (2,4,6,3,4)]
  | 9 => [(2,1,2,9,1), (2,1,2,9,2), (2,1,2,9,3), (2,1,2,9,4), (2,1,2,9,5), (2,1,2,9,6), (2,1,2,9,7), (2,1,2,9,8), (2,1,2,9,9), (2,1,2,9,10), (2,1,2,9,11), (2,1,2,9,12), (2,1,2,9,13), (2,1,2,9,14), (2,1,2,9,15), (2,1,2,9,16), (2,1,2,9,17), (2,1,2,9,18), (2,3,5,6,2), (2,3,5,6,3), (2,3,5,6,4), (2,3,5,6,5), (2,3,5,6,6), (2,3,5,6,7), (2,3,5,6,8), (2,3,5,6,9), (2,3,5,6,10), (2,3,5,6,11), (2,3,5,6,12), (2,3,5,6,13), (2,3,5,6,14), (2,3,5,6,15), (2,3,5,6,16), (2,3,5,6,17), (2,3,5,6,18)]
  | 10 => [(2,1,4,9,7), (2,1,5,8,11), (2,2,5,5,2), (2,2,9,1,16), (2,3,2,2,10), (2,3,9,6,15)]
  | 11 => [(2,2,7,5,1), (2,2,7,5,2), (2,2,7,5,3), (2,2,7,5,4), (2,2,7,5,5), (2,2,7,5,6), (2,2,7,5,7), (2,2,7,5,8), (2,2,7,5,9), (2,2,7,5,10), (2,2,7,5,11), (2,2,7,5,12), (2,2,7,5,13), (2,2,7,5,14), (2,2,7,5,15), (2,2,7,5,17), (2,2,7,5,18), (2,4,5,1,1), (2,4,5,1,2), (2,4,5,1,3), (2,4,5,1,4), (2,4,5,1,5), (2,4,5,1,6), (2,4,5,1,7), (2,4,5,1,8), (2,4,5,1,9), (2,4,5,1,10), (2,4,5,1,11), (2,4,5,1,12), (2,4,5,1,13), (2,4,5,1,14), (2,4,5,1,15), (2,4,5,1,16), (2,4,5,1,17), (2,4,5,1,18)]
  | 12 => [(1,3,2,6,9), (1,3,8,1,6)]
  | 13 => [(1,1,2,10,4), (1,1,3,8,10), (1,1,6,4,1), (1,1,7,8,3), (1,3,1,8,18), (1,3,2,9,10), (1,3,6,11,8)]
  | 14 => [(1,1,3,12,10), (1,1,8,4,13), (1,2,5,5,11), (1,2,9,3,1), (1,4,3,2,17), (1,4,9,10,14)]
  | 15 => [(1,1,1,1,6), (1,1,2,8,12), (1,1,3,2,6), (1,4,4,4,14)]
  | 16 => [(2,1,1,1,16), (2,2,7,7,10), (2,3,3,3,14)]
  | 18 => [(2,2,2,9,15), (2,2,3,4,17), (2,2,4,5,2), (2,2,4,6,15), (2,3,1,8,8), (2,3,7,9,7), (2,4,8,3,9)]
  | 19 => [(2,1,9,12,1), (2,1,9,12,2), (2,1,9,12,3), (2,1,9,12,4), (2,1,9,12,5), (2,1,9,12,6), (2,1,9,12,7), (2,1,9,12,8), (2,1,9,12,9), (2,1,9,12,10), (2,1,9,12,11), (2,1,9,12,12), (2,1,9,12,13), (2,1,9,12,14), (2,1,9,12,15), (2,1,9,12,16), (2,1,9,12,17), (2,1,9,12,18), (2,2,6,12,2), (2,2,6,12,4), (2,2,6,12,5), (2,2,6,12,6), (2,2,6,12,7), (2,2,6,12,8), (2,2,6,12,9), (2,2,6,12,10), (2,2,6,12,11), (2,2,6,12,12), (2,2,6,12,13), (2,2,6,12,14), (2,2,6,12,15), (2,2,6,12,16), (2,2,6,12,17), (2,2,6,12,18), (2,3,8,12,2), (2,3,8,12,3), (2,3,8,12,4), (2,3,8,12,5), (2,3,8,12,6), (2,3,8,12,7), (2,3,8,12,8), (2,3,8,12,9), (2,3,8,12,10), (2,3,8,12,11), (2,3,8,12,12), (2,3,8,12,13), (2,3,8,12,14), (2,3,8,12,15), (2,3,8,12,16), (2,3,8,12,17), (2,3,8,12,18)]
  | 20 => [(1,1,1,6,3), (1,2,4,2,17), (1,4,6,1,13)]
  | 22 => [(1,1,4,3,18), (1,1,6,5,11), (1,3,10,6,6), (1,4,1,8,5), (1,4,5,10,14), (1,4,5,12,10), (1,4,8,5,10)]
  | 23 => [(1,1,2,3,4), (1,1,3,10,11), (1,1,4,5,16), (1,1,6,2,1), (1,1,7,7,3), (1,1,9,8,17), (1,1,10,4,10), (1,3,1,1,18), (1,3,1,9,16), (1,3,2,8,6), (1,3,2,8,17), (1,3,3,3,11), (1,3,4,10,10), (1,3,6,5,17), (1,3,6,7,14), (1,3,10,9,3), (1,3,10,11,2)]
  | 24 => [(2,1,5,10,12), (2,1,9,6,8), (2,2,2,5,17), (2,2,9,9,3), (2,3,4,4,1)]
  | 25 => [(1,1,1,11,8), (1,1,2,11,3), (1,1,3,11,18), (1,1,4,11,4), (1,1,6,11,1), (1,1,8,11,7), (1,1,9,11,6), (1,1,10,11,16), (1,3,1,3,15), (1,3,1,10,5), (1,3,2,8,15), (1,3,4,9,12), (1,3,6,5,13), (1,3,10,7,7), (1,4,1,11,7), (1,4,2,10,14), (1,4,2,11,12), (1,4,3,11,4), (1,4,4,11,18), (1,4,6,11,8), (1,4,7,11,16), (1,4,9,11,14), (1,4,10,11,10), (2,1,6,10,18), (2,3,1,7,3), (2,4,1,10,5), (2,4,4,1,14)]
  | 26 => [(2,2,2,3,2), (2,2,2,4,13), (2,2,2,7,7), (2,2,4,1,8), (2,2,5,12,2), (2,2,9,8,16), (2,2,9,11,11), (2,2,10,12,16), (2,3,2,12,10), (2,3,5,2,6), (2,3,6,1,10), (2,3,6,8,6), (2,4,2,11,10), (2,4,4,9,5), (2,4,5,10,2), (2,4,6,5,14), (2,4,7,4,2), (2,4,9,6,11)]
  | 27 => [(1,1,2,3,16), (1,1,6,10,10), (1,4,1,3,15), (1,4,3,9,3), (1,4,4,3,12), (1,4,6,3,18), (1,4,6,8,15), (1,4,8,3,17), (1,4,9,3,4), (1,4,10,3,11), (2,1,6,9,8), (2,4,6,7,13), (2,4,8,3,6), (2,4,9,1,12)]
  | 28 => [(1,1,5,8,7), (1,2,3,12,18), (1,2,9,7,8), (1,4,3,5,2), (1,4,8,10,5)]
  | 29 => [(1,1,4,1,6), (1,1,8,3,12), (1,3,1,3,1), (1,3,4,8,4)]
  | 30 => [(1,1,7,7,9), (1,1,10,4,9), (1,3,7,3,9), (1,3,8,7,13), (1,4,1,12,2)]
  | 31 => [(1,1,8,12,5), (1,3,8,4,18)]
  | 36 => [(1,4,5,12,2), (2,4,5,12,2)]
  | 38 => [(1,1,7,10,13), (1,1,8,11,14), (2,1,7,10,13), (2,1,8,11,14), (2,2,2,8,2), (2,2,9,4,17), (2,3,4,8,8), (2,3,6,10,10)]
  | 44 => [(1,4,2,1,17), (1,4,3,3,11), (2,4,2,1,17), (2,4,3,3,11), (2,4,4,2,9), (2,4,5,3,16), (2,4,7,7,4)]
  | 45 => [(1,4,4,7,3)]
  | 46 => [(1,3,6,2,9), (1,3,10,4,4), (1,4,1,4,8), (1,4,3,9,13), (1,4,7,11,9), (1,4,9,7,14)]
  | 47 => [(1,1,1,1,17), (1,4,4,4,17)]
  | 52 => [(1,1,6,1,6), (1,3,8,1,9), (2,1,6,1,6), (2,2,5,7,8), (2,3,2,3,13), (2,3,8,1,9)]
  | 53 => [(1,1,1,8,15), (1,1,2,10,7), (1,1,3,3,12), (1,1,4,7,1), (1,1,8,5,2), (1,1,9,4,8), (1,1,10,9,5), (1,4,4,5,13), (1,4,6,9,16), (1,4,7,12,6), (1,4,8,8,7), (1,4,9,10,18), (1,4,10,3,4)]
  | 54 => [(1,1,1,11,13), (1,1,2,1,13), (1,1,3,12,13), (1,1,4,1,8), (1,1,4,7,13), (1,1,6,3,13), (1,4,1,10,9), (1,4,3,8,9), (1,4,4,11,9), (1,4,6,4,9), (1,4,7,1,9), (1,4,10,3,9)]
  | 55 => [(1,4,3,7,7), (1,4,4,11,8), (1,4,8,5,16), (1,4,9,10,18)]
  | 57 => [(1,1,1,12,12), (1,1,2,12,5), (1,1,3,12,3), (1,1,4,12,10), (1,1,6,12,6), (1,1,7,12,11), (1,1,8,12,1), (1,1,9,12,15), (1,1,10,12,17), (1,3,4,2,16), (2,1,4,3,17), (2,3,1,12,5), (2,4,1,7,10), (2,4,3,2,2), (2,4,4,11,11), (2,4,7,5,5), (2,4,9,10,4)]
  | 59 => [(1,1,8,7,7), (1,3,1,11,4), (1,3,2,11,18), (1,3,3,11,2), (1,3,4,11,10), (1,3,7,11,14), (1,3,8,11,6), (1,3,10,11,3), (2,1,9,11,11), (2,3,8,10,4)]
  | 60 => [(1,3,3,11,14), (1,4,2,1,8), (1,4,2,4,13), (1,4,2,8,14), (1,4,2,12,10)]
  | 61 => [(1,4,1,11,1)]
  | 62 => [(1,4,2,5,9)]
  | 63 => [(1,4,2,3,6)]
  | 68 => [(1,3,9,4,7), (2,2,8,9,15), (2,3,9,4,7)]
  | 70 => [(1,1,2,12,16), (1,1,5,7,9), (1,2,6,12,17), (1,2,10,8,11), (2,1,2,12,16), (2,1,5,7,9), (2,2,6,12,17), (2,2,8,3,6), (2,2,10,8,11), (2,3,5,12,14), (2,3,9,1,12)]
  | 76 => [(1,1,1,2,5), (1,1,1,3,11), (1,1,1,5,4), (1,1,1,8,2), (1,1,1,9,9), (1,1,1,11,10), (1,1,3,8,7), (1,1,6,4,14), (1,1,7,10,13), (1,1,8,3,9), (1,1,9,11,16), (1,1,10,5,8)]
  | 77 => [(1,3,4,12,2)]
  | 78 => [(1,3,1,3,12), (1,3,4,8,7), (1,3,6,2,9), (1,3,10,5,16)]
  | 79 => [(1,1,1,1,18)]
  | 84 => [(1,1,8,1,17), (1,1,10,9,3), (1,2,2,9,2), (2,1,8,1,17), (2,1,10,9,3), (2,2,2,7,14), (2,2,2,9,2), (2,2,7,9,15), (2,3,3,4,7), (2,3,6,3,16), (2,3,10,6,7)]
  | 85 => [(1,1,1,10,4), (1,1,2,8,8), (1,1,3,5,1), (1,1,4,4,16), (1,1,6,11,2), (1,1,7,2,10), (1,1,9,7,5), (1,1,10,3,12)]
  | 86 => [(1,1,1,12,9), (1,1,3,5,9), (1,1,6,4,9), (1,1,7,9,9), (1,1,8,11,9), (1,1,9,1,9)]
  | 87 => [(1,3,2,8,11), (1,3,3,12,12), (1,3,4,9,2), (1,3,6,5,5), (1,3,10,7,6)]
  | 89 => [(1,4,1,9,5)]
  | 91 => [(2,4,1,12,3), (2,4,2,12,17), (2,4,3,12,7), (2,4,4,12,12), (2,4,6,12,8), (2,4,7,12,15), (2,4,8,12,13), (2,4,9,12,6)]
  | 92 => [(1,3,9,1,12), (1,3,9,3,9), (1,3,9,4,7), (1,3,9,7,13), (1,3,9,9,15), (1,3,9,10,16)]
  | 94 => [(1,1,4,10,9)]
  | 95 => [(1,3,9,11,17)]
  | 100 => [(1,1,3,10,15), (1,4,10,3,5), (2,1,3,10,15), (2,2,4,4,6), (2,3,7,8,12), (2,4,10,2,4), (2,4,10,3,5), (2,4,10,5,9), (2,4,10,7,11)]
  | 101 => [(2,4,1,3,13), (2,4,1,10,14), (2,4,2,1,8), (2,4,2,2,6), (2,4,3,3,1), (2,4,3,7,8), (2,4,3,8,10), (2,4,4,5,16), (2,4,4,9,5), (2,4,6,1,11), (2,4,6,7,12), (2,4,7,2,17), (2,4,7,4,2), (2,4,7,7,3), (2,4,8,3,7), (2,4,8,3,15), (2,4,9,1,3), (2,4,9,1,7), (2,4,9,11,14)]
  | 102 => [(1,1,3,9,4), (1,1,9,4,11), (1,2,8,4,18), (1,2,9,11,3), (1,4,2,4,12), (1,4,7,7,10), (2,1,3,2,11), (2,1,3,6,7), (2,1,3,8,5), (2,1,3,9,4), (2,1,9,4,11), (2,2,1,11,2), (2,2,4,9,4), (2,2,4,11,9), (2,2,6,6,9), (2,2,8,4,18), (2,2,9,11,3), (2,2,10,12,3), (2,3,7,4,11), (2,3,7,5,4), (2,3,7,6,9), (2,3,8,9,4), (2,3,10,12,1), (2,4,2,4,12), (2,4,2,8,9), (2,4,4,2,2), (2,4,5,9,6), (2,4,6,10,4), (2,4,7,7,10), (2,4,8,11,11), (2,4,9,5,5)]
  | 109 => [(2,4,1,8,13), (2,4,3,4,8)]
  | 110 => [(2,4,1,11,2), (2,4,3,10,5), (2,4,4,4,4), (2,4,7,8,11), (2,4,9,9,9)]
  | 116 => [(1,1,1,10,15), (1,1,2,1,18), (1,1,7,2,15), (1,2,7,3,1), (1,2,10,9,12), (1,4,8,3,7), (2,1,1,6,14), (2,1,1,8,8), (2,1,1,10,15), (2,1,1,11,12), (2,1,2,1,18), (2,1,7,2,15), (2,2,4,5,17), (2,2,4,6,18), (2,2,7,3,1), (2,2,7,4,6), (2,2,7,8,13), (2,2,7,9,16), (2,2,9,11,6), (2,2,10,9,12), (2,3,3,4,17), (2,3,3,8,12), (2,3,3,10,6), (2,3,4,5,12), (2,3,5,3,18), (2,3,7,9,18), (2,4,2,2,12), (2,4,5,5,6), (2,4,6,7,15), (2,4,8,3,7)]
  | 119 => [(2,4,1,7,13), (2,4,3,2,8), (2,4,4,11,16), (2,4,6,4,2), (2,4,7,5,17), (2,4,8,8,10), (2,4,9,10,14)]
  | 124 => [(2,4,10,1,2), (2,4,10,2,4), (2,4,10,3,5), (2,4,10,5,9), (2,4,10,7,11)]
  | 127 => [(2,4,10,12,18)]
  | _ => []

private def preCoord (q : ℕ) [NeZero q] (dm : ℕ) (inv2 : ZMod q) (nx : ZMod q) : List (ZMod q) :=
  ((List.range (q - 1)).map (fun i => ((i + 1 : ℕ) : ZMod q))).filter
    (fun x => ((dm : ZMod q) * x - 1) * inv2 == nx)

private theorem mem_preCoord {q : ℕ} [NeZero q] (hq : 1 ≤ q) (dm : ℕ) (inv2 : ZMod q)
    (x nx : ZMod q) (hx : x ≠ 0) (h : ((dm : ZMod q) * x - 1) * inv2 = nx) :
    x ∈ preCoord q dm inv2 nx := by
  simp only [preCoord, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq]
  refine ⟨⟨x.val - 1, ?_, ?_⟩, h⟩
  · have hpos : 0 < x.val := by
      rcases Nat.eq_zero_or_pos x.val with h0 | hpos
      · exfalso
        apply hx
        exact (ZMod.val_eq_zero x).mp h0
      · exact hpos
    have hlt : x.val < q := ZMod.val_lt x
    omega
  · have hpos : 0 < x.val := by
      rcases Nat.eq_zero_or_pos x.val with h0 | hpos
      · exfalso
        apply hx
        exact (ZMod.val_eq_zero x).mp h0
      · exact hpos
    rw [show x.val - 1 + 1 = x.val by omega, ZMod.natCast_zmod_val]

private def preimages (d : ℕ) (ns : State) : List State :=
  let l3  := preCoord 3  (divMod d 3  1 1 2 1 1) 2 ns.1
  let l5  := preCoord 5  (divMod d 5  4 4 3 1 4) 3 ns.2.1
  let l11 := preCoord 11 (divMod d 11 8 7 3 9 10) 6 ns.2.2.1
  let l13 := preCoord 13 (divMod d 13 6 9 7 4 12) 7 ns.2.2.2.1
  let l19 := preCoord 19 (divMod d 19 0 6 11 14 13) 10 ns.2.2.2.2
  l3.flatMap fun a =>
  l5.flatMap fun b =>
  l11.flatMap fun c =>
  l13.flatMap fun e =>
  l19.map fun f => (a, b, c, e, f)

private theorem mem_preimages (d : ℕ) (s ns : State) (hl : live s = true)
    (h : advanceIdx d s = ns) : s ∈ preimages d ns := by
  rcases s with ⟨a, b, c, e, f⟩
  rcases ns with ⟨a', b', c', e', f'⟩
  simp only [live, Bool.and_eq_true, bne_iff_ne, ne_eq] at hl
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, he⟩, hf⟩ := hl
  simp only [advanceIdx, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [preimages, List.mem_flatMap, List.mem_map]
  exact ⟨a, mem_preCoord (by decide) _ _ a a' ha h1,
         b, mem_preCoord (by decide) _ _ b b' hb h2,
         c, mem_preCoord (by decide) _ _ c c' hc h3,
         e, mem_preCoord (by decide) _ _ e e' he h4,
         f, mem_preCoord (by decide) _ _ f f' hf h5, rfl⟩

private def checkLowerClosed : Bool :=
  (List.range 128).all fun r =>
    isUpper r ||
      (List.range (r + 1)).all fun d =>
        !validSplit r d || !isUpper (r - d)

private def checkUpperAt (r : ℕ) : Bool :=
  ((List.range (r + 1)).filter (validSplit r)).all fun d =>
    let nr := r - d
    let nrUp := isUpper nr
    let tbl := table nr
    (table r).all fun s =>
      let ns := advanceIdx d s
      !live ns || (if nrUp then tbl.contains ns else !tbl.contains ns)

private def checkUpper : Bool :=
  (List.range 128).all fun r =>
    !isUpper r || checkUpperAt r

private def checkLowerAt (nr : ℕ) : Bool :=
  if (table nr).isEmpty then true
  else
    ((List.range (128 - nr)).filter fun d => validSplit (nr + d) d && !isUpper (nr + d)).all fun d =>
      let tbl := table (nr + d)
      (table nr).all fun ns =>
        (preimages d ns).all fun s => tbl.contains s

private def checkLower : Bool :=
  (List.range 128).all fun nr =>
    isUpper nr || checkLowerAt nr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem lower_closed_valid : checkLowerClosed = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem upper_valid : checkUpper = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem lower_valid : checkLower = true := by decide +kernel

private def allowed (r : ℕ) (s : State) : Prop :=
  r < 128 ∧ if isUpper r then s ∈ table r else s ∉ table r

private theorem initial : allowed 127 base := by
  refine ⟨by decide, ?_⟩
  decide +kernel

private theorem final_bad : ¬ allowed 0 base := by
  intro ⟨_, h⟩
  have h0 : isUpper 0 = false := by decide
  have hm : base ∈ table 0 := by decide
  rw [h0] at h
  exact h hm

private theorem lower_closed {r d : ℕ} (hr : r < 128) (hu : isUpper r = false)
    (hsplit : validSplit r d = true) : isUpper (r - d) = false := by
  have h1 := List.all_eq_true.mp lower_closed_valid r (List.mem_range.mpr hr)
  simp only [hu, Bool.false_or] at h1
  have hdle : d ≤ r := by
    simp only [validSplit, Bool.and_eq_true, decide_eq_true_eq] at hsplit
    exact hsplit.1.1
  have h2 := List.all_eq_true.mp h1 d (List.mem_range.mpr (by omega))
  simp only [hsplit, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h2
  exact h2

private theorem next_mem {r d : ℕ} {s : State} (h : allowed r s)
    (hl_s : live s = true) (hsplit : validSplit r d = true)
    (hl_ns : live (advanceIdx d s) = true) :
    allowed (r - d) (advanceIdx d s) := by
  obtain ⟨hr, hs⟩ := h
  have hdle : d ≤ r := by
    simp only [validSplit, Bool.and_eq_true, decide_eq_true_eq] at hsplit
    exact hsplit.1.1
  refine ⟨by omega, ?_⟩
  cases hu : isUpper r
  · rw [hu] at hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    have hnr : isUpper (r - d) = false := lower_closed hr hu hsplit
    rw [hnr]
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro hns
    have h1 := List.all_eq_true.mp lower_valid (r - d) (List.mem_range.mpr (by omega))
    simp only [hnr, Bool.false_or, checkLowerAt] at h1
    have hne : (table (r - d)).isEmpty = false := by
      cases ht : table (r - d) with
      | nil => simp [ht] at hns
      | cons _ _ => rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h1
    have hmemd : d ∈ (List.range (128 - (r - d))).filter
        (fun d' => validSplit (r - d + d') d' && !isUpper (r - d + d')) := by
      rw [List.mem_filter, List.mem_range]
      refine ⟨by omega, ?_⟩
      rw [show r - d + d = r by omega, hsplit, hu]
      rfl
    have h2 := List.all_eq_true.mp h1 d hmemd
    have h3 := List.all_eq_true.mp h2 (advanceIdx d s) hns
    have h4 := List.all_eq_true.mp h3 s (mem_preimages d s (advanceIdx d s) hl_s rfl)
    rw [show r - d + d = r by omega, List.contains_iff_mem] at h4
    exact hs h4
  · rw [hu] at hs
    simp only [↓reduceIte] at hs
    have h1 := List.all_eq_true.mp upper_valid r (List.mem_range.mpr hr)
    simp only [hu, Bool.not_true, Bool.false_or, checkUpperAt] at h1
    have hmemd : d ∈ (List.range (r + 1)).filter (validSplit r) := by
      rw [List.mem_filter, List.mem_range]
      exact ⟨by omega, hsplit⟩
    have h2 := List.all_eq_true.mp h1 d hmemd
    have h3 := List.all_eq_true.mp h2 s hs
    simp only [hl_ns, Bool.not_true, Bool.false_or] at h3
    cases hnr : isUpper (r - d)
    · simp only [hnr, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h3 ⊢
      intro hmem
      have hc : (table (r - d)).contains (advanceIdx d s) = true :=
        List.contains_iff_mem.mpr hmem
      rw [hc] at h3
      exact Bool.noConfusion h3
    · simp only [hnr, ↓reduceIte] at h3 ⊢
      exact List.contains_iff_mem.mp h3

private def tokenIdx (S : Finset (Fin 8)) : ℕ :=
  ∑ j ∈ S, if j.val < 3 then 32 else 2 ^ (j.val - 3)

private def boolIdx (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : ℕ :=
  (if b0 then 32 else 0) + (if b1 then 32 else 0) + (if b2 then 32 else 0) +
  (if b3 then 1 else 0) + (if b4 then 2 else 0) + (if b5 then 4 else 0) +
  (if b6 then 8 else 0) + (if b7 then 16 else 0)

private theorem tokenIdx_eq_boolIdx (S : Finset (Fin 8)) :
    tokenIdx S = boolIdx (decide ((0 : Fin 8) ∈ S)) (decide ((1 : Fin 8) ∈ S))
      (decide ((2 : Fin 8) ∈ S)) (decide ((3 : Fin 8) ∈ S))
      (decide ((4 : Fin 8) ∈ S)) (decide ((5 : Fin 8) ∈ S))
      (decide ((6 : Fin 8) ∈ S)) (decide ((7 : Fin 8) ∈ S)) := by
  unfold tokenIdx boolIdx
  have h1 : (∑ j ∈ S, if j.val < 3 then 32 else 2 ^ (j.val - 3)) =
      ∑ j : Fin 8, if j ∈ S then (if j.val < 3 then 32 else 2 ^ (j.val - 3)) else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  rw [h1, Fin.sum_univ_eight]
  simp only [decide_eq_true_eq]
  rw [show (if (0 : Fin 8).val < 3 then 32 else 2 ^ ((0 : Fin 8).val - 3)) = 32 by decide,
      show (if (1 : Fin 8).val < 3 then 32 else 2 ^ ((1 : Fin 8).val - 3)) = 32 by decide,
      show (if (2 : Fin 8).val < 3 then 32 else 2 ^ ((2 : Fin 8).val - 3)) = 32 by decide,
      show (if (3 : Fin 8).val < 3 then 32 else 2 ^ ((3 : Fin 8).val - 3)) = 1 by decide,
      show (if (4 : Fin 8).val < 3 then 32 else 2 ^ ((4 : Fin 8).val - 3)) = 2 by decide,
      show (if (5 : Fin 8).val < 3 then 32 else 2 ^ ((5 : Fin 8).val - 3)) = 4 by decide,
      show (if (6 : Fin 8).val < 3 then 32 else 2 ^ ((6 : Fin 8).val - 3)) = 8 by decide,
      show (if (7 : Fin 8).val < 3 then 32 else 2 ^ ((7 : Fin 8).val - 3)) = 16 by decide]

private theorem tokenIdx_univ : tokenIdx Finset.univ = 127 := by
  rw [tokenIdx_eq_boolIdx]; decide

private theorem tokenIdx_empty : tokenIdx ∅ = 0 := by
  simp [tokenIdx]

private theorem tokenIdx_union_disjoint {A B : Finset (Fin 8)} (h : Disjoint A B) :
    tokenIdx (A ∪ B) = tokenIdx A + tokenIdx B := by
  unfold tokenIdx
  exact Finset.sum_union h

private theorem split_bool_lemma :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      (a0 && b0) = false → (a1 && b1) = false → (a2 && b2) = false → (a3 && b3) = false →
      (a4 && b4) = false → (a5 && b5) = false → (a6 && b6) = false → (a7 && b7) = false →
      validSplit (boolIdx a0 a1 a2 a3 a4 a5 a6 a7 + boolIdx b0 b1 b2 b3 b4 b5 b6 b7)
        (boolIdx a0 a1 a2 a3 a4 a5 a6 a7) = true := by
  have hmask : ∀ c3 c4 c5 c6 c7 : Fin 3,
      let mA := (if c3 = 1 then 1 else 0) + (if c4 = 1 then 2 else 0) +
        (if c5 = 1 then 4 else 0) + (if c6 = 1 then 8 else 0) + (if c7 = 1 then 16 else 0)
      let mB := (if c3 = 2 then 1 else 0) + (if c4 = 2 then 2 else 0) +
        (if c5 = 2 then 4 else 0) + (if c6 = 2 then 8 else 0) + (if c7 = 2 then 16 else 0)
      mA < 32 ∧ mB < 32 ∧ mA + mB < 32 ∧ ((mA &&& (mA + mB)) == mA) = true := by
    decide
  intro a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 _ _ _ h3 h4 h5 h6 h7
  let enc (a b : Bool) : Fin 3 := if a then 1 else if b then 2 else 0
  have henc (a b : Bool) (w : ℕ) (h : (a && b) = false) :
      (if enc a b = 1 then w else 0) = (if a then w else 0) ∧
      (if enc a b = 2 then w else 0) = (if b then w else 0) := by
    cases a <;> cases b <;> simp_all [enc]
  have ⟨hmA, hmB, hmAB, hand⟩ := hmask (enc a3 b3) (enc a4 b4) (enc a5 b5) (enc a6 b6) (enc a7 b7)
  have h3' := henc a3 b3 1 h3
  have h4' := henc a4 b4 2 h4
  have h5' := henc a5 b5 4 h5
  have h6' := henc a6 b6 8 h6
  have h7' := henc a7 b7 16 h7
  set mA := (if a3 then 1 else 0) + (if a4 then 2 else 0) +
    (if a5 then 4 else 0) + (if a6 then 8 else 0) + (if a7 then 16 else 0)
  set mB := (if b3 then 1 else 0) + (if b4 then 2 else 0) +
    (if b5 then 4 else 0) + (if b6 then 8 else 0) + (if b7 then 16 else 0)
  have eqA : mA = (if enc a3 b3 = 1 then 1 else 0) + (if enc a4 b4 = 1 then 2 else 0) +
      (if enc a5 b5 = 1 then 4 else 0) + (if enc a6 b6 = 1 then 8 else 0) +
      (if enc a7 b7 = 1 then 16 else 0) := by
    dsimp [mA]; rw [h3'.1, h4'.1, h5'.1, h6'.1, h7'.1]
  have eqB : mB = (if enc a3 b3 = 2 then 1 else 0) + (if enc a4 b4 = 2 then 2 else 0) +
      (if enc a5 b5 = 2 then 4 else 0) + (if enc a6 b6 = 2 then 8 else 0) +
      (if enc a7 b7 = 2 then 16 else 0) := by
    dsimp [mB]; rw [h3'.2, h4'.2, h5'.2, h6'.2, h7'.2]
  rw [← eqA] at hmA hmAB hand
  rw [← eqB] at hmB hmAB hand
  set eA := (if a0 then 1 else 0) + (if a1 then 1 else 0) + (if a2 then 1 else 0)
  set eB := (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0)
  have hbiA : boolIdx a0 a1 a2 a3 a4 a5 a6 a7 = eA * 32 + mA := by
    cases a0 <;> cases a1 <;> cases a2 <;> simp [boolIdx, eA, mA] <;> omega
  have hbiB : boolIdx b0 b1 b2 b3 b4 b5 b6 b7 = eB * 32 + mB := by
    cases b0 <;> cases b1 <;> cases b2 <;> simp [boolIdx, eB, mB] <;> omega
  rw [hbiA, hbiB]
  have hsum : eA * 32 + mA + (eB * 32 + mB) = (eA + eB) * 32 + (mA + mB) := by ring
  rw [hsum]
  simp only [validSplit, Bool.and_eq_true, decide_eq_true_eq]
  have hdivA : (eA * 32 + mA) / 32 = eA := by omega
  have hmodA : (eA * 32 + mA) % 32 = mA := by omega
  have hdivS : ((eA + eB) * 32 + (mA + mB)) / 32 = eA + eB := by omega
  have hmodS : ((eA + eB) * 32 + (mA + mB)) % 32 = mA + mB := by omega
  rw [hdivA, hmodA, hdivS, hmodS]
  exact ⟨⟨by omega, by omega⟩, hand⟩

private theorem validSplit_disjoint {A B : Finset (Fin 8)} (h : Disjoint A B) :
    validSplit (tokenIdx (A ∪ B)) (tokenIdx A) = true := by
  rw [tokenIdx_union_disjoint h, tokenIdx_eq_boolIdx A, tokenIdx_eq_boolIdx B]
  have hnot (j : Fin 8) : (decide (j ∈ A) && decide (j ∈ B)) = false := by
    by_cases hA : j ∈ A
    · have hB : j ∉ B := Finset.disjoint_left.mp h hA
      simp [hA, hB]
    · simp [hA]
  exact split_bool_lemma _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (hnot 0) (hnot 1) (hnot 2) (hnot 3) (hnot 4) (hnot 5) (hnot 6) (hnot 7)

private theorem prime_res_3 :
    ((primes[0] : ℕ) : ZMod 3) = 0 ∧ ((primes[1] : ℕ) : ZMod 3) = 0 ∧
    ((primes[2] : ℕ) : ZMod 3) = 0 ∧ ((primes[3] : ℕ) : ZMod 3) = 1 ∧
    ((primes[4] : ℕ) : ZMod 3) = 1 ∧ ((primes[5] : ℕ) : ZMod 3) = 2 ∧
    ((primes[6] : ℕ) : ZMod 3) = 1 ∧ ((primes[7] : ℕ) : ZMod 3) = 1 := by decide +kernel

private theorem prime_res_5 :
    ((primes[0] : ℕ) : ZMod 5) = 3 ∧ ((primes[1] : ℕ) : ZMod 5) = 3 ∧
    ((primes[2] : ℕ) : ZMod 5) = 3 ∧ ((primes[3] : ℕ) : ZMod 5) = 4 ∧
    ((primes[4] : ℕ) : ZMod 5) = 4 ∧ ((primes[5] : ℕ) : ZMod 5) = 3 ∧
    ((primes[6] : ℕ) : ZMod 5) = 1 ∧ ((primes[7] : ℕ) : ZMod 5) = 4 := by decide +kernel

private theorem prime_res_11 :
    ((primes[0] : ℕ) : ZMod 11) = 3 ∧ ((primes[1] : ℕ) : ZMod 11) = 3 ∧
    ((primes[2] : ℕ) : ZMod 11) = 3 ∧ ((primes[3] : ℕ) : ZMod 11) = 8 ∧
    ((primes[4] : ℕ) : ZMod 11) = 7 ∧ ((primes[5] : ℕ) : ZMod 11) = 3 ∧
    ((primes[6] : ℕ) : ZMod 11) = 9 ∧ ((primes[7] : ℕ) : ZMod 11) = 10 := by decide +kernel

private theorem prime_res_13 :
    ((primes[0] : ℕ) : ZMod 13) = 3 ∧ ((primes[1] : ℕ) : ZMod 13) = 3 ∧
    ((primes[2] : ℕ) : ZMod 13) = 3 ∧ ((primes[3] : ℕ) : ZMod 13) = 6 ∧
    ((primes[4] : ℕ) : ZMod 13) = 9 ∧ ((primes[5] : ℕ) : ZMod 13) = 7 ∧
    ((primes[6] : ℕ) : ZMod 13) = 4 ∧ ((primes[7] : ℕ) : ZMod 13) = 12 := by decide +kernel

private theorem prime_res_19 :
    ((primes[0] : ℕ) : ZMod 19) = 3 ∧ ((primes[1] : ℕ) : ZMod 19) = 3 ∧
    ((primes[2] : ℕ) : ZMod 19) = 3 ∧ ((primes[3] : ℕ) : ZMod 19) = 0 ∧
    ((primes[4] : ℕ) : ZMod 19) = 6 ∧ ((primes[5] : ℕ) : ZMod 19) = 11 ∧
    ((primes[6] : ℕ) : ZMod 19) = 14 ∧ ((primes[7] : ℕ) : ZMod 19) = 13 := by decide +kernel

private theorem boolProd_eq_divMod (q r0 r1 r2 r3 r4 : ℕ)
    (h : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      ((if b0 then (3 : ZMod q) else 1) * (if b1 then (3 : ZMod q) else 1) *
       (if b2 then (3 : ZMod q) else 1) * (if b3 then (r0 : ZMod q) else 1) *
       (if b4 then (r1 : ZMod q) else 1) * (if b5 then (r2 : ZMod q) else 1) *
       (if b6 then (r3 : ZMod q) else 1) * (if b7 then (r4 : ZMod q) else 1)) =
      ((divMod (boolIdx b0 b1 b2 b3 b4 b5 b6 b7) q r0 r1 r2 r3 r4 : ℕ) : ZMod q))
    (h0 : ((primes[0] : ℕ) : ZMod q) = (3 : ZMod q))
    (h1 : ((primes[1] : ℕ) : ZMod q) = (3 : ZMod q))
    (h2 : ((primes[2] : ℕ) : ZMod q) = (3 : ZMod q))
    (h3 : ((primes[3] : ℕ) : ZMod q) = (r0 : ZMod q))
    (h4 : ((primes[4] : ℕ) : ZMod q) = (r1 : ZMod q))
    (h5 : ((primes[5] : ℕ) : ZMod q) = (r2 : ZMod q))
    (h6 : ((primes[6] : ℕ) : ZMod q) = (r3 : ZMod q))
    (h7 : ((primes[7] : ℕ) : ZMod q) = (r4 : ZMod q))
    (S : Finset (Fin 8)) :
    ((∏ j : Fin 8, if j ∈ S then primes[j] else 1 : ℕ) : ZMod q) =
      ((divMod (tokenIdx S) q r0 r1 r2 r3 r4 : ℕ) : ZMod q) := by
  rw [tokenIdx_eq_boolIdx, Fin.prod_univ_eight]
  push_cast
  change (if (0 : Fin 8) ∈ S then ((primes[0] : ℕ) : ZMod q) else 1) *
    (if (1 : Fin 8) ∈ S then ((primes[1] : ℕ) : ZMod q) else 1) *
    (if (2 : Fin 8) ∈ S then ((primes[2] : ℕ) : ZMod q) else 1) *
    (if (3 : Fin 8) ∈ S then ((primes[3] : ℕ) : ZMod q) else 1) *
    (if (4 : Fin 8) ∈ S then ((primes[4] : ℕ) : ZMod q) else 1) *
    (if (5 : Fin 8) ∈ S then ((primes[5] : ℕ) : ZMod q) else 1) *
    (if (6 : Fin 8) ∈ S then ((primes[6] : ℕ) : ZMod q) else 1) *
    (if (7 : Fin 8) ∈ S then ((primes[7] : ℕ) : ZMod q) else 1) = _
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simpa only [decide_eq_true_eq] using
    h (decide ((0 : Fin 8) ∈ S)) (decide ((1 : Fin 8) ∈ S)) (decide ((2 : Fin 8) ∈ S))
      (decide ((3 : Fin 8) ∈ S)) (decide ((4 : Fin 8) ∈ S)) (decide ((5 : Fin 8) ∈ S))
      (decide ((6 : Fin 8) ∈ S)) (decide ((7 : Fin 8) ∈ S))

private theorem advance_eq_advanceIdx (S : Finset (Fin 8)) (s : State) :
    advance (∏ j : Fin 8, if j ∈ S then primes[j] else 1) s = advanceIdx (tokenIdx S) s := by
  have d3 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      ((if b0 then (3 : ZMod 3) else 1) * (if b1 then (3 : ZMod 3) else 1) *
       (if b2 then (3 : ZMod 3) else 1) * (if b3 then (1 : ZMod 3) else 1) *
       (if b4 then (1 : ZMod 3) else 1) * (if b5 then (2 : ZMod 3) else 1) *
       (if b6 then (1 : ZMod 3) else 1) * (if b7 then (1 : ZMod 3) else 1)) =
      ((divMod (boolIdx b0 b1 b2 b3 b4 b5 b6 b7) 3 1 1 2 1 1 : ℕ) : ZMod 3) := by decide
  have d5 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      ((if b0 then (3 : ZMod 5) else 1) * (if b1 then (3 : ZMod 5) else 1) *
       (if b2 then (3 : ZMod 5) else 1) * (if b3 then (4 : ZMod 5) else 1) *
       (if b4 then (4 : ZMod 5) else 1) * (if b5 then (3 : ZMod 5) else 1) *
       (if b6 then (1 : ZMod 5) else 1) * (if b7 then (4 : ZMod 5) else 1)) =
      ((divMod (boolIdx b0 b1 b2 b3 b4 b5 b6 b7) 5 4 4 3 1 4 : ℕ) : ZMod 5) := by decide
  have d11 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      ((if b0 then (3 : ZMod 11) else 1) * (if b1 then (3 : ZMod 11) else 1) *
       (if b2 then (3 : ZMod 11) else 1) * (if b3 then (8 : ZMod 11) else 1) *
       (if b4 then (7 : ZMod 11) else 1) * (if b5 then (3 : ZMod 11) else 1) *
       (if b6 then (9 : ZMod 11) else 1) * (if b7 then (10 : ZMod 11) else 1)) =
      ((divMod (boolIdx b0 b1 b2 b3 b4 b5 b6 b7) 11 8 7 3 9 10 : ℕ) : ZMod 11) := by decide
  have d13 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      ((if b0 then (3 : ZMod 13) else 1) * (if b1 then (3 : ZMod 13) else 1) *
       (if b2 then (3 : ZMod 13) else 1) * (if b3 then (6 : ZMod 13) else 1) *
       (if b4 then (9 : ZMod 13) else 1) * (if b5 then (7 : ZMod 13) else 1) *
       (if b6 then (4 : ZMod 13) else 1) * (if b7 then (12 : ZMod 13) else 1)) =
      ((divMod (boolIdx b0 b1 b2 b3 b4 b5 b6 b7) 13 6 9 7 4 12 : ℕ) : ZMod 13) := by decide
  have d19 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      ((if b0 then (3 : ZMod 19) else 1) * (if b1 then (3 : ZMod 19) else 1) *
       (if b2 then (3 : ZMod 19) else 1) * (if b3 then (0 : ZMod 19) else 1) *
       (if b4 then (6 : ZMod 19) else 1) * (if b5 then (11 : ZMod 19) else 1) *
       (if b6 then (14 : ZMod 19) else 1) * (if b7 then (13 : ZMod 19) else 1)) =
      ((divMod (boolIdx b0 b1 b2 b3 b4 b5 b6 b7) 19 0 6 11 14 13 : ℕ) : ZMod 19) := by decide
  have e3 := boolProd_eq_divMod 3 1 1 2 1 1 d3
    (by exact prime_res_3.1) (by exact prime_res_3.2.1) (by exact prime_res_3.2.2.1)
    (by exact prime_res_3.2.2.2.1) (by exact prime_res_3.2.2.2.2.1)
    (by exact prime_res_3.2.2.2.2.2.1) (by exact prime_res_3.2.2.2.2.2.2.1)
    (by exact prime_res_3.2.2.2.2.2.2.2) S
  have e5 := boolProd_eq_divMod 5 4 4 3 1 4 d5
    prime_res_5.1 prime_res_5.2.1 prime_res_5.2.2.1 prime_res_5.2.2.2.1
    prime_res_5.2.2.2.2.1 prime_res_5.2.2.2.2.2.1 prime_res_5.2.2.2.2.2.2.1
    prime_res_5.2.2.2.2.2.2.2 S
  have e11 := boolProd_eq_divMod 11 8 7 3 9 10 d11
    prime_res_11.1 prime_res_11.2.1 prime_res_11.2.2.1 prime_res_11.2.2.2.1
    prime_res_11.2.2.2.2.1 prime_res_11.2.2.2.2.2.1 prime_res_11.2.2.2.2.2.2.1
    prime_res_11.2.2.2.2.2.2.2 S
  have e13 := boolProd_eq_divMod 13 6 9 7 4 12 d13
    prime_res_13.1 prime_res_13.2.1 prime_res_13.2.2.1 prime_res_13.2.2.2.1
    prime_res_13.2.2.2.2.1 prime_res_13.2.2.2.2.2.1 prime_res_13.2.2.2.2.2.2.1
    prime_res_13.2.2.2.2.2.2.2 S
  have e19 := boolProd_eq_divMod 19 0 6 11 14 13 d19
    prime_res_19.1 prime_res_19.2.1 prime_res_19.2.2.1 prime_res_19.2.2.2.1
    prime_res_19.2.2.2.2.1 prime_res_19.2.2.2.2.2.1 prime_res_19.2.2.2.2.2.2.1
    prime_res_19.2.2.2.2.2.2.2 S
  simp only [advance, advanceIdx, Prod.mk.injEq]
  rw [e3, e5, e11, e13, e19]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def unitRun (k : ℕ) (s : State) : Bool :=
  match k with
  | 0 => live s
  | k + 1 => live s && unitRun k (advance 1 s)

private theorem unitRun_sound (f : ℕ → State) (k : ℕ)
    (hl : ∀ i, live (f i) = true) (h : ∀ j < k, f (j + 1) = advance 1 (f j)) :
    unitRun k (f 0) = true := by
  induction k generalizing f with
  | zero => exact hl 0
  | succ k ih =>
    simp only [unitRun, hl, Bool.true_and]
    rw [← h 0 (by omega)]
    exact ih (fun i => f (i + 1)) (fun i => hl _) (fun j hj => h (j + 1) (by omega))

private def run {q : ℕ} (m : ZMod q) : ℕ → ZMod q → Bool
  | 0, x => x != 0
  | k + 1, x => x != 0 && run m k ((x - 1) * m)

private theorem unitRun_split : ∀ (k : ℕ) (s : State), unitRun k s = true →
    run 2 k s.1 = true ∧ run 3 k s.2.1 = true ∧ run 6 k s.2.2.1 = true ∧
      run 7 k s.2.2.2.1 = true ∧ run 10 k s.2.2.2.2 = true
  | 0, s, h => by
      simp only [unitRun, live, Bool.and_eq_true] at h
      simp only [run]
      tauto
  | k + 1, s, h => by
      simp only [unitRun, live, Bool.and_eq_true] at h
      obtain ⟨hl, hr⟩ := h
      have ih := unitRun_split k _ hr
      simp only [advance, Nat.cast_one, one_mul] at ih
      simp only [run, Bool.and_eq_true]
      tauto

private theorem unitRun_base : ∀ s : State, unitRun 17 s = true → s = base := by
  intro s h
  obtain ⟨h3, h5, h11, h13, h19⟩ := unitRun_split 17 s h
  have k3 : ∀ x : ZMod 3, run 2 17 x = true → x = 2 := by decide
  have k5 : ∀ x : ZMod 5, run 3 17 x = true → x = 4 := by decide
  have k11 : ∀ x : ZMod 11, run 6 17 x = true → x = 10 := by decide
  have k13 : ∀ x : ZMod 13, run 7 17 x = true → x = 12 := by decide
  have k19 : ∀ x : ZMod 19, run 10 17 x = true → x = 18 := by decide
  obtain ⟨a, b, c, e, f⟩ := s
  simp only at h3 h5 h11 h13 h19
  rw [k3 a h3, k5 b h5, k11 c h11, k13 e h13, k19 f h19]

private theorem quietBlock (pos : Fin primes.length → Fin 207) :
    ∃ t : ℕ, t < 9 ∧ ∀ j : Fin primes.length, (pos j).val / 17 ≠ t := by
  let used := Finset.univ.image (fun i : Fin primes.length => (pos i).val / 17)
  have size : used.card ≤ 8 := (Finset.card_image_le.trans (by decide))
  by_contra! h
  have sub : Finset.range 9 ⊆ used := by
    intro t ht
    obtain ⟨j, hj⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have := Finset.card_le_card sub
  simp at this
  omega

theorem obstruction (primes_prime : ∀ p ∈ primes, Nat.Prime p) (d : Fin 207 → ℕ)
    (hprod : (∏ i, d i) = total)
    (xs : ∀ q ∈ ({3, 5, 11, 13, 19} : Finset ℕ), ∃ x : Fin 207 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i + 1) + 1 = (d i : ZMod q) * x i)) : False := by
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes primes_prime d (hprod.trans (by decide +kernel))
  obtain ⟨t, ht, hquiet⟩ := quietBlock pos
  let idx (j : ℕ) : Fin 207 := ⟨(17 * t + j) % 207, Nat.mod_lt _ (by decide)⟩
  have quiet (j : ℕ) (hj : j < 17) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 17 * t + j := by
        change (17 * t + j) % 207 = _
        omega
      rw [v] at hh
      omega
    simp [ne]
  rcases xs 3 (by decide) with ⟨a, ha, ea⟩
  rcases xs 5 (by decide) with ⟨b, hb, eb⟩
  rcases xs 11 (by decide) with ⟨c, hc, ec⟩
  rcases xs 13 (by decide) with ⟨g, hg, eg⟩
  rcases xs 19 (by decide) with ⟨e, he, ee⟩
  let X (i : ℕ) : State := (a (idx i), b (idx i), c (idx i), g (idx i), e (idx i))
  have hl (i : ℕ) : live (X i) = true := by simp [live, X, ha, hb, hc, hg, he]
  have step (i : ℕ) : X (i + 1) = advance (d (idx i)) (X i) := by
    have succ_idx : idx (i + 1) = idx i + 1 := by
      apply Fin.ext
      change (17 * t + (i + 1)) % 207 = ((17 * t + i) % 207 + 1) % 207
      omega
    simp only [X, advance, succ_idx, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← ea]; ring_nf; rw [show (4 : ZMod 3) = 1 by decide, mul_one]
    · rw [← eb]; ring_nf; rw [show (6 : ZMod 5) = 1 by decide, mul_one]
    · rw [← ec]; ring_nf; rw [show (12 : ZMod 11) = 1 by decide, mul_one]
    · rw [← eg]; ring_nf; rw [show (14 : ZMod 13) = 1 by decide, mul_one]
    · rw [← ee]; ring_nf; rw [show (20 : ZMod 19) = 1 by decide, mul_one]
  have seed : X 0 = base := unitRun_base _ (unitRun_sound X 17 hl (by
    intro j hj
    rw [step j, quiet j hj]))
  classical
  let active (k : ℕ) : Finset (Fin 8) :=
    Finset.univ.filter (fun l : Fin 8 => ∃ j ∈ Finset.Ico k 207, pos l = idx j)
  let stepTok (k : ℕ) : Finset (Fin 8) :=
    Finset.univ.filter (fun l : Fin 8 => pos l = idx k)
  have hactive0 : active 0 = Finset.univ := by
    ext l
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    refine ⟨((pos l).val + 207 - (17 * t) % 207) % 207,
      Finset.mem_Ico.mpr ⟨Nat.zero_le _, Nat.mod_lt _ (by decide)⟩, ?_⟩
    apply Fin.ext
    change (pos l).val = (17 * t + ((pos l).val + 207 - 17 * t % 207) % 207) % 207
    have hlt := (pos l).isLt
    omega
  have hactive207 : active 207 = ∅ := by
    ext l
    simp [active]
  have hstep_disj (k : ℕ) (hk : k < 207) : Disjoint (stepTok k) (active (k + 1)) := by
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    simp only [stepTok, Finset.mem_filter, Finset.mem_univ, true_and] at hl1
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hl2
    obtain ⟨j, ⟨hj1, hj2⟩, hlj⟩ := hl2
    have heq : (idx k).val = (idx j).val := congrArg Fin.val (hl1.symm.trans hlj)
    change (17 * t + k) % 207 = (17 * t + j) % 207 at heq
    omega
  have hstep_union (k : ℕ) (hk : k < 207) : stepTok k ∪ active (k + 1) = active k := by
    ext l
    simp only [Finset.mem_union, stepTok, active, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_Ico]
    constructor
    · rintro (h | ⟨j, ⟨hj1, hj2⟩, hj⟩)
      · exact ⟨k, ⟨le_rfl, hk⟩, h⟩
      · exact ⟨j, ⟨by omega, hj2⟩, hj⟩
    · rintro ⟨j, ⟨hj1, hj2⟩, hj⟩
      rcases eq_or_lt_of_le hj1 with rfl | hlt
      · exact Or.inl hj
      · exact Or.inr ⟨j, ⟨by omega, hj2⟩, hj⟩
  have hstep_adv (k : ℕ) : X (k + 1) = advanceIdx (tokenIdx (stepTok k)) (X k) := by
    rw [step k, alloc (idx k)]
    unfold tokenMultiplier
    have heq : (∏ j : Fin primes.length, if pos j = idx k then primes[j] else 1) =
        (∏ j : Fin 8, if j ∈ stepTok k then primes[j] else 1) := by
      apply Finset.prod_congr rfl
      intro j _
      simp [stepTok]
    rw [heq, advance_eq_advanceIdx]
  have trace (k : ℕ) (hk : k ≤ 207) : allowed (tokenIdx (active k)) (X k) := by
    induction k with
    | zero =>
      rw [hactive0, tokenIdx_univ, seed]
      exact initial
    | succ k ih =>
      have hk' : k < 207 := by omega
      have hdisj := hstep_disj k hk'
      have hunion := hstep_union k hk'
      have hsum : tokenIdx (active k) = tokenIdx (stepTok k) + tokenIdx (active (k + 1)) := by
        rw [← hunion, tokenIdx_union_disjoint hdisj]
      have hsplit : validSplit (tokenIdx (active k)) (tokenIdx (stepTok k)) = true := by
        rw [← hunion]
        exact validSplit_disjoint hdisj
      have hnext := next_mem (ih (by omega)) (hl k) hsplit (by rw [← hstep_adv k]; exact hl (k + 1))
      rw [hsum, Nat.add_sub_cancel_left, ← hstep_adv k] at hnext
      exact hnext
  have last := trace 207 le_rfl
  have endx : X 207 = X 0 := by
    simp only [X, idx, Prod.mk.injEq]
    have hidx : (⟨(17 * t + 207) % 207, Nat.mod_lt _ (by decide)⟩ : Fin 207) =
        ⟨(17 * t + 0) % 207, Nat.mod_lt _ (by decide)⟩ := by
      apply Fin.ext
      change (17 * t + 207) % 207 = (17 * t + 0) % 207
      omega
    rw [hidx]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [hactive207, tokenIdx_empty, endx, seed] at last
  exact final_bad last

end Case207

theorem join (h207 : MultiplierTest 207) :
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1.H2 := by
  intro n hs hcard
  exact fixed_point_impossible (by decide) h207 hs hcard

end Count207

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1.H2 := by
  exact Count207.join (Count207.Case207.obstruction (Count207.certified (by decide)))
