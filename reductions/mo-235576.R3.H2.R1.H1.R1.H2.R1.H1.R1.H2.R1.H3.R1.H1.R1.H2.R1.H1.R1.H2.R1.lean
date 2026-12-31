import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly
-- Credit: @mjkang-estrella
-- Credit: @bigdegenenergy (abundancy model and certificate method)
-- Credit: @lee-pedri
-- Credit: @mgv27
-- Source: https://mathoverflow.net/questions/235576/on-even-almost-perfect-numbers-other-than-powers-of-two

/-!
Reduction of the `67 | m` subcase with `67 ^ 3 | m`.

We prove inside `section Helpers` that:
1. the abundancy equation forces the second smallest prime factor of `m` to be at most `199`;
2. the exponent of `67` in `m` cannot be `4, 5, 6, 7, 8` (exact Euler obstructions
   for `geom 67 8`, `geom 67 10`, `geom 67 12`, `geom 67 14`, `geom 67 16`);
3. for `m = T * r ^ f` with `r` the largest prime factor, writing
   `B = 27 T ^ 2`, `N = 26 sigma(T ^ 2)` and `E = B - N`, one has `E > 0`,
   `r = B / E`, and `r ^ 2 | N - r + 1`.

The remaining cases are `padicValNat 67 m = 3` (`H1`) and `9 <= padicValNat 67 m`
(`H2`), both with the second-prime bound and the last-prime identities.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Finset ArithmeticFunction

/-- Subcase `padicValNat 67 m = 3` with the derived second-prime and last-prime data. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 61 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 67) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    (∀ p : ℕ, p.Prime → p ∣ m → 67 ≤ p) → 67 ∣ m → 67 ^ 3 ∣ m →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≠ 67 ∧ p ≤ 199) →
    padicValNat 67 m = 3 →
    ∀ r T f : ℕ, r.Prime → 67 ≤ r → r ∣ m →
      (∀ q : ℕ, q.Prime → q ∣ m → q ≤ r) →
      m = T * r ^ f → ¬ r ∣ T → 1 ≤ f →
      0 < 27 * T ^ 2 - 26 * sigma 1 (T ^ 2) →
      r = 27 * T ^ 2 / (27 * T ^ 2 - 26 * sigma 1 (T ^ 2)) →
      r ^ 2 ∣ 26 * sigma 1 (T ^ 2) - r + 1 → False

/-- Subcase `9 <= padicValNat 67 m` with the derived second-prime and last-prime data. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 61 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 67) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    (∀ p : ℕ, p.Prime → p ∣ m → 67 ≤ p) → 67 ∣ m → 67 ^ 3 ∣ m →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≠ 67 ∧ p ≤ 199) →
    9 ≤ padicValNat 67 m →
    ∀ r T f : ℕ, r.Prime → 67 ≤ r → r ∣ m →
      (∀ q : ℕ, q.Prime → q ∣ m → q ≤ r) →
      m = T * r ^ f → ¬ r ∣ T → 1 ≤ f →
      0 < 27 * T ^ 2 - 26 * sigma 1 (T ^ 2) →
      r = 27 * T ^ 2 / (27 * T ^ 2 - 26 * sigma 1 (T ^ 2)) →
      r ^ 2 ∣ 26 * sigma 1 (T ^ 2) - r + 1 → False

section Helpers
open Classical

private def binaryPow (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    let y := binaryPow a p k (n/2)
    (y*y*(if n%2 = 0 then 1 else a))%p

private theorem binaryPow_val {a p k n : ℕ} (lt : n < 2^k) :
    ((binaryPow a p k n : ℕ) : ZMod p) = (a : ZMod p)^n := by
  induction k generalizing n with
  | zero => simp at lt; simp [binaryPow, lt]
  | succ k ih =>
    rw [pow_succ] at lt
    rw [binaryPow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih (by omega), ← pow_add]
    split
    · rw [Nat.cast_one, mul_one]
      congr 1
      omega
    · rw [← pow_succ]
      congr 1
      omega

private theorem binaryPow_test {a p k n : ℕ} (lt : n < 2^k) :
    (a : ZMod p)^n = 1 ↔ binaryPow a p k n % p = 1 % p := by
  rw [← binaryPow_val lt, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
  rfl

private theorem primeMember {q : ℕ} {s : List {n : ℕ // n.Prime}}
    (hq : q.Prime) (dvd : q ∣ (s.map Subtype.val).prod) : q ∈ s.map Subtype.val := by
  induction s with
  | nil => exact (hq.not_dvd_one (by simpa using dvd)).elim
  | cons p s ih =>
    rw [List.map_cons, List.prod_cons, hq.dvd_mul] at dvd
    rcases dvd with h | h
    · exact List.mem_cons.mpr (.inl (((Nat.dvd_prime p.2).mp h).resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (.inr (ih h))

private theorem certify {p : ℕ} (a k : ℕ) (s : List {n : ℕ // n.Prime})
    (ok : (decide (p-1 < 2^k ∧ (s.map Subtype.val).prod = p-1 ∧ binaryPow a p k (p-1) % p = 1 % p)
      && (s.map Subtype.val).all (fun q => binaryPow a p k ((p-1)/q) % p != 1 % p)) = true) :
    Nat.Prime p := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at ok
  obtain ⟨⟨lt, prod, pow⟩, all⟩ := ok
  refine lucas_primality p (a : ZMod p) ((binaryPow_test lt).mpr pow) ?_
  intro q hq dvd
  rw [ne_eq, binaryPow_test ((Nat.div_le_self (p-1) q).trans_lt lt)]
  exact all q (primeMember hq (by rw [prod]; exact dvd))

private theorem pr2 : Nat.Prime 2 := by norm_num
private theorem pr3 : Nat.Prime 3 := by norm_num
private theorem pr5 : Nat.Prime 5 := by norm_num
private theorem pr7 : Nat.Prime 7 := by norm_num
private theorem pr11 : Nat.Prime 11 := by norm_num
private theorem pr17 : Nat.Prime 17 := by norm_num
private theorem pr61 : Nat.Prime 61 := by norm_num
private theorem pr67 : Nat.Prime 67 := by norm_num
private theorem pr79 : Nat.Prime 79 := by norm_num
private theorem pr89 : Nat.Prime 89 := by norm_num
private theorem pr193 : Nat.Prime 193 := by norm_num
private theorem pr337 : Nat.Prime 337 := by norm_num
private theorem pr761 : Nat.Prime 761 := by norm_num

private theorem pr6067 : Nat.Prime 6067 :=
  certify 2 13 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨337,pr337⟩] (by decide +kernel)

private theorem pr86851 : Nat.Prime 86851 :=
  certify 2 17 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨193,pr193⟩] (by decide +kernel)

private theorem pr3245858104721 : Nat.Prime 3245858104721 :=
  certify 3 42 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨7,pr7⟩,⟨11,pr11⟩,
    ⟨6067,pr6067⟩,⟨86851,pr86851⟩] (by decide +kernel)

private theorem pr220718351121029 : Nat.Prime 220718351121029 :=
  certify 3 48 [⟨2,pr2⟩,⟨2,pr2⟩,⟨17,pr17⟩,⟨3245858104721,pr3245858104721⟩]
    (by decide +kernel)

private def Forbidden (q : ℕ) : Prop :=
  q = 3 ∨ (q.Prime ∧ 3 < q ∧ (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1)

private theorem forbid {q : ℕ} (k : ℕ) (hp : q.Prime)
    (ok : 3 < q ∧ (q-1)/2 < 2^k ∧ binaryPow 3 q k ((q-1)/2) % q ≠ 1 % q) : Forbidden q := by
  refine Or.inr ⟨hp, ok.1, ?_⟩
  rw [ne_eq, ← Nat.cast_ofNat (R := ZMod q) (n := 3), binaryPow_test ok.2.1]
  exact ok.2.2

private theorem forbidden761 : Forbidden 761 := forbid 10 pr761 (by decide +kernel)
private theorem forbidden79 : Forbidden 79 := forbid 6 pr79 (by decide +kernel)
private theorem forbidden89 : Forbidden 89 := forbid 7 pr89 (by decide +kernel)
private theorem forbiddenBig : Forbidden 220718351121029 :=
  forbid 48 pr220718351121029 (by decide +kernel)

private def geom (p e : ℕ) : ℕ :=
  if 1 < p then (p^(e+1)-1)/(p-1) else ∑ i ∈ range (e+1), p^i

private theorem geom_eq (p e : ℕ) : geom p e = ∑ i ∈ range (e+1), p^i := by
  unfold geom
  split
  next h =>
    rw [← geom_sum_mul_of_one_le (x := p) h.le (e+1),
      Nat.mul_div_cancel _ (show 0 < p-1 by omega)]
  next => rfl

private theorem sigma_geom {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d = ∏ p ∈ n.primeFactors, geom p (n.factorization p) := by
  simpa [geom_eq, sigma_one_apply] using
    (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn)

private theorem geom_dvd_sigma {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    geom p (n.factorization p) ∣ sigma 1 n := by
  rw [sigma_one_apply, sigma_geom hn]
  exact Finset.dvd_prod_of_mem (fun q => geom q (n.factorization q)) hp

private theorem exp_obstruction {m p e q : ℕ} (hm0 : m ≠ 0)
    (hfac : (m ^ 2).factorization p = e) (hmem : p ∈ (m ^ 2).primeFactors)
    (hqe : q ∣ geom p e) (hqf : Forbidden q)
    (avoid : ∀ r, Forbidden r → ¬ r ∣ sigma 1 (m ^ 2)) : False := by
  have h1 : geom p ((m ^ 2).factorization p) ∣ sigma 1 (m ^ 2) :=
    geom_dvd_sigma (pow_ne_zero 2 hm0) hmem
  rw [hfac] at h1
  exact avoid q hqf (hqe.trans h1)

private theorem dvd_geom67_8 : 3 ∣ geom 67 8 := by norm_num [geom_eq]
private theorem dvd_geom67_10 : 89 ∣ geom 67 10 := by norm_num [geom_eq]
private theorem dvd_geom67_12 : 79 ∣ geom 67 12 := by norm_num [geom_eq]
private theorem dvd_geom67_14 : 3 ∣ geom 67 14 := by norm_num [geom_eq]
private theorem dvd_geom67_16 : 220718351121029 ∣ geom 67 16 := by norm_num [geom_eq]

private theorem omega6_decompose {m : ℕ} (_hm0 : m ≠ 0) (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧ p6 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd0 hsorted <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try omega
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
  have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ m.primeFactors := by
    intro q
    have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5, p6] := by
      rw [← hL]; exact (Finset.mem_sort (r := (· ≤ ·))).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    exact hs.symm
  have hpf_eq : m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    Finset.ext fun q => (hmem q).symm
  have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq),
     Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
  have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp); have h3 := hpr p3 (by simp)
  have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp); have h6 := hpr p6 (by simp)
  exact ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf_eq⟩

private theorem geom_mul_pred (p e : ℕ) (hp : 1 < p) :
    geom p e * (p - 1) = p ^ (e + 1) - 1 := by
  rw [geom_eq]
  exact geom_sum_mul_of_one_le (x := p) hp.le (e + 1)

private theorem sigma_sq_mul_pred_lt {m : ℕ} (hm0 : m ≠ 0) (hne : m.primeFactors.Nonempty) :
    sigma 1 (m ^ 2) * ∏ p ∈ m.primeFactors, (p - 1) <
      m ^ 2 * ∏ p ∈ m.primeFactors, p := by
  have hm20 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hpf : (m ^ 2).primeFactors = m.primeFactors := by
    simpa using (Nat.primeFactors_pow (n := m) (k := 2) (by decide))
  have hsig : sigma 1 (m ^ 2) =
      ∏ p ∈ m.primeFactors, geom p (2 * m.factorization p) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hm20, hpf]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_pow]
    simp [geom_eq]
  have hm2prod : m ^ 2 = ∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p) := by
    calc
      m ^ 2 = (∏ p ∈ m.primeFactors, p ^ m.factorization p) ^ 2 := by
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hm0]
      _ = ∏ p ∈ m.primeFactors, (p ^ m.factorization p) ^ 2 := by
        rw [← Finset.prod_pow]
      _ = ∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_mul, Nat.mul_comm]
  have hlt : ∀ p ∈ m.primeFactors,
      geom p (2 * m.factorization p) * (p - 1) < p * p ^ (2 * m.factorization p) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have h1 : 1 < p := hpp.one_lt
    rw [geom_mul_pred p (2 * m.factorization p) h1, ← pow_succ']
    exact Nat.sub_lt (pow_pos (by omega) _) (by norm_num)
  have hprod1 :
      (∏ p ∈ m.primeFactors, geom p (2 * m.factorization p) * (p - 1)) <
      (∏ p ∈ m.primeFactors, p * p ^ (2 * m.factorization p)) := by
    apply Finset.prod_lt_prod_of_nonempty
    · intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have h1 : 1 < p := hpp.one_lt
      have hg : 0 < geom p (2 * m.factorization p) := by
        rw [geom_eq]
        exact Finset.sum_pos (fun i _ => pow_pos (by omega) i) ⟨0, by simp⟩
      exact mul_pos hg (by omega)
    · intro p hp
      exact hlt p hp
    · exact hne
  calc
    sigma 1 (m ^ 2) * ∏ p ∈ m.primeFactors, (p - 1)
        = (∏ p ∈ m.primeFactors, geom p (2 * m.factorization p)) *
            (∏ p ∈ m.primeFactors, (p - 1)) := by rw [hsig]
    _ = ∏ p ∈ m.primeFactors, geom p (2 * m.factorization p) * (p - 1) := by
          rw [Finset.prod_mul_distrib]
    _ < ∏ p ∈ m.primeFactors, p * p ^ (2 * m.factorization p) := hprod1
    _ = (∏ p ∈ m.primeFactors, p) *
          (∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p)) := by
          rw [Finset.prod_mul_distrib]
    _ = (∏ p ∈ m.primeFactors, p) * m ^ 2 := by rw [← hm2prod]
    _ = m ^ 2 * ∏ p ∈ m.primeFactors, p := by rw [mul_comm]

private theorem eq_27 {m : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1) :
    27 * m ^ 2 = 26 * sigma 1 (m ^ 2) + 1 := by
  set q := m ^ 2 with hq
  have hqpos : 0 < q := by
    rw [hq]
    exact pow_pos (Nat.pos_of_ne_zero hm0) 2
  have hle : q ≤ sigma 1 q := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl _, hqpos.ne'⟩)
  have h2 : 26 * (sigma 1 q - q) + 26 * q = 26 * sigma 1 q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  omega

private theorem last_prime_identity {m T r f : ℕ} (hm0 : m ≠ 0) (hrp : r.Prime)
    (hmT : m = T * r ^ f) (hnot : ¬ r ∣ T) (hf : 1 ≤ f)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1) :
    0 < 27 * T ^ 2 - 26 * sigma 1 (T ^ 2) ∧
    r = 27 * T ^ 2 / (27 * T ^ 2 - 26 * sigma 1 (T ^ 2)) ∧
    r ^ 2 ∣ 26 * sigma 1 (T ^ 2) - r + 1 := by
  have hr2 : 2 ≤ r := hrp.two_le
  have hrf : 0 < r ^ f := pow_pos (by omega) f
  have hTpos : 0 < T := by
    by_contra hT
    have hT0 : T = 0 := by omega
    apply hm0
    rw [hmT, hT0, zero_mul]
  have hmain : 27 * m ^ 2 = 26 * sigma 1 (m ^ 2) + 1 := eq_27 hm0 heq
  have hcopT : Nat.Coprime T r := ((hrp.coprime_iff_not_dvd).mpr hnot).symm
  have hcop : Nat.Coprime (T ^ 2) (r ^ (2 * f)) :=
    (hcopT.pow_left 2).pow_right (2 * f)
  have hsig_mul : sigma 1 (T ^ 2 * r ^ (2 * f)) =
      sigma 1 (T ^ 2) * sigma 1 (r ^ (2 * f)) :=
    isMultiplicative_sigma.map_mul_of_coprime hcop
  have hsigr : sigma 1 (r ^ (2 * f)) = ∑ i ∈ range (2 * f + 1), r ^ i :=
    sigma_one_apply_prime_pow hrp
  set S1 : ℕ := ∑ i ∈ range (2 * f), r ^ i with hS1
  set B : ℕ := 27 * T ^ 2 with hB
  set N : ℕ := 26 * sigma 1 (T ^ 2) with hN
  have hB_eq : B * r ^ (2 * f) = N * (S1 + r ^ (2 * f)) + 1 := by
    have h := hmain
    rw [hmT, mul_pow, ← pow_mul, Nat.mul_comm f 2] at h
    rw [hsig_mul, hsigr] at h
    have hsum : (∑ i ∈ range (2 * f + 1), r ^ i) = S1 + r ^ (2 * f) := by
      rw [hS1, Finset.sum_range_succ]
    rw [hsum] at h
    simpa [hB, hN, mul_assoc] using h
  have hNB : N < B := by
    have hr2f : 0 < r ^ (2 * f) := pow_pos (by omega) _
    have hle : N * r ^ (2 * f) < N * (S1 + r ^ (2 * f)) + 1 := by
      have h1 : N * r ^ (2 * f) ≤ N * (S1 + r ^ (2 * f)) :=
        Nat.mul_le_mul_left N (by omega)
      omega
    have hlt : N * r ^ (2 * f) < B * r ^ (2 * f) := by
      calc N * r ^ (2 * f) < N * (S1 + r ^ (2 * f)) + 1 := hle
        _ = B * r ^ (2 * f) := hB_eq.symm
    exact Nat.lt_of_mul_lt_mul_right hlt
  set E : ℕ := B - N with hE
  have hEadd : E + N = B := by
    rw [hE]
    exact Nat.sub_add_cancel hNB.le
  have hEpos : 0 < E := by
    rw [hE]
    exact Nat.sub_pos_of_lt hNB
  have hEeq : E * r ^ (2 * f) = N * S1 + 1 := by
    have htmp : E * r ^ (2 * f) + N * r ^ (2 * f) =
        (N * S1 + 1) + N * r ^ (2 * f) := by
      calc
        E * r ^ (2 * f) + N * r ^ (2 * f) = (E + N) * r ^ (2 * f) := by ring
        _ = B * r ^ (2 * f) := by rw [hEadd]
        _ = N * (S1 + r ^ (2 * f)) + 1 := hB_eq
        _ = (N * S1 + 1) + N * r ^ (2 * f) := by ring
    exact Nat.add_right_cancel htmp
  have hrpow1 : 0 < r ^ (2 * f - 1) := pow_pos (by omega) _
  have hS1ge : r ^ (2 * f - 1) ≤ S1 := by
    rw [hS1]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hpow_split : r ^ (2 * f) = r * r ^ (2 * f - 1) := by
    have h2f : 2 * f = (2 * f - 1) + 1 := by omega
    conv_lhs => rw [h2f]
    rw [pow_succ']
  have hErN : N < E * r := by
    have h1 : N * r ^ (2 * f - 1) < E * r ^ (2 * f) := by
      calc
        N * r ^ (2 * f - 1) ≤ N * S1 := Nat.mul_le_mul_left N hS1ge
        _ < N * S1 + 1 := by omega
        _ = E * r ^ (2 * f) := hEeq.symm
    have h2 : N * r ^ (2 * f - 1) < (E * r) * r ^ (2 * f - 1) := by
      rw [hpow_split] at h1
      simpa [mul_assoc] using h1
    exact Nat.lt_of_mul_lt_mul_right h2
  have hrN : r ≤ N := by
    have hS1mul : S1 * (r - 1) = r ^ (2 * f) - 1 := by
      rw [hS1]
      exact geom_sum_mul_of_one_le (x := r) (by omega) (2 * f)
    have hA2 : 1 < r ^ (2 * f) := by
      exact one_lt_pow' (by omega : 1 < r) (by omega : 2 * f ≠ 0)
    have hpow1 : 1 ≤ r ^ (2 * f) := le_of_lt hA2
    have hineq : r ^ (2 * f) * (r - 1) ≤ N * (r ^ (2 * f) - 1) + (r - 1) := by
      have h1 : r ^ (2 * f) ≤ N * S1 + 1 := by
        calc
          r ^ (2 * f) = 1 * r ^ (2 * f) := by ring
          _ ≤ E * r ^ (2 * f) := Nat.mul_le_mul_right _ hEpos
          _ = N * S1 + 1 := hEeq
      calc
        r ^ (2 * f) * (r - 1) ≤ (N * S1 + 1) * (r - 1) :=
          Nat.mul_le_mul_right (r - 1) h1
        _ = N * S1 * (r - 1) + (r - 1) := by rw [Nat.add_mul, one_mul]
        _ = N * (r ^ (2 * f) - 1) + (r - 1) := by rw [Nat.mul_assoc, hS1mul]
    have hBleN : r - 1 ≤ N := by
      by_contra hBN
      have hBNgt : N < r - 1 := by omega
      have hineqZ : ((r ^ (2 * f) : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) ≤
          (N : ℤ) * (((r ^ (2 * f) - 1 : ℕ)) : ℤ) + ((r - 1 : ℕ) : ℤ) := by
        exact_mod_cast hineq
      have hA2Z : (1 : ℤ) < ((r ^ (2 * f) : ℕ) : ℤ) := by exact_mod_cast hA2
      have hsubZ : (((r ^ (2 * f) - 1 : ℕ)) : ℤ) = ((r ^ (2 * f) : ℕ) : ℤ) - 1 := by
        exact Nat.cast_sub hpow1
      rw [hsubZ] at hineqZ
      have hBNZ : (N : ℤ) < ((r - 1 : ℕ) : ℤ) := by exact_mod_cast hBNgt
      have hprod : 0 < (((r ^ (2 * f) : ℕ) : ℤ) - 1) * (((r - 1 : ℕ) : ℤ) - (N : ℤ)) :=
        mul_pos (by linarith) (by linarith)
      nlinarith [hprod, hineqZ]
    have hleN1 : r ≤ N + 1 := by omega
    rcases lt_or_eq_of_le hleN1 with hlt | heq
    · omega
    · exfalso
      have hB_eq_N : r - 1 = N := by omega
      have hNA : N * S1 = r ^ (2 * f) - 1 := by
        calc
          N * S1 = S1 * (r - 1) := by rw [hB_eq_N, mul_comm]
          _ = r ^ (2 * f) - 1 := hS1mul
      have hEA : E * r ^ (2 * f) = r ^ (2 * f) := by
        calc
          E * r ^ (2 * f) = N * S1 + 1 := hEeq
          _ = r ^ (2 * f) - 1 + 1 := by rw [hNA]
          _ = r ^ (2 * f) := Nat.sub_add_cancel hpow1
      have hr2pos : 0 < r ^ (2 * f) := pow_pos (by omega) _
      have hE1 : E = 1 := by
        have h' : E * r ^ (2 * f) = 1 * r ^ (2 * f) := by simpa using hEA
        exact Nat.mul_right_cancel hr2pos h'
      have hBr : B = r := by omega
      have hrEq : r = 27 * T ^ 2 := by
        calc
          r = B := hBr.symm
          _ = 27 * T ^ 2 := hB
      have hT1 : 1 ≤ T := by omega
      have hge27 : 27 ≤ r := by
        rw [hrEq]
        have hT2 : 1 ≤ T ^ 2 := by
          have hTT := mul_le_mul hT1 hT1 (Nat.zero_le _) (Nat.zero_le _)
          simpa [pow_two] using hTT
        have hmul := Nat.mul_le_mul_left 27 hT2
        simpa using hmul
      have h3dvd : 3 ∣ r := by
        rw [hrEq]
        exact ⟨9 * T ^ 2, by ring⟩
      rcases (Nat.dvd_prime hrp).mp h3dvd with h31 | h3r
      · norm_num at h31
      · rw [← h3r] at hge27
        norm_num at hge27
  have hEeqZ : (E : ℤ) * ((r ^ (2 * f) : ℕ) : ℤ) =
      (N : ℤ) * (S1 : ℤ) + 1 := by exact_mod_cast hEeq
  have hS1Z : (S1 : ℤ) * ((r : ℤ) - 1) = ((r ^ (2 * f) : ℕ) : ℤ) - 1 := by
    have hcast : ((r ^ (2 * f) : ℕ) : ℤ) = (r : ℤ) ^ (2 * f) := by push_cast; rfl
    rw [hcast]
    rw [hS1]
    have hsumcast : ((∑ i ∈ range (2 * f), r ^ i : ℕ) : ℤ) =
        ∑ i ∈ range (2 * f), (r : ℤ) ^ i := by push_cast; rfl
    rw [hsumcast]
    exact geom_sum_mul (r : ℤ) (2 * f)
  have hIdZ : ((B : ℤ) - (E : ℤ) * (r : ℤ)) * ((r ^ (2 * f) : ℕ) : ℤ) =
      (N : ℤ) - (r : ℤ) + 1 := by
    have hBZ : (B : ℤ) = (E : ℤ) + (N : ℤ) := by exact_mod_cast hEadd.symm
    have hr2cast : ((r ^ (2 * f) : ℕ) : ℤ) = (r : ℤ) ^ (2 * f) := by push_cast; rfl
    have hEeqZ' : (E : ℤ) * (r : ℤ) ^ (2 * f) = (N : ℤ) * (S1 : ℤ) + 1 := by
      rw [← hr2cast]
      exact hEeqZ
    have hS1Z' : (S1 : ℤ) * ((r : ℤ) - 1) = (r : ℤ) ^ (2 * f) - 1 := by
      rw [← hr2cast]
      exact hS1Z
    rw [hBZ, hr2cast]
    linear_combination -((r : ℤ) - 1) * hEeqZ' - (N : ℤ) * hS1Z'
  have hrhs : 0 < (N : ℤ) - (r : ℤ) + 1 := by
    have : (r : ℤ) ≤ (N : ℤ) := by exact_mod_cast hrN
    linarith
  have hr2posZ : 0 < ((r ^ (2 * f) : ℕ) : ℤ) := by
    exact_mod_cast pow_pos (by omega : 0 < r) (2 * f)
  have hErB : E * r < B := by
    by_contra hle
    have hle' : B ≤ E * r := by omega
    have hleZ : (B : ℤ) - (E : ℤ) * (r : ℤ) ≤ 0 := by
      have hleZ' : (B : ℤ) ≤ ((E * r : ℕ) : ℤ) := by exact_mod_cast hle'
      push_cast at hleZ'
      linarith
    have hprod : ((B : ℤ) - (E : ℤ) * (r : ℤ)) * ((r ^ (2 * f) : ℕ) : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hleZ hr2posZ.le
    linarith [hIdZ, hrhs]
  have hEqNat : (B - E * r) * (r ^ (2 * f)) = N - r + 1 := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, Nat.cast_sub hErB.le, Nat.cast_add, Nat.cast_sub hrN]
    push_cast
    exact hIdZ
  have hdiv : r ^ 2 ∣ N - r + 1 := by
    rw [← hEqNat]
    have hd : r ^ 2 ∣ r ^ (2 * f) := pow_dvd_pow r (by omega : 2 ≤ 2 * f)
    exact dvd_mul_of_dvd_right hd (B - E * r)
  have hfloor : B / E = r := by
    have hle : r ≤ B / E := by
      rw [Nat.le_div_iff_mul_le hEpos]
      have : E * r ≤ B := le_of_lt hErB
      simpa [mul_comm] using this
    have hlt : B / E < r + 1 := by
      rw [Nat.div_lt_iff_lt_mul hEpos]
      have hBlt : B < E * (r + 1) := by
        have h2 : E * (r + 1) = E * r + E := by ring
        rw [h2]
        have hBE : B = E + N := hEadd.symm
        omega
      simpa [mul_comm] using hBlt
    omega
  refine ⟨?_, ?_, ?_⟩
  · simpa [hE, hB, hN] using hEpos
  · simpa [hB, hN, hE] using hfloor.symm
  · simpa [hN] using hdiv

private theorem prime_ge_211 {q : ℕ} (hq : q.Prime) (h : 199 < q) : 211 ≤ q := by
  by_contra hlt
  have hle : q ≤ 210 := by omega
  interval_cases q <;> norm_num at hq

private theorem prime_ge_223 {q : ℕ} (hq : q.Prime) (h : 211 < q) : 223 ≤ q := by
  by_contra hlt
  have hle : q ≤ 222 := by omega
  interval_cases q <;> norm_num at hq

private theorem prime_ge_227 {q : ℕ} (hq : q.Prime) (h : 223 < q) : 227 ≤ q := by
  by_contra hlt
  have hle : q ≤ 226 := by omega
  interval_cases q <;> norm_num at hq

private theorem prime_ge_229 {q : ℕ} (hq : q.Prime) (h : 227 < q) : 229 ≤ q := by
  by_contra hlt
  have hle : q ≤ 228 := by omega
  interval_cases q; norm_num at hq

private theorem prime_ge_233 {q : ℕ} (hq : q.Prime) (h : 229 < q) : 233 ≤ q := by
  by_contra hlt
  have hle : q ≤ 232 := by omega
  interval_cases q <;> norm_num at hq

private theorem mul_pred_le {a p : ℕ} (ha : 1 ≤ a) (hp : a ≤ p) :
    p * (a - 1) ≤ a * (p - 1) := by
  have h1 : p * (a - 1) + p = p * a := by
    calc
      p * (a - 1) + p = p * ((a - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = p * a := by rw [Nat.sub_add_cancel ha]
  have h2 : a * (p - 1) + a = a * p := by
    calc
      a * (p - 1) + a = a * ((p - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = a * p := by rw [Nat.sub_add_cancel (le_trans ha hp)]
  have h3 : p * a = a * p := Nat.mul_comm p a
  omega

private theorem prod_six_bound {p1 p2 p3 p4 p5 p6 : ℕ}
    (h1 : p1 = 67) (h2 : 211 ≤ p2) (h3 : 223 ≤ p3)
    (h4 : 227 ≤ p4) (h5 : 229 ≤ p5) (h6 : 233 ≤ p6) :
    (p1 * p2 * p3 * p4 * p5 * p6) * (66 * 210 * 222 * 226 * 228 * 232) ≤
      (67 * 211 * 223 * 227 * 229 * 233) *
        ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)) := by
  have h1' : p1 * 66 ≤ 67 * (p1 - 1) := by rw [h1]
  have h2' : p2 * 210 ≤ 211 * (p2 - 1) := mul_pred_le (by norm_num) h2
  have h3' : p3 * 222 ≤ 223 * (p3 - 1) := mul_pred_le (by norm_num) h3
  have h4' : p4 * 226 ≤ 227 * (p4 - 1) := mul_pred_le (by norm_num) h4
  have h5' : p5 * 228 ≤ 229 * (p5 - 1) := mul_pred_le (by norm_num) h5
  have h6' : p6 * 232 ≤ 233 * (p6 - 1) := mul_pred_le (by norm_num) h6
  have h12 : (p1 * 66) * (p2 * 210) ≤ (67 * (p1 - 1)) * (211 * (p2 - 1)) :=
    mul_le_mul h1' h2' (Nat.zero_le _) (Nat.zero_le _)
  have h123 : ((p1 * 66) * (p2 * 210)) * (p3 * 222) ≤
      ((67 * (p1 - 1)) * (211 * (p2 - 1))) * (223 * (p3 - 1)) :=
    mul_le_mul h12 h3' (Nat.zero_le _) (Nat.zero_le _)
  have h1234 : (((p1 * 66) * (p2 * 210)) * (p3 * 222)) * (p4 * 226) ≤
      (((67 * (p1 - 1)) * (211 * (p2 - 1))) * (223 * (p3 - 1))) *
        (227 * (p4 - 1)) :=
    mul_le_mul h123 h4' (Nat.zero_le _) (Nat.zero_le _)
  have h12345 : ((((p1 * 66) * (p2 * 210)) * (p3 * 222)) * (p4 * 226)) * (p5 * 228) ≤
      ((((67 * (p1 - 1)) * (211 * (p2 - 1))) * (223 * (p3 - 1))) *
        (227 * (p4 - 1))) * (229 * (p5 - 1)) :=
    mul_le_mul h1234 h5' (Nat.zero_le _) (Nat.zero_le _)
  have h123456 :
      (((((p1 * 66) * (p2 * 210)) * (p3 * 222)) * (p4 * 226)) * (p5 * 228)) * (p6 * 232) ≤
      (((((67 * (p1 - 1)) * (211 * (p2 - 1))) * (223 * (p3 - 1))) *
        (227 * (p4 - 1))) * (229 * (p5 - 1))) * (233 * (p6 - 1)) :=
    mul_le_mul h12345 h6' (Nat.zero_le _) (Nat.zero_le _)
  calc
    (p1 * p2 * p3 * p4 * p5 * p6) * (66 * 210 * 222 * 226 * 228 * 232)
        = (((((p1 * 66) * (p2 * 210)) * (p3 * 222)) * (p4 * 226)) * (p5 * 228)) *
            (p6 * 232) := by ring
    _ ≤ (((((67 * (p1 - 1)) * (211 * (p2 - 1))) * (223 * (p3 - 1))) *
          (227 * (p4 - 1))) * (229 * (p5 - 1))) * (233 * (p6 - 1)) := h123456
    _ = (67 * 211 * 223 * 227 * 229 * 233) *
          ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)) := by ring

private theorem second_prime_le_199 {m : ℕ} (hm0 : m ≠ 0)
    (hc6 : m.primeFactors.card = 6)
    (hlb : ∀ p : ℕ, p.Prime → p ∣ m → 67 ≤ p)
    (h67 : 67 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≠ 67 ∧ p ≤ 199 := by
  by_contra hno
  have hgt : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 67 → 199 < p := by
    intro p hp hpd hne
    by_contra hle
    exact hno ⟨p, hp, hpd, hne, le_of_not_gt hle⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hm0 hc6
  have hp1_ge : 67 ≤ p1 := hlb p1 hp1 h1d
  have hp1_le : p1 ≤ 67 := by
    have hmem67 : 67 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨pr67, h67, hm0⟩
    rw [hpf] at hmem67
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem67
    rcases hmem67 with h | h | h | h | h | h <;> omega
  have hp1_eq : p1 = 67 := by omega
  have hp2_gt : 199 < p2 := hgt p2 hp2 h2d (by omega)
  have hp2_211 : 211 ≤ p2 := prime_ge_211 hp2 hp2_gt
  have hp3_223 : 223 ≤ p3 := prime_ge_223 hp3 (by omega)
  have hp4_227 : 227 ≤ p4 := prime_ge_227 hp4 (by omega)
  have hp5_229 : 229 ≤ p5 := prime_ge_229 hp5 (by omega)
  have hp6_233 : 233 ≤ p6 := prime_ge_233 hp6 (by omega)
  have hcross := prod_six_bound hp1_eq hp2_211 hp3_223 hp4_227 hp5_229 hp6_233
  have h1n : p1 ∉ ({p2, p3, p4, p5, p6} : Finset ℕ) := by simp; omega
  have h2n : p2 ∉ ({p3, p4, p5, p6} : Finset ℕ) := by simp; omega
  have h3n : p3 ∉ ({p4, p5, p6} : Finset ℕ) := by simp; omega
  have h4n : p4 ∉ ({p5, p6} : Finset ℕ) := by simp; omega
  have h5n : p5 ∉ ({p6} : Finset ℕ) := by simp; omega
  have hprodP : (∏ p ∈ m.primeFactors, p) = p1 * p2 * p3 * p4 * p5 * p6 := by
    rw [hpf]
    rw [Finset.prod_insert h1n, Finset.prod_insert h2n, Finset.prod_insert h3n,
      Finset.prod_insert h4n, Finset.prod_insert h5n]
    simp [mul_assoc]
  have hprodC : (∏ p ∈ m.primeFactors, (p - 1)) =
      (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) := by
    rw [hpf]
    rw [Finset.prod_insert h1n, Finset.prod_insert h2n, Finset.prod_insert h3n,
      Finset.prod_insert h4n, Finset.prod_insert h5n]
    simp [mul_assoc]
  have hcross' : (∏ p ∈ m.primeFactors, p) * (66 * 210 * 222 * 226 * 228 * 232) ≤
      (67 * 211 * 223 * 227 * 229 * 233) * (∏ p ∈ m.primeFactors, (p - 1)) := by
    rw [hprodP, hprodC]
    exact hcross
  have hne : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  have hsig_lt := sigma_sq_mul_pred_lt hm0 hne
  set D : ℕ := 66 * 210 * 222 * 226 * 228 * 232 with hD
  set A : ℕ := 67 * 211 * 223 * 227 * 229 * 233 with hA
  have hCpos : 0 < ∏ p ∈ m.primeFactors, (p - 1) := by
    rw [hprodC]
    have c1 : 0 < p1 - 1 := by omega
    have c2 : 0 < p2 - 1 := by omega
    have c3 : 0 < p3 - 1 := by omega
    have c4 : 0 < p4 - 1 := by omega
    have c5 : 0 < p5 - 1 := by omega
    have c6 : 0 < p6 - 1 := by omega
    repeat' apply Nat.mul_pos
    all_goals omega
  have hmult : sigma 1 (m ^ 2) * (∏ p ∈ m.primeFactors, (p - 1)) * D <
      m ^ 2 * (∏ p ∈ m.primeFactors, p) * D :=
    Nat.mul_lt_mul_of_pos_right hsig_lt (by norm_num [hD])
  have hfinal : sigma 1 (m ^ 2) * D < m ^ 2 * A := by
    have hstep : m ^ 2 * (∏ p ∈ m.primeFactors, p) * D ≤
        m ^ 2 * (A * (∏ p ∈ m.primeFactors, (p - 1))) := by
      have := Nat.mul_le_mul_left (m ^ 2) (by simpa [hD, hA] using hcross')
      simpa [mul_assoc, mul_comm, mul_left_comm] using this
    have h2 : sigma 1 (m ^ 2) * (∏ p ∈ m.primeFactors, (p - 1)) * D <
        m ^ 2 * (A * (∏ p ∈ m.primeFactors, (p - 1))) := lt_of_lt_of_le hmult hstep
    have h3 : (sigma 1 (m ^ 2) * D) * (∏ p ∈ m.primeFactors, (p - 1)) <
        (m ^ 2 * A) * (∏ p ∈ m.primeFactors, (p - 1)) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using h2
    exact (Nat.mul_lt_mul_right hCpos).mp h3
  have hmain : 27 * m ^ 2 = 26 * sigma 1 (m ^ 2) + 1 := eq_27 hm0 heq
  have hkey : m ^ 2 * (27 * D - 26 * A) < D := by
    have h2 : 26 * sigma 1 (m ^ 2) * D < 26 * (m ^ 2 * A) := by
      have := Nat.mul_lt_mul_of_pos_left hfinal (by norm_num : 0 < 26)
      simpa [mul_assoc] using this
    have h1 : 27 * m ^ 2 * D = 26 * sigma 1 (m ^ 2) * D + D := by
      rw [hmain]
      ring
    have hDval : D = 36783027832320 := by norm_num [hD]
    have hAval : A = 38183820661489 := by norm_num [hA]
    rw [hDval] at h1 h2 ⊢
    rw [hAval] at h2
    have hlt : 27 * m ^ 2 * 36783027832320 <
        26 * (m ^ 2 * 38183820661489) + 36783027832320 := by
      linarith [h1, h2]
    have hrew : 27 * m ^ 2 * 36783027832320 =
        26 * (m ^ 2 * 38183820661489) + m ^ 2 * 362414273926 := by
      calc
        27 * m ^ 2 * 36783027832320 = m ^ 2 * (27 * 36783027832320) := by ring
        _ = m ^ 2 * (26 * 38183820661489 + 362414273926) := by
          have hc : 27 * 36783027832320 = 26 * 38183820661489 + 362414273926 := by
            norm_num
          rw [hc]
        _ = 26 * (m ^ 2 * 38183820661489) + m ^ 2 * 362414273926 := by ring
    rw [hrew] at hlt
    have hgap : 27 * D - 26 * A = 362414273926 := by norm_num [hD, hA]
    rw [hgap]
    linarith [hlt]
  have hPdvd : ∏ p ∈ m.primeFactors, p ∣ m := Nat.prod_primeFactors_dvd m
  have hPle : ∏ p ∈ m.primeFactors, p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hPdvd
  have hPle' : p1 * p2 * p3 * p4 * p5 * p6 ≤ m := by
    rw [← hprodP]
    exact hPle
  have hAprod : 38183820661489 ≤ p1 * p2 * p3 * p4 * p5 * p6 := by
    have a1 : (67 : ℕ) ≤ p1 := by omega
    have t12 : 67 * 211 ≤ p1 * p2 :=
      mul_le_mul a1 hp2_211 (Nat.zero_le _) (Nat.zero_le _)
    have t123 : 67 * 211 * 223 ≤ p1 * p2 * p3 :=
      mul_le_mul t12 hp3_223 (Nat.zero_le _) (Nat.zero_le _)
    have t1234 : 67 * 211 * 223 * 227 ≤ p1 * p2 * p3 * p4 :=
      mul_le_mul t123 hp4_227 (Nat.zero_le _) (Nat.zero_le _)
    have t12345 : 67 * 211 * 223 * 227 * 229 ≤ p1 * p2 * p3 * p4 * p5 :=
      mul_le_mul t1234 hp5_229 (Nat.zero_le _) (Nat.zero_le _)
    have t123456 : 67 * 211 * 223 * 227 * 229 * 233 ≤ p1 * p2 * p3 * p4 * p5 * p6 :=
      mul_le_mul t12345 hp6_233 (Nat.zero_le _) (Nat.zero_le _)
    have hconst : 67 * 211 * 223 * 227 * 229 * 233 = 38183820661489 := by norm_num
    rw [hconst] at t123456
    exact t123456
  have hAm : 38183820661489 ≤ m := le_trans hAprod hPle'
  have hmsq : 38183820661489 ^ 2 ≤ m ^ 2 := by
    exact Nat.pow_le_pow_left hAm 2
  have hbig : 36783027832320 ≤ m ^ 2 * 362414273926 := by
    have h1 : 38183820661489 ^ 2 * 362414273926 ≤ m ^ 2 * 362414273926 :=
      Nat.mul_le_mul_right 362414273926 hmsq
    have h2 : 36783027832320 ≤ 38183820661489 ^ 2 * 362414273926 := by norm_num
    exact le_trans h2 h1
  omega

end Helpers

theorem main : H1 → H2 →
    OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hodd hc6 hge61 hle67 hm3 hm7 hr29 hr83 hs_e hs3 hs5 hs7 hs17 hs19
    hs29 hs31 hs41 hs43 hs53 hs67 h13 h4d heq hlb67 h67 h67pow
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hp2le := second_prime_le_199 hm0 hc6 hlb67 h67 heq
  have mem_sq : ∀ p : ℕ, p.Prime → p ∣ m → p ∈ (m ^ 2).primeFactors := by
    intro p hp hpd
    exact Nat.mem_primeFactors.mpr ⟨hp, by rw [pow_two]; exact dvd_mul_of_dvd_left hpd m,
      pow_ne_zero 2 hm0⟩
  have fac_sq : ∀ p : ℕ, (m ^ 2).factorization p = 2 * m.factorization p := by
    intro p
    simp [Nat.factorization_pow]
  have avoid : ∀ q : ℕ, Forbidden q → ¬ q ∣ sigma 1 (m ^ 2) := by
    intro q hq
    rcases hq with rfl | ⟨qp, hgt, htest⟩
    · exact hs3
    · exact hs_e q qp hgt htest
  have hval3le : 3 ≤ padicValNat 67 m :=
    (padicValNat_dvd_iff_le_of_ne_one pr67.ne_one hm0).mp h67pow
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1p, hp2p, hp3p, hp4p, hp5p, hp6p, h1d, h2d, h3d, h4d', h5d, h6d, hpf⟩ :=
    omega6_decompose hm0 hc6
  have hmax : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p6 := by
    intro q hqp hqd
    have hmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hp6ge67 : 67 ≤ p6 := hlb67 p6 hp6p h6d
  have hf1 : 1 ≤ m.factorization p6 := hp6p.factorization_pos_of_dvd hm0 h6d
  let f := m.factorization p6
  let T := m / p6 ^ f
  have hdvd : p6 ^ f ∣ m := by
    have h := (Nat.Prime.pow_dvd_iff_le_factorization hp6p hm0).mpr (le_refl f)
    simpa [f] using h
  have hmT : m = T * p6 ^ f := by
    have h := Nat.mul_div_cancel' hdvd
    rw [mul_comm] at h
    exact h.symm
  have hnot : ¬ p6 ∣ T := by
    intro hdivT
    have hpowm : p6 ^ (f + 1) ∣ m := by
      rw [hmT, pow_succ']
      exact mul_dvd_mul hdivT (dvd_refl _)
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp6p hm0).mp hpowm
    omega
  have hlast := last_prime_identity hm0 hp6p hmT hnot (by simpa [f] using hf1) heq
  obtain ⟨hEpos, hrfloor, hdivr⟩ := hlast
  have hf1' : 1 ≤ f := by simpa [f] using hf1
  by_cases hv3 : padicValNat 67 m = 3
  · exact h1 m hodd hc6 hge61 hle67 hm3 hm7 hr29 hr83 hs_e hs3 hs5 hs7 hs17 hs19
      hs29 hs31 hs41 hs43 hs53 hs67 h13 h4d heq hlb67 h67 h67pow hp2le hv3
      p6 T f hp6p hp6ge67 h6d hmax hmT hnot hf1' hEpos hrfloor hdivr
  · have h4le : 4 ≤ padicValNat 67 m := by omega
    have hnot4 : padicValNat 67 m ≠ 4 := by
      intro hv
      have hf67 : m.factorization 67 = 4 := by
        rw [Nat.factorization_def m pr67]
        exact hv
      have hfac : (m ^ 2).factorization 67 = 8 := by rw [fac_sq 67, hf67]
      exact exp_obstruction hm0 hfac (mem_sq 67 pr67 h67) dvd_geom67_8 (Or.inl rfl) avoid
    have hnot5 : padicValNat 67 m ≠ 5 := by
      intro hv
      have hf67 : m.factorization 67 = 5 := by
        rw [Nat.factorization_def m pr67]
        exact hv
      have hfac : (m ^ 2).factorization 67 = 10 := by rw [fac_sq 67, hf67]
      exact exp_obstruction hm0 hfac (mem_sq 67 pr67 h67) dvd_geom67_10 forbidden89 avoid
    have hnot6 : padicValNat 67 m ≠ 6 := by
      intro hv
      have hf67 : m.factorization 67 = 6 := by
        rw [Nat.factorization_def m pr67]
        exact hv
      have hfac : (m ^ 2).factorization 67 = 12 := by rw [fac_sq 67, hf67]
      exact exp_obstruction hm0 hfac (mem_sq 67 pr67 h67) dvd_geom67_12 forbidden79 avoid
    have hnot7 : padicValNat 67 m ≠ 7 := by
      intro hv
      have hf67 : m.factorization 67 = 7 := by
        rw [Nat.factorization_def m pr67]
        exact hv
      have hfac : (m ^ 2).factorization 67 = 14 := by rw [fac_sq 67, hf67]
      exact exp_obstruction hm0 hfac (mem_sq 67 pr67 h67) dvd_geom67_14 (Or.inl rfl) avoid
    have hnot8 : padicValNat 67 m ≠ 8 := by
      intro hv
      have hf67 : m.factorization 67 = 8 := by
        rw [Nat.factorization_def m pr67]
        exact hv
      have hfac : (m ^ 2).factorization 67 = 16 := by rw [fac_sq 67, hf67]
      exact exp_obstruction hm0 hfac (mem_sq 67 pr67 h67) dvd_geom67_16 forbiddenBig avoid
    have hge9 : 9 ≤ padicValNat 67 m := by omega
    exact h2 m hodd hc6 hge61 hle67 hm3 hm7 hr29 hr83 hs_e hs3 hs5 hs7 hs17 hs19
      hs29 hs31 hs41 hs43 hs53 hs67 h13 h4d heq hlb67 h67 h67pow hp2le hge9
      p6 T f hp6p hp6ge67 h6d hmax hmT hnot hf1' hEpos hrfloor hdivr

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
