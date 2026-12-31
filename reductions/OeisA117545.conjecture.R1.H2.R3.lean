import OMAReductions.R_OeisA117545_conjecture_R1
import Mathlib

-- Reduction OeisA117545.conjecture.R1.H2.R3 of step OeisA117545.conjecture.R1.H2
-- Credit: @kumagi

/-!
# First occurrences of prime powers in a strong divisibility sequence

If f has a divisor product expansion with factors g, then the multiplicity
of p in g(k) counts exactly the positive exponents j for which the first
multiple of p^j in f occurs at k. This includes powers of old primes.

Applied to f(k) = n^k - 1, the remaining problem asks for a time with
exactly one such event across all primes, with no size threshold.
-/

namespace OMA.R_OeisA117545_conjecture_R1_H2_R3

open Finset Polynomial
open Classical

def H1 : Prop :=
  ∀ f g : ℕ → ℕ, (∀ d, 0 < d → f d ≠ 0) →
    (∀ a b, Nat.gcd (f a) (f b) = f (Nat.gcd a b)) →
    (∀ d, 0 < d → f d = ∏ i ∈ d.divisors, g i) →
    ∀ p k : ℕ, p.Prime → 0 < k → ∃ E : Finset ℕ,
      E.card = (g k).factorization p ∧
      ∀ j, j ∈ E ↔ 0 < j ∧ p ^ j ∣ f k ∧ ∀ i, 0 < i → i < k → ¬ p ^ j ∣ f i

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ k : ℕ, 0 < k ∧
    ∃! z : ℕ × ℕ, z.1.Prime ∧ 0 < z.2 ∧ z.1 ^ z.2 ∣ n ^ k - 1 ∧
      ∀ i, 0 < i → i < k → ¬ z.1 ^ z.2 ∣ n ^ i - 1

/-- For a fixed modulus q the first hit, if any, divides every hit.
Thus among the divisors of d we count it once precisely when q divides f d. -/
theorem count_first (f : ℕ → ℕ)
    (strong : ∀ a b, Nat.gcd (f a) (f b) = f (Nat.gcd a b))
    (q d : ℕ) (hd : 0 < d) :
    (∑ i ∈ d.divisors, if q ∣ f i ∧ (∀ r, 0 < r → r < i → ¬ q ∣ f r)
      then 1 else 0) = if q ∣ f d then 1 else 0 := by
  by_cases h : q ∣ f d
  · have ex : ∃ r, 0 < r ∧ q ∣ f r := ⟨d, hd, h⟩
    let r := Nat.find ex
    have hr : 0 < r ∧ q ∣ f r := Nat.find_spec ex
    have first : ∀ i, 0 < i → i < r → ¬ q ∣ f i :=
      fun i hi lt hh => Nat.find_min ex lt ⟨hi, hh⟩
    have dvd : r ∣ d := by
      apply Nat.gcd_eq_left_iff_dvd.mp
      apply le_antisymm (Nat.le_of_dvd hr.1 (Nat.gcd_dvd_left _ _))
      have hit := Nat.dvd_gcd hr.2 h
      rw [strong] at hit
      exact Nat.find_min' ex ⟨Nat.gcd_pos_of_pos_left _ hr.1, hit⟩
    rw [if_pos h, sum_eq_single_of_mem r (Nat.mem_divisors.mpr ⟨dvd, hd.ne'⟩)]
    · exact if_pos ⟨hr.2, first⟩
    intro i hi ne
    apply if_neg
    rintro ⟨hh, hmin⟩
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact first i (Nat.pos_of_mem_divisors hi) lt hh
    · exact hmin r hr.1 gt hr.2
  · rw [if_neg h]
    apply sum_eq_zero
    intro i hi
    apply if_neg
    rintro ⟨hit, _⟩
    have he := strong i d
    rw [Nat.gcd_eq_left_iff_dvd.mpr (Nat.dvd_of_mem_divisors hi)] at he
    exact h (hit.trans (Nat.gcd_eq_left_iff_dvd.mp he))

/-- Double-count (divisor, exponent) incidences, then cancel the
contributions of proper divisors by strong induction. -/
theorem multiplicities : H1 := by
  intro f g nz strong prod p k hp hk
  let M := (f k).factorization p
  let E (i : ℕ) := (Icc 1 M).filter fun j => p ^ j ∣ f i ∧
    ∀ r, 0 < r → r < i → ¬ p ^ j ∣ f r
  have identity (d : ℕ) (hd : 0 < d) (dk : d ∣ k) :
      (∑ i ∈ d.divisors, (E i).card) = ∑ i ∈ d.divisors, (g i).factorization p := by
    have df : f d ∣ f k := by
      apply Nat.gcd_eq_left_iff_dvd.mp
      rw [strong, Nat.gcd_eq_left_iff_dvd.mpr dk]
    have le : (f d).factorization p ≤ M :=
      (Nat.factorization_le_iff_dvd (nz d hd) (nz k hk)).mpr df p
    have gn : ∀ i ∈ d.divisors, g i ≠ 0 :=
      prod_ne_zero_iff.mp (by rw [← prod d hd]; exact nz d hd)
    rw [← Nat.factorization_prod_apply gn, ← prod d hd]
    calc
      _ = ∑ i ∈ d.divisors, ∑ j ∈ Icc 1 M, if p ^ j ∣ f i ∧
          (∀ r, 0 < r → r < i → ¬ p ^ j ∣ f r) then 1 else 0 := by
            apply sum_congr rfl
            intro i _
            rw [sum_boole]
            simp [E]
      _ = ∑ j ∈ Icc 1 M, if p ^ j ∣ f d then 1 else 0 := by
            rw [sum_comm]
            exact sum_congr rfl fun j _ => count_first f strong (p ^ j) d hd
      _ = (f d).factorization p := by
            have eq : (Icc 1 M).filter (fun j => p ^ j ∣ f d) =
                Icc 1 ((f d).factorization p) := by
              ext j
              rw [mem_filter, mem_Icc, mem_Icc, hp.pow_dvd_iff_le_factorization (nz d hd)]
              omega
            rw [sum_boole, eq, Nat.card_Icc]
            simp
  have each : ∀ d, 0 < d → d ∣ k → (E d).card = (g d).factorization p := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd dk
      have h := identity d hd dk
      have mem := Nat.mem_divisors_self d hd.ne'
      rw [← add_sum_erase _ _ mem, ← add_sum_erase _ (fun i => (g i).factorization p) mem] at h
      have rest : (∑ i ∈ d.divisors.erase d, (E i).card) =
          ∑ i ∈ d.divisors.erase d, (g i).factorization p := by
        apply sum_congr rfl
        intro i hi
        obtain ⟨ne, div⟩ := mem_erase.mp hi
        have hdiv := Nat.dvd_of_mem_divisors div
        exact ih i (lt_of_le_of_ne (Nat.le_of_dvd hd hdiv) ne)
          (Nat.pos_of_mem_divisors div) (hdiv.trans dk)
      rw [rest] at h
      exact Nat.add_right_cancel h
  refine ⟨E k, each k hk dvd_rfl, ?_⟩
  intro j
  simp only [E, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1,
    (hp.pow_dvd_iff_le_factorization (nz k hk)).mp h.2.1⟩, h.2⟩⟩

/-- A factor is prime exactly when the corresponding time is the first
hit of just one prime power, with the prime and exponent both specified. -/
theorem singleton_iff (rule : H1) (f g : ℕ → ℕ) (nz : ∀ d, 0 < d → f d ≠ 0)
    (strong : ∀ a b, Nat.gcd (f a) (f b) = f (Nat.gcd a b))
    (prod : ∀ d, 0 < d → f d = ∏ i ∈ d.divisors, g i)
    {k : ℕ} (hk : 0 < k) :
    (g k).Prime ↔ ∃! z : ℕ × ℕ, z.1.Prime ∧ 0 < z.2 ∧ z.1 ^ z.2 ∣ f k ∧
      ∀ i, 0 < i → i < k → ¬ z.1 ^ z.2 ∣ f i := by
  have atp := fun p hp => rule f g nz strong prod p k hp hk
  have gn : g k ≠ 0 := by
    have h := nz k hk
    rw [prod k hk] at h
    exact prod_ne_zero_iff.mp h k (Nat.mem_divisors_self _ hk.ne')
  constructor
  · intro prime
    obtain ⟨E, size, mem⟩ := atp (g k) prime
    rw [prime.factorization_self] at size
    obtain ⟨j, hj⟩ := card_eq_one.mp size
    refine ⟨(g k, j), ⟨prime, (mem j).mp (by simp [hj])⟩, ?_⟩
    rintro ⟨p, r⟩ ⟨hp, hit⟩
    change p.Prime at hp
    by_cases eq : p = g k
    · subst p
      exact Prod.ext rfl (mem_singleton.mp (hj ▸ (mem r).mpr hit : r ∈ ({j} : Finset ℕ)))
    obtain ⟨F, sz, hf⟩ := atp p hp
    rw [prime.factorization, Finsupp.single_apply, if_neg (Ne.symm eq)] at sz
    exact False.elim ((card_pos.mpr ⟨r, (hf r).mpr hit⟩).ne' sz)
  · rintro ⟨⟨p, j⟩, ⟨hp, hit⟩, unique⟩
    change p.Prime at hp
    have eq : g k = p := by
      apply Nat.factorization_inj gn hp.ne_zero
      ext q
      by_cases hq : q.Prime
      · obtain ⟨F, size, mem⟩ := atp q hq
        rw [← size, hp.factorization, Finsupp.single_apply]
        split_ifs with h
        · subst q
          apply card_eq_one.mpr
          refine ⟨j, ?_⟩
          ext r
          rw [mem_singleton]
          exact ⟨fun hr => congrArg Prod.snd (unique (p, r) ⟨hp, (mem r).mp hr⟩),
            fun hr => hr.symm ▸ (mem j).mpr hit⟩
        · apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro r hr
          exact h (congrArg Prod.fst (unique (q, r) ⟨hq, (mem r).mp hr⟩)).symm
      · rw [Nat.factorization_eq_zero_of_not_prime _ hq,
          Nat.factorization_eq_zero_of_not_prime _ hq]
    exact eq.symm ▸ hp

theorem expansion {n : ℕ} (hn : 1 < n) (d : ℕ) (hd : 0 < d) :
    n ^ d - 1 = ∏ i ∈ d.divisors, ((cyclotomic i ℤ).eval (n : ℤ)).natAbs := by
  have val := congrArg (eval (n : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hd ℤ)
  rw [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at val
  change _ = ∏ i ∈ d.divisors, Int.natAbsHom ((cyclotomic i ℤ).eval (n : ℤ))
  rw [← map_prod, val]
  simpa using (Int.natAbs_natCast_sub_natCast_of_ge (show 1 ≤ n ^ d from
    (one_lt_pow₀ hn hd.ne').le)).symm

theorem at_index (rule : H1) {n k : ℕ} (hn : 1 < n) (hk : 0 < k) :
    ((cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime ↔
    ∃! z : ℕ × ℕ, z.1.Prime ∧ 0 < z.2 ∧ z.1 ^ z.2 ∣ n ^ k - 1 ∧
      ∀ i, 0 < i → i < k → ¬ z.1 ^ z.2 ∣ n ^ i - 1 := by
  exact singleton_iff rule (fun d => n ^ d - 1)
    (fun d => ((cyclotomic d ℤ).eval (n : ℤ)).natAbs)
    (fun d hd => (Nat.sub_pos_of_lt (one_lt_pow₀ hn hd.ne')).ne')
    (Nat.pow_sub_one_gcd_pow_sub_one n) (expansion hn) hk

theorem main : H1 → H2 → OMA.R_OeisA117545_conjecture_R1.H2 := by
  intro rule first n hn
  obtain ⟨k, hk, hit⟩ := first n hn
  exact ⟨k, hk, (at_index rule (by omega : 1 < n) hk).mpr hit⟩

theorem necessary (h : OMA.R_OeisA117545_conjecture_R1.H2) : H2 := by
  intro n hn
  obtain ⟨k, hk, prime⟩ := h n hn
  exact ⟨k, hk, (at_index multiplicities (by omega : 1 < n) hk).mp prime⟩

end OMA.R_OeisA117545_conjecture_R1_H2_R3
