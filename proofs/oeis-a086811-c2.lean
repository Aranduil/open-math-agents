import OMAStatements.S_oeis_a086811_c2

/-!
# A086811-C2. An integer computation for the Möller counterexample

By @jorisesch with assistance from OpenAI Codex (GPT-6) and ChatGPT.

The identity twice_b applies for every admissible n and q. It removes q, the
cyclotomic polynomials, and repeated prime factors. We prove correctness of an integer evaluator, then certify its sign at n = 3076.
The eval% terms supply candidate numbers. Each required equality is kernel checked.
-/

namespace Moeller
open Finset

/-! Reindex the divisors by their prime support and the remaining multiplicities. -/

lemma split_primes {n t : ℕ} {s : Finset ℕ}
    (ht : t ≠ 0) (hs : s ⊆ Nat.primesLE n) (h : t.primeFactors ⊆ s) :
    ((∏ p ∈ s, p) * t).primeFactors = s := by
  have hp : ∀ p ∈ s, Nat.Prime p := fun _ hm => Nat.prime_of_mem_primesLE (hs hm)
  have hpos : 0 < ∏ p ∈ s, p := prod_pos fun p hm => (hp p hm).pos
  rw [Nat.primeFactors_mul hpos.ne' ht, Nat.primeFactors_prod hp, union_eq_left.mpr h]

lemma split_divides {n d t : ℕ} (hd : d ∈ (n * primorial n).divisors)
    (he : (∏ p ∈ d.primeFactors, p) * t = d) (hs : d.primeFactors ⊆ Nat.primesLE n) :
    t ∣ n := by
  have hpos := Nat.pos_of_mem_divisors hd
  have htd : t ∣ d := ⟨_, (mul_comm _ t ▸ he).symm⟩
  have hcop : t.Coprime (∏ p ∈ Nat.primesLE n \ d.primeFactors, p) := by
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    obtain ⟨hp, hnd⟩ := mem_sdiff.mp hp
    have hpr := Nat.prime_of_mem_primesLE hp
    exact (hpr.coprime_iff_not_dvd.mpr fun hpt =>
      hnd (hpr.mem_primeFactors (hpt.trans htd) hpos.ne')).symm
  have hr : 0 < ∏ p ∈ d.primeFactors, p :=
    prod_pos fun _ hm => (Nat.prime_of_mem_primeFactors hm).pos
  apply hcop.dvd_of_dvd_mul_right
  apply (mul_dvd_mul_iff_right hr.ne').mp
  rw [mul_comm t, he, mul_assoc, prod_sdiff hs]
  exact Nat.dvd_of_mem_divisors hd

lemma split_exists {n d : ℕ} (hn : 0 < n) (hd : d ∈ (n * primorial n).divisors) :
    ∃ t ∈ n.divisors, ∃ s ∈ (Nat.primesLE n).powerset,
      t.primeFactors ⊆ s ∧ (∏ p ∈ s, p) * t = d := by
  have hnd : n.primeFactors ⊆ Nat.primesLE n := by
    intro p hp
    exact Nat.mem_primesLE.mpr
      ⟨Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp), Nat.prime_of_mem_primeFactors hp⟩
  have hs := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) (Nat.ne_zero_of_mem_divisors hd)
  rw [Nat.primeFactors_mul hn.ne' (primorial_ne_zero n), primeFactors_primorial,
    union_eq_right.mpr hnd] at hs
  obtain ⟨t, ht⟩ := Nat.prod_primeFactors_dvd d
  have htd : t ∣ d := ⟨_, ht.trans (mul_comm _ t)⟩
  exact ⟨t, Nat.mem_divisors.mpr ⟨split_divides hd ht.symm hs, hn.ne'⟩,
    d.primeFactors, mem_powerset.mpr hs,
    Nat.primeFactors_mono htd (Nat.pos_of_mem_divisors hd).ne', ht.symm⟩

lemma split_sum (n : ℕ) (hn : 0 < n) (f : ℕ → ℚ) :
    (∑ d ∈ (n * primorial n).divisors, f d) =
      ∑ t ∈ n.divisors, ∑ s ∈ (Nat.primesLE n).powerset with t.primeFactors ⊆ s,
        f ((∏ p ∈ s, p) * t) := by
  rw [sum_sigma' (σ := fun _ : ℕ => Finset ℕ)]
  symm
  refine sum_bij (fun a _ => (∏ p ∈ a.2, p) * a.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨t,s⟩ ha
    simp only [mem_sigma, mem_filter, mem_powerset] at ha
    apply Nat.mem_divisors.mpr
    refine ⟨?_, mul_ne_zero hn.ne' (primorial_ne_zero n)⟩
    rw [mul_comm n]
    exact Nat.mul_dvd_mul (prod_dvd_prod_of_subset _ _ _ ha.2.1)
      (Nat.dvd_of_mem_divisors ha.1)
  · rintro ⟨t,s⟩ ha ⟨u,r⟩ hb he
    simp only [mem_sigma, mem_filter, mem_powerset] at ha hb
    have heq := congrArg Nat.primeFactors he
    rw [split_primes (Nat.pos_of_mem_divisors ha.1).ne' ha.2.1 ha.2.2,
      split_primes (Nat.pos_of_mem_divisors hb.1).ne' hb.2.1 hb.2.2] at heq
    subst r
    have hp : 0 < ∏ p ∈ s, p :=
      prod_pos fun _ hm => (Nat.prime_of_mem_primesLE (ha.2.1 hm)).pos
    have htu : t = u := Nat.eq_of_mul_eq_mul_left hp he
    subst u
    rfl
  · intro d hd
    obtain ⟨t, ht, s, hs, hts, he⟩ := split_exists hn hd
    exact ⟨⟨t,s⟩, mem_sigma.mpr ⟨ht, mem_filter.mpr ⟨hs, hts⟩⟩, he⟩

end Moeller

namespace Moeller
open Finset Polynomial

lemma lift_cyclotomic {t D : ℕ} (hpos : 0 < t) (hD : ∀ p ∈ t.primeFactors, p ∣ D) :
    cyclotomic (D * t) ℚ = expand ℚ t (cyclotomic D ℚ) := by
  induction t using induction_on_primes with
  | zero => exact (Nat.lt_irrefl _ hpos).elim
  | one => simp
  | prime_mul p a hp ih =>
    have hpD := hD p (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p a, hpos.ne'⟩)
    have ha : 0 < a := Nat.pos_of_mul_pos_left hpos
    have haD : ∀ r ∈ a.primeFactors, r ∣ D := fun r hr =>
      hD r (Nat.primeFactors_mono (dvd_mul_left a p) hpos.ne' hr)
    rw [Polynomial.expand_mul, ← ih ha haD,
      cyclotomic_expand_eq_cyclotomic hp (dvd_mul_of_dvd_left hpD a),
      Nat.mul_right_comm D a p, Nat.mul_assoc]

lemma lift_coeff {n t D : ℕ} (ht : t ∣ n) (hpos : 0 < t) (hD : ∀ p ∈ t.primeFactors, p ∣ D) :
    (cyclotomic (D * t) ℚ).coeff n = (cyclotomic D ℚ).coeff (n / t) := by
  rw [lift_cyclotomic hpos hD, coeff_expand hpos, if_pos ht]

lemma lift_coeff_q {n t D q : ℕ} (ht : t ∣ n) (hpos : 0 < t) (hD : ∀ p ∈ t.primeFactors, p ∣ D) :
    (cyclotomic (D * t * q) ℚ).coeff n = (cyclotomic (D * q) ℚ).coeff (n / t) := by
  rw [Nat.mul_right_comm D t q]
  exact lift_coeff ht hpos (fun p hp => dvd_mul_of_dvd_left (hD p hp) q)

end Moeller

namespace Moeller
open Finset PowerSeries
open Polynomial (cyclotomic)
noncomputable section

def normPhi (d : ℕ) : PowerSeries ℚ :=
  if d = 1 then 1 - X else ↑(cyclotomic d ℚ)

lemma norm_zero (d : ℕ) : constantCoeff (normPhi d) = 1 := by
  unfold normPhi
  split
  · simp
  · rename_i h
    by_cases hd : d = 0
    · simp [hd]
    rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.cyclotomic_coeff_zero ℚ (by omega)]

def phi (d : ℕ) : (PowerSeries ℚ)ˣ :=
  (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (normPhi d)) by
    rw [norm_zero]; exact isUnit_one)).unit

lemma val_phi (d : ℕ) : (phi d).val = normPhi d := by
  exact IsUnit.unit_spec _

def up (p : ℕ) (hp : p ≠ 0) : (PowerSeries ℚ)ˣ →* (PowerSeries ℚ)ˣ :=
  Units.map (expand (R := ℚ) p hp).toMonoidHom

lemma up_val (p : ℕ) (hp : p ≠ 0) (f : (PowerSeries ℚ)ˣ) :
    (up p hp f).val = expand p hp f.val := by
  rfl

lemma expand_poly (p : ℕ) (hp : p ≠ 0) (f : Polynomial ℚ) :
    expand p hp (f : PowerSeries ℚ) = ↑(Polynomial.expand ℚ p f) := by
  ext n
  rw [coeff_expand, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.coeff_expand (Nat.pos_of_ne_zero hp)]

lemma phi_step {d p : ℕ} (hp : p.Prime) (h : ¬p ∣ d) :
    phi (d*p) = up p hp.ne_zero (phi d) / phi d := by
  rw [eq_div_iff_mul_eq']
  apply Units.ext
  rw [Units.val_mul, up_val, val_phi, val_phi]
  have hdp : d * p ≠ 1 := fun hh => hp.not_dvd_one
    (hh ▸ dvd_mul_left p d : p ∣ 1)
  have he := expand_poly p hp.ne_zero (cyclotomic d ℚ)
  rw [Polynomial.cyclotomic_expand_eq_cyclotomic_mul hp h, Polynomial.coe_mul] at he
  unfold normPhi
  rw [if_neg hdp]
  split
  · rename_i hd
    subst d
    rw [Polynomial.cyclotomic_one, Polynomial.coe_sub, Polynomial.coe_X,
      Polynomial.coe_one] at he
    rw [← neg_sub X 1, map_neg, he, mul_neg]
  · exact he.symm

def binomialUnit (k : ℕ) : (PowerSeries ℚ)ˣ :=
  if h : k = 0 then 1 else up k h (phi 1)

lemma binomial_val {k : ℕ} (hk : k ≠ 0) :
    (binomialUnit k).val = 1 - X ^ k := by
  rw [binomialUnit, dif_neg hk, up_val, val_phi, normPhi, if_pos rfl, map_sub,
    map_one, expand_X]

lemma binomial_step {p k : ℕ} (hp : p ≠ 0) (hk : k ≠ 0) :
    binomialUnit (p*k) = up p hp (binomialUnit k) := by
  apply Units.ext
  rw [binomial_val (mul_ne_zero hp hk), up_val, binomial_val hk, map_sub,
    map_one, map_pow, expand_X, pow_mul]

/-- The signed product over subsets of s. Its inverse accounts for the other orientation. -/
def F (s : Finset ℕ) : (PowerSeries ℚ)ˣ :=
  ∏ u ∈ s.powerset, binomialUnit (∏ p ∈ u, p) ^ ((-1 : ℤ) ^ u.card)

lemma F_step {s : Finset ℕ} {p : ℕ} (hs : ∀ a ∈ s, Nat.Prime a)
    (hp : p.Prime) (h : p ∉ s) :
    F (insert p s) = F s / up p hp.ne_zero (F s) := by
  unfold F
  rw [prod_powerset_insert h, div_eq_mul_inv, map_prod, ← prod_inv_distrib]
  congr 1
  apply prod_congr rfl
  intro u hu
  have hu' := mem_powerset.mp hu
  have hpu := notMem_mono hu' h
  have hv : 0 < ∏ a ∈ u, a := prod_pos fun a ha => (hs a (hu' ha)).pos
  rw [prod_insert hpu, card_insert_of_notMem hpu, binomial_step hp.ne_zero hv.ne',
    map_zpow, pow_succ, mul_neg_one, zpow_neg]

lemma outside {s : Finset ℕ} {p : ℕ} (hs : ∀ a ∈ s, Nat.Prime a)
    (hp : p.Prime) (h : p ∉ s) : ¬p ∣ ∏ a ∈ s, a := by
  have hpos : 0 < ∏ a ∈ s, a := prod_pos fun a ha => (hs a ha).pos
  intro hd
  exact h (Nat.primeFactors_prod hs ▸ hp.mem_primeFactors hd hpos.ne')

lemma orientation (s : Finset ℕ) (hs : ∀ a ∈ s, Nat.Prime a) :
    phi (∏ a ∈ s, a) = F s ∨ phi (∏ a ∈ s, a) = (F s)⁻¹ := by
  induction s using Finset.induction_on with
  | empty =>
    left
    apply Units.ext
    simp [F, binomialUnit, up_val, val_phi]
  | @insert p s h ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' : ∀ a ∈ s, Nat.Prime a := fun a ha => hs a (mem_insert_of_mem ha)
    rw [prod_insert h, mul_comm p, phi_step hp (outside hs' hp h), F_step hs' hp h]
    rcases ih hs' with hd | hd
    · right
      rw [hd, inv_div]
    · left
      rw [hd, map_inv, inv_div_inv]

lemma low_mul {j p : ℕ} (hp : p ≠ 0) (hj : j < p) (f g : PowerSeries ℚ)
    (hf : constantCoeff f = 1) :
    coeff j (expand p hp f * g) = coeff j g := by
  rw [coeff_mul, sum_eq_single_of_mem (0, j) (by simp)]
  · simp [coeff_zero_eq_constantCoeff_apply, hf]
  intro a ha hne
  obtain ⟨u,v⟩ := a
  have huv := mem_antidiagonal.mp ha
  change u + v = j at huv
  have hu : u ≠ 0 := by
    intro h
    exact hne (Prod.ext h (show v = j by omega))
  have hnd : ¬ p ∣ u := fun h => (show u < p by omega).not_ge
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hu) h)
  simp [coeff_expand, hnd]

lemma low_partner {j d q : ℕ} (hq : q.Prime) (hj : j < q) (hd : ¬ q ∣ d) :
    (cyclotomic (d*q) ℚ).coeff j = coeff j ((phi d)⁻¹).val := by
  have hne : d*q ≠ 1 := fun h => hq.not_dvd_one (h ▸ dvd_mul_left q d : q ∣ 1)
  have hval : (phi (d*q)).val = ↑(cyclotomic (d*q) ℚ) := by
    rw [val_phi, normPhi, if_neg hne]
  rw [← Polynomial.coeff_coe, ← hval, phi_step hq hd, div_eq_mul_inv, Units.val_mul,
    up_val, val_phi, low_mul _ hj _ _ (norm_zero d)]

lemma paired {j q : ℕ} {s : Finset ℕ} (hs : ∀ a ∈ s, Nat.Prime a)
    (hq : q.Prime) (hnq : q ∉ s) (hj : j < q)
    (he : (∏ a ∈ s, a) = 1 → 2 ≤ j) :
    (cyclotomic (∏ a ∈ s, a) ℚ).coeff j +
    (cyclotomic ((∏ a ∈ s, a)*q) ℚ).coeff j =
    coeff j (F s).val + coeff j ((F s)⁻¹).val := by
  let d := ∏ a ∈ s, a
  have hc : (cyclotomic d ℚ).coeff j = coeff j (phi d).val := by
    rw [val_phi, normPhi]
    split
    · rename_i h
      have := he h
      rw [h, Polynomial.cyclotomic_one]
      simp [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one,
        coeff_X, coeff_one, show 1 ≠ j by omega, show j ≠ 1 by omega, show j ≠ 0 by omega]
    · exact (Polynomial.coeff_coe _ _).symm
  rw [low_partner hq hj (outside hs hq hnq), hc]
  rcases orientation s hs with ho | ho
  · rw [show phi d = F s from ho]
  · rw [show phi d = (F s)⁻¹ from ho, inv_inv, add_comm]

end
end Moeller

namespace Moeller
open Finset PowerSeries
open Polynomial (cyclotomic)
open OMA.S_oeis_a086811_c2
noncomputable section

def row (j : ℕ) (s : Finset ℕ) : ℚ :=
  coeff j (F s).val + coeff j ((F s)⁻¹).val

def weight (n t : ℕ) (s : Finset ℕ) : ℕ :=
  (n / t) * ∏ p ∈ Nat.primesLE n \ s, p

/-- Twice the scaled mean at n, with no dependence on an auxiliary prime. -/
def total (n : ℕ) : ℚ :=
  ∑ t ∈ n.divisors, ∑ s ∈ (Nat.primesLE n).powerset with t.primeFactors ⊆ s,
    (weight n t s : ℚ) * row (n / t) s

/-! Exact averaging of the primes whose products exceed the target degree. -/

def cut (L : ℕ) := Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℚ) ^ (L + 1)})

def reduceUnit (L : ℕ) := Units.map (cut L).toMonoidHom

def shift (p : ℕ) : (PowerSeries ℚ)ˣ →* (PowerSeries ℚ)ˣ :=
  if h : p = 0 then 1 else up p h

lemma coeff_cut {L : ℕ} {a b : PowerSeries ℚ} (h : cut L a = cut L b) :
    coeff L a = coeff L b := by
  unfold cut at h
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  simpa [sub_eq_zero] using h L L.lt_succ_self

lemma F_const {s : Finset ℕ} (hs : ∀ a ∈ s, Nat.Prime a) :
    constantCoeff (F s).val = 1 := by
  rcases orientation s hs with ho | ho
  · rw [← ho, val_phi, norm_zero]
  · have h1 := congrArg (constantCoeff (R := ℚ)) (F s).val_inv
    rw [map_mul, map_one, ← show ((F s)⁻¹).val = (F s).inv from rfl,
      ← ho, val_phi, norm_zero, mul_one] at h1
    exact h1

lemma high_shift {L p : ℕ} (hp : L < p) {s : Finset ℕ} (hs : ∀ a ∈ s, Nat.Prime a) :
    reduceUnit L (shift p (F s)) = 1 := by
  have h0 : p ≠ 0 := by omega
  apply Units.ext
  change cut L (shift p (F s)).val = 1
  rw [shift, dif_neg h0, up_val, ← map_one (cut L)]
  unfold cut
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro i hi
  rw [map_sub, sub_eq_zero, coeff_expand, coeff_one]
  by_cases hi' : i = 0
  · simp [hi', coeff_zero_eq_constantCoeff_apply, F_const hs]
  · rw [if_neg (show ¬ p ∣ i from fun h => (show i < p by omega).not_ge
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hi') h)), if_neg hi']

lemma shift_twice {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (u : (PowerSeries ℚ)ˣ) :
    shift p (shift q u) = shift (p*q) u := by
  apply Units.ext
  simp only [shift, dif_neg hp, dif_neg hq, dif_neg (mul_ne_zero hp hq),
    up_val]
  exact (PowerSeries.expand_mul p hp q hq u.val).symm

lemma add_prime {p : ℕ} {s : Finset ℕ} (hp : p.Prime) (h : p ∉ s)
    (hs : ∀ a ∈ s, Nat.Prime a) :
    F (insert p s) = F s / shift p (F s) := by
  rw [shift, dif_neg hp.ne_zero, F_step hs hp h]

lemma isolated {p L : ℕ} {s t : Finset ℕ} (hp : p.Prime)
    (hs : ∀ a ∈ s, Nat.Prime a) (ht : ∀ a ∈ t, Nat.Prime a)
    (h : ∀ a ∈ t, L < p*a) (hd : Disjoint t s) :
    reduceUnit L (shift p (F (t ∪ s))) = reduceUnit L (shift p (F s)) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hap := ht a (mem_insert_self _ _)
    have ht' : ∀ b ∈ t, Nat.Prime b := fun b hb => ht b (mem_insert_of_mem hb)
    have hd' := disjoint_insert_left.mp hd
    have hts : ∀ b ∈ t ∪ s, Nat.Prime b :=
      fun b hb => (mem_union.mp hb).elim (ht' b) (hs b)
    have hna : a ∉ t ∪ s := fun hm => (mem_union.mp hm).elim ha hd'.1
    rw [insert_union, add_prime hap hna hts, map_div, map_div,
      shift_twice hp.ne_zero hap.ne_zero, high_shift (h a (mem_insert_self _ _)) hts,
      div_one, ih ht' (fun b hb => h b (mem_insert_of_mem hb)) hd'.2]

lemma large_product {L : ℕ} {s t : Finset ℕ} (hs : ∀ a ∈ s, Nat.Prime a)
    (ht : ∀ a ∈ t, Nat.Prime a) (hd : Disjoint t s)
    (h : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → L < a*b) :
    reduceUnit L (F (t ∪ s)) =
      reduceUnit L (F s * ∏ p ∈ t, (shift p (F s))⁻¹) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hap := ht a (mem_insert_self _ _)
    have ht' : ∀ b ∈ t, Nat.Prime b := fun b hb => ht b (mem_insert_of_mem hb)
    have hd' := disjoint_insert_left.mp hd
    have hts : ∀ b ∈ t ∪ s, Nat.Prime b :=
      fun b hb => (mem_union.mp hb).elim (ht' b) (hs b)
    have hna : a ∉ t ∪ s := fun hm => (mem_union.mp hm).elim ha hd'.1
    have hab : ∀ b ∈ t, L < a*b := fun b hb =>
      h a (mem_insert_self _ _) b (mem_insert_of_mem hb) (fun he => ha (he ▸ hb))
    have ih' := ih ht' hd'.2
      (fun b hb c hc => h b (mem_insert_of_mem hb) c (mem_insert_of_mem hc))
    rw [insert_union, add_prime hap hna hts, map_div, ih', isolated hap hs ht' hab hd'.2,
      prod_insert ha, mul_left_comm, mul_comm ((shift a) (F s))⁻¹, map_mul (reduceUnit L) _ ((shift a (F s))⁻¹),
      map_inv,
      div_eq_mul_inv]

lemma signed_product {L : ℕ} {s t : Finset ℕ} (hs : ∀ a ∈ s, Nat.Prime a)
    (ht : ∀ a ∈ t, Nat.Prime a) (hd : Disjoint t s)
    (h : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → L < a*b) (z : ℤ) :
    cut L (F (t ∪ s) ^ z).val =
    cut L ((F s ^ z).val * ∏ p ∈ t, (shift p (F s) ^ (-z)).val) := by
  have hh := congrArg (fun v => v ^ z) (large_product hs ht hd h)
  simp only [← map_zpow (reduceUnit L), mul_zpow, ← prod_zpow, inv_zpow, ← zpow_neg] at hh
  have eqv := congrArg Units.val hh
  change cut L (F (t ∪ s) ^ z).val =
    cut L ((F s ^ z) * ∏ p ∈ t, (shift p (F s)) ^ (-z)).val at eqv
  rw [Units.val_mul, Units.coe_prod] at eqv
  exact eqv

theorem grouped {L : ℕ} {s u : Finset ℕ} (hs : ∀ a ∈ s, Nat.Prime a)
    (hu : ∀ a ∈ u, Nat.Prime a) (hd : Disjoint u s)
    (h : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → L < a*b) (z : ℤ) (skipCost : ℕ → ℕ) :
    coeff L ((F s ^ z).val *
      ∏ p ∈ u, ((shift p (F s) ^ (-z)).val + (skipCost p : PowerSeries ℚ))) =
    coeff L (∑ t ∈ u.powerset, (F (t ∪ s) ^ z).val *
      ∏ p ∈ u \ t, (skipCost p : PowerSeries ℚ)) := by
  apply coeff_cut
  rw [prod_add, mul_sum, map_sum, map_sum]
  apply sum_congr rfl
  intro t ht
  have hsub := mem_powerset.mp ht
  have hd' := Disjoint.mono_left hsub hd
  have ht' : ∀ p ∈ t, Nat.Prime p := fun p hp => hu p (hsub hp)
  have he := signed_product hs ht' hd'
    (fun a ha b hb => h a (hsub ha) b (hsub hb)) z
  rw [← mul_assoc, map_mul, map_mul (cut L) (F (t ∪ s) ^ z).val, he]

lemma weight_mul {n t : ℕ} {s : Finset ℕ} (ht : t ∣ n) (hs : s ⊆ Nat.primesLE n) :
    weight n t s * ((∏ a ∈ s, a) * t) = M n := by
  unfold weight M
  rw [← mul_assoc, mul_assoc (n/t), prod_sdiff hs, mul_right_comm, Nat.div_mul_cancel ht]
  rfl

lemma pair_lift {n t q : ℕ} {s : Finset ℕ}
    (hn : 2 ≤ n) (hq : q.Prime) (h : n < q)
    (ht : t ∈ n.divisors) (hs : s ⊆ Nat.primesLE n) (hs' : t.primeFactors ⊆ s) :
    (cyclotomic ((∏ p ∈ s, p)*t) ℚ).coeff n +
    (cyclotomic ((∏ p ∈ s, p)*t*q) ℚ).coeff n = row (n / t) s := by
  have hp : ∀ a ∈ s, Nat.Prime a := fun _ ha => Nat.prime_of_mem_primesLE (hs ha)
  have hq' : q ∉ s := fun ha => h.not_ge (Nat.le_of_mem_primesLE (hs ha))
  have ht' := Nat.pos_of_mem_divisors ht
  have hd := Nat.dvd_of_mem_divisors ht
  have hD : ∀ p ∈ t.primeFactors, p ∣ ∏ a ∈ s, a :=
    fun p ha => Finset.dvd_prod_of_mem (fun i => i) (hs' ha)
  rw [lift_coeff hd ht' hD, lift_coeff_q hd ht' hD]
  apply paired hp hq hq' (lt_of_le_of_lt (Nat.div_le_self _ _) h)
  intro he
  have hsmall : t ≤ 1 := by
    by_contra! hl
    obtain ⟨p, hpt⟩ := Nat.nonempty_primeFactors.mpr hl
    exact (Nat.prime_of_mem_primeFactors hpt).not_dvd_one (he ▸ hD p hpt)
  rw [show t = 1 by omega, Nat.div_one]
  exact hn

lemma weighted {m d w : ℕ} (a : ℚ) (hm : w*d = m) (hd : 0 < d) :
    2 * (m : ℚ) * (a / (2 * (d : ℚ))) = (w : ℚ) * a := by
  subst m
  have h : 2 * (d : ℚ) ≠ 0 := by positivity
  rw [Nat.cast_mul, show 2 * ((w : ℚ) * d) = w * (2 * (d : ℚ)) by ring,
    mul_assoc, mul_div_cancel₀ a h]

theorem twice_b {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (h : n < q) :
    2 * b n q = total n := by
  rw [b, ← mul_assoc, M, split_sum n (by omega), total, mul_sum]
  apply sum_congr rfl
  intro t ht
  rw [mul_sum]
  apply sum_congr rfl
  intro s hmem
  obtain ⟨hs, hs'⟩ := mem_filter.mp hmem
  have hsub := mem_powerset.mp hs
  have hp : 0 < ∏ p ∈ s, p :=
    prod_pos fun _ ha => (Nat.prime_of_mem_primesLE (hsub ha)).pos
  rw [pair_lift hn hq h ht hsub hs']
  exact weighted _ (weight_mul (Nat.dvd_of_mem_divisors ht) hsub)
    (Nat.mul_pos hp (Nat.pos_of_mem_divisors ht))

theorem negative_iff {q : ℕ} (hq : q.Prime) (h : 3076 < q) :
    b 3076 q < 0 ↔ total 3076 < 0 := by
  rw [← twice_b (by decide : 2 ≤ 3076) hq h]
  constructor <;> intro h₁ <;> linarith

/-- A certificate for the finite sign would refute the exact upstream proposition. -/
theorem refute_of_negative (h : total 3076 < 0) :
    ¬ (type_of% @OMA.S_oeis_a086811_c2.main) := by
  intro proposed
  have hq : Nat.Prime 3079 := by norm_num
  exact ((negative_iff hq (by decide)).mpr h).not_ge
    (proposed 3076 3079 (by decide) hq (by decide))

/-! A smaller finite expression. Only subsets of primes with square at most L are enumerated. -/

def cost (t p : ℕ) : ℕ := if p ∈ t.primeFactors then 0 else p

def part (L t : ℕ) (s u : Finset ℕ) (z : ℤ) : ℚ :=
  coeff L ((F s ^ z).val *
    ∏ p ∈ u, ((shift p (F s) ^ (-z)).val + (cost t p : PowerSeries ℚ)))

def compressed (L t : ℕ) (a u : Finset ℕ) : ℚ :=
  ∑ s ∈ a.powerset, (↑L * (∏ p ∈ a \ s, (cost t p : ℚ))) *
    (part L t s u 1 + part L t s u (-1))

def scan (n : ℕ) : ℚ :=
  ∑ t ∈ n.divisors,
    let u := (Nat.primesLE n).filter (fun p => n / t < p*p)
    compressed (n / t) t (Nat.primesLE n \ u) u

lemma split_subsets {a u : Finset ℕ} (hd : Disjoint u a) (g : Finset ℕ → ℚ) :
    (∑ r ∈ (u ∪ a).powerset, g r) = ∑ s ∈ a.powerset, ∑ v ∈ u.powerset, g (v ∪ s) := by
  rw [← sum_product a.powerset u.powerset (fun x => g (x.2 ∪ x.1))]
  symm
  refine sum_bij' (fun x _ => x.2 ∪ x.1) (fun r _ => (r ∩ a, r ∩ u))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    simp only [mem_product, mem_powerset] at hx
    exact mem_powerset.mpr (union_subset_union hx.2 hx.1)
  · intro r _
    simp [inter_subset_right]
  · rintro ⟨s,v⟩ h
    simp only [mem_product, mem_powerset] at h
    have h₁ := disjoint_left.mp hd
    apply Prod.ext <;> ext p <;> simp only [mem_inter, mem_union] <;> grind
  · intro r hr
    have hr' := mem_powerset.mp hr
    ext p
    simp only [mem_inter, mem_union]
    have aux : p ∈ r → p ∈ u ∪ a := fun hp => hr' hp
    simp only [mem_union] at aux
    tauto

lemma split_cost {a u v s : Finset ℕ} (hd : Disjoint u a) (hs : s ⊆ a) (hv : v ⊆ u)
    (t : ℕ) : (∏ p ∈ (u ∪ a) \ (v ∪ s), (cost t p : ℚ)) =
      (∏ p ∈ u \ v, (cost t p : ℚ)) * ∏ p ∈ a \ s, (cost t p : ℚ) := by
  have h : (u ∪ a) \ (v ∪ s) = (u \ v) ∪ (a \ s) := by
    have h₁ := disjoint_left.mp hd
    ext p
    simp only [mem_sdiff, mem_union]
    grind
  rw [h, prod_union (Disjoint.mono sdiff_subset sdiff_subset hd)]

lemma forced {P : Finset ℕ} {t : ℕ} (h : t.primeFactors ⊆ P) (s : Finset ℕ) :
    (∏ p ∈ P \ s, (cost t p : ℚ)) =
      if t.primeFactors ⊆ s then ((∏ p ∈ P \ s, p : ℕ) : ℚ) else 0 := by
  split
  · rename_i hsub
    rw [Nat.cast_prod]
    apply prod_congr rfl
    intro p hp
    rw [cost, if_neg (show p ∉ t.primeFactors from
      fun ha => (mem_sdiff.mp hp).2 (hsub ha))]
  · rename_i hsub
    obtain ⟨p, hpt, hn⟩ := Finset.not_subset.mp hsub
    exact prod_eq_zero (mem_sdiff.mpr ⟨h hpt, hn⟩) (by simp [cost, hpt])

lemma const_coeff_product (j : ℕ) (f : PowerSeries ℚ) (v : Finset ℕ) (t : ℕ) :
    coeff j (f * ∏ p ∈ v, (cost t p : PowerSeries ℚ)) =
      coeff j f * ∏ p ∈ v, (cost t p : ℚ) := by
  have h : (∏ p ∈ v, (cost t p : PowerSeries ℚ)) =
      C (∏ p ∈ v, (cost t p : ℚ)) := by rw [map_prod]; simp
  rw [h, coeff_mul_C]

lemma part_sum {L : ℕ} {s u : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (hu : ∀ p ∈ u, Nat.Prime p) (hd : Disjoint u s)
    (h : ∀ p ∈ u, L < p*p) (t : ℕ) :
    part L t s u 1 + part L t s u (-1) =
      ∑ v ∈ u.powerset, row L (v ∪ s) * ∏ p ∈ u \ v, (cost t p : ℚ) := by
  have hpq : ∀ p ∈ u, ∀ q ∈ u, p ≠ q → L < p*q := by
    intro p hp q hq _
    rcases le_total p q with hh | hh
    · exact lt_of_lt_of_le (h p hp) (Nat.mul_le_mul_left p hh)
    · exact lt_of_lt_of_le (h q hq) (Nat.mul_le_mul_right q hh)
  unfold part
  rw [grouped hs hu hd hpq, grouped hs hu hd hpq, map_sum, map_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [const_coeff_product, const_coeff_product, ← add_mul]
  simp [row]

lemma compressed_eq {L t : ℕ} {a u : Finset ℕ} (ha : ∀ p ∈ a, Nat.Prime p)
    (hu : ∀ p ∈ u, Nat.Prime p) (hd : Disjoint u a)
    (h : ∀ p ∈ u, L < p*p) :
    compressed L t a u =
      ∑ r ∈ (u ∪ a).powerset, (↑L * (∏ p ∈ (u ∪ a) \ r, (cost t p : ℚ))) * row L r := by
  rw [split_subsets hd, compressed]
  apply sum_congr rfl
  intro s hs
  have hs' := mem_powerset.mp hs
  have hp : ∀ p ∈ s, Nat.Prime p := fun p hp => ha p (hs' hp)
  rw [part_sum hp hu (Disjoint.mono_right hs' hd) h, mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [split_cost hd hs' (mem_powerset.mp hv)]
  ring

lemma all_choices {n t : ℕ} (ht : t ∈ n.divisors) :
    (∑ s ∈ (Nat.primesLE n).powerset, (↑(n / t) * (∏ p ∈ Nat.primesLE n \ s,
      (cost t p : ℚ))) * row (n / t) s) =
    ∑ s ∈ (Nat.primesLE n).powerset with t.primeFactors ⊆ s,
      (weight n t s : ℚ) * row (n / t) s := by
  have h : t.primeFactors ⊆ Nat.primesLE n := by
    intro p hp
    have hpn := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors ht)
    exact Nat.mem_primesLE.mpr
      ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors ht)) hpn,
        Nat.prime_of_mem_primeFactors hp⟩
  rw [sum_filter]
  apply sum_congr rfl
  intro s _
  rw [forced h]
  split <;> simp [weight]

theorem scan_eq_total (n : ℕ) : scan n = total n := by
  unfold scan total
  apply sum_congr rfl
  intro t ht
  let u := (Nat.primesLE n).filter (fun p => n / t < p*p)
  have hsub : u ⊆ Nat.primesLE n := filter_subset _ _
  have hu : ∀ p ∈ u, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primesLE (hsub hp)
  have ha : ∀ p ∈ Nat.primesLE n \ u, Nat.Prime p := fun _ hp =>
    Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have hh : ∀ p ∈ u, n / t < p*p := fun _ hp => (mem_filter.mp hp).2
  rw [compressed_eq ha hu disjoint_sdiff hh, union_sdiff_of_subset hsub, all_choices ht]

theorem twice_b_scan {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (h : n < q) :
    2 * b n q = scan n := by
  rw [scan_eq_total, twice_b hn hq h]

/-- The remaining hypothesis concerns just the compressed finite calculation. -/
theorem refute_of_scan (h : scan 3076 < 0) :
    ¬ (type_of% @OMA.S_oeis_a086811_c2.main) := by
  rw [scan_eq_total] at h
  exact refute_of_negative h

end
end Moeller

/-! ## Pairing supports that differ by 2 -/

namespace Moeller
open Finset PowerSeries
noncomputable section

/-- Substitute -X for X, preserving units and their inverses. -/
def negateX : (PowerSeries ℚ)ˣ →* (PowerSeries ℚ)ˣ :=
  Units.map (rescale (-1 : ℚ)).toMonoidHom

lemma negateX_val (u : (PowerSeries ℚ)ˣ) :
    (negateX u).val = rescale (-1 : ℚ) u.val := rfl

lemma parity_binomial {k : ℕ} (hk : Odd k) :
    up 2 (by decide) (binomialUnit k) = binomialUnit k * negateX (binomialUnit k) := by
  have hk0 : k ≠ 0 := fun h => Nat.not_even_iff_odd.mpr hk (h.symm ▸ Even.zero)
  apply Units.ext
  rw [up_val, Units.val_mul, negateX_val, binomial_val hk0, map_sub, map_sub,
    map_one, map_one, map_pow, map_pow, expand_X, rescale_neg_one_X, hk.neg_pow]
  ring

lemma parity_expand {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (h2 : 2 ∉ s) :
    up 2 (by decide) (F s) = F s * negateX (F s) := by
  unfold F
  rw [map_prod, map_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro u hu
  have hsub := mem_powerset.mp hu
  have hodd : Odd (∏ p ∈ u, p) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact outside (fun p hp => hs p (hsub hp)) Nat.prime_two (notMem_mono hsub h2)
  rw [map_zpow, map_zpow, parity_binomial hodd, mul_zpow]

lemma parity_F {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (h2 : 2 ∉ s) :
    F (insert 2 s) = (negateX (F s))⁻¹ := by
  rw [F_step hs Nat.prime_two h2, parity_expand hs h2, div_mul_cancel_left]

lemma row_insert_two {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (h2 : 2 ∉ s) (j : ℕ) :
    row j (insert 2 s) = (-1:ℚ)^j * row j s := by
  rw [row, parity_F hs h2, inv_inv, ← map_inv, negateX_val, negateX_val,
    coeff_rescale, coeff_rescale, row, mul_add, add_comm]

end
end Moeller

/-! ## The coefficients in degrees 1, 2 and 4 -/

namespace Moeller
open Finset PowerSeries

lemma first_shift {p : ℕ} (hp : p.Prime) (f : PowerSeries ℚ) (h : coeff 1 f = -1) :
    coeff 1 (expand p hp.ne_zero f) = 0 ∧
    coeff 2 (expand p hp.ne_zero f) = (if p = 2 then -1 else 0) ∧
    coeff 3 (expand p hp.ne_zero f) = (if p = 3 then -1 else 0) := by
  refine ⟨coeff_expand_of_not_dvd p hp.ne_zero f hp.not_dvd_one, ?_, ?_⟩
  · simp only [coeff_expand, Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
    split_ifs with h2
    · subst p
      exact h
    · rfl
  · simp only [coeff_expand, Nat.prime_dvd_prime_iff_eq hp Nat.prime_three]
    split_ifs with h3
    · subst p
      exact h
    · rfl

lemma first_step {p : ℕ} {s : Finset ℕ} (hp : p.Prime) (h : p ∉ s)
    (hs : ∀ a ∈ s, Nat.Prime a) (hf : coeff 1 (F s).val = -1) :
    coeff 1 (F (insert p s)).val = -1 ∧
    coeff 2 (F (insert p s)).val = coeff 2 (F s).val + (if p = 2 then 1 else 0) ∧
    coeff 3 (F (insert p s)).val = coeff 3 (F s).val +
      (if p = 3 then 1 else 0) - (if p = 2 then 1 else 0) := by
  have hs' : ∀ a ∈ insert p s, Nat.Prime a := by simpa using And.intro hp hs
  have he : (F (insert p s)).val * expand p hp.ne_zero (F s).val = (F s).val := by
    rw [F_step hs hp h, ← up_val, ← Units.val_mul, div_mul_cancel]
  obtain ⟨e1, e2, e3⟩ := first_shift hp _ hf
  have c (i : ℕ) := congrArg (coeff i) he
  have c1 := c 1
  have c2 := c 2
  have c3 := c 3
  norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ, coeff_zero_eq_constantCoeff_apply, F_const hs, F_const hs',
    e1, e2, e3, hf] at c1 c2 c3
  rw [c1] at c3
  refine ⟨c1, ?_, ?_⟩ <;> split_ifs at * <;> linarith

lemma first_three (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    coeff 1 (F s).val = -1 ∧
    coeff 2 (F s).val = (if 2 ∈ s then 1 else 0) ∧
    coeff 3 (F s).val = (if 3 ∈ s then 1 else 0) - (if 2 ∈ s then 1 else 0) := by
  induction s using Finset.induction_on with
  | empty =>
    norm_num [F, binomialUnit, up_val, val_phi, normPhi, coeff_X, coeff_one]
  | @insert p s h ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' : ∀ a ∈ s, Nat.Prime a := fun a ha => hs a (mem_insert_of_mem ha)
    obtain ⟨f1, f2, f3⟩ := ih hs'
    obtain ⟨g1, g2, g3⟩ := first_step hp h hs' f1
    have step (q : ℕ) : (if q ∈ insert p s then (1 : ℚ) else 0) =
        (if q ∈ s then 1 else 0) + (if p = q then 1 else 0) := by
      by_cases e : p = q
      · subst p
        simp [h]
      · simp [e, Ne.symm e]
    rw [g1, g2, g3, f2, f3, step 2, step 3]
    exact ⟨rfl, rfl, by ring⟩

lemma small_rows (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    row 1 s = 0 ∧ row 2 s = 1 ∧ row 4 s = (if 3 ∈ s then -1 else 1) := by
  have he : (F s).val * ((F s)⁻¹).val = 1 := (F s).val_inv
  have hc := congrArg (constantCoeff (R := ℚ)) he
  rw [map_mul, F_const hs, one_mul, map_one] at hc
  have c (i : ℕ) := congrArg (coeff i) he
  have c1 := c 1
  have c2 := c 2
  have c3 := c 3
  have c4 := c 4
  obtain ⟨f1, f2, f3⟩ := first_three s hs
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at c1 c2 c3 c4
  norm_num [sum_range_succ, coeff_zero_eq_constantCoeff_apply, F_const hs, hc,
    coeff_one, f1, f2, f3] at c1 c2 c3 c4
  unfold row
  rw [f1, f2]
  split_ifs at * <;> norm_num at * <;> exact ⟨by linarith, by linarith, by linarith⟩

lemma row_one (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) : row 1 s = 0 := by
  exact (small_rows s hs).1

lemma row_two (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) : row 2 s = 1 := by
  exact (small_rows s hs).2.1

lemma row_four (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    row 4 s = if 3 ∈ s then -1 else 1 := by
  exact (small_rows s hs).2.2

end Moeller

/-! ## Closed forms for the three small degrees -/

namespace Moeller
open Finset
noncomputable section

/-- The contribution to twice the scaled mean from a fixed divisor. -/
def piece (n t : ℕ) : ℚ :=
  ∑ s ∈ (Nat.primesLE n).powerset with t.primeFactors ⊆ s,
    (weight n t s : ℚ) * row (n / t) s

def W : ℚ := ∏ p ∈ Nat.primesLE 3076 \ {2, 3, 769}, ((p : ℚ) + 1)

lemma piece_product {n t : ℕ} (ht : t ∈ n.divisors) (g : ℕ → ℚ)
    (h : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) → row (n / t) s = ∏ p ∈ s, g p) :
    piece n t = ↑(n / t) * ∏ p ∈ Nat.primesLE n, (g p + (cost t p : ℚ)) := by
  rw [piece, ← all_choices ht, prod_add g (fun p => (cost t p : ℚ)), mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [h s (fun _ hp => Nat.prime_of_mem_primesLE (mem_powerset.mp hs hp))]
  ring

lemma tail_product (g : ℕ → ℚ) (h : ∀ p : ℕ, p ∉ ({2, 3, 769} : Finset ℕ) → g p = p + 1) :
    (∏ p ∈ Nat.primesLE 3076, g p) = W * (g 2 * (g 3 * g 769)) := by
  have hs : ({2, 3, 769} : Finset ℕ) ⊆ Nat.primesLE 3076 := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> rw [Nat.mem_primesLE] <;> norm_num
  have hw : (∏ p ∈ Nat.primesLE 3076 \ {2, 3, 769}, g p) = W :=
    prod_congr rfl fun p hp => h p (mem_sdiff.mp hp).2
  rw [← prod_sdiff hs, hw, prod_insert (by decide), prod_insert (by decide), prod_singleton]

lemma piece_769 (h4 : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
    row 4 s = if 3 ∈ s then -1 else 1) : piece 3076 769 = 24 * W := by
  have ht : 769 ∈ Nat.divisors 3076 := Nat.mem_divisors.mpr (by decide)
  have hf : Nat.primeFactors 769 = {769} := (show Nat.Prime 769 by norm_num).primeFactors
  have hg : ∀ p : ℕ, p ∉ ({2, 3, 769} : Finset ℕ) →
      (if p = 3 then (-1 : ℚ) else 1) + (cost 769 p : ℚ) = p + 1 := by
    intro p hp
    simp only [mem_insert, mem_singleton, not_or] at hp
    simp [cost, hf, hp.2.1, hp.2.2, add_comm]
  rw [piece_product ht (fun p => if p = 3 then -1 else 1)]
  · rw [tail_product _ hg]
    norm_num [cost, hf]
    ring
  · intro s hs
    rw [show (3076 : ℕ) / 769 = 4 by decide, h4 s hs]
    exact (prod_ite_eq' s 3 (fun _ => (-1 : ℚ))).symm

lemma piece_1538 (h2 : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) → row 2 s = 1) :
    piece 3076 1538 = 8 * W := by
  have ht : 1538 ∈ Nat.divisors 3076 := Nat.mem_divisors.mpr (by decide)
  have hf : Nat.primeFactors 1538 = {2, 769} := by
    rw [show (1538 : ℕ) = 2 * 769 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors, (show Nat.Prime 769 by norm_num).primeFactors]
    rfl
  have hg : ∀ p : ℕ, p ∉ ({2, 3, 769} : Finset ℕ) →
      1 + (cost 1538 p : ℚ) = p + 1 := by
    intro p hp
    simp only [mem_insert, mem_singleton, not_or] at hp
    simp [cost, hf, hp.1, hp.2.2, add_comm]
  rw [piece_product ht (fun _ => 1)]
  · rw [tail_product _ hg]
    norm_num [cost, hf]
    ring
  · intro s hs
    rw [show (3076 : ℕ) / 1538 = 2 by decide, h2 s hs, prod_const_one]

lemma piece_3076 (h1 : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) → row 1 s = 0) :
    piece 3076 3076 = 0 := by
  unfold piece
  refine sum_eq_zero fun s hs => ?_
  have hp : ∀ p ∈ s, Nat.Prime p := fun _ h =>
    Nat.prime_of_mem_primesLE (mem_powerset.mp (mem_filter.mp hs).1 h)
  rw [show (3076 : ℕ) / 3076 = 1 by decide, h1 s hp, mul_zero]

end
end Moeller

/-! ## Exact splitting of 2 b(3076, q) and sufficient bounds -/

namespace Moeller
open Finset OMA.S_oeis_a086811_c2
noncomputable section

def oddPrimes (n : ℕ) := (Nat.primesLE n).erase 2

def score (P : Finset ℕ) (L : ℕ) : ℚ :=
  ∑ s ∈ P.powerset, (∏ p ∈ P \ s, (p : ℚ)) * row L s

def A (L : ℕ) := score (oddPrimes 3076) L

lemma divs_3076 : Nat.divisors 3076 = {1, 2, 4, 769, 1538, 3076} := by
  have hp : Nat.Prime 769 := by norm_num
  rw [show 3076 = 2 ^ 2 * 769 by decide, Nat.divisors_mul, Nat.prime_two.divisors_sq, hp.divisors]
  decide

lemma total_six : total 3076 = piece 3076 1 + piece 3076 2 + piece 3076 4 + 32 * W := by
  change (∑ t ∈ Nat.divisors 3076, piece 3076 t) = _
  rw [divs_3076, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton,
    piece_769 row_four, piece_1538 row_two, piece_3076 row_one]
  ring

lemma omit_prime_prod {s P : Finset ℕ} {t : ℕ} (ht : t.primeFactors ⊆ {2}) (h : 2 ∉ P) :
    (∏ p ∈ P \ s, (cost t p : ℚ)) = ∏ p ∈ P \ s, (p : ℚ) := by
  refine prod_congr rfl fun p hp => ?_
  have hpt : p ∉ t.primeFactors := fun hm =>
    h ((mem_singleton.mp (ht hm)) ▸ (mem_sdiff.mp hp).1)
  rw [cost, if_neg hpt]

lemma piece_odd {t : ℕ} (ht : t ∈ (3076 : ℕ).divisors) (ht' : t.primeFactors ⊆ {2}) :
    piece 3076 t = (↑(3076 / t : ℕ) * ((cost t 2 : ℚ) + (-1)^(3076 / t))) * A (3076 / t) := by
  have hp : 2 ∈ Nat.primesLE 3076 := Nat.mem_primesLE.mpr ⟨by decide, Nat.prime_two⟩
  have hn : 2 ∉ oddPrimes 3076 := notMem_erase _ _
  have he : Nat.primesLE 3076 = insert 2 (oddPrimes 3076) := (insert_erase hp).symm
  rw [piece, ← all_choices ht, he, sum_powerset_insert hn, ← sum_add_distrib, A, score, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hsub := mem_powerset.mp hs
  have hns := notMem_mono hsub hn
  have hpr : ∀ p ∈ s, Nat.Prime p :=
    fun _ h => Nat.prime_of_mem_primesLE (mem_erase.mp (hsub h)).2
  have hnd : 2 ∉ oddPrimes 3076 \ s := notMem_mono sdiff_subset hn
  rw [insert_sdiff_of_notMem _ hns, prod_insert hnd, insert_sdiff_insert,
    sdiff_insert_of_notMem hn, omit_prime_prod ht' hn, row_insert_two hpr hns]
  ring

lemma piece_one : piece 3076 1 = 9228 * A 3076 := by
  rw [piece_odd (by rw [divs_3076]; decide) (by simp)]
  norm_num [cost]

lemma piece_two : piece 3076 2 = 1538 * A 1538 := by
  rw [piece_odd (by rw [divs_3076]; decide) (by rw [Nat.prime_two.primeFactors])]
  norm_num [cost, Nat.prime_two.primeFactors]

lemma piece_four : piece 3076 4 = -769 * A 769 := by
  have hf : Nat.primeFactors 4 = {2} :=
    Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) Nat.prime_two
  rw [piece_odd (by rw [divs_3076]; decide) (by rw [hf])]
  norm_num [cost, hf]

theorem total_odd :
    total 3076 = 769 * (12 * A 3076 + 2 * A 1538 - A 769) + 32 * W := by
  rw [total_six, piece_one, piece_two, piece_four]
  ring

lemma W_pos : 0 < W := by
  exact prod_pos (fun _ _ => by positivity)

theorem sign_of_bounds (ha : A 3076 ≤ -72 * W) (hb : A 1538 ≤ 576 * W)
    (hc : 384 * W ≤ A 769) : total 3076 < 0 := by
  rw [total_odd]
  have h : 769 * (12 * A 3076 + 2 * A 1538 - A 769) + 32 * W ≤ -73792 * W := by
    linarith only [ha, hb, hc]
  exact lt_of_le_of_lt h (mul_neg_of_neg_of_pos (by norm_num) W_pos)

theorem refute_of_three_bounds (ha : A 3076 ≤ -72 * W) (hb : A 1538 ≤ 576 * W)
    (hc : 384 * W ≤ A 769) : ¬ (type_of% @OMA.S_oeis_a086811_c2.main) := by
  exact refute_of_negative (sign_of_bounds ha hb hc)

end
end Moeller

/-! ## Ordering prime sets for kernel evaluation -/

namespace Moeller

/-- Structural insertion sort keeps concrete coefficient tests reducible in the kernel. -/
def ordered (s : Finset ℕ) : List ℕ :=
  Quot.liftOn s.val (List.insertionSort (· ≤ ·)) (by
    intro a b h
    exact ((List.perm_insertionSort _ a).trans
      (h.trans (List.perm_insertionSort _ b).symm)).eq_of_pairwise'
        (List.pairwise_insertionSort _ a) (List.pairwise_insertionSort _ b))

lemma ordered_eq (s : Finset ℕ) : ordered s = s.sort (· ≤ ·) := by
  obtain ⟨m, h⟩ := s
  induction m using Quot.inductionOn with
  | _ l => exact (List.mergeSort_eq_insertionSort (· ≤ ·) l).symm

end Moeller

/-! ## Enumerating finite prime supports -/

namespace Moeller
open Finset

/-- Executable enumeration of the subsets of a finite set of primes. -/
def supports (s : Finset ℕ) : List (Finset ℕ) :=
  (ordered s).sublists.map List.toFinset

lemma supports_set (s : Finset ℕ) : (supports s).toFinset = s.powerset := by
  ext t
  rw [List.mem_toFinset, supports, ordered_eq, List.mem_map, mem_powerset]
  constructor
  · rintro ⟨l, hl, rfl⟩ p hp
    exact (s.mem_sort (· ≤ ·)).mp ((List.mem_sublists.mp hl).subset (List.mem_toFinset.mp hp))
  · intro ht
    refine ⟨(s.sort (· ≤ ·)).filter (fun p => p ∈ t),
      List.mem_sublists.mpr (List.filter_sublist), ?_⟩
    ext p
    simp only [List.mem_toFinset, List.mem_filter, mem_sort, decide_eq_true_eq]
    exact ⟨And.right, fun hp => ⟨ht hp, hp⟩⟩

lemma supports_nd (s : Finset ℕ) : (supports s).Nodup := by
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (supports s : Multiset (Finset ℕ)))).mp
  change (supports s).toFinset.card = (supports s).length
  rw [supports_set, card_powerset, supports, ordered_eq, List.length_map, List.length_sublists, length_sort]

end Moeller

/-! ## Integer coefficient arithmetic -/

namespace Moeller
open Finset PowerSeries

def conv (a b : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (j+1), a i * b (j-i)

def convProd {ι : Type} (f : ι → ℕ → ℤ) : List ι → ℕ → ℤ
  | [] => fun j => if j = 0 then 1 else 0
  | i :: is => conv (f i) (convProd f is)

lemma conv_spec {a b : ℕ → ℤ} {A B : PowerSeries ℚ}
    (ha : ∀ j, (a j : ℚ) = coeff j A) (hb : ∀ j, (b j : ℚ) = coeff j B) (j : ℕ) :
    (conv a b j : ℚ) = coeff j (A * B) := by
  simp only [conv, Int.cast_sum, Int.cast_mul, ha, hb, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma convProd_spec {ι : Type} [DecidableEq ι] {l : List ι} (hl : l.Nodup)
    (f : ι → ℕ → ℤ) (g : ι → PowerSeries ℚ)
    (h : ∀ i ∈ l.toFinset, ∀ j, (f i j : ℚ) = coeff j (g i)) (j : ℕ) :
    (convProd f l j : ℚ) = coeff j (∏ i ∈ l.toFinset, g i) := by
  induction l generalizing j with
  | nil => simp [convProd, coeff_one, apply_ite]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons] at h ⊢
    rw [prod_insert (by simpa using hi), convProd]
    exact conv_spec (h i (mem_insert_self _ _))
      (ih hl (fun k hk => h k (mem_insert_of_mem hk))) j

end Moeller

/-! ## The two binomial orientations -/

namespace Moeller
open PowerSeries

/-- Coefficients of a signed binomial factor for exponents 1 and -1. -/
def binAt (m : ℕ) (z : ℤ) (j : ℕ) : ℤ :=
  if z = 1 then (if j = 0 then 1 else 0) - (if j = m then 1 else 0)
  else if m ∣ j then 1 else 0

lemma binAt_zero_high {m : ℕ} {z : ℤ} {j : ℕ} (h : j < m) :
    binAt m z j = if j = 0 then 1 else 0 := by
  have hd : m ∣ j ↔ j = 0 := by
    constructor
    · exact fun d => by_contra fun hn => h.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) d)
    · exact fun e => e.symm ▸ dvd_zero m
  simp [binAt, h.ne, hd]

lemma coeff_phi_one_inv (j : ℕ) :
    coeff j ((phi 1)⁻¹).val = 1 := by
  have h : ((phi 1)⁻¹).val * (phi 1).val = 1 := (phi 1).inv_val
  rw [val_phi, normPhi, if_pos rfl, mul_sub, mul_one] at h
  induction j with
  | zero =>
    have e := congrArg (coeff 0) h
    rw [map_sub, coeff_zero_mul_X, sub_zero, coeff_one, if_pos rfl] at e
    exact e
  | succ j ih =>
    have e := congrArg (coeff (j + 1)) h
    rw [map_sub, coeff_succ_mul_X, ih, coeff_one, if_neg (Nat.succ_ne_zero j)] at e
    exact sub_eq_zero.mp e

lemma binAt_spec {m : ℕ} (hm : m ≠ 0) {z : ℤ} (hz : z = 1 ∨ z = -1) (j : ℕ) :
    (binAt m z j : ℚ) = PowerSeries.coeff j ((binomialUnit m ^ z).val) := by
  rcases hz with rfl | rfl
  · rw [zpow_one, binomial_val hm, map_sub, coeff_one, coeff_X_pow]
    simp [binAt, apply_ite Int.cast]
  · rw [zpow_neg_one, binomialUnit, dif_neg hm, ← map_inv, up_val,
      coeff_expand, coeff_phi_one_inv]
    simp [binAt, apply_ite Int.cast]

end Moeller

/-! ## Omitting terms above the target degree -/

namespace Moeller
open Finset

lemma conv_prefix {a b c d : ℕ → ℤ} {L : ℕ}
    (ha : ∀ i ≤ L, a i = c i) (hb : ∀ i ≤ L, b i = d i) (j : ℕ) (hj : j ≤ L) :
    conv a b j = conv c d j := by
  apply sum_congr rfl
  intro i hi
  have hle : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [ha i (hle.trans hj), hb (j-i) ((Nat.sub_le j i).trans hj)]

lemma conv_delta (a : ℕ → ℤ) (j : ℕ) :
    conv (fun i => if i = 0 then 1 else 0) a j = a j := by
  simp [conv, ite_mul]

lemma convProd_filter {ι : Type} (f : ι → ℕ → ℤ) (l : List ι) (keep : ι → Bool)
    {L : ℕ} (h : ∀ i ∈ l, keep i = false → ∀ j ≤ L, f i j = if j = 0 then 1 else 0)
    (j : ℕ) (hj : j ≤ L) :
    convProd f (l.filter keep) j = convProd f l j := by
  induction l generalizing j with
  | nil => rfl
  | cons i l ih =>
    have ht := ih (fun k hk => h k (List.mem_cons_of_mem i hk))
    cases hi : keep i with
    | true =>
      rw [List.filter_cons_of_pos hi, convProd, convProd]
      exact conv_prefix (fun _ _ => rfl) ht j hj
    | false =>
      rw [List.filter_cons_of_neg (by simp [hi]), convProd, ht j hj]
      have hd := h i (List.mem_cons_self ..) hi
      rw [conv_prefix hd (fun _ _ => rfl) j hj, conv_delta]

end Moeller

/-! ## Caching the needed coefficients -/

namespace Moeller

/-- Returning a concrete pair prevents eta expansion from moving the table
construction inside the lookup function in generated code. -/
def cachePair (L : ℕ) (f : ℕ → ℤ) : Array ℤ × (ℕ → ℤ) :=
  let table := Array.ofFn (fun i : Fin (L+1) => f i)
  (table, fun j => if h : j ≤ L then table[j]'(by simpa [table] using Nat.lt_succ_of_le h) else f j)

def memo (L : ℕ) (f : ℕ → ℤ) : ℕ → ℤ := (cachePair L f).2

lemma memo_eq (L : ℕ) (f : ℕ → ℤ) : memo L f = f := by
  funext j
  simp [memo, cachePair]

end Moeller

/-! ## Convolution at multiples of a prime -/

namespace Moeller
open Finset

/-- The product coefficient when the first factor is supported at multiples of p. -/
def strideMul (p : ℕ) (a b : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (j / p + 1), a k * b (j - p*k)

lemma strideMul_eq {p : ℕ} (hp : p ≠ 0) (a b : ℕ → ℤ) :
    strideMul p a b = conv (fun i => if p ∣ i then a (i/p) else 0) b := by
  funext j
  have hp' := Nat.pos_of_ne_zero hp
  simp only [conv, strideMul, ite_mul, zero_mul, ← sum_filter]
  refine sum_bij' (fun k _ => p*k) (fun i _ => i/p) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), dvd_mul_right _ _⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hp').mp (Nat.le_of_lt_succ (mem_range.mp hk))
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1))))
  · exact fun k _ => Nat.mul_div_cancel_left k hp'
  · exact fun i hi => Nat.mul_div_cancel' (mem_filter.mp hi).2
  · intro k _
    rw [Nat.mul_div_cancel_left k hp']

end Moeller

/-! ## Sparse updates for signed binomials -/

namespace Moeller
open Finset

/-- Direct coefficient update for a binomial or its reciprocal. -/
def timesBin (m : ℕ) (z : ℤ) (b : ℕ → ℤ) (j : ℕ) : ℤ :=
  if z = 1 then b j - (if m ≤ j then b (j-m) else 0)
  else ∑ k ∈ Finset.range (j/m+1), b (j-m*k)

lemma timesBin_eq {m : ℕ} (hm : m ≠ 0) (z : ℤ) (b : ℕ → ℤ) :
    timesBin m z b = conv (binAt m z) b := by
  funext j
  by_cases hz : z = 1
  · simp [timesBin, conv, binAt, hz, sub_mul, ite_mul, sum_sub_distrib]
  · simpa [timesBin, strideMul, conv, binAt, hz] using
      congrFun (strideMul_eq hm (fun _ => 1) b) j

end Moeller

/-! ## Factoring out primes above the target degree -/

namespace Moeller
open Finset PowerSeries

lemma row_insert_high {s : Finset ℕ} {p L : ℕ} (hs : ∀ a ∈ s, Nat.Prime a)
    (hp : p.Prime) (hn : p ∉ s) (ht : L < p) :
    row L (insert p s) = row L s := by
  have he : reduceUnit L (F (insert p s)) = reduceUnit L (F s) := by
    rw [add_prime hp hn hs, map_div, high_shift ht hs, div_one]
  have hi : reduceUnit L ((F (insert p s))⁻¹) = reduceUnit L ((F s)⁻¹) := by
    rw [map_inv, map_inv, he]
  unfold row
  exact congrArg₂ (· + ·) (coeff_cut (congrArg Units.val he)) (coeff_cut (congrArg Units.val hi))

lemma score_insert_high {P : Finset ℕ} {p L : ℕ} (hP : ∀ a ∈ P, Nat.Prime a)
    (hp : p.Prime) (hn : p ∉ P) (ht : L < p) :
    score (insert p P) L = ((p : ℚ) + 1) * score P L := by
  rw [score, sum_powerset_insert hn, ← sum_add_distrib, score, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hsub := mem_powerset.mp hs
  have hns := notMem_mono hsub hn
  have hpr : ∀ a ∈ s, Nat.Prime a := fun a h => hP a (hsub h)
  have hnd : p ∉ P \ s := notMem_mono sdiff_subset hn
  rw [insert_sdiff_of_notMem _ hns, prod_insert hnd, insert_sdiff_insert,
    sdiff_insert_of_notMem hn, row_insert_high hpr hp hns ht]
  ring

lemma score_union_high {U V : Finset ℕ} {L : ℕ}
    (hp : ∀ p ∈ U ∪ V, Nat.Prime p) (ht : ∀ p ∈ U, L < p) (hd : Disjoint U V) :
    score (U ∪ V) L = (∏ p ∈ U, ((p : ℚ) + 1)) * score V L := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert p U hn ih =>
    rw [insert_union] at hp ⊢
    obtain ⟨hV, hd'⟩ := disjoint_insert_left.mp hd
    have hp' : ∀ q ∈ U ∪ V, Nat.Prime q := fun q h => hp q (mem_insert_of_mem h)
    have hn' : p ∉ U ∪ V := by simp [hn, hV]
    have ht' : ∀ q ∈ U, L < q := fun q h => ht q (mem_insert_of_mem h)
    rw [score_insert_high hp' (hp p (mem_insert_self ..)) hn' (ht p (mem_insert_self ..)),
      ih hp' ht' hd', prod_insert hn, mul_assoc]

lemma score_trim {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (L : ℕ) :
    score P L = (∏ p ∈ P.filter (fun p => L < p), ((p:ℚ)+1)) *
      score (P.filter (fun p => p ≤ L)) L := by
  have he : P.filter (fun p => L < p) ∪ P.filter (fun p => p ≤ L) = P := by
    simpa only [not_lt] using filter_union_filter_not_eq (fun p => L < p) P
  conv_lhs => rw [← he]
  apply score_union_high
  · rwa [he]
  · exact fun _ h => (mem_filter.mp h).2
  · exact disjoint_left.mpr fun _ h k => (mem_filter.mp h).2.not_ge (mem_filter.mp k).2

end Moeller

/-! ## The executable sums and their link to the conjecture -/

namespace Moeller
open Finset PowerSeries OMA.S_oeis_a086811_c2

def termAt (z : ℤ) (u : Finset ℕ) : ℕ → ℤ :=
  binAt (∏ p ∈ u, p) (((-1 : ℤ) ^ u.card) * z)

def termStep (z : ℤ) (u : Finset ℕ) (b : ℕ → ℤ) : ℕ → ℤ :=
  let m := ∏ p ∈ u, p
  if m = 0 then conv (termAt z u) b else timesBin m (((-1 : ℤ) ^ u.card) * z) b

lemma termStep_eq (z : ℤ) (u : Finset ℕ) (b : ℕ → ℤ) :
    termStep z u b = conv (termAt z u) b := by
  unfold termStep
  dsimp only
  split
  · rfl
  · rename_i h
    exact timesBin_eq h _ b

def termCache (L : ℕ) (z : ℤ) : List (Finset ℕ) → Array ℤ × (ℕ → ℤ)
  | [] => (#[], fun j => if j = 0 then 1 else 0)
  | u :: us => cachePair L (termStep z u (termCache L z us).2)

lemma termCache_eq (L : ℕ) (z : ℤ) (l : List (Finset ℕ)) :
    (termCache L z l).2 = convProd (termAt z) l := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    change memo L (termStep z u (termCache L z us).2) = _
    rw [memo_eq, termStep_eq, ih, convProd]

def seriesCache (L : ℕ) (s : Finset ℕ) (z : ℤ) : Array ℤ × (ℕ → ℤ) :=
  let us := supports s
  let a := termCache L z (us.filter (fun u => decide ((∏ p ∈ u, p) ≤ L)))
  (a.1, fun j => if j ≤ L then a.2 j else convProd (termAt z) us j)

def seriesAt (L : ℕ) (s : Finset ℕ) (z : ℤ) := (seriesCache L s z).2

lemma seriesAt_eq (L : ℕ) (s : Finset ℕ) (z : ℤ) :
    seriesAt L s z = convProd (termAt z) (supports s) := by
  funext j
  change (if j ≤ L then (termCache L z
    ((supports s).filter (fun u => decide ((∏ p ∈ u, p) ≤ L)))).2 j else _) = _
  split
  · rename_i hj
    rw [termCache_eq]
    refine convProd_filter _ _ _ ?_ j hj
    intro u _ h i hi
    simp only [decide_eq_false_iff_not, not_le] at h
    exact binAt_zero_high (hi.trans_lt h)
  · rfl

lemma exponent_sign (k : ℕ) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    (-1 : ℤ)^k * z = 1 ∨ (-1 : ℤ)^k * z = -1 := by
  rcases neg_one_pow_eq_or ℤ k with h | h <;>
    rcases hz with rfl | rfl <;> norm_num [h]

lemma seriesAt_spec {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (L : ℕ) {z : ℤ} (hz : z = 1 ∨ z = -1) (j : ℕ) :
    (seriesAt L s z j : ℚ) = coeff j (F s ^ z).val := by
  rw [seriesAt_eq, F, ← prod_zpow, Units.coe_prod, ← supports_set s]
  refine convProd_spec (supports_nd s) _ _ ?_ j
  intro u hu i
  rw [supports_set, mem_powerset] at hu
  have hm : (∏ p ∈ u, p) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => (hs p (hu hp)).ne_zero
  unfold termAt
  rw [binAt_spec hm (exponent_sign _ hz), zpow_mul]

def addSkip (p : ℕ) (b : ℕ → ℤ) (k : ℕ) : ℤ :=
  b k + if k = 0 then ↑p else 0

def sparseCache (L : ℕ) (b : ℕ → ℤ) : List ℕ → Array ℤ × (ℕ → ℤ)
  | [] => (#[], fun j => if j = 0 then 1 else 0)
  | p :: ps => cachePair L (strideMul p (addSkip p b) (sparseCache L b ps).2)

def sparseProduct (L : ℕ) (b : ℕ → ℤ) (ps : List ℕ) := (sparseCache L b ps).2

lemma sparseProduct_eq {ps : List ℕ} (hp : ∀ p ∈ ps, Nat.Prime p)
    (L : ℕ) (b : ℕ → ℤ) :
    sparseProduct L b ps =
      convProd (fun p i => if p ∣ i then addSkip p b (i / p) else 0) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp' := hp p (List.mem_cons_self ..)
    change memo L (strideMul p (addSkip p b) (sparseProduct L b ps)) = _
    rw [memo_eq, strideMul_eq hp'.ne_zero, convProd,
      ih (fun k hk => hp k (List.mem_cons_of_mem p hk))]

lemma addSkip_spec {p : ℕ} (hp : Nat.Prime p) {b : ℕ → ℤ} {f : (PowerSeries ℚ)ˣ}
    (hf : ∀ j, (b j : ℚ) = coeff j f.val) (j : ℕ) :
    ((if p ∣ j then addSkip p b (j / p) else 0 : ℤ) : ℚ) =
      coeff j ((shift p f).val + (cost 1 p : PowerSeries ℚ)) := by
  have hcost : (cost 1 p : PowerSeries ℚ) = C (p : ℚ) := by simp [cost]
  rw [map_add, hcost, coeff_C, shift, dif_neg hp.ne_zero, up_val, coeff_expand]
  by_cases hd : p ∣ j
  · rw [if_pos hd, if_pos hd, addSkip, Int.cast_add, hf]
    have h0 : j / p = 0 ↔ j = 0 := by
      refine ⟨fun h => ?_, fun h => h ▸ Nat.zero_div p⟩
      rw [← Nat.mul_div_cancel' hd, h, mul_zero]
    simp [h0, apply_ite Int.cast]
  · have hj : j ≠ 0 := fun h => hd (h ▸ dvd_zero p)
    simp [hd, hj]

lemma sparseProduct_spec {u : Finset ℕ} (hu : ∀ p ∈ u, Nat.Prime p)
    {b : ℕ → ℤ} {f : (PowerSeries ℚ)ˣ} (hf : ∀ j, (b j : ℚ) = coeff j f.val) (L j : ℕ) :
    (sparseProduct L b (ordered u) j : ℚ) =
      coeff j (∏ p ∈ u, ((shift p f).val + (cost 1 p : PowerSeries ℚ))) := by
  rw [ordered_eq]
  have hp : ∀ p ∈ u.sort (· ≤ ·), Nat.Prime p := by simpa using hu
  rw [sparseProduct_eq hp]
  have h := convProd_spec (u.sort_nodup (· ≤ ·))
    (fun p i => if p ∣ i then addSkip p b (i / p) else 0)
    (fun p => (shift p f).val + (cost 1 p : PowerSeries ℚ))
    (fun p h => addSkip_spec (hu p (by simpa using h)) hf) j
  rwa [sort_toFinset] at h

def intPart (L : ℕ) (s u : Finset ℕ) (z : ℤ) : ℤ :=
  let a := seriesCache L s z
  let b := seriesCache L s (-z)
  let c := sparseCache L b.2 (ordered u)
  conv a.2 c.2 L

lemma intPart_spec {s u : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (hu : ∀ p ∈ u, Nat.Prime p) (L : ℕ) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    (intPart L s u z : ℚ) = part L 1 s u z := by
  have hn : -z = 1 ∨ -z = -1 := by omega
  unfold part
  simp only [← map_zpow]
  exact conv_spec (seriesAt_spec hs L hz)
    (sparseProduct_spec hu (seriesAt_spec hs L hn) L) L

def intScore (P : Finset ℕ) (L : ℕ) : ℤ :=
  let u := P.filter (fun p => L < p*p)
  let a := P \ u
  ∑ s ∈ a.powerset, (∏ p ∈ a \ s, (p : ℤ)) * (intPart L s u 1 + intPart L s u (-1))

lemma intScore_spec {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (L : ℕ) :
    (intScore P L : ℚ) = score P L := by
  let u := P.filter (fun p => L < p*p)
  let a := P \ u
  have huP : u ⊆ P := filter_subset _ _
  have hu : ∀ p ∈ u, Nat.Prime p := fun p h => hp p (huP h)
  have hd : Disjoint u a := disjoint_sdiff
  have hh : ∀ p ∈ u, L < p*p := fun _ h => (mem_filter.mp h).2
  have hpu : P = u ∪ a := (union_sdiff_of_subset huP).symm
  unfold score
  conv_rhs => rw [hpu, split_subsets hd]
  unfold intScore
  rw [Int.cast_sum]
  refine sum_congr rfl fun s hs => ?_
  have hsa : s ⊆ a := mem_powerset.mp hs
  have hs' : ∀ p ∈ s, Nat.Prime p := fun p h => hp p (mem_sdiff.mp (hsa h)).1
  rw [Int.cast_mul, Int.cast_add, Int.cast_prod, intPart_spec hs' hu _ (Or.inl rfl),
    intPart_spec hs' hu _ (Or.inr rfl), part_sum hs' hu (hd.mono_right hsa) hh, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have h := split_cost hd hsa (mem_powerset.mp hv) 1
  simp only [cost, Nat.primeFactors_one, notMem_empty, if_false] at h ⊢
  rw [h]
  simp only [Int.cast_natCast]
  ring

def evalScore (P : Finset ℕ) (L : ℕ) : ℤ :=
  (∏ p ∈ P.filter (fun p => L < p), ((p : ℤ) + 1)) *
    intScore (P.filter (fun p => p ≤ L)) L

lemma evalScore_spec {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (L : ℕ) :
    (evalScore P L : ℚ) = score P L := by
  have h : ∀ p ∈ P.filter (fun p => p ≤ L), Nat.Prime p :=
    fun p hm => hp p (mem_filter.mp hm).1
  rw [score_trim hp, evalScore, Int.cast_mul, intScore_spec h]
  simp only [Int.cast_prod, Int.cast_add, Int.cast_natCast, Int.cast_one]

def runScore (L : ℕ) := evalScore ((Nat.primesLE 3076).erase 2) L

def scaleW : ℤ := ∏ p ∈ Nat.primesLE 3076 \ {2,3,769}, ((p : ℤ) + 1)

lemma runScore_spec (L : ℕ) : (runScore L : ℚ) = A L := by
  exact evalScore_spec (fun _ h => Nat.prime_of_mem_primesLE (mem_erase.mp h).2) L

lemma scaleW_spec : (scaleW : ℚ) = W := by
  simp only [scaleW, W, Int.cast_prod, Int.cast_add, Int.cast_natCast, Int.cast_one]

theorem refute_of_integer_bounds (ha : runScore 3076 ≤ -72 * scaleW)
    (hb : runScore 1538 ≤ 576 * scaleW) (hc : 384 * scaleW ≤ runScore 769) :
    ¬ (type_of% @OMA.S_oeis_a086811_c2.main) := by
  apply refute_of_three_bounds
  · rw [← runScore_spec, ← scaleW_spec]
    exact_mod_cast ha
  · rw [← runScore_spec, ← scaleW_spec]
    exact_mod_cast hb
  · rw [← runScore_spec, ← scaleW_spec]
    exact_mod_cast hc

end Moeller

/-!
# The A086811-C2 bound in degree 769

The lower bound is a closed theorem. We prove upper bounds in degrees 3076 and 1538 below. All large numerical identities in this file are
checked by the Lean kernel. Candidate integers come from a086811_packed.cpp.
The sign convention follows Moeller.row in A086811Sign.lean.
-/

/-! ## Cancel primes above the target degree -/

namespace Moeller
open Finset

def localW (L : ℕ) : ℤ := ∏ p ∈ Nat.primesLE L \ {2, 3, 769}, ((p : ℤ) + 1)

def localScore (L : ℕ) : ℤ := intScore ((Nat.primesLE L).erase 2) L

def outsideW (n L : ℕ) : ℤ :=
  ∏ p ∈ ((Nat.primesLE n).erase 2).filter (fun p => L < p), ((p : ℤ) + 1)

lemma outsideW_pos (n L : ℕ) : 0 < outsideW n L := by
  exact prod_pos fun _ _ => by positivity

lemma localScore_factor {L n : ℕ} (h : L ≤ n) :
    evalScore ((Nat.primesLE n).erase 2) L = outsideW n L * localScore L := by
  have hs : ((Nat.primesLE n).erase 2).filter (fun p => p ≤ L) = (Nat.primesLE L).erase 2 := by
    ext p
    simp only [mem_filter, mem_erase, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨h₂, _, hp⟩, hl⟩ => ⟨h₂, hl, hp⟩,
      fun ⟨h₂, hl, hp⟩ => ⟨⟨h₂, hl.trans h, hp⟩, hl⟩⟩
  rw [evalScore, hs]
  rfl

lemma localW_factor {L n : ℕ} (h : 769 ≤ L) (h' : L ≤ n) :
    localW n = outsideW n L * localW L := by
  let S := Nat.primesLE n \ {2, 3, 769}
  have hu : S.filter (fun p => L < p) = ((Nat.primesLE n).erase 2).filter (fun p => L < p) := by
    ext p
    simp only [S, mem_filter, mem_erase, mem_sdiff, mem_insert, mem_singleton]
    grind
  have hv : S.filter (fun p => ¬L < p) = Nat.primesLE L \ {2, 3, 769} := by
    ext p
    simp only [S, mem_filter, mem_sdiff, Nat.mem_primesLE, not_lt]
    exact ⟨fun ⟨⟨⟨_, hp⟩, hr⟩, hl⟩ => ⟨⟨hl, hp⟩, hr⟩,
      fun ⟨⟨hl, hp⟩, hr⟩ => ⟨⟨⟨hl.trans h', hp⟩, hr⟩, hl⟩⟩
  have e := prod_filter_mul_prod_filter_not S (fun p => L < p) (fun p => (p : ℤ) + 1)
  rw [hu, hv] at e
  exact e.symm

lemma trim_lower {L : ℕ} (h : 769 ≤ L) (h' : L ≤ 3076) (k : ℤ) :
    k * scaleW ≤ runScore L ↔ k * localW L ≤ localScore L := by
  change k * localW 3076 ≤ evalScore ((Nat.primesLE 3076).erase 2) L ↔ _
  rw [localScore_factor h', localW_factor h h', mul_left_comm,
    mul_le_mul_iff_right₀ (outsideW_pos _ _)]

lemma trim_upper {L : ℕ} (h : 769 ≤ L) (h' : L ≤ 3076) (k : ℤ) :
    runScore L ≤ k * scaleW ↔ localScore L ≤ k * localW L := by
  change evalScore ((Nat.primesLE 3076).erase 2) L ≤ k * localW 3076 ↔ _
  rw [localScore_factor h', localW_factor h h', mul_left_comm k,
    mul_le_mul_iff_right₀ (outsideW_pos _ _)]

end Moeller

/-! ## Bounds for the absolute sum of coefficients -/

namespace Moeller
open Finset

def mass (L : ℕ) (f : ℕ → ℤ) : ℤ := ∑ i ∈ Finset.range (L+1), |f i|

lemma mass_nonneg (L : ℕ) (f : ℕ → ℤ) : 0 ≤ mass L f := by
  exact sum_nonneg fun _ _ => abs_nonneg _

lemma mass_coeff (L : ℕ) (f : ℕ → ℤ) {j : ℕ} (hj : j ≤ L) : |f j| ≤ mass L f := by
  exact single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le hj))

lemma mass_conv (L : ℕ) (f g : ℕ → ℤ) : mass L (conv f g) ≤ mass L f * mass L g := by
  unfold mass conv
  calc
    _ ≤ ∑ j ∈ range (L+1), ∑ i ∈ range (j+1), |f i * g (j-i)| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ range (L+1), ∑ j ∈ range (L+1-i), |f i| * |g j| := by
      simp only [abs_mul]
      exact sum_range_diag_flip (L+1) (fun i j => |f i| * |g j|)
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ i))
        (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))

end Moeller

/-! ## Truncated polynomial evaluation modulo the next power -/

namespace Moeller
open Finset

def encode (B : ℤ) (L : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range (L+1), f i * B^i

lemma encode_triangle (B : ℤ) (L : ℕ) (f g : ℕ → ℤ) :
    encode B L (conv f g) =
      ∑ i ∈ range (L+1), ∑ j ∈ range (L+1-i), (f i * B^i) * (g j * B^j) := by
  rw [← sum_range_diag_flip (L+1) (fun i j => (f i * B^i) * (g j * B^j)), encode]
  refine sum_congr rfl fun n _ => ?_
  rw [conv, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have h : i + (n-i) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [mul_mul_mul_comm (f i) _ (g (n-i)), ← pow_add, h]

lemma encode_conv (B : ℤ) (L : ℕ) (f g : ℕ → ℤ) :
    encode B L (conv f g) ≡ encode B L f * encode B L g [ZMOD B^(L+1)] := by
  rw [encode_triangle, encode, encode, sum_mul_sum, Int.modEq_iff_dvd, ← sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rw [sum_range_sub_sum_range (Nat.sub_le (L+1) i)]
  refine Finset.dvd_sum fun j hj => ?_
  have h : L+1 ≤ i+j := by
    have := (mem_filter.mp hj).2
    omega
  rw [mul_mul_mul_comm (f i) _ (g j), ← pow_add]
  exact dvd_mul_of_dvd_right (pow_dvd_pow B h) _

end Moeller

/-! ## Binomial coefficients of both signs -/

namespace Moeller
open Finset

lemma sum_stride (L : ℕ) {m : ℕ} (hm : m ≠ 0) (f : ℕ → ℤ) :
    (∑ i ∈ range (L+1) with m ∣ i, f i) =
      ∑ i ∈ range (L/m+1), f (m*i) := by
  have hp := Nat.pos_of_ne_zero hm
  symm
  refine sum_bij' (fun k _ => m*k) (fun i _ => i/m) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), dvd_mul_right _ _⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp (Nat.le_of_lt_succ (mem_range.mp hk))
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1))))
  · exact fun k _ => Nat.mul_div_cancel_left k hp
  · exact fun i hi => Nat.mul_div_cancel' (mem_filter.mp hi).2

lemma bin_abs_le {m : ℕ} (hm : m ≠ 0) (z : ℤ) (i : ℕ) :
    |binAt m z i| ≤ if m ∣ i then 1 else 0 := by
  by_cases hz : z = 1
  · by_cases hi : i = 0
    · simp [binAt, hi, hz, Ne.symm hm]
    by_cases e : i = m
    · simp [binAt, e, hz, hm]
    by_cases h : m ∣ i <;> simp [binAt, hz, hi, e, h]
  · by_cases h : m ∣ i <;> simp [binAt, hz, h]

lemma mass_bin (L : ℕ) {m : ℕ} (hm : m ≠ 0) (z : ℤ) :
    mass L (binAt m z) ≤ ((L / m : ℕ) : ℤ) + 1 := by
  refine (sum_le_sum (s := range (L+1)) (fun i _ => bin_abs_le hm z i)).trans ?_
  rw [← sum_filter, sum_stride L hm]
  simp

def geomAt (B : ℤ) (L m : ℕ) := ∑ i ∈ Finset.range (L / m + 1), B ^ (m*i)

lemma encode_bin (B : ℤ) (L : ℕ) {m : ℕ} (hm : m ≠ 0) (z : ℤ) :
    encode B L (binAt m z) =
      if z = 1 then 1 - (if m ≤ L then B ^ m else 0) else geomAt B L m := by
  by_cases hz : z = 1
  · simp [encode, binAt, hz, sub_mul, ite_mul, sum_sub_distrib]
  · simp only [encode, binAt, if_neg hz, ite_mul, one_mul, zero_mul, ← sum_filter]
    exact sum_stride L hm (fun i => B ^ i)

end Moeller

namespace Moeller
open Finset

lemma mass_prod {ι : Type} (L : ℕ) (f : ι → ℕ → ℤ) (l : List ι) :
    mass L (convProd f l) ≤ (l.map (fun i => mass L (f i))).prod := by
  induction l with
  | nil => simp [convProd, mass, apply_ite abs]
  | cons i l ih =>
    rw [convProd, List.map_cons, List.prod_cons]
    exact (mass_conv _ _ _).trans (mul_le_mul_of_nonneg_left ih (mass_nonneg _ _))

lemma encode_prod {ι : Type} (B : ℤ) (L : ℕ) (f : ι → ℕ → ℤ) (l : List ι) :
    encode B L (convProd f l) ≡ (l.map (fun i => encode B L (f i))).prod [ZMOD B^(L+1)] := by
  induction l with
  | nil => simp [convProd, encode, ite_mul]
  | cons i l ih =>
    rw [convProd, List.map_cons, List.prod_cons]
    exact (encode_conv _ _ _ _).trans (ih.mul_left _)

lemma mass_sum {ι : Type} (L : ℕ) (s : Finset ι) (f : ι → ℕ → ℤ) :
    mass L (fun j => ∑ i ∈ s, f i j) ≤ ∑ i ∈ s, mass L (f i) := by
  unfold mass
  rw [sum_comm (s := s)]
  exact sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _

lemma encode_sum {ι : Type} (B : ℤ) (L : ℕ) (s : Finset ι) (f : ι → ℕ → ℤ) :
    encode B L (fun j => ∑ i ∈ s, f i j) = ∑ i ∈ s, encode B L (f i) := by
  unfold encode
  simp_rw [sum_mul]
  exact sum_comm

end Moeller

namespace Moeller
open Finset

def liftAt (p : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  if p ∣ i then addSkip p f (i / p) else 0

lemma sum_lift_indices (L : ℕ) {p : ℕ} (hp : p ≠ 0) (h : ℕ → ℤ) :
    (∑ i ∈ range (L+1) with p ∣ i, h i) = ∑ k ∈ range (L/p+1), h (p*k) := by
  symm
  have hp' := Nat.pos_of_ne_zero hp
  refine sum_bij' (fun k _ => p*k) (fun i _ => i/p) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), dvd_mul_right _ _⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hp').mp (Nat.le_of_lt_succ (mem_range.mp hk))
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1))))
  · exact fun k _ => Nat.mul_div_cancel_left k hp'
  · exact fun i hi => Nat.mul_div_cancel' (mem_filter.mp hi).2
  · exact fun _ _ => rfl

lemma encode_lift (B : ℤ) (L : ℕ) {p : ℕ} (hp : p ≠ 0) (f : ℕ → ℤ) :
    encode B L (liftAt p f) = encode (B^p) (L/p) f + (p : ℤ) := by
  simp only [encode, liftAt, ite_mul, zero_mul, ← sum_filter, sum_lift_indices L hp,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp), addSkip, pow_mul, add_mul, sum_add_distrib]
  simp

lemma mass_lift (L : ℕ) {p : ℕ} (hp : p ≠ 0) (f : ℕ → ℤ) :
    mass L (liftAt p f) ≤ mass (L/p) f + (p : ℤ) := by
  simp only [mass, liftAt, apply_ite abs, abs_zero, ← sum_filter, sum_lift_indices L hp,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp), addSkip]
  calc
    _ ≤ ∑ k ∈ range (L/p+1), (|f k| + |if k = 0 then (p : ℤ) else 0|) :=
      sum_le_sum fun _ _ => abs_add_le _ _
    _ = _ := by simp [sum_add_distrib, apply_ite abs]

end Moeller

/-! ## Reading the top signed coefficient by rounding -/

namespace Moeller
open Finset

lemma encode_bound {B : ℤ} (hB : 1 ≤ B) (L : ℕ) (f : ℕ → ℤ) :
    |encode B L f| ≤ mass L f * B^L := by
  unfold encode mass
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow, abs_of_pos (show 0 < B by omega)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB
    (Nat.le_of_lt_succ (mem_range.mp hi))) (abs_nonneg _)

lemma packed_range {B : ℤ} {L : ℕ} {f : ℕ → ℤ} (h : 2 * mass L f < B) :
    2 * |encode B L f| < B^(L+1) := by
  have hm := mass_nonneg L f
  have hp : 0 < B := by omega
  calc
    _ ≤ 2 * (mass L f * B^L) :=
      mul_le_mul_of_nonneg_left (encode_bound hp L f) (by decide)
    _ = (2 * mass L f) * B^L := (mul_assoc ..).symm
    _ < B * B^L := mul_lt_mul_of_pos_right h (pow_pos hp L)
    _ = B^(L+1) := (pow_succ' B L).symm

lemma packed_tail {B : ℤ} {L : ℕ} {f : ℕ → ℤ} (h : 2 * mass L f < B) :
    2 * |encode B L f - f L * B^L| < B^L := by
  cases L with
  | zero => simp [encode]
  | succ n =>
    have h' : 2 * mass n f < B := by
      rw [mass, sum_range_succ] at h
      unfold mass
      have := abs_nonneg (f (n+1))
      omega
    have hh : encode B (n+1) f = encode B n f + f (n+1) * B^(n+1) :=
      sum_range_succ _ _
    rw [hh, add_sub_cancel_right]
    exact packed_range (h')

lemma centered_unique {x y m : ℤ} (hx : 2 * |x| < m) (hy : 2 * |y| < m)
    (h : x ≡ y [ZMOD m]) : x = y := by
  by_contra hne
  have hpos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hm := Int.le_of_dvd hpos ((dvd_abs _ _).mpr h.dvd)
  have hb := abs_sub y x
  omega

lemma packed_extract {B v : ℤ} {L : ℕ} {f : ℕ → ℤ}
    (h : 2 * mass L f < B) (hv : 2 * |v| < B^(L+1))
    (he : encode B L f ≡ v [ZMOD B^(L+1)]) :
    2 * |v - f L * B^L| < B^L := by
  rw [← centered_unique (packed_range h) hv he]
  exact packed_tail h

lemma packed_lower {B v k : ℤ} {L : ℕ} {f : ℕ → ℤ}
    (h : 2 * mass L f < B) (hv : 2 * |v| < B^(L+1))
    (he : encode B L f ≡ v [ZMOD B^(L+1)]) (hk : (2*k-1) * B^L ≤ 2*v) :
    k ≤ f L := by
  have h₁ := packed_extract h hv he
  have h₂ := le_abs_self (v - f L * B^L)
  have hn := mass_nonneg L f
  have hp : 0 < B := by omega
  by_contra! hh
  have ht : 2 * f L + 1 ≤ 2*k-1 := by omega
  have hx := mul_le_mul_of_nonneg_right ht (pow_nonneg hp.le L)
  linarith only [h₁,h₂,hk,hx]

lemma packed_upper {B v k : ℤ} {L : ℕ} {f : ℕ → ℤ}
    (h : 2 * mass L f < B) (hv : 2 * |v| < B^(L+1))
    (he : encode B L f ≡ v [ZMOD B^(L+1)]) (hk : 2*v ≤ (2*k+1) * B^L) :
    f L ≤ k := by
  have h₁ := packed_extract h hv he
  have h₂ := neg_le_abs (v - f L * B^L)
  have hn := mass_nonneg L f
  have hp : 0 < B := by omega
  by_contra! hh
  have ht : 2 * k + 1 ≤ 2 * f L - 1 := by omega
  have hx := mul_le_mul_of_nonneg_right ht (pow_nonneg hp.le L)
  linarith only [h₁,h₂,hk,hx]

end Moeller

/-! ## Series and coefficient bounds for the signed score -/

namespace Moeller
open Finset

def polyS (s : Finset ℕ) (z : ℤ) := convProd (termAt z) (supports s)

def polyPart (s u : Finset ℕ) (z : ℤ) :=
  conv (polyS s z) (convProd (fun p => liftAt p (polyS s (-z))) (ordered u))

def polyScore (a u : Finset ℕ) (j : ℕ) : ℤ :=
  ∑ s ∈ a.powerset, (∏ p ∈ a \ s, (p : ℤ)) *
    (polyPart s u 1 j + polyPart s u (-1) j)

def smallOdd (L : ℕ) : Finset ℕ :=
  ((Nat.primesLE L).erase 2).filter (fun p => p*p ≤ L)

def bigOdd (L : ℕ) : Finset ℕ :=
  ((Nat.primesLE L).erase 2).filter (fun p => L < p*p)

def sBound (L : ℕ) (a : Finset ℕ) : ℤ :=
  ∏ v ∈ a.powerset, (↑(L / (∏ p ∈ v, p) : ℕ) + 1 : ℤ)

def partBound (L : ℕ) (a u : Finset ℕ) : ℤ :=
  sBound L a * ∏ p ∈ u, (sBound (L/p) a + (p : ℤ))

def scoreBound (L : ℕ) (a u : Finset ℕ) : ℤ :=
  2 * (∏ p ∈ a, ((p : ℤ) + 1)) * partBound L a u

end Moeller

namespace Moeller
open Finset

lemma sBound_mono {s a : Finset ℕ} (hs : s ⊆ a) (L : ℕ) :
    sBound L s ≤ sBound L a := by
  exact prod_le_prod_of_subset_of_one_le (powerset_mono.mpr hs)
    (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_left (Int.natCast_nonneg _))

lemma polyS_bound {s a : Finset ℕ} (ha : ∀ p ∈ a, Nat.Prime p)
    (hs : s ⊆ a) (L : ℕ) (z : ℤ) : mass L (polyS s z) ≤ sBound L a := by
  refine le_trans ?_ (sBound_mono hs L)
  have h := mass_prod L (termAt z) (supports s)
  rw [← List.prod_toFinset _ (supports_nd s), supports_set] at h
  refine h.trans (prod_le_prod (fun _ _ => mass_nonneg _ _) ?_)
  intro v hv
  have hm : (∏ p ∈ v, p) ≠ 0 := prod_ne_zero_iff.mpr
    fun p hp => (ha p (hs (mem_powerset.mp hv hp))).ne_zero
  exact mass_bin L hm _

lemma polyPart_bound {s a u : Finset ℕ} (ha : ∀ p ∈ a, Nat.Prime p)
    (hu : ∀ p ∈ u, Nat.Prime p) (hs : s ⊆ a) (L : ℕ) (z : ℤ) :
    mass L (polyPart s u z) ≤ partBound L a u := by
  have hs' := polyS_bound ha hs L z
  have h := mass_prod L (fun p => liftAt p (polyS s (-z))) (ordered u)
  rw [ordered_eq, ← List.prod_toFinset _ (u.sort_nodup _), sort_toFinset] at h
  rw [polyPart, ordered_eq, partBound]
  refine (mass_conv _ _ _).trans (mul_le_mul hs' (h.trans ?_) (mass_nonneg _ _)
    ((mass_nonneg _ _).trans hs'))
  refine prod_le_prod (fun _ _ => mass_nonneg _ _) fun p hp => ?_
  exact (mass_lift L (hu p hp).ne_zero _).trans
    (add_le_add_left (polyS_bound ha hs (L/p) (-z)) _)

lemma mass_weighted_pair (L : ℕ) (f g : ℕ → ℤ) {v K : ℤ} (hv : 0 ≤ v)
    (hf : mass L f ≤ K) (hg : mass L g ≤ K) :
    mass L (fun j => v * (f j + g j)) ≤ v * (2 * K) := by
  simp only [mass, abs_mul, abs_of_nonneg hv, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hv
  rw [two_mul]
  refine le_trans ?_ (add_le_add hf hg)
  rw [mass, mass, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_add_le _ _

lemma sum_missing (a : Finset ℕ) :
    (∑ s ∈ a.powerset, ∏ p ∈ a \ s, (p : ℤ)) = ∏ p ∈ a, ((p : ℤ) + 1) := by
  have h := prod_add (fun _ : ℕ => (1 : ℤ)) (fun p => (p : ℤ)) a
  simp only [prod_const_one, one_mul] at h
  rw [← h]
  exact prod_congr rfl fun _ _ => add_comm _ _

lemma polyScore_bound {a u : Finset ℕ} (ha : ∀ p ∈ a, Nat.Prime p)
    (hu : ∀ p ∈ u, Nat.Prime p) (L : ℕ) :
    mass L (polyScore a u) ≤ scoreBound L a u := by
  refine (mass_sum L a.powerset (fun s j => (∏ p ∈ a \ s, (p : ℤ)) *
    (polyPart s u 1 j + polyPart s u (-1) j))).trans ?_
  calc
    _ ≤ ∑ s ∈ a.powerset, (∏ p ∈ a \ s, (p : ℤ)) * (2 * partBound L a u) := by
      refine sum_le_sum fun s hs => ?_
      have h := polyPart_bound ha hu (mem_powerset.mp hs) L
      exact mass_weighted_pair L _ _ (prod_nonneg fun _ _ => Int.natCast_nonneg _)
        (h 1) (h (-1))
    _ = _ := by rw [← sum_mul, sum_missing, scoreBound, mul_left_comm, mul_assoc]

end Moeller

/-! ## Modular evaluation without coefficient arrays -/

namespace Moeller
open Finset

def modFold {ι : Type} (M : ℤ) (f : ι → ℤ) : List ι → ℤ
  | [] => 1
  | i :: l =>
    let a := f i
    let b := modFold M f l
    if a = 1 then b else a * b % M

lemma modFold_spec {ι : Type} (M : ℤ) (f g : ι → ℤ) (l : List ι)
    (h : ∀ i ∈ l, f i ≡ g i [ZMOD M]) :
    (l.map f).prod ≡ modFold M g l [ZMOD M] := by
  induction l with
  | nil => exact Int.ModEq.refl _
  | cons i l ih =>
    have hmul := (h i (List.mem_cons_self ..)).mul
      (ih (fun j hj => h j (List.mem_cons_of_mem i hj)))
    rw [List.map_cons, List.prod_cons, modFold]
    split
    · rename_i he
      rwa [he, one_mul] at hmul
    · exact hmul.trans (Int.mod_modEq _ _).symm

def geomFast (a : ℤ) (n : ℕ) : ℤ :=
  if a = 1 then n else (a^n - 1) / (a - 1)

lemma geomFast_spec (a : ℤ) (n : ℕ) :
    geomFast a n = ∑ i ∈ range n, a^i := by
  unfold geomFast
  split
  · rename_i he
    simp [he]
  · rename_i he
    rw [← mul_geom_sum, Int.mul_ediv_cancel_left _ (sub_ne_zero.mpr he)]

def packTerm (B : ℤ) (L : ℕ) (z : ℤ) (v : Finset ℕ) : ℤ :=
  let m := ∏ p ∈ v, p
  if L < m then 1
  else if (-1 : ℤ)^v.card * z = 1 then 1 - B^m
  else geomFast (B^m) (L/m+1)

lemma packTerm_eq (B : ℤ) (L : ℕ) (z : ℤ) (v : Finset ℕ)
    (hm : (∏ p ∈ v, p) ≠ 0) :
    encode B L (termAt z v) = packTerm B L z v := by
  unfold termAt packTerm
  rw [encode_bin B L hm]
  by_cases h : L < ∏ p ∈ v, p
  · simp [h, not_le.mpr h, geomAt, Nat.div_eq_of_lt h]
  · simp only [if_neg h, if_pos (le_of_not_gt h), geomAt, geomFast_spec, pow_mul]

def packS (B : ℤ) (L : ℕ) (s : Finset ℕ) (z : ℤ) : ℤ :=
  modFold (B^(L+1)) (packTerm B L z) (supports s)

lemma encode_polyS (B : ℤ) (L : ℕ) {s : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (z : ℤ) :
    encode B L (polyS s z) ≡ packS B L s z [ZMOD B^(L+1)] := by
  refine (encode_prod B L (termAt z) (supports s)).trans (modFold_spec _ _ _ _ ?_)
  intro v hv
  have h : v ⊆ s := mem_powerset.mp (supports_set s ▸ List.mem_toFinset.mpr hv)
  have hm : (∏ p ∈ v, p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hs p (h hp)).ne_zero
  rw [packTerm_eq B L z v hm]

lemma encode_pack_lift (B : ℤ) (L : ℕ) {s : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (z : ℤ) {p : ℕ} (hp : p ≠ 0) :
    encode B L (liftAt p (polyS s z)) ≡ packS (B^p) (L/p) s z + (p : ℤ)
      [ZMOD B^(L+1)] := by
  have h : L + 1 ≤ p * (L / p + 1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hp)).mp (Nat.lt_succ_self _)
  rw [encode_lift B L hp]
  have hh := encode_polyS (B^p) (L/p) hs z
  rw [← pow_mul] at hh
  exact (hh.of_dvd (pow_dvd_pow B h)).add_right _

def packPart (B : ℤ) (L : ℕ) (s u : Finset ℕ) (z : ℤ) : ℤ :=
  let M := B^(L+1)
  packS B L s z *
    modFold M (fun p => packS (B^p) (L/p) s (-z) + (p : ℤ)) (ordered u) % M

lemma encode_polyPart (B : ℤ) (L : ℕ) {s u : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (hu : ∀ p ∈ u, Nat.Prime p) (z : ℤ) :
    encode B L (polyPart s u z) ≡ packPart B L s u z [ZMOD B^(L+1)] := by
  unfold polyPart packPart
  refine (encode_conv B L _ _).trans (Int.ModEq.trans ?_ (Int.mod_modEq _ _).symm)
  refine (encode_polyS B L hs z).mul ((encode_prod _ _ _ _).trans (modFold_spec _ _ _ _ ?_))
  intro p hp
  rw [ordered_eq, mem_sort] at hp
  exact encode_pack_lift B L hs (-z) (hu p hp).ne_zero

end Moeller

namespace Moeller
open Finset

lemma smallOdd_prime (L : ℕ) : ∀ p ∈ smallOdd L, Nat.Prime p := by
  exact fun _ hp => Nat.prime_of_mem_primesLE (mem_erase.mp (mem_filter.mp hp).1).2

lemma bigOdd_prime (L : ℕ) : ∀ p ∈ bigOdd L, Nat.Prime p := by
  exact fun _ hp => Nat.prime_of_mem_primesLE (mem_erase.mp (mem_filter.mp hp).1).2

lemma polyPart_eq {u : Finset ℕ} (hu : ∀ p ∈ u, Nat.Prime p)
    (L : ℕ) (s : Finset ℕ) (z : ℤ) :
    polyPart s u z L = intPart L s u z := by
  have hp : ∀ p ∈ ordered u, Nat.Prime p := by simpa [ordered_eq] using hu
  change _ = conv (seriesAt L s z) (sparseProduct L (seriesAt L s (-z)) (ordered u)) L
  rw [sparseProduct_eq hp, seriesAt_eq, seriesAt_eq]
  rfl

lemma polyScore_eq (L : ℕ) : polyScore (smallOdd L) (bigOdd L) L = localScore L := by
  have hs : (Nat.primesLE L).erase 2 \ bigOdd L = smallOdd L := by
    ext p
    simp only [smallOdd, bigOdd, mem_filter, mem_sdiff]
    constructor
    · exact fun h => ⟨h.1, le_of_not_gt fun e => h.2 ⟨h.1, e⟩⟩
    · exact fun h => ⟨h.1, fun e => (not_lt_of_ge h.2) e.2⟩
  change _ = ∑ s ∈ ((Nat.primesLE L).erase 2 \ bigOdd L).powerset,
    (∏ p ∈ ((Nat.primesLE L).erase 2 \ bigOdd L) \ s, (p : ℤ)) *
      (intPart L s (bigOdd L) 1 + intPart L s (bigOdd L) (-1))
  rw [hs, polyScore]
  exact sum_congr rfl fun s _ => by simp only [polyPart_eq (bigOdd_prime L)]

lemma encode_linear (B : ℤ) (L : ℕ) (w : ℤ) (f g : ℕ → ℤ) :
    encode B L (fun j => w * (f j + g j)) = w * (encode B L f + encode B L g) := by
  unfold encode
  simp only [mul_assoc, add_mul, sum_add_distrib, mul_sum, mul_add]

lemma modEq_sum {ι : Type} {N : ℤ} {s : Finset ι} {f g : ι → ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD N]) : (∑ i ∈ s, f i) ≡ ∑ i ∈ s, g i [ZMOD N] := by
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum fun i hi => (h i hi).dvd

def center (N x : ℤ) : ℤ := if 2 * (x % N) < N then x % N else x % N - N

lemma center_equiv (N x : ℤ) : x ≡ center N x [ZMOD N] := by
  unfold center
  split
  · exact (Int.mod_modEq x N).symm
  · rw [Int.modEq_sub_modulus_iff]
    exact (Int.mod_modEq x N).symm

lemma center_range {N x v : ℤ} (h : x ≡ v [ZMOD N]) (hv : 2 * |x| < N) :
    x = center N v := by
  have hm : 0 < N := by have := abs_nonneg x; omega
  have hr : 2 * |center N v| ≤ N := by
    have ht := Int.emod_lt_of_pos v hm
    have hb := Int.emod_nonneg v hm.ne'
    unfold center
    split <;> rw [abs_eq_max_neg] <;> omega
  by_contra hne
  have hd := (h.trans (center_equiv N v)).dvd
  have hpos : 0 < |center N v - x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hl := Int.le_of_dvd hpos ((dvd_abs _ _).mpr hd)
  have := abs_sub (center N v) x
  omega

end Moeller

/-! ## A general signed coefficient certificate -/

namespace Moeller
open Finset OMA.S_oeis_a086811_c2

def packScore (B : ℤ) (L : ℕ) (a u : Finset ℕ) : ℤ :=
  ∑ s ∈ a.powerset, (∏ p ∈ a \ s, (p : ℤ)) *
    (packPart B L s u 1 + packPart B L s u (-1))

lemma encode_polyScore (B : ℤ) (L : ℕ) {a u : Finset ℕ}
    (ha : ∀ p ∈ a, Nat.Prime p) (hu : ∀ p ∈ u, Nat.Prime p) :
    encode B L (polyScore a u) ≡ packScore B L a u [ZMOD B^(L+1)] := by
  have h := encode_sum B L a.powerset (fun s j => (∏ p ∈ a \ s, (p : ℤ)) *
    (polyPart s u 1 j + polyPart s u (-1) j))
  unfold polyScore packScore
  rw [h]
  refine modEq_sum fun s hs => ?_
  have hp : ∀ p ∈ s, Nat.Prime p := fun _ hx => ha _ (mem_powerset.mp hs hx)
  rw [encode_linear]
  exact ((encode_polyPart B L hp hu 1).add (encode_polyPart B L hp hu (-1))).mul_left _

def roundDigit (B : ℤ) (L : ℕ) (v : ℤ) : ℤ :=
  (2 * center (B^(L+1)) v + B^L) / (2 * B^L)

lemma roundDigit_spec {B v : ℤ} {L : ℕ} {f : ℕ → ℤ}
    (h : 2 * mass L f < B) (he : encode B L f ≡ v [ZMOD B^(L+1)]) :
    roundDigit B L v = f L := by
  have hp : 0 < B := by have := mass_nonneg L f; omega
  have ht := packed_tail h
  have h₁ := neg_le_abs (encode B L f - f L * B^L)
  have h₂ := le_abs_self (encode B L f - f L * B^L)
  rw [roundDigit, ← center_range he (packed_range h), Int.ediv_eq_iff_of_pos (by positivity)]
  constructor <;> linarith only [ht, h₁, h₂]

def packedScore (B : ℤ) (L : ℕ) : ℤ :=
  roundDigit B L (packScore B L (smallOdd L) (bigOdd L))

lemma packedScore_eq {B : ℤ} {L : ℕ}
    (h : 2 * scoreBound L (smallOdd L) (bigOdd L) < B) :
    packedScore B L = localScore L := by
  rw [packedScore, ← polyScore_eq]
  apply roundDigit_spec _ (encode_polyScore B L (smallOdd_prime L) (bigOdd_prime L))
  have := polyScore_bound (smallOdd_prime L) (bigOdd_prime L) L
  omega

def radix (L : ℕ) : ℤ := 2 * scoreBound L (smallOdd L) (bigOdd L) + 1

lemma packedScore_radix (L : ℕ) : packedScore (radix L) L = localScore L := by
  exact packedScore_eq (by unfold radix; omega)

theorem refute_of_packed
    (ha : packedScore (radix 3076) 3076 ≤ -72 * localW 3076)
    (hb : packedScore (radix 1538) 1538 ≤ 576 * localW 1538)
    (hc : 384 * localW 769 ≤ packedScore (radix 769) 769) :
    ¬ (type_of% @OMA.S_oeis_a086811_c2.main) := by
  rw [packedScore_radix] at ha hb hc
  apply refute_of_integer_bounds
  · exact (trim_upper (by decide) (by decide) _).mpr ha
  · exact (trim_upper (by decide) (by decide) _).mpr hb
  · exact (trim_lower (by decide) (by decide) _).mpr hc

end Moeller

/-! ## The prime set, scale, and safe radix in degree 769 -/

namespace Moeller

def candidates769 : Finset ℕ :=
  (Finset.range 770).filter (fun p =>
    (p ≤ 27 ∧ p.Prime) ∨ (27 < p ∧ p.gcd (primorial 27) = 1))

lemma candidates769_eq : Nat.primesLE 769 = candidates769 := by
  ext p
  rw [Nat.mem_primesLE, candidates769, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨Nat.lt_succ_of_le hp, ?_⟩
    rcases le_or_gt p 27 with hl | hl
    · exact Or.inl ⟨hl, h⟩
    · exact Or.inr ⟨hl, h.coprime_iff_not_dvd.mpr
        (fun hd => hl.not_ge (h.dvd_primorial_iff.mp hd))⟩
  · rintro ⟨hp, h⟩
    refine ⟨Nat.le_of_lt_succ hp, ?_⟩
    rcases h with ⟨_, h⟩ | ⟨hl, hc⟩
    · exact h
    by_contra h
    have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) h
    have hm : p.minFac ≤ 27 := by
      by_contra! ha
      have := Nat.pow_le_pow_left (show 28 ≤ p.minFac by omega) 2
      omega
    have hq := Nat.minFac_prime (show p ≠ 1 by omega)
    have hd := Nat.dvd_gcd p.minFac_dvd (hq.dvd_primorial_iff.mpr hm)
    exact hq.not_dvd_one (hc ▸ hd)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localW769 : localW 769 =
    757207117952511365903098943553906919149662960894632073837391451367027113005974568388687343513007421255306068072100529706145588207027997274006444861503278759525201159693705175883264386752444389398015273956929340764473456120879058086566759846110201411027109110897337601173181851238400000000000000000000000000000000000000 := by
  rw [localW, candidates769_eq]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem radix769 : 2 * scoreBound 769 (smallOdd 769) (bigOdd 769) < (2 : ℤ)^1347 := by
  rw [smallOdd, bigOdd, candidates769_eq]
  decide +kernel

end Moeller

/-! ## Share factors between the two choices at each prime -/

namespace Moeller
open Finset

def packLarge (B : ℤ) (L : ℕ) (s u : Finset ℕ) (z : ℤ) : ℤ :=
  modFold (B^(L+1)) (fun p => packS (B^p) (L/p) s (-z) + (p : ℤ)) (ordered u)

def branchSum (B : ℤ) (L : ℕ) (s u a : Finset ℕ) (z : ℤ) : ℤ :=
  ∑ t ∈ a.powerset, (∏ p ∈ a \ t, (p : ℤ)) * packPart B L (t ∪ s) u z

def tree (B : ℤ) (L : ℕ) (z : ℤ) : List ℕ → Finset ℕ → Finset ℕ → ℤ
  | [], s, u => packPart B L s u z
  | q :: qs, s, u =>
    let far := u.filter (fun p => L < p*q)
    let near := u.filter (fun p => p*q ≤ L)
    let x := tree B L z qs s near
    let y := tree B L z qs (insert q s) near
    packLarge B L s far z * ((q:ℤ)*x + y) % (B^(L+1))
end Moeller

/-! ## Large prime contributions independent of future choices -/

namespace Moeller
open Finset PowerSeries

lemma polyS_isolated {p j : ℕ} {s r : Finset ℕ}
    (hs : ∀ q ∈ s, Nat.Prime q) (hr : ∀ q ∈ r, Nat.Prime q)
    (hp : p.Prime) (hd : Disjoint r s) (h : ∀ q ∈ r, p*j < p*q)
    {z : ℤ} (hz : z = 1 ∨ z = -1) :
    polyS (r ∪ s) z j = polyS s z j := by
  have hsr : ∀ q ∈ r ∪ s, Nat.Prime q := fun q hq =>
    (mem_union.mp hq).elim (hr q) (hs q)
  have he : reduceUnit (p*j) (shift p (F (r ∪ s) ^ z)) =
      reduceUnit (p*j) (shift p (F s ^ z)) := by
    rw [map_zpow, map_zpow, map_zpow, map_zpow, isolated hp hs hr h hd]
  have hc : coeff (p*j) (shift p (F (r ∪ s) ^ z)).val =
      coeff (p*j) (shift p (F s ^ z)).val := coeff_cut (congrArg Units.val he)
  rw [shift, dif_neg hp.ne_zero, up_val, up_val, coeff_expand_mul, coeff_expand_mul,
    ← seriesAt_spec hsr j hz, ← seriesAt_spec hs j hz, seriesAt_eq, seriesAt_eq] at hc
  exact Int.cast_injective (α := ℚ) hc

lemma packS_isolated (B : ℤ) {L p : ℕ} {s r : Finset ℕ}
    (hs : ∀ q ∈ s, Nat.Prime q) (hr : ∀ q ∈ r, Nat.Prime q)
    (hp : p.Prime) (hd : Disjoint r s) (h : ∀ q ∈ r, L < p*q)
    {z : ℤ} (hz : z = 1 ∨ z = -1) :
    packS (B^p) (L/p) (r ∪ s) z ≡ packS (B^p) (L/p) s z [ZMOD B^(L+1)] := by
  have hsr : ∀ q ∈ r ∪ s, Nat.Prime q := fun q hq =>
    (mem_union.mp hq).elim (hr q) (hs q)
  have he : encode (B^p) (L/p) (polyS (r ∪ s) z) = encode (B^p) (L/p) (polyS s z) := by
    refine sum_congr rfl fun j hj => ?_
    have hj' : p*j ≤ L := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hp.pos).mp (Nat.le_of_lt_succ (mem_range.mp hj))
    rw [polyS_isolated hs hr hp hd (fun q hq => hj'.trans_lt (h q hq)) hz]
  have hc := encode_polyS (B^p) (L/p) hsr z
  rw [he] at hc
  apply (hc.symm.trans (encode_polyS _ _ hs z)).of_dvd
  rw [← pow_mul]
  apply pow_dvd_pow
  rw [Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self _)

end Moeller

namespace Moeller
open Finset

lemma product_packLarge (B : ℤ) (L : ℕ) (s u : Finset ℕ) (z : ℤ)
    (f : ℕ → ℤ) (h : ∀ p ∈ u, f p ≡ packS (B^p) (L/p) s (-z) + (p : ℤ) [ZMOD B^(L+1)]) :
    (∏ p ∈ u, f p) ≡ packLarge B L s u z [ZMOD B^(L+1)] := by
  have hp : ∀ p ∈ u.sort (· ≤ ·), f p ≡ packS (B^p) (L/p) s (-z) + (p : ℤ)
      [ZMOD B^(L+1)] := by simpa using h
  have he := modFold_spec _ _ _ _ hp
  rw [← List.prod_toFinset _ (u.sort_nodup _), sort_toFinset] at he
  rwa [packLarge, ordered_eq]

lemma packLarge_split (B : ℤ) (L : ℕ) {s t u v : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p)
    (hv : ∀ p ∈ v, Nat.Prime p) (hd : Disjoint t s) (huv : Disjoint v u)
    (h : ∀ p ∈ v, ∀ q ∈ t, L < p*q) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    packLarge B L (t ∪ s) (v ∪ u) z ≡ packLarge B L s v z *
      packLarge B L (t ∪ s) u z [ZMOD B^(L+1)] := by
  let f := fun p : ℕ => packS (B^p) (L/p) (t ∪ s) (-z) + (p : ℤ)
  have hh := product_packLarge B L (t ∪ s) (v ∪ u) z f (fun _ _ => Int.ModEq.refl _)
  rw [prod_union huv] at hh
  have hn : -z = 1 ∨ -z = -1 := by omega
  refine hh.symm.trans ((product_packLarge B L s v z f ?_).mul
    (product_packLarge B L (t ∪ s) u z f (fun _ _ => Int.ModEq.refl _)))
  intro p hp
  exact (packS_isolated B hs ht (hv p hp) hd (h p hp) hn).add_right _

lemma branch_factor (B : ℤ) (L : ℕ) {s a u v : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (ha : ∀ p ∈ a, Nat.Prime p)
    (hv : ∀ p ∈ v, Nat.Prime p) (hd : Disjoint a s) (huv : Disjoint v u)
    (h : ∀ p ∈ v, ∀ q ∈ a, L < p*q) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    branchSum B L s (v ∪ u) a z ≡ packLarge B L s v z *
      branchSum B L s u a z [ZMOD B^(L+1)] := by
  rw [branchSum, branchSum, mul_sum]
  refine modEq_sum fun t ht => ?_
  have hta := mem_powerset.mp ht
  have ht' : ∀ p ∈ t, Nat.Prime p := fun p hp => ha p (hta hp)
  have hsplit := packLarge_split B L hs ht' hv (hd.mono_left hta) huv
    (fun p hp q hq => h p hp q (hta hq)) hz
  rw [mul_left_comm (packLarge B L s v z)]
  refine Int.ModEq.mul_left _ ?_
  change (packS B L (t ∪ s) z * packLarge B L (t ∪ s) (v ∪ u) z) % (B^(L+1)) ≡
    packLarge B L s v z * ((packS B L (t ∪ s) z * packLarge B L (t ∪ s) u z) % (B^(L+1)))
    [ZMOD B^(L+1)]
  refine (Int.mod_modEq _ _).trans ((hsplit.mul_left _).trans ?_)
  rw [mul_left_comm]
  exact (Int.mod_modEq _ _).symm.mul_left _

end Moeller

namespace Moeller
open Finset

lemma branch_insert (B : ℤ) (L : ℕ) (s u : Finset ℕ) (z : ℤ)
    {q : ℕ} {a : Finset ℕ} (hq : q ∉ a) :
    branchSum B L s u (insert q a) z =
      (q : ℤ) * branchSum B L s u a z + branchSum B L (insert q s) u a z := by
  unfold branchSum
  rw [sum_powerset_insert hq, mul_sum]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have hn := notMem_mono (mem_powerset.mp ht) hq
    rw [insert_sdiff_of_notMem _ hn, prod_insert (notMem_mono sdiff_subset hq), mul_assoc]
  · refine sum_congr rfl fun t _ => ?_
    rw [insert_sdiff_insert, sdiff_insert_of_notMem hq, insert_union, union_insert]

lemma split_near (u : Finset ℕ) (L q : ℕ) :
    (u.filter (fun p => L < p*q)) ∪ (u.filter (fun p => p*q ≤ L)) = u ∧
    Disjoint (u.filter (fun p => L < p*q)) (u.filter (fun p => p*q ≤ L)) := by
  constructor
  · ext p
    simp only [mem_union, mem_filter, ← and_or_left, lt_or_ge, and_true]
  · exact disjoint_left.mpr fun _ h k => (not_lt_of_ge (mem_filter.mp k).2) (mem_filter.mp h).2

lemma tree_combine (B : ℤ) (L : ℕ) (z : ℤ) (q : ℕ) (qs : List ℕ) (s u : Finset ℕ)
    (hn : q ∉ qs.toFinset)
    (hx : branchSum B L s (u.filter (fun p => p*q ≤ L)) qs.toFinset z ≡
      tree B L z qs s (u.filter (fun p => p*q ≤ L)) [ZMOD B^(L+1)])
    (hy : branchSum B L (insert q s) (u.filter (fun p => p*q ≤ L)) qs.toFinset z ≡
      tree B L z qs (insert q s) (u.filter (fun p => p*q ≤ L)) [ZMOD B^(L+1)]) :
    packLarge B L s (u.filter (fun p => L < p*q)) z *
      branchSum B L s (u.filter (fun p => p*q ≤ L)) (insert q qs.toFinset) z ≡
      tree B L z (q :: qs) s u [ZMOD B^(L+1)] := by
  rw [branch_insert _ _ _ _ _ hn, tree]
  exact (((hx.mul_left _).add hy).mul_left _).trans (Int.mod_modEq _ _).symm

end Moeller

namespace Moeller
open Finset

lemma branch_split (B : ℤ) (L : ℕ) {q : ℕ} {a s u : Finset ℕ} {z : ℤ}
    (hz : z = 1 ∨ z = -1) (hs : ∀ p ∈ s, Nat.Prime p)
    (ha : ∀ p ∈ insert q a, Nat.Prime p) (hu : ∀ p ∈ u, Nat.Prime p)
    (hd : Disjoint (insert q a) s) (hle : ∀ r ∈ a, q < r) :
    branchSum B L s u (insert q a) z ≡
      packLarge B L s (u.filter (fun p => L < p*q)) z *
      branchSum B L s (u.filter (fun p => p*q ≤ L)) (insert q a) z [ZMOD B^(L+1)] := by
  obtain ⟨he, hd'⟩ := split_near u L q
  have hv : ∀ p ∈ u.filter (fun p => L < p*q), Nat.Prime p :=
    fun _ h => hu _ (mem_filter.mp h).1
  have hh : ∀ p ∈ u.filter (fun p => L < p*q), ∀ r ∈ insert q a, L < p*r := by
    intro p hp r hr
    have he' : q ≤ r := (mem_insert.mp hr).elim (fun e => le_of_eq e.symm)
      (fun hm => (hle r hm).le)
    exact (mem_filter.mp hp).2.trans_le (Nat.mul_le_mul_left _ he')
  have h := branch_factor B L hs ha hv hd hd' hh hz
  rwa [he] at h

lemma tree_correct (B : ℤ) (L : ℕ) {z : ℤ} (hz : z = 1 ∨ z = -1)
    (qs : List ℕ) (s u : Finset ℕ)
    (ho : qs.Pairwise (· < ·))
    (ha : ∀ p ∈ qs.toFinset, Nat.Prime p) (hs : ∀ p ∈ s, Nat.Prime p)
    (hu : ∀ p ∈ u, Nat.Prime p) (hd : Disjoint qs.toFinset s) :
    branchSum B L s u qs.toFinset z ≡ tree B L z qs s u [ZMOD B^(L+1)] := by
  induction qs generalizing s u with
  | nil => simp [branchSum, tree]
  | cons q qs ih =>
    obtain ⟨hlt, ho⟩ := List.pairwise_cons.mp ho
    have hne : q ∉ qs.toFinset := fun h => (lt_irrefl q) (hlt q (List.mem_toFinset.mp h))
    rw [List.toFinset_cons] at ha hd ⊢
    refine (branch_split B L hz hs ha hu hd (fun r h => hlt r (List.mem_toFinset.mp h))).trans ?_
    obtain ⟨_, hd'⟩ := disjoint_insert_left.mp hd
    have ha' : ∀ p ∈ qs.toFinset, Nat.Prime p :=
      fun p h => ha p (mem_insert_of_mem h)
    have hu' : ∀ p ∈ u.filter (fun p => p*q ≤ L), Nat.Prime p :=
      fun _ h => hu _ (mem_filter.mp h).1
    have hs' : ∀ p ∈ insert q s, Nat.Prime p := by
      simpa using And.intro (ha q (mem_insert_self ..)) hs
    exact tree_combine B L z q qs s u hne (ih _ _ ho ha' hs hu' hd')
      (ih _ _ ho ha' hs' hu' (disjoint_insert_right.mpr ⟨hne, hd'⟩))

lemma tree_start (B : ℤ) (L : ℕ) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    branchSum B L ∅ (bigOdd L) (smallOdd L) z ≡
      tree B L z (ordered (smallOdd L)) ∅ (bigOdd L) [ZMOD B^(L+1)] := by
  rw [ordered_eq]
  have h := tree_correct B L hz ((smallOdd L).sort (· ≤ ·)) ∅ (bigOdd L)
    (List.sortedLT_iff_pairwise.mp (smallOdd L).sortedLT_sort)
    (by simpa using smallOdd_prime L) (by simp) (bigOdd_prime L) (by simp)
  rwa [sort_toFinset] at h

lemma tree_encode (B : ℤ) (L : ℕ) :
    encode B L (polyScore (smallOdd L) (bigOdd L)) ≡
      tree B L 1 (ordered (smallOdd L)) ∅ (bigOdd L) +
        tree B L (-1) (ordered (smallOdd L)) ∅ (bigOdd L) [ZMOD B^(L+1)] := by
  refine (encode_polyScore B L (smallOdd_prime L) (bigOdd_prime L)).trans ?_
  have h := (tree_start B L (Or.inl rfl)).add (tree_start B L (Or.inr rfl))
  simpa only [branchSum, union_empty, packScore, mul_add, sum_add_distrib] using h

end Moeller

/-! ## Bounds for sums with a fixed prefix -/

namespace Moeller
open Finset

def rawBlock (s u a : Finset ℕ) (z : ℤ) (j : ℕ) : ℤ :=
  ∑ t ∈ a.powerset, (∏ p ∈ a \ t, (p : ℤ)) * polyPart (t ∪ s) u z j

lemma rawBlock_bound {s a u P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ u, Nat.Prime p)
    (ha : a ⊆ P) (hs : s ⊆ P) (L : ℕ) (z : ℤ) :
    mass L (rawBlock s u a z) ≤ scoreBound L P u := by
  refine (mass_sum L a.powerset (fun t j =>
    (∏ p ∈ a \ t, (p : ℤ)) * polyPart (t ∪ s) u z j)).trans ?_
  calc
    _ ≤ ∑ t ∈ a.powerset, (∏ p ∈ a \ t, (p : ℤ)) * partBound L P u := by
      refine sum_le_sum fun t ht => ?_
      have h : t ∪ s ⊆ P := union_subset ((mem_powerset.mp ht).trans ha) hs
      have hw : 0 ≤ ∏ p ∈ a \ t, (p : ℤ) := prod_nonneg fun _ _ => Int.natCast_nonneg _
      simp only [mass, abs_mul, abs_of_nonneg hw, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (polyPart_bound hP hu h L z) hw
    _ ≤ _ := by
      rw [← sum_mul, sum_missing, scoreBound]
      have h0 := (mass_nonneg _ _).trans (polyPart_bound hP hu hs L z)
      refine mul_le_mul_of_nonneg_right ?_ h0
      have hp : 0 ≤ ∏ p ∈ P, ((p : ℤ) + 1) := prod_nonneg fun _ _ => by positivity
      refine le_trans ?_ (le_mul_of_one_le_left hp (by decide : (1 : ℤ) ≤ 2))
      exact prod_le_prod_of_subset_of_one_le ha (fun _ _ => by positivity)
        (fun _ _ _ => le_add_of_nonneg_left (Int.natCast_nonneg _))

end Moeller

/-! ## Split the choices for 3 and 5 -/

namespace Moeller
open Finset

def rest769 : Finset ℕ := {7, 11, 13, 17, 19, 23}

def pair769 (s : Finset ℕ) : ℤ :=
  rawBlock s (bigOdd 769) rest769 1 769 + rawBlock s (bigOdd 769) rest769 (-1) 769

lemma rawBlock_insert (s u : Finset ℕ) (z : ℤ) (j : ℕ)
    {q : ℕ} {a : Finset ℕ} (hq : q ∉ a) :
    rawBlock s u (insert q a) z j =
      (q : ℤ) * rawBlock s u a z j + rawBlock (insert q s) u a z j := by
  unfold rawBlock
  rw [sum_powerset_insert hq, mul_sum]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have hn := notMem_mono (mem_powerset.mp ht) hq
    rw [insert_sdiff_of_notMem _ hn, prod_insert (notMem_mono sdiff_subset hq), mul_assoc]
  · refine sum_congr rfl fun t _ => ?_
    rw [insert_sdiff_insert, sdiff_insert_of_notMem hq, insert_union, union_insert]

lemma polyScore_blocks (a u : Finset ℕ) (j : ℕ) :
    polyScore a u j = rawBlock ∅ u a 1 j + rawBlock ∅ u a (-1) j := by
  simp only [polyScore, rawBlock, union_empty, mul_add, sum_add_distrib]

lemma small769_eq : smallOdd 769 = insert 3 (insert 5 rest769) := by
  rw [smallOdd, candidates769_eq]
  decide +kernel

lemma poly_split769 : polyScore (smallOdd 769) (bigOdd 769) 769 =
    15 * pair769 ∅ + 5 * pair769 {3} + 3 * pair769 {5} + pair769 {3,5} := by
  have h3 : 3 ∉ insert 5 rest769 := by decide
  have h5 : 5 ∉ rest769 := by decide
  rw [small769_eq, polyScore_blocks]
  simp only [rawBlock_insert _ _ _ _ h3, rawBlock_insert _ _ _ _ h5,
    insert_comm 5 3, Nat.cast_ofNat, pair769]
  simp only [LawfulSingleton.insert_empty_eq]
  ring

end Moeller

namespace Moeller
open Finset

lemma rawBlock_encode (B : ℤ) (L : ℕ) {s u a : Finset ℕ}
    (ha : ∀ p ∈ a, Nat.Prime p) (hs : ∀ p ∈ s, Nat.Prime p)
    (hu : ∀ p ∈ u, Nat.Prime p) (z : ℤ) :
    encode B L (rawBlock s u a z) ≡ branchSum B L s u a z [ZMOD B^(L+1)] := by
  have h := encode_sum B L a.powerset
    (fun t j => (∏ p ∈ a \ t, (p : ℤ)) * polyPart (t ∪ s) u z j)
  unfold rawBlock branchSum
  rw [h]
  refine modEq_sum fun t ht => ?_
  have hp : ∀ p ∈ t ∪ s, Nat.Prime p :=
    fun p h => (mem_union.mp h).elim (fun k => ha p (mem_powerset.mp ht k)) (hs p)
  simp only [encode, mul_assoc, ← mul_sum]
  exact (encode_polyPart B L hp hu z).mul_left _

lemma read_block (B : ℤ) (L : ℕ) {qs : List ℕ} {s u P : Finset ℕ} {z : ℤ}
    (ho : qs.Pairwise (· < ·)) (hd : Disjoint qs.toFinset s)
    (hP : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ u, Nat.Prime p)
    (ha : qs.toFinset ⊆ P) (hs : s ⊆ P) (hz : z = 1 ∨ z = -1)
    (hb : 2 * scoreBound L P u < B) :
    rawBlock s u qs.toFinset z L = roundDigit B L (tree B L z qs s u) := by
  have ha' : ∀ p ∈ qs.toFinset, Nat.Prime p := fun p h => hP p (ha h)
  have hs' : ∀ p ∈ s, Nat.Prime p := fun p h => hP p (hs h)
  have he := (rawBlock_encode B L ha' hs' hu z).trans
    (tree_correct B L hz qs s u ho ha' hs' hu hd)
  have hm := rawBlock_bound hP hu ha hs L z
  exact (roundDigit_spec (by omega) he).symm

lemma raw769 {s : Finset ℕ} (hs : s ⊆ {3,5}) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    rawBlock s (bigOdd 769) rest769 z 769 =
      roundDigit (2^1347) 769 (tree (2^1347) 769 z [7,11,13,17,19,23] s (bigOdd 769)) := by
  have hd : Disjoint ([7,11,13,17,19,23] : List ℕ).toFinset s :=
    Disjoint.mono_right hs (by decide)
  have ha : ([7,11,13,17,19,23] : List ℕ).toFinset ⊆ smallOdd 769 := by
    rw [small769_eq]
    decide
  have hs' : s ⊆ smallOdd 769 := hs.trans (by rw [small769_eq]; decide)
  have he : rest769 = ([7,11,13,17,19,23] : List ℕ).toFinset := by decide
  rw [he]
  exact read_block _ _ (by decide) hd (smallOdd_prime _) (bigOdd_prime _) ha hs' hz radix769

lemma pair769_eq {s : Finset ℕ} (hs : s ⊆ {3,5}) :
    pair769 s =
      roundDigit (2^1347) 769 (tree (2^1347) 769 1 [7,11,13,17,19,23] s (bigOdd 769)) +
      roundDigit (2^1347) 769 (tree (2^1347) 769 (-1) [7,11,13,17,19,23] s (bigOdd 769)) := by
  exact congrArg₂ (· + ·) (raw769 hs (Or.inl rfl)) (raw769 hs (Or.inr rfl))

end Moeller

/-! Change the radix of a packed signed polynomial before restoring outer factors. -/
namespace Moeller
open Finset

def digits (B : ℤ) (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range n, f i * B^i

def widen (B C : ℤ) : ℕ → ℕ → ℤ → ℤ
  | 0, _, v => v
  | fuel+1, n, v =>
    if n ≤ 1 then v else
      let d := n/2
      let low := center (B^d) v
      widen B C fuel d low + C^d * widen B C fuel (n-d) ((v-low) / B^d)

lemma digits_add (B : ℤ) (d e : ℕ) (f : ℕ → ℤ) :
    digits B (d+e) f = digits B d f + B^d * digits B e (fun i => f (d+i)) := by
  unfold digits
  rw [sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add]
  ring

lemma digits_range {B : ℤ} {n : ℕ} {f : ℕ → ℤ}
    (h : 2 * (∑ i ∈ range n, |f i|) < B) :
    2 * |digits B n f| < B^n := by
  cases n with
  | zero => simp [digits]
  | succ n => exact packed_range (B := B) (L := n) (f := f) h

lemma digits_parts {B : ℤ} {d e : ℕ} {f : ℕ → ℤ}
    (h : 2 * (∑ i ∈ range (d+e), |f i|) < B) :
    2 * (∑ i ∈ range d, |f i|) < B ∧
    2 * (∑ i ∈ range e, |f (d+i)|) < B := by
  rw [sum_range_add] at h
  have h₁ : 0 ≤ ∑ i ∈ range d, |f i| := sum_nonneg fun _ _ => abs_nonneg _
  have h₂ : 0 ≤ ∑ i ∈ range e, |f (d+i)| := sum_nonneg fun _ _ => abs_nonneg _
  omega

lemma digits_low {B : ℤ} {d : ℕ} {f : ℕ → ℤ}
    (h : 2 * (∑ i ∈ range d, |f i|) < B) (y : ℤ) :
    center (B^d) (digits B d f + B^d * y) = digits B d f := by
  symm
  apply center_range _ (digits_range h)
  rw [Int.modEq_iff_dvd, add_sub_cancel_left]
  exact dvd_mul_right _ _

lemma widen_digits (B C : ℤ) (fuel n : ℕ) (f : ℕ → ℤ)
    (hn : n ≤ fuel) (h : 2 * (∑ i ∈ range n, |f i|) < B) :
    widen B C fuel n (digits B n f) = digits C n f := by
  induction fuel generalizing n f with
  | zero =>
    have : n = 0 := by omega
    simp [this, widen, digits]
  | succ fuel ih =>
    rw [widen]
    split
    · rename_i hsmall
      rcases (show n = 0 ∨ n = 1 by omega) with h0 | h1
      · simp [h0, digits]
      · simp [h1, digits]
    · let d := n/2
      let e := n-d
      have hde : d + e = n := by unfold e d; omega
      have hp : 0 < B := by
        have : 0 ≤ ∑ i ∈ range n, |f i| := sum_nonneg fun _ _ => abs_nonneg _
        omega
      have hh := digits_parts (d := d) (e := e) (f := f) (B := B) (by rwa [hde])
      have hd : d ≤ fuel := by unfold d; omega
      have he : e ≤ fuel := by unfold e d; omega
      have es (b : ℤ) := (congrArg (fun m => digits b m f) hde.symm).trans (digits_add b d e f)
      dsimp only
      rw [es B, es C, digits_low hh.1, add_sub_cancel_left,
        Int.mul_ediv_cancel_left _ (pow_pos hp d).ne', ih d f hd hh.1, ih e _ he hh.2]

theorem widen_encode {B v : ℤ} (C : ℤ) {L : ℕ} {f : ℕ → ℤ}
    (h : 2 * mass L f < B) (he : encode B L f ≡ v [ZMOD B^(L+1)]) :
    widen B C (L+1) (L+1) (center (B^(L+1)) v) = encode C L f := by
  rw [← center_range he (packed_range h)]
  exact widen_digits B C (L+1) (L+1) f le_rfl h

end Moeller

namespace Moeller
open Finset

def wideTree (B C : ℤ) (L : ℕ) (z : ℤ) (qs : List ℕ) (s u v : Finset ℕ) : ℤ :=
  let x := tree B L z qs s u
  packLarge C L s v z * widen B C (L+1) (L+1) (center (B^(L+1)) x)

theorem read_wideTree (B C : ℤ) (L : ℕ) {qs : List ℕ} {s u v P : Finset ℕ} {z : ℤ}
    (ho : qs.Pairwise (· < ·)) (hd : Disjoint qs.toFinset s) (huv : Disjoint v u)
    (hP : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ u, Nat.Prime p) (hv : ∀ p ∈ v, Nat.Prime p)
    (ha : qs.toFinset ⊆ P) (hs : s ⊆ P) (hz : z = 1 ∨ z = -1)
    (hfar : ∀ p ∈ v, ∀ q ∈ qs.toFinset, L < p*q)
    (hb : 2 * scoreBound L P u < B) (hc : 2 * scoreBound L P (v ∪ u) < C) :
    rawBlock s (v ∪ u) qs.toFinset z L = roundDigit C L (wideTree B C L z qs s u v) := by
  have ha' : ∀ p ∈ qs.toFinset, Nat.Prime p := fun p h => hP p (ha h)
  have hs' : ∀ p ∈ s, Nat.Prime p := fun p h => hP p (hs h)
  have hfull : ∀ p ∈ v ∪ u, Nat.Prime p :=
    fun p h => (mem_union.mp h).elim (hv p) (hu p)
  have hinner := (rawBlock_encode B L ha' hs' hu z).trans
    (tree_correct B L hz qs s u ho ha' hs' hu hd)
  have hm := rawBlock_bound hP hu ha hs L z
  have hm' := rawBlock_bound hP hfull ha hs L z
  have he := (rawBlock_encode C L ha' hs' hfull z).trans
    (branch_factor C L hs' ha' hv hd huv hfar hz)
  symm
  refine roundDigit_spec (by omega) ?_
  unfold wideTree
  dsimp only
  rw [widen_encode C (by omega) hinner]
  exact he.trans ((rawBlock_encode C L ha' hs' hu z).symm.mul_left _)

end Moeller

/- Timing the inner modular evaluation for one signed block. -/
namespace Moeller

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem near1538 : roundDigit (2^602) 1538
    (tree (2^602) 1538 (-1) [19,23,29,31,37] {3,5,7,11,13,17}
      {41,43,47,53,59,61,67,71,73,79}) =
    -84982979772391242836727073 := by
  decide +kernel

end Moeller

namespace Moeller

def small1538 : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37}

def inner1538 : Finset ℕ := {41,43,47,53,59,61,67,71,73,79}

def outer1538 : Finset ℕ :=
  (Finset.range 1539).filter (fun p => 79 < p ∧ p.gcd (primorial 39) = 1)

end Moeller

/-! Split the omitted-prime weights at any disjoint prefix. -/
namespace Moeller
open Finset

lemma rawBlock_prefix (s u : Finset ℕ) (z : ℤ) (j : ℕ) {a b : Finset ℕ}
    (hd : Disjoint a b) :
    rawBlock s u (a ∪ b) z j =
      ∑ t ∈ a.powerset, (∏ p ∈ a \ t, (p : ℤ)) * rawBlock (t ∪ s) u b z j := by
  induction a using Finset.induction_on generalizing s with
  | empty => simp
  | @insert q a hq ih =>
    obtain ⟨hb, hd⟩ := disjoint_insert_left.mp hd
    have hn : q ∉ a ∪ b := fun h => (mem_union.mp h).elim hq hb
    rw [insert_union, rawBlock_insert _ _ _ _ hn, ih s hd, ih (insert q s) hd,
      sum_powerset_insert hq, mul_sum]
    congr 1
    · refine sum_congr rfl fun t ht => ?_
      have hnt := notMem_mono (mem_powerset.mp ht) hq
      rw [insert_sdiff_of_notMem _ hnt, prod_insert (notMem_mono sdiff_subset hq), mul_assoc]
    · refine sum_congr rfl fun t _ => ?_
      rw [insert_sdiff_insert, sdiff_insert_of_notMem hq, insert_union, union_insert]

lemma polyScore_prefix (u : Finset ℕ) (j : ℕ) {a b : Finset ℕ}
    (hd : Disjoint a b) :
    polyScore (a ∪ b) u j = ∑ s ∈ a.powerset, (∏ p ∈ a \ s, (p : ℤ)) *
      (rawBlock s u b 1 j + rawBlock s u b (-1) j) := by
  rw [polyScore_blocks, rawBlock_prefix _ _ _ _ hd, rawBlock_prefix _ _ _ _ hd]
  simp only [union_empty, mul_add, sum_add_distrib]

def prefix1538 : Finset ℕ := {3,5,7,11,13,17}

def free1538 : List ℕ := [19,23,29,31,37]

lemma split1538 (u : Finset ℕ) :
    polyScore small1538 u 1538 = ∑ s ∈ prefix1538.powerset,
      (∏ p ∈ prefix1538 \ s, (p : ℤ)) *
      (rawBlock s u free1538.toFinset 1 1538 + rawBlock s u free1538.toFinset (-1) 1538) := by
  have hp : small1538 = prefix1538 ∪ free1538.toFinset := by decide
  rw [hp]
  exact polyScore_prefix u 1538 (by decide)

end Moeller

namespace Moeller
open Finset

def candidates1538 : Finset ℕ :=
  (Finset.range 1539).filter (fun p =>
    (p ≤ 39 ∧ p.Prime) ∨ (39 < p ∧ p.gcd (primorial 39) = 1))

lemma candidates1538_eq : Nat.primesLE 1538 = candidates1538 := by
  ext p
  rw [Nat.mem_primesLE, candidates1538, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨Nat.lt_succ_of_le hp, ?_⟩
    rcases le_or_gt p 39 with hl | hl
    · exact Or.inl ⟨hl, h⟩
    · exact Or.inr ⟨hl, h.coprime_iff_not_dvd.mpr
        (fun hd => hl.not_ge (h.dvd_primorial_iff.mp hd))⟩
  · rintro ⟨hp, h⟩
    refine ⟨Nat.le_of_lt_succ hp, ?_⟩
    rcases h with ⟨_, h⟩ | ⟨hl, hc⟩
    · exact h
    by_contra h
    have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) h
    have hm : p.minFac ≤ 39 := by
      by_contra! ha
      have := Nat.pow_le_pow_left (show 40 ≤ p.minFac by omega) 2
      omega
    have hq := Nat.minFac_prime (show p ≠ 1 by omega)
    have hd := Nat.dvd_gcd p.minFac_dvd (hq.dvd_primorial_iff.mpr hm)
    exact hq.not_dvd_one (hc ▸ hd)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma small1538_eq : smallOdd 1538 = small1538 := by
  rw [smallOdd, candidates1538_eq]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma big1538_eq : bigOdd 1538 = outer1538 ∪ inner1538 := by
  rw [bigOdd, candidates1538_eq]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localW1538 : localW 1538 =
    303924121925915247168348372402315190619106984285490276268694409811254917515076890809038367685596222896072386876615474384181237610729604376551800214791613116244182704620781091552045244748506944999689826210383778492728910649915478598188466458922675235160889340914891834385295970711097736861281300980733263328328893052645867288468492313984601157802870538064659582845825547834078698144187845297715071557576688066088683969203281759521180396262560485807639301487621007717205006805006691434196326980979877052346409981414358464289882764705331853087205946566612947022818323936051200000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [localW, candidates1538_eq]
  decide +kernel

lemma small1538_prime : ∀ p ∈ small1538, Nat.Prime p := by
  rw [← small1538_eq]
  exact smallOdd_prime _

lemma outer1538_prime : ∀ p ∈ outer1538, Nat.Prime p := by
  intro p hp
  apply bigOdd_prime 1538 p
  rw [big1538_eq]
  exact mem_union_left _ hp

lemma inner1538_prime : ∀ p ∈ inner1538, Nat.Prime p := by
  intro p hp
  apply bigOdd_prime 1538 p
  rw [big1538_eq]
  exact mem_union_right _ hp

lemma disjoint1538 : Disjoint outer1538 inner1538 := by
  have h : ∀ p ∈ inner1538, p ≤ 79 := by decide
  exact disjoint_left.mpr fun p ho hi => (h p hi).not_gt (mem_filter.mp ho).2.1

lemma far1538 :
    ∀ p ∈ outer1538, ∀ q ∈ ([19,23,29,31,37] : List ℕ).toFinset, 1538 < p*q := by
  intro p hp q hq
  have hp' : 79 < p := (mem_filter.mp hp).2.1
  have hne : p ≠ 80 := fun e => (by decide : ¬Nat.Prime 80) (e ▸ outer1538_prime p hp)
  have h : ∀ a ∈ ([19,23,29,31,37] : List ℕ).toFinset, 19 ≤ a := by decide
  have hmin : 1538 < 81 * 19 := by decide
  exact hmin.trans_le (Nat.mul_le_mul (by omega) (h q hq))

end Moeller

namespace Moeller
open Finset

lemma sBound_truncate {n K : ℕ} (hn : n ≤ K) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 0 < p) : sBound n P = sBound n (P.filter (· ≤ K)) := by
  unfold sBound
  symm
  refine prod_subset (powerset_mono.mpr (filter_subset _ _)) ?_
  intro v hv hnmem
  have hsub := mem_powerset.mp hv
  have hpos : 0 < ∏ p ∈ v, p := prod_pos fun p hp => hP p (hsub hp)
  have hvlarge : n < ∏ p ∈ v, p := by
    by_contra! hle
    apply hnmem
    refine mem_powerset.mpr fun p hp => mem_filter.mpr ⟨hsub hp, ?_⟩
    exact (Nat.le_of_dvd hpos (dvd_prod_of_mem (fun i : ℕ => i) hp)).trans (hle.trans hn)
  simp [Nat.div_eq_of_lt hvlarge]

def outerMass (L : ℕ) (P V : Finset ℕ) : ℤ :=
  ∏ p ∈ V, (sBound (L/p) P + (p : ℤ))

def groupMass (L K : ℕ) (P V : Finset ℕ) : ℤ :=
  ∏ k ∈ range (K+1), ∏ p ∈ V with L/p = k,
    (sBound k (P.filter (· ≤ K)) + (p : ℤ))

lemma outerMass_grouped {L K : ℕ} {P V : Finset ℕ}
    (hP : ∀ p ∈ P, 0 < p) (hk : ∀ p ∈ V, L/p ≤ K) :
    outerMass L P V = groupMass L K P V := by
  have h : ∀ p ∈ V, L/p ∈ range (K+1) :=
    fun p hp => mem_range.mpr (Nat.lt_succ_of_le (hk p hp))
  unfold outerMass groupMass
  rw [← prod_fiberwise_of_maps_to (g := fun p => L/p) h]
  refine prod_congr rfl fun k _ => prod_congr rfl fun p hp => ?_
  obtain ⟨hp, he⟩ := mem_filter.mp hp
  rw [sBound_truncate (hk p hp) hP, he]

lemma scoreBound_union (L : ℕ) (P : Finset ℕ) {V U : Finset ℕ}
    (hd : Disjoint V U) :
    2 * scoreBound L P (V ∪ U) = (2 * scoreBound L P U) * outerMass L P V := by
  unfold scoreBound partBound outerMass
  rw [prod_union hd]
  ring

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
lemma outer1538_limit : ∀ p ∈ outer1538, 1538/p ≤ 18 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
theorem groupMass1538 :
    0 < groupMass 1538 18 small1538 outer1538 ∧
    groupMass 1538 18 small1538 outer1538 < (2 : ℤ)^2113 := by
  decide +kernel

theorem fullRadix_from_inner1538
    (hin : 2 * scoreBound 1538 small1538 inner1538 < (2 : ℤ)^602)
    (hd : Disjoint outer1538 inner1538) :
    2 * scoreBound 1538 small1538 (outer1538 ∪ inner1538) < (2 : ℤ)^2715 := by
  have hP : ∀ p ∈ small1538, 0 < p := by decide
  rw [scoreBound_union _ _ hd, outerMass_grouped hP outer1538_limit]
  obtain ⟨hpos, hlt⟩ := groupMass1538
  calc
    _ < 2^602 * groupMass 1538 18 small1538 outer1538 :=
      mul_lt_mul_of_pos_right hin hpos
    _ < (2 : ℤ)^602 * 2^2113 := mul_lt_mul_of_pos_left hlt (by positivity)
    _ = (2 : ℤ)^2715 := (pow_add (2 : ℤ) 602 2113).symm

end Moeller

namespace Moeller

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem innerRadix1538 : 2 * scoreBound 1538 small1538 inner1538 < (2 : ℤ)^602 := by
  decide +kernel

end Moeller

namespace Moeller
open Finset

def small3076 : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53}

def inner3076 : Finset ℕ := {59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157}

def outer3076 : Finset ℕ :=
  (Finset.range 3077).filter (fun p => 161 < p ∧ p.gcd (primorial 55) = 1)

def candidates3076 : Finset ℕ :=
  (Finset.range 3077).filter (fun p =>
    (p ≤ 55 ∧ p.Prime) ∨ (55 < p ∧ p.gcd (primorial 55) = 1))

lemma candidates3076_eq : Nat.primesLE 3076 = candidates3076 := by
  ext p
  rw [Nat.mem_primesLE, candidates3076, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨Nat.lt_succ_of_le hp, ?_⟩
    rcases le_or_gt p 55 with hl | hl
    · exact Or.inl ⟨hl, h⟩
    · exact Or.inr ⟨hl, h.coprime_iff_not_dvd.mpr
        (fun hd => hl.not_ge (h.dvd_primorial_iff.mp hd))⟩
  · rintro ⟨hp, h⟩
    refine ⟨Nat.le_of_lt_succ hp, ?_⟩
    rcases h with ⟨_, h⟩ | ⟨hl, hc⟩
    · exact h
    by_contra h
    have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) h
    have hm : p.minFac ≤ 55 := by
      by_contra! ha
      have := Nat.pow_le_pow_left (show 56 ≤ p.minFac by omega) 2
      omega
    have hq := Nat.minFac_prime (show p ≠ 1 by omega)
    have hd := Nat.dvd_gcd p.minFac_dvd (hq.dvd_primorial_iff.mpr hm)
    exact hq.not_dvd_one (hc ▸ hd)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 34000000 in
lemma small3076_eq : smallOdd 3076 = small3076 := by
  rw [smallOdd, candidates3076_eq]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 34000000 in
lemma big3076_eq : bigOdd 3076 = outer3076 ∪ inner3076 := by
  rw [bigOdd, candidates3076_eq]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 34000000 in
theorem localW3076 : localW 3076 =
    661449195621619153726452481905237003387430005019185466354324341478036148294397915227649704303846200666124793267471541869264195603785907196675070955114018434261104579657832558673597376553067022554824916475139643488255368466084808044269504754063960207599704942007873048893357309804295218399578049923929934767865620868889115125648306684631590460735048569443967262824926806146037198998513406542528694070570905451847570239919266458453693028565036228628292003884474576243445879735932672055683213525622050722334448030211284301893274309234820823363372271968982673795888794225052776783773848338979463553207411516495684351346071580571989545212340484477843844984975041222826083898283970319227521637642110213363703132215317556851380194467338947448155971445165056916252267495792330792430641226652124573669050186067034857690605182283318465862463754822350998846814036178341084595039423523199255106120766110641836929052968880358413394198414319573601221444228919807132941519910633882719219545785082105074882358126204627877461571580019781787070751240666253540656959077196935511449125209651179777339976173421586774869835277294219020127393796038123499348524849099379722813651109303434608640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [localW, candidates3076_eq]
  decide +kernel

lemma small3076_prime : ∀ p ∈ small3076, Nat.Prime p := by
  rw [← small3076_eq]
  exact smallOdd_prime _

lemma outer3076_prime : ∀ p ∈ outer3076, Nat.Prime p := by
  intro p hp
  apply bigOdd_prime 3076 p
  rw [big3076_eq]
  exact mem_union_left _ hp

lemma inner3076_prime : ∀ p ∈ inner3076, Nat.Prime p := by
  intro p hp
  apply bigOdd_prime 3076 p
  rw [big3076_eq]
  exact mem_union_right _ hp

lemma disjoint3076 : Disjoint outer3076 inner3076 := by
  have h : ∀ p ∈ inner3076, p ≤ 161 := by decide
  exact disjoint_left.mpr fun p ho hi => (h p hi).not_gt (mem_filter.mp ho).2.1

lemma far3076 :
    ∀ p ∈ outer3076, ∀ q ∈ ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset, 3076 < p*q := by
  intro p hp q hq
  have hp' : 161 < p := (mem_filter.mp hp).2.1
  have h : ∀ a ∈ ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset, 19 ≤ a := by decide
  have hmin : 3076 < 162 * 19 := by decide
  exact hmin.trans_le (Nat.mul_le_mul (by omega) (h q hq))

end Moeller

namespace Moeller
open Finset

/- In the subset product for sBound, adding q splits the degree into n and n/q.
   The second branch is one once q exceeds n. -/
def prunedMass : List ℕ → ℕ → ℤ
  | [], n => (n : ℤ) + 1
  | q :: qs, n =>
    if n < q then prunedMass qs n else prunedMass qs n * prunedMass qs (n/q)

lemma sBound_insert (n : ℕ) {q : ℕ} {P : Finset ℕ} (hq : q ∉ P) :
    sBound n (insert q P) = sBound n P * sBound (n/q) P := by
  unfold sBound
  rw [prod_powerset_insert hq]
  congr 1
  refine prod_congr rfl fun v hv => ?_
  rw [prod_insert (notMem_mono (mem_powerset.mp hv) hq), Nat.div_div_eq_div_mul]

lemma prunedMass_eq {qs : List ℕ} (h : qs.Nodup) (n : ℕ) :
    sBound n qs.toFinset = prunedMass qs n := by
  induction qs generalizing n with
  | nil => simp [sBound, prunedMass]
  | cons q qs ih =>
    obtain ⟨hq, ht⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, sBound_insert n (by simpa using hq), prunedMass]
    split
    · rename_i hn
      have h0 : sBound 0 qs.toFinset = 1 := by simp [sBound]
      rw [Nat.div_eq_of_lt hn, h0, mul_one, ih ht]
    · rw [ih ht, ih ht]

def quickBound (n : ℕ) (qs : List ℕ) (P U : Finset ℕ) : ℤ :=
  2 * (∏ p ∈ P, ((p : ℤ)+1)) *
    (prunedMass qs n * ∏ p ∈ U, (prunedMass qs (n/p) + (p : ℤ)))

lemma quickBound_eq (n : ℕ) {qs : List ℕ} {P : Finset ℕ} (U : Finset ℕ)
    (h : qs.Nodup) (he : qs.toFinset = P) :
    scoreBound n P U = quickBound n qs P U := by
  have hq : ∀ k, sBound k P = prunedMass qs k :=
    fun k => he ▸ prunedMass_eq h k
  unfold scoreBound partBound quickBound
  simp only [hq]

theorem innerRadix3076_strong : 2 * scoreBound 3076 small3076 inner3076 < (2 : ℤ)^1271 := by
  let qs : List ℕ := [53,47,43,41,37,31,29,23,19,17,13,11,7,5,3]
  have h : qs.Nodup := by decide
  have he : qs.toFinset = small3076 := by decide
  rw [quickBound_eq 3076 inner3076 h he]
  decide +kernel

theorem innerRadix3076 : 2 * scoreBound 3076 small3076 inner3076 < (2 : ℤ)^1272 := by
  exact innerRadix3076_strong.trans (by decide +kernel)

lemma outer3076_limit : ∀ p ∈ outer3076, 3076/p ≤ 18 := by
  intro p hp
  have hp' : 161 < p := (mem_filter.mp hp).2.1
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (show 0 < p by omega)]
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
theorem groupMass3076 :
    0 < groupMass 3076 18 small3076 outer3076 ∧
    groupMass 3076 18 small3076 outer3076 < (2 : ℤ)^4234 := by
  decide +kernel

theorem fullRadix3076 :
    2 * scoreBound 3076 small3076 (outer3076 ∪ inner3076) < (2 : ℤ)^5505 := by
  have hP : ∀ p ∈ small3076, 0 < p := by decide
  rw [scoreBound_union _ _ disjoint3076, outerMass_grouped hP outer3076_limit]
  obtain ⟨hpos, hlt⟩ := groupMass3076
  calc
    _ < 2^1271 * groupMass 3076 18 small3076 outer3076 :=
      mul_lt_mul_of_pos_right innerRadix3076_strong hpos
    _ < (2 : ℤ)^1271 * 2^4234 := mul_lt_mul_of_pos_left hlt (by positivity)
    _ = (2 : ℤ)^5505 := (pow_add (2 : ℤ) 1271 4234).symm

end Moeller

/-! A radius below one controls the packed inner block without counting high-degree
    terms of the products at full weight. All numeric certificates use exact arithmetic. -/
namespace Moeller
open Finset

def wBase : ℚ := 63/64

lemma wBase_pos : 0 < wBase := by
  norm_num [wBase]

lemma wBase_lt : wBase < 1 := by
  norm_num [wBase]

def wMass (L p : ℕ) (f : ℕ → ℤ) : ℚ :=
  ∑ i ∈ range (L+1), (↑|f i| : ℚ) * wBase^(p*i)

lemma wMass_nonneg (L p : ℕ) (f : ℕ → ℤ) : 0 ≤ wMass L p f := by
  have h := wBase_pos
  exact sum_nonneg fun _ _ => by positivity

lemma wMass_lower (L : ℕ) (f : ℕ → ℤ) :
    (mass L f : ℚ) * wBase^L ≤ wMass L 1 f := by
  simp only [mass, wMass, Int.cast_sum, sum_mul, one_mul]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact pow_le_pow_of_le_one wBase_pos.le wBase_lt.le (Nat.le_of_lt_succ (mem_range.mp hi))

lemma wMass_sum {ι : Type} (L p : ℕ) (s : Finset ι) (f : ι → ℕ → ℤ) :
    wMass L p (fun j => ∑ i ∈ s, f i j) ≤ ∑ i ∈ s, wMass L p (f i) := by
  unfold wMass
  rw [sum_comm (s := s)]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_mul, ← Int.cast_sum]
  exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (abs_sum_le_sum_abs _ _))
    (pow_nonneg wBase_pos.le _)

lemma wMass_scale (L p : ℕ) (f : ℕ → ℤ) {v : ℤ} (hv : 0 ≤ v) :
    wMass L p (fun i => v * f i) = (v : ℚ) * wMass L p f := by
  simp only [wMass, abs_mul, abs_of_nonneg hv, Int.cast_mul, mul_assoc, mul_sum]

lemma wMass_conv (L p : ℕ) (f g : ℕ → ℤ) :
    wMass L p (conv f g) ≤ wMass L p f * wMass L p g := by
  unfold wMass conv
  have hr := wBase_pos
  let a (i : ℕ) := (↑|f i| : ℚ) * wBase^(p*i)
  let b (j : ℕ) := (↑|g j| : ℚ) * wBase^(p*j)
  calc
    _ ≤ ∑ j ∈ range (L+1), ∑ i ∈ range (j+1), a i * b (j-i) := by
      refine sum_le_sum fun j _ => ?_
      refine (mul_le_mul_of_nonneg_right (Int.cast_le.mpr (abs_sum_le_sum_abs _ _))
        (pow_nonneg hr.le _)).trans ?_
      rw [Int.cast_sum, sum_mul]
      refine le_of_eq (sum_congr rfl fun i hi => ?_)
      have hij := Nat.le_of_lt_succ (mem_range.mp hi)
      have he : p*j = p*i + p*(j-i) := by rw [← Nat.mul_add, Nat.add_sub_of_le hij]
      rw [abs_mul, Int.cast_mul, he, pow_add]
      exact mul_mul_mul_comm _ _ _ _
    _ = ∑ i ∈ range (L+1), ∑ j ∈ range (L+1-i), a i * b j :=
      sum_range_diag_flip (L+1) (fun i j => a i * b j)
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ i))
        (fun _ _ _ => by positivity)

lemma wMass_prod {ι : Type} (L p : ℕ) (f : ι → ℕ → ℤ) (l : List ι) :
    wMass L p (convProd f l) ≤ (l.map (fun i => wMass L p (f i))).prod := by
  induction l with
  | nil => simp [convProd, wMass, apply_ite abs, ite_mul]
  | cons i l ih =>
    rw [convProd, List.map_cons, List.prod_cons]
    exact (wMass_conv _ _ _ _).trans (mul_le_mul_of_nonneg_left ih (wMass_nonneg _ _ _))

lemma wStride (L : ℕ) {m : ℕ} (hm : m ≠ 0) (f : ℕ → ℚ) :
    (∑ i ∈ range (L+1) with m ∣ i, f i) = ∑ k ∈ range (L/m+1), f (m*k) := by
  symm
  have hp := Nat.pos_of_ne_zero hm
  refine sum_bij' (fun k _ => m*k) (fun i _ => i/m) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), dvd_mul_right _ _⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp (Nat.le_of_lt_succ (mem_range.mp hk))
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1))))
  · exact fun k _ => Nat.mul_div_cancel_left k hp
  · exact fun i hi => Nat.mul_div_cancel' (mem_filter.mp hi).2
  · exact fun _ _ => rfl

lemma wMass_lift (L : ℕ) {p : ℕ} (hp : p ≠ 0) (f : ℕ → ℤ) :
    wMass L 1 (liftAt p f) ≤ wMass (L/p) p f + (p : ℚ) := by
  simp only [wMass, liftAt, apply_ite abs, abs_zero, Int.cast_ite, Int.cast_zero, ite_mul,
    zero_mul, one_mul, ← sum_filter, wStride L hp,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp), addSkip]
  calc
    _ ≤ ∑ k ∈ range (L/p+1),
          (↑(|f k| + |if k = 0 then (p : ℤ) else 0|) : ℚ) * wBase^(p*k) :=
      sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (Int.cast_le.mpr (abs_add_le _ _))
        (pow_nonneg wBase_pos.le _)
    _ = _ := by simp [sum_add_distrib, apply_ite abs, add_mul, ite_mul]

def wFactor (L p m : ℕ) : ℚ := if m ≤ L then (1-wBase^(p*m))⁻¹ else 1

lemma wFactor_one (L p m : ℕ) (hp : p ≠ 0) (hm : m ≠ 0) : 1 ≤ wFactor L p m := by
  unfold wFactor
  split
  · have h := pow_lt_one₀ wBase_pos.le wBase_lt (mul_ne_zero hp hm)
    exact (one_le_inv₀ (sub_pos.mpr h)).mpr (sub_le_self _ (pow_nonneg wBase_pos.le _))
  · exact le_rfl

lemma wMass_bin (L p : ℕ) {m : ℕ} (hp : p ≠ 0) (hm : m ≠ 0) (z : ℤ) :
    wMass L p (binAt m z) ≤ wFactor L p m := by
  unfold wMass
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (Int.cast_le.mpr (bin_abs_le hm z i)) (pow_nonneg wBase_pos.le _)).trans ?_
  simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, zero_mul, one_mul,
    ← sum_filter, wStride L hm, ← Nat.mul_assoc, pow_mul wBase (p*m)]
  unfold wFactor
  split
  · have h := pow_lt_one₀ wBase_pos.le wBase_lt (mul_ne_zero hp hm)
    rw [range_eq_Ico]
    simpa only [pow_zero, one_div] using
      (geom_sum_Ico_le_of_lt_one (m := 0) (n := L/m+1) (pow_nonneg wBase_pos.le _) h)
  · rename_i h
    simp [Nat.div_eq_of_lt (lt_of_not_ge h)]

def wBound (L p : ℕ) (a : Finset ℕ) : ℚ :=
  ∏ v ∈ a.powerset, wFactor L p (∏ q ∈ v, q)

lemma wBound_one (L p : ℕ) {a : Finset ℕ} (hp : p ≠ 0) (ha : ∀ q ∈ a, Nat.Prime q) :
    1 ≤ wBound L p a := by
  refine one_le_prod fun v hv => wFactor_one _ _ _ hp (prod_ne_zero_iff.mpr ?_)
  exact fun q hq => (ha q (mem_powerset.mp hv hq)).ne_zero

lemma wBound_mono {s a : Finset ℕ} (ha : ∀ p ∈ a, Nat.Prime p)
    (hs : s ⊆ a) (L p : ℕ) (hp : p ≠ 0) : wBound L p s ≤ wBound L p a := by
  have h : ∀ v ∈ a.powerset, 1 ≤ wFactor L p (∏ q ∈ v, q) := by
    intro v hv
    exact wFactor_one _ _ _ hp (prod_ne_zero_iff.mpr
      fun q hq => (ha q (mem_powerset.mp hv hq)).ne_zero)
  have hm := powerset_mono.mpr hs
  exact prod_le_prod_of_subset_of_one_le hm
    (fun v hv => zero_le_one.trans (h v (hm hv))) (fun v hv _ => h v hv)

lemma wMass_polyS {s a : Finset ℕ} (ha : ∀ p ∈ a, Nat.Prime p)
    (hs : s ⊆ a) (L p : ℕ) (hp : p ≠ 0) (z : ℤ) :
    wMass L p (polyS s z) ≤ wBound L p a := by
  refine le_trans ?_ (wBound_mono ha hs L p hp)
  have h := wMass_prod L p (termAt z) (supports s)
  rw [← List.prod_toFinset _ (supports_nd s), supports_set] at h
  refine h.trans (prod_le_prod (fun _ _ => wMass_nonneg _ _ _) ?_)
  intro v hv
  have hm : (∏ q ∈ v, q) ≠ 0 := prod_ne_zero_iff.mpr
    fun q hq => (ha q (hs (mem_powerset.mp hv hq))).ne_zero
  exact wMass_bin L p hp hm _

def wPart (L : ℕ) (a u : Finset ℕ) : ℚ :=
  wBound L 1 a * ∏ p ∈ u, (wBound (L/p) p a + (p : ℚ))

lemma wMass_upper (L p : ℕ) (f : ℕ → ℤ) : wMass L p f ≤ (mass L f : ℚ) := by
  rw [mass, Int.cast_sum]
  refine sum_le_sum fun i _ => mul_le_of_le_one_right (by positivity) ?_
  exact pow_le_one₀ wBase_pos.le wBase_lt.le

lemma wMass_outer {s a v : Finset ℕ} (ha : ∀ p ∈ a, Nat.Prime p)
    (hv : ∀ p ∈ v, Nat.Prime p) (hs : s ⊆ a) (L : ℕ) (z : ℤ) :
    (∏ p ∈ v, wMass L 1 (liftAt p (polyS s z))) ≤ (outerMass L a v : ℚ) := by
  rw [outerMass, Int.cast_prod]
  refine prod_le_prod (fun _ _ => wMass_nonneg _ _ _) fun p hp => ?_
  refine (wMass_upper _ _ _).trans (Int.cast_le.mpr ?_)
  exact (mass_lift L (hv p hp).ne_zero _).trans
    (add_le_add_left (polyS_bound ha hs (L/p) z) _)

lemma wMass_inner {s a u : Finset ℕ} (ha : ∀ p ∈ a, Nat.Prime p)
    (hu : ∀ p ∈ u, Nat.Prime p) (hs : s ⊆ a) (L : ℕ) (z : ℤ) :
    (∏ p ∈ u, wMass L 1 (liftAt p (polyS s z))) ≤
      ∏ p ∈ u, (wBound (L/p) p a + (p : ℚ)) := by
  refine prod_le_prod (fun _ _ => wMass_nonneg _ _ _) fun p hp => ?_
  have hn := (hu p hp).ne_zero
  exact (wMass_lift L hn _).trans (add_le_add_left (wMass_polyS ha hs (L/p) p hn z) _)

lemma wMass_polyPart {s a u v : Finset ℕ} (ha : ∀ p ∈ a, Nat.Prime p)
    (hu : ∀ p ∈ u, Nat.Prime p) (hv : ∀ p ∈ v, Nat.Prime p) (hd : Disjoint v u)
    (hs : s ⊆ a) (L : ℕ) (z : ℤ) :
    wMass L 1 (polyPart s (v ∪ u) z) ≤ wPart L a u * (outerMass L a v : ℚ) := by
  have hs' := wMass_polyS ha hs L 1 one_ne_zero z
  have h := wMass_prod L 1 (fun p => liftAt p (polyS s (-z))) (ordered (v ∪ u))
  rw [ordered_eq, ← List.prod_toFinset _ ((v ∪ u).sort_nodup _), sort_toFinset,
    prod_union hd] at h
  have hv' := wMass_outer ha hv hs L (-z)
  have hu' := wMass_inner ha hu hs L (-z)
  have hv₀ := (prod_nonneg (fun _ _ => wMass_nonneg _ _ _)).trans hv'
  rw [polyPart, ordered_eq, wPart, mul_assoc, mul_comm _ (outerMass L a v : ℚ)]
  refine (wMass_conv _ _ _ _).trans (mul_le_mul hs' (h.trans ?_) (wMass_nonneg _ _ _)
    ((wMass_nonneg _ _ _).trans hs'))
  exact mul_le_mul hv' hu' (prod_nonneg fun _ _ => wMass_nonneg _ _ _) hv₀

lemma wMass_block {s a u v P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hu : ∀ p ∈ u, Nat.Prime p) (hv : ∀ p ∈ v, Nat.Prime p) (hd : Disjoint v u)
    (ha : a ⊆ P) (hs : s ⊆ P) (L : ℕ) (z : ℤ) :
    wMass L 1 (rawBlock s (v ∪ u) a z) ≤
      (∏ p ∈ a, ((p : ℚ)+1)) * (wPart L P u * (outerMass L P v : ℚ)) := by
  refine (wMass_sum L 1 a.powerset (fun t j =>
    (∏ p ∈ a \ t, (p : ℤ)) * polyPart (t ∪ s) (v ∪ u) z j)).trans ?_
  have hw : (∑ t ∈ a.powerset, (↑(∏ p ∈ a \ t, (p : ℤ)) : ℚ)) =
      ∏ p ∈ a, ((p : ℚ)+1) := by
    rw [← Int.cast_sum, sum_missing]
    simp
  rw [← hw, sum_mul]
  refine sum_le_sum fun t ht => ?_
  have h : t ∪ s ⊆ P := union_subset ((mem_powerset.mp ht).trans ha) hs
  have h₀ : 0 ≤ ∏ p ∈ a \ t, (p : ℤ) := prod_nonneg fun _ _ => Int.natCast_nonneg _
  rw [wMass_scale L 1 _ h₀]
  exact mul_le_mul_of_nonneg_left (wMass_polyPart hP hu hv hd h L z) (by exact_mod_cast h₀)

/- The denominator of each geometric factor is recorded without cancelling common factors.
   Branching over the primes in descending order lets the cutoff prune most subtrees. -/
def wRaw : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], n, p => if 1 ≤ n then (64^p,64^p - 63^p) else 1
  | q :: qs, n, p =>
    if n < q then wRaw qs n p else wRaw qs n p * wRaw qs (n/q) (p*q)

def wAdd (a : ℕ × ℕ) (p : ℕ) := (a.1 + p*a.2, a.2)

def wVal (a : ℕ × ℕ) : ℚ := (a.1 : ℚ) / (a.2 : ℚ)

lemma wVal_mul (a b : ℕ × ℕ) : wVal (a*b) = wVal a * wVal b := by
  simp only [wVal, Prod.fst_mul, Prod.snd_mul, Nat.cast_mul, div_mul_div_comm]

lemma wVal_prod (s : Finset ℕ) (f : ℕ → ℕ × ℕ) :
    wVal (∏ q ∈ s, f q) = ∏ q ∈ s, wVal (f q) := by
  simp only [wVal, Prod.fst_prod, Prod.snd_prod, Nat.cast_prod, prod_div_distrib]

lemma wVal_add (a : ℕ × ℕ) (p : ℕ) (h : 1 ≤ wVal a) :
    wVal (wAdd a p) = wVal a + (p : ℚ) := by
  have hd : (a.2 : ℚ) ≠ 0 := by
    intro he
    simp only [wVal, he, div_zero] at h
    exact (not_le.mpr zero_lt_one) h
  simp only [wVal, wAdd, Nat.cast_add, Nat.cast_mul, div_add' _ _ _ hd]

lemma wVal_nil (n p : ℕ) : wVal (wRaw [] n p) = wBound n p ∅ := by
  simp only [wRaw, wBound, powerset_empty, prod_singleton, prod_empty, wFactor, mul_one]
  split
  · have h : (63 : ℕ)^p ≤ 64^p := Nat.pow_le_pow_left (by decide) _
    simp only [wVal, Nat.cast_sub h, Nat.cast_pow, Nat.cast_ofNat, wBase, div_pow,
      one_sub_div (by positivity : (64 : ℚ)^p ≠ 0), inv_div]
  · simp [wVal]

lemma wBound_insert (n p : ℕ) {q : ℕ} {a : Finset ℕ} (hq : q ∉ a) (hq' : 0 < q) :
    wBound n p (insert q a) = wBound n p a * wBound (n/q) (p*q) a := by
  unfold wBound
  rw [prod_powerset_insert hq]
  congr 1
  refine prod_congr rfl fun v hv => ?_
  rw [prod_insert (notMem_mono (mem_powerset.mp hv) hq)]
  unfold wFactor
  simp only [Nat.le_div_iff_mul_le hq', Nat.mul_comm (∏ r ∈ v, r) q, Nat.mul_assoc]

lemma wBound_zero (p : ℕ) {a : Finset ℕ} (ha : ∀ q ∈ a, Nat.Prime q) :
    wBound 0 p a = 1 := by
  refine prod_eq_one fun v hv => ?_
  have h : 0 < ∏ q ∈ v, q :=
    prod_pos fun q hq => (ha q (mem_powerset.mp hv hq)).pos
  simp [wFactor, not_le.mpr h]

lemma wRaw_spec {qs : List ℕ} (h : qs.Nodup) (hp : ∀ q ∈ qs.toFinset, Nat.Prime q)
    (n p : ℕ) : wVal (wRaw qs n p) = wBound n p qs.toFinset := by
  induction qs generalizing n p with
  | nil => exact wVal_nil n p
  | cons q qs ih =>
    obtain ⟨hq, ht⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons] at hp ⊢
    have hq' := (hp q (mem_insert_self _ _)).pos
    have hu : ∀ r ∈ qs.toFinset, Nat.Prime r :=
      fun r hr => hp r (mem_insert_of_mem hr)
    rw [wBound_insert n p (by simpa using hq) hq', wRaw]
    split
    · rename_i hn
      rw [Nat.div_eq_of_lt hn, wBound_zero _ hu, mul_one, ih ht hu]
    · rw [wVal_mul, ih ht hu, ih ht hu]

def wPrimes : List ℕ := [53,47,43,41,37,31,29,23,19,17,13,11,7,5,3]
def wFree := ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset

def wPair : ℕ × ℕ := wRaw wPrimes 3076 1 *
  ∏ p ∈ inner3076, wAdd (wRaw wPrimes (3076/p) p) p

lemma wPair_spec : wVal wPair = wPart 3076 small3076 inner3076 := by
  have he : wPrimes.toFinset = small3076 := by decide
  have h : ∀ n p, wVal (wRaw wPrimes n p) = wBound n p small3076 := by
    rw [← he]
    exact wRaw_spec (by decide) (he.symm ▸ small3076_prime)
  rw [wPair, wPart, wVal_mul, h, wVal_prod]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have h1 := wBound_one (3076/p) p (inner3076_prime p hp).ne_zero small3076_prime
  rw [← h] at h1
  rw [wVal_add _ _ h1, h]

def wN := 2 * (∏ p ∈ wFree, (p+1)) * 64^3076
def wD : ℕ := 63^3076

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem wNumeric : wN * wPair.1 < 2^311 * wD * wPair.2 := by
  decide +kernel

lemma wCross {A K N D : ℕ} {x : ℕ × ℕ} (hn : 0 < N) (h : A*N*x.1 < K*D*x.2) :
    (A : ℚ) * wVal x < K * ((D : ℚ)/N) := by
  have hd : 0 < x.2 := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, mul_zero] at h
    exact Nat.not_lt_zero _ h
  rw [wVal, ← mul_div_assoc, ← mul_div_assoc,
    div_lt_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hn),
    mul_right_comm _ (x.1 : ℚ) (N : ℚ)]
  exact_mod_cast h

lemma wEstimate : 2 * (∏ p ∈ wFree, ((p : ℚ)+1)) * wPart 3076 small3076 inner3076 <
    (2 : ℚ)^311 * wBase^3076 := by
  have hn := wNumeric
  unfold wN wD at hn
  have h := wCross (x := wPair) (by decide +kernel) hn
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
    Nat.cast_ofNat, wPair_spec] at h
  rw [wBase, div_pow]
  exact h

lemma wRadix {s v : Finset ℕ} (hs : s ⊆ prefix1538) (z : ℤ)
    (hv : ∀ p ∈ v, Nat.Prime p) (hd : Disjoint v inner3076) (k : ℕ)
    (hp : 0 < outerMass 3076 small3076 v) (hk : outerMass 3076 small3076 v ≤ (2 : ℤ)^k) :
    2 * mass 3076 (rawBlock s (v ∪ inner3076) wFree z) < (2 : ℤ)^(311+k) := by
  have h := wMass_block small3076_prime inner3076_prime hv hd
    (by decide : wFree ⊆ small3076) (hs.trans (by decide)) 3076 z
  have hp' : (0 : ℚ) < outerMass 3076 small3076 v := by exact_mod_cast hp
  have hk' : (outerMass 3076 small3076 v : ℚ) ≤ 2^k := by exact_mod_cast hk
  have hb := mul_le_mul_of_nonneg_left ((wMass_lower _ _).trans h) (by norm_num : (0 : ℚ) ≤ 2)
  have hlt := mul_lt_mul_of_pos_right wEstimate hp'
  have hle := mul_le_mul_of_nonneg_left hk' (by
    exact mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg wBase_pos.le _) :
      (0 : ℚ) ≤ 2^311 * wBase^3076)
  have hf : (2 : ℚ) * (mass 3076 (rawBlock s (v ∪ inner3076) wFree z) : ℚ) < 2^(311+k) := by
    apply (mul_lt_mul_iff_left₀ (pow_pos wBase_pos 3076)).mp
    rw [pow_add, mul_right_comm ((2 : ℚ)^311) (2^k)]
    simp only [mul_assoc] at hb hlt hle ⊢
    exact hb.trans_lt (hlt.trans_le hle)
  exact_mod_cast hf

theorem rawBlock3076_tight {s : Finset ℕ} (hs : s ⊆ prefix1538) (z : ℤ) :
    2 * mass 3076 (rawBlock s inner3076 ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset z)
      < (2 : ℤ)^311 := by
  have h := wRadix hs z (v := ∅) (by simp) (by simp) 0 (by simp [outerMass])
    (by simp [outerMass])
  rw [empty_union] at h
  exact h

theorem rawBlock3076_full_tight {s : Finset ℕ} (hs : s ⊆ prefix1538) (z : ℤ) :
    2 * mass 3076 (rawBlock s (outer3076 ∪ inner3076)
      ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset z) < (2 : ℤ)^4545 := by
  have hP : ∀ p ∈ small3076, 0 < p := fun p hp => (small3076_prime p hp).pos
  have he := outerMass_grouped hP outer3076_limit
  exact wRadix hs z outer3076_prime disjoint3076 4234
    (he.symm ▸ groupMass3076.1) (he.symm ▸ groupMass3076.2.le)

end Moeller

namespace Moeller

def zzTwice (n : Nat) : Nat → Nat → Nat → Nat
 | 0, _, x => x
 | f+1, d, x =>
    if d < n then zzTwice n f (d*2) ((x+(x <<< d)) &&& (2^n-1))
    else x

def zzApply (n : Nat) : List Nat → Nat → Int → Nat → Nat
 | [], d, z, x =>
    if d < n then
      if z = 1 then (x + ((2^n - (x &&& (2^n-1))) <<< d)) &&& (2^n-1)
      else zzTwice n n d x
    else x
 | p::ps, d, z, x =>
    let y := zzApply n ps d z x
    if p*d < n then zzApply n ps (p*d) (-z) y else y

lemma zzMask (n x : ℕ) :
    ((x &&& (2^n-1) : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD (2 : ℤ)^n] := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Int.natCast_emod, Nat.cast_pow, Nat.cast_ofNat]
  exact Int.mod_modEq _ _

lemma zzNeg (n x : ℕ) :
    ((2^n - (x &&& (2^n-1)) : ℕ) : ℤ) ≡ -(x : ℤ) [ZMOD (2 : ℤ)^n] := by
  have hx : x &&& (2^n-1) ≤ 2^n := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact (Nat.mod_lt _ (by positivity)).le
  rw [Nat.cast_sub hx, Nat.cast_pow, Nat.cast_ofNat]
  have hm : (2 : ℤ)^n ≡ 0 [ZMOD (2 : ℤ)^n] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  simpa only [zero_sub] using hm.sub (zzMask n x)

lemma zzBin (n d x : ℕ) :
    (((x + ((2^n - (x &&& (2^n-1))) <<< d)) &&& (2^n-1) : ℕ) : ℤ) ≡
      (x : ℤ) * (1 - (2 : ℤ)^d) [ZMOD (2 : ℤ)^n] := by
  refine (zzMask n _).trans ?_
  rw [Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have he : (x : ℤ) * (1 - (2 : ℤ)^d) = x + -(x : ℤ) * 2^d := by ring
  rw [he]
  exact ((zzNeg n x).mul_right _).add_left _

lemma zzPlus (n d x : ℕ) :
    (((x + (x <<< d)) &&& (2^n-1) : ℕ) : ℤ) ≡
      (x : ℤ) * (1 + (2 : ℤ)^d) [ZMOD (2 : ℤ)^n] := by
  refine (zzMask n _).trans ?_
  rw [Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_add, mul_one]

lemma zzHigh {n d : ℕ} (h : n ≤ d) :
    1 - (2 : ℤ)^d ≡ 1 [ZMOD (2 : ℤ)^n] := by
  have hm : (2 : ℤ)^d ≡ 0 [ZMOD (2 : ℤ)^n] :=
    Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ h)
  simpa only [sub_zero] using hm.sub_left 1

lemma zzGeom {n d : ℕ} (hd : 0 < d) :
    (1 - (2 : ℤ)^d) * geomFast ((2 : ℤ)^d) ((n-1)/d+1) ≡ 1 [ZMOD (2 : ℤ)^n] := by
  rw [geomFast_spec, mul_neg_geom_sum, ← pow_mul]
  apply zzHigh
  have h : n - 1 < ((n-1)/d+1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  rw [Nat.mul_comm] at h
  omega

lemma zzTwice_mul (n f d x : ℕ) (hd : 0 < d) (hf : n ≤ d + f) :
    (zzTwice n f d x : ℤ) * (1 - (2 : ℤ)^d) ≡ (x : ℤ) [ZMOD (2 : ℤ)^n] := by
  induction f generalizing d x with
  | zero =>
    rw [zzTwice]
    simpa only [mul_one] using (zzHigh (show n ≤ d by omega)).mul_left (x : ℤ)
  | succ f ih =>
    rw [zzTwice]
    split
    · let y := (x + (x <<< d)) &&& (2^n-1)
      have hi := (ih (d*2) y (by omega) (by omega)).trans (zzPlus n d x)
      have hg := zzGeom (n := n) (d := d*2) (by omega)
      have he := hg.symm.mul_left (zzTwice n f (d*2) y : ℤ)
      rw [mul_one, ← mul_assoc] at he
      have hw := he.trans (hi.mul_right _)
      refine (hw.mul_right _).trans ?_
      have heq (a : ℤ) : (x : ℤ) * (1 + 2^d) * a * (1 - 2^d) =
          x * ((1 - (2 : ℤ)^(d*2)) * a) := by
        rw [pow_mul]
        ring
      rw [heq]
      simpa only [mul_one] using hg.mul_left (x : ℤ)
    · simpa only [mul_one] using (zzHigh (show n ≤ d by omega)).mul_left (x : ℤ)

lemma zzTwice_eq {n d : ℕ} (hd : 0 < d) (x : ℕ) :
    (zzTwice n n d x : ℤ) ≡ (x : ℤ) * geomFast ((2 : ℤ)^d) ((n-1)/d+1)
      [ZMOD (2 : ℤ)^n] := by
  have h := (zzGeom (n := n) hd).symm.mul_left (zzTwice n n d x : ℤ)
  rw [mul_one, ← mul_assoc] at h
  exact h.trans ((zzTwice_mul n n d x hd (by omega)).mul_right _)

lemma zzApply_nil {n d : ℕ} (hd : 0 < d) (x : ℕ) (z : ℤ) :
    (zzApply n [] d z x : ℤ) ≡ (x : ℤ) *
      (if z = 1 then 1 - (2 : ℤ)^d else geomFast ((2 : ℤ)^d) ((n-1)/d+1))
      [ZMOD (2 : ℤ)^n] := by
  rw [zzApply]
  by_cases h : d < n
  · rw [if_pos h]
    by_cases hz : z = 1
    · rw [if_pos hz, if_pos hz]
      exact zzBin n d x
    · rw [if_neg hz, if_neg hz]
      exact zzTwice_eq hd x
  · rw [if_neg h]
    by_cases hz : z = 1
    · rw [if_pos hz]
      simpa only [mul_one] using ((zzHigh (le_of_not_gt h)).mul_left (x : ℤ)).symm
    · rw [if_neg hz, Nat.div_eq_of_lt (show n-1 < d by omega)]
      simp [geomFast_spec]

end Moeller

namespace Moeller
open Finset

def zzProd (n d : ℕ) (s : Finset ℕ) (z : ℤ) : ℤ :=
  ∏ v ∈ s.powerset,
    let i := d * ∏ p ∈ v, p
    if i < n then
      if (-1 : ℤ)^v.card * z = 1 then 1 - (2 : ℤ)^i
      else geomFast ((2 : ℤ)^i) ((n-1)/i+1)
    else 1

lemma zzProd_insert (n d p : ℕ) (s : Finset ℕ) (z : ℤ) (hp : p ∉ s) :
    zzProd n d (insert p s) z = zzProd n d s z * zzProd n (p*d) s (-z) := by
  unfold zzProd
  rw [prod_powerset_insert hp]
  congr 1
  refine prod_congr rfl fun v hv => ?_
  have hn := notMem_mono (mem_powerset.mp hv) hp
  simp only [prod_insert hn, card_insert_of_notMem hn, pow_succ, mul_one,
    neg_mul, mul_neg, ← Nat.mul_assoc, Nat.mul_comm d p]
 
lemma zzProd_high {n d : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (z : ℤ)
    (hd : n ≤ d) : zzProd n d s z = 1 := by
  unfold zzProd
  refine prod_eq_one fun v hv => ?_
  have hp : 0 < ∏ p ∈ v, p := prod_pos fun p h => (hs p ((mem_powerset.mp hv) h)).pos
  simp only [if_neg (not_lt.mpr (hd.trans (Nat.le_mul_of_pos_right d hp)))]

lemma zzEmpty {n d : ℕ} (hd : 0 < d) (x : ℕ) (z : ℤ) :
    (zzApply n [] d z x : ℤ) ≡ x * zzProd n d ∅ z [ZMOD (2 : ℤ)^n] := by
  by_cases h : d < n
  · simpa [zzProd, h] using zzApply_nil (n := n) hd x z
  · simp [zzApply, zzProd, h]

lemma zzApply_spec (n : ℕ) {d : ℕ} (hd : 0 < d) (l : List ℕ) (hl : l.Nodup)
    (hs : ∀ p ∈ l.toFinset, Nat.Prime p) (z : ℤ) (x : ℕ) :
    (zzApply n l d z x : ℤ) ≡ x * zzProd n d l.toFinset z [ZMOD (2 : ℤ)^n] := by
  induction l generalizing d z x with
  | nil => exact zzEmpty hd x z
  | cons p ps ih =>
    obtain ⟨hn,ho⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons] at hs ⊢
    have hp := hs p (mem_insert_self ..)
    have ht : ∀ q ∈ ps.toFinset, Nat.Prime q := fun q h => hs q (mem_insert_of_mem h)
    rw [zzProd_insert _ _ _ _ _ (by simpa using hn), zzApply]
    split
    · exact (ih (Nat.mul_pos hp.pos hd) ho ht (-z) _).trans (by
        rw [← mul_assoc]
        exact (ih hd ho ht z x).mul_right _)
    · rename_i h
      rw [zzProd_high ht _ (not_lt.mp h), mul_one]
      exact ih hd ho ht z x

lemma zzCount {b : ℕ} (hb : 0 < b) (L p m : ℕ) :
    (b*(L+1)-1)/(b*p*m) = L/p/m := by
  have h : b*(L+1)-1 = b*L+(b-1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h, Nat.mul_add_div hb,
    Nat.div_eq_of_lt (show b-1 < b by omega), Nat.add_zero]

lemma zzProd_eq {b p : ℕ} (hb : 0 < b) (hp : 0 < p) (L : ℕ) (s : Finset ℕ) (z : ℤ) :
    zzProd (b*(L+1)) (b*p) s z =
      ∏ v ∈ s.powerset, packTerm (((2:ℤ)^b)^p) (L/p) z v := by
  unfold zzProd packTerm
  refine prod_congr rfl fun v _ => ?_
  have he (m : ℕ) : b*p*m < b*(L+1) ↔ ¬ L/p < m := by
    rw [Nat.mul_assoc, Nat.mul_lt_mul_left hb, Nat.lt_succ_iff, not_lt,
      Nat.le_div_iff_mul_le hp, Nat.mul_comm p m]
  dsimp only
  simp only [he, ite_not, zzCount hb, ← pow_mul]

lemma zzProd_packS {b p : ℕ} (hb : 0 < b) (hp : 0 < p) (L : ℕ) (s : Finset ℕ) (z : ℤ) :
    zzProd (b*(L+1)) (b*p) s z ≡ packS (((2:ℤ)^b)^p) (L/p) s z
      [ZMOD (2:ℤ)^(b*(L+1))] := by
  rw [zzProd_eq hb hp]
  let f := packTerm (((2:ℤ)^b)^p) (L/p) z
  have hh := modFold_spec ((((2:ℤ)^b)^p)^(L/p+1)) f f (supports s)
    (fun _ _ => Int.ModEq.refl _)
  rw [← List.prod_toFinset _ (supports_nd s), supports_set] at hh
  refine hh.of_dvd ?_
  rw [← pow_mul ((2:ℤ)^b) p, ← pow_mul (2:ℤ) b]
  refine pow_dvd_pow _ ?_
  apply Nat.mul_le_mul_left
  rw [Nat.mul_comm p]
  exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)

end Moeller

namespace Moeller
open Finset

def zzAvg (b L : Nat) (s : List Nat) (z : Int) : List Nat → Nat → Nat
 | [], x => x
 | p::ps, x =>
    let n := b*(L+1)
    let y := (p*x + zzApply n s (b*p) (-z) x) &&& (2^n-1)
    zzAvg b L s z ps y

def zzTree (b L : Nat) (z : Int) : List Nat → List Nat → List Nat → Nat
 | [], s, u => zzAvg b L s z u 1
 | q::qs, s, u =>
    let near := u.filter fun p => p*q ≤ L
    let far := u.filter fun p => L < p*q
    let x := zzTree b L z qs s near
    let y := zzTree b L z qs (q::s) near
    let n := b*(L+1)
    zzAvg b L s z far ((q*x + zzApply n s (b*q) (-z) y) &&& (2^n-1))

lemma zzUpdate {s : List ℕ} (hs : s.Nodup) (hsp : ∀ p ∈ s.toFinset, Nat.Prime p)
    (n p : ℕ) {d : ℕ} (hd : 0 < d) (z : ℤ) (x y : ℕ) :
    (((p*x + zzApply n s d z y) &&& (2^n-1) : ℕ) : ℤ) ≡
      (p : ℤ)*x + (y : ℤ)*zzProd n d s.toFinset z [ZMOD (2 : ℤ)^n] := by
  refine (zzMask n _).trans ?_
  rw [Nat.cast_add, Nat.cast_mul]
  exact (zzApply_spec n hd s hs hsp z y).add_left _

lemma zzAvg_prod {b : ℕ} (hb : 0 < b) (L : ℕ) {s u : List ℕ}
    (hs : s.Nodup) (hu : u.Nodup) (hsp : ∀ p ∈ s.toFinset, Nat.Prime p)
    (hup : ∀ p ∈ u.toFinset, Nat.Prime p) (z : ℤ) (x : ℕ) :
    (zzAvg b L s z u x : ℤ) ≡ x * ∏ p ∈ u.toFinset,
      (zzProd (b*(L+1)) (b*p) s.toFinset (-z) + (p : ℤ)) [ZMOD (2 : ℤ)^(b*(L+1))] := by
  induction u generalizing x with
  | nil => simp [zzAvg]
  | cons p u ih =>
    obtain ⟨hne, hu⟩ := List.nodup_cons.mp hu
    rw [List.toFinset_cons] at hup ⊢
    have hp := (hup p (mem_insert_self ..)).pos
    have ht : ∀ r ∈ u.toFinset, Nat.Prime r := fun r h => hup r (mem_insert_of_mem h)
    rw [zzAvg, prod_insert (by simpa using hne), ← mul_assoc]
    refine (ih hu ht _).trans ?_
    apply Int.ModEq.mul_right
    have he (a : ℤ) : (x : ℤ) * (a + p) = (p : ℤ) * x + (x : ℤ) * a := by ring
    rw [he]
    exact zzUpdate hs hsp _ p (Nat.mul_pos hb hp) (-z) x x

lemma zzAvg_spec {b : ℕ} (hb : 0 < b) (L : ℕ) {s u : List ℕ}
    (hs : s.Nodup) (hu : u.Nodup) (hsp : ∀ p ∈ s.toFinset, Nat.Prime p)
    (hup : ∀ p ∈ u.toFinset, Nat.Prime p) (z : ℤ) (x : ℕ) :
    (zzAvg b L s z u x : ℤ) ≡ x * packLarge ((2:ℤ)^b) L s.toFinset u.toFinset z
      [ZMOD (2:ℤ)^(b*(L+1))] := by
  refine (zzAvg_prod hb L hs hu hsp hup z x).trans (Int.ModEq.mul_left _ ?_)
  rw [pow_mul]
  apply product_packLarge
  intro p hp
  rw [← pow_mul]
  exact (zzProd_packS hb (hup p hp).pos L s.toFinset (-z)).add_right _

lemma zzLeaf {b : ℕ} (hb : 0 < b) (L : ℕ) {s u : List ℕ}
    (hs : s.Nodup) (hu : u.Nodup) (hsp : ∀ p ∈ s.toFinset, Nat.Prime p)
    (hup : ∀ p ∈ u.toFinset, Nat.Prime p) (z : ℤ) :
    branchSum ((2:ℤ)^b) L s.toFinset u.toFinset ∅ z ≡
      (zzAvg b L s z u 1 : ℤ) * zzProd (b*(L+1)) b s.toFinset z
        [ZMOD (2:ℤ)^(b*(L+1))] := by
  have hx := zzAvg_spec hb L hs hu hsp hup z 1
  rw [Nat.cast_one, one_mul] at hx
  have hy := zzProd_packS hb (show 0 < 1 by decide) L s.toFinset z
  rw [Nat.mul_one, pow_one, Nat.div_one] at hy
  have he : branchSum ((2:ℤ)^b) L s.toFinset u.toFinset ∅ z =
      packPart ((2:ℤ)^b) L s.toFinset u.toFinset z := by simp [branchSum]
  rw [he]
  refine Int.ModEq.trans ?_ (hx.mul hy).symm
  rw [pow_mul (2 : ℤ) b (L+1), mul_comm (packLarge ..)]
  exact Int.mod_modEq _ _

lemma zzNode {b : ℕ} (hb : 0 < b) (L : ℕ) {s v : List ℕ} (hs : s.Nodup) (hv : v.Nodup)
    (hsp : ∀ p ∈ s.toFinset, Nat.Prime p) (hvp : ∀ p ∈ v.toFinset, Nat.Prime p)
    {q : ℕ} (hq : 0 < q) (hn : q ∉ s.toFinset) (z : ℤ) (x y : ℕ) :
    packLarge ((2:ℤ)^b) L s.toFinset v.toFinset z *
      ((q:ℤ) * ((x:ℤ)*zzProd (b*(L+1)) b s.toFinset z) +
        (y:ℤ)*zzProd (b*(L+1)) b (insert q s.toFinset) z) ≡
      (zzAvg b L s z v ((q*x + zzApply (b*(L+1)) s (b*q) (-z) y) &&&
        (2^(b*(L+1))-1)) : ℤ) * zzProd (b*(L+1)) b s.toFinset z
        [ZMOD (2:ℤ)^(b*(L+1))] := by
  have h1 := zzAvg_spec hb L hs hv hsp hvp z
    ((q*x + zzApply (b*(L+1)) s (b*q) (-z) y) &&& (2^(b*(L+1))-1))
  have h2 := zzUpdate hs hsp (b*(L+1)) q (Nat.mul_pos hb hq) (-z) x y
  symm
  refine ((h1.trans (h2.mul_right _)).mul_right _).trans ?_
  rw [zzProd_insert _ _ _ _ _ hn, Nat.mul_comm q b]
  have he (a r v : ℤ) : (((q:ℤ)*x + (y:ℤ)*r)*v)*a =
      v*((q:ℤ)*((x:ℤ)*a)+(y:ℤ)*(a*r)) := by ring
  rw [he]

lemma zzTree_join {b : ℕ} (hb : 0 < b) (L : ℕ) {s u v qs : List ℕ}
    (hs : s.Nodup) (hv : v.Nodup) (hsp : ∀ p ∈ s.toFinset, Nat.Prime p)
    (hvp : ∀ p ∈ v.toFinset, Nat.Prime p) {q : ℕ} (hq : 0 < q) (hn : q ∉ s.toFinset)
    (hne : q ∉ qs.toFinset) (z : ℤ)
    (hx : branchSum ((2:ℤ)^b) L s.toFinset u.toFinset qs.toFinset z ≡
      (zzTree b L z qs s u : ℤ) * zzProd (b*(L+1)) b s.toFinset z [ZMOD (2:ℤ)^(b*(L+1))])
    (hy : branchSum ((2:ℤ)^b) L (q::s).toFinset u.toFinset qs.toFinset z ≡
      (zzTree b L z qs (q::s) u : ℤ) * zzProd (b*(L+1)) b (q::s).toFinset z
       [ZMOD (2:ℤ)^(b*(L+1))]) :
    packLarge ((2:ℤ)^b) L s.toFinset v.toFinset z *
      branchSum ((2:ℤ)^b) L s.toFinset u.toFinset (insert q qs.toFinset) z ≡
      (zzAvg b L s z v ((q*zzTree b L z qs s u +
          zzApply (b*(L+1)) s (b*q) (-z) (zzTree b L z qs (q::s) u)) &&&
        (2^(b*(L+1))-1)) : ℤ) * zzProd (b*(L+1)) b s.toFinset z
        [ZMOD (2:ℤ)^(b*(L+1))] := by
  rw [branch_insert _ _ _ _ _ hne]
  rw [List.toFinset_cons] at hy
  exact (((hx.mul_left _).add hy).mul_left _).trans
    (zzNode hb L hs hv hsp hvp hq hn z _ _)

lemma zzPrimes_filter {u : List ℕ} (h : ∀ p ∈ u.toFinset, Nat.Prime p) (f : ℕ → Bool) :
    ∀ p ∈ (u.filter f).toFinset, Nat.Prime p := by
  intro p hp
  exact h p (List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hp)).1)

lemma zzTree_prod {b : ℕ} (hb : 0 < b) (L : ℕ) {z : ℤ} (hz : z = 1 ∨ z = -1)
    (qs s u : List ℕ) (ho : qs.Pairwise (· < ·)) (hs : s.Nodup) (hu : u.Nodup)
    (ha : ∀ p ∈ qs.toFinset, Nat.Prime p) (hsp : ∀ p ∈ s.toFinset, Nat.Prime p)
    (hup : ∀ p ∈ u.toFinset, Nat.Prime p) (hd : Disjoint qs.toFinset s.toFinset) :
    branchSum ((2:ℤ)^b) L s.toFinset u.toFinset qs.toFinset z ≡
      (zzTree b L z qs s u : ℤ) * zzProd (b*(L+1)) b s.toFinset z
       [ZMOD (2:ℤ)^(b*(L+1))] := by
  induction qs generalizing s u with
  | nil =>
    rw [List.toFinset_nil, zzTree]
    exact zzLeaf hb L hs hu hsp hup z
  | cons q qs ih =>
    obtain ⟨hlt, ho⟩ := List.pairwise_cons.mp ho
    have hne : q ∉ qs.toFinset := fun h => (lt_irrefl q) (hlt q (List.mem_toFinset.mp h))
    rw [List.toFinset_cons] at ha hd ⊢
    have hsplit := branch_split ((2:ℤ)^b) L hz hsp ha hup hd
      (fun r h => hlt r (List.mem_toFinset.mp h))
    rw [← pow_mul, List.filter_toFinset, List.filter_toFinset] at hsplit
    obtain ⟨hn, hd'⟩ := disjoint_insert_left.mp hd
    have ha' : ∀ p ∈ qs.toFinset, Nat.Prime p := fun p h => ha p (mem_insert_of_mem h)
    have hq := ha q (mem_insert_self ..)
    have hs' : (q::s).Nodup := List.nodup_cons.mpr ⟨by simpa using hn, hs⟩
    have hsp' : ∀ p ∈ (q::s).toFinset, Nat.Prime p := by
      simpa using And.intro hq hsp
    have hd'' : Disjoint qs.toFinset (q::s).toFinset := by
      rw [List.toFinset_cons]
      exact disjoint_insert_right.mpr ⟨hne, hd'⟩
    rw [zzTree]
    exact hsplit.trans (zzTree_join hb L hs (hu.filter _) hsp
      (zzPrimes_filter hup _) hq.pos hn hne z
      (ih _ _ ho hs (hu.filter _) ha' hsp (zzPrimes_filter hup _) hd')
      (ih _ _ ho hs' (hu.filter _) ha' hsp' (zzPrimes_filter hup _) hd''))

lemma zzTree_spec {b : ℕ} (hb : 0 < b) (L : ℕ) {z : ℤ} (hz : z = 1 ∨ z = -1)
    (qs s u : List ℕ) (ho : qs.Pairwise (· < ·)) (hs : s.Nodup) (hu : u.Nodup)
    (ha : ∀ p ∈ qs.toFinset, Nat.Prime p) (hsp : ∀ p ∈ s.toFinset, Nat.Prime p)
    (hup : ∀ p ∈ u.toFinset, Nat.Prime p) (hd : Disjoint qs.toFinset s.toFinset) :
    branchSum ((2:ℤ)^b) L s.toFinset u.toFinset qs.toFinset z ≡
      (zzApply (b*(L+1)) s b z (zzTree b L z qs s u) : ℤ) [ZMOD (2:ℤ)^(b*(L+1))] := by
  exact (zzTree_prod hb L hz qs s u ho hs hu ha hsp hup hd).trans
    (zzApply_spec _ hb s hs hsp z _).symm

end Moeller

namespace Moeller

def fwRep (w a : ℕ) : ℕ → ℕ
  | 0 => a
  | t + 1 =>
    let u := fwRep w a t
    u + (u <<< (w * 2^t))

def fwStep (d e t x : ℕ) : ℕ :=
  let m := fwRep (2*e) (2^d-1) t
  (x &&& m) ||| ((x &&& (m <<< d)) <<< (e-d))

def fwSpread (b c : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | h+1, t, x => fwSpread b c h (t+1) (fwStep (b*2^h) (c*2^h) t x)

def fwFast (b c h : ℕ) (x : ℤ) : ℤ :=
  let shift := 2^(b-1)
  let y := (x + (fwRep b shift h : ℤ)).toNat
  ↑(fwSpread b c h 0 y) - (fwRep c shift h : ℤ)

end Moeller

namespace Moeller
open Finset

def fwCat (r x y : ℕ) : ℕ := x + (y <<< r)

lemma fwCat_lt {r x y : ℕ} (hx : x < 2^r) (hy : y < 2^r) :
    fwCat r x y < 2^(r+r) := by
  rw [fwCat, Nat.shiftLeft_eq, pow_add]
  have h := Nat.mul_le_mul_right (2^r) hy
  rw [Nat.succ_mul] at h
  omega

lemma fwCat_low {r x : ℕ} (hx : x < 2^r) (y : ℕ) :
    fwCat r x y % 2^r = x := by
  rw [fwCat, Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

lemma fwCat_high {r x : ℕ} (hx : x < 2^r) (y : ℕ) :
    fwCat r x y >>> r = y := by
  rw [fwCat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hx, zero_add]

lemma fwCat_self (r x : ℕ) : fwCat r (x % 2^r) (x >>> r) = x := by
  rw [fwCat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, mul_comm, Nat.mod_add_div]

lemma fwCat_and {r x u : ℕ} (hx : x < 2^r) (hu : u < 2^r) (y v : ℕ) :
    (fwCat r x y &&& fwCat r u v) = fwCat r (x &&& u) (y &&& v) := by
  rw [← fwCat_self r (fwCat r x y &&& fwCat r u v), Nat.and_mod_two_pow,
    Nat.shiftRight_and_distrib, fwCat_low hx, fwCat_low hu, fwCat_high hx, fwCat_high hu]

lemma fwCat_or {r x u : ℕ} (hx : x < 2^r) (hu : u < 2^r) (y v : ℕ) :
    (fwCat r x y ||| fwCat r u v) = fwCat r (x ||| u) (y ||| v) := by
  rw [← fwCat_self r (fwCat r x y ||| fwCat r u v), Nat.or_mod_two_pow,
    Nat.shiftRight_or_distrib, fwCat_low hx, fwCat_low hu, fwCat_high hx, fwCat_high hu]

lemma fwCat_shl (r x y k : ℕ) :
    fwCat r x y <<< k = fwCat r (x <<< k) (y <<< k) := by
  simp only [fwCat, Nat.shiftLeft_eq]
  ring

lemma fwMask_lt {d e : ℕ} (h : d ≤ e) (t : ℕ) :
    fwRep (2*e) (2^d-1) t <<< e < 2^(2*e*2^t) := by
  induction t with
  | zero =>
    rw [fwRep, pow_zero, mul_one, two_mul, pow_add, Nat.shiftLeft_eq]
    have hpow : 2^d-1 < (2 : ℕ)^e :=
      lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.pow_le_pow_right (by decide) h)
    exact Nat.mul_lt_mul_of_pos_right hpow (Nat.two_pow_pos _)
  | succ t ih =>
    change fwCat (2*e*2^t) _ _ <<< e < _
    rw [fwCat_shl, Nat.two_pow_succ, mul_add]
    exact fwCat_lt ih ih

lemma fwRight_lt {d e m r : ℕ} (h : d ≤ e) (hm : m <<< e < 2^r) (x : ℕ) :
    (x &&& (m <<< d)) <<< (e-d) < 2^r := by
  apply lt_of_le_of_lt _ hm
  have hs : (m <<< d) <<< (e-d) = m <<< e := by
    rw [← Nat.shiftLeft_add, Nat.add_sub_of_le h]
  rw [← hs, Nat.shiftLeft_eq, Nat.shiftLeft_eq (m <<< d)]
  exact Nat.mul_le_mul_right _ Nat.and_le_right

lemma fwStep_lt {d e : ℕ} (h : d ≤ e) (t x : ℕ) :
    fwStep d e t x < 2^(2*e*2^t) := by
  have hm := fwMask_lt h t
  unfold fwStep
  exact Nat.or_lt_two_pow (lt_of_le_of_lt (Nat.and_le_right.trans Nat.le_shiftLeft) hm)
    (fwRight_lt h hm x)

lemma fwStep_cat {d e t x : ℕ} (h : d ≤ e) (hx : x < 2^(2*e*2^t)) (y : ℕ) :
    fwStep d e (t+1) (fwCat (2*e*2^t) x y) =
      fwCat (2*e*2^t) (fwStep d e t x) (fwStep d e t y) := by
  let m := fwRep (2*e) (2^d-1) t
  let r := 2*e*2^t
  have hm : m <<< e < 2^r := fwMask_lt h t
  have hm₀ : m < 2^r := lt_of_le_of_lt Nat.le_shiftLeft hm
  have hm₁ : m <<< d < 2^r := by
    rw [Nat.shiftLeft_eq] at hm ⊢
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) hm
  have hu : fwRep (2*e) (2^d-1) (t+1) = fwCat r m m := rfl
  unfold fwStep
  rw [hu]
  dsimp only
  rw [fwCat_shl, fwCat_and hx hm₀, fwCat_and hx hm₁, fwCat_shl,
    fwCat_or (lt_of_le_of_lt Nat.and_le_right hm₀) (fwRight_lt h hm x)]

lemma fwStep_one {d e x y : ℕ} (h : d ≤ e) (hx : x < 2^d) (hy : y < 2^d) :
    fwStep d e 0 (fwCat d x y) = fwCat e x y := by
  have hz : (2^d-1) <<< d = fwCat d 0 (2^d-1) := by simp only [fwCat, zero_add]
  have ht : fwCat d x y &&& ((2^d-1) <<< d) = y <<< d := by
    rw [hz, fwCat_and hx (Nat.two_pow_pos d), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy]
    simp [fwCat]
  have hxe : x < 2^e := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h)
  unfold fwStep
  dsimp only [fwRep]
  rw [Nat.and_two_pow_sub_one_eq_mod, fwCat_low hx, ht, ← Nat.shiftLeft_add, Nat.add_sub_of_le h,
    fwCat, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hxe, add_comm]

lemma fwSpread_cat {b c : ℕ} (hc : b ≤ c) (k t x y : ℕ) (hx : x < 2^(c*2^k*2^t)) :
    fwSpread b c k (t+1) (fwCat (c*2^k*2^t) x y) =
      fwCat (c*2^k*2^t) (fwSpread b c k t x) (fwSpread b c k t y) := by
  induction k generalizing t x y with
  | zero => rfl
  | succ k ih =>
    have e1 : c*2^(k+1)*2^t = 2*(c*2^k)*2^t := by ring
    have e2 : c*2^k*2^(t+1) = 2*(c*2^k)*2^t := by ring
    have h := Nat.mul_le_mul_right (2^k) hc
    rw [e1] at hx ⊢
    simp only [fwSpread]
    rw [fwStep_cat h hx]
    have hs := ih (t+1) (fwStep (b*2^k) (c*2^k) t x) (fwStep (b*2^k) (c*2^k) t y)
    rw [e2] at hs
    exact hs (fwStep_lt h _ _)

def fwWords (b s : ℕ) : ℕ → (ℕ → ℤ) → ℕ
  | 0, f => (f 0 + s).toNat
  | k+1, f => fwCat (b*2^k) (fwWords b s k f) (fwWords b s k (fun i => f (2^k + i)))

lemma fwWords_lt {b s k : ℕ} {f : ℕ → ℤ}
    (hf : ∀ i < 2^k, f i + s < (2 : ℤ)^b) :
    fwWords b s k f < 2^(b*2^k) := by
  induction k generalizing f with
  | zero =>
    rw [fwWords, pow_zero, mul_one]
    have h := hf 0 (by simp)
    have hp : 0 < (2:ℤ)^b := by positivity
    have he : (2:ℤ)^b = ↑((2:ℕ)^b) := by norm_cast
    omega
  | succ k ih =>
    rw [fwWords, Nat.two_pow_succ, mul_add]
    rw [Nat.two_pow_succ] at hf
    exact fwCat_lt (ih fun i hi => hf i (by omega)) (ih fun i hi => hf _ (by omega))

lemma fwWords_spread {b c s k : ℕ} (hc : b ≤ c) {f : ℕ → ℤ}
    (hf : ∀ i < 2^k, f i + s < (2 : ℤ)^b) :
    fwSpread b c k 0 (fwWords b s k f) = fwWords c s k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Nat.two_pow_succ] at hf
    have hl : ∀ i < 2^k, f i + s < (2:ℤ)^b := fun i hi => hf i (by omega)
    have hr : ∀ i < 2^k, f (2^k+i) + s < (2:ℤ)^b := fun i hi => hf _ (by omega)
    have hx := fwWords_lt hl
    have hy := fwWords_lt hr
    have h := Nat.mul_le_mul_right (2^k) hc
    have hx' : fwWords b s k f < 2^(c*2^k*2^0) := by
      rw [pow_zero, mul_one]
      exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h)
    have hs := fwSpread_cat hc k 0 _ (fwWords b s k (fun i => f (2^k+i))) hx'
    rw [pow_zero, mul_one] at hs
    simp only [fwWords, fwSpread]
    rw [fwStep_one h hx hy, hs, ih hl, ih hr]

lemma fwWords_cast (b : ℕ) {s k : ℕ} {f : ℕ → ℤ}
    (hf : ∀ i < 2^k, 0 ≤ f i + s) :
    (fwWords b s k f : ℤ) = digits (2^b) (2^k) f + fwRep b s k := by
  induction k generalizing f with
  | zero =>
    simp only [fwWords, fwRep, digits, pow_zero, sum_range_one, mul_one, Int.toNat_of_nonneg (hf 0 (by simp))]
  | succ k ih =>
    rw [Nat.two_pow_succ] at hf
    have hl : ∀ i < 2^k, 0 ≤ f i + s := fun i hi => hf i (by omega)
    have hr : ∀ i < 2^k, 0 ≤ f (2^k+i) + s := fun i hi => hf _ (by omega)
    rw [fwWords, fwRep, Nat.two_pow_succ, digits_add]
    simp only [fwCat, Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ih hl, ih hr, pow_mul]
    ring

lemma fwFast_digits {b c k : ℕ} (hb : 0 < b) (hc : b ≤ c) {f : ℕ → ℤ}
    (hf : ∀ i < 2^k, 2 * |f i| < (2 : ℤ)^b) :
    fwFast b c k (digits (2^b) (2^k) f) = digits (2^c) (2^k) f := by
  let s : ℕ := 2^(b-1)
  have hs : 2 * (s:ℤ) = (2:ℤ)^b := by
    unfold s
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', Nat.sub_add_cancel hb]
  have hlo : ∀ i < 2^k, 0 ≤ f i + s := by
    intro i hi
    have := hf i hi
    have := neg_le_abs (f i)
    omega
  have hhi : ∀ i < 2^k, f i + s < (2:ℤ)^b := by
    intro i hi
    have := hf i hi
    have := le_abs_self (f i)
    omega
  unfold fwFast
  dsimp only
  rw [← fwWords_cast b hlo, Int.toNat_natCast, fwWords_spread hc hhi,
    fwWords_cast c hlo, add_sub_cancel_right]

lemma fwPadded (B : ℤ) {L m : ℕ} (hlen : L+1 ≤ m) (f : ℕ → ℤ) :
    digits B m (fun i => if i ≤ L then f i else 0) = encode B L f := by
  unfold digits encode
  rw [← sum_subset (range_mono hlen) (fun i _ hi => show (if i ≤ L then f i else 0) * B^i = 0 by
    rw [if_neg (show ¬i ≤ L by simp at hi; omega), zero_mul])]
  exact sum_congr rfl fun i hi => by rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem fwFast_encode {b c h L : ℕ} {f : ℕ → ℤ} {v : ℤ}
    (hb : 0 < b) (hc : b ≤ c) (hn : L+1 ≤ 2^h)
    (hm : 2 * mass L f < (2 : ℤ)^b)
    (he : encode (2^b) L f ≡ v [ZMOD ((2 : ℤ)^b)^(L+1)]) :
    fwFast b c h (center (((2 : ℤ)^b)^(L+1)) v) = encode (2^c) L f := by
  let g : ℕ → ℤ := fun i => if i ≤ L then f i else 0
  have hg : ∀ i < 2^h, 2 * |g i| < (2 : ℤ)^b := by
    intro i _
    by_cases h : i ≤ L
    · rw [show g i = f i by simp [g,h]]
      have := mass_coeff L f h
      omega
    · rw [show g i = 0 by simp [g,h], abs_zero, mul_zero]
      positivity
  rw [← center_range he (packed_range hm), ← fwPadded _ hn f, fwFast_digits hb hc hg, fwPadded _ hn]

end Moeller

namespace Moeller
open Finset

def fwTree (b c h L : ℕ) (z : ℤ) (qs : List ℕ) (s u v : Finset ℕ) : ℤ :=
  let x := tree (2^b) L z qs s u
  packLarge (2^c) L s v z * fwFast b c h (center (((2 : ℤ)^b)^(L+1)) x)

theorem read_fwTree (b c h L : ℕ) {qs : List ℕ} {s u v P : Finset ℕ} {z : ℤ}
    (hbpos : 0 < b) (hbc : b ≤ c) (hlen : L+1 ≤ 2^h)
    (ho : qs.Pairwise (· < ·)) (hd : Disjoint qs.toFinset s) (huv : Disjoint v u)
    (hP : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ u, Nat.Prime p) (hv : ∀ p ∈ v, Nat.Prime p)
    (ha : qs.toFinset ⊆ P) (hs : s ⊆ P) (hz : z = 1 ∨ z = -1)
    (hfar : ∀ p ∈ v, ∀ q ∈ qs.toFinset, L < p*q)
    (hb : 2 * scoreBound L P u < (2 : ℤ)^b) (hc : 2 * scoreBound L P (v ∪ u) < (2 : ℤ)^c) :
    rawBlock s (v ∪ u) qs.toFinset z L = roundDigit (2^c) L (fwTree b c h L z qs s u v) := by
  have ha' : ∀ p ∈ qs.toFinset, Nat.Prime p := fun p h => hP p (ha h)
  have hs' : ∀ p ∈ s, Nat.Prime p := fun p h => hP p (hs h)
  have hfull : ∀ p ∈ v ∪ u, Nat.Prime p :=
    fun p h => (mem_union.mp h).elim (hv p) (hu p)
  have hinner := (rawBlock_encode (2^b) L ha' hs' hu z).trans
    (tree_correct (2^b) L hz qs s u ho ha' hs' hu hd)
  have hm := rawBlock_bound hP hu ha hs L z
  have hm' := rawBlock_bound hP hfull ha hs L z
  have he := (rawBlock_encode (2^c) L ha' hs' hfull z).trans
    (branch_factor (2^c) L hs' ha' hv hd huv hfar hz)
  symm
  refine roundDigit_spec (by omega) ?_
  unfold fwTree
  dsimp only
  rw [fwFast_encode hbpos hbc hlen (by omega) hinner]
  exact he.trans ((rawBlock_encode (2^c) L ha' hs' hu z).symm.mul_left _)

end Moeller

namespace Moeller
structure Job where
  b : ℕ
  L : ℕ
  z : ℤ
  qs : List ℕ
  s : List ℕ
  u : List ℕ

namespace Job

def run (t : Job) : ℕ := zzTree t.b t.L t.z t.qs t.s t.u

def child (t : Job) (take : Bool) : Job :=
  match t.qs with
  | [] => t
  | q :: qs =>
    ⟨t.b,t.L,t.z,qs,if take then q::t.s else t.s,t.u.filter (fun p => p*q ≤ t.L)⟩

def join (t : Job) (x y : ℕ) : ℕ :=
  match t.qs with
  | [] => x
  | q :: _ =>
    let n := t.b*(t.L+1)
    zzAvg t.b t.L t.s t.z (t.u.filter fun p => t.L < p*q)
      ((q*x + zzApply n t.s (t.b*q) (-t.z) y) &&& (2^n-1))

lemma node (t : Job) : t.run = t.join (t.child false).run (t.child true).run := by
  rcases t with ⟨b,L,z,qs,s,u⟩
  cases qs <;> rfl

variable {α : Type}
def pair (f : Job → α) (t : Job) := (f (t.child false), f (t.child true))
def check (ok : Job → α → Prop) (t : Job) (p : α × α) : Prop :=
  ok (t.child false) p.1 ∧ ok (t.child true) p.2
def read (g : Job → α → ℕ) (t : Job) (p : α × α) :=
  t.join (g (t.child false) p.1) (g (t.child true) p.2)

def good (ok : Job → α → Prop) (g : Job → α → ℕ) :=
  ∀ (t : Job) (v : α), ok t v → t.run = g t v

lemma both {ok : Job → α → Prop} {g : Job → α → ℕ}
    (h : good ok g) : good (check ok) (read g) := by
  intro t v hv
  exact (node t).trans (congrArg₂ t.join (h _ _ hv.1) (h _ _ hv.2))

def leaf (t : Job) (v : ℕ) := t.run = v
def val (_ : Job) (v : ℕ) := v
lemma one : good leaf val := by
  exact fun _ _ h => h

def store (f : Job → α) (g : Job → α → ℕ) (t : Job) : ℕ × α :=
  let v := f t
  (g t v, v)
def verify (ok : Job → α → Prop) (g : Job → α → ℕ) (t : Job) (v : ℕ × α) :=
  ok t v.2 ∧ g t v.2 = v.1
def get (_ : Job) (v : ℕ × α) := v.1

lemma cached {ok : Job → α → Prop} {g : Job → α → ℕ}
    (h : good ok g) : good (verify ok g) get := by
  exact fun t v hv => (h t v.2 hv.1).trans hv.2

def oct := store (pair (pair (pair run))) (read (read (read val)))
def octOK := verify (check (check (check leaf))) (read (read (read val)))
lemma eight : good octOK get := by
  exact cached (both (both (both one)))

def batch := store (pair (pair (pair oct))) (read (read (read get)))
def batchOK := verify (check (check (check octOK))) (read (read (read get)))
lemma sixtyFour : good batchOK get := by
  exact cached (both (both (both eight)))

end Job
end Moeller

namespace Moeller.Job

/-- Compute the two candidate subtrees concurrently and keep their original order. -/
def parPair {α : Type} (f : Job → α) (t : Job) : α × α :=
  let right := Task.spawn (fun _ => f (t.child true))
  let left := f (t.child false)
  (left, right.get)

def parBatch := store (parPair (parPair (pair oct))) (read (read (read get)))
def parOct := store (parPair (parPair (pair run))) (read (read (read val)))

lemma parBatch_eq : parBatch = batch := by
  rfl

lemma parOct_eq : parOct = oct := by
  rfl

end Moeller.Job

namespace Moeller
open Finset

def Job.finalDigit (t : Job) (c h o r : ℕ) : ℤ :=
  let v := zzApply (t.b*(t.L+1)) t.s t.b t.z r
  roundDigit (2^c) t.L (o * fwFast t.b c h (center (((2:ℤ)^t.b)^(t.L+1)) v))

lemma Job.inner {t : Job} (hb : 0 < t.b) (hz : t.z = 1 ∨ t.z = -1)
    (ho : t.qs.Pairwise (· < ·)) (hs : t.s.Nodup) (hu : t.u.Nodup)
    (ha : ∀ p ∈ t.qs.toFinset, Nat.Prime p) (hsp : ∀ p ∈ t.s.toFinset, Nat.Prime p)
    (hup : ∀ p ∈ t.u.toFinset, Nat.Prime p) (hd : Disjoint t.qs.toFinset t.s.toFinset) :
    encode (2^t.b) t.L (rawBlock t.s.toFinset t.u.toFinset t.qs.toFinset t.z) ≡
      (zzApply (t.b*(t.L+1)) t.s t.b t.z t.run : ℤ) [ZMOD ((2:ℤ)^t.b)^(t.L+1)] := by
  refine (rawBlock_encode _ _ ha hsp hup t.z).trans ?_
  rw [← pow_mul]
  exact zzTree_spec hb _ hz _ _ _ ho hs hu ha hsp hup hd

theorem Job.finalDigit_eq (t : Job) {c h o : ℕ} {v : Finset ℕ}
    (hb : 0 < t.b) (hc : t.b ≤ c) (hh : t.L+1 ≤ 2^h)
    (hz : t.z = 1 ∨ t.z = -1) (ho : t.qs.Pairwise (· < ·)) (hs : t.s.Nodup) (hu : t.u.Nodup)
    (ha : ∀ p ∈ t.qs.toFinset, Nat.Prime p) (hsp : ∀ p ∈ t.s.toFinset, Nat.Prime p)
    (hup : ∀ p ∈ t.u.toFinset, Nat.Prime p) (hd : Disjoint t.qs.toFinset t.s.toFinset)
    (hv : ∀ p ∈ v, Nat.Prime p) (hv' : Disjoint v t.u.toFinset)
    (hfar : ∀ p ∈ v, ∀ q ∈ t.qs.toFinset, t.L < p*q)
    (hin : 2 * mass t.L (rawBlock t.s.toFinset t.u.toFinset t.qs.toFinset t.z) < (2 : ℤ)^t.b)
    (hout : 2 * mass t.L (rawBlock t.s.toFinset (v ∪ t.u.toFinset) t.qs.toFinset t.z) < (2:ℤ)^c)
    (he : packLarge ((2:ℤ)^c) t.L t.s.toFinset v t.z ≡ (o:ℤ) [ZMOD ((2:ℤ)^c)^(t.L+1)]) :
    rawBlock t.s.toFinset (v ∪ t.u.toFinset) t.qs.toFinset t.z t.L =
      t.finalDigit c h o t.run := by
  have hj := t.inner hb hz ho hs hu ha hsp hup hd
  have hall : ∀ p ∈ v ∪ t.u.toFinset, Nat.Prime p :=
    fun p hp => (mem_union.mp hp).elim (hv p) (hup p)
  have h₁ := (rawBlock_encode ((2:ℤ)^c) _ ha hsp hall t.z).trans
    (branch_factor _ _ hsp ha hv hd hv' hfar hz)
  unfold Job.finalDigit
  dsimp only
  rw [fwFast_encode hb hc hh hin hj]
  exact (roundDigit_spec hout (h₁.trans
    (he.mul (rawBlock_encode _ _ ha hsp hup t.z).symm))).symm

lemma Job.cert64 (t : Job) {c h o : ℕ} {k : ℤ} (a : _)
    (ha : t.batchOK a) (he : t.finalDigit c h o (t.get a) = k) :
    t.finalDigit c h o t.run = k := by
  rw [sixtyFour t a ha, he]

lemma Job.cert8 (t : Job) {c h o : ℕ} {k : ℤ} (a : _)
    (ha : t.octOK a) (he : t.finalDigit c h o (t.get a) = k) :
    t.finalDigit c h o t.run = k := by
  rw [eight t a ha, he]

end Moeller

namespace Moeller
open Finset

def qPrimes : List ℕ := [37,31,29,23,19,17,13,11,7,5,3]
def qFree := ([19,23,29,31,37] : List ℕ).toFinset

def qPair : ℕ × ℕ := wRaw qPrimes 1538 1 *
  ∏ p ∈ inner1538, wAdd (wRaw qPrimes (1538/p) p) p

lemma qPair_spec : wVal qPair = wPart 1538 small1538 inner1538 := by
  have he : qPrimes.toFinset = small1538 := by decide
  have h : ∀ n p, wVal (wRaw qPrimes n p) = wBound n p small1538 := by
    rw [← he]
    exact wRaw_spec (by decide) (he.symm ▸ small1538_prime)
  rw [qPair, wPart, wVal_mul, h, wVal_prod]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have h1 := wBound_one (1538/p) p (inner1538_prime p hp).ne_zero small1538_prime
  rw [← h] at h1
  rw [wVal_add _ _ h1, h]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem qNumeric : 2 * (∏ p ∈ qFree, (p+1)) * 64^1538 * qPair.1 <
    2^168 * 63^1538 * qPair.2 := by
  decide +kernel

lemma qEstimate : 2 * (∏ p ∈ qFree, ((p : ℚ)+1)) * wPart 1538 small1538 inner1538 <
    (2 : ℚ)^168 * wBase^1538 := by
  have h := wCross (x := qPair) (by decide +kernel) qNumeric
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
    Nat.cast_ofNat, qPair_spec] at h
  rw [wBase, div_pow]
  exact h

theorem qInnerLim {s : Finset ℕ} (hs : s ⊆ prefix1538) (z : ℤ) :
    2 * mass 1538 (rawBlock s inner1538 qFree z) < (2 : ℤ)^168 := by
  have h := wMass_block (v := ∅) small1538_prime inner1538_prime (by simp) (by simp)
    (by decide : qFree ⊆ small1538) (hs.trans (by decide)) 1538 z
  simp only [empty_union, outerMass, prod_empty, Int.cast_one, mul_one] at h
  have hb := mul_le_mul_of_nonneg_left ((wMass_lower _ _).trans h) (by norm_num : (0 : ℚ) ≤ 2)
  have hf : (2 : ℚ) * (mass 1538 (rawBlock s inner1538 qFree z) : ℚ) < 2^168 := by
    apply (mul_lt_mul_iff_left₀ (pow_pos wBase_pos 1538)).mp
    rw [← mul_assoc, ← mul_assoc] at hb
    exact hb.trans_lt qEstimate
  exact_mod_cast hf

end Moeller

namespace Moeller
open Finset

theorem fullRadix1538 :
    2 * scoreBound 1538 small1538 (outer1538 ∪ inner1538) < (2 : ℤ)^2715 := by
  exact fullRadix_from_inner1538 innerRadix1538 disjoint1538

instance (t : Job) (v : ℕ) : Decidable (t.leaf v) := inferInstanceAs (Decidable (t.run = v))

def freeList1538 : List ℕ := [19,23,29,31,37]
def nearList1538 : List ℕ := [41,43,47,53,59,61,67,71,73,79]
def makeJob1538 (s : List ℕ) (z : ℤ) : Job :=
  ⟨168,1538,z,freeList1538,s,nearList1538⟩

lemma nearList1538_eq : nearList1538.toFinset = inner1538 := by
  decide +kernel

lemma innerLim1538 {s : Finset ℕ} (hs : s ⊆ prefix1538) (z : ℤ) :
    2 * mass 1538 (rawBlock s inner1538 freeList1538.toFinset z) < (2:ℤ)^168 := by
  exact qInnerLim hs z

lemma fullLim1538 {s : Finset ℕ} (hs : s ⊆ prefix1538) (z : ℤ) :
    2 * mass 1538 (rawBlock s (outer1538 ∪ inner1538) freeList1538.toFinset z) < (2:ℤ)^2715 := by
  have hu : ∀ p ∈ (outer1538 ∪ inner1538), Nat.Prime p :=
    fun p hp => (mem_union.mp hp).elim (outer1538_prime p) (inner1538_prime p)
  have sub : s ⊆ small1538 := hs.trans (by decide : prefix1538 ⊆ small1538)
  have hb := rawBlock_bound small1538_prime hu
    (by decide : freeList1538.toFinset ⊆ small1538) sub 1538 z
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by decide : (0:ℤ) ≤ 2)) fullRadix1538

theorem blockJob1538 (s : List ℕ) {t : Finset ℕ} {z : ℤ} {o : ℕ}
    (he : s.toFinset = t) (hs : s.Nodup) (ht : t ⊆ prefix1538) (hz : z = 1 ∨ z = -1)
    (ho : packLarge ((2:ℤ)^2715) 1538 t outer1538 z ≡ (o:ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)]) :
    rawBlock t (outer1538 ∪ inner1538) freeList1538.toFinset z 1538 =
      (makeJob1538 s z).finalDigit 2715 11 o (makeJob1538 s z).run := by
  subst t
  have hq : freeList1538.toFinset ⊆ small1538 := by decide
  have hp : s.toFinset ⊆ small1538 := ht.trans (by decide : prefix1538 ⊆ small1538)
  have hd := Disjoint.mono_right ht (show Disjoint freeList1538.toFinset prefix1538 by decide)
  have hu : ∀ p ∈ nearList1538.toFinset, Nat.Prime p := by
    rw [nearList1538_eq]
    exact inner1538_prime
  have hv : Disjoint outer1538 nearList1538.toFinset := by
    rw [nearList1538_eq]
    exact disjoint1538
  have hi := innerLim1538 ht z
  have hf := fullLim1538 ht z
  rw [← nearList1538_eq] at hi hf ⊢
  exact Job.finalDigit_eq (makeJob1538 s z) (by decide : 0 < 168)
    (by decide : 168 ≤ 2715) (by decide : 1538+1 ≤ 2^11) hz
    (by decide : freeList1538.Pairwise (· < ·)) hs (by decide : nearList1538.Nodup)
    (fun p hx => small1538_prime p (hq hx)) (fun p hx => small1538_prime p (hp hx))
    hu hd outer1538_prime hv far1538 hi hf ho

def freeList3076 : List ℕ := [19,23,29,31,37,41,43,47,53]
def nearList3076 : List ℕ := [59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157]
def makeJob3076 (s : List ℕ) (z : ℤ) : Job :=
  ⟨311,3076,z,freeList3076,s,nearList3076⟩

lemma nearList3076_eq : nearList3076.toFinset = inner3076 := by
  decide +kernel

lemma innerLim3076 {s : Finset ℕ} (hs : s ⊆ prefix1538) (z : ℤ) :
    2 * mass 3076 (rawBlock s inner3076 freeList3076.toFinset z) < (2:ℤ)^311 := by
  exact rawBlock3076_tight hs z

lemma fullLim3076 {s : Finset ℕ} (hs : s ⊆ prefix1538) (z : ℤ) :
    2 * mass 3076 (rawBlock s (outer3076 ∪ inner3076) freeList3076.toFinset z) < (2:ℤ)^4545 := by
  exact rawBlock3076_full_tight hs z

theorem blockJob3076 (s : List ℕ) {t : Finset ℕ} {z : ℤ} {o : ℕ}
    (he : s.toFinset = t) (hs : s.Nodup) (ht : t ⊆ prefix1538) (hz : z = 1 ∨ z = -1)
    (ho : packLarge ((2:ℤ)^4545) 3076 t outer3076 z ≡ (o:ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)]) :
    rawBlock t (outer3076 ∪ inner3076) freeList3076.toFinset z 3076 =
      (makeJob3076 s z).finalDigit 4545 12 o (makeJob3076 s z).run := by
  subst t
  have hq : freeList3076.toFinset ⊆ small3076 := by decide
  have hp : s.toFinset ⊆ small3076 := ht.trans (by decide : prefix1538 ⊆ small3076)
  have hd := Disjoint.mono_right ht (show Disjoint freeList3076.toFinset prefix1538 by decide)
  have hu : ∀ p ∈ nearList3076.toFinset, Nat.Prime p := by
    rw [nearList3076_eq]
    exact inner3076_prime
  have hv : Disjoint outer3076 nearList3076.toFinset := by
    rw [nearList3076_eq]
    exact disjoint3076
  have hi := innerLim3076 ht z
  have hf := fullLim3076 ht z
  rw [← nearList3076_eq] at hi hf ⊢
  exact Job.finalDigit_eq (makeJob3076 s z) (by decide : 0 < 311)
    (by decide : 311 ≤ 4545) (by decide : 3076+1 ≤ 2^12) hz
    (by decide : freeList3076.Pairwise (· < ·)) hs (by decide : nearList3076.Nodup)
    (fun p hx => small3076_prime p (hq hx)) (fun p hx => small3076_prime p (hp hx))
    hu hd outer3076_prime hv far3076 hi hf ho

end Moeller

/-! Outer prime factors indexed by the number of relevant prefix choices. -/
namespace Moeller
open Finset

def outerBand (L : ℕ) (v : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  v.filter (fun p => p*a ≤ L ∧ L < p*b)

def outerTail (L : ℕ) (v : Finset ℕ) (a : ℕ) : Finset ℕ :=
  v.filter (fun p => p*a ≤ L)

def outerFactor (B : ℤ) (L : ℕ) (s v : Finset ℕ) (z : ℤ) : ℕ → ℤ
  | 0 => packLarge B L (s.filter (· < 3)) (outerBand L v 0 3) z
  | 1 => packLarge B L (s.filter (· < 5)) (outerBand L v 3 5) z
  | 2 => packLarge B L (s.filter (· < 7)) (outerBand L v 5 7) z
  | 3 => packLarge B L (s.filter (· < 11)) (outerBand L v 7 11) z
  | 4 => packLarge B L (s.filter (· < 13)) (outerBand L v 11 13) z
  | 5 => packLarge B L (s.filter (· < 17)) (outerBand L v 13 17) z
  | _ => packLarge B L s (outerTail L v 17) z

def groupedOuter (B : ℤ) (L : ℕ) (s v : Finset ℕ) (z : ℤ) : ℤ :=
  let g := outerFactor B L s v z
  g 0 * (g 1 * (g 2 * (g 3 * (g 4 * (g 5 * g 6)))))

def foldBands (N : ℕ) (f : ℕ → ℕ) : ℕ :=
  f 0 * (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * f 6 % N) % N) % N) % N) % N) % N

lemma outerTail_split (L : ℕ) (v : Finset ℕ) {a b : ℕ} (hab : a ≤ b) :
    outerBand L v a b ∪ outerTail L v b = outerTail L v a ∧
    Disjoint (outerBand L v a b) (outerTail L v b) := by
  constructor
  · ext p
    have h := Nat.mul_le_mul_left p hab
    simp only [outerBand, outerTail, mem_union, mem_filter]
    constructor
    · rintro (⟨hp, hpa, _⟩ | ⟨hp, hpb⟩)
      · exact ⟨hp,hpa⟩
      · exact ⟨hp,h.trans hpb⟩
    · rintro ⟨hp,hpa⟩
      exact (lt_or_ge L (p*b)).imp (fun h => ⟨hp,hpa,h⟩) (fun h => ⟨hp,h⟩)
  · exact disjoint_left.mpr fun _ h k =>
      (not_lt_of_ge (mem_filter.mp k).2) (mem_filter.mp h).2.2

lemma packLarge_band (B : ℤ) (L : ℕ) {s v : Finset ℕ} {z : ℤ}
    (hs : ∀ q ∈ s, Nat.Prime q) (hv : ∀ p ∈ v, Nat.Prime p)
    (hz : z = 1 ∨ z = -1) (a b : ℕ) (hab : a ≤ b) :
    packLarge B L s (outerTail L v a) z ≡
      packLarge B L (s.filter (· < b)) (outerBand L v a b) z *
      packLarge B L s (outerTail L v b) z [ZMOD B^(L+1)] := by
  let lo := s.filter (· < b)
  let hi := s.filter (fun q => b ≤ q)
  have hu : hi ∪ lo = s := by
    ext p
    simp only [hi, lo, mem_union, mem_filter, ← and_or_left, le_or_gt, and_true]
  have hd : Disjoint hi lo := disjoint_left.mpr fun _ h k =>
    (not_lt_of_ge (mem_filter.mp h).2) (mem_filter.mp k).2
  have hl : ∀ q ∈ lo, Nat.Prime q := fun q h => hs q (mem_filter.mp h).1
  have hh : ∀ q ∈ hi, Nat.Prime q := fun q h => hs q (mem_filter.mp h).1
  have hp : ∀ p ∈ outerBand L v a b, Nat.Prime p := fun p h => hv p (mem_filter.mp h).1
  have ht : ∀ p ∈ outerBand L v a b, ∀ q ∈ hi, L < p*q := fun p h q k =>
    (mem_filter.mp h).2.2.trans_le (Nat.mul_le_mul_left p (mem_filter.mp k).2)
  obtain ⟨he,hdis⟩ := outerTail_split L v hab
  have hr := packLarge_split B L hl hh hp hd hdis ht hz
  rw [hu, he] at hr
  exact hr

lemma packLarge_grouped (B : ℤ) (L : ℕ) {s v : Finset ℕ} {z : ℤ}
    (hs : ∀ q ∈ s, Nat.Prime q) (hv : ∀ p ∈ v, Nat.Prime p) (hz : z = 1 ∨ z = -1) :
    packLarge B L s v z ≡ groupedOuter B L s v z [ZMOD B^(L+1)] := by
  have h := packLarge_band B L hs hv hz
  have he : outerTail L v 0 = v := by simp [outerTail]
  have h0 := h 0 3 (by decide)
  rw [he] at h0
  unfold groupedOuter
  dsimp only
  refine h0.trans ((Int.ModEq.refl _).mul ?_)
  refine (h 3 5 (by decide)).trans ((Int.ModEq.refl _).mul ?_)
  refine (h 5 7 (by decide)).trans ((Int.ModEq.refl _).mul ?_)
  refine (h 7 11 (by decide)).trans ((Int.ModEq.refl _).mul ?_)
  refine (h 11 13 (by decide)).trans ((Int.ModEq.refl _).mul ?_)
  exact h 13 17 (by decide)

lemma grouped3076 (B : ℤ) {s : Finset ℕ} {z : ℤ}
    (hs : s ⊆ prefix1538) (hz : z = 1 ∨ z = -1) :
    packLarge B 3076 s outer3076 z ≡ groupedOuter B 3076 s outer3076 z [ZMOD B^(3076+1)] := by
  have hp : ∀ p ∈ prefix1538, Nat.Prime p := by decide
  exact packLarge_grouped B 3076 (fun p h => hp p (hs h)) outer3076_prime hz

lemma grouped1538 (B : ℤ) {s : Finset ℕ} {z : ℤ}
    (hs : s ⊆ prefix1538) (hz : z = 1 ∨ z = -1) :
    packLarge B 1538 s outer1538 z ≡ groupedOuter B 1538 s outer1538 z [ZMOD B^(1538+1)] := by
  have hp : ∀ p ∈ prefix1538, Nat.Prime p := by decide
  exact packLarge_grouped B 1538 (fun p h => hp p (hs h)) outer1538_prime hz

lemma foldBands_mul {N a b : ℕ} {x y : ℤ}
    (ha : x ≡ (a : ℤ) [ZMOD (N : ℤ)]) (hb : y ≡ (b : ℤ) [ZMOD (N : ℤ)]) :
    x * y ≡ ((a*b % N : ℕ) : ℤ) [ZMOD (N : ℤ)] := by
  rw [Int.natCast_emod, Nat.cast_mul]
  exact (ha.mul hb).trans (Int.mod_modEq _ _).symm

lemma foldBands_spec (N : ℕ) (f : ℕ → ℕ) (g : ℕ → ℤ)
    (h : ∀ i, i < 7 → g i ≡ (f i : ℤ) [ZMOD (N : ℤ)]) :
    g 0 * (g 1 * (g 2 * (g 3 * (g 4 * (g 5 * g 6))))) ≡
      (foldBands N f : ℤ) [ZMOD (N : ℤ)] := by
  exact foldBands_mul (h 0 (by decide)) <|
    foldBands_mul (h 1 (by decide)) <|
    foldBands_mul (h 2 (by decide)) <|
    foldBands_mul (h 3 (by decide)) <|
    foldBands_mul (h 4 (by decide)) <|
    foldBands_mul (h 5 (by decide)) (h 6 (by decide))

lemma groupedOuter_fold (B : ℤ) (L : ℕ) (s v : Finset ℕ) (z : ℤ) (N : ℕ) (f : ℕ → ℕ)
    (hN : (N : ℤ) = B^(L+1))
    (h : ∀ i, i < 7 → outerFactor B L s v z i ≡ (f i : ℤ) [ZMOD B^(L+1)]) :
    groupedOuter B L s v z ≡ (foldBands N f : ℤ) [ZMOD B^(L+1)] := by
  rw [← hN] at h ⊢
  exact foldBands_spec N f (outerFactor B L s v z) h

end Moeller

namespace Moeller

lemma ogApp (b L : ℕ) (s : List ℕ) (z : ℤ) (u v : List ℕ) (x : ℕ) :
    zzAvg b L s z (u ++ v) x = zzAvg b L s z v (zzAvg b L s z u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons p u ih =>
    simp only [List.cons_append, zzAvg]
    exact ih _

lemma ogBand {b L : ℕ} {s u : List ℕ} {v : Finset ℕ} {z : ℤ} {x : ℕ}
    (hb : 0 < b) (hs : s.Nodup) (hsp : ∀ p ∈ s.toFinset, Nat.Prime p)
    (hu : u.Nodup ∧ u.toFinset = v ∧ ∀ p ∈ v, Nat.Prime p)
    (h : zzAvg b L s z u 1 = x) :
    packLarge ((2:ℤ)^b) L s.toFinset v z ≡ (x:ℤ) [ZMOD ((2:ℤ)^b)^(L+1)] := by
  obtain ⟨hnd, rfl, hp⟩ := hu
  have hh := zzAvg_spec hb L hs hnd hsp hp z 1
  rw [h, Nat.cast_one, one_mul, pow_mul] at hh
  exact hh.symm

lemma ogRest {b L : ℕ} {t s v : Finset ℕ} {z : ℤ} {x : ℕ}
    (hh : packLarge ((2:ℤ)^b) L s v z ≡ (x:ℤ) [ZMOD ((2:ℤ)^b)^(L+1)]) (he : t = s) :
    packLarge ((2:ℤ)^b) L t v z ≡ (x:ℤ) [ZMOD ((2:ℤ)^b)^(L+1)] := by
  exact he.symm ▸ hh

def ogV (N a b c d e f g : ℕ) : ℕ :=
  foldBands N (fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => g)


lemma ogJoin {B : ℤ} {L : ℕ} {s v : Finset ℕ} {z : ℤ} {N a b c d e f g : ℕ}
    (hg : packLarge B L s v z ≡ groupedOuter B L s v z [ZMOD B^(L+1)])
    (hn : (N : ℤ) = B^(L+1))
    (h0 : outerFactor B L s v z 0 ≡ (a:ℤ) [ZMOD B^(L+1)])
    (h1 : outerFactor B L s v z 1 ≡ (b:ℤ) [ZMOD B^(L+1)])
    (h2 : outerFactor B L s v z 2 ≡ (c:ℤ) [ZMOD B^(L+1)])
    (h3 : outerFactor B L s v z 3 ≡ (d:ℤ) [ZMOD B^(L+1)])
    (h4 : outerFactor B L s v z 4 ≡ (e:ℤ) [ZMOD B^(L+1)])
    (h5 : outerFactor B L s v z 5 ≡ (f:ℤ) [ZMOD B^(L+1)])
    (h6 : outerFactor B L s v z 6 ≡ (g:ℤ) [ZMOD B^(L+1)])
    : packLarge B L s v z ≡ (ogV N a b c d e f g : ℤ) [ZMOD B^(L+1)] := by
  refine hg.trans ?_
  rw [← hn] at h0 h1 h2 h3 h4 h5 h6 ⊢
  exact foldBands_mul h0 (foldBands_mul h1 (foldBands_mul h2 (foldBands_mul h3
    (foldBands_mul h4 (foldBands_mul h5 h6)))))

end Moeller

namespace Moeller
open Finset

def weight1538 (s : Finset ℕ) : ℤ := ∏ p ∈ prefix1538 \ s, (p : ℤ)

def contribution1538 (s : Finset ℕ) : ℤ :=
  weight1538 s * (rawBlock s (outer1538 ∪ inner1538) free1538.toFinset 1 1538 +
    rawBlock s (outer1538 ∪ inner1538) free1538.toFinset (-1) 1538)

theorem sum1538_eq :
    localScore 1538 = ∑ s ∈ prefix1538.powerset, contribution1538 s := by
  rw [← polyScore_eq, small1538_eq, big1538_eq, split1538]
  rfl

abbrev Entry1538 := Finset ℕ × ℤ × ℤ

def valid1538 : List Entry1538 → Prop
  | [] => True
  | (s, x, y) :: tail =>
    rawBlock s (outer1538 ∪ inner1538) free1538.toFinset 1 1538 = x ∧
    rawBlock s (outer1538 ∪ inner1538) free1538.toFinset (-1) 1538 = y ∧ valid1538 tail

def total1538 (xs : List Entry1538) : ℤ :=
  (xs.map fun t => weight1538 t.1 * (t.2.1 + t.2.2)).sum

lemma total1538_eq (xs : List Entry1538) (h : valid1538 xs) :
    total1538 xs = ((xs.map Prod.fst).map contribution1538).sum := by
  induction xs with
  | nil => rfl
  | cons row xs ih =>
    rcases row with ⟨s, x, y⟩
    rw [valid1538] at h
    obtain ⟨hx, hy, ht⟩ := h
    have hi := ih ht
    unfold total1538 at hi ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [hi, contribution1538, hx, hy]

theorem localScore1538_from_table (xs : List Entry1538) (h : valid1538 xs)
    (hnd : (xs.map Prod.fst).Nodup)
    (hset : (xs.map Prod.fst).toFinset = prefix1538.powerset) :
    localScore 1538 = total1538 xs := by
  rw [sum1538_eq, ← hset, List.sum_toFinset _ hnd, total1538_eq xs h]

def rowVal1538_00P : ℤ := -49320488372563425192310928584831765859583494994161305027041549799212391740997561829934445509540665397344163198119156288793391501009384062505767961132714072971768691240163715828723827725549921708617616540093819991932066212868812162930481819885480935628427650668887476511501376069016791807309830321147092691901540559520594329027767071484559269580583176777538191073134428060102846642423502040480506901700451555400240646535789141594497860945325265624905233560631448255690691001404477938187281218512214539752185826986579730366467625822810080834364889320417410784973614062732784099655680000000000000000000000000000000000000000000000000000000000
def rowVal1538_00M : ℤ := 679856161788110470676488805317975337777163559610872318323381848577698527047809184485409831102708344944588680974856381129276834037901620903813380128598783646516154935205858407187643581190200094142901165532527790113940344715476399126578220478982075811624380741084535307292688879729369637259183242741351581156793026562761315054342235677925099195907374975970095985235467436888910197517010571824312107041541957820702824271279973851695135119489048731262893277803759389890088818649829427090897794505856830600668386189397403927863972659559456444553608029241945313148194105630980674819194880000000000000000000000000000000000000000000000000000000000
def rowVal1538_01P : ℤ := 9706598518891186717482086130085051430824237718763474204672634253598778845804531231453194139824540406518716693705353781681274631777460692057696718717446901539511554278544223624046158044398739517966787700879820220311220644035609522111019815839125768824978381918590220726406505686038383357889994045259991702042493898750895062718665909446703535422866928536616951715176640584690477380468977888385988097691957082547506536051953214912686898368541019782522573047791278668171204927828070942328570186064345674275699565635162290207602993908300898826143293788354105105701375030507103301140480000000000000000000000000000000000000000000000000000000000
def rowVal1538_01M : ℤ := -317439672050739733714647338804372872582449989407467039632373082466192490495449064559136805667203722195991325230077202832811144263094961817185387679850787513704005739527316520189627091181301179613932138228148953325711416883225757655434220425425389825622551417908654753158930549180786232264393998048815057313314795391798711853744741486947996929193203526397894699222022272569678004957621735230075669396138803347861353889285370858407029133391394972978388671832047207025866347192128867301727951047757909758576619368482771123042174343435946558692287860912252266838969765238493486776320000000000000000000000000000000000000000000000000000000000
def rowVal1538_02P : ℤ := -8726294440256357240584855795537518777450032434072659247908180411816163113046302164418716841456533011646740502889696946828647141043487573439625900201351917945415876837326863580291385045556660145719151697050082324543857602457078557103055647444869848301990282988900537523344199979938063280397767848106921242534456035697097603758933302122610758818430672920735900623435931344786441934360073306657164995737362584041997996108766235840616748690461349241234603289265648233009412313935962742343112957943750245732899414179910287341641044418239287976173351524454093804092901726175565992427520000000000000000000000000000000000000000000000000000000000
def rowVal1538_02M : ℤ := -6397514780750545255608919628279657174149200352775879064070393119063295539055150342018162913456479138456205876003816919016582019721290621700882496733949512596839706621834454770537766879994165833804850126979025413497756337869176406536739735825776764661369810679954198839201045920623919555450317072857575878370998762813062388982442387027611280653941033434043062730607455779717401061975556206745262178496797218776452420774775078068669780780306309758622676001944954040107601369652623013423901595628115526578266751648730916073606794655974692397542720778247048903175825132497474284421120000000000000000000000000000000000000000000000000000000000
def rowVal1538_03P : ℤ := -32103491540114974931211545864810476440410353965831715973916124203538333744676424768470876368718478405324841186654106127997303732306581590276892014764689702548732797486526488041880940542409628115821516721245783157536284435632166900583350343951714198236114007858654142789291657423389895817805256503669734656201305675909146505621278419936897618488772603698637013762360220694598022107548443734213373127383553940819188801190861366410921372134152359496841638322362980541304969438231891301101168410655256312476855755992205094750781510198118473624501353078919314988340304806216385146388480000000000000000000000000000000000000000000000000000000000
def rowVal1538_03M : ℤ := -9397520882055111315266207062781798652936748462858289792310046489884546099697179501784970518690009751926656180945713538683299958507634310828354861490634522831070539625900763881741510453708636525006154901889009022618700358634903571982680567010958148582302780818146721093436672661180785547389247351078702611674202341932197256812859747723540479765109859538431558251530726410107744703507767917709966827588846854795465168403193678694535878031347577229819787290379136200994743101222315519170573515911083519214447995057871780977608856047603982504969091503463685604981239519078237863936000000000000000000000000000000000000000000000000000000000000
def rowVal1538_04P : ℤ := -1742121912399019931197057009276647343579933209805956766160318264622817445757830351235772195422902762930354336671753439213607285642488082969164300589866035165187669927564218725539805828439255786090560781470736550888879980533790318303945546522136194776925730454689982825639147480983180652310495142271180404515337283235641401169613870523008290184837880986938775667877162432022144845834803942442213882182800281876668062007188606359567046106826457028753938364668567146120191064675801834235704745662180040437867117752229697262014963575690691743316538375966798954895861877582249611755520000000000000000000000000000000000000000000000000000000000
def rowVal1538_04M : ℤ := -1221536574733204736054999434011771528800375912597399413258105639355315868137325910784047240127324684183680286872270687975390047438084002235874740501490116039805708843874971994661196230964705760364989059778147483896511113359974135512283122503210537199257915612906901833365303225932319497868789332013377143180636471892972625327352486060262879692667139566861342152568807235452297979729991567628401828996528338613601133748725985323720099009531521608694816302648678650245753805481493813386729678023650997149645455857140785646677865475327450161277891717164604333141650106405016871895040000000000000000000000000000000000000000000000000000000000
def rowVal1538_05P : ℤ := 20834573943920189509811505668960805527179793508142053316866278061291531133674166767739244269159812346072163548046525311404319118437936308792367776883312130486625093895411861169176356715386379153678928580369123158469867889096934688094683615515774037069477675656107667854112188243260973177202529103503165846316642845383561384382196906761412936612552359959907447479234085873179236896810123446660259166389141447095691724069266031773892094733020973347672201517200548547344271083935639606148213513594165233495164383556183259658920860448583271278339782599858821322151186012927684174151680000000000000000000000000000000000000000000000000000000000
def rowVal1538_05M : ℤ := 4461111661356905857476803752612783099130336585436031328549315339680290469888625314386082784792080221525788536428988853645857754485256871501502339981283529019225157118132641196531269638566198364005522294631137551594195461411554210275295988624278348384149579751609774883509193047340614302910980164422811611046755448192296059366270290659621418635876321864365567324425721292907197305075090613949181739710729012610726403120515464732970427129315554454100448033696804161082979572593346104189426915458833848375516261295551690215222758584677291473338764006625720008551589501171873653719040000000000000000000000000000000000000000000000000000000000
def rowVal1538_06P : ℤ := 73198048683469372602064332585381431503012450552361668705908506177111727300985453487845027781739220466132221636459565431221080869330746915491390384930847968455249965319912392287237933842217855355209670486500873544802613322484944620910063591418762920400372789163371403951057967911810122229018199377560241962641565685155690761207408507989242547453126540075725664899110239704700702467018351085709521319537861742377257550513299452768676544158680645114537401794138917408511986243903902899790650264074519528525603902936071232014583565015025342476120501325781992511822082535252280244961280000000000000000000000000000000000000000000000000000000000
def rowVal1538_06M : ℤ := 118983659513858636963647048941457300753444224156700947761940616375040401259336550905701744420199315237641943723339243580498906653770658569020510834217805063274127344156720767992936967113842706688107282841368381324041882169420388873781368375677406369412753678815989175173656308512809369722851866275775032894918382348683483913033887292649961843123461490156727632019058722880561826696436780606135437347141781640184409718356392325074431038338524217075574636819836500161623610374405668949966393450885271930044499844729750594141957421817420943716729998901176270625090883481238941980426240000000000000000000000000000000000000000000000000000000000
def rowVal1538_07P : ℤ := 215567569867231879630582624575762673820035373918326690293369999265800996903493155818231355798807949408010790831407802928228597075873458482311266519102752389930210571686513111036043862378771052816170505851483508636279732970573885331524364395468225189799899286898777877620193539435166904715718079278454736925583718884366960213081104361697451699170254077924014164546969241047034002278355185399771236614931663376116321692630025017281017212758110000839552515009276867201627580034836272049363834916827341602472591687439398232686408990499586125490058221511453545079328654378357607523942400000000000000000000000000000000000000000000000000000000000
def rowVal1538_07M : ℤ := -15234900444943790627452592850781765858584089122504816296806027363215833869954730586931517468439020906611762337790782230358503678761186378711642311460934921976212875919659338390164640057568053479336675036290251487758783530967777288212306932603234826116864058053172717219905419558031442872950980361093014951643697384499198226072153334100494695487747384131567868973731780389077893519958368947834150105108898581043621773558316013093476772125218163972575021768695509065075315293581637924701047820570563251456833693443409596374938643532262972163953268975253305093700914628040820502036480000000000000000000000000000000000000000000000000000000000
def rowVal1538_08P : ℤ := 35705152517334811583341987429384120770391168181140750166664685857338258880933232311320920580892925220677888909710767228355427978630622481308778071068430490731563976227124290591957384674733909486630705303139652226237424598848718990925808951476119574319542877099639188269495941915445948326035127753618840137550583413116115764694385770067789174998195146743209063651690830362798833985238552019727613971191769640703786057804342861231681135795718329243043085888045266404092675487194533692004812071485784375272079251205651906278188529243076038771313335227543923995775870994022365606707200000000000000000000000000000000000000000000000000000000000
def rowVal1538_08M : ℤ := 1285738644152518086230718698426569330395722965729002076737696462086647905098858880929977601728541672682392623083510545518384554385432695603916298480915088529096215200932594872048249438204421113246328256521850752203931430495555408310865332375970230734629222175194870086319826564794222630501360619655687496772183011157474285111992323898875723673436048427601652890910991170139580894099973376076201388835951518800658818458481001668935595914244891167434560205390163060729039633753549916282152159372848846507902470357578176878835459251595387804774801788696266298384499509244747359191040000000000000000000000000000000000000000000000000000000000
def rowVal1538_09P : ℤ := 39350555488831410885534400633525534164623269314716920583081171198168969945688561502947436604155320059650928655975300770551614123044272190399093180213486816419037619188783193531186982564943199740141128402943584611501701294072773641955434816827203323123881791139674675890504389498339518483058049008999311090928412399143878615850016417591860916720671712328481545311550988063539566199784878652377114943077102833345783491550339582777433323532776268416921264454881163016281949779431607059074168912292248063291554806015022866080343885771875495682794111463707002439892868779086980275240960000000000000000000000000000000000000000000000000000000000
def rowVal1538_09M : ℤ := 17925166782493933708798659607336456599531444803258407950247314104127941363748003711907877433856084053057031261095873086653864566782755427950714732177266655103151519574680065022889280015601877307953096089111026417443065154803898460435002032806988933539718704796985468904426195064305084258574878815316665705422029584708573102725423192591747573732104256230789918872204045511657420623982636536745102816156767402958522563333061118552886544810899301720690259570322607756392710000034470291996328484811430247599280500748550914875836559711002432142041183237222312449068108304393534743511040000000000000000000000000000000000000000000000000000000000
def rowVal1538_10P : ℤ := -43267139238704479375856715594972892401227897595164589801795886045265575034322679414909654896395052079584053632966266530153282540701219685982419869981435514522396693258369103033459425170508068918334069719640428990077588590533459024163375513282925874846393570266211829859750510265191573874994333613370741307774687932897717556710772213591685140810869808486585346014114701592140281004256429873669132767418469821720860654393057315700559714288153150747131777360223227741055985226421165220682394447128212222968583790962105108158520728458850745580484557107616578198220152788637165950074880000000000000000000000000000000000000000000000000000000000
def rowVal1538_10M : ℤ := -11822839515720997406297629994936327303157465633497786040256333911671367521017626380794239695750314770907148275065662413243749558626379013181223161333242930272194289921867620082258634868788381862362932635125349224617704308315429179414814827871118010957814406953291555632511002024753212626418966691951688061180967256520545434684687129053485116203187411693648485715818361592665849061530773294084472865817556416081097782039500451178627626355636495572573349832891782929844063498674549168086005924668691480040687410345608727025519210285428699347434532242343368570435200708588197935841280000000000000000000000000000000000000000000000000000000000
def rowVal1538_11P : ℤ := 554782355230636845203383497515585335184618515477787436009930558433059130941864057778361258158290041966047610753358516405699649360466963322680385804794828853452298277527708610205666896077628922546539504584456964666788686482212182098379245481733408194362381471376723703776268181563350677928741565503562304685157736491674950299701796138306263635221767379198162514740642829303078113397981649254282592889134651612583658379604764056409276509691024201801813998409494972679250190728484930442322413805364968810301972696504908331393860225563019699184616240065873984732837886080273520441425920000000000000000000000000000000000000000000000000000000000
def rowVal1538_11M : ℤ := -20894450003249580239237367365472854516909072155962385516104666927895810433768488934438569208867602480932958865205736523163920561042936861220079024897970307050064260992638368105855370346965661702210429968949740595819866206653834316446390910158878784007842418445581908774527619718656470692037482536213223769749587017210824666408123927160241491114979356252032412878751006522469723415523545994849186930429361757783572504772525262790579165801724371746793442424735092044877559781924912293777157088262659063962895900901044593101521300311957585926870650414227603351082429020762929396449280000000000000000000000000000000000000000000000000000000000
def rowVal1538_12P : ℤ := -10760825402042456923477525067897425663904799005289725556147023756175180510253124517151394583873755055884013616383027963931147281459195926907604479467718541743127672174563502093184189535655345567217820035618364823790611168173282712741791387958757171163301230243441343901539942969473773580392397938069497421844843626769206249839412945744980330797858768629263225496776443914694939674123935998335611838383178426681928012787006133243315596238191257989441566001110739751909582875593174310667182006443780188249200692423011725175995948917350918602687731817054868803254521063102790426951680000000000000000000000000000000000000000000000000000000000
def rowVal1538_12M : ℤ := 21544636667533314018141292551160286801690073147105761285027148272682744578462526064428593889849371224926784717385105753859351449913956217635584351505527945937836770801471946352834369152818186519249493843284178816171261424220237811730107766210822615211334930910159729586860284564870300696279952867086314377997057878278522661282316508574244141650145333829446405360369141955030474376442161014309023812286596445062081601266535644276962244152133640280294015281415069099797934895921447658681587627668708082508989742515032956350294180472108808295955488508132365011622183105996368631562240000000000000000000000000000000000000000000000000000000000
def rowVal1538_13P : ℤ := -184623685711536799379389149040679944431443048383896893485859082721013421621376134479361732968683217921834164312709030889380976629491341185142966403893461330454458598580263551425660631053041850357844360016648542094906580397882672892070634332821330788885858696276319519263242778480738283541733899096689590923093190800223464239675333446733560389252291645979289291595838609047356868197776852351938701386934216263573716225714933497680084672139816306944872713369937058073054252763988381761211448876379457892588453715380132320029066613519204481322696517196646344755953376018066940194979840000000000000000000000000000000000000000000000000000000000
def rowVal1538_13M : ℤ := 132407562338156440234477838587192110948990387478458205451175633578193168103823498480290943642206653817967078124402425577584190151740388134895059631712923434524223242859308135618008400941281562794958078918974036127425547179903871259477880075280281889608718642951474055548515229491526813419775000970314746931803199506446082784373604389790611366796855975293217873179082290786554797211627818456474319058219146884638775942669525679819484988567593245073997861587115158028721372743008081918623777402361893888068956687098297881932430711689459043692390806368693761928147312822695387599994880000000000000000000000000000000000000000000000000000000000
def rowVal1538_14P : ℤ := -277677871184416319973851254921656769282734483198617194937999460072545867166231628728084233766726090054619475764035490382281453477127803803533839157571893358667852810745916429966291250834603683757244106186821696588873376323119199493693642271074222966339485998912116643397011992816562381969113385657537000973721830716303370521628707260403042868627009036727321778429253155970697267613691296487675571879042311435932169953282345226665256778843050856949545000470019047730211377617587637551835317040654979414854587873209456285680845097022195030382074925490872225307778947991415028585594880000000000000000000000000000000000000000000000000000000000
def rowVal1538_14M : ℤ := 35802194862719623936414601360712175922899356897080791703586446500774707618635639310431958840923782300074833969936152964598006564485648473839393522321683409672186295137275519669183055226630041678472551323124086897999601966448913942021138277880306761795573217024732283451248609458234853346911218976819433211577098880478659613648111117888914271513929184243670127776129148981365537569562545934168582695123085651744135532500172517852487671809949087255383714126011433414928213624457017146851945502698151010670714793421157914231342379634400830973599959262387902539227985587497196322816000000000000000000000000000000000000000000000000000000000000
def rowVal1538_15P : ℤ := 1134576194369754224606579533771336586218795944408104329239924343284129894778300391492494317101778492266999632112202116902626682896479847944861841264148718299771350366731923357420934272595779550741407941389677248256313521939314001925158787722322082245223144718304896535966810528600891528387203011534504942673962695370907140703665687193024433196436329394309008815991879440502434889475361348427151803053998007903325037998989267230378778609524134201139139850729329885746194867922991847510687274020800850444336193537639561845253662207837941545258284861062656013457178600548195120237772800000000000000000000000000000000000000000000000000000000000
def rowVal1538_15M : ℤ := -458335353796363168596219314468143113529062317636910288839600569881802668008040357205931165524108634158129428812866292750108346054488278942218398583527677410342971696403638172659034881664364122543446403669629102759171807382034365074198350523886897260985596664555982262960683142190328753096275862858707454452834939169895286503384403391132252126815981611868684047381588613329741858359313467917408915950497194379849127850384987670969665963545754448562108291326692876940247651140894784835019647269852339750096369113115819705516752502873254505427326186564745200644641747867359203421061120000000000000000000000000000000000000000000000000000000000
def rowVal1538_16P : ℤ := 19344590302985773823286722552849796860819649445025126013471467867356726344744129093180648604949882033518954836544394858245944133805338336583172650266487859158533843142992598247228843510530458308786042526236148903397161949212283905728778030362695567315749661265487351599115529888448663686459219578977827452704622268264724373083872827639211398621504673830988122924136422633090578352219730706455487788125727341528313407375369081449370984102466270469517352052140767374584968864923422583490444092515993895205156809794572521244325756477479761419539767765157827927872298371161771317657600000000000000000000000000000000000000000000000000000000000
def rowVal1538_16M : ℤ := -34931843326382640636229167144050043748608129457659646604168624327332595981802131404495981261567366836595427584051791427984104134480682159239815111858658938106047241657318525029305799837476203309215058994111232355508073538862254012645058301616478851180815398262829133989623680579133241505040850456467190385413139077188925953892237039518977083733575936947158673203918395605555641463421580052920267823812454036324688710641432121847208707077994523257103906787299996500673432240139745972747627267424227187325804019835248285926696715932052276156114482512949919188737991992802094874624000000000000000000000000000000000000000000000000000000000000
def rowVal1538_17P : ℤ := 203218128700023692834708696149654098537051796371913638373996005151694292213106815669167273252506211701780763832316569875774540613748765106762149970002578849945850555451573139635254087632491339073957304289902370694458757266167399891634174815294385919261946134549553038999977283032011356433588514021152932887908323943192894301876013632059986649492781243479440484393086034803064425103796222534378946792978528929468877640241045334460905173160811811702736017347210306109513358775936777900219504413703288291032190950878101704093311810502293694741329037632855516103023302424947012235427840000000000000000000000000000000000000000000000000000000000
def rowVal1538_17M : ℤ := -67489403801214216346572086876322165800968805876202494695492488508597073692181806551332243827363963769577594984083358049711390629630763738852909194450091587194590196911764138754421281528031798223636443700284802510690903304888968983610883749793794458365358453911341328424198498562091235373489672217727959958228244008362760863789459757067416931825844393003833293551873636295182223773759572269358778231226759222268507619711733974574537263741265605406137926392015829260909621983741432076728669939876669968640283161101560640937504591649395189700464028391655165138541403013374794237214720000000000000000000000000000000000000000000000000000000000
def rowVal1538_18P : ℤ := 64521387926900529795773935719899690503397434413256375615823245009468909991588738912328475868833232467650351719181695127989627279475185008713107762920761354695263625850403809698465076096641146314170747039040954136517728287988548536054040098829052952950043417258199121219320827092997684859396020897627154335840935776690534798397252139837220254275489310702968534419815253147833907907063897740270205126295319073008477729143253556991944453562722275761393197908612386449669865759046313044049752903800694364718776015240210061177189907615107228894271186430059654114661818109790325603041280000000000000000000000000000000000000000000000000000000000
def rowVal1538_18M : ℤ := 175063480585733941727203711938778422609285914693428941794768682605647141295654642662986928103283223335467213399472802584524128273760611774514032686776018236173666988693586002301095374082245365860315272501149608215075889411672725894593497545264649536979962210178294357118258918227074731460215008044548507323622151374995201873489800931017907007419556038307017183410258169273775558208451069489977868002883669441254138578560625939255230707304748776006045187705307300110976180770478683358307536562427163697660997800787308776449012057713225599418986977976950962738986830912217554595348480000000000000000000000000000000000000000000000000000000000
def rowVal1538_19P : ℤ := 272177850991451314027912017538239440067596889610769758559860761810607347844340918052998956988057370654946320291712723568109275693524531194217144267278932881755516737722413859249102824147557844637192825576654698294304898186296327245032269463574858203174131308098392673256001122459829943542907684892090336171183270527639981596951628426797615915934895101172904999096366634151531464059464019969778828719705286792601696893982501327672290794898358755125707753936394666542644914073843649162922949653929467143817785298961973667586037098270400093360715846590081582698993626435669669078630400000000000000000000000000000000000000000000000000000000000
def rowVal1538_19M : ℤ := -308147494239415920007633783487642564280296135777749020861087645063554151618928755551071414228711735897931329904546649006858649242293786349791486708111025076789577877773424036530508168012593409702510700851778815398996669966285667793910276383551038672669770620013112114804910879609460337840506286685145631717940508017890436573365397233015971405369627112430408797465893187148930018981001436289802767747154278628317250064687035852275572992308196604602954829701421454766829571838734563478597961585524184253147035902361610533616776367914453956181621961065427009862024322973558583192453120000000000000000000000000000000000000000000000000000000000
def rowVal1538_20P : ℤ := 488459869177570020112540020452211457753716823812828285747692338538603083911005517342659832459128716718418734337987908316525300039014178636234753069842560494640601872272054250225667757364647174716673608120220274134697497502614671865926611800232065120951180081986694634531671673570394487162368691043313476277527118744464744168744380071070217288174915410396111573898277695583263027277083502526548383666695178224171360204977001739079751970631853590923082622675887415593717953468068541954825197825250377585056366790424851560610786966781172698617566244633068185581751921583564343214080000000000000000000000000000000000000000000000000000000000
def rowVal1538_20M : ℤ := 277154810564891822168307706145101710114903494922666950013034903304154019835716942630208046751433601311842381549472205629146135301459962121068534076094733277538332143049845941341438593070077429789375587491617605512148583373242309322054056838960561268964601748385203671572802767921067755318062067099750029706869152151955761734376671967855160116563551484578578671399688354692467457507396770603419700689118214876143950419380722816137117982615512896607817968887088213759677520886870005719360871261958285786569099871318895765205453688056958912628470015901802380322453822201408222983618560000000000000000000000000000000000000000000000000000000000
def rowVal1538_21P : ℤ := 524533407051632856784268562309370405780597525719500784939317527433766673658013884963151827031359907973878593043773682819029754812252596944919249442370685417888861522141473802896867004002583854825049239997331431729921214521820825079952820413072377792449440409807220684692695723335381041805077006064888263973704480945775795544300074785304200196029190081011130762180203028327512467153423504343756109799428999610333074370834731380934382701047255391589719700381774448194667360103615464667662748670234452292692673463705808531427574359991663434667089089165410939577495532155845204728872960000000000000000000000000000000000000000000000000000000000
def rowVal1538_21M : ℤ := -12999481732663293326002339427621498915904151225477814050195515031429596352301834678264119249260344675693266726491868367039360605728425967893163287874509621996572842984661897213993603631807062949142622926331129148038902978433538371854152626867702237811841662585644036623994972756219148997259931592053309153145357409736876787501910768724257145893026829504554373203823521627444470169261790437499502998325969262270324026308721206599456167691985074850566299444597459640828966092485012137316246188061746711296771513274593299564346522222956958640249479642435671502358213187438848937820160000000000000000000000000000000000000000000000000000000000
def rowVal1538_22P : ℤ := -677814561539804588378654459387391976043869489923644307701450355705809501037341682149642586823648096361674020397317223080685084556121887216715200151158911124681148635898598079943793323185047448844690038004346079547813953080325611560392476472578722203776288751232830712236435654931524447630796364256101949857192472743612296530778673355477342535820246721293625357039971435095218775250190794793406291753405210205683206976656441532771259273556965694218196574898350465830294480898473012393690677850798088698273911358486214239332599013273212946012279044688421592586939680777486514048204800000000000000000000000000000000000000000000000000000000000
def rowVal1538_22M : ℤ := 1046025707419166043449059122645405021198127916693941799834429064324053702236197531191932327156699636081512368935463763633229033743510761221912242464898206674710427363053986827782990205886088840378272338788128839792011993674202080426619455009987437952828202369160844844357926222455886338797475507451429963641566353219327454588349548375653375884812400002745573251431276438711425148006319455814708725108167310557316105103273385228933021049629036614177929045123538343363699240745583799996089118069127824991523717298628356121298953536488396473686154597711334738292642286914750504469790720000000000000000000000000000000000000000000000000000000000
def rowVal1538_23P : ℤ := -921295202583182159415787606052516233645096266603918981095150821322406034256227736466674107119938579134163193338161113093633156624027597984960029293633040833255415013216602618511676762353221497664410537342520933923101028917746218570937289675658064086848208439468244250212399836304207340037716720428106484994295178593285546103875759290907477420517035647709267427493760475086936629338364314020996678127874768978146318747851158318930854433773998493362584881855750119463649490383495741471289191613531213451293627787953173086901968146889483972352271094540165027047288780385714740301660160000000000000000000000000000000000000000000000000000000000
def rowVal1538_23M : ℤ := -238432162776422197009066023333882420615165355187240525970305516697789588337548680145672809735623419666686463536939841564651024349878192281912300241647098708918024858033111080219677359612688324273177386647176560007048416198736817187940600371206284516468387234796656974584759102742112188189854415494012209610545475050614495397781936528977745443948108966481013411393493790292330040185771012868556138681779668415385223695363141804678718831293561373240663274443625009443195279891192863515252434537768146263323937992007033659040117780993694189015427598468437287510655860515300963380101120000000000000000000000000000000000000000000000000000000000
def rowVal1538_24P : ℤ := 184170499659074798746638289797636325318990308522035350915729081090684626805901342547468314747422043166762765393263928031153938834357121649517018835257214824943804167460794396947906315526197461675236038634042890702901217948801371961332071090037805293647906166138077687645856404794286648223175376496557712537456203989614606425578253822815329086262351714748500672364542258832869586756558007071228651104024989266281537743919877702226639024631053740496234137698884743295385405648185617100804356080831794669690988708162693546775742772580190076492293476921177953075940898610561793193410560000000000000000000000000000000000000000000000000000000000
def rowVal1538_24M : ℤ := -39659630213595257228538176192176643232686737845879421678728548322950369023905760074540775375650140862180109886489405431721176117251758530411145263745210120732813868625627193989277806444008821330596397269759539196519794729941071451983843269586054213010676296755134995697285724945002668651629760318295577572263393870077565779399067007882492123319945229360492459683085615689219229381920947416192276887385712303784814953714725188003219190069271256076142815118034320607761550687697160751238163714647712642210821614018642724026933288077288421482795084261848384978357650960223117319864320000000000000000000000000000000000000000000000000000000000
def rowVal1538_25P : ℤ := 135048580637215825834390939470577579709331969391220891538839654037194659481710105643707028805382118157274929704375163814631883677283617564769719451541572830451885811826059025677111482377509069869960593983342523042941588303091057516959640008119252769325162189640415251011428593009915882460435557076557834537778660139023270141035967561377029399441926818552858200904586357823453902840594045028423244351890833281294606412592002804111488151172493459708335169141875432515957574378621288958496270246249135035727830360178956154982552221333489311806016611737227462157967100207392148852572160000000000000000000000000000000000000000000000000000000000
def rowVal1538_25M : ℤ := 117996006709707446093109331469418102902965284199725292267820325783970506062037964767826000416423969051422631984104409376700900175990177984752177522944152246996115324964781557922924758731347163942812189513187001374717663398387305796123926520261725513721248486465379607390775565811066956848006817168348833576393809428100718994457509776997545490448831693453019541147717466063638293466522581439100697744005263327416474201159327879739735152335903985686593162662068515387217548318758664267607906006457853468885760892178737140429414722208876724144695819694962422968060954225417623248568320000000000000000000000000000000000000000000000000000000000
def rowVal1538_26P : ℤ := -13099180089188642748650566478298981090315493367396831365538543326178367509277756603103039995815254675382309060961904291217716234776459756483026044645917419432700159582372802352261888850861634509073786591452320154058594920468049720071783425930335383338014698419247033276641864761430546137277760467927193423084483642479829046301157536455567595137426473353425779901786878845991079358898121905823648427803073450904753012701696071296572502479665067429978462600362636931400637609715739595010650841192216823583368379704567708574114852481572911889976762287902194026084100995547752059371520000000000000000000000000000000000000000000000000000000000
def rowVal1538_26M : ℤ := 537339047286146041312819294605187173812045807882263892680111753872404380779163309370690867429729846920356670708691250594039005308839171484633135725806924727864475323268115074046131477810407111528950426821043515841296701662874032926317718099200062198291064208499490092302636853080979709594986222434933165987658008356006849164363696720344673277993390775922236690013157288116498752244146462585566132422741370269971673881478338236994653452587246595196067300020450178902469031074507958663634281386574640582509343332488428194809856571733574927079773513228078414652259051832389094678200320000000000000000000000000000000000000000000000000000000000
def rowVal1538_27P : ℤ := -2891065059902278284098227223061893639154289669873043930202349384298614121665447846282342233564018078450626966384153286293997706738923896210378461870416212622597378065861364352243816374813215617325904791157583137689299247491668314791166503917695338675809155772908984863503512991584895841667028573706259392725189940489443499122391488303598989752072863270490187050961021821317790535955024246049316902185298552456292778928245228124822405400686598520861784092285610825797850390574889409814242113042581100181473135441787233841833301955541541068760100774593081190135537830505710799531540480000000000000000000000000000000000000000000000000000000000
def rowVal1538_27M : ℤ := -27109408367485397103654252581524635625278458334969293599727740538414972880917920974009791273990324066480794535808104832559314440828468555946956702511998824287895273996076768761706744490883357419895983113187044743111940844925394045459049173443259102985894371042106591986975789306319252610275999214693639353604747135480442440875679645061176245145836497015518609865607838745898714470311989782194697935020954663709304283898027544930597014161383620299814668873783356777439370967354117688707049658845310372457765785257462539302020257077607772908492836988188583329835111430621730425997885440000000000000000000000000000000000000000000000000000000000
def rowVal1538_28P : ℤ := 220473596330017410853711102510354115910730690534928218983171544446722911067726860752553879651382660590299014736748565957184939131983799030814563854395520437820120252632267566911009993575439452170702511131390955065781631668615401678606423820130673683733083094294307493135103547061939138503780729949359511704978184232696560925785766322561006850602105121586535540479818694147004260771998438809320118280045940923474967463804762650923424476003335086195964407093658422969377481726238240299051664258146063702277649454811787474833107800191936115578191065283173434943474985063331741397155840000000000000000000000000000000000000000000000000000000000
def rowVal1538_28M : ℤ := 291222974727046480942516239490046552223117712647287202931454404597708522309475687057565915712384157497921634947111593765600239256090736208972364254778910944694938193576366487302738859016404771501041484524168610471446113795324288177803893943146458042067789501008093433804534453747887322725994321871017923353772472475411688313956337545956314995510035202057951538081752593250724387963830017498570239998380059791238482972941130743471821437972079196458180132844854663138828103749437972594988665757464683754642137112758799584392232146533464869626806677159142261021704172301646733330350080000000000000000000000000000000000000000000000000000000000
def rowVal1538_29P : ℤ := 1536134697336765498193964088842133370919841437511659523906215330261674472018321226159264893606816216307485138166388352464274555649229036337012544356310967775847334814779801699799526431213658995692365458337152287555103750264174183295572879258446601677350913346975910188341264274356332786285674328514931072198117015519804163693462438393367873645059382017130341399920617025660596488365994158401568835076491632726226778092839687194930738148666253399501059449369404680395576760351802478468095213861017472484509750762705295411305781376206670115783412860713614495770573794832057576865136640000000000000000000000000000000000000000000000000000000000
def rowVal1538_29M : ℤ := -57022223794570850974665178928743671960561684303516937917510842518636292357156371022778330349943671278613234140101488511202176796895588368994684361542574762754525818693478318484416446056722275481227960902311067008440102058942418835691722201986772593106843698169953844247339672925723805472219944235181591157196295719859099610025197793200030853474330156339964264005342520946589091428844252407773537969707295192116969167815261351604117891999265757668784387931552696627569846225148289103697009619578637100803615479648527419525089229758288393920228883399268720120987307665281483307745280000000000000000000000000000000000000000000000000000000000
def rowVal1538_30P : ℤ := -3763486933196033491245590864532218992384974674264306362864158194145656060083110988268071377857534659579440353525047200955682250716119142231749334707755737267603153782259175023697103178635456595642313237438730263434815077391321722327050436850128132297516855247396383422999288439987116986230562353487952398921259321420290293526597954942177371909929164239728834228960035920723965640506723903955970574441904650539442094811769993306515373089502616679126449494551337883766669537779538153509305913695650557797597425531360800113803513057189020979502394255953864404547829187564120261861048320000000000000000000000000000000000000000000000000000000000
def rowVal1538_30M : ℤ := 14044778150454784956019021651122240534450614839419455582133532581082590650027782758975108509453803264216306837228168994203742496086750051509576255330731828655008813263523950545349372269471845036503235408610173602214884790361881805830958129930032294030254394511299634790733935977614699183959288692445838578338179214234943419148705532582013323233847280633723357564985532648568459552491357506450646804128247308630959220454698335909595042433645312062559150118830656174606286929364153556334229686988743658887769399563757761227896024986819385503682430916570102064782616846315622749123379200000000000000000000000000000000000000000000000000000000000
def rowVal1538_31P : ℤ := -5987548563732103117393726800649001009486448300056745756214455426672358902606338356811829311894600812123604314419474669481750914573034750270465581050863511782807489633114466247495980598883708756619557243009667405589979589901820694035846745332824283518033924152329368528916620663827315345036443792284352758835238448829196042776785900612027453273442075234948495280045053707466954667414688513838337513291562288222031913043204965629648341587957179721640890794816972691217361454139631655490132058607864536038091421307340310516524136036268074674145086511106724339940109390962894335094292480000000000000000000000000000000000000000000000000000000000
def rowVal1538_31M : ℤ := 11371571860841233559350171569270668680331293374020145366458158142707365727964603048174520426353813300915265436742340919336411080271700886827802462007725630613360733688536543757857019243317039340810500658850319093677571492000919821325442935735546834196214170233271826047405418768437740309252847883278595156021618850265610431823323771985200361467399806274824856980239954776293474078969067814596224291377878811605905776264628719440472567399383651349293285276080923364056934931711198887192160684646133369083365628898545789695046767953523616849741337453809974774281402772359358740965621760000000000000000000000000000000000000000000000000000000000
def rowVal1538_32P : ℤ := 19136248244047681275240385562266096174183903675910173818101348067140376994698919148254458663213265220625644673739668894406030399381335490292361421619578240213923356792479653851813746748929437453493761299893128827492485521401984191750677006464593884795395591750541588211143451384520176750778782655023681793711736361146993726653951566202354463009202955339768597236552795393005586788197609022227081924723525697609311903117147324519524426571293175776508555719313490996512167106893019879953570061777652276779258639346739991180545863778764638043027169574879033720825669936028390543851520000000000000000000000000000000000000000000000000000000000
def rowVal1538_32M : ℤ := 15113263435125806487397553671738434597849123752403400900822529386576739517263841395342050920103280222869512262429045543893947673018494868678259513628976255543356790207693076258033842546842558545680564271029799473558191727384809698698916328968268007865816836982667803775546071411454384089306998404782859809492152044189593425674213744244192938920009697961592999850911494448220784427624744999363530990570123018423381738753237128797621490883451028106018551798699179127250914063544991259422821245293377074268138214144228276293833199791808088446367077696698445932672853413719609347932160000000000000000000000000000000000000000000000000000000000
def rowVal1538_33P : ℤ := -31985650499778720046202753769470790600117367139466824479246781456337174818315372014792924049741734749276690393290644899228028389759553214754493752027031743519264011856472903959122839449089832577247496001828547251261147849270167717501719144828219002106238161606240431941522527234848563418394905961682151166716565355758435273461076221873670572882499239099880776447253256023561490156162874701983915926774301270597183834972449083081520899256609437557933628905591304261503033396658809815770016333573591305552711596459500842959211223062909372205631594594854799419898539626800086285025280000000000000000000000000000000000000000000000000000000000
def rowVal1538_33M : ℤ := -18106508631790057106683866733296245234609814802618775650647452867109650816039230147726068187130701074061432024889502359725540263706781456509193413074459938559486498527918522277642059085743879675620284882511901115143336631601166050195394131589068241627287989012584407099702800143281676579693646695568124796523428275779115824565874464587308750949639775178245589388267499497266057669445418997605040074126826189986824983163963311301596417324092543047056586356588149585403384007602709569686379646603676567959582893222903661083936864081798191748276616738939284080344238008910127793438720000000000000000000000000000000000000000000000000000000000
def rowVal1538_34P : ℤ := -160241650133714303858548052718440533926276083008096780056440547954048790055131697215054144983326857313879205739057703389629249595858154780849009077545451431786928287352669113199448403612518699184366440259817988806425449940217306033828849037568987505768695342531307759506305858647760958348845395911670106878597647900143491669949110253609403460763685721702989227676625016043482929701942107382278283214722362099922405857235377748528833645003105637630897260532023520744517103875460482404412568829223329049836186516972220423096233030374976889924936434198018987710420712957679582933155840000000000000000000000000000000000000000000000000000000000
def rowVal1538_34M : ℤ := 14199560035645587611653922851832692253142801027931922929009948723432236825508056404685715771109595480586000016667591779043674161239051270578048695736339481578666982609208996728745064338557948816660480093211439680223467006344267345042290316227628607389892007636659260805166758096560169911108435558513787249117560618238810362932235425020181152190371035297172931409959513113672219556012833351018894804403706673210472276120881815707715295917041009222129185541679775878533520503683078969604598424270254992961707478067607162630083557414502303036275371411498968918101120091250521339330560000000000000000000000000000000000000000000000000000000000
def rowVal1538_35P : ℤ := 1136844994124885400698789358272891599327910526283658898191805479035083003325400662506549970864919176759882380881721439452085351132802776526875570666185911899447691059528622099805849695411385914174093843204920305074974352167269202328289972326313856680958703944903377685649341402042066019584652116433873477988817491115770645097651402039177811268090096003452083298818768374979792006785016079703737331110940760841094236840662811568175608665105880398761267631464670695711323784894552390486111515869925694385107389399428442160816498904351205385790527364174202880843203870882874630267207680000000000000000000000000000000000000000000000000000000000
def rowVal1538_35M : ℤ := -14228539949834619395134453790693082161695767767025344023175300908119837401072027612419390905934598565084728126288374027335215747424344739651318287069839401414669616891460913631207060524491256966064455791655108047451215741480231401021279979372110112707227858069687060686505687846172545479131384677497351942392135801832570138755436570050741129152102083184379920082551194532055181534220265016092266258586498859223307574435217605934114191610805563668795210540516325882881248950330498775914291943030675067705559542495854265664767863856172064116049472848287266516815928209627192397660160000000000000000000000000000000000000000000000000000000000
def rowVal1538_36P : ℤ := 34653077776549932292570310884734228776867800468893779056353227992559263306603149032746001576646465103449521013451094744120152461743515177631925368972205134113955062392117786685272430270144160645856850629632697062258556769747684676452115061259571825429149423345911748295586453853660560737882906923433539235927169565739783374417558344073577162084055530750107786688841054981809629757220782708266015495104797357014736678085074389106307740668091814573009673871927233477128240300231885724065205061462150520208193435503277094858144838169835008126993570098579909995653210589457291243683840000000000000000000000000000000000000000000000000000000000
def rowVal1538_36M : ℤ := -128245818074655592898684104398010437620750688646131859948439584194582710254787506464577864204029570941544386035798849953340312363847011158514864220660114945152757240784383153146399608137687567880735912708137146315464935678213973180930740679949009918371870631820954887961312809083432521351455572993433091727031102812122932951771647313886464788751548503462054972038127781060880365953431769020189900909081321820193296206052282998349981107043711243621528878630567235538488813347975500949838554374903435610340197947722012596596962546763443648984001164896175966128903600190442516586168320000000000000000000000000000000000000000000000000000000000
def rowVal1538_37P : ℤ := 107326695699819510590837987361695435652023091913592337601811859850487834830223745692042379213841703915198131124286317916660780837707968079353434235254042219385351532548689747024106434403131942805618673024871141922458403595854972545066935467994607487692051341614999863564506091802291063317613058436948825408859648797606643307711215621935851723340149335858135035928439973404682085216948795378593745650663388187324246736353033295965554723275416119506262464709849356691669359010853308090557921419604744883217434456338309803653257195045112685665983500140908601278851284598474979787407360000000000000000000000000000000000000000000000000000000000
def rowVal1538_37M : ℤ := 87920547251039685401783834271778040797454356258393750309571980353295335706255814453610926554287457638285866205460574177608856936067055830758788850787388195948954453992897755850289766022584061911455526323775113476368040993193907020723078711302160753264153336043345823406696763310160044257374785821813176408427787151234271877096334278641375644737318995504583781897583770688505119315365953810960796152128359238014237236415128912173285766770958822598123623903846049072320183128700193198394743159409951962101260856089626629019944160514071070982393700961023507037044854509712561804410880000000000000000000000000000000000000000000000000000000000
def rowVal1538_38P : ℤ := 176916728979184548500125512326884936214603427513975368600044368030311516843673581129914840085182167412604831016784458477932562594950718748538694726749468065860806407388935669746501078651273768761596686249915690040440462341644090387120899945510112945518425257744690393991669565187036309055268101202526490892943396553440006828575415181471084322946510981369522186028607754226239067577300259468665190153965799560518646909405834136596028579590041583253207908755531544211227368976039450911327242849019704271234982972194693286218944598958296998786969404349524921341326666815084607989350400000000000000000000000000000000000000000000000000000000000
def rowVal1538_38M : ℤ := 3117859570389554551676856474853943662461941663434344468711709691419815097346802996832722345838668670010670780822284758256050771269483378643683501926046651210198287764451941118353191009046205971198902222335256602299197990214791402919827397707745168949793093919626343578656620646717179040703393370088215808770459695600878452543329144547270748705505472987875900297163129478831081274487905985876035246110543110253827512841110854250906260967973276394295911215402838211396903355326291370085528957698488774101136989444935529738021870996775245796351713672959633815897785027527112023521361920000000000000000000000000000000000000000000000000000000000
def rowVal1538_39P : ℤ := 2804229823245426307672519227358529096480897227522446489378548619682243218213978528774790265716162564286599835162597332878957163613792052438396951863324711627055439660467749142457571657293634256955965343043727798265723035690990337582524173898179160481461946271975621190708850593741847181735508790069916539336508085461852624055585728008758695603834532890424487937606738350643305102746873992925189026159479081031268489806944514878600224237359717810678086145678257005736280989132776220494856189158001822727431896540067737097142045831380344168918894057775630111419677611942152045361889280000000000000000000000000000000000000000000000000000000000
def rowVal1538_39M : ℤ := 4744085849385849867324937612465498168898883688235021933870976833487131573185223912434853335433970481087510516252084771905646653113445969087639495171318340428399612379824188699582444193634225517099414654147069725045788946636596050145984744257601271466826894194754635872551448979863170457245545547323223317511563761864229029342953436265519586495538784210127544454123401489728630180694575490291794525255307886053930393258107010099619338893979987416564225125844990378882257232773315769382479714499672131173005845564313551274498341708331015243672737563237268099573772993834978837927034880000000000000000000000000000000000000000000000000000000000
def rowVal1538_40P : ℤ := -51770009146898849625740613632718286973264219870608642437521083314469268444898131788855937867029823290375685287845790163711662372432949950517831234247266807047071311965147965111075052622665115204166006409660051167086175411381002994441910190690630301636137548883849753611974742248673077468478523487097088875543528329422380307142009786998877674747602069277107065466888694072249965003902889292511384308488222703405981417330903907568533632452873684754097437968121722371225688947013072173332944237245989866187895981123602774207008294588141484305314313818741394360811279230404747161763840000000000000000000000000000000000000000000000000000000000
def rowVal1538_40M : ℤ := -274749026648287989614738297702201924401230505244017173545150107595556516511252327297241715484217692004167717520555627413138315776273443845962854000912338480327081214041547602990085926189709155755509021856768175635457797284146232893204799325538804566848923295385946797048177192912621035488481723447839818665238447992999411741514114135676090546646616097477823878602222455287675896217197116091880321375605702587986427931280151126418238190195537052057493408361693426010716048081469653745627229157642772712142097073651859778865601522550568411024245626565932749585212962608258963262668800000000000000000000000000000000000000000000000000000000000
def rowVal1538_41P : ℤ := 191985303534510740683000870028167317541999061012130878364309396179864485824884568390417196069675041654812857002100683848169436736963392822508464380660467579078346178767463292326777555962856107554491562418921546220964103282346180926199675123931040657898508085721945505162948008268393692425114591754621685016329630517461296670765398901181968357950732310297969983858183679229858392575450733022442496687684712223442219102744763271245348477813717059953426146246417412228567232919341677521565617063304312104810247476397379055572136878505319411391169320300391835505214288176361736041922560000000000000000000000000000000000000000000000000000000000
def rowVal1538_41M : ℤ := -242193586096564097990238457491776374240598314360101635477320759956451542435010466072780358673161510193119207849728199394010408408037939291693501809225904877881687470960970212134079178057086953921460351259410111927684846407913391998093439214494487455446155642912079954182085846955823945484912289910008711853480769115654911560581824548826215075805584365310263399327108559592640262440040729633745857350897598788430309419354655648955279450345472105809576316187950242594856850683502410497768637980433879790533020671081631510262805870876816187577245171976806910344007086517550663681966080000000000000000000000000000000000000000000000000000000000
def rowVal1538_42P : ℤ := 348788160533921155679525740008088014755660847671420887727419625486352085615158877549325324611742528161790723855288312023817106627239780414432452127684199102345693020090797498642730314161492800696426504642896636304285540495419652913776043180149440675343028748925078793418955441304865778456834402022186215678330443583635679148167316818242973679001856268604431096722478794058026117549277451536181866541465513201852510116296580991300471477605726416862579539977391942679543913689271911415197007034646152285640859703617563193878377006420392983648147296810707923892266067924370668262522880000000000000000000000000000000000000000000000000000000000
def rowVal1538_42M : ℤ := -716845625953157958245089784457477018393089568553604304144010575771232148594892991881892255271281413161925604194013824991475864805286751635785041227914963064121938661738014596651693343679624242677414583980608182352542448238927805701702220664154889114294402502984131743619527807559260220910202597092311840963017100390290901872083272258599952427873804821907106671604132829705307725563989132389233246605528950119617321807677357550395700773747688865310023792357793178308388748327513111979258483408034014453313686800238517019506962481860643006087160651548957704014924779373210375920025600000000000000000000000000000000000000000000000000000000000
def rowVal1538_43P : ℤ := 1965973384167361092940833436735776057747807248271568144177605218320023685934241863720970562097031471931957621452682151845408338047942692844450338120688843986055419205296665974078891330258521181014543320628195181207422902469434208569111753365179595608961415342184828086858577338549709976259230440089391551499358784300214578739200926874880256289242238531606942472052598946351386109800349712615984071345810063233534954574552112507435370662631259240877337275613106702074356025637540397198573699991483250644909772368956124232264518244912587338389553465166187677344499811743285945638584320000000000000000000000000000000000000000000000000000000000
def rowVal1538_43M : ℤ := -1116834340512316647071998648359682176975032542942936714986511934870427444337915776621657835324298720068710681094446548183504570988209558433211901367163972794998560676476632303705735346182463139701091454180120570736856204194973068004310276386289833482135610773053033024451874489354791662997242150765542181520576169107064304226659520829562235408718550169621056544762923271534673053710685024408631643155767466638403876037275792532829878255768382305036788463562362101796201337256376918841054082803157124432627259247007796222412059862666034734690562518167100440032693475384837019208253440000000000000000000000000000000000000000000000000000000000
def rowVal1538_44P : ℤ := -1594409748240205988709206335947917543631096392872898250402077178245151743600350201847471918069434398822299265051421723487831922658123924146056239332706973363448102124584300432983842987962505917154509112223248018244327645767640111807074278787090490884659859026851244677107721133308297830222774051671610322086773084094016987582957535070327010652523752637669082283634112166565335388285463307496332436915061488557919310901152501866322587430730457159871973650715970676354502653529315766587501591730539113629239971338229101832321215241855176101429283244677938962173653190797654981617909760000000000000000000000000000000000000000000000000000000000
def rowVal1538_44M : ℤ := -1261300444893632589298689648286482667357186128413036763442453977306252721408945929158247082689109132792910855652837109054645378773895426234109945909165005940023293326452175458811988759954337140456520082641565656229344495611185975934229018185050518182205451764034777435911682223501254051923361695910264552949298149500486756301886147155892307006727177433344825969753086566203057852023137131396331424260966978659729213330933100111984940597696468412914969183984237448351135988384709849860628401605349792372811419063298059571215888738461404986585664562159897681715185615100212328362147840000000000000000000000000000000000000000000000000000000000
def rowVal1538_45P : ℤ := -372929412182968103281766319746131941499639383312701561216750235608552263890626230168866622318632995312209101604069441213487580015933136114846756586560990060153796363746670345163661311661392126132618655438283637554917025674060296022741010036800911245250776304186067556211568361126886844294016225582909787947721593220670837110231203140120269586474184492979883666414714601672994193531871028260487155664011388154792151197205544526908950547191656771889764504374715369101294752190184412208751932095682982308460503027018205147807659246565241882062799212524914599468307546360936739341598720000000000000000000000000000000000000000000000000000000000
def rowVal1538_45M : ℤ := 790477831347740266630010692046680071945469164304853833149753687212213720093155137325423279869290266425590747857961676859399158967642301816068256859115460935572844805179916667608691974430579794936944579327701250401728708837196599185415557831164886028082752936169081725117302293910275987087812685278768625375761807957686623507724401790958004659110795304562624980995185528194343225416655279603378553943150543546395186541828619275551329722700106131065122777301018460318616911048905843726073009060788206001064647120472442615855950334297441501817608321834757976833152774149729943384227840000000000000000000000000000000000000000000000000000000000
def rowVal1538_46P : ℤ := 513539166102988477982711734889028790474245487630795594583278662197730518410127329103674404286490492601448282896714126499027223978969154287870941934156838193532206538778934345291113225081841808010192630348555581986779766662855219666108703221222689845371929291525923427068808220045028058413152727168793124612937263380083969310651491654487629126151430566666047509375120955433748272084120566611726622265298599136343874020392550631405183248756118039406575781530143442313994944491525027980064156679865746759524174877963705777935857306714855798380502961193738514993298702992178505339371520000000000000000000000000000000000000000000000000000000000
def rowVal1538_46M : ℤ := -3727814658454235919261176645208452934651475126774937272885344539756906183013595221650011629600396427698591617776104982279056508603872040642250437786668492329588855252278875696734360567171004129218669773730976072270566774823295219278695922128417873286536273858419527549958229978792859472594696467156683891590252581130104372176932278325798902189255268848362659966462875838386070397752249192878816070728972649819435215258971894373995598597461152803218964085406128176033918322531635250166076276042481093330563785322298629170442083543679403838997012422828859607248564438720925955826647040000000000000000000000000000000000000000000000000000000000
def rowVal1538_47P : ℤ := 10523081154615087085519364341602662735029130050169876368929573919521665992690935398374180156196338702402241788261722532783136005500941364592506457012669712968294862541659799955240598173299989847568934491686626127507255976790975303565009436246640452166889614311092996862554026426678217479686010389249730430851533881351510522252120411689571649783571756388095736325779526248100149093887665270257489489649070226827073863618432748251756096492080641308572444299155152169978139898080186028699697575797117603834410709832492130862438222736422583097956486183734588696333034024548625552716595200000000000000000000000000000000000000000000000000000000000
def rowVal1538_47M : ℤ := 5009584078113956900420940284402697735766613005032521106783182758912649413979803295270837266225828067343776580079376248322894629323722874962568884100333595952946225692913130145650442359457127955206628471047132805851076054453333745999486958656644304410571977948761570163307977989329306786877089272978791949437009772069713945246808682316674391812605753815040156382276300705976253040901997869060310677840697420709918093540208967363479320968959033876155811580031169268948860552752032407353112843952349614175688779817225648595730764488716236225152104013448288850710953777563017025138196480000000000000000000000000000000000000000000000000000000000
def rowVal1538_48P : ℤ := 90432824273849962981967344956850716230562793672773977406876017448980964173848595984180380437068895950991389944316565306750354664831338051001025325630321850788005690209401592399167567245191178257483702816621335348972800242696622076652751201013087006289950138742618985300540728548100345845188581111438900657190848494655550258777600227835562409095680958594329951643857315012029991460412045323122150286682234219481587260884206856390111629815867747166884754148211464721080852004206451966772881554586664856356097815631135765382971465476913478708158969981813121674718062587161527074160640000000000000000000000000000000000000000000000000000000000
def rowVal1538_48M : ℤ := 17101526341021235124986363914346605900287070623747145342593857696398171882183122268567439889135369706127490039233331614477308692234855822291794173907205063697605561699304374227324160887441547811796674740115582773886116665855722447292687998125907470216932932673155471415339351770134470346908263787879034286209168127391634987487902965081981586505780068333030383039418151017598058416311248883673270737148109015463805928973430671758841857010647000236513849332939484077890262023392554575189498493820775237494538942718744820704519951174571000633227699474988581823240168332643685137121280000000000000000000000000000000000000000000000000000000000
def rowVal1538_49P : ℤ := 94021884014654686116279579680500275652897989816156102016456100630048787443565603106610976626932072723030133902931157063955979502470862336885239423494262297053695293751108853504914349732937120163915759013479618787919228739042605307688515177452432897366220250413806333311203410958928352143534271968886286243111163390591858167454222449020076506910151553355322586887206142506139152253095659204994665563858621781844053001874455519165913388357404450336016794763252863503784934246354455667530862839921183580065909519372418858021214252474771300611419123989834559594331734486809574417367040000000000000000000000000000000000000000000000000000000000
def rowVal1538_49M : ℤ := 162456716790965518037172540238487416676576690923938904310405916654566177616010088003928398600598109173645643084907662833679370237662684061545038075830650627070032596971865309964539199778053398278986952776801445653912668626993426701392970725224377960237911854580258843746277159743162464220786465531283720390865235154020042289583000520527219180069829937139588548512709360029893789886395969604836313080629063690970902620158417564883057542443594625912046951558488838276993744418227382034358026857479572641147013176464297980688048351506564897054154918114744468867678907742776952514150400000000000000000000000000000000000000000000000000000000000
def rowVal1538_50P : ℤ := -123245277421999002141502592475524201320465411107131507861181092836265195718958436684501145598842673222354214844594666548160666577212527594338819073608615536631073239358158772485438196366006748215788224541242825058449220555883514458379865152909978279708612431644517512423998669152501899012197335877438097223239362122956614888724053760138133934548326444198790920276676037441302592749571729436690649384491207486757932131393899554685453836752406535045527378821659044064935483844179253430335688605749060517837918176051067226451990734004703504969830270179775718274510920035772602955857920000000000000000000000000000000000000000000000000000000000
def rowVal1538_50M : ℤ := 154833114361604412925751823640174654318563323540599866354992549586586763964160978449318483884994453476531464336459593776472377324082164398254905855484985532529814093938847048753302698986757391270279117032414138368615006160176199057840937509791294137981425546147557612238118372329714097946105518626124763393957348476552396976944285042114699417842186673212083056132393976881519185610813544040843028638403673809196408702909731665773863310953331906236551198843873770178080056742458692207643863257463924913321752818168930329903214338562050583233099706360858717033680780344172448013352960000000000000000000000000000000000000000000000000000000000
def rowVal1538_51P : ℤ := -407006832730748167686520003689650735124651219423467077938284174888933264977892890182639269365144611453032397996459183177398962868687851985519326521078440875420045942143550072936957292805417617943716516762574640330770139203004363265038209238692608646542344445164638042478436118403343755076339763175266588210562208597404675679282645645315881256754320305748663426961468954560283702656015572140821137488610759843824792208878306201194065154689869010338696950823295566286422045818618527963737712285379705254511086085689405845535336723969308667169241173361990468049873577611982872416092160000000000000000000000000000000000000000000000000000000000
def rowVal1538_51M : ℤ := 104809975506313657807190231015643682405260731566292286829189268059125494187537740598505523335293317592694581773488925719827013820800446662825752937665975513762512159141848504960298192497254526477327458225286761651208503481573874906410353575014310511705274325725411548563144383122926017958645039542204013267962064560701343006130254957489158576467787021568899614568556678951335261363650875762467864214168108117722214157353749163363206546809980308367872161867594093002640051263699737330783590085249833322620833514676019726515175039248450131985992423467595772905872723618605880825610240000000000000000000000000000000000000000000000000000000000
def rowVal1538_52P : ℤ := 128312142962403043535841427894481223788833898891871289064713703894098340788022110950126335111419517701819381949798125380685093853071803871049537326975332674414551469716104572217245073454911916037931630479763784119653679003712050530676058393556196258236634880119683283672025655149683611223890359715976013642102301415269874517156848781484945861052413451197820016495068336624186154506162698373993795234836649770279207826711510242872526958189625541165678798294646172713192009769947686787078431690189217285007495533679670813111880655117913053239992298267170044944060754450689982621286400000000000000000000000000000000000000000000000000000000000
def rowVal1538_52M : ℤ := 1096475809121092818165459198647170198001744551277353535305276608871998587133752982769837367724350563169736041016238638805968308597696191681756188246011942361174355170423514958655862059147586169147617454273127195143823827909118454837891515943894812494458759653120189691572845769594486357621577865193336548781564094862440002620350387824717750853466315394322342239255498316196156278675711696189218602038169843692484440812040483914165521462343991335441655132121804849082081461615683045336292247226879511515965980607522571095868489412695195934524016671566674512088917375630380559887237120000000000000000000000000000000000000000000000000000000000
def rowVal1538_53P : ℤ := 7416374774718558051092492800417674683331626263630994288565408480470934619095301521001651876041226917320410322585847316416986030293728734398219821391998575313164820478312778298100513459524400711955071161784686699526637311443082145307864305516635749642796192836494602405976726882570797298038745046853946713779287401218817966653184089439815123189165810222160486709877006349034360901139277746990377415664809053831745825383012214011060057687794784905715068976109911661047505393661863378291239950586513230861979546364381958185199375521386314739787370177664054274039836575467128076307005440000000000000000000000000000000000000000000000000000000000
def rowVal1538_53M : ℤ := -5344452770277702017562476764865653682567600390051478945788792230161401030533328840458563981652576241667431165107928618648668818145641871223358704596388999116479525675223072080477545384938922394640522827912141317573127097407931467303345633324852183276300853309181666733938629166384331006835029931526345216618954780904507889597034799774838595599248546726768993747784747530447459674877970515979609867994329142807304613516321137415386121330332023878591506347595844868105640704320688982839558196855234872380525697806493256863935175003749632072122029078044138626687680273538528504268718080000000000000000000000000000000000000000000000000000000000
def rowVal1538_54P : ℤ := -1784939045349634697708722526090290865169808348460530465395454052184662136645663431959730986201276885985115923295943459218487116151427945770663409826371008332274933065065597800253575543309791236606487432624455679577336702458557798386794592014665779221095981882051450684191872211410370787964303153254966737103783905223252276911996585411247010195516095028234496863738371839864509887972162821714351270703220216673006686853571377997456904121974802690452041224739213869302680267799888105591983511769292479541613068340088338316882077535223289511587484705083367743684240003971896351402229760000000000000000000000000000000000000000000000000000000000
def rowVal1538_54M : ℤ := -296236297783617539567810769405920616306856800880707843044936371083336918245597111759681698447204482157406866546620845808482582492746874175001129508312831481980069873769257360191378172200027028226742634543771924745598745995420715570319521198068328138827644520201299957770093984714481741147186722311832177717283329802670465224478770615839589843935525645964898457945407972700625519844411272517726840180875036622669568179962333709894274946806691993686878209049922219680180059560244908224922465623911705670035319888601796931309705651661715126299685736515932253317111249846773031758725120000000000000000000000000000000000000000000000000000000000
def rowVal1538_55P : ℤ := -373917499468351455773684979351082075691907047340910484176434151982488221138822803077592602700840100487297624676045592081087055473415393900493193893071578692748448051755012401107448220353895975436363149593690816435172350712937571898338334141680179555319053164723064054653559313566582936946409102129436397333680949361726202648385843933024868154153262057505469288740086932116469281350157386023410463544222053469544033177190387475338722438123591698171451659551667942050330126894366636648762177644557642495374596952591664787141873395790746084216768520456116256674487176976606102867148800000000000000000000000000000000000000000000000000000000000
def rowVal1538_55M : ℤ := -11285931018863318182156755899803011561694736805362225782932900038619405727416498684055129617108120523941636594758987897646936260525148588323945084964202949524717765123986722199673987614220280691886819100384411016736259941619516067421051247911050110781072532928722477161212926688304548835677314106050972943132884089648571087094201831494587810177931779247231632123899878320647632906439888143014620240700540115344309105681187499380413547072888425946409162391736943049156015582503685306244329796390807383796482156089005232977983419601197211624907414405735399176787308524552052351487180800000000000000000000000000000000000000000000000000000000000
def rowVal1538_56P : ℤ := 1086797171579050056534209817323043974237532142947911133504560877358665522762951219285453692664413676348918168106463727326020962456506163190453223103786348425138378514025653818323765286186588162855383424145081306062101238430825796954826528632305315504795754451595764408306341285355196476661479857955792830820392692195080588726628799020836949372280277113858538914981161090979018043600843805826457708172773573520193960000734739760945190051194071366467791546730856052130879119906221448787393488106001545921620415232933663173341763702030612668047915755400052596011608920837143442992660480000000000000000000000000000000000000000000000000000000000
def rowVal1538_56M : ℤ := -1428964259072148256523619300153083586063229100551751121674835809434055109801198448500464789964797319344453059488387124102306648183633974478882033054651298987688096376967775949442171378308361137798271141025915621874492890317090346575940667562083879320728758302830884109386883441446004240025572822949837534157287733271852948027333211882597900684100411112990876751235221878043712908038581533209415403483861948951283465854593335337243771179081180955546271114751410227003720594287064228778547522774324656183919738589428850304876068816332464873968611916261420069428231019311020125412392960000000000000000000000000000000000000000000000000000000000
def rowVal1538_57P : ℤ := 1456436344999586102895132142338881389907392868422846708269146512565570736463831491854842104827478080465081610753681172789269491991500607015035434459278905037566306994525492760994530060432140569340182935057769022666208894494732098708037588869147150939914487262558844757078825806274077090527013893693678068166419088759922000864944554311004714764602886496828126277641534434043396616522495131086979102376523138932946115283291833749248647685617395129999976522138821214022927935353374223995419376123711274824003071495093430538185531100581986684310162389478870884224283312256293958781501440000000000000000000000000000000000000000000000000000000000
def rowVal1538_57M : ℤ := 391792152658059516668644288623369735695138663094992553338837652493954149846838620402227705134570335088906759090966051162154954617310747954621007291213037852222126419830879558909715287134828972624867302715463528913044656214021218696851736471999787772253862912697208065258346652798185137478084986549502937951191642703265287788236512929870242339785457867921770057052106902624479774531485360060800372608625553856392605274007980040866397144345449236959976142254287014562982484032299997044211293236578240382088266945843781451773960558732132624894742497521861046473904151699106922338713600000000000000000000000000000000000000000000000000000000000
def rowVal1538_58P : ℤ := 3593304295950321576997648108772385292490673001046702935864486783939961780452053310841263658737240848541447872868348930902644887592351943052158908556969723324542368313827095282546375067363243079806938353354403135690804769769778710218464236235798060559215945862830975310014379104095528194396695680154257991655524235299417274718086363108559137362550527645486330816556061965259615403249080529816296375651718666343125268200594139001617792101432118005477579198047758220470279313160658463023128006268864262072431628107568936652414232477491222702611197131650833714876408008339247405266370560000000000000000000000000000000000000000000000000000000000
def rowVal1538_58M : ℤ := 8271371535972547227971303388495192562688860752747605191081989744463277609726953753910404373768328955543720782122116351260574376490301406970810386604637082329600934261964544109500399001189175425236378902134614226999309768442829638687892682426084679851863683612416937683012916110244209757521562275854257654448549869652328861731380030028454116574702083380890363908268884304147264226154621440028263773903077798229537740772594126616680863042303498865936929515203645101743412673337350862639884006896275637437996482099376704355437504593608505357849276752905729779411114941391730991421194240000000000000000000000000000000000000000000000000000000000
def rowVal1538_59P : ℤ := -6674270384059236838536776717586625376708389266508572317874518057209811960769976539339611613888475190208325467697482877957856371698468252475444604941914323791899884523294608196082193017041917226008958245637487462182968405780506774944001502949495011261933961012052014452691380062624670978753409643517512185294846189293235507280708207429978133245884878506893247142519315349097045525081011379524280315387478626577493789443485951515990180916170275891791910453735328132646849131855026984508832662141344764610712539535676513104417922488103368581337970339329558628083393569845238398483169280000000000000000000000000000000000000000000000000000000000
def rowVal1538_59M : ℤ := -7015647927236415229002811644769731147701631725960981311693778032190838730242325167895085491957816693555525449469138042946288052832733907031285398693868118908225715897104759989925037036148918477263551709718982857789783079234246766786715289999052151615755049194584819184875634765529483411606091256906598398920791225540822626473508896021728375263988609576792693271805630368926546135950619132003978950094520029740395043724771219957186212801212412888872622996739595642298815524751494942975465570519879600483736673451001034779542896077469416625809613607684522207821797774928281015733452800000000000000000000000000000000000000000000000000000000000
def rowVal1538_60P : ℤ := 5911981273219087892882319269277320738703880187450401290110463459010565852123606701227234960625932928331524742688561177317701691899364622720144734656453266724512298529476742729309225543164851200702663833017593358793623709818538898322599045603426294046465528934483432165645704421206881345895472665171636199637010821365786510918167008692752323500416127338747691066833774601748303186994832105963623880907908484984200147816371254978919589246642099052288792367054522222527374567876645696982968947511839898155043451780548637865333483587371513203437815114285913151914214552025147690859888640000000000000000000000000000000000000000000000000000000000
def rowVal1538_60M : ℤ := -11688018780818382306537013205903187880966697173970721491499171626876230804809731978602517332245236573116045893775219098282619267648922991780084014701313786024006583291204036304808021470107274729210859336211807981398835378809522466847940395672164050206806240477888266010160011222666841916804590609251781963714657804323030395521479124404139073603484947672056261373254783990918983453374809274954327028028550082001127571581213273671967695364304115058844164897086987230822235062539879642053447065322660459611442722811390701891361475385199293395848177691713677340294060146940521533795205120000000000000000000000000000000000000000000000000000000000
def rowVal1538_61P : ℤ := 10464117127055616534447196864513704029773359247533319596463917678527251768161458899946434262912595594545101236919772488664547003458726861641115504077505814843172838999086391726320080851830027216201780937654711842189261900291966873508179410292839174593402552606622225808432894106175099180468619102535616950361297027399916142693320092548555901383530702410788987979877481497888962526145880151065574559796449696166604226701341457647060474464471295656216496077880217835033872391452516995202048055663251792942915479234124259360215374281600593349211711887554613062256204525569349127745044480000000000000000000000000000000000000000000000000000000000
def rowVal1538_61M : ℤ := 11364807423357331937052228004620542425644671298295734603988284262269362825660763929648998238101088807407817850758369860563474165261235849960972150317001855244765541832934166522320785869875329994642219941803497492492342311998317316126769999061734319489882097843300273591378551596568511355008211538315688416221024250736050215063781732062281713796714477552018544583885834058764322124793931787334167475730389138927157772082815315967774112135586159254912382511591480060637859448053128538959533877541010676034010198188896684773620763518883491129623054096024879476618026681316481053176627200000000000000000000000000000000000000000000000000000000000
def rowVal1538_62P : ℤ := -6928387310857464128487103568560162094873797032017246014260238778783501125916286045704422370683569053905717123775946140092236271711540950970197863888888295163756970483916433276129291612883837911727729968526104854061101642071149970379603483414745685109921267543515113324444407372144669442792994809341301911615905850439334481976442631122807665959879740095980597775002069121784632637119862979897684151983938570007344967249118898608647573011658239127041438050542039796842108772828183280768897292542096714305354739841507735644068004899301091984215507474524173069570404923046656229265899520000000000000000000000000000000000000000000000000000000000
def rowVal1538_62M : ℤ := -9414465531468071953447091023663914836120965877525079005459062411111568244789257734288187794700400131766065599717197533421814420602375557192843171592067892565568307994070180079683272730821135250942070583999077469069946824666923179898406893687249323747282923581859302211036419618279471267488833703103888469255212237859775454302675019210251277709305289362467059572188439120425717638161757727844352067212312840236847043953301115424413207460568799945299051367048770737489440453240419322214662403773699008131928093479951167274789622758404946670422716298557469770839465353859473220325867520000000000000000000000000000000000000000000000000000000000
def rowVal1538_63P : ℤ := 3225325034033719816983564007328309801150523745972773630835144238915401244271177421512396909045965439974927658096133619483130112511990885363574716906385287823802566575707408571018256586212742559622990228347959795248184434826334851956936451276584135258813807484221715166096427829009213200424140845884541124382970535056242859429710037954844689243391790164069012694378126088639294319433655069979947370824980330996473445728678039449323045567155226621300315904763637793950807211786058141040850708521814156188589397002659305641935772378486789991851446811211407963420954666880263426974679040000000000000000000000000000000000000000000000000000000000
def rowVal1538_63M : ℤ := -16715283314934572306420344775421410232091344805904038903390594979706994328487513580432793128792617186085015926200987560051183973088294023535202145839256946733253064233785507409661024174429631738422228296559307685496809986619515169354010999395076603717550863593157858803109431092494288116555958786529873166068187184666488564823984695462326354326990373654752037592922158016868877545356379715263385666187588898963271110804992737871087333857995537680692948097943338786427467340495912758125897143695947242305094960605678884618994248771020827830173965233927361585926917534584709450070753280000000000000000000000000000000000000000000000000000000000

def table1538 : List Entry1538 :=
  [(∅, rowVal1538_00P, rowVal1538_00M),
   ({3}, rowVal1538_01P, rowVal1538_01M),
   ({5}, rowVal1538_02P, rowVal1538_02M),
   ({3,5}, rowVal1538_03P, rowVal1538_03M),
   ({7}, rowVal1538_04P, rowVal1538_04M),
   ({3,7}, rowVal1538_05P, rowVal1538_05M),
   ({5,7}, rowVal1538_06P, rowVal1538_06M),
   ({3,5,7}, rowVal1538_07P, rowVal1538_07M),
   ({11}, rowVal1538_08P, rowVal1538_08M),
   ({3,11}, rowVal1538_09P, rowVal1538_09M),
   ({5,11}, rowVal1538_10P, rowVal1538_10M),
   ({3,5,11}, rowVal1538_11P, rowVal1538_11M),
   ({7,11}, rowVal1538_12P, rowVal1538_12M),
   ({3,7,11}, rowVal1538_13P, rowVal1538_13M),
   ({5,7,11}, rowVal1538_14P, rowVal1538_14M),
   ({3,5,7,11}, rowVal1538_15P, rowVal1538_15M),
   ({13}, rowVal1538_16P, rowVal1538_16M),
   ({3,13}, rowVal1538_17P, rowVal1538_17M),
   ({5,13}, rowVal1538_18P, rowVal1538_18M),
   ({3,5,13}, rowVal1538_19P, rowVal1538_19M),
   ({7,13}, rowVal1538_20P, rowVal1538_20M),
   ({3,7,13}, rowVal1538_21P, rowVal1538_21M),
   ({5,7,13}, rowVal1538_22P, rowVal1538_22M),
   ({3,5,7,13}, rowVal1538_23P, rowVal1538_23M),
   ({11,13}, rowVal1538_24P, rowVal1538_24M),
   ({3,11,13}, rowVal1538_25P, rowVal1538_25M),
   ({5,11,13}, rowVal1538_26P, rowVal1538_26M),
   ({3,5,11,13}, rowVal1538_27P, rowVal1538_27M),
   ({7,11,13}, rowVal1538_28P, rowVal1538_28M),
   ({3,7,11,13}, rowVal1538_29P, rowVal1538_29M),
   ({5,7,11,13}, rowVal1538_30P, rowVal1538_30M),
   ({3,5,7,11,13}, rowVal1538_31P, rowVal1538_31M),
   ({17}, rowVal1538_32P, rowVal1538_32M),
   ({3,17}, rowVal1538_33P, rowVal1538_33M),
   ({5,17}, rowVal1538_34P, rowVal1538_34M),
   ({3,5,17}, rowVal1538_35P, rowVal1538_35M),
   ({7,17}, rowVal1538_36P, rowVal1538_36M),
   ({3,7,17}, rowVal1538_37P, rowVal1538_37M),
   ({5,7,17}, rowVal1538_38P, rowVal1538_38M),
   ({3,5,7,17}, rowVal1538_39P, rowVal1538_39M),
   ({11,17}, rowVal1538_40P, rowVal1538_40M),
   ({3,11,17}, rowVal1538_41P, rowVal1538_41M),
   ({5,11,17}, rowVal1538_42P, rowVal1538_42M),
   ({3,5,11,17}, rowVal1538_43P, rowVal1538_43M),
   ({7,11,17}, rowVal1538_44P, rowVal1538_44M),
   ({3,7,11,17}, rowVal1538_45P, rowVal1538_45M),
   ({5,7,11,17}, rowVal1538_46P, rowVal1538_46M),
   ({3,5,7,11,17}, rowVal1538_47P, rowVal1538_47M),
   ({13,17}, rowVal1538_48P, rowVal1538_48M),
   ({3,13,17}, rowVal1538_49P, rowVal1538_49M),
   ({5,13,17}, rowVal1538_50P, rowVal1538_50M),
   ({3,5,13,17}, rowVal1538_51P, rowVal1538_51M),
   ({7,13,17}, rowVal1538_52P, rowVal1538_52M),
   ({3,7,13,17}, rowVal1538_53P, rowVal1538_53M),
   ({5,7,13,17}, rowVal1538_54P, rowVal1538_54M),
   ({3,5,7,13,17}, rowVal1538_55P, rowVal1538_55M),
   ({11,13,17}, rowVal1538_56P, rowVal1538_56M),
   ({3,11,13,17}, rowVal1538_57P, rowVal1538_57M),
   ({5,11,13,17}, rowVal1538_58P, rowVal1538_58M),
   ({3,5,11,13,17}, rowVal1538_59P, rowVal1538_59M),
   ({7,11,13,17}, rowVal1538_60P, rowVal1538_60M),
   ({3,7,11,13,17}, rowVal1538_61P, rowVal1538_61M),
   ({5,7,11,13,17}, rowVal1538_62P, rowVal1538_62M),
   ({3,5,7,11,13,17}, rowVal1538_63P, rowVal1538_63M)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
lemma table1538_prefixes : (table1538.map Prod.fst).Nodup ∧
    (table1538.map Prod.fst).toFinset = prefix1538.powerset := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem table1538_value : total1538 table1538 =
    167718931327752507281389859835648895359624010309215846578320538728179964748383760117414107147797491738384239657954935130656990446270536262550297595125305791669029074178468283386606478786310819315585651733370068292256845366041134149359614947951465854910774948594876382855531438305008100194056101956169280004459678923587526208214091095920978416383411728991865973844190079593509857541065408031076462375641819321768700505946065364060005720420908635089728108093739519787525005916565478339550846404978606350101954105259630040023175864161830276875954860038429500318897833135267024131337024962560000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

theorem upper1538_of_valid (hv : valid1538 table1538) :
    runScore 1538 ≤ 552 * scaleW := by
  have h := localScore1538_from_table table1538 hv table1538_prefixes.1 table1538_prefixes.2
  rw [trim_upper (by decide) (by decide), h, table1538_value, localW1538]
  decide +kernel

end Moeller

namespace Moeller
open Finset

def free3076 : List ℕ := [19,23,29,31,37,41,43,47,53]

lemma split3076 (u : Finset ℕ) :
    polyScore small3076 u 3076 = ∑ s ∈ prefix1538.powerset,
      (∏ p ∈ prefix1538 \ s, (p : ℤ)) *
      (rawBlock s u free3076.toFinset 1 3076 + rawBlock s u free3076.toFinset (-1) 3076) := by
  have hp : small3076 = prefix1538 ∪ free3076.toFinset := by decide
  rw [hp]
  exact polyScore_prefix u 3076 (by decide)

def weight3076 (s : Finset ℕ) : ℤ := ∏ p ∈ prefix1538 \ s, (p : ℤ)

def contribution3076 (s : Finset ℕ) : ℤ :=
  weight3076 s * (rawBlock s (outer3076 ∪ inner3076) free3076.toFinset 1 3076 +
    rawBlock s (outer3076 ∪ inner3076) free3076.toFinset (-1) 3076)

theorem sum3076_eq :
    localScore 3076 = ∑ s ∈ prefix1538.powerset, contribution3076 s := by
  rw [← polyScore_eq, small3076_eq, big3076_eq, split3076]
  rfl

abbrev Entry3076 := Finset ℕ × ℤ × ℤ

def valid3076 : List Entry3076 → Prop
  | [] => True
  | (s, x, y) :: tail =>
    rawBlock s (outer3076 ∪ inner3076) free3076.toFinset 1 3076 = x ∧
    rawBlock s (outer3076 ∪ inner3076) free3076.toFinset (-1) 3076 = y ∧ valid3076 tail

def total3076 (xs : List Entry3076) : ℤ :=
  (xs.map fun t => weight3076 t.1 * (t.2.1 + t.2.2)).sum

lemma total3076_eq (xs : List Entry3076) (h : valid3076 xs) :
    total3076 xs = ((xs.map Prod.fst).map contribution3076).sum := by
  induction xs with
  | nil => rfl
  | cons row xs ih =>
    rcases row with ⟨s, x, y⟩
    rw [valid3076] at h
    obtain ⟨hx, hy, ht⟩ := h
    have hi := ih ht
    unfold total3076 at hi ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [hi, contribution3076, hx, hy]

theorem localScore3076_from_table (xs : List Entry3076) (h : valid3076 xs)
    (hnd : (xs.map Prod.fst).Nodup)
    (hset : (xs.map Prod.fst).toFinset = prefix1538.powerset) :
    localScore 3076 = total3076 xs := by
  rw [sum3076_eq, ← hset, List.sum_toFinset _ hnd, total3076_eq xs h]

def rowVal3076_00P : ℤ := -34805311018532095260055046000216295400113015758223978622038574306505681871591708133438366517801863198327097842106482882209839949188141851930391015808032746113818242700891964234493181663834430852521025972632486924122408433067119255319182356895487308882316904715072668331551035413398779083781415851235746433989883940526619848345706666540562999849017639302813356102112494411749449162134852704647356453082166751192082718166088540853742111846536088272525509408862816051271704130511460905659970159976356791679002357194499916861632806084267006489854839686181374766251319551222485148181658087573117759892914167477486653928825485241651841020143544244313492492598826899300448061695533610716942749869484872058971934957844736644147195030071807483641080382560001399916130523239933825090580871515005528319861541124872830635198685254875501383712373763730286138490477270841912851574218577687437741467919701622525306350994161797499377500551560859924442435931973155112500465442704645911759441668468777040237056927500209038246122822223425000859456338330015642153438375535126276943992013668790387695821802082252518336772098673309547219280077709599027340347746554442055712027318107003179241728873118826496000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_00M : ℤ := 1356440962659310308625765131509692322351751000910144333884184152601987752050862082685459536572229148945044441458820331972883202639928758153853074161429283391542285558531789095690447612408426073161431091112481669413459663262406030033302956427288183051106753849715575374824843728958869799388653934598499553108625054200900484108151463986539823987006097582156441220284552610066131518066345268124810352728985490766421810439030348573732096374711087608100992062264948072434036229977857400067371439022032056444921327532010982406174344866029923762173636137280293516704817410377067011901929113003332322951044715000496998543704438219641406987261238288727604783652130730751288725064860190991675468344884937772842522853580662334899342942642391347133172645656451512547612984232352556424051494082742524148470984735479223386940038831537618744703838294134190107805680794652386462226469245081918564294080130631663264568765923958013493929110019701404373919130773987288083026393783419857196613620804392983134190800389694208327407763192310047036825251734475587027071901868066999515962157280042984704841256616526514490189660137300330150701774312467804823759943544686562332289134948301998968583843427589606604800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_01P : ℤ := -1406303921230398614541612682686313840846210926881617171272922150981095477091220559233503535849940869108796741349438239573862374403363777556214592589121531416588952387879584744401918209026342636650440874484443670499679871149595621416272130969623284729654111429867756619645024258766665144947634091045011254547648846408922975320620790683252649278469050097030802467078850827482495878773763666813309215503794730661229131760165694043187997621999976177578941661879621766160337631283720898274769026175831228647523004980721284087085687352619671092844056561482644498089568090108983287018339157649208855067996879195679490477809839599910313575359371237779590382695274000315407336223754739606150130307054500198120244778929187679608956063946133796326979772074525558910053995745765792632267266304681073698837497749524564856403164729797850084515890602103250227663164142020898098939692509171336559685019374649980516290345290164248298158466255108206626467039283346706674892399538834590032484778481698907749773103079256583929693731498497322326543515806462374837779187903387679426162693663227841773817856534358272779352141284664342066843977772225361825274989489088726843005707619956293640846303464512919961600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_01M : ℤ := -69618721473233939635101720051703310278133293556823132176789975498207204502914796214553806737605465006862059678969642355434802324724404528850794818651475941066038952331631357149229938175835807914463887491760531737390184395666653113401490475951219197230665632121643245609261390722421377186954104214611592828240847027432595646955527092058623446565526369149442892166349554946403559878074208112771906917483022650975981977088998539443484606681665034315101308399045102535211315992558619083341447262634625043318376093592656485150278125846821749593622072066751754896905664009169033173886090973596830557440696813113694631807448003658913510733072354845095325386682037017796044961442789344304877624159890370001675052739031182595352271178519202465202937797283156071007248741865970681873071005548605315186094836834101223014595503862014147812368931701970972391927831226948012804567324537243113884443806771481687080815769188198774715037854477515252016377952266348505085733984894434078186391509765918976158887235241019027536440323329179305649288207717931823990657430269722958454570961511921000495502456849745357134216649321645096742119135865630873482478649597821743117031079523001879566990252853061222400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_02P : ℤ := -1485009889318318511021120344966060939095021235262901145363775151903838060594098939029682461152647619356428162602292865751553638752054600072960278744901514239687418503885357010912892181707439845377373289466856040900318722668058769108872509766384916470936737270198526107402372204649304138827799940277972721309010998558242099614953248186990544639790127776847348084001410121898122321405960523365844873573889817163630583007118677553179973805361739748425796191257516561331285662295403386620187699620448715780468654996327165277769398285788384835984747362276758620109875466321123972579957457354384365074770425538417934613886109138508724435498784438327641418711417189650372076165047783821436473771091460244670593167209052661269122617477824661007767713488523114458699896266093710107507459413091842087629912561488269179969950155086531517292059108082846474664621561136166262083621151888360660548343874376576824271404289169759139398491506786125669306639661549401318394791023533901918082438871942030502182499916119163878628046854254187138711031357717657736367140653077178333445829161250273731378562064041164657561895623454604955995792412493387677487467855820215311022688941773380621756691748978320998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_02M : ℤ := -44578096983748271412488420607088542113396849998038014936912528604443977967271257531514326312804279431479222560119050358043560516299213756840770591956708757145245025710413847358132512768727951004339804977614880473845157954618564909755920489954745880902473420602000382676307747311241599837812394360014988806336489647181456298209550880675460331199137657188099170809487141506567815700072406960064765825237275232661656703681791435424512109763283617105303522549778335094828615444655512992301958712489537093729905266210341373583701594610124650863872756436273892576229073777895607194420302318632194544195792760744358556840275971152633421323813879443263572728468816861443632611348945921853808219088125962585048350052549065142605824302156287124243073645898776350044296545339996341217803409415597047855451194745325076675964847361554180592205427028444996920595995009821310432716419374664501380988798215002871636331123321833269825319630121089882859315041877585105382068538298377884414866038366784499458495919383013338710297215713834170341592062164210194436309253399221344873776761472830922213880347575583182054854013268016515397450453954469289944885855409363591188040615307555541781206635604711833600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_03P : ℤ := -163327559906630929087960578742485016136213296948105895780312556764268530782784169598454253573443333614790541786320363022980182416394187861745868565022588190955621297834285724076722024657109892131795065864633127095064729194569692679107451051465840566576979819449729010938878000170440664131719903076879469936579021513914970799025345190811736447091565380152330301081520832875146492821697525933039250809782515426503415924947514297034718947633056181823742381542283570295328583988158778148626629681827705150976350717513284812222044689074866820987476686213313970961955028937462380608401426088257923399491708021677181786606216814413261260952041246707568244022517189481515048515958007338462890546038768394843144974821692272086715933225026454778622092789181636421179456232633259528936974241598579422279868310258862081598797715142983447825226704456939601957601163044057530863174370095076587169930878995305926657927883526037519245993890402098117468664939112396935739391598233223901208840991323259947339431329248271880365071955616096740485327163031586482803641383252132069523462130822149070610518958792863897039013996991563233564800844498318529881979827857508686481411445703030262633583436999163904000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_03M : ℤ := 1515638706279593029025412880351751862505621788534384015698946386950402336253148795693647414862748220842137703795138237283221557604642421936234770034959130760663544126847734810443855940827212457043625035130689898761740599915090236830889650118355628239399240400086579088066450087023762971836661254060442598975008715799114395993542583637880901934441523867943620612295227712697314011886706326177151170889287844647142332784360166079954323226743065776127283679128013690195707497623305367309357108340832168406229236408956402637561058017239189689103920316309837907607787218506497674909021725052018487081374540992686385702702649324082527927161904380338737398474977102546125382512634389708559876142234351765470942717558868396710711142335527252378171980163901155448174786670722559638921317548226725697938573205527582034579797074694311516690506996355611293500799838484936466753816177827703317122511262824843734849517438924149087582930395724168162587324975226952567580305983865511488638642408245619103163067294226942935589804169315729172047412008694967743018177958919744924320203980603005505974096609555608388056707105420029609980539378260430759687596571818167048863725122406387157070987322752132710400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_04P : ℤ := 4815800191342228968968621491834655144711462940484262140731713066896911071455342205079776341238008951368512278520726370358950748350247085352648721677045799746463891881704173155009860722899814898542268981899803058168311209509565114483038334641134288891657560675114478513670389567780225133693575413802103928677341494563967450652483483355762323758755023326257799645954235037171195840548235197060281441399261169147713829272614433768383516792761983519422546005659505112180175417720054175859590153578607474868875729866983088337617120291991617403999129700514140170468288101457004932833543358451803433760964612187505730947527751979477672095291064490760961279267892958115844324787537902153258157787039508485479811779162269906270596168277734600387533968484988689565080773304709253002707755032665028772821263208170349295985746081085026808112064634602787808252634773070501519267284502790018659703448976188906678805046529559339841437001942901733482173058547846394442794540182582443076218294624998095095230271953571604624516045102332113290227320049572461916437201672116432207837500987615295318591078483271011718064697678267321129779260523576998033637273398967165745647250695795248071436957017282969600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_04M : ℤ := -95035273166537658567266711504314391017268669039835237431513660359127700756213295187060433281479344200010912804095901715290545581840970917368587636173609831274170178080497159751370991693124491136748371766047916666892279871860403226094105994779369971772219973646783375556073953296486176819818467696006301045637904036115109161163952926269265175331103717244326315684878000328644801812872948666708788016730577401138485002473897256988905997451027243499696842886076125334856825367684400256099418137651520939312964904014500351162236089233517038146976626373798399562601424417235451613652587773462768951296956341937998009778401459162445976135795683177699469231072453169263474645279928794740649596954579193549420302205088935230799785141030336832151642997261907827958851149014646160010760871470951509909487970923443487259957972806444211306117879215516185574447725778886667295368274302140625876589356877053582327788553751824589283879512679931258074273687212230037639907747557647020250961600840641073465355964923658826045932136232355441171162530311664881420815811197713543871916612775461575631205027204771686730521865780669874360932800255843098897095958328196299892160150488634769442547597553172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_05P : ℤ := 25000185370964574457747621844973121600711052769255098934094429440945658046621782782082877712259460292290453823641862079041228990573994539569066596669184798112175504049933146929401397902091841654466063867408945337889845272737288662952243033115117324222555704210481902277824989530492274698042737229125271238726718256065300150583363424292344156854952564404766923853337060013530558452026661596897875331814775230590186424945753282439369725576535739534410576048021582713399700995320087630095257151858238634589162668598415953458566275032303752349613536688144732062550180328526964274784820655408674607215340131603348788938864262444413071909869141481856602058754229132220986787724762311026387226214302250661707872434254127664787735042095001118359934903696551271313477835118027186880797904964682052315897928241637054152641108891608353207210369724744027150889423131869753167840272877245266801423346654764562856920744264057069657784638094610881236539785337993719398525323396116598975430355113170751436768495289506935108786851249572690469108144420387915935498773148234660248405279305558770816779793512078700038529941192387221129652731601864868893626466089639871917939694715748622315016419248649011200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_05M : ℤ := 70989326192161546891983119561360979704339577365890312831870706907747748518212670646531787173433945664405297719259383574702579251535623101400368345224708570686854002194324382101980284943038317761414198583424464220113873880824206938891431911878283101436523478780906296275169510253178223038196363360235999773443303325458989332426685417024458640328601999498567537713829816567692094573899652069637864338395234346238001258074237779973799435775918286155508257258051275225109769721825929722873085448351653327809288641446440139179036619719814708878740534660028341443630607185707913283048383227706566496775215848892668613551229733805748633488694736179685685530163819453380067788172583875043835064336440446549222877836514726076893453262754483434637069026704738883224792699859537768980050716056566050608967970362538653874187217615963610656686761020351587558856930156778025060827828556390561862430058696101017973409846908866777282273624240846292492680937835859820458158911549976979151774110303768714385505423241589831794813241228717953868567256368325884914206954673866782655955863750868007356563783304304132177131717501116996089330860428570482027576584059848904453322384876240948837221460799494553600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_06P : ℤ := -199398137749267383428708405847185714355960171787882700239615066184118335909952954997984293473341082156967789293368493852638312336988674262490155860507761624535258394401345298490132241504234528719425481630740623893987385361379348215738179066807611117887111850927501612543507396327319252718719989993386179108589968445469654993990629345895735266564640557118189524039438102482483073993095899508357340659423483828604753842144658940863502317933828184623387256191496532345923253969445424160889283057054677984710923004883045873985213053586064418045703034537018501420127952019149795049804185463726308820147065231602881335081246779838238864791390154214902305957382819606649273368965375785830687391679195770713261896384962325382868271796527832132925825024143727585161504769788494088231696215267416906893658148878012657424480261888605669469458177190992134396190522935249416240950301774152487301565512124360808769340715664717520210070978178000573913468758309885866949381603113452311907528543069202684544604910056298372382679192386963737382069115253221832394520971758804824871832467806027632206032756713447862396870762053380044286173274451241836792795873962664141424100078636593966958245873905670553600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_06M : ℤ := -1073588420528541007570320378732342126932088658090671185688196528067275560935508034336936942581622762851839454546307086483323364788489585914805002454668423046335520052639286274236495109948330092934599504716883346104514068047711342582605791170704680233241789278244352376903090354525937520632685756705521113316053221378908406479174385164973901530891914426733434739730808220670690440576425280206600477709932572382910526086896429142302386731554602750926881108100196948026129934694483376426931350620210702404271999036854450312112745358418664259279718589256682075092730901660147333987281918684848817705979049672886125962301492505514513051392145028701443019762871912583914661994540326131972417466061553892262154657765196321107340475297159612826687083866914782724104461140965524286555876993744981293267783619656991328495750204919494742257279698747304527089041235962619356760743532852253452569671442450324087222983028904800693125670143507920397848288554515438366979163019680901316522748821420584034027449337403647534876656996387713488754565822711607678105412033272868927014028688298120879671775666766924555689861034465985659572967974757958582052232531266259014648745100316708583334245077306310656000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_07P : ℤ := -701334539846450866223101189840015927807239318360763307988592062605503204823465584214627195868180621277852225108258450202018129012697271285412237053649071689203583393187237084898934778774883617739573441064977611980347016427030895010791021090530217608170215343530958097391474329452415095029771923738221390307572827843937629822304593533620797148303812814408954420759371956228054896049549188292573903641699197199958761359503769283243432403676580612674921303465133931002471471121510150092458057174318235776342536587229110017568508630965886276909023390022644162488705852227219269736423878712957266514948680065724398824113747898627385751914486099338748475879196701595990213976262631837825148895221434598888226222012518958374276894022712796483866441691057905317611523380675079556006848829840347022458815106790380560635838597990945957889845220865350106462985801903050234631775510340844945453562280807745663068524838831995746117835768758691354037234898913144502695765137277088304380764445556234523657935482134698896087254712370267877581894429165088931974621972965828560914930118301336529848371190710135512316427852091607171494713972699397513108759924399356491661801838340566498972758621000250163200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_07M : ℤ := -1294878868117889990048457903491937332614611138858596510866199094301488630477056411253226431246835791663906360634306401559129487464980025861821296271454532720797793894943582015421118430463492422583168964012762012497623140968039037841563158290161157346384685037860771727846570644779421313192826892648289906565696724267864753985402084606529803597599947384633188418109757650929756218529030284079046388559527938523310981511216892072041115295933228849662215015737346465035539345476166517315112368331776623639351616673424010881124630532130599108013393968665537622541462885344575244410752999253172877372251153602959692842394425850740292012288101238992029535444032917197995048098132762279457640767212653799882027810552190418536077359301922040715441531000452903786817114907573033740871015944868340662759559303000932752122942418766260836942001094324366684268514275983122743942793018143092115826054251150702169765260523271991365047392398984635876279731320957534398165938425222934092867884852281774565909861938847865845277687032245086946770428077725022429426445930718094775637206697689907840245292719978124100187662987611606593384420059024308950926951959102322721909096190912742265535109160695863705600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_08P : ℤ := 22777837515864906992119878269035878225872613108751129151885871230143280578209842802405943239023651365728606508038068808814186413154714153995921575192093599599065883613277879416586854028121233960770772985745690491036067462564530786949717283078177760117313148651670434254227580008115785577971048777023332394262549888982061237174126444470599001253912286594277963989964745825520767270883969705556773053118065686310346508692930010492663425527975522509066746086551899166824711549411977949985962356200913635913153342938063061663674226240003675220454731892586967956113008076178851874680724980024473319412656905845616023442677935651188120538632841473410604587922702537271597970298748859288359844553718150157809744319560288440603494592750428901585303129068588705303707169234234235152299093148183014441825673339132645116170136475164016807867918032577968532114532302561558532459207818788761050982106504491675867514582897340870122276556223225105869021497672012640324624609867718113349718937848252399105074035104927130049892196568056216651435786383380779943615731484889683022528228669356175564204707890504892606629405607543826002921792746180967448705467084636300253498293403432489439330780056859443200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_08M : ℤ := 81969699008135900874364368422589725849138538644285519083411011450805235196426256420498462013533026680078876718518279600222935545970489974599617054174142735178751123073620662860318873337468283811244257600865600690973795092016918019188000010427270487101361261842811494611159166110862595537229154682173648898109128715909186204375574619474548998176076161347978107133087795966131261673496749510690411551042090805780550372452216914788700822966416744781345400119616738206771946602423486878782233927337462815984844777455331244771501852090072937629596216812170250738289467717919386070323449636181017278476553101991872592328932483368060783543894094700677587612063216988327684451704969616093427009861642278342689114787740429029401918286894928395231475890487147459418359204411448595795999951688162687764012728784881328153830879048870675977212582429896654939668680302275350347861705177508990926118906989912088478973948339479165248313448870598695998818041417131433568216209964799143401258641123399853775169979373747112982507307252721452679141414840253136213314970053314821148573305003569405765311710736746445589428690859675957798679378921856601215099782377257457719768339951590048480989477446510182400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_09P : ℤ := -11901728987072329053323418195550817495555149829545072302310393190485469332165769730029742500394710099915998169381853054958504552308119869443660307176403524269429897251605824055096205834198981772084680573810858865583508356544811592870315817579777457132834573453078711100423982858552143373931790004047915695753202839179122931182463180797532947599351132768708119843684196435187392592604727051129838530810168729326151617156843172149160858395898217631314631179240662371138253214145277567620772933619524158536561207833700085890316799274242663736002235162335822387408859624880854044304394042375877793263203340167747893939755695418703968921670410292729819665132108767626293074227505180381131874559422458917815921845631508518713579045357506500893582718205586098440929838251493298256595786509931424315796238591574326003584401510938930043527752803849550299421151762942475138090349457922824547722798916022292482432056291963393717133433772318342007498863886168061258246428658712273871144914439487619351835048922577106305442789210531264871239035276807487714985221999256212296704311317559944425932669739233096439741270740974638971062027147905710848128825566560687677241768210303235808244983433212723200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_09M : ℤ := -93620074294423364674689837154914682295763133281464702820214138826205408128807426756953720947754432448977557898513269477118697080283010236401068236631211258972772920571128573004185138300437583041389657088321518675730597514527234486866815680584034465685272091764329544683483724060937990111645683533576019817338522104713265334071435896933286563440404030622247525552464169894549533850119290983883958844000473972384410215570401263245733331073713119990640908000078107497874710238301319953699845952866221033240232176578283769142330036791950025036653852472563457195411286042862779580633973034129942420962244470821034553907904653035382425758587588278263724975841961977554564289837515331042357786516454065620838854425679858011959506266765984189948626961943586028092220544878516196707317827234102823333131922440476096963969385304075281810629923023684217890270286261699404102706113493359421965050173887700071069093852063601419066769805967250709032508538556216663119867330580873368142974006522862928977976420908813550932519831319667622050987467875087103381501779959993882568152346649714576123734660791545118328283767128223586877935690473730960605123869958485745583601093501430994628503860159499468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_10P : ℤ := -9025266986898448224746881033391760265933008289493325987510572719753891859855060676420083648568259370566923700052649881605163279900628653041451440635595921206979752535537544422010890983906880919598828053705098808558371297393980853779099618617640697921187137273765485756568552445406945728926957454850517888015260285247731382603605751487903097825471730196697957444439697306301012575424575050951700878150910868565746193266597365136808319286382249918576029996392364835086841191543718118945948265808843337159691163766376623901556770662606635132968751174078413667074529743634274780372695058717296739884555359489050514825996000197388815759156283891342465244118781767539752858074376064766523520975569827722308821880194163000732350585411203454266095513772957131070197653982796122489004820066694469416439321562761875935070877887450236629667420994751100115253690535063266373119461340157775779443216303523465650626576580946465251772407634903250832043413090410792760878740709858966654157372991108516017687060724331782978431393725150890444686234725159032098399254119147085474331450802217444427028951085976008375159750232184479503775858045996623971587941720873930412444067924715536872165144270995456000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_10M : ℤ := 133769121308157518184364065757447227396019664516098129704846534906219595458499196499221951496677041551843090519887545536073042117864412903556469291615333399129682012283768330009522188192036407189790325113450114806694892559619078988507585985176330752247085278172222887323442607523108263102242573875636109628788221694207521915536361533591278400232153796323549885967588336177262948513282615540911750249427722861725271103951193271812600118625720777517095146239978378233138499973274980872313348425891782103535310653198766111480491908608606471473621934320050699757864108938858597742025369685377267855482914989948411715709993114503917139762111466522182843506575978467124210065031746933706522913130097133903563327855913665673360418636342321441152961307553811702267078794084634311932048303557494377230648271338011327025568870615975213580563808902450464330698879178085272127094798470136520454512436084074262844553054623114720439132658892659730872049887906521062512650219947441837191614042644301914985484970358692551551294483123061981108726242419339569247384564854121786468626170731143678941635492556787612212444024869057946119185109956414728498641786760636341013936810278422444003822758834837913600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_11P : ℤ := -5776078087027507540718854281456415820400787775397275793783830188986769456739571248713226328349886092242805036289941155981844340534520716365774977262550287108401165336548156194604899107086946642970058780567968432707212622057339366167461928345053230233099197216202187280388013990978577967100443735781116265123830094898884520479778108764540021861777510728523124843960564159398310405656884512533868350881423703414046292116244243766760180176753748758619885654660057576131481167424651298562889087288767074392884791146830836794588405337987930904931152335967763330701738944364813796285191995949094266177215153663117876413718735963326591082952683597702321208013616860993512155136883195132695404184203521728684962813961520707473516358714939162964481801025407374846802078618387852917849161982734366471944772632887384477514599268304564917538898680748344322339893338955710438282670281335349880844413293041044431854796274041693985446772279676386396332929915981021096140130677268349006862596151648407675546050894805574477903995263205481729806151547406964674564182503915164457614827795081242428451257949268228275476632079058592682575266668061368097242351173093847840679719738070466516058928442386048614400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_11M : ℤ := -2094822585287156598112559792256160133340630365814096362646415724442908001373224659356599965009325375405728745430937733027320540382308144408791094886602545588048617678246016688766113239951639097421020804700944406579586213625266116022190005937747366106782644245923558749074725115324962493926512996369180450667893811046478297952138043275759802269058975526441552314903723875071013065351888751354300697439337441643500766414620668995577883437529795320498426703270220166150237767499609131475585396796682674760838665067800598537456231266807598352664172778169947314946169333728621355312703392575857001750200729693830603495008318756270083126363469695207317964955600767795074641495309316780263830588634499321179205282123792484462074556427453160458455792191351649628844272656434639846145515959394129508476356345478619936562985346288678404506666756627392811768853729667970071988955173546118460613737061428239316224338961155870494952195884465646095401821502025642008303012362813049022865337405380526281538258824357357458559211275754051749940372465368165922106578815262423979631580121042301177439773094721793342903762056956900515897429381366799713558732369748038834102788487417826311551899652549351833600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_12P : ℤ := 13787688214820917829441002786858719971983618195829144665441857545622373667195672294309824367234917942153897252970814202577463188411620085398953075825847226614161955126684803573407535590742583482728507371501923092865812844029871545301365518584690900140466541203947887893495748038811835126205205800587193269419229937742337936378869825341187105802443758791415543982397063134964142783084886859279211124225531036864003049471213459600847286713439467932523263375705873159174510631880838555141744700888294412891436907454440471972673724208469474083263769375023548916150322044189213297816300869064270461336255687163728553761470788847653892563638274785490697726021027361914352036332580276514999946562453108287046652802664151569446325766333140797858797627001296936669115958998884668798165176258808901883155469700078714558777971947444805382292273632045700006990503952081927751185236360003805912366234413298948546200901323580904806313931299725321938219058916709943351732854060383012946508413385808296324761708758662731904194695937460257713853936764345172055540691399489047518193211061876524776892225091385191738696303203210576202764516568128840466918228811296025017329929283500748006674718284316672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_12M : ℤ := 100933671406135919800988254752678090965681340716508026445291737103481454077755571182616869884860473279848039466144363274019907408424313780879980637677825743872024528223944434673568797059581708255790270591819336409041697988101628611010494888464392043530499225698481825932801024643875556409588739190613319359537317485558799787213934225620534187974221632616427210590853166636070467555628990655198330222613467443653760974924394530137051702330537753097424996141111365926711596731996042173474162328471314104286170668679854358621684435497101666378774075948885710120788374235709591179919323487608051270928571295410750154814940741481929369938995702478649272565398365372276030156871816577870052964588513457348605043762273033082387897659175271323761455206352649583148657337857999111164507706477891546093687472305193882036660200127174362299372132642519744289625846651035569457097400719038081349661126165754124792459506198686485209818559767887159097012158274525744977600611281169311356229659920091711353598309482829583096281020012136862958333395185662761806904950625484649228050108376007051901914411427235563316562035163099227606047693569541203315580498854398313207574100236878400753582755334953369600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_13P : ℤ := 915605909280359729130203597047840672419634025386961228675004313425534928542274569313282531132418163380425844201792272765911078373258654313089387733650933179166866621438975891077133265925531545497212690549136996759591844836054258639757561005217946587664912797962739275380838634067515072110594562244511125248946127579901788753192560644777600994287592591101821488625558099267932477610690714148571705511530324426910444037009158656352378625485719302612124292439873833325951483534959958720553150836502555067498464172927230331984949603359099300207472203723992879340499997286037965319056879609689676814678919604162394247256810657829895170807798303007347908924941840045165807524461757775386716384255924484267704023232719778758991169860711572960850243819141777789023447484328871263197407935817407484472736515981014824851418978580217409173623262789374319452321819918713264790630827424510843438185344024085181460950739604581965479358624477674150248101098502642125949982429805430835711152375347370244319914257837038163607686485028114338289535817441132804354296053387423819556185665069193257480185512357487128441254968265741534661935983672465241398806936992253977945338260210839088229491616769061683200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_13M : ℤ := 148550825631632443902052165541822500654425014330281792397791925713289037453291763745466579281595772943741246057904683409426656338554536627350542539229620838876585900207212069448088297119016262886437049174029661386910299665303874100463896865137501195735236199898699806632044299079126695622629543492617480220709140202439134198551671145698613423309359793576856303440997667194623018729062672686642239196557441604530828524649090574144048001209673250525304940941379200587209441123037816374403034913159416267383830908578592704364432665486240120171768713474842837162272725458790230267643803294855417965639323838317746692823329530500636508011820456931719265029454245461025958425295304365334273085765684244367013262021229054903449965479532819441888111300869681727379014588890125899805260128360558352463702557113158002149456948484351114968569520534638933767786055996394064690601358941273639163920561968619166710132832865493550695230573560660613055218536623426458166752028383283582770850912260692427314916129771379653406104618795222226050059341415203048109084268332623828858585212988690230063625072946352117272740364272409963910390240318123822398788987009191459856982518168668631863003254851266150400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_14P : ℤ := -2220002172093132547507870485334761755194632703652924719162685050932505638141141243712254281912293453404359963193294836786303165064483303296850790855107584999406704484676884376922469025183024693355376924583286612604723863546711036999012999237231283982445178081888174614566346122063413497145611111520443218228466882753876357249968423055496443367558635347152149996751776299133030734553003440691837920518269505610187033772304299162136332148462642468776870742270811116683983007668533895586596743593307170080210586840479728360087403429968116981707079587067570868924697301050460731863017350699266764819262944648530273990956340735542246295969193567694292542516865128264681066810115278375202950216104971834714845283627421065849457381339365623686501295934198402603003897670805699671514420012354209320196364664408548469048602400884125660623073958443713768561014699432593648567743219704532397266132540532869247262762721525454059005700756587742031610359850389063650337923294015928665055787261013331187341727894847944238757540182549821096648045793524182802425109819015246897889169052548645795490022627068343780521292691163453589123076153124753459686824115335051478532238831673119996810520069226364928000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_14M : ℤ := -205919202334407497384253451023456382257733594842381490217574131546839680366397491369965821636677005528303690347544996499352857009486078789174527158232331434109347856851403913863264690060792175850616763648293287369503462219068583474777924371384059231460108077211732097617003658568505000547317355443189687505091306400008767990343937647887864875668350545909862072105757553823969023545055395425125885395079440623508079947000429517231195437781664584585053293380174219250478064928441336046826180435678912926193424105966906275093803226062786784815781505328638818202134772410603931521346011334463359193319792709617532177588174638628407755114397028391484336157288942448777281942089484429043688650472458818379822196553873471814348283120481688793582926180792636704650121196546856369079484989532390122487094587701613005828822672391513224881865016933335109989766236845805312462121042123850014465216571019738644650126968389587291025481303319257485120641797740653680496871656597315107870579526246039442697697672177275244451526884897552284975174095750373313800443469973095415442338209970861765432545393541195983178046029209845655817546926006249911604063814803879554640690838050094493796895993596844441600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_15P : ℤ := 7543212644296673249670249803399129826156836574900391382234437814202986372011569954594610604274041205408284595806553645379531515231836970861343053772950735042103971789320859840459875902388109934467612301121029715580860805354092053474986288508581359096336153804333664506330304760848041327663749945019666334647712209379924773671324367939621107266003711523394331522179514865543037714325530292651125598277912734007485428795573751580945470587703269481085531434115231159241657128209299393131094071819385486737859241503401618094527605727263205690360117327554356385144089316363782294521535005104930509802440379335658168338866666250796640785447820252592219825694475719158358938207725463529213385021657613888150135299212225347573802122129770372274709079426566783981925676033148241718091626084811008460541108919589640361630205642643653077729555449722909767687253083783404973227718880175400106394044333772954818965933682320660128306436206914757792283772817482891890510486579678007053258189539173822738394973229427261472594927601070957944903981148558099243706997009073621787038932637370870564022649595265162312138222114232538644395424940406757108598740492007224879748431622033187281943557900296047820800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_15M : ℤ := 1980132600396637429587035196106715866794307724390174944363044882372899676036679544758607406983235145208222423469596274770577550808062106798295725319712450416275054173401626470747010213373624431781700817844953308802899750166708967107297218934124378555395004002255454114499315428501487959063175314602717198549348046699695919091811503224699383039175264510512964539006964606231439708112033356204550120750028149875870774009469005837743382714010378951432989089611459180038793341915356000029876512977665886917387223180279925072616493863199076515989293721702919515245261320913417993775901257788327345708983257022109734680663017814233234193981883433913247436726307781242023790704728553620498924847936082850694207885201160840636230309395168953267613091169750723024971873081202127701152426702624474258021927175834976146275516829392814551738455337430911860051974369305751197752682395727455048743512925884899171067676527327295913447179484612795494091502853941347836804253300828278182750942874062875547406289998562250547816256884275221261851127098620004392039830465180500220026601585579795040049168201250952396961442893381982879814942139824490564860912248299798661799557519406414705095255876622614528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_16P : ℤ := 28278795479059289603025021144287004212399754411445071469460388918658427167224528582779351906526251765799643799484557842958426556289300308877419576733150097568101819048774472769850382201794488338606142234495773692519863769319074880672999297992917405838091459133164945474772710171808465671381666019631813425092458696127458812706412723186594033423153580251846783646604790239261199276686966365317139413816629888910321085715110475649645457173744268115486047652021081331973115739326781948684815169594191214793262929125680947213846136442575843518938549602065593242446067756813609004716551768677684937271393148007280853750672789966569392675473668253833592706750470659622852166357586948349006885997784824469019785645963823779916402052444174677163191702656838626977499851836812685823891046704496545706129324843677853520636933858101193545043369537530458211293597432537895919920226077282395877326432992654518102182661221250419406143949796357199079694864777697353984750328143867016072189231513949458191139729128346162199899179407341837159875824345737527707387308885822126207050126858177091269330647121277824545535872501604430939220353608690587917963839633306831572581692730247176191989029203974553600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_16M : ℤ := 108307513194586466153760315250738486700294578887584706016998989039807347310723722119394182246909961369756430557541149895242244801368305308173663371332103414089924408341392523299575689841302998382973347710166586062295950104279729368788723885779121025427252419748647096755862655160350776439562283900619625773540200671627455891539758203148398798474663319644188092221921980126955973212725298847415810665727632025054162459559657720147959075473800276142441126375200021391743941618210310875200763848516341311480568766282524379364483157858217684913704110965602600828366549780667273372259630753740479700540536703987019119240105460718572777955801174913330716947928984993087073152924241133510678571776185501182306056519995825222609913135399342939678898766826806350090851741057260444297007278797904459830594376222387457764873791586758644816904215023474659996967084494360458722461497138296294679233134385742540025131156131748672435676047223345118790524281018339249296580916351505217364175051308535764818076955621744626825174629473612115364858609767689245679395998338048001605068317203798430264483844201808323067556842168545389490377908634643457125588364312851501762694664016946995332183466937679872000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_17P : ℤ := 28524267567168969834404726636493291360545045705680668809058420302071103597151318103256286668758294802669708053500613901467203444545102104334819340691512855526876560924426670973043786431516942148340543743672118109048260901671463407186016380462856297852352415041123545368230142676323908508742318847359771167726821478795671122135395052956359680403117207500736792235056059806480508996090969613323950398659196326584647575535100915574670893600750068370246087448621130470863476989072178127404510603183450293488252401020075754817080075082423206768681701469724948827961272846541125921258452163901499592098056907333199450468691361128854119659802790440051859032893598569261519702234585385120152146225423227415377851425115499890014739859575094349519444112245960907696872930881173435282024087518640650566111616135854750402884780695313842357546874841249239189307554020812218538238168493075917425088491883827147210535727164299686828958024418327913173291887799261087446211107698469242189885278991679290530348627107062054650753743829166246402275325325699900799258492404914468598598432164016431522956443942130415061342699750934437702160225519310823732466896891142879305772023950695567070135152756863795200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_17M : ℤ := -12947039211946923330200538825461921811458625864353745174792183492128796081166016705726530784337096280524303012320196316544295040186285565967540687632241680771991282517818809569766241837024786196358737921326270596237311937026279724054744322942490045231212698784133771417785566613991609192039742942413216664589777111481359679052917638565677357326230506063244961762988048181079575342012778516196924014064954348034358345530072123550810520557618131913674267976196554376987965963053636112076356558172301102127859502429882277524589352039493704291889831808684285781375468387259537771292355956030202162176977658562930640327596133878129967668750237713490582001072608139697661944082346812939874335800364720209395535649094752793102258248686288116612878925024805852333055578473950828765246159985019438627086304754205233430448136573219678034979787558247227560335176614903128591870675498612403127523480541262479707700301734898821204189037152022986177336999518575683450033881515075606386070152894045605840796528559298475889906115617233695252547133188701647380825531353266286846169950680960841328768965597942002691888352659435999153696703626725017506838791759166992213728801016622264808448997720064000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_18P : ℤ := -23056053397102434821183872865470356658156304656757943888651913603615098523089955290875731900783105304130878526181359878249608498976538897343123652462584034431860563445315092027626846325467747251443574375962876101062452308288032897432941940992538175639714971517542410273224313150532234965724543726056591913762948523800787492654833760092438444853972987785838737585574506456630251962094061977390719492954651830467957815206549669820105239619968487261096232937458569357164403950910437999752739745268790643686187561799681383623565774241150062043799858962702002254124638024202488911376719935404567771273771064039883385882068958648512658459508481620359696964947592528212305250200776353170447391291044347644768544998198269160676132278328297681462131238549691706453808809587437624173811738232422412412116095449668398790503352866369594878768238526640457127892011634007566069728187272717264574720338686281182469180123744649693961995542186570073154457803896774662515148115076032799837595927362604441298327244416764216716064844954107727651029992460364654550268200831073775091725732688651773420234869349835669694881429849583288233907686068018116404803265292673078420061848722037059449634789399724032000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_18M : ℤ := -250616379957291568611355089639338414920105043959996132779210515399796460825705308141046184498719016272544460951080317226372606060950473436323206373347589896623110619880350059338461545966401898622154207571143508532674690963316902525011500411892210470883337225660908857905670165239193947067339723235542814728791510273820125522947263187378065355797433842345680680548098148425779530925621578216452134657696232342584998703407683006564504226827564201480985075024505973773481326599710837669565112490155035378749219147234666805868550927832806140660820200075749460311877845916959871650187688902543281871276369363404757838235886035345123819622086751156350999571909649353165123135049874578344675454030583547051488734799954441875268013350880232287373625464796310622636009387512111648617901671317689524427920198442423953542569612901337644553340600426556765516910334946658180854203219520194784581834873144312445690730970817817057323799543755170387525322901957991165127008462910089439398486350879297178765697229767067946593521718309563676762681499198987389086975072537627253810181249159025811164313233786727064114071028960303201055135898849214979693436171810020292059669682489303457138908791939111321600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_19P : ℤ := -3478399413264803875185235756167353012229385607910534365968326910808190014654516808799607764396959388825607212714344445900406189984144241330905321999979142540871271798480756176806625416052828205489519868644644405813232038926566083146376281023185255081617299423451729347324772837748148844899780384272310980857882735875261168065869989241475570533858410863046367190313465583062459818072094898777984504019028219376217315581338754984810959262456006898503382979983990046248567554240368798857776574915719541648510910122335930241595673372571662479762063005390861101770081467965210929819422743875739437033371207563150946118839294084350972555475729140501867605383373535357831832855742618444377403643199452860867797130737602810965954131331630947645312064069669487734947688350030243546741979906667219904973560979583748880313962678499539937712239409880612987343927301211020850175792455000120293720439566552422085424381338549157693011480137450427318728663644901689413239515072849885203211727308474731240040395144420426728692350450008458750519636330487065184844950609866255097732969883963374589101106031580935642297985039290459907357953246421895996508211919298188122498695026519856628347892613195287756800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_19M : ℤ := -1571117023299327836909169736336401047050472686769556893253746951571515653182471977394614908752031710252551574807723221379245355010578666352785330179378336368461910082261599227456963957680749226830484014648090544679377320442530449186382693654043232315141693639058747194562722023799341831622004945373710028405794557761949634474970227259150028172258131768909828596984827545157329922494746841923014108085522899463301118542851226753913890679738114858581015709950746276962751996972755203195690586099434857939010329038295050834699255317603719327176894017332618331570285174301179328070191741497195888777307005620636446496503226596445549741869389165556660282294859584488328113560720213361998360675965294130675297957083649447747535845832445241904952404919236750560209830351672619220142618236810019737952754420259238424537269558380305360415842952248217803912756788919099443631179458643148604409633897883943747097095563769273979507026354076918237522628194187132809859334538125857890620382851273437900402582539821306564144056225014860323232303056650720138761810124140934794285556342430588649928290011011732925422259559152732022985013817451976371679610900849646064102863773470751901695905087759161753600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_20P : ℤ := 15671396986192165919198653072169415017483360826411335752025930319352290590363645861678391588715848141411925575310803768362485141023781334108661130737767193482098675822599175356039127132288250852429164964951187777139846563417047189337335974805088220623059315503214367961738240607247719173999894018696673050124254532769948633681705310506923865219538078838987041766502051363970433880318380612274262488707135746391908375614317929768219123290762021809135886478328849805224525987181307418680245823412998773429330824509724765663721921474013706418875177021903088126202075439318584065808959762538739709667319195288885954192699477419549912543742078916286779639633687929355453284215873401629995904619682482574106994326988982759944250460919167872383876102756779255837029518197723617766052179840982176336174461498753170429946928878045050396488944126970513850923715947893172664827804478937943773219845690323542648430537192450757149843536772494814470072512281464357303032125286902635586694928860469609479980563538882413284160517483869497358077041565911754599833637982840955355675259736582467674299710688997798195232268998224825630588130681489892568800189045148640021628442786908926563852785658363904000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_20M : ℤ := -21026631825712093666370271989325967893139803944026768778264956683504441238884689776326429414470570901558725504722460683047166306211659737888437319973763185023505128406714316787331785177910540649804467582693407810163457065588841684506333314079251049138769403412295663454960345529004293609259982900318998139914982110669666751712372950025902072763045559256830083521002322189645758540697807132504760806050557800589716595597120257405160204074209071807425576320187014740995343718619337967531640088538244845422049368392688025940940198238418268202042548616517924110983108464232300181315627688424727886703536039134009259466801597822529146856076976381668721676327209289561030969548156519051881982290958096774360877654402083524955201586326632980036999496701467849101395143414240042433264380132186059403948200333090922737338720686339546240799225073021853848236138084232200823322119488096843548519081165081332966066660744817532300299269235797122315135239058829590018716070961414590389049621682093042682817036296620206979172121028568059534667781684132491293286822824876320013211072934520348845159588967171067055247340384257817725067543579050195441613656898200033478942358337780008502157307752847769600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_21P : ℤ := -459125721021660873842950337479183463687007360984752842357159368846269216738531335083379430087615999435871177349395435177456333706758788347649300542340861397793221996680387316471464431765588553438855508208099562034019933849325930334503125654631552823392561816896633918278728828064359699768459542760923154174001250261406215690484105071461040429216919828660069658394059670833757975464357094402521906191137552448091824390450388052002762453027037375764098981662384230599275698019622073749649947349026815389220702747988048089767074567831918205197826861050814620263470916222731214068144699752904657225726284408234128804995788519045591642969802002080717787110188887935710032121922498614183491743421484199328703375609709397034429449670705668211407317719263725358725659146627882699077226337128190159788340299716665064256888987554492455654204494713692212623916207374699433661840719620922061474685046712705332313360644085706455493005808280740728154219624639880926585951833150815282019899606584128077307965285021683132237762119706395134868318363976765523279743353446456068431354027567728098552554812263769772789252575496751934048722984376585557983128178592065947620202236302951397128429908635366195200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_21M : ℤ := 278803158669829805069283369501309579895976466532963629700252125437767237031335508407591984455689957530118739065653648578426793896113690621575019916842391714367056690636740101070485747821375254163665832274967613484493379821311160867230793925019655714732204303129788611369308122333056866614092244074476162462532093827102858806623015506163119709610976635971243813789789896109574494616269918016588956322926784979233183961198039886218067629683915440294549424259664362550378584464823660156405993776534954963666651538281334929638028115935249722108410029554982495571488986175903848929319477686725649638708066661063581486164577085240835813889296970974953263563192724962431887746984614542363591466200422215756983547873500062026975005879947183194559875892477151985110228263955989390553105663542782890400936543754925169940873467103704499867498661680990704637893195949148286517091896016501929174596017636744242981316046499988538927991559868475786386641682620238820445066774798239634687212123140048405917365855342641984597831994678655081783111685350008368858997966586219271918335583203527945679689281358702723542117397414246352087585184277827392013101291594806313033413222713682716590820572137730867200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_22P : ℤ := -2526995948401633694070989876273836996985942812797078163293048648318721502443072792676742820972527578096026936750282938489018900082857171374914555957387962160032771556920526375887695993846567551377722450849275924891137495527597604370970018254346468275657128308231829301336072643197239630087091513345315176114001520700142835371969343498426769994816503532667551038819079205732960393804225115133336715850098793119547726215500133604998755122326215948233634989939895884593079181027097997234500859374952609854607338887235186992793288727750583897330043857191712835318184232567590155518164577865571822991229163501632632135057927066258879942367484734895367425601616568992021007639203251645756393229053279860624977581719025084158554795262501414636203444174439553693410124586284120141657600044095248911265320948287685968832141712808903488461134351104837670237330331848362134201405492658777041148899786130151577347185766695762814520533529491417803040575905859994145843924254400313308052601544091718276961826583905320527339613366938181837997463778151201705687517783537106893506221383201607932438864861982614162212295256540677551374847359473524265694106214891183265987915423461048511805767046668484608000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_22M : ℤ := -1449171208864616801610361797560320483130545978555757685629974303423885901425598372164203327906629825153813300896442783387497205511245514566568563060260383010625645293011054225344227259461514817489594016353984067359562448713778754994090361242681835767334411866446062233357962186360809564649763559315718990443193750219458263207804024927370090280198921363169638668741847706256188626888082304069616047323156247067968263770201872997836410735254559193810707570538794408962777641873840651102255453998135194878032508979801831390107248031017216712283387607267732135081718318360906146302472908946088512911661496762857870468410852926300483933286484494040149078656704260434197814876017813519112132992724084785142778079376890305501266603752268271557867684785229152566215095129368130436890202920382356598151810375655240353936130400627456960831220417796736755547609738208358227183590475937399050461430634051518425333355219682173314518387711466174603682048730653952591646522204642354952462372912998180006438021224119755574098289063186271928913622516608203290121815853707429494499035810754783718847754985412166900937142286310218864283833228986445821391102067848302166659422468072394964280867734175298355200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_23P : ℤ := -45978901822755678394180807244001736516419919745857805324580541550061968832437251714901379899451281963898126701924119210940826253871844149326725351583255824036711065059178712452620800077645597680546116006704128574079809126840178897200396581986471096248633145736120888878552539999887841072380425503154646243810012476768279510342434459789861318845478122423877549722609941646474273166573806195733172342691155002592281492702014736477473781460753868778780793935751361099127830179299601065106804841784295197174594868472437940262754020476735742029992992297327903691162167829797051608018509614365598833897603148016609384583798868721124438390655095448030173754999885949177789481737011146398611842766539981636479513027219099152745039530467703119849798728574628474696862068588705955551269015530694491186265313848036564115722425415413012865005229677016927169072370373739674017108393511273350033825720961014237683853711544567193060981296747381958292495589675301060109380416810925261648545754644993374177102962894963527331640460857753393055153665306495301402780179621077035010946907631218075283224647495634601287598854958241662122885312837495843353682691427886487438155658263091722465858822545290035200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_23M : ℤ := 2049462354842679370721945983385897314789115033116454647314011087729888619891104994756072277601303329594366752713462548943987088393008052060831262566925854756142413988005216878178953446343967996561462328567054359676337349781673736564790726364918351837138385955269146900870419300469955066445317703648216457076625278128361200422539889270342836995962678416644305781496085228637556919437172547895916922184502987678974852737933683773372293049918289404998947208593726166324858586366416207860725895385201696901935570419424769068581163859011290964547953994697325142528471138345509029425655462473251536661982220569682897425242024767470029501423026864601408101865093447429596517439418579639562983478434422889231897566162571312401647418584305426264579179037693616718677727312454176699355318161426643321815561679587178438978684146818316056245707113413423032647234346998754469187720560298828365319819294887412830770845797209901870888566615904683260239043161101184491910331215096795024096496022205618193869772389232508321368083777637798658014199751707458260366429922298744200884829525274098203325273252236233536808829487593896910122091469407156409255907059748218291187618760871064697629210592172153241600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_24P : ℤ := 97116110274110116162496586367393773374343135182901257825195509754412671904389192855738446471064966982331300697065482503064217642349445661443685739894996261020201138679570480993224116561488124930222931558072294029265812346233902533838542446481370283210171655285594294629627173027470613499000441491831430712424520006043982760460146296329574297791151503594733807892047961049622352116432077020384985135690399565036263632045619733925370734399464121911769433360191943432504264668082539468526625013534926814295261079256018057516458717148751042723862049606814806693655311677378162294155890882259577479240703046057732404285500087711246205486510744398255889231600908865268834140874430517741355087677888881292600577022328707408460251097833179768343282060646154669784204326577720109022082126214624359226605243045157034054823316468113866496329009444005056463029044887204966996604988122326509930314271970425755019667217442815660170892130520491360005559661542422698332405824786518736025276009774125913183416627788280212444553270857167031976024577644745554582484734446725749742486407496864743131324402706694583427610813002035871082255583020005478231949631651757267935728684847070746290563937456671948800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_24M : ℤ := 355741207694416838552818760425116937319248985006267047154445139900824670408891297270778431583094229446192325731534038696248773147483751024323742450932196762551102462227707102872520374129568358911330359541187534321524040959628639998991750277224369925175671315617052964767508161282976177903298766544767950412733316696126166653684039355336008141718360053126532477622345446621482859954343275454242247276583929771823356248221534082408058949725124654065259352124370565634781851359145682335106097694361222621934078779701072512978142750374109664169608775298736394401856994025824715091879404440690648466588934892602694476328501824032326802595205204261064184409301382602183078988936190676783308810427668081354260216467459856624827197042941453660561759417764323475579788681075077751735546162701530663775517559896602144303171440272436182788785215677959274075470737036182387420017174874228885908317822931076133046247069769425296888466505896182724089168059179248280416271665960117452795084956577472069979826582586606270671324198371404850606681482630560605454301195789150188101577353068652389283667744747839559000872412914684542575865627180830842478437782977664708619417211849009761927806745616947609600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_25P : ℤ := -769454303548181596998160513328063085813079301827834339082382182314776285891622234818678516037047670035405488009692238709965780684511169150579378576637318372889788553329148107235316653921385550502451810542700313988889841521007770177432490655243622336864916032537708410617561075845065865018326280228328891132821821030002465202287194566385781150569386493909309948379857346098271918313450244066297136446515087497735110102087065168549891267309700817882231504425440603526114329160059809117466897931674980386392165510268189558065177313638305116399611642655915639532802266427726398270619240302389005329228003589055250326153690280865816792908863457059661204124431858640073552050769058095667225387061597178814656475844602399314671650214557924939527958366872416192337201289538320148807652537994750086357844553550087818116809692379180669131720475885089872723809166133800108469857026424489752626745660181383735152949311282167004206380826193438870216362069373230793316200665131381859318505773798274010692529207634983611597842793298241651353290377082965713174195703930602512999037109815730498354169265492976836825088995274620161087976375349047983001104757014329070612853805062071258082349113860843110400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_25M : ℤ := -575693042320467100019112449573183557431421689969557244296688561729446035263875407060470972451179691634690236483349680379538672830102595441240815576172318786335323897668476054720865694988623094361927424153312373182698877506331657313339935421171568519933121096502378648534070411270742011532933080352321515956375896401023657373152915223494575772589455646776129287579284576206298136238087764463521886256751713403037877402586728166951699485543754756145390754982655704124217916658676364283456962482280259551149987621876656873548934503860888499144679616642511297908607064539370758881238959108646624462639765598692616881086206883738036882296601318451621925393267483303828580560849329559274341650877807921820753617797340947859816363316584733518281894897544672169498797557615055381707139804243266718183318136916652076545425518434083079611143521720946410607792776174075306628712267395029089423351625193195959382619927884478501256785938237556085609658300909989443121129905472589902253035373537688106590291370162245930105815322970982770705811255101552733239301776413704311911316826917769676887052875078191029977710380880544497479659850487261940269117410018916040771329787104794839572347772405494579200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_26P : ℤ := 1379691445726097129670073751592219768074912427853298937987443591520655627605020626908562675322836878192488012930174081736753569828687120732089471193912988760781767391447955007290799669765531187353509150263973841617720545277743986393061524354705967921038225334359231593961724797518845436668003622392423856513219576011197373908215500146141049208086263558567302251556846910161925859081994517308676972771183868957066155766391497179517193212392386232770246340588758503562520613785209008756900993792782046780356199820468016754143887947128371272960055771644079354906391757991259435782350706101015766450769160315145670243130368517851975600105804968966412052228585732589059970611041796384102168680543848369568655769230120327844894135631170563579624872293364529126873920145609942351414359673299612660634116815832912999228825710265271148306806154582063174001236120216554196951085787894596393696188050258952790838993183888949643560426888187257044750564705960900079313099858178075738669957174585683261126661431930745366727199527120725516935905615167851923346801216809364487853125592107190471898193729186555015880873851927650640150841631010824735676254547453397602528039134386728698332939436782570700800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_26M : ℤ := -1261900816344240956227389287257540999687876995587613885825216764159084077063495307400342919655018982784388704384705899081084554233140658747715792299965216942088257700715185194584404315301241531111594453763300231651026620862795820393888942929292302188316922760495502173176674467206296631208352986504971872469065645067583037905105147683328206669115128414501968451941743885530491671636767506795714465390084335192495878935529413052397400378387356050979560133255940758365509418172363718014234563471557106603181491509462436938869465312395709817068425720116629282785581719269921647434843708723465112954242413489045124353583962901379303701121944761989271284530145278868602480936635383304153202172112208992808128285162579315257229772921649597452560413531970610382285387862892903109609898967392457058245005532271534263285953909384825984749387154575149155318195455478403703977284119390866772617699617780303941564330089412959571790397140030239889395886119720786184981121731876794039367905461721464290715224537948608057024680475598512813824333733488801218928921790654935834980965123223455758856639957449392090822608022463983884927593364015000284160158882963556067410628009447690893956373559247477145600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_27P : ℤ := -590348307598066221475671645199721949160415625782577790804230908791674833583212127822761364404804475911318776435970748214164618465970049643368522885846772863609313540173258568544486061393096622936838224891428028313896671391776223029655503235953797509299382228936277674796347910591598695931549931417990569496165981531362315648497738580948349322168563656356254557699764276422604387301102047176326471920664664309511298062680478465337144495328814432690001555644205401579063485544763339137086278113635446928643246519449128697427070681338703968503504656073961036565363573842060800315099245295334915783644395069078506807302126581172212231905530578781434102509647674685894282481509275859699827482304838878976054387415042005573047247877079873928776252326582143040550024574781570866115876152531276518244939436733728532039938833907341641126373959558318892389753348560568006669209728662272648907447350973486271945105389541015522448542717439116145939811458645452446546628480674105316638393400584560213732396996870802741135680059262687056422809482366886070092090631622172069562476996251756004378036809433809100347960260528730629040488088546550356040597886054012734034431146705241842425461485864656830464000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_27M : ℤ := -212566372408112682745056188990626572022065004683106010072437708446341349985834303773131124730090599809369153365855783741533052561271501887099424857934737575172621934183804222445153272762445347022458181538916758115535093900361706028697585568928378977441949373983467265826452958852694791804343062015895458151505290415576575086674609074527283311258873888759663384874451811835277837161559221579902843436707310129378895459429430375759806492122738932548549841230897445580628335857325157964136284706100409961283045987425673184069483430646960780102485906253797563586071583736431034757511866806736018066861799974169594025547424582805119066861716765918865775911587566564198205814565510610365582308515703506565091178751876337916453349542610313706721320731703519438387572454210698871162439017380628238488624163641823358519454015177714702589723380729191496811707360342910774850122666602047078096866861796084210849202936990237469555732516830977058675864975930180782144951994429568120355712492754480115523928856124284265313056906020111521546319212309408482643010104132186615028583021259540898675802601461895944148059568947642669224470541351992569646834111460479135972339802418265594866045391094792427929600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_28P : ℤ := 3362479729125156098254362206594528030813795476010437661365598806251917154851015791225655694662993385009208080384168079260745291773038700074046056161260479956091149178063859215745933829506266779272314741910868640893467639399886662121311718300227567596255603868410677091006672923341376054190669184697004354536608045638863613313424224725724991841879937978381545404769158142223431989619623099681651758860576508401174371693832461824410197942449943972624503545070250216228552075508658691987184262336574330460564272325540329501109544728765159323980091629628121427866038213406839194651473859077825880131290744009243672380471609887709886288757415875715611336994878638829174469724939778021623480378056884375700385448936868881558997525000057449707099106236004973649107776800381802696348088155186178670428497744316783666683577282343089385670039293530831445087512491250760371094362613981007026643712731871937231404360877863454310528505299144100537380800049957827094726269369359992362473216248931442894253926451854660437673532135158528527262836245674849957481787881714747091681526700196211443243431875753843755007991791565256434600655934111153863136819671970755556289527748216167436476670971975041024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_28M : ℤ := 1878405030232169444460488353329451591591972180064010115437900349079445686403506995846094547038470765214153217173575427720886200997613256489660467693604685097922561367086757516282200903744415151850495344116291755982409591542230601030731290418190834426338332036788753281090685519845822399867104375826484858350370644815604424271156096991319608233891148826324688532207098854719091802474790373272517454830259837448460165279309891472248998044474117990780576507151910621338097391947987234812843817251987446266836148077470285463992127863054572438457475392430425277935273906365189330911793574076034641227536436768853168447623801160092654197028114519673626560041774396873006228141533576171456266547370106696225642174022477393772071933342549160777030420300936865540036842157405855855590156442332963315710315982314215550341195335306010765966182541966582820361723875581687814358964651457252710961271651246346314561789427502561758224391881376533612504901106034043901727834216082085078704263620403597064777870070395450029689015744448035947049889311570820397586546446078414642141035078402062502376878464939467833422038361925404404493759425248948862686138479985816387987603199016024236729124559359102156800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_29P : ℤ := 3934085793942696650949710677697675143791869633719608861697541477541322570480377070136309734036218767313620518493668538250050660165056474518074217746177688780418360532259223076008395614875470303639049471033350130541726234524352523249091106773018135980944562470548739925992579257693350483021011965166098900699953473293598401218837114540195985566259016259446809431206917220016841897373447882966682790893013223360002483908321523453245762093644845570277082837183514405904154072453208119150246843729931994226153948304990470831395159654925665066333365766207012575782958722286286371137175900118290953055800610708939377351584658795294020168301803747523402809905653290476282791594185750634423571788028272670593002277423881281113930721409067101485161342097873867334561499119027368677347823220127419899537534087501108819004082315005906454975570603601669454797834042278122502396810408770376465033058276891710681451594838579310257923251080337200137376371518598951630916760465551213679037544195428603868323235925577262681222967458649418276733039178171360478215302535759764560358876913882766317686493419153546884431677822740218051350366511167588275993156058611296815384812092022117714964978950595411968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_29M : ℤ := -7284400212336005324711379572349663434377358112571715360360437660469444376983537906039075442792508590751653528023481457757948528936736616903873852201657494719839821389718695926715172952049592718444164308228992634637706851261881649586116551618830411981861544258490806381338049519864914286770327245766294080794174196023333179096807520618617197456705084630078041093521151104221680454515579726091091732493642765850507233912754840710798416419422979898950079892600404635664716143211882763015994350185207708963870971418173202757292074403709789348433744877635575222493588131325292116376496043564706992920994752952282209123527756770765261878056126660378297633248098262278813579702986553043090139579331057292170713374424720847337893356239112437951446991371712731344038019985768601096945244116189402745581951342471857750619284467972647072008887352850822324260667483716310449902062306175252739825789790948986403607533717301901602744355422426020121783370432909555230718093058062855080690264121191516417198642068449076474871535978940686042006814709209633945910941659671387735946733058298472756395777345429690837801493967817457408794847630513453119647246658464530983370361618514286543885990113789660364800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_30P : ℤ := -14192705666524062728413260830011421241894122472790823431043259185287605929665708929978060926914435113659140541697160299209298420096091770230419434587387151768764109778568112602124394265451884733673536096707874640813804401219238076057940168560846687261278623366004367806898779759682495734137403063019838953282059905011374819218643062005966474220645801277845427752512630100496365142606403667152211412315602630886274726536413876150353058118972489347077472026956335437319294075992142811496983504031757656389612051607285488730051606235655514400846090956606875339958847567091872314296786393799616959005469796246505434746960164672310566851875049971178746334057179960574615637323850366932650631508789687692145274241810968760742062291925111006259678626836347659340038376540907686166553364647633649326363975999171739836737914274201158324261392830350795239226906574522193079372053149243415430187067915301076890716723854102290532366436547830995787190203698688302146481409102274288102086404190335730054373732482661351102852938494278146132289946275765569022016540548676518118427031216411174482685065110954552292192713970605922513446243863795571415086064297435842406680520319419850160989250339973418188800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_30M : ℤ := -41773282603820845521588526645611594228590416089438861142189283366616288471150655664706295367667057236460801733238554978404358748063063225531902264234637832080974991569258958847537739365876963203043007028996133460607329843413076432757644957184907340188718999377512748912900708096879864445287416055016193588732651924363909178614955335267367063060248869874559484685437766797130788731449976506723567763896400354721855710398840584833516017259943632832682970822767245308692901931291565542949056571869820341447938347440271798124674877390211252999771889493974450935598285925061452782557616624038731557911156241539067092852781185551689530700199269010810449007759034508692267322479363788043418320593236959718849763010170962044085425589448903040291034204221209570836394773845870254868649454318519597805674068855765661610785551896445910123278607996739411529124057330721448426065913023037404262153409204915535565812043618318436920171539093803563866585124930327841113287638830653293764704570388180082648728825539107591828698795873276043616181294282688290901997400770306261888023924830135426058339798208227375661097308800116949293874273942150639180221965332834906577827484552580167289159076853487920742400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_31P : ℤ := -21993040102708677671017282936596432213512840652476482212199845466558917098660080642627879932503774683651520936818833202724963414288338217463648060801538425050060246391662428198575023404002313629928077030205887375631094441207577075881189938635215419613654926732038748316224544968486350489059207789942753780347855035551987219682361891485241958976380760983431399461022314171461759452945716894104964052125511742125327602986580013012118763292305793552108562603596668037944933799166730040161983033050846346690931483081235442882850408355715138134391561564708235641313443968770124715503669689567970501037416465299096199746990445051374278282728561276097144950161698047976408982767870582497914533381402218092850012802137342050115706952076717529764822910557383040702660367873310836006648920677228264939570637168225554472922390515553592152758611948648636712122145123523578950964199867378965755920860294051432407984442733299866938587790809517307695086577105234510365953486897890405891737710269173379727959721525105846456156393134722529806446786523162581110965223488295924747195346887080639713084756421576143152119584809086435950913745083428304018917155841631202390528886784597420674730904496590605516800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_31M : ℤ := -53943006210207715391352466366255969879804450530478159009069607603200558120148936514486067710780061631101187987417350031106865861073202307066422690960651635851025230835625037839639568826921456134392315888003595791218155372523690149894425024390278923511588595446447424203046562671264053696095029459493089432278665055022975440812354883423986966171291188724382640218188332363813519950195401218651584449590608760092482159945007678875869476294659669697318137265397560082814463628209832363065760679181264251058619142662050877691444536016649966748112332172699397182104571038503900078404327553548893925965025550722106942819639402565849163300257889396436712367887456717648021047087616584499330941768236935181830584439830227800594596648442635303763882505993165518004442449448580277328719475958143057140144490103822334740125338793666136001307579727282429811842332265502873001084561318542970984394738462404638880357556781081394260577495142782872366721384324501079804454361236691627021086905648334855145215105939593984476360083549911974155649204655188521192674095591697092489226404664989236766062258682700539013961182600864339906029600885862126088491554330892888666987801670962973664745228167192091033600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_32P : ℤ := 58247279112824457502844883806778195654658827871327752208396740104511009952632133992432813167384648510561308294836333050529669816578783486981616394743676445826250515711739070920888163219402259736412612040753932928668046370346857879777974324420952099137479705355189710591704532584983196683283963310392394372034948716433983967613268018173449654883874756040593423650135102034000273090059064674966745724355945569761287421771293119521891858441328261403153183166913600161643237089467924413372673899103141642832061596272513687016925030151558807587554286146063161006223385538909084654319860599338843795056876220161051875474541651739594797807157000736240019908266435091689926451454684668739158351428247197464869894465539263282278483634736040724550011324549865220860659923689111412106532735152943164938668346464582261840079958189129570091993061126499311984418284155474092825441936647078439156581608965956553005899801708783754675698001888886686404445029047257150379712118769758622572303865842876849552562242344331939226342266993094384152742182308188785407256051858083582820545337849381395924872000654807308895135300011570048645584367927256954587592168717393518022661524604632421906293091062094233600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_32M : ℤ := -58970731259456622029663277915389043881256206471440988702580113117814748840171528440209210442140767210405060202265955097818368846886059912059498473041160736428316646561393656439754139092041906951134224655846265370224588966013300915368756644337075689285146159217890569540495275314300589316873510023244511372974675249952792070851036322855897840070551572524889132188446112923666939675278300922346388739311670906378771998201093616478599693044423533635007007683581463940229590664308087708208367886443625560378343145436436499827304658002382660344936365754838793535672454845245977862732279027960011745208505830440700127038073333892964397050847905985667038168749101037943848704977806593856489243590112237164157612461554316765114430120807460850586547399594112827748696339968695213418471113642302783954179945800889103620460385810688513679254810874671473547463490424423909174190475814714205553135179999561955269380295789008523855114241804683943862092457170634171657394163289482250661694413789142981327445243568921808354550085326368297180224465731268771402991568396052588990505469006386220818402869528377220156552260370396918790234207568678544449812140389494375430147980333620818505098851329769472000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_33P : ℤ := -7555056177479609771741002988618472442186572835632065490073828614800447826658038108725913703801695066468829547355746087658659078259218732120206110226773389775064090544599115742794968069916307318266942292481264749876308813941760460895086508592301857406976741329242133233331289293091187758181049136084115838597843206101990324903404984676218764322387936910632833238248594005132106542741583012900234530862140619386687791239723773786397271974217141156845499264210079024511983329412745854875507367175869051535255130988627092732195104940034675529321105207218767826481156146346401207903561760119468324425262276253194050748045207665087918299796591174279825893463847646040773887897932043655760415414869537756245640187262543162418097968022351839985100174042247261788794622242838413943453361313409173275197922395779906805016780525385220270310490646171130958279796326249292044362750770481211800707070356856134153653121274059899168698181812839986644646020961481554695585184118787771472045830333336981047113773817950648988981441826364157035426340720061783948483338297335185154073060926535136582047491423443354501952228291183466365509593743592436318760132299950284022045140883902057851622871299155558400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_33M : ℤ := 20500517862323103535045041106275832906015345555894496681175467293635713057410451499257859467246290485377497761033527406654824828193342524892248957948770984821614185211884148537756350981537792428677111390810879351418651765163994279791091508697841870328454537169350154652799521573517793552916409379712634300048942373535589892136614515098996830256849345912145053486446145985634145833661869235124420371220280573626501201322755339755416361328124288540855855163527563673176217668463249736767932540777667640927517880029699451911385780334026312111341782908337147883382681193483991801664263157253194165343196826481009942203816852655313641955052616854166067956239631288020009929926742003889197044862367970935573832465834314494944016440530822301141989305228145867857051955725517401407739548470801139156916150614091611490579604403760731880921813200228434139593011141963166952477958406756727078569658963233784945892112588141309430141172585209145926230309771602787950504082921448785435421871538128959490544497720110070285120783376516524393030799990095987686196037161255357534855656578544137915573752472893447009075410733423479511729383565962370613774036673760801123646306252806405855163751817071820800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_34P : ℤ := 82212602761904911519924797630838774498864672371695482274318226248591760491241704428782113010857914654316505371274545451736761908701114429936167748836389679198471165458057680645001636833690926493237193389946837264223858606282476324750079595021820262083657575373825827161062013221719515503829900925202578249045729960760642312841972173411590294757223034479027811485522165067493525382655113481868228245038936900736878997805288496716439645607149709732314413876971358879925739878686931620470384520163904465563490642790911166049132002973355288087599837242841688282356903626746193837499704628480120535983989447104208033170422227104044971523232748770525470701813420676506882931704990576540311558880876484047067354978561103683881998958569379947957289645967741142045020461811076889683650106831223813792085201262283457137658133633925146990416478040544851172550931533259762627365554139489247208811141827786808702948181470264280246245797995252475335022263615053306881721965512916082479271129151957053031170152865555707956527999592937270374867488414869541340342824792909231115082686598813090957638405127316801560957342664896152493649578865913923011480806146182663092740548174252296944864268727720345600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_34M : ℤ := 90322107700279665033464108620165068844200382748335513924334252136902589953636315370498241434045245048213520082179271908937684326465869392961985787231588166902089365649690808228378502937610627047599117445995586442998084915130844439031955396426856211832714469909087864187638341827096233300608986345114209671268591672691275609935629452956911772674834109858743179332327538348052292216577787476253621379260005139635868734269453422708207532386282409249559774269552099808010782262976582848838628001311280327037522824264518605734418773975609137772814297221643290592177325460855080805412870003260726109932507118906367251812399692953539400584134375152632044686069823872065385955806229610269482644501275392518219940066405228842177524069304016916922057410174596270183758846715508853106617214091006900063755860685106519140811414884092083320971283509154074634134631532203083212337544707382270929385864453868678138966662628684177317129407287875652495355565841843657603819948939797400489920360426378856883909795542630759651393224468502100562632386257780992113836970246820242286497617136705042417965832105502791999414458574454699144450854905046477868114411633814730125474855849486833949657486368073318400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_35P : ℤ := -218671726932942175883895597349823809799640474904590784366017002944198746001773471567881065613667924639496386874511787442177237312470123743110809496795754340861289520903925046130601370790613662301947454730947132035408891852099562490140725969032261992368251325172641830953645617496696100917568251910647417977359134977725874915821553637860493550576952533047306282300078166980199754891389051133890517926840326372932444138725208710576968357460624262007775613782482432387657477319173293250043802767543422344701864433097971712150141493529856395602169793649984095382398598432520855342580063607533277378324255892312471516881774025556508264627917278080300081643210584002206313665904074636438086207975433992836464078051583387818903925127780739124168699013733703206293881148337710578320083231532868238332872248896842473347369416849810736542977099764355161041425951837189697246618706336860338463485888503239574422777771900963431942986181261279862359151684547285367788263186554538316513733280851004015858467390112704385619533222408420395785751249839846848461898741363007427384659634685119142720070550941244388659098980534578101497901088667287355047526337067533386344188656828002565584541293423362048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_35M : ℤ := -554637256572157369915362746760690472016680577026209520008333970905117512664510731468632159473915932025285685523260093293076848917941006361214903282375314597550413671943617788457303355614189560444671484760737422192721599758280408083821045344888849777577125977498864423985267902951096228743525127110403217748856009451136860764295899872686938742418918519473919534683021743372451938581625484525002115014517795080782744199740917849967726613041105129707089176067798391668093410527673539424634741898150214912565814914646561417344668876541989515834249945511283133373819851844795506501040106491980634265080415029703859787835760029606297708790745502598503492405703599318085511608984976505746212678123425562263801696733473157302947876708780136041464031469293059113146969952937442932219599856731764695321251178801064851142343360967240652448776628562270347778425267133698690279096164424178816602335272667360436648641010516597644730778459182977533854642626519055769468683324515074562954158718231566496453619675794524264403600246158210592643134377128209179644851856255831843306542001425360046908592952720120215217249983882119902739920322265043706167288009863009141231047702851056398018338667354705100800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_36P : ℤ := -76533358988840583721011428342891306193730409826504025503413787377943597920238394271289800710607511446356995769343028678309165085321165591067197283339620682360041719528064437564845479163309202585026154048659354093154442098902351898802743329758583896220291741206696539096307235459812557034446601846281759200161045972284354842044614956794278112875807149823648640609600887898240901273218862193984795773412755201840761201977078102900218907975903012297548462763330884123330537546106113553256549859588309461651151297826028573468584246287699972641476805836116757786716852679873867106421467357168454334228006119418765579827140345088134198148815671169934654098218902016428280393145993786385289059905354150579580074576612449029890655072495548168833416838222294238599362525287166450689591720388837663814660542320542861129736733592807553269614904582947560922046393209839419871136361419554970480025191169245374351003449770575025033385969731941161615140601463779832711081181972008993138319027768566340344209069366609418921428312149348244901271455865918114870945973053851864106137196727108092092544645819102004914841062161732238036458576119512258303777730503288452817516411962807871569634467916650905600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_36M : ℤ := 724983525044031308104342489742240889371140694778773241939093571777253167070045442367618902906170549552575641529925566509922552343095067963576100951502577161217326883551976913035114192439422152012559495279367121123851202737140448884505918885875743939695975127572090087103066872755351776099622464337477384945468984147051132602447397333501807761484730705017763943531717948955907814105674493407511701258619865270454863705477573675731641996918192162026905114911929222355271909075743716533045617160666592735820971880178259555195310272128546400179468067582250050896469005557860311744082462324121079490625563867400693181676184282894666450256425542596673366729146401522443934196177220535291050050929440424631540610693032479123118731930449525690598767434082320729215137295382211532090212049096112802206610431935947524314884289468135831798020195561568162378822197043498305419418512010369987287216270680550381607182752373027218178578739041031776808647320547941237272411787389342519484227135815546816850111662046421681195678625915711023683165421253210103970642046922467421344519425918459353650295547054813964269495069039549302642156742406772580236904801442178377487842682582231358516787922569737011200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_37P : ℤ := -311252442278588095290140630455017638936305846512081798352299731888182327707356544943850262161684903566186584249186505170157901291439613011884967232535120699913638469887074693343977148577918679862724025264044018794164878464647674135294104914965844230959970362195085794207847589211408643389380834787551069171311452962319637258332769010282452350452747381640680132760540818974513370200065156401060924688620783624749189391997804448790896900973636570648250774949397648528207754616544365279496147551752924859009084733365741281465153286060330335878781523777992255808711981506396530418284261654332622690694572033801695257410883100878111532913045587056126336007665201078320444138417310062260334580578390708327585142219425342439676745640800686972977134842775494014844359199074920299412536444288395961766799400753551175568140892711447047939550687254980412654942284604308690419162381269366138011919135492922889364411974112879911041338434565990957645209074264442464846339945204148502789279282464868446571959384153028883132826785683972987531309166785583844382806081914661905241072070898433157953725099025227157033173972418142258687765268397041463509076778799520371289211770779115129723846704704258048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_37M : ℤ := 813660392259472355517796591714647760639961663782403374749049585564366945550202692503707818835957082986812541918394036800492941890416600703876327826850555845897435926984921534867274114016052236238788775917073666132406393297873915328370112720672296405341313679653010898405108989332345359750957934435066419002466782604323368123549928845077918587166935391045784642898607643830384353500717908772367334220046830068348256110850814541807561996386342086372709310327346775183287003143388953317975674026537246770250534853196617374449356352438449769634580503903691672605361909094829049426438123105015249012605569209224022360434830559447610235348870896187858627806417575601765784647404918739683942734741226533795353961018585256910409077892587960973274507329978091988664320371643494054335123769788624828872582117581388380670612641105291264729246813634444344459761592087216212060662333345305789883786673971357098791743562351701806962969058900925234704835337173212134068034679667507353700242470129680820605868796169126230693030602873409550075237285545974663922057329066619210022437532970759094121332500970701368844977122578805760994169223356037796630088308007928985588729450056744119473462892918158131200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_38P : ℤ := -21815005741059800531521524866167112515748595022285560441097390863198072458073530522279705428665821781185491895738523572957816599344680327931030427494675857724595498142054317540987498763631943703992819513544066836463815339652552079218492965685884069470548331497856654298690386097610546322655882811831783463684205729008493306358837956214744483685513015387927809743501860515995146331332420260341272912052650893604870198123365171228887325711618633816355768953510594486393577772390301371289544522901898558660382052789491890928119812430719042870173276534455894097909697951733806729073860937341298787527485188643313426478077303462964309996602996422015593140423577125680257914751740002663093708828158212504688388412872394719806613152670514052116746098822944062059522531371599943649944070597108980119716063079011636562302551145955604504423094844936036935957195879636722133562290790329415260445812546233108535502117666658423797020782333120772353048515976349404105638544303260842487687655748225498622809503183300822413823262126846077205964484882019294595252623735683550995707203204543171645780022466506232622352099580754003954178988516981848463098380460730718491883465439676124498401683777688646451200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_38M : ℤ := -136430237810485711178215108949588981033030748785919709841104174587993227480715426622876615093255007442999819424766457133084303346789269625741610062058243148158687862225126415271724093196523560717623547478976507431950992455730746901777451337356677664060007019645428314696584763069650629576325546821975675651231541193070858534061499141015874306176853690173492328781106053736088718513998064580792321813266002067929254907668429068886235698858860381646901889878361769405353340232863464105067587135045338103070239172219695001600865687936492905890478000040230600363432843716792454884183009475702102900186339184062827183183307377156472078212986284105323198158218131640003244850582392617762980184965355673079915838426454614162087154753138314875179629546919308295405860181000015926882666995688170379536310827749811819839784831207599653069174438572532077826241905854960670281057286593272187366569896012053437371970954272778995694404895873403419329158929177837481008659764833169428290231511684477206708412054008702396886200898325511510871189602899145128674802807711171283063323584185119560850448575459788340527592712452266647712711439488778419493056621159667785531807024649902989269989340725093020467200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_39P : ℤ := -25061364147097534428069699001771948822315489816752065688586978648318916613453487415702489978763071829472948680300417014196693185698141806023276967597771071337165932048352591770803029714666016733729321179616470701722743245245672789145086856538101069655944309701490592782672521344669408787938343194338723654180892954486007689490224788014286068057475877131158179400327293652804382618235000422933409273808475911202294145201167345388367947208443719596426019218964531797529457444796280007498528209606282074500144785147977797289942509963218399493196527244128362173816629629070982597575991328987304231931061911219625009945893418515908849786268287792787998946422793933367858262470833921700225949290208475546933486896792628448889096474395221453320176874482443058694769428203742765878840778206516507714679992971883849493689704933854324027594885705502568599093611788275909655340283589428798493849305863625795350636393610740365263469068645686478301555867082884186510627972411880745413593256529651882923944425342244209433420707029454807034568811121775455570911824640596907717322527713676542980686720909560146171477865956756377667864004200804730789972552762462914326347870082664006798942759834974001561600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_39M : ℤ := -62640119716444868547594245320142049769823780853932481231061048727382633101560223437821373508921749207790726372137886221606005047042095754371650746238457790794312937025611370148170898673177108936489507216738013412019573380600515189813872100715655232335643871833758905138258883894754595005260378084220569366243517480193358926714130329795437246450328258353743235849121633495733865610932902715195007133398876145195083811643969434924950401943229106345679685235306193562328292681211560589172587553272074937375440803121028399611550620643657248731442124344845662212539598202730770368849029832728226658931962997108307075429556081463241309560727474577770044760188361513798628143093263991674795116654146746333530430737195952527582418800463116415121838421276168919503706935212889324903228654851982829511771966010582229518417892066222873489370383875571164952585633475236965445728121347006154980349147110269481778178781344568867081718822808737564204906507682565931268454939061264093965385073119402552036403317233322414271638509776293230253966736368395453585534369983491067673114595615943451422404254025683106239736092195496740094603059870272712506216246994483512668325773892601015270129239307768456806400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_40P : ℤ := -83890300329356939315125275897107033337531377050049193101989650090153620892895322197901776323182575767731188488795661067209739666830564335543586744985471102697964633881227885778199913919192433170512626829217295255496286307307502873928492915798292777215682372662479055543967431454930605689169978689731161349710348187514870474959293615696130154641392142263001129695492458088003443986856677592707337154427873053185709433116163930237394926238260596369687840915220246759725754700098658159764670571570506170018879312299660336944153614335289016733916524396714716392008507647879148803131716227999439543703481199862562355253929496845038556317712724399698502315231572573454186558130661830843112793905785607175599503080420614644151056893531512711131719885334274012853101362290994101786221436636049591329565384933350920574332674958962973043755028407579535061237320851787094149845117421673484970229372670422374012230224934552461962342487798023869539697591810264464631515765766865388891685529092733381054135285424156743815211451188351811128985576678046615746907698444964530584908299589124266414186674022198054928673080055881095328944280458471808266461845286204616714239971867090559317835235424678707200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_40M : ℤ := -373229726982539487479674875387219390705512952420937719199403239153261924116550900152870481770992534082416065950191629631142883935193926121618373946642786862818548056494586789876490961907507978762196451091366238543882708532857538189920675408535453929777825829595467926554634679320305798929947799390996839909922400846334190161291896857525289854513737762952511497873352673213318674106513245023693221495195314836079703337697666510719389725750971867534042552167182831312489316089128933774646881140110282315107530024659718560838254346145635324211440736216343936322250394943989963295690719654993903254713236371414135874087916539579382523612777362208648776476926268729007755655637733386326935894280202442597271118320177880150375465069958623815830035166736316682189583055100169427448346417289669066484321564541820757691058282154766990537772830036723768330218902070020731597265940696993477970014653347540816748676507414023699790836560074739285840214482731035774532007957006086150716547658563187903721672110682634108211237284821604458801406195796873267055698073155133730136118824996716841303712996901920820095964673179033393581647045775919276899257323908841637931028785627848455213268950917631180800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_41P : ℤ := 480944351637881721196195740781527115542353578839849884808046343532676538438338967679788693813263575738012161749033194663052202479075059821832190531583931922574659822569024945820552123219324233626566219759388778324050442062881434493280631583711092237877072720963194240529780623781062466981618167668655307886214989702021616120914009941227470398306293171683862410816082378032183213896878204137016368544071333110133087731380989969057825377409345628996767568713707316343270302606569067590871599506335240268082765061136278202556172910185321659354680672266152173283621985420160758680466732779012699098823556506333137044803320733659619956293186789896391294823750397208599322975809392329997791162875730159241818080361943100302725206893035072345357733900951897029706108540903377068795766161432884488258934854611417587829778991414650066874282551914399845056692590686712514166874475023231357377162383241573275079835185452023304944511789565896198888716580769736769682440681503599913261385798869138059433637900111634785459146713034461105113471268680945978754483291563325036229706913746378135923438877802434291388140157391612987624768108446652506882430580773801112559335029434053334670358180913165107200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_41M : ℤ := 291284289494840224239327591312455318114874115773704731770669078163070583828744318327895904184082600499390577574445868988689005398317970951040378792637985610640981334190655100459751665189241429401384234102694107981098807088261095581131672784810698538240412642559429109312713698292804607334666677057473359747602387057383259015369942894922137824141753376830594363592092030233267130733165885986557738704893023417946887490466042202497662214689008487638265896999528252182743962659262940524223959884288626816352015025863767681466231115024720372192949719972157288900923690605734282508596209810372466515042573945070897912484138272430994976203306565659767892764846826083855283078985441708361603094624145741325532292328417081161065990197512186605557016106599855871639484171499595529143432991822728840927290604691799502400582534302589658572780013746417861937883851483010298032951329001883418969593034077462517068508797182540084147749265190686542122678804767298670265391116864015482932816935557304061439570388531746663824648581239088702916748439231445664302399846070926378808586253869627199063069909481407373735749031118961177065010838776815725796461343929259410477465977331891418083566445179122483200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_42P : ℤ := -1327717334424228852491473363822975835559047290297064129591017651640317689052937386583846206399573867445075019429957122941461070485694333800815274409435825896759426614043377638045328813803294480446706248439192919174678553502357972026643855898996533915259775398992352792688812651023201966467819028665882833537193190571495141153788937384684998619541534829437905362867600198405857379535271949807002513483857400953531556076752548842158106142441956763051024478660563982369255835749363268140206284870960991437929067904692897047888697173151107177030665298301147999096523669066092489036121347651304225762100100466109386368562866328667842665327061083486451336780299884412884344977796478315446065196516291573564609686082073194498994955573162168866950353245510629126688264545119792904207525182713311744181995588529947957147537736413464441303396651961322879253239430646035910899895176334952882462580508054402954721231583770142054095734219122058374138740031916411038478214797940393276597914858494339632295208246713804268008298524089240976012184691254019449760379307403940807446395212516960345537882484011105309443670601317248511368481875241258246315058308754116802076798081940927997994556775834478182400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_42M : ℤ := -1400970389342332445302584612456082665640964793781721064632066468459763097187635133586734613630377781149217032685339281859342369086910886755794946521346938697754335880461103660972023165631070195969070038659804322049971796114531785377671769311497209552528616801629080581614179442185277642962199424421085408632738479046946777022969366078332579309716642531593696008272021067224452450210067149145749109989995890124986420655034688412068414144553552569583842333971584043021385174240634725544330156902289226649085815107674380915926541555722525150370573998229648121082578576251019195820145197525391860173847257856028940657650745031293709904810914648176574089012732286783303076939310375751783618521480790003384973267259472988792929254582243034376541511974242411525685060942556232921057261264198791299746660127182843438085015749594888344858974731092231134056320956833667491422433053030676625839892907035647461313983249697025933206875006471883516204414184979148448925807459591951086127601955674925447001835038073623240874075134602855324447759278817966236158377577329599843850600417807931515888172224652252256596986200093649577910493512841762729068926685694727421540784565268228645757632827158324838400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_43P : ℤ := -11427229802463310128040484506882342629331315753067166779849555379904211707718283281534162681782181516641888346081729910453065566475903633286398605300888872603852620237759551575561036205165860168950600476285239177537492825819249854702911328320027473762963787040026223202210133204053236057596392908656578979059800513627832878094207701145592740754624571128329009033609609262250807492325607618728134313753333479797567819550135963815995110720753358588570239092651437035181162715454621506900910240957862439033174848316789838906023389304913038075075178047751800972435473146926838162166272875191379351601587341779607408247847610822718019189272474507682623177486133401239559031694980328180114422498133589802600277161013294446265534242959555831277198298558787079616065746717042104843432169579781059090548965944890248711735594476497782455295370971440922282851261919332695612636124238373249159254189409673878118985595559963898795342906029902378582401771256134226648071795331268503704128593521874978520550693597364357117303539760135911713064198706729983611251651352573737164508879424457004270488082996713046211743243288145387364467684740110606822202776683509660929666991183201429591049418726451865190400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_43M : ℤ := 2876125174818907989661434374852276209243111586242236571514679830385194396478122671286265002105009177670493643904670050804845406334594646994788287565772000764197344413373116360177122247862020935632926554594435471467288534955642587117540519643811758435398602606373583487162483240063402332284895204973418354346003082722851582621062821131438469095945712596168095854360021560951894652695852433042596452513418535513028296910254798730853640279012042488304313262489299726507137409569885160729452520985827212629182742694803436653600747462289506555028292524696681542648936934497151389575668472460778657193048325698006875619537955074888280527365640263111234094578909728705071069755644769812059980822805359262281687417903911850776380368135577280027169096896157862833378533698740018881918695762962859963514549522831336456549477803826578453478551223590695625312660931795420739019546236465117361828959351197795330273949658339524779032060618386219294953615905034311703031456833199344349512667166175871455379995929403958435906576136140089945839054831579738474530363461795703415206484267570295528285332230395641616110002946024743653682855744974727595732975886262675337755028533372046078834418404562252595200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_44P : ℤ := -1540470993061335704532756082747578332671260585552605040800039678979896744361469719757921315949090598919279881162018533196022511394440754746677682203020698879803369820156806859324207672971368142781472223133082807492036625946916074828559186158047518711272520361652412522498901308821227075163270457504528389656890176141937690280907824840625556323618637082825885418571963160569758424736130826774666621551970148326874700571579947942953222804811088820812019283791194093115849073651836598419999310954234658400885609838711085929622486681537233749551739982055555228948365983368427326437242006078065924821513343086915070686311236468927812731112906589078378734276693711893402676286228493187141913986091245755458851378555060929675100885846918479859600502477571351930321096880585397884131150461213969856343849467024036761225691742374761041238769833889429753202116517738103085686286223521449285677415730243099051342893939224272550757853485734341102401746762799616727033585142179776687540627075144662503217928820823347006064223452204869276309668182803182792331203712346538828730909989470704282529361156078466419764053486625786819952645502415423794774935563012674908544423363718695602430474028384151142400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_44M : ℤ := 3737156808746924776277532051246486626316360216831468251641694292901190256975221808339271478267246112179705812014286571248274532503595395021175780358793667923657512345660561680910501622917814714723271259328036391727332300115523160942459901069730228977086893107081233674802947837953863235470805121005693518142603137132022667771177370725125615098272187781555033697522892287839791011046750935447778261492075317161963926300988161549125627143159817055203761866708207836295496478559735607790204778225431285765649194941958968966859490310063924150385006946212995383120207845093162867725826094990321810051845519105999640776394727139156994867693140434370513711948780179976060568214157983021697584886054859413418814507157713638798530619112473173311677374132181661846385914651798525288544341416724147516227274779180099138039885429024536655135080771237641575966421015399325548999531052366660112431379048001604503394802932447809957464675198445673782865928567100810878520755095746836644828423427578080722374627874509334568826851234456900193484634236903287713954818251539980328821507480281101023717933268519399851615964681249080544008205902655805258303519192456540077979172004504658996410063326020842291200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_45P : ℤ := 2381214440711134975310993079555774711102078870508852273063159137721868532703107039068509226981478220710540239183053005396606918703413338722543750901209484312967521671039350347874523046997353849248379183839291669556233321595344815116287713795585234987341886367939660770435265766893579934766488183499356736197026899866439838662768289647997412328611293441950464061903887692511977637860323266673270150346638646744385359188293511124997649192430557794026576013140004771279047560304028871140117325862379732929948173449768404531619545241142427674774286372595151864637620331313949171093552275550018561602892548281702582222710521950036170284599218798863341773057773672062507216558939430530456799320614805474844801546818509471184287569952551893700957469428301275532547985520294959148921879654324581125571089458910955740235977472965567225814956762860640514648327314720463657527290321968709121357280161541817338641203631919262428134222876608755883598458154441068236928299511613956243765895617561151532484337670803280591941029715962277467389021642668862861083968697262374092153515962072838208549958029746266481692704805472461481792261731646192678114895030316874725217016194482849447647856545396424704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_45M : ℤ := 1240906354111351259112250811721491015904635345897981372564336370216489940726625957546432224795063234293319060355273972983624271207938313784924483938587197166498862230083463759958689045931216799356088356967542998059749574582888606956380622678123537231060760209427946909221566149906355720901622973776914694472889438940199875839447165311990740692659200375927268153572729266320647360585625326790268442671717453479830084397544730816912763910876414334208214077450005144543262512781946901323331735817583981583239268638549040162781429828306916520849630933603839819763576686190773338638072691635183648525793996632555461647979401745610942670372970631120488915933732592061763017948586641529368169350433978015267654728810156665862479114197043684805095636691855193543647011017588151348124261239955328317008034534572990736666700170040571252451931087301451426227282153094623326033065569182547272897277484018666120512372608767586492964043583639078910609120215245378829900979598207792652002240018451810865249318023392905068986708377789285035077388124050780830976908629177786193526277678549383732837411193149061159331525519689940107121867271795208187858339359932074887566757748885369932237807932514762752000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_46P : ℤ := 155863967908427556934393857686082181490869866392510046048810252348823227099187873181891286346588505291840443156267095885594401067293562223335498528544222546096676949397824739848333187470692675234267805251880572774842918669237819153802635573638449821046512251624126683686947193200502510186276104742777666761783093290157712307087795940398860555340247215301576128986563860930856691645280228902745966557072223730959705914162017919251343562255711608391019684709173319751547160023966661243671049099806286178791863018213562072945543351615398648423096506609201950938797854222739760157078868572940243907828637043570934196503348964410806215159988985850185306584922936491668963943728864925773859899152194613293958509681776721624544997321299807231331358457892514194533194781956765169598129619885125774796173267967929056057850059809891646969536591694285290889287338521034952180769062973064363523627096636523965425346667468485071224466802087684306313446823792990863221478304909486171954029393096191105127337174357435571715696562626871740291517022488614887239892441894364896407941278740329192118580491545846910775186887900485012060417803795615936377100450572844204396553584465808823371326304420049715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_46M : ℤ := 3765240922494120971592771992822049943230091974990929131661111724391310964161746874303320793643945166902441602319689824969922581697572571558336344597538120799471167712876330734406239270794592504534598027313438532831162489653442568466217331012767279439634773910176312137343451722539320678335096637711751142895323137215806381238281507195495758953862483397967075824209487819477343080141808769121133907582024566829982460757807039785373731369026080670073106487070950881563341633392086914116514185615872488541557436307296621908024075314155423597498587935714298067965916032790539243229334574341561148629302938002452828503807410804401053591542009640000955760074983098678891203785097211207922508710485821281447290631606896428071713076958788086663287399900325636774624611230590367128410127167051350975733392365104890828707045856539227972241729332138122718689351407719057011115919459652201619046235239858398457066921087189766601638693208785730412957774055978022348017992888537847722936154168277175512803097606882649263228581636241334269877347035604190183370104151764363379136809978704073326601474826538063604858999747190492439437557392144598398713365229380485737121947813548236821404155078953559654400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_47P : ℤ := -170890383100678756452177823404192638673093882857338903165700500810293849560726120921339481275527377451201943839139478649067208332026900476729613868613977023680028155837690880348404192265727835236786732665606602958926125361257807997033306896015971375119616299729465201692328851927402346599310592172693114809037789251228687138191840186905953376638352361195652069717857410405976605441825841913612171980188102098228750027179982476981878617230225334750453685309617495491816809872127432061878767534231447990833072073637300473472051152706540938837981020475430979136050728893299811669036003053909917322596433997408290309427017616021117743820426206816872917787442203988774312791624358809621133608158020234266936934352629736092056501383722644925460516411878379560231345575866450826005726222423945986612564136778205656574772421052897066093171921215611309953744897935740434163939048219075926391788883830811866486131494614302278334825772325152609047459023828293957333063922509602660683461974013239790467034090974395051946666046592997358806253406327205928225201198086903828324792926092024752458289508217492430284925041029539767607420972612524037692824423781672392812021206089687946005299275364931993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_47M : ℤ := -4420910825354033041697316077094769420710912084949575516935123820628699372409628848971533571074073518508207821162122831059334314190463397710277102648538129514596916843731993821923704135702892740831259064413462650894060813691042016641895128693260359341967062802607160230508949319464650250814049276068819863637206442977415017289917825436929599432647625715842907251265324851706495562189680087695334588309858218392283656075240987075529083803522103997775860666854617345808343443649271841246388694144483585369774254008219153146505707307620208491623741760116428995015579754322396010236695771109747917243078020479459831405623797985222392868072232140606032941736217838409565247640883024165001264784200003451981905147569206107619750931314084120463710752532779410595325490948148564228397102056042592580556783273570745546026617147646972687418105257439616787840611090226662825079119558682693539941948340659392537443695934518636617510485649764570220405538968708934023311218905622270086637157089178216945393965832521485945915819855932666948579305354427781434777607554860328404975598087247184776534530781118984960457734555872912583992708169304810762921401633649866553680395945506214081615170671288831180800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_48P : ℤ := 11389340105741072256665656186114713841435456777984172063923898262558221245450672645681326669563439352930500216110336893612084099063057693393376349837111559641677339769962138024042253591013300324746590201721827267044012097070567741151516439506653089990169407147207616141622602366009880568404946686566431905530309503209213947864199984354555863071199703849569050315248600838412795530954054016980417934612996412002746653688034446987833102412720658479110376181247775926554174907047764714250854761752151598807479314100935584566392490851790990632276034508642624761403341678100057988617235130719350114855459468691325528189425228946218595715342391997668510979068591528592151419516596786264493025138795506074403413640719033759392978184822912473961515214487221638741339760101167468471184038710371541720669903391440148965569027422813308655238045460383869865000405259468520051721505498077204499342083621661091375419861557167547881845183979637887806594602834776090033439257376902178889788661241286210769523836015377376586456106867308351300376938661485907621291341377203596344089539321146747733325265296153704030812519002667835512878513279045896948078288675074221009667002677171857538514870841271910400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_48M : ℤ := 285948235327520383239652519895335210987705194502715472328960185445633180982723139550204858271665194393701659240531068252655280657097039018176983641717921259602939448848720713614187401634082858082285855554789027140261365627136010675921134290808572704460959072644556073408851088134758688635552069696935279125120851677298539934260584837085718027754223178242941126282154362035640620239778493203613229578868212179974789251573195442857011369580590057827495798506053185179043358969725630199044528897002500724605757292203703335540608275661631586354166513804043956220275478595566148708092200550141287551746624343205452074310969006164075829527769873514424308018189328565834659326689126004000789072696132510727704865102908375715981972136946386337958755980878875358689426427281961497558900842357161283478661339992424746340813958014939987691239601314887874171571594355183580656600919565683228680966336888909251759570143304379276956260107336368115455990720170975690253411426824198979499596789386008594520507734129351637936505961214769571684460905852530075020144084264952677787421489081179335322677902029506658226724563618780745080477712089759192257422438801052083134786790565872954764488967298691891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_49P : ℤ := -360714977058438549224510011714907524691912278966045059889288832804139802362428844067554530891901559780052956380924366675793939072396992721344645605194891349382718875434949351808139681122632384749404956190334815813644640438367726024515146339309178091416976349774931546614961448802314069569558815948392403751339200648278991689283678462440616973996654841907453551498715123789547972924567121522565512424986175156476945421588122903468481654758329007651694881235748199914030409321625307465548285133030797647619433478233477643309714090566544568710756321269810762908532047762495700866070111813178401347412525252471557584665214513735870808051788849112316285054810838083649371549548763219749570949789484390996124877944196039804591225511840161426328991929501617591151965945930212319191515514183861870902813795501447772491598839475347771115924270683347147297332862387473806179723256967229015443130747957765875338726751403675647485417976604151037325399350654989400394079063073121967318177662902450008796761298243472950862784592229265782299430346360059991489477152801112448733721619984332480323598285292174830432365409689024177104643143971481114550692989615653546847449884796861638880442753923153920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_49M : ℤ := 339357938257845255072969590933675881803846656935140176186554104416849024653967738239154863200953946071267784342061516398965720768562421101635903133869875391828500180697547374166586350037871680483725070099144573401402511352771864758628980168030207945104879381051901687481627627332263522205552842054786799963724074765379138402980591479652445796145014950694109993687555369626162685481464712930415500891515889340660930050265614958352569343323705364700602121959956139230790611879860766755550069096199148370927961839536962228890328538441563777812039026825861277053576328418875781317447768918679777729579509938010165235090807056032412078211413667442689030930147835928930699377836562434537401412919184300408462981273220565790138031996617769690069526057020768374932545155565716821235503082893128709679517449705302874568629679523545233108987758980295706955741606706451028626366976323148552730796063118488214395672794217688125650794624979589817325388561288889638235237933065303664260381719620212394676236629675474311110562900203645022219107666736788329413010066163725454203380011931696556894048051136883713712352159722114185498236458752512748202801700230739900925120520743610329345300688149256601600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_50P : ℤ := 532837453050403340641455499805485919431947410812237199982802000319311141680639236170696680748267556486728730550551854515762564005051853146204367528326326181904258185882243421405216366667998596174162463800302251771572825422282251295165517633829920006139957557353668700146662781577765564775211884316466130443715129245288619111803760785669992939312429463079303005065230639629799125326151539742922464157506909017981871474063906776966634455237442449148520621686055652563166811980519632961029230043812308243994643543141035506921792989179228886294645267373060616869341265658310450929707883622451671904852494191701018895762294684550637712948655473475286733667590436992261399986485445083677080671552682345188864323894450398049423506482308498655427758587605083084041857078056697500910371304394780827999688325696799920530360552536976698495816667779518929335270837525003406176006059290722917908661611476242251080805975227897904031027792060372897303134109368694116343669700326388099522625960090195768354870225697365599054887616884076323497564544248012019966684352969706788367464937672821941517458443018608048444244275787812238287764849464037455552064804938235577381096107961744498175287745551374745600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_50M : ℤ := -713004537829529406034272493498345664554877977100265759716885884948670993528926375718628631636667225444985450974122571245110775306979949893024105615339076542664470579467743058122018292405981221033380238646160842245700179249303221217017292817541507154361919832795469666590722554451990722120450666001179012845362480865768134483118189562331308046397185188177979784500225629065551330776249327684300483425725456680690698116015936194984909169388321838934179493380593671358897588961404343473279374052513929026643355006389524950506489694282995711274008606564921652826455086474906620394124490787193291557064299027931197334844968493025514923609045994791632885147669278319158309720239746066865407825313013685852745273551651428428330233324028343730486498753456561623239154099760908558248200918462986955596990581493577077527340466528592207583028981157887717222260519331690714129001665523554471564307951039637230342698302284518033659758390194806937041537313741699875557969987929834585613009682266611772732210395007975713507993174665535653047631364356937595546290878653791141991687581902168881459013179612303876024185380655778112238486506208519336003841027187060593660078505268849919270828320903869235200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_51P : ℤ := -5884751561118014575923874941472874276015254073814403421390979313910540514821085157468300401515677664475047670822575368179300959973143501046016278011331007160782636582808406268963127675560956239270126594603280021606850444579506871809897261054043184507508881561703904259227373122291305953103950101622776596135798859591778929675942467463152914493669540303567230558724240993430928689014163867828419176770434640620316468399823771164766584251108644304626513827238055834828716011490718290085698958872268630548117618109184976552055499787526021982379122027804895407712974145164556134491299088690844614664513109446506787611600917835747308807572400596978314164106679690659578680819217992290152125998809059918867469221322585250913118992103934429714637362357481764052285935029426276604143241355314770174723056917589417802906767120285978112694109869911488485585157444320379568117665313045303152554837206445861886742001544959484745066155961695316669055947020405356863234662480432331287340397365411854915458906854095695246812038137401788366404134579821482019312023420109623818893705382896890714914485597333864730646504989374508822783543559117028252189399514741149001940806286544506029311755240005959680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_51M : ℤ := -298477985807626911588142262325413615242638526142137306181234066989748189616574863260272646829191710399725590246669190742501521422173286481436203440498579902127714468875492253353603240031045562126056643110799351935636653038769363753241630498530004944014071880916909991073154339989402023869438245765110131552784582181671218843554543517104827115985077694538883276750529727142995298723571121655389835380365338823594115612067311321686542166110681554253165154713475675634767954643475503840450761516379611938298553249645539993693295407961017645643853640055301074124667191026466350434584865978451720474010324422384628200540829111163288967061444462839580510929316224561275963470221445099345949188131361352407546072131807900456915363594000700226551903983470541626736629614504585874141507316772227051124642447549562163784549158926470420280585339710530694781660840114362280443587635189659242611299405822574134578449431329034682841302470194611645549089138930626918154301141746021453349064120304010824454576569234172232323617431112188447198431513630375349908921123813303657663826306839513711598549604676336303218264696517885789040262038498737036840405038117657790319934147345400795909679319297608908800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_52P : ℤ := 688641586893114323715487313532563921724555727330467321676998539491240372480680974686315245379054094249420067059915406113109986774709819086758306131803579431165063003621558977879324568633644875514418830296776232926317758743284918338259422914200283077799696127826243866129809239775018795495161474609936397930755383066612592673203182269801909362427263336189777111901638958288151037301345308545313723010795918955886579230534447569424016442203605286975375675977392976235172287964095172797562309346975045712187841785477329103962982016756853358054914862738832854983380907219522694405535346163658613925919926896279731853807946138565697295438116985975085516134119591002950743699821364065946177476278159296970601993988954870358047548762615523916071901365840978192699582592021450704657222805732923191318666544461975404118183695599921057530331691656507746431446459483340141984179115043726940488133373034699280061061209996668730736212722746508129615963428850039658335906359731886835194117895673265832893579665477059821381637098649346568338401446552285185069901261233065535136493875623505153596803146017208257671740904438201191865922679396784137162286591630288880007889712316540364416527672799133696000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_52M : ℤ := 3171477299016289795634147506439155567823835847335210108561128861599848914575878460921073790401131528317115495491521048873295286698136526860389541143928723179203800593492679695848490684248609518543206729626423499093872980845394203333763391712899175791972095211370417028016770556178511951690708247595345705381195858454050653962810796490114977255457204971186308354630401699088128446769386240550529303825172749999148280170943820874509749690964123253354690998022786192370336963340427440326266990932170713106209529559573604426426783266917751712301513928964879023437034679769259147418893524244938491466851414624824745831124763540576165436785499868973673549574782309758438434015551719761787318004822522885157916223051245786464636766478967599933441424363422079795041164421495584357834889490716445676818224996597525959989050848505699499263961410000776809367720968112870198066068595557077230315774979910259531845369039164187015217502109828849290841613991109674892918649817760859901772480710731685995065095408909047819432270806718608218550894639290549301675279077076420466513217586629476152784247306706390257927917081157691021827130798599822061110608987600493986674885414019049871065497122894564556800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_53P : ℤ := -40588798961773663026189795604234500152675646119938823419653654253674445090818687569001327560392758917823877210264063344103261984521113212851831398161840994611014186791297926653447870118346357487618888517578928134447412354315790853606610327874332724885645244150870974698069179009805616878312802600455876661934091694939154731080119563575614173249256023060676803350323800567863405499556550838102360528935626406675148126195653604427138626823650576595282775124974456207133861790978692871876698791566266287447609186480440865650829860417482543670305160668964584300889875757629501376973174057650139630447328974660621511508641212727564373354058964944449834832262959350603076716862870326066641208874539769181232999736026894492374200904271494512501613822868945864141365061462336379468258181486702747539349992113376799029931410965843174560115671895850587644229318324564073851226413959541236162362931486524343790903356176860657634962636460725884345364873139537766279724797800327545721052596710595301348752578953314211265124218465257048733435170479119047387962264184886430928577383668791924212991776030853692431544847078649562507561350753791155181485398187191327640786928804246368133134916714496838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_53M : ℤ := 13635737874175920994474649212435367345009015823080700997452320513645310029008473547408249564124696029819651522408535060730015229532019409944994474513925279898709623293041527302278332299798184408502749703824192361265060953114603862266837113474609109881494522729651184376012554708521507251119855646996417932013287513328280485362522842577916785367685326277266458020826657594317857208052335303544701202709059985322606560133976201358713272371337901881105686379986124776529369896888326857843878984207645367717328588612521482959674726840511909291133782713903127588208343611079403438187398766311056950255108171061031351910361652393609679550043093988803683489734138379076430823312138595351814064298189121353786630367121855276784248812759020592736837826631174304663782503195169640330504719923483754492088805047349047323728394514692690438310010854403497098830632144374815079268725607319859699367920922849318845538814498828603821632513658759241034515276167877985177977247853432985057146686376004597724961935480024033041603628073037029943404356152075231006088068681940662544675052938708885922472728273547121497773988140152704375837518063431598172174139291303798191761110725417934014806516604001792819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_54P : ℤ := -3867654621559245306570657746025226081372623909457038570838746717530117254063610607009596260767738143218738555286177373323356607125966032216448130707429617450752140990647307171556767143574185677397716902254327459881828708898125505836002398011663188962632450851301668043085993763279746776053637708987250193050650309244989083827285260563192225605480678319767550166070847388256685690454270247827291025645294101551033466958281878608786786664218349184874418033217869393655946833453473333168250395593812055490142852314796577436227549354363237194324420174901803222006281421069379077897196673346777441956271095558369437854348221416370637115998421368344533352804636398265858601406442981622352744191772382976573801147326497128920568960517407416750532575156084027585532341987348918463177906992952463786358109511840537028722380642339639658681375206109709592201371137799876468720190162537214513051859733691152458116783950074850905497167822076951519652760019187192631901892447802012614657480289939619548447401320552847028177746380710584044792614918427091203206798802719092511602850873642663753279671446537590290186841082227240843817868540136707241102440831041888662384779116367569060944872184403827097600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_54M : ℤ := 5219677250845897548185909803499316895369715273289302872673475129756178011947900660824606831562631814903381591016833205155782943985739944025001912899134341951339937904139426024523799214119476586104825473293209746466032615345596584709568289239442691130046103011604281161205347764809669575774964497019364089890477517732801127894578989593047011166036227835817089035767241236516948729924414417031079072833672861813743927450108176708772598932965436410859810843202109375353806939670753061843950162489468558398188834988367634781160836519162900943715368084155242883478889260305031607732912589055997907595727377876415148636086105359059664892997966448325077836059972535758363707758728744369636059220061158102935716081128051518054564906656704377819650288534300411205095092437464818490530971196904469770814809046406152734360562314160832216386467111155039338685592261930566667777810043053315462652495472857387683870827386530470646506996880821163466545222098470094890299691160332722221344668306870548831634240296103076351949323330778369586800255836122138580807817529817120724546864554336933917168049712035917598372163055345605285929731687416355524975715520004268415593335279488653570527583358439915520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_55P : ℤ := -26927900847841980742040713233111403889811431485130067468922402935530455875756797899202946581631204328399742629532707534153383951665671729143663934973112977921544123726879705262469297923336333904434112169089595047378691644978910267259177989316814873440829267710102040724113576234873864869232580538315874229237947142155547678773263525330207292264427214916198218186193834175415617631456432231381354772351443099443039418095803192113183602035328108488699050988808611339256380185147443103688996671755870793177664908669616395639500734649842668088446948883708661755575936824466471171779532702624772130079025087992004884810684972454309404499068341410025856897502531578022269754727563899120649396249984382221513388056096917638543910231617302514443345490040275512343781077342487519334671265058731187640600383794350867726413366960013684522876964682842961604243241652947922754616616583084212532319478701966464824608515074274607129376136590762140181830086177113447140476358879975370975760739117827486172673641192326571350065402182011064379434252008516703150599360551235739044341842919826631360231626270316601200998134587210326563637736263228171489680498894152679672767963256757013240171658284781010944000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_55M : ℤ := 60767209883248179461519181103426276354479908956949664853330912738324186413735610615826774099277427420532915888171509983685236694050395649282507949668920851077007367335893908638120655485045060867355616411488060770441847804467361061389597486878440181192813574045996627331953122767695208165625657116971513738309040811187903351184752706065094144771627130607500014007068347531225362446551030912039804926590591860435107668404531766432183727609044927816924165422500206380507784959187762489161384031499191231975177648398072751670496338132940499034650091663565905958386941775124207617699913234124981510350911568781500218107589955641162191592403694813073220212397054916911665768895129197722615607137161686422786484462641697126751198803587928095879925832454011934041490191780700239803336181939353762900069049159814536604494722438267603831372757492997703852894746471314153840835787519220236824672622700906155916194511414516158026281979771120212861326253431763053023213889599568159981566953017459522260987376163631998606505675765331699469383448886005190362000828974888029893682236908243423308012333947107120591110627090986386998300394615842377791578940810967119452122947465558849189188075316593033216000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_56P : ℤ := 516555299678855712348918530231823645767932917716158984570892721600208253676285807616364350534129015131261864809913632039929391553217246522868484947446080978382239477250494930682144736816391326340333628471394306058915809181318700903730731381104107536396296247372235313026174019127948700401771668982120580239619548460505661567363392316634730766574772118722593182364200599478193472627194703385100620510797443373894583081421707351978825752514184435240627151548439925639042013114981474443553523371926458283374421974983391686077448473230242430332276165750524410021870373553819703923608446080209592687427031450637141575054087836771234969052919435502000319164253727763091722883107487566203270111920177530563509264560210817168519667686837639230788276871341673397370169159329155891852122927870799400920419025611712890273987748843445691028533226876945950775044657772718852792469395657164632048053765487174199601405595090886817143523228935791260298463338090866242146316151324941412041131425505917009486394588735478208737639655926525791232751577453636438944891421129448922777514402041464777227267215634272861175408656818185679207903377926680965529608910835065722184340205111863343815841500337537024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_56M : ℤ := 360312524865453163825743198596052594033121868374437633235784913197238359681159240818126193638811325977306370931713744017767723362597024600857338028254962342712947959096342436820620920772094818499459963335381317514928487066570277656265939800128606379782728443078519885821295169122183292642017430998039442947798353114550040533484540805223038655749973361060882198334875538053559553127890851238741247967342719690570759585701511090523032709320532841336232522732314912190610970120950739652571127029487272726836160588945740982398226693075507075367774477461376528414906813890390974854638273679623692038225184498240873739229565565454806918497594562102375605749484626152884247419159949636785027787165865220396360610095179441291671933142389930657265071969456544441586409256377598510174132179755355021299601874708291200366250972871174824333585488177037730440878339463357977040542693090938909506703246841741146757539338476708068175194218948866172695904208011460049341274581827286640606562945592692249773054068818360171722829206228788688412128331109645539203651037400167731785815874416093196106177643096876532853117292514846712350129803441629816931536275172155165836390614273865149222277303809081344000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_57P : ℤ := -5277313996303877498378053810886381329246760256387570197800446319617592566950753656726336422738934345249985045739854283388186382316455805889605329909086975742196046009862429888633429342635314762716387533446152800542010739523358279820495490106433258947087584513319747156353928835205142072695924424410893023809386401553701325887699249876974327190318890967916676771676866122796333601413619357790936455725344593811548652715884830029050649408493534344607870243083981490052429399103111354038985374644481804552065593657978112801960719283462624560373252626703722608439241214714972249073357933561813364851144859284494538067457442696235276927451942468550133852066900409331939169097858571132489151325379834885830958094719004977687069597801619885291778025736101320615540012749648694150522071837227931954830544704550760500488728672512206898368450194262604141253562715151519496523439511872650793625811305368606416805352682665794895246231264620543098905829319430611513277773777420762938749490977918363794091694651803967528460906909310186127095237436583151128633341919360440614879961296548000109181442980317053970829376341570740031514960761974748412466671065863749064284720810503415584390600585105951948800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_57M : ℤ := 2512257153688037996724057286099708120349109191347514176997236271379379155211296116952881077758209402676111208130453573277054667451009062282801905480495388185094888417468698550222284879659784817983208955768745793005830292164077255576531509714480812180585072857464501571675618485440731349781305079141204111274390772191550231514351383117464723489438037963151144155242742111873953483616535926403661215776516584835822485750432288482671350371145162804216720913808143371910825511411626452849502637408510384718163189649376123369691074129626188977463715942854492335907052929911970473483420781734850266789485677196422289898426361104687254887131401966588549308506575670551917016392944254106125997313619515106783522772419303162127922651318213661784866057094402697899939612671689754603016297852225328883005709549335619212053304480311033078959555026690385636069440664031129603415794546484784858510389891898759900999197016016046231545098070700649053287877656965665680498158301292758339055576711951333055067233440201224474542535110342409474818298632701931662262500925881309879411103989023144189306331843746679326982084496729670036971685457701555507532213827130878296022166866881602198766814008828336537600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_58P : ℤ := -10855383186221047232145422770160220735098857047590241122285257485478632037628441077768723212922433255671263985407363548792609134130376823848282778801207429990885402923249415286347510132336435011717612924671469299136572985798013454369966157438078199925868532945257518401361951613847144406957729970805497811665402327829366022689964813837325025911113403956552463632838658971261835439248486695891328766432915685979080500280837814815028472690294279542139548497435596557904695667039956758384478007938261202895697654114257796472663485423694567353977586118484204623558561414807651104455473260070162839011531825811111485552906952876636630552381151440972699312867651446452937651335940127992966628062936841342395106805833747898781358933341729314013170984678939787707443197721045720329443965538765908546739693182197231539581528972566563029399418568730183102123764282887248573476177300603571617573536555074504167200568310519857787196066972672672198395595649775283889204557770285903167685617783968468192840152345008942643492883106817168794370824193767929033241900277780013704660674403972352604165495921444281690661637936955408369261933754380065690305879414215848663614700825932302198748089325251985408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_58M : ℤ := -24239248156559738254551522084047480630278589380984718488476325923498985060742116056289015843685586432376588393769997821140275289741477354341187229954031329081792023943710967876887931611520648907701017218802164317578520458663461638919768803491976827154228723091060177577431572324629335979076341472016880618392790563563254487600379369513213265042020459236364846054322035560679186429021706354941421534838179001188343131321829153516957992674508888181894476516564175505356574154184893352757043974658676722711420669078502060425213852667531606449372327698266323148260361588810646877550194695499122636808638894436320647815485026948241530543512554620774597948872728174185317451162409078731641498656772194099375632293646086495272162996802526351140970693678416310956885441115942555341586064653102099713809234849512279980274606906610236015174478568009955353712556624251165890622363887293784163235504137085210461813008543506152976892654736572984572910106897425540446824077893299684796922211414407255792923101302728956753481802035197545609968233547320185832709452703752694966677324161102550285174149606068215685366843510540985553036205276446802247100544839544887512384419307428190230610354417312569753600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_59P : ℤ := 8955593099066017735836723813903222840006005672266476746881760187421015289033363512422972012898575757922267919525570783216725985312288893592802673945442032369784069777419425863498767786626595959770809926615389864401845108856801901481778571539977018832188851532721998373166462790083197167623709285436154694435644324622444105210458652547121868686676095317651749405835725074751339304537502440444652571101197745194576090036053798043232066347018505012759606064352971404329597183546028516205873374035843652579597117490383085983012117449405422081091759389998329578417386506895717259167373939056494486174144639590587879606147781207478246283370013262558320052578502994457437133192772255921166201885744422848269889923028144507047689194845194460311606070229512912962516636291699362772396339592505673032330549676545854374133933093629691892608154164941531075432638158040724358980467026726152673977365151170978029970974780247540283275742567678073070381690642658173367157808540819734216057393406384973559740757407448349114832333428033882411711144323729316894240870341102441601056861010441254029626918866543319947203791600286790314655716871845256313445159897353820072499515576124201578542560432557863731200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_59M : ℤ := -32668113509422522262550950923313039320692307784893491824670247493487795685234593962272087567974224156914660623410880343767342939252796802462116431063418769003565305453432441979472241822412277679241018742050964490320923615650751164199777882915334491560980042174800987995607075025461917075358743762729287091706262013226734743121337509701834066373976696779083870474287243259420516948252219966000265108327040778535940347374770941119450694505520888148284246377145874570129734670372127096946241731752147184546592074852742837977926390939785487790765280802660290064379849005605175635365930227702203866426239345168758079618218544946528547630025259310570083394335031880098419996154833680270210501031125397069938054887124904433873485828344263756713377799944388843869168752509036875848301608657724216692922214337994220713910227304540513092090853735680230852567338642711486557528375683522942774021877736893713710739357635654893116725642012489061039665619482899880953855792268906877490441452800360031947543755502899901478432280980785744586699385863803415749112905000369716359925799240106632687355614539951378324549333438763004624642037962131539531010316234183625786973191422391264024951938869201207296000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_60P : ℤ := 62555516446894500064408702839403804009076675289100100501717730974015143278449402893497488885217131632345724618977508485125575433785054431845053572086302858815950349849923201159759796832381686568762981151468248931211810420519816825010655442723638722368270313785181089268467772186953951659677448680562480554295210441037809831110272177266104052854738098302338510509699949659952309837224732275257917982378473969251789287759714662919964154187553011029846088624212633260788073503488724538094470899516578241515178242904600704508638316288679242332048617363650549272216216186332638598608452843322156666413884093351012000137452446601902489150509121963387631405647214023401835776273642871508342458925577834809867978838549230078536938939404274422652609061548795654614498409932625989577960885325363925796562613341405000882908385278162234110262249886300960824033784780536850484283482877451688217497037012228482000753492200831444930444070550291708785805508713954173681214960160734201970545817827102075355999287350615070172771647826512059524489247380477072089317873746063589583686997409829961289371613086508320096290971736238334330957903321654516558363628081289641507992142664870370723850176716366413824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_60M : ℤ := 92710521712644818952144335670770785164493737499063682185540081291934031098938718334837591272296005588185663026086530377468555269646669455242017988754217678627041089334890100963172856732462678836528345349871288563580778417067937210752969734539457467920190520513533827779365443592725479909610236698087231664923967895890636737716642691704206896860159467451460654713579892487819412523009999249680178218532125860362295603026860736732714495006607272612759531693801070376545655519836534104154242415473407857557850454378049735837545301620464788796324489175704712807116179822836419048215572098113794944508997196139642525143553492314567912184078422644202488099470774378340662305618659943103175946825789096158426105858723309771864522934209506704121904939826096489534456669207338931512072711651778165735759564755827190592080642040413726378426507815655001684335255988354338585645191325056349635407505093481790904710871601659888596658011174409002270233478514695957820169757719943133777117337174435272364106272853132117263099533786573238668439929763249065379291648703299934996262904463099358365484905995218838069298569516825733950648055737062889481457042487378589615926896884658964486423523471843236249600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_61P : ℤ := 54324845458663697696412928988307366936387112942013213129077412774394460450026548392951200851794586421600936987251806877933924317059263749719707421384475862447761472990982364605695359523823089431029177087683514559318690989406974883765680090380378942375285087461636498650503302541659858624909084734483864287646342126513943328725617975905856494809679030183366265640297012228923912650446867833726803529159225233806200343269077556855945419733226462629723702982104032915638445141406150584835956760075318045227009404576339531630936417935650751566077641104577208527814836342212524732745775904261094161685850472327487135971556470551357882993442956022712454006053482189958299832523530152807158924548118264612110808292245118813246403448247151731482975177183538743412679472006801637013667228869399354554818817742764874098652229719141565943870030762231484822022413231741529502044124274643967985808311219764818371245783384278481799331480800197878082220392924985308487992195355722160736140315528910178402648696398360994662915117731141369184363355267366646451714586805571095212352359982752611737257784305081098952949679163959357056304033527457684755071830693881069533541931075366260199772103409829675008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_61M : ℤ := 24414398798592937472555671886626016325282321771454446488583577803061493808936350827634463848472744657057595198233339641164797273552452414808839043175525391839249110036068860842058154392184931254594769716804509639105156328358087582463832045781275838738922551743912602695165004433834217033817427815501730971062220045932276889478746132859924799341151619333523488576170768966092095244021007906474788976613901799795701210602070598639042012364057279586877519718065960185892183951801564501385090596913277326277557196545818575211086932585693127177232334356840243270544200802946939758864976815031413816218737105430514428090706649997129700263920925725892585739459129952608539679680745307637573239938391124565405466776922067823627615548047519695795265634924017333842531745880997062735499027696624084715543841803531414250746397372077041029369964162634233363346714722272201832635565106667158626248677449592953682852304463861511741815432758173796025508984737064291022576455394849655562294317244211590278463986478716242290214297719938936473541896587042090066388164587825501271901902075265746007514374717690203591058410506889160944054748026055909015621905198999500182245666727824286715173276854685951590400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_62P : ℤ := 176332512968315644823558054533947205812156653003627797858613447176223814910358961879909376230582417104845097060932298929516445383161525372327826146610337063795709638475796640809808109542883904570197271596418924367078680892470923930850978574516701699846405397076916413259641892061300975159197586085699034192211708719007320915772789675661661463649809413671457016827948493690793549095238758938582903840102950415969467326797793666911880506849639846412509356994417515121813997121453354176191436910715103975575628519499848479963835448185424086071441903095161519893582916556924622417412555707159428882944898133896188655945434760311252460726474885795178897833436681233812120169280160661642519793720901161946806585432103486639024739930907628654129653302283573878886874295148055955720194074189091056935775816968760402385718370572660406325871287497148865634539308896477430292984869460026375192215538319431046348361931509518024207936580870871397725597913467536731860287540572860768582928179770630070635808553974119323122342849182979140540510101205923363578228868705053160537229212940909888346940543411726787555373320194731102790128313846678582567348273362060141912393209401954536046599822725979779891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_62M : ℤ := -55359708537009735314814877342159945754420644050575563849528765988242541080824382082723689811735821941338524403866409938082581561867730719526163380563226274153086627687638181521587781126889059557040456894148226722692240876125463720966282552035970458796271623391365589649313539715687721012973355501003886393025689233929363573376052428048777058420363381635080398308647111274297684486135441150031017361467153527538243816242477864093570251912289851932989816959924326954065484997453723228959333740191364284959449721922795855905999576618569175244774654655812425877569899092588290831291988986460972965418175466515583697423225103355117867794848552541875722381320368992094080359627688963324487818984364831583438305299544728710731030803050559549492949213532701133662930537233973464949388170407622099987378444887200817073749014481155120025432977277579733218054235161637109588578385997438254297047142425682986645736068688756368788275237823628963840872460340644554387318863207198702407930535593266504477475649317247595743924813313197345224171227121870003458802708219135191341718089569857986750302975518472994160995971835810051626130802430074192654920859960505784995326534783317288836278258270638755020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_63P : ℤ := 67521091676753724266828970528252910467515340219983422852555825048228543985780060641335789667164404804843819321864719511651275206501954918195680419011252498533444719353201364426156070839966115798655831752190073265134860035645761221369234010043317128354894167555081836419093098970489069233848500909949594404947763191945094556065631812919286684321171092385369213614331351571342346896850866493687816317813355451546025844211516609932463186225004124757671679064544842000116916481838213592709269510394631514694702926612832764942217865186391116962981908584871542990031597055204394129552648608607647965817024571555947418553385258923598556092529617953725395614840109589909094913936855738621478359036921256498893500438380005807482628572551222797732884454619879716265345267746093115607099368011272222498788013083116333421816870679289791085586804101029064821905566523566522703278223514849718872034798759130691952568211952269727375083379426328346308480576436166416985435390566682355679320299975776981891940883200185308414335172559539374385592265501555612461058496781710889460371350095819091526014719694171922589655759079476897615416026091923384259735738087812777062687414728530486458118277038132009369600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowVal3076_63M : ℤ := 62234725688888971200522889101795710793086309047147830821927739847472680931006317187266515749491718961806389163805343420856967475831814186895892868840077317052291913547833989971961261357820156224843097543188785067955370978570411592490917052222625374035205640904644957609092797792936794473049914363587901060334510320837996954871294517329924803991123397586301746824090314265929335819511489058457352223040365072002162463825853025064990741122511379442255551203065318765951000603048825139070496683622395057987800788981203990337516297183632666937401644203564029569115164263246429109061305581024468117721341181394918620427316056217187350582894291113273966220748995620728476970600937546558309315204046825685408100716256147744535411958137873710181515192413351310376829605480688732077120395028750463247065891200025879083508879573362895061658236630446076837567041266728090596356288848170525257746974267811006497216765411058531785741352258323968365013474986673940403463311834653707173629846036026229287614225029654138735721290322190676570300292648166317704311847980176839205255590731197836674468313348158357525907169312033803749511776874689225536042584574500553464184391616124256290504852519083258675200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def table3076 : List Entry3076 :=
  [(∅, rowVal3076_00P, rowVal3076_00M),
   ({3}, rowVal3076_01P, rowVal3076_01M),
   ({5}, rowVal3076_02P, rowVal3076_02M),
   ({3,5}, rowVal3076_03P, rowVal3076_03M),
   ({7}, rowVal3076_04P, rowVal3076_04M),
   ({3,7}, rowVal3076_05P, rowVal3076_05M),
   ({5,7}, rowVal3076_06P, rowVal3076_06M),
   ({3,5,7}, rowVal3076_07P, rowVal3076_07M),
   ({11}, rowVal3076_08P, rowVal3076_08M),
   ({3,11}, rowVal3076_09P, rowVal3076_09M),
   ({5,11}, rowVal3076_10P, rowVal3076_10M),
   ({3,5,11}, rowVal3076_11P, rowVal3076_11M),
   ({7,11}, rowVal3076_12P, rowVal3076_12M),
   ({3,7,11}, rowVal3076_13P, rowVal3076_13M),
   ({5,7,11}, rowVal3076_14P, rowVal3076_14M),
   ({3,5,7,11}, rowVal3076_15P, rowVal3076_15M),
   ({13}, rowVal3076_16P, rowVal3076_16M),
   ({3,13}, rowVal3076_17P, rowVal3076_17M),
   ({5,13}, rowVal3076_18P, rowVal3076_18M),
   ({3,5,13}, rowVal3076_19P, rowVal3076_19M),
   ({7,13}, rowVal3076_20P, rowVal3076_20M),
   ({3,7,13}, rowVal3076_21P, rowVal3076_21M),
   ({5,7,13}, rowVal3076_22P, rowVal3076_22M),
   ({3,5,7,13}, rowVal3076_23P, rowVal3076_23M),
   ({11,13}, rowVal3076_24P, rowVal3076_24M),
   ({3,11,13}, rowVal3076_25P, rowVal3076_25M),
   ({5,11,13}, rowVal3076_26P, rowVal3076_26M),
   ({3,5,11,13}, rowVal3076_27P, rowVal3076_27M),
   ({7,11,13}, rowVal3076_28P, rowVal3076_28M),
   ({3,7,11,13}, rowVal3076_29P, rowVal3076_29M),
   ({5,7,11,13}, rowVal3076_30P, rowVal3076_30M),
   ({3,5,7,11,13}, rowVal3076_31P, rowVal3076_31M),
   ({17}, rowVal3076_32P, rowVal3076_32M),
   ({3,17}, rowVal3076_33P, rowVal3076_33M),
   ({5,17}, rowVal3076_34P, rowVal3076_34M),
   ({3,5,17}, rowVal3076_35P, rowVal3076_35M),
   ({7,17}, rowVal3076_36P, rowVal3076_36M),
   ({3,7,17}, rowVal3076_37P, rowVal3076_37M),
   ({5,7,17}, rowVal3076_38P, rowVal3076_38M),
   ({3,5,7,17}, rowVal3076_39P, rowVal3076_39M),
   ({11,17}, rowVal3076_40P, rowVal3076_40M),
   ({3,11,17}, rowVal3076_41P, rowVal3076_41M),
   ({5,11,17}, rowVal3076_42P, rowVal3076_42M),
   ({3,5,11,17}, rowVal3076_43P, rowVal3076_43M),
   ({7,11,17}, rowVal3076_44P, rowVal3076_44M),
   ({3,7,11,17}, rowVal3076_45P, rowVal3076_45M),
   ({5,7,11,17}, rowVal3076_46P, rowVal3076_46M),
   ({3,5,7,11,17}, rowVal3076_47P, rowVal3076_47M),
   ({13,17}, rowVal3076_48P, rowVal3076_48M),
   ({3,13,17}, rowVal3076_49P, rowVal3076_49M),
   ({5,13,17}, rowVal3076_50P, rowVal3076_50M),
   ({3,5,13,17}, rowVal3076_51P, rowVal3076_51M),
   ({7,13,17}, rowVal3076_52P, rowVal3076_52M),
   ({3,7,13,17}, rowVal3076_53P, rowVal3076_53M),
   ({5,7,13,17}, rowVal3076_54P, rowVal3076_54M),
   ({3,5,7,13,17}, rowVal3076_55P, rowVal3076_55M),
   ({11,13,17}, rowVal3076_56P, rowVal3076_56M),
   ({3,11,13,17}, rowVal3076_57P, rowVal3076_57M),
   ({5,11,13,17}, rowVal3076_58P, rowVal3076_58M),
   ({3,5,11,13,17}, rowVal3076_59P, rowVal3076_59M),
   ({7,11,13,17}, rowVal3076_60P, rowVal3076_60M),
   ({3,7,11,13,17}, rowVal3076_61P, rowVal3076_61M),
   ({5,7,11,13,17}, rowVal3076_62P, rowVal3076_62M),
   ({3,5,7,11,13,17}, rowVal3076_63P, rowVal3076_63M)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
lemma table3076_prefixes : (table3076.map Prod.fst).Nodup ∧
    (table3076.map Prod.fst).toFinset = prefix1538.powerset := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem table3076_value : total3076 table3076 =
    -51242905172234028951663241400411063529040159651892589093463691976567017455485385492168440628579839997569904091658477569717130855550940078934050576512678003446349037678785835250940835481833328252409274840112651541480833456310634997127840208582329402897865597912487521618666954751916833602077247625238249365041764211847740689604507804521357851365514445108360808637478669576849904006659731092554764909503993566899316599498545755023805513940869895942072876213243343641271163512787174463577513966499325552346577957270656297991458745722280659968096567861900691745645953008624628480321567447158928665794590339053658604826175382813299119789332519307329451486851864692372833093056519015463677227180436953775712422399020927275203853516993727270818578657044917777260136210170336558182067857164387080847857610853965104757959989812966058005893616032556064426610135346895622403552949356512352476220803026396260052748344653858266854728883570971566148132075919974057969139723857124373623021676580815163683393028165187681778641568774256574490336982612369588445504047288618264773955200724337589687555833233854397807111977401534779620313115944776105077023699235232513096309936924447604235282905870573490300518400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

theorem upper3076_of_valid (hv : valid3076 table3076) :
    runScore 3076 ≤ -59 * scaleW := by
  have h := localScore3076_from_table table3076 hv table3076_prefixes.1 table3076_prefixes.2
  rw [trim_upper (by decide) (by decide), h, table3076_value, localW3076]
  decide +kernel

end Moeller

namespace Moeller
open Finset

def allLarge769 : List ℕ := [29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769]
def freeList769 : List ℕ := [7,11,13,17,19,23]
def makeJob769 (s : List ℕ) (z : ℤ) : Job := ⟨1347,769,z,freeList769,s,allLarge769⟩

def pick769 (s : List ℕ) (z : ℤ) (x : ℕ) : ℤ :=
  roundDigit (2^1347) 769 (zzApply (1347*770) s 1347 z x)

set_option maxRecDepth 16384 in
lemma large769_spec : allLarge769.toFinset = bigOdd 769 ∧ allLarge769.Nodup := by
  rw [bigOdd, candidates769_eq]
  decide +kernel

lemma pick769_run (s : List ℕ) (hs : s.Nodup) (ht : s.toFinset ⊆ {3,5}) {z : ℤ}
    (hz : z = 1 ∨ z = -1) :
    rawBlock s.toFinset (bigOdd 769) rest769 z 769 =
      pick769 s z (makeJob769 s z).run := by
  have ha : freeList769.toFinset ⊆ smallOdd 769 := by rw [small769_eq]; decide
  have hp : s.toFinset ⊆ smallOdd 769 := ht.trans (by rw [small769_eq]; decide)
  have hd : Disjoint freeList769.toFinset s.toFinset :=
    Disjoint.mono_right ht (by decide)
  have hu : ∀ p ∈ allLarge769.toFinset, Nat.Prime p := by
    rw [large769_spec.1]
    exact bigOdd_prime _
  have he := Job.inner (t := makeJob769 s z) (by decide : 0 < 1347) hz
    (by decide : freeList769.Pairwise (· < ·)) hs large769_spec.2
    (fun p h => smallOdd_prime _ p (ha h)) (fun p h => smallOdd_prime _ p (hp h)) hu hd
  have h := rawBlock_bound (smallOdd_prime 769) hu ha hp 769 z
  have hb := radix769
  rw [← large769_spec.1] at hb ⊢
  rw [show rest769 = freeList769.toFinset by decide]
  exact (roundDigit_spec (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left h (by decide : (0:ℤ) ≤ 2)) hb) he).symm

lemma pick769_cert (s : List ℕ) {t : Finset ℕ} {z k : ℤ} (he : s.toFinset = t)
    (hs : s.Nodup) (ht : t ⊆ {3,5}) (hz : z = 1 ∨ z = -1) (v : _)
    (hv : (makeJob769 s z).octOK v)
    (hk : pick769 s z ((makeJob769 s z).get v) = k) :
    roundDigit (2^1347) 769 (tree (2^1347) 769 z [7,11,13,17,19,23] t (bigOdd 769)) = k := by
  subst t
  rw [← raw769 ht hz, pick769_run s hs ht hz, Job.eight _ _ hv, hk]

end Moeller

namespace Moeller

noncomputable def data7690P := eval% Job.parOct (makeJob769 [] 1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem block7690P :
    roundDigit (2^1347) 769
      (tree (2^1347) 769 1 [7,11,13,17,19,23] ∅ (bigOdd 769)) =
      178686531267994110477292205186612520256982542371248712194952191325892531243347586724207121092878699176873054363504025762313083368698311992851011725985727377810194430018564232357986480316103194562337992562567834794516260537379561939363009288181064501895488163577014155199074812332058922188800000000000000000000000000000 := by
  refine pick769_cert [] (by decide) (by decide) (by decide) (Or.inl rfl) data7690P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

noncomputable def data7690M := eval% Job.parOct (makeJob769 [] (-1))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem block7690M :
    roundDigit (2^1347) 769
      (tree (2^1347) 769 (-1) [7,11,13,17,19,23] ∅ (bigOdd 769)) =
      31293445082800824220770200379272406028423079201099677190936013556433478924721976424491180287863585343683426288166932765325295898259902931291933404342027052102436267821180461334663852157387793546075412434783099645729379482051065246711634824143219704636717200562750671952081095545545969106944000000000000000000000000000000 := by
  refine pick769_cert [] (by decide) (by decide) (by decide) (Or.inr rfl) data7690M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

noncomputable def data7691P := eval% Job.parOct (makeJob769 [3] 1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem block7691P :
    roundDigit (2^1347) 769
      (tree (2^1347) 769 1 [7,11,13,17,19,23] {3} (bigOdd 769)) =
      -32200413671773483796587369578661829144961140969955252075154172396901814551498768210280458844523314519194675736352981759469768541716292840758287313709853448462781302303770236011557557590695958223772685900746443881571024696922832127352479646222255065144448194456037637056906517261708597972172800000000000000000000000000000 := by
  refine pick769_cert [3] (by decide) (by decide) (by decide) (Or.inl rfl) data7691P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

noncomputable def data7691M := eval% Job.parOct (makeJob769 [3] (-1))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem block7691M :
    roundDigit (2^1347) 769
      (tree (2^1347) 769 (-1) [7,11,13,17,19,23] {3} (bigOdd 769)) =
      -2525215434070934889144201541702761018554039360579135041975192771619629324169037482121788589246163473931112679666209495583919428609085772602640996877536515491379575943665777481673240587595746882418124619154755437668149714309473155623578728706569752384165999128751889496126300412377371875737600000000000000000000000000000 := by
  refine pick769_cert [3] (by decide) (by decide) (by decide) (Or.inr rfl) data7691M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

noncomputable def data7692P := eval% Job.parOct (makeJob769 [5] 1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem block7692P :
    roundDigit (2^1347) 769
      (tree (2^1347) 769 1 [7,11,13,17,19,23] {5} (bigOdd 769)) =
      -45984166075484209193266753568479762741108358518786162854759885095594418689837441677686898550565048968497244019231906561380144622779930763247938709987908468527729018267137810908897437303436404044951950006535053134911370992804434672074364112535258431061615917486804095759624019434426649804800000000000000000000000000000 := by
  refine pick769_cert [5] (by decide) (by decide) (by decide) (Or.inl rfl) data7692P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

noncomputable def data7692M := eval% Job.parOct (makeJob769 [5] (-1))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem block7692M :
    roundDigit (2^1347) 769
      (tree (2^1347) 769 (-1) [7,11,13,17,19,23] {5} (bigOdd 769)) =
      6002354779199229918873585155392825634351396942718905008968330670747103750479671622292793682562195597098802007771008941965698184086647235597386745770296120064655075569739494843763657334042887195864600595944246122796119192835571805497107855276304952895712753514712487048277443230637896604057600000000000000000000000000000 := by
  refine pick769_cert [5] (by decide) (by decide) (by decide) (Or.inr rfl) data7692M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

noncomputable def data7693P := eval% Job.parOct (makeJob769 [3,5] 1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem block7693P :
    roundDigit (2^1347) 769
      (tree (2^1347) 769 1 [7,11,13,17,19,23] {3, 5} (bigOdd 769)) =
      -10471166675002987921324643070010187137297893646425208366194729494156139265952014162822957768449835290485694176081838488270727717489830506340805113108503095441681839820281733439438161744146540087529294091677111090324836417668634048614045717956124001667254541910869186709300718982163332700569600000000000000000000000000000 := by
  refine pick769_cert [3,5] (by decide) (by decide) (by decide) (Or.inl rfl) data7693P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

noncomputable def data7693M := eval% Job.parOct (makeJob769 [3,5] (-1))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem block7693M :
    roundDigit (2^1347) 769
      (tree (2^1347) 769 (-1) [7,11,13,17,19,23] {3, 5} (bigOdd 769)) =
      1594351555936600140359660947858914320392533450945215996585006920010263452152301785695746868792712623189398330597735508100422168360757452715932712085534446649727609503210977256295684416590684282313934087810499266266920050642753497253839851323096439906727787654726888931470563003338793261465600000000000000000000000000000 := by
  refine pick769_cert [3,5] (by decide) (by decide) (by decide) (Or.inr rfl) data7693M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

end Moeller

/-! ## The exact coefficient, the required bound, and the two sufficient hypotheses -/

namespace Moeller
open OMA.S_oeis_a086811_c2

theorem exact_local769 : localScore 769 =
    307446125402115030888130506248384092210550530056512317130048650156592004642710621870937683417877339654370166503631823717088343442064654443344668708241197858429320351868151630954595391036762422148855789744625536996588271181167567275999570233685168971069546021506502409923761768652526441621094400000000000000000000000000000 := by
  have e0 := (pair769_eq (s := ∅) (by decide)).trans
    (congrArg₂ (· + ·) block7690P block7690M)
  have e1 := (pair769_eq (s := {3}) (by decide)).trans
    (congrArg₂ (· + ·) block7691P block7691M)
  have e2 := (pair769_eq (s := {5}) (by decide)).trans
    (congrArg₂ (· + ·) block7692P block7692M)
  have e3 := (pair769_eq (s := {3,5}) (by decide)).trans
    (congrArg₂ (· + ·) block7693P block7693M)
  rw [← polyScore_eq, poly_split769, e0, e1, e2, e3]
  decide +kernel

theorem lower769 : 384 * scaleW ≤ runScore 769 := by
  rw [trim_lower (by decide) (by decide), localW769, exact_local769]
  decide +kernel

theorem refute_of_two_bounds (ha : runScore 3076 ≤ -72 * scaleW)
    (hb : runScore 1538 ≤ 576 * scaleW) :
    ¬ (type_of% @OMA.S_oeis_a086811_c2.main) := by
  exact refute_of_integer_bounds ha hb lower769

end Moeller

namespace Moeller
open OMA.S_oeis_a086811_c2

theorem lower769_tight : 406 * scaleW ≤ runScore 769 := by
  rw [trim_lower (by decide) (by decide), localW769, exact_local769]
  decide +kernel

lemma total_slack : total 3076 =
    -9228 * (-59 * W - A 3076) - 1538 * (552 * W - A 1538)
      - 769 * (A 769 - 406 * W) - 7658 * W := by
  rw [total_odd]
  ring

lemma sign_fast (ha : runScore 3076 ≤ -59 * scaleW)
    (hb : runScore 1538 ≤ 552 * scaleW) : total 3076 < 0 := by
  have ha' : A 3076 ≤ -59 * W := by
    rw [← runScore_spec, ← scaleW_spec]
    exact_mod_cast ha
  have hb' : A 1538 ≤ 552 * W := by
    rw [← runScore_spec, ← scaleW_spec]
    exact_mod_cast hb
  have hc : 406 * W ≤ A 769 := by
    rw [← runScore_spec, ← scaleW_spec]
    exact_mod_cast lower769_tight
  rw [total_slack]
  linarith only [ha', hb', hc, W_pos]

theorem refute_of_fastTables (h3076 : valid3076 table3076) (h1538 : valid1538 table1538) :
    ¬ (type_of% @OMA.S_oeis_a086811_c2.main) := by
  exact refute_of_negative (sign_fast (upper3076_of_valid h3076) (upper1538_of_valid h1538))

end Moeller

namespace Moeller

/-- Extend an already packed accumulator by the factors of one outer band. -/
lemma qBand {b L : ℕ} {s u : List ℕ} {v : Finset ℕ} {z : ℤ} {x y : ℕ}
    (hb : 0 < b) (hs : s.Nodup) (hsp : ∀ p ∈ s.toFinset, Nat.Prime p)
    (hu : u.Nodup ∧ u.toFinset = v ∧ ∀ p ∈ v, Nat.Prime p)
    (h : zzAvg b L s z u x = y) :
    (x : ℤ) * packLarge ((2:ℤ)^b) L s.toFinset v z ≡ (y:ℤ) [ZMOD ((2:ℤ)^b)^(L+1)] := by
  obtain ⟨hnd, rfl, hp⟩ := hu
  have hh := zzAvg_spec hb L hs hnd hsp hp z x
  rw [h, pow_mul] at hh
  exact hh.symm

lemma qRest {b L : ℕ} {t s v : Finset ℕ} {z : ℤ} {x y : ℕ}
    (hh : (x:ℤ) * packLarge ((2:ℤ)^b) L s v z ≡ (y:ℤ) [ZMOD ((2:ℤ)^b)^(L+1)]) (he : t = s) :
    (x:ℤ) * packLarge ((2:ℤ)^b) L t v z ≡ (y:ℤ) [ZMOD ((2:ℤ)^b)^(L+1)] := by
  exact he.symm ▸ hh

lemma qNext {N a b c d : ℤ} (h : a ≡ b [ZMOD N]) (k : b*c ≡ d [ZMOD N]) :
    a*c ≡ d [ZMOD N] := by
  exact (h.mul_right _).trans k

lemma qChain {B : ℤ} {L : ℕ} {s v : Finset ℕ} {z : ℤ} {a b c d e f g : ℕ}
    (hg : packLarge B L s v z ≡ groupedOuter B L s v z [ZMOD B^(L+1)])
    (h0 : outerFactor B L s v z 0 ≡ (a:ℤ) [ZMOD B^(L+1)])
    (h1 : (a:ℤ) * outerFactor B L s v z 1 ≡ (b:ℤ) [ZMOD B^(L+1)])
    (h2 : (b:ℤ) * outerFactor B L s v z 2 ≡ (c:ℤ) [ZMOD B^(L+1)])
    (h3 : (c:ℤ) * outerFactor B L s v z 3 ≡ (d:ℤ) [ZMOD B^(L+1)])
    (h4 : (d:ℤ) * outerFactor B L s v z 4 ≡ (e:ℤ) [ZMOD B^(L+1)])
    (h5 : (e:ℤ) * outerFactor B L s v z 5 ≡ (f:ℤ) [ZMOD B^(L+1)])
    (h6 : (f:ℤ) * outerFactor B L s v z 6 ≡ (g:ℤ) [ZMOD B^(L+1)]) :
    packLarge B L s v z ≡ (g:ℤ) [ZMOD B^(L+1)] := by
  refine hg.trans ?_
  unfold groupedOuter
  dsimp only
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  exact qNext (qNext (qNext (qNext (qNext (qNext h0 h1) h2) h3) h4) h5) h6

end Moeller

namespace Moeller.Turbo
open Finset

abbrev N (b : ℕ) : ℤ := 2^(b*3077)
abbrev U (b : ℕ) : ℤ := 2^(b*1396)
def delta (b : ℕ) (z : ℤ) : ℤ := -z * 2^(b*1681)
def edge (b q r : ℕ) : ℤ := if q*r ≤ 3076 then 2^((q*r-1681)*b) else 0
def F (b : ℕ) (s : List ℕ) (z : ℤ) (p : ℕ) : ℤ :=
  zzProd (b*3077) (b*p) s.toFinset (-z)
def A (f : ℕ → ℤ) : List ℕ → ℤ
  | [] => 1
  | r::rs => (r + f r) * A f rs
def E (b : ℕ) (f : ℕ → ℤ) (q : ℕ) : List ℕ → ℤ
  | [] => 0
  | r::rs => (r + f r) * E b f q rs + edge b q r * f r * A f rs
def K (b : ℕ) (f : ℕ → ℤ) : List ℕ → ℤ
  | [] => 0
  | r::rs => r * K b f rs + f r * (K b f rs + E b f r rs)
def T (b : ℕ) (s : List ℕ) (z : ℤ) (rs : List ℕ) : ℤ :=
  A (F b s z) rs + delta b z * K b (F b s z) rs

variable {b : ℕ} {z : ℤ} {s : List ℕ}

lemma u_dvd (b : ℕ) : U b ∣ N b := pow_dvd_pow _ (by omega)

lemma delta_zero (b : ℕ) (z : ℤ) : delta b z ≡ 0 [ZMOD U b] := by
  exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
lemma delta_lift {x y : ℤ} (h : x ≡ y [ZMOD U b]) (z : ℤ) :
    delta b z * x ≡ delta b z * y [ZMOD N b] := by
  have hd : (2:ℤ)^(b*1681) * U b = N b := by
    unfold U N
    rw [← pow_add, show b*1681+b*1396=b*3077 by omega]
  have h' : (2:ℤ)^(b*1681)*x ≡ (2:ℤ)^(b*1681)*y [ZMOD N b] := hd ▸ h.mul_left'
  unfold delta
  rw [mul_assoc, mul_assoc]
  exact h'.mul_left _
lemma prod_small (n d : ℕ) {v : Finset ℕ} (hp : ∀ p ∈ v, Nat.Prime p)
    (hd : n ≤ 2*d) (z : ℤ) :
    zzProd n d v z = zzProd n d ∅ z := by
  induction v using Finset.induction_on with
  | empty => rfl
  | @insert p t hn ih =>
    have ht : ∀ r ∈ t, Nat.Prime r := fun r h => hp r (mem_insert_of_mem h)
    have hh := Nat.mul_le_mul_right d (hp p (mem_insert_self ..)).two_le
    rw [zzProd_insert n d p t z hn, zzProd_high ht _ (hd.trans hh), mul_one]
    exact ih ht
lemma prod_pair (hb : 0 < b) (hz : z = 1 ∨ z = -1) (q r : ℕ)
    (hqr : 1681 ≤ q*r) :
    zzProd (b*3077) (q*(b*r)) ∅ z = 1 + delta b z * edge b q r := by
  rw [show q*(b*r) = b*(q*r) by ring]
  by_cases h : q*r ≤ 3076
  · have a : b*(q*r) < b*3077 := Nat.mul_lt_mul_of_pos_left (by omega) hb
    have c : b*3077 ≤ 2*(b*(q*r)) := by
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    have div : (b*3077-1)/(b*(q*r)) = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have geom : geomFast ((2:ℤ)^(b*(q*r))) ((b*3077-1)/(b*(q*r))+1) =
        1 + (2:ℤ)^(b*(q*r)) := by rw [div, geomFast_spec]; simp [sum_range_succ]
    have he : b*1681 + (q*r-1681)*b = b*(q*r) := by
      rw [Nat.mul_comm _ b, ← Nat.mul_add, Nat.add_sub_of_le hqr]
    unfold delta edge
    rw [if_pos h, mul_assoc, ← pow_add, he]
    rcases hz with rfl|rfl <;> simp [zzProd, a, geom, sub_eq_add_neg]
  · rw [zzProd_high (by simp) _ (Nat.mul_le_mul_left b (show 3077 ≤ q*r by omega))]
    simp [edge,h]
lemma F_step (hb : 0 < b) (hz : z = 1 ∨ z = -1)
    (hp : ∀ p ∈ s.toFinset, Nat.Prime p) {q : ℕ} (hn : q ∉ s.toFinset) (hq : 41 ≤ q)
    (r : ℕ) (hr : 41 ≤ r) :
    F b (q::s) z r = F b s z r * (1 + delta b z * edge b q r) := by
  have hqr : 1681 ≤ q*r := Nat.mul_le_mul hq hr
  have hh : b*3077 ≤ 2*(q*(b*r)) := by
    rw [show 2*(q*(b*r)) = b*(2*(q*r)) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold F
  rw [List.toFinset_cons, zzProd_insert _ _ q _ _ hn, neg_neg, prod_small _ _ hp hh,
      prod_pair hb hz q r hqr]
end Moeller.Turbo

namespace Moeller.Turbo

variable {b : ℕ} {z : ℤ} {s : List ℕ} {f g : ℕ → ℤ} {q : ℕ} {rs : List ℕ}

lemma modA (h : ∀ r ∈ rs, g r ≡ f r [ZMOD U b]) :
    A g rs ≡ A f rs [ZMOD U b] := by
  induction rs with
  | nil => exact Int.ModEq.rfl
  | cons r rs ih =>
    rw [A, A]
    exact ((h r List.mem_cons_self).add_left _).mul
      (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
lemma modE (h : ∀ r ∈ rs, g r ≡ f r [ZMOD U b]) (p : ℕ) :
    E b g p rs ≡ E b f p rs [ZMOD U b] := by
  induction rs with
  | nil => exact Int.ModEq.rfl
  | cons r rs ih =>
    have h' : ∀ i ∈ rs, g i ≡ f i [ZMOD U b] := fun i hi => h i (List.mem_cons_of_mem _ hi)
    have hr := h r List.mem_cons_self
    rw [E, E]
    exact ((hr.add_left _).mul (ih h')).add ((hr.mul_left _).mul (modA h'))
lemma modK (h : ∀ r ∈ rs, g r ≡ f r [ZMOD U b]) :
    K b g rs ≡ K b f rs [ZMOD U b] := by
  induction rs with
  | nil => exact Int.ModEq.rfl
  | cons r rs ih =>
    have h' : ∀ i ∈ rs, g i ≡ f i [ZMOD U b] := fun i hi => h i (List.mem_cons_of_mem _ hi)
    rw [K, K]
    exact ((ih h').mul_left _).add ((h r List.mem_cons_self).mul ((ih h').add (modE h' r)))
lemma linear {w c a k y : ℤ} (r : ℕ)
    (h : y ≡ a + delta b z * k [ZMOD N b]) :
    (r + w*(1 + delta b z*c))*y ≡ (r + w)*a +
      delta b z * ((r+w)*k + c*w*a) [ZMOD N b] := by
  refine (h.mul_left _).trans ?_
  have hz := delta_lift ((delta_zero b z).mul_right (c*w*k)) z
  rw [zero_mul, mul_zero] at hz
  have h' := hz.add_left ((r + w)*a + delta b z * ((r+w)*k + c*w*a))
  rw [add_zero] at h'
  convert h' using 1
  ring
lemma perturbA (h : ∀ r ∈ rs, g r = f r * (1 + delta b z * edge b q r)) :
    A g rs ≡ A f rs + delta b z * E b f q rs [ZMOD N b] := by
  induction rs with
  | nil => simp [A,E]
  | cons r rs ih =>
    rw [A, A, E, h r List.mem_cons_self]
    exact linear r (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))
lemma perturbT (h : ∀ r ∈ rs, F b (q::s) z r = F b s z r * (1 + delta b z * edge b q r)) :
    T b (q::s) z rs ≡ T b s z rs + delta b z * E b (F b s z) q rs [ZMOD N b] := by
  have hk := modK (f := F b s z) (g := F b (q::s) z) (b := b) (rs := rs) (by
    intro r hr
    rw [h r hr]
    simpa only [zero_mul,add_zero,mul_one] using
      ((((delta_zero b z).mul_right (edge b q r)).add_left 1).mul_left (F b s z r)))
  unfold T
  rw [add_right_comm (A (F b s z) rs)]
  exact (perturbA h).add (delta_lift hk z)
lemma T_step (hb : 0 < b) (hz : z = 1 ∨ z = -1)
    (hp : ∀ p ∈ s.toFinset, Nat.Prime p) (hn : q ∉ s.toFinset) (hq : 41 ≤ q)
    (ht : ∀ p ∈ rs, 41 ≤ p) :
    T b s z (q::rs) ≡ (q:ℤ) * T b s z rs +
      F b s z q * T b (q::s) z rs [ZMOD N b] := by
  have h := perturbT (rs := rs) (fun r hr => F_step hb hz hp hn hq r (ht r hr))
  symm
  refine ((h.mul_left _).add_left _).trans ?_
  unfold T
  rw [A,K]
  ring_nf
  exact Int.ModEq.rfl
end Moeller.Turbo

namespace Moeller.Turbo

variable {b : ℕ} {z : ℤ} {s u qs : List ℕ} {q c : ℕ}

lemma E_large (b : ℕ) (f : ℕ → ℤ) (hu : ∀ r ∈ u, 59 ≤ r) (hq : 59 ≤ q) :
    E b f q u = 0 := by
  induction u with
  | nil => rfl
  | cons r rs ih =>
    have h1 : 59*59 ≤ q*r := Nat.mul_le_mul hq (hu r List.mem_cons_self)
    have h2 : ¬ q*r ≤ 3076 := by omega
    rw [E, ih (fun p hp => hu p (List.mem_cons_of_mem _ hp))]
    simp [edge,h2]
lemma K_large (b : ℕ) (f : ℕ → ℤ) (hu : ∀ r ∈ u, 59 ≤ r) :
    K b f u = 0 := by
  induction u with
  | nil => rfl
  | cons r rs ih =>
    have ht : ∀ p ∈ rs, 59 ≤ p := fun p hp => hu p (List.mem_cons_of_mem _ hp)
    rw [K, ih ht, E_large b f ht (hu r List.mem_cons_self)]
    ring
lemma A_split (f : ℕ → ℤ) (c : ℕ) (u : List ℕ) :
    A f u = A f (u.filter fun p => p*c ≤ 3076) *
      A f (u.filter fun p => 3076 < p*c) := by
  induction u with
  | nil => simp [A]
  | cons r rs ih =>
    by_cases h : r*c ≤ 3076
    · simp [h,not_lt.mpr h,A,ih,mul_assoc]
    · simp [h,lt_of_not_ge h,A,ih,mul_left_comm]
lemma A_far (hb : 0 < b) (hz : z = 1 ∨ z = -1)
    (hp : ∀ p ∈ s.toFinset, Nat.Prime p) (hn : q ∉ s.toFinset) (hq : 41 ≤ q)
    (hu : ∀ r ∈ u, 59 ≤ r) (hc : c ≤ q) :
    A (F b (q::s) z) (u.filter fun p => 3076 < p*c) =
      A (F b s z) (u.filter fun p => 3076 < p*c) := by
  suffices h : ∀ rs : List ℕ, (∀ p ∈ rs, 59 ≤ p ∧ 3076 < p*c) →
      A (F b (q::s) z) rs = A (F b s z) rs by
    refine h _ (fun p hh => ?_)
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hh
    exact ⟨hu p h1, of_decide_eq_true h2⟩
  intro rs h
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hr,hc'⟩ := h r List.mem_cons_self
    have hqr : 3076 < q*r := by rw [Nat.mul_comm]; exact hc'.trans_le (Nat.mul_le_mul_left r hc)
    rw [A,A,ih (fun p hh => h p (List.mem_cons_of_mem _ hh)),F_step hb hz hp hn hq r (by omega)]
    simp [edge,not_le.mpr hqr]
lemma U_large {u : List ℕ} (hu : ∀ r ∈ u, 59 ≤ r) (f : ℕ → Bool) :
    ∀ r ∈ u.filter f, 59 ≤ r := fun r hr => hu r (List.mem_filter.mp hr).1

lemma T_push (hb : 0 < b) (hz : z = 1 ∨ z = -1)
    (hp : ∀ p ∈ s.toFinset, Nat.Prime p) (hn : q ∉ s.toFinset) (hq : 41 ≤ q)
    (ht : ∀ p ∈ qs, 41 ≤ p) (hu : ∀ p ∈ u, 59 ≤ p) :
    T b s z ((q::qs)++u) ≡ (q:ℤ) * T b s z (qs++u) +
      F b s z q * T b (q::s) z (qs++u) [ZMOD N b] := by
  refine T_step hb hz hp hn hq (fun p hh => ?_)
  rcases List.mem_append.mp hh with h|h
  · exact ht p h
  · exact le_trans (by decide : 41 ≤ 59) (hu p h)
lemma split_aux {a x y u v w : ℤ} {m : ℤ} (q : ℕ)
    (h : x ≡ u*w [ZMOD m]) (k : y ≡ v*w [ZMOD m]) :
    q*x + a*y ≡ (q*u + a*v)*w [ZMOD m] := by
  rw [add_mul,mul_assoc,mul_assoc]
  exact (h.mul_left _).add (k.mul_left _)
lemma T_split (hb : 0 < b) (hz : z = 1 ∨ z = -1)
    (hp : ∀ p ∈ s.toFinset, Nat.Prime p) (hqs : ∀ p ∈ qs, Nat.Prime p ∧ 41 ≤ p)
    (hsm : ∀ p ∈ s, ∀ r ∈ qs, p < r) (ho : qs.Pairwise (· < ·))
    (hu : ∀ r ∈ u, 59 ≤ r) (hc : ∀ p ∈ qs, c ≤ p) :
    T b s z (qs++u) ≡ T b s z (qs++(u.filter fun p => p*c ≤ 3076)) *
      A (F b s z) (u.filter fun p => 3076 < p*c) [ZMOD N b] := by
  induction qs generalizing s with
  | nil =>
    simp only [T,List.nil_append,K_large b _ hu,K_large b _ (U_large hu _),mul_zero,add_zero]
    rw [← A_split]
  | cons q qs ih =>
    obtain ⟨ht,ho⟩ := List.pairwise_cons.mp ho
    obtain ⟨hpr,hq⟩ := hqs q List.mem_cons_self
    have hn : q ∉ s.toFinset := fun h =>
      (lt_irrefl q) (hsm q (List.mem_toFinset.mp h) q List.mem_cons_self)
    have ha : ∀ p ∈ qs, Nat.Prime p ∧ 41 ≤ p := fun p h => hqs p (List.mem_cons_of_mem _ h)
    have hl : ∀ p ∈ qs, 41 ≤ p := fun p h => (ha p h).2
    have hs : ∀ p ∈ s, ∀ r ∈ qs, p < r :=
      fun p h r hr => hsm p h r (List.mem_cons_of_mem _ hr)
    have hs' : ∀ p ∈ q::s, ∀ r ∈ qs, p < r := by simpa using And.intro ht hs
    have hp' : ∀ p ∈ (q::s).toFinset, Nat.Prime p := by simpa using And.intro hpr hp
    have hc' : ∀ p ∈ qs, c ≤ p := fun p h => hc p (List.mem_cons_of_mem _ h)
    have h1 := ih hp ha hs ho hc'
    have h2 := ih hp' ha hs' ho hc'
    rw [A_far hb hz hp hn hq hu (hc q List.mem_cons_self)] at h2
    refine (T_push hb hz hp hn hq hl hu).trans ?_
    refine Int.ModEq.trans (split_aux q h1 h2) ?_
    exact (T_push hb hz hp hn hq hl (U_large hu _)).symm.mul_right _
end Moeller.Turbo

namespace Moeller.Turbo

lemma projGeom {n m d : ℕ} (hd : 0 < d) (hm : m ≤ n) :
    geomFast ((2:ℤ)^d) ((m-1)/d+1) ≡ geomFast ((2:ℤ)^d) ((n-1)/d+1)
      [ZMOD (2:ℤ)^m] := by
  have h := (zzGeom (n := n) hd).of_dvd (pow_dvd_pow (2:ℤ) hm)
  have hh := (zzGeom (n := m) hd).mul_left (geomFast ((2:ℤ)^d) ((n-1)/d+1))
  rw [← mul_assoc, mul_comm _ (1 - (2:ℤ)^d),mul_one] at hh
  have hk := h.symm.mul_right (geomFast ((2:ℤ)^d) ((m-1)/d+1))
  rw [one_mul] at hk
  exact hk.trans hh
lemma projProd {n m d : ℕ} (hd : 0 < d) (hm : m ≤ n) (v : Finset ℕ)
    (hp : ∀ p ∈ v, Nat.Prime p) (z : ℤ) :
    zzProd m d v z ≡ zzProd n d v z [ZMOD (2:ℤ)^m] := by
  induction v using Finset.induction_on generalizing d z with
  | empty =>
    have aux (k : ℕ) : zzProd k d ∅ z ≡
        (if z = 1 then 1-(2:ℤ)^d else geomFast ((2:ℤ)^d) ((k-1)/d+1))
        [ZMOD (2:ℤ)^k] := by
      simpa using (zzEmpty (n:=k) hd 1 z).symm.trans (zzApply_nil (n:=k) hd 1 z)
    refine (aux m).trans (Int.ModEq.trans ?_ ((aux n).symm.of_dvd (pow_dvd_pow _ hm)))
    split
    · exact Int.ModEq.rfl
    · exact projGeom hd hm
  | @insert p t hn ih =>
    have ht : ∀ r ∈ t, Nat.Prime r := fun r h => hp r (Finset.mem_insert_of_mem h)
    have h := Nat.mul_pos (hp p (Finset.mem_insert_self ..)).pos hd
    rw [zzProd_insert m _ _ _ _ hn, zzProd_insert n _ _ _ _ hn]
    exact (ih hd ht z).mul (ih h ht (-z))
variable {b : ℕ} {s : List ℕ} {z : ℤ} {p : ℕ}

lemma applyLow (hb : 0 < b) (hs : s.Nodup)
    (hp : ∀ r ∈ s.toFinset, Nat.Prime r) (hr : 0 < p) (z : ℤ) (x : ℕ) :
    (zzApply (b*1396) s (b*p) (-z) x : ℤ) ≡ F b s z p * x [ZMOD U b] := by
  have hd := Nat.mul_pos hb hr
  rw [mul_comm (F b s z p)]
  exact (zzApply_spec _ hd s hs hp (-z) x).trans
    ((projProd hd (show b*1396 ≤ b*3077 by omega) _ hp _).mul_left _)
lemma applyHigh (hb : 0 < b) (hs : s.Nodup)
    (hp : ∀ r ∈ s.toFinset, Nat.Prime r) (hr : 0 < p) (z : ℤ) (x : ℕ) :
    (zzApply (b*3077) s (b*p) (-z) x : ℤ) ≡ F b s z p * x [ZMOD N b] := by
  rw [mul_comm (F b s z p)]
  exact zzApply_spec _ (Nat.mul_pos hb hr) s hs hp _ _
end Moeller.Turbo

namespace Moeller.Turbo
variable {b : ℕ} {z : ℤ} {s qs u : List ℕ}

lemma avg_mod (hb : 0 < b) (hs : s.Nodup) (hp : ∀ p ∈ s.toFinset, Nat.Prime p)
    (hu : ∀ r ∈ u, 59 ≤ r) (z : ℤ) (x : ℕ) :
    (zzAvg b 3076 s z u x : ℤ) ≡ x * A (F b s z) u [ZMOD N b] := by
  induction u generalizing x with
  | nil => simp [zzAvg,A]
  | cons r u ih =>
    have hr := hu r List.mem_cons_self
    have hr' : 0 < r := by omega
    rw [zzAvg,A]
    refine (ih (fun p h => hu p (List.mem_cons_of_mem _ h)) _).trans ?_
    rw [← mul_assoc]
    apply Int.ModEq.mul_right
    have hh := zzUpdate hs hp (b*3077) r (Nat.mul_pos hb hr') (-z) x x
    rw [mul_add (x:ℤ), mul_comm (x:ℤ) (r:ℤ)]
    exact hh
lemma node_mod {q : ℕ} {x y : ℕ} {a c : ℤ} (hb : 0 < b)
    (hs : s.Nodup) (hp : ∀ p ∈ s.toFinset, Nat.Prime p) (hu : ∀ r ∈ u, 59 ≤ r)
    (hq : 41 ≤ q) (z : ℤ) (hx : (x:ℤ) ≡ a [ZMOD N b]) (hy : (y:ℤ) ≡ c [ZMOD N b]) :
    (zzAvg b 3076 s z u ((q*x + zzApply (b*3077) s (b*q) (-z) y) &&&
      (2^(b*3077)-1)) : ℤ) ≡ ((q:ℤ)*a + F b s z q * c)* A (F b s z) u [ZMOD N b] := by
  refine (avg_mod hb hs hp hu z _).trans (Int.ModEq.mul_right _ ?_)
  refine (zzMask (b*3077) _).trans ?_
  rw [Nat.cast_add,Nat.cast_mul]
  exact (hx.mul_left _).add ((applyHigh hb hs hp (by omega : 0 < q) z y).trans (hy.mul_left _))
lemma T_correct (hb : 0 < b) (hz : z = 1 ∨ z = -1)
    (hs : s.Nodup) (hp : ∀ p ∈ s.toFinset, Nat.Prime p)
    (ha : ∀ p ∈ qs, Nat.Prime p ∧ 41 ≤ p) (ho : qs.Pairwise (· < ·))
    (hsm : ∀ p ∈ s, ∀ r ∈ qs, p < r) (hu : ∀ r ∈ u, 59 ≤ r) :
    (zzTree b 3076 z qs s u : ℤ) ≡ T b s z (qs++u) [ZMOD N b] := by
  induction qs generalizing s u with
  | nil =>
    rw [zzTree,T,List.nil_append,K_large b _ hu,mul_zero,add_zero]
    simpa only [Nat.cast_one,one_mul] using avg_mod hb hs hp hu z 1
  | cons q qs ih =>
    obtain ⟨ht,ho⟩ := List.pairwise_cons.mp ho
    obtain ⟨hpr,hq⟩ := ha q List.mem_cons_self
    have hn : q ∉ s.toFinset := fun h =>
      (lt_irrefl q) (hsm q (List.mem_toFinset.mp h) q List.mem_cons_self)
    have ha' : ∀ p ∈ qs, Nat.Prime p ∧ 41 ≤ p := fun p h => ha p (List.mem_cons_of_mem _ h)
    have hl : ∀ p ∈ qs, 41 ≤ p := fun p h => (ha' p h).2
    have hd : ∀ p ∈ s, ∀ r ∈ qs, p < r :=
      fun p h r hr => hsm p h r (List.mem_cons_of_mem _ hr)
    have hd' : ∀ p ∈ q::s, ∀ r ∈ qs, p < r := by simpa using And.intro ht hd
    have hp' : ∀ p ∈ (q::s).toFinset, Nat.Prime p := by simpa using And.intro hpr hp
    have hs' : (q::s).Nodup := List.nodup_cons.mpr ⟨by simpa using hn,hs⟩
    have hnear := U_large hu (fun p => decide (p*q ≤ 3076))
    have hfar := U_large hu (fun p => decide (3076 < p*q))
    rw [zzTree]
    refine (node_mod hb hs hp hfar hq z (ih hs hp ha' ho hd hnear)
      (ih hs' hp' ha' ho hd' hnear)).trans ?_
    symm
    have hc : ∀ p ∈ q::qs, q ≤ p := by
      intro p hh
      rcases List.mem_cons.mp hh with rfl|h
      · exact le_rfl
      · exact (ht p h).le
    refine (T_split hb hz hp ha hsm (List.pairwise_cons.mpr ⟨ht,ho⟩) hu hc).trans ?_
    exact (T_push hb hz hp hn hq hl hnear).mul_right _
end Moeller.Turbo

namespace Moeller.Turbo

def tEdge (b : ℕ) (s : List ℕ) (z : ℤ) (q : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (r,f)::w =>
      let k := tEdge b s z q w
      let n := b*1396
      let part := if k = 0 then 0 else r*k + zzApply n s (b*r) (-z) k
      (part + (if q*r ≤ 3076 then f <<< ((q*r-1681)*b) else 0)) &&& (2^n-1)
def tPass (b : ℕ) (s : List ℕ) (z : ℤ) : List ℕ → ℕ × ℕ × List (ℕ × ℕ)
  | [] => (1,0,[])
  | r::rs =>
    let a := tPass b s z rs
    let x := a.1
    let k := a.2.1
    let w := a.2.2
    let n := b*3077
    let l := b*1396
    let f := zzApply n s (b*r) (-z) x
    let v := k + tEdge b s z r w
    let k' := if v=0 then 0 else (r*k + zzApply l s (b*r) (-z) v) &&& (2^l-1)
    ((r*x+f) &&& (2^n-1), k', (r,f &&& (2^l-1))::w)
def tCalc (b : ℕ) (s : List ℕ) (z : ℤ) (rs : List ℕ) : ℕ :=
  let a := tPass b s z rs
  let k := if z = 1 then 2^(b*1396)-(a.2.1 &&& (2^(b*1396)-1)) else a.2.1
  (a.1 + (k <<< (b*1681))) &&& (2^(b*3077)-1)

variable {b : ℕ} {s : List ℕ} {z : ℤ} {p : ℕ}

lemma edge_term {v : ℕ} {a w : ℤ} (q : ℕ) (h : (v:ℤ) ≡ a*w [ZMOD U b]) :
    ((if q*p ≤ 3076 then v <<< ((q*p-1681)*b) else 0 : ℕ) : ℤ) ≡
      edge b q p * a * w [ZMOD U b] := by
  unfold edge
  split
  · rw [Nat.shiftLeft_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      mul_comm (v:ℤ),mul_assoc]
    exact h.mul_left _
  · simp
lemma part_term {v : ℕ} {a : ℤ}
    (hb : 0 < b) (hs : s.Nodup) (hp : ∀ i ∈ s.toFinset, Nat.Prime i)
    (hr : 0 < p) (h : (v:ℤ) ≡ a [ZMOD U b]) (z : ℤ) :
    ((if v = 0 then 0 else p*v + zzApply (b*1396) s (b*p) (-z) v : ℕ) : ℤ) ≡
      ((p:ℤ) + F b s z p) * a [ZMOD U b] := by
  refine Int.ModEq.trans ?_ (h.mul_left _)
  split
  · rename_i h'
    simp [h']
  · rw [Nat.cast_add,Nat.cast_mul,add_mul]
    exact (applyLow hb hs hp hr z v).add_left _
lemma k_term {x y : ℕ} {a c : ℤ}
    (hb : 0 < b) (hs : s.Nodup) (hp : ∀ i ∈ s.toFinset, Nat.Prime i)
    (hr : 0 < p) (hx : (x:ℤ) ≡ a [ZMOD U b]) (hy : (y:ℤ) ≡ c [ZMOD U b]) (z : ℤ) :
    ((if x+y = 0 then 0 else
      (p*x + zzApply (b*1396) s (b*p) (-z) (x+y)) &&& (2^(b*1396)-1) : ℕ) : ℤ) ≡
      p*a + F b s z p * (a+c) [ZMOD U b] := by
  refine Int.ModEq.trans ?_ ((hx.mul_left (p:ℤ)).add ((hx.add hy).mul_left _))
  split
  · rename_i h
    have h1 : x = 0 := by omega
    have h2 : y = 0 := by omega
    simp [h1,h2]
  · refine (zzMask _ _).trans ?_
    rw [Nat.cast_add,Nat.cast_mul,← Nat.cast_add]
    exact (applyLow hb hs hp hr z (x+y)).add_left _
lemma pass_spec (hb : 0 < b) (hs : s.Nodup) (hp : ∀ i ∈ s.toFinset, Nat.Prime i)
    (z : ℤ) (rs : List ℕ) (hr : ∀ i ∈ rs, 0 < i) :
    let t := tPass b s z rs
    (t.1:ℤ) ≡ A (F b s z) rs [ZMOD N b] ∧
    (t.2.1:ℤ) ≡ K b (F b s z) rs [ZMOD U b] ∧
    ∀ q, (tEdge b s z q t.2.2:ℤ) ≡ E b (F b s z) q rs [ZMOD U b] := by
  induction rs with
  | nil => simp [tPass,A,E,K,tEdge]
  | cons p rs ih =>
    have hr' := hr p List.mem_cons_self
    obtain ⟨ha,hk,he⟩ := ih (fun i hi => hr i (List.mem_cons_of_mem _ hi))
    let x := (tPass b s z rs).1
    have hf := (applyHigh hb hs hp hr' z x).trans (ha.mul_left (F b s z p))
    dsimp only [tPass,A,E,K]
    refine ⟨?_,k_term hb hs hp hr' hk (he p) z,fun q => ?_⟩
    · refine (zzMask _ _).trans ?_
      rw [Nat.cast_add,Nat.cast_mul,add_mul]
      exact (ha.mul_left _).add hf
    · rw [tEdge]
      refine (zzMask _ _).trans ?_
      rw [Nat.cast_add]
      exact (part_term hb hs hp hr' (he q) z).add
        (edge_term q ((zzMask _ _).trans (hf.of_dvd (u_dvd b))))
lemma signed_shift (k : ℕ) (hz : z = 1 ∨ z = -1) {a : ℤ} (h : (k:ℤ) ≡ a [ZMOD U b]) :
    (((if z = 1 then 2^(b*1396)-(k &&& (2^(b*1396)-1)) else k) <<< (b*1681) : ℕ) : ℤ) ≡
      delta b z * a [ZMOD N b] := by
  refine Int.ModEq.trans ?_ (delta_lift h z)
  rw [Nat.shiftLeft_eq,Nat.cast_mul]
  rcases hz with rfl|rfl
  · rw [if_pos rfl,Nat.cast_pow,Nat.cast_ofNat]
    have hh := delta_lift ((zzNeg (b*1396) k).trans Int.ModEq.rfl) (-1)
    unfold delta at *
    simpa only [neg_neg,one_mul,neg_one_mul,mul_neg,neg_mul,mul_comm] using hh
  · rw [if_neg (by decide : (-1:ℤ) ≠ 1),Nat.cast_pow,Nat.cast_ofNat]
    unfold delta
    rw [neg_neg,one_mul,mul_comm]
lemma calc_spec (hb : 0 < b) (hs : s.Nodup) (hp : ∀ i ∈ s.toFinset, Nat.Prime i)
    (hz : z = 1 ∨ z = -1) (rs : List ℕ) (hr : ∀ i ∈ rs, 0 < i) :
    (tCalc b s z rs : ℤ) ≡ T b s z rs [ZMOD N b] := by
  obtain ⟨ha,hk,_⟩ := pass_spec hb hs hp z rs hr
  unfold tCalc T
  dsimp only
  refine (zzMask _ _).trans ?_
  rw [Nat.cast_add]
  exact ha.add (signed_shift _ hz hk)
end Moeller.Turbo

namespace Moeller.Turbo

lemma mask_lt (n x : ℕ) : x &&& (2^n-1) < 2^n := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)
lemma avg_lt (b : ℕ) (s : List ℕ) (z : ℤ) (u : List ℕ) {x : ℕ}
    (hx : x < 2^(b*3077)) : zzAvg b 3076 s z u x < 2^(b*3077) := by
  induction u generalizing x with
  | nil => exact hx
  | cons r rs ih =>
    rw [zzAvg]
    exact ih (mask_lt _ _)
lemma turbo_eq (b : ℕ) (s : List ℕ) (z : ℤ) (hb : 0 < b)
    (hs : s.Nodup) (hp : ∀ p ∈ s.toFinset, Nat.Prime p)
    (hz : z = 1 ∨ z = -1) (hd : ∀ p ∈ s, p < 41) :
    zzTree b 3076 z [41,43,47,53] s [59,61,67,71,73,79,83] =
      tCalc b s z [41,43,47,53,59,61,67,71,73,79,83] := by
  let qs : List ℕ := [41,43,47,53]
  let u : List ℕ := [59,61,67,71,73,79,83]
  have ha : ∀ p ∈ qs, Nat.Prime p ∧ 41 ≤ p := by decide
  have hu : ∀ p ∈ u, 59 ≤ p := by decide
  have hd' : ∀ p ∈ s, ∀ r ∈ qs, p < r :=
    fun p h r hr => (hd p h).trans_le (ha r hr).2
  have h := T_correct hb hz hs hp ha (by decide) hd' hu
  have hh := h.trans (calc_spec hb hs hp hz (qs++u) (by decide)).symm
  have hun : ((2^(b*3077) : ℕ) : ℤ) = N b := by rw [Nat.cast_pow,Nat.cast_ofNat]
  rw [← hun] at hh
  refine (Int.natCast_modEq_iff.mp hh).eq_of_lt_of_lt ?_ ?_
  · dsimp only [qs]
    rw [zzTree]
    exact avg_lt _ _ _ _ (mask_lt _ _)
  · exact mask_lt _ _
end Moeller.Turbo

/-! At depth three only shifted factors remain in the tree. Use radius 255/256
    to check the residual with a smaller radix before widening each octant. -/
namespace Moeller.Narrow
open Finset

def wBase : ℚ := 255/256

lemma wBase_pos : 0 < wBase := by
  norm_num [wBase]

lemma wBase_lt : wBase < 1 := by
  norm_num [wBase]

def wMass (L p : ℕ) (f : ℕ → ℤ) : ℚ :=
  ∑ i ∈ range (L+1), (↑|f i| : ℚ) * wBase^(p*i)

lemma wMass_nonneg (L p : ℕ) (f : ℕ → ℤ) : 0 ≤ wMass L p f := by
  have h := wBase_pos
  exact sum_nonneg fun _ _ => by positivity

lemma wMass_lower (L : ℕ) (f : ℕ → ℤ) :
    (mass L f : ℚ) * wBase^L ≤ wMass L 1 f := by
  simp only [mass, wMass, Int.cast_sum, sum_mul, one_mul]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact pow_le_pow_of_le_one wBase_pos.le wBase_lt.le (Nat.le_of_lt_succ (mem_range.mp hi))

lemma wMass_conv (L p : ℕ) (f g : ℕ → ℤ) :
    wMass L p (conv f g) ≤ wMass L p f * wMass L p g := by
  unfold wMass conv
  have hr := wBase_pos
  let a (i : ℕ) := (↑|f i| : ℚ) * wBase^(p*i)
  let b (j : ℕ) := (↑|g j| : ℚ) * wBase^(p*j)
  calc
    _ ≤ ∑ j ∈ range (L+1), ∑ i ∈ range (j+1), a i * b (j-i) := by
      refine sum_le_sum fun j _ => ?_
      refine (mul_le_mul_of_nonneg_right (Int.cast_le.mpr (abs_sum_le_sum_abs _ _))
        (pow_nonneg hr.le _)).trans ?_
      rw [Int.cast_sum, sum_mul]
      refine le_of_eq (sum_congr rfl fun i hi => ?_)
      have hij := Nat.le_of_lt_succ (mem_range.mp hi)
      have he : p*j = p*i + p*(j-i) := by rw [← Nat.mul_add, Nat.add_sub_of_le hij]
      rw [abs_mul, Int.cast_mul, he, pow_add]
      exact mul_mul_mul_comm _ _ _ _
    _ = ∑ i ∈ range (L+1), ∑ j ∈ range (L+1-i), a i * b j :=
      sum_range_diag_flip (L+1) (fun i j => a i * b j)
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ i))
        (fun _ _ _ => by positivity)

lemma wMass_prod {ι : Type} (L p : ℕ) (f : ι → ℕ → ℤ) (l : List ι) :
    wMass L p (convProd f l) ≤ (l.map (fun i => wMass L p (f i))).prod := by
  induction l with
  | nil => simp [convProd, wMass, apply_ite abs, ite_mul]
  | cons i l ih =>
    rw [convProd, List.map_cons, List.prod_cons]
    exact (wMass_conv _ _ _ _).trans (mul_le_mul_of_nonneg_left ih (wMass_nonneg _ _ _))

lemma wStride (L : ℕ) {m : ℕ} (hm : m ≠ 0) (f : ℕ → ℚ) :
    (∑ i ∈ range (L+1) with m ∣ i, f i) = ∑ k ∈ range (L/m+1), f (m*k) := by
  symm
  have hp := Nat.pos_of_ne_zero hm
  refine sum_bij' (fun k _ => m*k) (fun i _ => i/m) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), dvd_mul_right _ _⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp (Nat.le_of_lt_succ (mem_range.mp hk))
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1))))
  · exact fun k _ => Nat.mul_div_cancel_left k hp
  · exact fun i hi => Nat.mul_div_cancel' (mem_filter.mp hi).2
  · exact fun _ _ => rfl

def wFactor (L p m : ℕ) : ℚ := if m ≤ L then (1-wBase^(p*m))⁻¹ else 1

lemma wFactor_one (L p m : ℕ) (hp : p ≠ 0) (hm : m ≠ 0) : 1 ≤ wFactor L p m := by
  unfold wFactor
  split
  · have h := pow_lt_one₀ wBase_pos.le wBase_lt (mul_ne_zero hp hm)
    exact (one_le_inv₀ (sub_pos.mpr h)).mpr (sub_le_self _ (pow_nonneg wBase_pos.le _))
  · exact le_rfl

lemma wMass_bin (L p : ℕ) {m : ℕ} (hp : p ≠ 0) (hm : m ≠ 0) (z : ℤ) :
    wMass L p (binAt m z) ≤ wFactor L p m := by
  unfold wMass
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (Int.cast_le.mpr (bin_abs_le hm z i)) (pow_nonneg wBase_pos.le _)).trans ?_
  simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, zero_mul, one_mul,
    ← sum_filter, wStride L hm, ← Nat.mul_assoc, pow_mul wBase (p*m)]
  unfold wFactor
  split
  · have h := pow_lt_one₀ wBase_pos.le wBase_lt (mul_ne_zero hp hm)
    rw [range_eq_Ico]
    simpa only [pow_zero, one_div] using
      (geom_sum_Ico_le_of_lt_one (m := 0) (n := L/m+1) (pow_nonneg wBase_pos.le _) h)
  · rename_i h
    simp [Nat.div_eq_of_lt (lt_of_not_ge h)]

def wBound (L p : ℕ) (a : Finset ℕ) : ℚ :=
  ∏ v ∈ a.powerset, wFactor L p (∏ q ∈ v, q)

lemma wBound_one (L p : ℕ) {a : Finset ℕ} (hp : p ≠ 0) (ha : ∀ q ∈ a, Nat.Prime q) :
    1 ≤ wBound L p a := by
  refine one_le_prod fun v hv => wFactor_one _ _ _ hp (prod_ne_zero_iff.mpr ?_)
  exact fun q hq => (ha q (mem_powerset.mp hv hq)).ne_zero

lemma wBound_mono {s a : Finset ℕ} (ha : ∀ p ∈ a, Nat.Prime p)
    (hs : s ⊆ a) (L p : ℕ) (hp : p ≠ 0) : wBound L p s ≤ wBound L p a := by
  have h : ∀ v ∈ a.powerset, 1 ≤ wFactor L p (∏ q ∈ v, q) := by
    intro v hv
    exact wFactor_one _ _ _ hp (prod_ne_zero_iff.mpr
      fun q hq => (ha q (mem_powerset.mp hv hq)).ne_zero)
  have hm := powerset_mono.mpr hs
  exact prod_le_prod_of_subset_of_one_le hm
    (fun v hv => zero_le_one.trans (h v (hm hv))) (fun v hv _ => h v hv)

lemma wMass_polyS {s a : Finset ℕ} (ha : ∀ p ∈ a, Nat.Prime p)
    (hs : s ⊆ a) (L p : ℕ) (hp : p ≠ 0) (z : ℤ) :
    wMass L p (polyS s z) ≤ wBound L p a := by
  refine le_trans ?_ (wBound_mono ha hs L p hp)
  have h := wMass_prod L p (termAt z) (supports s)
  rw [← List.prod_toFinset _ (supports_nd s), supports_set] at h
  refine h.trans (prod_le_prod (fun _ _ => wMass_nonneg _ _ _) ?_)
  intro v hv
  have hm : (∏ q ∈ v, q) ≠ 0 := prod_ne_zero_iff.mpr
    fun q hq => (ha q (hs (mem_powerset.mp hv hq))).ne_zero
  exact wMass_bin L p hp hm _

def wRaw : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], n, p => if 1 ≤ n then (256^p,256^p - 255^p) else 1
  | q :: qs, n, p =>
    if n < q then wRaw qs n p else wRaw qs n p * wRaw qs (n/q) (p*q)

def wAdd (a : ℕ × ℕ) (p : ℕ) := (a.1 + p*a.2, a.2)

def wVal (a : ℕ × ℕ) : ℚ := (a.1 : ℚ) / (a.2 : ℚ)

lemma wVal_mul (a b : ℕ × ℕ) : wVal (a*b) = wVal a * wVal b := by
  simp only [wVal, Prod.fst_mul, Prod.snd_mul, Nat.cast_mul, div_mul_div_comm]

lemma wVal_prod (s : Finset ℕ) (f : ℕ → ℕ × ℕ) :
    wVal (∏ q ∈ s, f q) = ∏ q ∈ s, wVal (f q) := by
  simp only [wVal, Prod.fst_prod, Prod.snd_prod, Nat.cast_prod, prod_div_distrib]

lemma wVal_add (a : ℕ × ℕ) (p : ℕ) (h : 1 ≤ wVal a) :
    wVal (wAdd a p) = wVal a + (p : ℚ) := by
  have hd : (a.2 : ℚ) ≠ 0 := by
    intro he
    simp only [wVal, he, div_zero] at h
    exact (not_le.mpr zero_lt_one) h
  simp only [wVal, wAdd, Nat.cast_add, Nat.cast_mul, div_add' _ _ _ hd]

lemma wVal_nil (n p : ℕ) : wVal (wRaw [] n p) = wBound n p ∅ := by
  simp only [wRaw, wBound, powerset_empty, prod_singleton, prod_empty, wFactor, mul_one]
  split
  · have h : (255 : ℕ)^p ≤ 256^p := Nat.pow_le_pow_left (by decide) _
    simp only [wVal, Nat.cast_sub h, Nat.cast_pow, Nat.cast_ofNat, wBase, div_pow,
      one_sub_div (by positivity : (256 : ℚ)^p ≠ 0), inv_div]
  · simp [wVal]

lemma wBound_insert (n p : ℕ) {q : ℕ} {a : Finset ℕ} (hq : q ∉ a) (hq' : 0 < q) :
    wBound n p (insert q a) = wBound n p a * wBound (n/q) (p*q) a := by
  unfold wBound
  rw [prod_powerset_insert hq]
  congr 1
  refine prod_congr rfl fun v hv => ?_
  rw [prod_insert (notMem_mono (mem_powerset.mp hv) hq)]
  unfold wFactor
  simp only [Nat.le_div_iff_mul_le hq', Nat.mul_comm (∏ r ∈ v, r) q, Nat.mul_assoc]

lemma wBound_zero (p : ℕ) {a : Finset ℕ} (ha : ∀ q ∈ a, Nat.Prime q) :
    wBound 0 p a = 1 := by
  refine prod_eq_one fun v hv => ?_
  have h : 0 < ∏ q ∈ v, q :=
    prod_pos fun q hq => (ha q (mem_powerset.mp hv hq)).pos
  simp [wFactor, not_le.mpr h]

lemma wRaw_spec {qs : List ℕ} (h : qs.Nodup) (hp : ∀ q ∈ qs.toFinset, Nat.Prime q)
    (n p : ℕ) : wVal (wRaw qs n p) = wBound n p qs.toFinset := by
  induction qs generalizing n p with
  | nil => exact wVal_nil n p
  | cons q qs ih =>
    obtain ⟨hq, ht⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons] at hp ⊢
    have hq' := (hp q (mem_insert_self _ _)).pos
    have hu : ∀ r ∈ qs.toFinset, Nat.Prime r :=
      fun r hr => hp r (mem_insert_of_mem hr)
    rw [wBound_insert n p (by simpa using hq) hq', wRaw]
    split
    · rename_i hn
      rw [Nat.div_eq_of_lt hn, wBound_zero _ hu, mul_one, ih ht hu]
    · rw [wVal_mul, ih ht hu, ih ht hu]

lemma wCross {A K N D : ℕ} {x : ℕ × ℕ} (hn : 0 < N) (h : A*N*x.1 < K*D*x.2) :
    (A : ℚ) * wVal x < K * ((D : ℚ)/N) := by
  have hd : 0 < x.2 := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, mul_zero] at h
    exact Nat.not_lt_zero _ h
  rw [wVal, ← mul_div_assoc, ← mul_div_assoc,
    div_lt_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hn),
    mul_right_comm _ (x.1 : ℚ) (N : ℚ)]
  exact_mod_cast h


end Moeller.Narrow

namespace Moeller.Narrow
open Finset

def qlist : List ℕ := [31,37,41,43,47,53]
def ulist : List ℕ := [59,61,67,71,73,79,83,89,97,101,103]

def term (L p : ℕ) : ℚ := wBound (L/p) p small3076 + p
def limit (L : ℕ) (l : List ℕ) : ℚ := (l.map (term L)).prod

def value (p : ℕ) := wAdd (wRaw wPrimes (3076/p) p) p
def estimate := (qlist.map value).prod * (ulist.map value).prod

lemma term_pos (L p : ℕ) (hp : p ≠ 0) : 0 ≤ term L p := by
  have h := wBound_one (L/p) p hp small3076_prime
  exact add_nonneg (zero_le_one.trans h) (Nat.cast_nonneg _)

lemma limit_nonneg (L : ℕ) {u : List ℕ} (hu : ∀ p ∈ u, p ≠ 0) :
    0 ≤ limit L u := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact term_pos _ _ (hu p hp)

lemma value_spec (p : ℕ) (hp : p ≠ 0) : wVal (value p) = term 3076 p := by
  have he : wPrimes.toFinset = small3076 := by decide
  have h : wVal (wRaw wPrimes (3076/p) p) = wBound (3076/p) p small3076 := by
    rw [← he]
    exact wRaw_spec (by decide) (he.symm ▸ small3076_prime) _ _
  have hb := wBound_one (3076/p) p hp small3076_prime
  rw [← h] at hb
  rw [value,wVal_add _ p hb,h,term]

lemma value_prod {u : List ℕ} (hu : ∀ p ∈ u, p ≠ 0) :
    wVal (u.map value).prod = limit 3076 u := by
  unfold limit
  induction u with
  | nil => simp [wVal]
  | cons p ps ih =>
    rw [List.map_cons,List.prod_cons,wVal_mul,value_spec p (hu p (by simp))]
    rw [ih (fun r hr => hu _ (by simp [hr])),List.map_cons,List.prod_cons]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
lemma numeric : 2 * 256^3076 * estimate.1 < 2^133 * 255^3076 * estimate.2 := by
  decide +kernel

lemma limit_bound : 2 * (limit 3076 qlist * limit 3076 ulist) <
    (2 : ℚ)^133 * wBase^3076 := by
  have h := wCross (x := estimate) (by decide +kernel) numeric
  rw [estimate,wVal_mul,value_prod (by decide : ∀ p ∈ qlist, p ≠ 0),
    value_prod (by decide : ∀ p ∈ ulist, p ≠ 0)] at h
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h
  rw [wBase,div_pow]
  exact h

def shift (q : ℕ) (f : ℕ → ℤ) (i : ℕ) := if q ∣ i then f (i/q) else 0
def step (s : List ℕ) (z : ℤ) (q : ℕ) (x y : ℕ → ℤ) (i : ℕ) :=
  (q : ℤ) * x i + conv y (shift q (polyS s.toFinset (-z))) i

def avg (s : List ℕ) (z : ℤ) : List ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | [], x => x
  | p::ps, x => avg s z ps (step s z p x x)

def tree (L : ℕ) (z : ℤ) : List ℕ → List ℕ → List ℕ → ℕ → ℤ
  | [], s, u => avg s z u (fun j => if j = 0 then 1 else 0)
  | q::qs, s, u =>
    let v := u.filter fun p => p*q ≤ L
    let w := u.filter fun p => L < p*q
    avg s z w (step s z q (tree L z qs s v) (tree L z qs (q::s) v))

lemma shift_mass (L : ℕ) {q : ℕ} (hq : q ≠ 0) (f : ℕ → ℤ) :
    wMass L 1 (shift q f) = wMass (L/q) q f := by
  simp only [wMass, shift, apply_ite abs, abs_zero, Int.cast_ite, Int.cast_zero, ite_mul,
    zero_mul, one_mul, ← sum_filter, wStride L hq,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq)]

lemma lin_mass (L q : ℕ) (x y : ℕ → ℤ) :
    wMass L 1 (fun i => q * x i + y i) ≤ (q:ℚ) * wMass L 1 x + wMass L 1 y := by
  unfold wMass
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_right (Int.cast_le.mpr (abs_add_le _ _))
    (pow_nonneg wBase_pos.le _)).trans ?_
  simp only [abs_mul, Int.cast_add, Int.cast_mul, Nat.abs_cast, Int.cast_natCast, add_mul,
    mul_assoc,le_refl]

lemma step_mass {L q : ℕ} {s : List ℕ} (hs : s.toFinset ⊆ small3076)
    (z : ℤ) (hq : q ≠ 0) {x y : ℕ → ℤ} {K : ℚ}
    (hx : wMass L 1 x ≤ K) (hy : wMass L 1 y ≤ K) :
    wMass L 1 (step s z q x y) ≤ term L q * K := by
  refine (lin_mass L q x _).trans ?_
  have hh := wMass_polyS small3076_prime hs (L/q) q hq (-z)
  have h2 := wMass_conv L 1 y (shift q (polyS s.toFinset (-z)))
  rw [shift_mass L hq] at h2
  rw [term,add_mul,add_comm (_ * K),mul_comm (wBound ..)]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
    (h2.trans (mul_le_mul hy hh (wMass_nonneg _ _ _) ((wMass_nonneg _ _ _).trans hy)))

lemma avg_mass (L : ℕ) {s u : List ℕ} (hs : s.toFinset ⊆ small3076)
    (z : ℤ) (hu : ∀ p ∈ u, p ≠ 0) (x : ℕ → ℤ) :
    wMass L 1 (avg s z u x) ≤ limit L u * wMass L 1 x := by
  induction u generalizing x with
  | nil => simp [avg,limit]
  | cons p ps ih =>
    have hp := hu p (List.mem_cons_self ..)
    have ht : ∀ p ∈ ps, p ≠ 0 := fun r hr => hu r (List.mem_cons_of_mem p hr)
    have hm : wMass L 1 (step s z p x x) ≤ term L p * wMass L 1 x :=
      step_mass hs z hp le_rfl le_rfl
    rw [avg]
    refine (ih ht _).trans ((mul_le_mul_of_nonneg_left hm (limit_nonneg L ht)).trans ?_)
    simp only [limit,List.map_cons,List.prod_cons]
    exact le_of_eq (by ring)

lemma lim_split (L q : ℕ) (u : List ℕ) :
    limit L (u.filter fun p => p*q ≤ L) * limit L (u.filter fun p => L < p*q) =
      limit L u := by
  simpa only [limit, not_le] using
    (List.prod_map_filter_mul_prod_map_filter_not (fun p => p*q ≤ L) (term L) u)

end Moeller.Narrow

namespace Moeller.Narrow
open Finset

structure Ok (s qs : List ℕ) : Prop where
  left : s.toFinset ⊆ small3076
  right : qs.toFinset ⊆ small3076
  nodup : s.Nodup
  distinct : qs.Nodup
  apart : Disjoint qs.toFinset s.toFinset

lemma ok_split {s qs : List ℕ} {q : ℕ} (h : Ok s (q::qs)) :
    Ok s qs ∧ Ok (q::s) qs ∧ q ≠ 0 := by
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  rw [List.toFinset_cons] at hb he
  obtain ⟨hq,hr⟩ := insert_subset_iff.mp hb
  obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
  have hn' : q ∉ s.toFinset := fun hq' => disjoint_left.mp he (mem_insert_self ..) hq'
  have hh := Disjoint.mono_left (subset_insert q qs.toFinset) he
  refine ⟨⟨ha,hr,hc,ht,hh⟩,⟨?_,hr,?_,ht,?_⟩,(small3076_prime q hq).ne_zero⟩
  · rw [List.toFinset_cons]
    exact insert_subset_iff.mpr ⟨hq,ha⟩
  · exact List.nodup_cons.mpr ⟨by simpa using hn',hc⟩
  · rw [List.toFinset_cons,disjoint_insert_right]
    exact ⟨by simpa using hn,hh⟩

lemma filter_pos {u : List ℕ} (hu : ∀ p ∈ u, p ≠ 0) {f : ℕ → Bool} :
    ∀ p ∈ u.filter f, p ≠ 0 := fun p hp => hu p (List.mem_filter.mp hp).1

lemma tree_mass (L : ℕ) {s qs u : List ℕ} (z : ℤ)
    (h : Ok s qs) (hu : ∀ p ∈ u, p ≠ 0) :
    wMass L 1 (tree L z qs s u) ≤ limit L qs * limit L u := by
  induction qs generalizing s u with
  | nil =>
    rw [tree]
    exact (avg_mass L h.left z hu _).trans (by simp [limit, wMass, apply_ite abs, ite_mul])
  | cons q qs ih =>
    obtain ⟨hx,hy,hq⟩ := ok_split h
    let v := u.filter fun p => decide (p*q ≤ L)
    let w := u.filter fun p => decide (L < p*q)
    have hv : ∀ p ∈ v, p ≠ 0 := filter_pos hu
    have hw : ∀ p ∈ w, p ≠ 0 := filter_pos hu
    have hm := step_mass h.left z hq (ih hx hv) (ih hy hv)
    rw [tree]
    refine (avg_mass L h.left z hw _).trans ((mul_le_mul_of_nonneg_left hm
      (limit_nonneg _ hw)).trans ?_)
    have ht : limit L (q::qs) = term L q * limit L qs := by simp [limit]
    rw [ht,← lim_split L q u]
    exact le_of_eq (by unfold v w; ring)

lemma end_mass {s : List ℕ} (z : ℤ) (h : Ok s qlist) :
    2 * mass 3076 (tree 3076 z qlist s ulist) < (2:ℤ)^133 := by
  have hm := tree_mass 3076 z h (by decide : ∀ p ∈ ulist, p ≠ 0)
  have hb := mul_le_mul_of_nonneg_left ((wMass_lower _ _).trans hm) (by norm_num : (0 : ℚ) ≤ 2)
  rw [← mul_assoc] at hb
  have hf := (mul_lt_mul_iff_left₀ (pow_pos wBase_pos 3076)).mp (hb.trans_lt limit_bound)
  exact_mod_cast hf

lemma shift_encode (B : ℤ) (L : ℕ) {q : ℕ} (hq : q ≠ 0) (f : ℕ → ℤ) :
    encode B L (shift q f) = encode (B^q) (L/q) f := by
  simp only [encode, shift, ite_mul, zero_mul, ← sum_filter, sum_lift_indices L hq,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq), pow_mul]

lemma shift_prod {b q : ℕ} (hb : 0 < b) (hq : q ≠ 0) (L : ℕ) {s : List ℕ}
    (hs : s.toFinset ⊆ small3076) (z : ℤ) :
    encode ((2:ℤ)^b) L (shift q (polyS s.toFinset z)) ≡
      zzProd (b*(L+1)) (b*q) s.toFinset z [ZMOD (2:ℤ)^(b*(L+1))] := by
  have hp := Nat.pos_of_ne_zero hq
  have h : L + 1 ≤ q * (L / q + 1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hsp : ∀ p ∈ s.toFinset, Nat.Prime p := fun p hm => small3076_prime p (hs hm)
  have hh := encode_polyS (((2:ℤ)^b)^q) (L/q) hsp z
  rw [← pow_mul] at hh
  have hx := hh.of_dvd (pow_dvd_pow ((2:ℤ)^b) h)
  rw [← pow_mul] at hx
  rw [shift_encode _ _ hq]
  exact hx.trans (zzProd_packS hb hp L s.toFinset z).symm

lemma step_encode {b q L : ℕ} (hb : 0 < b) (hq : q ≠ 0) {s : List ℕ}
    (hs : s.toFinset ⊆ small3076) (hd : s.Nodup) (z : ℤ)
    {x y : ℕ → ℤ} {a d : ℕ}
    (hx : encode (2^b) L x ≡ (a : ℤ) [ZMOD (2:ℤ)^(b*(L+1))])
    (hy : encode (2^b) L y ≡ (d : ℤ) [ZMOD (2:ℤ)^(b*(L+1))]) :
    encode (2^b) L (step s z q x y) ≡
      (((q*a + zzApply (b*(L+1)) s (b*q) (-z) d) &&& (2^(b*(L+1))-1) : ℕ) : ℤ)
      [ZMOD (2:ℤ)^(b*(L+1))] := by
  have hsp : ∀ p ∈ s.toFinset, Nat.Prime p := fun p hm => small3076_prime p (hs hm)
  have hm := encode_conv ((2:ℤ)^b) L y (shift q (polyS s.toFinset (-z)))
  rw [← pow_mul] at hm
  have hv := (hx.mul_left q).add (hm.trans (hy.mul (shift_prod hb hq L hs (-z))))
  refine Int.ModEq.trans ?_
    (zzUpdate hd hsp _ q (Nat.mul_pos hb (Nat.pos_of_ne_zero hq)) (-z) a d).symm
  simpa only [step,encode,add_mul,mul_assoc,sum_add_distrib,mul_sum] using hv

lemma avg_encode {b L : ℕ} (hb : 0 < b) {s u : List ℕ}
    (hs : s.toFinset ⊆ small3076) (hd : s.Nodup) (hu : ∀ p ∈ u, p ≠ 0) (z : ℤ)
    {x : ℕ → ℤ} {a : ℕ}
    (hx : encode (2^b) L x ≡ (a : ℤ) [ZMOD (2:ℤ)^(b*(L+1))]) :
    encode (2^b) L (avg s z u x) ≡ (zzAvg b L s z u a : ℤ)
      [ZMOD (2:ℤ)^(b*(L+1))] := by
  induction u generalizing x a with
  | nil => exact hx
  | cons p ps ih =>
    rw [avg,zzAvg]
    exact ih (fun r hr => hu r (List.mem_cons_of_mem p hr))
      (step_encode hb (hu p (List.mem_cons_self ..)) hs hd z hx hx)

lemma tree_encode {b L : ℕ} (hb : 0 < b) {s qs u : List ℕ}
    (h : Ok s qs) (hu : ∀ p ∈ u, p ≠ 0) (z : ℤ) :
    encode (2^b) L (tree L z qs s u) ≡ (zzTree b L z qs s u : ℤ)
      [ZMOD (2:ℤ)^(b*(L+1))] := by
  induction qs generalizing s u with
  | nil =>
    rw [tree,zzTree]
    exact avg_encode hb h.left h.nodup hu z (by simp [encode,ite_mul])
  | cons q qs ih =>
    obtain ⟨hx,hy,hq⟩ := ok_split h
    rw [tree,zzTree]
    exact avg_encode hb h.left h.nodup (filter_pos hu) z
      (step_encode hb hq h.left h.nodup z (ih hx (filter_pos hu)) (ih hy (filter_pos hu)))

end Moeller.Narrow

namespace Moeller.Narrow

lemma masked_lt (n x : ℕ) : (x &&& (2^n-1)) < 2^n := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

lemma avg_lt (b L : ℕ) (s : List ℕ) (z : ℤ) (u : List ℕ) {x : ℕ}
    (hx : x < 2^(b*(L+1))) : zzAvg b L s z u x < 2^(b*(L+1)) := by
  induction u generalizing x with
  | nil => exact hx
  | cons p ps ih =>
    rw [zzAvg]
    exact ih (masked_lt ..)

lemma tree_lt (b L : ℕ) (s : List ℕ) (z : ℤ) (q : ℕ) (qs u : List ℕ) :
    zzTree b L z (q::qs) s u < 2^(b*(L+1)) := by
  rw [zzTree]
  exact avg_lt _ _ _ _ _ (masked_lt ..)

def widen133 (x : ℕ) : ℕ :=
  let c := center (((2:ℤ)^133)^(3076+1)) x
  (fwFast 133 311 12 c % ((2:ℤ)^311)^(3076+1)).toNat

lemma eq_of_remainder {m v : ℤ} {x : ℕ} (h : v ≡ (x:ℤ) [ZMOD m]) (hlt : (x:ℤ) < m) :
    (v % m).toNat = x := by
  rw [show v % m = (x:ℤ) % m from h, Int.emod_eq_of_lt (by positivity) hlt,
    Int.toNat_natCast]

lemma tree_widen {s : List ℕ} (h : Ok s qlist) (z : ℤ) :
    widen133 (zzTree 133 3076 z qlist s ulist) = zzTree 311 3076 z qlist s ulist := by
  have hu : ∀ p ∈ ulist, p ≠ 0 := by decide
  have h1 := tree_encode (L := 3076) (by decide : 0 < 133) h hu z
  have h2 := tree_encode (L := 3076) (by decide : 0 < 311) h hu z
  rw [pow_mul] at h1 h2
  unfold widen133
  dsimp only
  rw [fwFast_encode (by decide : 0 < 133) (by decide : 133 ≤ 311)
    (by decide : 3076 + 1 ≤ 2^12) (end_mass z h) h1]
  apply eq_of_remainder h2
  rw [← pow_mul]
  exact_mod_cast (tree_lt 311 3076 s z 31 [37,41,43,47,53] ulist)

end Moeller.Narrow

namespace Moeller.Job

def tailPrefix : List ℕ := [3,5,7,11,13,17,19,23,29,31,37]

lemma tailPrefix_prime : ∀ p ∈ tailPrefix, Nat.Prime p := by
  decide

lemma tailPrefix_lt : ∀ p ∈ tailPrefix, p < 41 := by
  decide

def tailReady (t : Job) : Prop :=
  0 < t.b ∧ t.L = 3076 ∧ t.qs = [41,43,47,53] ∧ t.u = [59,61,67,71,73,79,83] ∧
  t.s.Nodup ∧ (t.z = 1 ∨ t.z = -1) ∧ (∀ p ∈ t.s, p ∈ tailPrefix)

instance (t : Job) : Decidable t.tailReady := by
  unfold tailReady
  infer_instance

def tailRun (t : Job) : ℕ :=
  if t.tailReady then Turbo.tCalc t.b t.s t.z [41,43,47,53,59,61,67,71,73,79,83]
  else t.run

lemma tailRun_eq (t : Job) : t.run = t.tailRun := by
  unfold tailRun
  split
  · rename_i h
    obtain ⟨hb,hL,hq,hu,hs,hz,hd⟩ := h
    unfold run
    rw [hL,hq,hu]
    exact Turbo.turbo_eq _ _ _ hb hs
      (fun p hp => tailPrefix_prime p (hd p (List.mem_toFinset.mp hp))) hz
      (fun p hp => tailPrefix_lt p (hd p hp))
  · rfl

def tailLeaf (t : Job) (x : ℕ) := t.tailRun = x
instance (t : Job) (x : ℕ) : Decidable (t.tailLeaf x) :=
  inferInstanceAs (Decidable (t.tailRun = x))

lemma tailGood : good tailLeaf val := by
  exact fun t x h => (tailRun_eq t).trans h

def quad := store (pair (pair tailRun)) (read (read val))
def quadOK := verify (check (check tailLeaf)) (read (read val))

lemma four : good quadOK get := by
  exact cached (both (both tailGood))

end Moeller.Job

namespace Moeller.Job
def choices : List ℕ := [3,5,7,11,13,17,19,23,29]

abbrev narrowFit (t : Job) : Prop :=
  t.b = 311 ∧ t.L = 3076 ∧ t.qs = Narrow.qlist ∧ t.u = Narrow.ulist ∧
  t.s.Nodup ∧ ∀ p ∈ t.s, p ∈ choices

def shrink (t : Job) : Job := { t with b := 133 }
def restore (_t : Job) (x : ℕ) : ℕ := Narrow.widen133 x

lemma shrink_run (t : Job) (h : t.narrowFit) : t.restore (t.shrink.run) = t.run := by
  obtain ⟨blur,L,z,qs,s,u⟩ := t
  obtain ⟨rfl,rfl,rfl,rfl,hn,hp⟩ := h
  have hsub : s.toFinset ⊆ choices.toFinset := fun p hv =>
    List.mem_toFinset.mpr (hp _ (List.mem_toFinset.mp hv))
  have hs := hsub.trans (show choices.toFinset ⊆ small3076 by decide)
  have hd := Disjoint.mono_right hsub
    (show Disjoint Narrow.qlist.toFinset choices.toFinset by decide)
  exact Narrow.tree_widen ⟨hs,by decide,hn,by decide,hd⟩ z

def thinQuad (t : Job) := t.shrink.quad
def thinQuadOK (t : Job) (x : ℕ × _) :=
  check (check tailLeaf) t.shrink x.2 ∧
    (t.narrowFit ∧ read (read val) t.shrink x.2 = x.1)

def thinRead {α : Type} (t : Job) (v : ℕ × α) := t.restore v.1

lemma thinFour : good thinQuadOK thinRead := by
  intro t x hx
  exact (shrink_run t hx.2.1).symm.trans
    (congrArg (restore t) (four t.shrink x ⟨hx.1,hx.2.2⟩))


def parTurbo := store (parPair (parPair (pair thinQuad))) (read (read (read thinRead)))
def turboOK := verify (check (check (check thinQuadOK))) (read (read (read thinRead)))

lemma turboAll : good turboOK get := by
  exact cached (both (both (both thinFour)))

lemma certTurbo (t : Job) {c h o : ℕ} {k : ℤ} (a : _)
    (ha : t.turboOK a) (he : t.finalDigit c h o (t.get a) = k) :
    t.finalDigit c h o t.run = k := by
  rw [turboAll t a ha,he]

end Moeller.Job

namespace Moeller
namespace O1538
def t0 := outerBand 1538 outer1538 0 3
def u0x0 : List ℕ := [521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727]
def u0x1 : List ℕ := [733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947]
def u0x2 : List ℕ := [953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171]
def u0x3 : List ℕ := [1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427]
def u0x4 : List ℕ := [1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531]
def u0 := u0x0++u0x1++u0x2++u0x3++u0x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
lemma hu0 : u0.Nodup ∧ u0.toFinset = t0 ∧ ∀ p ∈ t0, Nat.Prime p := by
  refine ⟨?_,?_,fun p h => outer1538_prime p (Finset.mem_filter.mp h).1⟩ <;> decide +kernel
def v000Px0 : ℕ := eval% zzAvg 2715 1538 [] 1 u0x0 1
lemma e000Px0 : zzAvg 2715 1538 [] 1 u0x0 1 = v000Px0 := by decide +kernel
def v000Px1 : ℕ := eval% zzAvg 2715 1538 [] 1 u0x1 v000Px0
lemma e000Px1 : zzAvg 2715 1538 [] 1 u0x1 v000Px0 = v000Px1 := by decide +kernel
def v000Px2 : ℕ := eval% zzAvg 2715 1538 [] 1 u0x2 v000Px1
lemma e000Px2 : zzAvg 2715 1538 [] 1 u0x2 v000Px1 = v000Px2 := by decide +kernel
def v000Px3 : ℕ := eval% zzAvg 2715 1538 [] 1 u0x3 v000Px2
lemma e000Px3 : zzAvg 2715 1538 [] 1 u0x3 v000Px2 = v000Px3 := by decide +kernel
def v000P : ℕ := eval% zzAvg 2715 1538 [] 1 u0x4 v000Px3
lemma e000P : zzAvg 2715 1538 [] 1 u0x4 v000Px3 = v000P := by decide +kernel
lemma x000P : zzAvg 2715 1538 [] 1 u0 1 = v000P := by
  unfold u0
  simp only [ogApp,e000Px0,e000Px1,e000Px2,e000Px3,e000P]
lemma h000P : packLarge (2^2715) 1538 [].toFinset t0 1 ≡ (v000P:ℤ) [ZMOD (2^2715)^(1538+1)] := ogBand (by decide) (by decide) (by decide) hu0 x000P
def v000Mx0 : ℕ := eval% zzAvg 2715 1538 [] (-1) u0x0 1
lemma e000Mx0 : zzAvg 2715 1538 [] (-1) u0x0 1 = v000Mx0 := by decide +kernel
def v000Mx1 : ℕ := eval% zzAvg 2715 1538 [] (-1) u0x1 v000Mx0
lemma e000Mx1 : zzAvg 2715 1538 [] (-1) u0x1 v000Mx0 = v000Mx1 := by decide +kernel
def v000Mx2 : ℕ := eval% zzAvg 2715 1538 [] (-1) u0x2 v000Mx1
lemma e000Mx2 : zzAvg 2715 1538 [] (-1) u0x2 v000Mx1 = v000Mx2 := by decide +kernel
def v000Mx3 : ℕ := eval% zzAvg 2715 1538 [] (-1) u0x3 v000Mx2
lemma e000Mx3 : zzAvg 2715 1538 [] (-1) u0x3 v000Mx2 = v000Mx3 := by decide +kernel
def v000M : ℕ := eval% zzAvg 2715 1538 [] (-1) u0x4 v000Mx3
lemma e000M : zzAvg 2715 1538 [] (-1) u0x4 v000Mx3 = v000M := by decide +kernel
lemma x000M : zzAvg 2715 1538 [] (-1) u0 1 = v000M := by
  unfold u0
  simp only [ogApp,e000Mx0,e000Mx1,e000Mx2,e000Mx3,e000M]
lemma h000M : packLarge (2^2715) 1538 [].toFinset t0 (-1) ≡ (v000M:ℤ) [ZMOD (2^2715)^(1538+1)] := ogBand (by decide) (by decide) (by decide) hu0 x000M
def t1 := outerBand 1538 outer1538 3 5
def u1x0 : List ℕ := [311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499]
def u1x1 : List ℕ := [503,509]
def u1 := u1x0++u1x1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
lemma hu1 : u1.Nodup ∧ u1.toFinset = t1 ∧ ∀ p ∈ t1, Nat.Prime p := by
  refine ⟨?_,?_,fun p h => outer1538_prime p (Finset.mem_filter.mp h).1⟩ <;> decide +kernel
def v100Px0 : ℕ := eval% zzAvg 2715 1538 [] 1 u1x0 v000P
lemma e100Px0 : zzAvg 2715 1538 [] 1 u1x0 v000P = v100Px0 := by decide +kernel
def v100P : ℕ := eval% zzAvg 2715 1538 [] 1 u1x1 v100Px0
lemma e100P : zzAvg 2715 1538 [] 1 u1x1 v100Px0 = v100P := by decide +kernel
lemma x100P : zzAvg 2715 1538 [] 1 u1 v000P = v100P := by
  unfold u1
  simp only [ogApp,e100Px0,e100P]
lemma h100P : (v000P:ℤ) * packLarge (2^2715) 1538 [].toFinset t1 1 ≡ (v100P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu1 x100P
def v100Mx0 : ℕ := eval% zzAvg 2715 1538 [] (-1) u1x0 v000M
lemma e100Mx0 : zzAvg 2715 1538 [] (-1) u1x0 v000M = v100Mx0 := by decide +kernel
def v100M : ℕ := eval% zzAvg 2715 1538 [] (-1) u1x1 v100Mx0
lemma e100M : zzAvg 2715 1538 [] (-1) u1x1 v100Mx0 = v100M := by decide +kernel
lemma x100M : zzAvg 2715 1538 [] (-1) u1 v000M = v100M := by
  unfold u1
  simp only [ogApp,e100Mx0,e100M]
lemma h100M : (v000M:ℤ) * packLarge (2^2715) 1538 [].toFinset t1 (-1) ≡ (v100M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu1 x100M
def v101Px0 : ℕ := eval% zzAvg 2715 1538 [3] 1 u1x0 v000P
lemma e101Px0 : zzAvg 2715 1538 [3] 1 u1x0 v000P = v101Px0 := by decide +kernel
def v101P : ℕ := eval% zzAvg 2715 1538 [3] 1 u1x1 v101Px0
lemma e101P : zzAvg 2715 1538 [3] 1 u1x1 v101Px0 = v101P := by decide +kernel
lemma x101P : zzAvg 2715 1538 [3] 1 u1 v000P = v101P := by
  unfold u1
  simp only [ogApp,e101Px0,e101P]
lemma h101P : (v000P:ℤ) * packLarge (2^2715) 1538 [3].toFinset t1 1 ≡ (v101P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu1 x101P
def v101Mx0 : ℕ := eval% zzAvg 2715 1538 [3] (-1) u1x0 v000M
lemma e101Mx0 : zzAvg 2715 1538 [3] (-1) u1x0 v000M = v101Mx0 := by decide +kernel
def v101M : ℕ := eval% zzAvg 2715 1538 [3] (-1) u1x1 v101Mx0
lemma e101M : zzAvg 2715 1538 [3] (-1) u1x1 v101Mx0 = v101M := by decide +kernel
lemma x101M : zzAvg 2715 1538 [3] (-1) u1 v000M = v101M := by
  unfold u1
  simp only [ogApp,e101Mx0,e101M]
lemma h101M : (v000M:ℤ) * packLarge (2^2715) 1538 [3].toFinset t1 (-1) ≡ (v101M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu1 x101M
def t2 := outerBand 1538 outer1538 5 7
def u2x0 : List ℕ := [223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307]
def u2 := u2x0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
lemma hu2 : u2.Nodup ∧ u2.toFinset = t2 ∧ ∀ p ∈ t2, Nat.Prime p := by
  refine ⟨?_,?_,fun p h => outer1538_prime p (Finset.mem_filter.mp h).1⟩ <;> decide +kernel
def v200P : ℕ := eval% zzAvg 2715 1538 [] 1 u2x0 v100P
lemma e200P : zzAvg 2715 1538 [] 1 u2x0 v100P = v200P := by decide +kernel
lemma h200P : (v100P:ℤ) * packLarge (2^2715) 1538 [].toFinset t2 1 ≡ (v200P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu2 e200P
def v200M : ℕ := eval% zzAvg 2715 1538 [] (-1) u2x0 v100M
lemma e200M : zzAvg 2715 1538 [] (-1) u2x0 v100M = v200M := by decide +kernel
lemma h200M : (v100M:ℤ) * packLarge (2^2715) 1538 [].toFinset t2 (-1) ≡ (v200M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu2 e200M
def v201P : ℕ := eval% zzAvg 2715 1538 [3] 1 u2x0 v101P
lemma e201P : zzAvg 2715 1538 [3] 1 u2x0 v101P = v201P := by decide +kernel
lemma h201P : (v101P:ℤ) * packLarge (2^2715) 1538 [3].toFinset t2 1 ≡ (v201P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu2 e201P
def v201M : ℕ := eval% zzAvg 2715 1538 [3] (-1) u2x0 v101M
lemma e201M : zzAvg 2715 1538 [3] (-1) u2x0 v101M = v201M := by decide +kernel
lemma h201M : (v101M:ℤ) * packLarge (2^2715) 1538 [3].toFinset t2 (-1) ≡ (v201M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu2 e201M
def v202P : ℕ := eval% zzAvg 2715 1538 [5] 1 u2x0 v100P
lemma e202P : zzAvg 2715 1538 [5] 1 u2x0 v100P = v202P := by decide +kernel
lemma h202P : (v100P:ℤ) * packLarge (2^2715) 1538 [5].toFinset t2 1 ≡ (v202P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu2 e202P
def v202M : ℕ := eval% zzAvg 2715 1538 [5] (-1) u2x0 v100M
lemma e202M : zzAvg 2715 1538 [5] (-1) u2x0 v100M = v202M := by decide +kernel
lemma h202M : (v100M:ℤ) * packLarge (2^2715) 1538 [5].toFinset t2 (-1) ≡ (v202M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu2 e202M
def v203P : ℕ := eval% zzAvg 2715 1538 [3,5] 1 u2x0 v101P
lemma e203P : zzAvg 2715 1538 [3,5] 1 u2x0 v101P = v203P := by decide +kernel
lemma h203P : (v101P:ℤ) * packLarge (2^2715) 1538 [3,5].toFinset t2 1 ≡ (v203P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu2 e203P
def v203M : ℕ := eval% zzAvg 2715 1538 [3,5] (-1) u2x0 v101M
lemma e203M : zzAvg 2715 1538 [3,5] (-1) u2x0 v101M = v203M := by decide +kernel
lemma h203M : (v101M:ℤ) * packLarge (2^2715) 1538 [3,5].toFinset t2 (-1) ≡ (v203M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu2 e203M
def t3 := outerBand 1538 outer1538 7 11
def u3x0 : List ℕ := [149,151,157,163,167,173,179,181,191,193,197,199,211]
def u3 := u3x0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
lemma hu3 : u3.Nodup ∧ u3.toFinset = t3 ∧ ∀ p ∈ t3, Nat.Prime p := by
  refine ⟨?_,?_,fun p h => outer1538_prime p (Finset.mem_filter.mp h).1⟩ <;> decide +kernel
def v300P : ℕ := eval% zzAvg 2715 1538 [] 1 u3x0 v200P
lemma e300P : zzAvg 2715 1538 [] 1 u3x0 v200P = v300P := by decide +kernel
lemma h300P : (v200P:ℤ) * packLarge (2^2715) 1538 [].toFinset t3 1 ≡ (v300P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu3 e300P
def v300M : ℕ := eval% zzAvg 2715 1538 [] (-1) u3x0 v200M
lemma e300M : zzAvg 2715 1538 [] (-1) u3x0 v200M = v300M := by decide +kernel
lemma h300M : (v200M:ℤ) * packLarge (2^2715) 1538 [].toFinset t3 (-1) ≡ (v300M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu3 e300M
def v301P : ℕ := eval% zzAvg 2715 1538 [3] 1 u3x0 v201P
lemma e301P : zzAvg 2715 1538 [3] 1 u3x0 v201P = v301P := by decide +kernel
lemma h301P : (v201P:ℤ) * packLarge (2^2715) 1538 [3].toFinset t3 1 ≡ (v301P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu3 e301P
def v301M : ℕ := eval% zzAvg 2715 1538 [3] (-1) u3x0 v201M
lemma e301M : zzAvg 2715 1538 [3] (-1) u3x0 v201M = v301M := by decide +kernel
lemma h301M : (v201M:ℤ) * packLarge (2^2715) 1538 [3].toFinset t3 (-1) ≡ (v301M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu3 e301M
def v302P : ℕ := eval% zzAvg 2715 1538 [5] 1 u3x0 v202P
lemma e302P : zzAvg 2715 1538 [5] 1 u3x0 v202P = v302P := by decide +kernel
lemma h302P : (v202P:ℤ) * packLarge (2^2715) 1538 [5].toFinset t3 1 ≡ (v302P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu3 e302P
def v302M : ℕ := eval% zzAvg 2715 1538 [5] (-1) u3x0 v202M
lemma e302M : zzAvg 2715 1538 [5] (-1) u3x0 v202M = v302M := by decide +kernel
lemma h302M : (v202M:ℤ) * packLarge (2^2715) 1538 [5].toFinset t3 (-1) ≡ (v302M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu3 e302M
def v303P : ℕ := eval% zzAvg 2715 1538 [3,5] 1 u3x0 v203P
lemma e303P : zzAvg 2715 1538 [3,5] 1 u3x0 v203P = v303P := by decide +kernel
lemma h303P : (v203P:ℤ) * packLarge (2^2715) 1538 [3,5].toFinset t3 1 ≡ (v303P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu3 e303P
def v303M : ℕ := eval% zzAvg 2715 1538 [3,5] (-1) u3x0 v203M
lemma e303M : zzAvg 2715 1538 [3,5] (-1) u3x0 v203M = v303M := by decide +kernel
lemma h303M : (v203M:ℤ) * packLarge (2^2715) 1538 [3,5].toFinset t3 (-1) ≡ (v303M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu3 e303M
def v304P : ℕ := eval% zzAvg 2715 1538 [7] 1 u3x0 v200P
lemma e304P : zzAvg 2715 1538 [7] 1 u3x0 v200P = v304P := by decide +kernel
lemma h304P : (v200P:ℤ) * packLarge (2^2715) 1538 [7].toFinset t3 1 ≡ (v304P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu3 e304P
def v304M : ℕ := eval% zzAvg 2715 1538 [7] (-1) u3x0 v200M
lemma e304M : zzAvg 2715 1538 [7] (-1) u3x0 v200M = v304M := by decide +kernel
lemma h304M : (v200M:ℤ) * packLarge (2^2715) 1538 [7].toFinset t3 (-1) ≡ (v304M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu3 e304M
def v305P : ℕ := eval% zzAvg 2715 1538 [3,7] 1 u3x0 v201P
lemma e305P : zzAvg 2715 1538 [3,7] 1 u3x0 v201P = v305P := by decide +kernel
lemma h305P : (v201P:ℤ) * packLarge (2^2715) 1538 [3,7].toFinset t3 1 ≡ (v305P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu3 e305P
def v305M : ℕ := eval% zzAvg 2715 1538 [3,7] (-1) u3x0 v201M
lemma e305M : zzAvg 2715 1538 [3,7] (-1) u3x0 v201M = v305M := by decide +kernel
lemma h305M : (v201M:ℤ) * packLarge (2^2715) 1538 [3,7].toFinset t3 (-1) ≡ (v305M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu3 e305M
def v306P : ℕ := eval% zzAvg 2715 1538 [5,7] 1 u3x0 v202P
lemma e306P : zzAvg 2715 1538 [5,7] 1 u3x0 v202P = v306P := by decide +kernel
lemma h306P : (v202P:ℤ) * packLarge (2^2715) 1538 [5,7].toFinset t3 1 ≡ (v306P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu3 e306P
def v306M : ℕ := eval% zzAvg 2715 1538 [5,7] (-1) u3x0 v202M
lemma e306M : zzAvg 2715 1538 [5,7] (-1) u3x0 v202M = v306M := by decide +kernel
lemma h306M : (v202M:ℤ) * packLarge (2^2715) 1538 [5,7].toFinset t3 (-1) ≡ (v306M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu3 e306M
def v307P : ℕ := eval% zzAvg 2715 1538 [3,5,7] 1 u3x0 v203P
lemma e307P : zzAvg 2715 1538 [3,5,7] 1 u3x0 v203P = v307P := by decide +kernel
lemma h307P : (v203P:ℤ) * packLarge (2^2715) 1538 [3,5,7].toFinset t3 1 ≡ (v307P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu3 e307P
def v307M : ℕ := eval% zzAvg 2715 1538 [3,5,7] (-1) u3x0 v203M
lemma e307M : zzAvg 2715 1538 [3,5,7] (-1) u3x0 v203M = v307M := by decide +kernel
lemma h307M : (v203M:ℤ) * packLarge (2^2715) 1538 [3,5,7].toFinset t3 (-1) ≡ (v307M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu3 e307M
def t4 := outerBand 1538 outer1538 11 13
def u4x0 : List ℕ := [127,131,137,139]
def u4 := u4x0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
lemma hu4 : u4.Nodup ∧ u4.toFinset = t4 ∧ ∀ p ∈ t4, Nat.Prime p := by
  refine ⟨?_,?_,fun p h => outer1538_prime p (Finset.mem_filter.mp h).1⟩ <;> decide +kernel
def v400P : ℕ := eval% zzAvg 2715 1538 [] 1 u4x0 v300P
lemma e400P : zzAvg 2715 1538 [] 1 u4x0 v300P = v400P := by decide +kernel
lemma h400P : (v300P:ℤ) * packLarge (2^2715) 1538 [].toFinset t4 1 ≡ (v400P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e400P
def v400M : ℕ := eval% zzAvg 2715 1538 [] (-1) u4x0 v300M
lemma e400M : zzAvg 2715 1538 [] (-1) u4x0 v300M = v400M := by decide +kernel
lemma h400M : (v300M:ℤ) * packLarge (2^2715) 1538 [].toFinset t4 (-1) ≡ (v400M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e400M
def v401P : ℕ := eval% zzAvg 2715 1538 [3] 1 u4x0 v301P
lemma e401P : zzAvg 2715 1538 [3] 1 u4x0 v301P = v401P := by decide +kernel
lemma h401P : (v301P:ℤ) * packLarge (2^2715) 1538 [3].toFinset t4 1 ≡ (v401P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e401P
def v401M : ℕ := eval% zzAvg 2715 1538 [3] (-1) u4x0 v301M
lemma e401M : zzAvg 2715 1538 [3] (-1) u4x0 v301M = v401M := by decide +kernel
lemma h401M : (v301M:ℤ) * packLarge (2^2715) 1538 [3].toFinset t4 (-1) ≡ (v401M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e401M
def v402P : ℕ := eval% zzAvg 2715 1538 [5] 1 u4x0 v302P
lemma e402P : zzAvg 2715 1538 [5] 1 u4x0 v302P = v402P := by decide +kernel
lemma h402P : (v302P:ℤ) * packLarge (2^2715) 1538 [5].toFinset t4 1 ≡ (v402P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e402P
def v402M : ℕ := eval% zzAvg 2715 1538 [5] (-1) u4x0 v302M
lemma e402M : zzAvg 2715 1538 [5] (-1) u4x0 v302M = v402M := by decide +kernel
lemma h402M : (v302M:ℤ) * packLarge (2^2715) 1538 [5].toFinset t4 (-1) ≡ (v402M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e402M
def v403P : ℕ := eval% zzAvg 2715 1538 [3,5] 1 u4x0 v303P
lemma e403P : zzAvg 2715 1538 [3,5] 1 u4x0 v303P = v403P := by decide +kernel
lemma h403P : (v303P:ℤ) * packLarge (2^2715) 1538 [3,5].toFinset t4 1 ≡ (v403P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e403P
def v403M : ℕ := eval% zzAvg 2715 1538 [3,5] (-1) u4x0 v303M
lemma e403M : zzAvg 2715 1538 [3,5] (-1) u4x0 v303M = v403M := by decide +kernel
lemma h403M : (v303M:ℤ) * packLarge (2^2715) 1538 [3,5].toFinset t4 (-1) ≡ (v403M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e403M
def v404P : ℕ := eval% zzAvg 2715 1538 [7] 1 u4x0 v304P
lemma e404P : zzAvg 2715 1538 [7] 1 u4x0 v304P = v404P := by decide +kernel
lemma h404P : (v304P:ℤ) * packLarge (2^2715) 1538 [7].toFinset t4 1 ≡ (v404P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e404P
def v404M : ℕ := eval% zzAvg 2715 1538 [7] (-1) u4x0 v304M
lemma e404M : zzAvg 2715 1538 [7] (-1) u4x0 v304M = v404M := by decide +kernel
lemma h404M : (v304M:ℤ) * packLarge (2^2715) 1538 [7].toFinset t4 (-1) ≡ (v404M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e404M
def v405P : ℕ := eval% zzAvg 2715 1538 [3,7] 1 u4x0 v305P
lemma e405P : zzAvg 2715 1538 [3,7] 1 u4x0 v305P = v405P := by decide +kernel
lemma h405P : (v305P:ℤ) * packLarge (2^2715) 1538 [3,7].toFinset t4 1 ≡ (v405P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e405P
def v405M : ℕ := eval% zzAvg 2715 1538 [3,7] (-1) u4x0 v305M
lemma e405M : zzAvg 2715 1538 [3,7] (-1) u4x0 v305M = v405M := by decide +kernel
lemma h405M : (v305M:ℤ) * packLarge (2^2715) 1538 [3,7].toFinset t4 (-1) ≡ (v405M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e405M
def v406P : ℕ := eval% zzAvg 2715 1538 [5,7] 1 u4x0 v306P
lemma e406P : zzAvg 2715 1538 [5,7] 1 u4x0 v306P = v406P := by decide +kernel
lemma h406P : (v306P:ℤ) * packLarge (2^2715) 1538 [5,7].toFinset t4 1 ≡ (v406P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e406P
def v406M : ℕ := eval% zzAvg 2715 1538 [5,7] (-1) u4x0 v306M
lemma e406M : zzAvg 2715 1538 [5,7] (-1) u4x0 v306M = v406M := by decide +kernel
lemma h406M : (v306M:ℤ) * packLarge (2^2715) 1538 [5,7].toFinset t4 (-1) ≡ (v406M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e406M
def v407P : ℕ := eval% zzAvg 2715 1538 [3,5,7] 1 u4x0 v307P
lemma e407P : zzAvg 2715 1538 [3,5,7] 1 u4x0 v307P = v407P := by decide +kernel
lemma h407P : (v307P:ℤ) * packLarge (2^2715) 1538 [3,5,7].toFinset t4 1 ≡ (v407P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e407P
def v407M : ℕ := eval% zzAvg 2715 1538 [3,5,7] (-1) u4x0 v307M
lemma e407M : zzAvg 2715 1538 [3,5,7] (-1) u4x0 v307M = v407M := by decide +kernel
lemma h407M : (v307M:ℤ) * packLarge (2^2715) 1538 [3,5,7].toFinset t4 (-1) ≡ (v407M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e407M
def v408P : ℕ := eval% zzAvg 2715 1538 [11] 1 u4x0 v300P
lemma e408P : zzAvg 2715 1538 [11] 1 u4x0 v300P = v408P := by decide +kernel
lemma h408P : (v300P:ℤ) * packLarge (2^2715) 1538 [11].toFinset t4 1 ≡ (v408P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e408P
def v408M : ℕ := eval% zzAvg 2715 1538 [11] (-1) u4x0 v300M
lemma e408M : zzAvg 2715 1538 [11] (-1) u4x0 v300M = v408M := by decide +kernel
lemma h408M : (v300M:ℤ) * packLarge (2^2715) 1538 [11].toFinset t4 (-1) ≡ (v408M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e408M
def v409P : ℕ := eval% zzAvg 2715 1538 [3,11] 1 u4x0 v301P
lemma e409P : zzAvg 2715 1538 [3,11] 1 u4x0 v301P = v409P := by decide +kernel
lemma h409P : (v301P:ℤ) * packLarge (2^2715) 1538 [3,11].toFinset t4 1 ≡ (v409P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e409P
def v409M : ℕ := eval% zzAvg 2715 1538 [3,11] (-1) u4x0 v301M
lemma e409M : zzAvg 2715 1538 [3,11] (-1) u4x0 v301M = v409M := by decide +kernel
lemma h409M : (v301M:ℤ) * packLarge (2^2715) 1538 [3,11].toFinset t4 (-1) ≡ (v409M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e409M
def v410P : ℕ := eval% zzAvg 2715 1538 [5,11] 1 u4x0 v302P
lemma e410P : zzAvg 2715 1538 [5,11] 1 u4x0 v302P = v410P := by decide +kernel
lemma h410P : (v302P:ℤ) * packLarge (2^2715) 1538 [5,11].toFinset t4 1 ≡ (v410P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e410P
def v410M : ℕ := eval% zzAvg 2715 1538 [5,11] (-1) u4x0 v302M
lemma e410M : zzAvg 2715 1538 [5,11] (-1) u4x0 v302M = v410M := by decide +kernel
lemma h410M : (v302M:ℤ) * packLarge (2^2715) 1538 [5,11].toFinset t4 (-1) ≡ (v410M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e410M
def v411P : ℕ := eval% zzAvg 2715 1538 [3,5,11] 1 u4x0 v303P
lemma e411P : zzAvg 2715 1538 [3,5,11] 1 u4x0 v303P = v411P := by decide +kernel
lemma h411P : (v303P:ℤ) * packLarge (2^2715) 1538 [3,5,11].toFinset t4 1 ≡ (v411P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e411P
def v411M : ℕ := eval% zzAvg 2715 1538 [3,5,11] (-1) u4x0 v303M
lemma e411M : zzAvg 2715 1538 [3,5,11] (-1) u4x0 v303M = v411M := by decide +kernel
lemma h411M : (v303M:ℤ) * packLarge (2^2715) 1538 [3,5,11].toFinset t4 (-1) ≡ (v411M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e411M
def v412P : ℕ := eval% zzAvg 2715 1538 [7,11] 1 u4x0 v304P
lemma e412P : zzAvg 2715 1538 [7,11] 1 u4x0 v304P = v412P := by decide +kernel
lemma h412P : (v304P:ℤ) * packLarge (2^2715) 1538 [7,11].toFinset t4 1 ≡ (v412P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e412P
def v412M : ℕ := eval% zzAvg 2715 1538 [7,11] (-1) u4x0 v304M
lemma e412M : zzAvg 2715 1538 [7,11] (-1) u4x0 v304M = v412M := by decide +kernel
lemma h412M : (v304M:ℤ) * packLarge (2^2715) 1538 [7,11].toFinset t4 (-1) ≡ (v412M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e412M
def v413P : ℕ := eval% zzAvg 2715 1538 [3,7,11] 1 u4x0 v305P
lemma e413P : zzAvg 2715 1538 [3,7,11] 1 u4x0 v305P = v413P := by decide +kernel
lemma h413P : (v305P:ℤ) * packLarge (2^2715) 1538 [3,7,11].toFinset t4 1 ≡ (v413P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e413P
def v413M : ℕ := eval% zzAvg 2715 1538 [3,7,11] (-1) u4x0 v305M
lemma e413M : zzAvg 2715 1538 [3,7,11] (-1) u4x0 v305M = v413M := by decide +kernel
lemma h413M : (v305M:ℤ) * packLarge (2^2715) 1538 [3,7,11].toFinset t4 (-1) ≡ (v413M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e413M
def v414P : ℕ := eval% zzAvg 2715 1538 [5,7,11] 1 u4x0 v306P
lemma e414P : zzAvg 2715 1538 [5,7,11] 1 u4x0 v306P = v414P := by decide +kernel
lemma h414P : (v306P:ℤ) * packLarge (2^2715) 1538 [5,7,11].toFinset t4 1 ≡ (v414P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e414P
def v414M : ℕ := eval% zzAvg 2715 1538 [5,7,11] (-1) u4x0 v306M
lemma e414M : zzAvg 2715 1538 [5,7,11] (-1) u4x0 v306M = v414M := by decide +kernel
lemma h414M : (v306M:ℤ) * packLarge (2^2715) 1538 [5,7,11].toFinset t4 (-1) ≡ (v414M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e414M
def v415P : ℕ := eval% zzAvg 2715 1538 [3,5,7,11] 1 u4x0 v307P
lemma e415P : zzAvg 2715 1538 [3,5,7,11] 1 u4x0 v307P = v415P := by decide +kernel
lemma h415P : (v307P:ℤ) * packLarge (2^2715) 1538 [3,5,7,11].toFinset t4 1 ≡ (v415P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e415P
def v415M : ℕ := eval% zzAvg 2715 1538 [3,5,7,11] (-1) u4x0 v307M
lemma e415M : zzAvg 2715 1538 [3,5,7,11] (-1) u4x0 v307M = v415M := by decide +kernel
lemma h415M : (v307M:ℤ) * packLarge (2^2715) 1538 [3,5,7,11].toFinset t4 (-1) ≡ (v415M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu4 e415M
def t5 := outerBand 1538 outer1538 13 17
def u5x0 : List ℕ := [97,101,103,107,109,113]
def u5 := u5x0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
lemma hu5 : u5.Nodup ∧ u5.toFinset = t5 ∧ ∀ p ∈ t5, Nat.Prime p := by
  refine ⟨?_,?_,fun p h => outer1538_prime p (Finset.mem_filter.mp h).1⟩ <;> decide +kernel
def v500P : ℕ := eval% zzAvg 2715 1538 [] 1 u5x0 v400P
lemma e500P : zzAvg 2715 1538 [] 1 u5x0 v400P = v500P := by decide +kernel
lemma h500P : (v400P:ℤ) * packLarge (2^2715) 1538 [].toFinset t5 1 ≡ (v500P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e500P
def v500M : ℕ := eval% zzAvg 2715 1538 [] (-1) u5x0 v400M
lemma e500M : zzAvg 2715 1538 [] (-1) u5x0 v400M = v500M := by decide +kernel
lemma h500M : (v400M:ℤ) * packLarge (2^2715) 1538 [].toFinset t5 (-1) ≡ (v500M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e500M
def v501P : ℕ := eval% zzAvg 2715 1538 [3] 1 u5x0 v401P
lemma e501P : zzAvg 2715 1538 [3] 1 u5x0 v401P = v501P := by decide +kernel
lemma h501P : (v401P:ℤ) * packLarge (2^2715) 1538 [3].toFinset t5 1 ≡ (v501P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e501P
def v501M : ℕ := eval% zzAvg 2715 1538 [3] (-1) u5x0 v401M
lemma e501M : zzAvg 2715 1538 [3] (-1) u5x0 v401M = v501M := by decide +kernel
lemma h501M : (v401M:ℤ) * packLarge (2^2715) 1538 [3].toFinset t5 (-1) ≡ (v501M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e501M
def v502P : ℕ := eval% zzAvg 2715 1538 [5] 1 u5x0 v402P
lemma e502P : zzAvg 2715 1538 [5] 1 u5x0 v402P = v502P := by decide +kernel
lemma h502P : (v402P:ℤ) * packLarge (2^2715) 1538 [5].toFinset t5 1 ≡ (v502P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e502P
def v502M : ℕ := eval% zzAvg 2715 1538 [5] (-1) u5x0 v402M
lemma e502M : zzAvg 2715 1538 [5] (-1) u5x0 v402M = v502M := by decide +kernel
lemma h502M : (v402M:ℤ) * packLarge (2^2715) 1538 [5].toFinset t5 (-1) ≡ (v502M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e502M
def v503P : ℕ := eval% zzAvg 2715 1538 [3,5] 1 u5x0 v403P
lemma e503P : zzAvg 2715 1538 [3,5] 1 u5x0 v403P = v503P := by decide +kernel
lemma h503P : (v403P:ℤ) * packLarge (2^2715) 1538 [3,5].toFinset t5 1 ≡ (v503P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e503P
def v503M : ℕ := eval% zzAvg 2715 1538 [3,5] (-1) u5x0 v403M
lemma e503M : zzAvg 2715 1538 [3,5] (-1) u5x0 v403M = v503M := by decide +kernel
lemma h503M : (v403M:ℤ) * packLarge (2^2715) 1538 [3,5].toFinset t5 (-1) ≡ (v503M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e503M
def v504P : ℕ := eval% zzAvg 2715 1538 [7] 1 u5x0 v404P
lemma e504P : zzAvg 2715 1538 [7] 1 u5x0 v404P = v504P := by decide +kernel
lemma h504P : (v404P:ℤ) * packLarge (2^2715) 1538 [7].toFinset t5 1 ≡ (v504P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e504P
def v504M : ℕ := eval% zzAvg 2715 1538 [7] (-1) u5x0 v404M
lemma e504M : zzAvg 2715 1538 [7] (-1) u5x0 v404M = v504M := by decide +kernel
lemma h504M : (v404M:ℤ) * packLarge (2^2715) 1538 [7].toFinset t5 (-1) ≡ (v504M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e504M
def v505P : ℕ := eval% zzAvg 2715 1538 [3,7] 1 u5x0 v405P
lemma e505P : zzAvg 2715 1538 [3,7] 1 u5x0 v405P = v505P := by decide +kernel
lemma h505P : (v405P:ℤ) * packLarge (2^2715) 1538 [3,7].toFinset t5 1 ≡ (v505P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e505P
def v505M : ℕ := eval% zzAvg 2715 1538 [3,7] (-1) u5x0 v405M
lemma e505M : zzAvg 2715 1538 [3,7] (-1) u5x0 v405M = v505M := by decide +kernel
lemma h505M : (v405M:ℤ) * packLarge (2^2715) 1538 [3,7].toFinset t5 (-1) ≡ (v505M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e505M
def v506P : ℕ := eval% zzAvg 2715 1538 [5,7] 1 u5x0 v406P
lemma e506P : zzAvg 2715 1538 [5,7] 1 u5x0 v406P = v506P := by decide +kernel
lemma h506P : (v406P:ℤ) * packLarge (2^2715) 1538 [5,7].toFinset t5 1 ≡ (v506P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e506P
def v506M : ℕ := eval% zzAvg 2715 1538 [5,7] (-1) u5x0 v406M
lemma e506M : zzAvg 2715 1538 [5,7] (-1) u5x0 v406M = v506M := by decide +kernel
lemma h506M : (v406M:ℤ) * packLarge (2^2715) 1538 [5,7].toFinset t5 (-1) ≡ (v506M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e506M
def v507P : ℕ := eval% zzAvg 2715 1538 [3,5,7] 1 u5x0 v407P
lemma e507P : zzAvg 2715 1538 [3,5,7] 1 u5x0 v407P = v507P := by decide +kernel
lemma h507P : (v407P:ℤ) * packLarge (2^2715) 1538 [3,5,7].toFinset t5 1 ≡ (v507P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e507P
def v507M : ℕ := eval% zzAvg 2715 1538 [3,5,7] (-1) u5x0 v407M
lemma e507M : zzAvg 2715 1538 [3,5,7] (-1) u5x0 v407M = v507M := by decide +kernel
lemma h507M : (v407M:ℤ) * packLarge (2^2715) 1538 [3,5,7].toFinset t5 (-1) ≡ (v507M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e507M
def v508P : ℕ := eval% zzAvg 2715 1538 [11] 1 u5x0 v408P
lemma e508P : zzAvg 2715 1538 [11] 1 u5x0 v408P = v508P := by decide +kernel
lemma h508P : (v408P:ℤ) * packLarge (2^2715) 1538 [11].toFinset t5 1 ≡ (v508P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e508P
def v508M : ℕ := eval% zzAvg 2715 1538 [11] (-1) u5x0 v408M
lemma e508M : zzAvg 2715 1538 [11] (-1) u5x0 v408M = v508M := by decide +kernel
lemma h508M : (v408M:ℤ) * packLarge (2^2715) 1538 [11].toFinset t5 (-1) ≡ (v508M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e508M
def v509P : ℕ := eval% zzAvg 2715 1538 [3,11] 1 u5x0 v409P
lemma e509P : zzAvg 2715 1538 [3,11] 1 u5x0 v409P = v509P := by decide +kernel
lemma h509P : (v409P:ℤ) * packLarge (2^2715) 1538 [3,11].toFinset t5 1 ≡ (v509P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e509P
def v509M : ℕ := eval% zzAvg 2715 1538 [3,11] (-1) u5x0 v409M
lemma e509M : zzAvg 2715 1538 [3,11] (-1) u5x0 v409M = v509M := by decide +kernel
lemma h509M : (v409M:ℤ) * packLarge (2^2715) 1538 [3,11].toFinset t5 (-1) ≡ (v509M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e509M
def v510P : ℕ := eval% zzAvg 2715 1538 [5,11] 1 u5x0 v410P
lemma e510P : zzAvg 2715 1538 [5,11] 1 u5x0 v410P = v510P := by decide +kernel
lemma h510P : (v410P:ℤ) * packLarge (2^2715) 1538 [5,11].toFinset t5 1 ≡ (v510P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e510P
def v510M : ℕ := eval% zzAvg 2715 1538 [5,11] (-1) u5x0 v410M
lemma e510M : zzAvg 2715 1538 [5,11] (-1) u5x0 v410M = v510M := by decide +kernel
lemma h510M : (v410M:ℤ) * packLarge (2^2715) 1538 [5,11].toFinset t5 (-1) ≡ (v510M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e510M
def v511P : ℕ := eval% zzAvg 2715 1538 [3,5,11] 1 u5x0 v411P
lemma e511P : zzAvg 2715 1538 [3,5,11] 1 u5x0 v411P = v511P := by decide +kernel
lemma h511P : (v411P:ℤ) * packLarge (2^2715) 1538 [3,5,11].toFinset t5 1 ≡ (v511P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e511P
def v511M : ℕ := eval% zzAvg 2715 1538 [3,5,11] (-1) u5x0 v411M
lemma e511M : zzAvg 2715 1538 [3,5,11] (-1) u5x0 v411M = v511M := by decide +kernel
lemma h511M : (v411M:ℤ) * packLarge (2^2715) 1538 [3,5,11].toFinset t5 (-1) ≡ (v511M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e511M
def v512P : ℕ := eval% zzAvg 2715 1538 [7,11] 1 u5x0 v412P
lemma e512P : zzAvg 2715 1538 [7,11] 1 u5x0 v412P = v512P := by decide +kernel
lemma h512P : (v412P:ℤ) * packLarge (2^2715) 1538 [7,11].toFinset t5 1 ≡ (v512P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e512P
def v512M : ℕ := eval% zzAvg 2715 1538 [7,11] (-1) u5x0 v412M
lemma e512M : zzAvg 2715 1538 [7,11] (-1) u5x0 v412M = v512M := by decide +kernel
lemma h512M : (v412M:ℤ) * packLarge (2^2715) 1538 [7,11].toFinset t5 (-1) ≡ (v512M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e512M
def v513P : ℕ := eval% zzAvg 2715 1538 [3,7,11] 1 u5x0 v413P
lemma e513P : zzAvg 2715 1538 [3,7,11] 1 u5x0 v413P = v513P := by decide +kernel
lemma h513P : (v413P:ℤ) * packLarge (2^2715) 1538 [3,7,11].toFinset t5 1 ≡ (v513P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e513P
def v513M : ℕ := eval% zzAvg 2715 1538 [3,7,11] (-1) u5x0 v413M
lemma e513M : zzAvg 2715 1538 [3,7,11] (-1) u5x0 v413M = v513M := by decide +kernel
lemma h513M : (v413M:ℤ) * packLarge (2^2715) 1538 [3,7,11].toFinset t5 (-1) ≡ (v513M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e513M
def v514P : ℕ := eval% zzAvg 2715 1538 [5,7,11] 1 u5x0 v414P
lemma e514P : zzAvg 2715 1538 [5,7,11] 1 u5x0 v414P = v514P := by decide +kernel
lemma h514P : (v414P:ℤ) * packLarge (2^2715) 1538 [5,7,11].toFinset t5 1 ≡ (v514P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e514P
def v514M : ℕ := eval% zzAvg 2715 1538 [5,7,11] (-1) u5x0 v414M
lemma e514M : zzAvg 2715 1538 [5,7,11] (-1) u5x0 v414M = v514M := by decide +kernel
lemma h514M : (v414M:ℤ) * packLarge (2^2715) 1538 [5,7,11].toFinset t5 (-1) ≡ (v514M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e514M
def v515P : ℕ := eval% zzAvg 2715 1538 [3,5,7,11] 1 u5x0 v415P
lemma e515P : zzAvg 2715 1538 [3,5,7,11] 1 u5x0 v415P = v515P := by decide +kernel
lemma h515P : (v415P:ℤ) * packLarge (2^2715) 1538 [3,5,7,11].toFinset t5 1 ≡ (v515P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e515P
def v515M : ℕ := eval% zzAvg 2715 1538 [3,5,7,11] (-1) u5x0 v415M
lemma e515M : zzAvg 2715 1538 [3,5,7,11] (-1) u5x0 v415M = v515M := by decide +kernel
lemma h515M : (v415M:ℤ) * packLarge (2^2715) 1538 [3,5,7,11].toFinset t5 (-1) ≡ (v515M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e515M
def v516P : ℕ := eval% zzAvg 2715 1538 [13] 1 u5x0 v400P
lemma e516P : zzAvg 2715 1538 [13] 1 u5x0 v400P = v516P := by decide +kernel
lemma h516P : (v400P:ℤ) * packLarge (2^2715) 1538 [13].toFinset t5 1 ≡ (v516P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e516P
def v516M : ℕ := eval% zzAvg 2715 1538 [13] (-1) u5x0 v400M
lemma e516M : zzAvg 2715 1538 [13] (-1) u5x0 v400M = v516M := by decide +kernel
lemma h516M : (v400M:ℤ) * packLarge (2^2715) 1538 [13].toFinset t5 (-1) ≡ (v516M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e516M
def v517P : ℕ := eval% zzAvg 2715 1538 [3,13] 1 u5x0 v401P
lemma e517P : zzAvg 2715 1538 [3,13] 1 u5x0 v401P = v517P := by decide +kernel
lemma h517P : (v401P:ℤ) * packLarge (2^2715) 1538 [3,13].toFinset t5 1 ≡ (v517P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e517P
def v517M : ℕ := eval% zzAvg 2715 1538 [3,13] (-1) u5x0 v401M
lemma e517M : zzAvg 2715 1538 [3,13] (-1) u5x0 v401M = v517M := by decide +kernel
lemma h517M : (v401M:ℤ) * packLarge (2^2715) 1538 [3,13].toFinset t5 (-1) ≡ (v517M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e517M
def v518P : ℕ := eval% zzAvg 2715 1538 [5,13] 1 u5x0 v402P
lemma e518P : zzAvg 2715 1538 [5,13] 1 u5x0 v402P = v518P := by decide +kernel
lemma h518P : (v402P:ℤ) * packLarge (2^2715) 1538 [5,13].toFinset t5 1 ≡ (v518P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e518P
def v518M : ℕ := eval% zzAvg 2715 1538 [5,13] (-1) u5x0 v402M
lemma e518M : zzAvg 2715 1538 [5,13] (-1) u5x0 v402M = v518M := by decide +kernel
lemma h518M : (v402M:ℤ) * packLarge (2^2715) 1538 [5,13].toFinset t5 (-1) ≡ (v518M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e518M
def v519P : ℕ := eval% zzAvg 2715 1538 [3,5,13] 1 u5x0 v403P
lemma e519P : zzAvg 2715 1538 [3,5,13] 1 u5x0 v403P = v519P := by decide +kernel
lemma h519P : (v403P:ℤ) * packLarge (2^2715) 1538 [3,5,13].toFinset t5 1 ≡ (v519P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e519P
def v519M : ℕ := eval% zzAvg 2715 1538 [3,5,13] (-1) u5x0 v403M
lemma e519M : zzAvg 2715 1538 [3,5,13] (-1) u5x0 v403M = v519M := by decide +kernel
lemma h519M : (v403M:ℤ) * packLarge (2^2715) 1538 [3,5,13].toFinset t5 (-1) ≡ (v519M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e519M
def v520P : ℕ := eval% zzAvg 2715 1538 [7,13] 1 u5x0 v404P
lemma e520P : zzAvg 2715 1538 [7,13] 1 u5x0 v404P = v520P := by decide +kernel
lemma h520P : (v404P:ℤ) * packLarge (2^2715) 1538 [7,13].toFinset t5 1 ≡ (v520P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e520P
def v520M : ℕ := eval% zzAvg 2715 1538 [7,13] (-1) u5x0 v404M
lemma e520M : zzAvg 2715 1538 [7,13] (-1) u5x0 v404M = v520M := by decide +kernel
lemma h520M : (v404M:ℤ) * packLarge (2^2715) 1538 [7,13].toFinset t5 (-1) ≡ (v520M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e520M
def v521P : ℕ := eval% zzAvg 2715 1538 [3,7,13] 1 u5x0 v405P
lemma e521P : zzAvg 2715 1538 [3,7,13] 1 u5x0 v405P = v521P := by decide +kernel
lemma h521P : (v405P:ℤ) * packLarge (2^2715) 1538 [3,7,13].toFinset t5 1 ≡ (v521P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e521P
def v521M : ℕ := eval% zzAvg 2715 1538 [3,7,13] (-1) u5x0 v405M
lemma e521M : zzAvg 2715 1538 [3,7,13] (-1) u5x0 v405M = v521M := by decide +kernel
lemma h521M : (v405M:ℤ) * packLarge (2^2715) 1538 [3,7,13].toFinset t5 (-1) ≡ (v521M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e521M
def v522P : ℕ := eval% zzAvg 2715 1538 [5,7,13] 1 u5x0 v406P
lemma e522P : zzAvg 2715 1538 [5,7,13] 1 u5x0 v406P = v522P := by decide +kernel
lemma h522P : (v406P:ℤ) * packLarge (2^2715) 1538 [5,7,13].toFinset t5 1 ≡ (v522P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e522P
def v522M : ℕ := eval% zzAvg 2715 1538 [5,7,13] (-1) u5x0 v406M
lemma e522M : zzAvg 2715 1538 [5,7,13] (-1) u5x0 v406M = v522M := by decide +kernel
lemma h522M : (v406M:ℤ) * packLarge (2^2715) 1538 [5,7,13].toFinset t5 (-1) ≡ (v522M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e522M
def v523P : ℕ := eval% zzAvg 2715 1538 [3,5,7,13] 1 u5x0 v407P
lemma e523P : zzAvg 2715 1538 [3,5,7,13] 1 u5x0 v407P = v523P := by decide +kernel
lemma h523P : (v407P:ℤ) * packLarge (2^2715) 1538 [3,5,7,13].toFinset t5 1 ≡ (v523P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e523P
def v523M : ℕ := eval% zzAvg 2715 1538 [3,5,7,13] (-1) u5x0 v407M
lemma e523M : zzAvg 2715 1538 [3,5,7,13] (-1) u5x0 v407M = v523M := by decide +kernel
lemma h523M : (v407M:ℤ) * packLarge (2^2715) 1538 [3,5,7,13].toFinset t5 (-1) ≡ (v523M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e523M
def v524P : ℕ := eval% zzAvg 2715 1538 [11,13] 1 u5x0 v408P
lemma e524P : zzAvg 2715 1538 [11,13] 1 u5x0 v408P = v524P := by decide +kernel
lemma h524P : (v408P:ℤ) * packLarge (2^2715) 1538 [11,13].toFinset t5 1 ≡ (v524P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e524P
def v524M : ℕ := eval% zzAvg 2715 1538 [11,13] (-1) u5x0 v408M
lemma e524M : zzAvg 2715 1538 [11,13] (-1) u5x0 v408M = v524M := by decide +kernel
lemma h524M : (v408M:ℤ) * packLarge (2^2715) 1538 [11,13].toFinset t5 (-1) ≡ (v524M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e524M
def v525P : ℕ := eval% zzAvg 2715 1538 [3,11,13] 1 u5x0 v409P
lemma e525P : zzAvg 2715 1538 [3,11,13] 1 u5x0 v409P = v525P := by decide +kernel
lemma h525P : (v409P:ℤ) * packLarge (2^2715) 1538 [3,11,13].toFinset t5 1 ≡ (v525P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e525P
def v525M : ℕ := eval% zzAvg 2715 1538 [3,11,13] (-1) u5x0 v409M
lemma e525M : zzAvg 2715 1538 [3,11,13] (-1) u5x0 v409M = v525M := by decide +kernel
lemma h525M : (v409M:ℤ) * packLarge (2^2715) 1538 [3,11,13].toFinset t5 (-1) ≡ (v525M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e525M
def v526P : ℕ := eval% zzAvg 2715 1538 [5,11,13] 1 u5x0 v410P
lemma e526P : zzAvg 2715 1538 [5,11,13] 1 u5x0 v410P = v526P := by decide +kernel
lemma h526P : (v410P:ℤ) * packLarge (2^2715) 1538 [5,11,13].toFinset t5 1 ≡ (v526P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e526P
def v526M : ℕ := eval% zzAvg 2715 1538 [5,11,13] (-1) u5x0 v410M
lemma e526M : zzAvg 2715 1538 [5,11,13] (-1) u5x0 v410M = v526M := by decide +kernel
lemma h526M : (v410M:ℤ) * packLarge (2^2715) 1538 [5,11,13].toFinset t5 (-1) ≡ (v526M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e526M
def v527P : ℕ := eval% zzAvg 2715 1538 [3,5,11,13] 1 u5x0 v411P
lemma e527P : zzAvg 2715 1538 [3,5,11,13] 1 u5x0 v411P = v527P := by decide +kernel
lemma h527P : (v411P:ℤ) * packLarge (2^2715) 1538 [3,5,11,13].toFinset t5 1 ≡ (v527P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e527P
def v527M : ℕ := eval% zzAvg 2715 1538 [3,5,11,13] (-1) u5x0 v411M
lemma e527M : zzAvg 2715 1538 [3,5,11,13] (-1) u5x0 v411M = v527M := by decide +kernel
lemma h527M : (v411M:ℤ) * packLarge (2^2715) 1538 [3,5,11,13].toFinset t5 (-1) ≡ (v527M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e527M
def v528P : ℕ := eval% zzAvg 2715 1538 [7,11,13] 1 u5x0 v412P
lemma e528P : zzAvg 2715 1538 [7,11,13] 1 u5x0 v412P = v528P := by decide +kernel
lemma h528P : (v412P:ℤ) * packLarge (2^2715) 1538 [7,11,13].toFinset t5 1 ≡ (v528P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e528P
def v528M : ℕ := eval% zzAvg 2715 1538 [7,11,13] (-1) u5x0 v412M
lemma e528M : zzAvg 2715 1538 [7,11,13] (-1) u5x0 v412M = v528M := by decide +kernel
lemma h528M : (v412M:ℤ) * packLarge (2^2715) 1538 [7,11,13].toFinset t5 (-1) ≡ (v528M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e528M
def v529P : ℕ := eval% zzAvg 2715 1538 [3,7,11,13] 1 u5x0 v413P
lemma e529P : zzAvg 2715 1538 [3,7,11,13] 1 u5x0 v413P = v529P := by decide +kernel
lemma h529P : (v413P:ℤ) * packLarge (2^2715) 1538 [3,7,11,13].toFinset t5 1 ≡ (v529P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e529P
def v529M : ℕ := eval% zzAvg 2715 1538 [3,7,11,13] (-1) u5x0 v413M
lemma e529M : zzAvg 2715 1538 [3,7,11,13] (-1) u5x0 v413M = v529M := by decide +kernel
lemma h529M : (v413M:ℤ) * packLarge (2^2715) 1538 [3,7,11,13].toFinset t5 (-1) ≡ (v529M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e529M
def v530P : ℕ := eval% zzAvg 2715 1538 [5,7,11,13] 1 u5x0 v414P
lemma e530P : zzAvg 2715 1538 [5,7,11,13] 1 u5x0 v414P = v530P := by decide +kernel
lemma h530P : (v414P:ℤ) * packLarge (2^2715) 1538 [5,7,11,13].toFinset t5 1 ≡ (v530P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e530P
def v530M : ℕ := eval% zzAvg 2715 1538 [5,7,11,13] (-1) u5x0 v414M
lemma e530M : zzAvg 2715 1538 [5,7,11,13] (-1) u5x0 v414M = v530M := by decide +kernel
lemma h530M : (v414M:ℤ) * packLarge (2^2715) 1538 [5,7,11,13].toFinset t5 (-1) ≡ (v530M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e530M
def v531P : ℕ := eval% zzAvg 2715 1538 [3,5,7,11,13] 1 u5x0 v415P
lemma e531P : zzAvg 2715 1538 [3,5,7,11,13] 1 u5x0 v415P = v531P := by decide +kernel
lemma h531P : (v415P:ℤ) * packLarge (2^2715) 1538 [3,5,7,11,13].toFinset t5 1 ≡ (v531P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e531P
def v531M : ℕ := eval% zzAvg 2715 1538 [3,5,7,11,13] (-1) u5x0 v415M
lemma e531M : zzAvg 2715 1538 [3,5,7,11,13] (-1) u5x0 v415M = v531M := by decide +kernel
lemma h531M : (v415M:ℤ) * packLarge (2^2715) 1538 [3,5,7,11,13].toFinset t5 (-1) ≡ (v531M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu5 e531M
def t6 := outerTail 1538 outer1538 17
def u6x0 : List ℕ := [83,89]
def u6 := u6x0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
lemma hu6 : u6.Nodup ∧ u6.toFinset = t6 ∧ ∀ p ∈ t6, Nat.Prime p := by
  refine ⟨?_,?_,fun p h => outer1538_prime p (Finset.mem_filter.mp h).1⟩ <;> decide +kernel
noncomputable def v600P : ℕ := eval% zzAvg 2715 1538 [] 1 u6x0 v500P
lemma e600P : zzAvg 2715 1538 [] 1 u6x0 v500P = v600P := by decide +kernel
lemma h600P : (v500P:ℤ) * packLarge (2^2715) 1538 [].toFinset t6 1 ≡ (v600P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e600P
noncomputable def v600M : ℕ := eval% zzAvg 2715 1538 [] (-1) u6x0 v500M
lemma e600M : zzAvg 2715 1538 [] (-1) u6x0 v500M = v600M := by decide +kernel
lemma h600M : (v500M:ℤ) * packLarge (2^2715) 1538 [].toFinset t6 (-1) ≡ (v600M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e600M
noncomputable def v601P : ℕ := eval% zzAvg 2715 1538 [3] 1 u6x0 v501P
lemma e601P : zzAvg 2715 1538 [3] 1 u6x0 v501P = v601P := by decide +kernel
lemma h601P : (v501P:ℤ) * packLarge (2^2715) 1538 [3].toFinset t6 1 ≡ (v601P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e601P
noncomputable def v601M : ℕ := eval% zzAvg 2715 1538 [3] (-1) u6x0 v501M
lemma e601M : zzAvg 2715 1538 [3] (-1) u6x0 v501M = v601M := by decide +kernel
lemma h601M : (v501M:ℤ) * packLarge (2^2715) 1538 [3].toFinset t6 (-1) ≡ (v601M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e601M
noncomputable def v602P : ℕ := eval% zzAvg 2715 1538 [5] 1 u6x0 v502P
lemma e602P : zzAvg 2715 1538 [5] 1 u6x0 v502P = v602P := by decide +kernel
lemma h602P : (v502P:ℤ) * packLarge (2^2715) 1538 [5].toFinset t6 1 ≡ (v602P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e602P
noncomputable def v602M : ℕ := eval% zzAvg 2715 1538 [5] (-1) u6x0 v502M
lemma e602M : zzAvg 2715 1538 [5] (-1) u6x0 v502M = v602M := by decide +kernel
lemma h602M : (v502M:ℤ) * packLarge (2^2715) 1538 [5].toFinset t6 (-1) ≡ (v602M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e602M
noncomputable def v603P : ℕ := eval% zzAvg 2715 1538 [3,5] 1 u6x0 v503P
lemma e603P : zzAvg 2715 1538 [3,5] 1 u6x0 v503P = v603P := by decide +kernel
lemma h603P : (v503P:ℤ) * packLarge (2^2715) 1538 [3,5].toFinset t6 1 ≡ (v603P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e603P
noncomputable def v603M : ℕ := eval% zzAvg 2715 1538 [3,5] (-1) u6x0 v503M
lemma e603M : zzAvg 2715 1538 [3,5] (-1) u6x0 v503M = v603M := by decide +kernel
lemma h603M : (v503M:ℤ) * packLarge (2^2715) 1538 [3,5].toFinset t6 (-1) ≡ (v603M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e603M
noncomputable def v604P : ℕ := eval% zzAvg 2715 1538 [7] 1 u6x0 v504P
lemma e604P : zzAvg 2715 1538 [7] 1 u6x0 v504P = v604P := by decide +kernel
lemma h604P : (v504P:ℤ) * packLarge (2^2715) 1538 [7].toFinset t6 1 ≡ (v604P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e604P
noncomputable def v604M : ℕ := eval% zzAvg 2715 1538 [7] (-1) u6x0 v504M
lemma e604M : zzAvg 2715 1538 [7] (-1) u6x0 v504M = v604M := by decide +kernel
lemma h604M : (v504M:ℤ) * packLarge (2^2715) 1538 [7].toFinset t6 (-1) ≡ (v604M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e604M
noncomputable def v605P : ℕ := eval% zzAvg 2715 1538 [3,7] 1 u6x0 v505P
lemma e605P : zzAvg 2715 1538 [3,7] 1 u6x0 v505P = v605P := by decide +kernel
lemma h605P : (v505P:ℤ) * packLarge (2^2715) 1538 [3,7].toFinset t6 1 ≡ (v605P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e605P
noncomputable def v605M : ℕ := eval% zzAvg 2715 1538 [3,7] (-1) u6x0 v505M
lemma e605M : zzAvg 2715 1538 [3,7] (-1) u6x0 v505M = v605M := by decide +kernel
lemma h605M : (v505M:ℤ) * packLarge (2^2715) 1538 [3,7].toFinset t6 (-1) ≡ (v605M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e605M
noncomputable def v606P : ℕ := eval% zzAvg 2715 1538 [5,7] 1 u6x0 v506P
lemma e606P : zzAvg 2715 1538 [5,7] 1 u6x0 v506P = v606P := by decide +kernel
lemma h606P : (v506P:ℤ) * packLarge (2^2715) 1538 [5,7].toFinset t6 1 ≡ (v606P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e606P
noncomputable def v606M : ℕ := eval% zzAvg 2715 1538 [5,7] (-1) u6x0 v506M
lemma e606M : zzAvg 2715 1538 [5,7] (-1) u6x0 v506M = v606M := by decide +kernel
lemma h606M : (v506M:ℤ) * packLarge (2^2715) 1538 [5,7].toFinset t6 (-1) ≡ (v606M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e606M
noncomputable def v607P : ℕ := eval% zzAvg 2715 1538 [3,5,7] 1 u6x0 v507P
lemma e607P : zzAvg 2715 1538 [3,5,7] 1 u6x0 v507P = v607P := by decide +kernel
lemma h607P : (v507P:ℤ) * packLarge (2^2715) 1538 [3,5,7].toFinset t6 1 ≡ (v607P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e607P
noncomputable def v607M : ℕ := eval% zzAvg 2715 1538 [3,5,7] (-1) u6x0 v507M
lemma e607M : zzAvg 2715 1538 [3,5,7] (-1) u6x0 v507M = v607M := by decide +kernel
lemma h607M : (v507M:ℤ) * packLarge (2^2715) 1538 [3,5,7].toFinset t6 (-1) ≡ (v607M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e607M
noncomputable def v608P : ℕ := eval% zzAvg 2715 1538 [11] 1 u6x0 v508P
lemma e608P : zzAvg 2715 1538 [11] 1 u6x0 v508P = v608P := by decide +kernel
lemma h608P : (v508P:ℤ) * packLarge (2^2715) 1538 [11].toFinset t6 1 ≡ (v608P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e608P
noncomputable def v608M : ℕ := eval% zzAvg 2715 1538 [11] (-1) u6x0 v508M
lemma e608M : zzAvg 2715 1538 [11] (-1) u6x0 v508M = v608M := by decide +kernel
lemma h608M : (v508M:ℤ) * packLarge (2^2715) 1538 [11].toFinset t6 (-1) ≡ (v608M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e608M
noncomputable def v609P : ℕ := eval% zzAvg 2715 1538 [3,11] 1 u6x0 v509P
lemma e609P : zzAvg 2715 1538 [3,11] 1 u6x0 v509P = v609P := by decide +kernel
lemma h609P : (v509P:ℤ) * packLarge (2^2715) 1538 [3,11].toFinset t6 1 ≡ (v609P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e609P
noncomputable def v609M : ℕ := eval% zzAvg 2715 1538 [3,11] (-1) u6x0 v509M
lemma e609M : zzAvg 2715 1538 [3,11] (-1) u6x0 v509M = v609M := by decide +kernel
lemma h609M : (v509M:ℤ) * packLarge (2^2715) 1538 [3,11].toFinset t6 (-1) ≡ (v609M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e609M
noncomputable def v610P : ℕ := eval% zzAvg 2715 1538 [5,11] 1 u6x0 v510P
lemma e610P : zzAvg 2715 1538 [5,11] 1 u6x0 v510P = v610P := by decide +kernel
lemma h610P : (v510P:ℤ) * packLarge (2^2715) 1538 [5,11].toFinset t6 1 ≡ (v610P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e610P
noncomputable def v610M : ℕ := eval% zzAvg 2715 1538 [5,11] (-1) u6x0 v510M
lemma e610M : zzAvg 2715 1538 [5,11] (-1) u6x0 v510M = v610M := by decide +kernel
lemma h610M : (v510M:ℤ) * packLarge (2^2715) 1538 [5,11].toFinset t6 (-1) ≡ (v610M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e610M
noncomputable def v611P : ℕ := eval% zzAvg 2715 1538 [3,5,11] 1 u6x0 v511P
lemma e611P : zzAvg 2715 1538 [3,5,11] 1 u6x0 v511P = v611P := by decide +kernel
lemma h611P : (v511P:ℤ) * packLarge (2^2715) 1538 [3,5,11].toFinset t6 1 ≡ (v611P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e611P
noncomputable def v611M : ℕ := eval% zzAvg 2715 1538 [3,5,11] (-1) u6x0 v511M
lemma e611M : zzAvg 2715 1538 [3,5,11] (-1) u6x0 v511M = v611M := by decide +kernel
lemma h611M : (v511M:ℤ) * packLarge (2^2715) 1538 [3,5,11].toFinset t6 (-1) ≡ (v611M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e611M
noncomputable def v612P : ℕ := eval% zzAvg 2715 1538 [7,11] 1 u6x0 v512P
lemma e612P : zzAvg 2715 1538 [7,11] 1 u6x0 v512P = v612P := by decide +kernel
lemma h612P : (v512P:ℤ) * packLarge (2^2715) 1538 [7,11].toFinset t6 1 ≡ (v612P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e612P
noncomputable def v612M : ℕ := eval% zzAvg 2715 1538 [7,11] (-1) u6x0 v512M
lemma e612M : zzAvg 2715 1538 [7,11] (-1) u6x0 v512M = v612M := by decide +kernel
lemma h612M : (v512M:ℤ) * packLarge (2^2715) 1538 [7,11].toFinset t6 (-1) ≡ (v612M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e612M
noncomputable def v613P : ℕ := eval% zzAvg 2715 1538 [3,7,11] 1 u6x0 v513P
lemma e613P : zzAvg 2715 1538 [3,7,11] 1 u6x0 v513P = v613P := by decide +kernel
lemma h613P : (v513P:ℤ) * packLarge (2^2715) 1538 [3,7,11].toFinset t6 1 ≡ (v613P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e613P
noncomputable def v613M : ℕ := eval% zzAvg 2715 1538 [3,7,11] (-1) u6x0 v513M
lemma e613M : zzAvg 2715 1538 [3,7,11] (-1) u6x0 v513M = v613M := by decide +kernel
lemma h613M : (v513M:ℤ) * packLarge (2^2715) 1538 [3,7,11].toFinset t6 (-1) ≡ (v613M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e613M
noncomputable def v614P : ℕ := eval% zzAvg 2715 1538 [5,7,11] 1 u6x0 v514P
lemma e614P : zzAvg 2715 1538 [5,7,11] 1 u6x0 v514P = v614P := by decide +kernel
lemma h614P : (v514P:ℤ) * packLarge (2^2715) 1538 [5,7,11].toFinset t6 1 ≡ (v614P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e614P
noncomputable def v614M : ℕ := eval% zzAvg 2715 1538 [5,7,11] (-1) u6x0 v514M
lemma e614M : zzAvg 2715 1538 [5,7,11] (-1) u6x0 v514M = v614M := by decide +kernel
lemma h614M : (v514M:ℤ) * packLarge (2^2715) 1538 [5,7,11].toFinset t6 (-1) ≡ (v614M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e614M
noncomputable def v615P : ℕ := eval% zzAvg 2715 1538 [3,5,7,11] 1 u6x0 v515P
lemma e615P : zzAvg 2715 1538 [3,5,7,11] 1 u6x0 v515P = v615P := by decide +kernel
lemma h615P : (v515P:ℤ) * packLarge (2^2715) 1538 [3,5,7,11].toFinset t6 1 ≡ (v615P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e615P
noncomputable def v615M : ℕ := eval% zzAvg 2715 1538 [3,5,7,11] (-1) u6x0 v515M
lemma e615M : zzAvg 2715 1538 [3,5,7,11] (-1) u6x0 v515M = v615M := by decide +kernel
lemma h615M : (v515M:ℤ) * packLarge (2^2715) 1538 [3,5,7,11].toFinset t6 (-1) ≡ (v615M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e615M
noncomputable def v616P : ℕ := eval% zzAvg 2715 1538 [13] 1 u6x0 v516P
lemma e616P : zzAvg 2715 1538 [13] 1 u6x0 v516P = v616P := by decide +kernel
lemma h616P : (v516P:ℤ) * packLarge (2^2715) 1538 [13].toFinset t6 1 ≡ (v616P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e616P
noncomputable def v616M : ℕ := eval% zzAvg 2715 1538 [13] (-1) u6x0 v516M
lemma e616M : zzAvg 2715 1538 [13] (-1) u6x0 v516M = v616M := by decide +kernel
lemma h616M : (v516M:ℤ) * packLarge (2^2715) 1538 [13].toFinset t6 (-1) ≡ (v616M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e616M
noncomputable def v617P : ℕ := eval% zzAvg 2715 1538 [3,13] 1 u6x0 v517P
lemma e617P : zzAvg 2715 1538 [3,13] 1 u6x0 v517P = v617P := by decide +kernel
lemma h617P : (v517P:ℤ) * packLarge (2^2715) 1538 [3,13].toFinset t6 1 ≡ (v617P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e617P
noncomputable def v617M : ℕ := eval% zzAvg 2715 1538 [3,13] (-1) u6x0 v517M
lemma e617M : zzAvg 2715 1538 [3,13] (-1) u6x0 v517M = v617M := by decide +kernel
lemma h617M : (v517M:ℤ) * packLarge (2^2715) 1538 [3,13].toFinset t6 (-1) ≡ (v617M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e617M
noncomputable def v618P : ℕ := eval% zzAvg 2715 1538 [5,13] 1 u6x0 v518P
lemma e618P : zzAvg 2715 1538 [5,13] 1 u6x0 v518P = v618P := by decide +kernel
lemma h618P : (v518P:ℤ) * packLarge (2^2715) 1538 [5,13].toFinset t6 1 ≡ (v618P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e618P
noncomputable def v618M : ℕ := eval% zzAvg 2715 1538 [5,13] (-1) u6x0 v518M
lemma e618M : zzAvg 2715 1538 [5,13] (-1) u6x0 v518M = v618M := by decide +kernel
lemma h618M : (v518M:ℤ) * packLarge (2^2715) 1538 [5,13].toFinset t6 (-1) ≡ (v618M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e618M
noncomputable def v619P : ℕ := eval% zzAvg 2715 1538 [3,5,13] 1 u6x0 v519P
lemma e619P : zzAvg 2715 1538 [3,5,13] 1 u6x0 v519P = v619P := by decide +kernel
lemma h619P : (v519P:ℤ) * packLarge (2^2715) 1538 [3,5,13].toFinset t6 1 ≡ (v619P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e619P
noncomputable def v619M : ℕ := eval% zzAvg 2715 1538 [3,5,13] (-1) u6x0 v519M
lemma e619M : zzAvg 2715 1538 [3,5,13] (-1) u6x0 v519M = v619M := by decide +kernel
lemma h619M : (v519M:ℤ) * packLarge (2^2715) 1538 [3,5,13].toFinset t6 (-1) ≡ (v619M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e619M
noncomputable def v620P : ℕ := eval% zzAvg 2715 1538 [7,13] 1 u6x0 v520P
lemma e620P : zzAvg 2715 1538 [7,13] 1 u6x0 v520P = v620P := by decide +kernel
lemma h620P : (v520P:ℤ) * packLarge (2^2715) 1538 [7,13].toFinset t6 1 ≡ (v620P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e620P
noncomputable def v620M : ℕ := eval% zzAvg 2715 1538 [7,13] (-1) u6x0 v520M
lemma e620M : zzAvg 2715 1538 [7,13] (-1) u6x0 v520M = v620M := by decide +kernel
lemma h620M : (v520M:ℤ) * packLarge (2^2715) 1538 [7,13].toFinset t6 (-1) ≡ (v620M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e620M
noncomputable def v621P : ℕ := eval% zzAvg 2715 1538 [3,7,13] 1 u6x0 v521P
lemma e621P : zzAvg 2715 1538 [3,7,13] 1 u6x0 v521P = v621P := by decide +kernel
lemma h621P : (v521P:ℤ) * packLarge (2^2715) 1538 [3,7,13].toFinset t6 1 ≡ (v621P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e621P
noncomputable def v621M : ℕ := eval% zzAvg 2715 1538 [3,7,13] (-1) u6x0 v521M
lemma e621M : zzAvg 2715 1538 [3,7,13] (-1) u6x0 v521M = v621M := by decide +kernel
lemma h621M : (v521M:ℤ) * packLarge (2^2715) 1538 [3,7,13].toFinset t6 (-1) ≡ (v621M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e621M
noncomputable def v622P : ℕ := eval% zzAvg 2715 1538 [5,7,13] 1 u6x0 v522P
lemma e622P : zzAvg 2715 1538 [5,7,13] 1 u6x0 v522P = v622P := by decide +kernel
lemma h622P : (v522P:ℤ) * packLarge (2^2715) 1538 [5,7,13].toFinset t6 1 ≡ (v622P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e622P
noncomputable def v622M : ℕ := eval% zzAvg 2715 1538 [5,7,13] (-1) u6x0 v522M
lemma e622M : zzAvg 2715 1538 [5,7,13] (-1) u6x0 v522M = v622M := by decide +kernel
lemma h622M : (v522M:ℤ) * packLarge (2^2715) 1538 [5,7,13].toFinset t6 (-1) ≡ (v622M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e622M
noncomputable def v623P : ℕ := eval% zzAvg 2715 1538 [3,5,7,13] 1 u6x0 v523P
lemma e623P : zzAvg 2715 1538 [3,5,7,13] 1 u6x0 v523P = v623P := by decide +kernel
lemma h623P : (v523P:ℤ) * packLarge (2^2715) 1538 [3,5,7,13].toFinset t6 1 ≡ (v623P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e623P
noncomputable def v623M : ℕ := eval% zzAvg 2715 1538 [3,5,7,13] (-1) u6x0 v523M
lemma e623M : zzAvg 2715 1538 [3,5,7,13] (-1) u6x0 v523M = v623M := by decide +kernel
lemma h623M : (v523M:ℤ) * packLarge (2^2715) 1538 [3,5,7,13].toFinset t6 (-1) ≡ (v623M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e623M
noncomputable def v624P : ℕ := eval% zzAvg 2715 1538 [11,13] 1 u6x0 v524P
lemma e624P : zzAvg 2715 1538 [11,13] 1 u6x0 v524P = v624P := by decide +kernel
lemma h624P : (v524P:ℤ) * packLarge (2^2715) 1538 [11,13].toFinset t6 1 ≡ (v624P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e624P
noncomputable def v624M : ℕ := eval% zzAvg 2715 1538 [11,13] (-1) u6x0 v524M
lemma e624M : zzAvg 2715 1538 [11,13] (-1) u6x0 v524M = v624M := by decide +kernel
lemma h624M : (v524M:ℤ) * packLarge (2^2715) 1538 [11,13].toFinset t6 (-1) ≡ (v624M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e624M
noncomputable def v625P : ℕ := eval% zzAvg 2715 1538 [3,11,13] 1 u6x0 v525P
lemma e625P : zzAvg 2715 1538 [3,11,13] 1 u6x0 v525P = v625P := by decide +kernel
lemma h625P : (v525P:ℤ) * packLarge (2^2715) 1538 [3,11,13].toFinset t6 1 ≡ (v625P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e625P
noncomputable def v625M : ℕ := eval% zzAvg 2715 1538 [3,11,13] (-1) u6x0 v525M
lemma e625M : zzAvg 2715 1538 [3,11,13] (-1) u6x0 v525M = v625M := by decide +kernel
lemma h625M : (v525M:ℤ) * packLarge (2^2715) 1538 [3,11,13].toFinset t6 (-1) ≡ (v625M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e625M
noncomputable def v626P : ℕ := eval% zzAvg 2715 1538 [5,11,13] 1 u6x0 v526P
lemma e626P : zzAvg 2715 1538 [5,11,13] 1 u6x0 v526P = v626P := by decide +kernel
lemma h626P : (v526P:ℤ) * packLarge (2^2715) 1538 [5,11,13].toFinset t6 1 ≡ (v626P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e626P
noncomputable def v626M : ℕ := eval% zzAvg 2715 1538 [5,11,13] (-1) u6x0 v526M
lemma e626M : zzAvg 2715 1538 [5,11,13] (-1) u6x0 v526M = v626M := by decide +kernel
lemma h626M : (v526M:ℤ) * packLarge (2^2715) 1538 [5,11,13].toFinset t6 (-1) ≡ (v626M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e626M
noncomputable def v627P : ℕ := eval% zzAvg 2715 1538 [3,5,11,13] 1 u6x0 v527P
lemma e627P : zzAvg 2715 1538 [3,5,11,13] 1 u6x0 v527P = v627P := by decide +kernel
lemma h627P : (v527P:ℤ) * packLarge (2^2715) 1538 [3,5,11,13].toFinset t6 1 ≡ (v627P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e627P
noncomputable def v627M : ℕ := eval% zzAvg 2715 1538 [3,5,11,13] (-1) u6x0 v527M
lemma e627M : zzAvg 2715 1538 [3,5,11,13] (-1) u6x0 v527M = v627M := by decide +kernel
lemma h627M : (v527M:ℤ) * packLarge (2^2715) 1538 [3,5,11,13].toFinset t6 (-1) ≡ (v627M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e627M
noncomputable def v628P : ℕ := eval% zzAvg 2715 1538 [7,11,13] 1 u6x0 v528P
lemma e628P : zzAvg 2715 1538 [7,11,13] 1 u6x0 v528P = v628P := by decide +kernel
lemma h628P : (v528P:ℤ) * packLarge (2^2715) 1538 [7,11,13].toFinset t6 1 ≡ (v628P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e628P
noncomputable def v628M : ℕ := eval% zzAvg 2715 1538 [7,11,13] (-1) u6x0 v528M
lemma e628M : zzAvg 2715 1538 [7,11,13] (-1) u6x0 v528M = v628M := by decide +kernel
lemma h628M : (v528M:ℤ) * packLarge (2^2715) 1538 [7,11,13].toFinset t6 (-1) ≡ (v628M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e628M
noncomputable def v629P : ℕ := eval% zzAvg 2715 1538 [3,7,11,13] 1 u6x0 v529P
lemma e629P : zzAvg 2715 1538 [3,7,11,13] 1 u6x0 v529P = v629P := by decide +kernel
lemma h629P : (v529P:ℤ) * packLarge (2^2715) 1538 [3,7,11,13].toFinset t6 1 ≡ (v629P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e629P
noncomputable def v629M : ℕ := eval% zzAvg 2715 1538 [3,7,11,13] (-1) u6x0 v529M
lemma e629M : zzAvg 2715 1538 [3,7,11,13] (-1) u6x0 v529M = v629M := by decide +kernel
lemma h629M : (v529M:ℤ) * packLarge (2^2715) 1538 [3,7,11,13].toFinset t6 (-1) ≡ (v629M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e629M
noncomputable def v630P : ℕ := eval% zzAvg 2715 1538 [5,7,11,13] 1 u6x0 v530P
lemma e630P : zzAvg 2715 1538 [5,7,11,13] 1 u6x0 v530P = v630P := by decide +kernel
lemma h630P : (v530P:ℤ) * packLarge (2^2715) 1538 [5,7,11,13].toFinset t6 1 ≡ (v630P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e630P
noncomputable def v630M : ℕ := eval% zzAvg 2715 1538 [5,7,11,13] (-1) u6x0 v530M
lemma e630M : zzAvg 2715 1538 [5,7,11,13] (-1) u6x0 v530M = v630M := by decide +kernel
lemma h630M : (v530M:ℤ) * packLarge (2^2715) 1538 [5,7,11,13].toFinset t6 (-1) ≡ (v630M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e630M
noncomputable def v631P : ℕ := eval% zzAvg 2715 1538 [3,5,7,11,13] 1 u6x0 v531P
lemma e631P : zzAvg 2715 1538 [3,5,7,11,13] 1 u6x0 v531P = v631P := by decide +kernel
lemma h631P : (v531P:ℤ) * packLarge (2^2715) 1538 [3,5,7,11,13].toFinset t6 1 ≡ (v631P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e631P
noncomputable def v631M : ℕ := eval% zzAvg 2715 1538 [3,5,7,11,13] (-1) u6x0 v531M
lemma e631M : zzAvg 2715 1538 [3,5,7,11,13] (-1) u6x0 v531M = v631M := by decide +kernel
lemma h631M : (v531M:ℤ) * packLarge (2^2715) 1538 [3,5,7,11,13].toFinset t6 (-1) ≡ (v631M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e631M
noncomputable def v632P : ℕ := eval% zzAvg 2715 1538 [17] 1 u6x0 v500P
lemma e632P : zzAvg 2715 1538 [17] 1 u6x0 v500P = v632P := by decide +kernel
lemma h632P : (v500P:ℤ) * packLarge (2^2715) 1538 [17].toFinset t6 1 ≡ (v632P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e632P
noncomputable def v632M : ℕ := eval% zzAvg 2715 1538 [17] (-1) u6x0 v500M
lemma e632M : zzAvg 2715 1538 [17] (-1) u6x0 v500M = v632M := by decide +kernel
lemma h632M : (v500M:ℤ) * packLarge (2^2715) 1538 [17].toFinset t6 (-1) ≡ (v632M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e632M
noncomputable def v633P : ℕ := eval% zzAvg 2715 1538 [3,17] 1 u6x0 v501P
lemma e633P : zzAvg 2715 1538 [3,17] 1 u6x0 v501P = v633P := by decide +kernel
lemma h633P : (v501P:ℤ) * packLarge (2^2715) 1538 [3,17].toFinset t6 1 ≡ (v633P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e633P
noncomputable def v633M : ℕ := eval% zzAvg 2715 1538 [3,17] (-1) u6x0 v501M
lemma e633M : zzAvg 2715 1538 [3,17] (-1) u6x0 v501M = v633M := by decide +kernel
lemma h633M : (v501M:ℤ) * packLarge (2^2715) 1538 [3,17].toFinset t6 (-1) ≡ (v633M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e633M
noncomputable def v634P : ℕ := eval% zzAvg 2715 1538 [5,17] 1 u6x0 v502P
lemma e634P : zzAvg 2715 1538 [5,17] 1 u6x0 v502P = v634P := by decide +kernel
lemma h634P : (v502P:ℤ) * packLarge (2^2715) 1538 [5,17].toFinset t6 1 ≡ (v634P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e634P
noncomputable def v634M : ℕ := eval% zzAvg 2715 1538 [5,17] (-1) u6x0 v502M
lemma e634M : zzAvg 2715 1538 [5,17] (-1) u6x0 v502M = v634M := by decide +kernel
lemma h634M : (v502M:ℤ) * packLarge (2^2715) 1538 [5,17].toFinset t6 (-1) ≡ (v634M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e634M
noncomputable def v635P : ℕ := eval% zzAvg 2715 1538 [3,5,17] 1 u6x0 v503P
lemma e635P : zzAvg 2715 1538 [3,5,17] 1 u6x0 v503P = v635P := by decide +kernel
lemma h635P : (v503P:ℤ) * packLarge (2^2715) 1538 [3,5,17].toFinset t6 1 ≡ (v635P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e635P
noncomputable def v635M : ℕ := eval% zzAvg 2715 1538 [3,5,17] (-1) u6x0 v503M
lemma e635M : zzAvg 2715 1538 [3,5,17] (-1) u6x0 v503M = v635M := by decide +kernel
lemma h635M : (v503M:ℤ) * packLarge (2^2715) 1538 [3,5,17].toFinset t6 (-1) ≡ (v635M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e635M
noncomputable def v636P : ℕ := eval% zzAvg 2715 1538 [7,17] 1 u6x0 v504P
lemma e636P : zzAvg 2715 1538 [7,17] 1 u6x0 v504P = v636P := by decide +kernel
lemma h636P : (v504P:ℤ) * packLarge (2^2715) 1538 [7,17].toFinset t6 1 ≡ (v636P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e636P
noncomputable def v636M : ℕ := eval% zzAvg 2715 1538 [7,17] (-1) u6x0 v504M
lemma e636M : zzAvg 2715 1538 [7,17] (-1) u6x0 v504M = v636M := by decide +kernel
lemma h636M : (v504M:ℤ) * packLarge (2^2715) 1538 [7,17].toFinset t6 (-1) ≡ (v636M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e636M
noncomputable def v637P : ℕ := eval% zzAvg 2715 1538 [3,7,17] 1 u6x0 v505P
lemma e637P : zzAvg 2715 1538 [3,7,17] 1 u6x0 v505P = v637P := by decide +kernel
lemma h637P : (v505P:ℤ) * packLarge (2^2715) 1538 [3,7,17].toFinset t6 1 ≡ (v637P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e637P
noncomputable def v637M : ℕ := eval% zzAvg 2715 1538 [3,7,17] (-1) u6x0 v505M
lemma e637M : zzAvg 2715 1538 [3,7,17] (-1) u6x0 v505M = v637M := by decide +kernel
lemma h637M : (v505M:ℤ) * packLarge (2^2715) 1538 [3,7,17].toFinset t6 (-1) ≡ (v637M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e637M
noncomputable def v638P : ℕ := eval% zzAvg 2715 1538 [5,7,17] 1 u6x0 v506P
lemma e638P : zzAvg 2715 1538 [5,7,17] 1 u6x0 v506P = v638P := by decide +kernel
lemma h638P : (v506P:ℤ) * packLarge (2^2715) 1538 [5,7,17].toFinset t6 1 ≡ (v638P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e638P
noncomputable def v638M : ℕ := eval% zzAvg 2715 1538 [5,7,17] (-1) u6x0 v506M
lemma e638M : zzAvg 2715 1538 [5,7,17] (-1) u6x0 v506M = v638M := by decide +kernel
lemma h638M : (v506M:ℤ) * packLarge (2^2715) 1538 [5,7,17].toFinset t6 (-1) ≡ (v638M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e638M
noncomputable def v639P : ℕ := eval% zzAvg 2715 1538 [3,5,7,17] 1 u6x0 v507P
lemma e639P : zzAvg 2715 1538 [3,5,7,17] 1 u6x0 v507P = v639P := by decide +kernel
lemma h639P : (v507P:ℤ) * packLarge (2^2715) 1538 [3,5,7,17].toFinset t6 1 ≡ (v639P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e639P
noncomputable def v639M : ℕ := eval% zzAvg 2715 1538 [3,5,7,17] (-1) u6x0 v507M
lemma e639M : zzAvg 2715 1538 [3,5,7,17] (-1) u6x0 v507M = v639M := by decide +kernel
lemma h639M : (v507M:ℤ) * packLarge (2^2715) 1538 [3,5,7,17].toFinset t6 (-1) ≡ (v639M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e639M
noncomputable def v640P : ℕ := eval% zzAvg 2715 1538 [11,17] 1 u6x0 v508P
lemma e640P : zzAvg 2715 1538 [11,17] 1 u6x0 v508P = v640P := by decide +kernel
lemma h640P : (v508P:ℤ) * packLarge (2^2715) 1538 [11,17].toFinset t6 1 ≡ (v640P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e640P
noncomputable def v640M : ℕ := eval% zzAvg 2715 1538 [11,17] (-1) u6x0 v508M
lemma e640M : zzAvg 2715 1538 [11,17] (-1) u6x0 v508M = v640M := by decide +kernel
lemma h640M : (v508M:ℤ) * packLarge (2^2715) 1538 [11,17].toFinset t6 (-1) ≡ (v640M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e640M
noncomputable def v641P : ℕ := eval% zzAvg 2715 1538 [3,11,17] 1 u6x0 v509P
lemma e641P : zzAvg 2715 1538 [3,11,17] 1 u6x0 v509P = v641P := by decide +kernel
lemma h641P : (v509P:ℤ) * packLarge (2^2715) 1538 [3,11,17].toFinset t6 1 ≡ (v641P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e641P
noncomputable def v641M : ℕ := eval% zzAvg 2715 1538 [3,11,17] (-1) u6x0 v509M
lemma e641M : zzAvg 2715 1538 [3,11,17] (-1) u6x0 v509M = v641M := by decide +kernel
lemma h641M : (v509M:ℤ) * packLarge (2^2715) 1538 [3,11,17].toFinset t6 (-1) ≡ (v641M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e641M
noncomputable def v642P : ℕ := eval% zzAvg 2715 1538 [5,11,17] 1 u6x0 v510P
lemma e642P : zzAvg 2715 1538 [5,11,17] 1 u6x0 v510P = v642P := by decide +kernel
lemma h642P : (v510P:ℤ) * packLarge (2^2715) 1538 [5,11,17].toFinset t6 1 ≡ (v642P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e642P
noncomputable def v642M : ℕ := eval% zzAvg 2715 1538 [5,11,17] (-1) u6x0 v510M
lemma e642M : zzAvg 2715 1538 [5,11,17] (-1) u6x0 v510M = v642M := by decide +kernel
lemma h642M : (v510M:ℤ) * packLarge (2^2715) 1538 [5,11,17].toFinset t6 (-1) ≡ (v642M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e642M
noncomputable def v643P : ℕ := eval% zzAvg 2715 1538 [3,5,11,17] 1 u6x0 v511P
lemma e643P : zzAvg 2715 1538 [3,5,11,17] 1 u6x0 v511P = v643P := by decide +kernel
lemma h643P : (v511P:ℤ) * packLarge (2^2715) 1538 [3,5,11,17].toFinset t6 1 ≡ (v643P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e643P
noncomputable def v643M : ℕ := eval% zzAvg 2715 1538 [3,5,11,17] (-1) u6x0 v511M
lemma e643M : zzAvg 2715 1538 [3,5,11,17] (-1) u6x0 v511M = v643M := by decide +kernel
lemma h643M : (v511M:ℤ) * packLarge (2^2715) 1538 [3,5,11,17].toFinset t6 (-1) ≡ (v643M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e643M
noncomputable def v644P : ℕ := eval% zzAvg 2715 1538 [7,11,17] 1 u6x0 v512P
lemma e644P : zzAvg 2715 1538 [7,11,17] 1 u6x0 v512P = v644P := by decide +kernel
lemma h644P : (v512P:ℤ) * packLarge (2^2715) 1538 [7,11,17].toFinset t6 1 ≡ (v644P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e644P
noncomputable def v644M : ℕ := eval% zzAvg 2715 1538 [7,11,17] (-1) u6x0 v512M
lemma e644M : zzAvg 2715 1538 [7,11,17] (-1) u6x0 v512M = v644M := by decide +kernel
lemma h644M : (v512M:ℤ) * packLarge (2^2715) 1538 [7,11,17].toFinset t6 (-1) ≡ (v644M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e644M
noncomputable def v645P : ℕ := eval% zzAvg 2715 1538 [3,7,11,17] 1 u6x0 v513P
lemma e645P : zzAvg 2715 1538 [3,7,11,17] 1 u6x0 v513P = v645P := by decide +kernel
lemma h645P : (v513P:ℤ) * packLarge (2^2715) 1538 [3,7,11,17].toFinset t6 1 ≡ (v645P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e645P
noncomputable def v645M : ℕ := eval% zzAvg 2715 1538 [3,7,11,17] (-1) u6x0 v513M
lemma e645M : zzAvg 2715 1538 [3,7,11,17] (-1) u6x0 v513M = v645M := by decide +kernel
lemma h645M : (v513M:ℤ) * packLarge (2^2715) 1538 [3,7,11,17].toFinset t6 (-1) ≡ (v645M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e645M
noncomputable def v646P : ℕ := eval% zzAvg 2715 1538 [5,7,11,17] 1 u6x0 v514P
lemma e646P : zzAvg 2715 1538 [5,7,11,17] 1 u6x0 v514P = v646P := by decide +kernel
lemma h646P : (v514P:ℤ) * packLarge (2^2715) 1538 [5,7,11,17].toFinset t6 1 ≡ (v646P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e646P
noncomputable def v646M : ℕ := eval% zzAvg 2715 1538 [5,7,11,17] (-1) u6x0 v514M
lemma e646M : zzAvg 2715 1538 [5,7,11,17] (-1) u6x0 v514M = v646M := by decide +kernel
lemma h646M : (v514M:ℤ) * packLarge (2^2715) 1538 [5,7,11,17].toFinset t6 (-1) ≡ (v646M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e646M
noncomputable def v647P : ℕ := eval% zzAvg 2715 1538 [3,5,7,11,17] 1 u6x0 v515P
lemma e647P : zzAvg 2715 1538 [3,5,7,11,17] 1 u6x0 v515P = v647P := by decide +kernel
lemma h647P : (v515P:ℤ) * packLarge (2^2715) 1538 [3,5,7,11,17].toFinset t6 1 ≡ (v647P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e647P
noncomputable def v647M : ℕ := eval% zzAvg 2715 1538 [3,5,7,11,17] (-1) u6x0 v515M
lemma e647M : zzAvg 2715 1538 [3,5,7,11,17] (-1) u6x0 v515M = v647M := by decide +kernel
lemma h647M : (v515M:ℤ) * packLarge (2^2715) 1538 [3,5,7,11,17].toFinset t6 (-1) ≡ (v647M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e647M
noncomputable def v648P : ℕ := eval% zzAvg 2715 1538 [13,17] 1 u6x0 v516P
lemma e648P : zzAvg 2715 1538 [13,17] 1 u6x0 v516P = v648P := by decide +kernel
lemma h648P : (v516P:ℤ) * packLarge (2^2715) 1538 [13,17].toFinset t6 1 ≡ (v648P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e648P
noncomputable def v648M : ℕ := eval% zzAvg 2715 1538 [13,17] (-1) u6x0 v516M
lemma e648M : zzAvg 2715 1538 [13,17] (-1) u6x0 v516M = v648M := by decide +kernel
lemma h648M : (v516M:ℤ) * packLarge (2^2715) 1538 [13,17].toFinset t6 (-1) ≡ (v648M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e648M
noncomputable def v649P : ℕ := eval% zzAvg 2715 1538 [3,13,17] 1 u6x0 v517P
lemma e649P : zzAvg 2715 1538 [3,13,17] 1 u6x0 v517P = v649P := by decide +kernel
lemma h649P : (v517P:ℤ) * packLarge (2^2715) 1538 [3,13,17].toFinset t6 1 ≡ (v649P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e649P
noncomputable def v649M : ℕ := eval% zzAvg 2715 1538 [3,13,17] (-1) u6x0 v517M
lemma e649M : zzAvg 2715 1538 [3,13,17] (-1) u6x0 v517M = v649M := by decide +kernel
lemma h649M : (v517M:ℤ) * packLarge (2^2715) 1538 [3,13,17].toFinset t6 (-1) ≡ (v649M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e649M
noncomputable def v650P : ℕ := eval% zzAvg 2715 1538 [5,13,17] 1 u6x0 v518P
lemma e650P : zzAvg 2715 1538 [5,13,17] 1 u6x0 v518P = v650P := by decide +kernel
lemma h650P : (v518P:ℤ) * packLarge (2^2715) 1538 [5,13,17].toFinset t6 1 ≡ (v650P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e650P
noncomputable def v650M : ℕ := eval% zzAvg 2715 1538 [5,13,17] (-1) u6x0 v518M
lemma e650M : zzAvg 2715 1538 [5,13,17] (-1) u6x0 v518M = v650M := by decide +kernel
lemma h650M : (v518M:ℤ) * packLarge (2^2715) 1538 [5,13,17].toFinset t6 (-1) ≡ (v650M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e650M
noncomputable def v651P : ℕ := eval% zzAvg 2715 1538 [3,5,13,17] 1 u6x0 v519P
lemma e651P : zzAvg 2715 1538 [3,5,13,17] 1 u6x0 v519P = v651P := by decide +kernel
lemma h651P : (v519P:ℤ) * packLarge (2^2715) 1538 [3,5,13,17].toFinset t6 1 ≡ (v651P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e651P
noncomputable def v651M : ℕ := eval% zzAvg 2715 1538 [3,5,13,17] (-1) u6x0 v519M
lemma e651M : zzAvg 2715 1538 [3,5,13,17] (-1) u6x0 v519M = v651M := by decide +kernel
lemma h651M : (v519M:ℤ) * packLarge (2^2715) 1538 [3,5,13,17].toFinset t6 (-1) ≡ (v651M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e651M
noncomputable def v652P : ℕ := eval% zzAvg 2715 1538 [7,13,17] 1 u6x0 v520P
lemma e652P : zzAvg 2715 1538 [7,13,17] 1 u6x0 v520P = v652P := by decide +kernel
lemma h652P : (v520P:ℤ) * packLarge (2^2715) 1538 [7,13,17].toFinset t6 1 ≡ (v652P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e652P
noncomputable def v652M : ℕ := eval% zzAvg 2715 1538 [7,13,17] (-1) u6x0 v520M
lemma e652M : zzAvg 2715 1538 [7,13,17] (-1) u6x0 v520M = v652M := by decide +kernel
lemma h652M : (v520M:ℤ) * packLarge (2^2715) 1538 [7,13,17].toFinset t6 (-1) ≡ (v652M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e652M
noncomputable def v653P : ℕ := eval% zzAvg 2715 1538 [3,7,13,17] 1 u6x0 v521P
lemma e653P : zzAvg 2715 1538 [3,7,13,17] 1 u6x0 v521P = v653P := by decide +kernel
lemma h653P : (v521P:ℤ) * packLarge (2^2715) 1538 [3,7,13,17].toFinset t6 1 ≡ (v653P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e653P
noncomputable def v653M : ℕ := eval% zzAvg 2715 1538 [3,7,13,17] (-1) u6x0 v521M
lemma e653M : zzAvg 2715 1538 [3,7,13,17] (-1) u6x0 v521M = v653M := by decide +kernel
lemma h653M : (v521M:ℤ) * packLarge (2^2715) 1538 [3,7,13,17].toFinset t6 (-1) ≡ (v653M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e653M
noncomputable def v654P : ℕ := eval% zzAvg 2715 1538 [5,7,13,17] 1 u6x0 v522P
lemma e654P : zzAvg 2715 1538 [5,7,13,17] 1 u6x0 v522P = v654P := by decide +kernel
lemma h654P : (v522P:ℤ) * packLarge (2^2715) 1538 [5,7,13,17].toFinset t6 1 ≡ (v654P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e654P
noncomputable def v654M : ℕ := eval% zzAvg 2715 1538 [5,7,13,17] (-1) u6x0 v522M
lemma e654M : zzAvg 2715 1538 [5,7,13,17] (-1) u6x0 v522M = v654M := by decide +kernel
lemma h654M : (v522M:ℤ) * packLarge (2^2715) 1538 [5,7,13,17].toFinset t6 (-1) ≡ (v654M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e654M
noncomputable def v655P : ℕ := eval% zzAvg 2715 1538 [3,5,7,13,17] 1 u6x0 v523P
lemma e655P : zzAvg 2715 1538 [3,5,7,13,17] 1 u6x0 v523P = v655P := by decide +kernel
lemma h655P : (v523P:ℤ) * packLarge (2^2715) 1538 [3,5,7,13,17].toFinset t6 1 ≡ (v655P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e655P
noncomputable def v655M : ℕ := eval% zzAvg 2715 1538 [3,5,7,13,17] (-1) u6x0 v523M
lemma e655M : zzAvg 2715 1538 [3,5,7,13,17] (-1) u6x0 v523M = v655M := by decide +kernel
lemma h655M : (v523M:ℤ) * packLarge (2^2715) 1538 [3,5,7,13,17].toFinset t6 (-1) ≡ (v655M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e655M
noncomputable def v656P : ℕ := eval% zzAvg 2715 1538 [11,13,17] 1 u6x0 v524P
lemma e656P : zzAvg 2715 1538 [11,13,17] 1 u6x0 v524P = v656P := by decide +kernel
lemma h656P : (v524P:ℤ) * packLarge (2^2715) 1538 [11,13,17].toFinset t6 1 ≡ (v656P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e656P
noncomputable def v656M : ℕ := eval% zzAvg 2715 1538 [11,13,17] (-1) u6x0 v524M
lemma e656M : zzAvg 2715 1538 [11,13,17] (-1) u6x0 v524M = v656M := by decide +kernel
lemma h656M : (v524M:ℤ) * packLarge (2^2715) 1538 [11,13,17].toFinset t6 (-1) ≡ (v656M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e656M
noncomputable def v657P : ℕ := eval% zzAvg 2715 1538 [3,11,13,17] 1 u6x0 v525P
lemma e657P : zzAvg 2715 1538 [3,11,13,17] 1 u6x0 v525P = v657P := by decide +kernel
lemma h657P : (v525P:ℤ) * packLarge (2^2715) 1538 [3,11,13,17].toFinset t6 1 ≡ (v657P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e657P
noncomputable def v657M : ℕ := eval% zzAvg 2715 1538 [3,11,13,17] (-1) u6x0 v525M
lemma e657M : zzAvg 2715 1538 [3,11,13,17] (-1) u6x0 v525M = v657M := by decide +kernel
lemma h657M : (v525M:ℤ) * packLarge (2^2715) 1538 [3,11,13,17].toFinset t6 (-1) ≡ (v657M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e657M
noncomputable def v658P : ℕ := eval% zzAvg 2715 1538 [5,11,13,17] 1 u6x0 v526P
lemma e658P : zzAvg 2715 1538 [5,11,13,17] 1 u6x0 v526P = v658P := by decide +kernel
lemma h658P : (v526P:ℤ) * packLarge (2^2715) 1538 [5,11,13,17].toFinset t6 1 ≡ (v658P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e658P
noncomputable def v658M : ℕ := eval% zzAvg 2715 1538 [5,11,13,17] (-1) u6x0 v526M
lemma e658M : zzAvg 2715 1538 [5,11,13,17] (-1) u6x0 v526M = v658M := by decide +kernel
lemma h658M : (v526M:ℤ) * packLarge (2^2715) 1538 [5,11,13,17].toFinset t6 (-1) ≡ (v658M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e658M
noncomputable def v659P : ℕ := eval% zzAvg 2715 1538 [3,5,11,13,17] 1 u6x0 v527P
lemma e659P : zzAvg 2715 1538 [3,5,11,13,17] 1 u6x0 v527P = v659P := by decide +kernel
lemma h659P : (v527P:ℤ) * packLarge (2^2715) 1538 [3,5,11,13,17].toFinset t6 1 ≡ (v659P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e659P
noncomputable def v659M : ℕ := eval% zzAvg 2715 1538 [3,5,11,13,17] (-1) u6x0 v527M
lemma e659M : zzAvg 2715 1538 [3,5,11,13,17] (-1) u6x0 v527M = v659M := by decide +kernel
lemma h659M : (v527M:ℤ) * packLarge (2^2715) 1538 [3,5,11,13,17].toFinset t6 (-1) ≡ (v659M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e659M
noncomputable def v660P : ℕ := eval% zzAvg 2715 1538 [7,11,13,17] 1 u6x0 v528P
lemma e660P : zzAvg 2715 1538 [7,11,13,17] 1 u6x0 v528P = v660P := by decide +kernel
lemma h660P : (v528P:ℤ) * packLarge (2^2715) 1538 [7,11,13,17].toFinset t6 1 ≡ (v660P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e660P
noncomputable def v660M : ℕ := eval% zzAvg 2715 1538 [7,11,13,17] (-1) u6x0 v528M
lemma e660M : zzAvg 2715 1538 [7,11,13,17] (-1) u6x0 v528M = v660M := by decide +kernel
lemma h660M : (v528M:ℤ) * packLarge (2^2715) 1538 [7,11,13,17].toFinset t6 (-1) ≡ (v660M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e660M
noncomputable def v661P : ℕ := eval% zzAvg 2715 1538 [3,7,11,13,17] 1 u6x0 v529P
lemma e661P : zzAvg 2715 1538 [3,7,11,13,17] 1 u6x0 v529P = v661P := by decide +kernel
lemma h661P : (v529P:ℤ) * packLarge (2^2715) 1538 [3,7,11,13,17].toFinset t6 1 ≡ (v661P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e661P
noncomputable def v661M : ℕ := eval% zzAvg 2715 1538 [3,7,11,13,17] (-1) u6x0 v529M
lemma e661M : zzAvg 2715 1538 [3,7,11,13,17] (-1) u6x0 v529M = v661M := by decide +kernel
lemma h661M : (v529M:ℤ) * packLarge (2^2715) 1538 [3,7,11,13,17].toFinset t6 (-1) ≡ (v661M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e661M
noncomputable def v662P : ℕ := eval% zzAvg 2715 1538 [5,7,11,13,17] 1 u6x0 v530P
lemma e662P : zzAvg 2715 1538 [5,7,11,13,17] 1 u6x0 v530P = v662P := by decide +kernel
lemma h662P : (v530P:ℤ) * packLarge (2^2715) 1538 [5,7,11,13,17].toFinset t6 1 ≡ (v662P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e662P
noncomputable def v662M : ℕ := eval% zzAvg 2715 1538 [5,7,11,13,17] (-1) u6x0 v530M
lemma e662M : zzAvg 2715 1538 [5,7,11,13,17] (-1) u6x0 v530M = v662M := by decide +kernel
lemma h662M : (v530M:ℤ) * packLarge (2^2715) 1538 [5,7,11,13,17].toFinset t6 (-1) ≡ (v662M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e662M
noncomputable def v663P : ℕ := eval% zzAvg 2715 1538 [3,5,7,11,13,17] 1 u6x0 v531P
lemma e663P : zzAvg 2715 1538 [3,5,7,11,13,17] 1 u6x0 v531P = v663P := by decide +kernel
lemma h663P : (v531P:ℤ) * packLarge (2^2715) 1538 [3,5,7,11,13,17].toFinset t6 1 ≡ (v663P:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e663P
noncomputable def v663M : ℕ := eval% zzAvg 2715 1538 [3,5,7,11,13,17] (-1) u6x0 v531M
lemma e663M : zzAvg 2715 1538 [3,5,7,11,13,17] (-1) u6x0 v531M = v663M := by decide +kernel
lemma h663M : (v531M:ℤ) * packLarge (2^2715) 1538 [3,5,7,11,13,17].toFinset t6 (-1) ≡ (v663M:ℤ) [ZMOD (2^2715)^(1538+1)] := qBand (by decide) (by decide) (by decide) hu6 e663M
end O1538
open O1538

lemma oj1538 {s : Finset ℕ} {z : ℤ}
    {s0 s1 s2 s3 s4 s5 s6 : List ℕ}
    {a0 a1 a2 a3 a4 a5 a6 : ℕ}
    (hs : s ⊆ prefix1538) (hz : z = 1 ∨ z = -1)
    (h0 : packLarge (2^2715) 1538 s0.toFinset t0 z ≡ (a0:ℤ) [ZMOD (2^2715)^(1538+1)])
    (h1 : (a0:ℤ) * packLarge (2^2715) 1538 s1.toFinset t1 z ≡ (a1:ℤ) [ZMOD (2^2715)^(1538+1)])
    (h2 : (a1:ℤ) * packLarge (2^2715) 1538 s2.toFinset t2 z ≡ (a2:ℤ) [ZMOD (2^2715)^(1538+1)])
    (h3 : (a2:ℤ) * packLarge (2^2715) 1538 s3.toFinset t3 z ≡ (a3:ℤ) [ZMOD (2^2715)^(1538+1)])
    (h4 : (a3:ℤ) * packLarge (2^2715) 1538 s4.toFinset t4 z ≡ (a4:ℤ) [ZMOD (2^2715)^(1538+1)])
    (h5 : (a4:ℤ) * packLarge (2^2715) 1538 s5.toFinset t5 z ≡ (a5:ℤ) [ZMOD (2^2715)^(1538+1)])
    (h6 : (a5:ℤ) * packLarge (2^2715) 1538 s6.toFinset t6 z ≡ (a6:ℤ) [ZMOD (2^2715)^(1538+1)])
    (e0 : s.filter (· < 3) = s0.toFinset)
    (e1 : s.filter (· < 5) = s1.toFinset)
    (e2 : s.filter (· < 7) = s2.toFinset)
    (e3 : s.filter (· < 11) = s3.toFinset)
    (e4 : s.filter (· < 13) = s4.toFinset)
    (e5 : s.filter (· < 17) = s5.toFinset)
    (e6 : s = s6.toFinset) :
    packLarge ((2:ℤ)^2715) 1538 s outer1538 z ≡
      (a6 : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact qChain (grouped1538 _ hs hz)
    (ogRest h0 e0) (qRest h1 e1) (qRest h2 e2) (qRest h3 e3) (qRest h4 e4) (qRest h5 e5) (qRest h6 e6)

noncomputable def ov1538_00P : ℕ := v600P
theorem oc1538_00P : packLarge ((2:ℤ)^2715) 1538 (∅ : Finset ℕ) outer1538 1 ≡ (ov1538_00P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h200P h300P h400P h500P h600P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_00M : ℕ := v600M
theorem oc1538_00M : packLarge ((2:ℤ)^2715) 1538 (∅ : Finset ℕ) outer1538 (-1) ≡ (ov1538_00M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h200M h300M h400M h500M h600M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_01P : ℕ := v601P
theorem oc1538_01P : packLarge ((2:ℤ)^2715) 1538 ({3} : Finset ℕ) outer1538 1 ≡ (ov1538_01P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h201P h301P h401P h501P h601P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_01M : ℕ := v601M
theorem oc1538_01M : packLarge ((2:ℤ)^2715) 1538 ({3} : Finset ℕ) outer1538 (-1) ≡ (ov1538_01M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h201M h301M h401M h501M h601M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_02P : ℕ := v602P
theorem oc1538_02P : packLarge ((2:ℤ)^2715) 1538 ({5} : Finset ℕ) outer1538 1 ≡ (ov1538_02P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h202P h302P h402P h502P h602P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_02M : ℕ := v602M
theorem oc1538_02M : packLarge ((2:ℤ)^2715) 1538 ({5} : Finset ℕ) outer1538 (-1) ≡ (ov1538_02M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h202M h302M h402M h502M h602M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_03P : ℕ := v603P
theorem oc1538_03P : packLarge ((2:ℤ)^2715) 1538 ({3,5} : Finset ℕ) outer1538 1 ≡ (ov1538_03P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h203P h303P h403P h503P h603P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_03M : ℕ := v603M
theorem oc1538_03M : packLarge ((2:ℤ)^2715) 1538 ({3,5} : Finset ℕ) outer1538 (-1) ≡ (ov1538_03M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h203M h303M h403M h503M h603M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_04P : ℕ := v604P
theorem oc1538_04P : packLarge ((2:ℤ)^2715) 1538 ({7} : Finset ℕ) outer1538 1 ≡ (ov1538_04P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h200P h304P h404P h504P h604P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_04M : ℕ := v604M
theorem oc1538_04M : packLarge ((2:ℤ)^2715) 1538 ({7} : Finset ℕ) outer1538 (-1) ≡ (ov1538_04M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h200M h304M h404M h504M h604M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_05P : ℕ := v605P
theorem oc1538_05P : packLarge ((2:ℤ)^2715) 1538 ({3,7} : Finset ℕ) outer1538 1 ≡ (ov1538_05P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h201P h305P h405P h505P h605P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_05M : ℕ := v605M
theorem oc1538_05M : packLarge ((2:ℤ)^2715) 1538 ({3,7} : Finset ℕ) outer1538 (-1) ≡ (ov1538_05M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h201M h305M h405M h505M h605M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_06P : ℕ := v606P
theorem oc1538_06P : packLarge ((2:ℤ)^2715) 1538 ({5,7} : Finset ℕ) outer1538 1 ≡ (ov1538_06P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h202P h306P h406P h506P h606P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_06M : ℕ := v606M
theorem oc1538_06M : packLarge ((2:ℤ)^2715) 1538 ({5,7} : Finset ℕ) outer1538 (-1) ≡ (ov1538_06M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h202M h306M h406M h506M h606M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_07P : ℕ := v607P
theorem oc1538_07P : packLarge ((2:ℤ)^2715) 1538 ({3,5,7} : Finset ℕ) outer1538 1 ≡ (ov1538_07P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h203P h307P h407P h507P h607P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_07M : ℕ := v607M
theorem oc1538_07M : packLarge ((2:ℤ)^2715) 1538 ({3,5,7} : Finset ℕ) outer1538 (-1) ≡ (ov1538_07M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h203M h307M h407M h507M h607M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_08P : ℕ := v608P
theorem oc1538_08P : packLarge ((2:ℤ)^2715) 1538 ({11} : Finset ℕ) outer1538 1 ≡ (ov1538_08P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h200P h300P h408P h508P h608P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_08M : ℕ := v608M
theorem oc1538_08M : packLarge ((2:ℤ)^2715) 1538 ({11} : Finset ℕ) outer1538 (-1) ≡ (ov1538_08M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h200M h300M h408M h508M h608M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_09P : ℕ := v609P
theorem oc1538_09P : packLarge ((2:ℤ)^2715) 1538 ({3,11} : Finset ℕ) outer1538 1 ≡ (ov1538_09P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h201P h301P h409P h509P h609P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_09M : ℕ := v609M
theorem oc1538_09M : packLarge ((2:ℤ)^2715) 1538 ({3,11} : Finset ℕ) outer1538 (-1) ≡ (ov1538_09M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h201M h301M h409M h509M h609M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_10P : ℕ := v610P
theorem oc1538_10P : packLarge ((2:ℤ)^2715) 1538 ({5,11} : Finset ℕ) outer1538 1 ≡ (ov1538_10P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h202P h302P h410P h510P h610P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_10M : ℕ := v610M
theorem oc1538_10M : packLarge ((2:ℤ)^2715) 1538 ({5,11} : Finset ℕ) outer1538 (-1) ≡ (ov1538_10M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h202M h302M h410M h510M h610M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_11P : ℕ := v611P
theorem oc1538_11P : packLarge ((2:ℤ)^2715) 1538 ({3,5,11} : Finset ℕ) outer1538 1 ≡ (ov1538_11P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h203P h303P h411P h511P h611P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_11M : ℕ := v611M
theorem oc1538_11M : packLarge ((2:ℤ)^2715) 1538 ({3,5,11} : Finset ℕ) outer1538 (-1) ≡ (ov1538_11M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h203M h303M h411M h511M h611M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_12P : ℕ := v612P
theorem oc1538_12P : packLarge ((2:ℤ)^2715) 1538 ({7,11} : Finset ℕ) outer1538 1 ≡ (ov1538_12P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h200P h304P h412P h512P h612P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_12M : ℕ := v612M
theorem oc1538_12M : packLarge ((2:ℤ)^2715) 1538 ({7,11} : Finset ℕ) outer1538 (-1) ≡ (ov1538_12M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h200M h304M h412M h512M h612M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_13P : ℕ := v613P
theorem oc1538_13P : packLarge ((2:ℤ)^2715) 1538 ({3,7,11} : Finset ℕ) outer1538 1 ≡ (ov1538_13P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h201P h305P h413P h513P h613P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_13M : ℕ := v613M
theorem oc1538_13M : packLarge ((2:ℤ)^2715) 1538 ({3,7,11} : Finset ℕ) outer1538 (-1) ≡ (ov1538_13M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h201M h305M h413M h513M h613M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_14P : ℕ := v614P
theorem oc1538_14P : packLarge ((2:ℤ)^2715) 1538 ({5,7,11} : Finset ℕ) outer1538 1 ≡ (ov1538_14P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h202P h306P h414P h514P h614P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_14M : ℕ := v614M
theorem oc1538_14M : packLarge ((2:ℤ)^2715) 1538 ({5,7,11} : Finset ℕ) outer1538 (-1) ≡ (ov1538_14M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h202M h306M h414M h514M h614M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_15P : ℕ := v615P
theorem oc1538_15P : packLarge ((2:ℤ)^2715) 1538 ({3,5,7,11} : Finset ℕ) outer1538 1 ≡ (ov1538_15P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h203P h307P h415P h515P h615P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_15M : ℕ := v615M
theorem oc1538_15M : packLarge ((2:ℤ)^2715) 1538 ({3,5,7,11} : Finset ℕ) outer1538 (-1) ≡ (ov1538_15M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h203M h307M h415M h515M h615M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_16P : ℕ := v616P
theorem oc1538_16P : packLarge ((2:ℤ)^2715) 1538 ({13} : Finset ℕ) outer1538 1 ≡ (ov1538_16P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h200P h300P h400P h516P h616P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_16M : ℕ := v616M
theorem oc1538_16M : packLarge ((2:ℤ)^2715) 1538 ({13} : Finset ℕ) outer1538 (-1) ≡ (ov1538_16M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h200M h300M h400M h516M h616M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_17P : ℕ := v617P
theorem oc1538_17P : packLarge ((2:ℤ)^2715) 1538 ({3,13} : Finset ℕ) outer1538 1 ≡ (ov1538_17P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h201P h301P h401P h517P h617P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_17M : ℕ := v617M
theorem oc1538_17M : packLarge ((2:ℤ)^2715) 1538 ({3,13} : Finset ℕ) outer1538 (-1) ≡ (ov1538_17M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h201M h301M h401M h517M h617M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_18P : ℕ := v618P
theorem oc1538_18P : packLarge ((2:ℤ)^2715) 1538 ({5,13} : Finset ℕ) outer1538 1 ≡ (ov1538_18P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h202P h302P h402P h518P h618P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_18M : ℕ := v618M
theorem oc1538_18M : packLarge ((2:ℤ)^2715) 1538 ({5,13} : Finset ℕ) outer1538 (-1) ≡ (ov1538_18M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h202M h302M h402M h518M h618M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_19P : ℕ := v619P
theorem oc1538_19P : packLarge ((2:ℤ)^2715) 1538 ({3,5,13} : Finset ℕ) outer1538 1 ≡ (ov1538_19P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h203P h303P h403P h519P h619P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_19M : ℕ := v619M
theorem oc1538_19M : packLarge ((2:ℤ)^2715) 1538 ({3,5,13} : Finset ℕ) outer1538 (-1) ≡ (ov1538_19M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h203M h303M h403M h519M h619M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_20P : ℕ := v620P
theorem oc1538_20P : packLarge ((2:ℤ)^2715) 1538 ({7,13} : Finset ℕ) outer1538 1 ≡ (ov1538_20P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h200P h304P h404P h520P h620P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_20M : ℕ := v620M
theorem oc1538_20M : packLarge ((2:ℤ)^2715) 1538 ({7,13} : Finset ℕ) outer1538 (-1) ≡ (ov1538_20M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h200M h304M h404M h520M h620M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_21P : ℕ := v621P
theorem oc1538_21P : packLarge ((2:ℤ)^2715) 1538 ({3,7,13} : Finset ℕ) outer1538 1 ≡ (ov1538_21P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h201P h305P h405P h521P h621P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_21M : ℕ := v621M
theorem oc1538_21M : packLarge ((2:ℤ)^2715) 1538 ({3,7,13} : Finset ℕ) outer1538 (-1) ≡ (ov1538_21M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h201M h305M h405M h521M h621M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_22P : ℕ := v622P
theorem oc1538_22P : packLarge ((2:ℤ)^2715) 1538 ({5,7,13} : Finset ℕ) outer1538 1 ≡ (ov1538_22P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h202P h306P h406P h522P h622P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_22M : ℕ := v622M
theorem oc1538_22M : packLarge ((2:ℤ)^2715) 1538 ({5,7,13} : Finset ℕ) outer1538 (-1) ≡ (ov1538_22M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h202M h306M h406M h522M h622M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_23P : ℕ := v623P
theorem oc1538_23P : packLarge ((2:ℤ)^2715) 1538 ({3,5,7,13} : Finset ℕ) outer1538 1 ≡ (ov1538_23P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h203P h307P h407P h523P h623P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_23M : ℕ := v623M
theorem oc1538_23M : packLarge ((2:ℤ)^2715) 1538 ({3,5,7,13} : Finset ℕ) outer1538 (-1) ≡ (ov1538_23M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h203M h307M h407M h523M h623M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_24P : ℕ := v624P
theorem oc1538_24P : packLarge ((2:ℤ)^2715) 1538 ({11,13} : Finset ℕ) outer1538 1 ≡ (ov1538_24P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h200P h300P h408P h524P h624P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_24M : ℕ := v624M
theorem oc1538_24M : packLarge ((2:ℤ)^2715) 1538 ({11,13} : Finset ℕ) outer1538 (-1) ≡ (ov1538_24M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h200M h300M h408M h524M h624M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_25P : ℕ := v625P
theorem oc1538_25P : packLarge ((2:ℤ)^2715) 1538 ({3,11,13} : Finset ℕ) outer1538 1 ≡ (ov1538_25P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h201P h301P h409P h525P h625P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_25M : ℕ := v625M
theorem oc1538_25M : packLarge ((2:ℤ)^2715) 1538 ({3,11,13} : Finset ℕ) outer1538 (-1) ≡ (ov1538_25M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h201M h301M h409M h525M h625M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_26P : ℕ := v626P
theorem oc1538_26P : packLarge ((2:ℤ)^2715) 1538 ({5,11,13} : Finset ℕ) outer1538 1 ≡ (ov1538_26P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h202P h302P h410P h526P h626P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_26M : ℕ := v626M
theorem oc1538_26M : packLarge ((2:ℤ)^2715) 1538 ({5,11,13} : Finset ℕ) outer1538 (-1) ≡ (ov1538_26M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h202M h302M h410M h526M h626M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_27P : ℕ := v627P
theorem oc1538_27P : packLarge ((2:ℤ)^2715) 1538 ({3,5,11,13} : Finset ℕ) outer1538 1 ≡ (ov1538_27P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h203P h303P h411P h527P h627P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_27M : ℕ := v627M
theorem oc1538_27M : packLarge ((2:ℤ)^2715) 1538 ({3,5,11,13} : Finset ℕ) outer1538 (-1) ≡ (ov1538_27M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h203M h303M h411M h527M h627M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_28P : ℕ := v628P
theorem oc1538_28P : packLarge ((2:ℤ)^2715) 1538 ({7,11,13} : Finset ℕ) outer1538 1 ≡ (ov1538_28P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h200P h304P h412P h528P h628P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_28M : ℕ := v628M
theorem oc1538_28M : packLarge ((2:ℤ)^2715) 1538 ({7,11,13} : Finset ℕ) outer1538 (-1) ≡ (ov1538_28M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h200M h304M h412M h528M h628M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_29P : ℕ := v629P
theorem oc1538_29P : packLarge ((2:ℤ)^2715) 1538 ({3,7,11,13} : Finset ℕ) outer1538 1 ≡ (ov1538_29P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h201P h305P h413P h529P h629P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_29M : ℕ := v629M
theorem oc1538_29M : packLarge ((2:ℤ)^2715) 1538 ({3,7,11,13} : Finset ℕ) outer1538 (-1) ≡ (ov1538_29M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h201M h305M h413M h529M h629M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_30P : ℕ := v630P
theorem oc1538_30P : packLarge ((2:ℤ)^2715) 1538 ({5,7,11,13} : Finset ℕ) outer1538 1 ≡ (ov1538_30P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h202P h306P h414P h530P h630P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_30M : ℕ := v630M
theorem oc1538_30M : packLarge ((2:ℤ)^2715) 1538 ({5,7,11,13} : Finset ℕ) outer1538 (-1) ≡ (ov1538_30M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h202M h306M h414M h530M h630M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_31P : ℕ := v631P
theorem oc1538_31P : packLarge ((2:ℤ)^2715) 1538 ({3,5,7,11,13} : Finset ℕ) outer1538 1 ≡ (ov1538_31P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h203P h307P h415P h531P h631P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_31M : ℕ := v631M
theorem oc1538_31M : packLarge ((2:ℤ)^2715) 1538 ({3,5,7,11,13} : Finset ℕ) outer1538 (-1) ≡ (ov1538_31M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h203M h307M h415M h531M h631M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_32P : ℕ := v632P
theorem oc1538_32P : packLarge ((2:ℤ)^2715) 1538 ({17} : Finset ℕ) outer1538 1 ≡ (ov1538_32P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h200P h300P h400P h500P h632P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_32M : ℕ := v632M
theorem oc1538_32M : packLarge ((2:ℤ)^2715) 1538 ({17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_32M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h200M h300M h400M h500M h632M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_33P : ℕ := v633P
theorem oc1538_33P : packLarge ((2:ℤ)^2715) 1538 ({3,17} : Finset ℕ) outer1538 1 ≡ (ov1538_33P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h201P h301P h401P h501P h633P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_33M : ℕ := v633M
theorem oc1538_33M : packLarge ((2:ℤ)^2715) 1538 ({3,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_33M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h201M h301M h401M h501M h633M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_34P : ℕ := v634P
theorem oc1538_34P : packLarge ((2:ℤ)^2715) 1538 ({5,17} : Finset ℕ) outer1538 1 ≡ (ov1538_34P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h202P h302P h402P h502P h634P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_34M : ℕ := v634M
theorem oc1538_34M : packLarge ((2:ℤ)^2715) 1538 ({5,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_34M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h202M h302M h402M h502M h634M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_35P : ℕ := v635P
theorem oc1538_35P : packLarge ((2:ℤ)^2715) 1538 ({3,5,17} : Finset ℕ) outer1538 1 ≡ (ov1538_35P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h203P h303P h403P h503P h635P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_35M : ℕ := v635M
theorem oc1538_35M : packLarge ((2:ℤ)^2715) 1538 ({3,5,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_35M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h203M h303M h403M h503M h635M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_36P : ℕ := v636P
theorem oc1538_36P : packLarge ((2:ℤ)^2715) 1538 ({7,17} : Finset ℕ) outer1538 1 ≡ (ov1538_36P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h200P h304P h404P h504P h636P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_36M : ℕ := v636M
theorem oc1538_36M : packLarge ((2:ℤ)^2715) 1538 ({7,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_36M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h200M h304M h404M h504M h636M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_37P : ℕ := v637P
theorem oc1538_37P : packLarge ((2:ℤ)^2715) 1538 ({3,7,17} : Finset ℕ) outer1538 1 ≡ (ov1538_37P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h201P h305P h405P h505P h637P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_37M : ℕ := v637M
theorem oc1538_37M : packLarge ((2:ℤ)^2715) 1538 ({3,7,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_37M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h201M h305M h405M h505M h637M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_38P : ℕ := v638P
theorem oc1538_38P : packLarge ((2:ℤ)^2715) 1538 ({5,7,17} : Finset ℕ) outer1538 1 ≡ (ov1538_38P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h202P h306P h406P h506P h638P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_38M : ℕ := v638M
theorem oc1538_38M : packLarge ((2:ℤ)^2715) 1538 ({5,7,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_38M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h202M h306M h406M h506M h638M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_39P : ℕ := v639P
theorem oc1538_39P : packLarge ((2:ℤ)^2715) 1538 ({3,5,7,17} : Finset ℕ) outer1538 1 ≡ (ov1538_39P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h203P h307P h407P h507P h639P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_39M : ℕ := v639M
theorem oc1538_39M : packLarge ((2:ℤ)^2715) 1538 ({3,5,7,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_39M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h203M h307M h407M h507M h639M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_40P : ℕ := v640P
theorem oc1538_40P : packLarge ((2:ℤ)^2715) 1538 ({11,17} : Finset ℕ) outer1538 1 ≡ (ov1538_40P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h200P h300P h408P h508P h640P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_40M : ℕ := v640M
theorem oc1538_40M : packLarge ((2:ℤ)^2715) 1538 ({11,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_40M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h200M h300M h408M h508M h640M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_41P : ℕ := v641P
theorem oc1538_41P : packLarge ((2:ℤ)^2715) 1538 ({3,11,17} : Finset ℕ) outer1538 1 ≡ (ov1538_41P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h201P h301P h409P h509P h641P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_41M : ℕ := v641M
theorem oc1538_41M : packLarge ((2:ℤ)^2715) 1538 ({3,11,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_41M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h201M h301M h409M h509M h641M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_42P : ℕ := v642P
theorem oc1538_42P : packLarge ((2:ℤ)^2715) 1538 ({5,11,17} : Finset ℕ) outer1538 1 ≡ (ov1538_42P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h202P h302P h410P h510P h642P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_42M : ℕ := v642M
theorem oc1538_42M : packLarge ((2:ℤ)^2715) 1538 ({5,11,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_42M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h202M h302M h410M h510M h642M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_43P : ℕ := v643P
theorem oc1538_43P : packLarge ((2:ℤ)^2715) 1538 ({3,5,11,17} : Finset ℕ) outer1538 1 ≡ (ov1538_43P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h203P h303P h411P h511P h643P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_43M : ℕ := v643M
theorem oc1538_43M : packLarge ((2:ℤ)^2715) 1538 ({3,5,11,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_43M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h203M h303M h411M h511M h643M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_44P : ℕ := v644P
theorem oc1538_44P : packLarge ((2:ℤ)^2715) 1538 ({7,11,17} : Finset ℕ) outer1538 1 ≡ (ov1538_44P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h200P h304P h412P h512P h644P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_44M : ℕ := v644M
theorem oc1538_44M : packLarge ((2:ℤ)^2715) 1538 ({7,11,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_44M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h200M h304M h412M h512M h644M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_45P : ℕ := v645P
theorem oc1538_45P : packLarge ((2:ℤ)^2715) 1538 ({3,7,11,17} : Finset ℕ) outer1538 1 ≡ (ov1538_45P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h201P h305P h413P h513P h645P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_45M : ℕ := v645M
theorem oc1538_45M : packLarge ((2:ℤ)^2715) 1538 ({3,7,11,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_45M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h201M h305M h413M h513M h645M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_46P : ℕ := v646P
theorem oc1538_46P : packLarge ((2:ℤ)^2715) 1538 ({5,7,11,17} : Finset ℕ) outer1538 1 ≡ (ov1538_46P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h202P h306P h414P h514P h646P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_46M : ℕ := v646M
theorem oc1538_46M : packLarge ((2:ℤ)^2715) 1538 ({5,7,11,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_46M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h202M h306M h414M h514M h646M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_47P : ℕ := v647P
theorem oc1538_47P : packLarge ((2:ℤ)^2715) 1538 ({3,5,7,11,17} : Finset ℕ) outer1538 1 ≡ (ov1538_47P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h203P h307P h415P h515P h647P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_47M : ℕ := v647M
theorem oc1538_47M : packLarge ((2:ℤ)^2715) 1538 ({3,5,7,11,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_47M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h203M h307M h415M h515M h647M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_48P : ℕ := v648P
theorem oc1538_48P : packLarge ((2:ℤ)^2715) 1538 ({13,17} : Finset ℕ) outer1538 1 ≡ (ov1538_48P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h200P h300P h400P h516P h648P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_48M : ℕ := v648M
theorem oc1538_48M : packLarge ((2:ℤ)^2715) 1538 ({13,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_48M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h200M h300M h400M h516M h648M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_49P : ℕ := v649P
theorem oc1538_49P : packLarge ((2:ℤ)^2715) 1538 ({3,13,17} : Finset ℕ) outer1538 1 ≡ (ov1538_49P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h201P h301P h401P h517P h649P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_49M : ℕ := v649M
theorem oc1538_49M : packLarge ((2:ℤ)^2715) 1538 ({3,13,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_49M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h201M h301M h401M h517M h649M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_50P : ℕ := v650P
theorem oc1538_50P : packLarge ((2:ℤ)^2715) 1538 ({5,13,17} : Finset ℕ) outer1538 1 ≡ (ov1538_50P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h202P h302P h402P h518P h650P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_50M : ℕ := v650M
theorem oc1538_50M : packLarge ((2:ℤ)^2715) 1538 ({5,13,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_50M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h202M h302M h402M h518M h650M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_51P : ℕ := v651P
theorem oc1538_51P : packLarge ((2:ℤ)^2715) 1538 ({3,5,13,17} : Finset ℕ) outer1538 1 ≡ (ov1538_51P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h203P h303P h403P h519P h651P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_51M : ℕ := v651M
theorem oc1538_51M : packLarge ((2:ℤ)^2715) 1538 ({3,5,13,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_51M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h203M h303M h403M h519M h651M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_52P : ℕ := v652P
theorem oc1538_52P : packLarge ((2:ℤ)^2715) 1538 ({7,13,17} : Finset ℕ) outer1538 1 ≡ (ov1538_52P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h200P h304P h404P h520P h652P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_52M : ℕ := v652M
theorem oc1538_52M : packLarge ((2:ℤ)^2715) 1538 ({7,13,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_52M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h200M h304M h404M h520M h652M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_53P : ℕ := v653P
theorem oc1538_53P : packLarge ((2:ℤ)^2715) 1538 ({3,7,13,17} : Finset ℕ) outer1538 1 ≡ (ov1538_53P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h201P h305P h405P h521P h653P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_53M : ℕ := v653M
theorem oc1538_53M : packLarge ((2:ℤ)^2715) 1538 ({3,7,13,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_53M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h201M h305M h405M h521M h653M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_54P : ℕ := v654P
theorem oc1538_54P : packLarge ((2:ℤ)^2715) 1538 ({5,7,13,17} : Finset ℕ) outer1538 1 ≡ (ov1538_54P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h202P h306P h406P h522P h654P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_54M : ℕ := v654M
theorem oc1538_54M : packLarge ((2:ℤ)^2715) 1538 ({5,7,13,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_54M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h202M h306M h406M h522M h654M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_55P : ℕ := v655P
theorem oc1538_55P : packLarge ((2:ℤ)^2715) 1538 ({3,5,7,13,17} : Finset ℕ) outer1538 1 ≡ (ov1538_55P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h203P h307P h407P h523P h655P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_55M : ℕ := v655M
theorem oc1538_55M : packLarge ((2:ℤ)^2715) 1538 ({3,5,7,13,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_55M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h203M h307M h407M h523M h655M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_56P : ℕ := v656P
theorem oc1538_56P : packLarge ((2:ℤ)^2715) 1538 ({11,13,17} : Finset ℕ) outer1538 1 ≡ (ov1538_56P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h200P h300P h408P h524P h656P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_56M : ℕ := v656M
theorem oc1538_56M : packLarge ((2:ℤ)^2715) 1538 ({11,13,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_56M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h200M h300M h408M h524M h656M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_57P : ℕ := v657P
theorem oc1538_57P : packLarge ((2:ℤ)^2715) 1538 ({3,11,13,17} : Finset ℕ) outer1538 1 ≡ (ov1538_57P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h201P h301P h409P h525P h657P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_57M : ℕ := v657M
theorem oc1538_57M : packLarge ((2:ℤ)^2715) 1538 ({3,11,13,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_57M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h201M h301M h409M h525M h657M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_58P : ℕ := v658P
theorem oc1538_58P : packLarge ((2:ℤ)^2715) 1538 ({5,11,13,17} : Finset ℕ) outer1538 1 ≡ (ov1538_58P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h202P h302P h410P h526P h658P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_58M : ℕ := v658M
theorem oc1538_58M : packLarge ((2:ℤ)^2715) 1538 ({5,11,13,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_58M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h202M h302M h410M h526M h658M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_59P : ℕ := v659P
theorem oc1538_59P : packLarge ((2:ℤ)^2715) 1538 ({3,5,11,13,17} : Finset ℕ) outer1538 1 ≡ (ov1538_59P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h203P h303P h411P h527P h659P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_59M : ℕ := v659M
theorem oc1538_59M : packLarge ((2:ℤ)^2715) 1538 ({3,5,11,13,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_59M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h203M h303M h411M h527M h659M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_60P : ℕ := v660P
theorem oc1538_60P : packLarge ((2:ℤ)^2715) 1538 ({7,11,13,17} : Finset ℕ) outer1538 1 ≡ (ov1538_60P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h200P h304P h412P h528P h660P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_60M : ℕ := v660M
theorem oc1538_60M : packLarge ((2:ℤ)^2715) 1538 ({7,11,13,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_60M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h200M h304M h412M h528M h660M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_61P : ℕ := v661P
theorem oc1538_61P : packLarge ((2:ℤ)^2715) 1538 ({3,7,11,13,17} : Finset ℕ) outer1538 1 ≡ (ov1538_61P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h201P h305P h413P h529P h661P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_61M : ℕ := v661M
theorem oc1538_61M : packLarge ((2:ℤ)^2715) 1538 ({3,7,11,13,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_61M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h201M h305M h413M h529M h661M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_62P : ℕ := v662P
theorem oc1538_62P : packLarge ((2:ℤ)^2715) 1538 ({5,7,11,13,17} : Finset ℕ) outer1538 1 ≡ (ov1538_62P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h100P h202P h306P h414P h530P h662P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_62M : ℕ := v662M
theorem oc1538_62M : packLarge ((2:ℤ)^2715) 1538 ({5,7,11,13,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_62M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h100M h202M h306M h414M h530M h662M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_63P : ℕ := v663P
theorem oc1538_63P : packLarge ((2:ℤ)^2715) 1538 ({3,5,7,11,13,17} : Finset ℕ) outer1538 1 ≡ (ov1538_63P : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000P h101P h203P h307P h415P h531P h663P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov1538_63M : ℕ := v663M
theorem oc1538_63M : packLarge ((2:ℤ)^2715) 1538 ({3,5,7,11,13,17} : Finset ℕ) outer1538 (-1) ≡ (ov1538_63M : ℤ) [ZMOD ((2:ℤ)^2715)^(1538+1)] := by
  exact oj1538 (by decide) (by decide) h000M h101M h203M h307M h415M h531M h663M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
end Moeller

namespace Moeller

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_00P := eval% Job.parOct (makeJob1538 [] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_00P : rawBlock ∅ (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_00P := by
  refine (blockJob1538 [] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_00P).trans ?_
  refine Job.cert8 (makeJob1538 [] 1) data1538_00P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_00M := eval% Job.parOct (makeJob1538 [] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_00M : rawBlock ∅ (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_00M := by
  refine (blockJob1538 [] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_00M).trans ?_
  refine Job.cert8 (makeJob1538 [] (-1)) data1538_00M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_01P := eval% Job.parOct (makeJob1538 [3] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_01P : rawBlock {3} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_01P := by
  refine (blockJob1538 [3] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_01P).trans ?_
  refine Job.cert8 (makeJob1538 [3] 1) data1538_01P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_01M := eval% Job.parOct (makeJob1538 [3] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_01M : rawBlock {3} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_01M := by
  refine (blockJob1538 [3] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_01M).trans ?_
  refine Job.cert8 (makeJob1538 [3] (-1)) data1538_01M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_02P := eval% Job.parOct (makeJob1538 [5] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_02P : rawBlock {5} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_02P := by
  refine (blockJob1538 [5] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_02P).trans ?_
  refine Job.cert8 (makeJob1538 [5] 1) data1538_02P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_02M := eval% Job.parOct (makeJob1538 [5] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_02M : rawBlock {5} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_02M := by
  refine (blockJob1538 [5] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_02M).trans ?_
  refine Job.cert8 (makeJob1538 [5] (-1)) data1538_02M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_03P := eval% Job.parOct (makeJob1538 [3,5] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_03P : rawBlock {3,5} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_03P := by
  refine (blockJob1538 [3,5] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_03P).trans ?_
  refine Job.cert8 (makeJob1538 [3,5] 1) data1538_03P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_03M := eval% Job.parOct (makeJob1538 [3,5] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_03M : rawBlock {3,5} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_03M := by
  refine (blockJob1538 [3,5] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_03M).trans ?_
  refine Job.cert8 (makeJob1538 [3,5] (-1)) data1538_03M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_04P := eval% Job.parOct (makeJob1538 [7] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_04P : rawBlock {7} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_04P := by
  refine (blockJob1538 [7] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_04P).trans ?_
  refine Job.cert8 (makeJob1538 [7] 1) data1538_04P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_04M := eval% Job.parOct (makeJob1538 [7] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_04M : rawBlock {7} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_04M := by
  refine (blockJob1538 [7] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_04M).trans ?_
  refine Job.cert8 (makeJob1538 [7] (-1)) data1538_04M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_05P := eval% Job.parOct (makeJob1538 [3,7] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_05P : rawBlock {3,7} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_05P := by
  refine (blockJob1538 [3,7] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_05P).trans ?_
  refine Job.cert8 (makeJob1538 [3,7] 1) data1538_05P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_05M := eval% Job.parOct (makeJob1538 [3,7] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_05M : rawBlock {3,7} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_05M := by
  refine (blockJob1538 [3,7] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_05M).trans ?_
  refine Job.cert8 (makeJob1538 [3,7] (-1)) data1538_05M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_06P := eval% Job.parOct (makeJob1538 [5,7] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_06P : rawBlock {5,7} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_06P := by
  refine (blockJob1538 [5,7] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_06P).trans ?_
  refine Job.cert8 (makeJob1538 [5,7] 1) data1538_06P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_06M := eval% Job.parOct (makeJob1538 [5,7] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_06M : rawBlock {5,7} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_06M := by
  refine (blockJob1538 [5,7] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_06M).trans ?_
  refine Job.cert8 (makeJob1538 [5,7] (-1)) data1538_06M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_07P := eval% Job.parOct (makeJob1538 [3,5,7] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_07P : rawBlock {3,5,7} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_07P := by
  refine (blockJob1538 [3,5,7] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_07P).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,7] 1) data1538_07P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_07M := eval% Job.parOct (makeJob1538 [3,5,7] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_07M : rawBlock {3,5,7} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_07M := by
  refine (blockJob1538 [3,5,7] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_07M).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,7] (-1)) data1538_07M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_08P := eval% Job.parOct (makeJob1538 [11] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_08P : rawBlock {11} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_08P := by
  refine (blockJob1538 [11] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_08P).trans ?_
  refine Job.cert8 (makeJob1538 [11] 1) data1538_08P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_08M := eval% Job.parOct (makeJob1538 [11] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_08M : rawBlock {11} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_08M := by
  refine (blockJob1538 [11] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_08M).trans ?_
  refine Job.cert8 (makeJob1538 [11] (-1)) data1538_08M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_09P := eval% Job.parOct (makeJob1538 [3,11] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_09P : rawBlock {3,11} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_09P := by
  refine (blockJob1538 [3,11] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_09P).trans ?_
  refine Job.cert8 (makeJob1538 [3,11] 1) data1538_09P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_09M := eval% Job.parOct (makeJob1538 [3,11] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_09M : rawBlock {3,11} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_09M := by
  refine (blockJob1538 [3,11] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_09M).trans ?_
  refine Job.cert8 (makeJob1538 [3,11] (-1)) data1538_09M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_10P := eval% Job.parOct (makeJob1538 [5,11] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_10P : rawBlock {5,11} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_10P := by
  refine (blockJob1538 [5,11] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_10P).trans ?_
  refine Job.cert8 (makeJob1538 [5,11] 1) data1538_10P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_10M := eval% Job.parOct (makeJob1538 [5,11] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_10M : rawBlock {5,11} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_10M := by
  refine (blockJob1538 [5,11] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_10M).trans ?_
  refine Job.cert8 (makeJob1538 [5,11] (-1)) data1538_10M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_11P := eval% Job.parOct (makeJob1538 [3,5,11] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_11P : rawBlock {3,5,11} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_11P := by
  refine (blockJob1538 [3,5,11] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_11P).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,11] 1) data1538_11P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_11M := eval% Job.parOct (makeJob1538 [3,5,11] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_11M : rawBlock {3,5,11} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_11M := by
  refine (blockJob1538 [3,5,11] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_11M).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,11] (-1)) data1538_11M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_12P := eval% Job.parOct (makeJob1538 [7,11] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_12P : rawBlock {7,11} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_12P := by
  refine (blockJob1538 [7,11] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_12P).trans ?_
  refine Job.cert8 (makeJob1538 [7,11] 1) data1538_12P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_12M := eval% Job.parOct (makeJob1538 [7,11] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_12M : rawBlock {7,11} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_12M := by
  refine (blockJob1538 [7,11] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_12M).trans ?_
  refine Job.cert8 (makeJob1538 [7,11] (-1)) data1538_12M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_13P := eval% Job.parOct (makeJob1538 [3,7,11] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_13P : rawBlock {3,7,11} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_13P := by
  refine (blockJob1538 [3,7,11] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_13P).trans ?_
  refine Job.cert8 (makeJob1538 [3,7,11] 1) data1538_13P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_13M := eval% Job.parOct (makeJob1538 [3,7,11] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_13M : rawBlock {3,7,11} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_13M := by
  refine (blockJob1538 [3,7,11] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_13M).trans ?_
  refine Job.cert8 (makeJob1538 [3,7,11] (-1)) data1538_13M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_14P := eval% Job.parOct (makeJob1538 [5,7,11] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_14P : rawBlock {5,7,11} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_14P := by
  refine (blockJob1538 [5,7,11] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_14P).trans ?_
  refine Job.cert8 (makeJob1538 [5,7,11] 1) data1538_14P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_14M := eval% Job.parOct (makeJob1538 [5,7,11] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_14M : rawBlock {5,7,11} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_14M := by
  refine (blockJob1538 [5,7,11] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_14M).trans ?_
  refine Job.cert8 (makeJob1538 [5,7,11] (-1)) data1538_14M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_15P := eval% Job.parOct (makeJob1538 [3,5,7,11] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_15P : rawBlock {3,5,7,11} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_15P := by
  refine (blockJob1538 [3,5,7,11] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_15P).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,7,11] 1) data1538_15P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_15M := eval% Job.parOct (makeJob1538 [3,5,7,11] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_15M : rawBlock {3,5,7,11} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_15M := by
  refine (blockJob1538 [3,5,7,11] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_15M).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,7,11] (-1)) data1538_15M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_16P := eval% Job.parOct (makeJob1538 [13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_16P : rawBlock {13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_16P := by
  refine (blockJob1538 [13] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_16P).trans ?_
  refine Job.cert8 (makeJob1538 [13] 1) data1538_16P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_16M := eval% Job.parOct (makeJob1538 [13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_16M : rawBlock {13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_16M := by
  refine (blockJob1538 [13] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_16M).trans ?_
  refine Job.cert8 (makeJob1538 [13] (-1)) data1538_16M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_17P := eval% Job.parOct (makeJob1538 [3,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_17P : rawBlock {3,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_17P := by
  refine (blockJob1538 [3,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_17P).trans ?_
  refine Job.cert8 (makeJob1538 [3,13] 1) data1538_17P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_17M := eval% Job.parOct (makeJob1538 [3,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_17M : rawBlock {3,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_17M := by
  refine (blockJob1538 [3,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_17M).trans ?_
  refine Job.cert8 (makeJob1538 [3,13] (-1)) data1538_17M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_18P := eval% Job.parOct (makeJob1538 [5,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_18P : rawBlock {5,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_18P := by
  refine (blockJob1538 [5,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_18P).trans ?_
  refine Job.cert8 (makeJob1538 [5,13] 1) data1538_18P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_18M := eval% Job.parOct (makeJob1538 [5,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_18M : rawBlock {5,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_18M := by
  refine (blockJob1538 [5,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_18M).trans ?_
  refine Job.cert8 (makeJob1538 [5,13] (-1)) data1538_18M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_19P := eval% Job.parOct (makeJob1538 [3,5,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_19P : rawBlock {3,5,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_19P := by
  refine (blockJob1538 [3,5,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_19P).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,13] 1) data1538_19P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_19M := eval% Job.parOct (makeJob1538 [3,5,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_19M : rawBlock {3,5,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_19M := by
  refine (blockJob1538 [3,5,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_19M).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,13] (-1)) data1538_19M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_20P := eval% Job.parOct (makeJob1538 [7,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_20P : rawBlock {7,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_20P := by
  refine (blockJob1538 [7,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_20P).trans ?_
  refine Job.cert8 (makeJob1538 [7,13] 1) data1538_20P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_20M := eval% Job.parOct (makeJob1538 [7,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_20M : rawBlock {7,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_20M := by
  refine (blockJob1538 [7,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_20M).trans ?_
  refine Job.cert8 (makeJob1538 [7,13] (-1)) data1538_20M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_21P := eval% Job.parOct (makeJob1538 [3,7,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_21P : rawBlock {3,7,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_21P := by
  refine (blockJob1538 [3,7,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_21P).trans ?_
  refine Job.cert8 (makeJob1538 [3,7,13] 1) data1538_21P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_21M := eval% Job.parOct (makeJob1538 [3,7,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_21M : rawBlock {3,7,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_21M := by
  refine (blockJob1538 [3,7,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_21M).trans ?_
  refine Job.cert8 (makeJob1538 [3,7,13] (-1)) data1538_21M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_22P := eval% Job.parOct (makeJob1538 [5,7,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_22P : rawBlock {5,7,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_22P := by
  refine (blockJob1538 [5,7,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_22P).trans ?_
  refine Job.cert8 (makeJob1538 [5,7,13] 1) data1538_22P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_22M := eval% Job.parOct (makeJob1538 [5,7,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_22M : rawBlock {5,7,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_22M := by
  refine (blockJob1538 [5,7,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_22M).trans ?_
  refine Job.cert8 (makeJob1538 [5,7,13] (-1)) data1538_22M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_23P := eval% Job.parOct (makeJob1538 [3,5,7,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_23P : rawBlock {3,5,7,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_23P := by
  refine (blockJob1538 [3,5,7,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_23P).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,7,13] 1) data1538_23P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_23M := eval% Job.parOct (makeJob1538 [3,5,7,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_23M : rawBlock {3,5,7,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_23M := by
  refine (blockJob1538 [3,5,7,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_23M).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,7,13] (-1)) data1538_23M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_24P := eval% Job.parOct (makeJob1538 [11,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_24P : rawBlock {11,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_24P := by
  refine (blockJob1538 [11,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_24P).trans ?_
  refine Job.cert8 (makeJob1538 [11,13] 1) data1538_24P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_24M := eval% Job.parOct (makeJob1538 [11,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_24M : rawBlock {11,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_24M := by
  refine (blockJob1538 [11,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_24M).trans ?_
  refine Job.cert8 (makeJob1538 [11,13] (-1)) data1538_24M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_25P := eval% Job.parOct (makeJob1538 [3,11,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_25P : rawBlock {3,11,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_25P := by
  refine (blockJob1538 [3,11,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_25P).trans ?_
  refine Job.cert8 (makeJob1538 [3,11,13] 1) data1538_25P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_25M := eval% Job.parOct (makeJob1538 [3,11,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_25M : rawBlock {3,11,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_25M := by
  refine (blockJob1538 [3,11,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_25M).trans ?_
  refine Job.cert8 (makeJob1538 [3,11,13] (-1)) data1538_25M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_26P := eval% Job.parOct (makeJob1538 [5,11,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_26P : rawBlock {5,11,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_26P := by
  refine (blockJob1538 [5,11,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_26P).trans ?_
  refine Job.cert8 (makeJob1538 [5,11,13] 1) data1538_26P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_26M := eval% Job.parOct (makeJob1538 [5,11,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_26M : rawBlock {5,11,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_26M := by
  refine (blockJob1538 [5,11,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_26M).trans ?_
  refine Job.cert8 (makeJob1538 [5,11,13] (-1)) data1538_26M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_27P := eval% Job.parOct (makeJob1538 [3,5,11,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_27P : rawBlock {3,5,11,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_27P := by
  refine (blockJob1538 [3,5,11,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_27P).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,11,13] 1) data1538_27P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_27M := eval% Job.parOct (makeJob1538 [3,5,11,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_27M : rawBlock {3,5,11,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_27M := by
  refine (blockJob1538 [3,5,11,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_27M).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,11,13] (-1)) data1538_27M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_28P := eval% Job.parOct (makeJob1538 [7,11,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_28P : rawBlock {7,11,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_28P := by
  refine (blockJob1538 [7,11,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_28P).trans ?_
  refine Job.cert8 (makeJob1538 [7,11,13] 1) data1538_28P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_28M := eval% Job.parOct (makeJob1538 [7,11,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_28M : rawBlock {7,11,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_28M := by
  refine (blockJob1538 [7,11,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_28M).trans ?_
  refine Job.cert8 (makeJob1538 [7,11,13] (-1)) data1538_28M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_29P := eval% Job.parOct (makeJob1538 [3,7,11,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_29P : rawBlock {3,7,11,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_29P := by
  refine (blockJob1538 [3,7,11,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_29P).trans ?_
  refine Job.cert8 (makeJob1538 [3,7,11,13] 1) data1538_29P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_29M := eval% Job.parOct (makeJob1538 [3,7,11,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_29M : rawBlock {3,7,11,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_29M := by
  refine (blockJob1538 [3,7,11,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_29M).trans ?_
  refine Job.cert8 (makeJob1538 [3,7,11,13] (-1)) data1538_29M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_30P := eval% Job.parOct (makeJob1538 [5,7,11,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_30P : rawBlock {5,7,11,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_30P := by
  refine (blockJob1538 [5,7,11,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_30P).trans ?_
  refine Job.cert8 (makeJob1538 [5,7,11,13] 1) data1538_30P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_30M := eval% Job.parOct (makeJob1538 [5,7,11,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_30M : rawBlock {5,7,11,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_30M := by
  refine (blockJob1538 [5,7,11,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_30M).trans ?_
  refine Job.cert8 (makeJob1538 [5,7,11,13] (-1)) data1538_30M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_31P := eval% Job.parOct (makeJob1538 [3,5,7,11,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_31P : rawBlock {3,5,7,11,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_31P := by
  refine (blockJob1538 [3,5,7,11,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_31P).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,7,11,13] 1) data1538_31P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_31M := eval% Job.parOct (makeJob1538 [3,5,7,11,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_31M : rawBlock {3,5,7,11,13} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_31M := by
  refine (blockJob1538 [3,5,7,11,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_31M).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,7,11,13] (-1)) data1538_31M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_32P := eval% Job.parOct (makeJob1538 [17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_32P : rawBlock {17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_32P := by
  refine (blockJob1538 [17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_32P).trans ?_
  refine Job.cert8 (makeJob1538 [17] 1) data1538_32P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_32M := eval% Job.parOct (makeJob1538 [17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_32M : rawBlock {17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_32M := by
  refine (blockJob1538 [17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_32M).trans ?_
  refine Job.cert8 (makeJob1538 [17] (-1)) data1538_32M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_33P := eval% Job.parOct (makeJob1538 [3,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_33P : rawBlock {3,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_33P := by
  refine (blockJob1538 [3,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_33P).trans ?_
  refine Job.cert8 (makeJob1538 [3,17] 1) data1538_33P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_33M := eval% Job.parOct (makeJob1538 [3,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_33M : rawBlock {3,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_33M := by
  refine (blockJob1538 [3,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_33M).trans ?_
  refine Job.cert8 (makeJob1538 [3,17] (-1)) data1538_33M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_34P := eval% Job.parOct (makeJob1538 [5,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_34P : rawBlock {5,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_34P := by
  refine (blockJob1538 [5,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_34P).trans ?_
  refine Job.cert8 (makeJob1538 [5,17] 1) data1538_34P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_34M := eval% Job.parOct (makeJob1538 [5,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_34M : rawBlock {5,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_34M := by
  refine (blockJob1538 [5,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_34M).trans ?_
  refine Job.cert8 (makeJob1538 [5,17] (-1)) data1538_34M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_35P := eval% Job.parOct (makeJob1538 [3,5,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_35P : rawBlock {3,5,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_35P := by
  refine (blockJob1538 [3,5,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_35P).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,17] 1) data1538_35P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_35M := eval% Job.parOct (makeJob1538 [3,5,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_35M : rawBlock {3,5,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_35M := by
  refine (blockJob1538 [3,5,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_35M).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,17] (-1)) data1538_35M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_36P := eval% Job.parOct (makeJob1538 [7,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_36P : rawBlock {7,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_36P := by
  refine (blockJob1538 [7,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_36P).trans ?_
  refine Job.cert8 (makeJob1538 [7,17] 1) data1538_36P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_36M := eval% Job.parOct (makeJob1538 [7,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_36M : rawBlock {7,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_36M := by
  refine (blockJob1538 [7,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_36M).trans ?_
  refine Job.cert8 (makeJob1538 [7,17] (-1)) data1538_36M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_37P := eval% Job.parOct (makeJob1538 [3,7,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_37P : rawBlock {3,7,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_37P := by
  refine (blockJob1538 [3,7,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_37P).trans ?_
  refine Job.cert8 (makeJob1538 [3,7,17] 1) data1538_37P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_37M := eval% Job.parOct (makeJob1538 [3,7,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_37M : rawBlock {3,7,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_37M := by
  refine (blockJob1538 [3,7,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_37M).trans ?_
  refine Job.cert8 (makeJob1538 [3,7,17] (-1)) data1538_37M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_38P := eval% Job.parOct (makeJob1538 [5,7,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_38P : rawBlock {5,7,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_38P := by
  refine (blockJob1538 [5,7,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_38P).trans ?_
  refine Job.cert8 (makeJob1538 [5,7,17] 1) data1538_38P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_38M := eval% Job.parOct (makeJob1538 [5,7,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_38M : rawBlock {5,7,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_38M := by
  refine (blockJob1538 [5,7,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_38M).trans ?_
  refine Job.cert8 (makeJob1538 [5,7,17] (-1)) data1538_38M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_39P := eval% Job.parOct (makeJob1538 [3,5,7,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_39P : rawBlock {3,5,7,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_39P := by
  refine (blockJob1538 [3,5,7,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_39P).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,7,17] 1) data1538_39P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_39M := eval% Job.parOct (makeJob1538 [3,5,7,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_39M : rawBlock {3,5,7,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_39M := by
  refine (blockJob1538 [3,5,7,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_39M).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,7,17] (-1)) data1538_39M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_40P := eval% Job.parOct (makeJob1538 [11,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_40P : rawBlock {11,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_40P := by
  refine (blockJob1538 [11,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_40P).trans ?_
  refine Job.cert8 (makeJob1538 [11,17] 1) data1538_40P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_40M := eval% Job.parOct (makeJob1538 [11,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_40M : rawBlock {11,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_40M := by
  refine (blockJob1538 [11,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_40M).trans ?_
  refine Job.cert8 (makeJob1538 [11,17] (-1)) data1538_40M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_41P := eval% Job.parOct (makeJob1538 [3,11,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_41P : rawBlock {3,11,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_41P := by
  refine (blockJob1538 [3,11,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_41P).trans ?_
  refine Job.cert8 (makeJob1538 [3,11,17] 1) data1538_41P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_41M := eval% Job.parOct (makeJob1538 [3,11,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_41M : rawBlock {3,11,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_41M := by
  refine (blockJob1538 [3,11,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_41M).trans ?_
  refine Job.cert8 (makeJob1538 [3,11,17] (-1)) data1538_41M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_42P := eval% Job.parOct (makeJob1538 [5,11,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_42P : rawBlock {5,11,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_42P := by
  refine (blockJob1538 [5,11,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_42P).trans ?_
  refine Job.cert8 (makeJob1538 [5,11,17] 1) data1538_42P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_42M := eval% Job.parOct (makeJob1538 [5,11,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_42M : rawBlock {5,11,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_42M := by
  refine (blockJob1538 [5,11,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_42M).trans ?_
  refine Job.cert8 (makeJob1538 [5,11,17] (-1)) data1538_42M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_43P := eval% Job.parOct (makeJob1538 [3,5,11,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_43P : rawBlock {3,5,11,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_43P := by
  refine (blockJob1538 [3,5,11,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_43P).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,11,17] 1) data1538_43P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_43M := eval% Job.parOct (makeJob1538 [3,5,11,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_43M : rawBlock {3,5,11,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_43M := by
  refine (blockJob1538 [3,5,11,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_43M).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,11,17] (-1)) data1538_43M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_44P := eval% Job.parOct (makeJob1538 [7,11,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_44P : rawBlock {7,11,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_44P := by
  refine (blockJob1538 [7,11,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_44P).trans ?_
  refine Job.cert8 (makeJob1538 [7,11,17] 1) data1538_44P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_44M := eval% Job.parOct (makeJob1538 [7,11,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_44M : rawBlock {7,11,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_44M := by
  refine (blockJob1538 [7,11,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_44M).trans ?_
  refine Job.cert8 (makeJob1538 [7,11,17] (-1)) data1538_44M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_45P := eval% Job.parOct (makeJob1538 [3,7,11,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_45P : rawBlock {3,7,11,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_45P := by
  refine (blockJob1538 [3,7,11,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_45P).trans ?_
  refine Job.cert8 (makeJob1538 [3,7,11,17] 1) data1538_45P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_45M := eval% Job.parOct (makeJob1538 [3,7,11,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_45M : rawBlock {3,7,11,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_45M := by
  refine (blockJob1538 [3,7,11,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_45M).trans ?_
  refine Job.cert8 (makeJob1538 [3,7,11,17] (-1)) data1538_45M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_46P := eval% Job.parOct (makeJob1538 [5,7,11,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_46P : rawBlock {5,7,11,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_46P := by
  refine (blockJob1538 [5,7,11,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_46P).trans ?_
  refine Job.cert8 (makeJob1538 [5,7,11,17] 1) data1538_46P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_46M := eval% Job.parOct (makeJob1538 [5,7,11,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_46M : rawBlock {5,7,11,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_46M := by
  refine (blockJob1538 [5,7,11,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_46M).trans ?_
  refine Job.cert8 (makeJob1538 [5,7,11,17] (-1)) data1538_46M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_47P := eval% Job.parOct (makeJob1538 [3,5,7,11,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_47P : rawBlock {3,5,7,11,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_47P := by
  refine (blockJob1538 [3,5,7,11,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_47P).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,7,11,17] 1) data1538_47P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_47M := eval% Job.parOct (makeJob1538 [3,5,7,11,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_47M : rawBlock {3,5,7,11,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_47M := by
  refine (blockJob1538 [3,5,7,11,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_47M).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,7,11,17] (-1)) data1538_47M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_48P := eval% Job.parOct (makeJob1538 [13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_48P : rawBlock {13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_48P := by
  refine (blockJob1538 [13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_48P).trans ?_
  refine Job.cert8 (makeJob1538 [13,17] 1) data1538_48P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_48M := eval% Job.parOct (makeJob1538 [13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_48M : rawBlock {13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_48M := by
  refine (blockJob1538 [13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_48M).trans ?_
  refine Job.cert8 (makeJob1538 [13,17] (-1)) data1538_48M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_49P := eval% Job.parOct (makeJob1538 [3,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_49P : rawBlock {3,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_49P := by
  refine (blockJob1538 [3,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_49P).trans ?_
  refine Job.cert8 (makeJob1538 [3,13,17] 1) data1538_49P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_49M := eval% Job.parOct (makeJob1538 [3,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_49M : rawBlock {3,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_49M := by
  refine (blockJob1538 [3,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_49M).trans ?_
  refine Job.cert8 (makeJob1538 [3,13,17] (-1)) data1538_49M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_50P := eval% Job.parOct (makeJob1538 [5,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_50P : rawBlock {5,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_50P := by
  refine (blockJob1538 [5,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_50P).trans ?_
  refine Job.cert8 (makeJob1538 [5,13,17] 1) data1538_50P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_50M := eval% Job.parOct (makeJob1538 [5,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_50M : rawBlock {5,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_50M := by
  refine (blockJob1538 [5,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_50M).trans ?_
  refine Job.cert8 (makeJob1538 [5,13,17] (-1)) data1538_50M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_51P := eval% Job.parOct (makeJob1538 [3,5,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_51P : rawBlock {3,5,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_51P := by
  refine (blockJob1538 [3,5,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_51P).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,13,17] 1) data1538_51P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_51M := eval% Job.parOct (makeJob1538 [3,5,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_51M : rawBlock {3,5,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_51M := by
  refine (blockJob1538 [3,5,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_51M).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,13,17] (-1)) data1538_51M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_52P := eval% Job.parOct (makeJob1538 [7,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_52P : rawBlock {7,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_52P := by
  refine (blockJob1538 [7,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_52P).trans ?_
  refine Job.cert8 (makeJob1538 [7,13,17] 1) data1538_52P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_52M := eval% Job.parOct (makeJob1538 [7,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_52M : rawBlock {7,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_52M := by
  refine (blockJob1538 [7,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_52M).trans ?_
  refine Job.cert8 (makeJob1538 [7,13,17] (-1)) data1538_52M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_53P := eval% Job.parOct (makeJob1538 [3,7,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_53P : rawBlock {3,7,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_53P := by
  refine (blockJob1538 [3,7,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_53P).trans ?_
  refine Job.cert8 (makeJob1538 [3,7,13,17] 1) data1538_53P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_53M := eval% Job.parOct (makeJob1538 [3,7,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_53M : rawBlock {3,7,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_53M := by
  refine (blockJob1538 [3,7,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_53M).trans ?_
  refine Job.cert8 (makeJob1538 [3,7,13,17] (-1)) data1538_53M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_54P := eval% Job.parOct (makeJob1538 [5,7,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_54P : rawBlock {5,7,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_54P := by
  refine (blockJob1538 [5,7,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_54P).trans ?_
  refine Job.cert8 (makeJob1538 [5,7,13,17] 1) data1538_54P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_54M := eval% Job.parOct (makeJob1538 [5,7,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_54M : rawBlock {5,7,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_54M := by
  refine (blockJob1538 [5,7,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_54M).trans ?_
  refine Job.cert8 (makeJob1538 [5,7,13,17] (-1)) data1538_54M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_55P := eval% Job.parOct (makeJob1538 [3,5,7,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_55P : rawBlock {3,5,7,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_55P := by
  refine (blockJob1538 [3,5,7,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_55P).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,7,13,17] 1) data1538_55P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_55M := eval% Job.parOct (makeJob1538 [3,5,7,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_55M : rawBlock {3,5,7,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_55M := by
  refine (blockJob1538 [3,5,7,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_55M).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,7,13,17] (-1)) data1538_55M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_56P := eval% Job.parOct (makeJob1538 [11,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_56P : rawBlock {11,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_56P := by
  refine (blockJob1538 [11,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_56P).trans ?_
  refine Job.cert8 (makeJob1538 [11,13,17] 1) data1538_56P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_56M := eval% Job.parOct (makeJob1538 [11,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_56M : rawBlock {11,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_56M := by
  refine (blockJob1538 [11,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_56M).trans ?_
  refine Job.cert8 (makeJob1538 [11,13,17] (-1)) data1538_56M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_57P := eval% Job.parOct (makeJob1538 [3,11,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_57P : rawBlock {3,11,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_57P := by
  refine (blockJob1538 [3,11,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_57P).trans ?_
  refine Job.cert8 (makeJob1538 [3,11,13,17] 1) data1538_57P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_57M := eval% Job.parOct (makeJob1538 [3,11,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_57M : rawBlock {3,11,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_57M := by
  refine (blockJob1538 [3,11,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_57M).trans ?_
  refine Job.cert8 (makeJob1538 [3,11,13,17] (-1)) data1538_57M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_58P := eval% Job.parOct (makeJob1538 [5,11,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_58P : rawBlock {5,11,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_58P := by
  refine (blockJob1538 [5,11,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_58P).trans ?_
  refine Job.cert8 (makeJob1538 [5,11,13,17] 1) data1538_58P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_58M := eval% Job.parOct (makeJob1538 [5,11,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_58M : rawBlock {5,11,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_58M := by
  refine (blockJob1538 [5,11,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_58M).trans ?_
  refine Job.cert8 (makeJob1538 [5,11,13,17] (-1)) data1538_58M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_59P := eval% Job.parOct (makeJob1538 [3,5,11,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_59P : rawBlock {3,5,11,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_59P := by
  refine (blockJob1538 [3,5,11,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_59P).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,11,13,17] 1) data1538_59P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_59M := eval% Job.parOct (makeJob1538 [3,5,11,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_59M : rawBlock {3,5,11,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_59M := by
  refine (blockJob1538 [3,5,11,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_59M).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,11,13,17] (-1)) data1538_59M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_60P := eval% Job.parOct (makeJob1538 [7,11,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_60P : rawBlock {7,11,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_60P := by
  refine (blockJob1538 [7,11,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_60P).trans ?_
  refine Job.cert8 (makeJob1538 [7,11,13,17] 1) data1538_60P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_60M := eval% Job.parOct (makeJob1538 [7,11,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_60M : rawBlock {7,11,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_60M := by
  refine (blockJob1538 [7,11,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_60M).trans ?_
  refine Job.cert8 (makeJob1538 [7,11,13,17] (-1)) data1538_60M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_61P := eval% Job.parOct (makeJob1538 [3,7,11,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_61P : rawBlock {3,7,11,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_61P := by
  refine (blockJob1538 [3,7,11,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_61P).trans ?_
  refine Job.cert8 (makeJob1538 [3,7,11,13,17] 1) data1538_61P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_61M := eval% Job.parOct (makeJob1538 [3,7,11,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_61M : rawBlock {3,7,11,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_61M := by
  refine (blockJob1538 [3,7,11,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_61M).trans ?_
  refine Job.cert8 (makeJob1538 [3,7,11,13,17] (-1)) data1538_61M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_62P := eval% Job.parOct (makeJob1538 [5,7,11,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_62P : rawBlock {5,7,11,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_62P := by
  refine (blockJob1538 [5,7,11,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_62P).trans ?_
  refine Job.cert8 (makeJob1538 [5,7,11,13,17] 1) data1538_62P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_62M := eval% Job.parOct (makeJob1538 [5,7,11,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_62M : rawBlock {5,7,11,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_62M := by
  refine (blockJob1538 [5,7,11,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_62M).trans ?_
  refine Job.cert8 (makeJob1538 [5,7,11,13,17] (-1)) data1538_62M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_63P := eval% Job.parOct (makeJob1538 [3,5,7,11,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_63P : rawBlock {3,5,7,11,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset 1 1538 = rowVal1538_63P := by
  refine (blockJob1538 [3,5,7,11,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc1538_63P).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,7,11,13,17] 1) data1538_63P ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data1538_63M := eval% Job.parOct (makeJob1538 [3,5,7,11,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb1538_63M : rawBlock {3,5,7,11,13,17} (outer1538 ∪ inner1538) ([19,23,29,31,37] : List ℕ).toFinset (-1) 1538 = rowVal1538_63M := by
  refine (blockJob1538 [3,5,7,11,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc1538_63M).trans ?_
  refine Job.cert8 (makeJob1538 [3,5,7,11,13,17] (-1)) data1538_63M ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

end Moeller

namespace Moeller

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem table1538_valid : valid1538 table1538 := by
  refine ⟨cb1538_00P, cb1538_00M, cb1538_01P, cb1538_01M, cb1538_02P, cb1538_02M, cb1538_03P, cb1538_03M, ?_⟩
  refine ⟨cb1538_04P, cb1538_04M, cb1538_05P, cb1538_05M, cb1538_06P, cb1538_06M, cb1538_07P, cb1538_07M, ?_⟩
  refine ⟨cb1538_08P, cb1538_08M, cb1538_09P, cb1538_09M, cb1538_10P, cb1538_10M, cb1538_11P, cb1538_11M, ?_⟩
  refine ⟨cb1538_12P, cb1538_12M, cb1538_13P, cb1538_13M, cb1538_14P, cb1538_14M, cb1538_15P, cb1538_15M, ?_⟩
  refine ⟨cb1538_16P, cb1538_16M, cb1538_17P, cb1538_17M, cb1538_18P, cb1538_18M, cb1538_19P, cb1538_19M, ?_⟩
  refine ⟨cb1538_20P, cb1538_20M, cb1538_21P, cb1538_21M, cb1538_22P, cb1538_22M, cb1538_23P, cb1538_23M, ?_⟩
  refine ⟨cb1538_24P, cb1538_24M, cb1538_25P, cb1538_25M, cb1538_26P, cb1538_26M, cb1538_27P, cb1538_27M, ?_⟩
  refine ⟨cb1538_28P, cb1538_28M, cb1538_29P, cb1538_29M, cb1538_30P, cb1538_30M, cb1538_31P, cb1538_31M, ?_⟩
  refine ⟨cb1538_32P, cb1538_32M, cb1538_33P, cb1538_33M, cb1538_34P, cb1538_34M, cb1538_35P, cb1538_35M, ?_⟩
  refine ⟨cb1538_36P, cb1538_36M, cb1538_37P, cb1538_37M, cb1538_38P, cb1538_38M, cb1538_39P, cb1538_39M, ?_⟩
  refine ⟨cb1538_40P, cb1538_40M, cb1538_41P, cb1538_41M, cb1538_42P, cb1538_42M, cb1538_43P, cb1538_43M, ?_⟩
  refine ⟨cb1538_44P, cb1538_44M, cb1538_45P, cb1538_45M, cb1538_46P, cb1538_46M, cb1538_47P, cb1538_47M, ?_⟩
  refine ⟨cb1538_48P, cb1538_48M, cb1538_49P, cb1538_49M, cb1538_50P, cb1538_50M, cb1538_51P, cb1538_51M, ?_⟩
  refine ⟨cb1538_52P, cb1538_52M, cb1538_53P, cb1538_53M, cb1538_54P, cb1538_54M, cb1538_55P, cb1538_55M, ?_⟩
  refine ⟨cb1538_56P, cb1538_56M, cb1538_57P, cb1538_57M, cb1538_58P, cb1538_58M, cb1538_59P, cb1538_59M, ?_⟩
  refine ⟨cb1538_60P, cb1538_60M, cb1538_61P, cb1538_61M, cb1538_62P, cb1538_62M, cb1538_63P, cb1538_63M, ?_⟩
  exact True.intro

end Moeller

namespace Moeller
namespace O3076
def t0 := outerBand 3076 outer3076 0 3
def u0x0 : List ℕ := [1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123]
def u0x1 : List ℕ := [1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249]
def u0x2 : List ℕ := [1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373]
def u0x3 : List ℕ := [1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487]
def u0x4 : List ℕ := [1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601]
def u0x5 : List ℕ := [1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721]
def u0x6 : List ℕ := [1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861]
def u0x7 : List ℕ := [1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987]
def u0x8 : List ℕ := [1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089]
def u0x9 : List ℕ := [2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237]
def u0x10 : List ℕ := [2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347]
def u0x11 : List ℕ := [2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459]
def u0x12 : List ℕ := [2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617]
def u0x13 : List ℕ := [2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713]
def u0x14 : List ℕ := [2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837]
def u0x15 : List ℕ := [2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969]
def u0x16 : List ℕ := [2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067]
def u0 := u0x0++u0x1++u0x2++u0x3++u0x4++u0x5++u0x6++u0x7++u0x8++u0x9++u0x10++u0x11++u0x12++u0x13++u0x14++u0x15++u0x16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
lemma hu0 : u0.Nodup ∧ u0.toFinset = t0 ∧ ∀ p ∈ t0, Nat.Prime p := by
  refine ⟨?_,?_,fun p h => outer3076_prime p (Finset.mem_filter.mp h).1⟩ <;> decide +kernel
def v000Px0 : ℕ := eval% zzAvg 4545 3076 [] 1 u0x0 1
lemma e000Px0 : zzAvg 4545 3076 [] 1 u0x0 1 = v000Px0 := by decide +kernel
def v000Px1 : ℕ := eval% zzAvg 4545 3076 [] 1 u0x1 v000Px0
lemma e000Px1 : zzAvg 4545 3076 [] 1 u0x1 v000Px0 = v000Px1 := by decide +kernel
def v000Px2 : ℕ := eval% zzAvg 4545 3076 [] 1 u0x2 v000Px1
lemma e000Px2 : zzAvg 4545 3076 [] 1 u0x2 v000Px1 = v000Px2 := by decide +kernel
def v000Px3 : ℕ := eval% zzAvg 4545 3076 [] 1 u0x3 v000Px2
lemma e000Px3 : zzAvg 4545 3076 [] 1 u0x3 v000Px2 = v000Px3 := by decide +kernel
def v000Px4 : ℕ := eval% zzAvg 4545 3076 [] 1 u0x4 v000Px3
lemma e000Px4 : zzAvg 4545 3076 [] 1 u0x4 v000Px3 = v000Px4 := by decide +kernel
def v000Px5 : ℕ := eval% zzAvg 4545 3076 [] 1 u0x5 v000Px4
lemma e000Px5 : zzAvg 4545 3076 [] 1 u0x5 v000Px4 = v000Px5 := by decide +kernel
def v000Px6 : ℕ := eval% zzAvg 4545 3076 [] 1 u0x6 v000Px5
lemma e000Px6 : zzAvg 4545 3076 [] 1 u0x6 v000Px5 = v000Px6 := by decide +kernel
def v000Px7 : ℕ := eval% zzAvg 4545 3076 [] 1 u0x7 v000Px6
lemma e000Px7 : zzAvg 4545 3076 [] 1 u0x7 v000Px6 = v000Px7 := by decide +kernel
def v000Px8 : ℕ := eval% zzAvg 4545 3076 [] 1 u0x8 v000Px7
lemma e000Px8 : zzAvg 4545 3076 [] 1 u0x8 v000Px7 = v000Px8 := by decide +kernel
def v000Px9 : ℕ := eval% zzAvg 4545 3076 [] 1 u0x9 v000Px8
lemma e000Px9 : zzAvg 4545 3076 [] 1 u0x9 v000Px8 = v000Px9 := by decide +kernel
def v000Px10 : ℕ := eval% zzAvg 4545 3076 [] 1 u0x10 v000Px9
lemma e000Px10 : zzAvg 4545 3076 [] 1 u0x10 v000Px9 = v000Px10 := by decide +kernel
def v000Px11 : ℕ := eval% zzAvg 4545 3076 [] 1 u0x11 v000Px10
lemma e000Px11 : zzAvg 4545 3076 [] 1 u0x11 v000Px10 = v000Px11 := by decide +kernel
def v000Px12 : ℕ := eval% zzAvg 4545 3076 [] 1 u0x12 v000Px11
lemma e000Px12 : zzAvg 4545 3076 [] 1 u0x12 v000Px11 = v000Px12 := by decide +kernel
def v000Px13 : ℕ := eval% zzAvg 4545 3076 [] 1 u0x13 v000Px12
lemma e000Px13 : zzAvg 4545 3076 [] 1 u0x13 v000Px12 = v000Px13 := by decide +kernel
def v000Px14 : ℕ := eval% zzAvg 4545 3076 [] 1 u0x14 v000Px13
lemma e000Px14 : zzAvg 4545 3076 [] 1 u0x14 v000Px13 = v000Px14 := by decide +kernel
def v000Px15 : ℕ := eval% zzAvg 4545 3076 [] 1 u0x15 v000Px14
lemma e000Px15 : zzAvg 4545 3076 [] 1 u0x15 v000Px14 = v000Px15 := by decide +kernel
def v000P : ℕ := eval% zzAvg 4545 3076 [] 1 u0x16 v000Px15
lemma e000P : zzAvg 4545 3076 [] 1 u0x16 v000Px15 = v000P := by decide +kernel
lemma x000P : zzAvg 4545 3076 [] 1 u0 1 = v000P := by
  unfold u0
  simp only [ogApp,e000Px0,e000Px1,e000Px2,e000Px3,e000Px4,e000Px5,e000Px6,e000Px7,e000Px8,e000Px9,e000Px10,e000Px11,e000Px12,e000Px13,e000Px14,e000Px15,e000P]
lemma h000P : packLarge (2^4545) 3076 [].toFinset t0 1 ≡ (v000P:ℤ) [ZMOD (2^4545)^(3076+1)] := ogBand (by decide) (by decide) (by decide) hu0 x000P
def v000Mx0 : ℕ := eval% zzAvg 4545 3076 [] (-1) u0x0 1
lemma e000Mx0 : zzAvg 4545 3076 [] (-1) u0x0 1 = v000Mx0 := by decide +kernel
def v000Mx1 : ℕ := eval% zzAvg 4545 3076 [] (-1) u0x1 v000Mx0
lemma e000Mx1 : zzAvg 4545 3076 [] (-1) u0x1 v000Mx0 = v000Mx1 := by decide +kernel
def v000Mx2 : ℕ := eval% zzAvg 4545 3076 [] (-1) u0x2 v000Mx1
lemma e000Mx2 : zzAvg 4545 3076 [] (-1) u0x2 v000Mx1 = v000Mx2 := by decide +kernel
def v000Mx3 : ℕ := eval% zzAvg 4545 3076 [] (-1) u0x3 v000Mx2
lemma e000Mx3 : zzAvg 4545 3076 [] (-1) u0x3 v000Mx2 = v000Mx3 := by decide +kernel
def v000Mx4 : ℕ := eval% zzAvg 4545 3076 [] (-1) u0x4 v000Mx3
lemma e000Mx4 : zzAvg 4545 3076 [] (-1) u0x4 v000Mx3 = v000Mx4 := by decide +kernel
def v000Mx5 : ℕ := eval% zzAvg 4545 3076 [] (-1) u0x5 v000Mx4
lemma e000Mx5 : zzAvg 4545 3076 [] (-1) u0x5 v000Mx4 = v000Mx5 := by decide +kernel
def v000Mx6 : ℕ := eval% zzAvg 4545 3076 [] (-1) u0x6 v000Mx5
lemma e000Mx6 : zzAvg 4545 3076 [] (-1) u0x6 v000Mx5 = v000Mx6 := by decide +kernel
def v000Mx7 : ℕ := eval% zzAvg 4545 3076 [] (-1) u0x7 v000Mx6
lemma e000Mx7 : zzAvg 4545 3076 [] (-1) u0x7 v000Mx6 = v000Mx7 := by decide +kernel
def v000Mx8 : ℕ := eval% zzAvg 4545 3076 [] (-1) u0x8 v000Mx7
lemma e000Mx8 : zzAvg 4545 3076 [] (-1) u0x8 v000Mx7 = v000Mx8 := by decide +kernel
def v000Mx9 : ℕ := eval% zzAvg 4545 3076 [] (-1) u0x9 v000Mx8
lemma e000Mx9 : zzAvg 4545 3076 [] (-1) u0x9 v000Mx8 = v000Mx9 := by decide +kernel
def v000Mx10 : ℕ := eval% zzAvg 4545 3076 [] (-1) u0x10 v000Mx9
lemma e000Mx10 : zzAvg 4545 3076 [] (-1) u0x10 v000Mx9 = v000Mx10 := by decide +kernel
def v000Mx11 : ℕ := eval% zzAvg 4545 3076 [] (-1) u0x11 v000Mx10
lemma e000Mx11 : zzAvg 4545 3076 [] (-1) u0x11 v000Mx10 = v000Mx11 := by decide +kernel
def v000Mx12 : ℕ := eval% zzAvg 4545 3076 [] (-1) u0x12 v000Mx11
lemma e000Mx12 : zzAvg 4545 3076 [] (-1) u0x12 v000Mx11 = v000Mx12 := by decide +kernel
def v000Mx13 : ℕ := eval% zzAvg 4545 3076 [] (-1) u0x13 v000Mx12
lemma e000Mx13 : zzAvg 4545 3076 [] (-1) u0x13 v000Mx12 = v000Mx13 := by decide +kernel
def v000Mx14 : ℕ := eval% zzAvg 4545 3076 [] (-1) u0x14 v000Mx13
lemma e000Mx14 : zzAvg 4545 3076 [] (-1) u0x14 v000Mx13 = v000Mx14 := by decide +kernel
def v000Mx15 : ℕ := eval% zzAvg 4545 3076 [] (-1) u0x15 v000Mx14
lemma e000Mx15 : zzAvg 4545 3076 [] (-1) u0x15 v000Mx14 = v000Mx15 := by decide +kernel
def v000M : ℕ := eval% zzAvg 4545 3076 [] (-1) u0x16 v000Mx15
lemma e000M : zzAvg 4545 3076 [] (-1) u0x16 v000Mx15 = v000M := by decide +kernel
lemma x000M : zzAvg 4545 3076 [] (-1) u0 1 = v000M := by
  unfold u0
  simp only [ogApp,e000Mx0,e000Mx1,e000Mx2,e000Mx3,e000Mx4,e000Mx5,e000Mx6,e000Mx7,e000Mx8,e000Mx9,e000Mx10,e000Mx11,e000Mx12,e000Mx13,e000Mx14,e000Mx15,e000M]
lemma h000M : packLarge (2^4545) 3076 [].toFinset t0 (-1) ≡ (v000M:ℤ) [ZMOD (2^4545)^(3076+1)] := ogBand (by decide) (by decide) (by decide) hu0 x000M
def t1 := outerBand 3076 outer3076 3 5
def u1x0 : List ℕ := [617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719]
def u1x1 : List ℕ := [727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827]
def u1x2 : List ℕ := [829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941]
def u1x3 : List ℕ := [947,953,967,971,977,983,991,997,1009,1013,1019,1021]
def u1 := u1x0++u1x1++u1x2++u1x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
lemma hu1 : u1.Nodup ∧ u1.toFinset = t1 ∧ ∀ p ∈ t1, Nat.Prime p := by
  refine ⟨?_,?_,fun p h => outer3076_prime p (Finset.mem_filter.mp h).1⟩ <;> decide +kernel
def v100Px0 : ℕ := eval% zzAvg 4545 3076 [] 1 u1x0 v000P
lemma e100Px0 : zzAvg 4545 3076 [] 1 u1x0 v000P = v100Px0 := by decide +kernel
def v100Px1 : ℕ := eval% zzAvg 4545 3076 [] 1 u1x1 v100Px0
lemma e100Px1 : zzAvg 4545 3076 [] 1 u1x1 v100Px0 = v100Px1 := by decide +kernel
def v100Px2 : ℕ := eval% zzAvg 4545 3076 [] 1 u1x2 v100Px1
lemma e100Px2 : zzAvg 4545 3076 [] 1 u1x2 v100Px1 = v100Px2 := by decide +kernel
def v100P : ℕ := eval% zzAvg 4545 3076 [] 1 u1x3 v100Px2
lemma e100P : zzAvg 4545 3076 [] 1 u1x3 v100Px2 = v100P := by decide +kernel
lemma x100P : zzAvg 4545 3076 [] 1 u1 v000P = v100P := by
  unfold u1
  simp only [ogApp,e100Px0,e100Px1,e100Px2,e100P]
lemma h100P : (v000P:ℤ) * packLarge (2^4545) 3076 [].toFinset t1 1 ≡ (v100P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu1 x100P
def v100Mx0 : ℕ := eval% zzAvg 4545 3076 [] (-1) u1x0 v000M
lemma e100Mx0 : zzAvg 4545 3076 [] (-1) u1x0 v000M = v100Mx0 := by decide +kernel
def v100Mx1 : ℕ := eval% zzAvg 4545 3076 [] (-1) u1x1 v100Mx0
lemma e100Mx1 : zzAvg 4545 3076 [] (-1) u1x1 v100Mx0 = v100Mx1 := by decide +kernel
def v100Mx2 : ℕ := eval% zzAvg 4545 3076 [] (-1) u1x2 v100Mx1
lemma e100Mx2 : zzAvg 4545 3076 [] (-1) u1x2 v100Mx1 = v100Mx2 := by decide +kernel
def v100M : ℕ := eval% zzAvg 4545 3076 [] (-1) u1x3 v100Mx2
lemma e100M : zzAvg 4545 3076 [] (-1) u1x3 v100Mx2 = v100M := by decide +kernel
lemma x100M : zzAvg 4545 3076 [] (-1) u1 v000M = v100M := by
  unfold u1
  simp only [ogApp,e100Mx0,e100Mx1,e100Mx2,e100M]
lemma h100M : (v000M:ℤ) * packLarge (2^4545) 3076 [].toFinset t1 (-1) ≡ (v100M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu1 x100M
def v101Px0 : ℕ := eval% zzAvg 4545 3076 [3] 1 u1x0 v000P
lemma e101Px0 : zzAvg 4545 3076 [3] 1 u1x0 v000P = v101Px0 := by decide +kernel
def v101Px1 : ℕ := eval% zzAvg 4545 3076 [3] 1 u1x1 v101Px0
lemma e101Px1 : zzAvg 4545 3076 [3] 1 u1x1 v101Px0 = v101Px1 := by decide +kernel
def v101Px2 : ℕ := eval% zzAvg 4545 3076 [3] 1 u1x2 v101Px1
lemma e101Px2 : zzAvg 4545 3076 [3] 1 u1x2 v101Px1 = v101Px2 := by decide +kernel
def v101P : ℕ := eval% zzAvg 4545 3076 [3] 1 u1x3 v101Px2
lemma e101P : zzAvg 4545 3076 [3] 1 u1x3 v101Px2 = v101P := by decide +kernel
lemma x101P : zzAvg 4545 3076 [3] 1 u1 v000P = v101P := by
  unfold u1
  simp only [ogApp,e101Px0,e101Px1,e101Px2,e101P]
lemma h101P : (v000P:ℤ) * packLarge (2^4545) 3076 [3].toFinset t1 1 ≡ (v101P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu1 x101P
def v101Mx0 : ℕ := eval% zzAvg 4545 3076 [3] (-1) u1x0 v000M
lemma e101Mx0 : zzAvg 4545 3076 [3] (-1) u1x0 v000M = v101Mx0 := by decide +kernel
def v101Mx1 : ℕ := eval% zzAvg 4545 3076 [3] (-1) u1x1 v101Mx0
lemma e101Mx1 : zzAvg 4545 3076 [3] (-1) u1x1 v101Mx0 = v101Mx1 := by decide +kernel
def v101Mx2 : ℕ := eval% zzAvg 4545 3076 [3] (-1) u1x2 v101Mx1
lemma e101Mx2 : zzAvg 4545 3076 [3] (-1) u1x2 v101Mx1 = v101Mx2 := by decide +kernel
def v101M : ℕ := eval% zzAvg 4545 3076 [3] (-1) u1x3 v101Mx2
lemma e101M : zzAvg 4545 3076 [3] (-1) u1x3 v101Mx2 = v101M := by decide +kernel
lemma x101M : zzAvg 4545 3076 [3] (-1) u1 v000M = v101M := by
  unfold u1
  simp only [ogApp,e101Mx0,e101Mx1,e101Mx2,e101M]
lemma h101M : (v000M:ℤ) * packLarge (2^4545) 3076 [3].toFinset t1 (-1) ≡ (v101M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu1 x101M
def t2 := outerBand 3076 outer3076 5 7
def u2x0 : List ℕ := [443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547]
def u2x1 : List ℕ := [557,563,569,571,577,587,593,599,601,607,613]
def u2 := u2x0++u2x1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
lemma hu2 : u2.Nodup ∧ u2.toFinset = t2 ∧ ∀ p ∈ t2, Nat.Prime p := by
  refine ⟨?_,?_,fun p h => outer3076_prime p (Finset.mem_filter.mp h).1⟩ <;> decide +kernel
def v200Px0 : ℕ := eval% zzAvg 4545 3076 [] 1 u2x0 v100P
lemma e200Px0 : zzAvg 4545 3076 [] 1 u2x0 v100P = v200Px0 := by decide +kernel
def v200P : ℕ := eval% zzAvg 4545 3076 [] 1 u2x1 v200Px0
lemma e200P : zzAvg 4545 3076 [] 1 u2x1 v200Px0 = v200P := by decide +kernel
lemma x200P : zzAvg 4545 3076 [] 1 u2 v100P = v200P := by
  unfold u2
  simp only [ogApp,e200Px0,e200P]
lemma h200P : (v100P:ℤ) * packLarge (2^4545) 3076 [].toFinset t2 1 ≡ (v200P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu2 x200P
def v200Mx0 : ℕ := eval% zzAvg 4545 3076 [] (-1) u2x0 v100M
lemma e200Mx0 : zzAvg 4545 3076 [] (-1) u2x0 v100M = v200Mx0 := by decide +kernel
def v200M : ℕ := eval% zzAvg 4545 3076 [] (-1) u2x1 v200Mx0
lemma e200M : zzAvg 4545 3076 [] (-1) u2x1 v200Mx0 = v200M := by decide +kernel
lemma x200M : zzAvg 4545 3076 [] (-1) u2 v100M = v200M := by
  unfold u2
  simp only [ogApp,e200Mx0,e200M]
lemma h200M : (v100M:ℤ) * packLarge (2^4545) 3076 [].toFinset t2 (-1) ≡ (v200M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu2 x200M
def v201Px0 : ℕ := eval% zzAvg 4545 3076 [3] 1 u2x0 v101P
lemma e201Px0 : zzAvg 4545 3076 [3] 1 u2x0 v101P = v201Px0 := by decide +kernel
def v201P : ℕ := eval% zzAvg 4545 3076 [3] 1 u2x1 v201Px0
lemma e201P : zzAvg 4545 3076 [3] 1 u2x1 v201Px0 = v201P := by decide +kernel
lemma x201P : zzAvg 4545 3076 [3] 1 u2 v101P = v201P := by
  unfold u2
  simp only [ogApp,e201Px0,e201P]
lemma h201P : (v101P:ℤ) * packLarge (2^4545) 3076 [3].toFinset t2 1 ≡ (v201P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu2 x201P
def v201Mx0 : ℕ := eval% zzAvg 4545 3076 [3] (-1) u2x0 v101M
lemma e201Mx0 : zzAvg 4545 3076 [3] (-1) u2x0 v101M = v201Mx0 := by decide +kernel
def v201M : ℕ := eval% zzAvg 4545 3076 [3] (-1) u2x1 v201Mx0
lemma e201M : zzAvg 4545 3076 [3] (-1) u2x1 v201Mx0 = v201M := by decide +kernel
lemma x201M : zzAvg 4545 3076 [3] (-1) u2 v101M = v201M := by
  unfold u2
  simp only [ogApp,e201Mx0,e201M]
lemma h201M : (v101M:ℤ) * packLarge (2^4545) 3076 [3].toFinset t2 (-1) ≡ (v201M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu2 x201M
def v202Px0 : ℕ := eval% zzAvg 4545 3076 [5] 1 u2x0 v100P
lemma e202Px0 : zzAvg 4545 3076 [5] 1 u2x0 v100P = v202Px0 := by decide +kernel
def v202P : ℕ := eval% zzAvg 4545 3076 [5] 1 u2x1 v202Px0
lemma e202P : zzAvg 4545 3076 [5] 1 u2x1 v202Px0 = v202P := by decide +kernel
lemma x202P : zzAvg 4545 3076 [5] 1 u2 v100P = v202P := by
  unfold u2
  simp only [ogApp,e202Px0,e202P]
lemma h202P : (v100P:ℤ) * packLarge (2^4545) 3076 [5].toFinset t2 1 ≡ (v202P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu2 x202P
def v202Mx0 : ℕ := eval% zzAvg 4545 3076 [5] (-1) u2x0 v100M
lemma e202Mx0 : zzAvg 4545 3076 [5] (-1) u2x0 v100M = v202Mx0 := by decide +kernel
def v202M : ℕ := eval% zzAvg 4545 3076 [5] (-1) u2x1 v202Mx0
lemma e202M : zzAvg 4545 3076 [5] (-1) u2x1 v202Mx0 = v202M := by decide +kernel
lemma x202M : zzAvg 4545 3076 [5] (-1) u2 v100M = v202M := by
  unfold u2
  simp only [ogApp,e202Mx0,e202M]
lemma h202M : (v100M:ℤ) * packLarge (2^4545) 3076 [5].toFinset t2 (-1) ≡ (v202M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu2 x202M
def v203Px0 : ℕ := eval% zzAvg 4545 3076 [3,5] 1 u2x0 v101P
lemma e203Px0 : zzAvg 4545 3076 [3,5] 1 u2x0 v101P = v203Px0 := by decide +kernel
def v203P : ℕ := eval% zzAvg 4545 3076 [3,5] 1 u2x1 v203Px0
lemma e203P : zzAvg 4545 3076 [3,5] 1 u2x1 v203Px0 = v203P := by decide +kernel
lemma x203P : zzAvg 4545 3076 [3,5] 1 u2 v101P = v203P := by
  unfold u2
  simp only [ogApp,e203Px0,e203P]
lemma h203P : (v101P:ℤ) * packLarge (2^4545) 3076 [3,5].toFinset t2 1 ≡ (v203P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu2 x203P
def v203Mx0 : ℕ := eval% zzAvg 4545 3076 [3,5] (-1) u2x0 v101M
lemma e203Mx0 : zzAvg 4545 3076 [3,5] (-1) u2x0 v101M = v203Mx0 := by decide +kernel
def v203M : ℕ := eval% zzAvg 4545 3076 [3,5] (-1) u2x1 v203Mx0
lemma e203M : zzAvg 4545 3076 [3,5] (-1) u2x1 v203Mx0 = v203M := by decide +kernel
lemma x203M : zzAvg 4545 3076 [3,5] (-1) u2 v101M = v203M := by
  unfold u2
  simp only [ogApp,e203Mx0,e203M]
lemma h203M : (v101M:ℤ) * packLarge (2^4545) 3076 [3,5].toFinset t2 (-1) ≡ (v203M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu2 x203M
def t3 := outerBand 3076 outer3076 7 11
def u3x0 : List ℕ := [281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379]
def u3x1 : List ℕ := [383,389,397,401,409,419,421,431,433,439]
def u3 := u3x0++u3x1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
lemma hu3 : u3.Nodup ∧ u3.toFinset = t3 ∧ ∀ p ∈ t3, Nat.Prime p := by
  refine ⟨?_,?_,fun p h => outer3076_prime p (Finset.mem_filter.mp h).1⟩ <;> decide +kernel
def v300Px0 : ℕ := eval% zzAvg 4545 3076 [] 1 u3x0 v200P
lemma e300Px0 : zzAvg 4545 3076 [] 1 u3x0 v200P = v300Px0 := by decide +kernel
def v300P : ℕ := eval% zzAvg 4545 3076 [] 1 u3x1 v300Px0
lemma e300P : zzAvg 4545 3076 [] 1 u3x1 v300Px0 = v300P := by decide +kernel
lemma x300P : zzAvg 4545 3076 [] 1 u3 v200P = v300P := by
  unfold u3
  simp only [ogApp,e300Px0,e300P]
lemma h300P : (v200P:ℤ) * packLarge (2^4545) 3076 [].toFinset t3 1 ≡ (v300P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu3 x300P
def v300Mx0 : ℕ := eval% zzAvg 4545 3076 [] (-1) u3x0 v200M
lemma e300Mx0 : zzAvg 4545 3076 [] (-1) u3x0 v200M = v300Mx0 := by decide +kernel
def v300M : ℕ := eval% zzAvg 4545 3076 [] (-1) u3x1 v300Mx0
lemma e300M : zzAvg 4545 3076 [] (-1) u3x1 v300Mx0 = v300M := by decide +kernel
lemma x300M : zzAvg 4545 3076 [] (-1) u3 v200M = v300M := by
  unfold u3
  simp only [ogApp,e300Mx0,e300M]
lemma h300M : (v200M:ℤ) * packLarge (2^4545) 3076 [].toFinset t3 (-1) ≡ (v300M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu3 x300M
def v301Px0 : ℕ := eval% zzAvg 4545 3076 [3] 1 u3x0 v201P
lemma e301Px0 : zzAvg 4545 3076 [3] 1 u3x0 v201P = v301Px0 := by decide +kernel
def v301P : ℕ := eval% zzAvg 4545 3076 [3] 1 u3x1 v301Px0
lemma e301P : zzAvg 4545 3076 [3] 1 u3x1 v301Px0 = v301P := by decide +kernel
lemma x301P : zzAvg 4545 3076 [3] 1 u3 v201P = v301P := by
  unfold u3
  simp only [ogApp,e301Px0,e301P]
lemma h301P : (v201P:ℤ) * packLarge (2^4545) 3076 [3].toFinset t3 1 ≡ (v301P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu3 x301P
def v301Mx0 : ℕ := eval% zzAvg 4545 3076 [3] (-1) u3x0 v201M
lemma e301Mx0 : zzAvg 4545 3076 [3] (-1) u3x0 v201M = v301Mx0 := by decide +kernel
def v301M : ℕ := eval% zzAvg 4545 3076 [3] (-1) u3x1 v301Mx0
lemma e301M : zzAvg 4545 3076 [3] (-1) u3x1 v301Mx0 = v301M := by decide +kernel
lemma x301M : zzAvg 4545 3076 [3] (-1) u3 v201M = v301M := by
  unfold u3
  simp only [ogApp,e301Mx0,e301M]
lemma h301M : (v201M:ℤ) * packLarge (2^4545) 3076 [3].toFinset t3 (-1) ≡ (v301M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu3 x301M
def v302Px0 : ℕ := eval% zzAvg 4545 3076 [5] 1 u3x0 v202P
lemma e302Px0 : zzAvg 4545 3076 [5] 1 u3x0 v202P = v302Px0 := by decide +kernel
def v302P : ℕ := eval% zzAvg 4545 3076 [5] 1 u3x1 v302Px0
lemma e302P : zzAvg 4545 3076 [5] 1 u3x1 v302Px0 = v302P := by decide +kernel
lemma x302P : zzAvg 4545 3076 [5] 1 u3 v202P = v302P := by
  unfold u3
  simp only [ogApp,e302Px0,e302P]
lemma h302P : (v202P:ℤ) * packLarge (2^4545) 3076 [5].toFinset t3 1 ≡ (v302P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu3 x302P
def v302Mx0 : ℕ := eval% zzAvg 4545 3076 [5] (-1) u3x0 v202M
lemma e302Mx0 : zzAvg 4545 3076 [5] (-1) u3x0 v202M = v302Mx0 := by decide +kernel
def v302M : ℕ := eval% zzAvg 4545 3076 [5] (-1) u3x1 v302Mx0
lemma e302M : zzAvg 4545 3076 [5] (-1) u3x1 v302Mx0 = v302M := by decide +kernel
lemma x302M : zzAvg 4545 3076 [5] (-1) u3 v202M = v302M := by
  unfold u3
  simp only [ogApp,e302Mx0,e302M]
lemma h302M : (v202M:ℤ) * packLarge (2^4545) 3076 [5].toFinset t3 (-1) ≡ (v302M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu3 x302M
def v303Px0 : ℕ := eval% zzAvg 4545 3076 [3,5] 1 u3x0 v203P
lemma e303Px0 : zzAvg 4545 3076 [3,5] 1 u3x0 v203P = v303Px0 := by decide +kernel
def v303P : ℕ := eval% zzAvg 4545 3076 [3,5] 1 u3x1 v303Px0
lemma e303P : zzAvg 4545 3076 [3,5] 1 u3x1 v303Px0 = v303P := by decide +kernel
lemma x303P : zzAvg 4545 3076 [3,5] 1 u3 v203P = v303P := by
  unfold u3
  simp only [ogApp,e303Px0,e303P]
lemma h303P : (v203P:ℤ) * packLarge (2^4545) 3076 [3,5].toFinset t3 1 ≡ (v303P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu3 x303P
def v303Mx0 : ℕ := eval% zzAvg 4545 3076 [3,5] (-1) u3x0 v203M
lemma e303Mx0 : zzAvg 4545 3076 [3,5] (-1) u3x0 v203M = v303Mx0 := by decide +kernel
def v303M : ℕ := eval% zzAvg 4545 3076 [3,5] (-1) u3x1 v303Mx0
lemma e303M : zzAvg 4545 3076 [3,5] (-1) u3x1 v303Mx0 = v303M := by decide +kernel
lemma x303M : zzAvg 4545 3076 [3,5] (-1) u3 v203M = v303M := by
  unfold u3
  simp only [ogApp,e303Mx0,e303M]
lemma h303M : (v203M:ℤ) * packLarge (2^4545) 3076 [3,5].toFinset t3 (-1) ≡ (v303M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu3 x303M
def v304Px0 : ℕ := eval% zzAvg 4545 3076 [7] 1 u3x0 v200P
lemma e304Px0 : zzAvg 4545 3076 [7] 1 u3x0 v200P = v304Px0 := by decide +kernel
def v304P : ℕ := eval% zzAvg 4545 3076 [7] 1 u3x1 v304Px0
lemma e304P : zzAvg 4545 3076 [7] 1 u3x1 v304Px0 = v304P := by decide +kernel
lemma x304P : zzAvg 4545 3076 [7] 1 u3 v200P = v304P := by
  unfold u3
  simp only [ogApp,e304Px0,e304P]
lemma h304P : (v200P:ℤ) * packLarge (2^4545) 3076 [7].toFinset t3 1 ≡ (v304P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu3 x304P
def v304Mx0 : ℕ := eval% zzAvg 4545 3076 [7] (-1) u3x0 v200M
lemma e304Mx0 : zzAvg 4545 3076 [7] (-1) u3x0 v200M = v304Mx0 := by decide +kernel
def v304M : ℕ := eval% zzAvg 4545 3076 [7] (-1) u3x1 v304Mx0
lemma e304M : zzAvg 4545 3076 [7] (-1) u3x1 v304Mx0 = v304M := by decide +kernel
lemma x304M : zzAvg 4545 3076 [7] (-1) u3 v200M = v304M := by
  unfold u3
  simp only [ogApp,e304Mx0,e304M]
lemma h304M : (v200M:ℤ) * packLarge (2^4545) 3076 [7].toFinset t3 (-1) ≡ (v304M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu3 x304M
def v305Px0 : ℕ := eval% zzAvg 4545 3076 [3,7] 1 u3x0 v201P
lemma e305Px0 : zzAvg 4545 3076 [3,7] 1 u3x0 v201P = v305Px0 := by decide +kernel
def v305P : ℕ := eval% zzAvg 4545 3076 [3,7] 1 u3x1 v305Px0
lemma e305P : zzAvg 4545 3076 [3,7] 1 u3x1 v305Px0 = v305P := by decide +kernel
lemma x305P : zzAvg 4545 3076 [3,7] 1 u3 v201P = v305P := by
  unfold u3
  simp only [ogApp,e305Px0,e305P]
lemma h305P : (v201P:ℤ) * packLarge (2^4545) 3076 [3,7].toFinset t3 1 ≡ (v305P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu3 x305P
def v305Mx0 : ℕ := eval% zzAvg 4545 3076 [3,7] (-1) u3x0 v201M
lemma e305Mx0 : zzAvg 4545 3076 [3,7] (-1) u3x0 v201M = v305Mx0 := by decide +kernel
def v305M : ℕ := eval% zzAvg 4545 3076 [3,7] (-1) u3x1 v305Mx0
lemma e305M : zzAvg 4545 3076 [3,7] (-1) u3x1 v305Mx0 = v305M := by decide +kernel
lemma x305M : zzAvg 4545 3076 [3,7] (-1) u3 v201M = v305M := by
  unfold u3
  simp only [ogApp,e305Mx0,e305M]
lemma h305M : (v201M:ℤ) * packLarge (2^4545) 3076 [3,7].toFinset t3 (-1) ≡ (v305M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu3 x305M
def v306Px0 : ℕ := eval% zzAvg 4545 3076 [5,7] 1 u3x0 v202P
lemma e306Px0 : zzAvg 4545 3076 [5,7] 1 u3x0 v202P = v306Px0 := by decide +kernel
def v306P : ℕ := eval% zzAvg 4545 3076 [5,7] 1 u3x1 v306Px0
lemma e306P : zzAvg 4545 3076 [5,7] 1 u3x1 v306Px0 = v306P := by decide +kernel
lemma x306P : zzAvg 4545 3076 [5,7] 1 u3 v202P = v306P := by
  unfold u3
  simp only [ogApp,e306Px0,e306P]
lemma h306P : (v202P:ℤ) * packLarge (2^4545) 3076 [5,7].toFinset t3 1 ≡ (v306P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu3 x306P
def v306Mx0 : ℕ := eval% zzAvg 4545 3076 [5,7] (-1) u3x0 v202M
lemma e306Mx0 : zzAvg 4545 3076 [5,7] (-1) u3x0 v202M = v306Mx0 := by decide +kernel
def v306M : ℕ := eval% zzAvg 4545 3076 [5,7] (-1) u3x1 v306Mx0
lemma e306M : zzAvg 4545 3076 [5,7] (-1) u3x1 v306Mx0 = v306M := by decide +kernel
lemma x306M : zzAvg 4545 3076 [5,7] (-1) u3 v202M = v306M := by
  unfold u3
  simp only [ogApp,e306Mx0,e306M]
lemma h306M : (v202M:ℤ) * packLarge (2^4545) 3076 [5,7].toFinset t3 (-1) ≡ (v306M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu3 x306M
def v307Px0 : ℕ := eval% zzAvg 4545 3076 [3,5,7] 1 u3x0 v203P
lemma e307Px0 : zzAvg 4545 3076 [3,5,7] 1 u3x0 v203P = v307Px0 := by decide +kernel
def v307P : ℕ := eval% zzAvg 4545 3076 [3,5,7] 1 u3x1 v307Px0
lemma e307P : zzAvg 4545 3076 [3,5,7] 1 u3x1 v307Px0 = v307P := by decide +kernel
lemma x307P : zzAvg 4545 3076 [3,5,7] 1 u3 v203P = v307P := by
  unfold u3
  simp only [ogApp,e307Px0,e307P]
lemma h307P : (v203P:ℤ) * packLarge (2^4545) 3076 [3,5,7].toFinset t3 1 ≡ (v307P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu3 x307P
def v307Mx0 : ℕ := eval% zzAvg 4545 3076 [3,5,7] (-1) u3x0 v203M
lemma e307Mx0 : zzAvg 4545 3076 [3,5,7] (-1) u3x0 v203M = v307Mx0 := by decide +kernel
def v307M : ℕ := eval% zzAvg 4545 3076 [3,5,7] (-1) u3x1 v307Mx0
lemma e307M : zzAvg 4545 3076 [3,5,7] (-1) u3x1 v307Mx0 = v307M := by decide +kernel
lemma x307M : zzAvg 4545 3076 [3,5,7] (-1) u3 v203M = v307M := by
  unfold u3
  simp only [ogApp,e307Mx0,e307M]
lemma h307M : (v203M:ℤ) * packLarge (2^4545) 3076 [3,5,7].toFinset t3 (-1) ≡ (v307M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu3 x307M
def t4 := outerBand 3076 outer3076 11 13
def u4x0 : List ℕ := [239,241,251,257,263,269,271,277]
def u4 := u4x0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
lemma hu4 : u4.Nodup ∧ u4.toFinset = t4 ∧ ∀ p ∈ t4, Nat.Prime p := by
  refine ⟨?_,?_,fun p h => outer3076_prime p (Finset.mem_filter.mp h).1⟩ <;> decide +kernel
def v400P : ℕ := eval% zzAvg 4545 3076 [] 1 u4x0 v300P
lemma e400P : zzAvg 4545 3076 [] 1 u4x0 v300P = v400P := by decide +kernel
lemma h400P : (v300P:ℤ) * packLarge (2^4545) 3076 [].toFinset t4 1 ≡ (v400P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e400P
def v400M : ℕ := eval% zzAvg 4545 3076 [] (-1) u4x0 v300M
lemma e400M : zzAvg 4545 3076 [] (-1) u4x0 v300M = v400M := by decide +kernel
lemma h400M : (v300M:ℤ) * packLarge (2^4545) 3076 [].toFinset t4 (-1) ≡ (v400M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e400M
def v401P : ℕ := eval% zzAvg 4545 3076 [3] 1 u4x0 v301P
lemma e401P : zzAvg 4545 3076 [3] 1 u4x0 v301P = v401P := by decide +kernel
lemma h401P : (v301P:ℤ) * packLarge (2^4545) 3076 [3].toFinset t4 1 ≡ (v401P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e401P
def v401M : ℕ := eval% zzAvg 4545 3076 [3] (-1) u4x0 v301M
lemma e401M : zzAvg 4545 3076 [3] (-1) u4x0 v301M = v401M := by decide +kernel
lemma h401M : (v301M:ℤ) * packLarge (2^4545) 3076 [3].toFinset t4 (-1) ≡ (v401M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e401M
def v402P : ℕ := eval% zzAvg 4545 3076 [5] 1 u4x0 v302P
lemma e402P : zzAvg 4545 3076 [5] 1 u4x0 v302P = v402P := by decide +kernel
lemma h402P : (v302P:ℤ) * packLarge (2^4545) 3076 [5].toFinset t4 1 ≡ (v402P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e402P
def v402M : ℕ := eval% zzAvg 4545 3076 [5] (-1) u4x0 v302M
lemma e402M : zzAvg 4545 3076 [5] (-1) u4x0 v302M = v402M := by decide +kernel
lemma h402M : (v302M:ℤ) * packLarge (2^4545) 3076 [5].toFinset t4 (-1) ≡ (v402M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e402M
def v403P : ℕ := eval% zzAvg 4545 3076 [3,5] 1 u4x0 v303P
lemma e403P : zzAvg 4545 3076 [3,5] 1 u4x0 v303P = v403P := by decide +kernel
lemma h403P : (v303P:ℤ) * packLarge (2^4545) 3076 [3,5].toFinset t4 1 ≡ (v403P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e403P
def v403M : ℕ := eval% zzAvg 4545 3076 [3,5] (-1) u4x0 v303M
lemma e403M : zzAvg 4545 3076 [3,5] (-1) u4x0 v303M = v403M := by decide +kernel
lemma h403M : (v303M:ℤ) * packLarge (2^4545) 3076 [3,5].toFinset t4 (-1) ≡ (v403M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e403M
def v404P : ℕ := eval% zzAvg 4545 3076 [7] 1 u4x0 v304P
lemma e404P : zzAvg 4545 3076 [7] 1 u4x0 v304P = v404P := by decide +kernel
lemma h404P : (v304P:ℤ) * packLarge (2^4545) 3076 [7].toFinset t4 1 ≡ (v404P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e404P
def v404M : ℕ := eval% zzAvg 4545 3076 [7] (-1) u4x0 v304M
lemma e404M : zzAvg 4545 3076 [7] (-1) u4x0 v304M = v404M := by decide +kernel
lemma h404M : (v304M:ℤ) * packLarge (2^4545) 3076 [7].toFinset t4 (-1) ≡ (v404M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e404M
def v405P : ℕ := eval% zzAvg 4545 3076 [3,7] 1 u4x0 v305P
lemma e405P : zzAvg 4545 3076 [3,7] 1 u4x0 v305P = v405P := by decide +kernel
lemma h405P : (v305P:ℤ) * packLarge (2^4545) 3076 [3,7].toFinset t4 1 ≡ (v405P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e405P
def v405M : ℕ := eval% zzAvg 4545 3076 [3,7] (-1) u4x0 v305M
lemma e405M : zzAvg 4545 3076 [3,7] (-1) u4x0 v305M = v405M := by decide +kernel
lemma h405M : (v305M:ℤ) * packLarge (2^4545) 3076 [3,7].toFinset t4 (-1) ≡ (v405M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e405M
def v406P : ℕ := eval% zzAvg 4545 3076 [5,7] 1 u4x0 v306P
lemma e406P : zzAvg 4545 3076 [5,7] 1 u4x0 v306P = v406P := by decide +kernel
lemma h406P : (v306P:ℤ) * packLarge (2^4545) 3076 [5,7].toFinset t4 1 ≡ (v406P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e406P
def v406M : ℕ := eval% zzAvg 4545 3076 [5,7] (-1) u4x0 v306M
lemma e406M : zzAvg 4545 3076 [5,7] (-1) u4x0 v306M = v406M := by decide +kernel
lemma h406M : (v306M:ℤ) * packLarge (2^4545) 3076 [5,7].toFinset t4 (-1) ≡ (v406M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e406M
def v407P : ℕ := eval% zzAvg 4545 3076 [3,5,7] 1 u4x0 v307P
lemma e407P : zzAvg 4545 3076 [3,5,7] 1 u4x0 v307P = v407P := by decide +kernel
lemma h407P : (v307P:ℤ) * packLarge (2^4545) 3076 [3,5,7].toFinset t4 1 ≡ (v407P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e407P
def v407M : ℕ := eval% zzAvg 4545 3076 [3,5,7] (-1) u4x0 v307M
lemma e407M : zzAvg 4545 3076 [3,5,7] (-1) u4x0 v307M = v407M := by decide +kernel
lemma h407M : (v307M:ℤ) * packLarge (2^4545) 3076 [3,5,7].toFinset t4 (-1) ≡ (v407M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e407M
def v408P : ℕ := eval% zzAvg 4545 3076 [11] 1 u4x0 v300P
lemma e408P : zzAvg 4545 3076 [11] 1 u4x0 v300P = v408P := by decide +kernel
lemma h408P : (v300P:ℤ) * packLarge (2^4545) 3076 [11].toFinset t4 1 ≡ (v408P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e408P
def v408M : ℕ := eval% zzAvg 4545 3076 [11] (-1) u4x0 v300M
lemma e408M : zzAvg 4545 3076 [11] (-1) u4x0 v300M = v408M := by decide +kernel
lemma h408M : (v300M:ℤ) * packLarge (2^4545) 3076 [11].toFinset t4 (-1) ≡ (v408M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e408M
def v409P : ℕ := eval% zzAvg 4545 3076 [3,11] 1 u4x0 v301P
lemma e409P : zzAvg 4545 3076 [3,11] 1 u4x0 v301P = v409P := by decide +kernel
lemma h409P : (v301P:ℤ) * packLarge (2^4545) 3076 [3,11].toFinset t4 1 ≡ (v409P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e409P
def v409M : ℕ := eval% zzAvg 4545 3076 [3,11] (-1) u4x0 v301M
lemma e409M : zzAvg 4545 3076 [3,11] (-1) u4x0 v301M = v409M := by decide +kernel
lemma h409M : (v301M:ℤ) * packLarge (2^4545) 3076 [3,11].toFinset t4 (-1) ≡ (v409M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e409M
def v410P : ℕ := eval% zzAvg 4545 3076 [5,11] 1 u4x0 v302P
lemma e410P : zzAvg 4545 3076 [5,11] 1 u4x0 v302P = v410P := by decide +kernel
lemma h410P : (v302P:ℤ) * packLarge (2^4545) 3076 [5,11].toFinset t4 1 ≡ (v410P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e410P
def v410M : ℕ := eval% zzAvg 4545 3076 [5,11] (-1) u4x0 v302M
lemma e410M : zzAvg 4545 3076 [5,11] (-1) u4x0 v302M = v410M := by decide +kernel
lemma h410M : (v302M:ℤ) * packLarge (2^4545) 3076 [5,11].toFinset t4 (-1) ≡ (v410M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e410M
def v411P : ℕ := eval% zzAvg 4545 3076 [3,5,11] 1 u4x0 v303P
lemma e411P : zzAvg 4545 3076 [3,5,11] 1 u4x0 v303P = v411P := by decide +kernel
lemma h411P : (v303P:ℤ) * packLarge (2^4545) 3076 [3,5,11].toFinset t4 1 ≡ (v411P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e411P
def v411M : ℕ := eval% zzAvg 4545 3076 [3,5,11] (-1) u4x0 v303M
lemma e411M : zzAvg 4545 3076 [3,5,11] (-1) u4x0 v303M = v411M := by decide +kernel
lemma h411M : (v303M:ℤ) * packLarge (2^4545) 3076 [3,5,11].toFinset t4 (-1) ≡ (v411M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e411M
def v412P : ℕ := eval% zzAvg 4545 3076 [7,11] 1 u4x0 v304P
lemma e412P : zzAvg 4545 3076 [7,11] 1 u4x0 v304P = v412P := by decide +kernel
lemma h412P : (v304P:ℤ) * packLarge (2^4545) 3076 [7,11].toFinset t4 1 ≡ (v412P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e412P
def v412M : ℕ := eval% zzAvg 4545 3076 [7,11] (-1) u4x0 v304M
lemma e412M : zzAvg 4545 3076 [7,11] (-1) u4x0 v304M = v412M := by decide +kernel
lemma h412M : (v304M:ℤ) * packLarge (2^4545) 3076 [7,11].toFinset t4 (-1) ≡ (v412M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e412M
def v413P : ℕ := eval% zzAvg 4545 3076 [3,7,11] 1 u4x0 v305P
lemma e413P : zzAvg 4545 3076 [3,7,11] 1 u4x0 v305P = v413P := by decide +kernel
lemma h413P : (v305P:ℤ) * packLarge (2^4545) 3076 [3,7,11].toFinset t4 1 ≡ (v413P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e413P
def v413M : ℕ := eval% zzAvg 4545 3076 [3,7,11] (-1) u4x0 v305M
lemma e413M : zzAvg 4545 3076 [3,7,11] (-1) u4x0 v305M = v413M := by decide +kernel
lemma h413M : (v305M:ℤ) * packLarge (2^4545) 3076 [3,7,11].toFinset t4 (-1) ≡ (v413M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e413M
def v414P : ℕ := eval% zzAvg 4545 3076 [5,7,11] 1 u4x0 v306P
lemma e414P : zzAvg 4545 3076 [5,7,11] 1 u4x0 v306P = v414P := by decide +kernel
lemma h414P : (v306P:ℤ) * packLarge (2^4545) 3076 [5,7,11].toFinset t4 1 ≡ (v414P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e414P
def v414M : ℕ := eval% zzAvg 4545 3076 [5,7,11] (-1) u4x0 v306M
lemma e414M : zzAvg 4545 3076 [5,7,11] (-1) u4x0 v306M = v414M := by decide +kernel
lemma h414M : (v306M:ℤ) * packLarge (2^4545) 3076 [5,7,11].toFinset t4 (-1) ≡ (v414M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e414M
def v415P : ℕ := eval% zzAvg 4545 3076 [3,5,7,11] 1 u4x0 v307P
lemma e415P : zzAvg 4545 3076 [3,5,7,11] 1 u4x0 v307P = v415P := by decide +kernel
lemma h415P : (v307P:ℤ) * packLarge (2^4545) 3076 [3,5,7,11].toFinset t4 1 ≡ (v415P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e415P
def v415M : ℕ := eval% zzAvg 4545 3076 [3,5,7,11] (-1) u4x0 v307M
lemma e415M : zzAvg 4545 3076 [3,5,7,11] (-1) u4x0 v307M = v415M := by decide +kernel
lemma h415M : (v307M:ℤ) * packLarge (2^4545) 3076 [3,5,7,11].toFinset t4 (-1) ≡ (v415M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu4 e415M
def t5 := outerBand 3076 outer3076 13 17
def u5x0 : List ℕ := [181,191,193,197,199,211,223,227,229,233]
def u5 := u5x0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
lemma hu5 : u5.Nodup ∧ u5.toFinset = t5 ∧ ∀ p ∈ t5, Nat.Prime p := by
  refine ⟨?_,?_,fun p h => outer3076_prime p (Finset.mem_filter.mp h).1⟩ <;> decide +kernel
def v500P : ℕ := eval% zzAvg 4545 3076 [] 1 u5x0 v400P
lemma e500P : zzAvg 4545 3076 [] 1 u5x0 v400P = v500P := by decide +kernel
lemma h500P : (v400P:ℤ) * packLarge (2^4545) 3076 [].toFinset t5 1 ≡ (v500P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e500P
def v500M : ℕ := eval% zzAvg 4545 3076 [] (-1) u5x0 v400M
lemma e500M : zzAvg 4545 3076 [] (-1) u5x0 v400M = v500M := by decide +kernel
lemma h500M : (v400M:ℤ) * packLarge (2^4545) 3076 [].toFinset t5 (-1) ≡ (v500M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e500M
def v501P : ℕ := eval% zzAvg 4545 3076 [3] 1 u5x0 v401P
lemma e501P : zzAvg 4545 3076 [3] 1 u5x0 v401P = v501P := by decide +kernel
lemma h501P : (v401P:ℤ) * packLarge (2^4545) 3076 [3].toFinset t5 1 ≡ (v501P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e501P
def v501M : ℕ := eval% zzAvg 4545 3076 [3] (-1) u5x0 v401M
lemma e501M : zzAvg 4545 3076 [3] (-1) u5x0 v401M = v501M := by decide +kernel
lemma h501M : (v401M:ℤ) * packLarge (2^4545) 3076 [3].toFinset t5 (-1) ≡ (v501M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e501M
def v502P : ℕ := eval% zzAvg 4545 3076 [5] 1 u5x0 v402P
lemma e502P : zzAvg 4545 3076 [5] 1 u5x0 v402P = v502P := by decide +kernel
lemma h502P : (v402P:ℤ) * packLarge (2^4545) 3076 [5].toFinset t5 1 ≡ (v502P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e502P
def v502M : ℕ := eval% zzAvg 4545 3076 [5] (-1) u5x0 v402M
lemma e502M : zzAvg 4545 3076 [5] (-1) u5x0 v402M = v502M := by decide +kernel
lemma h502M : (v402M:ℤ) * packLarge (2^4545) 3076 [5].toFinset t5 (-1) ≡ (v502M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e502M
def v503P : ℕ := eval% zzAvg 4545 3076 [3,5] 1 u5x0 v403P
lemma e503P : zzAvg 4545 3076 [3,5] 1 u5x0 v403P = v503P := by decide +kernel
lemma h503P : (v403P:ℤ) * packLarge (2^4545) 3076 [3,5].toFinset t5 1 ≡ (v503P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e503P
def v503M : ℕ := eval% zzAvg 4545 3076 [3,5] (-1) u5x0 v403M
lemma e503M : zzAvg 4545 3076 [3,5] (-1) u5x0 v403M = v503M := by decide +kernel
lemma h503M : (v403M:ℤ) * packLarge (2^4545) 3076 [3,5].toFinset t5 (-1) ≡ (v503M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e503M
def v504P : ℕ := eval% zzAvg 4545 3076 [7] 1 u5x0 v404P
lemma e504P : zzAvg 4545 3076 [7] 1 u5x0 v404P = v504P := by decide +kernel
lemma h504P : (v404P:ℤ) * packLarge (2^4545) 3076 [7].toFinset t5 1 ≡ (v504P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e504P
def v504M : ℕ := eval% zzAvg 4545 3076 [7] (-1) u5x0 v404M
lemma e504M : zzAvg 4545 3076 [7] (-1) u5x0 v404M = v504M := by decide +kernel
lemma h504M : (v404M:ℤ) * packLarge (2^4545) 3076 [7].toFinset t5 (-1) ≡ (v504M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e504M
def v505P : ℕ := eval% zzAvg 4545 3076 [3,7] 1 u5x0 v405P
lemma e505P : zzAvg 4545 3076 [3,7] 1 u5x0 v405P = v505P := by decide +kernel
lemma h505P : (v405P:ℤ) * packLarge (2^4545) 3076 [3,7].toFinset t5 1 ≡ (v505P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e505P
def v505M : ℕ := eval% zzAvg 4545 3076 [3,7] (-1) u5x0 v405M
lemma e505M : zzAvg 4545 3076 [3,7] (-1) u5x0 v405M = v505M := by decide +kernel
lemma h505M : (v405M:ℤ) * packLarge (2^4545) 3076 [3,7].toFinset t5 (-1) ≡ (v505M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e505M
def v506P : ℕ := eval% zzAvg 4545 3076 [5,7] 1 u5x0 v406P
lemma e506P : zzAvg 4545 3076 [5,7] 1 u5x0 v406P = v506P := by decide +kernel
lemma h506P : (v406P:ℤ) * packLarge (2^4545) 3076 [5,7].toFinset t5 1 ≡ (v506P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e506P
def v506M : ℕ := eval% zzAvg 4545 3076 [5,7] (-1) u5x0 v406M
lemma e506M : zzAvg 4545 3076 [5,7] (-1) u5x0 v406M = v506M := by decide +kernel
lemma h506M : (v406M:ℤ) * packLarge (2^4545) 3076 [5,7].toFinset t5 (-1) ≡ (v506M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e506M
def v507P : ℕ := eval% zzAvg 4545 3076 [3,5,7] 1 u5x0 v407P
lemma e507P : zzAvg 4545 3076 [3,5,7] 1 u5x0 v407P = v507P := by decide +kernel
lemma h507P : (v407P:ℤ) * packLarge (2^4545) 3076 [3,5,7].toFinset t5 1 ≡ (v507P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e507P
def v507M : ℕ := eval% zzAvg 4545 3076 [3,5,7] (-1) u5x0 v407M
lemma e507M : zzAvg 4545 3076 [3,5,7] (-1) u5x0 v407M = v507M := by decide +kernel
lemma h507M : (v407M:ℤ) * packLarge (2^4545) 3076 [3,5,7].toFinset t5 (-1) ≡ (v507M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e507M
def v508P : ℕ := eval% zzAvg 4545 3076 [11] 1 u5x0 v408P
lemma e508P : zzAvg 4545 3076 [11] 1 u5x0 v408P = v508P := by decide +kernel
lemma h508P : (v408P:ℤ) * packLarge (2^4545) 3076 [11].toFinset t5 1 ≡ (v508P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e508P
def v508M : ℕ := eval% zzAvg 4545 3076 [11] (-1) u5x0 v408M
lemma e508M : zzAvg 4545 3076 [11] (-1) u5x0 v408M = v508M := by decide +kernel
lemma h508M : (v408M:ℤ) * packLarge (2^4545) 3076 [11].toFinset t5 (-1) ≡ (v508M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e508M
def v509P : ℕ := eval% zzAvg 4545 3076 [3,11] 1 u5x0 v409P
lemma e509P : zzAvg 4545 3076 [3,11] 1 u5x0 v409P = v509P := by decide +kernel
lemma h509P : (v409P:ℤ) * packLarge (2^4545) 3076 [3,11].toFinset t5 1 ≡ (v509P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e509P
def v509M : ℕ := eval% zzAvg 4545 3076 [3,11] (-1) u5x0 v409M
lemma e509M : zzAvg 4545 3076 [3,11] (-1) u5x0 v409M = v509M := by decide +kernel
lemma h509M : (v409M:ℤ) * packLarge (2^4545) 3076 [3,11].toFinset t5 (-1) ≡ (v509M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e509M
def v510P : ℕ := eval% zzAvg 4545 3076 [5,11] 1 u5x0 v410P
lemma e510P : zzAvg 4545 3076 [5,11] 1 u5x0 v410P = v510P := by decide +kernel
lemma h510P : (v410P:ℤ) * packLarge (2^4545) 3076 [5,11].toFinset t5 1 ≡ (v510P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e510P
def v510M : ℕ := eval% zzAvg 4545 3076 [5,11] (-1) u5x0 v410M
lemma e510M : zzAvg 4545 3076 [5,11] (-1) u5x0 v410M = v510M := by decide +kernel
lemma h510M : (v410M:ℤ) * packLarge (2^4545) 3076 [5,11].toFinset t5 (-1) ≡ (v510M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e510M
def v511P : ℕ := eval% zzAvg 4545 3076 [3,5,11] 1 u5x0 v411P
lemma e511P : zzAvg 4545 3076 [3,5,11] 1 u5x0 v411P = v511P := by decide +kernel
lemma h511P : (v411P:ℤ) * packLarge (2^4545) 3076 [3,5,11].toFinset t5 1 ≡ (v511P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e511P
def v511M : ℕ := eval% zzAvg 4545 3076 [3,5,11] (-1) u5x0 v411M
lemma e511M : zzAvg 4545 3076 [3,5,11] (-1) u5x0 v411M = v511M := by decide +kernel
lemma h511M : (v411M:ℤ) * packLarge (2^4545) 3076 [3,5,11].toFinset t5 (-1) ≡ (v511M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e511M
def v512P : ℕ := eval% zzAvg 4545 3076 [7,11] 1 u5x0 v412P
lemma e512P : zzAvg 4545 3076 [7,11] 1 u5x0 v412P = v512P := by decide +kernel
lemma h512P : (v412P:ℤ) * packLarge (2^4545) 3076 [7,11].toFinset t5 1 ≡ (v512P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e512P
def v512M : ℕ := eval% zzAvg 4545 3076 [7,11] (-1) u5x0 v412M
lemma e512M : zzAvg 4545 3076 [7,11] (-1) u5x0 v412M = v512M := by decide +kernel
lemma h512M : (v412M:ℤ) * packLarge (2^4545) 3076 [7,11].toFinset t5 (-1) ≡ (v512M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e512M
def v513P : ℕ := eval% zzAvg 4545 3076 [3,7,11] 1 u5x0 v413P
lemma e513P : zzAvg 4545 3076 [3,7,11] 1 u5x0 v413P = v513P := by decide +kernel
lemma h513P : (v413P:ℤ) * packLarge (2^4545) 3076 [3,7,11].toFinset t5 1 ≡ (v513P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e513P
def v513M : ℕ := eval% zzAvg 4545 3076 [3,7,11] (-1) u5x0 v413M
lemma e513M : zzAvg 4545 3076 [3,7,11] (-1) u5x0 v413M = v513M := by decide +kernel
lemma h513M : (v413M:ℤ) * packLarge (2^4545) 3076 [3,7,11].toFinset t5 (-1) ≡ (v513M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e513M
def v514P : ℕ := eval% zzAvg 4545 3076 [5,7,11] 1 u5x0 v414P
lemma e514P : zzAvg 4545 3076 [5,7,11] 1 u5x0 v414P = v514P := by decide +kernel
lemma h514P : (v414P:ℤ) * packLarge (2^4545) 3076 [5,7,11].toFinset t5 1 ≡ (v514P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e514P
def v514M : ℕ := eval% zzAvg 4545 3076 [5,7,11] (-1) u5x0 v414M
lemma e514M : zzAvg 4545 3076 [5,7,11] (-1) u5x0 v414M = v514M := by decide +kernel
lemma h514M : (v414M:ℤ) * packLarge (2^4545) 3076 [5,7,11].toFinset t5 (-1) ≡ (v514M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e514M
def v515P : ℕ := eval% zzAvg 4545 3076 [3,5,7,11] 1 u5x0 v415P
lemma e515P : zzAvg 4545 3076 [3,5,7,11] 1 u5x0 v415P = v515P := by decide +kernel
lemma h515P : (v415P:ℤ) * packLarge (2^4545) 3076 [3,5,7,11].toFinset t5 1 ≡ (v515P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e515P
def v515M : ℕ := eval% zzAvg 4545 3076 [3,5,7,11] (-1) u5x0 v415M
lemma e515M : zzAvg 4545 3076 [3,5,7,11] (-1) u5x0 v415M = v515M := by decide +kernel
lemma h515M : (v415M:ℤ) * packLarge (2^4545) 3076 [3,5,7,11].toFinset t5 (-1) ≡ (v515M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e515M
def v516P : ℕ := eval% zzAvg 4545 3076 [13] 1 u5x0 v400P
lemma e516P : zzAvg 4545 3076 [13] 1 u5x0 v400P = v516P := by decide +kernel
lemma h516P : (v400P:ℤ) * packLarge (2^4545) 3076 [13].toFinset t5 1 ≡ (v516P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e516P
def v516M : ℕ := eval% zzAvg 4545 3076 [13] (-1) u5x0 v400M
lemma e516M : zzAvg 4545 3076 [13] (-1) u5x0 v400M = v516M := by decide +kernel
lemma h516M : (v400M:ℤ) * packLarge (2^4545) 3076 [13].toFinset t5 (-1) ≡ (v516M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e516M
def v517P : ℕ := eval% zzAvg 4545 3076 [3,13] 1 u5x0 v401P
lemma e517P : zzAvg 4545 3076 [3,13] 1 u5x0 v401P = v517P := by decide +kernel
lemma h517P : (v401P:ℤ) * packLarge (2^4545) 3076 [3,13].toFinset t5 1 ≡ (v517P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e517P
def v517M : ℕ := eval% zzAvg 4545 3076 [3,13] (-1) u5x0 v401M
lemma e517M : zzAvg 4545 3076 [3,13] (-1) u5x0 v401M = v517M := by decide +kernel
lemma h517M : (v401M:ℤ) * packLarge (2^4545) 3076 [3,13].toFinset t5 (-1) ≡ (v517M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e517M
def v518P : ℕ := eval% zzAvg 4545 3076 [5,13] 1 u5x0 v402P
lemma e518P : zzAvg 4545 3076 [5,13] 1 u5x0 v402P = v518P := by decide +kernel
lemma h518P : (v402P:ℤ) * packLarge (2^4545) 3076 [5,13].toFinset t5 1 ≡ (v518P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e518P
def v518M : ℕ := eval% zzAvg 4545 3076 [5,13] (-1) u5x0 v402M
lemma e518M : zzAvg 4545 3076 [5,13] (-1) u5x0 v402M = v518M := by decide +kernel
lemma h518M : (v402M:ℤ) * packLarge (2^4545) 3076 [5,13].toFinset t5 (-1) ≡ (v518M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e518M
def v519P : ℕ := eval% zzAvg 4545 3076 [3,5,13] 1 u5x0 v403P
lemma e519P : zzAvg 4545 3076 [3,5,13] 1 u5x0 v403P = v519P := by decide +kernel
lemma h519P : (v403P:ℤ) * packLarge (2^4545) 3076 [3,5,13].toFinset t5 1 ≡ (v519P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e519P
def v519M : ℕ := eval% zzAvg 4545 3076 [3,5,13] (-1) u5x0 v403M
lemma e519M : zzAvg 4545 3076 [3,5,13] (-1) u5x0 v403M = v519M := by decide +kernel
lemma h519M : (v403M:ℤ) * packLarge (2^4545) 3076 [3,5,13].toFinset t5 (-1) ≡ (v519M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e519M
def v520P : ℕ := eval% zzAvg 4545 3076 [7,13] 1 u5x0 v404P
lemma e520P : zzAvg 4545 3076 [7,13] 1 u5x0 v404P = v520P := by decide +kernel
lemma h520P : (v404P:ℤ) * packLarge (2^4545) 3076 [7,13].toFinset t5 1 ≡ (v520P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e520P
def v520M : ℕ := eval% zzAvg 4545 3076 [7,13] (-1) u5x0 v404M
lemma e520M : zzAvg 4545 3076 [7,13] (-1) u5x0 v404M = v520M := by decide +kernel
lemma h520M : (v404M:ℤ) * packLarge (2^4545) 3076 [7,13].toFinset t5 (-1) ≡ (v520M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e520M
def v521P : ℕ := eval% zzAvg 4545 3076 [3,7,13] 1 u5x0 v405P
lemma e521P : zzAvg 4545 3076 [3,7,13] 1 u5x0 v405P = v521P := by decide +kernel
lemma h521P : (v405P:ℤ) * packLarge (2^4545) 3076 [3,7,13].toFinset t5 1 ≡ (v521P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e521P
def v521M : ℕ := eval% zzAvg 4545 3076 [3,7,13] (-1) u5x0 v405M
lemma e521M : zzAvg 4545 3076 [3,7,13] (-1) u5x0 v405M = v521M := by decide +kernel
lemma h521M : (v405M:ℤ) * packLarge (2^4545) 3076 [3,7,13].toFinset t5 (-1) ≡ (v521M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e521M
def v522P : ℕ := eval% zzAvg 4545 3076 [5,7,13] 1 u5x0 v406P
lemma e522P : zzAvg 4545 3076 [5,7,13] 1 u5x0 v406P = v522P := by decide +kernel
lemma h522P : (v406P:ℤ) * packLarge (2^4545) 3076 [5,7,13].toFinset t5 1 ≡ (v522P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e522P
def v522M : ℕ := eval% zzAvg 4545 3076 [5,7,13] (-1) u5x0 v406M
lemma e522M : zzAvg 4545 3076 [5,7,13] (-1) u5x0 v406M = v522M := by decide +kernel
lemma h522M : (v406M:ℤ) * packLarge (2^4545) 3076 [5,7,13].toFinset t5 (-1) ≡ (v522M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e522M
def v523P : ℕ := eval% zzAvg 4545 3076 [3,5,7,13] 1 u5x0 v407P
lemma e523P : zzAvg 4545 3076 [3,5,7,13] 1 u5x0 v407P = v523P := by decide +kernel
lemma h523P : (v407P:ℤ) * packLarge (2^4545) 3076 [3,5,7,13].toFinset t5 1 ≡ (v523P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e523P
def v523M : ℕ := eval% zzAvg 4545 3076 [3,5,7,13] (-1) u5x0 v407M
lemma e523M : zzAvg 4545 3076 [3,5,7,13] (-1) u5x0 v407M = v523M := by decide +kernel
lemma h523M : (v407M:ℤ) * packLarge (2^4545) 3076 [3,5,7,13].toFinset t5 (-1) ≡ (v523M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e523M
def v524P : ℕ := eval% zzAvg 4545 3076 [11,13] 1 u5x0 v408P
lemma e524P : zzAvg 4545 3076 [11,13] 1 u5x0 v408P = v524P := by decide +kernel
lemma h524P : (v408P:ℤ) * packLarge (2^4545) 3076 [11,13].toFinset t5 1 ≡ (v524P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e524P
def v524M : ℕ := eval% zzAvg 4545 3076 [11,13] (-1) u5x0 v408M
lemma e524M : zzAvg 4545 3076 [11,13] (-1) u5x0 v408M = v524M := by decide +kernel
lemma h524M : (v408M:ℤ) * packLarge (2^4545) 3076 [11,13].toFinset t5 (-1) ≡ (v524M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e524M
def v525P : ℕ := eval% zzAvg 4545 3076 [3,11,13] 1 u5x0 v409P
lemma e525P : zzAvg 4545 3076 [3,11,13] 1 u5x0 v409P = v525P := by decide +kernel
lemma h525P : (v409P:ℤ) * packLarge (2^4545) 3076 [3,11,13].toFinset t5 1 ≡ (v525P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e525P
def v525M : ℕ := eval% zzAvg 4545 3076 [3,11,13] (-1) u5x0 v409M
lemma e525M : zzAvg 4545 3076 [3,11,13] (-1) u5x0 v409M = v525M := by decide +kernel
lemma h525M : (v409M:ℤ) * packLarge (2^4545) 3076 [3,11,13].toFinset t5 (-1) ≡ (v525M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e525M
def v526P : ℕ := eval% zzAvg 4545 3076 [5,11,13] 1 u5x0 v410P
lemma e526P : zzAvg 4545 3076 [5,11,13] 1 u5x0 v410P = v526P := by decide +kernel
lemma h526P : (v410P:ℤ) * packLarge (2^4545) 3076 [5,11,13].toFinset t5 1 ≡ (v526P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e526P
def v526M : ℕ := eval% zzAvg 4545 3076 [5,11,13] (-1) u5x0 v410M
lemma e526M : zzAvg 4545 3076 [5,11,13] (-1) u5x0 v410M = v526M := by decide +kernel
lemma h526M : (v410M:ℤ) * packLarge (2^4545) 3076 [5,11,13].toFinset t5 (-1) ≡ (v526M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e526M
def v527P : ℕ := eval% zzAvg 4545 3076 [3,5,11,13] 1 u5x0 v411P
lemma e527P : zzAvg 4545 3076 [3,5,11,13] 1 u5x0 v411P = v527P := by decide +kernel
lemma h527P : (v411P:ℤ) * packLarge (2^4545) 3076 [3,5,11,13].toFinset t5 1 ≡ (v527P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e527P
def v527M : ℕ := eval% zzAvg 4545 3076 [3,5,11,13] (-1) u5x0 v411M
lemma e527M : zzAvg 4545 3076 [3,5,11,13] (-1) u5x0 v411M = v527M := by decide +kernel
lemma h527M : (v411M:ℤ) * packLarge (2^4545) 3076 [3,5,11,13].toFinset t5 (-1) ≡ (v527M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e527M
def v528P : ℕ := eval% zzAvg 4545 3076 [7,11,13] 1 u5x0 v412P
lemma e528P : zzAvg 4545 3076 [7,11,13] 1 u5x0 v412P = v528P := by decide +kernel
lemma h528P : (v412P:ℤ) * packLarge (2^4545) 3076 [7,11,13].toFinset t5 1 ≡ (v528P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e528P
def v528M : ℕ := eval% zzAvg 4545 3076 [7,11,13] (-1) u5x0 v412M
lemma e528M : zzAvg 4545 3076 [7,11,13] (-1) u5x0 v412M = v528M := by decide +kernel
lemma h528M : (v412M:ℤ) * packLarge (2^4545) 3076 [7,11,13].toFinset t5 (-1) ≡ (v528M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e528M
def v529P : ℕ := eval% zzAvg 4545 3076 [3,7,11,13] 1 u5x0 v413P
lemma e529P : zzAvg 4545 3076 [3,7,11,13] 1 u5x0 v413P = v529P := by decide +kernel
lemma h529P : (v413P:ℤ) * packLarge (2^4545) 3076 [3,7,11,13].toFinset t5 1 ≡ (v529P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e529P
def v529M : ℕ := eval% zzAvg 4545 3076 [3,7,11,13] (-1) u5x0 v413M
lemma e529M : zzAvg 4545 3076 [3,7,11,13] (-1) u5x0 v413M = v529M := by decide +kernel
lemma h529M : (v413M:ℤ) * packLarge (2^4545) 3076 [3,7,11,13].toFinset t5 (-1) ≡ (v529M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e529M
def v530P : ℕ := eval% zzAvg 4545 3076 [5,7,11,13] 1 u5x0 v414P
lemma e530P : zzAvg 4545 3076 [5,7,11,13] 1 u5x0 v414P = v530P := by decide +kernel
lemma h530P : (v414P:ℤ) * packLarge (2^4545) 3076 [5,7,11,13].toFinset t5 1 ≡ (v530P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e530P
def v530M : ℕ := eval% zzAvg 4545 3076 [5,7,11,13] (-1) u5x0 v414M
lemma e530M : zzAvg 4545 3076 [5,7,11,13] (-1) u5x0 v414M = v530M := by decide +kernel
lemma h530M : (v414M:ℤ) * packLarge (2^4545) 3076 [5,7,11,13].toFinset t5 (-1) ≡ (v530M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e530M
def v531P : ℕ := eval% zzAvg 4545 3076 [3,5,7,11,13] 1 u5x0 v415P
lemma e531P : zzAvg 4545 3076 [3,5,7,11,13] 1 u5x0 v415P = v531P := by decide +kernel
lemma h531P : (v415P:ℤ) * packLarge (2^4545) 3076 [3,5,7,11,13].toFinset t5 1 ≡ (v531P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e531P
def v531M : ℕ := eval% zzAvg 4545 3076 [3,5,7,11,13] (-1) u5x0 v415M
lemma e531M : zzAvg 4545 3076 [3,5,7,11,13] (-1) u5x0 v415M = v531M := by decide +kernel
lemma h531M : (v415M:ℤ) * packLarge (2^4545) 3076 [3,5,7,11,13].toFinset t5 (-1) ≡ (v531M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu5 e531M
def t6 := outerTail 3076 outer3076 17
def u6x0 : List ℕ := [163,167,173,179]
def u6 := u6x0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
lemma hu6 : u6.Nodup ∧ u6.toFinset = t6 ∧ ∀ p ∈ t6, Nat.Prime p := by
  refine ⟨?_,?_,fun p h => outer3076_prime p (Finset.mem_filter.mp h).1⟩ <;> decide +kernel
noncomputable def v600P : ℕ := eval% zzAvg 4545 3076 [] 1 u6x0 v500P
lemma e600P : zzAvg 4545 3076 [] 1 u6x0 v500P = v600P := by decide +kernel
lemma h600P : (v500P:ℤ) * packLarge (2^4545) 3076 [].toFinset t6 1 ≡ (v600P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e600P
noncomputable def v600M : ℕ := eval% zzAvg 4545 3076 [] (-1) u6x0 v500M
lemma e600M : zzAvg 4545 3076 [] (-1) u6x0 v500M = v600M := by decide +kernel
lemma h600M : (v500M:ℤ) * packLarge (2^4545) 3076 [].toFinset t6 (-1) ≡ (v600M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e600M
noncomputable def v601P : ℕ := eval% zzAvg 4545 3076 [3] 1 u6x0 v501P
lemma e601P : zzAvg 4545 3076 [3] 1 u6x0 v501P = v601P := by decide +kernel
lemma h601P : (v501P:ℤ) * packLarge (2^4545) 3076 [3].toFinset t6 1 ≡ (v601P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e601P
noncomputable def v601M : ℕ := eval% zzAvg 4545 3076 [3] (-1) u6x0 v501M
lemma e601M : zzAvg 4545 3076 [3] (-1) u6x0 v501M = v601M := by decide +kernel
lemma h601M : (v501M:ℤ) * packLarge (2^4545) 3076 [3].toFinset t6 (-1) ≡ (v601M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e601M
noncomputable def v602P : ℕ := eval% zzAvg 4545 3076 [5] 1 u6x0 v502P
lemma e602P : zzAvg 4545 3076 [5] 1 u6x0 v502P = v602P := by decide +kernel
lemma h602P : (v502P:ℤ) * packLarge (2^4545) 3076 [5].toFinset t6 1 ≡ (v602P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e602P
noncomputable def v602M : ℕ := eval% zzAvg 4545 3076 [5] (-1) u6x0 v502M
lemma e602M : zzAvg 4545 3076 [5] (-1) u6x0 v502M = v602M := by decide +kernel
lemma h602M : (v502M:ℤ) * packLarge (2^4545) 3076 [5].toFinset t6 (-1) ≡ (v602M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e602M
noncomputable def v603P : ℕ := eval% zzAvg 4545 3076 [3,5] 1 u6x0 v503P
lemma e603P : zzAvg 4545 3076 [3,5] 1 u6x0 v503P = v603P := by decide +kernel
lemma h603P : (v503P:ℤ) * packLarge (2^4545) 3076 [3,5].toFinset t6 1 ≡ (v603P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e603P
noncomputable def v603M : ℕ := eval% zzAvg 4545 3076 [3,5] (-1) u6x0 v503M
lemma e603M : zzAvg 4545 3076 [3,5] (-1) u6x0 v503M = v603M := by decide +kernel
lemma h603M : (v503M:ℤ) * packLarge (2^4545) 3076 [3,5].toFinset t6 (-1) ≡ (v603M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e603M
noncomputable def v604P : ℕ := eval% zzAvg 4545 3076 [7] 1 u6x0 v504P
lemma e604P : zzAvg 4545 3076 [7] 1 u6x0 v504P = v604P := by decide +kernel
lemma h604P : (v504P:ℤ) * packLarge (2^4545) 3076 [7].toFinset t6 1 ≡ (v604P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e604P
noncomputable def v604M : ℕ := eval% zzAvg 4545 3076 [7] (-1) u6x0 v504M
lemma e604M : zzAvg 4545 3076 [7] (-1) u6x0 v504M = v604M := by decide +kernel
lemma h604M : (v504M:ℤ) * packLarge (2^4545) 3076 [7].toFinset t6 (-1) ≡ (v604M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e604M
noncomputable def v605P : ℕ := eval% zzAvg 4545 3076 [3,7] 1 u6x0 v505P
lemma e605P : zzAvg 4545 3076 [3,7] 1 u6x0 v505P = v605P := by decide +kernel
lemma h605P : (v505P:ℤ) * packLarge (2^4545) 3076 [3,7].toFinset t6 1 ≡ (v605P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e605P
noncomputable def v605M : ℕ := eval% zzAvg 4545 3076 [3,7] (-1) u6x0 v505M
lemma e605M : zzAvg 4545 3076 [3,7] (-1) u6x0 v505M = v605M := by decide +kernel
lemma h605M : (v505M:ℤ) * packLarge (2^4545) 3076 [3,7].toFinset t6 (-1) ≡ (v605M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e605M
noncomputable def v606P : ℕ := eval% zzAvg 4545 3076 [5,7] 1 u6x0 v506P
lemma e606P : zzAvg 4545 3076 [5,7] 1 u6x0 v506P = v606P := by decide +kernel
lemma h606P : (v506P:ℤ) * packLarge (2^4545) 3076 [5,7].toFinset t6 1 ≡ (v606P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e606P
noncomputable def v606M : ℕ := eval% zzAvg 4545 3076 [5,7] (-1) u6x0 v506M
lemma e606M : zzAvg 4545 3076 [5,7] (-1) u6x0 v506M = v606M := by decide +kernel
lemma h606M : (v506M:ℤ) * packLarge (2^4545) 3076 [5,7].toFinset t6 (-1) ≡ (v606M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e606M
noncomputable def v607P : ℕ := eval% zzAvg 4545 3076 [3,5,7] 1 u6x0 v507P
lemma e607P : zzAvg 4545 3076 [3,5,7] 1 u6x0 v507P = v607P := by decide +kernel
lemma h607P : (v507P:ℤ) * packLarge (2^4545) 3076 [3,5,7].toFinset t6 1 ≡ (v607P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e607P
noncomputable def v607M : ℕ := eval% zzAvg 4545 3076 [3,5,7] (-1) u6x0 v507M
lemma e607M : zzAvg 4545 3076 [3,5,7] (-1) u6x0 v507M = v607M := by decide +kernel
lemma h607M : (v507M:ℤ) * packLarge (2^4545) 3076 [3,5,7].toFinset t6 (-1) ≡ (v607M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e607M
noncomputable def v608P : ℕ := eval% zzAvg 4545 3076 [11] 1 u6x0 v508P
lemma e608P : zzAvg 4545 3076 [11] 1 u6x0 v508P = v608P := by decide +kernel
lemma h608P : (v508P:ℤ) * packLarge (2^4545) 3076 [11].toFinset t6 1 ≡ (v608P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e608P
noncomputable def v608M : ℕ := eval% zzAvg 4545 3076 [11] (-1) u6x0 v508M
lemma e608M : zzAvg 4545 3076 [11] (-1) u6x0 v508M = v608M := by decide +kernel
lemma h608M : (v508M:ℤ) * packLarge (2^4545) 3076 [11].toFinset t6 (-1) ≡ (v608M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e608M
noncomputable def v609P : ℕ := eval% zzAvg 4545 3076 [3,11] 1 u6x0 v509P
lemma e609P : zzAvg 4545 3076 [3,11] 1 u6x0 v509P = v609P := by decide +kernel
lemma h609P : (v509P:ℤ) * packLarge (2^4545) 3076 [3,11].toFinset t6 1 ≡ (v609P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e609P
noncomputable def v609M : ℕ := eval% zzAvg 4545 3076 [3,11] (-1) u6x0 v509M
lemma e609M : zzAvg 4545 3076 [3,11] (-1) u6x0 v509M = v609M := by decide +kernel
lemma h609M : (v509M:ℤ) * packLarge (2^4545) 3076 [3,11].toFinset t6 (-1) ≡ (v609M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e609M
noncomputable def v610P : ℕ := eval% zzAvg 4545 3076 [5,11] 1 u6x0 v510P
lemma e610P : zzAvg 4545 3076 [5,11] 1 u6x0 v510P = v610P := by decide +kernel
lemma h610P : (v510P:ℤ) * packLarge (2^4545) 3076 [5,11].toFinset t6 1 ≡ (v610P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e610P
noncomputable def v610M : ℕ := eval% zzAvg 4545 3076 [5,11] (-1) u6x0 v510M
lemma e610M : zzAvg 4545 3076 [5,11] (-1) u6x0 v510M = v610M := by decide +kernel
lemma h610M : (v510M:ℤ) * packLarge (2^4545) 3076 [5,11].toFinset t6 (-1) ≡ (v610M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e610M
noncomputable def v611P : ℕ := eval% zzAvg 4545 3076 [3,5,11] 1 u6x0 v511P
lemma e611P : zzAvg 4545 3076 [3,5,11] 1 u6x0 v511P = v611P := by decide +kernel
lemma h611P : (v511P:ℤ) * packLarge (2^4545) 3076 [3,5,11].toFinset t6 1 ≡ (v611P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e611P
noncomputable def v611M : ℕ := eval% zzAvg 4545 3076 [3,5,11] (-1) u6x0 v511M
lemma e611M : zzAvg 4545 3076 [3,5,11] (-1) u6x0 v511M = v611M := by decide +kernel
lemma h611M : (v511M:ℤ) * packLarge (2^4545) 3076 [3,5,11].toFinset t6 (-1) ≡ (v611M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e611M
noncomputable def v612P : ℕ := eval% zzAvg 4545 3076 [7,11] 1 u6x0 v512P
lemma e612P : zzAvg 4545 3076 [7,11] 1 u6x0 v512P = v612P := by decide +kernel
lemma h612P : (v512P:ℤ) * packLarge (2^4545) 3076 [7,11].toFinset t6 1 ≡ (v612P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e612P
noncomputable def v612M : ℕ := eval% zzAvg 4545 3076 [7,11] (-1) u6x0 v512M
lemma e612M : zzAvg 4545 3076 [7,11] (-1) u6x0 v512M = v612M := by decide +kernel
lemma h612M : (v512M:ℤ) * packLarge (2^4545) 3076 [7,11].toFinset t6 (-1) ≡ (v612M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e612M
noncomputable def v613P : ℕ := eval% zzAvg 4545 3076 [3,7,11] 1 u6x0 v513P
lemma e613P : zzAvg 4545 3076 [3,7,11] 1 u6x0 v513P = v613P := by decide +kernel
lemma h613P : (v513P:ℤ) * packLarge (2^4545) 3076 [3,7,11].toFinset t6 1 ≡ (v613P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e613P
noncomputable def v613M : ℕ := eval% zzAvg 4545 3076 [3,7,11] (-1) u6x0 v513M
lemma e613M : zzAvg 4545 3076 [3,7,11] (-1) u6x0 v513M = v613M := by decide +kernel
lemma h613M : (v513M:ℤ) * packLarge (2^4545) 3076 [3,7,11].toFinset t6 (-1) ≡ (v613M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e613M
noncomputable def v614P : ℕ := eval% zzAvg 4545 3076 [5,7,11] 1 u6x0 v514P
lemma e614P : zzAvg 4545 3076 [5,7,11] 1 u6x0 v514P = v614P := by decide +kernel
lemma h614P : (v514P:ℤ) * packLarge (2^4545) 3076 [5,7,11].toFinset t6 1 ≡ (v614P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e614P
noncomputable def v614M : ℕ := eval% zzAvg 4545 3076 [5,7,11] (-1) u6x0 v514M
lemma e614M : zzAvg 4545 3076 [5,7,11] (-1) u6x0 v514M = v614M := by decide +kernel
lemma h614M : (v514M:ℤ) * packLarge (2^4545) 3076 [5,7,11].toFinset t6 (-1) ≡ (v614M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e614M
noncomputable def v615P : ℕ := eval% zzAvg 4545 3076 [3,5,7,11] 1 u6x0 v515P
lemma e615P : zzAvg 4545 3076 [3,5,7,11] 1 u6x0 v515P = v615P := by decide +kernel
lemma h615P : (v515P:ℤ) * packLarge (2^4545) 3076 [3,5,7,11].toFinset t6 1 ≡ (v615P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e615P
noncomputable def v615M : ℕ := eval% zzAvg 4545 3076 [3,5,7,11] (-1) u6x0 v515M
lemma e615M : zzAvg 4545 3076 [3,5,7,11] (-1) u6x0 v515M = v615M := by decide +kernel
lemma h615M : (v515M:ℤ) * packLarge (2^4545) 3076 [3,5,7,11].toFinset t6 (-1) ≡ (v615M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e615M
noncomputable def v616P : ℕ := eval% zzAvg 4545 3076 [13] 1 u6x0 v516P
lemma e616P : zzAvg 4545 3076 [13] 1 u6x0 v516P = v616P := by decide +kernel
lemma h616P : (v516P:ℤ) * packLarge (2^4545) 3076 [13].toFinset t6 1 ≡ (v616P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e616P
noncomputable def v616M : ℕ := eval% zzAvg 4545 3076 [13] (-1) u6x0 v516M
lemma e616M : zzAvg 4545 3076 [13] (-1) u6x0 v516M = v616M := by decide +kernel
lemma h616M : (v516M:ℤ) * packLarge (2^4545) 3076 [13].toFinset t6 (-1) ≡ (v616M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e616M
noncomputable def v617P : ℕ := eval% zzAvg 4545 3076 [3,13] 1 u6x0 v517P
lemma e617P : zzAvg 4545 3076 [3,13] 1 u6x0 v517P = v617P := by decide +kernel
lemma h617P : (v517P:ℤ) * packLarge (2^4545) 3076 [3,13].toFinset t6 1 ≡ (v617P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e617P
noncomputable def v617M : ℕ := eval% zzAvg 4545 3076 [3,13] (-1) u6x0 v517M
lemma e617M : zzAvg 4545 3076 [3,13] (-1) u6x0 v517M = v617M := by decide +kernel
lemma h617M : (v517M:ℤ) * packLarge (2^4545) 3076 [3,13].toFinset t6 (-1) ≡ (v617M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e617M
noncomputable def v618P : ℕ := eval% zzAvg 4545 3076 [5,13] 1 u6x0 v518P
lemma e618P : zzAvg 4545 3076 [5,13] 1 u6x0 v518P = v618P := by decide +kernel
lemma h618P : (v518P:ℤ) * packLarge (2^4545) 3076 [5,13].toFinset t6 1 ≡ (v618P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e618P
noncomputable def v618M : ℕ := eval% zzAvg 4545 3076 [5,13] (-1) u6x0 v518M
lemma e618M : zzAvg 4545 3076 [5,13] (-1) u6x0 v518M = v618M := by decide +kernel
lemma h618M : (v518M:ℤ) * packLarge (2^4545) 3076 [5,13].toFinset t6 (-1) ≡ (v618M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e618M
noncomputable def v619P : ℕ := eval% zzAvg 4545 3076 [3,5,13] 1 u6x0 v519P
lemma e619P : zzAvg 4545 3076 [3,5,13] 1 u6x0 v519P = v619P := by decide +kernel
lemma h619P : (v519P:ℤ) * packLarge (2^4545) 3076 [3,5,13].toFinset t6 1 ≡ (v619P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e619P
noncomputable def v619M : ℕ := eval% zzAvg 4545 3076 [3,5,13] (-1) u6x0 v519M
lemma e619M : zzAvg 4545 3076 [3,5,13] (-1) u6x0 v519M = v619M := by decide +kernel
lemma h619M : (v519M:ℤ) * packLarge (2^4545) 3076 [3,5,13].toFinset t6 (-1) ≡ (v619M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e619M
noncomputable def v620P : ℕ := eval% zzAvg 4545 3076 [7,13] 1 u6x0 v520P
lemma e620P : zzAvg 4545 3076 [7,13] 1 u6x0 v520P = v620P := by decide +kernel
lemma h620P : (v520P:ℤ) * packLarge (2^4545) 3076 [7,13].toFinset t6 1 ≡ (v620P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e620P
noncomputable def v620M : ℕ := eval% zzAvg 4545 3076 [7,13] (-1) u6x0 v520M
lemma e620M : zzAvg 4545 3076 [7,13] (-1) u6x0 v520M = v620M := by decide +kernel
lemma h620M : (v520M:ℤ) * packLarge (2^4545) 3076 [7,13].toFinset t6 (-1) ≡ (v620M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e620M
noncomputable def v621P : ℕ := eval% zzAvg 4545 3076 [3,7,13] 1 u6x0 v521P
lemma e621P : zzAvg 4545 3076 [3,7,13] 1 u6x0 v521P = v621P := by decide +kernel
lemma h621P : (v521P:ℤ) * packLarge (2^4545) 3076 [3,7,13].toFinset t6 1 ≡ (v621P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e621P
noncomputable def v621M : ℕ := eval% zzAvg 4545 3076 [3,7,13] (-1) u6x0 v521M
lemma e621M : zzAvg 4545 3076 [3,7,13] (-1) u6x0 v521M = v621M := by decide +kernel
lemma h621M : (v521M:ℤ) * packLarge (2^4545) 3076 [3,7,13].toFinset t6 (-1) ≡ (v621M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e621M
noncomputable def v622P : ℕ := eval% zzAvg 4545 3076 [5,7,13] 1 u6x0 v522P
lemma e622P : zzAvg 4545 3076 [5,7,13] 1 u6x0 v522P = v622P := by decide +kernel
lemma h622P : (v522P:ℤ) * packLarge (2^4545) 3076 [5,7,13].toFinset t6 1 ≡ (v622P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e622P
noncomputable def v622M : ℕ := eval% zzAvg 4545 3076 [5,7,13] (-1) u6x0 v522M
lemma e622M : zzAvg 4545 3076 [5,7,13] (-1) u6x0 v522M = v622M := by decide +kernel
lemma h622M : (v522M:ℤ) * packLarge (2^4545) 3076 [5,7,13].toFinset t6 (-1) ≡ (v622M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e622M
noncomputable def v623P : ℕ := eval% zzAvg 4545 3076 [3,5,7,13] 1 u6x0 v523P
lemma e623P : zzAvg 4545 3076 [3,5,7,13] 1 u6x0 v523P = v623P := by decide +kernel
lemma h623P : (v523P:ℤ) * packLarge (2^4545) 3076 [3,5,7,13].toFinset t6 1 ≡ (v623P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e623P
noncomputable def v623M : ℕ := eval% zzAvg 4545 3076 [3,5,7,13] (-1) u6x0 v523M
lemma e623M : zzAvg 4545 3076 [3,5,7,13] (-1) u6x0 v523M = v623M := by decide +kernel
lemma h623M : (v523M:ℤ) * packLarge (2^4545) 3076 [3,5,7,13].toFinset t6 (-1) ≡ (v623M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e623M
noncomputable def v624P : ℕ := eval% zzAvg 4545 3076 [11,13] 1 u6x0 v524P
lemma e624P : zzAvg 4545 3076 [11,13] 1 u6x0 v524P = v624P := by decide +kernel
lemma h624P : (v524P:ℤ) * packLarge (2^4545) 3076 [11,13].toFinset t6 1 ≡ (v624P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e624P
noncomputable def v624M : ℕ := eval% zzAvg 4545 3076 [11,13] (-1) u6x0 v524M
lemma e624M : zzAvg 4545 3076 [11,13] (-1) u6x0 v524M = v624M := by decide +kernel
lemma h624M : (v524M:ℤ) * packLarge (2^4545) 3076 [11,13].toFinset t6 (-1) ≡ (v624M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e624M
noncomputable def v625P : ℕ := eval% zzAvg 4545 3076 [3,11,13] 1 u6x0 v525P
lemma e625P : zzAvg 4545 3076 [3,11,13] 1 u6x0 v525P = v625P := by decide +kernel
lemma h625P : (v525P:ℤ) * packLarge (2^4545) 3076 [3,11,13].toFinset t6 1 ≡ (v625P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e625P
noncomputable def v625M : ℕ := eval% zzAvg 4545 3076 [3,11,13] (-1) u6x0 v525M
lemma e625M : zzAvg 4545 3076 [3,11,13] (-1) u6x0 v525M = v625M := by decide +kernel
lemma h625M : (v525M:ℤ) * packLarge (2^4545) 3076 [3,11,13].toFinset t6 (-1) ≡ (v625M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e625M
noncomputable def v626P : ℕ := eval% zzAvg 4545 3076 [5,11,13] 1 u6x0 v526P
lemma e626P : zzAvg 4545 3076 [5,11,13] 1 u6x0 v526P = v626P := by decide +kernel
lemma h626P : (v526P:ℤ) * packLarge (2^4545) 3076 [5,11,13].toFinset t6 1 ≡ (v626P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e626P
noncomputable def v626M : ℕ := eval% zzAvg 4545 3076 [5,11,13] (-1) u6x0 v526M
lemma e626M : zzAvg 4545 3076 [5,11,13] (-1) u6x0 v526M = v626M := by decide +kernel
lemma h626M : (v526M:ℤ) * packLarge (2^4545) 3076 [5,11,13].toFinset t6 (-1) ≡ (v626M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e626M
noncomputable def v627P : ℕ := eval% zzAvg 4545 3076 [3,5,11,13] 1 u6x0 v527P
lemma e627P : zzAvg 4545 3076 [3,5,11,13] 1 u6x0 v527P = v627P := by decide +kernel
lemma h627P : (v527P:ℤ) * packLarge (2^4545) 3076 [3,5,11,13].toFinset t6 1 ≡ (v627P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e627P
noncomputable def v627M : ℕ := eval% zzAvg 4545 3076 [3,5,11,13] (-1) u6x0 v527M
lemma e627M : zzAvg 4545 3076 [3,5,11,13] (-1) u6x0 v527M = v627M := by decide +kernel
lemma h627M : (v527M:ℤ) * packLarge (2^4545) 3076 [3,5,11,13].toFinset t6 (-1) ≡ (v627M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e627M
noncomputable def v628P : ℕ := eval% zzAvg 4545 3076 [7,11,13] 1 u6x0 v528P
lemma e628P : zzAvg 4545 3076 [7,11,13] 1 u6x0 v528P = v628P := by decide +kernel
lemma h628P : (v528P:ℤ) * packLarge (2^4545) 3076 [7,11,13].toFinset t6 1 ≡ (v628P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e628P
noncomputable def v628M : ℕ := eval% zzAvg 4545 3076 [7,11,13] (-1) u6x0 v528M
lemma e628M : zzAvg 4545 3076 [7,11,13] (-1) u6x0 v528M = v628M := by decide +kernel
lemma h628M : (v528M:ℤ) * packLarge (2^4545) 3076 [7,11,13].toFinset t6 (-1) ≡ (v628M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e628M
noncomputable def v629P : ℕ := eval% zzAvg 4545 3076 [3,7,11,13] 1 u6x0 v529P
lemma e629P : zzAvg 4545 3076 [3,7,11,13] 1 u6x0 v529P = v629P := by decide +kernel
lemma h629P : (v529P:ℤ) * packLarge (2^4545) 3076 [3,7,11,13].toFinset t6 1 ≡ (v629P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e629P
noncomputable def v629M : ℕ := eval% zzAvg 4545 3076 [3,7,11,13] (-1) u6x0 v529M
lemma e629M : zzAvg 4545 3076 [3,7,11,13] (-1) u6x0 v529M = v629M := by decide +kernel
lemma h629M : (v529M:ℤ) * packLarge (2^4545) 3076 [3,7,11,13].toFinset t6 (-1) ≡ (v629M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e629M
noncomputable def v630P : ℕ := eval% zzAvg 4545 3076 [5,7,11,13] 1 u6x0 v530P
lemma e630P : zzAvg 4545 3076 [5,7,11,13] 1 u6x0 v530P = v630P := by decide +kernel
lemma h630P : (v530P:ℤ) * packLarge (2^4545) 3076 [5,7,11,13].toFinset t6 1 ≡ (v630P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e630P
noncomputable def v630M : ℕ := eval% zzAvg 4545 3076 [5,7,11,13] (-1) u6x0 v530M
lemma e630M : zzAvg 4545 3076 [5,7,11,13] (-1) u6x0 v530M = v630M := by decide +kernel
lemma h630M : (v530M:ℤ) * packLarge (2^4545) 3076 [5,7,11,13].toFinset t6 (-1) ≡ (v630M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e630M
noncomputable def v631P : ℕ := eval% zzAvg 4545 3076 [3,5,7,11,13] 1 u6x0 v531P
lemma e631P : zzAvg 4545 3076 [3,5,7,11,13] 1 u6x0 v531P = v631P := by decide +kernel
lemma h631P : (v531P:ℤ) * packLarge (2^4545) 3076 [3,5,7,11,13].toFinset t6 1 ≡ (v631P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e631P
noncomputable def v631M : ℕ := eval% zzAvg 4545 3076 [3,5,7,11,13] (-1) u6x0 v531M
lemma e631M : zzAvg 4545 3076 [3,5,7,11,13] (-1) u6x0 v531M = v631M := by decide +kernel
lemma h631M : (v531M:ℤ) * packLarge (2^4545) 3076 [3,5,7,11,13].toFinset t6 (-1) ≡ (v631M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e631M
noncomputable def v632P : ℕ := eval% zzAvg 4545 3076 [17] 1 u6x0 v500P
lemma e632P : zzAvg 4545 3076 [17] 1 u6x0 v500P = v632P := by decide +kernel
lemma h632P : (v500P:ℤ) * packLarge (2^4545) 3076 [17].toFinset t6 1 ≡ (v632P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e632P
noncomputable def v632M : ℕ := eval% zzAvg 4545 3076 [17] (-1) u6x0 v500M
lemma e632M : zzAvg 4545 3076 [17] (-1) u6x0 v500M = v632M := by decide +kernel
lemma h632M : (v500M:ℤ) * packLarge (2^4545) 3076 [17].toFinset t6 (-1) ≡ (v632M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e632M
noncomputable def v633P : ℕ := eval% zzAvg 4545 3076 [3,17] 1 u6x0 v501P
lemma e633P : zzAvg 4545 3076 [3,17] 1 u6x0 v501P = v633P := by decide +kernel
lemma h633P : (v501P:ℤ) * packLarge (2^4545) 3076 [3,17].toFinset t6 1 ≡ (v633P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e633P
noncomputable def v633M : ℕ := eval% zzAvg 4545 3076 [3,17] (-1) u6x0 v501M
lemma e633M : zzAvg 4545 3076 [3,17] (-1) u6x0 v501M = v633M := by decide +kernel
lemma h633M : (v501M:ℤ) * packLarge (2^4545) 3076 [3,17].toFinset t6 (-1) ≡ (v633M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e633M
noncomputable def v634P : ℕ := eval% zzAvg 4545 3076 [5,17] 1 u6x0 v502P
lemma e634P : zzAvg 4545 3076 [5,17] 1 u6x0 v502P = v634P := by decide +kernel
lemma h634P : (v502P:ℤ) * packLarge (2^4545) 3076 [5,17].toFinset t6 1 ≡ (v634P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e634P
noncomputable def v634M : ℕ := eval% zzAvg 4545 3076 [5,17] (-1) u6x0 v502M
lemma e634M : zzAvg 4545 3076 [5,17] (-1) u6x0 v502M = v634M := by decide +kernel
lemma h634M : (v502M:ℤ) * packLarge (2^4545) 3076 [5,17].toFinset t6 (-1) ≡ (v634M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e634M
noncomputable def v635P : ℕ := eval% zzAvg 4545 3076 [3,5,17] 1 u6x0 v503P
lemma e635P : zzAvg 4545 3076 [3,5,17] 1 u6x0 v503P = v635P := by decide +kernel
lemma h635P : (v503P:ℤ) * packLarge (2^4545) 3076 [3,5,17].toFinset t6 1 ≡ (v635P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e635P
noncomputable def v635M : ℕ := eval% zzAvg 4545 3076 [3,5,17] (-1) u6x0 v503M
lemma e635M : zzAvg 4545 3076 [3,5,17] (-1) u6x0 v503M = v635M := by decide +kernel
lemma h635M : (v503M:ℤ) * packLarge (2^4545) 3076 [3,5,17].toFinset t6 (-1) ≡ (v635M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e635M
noncomputable def v636P : ℕ := eval% zzAvg 4545 3076 [7,17] 1 u6x0 v504P
lemma e636P : zzAvg 4545 3076 [7,17] 1 u6x0 v504P = v636P := by decide +kernel
lemma h636P : (v504P:ℤ) * packLarge (2^4545) 3076 [7,17].toFinset t6 1 ≡ (v636P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e636P
noncomputable def v636M : ℕ := eval% zzAvg 4545 3076 [7,17] (-1) u6x0 v504M
lemma e636M : zzAvg 4545 3076 [7,17] (-1) u6x0 v504M = v636M := by decide +kernel
lemma h636M : (v504M:ℤ) * packLarge (2^4545) 3076 [7,17].toFinset t6 (-1) ≡ (v636M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e636M
noncomputable def v637P : ℕ := eval% zzAvg 4545 3076 [3,7,17] 1 u6x0 v505P
lemma e637P : zzAvg 4545 3076 [3,7,17] 1 u6x0 v505P = v637P := by decide +kernel
lemma h637P : (v505P:ℤ) * packLarge (2^4545) 3076 [3,7,17].toFinset t6 1 ≡ (v637P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e637P
noncomputable def v637M : ℕ := eval% zzAvg 4545 3076 [3,7,17] (-1) u6x0 v505M
lemma e637M : zzAvg 4545 3076 [3,7,17] (-1) u6x0 v505M = v637M := by decide +kernel
lemma h637M : (v505M:ℤ) * packLarge (2^4545) 3076 [3,7,17].toFinset t6 (-1) ≡ (v637M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e637M
noncomputable def v638P : ℕ := eval% zzAvg 4545 3076 [5,7,17] 1 u6x0 v506P
lemma e638P : zzAvg 4545 3076 [5,7,17] 1 u6x0 v506P = v638P := by decide +kernel
lemma h638P : (v506P:ℤ) * packLarge (2^4545) 3076 [5,7,17].toFinset t6 1 ≡ (v638P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e638P
noncomputable def v638M : ℕ := eval% zzAvg 4545 3076 [5,7,17] (-1) u6x0 v506M
lemma e638M : zzAvg 4545 3076 [5,7,17] (-1) u6x0 v506M = v638M := by decide +kernel
lemma h638M : (v506M:ℤ) * packLarge (2^4545) 3076 [5,7,17].toFinset t6 (-1) ≡ (v638M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e638M
noncomputable def v639P : ℕ := eval% zzAvg 4545 3076 [3,5,7,17] 1 u6x0 v507P
lemma e639P : zzAvg 4545 3076 [3,5,7,17] 1 u6x0 v507P = v639P := by decide +kernel
lemma h639P : (v507P:ℤ) * packLarge (2^4545) 3076 [3,5,7,17].toFinset t6 1 ≡ (v639P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e639P
noncomputable def v639M : ℕ := eval% zzAvg 4545 3076 [3,5,7,17] (-1) u6x0 v507M
lemma e639M : zzAvg 4545 3076 [3,5,7,17] (-1) u6x0 v507M = v639M := by decide +kernel
lemma h639M : (v507M:ℤ) * packLarge (2^4545) 3076 [3,5,7,17].toFinset t6 (-1) ≡ (v639M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e639M
noncomputable def v640P : ℕ := eval% zzAvg 4545 3076 [11,17] 1 u6x0 v508P
lemma e640P : zzAvg 4545 3076 [11,17] 1 u6x0 v508P = v640P := by decide +kernel
lemma h640P : (v508P:ℤ) * packLarge (2^4545) 3076 [11,17].toFinset t6 1 ≡ (v640P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e640P
noncomputable def v640M : ℕ := eval% zzAvg 4545 3076 [11,17] (-1) u6x0 v508M
lemma e640M : zzAvg 4545 3076 [11,17] (-1) u6x0 v508M = v640M := by decide +kernel
lemma h640M : (v508M:ℤ) * packLarge (2^4545) 3076 [11,17].toFinset t6 (-1) ≡ (v640M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e640M
noncomputable def v641P : ℕ := eval% zzAvg 4545 3076 [3,11,17] 1 u6x0 v509P
lemma e641P : zzAvg 4545 3076 [3,11,17] 1 u6x0 v509P = v641P := by decide +kernel
lemma h641P : (v509P:ℤ) * packLarge (2^4545) 3076 [3,11,17].toFinset t6 1 ≡ (v641P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e641P
noncomputable def v641M : ℕ := eval% zzAvg 4545 3076 [3,11,17] (-1) u6x0 v509M
lemma e641M : zzAvg 4545 3076 [3,11,17] (-1) u6x0 v509M = v641M := by decide +kernel
lemma h641M : (v509M:ℤ) * packLarge (2^4545) 3076 [3,11,17].toFinset t6 (-1) ≡ (v641M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e641M
noncomputable def v642P : ℕ := eval% zzAvg 4545 3076 [5,11,17] 1 u6x0 v510P
lemma e642P : zzAvg 4545 3076 [5,11,17] 1 u6x0 v510P = v642P := by decide +kernel
lemma h642P : (v510P:ℤ) * packLarge (2^4545) 3076 [5,11,17].toFinset t6 1 ≡ (v642P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e642P
noncomputable def v642M : ℕ := eval% zzAvg 4545 3076 [5,11,17] (-1) u6x0 v510M
lemma e642M : zzAvg 4545 3076 [5,11,17] (-1) u6x0 v510M = v642M := by decide +kernel
lemma h642M : (v510M:ℤ) * packLarge (2^4545) 3076 [5,11,17].toFinset t6 (-1) ≡ (v642M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e642M
noncomputable def v643P : ℕ := eval% zzAvg 4545 3076 [3,5,11,17] 1 u6x0 v511P
lemma e643P : zzAvg 4545 3076 [3,5,11,17] 1 u6x0 v511P = v643P := by decide +kernel
lemma h643P : (v511P:ℤ) * packLarge (2^4545) 3076 [3,5,11,17].toFinset t6 1 ≡ (v643P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e643P
noncomputable def v643M : ℕ := eval% zzAvg 4545 3076 [3,5,11,17] (-1) u6x0 v511M
lemma e643M : zzAvg 4545 3076 [3,5,11,17] (-1) u6x0 v511M = v643M := by decide +kernel
lemma h643M : (v511M:ℤ) * packLarge (2^4545) 3076 [3,5,11,17].toFinset t6 (-1) ≡ (v643M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e643M
noncomputable def v644P : ℕ := eval% zzAvg 4545 3076 [7,11,17] 1 u6x0 v512P
lemma e644P : zzAvg 4545 3076 [7,11,17] 1 u6x0 v512P = v644P := by decide +kernel
lemma h644P : (v512P:ℤ) * packLarge (2^4545) 3076 [7,11,17].toFinset t6 1 ≡ (v644P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e644P
noncomputable def v644M : ℕ := eval% zzAvg 4545 3076 [7,11,17] (-1) u6x0 v512M
lemma e644M : zzAvg 4545 3076 [7,11,17] (-1) u6x0 v512M = v644M := by decide +kernel
lemma h644M : (v512M:ℤ) * packLarge (2^4545) 3076 [7,11,17].toFinset t6 (-1) ≡ (v644M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e644M
noncomputable def v645P : ℕ := eval% zzAvg 4545 3076 [3,7,11,17] 1 u6x0 v513P
lemma e645P : zzAvg 4545 3076 [3,7,11,17] 1 u6x0 v513P = v645P := by decide +kernel
lemma h645P : (v513P:ℤ) * packLarge (2^4545) 3076 [3,7,11,17].toFinset t6 1 ≡ (v645P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e645P
noncomputable def v645M : ℕ := eval% zzAvg 4545 3076 [3,7,11,17] (-1) u6x0 v513M
lemma e645M : zzAvg 4545 3076 [3,7,11,17] (-1) u6x0 v513M = v645M := by decide +kernel
lemma h645M : (v513M:ℤ) * packLarge (2^4545) 3076 [3,7,11,17].toFinset t6 (-1) ≡ (v645M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e645M
noncomputable def v646P : ℕ := eval% zzAvg 4545 3076 [5,7,11,17] 1 u6x0 v514P
lemma e646P : zzAvg 4545 3076 [5,7,11,17] 1 u6x0 v514P = v646P := by decide +kernel
lemma h646P : (v514P:ℤ) * packLarge (2^4545) 3076 [5,7,11,17].toFinset t6 1 ≡ (v646P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e646P
noncomputable def v646M : ℕ := eval% zzAvg 4545 3076 [5,7,11,17] (-1) u6x0 v514M
lemma e646M : zzAvg 4545 3076 [5,7,11,17] (-1) u6x0 v514M = v646M := by decide +kernel
lemma h646M : (v514M:ℤ) * packLarge (2^4545) 3076 [5,7,11,17].toFinset t6 (-1) ≡ (v646M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e646M
noncomputable def v647P : ℕ := eval% zzAvg 4545 3076 [3,5,7,11,17] 1 u6x0 v515P
lemma e647P : zzAvg 4545 3076 [3,5,7,11,17] 1 u6x0 v515P = v647P := by decide +kernel
lemma h647P : (v515P:ℤ) * packLarge (2^4545) 3076 [3,5,7,11,17].toFinset t6 1 ≡ (v647P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e647P
noncomputable def v647M : ℕ := eval% zzAvg 4545 3076 [3,5,7,11,17] (-1) u6x0 v515M
lemma e647M : zzAvg 4545 3076 [3,5,7,11,17] (-1) u6x0 v515M = v647M := by decide +kernel
lemma h647M : (v515M:ℤ) * packLarge (2^4545) 3076 [3,5,7,11,17].toFinset t6 (-1) ≡ (v647M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e647M
noncomputable def v648P : ℕ := eval% zzAvg 4545 3076 [13,17] 1 u6x0 v516P
lemma e648P : zzAvg 4545 3076 [13,17] 1 u6x0 v516P = v648P := by decide +kernel
lemma h648P : (v516P:ℤ) * packLarge (2^4545) 3076 [13,17].toFinset t6 1 ≡ (v648P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e648P
noncomputable def v648M : ℕ := eval% zzAvg 4545 3076 [13,17] (-1) u6x0 v516M
lemma e648M : zzAvg 4545 3076 [13,17] (-1) u6x0 v516M = v648M := by decide +kernel
lemma h648M : (v516M:ℤ) * packLarge (2^4545) 3076 [13,17].toFinset t6 (-1) ≡ (v648M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e648M
noncomputable def v649P : ℕ := eval% zzAvg 4545 3076 [3,13,17] 1 u6x0 v517P
lemma e649P : zzAvg 4545 3076 [3,13,17] 1 u6x0 v517P = v649P := by decide +kernel
lemma h649P : (v517P:ℤ) * packLarge (2^4545) 3076 [3,13,17].toFinset t6 1 ≡ (v649P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e649P
noncomputable def v649M : ℕ := eval% zzAvg 4545 3076 [3,13,17] (-1) u6x0 v517M
lemma e649M : zzAvg 4545 3076 [3,13,17] (-1) u6x0 v517M = v649M := by decide +kernel
lemma h649M : (v517M:ℤ) * packLarge (2^4545) 3076 [3,13,17].toFinset t6 (-1) ≡ (v649M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e649M
noncomputable def v650P : ℕ := eval% zzAvg 4545 3076 [5,13,17] 1 u6x0 v518P
lemma e650P : zzAvg 4545 3076 [5,13,17] 1 u6x0 v518P = v650P := by decide +kernel
lemma h650P : (v518P:ℤ) * packLarge (2^4545) 3076 [5,13,17].toFinset t6 1 ≡ (v650P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e650P
noncomputable def v650M : ℕ := eval% zzAvg 4545 3076 [5,13,17] (-1) u6x0 v518M
lemma e650M : zzAvg 4545 3076 [5,13,17] (-1) u6x0 v518M = v650M := by decide +kernel
lemma h650M : (v518M:ℤ) * packLarge (2^4545) 3076 [5,13,17].toFinset t6 (-1) ≡ (v650M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e650M
noncomputable def v651P : ℕ := eval% zzAvg 4545 3076 [3,5,13,17] 1 u6x0 v519P
lemma e651P : zzAvg 4545 3076 [3,5,13,17] 1 u6x0 v519P = v651P := by decide +kernel
lemma h651P : (v519P:ℤ) * packLarge (2^4545) 3076 [3,5,13,17].toFinset t6 1 ≡ (v651P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e651P
noncomputable def v651M : ℕ := eval% zzAvg 4545 3076 [3,5,13,17] (-1) u6x0 v519M
lemma e651M : zzAvg 4545 3076 [3,5,13,17] (-1) u6x0 v519M = v651M := by decide +kernel
lemma h651M : (v519M:ℤ) * packLarge (2^4545) 3076 [3,5,13,17].toFinset t6 (-1) ≡ (v651M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e651M
noncomputable def v652P : ℕ := eval% zzAvg 4545 3076 [7,13,17] 1 u6x0 v520P
lemma e652P : zzAvg 4545 3076 [7,13,17] 1 u6x0 v520P = v652P := by decide +kernel
lemma h652P : (v520P:ℤ) * packLarge (2^4545) 3076 [7,13,17].toFinset t6 1 ≡ (v652P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e652P
noncomputable def v652M : ℕ := eval% zzAvg 4545 3076 [7,13,17] (-1) u6x0 v520M
lemma e652M : zzAvg 4545 3076 [7,13,17] (-1) u6x0 v520M = v652M := by decide +kernel
lemma h652M : (v520M:ℤ) * packLarge (2^4545) 3076 [7,13,17].toFinset t6 (-1) ≡ (v652M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e652M
noncomputable def v653P : ℕ := eval% zzAvg 4545 3076 [3,7,13,17] 1 u6x0 v521P
lemma e653P : zzAvg 4545 3076 [3,7,13,17] 1 u6x0 v521P = v653P := by decide +kernel
lemma h653P : (v521P:ℤ) * packLarge (2^4545) 3076 [3,7,13,17].toFinset t6 1 ≡ (v653P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e653P
noncomputable def v653M : ℕ := eval% zzAvg 4545 3076 [3,7,13,17] (-1) u6x0 v521M
lemma e653M : zzAvg 4545 3076 [3,7,13,17] (-1) u6x0 v521M = v653M := by decide +kernel
lemma h653M : (v521M:ℤ) * packLarge (2^4545) 3076 [3,7,13,17].toFinset t6 (-1) ≡ (v653M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e653M
noncomputable def v654P : ℕ := eval% zzAvg 4545 3076 [5,7,13,17] 1 u6x0 v522P
lemma e654P : zzAvg 4545 3076 [5,7,13,17] 1 u6x0 v522P = v654P := by decide +kernel
lemma h654P : (v522P:ℤ) * packLarge (2^4545) 3076 [5,7,13,17].toFinset t6 1 ≡ (v654P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e654P
noncomputable def v654M : ℕ := eval% zzAvg 4545 3076 [5,7,13,17] (-1) u6x0 v522M
lemma e654M : zzAvg 4545 3076 [5,7,13,17] (-1) u6x0 v522M = v654M := by decide +kernel
lemma h654M : (v522M:ℤ) * packLarge (2^4545) 3076 [5,7,13,17].toFinset t6 (-1) ≡ (v654M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e654M
noncomputable def v655P : ℕ := eval% zzAvg 4545 3076 [3,5,7,13,17] 1 u6x0 v523P
lemma e655P : zzAvg 4545 3076 [3,5,7,13,17] 1 u6x0 v523P = v655P := by decide +kernel
lemma h655P : (v523P:ℤ) * packLarge (2^4545) 3076 [3,5,7,13,17].toFinset t6 1 ≡ (v655P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e655P
noncomputable def v655M : ℕ := eval% zzAvg 4545 3076 [3,5,7,13,17] (-1) u6x0 v523M
lemma e655M : zzAvg 4545 3076 [3,5,7,13,17] (-1) u6x0 v523M = v655M := by decide +kernel
lemma h655M : (v523M:ℤ) * packLarge (2^4545) 3076 [3,5,7,13,17].toFinset t6 (-1) ≡ (v655M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e655M
noncomputable def v656P : ℕ := eval% zzAvg 4545 3076 [11,13,17] 1 u6x0 v524P
lemma e656P : zzAvg 4545 3076 [11,13,17] 1 u6x0 v524P = v656P := by decide +kernel
lemma h656P : (v524P:ℤ) * packLarge (2^4545) 3076 [11,13,17].toFinset t6 1 ≡ (v656P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e656P
noncomputable def v656M : ℕ := eval% zzAvg 4545 3076 [11,13,17] (-1) u6x0 v524M
lemma e656M : zzAvg 4545 3076 [11,13,17] (-1) u6x0 v524M = v656M := by decide +kernel
lemma h656M : (v524M:ℤ) * packLarge (2^4545) 3076 [11,13,17].toFinset t6 (-1) ≡ (v656M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e656M
noncomputable def v657P : ℕ := eval% zzAvg 4545 3076 [3,11,13,17] 1 u6x0 v525P
lemma e657P : zzAvg 4545 3076 [3,11,13,17] 1 u6x0 v525P = v657P := by decide +kernel
lemma h657P : (v525P:ℤ) * packLarge (2^4545) 3076 [3,11,13,17].toFinset t6 1 ≡ (v657P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e657P
noncomputable def v657M : ℕ := eval% zzAvg 4545 3076 [3,11,13,17] (-1) u6x0 v525M
lemma e657M : zzAvg 4545 3076 [3,11,13,17] (-1) u6x0 v525M = v657M := by decide +kernel
lemma h657M : (v525M:ℤ) * packLarge (2^4545) 3076 [3,11,13,17].toFinset t6 (-1) ≡ (v657M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e657M
noncomputable def v658P : ℕ := eval% zzAvg 4545 3076 [5,11,13,17] 1 u6x0 v526P
lemma e658P : zzAvg 4545 3076 [5,11,13,17] 1 u6x0 v526P = v658P := by decide +kernel
lemma h658P : (v526P:ℤ) * packLarge (2^4545) 3076 [5,11,13,17].toFinset t6 1 ≡ (v658P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e658P
noncomputable def v658M : ℕ := eval% zzAvg 4545 3076 [5,11,13,17] (-1) u6x0 v526M
lemma e658M : zzAvg 4545 3076 [5,11,13,17] (-1) u6x0 v526M = v658M := by decide +kernel
lemma h658M : (v526M:ℤ) * packLarge (2^4545) 3076 [5,11,13,17].toFinset t6 (-1) ≡ (v658M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e658M
noncomputable def v659P : ℕ := eval% zzAvg 4545 3076 [3,5,11,13,17] 1 u6x0 v527P
lemma e659P : zzAvg 4545 3076 [3,5,11,13,17] 1 u6x0 v527P = v659P := by decide +kernel
lemma h659P : (v527P:ℤ) * packLarge (2^4545) 3076 [3,5,11,13,17].toFinset t6 1 ≡ (v659P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e659P
noncomputable def v659M : ℕ := eval% zzAvg 4545 3076 [3,5,11,13,17] (-1) u6x0 v527M
lemma e659M : zzAvg 4545 3076 [3,5,11,13,17] (-1) u6x0 v527M = v659M := by decide +kernel
lemma h659M : (v527M:ℤ) * packLarge (2^4545) 3076 [3,5,11,13,17].toFinset t6 (-1) ≡ (v659M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e659M
noncomputable def v660P : ℕ := eval% zzAvg 4545 3076 [7,11,13,17] 1 u6x0 v528P
lemma e660P : zzAvg 4545 3076 [7,11,13,17] 1 u6x0 v528P = v660P := by decide +kernel
lemma h660P : (v528P:ℤ) * packLarge (2^4545) 3076 [7,11,13,17].toFinset t6 1 ≡ (v660P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e660P
noncomputable def v660M : ℕ := eval% zzAvg 4545 3076 [7,11,13,17] (-1) u6x0 v528M
lemma e660M : zzAvg 4545 3076 [7,11,13,17] (-1) u6x0 v528M = v660M := by decide +kernel
lemma h660M : (v528M:ℤ) * packLarge (2^4545) 3076 [7,11,13,17].toFinset t6 (-1) ≡ (v660M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e660M
noncomputable def v661P : ℕ := eval% zzAvg 4545 3076 [3,7,11,13,17] 1 u6x0 v529P
lemma e661P : zzAvg 4545 3076 [3,7,11,13,17] 1 u6x0 v529P = v661P := by decide +kernel
lemma h661P : (v529P:ℤ) * packLarge (2^4545) 3076 [3,7,11,13,17].toFinset t6 1 ≡ (v661P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e661P
noncomputable def v661M : ℕ := eval% zzAvg 4545 3076 [3,7,11,13,17] (-1) u6x0 v529M
lemma e661M : zzAvg 4545 3076 [3,7,11,13,17] (-1) u6x0 v529M = v661M := by decide +kernel
lemma h661M : (v529M:ℤ) * packLarge (2^4545) 3076 [3,7,11,13,17].toFinset t6 (-1) ≡ (v661M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e661M
noncomputable def v662P : ℕ := eval% zzAvg 4545 3076 [5,7,11,13,17] 1 u6x0 v530P
lemma e662P : zzAvg 4545 3076 [5,7,11,13,17] 1 u6x0 v530P = v662P := by decide +kernel
lemma h662P : (v530P:ℤ) * packLarge (2^4545) 3076 [5,7,11,13,17].toFinset t6 1 ≡ (v662P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e662P
noncomputable def v662M : ℕ := eval% zzAvg 4545 3076 [5,7,11,13,17] (-1) u6x0 v530M
lemma e662M : zzAvg 4545 3076 [5,7,11,13,17] (-1) u6x0 v530M = v662M := by decide +kernel
lemma h662M : (v530M:ℤ) * packLarge (2^4545) 3076 [5,7,11,13,17].toFinset t6 (-1) ≡ (v662M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e662M
noncomputable def v663P : ℕ := eval% zzAvg 4545 3076 [3,5,7,11,13,17] 1 u6x0 v531P
lemma e663P : zzAvg 4545 3076 [3,5,7,11,13,17] 1 u6x0 v531P = v663P := by decide +kernel
lemma h663P : (v531P:ℤ) * packLarge (2^4545) 3076 [3,5,7,11,13,17].toFinset t6 1 ≡ (v663P:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e663P
noncomputable def v663M : ℕ := eval% zzAvg 4545 3076 [3,5,7,11,13,17] (-1) u6x0 v531M
lemma e663M : zzAvg 4545 3076 [3,5,7,11,13,17] (-1) u6x0 v531M = v663M := by decide +kernel
lemma h663M : (v531M:ℤ) * packLarge (2^4545) 3076 [3,5,7,11,13,17].toFinset t6 (-1) ≡ (v663M:ℤ) [ZMOD (2^4545)^(3076+1)] := qBand (by decide) (by decide) (by decide) hu6 e663M
end O3076
open O3076

lemma oj3076 {s : Finset ℕ} {z : ℤ}
    {s0 s1 s2 s3 s4 s5 s6 : List ℕ}
    {a0 a1 a2 a3 a4 a5 a6 : ℕ}
    (hs : s ⊆ prefix1538) (hz : z = 1 ∨ z = -1)
    (h0 : packLarge (2^4545) 3076 s0.toFinset t0 z ≡ (a0:ℤ) [ZMOD (2^4545)^(3076+1)])
    (h1 : (a0:ℤ) * packLarge (2^4545) 3076 s1.toFinset t1 z ≡ (a1:ℤ) [ZMOD (2^4545)^(3076+1)])
    (h2 : (a1:ℤ) * packLarge (2^4545) 3076 s2.toFinset t2 z ≡ (a2:ℤ) [ZMOD (2^4545)^(3076+1)])
    (h3 : (a2:ℤ) * packLarge (2^4545) 3076 s3.toFinset t3 z ≡ (a3:ℤ) [ZMOD (2^4545)^(3076+1)])
    (h4 : (a3:ℤ) * packLarge (2^4545) 3076 s4.toFinset t4 z ≡ (a4:ℤ) [ZMOD (2^4545)^(3076+1)])
    (h5 : (a4:ℤ) * packLarge (2^4545) 3076 s5.toFinset t5 z ≡ (a5:ℤ) [ZMOD (2^4545)^(3076+1)])
    (h6 : (a5:ℤ) * packLarge (2^4545) 3076 s6.toFinset t6 z ≡ (a6:ℤ) [ZMOD (2^4545)^(3076+1)])
    (e0 : s.filter (· < 3) = s0.toFinset)
    (e1 : s.filter (· < 5) = s1.toFinset)
    (e2 : s.filter (· < 7) = s2.toFinset)
    (e3 : s.filter (· < 11) = s3.toFinset)
    (e4 : s.filter (· < 13) = s4.toFinset)
    (e5 : s.filter (· < 17) = s5.toFinset)
    (e6 : s = s6.toFinset) :
    packLarge ((2:ℤ)^4545) 3076 s outer3076 z ≡
      (a6 : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact qChain (grouped3076 _ hs hz)
    (ogRest h0 e0) (qRest h1 e1) (qRest h2 e2) (qRest h3 e3) (qRest h4 e4) (qRest h5 e5) (qRest h6 e6)

noncomputable def ov3076_00P : ℕ := v600P
theorem oc3076_00P : packLarge ((2:ℤ)^4545) 3076 (∅ : Finset ℕ) outer3076 1 ≡ (ov3076_00P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h200P h300P h400P h500P h600P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_00M : ℕ := v600M
theorem oc3076_00M : packLarge ((2:ℤ)^4545) 3076 (∅ : Finset ℕ) outer3076 (-1) ≡ (ov3076_00M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h200M h300M h400M h500M h600M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_01P : ℕ := v601P
theorem oc3076_01P : packLarge ((2:ℤ)^4545) 3076 ({3} : Finset ℕ) outer3076 1 ≡ (ov3076_01P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h201P h301P h401P h501P h601P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_01M : ℕ := v601M
theorem oc3076_01M : packLarge ((2:ℤ)^4545) 3076 ({3} : Finset ℕ) outer3076 (-1) ≡ (ov3076_01M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h201M h301M h401M h501M h601M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_02P : ℕ := v602P
theorem oc3076_02P : packLarge ((2:ℤ)^4545) 3076 ({5} : Finset ℕ) outer3076 1 ≡ (ov3076_02P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h202P h302P h402P h502P h602P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_02M : ℕ := v602M
theorem oc3076_02M : packLarge ((2:ℤ)^4545) 3076 ({5} : Finset ℕ) outer3076 (-1) ≡ (ov3076_02M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h202M h302M h402M h502M h602M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_03P : ℕ := v603P
theorem oc3076_03P : packLarge ((2:ℤ)^4545) 3076 ({3,5} : Finset ℕ) outer3076 1 ≡ (ov3076_03P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h203P h303P h403P h503P h603P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_03M : ℕ := v603M
theorem oc3076_03M : packLarge ((2:ℤ)^4545) 3076 ({3,5} : Finset ℕ) outer3076 (-1) ≡ (ov3076_03M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h203M h303M h403M h503M h603M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_04P : ℕ := v604P
theorem oc3076_04P : packLarge ((2:ℤ)^4545) 3076 ({7} : Finset ℕ) outer3076 1 ≡ (ov3076_04P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h200P h304P h404P h504P h604P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_04M : ℕ := v604M
theorem oc3076_04M : packLarge ((2:ℤ)^4545) 3076 ({7} : Finset ℕ) outer3076 (-1) ≡ (ov3076_04M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h200M h304M h404M h504M h604M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_05P : ℕ := v605P
theorem oc3076_05P : packLarge ((2:ℤ)^4545) 3076 ({3,7} : Finset ℕ) outer3076 1 ≡ (ov3076_05P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h201P h305P h405P h505P h605P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_05M : ℕ := v605M
theorem oc3076_05M : packLarge ((2:ℤ)^4545) 3076 ({3,7} : Finset ℕ) outer3076 (-1) ≡ (ov3076_05M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h201M h305M h405M h505M h605M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_06P : ℕ := v606P
theorem oc3076_06P : packLarge ((2:ℤ)^4545) 3076 ({5,7} : Finset ℕ) outer3076 1 ≡ (ov3076_06P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h202P h306P h406P h506P h606P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_06M : ℕ := v606M
theorem oc3076_06M : packLarge ((2:ℤ)^4545) 3076 ({5,7} : Finset ℕ) outer3076 (-1) ≡ (ov3076_06M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h202M h306M h406M h506M h606M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_07P : ℕ := v607P
theorem oc3076_07P : packLarge ((2:ℤ)^4545) 3076 ({3,5,7} : Finset ℕ) outer3076 1 ≡ (ov3076_07P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h203P h307P h407P h507P h607P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_07M : ℕ := v607M
theorem oc3076_07M : packLarge ((2:ℤ)^4545) 3076 ({3,5,7} : Finset ℕ) outer3076 (-1) ≡ (ov3076_07M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h203M h307M h407M h507M h607M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_08P : ℕ := v608P
theorem oc3076_08P : packLarge ((2:ℤ)^4545) 3076 ({11} : Finset ℕ) outer3076 1 ≡ (ov3076_08P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h200P h300P h408P h508P h608P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_08M : ℕ := v608M
theorem oc3076_08M : packLarge ((2:ℤ)^4545) 3076 ({11} : Finset ℕ) outer3076 (-1) ≡ (ov3076_08M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h200M h300M h408M h508M h608M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_09P : ℕ := v609P
theorem oc3076_09P : packLarge ((2:ℤ)^4545) 3076 ({3,11} : Finset ℕ) outer3076 1 ≡ (ov3076_09P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h201P h301P h409P h509P h609P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_09M : ℕ := v609M
theorem oc3076_09M : packLarge ((2:ℤ)^4545) 3076 ({3,11} : Finset ℕ) outer3076 (-1) ≡ (ov3076_09M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h201M h301M h409M h509M h609M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_10P : ℕ := v610P
theorem oc3076_10P : packLarge ((2:ℤ)^4545) 3076 ({5,11} : Finset ℕ) outer3076 1 ≡ (ov3076_10P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h202P h302P h410P h510P h610P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_10M : ℕ := v610M
theorem oc3076_10M : packLarge ((2:ℤ)^4545) 3076 ({5,11} : Finset ℕ) outer3076 (-1) ≡ (ov3076_10M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h202M h302M h410M h510M h610M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_11P : ℕ := v611P
theorem oc3076_11P : packLarge ((2:ℤ)^4545) 3076 ({3,5,11} : Finset ℕ) outer3076 1 ≡ (ov3076_11P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h203P h303P h411P h511P h611P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_11M : ℕ := v611M
theorem oc3076_11M : packLarge ((2:ℤ)^4545) 3076 ({3,5,11} : Finset ℕ) outer3076 (-1) ≡ (ov3076_11M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h203M h303M h411M h511M h611M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_12P : ℕ := v612P
theorem oc3076_12P : packLarge ((2:ℤ)^4545) 3076 ({7,11} : Finset ℕ) outer3076 1 ≡ (ov3076_12P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h200P h304P h412P h512P h612P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_12M : ℕ := v612M
theorem oc3076_12M : packLarge ((2:ℤ)^4545) 3076 ({7,11} : Finset ℕ) outer3076 (-1) ≡ (ov3076_12M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h200M h304M h412M h512M h612M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_13P : ℕ := v613P
theorem oc3076_13P : packLarge ((2:ℤ)^4545) 3076 ({3,7,11} : Finset ℕ) outer3076 1 ≡ (ov3076_13P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h201P h305P h413P h513P h613P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_13M : ℕ := v613M
theorem oc3076_13M : packLarge ((2:ℤ)^4545) 3076 ({3,7,11} : Finset ℕ) outer3076 (-1) ≡ (ov3076_13M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h201M h305M h413M h513M h613M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_14P : ℕ := v614P
theorem oc3076_14P : packLarge ((2:ℤ)^4545) 3076 ({5,7,11} : Finset ℕ) outer3076 1 ≡ (ov3076_14P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h202P h306P h414P h514P h614P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_14M : ℕ := v614M
theorem oc3076_14M : packLarge ((2:ℤ)^4545) 3076 ({5,7,11} : Finset ℕ) outer3076 (-1) ≡ (ov3076_14M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h202M h306M h414M h514M h614M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_15P : ℕ := v615P
theorem oc3076_15P : packLarge ((2:ℤ)^4545) 3076 ({3,5,7,11} : Finset ℕ) outer3076 1 ≡ (ov3076_15P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h203P h307P h415P h515P h615P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_15M : ℕ := v615M
theorem oc3076_15M : packLarge ((2:ℤ)^4545) 3076 ({3,5,7,11} : Finset ℕ) outer3076 (-1) ≡ (ov3076_15M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h203M h307M h415M h515M h615M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_16P : ℕ := v616P
theorem oc3076_16P : packLarge ((2:ℤ)^4545) 3076 ({13} : Finset ℕ) outer3076 1 ≡ (ov3076_16P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h200P h300P h400P h516P h616P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_16M : ℕ := v616M
theorem oc3076_16M : packLarge ((2:ℤ)^4545) 3076 ({13} : Finset ℕ) outer3076 (-1) ≡ (ov3076_16M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h200M h300M h400M h516M h616M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_17P : ℕ := v617P
theorem oc3076_17P : packLarge ((2:ℤ)^4545) 3076 ({3,13} : Finset ℕ) outer3076 1 ≡ (ov3076_17P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h201P h301P h401P h517P h617P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_17M : ℕ := v617M
theorem oc3076_17M : packLarge ((2:ℤ)^4545) 3076 ({3,13} : Finset ℕ) outer3076 (-1) ≡ (ov3076_17M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h201M h301M h401M h517M h617M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_18P : ℕ := v618P
theorem oc3076_18P : packLarge ((2:ℤ)^4545) 3076 ({5,13} : Finset ℕ) outer3076 1 ≡ (ov3076_18P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h202P h302P h402P h518P h618P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_18M : ℕ := v618M
theorem oc3076_18M : packLarge ((2:ℤ)^4545) 3076 ({5,13} : Finset ℕ) outer3076 (-1) ≡ (ov3076_18M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h202M h302M h402M h518M h618M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_19P : ℕ := v619P
theorem oc3076_19P : packLarge ((2:ℤ)^4545) 3076 ({3,5,13} : Finset ℕ) outer3076 1 ≡ (ov3076_19P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h203P h303P h403P h519P h619P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_19M : ℕ := v619M
theorem oc3076_19M : packLarge ((2:ℤ)^4545) 3076 ({3,5,13} : Finset ℕ) outer3076 (-1) ≡ (ov3076_19M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h203M h303M h403M h519M h619M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_20P : ℕ := v620P
theorem oc3076_20P : packLarge ((2:ℤ)^4545) 3076 ({7,13} : Finset ℕ) outer3076 1 ≡ (ov3076_20P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h200P h304P h404P h520P h620P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_20M : ℕ := v620M
theorem oc3076_20M : packLarge ((2:ℤ)^4545) 3076 ({7,13} : Finset ℕ) outer3076 (-1) ≡ (ov3076_20M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h200M h304M h404M h520M h620M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_21P : ℕ := v621P
theorem oc3076_21P : packLarge ((2:ℤ)^4545) 3076 ({3,7,13} : Finset ℕ) outer3076 1 ≡ (ov3076_21P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h201P h305P h405P h521P h621P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_21M : ℕ := v621M
theorem oc3076_21M : packLarge ((2:ℤ)^4545) 3076 ({3,7,13} : Finset ℕ) outer3076 (-1) ≡ (ov3076_21M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h201M h305M h405M h521M h621M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_22P : ℕ := v622P
theorem oc3076_22P : packLarge ((2:ℤ)^4545) 3076 ({5,7,13} : Finset ℕ) outer3076 1 ≡ (ov3076_22P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h202P h306P h406P h522P h622P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_22M : ℕ := v622M
theorem oc3076_22M : packLarge ((2:ℤ)^4545) 3076 ({5,7,13} : Finset ℕ) outer3076 (-1) ≡ (ov3076_22M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h202M h306M h406M h522M h622M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_23P : ℕ := v623P
theorem oc3076_23P : packLarge ((2:ℤ)^4545) 3076 ({3,5,7,13} : Finset ℕ) outer3076 1 ≡ (ov3076_23P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h203P h307P h407P h523P h623P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_23M : ℕ := v623M
theorem oc3076_23M : packLarge ((2:ℤ)^4545) 3076 ({3,5,7,13} : Finset ℕ) outer3076 (-1) ≡ (ov3076_23M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h203M h307M h407M h523M h623M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_24P : ℕ := v624P
theorem oc3076_24P : packLarge ((2:ℤ)^4545) 3076 ({11,13} : Finset ℕ) outer3076 1 ≡ (ov3076_24P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h200P h300P h408P h524P h624P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_24M : ℕ := v624M
theorem oc3076_24M : packLarge ((2:ℤ)^4545) 3076 ({11,13} : Finset ℕ) outer3076 (-1) ≡ (ov3076_24M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h200M h300M h408M h524M h624M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_25P : ℕ := v625P
theorem oc3076_25P : packLarge ((2:ℤ)^4545) 3076 ({3,11,13} : Finset ℕ) outer3076 1 ≡ (ov3076_25P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h201P h301P h409P h525P h625P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_25M : ℕ := v625M
theorem oc3076_25M : packLarge ((2:ℤ)^4545) 3076 ({3,11,13} : Finset ℕ) outer3076 (-1) ≡ (ov3076_25M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h201M h301M h409M h525M h625M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_26P : ℕ := v626P
theorem oc3076_26P : packLarge ((2:ℤ)^4545) 3076 ({5,11,13} : Finset ℕ) outer3076 1 ≡ (ov3076_26P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h202P h302P h410P h526P h626P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_26M : ℕ := v626M
theorem oc3076_26M : packLarge ((2:ℤ)^4545) 3076 ({5,11,13} : Finset ℕ) outer3076 (-1) ≡ (ov3076_26M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h202M h302M h410M h526M h626M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_27P : ℕ := v627P
theorem oc3076_27P : packLarge ((2:ℤ)^4545) 3076 ({3,5,11,13} : Finset ℕ) outer3076 1 ≡ (ov3076_27P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h203P h303P h411P h527P h627P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_27M : ℕ := v627M
theorem oc3076_27M : packLarge ((2:ℤ)^4545) 3076 ({3,5,11,13} : Finset ℕ) outer3076 (-1) ≡ (ov3076_27M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h203M h303M h411M h527M h627M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_28P : ℕ := v628P
theorem oc3076_28P : packLarge ((2:ℤ)^4545) 3076 ({7,11,13} : Finset ℕ) outer3076 1 ≡ (ov3076_28P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h200P h304P h412P h528P h628P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_28M : ℕ := v628M
theorem oc3076_28M : packLarge ((2:ℤ)^4545) 3076 ({7,11,13} : Finset ℕ) outer3076 (-1) ≡ (ov3076_28M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h200M h304M h412M h528M h628M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_29P : ℕ := v629P
theorem oc3076_29P : packLarge ((2:ℤ)^4545) 3076 ({3,7,11,13} : Finset ℕ) outer3076 1 ≡ (ov3076_29P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h201P h305P h413P h529P h629P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_29M : ℕ := v629M
theorem oc3076_29M : packLarge ((2:ℤ)^4545) 3076 ({3,7,11,13} : Finset ℕ) outer3076 (-1) ≡ (ov3076_29M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h201M h305M h413M h529M h629M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_30P : ℕ := v630P
theorem oc3076_30P : packLarge ((2:ℤ)^4545) 3076 ({5,7,11,13} : Finset ℕ) outer3076 1 ≡ (ov3076_30P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h202P h306P h414P h530P h630P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_30M : ℕ := v630M
theorem oc3076_30M : packLarge ((2:ℤ)^4545) 3076 ({5,7,11,13} : Finset ℕ) outer3076 (-1) ≡ (ov3076_30M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h202M h306M h414M h530M h630M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_31P : ℕ := v631P
theorem oc3076_31P : packLarge ((2:ℤ)^4545) 3076 ({3,5,7,11,13} : Finset ℕ) outer3076 1 ≡ (ov3076_31P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h203P h307P h415P h531P h631P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_31M : ℕ := v631M
theorem oc3076_31M : packLarge ((2:ℤ)^4545) 3076 ({3,5,7,11,13} : Finset ℕ) outer3076 (-1) ≡ (ov3076_31M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h203M h307M h415M h531M h631M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_32P : ℕ := v632P
theorem oc3076_32P : packLarge ((2:ℤ)^4545) 3076 ({17} : Finset ℕ) outer3076 1 ≡ (ov3076_32P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h200P h300P h400P h500P h632P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_32M : ℕ := v632M
theorem oc3076_32M : packLarge ((2:ℤ)^4545) 3076 ({17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_32M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h200M h300M h400M h500M h632M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_33P : ℕ := v633P
theorem oc3076_33P : packLarge ((2:ℤ)^4545) 3076 ({3,17} : Finset ℕ) outer3076 1 ≡ (ov3076_33P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h201P h301P h401P h501P h633P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_33M : ℕ := v633M
theorem oc3076_33M : packLarge ((2:ℤ)^4545) 3076 ({3,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_33M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h201M h301M h401M h501M h633M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_34P : ℕ := v634P
theorem oc3076_34P : packLarge ((2:ℤ)^4545) 3076 ({5,17} : Finset ℕ) outer3076 1 ≡ (ov3076_34P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h202P h302P h402P h502P h634P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_34M : ℕ := v634M
theorem oc3076_34M : packLarge ((2:ℤ)^4545) 3076 ({5,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_34M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h202M h302M h402M h502M h634M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_35P : ℕ := v635P
theorem oc3076_35P : packLarge ((2:ℤ)^4545) 3076 ({3,5,17} : Finset ℕ) outer3076 1 ≡ (ov3076_35P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h203P h303P h403P h503P h635P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_35M : ℕ := v635M
theorem oc3076_35M : packLarge ((2:ℤ)^4545) 3076 ({3,5,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_35M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h203M h303M h403M h503M h635M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_36P : ℕ := v636P
theorem oc3076_36P : packLarge ((2:ℤ)^4545) 3076 ({7,17} : Finset ℕ) outer3076 1 ≡ (ov3076_36P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h200P h304P h404P h504P h636P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_36M : ℕ := v636M
theorem oc3076_36M : packLarge ((2:ℤ)^4545) 3076 ({7,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_36M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h200M h304M h404M h504M h636M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_37P : ℕ := v637P
theorem oc3076_37P : packLarge ((2:ℤ)^4545) 3076 ({3,7,17} : Finset ℕ) outer3076 1 ≡ (ov3076_37P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h201P h305P h405P h505P h637P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_37M : ℕ := v637M
theorem oc3076_37M : packLarge ((2:ℤ)^4545) 3076 ({3,7,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_37M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h201M h305M h405M h505M h637M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_38P : ℕ := v638P
theorem oc3076_38P : packLarge ((2:ℤ)^4545) 3076 ({5,7,17} : Finset ℕ) outer3076 1 ≡ (ov3076_38P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h202P h306P h406P h506P h638P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_38M : ℕ := v638M
theorem oc3076_38M : packLarge ((2:ℤ)^4545) 3076 ({5,7,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_38M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h202M h306M h406M h506M h638M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_39P : ℕ := v639P
theorem oc3076_39P : packLarge ((2:ℤ)^4545) 3076 ({3,5,7,17} : Finset ℕ) outer3076 1 ≡ (ov3076_39P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h203P h307P h407P h507P h639P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_39M : ℕ := v639M
theorem oc3076_39M : packLarge ((2:ℤ)^4545) 3076 ({3,5,7,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_39M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h203M h307M h407M h507M h639M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_40P : ℕ := v640P
theorem oc3076_40P : packLarge ((2:ℤ)^4545) 3076 ({11,17} : Finset ℕ) outer3076 1 ≡ (ov3076_40P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h200P h300P h408P h508P h640P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_40M : ℕ := v640M
theorem oc3076_40M : packLarge ((2:ℤ)^4545) 3076 ({11,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_40M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h200M h300M h408M h508M h640M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_41P : ℕ := v641P
theorem oc3076_41P : packLarge ((2:ℤ)^4545) 3076 ({3,11,17} : Finset ℕ) outer3076 1 ≡ (ov3076_41P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h201P h301P h409P h509P h641P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_41M : ℕ := v641M
theorem oc3076_41M : packLarge ((2:ℤ)^4545) 3076 ({3,11,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_41M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h201M h301M h409M h509M h641M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_42P : ℕ := v642P
theorem oc3076_42P : packLarge ((2:ℤ)^4545) 3076 ({5,11,17} : Finset ℕ) outer3076 1 ≡ (ov3076_42P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h202P h302P h410P h510P h642P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_42M : ℕ := v642M
theorem oc3076_42M : packLarge ((2:ℤ)^4545) 3076 ({5,11,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_42M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h202M h302M h410M h510M h642M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_43P : ℕ := v643P
theorem oc3076_43P : packLarge ((2:ℤ)^4545) 3076 ({3,5,11,17} : Finset ℕ) outer3076 1 ≡ (ov3076_43P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h203P h303P h411P h511P h643P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_43M : ℕ := v643M
theorem oc3076_43M : packLarge ((2:ℤ)^4545) 3076 ({3,5,11,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_43M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h203M h303M h411M h511M h643M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_44P : ℕ := v644P
theorem oc3076_44P : packLarge ((2:ℤ)^4545) 3076 ({7,11,17} : Finset ℕ) outer3076 1 ≡ (ov3076_44P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h200P h304P h412P h512P h644P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_44M : ℕ := v644M
theorem oc3076_44M : packLarge ((2:ℤ)^4545) 3076 ({7,11,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_44M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h200M h304M h412M h512M h644M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_45P : ℕ := v645P
theorem oc3076_45P : packLarge ((2:ℤ)^4545) 3076 ({3,7,11,17} : Finset ℕ) outer3076 1 ≡ (ov3076_45P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h201P h305P h413P h513P h645P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_45M : ℕ := v645M
theorem oc3076_45M : packLarge ((2:ℤ)^4545) 3076 ({3,7,11,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_45M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h201M h305M h413M h513M h645M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_46P : ℕ := v646P
theorem oc3076_46P : packLarge ((2:ℤ)^4545) 3076 ({5,7,11,17} : Finset ℕ) outer3076 1 ≡ (ov3076_46P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h202P h306P h414P h514P h646P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_46M : ℕ := v646M
theorem oc3076_46M : packLarge ((2:ℤ)^4545) 3076 ({5,7,11,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_46M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h202M h306M h414M h514M h646M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_47P : ℕ := v647P
theorem oc3076_47P : packLarge ((2:ℤ)^4545) 3076 ({3,5,7,11,17} : Finset ℕ) outer3076 1 ≡ (ov3076_47P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h203P h307P h415P h515P h647P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_47M : ℕ := v647M
theorem oc3076_47M : packLarge ((2:ℤ)^4545) 3076 ({3,5,7,11,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_47M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h203M h307M h415M h515M h647M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_48P : ℕ := v648P
theorem oc3076_48P : packLarge ((2:ℤ)^4545) 3076 ({13,17} : Finset ℕ) outer3076 1 ≡ (ov3076_48P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h200P h300P h400P h516P h648P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_48M : ℕ := v648M
theorem oc3076_48M : packLarge ((2:ℤ)^4545) 3076 ({13,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_48M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h200M h300M h400M h516M h648M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_49P : ℕ := v649P
theorem oc3076_49P : packLarge ((2:ℤ)^4545) 3076 ({3,13,17} : Finset ℕ) outer3076 1 ≡ (ov3076_49P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h201P h301P h401P h517P h649P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_49M : ℕ := v649M
theorem oc3076_49M : packLarge ((2:ℤ)^4545) 3076 ({3,13,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_49M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h201M h301M h401M h517M h649M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_50P : ℕ := v650P
theorem oc3076_50P : packLarge ((2:ℤ)^4545) 3076 ({5,13,17} : Finset ℕ) outer3076 1 ≡ (ov3076_50P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h202P h302P h402P h518P h650P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_50M : ℕ := v650M
theorem oc3076_50M : packLarge ((2:ℤ)^4545) 3076 ({5,13,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_50M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h202M h302M h402M h518M h650M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_51P : ℕ := v651P
theorem oc3076_51P : packLarge ((2:ℤ)^4545) 3076 ({3,5,13,17} : Finset ℕ) outer3076 1 ≡ (ov3076_51P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h203P h303P h403P h519P h651P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_51M : ℕ := v651M
theorem oc3076_51M : packLarge ((2:ℤ)^4545) 3076 ({3,5,13,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_51M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h203M h303M h403M h519M h651M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_52P : ℕ := v652P
theorem oc3076_52P : packLarge ((2:ℤ)^4545) 3076 ({7,13,17} : Finset ℕ) outer3076 1 ≡ (ov3076_52P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h200P h304P h404P h520P h652P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_52M : ℕ := v652M
theorem oc3076_52M : packLarge ((2:ℤ)^4545) 3076 ({7,13,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_52M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h200M h304M h404M h520M h652M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_53P : ℕ := v653P
theorem oc3076_53P : packLarge ((2:ℤ)^4545) 3076 ({3,7,13,17} : Finset ℕ) outer3076 1 ≡ (ov3076_53P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h201P h305P h405P h521P h653P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_53M : ℕ := v653M
theorem oc3076_53M : packLarge ((2:ℤ)^4545) 3076 ({3,7,13,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_53M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h201M h305M h405M h521M h653M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_54P : ℕ := v654P
theorem oc3076_54P : packLarge ((2:ℤ)^4545) 3076 ({5,7,13,17} : Finset ℕ) outer3076 1 ≡ (ov3076_54P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h202P h306P h406P h522P h654P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_54M : ℕ := v654M
theorem oc3076_54M : packLarge ((2:ℤ)^4545) 3076 ({5,7,13,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_54M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h202M h306M h406M h522M h654M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_55P : ℕ := v655P
theorem oc3076_55P : packLarge ((2:ℤ)^4545) 3076 ({3,5,7,13,17} : Finset ℕ) outer3076 1 ≡ (ov3076_55P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h203P h307P h407P h523P h655P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_55M : ℕ := v655M
theorem oc3076_55M : packLarge ((2:ℤ)^4545) 3076 ({3,5,7,13,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_55M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h203M h307M h407M h523M h655M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_56P : ℕ := v656P
theorem oc3076_56P : packLarge ((2:ℤ)^4545) 3076 ({11,13,17} : Finset ℕ) outer3076 1 ≡ (ov3076_56P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h200P h300P h408P h524P h656P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_56M : ℕ := v656M
theorem oc3076_56M : packLarge ((2:ℤ)^4545) 3076 ({11,13,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_56M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h200M h300M h408M h524M h656M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_57P : ℕ := v657P
theorem oc3076_57P : packLarge ((2:ℤ)^4545) 3076 ({3,11,13,17} : Finset ℕ) outer3076 1 ≡ (ov3076_57P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h201P h301P h409P h525P h657P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_57M : ℕ := v657M
theorem oc3076_57M : packLarge ((2:ℤ)^4545) 3076 ({3,11,13,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_57M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h201M h301M h409M h525M h657M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_58P : ℕ := v658P
theorem oc3076_58P : packLarge ((2:ℤ)^4545) 3076 ({5,11,13,17} : Finset ℕ) outer3076 1 ≡ (ov3076_58P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h202P h302P h410P h526P h658P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_58M : ℕ := v658M
theorem oc3076_58M : packLarge ((2:ℤ)^4545) 3076 ({5,11,13,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_58M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h202M h302M h410M h526M h658M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_59P : ℕ := v659P
theorem oc3076_59P : packLarge ((2:ℤ)^4545) 3076 ({3,5,11,13,17} : Finset ℕ) outer3076 1 ≡ (ov3076_59P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h203P h303P h411P h527P h659P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_59M : ℕ := v659M
theorem oc3076_59M : packLarge ((2:ℤ)^4545) 3076 ({3,5,11,13,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_59M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h203M h303M h411M h527M h659M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_60P : ℕ := v660P
theorem oc3076_60P : packLarge ((2:ℤ)^4545) 3076 ({7,11,13,17} : Finset ℕ) outer3076 1 ≡ (ov3076_60P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h200P h304P h412P h528P h660P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_60M : ℕ := v660M
theorem oc3076_60M : packLarge ((2:ℤ)^4545) 3076 ({7,11,13,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_60M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h200M h304M h412M h528M h660M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_61P : ℕ := v661P
theorem oc3076_61P : packLarge ((2:ℤ)^4545) 3076 ({3,7,11,13,17} : Finset ℕ) outer3076 1 ≡ (ov3076_61P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h201P h305P h413P h529P h661P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_61M : ℕ := v661M
theorem oc3076_61M : packLarge ((2:ℤ)^4545) 3076 ({3,7,11,13,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_61M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h201M h305M h413M h529M h661M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_62P : ℕ := v662P
theorem oc3076_62P : packLarge ((2:ℤ)^4545) 3076 ({5,7,11,13,17} : Finset ℕ) outer3076 1 ≡ (ov3076_62P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h100P h202P h306P h414P h530P h662P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_62M : ℕ := v662M
theorem oc3076_62M : packLarge ((2:ℤ)^4545) 3076 ({5,7,11,13,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_62M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h100M h202M h306M h414M h530M h662M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_63P : ℕ := v663P
theorem oc3076_63P : packLarge ((2:ℤ)^4545) 3076 ({3,5,7,11,13,17} : Finset ℕ) outer3076 1 ≡ (ov3076_63P : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000P h101P h203P h307P h415P h531P h663P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
noncomputable def ov3076_63M : ℕ := v663M
theorem oc3076_63M : packLarge ((2:ℤ)^4545) 3076 ({3,5,7,11,13,17} : Finset ℕ) outer3076 (-1) ≡ (ov3076_63M : ℤ) [ZMOD ((2:ℤ)^4545)^(3076+1)] := by
  exact oj3076 (by decide) (by decide) h000M h101M h203M h307M h415M h531M h663M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
end Moeller

namespace Moeller

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_00P := eval% Job.parTurbo (makeJob3076 [] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_00P : rawBlock ∅ (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_00P := by
  refine (blockJob3076 [] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_00P).trans ?_
  refine Job.certTurbo (makeJob3076 [] 1) data3076_00P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_00M := eval% Job.parTurbo (makeJob3076 [] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_00M : rawBlock ∅ (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_00M := by
  refine (blockJob3076 [] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_00M).trans ?_
  refine Job.certTurbo (makeJob3076 [] (-1)) data3076_00M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_01P := eval% Job.parTurbo (makeJob3076 [3] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_01P : rawBlock {3} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_01P := by
  refine (blockJob3076 [3] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_01P).trans ?_
  refine Job.certTurbo (makeJob3076 [3] 1) data3076_01P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_01M := eval% Job.parTurbo (makeJob3076 [3] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_01M : rawBlock {3} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_01M := by
  refine (blockJob3076 [3] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_01M).trans ?_
  refine Job.certTurbo (makeJob3076 [3] (-1)) data3076_01M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_02P := eval% Job.parTurbo (makeJob3076 [5] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_02P : rawBlock {5} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_02P := by
  refine (blockJob3076 [5] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_02P).trans ?_
  refine Job.certTurbo (makeJob3076 [5] 1) data3076_02P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_02M := eval% Job.parTurbo (makeJob3076 [5] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_02M : rawBlock {5} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_02M := by
  refine (blockJob3076 [5] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_02M).trans ?_
  refine Job.certTurbo (makeJob3076 [5] (-1)) data3076_02M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_03P := eval% Job.parTurbo (makeJob3076 [3,5] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_03P : rawBlock {3,5} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_03P := by
  refine (blockJob3076 [3,5] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_03P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5] 1) data3076_03P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_03M := eval% Job.parTurbo (makeJob3076 [3,5] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_03M : rawBlock {3,5} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_03M := by
  refine (blockJob3076 [3,5] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_03M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5] (-1)) data3076_03M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_04P := eval% Job.parTurbo (makeJob3076 [7] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_04P : rawBlock {7} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_04P := by
  refine (blockJob3076 [7] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_04P).trans ?_
  refine Job.certTurbo (makeJob3076 [7] 1) data3076_04P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_04M := eval% Job.parTurbo (makeJob3076 [7] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_04M : rawBlock {7} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_04M := by
  refine (blockJob3076 [7] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_04M).trans ?_
  refine Job.certTurbo (makeJob3076 [7] (-1)) data3076_04M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_05P := eval% Job.parTurbo (makeJob3076 [3,7] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_05P : rawBlock {3,7} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_05P := by
  refine (blockJob3076 [3,7] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_05P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,7] 1) data3076_05P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_05M := eval% Job.parTurbo (makeJob3076 [3,7] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_05M : rawBlock {3,7} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_05M := by
  refine (blockJob3076 [3,7] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_05M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,7] (-1)) data3076_05M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_06P := eval% Job.parTurbo (makeJob3076 [5,7] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_06P : rawBlock {5,7} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_06P := by
  refine (blockJob3076 [5,7] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_06P).trans ?_
  refine Job.certTurbo (makeJob3076 [5,7] 1) data3076_06P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_06M := eval% Job.parTurbo (makeJob3076 [5,7] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_06M : rawBlock {5,7} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_06M := by
  refine (blockJob3076 [5,7] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_06M).trans ?_
  refine Job.certTurbo (makeJob3076 [5,7] (-1)) data3076_06M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_07P := eval% Job.parTurbo (makeJob3076 [3,5,7] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_07P : rawBlock {3,5,7} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_07P := by
  refine (blockJob3076 [3,5,7] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_07P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,7] 1) data3076_07P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_07M := eval% Job.parTurbo (makeJob3076 [3,5,7] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_07M : rawBlock {3,5,7} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_07M := by
  refine (blockJob3076 [3,5,7] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_07M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,7] (-1)) data3076_07M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_08P := eval% Job.parTurbo (makeJob3076 [11] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_08P : rawBlock {11} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_08P := by
  refine (blockJob3076 [11] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_08P).trans ?_
  refine Job.certTurbo (makeJob3076 [11] 1) data3076_08P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_08M := eval% Job.parTurbo (makeJob3076 [11] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_08M : rawBlock {11} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_08M := by
  refine (blockJob3076 [11] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_08M).trans ?_
  refine Job.certTurbo (makeJob3076 [11] (-1)) data3076_08M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_09P := eval% Job.parTurbo (makeJob3076 [3,11] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_09P : rawBlock {3,11} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_09P := by
  refine (blockJob3076 [3,11] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_09P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,11] 1) data3076_09P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_09M := eval% Job.parTurbo (makeJob3076 [3,11] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_09M : rawBlock {3,11} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_09M := by
  refine (blockJob3076 [3,11] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_09M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,11] (-1)) data3076_09M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_10P := eval% Job.parTurbo (makeJob3076 [5,11] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_10P : rawBlock {5,11} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_10P := by
  refine (blockJob3076 [5,11] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_10P).trans ?_
  refine Job.certTurbo (makeJob3076 [5,11] 1) data3076_10P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_10M := eval% Job.parTurbo (makeJob3076 [5,11] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_10M : rawBlock {5,11} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_10M := by
  refine (blockJob3076 [5,11] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_10M).trans ?_
  refine Job.certTurbo (makeJob3076 [5,11] (-1)) data3076_10M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_11P := eval% Job.parTurbo (makeJob3076 [3,5,11] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_11P : rawBlock {3,5,11} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_11P := by
  refine (blockJob3076 [3,5,11] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_11P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,11] 1) data3076_11P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_11M := eval% Job.parTurbo (makeJob3076 [3,5,11] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_11M : rawBlock {3,5,11} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_11M := by
  refine (blockJob3076 [3,5,11] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_11M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,11] (-1)) data3076_11M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_12P := eval% Job.parTurbo (makeJob3076 [7,11] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_12P : rawBlock {7,11} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_12P := by
  refine (blockJob3076 [7,11] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_12P).trans ?_
  refine Job.certTurbo (makeJob3076 [7,11] 1) data3076_12P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_12M := eval% Job.parTurbo (makeJob3076 [7,11] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_12M : rawBlock {7,11} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_12M := by
  refine (blockJob3076 [7,11] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_12M).trans ?_
  refine Job.certTurbo (makeJob3076 [7,11] (-1)) data3076_12M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_13P := eval% Job.parTurbo (makeJob3076 [3,7,11] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_13P : rawBlock {3,7,11} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_13P := by
  refine (blockJob3076 [3,7,11] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_13P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,7,11] 1) data3076_13P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_13M := eval% Job.parTurbo (makeJob3076 [3,7,11] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_13M : rawBlock {3,7,11} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_13M := by
  refine (blockJob3076 [3,7,11] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_13M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,7,11] (-1)) data3076_13M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_14P := eval% Job.parTurbo (makeJob3076 [5,7,11] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_14P : rawBlock {5,7,11} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_14P := by
  refine (blockJob3076 [5,7,11] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_14P).trans ?_
  refine Job.certTurbo (makeJob3076 [5,7,11] 1) data3076_14P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_14M := eval% Job.parTurbo (makeJob3076 [5,7,11] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_14M : rawBlock {5,7,11} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_14M := by
  refine (blockJob3076 [5,7,11] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_14M).trans ?_
  refine Job.certTurbo (makeJob3076 [5,7,11] (-1)) data3076_14M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_15P := eval% Job.parTurbo (makeJob3076 [3,5,7,11] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_15P : rawBlock {3,5,7,11} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_15P := by
  refine (blockJob3076 [3,5,7,11] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_15P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,7,11] 1) data3076_15P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_15M := eval% Job.parTurbo (makeJob3076 [3,5,7,11] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_15M : rawBlock {3,5,7,11} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_15M := by
  refine (blockJob3076 [3,5,7,11] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_15M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,7,11] (-1)) data3076_15M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_16P := eval% Job.parTurbo (makeJob3076 [13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_16P : rawBlock {13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_16P := by
  refine (blockJob3076 [13] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_16P).trans ?_
  refine Job.certTurbo (makeJob3076 [13] 1) data3076_16P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_16M := eval% Job.parTurbo (makeJob3076 [13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_16M : rawBlock {13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_16M := by
  refine (blockJob3076 [13] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_16M).trans ?_
  refine Job.certTurbo (makeJob3076 [13] (-1)) data3076_16M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_17P := eval% Job.parTurbo (makeJob3076 [3,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_17P : rawBlock {3,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_17P := by
  refine (blockJob3076 [3,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_17P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,13] 1) data3076_17P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_17M := eval% Job.parTurbo (makeJob3076 [3,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_17M : rawBlock {3,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_17M := by
  refine (blockJob3076 [3,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_17M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,13] (-1)) data3076_17M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_18P := eval% Job.parTurbo (makeJob3076 [5,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_18P : rawBlock {5,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_18P := by
  refine (blockJob3076 [5,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_18P).trans ?_
  refine Job.certTurbo (makeJob3076 [5,13] 1) data3076_18P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_18M := eval% Job.parTurbo (makeJob3076 [5,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_18M : rawBlock {5,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_18M := by
  refine (blockJob3076 [5,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_18M).trans ?_
  refine Job.certTurbo (makeJob3076 [5,13] (-1)) data3076_18M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_19P := eval% Job.parTurbo (makeJob3076 [3,5,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_19P : rawBlock {3,5,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_19P := by
  refine (blockJob3076 [3,5,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_19P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,13] 1) data3076_19P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_19M := eval% Job.parTurbo (makeJob3076 [3,5,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_19M : rawBlock {3,5,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_19M := by
  refine (blockJob3076 [3,5,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_19M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,13] (-1)) data3076_19M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_20P := eval% Job.parTurbo (makeJob3076 [7,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_20P : rawBlock {7,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_20P := by
  refine (blockJob3076 [7,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_20P).trans ?_
  refine Job.certTurbo (makeJob3076 [7,13] 1) data3076_20P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_20M := eval% Job.parTurbo (makeJob3076 [7,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_20M : rawBlock {7,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_20M := by
  refine (blockJob3076 [7,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_20M).trans ?_
  refine Job.certTurbo (makeJob3076 [7,13] (-1)) data3076_20M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_21P := eval% Job.parTurbo (makeJob3076 [3,7,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_21P : rawBlock {3,7,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_21P := by
  refine (blockJob3076 [3,7,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_21P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,7,13] 1) data3076_21P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_21M := eval% Job.parTurbo (makeJob3076 [3,7,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_21M : rawBlock {3,7,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_21M := by
  refine (blockJob3076 [3,7,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_21M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,7,13] (-1)) data3076_21M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_22P := eval% Job.parTurbo (makeJob3076 [5,7,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_22P : rawBlock {5,7,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_22P := by
  refine (blockJob3076 [5,7,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_22P).trans ?_
  refine Job.certTurbo (makeJob3076 [5,7,13] 1) data3076_22P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_22M := eval% Job.parTurbo (makeJob3076 [5,7,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_22M : rawBlock {5,7,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_22M := by
  refine (blockJob3076 [5,7,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_22M).trans ?_
  refine Job.certTurbo (makeJob3076 [5,7,13] (-1)) data3076_22M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_23P := eval% Job.parTurbo (makeJob3076 [3,5,7,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_23P : rawBlock {3,5,7,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_23P := by
  refine (blockJob3076 [3,5,7,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_23P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,7,13] 1) data3076_23P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_23M := eval% Job.parTurbo (makeJob3076 [3,5,7,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_23M : rawBlock {3,5,7,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_23M := by
  refine (blockJob3076 [3,5,7,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_23M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,7,13] (-1)) data3076_23M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_24P := eval% Job.parTurbo (makeJob3076 [11,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_24P : rawBlock {11,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_24P := by
  refine (blockJob3076 [11,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_24P).trans ?_
  refine Job.certTurbo (makeJob3076 [11,13] 1) data3076_24P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_24M := eval% Job.parTurbo (makeJob3076 [11,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_24M : rawBlock {11,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_24M := by
  refine (blockJob3076 [11,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_24M).trans ?_
  refine Job.certTurbo (makeJob3076 [11,13] (-1)) data3076_24M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_25P := eval% Job.parTurbo (makeJob3076 [3,11,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_25P : rawBlock {3,11,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_25P := by
  refine (blockJob3076 [3,11,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_25P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,11,13] 1) data3076_25P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_25M := eval% Job.parTurbo (makeJob3076 [3,11,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_25M : rawBlock {3,11,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_25M := by
  refine (blockJob3076 [3,11,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_25M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,11,13] (-1)) data3076_25M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_26P := eval% Job.parTurbo (makeJob3076 [5,11,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_26P : rawBlock {5,11,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_26P := by
  refine (blockJob3076 [5,11,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_26P).trans ?_
  refine Job.certTurbo (makeJob3076 [5,11,13] 1) data3076_26P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_26M := eval% Job.parTurbo (makeJob3076 [5,11,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_26M : rawBlock {5,11,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_26M := by
  refine (blockJob3076 [5,11,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_26M).trans ?_
  refine Job.certTurbo (makeJob3076 [5,11,13] (-1)) data3076_26M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_27P := eval% Job.parTurbo (makeJob3076 [3,5,11,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_27P : rawBlock {3,5,11,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_27P := by
  refine (blockJob3076 [3,5,11,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_27P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,11,13] 1) data3076_27P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_27M := eval% Job.parTurbo (makeJob3076 [3,5,11,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_27M : rawBlock {3,5,11,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_27M := by
  refine (blockJob3076 [3,5,11,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_27M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,11,13] (-1)) data3076_27M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_28P := eval% Job.parTurbo (makeJob3076 [7,11,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_28P : rawBlock {7,11,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_28P := by
  refine (blockJob3076 [7,11,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_28P).trans ?_
  refine Job.certTurbo (makeJob3076 [7,11,13] 1) data3076_28P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_28M := eval% Job.parTurbo (makeJob3076 [7,11,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_28M : rawBlock {7,11,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_28M := by
  refine (blockJob3076 [7,11,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_28M).trans ?_
  refine Job.certTurbo (makeJob3076 [7,11,13] (-1)) data3076_28M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_29P := eval% Job.parTurbo (makeJob3076 [3,7,11,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_29P : rawBlock {3,7,11,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_29P := by
  refine (blockJob3076 [3,7,11,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_29P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,7,11,13] 1) data3076_29P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_29M := eval% Job.parTurbo (makeJob3076 [3,7,11,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_29M : rawBlock {3,7,11,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_29M := by
  refine (blockJob3076 [3,7,11,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_29M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,7,11,13] (-1)) data3076_29M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_30P := eval% Job.parTurbo (makeJob3076 [5,7,11,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_30P : rawBlock {5,7,11,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_30P := by
  refine (blockJob3076 [5,7,11,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_30P).trans ?_
  refine Job.certTurbo (makeJob3076 [5,7,11,13] 1) data3076_30P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_30M := eval% Job.parTurbo (makeJob3076 [5,7,11,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_30M : rawBlock {5,7,11,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_30M := by
  refine (blockJob3076 [5,7,11,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_30M).trans ?_
  refine Job.certTurbo (makeJob3076 [5,7,11,13] (-1)) data3076_30M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_31P := eval% Job.parTurbo (makeJob3076 [3,5,7,11,13] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_31P : rawBlock {3,5,7,11,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_31P := by
  refine (blockJob3076 [3,5,7,11,13] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_31P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,7,11,13] 1) data3076_31P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_31M := eval% Job.parTurbo (makeJob3076 [3,5,7,11,13] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_31M : rawBlock {3,5,7,11,13} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_31M := by
  refine (blockJob3076 [3,5,7,11,13] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_31M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,7,11,13] (-1)) data3076_31M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_32P := eval% Job.parTurbo (makeJob3076 [17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_32P : rawBlock {17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_32P := by
  refine (blockJob3076 [17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_32P).trans ?_
  refine Job.certTurbo (makeJob3076 [17] 1) data3076_32P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_32M := eval% Job.parTurbo (makeJob3076 [17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_32M : rawBlock {17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_32M := by
  refine (blockJob3076 [17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_32M).trans ?_
  refine Job.certTurbo (makeJob3076 [17] (-1)) data3076_32M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_33P := eval% Job.parTurbo (makeJob3076 [3,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_33P : rawBlock {3,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_33P := by
  refine (blockJob3076 [3,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_33P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,17] 1) data3076_33P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_33M := eval% Job.parTurbo (makeJob3076 [3,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_33M : rawBlock {3,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_33M := by
  refine (blockJob3076 [3,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_33M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,17] (-1)) data3076_33M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_34P := eval% Job.parTurbo (makeJob3076 [5,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_34P : rawBlock {5,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_34P := by
  refine (blockJob3076 [5,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_34P).trans ?_
  refine Job.certTurbo (makeJob3076 [5,17] 1) data3076_34P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_34M := eval% Job.parTurbo (makeJob3076 [5,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_34M : rawBlock {5,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_34M := by
  refine (blockJob3076 [5,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_34M).trans ?_
  refine Job.certTurbo (makeJob3076 [5,17] (-1)) data3076_34M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_35P := eval% Job.parTurbo (makeJob3076 [3,5,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_35P : rawBlock {3,5,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_35P := by
  refine (blockJob3076 [3,5,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_35P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,17] 1) data3076_35P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_35M := eval% Job.parTurbo (makeJob3076 [3,5,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_35M : rawBlock {3,5,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_35M := by
  refine (blockJob3076 [3,5,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_35M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,17] (-1)) data3076_35M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_36P := eval% Job.parTurbo (makeJob3076 [7,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_36P : rawBlock {7,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_36P := by
  refine (blockJob3076 [7,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_36P).trans ?_
  refine Job.certTurbo (makeJob3076 [7,17] 1) data3076_36P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_36M := eval% Job.parTurbo (makeJob3076 [7,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_36M : rawBlock {7,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_36M := by
  refine (blockJob3076 [7,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_36M).trans ?_
  refine Job.certTurbo (makeJob3076 [7,17] (-1)) data3076_36M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_37P := eval% Job.parTurbo (makeJob3076 [3,7,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_37P : rawBlock {3,7,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_37P := by
  refine (blockJob3076 [3,7,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_37P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,7,17] 1) data3076_37P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_37M := eval% Job.parTurbo (makeJob3076 [3,7,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_37M : rawBlock {3,7,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_37M := by
  refine (blockJob3076 [3,7,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_37M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,7,17] (-1)) data3076_37M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_38P := eval% Job.parTurbo (makeJob3076 [5,7,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_38P : rawBlock {5,7,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_38P := by
  refine (blockJob3076 [5,7,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_38P).trans ?_
  refine Job.certTurbo (makeJob3076 [5,7,17] 1) data3076_38P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_38M := eval% Job.parTurbo (makeJob3076 [5,7,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_38M : rawBlock {5,7,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_38M := by
  refine (blockJob3076 [5,7,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_38M).trans ?_
  refine Job.certTurbo (makeJob3076 [5,7,17] (-1)) data3076_38M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_39P := eval% Job.parTurbo (makeJob3076 [3,5,7,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_39P : rawBlock {3,5,7,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_39P := by
  refine (blockJob3076 [3,5,7,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_39P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,7,17] 1) data3076_39P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_39M := eval% Job.parTurbo (makeJob3076 [3,5,7,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_39M : rawBlock {3,5,7,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_39M := by
  refine (blockJob3076 [3,5,7,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_39M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,7,17] (-1)) data3076_39M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_40P := eval% Job.parTurbo (makeJob3076 [11,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_40P : rawBlock {11,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_40P := by
  refine (blockJob3076 [11,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_40P).trans ?_
  refine Job.certTurbo (makeJob3076 [11,17] 1) data3076_40P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_40M := eval% Job.parTurbo (makeJob3076 [11,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_40M : rawBlock {11,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_40M := by
  refine (blockJob3076 [11,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_40M).trans ?_
  refine Job.certTurbo (makeJob3076 [11,17] (-1)) data3076_40M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_41P := eval% Job.parTurbo (makeJob3076 [3,11,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_41P : rawBlock {3,11,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_41P := by
  refine (blockJob3076 [3,11,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_41P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,11,17] 1) data3076_41P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_41M := eval% Job.parTurbo (makeJob3076 [3,11,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_41M : rawBlock {3,11,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_41M := by
  refine (blockJob3076 [3,11,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_41M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,11,17] (-1)) data3076_41M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_42P := eval% Job.parTurbo (makeJob3076 [5,11,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_42P : rawBlock {5,11,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_42P := by
  refine (blockJob3076 [5,11,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_42P).trans ?_
  refine Job.certTurbo (makeJob3076 [5,11,17] 1) data3076_42P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_42M := eval% Job.parTurbo (makeJob3076 [5,11,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_42M : rawBlock {5,11,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_42M := by
  refine (blockJob3076 [5,11,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_42M).trans ?_
  refine Job.certTurbo (makeJob3076 [5,11,17] (-1)) data3076_42M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_43P := eval% Job.parTurbo (makeJob3076 [3,5,11,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_43P : rawBlock {3,5,11,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_43P := by
  refine (blockJob3076 [3,5,11,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_43P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,11,17] 1) data3076_43P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_43M := eval% Job.parTurbo (makeJob3076 [3,5,11,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_43M : rawBlock {3,5,11,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_43M := by
  refine (blockJob3076 [3,5,11,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_43M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,11,17] (-1)) data3076_43M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_44P := eval% Job.parTurbo (makeJob3076 [7,11,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_44P : rawBlock {7,11,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_44P := by
  refine (blockJob3076 [7,11,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_44P).trans ?_
  refine Job.certTurbo (makeJob3076 [7,11,17] 1) data3076_44P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_44M := eval% Job.parTurbo (makeJob3076 [7,11,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_44M : rawBlock {7,11,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_44M := by
  refine (blockJob3076 [7,11,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_44M).trans ?_
  refine Job.certTurbo (makeJob3076 [7,11,17] (-1)) data3076_44M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_45P := eval% Job.parTurbo (makeJob3076 [3,7,11,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_45P : rawBlock {3,7,11,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_45P := by
  refine (blockJob3076 [3,7,11,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_45P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,7,11,17] 1) data3076_45P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_45M := eval% Job.parTurbo (makeJob3076 [3,7,11,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_45M : rawBlock {3,7,11,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_45M := by
  refine (blockJob3076 [3,7,11,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_45M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,7,11,17] (-1)) data3076_45M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_46P := eval% Job.parTurbo (makeJob3076 [5,7,11,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_46P : rawBlock {5,7,11,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_46P := by
  refine (blockJob3076 [5,7,11,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_46P).trans ?_
  refine Job.certTurbo (makeJob3076 [5,7,11,17] 1) data3076_46P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_46M := eval% Job.parTurbo (makeJob3076 [5,7,11,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_46M : rawBlock {5,7,11,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_46M := by
  refine (blockJob3076 [5,7,11,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_46M).trans ?_
  refine Job.certTurbo (makeJob3076 [5,7,11,17] (-1)) data3076_46M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_47P := eval% Job.parTurbo (makeJob3076 [3,5,7,11,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_47P : rawBlock {3,5,7,11,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_47P := by
  refine (blockJob3076 [3,5,7,11,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_47P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,7,11,17] 1) data3076_47P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_47M := eval% Job.parTurbo (makeJob3076 [3,5,7,11,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_47M : rawBlock {3,5,7,11,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_47M := by
  refine (blockJob3076 [3,5,7,11,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_47M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,7,11,17] (-1)) data3076_47M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_48P := eval% Job.parTurbo (makeJob3076 [13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_48P : rawBlock {13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_48P := by
  refine (blockJob3076 [13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_48P).trans ?_
  refine Job.certTurbo (makeJob3076 [13,17] 1) data3076_48P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_48M := eval% Job.parTurbo (makeJob3076 [13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_48M : rawBlock {13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_48M := by
  refine (blockJob3076 [13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_48M).trans ?_
  refine Job.certTurbo (makeJob3076 [13,17] (-1)) data3076_48M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_49P := eval% Job.parTurbo (makeJob3076 [3,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_49P : rawBlock {3,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_49P := by
  refine (blockJob3076 [3,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_49P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,13,17] 1) data3076_49P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_49M := eval% Job.parTurbo (makeJob3076 [3,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_49M : rawBlock {3,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_49M := by
  refine (blockJob3076 [3,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_49M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,13,17] (-1)) data3076_49M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_50P := eval% Job.parTurbo (makeJob3076 [5,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_50P : rawBlock {5,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_50P := by
  refine (blockJob3076 [5,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_50P).trans ?_
  refine Job.certTurbo (makeJob3076 [5,13,17] 1) data3076_50P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_50M := eval% Job.parTurbo (makeJob3076 [5,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_50M : rawBlock {5,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_50M := by
  refine (blockJob3076 [5,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_50M).trans ?_
  refine Job.certTurbo (makeJob3076 [5,13,17] (-1)) data3076_50M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_51P := eval% Job.parTurbo (makeJob3076 [3,5,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_51P : rawBlock {3,5,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_51P := by
  refine (blockJob3076 [3,5,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_51P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,13,17] 1) data3076_51P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_51M := eval% Job.parTurbo (makeJob3076 [3,5,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_51M : rawBlock {3,5,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_51M := by
  refine (blockJob3076 [3,5,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_51M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,13,17] (-1)) data3076_51M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_52P := eval% Job.parTurbo (makeJob3076 [7,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_52P : rawBlock {7,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_52P := by
  refine (blockJob3076 [7,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_52P).trans ?_
  refine Job.certTurbo (makeJob3076 [7,13,17] 1) data3076_52P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_52M := eval% Job.parTurbo (makeJob3076 [7,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_52M : rawBlock {7,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_52M := by
  refine (blockJob3076 [7,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_52M).trans ?_
  refine Job.certTurbo (makeJob3076 [7,13,17] (-1)) data3076_52M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_53P := eval% Job.parTurbo (makeJob3076 [3,7,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_53P : rawBlock {3,7,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_53P := by
  refine (blockJob3076 [3,7,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_53P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,7,13,17] 1) data3076_53P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_53M := eval% Job.parTurbo (makeJob3076 [3,7,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_53M : rawBlock {3,7,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_53M := by
  refine (blockJob3076 [3,7,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_53M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,7,13,17] (-1)) data3076_53M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_54P := eval% Job.parTurbo (makeJob3076 [5,7,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_54P : rawBlock {5,7,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_54P := by
  refine (blockJob3076 [5,7,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_54P).trans ?_
  refine Job.certTurbo (makeJob3076 [5,7,13,17] 1) data3076_54P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_54M := eval% Job.parTurbo (makeJob3076 [5,7,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_54M : rawBlock {5,7,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_54M := by
  refine (blockJob3076 [5,7,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_54M).trans ?_
  refine Job.certTurbo (makeJob3076 [5,7,13,17] (-1)) data3076_54M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_55P := eval% Job.parTurbo (makeJob3076 [3,5,7,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_55P : rawBlock {3,5,7,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_55P := by
  refine (blockJob3076 [3,5,7,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_55P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,7,13,17] 1) data3076_55P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_55M := eval% Job.parTurbo (makeJob3076 [3,5,7,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_55M : rawBlock {3,5,7,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_55M := by
  refine (blockJob3076 [3,5,7,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_55M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,7,13,17] (-1)) data3076_55M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_56P := eval% Job.parTurbo (makeJob3076 [11,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_56P : rawBlock {11,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_56P := by
  refine (blockJob3076 [11,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_56P).trans ?_
  refine Job.certTurbo (makeJob3076 [11,13,17] 1) data3076_56P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_56M := eval% Job.parTurbo (makeJob3076 [11,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_56M : rawBlock {11,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_56M := by
  refine (blockJob3076 [11,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_56M).trans ?_
  refine Job.certTurbo (makeJob3076 [11,13,17] (-1)) data3076_56M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_57P := eval% Job.parTurbo (makeJob3076 [3,11,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_57P : rawBlock {3,11,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_57P := by
  refine (blockJob3076 [3,11,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_57P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,11,13,17] 1) data3076_57P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_57M := eval% Job.parTurbo (makeJob3076 [3,11,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_57M : rawBlock {3,11,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_57M := by
  refine (blockJob3076 [3,11,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_57M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,11,13,17] (-1)) data3076_57M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_58P := eval% Job.parTurbo (makeJob3076 [5,11,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_58P : rawBlock {5,11,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_58P := by
  refine (blockJob3076 [5,11,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_58P).trans ?_
  refine Job.certTurbo (makeJob3076 [5,11,13,17] 1) data3076_58P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_58M := eval% Job.parTurbo (makeJob3076 [5,11,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_58M : rawBlock {5,11,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_58M := by
  refine (blockJob3076 [5,11,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_58M).trans ?_
  refine Job.certTurbo (makeJob3076 [5,11,13,17] (-1)) data3076_58M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_59P := eval% Job.parTurbo (makeJob3076 [3,5,11,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_59P : rawBlock {3,5,11,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_59P := by
  refine (blockJob3076 [3,5,11,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_59P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,11,13,17] 1) data3076_59P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_59M := eval% Job.parTurbo (makeJob3076 [3,5,11,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_59M : rawBlock {3,5,11,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_59M := by
  refine (blockJob3076 [3,5,11,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_59M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,11,13,17] (-1)) data3076_59M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_60P := eval% Job.parTurbo (makeJob3076 [7,11,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_60P : rawBlock {7,11,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_60P := by
  refine (blockJob3076 [7,11,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_60P).trans ?_
  refine Job.certTurbo (makeJob3076 [7,11,13,17] 1) data3076_60P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_60M := eval% Job.parTurbo (makeJob3076 [7,11,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_60M : rawBlock {7,11,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_60M := by
  refine (blockJob3076 [7,11,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_60M).trans ?_
  refine Job.certTurbo (makeJob3076 [7,11,13,17] (-1)) data3076_60M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_61P := eval% Job.parTurbo (makeJob3076 [3,7,11,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_61P : rawBlock {3,7,11,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_61P := by
  refine (blockJob3076 [3,7,11,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_61P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,7,11,13,17] 1) data3076_61P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_61M := eval% Job.parTurbo (makeJob3076 [3,7,11,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_61M : rawBlock {3,7,11,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_61M := by
  refine (blockJob3076 [3,7,11,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_61M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,7,11,13,17] (-1)) data3076_61M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_62P := eval% Job.parTurbo (makeJob3076 [5,7,11,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_62P : rawBlock {5,7,11,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_62P := by
  refine (blockJob3076 [5,7,11,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_62P).trans ?_
  refine Job.certTurbo (makeJob3076 [5,7,11,13,17] 1) data3076_62P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_62M := eval% Job.parTurbo (makeJob3076 [5,7,11,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_62M : rawBlock {5,7,11,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_62M := by
  refine (blockJob3076 [5,7,11,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_62M).trans ?_
  refine Job.certTurbo (makeJob3076 [5,7,11,13,17] (-1)) data3076_62M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_63P := eval% Job.parTurbo (makeJob3076 [3,5,7,11,13,17] 1)

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_63P : rawBlock {3,5,7,11,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset 1 3076 = rowVal3076_63P := by
  refine (blockJob3076 [3,5,7,11,13,17] (by decide) (by decide) (by decide) (Or.inl rfl) oc3076_63P).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,7,11,13,17] 1) data3076_63P ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
noncomputable def data3076_63M := eval% Job.parTurbo (makeJob3076 [3,5,7,11,13,17] (-1))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 65536 in
theorem cb3076_63M : rawBlock {3,5,7,11,13,17} (outer3076 ∪ inner3076) ([19,23,29,31,37,41,43,47,53] : List ℕ).toFinset (-1) 3076 = rowVal3076_63M := by
  refine (blockJob3076 [3,5,7,11,13,17] (by decide) (by decide) (by decide) (Or.inr rfl) oc3076_63M).trans ?_
  refine Job.certTurbo (makeJob3076 [3,5,7,11,13,17] (-1)) data3076_63M ?_ ?_
  · refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩,⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩,⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩⟩⟩⟩,?_⟩
    all_goals decide +kernel
  · decide +kernel

end Moeller

namespace Moeller

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem table3076_valid : valid3076 table3076 := by
  refine ⟨cb3076_00P, cb3076_00M, cb3076_01P, cb3076_01M, cb3076_02P, cb3076_02M, cb3076_03P, cb3076_03M, ?_⟩
  refine ⟨cb3076_04P, cb3076_04M, cb3076_05P, cb3076_05M, cb3076_06P, cb3076_06M, cb3076_07P, cb3076_07M, ?_⟩
  refine ⟨cb3076_08P, cb3076_08M, cb3076_09P, cb3076_09M, cb3076_10P, cb3076_10M, cb3076_11P, cb3076_11M, ?_⟩
  refine ⟨cb3076_12P, cb3076_12M, cb3076_13P, cb3076_13M, cb3076_14P, cb3076_14M, cb3076_15P, cb3076_15M, ?_⟩
  refine ⟨cb3076_16P, cb3076_16M, cb3076_17P, cb3076_17M, cb3076_18P, cb3076_18M, cb3076_19P, cb3076_19M, ?_⟩
  refine ⟨cb3076_20P, cb3076_20M, cb3076_21P, cb3076_21M, cb3076_22P, cb3076_22M, cb3076_23P, cb3076_23M, ?_⟩
  refine ⟨cb3076_24P, cb3076_24M, cb3076_25P, cb3076_25M, cb3076_26P, cb3076_26M, cb3076_27P, cb3076_27M, ?_⟩
  refine ⟨cb3076_28P, cb3076_28M, cb3076_29P, cb3076_29M, cb3076_30P, cb3076_30M, cb3076_31P, cb3076_31M, ?_⟩
  refine ⟨cb3076_32P, cb3076_32M, cb3076_33P, cb3076_33M, cb3076_34P, cb3076_34M, cb3076_35P, cb3076_35M, ?_⟩
  refine ⟨cb3076_36P, cb3076_36M, cb3076_37P, cb3076_37M, cb3076_38P, cb3076_38M, cb3076_39P, cb3076_39M, ?_⟩
  refine ⟨cb3076_40P, cb3076_40M, cb3076_41P, cb3076_41M, cb3076_42P, cb3076_42M, cb3076_43P, cb3076_43M, ?_⟩
  refine ⟨cb3076_44P, cb3076_44M, cb3076_45P, cb3076_45M, cb3076_46P, cb3076_46M, cb3076_47P, cb3076_47M, ?_⟩
  refine ⟨cb3076_48P, cb3076_48M, cb3076_49P, cb3076_49M, cb3076_50P, cb3076_50M, cb3076_51P, cb3076_51M, ?_⟩
  refine ⟨cb3076_52P, cb3076_52M, cb3076_53P, cb3076_53M, cb3076_54P, cb3076_54M, cb3076_55P, cb3076_55M, ?_⟩
  refine ⟨cb3076_56P, cb3076_56M, cb3076_57P, cb3076_57M, cb3076_58P, cb3076_58M, cb3076_59P, cb3076_59M, ?_⟩
  refine ⟨cb3076_60P, cb3076_60M, cb3076_61P, cb3076_61M, cb3076_62P, cb3076_62M, cb3076_63P, cb3076_63M, ?_⟩
  exact True.intro

end Moeller

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a086811_c2.main) := by
  exact Moeller.refute_of_fastTables Moeller.table3076_valid Moeller.table1538_valid
