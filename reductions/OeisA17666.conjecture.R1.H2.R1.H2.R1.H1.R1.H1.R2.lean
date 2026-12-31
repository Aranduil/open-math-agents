import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @dchaplinsky
/-!
Odd triperfect squares. A prime whose predecessor is a power of two
imposes an exact valuation balance. Every unit in a summand requires
a distinct other prime in the same congruence class, witnessed by
the order of the source prime modulo the other prime.
-/
namespace OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R2
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/oeis-a386424.R1.H1.R1.lean#L567-L686 (via LTS Wiki)
namespace Fermat26

/-- For a prime with power-of-two predecessor, a geometric sum of odd length
vanishes modulo the prime exactly when the base is one and the length vanishes. -/
theorem geomSum_dvd_iff {p s q n : ℕ} (hp : p.Prime) (hs : p - 1 = 2 ^ s)
    (hn : Odd n) :
    p ∣ (∑ i ∈ range n, q ^ i) ↔ q ≡ 1 [MOD p] ∧ p ∣ n := by
  let : Fact p.Prime := ⟨hp⟩
  have hz : ((∑ i ∈ range n, q ^ i : ℕ) : ZMod p) =
      ∑ i ∈ range n, (q : ZMod p) ^ i := by simp
  rw [← ZMod.natCast_eq_zero_iff _ p, hz, ← ZMod.natCast_eq_natCast_iff,
    Nat.cast_one, ← ZMod.natCast_eq_zero_iff _ p]
  have hlen : 0 < n := hn.pos
  constructor
  · intro hsum
    have hpow : (q : ZMod p) ^ n = 1 := by
      have hgeom := geom_sum_mul (q : ZMod p) n
      rw [hsum, zero_mul, eq_comm, sub_eq_zero] at hgeom
      exact hgeom
    have hq : (q : ZMod p) ≠ 0 := by
      intro h
      rw [h, zero_pow hlen.ne'] at hpow
      exact zero_ne_one hpow
    have hcard : (q : ZMod p) ^ (2 ^ s) = 1 := by
      rw [← hs]
      exact ZMod.pow_card_sub_one_eq_one hq
    have hco : Nat.Coprime n (2 ^ s) := (Nat.coprime_two_right.mpr hn).pow_right s
    have hd : orderOf (q : ZMod p) ∣ n.gcd (2 ^ s) :=
      Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hpow)
        (orderOf_dvd_iff_pow_eq_one.mpr hcard)
    have hq1 : (q : ZMod p) = 1 := by
      rw [hco.gcd_eq_one, orderOf_dvd_iff_pow_eq_one, pow_one] at hd
      exact hd
    refine ⟨hq1, ?_⟩
    simpa [hq1] using hsum
  · rintro ⟨hq1, hn0⟩
    simpa [hq1] using hn0

/-- Lifting the exponent gives the valuation of the geometric sum when its base
is congruent to one modulo an odd prime. -/
theorem factorization_geomSum {p q n : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hq : 1 < q) (hn : n ≠ 0) (hmod : q ≡ 1 [MOD p]) :
    (∑ i ∈ range n, q ^ i).factorization p = n.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ q - 1 := (Nat.modEq_iff_dvd' hq.le).mp hmod.symm
  have hnd : ¬ p ∣ q := by
    intro h
    have hone : 1 ≡ 0 [MOD p] := hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp hone)
  have hgeom : q ^ n - 1 = (∑ i ∈ range n, q ^ i) * (q - 1) := by
    apply tsub_eq_of_eq_add
    simpa only [tsub_add_cancel_of_le hq.le, eq_comm] using geom_sum_mul_add (q - 1) n
  have hq0 : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hq
  have hpow : 1 < q ^ n := by
    simpa only [one_pow] using Nat.pow_lt_pow_left hq hn
  have hsum0 : (∑ i ∈ range n, q ^ i) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hgeom
    exact Nat.sub_ne_zero_of_lt hpow hgeom
  have hvaluation := padicValNat.pow_sub_pow hodd hq hd hnd hn
  rw [one_pow, hgeom, padicValNat.mul hsum0 hq0] at hvaluation
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  omega

end Fermat26

open Finset

namespace Fermat26

/-- Only prime factors of the square's root that are one modulo `p` can
contribute to the `p`-valuation of the sum of divisors. -/
theorem factorization_sum_divisors_sq {w p s : ℕ} (hw : w ≠ 0) (hp : p.Prime)
    (hodd : Odd p) (hs : p - 1 = 2 ^ s) :
    (∑ d ∈ (w ^ 2).divisors, d).factorization p =
      ∑ q ∈ w.primeFactors.filter (fun q => q ≡ 1 [MOD p]),
        (2 * w.factorization q + 1).factorization p := by
  rw [Nat.sum_divisors (pow_ne_zero _ hw), Nat.primeFactors_pow w (by decide : (2 : ℕ) ≠ 0)]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  rw [Nat.factorization_prod_apply, Finset.sum_filter]
  · refine Finset.sum_congr rfl ?_
    intro q hq
    by_cases hmod : q ≡ 1 [MOD p]
    · rw [if_pos hmod]
      exact factorization_geomSum hp hodd (Nat.prime_of_mem_primeFactors hq).one_lt
        (by omega) hmod
    · rw [if_neg hmod]
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hn : Odd (2 * w.factorization q + 1) := ⟨w.factorization q, rfl⟩
      exact hmod ((geomSum_dvd_iff hp hs hn).mp hd).1
  · intro q _
    have hone : 1 ≤ ∑ i ∈ range (2 * w.factorization q + 1), q ^ i := by
      simpa only [pow_zero] using
        (Finset.single_le_sum (f := fun i => q ^ i) (fun i _ => Nat.zero_le (q ^ i))
          (Finset.mem_range.mpr (Nat.zero_lt_succ (2 * w.factorization q))))
    omega

/-- The valuation balance when the sum of divisors of `w²` equals `w² * k`. -/
theorem factorization_balance {w k p s : ℕ} (hw : 0 < w) (hp : p.Prime)
    (hodd : Odd p) (hs : p - 1 = 2 ^ s)
    (hdiv : (∑ d ∈ (w ^ 2).divisors, d) = w ^ 2 * k) :
    2 * w.factorization p + k.factorization p =
      ∑ q ∈ w.primeFactors.filter (fun q => q ≡ 1 [MOD p]),
        (2 * w.factorization q + 1).factorization p := by
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero _ hw.ne'
  have hsum : w ^ 2 ≤ ∑ d ∈ (w ^ 2).divisors, d :=
    Finset.single_le_sum (f := id) (fun d _ => Nat.zero_le d)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hw2⟩)
  have hk : k ≠ 0 := by
    intro h
    rw [hdiv, h, mul_zero] at hsum
    omega
  have hbalance := factorization_sum_divisors_sq hw.ne' hp hodd hs
  rw [hdiv, Nat.factorization_mul hw2 hk] at hbalance
  simpa only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul,
    Nat.cast_ofNat]
    using hbalance

end Fermat26

lemma split_sum {q : ℕ} (hq : 1 < q) (a b : ℕ) :
    (∑ i ∈ range (a*b), q^i) =
      (∑ i ∈ range b, (q^a)^i) * ∑ i ∈ range a, q^i := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < q - 1 by omega)
  rw [mul_assoc, geom_sum_mul_of_one_le hq.le, geom_sum_mul_of_one_le hq.le,
    geom_sum_mul_of_one_le (Nat.one_le_pow _ _ (by omega)), pow_mul]

lemma subblock {q p j n : ℕ} (hq : 1 < q) (h : p^(j+1) ∣ n) :
    (∑ i ∈ range p, (q^(p^j))^i) ∣ ∑ i ∈ range n, q^i := by
  obtain ⟨k, rfl⟩ := h
  rw [split_sum hq _ k, pow_succ, split_sum hq (p^j) p]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

lemma large_sum {p x : ℕ} (hp : p.Prime) (hx : 1 < x) :
    p < ∑ i ∈ range p, x^i := by
  calc
    p = ∑ _i ∈ range p, 1 := by simp
    _ < _ := by
      apply Finset.sum_lt_sum
      · intro i _
        exact Nat.one_le_pow _ _ (by omega)
      · exact ⟨1, mem_range.mpr hp.one_lt, by simpa⟩

/-- An odd prime length contributes a prime divisor different from that length. -/
theorem other_prime {p x : ℕ} (hp : p.Prime) (ho : Odd p) (hx : 1 < x) :
    ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ r ∣ ∑ i ∈ range p, x^i := by
  let : Fact p.Prime := ⟨hp⟩
  let S := ∑ i ∈ range p, x^i
  have large : p < S := large_sum hp hx
  have pp := hp.one_lt
  by_cases hd : p ∣ S
  · have eq : x ≡ 1 [MOD p] := by
      have z : (∑ i ∈ range p, (x : ZMod p)^i) = 0 := by
        simpa [S] using (ZMod.natCast_eq_zero_iff S p).mpr hd
      have w := geom_sum_mul (x : ZMod p) p
      rw [z, zero_mul, ZMod.pow_card, eq_comm, sub_eq_zero] at w
      exact (ZMod.natCast_eq_natCast_iff x 1 p).mp (by simpa using w)
    have val : S.factorization p = 1 :=
      (Fermat26.factorization_geomSum hp ho hx hp.ne_zero eq).trans hp.factorization_self
    have split := Nat.mul_div_cancel' hd
    have ne : S / p ≠ 1 := by intro h; rw [h, mul_one] at split; omega
    refine ⟨_, Nat.minFac_prime ne, ?_, (Nat.minFac_dvd (S/p)).trans (Nat.div_dvd_of_dvd hd)⟩
    intro same
    have twice : p^2 ∣ S := by
      have dd : p ∣ S / p := by simpa only [same] using Nat.minFac_dvd (S/p)
      rw [pow_two]
      exact split ▸ Nat.mul_dvd_mul_left p dd
    have := (hp.pow_dvd_iff_le_factorization (by omega : S ≠ 0)).mp twice
    omega
  · refine ⟨_, Nat.minFac_prime (show S ≠ 1 by omega), ?_, Nat.minFac_dvd S⟩
    intro same
    exact hd (same ▸ Nat.minFac_dvd S)

lemma order_block {p q r j : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : r ≠ p)
    (hd : r ∣ ∑ i ∈ range p, (q^(p^j))^i) :
    (q : ZMod r) ≠ 0 ∧ orderOf (q : ZMod r) = p^(j+1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact r.Prime := ⟨hr⟩
  have zero : ∑ i ∈ range p, ((q : ZMod r)^(p^j))^i = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ r).mpr hd
  have ne : (q : ZMod r)^(p^j) ≠ 1 := by
    intro h
    rw [h] at zero
    have d : r ∣ p := (ZMod.natCast_eq_zero_iff p r).mp (by simpa using zero)
    exact hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp d)
  have w := geom_sum_mul ((q : ZMod r)^(p^j)) p
  rw [zero, zero_mul, ← pow_mul, ← pow_succ, eq_comm, sub_eq_zero] at w
  refine ⟨?_,orderOf_eq_prime_pow ne w⟩
  intro h
  rw [h,zero_pow (pow_ne_zero _ hp.ne_zero)] at w
  exact zero_ne_one w

lemma local_sum {m q : ℕ} (hm : Odd m) (he : σ 1 (m^2) = 3*m^2)
    (hq : q ∈ m.primeFactors) :
    (∑ i ∈ range (2*m.factorization q + 1), q^i) ∣ 3*m^2 := by
  rw [← he, sigma_one_apply, Nat.sum_divisors (pow_ne_zero 2 hm.pos.ne'),
    Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  exact dvd_prod_of_mem _ hq

/-- Every odd prime power dividing an exponent plus one requires a prime
of the square with that exact multiplicative order. -/
theorem order_witness {m q p j : ℕ} (hm : Odd m) (he : σ 1 (m^2) = 3*m^2)
    (hq : q ∈ m.primeFactors) (hp : p.Prime) (ho : Odd p)
    (h : p^(j+1) ∣ 2*m.factorization q + 1) :
    ∃ r ∈ m.primeFactors, r ≠ q ∧ r ≡ 1 [MOD p^(j+1)] ∧
      orderOf (q : ZMod r) = p^(j+1) := by
  have hq1 := (Nat.prime_of_mem_primeFactors hq).one_lt
  have gt : 1 < q^(p^j) := one_lt_pow₀ hq1 (pow_ne_zero _ hp.ne_zero)
  obtain ⟨r, hr, hne, hd⟩ := other_prime hp ho gt
  obtain ⟨nz, ord⟩ := order_block hp hr hne hd
  let : Fact r.Prime := ⟨hr⟩
  have d : p^(j+1) ∣ r-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one nz
  have big : 3 ≤ p^(j+1) := by
    have pp := hp.two_le
    have odd := Nat.odd_iff.mp ho
    exact (show 3 ≤ p by omega).trans (Nat.le_self_pow (by omega) _)
  have r1 := hr.one_lt
  have rbig := Nat.le_of_dvd (show 0 < r-1 by omega) d
  have rd := hd.trans ((subblock hq1 h).trans (local_sum hm he hq))
  have dm : r ∣ m := hr.dvd_of_dvd_pow ((hr.dvd_mul.mp rd).resolve_left
    (by intro h3; have := Nat.le_of_dvd (by decide : 0 < 3) h3; omega))
  refine ⟨r,Nat.mem_primeFactors.mpr ⟨hr,dm,hm.pos.ne'⟩,?_,
    ((Nat.modEq_iff_dvd' r1.le).mpr d).symm,ord⟩
  intro eq
  exact nz ((ZMod.natCast_eq_zero_iff q r).mpr (dvd_of_eq eq))

/-- Distinct levels above a cutoff cannot use the same prime. This holds for
all odd primes p, even when p is not a divisor of the square. -/
theorem level_count {m q p : ℕ} (hm : Odd m) (he : σ 1 (m^2) = 3*m^2)
    (hq : q ∈ m.primeFactors) (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    (2*m.factorization q + 1).factorization p ≤ t +
      ((m.primeFactors.filter (fun r => r ≡ 1 [MOD p^(t+1)])).erase q).card := by
  let e := (2*m.factorization q+1).factorization p
  let R := (m.primeFactors.filter (fun r => r ≡ 1 [MOD p^(t+1)])).erase q
  have witnesses : ∀ j : ℕ, ∃ r : ℕ, j ∈ Ico t e →
      r ∈ R ∧ orderOf (q : ZMod r) = p^(j+1) := by
    intro j
    by_cases h : j ∈ Ico t e
    · obtain ⟨le,lt⟩ := mem_Ico.mp h
      have div : p^(j+1) ∣ 2*m.factorization q+1 :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr lt
      obtain ⟨r, hr, ne, mod, ord⟩ := order_witness hm he hq hp ho div
      exact ⟨r,fun _ => ⟨mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hr,
        mod.of_dvd (Nat.pow_dvd_pow p (Nat.succ_le_succ le))⟩⟩,ord⟩⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using witnesses
  have bound : (Ico t e).card ≤ R.card := by
    apply Finset.card_le_card_of_injOn f
    · exact fun i hi => (hf i hi).1
    · intro i hi j hj same
      have u := (hf i hi).2
      rw [same,(hf j hj).2] at u
      exact (Nat.succ.inj (Nat.pow_right_injective hp.two_le u.symm))
  rw [Nat.card_Ico] at bound
  change e ≤ t + R.card
  omega

lemma balance {m p s : ℕ} (hm : Odd m) (he : σ 1 (m^2) = 3*m^2)
    (hp : p.Prime) (ho : Odd p) (hs : p-1=2^s) :
    2*m.factorization p+(3:ℕ).factorization p =
      ∑ q ∈ m.primeFactors.filter (fun q => q ≡ 1 [MOD p]),
        (2*m.factorization q + 1).factorization p := by
  apply Fermat26.factorization_balance hm.pos hp ho hs
  rw [← sigma_one_apply, he, mul_comm]

theorem residue_bound {m p s : ℕ} (hm : Odd m) (he : σ 1 (m^2) = 3*m^2)
    (hp : p.Prime) (ho : Odd p) (hs : p-1=2^s) :
    let r := (m.primeFactors.filter (fun q => q ≡ 1 [MOD p])).card
    2*m.factorization p+(3:ℕ).factorization p ≤ r*(r-1) := by
  let S := m.primeFactors.filter (fun q => q ≡ 1 [MOD p])
  rw [balance hm he hp ho hs]
  change (∑ q ∈ S, (2*m.factorization q + 1).factorization p) ≤ S.card*(S.card-1)
  have bound : ∀ q ∈ S, (2*m.factorization q + 1).factorization p ≤ S.card-1 := by
    intro q hq
    have le := level_count hm he (mem_filter.mp hq).1 hp ho 0
    rw [zero_add, pow_one] at le
    rw [← Finset.card_erase_of_mem hq]
    exact le
  simpa using Finset.sum_le_sum bound

theorem three_peers {m : ℕ} (hm : Odd m) (he : σ 1 (m^2) = 3*m^2)
    (ht : 3 ∣ m) : 3 ≤ (m.primeFactors.filter (fun q => q ≡ 1 [MOD 3])).card := by
  have h := residue_bound hm he Nat.prime_three (by decide) (s := 1) (by decide)
  rw [Nat.prime_three.factorization_self] at h
  have pos := Nat.prime_three.factorization_pos_of_dvd hm.pos.ne' ht
  let r := (m.primeFactors.filter (fun q => q ≡ 1 [MOD 3])).card
  change 2*m.factorization 3+1 ≤ r*(r-1) at h
  change 3 ≤ r
  by_contra! hsmall
  have := Nat.mul_le_mul (show r ≤ 2 by omega) (show r-1 ≤ 1 by omega)
  omega

lemma weight_le (F : Finset ℕ) {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ F, (p-1)*n.factorization p) ≤ n-1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · simp [h]
    let r := n.minFac
    have pr : r.Prime := Nat.minFac_prime h
    obtain ⟨k, hk⟩ : r ∣ n := Nat.minFac_dvd n
    have kpos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hn : 0 < r*k)
    have kl : k < n := by
      have u := pr.one_lt
      nlinarith
    have w := ih k kl kpos
    have one : (∑ p ∈ F, (p-1)*r.factorization p) ≤ r-1 := by
      rw [pr.factorization]
      simp only [Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      split <;> omega
    rw [hk,Nat.factorization_mul pr.ne_zero kpos.ne']
    simp only [Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
    have s : r+k ≤ r*k+1 := by nlinarith [pr.one_lt]
    omega

lemma supply {m p s : ℕ} (hm : Odd m) (he : σ 1 (m^2) = 3*m^2)
    (hp : p.Prime) (ho : Odd p) (hs : p-1=2^s)
    {F : Finset ℕ} (hf : ∀ q ∈ F, ∃ t : ℕ, q-1=2^t) :
    2*m.factorization p+(3:ℕ).factorization p ≤
      ∑ q ∈ m.primeFactors \ F, (2*m.factorization q + 1).factorization p := by
  rw [balance hm he hp ho hs]
  apply Finset.sum_le_sum_of_subset
  intro q hq
  obtain ⟨hqm,hmod⟩ := mem_filter.mp hq
  refine mem_sdiff.mpr ⟨hqm,fun hin => ?_⟩
  obtain ⟨t, ht⟩ := hf q hin
  have hd := (Nat.modEq_iff_dvd' (Nat.prime_of_mem_primeFactors hqm).one_lt.le).mp hmod.symm
  rw [ht] at hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
  exact ho.not_two_dvd_nat (dvd_of_eq eq.symm)

/-- For any set of Fermat prime divisors including 3, the exponents
outside that set must pay for a weighted sum of its exponents. -/
theorem weight_bound {m : ℕ} (hm : Odd m) (he : σ 1 (m^2) = 3*m^2)
    {F : Finset ℕ} (hF : F ⊆ m.primeFactors)
    (hf : ∀ q ∈ F, ∃ t : ℕ, q-1=2^t) (ht : 3 ∈ F) :
    1 + (∑ p ∈ F, (p-1)*m.factorization p) ≤
      ∑ q ∈ m.primeFactors \ F, m.factorization q := by
  let U := m.primeFactors \ F
  have special : (∑ p ∈ F, (p-1)*(3:ℕ).factorization p) = 2 := by
    rw [Nat.prime_three.factorization]
    simp [Finsupp.single_apply, ht, mul_ite]
  have total : (∑ p ∈ F, (p-1)*(2*m.factorization p+(3:ℕ).factorization p)) =
      2*(∑ p ∈ F, (p-1)*m.factorization p)+2 := by
    simp_rw [mul_add, Finset.sum_add_distrib, special, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    ring
  have bound : 2*(∑ p ∈ F, (p-1)*m.factorization p)+2 ≤ 2*∑ q ∈ U, m.factorization q := by
    rw [← total, Finset.mul_sum]
    calc
      _ ≤ ∑ p ∈ F, ∑ q ∈ U, (p-1)*(2*m.factorization q+1).factorization p := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨s,hs⟩ := hf p hp
        have odd : Odd p := by
          apply Nat.not_even_iff_odd.mp
          intro h
          exact hm.not_two_dvd_nat ((even_iff_two_dvd.mp h).trans (Nat.dvd_of_mem_primeFactors (hF hp)))
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left _ (supply hm he (Nat.prime_of_mem_primeFactors (hF hp)) odd hs hf)
      _ = ∑ q ∈ U, ∑ p ∈ F, (p-1)*(2*m.factorization q+1).factorization p := Finset.sum_comm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro q _
        simpa using weight_le F (show 0 < 2*m.factorization q+1 by omega)
  change 1 + _ ≤ ∑ q ∈ U, m.factorization q
  omega

lemma three_cases {m : ℕ} (hm : Odd m) (he : σ 1 (m^2) = 3*m^2)
    (ht : 3 ∣ m) (hc : (m.primeFactors.filter (fun q => q ≡ 1 [MOD 3])).card = 3) :
    (m.factorization 3 = 1 ∧ 13 ∣ m) ∨ (m.factorization 3 = 2 ∧ 11 ∣ m) := by
  have h := residue_bound hm he Nat.prime_three (by decide) (s := 1) (by decide)
  rw [Nat.prime_three.factorization_self, hc] at h
  have pos := Nat.prime_three.factorization_pos_of_dvd hm.pos.ne' ht
  have d := local_sum hm he (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,ht,hm.pos.ne'⟩)
  rcases (show m.factorization 3 = 1 ∨ m.factorization 3 = 2 by omega) with ht | ht
  · rw [ht, show (∑ i ∈ range (2*1+1), (3:ℕ)^i) = 13 by decide] at d
    have pr : Nat.Prime 13 := by decide
    exact Or.inl ⟨ht,pr.dvd_of_dvd_pow ((pr.dvd_mul.mp d).resolve_left (by decide))⟩
  · rw [ht, show (∑ i ∈ range (2*2+1), (3:ℕ)^i) = 121 by decide] at d
    have pr : Nat.Prime 11 := by decide
    have dd := (show 11 ∣ 121 by decide).trans d
    exact Or.inr ⟨ht,pr.dvd_of_dvd_pow ((pr.dvd_mul.mp dd).resolve_left (by decide))⟩

/-- Three primes in the class 1 modulo 3. Only two possible exponents
of three remain. The order constraints apply to every odd prime. -/
def H1 : Prop := ∀ m : ℕ, Odd m → 3 ∣ m → 8 ≤ m.primeFactors.card →
    (m.primeFactors.filter (fun q => q ≡ 1 [MOD 3])).card = 3 →
    ((m.factorization 3 = 1 ∧ 13 ∣ m) ∨ (m.factorization 3 = 2 ∧ 11 ∣ m)) →
    (2*m.factorization 3+1 =
      ∑ q ∈ m.primeFactors.filter (fun q => q ≡ 1 [MOD 3]),
        (2*m.factorization q + 1).factorization 3) →
    (∀ q ∈ m.primeFactors, ∀ p j : ℕ, p.Prime → Odd p →
      p^(j+1) ∣ 2*m.factorization q+1 →
      ∃ r ∈ m.primeFactors, r ≠ q ∧ r ≡ 1 [MOD p^(j+1)] ∧
        orderOf (q : ZMod r) = p^(j+1)) →
    σ 1 (m^2) ≠ 3*m^2

/-- At least four primes in the class 1 modulo 3. Use the simultaneous
exponent bound, valuation balances and restrictions at every higher level. -/
def H2 : Prop := ∀ m : ℕ, Odd m → 3 ∣ m → 8 ≤ m.primeFactors.card →
    4 ≤ (m.primeFactors.filter (fun q => q ≡ 1 [MOD 3])).card →
    (∀ F : Finset ℕ, F ⊆ m.primeFactors → (∀ q ∈ F, ∃ t : ℕ, q-1=2^t) → 3 ∈ F →
       1 + (∑ p ∈ F, (p-1)*m.factorization p) ≤
         ∑ q ∈ m.primeFactors \ F, m.factorization q) →
    (∀ p s : ℕ, p.Prime → Odd p → p-1=2^s →
       2*m.factorization p+(3:ℕ).factorization p =
         ∑ q ∈ m.primeFactors.filter (fun q => q ≡ 1 [MOD p]),
           (2*m.factorization q + 1).factorization p) →
    (∀ q ∈ m.primeFactors, ∀ p t : ℕ, p.Prime → Odd p →
      (2*m.factorization q+1).factorization p ≤ t +
        ((m.primeFactors.filter (fun r => r ≡ 1 [MOD p^(t+1)])).erase q).card) →
    σ 1 (m^2) ≠ 3*m^2

theorem main : H1 → H2 → OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro small large m hm ht hcard he
  rcases (three_peers hm he ht).eq_or_lt with h | h
  · have v := balance hm he Nat.prime_three (by decide) (s := 1) (by decide)
    rw [Nat.prime_three.factorization_self] at v
    exact small m hm ht hcard h.symm (three_cases hm he ht h.symm) v
      (fun _ hq _ _ hp ho hdiv => order_witness hm he hq hp ho hdiv) he
  · exact large m hm ht hcard h
      (fun _ hF hf h3 => weight_bound hm he hF hf h3)
      (fun _ _ hp ho hs => balance hm he hp ho hs)
      (fun _ hq _ _ hp ho => level_count hm he hq hp ho _) he

end OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R2

