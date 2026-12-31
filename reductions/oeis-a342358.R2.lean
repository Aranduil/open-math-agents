import OMAStatements.S_oeis_a342358
import Mathlib

/-!
# Removing the largest prime power in A342358

Bernard Schott, https://oeis.org/A342358. Lean statement by Sudharsan Rajendiran.

Fix the odd cofactor r that remains after the largest prime power P^a
is deleted. There are at most two candidate extensions. With F=φ(r),
C=σ(r), and B the putative balanced quotient, we prove

  C < BF < C+2F,    P = (2BF-1) / (BF-C),    a = 1 + v_P(C),

where division is natural division. In the first case r itself must be
harmonic. In the second case P is the greatest prime divisor of C.
In both cases the harmonic mean of the full candidate contains P
exactly once. Every local exponent is at most P-2.

The primitivity argument adapts the odd-length proof from
https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/oeis-a193072.R2.H2.R1.lean
(lines 38 onward, via LTS Wiki). The extension here includes even
lengths > 2. In the exceptional cyclotomic valuation case q=2, all
prime divisors of the length are 2, and the half length is even.
The cyclotomic value divides an odd square plus one, hence has at
most one factor 2.
-/

namespace OMA.R_oeis_a342358_R2
open ArithmeticFunction Finset OMA.S_oeis_a342358
open scoped sigma Nat

/-- A largest prime occurring once would leave a smaller odd harmonic
number r. The divisor-sum ratio on r gives at most two choices of B.
The identity 2σ(r) = (Bφ(r)−σ(r))(P−1) then fixes P. -/
def H1 : Prop :=
  ∀ r : ℕ, 0 < r → Odd r → OMA.S_oeis_a342358.sigma r ∣ r * OMA.S_oeis_a342358.tau r →
    ∀ B : ℕ, OMA.S_oeis_a342358.sigma r < B*r.totient → B*r.totient < OMA.S_oeis_a342358.sigma r+2*r.totient →
    let P := (2*(B*r.totient)-1)/(B*r.totient-OMA.S_oeis_a342358.sigma r)
    P.Prime → B < P → P < 2*OMA.S_oeis_a342358.tau r →
    (∀ q ∈ r.primeFactors, q < P ∧ r.factorization q + 1 < P) →
    ∀ h : ℕ, h ∣ r → 2*(r*OMA.S_oeis_a342358.tau r) = OMA.S_oeis_a342358.sigma r * (P+1) * h →
    OMA.S_oeis_a342358.sigma r * (P+1) ≠ B*r.totient*(P-1)

/-- For a repeated largest prime the index j is known before testing
the identity. P must be the greatest prime factor of σ(r). -/
def H2 : Prop :=
  ∀ r : ℕ, 0 < r → Odd r →
    ∀ B : ℕ, OMA.S_oeis_a342358.sigma r < B*r.totient → B*r.totient < OMA.S_oeis_a342358.sigma r+2*r.totient →
    let P := (2*(B*r.totient)-1)/(B*r.totient-OMA.S_oeis_a342358.sigma r)
    let j := (OMA.S_oeis_a342358.sigma r).factorization P
    P.Prime → B < P → 0 < j → j+2 < P → P < (j+2)*OMA.S_oeis_a342358.tau r →
    (∀ q ∈ r.primeFactors, q < P ∧ r.factorization q + 1 < P) →
    (∀ q ∈ (OMA.S_oeis_a342358.sigma r).primeFactors, q ≤ P) →
    ∀ h : ℕ, h ∣ r → B*r.totient*(P-1)*h = r*OMA.S_oeis_a342358.tau r*(j+2) →
    OMA.S_oeis_a342358.sigma r * (∑ i ∈ range (j+2), P^i) ≠ B*r.totient*P^j*(P-1)

lemma odd_prod (S : Finset ℕ) (odd : ∀ p ∈ S, Odd p ∧ 3 ≤ p) :
    (∀ L : ℕ, Odd L → 3 ≤ L → (∀ p ∈ S, p < L) → 2*S.card+3 ≤ L) ∧
    (∏ p ∈ S, p)^2 ≤ (2*S.card+1) * (∏ p ∈ S, (p-1))^2 ∧
    (S.Nonempty → (∏ p ∈ S, p)^2 < (2*S.card+1) * (∏ p ∈ S, (p-1))^2) := by
  induction S using Finset.induction_on_max with
  | empty =>
    refine ⟨?_,by simp,fun h => False.elim (Finset.not_nonempty_empty h)⟩
    intro L _ hl _
    simpa using hl
  | insert p S h ih =>
    have hm : p ∉ S := fun hp => (h p hp).false
    obtain ⟨ho,hl⟩ := odd p (mem_insert_self _ _)
    have hs := fun q hq => odd q (mem_insert_of_mem hq)
    obtain ⟨limit,bound,_⟩ := ih hs
    have low := limit p ho hl h
    have hd : 0 < ∏ q ∈ S, (q-1) := prod_pos fun q hq => by
      have := (hs q hq).2
      omega
    rw [card_insert_of_notMem hm,prod_insert hm,prod_insert hm]
    have aux : p^2 * (2*S.card+1) < (2*(S.card+1)+1) * (p-1)^2 := by
      have hp : p = (p-1)+1 := by omega
      have hb : 2*S.card+2 ≤ p-1 := by omega
      generalize hq : p-1 = q at *
      rw [hp]
      nlinarith [Nat.mul_le_mul_right q hb]
    have goal : (p * ∏ q ∈ S, q)^2 <
        (2*(S.card+1)+1) * ((p-1) * ∏ q ∈ S, (q-1))^2 := by
      rw [mul_pow,mul_pow,← mul_assoc]
      exact (Nat.mul_le_mul_left (p^2) bound).trans_lt
        (by rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right aux (by positivity))
    refine ⟨?_,goal.le,fun _ => goal⟩
    rintro L ⟨a,ha⟩ _ hu
    have := hu p (mem_insert_self _ _)
    obtain ⟨b,hb⟩ := ho
    omega

lemma sum_bound (n : ℕ) (hn : 0 < n) :
    OMA.S_oeis_a342358.sigma n * (∏ p ∈ n.primeFactors, (p-1)) ≤ n * ∏ p ∈ n.primeFactors, p := by
  have eq : OMA.S_oeis_a342358.sigma n = σ 1 n := by rw [sigma_one_apply]; rfl
  rw [eq,sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
  have pr : (∏ p ∈ n.primeFactors, p^(n.factorization p)) = n := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn.ne'
  conv_rhs => lhs; rw [← pr]
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  simp only [mul_one]
  have h := (Nat.prime_of_mem_primeFactors hp).two_le
  rw [geom_sum_mul_of_one_le (by omega : 1 ≤ p)]
  rw [pow_succ]
  omega

lemma quotient_small {n k : ℕ} (hn : 1 < n) (ho : Odd n)
    (eq : OMA.S_oeis_a342358.sigma n = n.totient * k) : k ≤ 2*n.primeFactors.card := by
  let R := ∏ p ∈ n.primeFactors, p
  let D := ∏ p ∈ n.primeFactors, (p-1)
  have he : n.totient * R = n * D := Nat.totient_mul_prod_primeFactors n
  have hp : ∀ p ∈ n.primeFactors, Odd p ∧ 3 ≤ p := by
    intro p h
    have h1 := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors h)
    have h2 := (Nat.prime_of_mem_primeFactors h).two_le
    exact ⟨h1, by obtain ⟨a,ha⟩ := h1; omega⟩
  have hd : 0 < D := prod_pos fun p h => by have := (hp p h).2; omega
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  have hl : k * D^2 ≤ R^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
    calc
      _ = (n * D) * k * D := by ring
      _ = OMA.S_oeis_a342358.sigma n * D * R := by rw [← he,eq]; ring
      _ ≤ n * R * R := Nat.mul_le_mul_right _ (sum_bound n (by omega))
      _ = _ := by ring
  have lt := hl.trans_lt ((odd_prod _ hp).2.2 hne)
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right lt)


namespace PrimitiveDivisors

/-- A nontrivial exact order dividing the length supplies a divisor of
the geometric sum. -/
theorem prime_dvd_geometric_sum_of_exact_order {p d k q : ℕ}
    (hd : 1 < d) (hq : q.Prime) (ho : orderOf (p : ZMod q) = d) (hdk : d ∣ k) :
    q ∣ ∑ i ∈ range k, p^i := by
  let _ : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := p
  have hx : x ≠ 1 := by
    intro h
    have hh := orderOf_eq_one_iff.mpr h
    change orderOf x = d at ho
    omega
  have hpow : x^k = 1 := orderOf_dvd_iff_pow_eq_one.mp (ho.symm ▸ hdk)
  have hgeom := geom_sum_mul x k
  rw [hpow, sub_self] at hgeom
  have hz := (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hx)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact hz

open Polynomial
open scoped Nat


private theorem order_of_cyclo_dvd {p n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hd : q ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs) :
    orderOf (p : ZMod q) = ordCompl[q] n := by
  let _ : Fact q.Prime := ⟨hq⟩
  let m := ordCompl[q] n
  let k := n.factorization q
  have hm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hn
  let _ : NeZero (m : ZMod q) := ⟨fun h => hm ((ZMod.natCast_eq_zero_iff m q).mp h)⟩
  have hm' : q^k * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hroot : (cyclotomic n (ZMod q)).IsRoot (p : ZMod q) := by
    have hz : (q : ℤ) ∣ (cyclotomic n ℤ).eval ↑p := Int.natCast_dvd.mpr hd
    have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz
    rw [IsRoot.def]
    simpa using (cyclotomic.eval_apply (p : ℤ) n (Int.castRingHom (ZMod q))).trans hz'
  rw [← hm'] at hroot
  exact ((isRoot_cyclotomic_prime_pow_mul_iff_of_charP).mp hroot).eq_orderOf.symm

private theorem cyclo_dvd_prime_is_largest_or_exact {p n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hd : q ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs) :
    orderOf (p : ZMod q) = n ∨ (q ∣ n ∧ ∀ r : ℕ, r.Prime → r ∣ n → r ≤ q) := by
  have ho := order_of_cyclo_dvd hn hq hd
  by_cases hqn : q ∣ n
  · right
    refine ⟨hqn, ?_⟩
    let _ : Fact q.Prime := ⟨hq⟩
    have hxp : (p : ZMod q) ≠ 0 := by
      intro hx
      rw [hx, orderOf_zero] at ho
      exact (Nat.not_dvd_ordCompl hq hn) (ho ▸ dvd_zero q)
    have hmod := ZMod.orderOf_dvd_card_sub_one hxp
    rw [ho] at hmod
    intro r hr hrn
    have he := Nat.ordProj_mul_ordCompl_eq_self n q
    rw [← he] at hrn
    rcases hr.dvd_mul.mp hrn with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hr hq |>.mp (hr.dvd_of_dvd_pow h)).le
    · have hq1 := hq.one_lt
      have hh := Nat.le_of_dvd (by omega : 0 < q-1) (h.trans hmod)
      omega
  · left
    exact ho.trans ((Nat.ordCompl_eq_self_iff_zero_or_not_dvd n hq).mpr (Or.inr hqn))

private theorem cyclo_factorization_le_one_of_dvd_index {p n q : ℕ} (hp : 1 < p)
    (hn : 1 < n) (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n)
    (hqC : q ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs) : (((cyclotomic n ℤ).eval (p : ℤ)).natAbs).factorization q ≤ 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let m := ordCompl[q] n
  let a := n.factorization q
  have ha : 0 < a := hq.factorization_pos_of_dvd hn.ne_zero hqn
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  let d := q^j*m
  have hnd : n = d*q := by
    have hh := Nat.ordProj_mul_ordCompl_eq_self n q
    change q^a * m = n at hh
    rw [hj, pow_succ] at hh
    dsimp [d]
    nlinarith only [hh]
  have hd0 : d ≠ 0 := by
    intro hz
    simp [hnd, hz] at hn
  have hlt : d < n := by
    rw [hnd]
    simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt (Nat.pos_of_ne_zero hd0)
  have hdivide : d ∣ n := ⟨q, hnd⟩
  have horder := order_of_cyclo_dvd hn.ne_zero hq hqC
  change orderOf (p : ZMod q) = m at horder
  have hqd : q ∣ p^d-1 := by
    have ho : orderOf (p : ZMod q) ∣ d := by
      rw [horder]
      exact dvd_mul_left _ _
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (one_le_pow₀ hp.le), Nat.cast_pow, Nat.cast_one, sub_eq_zero]
    exact orderOf_dvd_iff_pow_eq_one.mp ho
  have hqpd : ¬ q ∣ p^d := by
    intro hh
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hh
    have hz' := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
    rw [Nat.cast_sub (one_le_pow₀ hp.le), Nat.cast_one, hz, zero_sub, neg_eq_zero] at hz'
    exact one_ne_zero hz'
  have hval := padicValNat.pow_sub_pow (hq.odd_of_ne_two hq2)
    (one_lt_pow₀ hp hd0) hqd hqpd hq.ne_zero
  rw [one_pow, ← pow_mul, ← hnd, show padicValNat q q = 1 by simpa only [pow_one] using padicValNat.prime_pow (p := q) 1] at hval
  have hpoly := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (Nat.mem_properDivisors.mpr ⟨hdivide, hlt⟩)
  have heval := map_dvd (evalRingHom (p : ℤ)) hpoly
  change ((X^d-1)*cyclotomic n ℤ).eval (p : ℤ) ∣
    (X^n-1 : ℤ[X]).eval (p : ℤ) at heval
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at heval
  have hnat := Int.natAbs_dvd_natAbs.mpr heval
  have habs (i : ℕ) : ((p : ℤ)^i-1).natAbs = p^i-1 := by
    rw [← Int.natCast_pow, ← Int.natCast_one,
      ← Int.natCast_sub (one_le_pow₀ hp.le), Int.natAbs_natCast]
  rw [Int.natAbs_mul, habs, habs] at hnat
  change (p^d-1)*((cyclotomic n ℤ).eval (p : ℤ)).natAbs ∣ p^n-1 at hnat
  have hA := (Nat.sub_pos_of_lt (one_lt_pow₀ hp hd0)).ne'
  have hB := (Nat.sub_pos_of_lt (one_lt_pow₀ hp hn.ne_zero)).ne'
  have hC : ((cyclotomic n ℤ).eval (p : ℤ)).natAbs ≠ 0 := by
    have hc := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn hp.ne'
    change (p-1)^n.totient < ((cyclotomic n ℤ).eval (p : ℤ)).natAbs at hc
    omega
  have hle := (Nat.factorization_le_iff_dvd (mul_ne_zero hA hC) hB).mpr hnat q
  rw [Nat.factorization_mul hA hC, Finsupp.add_apply, Nat.factorization_def _ hq,
    Nat.factorization_def (p^n-1) hq] at hle
  omega

/-- Any order greater than two is realized modulo a prime for a base at least three. -/
theorem exists_prime_of_exact_order {p n : ℕ} (hp : 3 ≤ p) (hn2 : 2 < n) :
    ∃ q : ℕ, q.Prime ∧ orderOf (p : ZMod q) = n := by
  have hn : 1 < n := by omega
  let C := ((cyclotomic n ℤ).eval (p : ℤ)).natAbs
  have hp1 : 1 < p := by omega
  have hlow : (p-1)^n.totient < C := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn hp1.ne'
  have hpos := Nat.totient_pos.mpr (by omega : 0 < n)
  have hc : 1 < C := by
    have hh := Nat.le_self_pow hpos.ne' (p-1)
    omega
  by_contra! hnone
  let q := C.minFac
  have hq : q.Prime := Nat.minFac_prime hc.ne'
  have hqd : q ∣ C := Nat.minFac_dvd _
  obtain ⟨hqn, hmax⟩ :=
    (cyclo_dvd_prime_is_largest_or_exact hn.ne_zero hq hqd).resolve_left (hnone q hq)
  have hval : C.factorization q ≤ 1 := by
    by_cases hq2 : q ≠ 2
    · exact cyclo_factorization_le_one_of_dvd_index hp1 hn hq hq2 hqn hqd
    rw [not_ne_iff.mp hq2] at hqn hmax ⊢
    dsimp only [C]
    clear * - hp1 hn2 hqn hmax hc
    have hc' : 1 < ((cyclotomic n ℤ).eval (p : ℤ)).natAbs := hc
    clear hc C
    obtain ⟨d,rfl⟩ := hqn
    let C := ((cyclotomic (2*d) ℤ).eval (p : ℤ)).natAbs
    have hc : 1 < C := hc'
    change C.factorization 2 ≤ 1
    have hda : 1 < d := by omega
    obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    have h2 := hmax r hr (hrd.trans (dvd_mul_left _ 2))
    have hr2 := hr.two_le
    obtain ⟨u,hu⟩ : 2 ∣ d := by rwa [show r = 2 from by omega] at hrd
    have hpoly := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.mpr (show d ∣ 2*d ∧ d < 2*d from ⟨dvd_mul_left _ _,by omega⟩))
    have heval := map_dvd (evalRingHom (p : ℤ)) hpoly
    change ((X^d-1)*cyclotomic (2*d) ℤ).eval (p : ℤ) ∣
      (X^(2*d)-1 : ℤ[X]).eval (p : ℤ) at heval
    simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one] at heval
    rw [show (p:ℤ)^(2*d)-1 = ((p:ℤ)^d-1)*((p:ℤ)^d+1) by rw [Nat.mul_comm,pow_mul];ring] at heval
    have hnz : (p:ℤ)^d - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt
      (one_lt_pow₀ (by exact_mod_cast hp1) (by omega)))
    obtain ⟨y,hy⟩ := heval
    rw [mul_assoc] at hy
    have hdiv : ((cyclotomic (2*d) ℤ).eval (p : ℤ)) ∣ (p:ℤ)^d+1 :=
      ⟨y,mul_left_cancel₀ hnz hy⟩
    have hd := Int.natAbs_dvd_natAbs.mpr hdiv
    have hm : C ∣ p^d+1 := by
      rw [← Int.natCast_pow, ← Int.natCast_one, ← Int.natCast_add, Int.natAbs_natCast] at hd
      exact hd
    by_contra! h
    have h4 : 4 ∣ p^d+1 := dvd_trans (show 2^2 ∣ C from
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (show C ≠ 0 by omega)).mpr h) hm
    rw [hu,Nat.mul_comm,pow_mul] at h4
    have hz := Nat.mod_eq_zero_of_dvd h4
    rw [Nat.add_mod,Nat.pow_mod] at hz
    have hlt : p^u % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize p^u % 4 = t at *
    interval_cases t <;> contradiction
  have hf : C.factorization = Finsupp.single q (C.factorization q) := by
    ext r
    rw [Finsupp.single_apply]
    split
    · rename_i h
      rw [h]
    · rename_i hne
      by_cases hr : r.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        obtain ⟨hrn, hmax'⟩ :=
          (cyclo_dvd_prime_is_largest_or_exact hn.ne_zero hr hd).resolve_left (hnone r hr)
        exact hne (le_antisymm (hmax' q hq hqn) (hmax r hr hrn))
      · exact Nat.factorization_eq_zero_of_not_prime _ hr
  have hCeq := Nat.eq_pow_of_factorization_eq_single hc.ne_zero hf
  have hcle : C ≤ q := by
    rw [hCeq]
    simpa only [pow_one] using Nat.pow_le_pow_right hq.pos hval
  have htot := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd hqn)
  rw [Nat.totient_prime hq] at htot
  have hlarge : q ≤ (p-1)^n.totient := by
    have htwo : 2 ≤ p-1 := by omega
    calc
      q ≤ 2^(q-1) := by
        have := (q-1).lt_two_pow_self
        omega
      _ ≤ 2^n.totient := Nat.pow_le_pow_right (by decide) htot
      _ ≤ (p-1)^n.totient := Nat.pow_le_pow_left htwo _
  omega

end PrimitiveDivisors


lemma largest {n B : ℕ} (hn : 1 < n) (ho : Odd n)
    (hB : OMA.S_oeis_a342358.sigma n = n.totient * B) {P : ℕ} (hP : P ∈ n.primeFactors)
    (top : ∀ q ∈ n.primeFactors, q ≤ P) :
    B < P ∧ ∀ q : ℕ, q.Prime → q ∣ OMA.S_oeis_a342358.sigma n → q ≤ P := by
  have hp := Nat.prime_of_mem_primeFactors hP
  have po := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hP)
  have hl := hp.two_le
  have hh : 3 ≤ P := by obtain ⟨a,ha⟩ := po; omega
  have odd : ∀ q ∈ n.primeFactors, Odd q ∧ 3 ≤ q := by
    intro q h
    have := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors h)
    have h2 := (Nat.prime_of_mem_primeFactors h).two_le
    exact ⟨this,by obtain ⟨a,ha⟩ := this; omega⟩
  have hcnt := (odd_prod n.primeFactors odd).1 (P+2)
    (by obtain ⟨a,ha⟩ := po; exact ⟨a+1,by omega⟩) (by omega)
    (fun q h => by have := top q h; omega)
  have hsmall := quotient_small hn ho hB
  have hpos : 0 < OMA.S_oeis_a342358.sigma n := by
    have he : OMA.S_oeis_a342358.sigma n = σ 1 n := by rw [sigma_one_apply]; rfl
    rw [he]
    exact sigma_pos _ _ (by omega)
  have hbl : B < P := by omega
  refine ⟨hbl,?_⟩
  intro q hq hdiv
  rw [hB] at hdiv hpos
  rcases hq.dvd_mul.mp hdiv with h|h
  · have eq := Nat.totient_mul_prod_primeFactors n
    have hd := dvd_mul_of_dvd_left h (∏ p ∈ n.primeFactors, p)
    rw [eq] at hd
    rcases hq.dvd_mul.mp hd with h'|h'
    · exact top q (Nat.mem_primeFactors.mpr ⟨hq,h',by omega⟩)
    · obtain ⟨r,hr,hd'⟩ := (hq.prime.dvd_finsetProd_iff _).mp h'
      have := (odd r hr).2
      exact (Nat.le_of_dvd (by omega : 0 < r-1) hd').trans (by have := top r hr; omega)
  · have hb : 0 < B := by by_contra! h'; rw [Nat.eq_zero_of_le_zero h',mul_zero] at hpos; omega
    exact (Nat.le_of_dvd hb h).trans hbl.le

lemma forcing {n P p d : ℕ} (hn : 1 < n) (ho : Odd n)
    (bound : ∀ q : ℕ, q.Prime → q ∣ OMA.S_oeis_a342358.sigma n → q ≤ P)
    (hp : p ∈ n.primeFactors) (hd : 2 < d) (hdv : d ∣ n.factorization p + 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ OMA.S_oeis_a342358.sigma n ∧ d ∣ q-1 ∧ d < q ∧ q ≤ P := by
  have hp3 : 3 ≤ p := by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    obtain ⟨a,ha⟩ := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    omega
  obtain ⟨q,hq,ord⟩ := PrimitiveDivisors.exists_prime_of_exact_order hp3 hd
  have dd := PrimitiveDivisors.prime_dvd_geometric_sum_of_exact_order (by omega : 1 < d) hq ord hdv
  have div : q ∣ OMA.S_oeis_a342358.sigma n := by
    have he : OMA.S_oeis_a342358.sigma n = σ 1 n := by rw [sigma_one_apply]; rfl
    rw [he,sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (by omega : n ≠ 0)]
    simp only [mul_one]
    exact dd.trans (dvd_prod_of_mem _ hp)
  let : Fact q.Prime := ⟨hq⟩
  have hz : (p : ZMod q) ≠ 0 := by
    intro h
    rw [h,orderOf_zero] at ord
    omega
  have hdq := ZMod.orderOf_dvd_card_sub_one hz
  rw [ord] at hdq
  have := hq.two_le
  have := Nat.le_of_dvd (by omega : 0 < q-1) hdq
  exact ⟨q,hq,div,hdq,by omega,bound q hq div⟩


lemma restrictions {n P : ℕ} (ht : IsTerm n) (hn : 1 < n) (ho : Odd n)
    (hP : P ∈ n.primeFactors) (top : ∀ q ∈ n.primeFactors, q ≤ P) :
    (∀ p ∈ n.primeFactors, n.factorization p + 1 < P) ∧
    ∃ B H : ℕ, 0 < B ∧ B ≤ 2*n.primeFactors.card ∧ B < P ∧
      OMA.S_oeis_a342358.sigma n = n.totient * B ∧ H ∣ n ∧ P ∣ H ∧ ¬ P^2 ∣ H ∧ H < OMA.S_oeis_a342358.tau n ∧
      B*H*(∏ p ∈ n.primeFactors, (p-1)) = OMA.S_oeis_a342358.tau n*(∏ p ∈ n.primeFactors, p) ∧ n*OMA.S_oeis_a342358.tau n = OMA.S_oeis_a342358.sigma n*H := by
  obtain ⟨_,⟨B,hB⟩,⟨A,hA⟩,⟨H,hH⟩⟩ := ht
  obtain ⟨hl,upper⟩ := largest hn ho hB hP top
  have hp := Nat.prime_of_mem_primeFactors hP
  obtain ⟨a,ha⟩ := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hP)
  have := hp.two_le
  have hlen : ∀ p ∈ n.primeFactors, n.factorization p + 1 < P := by
    intro p h
    by_cases hd : 2 < n.factorization p + 1
    · obtain ⟨q,_,_,_,h1,h2⟩ := forcing hn ho upper h hd (dvd_refl _)
      omega
    · omega
  have hs : n < OMA.S_oeis_a342358.sigma n := by
    have hh : ({1,n} : Finset ℕ) ⊆ n.divisors := by
      intro a h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> exact Nat.mem_divisors.mpr ⟨by simp,by omega⟩
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x) hh (by intros;omega)
    unfold OMA.S_oeis_a342358.sigma
    rw [sum_insert (by simpa using hn.ne),sum_singleton] at this
    omega
  have bp : 0 < B := by by_contra! h; rw [hB,Nat.eq_zero_of_le_zero h,mul_zero] at hs;omega
  have hta : 0 < OMA.S_oeis_a342358.tau n := by by_contra! h; rw [hA,Nat.eq_zero_of_le_zero h,zero_mul] at hs;omega
  have hep : 0 < H := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at hH; exact (Nat.mul_pos (by omega : 0 < n) hta).ne' hH
  have he : n = A * H := Nat.eq_of_mul_eq_mul_left hta (by rw [← Nat.mul_assoc,← hA,← hH,mul_comm])
  have lt : H < OMA.S_oeis_a342358.tau n := Nat.lt_of_mul_lt_mul_left (by rw [hH]; exact Nat.mul_lt_mul_of_pos_right hs hep)
  let R := ∏ p ∈ n.primeFactors, p
  let D := ∏ p ∈ n.primeFactors, (p-1)
  have eq : B * H * D = OMA.S_oeis_a342358.tau n * R := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n)
    calc
      _ = (n * D) * B * H := by ring
      _ = n.totient * R * B * H := by rw [Nat.totient_mul_prod_primeFactors]
      _ = OMA.S_oeis_a342358.sigma n * H * R := by rw [hB];ring
      _ = _ := by rw [← hH];ring
  have rp : P ∣ R := dvd_prod_of_mem _ hP
  have dn : ¬ P ∣ D := by
    intro h
    obtain ⟨p,hp',hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    have := (Nat.prime_of_mem_primeFactors hp').two_le
    have := Nat.le_of_dvd (by omega : 0 < p-1) hdiv
    have := top p hp'
    omega
  have ph : P ∣ H := by
    have hh : P ∣ B * H * D := eq.symm ▸ dvd_mul_of_dvd_right rp (OMA.S_oeis_a342358.tau n)
    exact (hp.dvd_mul.mp ((hp.dvd_mul.mp hh).resolve_right dn)).resolve_left
      (fun hv => hl.not_ge (Nat.le_of_dvd bp hv))
  refine ⟨hlen,B,H,bp,quotient_small hn ho hB,hl,hB,⟨A,he.trans (mul_comm _ _)⟩,ph,?_,lt,eq,hH⟩
  intro hpp
  have hh : P^2 ∣ OMA.S_oeis_a342358.tau n * R := by rw [← eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpp _) _
  have np : ¬P ∣ OMA.S_oeis_a342358.tau n := by
    unfold OMA.S_oeis_a342358.tau
    rw [Nat.card_divisors (by omega : n ≠ 0)]
    intro h
    obtain ⟨p,hm,hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    exact (hlen p hm).not_ge (Nat.le_of_dvd (by omega) hdiv)
  have mul : P * P ∣ R := by
    rw [← sq]
    exact ((hp.coprime_iff_not_dvd.mpr np).pow_left 2).dvd_of_dvd_mul_left hh
  have eqR : R = P * ∏ p ∈ n.primeFactors.erase P, p :=
    (mul_prod_erase n.primeFactors (fun p => p) hP).symm
  rw [eqR] at mul
  have d := Nat.dvd_of_mul_dvd_mul_left hp.pos mul
  obtain ⟨p,hm,hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
  exact (mem_erase.mp hm).1 ((Nat.prime_dvd_prime_iff_eq hp
    (Nat.prime_of_mem_primeFactors (mem_erase.mp hm).2)).mp hdiv).symm



lemma peel {n P r j B H : ℕ} (hp : P.Prime) (hr : 0 < r)
    (htop : ∀ q ∈ r.primeFactors, q < P)
    (hB : 0 < B) (hBP : B < P)
    (he : n = P^(j+1) * r)
    (hs : OMA.S_oeis_a342358.sigma n = n.totient * B)
    (hh : n * OMA.S_oeis_a342358.tau n = OMA.S_oeis_a342358.sigma n * H) (hd : H ∣ n) (hpH : P ∣ H) (h2 : ¬P^2 ∣ H) :
    let F := r.totient
    let C := OMA.S_oeis_a342358.sigma r
    let W := ∑ i ∈ range (j+2), P^i
    C * W = B * F * P^j * (P-1) ∧ C < B * F ∧ B * F < C + 2 * F ∧
    P = (2 * (B*F)-1) / (B*F-C) ∧ C.factorization P = j ∧ C ∣ OMA.S_oeis_a342358.sigma n ∧
    ∃ h : ℕ, h ∣ r ∧ B * F * (P-1) * h = r * OMA.S_oeis_a342358.tau r * (j+2) := by
  intro F C W
  have hn : ¬ P ∣ r := by
    intro hrp
    exact (htop P (Nat.mem_primeFactors.mpr ⟨hp,hrp,hr.ne'⟩)).false
  have cop := (hp.coprime_iff_not_dvd.mpr hn).pow_left (j+1)
  have ss : OMA.S_oeis_a342358.sigma n = C * W := by
    have e (x : ℕ) : OMA.S_oeis_a342358.sigma x = σ 1 x := by rw [sigma_one_apply]; rfl
    unfold C W
    rw [e,e,he,isMultiplicative_sigma.map_mul_of_coprime cop,sigma_one_apply_prime_pow hp,mul_comm]
  have st : OMA.S_oeis_a342358.tau n = OMA.S_oeis_a342358.tau r * (j+2) := by
    have e (x : ℕ) : OMA.S_oeis_a342358.tau x = σ 0 x := by rw [sigma_zero_apply]; rfl
    rw [e,e,he,isMultiplicative_sigma.map_mul_of_coprime cop,sigma_zero_apply_prime_pow hp,mul_comm]
  have eq : C * W = B * F * P^j * (P-1) := by
    rw [← ss,hs,he,Nat.totient_mul cop,Nat.totient_prime_pow hp (Nat.succ_pos j)]
    unfold F
    rw [show j.succ - 1 = j from by omega]
    ring
  have hp0 := hp.pos
  have hp1 := hp.one_lt
  have hfp : 0 < F := Nat.totient_pos.mpr hr
  have hm : 0 < P-1 := by omega
  have cp : 0 < C := Nat.pos_of_mul_pos_right (show 0 < C*W by rw [eq];positivity)
  have wp : 0 < W := Nat.pos_of_mul_pos_left (show 0 < C*W by rw [eq];positivity)
  have lt : C < B*F := by
    have ll : P^j*(P-1) < W := by
      have hw : P^(j+1) ≤ W := by unfold W; rw [sum_range_succ]; omega
      exact lt_of_lt_of_le (by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)) hw
    suffices C * W < B * F * W from Nat.lt_of_mul_lt_mul_right this
    rw [eq,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left ll (by positivity)
  have u : W * (P-1) ≤ P^(j+2) := by
      unfold W
      rw [geom_sum_mul_of_one_le hp0]
      omega
  have hu : B*F*(P-1)^2 ≤ C*P^2 := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < P^j)
      calc
        _ = C * W * (P-1) := by rw [eq];ring
        _ = C * (W * (P-1)) := mul_assoc _ _ _
        _ ≤ _ := Nat.mul_le_mul_left C u
        _ = _ := by rw [pow_add];ring
  have hi : B*F < C + 2*F := by
    suffices B*F * P^2 < (C + 2*F) * P^2 from Nat.lt_of_mul_lt_mul_right this
    have aux : P = (P-1)+1 := by omega
    have hid : B*F*P^2 + B*F = B*F*(P-1)^2 + 2*P*(B*F) := by
      generalize hy : P-1 = y at *
      rw [aux];ring
    nlinarith only [hid,hu,Nat.mul_lt_mul_of_pos_left hBP (by positivity : 0 < 2*P*F),
      Nat.zero_le (B*F)]
  have formula : P = (2 * (B*F)-1) / (B*F-C) := by
    have hu' : C * (P+1) ≤ B*F*(P-1) := by
      have hw : P^j*(P+1) ≤ W := by
        unfold W
        rw [sum_range_succ,sum_range_succ,pow_succ P j]
        rw [mul_add,mul_one]
        omega
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < P^j)
      calc
        _ = C*(P^j*(P+1)) := by ring
        _ ≤ C*W := Nat.mul_le_mul_left _ hw
        _ = _ := by rw [eq];ring
    have hid : B*F*P^2 + B*F = B*F*(P-1)^2 + 2*P*(B*F) := by
      have aux : P = (P-1)+1 := by omega
      generalize hy : P-1 = y at *
      rw [aux];ring
    have aux : B*F*(P-1) + B*F = B*F*P := by
      rw [← Nat.mul_succ, show (P-1).succ = P by omega]
    have dif : B*F-C+C = B*F := Nat.sub_add_cancel lt.le
    have a1 : P*(B*F-C) < 2*(B*F) := by
      suffices P*(P*(B*F-C)) < P*(2*(B*F)) from Nat.lt_of_mul_lt_mul_left this
      nlinarith only [hid,hu,Nat.mul_pos hB hfp,congrArg (fun z => z*P^2) dif]
    have a2 : 2*(B*F) ≤ (P+1)*(B*F-C) := by
      nlinarith only [hu',aux,congrArg (fun z => z*(P+1)) dif]
    have hpos := Nat.sub_pos_of_lt lt
    apply le_antisymm
    · exact (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.succ_eq_add_one]; omega))
  have wn : ¬ P ∣ W := by
    unfold W
    rw [sum_range_succ',pow_zero]
    have hv : P ∣ ∑ i ∈ range (j+1), P^(i+1) := dvd_sum fun i _ => dvd_pow_self P (by omega)
    exact fun h => hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right hv).mp h))
  have fn : ¬ P ∣ F := by
    intro h
    have hd' := dvd_mul_of_dvd_left h (∏ q ∈ r.primeFactors, q)
    unfold F at hd'
    rw [Nat.totient_mul_prod_primeFactors] at hd'
    obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp ((hp.dvd_mul.mp hd').resolve_left hn)
    have := (Nat.prime_of_mem_primeFactors hq).two_le
    have := htop q hq
    have := Nat.le_of_dvd (by omega : 0 < q-1) hdiv
    omega
  have val : C.factorization P = j := by
    have hv := congrArg (fun z : ℕ => z.factorization P) eq
    have nb : ¬P ∣ B := fun h => hBP.not_ge (Nat.le_of_dvd hB h)
    have nm : ¬P ∣ P-1 := fun h => (Nat.le_of_dvd hm h).not_gt (by omega)
    simp only [Nat.factorization_mul cp.ne' wp.ne',
      Nat.factorization_mul (by positivity : B*F*P^j ≠ 0) hm.ne',
      Nat.factorization_mul (by positivity : B*F ≠ 0) (by positivity : P^j ≠ 0),
      Nat.factorization_mul hB.ne' hfp.ne', Finsupp.add_apply,Nat.factorization_pow_self hp,
      Nat.factorization_eq_zero_of_not_dvd wn,Nat.factorization_eq_zero_of_not_dvd nb,
      Nat.factorization_eq_zero_of_not_dvd fn,Nat.factorization_eq_zero_of_not_dvd nm,
      zero_add,add_zero] at hv
    exact hv
  obtain ⟨h,rfl⟩ := hpH
  have hc : h.Coprime P := (hp.coprime_iff_not_dvd.mpr (fun z => h2 (by rw [sq];exact Nat.mul_dvd_mul_left _ z))).symm
  have hd' : h ∣ r := (hc.pow_right (j+1)).dvd_of_dvd_mul_left
    (he ▸ (dvd_mul_left h P).trans hd)
  refine ⟨eq,lt,hi,formula,val,⟨W,ss⟩,h,hd',?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < P^(j+1))
  calc
    _ = (C * W) * (P*h) := by rw [eq,pow_succ];ring
    _ = _ := by rw [← ss,← hh,st,he];ring


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342358.main := by
  intro single repeated n term odd
  by_contra hne
  have hn : 1 < n := lt_of_le_of_ne term.1 (Ne.symm hne)
  have hn0 := hn.ne_zero
  have ne := Nat.nonempty_primeFactors.mpr hn
  let P := n.primeFactors.max' ne
  have hm : P ∈ n.primeFactors := max'_mem _ ne
  have hp := Nat.prime_of_mem_primeFactors hm
  have top : ∀ q ∈ n.primeFactors, q ≤ P := fun q h => le_max' _ q h
  obtain ⟨len,B,H,hb,_,hbp,hbq,hd,hph,hpp,hlt,_,hH⟩ :=
    restrictions term hn odd hm top
  have upper := (largest hn odd hbq hm top).2
  let r := ordCompl[P] n
  have he0 : P^(n.factorization P) * r = n := Nat.ordProj_mul_ordCompl_eq_self n P
  have hr : 0 < r := Nat.ordCompl_pos P hn0
  have hrn : r ∣ n := ⟨_,he0.symm.trans (mul_comm _ _)⟩
  have ro := odd.of_dvd_nat hrn
  have small : ∀ q ∈ r.primeFactors, q < P ∧ r.factorization q + 1 < P := by
    intro q hq
    have h := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      (Nat.dvd_of_mem_primeFactors hq).trans hrn,hn0⟩
    have hne' : q ≠ P := by
      intro he
      subst q
      exact Nat.not_dvd_ordCompl hp hn0 (Nat.dvd_of_mem_primeFactors hq)
    refine ⟨lt_of_le_of_ne (top q h) hne',?_⟩
    exact lt_of_le_of_lt (Nat.succ_le_succ ((Nat.factorization_le_iff_dvd hr.ne' hn0).mpr hrn q)) (len q h)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero
    (hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hm)).ne'
  rw [hj] at he0
  have hl := len P hm
  rw [hj] at hl
  obtain ⟨eq,lo,hi,formula,val,hdiv,h,dh,eqh⟩ :=
    peel hp hr (fun q hq => (small q hq).1) hb hbp he0.symm hbq hH hd hph hpp
  have lt : P < (j+2)*OMA.S_oeis_a342358.tau r := by
    have he (x : ℕ) : OMA.S_oeis_a342358.tau x = σ 0 x := by rw [sigma_zero_apply]; rfl
    have hc : (P^(j+1)).Coprime r := (Nat.coprime_ordCompl hp hn0).pow_left _
    have hh : 0 < H := by by_contra! hz; exact hpp (by rw [Nat.eq_zero_of_le_zero hz];simp)
    have ht := (Nat.le_of_dvd hh hph).trans_lt hlt
    rw [he,← he0,isMultiplicative_sigma.map_mul_of_coprime hc,sigma_zero_apply_prime_pow hp] at ht
    rw [he];exact ht
  by_cases hj0 : j = 0
  · subst hj0
    have e : OMA.S_oeis_a342358.sigma r * (P+1) = B*r.totient*(P-1) := by
      simpa [sum_range_succ, Nat.add_comm 1 P] using eq
    have e' : 2*(r*OMA.S_oeis_a342358.tau r) = OMA.S_oeis_a342358.sigma r * (P+1) * h := by rw [e,eqh];ring
    obtain ⟨u,hu⟩ := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hm)
    have harmonic : OMA.S_oeis_a342358.sigma r ∣ r*OMA.S_oeis_a342358.tau r := by
      refine ⟨(u+1)*h, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_⟩
      rw [e',hu];ring
    have f := single r hr ro harmonic B lo hi
    dsimp only at f
    rw [← formula] at f
    exact f hp hbp lt small h dh e' e
  · have f := repeated r hr ro B lo hi
    dsimp only at f
    rw [← formula,val] at f
    exact f hp hbp (by omega) hl lt small
      (fun q hq => upper q (Nat.prime_of_mem_primeFactors hq)
        ((Nat.dvd_of_mem_primeFactors hq).trans hdiv)) h dh eqh eq

end OMA.R_oeis_a342358_R2
