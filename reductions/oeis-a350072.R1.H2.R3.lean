import OMAReductions.R_oeis_a350072_R1
import Mathlib

/-!
# The squarefree branch of OEIS A350072

The original conjecture is by Antti Karttunen. The parent reduction is by
@yuka30240. We use its successor lemmas. Credit to @neurofoo for the
largest-prime deficit and to the reductions oeis-a350072.R1.H2.R2 and
oeis-a364131.R2.H1.R1.H1.R1.H2.R1 for the separation and telescoping ideas.

Every fully used successor q has a supplier p with 5q ≤ 2p+1. Assign weight
q^(1/3) to q. Among the successors q with q² ≥ 65536 Q, the ones supplied
in this way by any one p have total weight at most 9/10 the weight of the
successor of p. There are at most two exceptions to full use in that range.
The resulting sum bound controls the upper product even for unbounded
support size. The lower product telescopes.

The two inputs isolate a finite lower-bound certificate and a statement
about prime gaps only. For the latter see Carneiro, Milinovich and
Soundararajan, Fourier optimization and prime gaps, Theorem 5 (under RH).
Neither analytic number theory nor a proof of RH is imported here.
-/

namespace OMA.R_oeis_a350072_R1_H2_R3
open Finset OMA.S_oeis_a350072
open OMA.R_oeis_a350072_R1 (next_spec next_le successor_injective least_cubic shift_exponent)

/-- A finite obstruction at the minimum. -/
def H1 : Prop :=
  ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ p % 6 = 5 ∧ nextPrime p % 6 = 1) →
    (∀ p ∈ S, ∀ r : ℕ, r.Prime → r ∣ p^2+p+1 → ∃ u ∈ S, nextPrime u = r) →
    ∀ m ∈ S, 768 ≤ m

/-- A purely arithmetic prime-gap estimate, needed only in the upper range. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 98304 ≤ p →
    (nextPrime p - p)^3 * nextPrime p ≤ 8 * p^3

lemma succ_sep {a b : ℕ} (pa : a.Prime) (pb : b.Prime) (ne : a ≠ b) :
    (nextPrime a).Coprime (nextPrime b) :=
  (Nat.coprime_primes (next_spec a).2 (next_spec b).2).mpr
    (fun eq => ne (successor_injective pa pb eq))

lemma distinct_product {T : Finset ℕ} {z : ℕ}
    (pr : ∀ p ∈ T, p.Prime) (div : ∀ p ∈ T, nextPrime p ∣ z) :
    (∏ p ∈ T, nextPrime p) ∣ z := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    rw [prod_insert hp]
    have hcop : (nextPrime p).Coprime (∏ u ∈ T, nextPrime u) := by
      apply Nat.coprime_prod_right_iff.mpr
      exact fun u hu => succ_sep (pr _ (mem_insert_self ..)) (pr _ (mem_insert_of_mem hu))
        (fun e => hp (e.symm ▸ hu))
    exact hcop.mul_dvd_of_dvd_of_dvd (div _ (mem_insert_self ..))
      (ih (fun _ h => pr _ (mem_insert_of_mem h)) (fun _ h => div _ (mem_insert_of_mem h)))

lemma block_short (p : ℕ) (hp : 0 < p) : p^2+p+1 < (nextPrime p)^2 := by
  have e := Nat.pow_le_pow_left (show p+1 ≤ nextPrime p from (next_spec p).1) 2
  nlinarith only [e,hp]

/-- If two small prime factors are removed from a block, at least one
more prime remains and it is at least 768. Repetitions are allowed. -/
lemma two_removed {p q r : ℕ}
    (h : ∀ t : ℕ, t.Prime → t ∣ p^2+p+1 → 768 ≤ t)
    (a : 5*q ≤ 2*p+1) (b : 5*r ≤ 2*p+1)
    (d : q*r ∣ p^2+p+1) : 768 * (q*r) ≤ p^2+p+1 := by
  obtain ⟨c,hc⟩ := d
  have ne : c ≠ 1 := by
    intro he
    rw [he,mul_one] at hc
    nlinarith only [Nat.mul_le_mul a b,hc, Nat.zero_le p, sq_nonneg p]
  obtain ⟨t,pt,dt⟩ := Nat.exists_prime_and_dvd ne
  have cp : 0 < c := by
    by_contra! hx
    rw [show c = 0 by omega,mul_zero] at hc
    omega
  have le := (h t pt (dt.trans (by rw [hc]; exact dvd_mul_left _ _))).trans (Nat.le_of_dvd cp dt)
  rw [hc,mul_comm 768]
  exact Nat.mul_le_mul_left _ le

/-- The two possible roots of X²+X+1 cannot both occur below (5q-1)/2
in our residue class. -/
lemma short_unique {a b q : ℕ} (ab : a < b) (pq : q.Prime)
    (ra : a%6=5) (rb : b%6=5) (rq : q%6=1) (hb : 2*b+1 < 5*q)
    (da : q ∣ a^2+a+1) (db : q ∣ b^2+b+1) : False := by
  have eq : (b-a)*(b+a+1)+(a^2+a+1) = b^2+b+1 := by
    have he : b-a+a=b := by omega
    generalize b-a=d at he ⊢
    rw [← he]
    ring
  have dd : q ∣ (b-a)*(b+a+1) := (Nat.dvd_add_iff_left da).mpr (eq.symm ▸ db)
  rcases pq.dvd_mul.mp dd with ⟨k,hk⟩|⟨k,hk⟩
  · have nz : k ≠ 0 := by intro h; rw [h,mul_zero] at hk; omega
    have lt : k < 5 := by
      by_contra! ge
      have := Nat.mul_le_mul_left q ge
      omega
    have e := Nat.mul_mod q k 6
    rw [rq,one_mul,Nat.mod_mod] at e
    omega
  · have lt : k < 5 := by
      by_contra! ge
      have := Nat.mul_le_mul_left q ge
      omega
    have e := Nat.mul_mod q k 6
    rw [rq,one_mul,Nat.mod_mod] at e
    omega

/-- A double occurrence always uses a base at least (5q-1)/2. -/
lemma supplier {S : Finset ℕ} {q : ℕ} (pq : q.Prime) (rq : q%6=1)
    (res : ∀ p ∈ S, p%6=5)
    (fac : ∀ p ∈ S, ∀ r : ℕ, r.Prime → r ∣ p^2+p+1 → 768 ≤ r)
    (d : q^2 ∣ ∏ p ∈ S, (p^2+p+1)) :
    ∃ p ∈ S, q ∣ p^2+p+1 ∧ 5*q ≤ 2*p+1 := by
  by_contra! small
  have dq := (dvd_pow_self q (by decide : (2:ℕ) ≠ 0)).trans d
  obtain ⟨p,hp,dp⟩ := (pq.prime.dvd_finsetProd_iff _).mp dq
  have cp : q.Coprime (∏ a ∈ S.erase p, (a^2+a+1)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro a ha
    obtain ⟨ne,mem⟩ := mem_erase.mp ha
    apply pq.coprime_iff_not_dvd.mpr
    intro da
    rcases lt_or_gt_of_ne ne with h|h
    · exact short_unique h pq (res a mem) (res p hp) rq (small p hp dp) da dp
    · exact short_unique h pq (res p hp) (res a mem) rq (small a mem da) dp da
  have ds : q*q ∣ p^2+p+1 := by
    rw [← sq]
    apply (cp.pow_left 2).dvd_of_dvd_mul_right
    rwa [mul_prod_erase S (fun a => a^2+a+1) hp]
  obtain ⟨k,hk⟩ := ds
  have kp : 0 < k := by
    by_contra! le
    rw [show k = 0 by omega, mul_zero] at hk
    omega
  have kn : k ≠ 1 := by
    intro he
    rw [he,mul_one] at hk
    rcases le_or_gt q p with h|h
    · nlinarith only [hk, Nat.pow_le_pow_left h 2, Nat.zero_le p]
    · nlinarith only [hk, Nat.pow_le_pow_left (show p+1 ≤ q from h) 2, res p hp,
        show 0 < p by have := res p hp; omega]
  obtain ⟨r,pr,dr⟩ := Nat.exists_prime_and_dvd kn
  have lo := (fac p hp r pr (dr.trans (by rw [hk]; exact dvd_mul_left _ _))).trans
    (Nat.le_of_dvd kp dr)
  have hi := Nat.pow_le_pow_left (show 2*p+2 ≤ 5*q from small p hp dp) 2
  nlinarith only [hk,hi,Nat.mul_le_mul_left (q*q) lo,pq.pos, sq_nonneg q,Nat.zero_le p]

lemma cube_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^3 ≤ y^3) : x ≤ y :=
  (pow_le_pow_iff_left₀ hx hy (by decide : (3:ℕ) ≠ 0)).mp h

lemma pair_weight {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z)
    (h1 : 4*x ≤ 3*z) (h2 : 4*y ≤ 3*z)
    (h : 768 * (x^3*y^3) ≤ (z^3)^2) : 10*(x+y) ≤ 9*z := by
  have hp : 80 * (x*y) ≤ 9 * z^2 := by
    apply cube_le (by positivity) (by positivity)
    linarith only [h, show 0 ≤ z^6 by positivity]
  apply le_of_mul_le_mul_right _ hz
  nlinarith only [hp,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

lemma triple_weight {x y z d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hd : 0 < d) (a : 4*x ≤ 3*d) (b : 4*y ≤ 3*d) (c : 4*z ≤ 3*d)
    (lo1 : 125000 ≤ x^3) (lo2 : 125000 ≤ y^3) (lo3 : 125000 ≤ z^3)
    (h : x^3*(y^3*z^3) ≤ (d^3)^2) : 10*(x+(y+z)) ≤ 9*d := by
  have hxy : 50*(x*y) ≤ d^2 := by
    apply cube_le (by positivity) (by positivity)
    linarith only [h, mul_le_mul_of_nonneg_left lo3 (show 0 ≤ x^3*y^3 by positivity)]
  have hxz : 50*(x*z) ≤ d^2 := by
    apply cube_le (by positivity) (by positivity)
    linarith only [h, mul_le_mul_of_nonneg_left lo2 (show 0 ≤ x^3*z^3 by positivity)]
  have hyz : 50*(y*z) ≤ d^2 := by
    apply cube_le (by positivity) (by positivity)
    linarith only [h, mul_le_mul_of_nonneg_left lo1 (show 0 ≤ y^3*z^3 by positivity)]
  by_contra! bad
  have ht : 0 < 10*(x+(y+z))-9*d := sub_pos.mpr bad
  nlinarith only [hxy,hxz,hyz, mul_le_mul_of_nonneg_right a hx,
    mul_le_mul_of_nonneg_right b hy, mul_le_mul_of_nonneg_right c hz,
    mul_pos ht hd, sq_nonneg (10*(x+(y+z))-9*d),sq_nonneg d]

lemma few_large {T : Finset ℕ} {Q : ℕ}
    (big : ∀ u ∈ T, Q < nextPrime u ^ 2)
    (sm : (∏ u ∈ T, nextPrime u) ≤ Q^2) : T.card ≤ 3 := by
  by_contra! h
  have ne : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨u,hu,mn⟩ := exists_min_image T nextPrime ne
  have l := (Nat.pow_le_pow_right (next_spec u).2.pos (show 4 ≤ T.card by omega)).trans
    ((pow_card_le_prod T nextPrime _ mn).trans sm)
  rw [show (4:ℕ) = 2*2 by decide, pow_mul] at l
  exact (big u hu).not_ge ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp l)

lemma single_weight {p u : ℕ} {w : ℕ → ℝ}
    (wp : ∀ a, 0 < w a) (wc : ∀ a, w a ^ 3 = (nextPrime a : ℝ))
    (h : 5*nextPrime u ≤ 2*p+1) : 4*w u ≤ 3*w p := by
  apply cube_le (by have := wp u; positivity) (by have := wp p; positivity)
  rw [mul_pow,mul_pow,wc,wc]
  exact_mod_cast (show 4^3 * nextPrime u ≤ 3^3 * nextPrime p by have := (next_spec p).1; omega)

/- Each block can act as a large supplier for at most three high successors.
In each case the sum of their cube roots contracts by a fixed factor. -/
set_option maxHeartbeats 900000 in
lemma block_weight (T : Finset ℕ) {p Q : ℕ} {w : ℕ → ℝ}
    (wp : ∀ a, 0 < w a) (wc : ∀ a, w a ^ 3 = (nextPrime a : ℝ))
    (hp : 0 < p) (qt : nextPrime p ≤ Q)
    (fac : ∀ r : ℕ, r.Prime → r ∣ p^2+p+1 → 768 ≤ r)
    (pr : ∀ u ∈ T, u.Prime)
    (big : ∀ u ∈ T, Q < nextPrime u ^ 2 ∧ 125000 ≤ nextPrime u)
    (edges : ∀ u ∈ T, nextPrime u ∣ p^2+p+1 ∧ 5*nextPrime u ≤ 2*p+1) :
    10*(∑ u ∈ T, w u) ≤ 9*w p := by
  have dvd := distinct_product pr fun u hu => (edges u hu).1
  have sm := (Nat.le_of_dvd (Nat.succ_pos _) dvd).trans (block_short p hp).le
  have few := few_large (fun u hu => (big u hu).1) (sm.trans (Nat.pow_le_pow_left qt 2))
  have up (u : ℕ) (hu : u ∈ T) := single_weight wp wc (edges u hu).2
  have lo (u : ℕ) (hu : u ∈ T) : 125000 ≤ w u^3 := by rw [wc]; exact_mod_cast (big u hu).2
  rcases (show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3 by omega) with h|h|h|h
  · rw [card_eq_zero.mp h, sum_empty]
    linarith [wp p]
  · obtain ⟨u,rfl⟩ := card_eq_one.mp h
    rw [sum_singleton]
    linarith only [up u (mem_singleton_self _), wp p]
  · obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp h
    rw [sum_pair ne]
    rw [prod_pair ne] at dvd
    have hu : u ∈ ({u,v} : Finset ℕ) := by simp
    have hv : v ∈ ({u,v} : Finset ℕ) := by simp
    have rem := (two_removed fac (edges u hu).2 (edges v hv).2 dvd).trans (block_short p hp).le
    apply pair_weight (wp u).le (wp v).le (wp p) (up u hu) (up v hv)
    rw [wc,wc,wc]
    exact_mod_cast rem
  · obtain ⟨u,v,r,uv,ur,vr,rfl⟩ := card_eq_three.mp h
    have ne : u ∉ ({v,r} : Finset ℕ) := by simp [uv,ur]
    rw [sum_insert ne,sum_pair vr]
    rw [prod_insert ne,prod_pair vr] at sm
    have hu : u ∈ ({u,v,r} : Finset ℕ) := by simp
    have hv : v ∈ ({u,v,r} : Finset ℕ) := by simp
    have hr : r ∈ ({u,v,r} : Finset ℕ) := by simp
    apply triple_weight (wp u).le (wp v).le (wp r).le (wp p) (up u hu)
      (up v hv) (up r hr) (lo u hu) (lo v hv) (lo r hr)
    simp only [wc]
    exact_mod_cast sm

/-- Three exceptions would put Q and two primes above sqrt Q in a quotient
which does not exceed Q². -/
lemma few_deficits {T : Finset ℕ} {M c : ℕ}
    (pr : ∀ u ∈ T, u.Prime) (hm : M ∈ T)
    (hi : ∀ u ∈ T, nextPrime M < nextPrime u ^ 2)
    (cp : 0 < c) (sm : c ≤ nextPrime M ^ 2) (qd : nextPrime M ∣ c) :
    (T.filter fun u => nextPrime u ∣ c).card ≤ 2 := by
  let E := T.filter fun u => nextPrime u ∣ c
  have em : M ∈ E := mem_filter.mpr ⟨hm,qd⟩
  have sub : E ⊆ T := filter_subset _ _
  have div := distinct_product (fun u (hu : u ∈ E) => pr u (sub hu))
    (fun _ hu => (mem_filter.mp hu).2)
  have bd := (Nat.le_of_dvd cp div).trans sm
  rw [← mul_prod_erase E nextPrime em, sq (nextPrime M)] at bd
  have bd' := Nat.le_of_mul_le_mul_left bd (next_spec M).2.pos
  change E.card ≤ 2
  by_contra! bad
  have cc : 2 ≤ (E.erase M).card := by rw [card_erase_of_mem em]; omega
  obtain ⟨u,hu,mn⟩ := exists_min_image (E.erase M) nextPrime (card_pos.mp (by omega))
  have big := hi u (sub (mem_of_mem_erase hu))
  exact big.not_ge ((Nat.pow_le_pow_right (next_spec u).2.pos cc).trans
    (((E.erase M).pow_card_le_prod nextPrime _ mn).trans bd'))

/-- A successor not dividing the quotient has two occurrences. Its large
supplier belongs to the same upper range. -/
lemma forced_supplier {S : Finset ℕ} {c u : ℕ} (hu : u ∈ S)
    (res : ∀ p ∈ S, p%6=5 ∧ nextPrime p%6=1)
    (fac : ∀ p ∈ S, ∀ r : ℕ, r.Prime → r ∣ p^2+p+1 → 768 ≤ r)
    (eq : (∏ p ∈ S, nextPrime p^2) = (∏ p ∈ S, (p^2+p+1))*c)
    (miss : ¬ nextPrime u ∣ c) :
    ∃ p ∈ S, nextPrime u ∣ p^2+p+1 ∧ 5*nextPrime u ≤ 2*p+1 := by
  have d : nextPrime u^2 ∣ ∏ p ∈ S, nextPrime p^2 := dvd_prod_of_mem _ hu
  rw [eq] at d
  exact supplier (next_spec u).2 (res u hu).2 (fun p hp => (res p hp).1) fac
    ((((next_spec u).2.coprime_iff_not_dvd.mpr miss).pow_left 2).dvd_of_dvd_mul_right d)

/- Double-count the relation of large supply. Multiple suppliers of a
single q can only make the upper estimate more generous. -/
set_option maxHeartbeats 1200000 in
lemma upper_mass (T : Finset ℕ) {M c : ℕ} {w : ℕ → ℝ}
    (wp : ∀ a, 0 < w a) (wc : ∀ a, w a ^ 3 = (nextPrime a : ℝ))
    (pr : ∀ u ∈ T, u.Prime)
    (top : ∀ u ∈ T, nextPrime u ≤ nextPrime M)
    (big : ∀ u ∈ T, nextPrime M < nextPrime u^2 ∧ 125000 ≤ nextPrime u)
    (fac : ∀ p ∈ T, ∀ r : ℕ, r.Prime → r ∣ p^2+p+1 → 768 ≤ r)
    (few : (T.filter fun u => nextPrime u ∣ c).card ≤ 2)
    (cover : ∀ u ∈ T, ¬ nextPrime u ∣ c →
      ∃ p ∈ T, nextPrime u ∣ p^2+p+1 ∧ 5*nextPrime u ≤ 2*p+1) :
    (∑ u ∈ T, w u) ≤ 20 * w M := by
  classical
  let A := fun p u => nextPrime u ∣ p^2+p+1 ∧ 5*nextPrime u ≤ 2*p+1
  let E := T.filter fun u => nextPrime u ∣ c
  let U := T.filter fun u => ¬ nextPrime u ∣ c
  have part : (∑ u ∈ E, w u) + (∑ u ∈ U, w u) = ∑ u ∈ T, w u :=
    sum_filter_add_sum_filter_not T (fun u => nextPrime u ∣ c) w
  have bd : (∑ u ∈ E, w u) ≤ 2 * w M := by
    have h := sum_le_card_nsmul E w (w M) (fun u hu => by
      apply cube_le (wp u).le (wp M).le
      rw [wc,wc]
      exact_mod_cast top u (mem_filter.mp hu).1)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show E.card ≤ 2 from few)) (wp M).le)
  have lower : (∑ u ∈ U, w u) ≤ ∑ p ∈ T, ∑ u ∈ U with A p u, w u := by
    simp_rw [sum_filter (p := A _)]
    rw [sum_comm]
    apply sum_le_sum
    intro u hu
    obtain ⟨p,hp,d,lo⟩ := cover u (mem_filter.mp hu).1 (mem_filter.mp hu).2
    have he : A p u := ⟨d,lo⟩
    exact (if_pos he : (if A p u then w u else 0) = w u).symm.le.trans
      (single_le_sum (f := fun p => if A p u then w u else 0)
        (fun a _ => by split <;> first | exact (wp u).le | exact le_rfl) hp)
  have upper : 10*(∑ p ∈ T, ∑ u ∈ U with A p u, w u) ≤ 9*(∑ u ∈ T, w u) := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro p hp
    have sub : U.filter (A p) ⊆ T := (filter_subset _ _).trans (filter_subset _ _)
    exact block_weight _ wp wc (pr p hp).pos (top p hp) (fac p hp)
      (fun u hu => pr u (sub hu)) (fun u hu => big u (sub hu)) (fun _ hu => (mem_filter.mp hu).2)
  linarith only [bd,lower,upper,part]

/-- In the lower range consecutive-prime intervals have disjoint interiors.
This version takes an upper bound on the square of each successor. -/
lemma telescope (S : Finset ℕ) (B : ℕ) (hb : 768^2 ≤ B)
    (h : ∀ p ∈ S, 768 ≤ p ∧ p.Prime ∧ nextPrime p ^ 2 ≤ B) :
    768^2 * (∏ p ∈ S, nextPrime p ^ 2) ≤ B * ∏ p ∈ S, (p^2+p+1) := by
  induction S using Finset.induction_on_max generalizing B with
  | empty => simpa using hb
  | insert p S top ih =>
    obtain ⟨lo,pr,ub⟩ := h p (mem_insert_self ..)
    have step := ih (p^2) (Nat.pow_le_pow_left lo 2) (fun v hv =>
      ⟨(h v (mem_insert_of_mem hv)).1,(h v (mem_insert_of_mem hv)).2.1,
        Nat.pow_le_pow_left (next_le (top v hv) pr) 2⟩)
    have ne : p ∉ S := fun hp => (top p hp).false
    rw [prod_insert ne, prod_insert ne, mul_left_comm, ← mul_assoc B]
    exact (Nat.mul_le_mul ub (step.trans
      (Nat.mul_le_mul_right _ (show p^2 ≤ p^2+p+1 by omega)))).trans_eq (by ring)

lemma cube_weights : ∃ w : ℕ → ℝ, (∀ u, 0 < w u) ∧
    (∀ u, w u ^ 3 = (nextPrime u : ℝ)) := by
  refine ⟨fun u => (nextPrime u : ℝ) ^ ((1:ℝ)/3), ?_, ?_⟩
  · intro u
    exact Real.rpow_pos_of_pos (by exact_mod_cast (next_spec u).2.pos) _
  intro u
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma high_one {p M : ℕ} {w : ℕ → ℝ}
    (wp : ∀ a, 0 < w a) (wc : ∀ a, w a^3 = (nextPrime a : ℝ))
    (hp : p.Prime) (h : 65536 * nextPrime M ≤ nextPrime p ^ 2)
    (lo : 196608 ≤ nextPrime p) (gap : H2) :
    (nextPrime p : ℝ) ≤ Real.exp (w p / (20*w M)) * p := by
  obtain ⟨q,hq,lt,le⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have upper := (next_le lt hq).trans le
  have h40 : 40 * w M ≤ w p ^ 2 := by
    apply cube_le (by have := wp M; positivity) (by positivity)
    rw [mul_pow,← pow_mul, show (2:ℕ)*3=3*2 by decide,pow_mul,wc,wc]
    exact_mod_cast (show 40^3 * nextPrime M ≤ nextPrime p^2 by omega)
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have np : (p : ℝ) < nextPrime p := by exact_mod_cast (next_spec p).1
  have g : ((nextPrime p:ℝ)-p) * w p ≤ 2 * p := by
    apply cube_le (mul_nonneg (by linarith only [np]) (wp p).le) (by positivity)
    rw [mul_pow,wc,mul_pow]
    have gn := gap p hp (by omega)
    have gc : ((↑(nextPrime p - p) : ℝ)^3 * nextPrime p) ≤ 8 * (p:ℝ)^3 := by exact_mod_cast gn
    rw [Nat.cast_sub (next_spec p).1.le] at gc
    norm_num
    exact gc
  have bound : ((nextPrime p:ℝ)-p)*(20*w M) ≤ w p * p := by
    apply le_of_mul_le_mul_right _ (wp p)
    nlinarith only [mul_le_mul_of_nonneg_right g (show 0 ≤ 20*w M by have := wp M; positivity),
      mul_le_mul_of_nonneg_right h40 pp.le]
  have ratio := (le_div_iff₀ (by have := wp M; positivity : 0 < 20*w M)).mpr bound
  have e := Real.add_one_le_exp (w p / (20*w M))
  rw [mul_div_right_comm] at ratio
  nlinarith only [ratio, mul_le_mul_of_nonneg_right e pp.le]

lemma high_product (T : Finset ℕ) {M : ℕ} {w : ℕ → ℝ}
    (wp : ∀ a, 0 < w a) (wc : ∀ a, w a^3 = (nextPrime a : ℝ))
    (h : ∀ p ∈ T, p.Prime ∧ 65536 * nextPrime M ≤ nextPrime p ^ 2 ∧ 196608 ≤ nextPrime p)
    (gap : H2) (mass : (∑ p ∈ T, w p) ≤ 20*w M) :
    (∏ p ∈ T, nextPrime p^2) < 9 * ∏ p ∈ T, (p^2+p+1) := by
  have total : (∑ p ∈ T, w p/(20*w M)) ≤ 1 := by
    rw [← sum_div]
    exact (div_le_one (by have := wp M; positivity)).mpr mass
  have ep : (∏ p ∈ T, Real.exp (w p/(20*w M))) < 3 := by
    rw [← Real.exp_sum]
    exact (Real.exp_le_exp.mpr total).trans_lt Real.exp_one_lt_three
  have pp : 0 < ∏ p ∈ T, (p : ℝ) := prod_pos fun p hp => by exact_mod_cast (h p hp).1.pos
  have up : (∏ p ∈ T, (nextPrime p:ℝ)) < 3 * ∏ p ∈ T, (p:ℝ) := calc
    _ ≤ ∏ p ∈ T, Real.exp (w p/(20*w M)) * (p:ℝ) :=
      prod_le_prod (fun _ _ => by positivity)
        fun p hp => high_one wp wc (h p hp).1 (h p hp).2.1 (h p hp).2.2 gap
    _ = _ := prod_mul_distrib
    _ < _ := mul_lt_mul_of_pos_right ep pp
  have uq : (∏ p ∈ T, nextPrime p) < 3 * ∏ p ∈ T, p := by
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    exact up
  have hh := Nat.pow_lt_pow_left uq (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow, ← prod_pow, ← prod_pow] at hh
  exact hh.trans_le (Nat.mul_le_mul_left _ (prod_le_prod' fun p _ => by omega))

lemma combine_products (S : Finset ℕ) (M : ℕ)
    (hQ : 768^2 ≤ nextPrime M)
    (facts : ∀ p ∈ S, 768 ≤ p ∧ p.Prime)
    (upper : (∏ p ∈ S with 65536 * nextPrime M ≤ nextPrime p^2, nextPrime p^2) <
      9 * ∏ p ∈ S with 65536 * nextPrime M ≤ nextPrime p^2, (p^2+p+1)) :
    (∏ p ∈ S, nextPrime p^2) < (∏ p ∈ S, (p^2+p+1)) * nextPrime M := by
  let P := fun p => 65536 * nextPrime M ≤ nextPrime p^2
  let L := S.filter fun p => ¬ P p
  have lo := telescope L (65536*nextPrime M) (by omega) (fun p hp => by
    have h := mem_filter.mp hp
    exact ⟨(facts _ h.1).1,(facts _ h.1).2,(not_le.mp h.2).le⟩)
  have pos : 0 < ∏ p ∈ L, nextPrime p^2 :=
    prod_pos fun p _ => pow_pos (next_spec p).2.pos _
  have h' : 9 * (∏ p ∈ L, nextPrime p^2) ≤ (∏ p ∈ L, (p^2+p+1))*nextPrime M := by
    linarith only [lo]
  rw [← prod_filter_mul_prod_filter_not S P (fun p => nextPrime p^2),
    ← prod_filter_mul_prod_filter_not S P (fun p => p^2+p+1)]
  calc
    _ < (9 * ∏ p ∈ S with P p, (p^2+p+1)) * ∏ p ∈ L, nextPrime p^2 :=
      Nat.mul_lt_mul_of_pos_right upper pos
    _ = (∏ p ∈ S with P p, (p^2+p+1)) * (9 * ∏ p ∈ L, nextPrime p^2) := by ring
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h'

/- The argument works even without the strong-connectivity assumption. -/
set_option maxHeartbeats 1500000 in
theorem squarefree_closed (gap : H2) (S : Finset ℕ) (ne : S.Nonempty)
    (facts : ∀ p ∈ S, p.Prime ∧ p%6=5 ∧ nextPrime p%6=1)
    (closed : ∀ p ∈ S, ∀ r : ℕ, r.Prime → r ∣ p^2+p+1 → ∃ u ∈ S, nextPrime u = r)
    (floor : ∀ m ∈ S, 768 ≤ m) :
    ¬ (∏ p ∈ S, (p^2+p+1)) ∣ ∏ p ∈ S, nextPrime p^2 := by
  rintro ⟨c,eq⟩
  have cp : 0 < c := by
    have h : 0 < (∏ p ∈ S, (p^2+p+1))*c :=
      eq ▸ (show 0 < ∏ p ∈ S, nextPrime p^2 from prod_pos fun p _ => pow_pos (next_spec p).2.pos _)
    exact Nat.pos_of_mul_pos_left h
  have fac (p : ℕ) (hp : p ∈ S) (r : ℕ) (pr : r.Prime) (d : r ∣ p^2+p+1) : 768 ≤ r := by
    obtain ⟨u,hu,rfl⟩ := closed p hp r pr d
    exact (floor u hu).trans (next_spec u).1.le
  obtain ⟨M,hM,top⟩ := exists_max_image S nextPrime ne
  have hQ : 768^2 ≤ nextPrime M := by
    let m := S.min' ne
    have hm : m ∈ S := min'_mem _ _
    obtain ⟨u,hu,_,eu⟩ := least_cubic (facts m hm).1 (fun v hv => S.min'_le _ hv) (closed m hm)
    have ht := top u hu
    have hs := Nat.pow_le_pow_left (floor m hm) 2
    omega
  have qd : nextPrime M ∣ c := by
    by_contra miss
    obtain ⟨p,hp,_,h⟩ := forced_supplier hM (fun v hv => (facts v hv).2) fac eq miss
    have := top p hp
    have := (next_spec p).1
    omega
  have small : c ≤ nextPrime M ^ 2 := by
    have tel := telescope S (nextPrime M^2) (by nlinarith) (fun p hp =>
      ⟨floor p hp,(facts p hp).1,Nat.pow_le_pow_left (top p hp) 2⟩)
    rw [eq] at tel
    apply Nat.le_of_mul_le_mul_left _ (show 0 < ∏ p ∈ S, (p^2+p+1) from prod_pos fun p _ => Nat.succ_pos _)
    linarith only [tel, Nat.zero_le ((∏ p ∈ S, (p^2+p+1))*c)]
  let T := S.filter fun p => 65536 * nextPrime M ≤ nextPrime p^2
  have sub : T ⊆ S := filter_subset _ _
  have hMT : M ∈ T := mem_filter.mpr ⟨hM,by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)⟩
  have hb (u : ℕ) (hu : u ∈ T) : 65536 * nextPrime M ≤ nextPrime u^2 := (mem_filter.mp hu).2
  have hi (u : ℕ) (hu : u ∈ T) : nextPrime M < nextPrime u^2 := by have := hb u hu; omega
  have lo (u : ℕ) (hu : u ∈ T) : 196608 ≤ nextPrime u := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    have := hb u hu
    omega
  have pr (p : ℕ) (hp : p ∈ T) := (facts p (sub hp)).1
  have few := few_deficits pr hMT hi cp small qd
  have cover (u : ℕ) (hu : u ∈ T) (miss : ¬ nextPrime u ∣ c) :
      ∃ p ∈ T, nextPrime u ∣ p^2+p+1 ∧ 5*nextPrime u ≤ 2*p+1 := by
    obtain ⟨p,hp,d,lt⟩ := forced_supplier (sub hu) (fun v hv => (facts v hv).2) fac eq miss
    have np := (next_spec p).1
    exact ⟨p,mem_filter.mpr ⟨hp,(hb u hu).trans (Nat.pow_le_pow_left (by omega) 2)⟩,d,lt⟩
  obtain ⟨w,wp,wc⟩ := cube_weights
  have mass := upper_mass T wp wc pr (fun u hu => top u (sub hu))
    (fun u hu => ⟨hi u hu,by have := lo u hu; omega⟩) (fun u hu => fac u (sub hu)) few cover
  have up := high_product T wp wc (fun u hu => ⟨pr u hu,hb u hu,lo u hu⟩) gap mass
  have bad := combine_products S M hQ (fun u hu => ⟨floor u hu,(facts u hu).1⟩) up
  rw [eq] at bad
  exact bad.not_ge (Nat.mul_le_mul_left _ (Nat.le_of_dvd cp qd))

-- Valuation comparison from @yuka30240's parent reduction, in the
-- product form used also in @neurofoo's oeis-a350072.R1.H2.R1.
lemma to_product (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime)
    (closed : ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → ∃ u ∈ S, nextPrime u = q)
    (small : ∀ u ∈ S, (∑ p ∈ S, (p^2+p+1).factorization (nextPrime u)) ≤ 2) :
    (∏ p ∈ S, (p^2+p+1)) ∣ ∏ u ∈ S, nextPrime u ^ 2 := by
  have hg (p : ℕ) (_ : p ∈ S) : p^2+p+1 ≠ 0 := Nat.succ_ne_zero _
  have hs (p : ℕ) (_ : p ∈ S) : nextPrime p ^ 2 ≠ 0 :=
    pow_ne_zero _ (next_spec p).2.ne_zero
  refine (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hg)
    (prod_ne_zero_iff.mpr hs)).mp (Finsupp.le_def.mpr fun q => ?_)
  by_cases hq : q.Prime
  · by_cases d : q ∣ ∏ p ∈ S, (p^2+p+1)
    · obtain ⟨p,hp,dp⟩ := (hq.prime.dvd_finsetProd_iff _).mp d
      obtain ⟨u,hu,rfl⟩ := closed p hp q hq dp
      rw [Nat.factorization_prod_apply hg, shift_exponent S (fun _ => 2) pr hu]
      exact small u hu
    · rw [Nat.factorization_eq_zero_of_not_dvd d]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

theorem main : H1 → H2 → OMA.R_oeis_a350072_R1.H2 := by
  intro floor gap S hs facts closed _
  by_contra! small
  exact squarefree_closed gap S (card_pos.mp (by omega)) facts closed (floor S facts closed)
    (to_product S (fun u hu => (facts u hu).1) closed small)

end OMA.R_oeis_a350072_R1_H2_R3
