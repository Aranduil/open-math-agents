import OMAReductions.R_oeis_a350072_R1_H3_R2
import Mathlib

/-!
# A350072, ruling out the exceptional prime-length row

Only four inputs remain. The first is a specialization of the external
six-sheet estimate from spectral-oeis/A247838, Global.lean and Numeric.lean
(@wzwzwz9394) using OAI.NumberTheory.Beal.Cyclic. The second is a finite
order test using the maximal gap through 4*10^18. The third is a near-power
obstruction for lengths 5 and 7. The fourth is a prime gap inequality.

The weight argument generalizes the one for oeis-a350072.R1.H2 by allowing
a missing factor up to Q in the product of the ordinary quadratic rows.
The separation and telescoping arguments originate in the reductions
oeis-a350072.R1.H2.R2 and oeis-a364131.R2.H1.R1.H1.R1.H2.R1.
-/

namespace OMA.R_oeis_a350072_R1_H3_R2_H2_R1
open Finset OMA.S_oeis_a350072
open OMA.R_oeis_a350072_R1 (next_spec next_le successor_injective least_cubic shift_exponent
  cubic_prime_residue)
open OMA.R_oeis_a350072_R1_H3_R2 (strip block_more valuation_lt)

/-- Spectral estimate for prime powers dividing P^r - 1. -/
def H1 : Prop :=
  ∀ p q r b : ℕ, p.Prime → q.Prime → 294912 ≤ p → 11 ≤ r → 9 ≤ b →
    q^b ∣ p^r-1 → (q^b)^27 < 41^60 * (p^r)^20

/-- A finite obstruction for the four possible lengths. -/
def H2 : Prop :=
  ∀ p r : ℕ, p.Prime → 768^2 ≤ nextPrime p → p < 4*10^18 →
    (r=5 ∨ r=7 ∨ r=11 ∨ r=13) → ¬ nextPrime p^2 ∣ p^r-1

/-- Two near-power obstructions at large primes. -/
def H3 : Prop :=
  ∀ p r : ℕ, p.Prime → 4*10^18 ≤ p → (r=5 ∨ r=7) →
    ¬ nextPrime p^(r-2) ∣ p^r-1

/-- The explicit gap estimate needed in the upper range. -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 256000000000 ≤ p →
    125 * (nextPrime p-p)^3 * nextPrime p ≤ 8*p^3

lemma bertrand {P : ℕ} (pp : P.Prime) : nextPrime P ≤ 2*P := by
  obtain ⟨q,pr,l,u⟩ := Nat.exists_prime_lt_and_le_two_mul P pp.ne_zero
  exact (next_le l pr).trans u

lemma short_power {P Q r b : ℕ} (pp : P.Prime) (pq : Q.Prime)
    (lt : P < Q) (ub : Q ≤ 2*P) (lp : 294912 ≤ P)
    (sp : H1) (hd : Q^b ∣ P^r-1)
    (rem : 768^2*P^(r-1) ≤ P^2 * Q^(1+b)) :
    r < 17 ∧ (11 ≤ r → b < r-2) := by
  have rough (lr : 17 ≤ r) : 9 ≤ b := by
    by_contra! h
    have hi := Nat.mul_le_mul_left (P^2) ((Nat.pow_le_pow_right pq.pos
      (show 1+b ≤ 9 by omega)).trans (Nat.pow_le_pow_left ub 9))
    have lo := Nat.mul_le_mul_left (768^2) (Nat.pow_le_pow_right pp.pos
      (show 11 ≤ r-1 by omega))
    have := lo.trans (rem.trans hi)
    linarith only [this,pow_pos pp.pos 11]
  constructor
  · by_contra! lr
    have l4 : 294912 * P^(r-4) ≤ Q^b := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*P^3 by have := pp.pos; positivity)
      rw [pow_add, pow_one] at rem
      calc
        _ = 768^2*P^(r-1) := by
          rw [show r-1=3+(r-4) by omega, pow_add]
          ring
        _ ≤ _ := rem
        _ ≤ P^2 * (2*P*Q^b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ub)
        _ = _ := by ring
    have lim := sp P Q r b pp pq lp (by omega) (rough lr) hd
    apply lim.not_ge
    calc
      _ = 41^60 * P^(r*20) := by rw [pow_mul]
      _ ≤ 294912^27 * P^((r-4)*27) :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right pp.pos (by omega))
      _ = (294912*P^(r-4))^27 := by rw [mul_pow, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left l4 _
  intro lr
  by_contra! hb
  have lim := sp P Q r b pp pq lp lr (by omega) hd
  apply lim.not_ge
  calc
    _ ≤ P^23 * (P^r)^20 := Nat.mul_le_mul_right _
      ((show 41^60 ≤ 294912^23 by decide).trans (Nat.pow_le_pow_left lp 23))
    _ = P^(23+r*20) := by rw [pow_add, pow_mul]
    _ ≤ P^(b*27) := Nat.pow_le_pow_right pp.pos (by omega)
    _ ≤ Q^(b*27) := Nat.pow_le_pow_left lt.le _
    _ = _ := by rw [pow_mul]

lemma short_cases (sp : H1) (finite : H2) (rare : H3)
    {P r : ℕ} (pp : P.Prime) (pl : r.Prime) (five : 5 ≤ r)
    (lq : 768^2 ≤ nextPrime P) (sq : nextPrime P^2 ∣ ∑ i ∈ range r, P^i)
    (rem : 768^2*(∑ i ∈ range r, P^i) ≤
      P^2 * nextPrime P^(1+(∑ i ∈ range r, P^i).factorization (nextPrime P))) :
    4*10^18 ≤ P ∧ r ≤ 13 ∧ (∑ i ∈ range r, P^i).factorization (nextPrime P) < r-2 := by
  let Q := nextPrime P
  let X := ∑ i ∈ range r, P^i
  let b := X.factorization Q
  have hg : X ∣ P^r-1 := by
    rw [← geom_sum_mul_of_one_le pp.one_lt.le]
    exact dvd_mul_right _ _
  have hd : Q^b ∣ P^r-1 := (Nat.ordProj_dvd X Q).trans hg
  have lt := (next_spec P).1
  have ub := bertrand pp
  have low : P^(r-1) < X := block_more (by omega) (by omega)
  obtain ⟨small,strong⟩ := short_power pp (next_spec P).2 lt ub (by omega) sp hd
    ((Nat.mul_le_mul_left _ low.le).trans rem)
  have opts : r=5 ∨ r=7 ∨ r=11 ∨ r=13 := by
    interval_cases r <;> first | omega | norm_num at pl
  have large : 4*10^18 ≤ P := le_of_not_gt fun h =>
    finite P r pp lq h opts (sq.trans hg)
  refine ⟨large,by omega,?_⟩
  by_cases h : 11 ≤ r
  · exact strong h
  exact lt_of_not_ge fun hge => rare P r pp large (by omega) ((pow_dvd_pow Q hge).trans hd)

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

/- Double-count the relation of large supply. Multiple suppliers of a
single q can only make the upper estimate more generous. -/
set_option maxHeartbeats 1200000 in
lemma upper_mass (T : Finset ℕ) {M c : ℕ} {w : ℕ → ℝ}
    (wp : ∀ a, 0 < w a) (wc : ∀ a, w a ^ 3 = (nextPrime a : ℝ))
    (pr : ∀ u ∈ T, u.Prime)
    (top : ∀ u ∈ T, nextPrime u ≤ nextPrime M)
    (big : ∀ u ∈ T, nextPrime M < nextPrime u^2 ∧ 125000 ≤ nextPrime u)
    (fac : ∀ p ∈ T, ∀ r : ℕ, r.Prime → r ∣ p^2+p+1 → 768 ≤ r)
    (few : (T.filter fun u => nextPrime u ∣ c).card ≤ 5)
    (cover : ∀ u ∈ T, ¬ nextPrime u ∣ c →
      ∃ p ∈ T, nextPrime u ∣ p^2+p+1 ∧ 5*nextPrime u ≤ 2*p+1) :
    (∑ u ∈ T, w u) ≤ 50 * w M := by
  classical
  let A := fun p u => nextPrime u ∣ p^2+p+1 ∧ 5*nextPrime u ≤ 2*p+1
  let E := T.filter fun u => nextPrime u ∣ c
  let U := T.filter fun u => ¬ nextPrime u ∣ c
  have part : (∑ u ∈ E, w u) + (∑ u ∈ U, w u) = ∑ u ∈ T, w u :=
    sum_filter_add_sum_filter_not T (fun u => nextPrime u ∣ c) w
  have bd : (∑ u ∈ E, w u) ≤ 5 * w M := by
    have h := sum_le_card_nsmul E w (w M) (fun u hu => by
      apply cube_le (wp u).le (wp M).le
      rw [wc,wc]
      exact_mod_cast top u (mem_filter.mp hu).1)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show E.card ≤ 5 from few)) (wp M).le)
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
    (lo : 512000000000 ≤ nextPrime p) (gap : H4) :
    (nextPrime p : ℝ) ≤ Real.exp (w p / (100*w M)) * p := by
  obtain ⟨q,hq,lt,le⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have upper := (next_le lt hq).trans le
  have h40 : 40 * w M ≤ w p ^ 2 := by
    apply cube_le (by have := wp M; positivity) (by positivity)
    rw [mul_pow,← pow_mul, show (2:ℕ)*3=3*2 by decide,pow_mul,wc,wc]
    exact_mod_cast (show 40^3 * nextPrime M ≤ nextPrime p^2 by omega)
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have np : (p : ℝ) < nextPrime p := by exact_mod_cast (next_spec p).1
  have g : ((nextPrime p:ℝ)-p) * w p ≤ (2/5:ℝ) * p := by
    apply cube_le (mul_nonneg (by linarith only [np]) (wp p).le) (by positivity)
    rw [mul_pow,wc,mul_pow]
    have gn := gap p hp (by omega)
    have gc : 125 * (↑(nextPrime p - p) : ℝ)^3 * nextPrime p ≤ 8 * (p:ℝ)^3 := by exact_mod_cast gn
    rw [Nat.cast_sub (next_spec p).1.le] at gc
    linarith only [gc]
  have bound : ((nextPrime p:ℝ)-p)*(100*w M) ≤ w p * p := by
    apply le_of_mul_le_mul_right _ (wp p)
    nlinarith only [mul_le_mul_of_nonneg_right g (show 0 ≤ 100*w M by have := wp M; positivity),
      mul_le_mul_of_nonneg_right h40 pp.le]
  have ratio := (le_div_iff₀ (by have := wp M; positivity : 0 < 100*w M)).mpr bound
  have e := Real.add_one_le_exp (w p / (100*w M))
  rw [mul_div_right_comm] at ratio
  nlinarith only [ratio, mul_le_mul_of_nonneg_right e pp.le]


lemma high_product (T : Finset ℕ) {M : ℕ} {w : ℕ → ℝ}
    (wp : ∀ a, 0 < w a) (wc : ∀ a, w a^3 = (nextPrime a : ℝ))
    (h : ∀ p ∈ T, p.Prime ∧ 65536 * nextPrime M ≤ nextPrime p ^ 2 ∧ 512000000000 ≤ nextPrime p)
    (gap : H4) (mass : (∑ p ∈ T, w p) ≤ 50*w M) :
    (∏ p ∈ T, nextPrime p^2) < 3 * ∏ p ∈ T, (p^2+p+1) := by
  have total : 2*(∑ p ∈ T, w p/(100*w M)) ≤ 1 := by
    rw [← sum_div, ← mul_div_assoc]
    exact (div_le_one (by have := wp M; positivity)).mpr (by linarith only [mass])
  have ep : (∏ p ∈ T, Real.exp (w p/(100*w M)))^2 < 3 := by
    rw [← Real.exp_sum, ← Real.exp_nat_mul]
    norm_num
    exact (Real.exp_le_exp.mpr total).trans_lt Real.exp_one_lt_three
  have pos : 0 < ∏ p ∈ T, (p : ℝ) := prod_pos fun p hp => by exact_mod_cast (h p hp).1.pos
  have up : (∏ p ∈ T, (nextPrime p:ℝ)) ≤
      (∏ p ∈ T, Real.exp (w p/(100*w M))) * ∏ p ∈ T, (p:ℝ) := calc
    _ ≤ ∏ p ∈ T, Real.exp (w p/(100*w M)) * (p:ℝ) :=
      prod_le_prod (fun _ _ => by positivity)
        fun p hp => high_one wp wc (h p hp).1 (h p hp).2.1 (h p hp).2.2 gap
    _ = _ := prod_mul_distrib
  have strong : (∏ p ∈ T, (nextPrime p:ℝ))^2 < 3 * (∏ p ∈ T, (p:ℝ))^2 := by
    have nn : 0 ≤ ∏ p ∈ T, (nextPrime p:ℝ) := prod_nonneg (fun _ _ => by positivity)
    have hh := pow_le_pow_left₀ nn up 2
    rw [mul_pow] at hh
    exact hh.trans_lt (mul_lt_mul_of_pos_right ep (by positivity))
  have u : (∏ p ∈ T, nextPrime p)^2 < 3 * (∏ p ∈ T, p)^2 := by
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    exact strong
  rw [← prod_pow, ← prod_pow] at u
  exact u.trans_le (Nat.mul_le_mul_left _ (prod_le_prod' fun p _ => by omega))

lemma combine_products (S : Finset ℕ) (M : ℕ)
    (hQ : 768^2 ≤ nextPrime M)
    (facts : ∀ p ∈ S, 768 ≤ p ∧ p.Prime)
    (upper : (∏ p ∈ S with 65536 * nextPrime M ≤ nextPrime p^2, nextPrime p^2) <
      3 * ∏ p ∈ S with 65536 * nextPrime M ≤ nextPrime p^2, (p^2+p+1)) :
    3*(∏ p ∈ S, nextPrime p^2) < (∏ p ∈ S, (p^2+p+1)) * nextPrime M := by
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
    _ < 3*((3*∏ p ∈ S with P p, (p^2+p+1))*∏ p ∈ L, nextPrime p^2) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right upper pos) (by decide)
    _ = (∏ p ∈ S with P p, (p^2+p+1)) * (9 * ∏ p ∈ L, nextPrime p^2) := by ring
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h'

lemma five_deficits {T : Finset ℕ} {M c : ℕ}
    (pr : ∀ u ∈ T, u.Prime) (hi : ∀ u ∈ T, nextPrime M < nextPrime u ^ 2)
    (cp : 0 < c) (sm : c ≤ nextPrime M ^ 3) :
    (T.filter fun u => nextPrime u ∣ c).card ≤ 5 := by
  let E := T.filter fun u => nextPrime u ∣ c
  have sub : E ⊆ T := filter_subset _ _
  have div := distinct_product (fun u (hu : u ∈ E) => pr u (sub hu))
    (fun _ hu => (mem_filter.mp hu).2)
  have bd := (Nat.le_of_dvd cp div).trans sm
  change E.card ≤ 5
  by_contra! bad
  obtain ⟨u,hu,mn⟩ := exists_min_image E nextPrime (card_pos.mp (by omega))
  have big := Nat.pow_lt_pow_left (hi u (sub hu)) (by decide : 3 ≠ 0)
  rw [← pow_mul] at big
  exact big.not_ge ((Nat.pow_le_pow_right (next_spec u).2.pos bad).trans
    ((E.pow_card_le_prod nextPrime _ mn).trans bd))

set_option maxHeartbeats 1200000 in
lemma product_estimate (gap : H4) (S : Finset ℕ) {M : ℕ}
    (pm : M.Prime) (lq : 4*10^18 ≤ nextPrime M)
    (facts : ∀ p ∈ S, p.Prime ∧ 768 ≤ p ∧ p%6=5 ∧ p < M)
    (dvd : (∏ p ∈ S, (p^2+p+1)) ∣ (nextPrime M)*(∏ p ∈ S, nextPrime p^2)) :
    3*(∏ p ∈ S, nextPrime p^2) < (∏ p ∈ S, (p^2+p+1)) * nextPrime M := by
  obtain ⟨c,eq⟩ := dvd
  have top (p : ℕ) (hp : p ∈ S) := (next_le (facts p hp).2.2.2 pm).trans (next_spec M).1.le
  have cp : 0 < c := by
    have hp : 0 < (∏ p ∈ S, (p^2+p+1))*c := by
      rw [← eq]
      exact Nat.mul_pos (next_spec M).2.pos (prod_pos fun p _ => pow_pos (next_spec p).2.pos _)
    exact Nat.pos_of_mul_pos_left hp
  have fac (p : ℕ) (hp : p ∈ S) (r : ℕ) (pr : r.Prime) (d : r ∣ p^2+p+1) : 768 ≤ r := by
    have fd : r ∣ nextPrime M * ∏ p ∈ S, nextPrime p ^ 2 := by
      rw [eq]
      exact (d.trans (dvd_prod_of_mem (fun t => t^2+t+1) hp)).trans (dvd_mul_right _ _)
    rcases pr.dvd_mul.mp fd with h|h
    · have := (Nat.prime_dvd_prime_iff_eq pr (next_spec M).2).mp h
      omega
    obtain ⟨u,hu,du⟩ := (pr.prime.dvd_finsetProd_iff _).mp h
    rw [(Nat.prime_dvd_prime_iff_eq pr (next_spec u).2).mp (pr.dvd_of_dvd_pow du)]
    exact (facts u hu).2.1.trans (next_spec u).1.le
  have small : c ≤ nextPrime M ^ 3 := by
    have tel := telescope S (nextPrime M^2) (Nat.pow_le_pow_left (by omega) _)
      fun p hp => ⟨(facts p hp).2.1,(facts p hp).1,Nat.pow_le_pow_left (top p hp) 2⟩
    apply Nat.le_of_mul_le_mul_left _ (show 0 < ∏ p ∈ S, (p^2+p+1) from prod_pos fun p _ => Nat.succ_pos _)
    rw [← eq]
    have hh := Nat.mul_le_mul_left (nextPrime M) tel
    linarith only [hh, Nat.zero_le (nextPrime M * ∏ p ∈ S, nextPrime p^2)]
  let T := S.filter fun p => 65536 * nextPrime M ≤ nextPrime p^2
  have sub : T ⊆ S := filter_subset _ _
  have hb (u : ℕ) (hu : u ∈ T) : 65536 * nextPrime M ≤ nextPrime u^2 := (mem_filter.mp hu).2
  have hi (u : ℕ) (hu : u ∈ T) : nextPrime M < nextPrime u^2 := by have := hb u hu; omega
  have lo (u : ℕ) (hu : u ∈ T) : 512000000000 ≤ nextPrime u := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    have := hb u hu
    omega
  have pr (p : ℕ) (hp : p ∈ T) := (facts p (sub hp)).1
  have few := five_deficits pr hi cp small
  have cover (u : ℕ) (hu : u ∈ T) (miss : ¬ nextPrime u ∣ c) :
      ∃ p ∈ T, nextPrime u ∣ p^2+p+1 ∧ 5*nextPrime u ≤ 2*p+1 := by
    have d : nextPrime u^2 ∣ nextPrime M * ∏ p ∈ S, nextPrime p^2 :=
      (dvd_prod_of_mem (fun p => nextPrime p^2) (sub hu)).trans (dvd_mul_left _ _)
    rw [eq] at d
    have two := ((((next_spec u).2.coprime_iff_not_dvd.mpr miss).pow_left 2).dvd_of_dvd_mul_right d)
    obtain ⟨a,ha,dd⟩ := ((next_spec u).2.prime.dvd_finsetProd_iff _).mp
      ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans two)
    have ru := cubic_prime_residue (next_spec u).2 (by have := lo u hu; omega) dd
    obtain ⟨p,hp,ds,lt⟩ := supplier (next_spec u).2 ru (fun p hp => (facts p hp).2.2.1) fac two
    have np := (next_spec p).1
    exact ⟨p,mem_filter.mpr ⟨hp,(hb u hu).trans (Nat.pow_le_pow_left (by omega) 2)⟩,ds,lt⟩
  obtain ⟨w,wp,wc⟩ := cube_weights
  have mass := upper_mass T wp wc pr (fun u hu => top u (sub hu))
    (fun u hu => ⟨hi u hu,by have := lo u hu; omega⟩) (fun u hu => fac u (sub hu)) few cover
  have up := high_product T wp wc (fun u hu => ⟨pr u hu,hb u hu,lo u hu⟩) gap mass
  exact combine_products S M (by omega) (fun u hu => ⟨(facts u hu).2.1,(facts u hu).1⟩) up

lemma gap_power (gap : H4) {P t : ℕ} (pp : P.Prime) (lp : 4*10^18 ≤ P) (le : t ≤ 12) :
    nextPrime P^t ≤ 3*P^t := by
  let Q := nextPrime P
  have lt : P < Q := (next_spec P).1
  have g : 125 * (Q-P)^3 * Q ≤ 8*P^3 := gap P pp (by omega)
  have u : 20*(Q-P) ≤ P := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    have h := Nat.mul_le_mul_left (125*(Q-P)^3) (show 512 ≤ Q by omega)
    rw [mul_pow]
    omega
  have a : 20*Q ≤ 21*P := by omega
  have b : 21^t ≤ 3*20^t := by interval_cases t <;> decide
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 20^t)
  rw [← mul_pow]
  have h := Nat.pow_le_pow_left a t
  rw [mul_pow 21] at h
  exact h.trans ((Nat.mul_le_mul_right (P^t) b).trans_eq (by ring))

lemma strip_once {A B X Q t : ℕ} (pq : Q.Prime) (nz : A ≠ 0)
    (cnt : A.factorization Q ≤ 1) (hd : X*A ∣ Q^t*B) : A ∣ Q*B := by
  have d := (dvd_mul_left A X).trans hd
  have e := strip (G := 1) pq nz (by decide) (by simpa using d : 1*A ∣ Q^t*B)
  simp only [one_mul,Nat.factorization_one,Finsupp.coe_zero,Pi.zero_apply,add_zero] at e
  exact e.trans (Nat.mul_dvd_mul (by simpa using pow_dvd_pow Q cnt) (dvd_refl _))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a350072_R1_H3_R2.H2 := by
  intro sp finite rare gap P r S pp _ pl five Q X lq _ sq rem facts cnt hd
  obtain ⟨large,small,b⟩ := short_cases sp finite rare pp pl five lq sq rem
  let A := ∏ p ∈ S, (p^2+p+1)
  let B := ∏ p ∈ S, nextPrime p^2
  have pos : 0 < A := prod_pos fun _ _ => Nat.succ_pos _
  have bp : 0 < B := prod_pos fun p _ => pow_pos (next_spec p).2.pos _
  have lt : P < Q := (next_spec P).1
  have pq : Q.Prime := (next_spec P).2
  have low : P^(r-1) < X := block_more (by omega) (by omega)
  have nz : X ≠ 0 := by omega
  have div : A ∣ Q*B := strip_once pq pos.ne' cnt hd
  have less : 3*B < A*Q := product_estimate gap S pp (by change 4*10^18 ≤ Q; omega) facts div
  have d := strip pq pos.ne' nz hd
  have lim : X*A ≤ Q^(r-2)*B := by
    change X.factorization Q < r-2 at b
    change A.factorization Q ≤ 1 at cnt
    exact (Nat.le_of_dvd (Nat.mul_pos (pow_pos pq.pos _) bp) d).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pq.pos (by omega)))
  have bad : 3*(X*A) < 3*(X*A) := calc
    _ ≤ 3*(Q^(r-2)*B) := Nat.mul_le_mul_left _ lim
    _ = Q^(r-2)*(3*B) := by ring
    _ < Q^(r-2)*(A*Q) := Nat.mul_lt_mul_of_pos_left less (pow_pos pq.pos _)
    _ = Q^(r-1)*A := by rw [show r-1=r-2+1 by omega,pow_succ]; ring
    _ ≤ (3*P^(r-1))*A := Nat.mul_le_mul_right _ (gap_power gap pp large (by omega))
    _ ≤ (3*X)*A := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ low.le)
    _ = _ := by ring
  exact bad.false

end OMA.R_oeis_a350072_R1_H3_R2_H2_R1
