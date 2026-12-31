import OMAReductions.R_oeis_a163511_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
A163511, reachability of powers, primes 300 < p ≤ 600.

Use homogeneous coordinates after translating x to x+1. The two walk
generators act modulo M = 2^p-1 by doubling or identity. The same point
3*2^j can be represented by [3*2^j:1] or [3:2^(p-j)]. Using the smaller
of the exponents j and p-j bounds the diagonal determinant by 3*2^⌊p/2⌋. A prime
of common content forces the determinant to vanish there. At six
exceptional exponents, a second finite place separates the remaining
possibilities by the power test in its residue field.

The preceding range is treated in @trnorga's
proofs/oeis-a163511.R1.H4.R1.H2.R1.H1.lean. Here we work with the two
charts and use a homogeneous test that needs no division or nonzero
hypothesis on the projected numerator. Auxiliary primes from the
Cunningham Project, Table 2−, are certified below.
-/

open Relation
namespace GapWalk


/-!
The modular exponentiation and Lucas–Pratt lemmas are adapted from the
Apache-2.0 Left to Solve proof of `oeis-a138004.R1.H2.R1.H1` in
`proofs/oeis-a138004.R1.H2.R1.H1.lean`.
The target primes are the six auxiliary entries from Cunningham Table 2−.
-/

def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | n + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModAux n a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 1 then (sq * (a % m)) % m else sq

def powMod (a e m : ℕ) : ℕ :=
  powModAux 200 a e m

lemma powModAux_eq : ∀ n a e m : ℕ, e < 2 ^ n → powModAux n a e m = a ^ e % m
  | 0, a, e, m, he => by
      have he0 : e = 0 := by simp at he; omega
      subst he0; simp [powModAux]
  | n + 1, a, e, m, he => by
      unfold powModAux
      split_ifs with h0 hodd
      · subst h0; simp
      · have hlt : e / 2 < 2 ^ n := by
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          simpa [pow_succ] using he
        rw [powModAux_eq n a (e / 2) m hlt]
        have heq : e = (e / 2) * 2 + 1 := by omega
        conv_rhs => rw [heq, pow_add, pow_mul, pow_one, sq]
        simp [Nat.mul_mod]
      · have hlt : e / 2 < 2 ^ n := by
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          simpa [pow_succ] using he
        rw [powModAux_eq n a (e / 2) m hlt]
        have heq : e = (e / 2) * 2 := by omega
        conv_rhs => rw [heq, pow_mul, sq]
        simp [Nat.mul_mod]

lemma powMod_eq {a e m : ℕ} (he : e < 2 ^ 200) : powMod a e m = a ^ e % m :=
  powModAux_eq 200 a e m he

lemma lucas_pratt {n a : ℕ} (hn : 2 ≤ n) (hn_lt : n < 2 ^ 200) (hpow : powMod a (n - 1) n = 1)
    (hfac : ∀ q : ℕ, Nat.Prime q → q ∣ n - 1 → powMod a ((n - 1) / q) n ≠ 1) :
    Nat.Prime n := by
  have : NeZero n := ⟨by omega⟩
  have hpow' : a ^ (n - 1) % n = 1 % n := by
    rw [← powMod_eq (by omega), hpow, Nat.mod_eq_of_lt (by omega)]
  have ha_pow : (a : ZMod n) ^ (n - 1) = 1 := by
    have hcast : ((a ^ (n - 1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow'
    simpa using hcast
  have hcop : Nat.Coprime a n := by
    have h1 : Nat.gcd a n ∣ a ^ (n - 1) :=
      dvd_trans (Nat.gcd_dvd_left a n) (dvd_pow_self a (by omega))
    have h2 : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
    have h3 : Nat.gcd a n ∣ a ^ (n - 1) % n := (Nat.dvd_mod_iff h2).mpr h1
    rw [hpow', Nat.mod_eq_of_lt (by omega)] at h3
    exact Nat.eq_one_of_dvd_one h3
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime a hcop
  have hu_pow : u ^ (n - 1) = 1 := by
    ext
    simp [u, ha_pow]
  have hord_dvd : orderOf u ∣ n - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq : orderOf u = n - 1 := by
    by_contra hne
    have hlt : orderOf u < n - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hord_dvd) hne
    rcases hord_dvd with ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      have hpos : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
      nlinarith
    obtain ⟨q, hq_prime, hq_dvd_k⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hq_dvd : q ∣ n - 1 := dvd_trans hq_dvd_k ⟨orderOf u, by linarith⟩
    rcases hq_dvd_k with ⟨t, rfl⟩
    have hdiv : (n - 1) / q = orderOf u * t := by
      rw [hk, show orderOf u * (q * t) = q * (orderOf u * t) by ring]
      exact Nat.mul_div_right _ hq_prime.pos
    have hu_div : u ^ ((n - 1) / q) = 1 := by
      rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
    have ha_div : (a : ZMod n) ^ ((n - 1) / q) = 1 := by
      have := congrArg Units.val hu_div
      simpa [u] using this
    have hmod : a ^ ((n - 1) / q) % n = 1 % n := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa using ha_div
    have hdiv_lt : (n - 1) / q < 2 ^ 200 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [Nat.mod_eq_of_lt (show 1 < n by omega), ← powMod_eq hdiv_lt] at hmod
    exact hfac q hq_prime hq_dvd hmod
  have htot_ge : n - 1 ≤ Nat.totient n := by
    rw [← hord_eq]
    have h1 : orderOf u ∣ Fintype.card (ZMod n)ˣ := orderOf_dvd_card
    rw [ZMod.card_units_eq_totient] at h1
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) h1
  have htot_le : Nat.totient n ≤ n - 1 := by
    have hlt : Nat.totient n < n := Nat.totient_lt n (by omega)
    omega
  exact (Nat.totient_eq_iff_prime (by omega)).mp (le_antisymm htot_le htot_ge)

private lemma prime_mem_factor_list {p : ℕ} (hp : Nat.Prime p) :
    ∀ factors : List ℕ, (∀ q ∈ factors, Nat.Prime q) → p ∣ factors.prod → p ∈ factors
  | [], _, h => (hp.not_dvd_one (by simpa using h)).elim
  | q :: factors, hpr, h => by
      rw [List.prod_cons] at h
      rcases hp.dvd_mul.mp h with hq | hfactors
      · have hq_prime := hpr q (by simp)
        exact List.mem_cons.mpr (.inl ((hq_prime.eq_one_or_self_of_dvd p hq).resolve_left hp.ne_one))
      · exact List.mem_cons.mpr (.inr (prime_mem_factor_list hp factors
          (fun r hr => hpr r (List.mem_cons.mpr (.inr hr))) hfactors))

private lemma lucas_pratt_factor_list {n a : ℕ} (factors : List ℕ)
    (hn : 2 ≤ n) (hn_lt : n < 2 ^ 200) (hpow : powMod a (n - 1) n = 1)
    (hprod : factors.prod = n - 1)
    (hcheck : factors.all (fun q => decide (powMod a ((n - 1) / q) n ≠ 1)) = true)
    (hpr : ∀ q ∈ factors, Nat.Prime q) : Nat.Prime n := by
  apply lucas_pratt hn hn_lt hpow
  intro q hq hqdvd
  rw [← hprod] at hqdvd
  exact of_decide_eq_true (List.all_eq_true.mp hcheck q
    (prime_mem_factor_list hq factors hpr hqdvd))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1447 : Nat.Prime 1447 := by
  apply lucas_pratt_factor_list (a := 3) [2, 3, 241]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_2741 : Nat.Prime 2741 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 5, 137]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_3253 : Nat.Prime 3253 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 3, 271]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma prime_3449 : Nat.Prime 3449 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 431]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma prime_855857 : Nat.Prime 855857 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 2, 149, 359]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_956383 : Nat.Prime 956383 := by
  apply lucas_pratt_factor_list (a := 3) [2, 3, 7, 7, 3253]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_3253

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma prime_3407681 : Nat.Prime 3407681 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 2, 2, 2, 5, 23, 463]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma prime_7707719 : Nat.Prime 7707719 := by
  apply lucas_pratt_factor_list (a := 13) [2, 47, 167, 491]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_21040427 : Nat.Prime 21040427 := by
  apply lucas_pratt_factor_list (a := 5) [2, 11, 956383]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_956383

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma prime_207818990653657 : Nat.Prime 207818990653657 := by
  apply lucas_pratt_factor_list (a := 5) [2, 2, 2, 3, 443, 929, 21040427]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_21040427

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma prime_903780021613921 : Nat.Prime 903780021613921 := by
  apply lucas_pratt_factor_list (a := 31) [2, 2, 2, 2, 2, 3, 5, 11, 103, 419, 1447, 2741]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_1447
  · exact prime_2741

/-- Translation by one turns the first move into doubling. The other
move fixes every residue modulo `2^p - 1`. -/
lemma project {p m : ℕ} (hp : 1 ≤ p)
    (hr : ReflTransGen (fun a b : ℕ => b = 2*a+1 ∨ b = 2^p*a) (2^(p-1)) (m^p)) :
    ∃ j < p, m^p ≡ 3 * 2^j - 1 [MOD 2^p - 1] := by
  have period : 2^p ≡ 1 [MOD 2^p - 1] :=
    ((Nat.modEq_iff_dvd' (show 0 < 2^p by positivity)).mpr dvd_rfl).symm
  have orbit (x : ℕ) (h : ReflTransGen (fun a b : ℕ => b = 2*a+1 ∨ b = 2^p*a)
      (2^(p-1)) x) : ∃ j < p, x+1 ≡ 3 * 2^j [MOD 2^p - 1] := by
    induction h with
    | refl =>
      refine ⟨p-1, by omega, ?_⟩
      have split : 2^(p-1) + 2^p = 3 * 2^(p-1) := by
        conv_lhs => rhs; rw [← Nat.sub_add_cancel hp, pow_succ]
        ring
      rw [← split]
      exact period.symm.add_left _
    | @tail a b _ step ih =>
      obtain ⟨j, hj, hu⟩ := ih
      rcases step with rfl | rfl
      · have next : 2*a+1+1 ≡ 3 * 2^(j+1) [MOD 2^p - 1] := by
          rw [show 2*a+1+1 = 2*(a+1) by ring,
            show 3 * 2^(j+1) = 2*(3 * 2^j) by ring]
          exact hu.mul_left 2
        by_cases ht : j+1 < p
        · exact ⟨j+1, ht, next⟩
        · rw [show j+1 = p by omega] at next
          exact ⟨0, hp, by simpa using next.trans (period.mul_left 3)⟩
      · refine ⟨j, hj, ?_⟩
        have hm : 2^p*a ≡ a [MOD 2^p - 1] := by simpa using period.mul_right a
        exact (hm.add_right 1).trans hu
  obtain ⟨j, hj, hu⟩ := orbit _ hr
  refine ⟨j, hj, Nat.ModEq.add_right_cancel' 1 ?_⟩
  rw [Nat.sub_add_cancel (show 0 < 3 * 2^j by positivity)]
  exact hu

/-- Use the small-height projective representative of 3 * 2^j
modulo 2^p - 1. In the second chart the denominator is a power of
two, hence a unit at every prime of the modulus. -/
def chart (p j : ℕ) : ℕ × ℕ :=
  if 2*j ≤ p then (3 * 2^j, 1) else (3, 2^(p-j))

lemma at_place {p j m : ℕ} (hj : j < p)
    (h : m^p ≡ 3*2^j-1 [MOD 2^p-1]) :
    (chart p j).1 ≡ (chart p j).2 * (m^p+1) [MOD 2^p-1] := by
  have e := h.add_right 1
  rw [Nat.sub_add_cancel (by positivity : 0 < 3*2^j)] at e
  unfold chart
  split
  · simpa using e.symm
  · change 3 ≡ 2^(p-j) * (m^p+1) [MOD 2^p-1]
    refine Nat.ModEq.trans ?_ ((e.mul_left _).symm)
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hj.le]
    have unit : 1 ≡ 2^p [MOD 2^p-1] :=
      (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr dvd_rfl
    simpa using unit.mul_left 3

/-- The integral contraction against the diagonal equation X - Y = 0. -/
def detSize (w : ℕ × ℕ) : ℕ := (w.1-w.2) + (w.2-w.1)

lemma short_height {p j : ℕ} (hj : j < p) :
    detSize (chart p j) ≤ 3 * 2^(p/2) := by
  have bd (u v t : ℕ) (h : u ≤ t) (k : v ≤ t) : detSize (u,v) ≤ t := by
    change u-v+(v-u) ≤ t
    omega
  have one : 1 ≤ 2^(p/2) := Nat.one_le_two_pow
  unfold chart
  split
  · have h : 2^j ≤ 2^(p/2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact bd _ _ _ (by omega) (by omega)
  · have h : 2^(p-j) ≤ 2^(p/2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact bd _ _ _ (by omega) (by omega)

def common (p : ℕ) := Nat.gcd (2^p-1) (3^p-1)

lemma finite_content {p m : ℕ} {w : ℕ × ℕ}
    (hg : 1 < Nat.gcd (m^p) (2^p-1))
    (h3 : Nat.gcd (m^p) (2^p-1) ∣ 3^p-1)
    (hw : w.1 ≡ w.2 * (m^p+1) [MOD 2^p-1]) :
    Nat.gcd (common p) (detSize w) ≠ 1 := by
  let g := Nat.gcd (m^p) (2^p-1)
  have d : g ∣ 2^p-1 := Nat.gcd_dvd_right _ _
  have a : m^p ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left _ _)
  have b : w.1 ≡ w.2 [MOD g] := by
    have z := (hw.of_dvd d).trans ((a.add_right 1).mul_left w.2)
    simpa using z
  have e : g ∣ detSize w := dvd_add b.symm.dvd' b.dvd'
  have f : g ∣ common p := Nat.dvd_gcd d h3
  have t : g ∣ Nat.gcd (common p) (detSize w) := Nat.dvd_gcd f e
  intro one
  rw [one] at t
  exact (not_le_of_gt hg) (Nat.le_of_dvd (by decide : 0 < 1) t)

def residue (s : ℕ) (w : ℕ × ℕ) := w.1 + (s-1) * w.2

/-- Test whether the homogeneous coordinates could come from a p-th power.
Multiplying by the numerator of the difference includes the zero case. -/
def obstruction (p s : ℕ) (w : ℕ × ℕ) : Prop :=
  let r := residue s w
  powMod r ((s-1)/p+1) s ≠ (r * powMod w.2 ((s-1)/p) s) % s

instance (p s : ℕ) (w : ℕ × ℕ) : Decidable (obstruction p s w) := by
  unfold obstruction
  infer_instance

lemma auxiliary {p m s : ℕ} {w : ℕ × ℕ} (hs : s.Prime) (hsm : s < 2^200)
    (hsd : s ∣ 2^p-1) (hp : p ∣ s-1)
    (hw : w.1 ≡ w.2 * (m^p+1) [MOD 2^p-1]) :
    ¬ obstruction p s w := by
  let _ : Fact s.Prime := ⟨hs⟩
  have he : (s-1)/p + 1 < 2^200 := by
    have := Nat.div_le_self (s-1) p
    have := hs.one_lt
    omega
  let e := (s-1)/p
  have hz := (ZMod.natCast_eq_natCast_iff _ _ s).mpr (hw.of_dvd hsd)
  push_cast at hz
  have hr : (residue s w : ZMod s) = (w.2 : ZMod s) * (m : ZMod s)^p := by
    rw [residue, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hs.one_lt.le, ZMod.natCast_self,
      Nat.cast_one,hz]
    ring
  intro hn
  apply hn
  rw [powMod_eq he, powMod_eq (by omega), Nat.mul_mod_mod]
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  push_cast
  rw [pow_succ',hr,mul_pow,← pow_mul,Nat.mul_div_cancel' hp]
  by_cases hm : (m : ZMod s) = 0
  · have hp0 : p ≠ 0 := fun h => by
      rw [h,zero_dvd_iff] at hp
      have := hs.one_lt
      omega
    rw [hm,zero_pow hp0,mul_zero,zero_mul,zero_mul]
  · rw [ZMod.pow_card_sub_one_eq_one hm, mul_one]

set_option maxRecDepth 100000 in
private lemma screen :
    ∀ p : Fin 601, 300 < p.val → p.val.Prime → common p.val = 1 ∨
      p.val ∈ [359,419,431,443,463,491] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private lemma local_test (p : ℕ) (hs : p ∈ [359,419,431,443,463,491]) :
    ∃ s : ℕ, s.Prime ∧ s < 2^200 ∧ s ∣ 2^p-1 ∧ p ∣ s-1 ∧
      ∀ j : Fin p, Nat.gcd (common p) (detSize (chart p j.val)) = 1 ∨
        obstruction p s (chart p j.val) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨855857, prime_855857, by decide, by decide +kernel, by decide, by decide +kernel⟩
  · exact ⟨903780021613921, prime_903780021613921, by decide, by decide +kernel, by decide, by decide +kernel⟩
  · exact ⟨3449, prime_3449, by decide, by decide +kernel, by decide, by decide +kernel⟩
  · exact ⟨207818990653657, prime_207818990653657, by decide, by decide +kernel, by decide, by decide +kernel⟩
  · exact ⟨3407681, prime_3407681, by decide, by decide +kernel, by decide, by decide +kernel⟩
  · exact ⟨7707719, prime_7707719, by decide, by decide +kernel, by decide, by decide +kernel⟩

end GapWalk

open GapWalk in
theorem OMA.solution : OMA.R_oeis_a163511_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro p m hl hu prime _ _ _ hg _ h3 _ hr
  obtain ⟨j,hj,h⟩ := project (by omega) hr
  have w := at_place hj h
  have nz := finite_content hg h3 w
  rcases screen ⟨p,by omega⟩ hl prime with H|H
  · change common p = 1 at H
    simp [H] at nz
  obtain ⟨s,hs,hu',hsd,hp,hc⟩ := local_test p H
  exact auxiliary hs hu' hsd hp w ((hc ⟨j,hj⟩).resolve_left nz)
