import OMAReductions.R_oeis_a113191_R1_H2_R1_H2_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A113191
-- The obstruction at 5 and 3001 for the earlier interval is due to @dotneet.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385704
-- Credit: @dotneet (multiplicity estimates)

/-!
# An index divisor for products of two Fibonacci numbers

If 5 F(u) F(v) is a p-th power for p ≥ 5 and u,v are positive,
each of eight primes must occur in the product uv at least three times.
Consequently max(u,v) is greater than 10^81.

The starting prime 3001 divides F(25). Its forced index divisors
15005, 75025 and 9006001 yield six more primes. One of those,
720241, leads through 3601205 to the eighth prime 158453021.

The proof uses strong divisibility and binary doubling modulo prime
powers. All the divisibility constraints below hold without any upper
bound on either index. The exponent need not be prime.
-/

namespace FibIndexDivisor
open Nat (fib)

/-- The first component represents F(n), the sum represents F(n+1). -/
private def pair : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (0,1)
  | s+1, n, m =>
    let (x,y) := pair s (n/2) m
    let z := (x*(x+2*y))%m
    let w := (x*x+y*y)%m
    if n%2=0 then (z,w) else ((z+w)%m,z)

private theorem pair_ok (s n m : ℕ) (hn : n<2^s) :
    ((pair s n m).1 : ZMod m) = fib n ∧
      ((pair s n m).1 : ZMod m) + (pair s n m).2 = fib (n+1) := by
  induction s generalizing n with
  | zero =>
    have : n=0 := by simpa using hn
    subst n
    simp [pair]
  | succ s ih =>
    rw [pow_succ] at hn
    have h := ih (n/2) (by omega)
    rw [pair]
    generalize hm : n/2 = k at h ⊢
    generalize hp : pair s k m = v at h ⊢
    obtain ⟨x,y⟩ := v
    dsimp only at h ⊢
    have hs : fib k ≤ 2 * fib (k+1) :=
      Nat.fib_le_fib_succ.trans (by omega)
    by_cases e : n%2=0
    · simp only [if_pos e, ZMod.natCast_mod]
      rw [show n=2*k by omega,Nat.fib_two_mul,Nat.fib_two_mul_add_one]
      push_cast [Nat.cast_sub hs]
      rw [← h.1, ← h.2]
      constructor <;> ring
    · simp only [if_neg e, ZMod.natCast_mod,Nat.cast_add]
      rw [show n=2*k+1 by omega,Nat.fib_add_two,Nat.fib_two_mul,
        Nat.fib_two_mul_add_one]
      push_cast [Nat.cast_sub hs]
      rw [← h.1, ← h.2]
      constructor <;> ring

private theorem eval_dvd {m n : ℕ} (hn : n<2^160) :
    m ∣ fib n ↔ m ∣ (pair 160 n m).1 := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, (pair_ok _ _ _ hn).1]

private theorem rank {m d : ℕ} (hd : 0<d) (test : m ∣ fib d)
    (minimal : ∀ p : ℕ, p.Prime → p ∣ d → ¬ m ∣ fib (d/p))
    {n : ℕ} (h : m ∣ fib n) : d ∣ n := by
  have g : m ∣ fib (d.gcd n) := by rw [Nat.fib_gcd]; exact Nat.dvd_gcd test h
  have gd := Nat.gcd_dvd_left d n
  have gp := Nat.pos_of_dvd_of_pos gd hd
  by_contra bad
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (show d / d.gcd n ≠ 1 by
    intro e
    have w := Nat.mul_div_cancel' gd
    rw [e,mul_one] at w
    exact bad (w ▸ Nat.gcd_dvd_right d n))
  have v := (Nat.dvd_div_iff_mul_dvd gd).mp hp'
  rw [mul_comm] at v
  have dp := dvd_trans (dvd_mul_right p _) v
  exact minimal p hp dp (g.trans (Nat.fib_dvd _ _ ((Nat.dvd_div_iff_mul_dvd dp).mpr v)))

private lemma power_multiplicity {q a p x : ℕ} (hq : q.Prime) (hx : x ≠ 0)
    (h : q ∣ x) (e : x = a ^ p) : p ≤ x.factorization q := by
  have hqa := hq.dvd_of_dvd_pow (e ▸ h : q ∣ a ^ p)
  apply (hq.pow_dvd_iff_le_factorization hx).mp
  rw [e]
  exact pow_dvd_pow_of_dvd hqa p

private theorem together {u v a p q : ℕ} (hu : 0<u) (hv : 0<v)
    (hp : 5≤p) (eq : 5*fib u*fib v=a^p) (pr : q.Prime)
    (hd : q ∣ 5*fib u*fib v) :
    5 ≤ Nat.factorization 5 q + (fib u).factorization q + (fib v).factorization q := by
  have un := (Nat.fib_pos.mpr hu).ne'
  have vn := (Nat.fib_pos.mpr hv).ne'
  have m := power_multiplicity pr (mul_ne_zero (mul_ne_zero (by decide) un) vn) hd eq
  rw [Nat.factorization_mul (mul_ne_zero (by decide) un) vn, Nat.factorization_mul
      (by decide) un, Finsupp.add_apply, Finsupp.add_apply] at m
  exact hp.trans m

private theorem initial {u v a p : ℕ} (hu : 0<u) (hv : 0<v)
    (hp : 5≤p) (eq : 5*fib u*fib v=a^p) : 25 ∣ u ∨ 25 ∣ v := by
  have lift : ∀ n : ℕ, 0<n → 2 ≤ (fib n).factorization 5 → 25 ∣ n := by
    intro n hn h
    refine rank (m:=25) (by decide) (by decide +kernel) ?_
      (((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization
        (Nat.fib_pos.mpr hn).ne').mpr h)
    intro q hq hqd
    have e := hq.dvd_of_dvd_pow (show q∣5^2 from hqd)
    have e' := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp e
    subst q
    decide +kernel
  have h := together hu hv hp eq (by decide : Nat.Prime 5)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [Nat.Prime.factorization_self (by decide : Nat.Prime 5)] at h
  by_cases z : 2 ≤ (fib u).factorization 5
  · exact Or.inl (lift u hu z)
  · exact Or.inr (lift v hv (by omega))

private theorem propagate {u v a p : ℕ} (hu : 0<u) (hv : 0<v)
    (hp : 5≤p) (eq : 5*fib u*fib v=a^p) (d q : ℕ)
    (pr : q.Prime) (ne : q≠5) (hit : q ∣ fib d)
    (lift : ∀ e ∈ ({2,3,4} : Finset ℕ), ∀ n : ℕ, q^e ∣ fib n → d*q^(e-1) ∣ n)
    (h : d ∣ u ∨ d ∣ v) :
    (d*q^2 ∣ u ∨ d*q^2 ∣ v) ∧ q^3 ∣ u*v := by
  have div : q ∣ 5*fib u*fib v := by
    rcases h with h|h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (hit.trans (Nat.fib_dvd _ _ h)) 5) _
    · exact dvd_mul_of_dvd_right (hit.trans (Nat.fib_dvd _ _ h)) _
  have vv := together hu hv hp eq pr div
  have h5 : Nat.factorization 5 q = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun e => ne ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp e)
  have ru : ∀ e ∈ ({2,3,4} : Finset ℕ), e≤(fib u).factorization q → d*q^(e-1) ∣ u :=
    fun e he hu' => lift e he u ((pr.pow_dvd_iff_le_factorization (Nat.fib_pos.mpr hu).ne').mpr hu')
  have rv : ∀ e ∈ ({2,3,4} : Finset ℕ), e≤(fib v).factorization q → d*q^(e-1) ∣ v :=
    fun e he hv' => lift e he v ((pr.pow_dvd_iff_le_factorization (Nat.fib_pos.mpr hv).ne').mpr hv')
  constructor
  · by_cases e : 3≤(fib u).factorization q
    · exact Or.inl (ru 3 (by decide) e)
    · exact Or.inr (rv 3 (by decide) (by omega))
  by_cases e : 4≤(fib u).factorization q
  · exact dvd_mul_of_dvd_left ((dvd_mul_left _ _).trans (ru 4 (by decide) e)) _
  by_cases f : 4≤(fib v).factorization q
  · exact dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans (rv 4 (by decide) f)) _
  have hq2 : q ∣ d*q^(2-1) := by simp
  by_cases g : 3≤(fib u).factorization q
  · rw [pow_succ]
    exact Nat.mul_dvd_mul ((dvd_mul_left _ _).trans (ru 3 (by decide) g))
      (hq2.trans (rv 2 (by decide) (by omega)))
  · rw [pow_succ,mul_comm (q^2)]
    exact Nat.mul_dvd_mul (hq2.trans (ru 2 (by decide) (by omega)))
      ((dvd_mul_left _ _).trans (rv 3 (by decide) (by omega)))

/-- A certificate only has to check the immediate proper divisors of each rank. -/
private theorem certify (d q : ℕ) (l : Finset ℕ) (p : q.Prime)
    (pd : ∀ r, Nat.Prime r → r ∣ d → r ∈ l)
    (tests : ∀ e ∈ ({2,3,4} : Finset ℕ),
      let z := d*q^(e-1)
      0<z ∧ z<2^160 ∧ q^e ∣ (pair 160 z (q^e)).1 ∧
      ∀ r ∈ insert q l, ¬q^e ∣ (pair 160 (z/r) (q^e)).1) :
    ∀ e ∈ ({2,3,4} : Finset ℕ), ∀ n : ℕ, q^e ∣ fib n → d*q^(e-1) ∣ n := by
  intro e he n h
  obtain ⟨hz,bound,whole,checks⟩ := tests e he
  refine rank hz ((eval_dvd bound).mpr whole) ?_ h
  intro r hr hd
  have mem : r ∈ insert q l := by
    rcases hr.dvd_mul.mp hd with ha|hb
    · exact Finset.mem_insert_of_mem (pd r hr ha)
    · exact Finset.mem_insert.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hr p).mp
        (hr.dvd_of_dvd_pow hb)))
  intro bad
  exact checks r mem ((eval_dvd (lt_of_le_of_lt (Nat.div_le_self _ _) bound)).mp bad)

private theorem part {d u v k : ℕ} (h : d ∣ u ∨ d ∣ v) (e : k ∣ d) :
    k ∣ u ∨ k ∣ v := h.imp (e.trans) (e.trans)

set_option maxRecDepth 18000 in
private theorem prime3001 : Nat.Prime 3001 := by norm_num

set_option maxRecDepth 18000 in
private theorem prime120041 : Nat.Prime 120041 := by norm_num

set_option maxRecDepth 18000 in
private theorem prime720241 : Nat.Prime 720241 := by norm_num

set_option maxRecDepth 18000 in
private theorem prime2160721 : Nat.Prime 2160721 := by norm_num

set_option maxRecDepth 18000 in
private theorem prime16505501 : Nat.Prime 16505501 := by norm_num

set_option maxRecDepth 18000 in
private theorem prime202567501 : Nat.Prime 202567501 := by norm_num

set_option maxRecDepth 18000 in
private theorem prime3908604433 : Nat.Prime 3908604433 := by norm_num

set_option maxRecDepth 18000 in
private theorem prime158453021 : Nat.Prime 158453021 := by norm_num

private theorem factors25 (r : ℕ) (hr : r.Prime) (h : r ∣ 25) :
    r ∈ ({5} : Finset ℕ) := by
  change r ∣ 5^2 at h
  exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp
    (hr.dvd_of_dvd_pow h))

private theorem factors15005 (r : ℕ) (hr : r.Prime) (h : r ∣ 15005) :
    r ∈ ({5, 3001} : Finset ℕ) := by
  change r ∣ 5*3001 at h
  rw [Finset.mem_insert,Finset.mem_singleton]
  rcases hr.dvd_mul.mp h with h|h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp h)
  · exact .inr ((Nat.prime_dvd_prime_iff_eq hr prime3001).mp h)

private theorem factors75025 (r : ℕ) (hr : r.Prime) (h : r ∣ 75025) :
    r ∈ ({5, 3001} : Finset ℕ) := by
  change r ∣ 5^2*3001 at h
  rw [Finset.mem_insert,Finset.mem_singleton]
  rcases hr.dvd_mul.mp h with h|h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h))
  · exact .inr ((Nat.prime_dvd_prime_iff_eq hr prime3001).mp h)

private theorem factors9006001 (r : ℕ) (hr : r.Prime) (h : r ∣ 9006001) :
    r ∈ ({3001} : Finset ℕ) := by
  change r ∣ 3001^2 at h
  exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr prime3001).mp
    (hr.dvd_of_dvd_pow h))

private theorem factors3601205 (r : ℕ) (hr : r.Prime) (h : r ∣ 3601205) :
    r ∈ ({5, 720241} : Finset ℕ) := by
  change r ∣ 5*720241 at h
  rw [Finset.mem_insert,Finset.mem_singleton]
  rcases hr.dvd_mul.mp h with h|h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp h)
  · exact .inr ((Nat.prime_dvd_prime_iff_eq hr prime720241).mp h)

private theorem rank3001 :
    ∀ e ∈ ({2,3,4} : Finset ℕ), ∀ n : ℕ, 3001^e ∣ fib n → 25*3001^(e-1) ∣ n := by
  exact certify 25 3001 _ prime3001 factors25 (by decide +kernel)

private theorem rank120041 :
    ∀ e ∈ ({2,3,4} : Finset ℕ), ∀ n : ℕ, 120041^e ∣ fib n → 15005*120041^(e-1) ∣ n := by
  exact certify 15005 120041 _ prime120041 factors15005 (by decide +kernel)

private theorem rank720241 :
    ∀ e ∈ ({2,3,4} : Finset ℕ), ∀ n : ℕ, 720241^e ∣ fib n → 15005*720241^(e-1) ∣ n := by
  exact certify 15005 720241 _ prime720241 factors15005 (by decide +kernel)

private theorem rank2160721 :
    ∀ e ∈ ({2,3,4} : Finset ℕ), ∀ n : ℕ, 2160721^e ∣ fib n → 15005*2160721^(e-1) ∣ n := by
  exact certify 15005 2160721 _ prime2160721 factors15005 (by decide +kernel)

private theorem rank16505501 :
    ∀ e ∈ ({2,3,4} : Finset ℕ), ∀ n : ℕ, 16505501^e ∣ fib n → 75025*16505501^(e-1) ∣ n := by
  exact certify 75025 16505501 _ prime16505501 factors75025 (by decide +kernel)

private theorem rank202567501 :
    ∀ e ∈ ({2,3,4} : Finset ℕ), ∀ n : ℕ, 202567501^e ∣ fib n → 75025*202567501^(e-1) ∣ n := by
  exact certify 75025 202567501 _ prime202567501 factors75025 (by decide +kernel)

private theorem rank3908604433 :
    ∀ e ∈ ({2,3,4} : Finset ℕ), ∀ n : ℕ, 3908604433^e ∣ fib n → 9006001*3908604433^(e-1) ∣ n := by
  exact certify 9006001 3908604433 _ prime3908604433 factors9006001 (by decide +kernel)

private theorem rank158453021 :
    ∀ e ∈ ({2,3,4} : Finset ℕ), ∀ n : ℕ, 158453021^e ∣ fib n → 3601205*158453021^(e-1) ∣ n := by
  exact certify 3601205 158453021 _ prime158453021 factors3601205 (by decide +kernel)

/-- In particular the index product has a fixed 163-digit divisor. -/
theorem forced_product {u v a p : ℕ} (hu : 0<u) (hv : 0<v)
    (hp : 5≤p) (eq : 5*fib u*fib v=a^p) :
    1564510837373486526990972325273522907341738086618615684758839451799674360921548815475375871742137619830116098216684081567566622554044985341078158737009827757382557 ∣ u*v := by
  have start := initial hu hv hp eq
  have c0 := propagate hu hv hp eq 25 3001 prime3001 (by decide)
    ((eval_dvd (by decide)).mpr (by decide +kernel)) rank3001
    start
  have c1 := propagate hu hv hp eq 15005 120041 prime120041 (by decide)
    ((eval_dvd (by decide)).mpr (by decide +kernel)) rank120041
    (part c0.1 (by decide))
  have c2 := propagate hu hv hp eq 15005 720241 prime720241 (by decide)
    ((eval_dvd (by decide)).mpr (by decide +kernel)) rank720241
    (part c0.1 (by decide))
  have c3 := propagate hu hv hp eq 15005 2160721 prime2160721 (by decide)
    ((eval_dvd (by decide)).mpr (by decide +kernel)) rank2160721
    (part c0.1 (by decide))
  have c4 := propagate hu hv hp eq 75025 16505501 prime16505501 (by decide)
    ((eval_dvd (by decide)).mpr (by decide +kernel)) rank16505501
    (part c0.1 (by decide))
  have c5 := propagate hu hv hp eq 75025 202567501 prime202567501 (by decide)
    ((eval_dvd (by decide)).mpr (by decide +kernel)) rank202567501
    (part c0.1 (by decide))
  have c6 := propagate hu hv hp eq 9006001 3908604433 prime3908604433 (by decide)
    ((eval_dvd (by decide)).mpr (by decide +kernel)) rank3908604433
    (part c0.1 (by decide))
  have c7 := propagate hu hv hp eq 3601205 158453021 prime158453021 (by decide)
    ((eval_dvd (by decide)).mpr (by decide +kernel)) rank158453021
    (part c2.1 (by decide))
  have m1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (show Nat.Coprime 27027009001 (120041^3) by decide +kernel) c0.2 c1.2
  have m2 := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (show Nat.Coprime 46750558149598066732517921 (720241^3) by decide +kernel) m1 c2.2
  have m3 := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (show Nat.Coprime 17467080452761229200864208324270446520233841 (2160721^3) by decide +kernel) m2 c3.2
  have m4 := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (show Nat.Coprime 176204258066136546396340121376826331399567185308742785921301601 (16505501^3) by decide +kernel) m3 c4.2
  have m5 := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (show Nat.Coprime 792323492202071591919880511957648763642236034136411332566683355375679987772812968101 (202567501^3) by decide +kernel) m4 c5.2
  have m6 := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (show Nat.Coprime 6585850137874785261240337352827483296723024059908864139869366804853830540889577505068797320133566872629670601 (3908604433^3) by decide +kernel) m5 c6.2
  have m7 := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (show Nat.Coprime 393257491658263098449596051231247816018226034864280404531339720083607834218675710856130962800043952656867748260037852515541795971148482937 (158453021^3) by decide +kernel) m6 c7.2
  exact m7

theorem large_index {u v a p : ℕ} (hu : 0<u) (hv : 0<v) (hvu : v≤u)
    (hp : 5≤p) (eq : 5*fib u*fib v=a^p) : 10^81 < u := by
  have lb := Nat.le_of_dvd (Nat.mul_pos hu hv) (forced_product hu hv hp eq)
  by_contra! h
  have hh := lb.trans (Nat.mul_le_mul h (hvu.trans h))
  exact (by decide : ¬ (1564510837373486526990972325273522907341738086618615684758839451799674360921548815475375871742137619830116098216684081567566622554044985341078158737009827757382557:ℕ) ≤ 10^81 * 10^81) hh

end FibIndexDivisor

theorem OMA.solution : OMA.R_oeis_a113191_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u v a p _ h hv hvu _ _ _ _ hp _ eq
  have res := FibIndexDivisor.large_index (hv.trans_le hvu) hv hvu hp eq
  omega
