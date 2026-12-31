import OMAReductions.R_oeis_a344146_R1_H2_R1_H1_R1

-- Reduction oeis-a344146.R1.H2.R1.H1.R1.H2.R2 of step oeis-a344146.R1.H2.R1.H1.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a344146_R1_H2_R1_H1_R1_H2_R2

/-!
## A344146. Degree descent and a five-term test

The obstruction to a multiplicative lift in the parent forces n to be
coprime to 2^n-1. For Mersenne degrees use the classical linearized
polynomial construction (Ore, Gleason and Marsh). We prove it using a
single irreducible divisor and Bezout applied to the Frobenius operator.
The first sixty seeds established in PR 287909 give sixty unconditional
outputs, including 2^64-1. Prime outputs reduce to ordinary irreducibility
at the smaller degree.

For other degrees, finite_test_iff replaces irreducibility by two triangular
tests over the two-element field. Failing either test detects a nontrivial
square-zero or idempotent class. The equations only involve indices from
0 to 2*n-2. Existence for arbitrary residual degrees remains open.
-/

open Polynomial OMA.R_oeis_a344146_R1.InfFam

/-- The outstanding primitive seeds have much smaller degrees than their
    outputs. For prime outputs only the bounded initial range is needed. -/
def H1 : Prop :=
  ∀ d : ℕ, 64 < d → Nat.Coprime d (2^d-1) → ((2^d-1).Prime → d ≤ 5000) →
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < d ∧
      (X^d + X^a + X^b + X^c + 1 : (ZMod 2)[X]) ∣ cyclotomic (2^d-1) (ZMod 2)

/-- A finite system of triangular linear tests covers other residual degrees.
    Only values v 0 through v (2*n-2) enter these equations. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → Nat.Coprime n (2^n-1) → (¬ ∃ d : ℕ, n = 2^d-1) →
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
      ∀ z : ZMod 2, ∀ j : ℕ, j+2 ≤ n → ∃ v : ℕ → ZMod 2,
        (∀ i, i < n → v (2*i) = z * v i) ∧ ∀ k, k ≤ j →
          v (k+n) + v (k+a) + v (k+b) + v (k+c) + v k = if k=j then 1 else 0


lemma pentDegree {d a b c : ℕ} (hc : 0 < c) (hb : c < b) (ha : b < a) (hd : a < d) :
    (X^d + X^a + X^b + X^c + 1 : (ZMod 2)[X]).natDegree = d := by
  compute_degree!
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp
  all_goals omega

/-- A nonzero vector annihilated by both operators rules out a Bezout identity. -/
lemma commonAnnihilator {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (s : Module.End (ZMod 2) V) {x : V} (hx : x ≠ 0)
    {f g : (ZMod 2)[X]} (hf : Irreducible f)
    (hfx : (aeval s f) x = 0) (hgx : (aeval s g) x = 0) : f ∣ g := by
  by_contra hn
  obtain ⟨u,v,huv⟩ := hf.coprime_iff_not_dvd.mpr hn
  have hh := congrArg (fun p => (aeval s p) x) huv
  simp only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
    hfx, hgx, map_zero, add_zero, Module.End.one_apply] at hh
  exact hx hh.symm

/-- The order of a primitive root divides the degree of any factor of the
    associated linearized polynomial after removing its linear term X. -/
lemma cycOrder {f : (ZMod 2)[X]} {m k : ℕ} (hm : ¬2 ∣ m) (hf : Irreducible f)
    (h : f ∣ cyclotomic m (ZMod 2)) (hk : f ∣ X^k - 1) : m ∣ k := by
  let : Fact (Irreducible f) := ⟨hf⟩
  have : NeZero (m : ZMod 2) := ⟨mt (ZMod.natCast_eq_zero_iff m 2).mp hm⟩
  have : NeZero (m : AdjoinRoot f) := NeZero.of_faithfulSMul (ZMod 2) _ m
  have hprim : IsPrimitiveRoot (AdjoinRoot.root f) m := by
    simpa [← isRoot_cyclotomic_iff] using! (AdjoinRoot.isRoot_root f).dvd
      (by simpa using! Polynomial.map_dvd (algebraMap (ZMod 2) (AdjoinRoot f)) h)
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, map_one, AdjoinRoot.mk_X, sub_eq_zero] at hk
  exact hprim.dvd_of_pow_eq_one k hk

lemma frobeniusPeriod {g : (ZMod 2)[X]} (hg : Irreducible g) :
    (AdjoinRoot.root g) ^ (2 ^ g.natDegree) = AdjoinRoot.root g := by
  have h := (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := g.natDegree)).mp dvd_rfl
  rwa [Nat.card_zmod, ← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X,
    sub_eq_zero] at h

lemma frobeniusIterate {K : Type} [CommRing K] [Algebra (ZMod 2) K]
    (x : K) (j : ℕ) :
    (((FiniteField.frobeniusAlgHom (ZMod 2) K).toLinearMap : Module.End (ZMod 2) K)^j) x =
      x ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ, pow_mul]
    change FiniteField.frobeniusAlgHom (ZMod 2) K _ = _
    rw [FiniteField.frobeniusAlgHom_apply, ZMod.card]

lemma expStrict {j k : ℕ} (h : j < k) : 2^j - 1 < 2^k - 1 := by
  have ht := Nat.pow_lt_pow_right (a := 2) (by decide) h
  have hp : 0 < 2^j := by positivity
  omega

set_option maxHeartbeats 1300000 in
/-- The nonzero roots of the linearized polynomial give an irreducible
    polynomial of exponential degree. All calculations take place on a
    single root of an arbitrary irreducible divisor. -/
theorem linearizedPenta {d a b c : ℕ} (hc : 0 < c) (hb : c < b)
    (ha : b < a) (hd : a < d)
    (hi : Irreducible (X^d + X^a + X^b + X^c + 1 : (ZMod 2)[X]))
    (hf : (X^d + X^a + X^b + X^c + 1 : (ZMod 2)[X]) ∣ cyclotomic (2^d-1) (ZMod 2)) :
    Irreducible (X^(2^d-1) + X^(2^a-1) + X^(2^b-1) + X^(2^c-1) + 1 : (ZMod 2)[X]) := by
  have pc : 0 < 2^c-1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hc.ne')
  have pb := expStrict hb
  have pa := expStrict ha
  have pd := expStrict hd
  let P := (X^(2^d-1) + X^(2^a-1) + X^(2^b-1) + X^(2^c-1) + 1 : (ZMod 2)[X])
  have deg : P.natDegree = 2^d-1 := pentDegree pc pb pa pd
  have ppos : 0 < P.natDegree := by rw [deg]; omega
  have pne : P ≠ 0 := ne_zero_of_natDegree_gt ppos
  obtain ⟨g, hg, hdv⟩ :=
    WfDvdMonoid.exists_irreducible_factor (not_isUnit_of_natDegree_pos P ppos) pne
  refine (associated_of_dvd_of_natDegree_le hdv pne ?_).irreducible hg
  rw [deg]
  let : Fact (Irreducible g) := ⟨hg⟩
  let x := AdjoinRoot.root g
  have hroot : x^(2^d-1) + x^(2^a-1) + x^(2^b-1) + x^(2^c-1) + 1 = 0 := by
    simpa only [P, ← AdjoinRoot.mk_eq_zero, map_add, map_pow, map_one, AdjoinRoot.mk_X, x]
      using hdv
  have hx : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow pc.ne', zero_pow (by omega : 2^b-1 ≠ 0),
      zero_pow (by omega : 2^a-1 ≠ 0), zero_pow (by omega : 2^d-1 ≠ 0)] at hroot
    simp at hroot
  let s : Module.End (ZMod 2) (AdjoinRoot g) :=
    (FiniteField.frobeniusAlgHom (ZMod 2) (AdjoinRoot g)).toLinearMap
  have sp (j : ℕ) : (s^j) x = x^(2^j) := frobeniusIterate x j
  have odd : ¬2 ∣ 2^d-1 := by
    have h2 : 2 ∣ 2^d := dvd_pow_self 2 (by omega)
    omega
  apply Nat.le_of_dvd hg.natDegree_pos
  apply cycOrder odd hi hf
  apply commonAnnihilator s hx hi
  · have mulX (j : ℕ) : x^(2^j-1)*x = x^(2^j) := by
      rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
    have hm := congrArg (· * x) hroot
    simp only [add_mul, mulX, one_mul, zero_mul] at hm
    simp only [map_add, map_pow, map_one, aeval_X, LinearMap.add_apply, sp, Module.End.one_apply]
    exact hm
  · simp only [map_sub, map_pow, map_one, aeval_X, LinearMap.sub_apply, sp,
      Module.End.one_apply, sub_eq_zero]
    exact frobeniusPeriod hg



-- Source: https://github.com/lefttosolve2/open-math-agents/blob/59eb7468dc433f5b0477a9a57629138c61784d57/reductions/oeis-a344146.R1.H2.R1.H2.R1.lean#L37-L510 (via LTS Wiki)
-- @para1lel, PR 287909. Primitive seeds of degrees 5 through 64.
lemma scan {A : Type*} (E : ℕ → A) (F : A → Bool → A) (fn : ℕ → Bool → ℕ)
    (step : ∀ w b, E (fn w b) = F (E w) b) (start : ℕ) (g : ℕ → A)
    (zero : E start = g 0) (succ : ∀ u : ℕ, F (g (u/2)) (u.testBit 0) = g u)
    (k u : ℕ) (hu : u < 2^k) :
    E ((List.range k).foldr (fun i acc => fn acc (u.testBit i)) start) = g u := by
  induction k generalizing u with
  | zero =>
    have : u = 0 := by simpa using hu
    subst u
    exact zero
  | succ k ih =>
    rw [pow_succ] at hu
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, step]
    simp only [Nat.testBit_succ]
    rw [ih _ (by omega), succ]

lemma exp_step {A : Type*} [Monoid A] (x : A) (u : ℕ) :
    (if u.testBit 0 then x^(u/2)*x^(u/2)*x else x^(u/2)*x^(u/2)) = x^u := by
  simp only [Nat.testBit_zero, decide_eq_true_eq, ← pow_add]
  split
  · rw [← pow_succ]; congr 1; omega
  · congr 1; omega

lemma primes_nil : ∀ p : ℕ, p ∈ ([] : List ℕ) → p.Prime := by simp

lemma primes_cons {p : ℕ} {l : List ℕ} (hp : p.Prime) (hl : ∀ q ∈ l, Nat.Prime q) :
    ∀ q ∈ p :: l, Nat.Prime q := by
  intro q h
  rcases List.mem_cons.mp h with rfl | h
  · exact hp
  · exact hl q h

lemma prime_cert {p : ℕ} (a : ℕ) {l : List ℕ} (hl : ∀ q ∈ l, Nat.Prime q) :
    let modexp := fun n : ℕ => (List.range (n.log2+1)).foldr (fun i (v : ℕ) =>
      if n.testBit i then v*v*a%p else v*v%p) 1
    (1 < p ∧ l.prod = p-1 ∧ modexp (p-1) = 1 ∧
      l.all (fun q => modexp ((p-1)/q) % p != 1) = true) → p.Prime := by
  intro modexp ok
  obtain ⟨hp,hprod,ha,hb⟩ := ok
  have h (n : ℕ) : (modexp n : ZMod p) = (a : ZMod p)^n := by
    exact scan (fun u => (u : ZMod p)) (fun v b => if b then v*v*a else v*v)
      (fun v b => if b then v*v*a%p else v*v%p)
      (by intro v b; cases b <;> simp [ZMod.natCast_mod]) 1 (fun u => (a : ZMod p)^u)
      (by simp) (exp_step _) _ n Nat.lt_log2_self
  apply lucas_primality p (a : ZMod p)
  · rw [← h, ha, Nat.cast_one]
  intro q hq hdiv he
  have mem := (Nat.mem_primeFactorsList (by omega : p-1 ≠ 0)).mpr ⟨hq,hdiv⟩
  have hm := (Nat.primeFactorsList_unique hprod hl).mem_iff.mpr mem
  have ne := List.all_eq_true.mp hb q hm
  rw [← h] at he
  apply bne_iff_ne.mp ne
  simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp]
    using congrArg ZMod.val he

/-- The ith bit denotes the coefficient of X^i. -/
lemma binary {A : Type*} [CommRing A] (x : A) (h2 : (2 : A) = 0) :
    ∃ E : ℕ → A, E 0 = 0 ∧ E 1 = 1 ∧ (∀ i : ℕ, E (2^i) = x^i) ∧
      (∀ a b, E (a ^^^ b) = E a + E b) ∧
      (∀ u : ℕ, E u = x * E (u/2) + if u.testBit 0 then 1 else 0) := by
  let E := fun u : ℕ => ∑ i ∈ Finset.range u.size, if u.testBit i then x^i else 0
  have extend (u k : ℕ) (hu : u < 2^k) :
      E u = ∑ i ∈ Finset.range k, if u.testBit i then x^i else 0 := by
    apply Finset.sum_subset (Finset.range_mono (Nat.size_le.mpr hu))
    intro i _ hi
    have e := Nat.testBit_eq_false_of_lt (Nat.size_le.mp (not_lt.mp (mt Finset.mem_range.mpr hi)))
    rw [e]; simp
  have pow (i : ℕ) : E (2^i) = x^i := by
    rw [extend _ (i+1) (Nat.pow_lt_pow_right (by decide) (by omega))]
    simp [Nat.testBit_two_pow]
  refine ⟨E, ?_, by simpa using pow 0, pow, ?_, ?_⟩
  · rw [extend 0 0 (by decide)]; simp
  · intro a b
    let k := a+b
    have ha : a < 2^k := (Nat.le_add_right a b).trans_lt Nat.lt_two_pow_self
    have hb : b < 2^k := (Nat.le_add_left b a).trans_lt Nat.lt_two_pow_self
    rw [extend _ k (Nat.xor_lt_two_pow ha hb), extend _ k ha, extend _ k hb, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.testBit_xor]
    cases a.testBit i <;> cases b.testBit i <;> simp [← two_mul, h2]
  · intro u
    rw [extend u (u+1) (by exact (Nat.lt_succ_self u).trans Nat.lt_two_pow_self),
      extend (u/2) u (by have := Nat.lt_two_pow_self (n := u); omega),
      Finset.sum_range_succ', Finset.mul_sum]
    simp [Nat.testBit_succ, pow_succ', mul_ite]

/-- Shift and conditionally subtract the modulus. Only evaluation at x matters. -/
lemma arithmetic {A : Type*} [CommRing A] (x : A) (h2 : (2 : A) = 0)
    (d a b c : ℕ) (root : x^d + x^a + x^b + x^c + 1 = 0) :
    let f := (2^d ^^^ 2^a ^^^ 2^b ^^^ 2^c ^^^ 1 : ℕ)
    let sh := fun v : ℕ => if (2*v).testBit d then 2*v ^^^ f else 2*v
    let mul := fun w u : ℕ => (List.range (u.log2+1)).foldr
      (fun i v => if u.testBit i then sh v ^^^ w else sh v) 0
    let xp := fun n : ℕ => (List.range (n.log2+1)).foldr
      (fun i v => if n.testBit i then sh (mul v v) else mul v v) 1
    ∃ E : ℕ → A, E 1 = 1 ∧ (∀ u, E (u ^^^ 1) = E u + 1) ∧
      (∀ u v, E (mul u v) = E u * E v) ∧ ∀ n, E (xp n) = x^n := by
  intro f sh mul xp
  obtain ⟨E,z,o,pow,add,half⟩ := binary x h2
  have ef : E f = 0 := by unfold f; simp only [add,pow,o,root]
  have hs (v : ℕ) : E (sh v) = x * E v := by
    have h : E (2*v) = x * E v := by rw [half (2*v)]; simp [Nat.testBit_zero]
    unfold sh
    split
    · rw [add,ef,h,add_zero]
    · exact h
  have hm (w u : ℕ) : E (mul w u) = E w * E u := by
    refine scan E (fun v b => if b then x*v + E w else x*v)
      (fun v b => if b then sh v ^^^ w else sh v) ?_ 0 (fun v => E w * E v)
      (by simp [z]) ?_ _ u Nat.lt_log2_self
    · intro v b
      cases b <;> simp [add,hs]
    · intro v
      rw [half v]
      cases v.testBit 0 <;> simp <;> ring
  refine ⟨E,o,fun u => by rw [add,o],hm,?_⟩
  intro n
  refine scan E (fun v b => if b then v*v*x else v*v)
    (fun v b => if b then sh (mul v v) else mul v v) ?_ 1 (fun u => x^u)
    (by simp [o]) (exp_step _) _ n Nat.lt_log2_self
  intro v b
  cases b <;> simp [hs,hm]
  ring

lemma primitive (d a b c : ℕ) (l : List (ℕ × ℕ)) (hd : 0 < d)
    (hl : ∀ q ∈ l.map Prod.fst, Nat.Prime q) :
    let f := (2^d ^^^ 2^a ^^^ 2^b ^^^ 2^c ^^^ 1 : ℕ)
    let sh := fun v : ℕ => if (2*v).testBit d then 2*v ^^^ f else 2*v
    let mul := fun w u : ℕ => (List.range (u.log2+1)).foldr
      (fun i v => if u.testBit i then sh v ^^^ w else sh v) 0
    let xp := fun n : ℕ => (List.range (n.log2+1)).foldr
      (fun i v => if n.testBit i then sh (mul v v) else mul v v) 1
    let e := 2^d-1
    ((l.map Prod.fst).prod = e ∧ xp e = 1 ∧
      l.all (fun w => mul (xp (e/w.1) ^^^ 1) w.2 == 1) = true) →
    (X^d + X^a + X^b + X^c + 1 : (ZMod 2)[X]) ∣ cyclotomic e (ZMod 2) := by
  intro f sh mul xp e ok
  obtain ⟨prod,pw,inv⟩ := ok
  let P := (X^d + X^a + X^b + X^c + 1 : (ZMod 2)[X])
  let x := AdjoinRoot.root P
  have hx : x^d + x^a + x^b + x^c + 1 = 0 := by
    have eq : AdjoinRoot.mk P P = 0 := AdjoinRoot.mk_self
    simpa only [P,map_add,map_pow,map_one,AdjoinRoot.mk_X,x] using eq
  have h2 := two_eq_zero_adjoin P
  obtain ⟨E,o,add,hm,hp⟩ := arithmetic x h2 d a b c hx
  have pe : 0 < e := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hd.ne')
  have hpow : x^e = 1 := by
    have hv : E (xp e) = x^e := hp e
    rw [← hv, pw, o]
  refine dvd_cyc_of_primitive pe P (by change x^(e+1) = x; rw [pow_succ,hpow,one_mul])
    (IsUnit.of_pow_eq_one hpow pe.ne') ?_
  intro q hq he
  have mem := (Nat.primeFactorsList_unique prod hl).mem_iff.mpr
    ((Nat.mem_primeFactorsList pe.ne').mpr ⟨hq,he⟩)
  obtain ⟨⟨q',v⟩,hv,heq⟩ := List.mem_map.mp mem
  change q' = q at heq
  subst q'
  have equal : mul (xp (e/q) ^^^ 1) v = 1 := beq_iff_eq.mp (List.all_eq_true.mp inv _ hv)
  have h := congrArg E equal
  change E (mul (xp (e/q) ^^^ 1) v) = E 1 at h
  have nm : (-1 : AdjoinRoot P) = 1 := neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two,h2])
  change IsUnit (x^(e/q) - 1)
  rw [sub_eq_add_neg,nm]
  apply IsUnit.of_mul_eq_one (E v)
  have hmv : E (mul (xp (e/q) ^^^ 1) v) = E (xp (e/q) ^^^ 1) * E v := hm _ _
  have hpv : E (xp (e/q)) = x^(e/q) := hp _
  rw [hmv, add, hpv, o] at h
  exact h

private theorem pr31 : Nat.Prime 31 := by decide
private theorem pr3 : Nat.Prime 3 := by decide
private theorem pr7 : Nat.Prime 7 := by decide
private theorem pr127 : Nat.Prime 127 := by decide
private theorem pr5 : Nat.Prime 5 := by decide
private theorem pr17 : Nat.Prime 17 := by decide
private theorem pr73 : Nat.Prime 73 := by decide
private theorem pr11 : Nat.Prime 11 := by decide
private theorem pr23 : Nat.Prime 23 := by decide
private theorem pr89 : Nat.Prime 89 := by decide
private theorem pr13 : Nat.Prime 13 := by decide
private theorem pr2 : Nat.Prime 2 := by decide
private theorem pr8191 : Nat.Prime 8191 := prime_cert 17 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr13 primes_nil)))))) (by decide +kernel)
private theorem pr43 : Nat.Prime 43 := by decide
private theorem pr151 : Nat.Prime 151 := prime_cert 6 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 primes_nil)))) (by decide +kernel)
private theorem pr257 : Nat.Prime 257 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 primes_nil)))))))) (by decide +kernel)
private theorem pr131071 : Nat.Prime 131071 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr17 (primes_cons pr257 primes_nil))))) (by decide +kernel)
private theorem pr19 : Nat.Prime 19 := by decide
private theorem pr524287 : Nat.Prime 524287 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr19 (primes_cons pr73 primes_nil))))))) (by decide +kernel)
private theorem pr41 : Nat.Prime 41 := by decide
private theorem pr337 : Nat.Prime 337 := prime_cert 10 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 primes_nil)))))) (by decide +kernel)
private theorem pr683 : Nat.Prime 683 := prime_cert 5 (primes_cons pr2 (primes_cons pr11 (primes_cons pr31 primes_nil))) (by decide +kernel)
private theorem pr47 : Nat.Prime 47 := by decide
private theorem pr97 : Nat.Prime 97 := by decide
private theorem pr178481 : Nat.Prime 178481 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr23 (primes_cons pr97 primes_nil))))))) (by decide +kernel)
private theorem pr241 : Nat.Prime 241 := prime_cert 7 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 primes_nil)))))) (by decide +kernel)
private theorem pr601 : Nat.Prime 601 := prime_cert 7 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 primes_nil)))))) (by decide +kernel)
private theorem pr1801 : Nat.Prime 1801 := prime_cert 11 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 primes_nil))))))) (by decide +kernel)
private theorem pr2731 : Nat.Prime 2731 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr13 primes_nil))))) (by decide +kernel)
private theorem pr262657 : Nat.Prime 262657 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr19 primes_nil))))))))))))) (by decide +kernel)
private theorem pr29 : Nat.Prime 29 := by decide
private theorem pr113 : Nat.Prime 113 := by decide
private theorem pr233 : Nat.Prime 233 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr29 primes_nil)))) (by decide +kernel)
private theorem pr1103 : Nat.Prime 1103 := prime_cert 5 (primes_cons pr2 (primes_cons pr19 (primes_cons pr29 primes_nil))) (by decide +kernel)
private theorem pr2089 : Nat.Prime 2089 := prime_cert 7 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr29 primes_nil)))))) (by decide +kernel)
private theorem pr331 : Nat.Prime 331 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr11 primes_nil)))) (by decide +kernel)
private theorem pr2147483647 : Nat.Prime 2147483647 := prime_cert 7 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr11 (primes_cons pr31 (primes_cons pr151 (primes_cons pr331 primes_nil)))))))) (by decide +kernel)
private theorem pr65537 : Nat.Prime 65537 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 primes_nil)))))))))))))))) (by decide +kernel)
private theorem pr293 : Nat.Prime 293 := prime_cert 2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr73 primes_nil))) (by decide +kernel)
private theorem pr599479 : Nat.Prime 599479 := prime_cert 6 (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr31 (primes_cons pr293 primes_nil))))) (by decide +kernel)
private theorem pr43691 : Nat.Prime 43691 := prime_cert 6 (primes_cons pr2 (primes_cons pr5 (primes_cons pr17 (primes_cons pr257 primes_nil)))) (by decide +kernel)
private theorem pr71 : Nat.Prime 71 := by decide
private theorem pr439 : Nat.Prime 439 := prime_cert 15 (primes_cons pr2 (primes_cons pr3 (primes_cons pr73 primes_nil))) (by decide +kernel)
private theorem pr122921 : Nat.Prime 122921 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr7 (primes_cons pr439 primes_nil)))))) (by decide +kernel)
private theorem pr37 : Nat.Prime 37 := by decide
private theorem pr109 : Nat.Prime 109 := by decide
private theorem pr223 : Nat.Prime 223 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr37 primes_nil))) (by decide +kernel)
private theorem pr83 : Nat.Prime 83 := by decide
private theorem pr167 : Nat.Prime 167 := prime_cert 5 (primes_cons pr2 (primes_cons pr83 primes_nil)) (by decide +kernel)
private theorem pr173 : Nat.Prime 173 := prime_cert 2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr43 primes_nil))) (by decide +kernel)
private theorem pr1039 : Nat.Prime 1039 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr173 primes_nil))) (by decide +kernel)
private theorem pr616318177 : Nat.Prime 616318177 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr37 (primes_cons pr167 (primes_cons pr1039 primes_nil))))))))) (by decide +kernel)
private theorem pr174763 : Nat.Prime 174763 := prime_cert 17 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr19 (primes_cons pr73 primes_nil)))))) (by decide +kernel)
private theorem pr79 : Nat.Prime 79 := by decide
private theorem pr389 : Nat.Prime 389 := prime_cert 2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr97 primes_nil))) (by decide +kernel)
private theorem pr121369 : Nat.Prime 121369 := prime_cert 7 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr13 (primes_cons pr389 primes_nil)))))) (by decide +kernel)
private theorem pr61681 : Nat.Prime 61681 := prime_cert 29 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr257 primes_nil))))))) (by decide +kernel)
private theorem pr163 : Nat.Prime 163 := prime_cert 2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 primes_nil))))) (by decide +kernel)
private theorem pr13367 : Nat.Prime 13367 := prime_cert 5 (primes_cons pr2 (primes_cons pr41 (primes_cons pr163 primes_nil))) (by decide +kernel)
private theorem pr59 : Nat.Prime 59 := by decide
private theorem pr8501 : Nat.Prime 8501 := prime_cert 7 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr5 (primes_cons pr17 primes_nil)))))) (by decide +kernel)
private theorem pr164511353 : Nat.Prime 164511353 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr41 (primes_cons pr59 (primes_cons pr8501 primes_nil)))))) (by decide +kernel)
private theorem pr5419 : Nat.Prime 5419 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr43 primes_nil))))) (by decide +kernel)
private theorem pr431 : Nat.Prime 431 := prime_cert 7 (primes_cons pr2 (primes_cons pr5 (primes_cons pr43 primes_nil))) (by decide +kernel)
private theorem pr9719 : Nat.Prime 9719 := prime_cert 17 (primes_cons pr2 (primes_cons pr43 (primes_cons pr113 primes_nil))) (by decide +kernel)
private theorem pr2713 : Nat.Prime 2713 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr113 primes_nil))))) (by decide +kernel)
private theorem pr2099863 : Nat.Prime 2099863 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr43 (primes_cons pr2713 primes_nil))))) (by decide +kernel)
private theorem pr397 : Nat.Prime 397 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr11 primes_nil))))) (by decide +kernel)
private theorem pr2113 : Nat.Prime 2113 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 primes_nil)))))))) (by decide +kernel)
private theorem pr631 : Nat.Prime 631 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 primes_nil))))) (by decide +kernel)
private theorem pr23311 : Nat.Prime 23311 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr37 primes_nil)))))) (by decide +kernel)
private theorem pr2796203 : Nat.Prime 2796203 := prime_cert 5 (primes_cons pr2 (primes_cons pr23 (primes_cons pr89 (primes_cons pr683 primes_nil)))) (by decide +kernel)
private theorem pr2351 : Nat.Prime 2351 := prime_cert 13 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr47 primes_nil)))) (by decide +kernel)
private theorem pr4513 : Nat.Prime 4513 := prime_cert 7 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr47 primes_nil))))))) (by decide +kernel)
private theorem pr569 : Nat.Prime 569 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr71 primes_nil)))) (by decide +kernel)
private theorem pr13264529 : Nat.Prime 13264529 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr31 (primes_cons pr47 (primes_cons pr569 primes_nil))))))) (by decide +kernel)
private theorem pr673 : Nat.Prime 673 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 primes_nil))))))) (by decide +kernel)
private theorem pr4432676798593 : Nat.Prime 4432676798593 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr7 (primes_cons pr43 (primes_cons pr337 (primes_cons pr5419 primes_nil)))))))))))))) (by decide +kernel)
private theorem pr251 : Nat.Prime 251 := prime_cert 6 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr5 primes_nil)))) (by decide +kernel)
private theorem pr4051 : Nat.Prime 4051 := prime_cert 10 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 primes_nil))))))) (by decide +kernel)
private theorem pr103 : Nat.Prime 103 := by decide
private theorem pr2143 : Nat.Prime 2143 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr17 primes_nil))))) (by decide +kernel)
private theorem pr11119 : Nat.Prime 11119 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr17 (primes_cons pr109 primes_nil)))) (by decide +kernel)
private theorem pr53 : Nat.Prime 53 := by decide
private theorem pr157 : Nat.Prime 157 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr13 primes_nil)))) (by decide +kernel)
private theorem pr1613 : Nat.Prime 1613 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr13 (primes_cons pr31 primes_nil)))) (by decide +kernel)
private theorem pr6361 : Nat.Prime 6361 := prime_cert 19 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr53 primes_nil)))))) (by decide +kernel)
private theorem pr131 : Nat.Prime 131 := prime_cert 2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr13 primes_nil))) (by decide +kernel)
private theorem pr69431 : Nat.Prime 69431 := prime_cert 13 (primes_cons pr2 (primes_cons pr5 (primes_cons pr53 (primes_cons pr131 primes_nil)))) (by decide +kernel)
private theorem pr20394401 : Nat.Prime 20394401 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr13 (primes_cons pr37 (primes_cons pr53 primes_nil)))))))))) (by decide +kernel)
private theorem pr87211 : Nat.Prime 87211 := prime_cert 13 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr17 (primes_cons pr19 primes_nil))))))) (by decide +kernel)
private theorem pr881 : Nat.Prime 881 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr11 primes_nil)))))) (by decide +kernel)
private theorem pr3191 : Nat.Prime 3191 := prime_cert 11 (primes_cons pr2 (primes_cons pr5 (primes_cons pr11 (primes_cons pr29 primes_nil)))) (by decide +kernel)
private theorem pr201961 : Nat.Prime 201961 := prime_cert 13 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr11 (primes_cons pr17 primes_nil))))))))) (by decide +kernel)
private theorem pr15790321 : Nat.Prime 15790321 := prime_cert 19 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr13 (primes_cons pr241 primes_nil)))))))))) (by decide +kernel)
private theorem pr32377 : Nat.Prime 32377 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr19 (primes_cons pr71 primes_nil)))))) (by decide +kernel)
private theorem pr197 : Nat.Prime 197 := prime_cert 2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr7 primes_nil)))) (by decide +kernel)
private theorem pr10639 : Nat.Prime 10639 := prime_cert 6 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr197 primes_nil))))) (by decide +kernel)
private theorem pr1212847 : Nat.Prime 1212847 := prime_cert 5 (primes_cons pr2 (primes_cons pr3 (primes_cons pr19 (primes_cons pr10639 primes_nil)))) (by decide +kernel)
private theorem pr2179 : Nat.Prime 2179 := prime_cert 7 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr11 (primes_cons pr11 primes_nil))))) (by decide +kernel)
private theorem pr3033169 : Nat.Prime 3033169 := prime_cert 7 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr29 (primes_cons pr2179 primes_nil))))))) (by decide +kernel)
private theorem pr61 : Nat.Prime 61 := by decide
private theorem pr179951 : Nat.Prime 179951 := prime_cert 7 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr59 (primes_cons pr61 primes_nil))))) (by decide +kernel)
private theorem pr421 : Nat.Prime 421 := prime_cert 2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 primes_nil))))) (by decide +kernel)
private theorem pr617 : Nat.Prime 617 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr11 primes_nil))))) (by decide +kernel)
private theorem pr8060489 : Nat.Prime 8060489 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr23 (primes_cons pr71 (primes_cons pr617 primes_nil)))))) (by decide +kernel)
private theorem pr3203431780337 : Nat.Prime 3203431780337 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr59 (primes_cons pr421 (primes_cons pr8060489 primes_nil))))))) (by decide +kernel)
private theorem pr1321 : Nat.Prime 1321 := prime_cert 13 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr11 primes_nil)))))) (by decide +kernel)
private theorem pr2305843009213693951 : Nat.Prime 2305843009213693951 := prime_cert 37 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr7 (primes_cons pr11 (primes_cons pr13 (primes_cons pr31 (primes_cons pr41 (primes_cons pr61 (primes_cons pr151 (primes_cons pr331 (primes_cons pr1321 primes_nil)))))))))))))) (by decide +kernel)
private theorem pr715827883 : Nat.Prime 715827883 := prime_cert 5 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr11 (primes_cons pr31 (primes_cons pr151 (primes_cons pr331 primes_nil))))))) (by decide +kernel)
private theorem pr1289 : Nat.Prime 1289 := prime_cert 6 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr23 primes_nil))))) (by decide +kernel)
private theorem pr649657 : Nat.Prime 649657 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr1289 primes_nil))))))) (by decide +kernel)
private theorem pr92737 : Nat.Prime 92737 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr23 primes_nil)))))))))) (by decide +kernel)
private theorem pr641 : Nat.Prime 641 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 primes_nil)))))))) (by decide +kernel)
private theorem pr727 : Nat.Prime 727 := prime_cert 5 (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr11 primes_nil)))) (by decide +kernel)
private theorem pr17449 : Nat.Prime 17449 := prime_cert 14 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr727 primes_nil))))) (by decide +kernel)
private theorem pr6700417 : Nat.Prime 6700417 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr17449 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma seeds (d : ℕ) (lo : 5 ≤ d) (hi : d ≤ 64) :
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < d ∧
      (X^d + X^a + X^b + X^c + 1 : (ZMod 2)[X]) ∣ cyclotomic (2^d-1) (ZMod 2) := by
  interval_cases d
  · exact ⟨3,2,1,by decide,by decide,by decide,by decide,
      primitive 5 3 2 1 [(31,26)] (by decide)
        (primes_cons pr31 primes_nil) (by decide +kernel)⟩
  · exact ⟨4,3,1,by decide,by decide,by decide,by decide,
      primitive 6 4 3 1 [(3,14),(3,14),(7,34)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 primes_nil))) (by decide +kernel)⟩
  · exact ⟨3,2,1,by decide,by decide,by decide,by decide,
      primitive 7 3 2 1 [(127,122)] (by decide)
        (primes_cons pr127 primes_nil) (by decide +kernel)⟩
  · exact ⟨4,3,2,by decide,by decide,by decide,by decide,
      primitive 8 4 3 2 [(3,214),(5,152),(17,138)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr17 primes_nil))) (by decide +kernel)⟩
  · exact ⟨4,3,1,by decide,by decide,by decide,by decide,
      primitive 9 4 3 1 [(7,451),(73,162)] (by decide)
        (primes_cons pr7 (primes_cons pr73 primes_nil)) (by decide +kernel)⟩
  · exact ⟨4,3,1,by decide,by decide,by decide,by decide,
      primitive 10 4 3 1 [(3,636),(11,545),(31,913)] (by decide)
        (primes_cons pr3 (primes_cons pr11 (primes_cons pr31 primes_nil))) (by decide +kernel)⟩
  · exact ⟨4,2,1,by decide,by decide,by decide,by decide,
      primitive 11 4 2 1 [(23,1240),(89,1082)] (by decide)
        (primes_cons pr23 (primes_cons pr89 primes_nil)) (by decide +kernel)⟩
  · exact ⟨6,4,1,by decide,by decide,by decide,by decide,
      primitive 12 6 4 1 [(3,70),(3,70),(5,1971),(7,1799),(13,1177)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr13 primes_nil))))) (by decide +kernel)⟩
  · exact ⟨4,3,1,by decide,by decide,by decide,by decide,
      primitive 13 4 3 1 [(8191,8182)] (by decide)
        (primes_cons pr8191 primes_nil) (by decide +kernel)⟩
  · exact ⟨5,3,1,by decide,by decide,by decide,by decide,
      primitive 14 5 3 1 [(3,8648),(43,11854),(127,4380)] (by decide)
        (primes_cons pr3 (primes_cons pr43 (primes_cons pr127 primes_nil))) (by decide +kernel)⟩
  · exact ⟨4,2,1,by decide,by decide,by decide,by decide,
      primitive 15 4 2 1 [(7,3536),(31,7840),(151,5691)] (by decide)
        (primes_cons pr7 (primes_cons pr31 (primes_cons pr151 primes_nil))) (by decide +kernel)⟩
  · exact ⟨5,3,2,by decide,by decide,by decide,by decide,
      primitive 16 5 3 2 [(3,44234),(5,15375),(17,32631),(257,43632)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr17 (primes_cons pr257 primes_nil)))) (by decide +kernel)⟩
  · exact ⟨3,2,1,by decide,by decide,by decide,by decide,
      primitive 17 3 2 1 [(131071,131066)] (by decide)
        (primes_cons pr131071 primes_nil) (by decide +kernel)⟩
  · exact ⟨5,2,1,by decide,by decide,by decide,by decide,
      primitive 18 5 2 1 [(3,95781),(3,95781),(3,95781),(7,2978),(19,247120),(73,226777)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr19 (primes_cons pr73 primes_nil)))))) (by decide +kernel)⟩
  · exact ⟨5,2,1,by decide,by decide,by decide,by decide,
      primitive 19 5 2 1 [(524287,524258)] (by decide)
        (primes_cons pr524287 primes_nil) (by decide +kernel)⟩
  · exact ⟨6,4,1,by decide,by decide,by decide,by decide,
      primitive 20 6 4 1 [(3,433271),(5,224943),(5,224943),(11,204402),(31,101301),(41,165225)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr11 (primes_cons pr31 (primes_cons pr41 primes_nil)))))) (by decide +kernel)⟩
  · exact ⟨5,2,1,by decide,by decide,by decide,by decide,
      primitive 21 5 2 1 [(7,1177429),(7,1177429),(127,559362),(337,1453438)] (by decide)
        (primes_cons pr7 (primes_cons pr7 (primes_cons pr127 (primes_cons pr337 primes_nil)))) (by decide +kernel)⟩
  · exact ⟨5,4,3,by decide,by decide,by decide,by decide,
      primitive 22 5 4 3 [(3,1688158),(23,2031589),(89,3062277),(683,397640)] (by decide)
        (primes_cons pr3 (primes_cons pr23 (primes_cons pr89 (primes_cons pr683 primes_nil)))) (by decide +kernel)⟩
  · exact ⟨5,3,1,by decide,by decide,by decide,by decide,
      primitive 23 5 3 1 [(47,8120710),(178481,817532)] (by decide)
        (primes_cons pr47 (primes_cons pr178481 primes_nil)) (by decide +kernel)⟩
  · exact ⟨4,3,1,by decide,by decide,by decide,by decide,
      primitive 24 4 3 1 [(3,4174),(3,4174),(5,12030347),(7,279373),(13,11011515),(17,6156466),(241,6028929)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr13 (primes_cons pr17 (primes_cons pr241 primes_nil))))))) (by decide +kernel)⟩
  · exact ⟨3,2,1,by decide,by decide,by decide,by decide,
      primitive 25 3 2 1 [(31,15190972),(601,31930708),(1801,5628410)] (by decide)
        (primes_cons pr31 (primes_cons pr601 (primes_cons pr1801 primes_nil))) (by decide +kernel)⟩
  · exact ⟨6,2,1,by decide,by decide,by decide,by decide,
      primitive 26 6 2 1 [(3,33640894),(2731,59522022),(8191,30989026)] (by decide)
        (primes_cons pr3 (primes_cons pr2731 (primes_cons pr8191 primes_nil))) (by decide +kernel)⟩
  · exact ⟨5,2,1,by decide,by decide,by decide,by decide,
      primitive 27 5 2 1 [(7,70826839),(73,61080406),(262657,132284682)] (by decide)
        (primes_cons pr7 (primes_cons pr73 (primes_cons pr262657 primes_nil))) (by decide +kernel)⟩
  · exact ⟨6,4,1,by decide,by decide,by decide,by decide,
      primitive 28 6 4 1 [(3,344951),(5,19965550),(29,50328856),(43,51106134),(113,92202755),(127,66821375)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr29 (primes_cons pr43 (primes_cons pr113 (primes_cons pr127 primes_nil)))))) (by decide +kernel)⟩
  · exact ⟨4,2,1,by decide,by decide,by decide,by decide,
      primitive 29 4 2 1 [(233,408924805),(1103,254172043),(2089,314724348)] (by decide)
        (primes_cons pr233 (primes_cons pr1103 (primes_cons pr2089 primes_nil))) (by decide +kernel)⟩
  · exact ⟨6,4,1,by decide,by decide,by decide,by decide,
      primitive 30 6 4 1 [(3,558745527),(3,558745527),(7,5603396),(11,537710646),(31,22315278),(151,420747051),(331,1067532644)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr11 (primes_cons pr31 (primes_cons pr151 (primes_cons pr331 primes_nil))))))) (by decide +kernel)⟩
  · exact ⟨3,2,1,by decide,by decide,by decide,by decide,
      primitive 31 3 2 1 [(2147483647,2147483642)] (by decide)
        (primes_cons pr2147483647 primes_nil) (by decide +kernel)⟩
  · exact ⟨7,6,2,by decide,by decide,by decide,by decide,
      primitive 32 7 6 2 [(3,1816951926),(5,139525234),(17,1970313134),(257,2223601700),(65537,1748558244)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr17 (primes_cons pr257 (primes_cons pr65537 primes_nil))))) (by decide +kernel)⟩
  · exact ⟨6,4,1,by decide,by decide,by decide,by decide,
      primitive 33 6 4 1 [(7,1027641206),(23,6765881044),(89,1316957134),(599479,4132226582)] (by decide)
        (primes_cons pr7 (primes_cons pr23 (primes_cons pr89 (primes_cons pr599479 primes_nil)))) (by decide +kernel)⟩
  · exact ⟨8,4,3,by decide,by decide,by decide,by decide,
      primitive 34 8 4 3 [(3,15408381246),(43691,3435876866),(131071,6332700360)] (by decide)
        (primes_cons pr3 (primes_cons pr43691 (primes_cons pr131071 primes_nil))) (by decide +kernel)⟩
  · exact ⟨8,7,1,by decide,by decide,by decide,by decide,
      primitive 35 8 7 1 [(31,12459675639),(71,4371331715),(127,31045937231),(122921,22483081429)] (by decide)
        (primes_cons pr31 (primes_cons pr71 (primes_cons pr127 (primes_cons pr122921 primes_nil)))) (by decide +kernel)⟩
  · exact ⟨8,7,1,by decide,by decide,by decide,by decide,
      primitive 36 8 7 1 [(3,55672441454),(3,55672441454),(3,55672441454),(5,24017282440),(7,68299751508),(13,46087868608),(19,41437733468),(37,20513741702),(73,73850199),(109,57719861761)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr13 (primes_cons pr19 (primes_cons pr37 (primes_cons pr73 (primes_cons pr109 primes_nil)))))))))) (by decide +kernel)⟩
  · exact ⟨6,4,1,by decide,by decide,by decide,by decide,
      primitive 37 6 4 1 [(223,361733583),(616318177,2041075611)] (by decide)
        (primes_cons pr223 (primes_cons pr616318177 primes_nil)) (by decide +kernel)⟩
  · exact ⟨6,5,1,by decide,by decide,by decide,by decide,
      primitive 38 6 5 1 [(3,226302387248),(524287,128123647268),(174763,96309434642)] (by decide)
        (primes_cons pr3 (primes_cons pr524287 (primes_cons pr174763 primes_nil))) (by decide +kernel)⟩
  · exact ⟨7,4,1,by decide,by decide,by decide,by decide,
      primitive 39 7 4 1 [(7,109668461541),(79,202217065022),(8191,314864183991),(121369,50791618802)] (by decide)
        (primes_cons pr7 (primes_cons pr79 (primes_cons pr8191 (primes_cons pr121369 primes_nil)))) (by decide +kernel)⟩
  · exact ⟨5,4,3,by decide,by decide,by decide,by decide,
      primitive 40 5 4 3 [(3,26385567436),(5,12281077661),(5,12281077661),(11,354476964180),(17,531104708897),(31,265554244692),(41,302941218003),(61681,261906919630)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr11 (primes_cons pr17 (primes_cons pr31 (primes_cons pr41 (primes_cons pr61681 primes_nil)))))))) (by decide +kernel)⟩
  · exact ⟨3,2,1,by decide,by decide,by decide,by decide,
      primitive 41 3 2 1 [(13367,1515473622124),(164511353,107434306492)] (by decide)
        (primes_cons pr13367 (primes_cons pr164511353 primes_nil)) (by decide +kernel)⟩
  · exact ⟨7,5,2,by decide,by decide,by decide,by decide,
      primitive 42 7 5 2 [(3,2912807624118),(3,2912807624118),(7,2020761704961),(7,2020761704961),(43,2094468117571),(127,1957224174255),(337,823334838389),(5419,713440074116)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr7 (primes_cons pr43 (primes_cons pr127 (primes_cons pr337 (primes_cons pr5419 primes_nil)))))))) (by decide +kernel)⟩
  · exact ⟨6,5,1,by decide,by decide,by decide,by decide,
      primitive 43 6 5 1 [(431,4582028578701),(9719,3996506949266),(2099863,8696126531178)] (by decide)
        (primes_cons pr431 (primes_cons pr9719 (primes_cons pr2099863 primes_nil))) (by decide +kernel)⟩
  · exact ⟨6,5,2,by decide,by decide,by decide,by decide,
      primitive 44 6 5 2 [(3,77716705653),(5,461818226849),(23,14461215064391),(89,11099072830588),(397,6956820646481),(683,8899201338551),(2113,9239435635649)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr23 (primes_cons pr89 (primes_cons pr397 (primes_cons pr683 (primes_cons pr2113 primes_nil))))))) (by decide +kernel)⟩
  · exact ⟨4,3,1,by decide,by decide,by decide,by decide,
      primitive 45 4 3 1 [(7,19925763682451),(31,14379717506182),(73,29987399959357),(151,3111155157297),(631,24284017381360),(23311,10643042721596)] (by decide)
        (primes_cons pr7 (primes_cons pr31 (primes_cons pr73 (primes_cons pr151 (primes_cons pr631 (primes_cons pr23311 primes_nil)))))) (by decide +kernel)⟩
  · exact ⟨8,7,6,by decide,by decide,by decide,by decide,
      primitive 46 8 7 6 [(3,12739817422914),(47,9091043776787),(178481,44067294661001),(2796203,65714336734961)] (by decide)
        (primes_cons pr3 (primes_cons pr47 (primes_cons pr178481 (primes_cons pr2796203 primes_nil)))) (by decide +kernel)⟩
  · exact ⟨5,4,1,by decide,by decide,by decide,by decide,
      primitive 47 5 4 1 [(2351,9434821365523),(4513,13002510297525),(13264529,116430672409469)] (by decide)
        (primes_cons pr2351 (primes_cons pr4513 (primes_cons pr13264529 primes_nil))) (by decide +kernel)⟩
  · exact ⟨9,7,4,by decide,by decide,by decide,by decide,
      primitive 48 9 7 4 [(3,101580418639119),(3,101580418639119),(5,198091322740323),(7,225441618163726),(13,57636015188211),(17,184715070885533),(97,43776766344148),(241,62903107068888),(257,115814515426451),(673,181849829599515)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr13 (primes_cons pr17 (primes_cons pr97 (primes_cons pr241 (primes_cons pr257 (primes_cons pr673 primes_nil)))))))))) (by decide +kernel)⟩
  · exact ⟨6,5,4,by decide,by decide,by decide,by decide,
      primitive 49 6 5 4 [(127,432775666468092),(4432676798593,338172582070313)] (by decide)
        (primes_cons pr127 (primes_cons pr4432676798593 primes_nil)) (by decide +kernel)⟩
  · exact ⟨4,3,2,by decide,by decide,by decide,by decide,
      primitive 50 4 3 2 [(3,276937942408524),(11,155357651886712),(31,51957597880485),(251,423416868028157),(601,91813131657556),(1801,357707950551612),(4051,234334654801904)] (by decide)
        (primes_cons pr3 (primes_cons pr11 (primes_cons pr31 (primes_cons pr251 (primes_cons pr601 (primes_cons pr1801 (primes_cons pr4051 primes_nil))))))) (by decide +kernel)⟩
  · exact ⟨6,3,1,by decide,by decide,by decide,by decide,
      primitive 51 6 3 1 [(7,666398760064441),(103,474855495611175),(2143,489149324052251),(11119,1444965567492431),(131071,460119406939485)] (by decide)
        (primes_cons pr7 (primes_cons pr103 (primes_cons pr2143 (primes_cons pr11119 (primes_cons pr131071 primes_nil))))) (by decide +kernel)⟩
  · exact ⟨6,3,1,by decide,by decide,by decide,by decide,
      primitive 52 6 3 1 [(3,81894759401683),(5,506176974996679),(53,1145290710860012),(157,4451505412567559),(1613,1128984095120278),(2731,3239635895256529),(8191,2979869006493271)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr53 (primes_cons pr157 (primes_cons pr1613 (primes_cons pr2731 (primes_cons pr8191 primes_nil))))))) (by decide +kernel)⟩
  · exact ⟨6,2,1,by decide,by decide,by decide,by decide,
      primitive 53 6 2 1 [(6361,1131769996990405),(69431,4604709405361458),(20394401,6397582312363535)] (by decide)
        (primes_cons pr6361 (primes_cons pr69431 (primes_cons pr20394401 primes_nil))) (by decide +kernel)⟩
  · exact ⟨8,6,3,by decide,by decide,by decide,by decide,
      primitive 54 8 6 3 [(3,4412181687678216),(3,4412181687678216),(3,4412181687678216),(3,4412181687678216),(7,9135519207320026),(19,12453372167688349),(73,5566668496973101),(87211,7120185674197453),(262657,9417913524519716)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr19 (primes_cons pr73 (primes_cons pr87211 (primes_cons pr262657 primes_nil))))))))) (by decide +kernel)⟩
  · exact ⟨6,2,1,by decide,by decide,by decide,by decide,
      primitive 55 6 2 1 [(23,22459523809250275),(31,19515384115634541),(89,20005792717433638),(881,5258793516607013),(3191,4419113609525668),(201961,18075959899573247)] (by decide)
        (primes_cons pr23 (primes_cons pr31 (primes_cons pr89 (primes_cons pr881 (primes_cons pr3191 (primes_cons pr201961 primes_nil)))))) (by decide +kernel)⟩
  · exact ⟨7,4,2,by decide,by decide,by decide,by decide,
      primitive 56 7 4 2 [(3,268451972),(5,1101928625232),(17,12607243388382290),(29,29429302956012437),(43,41781319679095338),(113,20763384886841424),(127,14776006954259954),(15790321,12701053829934467)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr17 (primes_cons pr29 (primes_cons pr43 (primes_cons pr113 (primes_cons pr127 (primes_cons pr15790321 primes_nil)))))))) (by decide +kernel)⟩
  · exact ⟨5,3,2,by decide,by decide,by decide,by decide,
      primitive 57 5 3 2 [(7,80440053957487150),(32377,1746671294440203),(524287,28388943207776058),(1212847,71546313215463499)] (by decide)
        (primes_cons pr7 (primes_cons pr32377 (primes_cons pr524287 (primes_cons pr1212847 primes_nil)))) (by decide +kernel)⟩
  · exact ⟨6,5,1,by decide,by decide,by decide,by decide,
      primitive 58 6 5 1 [(3,151888728628218818),(59,67259948691530880),(233,91324267922132639),(1103,90896956851894921),(2089,214399431763558592),(3033169,271227272719880029)] (by decide)
        (primes_cons pr3 (primes_cons pr59 (primes_cons pr233 (primes_cons pr1103 (primes_cons pr2089 (primes_cons pr3033169 primes_nil)))))) (by decide +kernel)⟩
  · exact ⟨7,4,2,by decide,by decide,by decide,by decide,
      primitive 59 7 4 2 [(179951,422900146718470417),(3203431780337,340976275390835827)] (by decide)
        (primes_cons pr179951 (primes_cons pr3203431780337 primes_nil)) (by decide +kernel)⟩
  · exact ⟨5,4,2,by decide,by decide,by decide,by decide,
      primitive 60 5 4 2 [(3,828587425573367773),(3,828587425573367773),(5,447226888038473623),(5,447226888038473623),(7,22422715006036986),(11,892992958359907900),(13,319621331780065362),(31,87146196054038672),(41,166711078146186170),(61,1096294272816529634),(151,244392852590865303),(331,12715858799126644),(1321,171391045957575739)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr7 (primes_cons pr11 (primes_cons pr13 (primes_cons pr31 (primes_cons pr41 (primes_cons pr61 (primes_cons pr151 (primes_cons pr331 (primes_cons pr1321 primes_nil))))))))))))) (by decide +kernel)⟩
  · exact ⟨5,2,1,by decide,by decide,by decide,by decide,
      primitive 61 5 2 1 [(2305843009213693951,2305843009213693922)] (by decide)
        (primes_cons pr2305843009213693951 primes_nil) (by decide +kernel)⟩
  · exact ⟨6,5,3,by decide,by decide,by decide,by decide,
      primitive 62 6 5 3 [(3,1841188173273678718),(715827883,278001912557194016),(2147483647,4266490251126015124)] (by decide)
        (primes_cons pr3 (primes_cons pr715827883 (primes_cons pr2147483647 primes_nil))) (by decide +kernel)⟩
  · exact ⟨5,4,1,by decide,by decide,by decide,by decide,
      primitive 63 5 4 1 [(7,5268438880950617613),(7,5268438880950617613),(73,8864549994896338206),(127,6620895565497105080),(337,879644549933984298),(649657,2952289719135593538),(92737,4763717380536546516)] (by decide)
        (primes_cons pr7 (primes_cons pr7 (primes_cons pr73 (primes_cons pr127 (primes_cons pr337 (primes_cons pr649657 (primes_cons pr92737 primes_nil))))))) (by decide +kernel)⟩
  · exact ⟨4,3,1,by decide,by decide,by decide,by decide,
      primitive 64 4 3 1 [(3,1858076378458151938),(5,13279093613986655127),(17,88670320258251612),(257,17062698742014672638),(641,6878206139421252571),(65537,169927546495942853),(6700417,13712154023323248779)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr17 (primes_cons pr257 (primes_cons pr641 (primes_cons pr65537 (primes_cons pr6700417 primes_nil))))))) (by decide +kernel)⟩


lemma coprimeMersenne {n d : ℕ} (hn : n = 2 ^ d - 1) :
    Nat.Coprime n (2 ^ n - 1) ↔ Nat.Coprime d n := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, hn,
    Nat.pow_sub_one_gcd_pow_sub_one]
  change mersenne (Nat.gcd d (2 ^ d - 1)) = mersenne 1 ↔ Nat.gcd d (2 ^ d - 1) = 1
  exact strictMono_mersenne.injective.eq_iff


theorem residual_coprime (n : ℕ) (hn : 5000 < n)
    (hl : ¬ ∃ d t e m : ℕ, 4 ≤ d ∧ 1 < t ∧ n = d * t ∧ 2 ^ d = 1 + e * m ∧
      orderOf (2 : ZMod e) = d ∧
      (∀ q : ℕ, q.Prime → q ∣ t → q ∣ e ∧ ¬ q ∣ m)) :
    Nat.Coprime n (2^n-1) := by
  have pow_iff (k r : ℕ) : r ∣ 2 ^ k - 1 ↔ (2 : ZMod r) ^ k = 1 := by
    have hpos : 1 ≤ (2 : ℕ) ^ k := Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ) ^ k)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]
  apply Nat.coprime_of_dvd
  intro q hq hqn hqM
  obtain ⟨d, hdecomp⟩ := hqn
  have hdpos : 0 < d := by
    by_contra! h
    have hz : d = 0 := by omega
    rw [hz, mul_zero] at hdecomp
    omega
  have hdlarge : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) hdpos.ne'
  have hqd : q ∣ 2 ^ d - 1 := by
    let : Fact q.Prime := ⟨hq⟩
    have hpow := (pow_iff n q).mp hqM
    rw [hdecomp, pow_mul, ZMod.pow_card] at hpow
    exact (pow_iff d q).mpr hpow
  have hd : 4 ≤ d := by
    by_contra! h
    have hsmall : (2 : ℕ) ^ d < 2 ^ 4 := pow_lt_pow_right₀ (by decide) h
    norm_num at hsmall
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hdlarge) hqd
    have hbound : q * d ≤ 15 * 3 := Nat.mul_le_mul (by omega) (by omega)
    omega
  refine hl ⟨d, q, 2 ^ d - 1, 1, hd, hq.one_lt,
    hdecomp.trans (Nat.mul_comm q d), ?_, ?_, ?_⟩
  · rw [mul_one]
    omega
  · apply (orderOf_eq_iff hdpos).mpr
    refine ⟨(pow_iff d (2 ^ d - 1)).mp (dvd_refl _), ?_⟩
    intro k hkd hk hpow
    have hklarge : 1 < (2 : ℕ) ^ k := one_lt_pow₀ (by decide) hk.ne'
    have hdiv := (pow_iff k (2 ^ d - 1)).mpr hpow
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hklarge) hdiv
    have hlt : (2 : ℕ) ^ k < 2 ^ d := pow_lt_pow_right₀ (by decide) hkd
    omega
  · intro p hp hpq
    have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    subst p
    exact ⟨hqd, hq.not_dvd_one⟩

open Polynomial Finset

/-- A nonzero quotient would have a leading coefficient detected by the
functional attached to its degree. -/
lemma sparse_linear_exact {n a b c : ℕ} {f : (ZMod 2)[X]}
    (hf : f = X^n + X^a + X^b + X^c + 1) (hdeg : f.natDegree = n)
    (test : ∀ z : ZMod 2, ∀ j : ℕ, j+2 ≤ n → ∃ v : ℕ → ZMod 2,
      (∀ i, i < n → v (2*i) = z * v i) ∧ ∀ k, k ≤ j →
        v (k+n) + v (k+a) + v (k+b) + v (k+c) + v k = if k=j then 1 else 0)
    (h : (ZMod 2)[X]) (hh : h.natDegree < n) (z : ZMod 2)
    (hd : f ∣ h^2 - C z * h) : h^2 = C z * h := by
  obtain ⟨q, hq⟩ := hd
  by_contra hne
  have hnz : f * q ≠ 0 := by
    rw [← hq]
    exact sub_ne_zero.mpr hne
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hnz
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hnz
  have hbound : q.natDegree + 2 ≤ n := by
    have hu := natDegree_sub_le (h^2) (C z * h)
    rw [hq, natDegree_mul hf0 hq0, hdeg, natDegree_pow] at hu
    have hsmall := natDegree_C_mul_le z h
    omega
  obtain ⟨v, hv, he⟩ := test z q.natDegree hbound
  let L : (ZMod 2)[X] →+ ZMod 2 :=
    { toFun := fun r => r.sum (fun i t => t * v i)
      map_zero' := Polynomial.sum_zero_index _
      map_add' := fun r s => Polynomial.sum_add_index r s (fun i t => t * v i)
        (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _) }
  have hL (i : ℕ) (t : ZMod 2) : L (C t * X^i) = t * v i := by
    rw [C_mul_X_pow_eq_monomial]
    exact Polynomial.sum_monomial_index (n := i) t (fun k r => r * v k) (zero_mul _)
  have hsquare : L (h^2) = L (C z * h) := by
    conv_lhs => rw [h.as_sum_range_C_mul_X_pow, sum_pow_char, map_sum]
    conv_rhs => rw [h.as_sum_range_C_mul_X_pow, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have him := Finset.mem_range.mp hi
    rw [mul_pow, ← pow_mul, Nat.mul_comm i 2, ← map_pow, ZMod.pow_card,
      ← mul_assoc, ← map_mul, hL, hL, hv i (by omega)]
    ring
  have hrow (k : ℕ) (hk : k ≤ q.natDegree) (t : ZMod 2) :
      L ((C t * X^k) * f) = if k = q.natDegree then t else 0 := by
    simp only [hf, mul_add, mul_one, mul_assoc, ← pow_add, map_add, hL]
    rw [← mul_add, ← mul_add, ← mul_add, ← mul_add, he k hk, mul_ite, mul_one, mul_zero]
  have hzero : L (q * f) = 0 := by
    rw [mul_comm, ← hq, map_sub, hsquare, sub_self]
  apply (leadingCoeff_ne_zero.mpr hq0)
  calc
    q.leadingCoeff = ∑ k ∈ range (q.natDegree+1),
        (if k = q.natDegree then q.coeff k else 0) := by simp
    _ = ∑ k ∈ range (q.natDegree+1), L ((C (q.coeff k) * X^k) * f) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hlt := Finset.mem_range.mp hk
      exact (hrow k (by omega) (q.coeff k)).symm
    _ = L ((∑ k ∈ range (q.natDegree+1), C (q.coeff k) * X^k) * f) := by
      rw [Finset.sum_mul, map_sum]
    _ = L (q * f) := congrArg (fun r => L (r * f)) q.as_sum_range_C_mul_X_pow.symm
    _ = 0 := hzero

/-- In a nontrivial factorization, an irreducible factor either divides
its cofactor or is coprime to it. These produce a square-zero class and
an idempotent class, respectively. -/
lemma irreducible_of_sparse_linear_exact (f : (ZMod 2)[X]) (hf : 0 < f.natDegree)
    (exactness : ∀ h : (ZMod 2)[X], h.natDegree < f.natDegree → ∀ z : ZMod 2,
      f ∣ h^2 - C z * h → h^2 = C z * h) : Irreducible f := by
  obtain ⟨g, hg, h, hprod⟩ := Polynomial.exists_irreducible_of_natDegree_pos hf
  by_cases hunit : IsUnit h
  · rw [hprod]
    exact (irreducible_mul_isUnit hunit).mpr hg
  have hh : h ≠ 0 := by
    intro hz
    simp [hprod, hz] at hf
  have hdegree : f.natDegree = g.natDegree + h.natDegree := by
    rw [hprod, natDegree_mul hg.ne_zero hh]
  have hdeg : h.natDegree ≠ 0 := by
    intro hz
    have he := eq_C_of_natDegree_eq_zero hz
    have hc : h.coeff 0 ≠ 0 := by
      intro hzero
      apply hh
      simpa only [hzero, map_zero] using he
    apply hunit
    rw [he]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  exfalso
  rcases hg.isCoprime_or_dvd h with hcop | hdvd
  · obtain ⟨r, s, hbez⟩ := hcop
    let t := (r % h) * g
    have ht : t.natDegree < f.natDegree := by
      have hmod := Polynomial.natDegree_mod_lt r hdeg
      have hle : t.natDegree ≤ (r % h).natDegree + g.natDegree := natDegree_mul_le
      omega
    have hgt : g ∣ t := dvd_mul_left _ _
    have hht : h ∣ t - 1 := by
      refine ⟨-(r/h)*g - s, ?_⟩
      dsimp only [t]
      rw [EuclideanDomain.mod_eq_sub_mul_div, ← hbez]
      ring
    have htest : f ∣ t^2 - C (1 : ZMod 2) * t := by
      rw [hprod, map_one, one_mul, sq, ← mul_sub_one]
      exact mul_dvd_mul hgt hht
    have he := exactness t ht 1 htest
    rw [map_one, one_mul] at he
    have hz : t * (t - 1) = 0 := by rw [mul_sub, mul_one, ← sq, he, sub_self]
    rcases mul_eq_zero.mp hz with ht0 | ht1
    · rw [ht0, zero_sub, dvd_neg] at hht
      exact hunit (isUnit_iff_dvd_one.mpr hht)
    · rw [sub_eq_zero.mp ht1] at hgt
      exact hg.not_isUnit (isUnit_iff_dvd_one.mpr hgt)
  · have ht : h.natDegree < f.natDegree := by
      have hp := hg.natDegree_pos
      omega
    have htest : f ∣ h^2 - C (0 : ZMod 2) * h := by
      rw [hprod, map_zero, zero_mul, sub_zero, sq]
      exact mul_dvd_mul hdvd (dvd_refl _)
    have he := exactness h ht 0 htest
    rw [map_zero, zero_mul] at he
    exact (pow_ne_zero 2 hh) he

theorem sparse_linear_irreducible (n a b c : ℕ) (hc : 0 < c) (hcb : c < b)
    (hba : b < a) (han : a < n)
    (test : ∀ z : ZMod 2, ∀ j : ℕ, j+2 ≤ n → ∃ v : ℕ → ZMod 2,
      (∀ i, i < n → v (2*i) = z * v i) ∧ ∀ k, k ≤ j →
        v (k+n) + v (k+a) + v (k+b) + v (k+c) + v k = if k=j then 1 else 0) :
    Irreducible (X^n + X^a + X^b + X^c + 1 : (ZMod 2)[X]) := by
  have hd := pentDegree hc hcb hba han
  have hp : 0 < (X^n + X^a + X^b + X^c + 1 : (ZMod 2)[X]).natDegree := by
    rw [hd]
    omega
  apply irreducible_of_sparse_linear_exact _ hp
  intro h hh z hdvd
  rw [hd] at hh
  exact sparse_linear_exact (n := n) (a := a) (b := b) (c := c) rfl hd test h hh z hdvd

/-- Separate the j-th multiple of an irreducible polynomial from the
quadratic images and the other multiples. -/
lemma sparse_linear_separator (f : (ZMod 2)[X]) (hf : Irreducible f)
    (z : ZMod 2) (j : ℕ) :
    ∃ L : (ZMod 2)[X] →ₗ[ZMod 2] ZMod 2,
      (∀ h : (ZMod 2)[X], h.natDegree < f.natDegree → L (h^2) = z * L h) ∧
      ∀ k : ℕ, L (X^k * f) = if k = j then 1 else 0 := by
  have two (t : ZMod 2) : t = 0 ∨ t = 1 := by
    have e : t * (t - 1) = 0 := by
      rw [mul_sub_one, ← sq, ZMod.pow_card, sub_self]
    simpa only [mul_eq_zero, sub_eq_zero] using e
  let P : (ZMod 2)[X] → Prop := fun r =>
    ∃ h q : (ZMod 2)[X], h.natDegree < f.natDegree ∧ q.coeff j = 0 ∧
      r = h^2 - C z * h + q * f
  have hzero : P 0 := by
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · simpa only [natDegree_zero] using hf.natDegree_pos
    · simp
    · simp
  let S : Submodule (ZMod 2) (ZMod 2)[X] :=
    { carrier := {r | P r}
      zero_mem' := hzero
      add_mem' := by
        intro r s hr hs
        change P r at hr
        change P s at hs
        obtain ⟨h, q, hh, hq, er⟩ := hr
        obtain ⟨g, t, hg, ht, es⟩ := hs
        refine ⟨h+g, q+t, (natDegree_add_le h g).trans_lt (max_lt hh hg), ?_, ?_⟩
        · rw [coeff_add, hq, ht, zero_add]
        · rw [er, es, add_pow_char]
          ring
      smul_mem' := by
        intro a r hr
        rcases two a with ha | ha
        · rw [ha, zero_smul]
          exact hzero
        · rw [ha, one_smul]
          exact hr }
  have outside : X^j * f ∉ S := by
    intro hmem
    change P (X^j * f) at hmem
    obtain ⟨h, q, hh, hq, heq⟩ := hmem
    have he : h * (h - C z) = (X^j - q) * f := by
      calc
        _ = (h^2 - C z * h + q * f) - q * f := by ring
        _ = (X^j - q) * f := by rw [← heq, sub_mul]
    have hd : f ∣ h * (h - C z) := ⟨X^j - q, he.trans (mul_comm _ _)⟩
    have hz : h * (h - C z) = 0 := by
      rcases hf.prime.dvd_or_dvd hd with hd₁ | hd₂
      · rw [eq_zero_of_dvd_of_natDegree_lt hd₁ hh, zero_mul]
      · have hs : (h - C z).natDegree < f.natDegree := by
          apply (natDegree_sub_le h (C z)).trans_lt
          rw [natDegree_C]
          exact max_lt hh hf.natDegree_pos
        rw [eq_zero_of_dvd_of_natDegree_lt hd₂ hs, mul_zero]
    have hdiff := (mul_eq_zero.mp (he.symm.trans hz)).resolve_right hf.ne_zero
    have hc := congrArg (fun r : (ZMod 2)[X] => r.coeff j) (sub_eq_zero.mp hdiff)
    change (X^j : (ZMod 2)[X]).coeff j = q.coeff j at hc
    rw [coeff_X_pow_self, hq] at hc
    exact one_ne_zero hc
  obtain ⟨L, hL, hker⟩ := Submodule.exists_le_ker_of_notMem outside
  have vanishes (r : (ZMod 2)[X]) (hr : P r) : L r = 0 :=
    LinearMap.mem_ker.mp (hker (show r ∈ S from hr))
  refine ⟨L, ?_, ?_⟩
  · intro h hh
    have hvan : L (h^2 - C z * h) = 0 :=
      vanishes _ ⟨h, 0, hh, by simp, by simp⟩
    rw [map_sub, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul] at hvan
    exact sub_eq_zero.mp hvan
  · intro k
    by_cases hkj : k = j
    · subst k
      rw [if_pos rfl]
      exact (two _).resolve_left hL
    · rw [if_neg hkj]
      refine vanishes _ ⟨0, X^k, ?_, ?_, ?_⟩
      · simpa only [natDegree_zero] using hf.natDegree_pos
      · rw [coeff_X_pow, if_neg (Ne.symm hkj)]
      · simp

theorem sparse_linear_converse (n a b c : ℕ) (hc : 0 < c) (hcb : c < b)
    (hba : b < a) (han : a < n)
    (hf : Irreducible (X^n + X^a + X^b + X^c + 1 : (ZMod 2)[X])) :
    ∀ z : ZMod 2, ∀ j : ℕ, j+2 ≤ n → ∃ v : ℕ → ZMod 2,
      (∀ i, i < n → v (2*i) = z * v i) ∧ ∀ k, k ≤ j →
        v (k+n) + v (k+a) + v (k+b) + v (k+c) + v k = if k=j then 1 else 0 := by
  let f : (ZMod 2)[X] := X^n + X^a + X^b + X^c + 1
  have hdeg : n ≤ f.natDegree := (pentDegree hc hcb hba han).ge
  intro z j _
  obtain ⟨L, hL, hrow⟩ := sparse_linear_separator f hf z j
  refine ⟨fun i => L (X^i), ?_, ?_⟩
  · intro i hi
    have hlt : (X^i : (ZMod 2)[X]).natDegree < f.natDegree := by
      rw [natDegree_X_pow]
      exact hi.trans_le hdeg
    have he := hL (X^i) hlt
    rw [← pow_mul, Nat.mul_comm i 2] at he
    exact he
  · intro k _
    simpa only [f, mul_add, mul_one, ← pow_add, map_add] using hrow k

/-- Thus the triangular systems capture precisely the desired property. -/
theorem finite_test_iff (n a b c : ℕ) (hc : 0 < c) (hb : c < b)
    (ha : b < a) (hd : a < n) :
    Irreducible (X^n + X^a + X^b + X^c + 1 : (ZMod 2)[X]) ↔
      ∀ z : ZMod 2, ∀ j : ℕ, j+2 ≤ n → ∃ v : ℕ → ZMod 2,
        (∀ i, i < n → v (2*i) = z * v i) ∧ ∀ k, k ≤ j →
          v (k+n) + v (k+a) + v (k+b) + v (k+c) + v k = if k=j then 1 else 0 :=
  ⟨sparse_linear_converse n a b c hc hb ha hd, sparse_linear_irreducible n a b c hc hb ha hd⟩

theorem fromSeed {d : ℕ}
    (seed : ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < d ∧
      (X^d + X^a + X^b + X^c + 1 : (ZMod 2)[X]) ∣ cyclotomic (2^d-1) (ZMod 2)) :
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < 2^d-1 ∧
      Irreducible (X^(2^d-1) + X^a + X^b + X^c + 1 : (ZMod 2)[X]) := by
  obtain ⟨a,b,c,hc,hb,ha,hd,hf⟩ := seed
  have ho : ¬2 ∣ 2^d-1 := by
    have h2 : 2 ∣ 2^d := dvd_pow_self 2 (by omega)
    have hpos : 0 < 2^d := by positivity
    omega
  have hi := irreducible_of_cyc ho hf (pentDegree hc hb ha hd) (orderOf_two_pow_sub_one (by omega))
  exact ⟨2^a-1, 2^b-1, 2^c-1, Nat.sub_pos_of_lt (Nat.one_lt_two_pow hc.ne'),
    expStrict hb, expStrict ha, expStrict hd, linearizedPenta hc hb ha hd hi hf⟩

/-- All sixty outputs follow without any hypothesis about the other degrees. -/
theorem firstSixty (d : ℕ) (hl : 5 ≤ d) (hu : d ≤ 64) :
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < 2^d-1 ∧
      Irreducible (X^(2^d-1) + X^a + X^b + X^c + 1 : (ZMod 2)[X]) :=
  fromSeed (seeds d hl hu)

/-- When the output degree is prime, any irreducible input works. -/
theorem primeDescent {d : ℕ} (hp : (2^d-1).Prime)
    (seed : ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < d ∧
      Irreducible (X^d + X^a + X^b + X^c + 1 : (ZMod 2)[X])) :
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < 2^d-1 ∧
      Irreducible (X^(2^d-1) + X^a + X^b + X^c + 1 : (ZMod 2)[X]) := by
  obtain ⟨a,b,c,hc,hb,ha,hd,hi⟩ := seed
  apply fromSeed
  refine ⟨a,b,c,hc,hb,ha,hd, A344146MersenneLifts.seed_dvd_cyclotomic hp ?_ ?_ ?_⟩
  · simp [show d ≠ 0 by omega, show a ≠ 0 by omega, show b ≠ 0 by omega, hc.ne']
  · simp only [eval_add, eval_pow, eval_X, one_pow, eval_one]
    decide
  · have h := frobeniusPeriod hi
    rwa [pentDegree hc hb ha hd] at h

/-- Exponent descent for prime outputs and the finite initial range let
    the large seed question ignore all prime outputs with exponent above 5000. -/
theorem reduceDegrees (h1 : H1) (h2 : H2) (n : ℕ) (hn : 5000 < n)
    (hcop : Nat.Coprime n (2^n-1)) :
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
      Irreducible (X^n + X^a + X^b + X^c + 1 : (ZMod 2)[X]) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : ∃ d : ℕ, n = 2^d-1
    · obtain ⟨d,rfl⟩ := h
      by_cases hsmall : d ≤ 64
      · have hlo : 5 ≤ d := by
          by_contra! hlt
          have hlt' := expStrict hlt
          norm_num at hlt'
          omega
        exact firstSixty d hlo hsmall
      have hdcop := (coprimeMersenne (n := 2^d-1) (d := d) rfl).mp hcop
      by_cases hlarge : (2^d-1).Prime ∧ 5000 < d
      · apply primeDescent hlarge.1
        have hlt : d < 2^d-1 := by
          have hld := Nat.lt_two_pow_self (n := d-1)
          have hde : d = d-1+1 := by omega
          have he : 2^d = 2^(d-1)*2 := by
            conv_lhs => rw [hde, pow_succ]
          omega
        exact ih d hlt hlarge.2 hdcop
      apply fromSeed
      exact h1 d (by omega) hdcop (fun hp => le_of_not_gt (fun hl => hlarge ⟨hp,hl⟩))
    obtain ⟨a,b,c,hc,hb,ha,hd,ht⟩ := h2 n hn hcop h
    exact ⟨a,b,c,hc,hb,ha,hd,(finite_test_iff n a b c hc hb ha hd).mpr ht⟩

theorem main : H1 → H2 → OMA.R_oeis_a344146_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n _ hn hl
  exact reduceDegrees h1 h2 n hn.1 (residual_coprime n hn.1 hl)

end OMA.R_oeis_a344146_R1_H2_R1_H1_R1_H2_R2
