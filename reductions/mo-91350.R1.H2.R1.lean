import OMAReductions.R_mo_91350_R1
import Mathlib

/-!
# Detecting a failed Wagstaff return at a repeated prime

Source: https://mathoverflow.net/questions/91350
Source: https://github.com/lefttosolve2/open-math-agents/pull/114900
Credit: @jdehorty, Number Rosette framework https://doi.org/10.5281/zenodo.24490947

The question is by pedja. Zander gave the doubled trace, and Tony Reix gave
the necessary direction. @JeremyDevs formalized the question and @KoaOkano
proved the upstream reduction. We use its paired-root representation. The
prime-power argument adapts the root-tracking method of @jdehorty's A322906
proof (https://github.com/lefttosolve2/open-math-agents/pull/344733).
Fibonacci prime-power divisibility is classical, see Lengyel, The order of
the Fibonacci and Lucas numbers, Fibonacci Quarterly 33 (1995), 234-239.

The Number Rosette keeps the two inverse labels separate. Their full
period at a prime power must return without gaining a factor q. Conversely
a Fibonacci multiple makes a first-level return persist, with the same
choice of label. The cofactor then selects two shorter Lucas indices.
The index for an exchange is forced above 96 by a second orbit built
from a square root of 2. Removing gcd(W,L_p) either gives a failing
prime power outright or leaves a coprime, exponentially large cofactor.
The two remaining obligations involve this cofactor only. Their joint
equivalence to the open step is proved in reduction_iff.
-/

namespace OMA.R_mo_91350_R1_H2_R1

/-- Squaring inverse labels unfolds the integer trace from the site. -/
theorem pair_trace {R : Type} [CommRing R] (D : ℕ → ℤ) (D0 : D 0 = 3)
    (Ds : ∀ i, D (i + 1) = D i ^ 2 - 2)
    {u v : R} (sum : u+v=3) (prod : u*v=1) (n : ℕ) :
    (D n : R) = u^(2^n) + v^(2^n) := by
  induction n with
  | zero => simp [D0, sum]
  | succ n ih =>
    have h : u^(2^n) * v^(2^n) = 1 := by rw [← mul_pow, prod, one_pow]
    rw [Ds,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,ih,pow_succ (2:ℕ) n,pow_mul,pow_mul]
    linear_combination 2 * h

/-- In the residue ring modulo a prime power, an element nonzero modulo
the prime is a unit. -/
theorem lift_unit {q k : ℕ} (pr : q.Prime) (hk : 0 < k)
    (x : ZMod (q^k)) (f : ZMod (q^k) →+* ZMod q) (h : f x ≠ 0) : IsUnit x := by
  let : NeZero (q^k) := ⟨pow_ne_zero _ pr.ne_zero⟩
  have e := ZMod.natCast_zmod_val x
  have h' : ¬ q ∣ x.val := by
    intro hn
    apply h
    conv_lhs => rw [← e]
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hn
  simpa only [e] using (ZMod.isUnit_natCast_iff_not_dvd_pow pr hk).mpr h'

theorem local_sign {q k : ℕ} (pr : q.Prime) (hk : 0 < k)
    {u v : ZMod (q^k)} (prod : u*v = 1) (distinct : IsUnit (u-v))
    (n : ℕ) (ret : u^(2^n) + v^(2^n) = u+v) :
    u^(2^n) = u ∨ u^(2^n) = v := by
  let : Fact q.Prime := ⟨pr⟩
  let f := ZMod.castHom (show q ∣ q^k from dvd_pow_self _ hk.ne') (ZMod q)
  have inv : u^(2^n) * v^(2^n) = 1 := by rw [← mul_pow, prod, one_pow]
  have zero : (u^(2^n)-u)*(u^(2^n)-v) = 0 := by
    linear_combination u^(2^n) * ret + prod - inv
  by_cases hn : f (u^(2^n)-u) = 0
  · have diff : f (u^(2^n)-v) ≠ 0 := by
      rw [show u^(2^n)-v = u^(2^n)-u+(u-v) by ring, map_add, hn, zero_add]
      exact (distinct.map f).ne_zero
    have un := lift_unit pr hk _ f diff
    left
    apply sub_eq_zero.mp
    exact un.mul_right_cancel (zero.trans (zero_mul _).symm)
  · have un := lift_unit pr hk _ f hn
    right
    apply sub_eq_zero.mp
    exact un.mul_left_cancel (zero.trans (mul_zero _).symm)

/-- An exponent not divisible by q can only see the q-free part
of the unit group size. -/
theorem strip {q k d : ℕ} (pr : q.Prime) (hk : 0 < k)
    {u : ZMod (q^k)} (unit : IsUnit u) (hd : ¬ q ∣ d) (he : u^d=1) :
    u^(q-1) = 1 := by
  have euler : u^(Nat.totient (q^k))=1 := by
    simpa only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] using
      congrArg (fun x : (ZMod (q^k))ˣ => x.val) (ZMod.pow_totient unit.unit)
  rw [Nat.totient_prime_pow pr hk] at euler
  have cop : (orderOf u).Coprime (q^(k-1)) :=
    ((pr.coprime_iff_not_dvd.mpr hd).symm.of_dvd_left
      (orderOf_dvd_of_pow_eq_one he)).pow_right _
  exact orderOf_dvd_iff_pow_eq_one.mp
    (cop.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one euler))

/-- For h=2^(p-1), a return of either trace forces the entire prime
power to keep the return length from the prime field. -/
theorem no_growth {q k n : ℕ} (pr : q.Prime) (hq : 3 < q) (hk : 0 < k)
    (div : q ∣ 2^(n+1)+1)
    {u v : ZMod (q^k)} (prod : u*v=1) (distinct : IsUnit (u-v))
    (ret : u^(2^n) + v^(2^n) = u+v) : u^(q-1) = 1 := by
  have pos : 0 < (2:ℕ)^n := by positivity
  have hu := isUnit_iff_exists_inv.mpr ⟨v,prod⟩
  rw [pow_succ] at div
  rcases local_sign pr hk prod distinct n ret with h|h
  · have hd : ¬ q ∣ 2^n-1 := by
      intro hdiv
      have sub := Nat.dvd_sub div (dvd_mul_of_dvd_left hdiv 2)
      rw [show 2^n*2+1-(2^n-1)*2=3 by omega] at sub
      have := Nat.le_of_dvd (by decide : 0 < 3) sub
      omega
    apply strip pr hk hu hd
    apply hu.mul_right_cancel
    rw [← pow_succ, Nat.sub_add_cancel pos, h, one_mul]
  · have hd : ¬ q ∣ 2^n+1 := by
      intro hdiv
      have sub := Nat.dvd_sub (dvd_mul_of_dvd_left hdiv 2) div
      rw [show (2^n+1)*2-(2^n*2+1)=1 by omega] at sub
      have := Nat.le_of_dvd (by decide : 0 < 1) sub
      omega
    apply strip pr hk hu hd
    rw [pow_succ',h,prod]

/-- In the same ring, the base two must also return by q−1 whenever
the prime exponent p is smaller than q. -/
theorem base_two {q k p : ℕ} (pr : q.Prime) (hq : 2 < q) (hk : 0 < k)
    (hp : 0 < p) (hpq : p < q) (div : q^k ∣ 2^p+1) :
    (2 : ZMod (q^k)) ^ (q-1) = 1 := by
  have hn := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at hn
  have hpw : (2 : ZMod (q^k))^p = -1 := eq_neg_of_add_eq_zero_left hn
  have hh : (2 : ZMod (q^k))^(p*2) = 1 := by rw [pow_mul,hpw]; ring
  have un : IsUnit (2 : ZMod (q^k)) := by
    simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow pr hk).mpr
        (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hq)
  apply strip pr hk un _ hh
  exact fun h => (pr.dvd_mul.mp h).elim (Nat.not_dvd_of_pos_of_lt hp hpq)
    (Nat.not_dvd_of_pos_of_lt (by decide) hq)

/-- The same two roots read both Fibonacci and Lucas numbers. -/
theorem fib_expansion {R : Type} [CommRing R] {a : R}
    (aa : a^2=a+1) (j : ℕ) :
    a^j = (Nat.fib (j+1) : R) + (Nat.fib j : R) * (a-1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,ih, show j.succ + 1 = j+2 by rfl, Nat.fib_add_two, Nat.cast_add]
    linear_combination (Nat.fib j : R) * aa

theorem root_facts {R : Type} [CommRing R] {a b : R} (s : a+b=1) (t : a*b= -1) :
    a^2=a+1 ∧ b^2=b+1 ∧ a^2+b^2=3 ∧ a^2*b^2=1 ∧ a^2-b^2=a-b := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination a*s - t
  · linear_combination b*s - t
  · linear_combination (a+b+1)*s - 2*t
  · rw [← mul_pow,t]; ring
  · linear_combination (a-b)*s

/-- Over a split prime-power ring the Fibonacci condition is precisely
the return of either squared label at q-1. -/
theorem fib_iff_return {m j : ℕ} {a b : ZMod m} (s : a+b=1)
    (t : a*b= -1) (unit : IsUnit (a-b)) (even : Even j) :
    m ∣ Nat.fib j ↔ (a^2)^j=1 := by
  obtain ⟨aa,bb,_,_,_⟩ := root_facts s t
  have g : (Nat.fib j : ZMod m)*(a-b) = a^j-b^j := by
    rw [fib_expansion aa j, fib_expansion bb j];ring
  have h : a^j*b^j = 1 := by rw [← mul_pow,t,even.neg_one_pow]
  have au : IsUnit (a^j) := isUnit_iff_exists_inv.mpr ⟨_,h⟩
  rw [← ZMod.natCast_eq_zero_iff, ← pow_mul, mul_comm 2, pow_mul, sq]
  constructor
  · intro h0
    rw [h0,zero_mul] at g
    exact (congrArg (fun x => a^j*x) (sub_eq_zero.mp g.symm)).trans h
  · intro h1
    have eq := au.mul_left_cancel (h1.trans h.symm)
    exact unit.mul_right_cancel (by rw [g,eq,sub_self,zero_mul])

/-- For an odd index, the Lucas condition is the same return.
We write L_m = 2 F_(m+1) - F_m without introducing a new sequence. -/
theorem lucas_iff_return {m j : ℕ} {a b : ZMod m} (s : a+b=1)
    (t : a*b= -1) (odd : Odd j) :
    m ∣ 2 * Nat.fib (j+1) - Nat.fib j ↔ (a^2)^j=1 := by
  obtain ⟨aa,bb,_,_,_⟩ := root_facts s t
  have g : (↑(2 * Nat.fib (j+1) - Nat.fib j) : ZMod m) = a^j+b^j := by
    have le : Nat.fib j ≤ 2 * Nat.fib (j+1) := by have := Nat.fib_le_fib_succ (n := j); omega
    rw [Nat.cast_sub le, Nat.cast_mul, Nat.cast_ofNat, fib_expansion aa j, fib_expansion bb j]
    linear_combination -(Nat.fib j : ZMod m)*s
  have h : a^j*b^j = -1 := by rw [← mul_pow,t,odd.neg_one_pow]
  have au : IsUnit (a^j) := isUnit_iff_exists_inv.mpr ⟨-b^j,by rw [mul_neg,h,neg_neg]⟩
  rw [← ZMod.natCast_eq_zero_iff,g,← pow_mul, mul_comm 2, pow_mul,sq]
  constructor
  · intro zero
    linear_combination a^j*zero - h
  · intro one
    apply au.mul_left_cancel
    rw [mul_add,one,h,mul_zero,add_neg_cancel]

/-- A simple root of X²-5 in the residue field lifts to every power.
Newton's correction squares the error up to a unit. -/
theorem split_roots {q k : ℕ} (pr : q.Prime) (hk : 0 < k) (hq : 5 < q)
    (split : IsSquare (5 : ZMod q)) :
    ∃ a b : ZMod (q^k), a+b=1 ∧ a*b= -1 ∧ IsUnit (a-b) := by
  let : NeZero (q^k) := ⟨pow_ne_zero _ pr.ne_zero⟩
  let : Fact q.Prime := ⟨pr⟩
  let f := ZMod.castHom (show q ∣ q^k from dvd_pow_self _ hk.ne') (ZMod q)
  have h2 : IsUnit (2 : ZMod (q^k)) := by
    simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow pr hk).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < q))
  have h5 : IsUnit (5 : ZMod (q^k)) := by
    simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow pr hk).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) hq)
  have lift (j : ℕ) (x : ZMod (q^k)) (h : f (x^2-5)=0) (nil : (x^2-5)^j=0) :
      ∃ y : ZMod (q^k), y^2=5 := by
    induction j generalizing x with
    | zero =>
      rw [pow_zero] at nil
      have bad := congrArg f nil
      rw [map_one,map_zero] at bad
      exact (one_ne_zero bad).elim
    | succ j ih =>
      by_cases hj : j = 0
      · subst j
        rw [pow_one] at nil
        exact ⟨x,sub_eq_zero.mp nil⟩
      have ux : IsUnit x := by
        apply lift_unit pr hk x f
        intro z
        rw [map_sub,map_pow,z,zero_pow (by decide : 2 ≠ 0),zero_sub] at h
        exact (h5.map f).ne_zero (neg_eq_zero.mp h)
      obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp (h2.mul ux)
      let y := x-(x^2-5)*r
      have err : y^2-5=(x^2-5)^2*r^2 := by
        dsimp [y]
        linear_combination -(x^2-5)*hr
      apply ih y
      · rw [err,map_mul,map_pow,h,zero_pow (by decide : 2 ≠ 0),zero_mul]
      · rw [err,mul_pow,← pow_mul,show 2*j=(j+1)+(j-1) by omega,pow_add,nil,zero_mul,zero_mul]
  obtain ⟨z,hz⟩ := split
  let x : ZMod (q^k) := ↑z.val
  have x0 : f (x^2-5) = 0 := by
    dsimp [x]
    rw [map_sub,map_pow,map_natCast,ZMod.natCast_zmod_val,map_ofNat,sq,← hz,sub_self]
  have nil : (x^2-5)^k=0 := by
    let e := x^2-5
    have hval := ZMod.natCast_zmod_val e
    have dv : q ∣ e.val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [← map_natCast f,hval];exact x0
    change e^k=0
    rw [← hval,← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow_of_dvd dv _
  obtain ⟨y,hy⟩ := lift k x x0 nil
  obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp h2
  refine ⟨r*(1+y),r*(1-y),?_,?_,?_⟩
  · linear_combination hr
  · calc
      _ = r^2*(1-y^2) := by ring
      _ = -(2*r)^2 := by rw [hy];ring
      _ = -1 := by rw [hr,one_pow]
  · rw [show r*(1+y)-r*(1-y)=y by linear_combination y*hr]
    rw [← hy,sq] at h5
    exact isUnit_of_mul_isUnit_left h5

/-- Two (q-1)st roots that agree modulo q agree at every available level.
The geometric sum is q-1 modulo q. -/
theorem return_unique {q k : ℕ} (pr : q.Prime) (hk : 0 < k)
    (f : ZMod (q^k) →+* ZMod q) (x : ZMod (q^k))
    (hx : x^(q-1)=1) (red : f x = 1) : x=1 := by
  have unit : IsUnit (∑ i ∈ Finset.range (q-1), x^i) := by
    apply lift_unit pr hk _ f
    simp only [map_sum,map_pow,red,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by have := pr.two_le; omega) (by have := pr.two_le; omega)
  apply sub_eq_zero.mp
  apply unit.mul_left_cancel
  rw [geom_sum_mul,hx,sub_self,mul_zero]

/-- Forgetting the order of the two labels loses no more than the
choice between the two odd exponents. -/
theorem trace_iff_either {q k n : ℕ} (pr : q.Prime) (hk : 0 < k)
    (D : ℕ → ℤ) (D0 : D 0 = 3) (Ds : ∀ i, D (i+1) = D i ^ 2 - 2)
    {u v : ZMod (q^k)} (sum : u+v=3) (prod : u*v=1) (unit : IsUnit (u-v)) :
    (D n : ZMod (q^k)) = 3 ↔ u^(2^n-1) = 1 ∨ u^(2^n+1) = 1 := by
  have hu : IsUnit u := isUnit_iff_exists_inv.mpr ⟨_,prod⟩
  have hv : IsUnit v := isUnit_iff_exists_inv.mpr ⟨_,mul_comm _ _ |>.trans prod⟩
  have pos : 0 < (2:ℕ)^n := by positivity
  rw [pair_trace D D0 Ds sum prod, ← sum]
  constructor
  · intro pass
    rcases local_sign pr hk prod unit n pass with h|h
    · left
      apply hu.mul_right_cancel
      rw [← pow_succ,Nat.sub_add_cancel pos,h,one_mul]
    · right
      rw [pow_succ',h,prod]
  · intro h
    have e : u^(2^n)*v^(2^n)=1 := by rw [← mul_pow,prod,one_pow]
    rcases h with h|h
    · have eq : u^(2^n)=u := by
        calc
          u^(2^n) = u^((2^n-1)+1) := by rw [Nat.sub_add_cancel pos]
          _ = u := by rw [pow_succ,h,one_mul]
      rw [eq] at e ⊢
      rw [hu.mul_left_cancel (e.trans prod.symm)]
    · rw [pow_succ'] at h
      have eq := hu.mul_left_cancel (h.trans prod.symm)
      rw [eq] at e ⊢
      rw [hv.mul_left_cancel (e.trans ((mul_comm _ _).trans prod).symm),add_comm]

/-- Over every local factor, the only loss between a return modulo q
and a return modulo q^k is measured by the integer F_(q-1).
Here only q, not its kth power, must divide 2^(n+1)+1. -/
theorem exact_lift {q k n : ℕ} (pr : q.Prime) (hk : 0 < k) (hq : 5 < q)
    (div : q ∣ 2^(n+1)+1) (split : IsSquare (5 : ZMod q))
    (D : ℕ → ℤ) (D0 : D 0 = 3) (Ds : ∀ i, D (i+1) = D i ^ 2 - 2) :
    (D n : ZMod (q^k)) = 3 ↔ (D n : ZMod q) = 3 ∧ q^k ∣ Nat.fib (q-1) := by
  let f := ZMod.castHom (show q ∣ q^k from dvd_pow_self _ hk.ne') (ZMod q)
  obtain ⟨a,b,s,t,un⟩ := split_roots pr hk hq split
  obtain ⟨_,_,sum,prod,diff⟩ := root_facts s t
  have unit : IsUnit (a^2-b^2) := diff.symm ▸ un
  have even : Even (q-1) := Nat.even_iff.mpr (by have := pr.eq_two_or_odd;omega)
  rw [fib_iff_return s t un even]
  constructor
  · intro pass
    refine ⟨?_, no_growth pr (by omega) hk div prod unit ?_⟩
    · have h := congrArg f pass
      rwa [map_intCast,map_ofNat] at h
    · rw [← pair_trace D D0 Ds sum prod,pass,sum]
  · rintro ⟨pass,ret⟩
    have primeLevel := @trace_iff_either q 1 n pr (by decide) D D0 Ds
    rw [pow_one] at primeLevel
    have test := @primeLevel (f (a^2)) (f (b^2)) (by rw [← map_add,sum,map_ofNat])
      (by rw [← map_mul,prod,map_one]) (by rw [← map_sub];exact unit.map f)
    have lift (j : ℕ) (h : f (a^2)^j=1) : (a^2)^j=1 := by
      apply return_unique pr hk f
      · rw [← pow_mul,mul_comm j,pow_mul,ret,one_pow]
      · rw [map_pow,h]
    exact (trace_iff_either pr hk D D0 Ds sum prod unit).mpr
      ((test.mp pass).imp (lift _) (lift _))

theorem half_period {q d : ℕ} (oddq : Odd q) (oddd : Odd d)
    {R : Type} [CommRing R] {x : R} (hq : x^(q-1)=1) (hd : x^d=1) :
    x^(Nat.gcd ((q-1)/2) d)=1 := by
  have h := orderOf_dvd_of_pow_eq_one hd
  have c := oddd.coprime_two_right.of_dvd_left h
  have e := orderOf_dvd_of_pow_eq_one hq
  rw [show q-1=2*((q-1)/2) by have := Nat.odd_iff.mp oddq;omega] at e
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd (c.dvd_of_dvd_mul_left e) h)

/-- The full local test is also equivalent to just two Lucas divisibilities
at indices bounded by half the size of the residue group. -/
theorem local_lucas {q k n : ℕ} (pr : q.Prime) (hk : 0 < k) (hq : 5 < q) (hn : 0 < n)
    (div : q ∣ 2^(n+1)+1) (split : IsSquare (5 : ZMod q))
    (D : ℕ → ℤ) (D0 : D 0 = 3) (Ds : ∀ i, D (i+1) = D i ^ 2 - 2) :
    let g := Nat.gcd ((q-1)/2) (2^n-1)
    let j := Nat.gcd ((q-1)/2) (2^n+1)
    (D n : ZMod (q^k)) = 3 ↔
      q^k ∣ 2*Nat.fib (g+1)-Nat.fib g ∨ q^k ∣ 2*Nat.fib (j+1)-Nat.fib j := by
  intro g j
  obtain ⟨a,b,s,t,un⟩ := split_roots pr hk hq split
  obtain ⟨_,_,sum,prod,diff⟩ := root_facts s t
  have unit : IsUnit (a^2-b^2) := diff.symm ▸ un
  have oq := pr.odd_of_ne_two (by omega)
  have e2 := dvd_pow_self (2:ℕ) hn.ne'
  have E : 2^n % 2 = 0 := Nat.mod_eq_zero_of_dvd e2
  have pos : 0 < (2:ℕ)^n := by positivity
  have om : Odd (2^n-1) := Nat.odd_iff.mpr (by omega)
  have op : Odd (2^n+1) := Nat.odd_iff.mpr (by omega)
  have gm : g ∣ 2^n-1 := Nat.gcd_dvd_right _ _
  have jp : j ∣ 2^n+1 := Nat.gcd_dvd_right _ _
  have og := (om.coprime_two_right.of_dvd_left gm).odd_of_right
  have oj := (op.coprime_two_right.of_dvd_left jp).odd_of_right
  rw [lucas_iff_return s t og,lucas_iff_return s t oj]
  have test := trace_iff_either (n:=n) pr hk D D0 Ds sum prod unit
  constructor
  · intro pass
    have period := no_growth (u:=a^2) pr (by omega) hk div prod unit
      (by rw [← pair_trace D D0 Ds sum prod,pass,sum])
    exact (test.mp pass).imp (half_period oq om period) (half_period oq op period)
  · intro h
    apply test.mpr
    exact h.imp (fun hg => orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_pow_eq_one hg).trans gm)) (fun hj => orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_pow_eq_one hj).trans jp))

/-- The possible residues of 2^p + 1 modulo 9 exclude the spurious
prime 3 introduced on clearing the denominator. -/
theorem wag_data {p : ℕ} (pp : p.Prime) (hp4 : p%4=1) :
    5 ≤ p ∧ 3*((2^p+1)/3)=2^p+1 ∧ ((2^p+1)/3)%2=1 ∧ ¬ 3 ∣ (2^p+1)/3 := by
  have hp : 5 ≤ p := by have := pp.two_le;omega
  have np : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h;omega
  have t : (2:ℕ)^(6*(p/6))%9=1 := by
    rw [pow_mul,Nat.pow_mod,show (2:ℕ)^6%9=1 by decide,one_pow];decide
  have h : (2^p+1)%9=3 ∨ (2^p+1)%9=6 := by
    rcases (show p=6*(p/6)+1 ∨ p=6*(p/6)+5 by omega) with e|e
    · left
      have hpow : 2^p=2^(6*(p/6))*2^1 := by rw [← pow_add,← e]
      rw [hpow,Nat.add_mod,Nat.mul_mod,t];decide
    · right
      have hpow : 2^p=2^(6*(p/6))*2^5 := by rw [← pow_add,← e]
      rw [hpow,Nat.add_mod,Nat.mul_mod,t];decide
  have he : 2 ∣ 2^p := dvd_pow_self _ pp.ne_zero
  omega

theorem fermat_diff {p : ℕ} (pp : p.Prime) (hp : 5 ≤ p) : p ∣ 2^(p-1)-1 := by
  have : Fact p.Prime := ⟨pp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have pos : 0 < (2:ℕ)^(p-1) := by positivity
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub pos,Nat.cast_pow,Nat.cast_two,Nat.cast_one]
  exact sub_eq_zero.mpr (ZMod.pow_card_sub_one_eq_one h2)

/-- For every factor q, the label -2 has order exactly p.
The half order of the multiplicative group is a multiple of p. -/
theorem factor_data {p q W : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (hp4 : p%4=1) (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (pr : q.Prime) (div : q ∣ W) :
    5 < q ∧ p < q ∧ q ∣ 2^p+1 ∧ p ∣ (q-1)/2 ∧ q%2=1 := by
  have : Fact q.Prime := ⟨pr⟩
  have : Fact p.Prime := ⟨pp⟩
  have q2 : q ≠ 2 := by intro e;subst q;omega
  have q3 : q ≠ 3 := by intro e;subst q;exact hw3 div
  have lo : 3 < q := by have := pr.two_le;omega
  have qo : q%2=1 := (pr.eq_two_or_odd).resolve_left q2
  have dv : q ∣ 2^p+1 := hw ▸ dvd_mul_of_dvd_right div 3
  have h : (2:ZMod q)^p = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    push_cast at z
    exact eq_neg_of_add_eq_zero_left z
  have n3 : (3:ZMod q) ≠ 0 := by
    have := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) lo
    simpa only [← ZMod.natCast_eq_zero_iff, Nat.cast_ofNat] using this
  have pow : (-2:ZMod q)^p=1 := by
    rw [show (-2:ZMod q) = (-1)*2 by ring,mul_pow,
      (Nat.odd_iff.mpr (show p%2=1 by omega)).neg_one_pow,h]
    ring
  have neq : (-2:ZMod q) ≠ 1 := fun e => n3 (by linear_combination -e)
  have nz : (-2:ZMod q) ≠ 0 := by
    intro e
    rw [e,zero_pow pp.ne_zero] at pow
    exact zero_ne_one pow
  have ord := orderOf_eq_prime pow neq
  have pd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [ord] at pd
  have lt := Nat.le_of_dvd (by omega : 0 < q-1) pd
  refine ⟨by omega,by omega,dv,?_,qo⟩
  apply (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega : p%2=1))).dvd_of_dvd_mul_left
  rwa [show 2*((q-1)/2)=q-1 by omega]

/-- Coordinates on two residue classes. In q=1+2pt and W/q=1+2ps,
the two gcds become p gcd(t,3s) and gcd(t,3ps+2). -/
theorem cofactor_indices {p q W : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (hw : 3*W=2^p+1) (hw2 : W%2=1) (_pr : q.Prime) (div : q ∣ W)
    (mult : p ∣ (q-1)/2) (qo : q%2=1) :
    let t := ((q-1)/2)/p
    let s := ((W/q-1)/2)/p
    q=2*p*t+1 ∧ W/q=2*p*s+1 ∧
    Nat.gcd ((q-1)/2) (2^(p-1)-1) = p * Nat.gcd t (3*s) ∧
    Nat.gcd ((q-1)/2) (2^(p-1)+1) = Nat.gcd t (3*p*s+2) := by
  intro t s
  let R := W/q
  let m := (q-1)/2
  let r := (R-1)/2
  have qr : q*R=W := Nat.mul_div_cancel' div
  have orr : R%2=1 := by
    have h := congrArg (fun x : ℕ => x%2) qr
    change (q*R)%2 = W%2 at h
    rw [Nat.mul_mod,qo,one_mul,Nat.mod_mod,hw2] at h
    exact h
  have eq : q=2*m+1 := by dsimp [m];omega
  have er : R=2*r+1 := by
    have h := Nat.mod_add_div R 2
    rw [orr] at h
    obtain ⟨u,e⟩ := Nat.odd_iff.mpr orr
    change R=2*((R-1)/2)+1
    omega
  have e : 2^(p-1)-1=3*r+m*(3*R) := by
    have half : 2^p=2^(p-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel pp.pos]
    have prod : W=2*m*R+2*r+1 := by
      calc
        W = (2*m+1)*R := by rw [← eq,qr]
        _ = 2*m*R+R := by ring
        _ = 2*m*R+2*r+1 := by omega
    rw [show m*(3*R)=3*(m*R) by ring]
    rw [show 2*m*R=2*(m*R) by ring] at prod
    omega
  have pd := fermat_diff pp hp
  have prr : p ∣ r := by
    have v : p ∣ m*(3*R) := dvd_mul_of_dvd_left mult _
    have left := (Nat.dvd_add_iff_left v).mpr (e ▸ pd)
    exact (pp.dvd_mul.mp left).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have pm : p*t=m := Nat.mul_div_cancel' mult
  have ps : p*s=r := Nat.mul_div_cancel' prr
  have cop : p.Coprime (2^(p-1)+1) := by
    rw [pp.coprime_iff_not_dvd]
    intro dv
    have h := Nat.dvd_sub dv pd
    have pos : 0 < (2:ℕ)^(p-1) := by positivity
    rw [show 2^(p-1)+1-(2^(p-1)-1)=2 by omega] at h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  refine ⟨by rw [mul_assoc,pm];exact eq,by rw [mul_assoc,ps];exact er,?_,?_⟩
  · change Nat.gcd m _ = _
    rw [e,Nat.gcd_add_mul_left_right,← pm,← ps,show 3*(p*s)=p*(3*s) by ring,
      Nat.gcd_mul_left]
  · change Nat.gcd m _ = _
    rw [← pm,cop.gcd_mul_left_cancel]
    have pos : 0 < (2:ℕ)^(p-1) := by positivity
    have e' : 2^(p-1)+1 = 3*p*s+2+t*(p*(3*R)) := by
      calc
        _ = (3*r+m*(3*R))+2 := by omega
        _ = _ := by rw [← ps,← pm];ring
    rw [e',Nat.gcd_add_mul_left_right]

/-- A factor of the exchange exponent sees an eighth root x of unity.
The label x - x³ is a square root of 2, hence this orbit actually
contains an element of order 2^(a+2) whenever 2^a divides n and a ≥ 2. -/
theorem exchange_prime {n r a : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) (ha : 2^a ∣ n)
    (prime : r.Prime) (dvd : r ∣ 2^n+1) : 2^(a+2) ∣ r-1 := by
  have : Fact r.Prime := ⟨prime⟩
  have ne : r ≠ 2 := by
    intro eq
    subst r
    have : 2 ∣ 2^n := dvd_pow_self _ hn.ne'
    omega
  have diff : (-1:ZMod r) ≠ 1 := by
    intro e
    have h : (2:ZMod r)=0 := by linear_combination -e
    rw [← Nat.cast_two,ZMod.natCast_eq_zero_iff] at h
    exact ne ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  have minus : (2:ZMod r)^n= -1 := by
    have d := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
    push_cast at d
    exact eq_neg_of_add_eq_zero_left d
  let x := (2:ZMod r)^(n/4)
  have x4 : x^4= -1 := by dsimp [x];rw [← pow_mul,Nat.div_mul_cancel h4,minus]
  have sqrt : (x-x^3)^2=2 := by linear_combination (x^2-2)*x4
  let y := (x-x^3)^(n/2^a)
  have half : y^(2^(a+1))= -1 := by
    dsimp [y]
    rw [pow_succ (2:ℕ) a,← pow_mul,← mul_assoc,Nat.div_mul_cancel ha,mul_comm n,pow_mul,sqrt,minus]
  have full : y^(2^(a+1+1))=1 := by rw [pow_succ,pow_mul,half];ring
  have nz : y ≠ 0 := by
    intro z
    rw [z,zero_pow (by positivity : (2:ℕ)^(a+1+1) ≠ 0)] at full
    exact zero_ne_one full
  have ord := orderOf_eq_prime_pow (p:=2) (n:=a+1) (x:=y) (by rw [half];exact diff) full
  have div := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rwa [ord] at div

/-- Possible prime divisors of a short exchanged period. -/
theorem small_exchange_prime {n r : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (prime : r.Prime) (dvd : r ∣ 2^n+1) (small : r < 97) : r=17 := by
  have d : 16 ∣ r-1 := exchange_prime (a:=2) hn h4 h4 prime dvd
  have r2 := prime.two_le
  have : r=17 ∨ r=33 ∨ r=49 ∨ r=65 ∨ r=81 := by omega
  rcases this with e|e|e|e|e
  · exact e
  all_goals subst r;exact absurd prime (by decide)

/-- If the exchange is visible, the exceptional index 17 would
force q=3571. No such q can lie on this base-two orbit with 17 | t. -/
theorem exchange_floor {p q t j : ℕ} (hp : 5 ≤ p) (hp4 : p%4=1) (pr : q.Prime)
    (dv : q ∣ 2^p+1) (eq : q=2*p*t+1) (jt : j ∣ t) (jd : j ∣ 2^(p-1)+1)
    (hit : q ∣ 2*Nat.fib (j+1)-Nat.fib j) : 97 ≤ j := by
  have j1 : j ≠ 1 := by intro hj;rw [hj] at hit;exact pr.not_dvd_one (by simpa using hit)
  by_contra! small
  have hn : 0 < p-1 := by omega
  have h4 : 4 ∣ p-1 := by omega
  obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd j1
  have pos : 0 < j := Nat.pos_of_ne_zero (fun e => by rw [e,zero_dvd_iff] at jd;exact Nat.succ_ne_zero _ jd)
  have r17 := small_exchange_prime hn h4 rp (rd.trans jd)
    ((Nat.le_of_dvd pos rd).trans_lt small)
  subst r
  obtain ⟨b,eb⟩ := rd
  have b1 : b=1 := by
    by_contra bne
    obtain ⟨u,up,ud⟩ := Nat.exists_prime_and_dvd bne
    have u17 := small_exchange_prime hn h4 up ((ud.trans (dvd_mul_left b 17)).trans (eb ▸ jd))
      ((Nat.le_of_dvd (by omega : 0 < b) ud).trans_lt (by omega))
    have ub := Nat.le_of_dvd (by omega : 0 < b) ud
    omega
  have je : j=17 := by omega
  rw [je] at hit jt
  have lh : 2*Nat.fib (17+1)-Nat.fib 17=3571 := by decide
  rw [lh] at hit
  have qq : q=3571 := (Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 3571)).mp hit
  obtain ⟨a,ea⟩ := jt
  have h : (2:ZMod q)^p= -1 := by
    have d := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    push_cast at d
    exact eq_neg_of_add_eq_zero_left d
  have h2 : (2:ZMod q)^(2*p)=1 := by rw [mul_comm,pow_mul,h];ring
  have dd : 2*p ∣ 210 := by
    refine ⟨a,?_⟩
    have e : 2*p*t=17*(2*p*a) := by rw [ea];ring
    omega
  have bad := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one h2).trans dd)
  have fail : q ∣ 2^210-1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (by decide : 1 ≤ (2:ℕ)^210),
        Nat.cast_pow,Nat.cast_two,Nat.cast_one,bad,sub_self]
  rw [qq] at fail
  exact absurd fail (by decide)

/-- The Lucas number L_j is strictly below 2^j for j>0. -/
theorem lucas_bound {j : ℕ} (pos : 0 < j) :
    0 < 2*Nat.fib (j+1)-Nat.fib j ∧ 2*Nat.fib (j+1)-Nat.fib j < 2^j := by
  have bound (i : ℕ) :
      2*Nat.fib (i+2) < 2^(i+1)+Nat.fib (i+1) ∧
      2*Nat.fib (i+3) < 2^(i+2)+Nat.fib (i+2) := by
    induction i with
    | zero => decide
    | succ i ih =>
      refine ⟨ih.2,?_⟩
      change 2*Nat.fib (i+4) < 2^(i+3)+Nat.fib (i+3)
      have f2 : Nat.fib (i+3)=Nat.fib (i+1)+Nat.fib (i+2) := Nat.fib_add_two (n:=i+1)
      have f3 : Nat.fib (i+4)=Nat.fib (i+2)+Nat.fib (i+3) := Nat.fib_add_two (n:=i+2)
      have e2 : (2:ℕ)^(i+2)=2^(i+1)*2 := pow_succ _ (i+1)
      have e3 : (2:ℕ)^(i+3)=2^(i+2)*2 := pow_succ _ (i+2)
      omega
  have lo := Nat.fib_pos.mpr pos
  have hi := Nat.fib_le_fib_succ (n:=j)
  obtain _|j := j
  · omega
  change 0 < 2*Nat.fib (j+2)-Nat.fib (j+1) ∧ 2*Nat.fib (j+2)-Nat.fib (j+1)<2^(j+1)
  change Nat.fib (j+1) ≤ Nat.fib (j+2) at hi
  have := (bound j).1
  have h : 0 < (2:ℕ)^(j+1) := by positivity
  omega

/-- Cassini's identity in a form that recovers the discriminant from
an odd Lucas index. -/
theorem norm_lucas {R : Type} [CommRing R] (d : ℕ) :
    (2*(Nat.fib (d+1) : R) - (Nat.fib d : R))^2 - 5*(Nat.fib d : R)^2 =
      4*(-1:R)^d := by
  induction d with
  | zero => simp;ring
  | succ d ih =>
    rw [show d.succ+1=d+2 by rfl,Nat.fib_add_two,Nat.cast_add,pow_succ (-1:R)]
    linear_combination -ih

theorem lucas_split {q d : ℕ} (pr : q.Prime) (hq : 5 < q) (odd : Odd d)
    (hit : q ∣ 2*Nat.fib (d+1)-Nat.fib d) : IsSquare (5 : ZMod q) := by
  have : Fact q.Prime := ⟨pr⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    rw [← Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  have le : Nat.fib d ≤ 2*Nat.fib (d+1) := by have := Nat.fib_le_fib_succ (n:=d);omega
  rw [Nat.cast_sub le,Nat.cast_mul,Nat.cast_ofNat] at h
  have g := norm_lucas (R:=ZMod q) d
  rw [h,odd.neg_one_pow] at g
  let y := 5*(Nat.fib d:ZMod q) * (2:ZMod q)⁻¹
  refine ⟨y,?_⟩
  apply (show IsUnit ((2:ZMod q)^2) from (isUnit_iff_ne_zero.mpr h2).pow 2).mul_left_cancel
  rw [← sq,← mul_pow]
  have red : 2*y=5*(Nat.fib d:ZMod q) := by
    dsimp [y];rw [mul_left_comm,mul_inv_cancel₀ h2,mul_one]
  rw [red]
  linear_combination 5*g

theorem trace_split {q n : ℕ} (hn : 0 < n) (D : ℕ → ℤ)
    (Ds : ∀ i, D (i+1) = D i ^ 2 - 2) (pass : (D n : ZMod q) = 3) :
    IsSquare (5 : ZMod q) := by
  obtain _|i := n
  · omega
  rw [Ds,Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at pass
  refine ⟨(D i : ZMod q),?_⟩
  linear_combination -pass

/-- Exact loss of precision, with no splitting hypothesis. -/
theorem trace_lift_iff {q k n : ℕ} (pr : q.Prime) (hk : 0 < k) (hq : 5 < q)
    (hn : 0 < n) (div : q ∣ 2^(n+1)+1)
    (D : ℕ → ℤ) (D0 : D 0 = 3) (Ds : ∀ i, D (i+1) = D i ^ 2 - 2) :
    (D n : ZMod (q^k)) = 3 ↔ (D n : ZMod q) = 3 ∧ q^k ∣ Nat.fib (q-1) := by
  by_cases split : IsSquare (5 : ZMod q)
  · exact exact_lift pr hk hq div split D D0 Ds
  have no : (D n : ZMod q) ≠ 3 := fun pass => split (trace_split hn D Ds pass)
  refine ⟨fun h => (no ?_).elim,fun h => (no h.1).elim⟩
  let f := ZMod.castHom (show q ∣ q^k from dvd_pow_self _ hk.ne') (ZMod q)
  have z := congrArg f h
  rwa [map_intCast,map_ofNat] at z

theorem prime_test {q n : ℕ} (pr : q.Prime) (hq : 5 < q) (hn : 0 < n)
    (div : q ∣ 2^(n+1)+1) (D : ℕ → ℤ) (D0 : D 0 = 3)
    (Ds : ∀ i, D (i+1) = D i ^ 2 - 2) :
    let g := Nat.gcd ((q-1)/2) (2^n-1)
    let j := Nat.gcd ((q-1)/2) (2^n+1)
    (D n : ZMod q) = 3 ↔
      q ∣ 2*Nat.fib (g+1)-Nat.fib g ∨ q ∣ 2*Nat.fib (j+1)-Nat.fib j := by
  intro g j
  have test (hs : IsSquare (5 : ZMod q)) := local_lucas (k:=1) pr (by decide) hq hn div hs D D0 Ds
  have E : 2^n % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ hn.ne')
  have pos : 0 < (2:ℕ)^n := by positivity
  have og : Odd g := ((Nat.odd_iff.mpr (by omega : (2^n-1)%2=1)).coprime_two_right.of_dvd_left
    (Nat.gcd_dvd_right ((q-1)/2) _)).odd_of_right
  have oj : Odd j := ((Nat.odd_iff.mpr (by omega : (2^n+1)%2=1)).coprime_two_right.of_dvd_left
    (Nat.gcd_dvd_right ((q-1)/2) _)).odd_of_right
  constructor
  · intro pass
    have h := test (trace_split hn D Ds pass)
    rw [pow_one] at h
    exact h.mp pass
  · intro hits
    have h := test (hits.elim (lucas_split pr hq og) (lucas_split pr hq oj))
    rw [pow_one] at h
    exact h.mpr hits

/-- The two coordinates of a prime factor and its cofactor determine
the first-level test. This applies to both branches of the upstream split. -/
theorem coordinate_test {p q W : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (hp4 : p%4=1) (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (pr : q.Prime) (div : q ∣ W)
    (D : ℕ → ℤ) (D0 : D 0 = 3) (Ds : ∀ i, D (i+1) = D i ^ 2 - 2) :
    let t := ((q-1)/2)/p
    let s := ((W/q-1)/2)/p
    let g := p*Nat.gcd t (3*s)
    let j := Nat.gcd t (3*p*s+2)
    (D (p-1) : ZMod q) = 3 ↔
      q ∣ 2*Nat.fib (g+1)-Nat.fib g ∨ q ∣ 2*Nat.fib (j+1)-Nat.fib j := by
  obtain ⟨lo,_,d,mult,qo⟩ := factor_data pp hp hp4 hw hw2 hw3 pr div
  obtain ⟨_,_,eg,ej⟩ := cofactor_indices pp hp hw hw2 pr div mult qo
  have de : q ∣ 2^(p-1+1)+1 := by rwa [Nat.sub_add_cancel pp.pos]
  have h := prime_test pr lo (by omega : 0 < p-1) de D D0 Ds
  dsimp only at h
  rw [eg,ej] at h
  exact h

/-- An actual exchange needs a long period in the smaller coordinate.
The restriction on each prime divisor strengthens as p-1 acquires twos. -/
theorem exchanged_data {p q W : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (hp4 : p%4=1) (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (pr : q.Prime) (div : q ∣ W) :
    let t := ((q-1)/2)/p
    let s := ((W/q-1)/2)/p
    let j := Nat.gcd t (3*p*s+2)
    q ∣ 2*Nat.fib (j+1)-Nat.fib j →
      97 ≤ j ∧ 194*p < q ∧ q < 2^j ∧
      ∀ r a : ℕ, r.Prime → r ∣ j → 2^a ∣ p-1 → 2^(a+2) ∣ r-1 := by
  intro t s j hit
  obtain ⟨_,_,d,mult,qo⟩ := factor_data pp hp hp4 hw hw2 hw3 pr div
  obtain ⟨eq,_,_,ej⟩ := cofactor_indices pp hp hw hw2 pr div mult qo
  have jt : j ∣ t := Nat.gcd_dvd_left _ _
  have jd : j ∣ 2^(p-1)+1 := by
    change Nat.gcd (((q-1)/2)/p) (3*p*(((W/q-1)/2)/p)+2) ∣ _
    rw [← ej]
    exact Nat.gcd_dvd_right _ _
  have low := exchange_floor hp hp4 pr d eq jt jd hit
  have tp : 0 < t := by
    change q = 2*p*t+1 at eq
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero,zero_add] at eq
    exact pr.ne_one eq
  have tl := low.trans (Nat.le_of_dvd tp jt)
  have bounds := lucas_bound (by omega : 0 < j)
  refine ⟨low,?_,(Nat.le_of_dvd bounds.1 hit).trans_lt bounds.2,?_⟩
  · have big := Nat.mul_le_mul_left (2*p) tl
    change q = 2*p*t+1 at eq
    rw [show 2*p*97 = 194*p by ring] at big
    omega
  · intro r a hr dr ha
    exact exchange_prime (by omega) (by omega) ha hr (dr.trans jd)

/-- If a prime meets the Lucas sequence already at p, the same
first-level meeting fixes the full depth of the trace test. -/
theorem at_p_iff {p q W k : ℕ} (pp : p.Prime) (hp : 5 ≤ p) (hp4 : p%4=1)
    (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (pr : q.Prime) (div : q ∣ W) (hk : 0 < k)
    (hit : q ∣ 2*Nat.fib (p+1)-Nat.fib p)
    (D : ℕ → ℤ) (D0 : D 0 = 3) (Ds : ∀ i, D (i+1) = D i ^ 2 - 2) :
    (D (p-1) : ZMod (q^k)) = 3 ↔ q^k ∣ 2*Nat.fib (p+1)-Nat.fib p := by
  obtain ⟨lo,_,base,_,_⟩ := factor_data pp hp hp4 hw hw2 hw3 pr div
  have odd := pp.odd_of_ne_two (by omega)
  have de : q ∣ 2^(p-1+1)+1 := by rwa [Nat.sub_add_cancel pp.pos]
  obtain ⟨a,b,s,t,un⟩ := split_roots pr hk lo (lucas_split pr lo odd hit)
  obtain ⟨_,_,sum,prod,diff⟩ := root_facts s t
  have distinct : IsUnit (a^2-b^2) := diff.symm ▸ un
  rw [lucas_iff_return s t odd]
  constructor
  · intro pass
    let f := ZMod.castHom (show q ∣ q^k from dvd_pow_self _ hk.ne') (ZMod q)
    have fsum : f a + f b = 1 := by rw [← map_add,s,map_one]
    have fprod : f a * f b = -1 := by rw [← map_mul,t,map_neg,map_one]
    have period := no_growth (u:=a^2) pr (by omega) hk de prod distinct
      (by rw [← pair_trace D D0 Ds sum prod,pass,sum])
    apply return_unique pr hk f
    · rw [← pow_mul,mul_comm p,pow_mul,period,one_pow]
    · rw [map_pow,map_pow]
      exact (lucas_iff_return fsum fprod odd).mp hit
  · intro power
    apply (trace_iff_either pr hk D D0 Ds sum prod distinct).mpr
    exact .inl (orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_pow_eq_one power).trans (fermat_diff pp hp)))

/-- Remove K = gcd(W,L_p). A prime split across K and W/K
forces rejection at exactly the first power missing from K. -/
theorem overlap_witness {p q W : ℕ} (pp : p.Prime) (hp : 5 ≤ p) (hp4 : p%4=1)
    (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W) (pr : q.Prime)
    (D : ℕ → ℤ) (D0 : D 0 = 3) (Ds : ∀ i, D (i+1) = D i ^ 2 - 2) :
    let K := Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
    let e := K.factorization q
    q ∣ K → q ∣ W/K →
      q^(e+1) ∣ W ∧ (D (p-1) : ZMod (q^(e+1))) ≠ 3 := by
  intro K e qK qR
  have kw : K ∣ W := Nat.gcd_dvd_left _ _
  have kne : K ≠ 0 := by intro z; rw [z,zero_dvd_iff] at kw; omega
  have dv : q^(e+1) ∣ W := by
    rw [pow_succ]
    exact (Nat.mul_dvd_mul (Nat.ordProj_dvd K q) qR).trans (Nat.mul_div_cancel' kw).dvd
  refine ⟨dv,fun pass => ?_⟩
  have hit := qK.trans (show K ∣ 2*Nat.fib (p+1)-Nat.fib p from Nat.gcd_dvd_right _ _)
  have more := (at_p_iff pp hp hp4 hw hw2 hw3 pr (qK.trans kw) (by omega : 0 < e+1)
    hit D D0 Ds).mp pass
  exact Nat.pow_succ_factorization_not_dvd kne pr (Nat.dvd_gcd dv more)

/-- This is an exact removal of the common part, not just a necessary
condition. No test on a prime divisor confined to K remains. -/
theorem cut_iff {p W : ℕ} (pp : p.Prime) (hp : 5 ≤ p) (hp4 : p%4=1)
    (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (D : ℕ → ℤ) (D0 : D 0 = 3) (Ds : ∀ i, D (i+1) = D i ^ 2 - 2) :
    let K := Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
    let R := W/K
    (∀ q k : ℕ, q.Prime → 0 < k → q^k ∣ W → (D (p-1) : ZMod (q^k)) = 3) ↔
      K.Coprime R ∧
      (∀ q k : ℕ, q.Prime → 0 < k → q^k ∣ R → (D (p-1) : ZMod (q^k)) = 3) := by
  intro K R
  have kw : K ∣ W := Nat.gcd_dvd_left _ _
  have rw' : R ∣ W := Nat.div_dvd_of_dvd kw
  have pair : K*R=W := Nat.mul_div_cancel' kw
  constructor
  · intro full
    refine ⟨?_,fun q k pr hk dv => full q k pr hk (dv.trans rw')⟩
    by_contra no
    obtain ⟨q,pr,qK,qR⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    obtain ⟨dv,miss⟩ := overlap_witness pp hp hp4 hw hw2 hw3 pr D D0 Ds qK qR
    exact miss (full q _ pr (Nat.succ_pos _) dv)
  · rintro ⟨cop,residual⟩ q k pr hk dv
    have dw : q ∣ W := (dvd_pow_self _ hk.ne').trans dv
    have product : q^k ∣ K*R := pair.symm ▸ dv
    by_cases qK : q ∣ K
    · have dK := ((cop.of_dvd_left qK).pow_left k).dvd_of_dvd_mul_right product
      have hit := dK.trans (show K ∣ 2*Nat.fib (p+1)-Nat.fib p from Nat.gcd_dvd_right _ _)
      exact (at_p_iff pp hp hp4 hw hw2 hw3 pr dw hk
        ((dvd_pow_self _ hk.ne').trans hit) D D0 Ds).mpr hit
    · have dR := ((pr.coprime_iff_not_dvd.mpr qK).pow_left k).dvd_of_dvd_mul_left product
      exact residual q k pr hk dR

/-- The four-step recurrence L_(i+8) + L_i = 7 L_(i+4). -/
theorem lucas_four {n : ℕ} (hn : 4 ≤ n) :
    2*Nat.fib (n+4+1)-Nat.fib (n+4) ≤ 7*(2*Nat.fib (n+1)-Nat.fib n) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 4 i]
  change 2*Nat.fib (i+9)-Nat.fib (i+8) ≤ 7*(2*Nat.fib (i+5)-Nat.fib (i+4))
  have h := Nat.fib_le_fib_succ (n:=i)
  have h2 : Nat.fib (i+2) = Nat.fib i + Nat.fib (i+1) := Nat.fib_add_two
  have h3 : Nat.fib (i+3) = Nat.fib (i+1) + Nat.fib (i+2) := Nat.fib_add_two (n:=i+1)
  have h4 : Nat.fib (i+4) = Nat.fib (i+2) + Nat.fib (i+3) := Nat.fib_add_two (n:=i+2)
  have h5 : Nat.fib (i+5) = Nat.fib (i+3) + Nat.fib (i+4) := Nat.fib_add_two (n:=i+3)
  have h6 : Nat.fib (i+6) = Nat.fib (i+4) + Nat.fib (i+5) := Nat.fib_add_two (n:=i+4)
  have h7 : Nat.fib (i+7) = Nat.fib (i+5) + Nat.fib (i+6) := Nat.fib_add_two (n:=i+5)
  have h8 : Nat.fib (i+8) = Nat.fib (i+6) + Nat.fib (i+7) := Nat.fib_add_two (n:=i+6)
  have h9 : Nat.fib (i+9) = Nat.fib (i+7) + Nat.fib (i+8) := Nat.fib_add_two (n:=i+7)
  omega

theorem growth (d : ℕ) (hd : 0 < d) :
    let n := 4*d+5
    3 * 2^d * (2*Nat.fib (n+1)-Nat.fib n) < 2^n := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : d=0
    · subst d; decide
    let n := 4*d+5
    have old : 3*2^d*(2*Nat.fib (n+1)-Nat.fib n) < 2^n := ih (by omega)
    have step := lucas_four (n:=n) (by dsimp [n];omega)
    dsimp only
    rw [show 4*(d+1)+5=n+4 by dsimp [n];omega]
    calc
      _ ≤ 3*2^(d+1)*(7*(2*Nat.fib (n+1)-Nat.fib n)) := Nat.mul_le_mul_left _ step
      _ = 14*(3*2^d*(2*Nat.fib (n+1)-Nat.fib n)) := by rw [pow_succ];ring
      _ < 2^(n+4) := by rw [pow_add];omega

/-- The complementary factor remains exponentially large, for every
p in the question above the exceptional prime exponent 5. -/
theorem residual_size {p W : ℕ} (hp : 5 < p) (hp4 : p%4=1) (hw : 3*W=2^p+1) :
    let K := Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
    2^((p-5)/4) < W/K := by
  intro K
  let d := (p-5)/4
  let L := 2*Nat.fib (p+1)-Nat.fib p
  have size : 3*2^d*L < 2^p := by
    have h := growth d (by dsimp [d];omega)
    dsimp only at h
    rw [show 4*d+5=p by dsimp [d];omega] at h
    exact h
  have pos : 0 < L := (lucas_bound (j:=p) (by omega)).1
  have bound : K ≤ L := Nat.le_of_dvd pos (Nat.gcd_dvd_right _ _)
  have kw : K ∣ W := Nat.gcd_dvd_left _ _
  by_contra! h
  have s : W ≤ L*2^d := (Nat.mul_div_cancel' kw) ▸ Nat.mul_le_mul bound h
  have e : 3*2^d*L=3*(L*2^d) := by ring
  omega

/-- If no longer direct period is available and the alternate
index is below the exchange bound, L_p alone decides every level. -/
theorem short_indices {p q W k : ℕ} (pp : p.Prime) (hp : 5 ≤ p) (hp4 : p%4=1)
    (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (pr : q.Prime) (div : q ∣ W) (hk : 0 < k)
    (D : ℕ → ℤ) (D0 : D 0 = 3) (Ds : ∀ i, D (i+1) = D i ^ 2 - 2) :
    let t := ((q-1)/2)/p
    let s := ((W/q-1)/2)/p
    Nat.gcd t (3*s)=1 → Nat.gcd t (3*p*s+2)<97 →
    ((D (p-1) : ZMod (q^k)) = 3 ↔ q^k ∣ 2*Nat.fib (p+1)-Nat.fib p) := by
  intro t s bg small
  have useHit := fun h => at_p_iff pp hp hp4 hw hw2 hw3 pr div hk h D D0 Ds
  constructor
  · intro pass
    let f := ZMod.castHom (show q ∣ q^k from dvd_pow_self _ hk.ne') (ZMod q)
    have red := congrArg f pass
    rw [map_intCast,map_ofNat] at red
    rcases (coordinate_test pp hp hp4 hw hw2 hw3 pr div D D0 Ds).mp red with h|h
    · change q ∣ 2*Nat.fib (p * Nat.gcd t (3*s)+1)-Nat.fib (p * Nat.gcd t (3*s)) at h
      rw [bg,mul_one] at h
      exact (useHit h).mp pass
    · exact (not_lt_of_ge (exchanged_data pp hp hp4 hw hw2 hw3 pr div h).1 small).elim
  · intro hit
    exact (useHit ((dvd_pow_self _ hk.ne').trans hit)).mpr hit

/-- In particular this applies to every prime q = 1 + 2p · 2^a
dividing W, without a bound on p, a, or k. -/
theorem binary_multiplier {p q W k a : ℕ} (pp : p.Prime) (hp : 5 ≤ p) (hp4 : p%4=1)
    (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (pr : q.Prime) (div : q ∣ W) (hk : 0 < k) (form : q=2*p*2^a+1)
    (D : ℕ → ℤ) (D0 : D 0 = 3) (Ds : ∀ i, D (i+1) = D i ^ 2 - 2) :
    (D (p-1) : ZMod (q^k)) = 3 ↔ q^k ∣ 2*Nat.fib (p+1)-Nat.fib p := by
  let t := ((q-1)/2)/p
  let s := ((W/q-1)/2)/p
  obtain ⟨_,_,_,mult,qo⟩ := factor_data pp hp hp4 hw hw2 hw3 pr div
  obtain ⟨eq,_,eg,ej⟩ := cofactor_indices pp hp hw hw2 pr div mult qo
  have tpow : t=2^a := Nat.eq_of_mul_eq_mul_left (by omega : 0<2*p)
    (Nat.add_right_cancel (eq.symm.trans form))
  have ev : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
  have pos : 0 < (2:ℕ)^(p-1) := by positivity
  have om : Odd (2^(p-1)-1) := Nat.odd_iff.mpr (by omega)
  have op : Odd (2^(p-1)+1) := Nat.odd_iff.mpr (by omega)
  have bm : Nat.gcd t (3*s) ∣ 2^(p-1)-1 := by
    apply dvd_trans (dvd_mul_left _ p)
    rw [← eg]
    exact Nat.gcd_dvd_right _ _
  have bj : Nat.gcd t (3*p*s+2) ∣ 2^(p-1)+1 := by
    rw [← ej]
    exact Nat.gcd_dvd_right _ _
  have only (d n : ℕ) (dt : d ∣ t) (dn : d ∣ n) (odd : Odd n) : d = 1 := by
    have ct : t.Coprime n := tpow.symm ▸ odd.coprime_two_left.pow_left a
    exact Nat.dvd_one.mp (ct.gcd_eq_one ▸ Nat.dvd_gcd dt dn)
  apply short_indices pp hp hp4 hw hw2 hw3 pr div hk D D0 Ds
  · exact only _ _ (Nat.gcd_dvd_left _ _) bm om
  · exact (only _ _ (Nat.gcd_dvd_left _ _) bj op).trans_lt (by decide)

/-- On the complementary factor, every surviving direct hit must
use a proper odd multiplier, even when the modulus is squarefree. -/
theorem longer_direct {p q W : ℕ} (pp : p.Prime) (hp : 5 ≤ p) (hp4 : p%4=1)
    (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (pr : q.Prime) (div : q ∣ W) :
    let K := Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
    let R := W/K
    let t := ((q-1)/2)/p
    let s := ((W/q-1)/2)/p
    let b := Nat.gcd t (3*s)
    K.Coprime R → q ∣ R → q ∣ 2*Nat.fib (p*b+1)-Nat.fib (p*b) → 3 ≤ b ∧ Odd b := by
  intro K R t s b cop dq hit
  obtain ⟨_,_,_,mult,qo⟩ := factor_data pp hp hp4 hw hw2 hw3 pr div
  obtain ⟨_,_,eg,_⟩ := cofactor_indices pp hp hw hw2 pr div mult qo
  have bd : b ∣ 2^(p-1)-1 := by
    apply dvd_trans (dvd_mul_left _ p)
    rw [← eg]
    exact Nat.gcd_dvd_right _ _
  have ev : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
  have pos : 0 < (2:ℕ)^(p-1) := by positivity
  have om : Odd (2^(p-1)-1) := Nat.odd_iff.mpr (by omega)
  have ob := (om.coprime_two_right.of_dvd_left bd).odd_of_right
  have ne : b ≠ 1 := by
    intro one
    rw [one,mul_one] at hit
    have dK : q ∣ K := Nat.dvd_gcd div hit
    exact (pr.coprime_iff_not_dvd.mp (cop.of_dvd_left dK)) dq
  exact ⟨by have := Nat.odd_iff.mp ob; omega,ob⟩

/-- The base-two half of the simultaneous obstruction is automatic
at every prime power divisor of W. -/
theorem automatic_base {p W q k : ℕ} (pp : p.Prime) (hp : 5 ≤ p) (hp4 : p%4=1)
    (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (pr : q.Prime) (hk : 0 < k) (dv : q^k ∣ W) : q^k ∣ 2^(q-1)-1 := by
  have div := (dvd_pow_self q hk.ne').trans dv
  obtain ⟨lo,lt,_,_,_⟩ := factor_data pp hp hp4 hw hw2 hw3 pr div
  have dv' : q^k ∣ 2^p+1 := hw ▸ dvd_mul_of_dvd_right dv 3
  have h : 1 ≤ (2:ℕ)^(q-1) := Nat.one_le_pow _ _ (by decide)
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub h,Nat.cast_pow,Nat.cast_two,Nat.cast_one]
  exact sub_eq_zero.mpr (base_two pr (by omega) hk pp.pos lt dv')

/-- All prime-power tests on W reduce exactly to coprimality, the
prime tests on R = W/gcd(W,L_p), and Fibonacci divisibilities on just
the repeated powers of R. This version applies also to squarefree W. -/
theorem residual_iff {p W : ℕ} (pp : p.Prime) (hp : 5 ≤ p) (hp4 : p%4=1)
    (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (D : ℕ → ℤ) (D0 : D 0 = 3) (Ds : ∀ i, D (i+1) = D i ^ 2 - 2) :
    let K := Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
    let R := W/K
    (∀ q k : ℕ, q.Prime → 0 < k → q^k ∣ W → (D (p-1) : ZMod (q^k)) = 3) ↔
      K.Coprime R ∧
      (∀ q : ℕ, q.Prime → q ∣ R →
        let t := ((q-1)/2)/p
        let s := ((W/q-1)/2)/p
        let g := p * Nat.gcd t (3*s)
        let j := Nat.gcd t (3*p*s+2)
        q ∣ 2*Nat.fib (g+1)-Nat.fib g ∨ q ∣ 2*Nat.fib (j+1)-Nat.fib j) ∧
      (∀ q k : ℕ, q.Prime → 2 ≤ k → q^k ∣ R → q^k ∣ Nat.fib (q-1)) := by
  intro K R
  have sub : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have cut := cut_iff pp hp hp4 hw hw2 hw3 D D0 Ds
  constructor
  · intro all
    obtain ⟨cop,tests⟩ := cut.mp all
    refine ⟨cop,?_,?_⟩
    · intro q pr d
      have h := tests q 1 pr (by decide) (by rw [pow_one];exact d)
      rw [pow_one] at h
      exact (coordinate_test pp hp hp4 hw hw2 hw3 pr (d.trans sub) D D0 Ds).mp h
    · intro q k pr hk dv
      have pos : 0 < k := by omega
      have d := (dvd_pow_self q pos.ne').trans (dv.trans sub)
      obtain ⟨lo,_,base,_,_⟩ := factor_data pp hp hp4 hw hw2 hw3 pr d
      have de : q ∣ 2^(p-1+1)+1 := by rwa [Nat.sub_add_cancel pp.pos]
      exact ((trace_lift_iff pr pos lo (by omega : 0 < p-1) de D D0 Ds).mp (tests q k pr pos dv)).2
  · rintro ⟨cop,first,powers⟩
    apply cut.mpr
    refine ⟨cop,?_⟩
    intro q k pr hk dv
    have d := (dvd_pow_self q hk.ne').trans dv
    have pass := (coordinate_test pp hp hp4 hw hw2 hw3 pr (d.trans sub) D D0 Ds).mpr (first q pr d)
    by_cases one : k=1
    · rw [one,pow_one];exact pass
    obtain ⟨lo,_,base,_,_⟩ := factor_data pp hp hp4 hw hw2 hw3 pr (d.trans sub)
    have de : q ∣ 2^(p-1+1)+1 := by rwa [Nat.sub_add_cancel pp.pos]
    exact (trace_lift_iff pr hk lo (by omega : 0 < p-1) de D D0 Ds).mpr
      ⟨pass,powers q k pr (by omega) dv⟩

/-- When every remaining prime returns its labels without exchange,
some remaining prime power must fail the Fibonacci test. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 →
    let W := (2^p+1)/3
    let K := Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
    let R := W/K
    ¬ Squarefree W → K.Coprime R → 2^((p-5)/4) < R →
    (∀ q : ℕ, q.Prime → q ∣ R →
      let t := ((q-1)/2)/p
      let s := ((W/q-1)/2)/p
      let b := Nat.gcd t (3*s)
      3 ≤ b ∧ Odd b ∧ q ∣ 2*Nat.fib (p*b+1)-Nat.fib (p*b)) →
    ∃ q k : ℕ, q.Prime ∧ 2 ≤ k ∧ q^k ∣ R ∧ ¬ q^k ∣ Nat.fib (q-1)

/-- If both returns persist at all remaining repeated factors and
a prime exchanges the labels, a prime must miss both Lucas indices. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 →
    let W := (2^p+1)/3
    let K := Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
    let R := W/K
    ¬ Squarefree W → K.Coprime R → 2^((p-5)/4) < R →
    (∀ q k : ℕ, q.Prime → 2 ≤ k → q^k ∣ R →
      q^k ∣ 2^(q-1)-1 ∧ q^k ∣ Nat.fib (q-1)) →
    (∃ q : ℕ, q.Prime ∧ q ∣ R ∧
      let t := ((q-1)/2)/p
      let s := ((W/q-1)/2)/p
      let j := Nat.gcd t (3*p*s+2)
      97 ≤ j ∧ 194*p < q ∧ q < 2^j ∧
      (∀ r a : ℕ, r.Prime → r ∣ j → 2^a ∣ p-1 → 2^(a+2) ∣ r-1) ∧
      q ∣ 2*Nat.fib (j+1)-Nat.fib j) →
    ∃ r : ℕ, r.Prime ∧ r ∣ R ∧
      let t := ((r-1)/2)/p
      let s := ((W/r-1)/2)/p
      let g := p * Nat.gcd t (3*s)
      let j := Nat.gcd t (3*p*s+2)
      ¬ r ∣ 2*Nat.fib (g+1)-Nat.fib g ∧ ¬ r ∣ 2*Nat.fib (j+1)-Nat.fib j

/-- Both implications are proved. In the reverse direction the original
split and compositeness hypotheses are recovered from the arithmetic data. -/
theorem reduction_iff {D : ℕ → ℤ} (D0 : D 0 = 3) (Ds : ∀ i, D (i+1) = D i ^ 2 - 2) :
    (H1 ∧ H2) ↔
    ∀ p : ℕ, p.Prime → p%4=1 → ¬ ((2^p+1)/3).Prime → ¬ Squarefree ((2^p+1)/3) →
      (∀ q : ℕ, q.Prime → q ∣ (2^p+1)/3 → IsSquare (5 : ZMod q)) →
      ∃ q k : ℕ, q.Prime ∧ 0 < k ∧ q^k ∣ (2^p+1)/3 ∧ (D (p-1) : ZMod (q^k)) ≠ 3 := by
  constructor
  · rintro ⟨same,swap⟩ p pp hp4 _ rep _
    let W := (2^p+1)/3
    let K := Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
    let R := W/K
    have sub : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
    have hi : 5 < p := by
      by_contra! h
      have e : p=5 := by omega
      rw [e] at rep
      exact rep ((by decide : Nat.Prime 11).squarefree)
    have size := residual_size hi hp4 hw
    by_contra! all
    obtain ⟨cop,first,deep⟩ := (residual_iff pp hp hp4 hw hw2 hw3 D D0 Ds).mp all
    have direct : ∀ q : ℕ, q.Prime → q ∣ R →
        let t := ((q-1)/2)/p
        let s := ((W/q-1)/2)/p
        let b := Nat.gcd t (3*s)
        3 ≤ b ∧ Odd b ∧ q ∣ 2*Nat.fib (p*b+1)-Nat.fib (p*b) := by
      intro q pr d
      rcases first q pr d with hit|hit
      · obtain ⟨low,odd⟩ := longer_direct pp hp hp4 hw hw2 hw3 pr (d.trans sub) cop d hit
        exact ⟨low,odd,hit⟩
      · obtain ⟨low,big,lt,factors⟩ := exchanged_data pp hp hp4 hw hw2 hw3 pr (d.trans sub) hit
        obtain ⟨r,rp,rd,no,no'⟩ := swap p pp hp4 rep cop size
          (fun r k hr hk dv =>
            ⟨automatic_base pp hp hp4 hw hw2 hw3 hr (by omega) (dv.trans sub),deep r k hr hk dv⟩)
          ⟨q,pr,d,low,big,lt,factors,hit⟩
        exact ((first r rp rd).elim no no').elim
    obtain ⟨q,k,pr,hk,d,miss⟩ := same p pp hp4 rep cop size direct
    exact miss (deep q k pr hk d)
  · intro target
    have obstruction (p : ℕ) (pp : p.Prime) (hp4 : p%4=1)
        (rep : ¬ Squarefree ((2^p+1)/3))
        (all : ∀ q k : ℕ, q.Prime → 0 < k → q^k ∣ (2^p+1)/3 →
          (D (p-1) : ZMod (q^k)) = 3) : False := by
      have hp := (wag_data pp hp4).1
      have composite : ¬ ((2^p+1)/3).Prime := fun h => rep h.squarefree
      have split (q : ℕ) (pr : q.Prime) (d : q ∣ (2^p+1)/3) : IsSquare (5 : ZMod q) := by
        have h := all q 1 pr (by decide) (by rw [pow_one];exact d)
        rw [pow_one] at h
        exact trace_split (by omega : 0 < p-1) D Ds h
      obtain ⟨q,k,pr,hk,dv,miss⟩ := target p pp hp4 composite rep split
      exact miss (all q k pr hk dv)
    constructor
    · intro p pp hp4 W K R rep cop _ direct
      obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
      by_contra! none
      apply obstruction p pp hp4 rep
      exact (residual_iff pp hp hp4 hw hw2 hw3 D D0 Ds).mpr
        ⟨cop,fun q pr d => .inl (direct q pr d).2.2,none⟩
    · intro p pp hp4 W K R rep cop _ deep _
      obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
      by_contra no
      apply obstruction p pp hp4 rep
      apply (residual_iff pp hp hp4 hw hw2 hw3 D D0 Ds).mpr
      refine ⟨cop,?_,fun q k pr hk dv => (deep q k pr hk dv).2⟩
      intro q pr d
      by_contra miss
      exact no ⟨q,pr,d,not_or.mp miss⟩

theorem main : H1 → H2 → OMA.R_mo_91350_R1.H2 := by
  intro one two
  unfold OMA.R_mo_91350_R1.H2
  refine (reduction_iff ?_ ?_).mp ⟨one,two⟩
  · rfl
  · intro i
    rfl

end OMA.R_mo_91350_R1_H2_R1
