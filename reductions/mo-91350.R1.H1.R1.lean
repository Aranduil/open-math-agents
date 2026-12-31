import OMAReductions.R_mo_91350_R1
import Mathlib

/-!
# Two common Lucas indices for the squarefree Wagstaff step

Source: https://mathoverflow.net/questions/91350
Source: https://github.com/lefttosolve2/open-math-agents/pull/114900
Credit: @jdehorty, Number Rosette framework https://doi.org/10.5281/zenodo.24490947
Source: https://github.com/lefttosolve2/open-math-agents/pull/402711
Source: https://github.com/lefttosolve2/open-math-agents/pull/344733

The question is by pedja, with Zander's doubled recurrence and Tony
Reix's necessary direction. @JeremyDevs formalized the question and
@KoaOkano proved the upstream split. The paired-label viewpoint comes
from @jdehorty's A322906 work, which credits @stjordanis for its original
reduction. I reuse my elementary Lucas, growth and exchange lemmas from
the repeated-factor submission #402711. That sibling is not an import.

For n odd write L_n = 2 F_(n+1) - F_n, and h = 2^(p-1). The Number
Rosette distinguishes two ways the inverse labels can come back.
Squarefreeness lets us combine all local periods for one direction
by least common multiple. Each local index divides this common index,
which still divides the original h-1 or h+1. Thus we preserve every
prime's answer while keeping the two directions separate.

First remove gcd(W,L_p), leaving R. Compute the direct index D on R.
If R divides L_D, every prime left in R has a longer direct return.
Otherwise remove gcd(R,L_D), leaving B. Only B needs the exchange
index J. The entire exchange test then becomes B dividing L_J.
No assignment of primes to directions is assumed. The two arithmetic
exclusions below remain open. Their conjunction is proved equivalent
to the exact squarefree step in both directions.
-/

namespace OMA.R_mo_91350_R1_H1_R1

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

/-- Read the two roots directly in the prime field. -/
theorem roots {q : ℕ} (pr : q.Prime) (lo : 5<q) (split : IsSquare (5:ZMod q)) :
    ∃ a b : ZMod q, a+b=1 ∧ a*b= -1 := by
  have : Fact q.Prime := ⟨pr⟩
  have nz : (2:ZMod q) ≠ 0 := by
    rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  obtain ⟨y,hy⟩ := split
  have inv := mul_inv_cancel₀ nz
  let z := (2:ZMod q)⁻¹
  refine ⟨z*(1+y),z*(1-y),?_,?_⟩
  · dsimp [z];linear_combination inv
  · calc
      _ = z^2*(1-y*y) := by ring
      _ = -(2*z)^2 := by rw [← hy];ring
      _ = -1 := by dsimp [z];rw [inv,one_pow]

theorem moves {q h : ℕ} (pos : 0 < h) (even : 2 ∣ h)
    {a b : ZMod q} (s : a+b=1) (t : a*b= -1) :
    ((a^2)^h=a^2 ↔ q ∣ 2*Nat.fib (h-1+1)-Nat.fib (h-1)) ∧
    ((a^2)^h=b^2 ↔ q ∣ 2*Nat.fib (h+1+1)-Nat.fib (h+1)) := by
  obtain ⟨_,_,_,prod,_⟩ := root_facts s t
  have un : IsUnit (a^2) := isUnit_iff_exists_inv.mpr ⟨_,prod⟩
  have om : Odd (h-1) := Nat.odd_iff.mpr (by omega)
  have op : Odd (h+1) := Nat.odd_iff.mpr (by omega)
  rw [lucas_iff_return s t om,lucas_iff_return s t op]
  refine ⟨⟨fun e => un.mul_right_cancel ?_,fun e => ?_⟩,⟨fun e => ?_,fun e => ?_⟩⟩
  · rw [← pow_succ,Nat.sub_add_cancel pos,e,one_mul]
  · calc
      _ = (a^2)^((h-1)+1) := by rw [Nat.sub_add_cancel pos]
      _ = _ := by rw [pow_succ,e,one_mul]
  · rw [pow_succ',e,prod]
  · rw [pow_succ'] at e
    exact un.mul_left_cancel (e.trans prod.symm)

/-- For q split, the squared label has period dividing half of q-1.
This allows one common index for any chosen set of prime factors. -/
theorem odd_compression {q n i : ℕ} (pr : q.Prime) (lo : 5<q) (odd : Odd n)
    (small : Nat.gcd ((q-1)/2) n ∣ i) (big : i ∣ n) :
    q ∣ 2*Nat.fib (n+1)-Nat.fib n ↔ q ∣ 2*Nat.fib (i+1)-Nat.fib i := by
  have : Fact q.Prime := ⟨pr⟩
  have oi := (odd.coprime_two_right.of_dvd_left big).odd_of_right
  by_cases hs : IsSquare (5:ZMod q)
  · obtain ⟨a,b,s,t⟩ := roots pr lo hs
    have nz : a ≠ 0 := by
      intro z
      rw [z,zero_mul] at t
      exact one_ne_zero (neg_eq_zero.mp t.symm)
    have period : (a^2)^((q-1)/2)=1 := by
      have qo := pr.eq_two_or_odd
      rw [← pow_mul,show 2*((q-1)/2)=q-1 by omega]
      exact ZMod.pow_card_sub_one_eq_one nz
    rw [lucas_iff_return s t odd,lucas_iff_return s t oi,
      ← orderOf_dvd_iff_pow_eq_one,← orderOf_dvd_iff_pow_eq_one]
    exact ⟨fun h => (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one period) h).trans small,
      fun h => h.trans big⟩
  · exact ⟨fun h => (hs (lucas_split pr lo odd h)).elim,
      fun h => (hs (lucas_split pr lo oi h)).elim⟩

/-- An odd multiple keeps every Lucas hit. -/
theorem odd_multiple {q n d : ℕ} (pr : q.Prime) (lo : 5 < q)
    (odd : Odd n) (dv : d ∣ n) (hit : q ∣ 2*Nat.fib (d+1)-Nat.fib d) :
    q ∣ 2*Nat.fib (n+1)-Nat.fib n := by
  have od := (odd.coprime_two_right.of_dvd_left dv).odd_of_right
  obtain ⟨a,b,s,t⟩ := roots pr lo (lucas_split pr lo od hit)
  have x := (lucas_iff_return s t od).mp hit
  exact (lucas_iff_return s t odd).mpr
    (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one x).trans dv))

/-- In a squarefree number N the factors left after removing a gcd
are precisely those primes which missed the removed integer. -/
theorem leftover_iff {N q A : ℕ} (sf : Squarefree N) (pr : q.Prime) :
    q ∣ N / Nat.gcd N A ↔ q ∣ N ∧ ¬q ∣ A := by
  have sub : Nat.gcd N A ∣ N := Nat.gcd_dvd_left _ _
  have prod := Nat.mul_div_cancel' sub
  constructor
  · intro rem
    have dq := rem.trans (Nat.div_dvd_of_dvd sub)
    refine ⟨dq,fun hit => (Nat.squarefree_iff_prime_squarefree.mp sf q pr) ?_⟩
    exact (Nat.mul_dvd_mul (Nat.dvd_gcd dq hit) rem).trans prod.dvd
  · rintro ⟨dq,miss⟩
    have d := dq.trans prod.symm.dvd
    exact (pr.dvd_mul.mp d).resolve_left (fun e => miss (e.trans (Nat.gcd_dvd_right _ _)))

theorem prime_assembly {N A : ℕ} (sf : Squarefree N) :
    N ∣ A ↔ ∀ q, q.Prime → q ∣ N → q ∣ A := by
  refine ⟨fun h _ _ d => d.trans h,fun all => ?_⟩
  apply (Nat.dvd_iff_prime_pow_dvd_dvd A N).mpr
  intro q k pr d
  by_cases ez : k=0
  · simp [ez]
  have one : k=1 := by
    by_contra no
    apply Nat.squarefree_iff_prime_squarefree.mp sf q pr
    rw [← sq]
    exact (pow_dvd_pow q (show 2 ≤ k by omega)).trans d
  rw [one,pow_one] at d ⊢
  exact all q pr d

/-- Pool all local periods on the chosen factor N. The least common
multiple is still a divisor of n, so its Lucas number creates no extra
hits on that factor. -/
theorem pool_at {N n q : ℕ} (nz : N ≠ 0) (pr : q.Prime) (lo : 5<q)
    (dq : q ∣ N) (odd : Odd n) :
    let D := N.primeFactors.lcm (fun r => Nat.gcd ((r-1)/2) n)
    q ∣ 2*Nat.fib (n+1)-Nat.fib n ↔ q ∣ 2*Nat.fib (D+1)-Nat.fib D := by
  intro D
  have mem := Nat.mem_primeFactors.mpr ⟨pr,dq,nz⟩
  exact odd_compression pr lo odd
    (Finset.dvd_lcm (f:=fun r => Nat.gcd ((r-1)/2) n) mem)
    (Finset.lcm_dvd (fun _ _ => Nat.gcd_dvd_right _ _))

/-- A single divisibility over N replaces one condition for each prime. -/
theorem pool_iff {N n : ℕ} (sf : Squarefree N) (nz : N ≠ 0)
    (lo : ∀ q : ℕ, q.Prime → q ∣ N → 5<q) (odd : Odd n) :
    let D := N.primeFactors.lcm (fun r => Nat.gcd ((r-1)/2) n)
    (∀ q : ℕ, q.Prime → q ∣ N → q ∣ 2*Nat.fib (n+1)-Nat.fib n) ↔
      N ∣ 2*Nat.fib (D+1)-Nat.fib D := by
  intro D
  rw [prime_assembly sf]
  exact ⟨fun all q pr d => (pool_at nz pr (lo q pr d) d odd).mp (all q pr d),
    fun all q pr d => (pool_at nz pr (lo q pr d) d odd).mpr (all q pr d)⟩

/-- First collapse all direct returns. Only the remaining prime factors
can require an exchange. Pool those factors, with no search over partitions. -/
theorem two_pools {N m n : ℕ} (sf : Squarefree N) (nz : N ≠ 0)
    (lo : ∀ q : ℕ, q.Prime → q ∣ N → 5<q) (om : Odd m) (on : Odd n) :
    let D := N.primeFactors.lcm (fun r => Nat.gcd ((r-1)/2) m)
    let B := N / Nat.gcd N (2*Nat.fib (D+1)-Nat.fib D)
    let J := B.primeFactors.lcm (fun r => Nat.gcd ((r-1)/2) n)
    (∀ q : ℕ, q.Prime → q ∣ N →
      q ∣ 2*Nat.fib (m+1)-Nat.fib m ∨ q ∣ 2*Nat.fib (n+1)-Nat.fib n) ↔
      B ∣ 2*Nat.fib (J+1)-Nat.fib J := by
  intro D B J
  have sub : B ∣ N := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have bn : B ≠ 0 := by intro h;rw [h,zero_dvd_iff] at sub;exact nz sub
  have all := pool_iff (sf.squarefree_of_dvd sub) bn
    (fun q pr d => lo q pr (d.trans sub)) on
  constructor
  · intro hit
    apply all.mp
    intro q pr d
    obtain ⟨dq,no⟩ := (leftover_iff sf pr).mp d
    exact (hit q pr dq).resolve_left
      (fun h => no ((pool_at nz pr (lo q pr dq) dq om).mp h))
  · intro hit q pr d
    by_cases h : q ∣ 2*Nat.fib (m+1)-Nat.fib m
    · exact .inl h
    have miss := mt (pool_at nz pr (lo q pr d) d om).mpr h
    exact .inr (all.mpr hit q pr ((leftover_iff sf pr).mpr ⟨d,miss⟩))

theorem reduce_initial {p W m n : ℕ} (sf : Squarefree W)
    (lo : ∀ q : ℕ, q.Prime → q ∣ W → 5<q) (om : Odd m) (pm : p ∣ m) :
    let R := W / Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
    (∀ q : ℕ, q.Prime → q ∣ W →
      q ∣ 2*Nat.fib (m+1)-Nat.fib m ∨ q ∣ 2*Nat.fib (n+1)-Nat.fib n) ↔
    (∀ q : ℕ, q.Prime → q ∣ R →
      q ∣ 2*Nat.fib (m+1)-Nat.fib m ∨ q ∣ 2*Nat.fib (n+1)-Nat.fib n) := by
  intro R
  have sub : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  constructor
  · exact fun h q pr d => h q pr (d.trans sub)
  · intro h q pr d
    by_cases hit : q ∣ 2*Nat.fib (p+1)-Nat.fib p
    · exact .inl (odd_multiple pr (lo q pr d) om pm hit)
    exact h q pr ((leftover_iff sf pr).mpr ⟨d,hit⟩)

/-- If the product has returned modulo r, a factor still off 1
after m steps needs a second such factor. In the squarefree case
this refers to actual primes, with no multiplicity correction. -/
theorem response {W q r : ℕ} (sf : Squarefree W) (nz : W ≠ 0)
    (total : (W:ZMod r)=1) (fixed : (q:ZMod r)=1)
    (x : ℕ) (hx : x ∈ W.primeFactors) (m : ℕ) (off : ¬ r ∣ x^m-1) :
    ∃ y ∈ W.primeFactors, y ≠ q ∧ y ≠ x ∧ ¬ r ∣ y^m-1 := by
  have identity : W = ∏ a ∈ W.primeFactors, a := by
    refine (Nat.prod_primeFactors_pow_factorization nz).trans ?_
    apply Finset.prod_congr rfl
    intro a ha
    rw [Nat.factorization_eq_one_of_squarefree sf (Nat.prime_of_mem_primeFactors ha)
      (Nat.dvd_of_mem_primeFactors ha), pow_one]
  have eq := congrArg (fun n : ℕ => (n:ZMod r)) identity
  simp only [Nat.cast_prod] at eq
  have product : (∏ y ∈ W.primeFactors, (y:ZMod r)^m)=1 := by
    rw [Finset.prod_pow,← eq,total,one_pow]
  have iff1 (y : ℕ) (mem : y ∈ W.primeFactors) :
      r ∣ y^m-1 ↔ (y:ZMod r)^m=1 := by
    have pos : 1 ≤ y^m := Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors mem).pos
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub pos,Nat.cast_one,Nat.cast_pow,sub_eq_zero]
  by_contra! no
  apply off
  apply (iff1 x hx).mpr
  have only : (∏ y ∈ W.primeFactors, (y:ZMod r)^m)=(x:ZMod r)^m := by
    apply Finset.prod_eq_single_of_mem x hx
    intro y hy ne
    by_cases same : y=q
    · rw [same,fixed,one_pow]
    · exact (iff1 y hy).mp (no y hy same ne)
  exact only.symm.trans product

/-- Each surviving direct return beyond L_p uses an odd prime r of
the multiplier t. Unless r is 3, all off-identity contributions modulo
that very r have a distinct partner. -/
theorem direct_support {p q W : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (hp4 : p%4=1) (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (sf : Squarefree W) (pr : q.Prime) (div : q ∣ W)
    (miss : ¬ q ∣ 2*Nat.fib (p+1)-Nat.fib p)
    (hit : q ∣ 2*Nat.fib (2^(p-1)-1+1)-Nat.fib (2^(p-1)-1)) :
    ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ ((q-1)/2)/p ∧ p*r ∣ 2^(p-1)-1 ∧
      (r=3 ∨ ∀ x ∈ W.primeFactors, ∀ m : ℕ, ¬ r ∣ x^m-1 →
        ∃ y ∈ W.primeFactors, y ≠ q ∧ y ≠ x ∧ ¬ r ∣ y^m-1) := by
  obtain ⟨lo,_,_,pm,qo⟩ := factor_data pp hp hp4 hw hw2 hw3 pr div
  let n := 2^(p-1)-1
  let g := Nat.gcd ((q-1)/2) n
  have pos : 0 < (2:ℕ)^(p-1) := by positivity
  have ev : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
  have odd : Odd n := Nat.odd_iff.mpr (by dsimp [n];omega)
  have gn : g ∣ n := Nat.gcd_dvd_right _ _
  have gm : g ∣ (q-1)/2 := Nat.gcd_dvd_left _ _
  have hit' := (odd_compression pr lo odd (dvd_refl g) gn).mp hit
  have ne : g ≠ p := by intro e; rw [e] at hit';exact miss hit'
  have pg : p ∣ g := Nat.dvd_gcd pm (fermat_diff pp hp)
  let b := g/p
  have eb : p*b=g := Nat.mul_div_cancel' pg
  have bn : b ≠ 1 := by intro h;rw [h,mul_one] at eb;exact ne eb.symm
  obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd bn
  have rg := (Nat.mul_dvd_mul_left p rd).trans eb.dvd
  have h := rg.trans gn
  have rt : r ∣ ((q-1)/2)/p := (Nat.dvd_div_iff_mul_dvd pm).mpr (rg.trans gm)
  have ro := (odd.coprime_two_right.of_dvd_left ((dvd_mul_left r p).trans h)).odd_of_right
  refine ⟨r,rp,ro,rt,h,?_⟩
  by_cases three : r=3
  · exact .inl three
  right
  have rz : r ∣ q-1 := by
    have m := (dvd_mul_left r p).trans (rg.trans gm)
    rw [show q-1=2*((q-1)/2) by omega]
    exact dvd_mul_of_dvd_right m _
  have tw := (dvd_mul_left r p).trans h
  have pow : 2^p=2^(p-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel pp.pos]
  have rw1 : r ∣ W-1 := by
    have mult : r ∣ 3*(W-1) := by
      rw [show 3*(W-1)=n*2 by dsimp [n];omega]
      exact dvd_mul_of_dvd_left tw _
    exact (rp.dvd_mul.mp mult).resolve_left
      (fun dv => three ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp dv))
  have eq (z : ℕ) (hz : 0 < z) (d : r ∣ z-1) : (z:ZMod r)=1 := by
    rwa [← sub_eq_zero,← Nat.cast_one,← Nat.cast_sub hz,ZMod.natCast_eq_zero_iff]
  exact response sf (by omega) (eq W (by omega) rw1) (eq q pr.pos rz)

/-- Recover the extra constraints specific to a local exchange. -/
theorem swap_support {p q W : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (hp4 : p%4=1) (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (pr : q.Prime) (div : q ∣ W)
    (hit : q ∣ 2*Nat.fib (2^(p-1)+1+1)-Nat.fib (2^(p-1)+1)) :
    let j := Nat.gcd ((q-1)/2) (2^(p-1)+1)
    97 ≤ j ∧ 194*p < q ∧ q < 2^j ∧
      ∀ r a : ℕ, r.Prime → r ∣ j → 2^a ∣ p-1 → 2^(a+2) ∣ r-1 := by
  intro j
  obtain ⟨lo,_,dv,pm,qo⟩ := factor_data pp hp hp4 hw hw2 hw3 pr div
  have ev : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
  have odd : Odd (2^(p-1)+1) := Nat.odd_iff.mpr (by omega)
  have jm : j ∣ (q-1)/2 := Nat.gcd_dvd_left _ _
  have jd : j ∣ 2^(p-1)+1 := Nat.gcd_dvd_right _ _
  have localHit := (odd_compression pr lo odd (dvd_refl j) jd).mp hit
  let t := ((q-1)/2)/p
  have period : p*t=(q-1)/2 := Nat.mul_div_cancel' pm
  have eq : q=2*p*t+1 := by rw [mul_assoc,period];omega
  have cop : p.Coprime j := by
    rw [pp.coprime_iff_not_dvd]
    intro x
    have d := Nat.dvd_sub (x.trans jd) (fermat_diff pp hp)
    have pos : 0 < (2:ℕ)^(p-1) := by positivity
    rw [show 2^(p-1)+1-(2^(p-1)-1)=2 by omega] at d
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p)) d
  have jt : j ∣ t := cop.symm.dvd_of_dvd_mul_left (jm.trans period.symm.dvd)
  have low := exchange_floor hp hp4 pr dv eq jt jd localHit
  have tp : 0<t := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,mul_zero,zero_add] at eq
    exact pr.ne_one eq
  have bounds := lucas_bound (by omega : 0 < j)
  refine ⟨low,?_,(Nat.le_of_dvd bounds.1 localHit).trans_lt bounds.2,?_⟩
  · have large := Nat.mul_le_mul_left (2*p) (low.trans (Nat.le_of_dvd tp jt))
    rw [show 2*p*97=194*p by ring] at large
    omega
  · intro r a hr dr ha
    exact exchange_prime (by omega) (by omega) ha hr (dr.trans jd)

/-- The all-direct obstruction. The short L_p factors have already
been removed. Every remaining prime must have a supporting odd prime
in its multiplier, with a second factor for every failed return away
from the exceptional modulus 3. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p%4=1 →
    let W := (2^p+1)/3
    let R := W / Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
    let D := R.primeFactors.lcm (fun q => Nat.gcd ((q-1)/2) (2^(p-1)-1))
    ¬ W.Prime → Squarefree W → 2^((p-5)/4) < R →
    (∀ q : ℕ, q.Prime → q ∣ R →
      ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ ((q-1)/2)/p ∧ p*r ∣ 2^(p-1)-1 ∧
        (r=3 ∨ ∀ x ∈ W.primeFactors, ∀ m : ℕ, ¬ r ∣ x^m-1 →
          ∃ y ∈ W.primeFactors, y ≠ q ∧ y ≠ x ∧ ¬ r ∣ y^m-1)) →
    ¬ R ∣ 2*Nat.fib (D+1)-Nat.fib D

/-- The exchange obstruction. The residual B is determined by W.
A nontrivial B cannot divide the Lucas number at the common exchange
index J under the necessary restrictions on its prime factors. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p%4=1 →
    let W := (2^p+1)/3
    let R := W / Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
    let D := R.primeFactors.lcm (fun q => Nat.gcd ((q-1)/2) (2^(p-1)-1))
    let B := R / Nat.gcd R (2*Nat.fib (D+1)-Nat.fib D)
    let J := B.primeFactors.lcm (fun q => Nat.gcd ((q-1)/2) (2^(p-1)+1))
    ¬ W.Prime → Squarefree W → 2^((p-5)/4) < R → 1 < B →
    (∀ q : ℕ, q.Prime → q ∣ B →
      let j := Nat.gcd ((q-1)/2) (2^(p-1)+1)
      97 ≤ j ∧ 194*p < q ∧ q < 2^j ∧
      ∀ r a : ℕ, r.Prime → r ∣ j → 2^a ∣ p-1 → 2^(a+2) ∣ r-1) →
    ¬ B ∣ 2*Nat.fib (J+1)-Nat.fib J

theorem large_quotient {N A : ℕ} (nz : N ≠ 0) (no : ¬ N ∣ A) :
    1 < N / Nat.gcd N A := by
  have cut := Nat.mul_div_cancel' (Nat.gcd_dvd_left N A)
  by_contra! h
  rcases Nat.eq_zero_or_pos (N / Nat.gcd N A) with e|pos
  · rw [e,mul_zero] at cut;exact nz cut.symm
  · have e : N / Nat.gcd N A=1 := Nat.le_antisymm h pos
    rw [e,mul_one] at cut
    exact no (cut.symm.dvd.trans (Nat.gcd_dvd_right _ _))

/-- The two proposed hypotheses together are equivalent to excluding
a cover of all prime divisors by the two long odd Lucas indices. -/
theorem criteria_iff : (H1 ∧ H2) ↔
    ∀ p : ℕ, p.Prime → p%4=1 →
      let W := (2^p+1)/3
      let m := 2^(p-1)-1
      let n := 2^(p-1)+1
      ¬ W.Prime → Squarefree W → ¬ (∀ q : ℕ, q.Prime → q ∣ W →
        q ∣ 2*Nat.fib (m+1)-Nat.fib m ∨ q ∣ 2*Nat.fib (n+1)-Nat.fib n) := by
  constructor
  · rintro ⟨same,swap⟩ p pp hp4 W m n comp sf full
    obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
    have hi : 5 < p := by
      by_contra! h
      have eq : p=5 := by omega
      change ¬ ((2^p+1)/3).Prime at comp
      rw [eq] at comp
      exact comp (by decide)
    let R := W / Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
    let D := R.primeFactors.lcm (fun q => Nat.gcd ((q-1)/2) m)
    let B := R / Nat.gcd R (2*Nat.fib (D+1)-Nat.fib D)
    let J := B.primeFactors.lcm (fun q => Nat.gcd ((q-1)/2) n)
    have sub : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have bw : B ∣ R := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have size : 2^((p-5)/4) < R := residual_size hi hp4 hw
    have rn : R ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) size).ne'
    have rsf := sf.squarefree_of_dvd sub
    have lo (q : ℕ) (pr : q.Prime) (d : q ∣ R) : 5 < q :=
      (factor_data pp hp hp4 hw hw2 hw3 pr (d.trans sub)).1
    have ev : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
    have pos : 0 < (2:ℕ)^(p-1) := by positivity
    have om : Odd m := Nat.odd_iff.mpr (by dsimp [m];omega)
    have on : Odd n := Nat.odd_iff.mpr (by dsimp [n];omega)
    by_cases direct : R ∣ 2*Nat.fib (D+1)-Nat.fib D
    · apply same p pp hp4 comp sf size _ direct
      intro q pr d
      have dq := (leftover_iff sf pr).mp d
      exact direct_support pp hp hp4 hw hw2 hw3 sf pr dq.1 dq.2
        ((pool_iff rsf rn lo om).mpr direct q pr d)
    · have big : 1<B := large_quotient rn direct
      have exchanged : B ∣ 2*Nat.fib (J+1)-Nat.fib J :=
        (two_pools rsf rn lo om on).mp (fun q pr d => full q pr (d.trans sub))
      apply swap p pp hp4 comp sf size big _ exchanged
      intro q pr d
      have hit := (pool_iff (rsf.squarefree_of_dvd bw) ((lt_trans Nat.zero_lt_one big).ne' : B ≠ 0)
        (fun z zp dz => lo z zp (dz.trans bw)) on).mpr exchanged q pr d
      exact swap_support pp hp hp4 hw hw2 hw3 pr ((d.trans bw).trans sub) hit
  · intro reject
    constructor
    · intro p pp hp4 W R D comp sf size _ direct
      obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
      have lo (q : ℕ) (pr : q.Prime) (d : q ∣ W) : 5 < q :=
        (factor_data pp hp hp4 hw hw2 hw3 pr d).1
      have sub : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
      have ev : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
      have pos : 0 < (2:ℕ)^(p-1) := by positivity
      have om : Odd (2^(p-1)-1) := Nat.odd_iff.mpr (by omega)
      apply reject p pp hp4 comp sf
      apply (reduce_initial sf lo om (fermat_diff pp hp)).mpr
      intro q pr d
      exact .inl ((pool_iff (sf.squarefree_of_dvd sub) ((lt_of_le_of_lt (Nat.zero_le _) size).ne' : R ≠ 0)
        (fun z zp dz => lo z zp (dz.trans sub)) om).mpr direct q pr d)
    · intro p pp hp4 W R D B J comp sf size _ _ exchanged
      obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
      have lo (q : ℕ) (pr : q.Prime) (d : q ∣ W) : 5 < q :=
        (factor_data pp hp hp4 hw hw2 hw3 pr d).1
      have sub : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
      have ev : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
      have pos : 0 < (2:ℕ)^(p-1) := by positivity
      have om : Odd (2^(p-1)-1) := Nat.odd_iff.mpr (by omega)
      have on : Odd (2^(p-1)+1) := Nat.odd_iff.mpr (by omega)
      apply reject p pp hp4 comp sf
      apply (reduce_initial sf lo om (fermat_diff pp hp)).mpr
      exact (two_pools (sf.squarefree_of_dvd sub) ((lt_of_le_of_lt (Nat.zero_le _) size).ne' : R ≠ 0)
        (fun z zp dz => lo z zp (dz.trans sub)) om on).mpr exchanged

/-- Both directions for the exact imported step. In particular every
arithmetic counterexample produces a split prime-field configuration. -/
theorem exact_step : OMA.R_mo_91350_R1.H1 ↔ (H1 ∧ H2) := by
  rw [criteria_iff]
  constructor
  · intro upstream p pp hp4 W m n comp sf covered
    obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
    have ev : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
    have pos : 0 < (2:ℕ)^(p-1) := by positivity
    have om : Odd m := Nat.odd_iff.mpr (by dsimp [m];omega)
    have on : Odd n := Nat.odd_iff.mpr (by dsimp [n];omega)
    have split (q : ℕ) (pr : q.Prime) (d : q ∣ W) : IsSquare (5:ZMod q) := by
      have lo := (factor_data pp hp hp4 hw hw2 hw3 pr d).1
      exact (covered q pr d).elim (lucas_split pr lo om) (lucas_split pr lo on)
    obtain ⟨q,pr,d,a,b,s,t,direct,exchange⟩ := upstream p pp hp4 comp sf split
    obtain ⟨back,swap⟩ := moves pos ev s t
    exact (covered q pr d).elim (fun hit => direct (back.mpr hit))
      (fun hit => exchange (swap.mpr hit))
  · intro reject p pp hp4 comp sf split
    obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
    have ev : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
    have pos : 0 < (2:ℕ)^(p-1) := by positivity
    by_contra none
    apply reject p pp hp4 comp sf
    intro q pr d
    obtain ⟨a,b,s,t⟩ := roots pr (factor_data pp hp hp4 hw hw2 hw3 pr d).1 (split q pr d)
    obtain ⟨back,swap⟩ := moves pos ev s t
    by_contra miss
    exact none ⟨q,pr,d,a,b,s,t,fun e => miss (.inl (back.mp e)),
      fun e => miss (.inr (swap.mp e))⟩

theorem main : H1 → H2 → OMA.R_mo_91350_R1.H1 := by
  intro one two
  exact exact_step.mpr ⟨one,two⟩

end OMA.R_mo_91350_R1_H1_R1
