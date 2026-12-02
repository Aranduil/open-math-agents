import OMAStatements.S_mo_484769
import Mathlib
-- Credit: @Aranduil
-- The prime-pair construction and use of dyadic parameters build on
-- @PEIWEIWU-AYS's desk notes 918781 and 918884.
namespace OMA.R_mo_484769_R1
open OMA.S_mo_484769 Polynomial Finset

lemma fuel_stable (n k : ℕ) (hk : n ≤ k) : g k n = f n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases n with
    | zero => cases k <;> simp [f,g]
    | succ n =>
      cases k with
      | zero => omega
      | succ k =>
        simp only [f,g]
        apply prod_congr rfl
        intro p hp
        have pl := Nat.le_of_dvd (by omega : 0 < n+1) (Nat.dvd_of_mem_primeFactors hp)
        by_cases p2 : p=2
        · simp [p2]
        · simp only [if_neg p2]
          have pp := (Nat.prime_of_mem_primeFactors hp).two_le
          rw [ih (p-1) (by omega) k (by omega), ih (p-1) (by omega) n (by omega)]

lemma f_factors (n : ℕ) :
    f n = ∏ p ∈ n.primeFactors, (if p=2 then (X:ℤ[X]) else 1+f (p-1))^(n.factorization p) := by
  rw [← fuel_stable n (n+1) (by omega),g]
  apply prod_congr rfl
  intro p hp
  have ppos := (Nat.prime_of_mem_primeFactors hp).two_le
  have pl := Nat.le_of_mem_primeFactors hp
  rw [fuel_stable (p-1) n (by omega)]

lemma f_prime (p : ℕ) (hp : p.Prime) :
    f p = if p=2 then (X:ℤ[X]) else 1+f (p-1) := by
  rw [f_factors, hp.primeFactors,prod_singleton,hp.factorization_self,pow_one]

lemma f_prod (n : ℕ) : f n = n.factorization.prod (fun p e => (f p)^e) := by
  rw [f_factors]
  unfold Finsupp.prod
  apply prod_congr rfl
  intro p hp
  exact congrArg (fun z : ℤ[X] => z^(n.factorization p)) (f_prime p (Nat.prime_of_mem_primeFactors hp)).symm

lemma f_mul {a b : ℕ} (ha : 0<a) (hb : 0<b) : f (a*b) = f a*f b := by
  rw [f_prod (a*b),f_prod a,f_prod b,Nat.factorization_mul ha.ne' hb.ne']
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma f_one : f 1 = 1 := by rw [f_factors]; simp
lemma f_two : f 2 = X := by simp [f_prime 2 Nat.prime_two]
lemma f_pow {a : ℕ} (ha : 0 < a) (k : ℕ) : f (a^k) = f a ^k := by
  induction k with
  | zero => simp [f_one]
  | succ k ih => rw [pow_succ,pow_succ,f_mul (pow_pos ha k) ha,ih]

lemma eval_deriv_props (n : ℕ) (hn : 0 < n) :
    (f n).eval 2 = (n:ℤ) ∧ 0 ≤ (f n).derivative.eval 2 := by
  let S : Submonoid ℤ[X] :=
    { carrier := {P | 0 ≤ P.eval 2 ∧ 0 ≤ P.derivative.eval 2}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change 0 ≤ a.eval 2 ∧ 0 ≤ a.derivative.eval 2 at ha
        change 0 ≤ b.eval 2 ∧ 0 ≤ b.derivative.eval 2 at hb
        simp only [Set.mem_ofPred_eq,eval_mul,derivative_mul,eval_add]
        exact ⟨mul_nonneg ha.1 hb.1,add_nonneg (mul_nonneg ha.2 hb.1) (mul_nonneg ha.1 hb.2)⟩ }
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let Q (p : ℕ) := if p=2 then (X:ℤ[X]) else 1+f (p-1)
    have Qgood (p : ℕ) (hp : p ∈ n.primeFactors) : (Q p).eval 2 = p ∧ Q p ∈ S := by
      have hh := (Nat.prime_of_mem_primeFactors hp).two_le
      have pn := Nat.le_of_mem_primeFactors hp
      by_cases h2 : p=2
      · subst p; simp [Q,S]
      · obtain ⟨ev,der⟩ := ih (p-1) (by omega) (by omega)
        have ev' : (Q p).eval 2 = (p:ℤ) := by
          simp [Q,h2,ev,Nat.cast_sub (show 1≤p by omega)]
        refine ⟨ev', ?_⟩
        change 0 ≤ (Q p).eval 2 ∧ 0 ≤ (Q p).derivative.eval 2
        exact ⟨ev' ▸ Int.natCast_nonneg p, by simpa [Q,h2] using der⟩
    rw [f_factors]
    change (∏ p ∈ n.primeFactors, (Q p)^(n.factorization p)).eval 2 = _ ∧ _
    constructor
    · simp only [eval_prod,eval_pow]
      calc
        _ = ∏ p ∈ n.primeFactors,(p:ℤ)^(n.factorization p) := prod_congr rfl fun p hp => by rw [(Qgood p hp).1]
        _ = n := by exact_mod_cast Nat.prod_factorization_pow_eq_self hn.ne'
    · have hmem : ∏ p ∈ n.primeFactors,(Q p)^(n.factorization p) ∈ S :=
        S.prod_mem fun p hp => S.pow_mem (Qgood p hp).2 _
      exact hmem.2


lemma dyadic_derivative (k t q : ℕ) (ht : 0 < t) (hq : q.Prime)
    (eq : q = 2^(k+1)*t+1) :
    ((k:ℤ)+1)*((q:ℤ)-1) ≤ 2*(f q).derivative.eval 2 := by
  have large : 2 ≤ 2^(k+1)*t := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k+1 by omega)
    have := Nat.mul_le_mul_left (2^(k+1)) ht
    simpa using (by nlinarith : 2 ≤ 2^(k+1)*t)
  have qm : q-1 = 2^(k+1)*t := by omega
  rw [f_prime q hq,if_neg (by omega : q≠2),qm,
    f_mul (pow_pos (by decide) _) ht,f_pow (by decide : 0<2),f_two]
  simp only [derivative_add,derivative_one,zero_add,derivative_mul,
    derivative_X_pow,eval_add,eval_mul,eval_pow,eval_X,eval_C,
    Nat.add_sub_cancel,eval_deriv_props t ht |>.1]
  have zq : (q:ℤ) = 2^(k+1)*(t:ℤ)+1 := by exact_mod_cast eq
  rw [zq]
  push_cast
  have pos := mul_nonneg (show (0:ℤ) ≤ 2^(k+1) by positivity) (eval_deriv_props t ht).2
  rw [pow_succ] at *
  nlinarith

lemma wronskian_negative (d r q k t : ℕ) (hd : 0<d) (hr : 0<r) (ht : 0<t)
    (hq : q.Prime) (eq : q=2^(k+1)*t+1)
    (hk : 4*(f d).derivative.eval 2 < (k:ℤ)+1) : W d (r*q) < 0 := by
  have low := dyadic_derivative k t q ht hq eq
  have qtwo : (2:ℤ) ≤ q := by exact_mod_cast hq.two_le
  have qpos : (0:ℤ) < q-1 := by omega
  have hr' : (0:ℤ) < r := by exact_mod_cast hr
  have hd' : (1:ℤ) ≤ d := by exact_mod_cast hd
  have fd := (eval_deriv_props d hd).2
  have fr := (eval_deriv_props r hr).2
  have fq := (eval_deriv_props q hq.pos).2
  have eqr := (eval_deriv_props r hr).1
  have eqq := (eval_deriv_props q hq.pos).1
  have short : (f d).derivative.eval 2 * q < (f q).derivative.eval 2 := by
    have h := mul_lt_mul_of_pos_right hk qpos
    have p := mul_nonneg fd (show 0 ≤ (q:ℤ)-2 by omega)
    nlinarith
  unfold W
  rw [f_mul hr hq.pos,derivative_mul,eval_add,eval_mul,eval_mul,eqr,eqq]
  push_cast
  have h := mul_lt_mul_of_pos_left short hr'
  have pp := mul_nonneg (mul_nonneg hr'.le fq) (show 0 ≤ (d:ℤ)-1 by omega)
  have pp' := mul_nonneg (mul_nonneg fr (by omega : (0:ℤ)≤q)) (by omega : (0:ℤ)≤d)
  nlinarith

/-- Coprimality needs no separate congruence restrictions on the parameter:
the prime q is already larger than S-R. -/
lemma prime_pair (h R S k n : ℕ) (hh : 0<h) (hR : 0<R) (hrs : R<S) (hn : 0<n)
    (cop : R.Coprime S) (compat : f S = f R+f (S-R))
    (hk : 4*(f (S-R)).derivative.eval 2 < (k:ℤ)+1)
    (hp : (h*R*(2^(k+1)*n)+1).Prime) (hq : (h*S*(2^(k+1)*n)+1).Prime) :
    ∃ a b : ℕ, n < b ∧ 0 < a ∧ 0 < b ∧ ¬ (a+b).Prime ∧
      a.Coprime b ∧ W a b ≠ 0 ∧ f a+f b=f (a+b) := by
  let z := 2^(k+1)*n
  let p := h*R*z+1
  let q := h*S*z+1
  let D := S-R
  have zz : 0 < z := Nat.mul_pos (by positivity) hn
  have hs : 1 < S := by omega
  have ds : 0 < D := by dsimp [D]; omega
  have qt : q = 2^(k+1)*(h*S*n)+1 := by dsimp [q,z]; ring
  have aux {a : ℕ} (ha : 0<a) : 2 ≤ h*a*z := by
    have hz : 2 ≤ z := by
      have hpow := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k+1 by omega)
      have := Nat.mul_le_mul_left (2^(k+1)) hn
      dsimp [z]; nlinarith
    exact hz.trans (by simpa using Nat.mul_le_mul_right z (Nat.mul_pos hh ha))
  have ptrue : p.Prime := hp
  have qtrue : q.Prime := hq
  have pgt : 2 < p := by dsimp [p]; have := aux hR; omega
  have qgt : 2 < q := by dsimp [q]; have := aux (by omega : 0<S); omega
  have fp : f p = 1+f h*f R*f z := by
    rw [f_prime p ptrue,if_neg (by omega),show p-1=h*R*z by dsimp [p],
      f_mul (Nat.mul_pos hh hR) zz,f_mul hh hR]
  have fq : f q = 1+f h*f S*f z := by
    rw [f_prime q qtrue,if_neg (by omega),show q-1=h*S*z by dsimp [q],
      f_mul (Nat.mul_pos hh (by omega)) zz,f_mul hh (by omega)]
  have sum : D+R*q = S*p := by
    have e : D+R=S := Nat.sub_add_cancel hrs.le
    dsimp [p,q]
    calc
      D+R*(h*S*z+1) = D+R+S*(h*R*z) := by ring
      _ = S*(h*R*z+1) := by rw [e]; ring
  have sq : S < q := by
    have rr : 1 ≤ h*z := Nat.mul_pos hh zz
    have := Nat.mul_le_mul_left S rr
    dsimp [q]; nlinarith
  have nz : n < q := by
    have ez : n ≤ z := by simpa [z] using Nat.mul_le_mul_right n (pow_pos (by decide : 0<2) (k+1))
    have mult : z ≤ h*S*z := by simpa using Nat.mul_le_mul_right z (Nat.mul_pos hh (by omega : 0<S))
    dsimp [q]; omega
  have qb : q ≤ R*q := by simpa using Nat.mul_le_mul_right q hR
  refine ⟨D,R*q,lt_of_lt_of_le nz qb,ds,by positivity,?_,?_,?_,?_⟩
  · rw [sum]
    exact Nat.not_prime_mul (by omega) ptrue.ne_one
  · exact (Nat.coprime_sub_self_left hrs.le |>.mpr cop.symm).mul_right
      (qtrue.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ds (by dsimp [D];omega))).symm
  · exact (wronskian_negative D R q k (h*S*n) ds hR
      (Nat.mul_pos (Nat.mul_pos hh (by omega)) hn) qtrue qt hk).ne
  · rw [sum,f_mul hR qtrue.pos,f_mul (by omega) ptrue.pos,fp,fq,compat]
    dsimp [D]
    ring

/-- The five previously known geometric Mersenne slopes are maximal within
that construction. A multiple of six in the exponent introduces the factor
9 in the integer and the repeated factor (X+1)^2 in its polynomial. -/
lemma mersenne_bad {k : ℕ} (hk : 0 < k) (hd : 6 ∣ k) :
    (X-1)*f (2^k-1) ≠ (X:ℤ[X])^k-1 := by
  intro eq
  have pm : 1 < 2^k := Nat.one_lt_pow hk.ne' (by decide)
  have dv : 9 ∣ 2^k-1 := by
    obtain ⟨l,hl⟩ := hd
    have e : 2^k ≡ 1 [MOD 9] := by
      rw [hl,pow_mul]
      simpa only [one_pow] using (show 2^6 ≡ 1 [MOD 9] by decide).pow l
    change 2^k%9=1 at e
    omega
  obtain ⟨m,hm⟩ := dv
  have mp : 0 < m := by omega
  have f3 : f 3 = 1+X := by rw [f_prime 3 (by decide)]; norm_num [f_two]
  have f9 : f 9 = (1+X)^2 := by rw [show 9=3^2 by decide,f_pow (by decide),f3]
  rw [hm,f_mul (by decide) mp,f9] at eq
  have eq' : (X:ℤ[X])^k-1 = (1+X)^2*((X-1)*f m) := by rw [← eq]; ring
  have deriv := congrArg (fun P : ℤ[X] => P.derivative.eval (-1)) eq'
  simp [derivative_mul,derivative_pow] at deriv
  exact hk.ne' deriv

lemma mersenne_diff {i j : ℕ} (ij : i < j)
    (hi : (X-1)*f (2^i-1)=(X:ℤ[X])^i-1)
    (hj : (X-1)*f (2^j-1)=(X:ℤ[X])^j-1)
    (hc : f (2^j-1)=f (2^i-1)+f ((2^j-1)-(2^i-1))) :
    ¬ 6 ∣ j-i := by
  have pp : 0 < 2^i := by positivity
  have qq : 0 < 2^j := by positivity
  have rr : 1 < 2^(j-i) := Nat.one_lt_pow (by omega) (by decide)
  have add : 2^j = 2^i*2^(j-i) := by rw [← pow_add]; congr 1; omega
  have ds : (2^j-1)-(2^i-1) = 2^i*(2^(j-i)-1) := by rw [Nat.mul_sub,←add]; omega
  rw [ds,f_mul pp (by omega),f_pow (by decide : 0 < 2),f_two] at hc
  rw [hc,mul_add,hi] at hj
  have xj : (X:ℤ[X])^j = X^i*X^(j-i) := by rw [←pow_add]; congr 1; omega
  rw [xj] at hj
  intro bad
  apply mersenne_bad (by omega) bad
  apply mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R:=ℤ)))
  linear_combination hj

theorem geometric_mersenne_bound (s : Finset ℕ) (pos : ∀ i ∈ s, 0 < i)
    (geom : ∀ i ∈ s, (X-1)*f (2^i-1)=(X:ℤ[X])^i-1)
    (compat : ∀ i ∈ s, ∀ j ∈ s, i < j → f (2^j-1)=f (2^i-1)+f ((2^j-1)-(2^i-1))) :
    s.card ≤ 5 := by
  let code (i : s) : Fin 5 := ⟨(i:ℕ)%6-1, by have := Nat.mod_lt (i:ℕ) (by decide : 0 < 6); omega⟩
  have nonzero (i : s) : (i:ℕ)%6 ≠ 0 := by
    intro hz
    exact mersenne_bad (pos i i.2) (Nat.dvd_of_mod_eq_zero hz) (geom i i.2)
  have not_lt (i j : s) (ij : (i:ℕ) < j) (h : code i=code j) : False := by
    have e := congrArg Fin.val h
    change (i:ℕ)%6-1=(j:ℕ)%6-1 at e
    have ni := nonzero i
    have nj := nonzero j
    apply mersenne_diff ij (geom i i.2) (geom j j.2) (compat i i.2 j j.2 ij)
    omega
  have inj : Function.Injective code := by
    intro i j h
    apply Subtype.ext
    rcases lt_trichotomy (i:ℕ) j with hlt|heq|hlt
    · exact (not_lt i j hlt h).elim
    · exact heq
    · exact (not_lt j i hlt h.symm).elim
  simpa using Fintype.card_le_of_injective code inj

/-- If all Ts+1 are prime, a single scaling and shift adjoins the slope 1
and increases the size of a compatible positive family by one. -/
theorem lift_compatible (A : Finset ℕ) (T : ℕ) (hT : 2 ≤ T) (pos : ∀ a ∈ A, 0<a)
    (compatible : ∀ a ∈ A, ∀ b ∈ A, a<b → f b=f a+f (b-a))
    (pr : ∀ a ∈ A, (T*a+1).Prime) :
    let B := insert 1 (A.image (fun a => T*a+1))
    B.card=A.card+1 ∧ ∀ x ∈ B, ∀ y ∈ B, x<y → f y=f x+f (y-x) := by
  let L (a : ℕ) := T*a+1
  have gt (a : ℕ) (ha : a ∈ A) : 2 < L a := by
    have := Nat.mul_le_mul_left T (pos a ha)
    dsimp [L]; omega
  have split (a : ℕ) (ha : a ∈ A) : f (L a)=1+f T*f a := by
    rw [f_prime (L a) (pr a ha),if_neg (by have := gt a ha;omega),
      show L a-1=T*a by rfl,f_mul (by omega) (pos a ha)]
  have inj : Function.Injective L := by
    intro a b e
    have : T*a=T*b := by simpa [L] using e
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<T) this
  have miss : 1 ∉ A.image L := by
    rintro h
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp h
    have := gt a ha
    omega
  change (insert 1 (A.image L)).card=_ ∧ _
  constructor
  · rw [card_insert_of_notMem miss,card_image_of_injective _ inj]
  · intro x hx y hy xy
    change x ∈ insert 1 (A.image L) at hx
    change y ∈ insert 1 (A.image L) at hy
    rcases mem_insert.mp hy with rfl|hy
    · rcases mem_insert.mp hx with rfl|hx
      · omega
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        have := gt a ha
        omega
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rcases mem_insert.mp hx with rfl|hx
    · rw [split b hb,show L b-1=T*b by rfl,f_one,f_mul (by omega) (pos b hb)]
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      have ab : a<b := Nat.lt_of_mul_lt_mul_left (by simpa [L] using xy : T*a<T*b)
      have dif : L b-L a=T*(b-a) := by dsimp [L];rw [Nat.mul_sub];omega
      rw [split b hb,split a ha,dif,f_mul (by omega) (by omega),compatible a ha b hb ab]
      ring

lemma normalize_pair {a b : ℕ} (ha : 0<a) (hab : a<b) (e : f b = f a+f (b-a)) :
    ∃ h R S : ℕ, 0<h ∧ 0<R ∧ R<S ∧ R.Coprime S ∧ a=h*R ∧ b=h*S ∧
      S-R ≤ b ∧ f S=f R+f (S-R) := by
  let h := a.gcd b
  let R := a/h
  let S := b/h
  have hp : 0<h := Nat.gcd_pos_of_pos_left b ha
  have ar : h*R=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have bs : h*S=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have rr : 0<R := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hp
  have rs : R<S := Nat.lt_of_mul_lt_mul_left (by simpa only [ar,bs] using hab : h*R<h*S)
  have dr : 0<S-R := by omega
  have dprod : b-a=h*(S-R) := by rw [← bs,← ar,Nat.mul_sub]
  have dh : f h ≠ 0 := by
    intro hz
    have := (eval_deriv_props h hp).1
    rw [hz,eval_zero] at this
    exact (by exact_mod_cast hp.ne' : (h:ℤ) ≠ 0) this.symm
  refine ⟨h,R,S,hp,rr,rs,Nat.coprime_div_gcd_div_gcd hp,ar.symm,bs.symm,
      (Nat.sub_le S R).trans (Nat.div_le_self b h),?_⟩
  rw [dprod, ← ar, ← bs,f_mul hp rr,f_mul hp (by omega : 0<S),f_mul hp dr,←mul_add] at e
  exact mul_left_cancel₀ dh e

/-- A finite configuration problem. The identity can be checked in integer
polynomial arithmetic for each of the 1225 pairs of proposed slopes. -/
def H1 : Prop := ∃ s : Fin 50 → ℕ, StrictMono s ∧ (∀ i, 0 < s i) ∧
    ∀ i j, i < j → f (s j) = f (s i) + f (s j - s i)

/-- The specialized analytic input is Ford's DHL*(50;2) (Lemma 2 of
"Solutions of φ(n)=φ(n+k) and σ(n)=σ(n+k)"). These distinct positive-slope
forms are admissible, since their common constant term is 1. -/
def H2 : Prop := ∀ s : Fin 50 → ℕ, StrictMono s → (∀ i, 0 < s i) →
    ∀ k B : ℕ, ∃ n : ℕ, B<n ∧ ∃ i j : Fin 50, i<j ∧
      (s i*(2^(k+1)*n)+1).Prime ∧ (s j*(2^(k+1)*n)+1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_484769.main := by
  rintro ⟨s,incr,positive,compat⟩ two
  let M := ∑ i, s i
  let k := ∑ d ∈ range (M+1), (4*(f d).derivative.eval 2).natAbs
  by_contra nf
  have fin := Set.not_infinite.mp nf
  obtain ⟨B,hB⟩ := (fin.image Prod.snd).bddAbove
  obtain ⟨n,hn,i,j,ij,pi,pj⟩ := two s incr positive k B
  obtain ⟨h,R,S,hh,rr,rs,cs,eqi,eqj,ds,ok⟩ :=
    normalize_pair (positive i) (incr ij) (compat i j ij)
  have sj : s j ≤ M := Finset.single_le_sum (fun i _ => Nat.zero_le (s i)) (Finset.mem_univ j)
  have dk : (4*(f (S-R)).derivative.eval 2).natAbs ≤ k :=
    Finset.single_le_sum (f:=fun d : ℕ => (4*(f d).derivative.eval 2).natAbs)
      (fun d _ => Nat.zero_le _) (Finset.mem_range.mpr ((ds.trans sj).trans_lt (Nat.lt_succ_self M)))
  have hk : 4*(f (S-R)).derivative.eval 2 < (k:ℤ)+1 := by
    have v := Int.le_natAbs (a:=4*(f (S-R)).derivative.eval 2)
    exact lt_of_le_of_lt (v.trans (Int.ofNat_le.mpr dk)) (by omega)
  rw [eqi] at pi
  rw [eqj] at pj
  obtain ⟨a,b,nb,ha,hb,hc,cop,wr,eqf⟩ := prime_pair h R S k n hh rr rs (by omega) cs ok hk pi pj
  have t := hB (show b ∈ Prod.snd '' {t : ℕ × ℕ | 0 < t.1 ∧ 0 < t.2 ∧ ¬ (t.1+t.2).Prime ∧
      t.1.Coprime t.2 ∧ W t.1 t.2 ≠ 0 ∧ f t.1+f t.2=f (t.1+t.2)} from
    ⟨(a,b),⟨ha,hb,hc,cop,wr,eqf⟩,rfl⟩)
  omega

end OMA.R_mo_484769_R1
