import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- Reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1 of step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1
-- Credit: @a458312

/-!
Five distinct odd primes, with all exponents off 3 at least two.

The exceptional equality in the threshold argument is impossible.
For a last exponent of two a quadratic identity would force a small
positive multiple of a much larger prime power. This supplies a uniform
height bound, independent of the original cutoff. Combining local
moment losses gives 3000 φ(n) < 1499 n, and 2304 φ(n) < 1151 n without 5.

Write the primes in increasing order as 3, x, r, p, q. Recover q by
division, then test the exponent of 3 by a second division. Keep the
modulo-three and parity restrictions, then split the bounded remainder test into
the case without 5 and three ranges of r when x = 5.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma size {x : ℕ} (pr : x.Prime) (o : Odd x) :
    3 ≤ x ∧ (x ≠ 3 → 5 ≤ x) := by
  have := pr.two_le
  obtain ⟨k,rfl⟩ := o
  omega

set_option maxHeartbeats 8200000 in
set_option maxRecDepth 3500 in
lemma cutoff :
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let nearW (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let nearG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let fee (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  let Exact (s : Finset ℕ) (e : ℕ → ℕ) :=
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))
  let _Level (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) :=
    (∏ i ∈ s, nearW i (e i) t) + (∏ i ∈ s, nearG i (e i) t) =
      2*(∏ i ∈ s, fee i (e i) t)
  let Good (s : Finset ℕ) (e : ℕ → ℕ) :=
    ∀ x ∈ s, Nat.Prime x ∧ Odd x ∧ 0 < e x ∧ (x≠3 → 2 ≤ e x)
  let Away (s : Finset ℕ) (e : ℕ → ℕ) :=
    ∀ p ∈ s, (∏ i ∈ s.erase p, moment i (e i+1)) ≠
      (p-1)*(∏ i ∈ s.erase p, geom i (e i+1))
  ∀ {s : Finset ℕ} {e : ℕ → ℕ}, s.card = 5 → Good s e → Away s e → Exact s e →
        ∀ t : ℕ, (∃ x ∈ s, t ≤ x^e x) → t ≤ 15*(∏ i ∈ s, fee i (e i) t) := by
  intro moment geom scale nearW nearG fee Exact Level Good Away
  let Outer (x i t : ℕ) := 3 ≤ x ∧ 0 < i ∧ (5 ≤ x → 2 ≤ i) ∧ ¬ (x < t ∧ t ≤ x^i)
  let Touch (p r A B Z f : ℕ) :=
    p*((r+1)*(p-1)-1)*A*(f+1) + p*(p-1)*B = 2*((r+1)*(p-1)^2*Z*(f+1))
  let Last (M G Z q f : ℕ) :=
    M*moment q (f+1)+G*geom q (f+1)=2*Z*scale q f
  -- Five odd primes with exponents at least two off 3.

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/2198914bfb6fcd5b1e4b73d35d832a100822d0db/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H4.R1.lean
  -- Credit: @a458312

  -- The two telescoping identities also underlie LastDivisor.identities.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbad75bd9108519e917624c8a24d87c542f54638/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean
  have telescoping {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
      (p-1)*geom p (e+1) + 1 = p*p^e ∧
      (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e := by
    obtain ⟨q,hq⟩ : ∃ q, p = q+1 := ⟨p-1,by omega⟩
    subst p
    simp only [Nat.add_sub_cancel,geom,moment,scale]
    induction e with
    | zero => simp
    | succ e ih =>
      rw [sum_range_succ,sum_range_succ (fun i => (q+1)^i*(i+1)),pow_succ]
      constructor
      · linarith only [ih.1]
      · linarith only [ih.2]

  have scale_pos {p : ℕ} (hp : 3 ≤ p) (e : ℕ) : 0 < scale p e := by
    unfold scale
    positivity

  have coarse {p e : ℕ} (hp : 3 ≤ p) (he : 0 < e) :
      scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have qa : 0 < moment p (j+1) := by
      unfold moment
      rw [sum_range_succ]
      positivity
    have qb : 0 < geom p (j+1) := by
      unfold geom
      rw [sum_range_succ]
      positivity
    have qb' : geom p (j+1+1) ≤ scale p (j+1) := by
      obtain ⟨b,_⟩ := telescoping hp (j+1)
      have h := Nat.mul_le_mul_right (p^(j+1)) (show p ≤ (p-1)*(j+1+1) by
        have := Nat.mul_le_mul_left (p-1) (show 2 ≤ j+1+1 by omega)
        omega)
      apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
      unfold scale
      linarith only [h,b]
    refine ⟨?_,?_,qb'⟩
    · unfold moment at *
      rw [sum_range_succ,mul_comm _ (j+1+1)]
      exact Nat.lt_add_of_pos_left qa
    · unfold geom at *
      rw [sum_range_succ]
      exact Nat.lt_add_of_pos_left qb

  have local_ratio {x e : ℕ} (hx : 3 ≤ x) (he : 0 < e) :
      3*(e+1)*geom x (e+1) ≤ 4*moment x (e+1) ∧
      (5 ≤ x → 2 ≤ e → 11*geom x (e+1) ≤ 4*moment x (e+1)) := by
    obtain ⟨g,m⟩ := telescoping hx e
    have v : (x-1)*moment x (e+1) + geom x (e+1) =
        (e+1)*((x-1)*geom x (e+1)+1) := by
      rw [m,g]
      unfold scale
      ring
    constructor
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < x-1 by omega)
      have h : 4 ≤ (e+1)*(x-1) := Nat.mul_le_mul (show 2 ≤ e+1 by omega) (show 2 ≤ x-1 by omega)
      linarith only [v,Nat.mul_le_mul_right (geom x (e+1)) h,Nat.zero_le e]
    intro hl h2
    apply Nat.le_of_mul_le_mul_left _ (show 0 < x-1 by omega)
    have h : 3*(x-1) ≤ (e+1)*(x-1) := Nat.mul_le_mul_right _ (by omega)
    linarith only [v,Nat.mul_le_mul_right (geom x (e+1)) h,Nat.zero_le e,
      Nat.mul_le_mul_right (geom x (e+1)) (show 4 ≤ x-1 by omega)]

  -- Uniform bounds for a prime outside the middle range of a cutoff.

  have outer_early {x i t : ℕ} (d : Outer x i t) (h : x<t) :
      nearW x i t = moment x (i+1) ∧ nearG x i t = geom x (i+1) ∧
      fee x i t = scale x i := by
    have n : ¬ t ≤ x^i := fun u => d.2.2.2 ⟨h,u⟩
    simp [nearW,nearG,fee,n,h.not_ge]

  have outer_basic {x i t : ℕ} (d : Outer x i t) :
      0 < nearG x i t ∧ nearG x i t ≤ fee x i t ∧
      3*(i+1)*nearG x i t ≤ 4*nearW x i t ∧
      (5 ≤ x → 11*nearG x i t ≤ 4*nearW x i t) := by
    rcases le_or_gt t x with h|h
    · have := d.2.2.1
      simp only [nearG,nearW,fee,if_pos h]
      omega
    obtain ⟨g,f,u⟩ := (outer_early d) h
    rw [g,f,u]
    obtain ⟨a,b,c⟩ := coarse d.1 d.2.1
    have p := local_ratio d.1 d.2.1
    exact ⟨(Nat.zero_le _).trans_lt b,c,p.1,fun v => p.2 v (d.2.2.1 v)⟩

  have outer_high {x i t w : ℕ} (d : Outer x i t) (h : w ≤ x) :
      (w-1)*nearW x i t ≤ w*fee x i t := by
    rcases le_or_gt t x with m|m
    · simp only [nearW,fee,if_pos m]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have z : (w-1)*x ≤ w*(x-1) := by rw [Nat.sub_mul,Nat.mul_sub];omega
    rw [((outer_early d) m).1,((outer_early d) m).2.2]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < x-1 by have := d.1; omega)
    have a : (x-1)*moment x (i+1) ≤ x*scale x i :=
      (Nat.le_add_right _ _).trans_eq (telescoping d.1 i).2
    linarith only [Nat.mul_le_mul_right (scale x i) z,Nat.mul_le_mul_left (w-1) a]

  have short_geom {x i p : ℕ} (low : 3 ≤ x) (hi : x ≤ p) :
      geom x (i+1) ≤ 2*p^i := by
    have a := (telescoping low i).1
    apply Nat.le_trans _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hi i))
    apply Nat.le_of_mul_le_mul_left _ (show 0 < x-1 by omega)
    linarith only [a,Nat.mul_le_mul_right (x^i) (show x ≤ (x-1)*2 by omega)]

  -- Price of the three completed factors compared to the middle prime.

  have triple_size {i j k : ℕ} (a : 1 ≤ i) (b : 2 ≤ j) (c : 2 ≤ k) :
      3*(i+j+k) ≤ (i+1)*(j+1)*(k+1) := by
    have t := Nat.mul_le_mul (show 2 ≤ i+1 by omega) (show 3 ≤ j+1 by omega)
    have d := Nat.sub_add_cancel c
    have e := Nat.mul_le_mul_right (k-2) t
    linarith only [d,e,congrArg (fun y => (i+1)*(j+1)*y) d,
      Nat.mul_le_mul a b,c]

  have local_price {a b c i j k t p f : ℕ}
      (da : Outer a i t) (db : Outer b j t) (dc : Outer c k t)
      (b0 : 5 ≤ b) (c0 : 5 ≤ c) (hf : 2 ≤ f)
      (w : nearW a i t*nearW b j t*nearW c k t*(f+1) ≤
        (p-1)*(nearG a i t*nearG b j t*nearG c k t)) :
      36 ≤ p ∧ 3*(i+j+k) < p := by
    obtain ⟨pa,_,ra,_⟩ := (outer_basic da)
    obtain ⟨pb,_,rb,lb⟩ := (outer_basic db)
    obtain ⟨pc,_,rc,lc⟩ := (outer_basic dc)
    have nz := Nat.mul_pos (Nat.mul_pos pa pb) pc
    have ha : 6*nearG a i t ≤ 4*nearW a i t := (Nat.mul_le_mul_right _
      (show 6 ≤ 3*(i+1) by have := da.2.1; omega)).trans ra
    have m := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha (lb b0)) (lc c0))
      (show 3 ≤ f+1 by omega)
    have cut : 2178 ≤ 64*(p-1) := by
      apply Nat.le_of_mul_le_mul_right _ nz
      linarith only [w,m]
    have z := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ra rb) rc)
      (show 3 ≤ f+1 by omega)
    have cap : 81*((i+1)*(j+1)*(k+1)) ≤ 64*(p-1) := by
      apply Nat.le_of_mul_le_mul_right _ nz
      linarith only [w,z]
    have sm := triple_size da.2.1 (db.2.2.1 b0) (dc.2.2.1 c0)
    omega

  have scale_separate {p e i j k B : ℕ} (p0 : 36 ≤ p) (e0 : p ≤ e+1)
      (cut : 3*(i+j+k)<p) (bound : B ≤ 8*p^(i+j+k)) :
      3*B^2 < p^e := by
    have lt : 3*8^2 < p^2 :=
      lt_of_lt_of_le (by decide : 3*8^2<36^2) (Nat.pow_le_pow_left p0 _)
    have hp : 0 < p := by omega
    calc
      _ ≤ 3*(8*p^(i+j+k))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
      _ = 3*8^2*(p^(i+j+k))^2 := by ring
      _ < p^2*(p^(i+j+k))^2 := Nat.mul_lt_mul_of_pos_right lt (by positivity)
      _ = p^(2+(i+j+k)*2) := by rw [pow_add p 2,pow_mul]
      _ ≤ p^e := Nat.pow_le_pow_right hp (by omega)

  -- The three smallest other primes lie strictly below the middle prime.

  have close_ratio {p r A B Z f : ℕ} (p0 : 3 ≤ p) (h : p ≤ r+1)
      (hf : 2 ≤ f) (bz : B ≤ Z) (eq : Touch p r A B Z f) :
      6*(p-1)*Z ≤ 3*p*A + Z := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (r+1)*(p-1)*(f+1) by
      have : 0 < p-1 := by omega
      positivity)
    have x : p*3 ≤ (r+1)*(f+1) := Nat.mul_le_mul h (by omega)
    have t := Nat.mul_le_mul_right (p-1) (Nat.mul_le_mul x bz)
    have w := Nat.mul_le_mul_left p (Nat.sub_le ((r+1)*(p-1)) 1)
    unfold Touch at eq
    linarith only [eq,t,Nat.mul_le_mul_right (A*(f+1)) w]

  have force_early {p A Z : ℕ} (h : 36 ≤ p) (pos : 0 < Z)
      (z : 6*(p-1)*Z ≤ 3*p*A + Z) (v : 8*(p-1)*A ≤ 15*p*Z) : False := by
    have cmp : 45*p*p+8*(p-1) < 48*(p-1)*(p-1) := by
      obtain ⟨i,rfl⟩ : ∃ i, p=i+1 := ⟨p-1,by omega⟩
      simp only [Nat.add_sub_cancel]
      linarith only [Nat.mul_le_mul_right i (show 100 ≤ 3*i by omega),h]
    linarith only [Nat.mul_le_mul_left (8*(p-1)) z,Nat.mul_le_mul_left (3*p) v,
      Nat.mul_lt_mul_of_pos_right cmp pos]

  have last_before {a b c i j k t p r f : ℕ}
      (da : Outer a i t) (db : Outer b j t) (dc : Outer c k t) (b0 : 5 ≤ b)
      (p0 : 36 ≤ p) (h : p ≤ r+1) (hf : 2 ≤ f)
      (eq : Touch p r (nearW a i t*nearW b j t*nearW c k t)
        (nearG a i t*nearG b j t*nearG c k t) (fee a i t*fee b j t*fee c k t) f) :
      c < p := by
    by_contra! hpc
    have cmp := Nat.mul_le_mul (Nat.mul_le_mul ((outer_high da) da.1) ((outer_high db) b0)) ((outer_high dc) hpc)
    have bound := Nat.mul_le_mul (Nat.mul_le_mul (outer_basic da).2.1 (outer_basic db).2.1) (outer_basic dc).2.1
    have pos := Nat.mul_pos (Nat.mul_pos (outer_basic da).1 (outer_basic db).1) (outer_basic dc).1
    have z := close_ratio (by omega) h hf bound eq
    apply force_early p0 (pos.trans_le bound) z
    norm_num only [Nat.reduceSub] at cmp
    linarith only [cmp]

  -- When the last exponent is two the last-prime equation yields a small positive multiple of a huge prime power.

  have extract_carry {q M G T : ℕ} (q0 : 0 < q) (mp : 0 < M) (_gp : 0 < G)
      (eq : T*q^2 = (2*M+G)*q+(M+G)) :
      ∃ m l : ℕ, 0 < m ∧ m+l = T ∧ m*M+m^2 = l*(M+G) := by
    have v : (2*M+G) < T*q := by
      apply Nat.lt_of_mul_lt_mul_right (a:=q)
      linarith only [eq,mp]
    let m := T*q-(2*M+G)
    have w : m+(2*M+G)=T*q := Nat.sub_add_cancel v.le
    have x : m*q=M+G := by linarith only [eq,congrArg (fun z => z*q) w]
    have z : m ≤ T := by
      apply Nat.le_of_mul_le_mul_right _ q0
      omega
    let l := T-m
    have y : m+l=T := Nat.add_sub_of_le z
    refine ⟨m,l,by unfold m;omega,y,?_⟩
    linarith only [congrArg (fun z => z*(M+G)) y,congrArg (fun z => z*T) x,
      congrArg (fun z => z*m) w]

  have carry_dvd {m l A B U M G d P : ℕ}
      (wm : d^2*M=P*U+A) (wg : d*G+B=P*B)
      (ab : A ≤ d*B) (eq : m*M+m^2=l*(M+G)) :
      P ∣ (d*m)^2 + (m*A+l*(d*B-A)) := by
    let z := (d*m)^2+(m*A+l*(d*B-A))
    have a : P*(m*U)+z=P*(l*(U+d*B)) := by
      unfold z
      linarith only [congrArg (fun u => u*m) wm,congrArg (fun u => u*l) wm,
        congrArg (fun u => u*l*d) wg,congrArg (fun u => d^2*u) eq,
        congrArg (fun u => u*l) (Nat.sub_add_cancel ab)]
    change P ∣ z
    apply (Nat.dvd_add_iff_right (dvd_mul_right P (m*U))).mpr
    rw [a]
    exact dvd_mul_right P _

  have no_quadratic {q M G A B U d P T : ℕ} (q0 : 0 < q) (d0 : 0 < d)
      (mp : 0 < M) (gp : 0 < G) (wm : d^2*M=P*U+A) (wg : d*G+B=P*B)
      (size : 3*B^2 < P) (ab : A ≤ d*B) (cap : d*T ≤ B)
      (eq : T*q^2 = (2*M+G)*q+(M+G)) : False := by
    obtain ⟨m,l,m0,rfl,c⟩ := extract_carry q0 mp gp eq
    have dv := carry_dvd wm wg ab c
    have pos : 0 < (d*m)^2+(m*A+l*(d*B-A)) := by positivity
    have low := Nat.le_of_dvd pos dv
    have u : d*m ≤ B := (Nat.mul_le_mul_left d (Nat.le_add_right m l)).trans cap
    linarith only [low,size,Nat.pow_le_pow_left u 2,Nat.mul_le_mul_right B cap,
      Nat.mul_le_mul_left m ab,Nat.mul_le_mul_left l (Nat.sub_le (d*B) A),Nat.zero_le (B^2)]

  -- Expansion of a single middle factor at a saturated cutoff.

  have expand_middle {p : ℕ} (p0 : 3 ≤ p) (r A B : ℕ) :
      (p-1)^2*(A*moment p (r+1)) = (p*p^r)*(A*((r+1)*(p-1)-1))+A ∧
      (p-1)*(B*geom p (r+1))+B = (p*p^r)*B := by
    obtain ⟨g,m⟩ := telescoping p0 r
    have pos : 1 ≤ (r+1)*(p-1) := Nat.mul_pos (Nat.succ_pos _) (by omega)
    unfold scale at m
    constructor
    · linarith only [congrArg (fun y => y*A) g,congrArg (fun y => y*(p-1)*A) m,
        congrArg (fun y => y*(p*p^r)*A) (Nat.sub_add_cancel pos)]
    linarith only [congrArg (fun y => y*B) g]

  have difference {p r A B Z f T : ℕ} (p0 : 3 ≤ p) (sat : Touch p r A B Z f)
      (eq : (A*moment p (r+1))*(f+1)+B*geom p (r+1)+T = 2*(Z*scale p r)*(f+1)) :
      (p-1)^2*T + (f+1)*A = (p-1)*B := by
    obtain ⟨u,v⟩ := expand_middle p0 r A B
    unfold Touch at sat
    unfold scale at eq
    linarith only [congrArg (fun y => y*(f+1)) u,congrArg (fun y => y*(p-1)) v,
      congrArg (fun y => y*p^r) sat, congrArg (fun y => (p-1)^2*y) eq]

  -- The top two coefficients at the last prime, and the divisibility of the constant term.

  have top_coefficient {M G Z q f : ℕ} (q0 : 3 ≤ q) (mp : 0 < M) (f0 : 2 ≤ f)
      (eq : Last M G Z q f) :
      ∃ T : ℕ, M*(f+1)+G+T=2*Z*(f+1) ∧ T*q^f=M*moment q f+G*geom q f ∧ M+G<T*q := by
    have full : (M*(f+1)+G)*q^f+(M*moment q f+G*geom q f)=2*Z*(f+1)*q^f := by
      unfold Last moment geom scale at eq
      rw [sum_range_succ,sum_range_succ] at eq
      unfold moment geom
      linarith only [eq]
    have h : M*(f+1)+G ≤ 2*Z*(f+1) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < q^f from Nat.pow_pos (by omega))
      exact (Nat.le_add_right _ _).trans_eq full
    obtain ⟨T,ht⟩ := Nat.exists_eq_add_of_le h
    have bot : T*q^f = M*moment q f+G*geom q f := by
      rw [ht,add_mul _ T] at full
      exact (Nat.add_left_cancel full).symm
    refine ⟨T,ht.symm,bot,?_⟩
    obtain ⟨l,rfl⟩ : ∃ l, f=l+1 := ⟨f-1,by omega⟩
    have qp : 0 < q^l := Nat.pow_pos (by omega)
    apply Nat.lt_of_mul_lt_mul_right (a:=q^l)
    have m : q^l*2 ≤ moment q (l+1) := by
      unfold moment
      rw [sum_range_succ]
      exact (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_add_left _ _)
    have g : q^l ≤ geom q (l+1) := by
      unfold geom
      rw [sum_range_succ]
      exact Nat.le_add_left _ _
    rw [pow_succ] at bot
    linarith only [bot,Nat.mul_le_mul_left M m,Nat.mul_le_mul_left G g,Nat.mul_pos mp qp]

  have constant_term {M G Z q f : ℕ} (q0 : 3 ≤ q)
      (eq : Last M G Z q f) (h : M < (q-1)*G) :
      q^f < q*G := by
    obtain ⟨u,v⟩ := expand_middle q0 f M G
    let d := q-1
    let y := d*G-M
    have hy : y+M = d*G := Nat.sub_add_cancel h.le
    let R := q*(M*((f+1)*d-1))+q*d*G
    have val : q^f*(2*d^2*Z*(f+1)) + y = q^f*R := by
      unfold R
      unfold Last scale at eq
      change d^2*(M*moment q (f+1)) = (q*q^f)*(M*((f+1)*d-1))+M at u
      change d*(G*geom q (f+1))+G=(q*q^f)*G at v
      linarith only [u,congrArg (fun z => d*z) v,congrArg (fun z => d^2*z) eq,hy]
    have dvd : q^f ∣ y := by
      apply (Nat.dvd_add_iff_right (dvd_mul_right _ (2*d^2*Z*(f+1)))).mpr
      rw [val]
      exact dvd_mul_right _ _
    have g : 0 < G := by by_contra! h0;rw [show G=0 by omega,mul_zero] at h;omega
    exact (Nat.le_of_dvd (show 0 < y from Nat.sub_pos_of_lt h) dvd).trans_lt
      ((Nat.sub_le _ _).trans_lt (Nat.mul_lt_mul_of_pos_right (show d<q by unfold d;omega) g))

  -- Exclude the two-prime tail of a saturated cutoff. The quadratic case needs a separate carry.

  have no_tail {A B Z p q r f : ℕ} (p0 : 36 ≤ p) (q0 : 3 ≤ q)
      (r0 : p ≤ r+1) (f0 : 2 ≤ f) (a0 : 0 < A) (b0 : 0 < B)
      (sep : 3*B^2 < p^r) (sat : Touch p r A B Z f)
      (eq : Last (A*moment p (r+1)) (B*geom p (r+1)) (Z*scale p r) q f) :
      False := by
    let M := A*moment p (r+1)
    let G := B*geom p (r+1)
    have p3 : 3 ≤ p := by omega
    have pr : 0 < p^r := Nat.pow_pos (by omega)
    obtain ⟨mc,gc,_⟩ := coarse p3 (by omega : 0 < r)
    have mp : 0 < M := Nat.mul_pos a0 ((scale_pos p3 r).trans mc)
    have gp : 0 < G := Nat.mul_pos b0 (pr.trans gc)
    obtain ⟨T,eqT,lo,hi⟩ := top_coefficient q0 mp f0 eq
    have value := difference p3 sat eqT
    have pd : 0 < p-1 := by omega
    have cap : (p-1)*T ≤ B := by
      apply Nat.le_of_mul_le_mul_left _ pd
      linarith only [value,Nat.zero_le ((f+1)*A)]
    have t : T ≤ B := (Nat.le_mul_of_pos_left _ pd).trans cap
    by_cases f2 : f=2
    · subst f
      obtain ⟨w,g⟩ := expand_middle p3 r A B
      apply no_quadratic (by omega : 0 < q) pd mp gp w g
        (sep.trans_le (Nat.le_mul_of_pos_left _ (by omega))) (by omega) cap
      change T*q^2 = M*moment q 2+G*geom q 2 at lo
      simp only [moment,geom,sum_range_succ,sum_range_zero,pow_zero,pow_one] at lo
      linarith only [lo]
    have upper : M < (q-1)*G := by
      have low : B ≤ G := Nat.le_mul_of_pos_right _ (pr.trans gc)
      have h := Nat.mul_le_mul_right q (t.trans low)
      have y := congrArg (fun z => z*G) (Nat.sub_add_cancel (show 1 ≤ q by omega))
      change M+G < T*q at hi
      linarith only [y,h,hi]
    have v := constant_term q0 eq upper
    have big : p^r < q := by
      apply Nat.lt_of_mul_lt_mul_left (a:=B)
      linarith only [hi,Nat.mul_le_mul_right q t,Nat.mul_lt_mul_of_pos_left gc b0,mp]
    have price : 2*B ≤ p^r := by
      have l : B ≤ B^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right _ b0
      omega
    have g : G ≤ q^2 := by
      calc
        _ ≤ B*(2*p^r) := Nat.mul_le_mul_left B (short_geom p3 le_rfl)
        _ = 2*B*p^r := by ring
        _ ≤ q^2 := by rw [pow_two];exact Nat.mul_le_mul (price.trans big.le) big.le
    apply v.not_ge
    exact (Nat.mul_le_mul_left q g).trans ((show q*q^2=q^3 by ring).trans_le
      (Nat.pow_le_pow_right (by omega) (by omega)))

  -- Three completed, one middle and one future prime.

  have positive_moment {x i t : ℕ} (a : Outer x i t) :
      0 < moment x (i+1) :=
    (scale_pos a.1 i).trans (coarse a.1 a.2.1).1

  have no_future_tail {a b c i j k t p q r f : ℕ}
      (da : Outer a i t) (db : Outer b j t) (dc : Outer c k t)
      (ab : a < b) (bc : b < c) (b0 : 5 ≤ b)
      (pt : p < t) (h : p ≤ r+1) (tq : t ≤ q) (hf : 2 ≤ f)
      (w : nearW a i t*nearW b j t*nearW c k t*(f+1) ≤
        (p-1)*(nearG a i t*nearG b j t*nearG c k t))
      (sat : Touch p r (nearW a i t*nearW b j t*nearW c k t)
        (nearG a i t*nearG b j t*nearG c k t) (fee a i t*fee b j t*fee c k t) f)
      (eq : Last (moment a (i+1)*moment b (j+1)*moment c (k+1)*moment p (r+1))
        (geom a (i+1)*geom b (j+1)*geom c (k+1)*geom p (r+1))
        (scale a i*scale b j*scale c k*scale p r) q f) :
      False := by
    obtain ⟨p0,cap⟩ := local_price da db dc b0 (by omega) hf w
    have cp := last_before da db dc b0 p0 h hf sat
    obtain ⟨u,v,z⟩ := (outer_early da) (by omega)
    obtain ⟨u',v',z'⟩ := (outer_early db) (by omega)
    obtain ⟨u'',v'',z''⟩ := (outer_early dc) (by omega)
    rw [u,v,z,u',v',z',u'',v'',z''] at sat
    have pos := Nat.mul_pos (Nat.mul_pos (outer_basic da).1 (outer_basic db).1) (outer_basic dc).1
    rw [v,v',v''] at pos
    apply no_tail p0 (by omega) h hf
      (Nat.mul_pos (Nat.mul_pos (positive_moment da) (positive_moment db))
        (positive_moment dc)) pos _ sat eq
    apply scale_separate p0 h cap
    have u := Nat.mul_le_mul (Nat.mul_le_mul
      (short_geom (i:=i) da.1 (show a ≤ p by omega))
      (short_geom (i:=j) db.1 (show b ≤ p by omega)))
      (short_geom (i:=k) dc.1 cp.le)
    rw [pow_add p (i+j),pow_add p i]
    linarith only [u]

  have no_single {p r A B Z : ℕ} (pp : 3 ≤ p)
      (ne : A ≠ (p-1)*B)
      (sat : p*((r+1)*(p-1)-1)*A + p*(p-1)*B = 2*((r+1)*(p-1)^2*Z))
      (eq : moment p (r+1)*A + geom p (r+1)*B = 2*(scale p r*Z)) : False := by
    have h : Touch p r A B Z 0 := by simpa only [Touch,zero_add,mul_one] using sat
    have t := difference (T:=0) pp h (by
      simp only [zero_add,mul_one,add_zero]
      simpa only [mul_comm,mul_left_comm,mul_assoc] using eq)
    exact ne (by simpa only [mul_zero,zero_add,one_mul] using t)

  -- Arrange the four primes outside the unique middle factor in increasing order.

  have row4 {s : Finset ℕ} (h : s.card = 4) :
      ∃ a b c q : ℕ, a < b ∧ b < c ∧ c < q ∧ s = {a,b,c,q} ∧
      ∀ g : ℕ → ℕ, (∏ x ∈ s, g x) = g a*g b*g c*g q := by
    obtain ⟨a,u,ha,rfl,hu,am⟩ := pop (k:=3) h
    obtain ⟨b,v,hb,rfl,hv,bm⟩ := pop (k:=2) hu
    obtain ⟨c,z,hc,rfl,hz,cm⟩ := pop (k:=1) hv
    obtain ⟨q,rfl⟩ := card_eq_one.mp hz
    refine ⟨a,b,c,q,am b (mem_insert_self _ _),bm c (mem_insert_self _ _),
      cm q (mem_singleton_self _),rfl,?_⟩
    intro g
    rw [prod_insert ha,prod_insert hb,prod_insert hc,prod_singleton]
    simp only [mul_assoc]

  have four_outside {s : Finset ℕ} {e : ℕ → ℕ} {p t r : ℕ} (card : s.card = 4)
      (out : ∀ x ∈ s, Outer x (e x) t) (odd : ∀ x ∈ s, Odd x)
      (p0 : 3 ≤ p) (pt : p<t) (pr : p ≤ r+1)
      (away : (∏ i ∈ s, moment i (e i+1)) ≠ (p-1)*(∏ i ∈ s, geom i (e i+1)))
      (w : (∏ i ∈ s, nearW i (e i) t) ≤ (p-1)*(∏ i ∈ s, nearG i (e i) t))
      (sat : p*((r+1)*(p-1)-1)*(∏ i ∈ s, nearW i (e i) t) +
        p*(p-1)*(∏ i ∈ s, nearG i (e i) t) =
        2*((r+1)*(p-1)^2*(∏ i ∈ s, fee i (e i) t)))
      (eq : moment p (r+1)*(∏ i ∈ s, moment i (e i+1)) +
        geom p (r+1)*(∏ i ∈ s, geom i (e i+1)) =
        2*(scale p r*(∏ i ∈ s, scale i (e i)))) : False := by
    obtain ⟨a,b,c,q,ab,bc,cq,full,prod⟩ := row4 card
    have da := out a (by rw [full];simp)
    have db := out b (by rw [full];simp)
    have dc := out c (by rw [full];simp)
    have dq := out q (by rw [full];simp)
    have b0 : 5 ≤ b := by
      have := da.1
      have := Nat.odd_iff.mp (odd b (by rw [full];simp))
      omega
    rw [prod,prod,prod] at eq sat
    rw [prod,prod] at w away
    rcases lt_or_ge q t with qt|tq
    · obtain ⟨a1,a2,a3⟩ := (outer_early da) (by omega)
      obtain ⟨b1,b2,b3⟩ := (outer_early db) (by omega)
      obtain ⟨c1,c2,c3⟩ := (outer_early dc) (by omega)
      obtain ⟨q1,q2,q3⟩ := (outer_early dq) qt
      rw [a1,a2,a3,b1,b2,b3,c1,c2,c3,q1,q2,q3] at sat
      exact no_single p0 away sat eq
    have u : nearW q (e q) t=e q+1 := if_pos tq
    have v : nearG q (e q) t=1 := if_pos tq
    have z : fee q (e q) t=e q+1 := if_pos tq
    rw [u,v,mul_one] at w
    rw [u,v,mul_one,z] at sat
    have f := dq.2.2.1 (by omega)
    apply no_future_tail da db dc ab bc b0 pt pr tq f w
    · simpa only [Touch,mul_assoc] using sat
    simpa only [Last,mul_assoc,mul_comm,mul_left_comm] using eq

  -- No saturation on five odd primes if all exponents off 3 are at least two.

  have no_level {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hc : s.card = 5) (g : Good s e) (h : Away s e) (eq : Exact s e)
      (ht : ∃ x ∈ s, t ≤ x^e x) (lev : Level s e t) : False := by
    obtain ⟨x,hx,xt⟩ := ht
    have thr (i : ℕ) (hi : i ∈ s) := (size (g i hi).1 (g i hi).2.1).1
    obtain ⟨p,hp,p0,⟨pt,tr⟩,pr,out,w⟩ := exact_cut (s:=s) (e:=e) (t:=t)
      (fun i hi => (g i hi).1.two_le) (fun i hi => (g i hi).1)
      (fun i hi => (g i hi).2.2.1) ⟨x,hx,thr x hx⟩ ⟨x,hx,xt⟩ eq lev
    have card : (s.erase p).card = 4 := by rw [card_erase_of_mem hp,hc]
    have z (y : ℕ) (hy : y ∈ s.erase p) : Outer y (e y) t := by
      obtain ⟨p',o,a,b⟩ := g y (mem_erase.mp hy).2
      exact ⟨(size p' o).1,a,fun h => b (by omega),(out y hy).2⟩
    have f : ∀ F : ℕ → ℕ, (∏ i ∈ s, F i)=F p*(∏ i ∈ s.erase p, F i) :=
      fun F => (mul_prod_erase s F hp).symm
    unfold Exact at eq
    unfold Level at lev
    rw [f,f,f] at eq lev
    have u : nearW p (e p) t = p*((e p+1)*(p-1)-1) := by simp [nearW,pt.not_ge,tr]
    have v : nearG p (e p) t = p*(p-1) := by simp [nearG,pt.not_ge,tr]
    have k : fee p (e p) t = (e p+1)*(p-1)^2 := by simp [fee,pt.not_ge,tr]
    rw [u,v,k] at lev
    exact four_outside card z (fun y hy => (g y (mem_erase.mp hy).2).2.1) p0 pt pr (h p hp)
      w lev eq

  have final_cut {s : Finset ℕ} {e : ℕ → ℕ}
      (hc : s.card = 5) (g : Good s e) (h : Away s e) (eq : Exact s e)
      (t : ℕ) (ht : ∃ x ∈ s, t ≤ x^e x) :
      t ≤ 15*(∏ i ∈ s, fee i (e i) t) := by
    have z : ¬Level s e t := no_level hc g h eq ht
    have v := thresholds.2.1 (s:=s) (e:=e) (t:=t) (fun i hi => (g i hi).1.two_le)
      (fun i hi => (g i hi).2.2.1) eq z
    rw [hc] at v
    exact v
  exact @final_cut

-- Apply the weighted product estimate to the order of prime bases and prime powers.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a17356bed20cd1cb20f8b0e5885fc8a59d57638/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.lean
-- Credit: @a458312
lemma upper_denom {p : ℕ} (hp : 3 ≤ p) (e t : ℕ) :
    (if t ≤ p then e+1 else if t ≤ p^e then (e+1)*(p-1)^2 else (e+1)*p^e) ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1)) := by
  have h (z : ℕ) (hz : 1 ≤ z) : 1 ≤ if z < t then z else 1 := by split <;> omega
  have p1 : 1 ≤ p^e := Nat.one_le_pow _ _ (by omega)
  by_cases ht : t ≤ p
  · rw [if_pos ht,if_neg (not_lt.mpr ht),one_mul]
    exact Nat.le_mul_of_pos_right _ (h _ p1)
  rw [if_neg ht,if_pos (lt_of_not_ge ht)]
  split
  · exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.sub_le p 1) _).trans
      (Nat.le_mul_of_pos_right _ (h _ p1)))
  · rename_i h'
    rw [if_pos (lt_of_not_ge h')]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))

lemma smaller {p t e : ℕ} (h : 3 ≤ p) :
    (if t ≤ p then e+1 else if t ≤ p^e then (e+1)*(p-1)^2 else (e+1)*p^e) ≤ ((e+1)*(p-1)^2)*(if p^e < t then p^e else 1) := by
  have one : 1 ≤ (p-1)^2 := Nat.one_le_pow _ _ (by omega)
  have he : 1 ≤ if p^e < t then p^e else 1 := by
    split
    · exact Nat.one_le_pow _ _ (by omega)
    exact le_rfl
  split
  · exact (Nat.le_mul_of_pos_right _ one).trans (Nat.le_mul_of_pos_right _ he)
  split
  · exact Nat.le_mul_of_pos_right _ he
  rename_i h'
  rw [if_pos (lt_of_not_ge h')]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ one)

lemma six_events {x y z u p g k : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : 0 < u)
    (hp : 3 ≤ p) (hg : 1 ≤ g) (hk : 0 < k)
    (bound : ∀ t : ℕ, (t ≤ x ∨ t ≤ y ∨ t ≤ z ∨ t ≤ u ∨ t ≤ p^g) →
      t ≤ k * ((if x < t then x else 1)*(if y < t then y else 1)*
        (if z < t then z else 1)*(if u < t then u else 1)*
        (if p^g < t then p^g else 1)*(if p < t then p^2 else 1))) :
    x*y*z*u*p^g*p^2 ≤ k^95 := by
  let v : ℕ → ℕ
    | 0 => x
    | 1 => y
    | 2 => z
    | 3 => u
    | 4 => p^g
    | _ => p
  let w : ℕ → ℕ := fun i => if i=5 then 2 else 1
  have hh (i : ℕ) (hi : i ∈ range 6) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
    rw [mem_range] at hi
    omega
  have pos (i : ℕ) (hi : i ∈ range 6) : 0 < v i := by
    rcases hh i hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [v] <;> positivity
  have cut (i : ℕ) (hi : i ∈ range 6) :
      v i ≤ k * ∏ j ∈ (range 6).filter (fun j => v j < v i), v j ^ w j := by
    have le : p ≤ p^g := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < p by omega)
        (show 1 ≤ g by omega)
    have h : v i ≤ x ∨ v i ≤ y ∨ v i ≤ z ∨ v i ≤ u ∨ v i ≤ p^g := by
      rcases hh i hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [v] <;> omega
    rw [prod_filter]
    simpa [prod_range_succ,v,w] using bound (v i) h
  have sz := sorted_bound (range 6) v w k pos cut
  have left : (∏ i ∈ range 6, v i^w i) = x*y*z*u*p^g*p^2 := by
    simp [prod_range_succ,v,w]
  have right : (∏ i ∈ range 6, (w i+1)) = 96 := by simp [prod_range_succ,w]
  rw [left,right] at sz
  exact Nat.le_of_mul_le_mul_left (by rw [← pow_succ']; exact sz) hk

lemma seven_events {x y z p i q f k : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hi : 1 ≤ i) (hf : 1 ≤ f) (hk : 0 < k)
    (bound : ∀ t : ℕ, (t ≤ x ∨ t ≤ y ∨ t ≤ z ∨ t ≤ p^i ∨ t ≤ q^f) →
      t ≤ k * ((if x < t then x else 1)*(if y < t then y else 1)*
        (if z < t then z else 1)*(if p^i < t then p^i else 1)*(if q^f < t then q^f else 1)*
        (if p < t then p^2 else 1)*(if q < t then q^2 else 1))) :
    x*y*z*p^i*q^f*p^2*q^2 ≤ k^287 := by
  let v : ℕ → ℕ
    | 0 => x
    | 1 => y
    | 2 => z
    | 3 => p^i
    | 4 => q^f
    | 5 => p
    | _ => q
  let w : ℕ → ℕ := fun a => if a<5 then 1 else 2
  have hh (a : ℕ) (ha : a ∈ range 7) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by
    rw [mem_range] at ha
    omega
  have pos (a : ℕ) (ha : a ∈ range 7) : 0 < v a := by
    rcases hh a ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [v] <;> positivity
  have cut (a : ℕ) (ha : a ∈ range 7) :
      v a ≤ k * ∏ j ∈ (range 7).filter (fun j => v j < v a), v j ^ w j := by
    have le : p ≤ p^i := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < p by omega)
        (show 1 ≤ i by omega)
    have lq : q ≤ q^f := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < q by omega)
        (show 1 ≤ f by omega)
    have h : v a ≤ x ∨ v a ≤ y ∨ v a ≤ z ∨ v a ≤ p^i ∨ v a ≤ q^f := by
      rcases hh a ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [v] <;> omega
    rw [prod_filter]
    simpa [prod_range_succ,v,w] using bound (v a) h
  have sz := sorted_bound (range 7) v w k pos cut
  have left : (∏ a ∈ range 7, v a^w a) = x*y*z*p^i*q^f*p^2*q^2 := by
    simp [prod_range_succ,v,w]
  have right : (∏ a ∈ range 7, (w a+1)) = 288 := by simp [prod_range_succ,w]
  rw [left,right] at sz
  exact Nat.le_of_mul_le_mul_left (by rw [← pow_succ']; exact sz) hk

lemma pressure {n k q : ℕ} (qp : 0 < q)
    (a : n*q^2 ≤ k^95) (b : n ≤ (k*(q-1)^2)^31) :
    n ≤ k^93 := by
  have c := b.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left k
    (Nat.pow_le_pow_left (Nat.sub_le q 1) 2)) 31)
  rw [mul_pow] at c
  have t := Nat.pow_le_pow_left a 31
  rw [mul_pow] at t
  apply (Nat.pow_le_pow_iff_left (by decide : (32:ℕ) ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (q^2)^31 by positivity)
  calc
    _ = n*(n^31*(q^2)^31) := by rw [← mul_assoc,← pow_succ']
    _ ≤ (k^31*(q^2)^31)*(k^95)^31 := Nat.mul_le_mul c t
    _ = (k^93)^32*(q^2)^31 := by
      rw [mul_right_comm,← pow_mul,← pow_add,← pow_mul k 93 32]

lemma squeeze {n k t : ℕ} (tp : 0 < t)
    (a : n*t ≤ k^287) (b : n ≤ (k*t)^31) :
    n ≤ k^279 := by
  rw [mul_pow] at b
  have u := Nat.pow_le_pow_left a 31
  rw [mul_pow] at u
  apply (Nat.pow_le_pow_iff_left (by decide : (32:ℕ) ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t^31 by positivity)
  calc
    _ = n*(n^31*t^31) := by rw [← mul_assoc,← pow_succ']
    _ ≤ (k^31*t^31)*(k^287)^31 := Nat.mul_le_mul b u
    _ = (k^279)^32*t^31 := by
      rw [mul_right_comm,← pow_mul,← pow_add,← pow_mul k 279 32]

-- Only the last one or two primes need additional factors in the product estimate.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a17356bed20cd1cb20f8b0e5885fc8a59d57638/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.lean
-- Credit: @a458312
lemma weighted_seven {x r p q a b j i f : ℕ} (hx : 5 ≤ x) (xr : x < r) (rp : r < p) (pq : p < q)
    (hi : 1 ≤ i) (hf : 1 ≤ f) (h : (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ x^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D x b t*(D r j t*(D p i t*D q f t)))))) :
    3^a*x^b*r^j*p^i*q^f*p^2*q^2 ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(2*(x-1)*(r-1))^2))^287 := by
  have x1 : 0 < x-1 := by omega
  have r1 : 0 < r-1 := by omega
  have hr0 : 0 < r := by omega
  apply seven_events (by positivity) (by positivity) (by positivity)
    (by omega) (by omega) hi hf (by  positivity)
  intro t le
  have lim := Nat.mul_le_mul_left 15
    (Nat.mul_le_mul (smaller (e:=a) (t:=t) (by decide : 3 ≤ 3))
      (Nat.mul_le_mul (smaller (e:=b) (t:=t) (by omega : 3 ≤ x))
        (Nat.mul_le_mul (smaller (e:=j) (t:=t) (show 3 ≤ r by omega))
          (Nat.mul_le_mul (upper_denom (by omega : 3 ≤ p) i t)
            (upper_denom (by omega : 3 ≤ q) f t)))))
  norm_num only [Nat.reduceSub] at lim
  exact (h t le).trans (lim.trans_eq (by ring))

lemma weighted_bound {x r p q a b j i f : ℕ} (hx : 5 ≤ x) (xr : x < r) (rp : r < p) (pq : p < q)
    (hf : 1 ≤ f) (h : (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ x^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D x b t*(D r j t*(D p i t*D q f t)))))) :
    3^a*x^b*r^j*p^i*q^f*q^2 ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(2*(x-1)*(r-1)*(p-1))^2))^95 := by
  have x1 : 0 < x-1 := by omega
  have r1 : 0 < r-1 := by omega
  have p1 : 0 < p-1 := by omega
  have hr0 : 0 < r := by omega
  have hp0 : 0 < p := by omega
  apply six_events (by positivity) (by positivity) (by positivity) (by positivity)
    (by omega) hf (by positivity)
  intro t le
  have lim := Nat.mul_le_mul_left 15
    (Nat.mul_le_mul (smaller (e:=a) (t:=t) (by decide : 3 ≤ 3))
      (Nat.mul_le_mul (smaller (e:=b) (t:=t) (by omega : 3 ≤ x))
        (Nat.mul_le_mul (smaller (e:=j) (t:=t) (show 3 ≤ r by omega))
          (Nat.mul_le_mul (smaller (e:=i) (t:=t) (show 3 ≤ p by omega))
            (upper_denom (by omega : 3 ≤ q) f t)))))
  norm_num only [Nat.reduceSub] at lim
  exact (h t le).trans (lim.trans_eq (by ring))

-- A weighted estimate for the divisor count, using only the first five odd prime lower bounds.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a17356bed20cd1cb20f8b0e5885fc8a59d57638/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.lean
-- Credit: @a458312
lemma mean_two (x y : ℕ) : 4*(x*y) ≤ (x+y)^2 := by
  zify
  linarith only [sq_nonneg ((x:ℤ)-y)]

lemma mean_four (a b c d : ℕ) : 256*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  have zz := Nat.mul_le_mul (mean_two a b) (mean_two c d)
  rw [← mul_pow] at zz
  have mm := Nat.pow_le_pow_left (mean_two (a+b) (c+d)) 2
  rw [mul_pow,←pow_mul] at mm
  exact le_trans (le_of_eq (by ring))
    ((Nat.mul_le_mul_left _ zz).trans (mm.trans_eq (by ring)))

lemma mean_five {a b c d e u : ℕ} (up : 0 < u)
    (h : a+b+c+d+e ≤ 5*u) : a*b*c*d*e ≤ u^5 := by
  have v := Nat.mul_le_mul (mean_four a b c d) (mean_four e u u u)
  rw [← mul_pow] at v
  have q : (a+b+c+d)*(e+u+u+u) ≤ 16*u^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    exact (mean_two _ _).trans ((Nat.pow_le_pow_left
      (show a+b+c+d+(e+u+u+u) ≤ 8*u by omega) 2).trans_eq (by ring))
  have z := v.trans (Nat.pow_le_pow_left q 4)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 65536*u^3 by positivity)
  exact le_trans (le_of_eq (by ring)) (z.trans_eq (by ring))

lemma counted {x r p q a b j i f L : ℕ} (hx : 5 ≤ x) (hr : 7 ≤ r) (hp : 11 ≤ p) (hq : 13 ≤ q)
    (h : 3^a*x^b*r^j*p^i*q^f < 2^L) :
    15*a+23*b+28*j+34*i+37*f < 10*L := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  have u := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2^15 ≤ 3^10) a)
      (Nat.pow_le_pow_left ((by decide : 2^23 ≤ 5^10).trans (Nat.pow_le_pow_left hx 10)) b))
      (Nat.pow_le_pow_left ((by decide : 2^28 ≤ 7^10).trans (Nat.pow_le_pow_left hr 10)) j))
      (Nat.pow_le_pow_left ((by decide : 2^34 ≤ 11^10).trans (Nat.pow_le_pow_left hp 10)) i))
      (Nat.pow_le_pow_left ((by decide : 2^37 ≤ 13^10).trans (Nat.pow_le_pow_left hq 10)) f)
  have t := Nat.pow_lt_pow_left h (show 10 ≠ 0 by decide)
  simp only [← pow_mul,← pow_add] at u
  rw [mul_comm 10 a,mul_comm 10 b,mul_comm 10 j,mul_comm 10 i,mul_comm 10 f] at u
  simp only [pow_mul _ _ 10, ← mul_pow] at u
  rw [mul_comm 10 L,pow_mul 2 L 10]
  exact u.trans_lt t

lemma tau_by_size {x r p q a b j i f L : ℕ} (hx : 5 ≤ x) (hr : 7 ≤ r) (hp : 11 ≤ p) (hq : 13 ≤ q)
    (h : 3^a*x^b*r^j*p^i*q^f < 2^L) :
    ((a+1)*(b+1)*(j+1)*(i+1)*(f+1)) ≤ ((10*L+141)/5)^5/12152280 := by
  have z := counted hx hr hp hq h
  have u := mean_five (a:=15*(a+1)) (b:=23*(b+1)) (c:=28*(j+1)) (d:=34*(i+1)) (e:=37*(f+1))
    (u:=(10*L+141)/5) (by omega) (by omega)
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  exact le_trans (le_of_eq (by ring)) u

-- A direct comparison of the cost bound with a power of two.

lemma compare_cost {d c b : ℕ} (h : 10 ≤ b)
    (test : c*(2*d*(b+1)+29)^5 < 2^b*12152280)
    {t : ℕ} (ht : b ≤ t) :
    c*(2*d*(t+1)+29)^5 < 2^t*12152280 := by
  induction t, ht using Nat.le_induction with
  | base => exact test
  | succ i le ih =>
    have u : 10*(2*d*(i+1+1)+29) ≤ 11*(2*d*(i+1)+29) := by
      linarith only [Nat.mul_le_mul_left d (show 10 ≤ i from h.trans le),Nat.zero_le d]
    apply Nat.lt_of_mul_lt_mul_left _ (a:=10^5)
    calc
      _ = c*(10*(2*d*(i+1+1)+29))^5 := by rw [mul_pow,mul_left_comm]
      _ ≤ c*(11*(2*d*(i+1)+29))^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)
      _ = 11^5*(c*(2*d*(i+1)+29)^5) := by rw [mul_pow,mul_left_comm]
      _ < 11^5*(2^i*12152280) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ (2*10^5)*(2^i*12152280) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [pow_succ 2 i]; ring

lemma cap {x r p q a b j i f d C B : ℕ}
    (hx : 5 ≤ x) (hr : 7 ≤ r) (hp : 11 ≤ p) (hq : 13 ≤ q)
    (hd : 0 < d) (hb : 10 ≤ B)
    (test : (15*C^2)*(2*d*(B+1)+29)^5 < 2^B*12152280)
    (bound : 3^a*x^b*r^j*p^i*q^f ≤ (15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*C^2)^d) :
    15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*C^2 < 2^B ∧
    3^a*x^b*r^j*p^i*q^f < 2^(B*d) := by
  let K := 15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*C^2
  have sm : K < 2^B := by
    by_contra! h
    let l := Nat.log 2 K
    have le : B ≤ l := Nat.le_log_of_pow_le (by decide) h
    have v : 3^a*x^b*r^j*p^i*q^f < 2^((l+1)*d) := by
      rw [pow_mul]
      exact bound.trans_lt (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) K) hd.ne')
    have t := (Nat.le_div_iff_mul_le (by decide : 0 < 12152280)).mp (tau_by_size hx hr hp hq v)
    have z : ((10*((l+1)*d)+141)/5)^5 ≤ (2*d*(l+1)+29)^5 := by
      apply Nat.pow_le_pow_left
      rw [mul_comm (l+1),mul_assoc 2]
      omega
    have hK : 0 < K := lt_of_lt_of_le (by positivity) h
    apply (compare_cost hb test le).not_ge
    apply le_trans (Nat.mul_le_mul_right 12152280 (Nat.pow_log_le_self 2 hK.ne'))
    apply le_trans _ (Nat.mul_le_mul_left (15*C^2) (t.trans z))
    unfold K
    exact le_of_eq (by ring)
  refine ⟨sm,bound.trans_lt ?_⟩
  rw [pow_mul]
  exact Nat.pow_lt_pow_left sm hd.ne'

-- Consequences of the strict product inequality when 3 and at least one of 5 and 7 occur.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a17356bed20cd1cb20f8b0e5885fc8a59d57638/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.lean
-- Credit: @a458312
lemma gap {x a b : ℕ} (p : x.Prime) (lo : a ≤ x)
    (test : ∀ i : Fin (b-a), ¬Nat.Prime (a+i.val)) : b ≤ x := by
  by_contra! h
  have t := test ⟨x-a,by omega⟩
  simp only [Nat.add_sub_of_le lo] at t
  exact t p

lemma abundance_lower {r p q a b c : ℕ} (h : 16*(r-1)*(p-1)*(q-1)<15*r*p*q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ar : a ≤ r) (bp : b ≤ p) (cq : c ≤ q) :
    (16*(a-1)*(b-1)*(c-1)<15*a*b*c) := by
  have z := Nat.mul_le_mul (Nat.mul_le_mul (ratio_step ha ar) (ratio_step hb bp))
    (ratio_step hc cq)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (r*p*q))
  have pos : 0 < a*b*c := by positivity
  linarith only [Nat.mul_lt_mul_of_pos_right h pos,Nat.mul_le_mul_left 16 z]

lemma floor_pair {r p q : ℕ} (h : 16*(r-1)*(p-1)*(q-1)<15*r*p*q) (hr : 11 ≤ r)
    (rp : r < p) (pq : p < q) (r0 : r.Prime) (p0 : p.Prime) (q0 : q.Prime) :
    (r=11 ∨ r=13 ∨ (r=17 ∧ p≤503) ∨ (r=19 ∧ p≤181) ∨ (r=23 ∧ p≤97) ∨
    (r=29 ∧ p≤61) ∨ (r=31 ∧ p≤59) ∨ (r=37 ∧ p≤47) ∨ (r=41 ∧ p≤47)) := by
  have limited {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
      (no : ¬(16*(a-1)*(b-1)*(c-1)<15*a*b*c)) (ar : a ≤ r) (bp : b ≤ p) (cq : c ≤ q) : False :=
    no (abundance_lower h ha hb hc ar bp cq)
  have rb : r < 43 := by
    by_contra! h
    have pb : 47 ≤ p := gap (a:=44) p0 (by omega) (by decide +kernel)
    have qb : 53 ≤ q := gap (a:=48) q0 (by omega) (by decide +kernel)
    exact limited (by decide : 1 ≤ 43) (by decide : 1 ≤ 47) (by decide : 1 ≤ 53)
      (by decide) h pb qb
  have list : r ∈ [11,13,17,19,23,29,31,37,41] := by
    have t : ∀ i : Fin 43, 11 ≤ i.val → i.val.Prime →
        i.val ∈ [11,13,17,19,23,29,31,37,41] := by decide +kernel
    exact t ⟨r,rb⟩ hr r0
  simp at list
  rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp
  · simp
  · have v : p ≤ 503 := by
      by_contra! z
      have pb : 509 ≤ p := gap (a:=504) p0 (by omega) (by decide +kernel)
      have qb : 521 ≤ q := gap (a:=510) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 17) (by decide : 1 ≤ 509) (by decide : 1 ≤ 521)
        (by decide) le_rfl pb qb
    simp [v]
  · have v : p ≤ 181 := by
      by_contra! z
      have pb : 191 ≤ p := gap (a:=182) p0 (by omega) (by decide +kernel)
      have qb : 193 ≤ q := gap (a:=192) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 19) (by decide : 1 ≤ 191) (by decide : 1 ≤ 193)
        (by decide) le_rfl pb qb
    simp [v]
  · have v : p ≤ 97 := by
      by_contra! z
      have pb : 101 ≤ p := gap (a:=98) p0 (by omega) (by decide +kernel)
      have qb : 103 ≤ q := gap (a:=102) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 23) (by decide : 1 ≤ 101) (by decide : 1 ≤ 103)
        (by decide) le_rfl pb qb
    simp [v]
  · have v : p ≤ 61 := by
      by_contra! z
      have pb : 67 ≤ p := gap (a:=62) p0 (by omega) (by decide +kernel)
      have qb : 71 ≤ q := gap (a:=68) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 29) (by decide : 1 ≤ 67) (by decide : 1 ≤ 71)
        (by decide) le_rfl pb qb
    simp [v]
  · have v : p ≤ 59 := by
      by_contra! z
      have pb : 61 ≤ p := gap (a:=60) p0 (by omega) (by decide +kernel)
      have qb : 67 ≤ q := gap (a:=62) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 31) (by decide : 1 ≤ 61) (by decide : 1 ≤ 67)
        (by decide) le_rfl pb qb
    simp [v]
  · have v : p ≤ 47 := by
      by_contra! z
      have pb : 53 ≤ p := gap (a:=48) p0 (by omega) (by decide +kernel)
      have qb : 59 ≤ q := gap (a:=54) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 37) (by decide : 1 ≤ 53) (by decide : 1 ≤ 59)
        (by decide) le_rfl pb qb
    simp [v]
  · have v : p ≤ 47 := by
      by_contra! z
      have pb : 53 ≤ p := gap (a:=48) p0 (by omega) (by decide +kernel)
      have qb : 59 ≤ q := gap (a:=54) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 41) (by decide : 1 ≤ 53) (by decide : 1 ≤ 59)
        (by decide) le_rfl pb qb
    simp [v]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7f514bb94f4cd77f89835d2b3794e2bb38efb309/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H3.R1.lean
-- Credit: @a458312
lemma abundance_seven {r p q a b c : ℕ} (h : (8*(r-1)*(p-1)*(q-1) < 7*r*p*q))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ar : a ≤ r) (bp : b ≤ p) (cq : c ≤ q) :
    (8*(a-1)*(b-1)*(c-1) < 7*a*b*c) := by
  have z := Nat.mul_le_mul (Nat.mul_le_mul (ratio_step ha ar) (ratio_step hb bp))
    (ratio_step hc cq)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (r*p*q))
  have pos : 0 < a*b*c := by positivity
  linarith only [Nat.mul_lt_mul_of_pos_right h pos,Nat.mul_le_mul_left 8 z]

lemma finite_pairs {r p q : ℕ} (h : (8*(r-1)*(p-1)*(q-1) < 7*r*p*q)) (hr : 11 ≤ r)
    (rp : r < p) (pq : p < q) (r0 : r.Prime) (p0 : p.Prime) (q0 : q.Prime)
    : (r=19 ∧ p=23 ∧ q=29) ∨ (
    (((r=11 ∧ p ∈ [29,31,37,41,43,47]) ∨ (r=13 ∧ p ∈ [19,23,29,31]) ∨ (r=17 ∧ p ∈ [19,23])) ∨
      (r=11 ∧ p ∈ [13,17,19]) ∨
      (r=11 ∧ p=23) ∨
      (r=13 ∧ p=17)) ∧ (((r=11 ∧ p≤23) ∨ (r=13 ∧ p≤19)) ∨ q < 320)) := by
  have rb : r < 23 := by
    by_contra! a
    have e := abundance_seven h (by decide) (by decide) (by decide) a
      (show 23 ≤ p by omega) (show 23 ≤ q by omega)
    exact (by decide : ¬ (8*(23-1)*(23-1)*(23-1) < 7*23*23*23)) e
  have pb : p < 53 := by
    by_contra! a
    have e := abundance_seven h (by decide) (by decide) (by decide) hr a
      (show 53 ≤ q by omega)
    exact (by decide : ¬ (8*(11-1)*(53-1)*(53-1) < 7*11*53*53)) e
  have step : p+2 ≤ q := by
    obtain ⟨a,ha⟩ := p0.odd_of_ne_two (by omega)
    obtain ⟨b,hb⟩ := q0.odd_of_ne_two (by omega)
    omega
  have pc := abundance_seven h (by omega : 1 ≤ r) (by omega : 1 ≤ p) (by omega) le_rfl le_rfl step
  have aux : ∀ i : Fin 23, 11 ≤ i.val → i.val.Prime →
      ∀ j : Fin 53, i.val < j.val → j.val.Prime →
      (8*(i.val-1)*(j.val-1)*((j.val+2)-1) < 7*i.val*j.val*(j.val+2)) →
      (i.val=19 ∧ j.val=23) ∨
      (((i.val=11 ∧ j.val ∈ [29,31,37,41,43,47]) ∨ (i.val=13 ∧ j.val ∈ [19,23,29,31]) ∨ (i.val=17 ∧ j.val ∈ [19,23])) ∨
      (i.val=11 ∧ j.val ∈ [13,17,19]) ∨
      (i.val=11 ∧ j.val=23) ∨
      (i.val=13 ∧ j.val=17)) ∧ (((i.val=11 ∧ j.val≤23) ∨ (i.val=13 ∧ j.val≤19)) ∨ ¬(8*(i.val-1)*(j.val-1)*(320-1) < 7*i.val*j.val*320)) := by
    decide +kernel
  rcases aux ⟨r,rb⟩ hr r0 ⟨p,pb⟩ rp p0 pc with ⟨u,v⟩|⟨a,b⟩
  · change r=19 at u
    change p=23 at v
    subst r p
    have qb : q < 30 := by
      by_contra! t
      have e := abundance_seven h (by decide) (by decide) (by decide) le_rfl le_rfl t
      exact (by decide : ¬(8*(19-1)*(23-1)*(30-1) < 7*19*23*30)) e
    have e : q=29 := by interval_cases q <;> first | rfl | norm_num at q0
    exact Or.inl ⟨rfl,rfl,e⟩
  right
  refine ⟨a,?_⟩
  rcases b with b|b
  · exact Or.inl b
  right
  by_contra! t
  change ¬(8*(r-1)*(p-1)*(320-1) < 7*r*p*320) at b
  exact b (abundance_seven h (by omega : 1 ≤ r) (by omega : 1 ≤ p) (by decide) le_rfl le_rfl t)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a17356bed20cd1cb20f8b0e5885fc8a59d57638/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.lean
-- Credit: @a458312
lemma split_five {s : Finset ℕ} {x r p q : ℕ} (hx : 5 ≤ x) (xr : x < r) (rp : r < p) (pq : p < q)
    (he : s = {3,x,r,p,q}) (a : ℕ → ℕ) :
    (∏ i ∈ s, a i) = a 3*(a x*(a r*(a p*a q))) := by
  rw [he,prod_insert,prod_insert,prod_insert,prod_insert,prod_singleton] <;> simp <;> omega

-- Identify the second prime, and the finite alternatives for the next pair.

lemma ordered_support {s : Finset ℕ} (h : s.card = 5)
    (hs : ∀ i ∈ s, Nat.Prime i ∧ Odd i)
    (h3 : 3 ∈ s) (h57 : 5 ∈ s ∨ 7 ∈ s)
    (hf : 2*(∏ x ∈ s, (x-1)) < (∏ x ∈ s, x)) :
    ∃ x r p q : ℕ, (x=5 ∨ x=7) ∧ x < r ∧ 7 ≤ r ∧ r < p ∧ 11 ≤ p ∧ p < q ∧ 13 ≤ q ∧
      s = {3,x,r,p,q} ∧ 4*(x-1)*(r-1)*(p-1)*(q-1)<3*x*r*p*q := by
  obtain ⟨a,b,r,p,q,ab,br,rp,pq,eq,w,v⟩ := ordered h
  have ap := hs a (by rw [eq];simp)
  have bp := hs b (by rw [eq];simp)
  have rr := hs r (by rw [eq];simp)
  have pr := hs p (by rw [eq];simp)
  have qr := hs q (by rw [eq];simp)
  rw [eq] at h3 h57
  simp only [mem_insert,mem_singleton] at h3 h57
  obtain ⟨x,hx⟩ := ap.2
  obtain ⟨y,hy⟩ := bp.2
  obtain ⟨z,hz⟩ := rr.2
  obtain ⟨u,hu⟩ := pr.2
  obtain ⟨t,ht⟩ := qr.2
  have h0 := ap.1.two_le
  have n9 : p ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ pr.1)
  have aa : a = 3 := by omega
  have bb : b = 5 ∨ b = 7 := by omega
  subst aa
  refine ⟨b,r,p,q,bb,br,by omega,rp,by omega,pq,by omega,eq,?_⟩
  rw [w,v] at hf
  norm_num only [Nat.reduceSub] at hf
  linarith only [hf]

lemma limits {x r p q : ℕ} (hx : x=5 ∨ x=7) (xr : x < r) (hr : 7 ≤ r)
    (rp : r < p) (pq : p < q) (r0 : r.Prime) (p0 : p.Prime) (q0 : q.Prime)
    (h : 4*(x-1)*(r-1)*(p-1)*(q-1)<3*x*r*p*q) :
    (x=5 ∧ (r=7 ∨ r=11 ∨ r=13)) ∨
    (x=5 ∧ 17 ≤ r ∧ r ≤ 41 ∧ (r-1)*(p-1)≤8032 ∧ p≤503) ∨
    (x=7 ∧ 11 ≤ r ∧ r ≤ 19 ∧ p ≤ 47 ∧ (r-1)*(p-1)≤460) := by
  have r1 : r=7 ∨ 11 ≤ r := by
    by_cases h : r=7
    · exact Or.inl h
    exact Or.inr (gap (a:=8) r0 (by omega) (by decide))
  rcases hx with rfl|rfl
  · rcases r1 with u|u
    · exact Or.inl ⟨rfl,Or.inl u⟩
    have e : 16*(r-1)*(p-1)*(q-1)<15*r*p*q := h
    rcases floor_pair e u rp pq r0 p0 q0 with a|a|a|a|a|a|a|a|a
    · exact Or.inl ⟨rfl,Or.inr (Or.inl a)⟩
    · exact Or.inl ⟨rfl,Or.inr (Or.inr a)⟩
    all_goals
      obtain ⟨rfl,v⟩ := a
      right;left
      simp;omega
  right;right
  have e : 8*(r-1)*(p-1)*(q-1)<7*r*p*q := by
    norm_num only [Nat.reduceSub] at h
    linarith only [h]
  rcases finite_pairs e (by omega) rp pq r0 p0 q0 with ⟨rfl,rfl,rfl⟩|⟨a,_⟩
  · decide
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with (⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩)|⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩ <;>
    simp <;> omega

-- Explicit bounds with one steep estimate for each class of prime triples.

lemma uniform {x r p q a b j i f : ℕ} (hx : 5 ≤ x) (xr : x < r) (rp : r < p) (pq : p < q)
    (hr : 7 ≤ r) (hp : 11 ≤ p) (hq : 13 ≤ q) (hi : 1 ≤ i) (hf : 1 ≤ f)
    (pair : (x=5 ∧ (r=7 ∨ r=11 ∨ r=13)) ∨
      (x=5 ∧ 17 ≤ r ∧ r ≤ 41 ∧ (r-1)*(p-1)≤8032 ∧ p≤503) ∨
      (x=7 ∧ 11 ≤ r ∧ r ≤ 19 ∧ p ≤ 47 ∧ (r-1)*(p-1)≤460))
    (t : (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ x^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D x b t*(D r j t*(D p i t*D q f t))))))
    (bnd : 3^a*x^b*r^j*p^i*q^f ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(2*(x-1)*(r-1)*(p-1))^2)*(q-1)^2)^31) :
    3^a*x^b*r^j*p^i*q^f < 2^19530 ∧
    (r=7 → 3^a*x^b*r^j*p^i*q^f < 2^18972) ∧
    (17 ≤ r → 3^a*x^b*r^j*p^i*q^f < 2^7626) ∧
    (x=7 → 3^a*x^b*r^j*p^i*q^f < 2^6975) := by
  rcases pair with h|h
  · have u := h.1
    have n := weighted_seven hx xr rp pq hi hf t
    rw [mul_assoc] at n
    have d : (15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(2*(x-1)*(r-1)*(p-1))^2)*(q-1)^2 ≤
        (15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(2*(x-1)*(r-1))^2)*(p^2*q^2) := by
      rw [mul_pow (2*(x-1)*(r-1)),← mul_assoc _ ((2*(x-1)*(r-1))^2) ((p-1)^2),← mul_assoc _ (p^2) (q^2)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le p 1) 2))
        (Nat.pow_le_pow_left (Nat.sub_le q 1) 2)
    have z := squeeze (by positivity : 0 < p^2*q^2) n (bnd.trans (Nat.pow_le_pow_left d 31))
    have step {c k : ℕ} (hc : 2*(x-1)*(r-1) ≤ c) (hk : 10 ≤ k)
        (test : (15*c^2)*(2*279*(k+1)+29)^5 < 2^k*12152280) :
        3^a*x^b*r^j*p^i*q^f < 2^(k*279) := by
      exact (cap hx hr hp hq (by decide : 0 < 279) hk test
        (z.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)) _))).2
    have m : 2*(x-1) = 8 := by omega
    rw [m] at step
    have w := step (k:=70) (c:=96) (by omega) (by decide : 10 ≤ 70) (by decide +kernel)
    rw [show (70:ℕ)*279=19530 by decide] at w
    refine ⟨w,?_,?_,?_⟩
    · intro v
      have w' := step (k:=68) (c:=48) (by omega) (by decide : 10 ≤ 68) (by decide +kernel)
      rwa [show (68:ℕ)*279=18972 by decide] at w'
    · intro v; omega
    · intro v; omega
  have n := pressure (by omega : 0 < q) (weighted_bound hx xr rp pq hf t) bnd
  have step {c k : ℕ} (hc : 2*(x-1)*((r-1)*(p-1)) ≤ c) (hk : 10 ≤ k)
      (test : (15*c^2)*(2*93*(k+1)+29)^5 < 2^k*12152280) :
      3^a*x^b*r^j*p^i*q^f < 2^(k*93) := by
    rw [← mul_assoc] at hc
    exact (cap hx hr hp hq (by decide : 0 < 93) hk test
      (n.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)) _))).2
  rcases h with h|h
  · have c : 2*(x-1) = 8 := by omega
    rw [c] at step
    have v := step (c:=64256) (by omega) (by decide : 10 ≤ 82) (by decide +kernel)
    rw [show (82:ℕ)*93=7626 by decide] at v
    refine ⟨v.trans_le (Nat.pow_le_pow_right (by decide) (by decide)),?_,fun _ => v,?_⟩
    · intro z;omega
    · intro z;omega
  have c : 2*(x-1) = 12 := by omega
  rw [c] at step
  have v := step (c:=5520) (by omega) (by decide : 10 ≤ 75) (by decide +kernel)
  rw [show (75:ℕ)*93=6975 by decide] at v
  refine ⟨v.trans_le (Nat.pow_le_pow_right (by decide) (by decide)),?_,?_,fun _ => v⟩
  · intro z;omega
  exact fun _ => v.trans_le (Nat.pow_le_pow_right (by decide) (by decide))

lemma estimates {s : Finset ℕ} {e : ℕ → ℕ} {x r p q : ℕ}
    (hc : s.card = 5) (g : (∀ y ∈ s, Nat.Prime y ∧ Odd y ∧ 0 < e y ∧ (y≠3 → 2 ≤ e y))) (h : (∀ p ∈ s, (∏ i ∈ s.erase p, (∑ y ∈ range (e i+1), i^y*(y+1))) ≠
      (p-1)*(∏ i ∈ s.erase p, (∑ y ∈ range (e i+1), i^y)))) (eq : ((∏ i ∈ s, (∑ y ∈ range (e i+1), i^y*(y+1))) + (∏ i ∈ s, (∑ y ∈ range (e i+1), i^y)) =
      2*(∏ i ∈ s, ((e i+1)*i^(e i)))))
    (hx : x=5 ∨ x=7) (xr : x < r) (hr : 7 ≤ r)
    (rp : r < p) (hp : 11 ≤ p) (pq : p < q) (hq : 13 ≤ q)
    (rw0 : s = {3,x,r,p,q}) (wide : 4*(x-1)*(r-1)*(p-1)*(q-1)<3*x*r*p*q)
    (bd : (∏ i ∈ s, i^e i) ≤ (3*s.card*(∏ i ∈ s, (e i+1))*(∏ i ∈ s, (i-1))^2)^(2^s.card-1)) :
    let n := ∏ i ∈ s, i^e i
    n < 2^19530 ∧ (r=7 → n < 2^18972) ∧ (17 ≤ r → n < 2^7626) ∧ (x=7 → n < 2^6975) := by
  have h3 : 3 ∈ s := by rw [rw0];simp
  have xm : x ∈ s := by rw [rw0];simp
  have x5 : 5 ≤ x := by omega
  have rm : r ∈ s := by rw [rw0];simp
  have pm : p ∈ s := by rw [rw0];simp
  have qm : q ∈ s := by rw [rw0];simp
  have r0 := (g r rm).1
  have p0 := (g p pm).1
  have q0 := (g q qm).1
  have ps := limits hx xr hr rp pq r0 p0 q0 wide
  have aux := split_five x5 xr rp pq rw0
  have th := cutoff hc g h eq
  have height : 3^e 3*x^e x*r^e r*p^e p*q^e q ≤
      (15*((e 3+1)*(e x+1)*(e r+1)*(e p+1)*(e q+1))*(2*(x-1)*(r-1)*(p-1))^2*(q-1)^2)^31 := by
    rw [hc,aux,aux,aux] at bd
    norm_num only [Nat.reducePow,Nat.reduceSub,Nat.reduceMul] at bd
    convert bd using 1
    · ring
    congr 1
    ring
  have threshold : let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^e 3 ∨ t ≤ x^e x ∨ t ≤ r^e r ∨ t ≤ p^e p ∨ t ≤ q^e q) →
        t ≤ 15*(D 3 (e 3) t*(D x (e x) t*(D r (e r) t*(D p (e p) t*D q (e q) t)))) := by
    intro D t le
    have m : ∃ z ∈ s, t ≤ z^e z := by
      rcases le with z|z|z|z|z
      · exact ⟨3,h3,z⟩
      · exact ⟨x,xm,z⟩
      · exact ⟨r,rm,z⟩
      · exact ⟨p,pm,z⟩
      exact ⟨q,qm,z⟩
    have u := th t m
    rw [aux] at u
    exact u
  have cut := uniform x5 xr rp pq hr hp hq (g p pm).2.2.1 (g q qm).2.2.1 ps threshold height
  dsimp only
  rw [aux]
  simpa only [mul_assoc] using cut

lemma telescoping {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    (p-1)*(∑ y ∈ range (e+1), p^y) + 1 = p*p^e ∧
    (p-1)*(∑ y ∈ range (e+1), p^y*(y+1)) + (∑ y ∈ range (e+1), p^y) = p*((e+1)*p^e) := by
  obtain ⟨q,hq⟩ : ∃ q, p = q+1 := ⟨p-1,by omega⟩
  subst p
  simp only [Nat.add_sub_cancel]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ,sum_range_succ (fun i => (q+1)^i*(i+1)),pow_succ]
    constructor
    · linarith only [ih.1]
    · linarith only [ih.2]

lemma scale_pos {p : ℕ} (hp : 3 ≤ p) (e : ℕ) : 0 < ((e+1)*p^e) := by
  positivity

-- Combine lower bounds for the exponents before estimating the distance from the limiting product.

lemma product_loss (s : Finset ℕ) (A B P W : ℕ → ℕ) (u : ℕ)
    (le : ∀ i ∈ s, A i ≤ B i)
    (h : ∀ i ∈ s, P i*A i ≤ W i*A i + u*(B i-A i)) :
    (∑ i ∈ s, P i)*(∏ i ∈ s, A i) ≤
      (∑ i ∈ s, W i)*(∏ i ∈ s, A i) + u*((∏ i ∈ s, B i)-(∏ i ∈ s, A i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have i := ih (fun i hi => le i (mem_insert_of_mem hi))
      (fun i hi => h i (mem_insert_of_mem hi))
    have l := le a (mem_insert_self _ _)
    have t : (∏ i ∈ s, A i) ≤ ∏ i ∈ s, B i :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => le i (mem_insert_of_mem hi))
    rw [prod_insert ha,prod_insert ha,sum_insert ha,sum_insert ha]
    have b := h a (mem_insert_self _ _)
    have e : (B a-A a)*(∏ i ∈ s,A i)+A a*((∏ i ∈ s,B i)-(∏ i ∈ s,A i)) ≤
        B a*(∏ i ∈ s,B i)-A a*(∏ i ∈ s,A i) := by
      apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (B a-A a) t) _)
      rw [Nat.sub_mul,Nat.mul_sub]
      have m := Nat.mul_le_mul_right (∏ i ∈ s,B i) l
      have n := Nat.mul_le_mul_left (A a) t
      omega
    linarith only [Nat.mul_le_mul_left (A a) i,Nat.mul_le_mul_right (∏ i ∈ s,A i) b,
      Nat.mul_le_mul_left u e]

lemma tangent {a b d w h p u : ℕ}
    (m : a ≤ d*h*b) (bound : p^2*d ≤ 4*u*w) : p*a ≤ w*h*a + u*b := by
  by_cases z : p ≤ w*h
  · exact (Nat.mul_le_mul_right a z).trans (Nat.le_add_right _ _)
  let r := p-w*h
  have v : p = r+w*h := by unfold r; omega
  have sq : 4*(r*h)*w ≤ p^2 := by
    rw [v]
    linarith only [mean_two r (w*h)]
  have l : r*(d*h) ≤ u := by
    by_cases hw : w=0
    · have := Nat.eq_zero_of_le_zero (show p^2*d ≤ 0 by simpa [hw] using bound)
      have hp : p ≠ 0 := by omega
      have hd : d=0 := (Nat.mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hp)
      rw [hd];simp
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*w by omega)
    linarith only [Nat.mul_le_mul_right d sq,bound]
  linarith only [Nat.mul_le_mul_left r m,Nat.mul_le_mul_right b l,
    congrArg (fun z => z*a) v]

-- Convert moment and geometric products into a lower bound for a weighted sum of exponents.

lemma full_term {p : ℕ} (e : ℕ) :
    (∑ y ∈ range (e+1), p^y*(y+1)) ≤ (e+1)*(∑ y ∈ range (e+1), p^y) := by
  rw [mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm (e+1)]
  exact Nat.mul_le_mul_left _ (mem_range.mp hi)

lemma total_loss (s : Finset ℕ) (e v w : ℕ → ℕ) (u : ℕ)
    (hp : ∀ i ∈ s, 3 ≤ i)
    (pr : ∀ i ∈ s, (v i)^2*(i-1) ≤ 4*u*w i) :
    let a := (∏ i ∈ s, (i-1))*(∏ i ∈ s, (∑ y ∈ range (e i+1), i^y*(y+1)))
    let z := (∏ i ∈ s, i)*(∏ i ∈ s, ((e i+1)*i^(e i)))
    (∑ i ∈ s, v i)*a ≤ (∑ i ∈ s, w i*(e i+1))*a+u*(z-a) := by
  let A (i : ℕ) := (i-1)*(∑ y ∈ range (e i+1), i^y*(y+1))
  let Z (i : ℕ) := i*((e i+1)*i^(e i))
  have f (i : ℕ) (hi : i ∈ s) : A i+(∑ y ∈ range (e i+1), i^y)=Z i := (telescoping (hp i hi) _).2
  have t := product_loss s A Z v (fun i => w i*(e i+1)) u
    (fun i hi => (Nat.le_add_right _ _).trans_eq (f i hi))
    (fun i hi => by
      rw [← f i hi,Nat.add_sub_cancel_left]
      exact tangent (show A i ≤ (i-1)*(e i+1)*(∑ y ∈ range (e i+1), i^y) by
        rw [mul_assoc (i-1)]
        exact Nat.mul_le_mul_left _ (full_term _)) (pr i hi))
  simpa only [A,Z,prod_mul_distrib] using t

lemma sum_limit {s : Finset ℕ} {e w : ℕ → ℕ} {L : ℕ}
    (we : ∀ i ∈ s, 2^w i ≤ i^100)
    (h : (∏ i ∈ s, i^e i) < 2^L) :
    (∑ i ∈ s, w i*(e i+1)) < 100*L+(∑ i ∈ s, w i) := by
  simp only [mul_add,mul_one,sum_add_distrib]
  apply Nat.add_lt_add_right
  have cmp : (∏ x ∈ s, (2:ℕ)^(w x*e x)) ≤ ∏ x ∈ s, (x^e x)^100 := by
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro x hx
    rw [pow_mul,←pow_mul x,mul_comm (e x),pow_mul]
    exact Nat.pow_le_pow_left (we x hx) _
  rw [prod_pow,Finset.prod_pow_eq_pow_sum] at cmp
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [mul_comm 100,pow_mul]
  exact cmp.trans_lt (Nat.pow_lt_pow_left h (by decide))

lemma must_gap {R F A T S b d W P C u : ℕ} (rs : 0 < R*S) (rf : 2*F < R)
    (sum : A+T=2*F*S) (loss : P*A ≤ W*A+u*(R*S-A))
    (small : b*d*T ≤ 2*(R*S)) (hb : b = d+2) (hd : 1 < d)
    (low : W < C) (high : C*(d-1)+u ≤ P*(d-1)) : R < b*(R-2*F) := by
  by_contra! h
  have le : A ≤ R*S := (Nat.le_add_right A _).trans (sum.trans_le (Nat.mul_le_mul_right _ rf.le))
  have sub : (R-2*F)*S+2*F*S=R*S := by rw [← add_mul,Nat.sub_add_cancel rf.le]
  have z : d*(R*S-A) ≤ R*S := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
    have g : b*((R-2*F)*S) ≤ R*S := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ h
    have a1 : R*S-A=(R-2*F)*S+T := by omega
    rw [a1]
    linarith only [Nat.mul_le_mul_left d g,small,congrArg (fun y => y*(R*S)) hb]
  have q : (d-1)*(R*S-A) ≤ A := by rw [Nat.sub_mul];omega
  have ap : 0 < A := by
    by_contra! h
    rw [show A=0 by omega,Nat.sub_zero] at z
    exact (Nat.not_lt.mpr z) (by simpa using Nat.mul_lt_mul_of_pos_right hd rs)
  have h1 := Nat.mul_lt_mul_of_pos_right low (show 0 < (d-1)*A by
    exact Nat.mul_pos (by omega) ap)
  linarith only [Nat.mul_le_mul_right A high,Nat.mul_le_mul_left u q,
    Nat.mul_le_mul_left (d-1) loss,h1]

-- The geometric product is small compared with the total deficit when the ratio is close to two.

lemma first_pair {R F x a c b d : ℕ} (rf : 2*F < R) (large : b*(R-2*F) ≤ R)
    (hx : x ≤ 7) (bd : d ≤ b)
    (h3 : R*(16-(3-1)) ≤ 16*(R-2*F)*3*(a+1))
    (h : R*(16-(x-1)) ≤ 16*(R-2*F)*x*(c+1)) :
    b*d ≤ 2*((a+1)*((c+1)*27)) := by
  have pos : 0 < R-2*F := by omega
  have l : b*14 ≤ 48*(a+1) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    norm_num only [Nat.reduceSub] at h3
    linarith only [Nat.mul_le_mul_right 14 large,h3]
  have r : d*10 ≤ 112*(c+1) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have m := (Nat.mul_le_mul_right (R-2*F) bd).trans large
    have n := Nat.mul_le_mul m (show 10 ≤ 16-(x-1) by omega)
    linarith only [n,h,Nat.mul_le_mul_right (16*(R-2*F)*(c+1)) hx]
  linarith only [Nat.mul_le_mul l r,Nat.zero_le ((a+1)*(c+1))]

lemma upper_tail {s : Finset ℕ} {e : ℕ → ℕ} {x r p q b d : ℕ}
    (hc : s.card = 5) (g : (∀ y ∈ s, Nat.Prime y ∧ Odd y ∧ 0 < e y ∧ (y≠3 → 2 ≤ e y))) (hx : x=5 ∨ x=7)
    (xr : x < r) (rp : r < p) (pq : p < q) (w : s = {3,x,r,p,q}) (db : d ≤ b)
    (rf : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
    (large : b*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) ≤ ∏ i ∈ s, i)
    (off : ∀ p ∈ s, ∀ c ≤ (∏ i ∈ s.erase p, (e i+1)),
      (∏ i ∈ s, i)*(c-(p-1)) ≤ c*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1)))*p*(e p+1)) :
    b*d*((∏ i ∈ s, (i-1))*(∏ i ∈ s, (∑ y ∈ range (e i+1), i^y))) ≤
      2*((∏ i ∈ s, i)*(∏ i ∈ s, ((e i+1)*i^(e i)))) := by
  have fixed (y : ℕ) (hy : y ∈ s) :
      16 ≤ ∏ i ∈ s.erase y, (e i+1) := by
    have t : ∀ i ∈ s.erase y, 2 ≤ e i+1 :=
      fun i hi => Nat.succ_le_succ (g i (mem_erase.mp hi).2).2.2.1
    have k := prod_le_prod (s:=s.erase y) (f:=fun _ => 2) (fun _ _ => Nat.zero_le _) t
    rw [prod_const,card_erase_of_mem hy,hc] at k
    exact k
  have m3 : 3 ∈ s := by rw [w];simp
  have mx : x ∈ s := by rw [w];simp
  have h := first_pair (x:=x) rf large (by omega) db (off 3 m3 _ (fixed 3 m3)) (off x mx _ (fixed x mx))
  have dn (y : ℕ) (hy : y ∈ s) (ne : y ≠ 3) : 3 ≤ e y+1 := Nat.succ_le_succ ((g y hy).2.2.2 ne)
  have bd : b*d ≤ 2*(∏ i ∈ s, (e i+1)) := by
    rw [split_five (by omega) xr rp pq w]
    refine h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)))
    exact Nat.mul_le_mul (dn r (by rw [w];simp) (by omega))
      (Nat.mul_le_mul (dn p (by rw [w];simp) (by omega)) (dn q (by rw [w];simp) (by omega)))
  have top : (∏ i ∈ s, (i-1)*(∑ y ∈ range (e i+1), i^y)) ≤ ∏ i ∈ s, i*i^e i := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    have m := (size (g i hi).1 (g i hi).2.1).1
    exact (Nat.le_add_right _ _).trans_eq (telescoping m _).1
  simp only [prod_mul_distrib] at top
  refine (Nat.mul_le_mul bd top).trans_eq ?_
  simp only [prod_mul_distrib]
  ring

-- A finite list of inequalities on small bases gives a test for how close the limiting ratio can be to two.

lemma joint_test {s : Finset ℕ} {e : ℕ → ℕ} {x r p q b d L u : ℕ}
    (hc : s.card = 5) (g : (∀ y ∈ s, Nat.Prime y ∧ Odd y ∧ 0 < e y ∧ (y≠3 → 2 ≤ e y))) (eq : ((∏ i ∈ s, (∑ y ∈ range (e i+1), i^y*(y+1))) + (∏ i ∈ s, (∑ y ∈ range (e i+1), i^y)) =
      2*(∏ i ∈ s, ((e i+1)*i^(e i))))) (hx : x=5 ∨ x=7)
    (xr : x < r) (rp : r < p) (pq : p < q) (w : s = {3,x,r,p,q})
    (bd : b=d+2) (hd : 1 < d)
    (sz : (∏ i ∈ s, i^e i) < 2^L)
    (v : ℕ → ℕ) (wt : ℕ → ℕ)
    (pr : ∀ i ∈ s, v i^2*(i-1) ≤ 4*u*wt i)
    (we : ∀ i ∈ s, 2^wt i ≤ i^100)
    (hi : (100*L+(∑ i ∈ s, wt i))*(d-1)+u ≤ (∑ i ∈ s, v i)*(d-1)) :
    (∏ i ∈ s, i) < b*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) := by
  have hp (i : ℕ) (hi : i ∈ s) := (size (g i hi).1 (g i hi).2.1).1
  obtain ⟨rf,_,_,off,_,_⟩ := support_test (s:=s) (e:=e) hp
    (fun z hz => (g z hz).1) (fun z hz => (g z hz).2.2.1) hc.ge (by rw [w]; simp) eq
  have rs := Nat.mul_pos
    (show 0 < ∏ i ∈ s, i from prod_pos fun i hi => (g i hi).1.pos)
    (show 0 < ∏ i ∈ s, ((e i+1)*i^(e i)) from prod_pos fun i hi => scale_pos (hp i hi) _)
  have st : (∏ i ∈ s,(i-1))*(∏ i ∈ s,(∑ y ∈ range (e i+1), i^y*(y+1)))+
      (∏ i ∈ s,(i-1))*(∏ i ∈ s,(∑ y ∈ range (e i+1), i^y)) =
      2*(∏ i ∈ s,(i-1))*(∏ i ∈ s,((e i+1)*i^(e i))) := by
    rw [← mul_add,eq]
    ring
  by_contra! h
  have low := sum_limit we sz
  have tail := upper_tail hc g hx xr rp pq w (by omega : d ≤ b) rf h off
  exact h.not_gt (must_gap rs rf st (total_loss s e v wt u hp pr) tail bd hd low hi)

lemma round_up (m a : ℕ) (ha : 0 < a) : m ≤ a*((m+a-1)/a) := by
  have h := Nat.mod_lt (m+a-1) ha
  have l := Nat.div_add_mod (m+a-1) a
  omega

lemma ready_test {s : Finset ℕ} {e : ℕ → ℕ} {x r p q b d L u A B C D : ℕ}
    (hc : s.card = 5) (g : (∀ y ∈ s, Nat.Prime y ∧ Odd y ∧ 0 < e y ∧ (y≠3 → 2 ≤ e y))) (eq : ((∏ i ∈ s, (∑ y ∈ range (e i+1), i^y*(y+1))) + (∏ i ∈ s, (∑ y ∈ range (e i+1), i^y)) =
      2*(∏ i ∈ s, ((e i+1)*i^(e i))))) (hx : x=5 ∨ x=7)
    (xr : x < r) (rp : r < p) (pq : p < q) (w : s = {3,x,r,p,q})
    (bd : b=d+2) (hd : 1 < d) (hu : 0 < u)
    (sz : (∏ i ∈ s, i^e i) < 2^L)
    (ta : let i := (A^2*(3-1)+4*u-1)/(4*u)
          2^i ≤ 3^100 ∧ i ≤ 1000)
    (tb : let i := (B^2*(x-1)+4*u-1)/(4*u)
          2^i ≤ x^100 ∧ i ≤ 1000)
    (tc : let i := (C^2*(r-1)+4*u-1)/(4*u)
          2^i ≤ r^100 ∧ i ≤ 1000)
    (td : let i := (D^2*(p-1)+4*u-1)/(4*u)
          2^i ≤ p^100 ∧ i ≤ 1000)
    (hi : (100*L+4000)*(d-1)+u ≤ (A+B+C+D)*(d-1)) :
    (∏ i ∈ s, i) < b*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) := by
  let v (i : ℕ) := if i=3 then A else if i=x then B else if i=r then C else if i=p then D else 0
  let wt (i : ℕ) := (v i^2*(i-1)+4*u-1)/(4*u)
  have pr (i : ℕ) (_ : i ∈ s) : v i^2*(i-1) ≤ 4*u*wt i := round_up _ _ (by positivity)
  have h0 : 0 < 4*u := by positivity
  have v3 : v 3 = A := by simp [v]
  have vx : v x = B := by simp [v,show x≠3 by omega]
  have vr : v r = C := by simp [v,show r≠3 by omega,xr.ne']
  have vp : v p = D := by simp [v,show p≠3 by omega,show p≠x by omega,rp.ne']
  have vq : v q = 0 := by
    simp [v,show q≠3 by omega,show q≠x by omega,show q≠r by omega,pq.ne']
  have wq : wt q = 0 := by
    simp only [wt,vq,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,zero_add]
    exact Nat.div_eq_of_lt (by omega)
  have va : 2^wt 3 ≤ 3^100 ∧ wt 3 ≤ 1000 := by unfold wt; rw [v3];exact ta
  have vb : 2^wt x ≤ x^100 ∧ wt x ≤ 1000 := by unfold wt; rw [vx];exact tb
  have vc : 2^wt r ≤ r^100 ∧ wt r ≤ 1000 := by unfold wt; rw [vr];exact tc
  have vd : 2^wt p ≤ p^100 ∧ wt p ≤ 1000 := by unfold wt; rw [vp];exact td
  apply joint_test hc g eq hx xr rp pq w bd hd sz v wt pr
  · intro i h
    rw [w] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact va.1
    · exact vb.1
    · exact vc.1
    · exact vd.1
    rw [wq,pow_zero]
    exact Nat.one_le_pow _ _ (by omega)
  have aux (f : ℕ → ℕ) : (∑ i ∈ s, f i)=f 3+(f x+(f r+(f p+f q))) := by
    rw [w,sum_insert,sum_insert,sum_insert,sum_insert,sum_singleton] <;> simp <;> omega
  rw [aux,aux,v3,vx,vr,vp,vq,wq]
  simp only [add_zero,← add_assoc]
  apply le_trans _ hi
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

-- Small integer comparisons for the five ranges of the third and fourth primes.

set_option maxHeartbeats 1300000 in
lemma ratio_5_17 {s : Finset ℕ} {e : ℕ → ℕ} {r p q : ℕ}
    (hc : s.card = 5) (g : (∀ y ∈ s, Nat.Prime y ∧ Odd y ∧ 0 < e y ∧ (y≠3 → 2 ≤ e y))) (eq : ((∏ i ∈ s, (∑ y ∈ range (e i+1), i^y*(y+1))) + (∏ i ∈ s, (∑ y ∈ range (e i+1), i^y)) =
      2*(∏ i ∈ s, ((e i+1)*i^(e i)))))
    (xr : 5 < r) (rp : r < p) (pq : p < q) (w : s = {3,5,r,p,q})
    (rr : r ≤ 17) (pp : p ≤ 503)
    (sz : (∏ i ∈ s, i^e i) < 2^7626) :
    (∏ i ∈ s, i) < 1500*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) := by
  have tc : ∀ z : Fin 18, 3 ≤ z.val →
      let i := (346079^2*(z.val-1)+4*1174227749-1)/(4*1174227749)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  have td : ∀ z : Fin 504, 3 ≤ z.val →
      let i := (91611^2*(z.val-1)+4*1174227749-1)/(4*1174227749)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  exact ready_test (d:=1498) (u:=1174227749) (x:=5)
    (A:=609143) (B:=521939) (C:=346079) (D:=91611)
    hc g eq (by decide) xr rp pq w (by decide) (by decide) (by decide) sz
    (by decide +kernel) (by decide +kernel) (tc ⟨r,Nat.lt_succ_of_le rr⟩ (by dsimp;omega)) (td ⟨p,Nat.lt_succ_of_le pp⟩ (by dsimp;omega))
    (by decide +kernel)

set_option maxHeartbeats 1300000 in
lemma ratio_5_23 {s : Finset ℕ} {e : ℕ → ℕ} {r p q : ℕ}
    (hc : s.card = 5) (g : (∀ y ∈ s, Nat.Prime y ∧ Odd y ∧ 0 < e y ∧ (y≠3 → 2 ≤ e y))) (eq : ((∏ i ∈ s, (∑ y ∈ range (e i+1), i^y*(y+1))) + (∏ i ∈ s, (∑ y ∈ range (e i+1), i^y)) =
      2*(∏ i ∈ s, ((e i+1)*i^(e i)))))
    (xr : 5 < r) (rp : r < p) (pq : p < q) (w : s = {3,5,r,p,q})
    (rr : r ≤ 23) (pp : p ≤ 181)
    (sz : (∏ i ∈ s, i^e i) < 2^7626) :
    (∏ i ∈ s, i) < 1500*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) := by
  have tc : ∀ z : Fin 24, 3 ≤ z.val →
      let i := (313170^2*(z.val-1)+4*1193398892-1)/(4*1193398892)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  have td : ∀ z : Fin 182, 3 ≤ z.val →
      let i := (140937^2*(z.val-1)+4*1193398892-1)/(4*1193398892)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  exact ready_test (d:=1498) (u:=1193398892) (x:=5)
    (A:=614096) (B:=526182) (C:=313170) (D:=140937)
    hc g eq (by decide) xr rp pq w (by decide) (by decide) (by decide) sz
    (by decide +kernel) (by decide +kernel) (tc ⟨r,Nat.lt_succ_of_le rr⟩ (by dsimp;omega)) (td ⟨p,Nat.lt_succ_of_le pp⟩ (by dsimp;omega))
    (by decide +kernel)

set_option maxHeartbeats 1300000 in
lemma ratio_5_41 {s : Finset ℕ} {e : ℕ → ℕ} {r p q : ℕ}
    (hc : s.card = 5) (g : (∀ y ∈ s, Nat.Prime y ∧ Odd y ∧ 0 < e y ∧ (y≠3 → 2 ≤ e y))) (eq : ((∏ i ∈ s, (∑ y ∈ range (e i+1), i^y*(y+1))) + (∏ i ∈ s, (∑ y ∈ range (e i+1), i^y)) =
      2*(∏ i ∈ s, ((e i+1)*i^(e i)))))
    (xr : 5 < r) (rp : r < p) (pq : p < q) (w : s = {3,5,r,p,q})
    (rr : r ≤ 41) (pp : p ≤ 61)
    (sz : (∏ i ∈ s, i^e i) < 2^7626) :
    (∏ i ∈ s, i) < 1500*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) := by
  have tc : ∀ z : Fin 42, 3 ≤ z.val →
      let i := (255179^2*(z.val-1)+4*1217136187-1)/(4*1217136187)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  have td : ∀ z : Fin 62, 3 ≤ z.val →
      let i := (219356^2*(z.val-1)+4*1217136187-1)/(4*1217136187)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  exact ready_test (d:=1498) (u:=1217136187) (x:=5)
    (A:=620173) (B:=531390) (C:=255179) (D:=219356)
    hc g eq (by decide) xr rp pq w (by decide) (by decide) (by decide) sz
    (by decide +kernel) (by decide +kernel) (tc ⟨r,Nat.lt_succ_of_le rr⟩ (by dsimp;omega)) (td ⟨p,Nat.lt_succ_of_le pp⟩ (by dsimp;omega))
    (by decide +kernel)

set_option maxHeartbeats 1300000 in
lemma ratio_7_13 {s : Finset ℕ} {e : ℕ → ℕ} {r p q : ℕ}
    (hc : s.card = 5) (g : (∀ y ∈ s, Nat.Prime y ∧ Odd y ∧ 0 < e y ∧ (y≠3 → 2 ≤ e y))) (eq : ((∏ i ∈ s, (∑ y ∈ range (e i+1), i^y*(y+1))) + (∏ i ∈ s, (∑ y ∈ range (e i+1), i^y)) =
      2*(∏ i ∈ s, ((e i+1)*i^(e i)))))
    (xr : 7 < r) (rp : r < p) (pq : p < q) (w : s = {3,7,r,p,q})
    (rr : r ≤ 13) (pp : p ≤ 47)
    (sz : (∏ i ∈ s, i^e i) < 2^6975) :
    (∏ i ∈ s, i) < 1152*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) := by
  have tc : ∀ z : Fin 14, 3 ≤ z.val →
      let i := (315763^2*(z.val-1)+4*808429492-1)/(4*808429492)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  have td : ∀ z : Fin 48, 3 ≤ z.val →
      let i := (197523^2*(z.val-1)+4*808429492-1)/(4*808429492)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  exact ready_test (d:=1150) (u:=808429492) (x:=7)
    (A:=505434) (B:=388467) (C:=315763) (D:=197523)
    hc g eq (by decide) xr rp pq w (by decide) (by decide) (by decide) sz
    (by decide +kernel) (by decide +kernel) (tc ⟨r,Nat.lt_succ_of_le rr⟩ (by dsimp;omega)) (td ⟨p,Nat.lt_succ_of_le pp⟩ (by dsimp;omega))
    (by decide +kernel)

set_option maxHeartbeats 1300000 in
lemma ratio_7_19 {s : Finset ℕ} {e : ℕ → ℕ} {r p q : ℕ}
    (hc : s.card = 5) (g : (∀ y ∈ s, Nat.Prime y ∧ Odd y ∧ 0 < e y ∧ (y≠3 → 2 ≤ e y))) (eq : ((∏ i ∈ s, (∑ y ∈ range (e i+1), i^y*(y+1))) + (∏ i ∈ s, (∑ y ∈ range (e i+1), i^y)) =
      2*(∏ i ∈ s, ((e i+1)*i^(e i)))))
    (xr : 7 < r) (rp : r < p) (pq : p < q) (w : s = {3,7,r,p,q})
    (rr : r ≤ 19) (pp : p ≤ 23)
    (sz : (∏ i ∈ s, i^e i) < 2^6975) :
    (∏ i ∈ s, i) < 1152*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) := by
  have tc : ∀ z : Fin 20, 3 ≤ z.val →
      let i := (280006^2*(z.val-1)+4*832111732-1)/(4*832111732)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  have td : ∀ z : Fin 24, 3 ≤ z.val →
      let i := (261504^2*(z.val-1)+4*832111732-1)/(4*832111732)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  exact ready_test (d:=1150) (u:=832111732) (x:=7)
    (A:=512783) (B:=394116) (C:=280006) (D:=261504)
    hc g eq (by decide) xr rp pq w (by decide) (by decide) (by decide) sz
    (by decide +kernel) (by decide +kernel) (tc ⟨r,Nat.lt_succ_of_le rr⟩ (by dsimp;omega)) (td ⟨p,Nat.lt_succ_of_le pp⟩ (by dsimp;omega))
    (by decide +kernel)

-- Uniform separation of the limiting Euler product from two.

lemma small_three {s : Finset ℕ} {r p q : ℕ} (hr : 7 ≤ r) (rp : r < p)
    (pq : p < q) (w : s = {3,5,r,p,q}) (rr : r ≤ 13) :
    (∏ i ∈ s, i) < 65*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) := by
  have aux := split_five (by decide : 5 ≤ 5) (by omega) rp pq w
  rw [aux,aux]
  have x : (p-1)*(q-1) < p*q := by
    exact (Nat.mul_le_mul_left _ (Nat.sub_le q 1)).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  have m : (r-1)*((p-1)*(q-1)) < (r-1)*(p*q) :=
    Nat.mul_lt_mul_of_pos_left x (by omega)
  have z : 13*((r-1)*((p-1)*(q-1))) < 12*(r*(p*q)) := by
    linarith only [m,Nat.mul_le_mul_right (p*q) (show 13*(r-1) ≤ 12*r by omega)]
  norm_num only [Nat.reduceSub]
  omega

lemma separated {s : Finset ℕ} {e : ℕ → ℕ} {x r p q : ℕ}
    (hc : s.card = 5) (g : (∀ y ∈ s, Nat.Prime y ∧ Odd y ∧ 0 < e y ∧ (y≠3 → 2 ≤ e y))) (eq : ((∏ i ∈ s, (∑ y ∈ range (e i+1), i^y*(y+1))) + (∏ i ∈ s, (∑ y ∈ range (e i+1), i^y)) =
      2*(∏ i ∈ s, ((e i+1)*i^(e i))))) (hx : x=5 ∨ x=7)
    (xr : x < r) (hr : 7 ≤ r) (rp : r < p) (pq : p < q)
    (w : s = {3,x,r,p,q}) (wide : 4*(x-1)*(r-1)*(p-1)*(q-1)<3*x*r*p*q)
    (s5 : 17 ≤ r → (∏ i ∈ s, i^e i) < 2^7626)
    (s7 : x=7 → (∏ i ∈ s, i^e i) < 2^6975) :
    let R := ∏ i ∈ s, i
    let F := ∏ i ∈ s, (i-1)
    R < 1500*(R-2*F) ∧ (x=7 → R < 1152*(R-2*F)) := by
  have r0 := (g r (by rw [w]; simp)).1
  have p0 := (g p (by rw [w]; simp)).1
  have q0 := (g q (by rw [w]; simp)).1
  have l := limits hx xr hr rp pq r0 p0 q0 wide
  rcases hx with rfl|rfl
  · refine ⟨?_,fun h => False.elim (by omega)⟩
    by_cases v : r ≤ 13
    · exact (small_three hr rp pq w v).trans_le (Nat.mul_le_mul_right _ (by decide))
    have h : 17 ≤ r := by omega
    have e : 16*(r-1)*(p-1)*(q-1)<15*r*p*q := wide
    have fp := floor_pair e (by omega) rp pq r0 p0 q0
    by_cases rr : r ≤ 17
    · exact ratio_5_17 hc g eq xr rp pq w rr (by omega) (s5 h)
    by_cases rt : r ≤ 23
    · exact ratio_5_23 hc g eq xr rp pq w rt (by omega) (s5 h)
    exact ratio_5_41 hc g eq xr rp pq w (by omega) (by omega) (s5 h)
  have e : 8*(r-1)*(p-1)*(q-1)<7*r*p*q := by
    norm_num only [Nat.reduceSub] at wide
    linarith only [wide]
  have m : (∏ i ∈ s, i) < 1152*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) := by
    by_cases h : r ≤ 13
    · exact ratio_7_13 hc g eq xr rp pq w h (by omega) (s7 rfl)
    have fp := finite_pairs e (by omega) rp pq r0 p0 q0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at fp
    exact ratio_7_19 hc g eq xr rp pq w (by omega) (by omega) (s7 rfl)
  exact ⟨m.trans_le (Nat.mul_le_mul_right _ (by decide)),fun _ => m⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a17356bed20cd1cb20f8b0e5885fc8a59d57638/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.lean
-- Credit: @a458312
lemma sum_bounds {q b c f : ℕ} (hq : 1 < q) (hb : 0 < b) (hf : 0 < f) :
    let l := f*b+c
    let s := ∑ j ∈ range f, q^j*((j+1)*b+c)
    l*q^(f-1) ≤ s ∧ (q-1)*s < l*q^f := by
  dsimp only
  constructor
  · have h := Finset.single_le_sum (f:=fun j => q^j*((j+1)*b+c))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show f-1 < f by omega))
    rw [Nat.sub_add_cancel hf, mul_comm (q^(f-1))] at h
    exact h
  · have lim : (∑ j ∈ range f, q^j*((j+1)*b+c)) ≤
        (∑ j ∈ range f, q^j)*(f*b+c) := by
      rw [sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Finset.mem_range.mp hj)) _)
    have geom : (q-1)*(∑ j ∈ range f, q^j) + 1 = q^f := by
      clear lim hf
      induction f with
      | zero => simp
      | succ f ih =>
        rw [sum_range_succ,pow_succ]
        have e := congrArg (fun z : ℕ => z*q^f)
          (Nat.sub_add_cancel (show 1 ≤ q by omega))
        linarith only [ih,e]
    have eq := congrArg (fun z : ℕ => z*(f*b+c)) geom
    have pos : 0 < f*b+c := by positivity
    linarith only [Nat.mul_le_mul_left (q-1) lim,eq,pos]

lemma force_last {q f a b c : ℕ} (hq : 1 < q) (hb : 0 < b) (hf : 0 < f)
    (e : a*(q^f*(f+1)) =
      b*(∑ j ∈ range (f+1),q^j*(j+1)) + c*(∑ j ∈ range (f+1),q^j)) :
    let h := (f+1)*a-((f+1)*b+c)
    0 < h ∧ q = (f*b+c-1)/h+1 := by
  let h := (f+1)*a-((f+1)*b+c)
  let r := ∑ j ∈ range f, q^j*((j+1)*b+c)
  have he : h*q^f = r := by
    have shift : (f+1)*a*q^f = ((f+1)*b+c)*q^f + r := by
      have er : r = (∑ j ∈ range f,q^j*(j+1))*b + (∑ j ∈ range f,q^j)*c := by
        unfold r
        rw [sum_mul,sum_mul,← sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [sum_range_succ,sum_range_succ] at e
      linarith only [e,er]
    unfold h
    rw [Nat.sub_mul,shift,Nat.add_sub_cancel_left]
  have low : (f*b+c)*q^(f-1) ≤ r := (sum_bounds hq hb hf).1
  have high : (q-1)*r < (f*b+c)*q^f := (sum_bounds hq hb hf).2
  rw [← he] at low high
  have qpos : 0 < q := by omega
  have lh : (q-1)*h < f*b+c := by
    apply (Nat.mul_lt_mul_right (show 0 < q^f by positivity)).mp
    rwa [mul_assoc]
  have rh : f*b+c ≤ q*h := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q^(f-1) by positivity)
    rw [mul_comm q h, mul_assoc, ← pow_succ', Nat.sub_add_cancel hf]
    exact low
  have pos : 0 < f*b+c := by positivity
  have hp : 0 < h := by by_contra! h0; rw [show h = 0 by omega,mul_zero] at rh; omega
  have upper := (Nat.div_lt_iff_lt_mul hp).mpr (show f*b+c-1 < q*h by omega)
  have lower := (Nat.le_div_iff_mul_le hp).mpr (show (q-1)*h ≤ f*b+c-1 by omega)
  exact ⟨hp,show q = (f*b+c-1)/h+1 by omega⟩

lemma smaller_triple {r p q x y z h k : ℕ}
    (ineq : h*(r-1)*(p-1)*(q-1)<k*r*p*q)
    (test : ¬ (h*(x-1)*(y-1)*(z-1)<k*x*y*z))
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (xr : x ≤ r) (yp : y ≤ p) (zq : z ≤ q) : False := by
  have v := Nat.mul_le_mul (Nat.mul_le_mul (ratio_step hx xr) (ratio_step hy yp)) (ratio_step hz zq)
  apply test
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (r*p*q))
  have pos : 0 < x*y*z := by positivity
  linarith only [Nat.mul_lt_mul_of_pos_right ineq pos,Nat.mul_le_mul_left h v]

lemma ranked_five {r p q : ℕ}
    (h : 1600*(r-1)*(p-1)*(q-1)<1499*r*p*q) (hr : 17 ≤ r)
    (rp : r < p) (pq : p < q) (p0 : p.Prime) (q0 : q.Prime) :
    p≤433 ∧ (19 ≤ r → p≤179) ∧ (23 ≤ r → p≤89) ∧
    (223 ≤ p → q≤11574) ∧ (19 ≤ r → 97 ≤ p → q≤1290) ∧
    (23 ≤ r → 53 ≤ p → q≤586) ∧ (29 ≤ r → 37 ≤ p → q≤368) ∧
    (31 ≤ r → q≤199) ∧ (37 ≤ r → q≤76) ∧ (41 ≤ r → q≤59) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! a
    have pb : 439 ≤ p := gap (a:=434) p0 a (by decide +kernel)
    have qb : 443 ≤ q := gap (a:=440) q0 (by omega) (by decide +kernel)
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) hr pb qb
  · intro l
    by_contra! a
    have pb : 181 ≤ p := gap (a:=180) p0 a (by decide +kernel)
    have qb : 191 ≤ q := gap (a:=182) q0 (by omega) (by decide +kernel)
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l pb qb
  · intro l
    by_contra! a
    have pb : 97 ≤ p := gap (a:=90) p0 a (by decide +kernel)
    have qb : 101 ≤ q := gap (a:=98) q0 (by omega) (by decide +kernel)
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l pb qb
  · intro v
    by_contra! z
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) hr v (show 11575 ≤ q by omega)
  · intro l v
    by_contra! z
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l v (show 1291 ≤ q by omega)
  · intro l v
    by_contra! z
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l v (show 587 ≤ q by omega)
  · intro l v
    by_contra! z
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l v (show 369 ≤ q by omega)
  · intro l
    by_contra! z
    have v : 37 ≤ p := gap (a:=32) p0 (by omega) (by decide +kernel)
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l v (show 200 ≤ q by omega)
  · intro l
    by_contra! z
    have v : 41 ≤ p := gap (a:=38) p0 (by omega) (by decide +kernel)
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l v (show 77 ≤ q by omega)
  · intro l
    by_contra! z
    have v : 43 ≤ p := gap (a:=42) p0 (by omega) (by decide +kernel)
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l v (show 60 ≤ q by omega)

lemma ranked_seven {r p q : ℕ}
    (h : 9216*(r-1)*(p-1)*(q-1)<8057*r*p*q) (hr : 11 ≤ r)
    (rp : r < p) (pq : p < q) (r0 : r.Prime) (p0 : p.Prime) (q0 : q.Prime) :
    r ≤ 17 ∧ (29 ≤ p → q ≤ 250) ∧ (13 ≤ r → 19 ≤ p → q ≤ 3450) ∧
    (13 ≤ r → 23 ≤ p → q ≤ 101) ∧ (17 ≤ r → q ≤ 51) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra! a
    have rb : 19 ≤ r := gap (a:=18) r0 a (by decide +kernel)
    have pb : 23 ≤ p := gap (a:=20) p0 (by omega) (by decide +kernel)
    have qb : 29 ≤ q := gap (a:=24) q0 (by omega) (by decide +kernel)
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) rb pb qb
  · intro v
    by_contra! z
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) hr v (show 251 ≤ q by omega)
  · intro l v
    by_contra! z
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l v (show 3451 ≤ q by omega)
  · intro l v
    by_contra! z
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l v (show 102 ≤ q by omega)
  · intro l
    by_contra! z
    have v : 19 ≤ p := gap (a:=18) p0 (by omega) (by decide +kernel)
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l v (show 52 ≤ q by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2198914bfb6fcd5b1e4b73d35d832a100822d0db/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H4.R1.lean
-- Credit: @a458312
lemma geom_count {x : ℕ} (p : 0 < x) (e : ℕ) :
    e+1 ≤ (∑ i ∈ range (e+1), x^i) := by
  calc
    _ = ∑ _i ∈ range (e+1), 1 := by simp
    _ ≤ _ := sum_le_sum fun i _ => Nat.one_le_pow _ _ p

lemma digit_identity {p e L D : ℕ} (hp : 3 ≤ p) :
    D*((e+1)*p^e) = L*(∑ i ∈ range (e+1), p^i) ↔
      (p*L)*p^e = ((p-1)*D*(e+1))*p^e+L := by
  have t := (telescoping hp e).1
  constructor
  · intro h
    linarith only [congrArg (fun z : ℕ => (p-1)*z) h,congrArg (fun z : ℕ => L*z) t]
  intro h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p-1 by omega)
  linarith only [h,congrArg (fun z : ℕ => L*z) t]

lemma division {p e L D : ℕ} (hp : 3 ≤ p) (pos : 0 < L) :
    D*((e+1)*p^e) = L*(∑ i ∈ range (e+1), p^i) ↔
      0 < D ∧ e+1 = (p*L)/((p-1)*D) ∧ ((p*L)%((p-1)*D))*p^e = L := by
  have base : 0 < p := by omega
  have pe : 0 < p^e := by positivity
  have g : e+1 ≤ (∑ i ∈ range (e+1), p^i) := geom_count base e
  constructor
  · intro h
    have d : 0 < D := by
      by_contra! h0
      have z := Nat.mul_pos pos (show 0 < (∑ i ∈ range (e+1), p^i) by omega)
      rw [show D=0 by omega,zero_mul] at h
      omega
    let B := (p-1)*D
    have low : 2*D ≤ B := Nat.mul_le_mul_right _ (by omega)
    have b : 0 < B := by omega
    have u := (digit_identity hp).mp h
    have gt : B*(e+1)<p*L := by
      apply Nat.lt_of_mul_lt_mul_right (a:=p^e)
      rw [u]
      exact Nat.lt_add_of_pos_right pos
    let r := p*L-B*(e+1)
    have dec : r+B*(e+1) = p*L := Nat.sub_add_cancel gt.le
    have close : r*p^e=L := by
      change p*L*p^e=B*(e+1)*p^e+L at u
      linarith only [u,congrArg (fun n : ℕ => n*p^e) dec]
    have cap : r ≤ D := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos e)
      apply le_trans (Nat.mul_le_mul_left r g)
      apply le_of_eq
      apply Nat.eq_of_mul_eq_mul_right pe
      linarith only [h,congrArg (fun n : ℕ => n*(∑ i ∈ range (e+1), p^i)) close]
    have quot : (p*L)/B = e+1 := by
      apply Nat.le_antisymm
      · apply Nat.le_of_lt_succ
        apply (Nat.div_lt_iff_lt_mul b).mpr
        rw [mul_comm _ B,Nat.mul_succ]
        omega
      exact (Nat.le_div_iff_mul_le b).mpr (by rw [mul_comm];exact gt.le)
    have rem := Nat.mod_add_div (p*L) B
    rw [quot] at rem
    change 0<D ∧ e+1=(p*L)/B ∧ (p*L%B)*p^e=L
    rw [show p*L%B = r by omega]
    exact ⟨d,quot.symm,close⟩
  rintro ⟨_,q,r⟩
  apply (digit_identity hp).mpr
  have w := Nat.mod_add_div (p*L) ((p-1)*D)
  rw [← q] at w
  linarith only [r,congrArg (fun n : ℕ => n*p^e) w]

-- Exact exponent recovery on either side of the ratio threshold.

lemma directed {p e x y c d : ℕ} (hp : 3 ≤ p) (xy : y < x) :
    c*((e+1)*p^e) + y*(∑ i ∈ range (e+1), p^i) = d*((e+1)*p^e) + x*(∑ i ∈ range (e+1), p^i) ↔
      d < c ∧ e+1=p*(x-y)/((p-1)*(c-d)) ∧ (p*(x-y)%((p-1)*(c-d)))*p^e=x-y := by
  have g : 0 < (∑ i ∈ range (e+1), p^i) := (Nat.succ_pos e).trans_le (geom_count (by omega) e)
  have reduce (u : d<c) :
      c*((e+1)*p^e)+y*(∑ i ∈ range (e+1), p^i) = d*((e+1)*p^e)+x*(∑ i ∈ range (e+1), p^i) ↔
      (c-d)*((e+1)*p^e)=(x-y)*(∑ i ∈ range (e+1), p^i) := by
    have a := congrArg (fun z : ℕ => z*((e+1)*p^e)) (Nat.sub_add_cancel u.le)
    have b := congrArg (fun z : ℕ => z*(∑ i ∈ range (e+1), p^i)) (Nat.sub_add_cancel xy.le)
    constructor <;> intro t <;> linarith only [t,a,b]
  constructor
  · intro h
    have u : d < c := by
      by_contra! hle
      linarith only [h,Nat.mul_le_mul_right (((e+1)*p^e)) hle,Nat.mul_lt_mul_of_pos_right xy g]
    exact ⟨u,((division hp (by omega : 0 < x-y)).mp ((reduce u).mp h)).2⟩
  rintro ⟨u,v⟩
  exact (reduce u).mpr ((division hp (by omega : 0 < x-y)).mpr ⟨by omega,v⟩)

lemma isolate {p e X Y Z : ℕ} (hp : 3 ≤ p) :
    X*(∑ i ∈ range (e+1), p^i*(i+1))+Y*(∑ i ∈ range (e+1), p^i)=2*(Z*((e+1)*p^e)) ↔
    p*X*((e+1)*p^e)+(p-1)*Y*(∑ i ∈ range (e+1), p^i)=
      (2*(p-1)*Z)*((e+1)*p^e)+X*(∑ i ∈ range (e+1), p^i) := by
  have v := congrArg (fun z : ℕ => X*z) (telescoping hp e).2
  constructor
  · intro t
    linarith only [v,congrArg (fun z : ℕ => (p-1)*z) t]
  intro t
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p-1 by omega)
  linarith only [t,v]

-- The support after erasing 3 determines the missing exponent.

lemma double_lower {p e : ℕ} (hp : 5 ≤ p) (he : 2 ≤ e) :
    0 < (∑ i ∈ range (e+1), p^i) ∧
    2*(∑ i ∈ range (e+1), p^i) < (∑ i ∈ range (e+1), p^i*(i+1)) := by
  have pos := (Nat.succ_pos e).trans_le (geom_count (show 0 < p by omega) e)
  have f := (telescoping (by omega : 3 ≤ p) e).1
  have b : 2*p ≤ (p-1)*(e+1) := by
    have := Nat.mul_le_mul_left (p-1) (show 3 ≤ e+1 by omega)
    omega
  have t : 2*(∑ i ∈ range (e+1), p^i) ≤ (e+1)*p^e := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
    linarith only [f,Nat.mul_le_mul_right (p^e) b]
  refine ⟨pos,t.trans_lt ?_⟩
  rw [sum_range_succ,mul_comm _ (e+1)]
  have l : 0 < ∑ i ∈ range e,p^i*(i+1) := by
    have z := single_le_sum (f:=fun i => p^i*(i+1)) (s:=range e)
      (fun i _ => Nat.zero_le _) (show 0 ∈ range e from mem_range.mpr (by omega))
    exact lt_of_lt_of_le (by simp) z
  exact Nat.lt_add_of_pos_left l

lemma recover_three {x r p q a b j i f : ℕ} (hx : 5 ≤ x) (xr : x < r)
    (rp : r < p) (pq : p < q) (hb : 2 ≤ b) (hj : 2 ≤ j) (hi : 2 ≤ i) (hf : 2 ≤ f) :
    let M (z e : ℕ) := ∑ t ∈ range (e+1), z^t*(t+1)
    let G (z e : ℕ) := ∑ t ∈ range (e+1), z^t
    let S (z e : ℕ) := (e+1)*z^e
    let X := M x b*M r j*M p i*M q f
    let Y := G x b*G r j*G p i*G q f
    let Z := S x b*S r j*S p i*S q f
    (X*M 3 a+Y*G 3 a=2*(Z*S 3 a)) ↔
      2*Y < X ∧ 4*Z < 3*X ∧ a+1 = 3*(X-2*Y)/(2*(3*X-4*Z)) ∧
      3*(X-2*Y)%(2*(3*X-4*Z))*3^a = X-2*Y := by
  intro M G S X Y Z
  have zz : 2*Y < X := by
    have h {z e : ℕ} (hz : 5 ≤ z) (he : 2 ≤ e) :
        0 < G z e ∧ G z e ≤ M z e ∧ 2*G z e < M z e := by
      obtain ⟨a,b⟩ := double_lower hz he
      exact ⟨a,(show G z e ≤ 2*G z e by omega).trans b.le,b⟩
    obtain ⟨_,_,u⟩ := h hx hb
    obtain ⟨pr,vr,_⟩ := h (z:=r) (by omega) hj
    obtain ⟨pp,vp,_⟩ := h (z:=p) (by omega) hi
    obtain ⟨qp,vq,_⟩ := h (z:=q) (by omega) hf
    unfold Y X
    rw [← mul_assoc,← mul_assoc,← mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right u pr) pp) qp).trans_le
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ vr) vp) vq)
  rw [and_iff_right zz]
  exact (isolate (by decide : 3 ≤ 3)).trans (directed (by decide : 3 ≤ 3) zz)

lemma same_values {s : Finset ℕ} {e z : ℕ → ℕ} (a : ∀ i ∈ s, z i=e i) :
    let tests (e : ℕ → ℕ) :=
      ((∀ p ∈ s, p%3=2 → Even (e p)) ∧
        (∀ p ∈ s, p ≠ 3 →
          e p%3 = 0 ∨ e p%3 = 2 ∧ p%9 ≠ 7) ∧
        Odd (s.filter fun p => e p%3=2 ∧ (p%9=1 ∨ p%9=2 ∨ p%9=5 ∨ p%9=8)).card) ∧
      (∃ p ∈ s, Odd (e p)) ∧
      (∃ p ∈ s, e p%4 = 2) ∧
      (2^(s.filter fun p => Odd (e p)).card ∣
        ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1)) ∧
      let n := ∏ p ∈ s, p^e p
      let R := ∏ p ∈ s, p
      let F := ∏ p ∈ s, (p-1)
      let k := 3*s.card*(∏ p ∈ s, (e p+1))*F^2
      n ≤ k^(2^s.card-1) ∧
      (∃ i ∈ s, i^e i ≤ k) ∧
      (∀ p ∈ s, ∀ c ≤ (∏ i ∈ s.erase p, (e i+1)), R*(c-(p-1)) ≤ c*(R-2*F)*p*(e p+1)) ∧
      (∀ p ∈ s,
          let W := ∏ i ∈ s.erase p, ∑ j ∈ range (e i+1), i^j*(j+1)
          let G := ∏ i ∈ s.erase p, ∑ j ∈ range (e i+1), i^j
          W ≠ (p-1)*G ∧ W ≡ (p-1)*G+2*(p-1)^2*(∏ i ∈ s, (e i+1)*i^(e i)) [MOD p^(e p+1)]) ∧
      let unitCoeff : ℕ → ℕ := fun
        | 0 => 1
        | 1 => 1
        | 2 => 172
        | 3 => 2
        | 4 => 208
        | 5 => 176
        | 6 => 192
        | 7 => 16
        | _ => 0
      let digit (q e l : ℕ) :=
        ∑ j ∈ range 8, Nat.choose e j*q^j*unitCoeff (j+l)
      (2^s.card ∣ ∏ p ∈ s, (e p+2) ∧
      (∏ p ∈ s, (e p+2))/2^s.card * (∏ p ∈ s, digit (p/2) (e p) 1) +
        (∏ p ∈ s, digit (p/2) (e p) 0) ≡ 2*n [MOD 256])
    tests e → tests z := by
  intro tests h
  have b (x i : ℕ) (hi : i ∈ s.erase x) := a i (mem_erase.mp hi).2
  have c (i : ℕ) (hi : i ∈ s.filter (fun p => z p%4=2)) := a i (mem_filter.mp hi).1
  have d (i : ℕ) (hi : i ∈ s.filter (fun p => e p%4=2)) := a i (mem_filter.mp hi).1
  have ex (p : ℕ → ℕ → Prop) :
      (∃ i ∈ s, p i (z i)) ↔ (∃ i ∈ s, p i (e i)) := by
    constructor
    · rintro ⟨i,u,v⟩
      exact ⟨i,u,by rw [← a i u];exact v⟩
    rintro ⟨i,u,v⟩
    exact ⟨i,u,by rw [a i u];exact v⟩
  have v1 := ex (fun _ n => Odd n)
  have v2 := ex (fun _ n => n%4=2)
  have v3 (k : ℕ) := ex (fun i n => i^n ≤ k)
  unfold tests at *
  simpa +contextual (disch := assumption) only [a,b,c,d,v1,v2,v3] using h

lemma shape {s : Finset ℕ} {x r p q : ℕ}
    (hx : x=5 ∨ x=7) (xr : x < r) (hr : 7 ≤ r) (rp : r < p) (pq : p < q)
    (w : s = {3,x,r,p,q}) (r0 : r.Prime) (p0 : p.Prime) (q0 : q.Prime)
    (wide : 4*(x-1)*(r-1)*(p-1)*(q-1)<3*x*r*p*q)
    (sep : let R := ∏ i ∈ s, i
           let F := ∏ i ∈ s, (i-1)
           R < 1500*(R-2*F) ∧ (x=7 → R < 1152*(R-2*F))) :
    (x=7 ∧ 11 ≤ r ∧ p ≤ 47 ∧ 9216*(r-1)*(p-1)*(q-1)<8057*r*p*q ∧
    r ≤ 17 ∧ (29 ≤ p → q ≤ 250) ∧ (13 ≤ r → 19 ≤ p → q ≤ 3450) ∧
    (13 ≤ r → 23 ≤ p → q ≤ 101) ∧ (17 ≤ r → q ≤ 51)) ∨
    (x=5 ∧ r=7 ∧ 1600*(r-1)*(p-1)*(q-1)<1499*r*p*q) ∨
    (x=5 ∧ (r=11 ∨ r=13) ∧ 1600*(r-1)*(p-1)*(q-1)<1499*r*p*q) ∨
    (x=5 ∧ 17 ≤ r ∧ r≤41 ∧ (r-1)*(p-1)≤8032 ∧
    1600*(r-1)*(p-1)*(q-1)<1499*r*p*q ∧
    p≤433 ∧ (19 ≤ r → p≤179) ∧ (23 ≤ r → p≤89) ∧
    (223 ≤ p → q≤11574) ∧ (19 ≤ r → 97 ≤ p → q≤1290) ∧
    (23 ≤ r → 53 ≤ p → q≤586) ∧ (29 ≤ r → 37 ≤ p → q≤368) ∧
    (31 ≤ r → q≤199) ∧ (37 ≤ r → q≤76) ∧ (41 ≤ r → q≤59)) := by
  have aux := split_five (by omega : 5 ≤ x) xr rp pq w
  have u := limits hx xr hr rp pq r0 p0 q0 wide
  rcases hx with rfl|rfl
  · have t : 3000*(∏ i ∈ s, (i-1)) < 1499*(∏ i ∈ s, i) := by
      have := sep.1
      omega
    rw [aux,aux] at t
    norm_num only [Nat.reduceSub] at t
    have l : 1600*(r-1)*(p-1)*(q-1)<1499*r*p*q := by linarith only [t]
    right
    by_cases h : r=7
    · exact Or.inl ⟨rfl,h,l⟩
    right
    by_cases h' : r=11 ∨ r=13
    · exact Or.inl ⟨rfl,h',l⟩
    have z : 17 ≤ r := by omega
    exact Or.inr ⟨rfl,z,by omega,by omega,l,ranked_five l z rp pq p0 q0⟩
  have t : 2304*(∏ i ∈ s,(i-1)) < 1151*(∏ i ∈ s,i) := by
    have := sep.2 rfl
    omega
  rw [aux,aux] at t
  norm_num only [Nat.reduceSub] at t
  have l : 9216*(r-1)*(p-1)*(q-1)<8057*r*p*q := by linarith only [t]
  have z : 11 ≤ r := by omega
  exact Or.inl ⟨rfl,z,by omega,l,ranked_seven l z rp pq r0 p0 q0⟩

def H1 : Prop := ∀ r p a b j i f : ℕ,
  let x : ℕ := 7
  let M (z e : ℕ) := ∑ t ∈ range (e+1), z^t*(t+1)
  let G (z e : ℕ) := ∑ t ∈ range (e+1), z^t
  let S (z e : ℕ) := (e+1)*z^e
  let A := M 3 a*M x b*M r j*M p i
  let B := G 3 a*G x b*G r j*G p i
  let C := 2*(S 3 a*S x b*S r j*S p i)
  let h := (f+1)*C-((f+1)*A+B)
  let q := (f*A+B-1)/h+1
  let X := M x b*M r j*M p i*M q f
  let Y := G x b*G r j*G p i*G q f
  let Z := S x b*S r j*S p i*S q f
  let L := X-2*Y
  let D := 3*X-4*Z
  let s : Finset ℕ := {3,x,r,p,q}
  let e (z : ℕ) := if z=3 then a else if z=x then b else if z=r then j else if z=p then i else f
  let n := 3^a*x^b*r^j*p^i*q^f
  let fee (y k t : ℕ) := if t ≤ y then k+1 else if t ≤ y^k then (k+1)*(y-1)^2 else (k+1)*y^k
  (11 ≤ r ∧ p ≤ 47 ∧ 9216*(r-1)*(p-1)*(q-1)<8057*r*p*q ∧
    r ≤ 17 ∧ (29 ≤ p → q ≤ 250) ∧ (13 ≤ r → 19 ≤ p → q ≤ 3450) ∧
    (13 ≤ r → 23 ≤ p → q ≤ 101) ∧ (17 ≤ r → q ≤ 51)) →
  x < r → r < p → p < q → r.Prime → p.Prime → q.Prime →
  0 < a → 2 ≤ b → 2 ≤ j → 2 ≤ i → 2 ≤ f → 0 < h →
  (n < 2^19530 ∧ (r=7 → n < 2^18972) ∧ (17 ≤ r → n < 2^7626) ∧ (x=7 → n < 2^6975)) →
  (∀ t : ℕ, (t ≤ 3^a ∨ t ≤ x^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
    t ≤ 15*(fee 3 a t*(fee x b t*(fee r j t*(fee p i t*fee q f t))))) →
  (2*Y < X ∧ 4*Z < 3*X ∧ a+1=3*L/(2*D)) →
  (((∀ p ∈ s, p%3=2 → Even (e p)) ∧
      (∀ p ∈ s, p ≠ 3 →
        e p%3 = 0 ∨ e p%3 = 2 ∧ p%9 ≠ 7) ∧
      Odd (s.filter fun p => e p%3=2 ∧ (p%9=1 ∨ p%9=2 ∨ p%9=5 ∨ p%9=8)).card) ∧
    (∃ p ∈ s, Odd (e p)) ∧
    (∃ p ∈ s, e p%4 = 2) ∧
    (2^(s.filter fun p => Odd (e p)).card ∣
      ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1))) →
  3*L%(2*D)*3^a ≠ L

def H2 : Prop := ∀ r p a b j i f : ℕ,
  let x : ℕ := 5
  let M (z e : ℕ) := ∑ t ∈ range (e+1), z^t*(t+1)
  let G (z e : ℕ) := ∑ t ∈ range (e+1), z^t
  let S (z e : ℕ) := (e+1)*z^e
  let A := M 3 a*M x b*M r j*M p i
  let B := G 3 a*G x b*G r j*G p i
  let C := 2*(S 3 a*S x b*S r j*S p i)
  let h := (f+1)*C-((f+1)*A+B)
  let q := (f*A+B-1)/h+1
  let X := M x b*M r j*M p i*M q f
  let Y := G x b*G r j*G p i*G q f
  let Z := S x b*S r j*S p i*S q f
  let L := X-2*Y
  let D := 3*X-4*Z
  let s : Finset ℕ := {3,x,r,p,q}
  let e (z : ℕ) := if z=3 then a else if z=x then b else if z=r then j else if z=p then i else f
  let n := 3^a*x^b*r^j*p^i*q^f
  let fee (y k t : ℕ) := if t ≤ y then k+1 else if t ≤ y^k then (k+1)*(y-1)^2 else (k+1)*y^k
  (r=7 ∧ 1600*(r-1)*(p-1)*(q-1)<1499*r*p*q) →
  x < r → r < p → p < q → r.Prime → p.Prime → q.Prime →
  0 < a → 2 ≤ b → 2 ≤ j → 2 ≤ i → 2 ≤ f → 0 < h →
  (n < 2^19530 ∧ (r=7 → n < 2^18972) ∧ (17 ≤ r → n < 2^7626) ∧ (x=7 → n < 2^6975)) →
  (∀ t : ℕ, (t ≤ 3^a ∨ t ≤ x^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
    t ≤ 15*(fee 3 a t*(fee x b t*(fee r j t*(fee p i t*fee q f t))))) →
  (2*Y < X ∧ 4*Z < 3*X ∧ a+1=3*L/(2*D)) →
  (((∀ p ∈ s, p%3=2 → Even (e p)) ∧
      (∀ p ∈ s, p ≠ 3 →
        e p%3 = 0 ∨ e p%3 = 2 ∧ p%9 ≠ 7) ∧
      Odd (s.filter fun p => e p%3=2 ∧ (p%9=1 ∨ p%9=2 ∨ p%9=5 ∨ p%9=8)).card) ∧
    (∃ p ∈ s, Odd (e p)) ∧
    (∃ p ∈ s, e p%4 = 2) ∧
    (2^(s.filter fun p => Odd (e p)).card ∣
      ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1))) →
  3*L%(2*D)*3^a ≠ L

def H3 : Prop := ∀ r p a b j i f : ℕ,
  let x : ℕ := 5
  let M (z e : ℕ) := ∑ t ∈ range (e+1), z^t*(t+1)
  let G (z e : ℕ) := ∑ t ∈ range (e+1), z^t
  let S (z e : ℕ) := (e+1)*z^e
  let A := M 3 a*M x b*M r j*M p i
  let B := G 3 a*G x b*G r j*G p i
  let C := 2*(S 3 a*S x b*S r j*S p i)
  let h := (f+1)*C-((f+1)*A+B)
  let q := (f*A+B-1)/h+1
  let X := M x b*M r j*M p i*M q f
  let Y := G x b*G r j*G p i*G q f
  let Z := S x b*S r j*S p i*S q f
  let L := X-2*Y
  let D := 3*X-4*Z
  let s : Finset ℕ := {3,x,r,p,q}
  let e (z : ℕ) := if z=3 then a else if z=x then b else if z=r then j else if z=p then i else f
  let n := 3^a*x^b*r^j*p^i*q^f
  let fee (y k t : ℕ) := if t ≤ y then k+1 else if t ≤ y^k then (k+1)*(y-1)^2 else (k+1)*y^k
  ((r=11 ∨ r=13) ∧ 1600*(r-1)*(p-1)*(q-1)<1499*r*p*q) →
  x < r → r < p → p < q → r.Prime → p.Prime → q.Prime →
  0 < a → 2 ≤ b → 2 ≤ j → 2 ≤ i → 2 ≤ f → 0 < h →
  (n < 2^19530 ∧ (r=7 → n < 2^18972) ∧ (17 ≤ r → n < 2^7626) ∧ (x=7 → n < 2^6975)) →
  (∀ t : ℕ, (t ≤ 3^a ∨ t ≤ x^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
    t ≤ 15*(fee 3 a t*(fee x b t*(fee r j t*(fee p i t*fee q f t))))) →
  (2*Y < X ∧ 4*Z < 3*X ∧ a+1=3*L/(2*D)) →
  (((∀ p ∈ s, p%3=2 → Even (e p)) ∧
      (∀ p ∈ s, p ≠ 3 →
        e p%3 = 0 ∨ e p%3 = 2 ∧ p%9 ≠ 7) ∧
      Odd (s.filter fun p => e p%3=2 ∧ (p%9=1 ∨ p%9=2 ∨ p%9=5 ∨ p%9=8)).card) ∧
    (∃ p ∈ s, Odd (e p)) ∧
    (∃ p ∈ s, e p%4 = 2) ∧
    (2^(s.filter fun p => Odd (e p)).card ∣
      ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1))) →
  3*L%(2*D)*3^a ≠ L

def H4 : Prop := ∀ r p a b j i f : ℕ,
  let x : ℕ := 5
  let M (z e : ℕ) := ∑ t ∈ range (e+1), z^t*(t+1)
  let G (z e : ℕ) := ∑ t ∈ range (e+1), z^t
  let S (z e : ℕ) := (e+1)*z^e
  let A := M 3 a*M x b*M r j*M p i
  let B := G 3 a*G x b*G r j*G p i
  let C := 2*(S 3 a*S x b*S r j*S p i)
  let h := (f+1)*C-((f+1)*A+B)
  let q := (f*A+B-1)/h+1
  let X := M x b*M r j*M p i*M q f
  let Y := G x b*G r j*G p i*G q f
  let Z := S x b*S r j*S p i*S q f
  let L := X-2*Y
  let D := 3*X-4*Z
  let s : Finset ℕ := {3,x,r,p,q}
  let e (z : ℕ) := if z=3 then a else if z=x then b else if z=r then j else if z=p then i else f
  let n := 3^a*x^b*r^j*p^i*q^f
  let fee (y k t : ℕ) := if t ≤ y then k+1 else if t ≤ y^k then (k+1)*(y-1)^2 else (k+1)*y^k
  (17 ≤ r ∧ r≤41 ∧ (r-1)*(p-1)≤8032 ∧
    1600*(r-1)*(p-1)*(q-1)<1499*r*p*q ∧
    p≤433 ∧ (19 ≤ r → p≤179) ∧ (23 ≤ r → p≤89) ∧
    (223 ≤ p → q≤11574) ∧ (19 ≤ r → 97 ≤ p → q≤1290) ∧
    (23 ≤ r → 53 ≤ p → q≤586) ∧ (29 ≤ r → 37 ≤ p → q≤368) ∧
    (31 ≤ r → q≤199) ∧ (37 ≤ r → q≤76) ∧ (41 ≤ r → q≤59)) →
  x < r → r < p → p < q → r.Prime → p.Prime → q.Prime →
  0 < a → 2 ≤ b → 2 ≤ j → 2 ≤ i → 2 ≤ f → 0 < h →
  (n < 2^19530 ∧ (r=7 → n < 2^18972) ∧ (17 ≤ r → n < 2^7626) ∧ (x=7 → n < 2^6975)) →
  (∀ t : ℕ, (t ≤ 3^a ∨ t ≤ x^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
    t ≤ 15*(fee 3 a t*(fee x b t*(fee r j t*(fee p i t*fee q f t))))) →
  (2*Y < X ∧ 4*Z < 3*X ∧ a+1=3*L/(2*D)) →
  (((∀ p ∈ s, p%3=2 → Even (e p)) ∧
      (∀ p ∈ s, p ≠ 3 →
        e p%3 = 0 ∨ e p%3 = 2 ∧ p%9 ≠ 7) ∧
      Odd (s.filter fun p => e p%3=2 ∧ (p%9=1 ∨ p%9=2 ∨ p%9=5 ∨ p%9=8)).card) ∧
    (∃ p ∈ s, Odd (e p)) ∧
    (∃ p ∈ s, e p%4 = 2) ∧
    (2^(s.filter fun p => Odd (e p)).card ∣
      ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1))) →
  3*L%(2*D)*3^a ≠ L

set_option maxHeartbeats 1300000 in
lemma apply_cases (c1 : H1) (c2 : H2) (c3 : H3) (c4 : H4) :
  ∀ x r p a b j i f : ℕ,
  let M (z e : ℕ) := ∑ t ∈ range (e+1), z^t*(t+1)
  let G (z e : ℕ) := ∑ t ∈ range (e+1), z^t
  let S (z e : ℕ) := (e+1)*z^e
  let A := M 3 a*M x b*M r j*M p i
  let B := G 3 a*G x b*G r j*G p i
  let C := 2*(S 3 a*S x b*S r j*S p i)
  let h := (f+1)*C-((f+1)*A+B)
  let q := (f*A+B-1)/h+1
  let X := M x b*M r j*M p i*M q f
  let Y := G x b*G r j*G p i*G q f
  let Z := S x b*S r j*S p i*S q f
  let L := X-2*Y
  let D := 3*X-4*Z
  let s : Finset ℕ := {3,x,r,p,q}
  let e (z : ℕ) := if z=3 then a else if z=x then b else if z=r then j else if z=p then i else f
  let n := 3^a*x^b*r^j*p^i*q^f
  let fee (y k t : ℕ) := if t ≤ y then k+1 else if t ≤ y^k then (k+1)*(y-1)^2 else (k+1)*y^k
  ((x=7 ∧ 11 ≤ r ∧ p ≤ 47 ∧ 9216*(r-1)*(p-1)*(q-1)<8057*r*p*q ∧
    r ≤ 17 ∧ (29 ≤ p → q ≤ 250) ∧ (13 ≤ r → 19 ≤ p → q ≤ 3450) ∧
    (13 ≤ r → 23 ≤ p → q ≤ 101) ∧ (17 ≤ r → q ≤ 51)) ∨
    (x=5 ∧ r=7 ∧ 1600*(r-1)*(p-1)*(q-1)<1499*r*p*q) ∨
    (x=5 ∧ (r=11 ∨ r=13) ∧ 1600*(r-1)*(p-1)*(q-1)<1499*r*p*q) ∨
    (x=5 ∧ 17 ≤ r ∧ r≤41 ∧ (r-1)*(p-1)≤8032 ∧
    1600*(r-1)*(p-1)*(q-1)<1499*r*p*q ∧
    p≤433 ∧ (19 ≤ r → p≤179) ∧ (23 ≤ r → p≤89) ∧
    (223 ≤ p → q≤11574) ∧ (19 ≤ r → 97 ≤ p → q≤1290) ∧
    (23 ≤ r → 53 ≤ p → q≤586) ∧ (29 ≤ r → 37 ≤ p → q≤368) ∧
    (31 ≤ r → q≤199) ∧ (37 ≤ r → q≤76) ∧ (41 ≤ r → q≤59))) →
  x < r → r < p → p < q → r.Prime → p.Prime → q.Prime →
  0 < a → 2 ≤ b → 2 ≤ j → 2 ≤ i → 2 ≤ f → 0 < h →
  (n < 2^19530 ∧ (r=7 → n < 2^18972) ∧ (17 ≤ r → n < 2^7626) ∧ (x=7 → n < 2^6975)) →
  (∀ t : ℕ, (t ≤ 3^a ∨ t ≤ x^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
    t ≤ 15*(fee 3 a t*(fee x b t*(fee r j t*(fee p i t*fee q f t))))) →
  (2*Y < X ∧ 4*Z < 3*X ∧ a+1=3*L/(2*D)) →
  (((∀ p ∈ s, p%3=2 → Even (e p)) ∧
      (∀ p ∈ s, p ≠ 3 →
        e p%3 = 0 ∨ e p%3 = 2 ∧ p%9 ≠ 7) ∧
      Odd (s.filter fun p => e p%3=2 ∧ (p%9=1 ∨ p%9=2 ∨ p%9=5 ∨ p%9=8)).card) ∧
    (∃ p ∈ s, Odd (e p)) ∧
    (∃ p ∈ s, e p%4 = 2) ∧
    (2^(s.filter fun p => Odd (e p)).card ∣
      ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1))) →
  3*L%(2*D)*3^a ≠ L := by
  intro x r p a b j i f M G S A B C h q X Y Z L D s e n fee split
  rcases split with ⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩
  · exact c1 r p a b j i f z
  · exact c2 r p a b j i f z
  · exact c3 r p a b j i f z
  exact c4 r p a b j i f z

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro c1 c2 c3 c4 s e hc h3 h57 md hv od ex mass n t N E D L T _ R F k hf bd small off rem
    unitCoeff digit last eq
  have g : ∀ y ∈ s, Nat.Prime y ∧ Odd y ∧ 0 < e y ∧ (y≠3 → 2 ≤ e y) := by
    intro y hy
    obtain ⟨pr,o,ep⟩ := hv y hy
    refine ⟨pr,o,ep,fun ne => ?_⟩
    have := md.2.1 y hy ne
    omega
  have away := fun z hz => (rem z hz).1
  obtain ⟨x,r,p,q,hx,xr,hr,rp,hp,pq,hq,w,wide⟩ :=
    ordered_support hc (fun z hz => ⟨(g z hz).1,(g z hz).2.1⟩) h3 h57 hf
  have x5 : 5 ≤ x := by omega
  have xm : x ∈ s := by rw [w]; simp
  have rm : r ∈ s := by rw [w]; simp
  have pm : p ∈ s := by rw [w]; simp
  have qm : q ∈ s := by rw [w]; simp
  have r0 := (g r rm).1
  have p0 := (g p pm).1
  have q0 := (g q qm).1
  have bx := (g x xm).2.2.2 (by omega)
  have jr := (g r rm).2.2.2 (by omega)
  have ip := (g p pm).2.2.2 (by omega)
  have fq := (g q qm).2.2.2 (by omega)
  have ap := (g 3 h3).2.2.1
  have aux := split_five x5 xr rp pq w
  have he := estimates hc g away eq hx xr hr rp hp pq hq w wide bd
  have sep := separated hc g eq hx xr hr rp pq w wide he.2.2.1 he.2.2.2
  have box := shape hx xr hr rp pq w r0 p0 q0 wide sep
  have th := cutoff hc g away eq
  let z (y : ℕ) := if y=3 then e 3 else if y=x then e x else if y=r then e r else if y=p then e p else e q
  have agr (y : ℕ) (hy : y ∈ s) : z y=e y := by
    rw [w] at hy
    simp only [mem_insert,mem_singleton] at hy
    unfold z
    split_ifs with h1 h2 h3 h4
    · rw [h1]
    · rw [h2]
    · rw [h3]
    · rw [h4]
    rw [show y=q by omega]
  have ok := same_values agr ⟨md,od,ex,mass,bd,small,off,rem,last⟩
  let M (z e : ℕ) := ∑ t ∈ range (e+1), z^t*(t+1)
  let G (z e : ℕ) := ∑ t ∈ range (e+1), z^t
  let S (z e : ℕ) := (e+1)*z^e
  let A := M 3 (e 3)*M x (e x)*M r (e r)*M p (e p)
  let B := G 3 (e 3)*G x (e x)*G r (e r)*G p (e p)
  let C := 2*(S 3 (e 3)*S x (e x)*S r (e r)*S p (e p))
  rw [aux,aux,aux] at eq
  have pos (v : ℕ) : 0 < M v (e v) := by
    have z := single_le_sum (f:=fun i => v^i*(i+1)) (s:=range (e v+1))
      (fun i _ => Nat.zero_le _) (show 0 ∈ range (e v+1) from mem_range.mpr (by omega))
    exact lt_of_lt_of_le (by simp) z
  have aa : 0 < A := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pos _) (pos _)) (pos _)) (pos _)
  have endq := force_last (a:=C) (b:=A) (c:=B) (q:=q) (f:=e q) (by omega) aa (by omega) (by
    unfold A B C S M G
    simpa only [mul_assoc,mul_comm,mul_left_comm] using eq.symm)
  obtain ⟨hs,qq⟩ := endq
  have first := (recover_three (a:=e 3) x5 xr rp pq bx jr ip fq).mp (by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using eq)
  have work := apply_cases c1 c2 c3 c4 x r p (e 3) (e x) (e r) (e p) (e q)
  unfold C A B M G S at qq
  dsimp only at work
  rw [← qq] at work
  refine work box xr rp pq r0 p0 q0 ap bx jr ip fq hs ?_ ?_ ⟨first.1,first.2.1,first.2.2.1⟩ ?_ first.2.2.2
  · dsimp only at he
    rw [aux] at he
    simpa only [mul_assoc] using he
  · intro l h
    have v : ∃ y ∈ s, l ≤ y^e y := by
      rcases h with z|z|z|z|z
      · exact ⟨3,h3,z⟩
      · exact ⟨x,xm,z⟩
      · exact ⟨r,rm,z⟩
      · exact ⟨p,pm,z⟩
      exact ⟨q,qm,z⟩
    have val := th l v
    rw [aux] at val
    exact val
  rw [w] at ok
  exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1⟩

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1
