import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- Reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H4.R1 of step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H4
-- Credit: @a458312

/-!
Odd numbers with at least six prime divisors, including exponents one.

H1 asks for a height bound and a structural alternative, using a block
of completed powers at the first exceptional cutoff. H2 treats ordinary
cutoffs by reconstructing the exponent of three from a remainder.
For exceptional cutoffs the completed block and D determine two integers
whose divisors must add to D times the moment deficit. A single divisor
then recovers the exceptional prime and exponent. With just one later
prime, H3 tests the primality of a computed quotient. There is no search
over either missing prime. In particular at rank six this leaves only
four bounded powers, one divisor and nine leading triples. H4 treats
two or more later primes, where the geometric sum is small in comparison
with the exceptional prime power.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H4_R1
open Finset

-- The ordinary reconstruction is adapted from my regular-branch reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406545
-- Credit: @a458312
-- The two division formulas adapt my proofs for five prime factors.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406057
-- Credit: @a458312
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

lemma three_halves {x e : ℕ} (hx : 3 ≤ x) (he : 0 < e) :
    0 < (∑ y ∈ range (e+1), x^y) ∧ (∑ y ∈ range (e+1), x^y) ≤ (∑ y ∈ range (e+1), x^y*(y+1)) ∧
    3*(∑ y ∈ range (e+1), x^y) ≤ 2*(∑ y ∈ range (e+1), x^y*(y+1)) := by
  obtain ⟨g,m⟩ := telescoping hx e
  have v := Nat.mul_le_mul_right ((x-1)*(∑ y ∈ range (e+1), x^y)+1) (show 2 ≤ e+1 by omega)
  have w := Nat.mul_le_mul_right (∑ y ∈ range (e+1), x^y) (show 2 ≤ x-1 by omega)
  have z : 3*(∑ y ∈ range (e+1), x^y) ≤ 2*(∑ y ∈ range (e+1), x^y*(y+1)) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<x-1 by omega)
    rw [g] at v
    linarith only [v,w,m,g]
  exact ⟨(Nat.succ_pos e).trans_le (geom_count (by omega) e),by omega,z⟩

lemma reconstruct {s : Finset ℕ} {e : ℕ → ℕ} (h : 6 ≤ s.card) (h3 : 3 ∈ s)
    (g : ∀ i ∈ s,Nat.Prime i ∧ Odd i ∧ 0 < e i) :
  let M (i : ℕ) := ∑ j ∈ range (e i+1), i^j*(j+1)
  let G (i : ℕ) := ∑ j ∈ range (e i+1), i^j
  let Z (i : ℕ) := (e i+1)*i^(e i)
  (∏ i ∈ s,M i)+(∏ i ∈ s,G i)=2*(∏ i ∈ s,Z i) →
  (∀ q ∈ s,
    let A := ∏ i ∈ s.erase q,M i
    let B := ∏ i ∈ s.erase q,G i
    let C := 2*(∏ i ∈ s.erase q,Z i)
    let h := (e q+1)*C-((e q+1)*A+B)
    0 < h ∧ q=(e q*A+B-1)/h+1) ∧
  let X := ∏ i ∈ s.erase 3,M i
  let Y := ∏ i ∈ s.erase 3,G i
  let V := ∏ i ∈ s.erase 3,Z i
  let a := X-2*Y
  let b := 2*(3*X-4*V)
  (2*Y < X ∧ 4*V < 3*X ∧ e 3+1=3*a/b) ∧
  3*a%b*3^e 3 = a := by
  intro M G Z eq
  have pm (i : ℕ) (hi : i ∈ s) : 0 < M i := by
    have u := single_le_sum (f:=fun j => i^j*(j+1)) (s:=range (e i+1))
      (fun _ _ => Nat.zero_le _) (show 0 ∈ range (e i+1) from mem_range.mpr (by omega))
    exact lt_of_lt_of_le (by simp) u
  have parts (p : ℕ) (hp : p ∈ s) (F : ℕ → ℕ) :
      (∏ i ∈ s,F i) = (∏ i ∈ s.erase p,F i)*F p :=
    (prod_erase_mul _ _ hp).symm
  constructor
  · intro q hq A B C hq'
    rw [parts q hq,parts q hq,parts q hq] at eq
    have pos : 0 < A := prod_pos fun i hi => pm i (mem_of_mem_erase hi)
    exact force_last (a:=C) (b:=A) (c:=B) (q:=q) (f:=e q) (g q hq).1.one_lt pos
      (g q hq).2.2 (by
        unfold A B C
        simpa only [M,G,Z,mul_assoc,mul_comm,mul_left_comm] using eq.symm)
  intro X Y V a b
  have loc (i : ℕ) (hi : i ∈ s.erase 3) : 0 < G i ∧ 3*G i ≤ 2*M i := by
    obtain ⟨p,⟨j,hj⟩,v⟩ := g i (mem_of_mem_erase hi)
    have := p.two_le
    obtain ⟨g,_,z⟩ := three_halves (x:=i) (by omega) v
    exact ⟨g,z⟩
  have xy : 2*Y < X := by
    have u := prod_le_prod (s:=s.erase 3) (fun _ _ => Nat.zero_le _)
      (fun i hi => (loc i hi).2)
    simp only [prod_mul_distrib,prod_const] at u
    have pos : 0 < Y := prod_pos fun i hi => (loc i hi).1
    have bound (m : ℕ) (l : 2 ≤ m) : 2*2^m < 3^m := by
      induction m,l using Nat.le_induction with
      | base => decide
      | succ m lo ih => rw [pow_succ,pow_succ];omega
    have v := bound (s.erase 3).card (by rw [card_erase_of_mem h3];omega)
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(s.erase 3).card)
    rw [← mul_assoc,mul_comm _ 2]
    exact (Nat.mul_lt_mul_of_pos_right v pos).trans_le u
  rw [parts 3 h3,parts 3 h3,parts 3 h3] at eq
  have x := (isolate (X:=X) (Y:=Y) (Z:=V) (e:=e 3) (by decide : 3 ≤ 3)).mp eq
  obtain ⟨c,d,t⟩ := (directed (c:=3*X) (d:=4*V) (e:=e 3) (by decide : 3 ≤ 3) xy).mp x
  exact ⟨⟨xy,c,d⟩,t⟩

-- Two complementary divisors and the corresponding quotients.

lemma indices {A B C D p k R J : ℕ} (hp : 3 ≤ p) (hk : 0 < k)
    (hr : 0 < R) (hj : 0 < J)
    (ha : A*D = (p-1)*R) (hc : 2*C*D = p*R+J) (hb : B=R+(p-1)*k*J) :
    let v := D*(2*C-A)
    v=R+J ∧ v<B ∧ J ∣ B-v ∧ R ∣ A*D ∧ p=A*D/R+1 ∧ k=(B-R)/((p-1)*J) := by
  intro v
  have high : v=R+J := by
    unfold v
    rw [Nat.mul_sub, mul_comm D (2*C),mul_comm D A,hc,ha]
    have y : p*R=(p-1)*R+R := by rw [← Nat.succ_mul, show (p-1).succ=p by omega]
    rw [y]
    omega
  have l : 1 < (p-1)*k := (show 1 < p-1 by omega).trans_le (Nat.le_mul_of_pos_right _ hk)
  have w : v < B := by
    have := Nat.mul_lt_mul_of_pos_right l hj
    rw [one_mul] at this
    omega
  refine ⟨high,w,?_,?_,?_,?_⟩
  · rw [high,hb,Nat.add_sub_add_left]
    exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_refl _)
  · rw [ha]
    exact dvd_mul_left _ _
  · rw [ha,Nat.mul_div_cancel _ hr,Nat.sub_add_cancel (by omega)]
  · rw [hb,Nat.add_sub_cancel_left,mul_right_comm,Nat.mul_div_cancel_left _ (Nat.mul_pos (by omega) hj)]

-- The linear final factor has an explicit leading coefficient.

set_option maxHeartbeats 650000 in
lemma price_identity {A B C p q k R J r : ℕ} (hp : 3 ≤ p) (he : r+1=p*k)
    (ha : A*2=(p-1)*R) (hc : 2*C*2=p*R+J) (hb : B=R+(p-1)*k*J) :
    (A*(∑ y ∈ range (r+1), p^y*(y+1)))*(1+2*q)+(B*(∑ y ∈ range (r+1), p^y))*(1+q) = 2*(C*((r+1)*p^r))*(2*q) →
      q*(k*J)=A*(∑ y ∈ range (r+1), p^y*(y+1))+B*(∑ y ∈ range (r+1), p^y) := by
  obtain ⟨g,m⟩ := telescoping hp r
  have sc : ((r+1)*p^r) = k*(p*p^r) := by rw [he];ring
  have linear : 2*(A*(∑ y ∈ range (r+1), p^y*(y+1)))+B*(∑ y ∈ range (r+1), p^y)+k*J=4*(C*((r+1)*p^r)) := by
    linarith only [congrArg (fun y => y*(∑ y ∈ range (r+1), p^y*(y+1))) ha,
      congrArg (fun y => y*(∑ y ∈ range (r+1), p^y)) hb,congrArg (fun y => y*((r+1)*p^r)) hc,
      congrArg (fun y => R*y) m,congrArg (fun y => k*J*y) g,congrArg (fun y => J*y) sc]
  intro eq
  linarith only [eq,congrArg (fun y => q*y) linear]

set_option maxHeartbeats 690000 in
lemma final_prime {A B p q k R J r : ℕ} (hp : 3 ≤ p) (hk : 0 < k) (hj : 0 < J)
    (ha : A*2=(p-1)*R) (hb : B=R+(p-1)*k*J)
    (hq : q*(k*J)=A*(∑ y ∈ range (r+1), p^y*(y+1))+B*(∑ y ∈ range (r+1), p^y)) :
    let P := p^(r+1)
    let L := R*(((p-1)*(r+1)+1)*P-1)
    let T := 2*(p-1)*k*J
    T ∣ L ∧ q=P-1+L/T := by
  intro P L T
  have t0 : 0 < T := by
    unfold T
    have : 0 < p-1 := by omega
    positivity
  have p0 : 0 < P := Nat.pow_pos (by omega)
  obtain ⟨g,m⟩ := telescoping hp r
  have a : (p-1)*(∑ y ∈ range (r+1), p^y)+1=P := by simpa only [P,pow_succ',mul_comm] using g
  have b : (p-1)*(∑ y ∈ range (r+1), p^y*(y+1))+(∑ y ∈ range (r+1), p^y)=(r+1)*P := by
    rw [m];unfold P;rw [pow_succ];ring
  have u : 2*q*(k*J)=R*((r+1)*P+(∑ y ∈ range (r+1), p^y))+2*k*J*(P-1) := by
    linarith only [hq,congrArg (fun y => y*(∑ y ∈ range (r+1), p^y*(y+1))) ha,
      congrArg (fun y => y*(∑ y ∈ range (r+1), p^y)) hb,congrArg (fun y => R*y) b,
      congrArg (fun y => k*J*y) (show (p-1)*(∑ y ∈ range (r+1), p^y)=P-1 by omega)]
  have l : L=R*((p-1)*((r+1)*P+(∑ y ∈ range (r+1), p^y))) := by
    unfold L
    rw [show ((p-1)*(r+1)+1)*P=(p-1)*((r+1)*P+(∑ y ∈ range (r+1), p^y))+1 by linarith only [a]]
    simp
  have y : T*q=T*(P-1)+L := by
    rw [l]
    unfold T
    linarith only [congrArg (fun y => (p-1)*y) u]
  have z : L=T*(q-(P-1)) := by rw [Nat.mul_sub];omega
  rw [z,Nat.mul_div_cancel_left _ t0]
  exact ⟨dvd_mul_right _ _,(Nat.add_sub_of_le (by
    apply Nat.le_of_mul_le_mul_left _ t0
    omega)).symm⟩

lemma divide_support {s : Finset ℕ} {p t : ℕ} (h : p ∈ s) (F : ℕ → ℕ) :
    (∏ i ∈ s,F i) = F p*((∏ i ∈ (s.erase p).filter (fun i => i<t),F i)*
      (∏ i ∈ (s.erase p).filter (fun i => ¬i<t),F i)) := by
  rw [← mul_prod_erase s F h,← prod_filter_mul_prod_filter_not (s.erase p) (fun i => i<t) F]

def H1 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  6 ≤ s.card → 3 ∈ s → (∀ p ∈ s,p.Prime ∧ Odd p ∧ 0 < e p) →
  let M (i : ℕ) := ∑ j ∈ range (e i+1), i^j*(j+1)
  let G (i : ℕ) := ∑ j ∈ range (e i+1), i^j
  let Z (i : ℕ) := (e i+1)*i^(e i)
  (∏ i ∈ s,M i)+(∏ i ∈ s,G i)=2*(∏ i ∈ s,Z i) →
  let r := s.card
  let n := ∏ i ∈ s,i^e i
  (((r=6 → ∃ b c d x y : ℕ, 3 < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧ s={3,b,c,d,x,y} ∧
    b ≤ 20 ∧ c ≤ 64 ∧
    let U := if b=5 then (if c=7 then 187 else if c=11 then 203 else if c=13 then 211 else 118) else 118
    d ≤ 3*2^63 ∧ x < 2^(U*16) ∧ y < 2^(U*96) ∧ n < 2^(U*567)) ∧
  (let W := 4*r^2+5*r+142
   n < 2^(W*((2^r-1)*3^(r-4))) ∧ ∀ p ∈ s,
    let j := (s.filter fun x => x < p).card
    p < 2^(W*(2^j*3^(j-4))))) ∨
  (∃ p ∈ s, ∃ t,
    let l := (s.erase p).filter fun i => i < t
    let u := (s.erase p).filter fun i => ¬i < t
    let m := l.card
    let f := u.card
    let D := ∏ i ∈ u,(e i+1)
    let A := ∏ i ∈ l,M i
    let B := ∏ i ∈ l,G i
    let C := ∏ i ∈ l,Z i
    let h := e p+1
    let N := ∏ i ∈ l,i^e i
    let W := 4*r^2+5*r+142
    let L := 2^(W*((3*2^m-1)*3^(m-3)))
    let T := 2^(W*(2^m*3^(m-3)))
    37 ≤ p ∧ p < t ∧ t ≤ p^(e p) ∧ 4 ≤ m ∧ 1 ≤ f ∧ m+f+1=r ∧ 3 ∈ l ∧
    2^f ≤ D ∧ 15*D < p-1 ∧ (∀ i ∈ l,i^e i < t) ∧ (∀ i ∈ s.erase p,e i+1 < p) ∧
    (∀ q ∈ u,2*D*h*p^h < q) ∧ h^2*N < L ∧ h < T ∧ n ≤ (3*r*T^T*L^2)^(6^f) ∧
    27*(e 3+1)*(2*(∏ i ∈ l,(i-1)))+10*(∏ i ∈ l,i) < 27*(e 3+1)*(∏ i ∈ l,i) ∧
    (m=4 → 2 ≤ e 3 ∧ ∃ x y z : ℕ, l={3,x,y,z} ∧ 3 < x ∧ x < y ∧ y < z ∧
      (x=5 ∧ (y=7 ∨ y=11 ∨ y=13 ∨ (y=17 ∧ z≤251) ∨ (y=19 ∧ z≤89) ∨
        (y=23 ∧ z≤47) ∨ (y=29 ∧ z=31)) ∨
        x=7 ∧ ((y=11 ∧ z≤23) ∨ (y=13 ∧ z≤19))) ∧
      (f=1 →
        let b := if x=5 then (if y=7 then 150 else if y=11 then 166 else if y=13 then 187 else 86) else 86
        h*N < 2^(b*93) ∧ h < 2^(b*48))) ∧
    (f=1 → ∃ q, u={q} ∧ e q=1) ∧ (2 ≤ f → 3*B^2 < p^(e p)) ∧
    ∃ k R J : ℕ, 0 < k ∧ 0 < R ∧ 0 < J ∧ h=p*k ∧ A*D=(p-1)*R ∧
      2*C*D=p*R+J ∧ B=R+(p-1)*k*J))

def H2 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  (∀ p ∈ s,p.Prime ∧ Odd p ∧ 0 < e p) → 3 ∈ s →
  ((∃ p ∈ s, p%3=2 ∧ Odd (e p)) ∧
   ∃ p ∈ s, (p%3=1 ∧ e p%3=1) ∨ (p%9=7 ∧ e p%3=2) ∨ (p%3=2 ∧ e p%6=4)) →
  (∃ p ∈ s,Odd (e p)) → (∃ p ∈ s,e p%4=2) →
  (2^(s.filter fun p => Odd (e p)).card ∣
    ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1)) →
  let M (i : ℕ) := ∑ j ∈ range (e i+1), i^j*(j+1)
  let G (i : ℕ) := ∑ j ∈ range (e i+1), i^j
  let Z (i : ℕ) := (e i+1)*i^(e i)
  let r := s.card
  let n := ∏ i ∈ s,i^e i
  6 ≤ r →
  (r=6 → ∃ b c d x y : ℕ, 3 < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧ s={3,b,c,d,x,y} ∧
    b ≤ 20 ∧ c ≤ 64 ∧
    let U := if b=5 then (if c=7 then 187 else if c=11 then 203 else if c=13 then 211 else 118) else 118
    d ≤ 3*2^63 ∧ x < 2^(U*16) ∧ y < 2^(U*96) ∧ n < 2^(U*567)) →
  (let W := 4*r^2+5*r+142
   n < 2^(W*((2^r-1)*3^(r-4))) ∧ ∀ p ∈ s,
    let j := (s.filter fun x => x < p).card
    p < 2^(W*(2^j*3^(j-4)))) →
  (let R := ∏ p ∈ s,p
   let F := ∏ p ∈ s,(p-1)
   2*F < R ∧ ∀ p ∈ s, ∀ c ≤ (∏ i ∈ s.erase p,(e i+1)),
     R*(c-(p-1)) ≤ c*(R-2*F)*p*(e p+1)) →
  (∀ q ∈ s,
    let A := ∏ i ∈ s.erase q,M i
    let B := ∏ i ∈ s.erase q,G i
    let C := 2*(∏ i ∈ s.erase q,Z i)
    let h := (e q+1)*C-((e q+1)*A+B)
    0 < h ∧ q=(e q*A+B-1)/h+1) →
  let X := ∏ i ∈ s.erase 3,M i
  let Y := ∏ i ∈ s.erase 3,G i
  let V := ∏ i ∈ s.erase 3,Z i
  let a := X-2*Y
  let b := 2*(3*X-4*V)
  (2*Y < X ∧ 4*V < 3*X ∧ e 3+1=3*a/b) →
  3*a%b*3^e 3 ≠ a

def H3 : Prop := ∀ (l : Finset ℕ) (e : ℕ → ℕ),
  (∀ i ∈ l,i.Prime ∧ Odd i ∧ 0 < e i) → 3 ∈ l →
  let m := l.card
  let r := m+2
  let A := ∏ i ∈ l, ∑ j ∈ range (e i+1), i^j*(j+1)
  let B := ∏ i ∈ l, ∑ j ∈ range (e i+1), i^j
  let C := ∏ i ∈ l, (e i+1)*i^(e i)
  let N := ∏ i ∈ l,i^e i
  let W := 4*r^2+5*r+142
  let v := 2*(2*C-A)
  4 ≤ m → 27*(e 3+1)*(2*(∏ i ∈ l,(i-1)))+10*(∏ i ∈ l,i) < 27*(e 3+1)*(∏ i ∈ l,i) →
  v < B → ∀ J : ℕ, 0 < J → J < v → J ∣ B-v →
  let R := v-J
  R ∣ A*2 →
  let p := A*2/R+1
  let k := (B-R)/((p-1)*J)
  let h := p*k
  p.Prime → 37 ≤ p → p ∉ l → 0 < k →
  A*2=(p-1)*R → 2*C*2=p*R+J → B=R+(p-1)*k*J →
  (∀ i ∈ l,e i+1 < p ∧ i^e i < p^(h-1)) →
  h^2*N < 2^(W*((3*2^m-1)*3^(m-3))) → h < 2^(W*(2^m*3^(m-3))) →
  (m=4 → 2 ≤ e 3 ∧ ∃ x y z : ℕ, l={3,x,y,z} ∧ 3 < x ∧ x < y ∧ y < z ∧
      (x=5 ∧ (y=7 ∨ y=11 ∨ y=13 ∨ (y=17 ∧ z≤251) ∨ (y=19 ∧ z≤89) ∨
        (y=23 ∧ z≤47) ∨ (y=29 ∧ z=31)) ∨
        x=7 ∧ ((y=11 ∧ z≤23) ∨ (y=13 ∧ z≤19))) ∧
      (let b := if x=5 then (if y=7 then 150 else if y=11 then 166 else if y=13 then 187 else 86) else 86
       h*N < 2^(b*93) ∧ h < 2^(b*48))) →
  let P := p^h
  let U := R*(((p-1)*h+1)*P-1)
  let q := P-1+U/(2*(B-R))
  2*(B-R) ∣ U → 4*h*P < q → ¬q.Prime

def H4 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  (∀ p ∈ s,p.Prime ∧ Odd p ∧ 0 < e p) → 3 ∈ s →
  ((∃ p ∈ s, p%3=2 ∧ Odd (e p)) ∧
   ∃ p ∈ s, (p%3=1 ∧ e p%3=1) ∨ (p%9=7 ∧ e p%3=2) ∨ (p%3=2 ∧ e p%6=4)) →
  (2^(s.filter fun p => Odd (e p)).card ∣
    ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1)) →
  let M (i : ℕ) := ∑ j ∈ range (e i+1), i^j*(j+1)
  let G (i : ℕ) := ∑ j ∈ range (e i+1), i^j
  let Z (i : ℕ) := (e i+1)*i^(e i)
  let r := s.card
  let n := ∏ i ∈ s,i^e i
  (∃ p ∈ s, ∃ t,
    let l := (s.erase p).filter fun i => i < t
    let u := (s.erase p).filter fun i => ¬i < t
    let m := l.card
    let f := u.card
    let D := ∏ i ∈ u,(e i+1)
    let A := ∏ i ∈ l,M i
    let B := ∏ i ∈ l,G i
    let C := ∏ i ∈ l,Z i
    let h := e p+1
    let N := ∏ i ∈ l,i^e i
    let W := 4*r^2+5*r+142
    let L := 2^(W*((3*2^m-1)*3^(m-3)))
    let T := 2^(W*(2^m*3^(m-3)))
    37 ≤ p ∧ p < t ∧ t ≤ p^(e p) ∧ 4 ≤ m ∧ 2 ≤ f ∧ m+f+1=r ∧ 3 ∈ l ∧
    15*D < p-1 ∧ (∀ i ∈ l,i^e i < t) ∧ (∀ i ∈ s.erase p,e i+1 < p) ∧
    (∀ q ∈ u,2*D*h*p^h < q) ∧ h^2*N < L ∧ h < T ∧ n ≤ (3*r*T^T*L^2)^(6^f) ∧
    27*(e 3+1)*(2*(∏ i ∈ l,(i-1)))+10*(∏ i ∈ l,i) < 27*(e 3+1)*(∏ i ∈ l,i) ∧
    (m=4 → 2 ≤ e 3 ∧ ∃ x y z : ℕ, l={3,x,y,z} ∧ 3 < x ∧ x < y ∧ y < z ∧
      (x=5 ∧ (y=7 ∨ y=11 ∨ y=13 ∨ (y=17 ∧ z≤251) ∨ (y=19 ∧ z≤89) ∨
        (y=23 ∧ z≤47) ∨ (y=29 ∧ z=31)) ∨
        x=7 ∧ ((y=11 ∧ z≤23) ∨ (y=13 ∧ z≤19)))) ∧ 3*B^2 < p^(e p) ∧
    let v := D*(2*C-A)
    v < B ∧ ∃ J : ℕ, 0 < J ∧ J < v ∧ J ∣ B-v ∧
      let R := v-J
      R ∣ A*D ∧ p=A*D/R+1 ∧
      let k := (B-R)/((p-1)*J)
      0 < k ∧ h=p*k ∧ A*D=(p-1)*R ∧ 2*C*D=p*R+J ∧ B=R+(p-1)*k*J) →
  (∀ q ∈ s,
    let A := ∏ i ∈ s.erase q,M i
    let B := ∏ i ∈ s.erase q,G i
    let C := 2*(∏ i ∈ s.erase q,Z i)
    let h := (e q+1)*C-((e q+1)*A+B)
    0 < h ∧ q=(e q*A+B-1)/h+1) →
  let X := ∏ i ∈ s.erase 3,M i
  let Y := ∏ i ∈ s.erase 3,G i
  let V := ∏ i ∈ s.erase 3,Z i
  let a := X-2*Y
  let b := 2*(3*X-4*V)
  (2*Y < X ∧ 4*V < 3*X ∧ e 3+1=3*a/b) →
  3*a%b*3^e 3 ≠ a

lemma eliminate_one (test : H3) {l : Finset ℕ} {e : ℕ → ℕ} {p q k R J : ℕ}
    (good : ∀ i ∈ l,i.Prime ∧ Odd i ∧ 0 < e i) (three : 3 ∈ l)
    (pr : p.Prime) (qp : q.Prime) (lo : 37 ≤ p) (out : p ∉ l)
    (hk : 0 < k) (hr : 0 < R) (hj : 0 < J) (he : e p+1=p*k) :
  let m := l.card
  let r := m+2
  let A := ∏ i ∈ l, ∑ j ∈ range (e i+1), i^j*(j+1)
  let B := ∏ i ∈ l, ∑ j ∈ range (e i+1), i^j
  let C := ∏ i ∈ l, (e i+1)*i^(e i)
  let N := ∏ i ∈ l,i^e i
  let W := 4*r^2+5*r+142
  let h := e p+1
  4 ≤ m → 27*(e 3+1)*(2*(∏ i ∈ l,(i-1)))+10*(∏ i ∈ l,i) < 27*(e 3+1)*(∏ i ∈ l,i) →
  A*2=(p-1)*R → 2*C*2=p*R+J → B=R+(p-1)*k*J →
  (∀ i ∈ l,e i+1 < p ∧ i^e i < p^e p) →
  h^2*N < 2^(W*((3*2^m-1)*3^(m-3))) → h < 2^(W*(2^m*3^(m-3))) →
  (m=4 → 2 ≤ e 3 ∧ ∃ x y z : ℕ, l={3,x,y,z} ∧ 3 < x ∧ x < y ∧ y < z ∧
      (x=5 ∧ (y=7 ∨ y=11 ∨ y=13 ∨ (y=17 ∧ z≤251) ∨ (y=19 ∧ z≤89) ∨
        (y=23 ∧ z≤47) ∨ (y=29 ∧ z=31)) ∨
        x=7 ∧ ((y=11 ∧ z≤23) ∨ (y=13 ∧ z≤19))) ∧
      (let b := if x=5 then (if y=7 then 150 else if y=11 then 166 else if y=13 then 187 else 86) else 86
       h*N < 2^(b*93) ∧ h < 2^(b*48))) →
  4*h*p^h < q →
  (A*(∑ y ∈ range h,p^y*(y+1)))*(1+2*q)+(B*(∑ y ∈ range h,p^y))*(1+q) =
    2*(C*(h*p^e p))*(2*q) → False := by
  intro m r A B C N W h four mar ha hc hb short size height shape far eq
  have hp : 3 ≤ p := by omega
  obtain ⟨v0,vb,jd,rd,p0,k0⟩ := indices hp hk hr hj ha hc hb
  have js : J < 2*(2*C-A) := by omega
  have u := test l e good three four mar vb J hj js jd
  have rv : 2*(2*C-A)-J=R := by omega
  dsimp only at u
  rw [rv,← p0,← k0,← he,Nat.add_sub_cancel] at u
  have v := u rd pr lo out hk ha hc hb short size height shape
  have w := price_identity hp he ha hc hb eq
  have z := final_prime hp hk hj ha hb w
  dsimp only at z v
  have d : 2*(p-1)*k*J=2*(B-R) := by
    rw [hb,Nat.add_sub_cancel_left]
    ring
  rw [d] at z
  rw [← z.2] at v
  exact v z.1 far qp

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1.H4 := by
  intro c1 c2 c3 c4 s e hc h3 md g od ex mass n r N E D L T _ R F k hf bd small off rem
    unitCoeff digit last eq
  have choice := c1 s e hc h3 g eq
  obtain ⟨all,info,hit⟩ := reconstruct hc h3 g eq
  rcases choice with ⟨six,strict⟩|⟨p,hp,t,large,mid,top,l4,u1,count,three,dp,cost,done,short,
      late,high,early,size,mar,shape,single,many,k',a,j,pk,pa,pj,power,price,scale,geo⟩
  · exact c2 s e g h3 md od ex mass hc six strict ⟨hf,off⟩ all info hit
  let l := (s.erase p).filter fun i => i < t
  let u := (s.erase p).filter fun i => ¬i < t
  let A := ∏ i ∈ l, ∑ y ∈ range (e i+1), i^y*(y+1)
  let B := ∏ i ∈ l, ∑ y ∈ range (e i+1), i^y
  let C := ∏ i ∈ l, (e i+1)*i^(e i)
  let d := ∏ i ∈ u,(e i+1)
  change 1 ≤ u.card at u1
  change l.card+u.card+1=s.card at count
  change A*d=(p-1)*a at price
  change 2*C*d=p*a+j at scale
  change B=a+(p-1)*k'*j at geo
  change e p+1=p*k' at power
  rcases eq_or_lt_of_le u1 with one|two
  · obtain ⟨q,nq,fq⟩ := single one.symm
    change u={q} at nq
    have qm : q ∈ u := by rw [nq];simp
    have qp := (g q (mem_erase.mp (mem_filter.mp qm).1).2).1
    have gl (i : ℕ) (hi : i ∈ l) := g i (mem_erase.mp (mem_filter.mp hi).1).2
    have out : p ∉ l := by simp [l]
    have d0 : d=2 := by unfold d;rw [nq,prod_singleton,fq]
    have far : 2*d*(e p+1)*p^(e p+1) < q := late q qm
    rw [d0] at price scale far
    have card : s.card=l.card+2 := by omega
    rw [card] at high early
    refine eliminate_one (l:=l) (e:=e) c3 gl three (g p hp).1 qp large out pk pa pj power
      l4 mar price scale geo ?_ high early ?_ far ?_
    · intro i hi
      exact ⟨short i (mem_filter.mp hi).1,(done i hi).trans_le top⟩
    · intro m
      obtain ⟨v,x,y,z,row,lx,xy,yz,sh,b⟩ := shape m
      exact ⟨v,x,y,z,row,lx,xy,yz,sh,b one.symm⟩
    have m : (∑ y ∈ range (e q+1), q^y*(y+1))=1+2*q := by
      rw [fq];simp [sum_range_succ,mul_comm]
    have w : (∑ y ∈ range (e q+1), q^y)=1+q := by rw [fq];simp [sum_range_succ]
    have z : (e q+1)*q^(e q)=2*q := by rw [fq,pow_one]
    rw [divide_support (t:=t) hp,divide_support (t:=t) hp,divide_support (t:=t) hp] at eq
    unfold u at nq
    rw [nq,prod_singleton,prod_singleton,prod_singleton,m,w,z] at eq
    simpa only [A,B,C,l,mul_assoc,mul_comm,mul_left_comm] using eq
  have two' : 2 ≤ u.card := two
  obtain ⟨v0,vb,jd,rd,p0,k0⟩ := indices (by omega : 3 ≤ p) pk pa pj price scale geo
  have rv : d*(2*C-A)-j=a := by omega
  change 4 ≤ l.card at l4
  have jlt : j < d*(2*C-A) := by omega
  apply c4 s e g h3 md mass _ all info hit
  refine ⟨p,hp,t,large,mid,top,l4,two',count,three,cost,done,short,late,high,early,size,mar,
    ?_,many two',vb,j,pj,jlt,jd,?_⟩
  · intro m
    obtain ⟨v,x,y,z,row,lx,xy,yz,sh,_⟩ := shape m
    exact ⟨v,x,y,z,row,lx,xy,yz,sh⟩
  change d*(2*C-A)-j ∣ A*d ∧ p=A*d/(d*(2*C-A)-j)+1 ∧
    let x := (B-(d*(2*C-A)-j))/((p-1)*j)
    0 < x ∧ e p+1=p*x ∧ A*d=(p-1)*(d*(2*C-A)-j) ∧
      2*C*d=p*(d*(2*C-A)-j)+j ∧ B=(d*(2*C-A)-j)+(p-1)*x*j
  rw [rv]
  dsimp only
  rw [← k0]
  exact ⟨rd,p0,pk,power,price,scale,geo⟩

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H4_R1
