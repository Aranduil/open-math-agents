import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- Reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H3.R1 of step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H3
-- Credit: @a458312

/-!
Regular odd solutions with at least six prime divisors.

H1 bounds the four leading primes and orders the remaining prime bases
together with all prime powers. The ordinary estimate is singly exponential
in the bit length as a function of the number of primes. At an exact cutoff
one prime and its shifted exponent must instead be included as two events.
The two primes beyond them must exceed an explicit multiple of the
exceptional prime power. For rank six the latter case is impossible.

For H2 and H3 the candidate sets of each fixed size are bounded in advance.
Recover each prime from the others by division, then recover the exponent
at three from the other local products. Test just the stated remainder.
For H4 reconstruct the exceptional prime and exponent as well, from the
earlier products, a divisor R and the product of later shifted exponents.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H3_R1
open Finset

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

lemma restore {A B C D p k R J : ℕ} (hi : 282 ≤ p) (hr : 0 < R) (hj : 0 < J)
    (a : A*D=(p-1)*R) (_c : 2*C*D=p*R+J) (b : B=R+(p-1)*k*J) :
    p=A*D/R+1 ∧ k=(B-R)/((p-1)*J) := by
  rw [a,b,Nat.mul_div_cancel _ hr,Nat.add_sub_cancel_left,mul_right_comm (p-1) k J,
    mul_comm ((p-1)*J) k,Nat.mul_div_cancel _ (Nat.mul_pos (by omega) hj)]
  exact ⟨by omega,rfl⟩

def H1 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  6 ≤ s.card → 3 ∈ s → (∀ p ∈ s,p.Prime ∧ Odd p ∧ 0 < e p ∧ (p ≠ 3 → 2 ≤ e p)) →
  let M (i : ℕ) := ∑ j ∈ range (e i+1), i^j*(j+1)
  let G (i : ℕ) := ∑ j ∈ range (e i+1), i^j
  let Z (i : ℕ) := (e i+1)*i^(e i)
  (∏ i ∈ s,M i)+(∏ i ∈ s,G i)=2*(∏ i ∈ s,Z i) →
  let r := s.card
  let n := ∏ i ∈ s,i^e i
  (∃ (b c d : ℕ) (v : Finset ℕ), s=insert 3 (insert b (insert c v)) ∧
    3 < b ∧ b < c ∧ c < d ∧ d ∈ v ∧ (∀ i ∈ v,d ≤ i) ∧
    b ≤ 4*(r-1) ∧ c ≤ 16*(r-2) ∧ d ≤ 2^63*(r-3) ∧ (b ≠ 5 ∨ 17 ≤ c → d ≤ 256*(r-3))) ∧
  (r=6 → ∃ b c d x y : ℕ, 3 < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧ s={3,b,c,d,x,y} ∧
    b ≤ 20 ∧ c ≤ 64 ∧
    let C := if b=5 then (if c=7 then 2^46 else if c=11 then 2^53 else if c=13 then 2^63 else 256) else 256
    let U := if b=5 then (if c=7 then 187 else if c=11 then 203 else if c=13 then 211 else 118) else 118
    d ≤ C*3 ∧ x < 2^(U*16) ∧ y < 2^(U*96) ∧ n < 2^(U*567)) ∧
  (((∀ t, (∃ i ∈ s,t ≤ i^e i) →
    t ≤ 3*r*∏ i ∈ s, (e i+1)*(if t ≤ i then 1 else if t ≤ i^e i then (i-1)^2 else i^e i)) ∧
  let W := 4*r^2+5*r+142
  n < 2^(W*((2^r-1)*3^(r-4))) ∧ ∀ p ∈ s,
    let j := (s.filter fun x => x < p).card
    p < 2^(W*(2^j*3^(j-4)))) ∨
  (∃ p ∈ s, ∃ t,
    let l := (s.erase p).filter fun i => i < t
    let u := (s.erase p).filter fun i => ¬i < t
    let m := l.card
    let f := u.card
    let D := ∏ i ∈ u,(e i+1)
    let A := ∏ i ∈ l,M i
    let B := ∏ i ∈ l,G i
    let C := ∏ i ∈ l,Z i
    let V := r*(8*6^m)*2
    let L := 2*(Nat.log 3 (3*V)+1)*V
    let T := (3*r*L^m)^(2*6^m)
    282 ≤ p ∧ p < t ∧ t ≤ p^(e p) ∧ 4 ≤ m ∧ 2 ≤ f ∧ m+f+1=r ∧ 3 ∈ l ∧
    3*B^2 < p^(e p) ∧ (∀ i ∈ l,i^e i < t) ∧ (∀ i ∈ s.erase p,e i+1 < p) ∧
    (∀ q ∈ u,2*D*(e p+1)*p^(e p+1) < q) ∧
    e p+1 ≤ T ∧ (∏ i ∈ l,i^e i) < 2^L ∧ n ≤ (3*r*(T^T*(L^m*2^L))*T)^(6^f) ∧
    ∃ k R J : ℕ, 0 < k ∧ 0 < R ∧ 0 < J ∧ e p+1=p*k ∧ A*D=(p-1)*R ∧
      2*C*D=p*R+J ∧ B=R+(p-1)*k*J))

def H2 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  (∀ p ∈ s,p.Prime ∧ Odd p ∧ 0 < e p) → 3 ∈ s →
  ((∀ p ∈ s,p%3=2 → Even (e p)) ∧
   (∀ p ∈ s,p ≠ 3 → e p%3=0 ∨ e p%3=2 ∧ p%9 ≠ 7) ∧
   Odd (s.filter fun p => e p%3=2 ∧ (p%9=1 ∨ p%9=2 ∨ p%9=5 ∨ p%9=8)).card) →
  (∃ p ∈ s,Odd (e p)) → (∃ p ∈ s,e p%4=2) →
  (2^(s.filter fun p => Odd (e p)).card ∣
    ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1)) →
  let M (i : ℕ) := ∑ j ∈ range (e i+1), i^j*(j+1)
  let G (i : ℕ) := ∑ j ∈ range (e i+1), i^j
  let Z (i : ℕ) := (e i+1)*i^(e i)
  let r := s.card
  let n := ∏ i ∈ s,i^e i
  r=6 →
  (∃ b c d x y : ℕ, 3 < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧ s={3,b,c,d,x,y} ∧
    b ≤ 20 ∧ c ≤ 64 ∧
    let C := if b=5 then (if c=7 then 2^46 else if c=11 then 2^53 else if c=13 then 2^63 else 256) else 256
    let U := if b=5 then (if c=7 then 187 else if c=11 then 203 else if c=13 then 211 else 118) else 118
    d ≤ C*3 ∧ x < 2^(U*16) ∧ y < 2^(U*96) ∧ n < 2^(U*567)) →
  (∀ t, (∃ i ∈ s,t ≤ i^e i) →
    t ≤ 3*r*∏ i ∈ s, (e i+1)*(if t ≤ i then 1 else if t ≤ i^e i then (i-1)^2 else i^e i)) →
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

def H3 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  (∀ p ∈ s,p.Prime ∧ Odd p ∧ 0 < e p) → 3 ∈ s →
  ((∀ p ∈ s,p%3=2 → Even (e p)) ∧
   (∀ p ∈ s,p ≠ 3 → e p%3=0 ∨ e p%3=2 ∧ p%9 ≠ 7) ∧
   Odd (s.filter fun p => e p%3=2 ∧ (p%9=1 ∨ p%9=2 ∨ p%9=5 ∨ p%9=8)).card) →
  (∃ p ∈ s,Odd (e p)) → (∃ p ∈ s,e p%4=2) →
  (2^(s.filter fun p => Odd (e p)).card ∣
    ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1)) →
  let M (i : ℕ) := ∑ j ∈ range (e i+1), i^j*(j+1)
  let G (i : ℕ) := ∑ j ∈ range (e i+1), i^j
  let Z (i : ℕ) := (e i+1)*i^(e i)
  let r := s.card
  let n := ∏ i ∈ s,i^e i
  7 ≤ r →
  (∃ (b c d : ℕ) (v : Finset ℕ), s=insert 3 (insert b (insert c v)) ∧
    3 < b ∧ b < c ∧ c < d ∧ d ∈ v ∧ (∀ i ∈ v,d ≤ i) ∧
    b ≤ 4*(r-1) ∧ c ≤ 16*(r-2) ∧ d ≤ 2^63*(r-3) ∧ (b ≠ 5 ∨ 17 ≤ c → d ≤ 256*(r-3))) →
  (∀ t, (∃ i ∈ s,t ≤ i^e i) →
    t ≤ 3*r*∏ i ∈ s, (e i+1)*(if t ≤ i then 1 else if t ≤ i^e i then (i-1)^2 else i^e i)) →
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

def H4 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  (∀ p ∈ s,p.Prime ∧ Odd p ∧ 0 < e p) → 3 ∈ s →
  ((∀ p ∈ s,p%3=2 → Even (e p)) ∧
   (∀ p ∈ s,p ≠ 3 → e p%3=0 ∨ e p%3=2 ∧ p%9 ≠ 7) ∧
   Odd (s.filter fun p => e p%3=2 ∧ (p%9=1 ∨ p%9=2 ∨ p%9=5 ∨ p%9=8)).card) →
  (∃ p ∈ s,Odd (e p)) → (∃ p ∈ s,e p%4=2) →
  (2^(s.filter fun p => Odd (e p)).card ∣
    ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1)) →
  let M (i : ℕ) := ∑ j ∈ range (e i+1), i^j*(j+1)
  let G (i : ℕ) := ∑ j ∈ range (e i+1), i^j
  let Z (i : ℕ) := (e i+1)*i^(e i)
  let r := s.card
  let n := ∏ i ∈ s,i^e i
  7 ≤ r →
  (∃ (b c d : ℕ) (v : Finset ℕ), s=insert 3 (insert b (insert c v)) ∧
    3 < b ∧ b < c ∧ c < d ∧ d ∈ v ∧ (∀ i ∈ v,d ≤ i) ∧
    b ≤ 4*(r-1) ∧ c ≤ 16*(r-2) ∧ d ≤ 2^63*(r-3) ∧ (b ≠ 5 ∨ 17 ≤ c → d ≤ 256*(r-3))) →
  (∃ p ∈ s, ∃ t,
    let l := (s.erase p).filter fun i => i < t
    let u := (s.erase p).filter fun i => ¬i < t
    let m := l.card
    let f := u.card
    let D := ∏ i ∈ u,(e i+1)
    let A := ∏ i ∈ l,M i
    let B := ∏ i ∈ l,G i
    let C := ∏ i ∈ l,Z i
    let V := r*(8*6^m)*2
    let L := 2*(Nat.log 3 (3*V)+1)*V
    let T := (3*r*L^m)^(2*6^m)
    282 ≤ p ∧ p < t ∧ t ≤ p^(e p) ∧ 4 ≤ m ∧ 2 ≤ f ∧ m+f+1=r ∧ 3 ∈ l ∧
    3*B^2 < p^(e p) ∧ (∀ i ∈ l,i^e i < t) ∧ (∀ i ∈ s.erase p,e i+1 < p) ∧
    (∀ q ∈ u,2*D*(e p+1)*p^(e p+1) < q) ∧
    e p+1 ≤ T ∧ (∏ i ∈ l,i^e i) < 2^L ∧ n ≤ (3*r*(T^T*(L^m*2^L))*T)^(6^f) ∧
    ∃ k R J : ℕ, 0 < k ∧ 0 < R ∧ 0 < J ∧ e p+1=p*k ∧ A*D=(p-1)*R ∧
      2*C*D=p*R+J ∧ B=R+(p-1)*k*J ∧
      p=A*D/R+1 ∧ k=(B-R)/((p-1)*J)) →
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

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1.H3 := by
  intro c1 c2 c3 c4 s e hc h3 md g od ex mass n r N E D L T _ R F k hf bd small off rem
    unitCoeff digit last eq
  have reg (p : ℕ) (hp : p ∈ s) :
      p.Prime ∧ Odd p ∧ 0 < e p ∧ (p ≠ 3 → 2 ≤ e p) := by
    obtain ⟨pr,o,u⟩ := g p hp
    refine ⟨pr,o,u,?_⟩
    intro ne
    have := md.2.1 p hp ne
    omega
  obtain ⟨box,six,choice⟩ := c1 s e hc h3 reg eq
  obtain ⟨all,info,hit⟩ := reconstruct hc h3 g eq
  rcases choice with ⟨cuts,lim⟩|⟨p,hp,t,large,mid,top,l4,u2,count,three,sep,done,short,late,
    high,early,size,k',a,j,pk,pa,pj,power,price,scale,geo⟩
  · rcases eq_or_lt_of_le hc with z|z
    · exact c2 s e g h3 md od ex mass z.symm (six z.symm) cuts lim ⟨hf,off⟩ all info hit
    exact c3 s e g h3 md od ex mass z box cuts lim ⟨hf,off⟩ all info hit
  apply c4 s e g h3 md od ex mass (by omega) box _ all info hit
  exact ⟨p,hp,t,large,mid,top,l4,u2,count,three,sep,done,short,late,high,early,size,
    k',a,j,pk,pa,pj,power,price,scale,geo,restore large pa pj price scale geo⟩

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H3_R1
