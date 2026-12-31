import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- Reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1 of step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2
-- Credit: @a458312

/-!
Five distinct odd primes with a singular factor at 3.

H1 asks for uniform bounds, independent of the congruence hypotheses.
The key is to exclude equality in a threshold approximation even for
exponents of one, then separate the product on the first three primes
from the limiting contribution of the last two. The bounds also apply
to the regular case.

For H2-H4 recover the largest prime by integer division, then recover
the exponent at 3 from the other four local products and check a single
remainder. Split according to the second and third primes. Retain the
thresholds and the restrictions at 2 and 3.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7bb5de56e0f539a46604d7d38b63d22c638e0b62/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.lean
-- Credit: @a458312

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a17356bed20cd1cb20f8b0e5885fc8a59d57638/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.lean
-- Credit: @a458312
lemma split_five {s : Finset ℕ} {x r p q : ℕ} (hx : 5 ≤ x) (xr : x < r) (rp : r < p) (pq : p < q)
    (he : s = {3,x,r,p,q}) (a : ℕ → ℕ) :
    (∏ i ∈ s, a i) = a 3*(a x*(a r*(a p*a q))) := by
  rw [he,prod_insert,prod_insert,prod_insert,prod_insert,prod_singleton] <;> simp <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbad75bd9108519e917624c8a24d87c542f54638/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean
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

lemma recover_three {x r p q a b j i f : ℕ} (hx : 5 ≤ x) (xr : x < r)
    (rp : r < p) (pq : p < q) (hb : 0 < b) (hj : 0 < j) (hi : 0 < i) (hf : 0 < f) :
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
    obtain ⟨px,_,u⟩ := three_halves (x:=x) (by omega) hb
    obtain ⟨pr,_,v⟩ := three_halves (x:=r) (by omega) hj
    obtain ⟨pp,vp,_⟩ := three_halves (x:=p) (by omega) hi
    obtain ⟨qp,vq,_⟩ := three_halves (x:=q) (by omega) hf
    have pair : 2*(G x b*G r j) < M x b*M r j := by
      unfold G M
      linarith only [Nat.mul_pos px pr,Nat.mul_le_mul u v]
    unfold Y X
    rw [← mul_assoc,← mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right pair pp) qp).trans_le
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ vp) vq)
  rw [and_iff_right zz]
  exact (isolate (by decide : 3 ≤ 3)).trans (directed (by decide : 3 ≤ 3) zz)

lemma same_values {s : Finset ℕ} {e z : ℕ → ℕ} (a : ∀ i ∈ s, z i=e i) :
    let tests (e : ℕ → ℕ) :=
      ((∃ p ∈ s, p%3=2 ∧ Odd (e p)) ∧
      ∃ p ∈ s, (p%3=1 ∧ e p%3=1) ∨ (p%9=7 ∧ e p%3=2) ∨ (p%3=2 ∧ e p%6=4)) ∧
      (∃ p ∈ s, Odd (e p)) ∧
      (∃ p ∈ s, e p%4 = 2) ∧
      (2^(s.filter fun p => Odd (e p)).card ∣
        ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1))
    tests e → tests z := by
  intro tests h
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
  have v3 := ex (fun i n => i%3=2 ∧ Odd n)
  have v4 := ex (fun i n => (i%3=1 ∧ n%3=1) ∨ (i%9=7 ∧ n%3=2) ∨ (i%3=2 ∧ n%6=4))
  unfold tests at *
  simpa +contextual (disch := assumption) only [a,c,d,v1,v2,v3,v4] using h

def H1 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  s.card=5 → (∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < e p) →
  (∏ i ∈ s, ∑ j ∈ range (e i+1), i^j*(j+1)) +
    (∏ i ∈ s, ∑ j ∈ range (e i+1), i^j) = 2*(∏ i ∈ s, (e i+1)*i^(e i)) →
  let fee (y k t : ℕ) := if t ≤ y then k+1 else if t ≤ y^k then (k+1)*(y-1)^2 else (k+1)*y^k
  (∀ t, (∃ i ∈ s, t ≤ i^e i) → t ≤ 15*∏ i ∈ s, fee i (e i) t) ∧
  ∃ x r p q : ℕ, s={3,x,r,p,q} ∧ 5≤x ∧ x<r ∧ r<p ∧ p<q ∧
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
    (31 ≤ r → q≤199) ∧ (37 ≤ r → q≤76) ∧ (41 ≤ r → q≤59))) ∧
    let k := if x=7 then 75 else if r=7 then 148 else if r=11 then 164 else if r=13 then 167 else 82
    p < (if r=7 then 2^41 else if r=11 then 2^48 else 2^49) ∧ q < 2^(k*16) ∧
    (∏ i ∈ s, i^e i) < 2^(k*93)

def H2 : Prop := ∀ r p a b j i f : ℕ,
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
  0 < a → 0 < b → 0 < j → 0 < i → 0 < f → 0 < h →
  let k := if x=7 then 75 else if r=7 then 148 else if r=11 then 164 else if r=13 then 167 else 82
  (p < (if r=7 then 2^41 else if r=11 then 2^48 else 2^49) ∧ q < 2^(k*16) ∧ n < 2^(k*93)) →
  (∀ t : ℕ, (t ≤ 3^a ∨ t ≤ x^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
    t ≤ 15*(fee 3 a t*(fee x b t*(fee r j t*(fee p i t*fee q f t))))) →
  (2*Y < X ∧ 4*Z < 3*X ∧ a+1=3*L/(2*D)) →
  (((∃ p ∈ s, p%3=2 ∧ Odd (e p)) ∧
      ∃ p ∈ s, (p%3=1 ∧ e p%3=1) ∨ (p%9=7 ∧ e p%3=2) ∨ (p%3=2 ∧ e p%6=4)) ∧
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
  ((r=7 ∨ r=11 ∨ r=13) ∧ 1600*(r-1)*(p-1)*(q-1)<1499*r*p*q) →
  x < r → r < p → p < q → r.Prime → p.Prime → q.Prime →
  0 < a → 0 < b → 0 < j → 0 < i → 0 < f → 0 < h →
  let k := if x=7 then 75 else if r=7 then 148 else if r=11 then 164 else if r=13 then 167 else 82
  (p < (if r=7 then 2^41 else if r=11 then 2^48 else 2^49) ∧ q < 2^(k*16) ∧ n < 2^(k*93)) →
  (∀ t : ℕ, (t ≤ 3^a ∨ t ≤ x^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
    t ≤ 15*(fee 3 a t*(fee x b t*(fee r j t*(fee p i t*fee q f t))))) →
  (2*Y < X ∧ 4*Z < 3*X ∧ a+1=3*L/(2*D)) →
  (((∃ p ∈ s, p%3=2 ∧ Odd (e p)) ∧
      ∃ p ∈ s, (p%3=1 ∧ e p%3=1) ∨ (p%9=7 ∧ e p%3=2) ∨ (p%3=2 ∧ e p%6=4)) ∧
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
  0 < a → 0 < b → 0 < j → 0 < i → 0 < f → 0 < h →
  let k := if x=7 then 75 else if r=7 then 148 else if r=11 then 164 else if r=13 then 167 else 82
  (p < (if r=7 then 2^41 else if r=11 then 2^48 else 2^49) ∧ q < 2^(k*16) ∧ n < 2^(k*93)) →
  (∀ t : ℕ, (t ≤ 3^a ∨ t ≤ x^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
    t ≤ 15*(fee 3 a t*(fee x b t*(fee r j t*(fee p i t*fee q f t))))) →
  (2*Y < X ∧ 4*Z < 3*X ∧ a+1=3*L/(2*D)) →
  (((∃ p ∈ s, p%3=2 ∧ Odd (e p)) ∧
      ∃ p ∈ s, (p%3=1 ∧ e p%3=1) ∨ (p%9=7 ∧ e p%3=2) ∨ (p%3=2 ∧ e p%6=4)) ∧
    (∃ p ∈ s, Odd (e p)) ∧
    (∃ p ∈ s, e p%4 = 2) ∧
    (2^(s.filter fun p => Odd (e p)).card ∣
      ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1))) →
  3*L%(2*D)*3^a ≠ L

lemma apply_cases (c2 : H2) (c3 : H3) (c4 : H4) :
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
  0 < a → 0 < b → 0 < j → 0 < i → 0 < f → 0 < h →
  let k := if x=7 then 75 else if r=7 then 148 else if r=11 then 164 else if r=13 then 167 else 82
  (p < (if r=7 then 2^41 else if r=11 then 2^48 else 2^49) ∧ q < 2^(k*16) ∧ n < 2^(k*93)) →
  (∀ t : ℕ, (t ≤ 3^a ∨ t ≤ x^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
    t ≤ 15*(fee 3 a t*(fee x b t*(fee r j t*(fee p i t*fee q f t))))) →
  (2*Y < X ∧ 4*Z < 3*X ∧ a+1=3*L/(2*D)) →
  (((∃ p ∈ s, p%3=2 ∧ Odd (e p)) ∧
      ∃ p ∈ s, (p%3=1 ∧ e p%3=1) ∨ (p%9=7 ∧ e p%3=2) ∨ (p%3=2 ∧ e p%6=4)) ∧
    (∃ p ∈ s, Odd (e p)) ∧
    (∃ p ∈ s, e p%4 = 2) ∧
    (2^(s.filter fun p => Odd (e p)).card ∣
      ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1))) →
  3*L%(2*D)*3^a ≠ L := by
  intro x r p a b j i f M G S A B C h q X Y Z L D s e n fee cases
  rcases cases with ⟨rfl,z⟩|⟨rfl,u,z⟩|⟨rfl,u,z⟩|⟨rfl,z⟩
  · exact c2 r p a b j i f z
  · exact c3 r p a b j i f ⟨Or.inl u,z⟩
  · exact c3 r p a b j i f ⟨Or.inr u,z⟩
  exact c4 r p a b j i f z

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro c1 c2 c3 c4 s e hc h3 h57 md hv od ex mass n t N E D L T _ R F k hf bd small off rem
    unitCoeff digit last eq
  have g := hv
  obtain ⟨th,x,r,p,q,w,x5,xr,rp,pq,box,he⟩ := c1 s e hc hv eq
  have xm : x ∈ s := by rw [w]; simp
  have rm : r ∈ s := by rw [w]; simp
  have pm : p ∈ s := by rw [w]; simp
  have qm : q ∈ s := by rw [w]; simp
  have r0 := (g r rm).1
  have p0 := (g p pm).1
  have q0 := (g q qm).1
  have bx := (g x xm).2.2
  have jr := (g r rm).2.2
  have ip := (g p pm).2.2
  have fq := (g q qm).2.2
  have ap := (g 3 h3).2.2
  have aux := split_five x5 xr rp pq w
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
  have ok := same_values agr ⟨md,od,ex,mass⟩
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
  have work := apply_cases c2 c3 c4 x r p (e 3) (e x) (e r) (e p) (e q)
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
  exact ok

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
