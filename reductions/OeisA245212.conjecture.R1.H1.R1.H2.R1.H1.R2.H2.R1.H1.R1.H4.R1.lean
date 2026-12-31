import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- Reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H4.R1 of step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H4
-- Credit: @a458312

/-!
Recover the exponent of 3 by a single division on the complementary support.
The remaining condition is an exact remainder test. All size and residue
filters of the parent are retained. For six primes use the following split.

* Neither 5 nor 7 occurs. An AM-GM estimate and an exponent witness leave
  forty-four fixed supports and one variable last prime.
* Both occur. Bound the least additional prime above and below.
* Just one occurs. Simultaneously bound the third and fourth primes unless
  the first three are 3,5,11 or 3,5,13.

The last step covers seven or more primes, with lower bounds even there.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H4_R1
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- A quotient and its remainder recover a prime exponent.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a458312
-- The two telescoping identities also underlie LastDivisor.identities.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbad75bd9108519e917624c8a24d87c542f54638/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean
lemma telescoping {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    (p-1)*(∑ i ∈ range (e+1), p^i) + 1 = p*p^e ∧
    (p-1)*(∑ i ∈ range (e+1), p^i*(i+1)) + (∑ i ∈ range (e+1), p^i) = p*((e+1)*p^e) := by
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

lemma coarse {p e : ℕ} (hp : 3 ≤ p) (he : 0 < e) :
    ((e+1)*p^e) < (∑ i ∈ range (e+1), p^i*(i+1)) ∧ p^e < (∑ i ∈ range (e+1), p^i) ∧ (∑ i ∈ range (e+1), p^i) ≤ ((e+1)*p^e) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have qa : 0 < (∑ i ∈ range (j+1), p^i*(i+1)) := by
    rw [sum_range_succ]
    positivity
  have qb : 0 < (∑ i ∈ range (j+1), p^i) := by
    rw [sum_range_succ]
    positivity
  have qb' : (∑ i ∈ range (j+1+1), p^i) ≤ (((j+1)+1)*p^(j+1)) := by
    obtain ⟨b,_⟩ := telescoping hp (j+1)
    have h := Nat.mul_le_mul_right (p^(j+1)) (show p ≤ (p-1)*(j+1+1) by
      have := Nat.mul_le_mul_left (p-1) (show 2 ≤ j+1+1 by omega)
      omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
    linarith only [h,b]
  refine ⟨?_,?_,qb'⟩
  · rw [sum_range_succ,mul_comm _ (j+1+1)]
    exact Nat.lt_add_of_pos_left qa
  · rw [sum_range_succ]
    exact Nat.lt_add_of_pos_left qb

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
lemma large_factor {p e : ℕ} (hp : 5 ≤ p) (h : 8 ≤ e) :
    0 < (∑ i ∈ range (e+1), p^i) ∧ 6*(∑ i ∈ range (e+1), p^i) ≤ ((e+1)*p^e) ∧ ((e+1)*p^e) < (∑ i ∈ range (e+1), p^i*(i+1)) := by
  obtain ⟨v,u,_⟩ := coarse (by omega : 3 ≤ p) (by omega : 0 < e)
  have z : 0 < p^e := Nat.pow_pos (by omega)
  refine ⟨z.trans u,?_,v⟩
  have t := (telescoping (by omega : 3 ≤ p) e).1
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
  have k : 6*p ≤ (p-1)*(e+1) := by
    have d := Nat.mul_le_mul_left (p-1) (show 9 ≤ e+1 by omega)
    rw [mul_comm _ 9] at d
    omega
  linarith only [t,Nat.mul_le_mul_right (p^e) k]

lemma products {s : Finset ℕ} {e : ℕ → ℕ} (h : (∀ p ∈ s, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ e p ∧ 4 ∣ e p ∧
      (e p % 12 = 0 ∨ e p % 12 = 8 ∧ p % 9 ≠ 7))) :
    0 < (∏ y ∈ s, (∑ i ∈ range (e y+1), y^i)) ∧ 6^s.card*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i)) ≤ (∏ y ∈ s, (((e y)+1)*y^(e y))) ∧ (∏ y ∈ s, (((e y)+1)*y^(e y))) ≤ (∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1))) := by
  have a (p : ℕ) (hp : p∈s) :=
    large_factor (h p hp).2.2.1 (h p hp).2.2.2.1
  refine ⟨prod_pos fun p hp => (a p hp).1,?_,?_⟩
  · have v : (∏ p ∈ s, 6*(∑ i ∈ range (e p+1), p^i)) ≤ (∏ y ∈ s, (((e y)+1)*y^(e y))) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => (a p hp).2.1
    rwa [prod_mul_distrib,prod_const] at v
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => (a p hp).2.2.le

lemma pos_gap {s : Finset ℕ} {e : ℕ → ℕ} (h : (∀ p ∈ s, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ e p ∧ 4 ∣ e p ∧
      (e p % 12 = 0 ∨ e p % 12 = 8 ∧ p % 9 ≠ 7))) (l : 1 ≤ s.card) :
    2*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i)) < (∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1))) := by
  obtain ⟨hi,a,b⟩ := products h
  have c : 2 < 6^s.card := (by decide : 2<6^1).trans_le (Nat.pow_le_pow_right (by decide) l)
  exact (Nat.mul_lt_mul_of_pos_right c hi).trans_le (a.trans b)

lemma third_test {s : Finset ℕ} {e : ℕ → ℕ} {a : ℕ} (h : (∀ p ∈ s, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ e p ∧ 4 ∣ e p ∧
      (e p % 12 = 0 ∨ e p % 12 = 8 ∧ p % 9 ≠ 7))) (l : 1 ≤ s.card) :
    ((∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1)))*(∑ i ∈ range (a+1), 3^i*(i+1))+(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i))*(∑ i ∈ range (a+1), 3^i)=
      2*((∏ y ∈ s, (((e y)+1)*y^(e y)))*((a+1)*3^a))) ↔
      4*(∏ y ∈ s, (((e y)+1)*y^(e y))) < 3*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1))) ∧
      a+1 = (3*((∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1)))-2*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i))))/(2*(3*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1)))-4*(∏ y ∈ s, (((e y)+1)*y^(e y))))) ∧
      3*((∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1)))-2*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i)))%(2*(3*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1)))-4*(∏ y ∈ s, (((e y)+1)*y^(e y)))))*3^a =
        (∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1)))-2*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i)) := by
  rw [isolate (by decide : 3≤3)]
  norm_num only [Nat.reduceSub,Nat.reduceMul]
  exact directed (by decide : 3≤3) (pos_gap h l)

-- An integer arithmetic-geometric mean bound and a uniform comparison with the exponential.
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

lemma mean_six {a b c d e f u : ℕ} (up : 0 < u)
    (h : a+b+c+d+e+f ≤ 6*u) : a*b*c*d*e*f ≤ u^6 := by
  have v := Nat.mul_le_mul (mean_four a b c d) (mean_four e f u u)
  rw [← mul_pow] at v
  have q : (a+b+c+d)*(e+f+u+u) ≤ 16*u^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    exact (mean_two _ _).trans ((Nat.pow_le_pow_left
      (show a+b+c+d+(e+f+u+u) ≤ 8*u by omega) 2).trans_eq (by ring))
  have z := v.trans (Nat.pow_le_pow_left q 4)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 65536*u^2 by positivity)
  exact le_trans (le_of_eq (by ring)) (z.trans_eq (by ring))

lemma fin_mean {s : Finset ℕ} {u : ℕ} (hc : s.card = 6)
    (g : ℕ → ℕ) (up : 0 < u) (h : (∑ p ∈ s, g p) ≤ 6*u) :
    (∏ p ∈ s, g p) ≤ u^6 := by
  obtain ⟨a,t,ha,rfl,ht,_⟩ := pop (k:=5) hc
  rw [sum_insert ha] at h
  rw [prod_insert ha]
  obtain ⟨b,c,d,e,f,bc,cd,de,ef,rfl,_,_⟩ := ordered ht
  have hb : b ∉ ({c,d,e,f} : Finset ℕ) := by simp;omega
  have hc : c ∉ ({d,e,f} : Finset ℕ) := by simp;omega
  have hd : d ∉ ({e,f} : Finset ℕ) := by simp;omega
  have he : e ∉ ({f} : Finset ℕ) := by simp;omega
  simp only [sum_insert hb,sum_insert hc,sum_insert hd,sum_insert he,sum_singleton,←add_assoc] at h
  simp only [prod_insert hb,prod_insert hc,prod_insert hd,prod_insert he,prod_singleton,←mul_assoc]
  exact mean_six up h

lemma grow6 {i : ℕ} (hi : 20 ≤ i) :
    (105*(i+1+1)+50)^6 ≤ 2*(105*(i+1)+50)^6 := by
  have z := Nat.pow_le_pow_left (show 9*(105*(i+1+1)+50) ≤ 10*(105*(i+1)+50) by omega) 6
  rw [mul_pow,mul_pow] at z
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 9^6 by decide)
  refine z.trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

lemma compare6 {A B b i : ℕ} (hb : 20 ≤ b)
    (cut : A*(105*(b+1)+50)^6 < 2^b*B) (v : b ≤ i) :
    A*(105*(i+1)+50)^6 < 2^i*B := by
  induction i, v using Nat.le_induction with
  | base => exact cut
  | succ i h ih =>
    refine (Nat.mul_le_mul_left A (grow6 (hb.trans h))).trans_lt ?_
    rw [pow_succ' (2:ℕ) i, mul_left_comm A 2, mul_assoc (2:ℕ)]
    exact Nat.mul_lt_mul_of_pos_left ih (by decide)

-- Bound the threshold parameter K using the integer parts of ten binary logarithms.
lemma log_cost {s : Finset ℕ} (e w : ℕ → ℕ) {K : ℕ}
    (we : ∀ x ∈ s, 2^w x ≤ x^10) (h : (∏ x ∈ s, x^e x) ≤ K^63) :
    (∑ x ∈ s, w x*e x) < 630*(Nat.log 2 K+1) := by
  have cmp : (∏ x ∈ s, (2:ℕ)^(w x*e x)) ≤ ∏ x ∈ s, (x^e x)^10 := by
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro x hx
    rw [pow_mul,←pow_mul x,mul_comm (e x),pow_mul]
    exact Nat.pow_le_pow_left (we x hx) _
  have ps (v : Finset ℕ) :
      (∏ x ∈ v, (2:ℕ)^(w x*e x)) = 2^(∑ x ∈ v,w x*e x) := by
    induction v using Finset.induction_on with
    | empty => simp
    | insert x t hx ih => rw [prod_insert hx,sum_insert hx,ih,pow_add]
  rw [ps,prod_pow] at cmp
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  have r := cmp.trans (Nat.pow_le_pow_left h 10)
  rw [←pow_mul] at r
  apply r.trans_lt
  rw [mul_comm 630,pow_mul 2 (Nat.log 2 K+1) 630]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K) (by decide : (630:ℕ) ≠ 0)

lemma cost_cap {s : Finset ℕ} (e w : ℕ → ℕ) {b : ℕ}
    (hc : s.card = 6) (hb : 20 ≤ b)
    (we : ∀ x ∈ s, 2^w x ≤ x^10)
    (ws : (∑ x ∈ s, w x) ≤ 300)
    (cap : 18*(∏ x ∈ s, (x-1))^2*(105*(b+1)+50)^6 < 2^b*(∏ x ∈ s, w x))
    (h : (∏ x ∈ s, x^e x) ≤ (18*(∏ x ∈ s, (e x+1))*(∏ x ∈ s, (x-1))^2)^63) :
    18*(∏ x ∈ s, (e x+1))*(∏ x ∈ s, (x-1))^2 < 2^b := by
  let A := 18*(∏ x ∈ s, (x-1))^2
  let K := 18*(∏ x ∈ s, (e x+1))*(∏ x ∈ s, (x-1))^2
  change (∏ x ∈ s, x^e x) ≤ K^63 at h
  change K < 2^b
  by_contra! hle
  have kp := (Nat.pow_pos (by decide : 0<2) : 0 < 2^b).trans_le hle
  let i := Nat.log 2 K
  have hi : b ≤ i := Nat.le_log_of_pow_le (by decide) hle
  have tv := log_cost e w we h
  change (∑ x ∈ s, w x*e x) < 630*(i+1) at tv
  have v := fin_mean hc (fun x => w x*(e x+1)) (by omega : 0 < 105*(i+1)+50)
    (by simp only [mul_add,mul_one,sum_add_distrib];omega)
  rw [prod_mul_distrib] at v
  have d := compare6 hb cap hi
  have h0 := Nat.pow_log_le_self 2 kp.ne'
  apply d.not_ge
  refine (Nat.mul_le_mul_right _ h0).trans ?_
  apply le_trans _ (Nat.mul_le_mul_left A v)
  unfold K A
  exact le_of_eq (by ring)

-- An exponent witness for a six-prime support, independent of the other five exponents.
lemma survives {s : Finset ℕ} (e : ℕ → ℕ) (hc : s.card = 6)
    (hv : ∀ x ∈ s, x.Prime ∧ Odd x ∧ 0 < e x ∧ 4 ∣ e x)
    (md : ∀ x ∈ s, x ≠ 3 → e x%12=0 ∨ e x%12=8 ∧ x%9≠7)
    (h : (∏ x ∈ s, x^e x) ≤ (18*(∏ x ∈ s, (e x+1))*(∏ x ∈ s, (x-1))^2)^63)
    (z : ∃ x ∈ s, x^e x ≤ 18*(∏ y ∈ s, (e y+1))*(∏ y ∈ s, (y-1))^2)
    (d : let R := ∏ x ∈ s, x
         let F := ∏ x ∈ s, (x-1)
         ∀ x ∈ s, R*(3125-(x-1)) ≤ 3125*(R-2*F)*x*(e x+1)) :
    (
      ∀ β : ℕ, 20 ≤ β → (∑ x ∈ s, Nat.log 2 (x^10)) ≤ 300 →
        18*(∏ x ∈ s, (x-1))^2*(105*(β+1)+50)^6 < 2^β*(∏ x ∈ s, Nat.log 2 (x^10)) →
        let R := ∏ x ∈ s, x
        let F := ∏ x ∈ s, (x-1)
        ∃ x ∈ s, ∃ i : Fin β, 4 ∣ i.val ∧
          (x=3 ∨ i.val%12=0 ∨ i.val%12=8 ∧ x%9≠7) ∧
          R*(3125-(x-1)) ≤ 3125*(R-2*F)*x*(i.val+1) ∧ x^i.val < 2^β) := by
  intro b low ws cap R F
  have bound := cost_cap e (fun x => Nat.log 2 (x^10)) hc low
    (fun x hx => Nat.pow_log_le_self _ (pow_ne_zero _ (hv x hx).1.ne_zero)) ws cap h
  obtain ⟨x,hx,small⟩ := z
  have t := small.trans_lt bound
  have l := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left (hv x hx).1.two_le (e x)).trans_lt t)
  exact ⟨x,hx,⟨e x,l⟩,(hv x hx).2.2.2,or_iff_not_imp_left.mpr (md x hx),d x hx,t⟩

lemma fail17 : ¬(
      ∀ β : ℕ, 20 ≤ β → (∑ x ∈ {3,11,17,19,23,29}, Nat.log 2 (x^10)) ≤ 300 →
        18*(∏ x ∈ {3,11,17,19,23,29}, (x-1))^2*(105*(β+1)+50)^6 < 2^β*(∏ x ∈ {3,11,17,19,23,29}, Nat.log 2 (x^10)) →
        let R := ∏ x ∈ {3,11,17,19,23,29}, x
        let F := ∏ x ∈ {3,11,17,19,23,29}, (x-1)
        ∃ x ∈ ({3,11,17,19,23,29} : Finset ℕ), ∃ i : Fin β, 4 ∣ i.val ∧
          (x=3 ∨ i.val%12=0 ∨ i.val%12=8 ∧ x%9≠7) ∧
          R*(3125-(x-1)) ≤ 3125*(R-2*F)*x*(i.val+1) ∧ x^i.val < 2^β) := by
  intro v
  have t := v 97 (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : ¬ _) t

-- Discard all exceptional fixed supports failing the threshold witness.
lemma skip13_17_23_131 : ¬(
      ∀ β : ℕ, 20 ≤ β → (∑ x ∈ {3,11,13,17,23,131}, Nat.log 2 (x^10)) ≤ 300 →
        18*(∏ x ∈ {3,11,13,17,23,131}, (x-1))^2*(105*(β+1)+50)^6 < 2^β*(∏ x ∈ {3,11,13,17,23,131}, Nat.log 2 (x^10)) →
        let R := ∏ x ∈ {3,11,13,17,23,131}, x
        let F := ∏ x ∈ {3,11,13,17,23,131}, (x-1)
        ∃ x ∈ ({3,11,13,17,23,131} : Finset ℕ), ∃ i : Fin β, 4 ∣ i.val ∧
          (x=3 ∨ i.val%12=0 ∨ i.val%12=8 ∧ x%9≠7) ∧
          R*(3125-(x-1)) ≤ 3125*(R-2*F)*x*(i.val+1) ∧ x^i.val < 2^β) := by
  intro v
  have t := v 101 (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : ¬ _) t

lemma skip13_17_23_137 : ¬(
      ∀ β : ℕ, 20 ≤ β → (∑ x ∈ {3,11,13,17,23,137}, Nat.log 2 (x^10)) ≤ 300 →
        18*(∏ x ∈ {3,11,13,17,23,137}, (x-1))^2*(105*(β+1)+50)^6 < 2^β*(∏ x ∈ {3,11,13,17,23,137}, Nat.log 2 (x^10)) →
        let R := ∏ x ∈ {3,11,13,17,23,137}, x
        let F := ∏ x ∈ {3,11,13,17,23,137}, (x-1)
        ∃ x ∈ ({3,11,13,17,23,137} : Finset ℕ), ∃ i : Fin β, 4 ∣ i.val ∧
          (x=3 ∨ i.val%12=0 ∨ i.val%12=8 ∧ x%9≠7) ∧
          R*(3125-(x-1)) ≤ 3125*(R-2*F)*x*(i.val+1) ∧ x^i.val < 2^β) := by
  intro v
  have t := v 101 (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : ¬ _) t

lemma skip13_17_29_59 : ¬(
      ∀ β : ℕ, 20 ≤ β → (∑ x ∈ {3,11,13,17,29,59}, Nat.log 2 (x^10)) ≤ 300 →
        18*(∏ x ∈ {3,11,13,17,29,59}, (x-1))^2*(105*(β+1)+50)^6 < 2^β*(∏ x ∈ {3,11,13,17,29,59}, Nat.log 2 (x^10)) →
        let R := ∏ x ∈ {3,11,13,17,29,59}, x
        let F := ∏ x ∈ {3,11,13,17,29,59}, (x-1)
        ∃ x ∈ ({3,11,13,17,29,59} : Finset ℕ), ∃ i : Fin β, 4 ∣ i.val ∧
          (x=3 ∨ i.val%12=0 ∨ i.val%12=8 ∧ x%9≠7) ∧
          R*(3125-(x-1)) ≤ 3125*(R-2*F)*x*(i.val+1) ∧ x^i.val < 2^β) := by
  intro v
  have t := v 99 (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : ¬ _) t

lemma skip13_17_31_53 : ¬(
      ∀ β : ℕ, 20 ≤ β → (∑ x ∈ {3,11,13,17,31,53}, Nat.log 2 (x^10)) ≤ 300 →
        18*(∏ x ∈ {3,11,13,17,31,53}, (x-1))^2*(105*(β+1)+50)^6 < 2^β*(∏ x ∈ {3,11,13,17,31,53}, Nat.log 2 (x^10)) →
        let R := ∏ x ∈ {3,11,13,17,31,53}, x
        let F := ∏ x ∈ {3,11,13,17,31,53}, (x-1)
        ∃ x ∈ ({3,11,13,17,31,53} : Finset ℕ), ∃ i : Fin β, 4 ∣ i.val ∧
          (x=3 ∨ i.val%12=0 ∨ i.val%12=8 ∧ x%9≠7) ∧
          R*(3125-(x-1)) ≤ 3125*(R-2*F)*x*(i.val+1) ∧ x^i.val < 2^β) := by
  intro v
  have t := v 99 (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : ¬ _) t

lemma skip13_17_37_41 : ¬(
      ∀ β : ℕ, 20 ≤ β → (∑ x ∈ {3,11,13,17,37,41}, Nat.log 2 (x^10)) ≤ 300 →
        18*(∏ x ∈ {3,11,13,17,37,41}, (x-1))^2*(105*(β+1)+50)^6 < 2^β*(∏ x ∈ {3,11,13,17,37,41}, Nat.log 2 (x^10)) →
        let R := ∏ x ∈ {3,11,13,17,37,41}, x
        let F := ∏ x ∈ {3,11,13,17,37,41}, (x-1)
        ∃ x ∈ ({3,11,13,17,37,41} : Finset ℕ), ∃ i : Fin β, 4 ∣ i.val ∧
          (x=3 ∨ i.val%12=0 ∨ i.val%12=8 ∧ x%9≠7) ∧
          R*(3125-(x-1)) ≤ 3125*(R-2*F)*x*(i.val+1) ∧ x^i.val < 2^β) := by
  intro v
  have t := v 99 (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : ¬ _) t

lemma skip13_19_23_71 : ¬(
      ∀ β : ℕ, 20 ≤ β → (∑ x ∈ {3,11,13,19,23,71}, Nat.log 2 (x^10)) ≤ 300 →
        18*(∏ x ∈ {3,11,13,19,23,71}, (x-1))^2*(105*(β+1)+50)^6 < 2^β*(∏ x ∈ {3,11,13,19,23,71}, Nat.log 2 (x^10)) →
        let R := ∏ x ∈ {3,11,13,19,23,71}, x
        let F := ∏ x ∈ {3,11,13,19,23,71}, (x-1)
        ∃ x ∈ ({3,11,13,19,23,71} : Finset ℕ), ∃ i : Fin β, 4 ∣ i.val ∧
          (x=3 ∨ i.val%12=0 ∨ i.val%12=8 ∧ x%9≠7) ∧
          R*(3125-(x-1)) ≤ 3125*(R-2*F)*x*(i.val+1) ∧ x^i.val < 2^β) := by
  intro v
  have t := v 99 (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : ¬ _) t

lemma skip13_19_29_41 : ¬(
      ∀ β : ℕ, 20 ≤ β → (∑ x ∈ {3,11,13,19,29,41}, Nat.log 2 (x^10)) ≤ 300 →
        18*(∏ x ∈ {3,11,13,19,29,41}, (x-1))^2*(105*(β+1)+50)^6 < 2^β*(∏ x ∈ {3,11,13,19,29,41}, Nat.log 2 (x^10)) →
        let R := ∏ x ∈ {3,11,13,19,29,41}, x
        let F := ∏ x ∈ {3,11,13,19,29,41}, (x-1)
        ∃ x ∈ ({3,11,13,19,29,41} : Finset ℕ), ∃ i : Fin β, 4 ∣ i.val ∧
          (x=3 ∨ i.val%12=0 ∨ i.val%12=8 ∧ x%9≠7) ∧
          R*(3125-(x-1)) ≤ 3125*(R-2*F)*x*(i.val+1) ∧ x^i.val < 2^β) := by
  intro v
  have t := v 98 (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : ¬ _) t

lemma skip13_19_29_43 : ¬(
      ∀ β : ℕ, 20 ≤ β → (∑ x ∈ {3,11,13,19,29,43}, Nat.log 2 (x^10)) ≤ 300 →
        18*(∏ x ∈ {3,11,13,19,29,43}, (x-1))^2*(105*(β+1)+50)^6 < 2^β*(∏ x ∈ {3,11,13,19,29,43}, Nat.log 2 (x^10)) →
        let R := ∏ x ∈ {3,11,13,19,29,43}, x
        let F := ∏ x ∈ {3,11,13,19,29,43}, (x-1)
        ∃ x ∈ ({3,11,13,19,29,43} : Finset ℕ), ∃ i : Fin β, 4 ∣ i.val ∧
          (x=3 ∨ i.val%12=0 ∨ i.val%12=8 ∧ x%9≠7) ∧
          R*(3125-(x-1)) ≤ 3125*(R-2*F)*x*(i.val+1) ∧ x^i.val < 2^β) := by
  intro v
  have t := v 98 (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : ¬ _) t

lemma skip13_19_31_37 : ¬(
      ∀ β : ℕ, 20 ≤ β → (∑ x ∈ {3,11,13,19,31,37}, Nat.log 2 (x^10)) ≤ 300 →
        18*(∏ x ∈ {3,11,13,19,31,37}, (x-1))^2*(105*(β+1)+50)^6 < 2^β*(∏ x ∈ {3,11,13,19,31,37}, Nat.log 2 (x^10)) →
        let R := ∏ x ∈ {3,11,13,19,31,37}, x
        let F := ∏ x ∈ {3,11,13,19,31,37}, (x-1)
        ∃ x ∈ ({3,11,13,19,31,37} : Finset ℕ), ∃ i : Fin β, 4 ∣ i.val ∧
          (x=3 ∨ i.val%12=0 ∨ i.val%12=8 ∧ x%9≠7) ∧
          R*(3125-(x-1)) ≤ 3125*(R-2*F)*x*(i.val+1) ∧ x^i.val < 2^β) := by
  intro v
  have t := v 98 (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : ¬ _) t

lemma skip13_23_29_31 : ¬(
      ∀ β : ℕ, 20 ≤ β → (∑ x ∈ {3,11,13,23,29,31}, Nat.log 2 (x^10)) ≤ 300 →
        18*(∏ x ∈ {3,11,13,23,29,31}, (x-1))^2*(105*(β+1)+50)^6 < 2^β*(∏ x ∈ {3,11,13,23,29,31}, Nat.log 2 (x^10)) →
        let R := ∏ x ∈ {3,11,13,23,29,31}, x
        let F := ∏ x ∈ {3,11,13,23,29,31}, (x-1)
        ∃ x ∈ ({3,11,13,23,29,31} : Finset ℕ), ∃ i : Fin β, 4 ∣ i.val ∧
          (x=3 ∨ i.val%12=0 ∨ i.val%12=8 ∧ x%9≠7) ∧
          R*(3125-(x-1)) ≤ 3125*(R-2*F)*x*(i.val+1) ∧ x^i.val < 2^β) := by
  intro v
  have t := v 98 (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : ¬ _) t

-- The two smallest primes other than 3 are forced to be 11 and 13 if 5 and 7 are absent.
lemma gap {x a b : ℕ} (p : x.Prime) (lo : a ≤ x)
    (test : ∀ i : Fin (b-a), ¬Nat.Prime (a+i.val)) : b ≤ x := by
  by_contra! h
  have t := test ⟨x-a,by omega⟩
  simp only [Nat.add_sub_of_le lo] at t
  exact t p

lemma compare5 {a b c d t u v w y z : ℕ}
    (h : 4*(a-1)*(b-1)*(c-1)*(d-1)*(t-1) < 3*a*b*c*d*t)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (ua : u ≤ a) (vb : v ≤ b) (wc : w ≤ c) (yd : y ≤ d) (zt : z ≤ t) :
    4*(u-1)*(v-1)*(w-1)*(y-1)*(z-1)<3*u*v*w*y*z := by
  have g := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (ratio_step hu ua) (ratio_step hv vb)) (ratio_step hw wc)) (ratio_step hy yd))
    (ratio_step hz zt)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (a*b*c*d*t))
  have pos : 0 < u*v*w*y*z := by positivity
  linarith only [Nat.mul_lt_mul_of_pos_right h pos,Nat.mul_le_mul_left 4 g]

set_option maxHeartbeats 600000 in
lemma cap5 {a b c d t : ℕ}
    (h : 4*(a-1)*(b-1)*(c-1)*(d-1)*(t-1) < 3*a*b*c*d*t)
    (ha : 11 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d) (dt : d < t)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime) (pt : t.Prime) :
    a = 11 ∧ ((b=13 ∧ c=17 ∧ d=19) ∨ (b<19 ∧ c<29 ∧ 23≤d ∧ d<41 ∧ t<139)) := by
  have hb := gap (a:=12) (b:=13) pb (by omega) (by decide)
  have hc := gap (a:=14) (b:=17) pc (by omega) (by decide)
  have hd := gap (a:=18) (b:=19) pd (by omega) (by decide)
  have ht := gap (a:=20) (b:=23) pt (by omega) (by decide)
  have reject {u v w y z : ℕ} (u1 : 1≤u) (v1 : 1≤v) (w1 : 1≤w) (y1 : 1≤y) (z1 : 1≤z)
      (ua : u ≤ a) (vb : v ≤ b) (wc : w ≤ c) (yd : y ≤ d) (zt : z ≤ t)
      (bad : 3*u*v*w*y*z ≤ 4*(u-1)*(v-1)*(w-1)*(y-1)*(z-1)) : False :=
    (compare5 h u1 v1 w1 y1 z1 ua vb wc yd zt).not_ge bad
  have ea : a=11 := by
    by_contra x
    have a1 := gap (a:=12) (b:=13) pa (by omega) (by decide)
    have b1 := gap (a:=14) (b:=17) pb (by omega) (by decide)
    have c1 := gap (a:=18) (b:=19) pc (by omega) (by decide)
    have d1 := gap (a:=20) (b:=23) pd (by omega) (by decide)
    have t1 := gap (a:=24) (b:=29) pt (by omega) (by decide)
    exact reject (by decide) (by decide) (by decide) (by decide) (by decide)
      a1 b1 c1 d1 t1 (by decide)
  refine ⟨ea,?_⟩
  have ub : b<19 := by
    by_contra! b1
    have c1 := gap (a:=20) (b:=23) pc (by omega) (by decide)
    have d1 := gap (a:=24) (b:=29) pd (by omega) (by decide)
    have t1 := gap (a:=30) (b:=31) pt (by omega) (by decide)
    exact reject (by decide) (by decide) (by decide) (by decide) (by decide)
      ha b1 c1 d1 t1 (by decide)
  have uc : c<29 := by
    by_contra! c1
    have d1 := gap (a:=30) (b:=31) pd (by omega) (by decide)
    have t1 := gap (a:=32) (b:=37) pt (by omega) (by decide)
    exact reject (by decide) (by decide) (by decide) (by decide) (by decide)
      ha hb c1 d1 t1 (by decide)
  have ud : d<41 := by
    by_contra! d1
    have t1 := gap (a:=42) (b:=43) pt (by omega) (by decide)
    exact reject (by decide) (by decide) (by decide) (by decide) (by decide)
      ha hb hc d1 t1 (by decide)
  by_cases x : d=19
  · have c1 : c=17 := by
      by_contra w
      have := gap (a:=18) (b:=19) pc (by omega) (by decide)
      omega
    have b1 : b=13 := by
      by_contra w
      have := gap (a:=14) (b:=17) pb (by omega) (by decide)
      omega
    exact .inl ⟨b1,c1,x⟩
  have d1 := gap (a:=20) (b:=23) pd (by omega) (by decide)
  refine .inr ⟨ub,uc,d1,ud,?_⟩
  by_contra! t1
  exact reject (by decide) (by decide) (by decide) (by decide) (by decide)
    ha hb hc d1 t1 (by decide)

-- Apply the six-prime witness to eleven near-boundary supports.
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 512 in
lemma table5 {b c d t : ℕ} (ub : b<19) (uc : c<29) (hd : 23≤d) (ud : d<41) (ut : t<139)
    (h : 4*(11-1)*(b-1)*(c-1)*(d-1)*(t-1) < 3*11*b*c*d*t)
    (ab : 11<b) (bc : b<c) (cd : c<d) (dt : d<t)
    (pb : b.Prime) (pc : c.Prime) (pd : d.Prime) (pt : t.Prime)
    (pass : (
      ∀ β : ℕ, 20 ≤ β → (∑ x ∈ {3,11,b,c,d,t}, Nat.log 2 (x^10)) ≤ 300 →
        18*(∏ x ∈ {3,11,b,c,d,t}, (x-1))^2*(105*(β+1)+50)^6 < 2^β*(∏ x ∈ {3,11,b,c,d,t}, Nat.log 2 (x^10)) →
        let R := ∏ x ∈ {3,11,b,c,d,t}, x
        let F := ∏ x ∈ {3,11,b,c,d,t}, (x-1)
        ∃ x ∈ ({3,11,b,c,d,t} : Finset ℕ), ∃ i : Fin β, 4 ∣ i.val ∧
          (x=3 ∨ i.val%12=0 ∨ i.val%12=8 ∧ x%9≠7) ∧
          R*(3125-(x-1)) ≤ 3125*(R-2*F)*x*(i.val+1) ∧ x^i.val < 2^β)) :
    b=13 ∧ ((c=17 ∧ (d=19 ∨ d=23 ∧ t≤127 ∨ d=29 ∧ t≤53 ∨ d=31 ∧ t≤47)) ∨
      (c=19 ∧ (d=23 ∧ t≤67 ∨ d=29 ∧ t≤37))) := by
  have check : ∀ i : Fin 19, 11 < i.val → i.val.Prime →
      ∀ j : Fin 29, i.val < j.val → j.val.Prime →
      ∀ k : Fin 41, j.val < k.val → 23≤k.val → k.val.Prime →
      ∀ l : Fin 139, k.val < l.val → l.val.Prime →
      let b := i.val
      let c := j.val
      let d := k.val
      let t := l.val
      4*(11-1)*(b-1)*(c-1)*(d-1)*(t-1) < 3*11*b*c*d*t →
      (b=13 ∧ ((c=17 ∧ (d=19 ∨ d=23 ∧ t≤127 ∨ d=29 ∧ t≤53 ∨ d=31 ∧ t≤47)) ∨
      (c=19 ∧ (d=23 ∧ t≤67 ∨ d=29 ∧ t≤37)))) ∨
      (b=13 ∧ c=17 ∧ d=23 ∧ t=131) ∨
      (b=13 ∧ c=17 ∧ d=23 ∧ t=137) ∨
      (b=13 ∧ c=17 ∧ d=29 ∧ t=59) ∨
      (b=13 ∧ c=17 ∧ d=31 ∧ t=53) ∨
      (b=13 ∧ c=17 ∧ d=37 ∧ t=41) ∨
      (b=13 ∧ c=19 ∧ d=23 ∧ t=71) ∨
      (b=13 ∧ c=19 ∧ d=29 ∧ t=41) ∨
      (b=13 ∧ c=19 ∧ d=29 ∧ t=43) ∨
      (b=13 ∧ c=19 ∧ d=31 ∧ t=37) ∨
      (b=13 ∧ c=23 ∧ d=29 ∧ t=31) ∨
      (b=17 ∧ c=19 ∧ d=23 ∧ t=29) := by decide +kernel
  have v := check ⟨b,ub⟩ ab pb ⟨c,uc⟩ bc pc ⟨d,ud⟩ cd hd pd ⟨t,ut⟩ dt pt h
  dsimp only at v
  rcases v with good|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact good
  · exact (skip13_17_23_131 pass).elim
  · exact (skip13_17_23_137 pass).elim
  · exact (skip13_17_29_59 pass).elim
  · exact (skip13_17_31_53 pass).elim
  · exact (skip13_17_37_41 pass).elim
  · exact (skip13_19_23_71 pass).elim
  · exact (skip13_19_29_41 pass).elim
  · exact (skip13_19_29_43 pass).elim
  · exact (skip13_19_31_37 pass).elim
  · exact (skip13_23_29_31 pass).elim
  · exact (fail17 pass).elim

-- Complete list of supports in the absence of 5 and 7.
lemma list_six {s : Finset ℕ}
    (hc : s.card = 6) (h3 : 3 ∈ s) (h5 : 5 ∉ s) (h7 : 7 ∉ s)
    (pr : ∀ x ∈ s, Nat.Prime x ∧ Odd x)
    (phi : 2*(∏ x ∈ s, (x-1)) < (∏ x ∈ s, x))
    (pass : (
      ∀ β : ℕ, 20 ≤ β → (∑ x ∈ s, Nat.log 2 (x^10)) ≤ 300 →
        18*(∏ x ∈ s, (x-1))^2*(105*(β+1)+50)^6 < 2^β*(∏ x ∈ s, Nat.log 2 (x^10)) →
        let R := ∏ x ∈ s, x
        let F := ∏ x ∈ s, (x-1)
        ∃ x ∈ s, ∃ i : Fin β, 4 ∣ i.val ∧
          (x=3 ∨ i.val%12=0 ∨ i.val%12=8 ∧ x%9≠7) ∧
          R*(3125-(x-1)) ≤ 3125*(R-2*F)*x*(i.val+1) ∧ x^i.val < 2^β)) :
    ∃ c d t : ℕ, 13 < c ∧ c < d ∧ d < t ∧ s = {3,11,13,c,d,t} ∧
      ((c=17 ∧ (d=19 ∨ d=23 ∧ t≤127 ∨ d=29 ∧ t≤53 ∨ d=31 ∧ t≤47)) ∨
      (c=19 ∧ (d=23 ∧ t≤67 ∨ d=29 ∧ t≤37))) := by
  have ht : (s.erase 3).card = 5 := by rw [card_erase_of_mem h3,hc]
  obtain ⟨a,b,c,d,t,ab,bc,cd,dt,eq,f,g⟩ := ordered ht
  have full : s = {3,a,b,c,d,t} := by rw [← eq,insert_erase h3]
  have low : 11 ≤ a := by
    have mem : a ∈ s.erase 3 := by rw [eq];simp
    obtain ⟨ne,ha⟩ := mem_erase.mp mem
    by_contra! h
    have check : ∀ i : Fin 11, i.val.Prime → Odd i.val →
        i.val = 3 ∨ i.val = 5 ∨ i.val = 7 := by decide
    have l := check ⟨a,h⟩ (pr a ha).1 (pr a ha).2
    change a = 3 ∨ a = 5 ∨ a = 7 at l
    exact l.elim ne (fun q => q.elim (fun e => h5 (e ▸ ha)) (fun e => h7 (e ▸ ha)))
  have pa := (pr a (by rw [full];simp)).1
  have pb := (pr b (by rw [full];simp)).1
  have pc := (pr c (by rw [full];simp)).1
  have pd := (pr d (by rw [full];simp)).1
  have pt := (pr t (by rw [full];simp)).1
  have h : 4*(a-1)*(b-1)*(c-1)*(d-1)*(t-1) < 3*a*b*c*d*t := by
    rw [← insert_erase h3,prod_insert (notMem_erase _ _),prod_insert (notMem_erase _ _),
      f,g] at phi
    simpa only [Nat.mul_assoc,show (3:ℕ)-1=2 from rfl,show (4:ℕ)=2*2 from rfl] using phi
  obtain ⟨rfl,z⟩ := cap5 h low ab bc cd dt pa pb pc pd pt
  rw [full] at pass
  have lk : b=13 ∧ ((c=17 ∧ (d=19 ∨ d=23 ∧ t≤127 ∨ d=29 ∧ t≤53 ∨ d=31 ∧ t≤47)) ∨
      (c=19 ∧ (d=23 ∧ t≤67 ∨ d=29 ∧ t≤37))) := by
    rcases z with ⟨rfl,rfl,rfl⟩|⟨ub,uc,hd,ud,ut⟩
    · exact ⟨rfl,.inl ⟨rfl,.inl rfl⟩⟩
    exact table5 ub uc hd ud ut h ab bc cd dt pb pc pd pt pass
  obtain ⟨rfl,last⟩ := lk
  exact ⟨c,d,t,bc,cd,dt,full,last⟩

-- Monotone lower and upper estimates on both product terms.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a458312
-- Adapted from the exponent monotonicity lemmas in our four-prime case.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1cf2d8b12854c94ed6b5db97bb3a2bba89a6f38b/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.lean#L68-L101
lemma decrease {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    (∑ i ∈ range (e+1+1), p^i)*((e+1)*p^e) ≤ (∑ i ∈ range (e+1), p^i)*(((e+1)+1)*p^(e+1)) := by
  have b : (∑ i ∈ range (e+1+1), p^i) = p*(∑ i ∈ range (e+1), p^i) + 1 := by
    rw [sum_range_succ',mul_sum]
    simp only [pow_zero,pow_succ',add_comm]
  have low : e+1 ≤ (∑ i ∈ range (e+1), p^i) := by
    calc
      _ = ∑ _j ∈ range (e+1), 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nat.one_le_pow i p (by omega)
  have w := low.trans (Nat.le_mul_of_pos_left _ (show 0 < p by omega))
  rw [b,pow_succ p e]
  linarith only [Nat.mul_le_mul_right (p^e) w]

lemma monoG {p i a : ℕ} (hp : 3 ≤ p) (h : i ≤ a) :
    (∑ i ∈ range (a+1), p^i)*((i+1)*p^i) ≤ (∑ i ∈ range (i+1), p^i)*((a+1)*p^a) := by
  induction a, h using Nat.le_induction with
  | base => exact le_rfl
  | succ a h ih =>
    apply Nat.le_of_mul_le_mul_right _ (scale_pos hp a)
    linarith only [Nat.mul_le_mul_right (((i+1)*p^i)) (decrease hp a),
      Nat.mul_le_mul_right ((((a+1)+1)*p^(a+1))) ih]

lemma monoM {p i a : ℕ} (hp : 3 ≤ p) (h : i ≤ a) :
    (∑ i ∈ range (i+1), p^i*(i+1))*((a+1)*p^a) ≤ (∑ i ∈ range (a+1), p^i*(i+1))*((i+1)*p^i) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
  linarith only [monoG hp h,congrArg (fun y => y*((a+1)*p^a)) (telescoping hp i).2,
    congrArg (fun y => y*((i+1)*p^i)) (telescoping hp a).2]

lemma stack {d n d' n' x y z w : ℕ} (a : d*x ≤ n*y) (b : d'*z ≤ n'*w) :
    d*d'*(x*z) ≤ n*n'*(y*w) := by
  simpa only [mul_mul_mul_comm d x d' z,mul_mul_mul_comm n y n' w] using Nat.mul_le_mul a b

lemma pair_low {p e : ℕ} (hp : 3 ≤ p) (h : 8 ≤ e) :
    (9*p+8)*((e+1)*p^e) ≤ (∑ i ∈ range (e+1), p^i*(i+1))*(9*p) := by
  have two : p^7*8 + p^8*9 ≤ (∑ i ∈ range (8+1), p^i*(i+1)) := by
    rw [sum_range_succ,sum_range_succ]
    exact Nat.add_le_add_right (Nat.le_add_left _ _) _
  have j := Nat.mul_le_mul_right (9*p) two
  apply Nat.le_of_mul_le_mul_right _ (scale_pos hp 8)
  have k := Nat.mul_le_mul_right (9*p) (monoM hp h)
  linarith only [k,Nat.mul_le_mul_right ((e+1)*p^e) j]

lemma pair_high {w p e k : ℕ} (hp : w ≤ p) (hp' : 3 ≤ p) (h : k ≤ e+1) :
    (w-1)*(∑ i ∈ range (e+1), p^i*(i+1)) ≤ w*((e+1)*p^e) ∧
    (k*(w-1))*(∑ i ∈ range (e+1), p^i) ≤ w*((e+1)*p^e) := by
  have xy : (w-1)*p ≤ w*(p-1) := by
    rw [Nat.sub_mul,Nat.mul_sub]
    omega
  obtain ⟨gi,mi⟩ := telescoping hp' e
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
    linarith only [Nat.mul_le_mul_right (((e+1)*p^e)) xy,Nat.mul_le_mul_left (w-1)
      ((Nat.le_add_right _ _).trans_eq mi)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
  have t := Nat.mul_le_mul xy h
  linarith only [Nat.mul_le_mul_right (p^e) t,Nat.mul_le_mul_left (k*(w-1))
    ((Nat.le_add_right _ _).trans_eq gi)]

lemma product_high {s : Finset ℕ} (e : ℕ → ℕ) {w k : ℕ}
    (h : ∀ x ∈ s, w ≤ x ∧ 3 ≤ x ∧ k ≤ e x+1) :
    (w-1)^s.card*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1))) ≤ w^s.card*(∏ y ∈ s, (((e y)+1)*y^(e y))) ∧
    (k*(w-1))^s.card*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i)) ≤ w^s.card*(∏ y ∈ s, (((e y)+1)*y^(e y))) := by
  have v (x : ℕ) (hx : x ∈ s) :=
    pair_high (h x hx).1 (h x hx).2.1 (h x hx).2.2
  have hm : (∏ x ∈ s, (w-1)*(∑ i ∈ range (e x+1), x^i*(i+1))) ≤ ∏ x ∈ s, w*(((e x)+1)*x^(e x)) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun x hx => (v x hx).1
  have hg : (∏ x ∈ s, k*(w-1)*(∑ i ∈ range (e x+1), x^i)) ≤ ∏ x ∈ s, w*(((e x)+1)*x^(e x)) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun x hx => (v x hx).2
  simp only [prod_mul_distrib,prod_const] at hm hg
  rw [mul_pow]
  simpa only [prod_mul_distrib] using And.intro hm hg

-- Isolate the primes 3, 5 and 7 before estimating the rest of the product.
lemma omit_one {s : Finset ℕ} {e : ℕ → ℕ} (h : (∀ p ∈ s, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ e p ∧ 4 ∣ e p ∧
      (e p % 12 = 0 ∨ e p % 12 = 8 ∧ p % 9 ≠ 7))) {x : ℕ} (hx : x ∈ s) :
    (9*x+8)*(∏ y ∈ s, (((e y)+1)*y^(e y))) ≤ (∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1)))*(9*x) := by
  have rest : (∀ p ∈ (s.erase x), p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ e p ∧ 4 ∣ e p ∧
      (e p % 12 = 0 ∨ e p % 12 = 8 ∧ p % 9 ≠ 7)) := fun y hy => h y (mem_erase.mp hy).2
  have k := (products rest).2.2
  have v := pair_low (show 3 ≤ x by have := (h x hx).2.2.1; omega) (h x hx).2.2.2.1
  have j := Nat.mul_le_mul v k
  rw [← insert_erase hx,prod_insert (notMem_erase _ _),prod_insert (notMem_erase _ _)]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using j

lemma triple_low {s : Finset ℕ} {e : ℕ → ℕ} {x a b c u v w : ℕ}
    (h : (∀ p ∈ s, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ e p ∧ 4 ∣ e p ∧
      (e p % 12 = 0 ∨ e p % 12 = 8 ∧ p % 9 ≠ 7))) (hk : ((∑ i ∈ range (a+1), 3^i*(i+1))*(∑ i ∈ range (b+1), 5^i*(i+1))*(∑ i ∈ range (c+1), 7^i*(i+1))*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1))) +
      (∑ i ∈ range (a+1), 3^i)*(∑ i ∈ range (b+1), 5^i)*(∑ i ∈ range (c+1), 7^i)*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i)) =
      2*(((a+1)*3^a)*((b+1)*5^b)*((c+1)*7^c)*(∏ y ∈ s, (((e y)+1)*y^(e y)))))) (hx : x ∈ s)
    (ua : u ≤ a) (vb : v ≤ b) (wc : w ≤ c) :
    (∑ i ∈ range (u+1), 3^i*(i+1))*(∑ i ∈ range (v+1), 5^i*(i+1))*(∑ i ∈ range (w+1), 7^i*(i+1))*(9*x+8) <
    2*(((u+1)*3^u)*((v+1)*5^v)*((w+1)*7^w)*(9*x)) := by
  have pg (p : ℕ) (l : 3 ≤ p) (e : ℕ) : 0 < (∑ i ∈ range (e+1), p^i) := by
    rw [sum_range_succ]
    have : 0 < p := by omega
    positivity
  have g : 0 < (∑ i ∈ range (a+1), 3^i)*(∑ i ∈ range (b+1), 5^i)*(∑ i ∈ range (c+1), 7^i)*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i)) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pg 3 (by decide) a) (pg 5 (by decide) b))
      (pg 7 (by decide) c)) (products h).1
  have less : (∑ i ∈ range (a+1), 3^i*(i+1))*(∑ i ∈ range (b+1), 5^i*(i+1))*(∑ i ∈ range (c+1), 7^i*(i+1))*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1))) <
      2*(((a+1)*3^a)*((b+1)*5^b)*((c+1)*7^c)*(∏ y ∈ s, (((e y)+1)*y^(e y)))) := (Nat.lt_add_of_pos_right g).trans_eq hk
  have p := stack (stack (stack (monoM (by decide : 3≤3) ua)
    (monoM (by decide : 3≤5) vb)) (monoM (by decide : 3≤7) wc)) (omit_one h hx)
  have xp : 0 < x := (h x hx).1.pos
  have pp : 0 < ((u+1)*3^u)*((v+1)*5^v)*((w+1)*7^w)*(9*x) := Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (scale_pos (by decide) u) (scale_pos (by decide) v))
    (scale_pos (by decide) w)) (by omega)
  exact Nat.lt_of_mul_lt_mul_right (p.trans_lt
    ((Nat.mul_lt_mul_of_pos_right less pp).trans_eq (by ring)))

-- Lower bounds on every additional prime, independent of the number of primes.
lemma lower_for {M S x l : ℕ} (u : M*(9*x+8) < 2*(S*(9*x)))
    (bad : 2*(S*(9*(l-1))) ≤ M*(9*(l-1)+8)) : l ≤ x := by
  by_contra! h
  have w : M < 2*S := by
    by_contra! z
    linarith only [u,Nat.mul_le_mul_right (9*x) z,Nat.zero_le M]
  linarith only [u,bad,Nat.mul_le_mul_right (l-1-x) w.le,congrArg (fun y => y*M) (Nat.sub_add_cancel (show x≤l-1 by omega)),
    congrArg (fun y => y*S) (Nat.sub_add_cancel (show x≤l-1 by omega))]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 600000 in
lemma fourth_low {s : Finset ℕ} {e : ℕ → ℕ} {x a b c : ℕ}
    (h : (∀ p ∈ s, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ e p ∧ 4 ∣ e p ∧
      (e p % 12 = 0 ∨ e p % 12 = 8 ∧ p % 9 ≠ 7))) (hk : ((∑ i ∈ range (a+1), 3^i*(i+1))*(∑ i ∈ range (b+1), 5^i*(i+1))*(∑ i ∈ range (c+1), 7^i*(i+1))*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1))) +
      (∑ i ∈ range (a+1), 3^i)*(∑ i ∈ range (b+1), 5^i)*(∑ i ∈ range (c+1), 7^i)*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i)) =
      2*(((a+1)*3^a)*((b+1)*5^b)*((c+1)*7^c)*(∏ y ∈ s, (((e y)+1)*y^(e y)))))) (hx : x ∈ s)
    (ua : 4 ≤ a) (vb : 8 ≤ b) (wc : 12 ≤ c) :
    17 ≤ x ∧ (8 ≤ a → 103 ≤ x ∧ (24 ≤ c → 373 ≤ x) ∧ (36 ≤ c → 3889 ≤ x)) := by
  have px := (h x hx).1
  constructor
  · have l := lower_for (l:=16) (triple_low h hk hx ua vb wc) (by decide +kernel)
    exact gap px l (by decide +kernel)
  intro au
  refine ⟨lower_for (triple_low h hk hx au vb wc) (by decide +kernel),?_,?_⟩
  · intro cw
    exact gap (a:=370) (b:=373) px (lower_for (l:=370) (triple_low h hk hx au vb cw) (by decide +kernel))
      (by decide +kernel)
  intro cw
  exact gap (a:=3885) (b:=3889) px (lower_for (l:=3885) (triple_low h hk hx au vb cw) (by decide +kernel))
    (by decide +kernel)

-- Upper bound on the least additional prime by bounding both products.
lemma triple_high {s : Finset ℕ} {e : ℕ → ℕ} {a b c w : ℕ}
    (h : (∀ p ∈ s, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ e p ∧ 4 ∣ e p ∧
      (e p % 12 = 0 ∨ e p % 12 = 8 ∧ p % 9 ≠ 7))) (hk : ((∑ i ∈ range (a+1), 3^i*(i+1))*(∑ i ∈ range (b+1), 5^i*(i+1))*(∑ i ∈ range (c+1), 7^i*(i+1))*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1))) +
      (∑ i ∈ range (a+1), 3^i)*(∑ i ∈ range (b+1), 5^i)*(∑ i ∈ range (c+1), 7^i)*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i)) =
      2*(((a+1)*3^a)*((b+1)*5^b)*((c+1)*7^c)*(∏ y ∈ s, (((e y)+1)*y^(e y)))))) (l : ∀ x ∈ s, w ≤ x) :
    2*(((a+1)*3^a)*((b+1)*5^b)*((c+1)*7^c))*(9*(w-1))^s.card ≤
    ((∑ i ∈ range (a+1), 3^i*(i+1))*(∑ i ∈ range (b+1), 5^i*(i+1))*(∑ i ∈ range (c+1), 7^i*(i+1))*9^s.card +
      (∑ i ∈ range (a+1), 3^i)*(∑ i ∈ range (b+1), 5^i)*(∑ i ∈ range (c+1), 7^i))*w^s.card := by
  have hh (x : ℕ) (hx : x ∈ s) : w ≤ x ∧ 3 ≤ x ∧ 9 ≤ e x+1 := by
    obtain ⟨_,_,u,v,_⟩ := h x hx
    exact ⟨l x hx,by omega,by omega⟩
  have z : 0 < (∏ y ∈ s, (((e y)+1)*y^(e y))) := prod_pos fun x hx => scale_pos (hh x hx).2.1 _
  obtain ⟨t,u⟩ := product_high e hh
  rw [mul_pow] at u ⊢
  apply Nat.le_of_mul_le_mul_right _ z
  linarith only [congrArg (fun y => y*(9^s.card*(w-1)^s.card)) hk,
    Nat.mul_le_mul_left ((∑ i ∈ range (a+1), 3^i*(i+1))*(∑ i ∈ range (b+1), 5^i*(i+1))*(∑ i ∈ range (c+1), 7^i*(i+1))*9^s.card) t,
    Nat.mul_le_mul_left ((∑ i ∈ range (a+1), 3^i)*(∑ i ∈ range (b+1), 5^i)*(∑ i ∈ range (c+1), 7^i)) u]

lemma fixed_six {s : Finset ℕ} {e : ℕ → ℕ} {c : ℕ}
    (h : (∀ p ∈ s, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ e p ∧ 4 ∣ e p ∧
      (e p % 12 = 0 ∨ e p % 12 = 8 ∧ p % 9 ≠ 7))) (hc : s.card = 3) (hk : ((∑ i ∈ range (8+1), 3^i*(i+1))*(∑ i ∈ range (8+1), 5^i*(i+1))*(∑ i ∈ range (c+1), 7^i*(i+1))*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1))) +
      (∑ i ∈ range (8+1), 3^i)*(∑ i ∈ range (8+1), 5^i)*(∑ i ∈ range (c+1), 7^i)*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i)) =
      2*(((8+1)*3^8)*((8+1)*5^8)*((c+1)*7^c)*(∏ y ∈ s, (((e y)+1)*y^(e y))))))
    (pat : c=12 ∨ c=24 ∨ c=36) :
    ∃ x ∈ s, (c=12 ∧ x<349) ∨ (c=24 ∧ x<1250) ∨ (c=36 ∧ x<13141) := by
  by_contra! hno
  rcases pat with rfl|rfl|rfl
  · have t := triple_high (w:=349) h hk (by
      intro x hx
      specialize hno x hx
      omega)
    rw [hc] at t
    exact (by decide +kernel : ¬ _) t
  · have t := triple_high (w:=1250) h hk (by
      intro x hx
      specialize hno x hx
      omega)
    rw [hc] at t
    exact (by decide +kernel : ¬ _) t
  · have t := triple_high (w:=13141) h hk (by
      intro x hx
      specialize hno x hx
      omega)
    rw [hc] at t
    exact (by decide +kernel : ¬ _) t

-- Treat the case e(3)=4 uniformly in both of the next two exponents.
lemma free_six {s : Finset ℕ} {e : ℕ → ℕ} {b c : ℕ}
    (h : (∀ p ∈ s, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ e p ∧ 4 ∣ e p ∧
      (e p % 12 = 0 ∨ e p % 12 = 8 ∧ p % 9 ≠ 7))) (hc : s.card = 3) (hk : ((∑ i ∈ range (4+1), 3^i*(i+1))*(∑ i ∈ range (b+1), 5^i*(i+1))*(∑ i ∈ range (c+1), 7^i*(i+1))*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1))) +
      (∑ i ∈ range (4+1), 3^i)*(∑ i ∈ range (b+1), 5^i)*(∑ i ∈ range (c+1), 7^i)*(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i)) =
      2*(((4+1)*3^4)*((b+1)*5^b)*((c+1)*7^c)*(∏ y ∈ s, (((e y)+1)*y^(e y)))))) (hb : 8 ≤ b) (h7 : 12 ≤ c) :
    ∃ x ∈ s, x < 197 := by
  by_contra! hno
  have hh (x : ℕ) (hx : x ∈ s) : 197 ≤ x ∧ 3 ≤ x ∧ 9 ≤ e x+1 := by
    obtain ⟨_,_,u,v,_⟩ := h x hx
    exact ⟨hno x hx,by omega,by omega⟩
  have z : 0 < ((b+1)*5^b)*((c+1)*7^c)*(∏ y ∈ s, (((e y)+1)*y^(e y))) := Nat.mul_pos
    (Nat.mul_pos (scale_pos (by decide) _) (scale_pos (by decide) _))
    (prod_pos fun x hx => scale_pos (hh x hx).2.1 _)
  obtain ⟨t,u⟩ := product_high e hh
  rw [hc] at t u
  obtain ⟨x5,y5⟩ := pair_high (p:=5) (k:=9) (e:=b) le_rfl (by decide) (by omega)
  obtain ⟨x7,y7⟩ := pair_high (p:=7) (k:=9) (e:=c) le_rfl (by decide) (by omega)
  have f := stack (stack x5 x7) t
  have g := stack (stack y5 y7) u
  have red : (∑ i ∈ range (4+1), 3^i*(i+1)) = 547 := by decide
  have geo : (∑ i ∈ range (4+1), 3^i) = 121 := by decide
  have sc : ((4+1)*3^4) = 405 := by decide
  rw [red,geo,sc] at hk
  norm_num only [Nat.reduceSub,Nat.reducePow,Nat.reduceMul] at f g
  linarith only [hk,f,g,z]

-- Restrictions when 3, 5 and 7 all occur, with no upper bound on the number of primes.
lemma erase_three {s : Finset ℕ} (e : ℕ → ℕ)
    (pr : ∀ x ∈ s, Nat.Prime x ∧ Odd x ∧ 0 < e x ∧ 4 ∣ e x)
    (md : ∀ x ∈ s, x ≠ 3 → e x%12=0 ∨ e x%12=8 ∧ x%9≠7)
    (h3 : 3 ∈ s) (eq : (∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1))) + (∏ y ∈ s, (∑ i ∈ range (e y+1), y^i)) = 2*(∏ y ∈ s, (((e y)+1)*y^(e y)))) :
    (∀ p ∈ (s.erase 3), p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ e p ∧ 4 ∣ e p ∧
      (e p % 12 = 0 ∨ e p % 12 = 8 ∧ p % 9 ≠ 7)) ∧ ((∏ y ∈ (s.erase 3), (∑ i ∈ range (e y+1), y^i*(i+1)))*(∑ i ∈ range (e 3+1), 3^i*(i+1))+(∏ y ∈ (s.erase 3), (∑ i ∈ range (e y+1), y^i))*(∑ i ∈ range (e 3+1), 3^i)=
      2*((∏ y ∈ (s.erase 3), (((e y)+1)*y^(e y)))*(((e 3)+1)*3^(e 3)))) := by
  constructor
  · intro x hx
    obtain ⟨nx,hx'⟩ := mem_erase.mp hx
    obtain ⟨p,o,pe,fe⟩ := pr x hx'
    have m := md x hx' nx
    refine ⟨p,o,?_,by omega,fe,m⟩
    obtain ⟨i,rfl⟩ := o
    have := p.two_le
    omega
  rw [← insert_erase h3,prod_insert (notMem_erase _ _),prod_insert (notMem_erase _ _),
    prod_insert (notMem_erase _ _)] at eq
  simpa only [mul_comm,mul_left_comm,mul_assoc] using eq

lemma erase_both {s : Finset ℕ} {e : ℕ → ℕ} {a : ℕ}
    (h : (∀ p ∈ s, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ e p ∧ 4 ∣ e p ∧
      (e p % 12 = 0 ∨ e p % 12 = 8 ∧ p % 9 ≠ 7))) (hk : ((∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1)))*(∑ i ∈ range (a+1), 3^i*(i+1))+(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i))*(∑ i ∈ range (a+1), 3^i)=
      2*((∏ y ∈ s, (((e y)+1)*y^(e y)))*((a+1)*3^a)))) (h5 : 5 ∈ s) (h7 : 7 ∈ s) :
    let t := (s.erase 5).erase 7
    (∀ p ∈ t, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ e p ∧ 4 ∣ e p ∧
      (e p % 12 = 0 ∨ e p % 12 = 8 ∧ p % 9 ≠ 7)) ∧ t.card = s.card-2 ∧ ((∑ i ∈ range (a+1), 3^i*(i+1))*(∑ i ∈ range (e 5+1), 5^i*(i+1))*(∑ i ∈ range (e 7+1), 7^i*(i+1))*(∏ y ∈ t, (∑ i ∈ range (e y+1), y^i*(i+1))) +
      (∑ i ∈ range (a+1), 3^i)*(∑ i ∈ range (e 5+1), 5^i)*(∑ i ∈ range (e 7+1), 7^i)*(∏ y ∈ t, (∑ i ∈ range (e y+1), y^i)) =
      2*(((a+1)*3^a)*(((e 5)+1)*5^(e 5))*(((e 7)+1)*7^(e 7))*(∏ y ∈ t, (((e y)+1)*y^(e y))))) := by
  intro t
  have v : 7 ∈ s.erase 5 := mem_erase.mpr ⟨by decide,h7⟩
  refine ⟨fun x hx => h _ (mem_erase.mp (mem_erase.mp hx).2).2,?_,?_⟩
  · unfold t
    rw [card_erase_of_mem v,card_erase_of_mem h5,Nat.sub_sub]
  have z : insert 5 (insert 7 t) = s := by unfold t;rw [insert_erase v,insert_erase h5]
  have q : 5 ∉ insert 7 t := by unfold t;simp
  have r : 7 ∉ t := notMem_erase _ _
  rw [← z,prod_insert q,prod_insert q,prod_insert q,prod_insert r,prod_insert r,
    prod_insert r] at hk
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hk

-- Combine estimates on the least prime outside 3, 5 and 7.
lemma triple_bounds {s : Finset ℕ} {e : ℕ → ℕ} {a : ℕ}
    (h : (∀ p ∈ s, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ e p ∧ 4 ∣ e p ∧
      (e p % 12 = 0 ∨ e p % 12 = 8 ∧ p % 9 ≠ 7))) (hk : ((∏ y ∈ s, (∑ i ∈ range (e y+1), y^i*(i+1)))*(∑ i ∈ range (a+1), 3^i*(i+1))+(∏ y ∈ s, (∑ i ∈ range (e y+1), y^i))*(∑ i ∈ range (a+1), 3^i)=
      2*((∏ y ∈ s, (((e y)+1)*y^(e y)))*((a+1)*3^a)))) (h5 : 5 ∈ s) (h7 : 7 ∈ s)
    (pat : a=4 ∨ a=8 ∧ e 5=8 ∧ (e 7=12 ∨ e 7=24 ∨ e 7=36)) :
    let t := (s.erase 5).erase 7
    (∀ x ∈ t, 17 ≤ x ∧ (8 ≤ a → 103 ≤ x ∧ (24 ≤ e 7 → 373 ≤ x) ∧ (36 ≤ e 7 → 3889 ≤ x))) ∧
    (s.card=5 → ∃ x ∈ t, (a=4 ∧ x<197) ∨ (a=8 ∧
      ((e 7=12 ∧ x<349) ∨ (e 7=24 ∧ x<1250) ∨ (e 7=36 ∧ x<13141)))) := by
  intro t
  obtain ⟨v,k,f⟩ := erase_both h hk h5 h7
  have b := (h 5 h5).2.2.2.1
  obtain ⟨_,_,_,lo,_,mod⟩ := h 7 h7
  have c : 12 ≤ e 7 := by omega
  refine ⟨fun x hx => fourth_low v f hx (by omega) b c,?_⟩
  intro cs
  have card : t.card = 3 := by rw [show t.card = s.card-2 from k,cs]
  rcases pat with rfl|⟨rfl,j,p⟩
  · obtain ⟨x,hx,l⟩ := free_six v card f b c
    exact ⟨x,hx,.inl ⟨rfl,l⟩⟩
  rw [j] at f
  obtain ⟨x,hx,l⟩ := fixed_six v card f p
  exact ⟨x,hx,.inr ⟨rfl,l⟩⟩

-- One of 5 and 7 present. Bound the third and fourth primes simultaneously.
lemma later_bound {a b c d t u v w y z r : ℕ}
    (h : 4*(a-1)*(b-1)*(c-1)*(d-1)*(t-1) < 3*a*b*c*d*t)
    (cd : c < d) (dt : d < t) (pc : c.Prime) (pd : d.Prime) (pt : t.Prime)
    (lo : 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧ 1 ≤ y ∧ 1 ≤ z)
    (ua : u ≤ a) (vb : v ≤ b)
    (c0 : ∀ i : Fin (w-(r+1)), ¬Nat.Prime (r+1+i.val))
    (d0 : ∀ i : Fin (y-(w+1)), ¬Nat.Prime (w+1+i.val))
    (t0 : ∀ i : Fin (z-(y+1)), ¬Nat.Prime (y+1+i.val))
    (bad : 3*u*v*w*y*z ≤ 4*(u-1)*(v-1)*(w-1)*(y-1)*(z-1)) :
    c ≤ r := by
  by_contra! hcr
  have wc := gap pc (show r+1 ≤ c by omega) c0
  have yd := gap pd (show w+1 ≤ d by omega) d0
  have zt := gap pt (show y+1 ≤ t by omega) t0
  obtain ⟨hu,hv,hw,hy,hz⟩ := lo
  exact (compare5 h hu hv hw hy hz ua vb wc yd zt).not_ge bad

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
lemma pair_box {a b c d t : ℕ}
    (h : 4*(a-1)*(b-1)*(c-1)*(d-1)*(t-1) < 3*a*b*c*d*t)
    (a0 : a=5 ∨ a=7) (b0 : 11 ≤ b) (bc : b<c) (cd : c<d) (dt : d<t)
    (pb : b.Prime) (pc : c.Prime) (pd : d.Prime) (pt : t.Prime) :
    (a=5 ∧ b≤53 ∧
        (17≤b → c≤757) ∧ (19≤b → c≤281) ∧ (23≤b → c≤139) ∧ (29≤b → c≤97) ∧ (31≤b → c≤83) ∧
        (37≤b → c≤73) ∧ (41≤b → c≤71) ∧ (43≤b → c≤67) ∧ (47≤b → c≤61)) ∨
      (a=7 ∧ b≤23 ∧ c≤73 ∧
        (13≤b → c≤47) ∧ (17≤b → c≤37) ∧ (19≤b → c≤31) ∧ (23≤b → c≤29)) := by
  rcases a0 with rfl|rfl
  · have bound : b ≤ 53 := by
      by_contra! bl
      have l := gap (a:=54) (b:=59) pb (by omega) (by decide +kernel)
      have m := later_bound (u:=5) (v:=59) (w:=61) (y:=67) (z:=71) (r:=59)
          h cd dt pc pd pt (by decide) le_rfl l
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      omega
    refine .inl ⟨rfl,bound,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro l
      exact later_bound (u:=5) (v:=17) (w:=761) (y:=769) (z:=773) (r:=757)
        h cd dt pc pd pt (by decide) le_rfl l
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      exact later_bound (u:=5) (v:=19) (w:=283) (y:=293) (z:=307) (r:=281)
        h cd dt pc pd pt (by decide) le_rfl l
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      exact later_bound (u:=5) (v:=23) (w:=149) (y:=151) (z:=157) (r:=139)
        h cd dt pc pd pt (by decide) le_rfl l
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      exact later_bound (u:=5) (v:=29) (w:=101) (y:=103) (z:=107) (r:=97)
        h cd dt pc pd pt (by decide) le_rfl l
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      exact later_bound (u:=5) (v:=31) (w:=89) (y:=97) (z:=101) (r:=83)
        h cd dt pc pd pt (by decide) le_rfl l
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      exact later_bound (u:=5) (v:=37) (w:=79) (y:=83) (z:=89) (r:=73)
        h cd dt pc pd pt (by decide) le_rfl l
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      exact later_bound (u:=5) (v:=41) (w:=73) (y:=79) (z:=83) (r:=71)
        h cd dt pc pd pt (by decide) le_rfl l
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      exact later_bound (u:=5) (v:=43) (w:=71) (y:=73) (z:=79) (r:=67)
        h cd dt pc pd pt (by decide) le_rfl l
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      exact later_bound (u:=5) (v:=47) (w:=67) (y:=71) (z:=73) (r:=61)
        h cd dt pc pd pt (by decide) le_rfl l
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have bound : b ≤ 23 := by
      by_contra! bl
      have l := gap (a:=24) (b:=29) pb (by omega) (by decide +kernel)
      have m := later_bound (u:=7) (v:=29) (w:=31) (y:=37) (z:=41) (r:=29)
          h cd dt pc pd pt (by decide) le_rfl l
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      omega
    refine .inr ⟨rfl,bound,?_,?_,?_,?_,?_⟩
    · exact later_bound (u:=7) (v:=11) (w:=79) (y:=83) (z:=89) (r:=73)
        h cd dt pc pd pt (by decide) le_rfl b0
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      exact later_bound (u:=7) (v:=13) (w:=53) (y:=59) (z:=61) (r:=47)
        h cd dt pc pd pt (by decide) le_rfl l
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      exact later_bound (u:=7) (v:=17) (w:=41) (y:=43) (z:=47) (r:=37)
        h cd dt pc pd pt (by decide) le_rfl l
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      exact later_bound (u:=7) (v:=19) (w:=37) (y:=41) (z:=43) (r:=31)
        h cd dt pc pd pt (by decide) le_rfl l
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro l
      exact later_bound (u:=7) (v:=23) (w:=31) (y:=37) (z:=41) (r:=29)
        h cd dt pc pd pt (by decide) le_rfl l
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- One of 5 and 7 present. Recover an ordered list for the residual test.
lemma single_list {s : Finset ℕ}
    (hc : s.card = 5) (one : (5 ∈ s ∧ 7 ∉ s) ∨ (7 ∈ s ∧ 5 ∉ s))
    (pr : ∀ x ∈ s, Nat.Prime x ∧ 5 ≤ x)
    (phi : 4*(∏ x ∈ s, (x-1)) < 3*(∏ x ∈ s, x)) :
    ∃ a b c d t : ℕ, 11 ≤ b ∧ b<c ∧ c<d ∧ d<t ∧ s = {a,b,c,d,t} ∧
      ((a=5 ∧ b≤53 ∧
        (17≤b → c≤757) ∧ (19≤b → c≤281) ∧ (23≤b → c≤139) ∧ (29≤b → c≤97) ∧ (31≤b → c≤83) ∧
        (37≤b → c≤73) ∧ (41≤b → c≤71) ∧ (43≤b → c≤67) ∧ (47≤b → c≤61)) ∨
      (a=7 ∧ b≤23 ∧ c≤73 ∧
        (13≤b → c≤47) ∧ (17≤b → c≤37) ∧ (19≤b → c≤31) ∧ (23≤b → c≤29))) := by
  obtain ⟨a,b,c,d,t,ab,bc,cd,dt,full,f,g⟩ := ordered hc
  obtain ⟨pa,la⟩ := pr a (by rw [full];simp)
  obtain ⟨pb,lb⟩ := pr b (by rw [full];simp)
  have pc := (pr c (by rw [full];simp)).1
  have pd := (pr d (by rw [full];simp)).1
  have pt := (pr t (by rw [full];simp)).1
  have list (x : ℕ) (p : x.Prime) (l : 5 ≤ x) : x=5 ∨ x=7 ∨ 11≤x := by
    by_cases h : 11 ≤ x
    · exact .inr (.inr h)
    have check : ∀ i : Fin 11, i.val.Prime → 5 ≤ i.val → i.val=5 ∨ i.val=7 := by decide
    have v := check ⟨x,by omega⟩ p l
    exact v.elim (fun q => .inl q) (fun q => .inr (.inl q))
  have va := list a pa la
  have vb := list b pb lb
  rw [full] at one
  simp only [mem_insert,mem_singleton] at one
  have hz : (a=5 ∨ a=7) ∧ 11 ≤ b := by omega
  rw [f,g] at phi
  simp only [← mul_assoc] at phi
  exact ⟨a,b,c,d,t,hz.2,bc,cd,dt,full,pair_box phi hz.1 hz.2 bc cd dt pb pc pd pt⟩

def H1 : Prop := ∀ (t : Finset ℕ) (u : ℕ → ℕ),
  t.card = 5 → 5 ∉ t → 7 ∉ t →
  (∃ c d q : ℕ, 13 < c ∧ c < d ∧ d < q ∧ insert 3 t = {3,11,13,c,d,q} ∧
      ((c=17 ∧ (d=19 ∨ d=23 ∧ q≤127 ∨ d=29 ∧ q≤53 ∨ d=31 ∧ q≤47)) ∨
      (c=19 ∧ (d=23 ∧ q≤67 ∨ d=29 ∧ q≤37)))) →
  (∀ p ∈ t, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ u p ∧ 4 ∣ u p ∧
    (u p % 12 = 0 ∨ u p % 12 = 8 ∧ p % 9 ≠ 7)) →
  let X := ∏ p ∈ t, ∑ i ∈ range (u p+1), p^i*(i+1)
  let Y := ∏ p ∈ t, ∑ i ∈ range (u p+1), p^i
  let Z := ∏ p ∈ t, (u p+1)*p^u p
  let L := X-2*Y
  let D := 3*X-4*Z
  let a := 3*L/(2*D)-1
  let s := insert 3 t
  let e := fun x => if x=3 then a else u x
  2*Y < X → 4*Z < 3*X → 0 < a → 4 ∣ a → 3^a ∣ L →
  (5 ∈ t → 7 ∈ t → a=4 ∨ a=8 ∧ u 5=8 ∧ (u 7=12 ∨ u 7=24 ∨ u 7=36)) →
  (5 ∈ t → 7 ∈ t →
    let v := (t.erase 5).erase 7
    (∀ x ∈ v, 17 ≤ x ∧ (8 ≤ a → 103 ≤ x ∧ (24 ≤ u 7 → 373 ≤ x) ∧ (36 ≤ u 7 → 3889 ≤ x))) ∧
    (t.card=5 → ∃ x ∈ v, (a=4 ∧ x<197) ∨ (a=8 ∧
      ((u 7=12 ∧ x<349) ∨ (u 7=24 ∧ x<1250) ∨ (u 7=36 ∧ x<13141))))) →
  Odd (s.filter fun p => e p % 12 = 8 ∧
    (p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 5 ∨ p % 9 = 8)).card →
  (∏ p ∈ s, (e p/2+1))%8 = 1 →
  let d := s.card*(6^s.card-1)
  let r := ∏ p ∈ s, p
  let f := ∏ p ∈ s, (p-1)
  let n := ∏ p ∈ s, p^e p
  let k := 3*s.card*(∏ p ∈ s, (e p+1))*f^2
  let c := 5^(s.card-1)
  2*f < r →
  n < 3^(2*(Nat.log 3 (3*d)+1)*d) →
  n ≤ k^(2^s.card-1) →
  (∃ p ∈ s, p^e p ≤ k) →
  (∀ p ∈ s, r*(c-(p-1)) ≤ c*(r-2*f)*p*(e p+1)) →
  (∀ t : ℕ, (∃ p ∈ s, t ≤ p^e p) →
    t ≤ 3*s.card*(∏ p ∈ s, if t ≤ p then e p+1
        else if t ≤ p^e p then (e p+1)*(p-1)^2 else (e p+1)*p^e p)) →
  (3*L%(2*D))*3^a ≠ L

def H2 : Prop := ∀ (t : Finset ℕ) (u : ℕ → ℕ),
  t.card = 5 → 5 ∈ t → 7 ∈ t →
  (∀ p ∈ t, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ u p ∧ 4 ∣ u p ∧
    (u p % 12 = 0 ∨ u p % 12 = 8 ∧ p % 9 ≠ 7)) →
  let X := ∏ p ∈ t, ∑ i ∈ range (u p+1), p^i*(i+1)
  let Y := ∏ p ∈ t, ∑ i ∈ range (u p+1), p^i
  let Z := ∏ p ∈ t, (u p+1)*p^u p
  let L := X-2*Y
  let D := 3*X-4*Z
  let a := 3*L/(2*D)-1
  let s := insert 3 t
  let e := fun x => if x=3 then a else u x
  2*Y < X → 4*Z < 3*X → 0 < a → 4 ∣ a → 3^a ∣ L →
  (5 ∈ t → 7 ∈ t → a=4 ∨ a=8 ∧ u 5=8 ∧ (u 7=12 ∨ u 7=24 ∨ u 7=36)) →
  (5 ∈ t → 7 ∈ t →
    let v := (t.erase 5).erase 7
    (∀ x ∈ v, 17 ≤ x ∧ (8 ≤ a → 103 ≤ x ∧ (24 ≤ u 7 → 373 ≤ x) ∧ (36 ≤ u 7 → 3889 ≤ x))) ∧
    (t.card=5 → ∃ x ∈ v, (a=4 ∧ x<197) ∨ (a=8 ∧
      ((u 7=12 ∧ x<349) ∨ (u 7=24 ∧ x<1250) ∨ (u 7=36 ∧ x<13141))))) →
  Odd (s.filter fun p => e p % 12 = 8 ∧
    (p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 5 ∨ p % 9 = 8)).card →
  (∏ p ∈ s, (e p/2+1))%8 = 1 →
  let d := s.card*(6^s.card-1)
  let r := ∏ p ∈ s, p
  let f := ∏ p ∈ s, (p-1)
  let n := ∏ p ∈ s, p^e p
  let k := 3*s.card*(∏ p ∈ s, (e p+1))*f^2
  let c := 5^(s.card-1)
  2*f < r →
  n < 3^(2*(Nat.log 3 (3*d)+1)*d) →
  n ≤ k^(2^s.card-1) →
  (∃ p ∈ s, p^e p ≤ k) →
  (∀ p ∈ s, r*(c-(p-1)) ≤ c*(r-2*f)*p*(e p+1)) →
  (∀ t : ℕ, (∃ p ∈ s, t ≤ p^e p) →
    t ≤ 3*s.card*(∏ p ∈ s, if t ≤ p then e p+1
        else if t ≤ p^e p then (e p+1)*(p-1)^2 else (e p+1)*p^e p)) →
  (3*L%(2*D))*3^a ≠ L

def H3 : Prop := ∀ (t : Finset ℕ) (u : ℕ → ℕ),
  t.card = 5 → ((5 ∈ t ∧ 7 ∉ t) ∨ (7 ∈ t ∧ 5 ∉ t)) →
  (∃ a b c d q : ℕ, 11 ≤ b ∧ b<c ∧ c<d ∧ d<q ∧ t = {a,b,c,d,q} ∧
      ((a=5 ∧ b≤53 ∧
        (17≤b → c≤757) ∧ (19≤b → c≤281) ∧ (23≤b → c≤139) ∧ (29≤b → c≤97) ∧ (31≤b → c≤83) ∧
        (37≤b → c≤73) ∧ (41≤b → c≤71) ∧ (43≤b → c≤67) ∧ (47≤b → c≤61)) ∨
      (a=7 ∧ b≤23 ∧ c≤73 ∧
        (13≤b → c≤47) ∧ (17≤b → c≤37) ∧ (19≤b → c≤31) ∧ (23≤b → c≤29)))) →
  (∀ p ∈ t, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ u p ∧ 4 ∣ u p ∧
    (u p % 12 = 0 ∨ u p % 12 = 8 ∧ p % 9 ≠ 7)) →
  let X := ∏ p ∈ t, ∑ i ∈ range (u p+1), p^i*(i+1)
  let Y := ∏ p ∈ t, ∑ i ∈ range (u p+1), p^i
  let Z := ∏ p ∈ t, (u p+1)*p^u p
  let L := X-2*Y
  let D := 3*X-4*Z
  let a := 3*L/(2*D)-1
  let s := insert 3 t
  let e := fun x => if x=3 then a else u x
  2*Y < X → 4*Z < 3*X → 0 < a → 4 ∣ a → 3^a ∣ L →
  (5 ∈ t → 7 ∈ t → a=4 ∨ a=8 ∧ u 5=8 ∧ (u 7=12 ∨ u 7=24 ∨ u 7=36)) →
  (5 ∈ t → 7 ∈ t →
    let v := (t.erase 5).erase 7
    (∀ x ∈ v, 17 ≤ x ∧ (8 ≤ a → 103 ≤ x ∧ (24 ≤ u 7 → 373 ≤ x) ∧ (36 ≤ u 7 → 3889 ≤ x))) ∧
    (t.card=5 → ∃ x ∈ v, (a=4 ∧ x<197) ∨ (a=8 ∧
      ((u 7=12 ∧ x<349) ∨ (u 7=24 ∧ x<1250) ∨ (u 7=36 ∧ x<13141))))) →
  Odd (s.filter fun p => e p % 12 = 8 ∧
    (p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 5 ∨ p % 9 = 8)).card →
  (∏ p ∈ s, (e p/2+1))%8 = 1 →
  let d := s.card*(6^s.card-1)
  let r := ∏ p ∈ s, p
  let f := ∏ p ∈ s, (p-1)
  let n := ∏ p ∈ s, p^e p
  let k := 3*s.card*(∏ p ∈ s, (e p+1))*f^2
  let c := 5^(s.card-1)
  2*f < r →
  n < 3^(2*(Nat.log 3 (3*d)+1)*d) →
  n ≤ k^(2^s.card-1) →
  (∃ p ∈ s, p^e p ≤ k) →
  (∀ p ∈ s, r*(c-(p-1)) ≤ c*(r-2*f)*p*(e p+1)) →
  (∀ t : ℕ, (∃ p ∈ s, t ≤ p^e p) →
    t ≤ 3*s.card*(∏ p ∈ s, if t ≤ p then e p+1
        else if t ≤ p^e p then (e p+1)*(p-1)^2 else (e p+1)*p^e p)) →
  (3*L%(2*D))*3^a ≠ L

def H4 : Prop := ∀ (t : Finset ℕ) (u : ℕ → ℕ),
  6 ≤ t.card →
  (∀ p ∈ t, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ u p ∧ 4 ∣ u p ∧
    (u p % 12 = 0 ∨ u p % 12 = 8 ∧ p % 9 ≠ 7)) →
  let X := ∏ p ∈ t, ∑ i ∈ range (u p+1), p^i*(i+1)
  let Y := ∏ p ∈ t, ∑ i ∈ range (u p+1), p^i
  let Z := ∏ p ∈ t, (u p+1)*p^u p
  let L := X-2*Y
  let D := 3*X-4*Z
  let a := 3*L/(2*D)-1
  let s := insert 3 t
  let e := fun x => if x=3 then a else u x
  2*Y < X → 4*Z < 3*X → 0 < a → 4 ∣ a → 3^a ∣ L →
  (5 ∈ t → 7 ∈ t → a=4 ∨ a=8 ∧ u 5=8 ∧ (u 7=12 ∨ u 7=24 ∨ u 7=36)) →
  (5 ∈ t → 7 ∈ t →
    let v := (t.erase 5).erase 7
    (∀ x ∈ v, 17 ≤ x ∧ (8 ≤ a → 103 ≤ x ∧ (24 ≤ u 7 → 373 ≤ x) ∧ (36 ≤ u 7 → 3889 ≤ x))) ∧
    (t.card=5 → ∃ x ∈ v, (a=4 ∧ x<197) ∨ (a=8 ∧
      ((u 7=12 ∧ x<349) ∨ (u 7=24 ∧ x<1250) ∨ (u 7=36 ∧ x<13141))))) →
  Odd (s.filter fun p => e p % 12 = 8 ∧
    (p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 5 ∨ p % 9 = 8)).card →
  (∏ p ∈ s, (e p/2+1))%8 = 1 →
  let d := s.card*(6^s.card-1)
  let r := ∏ p ∈ s, p
  let f := ∏ p ∈ s, (p-1)
  let n := ∏ p ∈ s, p^e p
  let k := 3*s.card*(∏ p ∈ s, (e p+1))*f^2
  let c := 5^(s.card-1)
  2*f < r →
  n < 3^(2*(Nat.log 3 (3*d)+1)*d) →
  n ≤ k^(2^s.card-1) →
  (∃ p ∈ s, p^e p ≤ k) →
  (∀ p ∈ s, r*(c-(p-1)) ≤ c*(r-2*f)*p*(e p+1)) →
  (∀ t : ℕ, (∃ p ∈ s, t ≤ p^e p) →
    t ≤ 3*s.card*(∏ p ∈ s, if t ≤ p then e p+1
        else if t ≤ p^e p then (e p+1)*(p-1)^2 else (e p+1)*p^e p)) →
  (3*L%(2*D))*3^a ≠ L

set_option maxHeartbeats 3200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1.H4 := by
  intro h₁ h₂ h₃ h₄ s u hc h3 pat pr md par eight d r f n k c phi hi bd wit cost th eq
  let t := s.erase 3
  have full : insert 3 t = s := insert_erase h3
  have ct : t.card = s.card-1 := card_erase_of_mem h3
  obtain ⟨v,hk⟩ := erase_three u pr md h3 eq
  have main_test :
    (∀ p ∈ t, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 8 ≤ u p ∧ 4 ∣ u p ∧
      (u p % 12 = 0 ∨ u p % 12 = 8 ∧ p % 9 ≠ 7)) →
    let X := ∏ p ∈ t, ∑ i ∈ range (u p+1), p^i*(i+1)
    let Y := ∏ p ∈ t, ∑ i ∈ range (u p+1), p^i
    let Z := ∏ p ∈ t, (u p+1)*p^u p
    let L := X-2*Y
    let D := 3*X-4*Z
    let a := 3*L/(2*D)-1
    let s := insert 3 t
    let e := fun x => if x=3 then a else u x
    2*Y < X → 4*Z < 3*X → 0 < a → 4 ∣ a → 3^a ∣ L →
    (5 ∈ t → 7 ∈ t → a=4 ∨ a=8 ∧ u 5=8 ∧ (u 7=12 ∨ u 7=24 ∨ u 7=36)) →
    (5 ∈ t → 7 ∈ t →
      let v := (t.erase 5).erase 7
      (∀ x ∈ v, 17 ≤ x ∧ (8 ≤ a → 103 ≤ x ∧ (24 ≤ u 7 → 373 ≤ x) ∧ (36 ≤ u 7 → 3889 ≤ x))) ∧
      (t.card=5 → ∃ x ∈ v, (a=4 ∧ x<197) ∨ (a=8 ∧
        ((u 7=12 ∧ x<349) ∨ (u 7=24 ∧ x<1250) ∨ (u 7=36 ∧ x<13141))))) →
    Odd (s.filter fun p => e p % 12 = 8 ∧
      (p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 5 ∨ p % 9 = 8)).card →
    (∏ p ∈ s, (e p/2+1))%8 = 1 →
    let d := s.card*(6^s.card-1)
    let r := ∏ p ∈ s, p
    let f := ∏ p ∈ s, (p-1)
    let n := ∏ p ∈ s, p^e p
    let k := 3*s.card*(∏ p ∈ s, (e p+1))*f^2
    let c := 5^(s.card-1)
    2*f < r →
    n < 3^(2*(Nat.log 3 (3*d)+1)*d) →
    n ≤ k^(2^s.card-1) →
    (∃ p ∈ s, p^e p ≤ k) →
    (∀ p ∈ s, r*(c-(p-1)) ≤ c*(r-2*f)*p*(e p+1)) →
    (∀ t : ℕ, (∃ p ∈ s, t ≤ p^e p) →
      t ≤ 3*s.card*(∏ p ∈ s, if t ≤ p then e p+1
          else if t ≤ p^e p then (e p+1)*(p-1)^2 else (e p+1)*p^e p)) →
    (3*L%(2*D))*3^a ≠ L := by
    by_cases tc : 6 ≤ t.card
    · exact h₄ t u tc
    have ts : t.card = 5 := by omega
    have cs : s.card = 6 := by omega
    by_cases one : (5 ∈ t ∧ 7 ∉ t) ∨ (7 ∈ t ∧ 5 ∉ t)
    · apply h₃ t u ts one
      apply single_list ts one (fun x hx => ⟨(v x hx).1,(v x hx).2.2.1⟩)
      change 2*(∏ x ∈ s, (x-1)) < (∏ x ∈ s, x) at phi
      rw [← full,prod_insert (notMem_erase _ _),prod_insert (notMem_erase _ _)] at phi
      simpa only [← mul_assoc,show (2:ℕ)*(3-1)=4 from rfl] using phi
    by_cases p5 : 5 ∈ t
    · exact h₂ t u ts p5 (by by_contra q;exact one (.inl ⟨p5,q⟩))
    have p7 : 7 ∉ t := fun q => one (.inr ⟨q,p5⟩)
    have h5 : 5 ∉ s := fun z => p5 (mem_erase.mpr ⟨by decide,z⟩)
    have h7 : 7 ∉ s := fun z => p7 (mem_erase.mpr ⟨by decide,z⟩)
    apply h₁ t u ts p5 p7
    rw [full]
    apply list_six cs h3 h5 h7 (fun x hx => ⟨(pr x hx).1,(pr x hx).2.1⟩) phi
    dsimp only [n,k,f,r,c] at bd wit cost
    rw [cs] at bd wit cost
    exact survives u cs pr md bd wit cost
  have lo : 1 ≤ t.card := by omega
  obtain ⟨pos,quot,rem⟩ := (third_test v lo).mp hk
  have test := main_test v
  dsimp only at test
  rw [← quot,Nat.add_sub_cancel,full] at test
  have restore (x : ℕ) : (if x=3 then u 3 else u x) = u x := by
    by_cases m : x = 3 <;> simp [m]
  simp only [restore] at test
  have rule := fun (a : 5 ∈ t) (b : 7 ∈ t) => pat (mem_erase.mp a).2 (mem_erase.mp b).2
  exact test (pos_gap v lo) pos (pr 3 h3).2.2.1 (pr 3 h3).2.2.2
    ⟨_,rem.symm.trans (Nat.mul_comm _ _)⟩ rule
    (fun a b => triple_bounds v hk a b (rule a b)) par eight phi hi bd wit cost th rem

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H4_R1
