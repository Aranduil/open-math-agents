import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1

-- Reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R1 of step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2
-- Credit: @a458312

/-!
Split the remaining five-prime case according to its third prime.

For each of the five factors, charge the loss from the geometric sum
to a weighted sum of exponent lengths. A two-term square inequality
combines the charges. Five rectangles suffice for the upper end of the
fourth prime. The order of the four smaller prime powers bounds the
last prime, and the length bound gives smaller cutoffs when it is at
most 317. The final congruence uses cancellation at primes equal to
one modulo five, even when the exponent plus one is divisible by five.

The four hypotheses retain exact recovery of q by integer division.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1

open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1

-- The two telescoping identities also underlie LastDivisor.identities.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbad75bd9108519e917624c8a24d87c542f54638/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean
lemma telescoping {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    (p-1)*(∑ i ∈ range (e+1),p^i) + 1 = p*p^e ∧
    (p-1)*(∑ i ∈ range (e+1),p^i*(i+1)) + (∑ i ∈ range (e+1),p^i) = p*((e+1)*p^e) := by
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

lemma term_loss {x e c : ℕ} (h : 2 ≤ x) (lc : c*(x-1) ≤ 1000)
    (budget : 1000 ≤ (1000-c*(x-1))*(x*x^e)) :
    let M := ∑ t ∈ range (e+1),x^t*(t+1)
    let G := ∑ t ∈ range (e+1),x^t
    let W := (x-1)*M
    let Y := x*((e+1)*x^e)
    W*(1000*(e+1)+c) ≤ Y*(1000*(e+1)) ∧ (x-1)*G*(e+1) ≤ Y := by
  intro M G W Y
  have a : (x-1)*G+1 = x*x^e := (telescoping (by omega) e).1
  have b : W+G=Y := (telescoping (by omega) e).2
  have cost : c*(x*x^e) ≤ 1000*G := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<x-1 by omega)
    have z := Nat.sub_add_cancel lc
    linarith only [budget,congrArg (fun y : ℕ => y*(x*x^e)) z,a]
  have idn : Y = (e+1)*(x*x^e) := by unfold Y;ring
  constructor
  · linarith only [Nat.mul_le_mul_left (e+1) cost,Nat.mul_le_mul_left c (show W ≤ Y by omega),
      congrArg (fun y : ℕ => c*y) idn,congrArg (fun y : ℕ => 1000*(e+1)*y) b]
  rw [idn]
  linarith only [Nat.mul_le_mul_right (e+1) (show (x-1)*G ≤ x*x^e by omega)]

lemma save {X Y R F N U D T k : ℕ} (uk : 1 ≤ k)
    (v : 0 < R) (n : 0 < N)
    (eq : X+Y=F*N)
    (pos : X*(1000*U+D) ≤ R*N*(1000*U))
    (geom : Y*T ≤ R*N)
    (free : 1000*(1000*U+D) ≤ D*T)
    (charge : 1000*(1000*U+D) < 999*k*D) :
    k*F < (k-1)*R := by
  have err : Y*(1000*(1000*U+D)) ≤ D*(R*N) := by
    linarith only [Nat.mul_le_mul_left Y free,Nat.mul_le_mul_left D geom]
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (N*(1000*(1000*U+D))))
  have kx := Nat.mul_le_mul_left k pos
  have ky := Nat.mul_le_mul_left k err
  have loss := Nat.mul_lt_mul_of_pos_right charge (Nat.mul_pos v n)
  linarith only [kx,ky,loss,congrArg (fun z : ℕ => k*z*(1000*(1000*U+D))) eq,
    congrArg (fun z : ℕ => z*R*N*(1000*(1000*U+D))) (Nat.sub_add_cancel uk)]

lemma add_charge {D W U v c w K h k : ℕ} (a : K*U ≤ D*W)
    (b : h^2 ≤ K*(c*w)) (z : k ≤ K+c*w+2*h) :
    k*(U*v) ≤ (D*v+c*U)*(W+w*v) := by
  let X := D*v*(w*v)
  let Y := c*U*W
  have sq : (h*(U*v))^2 ≤ X*Y := by
    rw [mul_pow]
    apply (Nat.mul_le_mul_right ((U*v)^2) b).trans
    unfold X Y
    linarith only [Nat.mul_le_mul_right (c*w*U*v^2) a]
  have sum : 2*(h*(U*v)) ≤ X+Y := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow]
    exact (Nat.mul_le_mul_left (2^2) sq).trans (mean_two X Y)
  unfold X Y at sum
  linarith only [Nat.mul_le_mul_right (U*v) z,Nat.mul_le_mul_right v a,sum]

lemma blend {A B C E U D v c : ℕ}
    (l : A*(1000*U+D) ≤ B*(1000*U))
    (r : C*(1000*v+c) ≤ E*(1000*v)) :
    A*C*(1000*(U*v)+(D*v+c*U)) ≤ B*E*(1000*(U*v)) := by
  have z := Nat.mul_le_mul l r
  linarith only [z,Nat.zero_le (A*C*D*c)]

lemma rated {x m c : ℕ} (h : 17 ≤ x) (lc : c*(x-1) ≤ 999) (hm : 8 ≤ m) :
    (x-1)*(∑ t ∈ range (m+1),x^t*(t+1))*(1000*(m+1)+c) ≤
      x*((m+1)*x^m)*(1000*(m+1)) ∧
    (x-1)*(∑ t ∈ range (m+1),x^t)*(m+1) ≤ x*((m+1)*x^m) := by
  have budget := (by decide : 1000 ≤ 1*(17*17^8)).trans
    (show 1*(17*17^8) ≤ (1000-c*(x-1))*(x*x^m) by gcongr <;> omega)
  exact term_loss (by omega) (by omega) budget

lemma len_pow {x t d : ℕ} (hx : 2^d ≤ x^100) : 2^(d*t) ≤ (x^t)^100 := by
  rw [← pow_mul x,mul_comm t 100,pow_mul x,pow_mul 2]
  exact Nat.pow_le_pow_left hx t

lemma lengths {r p q a b j i f L u v w : ℕ}
    (hr : 2^u ≤ r^100) (hp : 2^v ≤ p^100) (hq : 2^w ≤ q^100)
    (h : 3^a*5^b*r^j*p^i*q^f < 2^L) :
    158*(a+1)+232*(b+1)+u*(j+1)+v*(i+1)+w*(f+1) <
      100*L+390+u+v+w := by
  have z := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (len_pow (t:=a) (by decide +kernel : 2^158 ≤ 3^100))
    (len_pow (t:=b) (by decide +kernel : 2^232 ≤ 5^100)))
    (len_pow (t:=j) hr)) (len_pow (t:=i) hp)) (len_pow (t:=f) hq)
  simp only [← pow_add,← mul_pow] at z
  have y := Nat.pow_lt_pow_left h (show 100 ≠ 0 by decide)
  rw [← pow_mul,mul_comm L 100] at y
  have t := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (z.trans_lt y)
  simp only [mul_add,mul_one]
  omega

lemma rated_tau {r p q a b j i f L u v w : ℕ}
    (hr : 2^u ≤ r^100) (hp : 2^v ≤ p^100) (hq : 2^w ≤ q^100)
    (pu : 0 < u) (pv : 0 < v) (pw : 0 < w)
    (h : 3^a*5^b*r^j*p^i*q^f < 2^L) :
    (a+1)*(b+1)*(j+1)*(i+1)*(f+1) ≤
      ((100*L+394+u+v+w)/5)^5/(158*232*u*v*w) := by
  have y := lengths hr hp hq h
  have m := mean_five (a:=158*(a+1)) (b:=232*(b+1)) (c:=u*(j+1))
    (d:=v*(i+1)) (e:=w*(f+1)) (u:=(100*L+394+u+v+w)/5) (by omega) (by omega)
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  exact le_trans (le_of_eq (by ring)) m

lemma general_ratio {D W U k L K : ℕ} (a : K*U ≤ D*W)
    (b : W < L) (c : 0 < D)
    (check : 1000*(1000*L+K) ≤ 999*k*K) :
    1000*(1000*U+D) < 999*k*D := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le K)
  linarith only [Nat.mul_le_mul_right D check,a.trans_lt (Nat.mul_lt_mul_of_pos_left b c)]

lemma secondary {D T : ℕ} (a : 30000 ≤ T) (b : 4000000 ≤ D) :
    1000*(1000*T+D) ≤ D*T := by
  linarith only [Nat.mul_le_mul_right D a,Nat.mul_le_mul_right T b,Nat.zero_le T]

set_option maxHeartbeats 2400000 in
lemma ratio_five {r p q a b j i f L k c d e u v w g x y : ℕ}
    (hr : 17 ≤ r) (rp : r < p) (pq : p < q)
    (ha : 4 ≤ a) (hb : 8 ≤ b) (hj : 8 ≤ j) (hi : 8 ≤ i) (hf : 8 ≤ f)
    (h : 3^a*5^b*r^j*p^i*q^f < 2^L)
    (hc : 35 ≤ c) (cr : c*(r-1) ≤ 999) (dp : d*(p-1) ≤ 999) (eq' : e*(q-1) ≤ 999)
    (ru : 2^u ≤ r^100) (pv : 2^v ≤ p^100) (qw : 2^w ≤ q^100)
    (kp : 1 ≤ k)
    (check :
      let X := 270996+c*u+2*g
      let Y := X+d*v+2*x
      let K := Y+e*w+2*y
      g^2 ≤ 270996*(c*u) ∧ x^2 ≤ X*(d*v) ∧ y^2 ≤ Y*(e*w) ∧
        1000*(1000*(100*L+390+u+v+w)+K) ≤ 999*k*K) :
  let M := fun x k : ℕ => ∑ t ∈ range (k+1), x^t*(t+1)
  let G := fun x k : ℕ => ∑ t ∈ range (k+1), x^t
  let S := fun x k : ℕ => (k+1)*x^k
  let A := M 3 a*M 5 b*M r j*M p i
  let B := G 3 a*G 5 b*G r j*G p i
  let Z := S 3 a*S 5 b*S r j*S p i
  A*M q f + B*G q f = 2*(Z*S q f) →
    k*(16*(r-1)*(p-1)*(q-1)) < (k-1)*(15*r*p*q) := by
  intro M G S A B Z eq
  have pp : 17 ≤ p := by omega
  have qp : 17 ≤ q := by omega
  let T := (a+1)*(b+1)*(j+1)*(i+1)*(f+1)
  let D := (((497*(b+1)+249*(a+1))*(j+1)+c*((a+1)*(b+1)))*(i+1)+
    d*((a+1)*(b+1)*(j+1)))*(f+1)+e*((a+1)*(b+1)*(j+1)*(i+1))
  let F := 8*(r-1)*(p-1)*(q-1)
  let R := 15*r*p*q
  let N := Z*S q f
  have est : (F*(A*M q f))*(1000*T+D) ≤ R*N*(1000*T) ∧
      (F*(B*G q f))*T ≤ R*N := by
    have d₁ := term_loss (e:=a) (c:=497) (by decide : 2 ≤ 3) (by decide)
      ((by decide : 1000 ≤ (1000-497*(3-1))*(3*3^4)).trans (by gcongr; omega))
    have d₂ := term_loss (e:=b) (c:=249) (by decide : 2 ≤ 5) (by decide)
      ((by decide : 1000 ≤ (1000-249*(5-1))*(5*5^8)).trans (by gcongr; omega))
    have s := rated hr cr hj
    have t := rated pp dp hi
    have m := rated qp eq' hf
    dsimp only [D,T,F,R,N,A,B,Z,M,S,G]
    constructor
    · convert blend (blend (blend (blend d₁.1 d₂.1) s.1) t.1) m.1 using 1 <;>
        norm_num only [Nat.reduceSub] <;> ring
    convert Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul d₁.2 d₂.2) s.2) t.2) m.2 using 1 <;> norm_num only [Nat.reduceSub] <;> ring
  have z : F*(A*M q f) + F*(B*G q f) = 16*(r-1)*(p-1)*(q-1)*N := by
    rw [← mul_add,eq]
    unfold F N
    ring
  have n : 0 < Z*S q f := by unfold Z S; positivity
  have T₀ : 30000 ≤ T := by
    apply le_trans (by decide : 30000 ≤ 5*9*9*9*9)
    unfold T
    gcongr <;> omega
  have D₀ : 4000000 ≤ D := by
    apply le_trans (by decide : 4000000 ≤ (((497*9+249*5)*9+35*(5*9))*9+0*(5*9*9))*9+0*(5*9*9*9))
    unfold D
    gcongr <;> omega
  apply save kp (by positivity) n z est.1 est.2 (secondary T₀ D₀)
  dsimp only at check
  obtain ⟨e₁,e₂,e₃,e₄⟩ := check
  have h₁ : 78526*(a+1) ≤ 497*(158*(a+1)) := by omega
  have h₂ := add_charge (v:=b+1) h₁ (by decide : 67351^2 ≤ 78526*(249*232))
    (by decide : 270996 ≤ _)
  have h₃ := add_charge (v:=j+1) h₂ e₁ (le_refl _)
  have h₄ := add_charge (v:=i+1) h₃ e₂ (le_refl _)
  have h₅ := add_charge (v:=f+1) h₄ e₃ (le_refl _)
  exact general_ratio h₅ (lengths ru pv qw h) (show 0 < D by omega) e₄

lemma tighten {r p q a b j i f L u v w P Q H : ℕ}
    (ru : 2^u ≤ r^100) (pv : 2^v ≤ p^100) (qw : 2^w ≤ q^100)
    (pu : 0 < u) (pp : 0 < v) (pw : 0 < w)
    (h : 3^a*5^b*r^j*p^i*q^f < 2^L)
    (ub : 3^a*5^b*r^j*p^i*q^f ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)*(q-1)^2)^31)
    (ph : p ≤ P) (qh : q ≤ Q)
    (check : (15*(((100*L+394+u+v+w)/5)^5/(158*232*u*v*w))*(8*(r-1)*(P-1))^2*(Q-1)^2)^31 < 2^H) :
    3^a*5^b*r^j*p^i*q^f < 2^H := by
  have tau := rated_tau ru pv qw pu pp pw h
  apply ub.trans_lt
  apply lt_of_le_of_lt _ check
  gcongr

lemma lift_lower {r p q l m k : ℕ}
    (h : k*(16*(r-1)*(p-1)*(q-1)) < (k-1)*(15*r*p*q))
    (lp : l ≤ p) (mq : m ≤ q) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    k*(16*(r-1)*(l-1)*(m-1)) < (k-1)*(15*r*l*m) := by
  have x := Nat.mul_le_mul (OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1.ratio_step hl lp) (OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1.ratio_step hm mq)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (p*q))
  have pos : 0 < l*m := by positivity
  linarith only [Nat.mul_lt_mul_of_pos_right h pos,Nat.mul_le_mul_left (k*(16*(r-1))) x]

set_option maxHeartbeats 1300000 in
lemma rectangle {r p q a b j i f : ℕ} (hr : 17 ≤ r) (rp : r < p) (pq : p < q)
    (ha : 4 ≤ a) (hb : 8 ≤ b) (hj : 8 ≤ j) (hi : 8 ≤ i) (hf : 8 ≤ f)
    (h : 3^a*5^b*r^j*p^i*q^f < 2^7680)
    (ub : 3^a*5^b*r^j*p^i*q^f ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)*(q-1)^2)^31)
    {l m P Q : ℕ} (lp : l ≤ p) (mq : m ≤ q) (ph : p ≤ P) (qh : q ≤ Q)
    (u v w c d e g x y S₁ S₂ S₃ k : ℕ)
    (cert :
      let X := 270996+c*u+2*g
      let Y := X+d*v+2*x
      let K := Y+e*w+2*y
      let H := fun L : ℕ => (15*(((100*L+394+u+v+w)/5)^5/(158*232*u*v*w))*(8*(r-1)*(P-1))^2*(Q-1)^2)^31
      1 ≤ l ∧ 1 ≤ m ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧
      2^u ≤ r^100 ∧ 2^v ≤ l^100 ∧ 2^w ≤ m^100 ∧
      H 7680 < 2^S₁ ∧ H S₁ < 2^S₂ ∧ H S₂ < 2^S₃ ∧
      35 ≤ c ∧ c*(r-1) ≤ 999 ∧ d*(P-1) ≤ 999 ∧ e*(Q-1) ≤ 999 ∧ 1 ≤ k ∧
      (g^2 ≤ 270996*(c*u) ∧ x^2 ≤ X*(d*v) ∧ y^2 ≤ Y*(e*w) ∧
        1000*(1000*(100*S₃+390+u+v+w)+K) ≤ 999*k*K) ∧
      (k-1)*(15*r*l*m) ≤ k*(16*(r-1)*(l-1)*(m-1))) :
  let M := fun x k : ℕ => ∑ t ∈ range (k+1), x^t*(t+1)
  let G := fun x k : ℕ => ∑ t ∈ range (k+1), x^t
  let S := fun x k : ℕ => (k+1)*x^k
  let A := M 3 a*M 5 b*M r j*M p i
  let B := G 3 a*G 5 b*G r j*G p i
  let Z := S 3 a*S 5 b*S r j*S p i
  A*M q f + B*G q f ≠ 2*(Z*S q f) := by
  intro M G S A B Z eq
  dsimp only at cert
  obtain ⟨hl,hm,hu,hv,hw,ru,lv,mw,s1,s2,s3,hc,cr,dP,eQ,hk,chk,cap⟩ := cert
  have pv := lv.trans (Nat.pow_le_pow_left lp 100)
  have qw := mw.trans (Nat.pow_le_pow_left mq 100)
  have a1 := tighten ru pv qw hu hv hw h ub ph qh s1
  have a2 := tighten ru pv qw hu hv hw a1 ub ph qh s2
  have a3 := tighten ru pv qw hu hv hw a2 ub ph qh s3
  have dp := (Nat.mul_le_mul_left d (Nat.sub_le_sub_right ph 1)).trans dP
  have eq' := (Nat.mul_le_mul_left e (Nat.sub_le_sub_right qh 1)).trans eQ
  have z := ratio_five hr rp pq ha hb hj hi hf a3 hc cr dp eq' ru pv qw hk
    (g:=g) (x:=x) (y:=y) chk eq
  exact cap.not_gt (lift_lower z lp mq hl hm)

set_option maxHeartbeats 1300000 in
lemma bound_fourth {r p q a b j i f : ℕ} (hr : 17 ≤ r) (rp : r < p) (pq : p < q)
    (hp : p.Prime) (hq : q.Prime)
    (phi : 16*(r-1)*(p-1)*(q-1)<15*r*p*q)
    (ha : 4 ≤ a) (hb : 8 ≤ b) (hj : 8 ≤ j) (hi : 8 ≤ i) (hf : 8 ≤ f)
    (h : 3^a*5^b*r^j*p^i*q^f < 2^7680)
    (ub : 3^a*5^b*r^j*p^i*q^f ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)*(q-1)^2)^31)
    (cases : ((r=17 ∧ p≤503) ∨ (r=19 ∧ p≤181) ∨ (r=23 ∧ p≤97) ∨ (r=29 ∧ p≤61))) :
  let M := fun x k : ℕ => ∑ t ∈ range (k+1), x^t*(t+1)
  let G := fun x k : ℕ => ∑ t ∈ range (k+1), x^t
  let S := fun x k : ℕ => (k+1)*x^k
  let A := M 3 a*M 5 b*M r j*M p i
  let B := G 3 a*G 5 b*G r j*G p i
  let Z := S 3 a*S 5 b*S r j*S p i
  A*M q f + B*G q f = 2*(Z*S q f) →
    ((r=17 ∧ p≤317) ∨ (r=19 ∧ p≤151) ∨ (r=23 ∧ p≤83) ∨ (r=29 ∧ p≤59)) := by
  intro M G S A B Z eq
  rcases cases with ⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩
  · suffices p ≤ 317 by omega
    by_contra! h'
    have lp := gap (a:=318) (b:=331) hp h' (by decide +kernel)
    have mq := gap (a:=332) (b:=337) hq (by omega) (by decide +kernel)
    have qh : q ≤ 1200 := by
      by_contra! x
      have t := abundance_lower phi (a:=17) (by decide) (by decide) (by decide) (le_refl _) lp x
      exact (by decide +kernel : ¬ (16*(17-1)*(331-1)*(1201-1) < 15*17*331*1201)) t
    by_cases v : 401 ≤ q
    · exact rectangle hr rp pq ha hb hj hi hf h ub lp v z qh
        408 837 864 62 1 0 82795 19662 0 3075 2871 2856 576 (by decide +kernel) eq
    have up : q ≤ 400 := by omega
    exact rectangle hr rp pq ha hb hj hi hf h ub lp mq (show p ≤ 400 by omega) up
      408 837 839 62 2 2 82795 27806 29515 2957 2745 2728 477 (by decide +kernel) eq
  · suffices p ≤ 151 by omega
    by_contra! h'
    have lp := gap (a:=152) (b:=157) hp h' (by decide +kernel)
    have mq := gap (a:=158) (b:=163) hq (by omega) (by decide +kernel)
    have qh : q ≤ 256 := by
      by_contra! x
      have t := abundance_lower phi (a:=19) (by decide) (by decide) (by decide) (le_refl _) lp x
      exact (by decide +kernel : ¬ (16*(19-1)*(157-1)*(257-1) < 15*19*157*257)) t
    exact rectangle hr rp pq ha hb hj hi hf h ub lp mq z qh
      424 729 734 55 5 3 79496 40648 34427 2867 2648 2630 437 (by decide +kernel) eq
  · suffices p ≤ 83 by omega
    by_contra! h'
    have lp := gap (a:=84) (b:=89) hp h' (by decide +kernel)
    have mq := gap (a:=90) (b:=97) hq (by omega) (by decide +kernel)
    have qh : q ≤ 120 := by
      by_contra! x
      have t := abundance_lower phi (a:=23) (by decide) (by decide) (by decide) (le_refl _) lp x
      exact (by decide +kernel : ¬ (16*(23-1)*(89-1)*(121-1) < 15*23*89*121)) t
    exact rectangle hr rp pq ha hb hj hi hf h ub lp mq z qh
      452 647 659 45 10 8 74243 53344 53993 2768 2541 2522 384 (by decide +kernel) eq
  · suffices p ≤ 59 by omega
    by_contra! h'
    have lp := gap (a:=60) (b:=61) hp h' (by decide +kernel)
    have mq := gap (a:=62) (b:=67) hq (by omega) (by decide +kernel)
    have qh : q ≤ 100 := by
      by_contra! x
      have t := abundance_lower phi (a:=29) (by decide) (by decide) (by decide) (le_refl _) lp x
      exact (by decide +kernel : ¬ (16*(29-1)*(61-1)*(101-1) < 15*29*61*101)) t
    exact rectangle hr rp pq ha hb hj hi hf h ub lp mq z qh
      485 593 606 35 16 10 67824 63397 58249 2735 2505 2486 369 (by decide +kernel) eq

-- Bound the final prime by separating the other powers at q and q^f.
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1 in
lemma segment_bound {ι : Type} (s : Finset ι) (v : ι → ℕ) {u t k : ℕ}
    (_hk : 0 < k) (ut : u ≤ t) (pos : ∀ i ∈ s, 0 < v i)
    (cut : ∀ z, u ≤ z → z ≤ t → z ≤ k * ∏ j ∈ s.filter (fun j => v j < z), v j) :
    t ≤ (k * ∏ j ∈ s.filter (fun j => v j < u), v j) ^
      (2 ^ (s.filter fun j => u ≤ v j ∧ v j < t).card) := by
  classical
  let l := s.filter fun j => v j < u
  let r := s.filter fun j => u ≤ v j ∧ v j < t
  have split (z : ℕ) (uz : u ≤ z) (zt : z ≤ t) :
      k * ∏ j ∈ s.filter (fun j => v j < z), v j =
      (k * ∏ j ∈ l, v j) * ∏ j ∈ r.filter (fun j => v j < z), v j := by
    have d : Disjoint l (r.filter fun j => v j < z) := by
      rw [disjoint_left]
      simp only [l,r,mem_filter]
      rintro i ⟨_,hi⟩ ⟨⟨_,hu,_⟩,_⟩
      omega
    have union : s.filter (fun j => v j < z) = l ∪ (r.filter fun j => v j < z) := by
      ext j
      simp only [l,r,mem_filter,mem_union]
      by_cases hj : j ∈ s
      · simp only [hj,true_and]
        omega
      simp [hj]
    rw [union,prod_union d,mul_assoc]
  have sub (j : ι) (hj : j ∈ r) := (mem_filter.mp hj).1
  have grow (i : ι) (hi : i ∈ r) :
      v i ≤ (k * ∏ j ∈ l, v j) * ∏ j ∈ r.filter (fun j => v j < v i), v j^(1:ℕ) := by
    obtain ⟨_,hu,ht⟩ := mem_filter.mp hi
    simp only [pow_one]
    rw [← split _ hu ht.le]
    exact cut _ hu ht.le
  have upper := sorted_bound r v (fun _ => 1) (k * ∏ j ∈ l, v j)
    (fun j hj => pos j (sub j hj)) grow
  have f : r.filter (fun j => v j < t) = r :=
    filter_true_of_mem fun j hj => (mem_filter.mp hj).2.2
  have last := cut t ut le_rfl
  rw [split _ ut le_rfl,f] at last
  simp only [pow_one,prod_const] at upper
  exact last.trans upper

open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1 in
lemma order_cut {ι : Type} (s : Finset ι) (v : ι → ℕ) {q f k : ℕ}
    (card : s.card = 4) (pos : ∀ i ∈ s, 0 < v i)
    (hp : 3 ≤ q) (hg : 8 ≤ f) (hk : 0 < k)
    (cut : ∀ t : ℕ, t ≤ q^f → t ≤
      k*(∏ j ∈ s.filter (fun j => v j < t), v j)*(if q < t then q^2 else 1)) :
    q ≤ k^4 := by
  classical
  have qp : 0 < q := by omega
  have le : q ≤ q^f := by
    simpa only [pow_one] using Nat.pow_le_pow_right qp (by omega : 1 ≤ f)
  have first := segment_bound s v (u:=0) (t:=q) hk (Nat.zero_le _) pos (by
    intro z _ h
    simpa only [if_neg h.not_gt,mul_one] using cut z (h.trans le))
  simp only [Nat.not_lt_zero,filter_false,prod_empty,mul_one,Nat.zero_le,true_and] at first
  let l := s.filter fun j => v j < q
  let r := s.filter fun j => q ≤ v j ∧ v j < q^f
  change q ≤ k^(2^l.card) at first
  by_cases small : l.card ≤ 2
  · exact first.trans (Nat.pow_le_pow_right hk
      (Nat.pow_le_pow_right (by decide : 0 < 2) small))
  have second := segment_bound s v (u:=q) (t:=q^f) (k:=k*q^2) (by positivity) le pos (by
    intro z _ h
    apply (cut z h).trans
    rw [mul_right_comm]
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    split
    · exact le_rfl
    exact Nat.one_le_pow _ _ qp)
  have vol := sorted_bound l v (fun _ => 1) k (fun j hj => pos j (mem_filter.mp hj).1)
    (by
      intro i hi
      have lq := (mem_filter.mp hi).2
      have e : l.filter (fun j => v j < v i) = s.filter (fun j => v j < v i) := by
        ext j
        simp only [l,mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans lq⟩,h.2⟩⟩
      rw [e]
      simpa only [pow_one,if_neg (not_lt.mpr lq.le),mul_one] using cut (v i) (lq.le.trans le))
  simp only [pow_one,prod_const] at vol
  change q^f ≤ (k*q^2*∏ j ∈ l, v j) ^ (2^r.card) at second
  rw [mul_right_comm] at second
  have s1 := second.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ vol) _)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_add] at s1
  have d : Disjoint l r := by
    rw [disjoint_left]
    exact fun i hi hi' => (mem_filter.mp hi).2.not_ge (mem_filter.mp hi').2.1
  have sum : l.card+r.card ≤ 4 := by
    rw [← card_union_of_disjoint d,← card]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have rc : r.card ≤ 1 := by omega
  have cap : q^8 ≤ k^16*q^4 :=
    (Nat.pow_le_pow_right qp hg).trans (s1.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right hk (Nat.pow_le_pow_right (by decide) sum))
      (Nat.pow_le_pow_right qp (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) rc)))))
  have b : q^4 ≤ (k^4)^4 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q^4 by positivity)
    rw [← pow_add,← pow_mul]
    exact cap
  by_contra! h
  exact b.not_gt (Nat.pow_lt_pow_left h (by decide))

lemma q_ceiling {r p q a b j i f : ℕ} (hr : 17 ≤ r) (rp : r < p)
    (pq : p < q) (hf : 8 ≤ f) (thresh : (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D 5 b t*(D r j t*(D p i t*D q f t)))))) :
    q ≤ (15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)^4 := by
  let v : ℕ → ℕ
    | 0 => 3^a
    | 1 => 5^b
    | 2 => r^j
    | _ => p^i
  have pp : 0 < p := by omega
  have pr : 0 < r := by omega
  have r1 : 0 < r-1 := by omega
  have p1 : 0 < p-1 := by omega
  have pos (x : ℕ) (hx : x ∈ range 4) : 0 < v x := by
    rw [mem_range] at hx
    interval_cases x <;> simp only [v] <;> positivity
  apply order_cut (range 4) v (by decide) pos (by omega) hf (by positivity)
  intro t le
  have lim := Nat.mul_le_mul_left 15
    (Nat.mul_le_mul (smaller (e:=a) (t:=t) (by decide : 3 ≤ 3))
      (Nat.mul_le_mul (smaller (e:=b) (t:=t) (by decide : 3 ≤ 5))
        (Nat.mul_le_mul (smaller (e:=j) (t:=t) (show 3 ≤ r by omega))
          (Nat.mul_le_mul (smaller (e:=i) (t:=t) (show 3 ≤ p by omega))
            (upper_denom (by omega : 3 ≤ q) f t)))))
  norm_num only [Nat.reduceSub,if_neg le.not_gt,mul_one] at lim
  rw [prod_filter]
  apply (thresh t (Or.inr (Or.inr (Or.inr (Or.inr le))))).trans
  apply lim.trans_eq
  simp [prod_range_succ,v]
  ring_nf

lemma adjust {r p q a b j i f L u v w P : ℕ}
    (ru : 2^u ≤ r^100) (pv : 2^v ≤ p^100) (qw : 2^w ≤ q^100)
    (pu : 0 < u) (pp : 0 < v) (pw : 0 < w)
    (h : 3^a*5^b*r^j*p^i*q^f < 2^L) (ph : p ≤ P) :
    15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2 ≤
      15*(((100*L+394+u+v+w)/5)^5/(158*232*u*v*w))*(8*(r-1)*(P-1))^2 := by
  have tau := rated_tau ru pv qw pu pp pw h
  gcongr

set_option maxHeartbeats 1300000 in
lemma sizes {r p q a b j i f : ℕ} (hr : 17 ≤ r) (rp : r < p) (pq : p < q)
    (hf : 8 ≤ f) (h : 3^a*5^b*r^j*p^i*q^f < 2^7680)
    (ub : 3^a*5^b*r^j*p^i*q^f ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)*(q-1)^2)^31)
    (thresh : (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D 5 b t*(D r j t*(D p i t*D q f t))))))
    {l m P : ℕ} (lp : l ≤ p) (mq : m ≤ q) (ph : p ≤ P)
    (u v w L₁ L₂ L H₁ H₂ H J U B : ℕ)
    (cert :
      let C := fun w R : ℕ => 15*(((100*R+394+u+v+w)/5)^5/(158*232*u*v*w))*(8*(r-1)*(P-1))^2
      0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < B ∧
      2^u ≤ r^100 ∧ 2^v ≤ l^100 ∧ 2^w ≤ m^100 ∧
      (C w 7680)^93 < 2^L₁ ∧ (C w L₁)^93 < 2^L₂ ∧ (C w L₂)^93 < 2^L ∧
      (C w 7680*(317-1)^2)^31 < 2^H₁ ∧ (C w H₁*(317-1)^2)^31 < 2^H₂ ∧
      (C w H₂*(317-1)^2)^31 < 2^H ∧
      (C (B*100) L)^93 < 2^J ∧ (C (B*100) J)^93 < 2^U ∧
      (C (B*100) U)^4 < 2^B) :
    3^a*5^b*r^j*p^i*q^f < 2^L ∧ q < 2^B ∧
      (q ≤ 317 → 3^a*5^b*r^j*p^i*q^f < 2^H) := by
  dsimp only at cert
  obtain ⟨hu,hv,hw,hB,ru,lv,mw,s1,s2,s3,t1,t2,t3,z1,z2,z3⟩ := cert
  have pv := lv.trans (Nat.pow_le_pow_left lp 100)
  have qw := mw.trans (Nat.pow_le_pow_left mq 100)
  have pr := pressure (show 0 < q by omega) (weighted_bound (by omega) rp pq hf thresh) ub
  have step {d V R : ℕ} (hd : 0 < d) (qd : 2^d ≤ q^100)
      (g : 3^a*5^b*r^j*p^i*q^f < 2^V)
      (s : (15*(((100*V+394+u+v+d)/5)^5/(158*232*u*v*d))*(8*(r-1)*(P-1))^2)^93 < 2^R) :
      3^a*5^b*r^j*p^i*q^f < 2^R :=
    pr.trans_lt ((Nat.pow_le_pow_left (adjust ru pv qd hu hv hd g ph) 93).trans_lt s)
  have low := step hw qw (step hw qw (step hw qw h s1) s2) s3
  refine ⟨low,?_,?_⟩
  · by_contra! hq
    have e : 0 < B*100 := by omega
    have t : 2^(B*100) ≤ q^100 := by rw [pow_mul];exact Nat.pow_le_pow_left hq _
    have x := step e t (step e t low z1) z2
    exact hq.not_gt ((q_ceiling hr rp pq hf thresh).trans_lt
      ((Nat.pow_le_pow_left (adjust ru pv t hu hv e x ph) 4).trans_lt z3))
  intro hq
  have a1 := tighten ru pv qw hu hv hw h ub ph hq t1
  have a2 := tighten ru pv qw hu hv hw a1 ub ph hq t2
  exact tighten ru pv qw hu hv hw a2 ub ph hq t3

-- Divide out the common power of five before taking residues.
set_option maxHeartbeats 2600000 in
lemma residue_five : ∀ r p q a b j i f : ℕ,
  17 ≤ r → r < p → p < q → 0 < b → 4 ∣ a → 4 ∣ b → 4 ∣ j → 4 ∣ i → 4 ∣ f →
  let M := fun x k : ℕ => ∑ t ∈ range (k+1), x^t*(t+1)
  let G := fun x k : ℕ => ∑ t ∈ range (k+1), x^t
  let S := fun x k : ℕ => (k+1)*x^k
  let A := M 3 a*M 5 b*M r j*M p i
  let B := G 3 a*G 5 b*G r j*G p i
  let Z := S 3 a*S 5 b*S r j*S p i
  A*M q f + B*G q f = 2*(Z*S q f) →
  let slope := fun r : ZMod 5 =>
    if r=0 then (0 : ZMod 5) else if r=2 then 2 else if r=3 then 4 else 3
  let phase := fun p e : ℕ => 1+slope p*e
  phase 3 a*phase 5 b*phase r j*phase p i*phase q f + 1 = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let moment := fun p h : ℕ => ∑ i ∈ range h, p^i*(i+1)
  let geom := fun p h : ℕ => ∑ i ∈ range h, p^i
  let Regular := fun (a b m : ℕ) (u v : ZMod 5) =>
    ∃ d x y z : ℕ, 0 < d ∧ a=d*x ∧ b=d*y ∧ m=d*z ∧ (y : ZMod 5) ≠ 0 ∧
      (x : ZMod 5) = u*(y : ZMod 5) ∧ (z : ZMod 5) = v*(y : ZMod 5)
  let slope := fun r : ZMod 5 =>
    if r=0 then (0 : ZMod 5) else if r=2 then 2 else if r=3 then 4 else 3
  let phase := fun p e : ℕ => 1+slope p*e

  have of_unit {a b m : ℕ} {u v : ZMod 5} (hb : (b : ZMod 5) ≠ 0)
      (h : (a : ZMod 5) = u*(b : ZMod 5)) (g : (m : ZMod 5) = v*b) :
      Regular a b m u v :=
    ⟨1,a,b,m,by decide,(one_mul a).symm,(one_mul b).symm,(one_mul m).symm,hb,h,g⟩

  have combine {a b m c d n : ℕ} {u v r s : ZMod 5}
      (h : Regular a b m u v) (g : Regular c d n r s) :
      Regular (a*c) (b*d) (m*n) (u*r) (v*s) := by
    obtain ⟨t,x,y,j,ht,rfl,rfl,rfl,hy,hx,hj⟩ := h
    obtain ⟨k,z,w,l,hk,rfl,rfl,rfl,hw,hz,hl⟩ := g
    refine ⟨t*k,x*z,y*w,j*l,Nat.mul_pos ht hk,by ring,by ring,by ring,?_,?_,?_⟩
    · rw [Nat.cast_mul]
      exact mul_ne_zero hy hw
    · push_cast
      rw [hx,hz]
      ring
    push_cast
    rw [hj,hl]
    ring

  have chunks (p h : ℕ) :
      geom p (5*h) = (1+p^h+(p^h)^2+(p^h)^3+(p^h)^4)*geom p h ∧
      moment p (5*h) = (1+p^h+(p^h)^2+(p^h)^3+(p^h)^4)*moment p h +
        h*(p^h+2*(p^h)^2+3*(p^h)^3+4*(p^h)^4)*geom p h := by
    have app (a b : ℕ) :
        geom p (a+b) = geom p a + p^a*geom p b ∧
        moment p (a+b) = moment p a + p^a*(moment p b+a*geom p b) := OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1.append_sums p a b
    rw [show 5*h=h+h+h+h+h by omega,
      (app (h+h+h+h) h).1,(app (h+h+h+h) h).2,
      (app (h+h+h) h).1,(app (h+h+h) h).2,
      (app (h+h) h).1,(app (h+h) h).2,(app h h).1,(app h h).2]
    simp only [pow_add]
    constructor <;> ring

  have one_sum {p : ℕ} (hp : (p : ZMod 5) = 1) (t : ℕ) :
      (geom p t : ZMod 5) = t ∧
      2*(moment p t : ZMod 5) = (t : ZMod 5)*(t+1) := by
    induction t with
    | zero => simp [geom,moment]
    | succ t ih =>
      unfold geom moment at *
      rw [sum_range_succ,sum_range_succ]
      simp only [Nat.cast_add,Nat.cast_succ,Nat.cast_mul,Nat.cast_pow,hp,one_pow]
      constructor
      · simp only [ih.1]
      rw [mul_add,ih.2]
      ring

  have lift_one {p b : ℕ} (hp : (p : ZMod 5) = 1)
      (h : Regular (moment p b) (geom p b) b (3*((b : ZMod 5)+1)) 1) :
      Regular (moment p (5*b)) (geom p (5*b)) (5*b) (3*(((5*b:ℕ) : ZMod 5)+1)) 1 := by
    have pos : 1 ≤ p := Nat.pos_of_ne_zero (by intro eq;subst p;rw [Nat.cast_zero] at hp;exact (by decide : (0:ZMod 5) ≠ 1) hp)
    have dv : 5 ∣ p^b-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (one_le_pow₀ pos),Nat.cast_pow,hp,one_pow,Nat.cast_one,sub_self]
    obtain ⟨z,hz⟩ := dv
    have e : p^b = 1+5*z := by have := one_le_pow₀ (n:=b) pos;omega
    let c := 1+10*z+50*z^2+125*z^3+125*z^4
    let a := 2+30*z+175*z^2+475*z^3+500*z^4
    have vc : 1+p^b+(p^b)^2+(p^b)^3+(p^b)^4=5*c := by rw [e];unfold c;ring
    have va : p^b+2*(p^b)^2+3*(p^b)^3+4*(p^b)^4=5*a := by rw [e];unfold a;ring
    have cc : (c : ZMod 5) = 1 := by
      unfold c
      push_cast
      rw [show (10:ZMod 5)=0 by decide,show (50:ZMod 5)=0 by decide,
        show (125:ZMod 5)=0 by decide]
      ring
    have ca : (a : ZMod 5) = 2 := by
      unfold a
      push_cast
      rw [show (30:ZMod 5)=0 by decide,show (175:ZMod 5)=0 by decide,
        show (475:ZMod 5)=0 by decide,show (500:ZMod 5)=0 by decide]
      ring
    obtain ⟨d,x,y,j,hd,hx,hy,hj,ny,eq,mul⟩ := h
    refine ⟨5*d,c*x+b*a*y,c*y,j,Nat.mul_pos (by decide) hd,?_,?_,?_,?_,?_,?_⟩
    · rw [(chunks p b).2,vc,va,hx,hy]; ring
    · rw [(chunks p b).1,vc,hy]; ring
    · rw [hj];ring
    · rw [Nat.cast_mul,cc,one_mul]; exact ny
    · push_cast
      rw [cc,ca,eq]
      exact (by decide : ∀ s t : ZMod 5,
        1*(3*(s+1)*t)+s*2*t=3*(5*s+1)*(1*t)) _ _
    rw [Nat.cast_mul,cc,one_mul]
    exact mul

  have one {p : ℕ} (hp : (p : ZMod 5) = 1) (h : ℕ) (hh : 0 < h) :
      Regular (moment p h) (geom p h) h (3*((h : ZMod 5)+1)) 1 := by
    induction h using Nat.strong_induction_on with
    | h h ih =>
      by_cases v : (h : ZMod 5) = 0
      · obtain ⟨b,rfl⟩ := (ZMod.natCast_eq_zero_iff h 5).mp v
        exact lift_one hp (ih b (by omega) (by omega))
      have s := one_sum hp h
      apply of_unit
      · rwa [s.1]
      · rw [s.1]
        calc
          _ = 3*(2*(moment p h : ZMod 5)) := by
            rw [←mul_assoc,show (3:ZMod 5)*2=1 by decide,one_mul]
          _ = _ := by rw [s.2];ring
      rw [s.1,one_mul]

  have period {e : ℕ} (u : 4 ∣ e) (x : ZMod 5) : x*x^e=x := by
    obtain ⟨k,rfl⟩ := u
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,pow_add,←mul_assoc,ih]
      exact (by decide : ∀ t : ZMod 5,t*t^4=t) _

  let lengthResidue := fun p e : ℕ => if (p : ZMod 5)=1 then (1:ZMod 5) else e+1

  have factor {p e : ℕ} (l : 1 ≤ p) (u : 4 ∣ e) :
      Regular (moment p (e+1)) (geom p (e+1)) (e+1) (phase p e) (lengthResidue p e) := by
    by_cases hp : (p : ZMod 5) = 1
    · have a := one hp (e+1) (by omega)
      unfold lengthResidue
      rw [if_pos hp,show phase p e = 3*(((e+1:ℕ) : ZMod 5)+1) by
        unfold phase
        rw [hp,Nat.cast_add,Nat.cast_one]
        have aux : ∀ t : ZMod 5,1+slope 1*t=3*(t+1+1) := by unfold slope; decide
        exact aux _]
      exact a
    obtain ⟨a,b⟩ := telescoping l e
    have g := congrArg (fun x : ℕ => (x : ZMod 5)) a
    have m := congrArg (fun x : ℕ => (x : ZMod 5)) b
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (show 1≤p by omega),
      Nat.cast_pow] at g m
    change ((p:ZMod 5)-1)*(geom p (e+1):ZMod 5)+1 = (p:ZMod 5)*p^e at g
    change ((p:ZMod 5)-1)*(moment p (e+1):ZMod 5)+(geom p (e+1):ZMod 5) = (p:ZMod 5)*(((e:ZMod 5)+1)*p^e) at m
    rw [period u] at g
    have ge : (geom p (e+1) : ZMod 5)=1 :=
      (by decide : ∀ x y : ZMod 5,x≠1 → (x-1)*y+1=x → y=1) _ _ hp g
    apply of_unit
    · rw [ge]
      exact one_ne_zero
    · rw [ge, mul_left_comm (p:ZMod 5),period u] at m
      rw [ge,mul_one]
      have aux : ∀ x y j : ZMod 5, x≠1 →
          (x-1)*y+1=(j+1)*x → y=1+slope x*j := by unfold slope; decide +kernel
      exact aux _ _ _ hp m
    unfold lengthResidue
    rw [if_neg hp,ge,mul_one,Nat.cast_succ]

  have divide {a b t n : ℕ} {u v : ZMod 5} (h : Regular a b t u v)
      (eq : a+b=2*n*t) : u+1=2*n*v := by
    obtain ⟨d,x,y,z,hd,rfl,rfl,rfl,hy,hx,hz⟩ := h
    have sm : x+y=2*n*z := by
      apply Nat.eq_of_mul_eq_mul_left hd
      rw [mul_add,eq];ring
    have e := congrArg (fun x : ℕ => (x : ZMod 5)) sm
    push_cast at e
    apply mul_right_cancel₀ hy
    rw [add_mul,one_mul,←hx,e,hz]
    ring

  intro r p q a b j i f hr rp pq hb da db dj di df M G S A B Z eq
  have t := combine (combine (combine (combine (factor (by decide : 1 ≤ 3) da)
    (factor (by decide : 1 ≤ 5) db)) (factor (show 1 ≤ r by omega) dj))
    (factor (show 1 ≤ p by omega) di)) (factor (show 1 ≤ q by omega) df)
  have u := divide (n:=3^a*5^b*r^j*p^i*q^f) t (by
    change A*M q f + B*G q f = _
    rw [eq]
    unfold Z S
    ring)
  have five : ((3^a*5^b*r^j*p^i*q^f:ℕ) : ZMod 5) = 0 := by
    push_cast
    rw [show (5:ZMod 5) = 0 by decide,zero_pow hb.ne']
    ring
  rw [five,mul_zero,zero_mul] at u
  exact u

def H1 : Prop := ∀ p a b j i f : ℕ,
  let r : ℕ := 17
  p ≤ 317 →
  let M := fun x k : ℕ => ∑ t ∈ range (k+1), x^t*(t+1)
  let G := fun x k : ℕ => ∑ t ∈ range (k+1), x^t
  let S := fun x k : ℕ => (k+1)*x^k
  let A := M 3 a*M 5 b*M r j*M p i
  let B := G 3 a*G 5 b*G r j*G p i
  let Z := S 3 a*S 5 b*S r j*S p i
  let T := (f+1)*(2*Z)-((f+1)*A+B)
  let q := (f*A+B-1)/T+1
  0 < T →
  r < p → p < q → p.Prime → q.Prime →
  16*(r-1)*(p-1)*(q-1) < 15*r*p*q →
  4 ≤ a → 4 ∣ a → 8 ≤ b → 4 ∣ b → (b%12=0 ∨ b%12=8) →
  8 ≤ j → 4 ∣ j → (j%12=0 ∨ j%12=8 ∧ r%9≠7) →
  8 ≤ i → 4 ∣ i → (i%12=0 ∨ i%12=8 ∧ p%9≠7) →
  8 ≤ f → 4 ∣ f → (f%12=0 ∨ f%12=8 ∧ q%9≠7) →
  ((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1)*(f/2+1))%8 = 1 →
  3^a*5^b*r^j*p^i*q^f < 2^7345 →
  q < 2^291 →
  (q ≤ 317 → 3^a*5^b*r^j*p^i*q^f < 2^2746) →
  q ≤ (15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)^4 →
  3^a*5^b*r^j*p^i*q^f ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)*(q-1)^2)^31 →
  (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D 5 b t*(D r j t*(D p i t*D q f t))))) →
  let slope := fun r : ZMod 5 =>
    if r=0 then (0 : ZMod 5) else if r=2 then 2 else if r=3 then 4 else 3
  let phase := fun p e : ℕ => 1+slope p*e
  phase 3 a*phase 5 b*phase r j*phase p i*phase q f + 1 = 0 →
  A*M q f + B*G q f ≠ 2*(Z*S q f)

def H2 : Prop := ∀ p a b j i f : ℕ,
  let r : ℕ := 19
  p ≤ 151 →
  let M := fun x k : ℕ => ∑ t ∈ range (k+1), x^t*(t+1)
  let G := fun x k : ℕ => ∑ t ∈ range (k+1), x^t
  let S := fun x k : ℕ => (k+1)*x^k
  let A := M 3 a*M 5 b*M r j*M p i
  let B := G 3 a*G 5 b*G r j*G p i
  let Z := S 3 a*S 5 b*S r j*S p i
  let T := (f+1)*(2*Z)-((f+1)*A+B)
  let q := (f*A+B-1)/T+1
  0 < T →
  r < p → p < q → p.Prime → q.Prime →
  16*(r-1)*(p-1)*(q-1) < 15*r*p*q →
  4 ≤ a → 4 ∣ a → 8 ≤ b → 4 ∣ b → (b%12=0 ∨ b%12=8) →
  8 ≤ j → 4 ∣ j → (j%12=0 ∨ j%12=8 ∧ r%9≠7) →
  8 ≤ i → 4 ∣ i → (i%12=0 ∨ i%12=8 ∧ p%9≠7) →
  8 ≤ f → 4 ∣ f → (f%12=0 ∨ f%12=8 ∧ q%9≠7) →
  ((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1)*(f/2+1))%8 = 1 →
  3^a*5^b*r^j*p^i*q^f < 2^7134 →
  q < 2^283 →
  (q ≤ 317 → 3^a*5^b*r^j*p^i*q^f < 2^2676) →
  q ≤ (15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)^4 →
  3^a*5^b*r^j*p^i*q^f ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)*(q-1)^2)^31 →
  (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D 5 b t*(D r j t*(D p i t*D q f t))))) →
  let slope := fun r : ZMod 5 =>
    if r=0 then (0 : ZMod 5) else if r=2 then 2 else if r=3 then 4 else 3
  let phase := fun p e : ℕ => 1+slope p*e
  phase 3 a*phase 5 b*phase r j*phase p i*phase q f + 1 = 0 →
  A*M q f + B*G q f ≠ 2*(Z*S q f)

def H3 : Prop := ∀ p a b j i f : ℕ,
  let r : ℕ := 23
  p ≤ 83 →
  let M := fun x k : ℕ => ∑ t ∈ range (k+1), x^t*(t+1)
  let G := fun x k : ℕ => ∑ t ∈ range (k+1), x^t
  let S := fun x k : ℕ => (k+1)*x^k
  let A := M 3 a*M 5 b*M r j*M p i
  let B := G 3 a*G 5 b*G r j*G p i
  let Z := S 3 a*S 5 b*S r j*S p i
  let T := (f+1)*(2*Z)-((f+1)*A+B)
  let q := (f*A+B-1)/T+1
  0 < T →
  r < p → p < q → p.Prime → q.Prime →
  16*(r-1)*(p-1)*(q-1) < 15*r*p*q →
  4 ≤ a → 4 ∣ a → 8 ≤ b → 4 ∣ b → (b%12=0 ∨ b%12=8) →
  8 ≤ j → 4 ∣ j → (j%12=0 ∨ j%12=8 ∧ r%9≠7) →
  8 ≤ i → 4 ∣ i → (i%12=0 ∨ i%12=8 ∧ p%9≠7) →
  8 ≤ f → 4 ∣ f → (f%12=0 ∨ f%12=8 ∧ q%9≠7) →
  ((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1)*(f/2+1))%8 = 1 →
  3^a*5^b*r^j*p^i*q^f < 2^6992 →
  q < 2^277 →
  (q ≤ 317 → 3^a*5^b*r^j*p^i*q^f < 2^2629) →
  q ≤ (15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)^4 →
  3^a*5^b*r^j*p^i*q^f ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)*(q-1)^2)^31 →
  (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D 5 b t*(D r j t*(D p i t*D q f t))))) →
  let slope := fun r : ZMod 5 =>
    if r=0 then (0 : ZMod 5) else if r=2 then 2 else if r=3 then 4 else 3
  let phase := fun p e : ℕ => 1+slope p*e
  phase 3 a*phase 5 b*phase r j*phase p i*phase q f + 1 = 0 →
  A*M q f + B*G q f ≠ 2*(Z*S q f)

def H4 : Prop := ∀ p a b j i f : ℕ,
  let r : ℕ := 29
  p ≤ 59 →
  let M := fun x k : ℕ => ∑ t ∈ range (k+1), x^t*(t+1)
  let G := fun x k : ℕ => ∑ t ∈ range (k+1), x^t
  let S := fun x k : ℕ => (k+1)*x^k
  let A := M 3 a*M 5 b*M r j*M p i
  let B := G 3 a*G 5 b*G r j*G p i
  let Z := S 3 a*S 5 b*S r j*S p i
  let T := (f+1)*(2*Z)-((f+1)*A+B)
  let q := (f*A+B-1)/T+1
  0 < T →
  r < p → p < q → p.Prime → q.Prime →
  16*(r-1)*(p-1)*(q-1) < 15*r*p*q →
  4 ≤ a → 4 ∣ a → 8 ≤ b → 4 ∣ b → (b%12=0 ∨ b%12=8) →
  8 ≤ j → 4 ∣ j → (j%12=0 ∨ j%12=8 ∧ r%9≠7) →
  8 ≤ i → 4 ∣ i → (i%12=0 ∨ i%12=8 ∧ p%9≠7) →
  8 ≤ f → 4 ∣ f → (f%12=0 ∨ f%12=8 ∧ q%9≠7) →
  ((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1)*(f/2+1))%8 = 1 →
  3^a*5^b*r^j*p^i*q^f < 2^6940 →
  q < 2^275 →
  (q ≤ 317 → 3^a*5^b*r^j*p^i*q^f < 2^2612) →
  q ≤ (15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)^4 →
  3^a*5^b*r^j*p^i*q^f ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)*(q-1)^2)^31 →
  (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D 5 b t*(D r j t*(D p i t*D q f t))))) →
  let slope := fun r : ZMod 5 =>
    if r=0 then (0 : ZMod 5) else if r=2 then 2 else if r=3 then 4 else 3
  let phase := fun p e : ℕ => 1+slope p*e
  phase 3 a*phase 5 b*phase r j*phase p i*phase q f + 1 = 0 →
  A*M q f + B*G q f ≠ 2*(Z*S q f)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 r p a b j i f cases M G S A B Z T q ht _ rp pq _ pp qp phi
    a0 da hb db mb hj dj mj hi di mi hf df mf eight h ub th eq
  have ha : 4 ≤ a := by omega
  have hr : 17 ≤ r := by omega
  have box := bound_fourth hr rp pq pp qp phi ha hb hj hi hf h ub cases eq
  have last := q_ceiling hr rp pq hf th
  have res := residue_five r p q a b j i f hr rp pq (by omega) da db dj di df eq
  rcases box with ⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩
  · have lp := gap (a:=18) (b:=19) pp rp (by decide +kernel)
    have mq := gap (a:=20) (b:=23) qp (lp.trans_lt pq) (by decide +kernel)
    obtain ⟨size,top,small⟩ := sizes hr rp pq hf h ub th lp mq z
      408 424 452 7375 7348 7345 2973 2762 2746 6812 6763 291 (by decide +kernel)
    exact h1 p a b j i f z ht rp pq pp qp phi ha da hb db mb hj dj mj hi di mi hf df mf
      eight size top small last ub th res eq
  · have lp := gap (a:=20) (b:=23) pp rp (by decide +kernel)
    have mq := gap (a:=24) (b:=29) qp (lp.trans_lt pq) (by decide +kernel)
    obtain ⟨size,top,small⟩ := sizes hr rp pq hf h ub th lp mq z
      424 452 485 7183 7138 7134 2910 2693 2676 6614 6565 283 (by decide +kernel)
    exact h2 p a b j i f z ht rp pq pp qp phi ha da hb db mb hj dj mj hi di mi hf df mf
      eight size top small last ub th res eq
  · have lp := gap (a:=24) (b:=29) pp rp (by decide +kernel)
    have mq := gap (a:=30) (b:=31) qp (lp.trans_lt pq) (by decide +kernel)
    obtain ⟨size,top,small⟩ := sizes hr rp pq hf h ub th lp mq z
      452 485 495 7054 6997 6992 2867 2647 2629 6477 6428 277 (by decide +kernel)
    exact h3 p a b j i f z ht rp pq pp qp phi ha da hb db mb hj dj mj hi di mi hf df mf
      eight size top small last ub th res eq
  · have lp := gap (a:=30) (b:=31) pp rp (by decide +kernel)
    have mq := gap (a:=32) (b:=37) qp (lp.trans_lt pq) (by decide +kernel)
    obtain ⟨size,top,small⟩ := sizes hr rp pq hf h ub th lp mq z
      485 495 520 7007 6946 6940 2851 2630 2612 6433 6384 275 (by decide +kernel)
    exact h4 p a b j i f z ht rp pq pp qp phi ha da hb db mb hj dj mj hi di mi hf df mf
      eight size top small last ub th res eq

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1
