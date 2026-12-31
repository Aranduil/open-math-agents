import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @a458312

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
For each choice of the first four prime powers, the last prime
is a divisor of A+B. In the converse direction the two differences

  R = |A-(q-1)B|,   L = |qA-(q-1)2Z|

determine the exponent without a search. The weighted equation
gives L(f+1)q^f = R(1+q+...+q^f). Both distances are positive:
A is odd and q-1 is even. The exact quotient follows by bounding
the remainder after multiplying this identity by q-1.

In fact q^f divides R, so q^f ≤ R < qA and q^7 < A. The four
subproblems retain the small prime factors of A+B that pass both
bounds. They cover all 28 choices of p, separated by the cost
of checking their exponent ranges.
-/

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a459592
lemma odd_moment {p e : ℕ} (po : Odd p) (h : 4 ∣ e) : Odd (∑ t ∈ range (e+1), p^t*(t+1)) := by
  let moment := fun x n : ℕ => ∑ t ∈ range n, x^t*(t+1)
  let geom := fun x n : ℕ => ∑ t ∈ range n, x^t
  change Odd (moment p (e+1))
  have g : Even (geom p 4) := by
    simp only [geom,sum_range_succ,sum_range_zero,zero_add]
    exact (((show Odd (p^0) from po.pow).add_odd (show Odd (p^1) from po.pow)).add_odd (show Odd (p^2) from po.pow)).add_odd (show Odd (p^3) from po.pow)
  have a : Even (moment p 4) := by
    simp only [moment,sum_range_succ,sum_range_zero,zero_add]
    have o₁ : Odd (p^0*(0+1)) := (show Odd (p^0) from po.pow).mul odd_one
    have e₂ := (show Even (1+1:ℕ) by decide).mul_left (p^1)
    have o₃ := (show Odd (p^2) from po.pow).mul (show Odd (2+1:ℕ) by decide)
    have e₄ := (show Even (3+1:ℕ) by decide).mul_left (p^3)
    exact ((o₁.add_even e₂).add_odd o₃).add e₄
  obtain ⟨k,rfl⟩ := h
  induction k with
  | zero => simp [moment]
  | succ k ih =>
    have h : moment p (4*k+1+4) = moment p (4*k+1) +
        p^(4*k+1)*(moment p 4+(4*k+1)*geom p 4) :=
      (OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1.append_sums p (4*k+1) 4).2
    rw [show 4*(k+1)+1 = (4*k+1)+4 by omega, h]
    exact ih.add_even ((a.add (g.mul_left _)).mul_left _)

-- Source: https://github.com/a458312/open-math-agents/blob/e954cc46d0c6b462ed41abdbb49e9ccf445791bc/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.lean
-- Credit: @a458312
-- The recovery argument of the case with third prime 23, extended to bound q^f.
lemma identities {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (p-1)*(∑ t ∈ range (e+1),p^t)+1=p*p^e ∧
    (p-1)*(∑ t ∈ range (e+1),p^t*(t+1))+(∑ t ∈ range (e+1),p^t)=p*((e+1)*p^e) := by
  induction e with
  | zero => simp [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  | succ e ih =>
    obtain ⟨a,b⟩ := ih
    rw [sum_range_succ (fun j => p^j) (e+1),sum_range_succ (fun j => p^j*(j+1)) (e+1),
      pow_succ]
    have d := Nat.sub_add_cancel (show 1 ≤ p by omega)
    constructor
    · linarith only [a,congrArg (fun x : ℕ => p*p^e*x) d]
    · linarith only [b,congrArg (fun x : ℕ => p*(e+1)*p^e*x) d,
        congrArg (fun x : ℕ => p*p^e*x) d]

lemma positive_sum {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : 0 < (∑ t ∈ range (e+1),p^t) := by
  rw [sum_range_succ]
  exact (pow_pos (show 0 < p by omega) e).trans_le (Nat.le_add_left _ _)

lemma space {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : e+2 ≤ p*p^e := by
  induction e with
  | zero => simpa
  | succ e ih =>
    rw [pow_succ,← mul_assoc]
    exact (by omega : e+1+2 ≤ (e+2)*2).trans (Nat.mul_le_mul ih hp)

lemma relation {A B C p h X M G : ℕ}
    (l : (p-1)*M+G=p*(h*X)) (dp : 0 < p-1) :
    B*M+C*G=A*(h*X) ↔
      (p*B)*(h*X)+(p-1)*C*G=(p-1)*A*(h*X)+B*G := by
  constructor
  · intro eq
    linarith only [congrArg (fun q : ℕ => (p-1)*q) eq,congrArg (fun q : ℕ => B*q) l]
  intro eq
  apply Nat.eq_of_mul_eq_mul_left dp
  linarith only [eq,congrArg (fun q : ℕ => B*q) l]

lemma two_distances {A B C p h X G : ℕ}
    (ne : B ≠ (p-1)*C)
    (eq : (p*B)*(h*X)+(p-1)*C*G=(p-1)*A*(h*X)+B*G) :
    0 < Nat.dist B ((p-1)*C) ∧
    Nat.dist (p*B) ((p-1)*A)*(h*X)=Nat.dist B ((p-1)*C)*G := by
  rw [← Nat.dist_mul_right,← Nat.dist_mul_right]
  unfold Nat.dist
  omega

lemma divide_exact {p h X G L R : ℕ} (dp : 0 < p-1) (hp : 0 < h)
    (xp : 0 < X) (gp : 0 < G) (rp : 0 < R)
    (space₀ : h+1 ≤ p*X) (geo : (p-1)*G+1=p*X) (cut : L*(h*X)=R*G) :
    0 < L ∧ h=(p*R-1)/((p-1)*L) ∧ R=X*(p*R-((p-1)*L)*h) := by
  have lp : 0 < L := Nat.pos_of_mul_pos_right (cut.symm ▸ (Nat.mul_pos rp gp) : 0 < L*(h*X))
  let D := (p-1)*L
  have cp : 0 < D := Nat.mul_pos dp lp
  have line : D*h*X+R=p*R*X := by
    unfold D
    linarith only [congrArg (fun z : ℕ => (p-1)*z) cut,
      congrArg (fun z : ℕ => R*z) geo]
  have lt : D*h < p*R := lt_of_mul_lt_mul_right (by omega : D*h*X < p*R*X) (Nat.zero_le _)
  have pay : R ≤ D*X := by
    apply Nat.le_of_mul_le_mul_left _ hp
    unfold D
    linarith only [congrArg (fun z : ℕ => (p-1)*z) cut,
      Nat.mul_le_mul_left R (show h ≤ (p-1)*G by omega)]
  have up : p*R ≤ (h+1)*D := by
    apply Nat.le_of_mul_le_mul_right _ xp
    linarith only [line,pay]
  change 0 < L ∧ h=(p*R-1)/D ∧ R=X*(p*R-D*h)
  refine ⟨lp,le_antisymm ((Nat.le_div_iff_mul_le cp).mpr ?_)
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul cp).mpr ?_)),?_⟩
  · rw [mul_comm];omega
  · change p*R-1 < (h+1)*D
    omega
  · linarith only [line,congrArg (fun z : ℕ => X*z) (Nat.sub_add_cancel lt.le)]

/-- Divisibility by a prime and the exact exponent, using only the prefix. -/
lemma recover_last {A B Z q f : ℕ} (hq : q.Prime) (lq : 2 < q) (hf : 0 < f) (oa : Odd A)
    (eq : A*(∑ t ∈ range (f+1),q^t*(t+1)) + B*(∑ t ∈ range (f+1),q^t) =
      2*(Z*((f+1)*q^f))) :
    let R := Nat.dist A ((q-1)*B)
    let L := Nat.dist (q*A) ((q-1)*(2*Z))
    q ∈ (A+B).primeFactors ∧ 0 < R ∧ 0 < L ∧ q^f ∣ R ∧ f=(q*R-1)/((q-1)*L)-1 := by
  have ne : A ≠ (q-1)*B := by
    have u := hq.odd_of_ne_two (by omega)
    have v : Even (q-1) := by
      obtain ⟨k,hk⟩ := u
      exact ⟨k,by omega⟩
    exact fun e => (Nat.not_even_iff_odd.mpr oa) (e.symm ▸ v.mul_right B)
  have dp : 0 < q-1 := Nat.sub_pos_of_lt hq.one_lt
  have facts := identities hq.two_le f
  rw [← mul_assoc 2 Z] at eq
  have step := (relation facts.2 dp).mp eq
  obtain ⟨rp,cut⟩ := two_distances ne step
  obtain ⟨lp,recov,divis⟩ := divide_exact dp (Nat.succ_pos f) (pow_pos hq.pos f)
    (positive_sum hq.two_le f) rp (space hq.two_le f) facts.1 cut
  refine ⟨Nat.mem_primeFactors.mpr ⟨hq,?_,?_⟩,rp,lp,⟨_,divis⟩,by omega⟩
  · have sub : (q-1)*B+B=q*B := by
      rw [← Nat.succ_mul, show (q-1).succ=q by omega]
    have dv : q ∣ Nat.dist A ((q-1)*B) :=
      divis.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self q hf.ne') _
    obtain ⟨k,hk⟩ := dv
    unfold Nat.dist at hk
    rcases le_total ((q-1)*B) A with t|t
    · exact ⟨B+k,by rw [mul_add];omega⟩
    exact ⟨B-k,by rw [Nat.mul_sub];omega⟩
  obtain ⟨n,hn⟩ := oa
  omega

lemma compare_sums (x e : ℕ) : (∑ t ∈ range (e+1),x^t) ≤
    ∑ t ∈ range (e+1),x^t*(t+1) :=
  Finset.sum_le_sum fun t _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos t)

/-- Bounding the prime before forming its power also bounds the largest possible exponent. -/
lemma prefix_bound {A B q f : ℕ} (h : B ≤ A) (qp : 2 < q) (e : 8 ≤ f)
    (rp : 0 < Nat.dist A ((q-1)*B)) (dv : q^f ∣ Nat.dist A ((q-1)*B)) :
    q^7 < A ∧ q^f ≤ Nat.dist A ((q-1)*B) := by
  have ap : 0 < A := by
    by_contra! h₀
    rw [show A=0 by omega,show B=0 by omega,mul_zero] at rp
    exact (by decide : ¬0 < Nat.dist 0 0) rp
  have w : (q-1)*A+A=q*A := by
    rw [← Nat.succ_mul, show (q-1).succ=q by omega]
  have z : A ≤ (q-1)*A := Nat.le_mul_of_pos_left _ (by omega)
  have v := Nat.mul_le_mul_left (q-1) h
  have lt : Nat.dist A ((q-1)*B) < q*A := by
    unfold Nat.dist
    omega
  have le := Nat.le_of_dvd rp dv
  refine ⟨?_,le⟩
  have bound : q^8 < q*A :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0 < q) e) (lt_of_le_of_lt le lt)
  rw [show q^8=q*q^7 by ring] at bound
  exact lt_of_mul_lt_mul_left bound (Nat.zero_le _)

def H1 : Prop := ∀ p a b j i : ℕ,
  p ≤ 47 →
  let r : ℕ := 19
  p ≤ 151 →
  let M := fun x k : ℕ => ∑ t ∈ range (k+1), x^t*(t+1)
  let G := fun x k : ℕ => ∑ t ∈ range (k+1), x^t
  let S := fun x k : ℕ => (k+1)*x^k
  let A := M 3 a*M 5 b*M r j*M p i
  let B := G 3 a*G 5 b*G r j*G p i
  let Z := S 3 a*S 5 b*S r j*S p i
  ∀ q ∈ (A+B).primeFactors,
  let R := Nat.dist A ((q-1)*B)
  let L := Nat.dist (q*A) ((q-1)*(2*Z))
  let f := (q*R-1)/((q-1)*L)-1
  q^7 < A → q^f ≤ R →
  r < p → p < q → p.Prime →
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

def H2 : Prop := ∀ p a b j i : ℕ,
  (47 < p ∧ p ≤ 59) →
  let r : ℕ := 19
  p ≤ 151 →
  let M := fun x k : ℕ => ∑ t ∈ range (k+1), x^t*(t+1)
  let G := fun x k : ℕ => ∑ t ∈ range (k+1), x^t
  let S := fun x k : ℕ => (k+1)*x^k
  let A := M 3 a*M 5 b*M r j*M p i
  let B := G 3 a*G 5 b*G r j*G p i
  let Z := S 3 a*S 5 b*S r j*S p i
  ∀ q ∈ (A+B).primeFactors,
  let R := Nat.dist A ((q-1)*B)
  let L := Nat.dist (q*A) ((q-1)*(2*Z))
  let f := (q*R-1)/((q-1)*L)-1
  q^7 < A → q^f ≤ R →
  r < p → p < q → p.Prime →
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

def H3 : Prop := ∀ p a b j i : ℕ,
  (59 < p ∧ p ≤ 71) →
  let r : ℕ := 19
  p ≤ 151 →
  let M := fun x k : ℕ => ∑ t ∈ range (k+1), x^t*(t+1)
  let G := fun x k : ℕ => ∑ t ∈ range (k+1), x^t
  let S := fun x k : ℕ => (k+1)*x^k
  let A := M 3 a*M 5 b*M r j*M p i
  let B := G 3 a*G 5 b*G r j*G p i
  let Z := S 3 a*S 5 b*S r j*S p i
  ∀ q ∈ (A+B).primeFactors,
  let R := Nat.dist A ((q-1)*B)
  let L := Nat.dist (q*A) ((q-1)*(2*Z))
  let f := (q*R-1)/((q-1)*L)-1
  q^7 < A → q^f ≤ R →
  r < p → p < q → p.Prime →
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

def H4 : Prop := ∀ p a b j i : ℕ,
  71 < p →
  let r : ℕ := 19
  p ≤ 151 →
  let M := fun x k : ℕ => ∑ t ∈ range (k+1), x^t*(t+1)
  let G := fun x k : ℕ => ∑ t ∈ range (k+1), x^t
  let S := fun x k : ℕ => (k+1)*x^k
  let A := M 3 a*M 5 b*M r j*M p i
  let B := G 3 a*G 5 b*G r j*G p i
  let Z := S 3 a*S 5 b*S r j*S p i
  ∀ q ∈ (A+B).primeFactors,
  let R := Nat.dist A ((q-1)*B)
  let L := Nat.dist (q*A) ((q-1)*(2*Z))
  let f := (q*R-1)/((q-1)*L)-1
  q^7 < A → q^f ≤ R →
  r < p → p < q → p.Prime →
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

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 12500 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ h₄ p a b j i f r lp M G S A B Z T q _ rp pq pp qp ab
    al a4 bl b4 br jl j4 jr il i4 ir fl f4 fr mod8 size hq early big nlim bound
    slope phase res eq
  have high : 19 < p := rp
  have oddA : Odd A :=
    (((odd_moment (by decide : Odd 3) a4).mul (odd_moment (by decide : Odd 5) b4)).mul
      (odd_moment (by decide : Odd 19) j4)).mul (odd_moment (pp.odd_of_ne_two (by omega)) i4)
  obtain ⟨candidate,rpos,_,dv,value⟩ :=
    recover_last (Z:=Z) (B:=B) (f:=f) qp (by omega) (by omega) oddA eq
  have ba : B ≤ A :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (compare_sums 3 a) (compare_sums 5 b))
      (compare_sums 19 j)) (compare_sums p i)
  have bd := prefix_bound ba (by omega : 2 < q) fl rpos dv
  have span : p ≤ 47 ∨ (47 < p ∧ p ≤ 59) ∨ (59 < p ∧ p ≤ 71) ∨ 71 < p := by omega
  suffices enough :
    q^7 < A → q^f ≤ Nat.dist A ((q-1)*B) →
      r < p → p < q → p.Prime →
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
      A*M q f + B*G q f ≠ 2*(Z*S q f) by
    exact enough bd.1 bd.2 rp pq pp ab al a4 bl b4 br jl j4 jr il i4 ir fl f4 fr mod8
      size hq early big nlim bound res eq
  rw [value]
  rcases span with c|c|c|c
  · exact h₁ p a b j i c lp q candidate
  · exact h₂ p a b j i c lp q candidate
  · exact h₃ p a b j i c lp q candidate
  exact h₄ p a b j i c lp q candidate

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
