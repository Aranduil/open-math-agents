import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1

-- Step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H2.R1.H1: hypothesis H1 of reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H2.R1
-- Credit: @a458312

/- Remove the last prime, then split the other powers by magnitude.
The loss in each first moment bounds the next exponent from below.
An integer discrepancy and the available exponent product bound the
least remaining power from above. The Euclidean algorithm only selects
a multiplier: every resulting bound follows from an integer inequality.
The finite checks use ordinary kernel reduction. -/

/- Products over the seven smaller primes and over their subsets. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

def X (e : ℕ → ℕ) (i : ℕ) := i^e i
def H (e : ℕ → ℕ) (i : ℕ) := e i + 1
def Z (e : ℕ → ℕ) (i : ℕ) := H e i*X e i
def M (e : ℕ → ℕ) (i : ℕ) := ∑ j ∈ range (e i+1),i^j*(j+1)
def G (e : ℕ → ℕ) (i : ℕ) := ∑ j ∈ range (e i+1),i^j
def C (e : ℕ → ℕ) (i : ℕ) := H e i*(i-1)-1
def R (s : Finset ℕ) := ∏ i ∈ s,i
def F (s : Finset ℕ) := ∏ i ∈ s,(i-1)
def T (s : Finset ℕ) (e : ℕ → ℕ) := ∏ i ∈ s,H e i
def N (s : Finset ℕ) (e : ℕ → ℕ) := ∏ i ∈ s,X e i
def A (s : Finset ℕ) (e : ℕ → ℕ) := ∏ i ∈ s,M e i
def Y (s : Finset ℕ) (e : ℕ → ℕ) := ∏ i ∈ s,G e i
def ZP (s : Finset ℕ) (e : ℕ → ℕ) := ∏ i ∈ s,Z e i

def balanced (s : Finset ℕ) (e : ℕ → ℕ) := A s e + Y s e = 2*ZP s e

lemma powers {e : ℕ → ℕ} {i : ℕ} (low : 5 ≤ i) :
    (i-1)^2 * M e i = i*C e i*X e i + 1 ∧
    (i-1)^2 * G e i + (i-1) = i*(i-1)*X e i :=
  local_facts.2.2.2.1 (by omega : 2 ≤ i) (e i)

lemma identities {e : ℕ → ℕ} {i : ℕ} (low : 5 ≤ i) :
    (i-1)*G e i + 1 = i*X e i ∧ (i-1)*M e i + G e i = i*Z e i :=
  local_facts.1 (by omega : 2 ≤ i) (e i)

lemma posX {e : ℕ → ℕ} {i : ℕ} (low : 5 ≤ i) : 0 < X e i :=
  pow_pos (by omega) _

lemma posC {e : ℕ → ℕ} {i : ℕ} (low : 5 ≤ i) (he : 2 ≤ e i) :
    0 < C e i ∧ 2*(i-1) ≤ C e i := by
  have z : 3 ≤ H e i := by unfold H;omega
  have g := Nat.mul_le_mul_right (i-1) z
  unfold C
  omega


lemma z_id (s : Finset ℕ) (e : ℕ → ℕ) : ZP s e=T s e*N s e := by
  unfold ZP T N Z
  exact prod_mul_distrib

lemma pos_values {s : Finset ℕ} {e : ℕ → ℕ} (h : ∀ i ∈ s,5 ≤ i) :
    0 < R s ∧ 0 < F s ∧ 0 < N s e ∧ 0 < T s e := by
  exact ⟨prod_pos fun i hi => by have := h i hi;omega,
    prod_pos fun i hi => by have := h i hi;omega,
    prod_pos fun i hi => posX (h i hi),prod_pos fun _ _ => Nat.succ_pos _⟩

lemma mg_pos {e : ℕ → ℕ} {i : ℕ} (hi : 5 ≤ i) (hp : 0 < e i) :
    Z e i < M e i ∧ X e i < G e i ∧ G e i ≤ Z e i := by
  exact local_facts.2.2.1 (p:=i) (by omega) hp

lemma y_bound {s : Finset ℕ} {e : ℕ → ℕ} (h : ∀ i ∈ s,5 ≤ i) :
    F s*Y s e ≤ R s*N s e := by
  unfold F R N Y
  rw [← prod_mul_distrib,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi =>
    le_of_add_le_left (identities (e:=e) (h i hi)).1.le

end OddEight

/- Control of a whole product by the reciprocal losses of each factor. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma mean_cost {s : Finset ℕ} (x : ℕ → ℕ) {W P : ℕ} (h : ∀ i ∈ s,0 < x i)
    (b : W*((∏ i ∈ s,x i)+(∑ i ∈ s,∏ j ∈ s.erase i,x j)) ≤ P*(∏ i ∈ s,x i)) :
    (s.card*W)^s.card ≤ (P-W)^s.card*(∏ i ∈ s,x i) := by
  let z (i : ℕ) := ∏ j ∈ s.erase i,x j
  let U := ∏ i ∈ s,x i
  have pos : 0 < U := prod_pos h
  have sm : W*(∑ i ∈ s,z i) ≤ (P-W)*U := by
    change W*(U+(∑ i ∈ s,z i)) ≤ P*U at b
    have d := Nat.mul_le_mul_right U (show P ≤ P-W+W by omega)
    linarith only [b,d]
  have pay : (∏ i ∈ s,s.card*W*z i) ≤ ((P-W)*U)^s.card := by
    apply product_at_most_mean
    rw [← mul_sum,mul_assoc]
    exact Nat.mul_le_mul_left _ sm
  have idn : U*(∏ i ∈ s,z i)=U^s.card := by
    calc
      _ = ∏ i ∈ s,x i*z i := (prod_mul_distrib).symm
      _ = ∏ _i ∈ s,U := prod_congr rfl fun _ hi => mul_prod_erase s x hi
      _ = _ := prod_const _
  rw [prod_mul_distrib,prod_const,mul_pow (P-W) U] at pay
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos s.card)
  calc
    _ = U*((s.card*W)^s.card*(∏ i ∈ s,z i)) := by rw [← idn];ring
    _ ≤ U*((P-W)^s.card*U^s.card) := Nat.mul_le_mul_left _ pay
    _ = _ := by change _ = (P-W)^s.card*U*U^s.card;ring

lemma term_average (e : ℕ → ℕ) (i : ℕ) : M e i ≤ H e i*G e i := by
  unfold M G H
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  rw [mul_comm (i^j)]
  exact Nat.mul_le_mul_right _ (mem_range.mp hj)

lemma weighted_cost {s : Finset ℕ} {e : ℕ → ℕ} (h : ∀ i ∈ s,5 ≤ i) :
    let x (i : ℕ) := H e i*(i-1)
    let L := ∏ i ∈ s,x i
    (L+(∑ i ∈ s,∏ j ∈ s.erase i,x j))*(F s*(∏ i ∈ s,M e i)) ≤
      L*(R s*(∏ i ∈ s,Z e i)) := by
  intro x L
  let z (i : ℕ) := ∏ j ∈ s.erase i,x j
  have part (i : ℕ) (hi : i ∈ s) :
      (L+z i)*((i-1)*M e i) ≤ L*(i*Z e i) := by
    have idn : H e i*(i-1)*z i=L := mul_prod_erase s x hi
    have c := identities (e:=e) (h i hi)
    rw [← c.2]
    linarith only [Nat.mul_le_mul_left (z i*(i-1)) (term_average e i),
      congrArg (fun w : ℕ => w*G e i) idn]
  have p (i : ℕ) (hi : i ∈ s) : (i-1)*M e i ≤ i*Z e i :=
    le_of_add_le_left (identities (e:=e) (h i hi)).2.le
  have u := additive_loss s (fun i => (i-1)*M e i) (fun i => i*Z e i) z L p part
  rw [prod_mul_distrib,prod_mul_distrib] at u
  exact u

end OddEight

/- Lower bounds for the total moment give lower bounds for the number of divisors. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma budget_of_fraction {s l r : Finset ℕ} {e : ℕ → ℕ} {a b : ℕ}
    (lo : ∀ i ∈ s,5 ≤ i) (tax : a*ZP s e ≤ b*A s e)
    (d : Disjoint l r) (u : l ∪ r=s) :
    let w := a*ZP l e*F r
    let k := b*A l e*R r
    (r.card*w)^r.card ≤ (k-w)^r.card*(T r e*F r) := by
  intro w k
  have sub : r ⊆ s := u ▸ subset_union_right
  have good (i : ℕ) (hi : i ∈ r) := lo i (sub hi)
  let x (i : ℕ) := H e i*(i-1)
  let L := ∏ i ∈ r,x i
  let J := L+(∑ i ∈ r,∏ j ∈ r.erase i,x j)
  have pay : J*(F r*A r e) ≤ L*(R r*ZP r e) := weighted_cost good
  have lp : 0 < ZP r e := by
    obtain ⟨_,_,n,t⟩ := pos_values (e:=e) good
    rw [z_id];exact Nat.mul_pos t n
  have m : A s e=A l e*A r e := by unfold A;rw [← u,prod_union d]
  have z : ZP s e=ZP l e*ZP r e := by unfold ZP;rw [← u,prod_union d]
  rw [z,m] at tax
  have c : w*J ≤ k*L := by
    apply Nat.le_of_mul_le_mul_right _ lp
    unfold w k
    linarith only [Nat.mul_le_mul_left (F r*J) tax,
      Nat.mul_le_mul_left (b*A l e) pay]
  have p (i : ℕ) (hi : i ∈ r) : 0 < x i :=
    Nat.mul_pos (Nat.succ_pos _) (by have := good i hi;omega)
  have result := mean_cost x p c
  rw [show (∏ i ∈ r,x i)=T r e*F r from prod_mul_distrib] at result
  exact result

lemma individual_share {s l r : Finset ℕ} {e : ℕ → ℕ} {a b : ℕ}
    (lo : ∀ i ∈ s,5 ≤ i) (tax : a*ZP s e ≤ b*A s e)
    (d : Disjoint l r) (u : l ∪ r=s) :
    ∀ i ∈ r, a*ZP l e*F r ≤ (H e i*(i-1))*(b*A l e*R r - a*ZP l e*F r) := by
  let w := a*ZP l e*F r
  let k := b*A l e*R r
  have sub : r ⊆ s := u ▸ subset_union_right
  have good (i : ℕ) (hi : i ∈ r) := lo i (sub hi)
  let x (i : ℕ) := H e i*(i-1)
  let L := ∏ i ∈ r,x i
  let J := L+(∑ i ∈ r,∏ j ∈ r.erase i,x j)
  have pay : J*(F r*A r e) ≤ L*(R r*ZP r e) := weighted_cost good
  have lp : 0 < ZP r e := by
    obtain ⟨_,_,n,t⟩ := pos_values (e:=e) good
    rw [z_id];exact Nat.mul_pos t n
  have m : A s e=A l e*A r e := by unfold A;rw [← u,prod_union d]
  have z : ZP s e=ZP l e*ZP r e := by unfold ZP;rw [← u,prod_union d]
  rw [z,m] at tax
  have c : w*J ≤ k*L := by
    apply Nat.le_of_mul_le_mul_right _ lp
    unfold w k
    linarith only [Nat.mul_le_mul_left (F r*J) tax,
      Nat.mul_le_mul_left (b*A l e) pay]
  have p (i : ℕ) (hi : i ∈ r) : 0 < x i :=
    Nat.mul_pos (Nat.succ_pos _) (by have := good i hi;omega)
  intro i hi
  let V := ∏ j ∈ r.erase i, x j
  have pos : 0 < V := prod_pos fun j hj => p j (mem_erase.mp hj).2
  have fac : L=x i*V := (mul_prod_erase r x hi).symm
  have loss : V ≤ ∑ j ∈ r,∏ a ∈ r.erase j,x a :=
    single_le_sum (f:=fun j => ∏ a ∈ r.erase j,x a) (fun _ _ => Nat.zero_le _) hi
  have g : w*(L+V) ≤ k*L := (Nat.mul_le_mul_left _ (Nat.add_le_add_left loss L)).trans c
  rw [fac] at g
  change w ≤ x i*(k-w)
  apply Nat.le_of_mul_le_mul_right _ pos
  have le : k ≤ k-w+w := by omega
  linarith only [g,Nat.mul_le_mul_right (x i*V) le]

lemma global_mean {s : Finset ℕ} {e : ℕ → ℕ} {a b : ℕ}
    (h : ∀ i ∈ s,5 ≤ i) (hs : s.card=7) (tax : a*ZP s e ≤ b*A s e) :
    (7*(a*F s))^7 ≤ (b*R s-a*F s)^7*(T s e*F s) := by
  have t := budget_of_fraction (l:=∅) (r:=s) h tax (disjoint_empty_left _) (empty_union _)
  simpa only [hs,ZP,A,prod_empty,mul_one] using t

lemma lower_a {w a y u n k b : ℕ} (hi : 3999999999*w ≤ 2000000000*(a+y))
    (p : w=u*n) (g : y ≤ 3*n) (lo : k ≤ u) (b₁ : b ≤ 3999999999)
    (b₂ : b*k + 6000000000 ≤ 3999999999*k) :
    b*w ≤ 2000000000*a := by
  have sum : b*u + 6000000000 ≤ 3999999999*u := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le lo
    rw [hv]
    linarith only [b₂,Nat.mul_le_mul_right v b₁]
  rw [p] at hi ⊢
  linarith only [hi,g,Nat.mul_le_mul_right n sum]

end OddEight

/- Three integer lower bounds suffice to make the geometric product negligible. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

def Support (q : ℕ) (s : Finset ℕ) :=
  q ∈ ({29,31,37} : Finset ℕ) ∧ s={5,7,11,13,17,19,q}

lemma constants {q : ℕ} {s : Finset ℕ} (a : Support q s) :
    q ≤ 37 ∧ (∀ i ∈ s, i ≤ q) ∧ R s ≤ 3*F s ∧
    53000000000*R s ≤ 106999999947*F s ∧
    (2*(q-1))*(1000000000*R s-1999999999*F s) < 1999999999*F s := by
  obtain ⟨m,rfl⟩ := a
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl <;> decide +kernel

lemma counts {q : ℕ} {s : Finset ℕ} (a : Support q s) {t : ℕ}
    (b : ∀ k j : ℕ, k ≤ t → j ≤ 3999999999 → j*k+6000000000 ≤ 3999999999*k →
      (7*(j*F s))^7 ≤ (2000000000*R s-j*F s)^7*(t*F s))
    (x : 128 ≤ t) : 54000000000 ≤ t := by
  have step (r f : ℕ) (r₁ : R s=r) (f₁ : F s=f)
      (base : (2000000000*r-3940000000*f)^7*(700000000*f) < (7*(3940000000*f))^7)
      (mid : (2000000000*r-3999999990*f)^7*(6000000000*f) < (7*(3999999990*f))^7)
      (final : (2000000000*r-3999999998*f)^7*(54000000000*f) < (7*(3999999998*f))^7) :
      54000000000 ≤ t := by
    rw [r₁,f₁] at b
    have grow (k j v : ℕ) (h : k ≤ t) (u : j ≤ 3999999999) (p : j*k+6000000000 ≤ 3999999999*k)
        (lt : (2000000000*r-j*f)^7*(v*f) < (7*(j*f))^7) : v ≤ t := by
      by_contra! h₁
      exact (lt.trans_le (b k j h u p)).not_ge
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₁.le))
    have y := grow 128 3940000000 700000000 x (by decide) (by decide) base
    have z := grow 700000000 3999999990 6000000000 y (by decide) (by decide) mid
    exact grow 6000000000 3999999998 _ z (by decide) (by decide) final
  obtain ⟨m,bs⟩ := a
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact step 46881835 23224320 (by rw [bs];decide +kernel) (by rw [bs];decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact step 50115065 24883200 (by rw [bs];decide +kernel) (by rw [bs];decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact step 59814755 29859840 (by rw [bs];decide +kernel) (by rw [bs];decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OddEight

/- A common lower bound for all seven exponents before any search. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma single_fee {s : Finset ℕ} {e : ℕ → ℕ} (h : ∀ i ∈ s,5 ≤ i)
    (tax : 1999999999*ZP s e ≤ 1000000000*A s e)
    {i : ℕ} (hi : i ∈ s) :
    1999999999*F s ≤ (H e i*(i-1))*(1000000000*R s-1999999999*F s) := by
  let x (j : ℕ) := H e j*(j-1)
  let L := ∏ j ∈ s, x j
  let V := ∏ j ∈ s.erase i, x j
  have p : 0 < V := by
    refine prod_pos ?_
    intro j hj
    have := h j (mem_erase.mp hj).2
    exact Nat.mul_pos (Nat.succ_pos _) (by omega)
  have f : L=x i*V := (mul_prod_erase s x hi).symm
  have u : V ≤ ∑ j ∈ s,∏ a ∈ s.erase j,x a :=
    single_le_sum (f:=fun j => ∏ a ∈ s.erase j,x a) (fun _ _ => Nat.zero_le _) hi
  have g : (L+V)*(F s*A s e) ≤ L*(R s*ZP s e) :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left u L)).trans (weighted_cost h)
  obtain ⟨_,_,n,t⟩ := pos_values (e:=e) h
  have b : 0 < ZP s e := by rw [z_id]; exact Nat.mul_pos t n
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos p b)
  rw [f] at g
  let W := 1999999999*F s
  let P := 1000000000*R s
  change W*(V*ZP s e) ≤ x i*(P-W)*(V*ZP s e)
  have z : P ≤ P-W+W := by omega
  have a : (x i*V+V)*W*ZP s e ≤ x i*V*P*ZP s e := by
    unfold W P
    linarith only [g,Nat.mul_le_mul_left ((x i*V+V)*F s) tax]
  linarith only [a,Nat.mul_le_mul_left (x i*V*ZP s e) z]

lemma good_cost {s : Finset ℕ} {e : ℕ → ℕ} {q : ℕ}
    (a : Support q s) (hs : s.card=7) (h : ∀ i ∈ s,5 ≤ i ∧ 0 < e i)
    (high : 3999999999*ZP s e ≤ 2000000000*(A s e+Y s e)) :
    54000000000 ≤ T s e ∧ 1999999999*ZP s e ≤ 1000000000*A s e ∧
    ∀ i ∈ s,5 ≤ i ∧ i ≤ 37 ∧ 2 ≤ e i := by
  have lo (i : ℕ) (hi : i ∈ s) := (h i hi).1
  obtain ⟨qq,top,tax,_,one⟩ := constants a
  have y : Y s e ≤ 3*N s e := by
    apply Nat.le_of_mul_le_mul_left _ (pos_values (e:=e) lo).2.1
    linarith only [y_bound (e:=e) lo,Nat.mul_le_mul_right (N s e) tax]
  have low : 128 ≤ T s e := by
    rw [show 128 = 2^s.card by rw [hs];decide,← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => Nat.succ_le_succ (h i hi).2
  have many := counts a (fun k j b m p =>
    global_mean lo hs (lower_a high (z_id s e) y b m p)) low
  have sharp : 1999999999*ZP s e ≤ 1000000000*A s e := by
    have g := lower_a (b:=3999999998) high (z_id s e) y many (by decide) (by decide)
    omega
  refine ⟨many,sharp,?_⟩
  intro i hi
  have t := top i hi
  refine ⟨lo _ hi,t.trans qq,?_⟩
  by_contra! h₁
  have c := single_fee lo sharp hi
  have b : H e i*(i-1) ≤ 2*(q-1) := Nat.mul_le_mul (by unfold H;omega) (by omega)
  exact one.not_ge (c.trans (Nat.mul_le_mul_right _ b))

end OddEight

/- Removing the largest prime leaves a strict inequality with a controlled error. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma remove_top {s : Finset ℕ} {e : ℕ → ℕ} {z : ℕ}
    (fresh : z ∉ s) (low : ∀ i ∈ s,5 ≤ i ∧ 0 < e i) (hz : 5 ≤ z) (he : 0 < e z)
    (eq : balanced (insert z s) e) :
    A s e*H e z+Y s e < 2*ZP s e*H e z ∧
    z*(2*ZP s e*H e z) ≤ z*(A s e*H e z+Y s e)+2*ZP s e*H e z := by
  have x : (M e z)*A s e+(G e z)*Y s e = 2*(Z e z*ZP s e) := by
    unfold balanced A Y ZP at *
    rw [prod_insert fresh,prod_insert fresh,prod_insert fresh] at eq
    exact eq
  have a : 0 < A s e :=
    prod_pos fun i hi => (Nat.zero_le _).trans_lt (mg_pos (e:=e) (low i hi).1 (low i hi).2).1
  obtain ⟨m,g,_⟩ := mg_pos hz he
  have p := posX (e:=e) hz
  have g₁ := Nat.mul_le_mul_right (Y s e) g.le
  have m₁ := Nat.mul_lt_mul_of_pos_right m a
  obtain ⟨b,c⟩ := identities (e:=e) hz
  have m₂ := Nat.mul_le_mul_right (A s e) (le_of_add_le_left c.le)
  have g₂ := Nat.mul_le_mul_right (Y s e) (le_of_add_le_left b.le)
  have dd : (z-1)*(2*(Z e z*ZP s e)) + 2*(Z e z*ZP s e) = z*(2*(Z e z*ZP s e)) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ z)]
  constructor
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le (X e z))
    unfold Z at *
    linarith only [x,g₁,m₁]
  apply Nat.le_of_mul_le_mul_right _ p
  rw [← x] at dd
  have m₃ := congrArg (fun y : ℕ => z*y) x
  unfold Z at *
  linarith only [x,m₂,g₂,dd,m₃]

lemma reduce_geo {z h a y w : ℕ} (zh : 4000000000 ≤ z) (hh : 1 ≤ h)
    (high : z*(2*w*h) ≤ z*(a*h+y)+2*w*h) :
    3999999999*w ≤ 2000000000*(a+y) := by
  have h₁ : z*(2*w*h) ≤ z*((a+y)*h)+2*w*h := by
    linarith only [high,Nat.mul_le_mul_left (z*y) hh]
  apply Nat.le_of_mul_le_mul_right _ (show 0<h from hh)
  by_contra! h₂
  linarith only [Nat.mul_lt_mul_of_pos_left h₂ (show 0<z by omega),h₁,
    Nat.mul_le_mul_right (w*h) zh]

end OddEight

/- Necessary conditions after projection to seven primes. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

structure Profile (s : Finset ℕ) (e : ℕ → ℕ) (z : ℕ) : Prop where
  card : s.card = 7
  fresh : z ∉ s
  large : 2^192 ≤ z
  pos : 0 < e z
  range : ∀ i ∈ s,5 ≤ i ∧ i ≤ 37 ∧ 2 ≤ e i
  many : 54000000000 ≤ T s e
  sharp : 1999999999*ZP s e ≤ 1000000000*A s e
  small : 53000000000*R s ≤ 106999999947*F s
  deficit : A s e*H e z+Y s e < 2*ZP s e*H e z
  near : z*(2*ZP s e*H e z) ≤ z*(A s e*H e z+Y s e)+2*ZP s e*H e z
  cap : T s e*H e z ≤ 2^79
  threshold : ∀ t : ℕ, (∃ i ∈ insert z s, t ≤ X e i) →
    t ≤ 2^133*(if z < t then z^2 else 1)*∏ j ∈ (insert z s).filter (fun j => X e j < t), X e j

lemma profile_of {s : Finset ℕ} {e : ℕ → ℕ} {q z : ℕ} (a : Support q s)
    (hs : s.card=7) (fr : z ∉ s) (h : ∀ i ∈ s,5 ≤ i ∧ 0 < e i)
    (hz : 2^192 ≤ z) (hp : 0 < e z) (eq : balanced (insert z s) e)
    (cap : T s e*H e z ≤ 2^79)
    (threshold : ∀ t : ℕ, (∃ i ∈ insert z s, t ≤ X e i) →
      t ≤ 2^133*(if z < t then z^2 else 1)*∏ j ∈ (insert z s).filter (fun j => X e j < t), X e j) :
    Profile s e z := by
  obtain ⟨de,ne⟩ := remove_top fr h (le_trans (by decide) hz) hp eq
  have g := reduce_geo (le_trans (by decide) hz) (show 1 ≤ H e z by exact Nat.succ_pos _) ne
  obtain ⟨m,sh,r⟩ := good_cost a hs h g
  exact ⟨hs,fr,hz,hp,r,m,sh,(constants a).2.2.2.1,de,ne,cap,threshold⟩

lemma prof_pos {s : Finset ℕ} {e : ℕ → ℕ} {z : ℕ} (d : Profile s e z) {l : Finset ℕ} (h : l ⊆ s) :
    0 < R l ∧ 0 < F l ∧ 0 < N l e ∧ 0 < T l e :=
  pos_values (fun i hi => (d.range i (h hi)).1)

lemma big_height {s : Finset ℕ} {e : ℕ → ℕ} {z : ℕ} (d : Profile s e z) : 2 ≤ H e z :=
  Nat.succ_le_succ d.pos

end OddEight

/- Project away the last prime, then bound the smallest remaining power via a congruence. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

def distance (a b c h k : ℕ) :=
  let u := k*a%c
  let v := k*b%c
  if u*h ≤ v then c-v else c-v-(c-u)*h

def denomChoice (a b c h : ℕ) : ℕ :=
  Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ k => k)
    (fun _ prev x y j k =>
      if y=0 then k else
      if y*h ≤ c ∧ c ≤ 16*distance a b c h k then k else
        prev y (x%y) k (j+x/y*k)) 116 c (a%c) 0 1

def factor (p : ℕ) := (p^16).log2

structure View where
  m : ℕ
  r : ℕ
  f : ℕ
  w : ℕ
  x : ℕ
  n : ℕ
  h : ℕ
  a : ℕ
  b : ℕ

def step (v : View) (p d : ℕ) : View :=
  let x := p^d
  let z := (d+1)*x
  let g := (p*x-1)/(p-1)
  let a := (p*z-g)/(p-1)
  ⟨v.m-1,v.r/p,v.f/(p-1),v.w/factor p,x,v.n*x,v.h*(d+1),v.a*a,v.b*g⟩

def rankBits (v : View) := v.n.log2+134
def volume (m L : ℕ) := (3*L+192)*(16*(3*L+6))^m*2^(m*(m+1)/2)
def firstLimit (v : View) := min (2^79/v.h) (volume v.m (rankBits v)/(v.w*192))
def nextLimit (v : View) (z : ℕ) :=
  let b := z.log2+1
  16*(b+6)*volume (v.m-1) (rankBits v+b)/(v.w*192)

def impossible (v : View) (h : ℕ) : Bool :=
  let j := 1999999999*(v.h*v.n)*v.f
  let p := 1000000000*v.a*v.r
  decide (p ≤ j) || decide (v.h*h < 108000000000) ||
    decide ((p-j)^v.m*(h*v.f) < (v.m*j)^v.m*2)

def nextPower (v : View) (h : ℕ) : ℕ :=
  let a := 2*(v.h*v.n)*v.f^2
  let b := v.r*v.b*v.f
  let c := v.r*v.a
  let k := denomChoice a b c h
  let g := distance a b c h k
  if k=0 ∨ g=0 then 2^176 else k*v.f^2*v.n*(v.h*h)/(210*g)

def frontier (v : View) : ℕ :=
  let h := firstLimit v
  if impossible v h then 0 else
    let x := min (v.f^2*v.n*(v.h*h)/210) (nextPower v h)
    if 2^176 ≤ x then 2^176 else
    if x < v.x then 0 else
      let g := nextLimit v x
      if h ≤ g then x else
        if impossible v g then 0 else min x (nextPower v g)

def checkRange (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive:=fun _ => Bool) true (fun i r => f (lo+i) && r) (hi-lo)

def eMin (p x : ℕ) := max 2 (16*x.log2/(factor p+1))
def eEnd (p z : ℕ) := 16*(z.log2+1)/factor p+1

def onRange (v : View) (z p lo hi : ℕ) (test : View → Bool) : Bool :=
  checkRange lo hi fun d =>
    decide (p^d < v.x) || decide (z < p^d) || test (step v p d)

-- Even with all the unchosen moments at their limiting values, the
-- next exponent must pay for its own summand in the total loss.
def firstCost (v : View) (p : ℕ) :=
  let w := 1999999999*(v.h*v.n)*v.f
  let k := 1000000000*v.a*v.r
  (w-1)/((p-1)*(k-w))

def branch (v : View) (z p : ℕ) (test : View → Bool) : Bool :=
  onRange v z p (max (eMin p v.x) (firstCost v p)) (eEnd p z) test

def run (depth : ℕ) : View → List ℕ → Bool :=
  Nat.rec (motive:=fun _ => View → List ℕ → Bool)
    (fun v _ => decide (frontier v < v.x))
    (fun _ prev v ps =>
      let z := frontier v
      decide (z < v.x) || decide (z < 2^176) && ps.all fun p => branch v z p fun u => prev u (ps.erase p)) depth

def primes (q : ℕ) := [5,7,11,13,17,19,q]
def initial (q : ℕ) : View :=
  let r := 5*7*11*13*17*19*q
  let f := 4*6*10*12*16*18*(q-1)
  ⟨7,r,f,((primes q).map factor).prod,1,1,1,1,1⟩

end OddEight

/- Integer log bounds, rounded in the direction required for each inequality. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma lb_log {x : ℕ} (p : 0 < x) : 2^x.log2 ≤ x := by
  rw [Nat.log2_eq_log_two]
  exact Nat.pow_log_le_self _ p.ne'

lemma ub_log (x : ℕ) : x < 2^(x.log2+1) := by
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide) _

lemma factor_low {p : ℕ} (hp : 5 ≤ p) : 0 < factor p := by
  unfold factor
  rw [Nat.log2_eq_log_two]
  exact Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((show 2^1 ≤ 5^16 by decide).trans (Nat.pow_le_pow_left hp _))

lemma factor_high {p : ℕ} (hp : 5 ≤ p) (h : p ≤ 37) : factor p ≤ 96 := by
  have b : 2^factor p ≤ 2^96 :=
    (lb_log (pow_pos (by omega : 0 < p) 16)).trans
      ((Nat.pow_le_pow_left h _).trans (by decide))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b

lemma upper_exp {p d k : ℕ} (hp : 5 ≤ p) (h : p^d ≤ 2^k) :
    d*factor p ≤ 16*k := by
  have b : 2^(d*factor p) ≤ 2^(16*k) := by
    rw [mul_comm d,mul_comm 16, pow_mul,pow_mul]
    have w : 2^factor p ≤ p^16 := lb_log (pow_pos (by omega) _)
    refine (Nat.pow_le_pow_left w _).trans ?_
    rw [← pow_mul,mul_comm 16,pow_mul]
    exact Nat.pow_le_pow_left h _
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b

lemma exponent_interval {p d x z : ℕ} (hp : 5 ≤ p) (hd : 2 ≤ d) (px : 0 < x)
    (lo : x ≤ p^d) (hi : p^d ≤ z) : eMin p x ≤ d ∧ d < eEnd p z := by
  have v : 2^(16*x.log2) ≤ 2^(d*(factor p+1)) := by
    rw [mul_comm 16,pow_mul,mul_comm d,pow_mul]
    refine (Nat.pow_le_pow_left ((lb_log px).trans lo) _).trans ?_
    rw [← pow_mul,mul_comm d,pow_mul]
    exact Nat.pow_le_pow_left (ub_log _).le _
  have g := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp v
  have h := upper_exp hp (hi.trans (ub_log z).le)
  exact ⟨max_le hd (Nat.div_le_of_le_mul (by rw [mul_comm (factor p+1)];exact g)),
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (factor_low hp)).mpr h)⟩

def factors (r : Finset ℕ) := ∏ i ∈ r,factor i

end OddEight

/- Reapply the marked threshold lemma after removing the known powers. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma ranked {s l r : Finset ℕ} {e : ℕ → ℕ} {k z : ℕ}
    (a : Profile s e z) (d : Disjoint l r) (u : l ∪ r=s)
    (b : 2^133*N l e ≤ 2^k) :
    ∀ i ∈ insert z r, X e i ≤ (2^k)^(3*2^((insert z r).filter fun j => X e j < X e i).card) := by
  have ls : l ⊆ s := u ▸ subset_union_left
  have rs : r ⊆ s := u ▸ subset_union_right
  have zp : 0 < z := lt_of_lt_of_le (by decide) a.large
  have n : z ∉ l := fun h => a.fresh (ls h)
  have dj : Disjoint l (insert z r) := disjoint_insert_right.mpr ⟨n,d⟩
  have zero : 0 ∉ insert z r := by
    intro m
    rcases mem_insert.mp m with h|h
    · omega
    have := (a.range 0 (rs h)).1
    omega
  have pos (i : ℕ) (hi : i ∈ insert z r) : 0 < X e i := by
    rcases mem_insert.mp hi with rfl|v
    · exact pow_pos zp _
    exact posX (a.range i (rs v)).1
  have hr : ∃ i ∈ insert z r, z ≤ X e i :=
    ⟨z,mem_insert_self _ _,by simpa only [X,pow_one] using (Nat.pow_le_pow_right zp (show 1 ≤ e z from a.pos))⟩
  apply (marked_size (X e) zero pos zp hr (by positivity : 0 < 2^k) ?_).2.2
  intro t ht
  have row : insert z s = l ∪ insert z r := by rw [← u,union_insert]
  have sub : insert z r ⊆ insert z s := by rw [row];exact subset_union_right
  obtain ⟨i,hi,ti⟩ := ht
  have c := a.threshold t ⟨i,sub hi,ti⟩
  have f : (∏ j ∈ l.filter (fun j => X e j < t), X e j) ≤ N l e :=
    prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun _ _ => Nat.zero_le _)
      (fun j hj _ => posX (a.range j (ls hj)).1)
  have h := dj.mono (filter_subset (fun j => X e j < t) l)
    (filter_subset (fun j => X e j < t) (insert z r))
  rw [row,filter_union,prod_union h] at c
  apply c.trans
  rw [← mul_assoc,mul_right_comm (2^133)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ f).trans b))

end OddEight

/- Bound the product of exponent heights using all ranks, including the last prime. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma rank_volume {s l r : Finset ℕ} {e : ℕ → ℕ} {k z : ℕ}
    (a : Profile s e z) (d : Disjoint l r) (u : l ∪ r=s)
    (b : 2^133*N l e ≤ 2^k) :
    (T r e*H e z)*(factors r*192) ≤ volume r.card k := by
  let f (i : ℕ) := ((insert z r).filter fun j => X e j < X e i).card
  have c := ranked a d u b
  have rs : r ⊆ s := u ▸ subset_union_right
  have fr : z ∉ r := fun v => a.fresh (rs v)
  have point (i : ℕ) (hi : i ∈ r) : H e i*factor i ≤ 16*(3*k+6)*2^f i := by
    obtain ⟨hl,hu,_⟩ := a.range i (rs hi)
    have y : X e i ≤ (2^k)^(3*2^f i) := c _ (mem_insert_of_mem hi)
    rw [← pow_mul] at y
    have g := upper_exp (d:=e i) hl y
    have h := factor_high hl hu
    have v : 0 < 2^f i := by positivity
    unfold H
    linarith only [g,h,v]
  have zbd : H e z*192 ≤ (3*k+192)*2^f z := by
    have v : (2^192)^(e z) ≤ (2^k)^(3*2^f z) :=
      (Nat.pow_le_pow_left a.large (e z)).trans (c _ (mem_insert_self _ _))
    rw [← pow_mul,← pow_mul] at v
    have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp v
    have p : 0 < 2^f z := by positivity
    unfold H
    linarith only [h,p]
  have step : (∏ i ∈ r,H e i*factor i) ≤ ∏ i ∈ r,16*(3*k+6)*2^f i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) point
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,Finset.prod_pow_eq_pow_sum] at step
  have sum : 2*(∑ i ∈ insert z r,f i)+(insert z r).card ≤ (insert z r).card*(insert z r).card :=
    total_rank _ (X e)
  rw [sum_insert fr,card_insert_of_notMem fr] at sum
  have bd : f z+(∑ i ∈ r,f i) ≤ r.card*(r.card+1)/2 := by
    rw [Nat.add_mul r.card 1 (r.card+1), one_mul] at sum
    omega
  unfold T factors volume
  rw [mul_mul_mul_comm,mul_comm]
  apply (Nat.mul_le_mul zbd step).trans
  rw [mul_mul_mul_comm,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bd)

lemma first_bits (n : ℕ) : 2^133*n ≤ 2^(n.log2+134) := by
  have g := Nat.mul_le_mul_left (2^133) (ub_log n).le
  rw [← pow_add,show 133+(n.log2+1)=n.log2+134 by omega] at g
  exact g

end OddEight

/- A first upper bound permits charging the remaining ranks from the next index. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma second_volume {s l r : Finset ℕ} {e : ℕ → ℕ} {k z p b : ℕ}
    (a : Profile s e z) (d : Disjoint l r) (u : l ∪ r=s)
    (bound : 2^133*N l e ≤ 2^k) (hm : p ∈ r) (n : X e p ≤ 2^b) :
    (T r e*H e z)*(factors r*192) ≤ 16*(b+6)*volume (r.card-1) (k+b) := by
  have fresh : p ∉ l := fun j => disjoint_left.mp d j hm
  have sub : r ⊆ s := u ▸ subset_union_right
  have dj : Disjoint (insert p l) (r.erase p) := by
    refine disjoint_left.mpr fun i h v => ?_
    rcases mem_insert.mp h with rfl|w
    · exact (mem_erase.mp v).1 rfl
    exact disjoint_left.mp d w (mem_erase.mp v).2
  have row : insert p l ∪ r.erase p=s := by
    rw [← u]
    ext i
    by_cases h : i=p
    · subst i;simp [hm]
    simp [h]
  have pre : N (insert p l) e=N l e*X e p := by
    unfold N
    rw [prod_insert fresh,mul_comm]
  have m : 2^133*N (insert p l) e ≤ 2^(k+b) := by
    rw [pre,← mul_assoc,pow_add]
    exact Nat.mul_le_mul bound n
  have rest := rank_volume a dj row m
  have pt : H e p*factor p ≤ 16*(b+6) := by
    obtain ⟨hl,hu,_⟩ := a.range p (sub hm)
    have low := upper_exp (d:=e p) hl n
    have high := factor_high hl hu
    unfold H
    linarith only [low,high]
  rw [card_erase_of_mem hm] at rest
  unfold T factors at *
  rw [← mul_prod_erase r (H e) hm,← mul_prod_erase r factor hm]
  apply le_trans _ (Nat.mul_le_mul pt rest)
  exact le_of_eq (by ring)

end OddEight

/- Control losses from deleting opposite constant terms in two products. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma increase {a b u c d v k : ℕ} (u₁ : u ≤ a) (u₂ : v ≤ c)
    (l : (k+1)*a ≤ b+k*u) (r : (k+1)*c ≤ d+k*v) :
    (k+1)*(a*c) ≤ b*d+k*(u*v) := by
  have ab : a ≤ b := by linarith only [l,Nat.mul_le_mul_left k u₁]
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (u₁.trans ab)
  linarith only [Nat.mul_le_mul_right c l,Nat.mul_le_mul_left b r,
    Nat.mul_le_mul_left (k*x) u₂,congrArg (fun y : ℕ => k*y*c) hx,
    congrArg (fun y : ℕ => k*y*v) hx]

lemma combined_cost (s : Finset ℕ) (a b u : ℕ → ℕ) (k : ℕ)
    (h : ∀ i ∈ s,u i ≤ a i ∧ (k+1)*a i ≤ b i+k*u i) :
    (k+1)*(∏ i ∈ s,a i) ≤ (∏ i ∈ s,b i)+k*(∏ i ∈ s,u i) := by
  induction s using Finset.induction_on with
  | empty => simp [add_comm]
  | @insert i t hi ih =>
    have r (j : ℕ) (hj : j ∈ t) := h j (mem_insert_of_mem hj)
    obtain ⟨q,g⟩ := h i (mem_insert_self _ _)
    rw [prod_insert hi,prod_insert hi,prod_insert hi]
    exact increase q (prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => (r j hj).1) g (ih r)

lemma two_changes_mul {a b u v A B U V k : ℕ}
    (hu : u ≤ a) (hv : b ≤ v) (cv : 2*v ≤ u)
    (loc : v+36*u ≤ b+36*a)
    (hB : B ≤ V) (hA : k*V ≤ A)
    (step : k*V+72*U ≤ k*B+72*A) :
    2*k*(v*V)+72*(u*U) ≤ 2*k*(b*B)+72*(a*A) := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hv
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hB
  have ly : y ≤ 36*x := by omega
  have ub : 2*b ≤ u := by omega
  linarith only [Nat.mul_le_mul_left u step,
    Nat.mul_le_mul_left (2*k*z) ub,Nat.mul_le_mul_left (2*k*V) ly,
    Nat.mul_le_mul_left (72*x) hA,
    congrArg (fun q : ℕ => k*q*V) hy,congrArg (fun q : ℕ => k*b*q) hz,
    congrArg (fun q : ℕ => k*u*q) hz,congrArg (fun q : ℕ => q*A) hx]

lemma common_loss (s : Finset ℕ) (a b u v : ℕ → ℕ)
    (h : ∀ i ∈ s,u i ≤ a i ∧ b i ≤ v i ∧ 2*v i ≤ u i ∧
      v i+36*u i ≤ b i+36*a i) :
    2^s.card*(∏ i ∈ s,v i)+72*(∏ i ∈ s,u i) ≤
      2^s.card*(∏ i ∈ s,b i)+72*(∏ i ∈ s,a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have r (j : ℕ) (hj : j ∈ t) := h j (mem_insert_of_mem hj)
    obtain ⟨q,g,c,l⟩ := h i (mem_insert_self _ _)
    have m : (∏ j ∈ t,2*v j) ≤ ∏ j ∈ t,a j :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => (r j hj).2.2.1.trans (r j hj).1
    rw [prod_mul_distrib,prod_const] at m
    rw [card_insert_of_notMem hi,pow_succ',prod_insert hi,prod_insert hi,
      prod_insert hi,prod_insert hi]
    exact two_changes_mul q g c l
      (prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => (r j hj).2.1) m (ih r)

lemma lead_strict {s : Finset ℕ} (a b u v : ℕ → ℕ) (hs : s.card = 7)
    (h : ∀ i ∈ s,u i ≤ a i ∧ b i ≤ v i ∧ 2*v i ≤ u i ∧
      v i+36*u i ≤ b i+36*a i) (hp : ∀ i ∈ s,0 < u i)
    {j : ℕ} (hj : j ∈ s) (lt : u j < a j) :
    (∏ i ∈ s,u i)+(∏ i ∈ s,v i) < (∏ i ∈ s,a i)+(∏ i ∈ s,b i) := by
  have cmp : (∏ i ∈ s,u i) < ∏ i ∈ s,a i := by
    rw [← mul_prod_erase s u hj,← mul_prod_erase s a hj]
    have p : 0 < ∏ i ∈ s.erase j,u i :=
      prod_pos fun i hi => hp _ (mem_erase.mp hi).2
    exact (Nat.mul_lt_mul_of_pos_right lt p).trans_le
      (Nat.mul_le_mul_left _ (prod_le_prod (fun _ _ => Nat.zero_le _)
        fun i hi => (h i (mem_erase.mp hi).2).1))
  have g := common_loss s a b u v h
  rw [hs] at g
  omega

end OddEight

/- Approximate the tail products with integer leading terms. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

def W (e : ℕ → ℕ) (i : ℕ) := (i-1)^2 * M e i
def B (e : ℕ → ℕ) (i : ℕ) := (i-1)^2 * G e i
def D (e : ℕ → ℕ) (i : ℕ) := (i-1)*i*Z e i
def U (e : ℕ → ℕ) (r : Finset ℕ) (i : ℕ) :=
  if i ∈ r then i*C e i*X e i else W e i
def V (e : ℕ → ℕ) (r : Finset ℕ) (i : ℕ) :=
  if i ∈ r then i*(i-1)*X e i else B e i

lemma change_one {e : ℕ → ℕ} {r : Finset ℕ} {i m t : ℕ}
    (hi : 5 ≤ i) (top : i ≤ 37) (he : 2 ≤ e i)
    (tail : i ∈ r → m < i ∧ t ≤ X e i) :
    (U e r i ≤ W e i ∧ B e i ≤ V e r i ∧ 2*V e r i ≤ U e r i ∧
      V e r i+36*U e r i ≤ B e i+36*W e i) ∧
    0 < U e r i ∧ (m*t+1)*W e i ≤ D e i+m*t*U e r i ∧
    (i ∈ r → U e r i < W e i) := by
  have p := posC hi he
  have u := Nat.mul_pos (Nat.mul_pos (show 0 < i by omega) p.1) (posX (e:=e) hi)
  have f := Nat.mul_le_mul_right (X e i) (Nat.mul_le_mul_left i p.2)
  have z : 2*(i*(i-1)*X e i) ≤ i*C e i*X e i := by linarith only [f]
  have x : W e i = i*C e i*X e i+1 := (powers hi).1
  have y : B e i+(i-1) = i*(i-1)*X e i := (powers hi).2
  have w : W e i + (i-1)*G e i = D e i := by
    unfold W D
    linarith only [congrArg (fun a : ℕ => (i-1)*a) (identities (e:=e) hi).2]
  by_cases a : i ∈ r
  · rw [U,V,if_pos a,if_pos a]
    obtain ⟨mi,tx⟩ := tail a
    have q : m*t+1 ≤ i*X e i := by
      have b := Nat.mul_le_mul (show m+1 ≤ i by omega) (le_refl (X e i))
      linarith only [b,posX (e:=e) hi,Nat.mul_le_mul_left m tx]
    have r₁ : m*t ≤ (i-1)*G e i := by have := (identities (e:=e) hi).1;omega
    refine ⟨by omega,by omega,?_,by omega⟩
    linarith only [w,r₁,congrArg (fun a : ℕ => m*t*a) x]
  rw [U,V,if_neg a,if_neg a]
  refine ⟨by omega,by omega,?_,fun h => False.elim (a h)⟩
  linarith only [w,Nat.zero_le ((i-1)*G e i)]

lemma change_all {s r : Finset ℕ} {e : ℕ → ℕ} {m t : ℕ}
    {z : ℕ} (d : Profile s e z) (l : r ⊆ s) (ne : r.Nonempty)
    (cut : ∀ i ∈ r,m < i ∧ t ≤ X e i) :
    (∏ i ∈ s,U e r i)+(∏ i ∈ s,V e r i) < (∏ i ∈ s,W e i)+(∏ i ∈ s,B e i) ∧
    (∏ i ∈ s,B e i) ≤ (∏ i ∈ s,V e r i) ∧
    (m*t+1)*(∏ i ∈ s,W e i) ≤ (∏ i ∈ s,D e i)+m*t*(∏ i ∈ s,U e r i) := by
  have g (i : ℕ) (hi : i ∈ s) :=
    change_one (d.range i hi).1 (d.range i hi).2.1 (d.range i hi).2.2 (cut i)
  obtain ⟨i,hi⟩ := ne
  exact ⟨lead_strict _ _ _ _ d.card (fun j hj => (g j hj).1)
      (fun j hj => (g j hj).2.1) (l hi) ((g i (l hi)).2.2.2 hi),
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun j hj => (g j hj).1.2.1),
    combined_cost _ _ _ _ _ (fun j hj => ⟨(g j hj).1.1,(g j hj).2.2.1⟩)⟩

end OddEight

/- Factoring out all large powers leaves one integer discrepancy. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

def numer (l r : Finset ℕ) (e : ℕ → ℕ) (z : ℕ) :=
  R r*(H e z*(∏ i ∈ l,M e i)*(∏ i ∈ r,C e i)+(∏ i ∈ l,G e i)*F r)
def bound (s l r : Finset ℕ) (e : ℕ → ℕ) := 2*T s e*F r^2*N l e
def weight (l r : Finset ℕ) (e : ℕ → ℕ) := F l^2*N r e
def delta (s l r : Finset ℕ) (e : ℕ → ℕ) (z : ℕ) := H e z*bound s l r e-numer l r e z

lemma fsplit {s l r : Finset ℕ} (e : ℕ → ℕ) (d : Disjoint l r) (u : l ∪ r=s) :
    F s = F l*F r ∧ N s e = N l e*N r e := by
  subst s
  exact ⟨prod_union d,prod_union d⟩

lemma scalar (s : Finset ℕ) (e : ℕ → ℕ) :
    (∏ i ∈ s,W e i) = F s^2*(∏ i ∈ s,M e i) ∧
    (∏ i ∈ s,B e i) = F s^2*(∏ i ∈ s,G e i) ∧
    (∏ i ∈ s,D e i) = F s*R s*(T s e*N s e) ∧
    (∏ i ∈ s,Z e i) = T s e*N s e := by
  unfold W B D Z F R T N
  simp only [prod_mul_distrib,prod_pow,true_and]

lemma split_uv {s l r : Finset ℕ} (e : ℕ → ℕ) (z : ℕ) (d : Disjoint l r) (u : l ∪ r=s) :
    H e z*(∏ i ∈ s,U e r i)+(∏ i ∈ s,V e r i) = weight l r e*numer l r e z := by
  have lu : (∏ i ∈ l,U e r i) = ∏ i ∈ l,W e i :=
    prod_congr rfl fun i hi => if_neg (show i ∉ r from disjoint_left.mp d hi)
  have lv : (∏ i ∈ l,V e r i) = ∏ i ∈ l,B e i :=
    prod_congr rfl fun i hi => if_neg (show i ∉ r from disjoint_left.mp d hi)
  have ru : (∏ i ∈ r,U e r i) = R r*(∏ i ∈ r,C e i)*N r e := by
    unfold R N
    rw [← prod_mul_distrib,← prod_mul_distrib]
    exact prod_congr rfl fun _ hi => if_pos hi
  have rv : (∏ i ∈ r,V e r i) = R r*F r*N r e := by
    unfold R F N
    rw [← prod_mul_distrib,← prod_mul_distrib]
    exact prod_congr rfl fun _ hi => if_pos hi
  obtain ⟨wa,gb,_⟩ := scalar l e
  rw [← u,prod_union d,prod_union d,lu,lv,ru,rv,wa,gb]
  unfold weight numer
  ring

lemma split_wb {s l r : Finset ℕ} (e : ℕ → ℕ) (z : ℕ)
    (d : Disjoint l r) (u : l ∪ r=s) :
    2*(F s^2*ZP s e*H e z) = weight l r e*(H e z*bound s l r e) ∧
    F s^2*ZP s e*H e z = weight l r e*(F r^2*N l e*(T s e*H e z)) := by
  obtain ⟨f,n⟩ := fsplit e d u
  rw [z_id,f,n]
  unfold weight bound
  constructor <;> ring

lemma weighted {s : Finset ℕ} {e : ℕ → ℕ} {z : ℕ} (a : Profile s e z) :
    53*(∏ i ∈ s,D e i) ≤ 53*(∏ i ∈ s,W e i)+F s^2*ZP s e := by
  obtain ⟨wa,_,dz,_⟩ := scalar s e
  rw [wa,dz,← z_id]
  have b : 1999999999*ZP s e ≤ 1000000000*(∏ i ∈ s,M e i) := a.sharp
  linarith only [Nat.mul_le_mul_right (F s*ZP s e) a.small,
    Nat.mul_le_mul_left (F s^2) b]

end OddEight

/- The omitted terms at smaller primes and at the largest prime have separate error bounds. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma gap_arith {a b d u v z w p q y h t : ℕ} (u₁ : 2*(y*h) = w*p)
    (u₂ : h*u+v = w*q) (cmp : u+v < a+b) (bv : b ≤ v)
    (top : (4*t+1)*a ≤ d+4*t*u) (pay : 53*d ≤ 53*a+y)
    (hh : 1 ≤ h) (high : h*a+b < 2*(y*h))
    (near : z*(2*(y*h)) ≤ z*(h*a+b)+2*(y*h)) (big : 65536*t ≤ z) :
    0 < p-q ∧ 210*t*(w*(p-q)) ≤ y*h := by
  have ua : u ≤ a := by omega
  have c : h*u+v ≤ h*a+b := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hh
    rw [hr]
    linarith only [cmp,Nat.mul_le_mul_left r ua]
  have lt : q < p := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le w)
    exact u₂.symm.trans_lt ((c.trans_lt high).trans_eq u₁)
  have st : 32768*t*(2*(y*h)) ≤ 32768*t*(h*a+b)+y*h := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le big
    rw [hr] at near
    linarith only [near,Nat.mul_le_mul_left r high.le]
  have loss : 212*t*(h*a) ≤ 212*t*(h*u)+y*h := by
    linarith only [Nat.mul_le_mul_left h top,Nat.mul_le_mul_left h pay]
  have e : w*(p-q)+(h*u+v)=2*(y*h) := by
    rw [u₁,u₂,← mul_add,Nat.sub_add_cancel lt.le]
  refine ⟨by omega,?_⟩
  linarith only [st,loss,Nat.mul_le_mul_left (32768*t) bv,
    congrArg (fun x : ℕ => 32768*t*x) e,Nat.zero_le (y*h)]

lemma gap_cut {s l r : Finset ℕ} {e : ℕ → ℕ} {z t : ℕ}
    (a : Profile s e z) (d : Disjoint l r) (u : l ∪ r=s) (ne : r.Nonempty)
    (cut : ∀ i ∈ r,t ≤ X e i) (limit : t ≤ 2^176) :
    0 < delta s l r e z ∧
    210*t*delta s l r e z ≤ F r^2*N l e*(T s e*H e z) := by
  have t₁ : l ⊆ s := u ▸ subset_union_left
  have t₂ : r ⊆ s := u ▸ subset_union_right
  obtain ⟨cmp,bv,top⟩ := change_all (m:=4) a t₂ ne (t:=t)
    (fun i hi => ⟨(a.range _ (t₂ hi)).1,cut i hi⟩)
  obtain ⟨fa,fb,_⟩ := scalar s e
  have fs : 0 < F s := (prof_pos a (Subset.refl s)).2.1
  have p := Nat.mul_lt_mul_of_pos_left a.deficit (pow_pos fs 2)
  have q := Nat.mul_le_mul_left (F s^2) a.near
  have high : H e z*(∏ i ∈ s,W e i)+(∏ i ∈ s,B e i) < 2*(F s^2*ZP s e*H e z) := by
    rw [fa,fb]
    unfold A Y at p
    linarith only [p]
  have near : z*(2*(F s^2*ZP s e*H e z)) ≤
      z*(H e z*(∏ i ∈ s,W e i)+(∏ i ∈ s,B e i))+2*(F s^2*ZP s e*H e z) := by
    rw [fa,fb]
    unfold A Y at q
    linarith only [q]
  have big : 65536*t ≤ z :=
    (Nat.mul_le_mul_left _ limit).trans ((by decide : 65536*2^176 ≤ 2^192).trans a.large)
  obtain ⟨x,y⟩ := split_wb e z d u
  obtain ⟨pos,g⟩ := gap_arith x (split_uv e z d u) cmp bv top (weighted a)
    (Nat.succ_pos _) high near big
  have wp : 0 < weight l r e :=
    Nat.mul_pos (pow_pos (prof_pos a t₁).2.1 _) (prof_pos a t₂).2.2.1
  refine ⟨pos,Nat.le_of_mul_le_mul_left ?_ wp⟩
  rw [← y,mul_left_comm]
  exact g

end OddEight

/- A congruence bounds the discrepancy for every positive multiplier. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma modular_floor {u v c d t h : ℕ} (hp : 0 < d)
    (hu : u < c) (lt : t ≤ h) (e : v+d ≡ u*t [MOD c]) :
    (if u*h ≤ v then c-v else c-v-(c-u)*h) ≤ d := by
  split_ifs with a
  · have x := (Nat.mul_le_mul_left u lt).trans a
    by_contra! p
    have e₁ : v+d<c := by omega
    have e₂ : u*t<c := by omega
    rw [Nat.ModEq,Nat.mod_eq_of_lt e₁,Nat.mod_eq_of_lt e₂] at e
    omega
  have b := e.add_right ((c-u)*t)
  rw [← add_mul,Nat.add_sub_of_le hu.le] at b
  have dv : c ∣ v+d+(c-u)*t :=
    Nat.modEq_zero_iff_dvd.mp (b.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  have g := Nat.le_of_dvd (show 0 < v+d+(c-u)*t by omega) dv
  have m := Nat.mul_le_mul_left (c-u) lt
  omega

lemma distance_le {a b c d t h k n : ℕ} (cp : 0 < c) (dp : 0 < d)
    (lt : t ≤ h) (kp : 0 < k) (p : a*t=b+c*n+d) :
    distance a b c h k ≤ k*d := by
  have ma : k*a%c ≡ k*a [MOD c] := Nat.mod_mod _ _
  have mb : k*b%c ≡ k*b [MOD c] := Nat.mod_mod _ _
  apply modular_floor (Nat.mul_pos kp dp) (Nat.mod_lt _ cp) lt
  refine ((mb.add_right _).trans ?_).trans (ma.mul_right t).symm
  have z : k*a*t=k*b+k*d+c*(k*n) := by
    linarith only [congrArg (fun y : ℕ => k*y) p]
  rw [z]
  have v := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right c (k*n))
  simpa only [add_zero] using (v.add_left (k*b+k*d)).symm

lemma gap_form {s l r : Finset ℕ} {e : ℕ → ℕ} {z : ℕ}
    (d : Disjoint l r) (u : l ∪ r=s) (p : 0 < delta s l r e z) :
    2*ZP l e*F r^2*(T r e*H e z) =
      R r*Y l e*F r+R r*A l e*((∏ i ∈ r,C e i)*H e z)+delta s l r e z := by
  have tu : T s e=T l e*T r e := by unfold T;rw [← u,prod_union d]
  unfold delta at *
  have v := Nat.sub_add_cancel (show numer l r e z ≤ H e z*bound s l r e by omega)
  unfold bound numer at *
  rw [z_id]
  rw [tu] at v ⊢
  unfold Y A
  linarith only [v]

end OddEight

/- Search states and the two successive bounds on the product of exponent heights. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

structure Fits (z : ℕ) (s l r : Finset ℕ) (e : ℕ → ℕ) (v : View) : Prop where
  prof : Profile s e z
  dj : Disjoint l r
  row : l ∪ r=s
  count : v.m=r.card
  prod : v.r=R r
  tot : v.f=F r
  logs : v.w=factors r
  size : v.n=N l e
  divs : v.h=T l e
  mom : v.a=A l e
  geo : v.b=Y l e
  pos : 0 < v.x
  prev : ∀ i ∈ r,v.x ≤ X e i

variable {z : ℕ} {s l r : Finset ℕ} {e : ℕ → ℕ} {v : View}

lemma Fits.sub (f : Fits z s l r e v) : r ⊆ s := f.row ▸ subset_union_right

lemma Fits.pre (f : Fits z s l r e v) : l ⊆ s := f.row ▸ subset_union_left

lemma Fits.small (f : Fits z s l r e v) (i : ℕ) (hi : i ∈ r) :
    5 ≤ i ∧ i ≤ 37 := ⟨(f.prof.range i (f.sub hi)).1,(f.prof.range i (f.sub hi)).2.1⟩

lemma Fits.total (f : Fits z s l r e v) : T s e=T l e*T r e := by
  unfold T
  rw [← f.row,prod_union f.dj]

lemma Fits.weight_pos (f : Fits z s l r e v) : 0 < factors r*192 :=
  Nat.mul_pos (prod_pos fun i hi => factor_low (f.small i hi).1) (by decide)

lemma Fits.base (f : Fits z s l r e v) : 2^133*N l e ≤ 2^(rankBits v) := by
  unfold rankBits
  rw [f.size]
  exact first_bits _

lemma Fits.first (f : Fits z s l r e v) : T r e*H e z ≤ firstLimit v := by
  unfold firstLimit
  rw [f.divs,f.logs,f.count]
  refine le_min ?_ ((Nat.le_div_iff_mul_le f.weight_pos).mpr
    (rank_volume f.prof f.dj f.row f.base))
  have g := f.prof.cap
  rw [f.total,mul_assoc,mul_comm (T l e)] at g
  exact (Nat.le_div_iff_mul_le (prof_pos f.prof f.pre).2.2.2).mpr g

lemma Fits.next (f : Fits z s l r e v) {p x : ℕ} (hm : p ∈ r) (n : X e p ≤ x) :
    T r e*H e z ≤ nextLimit v x := by
  unfold nextLimit
  rw [f.logs,f.count]
  exact (Nat.le_div_iff_mul_le f.weight_pos).mpr
    (second_volume f.prof f.dj f.row f.base hm (n.trans (ub_log x).le))

lemma Fits.possible (f : Fits z s l r e v) {h : ℕ} (le : T r e*H e z ≤ h) (ne : r.Nonempty) :
    impossible v h=false := by
  have count : 108000000000 ≤ v.h*h := by
    have x := Nat.mul_le_mul f.prof.many (big_height f.prof)
    rw [f.total,mul_assoc,f.divs.symm] at x
    exact x.trans (Nat.mul_le_mul_left _ le)
  let j := 1999999999*(v.h*v.n)*v.f
  let p := 1000000000*v.a*v.r
  have c : (v.m*j)^v.m*2 ≤ (p-j)^v.m*(h*v.f) := by
    unfold j p
    rw [f.count,f.divs,f.size,← z_id,f.tot,f.mom,f.prod]
    have b := budget_of_fraction (fun i hi => (f.prof.range i hi).1) f.prof.sharp f.dj f.row
    dsimp only at b
    have m : T r e*2 ≤ h := (Nat.mul_le_mul_left _ (big_height f.prof)).trans le
    linarith only [Nat.mul_le_mul_right 2 b,
      Nat.mul_le_mul_left ((1000000000*A l e*R r-1999999999*ZP l e*F r)^r.card*F r) m]
  have m : 0 < v.m := by rw [f.count];exact card_pos.mpr ne
  have jp : 0 < j := by
    unfold j
    rw [f.divs,f.size,f.tot]
    obtain ⟨_,_,n,t⟩ := prof_pos f.prof f.pre
    have y := (prof_pos f.prof f.sub).2.1
    positivity
  have gt : j < p := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h,zero_pow m.ne',zero_mul] at c
    exact (Nat.mul_pos (pow_pos (Nat.mul_pos m jp) _) (by decide)).not_ge c
  change (decide (p ≤ j) || decide (v.h*h<108000000000) ||
    decide ((p-j)^v.m*(h*v.f)<(v.m*j)^v.m*2))=false
  simp only [decide_eq_false count.not_gt,decide_eq_false gt.not_ge,
    decide_eq_false c.not_gt,Bool.or_self]

end OddEight

/- Bounding a threshold by a congruence without specifying the largest prime. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

variable {z : ℕ} {s l r : Finset ℕ} {e : ℕ → ℕ} {v : View}

lemma Fits.pow_bound (f : Fits z s l r e v) {h t : ℕ} (ne : r.Nonempty)
    (low : ∀ i ∈ r,t ≤ X e i) (limit : t ≤ 2^176) (le : T r e*H e z ≤ h) :
    t ≤ v.f^2*v.n*(v.h*h)/210 := by
  obtain ⟨pos,g⟩ := gap_cut f.prof f.dj f.row ne low limit
  have b := Nat.le_mul_of_pos_right (210*t) pos
  rw [f.total,mul_assoc (T l e)] at g
  rw [f.tot,f.size,f.divs]
  apply (Nat.le_div_iff_mul_le (by decide : 0<210)).mpr
  rw [mul_comm]
  exact (b.trans g).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le))

lemma Fits.multiplier (f : Fits z s l r e v) {h t k : ℕ} (ne : r.Nonempty)
    (low : ∀ i ∈ r,t ≤ X e i) (limit : t ≤ 2^176) (le : T r e*H e z ≤ h) (pk : 0 < k) :
    let a := 2*(v.h*v.n)*v.f^2
    let b := v.r*v.b*v.f
    let c := v.r*v.a
    t*(210*distance a b c h k) ≤ k*v.f^2*v.n*(v.h*h) := by
  intro a b c
  obtain ⟨pos,g⟩ := gap_cut f.prof f.dj f.row ne low limit
  have cp : 0 < c := by
    unfold c
    rw [f.prod,f.mom]
    apply Nat.mul_pos (prof_pos f.prof f.sub).1
    apply prod_pos
    intro i hi
    obtain ⟨hl,_,hp⟩ := f.prof.range i (f.pre hi)
    exact (Nat.zero_le _).trans_lt (mg_pos (e:=e) hl (by omega)).1
  have idn : a*(T r e*H e z)=b+c*((∏ i ∈ r,C e i)*H e z)+delta s l r e z := by
    unfold a b c
    rw [f.divs,f.size,← z_id,f.tot,f.prod,f.geo,f.mom]
    exact gap_form f.dj f.row pos
  have m := distance_le cp pos le pk idn
  rw [f.tot,f.size,f.divs]
  rw [f.total,mul_assoc (T l e)] at g
  linarith only [Nat.mul_le_mul_left (210*t) m,Nat.mul_le_mul_left k g,
    Nat.mul_le_mul_left (k*F r^2*N l e*T l e) le]

lemma Fits.pow_improved (f : Fits z s l r e v) {h t : ℕ} (ne : r.Nonempty)
    (low : ∀ i ∈ r,t ≤ X e i) (limit : t ≤ 2^176) (le : T r e*H e z ≤ h) :
    t ≤ nextPower v h := by
  unfold nextPower
  dsimp only
  split_ifs with h₀
  · exact limit
  push Not at h₀
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<210)
    (Nat.pos_of_ne_zero h₀.2))).mpr
  exact f.multiplier ne low limit le (Nat.pos_of_ne_zero h₀.1)

end OddEight

/- Combine consecutive intervals of possible first exponents. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma range_iff {lo hi : ℕ} {f : ℕ → Bool} :
    checkRange lo hi f=true ↔ ∀ i,lo ≤ i → i < hi → f i=true := by
  let g (n : ℕ) :=
    Nat.rec (motive:=fun _ => Bool) true (fun i r => f (lo+i) && r) n
  have a (n : ℕ) : g n=true ↔ ∀ i,lo ≤ i → i < lo+n → f i=true := by
    induction n with
    | zero =>
      constructor
      · intro _ _ _ l;omega
      · intro _;rfl
    | succ n ih =>
      change (f (lo+n) && g n)=true ↔ _
      rw [Bool.and_eq_true_iff,ih]
      constructor
      · rintro ⟨p,q⟩ i u v
        by_cases h : i=lo+n
        · exact h ▸ p
        exact q i u (by omega)
      · intro p
        exact ⟨p _ (by omega) (by omega),fun i hi hv => p i hi (by omega)⟩
  change g (hi-lo)=true ↔ _
  rw [a]
  constructor
  · intro h i u v;exact h i u (by omega)
  · intro h i u v;exact h i u (by omega)

def powerTest (q p : ℕ) (u : View) := run 4 u ((primes q).erase p)

structure Band (q p lo hi : ℕ) : Prop where
  checked : onRange (initial q) (frontier (initial q)) p lo hi (powerTest q p)=true

lemma glue {q p lo hi mid : ℕ} (a : Band q p lo mid) (b : Band q p mid hi) :
    Band q p lo hi := by
  constructor
  apply range_iff.mpr
  intro i l u
  rcases lt_or_ge i mid with x|x
  · exact range_iff.mp a.checked i l x
  exact range_iff.mp b.checked i x u

lemma full {q : ℕ} (h : ∀ p ∈ primes q, Band q p 2 64)
    (b : ((primes q).all (fun i => decide (eEnd i (frontier (initial q)) ≤ 64)))=true)
    (low : frontier (initial q) < 2^176) :
    run 5 (initial q) (primes q)=true := by
  change (decide (frontier (initial q) < (initial q).x) ||
    decide (frontier (initial q) < 2^176) && (primes q).all fun p => branch (initial q) (frontier (initial q)) p (powerTest q p))=true
  apply Bool.or_eq_true_iff.mpr
  right
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true low,?_⟩
  apply List.all_eq_true.mpr
  intro p hp
  have high := of_decide_eq_true (List.all_eq_true.mp b p hp)
  unfold branch onRange
  apply range_iff.mpr
  intro i lo hi
  exact range_iff.mp (h p hp).checked i ((le_max_left _ _).trans ((le_max_left _ _).trans lo)) (hi.trans_le high)

end OddEight

/- If the first bound is below the cutoff, the next power itself is bounded. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

variable {z : ℕ} {s l r : Finset ℕ} {e : ℕ → ℕ} {v : View}

lemma Fits.start (f : Fits z s l r e v) {p : ℕ} (hm : p ∈ r) : firstCost v p ≤ e p := by
  let w := 1999999999*(v.h*v.n)*v.f
  let k := 1000000000*v.a*v.r
  have charge : w ≤ (H e p*(p-1))*(k-w) := by
    unfold w k
    rw [f.divs,f.size,← z_id,f.tot,f.mom,f.prod]
    exact individual_share (fun i hi => (f.prof.range i hi).1) f.prof.sharp f.dj f.row p hm
  let g := (p-1)*(k-w)
  rw [mul_assoc] at charge
  change (w-1)/g ≤ e p
  by_cases zero : g=0
  · rw [zero,Nat.div_zero]; exact Nat.zero_le _
  have debt : 0 < w := by
    unfold w
    rw [f.divs,f.size,f.tot]
    obtain ⟨_,_,n,t⟩ := prof_pos f.prof f.pre
    have := (prof_pos f.prof f.sub).2.1
    positivity
  have u : w ≤ (e p+1)*g := charge
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero zero)).mpr
    ((Nat.sub_lt debt (by decide : 0 < 1)).trans_le u))

lemma Fits.front (f : Fits z s l r e v) {p : ℕ} (hm : p ∈ r)
    (low : ∀ i ∈ r,X e p ≤ X e i) (past : v.x ≤ 2^176) :
    min (X e p) (2^176) ≤ frontier v := by
  have ne : r.Nonempty := ⟨p,hm⟩
  let t := min (X e p) (2^176)
  have pl : t ≤ X e p := min_le_left _ _
  have py : t ≤ 2^176 := min_le_right _ _
  have small (i : ℕ) (hi : i ∈ r) := pl.trans (low i hi)
  have pv : v.x ≤ t := le_min (f.prev p hm) past
  let first := firstLimit v
  let x := min (v.f^2*v.n*(v.h*first)/210) (nextPower v first)
  have u : t ≤ x := le_min (f.pow_bound ne small py f.first) (f.pow_improved ne small py f.first)
  have nx := not_lt.mpr (pv.trans u)
  unfold frontier
  dsimp only
  rw [f.possible f.first ne,if_neg (by decide : ¬ false=true)]
  by_cases big : 2^176 ≤ x
  · rw [if_pos big]
    exact py
  rw [if_neg big,if_neg nx]
  have px : X e p ≤ x := (min_le_iff.mp u).resolve_right big
  have v₁ := f.next hm px
  split_ifs with z₁ z₂
  · exact u
  · exact False.elim (Bool.false_ne_true ((f.possible v₁ ne).symm.trans z₂))
  exact le_min u (f.pow_improved ne small py v₁)

end OddEight

/- The numerical test checks every possible continuation, including ties. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

variable {z : ℕ} {s l r : Finset ℕ} {e : ℕ → ℕ} {v : View}

lemma erase_one (f : ℕ → ℕ) {p : ℕ} (hm : p ∈ r) (po : 0 < f p) :
    (∏ i ∈ r,f i)/f p = ∏ i ∈ r.erase p,f i := by
  rw [← mul_prod_erase r f hm,Nat.mul_div_cancel_left _ po]

lemma recover {p : ℕ} (e : ℕ → ℕ) (h : 5 ≤ p) :
    (p*X e p-1)/(p-1) = G e p ∧ (p*Z e p-G e p)/(p-1) = M e p := by
  have g : 0 < p-1 := by omega
  obtain ⟨a,b⟩ := identities (e:=e) h
  rw [← a,← b,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ g,
    Nat.mul_div_cancel_left _ g]
  exact ⟨rfl,rfl⟩

lemma Fits.advance (f : Fits z s l r e v) {p : ℕ} (hm : p ∈ r)
    (low : ∀ i ∈ r,X e p ≤ X e i) :
    Fits z s (insert p l) (r.erase p) e (step v p (e p)) := by
  have fresh : p ∉ l := fun j => disjoint_left.mp f.dj j hm
  have hi := (f.small p hm).1
  have dj : Disjoint (insert p l) (r.erase p) := by
    refine disjoint_left.mpr fun i a b => ?_
    rcases mem_insert.mp a with rfl|u
    · exact (mem_erase.mp b).1 rfl
    exact disjoint_left.mp f.dj u (mem_erase.mp b).2
  have row : insert p l ∪ r.erase p=s := by
    rw [← f.row]
    ext i
    by_cases h : i=p
    · subst i;simp [hm]
    simp [h]
  obtain ⟨g,b⟩ := recover e hi
  refine ⟨f.prof,dj,row,?_,?_,?_,?_,?_,?_,?_,?_,posX hi,?_⟩
  · exact (congrArg (fun x : ℕ => x-1) f.count).trans (card_erase_of_mem hm).symm
  · change v.r/p=_
    rw [f.prod];exact erase_one (fun i => i) hm (by omega)
  · change v.f/(p-1)=_
    rw [f.tot];exact erase_one (fun i => i-1) hm (show 0 < p-1 by omega)
  · change v.w/factor p=_
    rw [f.logs];exact erase_one _ hm (factor_low hi)
  · change v.n*X e p=_
    rw [f.size]
    unfold N
    rw [prod_insert fresh,mul_comm]
  · change v.h*H e p=_
    rw [f.divs]
    unfold T
    rw [prod_insert fresh,mul_comm]
  · change v.a*((p*Z e p-(p*X e p-1)/(p-1))/(p-1))=_
    rw [g,b,f.mom]
    unfold A
    rw [prod_insert fresh,mul_comm]
  · change v.b*((p*X e p-1)/(p-1))=_
    rw [g,f.geo]
    unfold Y
    rw [prod_insert fresh,mul_comm]
  · exact fun i hi => low i (mem_erase.mp hi).2

theorem no_search {ps : List ℕ} {d : ℕ} (f : Fits z s l r e v)
    (support : ∀ i ∈ r,i ∈ ps) (cnt : d < r.card)
    (past : v.x ≤ 2^176) (test : run d v ps=true) : False := by
  induction d generalizing l r v ps with
  | zero =>
    obtain ⟨i,hi,lo⟩ := r.exists_min_image (X e) (card_pos.mp cnt)
    change decide (frontier v < v.x)=true at test
    exact ((le_min (f.prev i hi) past).trans (f.front hi lo past)).not_gt (of_decide_eq_true test)
  | succ d ih =>
    obtain ⟨i,hi,lo⟩ := r.exists_min_image (X e) (card_pos.mp (by omega))
    have y₀ := f.front hi lo past
    have x := f.prev i hi
    change (decide (frontier v < v.x) ||
      decide (frontier v < 2^176) && ps.all fun p => branch v (frontier v) p fun w => run d w (ps.erase p))=true at test
    rcases Bool.or_eq_true_iff.mp test with t|t
    · exact ((le_min x past).trans y₀).not_gt (of_decide_eq_true t)
    obtain ⟨cl,ts⟩ := Bool.and_eq_true_iff.mp t
    have ck := of_decide_eq_true cl
    have y : X e i ≤ frontier v := (min_le_iff.mp y₀).resolve_right ck.not_ge
    have one := List.all_eq_true.mp ts i (support i hi)
    obtain ⟨a,_,he⟩ := f.prof.range i (f.sub hi)
    obtain ⟨bottom,top⟩ := exponent_interval (p:=i) (d:=e i) a he f.pos x y
    unfold branch onRange at one
    have j := range_iff.mp one (e i) (max_le bottom (f.start hi)) top
    change (decide (X e i < v.x) || decide (frontier v < X e i) ||
      run d (step v i (e i)) (ps.erase i))=true at j
    simp only [decide_eq_false x.not_gt,decide_eq_false y.not_gt,Bool.false_or] at j
    refine ih (f.advance hi lo) ?_ ?_ (y.trans ck.le) j
    · intro k hk
      exact (List.mem_erase_of_ne (mem_erase.mp hk).1).mpr (support k (mem_erase.mp hk).2)
    rw [card_erase_of_mem hi]
    omega

end OddEight

/- Every admissible choice is represented at the root of the search. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma init_equations {s : Finset ℕ} {q : ℕ} (a : q ∈ ({29,31,37} : Finset ℕ))
    (b : s={5,7,11,13,17,19,q}) :
    (initial q).r=R s ∧ (initial q).f=F s ∧ (initial q).w=factors s ∧
    ∀ i ∈ s,i ∈ primes q := by
  subst s
  simp only [mem_insert,mem_singleton] at a
  rcases a with rfl|rfl|rfl <;>
    norm_num [initial,R,F,factors,primes]

theorem excluded {s : Finset ℕ} {z : ℕ} {e : ℕ → ℕ} {q : ℕ}
    (a : q ∈ ({29,31,37} : Finset ℕ)) (b : s={5,7,11,13,17,19,q})
    (prof : Profile s e z)
    (test : run 5 (initial q) (primes q)=true) : False := by
  obtain ⟨r,w,l,p⟩ := init_equations a b
  have f : Fits z s ∅ s e (initial q) := by
    refine ⟨prof,disjoint_empty_left _,empty_union _,prof.card.symm,r,w,l,
      ?_,?_,?_,?_,by change 0 < 1;decide,?_⟩
    · change 1=N ∅ e
      simp [N]
    · change 1=T ∅ e
      simp [T]
    · change 1=A ∅ e
      simp [A]
    · change 1=Y ∅ e
      simp [Y]
    exact fun i hi => posX (prof.range i hi).1
  exact no_search f p (by rw [prof.card];decide) (by change 1 ≤ 2^176;decide +kernel) test

end OddEight

/- A uniform transfer from Boolean evidence to the exact equation over eight primes. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma capped_of_run {s : Finset ℕ} {e : ℕ → ℕ} {z : ℕ}
    (hs : s.card=8) (hp : ∀ i ∈ s,5 ≤ i ∧ 0 < e i) (hz : z ∈ s)
    (eq : balanced s e) (cap : T s e ≤ 2^79)
    (threshold : ∀ t : ℕ, (∃ i ∈ s, t ≤ X e i) →
      t ≤ 2^133*(if z < t then z^2 else 1)*∏ j ∈ s.filter (fun j => X e j < t), X e j)
    {q : ℕ} (a : Support q (s.erase z)) (test : run 5 (initial q) (primes q)=true) :
    z < 2^192 := by
  by_contra! h
  have hc : (s.erase z).card=7 := by rw [card_erase_of_mem hz,hs]
  have lo : ∀ i ∈ s.erase z,5 ≤ i ∧ 0 < e i := fun i hi => hp _ (mem_of_mem_erase hi)
  have he : T (s.erase z) e*H e z ≤ 2^79 := by
    unfold T
    rw [prod_erase_mul _ _ hz]
    exact cap
  have pf := profile_of (e:=e) a hc (notMem_erase z s) lo h (hp z hz).2
    (by rw [insert_erase hz];exact eq) he (by rw [insert_erase hz];exact threshold)
  exact excluded a.1 a.2 pf test


theorem cap_far {e : ℕ → ℕ} {Q z : ℕ} {s : Finset ℕ}
    (pass29 : run 5 (initial 29) (primes 29)=true)
    (pass31 : run 5 (initial 31) (primes 31)=true)
    (pass37 : run 5 (initial 37) (primes 37)=true)
    (row : s=insert z (insert Q {5,7,11,13,17,19}))
    (u : Q ∈ ({29,31,37} : Finset ℕ)) (lo : 2^192 ≤ z)
    (count : s.card=8) (hp : ∀ i ∈ s,Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (cut : ∀ t : ℕ, (∃ i ∈ s,t ≤ X e i) →
      t ≤ 24*T s e*F (s.erase z)^2 * (if z < t then z^2 else 1) *
        ∏ j ∈ s.filter (fun j => X e j < t), X e j)
    (hc : 24*T s e*F (s.erase z)^2 ≤ 2^133)
    (cap : T s e ≤ 2^79)
    (eq : balanced s e) : False := by
  have hz : z ∈ s := row ▸ mem_insert_self _ _
  have none : z ∉ insert Q ({5,7,11,13,17,19} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton] at u ⊢
    omega
  have support : Support Q (s.erase z) := by
    refine ⟨u,?_⟩
    rw [row,erase_insert none]
    ext x
    simp only [mem_insert,mem_singleton,or_comm,or_left_comm]
  have price (t : ℕ) (h : ∃ i ∈ s,t ≤ X e i) :
      t ≤ 2^133*(if z < t then z^2 else 1)*∏ j ∈ s.filter (fun j => X e j < t), X e j :=
    (cut t h).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
  have no := fun test => lo.not_gt (capped_of_run count (fun i hi => (hp i hi).2) hz
    eq cap price support test)
  simp only [mem_insert,mem_singleton] at u
  rcases u with rfl|rfl|rfl
  · exact no pass29
  · exact no pass31
  · exact no pass37

end OddEight

/- Numerical certificate for the support ending in 37. -/

namespace OddEight
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma test37 : run 5 (initial 37) (primes 37)=true := by decide +kernel

end OddEight

/- The exponent of the least next prime power lies in a bounded interval.
   Each block below proves the Boolean assertion for the indicated subinterval. -/

namespace OddEight
open Finset

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_31_5_2 : Band 31 5 2 64 := ⟨by decide +kernel⟩

lemma row31_5 : Band 31 5 2 64 :=
  band_31_5_2

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_31_7_2 : Band 31 7 2 64 := ⟨by decide +kernel⟩

lemma row31_7 : Band 31 7 2 64 :=
  band_31_7_2

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_31_11_2 : Band 31 11 2 64 := ⟨by decide +kernel⟩

lemma row31_11 : Band 31 11 2 64 :=
  band_31_11_2

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_31_13_2 : Band 31 13 2 29 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_31_13_29 : Band 31 13 29 64 := ⟨by decide +kernel⟩

lemma row31_13 : Band 31 13 2 64 :=
  (glue band_31_13_2 band_31_13_29)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_31_17_2 : Band 31 17 2 23 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_31_17_23 : Band 31 17 23 64 := ⟨by decide +kernel⟩

lemma row31_17 : Band 31 17 2 64 :=
  (glue band_31_17_2 band_31_17_23)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_31_19_2 : Band 31 19 2 21 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_31_19_21 : Band 31 19 21 64 := ⟨by decide +kernel⟩

lemma row31_19 : Band 31 19 2 64 :=
  (glue band_31_19_2 band_31_19_21)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_31_31_2 : Band 31 31 2 15 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_31_31_15 : Band 31 31 15 20 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_31_31_20 : Band 31 31 20 23 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_31_31_23 : Band 31 31 23 64 := ⟨by decide +kernel⟩

lemma row31_31 : Band 31 31 2 64 :=
  (glue (glue band_31_31_2 band_31_31_15) (glue band_31_31_20 band_31_31_23))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8000 in
theorem verified31 : run 5 (initial 31) (primes 31)=true := by
  refine full ?_ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row31_5
  · exact row31_7
  · exact row31_11
  · exact row31_13
  · exact row31_17
  · exact row31_19
  · exact row31_31

end OddEight

/- The exponent of the least next prime power lies in a bounded interval.
   Each block below proves the Boolean assertion for the indicated subinterval. -/

namespace OddEight
open Finset

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_5_2 : Band 29 5 2 64 := ⟨by decide +kernel⟩

lemma row29_5 : Band 29 5 2 64 :=
  band_29_5_2

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_7_2 : Band 29 7 2 33 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_7_33 : Band 29 7 33 38 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_7_38 : Band 29 7 38 64 := ⟨by decide +kernel⟩

lemma row29_7 : Band 29 7 2 64 :=
  (glue band_29_7_2 (glue band_29_7_33 band_29_7_38))

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_11_2 : Band 29 11 2 21 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_11_21 : Band 29 11 21 24 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_11_24 : Band 29 11 24 27 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_11_27 : Band 29 11 27 30 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_11_30 : Band 29 11 30 32 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_11_32 : Band 29 11 32 64 := ⟨by decide +kernel⟩

lemma row29_11 : Band 29 11 2 64 :=
  (glue (glue band_29_11_2 (glue band_29_11_21 band_29_11_24)) (glue band_29_11_27 (glue band_29_11_30 band_29_11_32)))

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_13_2 : Band 29 13 2 18 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_13_18 : Band 29 13 18 20 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_13_20 : Band 29 13 20 22 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_13_22 : Band 29 13 22 25 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_13_25 : Band 29 13 25 28 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_13_28 : Band 29 13 28 64 := ⟨by decide +kernel⟩

lemma row29_13 : Band 29 13 2 64 :=
  (glue (glue band_29_13_2 (glue band_29_13_18 band_29_13_20)) (glue band_29_13_22 (glue band_29_13_25 band_29_13_28)))

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_17_2 : Band 29 17 2 15 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_17_15 : Band 29 17 15 17 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_17_17 : Band 29 17 17 19 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_17_19 : Band 29 17 19 21 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_17_21 : Band 29 17 21 23 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_17_23 : Band 29 17 23 25 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_17_25 : Band 29 17 25 26 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_17_26 : Band 29 17 26 27 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_17_27 : Band 29 17 27 64 := ⟨by decide +kernel⟩

lemma row29_17 : Band 29 17 2 64 :=
  (glue (glue (glue band_29_17_2 band_29_17_15) (glue band_29_17_17 band_29_17_19)) (glue (glue band_29_17_21 band_29_17_23) (glue band_29_17_25 (glue band_29_17_26 band_29_17_27))))

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_19_2 : Band 29 19 2 13 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_19_13 : Band 29 19 13 15 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_19_15 : Band 29 19 15 16 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_19_16 : Band 29 19 16 17 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_19_17 : Band 29 19 17 18 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_19_18 : Band 29 19 18 19 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_19_19 : Band 29 19 19 20 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_19_20 : Band 29 19 20 22 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_19_22 : Band 29 19 22 24 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_19_24 : Band 29 19 24 25 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_19_25 : Band 29 19 25 26 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_19_26 : Band 29 19 26 64 := ⟨by decide +kernel⟩

lemma row29_19 : Band 29 19 2 64 :=
  (glue (glue (glue band_29_19_2 (glue band_29_19_13 band_29_19_15)) (glue band_29_19_16 (glue band_29_19_17 band_29_19_18))) (glue (glue band_29_19_19 (glue band_29_19_20 band_29_19_22)) (glue band_29_19_24 (glue band_29_19_25 band_29_19_26))))

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_29_2 : Band 29 29 2 10 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_29_10 : Band 29 29 10 11 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_29_11 : Band 29 29 11 12 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_29_12 : Band 29 29 12 13 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_29_13 : Band 29 29 13 14 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_29_14 : Band 29 29 14 15 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_29_15 : Band 29 29 15 16 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_29_16 : Band 29 29 16 17 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_29_17 : Band 29 29 17 18 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_29_18 : Band 29 29 18 19 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_29_19 : Band 29 29 19 20 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_29_20 : Band 29 29 20 21 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_29_21 : Band 29 29 21 22 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma band_29_29_22 : Band 29 29 22 64 := ⟨by decide +kernel⟩

lemma row29_29 : Band 29 29 2 64 :=
  (glue (glue (glue band_29_29_2 (glue band_29_29_10 band_29_29_11)) (glue (glue band_29_29_12 band_29_29_13) (glue band_29_29_14 band_29_29_15))) (glue (glue band_29_29_16 (glue band_29_29_17 band_29_29_18)) (glue (glue band_29_29_19 band_29_29_20) (glue band_29_29_21 band_29_29_22))))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8000 in
theorem verified29 : run 5 (initial 29) (primes 29)=true := by
  refine full ?_ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row29_5
  · exact row29_7
  · exact row29_11
  · exact row29_13
  · exact row29_17
  · exact row29_19
  · exact row29_29

end OddEight

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8200 in
theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1.H1 := by
  unfold OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1.H1
  intro M G Z e t a b c j fit Q l A B C F D P z s far _ data _ cut caps eq
  exact OddEight.cap_far (e:=e) (Q:=Q) (z:=z) (s:=s)
    OddEight.verified29 OddEight.verified31 OddEight.test37 rfl
    far.1 far.2 data.1 data.2.1 cut caps.1 caps.2.1 eq
