import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

-- Step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H1: hypothesis H1 of reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2
-- Credit: @a458312
-- H1 := let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)   let geom (p h : ℕ) := ∑ i ∈ range h, p^i   let scale (p e : ℕ) := (e+1)*p^e   ∀ (s : Finset ℕ) (e : ℕ → ℕ), s.card = 7 →   (∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) →   (let R := ∏ i ∈ s, i     let F := ∏ i ∈ s, (i-1)     let K := 3*s.card*(∏ i ∈ s, (e i+1))*F^2     2*F < R ∧     (∏ i ∈ s, i^e i) ≤ K^(2^s.card-1) ∧     (∀ i ∈ s, i^e i ≤ K * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j) ∧     (∀ p ∈ s, ∀ c ≤ (∏ i ∈ s.erase p, (e i+1)), R*(c-(p-1)) ≤ c*(R-2*F)*p*(e p+1)) ∧     (∀ p ∈ s,       let W := ∏ i ∈ s.erase p, moment i (e i+1)       let Y := ∏ i ∈ s.erase p, geom i (e i+1)       W ≠ (p-1)*Y ∧ W ≡ (p-1)*Y+2*(p-1)^2*(∏ i ∈ s, scale i (e i)) [MOD p^(e p+1)])) →   (∃ q ∈ ({23,29,31} : Finset ℕ), s={5,7,11,13,17,19,q} ∧     let T := ∏ i ∈ s, (e i+1)     54000000000 ≤ T ∧ (q=29 → 5700000000000 ≤ T) ∧ (q=31 → 39000000000000 ≤ T) ∧     106000000000*(∏ i ∈ s, i) ≤ 4*(∏ i ∈ s, (i-1))*T) →   (∏ i ∈ s, (e i+1)) ≤ 2^58 →   (∀ i ∈ s, i^e i ≤ 2^112 * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j) →   (∀ i ∈ s, i^e i ≤ 21*(∏ j ∈ s, (e j+1))*     (∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j)*     (∏ j ∈ s.filter (fun j => i^e i ≤ j^e j), (j-1))^2) →   (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) ≠     2*(∏ i ∈ s, scale i (e i))

/-!
A finite proof for seven odd primes without three. At each step take the
least remaining prime power. Clearing the denominators after removing the
constant terms in the two local sums gives a strictly positive integer
error. The error satisfies a linear congruence in the product of the
remaining exponent counts. Multiplying by a suitable positive integer
gives a much stronger lower bound for the error.

The choice of multiplier by Euclidean division is only a way of finding
a useful inequality. The proof of the bound works for every positive
multiplier. An arithmetic mean versus geometric mean estimate and bounds
on the ordered powers rule out the remaining cases. All finite tests are
checked by kernel reduction.
-/

namespace OddSeven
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
    (loc : v+30*u ≤ b+30*a)
    (hB : B ≤ V) (hA : k*V ≤ A)
    (step : k*V+60*U ≤ k*B+60*A) :
    2*k*(v*V)+60*(u*U) ≤ 2*k*(b*B)+60*(a*A) := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hv
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hB
  have ly : y ≤ 30*x := by omega
  have ub : 2*b ≤ u := by omega
  linarith only [Nat.mul_le_mul_left u step,
    Nat.mul_le_mul_left (2*k*z) ub,Nat.mul_le_mul_left (2*k*V) ly,
    Nat.mul_le_mul_left (60*x) hA,
    congrArg (fun q : ℕ => k*q*V) hy,congrArg (fun q : ℕ => k*b*q) hz,
    congrArg (fun q : ℕ => k*u*q) hz,congrArg (fun q : ℕ => q*A) hx]

lemma common_loss (s : Finset ℕ) (a b u v : ℕ → ℕ)
    (h : ∀ i ∈ s,u i ≤ a i ∧ b i ≤ v i ∧ 2*v i ≤ u i ∧
      v i+30*u i ≤ b i+30*a i) :
    2^s.card*(∏ i ∈ s,v i)+60*(∏ i ∈ s,u i) ≤
      2^s.card*(∏ i ∈ s,b i)+60*(∏ i ∈ s,a i) := by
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
      v i+30*u i ≤ b i+30*a i) (hp : ∀ i ∈ s,0 < u i)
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

end OddSeven

/-! Local factors and lower bounds for the exponents. -/

namespace OddSeven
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
def balanced (s : Finset ℕ) (e : ℕ → ℕ) :=
  (∏ i ∈ s,M e i)+(∏ i ∈ s,G e i) = 2*(∏ i ∈ s,Z e i)

structure Profile (s : Finset ℕ) (e : ℕ → ℕ) : Prop where
  card : s.card = 7
  range : ∀ i ∈ s,5 ≤ i ∧ i ≤ 31 ∧ 2 ≤ e i
  eq : balanced s e
  many : 54000000000 ≤ T s e
  excess : 2*F s < R s
  small : 50*(R s-2*F s) ≤ R s

lemma constants {q : ℕ} (a : q ∈ ({23,29,31} : Finset ℕ)) :
    let s : Finset ℕ := {5,7,11,13,17,19,q}
    23 ≤ q ∧ q ≤ 31 ∧ 50*(R s-2*F s) ≤ R s ∧
    2000*(R s-2*F s)*q < 970*R s := by
  simp only [mem_insert,mem_singleton] at a
  rcases a with rfl|rfl|rfl <;> norm_num [R,F]

lemma get_profile {q : ℕ} {s : Finset ℕ} {e : ℕ → ℕ} (hs : s.card=7)
    (lo : ∀ i ∈ s,5 ≤ i) (a : q ∈ ({23,29,31} : Finset ℕ))
    (b : s={5,7,11,13,17,19,q}) (ta : 54000000000 ≤ T s e)
    (f : ∀ p ∈ s, ∀ c ≤ T (s.erase p) e, R s*(c-(p-1)) ≤ c*(R s-2*F s)*p*H e p)
    (ex : 2*F s<R s) (eq : balanced s e) : Profile s e := by
  have v := constants a
  dsimp only at v
  rw [← b] at v
  refine ⟨hs,?_,eq,ta,ex,v.2.2.1⟩
  intro i hi
  have iq : i ≤ q := by
    have r := hi
    rw [b] at r
    simp only [mem_insert,mem_singleton] at r
    omega
  have im := iq.trans v.2.1
  refine ⟨lo _ hi,im,?_⟩
  by_contra! h
  have hh : H e i ≤ 2 := by unfold H;omega
  have m : T s e = H e i*T (s.erase i) e := (mul_prod_erase s (H e) hi).symm
  have y : 1000 ≤ T (s.erase i) e := by
    have := Nat.mul_le_mul_right (T (s.erase i) e) hh
    omega
  have g := f i hi _ y
  have c := Nat.mul_le_mul_left (R s) (show 970 ≤ 1000-(i-1) by omega)
  have d := Nat.mul_le_mul (Nat.mul_le_mul_left (1000*(R s-2*F s)) iq) hh
  linarith only [v.2.2.2,c,g,d]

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

lemma prof_pos {s : Finset ℕ} {e : ℕ → ℕ} (d : Profile s e) {l : Finset ℕ} (h : l ⊆ s) :
    0 < R l ∧ 0 < F l ∧ 0 < N l e ∧ 0 < T l e := by
  have lo (i : ℕ) (hi : i ∈ l) : 5 ≤ i := (d.range i (h hi)).1
  exact ⟨prod_pos fun i hi => by have := lo i hi;omega,
    prod_pos fun i hi => by have := lo i hi;omega,
    prod_pos fun i hi => posX (lo i hi),prod_pos fun _ _ => Nat.succ_pos _⟩

end OddSeven

/-! Lower and upper comparisons at any nonempty cut. -/

namespace OddSeven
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
    (hi : 5 ≤ i) (top : i ≤ 31) (he : 2 ≤ e i)
    (tail : i ∈ r → m < i ∧ t ≤ X e i) :
    (U e r i ≤ W e i ∧ B e i ≤ V e r i ∧ 2*V e r i ≤ U e r i ∧
      V e r i+30*U e r i ≤ B e i+30*W e i) ∧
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
    (d : Profile s e) (l : r ⊆ s) (ne : r.Nonempty)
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

end OddSeven

/-! Clearing the denominator after rounding a subset of the powers. -/

namespace OddSeven
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

def numer (l r : Finset ℕ) (e : ℕ → ℕ) :=
  R r*((∏ i ∈ l,M e i)*(∏ i ∈ r,C e i)+(∏ i ∈ l,G e i)*F r)
def bound (s l r : Finset ℕ) (e : ℕ → ℕ) := 2*T s e*F r^2*N l e
def weight (l r : Finset ℕ) (e : ℕ → ℕ) := F l^2*N r e
def delta (s l r : Finset ℕ) (e : ℕ → ℕ) := bound s l r e-numer l r e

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

lemma split_uv {s l r : Finset ℕ} (e : ℕ → ℕ) (d : Disjoint l r) (u : l ∪ r=s) :
    (∏ i ∈ s,U e r i)+(∏ i ∈ s,V e r i) = weight l r e*numer l r e := by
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

lemma split_wb {s l r : Finset ℕ} {e : ℕ → ℕ} (a : Profile s e)
    (d : Disjoint l r) (u : l ∪ r=s) :
    (∏ i ∈ s,W e i)+(∏ i ∈ s,B e i) = weight l r e*bound s l r e := by
  obtain ⟨wa,gb,_,zz⟩ := scalar s e
  obtain ⟨f,n⟩ := fsplit e d u
  rw [wa,gb,← mul_add,show (∏ i ∈ s,M e i)+(∏ i ∈ s,G e i)=_ from a.eq,zz,f,n]
  unfold weight bound
  ring

lemma geom_bound {s : Finset ℕ} {e : ℕ → ℕ} (a : Profile s e) :
    F s*(∏ i ∈ s,G e i) ≤ R s*N s e := by
  unfold F R N
  rw [← prod_mul_distrib,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi =>
    le_of_add_le_left (identities (e:=e) (a.range i hi).1).1.le

lemma weighted {s : Finset ℕ} {e : ℕ → ℕ} (a : Profile s e) :
    (∏ i ∈ s,D e i) ≤ (∏ i ∈ s,W e i)+
      F s*((R s-2*F s)*T s e+R s)*N s e := by
  obtain ⟨wa,_,dz,zz⟩ := scalar s e
  have x := a.eq
  unfold balanced at x
  rw [zz] at x
  rw [dz,wa]
  have sub := Nat.sub_add_cancel a.excess.le
  linarith only [Nat.mul_le_mul_left (F s) (geom_bound a),
    congrArg (fun z : ℕ => F s^2*z) x,
    congrArg (fun z : ℕ => F s*z*T s e*N s e) sub]

end OddSeven

/-! The least positive residue of the integral gap at every cut. -/

namespace OddSeven
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma gap_arith {a b d u v k w p q z : ℕ} (u₁ : a+b = w*p)
    (u₂ : u+v = w*q) (cmp : u+v < a+b) (bv : b ≤ v)
    (top : (k+1)*a ≤ d+k*u) (pay : d ≤ a+z) :
    0 < p-q ∧ w*(k*(p-q)) ≤ z := by
  have pq : q < p := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le w)
    omega
  have h := Nat.sub_add_cancel pq.le
  refine ⟨by omega,?_⟩
  linarith only [top,pay,Nat.mul_le_mul_left k bv,
    congrArg (fun y : ℕ => k*y) u₁,congrArg (fun y : ℕ => k*y) u₂,
    congrArg (fun y : ℕ => k*w*y) h]

lemma gap_cut {s l r : Finset ℕ} {e : ℕ → ℕ} {m t : ℕ}
    (a : Profile s e) (d : Disjoint l r) (u : l ∪ r=s) (ne : r.Nonempty)
    (cut : ∀ i ∈ r,m < i ∧ t ≤ X e i) :
    0 < delta s l r e ∧
    F s*(m*t*delta s l r e) ≤ F r^2*N l e*((R s-2*F s)*T s e+R s) := by
  have t₁ : l ⊆ s := u ▸ subset_union_left
  have t₂ : r ⊆ s := u ▸ subset_union_right
  obtain ⟨cmp,bv,top⟩ := change_all a t₂ ne cut
  obtain ⟨p,h⟩ := gap_arith (split_wb a d u) (split_uv e d u) cmp bv top (weighted a)
  have wp : 0 < weight l r e :=
    Nat.mul_pos (pow_pos (prof_pos a t₁).2.1 _) (prof_pos a t₂).2.2.1
  obtain ⟨f,n⟩ := fsplit e d u
  refine ⟨p,Nat.le_of_mul_le_mul_left ?_ wp⟩
  change weight l r e*(m*t*delta s l r e) ≤ _ at h
  calc
    _ = F s*(weight l r e*(m*t*delta s l r e)) := by ring
    _ ≤ F s*(F s*((R s-2*F s)*T s e+R s)*N s e) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [f,n];unfold weight;ring

end OddSeven

/-! A lower bound for the cost of all unassigned exponents. -/

namespace OddSeven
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

end OddSeven

/-! Arithmetic and geometric means constrain every remaining support. -/

namespace OddSeven
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

def A (s : Finset ℕ) (e : ℕ → ℕ) := ∏ i ∈ s,M e i
def Y (s : Finset ℕ) (e : ℕ → ℕ) := ∏ i ∈ s,G e i
def ZP (s : Finset ℕ) (e : ℕ → ℕ) := ∏ i ∈ s,Z e i

lemma z_id (s : Finset ℕ) (e : ℕ → ℕ) : ZP s e=T s e*N s e := (scalar s e).2.2.2

lemma mass_bounds {s : Finset ℕ} {e : ℕ → ℕ} (a : Profile s e) :
    1000000000*Y s e ≤ ZP s e ∧
    16*((R s-2*F s)*T s e+R s) ≤ F s*T s e := by
  have cmp := a.small
  have big := a.many
  have high : R s ≤ 3*F s := by omega
  have gap : 20*(R s-2*F s) ≤ F s := by omega
  have fs := (prof_pos a (Subset.refl s)).2.1
  constructor
  · have g : F s*Y s e ≤ R s*N s e := geom_bound a
    rw [z_id]
    apply Nat.le_of_mul_le_mul_left _ fs
    linarith only [g,Nat.mul_le_mul_right (N s e) high,
      Nat.mul_le_mul_left (F s*N s e) big,Nat.zero_le (F s*N s e)]
  linarith only [Nat.mul_le_mul_right (T s e) gap,Nat.mul_le_mul_left (F s) big,
    high,Nat.zero_le (F s)]

lemma large_A {s : Finset ℕ} {e : ℕ → ℕ} (a : Profile s e) :
    1999999999*ZP s e ≤ 1000000000*A s e := by
  have g : A s e+Y s e=2*ZP s e := a.eq
  linarith only [g,(mass_bounds a).1]

lemma budget {s l r : Finset ℕ} {e : ℕ → ℕ} (a : Profile s e)
    (d : Disjoint l r) (u : l ∪ r=s) :
    let w := 1999999999*ZP l e*F r
    let k := 1000000000*A l e*R r
    (r.card*w)^r.card ≤ (k-w)^r.card*(T r e*F r) := by
  intro w k
  have sub : r ⊆ s := u ▸ subset_union_right
  have good (i : ℕ) (hi : i ∈ r) := (a.range i (sub hi)).1
  let x (i : ℕ) := H e i*(i-1)
  let L := ∏ i ∈ r,x i
  let J := L+(∑ i ∈ r,∏ j ∈ r.erase i,x j)
  have pay : J*(F r*A r e) ≤ L*(R r*ZP r e) := weighted_cost good
  have lp : 0 < ZP r e := by
    obtain ⟨_,_,n,t⟩ := prof_pos a sub
    rw [z_id];exact Nat.mul_pos t n
  have m : A s e=A l e*A r e := by unfold A;rw [← u,prod_union d]
  have z : ZP s e=ZP l e*ZP r e := by unfold ZP;rw [← u,prod_union d]
  have tax := large_A a
  rw [z,m] at tax
  have c : w*J ≤ k*L := by
    apply Nat.le_of_mul_le_mul_right _ lp
    unfold w k
    linarith only [Nat.mul_le_mul_left (F r*J) tax,
      Nat.mul_le_mul_left (1000000000*A l e) pay]
  have p (i : ℕ) (hi : i ∈ r) : 0 < x i :=
    Nat.mul_pos (Nat.succ_pos _) (by have := good i hi;omega)
  have b := mean_cost x p c
  rw [show (∏ i ∈ r,x i)=T r e*F r from prod_mul_distrib] at b
  exact b

end OddSeven

/-! Bounds obtained by multiplying a linear congruence by an arbitrary positive denominator. -/

namespace OddSeven
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

def distance (a b c h k : ℕ) :=
  let u := k*a%c
  let v := k*b%c
  if u*h ≤ v then c-v else c-v-(c-u)*h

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

lemma gap_form {s l r : Finset ℕ} {e : ℕ → ℕ}
    (d : Disjoint l r) (u : l ∪ r=s) (p : 0 < delta s l r e) :
    2*ZP l e*F r^2*T r e =
      R r*Y l e*F r+R r*A l e*(∏ i ∈ r,C e i)+delta s l r e := by
  have tu : T s e=T l e*T r e := by unfold T;rw [← u,prod_union d]
  unfold delta at *
  have v := Nat.sub_add_cancel (show numer l r e ≤ bound s l r e by omega)
  unfold bound numer at *
  rw [z_id]
  rw [tu] at v ⊢
  unfold Y A
  linarith only [v]

end OddSeven

/-! Integer tests for the remaining exponents, with the multipliers chosen by Euclidean division. -/

namespace OddSeven
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

def denomChoice (a b c h : ℕ) : ℕ :=
  Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ k => k)
    (fun _ prev x y j k =>
      if y=0 then k else
      if y*h ≤ c ∧ c ≤ 16*distance a b c h k then k else
        prev y (x%y) k (j+x/y*k)) 116 c (a%c) 0 1

def factor (p : ℕ) := (p^16).log2

structure View where
  rad : ℕ
  phi : ℕ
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
  ⟨v.rad,v.phi,v.m-1,v.r/p,v.f/(p-1),v.w/factor p,x,v.n*x,v.h*(d+1),v.a*a,v.b*g⟩

def rankBits (v : View) := (v.f^2*v.n).log2+53
def volume (m L : ℕ) := (16*(L+5))^m*2^(m*(m-1)/2)
def firstLimit (v : View) := min (2^58/v.h) (volume v.m (rankBits v)/v.w)
def nextLimit (v : View) (z : ℕ) :=
  let b := z.log2+1
  16*(b+5)*volume (v.m-1) (rankBits v+b)/v.w

def impossible (v : View) (h : ℕ) : Bool :=
  let j := 1999999999*(v.h*v.n)*v.f
  let p := 1000000000*v.a*v.r
  decide (v.h*h < 54000000000) || decide (p ≤ j) ||
    decide ((p-j)^v.m*(h*v.f) < (v.m*j)^v.m)

def nextPower (v : View) (h : ℕ) : ℕ :=
  let a := 2*(v.h*v.n)*v.f^2
  let b := v.r*v.b*v.f
  let c := v.r*v.a
  let k := denomChoice a b c h
  let g := distance a b c h k
  if k=0 ∨ g=0 then 2^(rankBits v) else
    k*v.f^2*v.n*((v.rad-2*v.phi)*(v.h*h)+v.rad)/(v.phi*4*g)

def frontier (v : View) : ℕ :=
  let h := firstLimit v
  if impossible v h then 0 else
    let x := min (2^(rankBits v)) (nextPower v h)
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

def branch (v : View) (z p : ℕ) (test : View → Bool) : Bool :=
  onRange v z p (eMin p v.x) (eEnd p z) test

def run (depth : ℕ) : View → List ℕ → Bool :=
  Nat.rec (motive:=fun _ => View → List ℕ → Bool)
    (fun v _ => decide (frontier v < v.x))
    (fun _ prev v ps =>
      let z := frontier v
      decide (z < v.x) || ps.all fun p => branch v z p fun u => prev u (ps.erase p)) depth

def primes (q : ℕ) := [5,7,11,13,17,19,q]
def initial (q : ℕ) : View :=
  let r := 5*7*11*13*17*19*q
  let f := 4*6*10*12*16*18*(q-1)
  ⟨r,f,7,r,f,((primes q).map factor).prod,1,1,1,1,1⟩

end OddSeven

/-! Uniform bounds from the rank of the prime power and scaled binary logarithms. -/

namespace OddSeven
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

lemma factor_high {p : ℕ} (hp : 5 ≤ p) (h : p ≤ 31) : factor p ≤ 80 := by
  have b : 2^factor p ≤ 2^80 :=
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

lemma rank_volume {r : Finset ℕ} {e : ℕ → ℕ} {k : ℕ}
    (hp : ∀ i ∈ r,5 ≤ i ∧ i ≤ 31)
    (h : ∀ i ∈ r,X e i ≤ 2^k*∏ j ∈ r.filter (fun j => X e j < X e i),X e j) :
    T r e*factors r ≤ volume r.card k := by
  let f (i : ℕ) := (r.filter fun j => X e j < X e i).card
  have pos (i : ℕ) (hi : i ∈ r) : 0 < X e i := posX (hp i hi).1
  have point (i : ℕ) (hi : i ∈ r) : H e i*factor i ≤ 16*(k+5)*2^f i := by
    have y : X e i ≤ (2^k)^(2^f i) := rank_ceiling (X e) pos h i hi
    rw [← pow_mul] at y
    have g := upper_exp (d:=e i) (hp i hi).1 y
    have l := factor_high (hp i hi).1 (hp i hi).2
    have u : 0 < 2^f i := by positivity
    unfold H
    linarith only [g,l,u]
  have step : (∏ i ∈ r,H e i*factor i) ≤ ∏ i ∈ r,16*(k+5)*2^f i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) point
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,Finset.prod_pow_eq_pow_sum] at step
  have b : 2*(∑ i ∈ r,f i)+r.card ≤ r.card*r.card := total_rank r (X e)
  have bd : (∑ i ∈ r,f i) ≤ r.card*(r.card-1)/2 := by rw [Nat.mul_sub,mul_one];omega
  exact step.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bd))

end OddSeven

/-! Successive bounds, including an improved volume estimate after finding a cap for the next power. -/

namespace OddSeven
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma coarse_cut {s l r : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
    (a : Profile s e) (cap : T s e ≤ 2^58)
    (d : Disjoint l r) (u : l ∪ r=s) (ne : r.Nonempty)
    (cut : ∀ i ∈ r,t ≤ X e i) :
    t ≤ 2^52*F r^2*N l e := by
  have sub : r ⊆ s := u ▸ subset_union_right
  obtain ⟨p,h⟩ := gap_cut (m:=4) a d u ne fun i hi => ⟨(a.range i (sub hi)).1,cut i hi⟩
  have y := Nat.le_mul_of_pos_right (4*t) p
  have f := (prof_pos a (Subset.refl s)).2.1
  have c := (mass_bounds a).2.trans (Nat.mul_le_mul_left _ cap)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 64) f)
  linarith only [h,Nat.mul_le_mul_left (F s) y,Nat.mul_le_mul_left (F r^2*N l e) c]

lemma ranked {s l r : Finset ℕ} {e : ℕ → ℕ} {k : ℕ}
    (a : Profile s e) (cap : T s e ≤ 2^58)
    (d : Disjoint l r) (u : l ∪ r=s) (b : 2^52*F r^2*N l e ≤ 2^k) :
    ∀ i ∈ r,X e i ≤ 2^k*∏ j ∈ r.filter (fun j => X e j < X e i),X e j := by
  intro i hi
  let v := r.filter (fun j => X e j < X e i)
  let w := r.filter (fun j => ¬ X e j < X e i)
  have vs : v ⊆ r := filter_subset _ _
  have ws : w ⊆ r := filter_subset _ _
  have ds : Disjoint l v := d.mono_right vs
  have sub : r ⊆ s := u ▸ subset_union_right
  have idn : v ∪ w=r := filter_union_filter_not_eq _ _
  have cut : Disjoint (l ∪ v) w := by
    refine disjoint_union_left.mpr ⟨d.mono_right ws,?_⟩
    exact disjoint_left.mpr fun _ hj hk => (mem_filter.mp hk).2 (mem_filter.mp hj).2
  have row : l ∪ v ∪ w = s := by rw [union_assoc,idn,u]
  have bound := coarse_cut (t:=X e i) a cap cut row
    ⟨i,mem_filter.mpr ⟨hi,lt_irrefl _⟩⟩ fun j hj => le_of_not_gt (mem_filter.mp hj).2
  have f : F w ≤ F r :=
    prod_le_prod_of_subset_of_one_le ws (fun _ _ => Nat.zero_le _)
      (fun j hj _ => by have := (a.range j (sub hj)).1;omega)
  have m : N (l ∪ v) e=N l e*N v e := prod_union ds
  rw [m,← mul_assoc] at bound
  exact bound.trans (Nat.mul_le_mul_right _
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f _))).trans b))

lemma rank_exp (f n : ℕ) :
    2^52*f^2*n ≤ 2^((f^2*n).log2+53) := by
  have b := Nat.mul_le_mul_left (2^52) (ub_log (f^2*n)).le
  rw [← pow_add,show 52+((f^2*n).log2+1)=(f^2*n).log2+53 by omega] at b
  rw [mul_assoc]
  exact b

lemma second_volume {r : Finset ℕ} {e : ℕ → ℕ} {k b : ℕ}
    (hp : ∀ i ∈ r,5 ≤ i ∧ i ≤ 31)
    (h : ∀ i ∈ r,X e i ≤ 2^k*∏ j ∈ r.filter (fun j => X e j < X e i),X e j)
    {p : ℕ} (hm : p ∈ r) (n : X e p ≤ 2^b) :
    T r e*factors r ≤ 16*(b+5)*volume (r.card-1) (k+b) := by
  have rem (i : ℕ) (hi : i ∈ r.erase p) :
      X e i ≤ 2^(k+b)*∏ j ∈ (r.erase p).filter (fun j => X e j < X e i),X e j := by
    let v := (r.erase p).filter (fun j => X e j < X e i)
    have small : r.filter (fun j => X e j < X e i) ⊆ insert p v := by
      intro j hj
      rcases eq_or_ne j p with rfl|a
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_filter.mpr
        ⟨mem_erase.mpr ⟨a,(mem_filter.mp hj).1⟩,(mem_filter.mp hj).2⟩)
    have extra : ∀ j ∈ insert p v,j ∉ r.filter (fun j => X e j < X e i) → 1 ≤ X e j := by
      intro j hj _
      have h₁ : j ∈ r := by
        rcases mem_insert.mp hj with rfl|w
        · exact hm
        exact (mem_erase.mp (mem_filter.mp w).1).2
      exact posX (hp j h₁).1
    have g := prod_le_prod_of_subset_of_one_le small (fun _ _ => Nat.zero_le _) extra
    rw [prod_insert (by simp [v] : p ∉ v)] at g
    rw [pow_add,mul_assoc]
    exact (h i (mem_erase.mp hi).2).trans (Nat.mul_le_mul_left _
      (g.trans (Nat.mul_le_mul_right _ n)))
  have rest := rank_volume (fun j hj => hp j (mem_erase.mp hj).2) rem
  have pt : H e p*factor p ≤ 16*(b+5) := by
    have l := upper_exp (d:=e p) (hp p hm).1 n
    have g := factor_high (hp p hm).1 (hp p hm).2
    unfold H
    linarith only [l,g]
  rw [card_erase_of_mem hm] at rest
  unfold T factors at *
  rw [← mul_prod_erase r (H e) hm,← mul_prod_erase r factor hm,mul_mul_mul_comm]
  exact Nat.mul_le_mul pt rest

end OddSeven

/-! State invariant for the search by increasing prime powers. -/

namespace OddSeven
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

structure Fits (s l r : Finset ℕ) (e : ℕ → ℕ) (v : View) : Prop where
  prof : Profile s e
  cap : T s e ≤ 2^58
  dj : Disjoint l r
  row : l ∪ r=s
  rad : v.rad=R s
  phi : v.phi=F s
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

variable {s l r : Finset ℕ} {e : ℕ → ℕ} {v : View}

lemma Fits.sub (f : Fits s l r e v) : r ⊆ s := f.row ▸ subset_union_right

lemma Fits.pre (f : Fits s l r e v) : l ⊆ s := f.row ▸ subset_union_left

lemma Fits.small (f : Fits s l r e v) (i : ℕ) (hi : i ∈ r) :
    5 ≤ i ∧ i ≤ 31 := ⟨(f.prof.range i (f.sub hi)).1,(f.prof.range i (f.sub hi)).2.1⟩

lemma Fits.volume_bound (f : Fits s l r e v) :
    ∀ i ∈ r,X e i ≤ 2^(rankBits v)*∏ j ∈ r.filter (fun j => X e j < X e i),X e j := by
  apply ranked f.prof f.cap f.dj f.row
  unfold rankBits
  rw [f.tot,f.size]
  exact rank_exp _ _

lemma Fits.total (f : Fits s l r e v) : T s e=T l e*T r e := by
  unfold T
  rw [← f.row,prod_union f.dj]

lemma Fits.weight_pos (f : Fits s l r e v) : 0 < factors r :=
  prod_pos fun i hi => factor_low (f.small i hi).1

lemma Fits.first (f : Fits s l r e v) : T r e ≤ firstLimit v := by
  unfold firstLimit
  rw [f.divs,f.logs,f.count]
  refine le_min ?_ ((Nat.le_div_iff_mul_le f.weight_pos).mpr
    (rank_volume f.small f.volume_bound))
  have g := f.cap
  rw [f.total,mul_comm] at g
  exact (Nat.le_div_iff_mul_le (prof_pos f.prof f.pre).2.2.2).mpr g

lemma Fits.next (f : Fits s l r e v) {p z : ℕ} (hm : p ∈ r) (n : X e p ≤ z) :
    T r e ≤ nextLimit v z := by
  unfold nextLimit
  rw [f.logs,f.count]
  exact (Nat.le_div_iff_mul_le f.weight_pos).mpr
    (second_volume f.small f.volume_bound hm (n.trans (ub_log z).le))

lemma Fits.possible (f : Fits s l r e v) {h : ℕ} (le : T r e ≤ h) (ne : r.Nonempty) :
    impossible v h=false := by
  have count : 54000000000 ≤ v.h*h := by
    have := f.prof.many
    rw [f.total] at this
    rw [f.divs]
    exact this.trans (Nat.mul_le_mul_left _ le)
  let j := 1999999999*(v.h*v.n)*v.f
  let p := 1000000000*v.a*v.r
  have c : (v.m*j)^v.m ≤ (p-j)^v.m*(h*v.f) := by
    unfold j p
    rw [f.count,f.divs,f.size,← z_id,f.tot,f.mom,f.prod]
    exact (budget f.prof f.dj f.row).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le))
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
    exact (pow_pos (Nat.mul_pos m jp) _).not_ge c
  change (decide (v.h*h<54000000000) || decide (p ≤ j) ||
    decide ((p-j)^v.m*(h*v.f)<(v.m*j)^v.m))=false
  simp only [decide_eq_false count.not_gt,decide_eq_false gt.not_ge,
    decide_eq_false c.not_gt,Bool.or_self]

end OddSeven

/-! The integer tests retain the smallest remaining prime power. -/

namespace OddSeven
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

variable {s l r : Finset ℕ} {e : ℕ → ℕ} {v : View}

lemma Fits.pow_bound (f : Fits s l r e v) {t : ℕ} (ne : r.Nonempty)
    (low : ∀ i ∈ r,t ≤ X e i) : t ≤ 2^(rankBits v) := by
  refine (coarse_cut f.prof f.cap f.dj f.row ne low).trans ?_
  unfold rankBits
  rw [f.tot,f.size]
  exact rank_exp _ _

lemma Fits.multiplier (f : Fits s l r e v) {h t k : ℕ} (ne : r.Nonempty)
    (low : ∀ i ∈ r,t ≤ X e i) (le : T r e ≤ h) (pk : 0 < k) :
    let a := 2*(v.h*v.n)*v.f^2
    let b := v.r*v.b*v.f
    let c := v.r*v.a
    t*(v.phi*4*distance a b c h k) ≤ k*v.f^2*v.n*((v.rad-2*v.phi)*(v.h*h)+v.rad) := by
  intro a b c
  obtain ⟨pos,g⟩ := gap_cut (m:=4) f.prof f.dj f.row ne
    (fun i hi => ⟨(f.small i hi).1,low i hi⟩)
  have cp : 0 < c := by
    unfold c
    rw [f.prod,f.mom]
    apply Nat.mul_pos (prof_pos f.prof f.sub).1
    apply prod_pos
    intro i hi
    have q := (f.prof.range i (f.pre hi)).1
    have z := (f.prof.range i (f.pre hi)).2.2
    have t₁ : 0 < Z e i := (local_facts.2.1 (by omega : 2 ≤ i) (e i))
    have t₂ : Z e i < M e i :=
      (local_facts.2.2.1 (p:=i) (by omega) (by omega : 0 < e i)).1
    exact t₁.trans t₂
  have idn : a*T r e=b+c*(∏ i ∈ r,C e i)+delta s l r e := by
    unfold a b c
    rw [f.divs,f.size,← z_id,f.tot,f.prod,f.geo,f.mom]
    exact gap_form f.dj f.row pos
  have m := distance_le cp pos le pk idn
  have pay : (R s-2*F s)*T s e+R s ≤ (R s-2*F s)*(v.h*h)+R s := by
    rw [f.total,f.divs]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)) _
  rw [f.phi,f.tot,f.size,f.rad]
  linarith only [Nat.mul_le_mul_left (t*F s*4) m,Nat.mul_le_mul_left k g,
    Nat.mul_le_mul_left (k*F r^2*N l e) pay]

lemma Fits.pow_improved (f : Fits s l r e v) {h t : ℕ} (ne : r.Nonempty)
    (low : ∀ i ∈ r,t ≤ X e i) (le : T r e ≤ h) : t ≤ nextPower v h := by
  unfold nextPower
  dsimp only
  split_ifs with h₀
  · exact f.pow_bound ne low
  push Not at h₀
  have phi : 0 < v.phi := by rw [f.phi];exact (prof_pos f.prof (Subset.refl s)).2.1
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos phi (by decide))
    (Nat.pos_of_ne_zero h₀.2))).mpr
  exact f.multiplier ne low le (Nat.pos_of_ne_zero h₀.1)

theorem Fits.front (f : Fits s l r e v) {p : ℕ} (hm : p ∈ r)
    (low : ∀ i ∈ r,X e p ≤ X e i) : X e p ≤ frontier v := by
  have ne : r.Nonempty := ⟨p,hm⟩
  let z := min (2^(rankBits v)) (nextPower v (firstLimit v))
  have u : X e p ≤ z := le_min (f.pow_bound ne low) (f.pow_improved ne low f.first)
  have ux : ¬ z < v.x := not_lt_of_ge ((f.prev p hm).trans u)
  have v₁ := f.next hm u
  unfold frontier
  dsimp only
  rw [f.possible f.first ne,if_neg (by decide : ¬ false=true),if_neg ux]
  split_ifs with z₁ z₂
  · exact u
  · exact False.elim (Bool.false_ne_true ((f.possible v₁ ne).symm.trans z₂))
  exact le_min u (f.pow_improved ne low v₁)

end OddSeven

/-! Subdividing the top level into disjoint integer intervals. -/

namespace OddSeven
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

def powerTest (q p : ℕ) (u : View) := run 3 u ((primes q).erase p)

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

lemma full {q : ℕ} (h : ∀ p ∈ primes q, Band q p 2 50)
    (b : ((primes q).all (fun i => decide (eEnd i (frontier (initial q)) ≤ 50)))=true) :
    run 4 (initial q) (primes q)=true := by
  change (decide (frontier (initial q) < (initial q).x) ||
    (primes q).all fun p => branch (initial q) (frontier (initial q)) p (powerTest q p))=true
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.all_eq_true.mpr
  intro p hp
  have high := of_decide_eq_true (List.all_eq_true.mp b p hp)
  unfold branch onRange
  apply range_iff.mpr
  intro i lo hi
  exact range_iff.mp (h p hp).checked i ((le_max_left _ _).trans lo) (hi.trans_le high)

end OddSeven

/-! A successful finite check excludes every profile represented by the state. -/

namespace OddSeven
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

variable {s l r : Finset ℕ} {e : ℕ → ℕ} {v : View}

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

lemma Fits.advance (f : Fits s l r e v) {p : ℕ} (hm : p ∈ r)
    (low : ∀ i ∈ r,X e p ≤ X e i) :
    Fits s (insert p l) (r.erase p) e (step v p (e p)) := by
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
  refine ⟨f.prof,f.cap,dj,row,f.rad,f.phi,?_,?_,?_,?_,?_,?_,?_,?_,posX hi,?_⟩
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

theorem no_search {ps : List ℕ} {d : ℕ} (f : Fits s l r e v)
    (support : ∀ i ∈ r,i ∈ ps) (cnt : d < r.card)
    (test : run d v ps=true) : False := by
  induction d generalizing l r v ps with
  | zero =>
    obtain ⟨i,hi,lo⟩ := r.exists_min_image (X e) (card_pos.mp cnt)
    change decide (frontier v < v.x)=true at test
    exact ((f.prev i hi).trans (f.front hi lo)).not_gt (of_decide_eq_true test)
  | succ d ih =>
    obtain ⟨i,hi,lo⟩ := r.exists_min_image (X e) (card_pos.mp (by omega))
    have y := f.front hi lo
    have x := f.prev i hi
    change (decide (frontier v < v.x) ||
      ps.all fun p => branch v (frontier v) p fun w => run d w (ps.erase p))=true at test
    rcases Bool.or_eq_true_iff.mp test with t|t
    · exact (x.trans y).not_gt (of_decide_eq_true t)
    have one := List.all_eq_true.mp t i (support i hi)
    obtain ⟨a,_,he⟩ := f.prof.range i (f.sub hi)
    obtain ⟨bottom,top⟩ := exponent_interval (p:=i) (d:=e i) a he f.pos x y
    unfold branch onRange at one
    have j := range_iff.mp one (e i) bottom top
    change (decide (X e i < v.x) || decide (frontier v < X e i) ||
      run d (step v i (e i)) (ps.erase i))=true at j
    simp only [decide_eq_false x.not_gt,decide_eq_false y.not_gt,Bool.false_or] at j
    refine ih (f.advance hi lo) ?_ ?_ j
    · intro k hk
      exact (List.mem_erase_of_ne (mem_erase.mp hk).1).mpr (support k (mem_erase.mp hk).2)
    rw [card_erase_of_mem hi]
    omega

end OddSeven

/-! The starting state and the link to the precise reduction hypothesis. -/

namespace OddSeven
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma init_equations {s : Finset ℕ} {q : ℕ} (a : q ∈ ({23,29,31} : Finset ℕ))
    (b : s={5,7,11,13,17,19,q}) :
    (initial q).rad=R s ∧ (initial q).phi=F s ∧ (initial q).w=factors s ∧
    ∀ i ∈ s,i ∈ primes q := by
  subst s
  simp only [mem_insert,mem_singleton] at a
  rcases a with rfl|rfl|rfl <;>
    norm_num [initial,R,F,factors,primes]

theorem excluded {s : Finset ℕ} {e : ℕ → ℕ} {q : ℕ}
    (a : q ∈ ({23,29,31} : Finset ℕ)) (b : s={5,7,11,13,17,19,q})
    (prof : Profile s e) (cap : T s e ≤ 2^58)
    (test : run 4 (initial q) (primes q)=true) : False := by
  obtain ⟨r,w,l,p⟩ := init_equations a b
  have f : Fits s ∅ s e (initial q) := by
    refine ⟨prof,cap,disjoint_empty_left _,empty_union _,r,w,prof.card.symm,r,w,l,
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
  exact no_search f p (by rw [prof.card];decide) test

lemma finish (test : ∀ q ∈ ({23,29,31} : Finset ℕ),run 4 (initial q) (primes q)=true) : H1 := by
  intro s e hs hp facts shape cap _ _ eq
  obtain ⟨q,hq,row,low,_⟩ := shape
  have prof := get_profile (e:=e) hs (fun i hi => (hp i hi).2.1) hq row low
    facts.2.2.2.1 facts.1 eq
  exact excluded hq row prof cap (test q hq)

end OddSeven

namespace OddSeven
open Finset

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells31_5_2 : Band 31 5 2 50 := ⟨by decide +kernel⟩

lemma row31_5 : Band 31 5 2 50 :=
  cells31_5_2

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells31_7_2 : Band 31 7 2 50 := ⟨by decide +kernel⟩

lemma row31_7 : Band 31 7 2 50 :=
  cells31_7_2

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells31_11_2 : Band 31 11 2 50 := ⟨by decide +kernel⟩

lemma row31_11 : Band 31 11 2 50 :=
  cells31_11_2

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells31_13_2 : Band 31 13 2 50 := ⟨by decide +kernel⟩

lemma row31_13 : Band 31 13 2 50 :=
  cells31_13_2

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells31_17_2 : Band 31 17 2 50 := ⟨by decide +kernel⟩

lemma row31_17 : Band 31 17 2 50 :=
  cells31_17_2

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells31_19_2 : Band 31 19 2 50 := ⟨by decide +kernel⟩

lemma row31_19 : Band 31 19 2 50 :=
  cells31_19_2

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells31_31_2 : Band 31 31 2 50 := ⟨by decide +kernel⟩

lemma row31_31 : Band 31 31 2 50 :=
  cells31_31_2

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8000 in
theorem verified31 : run 4 (initial 31) (primes 31)=true := by
  refine full ?_ (by decide +kernel)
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

end OddSeven

namespace OddSeven
open Finset

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells29_5_2 : Band 29 5 2 50 := ⟨by decide +kernel⟩

lemma row29_5 : Band 29 5 2 50 :=
  cells29_5_2

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells29_7_2 : Band 29 7 2 50 := ⟨by decide +kernel⟩

lemma row29_7 : Band 29 7 2 50 :=
  cells29_7_2

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells29_11_2 : Band 29 11 2 50 := ⟨by decide +kernel⟩

lemma row29_11 : Band 29 11 2 50 :=
  cells29_11_2

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells29_13_2 : Band 29 13 2 50 := ⟨by decide +kernel⟩

lemma row29_13 : Band 29 13 2 50 :=
  cells29_13_2

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells29_17_2 : Band 29 17 2 50 := ⟨by decide +kernel⟩

lemma row29_17 : Band 29 17 2 50 :=
  cells29_17_2

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells29_19_2 : Band 29 19 2 50 := ⟨by decide +kernel⟩

lemma row29_19 : Band 29 19 2 50 :=
  cells29_19_2

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells29_29_2 : Band 29 29 2 18 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells29_29_18 : Band 29 29 18 50 := ⟨by decide +kernel⟩

lemma row29_29 : Band 29 29 2 50 :=
  (glue cells29_29_2 cells29_29_18)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8000 in
theorem verified29 : run 4 (initial 29) (primes 29)=true := by
  refine full ?_ (by decide +kernel)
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

end OddSeven

namespace OddSeven
open Finset

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_5_2 : Band 23 5 2 22 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_5_22 : Band 23 5 22 24 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_5_24 : Band 23 5 24 25 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_5_25 : Band 23 5 25 26 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_5_26 : Band 23 5 26 27 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_5_27 : Band 23 5 27 28 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_5_28 : Band 23 5 28 29 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_5_29 : Band 23 5 29 31 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_5_31 : Band 23 5 31 33 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_5_33 : Band 23 5 33 35 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_5_35 : Band 23 5 35 38 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_5_38 : Band 23 5 38 50 := ⟨by decide +kernel⟩

lemma row23_5 : Band 23 5 2 50 :=
  (glue (glue (glue cells23_5_2 (glue cells23_5_22 cells23_5_24)) (glue cells23_5_25 (glue cells23_5_26 cells23_5_27))) (glue (glue cells23_5_28 (glue cells23_5_29 cells23_5_31)) (glue cells23_5_33 (glue cells23_5_35 cells23_5_38))))

end OddSeven

namespace OddSeven
open Finset

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_7_2 : Band 23 7 2 15 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_7_15 : Band 23 7 15 16 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_7_16 : Band 23 7 16 17 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_7_17 : Band 23 7 17 18 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_7_18 : Band 23 7 18 19 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_7_19 : Band 23 7 19 20 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_7_20 : Band 23 7 20 21 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_7_21 : Band 23 7 21 22 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_7_22 : Band 23 7 22 23 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_7_23 : Band 23 7 23 24 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_7_24 : Band 23 7 24 25 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_7_25 : Band 23 7 25 27 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_7_27 : Band 23 7 27 30 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_7_30 : Band 23 7 30 50 := ⟨by decide +kernel⟩

lemma row23_7 : Band 23 7 2 50 :=
  (glue (glue (glue cells23_7_2 (glue cells23_7_15 cells23_7_16)) (glue (glue cells23_7_17 cells23_7_18) (glue cells23_7_19 cells23_7_20))) (glue (glue cells23_7_21 (glue cells23_7_22 cells23_7_23)) (glue (glue cells23_7_24 cells23_7_25) (glue cells23_7_27 cells23_7_30))))

end OddSeven

namespace OddSeven
open Finset

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_11_2 : Band 23 11 2 10 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_11_10 : Band 23 11 10 11 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_11_11 : Band 23 11 11 12 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_11_12 : Band 23 11 12 13 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_11_13 : Band 23 11 13 14 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_11_14 : Band 23 11 14 15 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_11_15 : Band 23 11 15 16 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_11_16 : Band 23 11 16 17 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_11_17 : Band 23 11 17 18 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_11_18 : Band 23 11 18 19 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_11_19 : Band 23 11 19 20 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_11_20 : Band 23 11 20 21 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_11_21 : Band 23 11 21 22 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_11_22 : Band 23 11 22 24 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_11_24 : Band 23 11 24 50 := ⟨by decide +kernel⟩

lemma row23_11 : Band 23 11 2 50 :=
  (glue (glue (glue cells23_11_2 (glue cells23_11_10 cells23_11_11)) (glue (glue cells23_11_12 cells23_11_13) (glue cells23_11_14 cells23_11_15))) (glue (glue (glue cells23_11_16 cells23_11_17) (glue cells23_11_18 cells23_11_19)) (glue (glue cells23_11_20 cells23_11_21) (glue cells23_11_22 cells23_11_24))))

end OddSeven

namespace OddSeven
open Finset

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_13_2 : Band 23 13 2 8 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_13_8 : Band 23 13 8 9 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_13_9 : Band 23 13 9 10 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_13_10 : Band 23 13 10 11 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_13_11 : Band 23 13 11 12 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_13_12 : Band 23 13 12 13 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_13_13 : Band 23 13 13 14 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_13_14 : Band 23 13 14 15 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_13_15 : Band 23 13 15 16 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_13_16 : Band 23 13 16 17 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_13_17 : Band 23 13 17 18 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_13_18 : Band 23 13 18 19 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_13_19 : Band 23 13 19 21 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_13_21 : Band 23 13 21 22 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_13_22 : Band 23 13 22 23 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_13_23 : Band 23 13 23 50 := ⟨by decide +kernel⟩

lemma row23_13 : Band 23 13 2 50 :=
  (glue (glue (glue (glue cells23_13_2 cells23_13_8) (glue cells23_13_9 cells23_13_10)) (glue (glue cells23_13_11 cells23_13_12) (glue cells23_13_13 cells23_13_14))) (glue (glue (glue cells23_13_15 cells23_13_16) (glue cells23_13_17 cells23_13_18)) (glue (glue cells23_13_19 cells23_13_21) (glue cells23_13_22 cells23_13_23))))

end OddSeven

namespace OddSeven
open Finset

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_17_2 : Band 23 17 2 7 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_17_7 : Band 23 17 7 8 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_17_8 : Band 23 17 8 9 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_17_9 : Band 23 17 9 10 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_17_10 : Band 23 17 10 11 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_17_11 : Band 23 17 11 12 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_17_12 : Band 23 17 12 13 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_17_13 : Band 23 17 13 14 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_17_14 : Band 23 17 14 15 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_17_15 : Band 23 17 15 16 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_17_16 : Band 23 17 16 17 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_17_17 : Band 23 17 17 18 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_17_18 : Band 23 17 18 20 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_17_20 : Band 23 17 20 21 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_17_21 : Band 23 17 21 22 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_17_22 : Band 23 17 22 50 := ⟨by decide +kernel⟩

lemma row23_17 : Band 23 17 2 50 :=
  (glue (glue (glue (glue cells23_17_2 cells23_17_7) (glue cells23_17_8 cells23_17_9)) (glue (glue cells23_17_10 cells23_17_11) (glue cells23_17_12 cells23_17_13))) (glue (glue (glue cells23_17_14 cells23_17_15) (glue cells23_17_16 cells23_17_17)) (glue (glue cells23_17_18 cells23_17_20) (glue cells23_17_21 cells23_17_22))))

end OddSeven

namespace OddSeven
open Finset

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_19_2 : Band 23 19 2 6 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_19_6 : Band 23 19 6 7 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_19_7 : Band 23 19 7 8 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_19_8 : Band 23 19 8 9 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_19_9 : Band 23 19 9 10 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_19_10 : Band 23 19 10 11 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_19_11 : Band 23 19 11 12 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_19_12 : Band 23 19 12 13 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_19_13 : Band 23 19 13 14 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_19_14 : Band 23 19 14 15 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_19_15 : Band 23 19 15 16 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_19_16 : Band 23 19 16 17 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_19_17 : Band 23 19 17 18 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_19_18 : Band 23 19 18 19 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_19_19 : Band 23 19 19 21 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_19_21 : Band 23 19 21 50 := ⟨by decide +kernel⟩

lemma row23_19 : Band 23 19 2 50 :=
  (glue (glue (glue (glue cells23_19_2 cells23_19_6) (glue cells23_19_7 cells23_19_8)) (glue (glue cells23_19_9 cells23_19_10) (glue cells23_19_11 cells23_19_12))) (glue (glue (glue cells23_19_13 cells23_19_14) (glue cells23_19_15 cells23_19_16)) (glue (glue cells23_19_17 cells23_19_18) (glue cells23_19_19 cells23_19_21))))

end OddSeven

namespace OddSeven
open Finset

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_23_2 : Band 23 23 2 5 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_23_5 : Band 23 23 5 6 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_23_6 : Band 23 23 6 7 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_23_7 : Band 23 23 7 8 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_23_8 : Band 23 23 8 9 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_23_9 : Band 23 23 9 10 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_23_10 : Band 23 23 10 11 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_23_11 : Band 23 23 11 12 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_23_12 : Band 23 23 12 13 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_23_13 : Band 23 23 13 14 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_23_14 : Band 23 23 14 15 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_23_15 : Band 23 23 15 16 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_23_16 : Band 23 23 16 17 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_23_17 : Band 23 23 17 18 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_23_18 : Band 23 23 18 20 := ⟨by decide +kernel⟩

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8000 in
lemma cells23_23_20 : Band 23 23 20 50 := ⟨by decide +kernel⟩

lemma row23_23 : Band 23 23 2 50 :=
  (glue (glue (glue (glue cells23_23_2 cells23_23_5) (glue cells23_23_6 cells23_23_7)) (glue (glue cells23_23_8 cells23_23_9) (glue cells23_23_10 cells23_23_11))) (glue (glue (glue cells23_23_12 cells23_23_13) (glue cells23_23_14 cells23_23_15)) (glue (glue cells23_23_16 cells23_23_17) (glue cells23_23_18 cells23_23_20))))

end OddSeven

namespace OddSeven
open Finset


set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8000 in
theorem verified23 : run 4 (initial 23) (primes 23)=true := by
  refine full ?_ (by decide +kernel)
  intro p hp
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row23_5
  · exact row23_7
  · exact row23_11
  · exact row23_13
  · exact row23_17
  · exact row23_19
  · exact row23_23

end OddSeven

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2.H1 := by
  apply OddSeven.finish
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl
  · exact OddSeven.verified23
  · exact OddSeven.verified29
  exact OddSeven.verified31
