import OMAStatements.S_evans_lanoue_tree_from_random_subtree_lengths
-- Problem: Does the law of random spanning-subtree lengths determine a tree with edge lengths?
-- Upstream: statements/evans-lanoue-tree-from-random-subtree-lengths.lean (declaration OMA.S_evans_lanoue_tree_from_random_subtree_lengths.main)
-- Credit: @holy-liu
-- Proof developed with OpenAI Codex. The statement is by @cenyejinxi.
-- This is an alternative proof. The earlier accepted solution was contributed
-- by @yuka30240. Both approaches use rooted polynomials and centroid splits.
-- Credit: @yuka30240
-- Source: https://lefttosolve.com/r/170798
-- The following credits are retained from the previous version. The public
-- notes on side selection and the rooted polynomial also informed this proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/evans-lanoue-tree-from-random-subtree-lengths.R1.lean
-- Credit: @JasonZhu314
-- Source: F. Lin, https://arxiv.org/pdf/2612.02091, Lemma 2.2 and Appendix E.
-- GlobalLift
section
open Polynomial Finset
namespace GlobalLift
noncomputable section
variable {K : Type} [Field K]
theorem normalized_zero (P H : K[X]) (h : P ∣ H)
    (deg : H.natDegree ≤ P.natDegree) (p : eval 1 P ≠ 0)
    (z : eval 1 H = 0) : H = 0 := by
  obtain ⟨Q,rfl⟩ := h
  rw [eval_mul] at z
  have q := (mul_eq_zero.mp z).resolve_left p
  have pn : P ≠ 0 := by
    intro e
    exact p (by rw [e, eval_zero])
  by_cases qn : Q = 0
  · rw [qn,mul_zero]
  rw [natDegree_mul pn qn] at deg
  have eq := eq_C_of_natDegree_eq_zero (p := Q) (by omega)
  rw [eq,eval_C] at q
  rw [eq,q,map_zero,mul_zero]
theorem first_term {R : Type} [CommRing R] (P Q : R[X]) (n : ℕ)
    (h : ∀ j < n, P.coeff j = 0) :
    (P*Q).coeff n = P.coeff n * Q.coeff 0 := by
  rw [coeff_mul]
  refine sum_eq_single (n,0) ?_ ?_
  · rintro ⟨i,j⟩ mem ne
    have eq : i+j = n := mem_antidiagonal.mp mem
    have lt : i < n := by
      by_contra e
      exact ne (Prod.ext (show i=n by omega) (show j=0 by omega))
    exact (congrArg (fun a => a * Q.coeff j) (h i lt)).trans (zero_mul _)
  · simp
theorem first_difference {R : Type} [CommRing R]
    (A B A' B' : R[X]) (n : ℕ)
    (a : ∀ j < n, A.coeff j = A'.coeff j)
    (b : ∀ j < n, B.coeff j = B'.coeff j) :
    (A*B - A'*B').coeff n =
      (A.coeff n - A'.coeff n) * B.coeff 0 +
      (B.coeff n - B'.coeff n) * A'.coeff 0 := by
  rw [show A*B - A'*B' = (A-A')*B + (B-B')*A' by ring, coeff_add]
  have f : ∀ j < n, (A-A').coeff j = 0 := by
    intro j hj
    rw [coeff_sub,a j hj,sub_self]
  have g : ∀ j < n, (B-B').coeff j = 0 := by
    intro j hj
    rw [coeff_sub,b j hj,sub_self]
  rw [first_term _ B n f,first_term _ A' n g,coeff_sub,coeff_sub]
theorem separate (A B A' B' : K[X][X])
    (prod : A*B = A'*B')
    (norm : ∀ n, eval 1 (A.coeff n - A'.coeff n) = 0)
    (degree : ∀ n, (A.coeff n - A'.coeff n).natDegree ≤ (A'.coeff 0).natDegree)
    (nz : eval 1 (A'.coeff 0) ≠ 0)
    (cop : IsCoprime (A'.coeff 0) (B.coeff 0)) :
    A = A' ∧ B = B' := by
  have nn : A'.coeff 0 ≠ 0 := by
    intro e
    exact nz (by rw [e,eval_zero])
  have h : ∀ n, A.coeff n = A'.coeff n ∧ B.coeff n = B'.coeff n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have eq := first_difference A B A' B' n
        (fun j hj => (ih j hj).1) (fun j hj => (ih j hj).2)
      rw [prod, sub_self, coeff_zero] at eq
      have dv : A'.coeff 0 ∣ (A.coeff n - A'.coeff n) * B.coeff 0 := by
        refine ⟨-(B.coeff n - B'.coeff n),?_⟩
        rw [mul_neg, mul_comm (A'.coeff 0)]
        exact eq_neg_of_add_eq_zero_left eq.symm
      have u := normalized_zero _ _ (cop.dvd_of_dvd_mul_right dv)
        (degree n) nz (norm n)
      rw [u,zero_mul,zero_add] at eq
      exact ⟨sub_eq_zero.mp u,sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_right nn)⟩
  exact ⟨Polynomial.ext fun n => (h n).1,Polynomial.ext fun n => (h n).2⟩
theorem power_coprime (l m : ℕ) (hm : 0 < m) :
    IsCoprime ((X:K[X])^l) (X^m-1) := by
  have c : IsCoprime (X:K[X]) (X^m-1) := by
    refine ⟨X^(m-1),-1,?_⟩
    rw [← pow_succ, Nat.sub_add_cancel hm]
    ring
  exact c.pow_left
theorem residual (A B A' B' : K[X][X]) (l p q : ℕ) (hp : 0< p) (hq : 0< q)
    (prod : A*B = A'*B')
    (norm : ∀ n, eval 1 (A.coeff n - A'.coeff n) = 0)
    (deg : ∀ n, (A.coeff n - A'.coeff n).natDegree ≤ l)
    (a : A'.coeff 0 = X^l)
    (b : B.coeff 0 = (X^p-1)*(X^q-1)) :
    A = A' ∧ B = B' := by
  apply separate A B A' B' prod norm
  · intro n
    simpa [a,natDegree_pow] using deg n
  · simp [a,eval_pow]
  · rw [a,b]
    exact (power_coprime _ _ hp).mul_right (power_coprime _ _ hq)
end
end GlobalLift
end
-- GlobalSingle
section
namespace GlobalSingle
open Polynomial GlobalLift
noncomputable section
variable {K : Type} [Field K]
theorem sub_one_degree (d : ℕ) (h : 0< d) :
    ((X:K[X])^d-1).natDegree = d := by
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · simp [natDegree_pow]
  · simp [natDegree_pow,h]
theorem nonzero (d : ℕ) (h : 0< d) : (X:K[X])^d-1 ≠ 0 := by
  intro e
  have q := sub_one_degree (K := K) d h
  rw [e,natDegree_zero] at q
  omega
theorem residue (m l : ℕ) (h : m< l)
    (D E : K[X]) (small : D.natDegree < m)
    (eq : D * (X^m-1) + E * (X^l-1) = 0) : D = 0 ∧ E = 0 := by
  have pos : 0< l := by omega
  have dv : X^l-1 ∣ (X^(l-m)-1)*D := by
    refine ⟨D+X^(l-m)*E,?_⟩
    have ex : (X:K[X])^l = X^(l-m)*X^m := by
      rw [← pow_add,Nat.sub_add_cancel h.le]
    calc
      _ = (X^l-1)*(D+X^(l-m)*E)
          - X^(l-m)*(D*(X^m-1)+E*(X^l-1)) := by rw [ex]; ring
      _ = _ := by rw [eq,mul_zero,sub_zero]
  have zero : D=0 := by
    by_contra hz
    have p : 0< l-m := by omega
    have u := nonzero (K := K) _ p
    have le := natDegree_le_of_dvd dv (mul_ne_zero u hz)
    rw [natDegree_mul u hz,sub_one_degree l pos,sub_one_degree _ p] at le
    omega
  rw [zero,zero_mul,zero_add] at eq
  exact ⟨zero,(mul_eq_zero.mp eq).resolve_right (nonzero _ pos)⟩
theorem unique (A B A' B' : K[X][X]) (m l : ℕ) (h : m< l)
    (a : A'.coeff 0 = X^l-1)
    (b : B.coeff 0 = X^m-1)
    (small : ∀ n, (A.coeff n - A'.coeff n).natDegree < m)
    (prod : A*B=A'*B') : A=A' ∧ B=B' := by
  have e : ∀ n, A.coeff n = A'.coeff n ∧ B.coeff n = B'.coeff n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have eq := first_difference A B A' B' n
        (fun j hj => (ih j hj).1) (fun j hj => (ih j hj).2)
      rw [a,b,prod,sub_self,coeff_zero] at eq
      obtain ⟨u,v⟩ := residue m l h _ _ (small n) eq.symm
      exact ⟨sub_eq_zero.mp u, sub_eq_zero.mp v⟩
  exact ⟨Polynomial.ext fun n => (e n).1,Polynomial.ext fun n => (e n).2⟩
end
end GlobalSingle
end
-- GlobalGap
section
namespace GlobalGap
open Polynomial GlobalLift
noncomputable section
variable {K : Type} [Field K]
def Short (m : ℕ) (H : K[X][X]) : Prop :=
  ∀ n, (H.coeff n).natDegree ≤ m ∧ eval 1 (H.coeff n) = 0
theorem zero_of_pow (m : ℕ) (P : K[X]) (dv : X^m ∣ P)
    (small : P.natDegree ≤ m ∧ eval 1 P = 0) : P = 0 :=
  normalized_zero _ _ dv (by simpa [natDegree_pow] using small.1)
    (by simp [eval_pow]) small.2
theorem common (m d : ℕ) (A B B' : K[X][X]) (md : m ≤ d)
    (a : A.coeff 0 = X^d) (h : Short m (A*B - A*B')) : B = B' := by
  apply Polynomial.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := first_difference A B A B' n (fun _ _ => rfl) ih
    rw [a,sub_self,zero_mul,zero_add] at e
    have v := h n
    rw [e] at v
    have u := zero_of_pow m _ (dvd_mul_of_dvd_right (pow_dvd_pow X md) _) v
    have g := (mul_eq_zero.mp u).resolve_right (pow_ne_zero _ X_ne_zero)
    exact sub_eq_zero.mp g
theorem recover (m d : ℕ) (A B A' B' : K[X][X]) (gap : m+m ≤ d)
    (a : A'.coeff 0 = X^d) (b : B.coeff 0 = X^m)
    (big : Short m (A-A')) (prod : Short m (A*B - A'*B')) :
    A = A' ∧ B = B' := by
  have E : ∀ n, A.coeff n = A'.coeff n ∧ B.coeff n = B'.coeff n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have eq := first_difference A B A' B' n
        (fun j hj => (ih j hj).1) (fun j hj => (ih j hj).2)
      rw [a,b] at eq
      have z := prod n
      rw [eq] at z
      have dv : (X : K[X])^m ∣ X^d := pow_dvd_pow _ (show m≤ d by omega)
      have u := zero_of_pow m _ (dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right dv _)) z
      have v : (X : K[X])^m ∣ A.coeff n - A'.coeff n := by
        have d2 : (X : K[X])^m * X^m ∣ X^d := by
          rw [← pow_add]
          exact pow_dvd_pow _ gap
        obtain ⟨q,hq⟩ := d2
        rw [hq] at u
        refine ⟨-(B.coeff n-B'.coeff n)*q,?_⟩
        apply mul_right_cancel₀ (pow_ne_zero m (X_ne_zero (R := K)))
        calc
          _ = -((B.coeff n - B'.coeff n)*(X^m*X^m*q)) := eq_neg_of_add_eq_zero_left u
          _ = _ := by ring
      have short := big n
      rw [coeff_sub] at short
      have zero := zero_of_pow _ _ v short
      rw [zero,zero_mul,zero_add] at u
      exact ⟨sub_eq_zero.mp zero,
        sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_right (pow_ne_zero _ X_ne_zero))⟩
  exact ⟨Polynomial.ext fun n => (E n).1,Polynomial.ext fun n => (E n).2⟩
end
end GlobalGap
end
-- LastTwo
section
namespace LastTwo
open Polynomial GlobalSingle GlobalGap GlobalLift
noncomputable section
variable {K : Type} [Field K]
theorem full (m l : ℕ) (lpos : 0< l) (lm : l≤ m)
    (D H A : K[X]) (d : D.natDegree ≤ l) (h : H.natDegree ≤ l)
    (n : eval 1 D = 0) (a : A.natDegree ≤ m-l)
    (two : H+(X^(m+m)-1)*D+(X^(l+m)-1)*A=0) :
    D=0 ∧ H=0 ∧ A=0 := by
  have decomp : (X:K[X])^(m+m) = X^(l+m)*X^(m-l) := by
    rw [← pow_add, show l+m+(m-l)=m+m by omega]
  have eq : H+(X^(m-l)-1)*D=-(X^(l+m)-1)*(A+X^(m-l)*D) := by
    calc
      _ = (H+(X^(m+m)-1)*D+(X^(l+m)-1)*A)
        -(X^(l+m)-1)*(A+X^(m-l)*D) := by rw [decomp]; ring
      _ = _ := by rw [two]; ring
  have bound : (H+(X^(m-l)-1)*D).natDegree ≤ m := by
    refine (natDegree_add_le _ _).trans (max_le (by omega) ?_)
    refine natDegree_mul_le.trans ?_
    have w := natDegree_sub_le ((X:K[X])^(m-l)) 1
    rw [natDegree_pow,natDegree_X,natDegree_one] at w
    omega
  have ne := nonzero (K := K) (l+m) (by omega)
  have aux : A+X^(m-l)*D = 0 := by
    by_contra j
    rw [eq,natDegree_mul (neg_ne_zero.mpr ne) j,natDegree_neg,
      sub_one_degree _ (by omega)] at bound
    omega
  have dn : D = 0 := by
    by_contra j
    have ax : A = -(X^(m-l)*D) := eq_neg_of_add_eq_zero_left aux
    rw [ax,natDegree_neg,natDegree_mul (pow_ne_zero _ X_ne_zero) j,
      natDegree_pow,natDegree_X] at a
    have t := eq_C_of_natDegree_eq_zero (p := D) (by omega)
    rw [t,eval_C] at n
    exact j (by rw [t,n,map_zero])
  rw [dn,mul_zero,add_zero] at aux
  simp only [dn,aux,mul_zero,add_zero] at eq
  exact ⟨dn,eq,aux⟩
theorem step (m l : ℕ) (lpos : 0< l) (lm : l≤ m)
    (D H A W : K[X]) (d : D.natDegree ≤ l) (h : H.natDegree ≤ l)
    (n : eval 1 D = 0) (a : A.natDegree ≤ m-l)
    (one : H+(X^m-1)*D+(X^l-1)*W=0)
    (two : H+(X^(m+m)-1)*D+(X^(l+m)-1)*A=0) :
    D=0 ∧ H=0 ∧ A=0 ∧ W=0 := by
  obtain ⟨dn,eq,aux⟩ := full m l lpos lm D H A d h n a two
  rw [dn,mul_zero,add_zero,eq,zero_add] at one
  exact ⟨dn,eq,aux,(mul_eq_zero.mp one).resolve_left (nonzero _ lpos)⟩
theorem identify (p q : K) (ne : p≠q) (A B : K[X])
    (a : A+B=0) (b : C p * A + C q * B = 0) :
    A = 0 ∧ B = 0 := by
  have h : C (p-q) * A = 0 := by
    rw [map_sub]
    calc
      _ = C p * A + C q * B - C q * (A+B) := by ring
      _ = 0 := by rw [a,b]; ring
  have np : C (p-q) ≠ 0 := by
    exact C_ne_zero.mpr (sub_ne_zero.mpr ne)
  have z := (mul_eq_zero.mp h).resolve_left np
  rw [z,zero_add] at a
  exact ⟨z,a⟩
end
end LastTwo
end
-- RootBranch
section
open Polynomial
namespace RootBranch
noncomputable section
abbrev K := ℚ[X]
abbrev P := K[X]
structure Normal (F : P) : Prop where
  value : F.eval 1 = 1
  spec : F.map constantCoeff = X^F.natDegree
structure Inside (F : P)  : Prop extends Normal F where
  pos : 0 < F.natDegree
  linear : (F.coeff 0).coeff 1 = 0
def edge (n : ℕ) : K := (1+X)^(n+1)
def stem (n : ℕ) (F : P) : P := 1 + C (edge n)*(F-1)
theorem nz {F : P} (f : Normal F) : F ≠ 0 := by
  intro z
  have a := f.value
  rw [z,eval_zero] at a
  exact zero_ne_one a
theorem reduced_const {F : P} (f : Normal F) (n : ℕ) :
    (F.coeff n).coeff 0 = if n=F.natDegree then 1 else 0 := by
  have h := congrArg (fun p : ℚ[X] => p.coeff n) f.spec
  simpa only [coeff_map,coeff_X_pow,constantCoeff_apply] using h
theorem zero_const {F : P} (f : Normal F) (p : 0< F.natDegree) :
    (F.coeff 0).coeff 0=0 := by
  rw [reduced_const f,if_neg (ne_of_lt p)]
theorem first_mul (p q : K) :
    (p*q).coeff 1 = p.coeff 1*q.coeff 0+p.coeff 0*q.coeff 1 := by
  rw [mul_coeff_one,add_comm]
theorem edge0 (n : ℕ) : (edge n).coeff 0=1 := by
  simp [edge,coeff_zero_eq_eval_zero,eval_pow]
theorem edge1 (n : ℕ) : (edge n).coeff 1=(n:ℚ)+1 := by
  simp [edge,coeff_one_add_X_pow]
theorem edge_ne (n : ℕ) : edge n ≠ 0 := by
  intro e
  have h := edge0 n
  rw [e,coeff_zero] at h
  exact zero_ne_one h
theorem stem_basic {F : P} (f : Inside F) (n : ℕ) :
    Normal (stem n F) ∧ (stem n F).natDegree = F.natDegree := by
  have s : (stem n F).map constantCoeff = X^F.natDegree := by
    simp [stem,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
      Polynomial.map_C,constantCoeff_apply,edge0,f.spec]
  have a : (stem n F).natDegree ≤ F.natDegree := by
    unfold stem
    refine (natDegree_add_le _ _).trans ?_
    rw [natDegree_one,natDegree_C_mul (edge_ne n)]
    exact max_le (Nat.zero_le _) ((natDegree_sub_le _ _).trans (by simp))
  have b : F.natDegree ≤ (stem n F).natDegree := by
    have c := natDegree_map_le (p:=stem n F) (f:=constantCoeff)
    rw [s,natDegree_pow,natDegree_X] at c
    simpa using c
  have eq := le_antisymm a b
  refine ⟨⟨?_,by rw [eq,s]⟩,eq⟩
  simp [stem,f.value]
theorem stem1 {F : P} (f : Inside F) (n : ℕ) :
    ((stem n F).coeff 0).coeff 1 = -((n:ℚ)+1) := by
  simp only [stem,coeff_add,coeff_C_mul,coeff_sub,coeff_one_zero,first_mul,edge0,
    edge1,zero_const f.toNormal f.pos,f.linear]
  simp
theorem prime_of_normal {F : P} (f : Normal F)
    (pos : 0< F.natDegree) (lin : (F.coeff 0).coeff 1 ≠ 0) : Prime F := by
  apply Irreducible.prime
  apply irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime (X_ne_zero (R:=ℚ))).mpr prime_X)
  · rw [Ideal.mem_span_singleton, X_dvd_iff, leadingCoeff, reduced_const f]
    simp
  · intro n hn
    have h : n< F.natDegree := WithBot.coe_lt_coe.mp (lt_of_lt_of_le hn degree_le_natDegree)
    rw [Ideal.mem_span_singleton, X_dvd_iff,reduced_const f,if_neg (ne_of_lt h)]
  · exact natDegree_pos_iff_degree_pos.mp pos
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    rintro ⟨p,h⟩
    apply lin
    rw [h,sq,mul_assoc,first_mul]
    simp [mul_coeff_zero]
  · rw [isPrimitive_iff_isUnit_of_C_dvd]
    rintro r ⟨p,h⟩
    have u := f.value
    rw [h,eval_mul,eval_C] at u
    exact isUnit_of_dvd_one ⟨_,u.symm⟩
theorem stem_prime {F : P} (f : Inside F) (n : ℕ) : Prime (stem n F) := by
  obtain ⟨h,e⟩ := stem_basic f n
  apply prime_of_normal h
  · rw [e]; exact f.pos
  · rw [stem1 f]
    exact neg_ne_zero.mpr (by positivity)
theorem stem_inj {F G : P} (f : Inside F) (g : Inside G)
    {n m : ℕ} (same : stem n F = stem m G) : n=m ∧ F=G := by
  have eq : -((n:ℚ)+1) = -((m:ℚ)+1) := by
    rw [← stem1 f,← stem1 g,same]
  have nm : n=m := Nat.cast_injective (R:=ℚ) (add_right_cancel (neg_inj.mp eq))
  subst m
  unfold stem at same
  have e := mul_left_cancel₀ (C_ne_zero.mpr (edge_ne n)) (add_left_cancel same)
  exact ⟨rfl, sub_left_inj.mp e⟩
end
end RootBranch
end
-- SwapLift
section
open Polynomial Polynomial.Bivariate RootBranch
namespace Splits
noncomputable section
theorem coeff_swap (A : P) (n j : ℕ) :
    ((swap A).coeff n).coeff j=(A.coeff j).coeff n := by
  induction A using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,coeff_add,hf,hg]
  | monomial k a =>
    rw [swap_monomial,coeff_mul_C,coeff_map,coeff_monomial]
    rw [coeff_C_mul_X_pow]
    by_cases e : k=j
    · simp [e]
    · simp [e,Ne.symm e]
theorem eval_swap (A : P) (n : ℕ) :
    ((swap A).coeff n).eval 1=(A.eval 1).coeff n := by
  induction A using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,coeff_add,eval_add,hf,hg]
  | monomial k a =>
    rw [swap_monomial,coeff_mul_C,coeff_map,eval_mul,eval_C,eval_pow,eval_X,eval_monomial]
    simp
theorem swap_zero (A : P) : (swap A).coeff 0=A.map constantCoeff := by
  ext j
  rw [coeff_swap,coeff_map]
  rfl
theorem degree_swap (A : P) (n : ℕ) : ((swap A).coeff n).natDegree≤ A.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i h
  rw [coeff_swap,coeff_eq_zero_of_natDegree_lt h,coeff_zero]
theorem swapped_short {A : P} {m : ℕ} (deg : A.natDegree≤ m) (z : A.eval 1=0) :
    GlobalGap.Short m (swap A) := by
  intro i
  exact ⟨(degree_swap A i).trans deg,by rw [eval_swap,z,coeff_zero]⟩
theorem gap_recover {m n : ℕ} (A B A' B' : P) (gap : m+m ≤ n)
    (a : A'.map constantCoeff=X^n) (b : B.map constantCoeff=X^m)
    (big : (A-A').natDegree≤ m) (n1 : (A-A').eval 1=0)
    (pair : (A*B-A'*B').natDegree≤ m) (n2 : (A*B-A'*B').eval 1=0) :
    A=A' ∧ B=B' := by
  have l := swapped_short big n1
  have r := swapped_short pair n2
  rw [map_sub] at l
  rw [map_sub,map_mul,map_mul] at r
  obtain ⟨x,y⟩ := GlobalGap.recover m n (swap A) (swap B) (swap A') (swap B') gap
    ((swap_zero _).trans a) ((swap_zero _).trans b) l r
  exact ⟨swap.injective x,swap.injective y⟩
theorem residual_recover {m n : ℕ} (A B A' B' : P) (pos : 0< m)
    (a : A'.map constantCoeff=X^n) (b : B.map constantCoeff=(X^m-1)*(X^m-1))
    (deg : (A-A').natDegree≤ n) (norm : (A-A').eval 1=0) (eq : A*B=A'*B') :
    A=A' ∧ B=B' := by
  have s := swapped_short deg norm
  rw [map_sub] at s
  have h := congrArg (swap (R:=ℚ)) eq
  rw [map_mul,map_mul] at h
  obtain ⟨x,y⟩ := GlobalLift.residual (swap A) (swap B) (swap A') (swap B') n m m pos pos h
    (fun i => by simpa only [coeff_sub] using (s i).2)
    (fun i => by simpa only [coeff_sub] using (s i).1)
    ((swap_zero _).trans a) ((swap_zero _).trans b)
  exact ⟨swap.injective x,swap.injective y⟩
theorem single_recover {m n : ℕ} (A B A' B' : P) (lt : m< n)
    (a : A'.map constantCoeff=X^n-1) (b : B.map constantCoeff=X^m-1)
    (deg : (A-A').natDegree< m) (eq : A*B=A'*B') :
    A=A' ∧ B=B' := by
  have h := congrArg (swap (R:=ℚ)) eq
  rw [map_mul,map_mul] at h
  obtain ⟨x,y⟩ := GlobalSingle.unique (swap A) (swap B) (swap A') (swap B') m n lt
    ((swap_zero _).trans a) ((swap_zero _).trans b) (fun i => by
      rw [← coeff_sub,← map_sub]
      exact (degree_swap _ _).trans_lt deg) h
  exact ⟨swap.injective x,swap.injective y⟩
end
end Splits
end
-- Jets
section
open Polynomial Polynomial.Bivariate RootBranch
namespace Splits
noncomputable section
variable {A B D E : P} {n m : ℕ}
def jet (n : ℕ) (A B : P) : K := (swap A).coeff n-(swap B).coeff n
def Agree (n : ℕ) (A B : P) := ∀ i< n,(swap A).coeff i=(swap B).coeff i
def spec (A : P) : K := A.map constantCoeff
theorem jet_zero (e : A=B) (n : ℕ) : jet n A B=0 := by rw [jet,e,sub_self]
theorem jet_eq : jet n A B=0 ↔ (swap A).coeff n=(swap B).coeff n := sub_eq_zero
theorem jet_add (n : ℕ) (A B D E : P) :
    jet n (A+D) (B+E)=jet n A B+jet n D E := by
  simp only [jet,map_add,coeff_add];ring
theorem jet_sub (n : ℕ) (A B D E : P) :
    jet n (A-D) (B-E)=jet n A B-jet n D E := by
  simp only [jet,map_sub,coeff_sub];ring
theorem jet_scale (a n : ℕ) (A B : P) :
    jet n (a*A) (a*B)=(a:K)*jet n A B := by
  simp only [jet,map_mul,map_natCast,mul_sub]
  rw [← map_natCast (Polynomial.C (R:=K)) a,coeff_C_mul,coeff_C_mul]
theorem jet_size (A B : P) (n : ℕ) : (jet n A B).natDegree≤(A-B).natDegree := by
  rw [jet,← coeff_sub,← map_sub]
  exact degree_swap _ _
theorem jet_norm (e : A.eval 1=B.eval 1) (n : ℕ) : (jet n A B).eval 1=0 := by
  rw [jet,eval_sub,eval_swap,eval_swap,e,sub_self]
theorem jet_mul (h : Agree n A B) (j : Agree n D E) :
    jet n (A*D) (B*E)=jet n A B*spec D+jet n D E*spec B := by
  rw [jet,map_mul,map_mul,← coeff_sub,GlobalLift.first_difference _ _ _ _ n h j,
    swap_zero,swap_zero]
  rfl
theorem Agree.below (h : Agree n A B) (l : m≤ n) : Agree m A B :=
  fun i r => h i (r.trans_le l)
theorem Agree.mul (h : Agree n A B) (j : Agree n D E) : Agree n (A*D) (B*E) := by
  intro i q
  rw [← jet_eq,jet_mul (h.below q.le) (j.below q.le),jet_eq.mpr (h i q),jet_eq.mpr (j i q)]
  ring
theorem Agree.scale (h : Agree n A B) (a : ℕ) : Agree n (a*A) (a*B) := by
  intro i q
  rw [← jet_eq,jet_scale,jet_eq.mpr (h i q),mul_zero]
theorem Agree.add (h : Agree n A B) (j : Agree n D E) : Agree n (A+D) (B+E) := by
  intro i q
  rw [← jet_eq,jet_add,jet_eq.mpr (h i q),jet_eq.mpr (j i q),add_zero]
theorem all_jets (h : ∀ n,jet n A B=0) : A=B :=
  swap.injective (Polynomial.ext fun n => jet_eq.mp (h n))
end
end Splits
end
-- SquareFreeRows
section
open Polynomial RootBranch
namespace Splits
noncomputable section
variable {A B D q p : P} {m : ℕ} {w : K}
structure SimpleAt (A : P) (m : ℕ) : Prop where
  pos : 0< m
  deg : A.natDegree=m
  shape : spec A=X^m-1
theorem spec_mul (A B : P) : spec (A*B)=spec A*spec B := Polynomial.map_mul _
theorem spec_dvd (h : A ∣ B) : spec A ∣ spec B := Polynomial.map_dvd constantCoeff h
theorem SimpleAt.regular (s : SimpleAt A m) : Squarefree (spec A) := by
  rw [s.shape]
  simpa using (separable_X_pow_sub_C (1:ℚ) (n:=m)
    (by exact_mod_cast s.pos.ne') one_ne_zero).squarefree
theorem SimpleAt.nz (s : SimpleAt A m) : A≠0 := by
  intro z
  have h := s.deg
  rw [z,natDegree_zero] at h
  exact s.pos.ne h
theorem SimpleAt.special (s : SimpleAt A m) : spec A≠0 ∧ (spec A).natDegree=m := by
  rw [s.shape]
  exact ⟨GlobalSingle.nonzero _ s.pos,GlobalSingle.sub_one_degree _ s.pos⟩
theorem SimpleAt.subdegree (s : SimpleAt A m) (h : q ∣ A) :
    (spec q).natDegree=q.natDegree := by
  obtain ⟨D,rfl⟩ := h
  have w := s.special
  rw [spec_mul] at w
  have n := s.nz
  have z := s.deg
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp n
  obtain ⟨c,e⟩ := mul_ne_zero_iff.mp w.1
  rw [natDegree_mul a b] at z
  rw [natDegree_mul c e] at w
  have u : (spec q).natDegree≤ q.natDegree := natDegree_map_le
  have v : (spec D).natDegree≤ D.natDegree := natDegree_map_le
  omega
theorem SimpleAt.simple (s : SimpleAt A m) (pos : 0< q.natDegree) : ¬q*q ∣ A := by
  intro d
  have a := (dvd_mul_right q q).trans d
  have x := s.subdegree a
  have y := spec_dvd d
  rw [spec_mul] at y
  exact pos.ne' (x.symm.trans (natDegree_eq_zero_of_isUnit (s.regular _ y)))
theorem SimpleAt.prime_under (s : SimpleAt A m) (pos : 0< q.natDegree) (h : q ∣ A) :
    ∃ w : K,Prime w ∧ w ∣ spec q := by
  have n : spec q≠0 := ne_zero_of_dvd_ne_zero s.special.1 (spec_dvd h)
  obtain ⟨w,i,e⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun u : IsUnit (spec q) => pos.ne' ((s.subdegree h).symm.trans
      (natDegree_eq_zero_of_isUnit u))) n
  exact ⟨w,i.prime,e⟩
theorem prime_lift (pr : Prime w) (n : spec B≠0) (h : w ∣ spec B) :
    ∃ p : P,Prime p ∧ p ∣ B ∧ w ∣ spec p := by
  induction B using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (n (by simp [spec])).elim
  | h₂ x u =>
      have v : IsUnit (spec x) := u.map (Polynomial.mapRingHom constantCoeff)
      exact (pr.not_dvd_one (h.trans v.dvd)).elim
  | h₃ x p _ pp ih =>
      rw [spec_mul] at n h
      rcases pr.dvd_or_dvd h with i|i
      · exact ⟨p,pp,dvd_mul_right _ _,i⟩
      · obtain ⟨q,v,d,r⟩ := ih (mul_ne_zero_iff.mp n).2 i
        exact ⟨q,v,dvd_mul_of_dvd_right d _,r⟩
theorem SimpleAt.lift (s : SimpleAt A m) (pr : Prime w) (h : w ∣ spec A) :
    ∃ p : P,Prime p ∧ p ∣ A ∧ w ∣ spec p ∧ 0< p.natDegree := by
  obtain ⟨p,hp,d,v⟩ := prime_lift pr s.special.1 h
  refine ⟨p,hp,d,v,Nat.pos_of_ne_zero ?_⟩
  intro x
  have n := ne_zero_of_dvd_ne_zero s.special.1 (spec_dvd d)
  have z : IsUnit (spec p) := isUnit_iff_degree_eq_zero.mpr (by
    rw [degree_eq_natDegree n,s.subdegree d,x];rfl)
  exact pr.not_dvd_one (v.trans z.dvd)
theorem SimpleAt.exclusion (s : SimpleAt A m) (pr : Prime w) (hw : w ∣ spec q)
    (hy : w ∣ spec p) (pq : Prime q) (nd : ¬q ∣ p) (h : q ∣ A) : ¬ p ∣ A := by
  rintro ⟨D,e⟩
  rw [e] at h
  have d : p*q ∣ A := e.symm ▸ mul_dvd_mul_left p ((pq.dvd_or_dvd h).resolve_left nd)
  have k := spec_dvd d
  rw [spec_mul] at k
  exact pr.not_isUnit (s.regular _ ((mul_dvd_mul hy hw).trans k))
end
end Splits
end
-- Rigidity
section
open Polynomial RootBranch
namespace Splits
noncomputable section
variable {A B D q p : P} {m : ℕ}
theorem scaled_divides (n : A≠0) (h : ∀ p : P,0< p.natDegree → ¬p*p ∣ A)
    (e : ∀ p : P,Prime p → 0< p.natDegree → p ∣ A → p ∣ B) :
    A ∣ C A.leadingCoeff*B := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (n rfl).elim
  | h₂ _ u => exact u.dvd
  | h₃ D p d pp ih =>
      have k := ih d (fun u g x => h u g (dvd_mul_of_dvd_right x _))
        (fun u v w x => e u v w (dvd_mul_of_dvd_right x _))
      rw [leadingCoeff_mul,map_mul,mul_assoc]
      by_cases z : p.natDegree=0
      · have a : C p.leadingCoeff=p := by rw [leadingCoeff,z,← eq_C_of_natDegree_eq_zero z]
        rw [a]
        exact mul_dvd_mul_left _ k
      have pos := Nat.pos_of_ne_zero z
      have v := e p pp pos (dvd_mul_right p D)
      have t : ¬p ∣ D := fun g => h p pos (mul_dvd_mul_left _ g)
      obtain ⟨y,hy⟩ := k
      have r : p ∣ D*y := hy ▸ dvd_mul_of_dvd_right v _
      have w := (pp.dvd_or_dvd r).resolve_left t
      apply dvd_mul_of_dvd_right
      rw [hy,mul_comm p]
      exact mul_dvd_mul_left _ w
theorem SimpleAt.rigid (x : SimpleAt A m) (y : SimpleAt B m)
    (lc : A.leadingCoeff=B.leadingCoeff)
    (e : ∀ p : P,Prime p → 0< p.natDegree → p ∣ A → p ∣ B) : A=B := by
  have d := scaled_divides x.nz (fun _ h => x.simple h) e
  by_contra z
  have g : A ∣ C A.leadingCoeff*(A-B) := by
    rw [mul_sub];exact dvd_sub (dvd_mul_left _ _) d
  have c := leadingCoeff_ne_zero.mpr x.nz
  have n := sub_ne_zero.mpr z
  have v := natDegree_le_of_dvd g (mul_ne_zero (C_ne_zero.mpr c) n)
  rw [natDegree_C_mul c] at v
  have w : A.degree=B.degree := by
    rw [degree_eq_natDegree x.nz,degree_eq_natDegree y.nz,x.deg,y.deg]
  have l := degree_sub_lt_left w x.nz lc
  rw [degree_eq_natDegree n,degree_eq_natDegree x.nz] at l
  exact (not_lt_of_ge v) (by exact_mod_cast l)
end
end Splits
end
-- Differential
section
open Polynomial Finset RootBranch
namespace Splits
noncomputable section
variable {U V H R S T U' V' : P[X]} {n m j b c : ℕ}
set_option synthInstance.maxSize 512 in
def Limited (U : P[X]) (b : ℕ) : Prop := ∀ j,(U.coeff j).natDegree≤ b
set_option synthInstance.maxSize 512 in
theorem Limited.mul (u : Limited U n) (v : Limited V m) : Limited (U*V) (n+m) := by
  intro k
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  exact fun x _ => natDegree_mul_le.trans (Nat.add_le_add (u _) (v _))
set_option synthInstance.maxSize 512 in
theorem Limited.sub (u : Limited U n) (v : Limited V n) : Limited (U-V) n := by
  intro k
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (u _) (v _))
set_option synthInstance.maxSize 512 in
theorem Limited.const {A : P} (a : A.natDegree≤ n) : Limited (C A) n := by
  intro i
  rw [coeff_C]
  split
  · exact a
  · simp
set_option synthInstance.maxSize 512 in
theorem degree_step (U : P[X]) (j : ℕ) :
    ((derivative U).coeff j).natDegree=(U.coeff (j+1)).natDegree := by
  rw [coeff_derivative]
  by_cases z : U.coeff (j+1)=0
  · simp [z]
  have e : (j:P)+1≠0 := by exact_mod_cast (Nat.succ_ne_zero j)
  rw [natDegree_mul z e,← Nat.cast_add_one,natDegree_natCast,add_zero]
set_option synthInstance.maxSize 512 in
theorem Limited.diff (a : Limited U c) : Limited (derivative U) c := by
  intro i
  rw [degree_step]
  exact a _
set_option synthInstance.maxSize 512 in
theorem coeff_deriv_ne (h : U.coeff (j+1)≠0) : (derivative U).coeff j≠0 := by
  rw [coeff_derivative]
  exact mul_ne_zero h (by exact_mod_cast (Nat.succ_ne_zero j))
set_option synthInstance.maxSize 512 in
theorem product_coeff (U V : P[X]) (j : ℕ) :
    (U*V).coeff j=∑ i ∈ range (j+1),U.coeff i*V.coeff (j-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => U.coeff i*V.coeff k)]
set_option synthInstance.maxSize 512 in
theorem mul_small {u v : P} (h : u≠0 → u.natDegree+n≤ b) (k : v.natDegree≤ n) :
    (u*v).natDegree≤ b := by
  by_cases e : u=0
  · simp [e]
  exact natDegree_mul_le.trans ((Nat.add_le_add_left k _).trans (h e))
set_option synthInstance.maxSize 512 in
theorem differential_bound
    (u : Limited U n) (v : Limited V n) (deg : (U.coeff 0).natDegree=n) (nz : U.coeff 0≠0)
    (initial : R.coeff 0=0) (err : Limited (derivative R*U-R*V) b) :
    ∀ j,R.coeff j≠0 → (R.coeff j).natDegree+n≤ b := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _|j
    · exact fun z => (z initial).elim
    intro pos
    have l := err j
    rw [coeff_sub,product_coeff,sum_range_succ,Nat.sub_self] at l
    have x : (∑ i ∈ range j, (derivative R).coeff i * U.coeff (j-i)).natDegree≤ b := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      apply mul_small _ (u _)
      intro h
      rw [degree_step]
      apply ih (i+1) (Nat.succ_lt_succ (mem_range.mp hi))
      exact fun z => h (by rw [coeff_derivative,z,zero_mul])
    have y : ((R*V).coeff j).natDegree≤ b := by
      rw [product_coeff]
      apply natDegree_sum_le_of_forall_le
      exact fun i hi => mul_small (ih i (mem_range.mp hi)) (v _)
    have z := (natDegree_sub_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le l y)) x)
    rw [sub_add_cancel,add_sub_cancel_left,natDegree_mul (coeff_deriv_ne pos) nz,degree_step,
      deg] at z
    exact z
set_option synthInstance.maxSize 512 in
def crossDelta (A B : P[X]) := A*C (B.coeff 0)-B*C (A.coeff 0)
set_option synthInstance.maxSize 512 in
theorem differential_eq {A B : P[X]} (p : U*derivative A=V*A)
    (q : U'*derivative B=V'*B) :
    derivative (crossDelta A B)*U-crossDelta A B*V =
      C (A.coeff 0)*((V-V')*B-(U-U')*derivative B) := by
  simp only [crossDelta,derivative_sub,derivative_mul,derivative_C,mul_zero,add_zero]
  calc
    _ = C (B.coeff 0)*(U*derivative A-V*A) - C (A.coeff 0)*(U'*derivative B-V'*B) +
        C (A.coeff 0)*((V-V')*B-(U-U')*derivative B) := by ring
    _ = _ := by rw [p,q];ring
set_option synthInstance.maxSize 512 in
theorem cross_degree {A B : P[X]}
    (p : U*derivative A=V*A) (q : U'*derivative B=V'*B)
    (u : Limited U n) (v : Limited V n) (deg : (U.coeff 0).natDegree=n) (nz : U.coeff 0≠0)
    (x : Limited (U-U') m) (y : Limited (V-V') m) (a : Limited A c) (d : Limited B c) :
    ∀ j,(crossDelta A B).coeff j≠0 → ((crossDelta A B).coeff j).natDegree+n≤ c+(m+c) := by
  refine differential_bound u v deg nz ?_ ?_
  · rw [crossDelta,coeff_sub,coeff_mul_C,coeff_mul_C,mul_comm,sub_self]
  · rw [differential_eq p q]
    exact (Limited.const (a 0)).mul ((y.mul d).sub (x.mul d.diff))
set_option synthInstance.maxSize 512 in
theorem cross_coeff (A B : P[X]) (j : ℕ) : (crossDelta A B).coeff j=
    A.coeff j*B.coeff 0-B.coeff j*A.coeff 0 := by rw [crossDelta,coeff_sub,coeff_mul_C,coeff_mul_C]
end
end Splits
end
section
open Polynomial RootBranch
namespace Splits
noncomputable section
variable {A B U V : P} {m : ℕ}
section
-- Penultimate
theorem by_constant {L : P} (l : L.natDegree≤ 0) (e : L.eval 1=0) : L=0 := by
  have y := eq_C_of_natDegree_eq_zero (p:=L) (Nat.eq_zero_of_le_zero l)
  rw [y,eval_C] at e
  rw [y,e,map_zero]
theorem positive_difference (z : A.eval 1=B.eval 1) (x : A≠B) :
    0<(A-B).natDegree := by
  by_contra! l
  exact x (sub_eq_zero.mp (by_constant l (by rw [eval_sub,z,sub_self])))
theorem penultimate_unique (pos : 0< m) (h : m+m≤ B.natDegree)
    (x : (A-B).natDegree≤ m) (z : (U*B-V*A).natDegree≤ m)
    (e : A.eval 1=B.eval 1) (f : U.eval 1=V.eval 1) (r : V.natDegree=m) :
    A=B := by
  have np : B≠0 := by intro j;rw [j,natDegree_zero] at h;omega
  have vp : V≠0 := by intro j;rw [j,natDegree_zero] at r;omega
  have a : U=V := by
    by_contra l
    have d : ((U-V)*B).natDegree≤ m+m := by
      rw [show (U-V)*B=U*B-V*A+V*(A-B) by ring]
      exact (natDegree_add_le _ _).trans (max_le (z.trans (Nat.le_add_right _ _))
        (natDegree_mul_le.trans (Nat.add_le_add r.le x)))
    rw [natDegree_mul (sub_ne_zero.mpr l) np] at d
    have := positive_difference f l
    omega
  rw [a,← mul_sub] at z
  by_contra y
  have g := positive_difference e.symm (Ne.symm y)
  rw [natDegree_mul vp (sub_ne_zero.mpr (Ne.symm y)),r] at z
  omega
theorem degree_times_nat {a : ℕ} (z : 0< a) (H : P) : ((a:P)*H).natDegree=H.natDegree := by
  by_cases e : H=0
  · simp [e]
  rw [natDegree_mul (show (a:P)≠0 by exact_mod_cast z.ne') e]
  simp
end
end
end Splits
end
-- UniformOrders
section
namespace UniformOrders
open Finset
noncomputable section
variable {α : Type} [DecidableEq α]
def orders (s : Finset α) := s.toList.permutations.toFinset
theorem mem {s : Finset α} {l : List α} :
    l ∈ orders s ↔ l.Nodup ∧ l.toFinset=s := by
  rw [orders,List.mem_toFinset,List.mem_permutations]
  constructor
  · intro h
    refine ⟨h.nodup_iff.mpr s.nodup_toList,?_⟩
    ext a
    rw [List.mem_toFinset,h.mem_iff,Finset.mem_toList]
  · rintro ⟨nd,hs⟩
    rw [List.perm_ext_iff_of_nodup nd s.nodup_toList]
    intro a
    rw [← List.mem_toFinset (l:=l),hs,Finset.mem_toList]
theorem card (s : Finset α) : (orders s).card=s.card.factorial := by
  rw [orders,List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
    List.length_permutations, length_toList]
theorem len {s : Finset α} {l : List α} (h : l ∈ orders s) : l.length=s.card := by
  obtain ⟨nd,eq⟩ := mem.mp h
  rw [← eq,List.toFinset_card_of_nodup nd]
theorem concat {s t : Finset α} {u v : List α} (sub : t ⊆ s)
    (hu : u ∈ orders t) (hv : v ∈ orders (s \ t)) : u++v ∈ orders s := by
  obtain ⟨nu,eu⟩ := mem.mp hu
  obtain ⟨nv,ev⟩ := mem.mp hv
  rw [mem,List.nodup_append,List.toFinset_append,eu,ev,union_sdiff_of_subset sub]
  refine ⟨⟨nu,nv,?_⟩,rfl⟩
  rintro a ha b hb rfl
  rw [← List.mem_toFinset,eu] at ha
  rw [← List.mem_toFinset,ev] at hb
  exact (mem_sdiff.mp hb).2 ha
theorem blocks {s : Finset α} {u v : List α} (h : u++v ∈ orders s) :
    u.toFinset ⊆ s ∧ u ∈ orders u.toFinset ∧ v ∈ orders (s \ u.toFinset) := by
  rw [mem,List.nodup_append,List.toFinset_append] at h
  obtain ⟨⟨nu,nv,disj⟩,rfl⟩ := h
  have hd : Disjoint u.toFinset v.toFinset := by
    apply Finset.disjoint_left.mpr
    intro x x1 x2
    exact disj x (List.mem_toFinset.mp x1) x (List.mem_toFinset.mp x2) rfl
  rw [union_sdiff_cancel_left hd]
  exact ⟨subset_union_left,mem.mpr ⟨nu,rfl⟩,mem.mpr ⟨nv,rfl⟩⟩
abbrev Part (α : Type) := Σ _ : Finset α, List α × List α
def pieces (s : Finset α) (k : ℕ) : Finset (Part α) :=
  (s.powersetCard k).sigma (fun t => (orders t) ×ˢ (orders (s \ t)))
def splitAtN (k : ℕ) (l : List α) : Part α :=
  ⟨(l.take k).toFinset, l.take k, l.drop k⟩
def glue (a : Part α) := a.2.1 ++ a.2.2
theorem splitting {s : Finset α} {k : ℕ} {l : List α} (hk : k ≤ s.card)
    (hl : l ∈ orders s) : splitAtN k l ∈ pieces s k := by
  have h : l.take k ++ l.drop k ∈ orders s := by rwa [List.take_append_drop]
  obtain ⟨sub,a,b⟩ := blocks h
  refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨sub,?_⟩,mem_product.mpr ⟨a,b⟩⟩
  change (l.take k).toFinset.card=k
  rw [← len a,List.length_take,len hl,min_eq_left hk]
theorem joining {s : Finset α} {k : ℕ} {a : Part α}
    (ha : a ∈ pieces s k) : glue a ∈ orders s ∧ splitAtN k (glue a)=a := by
  rcases a with ⟨t,u,v⟩
  obtain ⟨m,h⟩ := mem_sigma.mp ha
  obtain ⟨a,b⟩ := mem_product.mp h
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp m
  have e : u.length=k := (len a).trans eq
  refine ⟨concat sub a b,?_⟩
  change (⟨(List.take k (u++v)).toFinset, List.take k (u++v),List.drop k (u++v)⟩ :
    Part α) = ⟨t,u,v⟩
  have eu : u.toFinset=t := (mem.mp a).2
  rw [← e,List.take_left,List.drop_left,eu]
theorem split_sum {M : Type} [AddCommMonoid M] (s : Finset α) (k : ℕ)
    (hk : k ≤ s.card) (f : List α → M) :
    ∑ l ∈ orders s, f l =
      ∑ t ∈ s.powersetCard k, ∑ u ∈ orders t, ∑ v ∈ orders (s \ t), f (u++v) := by
  calc
    _ = ∑ a ∈ pieces s k, f (glue a) := by
      apply sum_nbij' (splitAtN k) glue
      · exact fun _ h => splitting hk h
      · exact fun _ h => (joining h).1
      · exact fun _ _ => List.take_append_drop _ _
      · exact fun _ h => (joining h).2
      · intro l _
        exact congrArg f (List.take_append_drop _ _).symm
    _ = _ := by
      rw [pieces,sum_sigma]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_product]
      rfl
theorem first_sum (s : Finset α) (k : ℕ) (hk : k ≤ s.card) (f : Finset α → ℝ) :
    (s.card.choose k : ℝ) * (∑ l ∈ orders s, f (l.take k).toFinset) =
      (s.card.factorial : ℝ) * ∑ t ∈ s.powersetCard k, f t := by
  rw [split_sum s k hk, mul_sum,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨st,hk'⟩ := mem_powersetCard.mp ht
  have c : (∑ u ∈ orders t, ∑ v ∈ orders (s \ t), f (List.take k (u++v)).toFinset) =
      ∑ _ ∈ orders t, ∑ _ ∈ orders (s \ t), f t := by
    refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => ?_
    rw [← hk',← len hu,List.take_left,(mem.mp hu).2]
  rw [c,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card,card,
    card_sdiff_of_subset st,hk',← mul_assoc,← mul_assoc,
    ← Nat.cast_mul,← Nat.cast_mul,Nat.choose_mul_factorial_mul_factorial hk]
omit [DecidableEq α] in
theorem collect {M : Type} [AddCommMonoid M] (s : Finset α) (f : Finset α → M) :
    ∑ k ∈ range (s.card+1), ∑ t ∈ s.powersetCard k, f t = ∑ t ∈ s.powerset, f t := by
  rw [sum_sigma']
  apply sum_nbij' (fun x => x.2) (fun t => ⟨t.card,t⟩)
  · intro x hx
    exact mem_powerset.mpr (mem_powersetCard.mp (mem_sigma.mp hx).2).1
  · intro t ht
    have sub := mem_powerset.mp ht
    exact mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_card sub)),
      mem_powersetCard.mpr ⟨sub,rfl⟩⟩
  · rintro ⟨k,t⟩ hx
    have c : t.card=k := (mem_powersetCard.mp (mem_sigma.mp hx).2).2
    simp [c]
  · intros; rfl
  · intros; rfl
theorem all_subsets (s : Finset α) (f : Finset α → ℝ) :
    ∑ l ∈ orders s, ∑ k ∈ range (s.card+1),
       (s.card.choose k : ℝ)* f (l.take k).toFinset =
      (s.card.factorial : ℝ)* ∑ t ∈ s.powerset, f t := by
  rw [sum_comm,← collect, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_sum,first_sum s k (Nat.le_of_lt_succ (mem_range.mp hk))]
end
end UniformOrders
end
-- FirstCut
section
open Finset UniformOrders
namespace FirstCut
noncomputable section
variable {α ι : Type} [DecidableEq α]
abbrev Record := ℕ → ℝ
def trace (W : Finset α → ℝ) (l : List α) : Record :=
  fun k => W (l.take k).toFinset
def cutRecord (j : ℕ) (r : Record) : Record := fun k => r (min k j)
theorem trunc (W : Finset α → ℝ) (u v : List α) :
    cutRecord u.length (trace W (u++v))=trace W u := by
  funext k
  simp only [cutRecord,trace,List.take_append_of_le_length (min_le_right k u.length)]
  rcases le_total k u.length with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,List.take_length,List.take_of_length_le h]
theorem extend (W : Finset α → ℝ) (u v : List α) (k : ℕ) :
    trace W (u++v) (u.length+k) = W (u.toFinset ∪ (v.take k).toFinset) := by
  simp [trace,List.take_append,List.take_of_length_le]
def Fits (s : Finset α) (W : Finset α → ℝ) (L : ℝ)
    (I : Finset ι) (C : ι → Finset α) (w : ι → ℝ) : Prop :=
  ∀ a ⊆ s, a.Nonempty → L-W a = ∑ i ∈ I, if Disjoint a (C i) then w i else 0
def boundary (s t : Finset α) (I : Finset ι) (C : ι → Finset α) (w : ι → ℝ) : ℝ :=
  ∑ i ∈ I, if C i ∩ s = s \ t then w i else 0
theorem cancel (s : Finset α) :
    ∑ a ∈ s.powerset, (-1:ℝ)^a.card = if s = ∅ then 1 else 0 := by
  classical
  have h := Finset.prod_add (fun _ : α => (-1:ℝ)) (fun _ => (1:ℝ)) s
  by_cases e : s = ∅
  · simp [e]
  · simpa [e] using h.symm
theorem one_side {s t : Finset α} (st : t ⊆ s) (C : Finset α) (w : ℝ) :
    (∑ A ∈ (s \ t).powerset, (-1:ℝ)^A.card *
      (if Disjoint (t ∪ A) C then w else 0)) =
      if C ∩ s = s \ t then w else 0 := by
  have e : C ∩ s = s \ t ↔ Disjoint t C ∧ (s \ t) ⊆ C := by
    constructor
    · intro h
      refine ⟨disjoint_left.mpr ?_,?_⟩
      · intro x ht hc
        have m : x ∈ C ∩ s := mem_inter.mpr ⟨hc,st ht⟩
        rw [h] at m
        exact (mem_sdiff.mp m).2 ht
      · rw [← h]
        exact inter_subset_left
    · rintro ⟨dis,sub⟩
      ext x
      rw [mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.2,fun m => disjoint_left.mp dis m h.1⟩,
        fun h => ⟨sub (mem_sdiff.mpr h),h.1⟩⟩
  simp only [e]
  by_cases d : Disjoint t C
  · have h : ((s \ t).powerset.filter (fun a => Disjoint a C)) =
        ((s \ t) \ C).powerset := by
      ext a
      simp only [mem_filter,mem_powerset,Finset.disjoint_left]
      constructor
      · rintro ⟨p,q⟩ i hi
        exact mem_sdiff.mpr ⟨p hi,q hi⟩
      · intro a
        exact ⟨fun _ hi => (mem_sdiff.mp (a hi)).1,fun _ hi => (mem_sdiff.mp (a hi)).2⟩
    simp only [Finset.disjoint_union_left,d,true_and,mul_ite,mul_zero,← sum_filter]
    rw [h,← sum_mul,cancel]
    by_cases b : (s \ t) ⊆ C <;> simp [sdiff_eq_empty_iff_subset,b]
  · simp [disjoint_union_left,d]
theorem boundary_eq {s t : Finset α} {W : Finset α → ℝ} {L : ℝ}
    {I : Finset ι} {C : ι → Finset α} {w : ι → ℝ}
    (h : Fits s W L I C w) (st : t ⊆ s) (tn : t.Nonempty) :
    (∑ A ∈ (s \ t).powerset, (-1:ℝ)^A.card * (L-W (t ∪ A))) =
      boundary s t I C w := by
  calc
    _ = ∑ A ∈ (s \ t).powerset, ∑ i ∈ I, (-1:ℝ)^A.card *
        (if Disjoint (t ∪ A) (C i) then w i else 0) := by
      refine sum_congr rfl fun A hA => ?_
      have z := (mem_powerset.mp hA).trans sdiff_subset
      rw [h (t∪A) (union_subset st z) (tn.mono subset_union_left),mul_sum]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => one_side st _ _
def select (n j : ℕ) (r : Record) : ℝ :=
  ∑ k ∈ range (n-j+1), ((n-j).choose k : ℝ) * ((-1:ℝ)^k * (r n - r (j+k)))
theorem observe_one {s t : Finset α} {W : Finset α → ℝ}
    {I : Finset ι} {C : ι → Finset α} {w : ι → ℝ}
    (h : Fits s W (W s) I C w) (st : t ⊆ s) (tn : t.Nonempty)
    {u : List α} (hu : u ∈ orders t) :
    ∑ v ∈ orders (s \ t), select s.card t.card (trace W (u++v)) =
      ((s.card-t.card).factorial:ℝ)*boundary s t I C w := by
  let f := fun A : Finset α => (-1:ℝ)^A.card * (W s - W (t ∪ A))
  have a := all_subsets (s \ t) f
  rw [card_sdiff_of_subset st] at a
  rw [← boundary_eq h st tn]
  refine Eq.trans ?_ a
  refine sum_congr rfl fun v hv => ?_
  have full := concat st hu hv
  have z : trace W (u++v) s.card = W s := by
    rw [trace,← len full,List.take_length,(mem.mp full).2]
  unfold select
  refine sum_congr rfl fun k hk => ?_
  have le : k≤ v.length := by
    rw [len hv,card_sdiff_of_subset st]
    exact Nat.le_of_lt_succ (mem_range.mp hk)
  have nd : (v.take k).Nodup := by
    have q : (v.take k ++ v.drop k).Nodup := by
      rw [List.take_append_drop];exact (mem.mp hv).1
    exact (List.nodup_append.mp q).1
  have ke : (v.take k).toFinset.card = k := by
    rw [List.toFinset_card_of_nodup nd,List.length_take,min_eq_left le]
  have step : trace W (u++v) (t.card+k) = W (t ∪ (v.take k).toFinset) := by
    rw [← len hu,extend,(mem.mp hu).2]
  dsimp only [f]
  rw [z,step,ke]
def raw (s : Finset α) (W : Finset α → ℝ) (g : Record → ℝ) :=
  ∑ l ∈ orders s, g (trace W l)
def tag (n j : ℕ) (g : ℝ → Record → ℝ) (r : Record) :=
  select n j r * g (r n) (cutRecord j r)
def sideMix (s : Finset α) (W : Finset α → ℝ)
    (I : Finset ι) (C : ι → Finset α) (w : ι → ℝ) (j : ℕ)
    (g : ℝ → Record → ℝ) : ℝ :=
  ∑ t ∈ s.powersetCard j, boundary s t I C w * raw t W (g (W s))
theorem selector {s : Finset α} {W : Finset α → ℝ}
    {I : Finset ι} {C : ι → Finset α} {w : ι → ℝ}
    (h : Fits s W (W s) I C w) (j : ℕ) (hj : 0< j) (js : j ≤ s.card)
    (g : ℝ → Record → ℝ) :
    raw s W (tag s.card j g) =
     ((s.card-j).factorial:ℝ)*sideMix s W I C w j g := by
  unfold sideMix raw
  rw [split_sum s j js,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨st,eq⟩ := mem_powersetCard.mp ht
  have tn := Finset.card_pos.mp (show 0< t.card by omega)
  rw [← mul_assoc,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have p := observe_one h st tn hu
  rw [eq] at p
  rw [← p,sum_mul]
  refine sum_congr rfl fun v hv => ?_
  have full := concat st hu hv
  have z : trace W (u++v) s.card = W s := by
    rw [trace,← len full,List.take_length,(mem.mp full).2]
  have q : cutRecord j (trace W (u++v)) = trace W u := by
    rw [← eq,← len hu,trunc]
  rw [tag,z,q]
theorem transfer {β κ : Type} [DecidableEq β]
    {s : Finset α} {t : Finset β} {W : Finset α → ℝ} {V : Finset β → ℝ}
    {I : Finset ι} {C : ι → Finset α} {w : ι → ℝ}
    {J : Finset κ} {D : κ → Finset β} {u : κ → ℝ}
    (p : Fits s W (W s) I C w) (q : Fits t V (V t) J D u)
    (n : s.card = t.card) (same : raw s W = raw t V)
    (j : ℕ) (hj : 0< j) (js : j ≤ s.card) :
    sideMix s W I C w j = sideMix t V J D u j := by
  funext g
  have a := selector p j hj js g
  rw [same,n,selector q j hj (by omega) g] at a
  have ne : ((t.card-j).factorial:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (t.card-j))
  exact (mul_left_cancel₀ ne a).symm
end
end FirstCut
end
-- GainChain
section
open Finset FirstCut
namespace GainChain
noncomputable section
variable {α ι : Type} [DecidableEq α]
def Compatible (s : Finset α) (I : Finset ι) (C : ι → Finset α) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, C i ⊆ C j ∨ C j ⊆ C i ∨ Disjoint (C i) (C j) ∨ s ⊆ C i ∪ C j
def gain (W : Finset α → ℝ) (t : Finset α) (v : α) (A : Finset α) : ℝ :=
  W (insert v (t ∪ A)) - W (t ∪ A)
theorem spare {s t : Finset α} {I : Finset ι} {C : ι → Finset α}
    (lam : Compatible s I C) (st : t ⊆ s) (tn : t.Nonempty)
    (big : 2 ≤ (s \ t).card) {v : α} (hv : v ∈ s \ t) :
    ∃ a ∈ (s \ t).erase v, ∀ i ∈ I,
     v ∈ C i → Disjoint t (C i) → a ∈ C i → s \ t ⊆ C i := by
  let J := I.filter (fun i => v ∈ C i ∧ Disjoint t (C i) ∧ ¬s \ t ⊆ C i)
  by_cases h : J.Nonempty
  · obtain ⟨j,hj,maxi⟩ := J.exists_max_image (fun i => (C i).card) h
    obtain ⟨jI,vj,dj,nj⟩ := mem_filter.mp hj
    obtain ⟨a,ha,aj⟩ := not_subset.mp nj
    have av : a≠v := by rintro rfl; exact aj vj
    refine ⟨a,mem_erase.mpr ⟨av,ha⟩,?_⟩
    intro i hi vi di ai
    by_contra n
    have c : (C i).card ≤ (C j).card := maxi i (mem_filter.mpr ⟨hi,vi,di,n⟩)
    rcases lam i hi j jI with p|p|p|p
    · exact aj (p ai)
    · exact aj ((eq_of_subset_of_card_le p c).symm ▸ ai)
    · exact disjoint_left.mp p vi vj
    · obtain ⟨w,wt⟩ := tn
      rcases mem_union.mp (p (st wt)) with m|m
      · exact disjoint_left.mp di wt m
      · exact disjoint_left.mp dj wt m
  · have n : ((s \ t).erase v).Nonempty := by
      rw [← card_pos,card_erase_of_mem hv]
      omega
    obtain ⟨a,ha⟩ := n
    refine ⟨a,ha,?_⟩
    intro i hi vi di _
    by_contra p
    exact h ⟨i,mem_filter.mpr ⟨hi,vi,di,p⟩⟩
theorem gain_sum {s t : Finset α} {W : Finset α → ℝ}
    {I : Finset ι} {C : ι → Finset α} {w : ι → ℝ}
    (fit : Fits s W (W s) I C w) (st : t ⊆ s) (tn : t.Nonempty)
    {v : α} (vs : v∈s) {A : Finset α} (asub : A ⊆ s) :
    gain W t v A =
      ∑ i ∈ I, if v ∈ C i ∧ Disjoint t (C i) ∧ Disjoint A (C i) then w i else 0 := by
  have g := union_subset st asub
  have gn : (t ∪ A).Nonempty := tn.mono subset_union_left
  have p := fit _ g gn
  have q := fit _ (insert_subset vs g) (gn.mono (subset_insert _ _))
  unfold gain
  rw [show W (insert v (t ∪ A)) - W (t ∪ A) =
      (W s - W (t ∪ A)) - (W s - W (insert v (t ∪ A))) by ring,
    p,q,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases v1 : v ∈ C i <;> by_cases d : Disjoint t (C i) <;>
    by_cases m : Disjoint A (C i) <;> simp [disjoint_insert_left,disjoint_union_left,v1,d,m]
theorem gain_step {s t : Finset α} {W : Finset α → ℝ}
    {I : Finset ι} {C : ι → Finset α} {w : ι → ℝ}
    (fit : Fits s W (W s) I C w) (st : t ⊆ s) (tn : t.Nonempty)
    {v a : α} (hv : v∈s \ t) (ha : a∈s \ t)
    (free : ∀ i ∈ I, v ∈ C i → Disjoint t (C i) → a ∈ C i → s \ t ⊆ C i)
    {A : Finset α} (asub : A ⊆ s \ t) :
    gain W t v A - gain W t v (insert a A) =
       if A=∅ then boundary s t I C w else 0 := by
  have vs := (mem_sdiff.mp hv).1
  have sub := asub.trans sdiff_subset
  rw [gain_sum fit st tn vs sub,gain_sum fit st tn vs (insert_subset (mem_sdiff.mp ha).1 sub),
    ← sum_sub_distrib]
  have rep : (if A=∅ then boundary s t I C w else 0) =
      ∑ i ∈ I, if A=∅ ∧ C i ∩ s=s \ t then w i else 0 := by
    by_cases emp : A=∅ <;> simp [boundary,emp]
  rw [rep]
  refine sum_congr rfl fun i hi => ?_
  have whole : C i ∩ s=s \ t ↔ v∈C i ∧ Disjoint t (C i) ∧ a ∈ C i := by
    constructor
    · intro h
      have h1 := hv
      have h2 := ha
      rw [← h] at h1 h2
      refine ⟨(mem_inter.mp h1).1,disjoint_left.mpr ?_,(mem_inter.mp h2).1⟩
      intro x xt xc
      have hm : x ∈ C i ∩ s := mem_inter.mpr ⟨xc,st xt⟩
      rw [h] at hm
      exact (mem_sdiff.mp hm).2 xt
    · rintro ⟨m,d,n⟩
      apply Subset.antisymm
      · intro x hx
        have h := mem_inter.mp hx
        exact mem_sdiff.mpr ⟨h.2,fun xt => disjoint_left.mp d xt h.1⟩
      · intro x hx
        exact mem_inter.mpr ⟨free i hi m d n hx,(mem_sdiff.mp hx).1⟩
  simp only [whole,disjoint_insert_left]
  by_cases p : v ∈ C i ∧ Disjoint t (C i) ∧ a ∈ C i
  · have z : Disjoint A (C i) ↔ A=∅ := by
      constructor
      · intro d
        apply eq_empty_of_forall_notMem
        intro x hx
        exact disjoint_left.mp d hx (free i hi p.1 p.2.1 p.2.2 (asub hx))
      · rintro rfl; exact disjoint_empty_left _
    simp [z,p.1,p.2.1,p.2.2]
  · by_cases m : v ∈ C i
    · by_cases d : Disjoint t (C i)
      · have na : a ∉ C i := fun n => p ⟨m,d,n⟩
        simp [na]
      · simp [d]
    · simp [m]
theorem toggle_sum (r : Finset α) (a : α) (an : a ∉ r) (f : Finset α → ℝ)
    (pair : ∀ A ⊆ r, A≠∅ → f (insert a A)=f A) :
    (∑ A ∈ (insert a r).powerset, (-1:ℝ)^A.card * f A) =
        f ∅ - f {a} := by
  have apart : Disjoint r.powerset (r.powerset.image (insert a)) := by
    refine disjoint_left.mpr ?_
    intro u hu hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hv
    exact an ((mem_powerset.mp hu) (mem_insert_self _ _))
  have inj : Set.InjOn (insert a) (r.powerset : Set (Finset α)) := by
    intro t ht u hu h
    have hta : a ∉ t := fun he => an ((mem_powerset.mp ht) he)
    have hua : a ∉ u := fun he => an ((mem_powerset.mp hu) he)
    simpa [hta,hua] using congrArg (fun q : Finset α => q.erase a) h
  rw [powerset_insert,sum_union apart,sum_image inj,← sum_add_distrib,
      sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp; ring
  · intro t ht ne
    have sub := mem_powerset.mp ht
    have hta : a ∉ t := fun he => an (sub he)
    rw [pair t sub ne,card_insert_of_notMem hta,pow_succ]
    ring
theorem contrast {s t : Finset α} {W : Finset α → ℝ}
    {I : Finset ι} {C : ι → Finset α} {w : ι → ℝ}
    (fit : Fits s W (W s) I C w) (lam : Compatible s I C)
    (st : t ⊆ s) (tn : t.Nonempty)
    (big : 2 ≤ (s \ t).card) {v : α} (hv : v ∈ s \ t) (f : ℝ → ℝ) :
    (∑ A ∈ ((s \ t).erase v).powerset,
        (-1:ℝ)^A.card * f (gain W t v A)) =
       f (W (insert v t)-W t) - f (W (insert v t)-W t-boundary s t I C w) := by
  obtain ⟨a,ha,h⟩ := spare lam st tn big hv
  let r := ((s \ t).erase v).erase a
  have e : (s \ t).erase v = insert a r := (insert_erase ha).symm
  have a1 := (mem_erase.mp ha).2
  have h0 := gain_step fit st tn hv a1 h (empty_subset _)
  have hh : gain W t v {a} = gain W t v ∅ - boundary s t I C w := by
    rw [if_pos rfl] at h0
    simp [← h0]
  have p : ∀ A ⊆ r, A ≠ ∅ → f (gain W t v (insert a A)) = f (gain W t v A) := by
    intro A sub ne
    have u := gain_step fit st tn hv a1 h (sub.trans
       ((erase_subset _ _).trans (erase_subset _ _)))
    rw [if_neg ne] at u
    exact congrArg f (sub_eq_zero.mp u).symm
  rw [e,toggle_sum r a (notMem_erase _ _) (fun A => f (gain W t v A)) p]
  rw [hh]
  simp [gain]
end
end GainChain
end
-- MarkPosition
section
open Finset UniformOrders
namespace MarkPosition
noncomputable section
variable {α : Type} [DecidableEq α]
theorem head_sel (s : Finset α) (sn : s.Nonempty) (f : Finset α → ℝ) :
    ∑ v ∈ orders s, f (v.take 1).toFinset =
       ((s.card-1).factorial : ℝ)* ∑ i ∈ s, f {i} := by
  rw [split_sum s 1 (card_pos.mpr sn)]
  have h : ∀ u ∈ s.powersetCard 1,
      (∑ a ∈ orders u, ∑ b ∈ orders (s \ u), f (List.take 1 (a++b)).toFinset) =
       ((s.card-1).factorial : ℝ)*f u := by
    intro u hu
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp hu
    have k : (∑ a ∈ orders u, ∑ b ∈ orders (s \ u), f (List.take 1 (a++b)).toFinset) =
        ∑ _ ∈ orders u, ∑ _ ∈ orders (s \ u), f u := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun b _ => ?_
      rw [← eq,← len ha,List.take_left,(mem.mp ha).2]
    rw [k,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,UniformOrders.card,
      UniformOrders.card,card_sdiff_of_subset sub,eq]
    simp
  rw [sum_congr rfl h,mul_sum]
  symm
  apply sum_bij (fun i _ => {i})
  · intro i hi
    exact mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hi,card_singleton _⟩
  · intro i hi j hj x
    simpa using x
  · intro t ht
    obtain ⟨sub,h1⟩ := mem_powersetCard.mp ht
    obtain ⟨i,rfl⟩ := card_eq_one.mp h1
    exact ⟨i,singleton_subset_iff.mp sub,rfl⟩
  · intros; rfl
theorem toggle (s : Finset α) (k : ℕ) (f : Finset α → Finset α → ℝ) :
    (∑ t ∈ s.powersetCard k, ∑ i ∈ s \ t, f t (insert i t)) =
     ∑ i ∈ s, ∑ t ∈ (s.erase i).powersetCard k, f t (insert i t) := by
  have er : ∀ i, (s.erase i).powersetCard k =
      (s.powersetCard k).filter (fun t => i ∉ t) := by
    intro i
    ext t
    simp only [mem_powersetCard,mem_filter]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨⟨a.trans (erase_subset _ _),b⟩,fun m => (mem_erase.mp (a m)).1 rfl⟩
    · rintro ⟨⟨a,b⟩,c⟩
      refine ⟨?_,b⟩
      rintro j hj
      exact mem_erase.mpr ⟨fun eq => c (eq ▸ hj),a hj⟩
  have sd : ∀ t : Finset α, s \ t = s.filter (fun i => i ∉ t) := fun _ => by ext; simp
  simp_rw [er,sd,sum_filter]
  rw [sum_comm]
theorem pair_count (s : Finset α) (k : ℕ) (hk : k< s.card) (f : Finset α → Finset α → ℝ) :
    (∑ l ∈ orders s, f (l.take k).toFinset (l.take (k+1)).toFinset) =
    ((k.factorial:ℝ)*(s.card-1-k).factorial) *
      ∑ i ∈ s, ∑ t ∈ (s.erase i).powersetCard k, f t (insert i t) := by
  rw [split_sum s k hk.le,← toggle,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨st,ct⟩ := mem_powersetCard.mp ht
  have cj := card_sdiff_of_subset st
  have hp : (s \ t).Nonempty := card_pos.mp (by omega)
  let F := fun B => f t (t ∪ B)
  have a : ∀ u ∈ orders t,
      (∑ v ∈ orders (s \ t), f (List.take k (u++v)).toFinset
          (List.take (k+1) (u++v)).toFinset) =
      ((s.card-1-k).factorial:ℝ) * ∑ i ∈ s \ t, f t (insert i t) := by
    intro u hu
    have eq : u.length=k := (len hu).trans ct
    have ident : ∀ v : List α,
        f (List.take k (u++v)).toFinset (List.take (k+1) (u++v)).toFinset =
          F (v.take 1).toFinset := by
      intro v
      rw [← eq,List.take_left,List.take_append,List.take_of_length_le (by omega :
        u.length ≤ u.length+1),List.toFinset_append,(mem.mp hu).2]
      simp [F]
    simp_rw [ident]
    rw [head_sel _ hp F,show (s \ t).card-1 = s.card-1-k by omega]
    simp [F]
  rw [sum_congr rfl a,sum_const,nsmul_eq_mul,UniformOrders.card,ct,← mul_assoc]
def coeff (n k : ℕ) : ℝ := ((n-1).choose k : ℝ)*(-1:ℝ)^k
theorem position (s : Finset α) (f : Finset α → Finset α → ℝ) :
    (∑ l ∈ orders s, ∑ k ∈ range s.card,
      coeff s.card k * f (l.take k).toFinset (l.take (k+1)).toFinset) =
      ((s.card-1).factorial:ℝ) * ∑ i ∈ s,
        ∑ t ∈ (s.erase i).powerset, (-1:ℝ)^t.card * f t (insert i t) := by
  have one : ∀ k ∈ range s.card,
      (∑ l ∈ orders s, coeff s.card k * f (l.take k).toFinset (l.take (k+1)).toFinset) =
      ((s.card-1).factorial:ℝ) * ∑ i ∈ s,
        ∑ t ∈ (s.erase i).powersetCard k, (-1:ℝ)^t.card * f t (insert i t) := by
    intro k hk
    have lt := mem_range.mp hk
    rw [← mul_sum,pair_count s k lt,← mul_assoc]
    have num : coeff s.card k * ((k.factorial:ℝ)*(s.card-1-k).factorial) =
         ((s.card-1).factorial:ℝ) * (-1:ℝ)^k := by
      unfold coeff
      rw [← Nat.choose_mul_factorial_mul_factorial (show k≤ s.card-1 by omega)]
      simp only [Nat.cast_mul]
      ring
    rw [num,mul_assoc,mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun t ht => by rw [(mem_powersetCard.mp ht).2]
  rw [sum_comm,sum_congr rfl one,← mul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have e : (s.erase i).card+1=s.card := card_erase_add_one hi
  exact (show ∑ k ∈ range s.card, ∑ t ∈ (s.erase i).powersetCard k,
        (-1:ℝ)^t.card * f t (insert i t) = _ from by
    conv_lhs => rw [← e]
    exact UniformOrders.collect _ _)
end
end MarkPosition
end
-- DepthCut
section
open Finset FirstCut UniformOrders GainChain
namespace DepthCut
noncomputable section
variable {α ι : Type} [DecidableEq α]
def mark (n j : ℕ) (f : ℝ → ℝ) (r : Record) : ℝ :=
  ∑ k ∈ range (n-j), MarkPosition.coeff (n-j) k * f (r (j+(k+1))-r (j+k))
def branch (s t : Finset α) (W : Finset α → ℝ) (w : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ v ∈ s \ t, (f (W (insert v t)-W t) - f (W (insert v t)-W t-w))
theorem fixed {s t : Finset α} {W : Finset α → ℝ} {I : Finset ι}
    {C : ι → Finset α} {w : ι → ℝ}
    (fit : Fits s W (W s) I C w) (lam : Compatible s I C)
    (st : t ⊆ s) (tn : t.Nonempty) (big : 2 ≤ (s \ t).card)
    {u : List α} (hu : u ∈ orders t) (f : ℝ → ℝ) :
    ∑ v ∈ orders (s \ t), mark s.card t.card f (trace W (u++v)) =
      ((s.card-t.card-1).factorial:ℝ) * branch s t W (boundary s t I C w) f := by
  let F := fun A B : Finset α => f (W (t ∪ B) - W (t ∪ A))
  have e := MarkPosition.position (s \ t) F
  rw [card_sdiff_of_subset st] at e
  refine Eq.trans ?_ (Eq.trans e ?_)
  · refine sum_congr rfl fun v _ => ?_
    unfold mark
    refine sum_congr rfl fun k _ => ?_
    dsimp only [F]
    rw [← len hu,extend,extend,(mem.mp hu).2]
  · apply congrArg ((↑(s.card-t.card-1).factorial : ℝ) * ·)
    refine sum_congr rfl fun v hv => ?_
    have h := contrast fit lam st tn big hv f
    simp only [F,union_insert,gain] at h ⊢
    exact h
def selected (s : Finset α) (W : Finset α → ℝ)
    (I : Finset ι) (C : ι → Finset α) (w : ι → ℝ) (j : ℕ)
    (f : ℝ → ℝ) (g : ℝ → Record → ℝ) : ℝ :=
  ∑ t ∈ s.powersetCard j, branch s t W (boundary s t I C w) f * raw t W (g (W s))
def tagged (n j : ℕ) (f : ℝ → ℝ) (g : ℝ → Record → ℝ) (r : Record) :=
  mark n j f r * g (r n) (cutRecord j r)
theorem selector {s : Finset α} {W : Finset α → ℝ}
    {I : Finset ι} {C : ι → Finset α} {w : ι → ℝ}
    (fit : Fits s W (W s) I C w) (lam : Compatible s I C)
    (j : ℕ) (hj : 0< j) (js : j+2 ≤ s.card)
    (f : ℝ → ℝ) (g : ℝ → Record → ℝ) :
    raw s W (tagged s.card j f g) =
     ((s.card-j-1).factorial:ℝ)*selected s W I C w j f g := by
  unfold selected raw
  rw [split_sum s j (by omega),mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨st,eq⟩ := mem_powersetCard.mp ht
  have tn := Finset.card_pos.mp (show 0< t.card by omega)
  have big : 2 ≤ (s \ t).card := by rw [card_sdiff_of_subset st]; omega
  rw [← mul_assoc,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have p := fixed fit lam st tn big hu f
  rw [eq] at p
  rw [← p,sum_mul]
  refine sum_congr rfl fun v hv => ?_
  have full := concat st hu hv
  have z : trace W (u++v) s.card = W s := by
    rw [trace,← len full,List.take_length,(mem.mp full).2]
  have q : cutRecord j (trace W (u++v)) = trace W u := by
    rw [← eq,← len hu,trunc]
  rw [tagged,z,q]
theorem transfer {β κ : Type} [DecidableEq β]
    {s : Finset α} {t : Finset β} {W : Finset α → ℝ} {V : Finset β → ℝ}
    {I : Finset ι} {C : ι → Finset α} {w : ι → ℝ}
    {J : Finset κ} {D : κ → Finset β} {u : κ → ℝ}
    (p : Fits s W (W s) I C w) (q : Fits t V (V t) J D u)
    (ps : Compatible s I C) (qt : Compatible t J D)
    (n : s.card = t.card) (same : raw s W = raw t V)
    (j : ℕ) (hj : 0< j) (js : j+2 ≤ s.card) :
    selected s W I C w j = selected t V J D u j := by
  funext f g
  have a := selector p ps j hj js f g
  rw [same,n,selector q qt j hj (by omega) f g] at a
  have ne : ((t.card-j-1).factorial:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (t.card-j-1))
  exact (mul_left_cancel₀ ne a).symm
end
end DepthCut
end
-- Splits
section
open Finset FirstCut GainChain
namespace Splits
noncomputable section
variable {α ι : Type} [DecidableEq α]
abbrev Lengths (α : Type) := Finset α → ℕ
def val (u : Lengths α) (a : Finset α) := (u a:ℝ)
def Proper (s A : Finset α) := A.Nonempty ∧ A ⊂ s
instance dec (s A : Finset α) : Decidable (Proper s A) := by
  unfold Proper
  infer_instance
def cuts (s : Finset α) (u : Lengths α) := s.powerset.filter (fun A => 0 < u A)
structure System (s : Finset α) (W : Lengths α) (I : Finset ι)
    (C : ι → Finset α) (w : ι → ℕ) : Prop where
  shape : ∀ i ∈ I, Proper s (C i)
  pos : ∀ i ∈ I, 0< w i
  rev : ∃ r : ι → ι, ∀ i ∈ I, r i ∈ I ∧ r (r i)=i ∧ C (r i)=s \ C i ∧ w (r i)=w i
  lam : Compatible s I C
  tips : 2 ≤ s.card → ∀ x ∈ s, ∃ i ∈ I, C i={x}
  small : ∀ a ⊆ s, a.card ≤ 1 → W a=0
  fit : Fits s (val W) (val W s) I C (fun i => (w i:ℝ))
structure Good (s : Finset α) (W u : Lengths α) : Prop extends
    System s W (cuts s u) id u where
  supp : ∀ A, 0< u A → A ⊆ s
def sumAt (I : Finset ι) (C : ι → Finset α) (w : ι → ℕ)
    (t A : Finset α) : ℕ :=
  if Proper t A then ∑ i ∈ I, if C i ∩ t = A then w i else 0 else 0
def restrict (s : Finset α) (u : Lengths α) (t : Finset α) : Lengths α :=
  sumAt (cuts s u) id u t
variable {s t a b : Finset α} {W u : Lengths α} {I : Finset ι}
    {C : ι → Finset α} {w : ι → ℕ}
omit [DecidableEq α] in
theorem Proper.sub (p : Proper s a) : a ⊆ s := p.2.1
omit [DecidableEq α] in
theorem Proper.lt (p : Proper s a) : a.card < s.card := Finset.card_lt_card p.2
theorem Proper.opp (p : Proper s a) : Proper s (s \ a) := by
  obtain ⟨x,hx,nx⟩ := Finset.not_subset.mp p.2.2
  obtain ⟨y,hy⟩ := p.1
  exact ⟨⟨x,mem_sdiff.mpr ⟨hx,nx⟩⟩,sdiff_subset,
    fun z => (mem_sdiff.mp (z (p.sub hy))).2 hy⟩
theorem Good.active (g : Good s W u) (A : Finset α) : A ∈ cuts s u ↔ 0< u A :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr (g.supp A h),h⟩⟩
theorem Good.proper (g : Good s W u) (h : 0< u a) : Proper s a :=
  g.shape a ((g.active _).mpr h)
theorem Good.complement (g : Good s W u) (sub : a ⊆ s) : u (s \ a)=u a := by
  obtain ⟨r,hr⟩ := g.rev
  have eq (b) (h : 0< u b) : u (s \ b)=u b := by
    obtain ⟨_,_,q,v⟩ := hr b ((g.active b).mpr h)
    change r b=s \ b at q
    rwa [← q]
  by_cases h : 0< u a
  · exact eq a h
  by_cases k : 0< u (s\a)
  · have z := eq _ k
    rw [Finset.sdiff_sdiff_eq_self sub] at z
    exact z.symm
  omega
theorem Good.compat (g : Good s W u) (x : 0< u a) (y : 0< u b) :
    a ⊆ b ∨ b ⊆ a ∨ Disjoint a b ∨ s ⊆ a ∪ b :=
  g.lam a ((g.active _).mpr x) b ((g.active _).mpr y)
theorem Good.pendant (g : Good s W u) (n : 2 ≤ s.card) {x : α} (hx : x ∈ s) :
    0< u {x} := by
  obtain ⟨b,hb,(e : b={x})⟩ := g.tips n x hx
  rw [← e];exact g.pos b hb
theorem System.active (d : System s W I C w) (t A : Finset α) :
    0< sumAt I C w t A ↔ Proper t A ∧ ∃ i ∈ I, C i ∩ t=A := by
  unfold sumAt
  by_cases p : Proper t A
  · rw [if_pos p,and_iff_right p]
    constructor
    · intro hp
      by_contra no
      have z : (∑ i ∈ I, if C i ∩ t = A then w i else 0)=0 :=
        sum_eq_zero fun i hi => if_neg fun h => no ⟨i,hi,h⟩
      omega
    · rintro ⟨i,hi,e⟩
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,hi,by rw [if_pos e];exact d.pos _ hi⟩
  · simp [p]
theorem System.symm (d : System s W I C w) (st : t ⊆ s) (p : Proper t a) :
    sumAt I C w t (t \ a) = sumAt I C w t a := by
  classical
  obtain ⟨r,hr⟩ := d.rev
  rw [sumAt,if_pos p.opp,sumAt,if_pos p]
  refine sum_bij (fun i _ => r i) (fun i hi => (hr i hi).1) ?_ ?_ ?_
  · intro i hi j hj e
    exact ((hr i hi).2.1.symm.trans (congrArg r e)).trans (hr j hj).2.1
  · exact fun i hi => ⟨_,(hr i hi).1,(hr i hi).2.1⟩
  · intro i hi
    obtain ⟨_,_,x,y⟩ := hr i hi
    have k : C (r i) ∩ t = t \ (C i ∩ t) := by
      rw [x]
      ext v
      simp only [mem_inter,mem_sdiff]
      have e : v ∈ t → v ∈ s := fun q => st q
      tauto
    have z : C i ∩ t = t \ a ↔ C (r i) ∩ t = a := by
      rw [k]
      constructor
      · intro h;rw [h,Finset.sdiff_sdiff_eq_self p.sub]
      · intro h;rw [← h,Finset.sdiff_sdiff_eq_self inter_subset_right]
    simp only [z,y]
theorem System.laminar (d : System s W I C w) (st : t ⊆ s) :
    Compatible t (cuts t (sumAt I C w t)) id := by
  intro A hA B hB
  obtain ⟨_,i,hi,rfl⟩ := (d.active t A).mp (mem_filter.mp hA).2
  obtain ⟨_,j,hj,rfl⟩ := (d.active t B).mp (mem_filter.mp hB).2
  rcases d.lam i hi j hj with u|u|u|u
  · exact .inl (inter_subset_inter u (Finset.Subset.refl _))
  · exact .inr (.inl (inter_subset_inter u (Finset.Subset.refl _)))
  · exact .inr (.inr (.inl (u.mono inter_subset_left inter_subset_left)))
  · refine .inr (.inr (.inr ?_))
    intro x hx
    exact mem_union.mpr ((mem_union.mp (u (st hx))).imp
      (fun m => mem_inter.mpr ⟨m,hx⟩) (fun m => mem_inter.mpr ⟨m,hx⟩))
end
end Splits
end
-- Restriction
section
open Finset FirstCut GainChain
namespace Splits
noncomputable section
variable {α ι : Type} [DecidableEq α]
variable {s t a b : Finset α} {W u : Lengths α} {I : Finset ι}
    {C : ι → Finset α} {w : ι → ℕ}
omit [DecidableEq α] in
theorem sum_cuts (t : Finset α) (u : Lengths α) (F : Finset α → ℝ) :
    (∑ A ∈ cuts t u,(u A:ℝ)*F A) = ∑ A ∈ t.powerset,(u A:ℝ)*F A := by
  refine sum_subset (filter_subset _ _) ?_
  intro A hA ha
  have k : u A=0 := by
    by_contra z; exact ha (mem_filter.mpr ⟨hA,Nat.pos_of_ne_zero z⟩)
  simp [k]
theorem grouped (I : Finset ι) (C : ι → Finset α) (w : ι → ℕ) (t : Finset α)
    (F : Finset α → ℝ) :
    (∑ A ∈ cuts t (sumAt I C w t),(sumAt I C w t A:ℝ)*F A) =
      ∑ i ∈ I, if Proper t (C i ∩ t) then (w i:ℝ)*F (C i ∩ t) else 0 := by
  rw [sum_cuts]
  have eq (A : Finset α) :
      (sumAt I C w t A:ℝ)*F A =
        ∑ i ∈ I, if C i ∩ t=A then
          (if Proper t A then (w i:ℝ)*F A else 0) else 0 := by
    by_cases h : Proper t A
    · simp only [sumAt,if_pos h,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,sum_mul,ite_mul,zero_mul]
    · simp [sumAt,h]
  simp_rw [eq]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_ite_eq,if_pos (mem_powerset.mpr inter_subset_right)]
theorem one_missing {A : Finset α} (w : ℝ) (at' : a ⊆ t) (an : a.Nonempty) :
    (if Disjoint a A then w else 0) - (if Disjoint t A then w else 0) =
    if Proper t (A ∩ t) then w*(if Disjoint a (A ∩ t) then 1 else 0) else 0 := by
  have s : Disjoint a (A ∩ t) ↔ Disjoint a A :=
    ⟨fun h => disjoint_left.mpr fun _ hx ha => disjoint_left.mp h hx (mem_inter.mpr ⟨ha,at' hx⟩),
     fun h => h.mono_right inter_subset_left⟩
  simp only [s]
  by_cases p : Disjoint t A
  · have e : ¬Proper t (A ∩ t) := by
      rintro ⟨⟨x,hx⟩,_⟩
      exact disjoint_left.mp p (mem_inter.mp hx).2 (mem_inter.mp hx).1
    simp [p,p.mono_left at',e]
  by_cases q : Disjoint a A
  · have e : Proper t (A ∩ t) := by
      obtain ⟨x,hx,hA⟩ := not_disjoint_iff.mp p
      obtain ⟨y,hy⟩ := an
      exact ⟨⟨x,mem_inter.mpr ⟨hA,hx⟩⟩,inter_subset_right,
        fun z => disjoint_left.mp q hy (mem_inter.mp (z (at' hy))).1⟩
    simp [p,q,e]
  simp [p,q]
theorem System.restrict_fit (d : System s W I C w) (st : t ⊆ s) :
    Fits t (val W) (val W t) (cuts t (sumAt I C w t)) id (val (sumAt I C w t)) := by
  intro a at' an
  have h := grouped I C w t (fun A => if Disjoint a A then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  simp only [id_eq,val]
  rw [h]
  change val W t - val W a = _
  rw [show val W t - val W a = (val W s-val W a)-(val W s-val W t) by abel,
      d.fit a (at'.trans st) an,d.fit t st (an.mono at'),← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simpa only [mul_ite,mul_one,mul_zero] using one_missing (A:=C i) (w i:ℝ) at' an
theorem System.restrict_good (d : System s W I C w) (st : t ⊆ s) :
    Good t W (sumAt I C w t) := by
  let v := sumAt I C w t
  have pr (A) (h : A ∈ cuts t v) := ((d.active t A).mp (mem_filter.mp h).2).1
  refine ⟨⟨fun A h => pr A h,fun _ h => (mem_filter.mp h).2,
    ⟨fun A => t\A,?_⟩,d.laminar st,?_,fun a ha => d.small a (ha.trans st),
    d.restrict_fit st⟩,fun A h => ((d.active t A).mp h).1.sub⟩
  · intro A hA
    have p := pr A hA
    have q := d.symm st p
    exact ⟨mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,by rw [q];exact (mem_filter.mp hA).2⟩,
      Finset.sdiff_sdiff_eq_self p.sub,rfl,q⟩
  · intro n x hx
    obtain ⟨i,hi,e⟩ := d.tips (n.trans (card_le_card st)) x (st hx)
    have p : Proper t {x} := ⟨singleton_nonempty _,⟨singleton_subset_iff.mpr hx,
        fun q => by have z := card_le_card q; rw [card_singleton] at z; omega⟩⟩
    exact ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr p.sub,
      (d.active t _).mpr ⟨p,i,hi,by rw [e,inter_eq_left.mpr p.sub]⟩⟩,rfl⟩
theorem Good.on_subset (d : Good s W u) (st : t ⊆ s) :
    Good t W (restrict s u t) := d.toSystem.restrict_good st
end
end Splits
end
-- Comparison
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
structure MapOn (s : Finset α) (u : Lengths α) (t : Finset β) (v : Lengths β)
    (f : α → β) : Prop where
  inj : Set.InjOn f (↑s)
  onto : s.image f = t
  eq : ∀ A ⊆ s, u A=v (A.image f)
def Same (s : Finset α) (u : Lengths α) (t : Finset β) (v : Lengths β) :=
  ∃ f, MapOn s u t v f
def law (s : Finset α) (W : Lengths α) := raw s (val W)
def Recover (n : ℕ) :=
  ∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    {s : Finset X} {t : Finset Y} {W u : Lengths X} {V v : Lengths Y},
    Good s W u → Good t V v → s.card=n → t.card=n →
    law s W=law t V → Same s u t v
omit [DecidableEq α] in
theorem Same.equiv [Fintype α] [Fintype β] {u : Lengths α} {v : Lengths β}
    (p : Same univ u univ v) :
    ∃ σ : α ≃ β, ∀ A, u A=v (A.map σ.toEmbedding) := by
  obtain ⟨f,h⟩ := p
  have b : Function.Bijective f := by
    refine ⟨fun x y eq => h.inj (mem_univ x) (mem_univ y) eq,?_⟩
    intro y
    obtain ⟨x,_,e⟩ := mem_image.mp (show y ∈ univ.image f by rw [h.onto];simp)
    exact ⟨x,e⟩
  let σ := Equiv.ofBijective f b
  refine ⟨σ,fun A => ?_⟩
  rw [h.eq A (subset_univ _),map_eq_image]
  rfl
end
end Splits
end
-- Average
section
open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}
abbrev Obs (X : Type) := (X → ℝ) → ℝ
def nu (s : Finset α) (W : Lengths α) : Obs Record :=
  fun g => law s W g / (s.card.factorial:ℝ)
theorem fact_ne (n : ℕ) : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
theorem integrate (s : Finset α) (W : Lengths α) (g : Record → ℝ) :
    raw s (val W) g=(s.card.factorial:ℝ)*nu s W g := by
  unfold nu law
  exact (mul_div_cancel₀ _ (fact_ne _)).symm
theorem same_nu (n : s.card=t.card) :
    law s W=law t V ↔ nu s W=nu t V := by
  constructor
  · intro h
    funext g
    rw [nu,nu,h,n]
  · intro h
    funext g
    rw [law,law,integrate,integrate,h,n]
theorem nu_const (s : Finset α) (W : Lengths α) (c : ℝ) :
    nu s W (fun _ => c)=c := by
  rw [nu,law,raw,sum_const,nsmul_eq_mul,UniformOrders.card]
  exact mul_div_cancel_left₀ _ (fact_ne _)
theorem nu_mass (s : Finset α) (W : Lengths α) : nu s W (fun _ => 1)=1 := nu_const _ _ _
theorem nu_full (s : Finset α) (W : Lengths α) (g : ℝ → Record → ℝ) :
    nu s W (fun r => g (r s.card) r) = nu s W (g (W s)) := by
  unfold nu law raw
  refine congrArg (· / (s.card.factorial:ℝ)) (sum_congr rfl fun l hl => ?_)
  have a : trace (val W) l s.card = (W s:ℝ) := by
    rw [trace,← len hl,List.take_length,(UniformOrders.mem.mp hl).2,val]
  simp only [a]
theorem total_observed (n : s.card=t.card) (h : nu s W=nu t V) : W s=V t := by
  have z (s : Finset α) (W : Lengths α) : nu s W (fun r => r s.card)=W s := by
    rw [nu_full s W (fun x _ => x),nu_const]
  have y : nu t V (fun r => r t.card)=V t := by
    rw [nu_full t V (fun x _ => x),nu_const]
  have a := z s W
  rw [n] at a
  rw [h,y] at a
  exact (Nat.cast_injective (R:=ℝ) a).symm
def all_test (n : ℕ) (f : ℕ → ℕ → ℝ) (r : Record) :=
  ∑ k ∈ range (n+1),(n.choose k:ℝ)*f k ⌊r k⌋₊
theorem nu_all (s : Finset α) (W : Lengths α) (f : ℕ → ℕ → ℝ) :
    nu s W (all_test s.card f) = ∑ A ∈ s.powerset,f A.card (W A) := by
  rw [nu,law,raw,div_eq_iff (fact_ne _),mul_comm]
  have e := all_subsets s (fun A => f A.card (W A))
  refine Eq.trans ?_ e
  refine sum_congr rfl fun l hl => sum_congr rfl fun k hk => ?_
  have n : k≤ l.length := (Nat.le_of_lt_succ (mem_range.mp hk)).trans_eq (len hl).symm
  have nd : (l.take k).Nodup := (UniformOrders.mem.mp hl).1.take
  rw [List.toFinset_card_of_nodup nd,List.length_take,min_eq_left n,trace,val]
  simp
def size_test (n k : ℕ) (f : ℕ → ℝ) (r : Record) :=
  (n.choose k:ℝ)*f ⌊r k⌋₊
theorem nu_size (s : Finset α) (W : Lengths α) (k : ℕ) (hk : k ≤ s.card)
    (f : ℕ → ℝ) :
    nu s W (size_test s.card k f)=∑ A ∈ s.powersetCard k,f (W A) := by
  rw [nu,law,raw,div_eq_iff (fact_ne _),mul_comm]
  have h := first_sum s k hk (fun a => f (W a))
  rw [mul_sum] at h
  simpa [size_test,trace,val] using h
def asLinear (s : Finset α) (W : Lengths α) : (Record → ℝ) →ₗ[ℝ] ℝ where
  toFun := nu s W
  map_add' := by
    intro f g
    simp [nu,law,raw,sum_add_distrib,add_div]
  map_smul' := by
    intro c f
    simp [nu,law,raw,← mul_sum,mul_div_assoc]
end
end Splits
end
-- Grove
section
open Finset FirstCut GainChain
namespace Splits
noncomputable section
variable {α ι : Type} [DecidableEq α]
variable {s t a b : Finset α} {W u : Lengths α} {I : Finset ι}
    {C : ι → Finset α} {w : ι → ℕ}
structure Grove (s : Finset α) (u : Lengths α) : Prop where
  empty : u ∅=0
  tips : ∀ x ∈ s, 0< u {x}
  nest : ∀ a ⊆ s, 0< u a → ∀ b ⊆ s, 0< u b → a ⊆ b ∨ b ⊆ a ∨ Disjoint a b
def strip (s : Finset α) (u : Lengths α) : Lengths α := fun A => if A=s then 0 else u A
def arms (s : Finset α) (u : Lengths α) : Finset (Finset α) :=
  (cuts s u).filter fun A => ∀ B ∈ cuts s u, A ⊆ B → A=B
omit [DecidableEq α] in
theorem mem_cuts : a ∈ cuts s u ↔ a ⊆ s ∧ 0< u a := by
  simp [cuts]
theorem mem_arms : a ∈ arms s u ↔ a ⊆ s ∧ 0< u a ∧ ∀ b ⊆ s, 0< u b → a ⊆ b → a=b := by
  simp only [arms,mem_filter,mem_cuts]
  constructor
  · rintro ⟨⟨x,y⟩,m⟩
    exact ⟨x,y,fun b bs u => m _ ⟨bs,u⟩⟩
  · rintro ⟨x,y,m⟩
    exact ⟨⟨x,y⟩,fun b h => m _ h.1 h.2⟩
omit [DecidableEq α] in
theorem Grove.down (g : Grove s u) (st : t ⊆ s) : Grove t u :=
  ⟨g.empty,fun x h => g.tips x (st h),
    fun A h a B k => g.nest A (h.trans st) a B (k.trans st)⟩
theorem Grove.branching (g : Grove s u) (n : 2 ≤ s.card) : Grove s (strip s u) := by
  have h (A : Finset α) (pos : 0< strip s u A) : 0< u A := by
    unfold strip at pos
    split at pos
    · omega
    · exact pos
  refine ⟨by simp [strip,g.empty],?_,fun A a x B b y => g.nest A a (h _ x) B b (h _ y)⟩
  intro x hx
  have ne : {x}≠s := by intro e;rw [← e,card_singleton] at n;omega
  rw [strip,if_neg ne]
  exact g.tips x hx
omit [DecidableEq α] in
theorem Grove.nonempty (g : Grove s u) (p : 0< u a) : a.Nonempty := by
  by_contra ha
  rw [not_nonempty_iff_eq_empty.mp ha,g.empty] at p
  omega
theorem above (sub : a ⊆ s) (p : 0< u a) : ∃ b ∈ arms s u, a ⊆ b := by
  let J := (cuts s u).filter (fun b => a ⊆ b)
  obtain ⟨b,hb,m⟩ := J.exists_max_image Finset.card
    ⟨a,mem_filter.mpr ⟨mem_cuts.mpr ⟨sub,p⟩,Finset.Subset.refl _⟩⟩
  obtain ⟨h,ab⟩ := mem_filter.mp hb
  refine ⟨b,mem_filter.mpr ⟨h,?_⟩,ab⟩
  intro c hc bc
  exact eq_of_subset_of_card_le bc (m c (mem_filter.mpr ⟨hc,ab.trans bc⟩))
theorem arm_sub (h : a ∈ arms s u) : a ⊆ s := (mem_arms.mp h).1
theorem arm_pos (h : a ∈ arms s u) : 0< u a := (mem_arms.mp h).2.1
theorem Grove.disj (g : Grove s u) (ha : a ∈ arms s u) (hb : b ∈ arms s u) (ne : a≠b) :
    Disjoint a b := by
  obtain ⟨x,y,c⟩ := mem_arms.mp ha
  obtain ⟨p,q,d⟩ := mem_arms.mp hb
  rcases g.nest a x y b p q with i|i|i
  · exact (ne (c b p q i)).elim
  · exact (ne (d a x y i).symm).elim
  · exact i
theorem Grove.cover (g : Grove s u) {x : α} (m : x ∈ s) :
    ∃ b ∈ arms s u, x ∈ b := by
  obtain ⟨b,hb,sub⟩ := above (singleton_subset_iff.mpr m) (g.tips x m)
  exact ⟨b,hb,sub (mem_singleton_self _)⟩
def gather (B : Finset (Finset α)) := B.biUnion id
theorem in_gather {B : Finset (Finset α)} {x : α} : x ∈ gather B ↔ ∃ b ∈ B, x ∈ b :=
  mem_biUnion
theorem Grove.union_arms (g : Grove s u) : gather (arms s u)=s := by
  ext x
  rw [in_gather]
  exact ⟨fun q => by obtain ⟨b,hb,hx⟩ := q; exact arm_sub hb hx,fun hx => g.cover hx⟩
theorem gather_sub {B : Finset (Finset α)} (h : B ⊆ arms s u) : gather B ⊆ s := by
  intro x hx
  obtain ⟨b,hb,m⟩ := in_gather.mp hx
  exact arm_sub (h hb) m
theorem part {B : Finset (Finset α)} (h : a ∈ B) : a ⊆ gather B :=
  fun _ hx => in_gather.mpr ⟨a,h,hx⟩
theorem Grove.arm_subset (g : Grove s u) {B : Finset (Finset α)} (sub : B ⊆ arms s u)
    (ha : a ∈ arms s u) : a ⊆ gather B ↔ a ∈ B := by
  refine ⟨fun f => ?_,part⟩
  obtain ⟨x,hx⟩ := g.nonempty (arm_pos ha)
  obtain ⟨b,hb,m⟩ := in_gather.mp (f hx)
  by_cases e : a=b
  · rwa [e]
  · exact (disjoint_left.mp (g.disj ha (sub hb) e) hx m).elim
theorem Grove.subforest (g : Grove s u) {B : Finset (Finset α)} (sub : B ⊆ arms s u) :
    arms (gather B) u = B := by
  have gt := gather_sub sub
  ext a
  constructor
  · intro ha
    have ax := arm_sub ha
    have ap := arm_pos ha
    obtain ⟨b,hb,ab⟩ := above (ax.trans gt) ap
    obtain ⟨x,hx⟩ := g.nonempty ap
    obtain ⟨d,hd,xd⟩ := in_gather.mp (ax hx)
    have e : b=d := by
      by_contra z
      exact disjoint_left.mp (g.disj hb (sub hd) z) (ab hx) xd
    subst b
    rw [(mem_arms.mp ha).2.2 d (part hd) (arm_pos hb) ab]
    exact hd
  · intro ha
    exact mem_arms.mpr ⟨part ha,arm_pos (sub ha),
      fun b x => (mem_arms.mp (sub ha)).2.2 b (x.trans gt)⟩
theorem Grove.size {B : Finset (Finset α)} (g : Grove s u) (sub : B ⊆ arms s u) :
    (gather B).card=∑ a ∈ B,a.card := by
  exact card_biUnion (fun _ ha _ hb ne => g.disj (sub ha) (sub hb) ne)
theorem Grove.branch_count (g : Grove s u) (n : s.Nonempty) (off : u s=0) :
    2 ≤ (arms s u).card := by
  obtain ⟨x,hx⟩ := n
  obtain ⟨a,ha,xa⟩ := g.cover hx
  have ne : ¬s ⊆ a := by
    intro h
    have p := arm_pos ha
    rw [Finset.Subset.antisymm (arm_sub ha) h,off] at p
    omega
  obtain ⟨y,hy,ny⟩ := Finset.not_subset.mp ne
  obtain ⟨b,hb,yb⟩ := g.cover hy
  exact Finset.one_lt_card.mpr ⟨a,ha,b,hb,fun e => ny (e ▸ yb)⟩
end
end Splits
end
-- Orientation
section
open Finset FirstCut GainChain
namespace Splits
noncomputable section
variable {α ι : Type} [DecidableEq α]
variable {s t a b : Finset α} {W u : Lengths α} {I : Finset ι}
    {C : ι → Finset α} {w : ι → ℕ}
variable {d : Lengths α}
structure AtRoot (s : Finset α) (u d : Lengths α) : Prop extends Grove s d where
  project : ∀ A, Proper s A → u A=d A+d (s\A)
def Balanced (s : Finset α) (u : Lengths α) (A : Finset α) : Prop :=
  0< u A ∧ A.card*2=s.card
def Central (s : Finset α) (u : Lengths α) := ∀ A, ¬Balanced s u A
def short (s : Finset α) (u : Lengths α) : Lengths α :=
  fun A => if A.card*2 < s.card then u A else 0
def facing (s : Finset α) (u : Lengths α) (b : Finset α) : Lengths α :=
  fun A => if A.card*2 < s.card ∨ A=b then u A else 0
theorem Good.zero (g : Good s W u) : u ∅=0 := by
  by_contra h
  exact not_nonempty_empty (g.proper (Nat.pos_of_ne_zero h)).1
theorem Good.top (g : Good s W u) : u s=0 := by
  by_contra h
  exact (g.proper (Nat.pos_of_ne_zero h)).lt.false
theorem Good.opp_pos (g : Good s W u) (p : 0< u a) : 0< u (s\a) :=
  (g.complement (g.proper p).sub).symm ▸ p
theorem Good.bisect (g : Good s W u) (p : Balanced s u a) :
    Balanced s u (s\a) := by
  refine ⟨g.opp_pos p.1,?_⟩
  rw [card_sdiff_of_subset (g.proper p.1).sub]
  have := p.2
  omega
theorem cannot_cover {a b : Finset α}
    (l : a.card+b.card < s.card) : ¬s ⊆ a∪b := by
  intro c
  have k := (card_le_card c).trans (card_union_le _ _)
  omega
theorem Good.unique_half (g : Good s W u) (p : Balanced s u a) (q : Balanced s u b) :
    b=a ∨ b=s\a := by
  have ax := (g.proper p.1).sub
  have bx := (g.proper q.1).sub
  have c := p.2
  have d := q.2
  have eq : b.card=(s\a).card := by rw [card_sdiff_of_subset ax];omega
  rcases g.compat p.1 q.1 with h|h|h|h
  · exact Or.inl (eq_of_subset_of_card_le h (by omega)).symm
  · exact Or.inl (eq_of_subset_of_card_le h (by omega))
  · exact Or.inr (eq_of_subset_of_card_le
      (fun _ hx => mem_sdiff.mpr ⟨bx hx,fun k => disjoint_left.mp h k hx⟩) eq.ge)
  · refine Or.inr (eq_of_subset_of_card_le ?_ eq.le).symm
    intro x hx
    obtain ⟨xs,na⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (h xs)).resolve_left na
theorem Good.trimmed (g : Good s W u) (n : 2< s.card) : Grove s (short s u) := by
  have k (A) (p : 0< short s u A) : A.card*2 < s.card ∧ 0< u A := by
    unfold short at p
    split at p
    · exact ⟨by assumption,p⟩
    · omega
  refine ⟨by simp [short,g.zero],?_,?_⟩
  · intro x hx
    simpa [short,n] using g.pendant n.le hx
  · intro A _ p B _ q
    obtain ⟨x,y⟩ := k A p
    obtain ⟨z,w⟩ := k B q
    rcases g.compat y w with i|i|i|i
    · exact .inl i
    · exact .inr (.inl i)
    · exact .inr (.inr i)
    · exact (cannot_cover (by omega) i).elim
theorem Good.centroid (g : Good s W u) (n : 2< s.card) (c : Central s u) :
    AtRoot s u (short s u) := by
  refine ⟨g.trimmed n,?_⟩
  intro A p
  have q := g.complement p.sub
  have h := card_sdiff_of_subset p.sub
  by_cases z : A.card*2=s.card
  · have e : u A=0 := by
      by_contra ne
      exact c A ⟨Nat.pos_of_ne_zero ne,z⟩
    simp [short,q,e]
  · unfold short
    split <;> split <;> omega
theorem Good.balanced_root (g : Good s W u) (n : 2< s.card) (m : Balanced s u b) :
    AtRoot s u (facing s u b) := by
  have k (A) (p : 0< facing s u b A) : (A.card*2 < s.card ∨ A=b) ∧ 0< u A := by
    unfold facing at p
    split at p
    · exact ⟨by assumption,p⟩
    · omega
  have eq := m.2
  refine ⟨⟨by simp [facing,g.zero],?_,?_⟩,?_⟩
  · intro x hx
    simpa [facing,n] using g.pendant n.le hx
  · intro A _ p B _ q
    obtain ⟨x,y⟩ := k A p
    obtain ⟨z,w⟩ := k B q
    rcases g.compat y w with i|i|i|i
    · exact .inl i
    · exact .inr (.inl i)
    · exact .inr (.inr i)
    · by_cases e : A=B
      · exact .inl (by rw [e])
      · exact (cannot_cover (by rcases x with x|rfl <;> rcases z with z|rfl <;> first | contradiction | omega) i).elim
  · intro A p
    have q := g.complement p.sub
    have h := card_sdiff_of_subset p.sub
    by_cases z : A.card*2=s.card
    · by_cases j : u A=0
      · simp [facing,q,j]
      have nn : A ≠ s\A := by
        obtain ⟨x,hx⟩ := p.1
        intro e
        exact (mem_sdiff.mp (show x ∈ s\A by rw [← e];exact hx)).2 hx
      rcases g.unique_half (a:=A) ⟨Nat.pos_of_ne_zero j,z⟩ m with r|r
      · simp [facing,r,Ne.symm nn,show ¬(s\A).card*2< s.card by omega]
      · simp [facing,r,nn,z,q]
    · have z₁ : A≠b := by rintro rfl;omega
      have z₂ : s\A≠b := by rintro rfl;omega
      simp only [facing,z₁,z₂,or_false]
      split <;> split <;> omega
end
end Splits
end
section
open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}
section
-- CutLaw
def cutTest (n j : ℕ) (g : ℝ → Record → ℝ) (r : Record) :=
  (n.choose j:ℝ)*FirstCut.tag n j g r
def mix (s : Finset α) (W u : Lengths α) (j : ℕ) : Obs Record :=
  fun g => ∑ A ∈ s.powersetCard j, (u A:ℝ)*nu A W g
theorem Good.bound (g : Good s W u) (ha : a ⊆ s) :
    FirstCut.boundary s a (cuts s u) id (val u)=(u a:ℝ) := by
  unfold FirstCut.boundary
  have z (B : Finset α) (hb : B ∈ cuts s u) : id B ∩ s=B :=
    inter_eq_left.mpr (mem_cuts.mp hb).1
  trans ∑ B ∈ cuts s u, if B=s\a then val u B else 0
  · exact sum_congr rfl fun B hb => by rw [z B hb]
  simp only [sum_ite_eq',val,g.active,g.complement ha]
  by_cases p : 0< u a
  · rw [if_pos p]
  · have q : u a=0 := by omega
    simp [q]
theorem Good.tagged (p : Good s W u) (j : ℕ) (hj : 0< j) (js : j ≤ s.card)
    (g : ℝ → Record → ℝ) :
    nu s W (cutTest s.card j g) = mix s W u j (g (W s)) := by
  have h := FirstCut.selector p.fit j hj js g
  unfold sideMix at h
  have z : raw s (val W) (cutTest s.card j g) =
      (s.card.choose j:ℝ)*raw s (val W) (FirstCut.tag s.card j g) := by
    unfold raw cutTest
    rw [mul_sum]
  rw [integrate] at z
  rw [h] at z
  have q : (∑ A ∈ s.powersetCard j, boundary s A (cuts s u) id (fun i => (u i:ℝ)) *
      raw A (val W) (g (val W s))) = (j.factorial:ℝ)*mix s W u j (g (W s)) := by
    rw [mix,mul_sum]
    refine sum_congr rfl fun A ha => ?_
    obtain ⟨k,n⟩ := mem_powersetCard.mp ha
    change boundary s A (cuts s u) id (val u) * _=_
    rw [p.bound k,integrate,n]
    unfold val
    ring
  rw [q] at z
  apply mul_left_cancel₀ (fact_ne s.card)
  rw [z]
  have c : (s.card.choose j:ℝ)*j.factorial*(s.card-j).factorial=s.card.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial js
  calc
    _ = ((s.card.choose j:ℝ)*j.factorial*(s.card-j).factorial)*mix s W u j (g (W s)) := by ring
    _ = _ := by rw [c]
theorem Good.select (p : Good s W u) (j : ℕ) (hj : 0< j) (js : j ≤ s.card)
    (f : Record → ℝ) :
    nu s W (cutTest s.card j (fun _ => f)) = mix s W u j f :=
  p.tagged j hj js (fun _ => f)
theorem Good.transfer (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (eq : nu s W=nu t V) (j : ℕ) (hj : 0< j) (js : j ≤ s.card) :
    mix s W u j=mix t V v j := by
  funext f
  rw [← p.select j hj js,← q.select j hj (js.trans_eq n),n,eq]
theorem mass (s : Finset α) (W u : Lengths α) (j : ℕ) :
    mix s W u j (fun _ => 1)=((∑ A ∈ s.powersetCard j,u A : ℕ):ℝ) := by
  simp only [mix,nu_mass,mul_one,Nat.cast_sum]
theorem Good.mass_eq (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (eq : nu s W=nu t V) (j : ℕ) (hj : 0< j) (js : j ≤ s.card) :
    (∑ A ∈ s.powersetCard j,u A)=∑ B ∈ t.powersetCard j,v B := by
  have h := congrFun (p.transfer q n eq j hj js) (fun _ => 1)
  rw [mass,mass] at h
  exact Nat.cast_injective (R:=ℝ) h
theorem Good.other (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (eq : nu s W=nu t V) (ha : 0< u a) : ∃ b, 0< v b ∧ b.card=a.card := by
  have r := p.proper ha
  have z : 0<∑ A ∈ s.powersetCard a.card,u A :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨a,mem_powersetCard.mpr ⟨r.sub,rfl⟩,ha⟩
  rw [p.mass_eq q n eq _ (card_pos.mpr r.1) r.lt.le] at z
  obtain ⟨b,hb,k⟩ := Finset.sum_pos_iff.mp z
  exact ⟨b,k,(mem_powersetCard.mp hb).2⟩
theorem Good.edge (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (eq : nu s W=nu t V) (ha : Balanced s u a) : ∃ b, Balanced t v b := by
  obtain ⟨b,k,c⟩ := p.other q n eq ha.1
  exact ⟨b,k,by rw [c,ha.2,n]⟩
theorem Good.central_transfer (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (eq : nu s W=nu t V) (c : Central s u) : Central t v := by
  intro b hb
  obtain ⟨a,h⟩ := q.edge p n.symm eq.symm hb
  exact c a h
end
end
end Splits
end
-- RootForest
section
open Polynomial
open RootBranch
namespace RootForest
noncomputable section
abbrev Child := {F : P // Inside F}
abbrev Item := ℕ × Child
def code (a : Item) := stem a.1 a.2.val
def join (s : Multiset Item) : P := (s.map code).prod
theorem prime_item (a : Item) : Prime (code a) := stem_prime a.2.property _
theorem normal_item (a : Item) : Normal (code a) := (stem_basic a.2.property _).1
theorem pos_item (a : Item) : 0 < (code a).natDegree := by
  rw [code,(stem_basic a.2.property _).2]
  exact a.2.property.pos
@[simp] theorem empty : join 0 = 1 := by simp [join]
@[simp] theorem cons (a : Item) (s : Multiset Item) :
    join (a ::ₘ s) = code a * join s := by simp [join]
theorem normal_prod {A B : P} (f : Normal A) (g : Normal B) :
    Normal (A*B) := by
  constructor
  · rw [eval_mul,f.value,g.value,one_mul]
  · rw [Polynomial.map_mul,f.spec,g.spec,natDegree_mul (nz f) (nz g),pow_add]
theorem normal (s : Multiset Item) : Normal (join s) := by
  induction s using Multiset.induction_on with
  | empty => rw [empty]; constructor <;> simp
  | cons a s h => rw [cons]; exact normal_prod (normal_item a) h
theorem size (s : Multiset Item) : s.card ≤ (join s).natDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s h =>
    rw [cons,Multiset.card_cons,natDegree_mul (nz (normal_item a)) (nz (normal s))]
    have p := pos_item a
    omega
theorem internal (s : Multiset Item) (h : 2 ≤ s.card) : Inside (join s) := by
  refine ⟨normal s,lt_of_lt_of_le (by omega : 0< s.card) (size s),?_⟩
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a t _ =>
    rw [Multiset.card_cons] at h
    have tp : 0 < (join t).natDegree := lt_of_lt_of_le (by omega) (size t)
    rw [cons,mul_coeff_zero,first_mul,zero_const (normal_item a) (pos_item a),
      zero_const (normal t) tp]
    ring
theorem item_dvd {a b : Item} (h : code a ∣ code b) : a=b := by
  obtain ⟨u,hu⟩ := (prime_item a).irreducible.associated_of_dvd
    (prime_item b).irreducible h
  obtain ⟨r,_,hr⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hr] at hu
  have v := congrArg (fun p : P => p.eval 1) hu
  simp only [eval_mul,eval_C,(normal_item a).value,(normal_item b).value,one_mul] at v
  rw [v,map_one,mul_one] at hu
  obtain ⟨x,y⟩ := stem_inj a.2.property b.2.property hu
  exact Prod.ext x (Subtype.ext y)
theorem locate (a : Item) (s : Multiset Item) (h : code a ∣ join s) : a ∈ s := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [empty] at h
    exact ((prime_item a).not_isUnit (isUnit_of_dvd_one h)).elim
  | cons b t ih =>
    rw [cons] at h
    rcases (prime_item a).dvd_or_dvd h with d|d
    · rw [item_dvd d]
      exact Multiset.mem_cons_self _ _
    · exact Multiset.mem_cons_of_mem (ih d)
theorem injective : Function.Injective join := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro t eq
    have h := size t
    rw [← eq,empty,natDegree_one] at h
    exact (Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)).symm
  | cons a s ih =>
    intro t eq
    rw [cons] at eq
    have mem := locate a t (eq ▸ dvd_mul_right (code a) (join s))
    obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem mem
    rw [cons] at eq
    rw [ih (mul_left_cancel₀ (nz (normal_item a)) eq)]
end
end RootForest
end
-- SubsetPoly
section
open Finset Polynomial RootBranch
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s t a b : Finset α} {W u v d : Lengths α}
def Z (n : ℕ) : P := C ((1+X)^n)
def term (n k : ℕ) : P := Z n * (X-1)^k
def gen (s : Finset α) (W : Lengths α) : P := ∑ A ∈ s.powerset, term (W A) A.card
@[simp] theorem Z_zero : Z 0=1 := by simp [Z]
theorem Z_add (n m : ℕ) : Z (n+m)=Z n*Z m := by simp [Z,pow_add]
theorem Z_ne (n : ℕ) : Z n ≠ 0 := by
  cases n with
  | zero => simp
  | succ n => exact C_ne_zero.mpr (edge_ne n)
theorem Z_shape (n : ℕ) : (Z n).map constantCoeff=X^0 := by
  simp [Z,Polynomial.map_C,constantCoeff_apply,coeff_zero_eq_eval_zero]
theorem term_add (n m k l : ℕ) : term (n+m) (k+l)=term n k*term m l := by
  simp only [term,Z_add,pow_add]
  ring
theorem term_degree (n k : ℕ) : (term n k).natDegree=k := by
  rw [term,Z,natDegree_C_mul (show ((1:K)+X)^n≠0 from fun h => Z_ne n (by simp [Z,h])),
    natDegree_pow,show ((X:P)-1).natDegree=1 from by simpa using natDegree_X_sub_C (1:K),mul_one]
omit [DecidableEq α] in
theorem gen_degree (s : Finset α) (W : Lengths α) : (gen s W).natDegree ≤ s.card := by
  apply natDegree_sum_le_of_forall_le
  intro A hA
  rw [term_degree]
  exact card_le_card (mem_powerset.mp hA)
omit [DecidableEq α] in
theorem gen_eval (s : Finset α) (W : Lengths α) (h : W ∅=0) : (gen s W).eval 1=1 := by
  rw [gen,eval_finsetSum,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [term,h]
  · intro A _ ne
    simp [term,zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr ne))]
omit [DecidableEq α] in
theorem gen_spec (s : Finset α) (W : Lengths α) :
    (gen s W).map constantCoeff=X^s.card := by
  classical
  have r := Finset.prod_add (fun _ : α => (X:ℚ[X])-1) (fun _ => (1:ℚ[X])) s
  simp only [sub_add_cancel,prod_const] at r
  rw [gen,Polynomial.map_sum,r]
  refine sum_congr rfl fun A _ => ?_
  simp [term,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Z_shape]
omit [DecidableEq α] in
theorem gen_exact (s : Finset α) (W : Lengths α) : (gen s W).natDegree=s.card := by
  have h := natDegree_map_le (p:=gen s W) (f:=constantCoeff)
  rw [gen_spec,natDegree_pow,natDegree_X,mul_one] at h
  exact le_antisymm (gen_degree _ _) h
omit [DecidableEq α] in
theorem gen_normal (s : Finset α) (W : Lengths α) (h : W ∅=0) : Normal (gen s W) :=
  ⟨gen_eval _ _ h,by rw [gen_spec,gen_exact]⟩
omit [DecidableEq α] in
theorem gen_short (s : Finset α) (u v : Lengths α) (m : ℕ)
    (tail : ∀ A ⊆ s, m< A.card → u A=v A) :
    (gen s u-gen s v).natDegree ≤ m := by
  classical
  rw [gen,gen,← sum_sub_distrib]
  apply natDegree_sum_le_of_forall_le
  intro A h
  rcases le_or_gt A.card m with z|z
  · exact (natDegree_sub_le _ _).trans (by simpa only [term_degree,max_self] using z)
  · rw [tail A (mem_powerset.mp h) z,sub_self,natDegree_zero]
    exact Nat.zero_le _
theorem sum_pairs {R : Type} [AddCommMonoid R] (st : Disjoint s t)
    (g : Finset α → R) :
    (∑ x ∈ (s∪t).powerset,g x) = ∑ a ∈ s.powerset, ∑ b ∈ t.powerset, g (a∪b) := by
  rw [← sum_product']
  refine sum_bij' (fun a _ => (a∩s,a∩t)) (fun p _ => p.1∪p.2) ?_ ?_ ?_ ?_ ?_
  · exact fun a _ => mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp a) (mem_powerset.mp b))
  · intro a h
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp h)]
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have i : a ⊆ s := mem_powerset.mp ha
    have j : b ⊆ t := mem_powerset.mp hb
    simp [union_inter_distrib_right,inter_eq_left.mpr i,inter_eq_left.mpr j,
      disjoint_iff_inter_eq_empty.mp (st.mono_left i),
      disjoint_iff_inter_eq_empty.mp (st.symm.mono_left j)]
  · intro a h
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp h)]
theorem gen_product (st : Disjoint s t) (p : ∀ a ⊆ s, ∀ b ⊆ t, W (a∪b)=u a+v b) :
    gen (s∪t) W=gen s u * gen t v := by
  unfold gen
  rw [sum_pairs st,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have as' := mem_powerset.mp ha
  have bt := mem_powerset.mp hb
  rw [p a as' b bt,card_union_of_disjoint (st.mono as' bt),term_add]
theorem gen_stem (s : Finset α) (W u : Lengths α) (n : ℕ)
    (we : W ∅=0) (ue : u ∅=0)
    (p : ∀ a ⊆ s, a.Nonempty → W a=n+u a) :
    gen s W=1+Z n*(gen s u-1) := by
  have m := mem_powerset.mpr (empty_subset s)
  rw [gen,gen,← add_sum_erase _ _ m,← add_sum_erase _ (fun A => term (u A) A.card) m,
    we,ue,card_empty,show term 0 0=1 by simp [term],add_sub_cancel_left,mul_sum]
  refine congrArg (1+·) (sum_congr rfl fun a ha => ?_)
  obtain ⟨ne,h⟩ := mem_erase.mp ha
  rw [p _ (mem_powerset.mp h) (nonempty_iff_ne_empty.mpr ne),term,term,Z_add,mul_assoc]
end
end Splits
end
-- ObserveGen
section
open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}
open Polynomial RootBranch
abbrev Probe := P →+ ℝ
def probe (i j : ℕ) : Probe where
  toFun A := ((A.coeff i).coeff j : ℝ)
  map_zero' := by simp
  map_add' := by intros; simp [coeff_add]
theorem probes {A B : P} (e : ∀ f : Probe,f A=f B) : A=B := by
  apply Polynomial.ext
  intro i
  apply Polynomial.ext
  intro j
  exact Rat.cast_injective (α:=ℝ) (e (probe i j))
def genTest (n : ℕ) (f : Probe) := all_test n (fun k w => f (term w k))
theorem gen_obs (s : Finset α) (W : Lengths α) (f : Probe) :
    nu s W (genTest s.card f)=f (gen s W) := by
  rw [genTest,nu_all,gen,map_sum]
theorem gen_eq (n : s.card=t.card) (z : nu s W=nu t V) : gen s W=gen t V := by
  apply probes
  intro f
  rw [← gen_obs,← gen_obs,n,z]
theorem gen_pair {a b : Finset α} {c e : Finset β}
    (m : ℕ) (na : a.card=m) (nb : b.card=m) (nc : c.card=m) (ne : e.card=m)
    (z : nu a W+nu b W=nu c V+nu e V) : gen a W+gen b W=gen c V+gen e V := by
  apply probes
  intro f
  rw [map_add,map_add,← gen_obs,← gen_obs,← gen_obs,← gen_obs,na,nb,nc,ne]
  exact congrFun z (genTest m f)
theorem probe_smul (f : Probe) (k : ℕ) (A : P) : f ((k:P)*A)=(k:ℝ)*f A := by
  rw [← nsmul_eq_mul, map_nsmul,nsmul_eq_mul]
end
end Splits
end
-- RootSpan
section
open Finset FirstCut GainChain
namespace Splits
noncomputable section
variable {α ι : Type} [DecidableEq α]
variable {s t a b : Finset α} {W u : Lengths α} {I : Finset ι}
    {C : ι → Finset α} {w : ι → ℕ}
def root (s : Finset α) (u : Lengths α) (A : Finset α) : ℕ :=
  ∑ B ∈ cuts s u, if Disjoint A B then 0 else u B
def Apart (s t : Finset α) (u : Lengths α) : Prop :=
  Disjoint s t ∧ ∀ A ⊆ s∪t, 0< u A → A ⊆ s ∨ A ⊆ t
theorem root_empty (s : Finset α) (u : Lengths α) : root s u ∅=0 := by
  simp [root]
theorem Grove.apart (g : Grove s u) {L R : Finset (Finset α)}
    (h : L∪R ⊆ arms s u) (d : Disjoint L R) : Apart (gather L) (gather R) u := by
  have l : L ⊆ arms s u := subset_union_left.trans h
  have r : R ⊆ arms s u := subset_union_right.trans h
  constructor
  · refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨a,ha,xa⟩ := in_gather.mp hx
    obtain ⟨b,hb,xb⟩ := in_gather.mp hy
    exact disjoint_left.mp (g.disj (l ha) (r hb)
      (fun e => disjoint_left.mp d ha (e ▸ hb))) xa xb
  · intro A sub p
    have e : gather (L∪R) = gather L ∪ gather R := union_biUnion
    rw [← e] at sub
    obtain ⟨b,hb,ab⟩ := above sub p
    rw [g.subforest h] at hb
    exact (mem_union.mp hb).imp (fun m => ab.trans (part m)) (fun m => ab.trans (part m))
theorem Grove.peel {B : Finset (Finset α)} (g : Grove s u)
    (h : insert a B ⊆ arms s u) (n : a ∉ B) : Apart a (gather B) u := by
  have z := g.apart (L:={a}) (R:=B) (by simpa using h) (by simpa using n)
  simpa [gather] using z
theorem Apart.none (q : Apart s t u) {A : Finset α}
    (sub : A ⊆ s∪t) (l : ¬A ⊆ s) (r : ¬A ⊆ t) : u A=0 := by
  by_contra z
  exact (q.2 A sub (Nat.pos_of_ne_zero z)).elim l r
theorem Apart.partition (q : Apart s t u) :
    cuts (s∪t) u=cuts s u ∪ cuts t u := by
  ext A
  simp only [mem_cuts,mem_union]
  exact ⟨fun h => (q.2 A h.1 h.2).imp (fun z => ⟨z,h.2⟩) (fun z => ⟨z,h.2⟩),
    fun h => h.elim (fun z => ⟨z.1.trans subset_union_left,z.2⟩)
      (fun z => ⟨z.1.trans subset_union_right,z.2⟩)⟩
theorem Apart.add (q : Apart s t u) (e : u ∅=0) (as' : a ⊆ s) (bt : b ⊆ t) :
    root (s∪t) u (a∪b)=root s u a+root t u b := by
  have d : Disjoint (cuts s u) (cuts t u) := by
    refine disjoint_left.mpr fun A hA hB => ?_
    obtain ⟨x,p⟩ := mem_cuts.mp hA
    have y := (mem_cuts.mp hB).1
    have z : A=∅ := eq_empty_of_forall_notMem fun _ h => disjoint_left.mp q.1 (x h) (y h)
    rw [z,e] at p
    omega
  rw [root,q.partition,sum_union d,root,root]
  congr 1
  · refine sum_congr rfl fun A hA => ?_
    have k := q.1.symm.mono bt (mem_cuts.mp hA).1
    simp [disjoint_union_left,k]
  · refine sum_congr rfl fun A hA => ?_
    have k := q.1.mono as' (mem_cuts.mp hA).1
    simp [disjoint_union_left,k]
theorem cut_stem (p : 0< u s) : cuts s u=insert s (cuts s (strip s u)) := by
  ext A
  by_cases h : A=s
  · simp [mem_cuts,h,p]
  · simp [mem_cuts,h,strip]
theorem root_stem (p : 0< u s) (sub : a ⊆ s) (an : a.Nonempty) :
    root s u a=u s+root s (strip s u) a := by
  have n : s ∉ cuts s (strip s u) := by simp [mem_cuts,strip]
  obtain ⟨x,hx⟩ := an
  have d : ¬Disjoint a s := fun z => disjoint_left.mp z hx (sub hx)
  rw [root,cut_stem p,sum_insert n,if_neg d,root]
  refine congrArg (u s+·) (sum_congr rfl fun A hA => ?_)
  have ne : A≠s := by rintro rfl; contradiction
  simp [strip,ne]
theorem Grove.exhaust (g : Grove s u) (ha : a ∈ arms s u) (p : 0< u b)
    (bs : b ⊆ s) (touch : ¬Disjoint a b) : b ⊆ a := by
  obtain ⟨c,hc,bc⟩ := above bs p
  by_cases e : a=c
  · rwa [e]
  · exact (touch ((g.disj ha hc e).mono_right bc)).elim
theorem Grove.gather_eq (g : Grove s u) {B : Finset (Finset α)} (p : B ⊆ arms s u)
    (x : 0< u a) (sa : a ⊆ s) :
    a ⊆ gather B ↔ ¬Disjoint a (gather B) := by
  constructor
  · intro sub z
    obtain ⟨v,hv⟩ := g.nonempty x
    exact disjoint_left.mp z hv (sub hv)
  · intro z
    obtain ⟨v,hv,h⟩ := not_disjoint_iff.mp z
    obtain ⟨b,hb,y⟩ := in_gather.mp h
    exact (g.exhaust (p hb) x sa (not_disjoint_iff.mpr ⟨v,y,hv⟩)).trans (part hb)
theorem root_mono (s : Finset α) (u : Lengths α) (sub : a ⊆ b) :
    root s u a ≤ root s u b := by
  refine sum_le_sum fun A hA => ?_
  by_cases d : Disjoint b A
  · simp [d,d.mono_left sub]
  simp only [if_neg d]
  split <;> omega
end
end Splits
end
-- GrovePoly
section
open Finset Polynomial RootBranch
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s t a b : Finset α} {W u v d : Lengths α}
def F (s : Finset α) (u : Lengths α) := gen s (root s u)
def child (s : Finset α) (u : Lengths α) := F s (strip s u)
theorem F_normal (s : Finset α) (u : Lengths α) : Normal (F s u) :=
  gen_normal _ _ (root_empty _ _)
theorem F_nz (s : Finset α) (u : Lengths α) : F s u≠0 := nz (F_normal s u)
@[simp] theorem F_degree (s : Finset α) (u : Lengths α) : (F s u).natDegree=s.card :=
  gen_exact _ _
theorem F_spec (s : Finset α) (u : Lengths α) : (F s u).map constantCoeff=X^s.card :=
  gen_spec _ _
@[simp] theorem F_empty (u : Lengths α) : F ∅ u=1 := by
  simp [F,gen,term,root_empty]
theorem Apart.F_mul (q : Apart s t u) (e : u ∅=0) :
    F (s∪t) u=F s u*F t u :=
  gen_product q.1 fun _ x _ y => q.add e x y
theorem F_stem (s : Finset α) (u : Lengths α) (p : 0< u s) :
    F s u = stem (u s-1) (child s u) := by
  rw [F,gen_stem s _ (root s (strip s u)) (u s) (root_empty _ _) (root_empty _ _)
    (fun _ => root_stem p),stem,edge,Nat.sub_add_cancel p]
  rfl
theorem Grove.product (g : Grove s u) {B : Finset (Finset α)} (sub : B ⊆ arms s u) :
    F (gather B) u=∏ a ∈ B,F a u := by
  induction B using Finset.induction_on with
  | empty => simp [gather]
  | @insert a B n ih =>
    have e : gather (insert a B) = a ∪ gather B := biUnion_insert
    rw [e,(g.peel sub n).F_mul g.empty,prod_insert n,ih (Finset.Subset.trans
      (subset_insert a B) sub)]
theorem Grove.expand (g : Grove s u) : F s u=∏ a ∈ arms s u,F a u := by
  have q := g.product (Finset.Subset.refl _)
  rwa [g.union_arms] at q
theorem Grove.child_tip (g : Grove s u) (one : s.card=1) : child s u=X := by
  have e : cuts s (strip s u)=∅ := by
    apply eq_empty_of_forall_notMem
    intro A h
    obtain ⟨sub,p⟩ := mem_cuts.mp h
    by_cases f : A=s
    · simp [strip,f] at p
    have ne : A=∅ := by
      have l := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,f⟩)
      exact card_eq_zero.mp (by omega)
    simp [strip,ne,g.empty] at p
  have q (a : Finset α) : root s (strip s u) a=0 := by simp [root,e]
  have r := Finset.prod_add (fun _ : α => (X:P)-1) (fun _ => (1:P)) s
  simp only [sub_add_cancel,prod_const,one,pow_one] at r
  unfold child F gen
  rw [r]
  simp [term,q]
theorem Grove.child_zero (g : Grove s u) (two : 2 ≤ s.card) :
    ((child s u).coeff 0).coeff 1=0 := by
  have b := g.branching two
  have sn := card_pos.mp (by omega : 0< s.card)
  have h := b.branch_count sn (by simp [strip])
  obtain ⟨a,ha,l,hl,al⟩ := Finset.one_lt_card.mp h
  let B := (arms s (strip s u)).erase a
  have ne : (gather B).Nonempty := by
    have hB : l ∈ B := mem_erase.mpr ⟨Ne.symm al,hl⟩
    exact (b.nonempty (arm_pos hl)).mono (part hB)
  have f : child s u=F a (strip s u)*F (gather B) (strip s u) := by
    rw [child,b.expand,← mul_prod_erase _ _ ha,b.product (show B ⊆ _ from erase_subset _ _)]
  have la := card_pos.mpr (b.nonempty (arm_pos ha))
  have lb := card_pos.mpr ne
  rw [f,mul_coeff_zero,first_mul,
    zero_const (F_normal a _) (by rwa [F_degree]),
    zero_const (F_normal (gather B) _) (by rwa [F_degree])]
  simp
theorem Grove.inside (g : Grove s u) (p : 0< u s) : Inside (child s u) := by
  have h := card_pos.mpr (g.nonempty p)
  refine ⟨F_normal _ _,by rw [child,F_degree];exact h,?_⟩
  by_cases one : s.card=1
  · rw [g.child_tip one]
    simp
  · exact g.child_zero (by omega)
theorem Grove.prime (g : Grove s u) (p : 0< u s) : Prime (F s u) := by
  rw [F_stem _ _ p]
  exact stem_prime (g.inside p) _
theorem Grove.unstem {t : Finset β} {v : Lengths β}
    (g : Grove s u) (h : Grove t v) (p : 0< u s) (q : 0< v t)
    (z : F s u ∣ F t v) : u s=v t ∧ child s u=child t v ∧ F s u=F t v := by
  let a : RootForest.Item := (u s-1,⟨child s u,g.inside p⟩)
  let b : RootForest.Item := (v t-1,⟨child t v,h.inside q⟩)
  have x : F s u=RootForest.code a := F_stem _ _ p
  have y : F t v=RootForest.code b := F_stem _ _ q
  rw [x,y] at z ⊢
  have k : a=b := RootForest.item_dvd z
  have l : u s-1=v t-1 := congrArg Prod.fst k
  exact ⟨by omega,congrArg (fun i : RootForest.Item => i.2.val) k,
    congrArg RootForest.code k⟩
end
end Splits
end
-- GroveMap
section
open Finset
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s t a : Finset α} {p q : Finset β} {u : Lengths α} {v : Lengths β}
    {f : α → β}
omit [DecidableEq α] in
theorem MapOn.into (e : MapOn s u p v f) {x : α} (h : x ∈ s) : f x ∈ p :=
  e.onto ▸ mem_image_of_mem f h
omit [DecidableEq α] in
theorem MapOn.on_sub (e : MapOn s u p v f) (h : a ⊆ s) : a.image f ⊆ p := by
  rw [← e.onto];exact image_subset_image h
omit [DecidableEq α] in
theorem MapOn.size (e : MapOn s u p v f) : s.card=p.card := by
  rw [← e.onto,card_image_of_injOn e.inj]
omit [DecidableEq α] in
theorem MapOn.reflect (e : MapOn s u p v f) (h : a ⊆ s) {x : α} (hx : x ∈ s)
    (ha : f x ∈ a.image f) : x ∈ a := by
  obtain ⟨y,hy,eq⟩ := mem_image.mp ha
  exact e.inj (h hy) hx eq ▸ hy
omit [DecidableEq α] in
theorem MapOn.full (e : MapOn s u p v f) (h : a ⊆ s) (ha : a.image f=p) : a=s := by
  exact Finset.Subset.antisymm h fun x hx => e.reflect h hx (by rw [ha];exact e.into hx)
theorem Same.add_stem (e : Same s (strip s u) p (strip p v)) (l : u s=v p) :
    Same s u p v := by
  obtain ⟨f,z⟩ := e
  refine ⟨f,z.inj,z.onto,?_⟩
  intro A hA
  by_cases a : A=s
  · rw [a,z.onto,l]
  · have b : A.image f≠p := fun h => a (z.full hA h)
    simpa only [strip,if_neg a,if_neg b] using z.eq _ hA
theorem Same.glue (h : Apart s t u) (k : Apart p q v) (a : Same s u p v) (b : Same t u q v) :
    Same (s∪t) u (p∪q) v := by
  obtain ⟨f,x⟩ := a
  obtain ⟨g,y⟩ := b
  let F (i : α) := if i∈s then f i else g i
  have fs {i} (hi : i∈s) : F i=f i := if_pos hi
  have ft {i} (hi : i∈t) : F i=g i := if_neg (fun z => disjoint_left.mp h.1 z hi)
  have cross {i j} (hi : i∈s) (hj : j∈t) (eq : F i=F j) : False := by
    rw [fs hi,ft hj] at eq
    exact disjoint_left.mp k.1 (x.into hi) (eq.symm ▸ y.into hj)
  have left (A : Finset α) (hA : A ⊆ s) : A.image F=A.image f :=
    image_congr fun _ m => fs (hA m)
  have right (A : Finset α) (hA : A ⊆ t) : A.image F=A.image g :=
    image_congr fun _ m => ft (hA m)
  refine ⟨F,?_,?_,?_⟩
  · intro i hi j hj eq
    rcases mem_union.mp hi with m|m <;> rcases mem_union.mp hj with n|n
    · rw [fs m,fs n] at eq
      exact x.inj m n eq
    · exact (cross m n eq).elim
    · exact (cross n m eq.symm).elim
    · rw [ft m,ft n] at eq
      exact y.inj m n eq
  · rw [image_union,left s (Finset.Subset.refl _),right t (Finset.Subset.refl _),x.onto,y.onto]
  · intro A hA
    by_cases l : A ⊆ s
    · rw [left A l];exact x.eq A l
    by_cases r : A ⊆ t
    · rw [right A r];exact y.eq A r
    rw [h.none hA l r]
    symm
    apply k.none
    · intro j m
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      rcases mem_union.mp (hA hi) with d|d
      · rw [fs d];exact mem_union_left _ (x.into d)
      · rw [ft d];exact mem_union_right _ (y.into d)
    · obtain ⟨i,hi,inS⟩ := Finset.not_subset.mp l
      have it := (mem_union.mp (hA hi)).resolve_left inS
      intro z
      have w := z (mem_image_of_mem F hi)
      rw [ft it] at w
      exact disjoint_left.mp k.1 w (y.into it)
    · obtain ⟨i,hi,it⟩ := Finset.not_subset.mp r
      have inS := (mem_union.mp (hA hi)).resolve_right it
      intro z
      have w := z (mem_image_of_mem F hi)
      rw [fs inS] at w
      exact disjoint_left.mp k.1 (x.into inS) w
omit [DecidableEq α] in
theorem Same.zero [Nonempty β] (x : u ∅=0) (y : v ∅=0) :
    Same ∅ u ∅ v := by
  refine ⟨fun _ => Classical.arbitrary β,by simp,by simp,?_⟩
  intro A hA
  rw [subset_empty.mp hA,image_empty,x,y]
omit [DecidableEq α] in
theorem Same.one (x : u ∅=0) (y : v ∅=0) (h : s.card=1) (k : p.card=1)
    (e : u s=v p) : Same s u p v := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp h
  obtain ⟨j,rfl⟩ := card_eq_one.mp k
  refine ⟨fun _ => j,by simp,by simp,?_⟩
  intro A hA
  rcases A.eq_empty_or_nonempty with z|⟨l,m⟩
  · rw [z,image_empty,x,y]
  · have d := mem_singleton.mp (hA m)
    subst l
    rw [Finset.Subset.antisymm hA (singleton_subset_iff.mpr m),image_singleton,e]
end
end Splits
end
-- GroveUnique
section
open Finset Polynomial RootBranch
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a : Finset α} {t b : Finset β} {u : Lengths α} {v : Lengths β}
theorem same_size (p : F s u=F t v) : s.card=t.card := by
  rw [← F_degree s u,p,F_degree]
private theorem find_factor {P : RootBranch.P} (p : Prime P) {D : Finset (Finset β)}
    (e : P ∣ ∏ b ∈ D,F b v) : ∃ b ∈ D, P ∣ F b v := by
  induction D using Finset.induction_on with
  | empty => rw [prod_empty] at e; exact (p.not_isUnit (isUnit_of_dvd_one e)).elim
  | @insert b D n ih =>
    rw [prod_insert n] at e
    rcases p.dvd_or_dvd e with q|q
    · exact ⟨b,mem_insert_self _ _,q⟩
    · obtain ⟨c,hc,k⟩ := ih q
      exact ⟨c,mem_insert_of_mem hc,k⟩
theorem Grove.whole (g : Grove s u) (h : Grove t v) (p : 0< u s)
    (eq : F s u=F t v) : 0< v t ∧ u s=v t ∧ child s u=child t v := by
  have dvd : F s u ∣ ∏ b ∈ arms t v, F b v := by rw [← h.expand,eq]
  obtain ⟨b,hb,d⟩ := find_factor (g.prime p) dvd
  obtain ⟨w,x,r⟩ := g.unstem (h.down (arm_sub hb)) p (arm_pos hb) d
  have k : b=t := eq_of_subset_of_card_le (arm_sub hb) (same_size (eq.symm.trans r)).le
  subst b
  exact ⟨arm_pos hb,w,x⟩
variable [Nonempty β]
theorem Grove.stitch (g : Grove s u) (h : Grove t v)
    (small : ∀ a ∈ arms s u, ∀ b ∈ arms t v, F a u=F b v → Same a u b v)
    {B : Finset (Finset α)} {D : Finset (Finset β)} (l : B ⊆ arms s u) (r : D ⊆ arms t v)
    (e : (∏ a ∈ B,F a u)=∏ b ∈ D,F b v) : Same (gather B) u (gather D) v := by
  induction B using Finset.induction_on generalizing D with
  | empty =>
    have p : F (gather D) v=1 := by rw [h.product r,← e,prod_empty]
    have z := congrArg Polynomial.natDegree p
    rw [F_degree,natDegree_one] at z
    rw [card_eq_zero.mp z,show gather (∅ : Finset (Finset α))=∅ by simp [gather]]
    exact Same.zero g.empty h.empty
  | @insert a B n ih =>
    have ha : a ∈ arms s u := l (mem_insert_self _ _)
    rw [prod_insert n] at e
    have dv : F a u ∣ ∏ b ∈ D,F b v := ⟨_,e.symm⟩
    have q := g.down (arm_sub ha)
    obtain ⟨b,hb,ab⟩ := find_factor (q.prime (arm_pos ha)) dv
    have d := (q.unstem (h.down (arm_sub (r hb))) (arm_pos ha) (arm_pos (r hb)) ab).2.2
    have pair := small a ha b (r hb) d
    rw [← mul_prod_erase D (fun i => F i v) hb,← d] at e
    have rest := ih ((subset_insert a B).trans l) ((erase_subset b D).trans r)
      (mul_left_cancel₀ (F_nz _ _) e)
    have k : insert b (D.erase b) ⊆ arms t v := by rw [insert_erase hb];exact r
    have eq : gather D=b∪gather (D.erase b) := by
      conv => lhs; rw [← insert_erase hb]
      exact biUnion_insert
    rw [show gather (insert a B)=a∪gather B from biUnion_insert,eq]
    exact Same.glue (g.peel l n) (h.peel k (notMem_erase _ _)) pair rest
theorem Grove.combine (g : Grove s u) (h : Grove t v)
    (small : ∀ a ∈ arms s u, ∀ b ∈ arms t v, F a u=F b v → Same a u b v)
    (e : F s u=F t v) : Same s u t v := by
  rw [g.expand,h.expand] at e
  have z := g.stitch h small (Finset.Subset.refl _) (Finset.Subset.refl _) e
  rwa [g.union_arms,h.union_arms] at z
theorem Grove.unique (g : Grove s u) (h : Grove t v) (e : F s u=F t v) : Same s u t v := by
  generalize n : s.card=k
  induction k using Nat.strong_induction_on generalizing s t u v with
  | h k ih =>
    have step (p : Lengths α) (q : Lengths β) (x : Grove s p) (y : Grove t q)
        (off : p s=0) (eq : F s p=F t q) : Same s p t q := by
      refine x.combine y (fun a ha b hb z => ?_) eq
      have ne : a≠s := by
        intro r
        have ap := arm_pos ha
        rw [r,off] at ap
        omega
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨arm_sub ha,ne⟩)
      exact ih a.card (lt.trans_eq n) (x.down (arm_sub ha)) (y.down (arm_sub hb)) z rfl
    by_cases pos : 0< u s
    · obtain ⟨_,eq,c⟩ := g.whole h pos e
      by_cases one : s.card=1
      · exact Same.one g.empty h.empty one ((same_size e).symm.trans one) eq
      have sn := card_pos.mpr (g.nonempty pos)
      have two : 2 ≤ s.card := by omega
      have m : 2 ≤ t.card := two.trans (same_size e).le
      exact (step _ _ (g.branching two) (h.branching m) (by simp [strip]) c).add_stem eq
    · exact step u v g h (by omega) e
end
end Splits
end
-- Centroid
section
open Finset Polynomial RootBranch
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t c : Finset β} {u W d : Lengths α} {v V r : Lengths β}
theorem MapOn.diff {f : α → β} (q : MapOn s d t r f) (h : a ⊆ s) :
    (s\a).image f=t\a.image f := by
  rw [← q.onto]
  ext y
  rw [mem_sdiff]
  constructor
  · intro hy
    obtain ⟨x,m,rfl⟩ := mem_image.mp hy
    obtain ⟨xs,n⟩ := mem_sdiff.mp m
    exact ⟨mem_image_of_mem _ xs,fun z => n (q.reflect h xs z)⟩
  · rintro ⟨m,z⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,fun w => z (mem_image_of_mem f w)⟩)
omit [DecidableEq α] in
theorem MapOn.proper {f : α → β} (q : MapOn s d t r f) (h : Proper s a) :
    Proper t (a.image f) := by
  have sub := q.on_sub h.sub
  exact ⟨h.1.image _,sub,fun z =>
    h.2.2 (by rw [q.full h.sub (Finset.Subset.antisymm sub z)])⟩
theorem Same.unroot (g : Good s W u) (h : Good t V v)
    (p : AtRoot s u d) (q : AtRoot t v r) (x : Same s d t r) : Same s u t v := by
  obtain ⟨f,z⟩ := x
  refine ⟨f,z.inj,z.onto,?_⟩
  intro A ha
  rcases A.eq_empty_or_nonempty with e|e
  · rw [e,image_empty,g.zero,h.zero]
  by_cases b : A=s
  · rw [b,z.onto,g.top,h.top]
  have pr := (show Proper s A from ⟨e,Finset.ssubset_iff_subset_ne.mpr ⟨ha,b⟩⟩)
  rw [p.project _ pr,q.project _ (z.proper pr),z.eq _ ha,z.eq _ sdiff_subset,z.diff ha]
theorem root_congr (q : ∀ a ⊆ s,u a=d a) : root s u=root s d := by
  have h : cuts s u=cuts s d := by
    ext A
    rw [mem_cuts,mem_cuts]
    exact and_congr_right fun k => by rw [q A k]
  funext A
  rw [root,root,h]
  refine sum_congr rfl fun B hb => ?_
  rw [q B (mem_cuts.mp hb).1]
theorem F_congr (q : ∀ a ⊆ s,u a=d a) : F s u=F s d := by
  rw [F,F,root_congr q]
theorem facing_left (m : Balanced s u a) (h : b ⊆ a) :
    facing s u a b=u b := by
  by_cases e : b=a
  · simp [facing,e]
  have i := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,e⟩)
  have r := m.2
  rw [facing,if_pos (Or.inl (by omega))]
theorem Good.facing_right (g : Good s W u) (m : Balanced s u a) (h : b ⊆ s\a) :
    facing s u a b=strip (s\a) u b := by
  have q := (g.bisect m).2
  have r := m.2
  have z : b ≠ a := by
    intro e
    subst b
    obtain ⟨x,hx⟩ := (g.proper m.1).1
    exact (mem_sdiff.mp (h hx)).2 hx
  by_cases k : b=s\a
  · rw [facing,if_neg (not_or.mpr ⟨by rw [k,q];simp,z⟩),strip,if_pos k]
  · have i := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,k⟩)
    rw [facing,if_pos (Or.inl (by omega)),strip,if_neg k]
theorem Good.apart_half (g : Good s W u) (n : 2< s.card) (m : Balanced s u a) :
    Apart a (s\a) (facing s u a) := by
  have x := g.balanced_root n m
  have ha := (g.proper m.1).sub
  have p : 0< facing s u a a := by simpa [facing] using m.1
  refine ⟨disjoint_sdiff_self_right,?_⟩
  intro B sub q
  rw [union_sdiff_of_subset ha] at sub
  rcases x.nest B sub q a ha p with z|z|z
  · exact .inl z
  · have r := m.2
    have le := card_le_card z
    unfold facing at q
    split at q
    · rename_i w
      exact .inl (by rw [w.resolve_left (by omega)])
    · omega
  · exact .inr fun _ hb => mem_sdiff.mpr ⟨sub hb,disjoint_left.mp z hb⟩
theorem Good.face_product (g : Good s W u) (n : 2< s.card) (m : Balanced s u a) :
    F s (facing s u a)=stem (u a-1) (child a u) * child (s\a) u := by
  have h := g.apart_half n m
  have k := h.F_mul (g.balanced_root n m).empty
  rw [union_sdiff_of_subset (g.proper m.1).sub,F_congr (s:=a) (fun _ ha => facing_left m ha),
      F_congr (s:=s\a) (fun _ hb => g.facing_right m hb),F_stem _ _ m.1] at k
  exact k
variable [Nonempty β]
theorem oriented_unique (g : Good s W u) (h : Good t V v) (x : AtRoot s u d)
    (y : AtRoot t v r) (z : F s d=F t r) : Same s u t v :=
  Same.unroot g h x y (x.toGrove.unique y.toGrove z)
theorem center_unique (g : Good s W u) (h : Good t V v)
    (n : 2< s.card) (k : 2< t.card) (a : Central s u) (b : Central t v)
    (z : F s (short s u)=F t (short t v)) : Same s u t v :=
  oriented_unique g h (g.centroid n a) (h.centroid k b) z
theorem edge_unique (g : Good s W u) (h : Good t V v)
    (n : 2< s.card) (k : 2< t.card) (p : Balanced s u a) (q : Balanced t v c)
    (e : u a=v c) (l : child a u=child c v) (r : child (s\a) u=child (t\c) v) :
    Same s u t v := by
  apply oriented_unique g h (g.balanced_root n p) (h.balanced_root k q)
  rw [g.face_product n p,h.face_product k q,e,l,r]
theorem edge_sum_product (g : Good s W u) (h : Good t V v)
    (n : 2< s.card) (k : 2< t.card) (p : Balanced s u a) (q : Balanced t v c)
    (e : u a=v c) (sum : child a u+child (s\a) u=child c v+child (t\c) v)
    (prod : (child a u-1)*(child (s\a) u-1)=(child c v-1)*(child (t\c) v-1)) :
    Same s u t v := by
  have h0 : (child a u-child c v)*(child a u-child (t\c) v)=0 := by
    linear_combination (child a u-1) * sum - prod
  rcases mul_eq_zero.mp h0 with l|l
  · have z := sub_eq_zero.mp l
    rw [z] at sum
    exact edge_unique g h n k p q e z (add_left_cancel sum)
  · have z := sub_eq_zero.mp l
    rw [z,add_comm (child c v)] at sum
    refine edge_unique g h n k p (h.bisect q) ?_ z ?_
    · rw [h.complement (h.proper q.1).sub,e]
    · rw [Finset.sdiff_sdiff_eq_self (h.proper q.1).sub]
      exact add_left_cancel sum
end
end Splits
end
-- Ordinary
section
open Finset FirstCut GainChain
namespace Splits
noncomputable section
variable {α ι : Type} [DecidableEq α]
variable {s t a b : Finset α} {W u : Lengths α} {I : Finset ι}
    {C : ι → Finset α} {w : ι → ℕ}
variable {d : Lengths α}
def plain (s : Finset α) (d : Lengths α) (a : Finset α) : ℕ :=
  ∑ B ∈ s.powerset, if Disjoint a B ∨ a ⊆ B then 0 else d B
def gap (s : Finset α) (d : Lengths α) (a : Finset α) : ℕ :=
  ∑ B ∈ s.powerset, if Disjoint a B then d B else 0
def total (s : Finset α) (d : Lengths α) := ∑ B ∈ s.powerset,d B
def push (s : Finset α) (d : Lengths α) : Lengths α :=
  fun A => strip s d A + strip s d (s\A)
structure Layout (s : Finset α) (W d : Lengths α) : Prop extends Grove s d where
  eq : ∀ A ⊆ s, W A=plain s d A
theorem gap_eq (s a : Finset α) (d : Lengths α) :
    gap s d a=total (s\a) d := by
  have h : s.powerset.filter (Disjoint a)=(s\a).powerset := by
    ext B
    simp only [mem_filter,mem_powerset]
    constructor
    · rintro ⟨x,y⟩ i h
      exact mem_sdiff.mpr ⟨x h,fun z => disjoint_left.mp y z h⟩
    · intro p
      exact ⟨p.trans sdiff_subset,disjoint_left.mpr fun _ h m => (mem_sdiff.mp (p m)).2 h⟩
  rw [gap,← sum_filter,h,total]
theorem Good.missing (g : Good s W u) (sub : a ⊆ s) (an : a.Nonempty) :
    W a+gap s u a=W s := by
  have eq : (∑ B ∈ cuts s u,if Disjoint a B then u B else 0) = gap s u a := by
    refine sum_subset (filter_subset _ _) ?_
    intro b hb n
    have z : u b=0 := by
      by_contra t;exact n (mem_filter.mpr ⟨hb,Nat.pos_of_ne_zero t⟩)
    simp [z]
  have h := g.fit a sub an
  simp only [id_eq,val] at h
  rw [← eq]
  have e := (sub_eq_iff_eq_add.mp h).symm
  rw [add_comm] at e
  exact_mod_cast e
theorem Good.deletion (g : Good s W u) (bs : b ⊂ s) : W (s\b)+total b u=W s := by
  obtain ⟨x,hx,nx⟩ := Finset.not_subset.mp bs.2
  have w := g.missing (a:=s\b) sdiff_subset ⟨x,mem_sdiff.mpr ⟨hx,nx⟩⟩
  rwa [gap_eq,Finset.sdiff_sdiff_eq_self bs.1] at w
theorem same_total {f j : Lengths α} (a : Finset α)
    (eq : ∀ b ⊆ a, total b f=total b j) : f a=j a := by
  generalize k : a.card = n
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    have e := eq a (Finset.Subset.refl _)
    have m : a ∈ a.powerset := mem_powerset.mpr (Finset.Subset.refl _)
    have q : (∑ b ∈ a.powerset.erase a,f b)=∑ b ∈ a.powerset.erase a,j b := by
      refine sum_congr rfl fun b hb => ?_
      obtain ⟨ne,t⟩ := mem_erase.mp hb
      have sub := mem_powerset.mp t
      have l := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
      exact ih b.card (l.trans_eq k) b (fun i z => eq i (z.trans sub)) rfl
    rw [total,total,← add_sum_erase _ f m,← add_sum_erase _ j m,q] at e
    exact add_right_cancel e
theorem push_formula (sub : a ⊆ s) (an : a.Nonempty) (d : Lengths α) :
    plain s d a+gap s (push s d) a=total s (strip s d) := by
  have flip : (∑ B ∈ s.powerset,if Disjoint a B then strip s d (s\B) else 0)=
      ∑ B ∈ s.powerset,if a ⊆ B then strip s d B else 0 := by
    refine sum_bij' (fun B _ => s\B) (fun B _ => s\B)
      (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
      (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
      (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
    intro B _
    have z : Disjoint a B ↔ a ⊆ s\B := by
      constructor
      · exact fun h _ hx => mem_sdiff.mpr ⟨sub hx,disjoint_left.mp h hx⟩
      · exact fun h => disjoint_left.mpr fun _ hx => (mem_sdiff.mp (h hx)).2
    simp only [z]
  have e (B : Finset α) : (if Disjoint a B then push s d B else 0) =
      (if Disjoint a B then strip s d B else 0) +
      (if Disjoint a B then strip s d (s\B) else 0) := by
    unfold push;split <;> simp
  unfold gap
  simp_rw [e]
  rw [sum_add_distrib,flip,plain,total,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun B _ => ?_
  by_cases p : a ⊆ B
  · obtain ⟨x,hx⟩ := an
    have n := not_disjoint_iff.mpr ⟨x,hx,p hx⟩
    simp [n,p]
  · have k : B≠s := by rintro rfl;contradiction
    by_cases n : Disjoint a B <;> simp [strip,k,p,n]
theorem plain_one (s : Finset α) (d : Lengths α) (x : α) : plain s d {x}=0 := by
  refine sum_eq_zero fun B _ => ?_
  simp [disjoint_singleton_left,em']
theorem plain_empty (s : Finset α) (d : Lengths α) : plain s d ∅=0 := by simp [plain]
theorem AtRoot.push_eq (p : AtRoot s u d) (g : Good s W u) (sub : b ⊆ s) :
    push s d b=u b := by
  rcases b.eq_empty_or_nonempty with e|n
  · simp [e,push,strip,p.empty,g.zero]
  by_cases k : b=s
  · simp [k,push,strip,p.empty,g.top]
  have pr : Proper s b := ⟨n,Finset.ssubset_iff_subset_ne.mpr ⟨sub,k⟩⟩
  have ne : s\b≠s := Finset.ssubset_iff_subset_ne.mp pr.opp.2 |>.2
  rw [p.project _ pr,push,strip,if_neg k,strip,if_neg ne]
theorem Good.layout (g : Good s W u) (p : AtRoot s u d) : Layout s W d := by
  have e (A : Finset α) (sub : A ⊆ s) (hn : A.Nonempty) :
      plain s d A+gap s u A=total s (strip s d) := by
    have z : gap s (push s d) A=gap s u A := by
      refine sum_congr rfl fun B hB => ?_
      rw [p.push_eq g (mem_powerset.mp hB)]
    rw [← z,push_formula sub hn]
  refine ⟨p.toGrove,?_⟩
  intro A sub
  rcases A.eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h,plain_empty,g.small ∅ (empty_subset _) (by simp)]
  have k : {x} ⊆ s := singleton_subset_iff.mpr (sub hx)
  have a := g.missing k (singleton_nonempty x)
  rw [g.small _ k (by simp)] at a
  have b := e _ k (singleton_nonempty x)
  rw [plain_one] at b
  have c := g.missing sub ⟨x,hx⟩
  have v := e _ sub ⟨x,hx⟩
  omega
theorem Layout.project (p : Layout s W d) (g : Good s W u) : AtRoot s u d := by
  refine ⟨p.toGrove,?_⟩
  intro A h
  have t := push_formula (Finset.Subset.refl s) (h.1.mono h.sub) d
  have w : gap s (push s d) s=0 := by simp [gap_eq,total,push,strip,p.empty]
  rw [← p.eq _ (Finset.Subset.refl _),w,add_zero] at t
  have z : u A=push s d A := by
    apply same_total
    intro B sub
    have bs : B ⊂ s := ⟨sub.trans h.sub,fun k => h.2.2 (k.trans sub)⟩
    have eq := g.deletion bs
    have an := h.opp.1.mono (show s\A ⊆ s\B from sdiff_subset_sdiff (Finset.Subset.refl _) sub)
    have e := push_formula (show s\B ⊆ s from sdiff_subset) an d
    rw [← p.eq _ sdiff_subset,gap_eq,Finset.sdiff_sdiff_eq_self bs.1] at e
    omega
  have i := (Finset.ssubset_iff_subset_ne.mp h.2).2
  have j := (Finset.ssubset_iff_subset_ne.mp h.opp.2).2
  rw [z,push,strip,if_neg i,strip,if_neg j]
end
end Splits
end
-- Layout
section
open Finset FirstCut GainChain
namespace Splits
noncomputable section
variable {α ι : Type} [DecidableEq α]
variable {s t a b : Finset α} {W u : Lengths α} {I : Finset ι}
    {C : ι → Finset α} {w : ι → ℕ}
variable {d : Lengths α}
theorem root_sum (s : Finset α) (d : Lengths α) (a : Finset α) :
    root s d a=∑ B ∈ s.powerset, if Disjoint a B then 0 else d B := by
  refine sum_subset (filter_subset _ _) ?_
  intro B hB n
  have z : d B=0 := by
    by_contra h
    exact n (mem_filter.mpr ⟨hB,Nat.pos_of_ne_zero h⟩)
  simp [z]
theorem root_plus (s : Finset α) (d : Lengths α) (a : Finset α) :
    root s d a+gap s d a=total s d := by
  rw [root_sum,gap,total,← sum_add_distrib]
  refine sum_congr rfl fun B _ => ?_
  split <;> simp
theorem Layout.down (p : Layout s W d) (st : t ⊆ s)
    (rule : ∀ B ⊆ s, 0< d B → B ⊆ t ∨ t ⊆ B ∨ Disjoint t B) : Layout t W d := by
  refine ⟨p.toGrove.down st,?_⟩
  intro A ha
  rw [p.eq _ (ha.trans st)]
  symm
  refine sum_subset (powerset_mono.mpr st) ?_
  intro B hB m
  by_cases z : 0< d B
  · rcases rule B (mem_powerset.mp hB) z with i|i|i
    · exact (m (mem_powerset.mpr i)).elim
    · exact if_pos (.inr (ha.trans i))
    · exact if_pos (.inl (i.mono_left ha))
  · have h : d B=0 := by omega
    simp [h]
theorem Layout.below (p : Layout s W d) (st : t ⊆ s) (wt : 0< d t) : Layout t W d := by
  apply p.down st
  intro B hB x
  exact (p.nest B hB x t st wt).imp_right (Or.imp_right (fun v => v.symm))
theorem Layout.on_arms (p : Layout s W d) {B : Finset (Finset α)}
    (sub : B ⊆ arms s d) : Layout (gather B) W d := by
  apply p.down (gather_sub sub)
  intro A sub' z
  by_cases n : Disjoint A (gather B)
  · exact .inr (.inr n.symm)
  · exact .inl ((p.toGrove.gather_eq sub z sub').mpr n)
theorem Layout.apart (p : Layout s W d) (e : s=a∪b) (k : Apart a b d) :
    Layout a W d ∧ Layout b W d := by
  subst s
  constructor
  · apply p.down subset_union_left
    intro A hA x
    rcases k.2 _ hA x with q|q
    · exact .inl q
    · exact .inr (.inr (k.1.mono_right q))
  · apply p.down subset_union_right
    intro A hA x
    rcases k.2 _ hA x with q|q
    · exact .inr (.inr (k.1.symm.mono_right q))
    · exact .inl q
theorem plain_trim (s : Finset α) (d : Lengths α) (sub : a ⊆ s) :
    plain s (strip s d) a=plain s d a := by
  refine sum_congr rfl fun A hA => ?_
  by_cases k : A=s
  · simp [k,sub]
  simp [strip,k]
theorem Layout.trim (p : Layout s W d) (two : 2 ≤ s.card) : Layout s W (strip s d) :=
  ⟨p.toGrove.branching two,fun _ ha => (p.eq _ ha).trans (plain_trim _ _ ha).symm⟩
theorem Layout.congr (p : Layout s W u) (q : ∀ A ⊆ s,u A=d A) : Layout s W d := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [← q _ (empty_subset _),p.empty]
  · exact fun x hx => by rw [← q _ (singleton_subset_iff.mpr hx)];exact p.tips x hx
  · intro A hA
    rw [← q _ hA]
    intro x B hB
    rw [← q _ hB]
    exact p.nest _ hA x _ hB
  · intro A hA
    rw [p.eq _ hA]
    refine sum_congr rfl fun B hb => ?_
    rw [q _ (mem_powerset.mp hb)]
theorem Layout.gap (p : Layout s W d) (sub : a ⊆ s) : W a ≤ root s d a := by
  rw [p.eq _ sub,root_sum]
  refine sum_le_sum fun B _ => ?_
  by_cases c : Disjoint a B <;> simp [c]
  split <;> omega
theorem Layout.through (p : Layout s W d) (sub : a ⊆ s)
    (hit : ∀ B ∈ arms s d, ¬a ⊆ B) : W a=root s d a := by
  rw [p.eq _ sub,root_sum]
  refine sum_congr rfl fun B hB => ?_
  by_cases z : 0< d B
  · obtain ⟨b,hb,bt⟩ := above (mem_powerset.mp hB) z
    have k : ¬a ⊆ B := fun x => hit b hb (x.trans bt)
    simp [k]
  · have k : d B=0 := by omega
    simp [k]
theorem Layout.large (p : Layout s W d) (sub : a ⊆ s)
    (hit : ∀ B ∈ arms s d, B.card< a.card) : W a=root s d a :=
  p.through sub fun _ hB z => (hit _ hB).not_ge (card_le_card z)
theorem Layout.full (p : Layout s W d) (z : d s=0) : W s=root s d s := by
  refine p.through (Finset.Subset.refl _) fun b hb sb => ?_
  have e := arm_pos hb
  rw [Finset.Subset.antisymm (arm_sub hb) sb,z] at e
  omega
theorem Layout.cross (p : Layout s W d) (eq : s=a∪b) (k : Apart a b d)
    {x y : Finset α} (ax : x ⊆ a) (by' : y ⊆ b) (nx : x.Nonempty) (ny : y.Nonempty) :
    W (x∪y)=root a d x+root b d y := by
  subst s
  rw [← k.add p.empty ax by']
  apply p.through (union_subset_union ax by')
  intro B hB sub
  obtain ⟨i,hi⟩ := nx
  obtain ⟨j,hj⟩ := ny
  rcases k.2 _ (arm_sub hB) (arm_pos hB) with z|z
  · exact disjoint_left.mp k.1 (z (sub (mem_union_right _ hj))) (by' hj)
  · exact disjoint_left.mp k.1 (ax hi) (z (sub (mem_union_left _ hi)))
end
end Splits
end
-- GlobalProduct
section
open Finset Polynomial RootBranch
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s t a b : Finset α} {W u v d : Lengths α}
def correction (s : Finset α) (W d : Lengths α) := F s d-gen s W
theorem Layout.zero (p : Layout s W d) : W ∅=0 := by
  rw [p.eq _ (empty_subset _),plain_empty]
theorem Layout.add (p : Layout s W d) (eq : s=a∪b) (c : Apart a b d) :
    correction s W d=correction a W d+correction b W d := by
  subst s
  let f (A : Finset α) (B : Finset α) :=
    term (root A d B) B.card-term (W B) B.card
  have z (A : Finset α) : f A ∅=0 := by simp [f,p.zero,root_empty]
  have diff (A : Finset α) : correction A W d=∑ B ∈ A.powerset,f A B := by
    rw [correction,F,gen,gen,← sum_sub_distrib]
  have h (x : Finset α) (hx : x ⊆ a) (y : Finset α) (hy : y ⊆ b) :
      f (a∪b) (x∪y)=(if y=∅ then f a x else 0)+(if x=∅ then f b y else 0) := by
    rcases x.eq_empty_or_nonempty with k|nx
    · rw [k,empty_union,z,if_pos rfl,ite_self,zero_add]
      have t := c.add p.empty (empty_subset _) hy
      rw [empty_union,root_empty,zero_add] at t
      simp [f,t]
    rcases y.eq_empty_or_nonempty with k|ny
    · rw [k,union_empty,z,if_pos rfl,ite_self,add_zero]
      have t := c.add p.empty hx (empty_subset _)
      rw [union_empty,root_empty,add_zero] at t
      simp [f,t]
    simp only [f,c.add p.empty hx hy,p.cross rfl c hx hy nx ny,sub_self,if_neg nx.ne_empty,
      if_neg ny.ne_empty,add_zero]
  rw [diff,diff,diff,sum_pairs c.1]
  trans ∑ x ∈ a.powerset, ∑ y ∈ b.powerset,
    ((if y=∅ then f a x else 0)+(if x=∅ then f b y else 0))
  · exact sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
      h _ (mem_powerset.mp hx) _ (mem_powerset.mp hy)
  simp_rw [sum_add_distrib]
  congr 1
  · simp
  · rw [sum_comm];simp
theorem Layout.corrections (p : Layout s W d) {B : Finset (Finset α)}
    (sub : B ⊆ arms s d) : correction (gather B) W d=∑ a ∈ B,correction a W d := by
  induction B using Finset.induction_on with
  | empty => simp [correction,gather,gen,term,p.zero]
  | @insert a B n ih =>
    have l : B ⊆ arms s d := (subset_insert a B).trans sub
    rw [(p.on_arms sub).add (a:=a) (b:=gather B) biUnion_insert (p.toGrove.peel sub n),
      ih l,sum_insert n]
theorem Layout.aggregate (p : Layout s W d) :
    F s d=gen s W+∑ a ∈ arms s d,correction a W d := by
  rw [← p.corrections (Finset.Subset.refl _),p.toGrove.union_arms,correction]
  ring
theorem Layout.two (p : Layout s W d) (eq : s=a∪b) (c : Apart a b d) :
    gen s W = gen a W + gen b W - 1 + (F a d-1)*(F b d-1) := by
  have x := p.add eq c
  have t : F s d=F a d*F b d := by rw [eq,c.F_mul p.empty]
  unfold correction at x
  rw [t] at x
  linear_combination -x
def Bound (s : Finset α) (d : Lengths α) (m : ℕ) := ∀ a ∈ arms s d, a.card ≤ m
theorem Layout.short (p : Layout s W d) {m : ℕ} (size : Bound s d m) :
    (F s d-gen s W).natDegree ≤ m := by
  apply gen_short
  exact fun A hA z => (p.large hA fun B hB => (size B hB).trans_lt z).symm
theorem vanish {A H : P} (dv : A ∣ H) (deg : H.natDegree ≤ A.natDegree)
    (norm : A.eval 1=1) (zero : H.eval 1=0) : H=0 := by
  obtain ⟨B,rfl⟩ := dv
  rw [eval_mul,norm,one_mul] at zero
  by_cases z : B=0
  · rw [z,mul_zero]
  have n : A≠0 := by rintro rfl;simp at norm
  rw [natDegree_mul n z] at deg
  have e := eq_C_of_natDegree_eq_zero (p:=B) (by omega)
  rw [e,eval_C] at zero
  rw [e,zero,map_zero,mul_zero]
theorem common_factor {t : Finset β} {V r : Lengths β} (p : Layout s W d)
    (q : Layout t V r) {m : ℕ} (sm : Bound s d m) (tm : Bound t r m)
    (eq : gen s W=gen t V) (A : P) (size : m ≤ A.natDegree)
    (one : A.eval 1=1) (l : A ∣ F s d) (j : A ∣ F t r) : F s d=F t r := by
  apply sub_eq_zero.mp
  refine vanish (dvd_sub l j) ?_ one ?_
  · have h := p.short sm
    rw [eq] at h
    rw [show F s d-F t r=(F s d-gen t V)-(F t r-gen t V) by ring]
    exact (natDegree_sub_le _ _).trans (max_le (h.trans size) ((q.short tm).trans size))
  · rw [eval_sub,(F_normal _ _).value,(F_normal _ _).value,sub_self]
end
end Splits
end
-- BalancedProduct
section
open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}
open Polynomial RootBranch
variable {c : Finset β}
theorem Good.half_card (p : Good s W u) (x : Balanced s u a) :
    (s\a).card=a.card := by
  have h := (p.bisect x).2
  have r := x.2
  omega
theorem Good.half_ne (p : Good s W u) (x : Balanced s u a) : a≠s\a := by
  obtain ⟨i,hi⟩ := (p.proper x.1).1
  intro t
  have k : i ∈ s\a := by rw [← t];exact hi
  exact (mem_sdiff.mp k).2 hi
theorem Good.halves {R : Type} [AddCommMonoid R] (p : Good s W u) (x : Balanced s u a)
    (f : Finset α → R) (fz : ∀ B ⊆ s,u B=0 → f B=0) :
    (∑ A ∈ s.powersetCard a.card, f A)=f a+f (s\a) := by
  have hs : {a,s\a} ⊆ s.powersetCard a.card := by
    intro b hb
    rcases mem_insert.mp hb with i|i
    · rw [i];exact mem_powersetCard.mpr ⟨(p.proper x.1).sub,rfl⟩
    · rw [mem_singleton.mp i];exact mem_powersetCard.mpr ⟨sdiff_subset,p.half_card x⟩
  rw [← sum_pair (p.half_ne x)]
  symm
  refine sum_subset hs ?_
  intro b hb z
  obtain ⟨sub,k⟩ := mem_powersetCard.mp hb
  refine fz b sub ?_
  by_contra n
  have y : Balanced s u b := ⟨Nat.pos_of_ne_zero n,by rw [k,x.2]⟩
  exact z (by simpa using p.unique_half x y)
theorem Good.edge_length (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (x : Balanced s u a) (y : Balanced t v c) : u a=v c := by
  have r := p.proper x.1
  have m := p.mass_eq q n same _ (card_pos.mpr r.1) r.lt.le
  have eq : a.card=c.card := by have := x.2;have := y.2;omega
  rw [p.halves x u (fun _ _ z => z),eq,q.halves y v (fun _ _ z => z),
      p.complement r.sub,q.complement (q.proper y.1).sub] at m
  omega
theorem Good.edge_law (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (x : Balanced s u a) (y : Balanced t v c) :
    nu a W+nu (s\a) W=nu c V+nu (t\c) V := by
  funext f
  have r := p.proper x.1
  have z := congrFun (p.transfer q n same _ (card_pos.mpr r.1) r.lt.le) f
  have eq : a.card=c.card := by have := x.2;have := y.2;omega
  unfold mix at z
  rw [p.halves x _ (fun _ _ h => by simp [h]),eq,q.halves y _ (fun _ _ h => by simp [h]),
      p.complement r.sub,q.complement (q.proper y.1).sub,← p.edge_length q n same x y,
      ← mul_add,← mul_add] at z
  exact mul_left_cancel₀ (show (u a:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr x.1.ne') z
theorem Good.edge_layout (g : Good s W u) (n : 2< s.card) (m : Balanced s u a) :
    Layout a W u ∧ Layout (s\a) W (strip (s\a) u) := by
  have p := g.layout (g.balanced_root n m)
  obtain ⟨x,y⟩ := p.apart (union_sdiff_of_subset (g.proper m.1).sub).symm (g.apart_half n m)
  exact ⟨x.congr (fun _ h => facing_left m h),y.congr (fun _ h => g.facing_right m h)⟩
def halfProd (s : Finset α) (u : Lengths α) (a : Finset α) :=
  (child a u-1)*(child (s\a) u-1)
theorem Good.edge_gen (g : Good s W u) (n : 2< s.card) (m : Balanced s u a) :
    gen s W=gen a W+gen (s\a) W-1+Z (u a)*halfProd s u a := by
  have p := g.layout (g.balanced_root n m)
  have eq := p.two (union_sdiff_of_subset (g.proper m.1).sub).symm (g.apart_half n m)
  rw [F_congr (s:=a) (fun _ ha => facing_left m ha),
      F_congr (s:=s\a) (fun _ ha => g.facing_right m ha),F_stem _ _ m.1,stem,RootBranch.edge,
      Nat.sub_add_cancel m.1] at eq
  rw [eq]
  unfold halfProd Z child
  ring
theorem Good.edge_product (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (k : 2< s.card) (x : Balanced s u a) (y : Balanced t v c) :
    halfProd s u a=halfProd t v c := by
  have eq : a.card=c.card := by have := x.2;have := y.2;omega
  have z := gen_eq n same
  have b := gen_pair _ rfl (p.half_card x) eq.symm ((q.half_card y).trans eq.symm)
    (p.edge_law q n same x y)
  rw [p.edge_gen k x,q.edge_gen (k.trans_eq n) y,b,p.edge_length q n same x y] at z
  exact mul_left_cancel₀ (Z_ne _) (add_left_cancel z)
theorem Good.edge_finish [Nonempty β] (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (k : 2< s.card) (x : Balanced s u a) (y : Balanced t v c)
    (sum : child a u+child (s\a) u=child c v+child (t\c) v) : Same s u t v :=
  edge_sum_product p q k (k.trans_eq n) x y (p.edge_length q n same x y) sum
    (p.edge_product q n same k x y)
end
end Splits
end
-- HalfMark
section
open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}
open DepthCut
def invDiff (e : ℕ) (f : ℕ → ℝ) : ℕ → ℝ
  | n => if 0< e ∧ e ≤ n then invDiff e f (n-e)+f (n-e) else 0
termination_by n => n
decreasing_by omega
theorem invert (e : ℕ) (h : 0< e) (f : ℕ → ℝ) (d : ℕ) :
    invDiff e f (e+d)-invDiff e f d=f d := by
  rw [invDiff,if_pos ⟨h,Nat.le_add_right _ _⟩,Nat.add_sub_cancel_left]
  ring
def depthCount (a : Finset α) (u : Lengths α) (f : ℕ → ℝ) :=
  ∑ i ∈ a,f (root a (strip a u) {i})
def invTest (e : ℕ) (f : ℕ → ℝ) (r : ℝ) := invDiff e f ⌊r⌋₊
theorem Good.across (p : Good s W u) (n : 2< s.card) (x : Balanced s u a) {i : α}
    (hi : i ∈ a) :
    W (insert i (s\a))=u a+root a (strip a u) {i}+W (s\a) := by
  have h := p.layout (p.balanced_root n x)
  have q := p.apart_half n x
  have sa := (p.proper x.1).sub
  have z := h.cross (union_sdiff_of_subset sa).symm q (singleton_subset_iff.mpr hi)
    (Finset.Subset.refl _) (singleton_nonempty i) (p.proper x.1).opp.1
  have y := (p.edge_layout n x).2.full (by simp [strip])
  rw [singleton_union,root_congr (s:=a) (fun _ k => facing_left x k),
      root_congr (s:=s\a) (fun _ k => p.facing_right x k),← y,
      root_stem x.1 (singleton_subset_iff.mpr hi) (singleton_nonempty i)] at z
  exact z
theorem Good.mark_half (p : Good s W u) (n : 2< s.card) (x : Balanced s u a)
    (f : ℕ → ℝ) :
    branch s (s\a) (val W) (u a) (invTest (u a) f) = depthCount a u f := by
  unfold branch depthCount
  rw [Finset.sdiff_sdiff_eq_self (p.proper x.1).sub]
  refine sum_congr rfl fun i hi => ?_
  let d := root a (strip a u) {i}
  have h : val W (insert i (s\a))-val W (s\a) = ((u a+d:ℕ):ℝ) := by
    rw [val,val,p.across n x hi,Nat.cast_add,add_sub_cancel_right]
  rw [h,show ((u a+d:ℕ):ℝ)-(u a:ℝ)=(d:ℝ) by rw [Nat.cast_add,add_sub_cancel_left]]
  simp only [invTest,Nat.floor_natCast]
  exact invert _ x.1 _ _
theorem Good.split_mark (p : Good s W u) (n : 2< s.card) (x : Balanced s u a)
    (f : ℕ → ℝ) (g : Record → ℝ) :
    selected s (val W) (cuts s u) id (val u) a.card
      (invTest (u a) f) (fun _ => g) =
      (a.card.factorial:ℝ) * (depthCount a u f * nu (s\a) W g +
          depthCount (s\a) u f * nu a W g) := by
  unfold selected
  rw [p.halves x _ ?_]
  · have z := p.mark_half n (p.bisect x) f
    simp only [p.complement (p.proper x.1).sub,Finset.sdiff_sdiff_eq_self (p.proper x.1).sub] at z
    rw [p.bound (p.proper x.1).sub,p.bound sdiff_subset,p.complement (p.proper x.1).sub,
      p.mark_half n x f,z,integrate,integrate,p.half_card x]
    ring
  · intro B hb z
    rw [p.bound hb,z]
    simp [branch]
variable {c : Finset β}
theorem Good.cross_observed (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (k : 2< s.card) (x : Balanced s u a) (y : Balanced t v c)
    (f : ℕ → ℝ) (g : Record → ℝ) :
    depthCount a u f * nu (s\a) W g + depthCount (s\a) u f * nu a W g =
      depthCount c v f * nu (t\c) V g + depthCount (t\c) v f * nu c V g := by
  have k' := k.trans_eq n
  have j := x.2
  have i := y.2
  have r : a.card=c.card := by omega
  have e := p.edge_length q n same x y
  have z : selected s (val W) (cuts s u) id (val u) a.card=
      selected t (val V) (cuts t v) id (val v) a.card :=
    DepthCut.transfer p.fit q.fit p.lam q.lam n ((same_nu n).mpr same) _
      (card_pos.mpr (p.proper x.1).1) (by omega)
  have h := p.split_mark k x f g
  rw [z,r] at h
  rw [e,q.split_mark k' y f g] at h
  exact (mul_left_cancel₀ (fact_ne _) h).symm
end
end Splits
end
section
open Finset Polynomial RootBranch
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s t a b : Finset α} {W u v d : Lengths α}
section
-- Rows
def row (A : P) (k : ℕ) : K := ((A.comp (X+1)).coeff k).comp (X-1)
theorem row_add (A B : P) (k : ℕ) : row (A+B) k=row A k+row B k := by
  simp [row,add_comp,coeff_add]
theorem row_sub (A B : P) (k : ℕ) : row (A-B) k=row A k-row B k := by
  simp [row,sub_comp,coeff_sub]
omit [DecidableEq α] in
theorem gen_coeff (s : Finset α) (W : Lengths α) (k : ℕ) :
    ((gen s W).comp (X+1)).coeff k=∑ a ∈ s.powersetCard k, ((1:K)+X)^(W a) := by
  rw [gen,Polynomial.sum_comp,finsetSum_coeff,powersetCard_eq_filter,sum_filter]
  refine sum_congr rfl fun A _ => ?_
  rw [term,Z,mul_comp,C_comp,pow_comp,sub_comp,X_comp,one_comp,add_sub_cancel_right,
    coeff_C_mul_X_pow]
  simp [eq_comm]
omit [DecidableEq α] in
theorem row_gen (s : Finset α) (W : Lengths α) (k : ℕ) :
    row (gen s W) k=∑ a ∈ s.powersetCard k, X^(W a) := by
  rw [row,gen_coeff,Polynomial.sum_comp]
  simp [pow_comp,add_comp]
omit [DecidableEq α] in
theorem row_singletons (s : Finset α) (W : Lengths α) :
    row (gen s W) 1=∑ i ∈ s,X^(W {i}) := by
  rw [row_gen,powersetCard_one,sum_map]
  rfl
def profile (s : Finset α) (d : Lengths α) : K :=
  ∑ i ∈ s,X^(root s d {i})
theorem row_F (s : Finset α) (d : Lengths α) : row (F s d) 1=profile s d := row_singletons _ _
theorem row_F0 (s : Finset α) (d : Lengths α) : row (F s d) 0=1 := by
  simp [F,row_gen,root_empty]
theorem row_prod2 (A B : P) (x : row A 0=0) (y : row B 0=0) :
    row (A*B) 2=row A 1*row B 1 := by
  unfold row at *
  rw [mul_comp,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (A.comp (X+1)).coeff i*(B.comp (X+1)).coeff j)]
  simp [sum_range_succ,add_comp,mul_comp,x,y]
theorem row_one_zero : row 1 0=1 := by simp [row]
theorem row_one_one : row 1 1=0 := by simp [row,coeff_one]
theorem row_nonempty2 {b : Finset β} {v : Lengths β} :
    row ((F a u-1)*(F b v-1)) 2=profile a u*profile b v := by
  rw [row_prod2 _ _ (by simp [row_sub,row_F0,row_one_zero])
    (by simp [row_sub,row_F0,row_one_zero])]
  simp [row_sub,row_F,row_one_one]
def count {ι : Type} (s : Finset ι) (h : ι → ℕ) (w : ℕ) : ℕ :=
  (s.filter fun i => h i=w).card
theorem histogram {ι : Type} (s : Finset ι) (f : ι → ℕ) (k : ℕ) :
    (∑ i ∈ s,(X:K)^(f i)).coeff k=(count s f k:ℚ) := by
  rw [finsetSum_coeff,count]
  simp only [coeff_X_pow,eq_comm (a:=k),← sum_filter,sum_const,nsmul_eq_mul,mul_one]
theorem equal_probes {ι κ : Type} {r : Finset ι} {q : Finset κ}
    {m : ι → ℕ} {l : κ → ℕ} (e : (∑ i ∈ r,(X:K)^(m i))=∑ j ∈ q,(X:K)^(l j))
    (f : ℕ → ℝ) : (∑ i ∈ r, f (m i))=∑ j ∈ q, f (l j) := by
  classical
  let S := r.image m ∪ q.image l
  have a : Set.MapsTo m (↑r) (↑S) :=
    fun _ h => mem_union_left _ (mem_image_of_mem _ h)
  have b : Set.MapsTo l (↑q) (↑S) :=
    fun _ h => mem_union_right _ (mem_image_of_mem _ h)
  rw [← sum_fiberwise_of_maps_to a,← sum_fiberwise_of_maps_to b]
  refine sum_congr rfl fun k _ => ?_
  have z := congrArg (fun t : K => t.coeff k) e
  rw [histogram,histogram] at z
  have c : count r m k=count q l k := Nat.cast_injective (R:=ℚ) z
  trans (count r m k:ℝ)*f k
  · rw [count,← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  · rw [c,count,← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun j hj => ?_
    rw [(mem_filter.mp hj).2]
end
end
end Splits
end
-- BalancedDepth
section
open Polynomial
namespace BalancedDepth
noncomputable section
variable {R : Type} [CommRing R] [IsDomain R]
theorem pair (A B A' B' : R) (s : A+B=A'+B') (p : A*B=A'*B') :
    A=A' ∧ B=B' ∨ A=B' ∧ B=A' := by
  have h : (A-A')*(A-B')=0 := by
    calc
      _ = A*A - A*(A'+B') + A'*B' := by ring
      _ = 0 := by rw [← s,← p]; ring
  rcases mul_eq_zero.mp h with a|b
  · rw [sub_eq_zero.mp a] at s
    exact Or.inl ⟨sub_eq_zero.mp a,add_left_cancel s⟩
  · rw [sub_eq_zero.mp b, add_comm A' B'] at s
    exact Or.inr ⟨sub_eq_zero.mp b,add_left_cancel s⟩
theorem same_profile (A A' B' : R) (s : A+A=A'+B') (p : A*A=A'*B') :
    A=A' ∧ A=B' := by
  rcases pair _ _ _ _ s p with h | h
  · exact h
  · exact And.symm h
theorem recover_half (A B V W V' W' : R) (ab : A ≠ B)
    (s : V+W = V'+W') (q : A*W+B*V=A*W'+B*V') :
    V=V' ∧ W=W' := by
  have h : (A-B)*(W-W')=0 := by
    calc
      _ = (A*W+B*V)-(A*W'+B*V') - B*((V+W)-(V'+W')) := by ring
      _ = 0 := by rw [s,q]; ring
  have w := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ab))
  rw [w] at s
  exact ⟨add_right_cancel s,w⟩
theorem tail_cancel (P F G : R[X]) (H : ℕ) (big : H< P.natDegree)
    (obs : ∀ i, H < i → (P*F).coeff i = (P*G).coeff i) : F=G := by
  by_contra ne
  have pn : P ≠ 0 := by
    intro z
    rw [z,natDegree_zero] at big
    omega
  have fn := sub_ne_zero.mpr ne
  have pf := mul_ne_zero pn fn
  have gt : H < (P*(F-G)).natDegree := by
    rw [natDegree_mul pn fn]
    omega
  apply leadingCoeff_ne_zero.mpr pf
  rw [leadingCoeff]
  generalize eh : (P*(F-G)).natDegree = j at *
  rw [mul_sub,coeff_sub,obs j gt,sub_self]
end
end BalancedDepth
end
section
open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}
open RootBranch Polynomial
variable {c : Finset β}
section
-- HalfProfiles
def D (a : Finset α) (u : Lengths α) := profile a (strip a u)
theorem D_count (a : Finset α) (u : Lengths α) (k : ℕ) :
    depthCount a u (fun j => if j=k then 1 else 0) = ((D a u).coeff k:ℝ) := by
  rw [D,profile,histogram]
  simp [depthCount,count]
theorem D_law {b : Finset β} (h : D a u=D b v) (f : ℕ → ℝ) :
    depthCount a u f=depthCount b v f := equal_probes h f
theorem Good.depth_sum (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (k : 2< s.card) (x : Balanced s u a) (y : Balanced t v c) :
    D a u+D (s\a) u=D c v+D (t\c) v := by
  apply Polynomial.ext
  intro j
  have h := p.cross_observed q n same k x y (fun i => if i=j then 1 else 0) (fun _ => 1)
  simp only [nu_mass,mul_one,D_count] at h
  rw [coeff_add,coeff_add]
  exact_mod_cast h
theorem Good.depth_product (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (k : 2< s.card) (x : Balanced s u a) (y : Balanced t v c) :
    D a u*D (s\a) u=D c v*D (t\c) v := by
  have h := congrArg (fun A => row A 2) (p.edge_product q n same k x y)
  simpa only [halfProd,child,row_nonempty2,D] using h
theorem Good.match_depths (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (k : 2< s.card) (x : Balanced s u a) :
    ∃ c, Balanced t v c ∧ D a u=D c v ∧ D (s\a) u=D (t\c) v := by
  obtain ⟨b,y⟩ := p.edge q n same x
  rcases BalancedDepth.pair _ _ _ _ (p.depth_sum q n same k x y)
    (p.depth_product q n same k x y) with h|h
  · exact ⟨b,y,h⟩
  · refine ⟨t\b,q.bisect y,h.1,?_⟩
    rw [Finset.sdiff_sdiff_eq_self (q.proper y.1).sub]
    exact h.2
theorem Good.match_records (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (k : 2< s.card) (x : Balanced s u a) (y : Balanced t v c)
    (dx : D a u=D c v) (dy : D (s\a) u=D (t\c) v) (ne : D a u≠D (s\a) u) :
    nu a W=nu c V ∧ nu (s\a) W=nu (t\c) V := by
  obtain ⟨j,hj⟩ : ∃ j,(D a u).coeff j ≠ (D (s\a) u).coeff j := by
    by_contra! z
    exact ne (Polynomial.ext z)
  have h : ((D a u).coeff j:ℝ) ≠ ((D (s\a) u).coeff j:ℝ) :=
    fun e => hj (Rat.cast_injective e)
  have e (g : Record → ℝ) : nu a W g=nu c V g ∧ nu (s\a) W g=nu (t\c) V g := by
    have f := p.cross_observed q n same k x y (fun i => if i=j then 1 else 0) g
    simp only [D_count,← dx,← dy] at f
    exact BalancedDepth.recover_half _ _ _ _ _ _ h (congrFun (p.edge_law q n same x y) g) f
  exact ⟨funext fun g => (e g).1,funext fun g => (e g).2⟩
end
end
end Splits
end
-- Translate
section
open Finset
namespace Translate
noncomputable section
variable {α : Type}
def Highest (a : Finset α) (r : α → ℕ) (M : ℕ) :=
  (∀ i ∈ a, r i≤ M) ∧ ∃ i ∈ a, r i=M
def mult (a : Finset α) (r : α → ℕ) (M : ℕ) : ℝ :=
  ((a.filter (fun i => r i=M)).card:ℝ)
def inverse (a : Finset α) (r : α → ℕ) (M : ℕ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  if M≤ j then
    (f (j-M) - ∑ i ∈ a, if M ≤ j ∧ r i< M then
      inverse a r M f (j-M+r i) else 0) / mult a r M
  else 0
termination_by j
decreasing_by omega
variable {a : Finset α} {r : α → ℕ} {M : ℕ}
theorem mult_pos (p : Highest a r M) : 0< mult a r M := by
  obtain ⟨i,hi,m⟩ := p.2
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,m⟩⟩)
theorem low (a : Finset α) (r : α → ℕ) (M : ℕ) (f : ℕ → ℝ) {j : ℕ} (hj : j< M) :
    inverse a r M f j=0 := by
  rw [inverse,if_neg hj.not_ge]
theorem recover (p : Highest a r M) (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ a,inverse a r M f (k+r i)=f k := by
  let g := inverse a r M f
  have eq : g (k+M)=(f k-∑ i ∈ a, if r i< M then g (k+r i) else 0)/mult a r M := by
    have h : M≤ k+M := Nat.le_add_left _ _
    unfold g
    conv => lhs; rw [inverse]
    simp [h]
  have z : (∑ i ∈ a, if r i=M then g (k+M) else 0)=mult a r M*g (k+M) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mult]
  change ∑ i ∈ a,g (k+r i)=f k
  calc
    _ = ∑ i ∈ a, ((if r i=M then g (k+M) else 0)+(if r i< M then g (k+r i) else 0)) := by
      refine sum_congr rfl fun i hi => ?_
      rcases (p.1 _ hi).eq_or_lt with h|h
      · simp [h]
      · simp [h,h.ne]
    _ = _ := by
      rw [sum_add_distrib,z,eq,mul_div_cancel₀ _ (mult_pos p).ne']
      ring
end
end Translate
end
-- HalfJoin
section
open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}
open Translate
variable {e M : ℕ}
def value (a : Finset α) (u : Lengths α) := root a (strip a u)
def depths (a : Finset α) (u : Lengths α) := fun i => value a u {i}
structure Join (a b : Finset α) (W u : Lengths α) (e : ℕ) : Prop where
  apart : Disjoint a b
  left : Layout a W (strip a u)
  right : Layout b W (strip b u)
  full : ∀ x ⊆ a, ∀ y ⊆ b, x.Nonempty → y.Nonempty →
    W (x∪y)=value a u x+e+value b u y
theorem Join.flip (j : Join a b W u e) : Join b a W u e := by
  refine ⟨j.apart.symm,j.right,j.left,?_⟩
  intro y hy x hx ny nx
  rw [union_comm,j.full _ hx _ hy nx ny]
  omega
theorem Good.join (g : Good s W u) (n : 2< s.card) (m : Balanced s u a) :
    Join a (s\a) W u (u a) := by
  have sn := m.2
  obtain ⟨p,q⟩ := g.edge_layout n m
  refine ⟨disjoint_sdiff_self_right,p.trim (by omega),q,?_⟩
  intro x hx y hy nx ny
  have eq := (g.layout (g.balanced_root n m)).cross
    (union_sdiff_of_subset (g.proper m.1).sub).symm (g.apart_half n m) hx hy nx ny
  rw [root_congr (s:=a) (fun _ k => facing_left m k),
    root_congr (s:=s\a) (fun _ k => g.facing_right m k),root_stem m.1 hx nx] at eq
  rw [eq,value,value,add_comm (u a)]
theorem rooted_insert (s : Finset α) (d : Lengths α) (A : Finset α) (i : α) :
    root s d (insert i A) ≤ root s d A+root s d {i} := by
  unfold root
  rw [← sum_add_distrib]
  refine sum_le_sum fun B _ => ?_
  by_cases hi : i∈B <;> by_cases ha : Disjoint A B <;>
    simp [Finset.disjoint_insert_left,hi,ha]
theorem Join.increase (j : Join a b W u e) {x y : Finset α}
    (hx : x ⊆ a) (hy : y ⊆ b) (nx : x.Nonempty) (ny : y.Nonempty)
    {i : α} (hi : i ∈ a) : W (insert i (x∪y)) ≤ W (x∪y) + depths a u i := by
  have u0 := rooted_insert a (strip a u) x i
  rw [← insert_union,j.full _ (insert_subset hi hx) _ hy (insert_nonempty _ _) ny,
    j.full _ hx _ hy nx ny]
  unfold depths value
  omega
theorem Join.enter (j : Join a b W u e) {x : Finset α}
    (hx : x ⊆ a) (nx : x.Nonempty) {i : α} (hi : i ∈ b) :
    W (insert i x)=value a u x+e+depths b u i := by
  rw [← union_singleton,j.full _ hx _ (singleton_subset_iff.mpr hi) nx (singleton_nonempty _)]
  rfl
theorem depths_bound {c : Finset β} (same : D a u=D c v)
    (x : Highest a (depths a u) M) : ∀ i ∈ c, depths c v i ≤ M := by
  intro i hi
  by_contra l
  let f (j : ℕ) : ℝ := if M< j then 1 else 0
  have z := D_law same f
  have q : depthCount a u f=0 := by
    refine sum_eq_zero fun t ht => ?_
    exact if_neg (not_lt_of_ge (x.1 t ht))
  have k : 0< depthCount c v f := by
    refine sum_pos' ?_ ⟨i,hi,?_⟩
    · intro t _
      unfold f;split <;> simp
    · exact (show (0:ℝ)< f (depths c v i) by unfold f;rw [if_pos (lt_of_not_ge l)];exact zero_lt_one)
  rw [← z,q] at k
  exact k.false
abbrev Query := ℕ → ℕ → ℝ
abbrev Triple := ℕ → ℕ → ℕ → ℝ
def High (M : ℕ) (h : Triple) :=
  (∀ w z, h 0 w z=0) ∧ ∀ k w z, z≤ w+M → h k w z=0
def Reads (a : Finset α) (u : Lengths α) (e : ℕ) (h : Triple) (f : Query) :=
  ∀ k, 0< k → ∀ w q, w≤ q → (∑ i ∈ a,h k w (q+e+depths a u i))=f k q
theorem Reads.other {c : Finset β} {f : Query} {h : Triple}
    (r : Reads a u e h f) (same : D a u=D c v) : Reads c v e h f := by
  intro k hk w q l
  exact (D_law same (fun d => h k w (q+e+d))).symm.trans (r k hk w q l)
theorem inverse_test (x : Highest a (depths a u) M) (he : 0< e) (f : Query) :
    ∃ h, High M h ∧ Reads a u e h f := by
  let h : Triple := fun k w z =>
    if 0< k ∧ w+e≤ z then
      inverse a (depths a u) M (fun r => f k (w+r)) (z-(w+e)) else 0
  refine ⟨h,⟨fun w z => by simp [h],?_⟩,?_⟩
  · intro k w z hz
    unfold h;split
    · exact low _ _ _ _ (by omega)
    · rfl
  · intro k hk w q l
    have eq := recover x (fun r => f k (w+r)) (q-w)
    rw [Nat.add_sub_of_le l] at eq
    refine Eq.trans ?_ eq
    refine sum_congr rfl fun i hi => ?_
    rw [show h k w (q+e+depths a u i) =
      inverse a (depths a u) M (fun r => f k (w+r)) ((q+e+depths a u i)-(w+e)) from
        if_pos ⟨hk,by omega⟩]
    rw [show q+e+depths a u i-(w+e)=q-w+depths a u i by omega]
end
end Splits
end
-- JointStep
section
open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}
abbrev Step := ℕ → ℕ → ℕ → ℝ
def jump (s : Finset α) (W : Lengths α) (A : Finset α) (f : Step) : ℝ :=
  ∑ x ∈ s\A,f A.card (W A) (W (insert x A))
def pairs (s : Finset α) (W : Lengths α) (f : Step) : ℝ :=
  ∑ A ∈ s.powerset,jump s W A f
def watch (n : ℕ) (f : Step) (r : Record) :=
  ∑ k ∈ range (n+1),(n.choose k:ℝ)*((n-k:ℕ):ℝ)*f k ⌊r k⌋₊ ⌊r (k+1)⌋₊
theorem one_more (s : Finset α) (W : Lengths α) (f : Step) (sub : a ⊆ s)
    {l : List α} (hl : l ∈ orders a) :
    (∑ b ∈ orders (s\a), ((s.card-a.card:ℕ):ℝ)*f a.card
        ⌊trace (val W) (l++b) a.card⌋₊ ⌊trace (val W) (l++b) (a.card+1)⌋₊) =
    ((s.card-a.card).factorial:ℝ)*jump s W a f := by
  have x := (UniformOrders.mem.mp hl).2
  rcases (s\a).eq_empty_or_nonempty with e|h
  · have z := card_sdiff_of_subset sub
    rw [e,card_empty] at z
    simp [← z,jump,e]
  let g (B : Finset α) := f a.card (W a) (W (a∪B))
  have y := first_sum (s\a) 1 (card_pos.mpr h) g
  rw [powersetCard_one,sum_map,Nat.choose_one_right,card_sdiff_of_subset sub,mul_sum] at y
  have m : (∑ b ∈ orders (s\a), ((s.card-a.card:ℕ):ℝ)*g (List.take 1 b).toFinset) =
      ((s.card-a.card).factorial:ℝ)*jump s W a f := by
    simpa [jump,g,union_comm] using y
  refine Eq.trans ?_ m
  refine sum_congr rfl fun b _ => ?_
  have k : trace (val W) (l++b) a.card = (W a:ℝ) := by
    rw [trace,← len hl,List.take_left,x,val]
  have j : trace (val W) (l++b) (a.card+1) = (W (a∪(b.take 1).toFinset):ℝ) := by
    rw [← len hl,extend,x,val]
  simp [k,j,g]
theorem fixed_size (s : Finset α) (W : Lengths α) (f : Step) {k : ℕ} (h : k≤ s.card) :
    (∑ l ∈ orders s,(s.card.choose k:ℝ)*((s.card-k:ℕ):ℝ)*
      f k ⌊trace (val W) l k⌋₊ ⌊trace (val W) l (k+1)⌋₊) =
    (s.card.factorial:ℝ)*∑ A ∈ s.powersetCard k,jump s W A f := by
  rw [split_sum s k h,mul_sum]
  refine sum_congr rfl fun A ha => ?_
  obtain ⟨sub,rfl⟩ := mem_powersetCard.mp ha
  trans ∑ _ ∈ orders A,(s.card.choose A.card:ℝ)*
    (((s.card-A.card).factorial:ℝ)*jump s W A f)
  · refine sum_congr rfl fun l hl => ?_
    rw [← one_more _ _ _ sub hl,mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [mul_assoc]
  rw [sum_const,nsmul_eq_mul,UniformOrders.card]
  have c : (s.card.choose A.card:ℝ)*A.card.factorial*(s.card-A.card).factorial =
      s.card.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (card_le_card sub)
  rw [← c]
  ring
theorem watch_eq (s : Finset α) (W : Lengths α) (f : Step) :
    nu s W (watch s.card f)=pairs s W f := by
  rw [nu,law,raw,div_eq_iff (fact_ne _),mul_comm,pairs,← collect]
  unfold watch
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun k hk => fixed_size s W f (Nat.le_of_lt_succ (mem_range.mp hk))
theorem pairs_eq (n : s.card=t.card) (e : nu s W=nu t V) (f : Step) :
    pairs s W f=pairs t V f := by rw [← watch_eq,← watch_eq,n,e]
end
end Splits
end
-- HighGain
section
open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}
open Translate RootBranch
variable {e M : ℕ} {h : Triple} {f : Query}
def extra (a : Finset α) (u : Lengths α) (f : Query) (x : Finset α) :=
  if x=∅ then 0 else f x.card (value a u x)
def rootedSum (a : Finset α) (u : Lengths α) (f : Query) :=
  ∑ x ∈ a.powerset, extra a u f x
theorem Join.single (j : Join a b W u e) (high : High M h) (r : Reads b u e h f)
    {x : Finset α} (hx : x ⊆ a) :
    jump (a∪b) W x h=jump a W x h+extra a u f x := by
  rcases x.eq_empty_or_nonempty with x0|nx
  · simp [x0,jump,extra,high.1]
  have t : (a∪b)\x = (a\x)∪b := by
    ext i
    have k : i ∈ b → i ∉ x := fun m w => disjoint_left.mp j.apart (hx w) m
    simp only [mem_sdiff,mem_union]
    tauto
  have z := r _ (card_pos.mpr nx) (W x) (value a u x) (j.left.gap hx)
  rw [jump,t,sum_union (j.apart.mono_left sdiff_subset),jump,extra,if_neg nx.ne_empty,← z]
  refine congrArg (_+·) (sum_congr rfl fun i hi => ?_)
  rw [j.enter hx nx hi]
theorem Join.mixed (j : Join a b W u e) (high : High M h)
    (l : ∀ i ∈ a,depths a u i≤ M) (r : ∀ i ∈ b,depths b u i≤ M)
    {x y : Finset α} (hx : x ⊆ a) (hy : y ⊆ b) (nx : x.Nonempty) (ny : y.Nonempty) :
    jump (a∪b) W (x∪y) h=0 := by
  refine sum_eq_zero fun i hi => high.2 _ _ _ ?_
  rcases mem_union.mp (mem_sdiff.mp hi).1 with u0|u0
  · exact (j.increase hx hy nx ny u0).trans (Nat.add_le_add_left (l i u0) _)
  · rw [union_comm x y]
    exact (j.flip.increase hy hx ny nx u0).trans (Nat.add_le_add_left (r i u0) _)
theorem Join.isolate (j : Join a b W u e) (high : High M h)
    (l : ∀ i ∈ a,depths a u i≤ M) (r : ∀ i ∈ b,depths b u i≤ M)
    (x : Reads a u e h f) (y : Reads b u e h f) :
    pairs (a∪b) W h = (pairs a W h+pairs b W h)+(rootedSum a u f+rootedSum b u f) := by
  let G (c z : Finset α) := jump c W z h+extra c u f z
  have t (i : Finset α) (hi : i ⊆ a) (k : Finset α) (hk : k ⊆ b) :
      jump (a∪b) W (i∪k) h = (if k=∅ then G a i else 0)+(if i=∅ then G b k else 0) := by
    rcases i.eq_empty_or_nonempty with z|ni
    · rw [z,empty_union,union_comm,j.flip.single high x hk]
      simp [G,jump,extra,high.1]
    rcases k.eq_empty_or_nonempty with z|nk
    · rw [z,union_empty,j.single high y hi]
      simp [G,ni.ne_empty]
    · simp [j.mixed high l r hi hk ni nk,ni.ne_empty,nk.ne_empty]
  unfold pairs rootedSum
  rw [sum_pairs j.apart]
  trans ∑ i ∈ a.powerset, ∑ k ∈ b.powerset,
    ((if k=∅ then G a i else 0)+(if i=∅ then G b k else 0))
  · exact sum_congr rfl fun i hi => sum_congr rfl fun k hk =>
      t i (mem_powerset.mp hi) k (mem_powerset.mp hk)
  simp_rw [sum_add_distrib]
  rw [sum_comm (s:=a.powerset) (t:=b.powerset)
    (f:=fun i k => if i=∅ then G b k else 0)]
  simp [G,sum_add_distrib]
  ring
theorem read_polynomial (a : Finset α) (u : Lengths α) (χ : Probe) :
    rootedSum a u (fun k w => χ (term w k))=χ (child a u)-χ 1 := by
  rw [child,F,gen,map_sum]
  have h : ∅ ∈ a.powerset := mem_powerset.mpr (empty_subset _)
  rw [rootedSum,← add_sum_erase _ _ h,
    ← add_sum_erase _ (fun A => χ (term (root a (strip a u) A) A.card)) h,
    card_empty,root_empty,show term 0 0=1 by simp [term],add_sub_cancel_left]
  rw [show extra a u (fun k w => χ (term w k)) ∅=0 by simp [extra],zero_add]
  refine sum_congr rfl fun A ha => ?_
  rw [extra,if_neg (mem_erase.mp ha).1]
  rfl
variable {c : Finset β}
theorem Good.pairs_halves (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (x : Balanced s u a) (y : Balanced t v c) (h : Triple) :
    pairs a W h+pairs (s\a) W h=pairs c V h+pairs (t\c) V h := by
  have k : a.card=c.card := by have := x.2;have := y.2;omega
  rw [← watch_eq,← watch_eq,← watch_eq,← watch_eq,p.half_card x,q.half_card y,k]
  exact congrFun (p.edge_law q n same x y) (watch c.card h)
theorem Good.equal_depths_sum (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (k : 2< s.card) (x : Balanced s u a) (y : Balanced t v c)
    (d : D a u=D (s\a) u) :
    child a u+child (s\a) u=child c v+child (t\c) v := by
  obtain ⟨dc,dd⟩ := BalancedDepth.same_profile _ _ _
    (show D a u+D a u=D c v+D (t\c) v by
      simpa only [← d] using p.depth_sum q n same k x y)
    (show D a u*D a u=D c v*D (t\c) v by
      simpa only [← d] using p.depth_product q n same k x y)
  obtain ⟨i,hi,ma⟩ := a.exists_max_image (depths a u) (p.proper x.1).1
  have mx : Highest a (depths a u) (depths a u i) := ⟨ma,i,hi,rfl⟩
  apply probes
  intro χ
  let f : Query := fun k w => χ (term w k)
  obtain ⟨h,hh,r⟩ := inverse_test mx x.1 f
  have d1 := (p.join k x).isolate hh mx.1 (depths_bound d mx) r (r.other d)
  have r' : Reads a u (v c) h f := by rwa [← p.edge_length q n same x y]
  have d2 := (q.join (k.trans_eq n) y).isolate hh (depths_bound dc mx) (depths_bound dd mx)
    (r'.other dc) (r'.other dd)
  rw [union_sdiff_of_subset (p.proper x.1).sub,pairs_eq n same,
    p.pairs_halves q n same x y] at d1
  rw [union_sdiff_of_subset (q.proper y.1).sub,d1] at d2
  have eq := add_left_cancel d2
  unfold f at eq
  simp only [read_polynomial] at eq
  rw [map_add,map_add]
  linarith
theorem Good.equal_depths [Nonempty β] (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (k : 2< s.card) (x : Balanced s u a)
    (d : D a u=D (s\a) u) : Same s u t v := by
  obtain ⟨c,y⟩ := p.edge q n same x
  exact p.edge_finish q n same k x y (p.equal_depths_sum q n same k x y d)
end
end Splits
end
-- Peak
section
open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}
open Polynomial RootBranch
variable {m : ℕ}
def big (s : Finset α) (u : Lengths α) (m : ℕ) :=
  (cuts s u).filter fun A => A.card=m
structure Peak (s : Finset α) (u : Lengths α) (m : ℕ) : Prop where
  pos : 0< m
  minor : m*2< s.card
  seen : (big s u m).Nonempty
  maximal : ∀ A, 0< u A → A.card*2< s.card → A.card ≤ m
omit [DecidableEq α] in
theorem mem_big : a ∈ big s u m ↔ a ⊆ s ∧ 0< u a ∧ a.card=m := by
  simp [big,mem_cuts,and_assoc]
theorem Good.peak (p : Good s W u) (n : 2< s.card) : ∃ m, Peak s u m := by
  let B := (cuts s u).filter (fun a => a.card*2< s.card)
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0< s.card)
  have w : {x} ∈ B := mem_filter.mpr ⟨(p.active _).mpr (p.pendant n.le hx),by simpa using n⟩
  obtain ⟨a,h,k⟩ := B.exists_max_image Finset.card ⟨_,w⟩
  obtain ⟨hA,j⟩ := mem_filter.mp h
  have z := p.proper ((p.active _).mp hA)
  exact ⟨a.card,card_pos.mpr z.1,j,⟨a,mem_filter.mpr ⟨hA,rfl⟩⟩,
    fun b hb b' => k b (mem_filter.mpr ⟨(p.active _).mpr hb,b'⟩)⟩
theorem Peak.transfer (x : Peak s u m) (p : Good s W u) (q : Good t V v)
    (n : s.card=t.card) (same : nu s W=nu t V) : Peak t v m := by
  refine ⟨x.pos,x.minor.trans_eq n,?_,?_⟩
  · obtain ⟨a,h⟩ := x.seen
    obtain ⟨_,k,c⟩ := mem_big.mp h
    obtain ⟨b,l,d⟩ := p.other q n same k
    exact ⟨b,mem_big.mpr ⟨(q.proper l).sub,l,d.trans c⟩⟩
  · intro b k r
    obtain ⟨a,e,d⟩ := q.other p n.symm same.symm k
    exact d.ge.trans (x.maximal a e (by rw [d,n];exact r))
omit [DecidableEq α] in
theorem short_pos (s : Finset α) (u : Lengths α) (A : Finset α) :
    0< short s u A ↔ A.card*2< s.card ∧ 0< u A := by
  unfold short
  split <;> simp_all
theorem Peak.bound (x : Peak s u m) : Bound s (short s u) m := by
  intro a ha
  obtain ⟨p,q⟩ := (short_pos s u _).mp (arm_pos ha)
  exact x.maximal _ q p
theorem Peak.tops (x : Peak s u m) :
    big s u m=(arms s (short s u)).filter fun A => A.card=m := by
  ext A
  rw [mem_big,mem_filter]
  constructor
  · rintro ⟨l,p,c⟩
    refine ⟨mem_arms.mpr ⟨l,(short_pos _ _ _).mpr ⟨by rw [c];exact x.minor,p⟩,?_⟩,c⟩
    intro B _ k ab
    obtain ⟨z,q⟩ := (short_pos _ _ _).mp k
    exact eq_of_subset_of_card_le ab ((x.maximal B q z).trans_eq c.symm)
  · rintro ⟨h,i⟩
    exact ⟨arm_sub h,((short_pos _ _ _).mp (arm_pos h)).2,i⟩
theorem Peak.arm (x : Peak s u m) (ha : a ∈ big s u m) : a ∈ arms s (short s u) := by
  rw [x.tops] at ha;exact (mem_filter.mp ha).1
omit [DecidableEq α] in
theorem Peak.weight (x : Peak s u m) (ha : a ∈ big s u m) : short s u a = u a := by
  exact if_pos (by rw [(mem_big.mp ha).2.2];exact x.minor)
theorem Peak.congr (x : Peak s u m) (ha : a ∈ big s u m) :
    F a (short s u)=F a u := by
  apply F_congr
  intro B hB
  have z := card_le_card hB
  have i := (mem_big.mp ha).2.2
  have y := x.minor
  exact if_pos (by omega)
theorem Peak.dvd (x : Peak s u m) (p : Good s W u) (ha : a ∈ big s u m) :
    F a u ∣ F s (short s u) := by
  have n : 2< s.card := by have := x.pos;have := x.minor;omega
  rw [← x.congr ha,(p.trimmed n).expand]
  exact dvd_prod_of_mem _ (x.arm ha)
theorem Peak.common [Nonempty β] {c : Finset β} (x : Peak s u m)
    (p : Good s W u) (q : Good t V v) (n : s.card=t.card) (same : nu s W=nu t V)
    (ctr : Central s u) (ha : a ∈ big s u m) (hc : c ∈ big t v m) (e : F a u=F c v) :
    Same s u t v := by
  have k : 2< s.card := by have := x.pos;have := x.minor;omega
  have l := k.trans_eq n
  have y := x.transfer p q n same
  have d := p.central_transfer q n same ctr
  refine center_unique p q k l ctr d ?_
  apply common_factor (p.layout (p.centroid k ctr)) (q.layout (q.centroid l d))
    x.bound y.bound (gen_eq n same) (F a u) ?_ (F_normal _ _).value (x.dvd p ha)
  · rw [e];exact y.dvd q hc
  · rw [F_degree,(mem_big.mp ha).2.2]
end
end Splits
end
-- SmallCases
section
open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}
open Polynomial RootBranch
theorem complements {R : Type} [AddCommMonoid R] (s : Finset α) (j : ℕ) (js : j≤ s.card)
    (f : Finset α → R) :
    (∑ A ∈ s.powersetCard (s.card-j),f A)=∑ B ∈ s.powersetCard j,f (s\B) := by
  refine sum_bij' (fun A _ => s\A) (fun B _ => s\B) ?_ ?_ ?_ ?_ ?_
  · intro A h
    obtain ⟨x,y⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset x];omega⟩
  · intro A h
    obtain ⟨x,y⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset x,y]⟩
  · exact fun A h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · exact fun A h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · intro A h
    rw [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1]
theorem Good.pendant_obs (p : Good s W u) (n : 2 ≤ s.card) (f : ℕ → ℝ) :
    nu s W (size_test s.card (s.card-1) (fun z => f (W s-z))) =
      ∑ A ∈ s.powersetCard 1,f (u A) := by
  rw [nu_size _ _ _ (by omega),complements _ _ (by omega)]
  refine sum_congr rfl fun A ha => ?_
  obtain ⟨x,c⟩ := mem_powersetCard.mp ha
  have z : A ⊂ s := Finset.ssubset_iff_subset_ne.mpr
    ⟨x,by intro eq; rw [eq] at c;omega⟩
  have h := p.deletion z
  have k : total A u=u A := by
    obtain ⟨i,rfl⟩ := card_eq_one.mp c
    have r : ({i} : Finset α).powerset={∅,{i}} := by
      rw [show ({i} : Finset α)=insert i ∅ from rfl,powerset_insert]
      simp
    simp [total,r,p.zero]
  rw [k] at h
  rw [← h,Nat.add_sub_cancel_left]
theorem Good.find_pendant (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (r : 2 ≤ s.card) (ha : a ∈ big s u 1) :
    ∃ c ∈ big t v 1,u a=v c := by
  let f : ℕ → ℝ := fun z => if z=u a then 1 else 0
  have h := p.pendant_obs r f
  rw [total_observed n same,n,same,q.pendant_obs (r.trans_eq n) f] at h
  obtain ⟨as',ap,ac⟩ := mem_big.mp ha
  have ne : 0<∑ A ∈ s.powersetCard 1,f (u A) :=
    sum_pos' (fun i _ => by unfold f;split <;> simp)
      ⟨a,mem_powersetCard.mpr ⟨as',ac⟩,by simp [f]⟩
  rw [← h] at ne
  by_contra! no
  have z : (∑ B ∈ t.powersetCard 1,f (v B))=0 := by
    refine sum_eq_zero fun B hb => if_neg fun e => ?_
    obtain ⟨bt,bc⟩ := mem_powersetCard.mp hb
    exact no B (mem_big.mpr ⟨bt,by rwa [e],bc⟩) e.symm
  exact ne.ne' z
theorem Good.two_unique (p : Good s W u) (q : Good t V v) (n : s.card=2)
    (m : t.card=2) (same : nu s W=nu t V) : Same s u t v := by
  obtain ⟨i,j,ij,hi⟩ := card_eq_two.mp n
  obtain ⟨l,r,lr,hl⟩ := card_eq_two.mp m
  subst s t
  let f (x : α) := if x=i then l else r
  have x : Balanced {i,j} u {i} := ⟨p.pendant n.ge (by simp),by rw [n];simp⟩
  have y : Balanced {l,r} v {l} := ⟨q.pendant m.ge (by simp),by rw [m];simp⟩
  have e := p.edge_length q (n.trans m.symm) same x y
  have k : u {j}=u {i} := by
    have h := p.complement (a:={i}) (by simp)
    rw [show ({i,j} : Finset α)\{i}={j} by
      ext z
      by_cases k : z=i
      · simp [k,ij]
      · simp [k]] at h
    exact h
  have w : v {r}=v {l} := by
    have h := q.complement (a:={l}) (by simp)
    rw [show ({l,r} : Finset β)\{l}={r} by
      ext z
      by_cases k : z=l
      · simp [k,lr]
      · simp [k]] at h
    exact h
  have g : ({i,j} : Finset α).image f={l,r} := by simp [f,Ne.symm ij]
  refine ⟨f,?_,g,?_⟩
  · intro b hb c hc eq
    simp only [mem_coe,mem_insert,mem_singleton] at hb hc
    rcases hb with k|k <;> rcases hc with z|z
    · rw [k,z]
    · simp [k,z,f,Ne.symm ij,lr] at eq
    · simp [k,z,f,Ne.symm ij,Ne.symm lr] at eq
    · rw [k,z]
  · intro A hA
    by_cases z : A={i,j}
    · rw [z,g,p.top,q.top]
    have d := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA,z⟩)
    rcases A.eq_empty_or_nonempty with u0|u0
    · rw [u0,image_empty,p.zero,q.zero]
    have pos := card_pos.mpr u0
    obtain ⟨b,rfl⟩ := card_eq_one.mp (by omega : A.card=1)
    have bi := singleton_subset_iff.mp hA
    rcases mem_insert.mp bi with b0|b0
    · simp [b0,f,e]
    · rw [mem_singleton.mp b0,image_singleton,k,e]
      simp [f,Ne.symm ij,w]
theorem recover_two : Recover 2 := by
  intro α β _ _ _ _ s t W u V v p q n m h
  exact p.two_unique q n m ((same_nu (n.trans m.symm)).mp h)
end
end Splits
end
-- Halves
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}
structure Halves (s A B : Finset α) (W u : Lengths α) (h m b : ℕ) : Prop where
  tree : Good s W u
  edge : Balanced s u A
  right : B=s\A
  peak : Peak s u m
  size : A.card=h
  gap : m+b=h
theorem Halves.full (p : Halves s A B W u h m b) : s.card=h+h := by
  have := p.edge.2
  have := p.size
  omega
theorem Halves.sub (p : Halves s A B W u h m b) : A ⊆ s := (p.tree.proper p.edge.1).sub
theorem Halves.flip (p : Halves s A B W u h m b) : Halves s B A W u h m b := by
  refine ⟨p.tree,?_,?_,p.peak,?_,p.gap⟩
  · rw [p.right];exact p.tree.bisect p.edge
  · rw [p.right,Finset.sdiff_sdiff_eq_self p.sub]
  · rw [p.right,p.tree.half_card p.edge,p.size]
theorem Halves.union (p : Halves s A B W u h m b) : A∪B=s := by
  rw [p.right,union_sdiff_of_subset p.sub]
theorem Halves.dis (p : Halves s A B W u h m b) : Disjoint A B := by
  rw [p.right];exact disjoint_sdiff_self_right
theorem Halves.central (p : Halves s A B W u h m b) : u B=u A := by
  rw [p.right,p.tree.complement p.sub]
theorem Halves.less (p : Halves s A B W u h m b) : m< h := by
  have := p.peak.minor
  have := p.full
  omega
theorem Halves.pos (p : Halves s A B W u h m b) : 0< b := by
  have := p.gap
  have := p.less
  omega
theorem Halves.bt (p : Halves s A B W u h m b) : b< h := by
  have := p.gap
  have := p.peak.pos
  omega
theorem Halves.many (p : Halves s A B W u h m b) : 2< s.card := by
  have := p.less
  have := p.peak.pos
  have := p.full
  omega
theorem Halves.join (p : Halves s A B W u h m b) : Join A B W u (u A) := by
  rw [p.right]
  exact p.tree.join p.many p.edge
theorem Halves.layout (p : Halves s A B W u h m b) : Layout A W u :=
  (p.tree.edge_layout p.many p.edge).1
theorem Halves.halfspan (p : Halves s A B W u h m b) : W A=value A u A :=
  p.join.left.full (by simp [strip])
theorem Halves.length (p : Halves s A B W u h m b) : W s=W A+u A+W B := by
  have w := p.join.full A (Finset.Subset.refl _) B (Finset.Subset.refl _)
    (p.tree.proper p.edge.1).1 (p.tree.proper p.flip.edge.1).1
  rw [p.union,← p.halfspan,← p.flip.halfspan] at w
  exact w
theorem Halves.side (p : Halves s A B W u h m b) (k : 0< u C) (lt : C.card< h) :
    C ⊆ A ∨ C ⊆ B := by
  have sa := p.size
  have sz := p.full
  rcases p.tree.compat k p.edge.1 with c|c|c|c
  · exact .inl c
  · have := card_le_card c;omega
  · rw [p.right]
    exact .inr fun _ hx => mem_sdiff.mpr ⟨(p.tree.proper k).sub hx,disjoint_left.mp c hx⟩
  · exact (cannot_cover (by omega) c).elim
theorem Halves.bound (p : Halves s A B W u h m b) : Bound A (strip A u) m := by
  intro T ht
  have q := arm_pos ht
  have n : T≠A := by intro k;simp [strip,k] at q
  have l := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨arm_sub ht,n⟩)
  rw [strip,if_neg n] at q
  exact p.peak.maximal _ q (by have := p.size;have := p.full;omega)
theorem Halves.tops (p : Halves s A B W u h m b) :
    big A u m=(arms A (strip A u)).filter fun Y => Y.card=m := by
  ext Y
  rw [mem_big,mem_filter]
  constructor
  · rintro ⟨l,q,c⟩
    have n : Y≠A := by
      intro e;rw [e,p.size] at c;exact p.less.ne c.symm
    have d : 0< strip A u Y := by rwa [strip,if_neg n]
    obtain ⟨Z,k,yz⟩ := above l d
    have eq := eq_of_subset_of_card_le yz ((p.bound Z k).trans_eq c.symm)
    exact ⟨eq.symm ▸ k,c⟩
  · rintro ⟨r,z⟩
    have q := arm_pos r
    have n : Y≠A := by intro k;simp [strip,k] at q
    rw [strip,if_neg n] at q
    exact ⟨arm_sub r,q,z⟩
theorem Halves.arm (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    C ∈ arms A (strip A u) := by rw [p.tops] at x;exact (mem_filter.mp x).1
theorem Halves.split_big (p : Halves s A B W u h m b) :
    big s u m=big A u m∪big B u m := by
  ext T
  simp only [mem_big,mem_union]
  constructor
  · rintro ⟨_,q,z⟩
    exact (p.side q (z.trans_lt p.less)).imp (fun l => ⟨l,q,z⟩) (fun l => ⟨l,q,z⟩)
  · rintro (⟨l,q,z⟩|⟨l,q,z⟩)
    · exact ⟨l.trans p.sub,q,z⟩
    · exact ⟨l.trans p.flip.sub,q,z⟩
theorem Halves.dis_big (p : Halves s A B W u h m b) : Disjoint (big A u m) (big B u m) := by
  refine disjoint_left.mpr fun T ha hb => ?_
  obtain ⟨a,k,_⟩ := mem_big.mp ha
  obtain ⟨x,hx⟩ := (p.tree.proper k).1
  exact disjoint_left.mp p.dis (a hx) ((mem_big.mp hb).1 hx)
theorem Halves.res_size (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    (A\C).card=b := by
  obtain ⟨sa,_,z⟩ := mem_big.mp x
  rw [card_sdiff_of_subset sa,p.size,z,← p.gap,Nat.add_sub_cancel_left]
theorem Halves.res_nonempty (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    (A\C).Nonempty := card_pos.mp (p.pos.trans_eq (p.res_size x).symm)
end
end Splits
end
-- ArmGeometry
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}
variable {d : Lengths α}
theorem Grove.beside (g : Grove s d) (hc : C ∈ arms s d) : Apart C (s\C) d := by
  refine ⟨disjoint_sdiff_self_right,?_⟩
  intro U hu w
  rw [union_sdiff_of_subset (arm_sub hc)] at hu
  by_cases z : Disjoint C U
  · exact .inr fun _ hx => mem_sdiff.mpr ⟨hu hx,fun m => disjoint_left.mp z m hx⟩
  · exact .inl (g.exhaust hc w hu z)
theorem Layout.stem_total (p : Layout s W d) : root s d s=W s+d s := by
  have k : s ∈ s.powerset := mem_powerset.mpr (Finset.Subset.refl _)
  rw [p.eq _ (Finset.Subset.refl _),root_sum,plain,← sum_erase_add _ _ k,
      ← sum_erase_add s.powerset (fun B => if Disjoint s B ∨ s ⊆ B then 0 else d B) k]
  have z : (if Disjoint s s then 0 else d s)=d s := by
    rcases s.eq_empty_or_nonempty with e|⟨x,hx⟩
    · rw [e,p.empty];simp
    · exact if_neg (fun n => disjoint_left.mp n hx hx)
  rw [z,if_pos (.inr (Finset.Subset.refl _)),add_zero]
  refine congrArg (·+d s) (sum_congr rfl fun B hB => ?_)
  obtain ⟨ne,t⟩ := mem_erase.mp hB
  have r : ¬s ⊆ B := fun q => ne (Finset.Subset.antisymm (mem_powerset.mp t) q)
  simp [r]
theorem Grove.root_remainder (g : Grove s d) (hc : C ∈ arms s d) (sub : D ⊆ s\C) :
    root s d D=root (s\C) d D := by
  have h := (g.beside hc).add g.empty (empty_subset C) sub
  rwa [empty_union,union_sdiff_of_subset (arm_sub hc),root_empty,zero_add] at h
theorem Layout.root_whole_left (p : Layout s W d) (hc : C ∈ arms s d) (sub : D ⊆ s\C) :
    root s d (C∪D)=W C+d C+root (s\C) d D := by
  have h := (p.toGrove.beside hc).add p.empty (Finset.Subset.refl C) sub
  rw [union_sdiff_of_subset (arm_sub hc),
      (p.below (arm_sub hc) (arm_pos hc)).stem_total] at h
  exact h
theorem Layout.ordinary_whole_left (p : Layout s W d) (hc : C ∈ arms s d)
    (sub : D ⊆ s\C) (n : D.Nonempty) :
    W (C∪D)=W C+d C+root (s\C) d D := by
  rw [p.cross (union_sdiff_of_subset (arm_sub hc)).symm (p.toGrove.beside hc)
    (Finset.Subset.refl C) sub (p.toGrove.nonempty (arm_pos hc)) n,
    (p.below (arm_sub hc) (arm_pos hc)).stem_total]
theorem Halves.big_proper (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    Proper A C := by
  obtain ⟨sa,w,k⟩ := mem_big.mp x
  exact ⟨(p.tree.proper w).1,sa,fun z => by
    have y := card_le_card z; have := p.size; have := p.less; omega⟩
theorem unstrip (pr : Proper A C) (sub : D ⊆ C) : strip A u D=u D :=
  if_neg (fun e => pr.2.2 (by rw [← e];exact sub))
def massRoot (s : Finset α) (u : Lengths α) := root s u s
theorem Halves.residual (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    Layout (A\C) W u := by
  obtain ⟨_,r⟩ := p.join.left.apart (union_sdiff_of_subset (p.big_proper x).sub).symm
    (p.join.left.toGrove.beside (p.arm x))
  exact r.congr (fun _ t => unstrip (p.big_proper x).opp t)
theorem Halves.within (p : Halves s A B W u h m b) (x : C ∈ big A u m) (sub : D ⊆ A\C) :
    value A u D=root (A\C) u D := by
  unfold value
  rw [p.join.left.toGrove.root_remainder (p.arm x) sub,
      root_congr (fun _ t => unstrip (p.big_proper x).opp t)]
theorem Halves.with_branch (p : Halves s A B W u h m b) (x : C ∈ big A u m)
    (sub : D ⊆ A\C) :
    value A u (C∪D)=W C+u C+root (A\C) u D := by
  unfold value
  rw [p.join.left.root_whole_left (p.arm x) sub,unstrip (p.big_proper x) (Finset.Subset.refl _),
    root_congr (fun _ t => unstrip (p.big_proper x).opp t)]
theorem Halves.inside_mix (p : Halves s A B W u h m b) (x : C ∈ big A u m)
    (sub : D ⊆ A\C) (n : D.Nonempty) :
    W (C∪D)=W C+u C+root (A\C) u D := by
  rw [p.join.left.ordinary_whole_left (p.arm x) sub n,
    unstrip (p.big_proper x) (Finset.Subset.refl _),
    root_congr (fun _ t => unstrip (p.big_proper x).opp t)]
theorem Halves.decompose (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    W A=W C+u C+massRoot (A\C) u := by
  have l := p.with_branch x (Finset.Subset.refl _)
  rw [union_sdiff_of_subset (p.big_proper x).sub,← p.halfspan] at l
  exact l
theorem Halves.outside (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    s\C=(A\C)∪B := by
  have ca := (p.big_proper x).sub
  rw [← p.union]
  ext i
  have n : i ∈ B → i ∉ C := fun z r => disjoint_left.mp p.dis (ca r) z
  simp only [mem_sdiff,mem_union]
  tauto
theorem Halves.out_length (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    W (s\C)=massRoot (A\C) u+u A+W B := by
  rw [p.outside x,p.join.full _ sdiff_subset _ (Finset.Subset.refl _)
    (p.res_nonempty x) (p.tree.proper p.flip.edge.1).1,p.within x (Finset.Subset.refl _),
    ← p.flip.halfspan]
  rfl
theorem Halves.extra_length (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    W s=W (s\C)+(W C+u C) := by
  rw [p.length,p.out_length x,p.decompose x]
  omega
end
end Splits
end
-- Deletion
section
open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}
theorem prefix_average (s : Finset α) (W : Lengths α) {j : ℕ} (js : j ≤ s.card)
    (f g : Record → ℝ) (F : Finset α → ℝ)
    (calcF : ∀ A ⊆ s, A.card=j → ∀ l ∈ orders A,
      (∑ r ∈ orders (s\A),f (trace (val W) (l++r)))=((s.card-j).factorial:ℝ)*F A) :
    nu s W (fun r => (s.card.choose j:ℝ)*f r*g (cutRecord j r)) =
      ∑ A ∈ s.powersetCard j,F A*nu A W g := by
  rw [nu,law,raw,split_sum s j js,div_eq_iff (fact_ne _),sum_mul]
  refine sum_congr rfl fun A ha => ?_
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp ha
  trans ∑ l ∈ orders A, (s.card.choose j:ℝ)*(((s.card-j).factorial:ℝ)*F A)*g (trace (val W) l)
  · refine sum_congr rfl fun l hl => ?_
    rw [← calcF A sub eq l hl,mul_sum,sum_mul]
    refine sum_congr rfl fun r _ => ?_
    have m : cutRecord j (trace (val W) (l++r))=trace (val W) l := by
      rw [← eq,← len hl,trunc]
    simp only [m]
  rw [← mul_sum]
  change _ * raw A (val W) g=_
  rw [integrate,eq]
  have c : (s.card.choose j:ℝ)*j.factorial*(s.card-j).factorial=s.card.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial js
  rw [← c]
  ring
abbrev LossTest := ℕ → ℕ → ℕ → ℝ
def lossMark (s D : Finset α) (W : Lengths α) (f : LossTest) :=
  ∑ B ∈ D.powerset, f B.card (W s-W (s\D)) (W s-W ((s\D)∪B))
def readMark (n b : ℕ) (f : LossTest) (r : Record) :=
  ∑ k ∈ range (b+1), (b.choose k:ℝ)*
    f k (⌊r n⌋₊-⌊r (n-b)⌋₊) (⌊r n⌋₊-⌊r (n-b+k)⌋₊)
def deleteTest (n b : ℕ) (f : LossTest) (g : Record → ℝ) (r : Record) :=
  (n.choose (n-b):ℝ)*readMark n b f r*g (cutRecord (n-b) r)
theorem fixed_mark (s : Finset α) (W : Lengths α) {A : Finset α} (sub : A ⊆ s)
    {b : ℕ} (hb : b ≤ s.card) (e : A.card=s.card-b) (f : LossTest)
    {l : List α} (hl : l ∈ orders A) :
    (∑ r ∈ orders (s\A),readMark s.card b f (trace (val W) (l++r)))=
      ((s.card-(s.card-b)).factorial:ℝ)*lossMark s (s\A) W f := by
  have cn : (s\A).card=b := by rw [card_sdiff_of_subset sub,e];omega
  have k := all_subsets (s\A) (fun B => f B.card (W s-W A) (W s-W (A∪B)))
  rw [cn] at k
  rw [show s.card-(s.card-b)=b by omega,lossMark,Finset.sdiff_sdiff_eq_self sub]
  refine Eq.trans ?_ k
  refine sum_congr rfl fun r hr => sum_congr rfl fun i hi => ?_
  have full := concat sub hl hr
  have u : trace (val W) (l++r) s.card=(W s:ℝ) := by
    rw [trace,← len full,List.take_length,(UniformOrders.mem.mp full).2,val]
  have v : trace (val W) (l++r) (s.card-b)=(W A:ℝ) := by
    rw [trace,← e,← len hl,List.take_left,(UniformOrders.mem.mp hl).2,val]
  have t : trace (val W) (l++r) (s.card-b+i)=(W (A∪(r.take i).toFinset):ℝ) := by
    rw [← e,← len hl,extend,(UniformOrders.mem.mp hl).2,val]
  have nd : (r.take i).Nodup := (UniformOrders.mem.mp hr).1.take
  have le : i≤ r.length := (Nat.le_of_lt_succ (mem_range.mp hi)).trans_eq ((len hr).trans cn).symm
  simp only [u,v,t,Nat.floor_natCast,List.toFinset_card_of_nodup nd,List.length_take,min_eq_left le]
theorem delete_observed (s : Finset α) (W : Lengths α) {b : ℕ} (hb : b ≤ s.card)
    (f : LossTest) (g : Record → ℝ) :
    nu s W (deleteTest s.card b f g) =
      ∑ D ∈ s.powersetCard b, lossMark s D W f*nu (s\D) W g := by
  have k := prefix_average s W (j:=s.card-b) (Nat.sub_le _ _) (readMark s.card b f) g
    (fun A => lossMark s (s\A) W f)
    (fun _ sub eq _ hl => fixed_mark s W sub hb eq f hl)
  rw [complements s b hb] at k
  refine k.trans (sum_congr rfl fun D hD => ?_)
  rw [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hD).1]
def lossTotal (v : ℕ → ℝ) : LossTest :=
  fun i w _ => if i=0 then v w else 0
theorem delete_cut (p : Good s W u) {b j : ℕ} (hb : b ≤ s.card)
    (hj : 0< j) (jn : j≤ s.card-b) (f : LossTest) (g : Record → ℝ) :
    nu s W (deleteTest s.card b f (cutTest (s.card-b) j (fun _ => g))) =
      ∑ D ∈ s.powersetCard b, lossMark s D W f *
        mix (s\D) W (restrict s u (s\D)) j g := by
  rw [delete_observed _ _ hb]
  refine sum_congr rfl fun D hD => ?_
  obtain ⟨sub,e⟩ := mem_powersetCard.mp hD
  have k := p.on_subset (show s\D ⊆ s from sdiff_subset)
  have n : (s\D).card=s.card-b := (card_sdiff_of_subset sub).trans (by rw [e])
  rw [← n,k.select j hj (by omega)]
end
end Splits
end
-- Exceptional
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}
variable {f : LossTest}
def OpenTest (f : LossTest) := ∀ w z,f 0 w z=0
def packet (D : Finset α) (u : Lengths α) (d : ℕ) (f : LossTest) :=
  ∑ P ∈ D.powerset, f P.card (massRoot D u+d) (massRoot D u-root D u P)
theorem at_block (t D : Finset α) (W u : Lengths α) {L d : ℕ}
    (z : OpenTest f) (all : W t=L+massRoot D u) (bare : W (t\D)+d=L)
    (part : ∀ P ⊆ D, P.Nonempty → W ((t\D)∪P)=L+root D u P) :
    lossMark t D W f=packet D u d f := by
  refine sum_congr rfl fun P hp => ?_
  rcases P.eq_empty_or_nonempty with e|n
  · rw [e,card_empty,z,z]
  · rw [all,part P (mem_powerset.mp hp) n]
    congr 1 <;> omega
theorem Halves.center_mark (p : Halves s A B W u h m b) (x : C ∈ big A u m)
    (z : OpenTest f) : lossMark A (A\C) W f=packet (A\C) u (u C) f := by
  refine at_block A _ W _ (L:=W C+u C) z (p.decompose x) ?_ ?_
  · rw [Finset.sdiff_sdiff_eq_self (p.big_proper x).sub]
  · intro P hP n
    rw [Finset.sdiff_sdiff_eq_self (p.big_proper x).sub,p.inside_mix x hP n]
theorem Halves.remove_rest (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    (s\C)\(A\C)=B := by
  rw [p.outside x]
  ext i
  have t : i∈B → i∉A\C :=
    fun j k => disjoint_left.mp p.dis (mem_sdiff.mp k).1 j
  simp only [mem_sdiff (s:=(A\C)∪B),mem_union]
  tauto
theorem Halves.outer_mark (p : Halves s A B W u h m b) (x : C ∈ big A u m)
    (z : OpenTest f) : lossMark (s\C) (A\C) W f=packet (A\C) u (u A) f := by
  refine at_block _ _ _ _ (L:=W B+u A) z ?_ ?_ ?_
  · rw [p.out_length x];omega
  · rw [p.remove_rest x]
  · intro P hP n
    rw [p.remove_rest x,union_comm,p.join.full _ (hP.trans sdiff_subset) _
      (Finset.Subset.refl _) n (p.tree.proper p.flip.edge.1).1,p.within x hP,← p.flip.halfspan]
    omega
theorem Halves.lose_left (p : Halves s A B W u h m b) (sub : D ⊆ A) (lt : D.card< h) :
    W (s\D)=value A u (A\D)+u A+W B := by
  have t : s\D=(A\D)∪B := by
    rw [← p.union]
    ext i
    have z : i ∈ B → i ∉ D := fun j k => disjoint_left.mp p.dis (sub k) j
    simp only [mem_sdiff,mem_union]
    tauto
  have n : (A\D).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset sub,p.size];omega)
  rw [t,p.join.full _ sdiff_subset _ (Finset.Subset.refl _) n (p.tree.proper p.flip.edge.1).1,
    ← p.flip.halfspan]
theorem Halves.restore (p : Halves s A B W u h m b) (sub : D ⊆ A) (lt : D.card< h)
    {P : Finset α} (pd : P ⊆ D) :
    W ((s\D)∪P)=value A u ((A\D)∪P)+u A+W B := by
  have ke (T : Finset α) (pt : P ⊆ T) : (T\D)∪P=T\(D\P) := by
    ext i
    have t : i∈P → i∈T := fun a => pt a
    simp only [mem_union,mem_sdiff]
    tauto
  rw [ke s (pd.trans (sub.trans p.sub)),ke A (pd.trans sub)]
  exact p.lose_left (sdiff_subset.trans sub) ((card_le_card sdiff_subset).trans_lt lt)
theorem Halves.full_mark (p : Halves s A B W u h m b) (x : C ∈ big A u m)
    (z : OpenTest f) : lossMark s (A\C) W f=packet (A\C) u 0 f := by
  have sub := (p.big_proper x).sub
  have n : (A\C).card< h := by rw [p.res_size x];exact p.bt
  refine at_block _ _ _ _ (L:=W C+u C+u A+W B) z ?_ ?_ ?_
  · rw [p.length,p.decompose x];omega
  · rw [p.lose_left sdiff_subset n,Finset.sdiff_sdiff_eq_self sub]
    have j := p.with_branch x (empty_subset (A\C))
    rw [union_empty,root_empty,add_zero] at j
    rw [j,add_zero]
  · intro P hP _
    rw [p.restore sdiff_subset n hP,Finset.sdiff_sdiff_eq_self sub,p.with_branch x hP]
    omega
end
end Splits
end
-- NestedCuts
section
open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}
variable {h b : ℕ}
omit [DecidableEq α] in
theorem sum_sizes {R : Type} [AddCommMonoid R] (s : Finset α) (h : ℕ) (f : Finset α → R) :
    (∑ B ∈ s.powerset, if B.card=h then f B else 0)=∑ A ∈ s.powersetCard h,f A := by
  rw [powersetCard_eq_filter,sum_filter]
theorem cut_on_sub (_p : Good s W u) {A : Finset α} (_sub : A ⊆ s) (j : ℕ)
    (hj : 0< j) (js : j< A.card) (g : Record → ℝ) :
    mix A W (restrict s u A) j g =
    ∑ B ∈ s.powerset, if (B∩A).card=j then (u B:ℝ)*nu (B∩A) W g else 0 := by
  let f (B : Finset α) := if B.card=j then nu B W g else 0
  have k := grouped (cuts s u) id u A f
  rw [sum_cuts] at k
  unfold mix
  rw [← sum_sizes]
  have e : (∑ B ∈ A.powerset,if B.card=j then (restrict s u A B:ℝ)*nu B W g else 0)=
      (∑ B ∈ A.powerset,(sumAt (cuts s u) id u A B:ℝ)*f B) := by
    simp only [restrict,f,mul_ite,mul_zero]
  rw [e,k]
  have l : (∑ B ∈ cuts s u,(u B:ℝ)*f (B∩A))=
      ∑ B ∈ s.powerset,if (B∩A).card=j then (u B:ℝ)*nu (B∩A) W g else 0 := by
    rw [sum_cuts s u (fun B => f (B∩A))]
    simp only [f,mul_ite,mul_zero]
  rw [← l]
  refine sum_congr rfl fun B _ => ?_
  by_cases t : (B∩A).card=j
  · have eq : Proper A (B∩A) := ⟨card_pos.mp (by omega),inter_subset_right,
      fun z => by have := card_le_card z; omega⟩
    simp [eq]
  · simp [f,t]
theorem mix_erase (p : Good s W u) {D : Finset α} (_sub : D ⊆ s)
    (hj : 0< h) (js : h<(s\D).card) (g : Record → ℝ) :
    mix (s\D) W (restrict s u (s\D)) h g =
      ∑ B ∈ s.powerset,if (B\D).card=h then (u B:ℝ)*nu (B\D) W g else 0 := by
  rw [cut_on_sub p sdiff_subset _ hj js]
  refine sum_congr rfl fun B hB => ?_
  have z : B∩(s\D)=B\D := by
    ext x
    simp only [mem_inter,mem_sdiff]
    have k : x ∈ B → x ∈ s := fun m => (mem_powerset.mp hB) m
    tauto
  rw [z]
def Skip (s : Finset α) (u : Lengths α) (h b : ℕ) :=
  ∀ A ⊆ s, 0< u A → A.card ≤ h ∨ h+b ≤ A.card
theorem split_after {A D : Finset α} (ad : A ⊆ s) (dd : D ⊆ s)
    (n : D.card=b) (pos : 0< b) (sk : Skip s u h b) (g : Finset α → ℝ) :
    (if (A\D).card=h then (u A:ℝ)*g (A\D) else 0) =
      (if A.card=h ∧ D ⊆ s\A then (u A:ℝ)*g A else 0)+
      (if A.card=h+b ∧ D ⊆ A then (u A:ℝ)*g (A\D) else 0) := by
  by_cases z : 0< u A
  · have k : D ⊆ s\A ↔ Disjoint A D := by
      exact ⟨fun l => disjoint_left.mpr fun _ m t => (mem_sdiff.mp (l t)).2 m,
        fun l _ t => mem_sdiff.mpr ⟨dd t,fun m => disjoint_left.mp l m t⟩⟩
    have q : (A\D).card+(A∩D).card=A.card := card_sdiff_add_card_inter _ _
    have c := card_le_card (show A∩D ⊆ D from inter_subset_right)
    rcases sk A ad z with v|v
    · have f : (A\D).card=h ↔ A.card=h ∧ D ⊆ s\A := by
        rw [k,disjoint_iff_inter_eq_empty,← card_eq_zero]
        omega
      by_cases x : (A\D).card=h
      · obtain ⟨l,d⟩ := f.mp x
        rw [if_pos x,if_pos ⟨l,d⟩,if_neg (fun w => by omega : ¬(A.card=h+b ∧ D ⊆ A)),
          sdiff_eq_self_of_disjoint (k.mp d),add_zero]
      · rw [if_neg x,if_neg (mt f.mpr x),if_neg (fun w => by omega : ¬(A.card=h+b ∧ D ⊆ A)),zero_add]
    · have f : (A\D).card=h ↔ A.card=h+b ∧ D ⊆ A := by
        constructor
        · intro w
          have x := Finset.eq_of_subset_of_card_le
            (show A∩D ⊆ D from inter_subset_right) (by omega)
          exact ⟨by omega,x ▸ (show A∩D ⊆ A from inter_subset_left)⟩
        · rintro ⟨z,y⟩
          rw [card_sdiff_of_subset y];omega
      rw [if_neg (fun w => by omega : ¬(A.card=h ∧ D ⊆ s\A)),zero_add]
      simp only [f]
  · have w : u A=0 := by omega
    simp [w]
theorem subblock (s A : Finset α) (sub : A ⊆ s) (b : ℕ) (f : Finset α → ℝ) :
    (∑ D ∈ s.powersetCard b,if D ⊆ A then f D else 0)=∑ D ∈ A.powersetCard b,f D := by
  rw [← sum_filter]
  congr 1
  ext D
  simp only [mem_filter,mem_powersetCard]
  exact ⟨fun x => ⟨x.2,x.1.2⟩,fun x => ⟨⟨x.1.trans sub,x.2⟩,x.1⟩⟩
def edgeAfter (s : Finset α) (W u : Lengths α) (h b : ℕ) (F : Finset α → ℝ) (g : Record → ℝ) :=
  ∑ D ∈ s.powersetCard b,F D*mix (s\D) W (restrict s u (s\D)) h g
theorem nested (p : Good s W u) (hp : 0< h) (bp : 0< b) (sm : h+b< s.card)
    (sk : Skip s u h b) (F : Finset α → ℝ) (g : Record → ℝ) :
    edgeAfter s W u h b F g =
      (∑ A ∈ s.powersetCard h,(u A:ℝ)*(∑ D ∈ (s\A).powersetCard b,F D)*nu A W g)+
      ∑ B ∈ s.powersetCard (h+b),(u B:ℝ)*∑ D ∈ B.powersetCard b,F D*nu (B\D) W g := by
  let l (D A : Finset α) :=
    if A.card=h ∧ D ⊆ s\A then F D*((u A:ℝ)*nu A W g) else 0
  let r (D A : Finset α) :=
    if A.card=h+b ∧ D ⊆ A then F D*((u A:ℝ)*nu (A\D) W g) else 0
  trans ∑ D ∈ s.powersetCard b, ∑ A ∈ s.powerset, (l D A+r D A)
  · refine sum_congr rfl fun D hd => ?_
    obtain ⟨sub,e⟩ := mem_powersetCard.mp hd
    rw [mix_erase p sub hp (by rw [card_sdiff_of_subset sub];omega),mul_sum]
    refine sum_congr rfl fun A hA => ?_
    have k := split_after (mem_powerset.mp hA) sub e bp sk (fun A => nu A W g)
    simp only [l,r,k,mul_add,mul_ite,mul_zero]
  · rw [sum_comm,← sum_sizes s h,← sum_sizes s (h+b),← sum_add_distrib]
    refine sum_congr rfl fun A hA => ?_
    have sub := mem_powerset.mp hA
    rw [sum_add_distrib]
    congr 1
    · by_cases x : A.card=h
      · simp only [l,x,true_and,if_true]
        rw [subblock s (s\A) sdiff_subset,← sum_mul]
        ring
      · simp [x,l]
    · by_cases x : A.card=h+b
      · simp only [r,x,true_and,if_true]
        rw [subblock s A sub,mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      · simp [x,r]
end
end Splits
end
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}
section
variable {f : LossTest}
section
-- Eliminate
theorem Halves.skip (p : Halves s A B W u h m b) : Skip s u h b := by
  intro T a w
  by_cases l : T.card≤ h
  · exact .inl l
  have n := p.full
  have j := p.gap
  have k := card_sdiff_of_subset a
  have r := card_le_card a
  have e := p.peak.maximal (s\T) (by rwa [p.tree.complement a]) (by omega)
  right
  omega
theorem Halves.ordinary (p : Halves s A B W u h m b) (sub : C ⊆ A)
    (le : m≤ C.card) (off : C ∉ big A u m) :
    value A u C=W C := by
  symm
  refine p.join.left.through sub fun T hT k => ?_
  have e := p.bound T hT
  have eq := eq_of_subset_of_card_le k (e.trans le)
  subst T
  apply off
  rw [p.tops,mem_filter]
  exact ⟨hT,by omega⟩
theorem Halves.normal_center (p : Halves s A B W u h m b) (sub : D ⊆ A) (eq : D.card=b)
    (off : A\D ∉ big A u m) (f : LossTest) :
    lossMark s D W f=lossMark A D W f := by
  have free (P : Finset α) (pd : P ⊆ D) :
      value A u ((A\D)∪P)=W ((A\D)∪P) := by
    have c : (A\D).card=m := by
      rw [card_sdiff_of_subset sub,p.size,eq,← p.gap];omega
    have k : A\D ⊆ (A\D)∪P := subset_union_left
    refine p.ordinary (union_subset sdiff_subset (pd.trans sub))
      (c.ge.trans (card_le_card k)) fun z => off ?_
    exact (eq_of_subset_of_card_le k ((mem_big.mp z).2.2.le.trans c.ge)).symm ▸ z
  have lt := eq.trans_lt p.bt
  have bare := free ∅ (empty_subset D)
  rw [union_empty] at bare
  refine sum_congr rfl fun P hP => ?_
  have pd := mem_powerset.mp hP
  rw [p.length,p.lose_left sub lt,bare,p.restore sub lt pd,free P pd]
  congr 1 <;> omega
theorem Halves.normal_outer_length (p : Halves s A B W u h m b) (x : C ∈ big A u m)
    (sub : D ⊆ s\C) (sz : D.card≤ b) (off : ¬A\C ⊆ D) :
    W (s\D)=W ((s\C)\D)+(W C+u C) := by
  have dis : ∀ i, i∈C → i∉D := fun _ k y => (mem_sdiff.mp (sub y)).2 k
  have le : s\D=(C∪((A\C)\D))∪(B\D) := by
    ext i
    have j := dis i
    have l : i ∈ s ↔ i ∈ A ∨ i ∈ B := by rw [← mem_union,p.union]
    have k : i ∈ C → i ∈ A := fun r => (p.big_proper x).sub r
    simp only [mem_union,mem_sdiff,l]
    tauto
  have ri : (s\C)\D=((A\C)\D)∪(B\D) := by
    rw [p.outside x]
    ext
    simp only [mem_sdiff,mem_union]
    tauto
  have nx := Finset.sdiff_nonempty.mpr off
  have nb : (B\D).Nonempty := Finset.sdiff_nonempty.mpr (by
    intro r;have := card_le_card r;have := p.flip.size;have := p.bt;omega)
  have ls : (A\C)\D ⊆ A\C := sdiff_subset
  rw [le,ri,p.join.full _ (union_subset (p.big_proper x).sub (ls.trans sdiff_subset)) _
      sdiff_subset (nx.mono subset_union_right) nb,
    p.join.full _ (ls.trans sdiff_subset) _ sdiff_subset nx nb,p.with_branch x ls,p.within x ls]
  omega
theorem Halves.normal_outer (p : Halves s A B W u h m b) (x : C ∈ big A u m)
    (sub : D ⊆ s\C) (eq : D.card=b) (off : D≠A\C) (f : LossTest) :
    lossMark s D W f=lossMark (s\C) D W f := by
  have n : ¬A\C ⊆ D := fun k => off (eq_of_subset_of_card_le k
    (eq.le.trans (p.res_size x).ge)).symm
  refine sum_congr rfl fun P hP => ?_
  have pd := mem_powerset.mp hP
  have ke (T : Finset α) (pt : P ⊆ T) : (T\D)∪P=T\(D\P) := by
    ext i
    have t : i∈P → i∈T := fun a => pt a
    simp only [mem_union,mem_sdiff]
    tauto
  have k : D\P ⊆ D := sdiff_subset
  rw [ke s (pd.trans (sub.trans sdiff_subset)),ke (s\C) (pd.trans sub),
    p.extra_length x,p.normal_outer_length x sub eq.le n,
    p.normal_outer_length x (k.trans sub) ((card_le_card k).trans eq.le) (fun l => n (l.trans k))]
  congr 1 <;> omega
end
section
-- MarkedSums
omit [DecidableEq α] in
theorem sum_big {R : Type} [AddCommMonoid R] (s : Finset α) (u : Lengths α) (j : ℕ)
    (f : Finset α → R) (z : ∀ C ⊆ s,C.card=j → u C=0 → f C=0) :
    (∑ C ∈ s.powersetCard j,f C)=∑ C ∈ big s u j,f C := by
  symm
  refine sum_subset (fun C hC => ?_) ?_
  · obtain ⟨sub,_,sz⟩ := mem_big.mp hC
    exact mem_powersetCard.mpr ⟨sub,sz⟩
  · intro C hC off
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hC
    exact z C sub sz (Nat.eq_zero_of_not_pos fun k => off (mem_big.mpr ⟨sub,k,sz⟩))
theorem Good.opposite_sum {R : Type} [AddCommMonoid R] (p : Good s W u)
    {j : ℕ} (eq : s.card-m=j) (le : m ≤ s.card)
    (f : Finset α → R) (z : ∀ C ⊆ s,C.card=j → u C=0 → f C=0) :
    (∑ C ∈ s.powersetCard j,f C)=∑ C ∈ big s u m,f (s\C) := by
  subst j
  rw [complements s m le]
  apply sum_big
  intro C a k w
  apply z _ sdiff_subset
  · rw [card_sdiff_of_subset a,k]
  · rw [p.complement a,w]
def charge (D : Finset α) (u : Lengths α) (e : ℕ) (f : LossTest) :=
  packet D u 0 f-packet D u e f
def pulse (D : Finset α) (u : Lengths α) (e a : ℕ) (f : LossTest) :=
  (e:ℝ)*charge D u a f+(a:ℝ)*charge D u e f
def signal (A : Finset α) (u : Lengths α) (m e : ℕ) (f : LossTest) :=
  ∑ C ∈ big A u m,pulse (A\C) u e (u C) f
theorem Halves.center_sum (p : Halves s A B W u h m b) (z : OpenTest f) :
    (∑ D ∈ A.powersetCard b,lossMark s D W f)-
      nu A W (deleteTest h b f (fun _ => 1)) =
        ∑ C ∈ big A u m,charge (A\C) u (u C) f := by
  have l := delete_observed A W (b:=b) (by rw [p.size];exact p.bt.le) f (fun _ => 1)
  rw [p.size] at l
  simp only [nu_mass,mul_one] at l
  rw [l,← sum_sub_distrib]
  have k : A.card-m=b := by rw [p.size,← p.gap];omega
  rw [← k,complements A m (p.less.le.trans_eq p.size.symm)]
  rw [sum_big A u m _ (by
    intro C sub eq zero
    have r : (A\C).card=b := by rw [card_sdiff_of_subset sub,eq,k]
    have n : A\(A\C) ∉ big A u m := by
      rw [Finset.sdiff_sdiff_eq_self sub,mem_big,zero]
      simp
    exact sub_eq_zero.mpr (p.normal_center sdiff_subset r n _))]
  exact sum_congr rfl fun _ x => by rw [p.full_mark x z,p.center_mark x z];rfl
def outer (s C : Finset α) (W : Lengths α) (b : ℕ) (f : LossTest) (g : Record → ℝ) :=
  (∑ D ∈ (s\C).powersetCard b,lossMark s D W f*nu ((s\C)\D) W g)-
    nu (s\C) W (deleteTest (s\C).card b f g)
theorem Halves.outer_sum (p : Halves s A B W u h m b) (x : C ∈ big A u m)
    (z : OpenTest f) (g : Record → ℝ) :
    outer s C W b f g=charge (A\C) u (u A) f*nu B W g := by
  have k : A\C ∈ (s\C).powersetCard b := mem_powersetCard.mpr
    ⟨by rw [p.outside x];exact subset_union_left,p.res_size x⟩
  have l := (card_le_card (mem_powersetCard.mp k).1)
  rw [p.res_size x] at l
  rw [outer,delete_observed _ _ l,← sum_sub_distrib,sum_eq_single_of_mem _ k]
  · rw [p.full_mark x z,p.outer_mark x z,p.remove_rest x,← sub_mul];rfl
  · intro D hD n
    obtain ⟨a,c⟩ := mem_powersetCard.mp hD
    rw [p.normal_outer x a c n,sub_self]
end
section
-- Sequential
def sequenceTest (h b : ℕ) (f : LossTest) (g : Record → ℝ) :=
  deleteTest (h+h) b f (cutTest (h+h-b) h (fun _ => g))
def corrected (s : Finset α) (W u : Lengths α) (h b : ℕ) (f : LossTest) (g : Record → ℝ) :=
  nu s W (sequenceTest h b f g)-mix s W u (h+b) (deleteTest (h+b) b f g)
def centralPart (A : Finset α) (W : Lengths α) (h b : ℕ) (f : LossTest) :=
  nu A W (deleteTest h b f (fun _ => 1))
theorem Halves.before_after (p : Halves s A B W u h m b) (f : LossTest) (g : Record → ℝ) :
    corrected s W u h b f g =
      ((u A:ℝ)*(∑ D ∈ B.powersetCard b,lossMark s D W f)*nu A W g+
        (u B:ℝ)*(∑ D ∈ A.powersetCard b,lossMark s D W f)*nu B W g)+
       ∑ C ∈ big s u m,(u C:ℝ)*outer s C W b f g := by
  have n := p.full
  have i := p.gap
  have j := p.bt
  have hp : 0< h := by omega
  have a := delete_cut p.tree (b:=b) (by omega) hp (by omega) f g
  change _=edgeAfter s W u h b (fun D => lossMark s D W f) g at a
  rw [nested p.tree hp p.pos (by omega) p.skip] at a
  have r (H : Finset α → ℝ) (hz : ∀ C ⊆ s,u C=0 → H C=0) :
      (∑ C ∈ s.powersetCard h,H C)=H A+H B := by
    rw [← p.size,p.tree.halves p.edge _ hz,← p.right]
  rw [n] at a
  rw [corrected,sequenceTest,a,r _ (by intro C _ k;simp [k]),← p.right,← p.flip.right,
    add_sub_assoc,mix,← sum_sub_distrib,p.tree.opposite_sum (m:=m) (by omega) (by omega)
      _ (by intro C _ _ k;simp [k])]
  refine congrArg (_+·) (sum_congr rfl fun C hc => ?_)
  obtain ⟨sub,_,k⟩ := mem_big.mp hc
  have y : (s\C).card=h+b := by rw [card_sdiff_of_subset sub,k];omega
  rw [p.tree.complement sub,outer,y,mul_sub]
theorem Halves.segment (p : Halves s A B W u h m b) (z : OpenTest f) (g : Record → ℝ) :
    (u B:ℝ)*(∑ D ∈ A.powersetCard b,lossMark s D W f)*nu B W g+
      (∑ C ∈ big A u m,(u C:ℝ)*outer s C W b f g)=
       ((u A:ℝ)*centralPart A W h b f+signal A u m (u A) f)*nu B W g := by
  have r := p.center_sum z
  rw [p.central,eq_add_of_sub_eq r,signal,centralPart]
  have o : (∑ C ∈ big A u m,(u C:ℝ)*outer s C W b f g)=
      (∑ C ∈ big A u m,(u C:ℝ)*charge (A\C) u (u A) f)*nu B W g := by
    rw [sum_mul]
    exact sum_congr rfl fun _ hc => by rw [p.outer_sum hc z,mul_assoc]
  rw [o]
  simp only [pulse,sum_add_distrib,← mul_sum]
  ring
theorem Halves.sequential (p : Halves s A B W u h m b) (z : OpenTest f) (g : Record → ℝ) :
    corrected s W u h b f g =
       ((u A:ℝ)*centralPart A W h b f+signal A u m (u A) f)*nu B W g+
       ((u B:ℝ)*centralPart B W h b f+signal B u m (u B) f)*nu A W g := by
  rw [p.before_after,p.split_big,sum_union p.dis_big,← p.segment z,← p.flip.segment z]
  ring
theorem Halves.seq_equal (p : Halves s A B W u h m b)
    (q : Halves t A' B' V v h m b) (same : nu s W=nu t V)
    (left : nu A W=nu A' V) (right : nu B W=nu B' V)
    (z : OpenTest f) (g : Record → ℝ) :
    signal A u m (u A) f*nu B W g+signal B u m (u B) f*nu A W g=
      signal A' v m (v A') f*nu B W g+signal B' v m (v B') f*nu A W g := by
  have n := p.full.trans q.full.symm
  have l := p.bt
  have c : corrected s W u h b f g=corrected t V v h b f g := by
    rw [corrected,corrected,same,p.tree.transfer q.tree n same (h+b) (by omega)
        (by rw [p.full];omega)]
  have e := p.tree.edge_length q.tree n same p.edge q.edge
  have e' := p.tree.edge_length q.tree n same p.flip.edge q.flip.edge
  rw [p.sequential z,q.sequential z] at c
  simp only [centralPart,← left,← right,add_mul] at c
  have a : (u A:ℝ)=(v A':ℝ) := by rw [e]
  have a' : (u B:ℝ)=(v B':ℝ) := by rw [e']
  rw [a,a'] at c
  linarith
theorem Halves.seq_sum (p : Halves s A B W u h m b)
    (q : Halves t A' B' V v h m b) (same : nu s W=nu t V)
    (left : nu A W=nu A' V) (right : nu B W=nu B' V)
    (z : OpenTest f) :
    signal A u m (u A) f+signal B u m (u B) f=
      signal A' v m (v A') f+signal B' v m (v B') f := by
  simpa only [nu_mass,mul_one] using p.seq_equal q same left right z (fun _ => 1)
theorem Halves.seq_one (p : Halves s A B W u h m b)
    (q : Halves t A' B' V v h m b) (same : nu s W=nu t V)
    (left : nu A W=nu A' V) (right : nu B W=nu B' V) (ne : nu A W≠nu B W)
    (z : OpenTest f) :
    signal A u m (u A) f=signal A' v m (v A') f := by
  obtain ⟨g,hg⟩ := Function.ne_iff.mp ne
  apply mul_right_cancel₀ (sub_ne_zero.mpr hg)
  have r := p.seq_equal q same left right z g
  have l := congrArg (·*nu A W g) (p.seq_sum q same left right z)
  linarith
end
end
section
-- Paired
theorem nonunit (n : A.Nonempty) (u : Lengths α) : F A u-1≠0 := by
  intro e
  have h := congrArg Polynomial.natDegree (sub_eq_zero.mp e)
  rw [F_degree,Polynomial.natDegree_one] at h
  exact n.ne_empty (card_eq_zero.mp h)
theorem Halves.same_n (p : Halves s A B W u h m b) (q : Halves t A' B' V v h m b) :
    s.card=t.card := p.full.trans q.full.symm
theorem Halves.end_length (p : Halves s A B W u h m b) (q : Halves t A' B' V v h m b)
    (same : nu s W=nu t V) : u A=v A' :=
  p.tree.edge_length q.tree (p.same_n q) same p.edge q.edge
theorem Halves.product (p : Halves s A B W u h m b) (q : Halves t A' B' V v h m b)
    (same : nu s W=nu t V) :
    (child A u-1)*(child B u-1)=(child A' v-1)*(child B' v-1) := by
  rw [p.right,q.right]
  exact p.tree.edge_product q.tree (p.same_n q) same p.many p.edge q.edge
theorem Halves.by_sum [Nonempty β] (p : Halves s A B W u h m b) (q : Halves t A' B' V v h m b)
    (same : nu s W=nu t V) (r : child A u+child B u=child A' v+child B' v) :
    Same s u t v := by
  rw [p.right,q.right] at r
  exact p.tree.edge_finish q.tree (p.same_n q) same p.many p.edge q.edge r
theorem Halves.by_one [Nonempty β] (p : Halves s A B W u h m b) (q : Halves t A' B' V v h m b)
    (same : nu s W=nu t V) (one : child A u=child A' v) : Same s u t v := by
  have y := p.product q same
  rw [← one] at y
  have z : child A u-1≠0 := nonunit (p.tree.proper p.edge.1).1 _
  have l : child B u=child B' v := sub_left_inj.mp (mul_left_cancel₀ z y)
  exact p.by_sum q same (by rw [one,l])
theorem Halves.small_map [Nonempty α] [Nonempty β]
    (p : Halves s A B W u h m b) (q : Halves t A' B' V v h m b)
    (ih : Recover h) (left : nu A W=nu A' V) :
    Same A (restrict s u A) A' (restrict t v A') :=
  ih (p.tree.on_subset p.sub) (q.tree.on_subset q.sub) p.size q.size
    ((same_nu (p.size.trans q.size.symm)).mpr left)
structure Paired (s A B : Finset α) (W u : Lengths α)
    (t A' B' : Finset β) (V v : Lengths β) (h m b : ℕ) : Prop where
  p : Halves s A B W u h m b
  q : Halves t A' B' V v h m b
  same : nu s W=nu t V
  dx : Splits.D A u=Splits.D A' v
  dy : Splits.D B u=Splits.D B' v
  ne : Splits.D A u≠Splits.D B u
  left : nu A W=nu A' V
  right : nu B W=nu B' V
theorem Paired.flip (k : Paired s A B W u t A' B' V v h m b) :
    Paired s B A W u t B' A' V v h m b :=
  ⟨k.p.flip,k.q.flip,k.same,k.dy,k.dx,k.ne.symm,k.right,k.left⟩
theorem Paired.read (k : Paired s A B W u t A' B' V v h m b) (ne : nu A W≠nu B W)
    {f : LossTest} (z : OpenTest f) :
    signal A u m (u A) f=signal A' v m (u A) f := by
  have c := k.p.seq_one k.q k.same k.left k.right ne z
  rwa [← k.p.end_length k.q k.same] at c
end
section
variable {f : α → β}
section
-- Relabel
omit [DecidableEq α] in
theorem MapOn.injSub (a : MapOn s u t v f) (sub : A ⊆ s) : Set.InjOn f (↑A) :=
  fun _ hx _ hy k => a.inj (sub hx) (sub hy) k
omit [DecidableEq α] in
theorem MapOn.size_sub (a : MapOn s u t v f) (sub : A ⊆ s) : (A.image f).card=A.card :=
  card_image_of_injOn (a.injSub sub)
omit [DecidableEq α] in
theorem MapOn.sub_iff (a : MapOn s u t v f) (ha : A ⊆ s) (hb : B ⊆ s) :
    A.image f ⊆ B.image f ↔ A ⊆ B :=
  ⟨fun h _ k => a.reflect hb (ha k) (h (mem_image_of_mem f k)),image_subset_image⟩
omit [DecidableEq α] in
theorem MapOn.dis_iff (a : MapOn s u t v f) (ha : A ⊆ s) (hb : B ⊆ s) :
    Disjoint (A.image f) (B.image f) ↔ Disjoint A B := by
  rw [disjoint_left,disjoint_left]
  constructor
  · intro k x hx hy
    exact k (mem_image_of_mem f hx) (mem_image_of_mem f hy)
  · intro k y hy hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact k hx (a.reflect hb (ha hx) hz)
omit [DecidableEq α] in
theorem MapOn.sum_subsets (a : MapOn s u t v f) {R : Type} [AddCommMonoid R]
    (F : Finset α → R) (G : Finset β → R) (z : ∀ A ⊆ s,F A=G (A.image f)) :
    ∑ A ∈ s.powerset,F A=∑ B ∈ t.powerset,G B := by
  refine sum_bij (fun A _ => A.image f) ?_ ?_ ?_ (fun _ h => z _ (mem_powerset.mp h))
  · exact fun _ h => mem_powerset.mpr (a.on_sub (mem_powerset.mp h))
  · intro A ha B hb eq
    have x := mem_powerset.mp ha
    have y := mem_powerset.mp hb
    exact Finset.Subset.antisymm ((a.sub_iff x y).mp eq.le) ((a.sub_iff y x).mp eq.ge)
  · intro B hb
    refine ⟨s.filter (fun i => f i∈B),mem_powerset.mpr (filter_subset _ _),?_⟩
    ext i
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hx).2
    · intro hi
      have m := mem_powerset.mp hb hi
      rw [← a.onto] at m
      obtain ⟨x,hx,rfl⟩ := mem_image.mp m
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hi⟩)
theorem MapOn.root_eq (a : MapOn s u t v f) (ha : A ⊆ s) :
    root s u A=root t v (A.image f) := by
  rw [root_sum,root_sum]
  refine a.sum_subsets _ _ fun B hb => ?_
  simp only [a.dis_iff ha hb,a.eq B hb]
theorem MapOn.span_eq (a : MapOn s u t v f) (ha : A ⊆ s) :
    plain s u A=plain t v (A.image f) := by
  refine a.sum_subsets _ _ fun B hb => ?_
  simp only [a.dis_iff ha hb,a.sub_iff ha hb,a.eq B hb]
omit [DecidableEq α] in
theorem MapOn.polynomial (a : MapOn s u t v f) (z : ∀ A ⊆ s,W A=V (A.image f)) :
    gen s W=gen t V := by
  refine a.sum_subsets _ _ fun A ha => ?_
  rw [a.size_sub ha,z A ha]
theorem MapOn.F_eq (a : MapOn s u t v f) : F s u=F t v :=
  a.polynomial fun _ ha => a.root_eq ha
theorem Layout.from_root [Nonempty β] (l : Layout s W u) (r : Layout t V v) (h : F s u=F t v) :
    gen s W=gen t V := by
  obtain ⟨f,a⟩ := l.toGrove.unique r.toGrove h
  refine a.polynomial fun A ha => ?_
  rw [l.eq _ ha,r.eq _ (a.on_sub ha),a.span_eq ha]
end
end
end
end Splits
end
-- EdgeLoss
section
namespace EdgeLoss
noncomputable section
open Classical
def spike (u x : ℝ) : ℝ := if x = u then 1 else 0
def jump (e t u x : ℝ) : ℝ :=
  e * (spike u x - spike (u+t) x) + t * (spike u x - spike (u+e) x)
theorem vanish {e t u x : ℝ} (ep : 0 < e) (ht : 0 ≤ t) (h : x < u) :
    jump e t u x = 0 := by
  have a : x ≠ u := ne_of_lt h
  have b : x ≠ u+t := by linarith
  have c : x ≠ u+e := by linarith
  simp [jump, spike, a, b, c]
theorem start {e t : ℝ} (ep : 0 < e) (ht : 0 < t) (u : ℝ) :
    jump e t u u = e+t := by
  have b : u ≠ u+t := by linarith
  have c : u ≠ u+e := by linarith
  simp [jump, spike, b, c]
theorem identify {e t u t' u' : ℝ} (ep : 0 < e) (ht : 0 < t) (ht' : 0 < t')
    (h : ∀ x, jump e t u x = jump e t' u' x) :
    u=u' ∧ t=t' := by
  rcases lt_trichotomy u u' with l|l|l
  · have hx := h u
    rw [start ep ht, vanish ep ht'.le l] at hx
    linarith
  · subst u'
    have hx := h u
    rw [start ep ht,start ep ht'] at hx
    exact ⟨rfl,add_left_cancel hx⟩
  · have hx := h u'
    rw [start ep ht', vanish ep ht.le l] at hx
    linarith
theorem one_arm {ι : Type} (i : ι) (p p' : ι → ℝ)
    {e t u t' u' : ℝ} (ep : 0 < e) (ht : 0 < t) (ht' : 0 < t')
    (a : p i = 1) (a' : p' i = 1)
    (h : ∀ x j, jump e t u x * p j = jump e t' u' x * p' j) :
    u=u' ∧ t=t' ∧ p=p' := by
  obtain ⟨rfl,rfl⟩ := identify ep ht ht' (fun x => by simpa [a,a'] using h x i)
  refine ⟨rfl,rfl,?_⟩
  funext j
  have hx := h u j
  rw [start ep ht] at hx
  exact mul_left_cancel₀ (ne_of_gt (add_pos ep ht)) hx
def response (e l u v s p q x : ℝ) : ℝ :=
  jump e (l-s) (u+s) x * p + jump e s (v+(l-s)) x * q
theorem reflection {e l u v s r : ℝ} (ep : 0< e)
    (hs : 0 ≤ s) (lt : s< r) (hr : r ≤ l)
    (h : ∀ x, response e l u v s 1 1 x = response e l u v r 1 1 x) :
    s+r=l ∧ u=v := by
  have hp : 0< l-s := by linarith
  have rp : 0< r := by linarith
  have right : 0≤ l-r := by linarith
  have us : u+s< u+r := by linarith
  have vr : v+(l-r)< v+(l-s) := by linarith
  rcases lt_trichotomy (u+s) (v+(l-r)) with a|a|a
  · have eq := h (u+s)
    unfold response at eq
    rw [start ep hp, vanish ep hs (lt_trans a vr), vanish ep right us,
        vanish ep rp.le a] at eq
    linarith
  · have eq := h (u+s)
    unfold response at eq
    rw [start ep hp, vanish ep hs (by linarith : u+s< v+(l-s)),
        vanish ep right us, a, start ep rp] at eq
    constructor <;> linarith
  · have eq := h (v+(l-r))
    unfold response at eq
    rw [start ep rp, vanish ep hp.le a, vanish ep hs vr,
        vanish ep right (lt_trans a us)] at eq
    linarith
theorem endpoints {ι : Type} (i : ι) (p q : ι → ℝ)
    {e l u v s r : ℝ} (ep : 0< e) (hs : 0 ≤ s) (lt : s< r) (hr : r ≤ l)
    (pn : p i=1) (qn : q i=1)
    (h : ∀ x j, response e l u v s (p j) (q j) x =
       response e l u v r (p j) (q j) x) :
    s+r=l ∧ u=v ∧ p=q := by
  obtain ⟨dist,eq⟩ := reflection (u:=u) (v:=v) ep hs lt hr
    (fun x => by simpa [pn,qn] using h x i)
  refine ⟨dist,eq,?_⟩
  have rp : 0< r := by linarith
  have hp : 0< l-s := by linarith
  funext j
  have a := h (u+s) j
  unfold response at a
  rw [start ep hp, vanish ep hs (show u+s< v+(l-s) by linarith),
      vanish ep (show 0≤ l-r by linarith) (show u+s< u+r by linarith),
      show v+(l-r)=u+s by linarith, start ep rp, show l-s=r by linarith] at a
  simp only [zero_mul, add_zero, zero_add] at a
  exact mul_left_cancel₀ (ne_of_gt (add_pos ep rp)) a
end
end EdgeLoss
end
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}
section
open EdgeLoss RootBranch
section
-- ReadPacket
abbrev LossProbe := ℕ → ℕ → ℝ
def spot (x : ℝ) (j : LossProbe) : LossTest :=
  fun k w z => spike w x * (if k=0 then 0 else j k z)
theorem spot_open (x : ℝ) (j : LossProbe) : OpenTest (spot x j) := by
  intro w z; simp [spot]
def instances (A : Finset α) (u : Lengths α) (j : LossProbe) :=
  ∑ C ∈ A.powerset, if C.card=0 then 0 else j C.card (massRoot A u-root A u C)
def unitTest (b : ℕ) : LossProbe := fun k _ => if k=b then 1 else 0
theorem instances_mass (a : A.card=b) (pos : 0< b) (u : Lengths α) :
    instances A u (unitTest b)=1 := by
  rw [instances,sum_eq_single_of_mem A (mem_powerset.mpr (Finset.Subset.refl _))]
  · simp [unitTest,a,pos.ne']
  · intro T ht n
    have z := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht,n⟩)
    simp [unitTest,(z.trans_eq a).ne]
theorem instances_probe (A : Finset α) (u : Lengths α) (j : Probe) :
    instances A u (fun k w => j (term (massRoot A u-w) k))=j (F A u)-j 1 := by
  rw [F,gen,map_sum,instances]
  have ha : ∅ ∈ A.powerset := mem_powerset.mpr (empty_subset _)
  rw [← sum_erase_add _ _ ha,← sum_erase_add A.powerset (fun C => j (term (root A u C) C.card)) ha,
    root_empty,card_empty,if_pos rfl,add_zero,show term 0 0=1 by simp [term,Z],add_sub_cancel_right]
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨n,sub⟩ := mem_erase.mp hC
  have l : root A u C≤ massRoot A u := root_mono A u (mem_powerset.mp sub)
  rw [if_neg (mt card_eq_zero.mp n),Nat.sub_sub_self l]
theorem F_instances (r : massRoot A u=massRoot A' v) (y : instances A u=instances A' v) :
    F A u=F A' v := by
  apply probes;intro j
  suffices j (F A u)-j 1=j (F A' v)-j 1 by linarith
  rw [← instances_probe,← instances_probe,r,y]
theorem F_instances_sum (r : massRoot A u=massRoot A' v) (s : massRoot B u=massRoot A' v)
    (t : massRoot B' v=massRoot A' v)
    (y : ∀ j, instances A u j+instances B u j=instances A' v j+instances B' v j) :
    F A u+F B u=F A' v+F B' v := by
  apply probes;intro j
  rw [map_add,map_add]
  have l := y (fun k w => j (term (massRoot A' v-w) k))
  have c := instances_probe A u j
  have d := instances_probe B u j
  have e := instances_probe B' v j
  rw [r] at c
  rw [s] at d
  rw [t] at e
  rw [c,d,e,instances_probe] at l
  linarith
theorem packet_spot (A : Finset α) (u : Lengths α) (a : ℕ) (x : ℝ) (j : LossProbe) :
    packet A u a (spot x j)=spike ((massRoot A u:ℝ)+a) x * instances A u j := by
  simp [packet,instances,spot,mul_sum]
theorem pulse_spot (A : Finset α) (u : Lengths α) (e a : ℕ) (x : ℝ) (j : LossProbe) :
    pulse A u e a (spot x j)=EdgeLoss.jump e a (massRoot A u) x * instances A u j := by
  simp only [pulse,charge,packet_spot,EdgeLoss.jump,Nat.cast_zero,add_zero]
  ring
theorem strip_shift (A : Finset α) (u : Lengths α) {C : Finset α}
    (sub : C ⊆ A) (ne : C.Nonempty) :
    root A u C=root A (strip A u) C+u A := by
  by_cases z : 0< u A
  · have h := root_stem z sub ne
    omega
  have n : u A=0 := by omega
  have q : strip A u=u := by
    funext B
    by_cases k : B=A <;> simp [strip,k,n]
  rw [q,n,add_zero]
theorem strip_mass (n : A.Nonempty) (u : Lengths α) :
    massRoot A u=massRoot A (strip A u)+u A := strip_shift _ _ (Finset.Subset.refl _) n
theorem strip_instances (A : Finset α) (u : Lengths α) : instances A u=instances A (strip A u) := by
  funext j
  refine sum_congr rfl fun C hC => ?_
  rcases C.eq_empty_or_nonempty with e|n
  · simp [e]
  have k := mem_powerset.mp hC
  rw [strip_mass (n.mono k),strip_shift _ _ k n,Nat.add_sub_add_right]
end
end
section
variable {r : Lengths α} {w : Lengths β} {f : α → β}
section
-- Placement
structure Placed (A : Finset α) (W u r : Lengths α) (m : ℕ) : Prop where
  good : Good A W r
  form : Layout A W (strip A u)
  fit : Bound A (strip A u) m
  le : 2*m ≤ A.card
  zero : u ∅=0
theorem Halves.placed (p : Halves s A B W u h m b) (low : m≤ b) :
    Placed A W u (restrict s u A) m :=
  ⟨p.tree.on_subset p.sub,p.join.left,p.bound,
    by have := p.gap;have := p.size;omega,p.tree.zero⟩
theorem Placed.smaller (p : Placed A W u r m) (sub : C ⊆ A) (pos : 0< u C) (n : C≠A) :
    C.card≤ m := by
  obtain ⟨T,g,k⟩ := above sub (show 0< strip A u C by rwa [strip,if_neg n])
  exact (card_le_card k).trans (p.fit T g)
theorem Placed.edge_sum (p : Placed A W u r m) (k : Proper A C) :
    r C=u C+u (A\C) := by
  rw [(p.form.project p.good).project _ k,unstrip k (Finset.Subset.refl _),
    unstrip k.opp (Finset.Subset.refl _)]
theorem Placed.agree (p : Placed A W u r m) (sub : C ⊆ A) (small : C.card*2< A.card) :
    u C=r C := by
  rcases C.eq_empty_or_nonempty with e|n
  · rw [e,p.zero,p.good.zero]
  have q : Proper A C := ⟨n,sub,fun z => by have := card_le_card z;omega⟩
  rw [p.edge_sum q]
  have z : u (A\C)=0 := by
    by_contra h
    have i := p.smaller (C:=A\C) sdiff_subset (Nat.pos_of_ne_zero h)
      (Finset.ssubset_iff_subset_ne.mp q.opp.2).2
    rw [card_sdiff_of_subset sub] at i
    have := p.le
    omega
  rw [z,add_zero]
theorem Placed.fixed (p : Placed A W u r m) (c : Central A r) :
    child A u=F A (short A r) := by
  apply F_congr
  intro T hT
  by_cases a : T=A
  · simp [a,strip,short,p.good.top]
  rw [strip,if_neg a,short]
  split
  · exact p.agree hT ‹_›
  · rename_i j
    by_contra z
    have e := p.smaller hT (Nat.pos_of_ne_zero z) a
    have l := p.le
    have q : Proper A T := ⟨p.form.nonempty (by rw [strip,if_neg a];exact Nat.pos_of_ne_zero z),
      Finset.ssubset_iff_subset_ne.mpr ⟨hT,a⟩⟩
    exact c T ⟨by rw [p.edge_sum q];omega,by omega⟩
theorem MapOn.balanced (a : MapOn A r A' w f) (g : Good A W r) (h : Balanced A r C) :
    Balanced A' w (C.image f) := by
  have x := (g.proper h.1).sub
  exact ⟨h.1.trans_eq (a.eq _ x),by rw [a.size_sub x,h.2,a.size]⟩
theorem Placed.common_center (p : Placed A W u r m) (q : Placed A' V v w m)
    (c : Central A r) (law : nu A W=nu A' V) (a : MapOn A r A' w f) :
    child A u=child A' v := by
  rw [p.fixed c,q.fixed (p.good.central_transfer q.good a.size law c)]
  apply MapOn.F_eq (f:=f)
  refine ⟨a.inj,a.onto,fun T k => ?_⟩
  simp only [short,a.size_sub k,a.size,a.eq T k]
theorem Placed.internal_size (p : Placed A W u r m) (x : Balanced A r C) :
    C.card=m := by
  have k := p.good.proper x.1
  have e := p.edge_sum k
  have a := x.1
  have i := x.2
  have l := p.le
  by_cases z : 0< u C
  · have := p.smaller k.sub z (Finset.ssubset_iff_subset_ne.mp k.2).2
    omega
  have y := p.smaller (C:=A\C) sdiff_subset (by omega) (Finset.ssubset_iff_subset_ne.mp k.opp.2).2
  rw [p.good.half_card x] at y
  omega
theorem Placed.apart (p : Placed A W u r m) (x : Balanced A r C) :
    Apart C (A\C) (strip A u) := by
  have k := p.good.proper x.1
  have e := p.edge_sum k
  have a := x.1
  have t := p.internal_size x
  have t' := p.internal_size (p.good.bisect x)
  refine ⟨disjoint_sdiff_self_right,?_⟩
  intro T sub w
  rw [union_sdiff_of_subset k.sub] at sub
  obtain ⟨R,j,d⟩ := above sub w
  have l := (card_le_card d).trans (p.fit _ j)
  by_cases c : 0< u C
  · have z : 0< strip A u C := by rwa [unstrip k (Finset.Subset.refl _)]
    rcases p.form.nest _ sub w _ k.sub z with h|h|h
    · exact .inl h
    · exact .inl (eq_of_subset_of_card_le h (by omega)).ge
    · exact .inr fun _ hT => mem_sdiff.mpr ⟨sub hT,disjoint_left.mp h hT⟩
  have z : 0< strip A u (A\C) := by rw [unstrip k.opp (Finset.Subset.refl _)];omega
  rcases p.form.nest _ sub w _ k.opp.sub z with h|h|h
  · exact .inr h
  · exact .inr (eq_of_subset_of_card_le h (by omega)).ge
  · refine .inl (fun _ hT => ?_)
    by_contra n
    exact disjoint_left.mp h hT (mem_sdiff.mpr ⟨sub hT,n⟩)
theorem Placed.mul (p : Placed A W u r m) (x : Balanced A r C) :
    child A u=F C u*F (A\C) u := by
  have k := p.good.proper x.1
  have e := (p.apart x).F_mul p.form.empty
  rw [union_sdiff_of_subset k.sub,F_congr (s:=C) (fun _ sub => unstrip k sub),
      F_congr (s:=A\C) (fun _ sub => unstrip k.opp sub)] at e
  exact e
end
end
end
end Splits
end
-- JointProduct
section
open Polynomial
namespace JointProduct
noncomputable section
variable {R : Type} [CommRing R] [IsDomain R]
theorem label (a b d f d' f' : R) (ab : a≠b)
    (s : d+f=d'+f') (m : d*b+f*a=d'*b+f'*a) :
    d=d' ∧ f=f' := by
  apply BalancedDepth.recover_half a b _ _ _ _ ab s
  calc
    _ = d*b+f*a := by ring
    _ = _ := m
    _ = _ := by ring
theorem equal_mark (a b d f u : R) (ab : a≠b)
    (hn : u≠0) (h : a=d+u) (k : b=f+u) : d*b≠f*a := by
  intro e
  have z : (d-f)*u=0 := by
    calc
      _ = d*b - f*a := by rw [h,k]; ring
      _ = 0 := sub_eq_zero.mpr e
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right hn)
  exact ab (by rw [h,k,eq])
theorem scored {ι : Type*} (score : R → ι) (A B A' B' X Y : R)
    (xn : X≠0) (yn : Y≠0)
    (full : A*B=A'*B') (outside : X*B+Y*A = X*B'+Y*A')
    (tag : score (X*B) ≠ score (Y*A')) : A=A' ∧ B=B' := by
  have m : (X*B)*(Y*A)=(X*B')*(Y*A') := by
    calc
      _ = X*Y*(A*B) := by ring
      _ = _ := by rw [full]
      _ = _ := by ring
  rcases BalancedDepth.pair _ _ _ _ outside m with h|h
  · exact ⟨mul_left_cancel₀ yn h.2, mul_left_cancel₀ xn h.1⟩
  · exact (tag (congrArg score h.1)).elim
theorem one (A B A' B' X e : R) (bn : B ≠ 0) (xn : X ≠ 0) (en : e ≠ 0)
    (full : A*B=A'*B') (outside : e*(X*B)=e*(X*B')) : A=A' ∧ B=B' := by
  have b := mul_left_cancel₀ xn (mul_left_cancel₀ en outside)
  rw [← b] at full
  exact ⟨mul_right_cancel₀ bn full,b⟩
def position (A B H : R[X]) (l r : R) := C l * A + C r * B + H
omit [IsDomain R] in
theorem vary (A B H : R[X]) (a b l r l' r' : R)
    (dep : l*a+r*b=l'*a+r'*b) :
    C b*(position A B H l r - position A B H l' r') =
      C (l-l') * (C b*A-C a*B) := by
  have h : C l*C a+C r*C b=C l'*C a+C r'*C b := by
    simpa only [map_add,map_mul] using congrArg (C : R →+* R[X]) dep
  unfold position
  rw [map_sub]
  linear_combination B * h
theorem two_positions (A B H : R[X]) (a b l r u v l' r' u' v' : R)
    (bn : b≠0) (first : l*a+r*b=l'*a+r'*b) (second : u*a+v*b=u'*a+v'*b)
    (prod : position A B H l r * position A B H u v =
       position A B H l' r' * position A B H u' v')
    (h : ℕ) (c : R) (cn : c≠0)
    (top : (position A B H u v).coeff h = c)
    (top' : (position A B H l' r').coeff h = c) :
    (position A B H l r=position A B H l' r' ∧
       position A B H u v=position A B H u' v') ∨
    (position A B H l r=position A B H u' v' ∧
       position A B H u v=position A B H l' r') := by
  apply BalancedDepth.pair _ _ _ _ _ prod
  have f := vary A B H _ _ _ _ _ _ first
  have g := vary A B H _ _ _ _ _ _ second
  have n : (C b : R[X]) ≠ 0 := by simpa using bn
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ n
  rw [mul_zero]
  rw [show position A B H l r + position A B H u v -
          (position A B H l' r' + position A B H u' v') =
          (position A B H l r - position A B H l' r') +
          (position A B H u v - position A B H u' v') by ring,
      mul_add, f,g, ← add_mul]
  by_cases z : C b*A-C a*B=0
  · rw [z,mul_zero]
  have hh : (C (l-l') * position A B H u v +
       C (u-u') * position A B H l' r') * (C b*A-C a*B) = 0 := by
    calc
      _ = (C (l-l')*(C b*A-C a*B)) * position A B H u v +
          (C (u-u')*(C b*A-C a*B)) * position A B H l' r' := by ring
      _ = C b*(position A B H l r * position A B H u v -
          position A B H l' r' * position A B H u' v') := by rw [← f,← g]; ring
      _ = 0 := by rw [prod,sub_self,mul_zero]
  have he := congrArg (fun p : R[X] => p.coeff h) ((mul_eq_zero.mp hh).resolve_right z)
  simp only [coeff_add,coeff_C_mul,top,top',coeff_zero,← add_mul] at he
  rw [← map_add,(mul_eq_zero.mp he).resolve_right cn, map_zero, zero_mul]
end
end JointProduct
end
-- Positions
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}
open RootBranch EdgeLoss
variable {r : Lengths α} {w : Lengths β} {f : α → β}
theorem MapOn.mass (a : MapOn s u t v f) : massRoot s u=massRoot t v := by
  rw [massRoot,massRoot,a.root_eq (Finset.Subset.refl _),a.onto]
theorem MapOn.instances (a : MapOn s u t v f) : Splits.instances s u=Splits.instances t v := by
  funext j
  refine a.sum_subsets _ _ fun T hT => ?_
  rw [a.size_sub hT,a.mass,a.root_eq hT]
theorem Placed.local_map (p : Placed A W u r m) (q : Placed A' V v w m)
    (x : Balanced A r C) (a : MapOn A r A' w f) :
    MapOn C (strip C u) (C.image f) (strip (C.image f) v) f := by
  have sub := (p.good.proper x.1).sub
  refine ⟨a.injSub sub,rfl,?_⟩
  intro T k
  by_cases z : T=C
  · simp [z,strip]
  have l := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨k,z⟩)
  have eq := x.2
  have e := a.size_sub (k.trans sub)
  have d := a.size_sub sub
  have i : T.image f≠C.image f := fun t => by rw [t,d] at e;omega
  rw [strip,strip,if_neg z,if_neg i,p.agree (k.trans sub) (by omega),a.eq T (k.trans sub),
    q.agree (a.on_sub (k.trans sub)) (by rw [← a.size];omega)]
theorem Placed.sum_sides (p : Placed A W u r m) (x : Balanced A r C)
    (e : ℕ) (j : LossTest) :
    signal A u m e j=pulse C u e (u (A\C)) j+pulse (A\C) u e (u C) j := by
  have k := p.good.proper x.1
  let y (T : Finset α) := pulse (A\T) u e (strip A u T) j
  have z (T : Finset α) (n : strip A u T=0) : y T=0 := by simp [y,n,pulse,charge]
  have t := p.internal_size x
  have b : (∑ T ∈ A.powersetCard C.card,y T)=y C+y (A\C) := by
    apply p.good.halves x
    intro T sub d
    apply z
    rcases T.eq_empty_or_nonempty with h|h
    · rw [h,p.form.empty]
    by_cases l : T=A
    · simp [l,strip]
    have pr : Proper A T := ⟨h,Finset.ssubset_iff_subset_ne.mpr ⟨sub,l⟩⟩
    rw [unstrip pr (Finset.Subset.refl _)]
    rw [p.edge_sum pr] at d
    omega
  rw [t,sum_big A u m y (by intro T _ _ n;exact z _ (by simp [strip,n]))] at b
  have e' : signal A u m e j=∑ T ∈ big A u m,y T := by
    refine sum_congr rfl fun T hT => ?_
    obtain ⟨_,_,sz⟩ := mem_big.mp hT
    have n : T≠A := by
      intro l;rw [l] at sz;have := k.lt;omega
    simp [y,strip,n]
  rw [e',b]
  simp only [y,unstrip k (Finset.Subset.refl _),unstrip k.opp (Finset.Subset.refl _),
    Finset.sdiff_sdiff_eq_self k.sub,add_comm]
theorem F_with_stem (A : Finset α) (u : Lengths α) :
    F A u=1+Z (u A)*(child A u-1) :=
  gen_stem _ _ _ _ (root_empty _ _) (root_empty _ _) fun _ k n =>
    (strip_shift _ _ k n).trans (Nat.add_comm _ _)
def across (X Y : P) (l i : ℕ) :=
  (1+Z i*(X-1))*(1+Z (l-i)*(Y-1))
def anchor (C : Finset α) (u : Lengths α) := massRoot C (strip C u)
def packetFn (C : Finset α) (u : Lengths α) := instances C (strip C u)
def AtPlace (A : Finset α) (u : Lengths α) (m : ℕ) (C D : Finset β) (v : Lengths β) (l i : ℕ) :=
  i≤ l ∧ child A u=across (child C v) (child D v) l i ∧
    ∀ (e : ℕ) (x : ℝ) (j : LossProbe),
    signal A u m e (spot x j)=response e l (anchor C v) (anchor D v) i
      (packetFn C v j) (packetFn D v j) x
theorem Placed.coordinates (p : Placed A W u r m) (q : Placed A' V v w m)
    (x : Balanced A r C) (a : MapOn A r A' w f) :
    ∃ i, AtPlace A' v m C (A\C) u (r C) i := by
  have k := (p.good.proper x.1).sub
  have y := a.balanced p.good x
  have z := q.good.proper y.1
  have g := p.local_map q x a
  have d := p.local_map q (p.good.bisect x) a
  rw [a.diff k] at d
  have dist : r C=v (C.image f)+v (A'\C.image f) := by rw [a.eq C k,q.edge_sum z]
  refine ⟨v (C.image f),by omega,?_,?_⟩
  · rw [q.mul y,F_with_stem,F_with_stem (A'\_),across,dist,Nat.add_sub_cancel_left]
    unfold child
    rw [g.F_eq,d.F_eq]
  · intro e ξ j
    rw [q.sum_sides y,pulse_spot,pulse_spot,strip_mass z.1,strip_mass z.opp.1,
      strip_instances (C.image f) v,strip_instances (A'\C.image f) v,
      ← g.mass,← d.mass,← g.instances,← d.instances,dist]
    simp only [response,anchor,packetFn,Nat.cast_add,add_sub_cancel_left]
end
end Splits
end
-- Major
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}
structure Major (s A B C : Finset α) (W u : Lengths α) (h m b : ℕ) : Prop
    extends Halves s A B W u h m b where
  high : b< m
  mem : C ∈ big A u m
theorem Major.st (x : Major s A B C W u h m b) : 0< u C := (mem_big.mp x.mem).2.1
theorem Major.cs (x : Major s A B C W u h m b) : C.card=m := (mem_big.mp x.mem).2.2
theorem Major.subA (x : Major s A B C W u h m b) : C ⊆ A := (mem_big.mp x.mem).1
theorem Major.cs_sub (x : Major s A B C W u h m b) : C ⊆ s := x.subA.trans x.sub
theorem Major.unique (x : Major s A B C W u h m b) : big A u m={C} := by
  ext T
  rw [mem_singleton]
  refine ⟨fun l => ?_,fun k => by rw [k];exact x.mem⟩
  by_contra n
  have d := x.join.left.toGrove.disj (x.arm l) (x.arm x.mem) n
  have i := card_le_card (union_subset (mem_big.mp l).1 x.subA)
  rw [card_union_of_disjoint d,x.cs,(mem_big.mp l).2.2,x.size] at i
  have := x.gap
  have := x.high
  omega
theorem Major.out_size (x : Major s A B C W u h m b) : (s\C).card=h+b := by
  rw [card_sdiff_of_subset x.cs_sub,x.cs,x.full]
  have := x.gap
  omega
theorem Major.own (x : Major s A B C W u h m b) (e : ℕ) (z : ℝ) (j : LossProbe) :
    signal A u m e (spot z j)=EdgeLoss.jump e (u C) (massRoot (A\C) u) z * instances (A\C) u j := by
  rw [signal,x.unique,sum_singleton,pulse_spot]
theorem Major.weight (x : Major s A B C W u h m b) :
    instances (A\C) u (unitTest b)=1 := instances_mass (x.res_size x.mem) x.pos _
theorem Major.presence (x : Major s A B C W u h m b) :
    0< signal A u m (u A) (spot (massRoot (A\C) u) (unitTest b)) := by
  have a : (0:ℝ)< u A := by exact_mod_cast x.edge.1
  have c : (0:ℝ)< u C := by exact_mod_cast x.st
  rw [x.own,x.weight,mul_one,EdgeLoss.start a c]
  exact add_pos a c
theorem Major.both (x : Major s A B C W u h m b) (y : Major s B A D W u h m b) :
    big s u m={C,D} := by
  rw [x.split_big,x.unique,y.unique,singleton_union]
theorem Major.diff (x : Major s A B C W u h m b) (y : Major s B A D W u h m b) : C≠D := by
  intro n
  exact disjoint_left.mp x.dis_big x.mem (n.symm ▸ y.mem)
theorem Halves.out_mix (p : Halves s A B W u h m b) (g : Record → ℝ) :
    mix s W u (h+b) g=∑ T ∈ big s u m,(u T:ℝ)*nu (s\T) W g := by
  have := p.gap
  have := p.full
  rw [mix,p.tree.opposite_sum (m:=m) (by omega) (by omega)
    _ (by intro T _ _ z;simp [z])]
  exact sum_congr rfl fun _ hT => by rw [p.tree.complement (mem_big.mp hT).1]
theorem Major.double_out (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (g : Record → ℝ) :
    mix s W u (h+b) g=(u C:ℝ)*nu (s\C) W g+(u D:ℝ)*nu (s\D) W g := by
  rw [x.out_mix,x.both y,sum_pair (x.diff y)]
theorem Major.only_out (x : Major s A B C W u h m b) (z : big B u m=∅) (g : Record → ℝ) :
    mix s W u (h+b) g=(u C:ℝ)*nu (s\C) W g := by
  rw [x.out_mix,x.split_big,x.unique,z,union_empty,sum_singleton]
theorem Halves.mix_eq (p : Halves s A B W u h m b) (q : Halves t A' B' V v h m b)
    (same : nu s W=nu t V) : mix s W u (h+b)=mix t V v (h+b) := by
  have := p.bt
  exact p.tree.transfer q.tree (p.same_n q) same _ (by omega) (by rw [p.full];omega)
theorem Good.restored (p : Good s W u) (k : Proper s C) (sub : D ⊆ C) :
    W ((s\C)∪D)=W (s\C)+root C u D := by
  have a := p.deletion k.2
  have b := p.deletion (b:=C\D) ⟨sdiff_subset.trans k.sub,fun z => k.2.2 (z.trans sdiff_subset)⟩
  have z : s\(C\D)=(s\C)∪D := by
    ext i
    have r : i∈D → i∈s := fun h => k.sub (sub h)
    simp only [mem_sdiff,mem_union]
    tauto
  rw [z] at b
  have g := root_plus C u D
  rw [gap_eq] at g
  omega
end
end Splits
end
-- Bridge
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}
open RootBranch Polynomial
def partTerm (W : Lengths α) (A : Finset α) := if A=∅ then 0 else term (W A) A.card
theorem partial_sum (s : Finset α) (z : W ∅=0) :
    (∑ A ∈ s.powerset,partTerm W A)=gen s W-1 := by
  have k : ∅ ∈ s.powerset := mem_powerset.mpr (empty_subset _)
  rw [gen,← sum_erase_add _ _ k,← sum_erase_add s.powerset (fun A => term (W A) A.card) k,
    z,card_empty,show term 0 0=1 by simp [term],add_sub_cancel_right]
  rw [show partTerm W ∅=0 by simp [partTerm],add_zero]
  refine sum_congr rfl fun T ht => ?_
  rw [partTerm,if_neg (mem_erase.mp ht).1]
theorem bridge_gen {r : Lengths α} {e : ℕ} (dis : Disjoint A B) (z : W ∅=0) (l : u ∅=0)
    (d : r ∅=0) (cross : ∀ X ⊆ A,∀ Y ⊆ B,X.Nonempty → Y.Nonempty → W (X∪Y)=u X+e+r Y) :
    gen (A∪B) W=gen A W+gen B W-1+Z e*((gen A u-1)*(gen B r-1)) := by
  have k (X : Finset α) (hx : X ⊆ A) (Y : Finset α) (hy : Y ⊆ B) :
      term (W (X∪Y)) (X∪Y).card=(if Y=∅ then term (W X) X.card else 0)+
        (if X=∅ then partTerm W Y else 0)+Z e*(partTerm u X*partTerm r Y) := by
    rcases X.eq_empty_or_nonempty with a|nx
    · subst X
      by_cases b : Y=∅ <;> simp [partTerm,b]
    rcases Y.eq_empty_or_nonempty with b|ny
    · simp [b,partTerm]
    simp only [partTerm,if_neg nx.ne_empty,if_neg ny.ne_empty,cross X hx Y hy nx ny,
      card_union_of_disjoint (dis.mono hx hy),zero_add]
    rw [term_add,term,term,term,Z_add]
    ring
  conv => lhs;rw [gen,sum_pairs dis]
  trans ∑ X ∈ A.powerset,∑ Y ∈ B.powerset,((if Y=∅ then term (W X) X.card else 0)+
        (if X=∅ then partTerm W Y else 0)+Z e*(partTerm u X*partTerm r Y))
  · exact sum_congr rfl fun _ hx => sum_congr rfl fun _ hy =>
      k _ (mem_powerset.mp hx) _ (mem_powerset.mp hy)
  simp_rw [sum_add_distrib]
  rw [sum_comm (s:=A.powerset) (t:=B.powerset) (f:=fun X Y => if X=∅ then partTerm W Y else 0)]
  simp only [sum_ite_eq',mem_powerset,empty_subset,if_true,← mul_sum,← sum_mul,partial_sum _ z,
    partial_sum _ l,partial_sum _ d]
  rw [← add_sub_assoc]
  rfl
theorem Major.exterior (x : Major s A B C W u h m b) :
    gen (s\C) W=gen (A\C) W+gen B W-1+Z (u A)*((F (A\C) u-1)*(child B u-1)) := by
  rw [x.outside x.mem]
  refine bridge_gen (x.dis.mono_left sdiff_subset) x.layout.zero (root_empty _ _) (root_empty _ _)
    (fun P hP Q hQ pn qn => ?_)
  rw [x.join.full _ (hP.trans sdiff_subset) _ hQ pn qn,x.within x.mem hP]
  rfl
theorem Major.internal (x : Major s A B C W u h m b) (y : Major s B A D W u h m b) :
    gen ((A\C)∪(B\D)) W=gen (A\C) W+gen (B\D) W-1+
      Z (u A)*((F (A\C) u-1)*(F (B\D) u-1)) := by
  refine bridge_gen (x.dis.mono sdiff_subset sdiff_subset) x.layout.zero
    (root_empty _ _) (root_empty _ _) (fun P hP Q hQ pn qn => ?_)
  rw [x.join.full _ (hP.trans sdiff_subset) _ (hQ.trans sdiff_subset) pn qn,
    x.within x.mem hP,y.within y.mem hQ]
theorem Major.same_exterior [Nonempty β]
    (x : Major s A B C W u h m b) (a : Major t A' B' C' V v h m b)
    (same : nu s W=nu t V) (right : nu B W=nu B' V) (sm : F (A\C) u=F (A'\C') v)
    (ex : gen (s\C) W=gen (t\C') V) : Same s u t v := by
  have z := (x.residual x.mem).from_root (a.residual a.mem) sm
  have k := gen_eq (x.flip.size.trans a.flip.size.symm) right
  rw [x.exterior,a.exterior,← z,← k,← sm,← x.end_length a.toHalves same] at ex
  apply x.flip.by_one a.flip same
  exact sub_left_inj.mp (mul_left_cancel₀ (nonunit (x.res_nonempty x.mem) u)
    (mul_left_cancel₀ (Z_ne _) (add_left_cancel ex)))
theorem Major.single [Nonempty β] (x : Major s A B C W u h m b)
    (a : Major t A' B' C' V v h m b)
    (same : nu s W=nu t V) (right : nu B W=nu B' V)
    (off : big B u m=∅) (off' : big B' v m=∅) (sm : F (A\C) u=F (A'\C') v) :
    Same s u t v := by
  have k (g : Record → ℝ) := congrFun (x.mix_eq a.toHalves same) g
  simp only [x.only_out off,a.only_out off'] at k
  have z := k (fun _ => 1)
  simp only [nu_mass,mul_one] at z
  have l : (u C:ℝ)≠0 := by exact_mod_cast x.st.ne'
  have h : nu (s\C) W=nu (t\C') V := by
    funext g
    exact mul_left_cancel₀ l ((k g).trans (by rw [z]))
  exact x.same_exterior a same right sm (gen_eq (x.out_size.trans a.out_size.symm) h)
end
end Splits
end
-- Plot
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
structure Plot (s : Finset α) (W d : Lengths α) (m : ℕ) : Prop where
  lay : Layout s W d
  bound : Bound s d m
  valid : ∃ u, Good s W u
def rest (s : Finset α) (J : Finset (Finset α)) := s\gather J
theorem Peak.plot (x : Peak s u m) (g : Good s W u) (c : Central s u) :
    Plot s W (short s u) m :=
  ⟨g.layout (g.centroid (by have := x.pos;have := x.minor;omega) c),x.bound,u,g⟩
theorem Plot.width (p : Plot s W d m) (a : A ⊆ s) (z : 0< d A) : A.card≤ m := by
  obtain ⟨T,h,i⟩ := above a z
  exact (card_le_card i).trans (p.bound T h)
theorem Plot.large (p : Plot s W d m) (a : A ⊆ s) (z : m< A.card) : W A=root s d A :=
  p.lay.large a fun _ k => (p.bound _ k).trans_lt z
theorem Plot.off (p : Plot s W d m) (a : A ⊆ s) (z : m< A.card) : d A=0 :=
  Nat.eq_zero_of_not_pos fun k => z.not_ge (p.width a k)
theorem Plot.tops (p : Plot s W d m) :
    big s d m=(arms s d).filter fun A => A.card=m := by
  ext T
  rw [mem_big,mem_filter]
  constructor
  · rintro ⟨a,z,e⟩
    obtain ⟨b,hb,sub⟩ := above a z
    have w := eq_of_subset_of_card_le sub ((p.bound b hb).trans_eq e.symm)
    exact ⟨w.symm ▸ hb,e⟩
  · rintro ⟨x,y⟩;exact ⟨arm_sub x,arm_pos x,y⟩
theorem Plot.to_arms (p : Plot s W d m) : big s d m ⊆ Splits.arms s d := by
  rw [p.tops];exact filter_subset _ _
theorem Plot.grove (p : Plot s W d m) : Grove s d := p.lay.toGrove
theorem Plot.remainder (p : Plot s W d m) (sub : J ⊆ arms s d) :
    rest s J=gather (arms s d\J) := by
  ext i
  rw [rest,mem_sdiff]
  constructor
  · rintro ⟨hi,off⟩
    obtain ⟨a,ha,l⟩ := p.grove.cover hi
    exact in_gather.mpr ⟨a,mem_sdiff.mpr ⟨ha,fun n => off (part n l)⟩,l⟩
  · intro g
    obtain ⟨a,ha,l⟩ := in_gather.mp g
    obtain ⟨w,n⟩ := mem_sdiff.mp ha
    refine ⟨arm_sub w l,fun k => n ((p.grove.arm_subset sub w).mp ?_)⟩
    exact (p.grove.gather_eq sub (arm_pos w) (arm_sub w)).mpr (not_disjoint_iff.mpr ⟨i,l,k⟩)
theorem Plot.on_set (p : Plot s W d m) (sub : J ⊆ arms s d) : Plot (gather J) W d m := by
  obtain ⟨u,k⟩ := p.valid
  refine ⟨p.lay.on_arms sub,?_,_,k.on_subset (gather_sub sub)⟩
  rw [Bound,p.grove.subforest sub]
  exact fun A ha => p.bound _ (sub ha)
theorem Plot.on_rest (p : Plot s W d m) (sub : J ⊆ big s d m) : Plot (rest s J) W d m := by
  rw [p.remainder (sub.trans p.to_arms)]
  exact p.on_set sdiff_subset
theorem Plot.remaining (p : Plot s W d m) (sub : J ⊆ big s d m) :
    big (rest s J) d m=big s d m\J := by
  rw [(p.on_rest sub).tops,p.tops,p.remainder (sub.trans p.to_arms),p.grove.subforest sdiff_subset]
  ext
  simp only [mem_filter,mem_sdiff]
  tauto
theorem Plot.picked_card (p : Plot s W d m) (sub : J ⊆ big s d m) :
    (gather J).card=J.card*m := by
  rw [p.grove.size (sub.trans p.to_arms)]
  trans ∑ _ ∈ J,m
  · exact sum_congr rfl fun _ h => (mem_big.mp (sub h)).2.2
  · simp
theorem Plot.pack (p : Plot s W d m) (sub : J ⊆ big s d m) : J.card*m≤ s.card :=
  (p.picked_card sub).ge.trans (card_le_card (gather_sub (sub.trans p.to_arms)))
theorem Plot.left_size (p : Plot s W d m) (sub : J ⊆ big s d m) :
    (rest s J).card=s.card-J.card*m := by
  rw [rest,card_sdiff_of_subset (gather_sub (sub.trans p.to_arms)),p.picked_card sub]
theorem Plot.factor_out (p : Plot s W d m) (sub : J ⊆ arms s d) :
    F s d=F (rest s J) d*∏ C ∈ J,F C d := by
  rw [p.grove.expand,p.remainder sub,p.grove.product sdiff_subset,prod_sdiff sub]
theorem Plot.neighbors (p : Plot s W d m) (sub : J ⊆ arms s d) :
    Apart (gather J) (rest s J) d := by
  rw [p.remainder sub]
  exact p.grove.apart (union_subset sub sdiff_subset) disjoint_sdiff_self_right
theorem Plot.stable (p : Plot s W d m) (g : Good s W u) (sub : A ⊆ s) (pos : 0< A.card)
    (outside : m<(s\A).card) : u A=d A := by
  have x : Proper s A := ⟨card_pos.mp pos,sub,fun k => by
    rw [sdiff_eq_empty_iff_subset.mpr k,card_empty] at outside;omega⟩
  rw [(p.lay.project g).project _ x,p.off sdiff_subset outside,add_zero]
theorem Plot.sides (p : Plot s W d m) (g : Good s W u) (pos : 0< m) (n : m+m< s.card) :
    big s u m=big s d m := by
  ext T
  rw [mem_big,mem_big]
  by_cases h : T ⊆ s ∧ T.card=m
  · rw [p.stable g h.1 (pos.trans_eq h.2.symm) (by rw [card_sdiff_of_subset h.1,h.2];omega)]
  · tauto
end
end Splits
end
-- Incidence
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
theorem incident {R : Type} [AddCommMonoid R] (s : Finset α) (j : ℕ)
    (f : Finset α → α → R) :
    (∑ A ∈ s.powersetCard j, ∑ i ∈ s\A,f A i)=
      ∑ B ∈ s.powersetCard (j+1), ∑ i ∈ B, f (B.erase i) i := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.2 p.1,p.2⟩) (fun p _ => ⟨p.1.erase p.2,p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A,i⟩ hA
    obtain ⟨a,h⟩ := mem_sigma.mp hA
    obtain ⟨sA,k⟩ := mem_powersetCard.mp a
    obtain ⟨l,n⟩ := mem_sdiff.mp h
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset l sA,
      by simp only [card_insert_of_notMem n,k]⟩,mem_insert_self _ _⟩
  · rintro ⟨A,i⟩ hA
    obtain ⟨a,h⟩ := mem_sigma.mp hA
    obtain ⟨sA,k⟩ := mem_powersetCard.mp a
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans sA,
      by rw [card_erase_of_mem h,k,Nat.add_sub_cancel]⟩,
      mem_sdiff.mpr ⟨sA h,notMem_erase _ _⟩⟩
  · rintro ⟨A,i⟩ h
    simp only [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]
  · rintro ⟨A,i⟩ h
    simp only [insert_erase (mem_sigma.mp h).2]
  · rintro ⟨A,i⟩ h
    simp only [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]
theorem insert_count {R : Type} [CommSemiring R] (s : Finset α) (j : ℕ)
    (f : Finset α → R) :
    (∑ A ∈ s.powersetCard j, ∑ i ∈ s\A,f (insert i A))=
      (↑(j+1:ℕ):R)*∑ B ∈ s.powersetCard (j+1), f B := by
  rw [incident s j (fun A i => f (insert i A)),mul_sum]
  refine sum_congr rfl fun B hb => ?_
  trans ∑ _ ∈ B, f B
  · exact sum_congr rfl fun i hi => by rw [insert_erase hi]
  · rw [sum_const,(mem_powersetCard.mp hb).2,nsmul_eq_mul]
theorem rest_insert (s C : Finset α) (J : Finset (Finset α)) :
    rest s (insert C J)=rest s J\C := by
  rw [rest,gather,biUnion_insert,rest,gather,id_eq]
  ext i
  simp only [mem_sdiff,mem_union]
  tauto
@[simp] theorem rest_empty (s : Finset α) : rest s ∅=s := by
  simp [rest,gather]
theorem rest_sub (s : Finset α) (J : Finset (Finset α)) : rest s J ⊆ s := sdiff_subset
theorem rest_union (s : Finset α) (I J : Finset (Finset α)) :
    rest s (I∪J)=rest (rest s I) J := by
  rw [rest,gather,union_biUnion,rest,rest,gather,gather]
  ext i
  simp only [mem_sdiff,mem_union]
  tauto
theorem rest_change (s : Finset α) (J : Finset (Finset α)) (h : C ∈ J) (sub : C ⊆ s)
    (dis : ∀ D ∈ J, C≠D → Disjoint C D) :
    rest s (J.erase C)=C∪rest s J := by
  have z : C ⊆ rest s (J.erase C) := by
    intro i hi
    refine mem_sdiff.mpr ⟨sub hi,fun k => ?_⟩
    obtain ⟨D,hd,l⟩ := in_gather.mp k
    obtain ⟨n,t⟩ := mem_erase.mp hd
    exact disjoint_left.mp (dis _ t n.symm) hi l
  have e := rest_insert s C (J.erase C)
  rw [insert_erase h] at e
  rw [e,union_sdiff_of_subset z]
end
end Splits
end
-- ExposeArm
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
def whole (W d : Lengths α) (C : Finset α) := W C+d C
theorem Plot.top_mass (p : Plot s W d m) (x : C ∈ big s d m) :
    massRoot C d=whole W d C :=
  (p.lay.below (mem_big.mp x).1 (mem_big.mp x).2.1).stem_total
theorem Plot.lose (p : Plot s W d m) (i : m+m< s.card) (x : C ∈ big s d m) :
    W s=W (s\C)+whole W d C := by
  obtain ⟨sub,_,e⟩ := mem_big.mp x
  have z := p.lay.root_whole_left (p.to_arms x) (Finset.Subset.refl _)
  rw [union_sdiff_of_subset sub,← p.large (Finset.Subset.refl _) (by omega),
    ← p.grove.root_remainder (p.to_arms x) (Finset.Subset.refl _),
    ← p.large sdiff_subset (by rw [card_sdiff_of_subset sub,e];omega),add_comm] at z
  exact z
theorem nu_value (s : Finset α) (W : Lengths α) (f : ℕ → ℝ) (g : Record → ℝ) :
    nu s W (fun r => f ⌊r s.card⌋₊*g r)=f (W s)*nu s W g := by
  rw [nu_full s W (fun c r => f ⌊c⌋₊*g r),Nat.floor_natCast]
  exact map_smul (asLinear s W) (f (W s)) g
def armTest (n m : ℕ) (f : ℕ → ℝ) (g : Record → ℝ) :=
  cutTest n m (fun _ r => f ⌊r m⌋₊*g r)
def removeTest (n m : ℕ) (f : ℕ → ℝ) (g : Record → ℝ) :=
  cutTest n (n-m) (fun l r => f (⌊l⌋₊-⌊r (n-m)⌋₊)*g r)
theorem Plot.arm (p : Plot s W d m) (pos : 0< m) (n : m+m< s.card)
    (f : ℕ → ℝ) (g : Record → ℝ) :
    nu s W (armTest s.card m f g)=
      ∑ C ∈ big s d m,(d C:ℝ)*f (W C)*nu C W g := by
  obtain ⟨u,q⟩ := p.valid
  rw [armTest,q.select m pos (by omega),mix,sum_big s u m _ (by intro C _ _ z;simp [z]),
    p.sides q pos n]
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨sub,_,c⟩ := mem_big.mp hC
  rw [p.stable q sub (by omega) (by rw [card_sdiff_of_subset sub];omega)]
  have l := nu_value C W f g
  rw [c] at l
  rw [l,mul_assoc]
theorem Plot.remove (p : Plot s W d m) (pos : 0< m) (n : m+m< s.card)
    (f : ℕ → ℝ) (g : Record → ℝ) :
    nu s W (removeTest s.card m f g)=
      ∑ C ∈ big s d m,(d C:ℝ)*f (whole W d C)*nu (s\C) W g := by
  obtain ⟨u,q⟩ := p.valid
  rw [removeTest,q.tagged _ (by omega) (by omega),mix,
    q.opposite_sum rfl (by omega) _ (by intro C _ _ z;simp [z]),p.sides q pos n]
  refine sum_congr rfl fun C hC => ?_
  have k := p.lose n hC
  obtain ⟨sub,_,c⟩ := mem_big.mp hC
  rw [q.complement sub,p.stable q sub (by omega) (by rw [card_sdiff_of_subset sub];omega),
      Nat.floor_natCast]
  have l := nu_value (s\C) W (fun v => f (W s-v)) g
  rw [card_sdiff_of_subset sub,c] at l
  rw [l,show W s-W (s\C)=whole W d C by omega,mul_assoc]
def ends (s : Finset α) (W d : Lengths α) (m a : ℕ) :=
  (big s d m).filter fun C => whole W d C=a
def starts (s : Finset α) (W d : Lengths α) (m a : ℕ) :=
  (big s d m).filter fun C => W C=a
def checkAt (a : ℕ) (k : ℕ) : ℝ := if k=a then 1 else 0
variable {a : ℕ}
theorem Plot.by_end (p : Plot s W d m) (pos : 0< m) (n : m+m< s.card) (a : ℕ)
    (g : Record → ℝ) :
    nu s W (removeTest s.card m (checkAt a) g)=
      ∑ C ∈ ends s W d m a,(d C:ℝ)*nu (s\C) W g := by
  rw [p.remove pos n,ends,sum_filter]
  simp [checkAt,ite_mul,mul_ite]
theorem Plot.by_all (p : Plot s W d m) (pos : 0< m) (n : m+m< s.card) (g : Record → ℝ) :
    nu s W (removeTest s.card m (fun _ => 1) g)=
      ∑ C ∈ big s d m,(d C:ℝ)*nu (s\C) W g := by
  simpa only [mul_one] using p.remove pos n (fun _ => 1) g
end
end Splits
end
-- Removal
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
abbrev Operator := ℕ → (Record → ℝ) → Record → ℝ
def Steps (s : Finset α) (W : Lengths α) (m : ℕ) (I : Finset (Finset α))
    (w : Finset α → ℝ) (f : Operator) :=
  ∀ J ⊆ I,m+m<(rest s J).card → ∀ g,nu (rest s J) W (f (rest s J).card g)=
    ∑ A ∈ I\J,w A*nu (rest s J\A) W g
def iterateOp (n m : ℕ) (f : Operator) : ℕ → (Record → ℝ) → Record → ℝ
  | 0,g => g
  | j+1,g => iterateOp n m f j (f (n-j*m) g)
def ensemble (s : Finset α) (W : Lengths α) (I : Finset (Finset α))
    (w : Finset α → ℝ) (j : ℕ) : Obs Record :=
  fun g => ∑ J ∈ I.powersetCard j,(∏ C ∈ J,w C)*nu (rest s J) W g
theorem Plot.iterate (p : Plot s W d m) (sub : I ⊆ big s d m)
    {w : Finset α → ℝ} {f : Operator} (step : Steps s W m I w f)
    (j : ℕ) (lt : m+j*m< s.card) (g : Record → ℝ) :
    nu s W (iterateOp s.card m f j g)=(j.factorial:ℝ)*ensemble s W I w j g := by
  induction j generalizing g with
  | zero => simp [iterateOp,ensemble]
  | succ j ih =>
    rw [Nat.succ_mul] at lt
    rw [iterateOp,ih (by omega)]
    have y := insert_count I j (fun J => (∏ C ∈ J,w C)*nu (rest s J) W g)
    rw [Nat.factorial_succ,Nat.cast_mul,mul_comm (↑(j+1:ℕ):ℝ),mul_assoc,ensemble,ensemble,← y]
    refine congrArg (_*·) (sum_congr rfl fun J hJ => ?_)
    obtain ⟨q,k⟩ := mem_powersetCard.mp hJ
    have n := p.left_size (q.trans sub)
    rw [k] at n
    rw [← n,step J q (by omega),mul_sum]
    refine sum_congr rfl fun A hA => ?_
    rw [prod_insert (mem_sdiff.mp hA).2,rest_insert]
    ring
theorem match_ensemble (p : Plot s W d m) (q : Plot t V r m)
    (n : s.card=t.card) (same : nu s W=nu t V)
    (sub : I ⊆ big s d m) (sub' : I' ⊆ big t r m)
    {w : Finset α → ℝ} {w' : Finset β → ℝ} {f : Operator}
    (x : Steps s W m I w f) (y : Steps t V m I' w' f)
    (j : ℕ) (lt : m+j*m< s.card) :
    ensemble s W I w j=ensemble t V I' w' j := by
  funext g
  have h := p.iterate sub x j lt g
  rw [n,same,q.iterate sub' y j (lt.trans_eq n)] at h
  exact (mul_left_cancel₀ (fact_ne _) h).symm
def stems (d : Lengths α) (C : Finset α) : ℝ := d C
def removeOp (m : ℕ) : Operator := fun n => removeTest n m (fun _ => 1)
def endOp (m a : ℕ) : Operator := fun n => removeTest n m (checkAt a)
theorem Plot.steps (p : Plot s W d m) (pos : 0< m) :
    Steps s W m (big s d m) (stems d) (removeOp m) := by
  intro J sub lt g
  rw [removeOp,(p.on_rest sub).by_all pos lt,p.remaining sub]
  rfl
omit [DecidableEq α] in
theorem ends_sub (s : Finset α) (W d : Lengths α) (m a : ℕ) : ends s W d m a ⊆ big s d m :=
  filter_subset _ _
theorem Plot.class_steps (p : Plot s W d m) (pos : 0< m) (a : ℕ) :
    Steps s W m (ends s W d m a) (stems d) (endOp m a) := by
  intro J sub lt g
  have y := sub.trans (ends_sub _ _ _ _ _)
  rw [endOp,(p.on_rest y).by_end pos lt]
  have e : ends (rest s J) W d m a=ends s W d m a\J := by
    rw [ends,ends,p.remaining y]
    ext
    simp only [mem_sdiff,mem_filter]
    tauto
  rw [e]
  rfl
theorem Plot.all_eq (p : Plot s W d m) (q : Plot t V r m) (pos : 0< m)
    (n : s.card=t.card) (same : nu s W=nu t V)
    (j : ℕ) (lt : m+j*m< s.card) :
    ensemble s W (big s d m) (stems d) j=ensemble t V (big t r m) (stems r) j :=
  match_ensemble p q n same (Finset.Subset.refl _) (Finset.Subset.refl _) (p.steps pos)
    (q.steps pos) j lt
theorem Plot.class_eq (p : Plot s W d m) (q : Plot t V r m) (pos : 0< m)
    (n : s.card=t.card) (same : nu s W=nu t V)
    (a j : ℕ) (lt : m+j*m< s.card) :
    ensemble s W (ends s W d m a) (stems d) j=ensemble t V (ends t V r m a) (stems r) j :=
  match_ensemble p q n same (ends_sub _ _ _ _ _) (ends_sub _ _ _ _ _) (p.class_steps pos a)
    (q.class_steps pos a) j lt
end
end Splits
end
-- Ensemble
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
def cost (d : Lengths α) (J : Finset (Finset α)) := ∏ A ∈ J,d A
def weightAt (I : Finset (Finset α)) (d : Lengths α) (j : ℕ) :=
  ∑ J ∈ I.powersetCard j,cost d J
def ordinaryAt (s : Finset α) (W d : Lengths α) (I : Finset (Finset α)) (j : ℕ) : P :=
  ∑ J ∈ I.powersetCard j,(cost d J:P)*gen (rest s J) W
def rootedAt (s : Finset α) (d : Lengths α) (I : Finset (Finset α)) (j : ℕ) : P :=
  ∑ J ∈ I.powersetCard j,(cost d J:P)*F (rest s J) d
omit [DecidableEq α] in
theorem cost_pos (sub : J ⊆ big s d m) : 0< cost d J :=
  prod_pos fun _ h => (mem_big.mp (sub h)).2.1
omit [DecidableEq α] in
theorem weight_pos (sub : I ⊆ big s d m) : 0< weightAt I d j ↔ j≤ I.card := by
  constructor
  · intro l
    by_contra q
    have e : I.powersetCard j=∅ :=
      not_nonempty_iff_eq_empty.mp (mt powersetCard_nonempty.mp q)
    simp [weightAt,e] at l
  · intro k
    exact sum_pos (fun _ h => cost_pos ((mem_powersetCard.mp h).1.trans sub))
      (powersetCard_nonempty.mpr k)
theorem ensemble_stems (s : Finset α) (W d : Lengths α) (I : Finset (Finset α)) (j : ℕ)
    (g : Record → ℝ) :
    ensemble s W I (stems d) j g=
      ∑ J ∈ I.powersetCard j,(cost d J:ℝ)*nu (rest s J) W g := by
  simp only [ensemble,stems,cost,Nat.cast_prod]
theorem ensemble_mass (s : Finset α) (W d : Lengths α) (I : Finset (Finset α)) (j : ℕ) :
    ensemble s W I (stems d) j (fun _ => 1)=weightAt I d j := by
  simp only [ensemble_stems,nu_mass,mul_one,weightAt,Nat.cast_sum]
theorem weight_eq (e : ensemble s W I (stems d) j=ensemble t V I' (stems r) j) :
    weightAt I d j=weightAt I' r j := by
  have g := congrFun e (fun _ => 1)
  rw [ensemble_mass,ensemble_mass] at g
  exact Nat.cast_injective (R:=ℝ) g
theorem Plot.ordinary (p : Plot s W d m) (sub : I ⊆ big s d m) (j : ℕ) (f : Probe) :
    ensemble s W I (stems d) j (genTest (s.card-j*m) f)=f (ordinaryAt s W d I j) := by
  rw [ensemble_stems,ordinaryAt,map_sum]
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨k,c⟩ := mem_powersetCard.mp hJ
  have z := p.left_size (k.trans sub)
  rw [c] at z
  rw [probe_smul,← z,gen_obs]
theorem ordinary_eq (p : Plot s W d m) (q : Plot t V r m)
    (n : s.card=t.card) (sub : I ⊆ big s d m) (sub' : I' ⊆ big t r m)
    (e : ensemble s W I (stems d) j=ensemble t V I' (stems r) j) :
    ordinaryAt s W d I j=ordinaryAt t V r I' j := by
  apply probes
  intro f
  rw [← p.ordinary sub,← q.ordinary sub',n,e]
theorem short_product (n : ℕ) (L : P) : ((n:P)*L).natDegree≤ L.natDegree := by
  apply natDegree_mul_le.trans
  simp
theorem Plot.short_removed (p : Plot s W d m) (sub : I ⊆ big s d m) (j : ℕ) :
    (rootedAt s d I j-ordinaryAt s W d I j).natDegree≤ m := by
  rw [rootedAt,ordinaryAt,← sum_sub_distrib]
  apply natDegree_sum_le_of_forall_le
  intro J hJ
  have a := p.on_rest ((mem_powersetCard.mp hJ).1.trans sub)
  rw [← mul_sub]
  exact (short_product _ _).trans (a.lay.short a.bound)
theorem short_removed_eq (p : Plot s W d m) (q : Plot t V r m)
    (n : s.card=t.card) (sub : I ⊆ big s d m) (sub' : I' ⊆ big t r m)
    (e : ensemble s W I (stems d) j=ensemble t V I' (stems r) j) :
    (rootedAt s d I j-rootedAt t r I' j).natDegree≤ m := by
  have g := p.short_removed sub j
  rw [ordinary_eq p q n sub sub' e] at g
  rw [show rootedAt s d I j-rootedAt t r I' j=
    (rootedAt s d I j-ordinaryAt t V r I' j)-(rootedAt t r I' j-ordinaryAt t V r I' j) by ring]
  exact (natDegree_sub_le _ _).trans (max_le g (q.short_removed sub' j))
theorem Plot.bound_removed (p : Plot s W d m) (sub : I ⊆ big s d m) (j : ℕ) :
    (rootedAt s d I j).natDegree≤ s.card-j*m := by
  apply natDegree_sum_le_of_forall_le
  intro J hJ
  obtain ⟨k,c⟩ := mem_powersetCard.mp hJ
  apply (short_product _ _).trans
  rw [F_degree,p.left_size (k.trans sub),c]
theorem Plot.short_all (p : Plot s W d m) (q : Plot t V r m) (pos : 0< m)
    (n : s.card=t.card) (same : nu s W=nu t V) (j : ℕ) :
    (rootedAt s d (big s d m) j-rootedAt t r (big t r m) j).natDegree≤ m := by
  by_cases k : m+j*m< s.card
  · exact short_removed_eq p q n (Finset.Subset.refl _) (Finset.Subset.refl _) (p.all_eq q pos n same j k)
  have h := p.bound_removed (Finset.Subset.refl _) j
  have l := q.bound_removed (Finset.Subset.refl _) j
  exact (natDegree_sub_le _ _).trans (max_le (h.trans (by omega)) (l.trans (by omega)))
end
end Splits
end
-- AveragePoly
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
def scalar (q : ℚ) : P := Polynomial.C (Polynomial.C q)
def byMass (n : ℕ) (H : P) : P := scalar ((n:ℚ)⁻¹)*H
theorem scalar_cast (n : ℕ) : scalar (n:ℚ)=(n:P) := by simp [scalar]
theorem scalar_ne {q : ℚ} (p : q≠0) : scalar q≠0 := C_ne_zero.mpr (C_ne_zero.mpr p)
theorem scalar_mul (p q : ℚ) : scalar p*scalar q=scalar (p*q) := by simp [scalar]
theorem scale_byMass {n : ℕ} (z : 0< n) (L : P) : (n:P)*byMass n L=L := by
  rw [byMass,← scalar_cast,← mul_assoc,scalar_mul,mul_inv_cancel₀ (by exact_mod_cast z.ne')]
  simp [scalar]
theorem byMass_degree (n : ℕ) (L : P) : (byMass n L).natDegree≤ L.natDegree := by
  apply natDegree_mul_le.trans
  simp [scalar]
theorem byMass_short {U V : P} (n : ℕ) (z : (U-V).natDegree≤ m) :
    (byMass n U-byMass n V).natDegree≤ m := by
  rw [byMass,byMass,← mul_sub]
  exact (byMass_degree n _).trans z
theorem byMass_spec {n : ℕ} (z : 0< n) {L : P} {R : K}
    (h : L.map constantCoeff=(n:K)*R) : (byMass n L).map constantCoeff=R := by
  have g := congrArg (fun B : P => B.map constantCoeff) (scale_byMass z L)
  simp only [Polynomial.map_mul,Polynomial.map_natCast,h] at g
  exact mul_left_cancel₀ (by exact_mod_cast z.ne' : (n:K)≠0) g
theorem byMass_one {n : ℕ} (z : 0< n) {L : P} (h : L.eval 1=(n:K)) :
    (byMass n L).eval 1=1 := by
  have g := congrArg (fun B : P => B.eval 1) (scale_byMass z L)
  simp only [eval_mul,eval_natCast,h] at g
  exact mul_left_cancel₀ (by exact_mod_cast z.ne' : (n:K)≠0) (g.trans (mul_one _).symm)
theorem omit_one {R : Type} [AddCommMonoid R] (s : Finset α) (h : s.Nonempty)
    (f : Finset α → R) : (∑ T ∈ s.powersetCard (s.card-1),f T)=∑ i ∈ s,f (s.erase i) := by
  rw [complements s 1 (card_pos.mpr h),powersetCard_one,sum_map]
  exact sum_congr rfl fun i _ => by simp [sdiff_singleton_eq_erase]
theorem Plot.apart_one (p : Plot s W d m) (sub : I ⊆ arms s d) (a : C ∈ I) :
    Apart C (rest s I) d := by
  refine ⟨(p.neighbors sub).1.mono_left (part a),?_⟩
  intro T k z
  have i := k.trans (union_subset (arm_sub (sub a)) (rest_sub _ _))
  by_cases n : Disjoint C T
  · exact .inr fun _ ht => (mem_union.mp (k ht)).resolve_left (fun r => disjoint_left.mp n r ht)
  · exact .inl (p.grove.exhaust (sub a) z i n)
theorem Plot.put_back (p : Plot s W d m) (sub : I ⊆ arms s d) (a : C ∈ I) :
    rest s (I.erase C)=C∪rest s I :=
  rest_change s I a (arm_sub (sub a)) fun _ hT => p.grove.disj (sub a) (sub hT)
def oneAt (I : Finset (Finset α)) (d : Lengths α) :=
  ∑ C ∈ I,(cost d (I.erase C):P)*F C d
def averageOne (I : Finset (Finset α)) (d : Lengths α) :=
  byMass (weightAt I d (I.card-1)) (oneAt I d)
theorem Plot.one_retained (p : Plot s W d m) (sub : I ⊆ big s d m) (k : I.Nonempty) :
    rootedAt s d I (I.card-1)=F (rest s I) d*oneAt I d := by
  rw [rootedAt,omit_one I k,oneAt,mul_sum]
  refine sum_congr rfl fun C hC => ?_
  rw [p.put_back (sub.trans p.to_arms) hC,(p.apart_one (sub.trans p.to_arms) hC).F_mul p.lay.empty]
  ring
theorem average_spec (sub : I ⊆ big s d m) (k : I.Nonempty) :
    (averageOne I d).map constantCoeff=X^m := by
  apply byMass_spec ((weight_pos sub).mpr (Nat.sub_le _ 1))
  rw [oneAt,Polynomial.map_sum,weightAt,omit_one I k,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun C hC => ?_
  rw [Polynomial.map_mul,Polynomial.map_natCast,F_spec,(mem_big.mp (sub hC)).2.2]
theorem average_one (sub : I ⊆ big s d m) (k : I.Nonempty) :
    (averageOne I d).eval 1=1 := by
  apply byMass_one ((weight_pos sub).mpr (Nat.sub_le _ 1))
  rw [oneAt,eval_finsetSum,weightAt,omit_one I k,Nat.cast_sum]
  exact sum_congr rfl fun _ _ => by rw [eval_mul,eval_natCast,(F_normal _ _).value,mul_one]
theorem Plot.scaled_average (p : Plot s W d m) (sub : I ⊆ big s d m) (k : I.Nonempty) :
    byMass (weightAt I d (I.card-1)) (rootedAt s d I (I.card-1))=
      F (rest s I) d*averageOne I d := by
  rw [p.one_retained sub k,averageOne,byMass,byMass,mul_left_comm]
theorem all_removed (s : Finset α) (W d : Lengths α) (I : Finset (Finset α)) (g : Record → ℝ) :
    ensemble s W I (stems d) I.card g=(cost d I:ℝ)*nu (rest s I) W g := by
  rw [ensemble_stems,powersetCard_self,sum_singleton]
theorem law_removed (_sub : I ⊆ big s d m) (sub' : I' ⊆ big t r m)
    (e : ensemble s W I (stems d) I.card=ensemble t V I' (stems r) I'.card) :
    nu (rest s I) W=nu (rest t I') V := by
  have g := congrFun e (fun _ => 1)
  rw [all_removed,all_removed,nu_mass,nu_mass,mul_one,mul_one] at g
  funext f
  have z := congrFun e f
  rw [all_removed,all_removed,g] at z
  exact mul_left_cancel₀ (by exact_mod_cast (cost_pos sub').ne' : (cost r I':ℝ)≠0) z
end
end Splits
end
-- Centered
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
structure Centered (s : Finset α) (W d : Lengths α) (m : ℕ) : Prop extends Plot s W d m where
  pos : 0< m
  many : m+m< s.card
  seen : (big s d m).Nonempty
structure Comparison (s : Finset α) (W d : Lengths α) (t : Finset β) (V r : Lengths β)
    (m : ℕ) : Prop where
  p : Centered s W d m
  q : Centered t V r m
  size : s.card=t.card
  equal : nu s W=nu t V
theorem Peak.centered (x : Peak s u m) (g : Good s W u) (c : Central s u) :
    Centered s W (short s u) m := by
  have l : m+m< s.card := by have := x.minor;omega
  have p := x.plot g c
  exact ⟨p,x.pos,l,by rw [← p.sides g x.pos l];exact x.seen⟩
theorem Comparison.flip (k : Comparison s W d t V r m) : Comparison t V r s W d m :=
  ⟨k.q,k.p,k.size.symm,k.equal.symm⟩
theorem Comparison.common (k : Comparison s W d t V r m) {Z : P}
    (one : Z.eval 1=1) (z : m ≤ Z.natDegree)
    (l : Z ∣ F s d) (h : Z ∣ F t r) : F s d=F t r :=
  common_factor k.p.lay k.q.lay k.p.bound k.q.bound (gen_eq k.size k.equal) Z z one l h
theorem Comparison.resting (k : Comparison s W d t V r m) (sub : I ⊆ big s d m)
    (sub' : I' ⊆ big t r m) (le : m≤(rest s I).card) (z : F (rest s I) d=F (rest t I') r) :
    F s d=F t r := by
  refine k.common (F_normal (rest s I) d).value (by rw [F_degree];exact le) ?_ ?_
  · rw [k.p.factor_out (sub.trans k.p.to_arms)]
    exact dvd_mul_right _ _
  · rw [z,k.q.factor_out (sub'.trans k.q.to_arms)]
    exact dvd_mul_right _ _
theorem Comparison.subclass (k : Comparison s W d t V r m) (sub : I ⊆ big s d m)
    (sub' : I' ⊆ big t r m) (h : I.Nonempty)
    (z : (∏ C ∈ I,F C d)=∏ C ∈ I',F C r) : F s d=F t r := by
  have c := sub.trans k.p.to_arms
  have g := sub'.trans k.q.to_arms
  rw [← k.p.grove.product c,← k.q.grove.product g] at z
  have e : m≤(gather I).card := by
    obtain ⟨C,j⟩ := h
    exact (mem_big.mp (sub j)).2.2.ge.trans (card_le_card (part j))
  refine k.common (F_normal (gather I) d).value (by rw [F_degree];exact e) ?_ ?_
  · rw [k.p.factor_out c,k.p.grove.product c]
    exact dvd_mul_left _ _
  · rw [z,k.q.factor_out g,k.q.grove.product g]
    exact dvd_mul_left _ _
theorem Comparison.large_exterior (k : Comparison s W d t V r m)
    (sub : I ⊆ big s d m) (sub' : I' ⊆ big t r m) (h : I.Nonempty) (sz : I.card=I'.card)
    (gap : m+m ≤ s.card-I.card*m)
    (all : ensemble s W I (stems d) I.card=ensemble t V I' (stems r) I.card)
    (near : ensemble s W I (stems d) (I.card-1)=ensemble t V I' (stems r) (I.card-1)) :
    F s d=F t r := by
  have a := k.p.on_rest sub
  have b := k.q.on_rest sub'
  have eq : (rest s I).card=(rest t I').card := by rw [k.p.left_size sub,k.q.left_size sub',k.size,sz]
  have j : m+m ≤ (rest t I').card := by rw [← eq,k.p.left_size sub];exact gap
  have r' : ensemble s W I (stems d) I.card=ensemble t V I' (stems r) I'.card :=
    all.trans (by rw [sz])
  have y := a.lay.short a.bound
  rw [gen_eq eq (law_removed sub sub' r')] at y
  have z : (F (rest s I) d-F (rest t I') r).natDegree ≤ m := by
    rw [show F (rest s I) d-F (rest t I') r=
      (F (rest s I) d-gen (rest t I') V)-(F (rest t I') r-gen (rest t I') V) by ring]
    exact (natDegree_sub_le _ _).trans (max_le y (b.lay.short b.bound))
  have hm : I'.Nonempty := card_pos.mp ((card_pos.mpr h).trans_eq sz)
  have u := byMass_short (weightAt I d (I.card-1)) (short_removed_eq k.p.toPlot k.q.toPlot
    k.size sub sub' near)
  rw [k.p.scaled_average sub h,weight_eq near,sz,k.q.scaled_average sub' hm] at u
  have r0 := gap_recover _ _ _ _ j (F_spec _ _) (average_spec sub h) z (by
    rw [eval_sub,(F_normal _ _).value,(F_normal _ _).value,sub_self]) u (by
    rw [eval_sub,eval_mul,eval_mul,(F_normal _ _).value,(F_normal _ _).value,average_one sub h,
      average_one sub' hm,sub_self])
  exact k.resting sub sub' (by omega) r0.1
end
end Splits
end
-- WholeLength
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
def Level (s : Finset α) (W d : Lengths α) (m l : ℕ) :=
  ∀ C ∈ big s d m,whole W d C=l
structure EvenEnds (s : Finset α) (W d : Lengths α) (t : Finset β) (V r : Lengths β)
    (m l : ℕ) : Prop extends Comparison s W d t V r m where
  left : Level s W d m l
  right : Level t V r m l
def byStem (s : Finset α) (d : Lengths α) (m a : ℕ) :=
  (big s d m).filter fun C => d C=a
variable {a b l : ℕ}
omit [DecidableEq α] in
theorem byStem_sub (s : Finset α) (d : Lengths α) (m a : ℕ) :
    byStem s d m a ⊆ big s d m := filter_subset _ _
omit [DecidableEq α] in
theorem Level.stem (e : Level s W d m l) (h : C ∈ big s d m) : d C=l-W C := by
  rw [← e C h,whole,Nat.add_sub_cancel_left]
theorem EvenEnds.flip (k : EvenEnds s W d t V r m l) : EvenEnds t V r s W d m l :=
  ⟨k.toComparison.flip,k.right,k.left⟩
theorem Centered.reweight (p : Centered s W d m) (z : Level s W d m l)
    (f : ℕ → ℝ) (g : Record → ℝ) :
    nu s W (armTest s.card m (fun w => f (l-w)/((l-w:ℕ):ℝ)) g)=
      ∑ C ∈ big s d m,f (d C)*nu C W g := by
  rw [p.arm p.pos p.many]
  refine sum_congr rfl fun C hc => ?_
  have h : (d C:ℝ)≠0 := by exact_mod_cast (mem_big.mp hc).2.1.ne'
  rw [← z.stem hc,mul_div_cancel₀ _ h]
theorem EvenEnds.observed (k : EvenEnds s W d t V r m l) (f : ℕ → ℝ) (g : Record → ℝ) :
    (∑ C ∈ big s d m,f (d C)*nu C W g)=∑ C ∈ big t r m,f (r C)*nu C V g := by
  rw [← k.p.reweight k.left,← k.q.reweight k.right,k.size,k.equal]
theorem EvenEnds.card (k : EvenEnds s W d t V r m l) : (big s d m).card=(big t r m).card := by
  have e := k.observed (fun _ => 1) (fun _ => 1)
  simpa [nu_mass] using e
theorem EvenEnds.each (k : EvenEnds s W d t V r m l) (a : ℕ) (g : Record → ℝ) :
    (∑ C ∈ byStem s d m a,nu C W g)=∑ C ∈ byStem t r m a,nu C V g := by
  simpa [byStem,sum_filter,checkAt,ite_mul] using k.observed (checkAt a) g
theorem EvenEnds.freq (k : EvenEnds s W d t V r m l) (a : ℕ) :
    (byStem s d m a).card=(byStem t r m a).card := by
  simpa [nu_mass] using k.each a (fun _ => 1)
theorem EvenEnds.all_gen (k : EvenEnds s W d t V r m l) :
    (∑ C ∈ big s d m,gen C W)=∑ C ∈ big t r m,gen C V := by
  apply probes
  intro f
  have e := k.observed (fun _ => 1) (genTest m f)
  simp only [one_mul] at e
  rw [map_sum,map_sum]
  refine Eq.trans ?_ (e.trans ?_)
  · refine sum_congr rfl fun T hT => ?_
    rw [← gen_obs,(mem_big.mp hT).2.2]
  · refine sum_congr rfl fun T hT => ?_
    rw [← gen_obs,(mem_big.mp hT).2.2]
theorem EvenEnds.gen_each (k : EvenEnds s W d t V r m l) (a : ℕ) :
    (∑ C ∈ byStem s d m a,gen C W)=∑ C ∈ byStem t r m a,gen C V := by
  apply probes
  intro f
  have e := k.each a (genTest m f)
  rw [map_sum,map_sum]
  refine Eq.trans ?_ (e.trans ?_)
  · refine sum_congr rfl fun T hT => ?_
    rw [← gen_obs,(mem_big.mp (mem_filter.mp hT).1).2.2]
  · refine sum_congr rfl fun T hT => ?_
    rw [← gen_obs,(mem_big.mp (mem_filter.mp hT).1).2.2]
end
end Splits
end
-- Untouched
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
theorem Plot.untouched (p : Plot s W d m) (q : Good s W u) (pos : 0< m)
    (sub : A ⊆ s) (large : m+m< A.card) (g : Record → ℝ) :
    mix A W (restrict s u A) m g=
      ∑ C ∈ big s d m, if C ⊆ A then (d C:ℝ)*nu C W g else 0 := by
  have n := large.trans_le (card_le_card sub)
  rw [cut_on_sub q sub m pos (by omega)]
  have h : big s d m ⊆ s.powerset := fun _ hc => mem_powerset.mpr (mem_big.mp hc).1
  have z (T : Finset α) (ht : T ∈ s.powerset) (off : T ∉ big s d m) :
      (if (T∩A).card=m then (u T:ℝ)*nu (T∩A) W g else 0)=0 := by
    split
    · rename_i i
      have ts := mem_powerset.mp ht
      have l := card_le_card (show T∩A ⊆ T from inter_subset_left)
      have e := card_sdiff_add_card_inter A T
      rw [inter_comm,i] at e
      have w := card_le_card (show A\T ⊆ s\T from sdiff_subset_sdiff sub (Finset.Subset.refl _))
      have a := p.stable q ts (by omega) (by omega)
      have f : d T=0 := by
        by_contra k
        have r := p.width ts (Nat.pos_of_ne_zero k)
        exact off (mem_big.mpr ⟨ts,Nat.pos_of_ne_zero k,by omega⟩)
      simp [a,f]
    · rfl
  rw [← sum_subset h z]
  refine sum_congr rfl fun C hc => ?_
  obtain ⟨k,_,i⟩ := mem_big.mp hc
  rw [p.stable q k (by omega) (by rw [card_sdiff_of_subset k,i];omega)]
  by_cases l : C ⊆ A
  · rw [inter_eq_left.mpr l,if_pos l,if_pos i]
  · have j : (C∩A).card≠m := by
      intro j'
      have y := eq_of_subset_of_card_le (show C∩A ⊆ C from inter_subset_left) (by omega)
      exact l (inter_eq_left.mp y)
    rw [if_neg l,if_neg j]
def prefixTest (n j : ℕ) (g : Record → ℝ) : Record → ℝ :=
  fun r => (n.choose j:ℝ)*g (cutRecord j r)
theorem all_prefixes (s : Finset α) (W : Lengths α) (le : j≤ s.card) (g : Record → ℝ) :
    nu s W (prefixTest s.card j g)=∑ A ∈ s.powersetCard j,nu A W g := by
  have r := prefix_average s W le (fun _ => 1) g (fun _ => 1) (by
    intro A sub k l hl
    rw [sum_const,nsmul_eq_mul,UniformOrders.card,card_sdiff_of_subset sub,k])
  simp only [mul_one,one_mul] at r
  exact r
def survivors (n m l a k : ℕ) (f : ℕ → ℝ) :=
  prefixTest n (m+k) (cutTest (m+k) m (fun z r => checkAt a (l-⌊r m⌋₊)*f (⌊z⌋₊-l)))
variable {l a : ℕ}
theorem Plot.untouched_value (p : Plot s W d m) (q : Good s W u) (pos : 0< m)
    (sub : A ⊆ s) (large : m+m< A.card) (z : Level s W d m l) (a : ℕ) (f : ℕ → ℝ) :
    nu A W (cutTest A.card m (fun t r => checkAt a (l-⌊r m⌋₊)*f (⌊t⌋₊-l))) =
      ∑ C ∈ byStem s d m a, if C ⊆ A then (d C:ℝ)*f (W A-l) else 0 := by
  rw [(q.on_subset sub).tagged m pos (by omega),p.untouched q pos sub large,byStem,sum_filter]
  refine sum_congr rfl fun C hc => ?_
  have r := nu_value C W (fun i => checkAt a (l-i)) (fun _ => f (W A-l))
  rw [(mem_big.mp hc).2.2,nu_const,← z.stem hc] at r
  rw [Nat.floor_natCast,r,checkAt]
  split_ifs <;> simp
theorem include_sum {R : Type} [AddCommMonoid R] (k : ℕ) (sub : C ⊆ s) (e : C.card=m)
    (f : Finset α → R) :
    (∑ A ∈ s.powersetCard (m+k),if C ⊆ A then f A else 0)=
      ∑ B ∈ (s\C).powersetCard k,f (C∪B) := by
  rw [← sum_filter]
  symm
  refine sum_bij' (fun B _ => C∪B) (fun T _ => T\C) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro B hb
    obtain ⟨b,d⟩ := mem_powersetCard.mp hb
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset sub (b.trans sdiff_subset),
      by rw [card_union_of_disjoint (disjoint_sdiff_self_right.mono_right b),e,d]⟩,subset_union_left⟩
  · intro T ht
    obtain ⟨hT,k'⟩ := mem_filter.mp ht
    obtain ⟨g,y⟩ := mem_powersetCard.mp hT
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff g (Finset.Subset.refl _),by
      rw [card_sdiff_of_subset k',y,e,Nat.add_sub_cancel_left]⟩
  · intro B hb
    have b := (mem_powersetCard.mp hb).1
    ext i
    have n : i∈B → i∉C := fun h => (mem_sdiff.mp (b h)).2
    simp only [mem_sdiff,mem_union]
    tauto
  · intro T ht;exact union_sdiff_of_subset (mem_filter.mp ht).2
theorem Plot.retained (p : Plot s W d m) (pos : 0< m)
    (z : Level s W d m l) (a : ℕ) (f : ℕ → ℝ) (h : m< k) (le : m+k≤ s.card) :
    nu s W (survivors s.card m l a k f)=
      ∑ C ∈ byStem s d m a,(d C:ℝ)*∑ B ∈ (s\C).powersetCard k, f (root (s\C) d B) := by
  obtain ⟨u,q⟩ := p.valid
  rw [survivors,all_prefixes s W le]
  trans ∑ A ∈ s.powersetCard (m+k),∑ C ∈ byStem s d m a,
    if C ⊆ A then (d C:ℝ)*f (W A-l) else 0
  · refine sum_congr rfl fun A ha => ?_
    obtain ⟨i,j⟩ := mem_powersetCard.mp ha
    have r := p.untouched_value q pos i (by omega) z a f
    rwa [j] at r
  rw [sum_comm]
  refine sum_congr rfl fun C hc => ?_
  have x := (mem_filter.mp hc).1
  obtain ⟨i,_,j⟩ := mem_big.mp x
  rw [include_sum _ i j (fun A => (d C:ℝ)*f (W A-l)),mul_sum]
  refine sum_congr rfl fun B hb => ?_
  obtain ⟨sub,e⟩ := mem_powersetCard.mp hb
  have y : W C+d C=l := z C x
  rw [p.lay.ordinary_whole_left (p.to_arms x) sub (card_pos.mp (by omega)),y,Nat.add_sub_cancel_left]
end
end Splits
end
-- DerivativeRows
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {a l i : ℕ}
def readCoeff (k i : ℕ) : Probe where
  toFun A := (((A.comp (X+1)).coeff k).coeff i:ℝ)
  map_zero' := by simp
  map_add' := by intros; simp [add_comp,coeff_add]
def lengthCoeff (i w : ℕ) : ℝ := ((((1:K)+X)^w).coeff i:ℝ)
omit [DecidableEq α] in
theorem readCoeff_gen (s : Finset α) (W : Lengths α) (k i : ℕ) :
    readCoeff k i (gen s W)=∑ A ∈ s.powersetCard k,lengthCoeff i (W A) := by
  change ((((gen s W).comp (X+1)).coeff k).coeff i:ℝ)=_
  rw [gen_coeff,finsetSum_coeff,Rat.cast_sum]
  rfl
theorem short_by_rows {A B : P} (g : ∀ k,m< k → ∀ i,readCoeff k i A=readCoeff k i B) :
    (A-B).natDegree≤ m := by
  have z : (X+1:P).natDegree=1 := by simpa using natDegree_X_add_C (1:K)
  rw [← mul_one (A-B).natDegree,← z,← natDegree_comp,sub_comp]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_sub]
  exact sub_eq_zero.mpr (Polynomial.ext fun i => Rat.cast_injective (α:=ℝ) (g k hk i))
def extraCut (s : Finset α) (d : Lengths α) (I : Finset (Finset α)) :=
  ∑ C ∈ I,(d C:P)*F (s\C) d
def markedAt (s : Finset α) (d : Lengths α) (m a j : ℕ) :=
  ∑ J ∈ (big s d m).powersetCard j,
    (cost d J:P)*extraCut (rest s J) d (byStem s d m a\J)
def keepTest (n m l a k i : ℕ) :=
  if m+k≤ n then survivors n m l a k (lengthCoeff i) else fun _ => (0:ℝ)
theorem Plot.keep (p : Plot s W d m) (pos : 0< m)
    (z : Level s W d m l) (h : m< k) (a i : ℕ) :
    nu s W (keepTest s.card m l a k i)=
      readCoeff k i (extraCut s d (byStem s d m a)) := by
  rw [extraCut,map_sum]
  by_cases e : m+k≤ s.card
  · rw [keepTest,if_pos e,p.retained pos z _ _ h e]
    exact sum_congr rfl fun C _ => by rw [probe_smul,F,readCoeff_gen]
  · rw [keepTest,if_neg e,nu_const]
    symm
    apply sum_eq_zero
    intro C hc
    obtain ⟨sub,_,size⟩ := mem_big.mp (mem_filter.mp hc).1
    rw [probe_smul,F,readCoeff_gen,powersetCard_eq_empty.mpr
      (by rw [card_sdiff_of_subset sub,size];omega),sum_empty,mul_zero]
theorem Plot.keep_all (p : Plot s W d m) (pos : 0< m)
    (z : Level s W d m l) (h : m< k) (j a i : ℕ) :
    ensemble s W (big s d m) (stems d) j (keepTest (s.card-j*m) m l a k i)=
      readCoeff k i (markedAt s d m a j) := by
  rw [ensemble_stems,markedAt,map_sum]
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨sub,j'⟩ := mem_powersetCard.mp hJ
  have g := p.left_size sub
  rw [j'] at g
  have y : Level (rest s J) W d m l := by
    intro C hc
    rw [p.remaining sub] at hc
    exact z C (mem_sdiff.mp hc).1
  have e : byStem (rest s J) d m a=byStem s d m a\J := by
    rw [byStem,byStem,p.remaining sub]
    ext
    simp only [mem_sdiff,mem_filter]
    tauto
  rw [probe_smul,← g,(p.on_rest sub).keep pos y h,e]
theorem EvenEnds.marked_short (z : EvenEnds s W d t V r m l) (a j : ℕ)
    (lt : m+j*m< s.card) :
    (markedAt s d m a j-markedAt t r m a j).natDegree≤ m := by
  refine short_by_rows fun k h i => ?_
  rw [← z.p.keep_all z.p.pos z.left h,← z.q.keep_all z.q.pos z.right h,
    z.p.all_eq z.q.toPlot z.p.pos z.size z.equal j lt,z.size]
end
end Splits
end
-- ArmVariable
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
def armFactor (d : Lengths α) (A : Finset α) : P[X] :=
  Polynomial.C (d A:P)*X+Polynomial.C (F A d)
def armPoly (d : Lengths α) (I : Finset (Finset α)) : P[X] :=
  ∏ A ∈ I,armFactor d A
def sweep (s : Finset α) (d : Lengths α) (I : Finset (Finset α)) :=
  Polynomial.C (F (rest s I) d)*armPoly d I
theorem arm_coeff (d : Lengths α) (I : Finset (Finset α)) (j : ℕ) :
    (armPoly d I).coeff j=
      ∑ J ∈ I.powersetCard j,(cost d J:P)*∏ T ∈ I\J,F T d := by
  rw [armPoly]
  unfold armFactor
  erw [Finset.prod_add (fun A => Polynomial.C (d A:P)*X) (fun A => Polynomial.C (F A d)) I,finsetSum_coeff,← sum_sizes]
  refine sum_congr rfl fun J _ => ?_
  rw [prod_mul_distrib,prod_const,← map_prod,← map_prod,← Nat.cast_prod,
      coeff_mul_C,coeff_C_mul_X_pow]
  simp [cost,eq_comm,ite_mul]
theorem arm_zero (d : Lengths α) (I : Finset (Finset α)) :
    (armPoly d I).coeff 0=∏ T ∈ I,F T d := by
  simp [arm_coeff,cost]
theorem arm_last (d : Lengths α) (I : Finset (Finset α)) :
    (armPoly d I).coeff I.card=(cost d I:P) := by
  simp [arm_coeff]
theorem arm_penultimate (d : Lengths α) (h : I.Nonempty) :
    (armPoly d I).coeff (I.card-1)=oneAt I d := by
  rw [arm_coeff,omit_one I h,oneAt]
  exact sum_congr rfl fun C hC => by rw [sdiff_erase hC];simp
theorem Plot.two_rest (p : Plot s W d m) (sub : I ⊆ arms s d) (a : J ⊆ I) :
    F (rest s J) d=F (rest s I) d*∏ T ∈ I\J,F T d := by
  have v : (∏ T ∈ J,F T d)≠0 := prod_ne_zero_iff.mpr (fun _ _ => F_nz _ _)
  apply mul_right_cancel₀ v
  rw [← p.factor_out (a.trans sub),mul_assoc,prod_sdiff a,← p.factor_out sub]
theorem Plot.sweep_coeff (p : Plot s W d m) (sub : I ⊆ arms s d) (j : ℕ) :
    (sweep s d I).coeff j=rootedAt s d I j := by
  rw [sweep,coeff_C_mul,arm_coeff,mul_sum,rootedAt]
  refine sum_congr rfl fun J hJ => ?_
  rw [p.two_rest sub (mem_powersetCard.mp hJ).1,mul_left_comm]
theorem Plot.sweep_zero (p : Plot s W d m) (sub : I ⊆ arms s d) :
    (sweep s d I).coeff 0=F s d := by
  rw [sweep,coeff_C_mul,arm_zero,← p.factor_out sub]
theorem arm_step (d : Lengths α) (a : A ∈ I) :
    armPoly d I=armFactor d A*armPoly d (I.erase A) := (mul_prod_erase I _ a).symm
theorem rest_erase (s : Finset α) (I : Finset (Finset α)) (h : A ∈ I) :
    rest (s\A) (I.erase A)=rest s I := by
  have z := rest_union s {A} (I.erase A)
  rw [singleton_union,insert_erase h,show rest s {A}=s\A by simp [rest,gather]] at z
  exact z.symm
theorem sweep_step (h : A ∈ I) (s : Finset α) (d : Lengths α) :
    sweep s d I=armFactor d A*sweep (s\A) d (I.erase A) := by
  rw [sweep,sweep,rest_erase _ _ h,arm_step d h]
  ring
theorem step_derivative (d : Lengths α) (I : Finset (Finset α)) :
    derivative (armPoly d I)=
      ∑ A ∈ I,armPoly d (I.erase A)*Polynomial.C (d A:P) := by
  simp only [armPoly,derivative_prod_finset,armFactor,derivative_add,derivative_C,
    derivative_mul,derivative_X,zero_mul,zero_add,mul_one,add_zero]
def responsePoly (s : Finset α) (d : Lengths α) (m a : ℕ) :=
  ∑ A ∈ byStem s d m a,Polynomial.C (d A:P)*sweep (s\A) d ((big s d m).erase A)
theorem response_identity (s : Finset α) (d : Lengths α) (m a : ℕ) :
    sweep s d (big s d m)*derivative (armPoly d (byStem s d m a))=
      responsePoly s d m a*armPoly d (byStem s d m a) := by
  rw [step_derivative,responsePoly,mul_sum,sum_mul]
  refine sum_congr rfl fun T hT => ?_
  rw [sweep_step ((byStem_sub _ _ _ _) hT),arm_step d hT]
  ring
end
end Splits
end
-- ResponseRows
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
theorem Plot.one_cut (p : Plot s W d m) (hc : C ∈ big s d m) :
    Plot (s\C) W d m ∧ big (s\C) d m=(big s d m).erase C := by
  have u : {C} ⊆ big s d m := singleton_subset_iff.mpr hc
  have a := p.on_rest u
  have b := p.remaining u
  rw [show rest s {C}=s\C by simp [rest,gather]] at a b
  rw [sdiff_singleton_eq_erase] at b
  exact ⟨a,b⟩
theorem reorder_erase {R : Type} [AddCommMonoid R] (s t : Finset α) (j : ℕ)
    (g : α → Finset α → R) :
    (∑ i ∈ t, ∑ J ∈ (s.erase i).powersetCard j,g i J)=
    ∑ J ∈ s.powersetCard j, ∑ i ∈ t\J,g i J := by
  have e (i : α) : (s.erase i).powersetCard j=(s.powersetCard j).filter (fun J => i∉J) := by
    ext J
    rw [mem_filter,mem_powersetCard,mem_powersetCard]
    constructor
    · rintro ⟨sub,k⟩
      exact ⟨⟨sub.trans (erase_subset _ _),k⟩,fun z => notMem_erase _ _ (sub z)⟩
    · rintro ⟨⟨sub,k⟩,n⟩
      exact ⟨fun a ha => mem_erase.mpr ⟨fun z => n (z ▸ ha),sub ha⟩,k⟩
  simp_rw [e,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [← sum_filter]
  congr 1
  ext
  simp [mem_sdiff]
theorem Plot.response_coeff (p : Plot s W d m) (a j : ℕ) :
    (responsePoly s d m a).coeff j=markedAt s d m a j := by
  rw [responsePoly,finsetSum_coeff]
  trans ∑ C ∈ byStem s d m a,∑ J ∈ ((big s d m).erase C).powersetCard j,
    (d C:P)*((cost d J:P)*F (rest (s\C) J) d)
  · refine sum_congr rfl fun C hC => ?_
    obtain ⟨g,e⟩ := p.one_cut ((byStem_sub _ _ _ _) hC)
    rw [coeff_C_mul,← e,g.sweep_coeff g.to_arms,rootedAt,mul_sum]
  rw [reorder_erase,markedAt]
  refine sum_congr rfl fun J hJ => ?_
  rw [extraCut,mul_sum]
  refine sum_congr rfl fun C hc => ?_
  have l : rest (s\C) J=rest s J\C := by
    ext
    simp only [rest,mem_sdiff]
    tauto
  rw [l,mul_left_comm]
theorem Plot.sweep_size (p : Plot s W d m) (j : ℕ) :
    ((sweep s d (big s d m)).coeff j).natDegree≤ s.card-j*m := by
  rw [p.sweep_coeff p.to_arms]
  exact p.bound_removed (Finset.Subset.refl _) _
theorem Plot.response_size (p : Plot s W d m) (a j : ℕ) :
    ((responsePoly s d m a).coeff j).natDegree≤ s.card-j*m := by
  rw [responsePoly,finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro C hC
  obtain ⟨g,e⟩ := p.one_cut ((byStem_sub _ _ _ _) hC)
  rw [coeff_C_mul,← e]
  exact (short_product _ _).trans ((g.sweep_size j).trans
    (Nat.sub_le_sub_right (card_le_card sdiff_subset) _))
theorem EvenEnds.response_short {l : ℕ} (k : EvenEnds s W d t V r m l) (a j : ℕ) :
    ((responsePoly s d m a-responsePoly t r m a).coeff j).natDegree≤ m := by
  rw [coeff_sub]
  by_cases z : m+j*m< s.card
  · rw [k.p.response_coeff,k.q.response_coeff]
    exact k.marked_short a j z
  · have := k.size
    exact (natDegree_sub_le _ _).trans (max_le ((k.p.response_size a j).trans (by omega))
      ((k.q.response_size a j).trans (by omega)))
theorem Comparison.sweep_short (k : Comparison s W d t V r m) (j : ℕ) :
    ((sweep s d (big s d m)-sweep t r (big t r m)).coeff j).natDegree≤ m := by
  rw [coeff_sub,k.p.sweep_coeff k.p.to_arms,k.q.sweep_coeff k.q.to_arms]
  exact k.p.short_all k.q.toPlot k.p.pos k.size k.equal j
end
end Splits
end
-- UniformCost
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {a l : ℕ}
omit [DecidableEq α] in
theorem uniform_cost (h : ∀ C ∈ I,d C=a) : cost d I=a^I.card := by
  rw [cost,prod_congr rfl h,prod_const]
omit [DecidableEq α] in
theorem uniform_mass (h : ∀ C ∈ I,d C=a) (j : ℕ) :
    weightAt I d j=I.card.choose j*a^j := by
  rw [weightAt]
  trans ∑ _J ∈ I.powersetCard j,a^j
  · refine sum_congr rfl fun J hJ => ?_
    obtain ⟨p,q⟩ := mem_powersetCard.mp hJ
    rw [uniform_cost (fun C hc => h C (p hc) : ∀ C ∈ J,d C=a),q]
  · rw [sum_const,smul_eq_mul,card_powersetCard]
omit [DecidableEq α] in
theorem stem_uniform (s : Finset α) (d : Lengths α) (m a : ℕ) :
    ∀ C ∈ byStem s d m a,d C=a := fun _ h => (mem_filter.mp h).2
theorem Plot.arm_size (p : Plot s W d m) (sub : I ⊆ big s d m) (j : ℕ) :
    ((armPoly d I).coeff j).natDegree≤ I.card*m := by
  rw [arm_coeff]
  apply natDegree_sum_le_of_forall_le
  intro J _
  apply (short_product _ _).trans
  have e : I\J ⊆ big s d m := sdiff_subset.trans sub
  rw [← p.grove.product (e.trans p.to_arms),F_degree,p.picked_card e]
  exact Nat.mul_le_mul_right m (card_le_card sdiff_subset)
theorem Plot.arm_degree (p : Plot s W d m) (sub : I ⊆ big s d m) :
    ((armPoly d I).coeff 0).natDegree=I.card*m := by
  rw [arm_zero,← p.grove.product (sub.trans p.to_arms),F_degree,p.picked_card sub]
theorem Plot.arm_norm (p : Plot s W d m) (sub : I ⊆ big s d m) :
    ((armPoly d I).coeff 0).eval 1=1 := by
  rw [arm_zero,← p.grove.product (sub.trans p.to_arms),(F_normal _ _).value]
theorem oneAt_one (d : Lengths α) (h : I.Nonempty) :
    (oneAt I d).eval 1=(weightAt I d (I.card-1):K) := by
  rw [oneAt,eval_finsetSum,weightAt,omit_one I h,Nat.cast_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [eval_mul,eval_natCast,(F_normal _ _).value,mul_one]
theorem oneAt_size (sub : I ⊆ big s d m) (h : I.Nonempty) :
    (oneAt I d).natDegree=m := by
  apply le_antisymm
  · apply natDegree_sum_le_of_forall_le
    intro T hT
    exact (short_product _ _).trans (by rw [F_degree,(mem_big.mp (sub hT)).2.2])
  · have x := natDegree_map_le (p:=averageOne I d) (f:=constantCoeff)
    rw [average_spec sub h,natDegree_X_pow] at x
    exact x.trans (byMass_degree _ _)
theorem EvenEnds.top_weights (k : EvenEnds s W d t V r m l) (a : ℕ) :
    cost d (byStem s d m a)=cost r (byStem t r m a) := by
  rw [uniform_cost (stem_uniform s d m a),uniform_cost (stem_uniform t r m a),k.freq]
theorem EvenEnds.one_weights (k : EvenEnds s W d t V r m l) (a j : ℕ) :
    weightAt (byStem s d m a) d j=weightAt (byStem t r m a) r j := by
  rw [uniform_mass (stem_uniform s d m a),uniform_mass (stem_uniform t r m a),k.freq]
end
end Splits
end
-- ClassCross
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {a l : ℕ}
theorem EvenEnds.cross (k : EvenEnds s W d t V r m l) (a : ℕ) :
    let A := armPoly d (byStem s d m a)
    let B := armPoly r (byStem t r m a)
    let c := (byStem s d m a).card*m
    ∀ j,(crossDelta A B).coeff j≠0 →
      ((crossDelta A B).coeff j).natDegree+s.card≤ c+(m+c) := by
  dsimp only
  refine cross_degree (response_identity s d m a) (response_identity t r m a)
    (fun j => (k.p.sweep_size j).trans (Nat.sub_le _ _))
    (fun j => (k.p.response_size a j).trans (Nat.sub_le _ _)) ?_ ?_
    k.sweep_short (k.response_short a) (k.p.arm_size (byStem_sub _ _ _ _)) ?_
  · rw [k.p.sweep_zero k.p.to_arms,F_degree]
  · rw [k.p.sweep_zero k.p.to_arms]
    exact F_nz _ _
  · rw [k.freq a]
    exact k.q.arm_size (byStem_sub _ _ _ _)
theorem EvenEnds.class_bound (k : EvenEnds s W d t V r m l) (a : ℕ) :
    let A := (armPoly d (byStem s d m a)).coeff 0
    let B := (armPoly r (byStem t r m a)).coeff 0
    let c := (byStem s d m a).card*m
    A≠B → (A-B).natDegree+s.card≤ c+(m+c) := by
  intro A B c z
  have hp := cost_pos (byStem_sub t r m a)
  have e := k.cross a (byStem s d m a).card
  rw [cross_coeff,arm_last,k.freq a,arm_last,k.top_weights a,← mul_sub] at e
  have h := e (mul_ne_zero (by exact_mod_cast hp.ne') (sub_ne_zero.mpr (Ne.symm z)))
  rw [degree_times_nat hp,← neg_sub,natDegree_neg,← k.freq a] at h
  exact h
theorem EvenEnds.small_class (k : EvenEnds s W d t V r m l) (n : 3*m≤ s.card)
    (a : ℕ) (ha : (byStem s d m a).Nonempty)
    (half : 2*((byStem s d m a).card*m)≤ s.card) : F s d=F t r := by
  have sub := byStem_sub s d m a
  have sub' := byStem_sub t r m a
  have norm := (k.p.arm_norm sub).trans (k.q.arm_norm sub').symm
  apply k.subclass sub sub' ha
  rw [← arm_zero,← arm_zero]
  have pos := card_pos.mpr ha
  have pos' := pos
  rw [k.freq a] at pos'
  have hb := card_pos.mp pos'
  have g := k.class_bound a
  dsimp only at g
  by_cases one : (byStem s d m a).card=1
  · by_contra z
    have x := positive_difference norm z
    specialize g z
    rw [one,one_mul] at g
    omega
  have y := k.cross a ((byStem s d m a).card-1)
  have h : ((crossDelta (armPoly d (byStem s d m a)) (armPoly r (byStem t r m a))).coeff
      ((byStem s d m a).card-1)).natDegree≤ m := by
    by_cases z : (crossDelta (armPoly d (byStem s d m a)) (armPoly r (byStem t r m a))).coeff
        ((byStem s d m a).card-1)=0
    · simp [z]
    · specialize y z;omega
  rw [cross_coeff,arm_penultimate d ha,k.freq a,arm_penultimate r hb] at h
  refine penultimate_unique k.p.pos ?_ ?_ h norm ?_ (oneAt_size sub' hb)
  · rw [k.q.arm_degree sub',← k.freq a,← two_mul]
    exact Nat.mul_le_mul_right m (by omega)
  · by_cases z : (armPoly d (byStem s d m a)).coeff 0=(armPoly r (byStem t r m a)).coeff 0
    · simp [z]
    · specialize g z;omega
  · rw [oneAt_one d ha,oneAt_one r hb,k.one_weights,k.freq]
end
end Splits
end
-- PairJet
section
open Polynomial RootBranch
namespace Splits
noncomputable section
variable {H H' B B' A A' D D' : P} {a b l m n : ℕ}
def pairModel (H B A D : P) := H-B+B*(A*D)-(A+D)
def singleModel (H B A : P) := H-B+B*A-A
def choiceModel (H B A D : P) (a b : ℕ) :=
  (a:P)*singleModel H B A+(b:P)*singleModel H B D
theorem pair_jet (lpos : 0< l) (lm : l≤ m)
    (d : (B-B').natDegree≤ l) (h : (H-H').natDegree≤ l)
    (v : B.eval 1=B'.eval 1) (sa : (A-A').natDegree≤ m-l) (sd : (D-D').natDegree≤ m-l)
    (p : spec B'=X^l) (q : spec A'=X^m) (r : spec D=X^m) (u : spec A=X^m)
    (c : pairModel H B A D=pairModel H' B' A' D')
    (ib : Agree n B B') (ia : Agree n A A') (id : Agree n D D') :
    jet n B B'=0 ∧ jet n H H'=0 ∧ jet n A A'+jet n D D'=0 := by
  have t := jet_zero c n
  have e : spec (A*D)=X^(m+m) := by
    rw [spec,Polynomial.map_mul,← show spec A=A.map constantCoeff by rfl,
      ← show spec D=D.map constantCoeff by rfl,u,r,pow_add]
  rw [pairModel,pairModel,jet_sub,jet_add,jet_sub,jet_mul ib (ia.mul id),jet_add,jet_mul ia id,
    p,q,r,e] at t
  refine LastTwo.full m l lpos lm _ _ _ ((jet_size _ _ _).trans d)
    ((jet_size _ _ _).trans h) (jet_norm v n)
    ((natDegree_add_le _ _).trans (max_le ((jet_size _ _ n).trans sa)
      ((jet_size _ _ n).trans sd))) ?_
  rw [pow_add (X:K) l m]
  linear_combination t
theorem single_jet (ib : Agree n B B') (ia : Agree n A A')
    (h : jet n H H'=0) (z : jet n B B'=0) :
    jet n (singleModel H B A) (singleModel H' B' A')=(spec B'-1)*jet n A A' := by
  rw [singleModel,singleModel,jet_sub,jet_add,jet_sub,jet_mul ib ia,h,z]
  ring
theorem pair_recover (lpos : 0< l) (lm : l≤ m) (ne : a≠b)
    (d : (B-B').natDegree≤ l) (h : (H-H').natDegree≤ l)
    (v : B.eval 1=B'.eval 1) (sa : (A-A').natDegree≤ m-l) (sd : (D-D').natDegree≤ m-l)
    (p : spec B'=X^l) (q : spec A'=X^m) (r : spec D=X^m) (u : spec A=X^m)
    (c : pairModel H B A D=pairModel H' B' A' D')
    (f : choiceModel H B A D a b=choiceModel H' B' A' D' a b) :
    B=B' ∧ H=H' ∧ A=A' ∧ D=D' := by
  have z : ∀ n,jet n B B'=0 ∧ jet n H H'=0 ∧ jet n A A'=0 ∧ jet n D D'=0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have ib : Agree n B B' := fun i g => jet_eq.mp (ih i g).1
      have ia : Agree n A A' := fun i g => jet_eq.mp (ih i g).2.2.1
      have id : Agree n D D' := fun i g => jet_eq.mp (ih i g).2.2.2
      obtain ⟨xb,xh,x⟩ := pair_jet lpos lm d h v sa sd p q r u c ib ia id
      have k := jet_zero f n
      rw [choiceModel,choiceModel,jet_add,jet_scale,jet_scale,single_jet ib ia xh xb,
        single_jet ib id xh xb,p,mul_left_comm (a:K),mul_left_comm (b:K),← mul_add] at k
      have y := (mul_eq_zero.mp k).resolve_left (GlobalSingle.nonzero _ lpos)
      refine ⟨xb,xh,LastTwo.identify (a:ℚ) (b:ℚ) (by exact_mod_cast ne) _ _ x ?_⟩
      simpa using y
  exact ⟨all_jets fun i => (z i).1,all_jets fun i => (z i).2.1,
    all_jets fun i => (z i).2.2.1,all_jets fun i => (z i).2.2.2⟩
end
end Splits
end
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
section
-- Retained
def base (s : Finset α) (d : Lengths α) (m : ℕ) := rest s (big s d m)
def retain (s : Finset α) (d : Lengths α) (m : ℕ) (I : Finset (Finset α)) :=
  rest s (big s d m\I)
theorem Plot.base_plot (p : Plot s W d m) : Plot (base s d m) W d m :=
  p.on_rest (Finset.Subset.refl _)
theorem Plot.base_card (p : Plot s W d m) :
    (base s d m).card=s.card-(big s d m).card*m := p.left_size (Finset.Subset.refl _)
theorem Plot.base_total (p : Plot s W d m) :
    s.card=(base s d m).card+(big s d m).card*m := by
  rw [p.base_card,Nat.sub_add_cancel (p.pack (Finset.Subset.refl _))]
theorem Plot.keep_plot (p : Plot s W d m) (I : Finset (Finset α)) :
    Plot (retain s d m I) W d m := p.on_rest sdiff_subset
theorem Plot.keep_big (p : Plot s W d m) (sub : I ⊆ big s d m) :
    big (retain s d m I) d m=I := by
  rw [retain,p.remaining sdiff_subset,Finset.sdiff_sdiff_eq_self sub]
theorem retain_all (s : Finset α) (d : Lengths α) (m : ℕ) :
    retain s d m (big s d m)=s := by rw [retain,Finset.sdiff_self,rest_empty]
theorem keep_rest {I : Finset (Finset α)} (sub : I ⊆ big s d m) :
    rest (retain s d m I) I=base s d m := by
  rw [retain,← rest_union,sdiff_union_of_subset sub,base]
theorem Plot.keep_base (p : Plot s W d m) (sub : I ⊆ big s d m) :
    base (retain s d m I) d m=base s d m := by
  rw [base,p.keep_big sub,keep_rest sub]
theorem Plot.keep_card (p : Plot s W d m) (sub : I ⊆ big s d m) :
    (retain s d m I).card=(base s d m).card+I.card*m := by
  have e := (p.keep_plot I).base_total
  rw [p.keep_base sub,p.keep_big sub] at e
  exact e
theorem Plot.keep_factor (p : Plot s W d m) (sub : I ⊆ big s d m) :
    F (retain s d m I) d=F (base s d m) d*∏ A ∈ I,F A d := by
  have j := p.keep_plot I
  have k := j.to_arms
  rw [p.keep_big sub] at k
  rw [j.factor_out k,keep_rest sub]
theorem Plot.keep_corr (p : Plot s W d m) (sub : I ⊆ big s d m) :
    correction (retain s d m I) W d=correction (base s d m) W d+
      ∑ A ∈ I,correction A W d := by
  have j := p.keep_plot I
  have k := j.to_arms
  rw [p.keep_big sub] at k
  have c := j.neighbors k
  have e : retain s d m I=gather I∪rest (retain s d m I) I :=
    (union_sdiff_of_subset (gather_sub k)).symm
  have h := j.lay.add e c
  rw [keep_rest sub,j.lay.corrections k,add_comm] at h
  exact h
theorem Plot.keep_gen (p : Plot s W d m) (sub : I ⊆ big s d m) :
    gen (retain s d m I) W=gen (base s d m) W-F (base s d m) d+
        F (base s d m) d*(∏ A ∈ I,F A d)-(∑ A ∈ I,F A d)+(∑ A ∈ I,gen A W) := by
  have k := p.keep_corr sub
  simp only [correction,p.keep_factor sub,sum_sub_distrib] at k
  linear_combination -k
theorem Plot.keep_one (p : Plot s W d m) (h : A ∈ big s d m) :
    gen (retain s d m {A}) W=singleModel (gen (base s d m) W) (F (base s d m) d) (F A d)+gen A W := by
  rw [p.keep_gen (singleton_subset_iff.mpr h),prod_singleton,sum_singleton,sum_singleton,singleModel]
theorem Plot.keep_two (p : Plot s W d m) (a : A ∈ big s d m) (b : B ∈ big s d m) (n : A≠B) :
    gen (retain s d m {A,B}) W=pairModel (gen (base s d m) W) (F (base s d m) d) (F A d) (F B d)+
      (gen A W+gen B W) := by
  rw [p.keep_gen (insert_subset a (singleton_subset_iff.mpr b)),prod_pair n,
    sum_pair n,sum_pair n,pairModel]
theorem Plot.full_factor (p : Plot s W d m) :
    F s d=F (base s d m) d*∏ C ∈ big s d m,F C d := p.factor_out p.to_arms
theorem Plot.full_gen (p : Plot s W d m) :
    gen s W=gen (base s d m) W-F (base s d m) d+F s d-
      (∑ A ∈ big s d m,F A d)+(∑ A ∈ big s d m,gen A W) := by
  have k := p.keep_gen (Finset.Subset.refl _)
  rw [retain_all,← p.full_factor] at k
  exact k
end
end
end Splits
end
-- TwoLargest
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
structure TopPair (s : Finset α) (d : Lengths α) (m : ℕ) (A B : Finset α) : Prop where
  ne : A≠B
  tops : big s d m={A,B}
theorem Plot.two_limit (p : Plot s W d m) (n : s.card< 3*m) :
    (big s d m).card≤ 2 := by
  by_contra! l
  exact n.not_ge ((Nat.mul_le_mul_right m l).trans (p.pack (Finset.Subset.refl _)))
theorem Plot.pair (p : Plot s W d m) (n : s.card< 3*m)
    (a : A ∈ big s d m) (b : B ∈ big s d m) (ne : A≠B) : TopPair s d m A B := by
  refine ⟨ne,(eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr b)) ?_).symm⟩
  rw [card_pair ne]
  exact p.two_limit n
namespace TopPair
variable {a b : ℕ}
theorem rev (x : TopPair s d m A B) : TopPair s d m B A :=
  ⟨x.ne.symm,x.tops.trans (pair_comm _ _)⟩
theorem fst (x : TopPair s d m A B) : A ∈ big s d m := by
  rw [x.tops];exact mem_insert_self _ _
theorem snd (x : TopPair s d m A B) : B ∈ big s d m := x.rev.fst
theorem card (x : TopPair s d m A B) : (big s d m).card=2 := by
  rw [x.tops,card_pair x.ne]
theorem size (x : TopPair s d m A B) (p : Plot s W d m) :
    s.card=(base s d m).card+2*m := by
  exact p.base_total.trans (by rw [x.card])
theorem filt (x : TopPair s d m A B) (f : Finset α → ℕ) (ne : f A≠f B) :
    (big s d m).filter (fun C => f C=f A)={A} := by
  ext C
  simp only [x.tops,mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨h|h,e⟩
    · exact h
    · subst C;exact (ne e.symm).elim
  · rintro rfl;exact ⟨.inl rfl,rfl⟩
theorem without (x : TopPair s d m A B) : s\A=retain s d m {B} := by
  have h : big s d m\{B}={A} := by
    rw [x.tops]
    ext C
    simp only [mem_sdiff,mem_singleton,mem_insert]
    exact ⟨fun h => h.1.resolve_right h.2,fun e => ⟨.inl e,fun z => x.ne (e.symm.trans z)⟩⟩
  rw [retain,h]
  simp [rest,gather]
theorem ordinary (x : TopPair s d m A B) (p : Plot s W d m) :
    gen s W=pairModel (gen (base s d m) W) (F (base s d m) d) (F A d) (F B d)+
      (gen A W+gen B W) := by
  have h := p.keep_two x.fst x.snd x.ne
  rw [← x.tops,retain_all] at h
  exact h
theorem retained (x : TopPair s d m A B) (p : Plot s W d m) :
    gen (s\A) W=singleModel (gen (base s d m) W) (F (base s d m) d) (F B d)+gen B W := by
  rw [x.without,p.keep_one x.snd]
theorem weighted (x : TopPair s d m A B) (p : Plot s W d m) :
    ordinaryAt s W d (big s d m) 1=
    choiceModel (gen (base s d m) W) (F (base s d m) d) (F A d) (F B d) (d B) (d A)+
      ((d B:P)*gen A W+(d A:P)*gen B W) := by
  rw [ordinaryAt,powersetCard_one,sum_map,x.tops,sum_pair x.ne]
  simp [cost,rest,gather]
  rw [x.retained p,x.rev.retained p,choiceModel]
  ring
end TopPair
end
end Splits
end
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
section
-- Downward
theorem mix_as_sum (s : Finset α) (W d : Lengths α) (j : ℕ) (g : Record → ℝ) :
    mix s W d j g=∑ C ∈ big s d j,(d C:ℝ)*nu C W g := by
  exact sum_big s d j _ (by intro C _ _ z;simp [z])
theorem Apart.mix_add (z : Apart A B d) (pos : 0< j) (W : Lengths α) (g : Record → ℝ) :
    mix (A∪B) W d j g=mix A W d j g+mix B W d j g := by
  have v : big (A∪B) d j=big A d j∪big B d j := by
    ext T
    simp only [mem_big,mem_union]
    exact ⟨fun h => (z.2 _ h.1 h.2.1).imp (fun l => ⟨l,h.2⟩) (fun r => ⟨r,h.2⟩),
      fun h => h.elim (fun l => ⟨l.1.trans subset_union_left,l.2⟩)
        (fun r => ⟨r.1.trans subset_union_right,r.2⟩)⟩
  have e : Disjoint (big A d j) (big B d j) := by
    refine disjoint_left.mpr fun T x y => ?_
    obtain ⟨a,_,k⟩ := mem_big.mp x
    obtain ⟨u,hu⟩ := card_pos.mp (pos.trans_eq k.symm)
    exact disjoint_left.mp z.1 (a hu) ((mem_big.mp y).1 hu)
  rw [mix_as_sum,mix_as_sum,mix_as_sum,v,sum_union e]
theorem Plot.both_sides (p : Plot s W d m) (pos : 0< j) (kp : 0< k) (size : s.card=j+k)
    (g : Record → ℝ) :
    nu s W (cutTest (j+k) j (fun _ => g))=mix s W d j g+
      ∑ C ∈ big s d k,(d C:ℝ)*nu (s\C) W g := by
  obtain ⟨u,q⟩ := p.valid
  have v := p.lay.project q
  rw [← size,q.select _ pos (by omega),mix]
  trans ∑ C ∈ s.powersetCard j,((d C:ℝ)*nu C W g+(d (s\C):ℝ)*nu C W g)
  · refine sum_congr rfl fun C hc => ?_
    obtain ⟨a,b⟩ := mem_powersetCard.mp hc
    have pr : Proper s C := ⟨card_pos.mp (pos.trans_eq b.symm),a,
      fun h => by have := card_le_card h;omega⟩
    rw [v.project C pr,Nat.cast_add,add_mul]
  rw [sum_add_distrib]
  congr 1
  have e : s.card-k=j := by omega
  conv => lhs;rw [← e,complements s k (by omega)]
  refine Eq.trans ?_ (sum_big s d k (fun C => (d C:ℝ)*nu (s\C) W g)
    (by intro C _ _ z;simp [z]))
  exact sum_congr rfl fun C hc => by
    rw [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hc).1]
theorem Plot.mix_down (p : Plot s W d m) (sub : J ⊆ big s d m)
    (pos : 0< j) (g : Record → ℝ) :
    mix (retain s d m J) W d j g=
      mix (base s d m) W d j g+∑ C ∈ J,mix C W d j g := by
  have q := p.keep_plot J
  have h := q.to_arms
  rw [p.keep_big sub] at h
  have c := q.neighbors h
  have e : retain s d m J=gather J∪rest (retain s d m J) J :=
    (union_sdiff_of_subset (gather_sub h)).symm
  have v (I : Finset (Finset α)) (i : I ⊆ big s d m) :
      mix (gather I) W d j g=∑ C ∈ I,mix C W d j g := by
    induction I using Finset.induction_on with
    | empty =>
        have u : big (gather (∅ : Finset (Finset α))) d j=∅ := by
          apply eq_empty_of_forall_notMem
          intro T hT
          obtain ⟨a,_,b⟩ := mem_big.mp hT
          simp [gather] at a
          rw [a,card_empty] at b;omega
        rw [mix_as_sum,u,sum_empty,sum_empty]
    | @insert T I n ih =>
        rw [show gather (insert T I)=T∪gather I from biUnion_insert,
          (p.grove.peel (i.trans p.to_arms) n).mix_add pos,
          ih ((subset_insert _ _).trans i),sum_insert n]
  have w := c.mix_add pos W g
  rw [← e,keep_rest sub,v J sub,add_comm] at w
  exact w
theorem mix_whole (s : Finset α) (W d : Lengths α) (g : Record → ℝ) :
    mix s W d s.card g=(d s:ℝ)*nu s W g := by rw [mix,powersetCard_self,sum_singleton]
end
section
variable {l : ℕ}
section
-- BaseCut
def sampleBase (j l m : ℕ) (g : Record → ℝ) := cutTest (l+j*m) l (fun _ => g)
theorem Plot.one_base (p : Plot s W d m) (pos : 0< m)
    (size : (base s d m).card=l) (lp : 0< l) (ha : A ∈ big s d m) (g : Record → ℝ) :
    nu (retain s d m {A}) W (sampleBase 1 l m g)=
      (d (base s d m):ℝ)*nu (base s d m) W g+mix A W d l g+
      (d A:ℝ)*nu (base s d m) W g := by
  have i := singleton_subset_iff.mpr ha
  have h := p.keep_card i
  rw [size,card_singleton,one_mul] at h
  rw [sampleBase,one_mul,(p.keep_plot _).both_sides lp pos h,p.mix_down i lp,
    p.keep_big i,sum_singleton,sum_singleton,← size,mix_whole]
  have x := keep_rest i
  simp [rest,gather] at x
  rw [x]
theorem Plot.pair_base (p : Plot s W d m) (pos : 0< m)
    (size : (base s d m).card=l) (lp : 0< l) (sub : I ⊆ big s d m)
    (k : I.card=2) (g : Record → ℝ) :
    nu (retain s d m I) W (sampleBase 2 l m g)=
      (d (base s d m):ℝ)*nu (base s d m) W g+∑ A ∈ I,mix A W d l g := by
  have h := p.keep_card sub
  rw [size,k] at h
  have y : big (retain s d m I) d (2*m)=∅ := by
    apply eq_empty_of_forall_notMem
    intro C hc
    obtain ⟨a,b,c⟩ := mem_big.mp hc
    have := (p.keep_plot I).width a b
    omega
  rw [sampleBase,(p.keep_plot _).both_sides lp (by omega : 0< 2*m) h,p.mix_down sub lp,
    y,sum_empty,add_zero,← size,mix_whole]
def baseWeight (s : Finset α) (d : Lengths α) (m : ℕ) (I : Finset (Finset α)) :=
  (d (base s d m):ℝ)+∑ A ∈ I,(d A:ℝ)
theorem Plot.base_cut (p : Plot s W d m) (pos : 0< m)
    (size : (base s d m).card=l) (lp : 0< l) (sub : I ⊆ big s d m)
    (k : I.card=2) (g : Record → ℝ) :
    (∑ A ∈ I,nu (retain s d m {A}) W (sampleBase 1 l m g))-
      nu (retain s d m I) W (sampleBase 2 l m g)=
      baseWeight s d m I*nu (base s d m) W g := by
  rw [p.pair_base pos size lp sub k]
  rw [sum_congr rfl (fun A h => p.one_base pos size lp (sub h) g)]
  rw [sum_add_distrib,sum_add_distrib,sum_const,k,nsmul_eq_mul,baseWeight,add_mul,sum_mul]
  push_cast
  ring
theorem baseWeight_pos (sub : I ⊆ big s d m) (k : I.card=2) : 0< baseWeight s d m I := by
  apply add_pos_of_nonneg_of_pos (by positivity : 0≤(d (base s d m):ℝ))
  refine sum_pos (fun A ha => ?_) (card_pos.mp (by omega))
  exact_mod_cast (mem_big.mp (sub ha)).2.1
def shifted (d : Lengths α) (I : Finset (Finset α)) := ∏ A ∈ I,(F A d-1)
theorem shifted_spec (sub : I ⊆ big s d m) :
    (shifted d I).map constantCoeff=(X^m-1)^I.card := by
  rw [shifted,Polynomial.map_prod,← prod_const]
  refine prod_congr rfl fun A ha => ?_
  rw [Polynomial.map_sub,Polynomial.map_one,F_spec,(mem_big.mp (sub ha)).2.2]
theorem Plot.base_difference (p : Plot s W d m) (sub : I ⊆ big s d m)
    (k : I.card=2) :
    gen (retain s d m I) W-(∑ A ∈ I,gen (retain s d m {A}) W)+gen (base s d m) W=
      F (base s d m) d*shifted d I := by
  obtain ⟨A,B,ne,rfl⟩ := card_eq_two.mp k
  have a := sub (mem_insert_self _ _)
  have b := sub (mem_insert_of_mem (mem_singleton_self _))
  rw [p.keep_two a b ne,sum_pair ne,p.keep_one a,p.keep_one b,shifted,prod_pair ne,
    pairModel,singleModel,singleModel]
  ring
theorem fixed_law {a b : ℝ} (z : 0< a)
    (h : ∀ w : Record → ℝ, a*nu s W w=b*nu t V w) : nu s W=nu t V := by
  have e := h (fun _ => 1)
  rw [nu_mass,nu_mass,mul_one,mul_one] at e
  subst b
  exact funext fun w => mul_left_cancel₀ z.ne' (h w)
end
end
section
variable {a l : ℕ}
section
-- Bundles
theorem appearance {R : Type} [CommSemiring R] (s : Finset α) (j : ℕ) (f : α → R) :
    (∑ I ∈ s.powersetCard (j+1),∑ i ∈ I,f i)=
      ((s.card-1).choose j:R)*∑ i ∈ s,f i := by
  rw [← incident s j (fun _ i => f i),← reorder_erase s s j (fun i _ => f i),mul_sum]
  exact sum_congr rfl fun i hi => by
    rw [sum_const,nsmul_eq_mul,card_powersetCard,card_erase_of_mem hi]
def bundle (s : Finset α) (W d : Lengths α) (m j : ℕ) : Obs Record :=
  fun g => ∑ I ∈ (big s d m).powersetCard j,nu (retain s d m I) W g
def uSum (s : Finset α) (W d : Lengths α) (m j : ℕ) :=
  ∑ I ∈ (big s d m).powersetCard j,gen (retain s d m I) W
theorem bundle_single (s : Finset α) (W d : Lengths α) (m : ℕ) (g : Record → ℝ) :
    bundle s W d m 1 g=∑ A ∈ big s d m,nu (retain s d m {A}) W g := by
  rw [bundle,powersetCard_one,sum_map];rfl
theorem uSum_single (s : Finset α) (W d : Lengths α) (m : ℕ) :
    uSum s W d m 1=∑ A ∈ big s d m,gen (retain s d m {A}) W := by
  rw [uSum,powersetCard_one,sum_map];rfl
theorem bundle_full (s : Finset α) (W d : Lengths α) (m : ℕ) :
    bundle s W d m (big s d m).card=nu s W := by
  funext g
  rw [bundle,powersetCard_self,sum_singleton,retain_all]
theorem Plot.bundle_gen (p : Plot s W d m) (j : ℕ) (f : Probe) :
    bundle s W d m j (genTest ((base s d m).card+j*m) f)=f (uSum s W d m j) := by
  rw [bundle,uSum,map_sum]
  refine sum_congr rfl fun I hi => ?_
  obtain ⟨sub,k⟩ := mem_powersetCard.mp hi
  rw [← gen_obs,p.keep_card sub,k]
theorem equal_sum (p : Plot s W d m) (q : Plot t V r m) (c : (base s d m).card=(base t r m).card)
    (h : bundle s W d m j=bundle t V r m j) : uSum s W d m j=uSum t V r m j := by
  apply probes
  intro f
  rw [← p.bundle_gen,← q.bundle_gen,c,h]
def Flat (s : Finset α) (d : Lengths α) (m a : ℕ) :=
  ∀ C ∈ big s d m,d C=a
structure UniformEnds (s : Finset α) (W d : Lengths α) (t : Finset β) (V r : Lengths β)
    (m l a : ℕ) : Prop extends EvenEnds s W d t V r m l where
  left_flat : Flat s d m a
  right_flat : Flat t r m a
omit [DecidableEq α] in
theorem Flat.mass (x : Flat s d m a) (h : (big s d m).Nonempty) : 0< a := by
  obtain ⟨C,hc⟩ := h
  rw [← x C hc]
  exact (mem_big.mp hc).2.1
theorem Flat.survive (x : Flat s d m a) (le : j≤(big s d m).card)
    (W : Lengths α) (g : Record → ℝ) :
    ensemble s W (big s d m) (stems d) ((big s d m).card-j) g=
      (a:ℝ)^((big s d m).card-j)*bundle s W d m j g := by
  rw [ensemble_stems,complements _ _ le,bundle,mul_sum]
  refine sum_congr rfl fun I hI => ?_
  obtain ⟨sub,k⟩ := mem_powersetCard.mp hI
  rw [uniform_cost (fun C hC => x C (mem_sdiff.mp hC).1 :
    ∀ C ∈ big s d m\I,d C=a),card_sdiff_of_subset sub,k,Nat.cast_pow]
  rfl
theorem UniformEnds.bundle_eq (k : UniformEnds s W d t V r m l a)
    (le : j≤(big s d m).card) (lt : m<(base s d m).card+j*m) :
    bundle s W d m j=bundle t V r m j := by
  have x := k.p.base_total
  have y := k.p.many
  have r0 : m+((big s d m).card-j)*m< s.card := by rw [Nat.sub_mul];omega
  have h := k.p.all_eq k.q.toPlot k.p.pos k.size k.equal _ r0
  have z := k.left_flat.mass k.p.seen
  funext g
  have e := congrFun h g
  rw [k.left_flat.survive le,k.card,k.right_flat.survive (le.trans_eq k.card)] at e
  exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast z.ne' : (a:ℝ)≠0)) e
end
end
section
variable {l : ℕ}
section
-- PairDeck
structure PairDeck (s : Finset α) (W d : Lengths α) (t : Finset β) (V r : Lengths β)
    (m : ℕ) : Prop extends Comparison s W d t V r m where
  count : (big s d m).card=(big t r m).card
  many : 2≤(big s d m).card
  present : 0<(base s d m).card
  one : bundle s W d m 1=bundle t V r m 1
  two : bundle s W d m 2=bundle t V r m 2
theorem PairDeck.same_size (k : PairDeck s W d t V r m) :
    (base s d m).card=(base t r m).card := by
  rw [k.p.base_card,k.q.base_card,k.size,k.count]
def massPairs (s : Finset α) (d : Lengths α) (m : ℕ) :=
  ∑ I ∈ (big s d m).powersetCard 2,baseWeight s d m I
theorem massPairs_pos (h : 2≤(big s d m).card) : 0< massPairs s d m :=
  sum_pos (fun _ hi => baseWeight_pos (mem_powersetCard.mp hi).1
    (mem_powersetCard.mp hi).2) (powersetCard_nonempty.mpr h)
theorem Plot.combined (p : Plot s W d m) (pos : 0< m) (size : (base s d m).card=l)
    (lp : 0< l) (g : Record → ℝ) :
    (((big s d m).card-1).choose 1:ℝ)*bundle s W d m 1 (sampleBase 1 l m g)-
      bundle s W d m 2 (sampleBase 2 l m g)=massPairs s d m*nu (base s d m) W g := by
  rw [bundle_single,← appearance (big s d m) 1 (fun A =>
    nu (retain s d m {A}) W (sampleBase 1 l m g)),bundle,← sum_sub_distrib,massPairs,sum_mul]
  exact sum_congr rfl fun I hI =>
    p.base_cut pos size lp (mem_powersetCard.mp hI).1 (mem_powersetCard.mp hI).2 g
theorem PairDeck.base_law (k : PairDeck s W d t V r m) :
    nu (base s d m) W=nu (base t r m) V := by
  apply fixed_law (b:=massPairs t r m) (massPairs_pos k.many)
  intro g
  rw [← k.p.combined k.p.pos rfl k.present,← k.q.combined k.q.pos k.same_size.symm k.present,
    k.count,k.one,k.two]
def pairsPoly (s : Finset α) (d : Lengths α) (m : ℕ) :=
  ∑ I ∈ (big s d m).powersetCard 2,shifted d I
theorem Plot.combined_poly (p : Plot s W d m) :
    uSum s W d m 2-(((big s d m).card-1).choose 1:P)*uSum s W d m 1+
      ((big s d m).card.choose 2:P)*gen (base s d m) W=F (base s d m) d*pairsPoly s d m := by
  rw [uSum_single,← appearance (big s d m) 1 (fun A => gen (retain s d m {A}) W),uSum,
    ← sum_sub_distrib,← card_powersetCard,← nsmul_eq_mul,← sum_const,← sum_add_distrib,
    pairsPoly,mul_sum]
  exact sum_congr rfl fun I hI =>
    p.base_difference (mem_powersetCard.mp hI).1 (mem_powersetCard.mp hI).2
theorem pairs_spec (s : Finset α) (d : Lengths α) (m : ℕ) :
    (pairsPoly s d m).map constantCoeff=
      ((big s d m).card.choose 2:K)*((X^m-1)*(X^m-1)) := by
  rw [pairsPoly,Polynomial.map_sum,← card_powersetCard,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun I hI => ?_
  rw [shifted_spec (mem_powersetCard.mp hI).1,(mem_powersetCard.mp hI).2,pow_two]
theorem PairDeck.base_poly (k : PairDeck s W d t V r m) :
    F (base s d m) d=F (base t r m) r ∧ pairsPoly s d m=pairsPoly t r m := by
  have z := k.same_size
  have e := gen_eq z k.base_law
  have x := equal_sum k.p.toPlot k.q.toPlot z k.one
  have y := equal_sum k.p.toPlot k.q.toPlot z k.two
  have h : F (base s d m) d*pairsPoly s d m=F (base t r m) r*pairsPoly t r m := by
    rw [← k.p.combined_poly,← k.q.combined_poly,x,y,e,k.count]
  have n := Nat.choose_pos k.many
  have h' := congrArg (byMass ((big s d m).card.choose 2)) h
  simp only [byMass] at h'
  rw [mul_left_comm,mul_left_comm _ (F (base t r m) r)] at h'
  obtain ⟨g,_⟩ := residual_recover (F (base s d m) d) (byMass _ (pairsPoly s d m))
    (F (base t r m) r) (byMass _ (pairsPoly t r m)) k.p.pos
    (F_spec _ _) (byMass_spec n (pairs_spec _ _ _))
    ((natDegree_sub_le _ _).trans (max_le ((F_degree _ _).le.trans_eq z) (F_degree _ _).le))
    (by rw [eval_sub,(F_normal _ _).value,(F_normal _ _).value,sub_self]) h'
  rw [g] at h
  exact ⟨g,mul_left_cancel₀ (F_nz _ _) h⟩
end
end
section
variable {l a b : ℕ}
section
-- UnequalStems
theorem EvenEnds.base_same (k : EvenEnds s W d t V r m l) :
    (base s d m).card=(base t r m).card := by
  rw [k.p.base_card,k.q.base_card,k.size,k.card]
theorem EvenEnds.on_tip (k : EvenEnds s W d t V r m l)
    (x : TopPair s d m A B) (y : TopPair t r m A' B')
    (ne : d A≠d B) (a : d A=r A') (b : d B=r B') :
    gen A W=gen A' V ∧ (F A d-F A' r).natDegree≤ m-(base s d m).card := by
  have nx : byStem s d m (d A)={A} := x.filt d ne
  have ny : byStem t r m (d A)={A'} := by
    rw [a];exact y.filt r (by rw [← a,← b];exact ne)
  have g := k.gen_each (d A)
  rw [nx,ny,sum_singleton,sum_singleton] at g
  refine ⟨g,?_⟩
  by_cases z : F A d=F A' r
  · simp [z]
  have h := k.class_bound (d A)
  dsimp only at h
  rw [arm_zero,arm_zero,nx,ny,prod_singleton,prod_singleton,card_singleton,one_mul] at h
  specialize h z
  have := x.size k.p.toPlot
  omega
theorem EvenEnds.two_unequal (k : EvenEnds s W d t V r m l)
    (n : s.card< 3*m)
    (x : TopPair s d m A B) (y : TopPair t r m A' B')
    (ne : d A≠d B) (a : d A=r A') (b : d B=r B') : F s d=F t r := by
  obtain ⟨fa,da⟩ := k.on_tip x y ne a b
  obtain ⟨fb,db⟩ := k.on_tip x.rev y.rev ne.symm b a
  have h := gen_eq k.size k.equal
  rw [x.ordinary k.p.toPlot,y.ordinary k.q.toPlot,fa,fb] at h
  have j := ordinary_eq k.p.toPlot k.q.toPlot k.size (Finset.Subset.refl _) (Finset.Subset.refl _)
    (k.p.all_eq k.q.toPlot k.p.pos k.size k.equal 1 (by rw [one_mul];exact k.p.many))
  rw [x.weighted k.p.toPlot,y.weighted k.q.toPlot,fa,fb,← a,← b] at j
  have z := x.size k.p.toPlot
  have o := k.p.many
  have same := k.base_same
  have yb := (natDegree_sub_le _ _).trans <| max_le (F_degree (base s d m) d).le
    ((F_degree (base t r m) r).le.trans same.ge)
  have yh := (natDegree_sub_le _ _).trans <| max_le (gen_degree (base s d m) W)
    ((gen_degree (base t r m) V).trans same.ge)
  obtain ⟨e,_,f,g⟩ := pair_recover (by omega : 0<(base s d m).card) (by omega : (base s d m).card≤ m)
    ne.symm yb yh ((F_normal _ _).value.trans (F_normal _ _).value.symm) da db
    (by rw [spec,F_spec,same]) (by rw [spec,F_spec,(mem_big.mp y.fst).2.2])
    (by rw [spec,F_spec,(mem_big.mp x.snd).2.2]) (by rw [spec,F_spec,(mem_big.mp x.fst).2.2])
    (add_right_cancel h) (add_right_cancel j)
  rw [k.p.full_factor,k.q.full_factor,x.tops,y.tops,prod_pair x.ne,prod_pair y.ne,e,f,g]
theorem EvenEnds.distinct_stems (k : EvenEnds s W d t V r m l)
    (ne : a≠b) (ha : (byStem s d m a).Nonempty) (hb : (byStem s d m b).Nonempty) :
    F s d=F t r := by
  by_cases n : 3*m≤ s.card
  · have d0 : Disjoint (byStem s d m a) (byStem s d m b) :=
      disjoint_left.mpr fun _ x y => ne ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2)
    have v := k.p.pack (union_subset (byStem_sub s d m a) (byStem_sub s d m b))
    rw [card_union_of_disjoint d0,add_mul] at v
    by_cases y : 2*((byStem s d m a).card*m)≤ s.card
    · exact k.small_class n a ha y
    · exact k.small_class n b hb (by omega)
  · have same := k.size
    have left : (byStem t r m a).Nonempty := card_pos.mp ((k.freq a) ▸ card_pos.mpr ha)
    have right : (byStem t r m b).Nonempty := card_pos.mp ((k.freq b) ▸ card_pos.mpr hb)
    obtain ⟨A,hA⟩ := ha
    obtain ⟨B,hB⟩ := hb
    obtain ⟨A',hA'⟩ := left
    obtain ⟨B',hB'⟩ := right
    obtain ⟨x,e⟩ := mem_filter.mp hA
    obtain ⟨y,f⟩ := mem_filter.mp hB
    obtain ⟨x',e'⟩ := mem_filter.mp hA'
    obtain ⟨y',f'⟩ := mem_filter.mp hB'
    have h : d A≠d B := by rw [e,f];exact ne
    have h' : r A'≠r B' := by rw [e',f'];exact ne
    exact k.two_unequal (by omega) (k.p.pair (by omega) x y (fun z => h (congrArg d z)))
      (k.q.pair (by omega) x' y' (fun z => h' (congrArg r z))) h (e.trans e'.symm) (f.trans f'.symm)
end
end
section
variable {l a : ℕ}
section
-- PositiveBase
theorem Plot.base_short (p : Plot s W d m) :
    (F (base s d m) d-gen (base s d m) W).natDegree≤ m-1 := by
  apply p.base_plot.lay.short
  intro A ha
  have eq : big (base s d m) d m=∅ := by rw [base,p.remaining (Finset.Subset.refl _),Finset.sdiff_self]
  have h := p.base_plot.bound A ha
  have n : A.card≠m := by
    intro e
    have a := mem_big.mpr ⟨arm_sub ha,arm_pos ha,e⟩
    rw [eq] at a
    exact notMem_empty A a
  omega
theorem base_nz (h : 0<(base s d m).card) : F (base s d m) d-1≠0 := by
  intro z
  have e := F_degree (base s d m) d
  rw [sub_eq_zero.mp z,natDegree_one] at e
  omega
theorem Plot.lone (p : Plot s W d m) (z : big s d m={A}) :
    gen s W=gen (base s d m) W+gen A W-1+(F (base s d m) d-1)*(F A d-1) := by
  have h := p.full_gen
  rw [p.full_factor,z,prod_singleton,sum_singleton,sum_singleton] at h
  rw [h]
  ring
theorem EvenEnds.lone (k : EvenEnds s W d t V r m l) (one : (big s d m).card=1) :
    F s d=F t r := by
  have z := k.p.base_total
  rw [one,one_mul] at z
  have sz := k.p.many
  have lt : m<(base s d m).card := by omega
  have e := k.p.all_eq k.q.toPlot k.p.pos k.size k.equal (big s d m).card
    (by rw [one,one_mul];exact sz)
  have ea : ensemble s W (big s d m) (stems d) (big s d m).card=
      ensemble t V (big t r m) (stems r) (big t r m).card := by
    rw [e,k.card]
  have u := gen_eq k.base_same (law_removed (Finset.Subset.refl _) (Finset.Subset.refl _) ea)
  have size := k.base_same
  obtain ⟨A,hA⟩ := card_eq_one.mp one
  obtain ⟨B,hB⟩ := card_eq_one.mp (k.card.symm.trans one)
  have h := k.all_gen
  rw [hA,hB,sum_singleton,sum_singleton] at h
  have same := gen_eq k.size k.equal
  rw [k.p.lone hA,k.q.lone hB,u,h] at same
  have b := (natDegree_sub_le _ _).trans (max_le k.p.base_short k.q.base_short)
  rw [u,sub_sub_sub_cancel_right] at b
  have g := k.p.pos
  have a : A∈big s d m := hA.symm ▸ mem_singleton_self A
  have v := single_recover (F (base s d m) d-1) (F A d-1)
    (F (base t r m) r-1) (F B r-1) lt
    (by rw [Polynomial.map_sub,Polynomial.map_one,F_spec,size])
    (by rw [Polynomial.map_sub,Polynomial.map_one,F_spec,(mem_big.mp a).2.2])
    (by rw [sub_sub_sub_cancel_right];omega) (add_left_cancel same)
  exact k.resting (Finset.Subset.refl _) (Finset.Subset.refl _) lt.le (sub_left_inj.mp v.1)
theorem Plot.sum_one (p : Plot s W d m) :
    uSum s W d m 1=(big s d m).card*(gen (base s d m) W-F (base s d m) d)+
      (F (base s d m) d-1)*(∑ A ∈ big s d m,F A d)+(∑ A ∈ big s d m,gen A W) := by
  rw [uSum_single,sum_congr rfl (fun A h => p.keep_one h)]
  simp only [singleModel,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  ring
theorem EvenEnds.finish (k : EvenEnds s W d t V r m l)
    (base_eq : F (base s d m) d=F (base t r m) r)
    (observed : gen (base s d m) W=gen (base t r m) V)
    (sum : (∑ A ∈ big s d m,F A d)=∑ A ∈ big t r m,F A r) : F s d=F t r := by
  have h := gen_eq k.size k.equal
  rw [k.p.full_gen,k.q.full_gen,base_eq,observed,sum,k.all_gen] at h
  exact add_left_cancel (sub_left_inj.mp (add_right_cancel h))
theorem UniformEnds.positive_base (k : UniformEnds s W d t V r m l a)
    (pos : 0<(base s d m).card) : F s d=F t r := by
  by_cases one : (big s d m).card=1
  · exact k.lone one
  have many : 2≤(big s d m).card := by have := card_pos.mpr k.p.seen;omega
  have y : PairDeck s W d t V r m := ⟨k.toComparison,k.card,many,pos,
    k.bundle_eq (by omega) (by omega),k.bundle_eq many (by omega)⟩
  have e := gen_eq k.base_same y.base_law
  have z := y.base_poly.1
  apply k.finish z e
  have h := equal_sum k.p.toPlot k.q.toPlot k.base_same y.one
  rw [k.p.sum_one,k.q.sum_one,k.all_gen,k.card,e,← z] at h
  exact mul_left_cancel₀ (base_nz pos) (add_left_cancel (add_right_cancel h))
end
end
section
variable {a b : ℕ}
section
-- WholePair
theorem Comparison.weighted_arm (k : Comparison s W d t V r m) :
    (∑ A ∈ big s d m,(d A:P)*gen A W)=∑ A ∈ big t r m,(r A:P)*gen A V := by
  apply probes
  intro f
  have z := k.p.arm k.p.pos k.p.many (fun _ => 1) (genTest m f)
  rw [k.size,k.equal,k.q.arm k.q.pos k.q.many] at z
  simp only [mul_one] at z
  rw [map_sum,map_sum]
  refine Eq.trans ?_ (z.symm.trans ?_)
  · refine sum_congr rfl fun A hA => ?_
    rw [probe_smul,← gen_obs,(mem_big.mp hA).2.2]
  · refine sum_congr rfl fun A hA => ?_
    rw [probe_smul,← gen_obs,(mem_big.mp hA).2.2]
theorem Comparison.one_mark (k : Comparison s W d t V r m)
    (x : TopPair s d m A B) (y : TopPair t r m A' B')
    (ne : whole W d A≠whole W d B)
    (a : whole W d A=whole V r A') (b : whole W d B=whole V r B') :
    d A=r A' ∧ nu (s\A) W=nu (t\A') V := by
  have nx : ends s W d m (whole W d A)={A} := x.filt (whole W d) ne
  have ny : ends t V r m (whole W d A)={A'} := by
    rw [a];exact y.filt (whole V r) (by rw [← a,← b];exact ne)
  have h (g : Record → ℝ) : (d A:ℝ)*nu (s\A) W g=(r A':ℝ)*nu (t\A') V g := by
    have j := k.p.by_end k.p.pos k.p.many (whole W d A) g
    rw [k.size,k.equal,k.q.by_end k.q.pos k.q.many,nx,ny,sum_singleton,sum_singleton] at j
    exact j.symm
  have c := h (fun _ => 1)
  rw [nu_mass,nu_mass,mul_one,mul_one] at c
  exact ⟨Nat.cast_injective (R:=ℝ) c,fixed_law (by exact_mod_cast (mem_big.mp x.fst).2.1) h⟩
theorem TopPair.bundle_one (x : TopPair s d m A B) (W : Lengths α) (g : Record → ℝ) :
    bundle s W d m 1 g=nu (s\B) W g+nu (s\A) W g := by
  rw [bundle_single,x.tops,sum_pair x.ne,x.rev.without,x.without]
theorem TopPair.bundle_two (x : TopPair s d m A B) (W : Lengths α) :
    bundle s W d m 2=nu s W := by
  have h := bundle_full s W d m
  rw [x.card] at h
  exact h
theorem TopPair.shifted_pair (x : TopPair s d m A B) :
    pairsPoly s d m=(F A d-1)*(F B d-1) := by
  have c : (big s d m).powersetCard 2={big s d m} := by rw [← x.card,powersetCard_self]
  rw [pairsPoly,c,sum_singleton,shifted,x.tops,prod_pair x.ne]
theorem Comparison.named_deck (k : Comparison s W d t V r m)
    (x : TopPair s d m A B) (y : TopPair t r m A' B')
    (g : nu (s\A) W=nu (t\A') V) (h : nu (s\B) W=nu (t\B') V) :
    PairDeck s W d t V r m := by
  refine ⟨k,x.card.trans y.card.symm,x.card.ge,?_,?_,?_⟩
  · have := x.size k.p.toPlot;have := k.p.many;omega
  · funext f
    rw [x.bundle_one,y.bundle_one,g,h]
  · rw [x.bundle_two,y.bundle_two,k.equal]
theorem weighted_total {U V U' V' : P}
    (pos : 0< m) (pa : 0< a) (pb : 0< b)
    (q : U'.map constantCoeff=X^m) (r : V.map constantCoeff=X^m)
    (mul : (U-1)*(V-1)=(U'-1)*(V'-1))
    (sum : (a:P)*U+(b:P)*V=(a:P)*U'+(b:P)*V') :
    U*V=U'*V' := by
  have z : U+V=U'+V' := by
    by_cases e : a=b
    · rw [← e,← mul_add,← mul_add] at sum
      exact mul_left_cancel₀ (by exact_mod_cast pa.ne' : (a:P)≠0) sum
    have l : (b:P)*(V-1)-(a:P)*(U'-1)≠0 := by
      intro h
      have w := congrArg (fun J : P => J.map constantCoeff) (sub_eq_zero.mp h)
      simp only [Polynomial.map_mul,Polynomial.map_natCast,Polynomial.map_sub,
        Polynomial.map_one,r,q] at w
      exact e ((Nat.cast_injective (R:=K) (mul_right_cancel₀ (GlobalSingle.nonzero _ pos) w)).symm)
    have t : (U-U')*((b:P)*(V-1)-(a:P)*(U'-1))=0 := by
      linear_combination (b:P)*mul - (U'-1)*sum
    have j := sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right l)
    rw [j] at sum
    rw [j,mul_left_cancel₀ (by exact_mod_cast pb.ne' : (b:P)≠0) (add_left_cancel sum)]
  linear_combination mul+z
end
section
-- ClassCount
theorem Plot.whole_sum (p : Plot s W d m) (sub : I ⊆ big s d m) :
    massRoot (gather I) d=∑ A ∈ I,whole W d A := by
  induction I using Finset.induction_on with
  | empty => simp [massRoot,gather,root_empty]
  | @insert A I n ih =>
    have k : I ⊆ big s d m := (subset_insert A I).trans sub
    have g := p.grove.peel (sub.trans p.to_arms) n
    have z := g.add p.lay.empty (Finset.Subset.refl _) (Finset.Subset.refl _)
    rw [show gather (insert A I)=A∪gather I from biUnion_insert,sum_insert n]
    change massRoot (A∪gather I) d=massRoot A d+massRoot (gather I) d at z
    rw [z,ih k,p.top_mass (sub (mem_insert_self _ _))]
omit [DecidableEq α] in
theorem ends_dis (a b : ℕ) (n : a≠b) (s : Finset α) (W d : Lengths α) (m : ℕ) :
    Disjoint (ends s W d m a) (ends s W d m b) := by
  exact disjoint_left.mpr fun _ l r => n ((mem_filter.mp l).2.symm.trans (mem_filter.mp r).2)
theorem Plot.room (p : Plot s W d m) (n : a≠b) :
    ((ends s W d m a).card+(ends s W d m b).card)*m≤ s.card := by
  rw [← card_union_of_disjoint (ends_dis a b n _ _ _ _)]
  exact p.pack (union_subset (ends_sub _ _ _ _ _) (ends_sub _ _ _ _ _))
theorem Centered.fill (p : Centered s W d m) (n : a≠b)
    (full : ((ends s W d m a).card+(ends s W d m b).card)*m=s.card) :
    W s=(ends s W d m a).card*a+(ends s W d m b).card*b := by
  have j : ends s W d m a ∪ ends s W d m b ⊆ big s d m :=
    union_subset (ends_sub _ _ _ _ _) (ends_sub _ _ _ _ _)
  have e := eq_of_subset_of_card_le (gather_sub (j.trans p.to_arms)) (by
    rw [p.picked_card j,card_union_of_disjoint (ends_dis a b n _ _ _ _),full])
  have f := p.whole_sum j
  rw [e,sum_union (ends_dis _ _ n _ _ _ _),
    sum_eq_card_nsmul (s:=ends s W d m a) (b:=a) (fun _ h => (mem_filter.mp h).2),
    sum_eq_card_nsmul (s:=ends s W d m b) (b:=b) (fun _ h => (mem_filter.mp h).2),
    smul_eq_mul,smul_eq_mul] at f
  rw [p.large (Finset.Subset.refl _) (by have := p.many;omega)]
  exact f
theorem Comparison.at_least (k : Comparison s W d t V r m)
    (a j : ℕ) (n : m+j*m< s.card) :
    j≤(ends s W d m a).card ↔ j≤(ends t V r m a).card := by
  rw [← weight_pos (ends_sub s W d m a),← weight_pos (ends_sub t V r m a),
      weight_eq (k.p.class_eq k.q.toPlot k.p.pos k.size k.equal a j n)]
theorem Comparison.visible (k : Comparison s W d t V r m) (a : ℕ) :
    0<(ends s W d m a).card ↔ 0<(ends t V r m a).card :=
  k.at_least a 1 (by rw [one_mul];exact k.p.many)
theorem Comparison.enough (k : Comparison s W d t V r m)
    (pos : 0<(ends s W d m a).card)
    (eq : (ends s W d m a).card=(ends t V r m a).card)
    (gap : m+m+(ends s W d m a).card*m≤ s.card) : F s d=F t r := by
  have i := k.p.pos
  refine k.large_exterior (ends_sub _ _ _ _ a) (ends_sub _ _ _ _ a)
    (card_pos.mp pos) eq (by omega) ?_ ?_
  · exact k.p.class_eq k.q.toPlot i k.size k.equal a _ (by omega)
  · exact k.p.class_eq k.q.toPlot i k.size k.equal a _ (by
      have := Nat.mul_le_mul_right m (Nat.sub_le (ends s W d m a).card 1)
      omega)
theorem Comparison.strict_room (k : Comparison s W d t V r m)
    (pos : 0<(ends s W d m a).card)
    (gap : m+m+(ends s W d m a).card*m< s.card) : F s d=F t r := by
  have h := k.at_least a (ends s W d m a).card (by omega)
  have j := k.at_least a ((ends s W d m a).card+1) (by rw [Nat.succ_mul];omega)
  exact k.enough pos (by omega) gap.le
theorem Comparison.count_three (k : Comparison s W d t V r m) (n : s.card=3*m)
    (ne : a≠b) (i : 0<(ends s W d m a).card) (j : 0<(ends s W d m b).card) :
    F s d=F t r := by
  have e := (k.visible a).mp i
  have f := (k.visible b).mp j
  have l := Nat.le_of_mul_le_mul_right ((k.p.room ne).trans_eq n) k.p.pos
  have g := Nat.le_of_mul_le_mul_right ((k.q.room ne).trans_eq (k.size.symm.trans n)) k.p.pos
  by_cases v : (ends s W d m a).card=1 ∧ (ends t V r m a).card=1
  · exact k.enough i (by omega) (by rw [v.1,one_mul];omega)
  by_cases w : (ends s W d m b).card=1 ∧ (ends t V r m b).card=1
  · exact k.enough j (by omega) (by rw [w.1,one_mul];omega)
  have c := k.p.fill ne (by rw [show (ends s W d m a).card+(ends s W d m b).card=3 by omega,n])
  have h := k.q.fill ne (by rw [show (ends t V r m a).card+(ends t V r m b).card=3 by omega,
    ← n,k.size])
  have z := total_observed k.size k.equal
  rw [c,h] at z
  rcases (show ((ends s W d m a).card=1 ∧ (ends s W d m b).card=2 ∧
      (ends t V r m a).card=2 ∧ (ends t V r m b).card=1) ∨
    ((ends s W d m a).card=2 ∧ (ends s W d m b).card=1 ∧
      (ends t V r m a).card=1 ∧ (ends t V r m b).card=2) by omega) with
      ⟨aa,bb,cc,dd⟩|⟨aa,bb,cc,dd⟩ <;> rw [aa,bb,cc,dd] at z <;> omega
theorem Comparison.two_values (k : Comparison s W d t V r m) (n : 3*m≤ s.card)
    (ne : a≠b) (i : 0<(ends s W d m a).card) (j : 0<(ends s W d m b).card) :
    F s d=F t r := by
  rcases n.eq_or_lt with w|w
  · exact k.count_three w.symm ne i j
  have h := k.p.room ne
  rw [add_mul] at h
  by_cases g : m+m+(ends s W d m a).card*m< s.card
  · exact k.strict_room i g
  by_cases l : m+m+(ends s W d m b).card*m< s.card
  · exact k.strict_room j l
  have v : 2≤(ends s W d m a).card := by
    by_contra z;rw [show (ends s W d m a).card=1 by omega,one_mul] at g;omega
  have y : 2≤(ends s W d m b).card := by
    by_contra z;rw [show (ends s W d m b).card=1 by omega,one_mul] at l;omega
  have c := Nat.mul_le_mul_right m v
  have d' := Nat.mul_le_mul_right m y
  have sz : s.card=4*m := by omega
  have o := Nat.le_of_mul_le_mul_right ((k.p.room ne).trans_eq sz) k.p.pos
  have p := Nat.le_of_mul_le_mul_right ((k.q.room ne).trans_eq (k.size.symm.trans sz)) k.p.pos
  have A := (k.at_least a 2 (by omega)).mp v
  have B := (k.at_least b 2 (by omega)).mp y
  exact k.enough i (by omega) (by rw [show (ends s W d m a).card=2 by omega];omega)
end
section
-- Reduction
theorem Comparison.missing (k : Comparison s W d t V r m)
    (x : A ∈ big s d m) (y : A' ∈ big t r m)
    (h : nu (s\A) W=nu (t\A') V) : gen (s\A) W=gen (t\A') V := by
  apply gen_eq _ h
  rw [card_sdiff_of_subset (mem_big.mp x).1,card_sdiff_of_subset (mem_big.mp y).1,
    (mem_big.mp x).2.2,(mem_big.mp y).2.2,k.size]
theorem Comparison.close_marks (k : Comparison s W d t V r m)
    (x : TopPair s d m A B) (y : TopPair t r m A' B')
    (ne : whole W d A≠whole W d B)
    (a : whole W d A=whole V r A') (b : whole W d B=whole V r B') : F s d=F t r := by
  obtain ⟨da,ha⟩ := k.one_mark x y ne a b
  obtain ⟨db,hb⟩ := k.one_mark x.rev y.rev ne.symm b a
  have v := k.named_deck x y ha hb
  obtain ⟨base_eq,mul⟩ := v.base_poly
  rw [x.shifted_pair,y.shifted_pair] at mul
  have e := gen_eq v.same_size v.base_law
  have ja := k.missing x.fst y.fst ha
  have jb := k.missing x.snd y.snd hb
  rw [x.retained k.p.toPlot,y.retained k.q.toPlot,e,← base_eq,singleModel,singleModel] at ja
  rw [x.rev.retained k.p.toPlot,y.rev.retained k.q.toPlot,e,← base_eq,singleModel,singleModel] at jb
  have m0 := k.weighted_arm
  rw [x.tops,y.tops,sum_pair x.ne,sum_pair y.ne,← da,← db] at m0
  have c : (d A:P)*F A d+(d B:P)*F B d=(d A:P)*F A' r+(d B:P)*F B' r := by
    apply mul_left_cancel₀ (base_nz v.present)
    linear_combination (d A:P)*jb+(d B:P)*ja-m0
  have p := weighted_total k.p.pos (mem_big.mp x.fst).2.1 (mem_big.mp x.snd).2.1
    (by rw [F_spec,(mem_big.mp y.fst).2.2]) (by rw [F_spec,(mem_big.mp x.snd).2.2]) mul c
  rw [k.p.full_factor,k.q.full_factor,base_eq,x.tops,y.tops,prod_pair x.ne,prod_pair y.ne,p]
theorem Comparison.different_ends (k : Comparison s W d t V r m)
    (ne : a≠b) (i : 0<(ends s W d m a).card) (j : 0<(ends s W d m b).card) :
    F s d=F t r := by
  by_cases n : 3*m≤ s.card
  · exact k.two_values n ne i j
  have same := k.size
  obtain ⟨A',hA'⟩ := card_pos.mp ((k.visible a).mp i)
  obtain ⟨B',hB'⟩ := card_pos.mp ((k.visible b).mp j)
  obtain ⟨A,hA⟩ := card_pos.mp i
  obtain ⟨B,hB⟩ := card_pos.mp j
  obtain ⟨x,e⟩ := mem_filter.mp hA
  obtain ⟨y,f⟩ := mem_filter.mp hB
  obtain ⟨x',e'⟩ := mem_filter.mp hA'
  obtain ⟨y',f'⟩ := mem_filter.mp hB'
  have h : whole W d A≠whole W d B := by rw [e,f];exact ne
  have h' : whole V r A'≠whole V r B' := by rw [e',f'];exact ne
  exact k.close_marks (k.p.pair (by omega) x y (fun z => h (congrArg (whole W d) z)))
    (k.q.pair (by omega) x' y' (fun z => h' (congrArg (whole V r) z))) h
    (e.trans e'.symm) (f.trans f'.symm)
theorem Comparison.reduce (k : Comparison s W d t V r m) (ne : F s d≠F t r) :
    ∃ l a,UniformEnds s W d t V r m l a ∧ base s d m=∅ := by
  obtain ⟨A,hA⟩ := k.p.seen
  have i : 0<(ends s W d m (whole W d A)).card := card_pos.mpr ⟨A,mem_filter.mpr ⟨hA,rfl⟩⟩
  have q : EvenEnds s W d t V r m (whole W d A) := by
    refine ⟨k,?_,?_⟩
    · intro C hc
      by_contra h
      exact ne (k.different_ends h (card_pos.mpr ⟨C,mem_filter.mpr ⟨hc,rfl⟩⟩) i)
    · intro C hc
      by_contra h
      exact ne (k.different_ends h ((k.visible _).mpr
        (card_pos.mpr ⟨C,mem_filter.mpr ⟨hc,rfl⟩⟩)) i)
  have j : (byStem s d m (d A)).Nonempty := ⟨A,mem_filter.mpr ⟨hA,rfl⟩⟩
  have u : UniformEnds s W d t V r m (whole W d A) (d A) := by
    refine ⟨q,?_,?_⟩
    · intro C hc
      by_contra h
      exact ne (q.distinct_stems h ⟨C,mem_filter.mpr ⟨hc,rfl⟩⟩ j)
    · intro C hc
      by_contra h
      have g : (byStem s d m (r C)).Nonempty := by
        rw [← card_pos,q.freq]
        exact card_pos.mpr ⟨C,mem_filter.mpr ⟨hc,rfl⟩⟩
      exact ne (q.distinct_stems h g j)
  refine ⟨_,_,u,not_nonempty_iff_eq_empty.mp ?_⟩
  exact fun h => ne (u.positive_base (card_pos.mpr h))
end
end
section
variable {M l a b : ℕ} {i : α}
section
-- DepthBound
def Ceiling (s : Finset α) (d : Lengths α) (M : ℕ) :=
  ∀ i ∈ s,root s d {i}≤ M
theorem root_step_le (s : Finset α) (d : Lengths α) (i : α) (A : Finset α) :
    root s d (insert i A)≤ root s d {i}+root s d A := by
  rw [root,root,root,← sum_add_distrib]
  refine sum_le_sum fun B _ => ?_
  simp only [disjoint_insert_left,disjoint_singleton_left]
  split_ifs <;> first | omega | tauto
theorem root_step_lt (e : B ∈ cuts s d) (ib : i ∈ B) (hit : ¬Disjoint A B) :
    root s d (insert i A)< root s d {i}+root s d A := by
  rw [root,root,root,← sum_add_distrib]
  refine sum_lt_sum ?_ ⟨B,e,?_⟩
  · intro T _
    simp only [disjoint_insert_left,disjoint_singleton_left]
    split_ifs <;> first | omega | tauto
  · have := (mem_cuts.mp e).2
    simp [disjoint_insert_left,ib,hit,this]
theorem Ceiling.bound (p : Ceiling s d M) (x : A ⊆ s) :
    root s d A≤ A.card*M := by
  induction A using Finset.induction_on with
  | empty => simp [root_empty]
  | @insert i A h ih =>
    rw [card_insert_of_notMem h,Nat.succ_mul,Nat.add_comm]
    exact (root_step_le _ _ _ _).trans
      (Nat.add_le_add (p i (x (mem_insert_self _ _))) (ih ((subset_insert i A).trans x)))
theorem Ceiling.below_top (p : Ceiling s d M) (b : B ∈ cuts s d)
    (sub : A ⊆ B) (k : 2≤ A.card) : root s d A< A.card*M := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0< A.card)
  have j := (mem_cuts.mp b).1
  have y : ¬Disjoint (A.erase i) B := by
    obtain ⟨w,hw⟩ := card_pos.mp (by rw [card_erase_of_mem hi];omega : 0<(A.erase i).card)
    exact not_disjoint_iff.mpr ⟨w,hw,sub (mem_of_mem_erase hw)⟩
  have x := root_step_lt b (sub hi) y
  rw [insert_erase hi] at x
  refine x.trans_le ((Nat.add_le_add (p _ (j (sub hi)))
    (p.bound ((erase_subset i A).trans (sub.trans j)))).trans_eq ?_)
  rw [Nat.add_comm,← Nat.succ_mul,card_erase_of_mem hi]
  congr 1;omega
theorem Ceiling.through (p : Ceiling s d M) (q : Layout s W d)
    (_sub : A ⊆ s) (k : 2≤ A.card) (z : root s d A=A.card*M)
    (x : A ⊆ B) (y : B ⊆ s) : W B=root s d B := by
  apply q.through y
  exact fun C hc h => (p.below_top (mem_cuts.mpr ⟨arm_sub hc,arm_pos hc⟩)
    (x.trans h) k).ne z
theorem Apart.left_root (h : Apart A B d) (e : d ∅=0) (x : C ⊆ A) :
    root (A∪B) d C=root A d C := by
  simpa only [union_empty,root_empty,add_zero] using h.add e x (empty_subset _)
theorem Apart.right_root (h : Apart A B d) (e : d ∅=0) (x : C ⊆ B) :
    root (A∪B) d C=root B d C := by
  simpa only [empty_union,root_empty,zero_add] using h.add e (empty_subset _) x
theorem Plot.root_subset (p : Plot s W d m) (sub : I ⊆ arms s d) (x : C ⊆ gather I) :
    root s d C=root (gather I) d C := by
  have h := (p.neighbors sub).left_root p.lay.empty x
  rw [rest,union_sdiff_of_subset (gather_sub sub)] at h
  exact h
theorem Plot.root_tip (p : Plot s W d m) (h : A ∈ arms s d) (x : C ⊆ A) :
    root s d C=root A d C := by
  have e := (p.grove.beside h).left_root p.lay.empty x
  rw [union_sdiff_of_subset (arm_sub h)] at e
  exact e
theorem Plot.lower (p : Plot s W d m) (h : Ceiling s d M) (sub : I ⊆ arms s d) :
    Ceiling (gather I) d M := by
  intro i hi
  rw [← p.root_subset sub (singleton_subset_iff.mpr hi)]
  exact h _ (gather_sub sub hi)
theorem Plot.lower_tip (p : Plot s W d m) (h : Ceiling s d M) (x : A ∈ big s d m) :
    Ceiling A d M := by
  intro i hi
  rw [← p.root_tip (p.to_arms x) (singleton_subset_iff.mpr hi)]
  exact h _ ((mem_big.mp x).1 hi)
end
section
-- Crown
structure Crown (s : Finset α) (W d : Lengths α) (m : ℕ) : Prop extends Plot s W d m where
  pos : 0< m
  full : base s d m=∅
structure Homogeneous (s : Finset α) (W d : Lengths α) (t : Finset β) (V r : Lengths β)
    (m l a : ℕ) : Prop extends UniformEnds s W d t V r m l a where
  emptyBase : base s d m=∅
theorem Crown.size (p : Crown s W d m) : s.card=(big s d m).card*m := by
  have c := p.base_total
  rw [p.full,card_empty,zero_add] at c
  exact c
theorem Crown.total_set (p : Crown s W d m) : gather (big s d m)=s := by
  exact eq_of_subset_of_card_le (gather_sub p.to_arms)
    ((p.size.trans (p.picked_card (Finset.Subset.refl _)).symm).le)
theorem Crown.arms_eq (p : Crown s W d m) : arms s d=big s d m := by
  have g := p.grove.subforest p.to_arms
  rw [p.total_set] at g
  exact g
theorem Crown.portion (p : Crown s W d m) (sub : I ⊆ big s d m) :
    Crown (retain s d m I) W d m :=
  ⟨p.keep_plot I,p.pos,(p.keep_base sub).trans p.full⟩
theorem Crown.retain_eq (p : Crown s W d m) (sub : I ⊆ big s d m) :
    retain s d m I=gather I := by
  have h := (p.portion sub).total_set
  rw [p.keep_big sub] at h
  exact h.symm
theorem Crown.leftover (p : Crown s W d m) (sub : J ⊆ big s d m) :
    Crown (rest s J) W d m := by
  have h := p.portion (show big s d m\J ⊆ big s d m from sdiff_subset)
  rw [retain,Finset.sdiff_sdiff_eq_self sub] at h
  exact h
theorem Crown.lower_rest (p : Crown s W d m) (h : Ceiling s d M) (sub : J ⊆ big s d m) :
    Ceiling (rest s J) d M := by
  rw [p.remainder (sub.trans p.to_arms)]
  exact p.lower h sdiff_subset
theorem Crown.below (p : Crown s W d m) (h : Ceiling s d M) (sub : I ⊆ big s d m) :
    Ceiling (retain s d m I) d M := by
  rw [p.retain_eq sub];exact p.lower h (sub.trans p.to_arms)
theorem Crown.ordinary (p : Crown s W d m) :
    gen s W=F s d-(∑ A ∈ big s d m,F A d)+(∑ A ∈ big s d m,gen A W) := by
  have h := p.full_gen
  rw [p.full] at h
  simpa [F,gen,p.lay.zero,root_empty] using h
theorem Crown.product (p : Crown s W d m) :
    F s d=∏ A ∈ big s d m,F A d := by
  rw [p.full_factor,p.full,F_empty,one_mul]
theorem Homogeneous.x (k : Homogeneous s W d t V r m l a) : Crown s W d m :=
  ⟨k.p.toPlot,k.p.pos,k.emptyBase⟩
theorem Homogeneous.y (k : Homogeneous s W d t V r m l a) : Crown t V r m := by
  refine ⟨k.q.toPlot,k.q.pos,card_eq_zero.mp ?_⟩
  rw [← k.base_same,k.emptyBase,card_empty]
theorem Homogeneous.three (k : Homogeneous s W d t V r m l a) :
    3≤(big s d m).card := by
  have e := k.p.many
  rw [k.x.size,← two_mul] at e
  exact Nat.lt_of_mul_lt_mul_right e
theorem Homogeneous.turn (k : Homogeneous s W d t V r m l a) :
    Homogeneous t V r s W d m l a := ⟨⟨k.toEvenEnds.flip,k.right_flat,k.left_flat⟩,k.y.full⟩
theorem Homogeneous.by_sum (k : Homogeneous s W d t V r m l a)
    (h : (∑ A ∈ big s d m,F A d)=∑ A ∈ big t r m,F A r) :
    F s d=F t r := by
  have e := gen_eq k.size k.equal
  rw [k.x.ordinary,k.y.ordinary,k.all_gen,h] at e
  exact sub_left_inj.mp (add_right_cancel e)
end
section
-- Alternating
omit [DecidableEq α] in
theorem alternating_zero {R : Type} [CommRing R] (s : Finset α) (h : s.Nonempty) :
    (∑ A ∈ s.powerset,(-1:R)^A.card)=0 := by
  classical
  have k := Finset.prod_add (fun _ : α => (-1:R)) (fun _ => 1) s
  simpa [zero_pow (card_pos.mpr h).ne'] using k.symm
theorem forget_one {R : Type} [CommRing R] (s : Finset α) (le : 2≤ s.card) (f : α → R) :
    (∑ A ∈ s.powerset,(-1:R)^A.card*∑ i ∈ s\A,f i)=0 := by
  have k := fun j => reorder_erase s s j (fun i A => (-1:R)^A.card*f i)
  rw [← UniformOrders.collect]
  simp only [mul_sum]
  simp_rw [← k]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have e : (s.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi];omega)
  have m (j : ℕ) (hj : (s.erase i).card< j) : (s.erase i).powersetCard j=∅ :=
    powersetCard_eq_empty.mpr hj
  rw [sum_range_succ,m s.card (by rw [card_erase_of_mem hi];omega),sum_empty,add_zero]
  have n : s.card=(s.erase i).card+1 := by rw [card_erase_of_mem hi];omega
  conv => lhs;arg 1;rw [n]
  rw [UniformOrders.collect,← sum_mul,alternating_zero _ e,zero_mul]
theorem shifted_expand (d : Lengths α) (I : Finset (Finset α)) :
    shifted d I=∑ J ∈ I.powerset,(-1:P)^J.card*∏ A ∈ I\J,F A d := by
  have e := Finset.prod_add (fun _ => (-1:P)) (fun A => F A d) I
  simp only [prod_const,neg_add_eq_sub] at e
  exact e
def removalSum (s : Finset α) (W d : Lengths α) (m j : ℕ) :=
  ∑ J ∈ (big s d m).powersetCard j,gen (rest s J) W
theorem Crown.alternating (p : Crown s W d m) (le : 2≤(big s d m).card) :
    shifted d (big s d m)=∑ j ∈ range ((big s d m).card+1),(-1:P)^j*removalSum s W d m j := by
  rw [shifted_expand]
  have e (J : Finset (Finset α)) (sub : J ⊆ big s d m) :
      (∏ A ∈ big s d m\J,F A d)=gen (rest s J) W+∑ A ∈ big s d m\J,correction A W d := by
    have g := p.leftover sub
    have h := g.lay.aggregate
    rw [g.arms_eq,p.remaining sub,g.product,p.remaining sub] at h
    exact h
  rw [sum_congr rfl (fun J h => congrArg ((-1:P)^J.card * ·) (e J (mem_powerset.mp h)))]
  simp only [mul_add,sum_add_distrib]
  rw [forget_one _ le,add_zero,← UniformOrders.collect]
  refine sum_congr rfl fun j _ => ?_
  rw [removalSum,mul_sum]
  exact sum_congr rfl fun J h => by rw [(mem_powersetCard.mp h).2]
end
section
-- Survivors
def oneMass (k a : ℕ) : ℝ := if k=2 then (a:ℝ)+a else a
theorem Crown.opp (p : Crown s W d m) (x : TopPair s d m A B) : s\A=B := by
  rw [x.without,p.retain_eq (singleton_subset_iff.mpr x.snd)]
  simp [gather]
theorem Crown.one_cut_total (p : Crown s W d m) (z : Flat s d m a)
    (eq : (big s d m).card=k) (le : 2≤ k) (g : Record → ℝ) :
    nu s W (cutTest (k*m) m (fun _ => g))=
      oneMass k a*∑ A ∈ big s d m,nu A W g := by
  have c := p.size
  rw [eq] at c
  have l := Nat.mul_le_mul_right m le
  have y := p.pos
  by_cases h : k=2
  · obtain ⟨A,B,nx,w⟩ := card_eq_two.mp (eq.trans h)
    have x : TopPair s d m A B := ⟨nx,w⟩
    rw [h,two_mul] at c
    rw [oneMass,if_pos h,h,two_mul,p.both_sides y y c,mix_as_sum,w,
      sum_pair nx,sum_pair nx,sum_pair nx,p.opp x,p.opp x.rev,z _ x.fst,z _ x.snd]
    ring
  · have n : 3*m≤ k*m := Nat.mul_le_mul_right _ (by omega)
    have e : big s d (s.card-m)=∅ := by
      apply eq_empty_of_forall_notMem
      intro T ht
      obtain ⟨u,v,w⟩ := mem_big.mp ht
      have := p.width u v;omega
    rw [oneMass,if_neg h,show k*m=m+(s.card-m) by omega,
      p.both_sides y (by omega) (by omega),mix_as_sum,e,sum_empty,add_zero,mul_sum]
    exact sum_congr rfl fun A ha => by rw [z _ ha]
theorem Crown.pure_survivor (p : Crown s W d m) (h : (big s d m).Nonempty) :
    removalSum s W d m ((big s d m).card-1)=∑ A ∈ big s d m,gen A W := by
  · rw [removalSum,complements _ _ (card_pos.mpr h),powersetCard_one,sum_map]
    refine sum_congr rfl fun A hA => ?_
    change gen (retain s d m {A}) W=gen A W
    rw [p.retain_eq (singleton_subset_iff.mpr hA)]
    simp [gather]
theorem Crown.no_survivor (p : Crown s W d m) :
    removalSum s W d m (big s d m).card=1 := by
  rw [removalSum,powersetCard_self,sum_singleton,show rest s (big s d m)=∅ from p.full]
  simp [gen,p.lay.zero,term]
theorem Flat.named_sum (z : Flat s d m a) (W : Lengths α) (j : ℕ) :
    ordinaryAt s W d (big s d m) j=((a^j:ℕ):P)*removalSum s W d m j := by
  rw [ordinaryAt,removalSum,mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨x,w⟩ := mem_powersetCard.mp hJ
  rw [uniform_cost (fun C hC => z C (x hC) : ∀ C ∈ J,d C=a),w]
end
section
-- ShiftedTest
def survivorsTest (k m a j : ℕ) (f : Probe) : Record → ℝ :=
  if j=k then (fun _ => f 1)
  else if j+1=k then (oneMass k a)⁻¹ • cutTest (k*m) m (fun _ => genTest m f)
  else ((j.factorial:ℝ)*(a^j:ℕ))⁻¹ •
    iterateOp (k*m) m (removeOp m) j (genTest (k*m-j*m) f)
theorem Crown.interior_sum (p : Crown s W d m) (z : Flat s d m a)
    (eq : (big s d m).card=k) (_le : 2≤ k) (lt : j+1< k) (f : Probe) :
    nu s W (iterateOp (k*m) m (removeOp m) j (genTest (k*m-j*m) f))=
      ((j.factorial:ℝ)*(a^j:ℕ))*f (removalSum s W d m j) := by
  have c := p.size
  rw [eq] at c
  have u : m+j*m< s.card := by
    rw [c,add_comm,← Nat.succ_mul]
    exact Nat.mul_lt_mul_of_pos_right lt p.pos
  rw [← c,p.iterate (Finset.Subset.refl _) (p.steps p.pos) j u,
    p.toPlot.ordinary (Finset.Subset.refl _),z.named_sum,probe_smul,mul_assoc]
theorem Crown.observe_sum (p : Crown s W d m) (z : Flat s d m a)
    (eq : (big s d m).card=k) (le : 2≤ k) (lt : j≤ k) (f : Probe) :
    nu s W (survivorsTest k m a j f)=f (removalSum s W d m j) := by
  have ne := card_pos.mp (by omega : 0<(big s d m).card)
  have pos := z.mass ne
  rw [survivorsTest]
  split
  · next h =>
      rw [h,← eq,p.no_survivor,nu_const]
  · split
    · next h =>
        have n : oneMass k a≠0 := by
          unfold oneMass
          split <;> positivity
        have x := p.one_cut_total z eq le (genTest m f)
        have t : j=(big s d m).card-1 := by omega
        rw [t,p.pure_survivor ne,map_sum]
        change asLinear s W ((oneMass k a)⁻¹ • _)=_
        rw [map_smul]
        change (oneMass k a)⁻¹*nu s W _=_
        rw [x,inv_mul_cancel_left₀ n]
        exact sum_congr rfl fun C hC => by rw [← gen_obs,(mem_big.mp hC).2.2]
    · have n : (j.factorial:ℝ)*(a^j:ℕ)≠0 :=
        mul_ne_zero (fact_ne _) (by exact_mod_cast (pow_ne_zero j pos.ne'))
      change asLinear s W ((((j.factorial:ℝ)*(a^j:ℕ))⁻¹) • _)=_
      rw [map_smul]
      change ((j.factorial:ℝ)*(a^j:ℕ))⁻¹*nu s W _=_
      rw [p.interior_sum z eq le (by omega : j+1< k),inv_mul_cancel_left₀ n]
def shiftedTest (k m a : ℕ) (f : Probe) : Record → ℝ :=
  ∑ j ∈ range (k+1),(-1:ℝ)^j • survivorsTest k m a j f
theorem neg_probe (f : Probe) (A : P) (j : ℕ) : f ((-1:P)^j*A)=(-1:ℝ)^j*f A := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    have u : (-1:P)*((-1:P)^j*A)=-((-1:P)^j*A) := by ring
    rw [u,map_neg,ih]
    ring
theorem Crown.observe_shift (p : Crown s W d m) (z : Flat s d m a)
    (eq : (big s d m).card=k) (le : 2≤ k) (f : Probe) :
    nu s W (shiftedTest k m a f)=f (shifted d (big s d m)) := by
  rw [p.alternating (by omega),eq,map_sum]
  change asLinear s W (∑ j ∈ range (k+1),(-1:ℝ)^j • survivorsTest k m a j f)=_
  rw [map_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [neg_probe,map_smul]
  exact congrArg ((-1:ℝ)^j * ·) (p.observe_sum z eq le (Nat.le_of_lt_succ (mem_range.mp hj)) f)
end
section
-- Seeds
def extensions (s : Finset α) (W : Lengths α) (A : Finset α) :=
  gen (s\A) (fun B => W (A∪B))
def anchors (s : Finset α) (W : Lengths α) (M j : ℕ) :=
  ∑ A ∈ s.powersetCard j,if W A=j*M then extensions s W A else 0
def rootedAnchors (s : Finset α) (d : Lengths α) (M j : ℕ) :=
  anchors s (root s d) M j
def deep (d : Lengths α) (M : ℕ) (s : Finset α) := rootedAnchors s d M 1
def seeds (s : Finset α) (d : Lengths α) (M : ℕ) : P[X] :=
  ∑ A ∈ s.powerset,if root s d A=A.card*M then
    Polynomial.C (extensions s (root s d) A)*X^A.card else 0
theorem extensions_empty (s : Finset α) (W : Lengths α) :
    extensions s W ∅=gen s W := by simp [extensions]
theorem Apart.extensions_mul (h : Apart A B d) (e : d ∅=0) (x : C ⊆ A) (y : D ⊆ B) :
    extensions (A∪B) (root (A∪B) d) (C∪D)=
      extensions A (root A d) C*extensions B (root B d) D := by
  have eq : (A∪B)\(C∪D)=(A\C)∪(B\D) := by
    ext i
    have z : i ∈ A → i ∈ B → False := fun p q => disjoint_left.mp h.1 p q
    have w := @x i
    have q := @y i
    simp only [mem_sdiff,mem_union]
    tauto
  rw [extensions,extensions,extensions,eq]
  refine gen_product (h.1.mono sdiff_subset sdiff_subset) ?_
  intro S hs T ht
  rw [union_union_union_comm,h.add e (union_subset x (hs.trans sdiff_subset))
    (union_subset y (ht.trans sdiff_subset))]
theorem Apart.seeds_mul (h : Apart A B d) (e : d ∅=0)
    (x : Ceiling A d M) (y : Ceiling B d M) :
    seeds (A∪B) d M=seeds A d M*seeds B d M := by
  rw [seeds,seeds,seeds,sum_pairs h.1,sum_mul]
  refine sum_congr rfl fun S hS => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have sA := mem_powerset.mp hS
  have tB := mem_powerset.mp hT
  have a := x.bound sA
  have b := y.bound tB
  rw [h.add e sA tB,card_union_of_disjoint (h.1.mono sA tB),add_mul,
    h.extensions_mul e sA tB,map_mul,pow_add]
  split_ifs <;> first | omega | ring
theorem seeds_coeff (s : Finset α) (d : Lengths α) (M j : ℕ) :
    (seeds s d M).coeff j=rootedAnchors s d M j := by
  rw [seeds,finsetSum_coeff,rootedAnchors,anchors,powersetCard_eq_filter,sum_filter]
  refine sum_congr rfl fun A _ => ?_
  by_cases e : A.card=j
  · subst j
    rw [if_pos rfl]
    split_ifs <;> simp
  · rw [if_neg e]
    split_ifs <;> simp [Ne.symm e]
theorem rooted_zero (s : Finset α) (d : Lengths α) (M : ℕ) :
    rootedAnchors s d M 0=F s d := by
  simp [rootedAnchors,anchors,F,root_empty,extensions_empty]
theorem rooted_many (p : Ceiling s d M) (h : 0< d s) (k : 2≤ j) :
    rootedAnchors s d M j=0 := by
  apply sum_eq_zero
  intro A hA
  obtain ⟨x,y⟩ := mem_powersetCard.mp hA
  rw [← y]
  exact if_neg (p.below_top (mem_cuts.mpr ⟨Finset.Subset.refl _,h⟩) x (by omega)).ne
theorem seed_arm (p : Ceiling s d M) (h : 0< d s) :
    seeds s d M=Polynomial.C (deep d M s)*X+Polynomial.C (F s d) := by
  ext j
  rw [seeds_coeff,coeff_add,coeff_C_mul_X,coeff_C]
  by_cases x : j=0
  · subst j;simp [rooted_zero]
  by_cases y : j=1
  · subst j;simp [deep]
  simp [x,y,rooted_many p h (by omega : 2≤ j)]
theorem Ceiling.matches (p : Ceiling s d M) (q : Layout s W d) (k : 2≤ j) :
    anchors s W M j=rootedAnchors s d M j := by
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hA
  rw [← sz]
  by_cases z : root s d A=A.card*M
  · have e {T : Finset α} (r : A ⊆ T) (t : T ⊆ s) := p.through q sub (by omega) z r t
    rw [e (Finset.Subset.refl _) sub,if_pos z,if_pos z,extensions,extensions,gen,gen]
    refine sum_congr rfl fun B hb => ?_
    rw [e subset_union_left (union_subset sub ((mem_powerset.mp hb).trans sdiff_subset))]
  · exact (if_neg ((q.gap sub).trans_lt (lt_of_le_of_ne (p.bound sub) z)).ne).trans (if_neg z).symm
end
section
open UniformOrders
section
-- FollowStart
def follow (n j w : ℕ) (f : Probe) (r : Record) :=
  ∑ k ∈ range (n-j+1), ((n-j).choose k:ℝ)*f (term (⌊r (j+k)⌋₊-w) k)
theorem follow_sum (W : Lengths α) (f : Probe) (w : ℕ) {x : List α}
    (hx : x ∈ orders A) (c : n=A.card+B.card) :
    (∑ y ∈ orders B,follow n A.card w f (trace (val W) (x++y)))=
      (B.card.factorial:ℝ)*f (gen B (fun T => W (A∪T)-w)) := by
  have k := all_subsets B (fun T => f (term (W (A∪T)-w) T.card))
  rw [gen,map_sum]
  refine Eq.trans ?_ k
  refine sum_congr rfl fun y hy => ?_
  rw [follow,show n-A.card=B.card by omega]
  refine sum_congr rfl fun j hj => ?_
  have t : trace (val W) (x++y) (A.card+j)=(W (A∪(y.take j).toFinset):ℝ) := by
    rw [← len hx,extend,(UniformOrders.mem.mp hx).2,val]
  have nd : (y.take j).Nodup := (UniformOrders.mem.mp hy).1.take
  have le : j≤ y.length := (Nat.le_of_lt_succ (mem_range.mp hj)).trans_eq (len hy).symm
  simp only [t,Nat.floor_natCast,List.toFinset_card_of_nodup nd,List.length_take,min_eq_left le]
def readStart (n j M : ℕ) (f : Probe) (r : Record) :=
  if ⌊r j⌋₊=j*M then follow n j 0 f r else 0
def startTest (n j M : ℕ) (f : Probe) (r : Record) :=
  (n.choose j:ℝ)*readStart n j M f r*1
theorem fixed_start (W : Lengths α) (f : Probe) (M : ℕ)
    (sub : A ⊆ s) (h : A.card=j) {x : List α} (hx : x ∈ orders A) :
    (∑ y ∈ orders (s\A),readStart s.card j M f (trace (val W) (x++y)))=
      ((s.card-j).factorial:ℝ)*f (if W A=j*M then extensions s W A else 0) := by
  subst j
  have c := card_sdiff_of_subset sub
  have z (y : List α) : ⌊trace (val W) (x++y) A.card⌋₊=W A := by
    rw [trace,← len hx,List.take_left,(UniformOrders.mem.mp hx).2,val,Nat.floor_natCast]
  simp only [readStart,z]
  by_cases e : W A=A.card*M
  · simp only [if_pos e]
    have k := follow_sum (B:=s\A) (n:=s.card) W f 0 hx (by have := card_le_card sub;omega)
    simpa only [c,Nat.sub_zero,extensions] using k
  · simp [e]
theorem start_obs (s : Finset α) (W : Lengths α) (M : ℕ) (le : j≤ s.card) (f : Probe) :
    nu s W (startTest s.card j M f)=f (anchors s W M j) := by
  have k := prefix_average s W le (readStart s.card j M f) (fun _ => 1)
    (fun A => f (if W A=j*M then extensions s W A else 0))
    (fun _ sub sz _ h => fixed_start _ _ _ sub sz h)
  simp only [nu_mass,mul_one] at k
  unfold startTest
  simpa only [anchors,map_sum,mul_one] using k
end
section
-- Pivot
def incSpan (A : Finset α) (W : Lengths α) : Lengths α := fun B => W (A∪B)-W A
def pivot (n j M : ℕ) (f : Probe) (r : Record) :=
  if ⌊r (j+1)⌋₊-⌊r j⌋₊=M then follow n (j+1) ⌊r j⌋₊ f r else 0
def pivotTest (m M : ℕ) (f : Probe) : Operator := fun n g r =>
  (n.choose (n-m):ℝ)*((m:ℝ)*pivot n (n-m) M f r)*g (cutRecord (n-m) r)
theorem pivot_sum (W : Lengths α) (M : ℕ) (f : Probe)
    (x : A ⊆ s) (y : B ∈ (s\A).powersetCard 1)
    {l r : List α} (hl : l ∈ orders A) (hr : r ∈ orders B) :
    (∑ q ∈ orders ((s\A)\B),pivot s.card A.card M f (trace (val W) (l++(r++q))))=
    (((s\A).card-1).factorial:ℝ)*
      f (if incSpan A W B=1*M then extensions (s\A) (incSpan A W) B else 0) := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp y
  have z : l++r ∈ orders (A∪B) := by
    have zz : (A∪B)\A=B := by
      have d0 := disjoint_sdiff_self_right.mono_right sub
      ext i
      have w : i ∈ A → i ∈ B → False := fun u v => disjoint_left.mp d0 u v
      simp only [mem_sdiff,mem_union]
      tauto
    exact concat subset_union_left hl (zz.symm ▸ hr)
  have e : (A∪B).card=A.card+1 := by
    rw [card_union_of_disjoint (disjoint_sdiff_self_right.mono_right sub),sz]
  have j := z
  have v (q : List α) : ⌊trace (val W) (l++(r++q)) A.card⌋₊=W A := by
    rw [trace,← len hl,List.take_left,(UniformOrders.mem.mp hl).2,val,Nat.floor_natCast]
  have u (q : List α) : ⌊trace (val W) (l++(r++q)) (A.card+1)⌋₊=W (A∪B) := by
    rw [trace,← List.append_assoc,← e,← len j,List.take_left,(UniformOrders.mem.mp j).2,
      val,Nat.floor_natCast]
  simp only [pivot,v,u,one_mul,incSpan]
  by_cases h : W (A∪B)-W A=M
  · simp only [if_pos h,← List.append_assoc]
    have c := card_sdiff_of_subset x
    have a := card_sdiff_of_subset sub
    have l0 := card_le_card x
    have l1 := card_le_card sub
    have k := follow_sum (B:=(s\A)\B) (n:=s.card) W f (W A) j (by omega)
    rw [e,a,sz] at k
    simpa only [extensions,incSpan,union_assoc] using k
  · simp [h]
theorem fixed_pivot (W : Lengths α) (M : ℕ) (f : Probe)
    (x : A ⊆ s) (sz : (s\A).card=m) (pos : 0< m)
    {l : List α} (hl : l ∈ orders A) :
    (∑ r ∈ orders (s\A),(m:ℝ)*pivot s.card A.card M f (trace (val W) (l++r)))=
      (m.factorial:ℝ)*f (anchors (s\A) (incSpan A W) M 1) := by
  rw [← mul_sum,split_sum _ 1 (by omega),anchors,map_sum]
  have k : (m:ℝ)*(m-1).factorial=m.factorial := by
    have h := Nat.factorial_succ (m-1)
    rw [Nat.sub_add_cancel pos] at h
    exact_mod_cast h.symm
  rw [← k,mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun B hb => ?_
  rw [sum_congr rfl (fun r hr => pivot_sum W M f x hb hl hr),sum_const,
    UniformOrders.card,(mem_powersetCard.mp hb).2,sz]
  simp
theorem pivot_obs (s : Finset α) (W : Lengths α) (M : ℕ) (f : Probe)
    (pos : 0< m) (le : m≤ s.card) (g : Record → ℝ) :
    nu s W (pivotTest m M f s.card g)=
      ∑ D ∈ s.powersetCard m,f (anchors D (incSpan (s\D) W) M 1)*nu (s\D) W g := by
  have h := prefix_average s W (j:=s.card-m) (Nat.sub_le _ _)
    (fun r => (m:ℝ)*pivot s.card (s.card-m) M f r) g
    (fun A => f (anchors (s\A) (incSpan A W) M 1)) (by
      intro A x sz l hl
      have z : (s\A).card=m := by rw [card_sdiff_of_subset x,sz];omega
      rw [show s.card-(s.card-m)=m by omega,← sz]
      exact fixed_pivot W M f x z pos hl)
  rw [complements s m le] at h
  refine h.trans (sum_congr rfl fun D hD => ?_)
  rw [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hD).1]
end
end
section
-- DeepGain
theorem anchors_congr {U : Lengths α} (z : ∀ A ⊆ s,W A=U A) :
    anchors s W M j=anchors s U M j := by
  refine sum_congr rfl fun A hA => ?_
  have x := (mem_powersetCard.mp hA).1
  rw [z A x]
  split
  · rw [extensions,extensions,gen,gen]
    exact sum_congr rfl fun B hb =>
      by rw [z _ (union_subset x ((mem_powerset.mp hb).trans sdiff_subset))]
  · rfl
theorem Plot.add_arm (p : Plot s W d m) (n : m+m< s.card) (x : A ∈ big s d m)
    (h : B ⊆ A) : incSpan (s\A) W B=root A d B := by
  have a := (mem_big.mp x).1
  have c : m<(s\A).card := by rw [card_sdiff_of_subset a,(mem_big.mp x).2.2];omega
  have v := p.grove.beside (p.to_arms x)
  have w := v.add p.lay.empty h (Finset.Subset.refl _)
  have y := v.right_root p.lay.empty (Finset.Subset.refl _)
  rw [union_sdiff_of_subset a] at w y
  rw [incSpan,p.large (union_subset sdiff_subset (h.trans a))
    (c.trans_le (card_le_card subset_union_left)),p.large sdiff_subset c,union_comm,w,y,
    Nat.add_sub_cancel]
theorem Crown.off_gain (p : Crown s W d m) (n : m+m< s.card) (h : Ceiling s d M)
    (x : A ∈ s.powersetCard m) (off : A ∉ big s d m) (hi : i ∈ A) :
    incSpan (s\A) W {i}< M := by
  obtain ⟨a,c⟩ := mem_powersetCard.mp x
  obtain ⟨B,hb,z⟩ := p.grove.cover (a hi)
  have hit : ¬Disjoint (s\A) B := by
    intro dis
    rw [p.arms_eq] at hb
    have k : B ⊆ A := by
      intro j hj
      by_contra l
      exact disjoint_left.mp dis (mem_sdiff.mpr ⟨(mem_big.mp hb).1 hj,l⟩) hj
    have e := eq_of_subset_of_card_le k (c.le.trans_eq (mem_big.mp hb).2.2.symm)
    exact off (e ▸ hb)
  have b : B ∈ cuts s d := mem_cuts.mpr ⟨arm_sub hb,arm_pos hb⟩
  have t := root_step_lt b z hit
  have g := h _ (a hi)
  have y : m<(s\A).card := by rw [card_sdiff_of_subset a,c];omega
  rw [incSpan,p.large (union_subset sdiff_subset (singleton_subset_iff.mpr (a hi)))
    (y.trans_le (card_le_card subset_union_left)),p.large sdiff_subset y,union_comm,singleton_union]
  have f := root_mono s d (subset_insert i (s\A))
  omega
theorem Crown.gain_pivot (p : Crown s W d m) (n : m+m< s.card) (h : Ceiling s d M)
    (f : Probe) (g : Record → ℝ) :
    nu s W (pivotTest m M f s.card g)=
      ∑ A ∈ big s d m,f (deep d M A)*nu (s\A) W g := by
  rw [pivot_obs _ _ _ _ p.pos (by omega)]
  trans ∑ A ∈ big s d m,f (anchors A (incSpan (s\A) W) M 1)*nu (s\A) W g
  · symm
    refine sum_subset (fun A ha => mem_powersetCard.mpr
      ⟨(mem_big.mp ha).1,(mem_big.mp ha).2.2⟩) ?_
    intro A ha off
    have w : anchors A (incSpan (s\A) W) M 1=0 := by
      rw [anchors,powersetCard_one,sum_map]
      refine sum_eq_zero fun i hi => ?_
      exact if_neg (by rw [one_mul];exact (p.off_gain n h ha off hi).ne)
    rw [w,map_zero,zero_mul]
  · refine sum_congr rfl fun A ha => ?_
    rw [anchors_congr (fun B hB => p.add_arm n ha hB)]
    rfl
theorem Crown.mark_steps (p : Crown s W d m) (h : Ceiling s d M) (f : Probe) :
    Steps s W m (big s d m) (fun A => f (deep d M A)) (pivotTest m M f) := by
  intro J sub n g
  rw [(p.leftover sub).gain_pivot n (p.lower_rest h sub),p.remaining sub]
end
section
-- DeepProducts
theorem extensions_one (s : Finset α) (W : Lengths α) (A : Finset α) :
    (extensions s W A).eval 1=((1+X)^W A:K) := by
  rw [extensions,gen,eval_finsetSum,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [term,Z]
  · intro D _ n
    simp [term,zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr n))]
theorem deep_nonzero (x : i ∈ A) (h : root A d {i}=M) : deep d M A≠0 := by
  have a : ((A.powersetCard 1).filter (fun T => root A d T=M)).Nonempty :=
    ⟨{i},mem_filter.mpr ⟨mem_powersetCard.mpr ⟨singleton_subset_iff.mpr x,card_singleton _⟩,h⟩⟩
  have w : ((deep d M A).eval 1).eval 0=(((A.powersetCard 1).filter
      (fun T => root A d T=M)).card:ℚ) := by
    rw [deep,rootedAnchors,anchors,one_mul,← sum_filter,eval_finsetSum,eval_finsetSum]
    trans ∑ _ ∈ (A.powersetCard 1).filter (fun T => root A d T=M),(1:ℚ)
    · exact sum_congr rfl fun T _ => by simp [extensions_one]
    · simp
  intro e
  rw [e,eval_zero,eval_zero] at w
  exact (by exact_mod_cast (card_pos.mpr a).ne' : (((A.powersetCard 1).filter
    (fun T => root A d T=M)).card:ℚ)≠0) w.symm
theorem Crown.attained (p : Crown s W d m) (hi : i ∈ s) (h : root s d {i}=M) :
    ∃ A ∈ big s d m,deep d M A≠0 := by
  obtain ⟨A,a,x⟩ := p.grove.cover hi
  rw [p.root_tip a (singleton_subset_iff.mpr x)] at h
  exact ⟨A,p.arms_eq ▸ a,deep_nonzero x h⟩
theorem Plot.seed_factors (p : Plot s W d m) (h : Ceiling s d M)
    (sub : I ⊆ big s d m) :
    seeds (gather I) d M=∏ A ∈ I,(Polynomial.C (deep d M A)*X+Polynomial.C (F A d)) := by
  induction I using Finset.induction_on with
  | empty =>
      ext j
      rw [seeds_coeff,prod_empty]
      by_cases z : j=0
      · subst j;simp [gather,rooted_zero]
      have v : (gather (∅ : Finset (Finset α))).powersetCard j=∅ := by
        apply powersetCard_eq_empty.mpr
        simp [gather,Nat.pos_of_ne_zero z]
      rw [rootedAnchors,anchors,v,sum_empty,coeff_one,if_neg z]
  | @insert A I n ih =>
      have l := sub (mem_insert_self _ _)
      have t := (subset_insert A I).trans sub
      have x := p.lower_tip h l
      have y := p.lower h (t.trans p.to_arms)
      have w := p.grove.peel (sub.trans p.to_arms) n
      rw [show gather (insert A I)=A∪gather I from biUnion_insert,
        w.seeds_mul p.lay.empty x y,prod_insert n,seed_arm x (mem_big.mp l).2.1,ih t]
def deepProducts (d : Lengths α) (M : ℕ) (I : Finset (Finset α)) (j : ℕ) :=
  ∑ J ∈ I.powersetCard j,(∏ A ∈ J,deep d M A)*∏ A ∈ I\J,F A d
theorem Crown.products (p : Crown s W d m) (h : Ceiling s d M) (j : ℕ) :
    rootedAnchors s d M j=deepProducts d M (big s d m) j := by
  have e := p.seed_factors h (Finset.Subset.refl _)
  rw [p.total_set] at e
  rw [← seeds_coeff,e,deepProducts]
  erw [Finset.prod_add (fun A => Polynomial.C (deep d M A)*X)
    (fun A => Polynomial.C (F A d)) (big s d m),finsetSum_coeff,← sum_sizes]
  refine sum_congr rfl fun J _ => ?_
  rw [prod_mul_distrib,prod_const,← map_prod,← map_prod,coeff_mul_C,coeff_C_mul_X_pow]
  simp [eq_comm,ite_mul]
theorem Crown.read_many (p : Crown s W d m) (h : Ceiling s d M)
    (le : 2≤ j) (js : j≤ s.card) (f : Probe) :
    nu s W (startTest s.card j M f)=f (deepProducts d M (big s d m) j) := by
  rw [start_obs _ _ _ js,h.matches p.lay le,p.products h]
end
section
-- DeepComparison
structure Highest (s : Finset α) (W d : Lengths α) (t : Finset β) (V r : Lengths β)
    (m l a M : ℕ) : Prop extends Homogeneous s W d t V r m l a where
  lc : Ceiling s d M
  rc : Ceiling t r M
theorem Highest.turn (k : Highest s W d t V r m l a M) :
    Highest t V r s W d m l a M := ⟨k.toHomogeneous.turn,k.rc,k.lc⟩
def elem {R : Type} [CommSemiring R] (s : Finset α) (f : α → R) (j : ℕ) :=
  ∑ A ∈ s.powersetCard j,∏ i ∈ A,f i
theorem Crown.read_all (p : Crown s W d m) (h : Ceiling s d M)
    (le : 2≤ j) (f : Probe) :
    bundle s W d m j (startTest (j*m) j M f)=f (elem (big s d m) (deep d M) j) := by
  rw [bundle,elem,map_sum]
  refine sum_congr rfl fun I hI => ?_
  obtain ⟨sub,x⟩ := mem_powersetCard.mp hI
  have q := p.portion sub
  have z := q.size
  rw [p.keep_big sub,x] at z
  have v : j≤(retain s d m I).card := z.symm ▸ Nat.le_mul_of_pos_right j p.pos
  rw [← z,q.read_many (p.below h sub) le v,p.keep_big sub,deepProducts,← x,
    powersetCard_self,sum_singleton,Finset.sdiff_self,prod_empty,mul_one]
theorem Highest.sum_deep (k : Highest s W d t V r m l a M) :
    (∑ A ∈ big s d m,deep d M A)=∑ A ∈ big t r m,deep r M A := by
  apply probes
  intro f
  have z := k.x.gain_pivot k.p.many k.lc f (fun _ => 1)
  rw [k.size,k.equal,k.y.gain_pivot k.q.many k.rc] at z
  simpa only [map_sum,nu_mass,mul_one] using z.symm
theorem Highest.full_marks (k : Highest s W d t V r m l a M)
    (j : ℕ) (h : j≤(big s d m).card) :
    elem (big s d m) (deep d M) j=elem (big t r m) (deep r M) j := by
  by_cases z : j=0
  · simp [z,elem]
  by_cases w : j=1
  · rw [w,elem,elem,powersetCard_one,powersetCard_one,sum_map,sum_map]
    simpa only [Function.Embedding.coeFn_mk,prod_singleton] using k.sum_deep
  have le : 2≤ j := by omega
  have hm := Nat.mul_le_mul_right m le
  have c := k.p.pos
  have e := k.bundle_eq h (by omega)
  apply probes
  intro f
  rw [← k.x.read_all k.lc le,← k.y.read_all k.rc le,e]
theorem penultimate_deep {g : P} (z : I.Nonempty) (h : ∀ i ∈ I,deep d M i=g) :
    deepProducts d M I (I.card-1)=g^(I.card-1)*∑ A ∈ I,F A d := by
  rw [deepProducts,omit_one I z,mul_sum]
  refine sum_congr rfl fun A hA => ?_
  rw [sdiff_erase hA,
    prod_congr rfl (fun i hi => h i (mem_of_mem_erase hi) :
      ∀ i ∈ I.erase A,deep d M i=g),prod_const,card_erase_of_mem hA]
  simp
theorem Highest.common_mark (k : Highest s W d t V r m l a M) {g : P} (nz : g≠0)
    (x : ∀ A ∈ big s d m,deep d M A=g) (y : ∀ A ∈ big t r m,deep r M A=g) :
    F s d=F t r := by
  apply k.by_sum
  apply mul_left_cancel₀ (pow_ne_zero ((big s d m).card-1) nz)
  apply probes
  intro f
  have w := k.three
  have len : (big s d m).card-1≤ s.card := (Nat.sub_le _ _).trans
    ((Nat.le_mul_of_pos_right _ k.p.pos).trans_eq k.x.size.symm)
  have v : 2≤(big s d m).card-1 := by omega
  have h := k.x.read_many k.lc v len f
  rw [k.size,k.equal,k.y.read_many k.rc v (len.trans_eq k.size),
    penultimate_deep k.p.seen x,k.card,penultimate_deep k.q.seen y] at h
  rw [k.card]
  exact h.symm
end
section
-- MarkClasses
set_option synthInstance.maxSize 512 in
def markedFactors (s : Finset α) (f : α → P) : P[X] :=
  ∏ i ∈ s,(Polynomial.C (f i)+X)
set_option synthInstance.maxSize 512 in
theorem factors_expand (s : Finset α) (f : α → P) :
    markedFactors s f=∑ j ∈ range (s.card+1),Polynomial.C (elem s f j)*X^(s.card-j) := by
  rw [markedFactors]
  erw [Finset.prod_add (fun i => Polynomial.C (f i)) (fun _ => X) s,
    ← UniformOrders.collect]
  refine sum_congr rfl fun j hJ => ?_
  rw [elem,map_sum,sum_mul]
  refine sum_congr rfl fun J h => ?_
  obtain ⟨sub,k⟩ := mem_powersetCard.mp h
  rw [map_prod,prod_const,card_sdiff_of_subset sub,k]
set_option synthInstance.maxSize 512 in
theorem factors_count (s : Finset α) (t : Finset β) (f : α → P) (g : β → P)
    (e : markedFactors s f=markedFactors t g)
    (p : P → Prop) [DecidablePred p] :
    (s.filter (fun i => p (f i))).card=(t.filter (fun i => p (g i))).card := by
  unfold markedFactors at e
  induction s using Finset.induction_on generalizing t with
  | empty =>
      have v : t=∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        have h := congrArg (Polynomial.eval (-g j)) e
        rw [prod_empty,eval_one,eval_prod,prod_eq_zero hj
          (by rw [eval_add,eval_C,eval_X,add_neg_cancel])] at h
        exact one_ne_zero h
      simp [v]
  | @insert i s n ih =>
      rw [prod_insert n] at e
      have z : ∃ j ∈ t,g j=f i := by
        by_contra! h
        have a := congrArg (Polynomial.eval (-f i)) e
        rw [eval_mul,eval_add,eval_C,eval_X,add_neg_cancel,zero_mul,eval_prod] at a
        refine (prod_ne_zero_iff.mpr ?_) a.symm
        intro j hj
        rw [eval_add,eval_C,eval_X,← sub_eq_add_neg]
        exact sub_ne_zero.mpr (h j hj)
      obtain ⟨j,hj,mj⟩ := z
      rw [← mul_prod_erase t _ hj,mj] at e
      have k : Polynomial.C (f i)+X≠0 := by
        intro x
        have q := congrArg (fun v : P[X] => v.coeff 1) x
        simp [coeff_add] at q
      have u := ih (t.erase j) (mul_left_cancel₀ k e)
      conv => rhs;arg 1;arg 2;rw [← insert_erase hj]
      rw [filter_insert,filter_insert,mj]
      split
      · rw [card_insert_of_notMem (fun w => n (mem_filter.mp w).1),
          card_insert_of_notMem (fun w => notMem_erase _ _ (mem_filter.mp w).1),u]
      · exact u
set_option synthInstance.maxSize 512 in
theorem Highest.same_marks (k : Highest s W d t V r m l a M)
    (p : P → Prop) [DecidablePred p] :
    ((big s d m).filter fun A => p (deep d M A)).card=
      ((big t r m).filter fun A => p (deep r M A)).card := by
  apply factors_count (big s d m) (big t r m) (deep d M) (deep r M) _ p
  rw [factors_expand,factors_expand,← k.card]
  exact sum_congr rfl fun j hj => by
    rw [k.full_marks j (Nat.le_of_lt_succ (mem_range.mp hj))]
end
section
-- MarkEvaluation
abbrev Label := P →+* ℚ
theorem nonvanishing {R : Type} [CommRing R] [IsDomain R] [Infinite R]
    {f : R[X]} (h : f≠0) : ∃ y,f.eval y≠0 := by
  by_contra! q
  exact h (Polynomial.zero_of_eval_zero _ q)
theorem separate_marks (S : Finset P) :
    ∃ f : Label, Set.InjOn f (↑S) := by
  classical
  let T := (S.product S).filter fun e => e.1≠e.2
  let y : P := ∏ e ∈ T,(e.1-e.2)
  have n : y≠0 := prod_ne_zero_iff.mpr fun _ h => sub_ne_zero.mpr (mem_filter.mp h).2
  obtain ⟨r,e⟩ := nonvanishing n
  obtain ⟨w,t⟩ := nonvanishing e
  let f : Label := (evalRingHom w).comp (evalRingHom r)
  have z : f y≠0 := t
  rw [show y=∏ e ∈ T,(e.1-e.2) by rfl,map_prod] at z
  refine ⟨f,?_⟩
  intro u hu v hv h
  by_contra l
  have j : (u,v) ∈ T := mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,l⟩
  exact prod_ne_zero_iff.mp z _ j (by rw [map_sub,h,sub_self])
def labelProbe (f : Label) : Probe :=
  (Rat.castHom ℝ).toAddMonoidHom.comp f.toAddMonoidHom
def labelOp (m M a : ℕ) (f : Label) (v : ℚ) : Operator :=
  fun n g => ((v:ℝ)/(a:ℝ)) • removeOp m n g-pivotTest m M (labelProbe f) n g
def labelWeight (d : Lengths α) (M : ℕ) (f : Label) (v : ℚ) (A : Finset α) : ℝ :=
  ↑(v-f (deep d M A))
theorem Crown.signed_steps (p : Crown s W d m) (h : Ceiling s d M) (g : Flat s d m a)
    (f : Label) (v : ℚ) : Steps s W m (big s d m) (labelWeight d M f v) (labelOp m M a f v) := by
  intro J sub n w
  change asLinear (rest s J) W (((v:ℝ)/(a:ℝ)) • removeOp m (rest s J).card w-
    pivotTest m M (labelProbe f) (rest s J).card w)=_
  rw [map_sub,map_smul]
  change (v:ℝ)/(a:ℝ)*nu (rest s J) W (removeOp m (rest s J).card w)-
    nu (rest s J) W (pivotTest m M (labelProbe f) (rest s J).card w)=_
  rw [p.steps p.pos J sub n w,p.mark_steps h (labelProbe f) J sub n w,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun C hc => ?_
  have e := (mem_sdiff.mp hc).1
  have t := g C e
  have z : (a:ℝ)≠0 := by rw [← t];exact_mod_cast (mem_big.mp e).2.1.ne'
  rw [stems,t,← mul_assoc,div_mul_cancel₀ _ z,labelWeight,Rat.cast_sub,sub_mul]
  rfl
end
section
-- Smaller
theorem Crown.restore_weight (p : Crown s W d m) (g : Good s W u) (w : Flat s d m a)
    (le : m+m≤ s.card) (x : A ⊆ s) :
    d A=if A.card< m then u A else if A.card=m ∧ 0< u A then a else 0 := by
  have pm := p.pos
  by_cases ca : A.card=0
  · rw [card_eq_zero.mp ca,p.lay.empty,g.zero,card_empty,if_pos pm]
  have small : 0< A.card := Nat.pos_of_ne_zero ca
  by_cases l : A.card< m
  · rw [if_pos l,p.stable g x small (by rw [card_sdiff_of_subset x];omega)]
  rw [if_neg l]
  by_cases k : A.card=m
  · have e : Proper s A := ⟨card_pos.mp small,x,fun h => by have := card_le_card h;omega⟩
    have z := (p.lay.project g).project _ e
    by_cases v : 0< d A
    · rw [if_pos ⟨k,by omega⟩]
      exact w A (mem_big.mpr ⟨x,v,k⟩)
    · have h : d (s\A)=0 := by
        by_contra l'
        have y := p.width sdiff_subset (Nat.pos_of_ne_zero l')
        rw [card_sdiff_of_subset x] at y
        have t := mem_big.mpr
          (show s\A ⊆ s ∧ 0< d (s\A) ∧ (s\A).card=m from
            ⟨sdiff_subset,Nat.pos_of_ne_zero l',by rw [card_sdiff_of_subset x];omega⟩)
        obtain ⟨i,hi⟩ := card_pos.mp small
        obtain ⟨B,hb,xB⟩ := p.grove.cover (x hi)
        have d0 : B≠s\A := fun eq => (mem_sdiff.mp (eq ▸ xB : i ∈ s\A)).2 hi
        have sub : B ⊆ A := by
          intro j hj
          by_contra q
          exact disjoint_left.mp (p.grove.disj hb (p.to_arms t) d0) hj
            (mem_sdiff.mpr ⟨arm_sub hb hj,q⟩)
        have c : B ∈ big s d m := p.arms_eq ▸ hb
        have f := eq_of_subset_of_card_le sub (k.le.trans_eq (mem_big.mp c).2.2.symm)
        exact v (f ▸ arm_pos hb)
      rw [if_neg (fun g => by have := g.2;omega)]
      omega
  · rw [if_neg (fun h => k h.1),p.off x (by omega)]
theorem Crown.unrooted_eq (p : Crown s W d m) (q : Crown t V r m)
    (w : Flat s d m a) (z : Flat t r m a)
    (g : Good s W u) (h : Good t V v) (le : m+m≤ s.card) (same : Same s u t v) :
    F s d=F t r := by
  obtain ⟨f,e⟩ := same
  have j : MapOn s d t r f := by
    refine ⟨e.inj,e.onto,?_⟩
    intro A x
    rw [p.restore_weight g w le x,q.restore_weight h z (le.trans_eq e.size) (e.on_sub x),
      e.eq _ x,e.size_sub x]
  exact j.F_eq
theorem Homogeneous.smaller [Nonempty α] [Nonempty β]
    (k : Homogeneous s W d t V r m l a)
    (sub : I ⊆ big s d m) (sub' : I' ⊆ big t r m) (c : I.card=I'.card)
    (lo : 2≤ I.card) (hi : I.card<(big s d m).card)
    (eq : nu (retain s d m I) W=nu (retain t r m I') V)
    (ih : ∀ n,2≤ n → n< s.card → Recover n) :
    F s d=F t r := by
  have p := k.x.portion sub
  have q := k.y.portion sub'
  have x := p.size
  have y := q.size
  rw [k.p.keep_big sub] at x
  rw [k.q.keep_big sub',← c] at y
  have n := Nat.mul_lt_mul_of_pos_right hi k.p.pos
  rw [← k.x.size] at n
  have l0 := Nat.mul_le_mul_right m lo
  have g0 := k.p.pos
  obtain ⟨u,g⟩ := p.valid
  obtain ⟨v,h⟩ := q.valid
  have j := ih _ (by omega) n g h x y ((same_nu (x.trans y.symm)).mpr eq)
  have w : Flat (retain s d m I) d m a := by
    rw [Flat,k.p.keep_big sub]
    exact fun A ha => k.left_flat A (sub ha)
  have z : Flat (retain t r m I') r m a := by
    rw [Flat,k.q.keep_big sub']
    exact fun A ha => k.right_flat A (sub' ha)
  have f := p.unrooted_eq q w z g h (by omega) j
  rw [p.product,q.product,k.p.keep_big sub,k.q.keep_big sub'] at f
  exact k.subclass sub sub' (card_pos.mp (by omega)) f
end
section
variable {f : Label} {v₀ : ℚ}
section
-- ColorSelection
def color (s : Finset α) (d : Lengths α) (m M : ℕ) (f : Label) (v : ℚ) :=
  (big s d m).filter fun A => f (deep d M A)=v
theorem color_sub (s : Finset α) (d : Lengths α) (m M : ℕ) (f : Label) (v : ℚ) :
    color s d m M f v ⊆ big s d m := filter_subset _ _
theorem Highest.colors (k : Highest s W d t V r m l a M) (f : Label) (v : ℚ) :
    (color s d m M f v).card=(color t r m M f v).card :=
  k.same_marks (fun B => f B=v)
theorem Highest.signed (k : Highest s W d t V r m l a M)
    (f : Label) (v : ℚ) (j : ℕ) (le : j+2≤(big s d m).card) :
    ensemble s W (big s d m) (labelWeight d M f v) j=
    ensemble t V (big t r m) (labelWeight r M f v) j := by
  refine match_ensemble k.p.toPlot k.q.toPlot k.size k.equal (Finset.Subset.refl _)
    (Finset.Subset.refl _) (k.x.signed_steps k.lc k.left_flat f v)
    (k.y.signed_steps k.rc k.right_flat f v) _ ?_
  have g := Nat.mul_le_mul_right m le
  rw [add_mul,← k.x.size] at g
  have := k.p.pos
  omega
theorem select_class (s : Finset α) (W : Lengths α) (I : Finset (Finset α))
    (w : Finset α → ℝ) (L : Finset (Finset α)) (h : L ⊆ I)
    (z : ∀ A ∈ I,w A=0 ↔ A∈L) (g : Record → ℝ) :
    ensemble s W I w (I.card-L.card) g=(∏ A ∈ I\L,w A)*nu (rest s (I\L)) W g := by
  rw [ensemble,complements _ _ (card_le_card h)]
  rw [sum_eq_single_of_mem L (mem_powersetCard.mpr ⟨h,rfl⟩)]
  intro J hJ ne
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hJ
  have miss : ¬L ⊆ J := fun l => ne (eq_of_subset_of_card_le l sz.le).symm
  obtain ⟨A,ha,x⟩ := not_subset.mp miss
  rw [prod_eq_zero (mem_sdiff.mpr ⟨h ha,x⟩) ((z _ (h ha)).mpr ha),zero_mul]
theorem label_zero (h : A ∈ big s d m) :
    labelWeight d M f v₀ A=0 ↔ A ∈ color s d m M f v₀ := by
  rw [labelWeight,color,mem_filter,and_iff_right h,Rat.cast_eq_zero,sub_eq_zero,eq_comm]
theorem signed_class (s : Finset α) (W d : Lengths α) (m M : ℕ) (f : Label) (v : ℚ) :
    ∃ x : ℝ,x≠0 ∧ ∀ g,ensemble s W (big s d m) (labelWeight d M f v)
      ((big s d m).card-(color s d m M f v).card) g=x*nu (retain s d m (color s d m M f v)) W g := by
  refine ⟨_,?_,select_class s W _ _ _ (color_sub s d m M f v) (fun _ h => label_zero h)⟩
  exact prod_ne_zero_iff.mpr fun A h => mt (label_zero (mem_sdiff.mp h).1).mp (mem_sdiff.mp h).2
theorem Highest.class_law (k : Highest s W d t V r m l a M)
    (le : 2≤(color s d m M f v₀).card) :
    nu (retain s d m (color s d m M f v₀)) W=nu (retain t r m (color t r m M f v₀)) V := by
  have z := card_le_card (color_sub s d m M f v₀)
  have h := k.signed f v₀ ((big s d m).card-(color s d m M f v₀).card) (by omega)
  obtain ⟨x,hx,X⟩ := signed_class s W d m M f v₀
  obtain ⟨y,_,Y⟩ := signed_class t V r m M f v₀
  have e (g : Record → ℝ) : x*nu (retain s d m (color s d m M f v₀)) W g=
      y*nu (retain t r m (color t r m M f v₀)) V g := by
    rw [← X,← Y,h,k.card,k.colors]
  have u := e (fun _ => 1)
  rw [nu_mass,nu_mass,mul_one,mul_one] at u
  subst y
  exact funext fun g => mul_left_cancel₀ hx (e g)
theorem Highest.part_class [Nonempty α] [Nonempty β]
    (k : Highest s W d t V r m l a M)
    (lo : 2≤(color s d m M f v₀).card) (hi : (color s d m M f v₀).card<(big s d m).card)
    (ih : ∀ n,2≤ n → n< s.card → Recover n) :
    F s d=F t r :=
  k.smaller (color_sub _ _ _ _ _ _) (color_sub _ _ _ _ _ _) (k.colors f v₀)
    lo hi (k.class_law lo) ih
end
end
section
-- Distinct
def label (d : Lengths α) (M : ℕ) (f : Label) (A : Finset α) := f (deep d M A)
structure Distinct (s : Finset α) (W d : Lengths α) (t : Finset β) (V r : Lengths β)
    (m l a M : ℕ) (f : Label) : Prop extends Highest s W d t V r m l a M where
  li : Set.InjOn (label d M f) (↑(big s d m))
  ri : Set.InjOn (label r M f) (↑(big t r m))
variable {f : Label}
theorem label_inj (h : ∀ v,(color s d m M f v).card≤ 1) :
    Set.InjOn (label d M f) (↑(big s d m)) := by
  intro A x B y e
  exact card_le_one.mp (h (label d M f B)) A (mem_filter.mpr ⟨x,e⟩) B (mem_filter.mpr ⟨y,rfl⟩)
theorem Distinct.witness (k : Distinct s W d t V r m l a M f) (h : A ∈ big s d m) :
    ∃ B ∈ big t r m,label d M f A=label r M f B := by
  have z : 0<(color s d m M f (label d M f A)).card :=
    card_pos.mpr ⟨A,mem_filter.mpr ⟨h,rfl⟩⟩
  rw [k.colors] at z
  obtain ⟨B,hb⟩ := card_pos.mp z
  exact ⟨B,(mem_filter.mp hb).1,(mem_filter.mp hb).2.symm⟩
theorem Highest.last [Nonempty α] [Nonempty β] (k : Highest s W d t V r m l a M)
    (hit : ∃ A ∈ big s d m,deep d M A≠0)
    (ih : ∀ n,2≤ n → n< s.card → Recover n)
    (ne : F s d≠F t r) : ∃ f,Distinct s W d t V r m l a M f := by
  classical
  obtain ⟨f,inj⟩ := separate_marks
    (((big s d m).image (deep d M))∪((big t r m).image (deep r M)))
  have h : ∀ v,(color s d m M f v).card≤ 1 := by
    intro v
    by_contra! z
    by_cases u : (color s d m M f v).card<(big s d m).card
    · exact ne (k.part_class z u ih)
    have x := eq_of_subset_of_card_le (color_sub s d m M f v) (not_lt.mp u)
    have y := eq_of_subset_of_card_le (color_sub t r m M f v)
      (by rw [← k.card,← k.colors];exact not_lt.mp u)
    obtain ⟨A,hA,nz⟩ := hit
    have v0 : f (deep d M A)=v := (mem_filter.mp (x.symm ▸ hA : A ∈ color s d m M f v)).2
    have w := mem_union_left ((big t r m).image (deep r M)) (mem_image_of_mem (deep d M) hA)
    apply ne
    apply k.common_mark nz
    · intro B hb
      refine inj (mem_union_left _ (mem_image_of_mem (deep d M) hb)) w ?_
      exact (mem_filter.mp (x.symm ▸ hb : B ∈ color s d m M f v)).2.trans v0.symm
    · intro B hb
      refine inj (mem_union_right _ (mem_image_of_mem (deep r M) hb)) w ?_
      exact (mem_filter.mp (y.symm ▸ hb : B ∈ color t r m M f v)).2.trans v0.symm
  exact ⟨f,k,label_inj h,label_inj (fun v => (k.colors f v).ge.trans (h v))⟩
theorem Homogeneous.last_case [Nonempty α] [Nonempty β]
    (k : Homogeneous s W d t V r m l a)
    (ih : ∀ n,2≤ n → n< s.card → Recover n) (ne : F s d≠F t r) :
    ∃ M f,Distinct s W d t V r m l a M f := by
  let A := s.image fun i => root s d {i}
  let B := t.image fun i => root t r {i}
  have sn : s.Nonempty := card_pos.mp (by have := k.p.many;omega)
  have e : (A∪B).Nonempty := sn.image _ |>.mono subset_union_left
  let h := (A∪B).max' e
  have c : Highest s W d t V r m l a h := by
    refine ⟨k,fun i hi => ?_,fun i hi => ?_⟩
    · exact le_max' _ _ (mem_union_left B (mem_image_of_mem (fun i => root s d {i}) hi))
    · exact le_max' _ _ (mem_union_right A (mem_image_of_mem (fun i => root t r {i}) hi))
  refine ⟨h,?_⟩
  rcases mem_union.mp (max'_mem _ e) with u|u
  · obtain ⟨i,hi,l⟩ := mem_image.mp u
    exact c.last (k.x.attained hi l) ih ne
  · obtain ⟨i,hi,l⟩ := mem_image.mp u
    obtain ⟨f,y⟩ := c.turn.last (k.y.attained hi l)
      (by rw [← k.size];exact ih) (Ne.symm ne)
    exact ⟨f,c,y.ri,y.li⟩
end
end
end
end Splits
end
-- MarkCarriers
section
open Finset
namespace MarkCarriers
noncomputable section
open Classical
variable {I R : Type} [CommRing R]
def carriers (s : Finset I) (a : I → R) (q : R) : Finset I :=
  s.filter (fun i => q ∣ a i)
variable [DecidableEq I]
def term (s t : Finset I) (a g : I → R) (v : R) : R :=
  (∏ i ∈ t, (v - g i)) * ∏ i ∈ s \ t, a i
def marked (s : Finset I) (k : ℕ) (a g : I → R) (v : R) : R :=
  ∑ t ∈ s.powersetCard k, term s t a g v
omit [DecidableEq I] in
@[simp] theorem member {s : Finset I} {a : I → R} {q : R} {i : I} :
    i ∈ carriers s a q ↔ i ∈ s ∧ q ∣ a i := by
  simp [carriers]
theorem other_terms {s t : Finset I} {a : I → R} {q : R} (g : I → R) (v : R)
    (tmem : t ∈ s.powersetCard (carriers s a q).card)
    (ne : t ≠ carriers s a q) : q ∣ term s t a g v := by
  have miss : ¬carriers s a q ⊆ t := by
    intro h
    exact ne (eq_of_subset_of_card_le h (mem_powersetCard.mp tmem).2.le).symm
  obtain ⟨i,hi,nt⟩ := not_subset.mp miss
  obtain ⟨hs,dv⟩ := member.mp hi
  have h := dvd_prod_of_mem a (mem_sdiff.mpr ⟨hs,nt⟩)
  exact dvd_mul_of_dvd_right (dvd_trans dv h) _
theorem isolate (s : Finset I) (a g : I → R) (q v : R) :
    q ∣ marked s (carriers s a q).card a g v ↔ q ∣ term s (carriers s a q) a g v := by
  let c := carriers s a q
  have mc : c ∈ s.powersetCard c.card := mem_powersetCard.mpr
    ⟨filter_subset _ _,rfl⟩
  have dv : q ∣ ∑ t ∈ (s.powersetCard c.card).erase c, term s t a g v := by
    apply Finset.dvd_sum
    intro t mt
    exact other_terms g v (mem_erase.mp mt).2 (mem_erase.mp mt).1
  unfold marked
  rw [← Finset.sum_erase_add _ _ mc]
  exact dvd_add_right dv
theorem read (s : Finset I) (a g : I → R) (q : R) (p : Prime q)
    (diff : ∀ i ∈ s, ∀ j ∈ s, i≠j → ¬ q ∣ (g i-g j))
    (i : I) (hi : i ∈ s) :
    q ∣ marked s (carriers s a q).card a g (g i) ↔ q ∣ a i := by
  rw [isolate,term]
  constructor
  · intro h
    rcases p.dvd_or_dvd h with d|d
    · obtain ⟨j,hj,e⟩ := (p.dvd_finsetProd_iff _).mp d
      obtain ⟨js,jq⟩ := member.mp hj
      by_cases ij : i=j
      · exact ij.symm ▸ jq
      exact (diff i hi j js ij e).elim
    · obtain ⟨j,hj,e⟩ := (p.dvd_finsetProd_iff _).mp d
      obtain ⟨m,n⟩ := mem_sdiff.mp hj
      exact (n (member.mpr ⟨m,e⟩)).elim
  · intro d
    have hc : i ∈ carriers s a q := member.mpr ⟨hi,d⟩
    rw [prod_eq_zero hc (by simp),zero_mul]
    exact dvd_zero _
theorem assign (s : Finset I) (a a' g : I → R) (q : R) (p : Prime q)
    (diff : ∀ i ∈ s, ∀ j ∈ s, i≠j → ¬ q ∣ (g i-g j))
    (count : (carriers s a q).card = (carriers s a' q).card)
    (known : ∀ i ∈ s, marked s (carriers s a q).card a g (g i) =
      marked s (carriers s a q).card a' g (g i)) :
    carriers s a q = carriers s a' q := by
  ext i
  rw [member,member]
  apply and_congr_right
  intro hi
  rw [← read s a g q p diff i hi,known i hi,count,read s a' g q p diff i hi]
end
end MarkCarriers
end
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}
section
variable {f : Label}
section
-- MarkReadout
def armPart (d : Lengths α) (A : Finset α) := F A d-1
def tagP (d : Lengths α) (M : ℕ) (f : Label) (A : Finset α) :=
  scalar (label d M f A)
theorem scalar_map (x : ℚ) : scalar x=algebraMap ℚ P x := by
  simp [scalar,Polynomial.algebraMap_apply]
theorem probe_rat (g : Probe) (x : ℚ) (A : P) :
    g (scalar x*A)=(x:ℝ)*g A := by
  rw [scalar_map,← Algebra.smul_def,map_rat_smul]
  exact Rat.smul_def _ _
theorem probe_marks (d : Lengths α) (M : ℕ) (f : Label) (v : ℚ) (J : Finset (Finset α))
    (g : Probe) (A : P) :
    g ((∏ i ∈ J,(scalar v-tagP d M f i))*A)=(∏ i ∈ J,labelWeight d M f v i)*g A := by
  have z : (∏ i ∈ J,(scalar v-tagP d M f i))=
      scalar (∏ i ∈ J,(v-f (deep d M i))) := by
    simp only [tagP,label,scalar_map,map_prod,map_sub]
  rw [z,probe_rat]
  simp [labelWeight,Rat.cast_prod]
theorem Crown.marked_obs (p : Crown s W d m) (z : Flat s d m a)
    (M : ℕ) (f : Label) (v : ℚ) (le : j+2≤(big s d m).card) (g : Probe) :
    ensemble s W (big s d m) (labelWeight d M f v) j
      (shiftedTest ((big s d m).card-j) m a g)=
    g (MarkCarriers.marked (big s d m) j (armPart d) (tagP d M f) (scalar v)) := by
  rw [ensemble,MarkCarriers.marked,map_sum]
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨x,k⟩ := mem_powersetCard.mp hJ
  have q := p.leftover x
  have h : Flat (rest s J) d m a := by
    rw [Flat,p.remaining x]
    exact fun C h => z C (mem_sdiff.mp h).1
  have eq : (big (rest s J) d m).card=(big s d m).card-j := by
    rw [p.remaining x,card_sdiff_of_subset x,k]
  rw [q.observe_shift h eq (by omega),p.remaining x,MarkCarriers.term,probe_marks]
  rfl
theorem Highest.marked_eq (k : Highest s W d t V r m l a M) (f : Label) (v : ℚ)
    (le : j+2≤(big s d m).card) :
    MarkCarriers.marked (big s d m) j (armPart d) (tagP d M f) (scalar v)=
      MarkCarriers.marked (big t r m) j (armPart r) (tagP r M f) (scalar v) := by
  apply probes
  intro g
  rw [← k.x.marked_obs k.left_flat _ _ _ le,
    ← k.y.marked_obs k.right_flat _ _ _ (le.trans_eq k.card),k.signed f v j le,k.card]
theorem Highest.total_parts (k : Highest s W d t V r m l a M) :
    (∏ A ∈ big s d m,armPart d A)=∏ A ∈ big t r m,armPart r A := by
  change shifted d (big s d m)=shifted r (big t r m)
  apply probes
  intro g
  have h := k.three
  rw [← k.x.observe_shift k.left_flat rfl (by omega),
    ← k.y.observe_shift k.right_flat rfl (by rw [← k.card];omega),k.card,k.equal]
end
end
section
variable {f : Label} {q : P}
section
-- AllOther
theorem Distinct.turn (k : Distinct s W d t V r m l a M f) :
    Distinct t V r s W d m l a M f := ⟨k.toHighest.turn,k.ri,k.li⟩
theorem mark_always (I : Finset (Finset α)) (d : Lengths α) (M : ℕ) (f : Label)
    (j : ℕ) (h : A ∈ I) (e : q ∣ armPart d A) :
    q ∣ MarkCarriers.marked I j (armPart d) (tagP d M f) (tagP d M f A) := by
  apply Finset.dvd_sum
  intro J hJ
  rw [MarkCarriers.term]
  by_cases n : A∈J
  · rw [prod_eq_zero n (sub_self _),zero_mul]
    exact dvd_zero _
  · exact dvd_mul_of_dvd_right (e.trans (dvd_prod_of_mem _ (mem_sdiff.mpr ⟨h,n⟩))) _
theorem label_difference {x y : ℚ} (h : x≠y) (pos : 0< q.natDegree) :
    ¬ q ∣ scalar x-scalar y := by
  have e : scalar x-scalar y=scalar (x-y) := by simp [scalar]
  rw [e]
  intro d
  have t := natDegree_le_of_dvd d (scalar_ne (sub_ne_zero.mpr h))
  rw [scalar,natDegree_C] at t
  omega
theorem two_missing {I : Finset (Finset α)} {g : Finset α → P}
    (x : A ∈ I) (y : B ∈ I) (e : B≠A)
    (a : ¬q ∣ g A) (b : ¬q ∣ g B) :
    (MarkCarriers.carriers I g q).card+2≤ I.card := by
  have t : MarkCarriers.carriers I g q ⊆ I\{A,B} := by
    intro C hc
    obtain ⟨h,k⟩ := MarkCarriers.member.mp hc
    refine mem_sdiff.mpr ⟨h,?_⟩
    rw [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact a k
    · exact b k
  have u := insert_subset x (singleton_subset_iff.mpr y)
  have z := card_le_card t
  have w := card_le_card u
  rw [card_sdiff_of_subset u,card_pair e.symm] at z
  rw [card_pair e.symm] at w
  omega
theorem Distinct.all_other (k : Distinct s W d t V r m l a M f)
    (x : A ∈ big s d m) (y : A' ∈ big t r m) (matchL : label d M f A=label r M f A')
    (pr : Prime q) (pos : 0< q.natDegree)
    (left : q ∣ armPart d A) (right : ¬q ∣ armPart r A') :
    ∀ B ∈ big t r m,B≠A' → q ∣ armPart r B := by
  intro B hb ne
  by_contra bad
  have l0 := (two_missing y hb ne right bad).trans_eq k.card.symm
  have rd := MarkCarriers.read (big t r m) (armPart r) (tagP r M f) q pr
    (fun _ u _ v e => label_difference (fun hv => e (k.ri u v hv)) pos) A' y
  apply right
  apply rd.mp
  rw [show tagP r M f A'=scalar (label r M f A') from rfl,← matchL,← k.marked_eq f _ l0]
  exact mark_always _ _ _ _ _ x left
end
end
section
-- PrimeCounts
theorem arm_simple (pos : 0< m) (x : A ∈ big s d m) : SimpleAt (armPart d A) m := by
  have c := (mem_big.mp x).2.2
  refine ⟨pos,?_,?_⟩
  · rw [armPart,natDegree_sub_eq_left_of_natDegree_lt,F_degree,c]
    rw [natDegree_one,F_degree,c];exact pos
  · rw [armPart,spec,Polynomial.map_sub,F_spec,c,Polynomial.map_one]
theorem full_term (A : Finset α) (d : Lengths α) :
    (F A d).coeff A.card=(term (massRoot A d) A.card).coeff A.card := by
  rw [F,gen,finsetSum_coeff,sum_eq_single_of_mem A (mem_powerset.mpr (Finset.Subset.refl _))]
  · rfl
  · intro T hT x
    apply coeff_eq_zero_of_natDegree_lt
    rw [term_degree]
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hT,x⟩)
theorem arm_lead (pos : 0< m) (x : A ∈ big s d m) :
    (armPart d A).leadingCoeff=(term (massRoot A d) m).coeff m-(1:P).coeff m := by
  have c := (mem_big.mp x).2.2
  rw [leadingCoeff,(arm_simple pos x).deg,armPart,coeff_sub,← c,full_term]
theorem EvenEnds.equal_lead (k : EvenEnds s W d t V r m l) (x : A ∈ big s d m)
    (y : A' ∈ big t r m) :
    (armPart d A).leadingCoeff=(armPart r A').leadingCoeff := by
  rw [arm_lead k.p.pos x,arm_lead k.p.pos y,k.p.top_mass x,k.q.top_mass y,k.left _ x,k.right _ y]
theorem one_in_product {q : P} {g : Finset α → P} (h : A ∈ I) (pr : Prime q)
    (x : q ∣ g A) (once : ¬q*q ∣ g A)
    (other : ∀ B ∈ I,B≠A → ¬q ∣ g B) : ¬q*q ∣ ∏ B ∈ I,g B := by
  rw [← mul_prod_erase I g h]
  obtain ⟨R,e⟩ := x
  rw [e,mul_assoc,mul_dvd_mul_iff_left pr.ne_zero]
  intro z
  rcases pr.dvd_or_dvd z with w|w
  · exact once (by rw [e];exact mul_dvd_mul_left _ w)
  obtain ⟨B,b,v⟩ := (pr.dvd_finsetProd_iff _).mp w
  exact other _ (mem_erase.mp b).2 (mem_erase.mp b).1 v
theorem two_in_product {q : P} {g : Finset α → P} (h : A ∈ I)
    (le : 3≤ I.card) (other : ∀ B ∈ I,B≠A → q ∣ g B) : q*q ∣ ∏ B ∈ I,g B := by
  have c : 1<(I.erase A).card := by rw [card_erase_of_mem h];omega
  obtain ⟨B,b,C,z,ne⟩ := one_lt_card.mp c
  have w := (mem_erase.mp b).2
  have v := (mem_erase.mp z).2
  rw [← mul_prod_erase I g w]
  exact mul_dvd_mul (other B w (mem_erase.mp b).1)
    ((other C v (mem_erase.mp z).1).trans
      (dvd_prod_of_mem g (mem_erase.mpr ⟨ne.symm,v⟩)))
end
section
variable {f : Label}
section
-- VertexStep
theorem Distinct.assign (k : Distinct s W d t V r m l a M f)
    (x : A ∈ big s d m) (y : A' ∈ big t r m) (eq : label d M f A=label r M f A')
    (q : P) (p : Prime q) (pos : 0< q.natDegree) (g : q ∣ armPart d A) :
    q ∣ armPart r A' := by
  by_contra bad
  have restRight := k.all_other x y eq p pos g bad
  have sx := arm_simple k.p.pos x
  have sy := arm_simple k.p.pos y
  obtain ⟨w,pr,u⟩ := sx.prime_under pos g
  have w0 := u.trans (spec_dvd g)
  rw [sx.shape,← sy.shape] at w0
  obtain ⟨b,hb,bd,uw,pb⟩ := sy.lift pr w0
  have nd : ¬q ∣ b := fun z => bad (z.trans bd)
  have ny : ∀ B ∈ big t r m,B≠A' → ¬ b ∣ armPart r B :=
    fun B j v => (arm_simple k.q.pos j).exclusion pr u uw p nd (restRight B j v)
  have nx := sx.exclusion pr u uw p nd g
  have once := one_in_product y hb bd (sy.simple pb) ny
  have twice := two_in_product x k.three (k.turn.all_other y x eq.symm hb pb bd nx)
  rw [k.total_parts] at twice
  exact once twice
theorem Distinct.matched (k : Distinct s W d t V r m l a M f)
    (x : A ∈ big s d m) (y : A' ∈ big t r m) (eq : label d M f A=label r M f A') :
    F A d=F A' r :=
  sub_left_inj.mp ((arm_simple k.p.pos x).rigid (arm_simple k.q.pos y)
    (k.equal_lead x y) (k.assign x y eq))
theorem Distinct.conclude (k : Distinct s W d t V r m l a M f) : F s d=F t r := by
  obtain ⟨A,x⟩ := k.p.seen
  obtain ⟨B,y,e⟩ := k.witness x
  apply k.subclass (singleton_subset_iff.mpr x) (singleton_subset_iff.mpr y)
    (singleton_nonempty _)
  rw [prod_singleton,prod_singleton]
  exact k.matched x y e
theorem Comparison.unique [Nonempty α] [Nonempty β] (k : Comparison s W d t V r m)
    (ih : ∀ n,2≤ n → n< s.card → Recover n) :
    F s d=F t r := by
  by_contra z
  obtain ⟨l,a,x,e⟩ := k.reduce z
  have y : Homogeneous s W d t V r m l a := ⟨x,e⟩
  obtain ⟨M,f,h⟩ := y.last_case ih z
  exact z h.conclude
end
end
end
end Splits
end
-- TwoPulses
section
open EdgeLoss
namespace EdgeLoss
noncomputable section
variable {ι : Type} {i : ι} {p q r s : ι → ℝ}
variable {e a b c d x y z w : ℝ}
def duplex (e a b x y : ℝ) (p q : ι → ℝ) (u : ℝ) (j : ι) :=
  jump e a x u*p j+jump e b y u*q j
def Tandem (a b x y : ℝ) (p q : ι → ℝ) (c d z w : ℝ) (r s : ι → ℝ) :=
  a=c ∧ b=d ∧ x=z ∧ y=w ∧
    ((p=r ∧ q=s) ∨ (a=b ∧ x=y ∧ ∀ j,p j+q j=r j+s j))
theorem tandem_swap (k : Tandem a b x y p q c d z w r s) :
    Tandem b a y x q p d c w z s r := by
  obtain ⟨h,l,t,u,k⟩ := k
  refine ⟨l,h,u,t,?_⟩
  rcases k with ⟨v,g⟩|⟨v,g,k⟩
  · exact .inl ⟨g,v⟩
  · exact .inr ⟨v.symm,g.symm,fun j => by rw [add_comm,k,add_comm]⟩
theorem duplex_comm (e a b x y : ℝ) (p q : ι → ℝ) :
    duplex e a b x y p q=duplex e b a y x q p := by
  funext u j;rw [duplex,duplex,add_comm]
theorem start_pair (ep : 0< e) (ha : 0< a) (hb : 0< b)
    (k : x≤ y) (fp : p i=1) (fq : q i=1) :
    duplex e a b x y p q x i=e+a+if x=y then e+b else 0 := by
  unfold duplex
  rw [fp,fq,mul_one,mul_one,start ep ha]
  rcases k.eq_or_lt with h|h
  · rw [h,start ep hb,if_pos rfl]
  · rw [vanish ep hb.le h,if_neg h.ne]
theorem start_one_less (ep : 0< e) (ha : 0< a) (hb : 0< b) (hc : 0< c)
    (fp : p i=1) (fr : r i=1) (fs : s i=1)
    (t : a=b+c) (h : ∀ u j,jump e a x u*p j=duplex e b c y z r s u j) (k : y≤ z) : False := by
  have v := h y i
  rw [fp,mul_one,start_pair ep hb hc k fr fs] at v
  rcases lt_trichotomy x y with l|l|l
  · have g := h x i
    rw [duplex,fp,mul_one,start ep ha,vanish ep hb.le l,vanish ep hc.le (l.trans_le k)] at g
    linarith
  · rw [l,start ep ha] at v
    split at v <;> linarith
  · rw [vanish ep ha.le l] at v
    split at v <;> linarith
theorem single_double (ep : 0< e) (ha : 0< a) (hb : 0< b) (hc : 0< c)
    (fp : p i=1) (fr : r i=1) (fs : s i=1)
    (t : a=b+c) (h : ∀ u j,jump e a x u*p j=duplex e b c y z r s u j) : False := by
  rcases le_total y z with g|g
  · exact start_one_less ep ha hb hc fp fr fs t h g
  · rw [duplex_comm] at h
    exact start_one_less ep ha hc hb fp fs fr (by linarith) h g
theorem pair_order (ep : 0< e) (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (fp : p i=1) (fq : q i=1) (fr : r i=1) (fs : s i=1)
    (k : x≤ y) (m : z≤ w) (h : ∀ u j,duplex e a b x y p q u j=duplex e c d z w r s u j) :
    x=z := by
  rcases lt_trichotomy x z with l|l|l
  · have v := h x i
    rw [start_pair ep ha hb k fp fq,duplex,vanish ep hc.le l,vanish ep hd.le (l.trans_le m)] at v
    split at v <;> linarith
  · exact l
  · have v := h z i
    rw [start_pair ep hc hd m fr fs,duplex,vanish ep ha.le l,vanish ep hb.le (l.trans_le k)] at v
    split at v <;> linarith
theorem first_unique (ep : 0< e) (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (fp : p i=1) (fq : q i=1) (fr : r i=1) (fs : s i=1)
    (t : a+b=c+d) (k : x< y) (m : x≤ w)
    (h : ∀ u j,duplex e a b x y p q u j=duplex e c d x w r s u j) :
    Tandem a b x y p q c d x w r s := by
  have v := h x i
  rw [start_pair ep ha hb k.le fp fq,start_pair ep hc hd m fr fs,if_neg k.ne] at v
  have lt : x< w := by
    rcases m.eq_or_lt with g|g
    · rw [if_pos g] at v;linarith
    · exact g
  rw [if_neg lt.ne] at v
  have ac : a=c := by linarith
  subst c
  have pr : p=r := by
    funext j
    have l := h x j
    simp only [duplex,start ep ha,vanish ep hb.le k,vanish ep hd.le lt,zero_mul,add_zero] at l
    exact mul_left_cancel₀ (add_pos ep ha).ne' l
  subst r
  obtain ⟨y',b',q'⟩ := one_arm (e:=e) (u:=y) (u':=w) i q s ep hb hd fq fs
    (fun u j => add_left_cancel (h u j))
  exact ⟨rfl,b',rfl,y',.inl ⟨rfl,q'⟩⟩
end
end EdgeLoss
end
-- Unmix
section
open EdgeLoss
namespace EdgeLoss
noncomputable section
variable {ι : Type} {i : ι} {p q r s : ι → ℝ}
variable {e a b c d x y z w : ℝ}
theorem tandem_reverse (k : Tandem a b x y p q c d z w r s) :
    Tandem c d z w r s a b x y p q := by
  obtain ⟨rfl,rfl,rfl,rfl,g⟩ := k
  rcases g with ⟨rfl,rfl⟩|⟨t,h,g⟩
  · exact ⟨rfl,rfl,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨rfl,rfl,rfl,rfl,.inr ⟨t,h,fun i => (g i).symm⟩⟩
theorem coincide_stem (ep : 0< e) (ha : 0< a)
    (fp : p i=1) (fq : q i=1) (fr : r i=1) (fs : s i=1)
    (t : a+b=c+d)
    (h : ∀ u j,duplex e a b x x p q u j=duplex e c d x x r s u j) :
    a=c ∨ a=d := by
  by_contra n
  obtain ⟨n,m⟩ := not_or.mp n
  have l := h (x+a) i
  have z : spike x (x+a)=0 := if_neg (by linarith)
  have g : spike (x+a) (x+a)=1 := if_pos rfl
  have j : spike (x+c) (x+a)=0 := if_neg (by intro w;exact n (by linarith))
  have k : spike (x+d) (x+a)=0 := if_neg (by intro w;exact m (by linarith))
  simp only [duplex,fp,fq,fr,fs,mul_one,jump,z,g,j,k] at l
  have w := congrArg (·*spike (x+e) (x+a)) t
  have v : 0≤ spike (x+b) (x+a) := by unfold spike;split <;> norm_num
  linarith [mul_nonneg ep.le v]
theorem unmix_first (ep : 0< e) (ha : 0< a) (ab : a≠b) (ae : a≠e)
    (h : ∀ u j,duplex e a b x x p q u j=duplex e a b x x r s u j) :
    p=r := by
  funext j
  have l := h (x+a) j
  have z : spike x (x+a)=0 := if_neg (by linarith)
  have g : spike (x+a) (x+a)=1 := if_pos rfl
  have m : spike (x+b) (x+a)=0 := if_neg (by intro w;exact ab (by linarith))
  have n : spike (x+e) (x+a)=0 := if_neg (by intro w;exact ae (by linarith))
  simp only [duplex,jump,z,g,m,n,sub_self,mul_zero,zero_mul,add_zero] at l
  exact mul_left_cancel₀ (by simp [ep.ne']) l
theorem unmix_equal (ep : 0< e) (ha : 0< a) (hb : 0< b)
    (h : ∀ u j,duplex e a b x x p q u j=duplex e a b x x r s u j) :
    Tandem a b x x p q a b x x r s := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  have g (j : ι) := h x j
  simp only [duplex,start ep ha,start ep hb] at g
  by_cases z : a=b
  · subst b
    right
    refine ⟨rfl,rfl,fun j => ?_⟩
    have l := g j
    rw [← mul_add,← mul_add] at l
    exact mul_left_cancel₀ (add_pos ep ha).ne' l
  left
  by_cases v : a=e
  · have h' (u : ℝ) (j : ι) : duplex e b a x x q p u j=duplex e b a x x s r u j := by
      rw [duplex_comm,duplex_comm _ b a x x s r,h]
    have eq := unmix_first ep hb (Ne.symm z) (by rw [← v];exact Ne.symm z) h'
    subst s
    exact ⟨funext fun j => mul_left_cancel₀ (add_pos ep ha).ne' (add_right_cancel (g j)),rfl⟩
  have eq := unmix_first ep ha z v h
  subst r
  exact ⟨rfl,funext fun j => mul_left_cancel₀ (add_pos ep hb).ne' (add_left_cancel (g j))⟩
def Coupled (a b x y : ℝ) (p q : ι → ℝ) (c d z w : ℝ) (r s : ι → ℝ) :=
  Tandem a b x y p q c d z w r s ∨ Tandem a b x y p q d c w z s r
theorem coupled_left (h : Coupled b a y x q p c d z w r s) :
    Coupled a b x y p q c d z w r s := h.symm.imp tandem_swap tandem_swap
theorem coupled_sorted (ep : 0< e) (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (fp : p i=1) (fq : q i=1) (fr : r i=1) (fs : s i=1)
    (t : a+b=c+d) (k : x≤ y) (m : z≤ w)
    (h : ∀ u j,duplex e a b x y p q u j=duplex e c d z w r s u j) :
    Coupled a b x y p q c d z w r s := by
  have eq := pair_order ep ha hb hc hd fp fq fr fs k m h
  subst z
  rcases k.eq_or_lt with l|l
  · subst y
    rcases m.eq_or_lt with v|v
    · subst w
      rcases coincide_stem ep ha fp fq fr fs t h with z|z
      · subst c
        have := add_left_cancel t
        subst d
        exact .inl (unmix_equal ep ha hb h)
      · subst d
        have : b=c := by linarith
        subst c
        exact .inr (unmix_equal ep ha hb (fun u j => by rw [duplex_comm _ a b x x s r,h]))
    · exact .inl (tandem_reverse (first_unique ep hc hd ha hb fr fs fp fq t.symm v
        le_rfl (fun u j => (h u j).symm)))
  · exact .inl (first_unique ep ha hb hc hd fp fq fr fs t l m h)
theorem coupled_half (ep : 0< e) (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (fp : p i=1) (fq : q i=1) (fr : r i=1) (fs : s i=1)
    (t : a+b=c+d) (k : x≤ y)
    (h : ∀ u j,duplex e a b x y p q u j=duplex e c d z w r s u j) :
    Coupled a b x y p q c d z w r s := by
  rcases le_total z w with l|l
  · exact coupled_sorted ep ha hb hc hd fp fq fr fs t k l h
  · have g := coupled_sorted ep ha hb hd hc fp fq fs fr (by linarith) k l
      (fun u j => by rw [duplex_comm _ d c w z s r,h])
    exact Or.symm g
theorem coupled (ep : 0< e) (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (fp : p i=1) (fq : q i=1) (fr : r i=1) (fs : s i=1)
    (t : a+b=c+d)
    (h : ∀ u j,duplex e a b x y p q u j=duplex e c d z w r s u j) :
    Coupled a b x y p q c d z w r s := by
  rcases le_total x y with k|k
  · exact coupled_half ep ha hb hc hd fp fq fr fs t k h
  · exact coupled_left (coupled_half ep hb ha hc hd fq fp fr fs (by linarith) k
      (fun u j => by rw [duplex_comm _ b a y x q p,h]))
end
end EdgeLoss
end
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}
section
open EdgeLoss
section
-- Recognition
theorem Major.real_edge (x : Major s A B C W u h m b) : (0:ℝ)< u A :=
  by exact_mod_cast x.edge.1
theorem Major.real_stem (x : Major s A B C W u h m b) : (0:ℝ)< u C :=
  by exact_mod_cast x.st
theorem Major.indexed (x : Major s A B C W u h m b) (a : Major t A' B' C' V v h m b)
    (eq : ∀ ξ j,signal A u m (u A) (spot ξ j)=signal A' v m (u A) (spot ξ j)) :
    u C=v C' ∧ F (A\C) u=F (A'\C') v := by
  have k := one_arm (u:=(massRoot (A\C) u:ℝ)) (u':=(massRoot (A'\C') v:ℝ))
    (unitTest b) (instances (A\C) u) (instances (A'\C') v) x.real_edge x.real_stem a.real_stem
    x.weight a.weight (fun ξ j => by rw [← x.own,← a.own,eq])
  exact ⟨Nat.cast_injective (R:=ℝ) k.2.1,F_instances (Nat.cast_injective (R:=ℝ) k.1) k.2.2⟩
theorem Paired.has_other (k : Paired s A B W u t A' B' V v h m b)
    (x : Major s A B C W u h m b) (ne : nu A W≠nu B W) :
    ∃ C', Major t A' B' C' V v h m b ∧ u C=v C' ∧ F (A\C) u=F (A'\C') v := by
  have g : (big A' v m).Nonempty := by
    by_contra z
    have h := x.presence
    rw [k.read ne (spot_open _ _),signal,not_nonempty_iff_eq_empty.mp z,sum_empty] at h
    exact (lt_irrefl _ h)
  obtain ⟨C',hw⟩ := g
  have a : Major t A' B' C' V v h m b := ⟨k.q,x.high,hw⟩
  exact ⟨C',a,x.indexed a fun _ _ => k.read ne (spot_open _ _)⟩
theorem Major.indist (x : Major s A B C W u h m b) (a : Major t A' B' C' V v h m b)
    (same : nu s W=nu t V) (l : nu A W=nu A' V) (r : nu B W=nu B' V) (ξ : ℝ) (j : LossProbe) :
    signal A u m (u A) (spot ξ j)+signal B u m (u A) (spot ξ j)=
      signal A' v m (u A) (spot ξ j)+signal B' v m (u A) (spot ξ j) := by
  have k := x.seq_sum a.toHalves same l r (spot_open ξ j)
  rwa [x.central,a.central,← x.end_length a.toHalves same] at k
theorem Major.single_pair (x : Major s A B C W u h m b) (a : Major t A' B' C' V v h m b)
    (same : nu s W=nu t V) (l : nu A W=nu A' V) (r : nu B W=nu B' V)
    (z : big B u m=∅) (z' : big B' v m=∅) : F (A\C) u=F (A'\C') v := by
  refine (x.indexed a (fun ξ j => ?_)).2
  simpa only [signal,z,z',sum_empty,add_zero] using x.indist a same l r ξ j
theorem Major.exclusive (x : Major s A B C W u h m b) (a : Major t A' B' C' V v h m b)
    (d : Major t B' A' D' V v h m b)
    (same : nu s W=nu t V) (l : nu A W=nu A' V) (r : nu B W=nu B' V) (z : big B u m=∅) :
    False := by
  have k := congrFun (x.mix_eq a.toHalves same) (fun _ => 1)
  rw [x.only_out z,a.double_out d,nu_mass,nu_mass,nu_mass,mul_one,mul_one,mul_one] at k
  refine single_double (x:=(massRoot (A\C) u:ℝ)) (y:=(massRoot (A'\C') v:ℝ))
    (z:=(massRoot (B'\D') v:ℝ)) x.real_edge x.real_stem a.real_stem d.real_stem
    x.weight a.weight d.weight k ?_
  intro ξ j
  have e := x.indist a same l r ξ j
  rw [x.own,a.own,d.own,signal,z,sum_empty,add_zero] at e
  exact e
def Matched (A B C D : Finset α) (u : Lengths α) (A' B' C' D' : Finset β) (v : Lengths β) :=
  u C=v C' ∧ u D=v D' ∧ ((F (A\C) u=F (A'\C') v ∧ F (B\D) u=F (B'\D') v) ∨
    (u C=u D ∧ F (A\C) u+F (B\D) u=F (A'\C') v+F (B'\D') v))
theorem tandem_match (k : Tandem (u C) (u D) (massRoot (A\C) u) (massRoot (B\D) u)
    (instances (A\C) u) (instances (B\D) u)
    (v C') (v D') (massRoot (A'\C') v) (massRoot (B'\D') v)
    (instances (A'\C') v) (instances (B'\D') v)) : Matched A B C D u A' B' C' D' v := by
  obtain ⟨a,b,l,r,h⟩ := k
  have g := Nat.cast_injective (R:=ℝ) l
  have f := Nat.cast_injective (R:=ℝ) r
  refine ⟨Nat.cast_injective a,Nat.cast_injective b,?_⟩
  rcases h with ⟨p,q⟩|⟨t,e,y⟩
  · exact .inl ⟨F_instances g p,F_instances f q⟩
  · have j := (Nat.cast_injective (R:=ℝ) e).symm.trans g
    exact .inr ⟨Nat.cast_injective t,F_instances_sum g j (f.symm.trans j) y⟩
theorem Major.match_both (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (a : Major t A' B' C' V v h m b) (d : Major t B' A' D' V v h m b)
    (same : nu s W=nu t V) (l : nu A W=nu A' V) (r : nu B W=nu B' V) :
    Matched A B C D u A' B' C' D' v ∨ Matched A B C D u B' A' D' C' v := by
  have k := congrFun (x.mix_eq a.toHalves same) (fun _ => 1)
  simp only [x.double_out y,a.double_out d,nu_mass,mul_one] at k
  refine Or.imp tandem_match tandem_match (coupled x.real_edge x.real_stem y.real_stem
    a.real_stem d.real_stem x.weight y.weight a.weight d.weight k ?_)
  intro ξ j
  have e := x.indist a same l r ξ j
  rw [x.own,y.own,a.own,d.own] at e
  exact e
end
end
section
open Polynomial RootBranch
section
-- MixProduct
def crossing (A B C : Finset α) (u : Lengths α) := (F (A\C) u-1)*(child B u-1)
theorem Major.gen_out (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (a : Major t A' B' C' V v h m b) (d : Major t B' A' D' V v h m b)
    (same : nu s W=nu t V) :
    (u C:P)*gen (s\C) W+(u D:P)*gen (s\D) W=
      (v C':P)*gen (t\C') V+(v D':P)*gen (t\D') V := by
  apply probes
  intro j
  have e := congrFun (x.mix_eq a.toHalves same) (genTest (h+b) j)
  rw [x.double_out y,a.double_out d] at e
  rw [map_add,map_add,probe_smul,probe_smul,probe_smul,probe_smul,
    ← gen_obs,← gen_obs,← gen_obs,← gen_obs,x.out_size,y.out_size,a.out_size,d.out_size]
  exact e
theorem Major.sum_cross [Nonempty β] (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (a : Major t A' B' C' V v h m b) (d : Major t B' A' D' V v h m b)
    (same : nu s W=nu t V) (left : nu A W=nu A' V) (right : nu B W=nu B' V)
    (l : u C=v C') (r : u D=v D') (p : F (A\C) u=F (A'\C') v) (q : F (B\D) u=F (B'\D') v) :
    ((u C:P)*(F (A\C) u-1))*(child B u-1)+((u D:P)*(F (B\D) u-1))*(child A u-1)=
    ((u C:P)*(F (A\C) u-1))*(child B' v-1)+((u D:P)*(F (B\D) u-1))*(child A' v-1) := by
  have z := x.gen_out y a d same
  have i := (x.residual x.mem).from_root (a.residual a.mem) p
  have j := (y.residual y.mem).from_root (d.residual d.mem) q
  rw [x.exterior,y.exterior,a.exterior,d.exterior,← i,← j,← p,← q,
      ← gen_eq (x.size.trans a.size.symm) left,← gen_eq (y.size.trans d.size.symm) right,
      ← l,← r,x.central,a.central,← x.end_length a.toHalves same] at z
  apply mul_left_cancel₀ (Z_ne (u A))
  linear_combination z
theorem mass_score (x : Major s A B C W u h m b)
    {R : Finset β} (n : R.card=h) (v : Lengths β) :
    (((u C:P)*(F (A\C) u-1))*(child R v-1)).map constantCoeff =
      ((u C:ℚ[X])*(X^b-1))*(X^h-1) := by
  simp only [child,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_one,
    Polynomial.map_natCast,F_spec,x.res_size x.mem,n]
theorem diff_score (x : Major s A B C W u h m b) (_y : Major s B A D W u h m b)
    (z : u C≠u D) :
    ((u C:ℚ[X])*(X^b-1))*(X^h-1)≠((u D:ℚ[X])*(X^b-1))*(X^h-1) := by
  intro e
  have l := congrArg (fun P : ℚ[X] => P.eval 0) e
  have n := x.pos
  have i := n.trans x.bt
  simp [zero_pow n.ne',zero_pow i.ne'] at l
  exact z l
theorem Major.distinct [Nonempty β] (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (a : Major t A' B' C' V v h m b) (d : Major t B' A' D' V v h m b)
    (same : nu s W=nu t V) (left : nu A W=nu A' V) (right : nu B W=nu B' V)
    (l : u C=v C') (r : u D=v D') (p : F (A\C) u=F (A'\C') v) (q : F (B\D) u=F (B'\D') v)
    (z : u C≠u D) : Same s u t v := by
  have w := x.sum_cross y a d same left right l r p q
  have p1 := mul_ne_zero (show (u C:P)≠0 by exact_mod_cast x.st.ne') (nonunit (x.res_nonempty x.mem) u)
  have p2 := mul_ne_zero (show (u D:P)≠0 by exact_mod_cast y.st.ne') (nonunit (y.res_nonempty y.mem) u)
  have e := JointProduct.scored (fun P : P => P.map constantCoeff) _ _ _ _ _ _ p1 p2
    (x.product a.toHalves same) w (by
      rw [mass_score x y.size,mass_score y a.size]
      exact diff_score x y z)
  exact x.by_one a.toHalves same (sub_left_inj.mp e.1)
end
end
section
-- SecondCut
theorem Halves.small_mix (p : Halves s A B W u h m b) {k : ℕ} (pos : 0< k) (le : k< h)
    (g : Record → ℝ) : mix s W u k g=mix A W u k g+mix B W u k g := by
  have d : Disjoint (A.powersetCard k) (B.powersetCard k) := by
    refine disjoint_left.mpr fun T a c => ?_
    obtain ⟨ha,e⟩ := mem_powersetCard.mp a
    obtain ⟨i,hi⟩ := card_pos.mp (pos.trans_eq e.symm)
    exact disjoint_left.mp p.dis (ha hi) ((mem_powersetCard.mp c).1 hi)
  have r : A.powersetCard k∪B.powersetCard k ⊆ s.powersetCard k := by
    intro T hT
    rcases mem_union.mp hT with a|a <;> obtain ⟨sub,e⟩ := mem_powersetCard.mp a
    · exact mem_powersetCard.mpr ⟨sub.trans p.sub,e⟩
    · exact mem_powersetCard.mpr ⟨sub.trans p.flip.sub,e⟩
  unfold mix
  rw [← sum_union d]
  symm
  refine sum_subset r fun T hT n => ?_
  have z : u T=0 := by
    have v := (mem_powersetCard.mp hT).2
    by_contra w
    exact n (mem_union.mpr ((p.side (Nat.pos_of_ne_zero w) (v.trans_lt le)).imp
      (fun q => mem_powersetCard.mpr ⟨q,v⟩) (fun q => mem_powersetCard.mpr ⟨q,v⟩)))
  simp [z]
theorem Major.mid (x : Major s A B C W u h m b) (y : Major s B A D W u h m b) :
    (s\D)\C=(A\C)∪(B\D) := by
  rw [y.outside y.mem]
  ext i
  have n : i ∈ B → i ∉ C := fun w r => disjoint_left.mp x.dis (x.subA r) w
  simp only [mem_union,mem_sdiff]
  tauto
theorem Major.mid_size (x : Major s A B C W u h m b) (y : Major s B A D W u h m b) :
    ((A\C)∪(B\D)).card=b+b := by
  rw [card_union_of_disjoint (x.dis.mono sdiff_subset sdiff_subset),
    x.res_size x.mem,y.res_size y.mem]
theorem Major.mid_sub (x : Major s A B C W u h m b) (y : Major s B A D W u h m b) :
    (A\C)∪(B\D) ⊆ s := union_subset (sdiff_subset.trans x.sub) (sdiff_subset.trans y.sub)
theorem Major.possibilities (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    {T : Finset α} (p : 0< u T) (k : (T\C).card=b+b) :
    T=s\D ∨ (T ⊆ B ∧ T.card=b+b) := by
  have n := x.full
  have z := x.gap
  have a := x.high
  have v := x.pos
  have c := x.cs
  rcases x.tree.compat p x.st with l|l|l|l
  · rw [sdiff_eq_empty_iff_subset.mpr l,card_empty] at k
    omega
  · have q := (x.tree.proper p).sub
    rw [card_sdiff_of_subset l] at k
    have r : s\T ∈ big s u m := mem_big.mpr ⟨sdiff_subset,x.tree.opp_pos p,by
      rw [card_sdiff_of_subset q];omega⟩
    rw [x.both y,mem_insert,mem_singleton] at r
    rcases r with w|w
    · obtain ⟨i,hi⟩ := (x.tree.proper x.st).1
      have h : i∈s\T := by rw [w];exact hi
      exact ((mem_sdiff.mp h).2 (l hi)).elim
    · exact .inl (by rw [← w,Finset.sdiff_sdiff_eq_self q])
  · have j := sdiff_eq_self_of_disjoint l
    rw [j] at k
    rcases x.side p (by omega) with d|d
    · have h' := card_le_card (show T ⊆ A\C from
        fun _ w => mem_sdiff.mpr ⟨d w,disjoint_left.mp l w⟩)
      rw [x.res_size x.mem] at h'
      omega
    · exact .inr ⟨d,k⟩
  · have r : s\C ⊆ T\C := fun _ w =>
      mem_sdiff.mpr ⟨(mem_union.mp (l (mem_sdiff.mp w).1)).resolve_right (mem_sdiff.mp w).2,
        (mem_sdiff.mp w).2⟩
    have i := card_le_card r
    rw [x.out_size] at i
    omega
theorem Major.second (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (g : Record → ℝ) : mix (s\C) W (restrict s u (s\C)) (b+b) g=
        (u D:ℝ)*nu ((A\C)∪(B\D)) W g+mix B W u (b+b) g := by
  have z := x.bt
  have a := x.pos
  have n : s\D ∉ B.powersetCard (b+b) := by
    intro h'
    have := (mem_powersetCard.mp h').2
    have := y.out_size
    omega
  have i : insert (s\D) (B.powersetCard (b+b)) ⊆ s.powerset := by
    intro T hT
    rcases mem_insert.mp hT with e|e
    · exact mem_powerset.mpr (by rw [e];exact sdiff_subset)
    · exact mem_powerset.mpr ((mem_powersetCard.mp e).1.trans y.sub)
  rw [mix_erase x.tree x.cs_sub (by omega) (by rw [x.out_size];omega)]
  have q (T : Finset α) (_ : T ∈ s.powerset) (off : T ∉ insert (s\D) (B.powersetCard (b+b))) :
      (if (T\C).card=b+b then (u T:ℝ)*nu (T\C) W g else 0)=0 := by
    split
    · rename_i hT
      have k : u T=0 := by
        by_contra h
        exact off (mem_insert.mpr ((x.possibilities y (Nat.pos_of_ne_zero h) hT).imp_right
          mem_powersetCard.mpr))
      simp [k]
    · rfl
  rw [← sum_subset i q,sum_insert n,x.mid y,x.mid_size y,if_pos rfl,x.tree.complement y.cs_sub]
  refine congrArg (_+·) (sum_congr rfl fun T ht => ?_)
  obtain ⟨k,l⟩ := mem_powersetCard.mp ht
  rw [sdiff_eq_self_of_disjoint (x.dis.symm.mono k x.subA),if_pos l]
end
section
-- Middle
theorem Major.double_cut (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (st : u C=u D) (g : Record → ℝ) :
    mix s W u (h+b) (cutTest (h+b) (b+b) (fun _ => g))-(u C:ℝ)*mix s W u (b+b) g=
      2*(u C:ℝ)^2*nu ((A\C)∪(B\D)) W g := by
  have k := x.pos
  have l := x.high
  have i := x.gap
  have z := (x.tree.on_subset (show s\C ⊆ s from sdiff_subset)).select (b+b) (by omega)
    (by rw [x.out_size];omega) g
  have r := (y.tree.on_subset (show s\D ⊆ s from sdiff_subset)).select (b+b) (by omega)
    (by rw [y.out_size];omega) g
  rw [x.out_size,x.second y] at z
  rw [y.out_size,y.second x,union_comm (B\D)] at r
  rw [x.double_out y,z,r,x.small_mix (by omega) (by omega),st]
  ring
theorem Major.mid_law (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (a : Major t A' B' C' V v h m b) (d : Major t B' A' D' V v h m b)
    (same : nu s W=nu t V) (st : u C=u D) (eq : u C=v C') (eq' : u D=v D') :
    nu ((A\C)∪(B\D)) W=nu ((A'\C')∪(B'\D')) V := by
  have k := x.pos
  have l := x.bt
  have n := x.same_n a.toHalves
  funext g
  have c : (0:ℝ)< u C := by exact_mod_cast x.st
  apply mul_left_cancel₀ (show 2*(u C:ℝ)^2 ≠ 0 by positivity)
  rw [← x.double_cut y st,x.mix_eq a.toHalves same,
    x.tree.transfer a.tree n same (b+b) (by omega) (by rw [x.full];omega),eq,
    a.double_cut d (by omega)]
theorem Good.induced (p : Good s W u) (z : 0< u A) (k : Proper B C)
    (h : A∩B=C) : 0< restrict s u B C := by
  rw [restrict,sumAt,if_pos k]
  have a := p.active A |>.mpr z
  have v := single_le_sum (f:=fun i => if id i∩B=C then u i else 0)
    (fun i (_ : i∈cuts s u) => Nat.zero_le _) a
  rw [id_eq,if_pos h] at v
  exact z.trans_le v
theorem Major.mid_compl (x : Major s A B C W u h m b) (_y : Major s B A D W u h m b) :
    ((A\C)∪(B\D))\(A\C)=B\D := by
  have d : Disjoint (A\C) (B\D) := x.dis.mono sdiff_subset sdiff_subset
  ext i
  have z : i∈B\D → i∉A\C := fun g => disjoint_left.mp d.symm g
  simp only [mem_sdiff (s:=(A\C)∪(B\D)),mem_union]
  tauto
theorem Major.bal_mid (x : Major s A B C W u h m b) (y : Major s B A D W u h m b) :
    Balanced ((A\C)∪(B\D)) (restrict s u ((A\C)∪(B\D))) (A\C) := by
  have i := x.res_size x.mem
  have j := x.mid_size y
  have n := x.pos
  refine ⟨x.tree.induced x.edge.1 ⟨x.res_nonempty x.mem,subset_union_left,
    fun h' => by have := card_le_card h';omega⟩ ?_,by omega⟩
  rw [inter_union_distrib_left,inter_eq_right.mpr sdiff_subset,
      disjoint_iff_inter_eq_empty.mp (x.dis.mono_right sdiff_subset),union_empty]
theorem Major.res_pair (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (a : Major t A' B' C' V v h m b) (d : Major t B' A' D' V v h m b)
    (same : nu s W=nu t V) (st : u C=u D) (eq : u C=v C') (eq' : u D=v D')
    (sum : F (A\C) u+F (B\D) u=F (A'\C') v+F (B'\D') v) :
    (F (A\C) u=F (A'\C') v ∧ F (B\D) u=F (B'\D') v) ∨
      (F (A\C) u=F (B'\D') v ∧ F (B\D) u=F (A'\C') v) := by
  have l := x.mid_law y a d same st eq eq'
  have m := (x.mid_size y).trans (a.mid_size d).symm
  have e := (x.tree.on_subset (x.mid_sub y)).edge_law (a.tree.on_subset (a.mid_sub d)) m l
    (x.bal_mid y) (a.bal_mid d)
  rw [x.mid_compl y,a.mid_compl d] at e
  have q := gen_pair b (x.res_size x.mem) (y.res_size y.mem) (a.res_size a.mem) (d.res_size d.mem) e
  have t := gen_eq m l
  rw [x.internal y,a.internal d,q,x.end_length a.toHalves same] at t
  have prod := mul_left_cancel₀ (Z_ne (v A')) (add_left_cancel t)
  apply BalancedDepth.pair _ _ _ _ sum
  linear_combination prod + sum
end
section
open RootBranch Polynomial
section
-- JointLabel
theorem Major.partition_depth (x : Major s A B C W u h m b) :
    Splits.D A u=profile (A\C) u+X^(u C)*Splits.D C u := by
  have g := x.join.left.toGrove
  have j : Splits.D A u= (∑ i ∈ C,(X:K)^value A u {i})+∑ i ∈ A\C,(X:K)^value A u {i} := by
    rw [← sum_union disjoint_sdiff_self_right,union_sdiff_of_subset x.subA]
    rfl
  rw [j,add_comm,Splits.D,profile,profile,mul_sum]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [x.within x.mem (singleton_subset_iff.mpr hi)]
  refine sum_congr rfl fun i hi => ?_
  have l := (g.beside (x.arm x.mem)).add g.empty (singleton_subset_iff.mpr hi) (empty_subset _)
  rw [union_empty,union_sdiff_of_subset x.subA,root_empty,add_zero,
      root_congr (s:=C) (fun _ sub => unstrip (x.big_proper x.mem) sub),
      root_stem x.st (singleton_subset_iff.mpr hi) (singleton_nonempty _)] at l
  rw [value,l,pow_add]
def ResidualPair (A B C D : Finset α) (u : Lengths α) (A' B' C' D' : Finset β) (v : Lengths β) :=
  (F (A\C) u=F (A'\C') v ∧ F (B\D) u=F (B'\D') v) ∨
    (F (A\C) u=F (B'\D') v ∧ F (B\D) u=F (A'\C') v)
structure Doubles (s A B C D : Finset α) (W u : Lengths α)
    (t A' B' C' D' : Finset β) (V v : Lengths β) (h m b : ℕ) : Prop where
  k : Paired s A B W u t A' B' V v h m b
  x : Major s A B C W u h m b
  y : Major s B A D W u h m b
  a : Major t A' B' C' V v h m b
  d : Major t B' A' D' V v h m b
  st : u C=u D
  eq : u C=v C'
  eq' : u D=v D'
  pair : ResidualPair A B C D u A' B' C' D' v
variable (k : Doubles s A B C D W u t A' B' C' D' V v h m b)
include k
theorem Doubles.flip : Doubles s B A D C W u t B' A' D' C' V v h m b := by
  refine ⟨k.k.flip,k.y,k.x,k.d,k.a,k.st.symm,k.eq',k.eq,?_⟩
  exact Or.imp And.symm And.symm k.pair
theorem Doubles.total :
    F (A\C) u+F (B\D) u=F (A'\C') v+F (B'\D') v := by
  rcases k.pair with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r]
  · rw [l,r,add_comm]
theorem Doubles.ordinary [Nonempty β] :
    gen (A\C) W+gen (B\D) W=gen (A'\C') V+gen (B'\D') V := by
  have i := k.x.residual k.x.mem
  have j := k.y.residual k.y.mem
  have f := k.a.residual k.a.mem
  have g := k.d.residual k.d.mem
  rcases k.pair with ⟨l,r⟩|⟨l,r⟩
  · rw [i.from_root f l,j.from_root g r]
  · rw [i.from_root g l,j.from_root f r,add_comm]
theorem Doubles.cross_sum [Nonempty β] :
    crossing A B C u+crossing B A D u=crossing A' B' C' v+crossing B' A' D' v := by
  have r := k.x.gen_out k.y k.a k.d k.k.same
  rw [← k.eq,← k.eq',← k.st,← mul_add,← mul_add] at r
  have l := mul_left_cancel₀ (show (u C:P)≠0 by exact_mod_cast k.x.st.ne') r
  rw [k.x.exterior,k.y.exterior,k.a.exterior,k.d.exterior,
    ← gen_eq (k.x.size.trans k.a.size.symm) k.k.left,
    ← gen_eq (k.y.size.trans k.d.size.symm) k.k.right,
    k.x.central,k.a.central,← k.x.end_length k.a.toHalves k.k.same] at l
  apply mul_left_cancel₀ (Z_ne (u A))
  unfold crossing
  linear_combination l - k.ordinary
theorem Doubles.res_depth [Nonempty β] : profile (A\C) u=profile (A'\C') v := by
  have l := congrArg (fun P => row P 1) k.total
  simp only [row_add,row_F] at l
  have r := congrArg (fun P => row P 2) k.cross_sum
  simp only [row_add,crossing,child,row_nonempty2] at r
  have g := k.k.dx
  have d1 := k.k.dy
  unfold Splits.D at g d1
  rw [← g,← d1] at r
  exact (JointProduct.label _ _ _ _ _ _ k.k.ne l r).1
theorem Doubles.cut_depth [Nonempty β] : Splits.D C u=Splits.D C' v := by
  have l := k.k.dx
  rw [k.x.partition_depth,k.a.partition_depth,k.res_depth,k.eq] at l
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) (add_left_cancel l)
end
end
section
open DepthCut
section
-- DepthMix
theorem Good.mark_side (p : Good s W u) (k : 0< u C) (f : ℕ → ℝ) :
    branch s (s\C) (val W) (u C) (invTest (u C) f) = depthCount C u f := by
  unfold branch depthCount
  rw [Finset.sdiff_sdiff_eq_self (p.proper k).sub]
  refine sum_congr rfl fun i hi => ?_
  let d := root C (strip C u) {i}
  have h : val W (insert i (s\C))-val W (s\C) = ((u C+d:ℕ):ℝ) := by
    have r := p.restored (p.proper k) (singleton_subset_iff.mpr hi)
    rw [union_comm,singleton_union,root_stem k (singleton_subset_iff.mpr hi) (singleton_nonempty _)] at r
    rw [val,val,r,Nat.cast_add,add_sub_cancel_left]
  rw [h,show ((u C+d:ℕ):ℝ)-(u C:ℝ)=(d:ℝ) by rw [Nat.cast_add,add_sub_cancel_left]]
  simp only [invTest,Nat.floor_natCast]
  exact invert _ k _ _
def Consistent (s : Finset α) (u : Lengths α) (m e : ℕ) :=
  ∀ C ∈ big s u m, u C=e
def depthOut (s : Finset α) (W u : Lengths α) (m : ℕ) (f : ℕ → ℝ) (g : Record → ℝ) :=
  ∑ T ∈ big s u m,depthCount T u f*nu (s\T) W g
theorem Good.depth_read {e : ℕ} (p : Good s W u) (le : m≤ s.card) (q : Consistent s u m e)
    (f : ℕ → ℝ) (g : Record → ℝ) :
    selected s (val W) (cuts s u) id (val u) (s.card-m) (invTest e f) (fun _ => g)=
      ((s.card-m).factorial:ℝ)*depthOut s W u m f g := by
  unfold selected depthOut
  rw [p.opposite_sum rfl le _ (by
    intro T sub _ w
    rw [p.bound sub,w]
    simp [branch]),mul_sum]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨sub,k,c⟩ := mem_big.mp hT
  rw [p.bound sdiff_subset,p.complement sub,← q T hT,p.mark_side k,integrate,
    card_sdiff_of_subset sub,c]
  ring
theorem Good.depth_transfer {e : ℕ} (p : Good s W u) (q : Good t V v)
    (n : s.card=t.card) (same : nu s W=nu t V)
    (lt : m< s.card) (two : 2≤ m) (a : Consistent s u m e) (d : Consistent t v m e)
    (f : ℕ → ℝ) (g : Record → ℝ) : depthOut s W u m f g=depthOut t V v m f g := by
  have r : selected s (val W) (cuts s u) id (val u) (s.card-m)=
      selected t (val V) (cuts t v) id (val v) (s.card-m) :=
    DepthCut.transfer p.fit q.fit p.lam q.lam n ((same_nu n).mpr same) (s.card-m)
      (by omega) (by omega)
  have z := p.depth_read lt.le a f g
  rw [r,n,q.depth_read (by omega) d] at z
  exact (mul_left_cancel₀ (fact_ne _) z).symm
theorem Major.consistent (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    {e : ℕ} (l : u C=e) (r : u D=e) : Consistent s u m e := by
  intro T hT
  rw [x.both y,mem_insert,mem_singleton] at hT
  rcases hT with f|f
  · rw [f,l]
  · rw [f,r]
theorem Major.read_out (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (f : ℕ → ℝ) (g : Record → ℝ) :
    depthOut s W u m f g=depthCount C u f*nu (s\C) W g+depthCount D u f*nu (s\D) W g := by
  rw [depthOut,x.both y,sum_pair (x.diff y)]
theorem Major.exterior_law (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (a : Major t A' B' C' V v h m b) (d : Major t B' A' D' V v h m b)
    (same : nu s W=nu t V) (st : u C=u D) (eq : u C=v C') (eq' : u D=v D')
    (l : Splits.D C u=Splits.D C' v) (r : Splits.D D u=Splits.D D' v)
    (ne : Splits.D C u≠Splits.D D u) : nu (s\C) W=nu (t\C') V := by
  obtain ⟨j,hj⟩ : ∃ j,(Splits.D C u).coeff j ≠ (Splits.D D u).coeff j := by
    by_contra! z
    exact ne (Polynomial.ext z)
  have n : ((Splits.D C u).coeff j:ℝ) ≠ ((Splits.D D u).coeff j:ℝ) :=
    fun e => hj (Rat.cast_injective e)
  have i := x.pos
  have o := x.high
  have w := x.peak.minor
  funext g
  have z := x.tree.depth_transfer a.tree (x.same_n a.toHalves) same (m:=m) (by omega)
    (by omega) (x.consistent y rfl st.symm) (a.consistent d eq.symm (by omega))
    (fun k => if k=j then 1 else 0) g
  rw [x.read_out y,a.read_out d] at z
  simp only [D_count,← l,← r] at z
  have b := congrFun (x.mix_eq a.toHalves same) g
  rw [x.double_out y,a.double_out d,← eq,← eq',← st,← mul_add,← mul_add] at b
  have t : (u C:ℝ)≠0 := by exact_mod_cast x.st.ne'
  exact (BalancedDepth.recover_half _ _ _ _ _ _ n.symm (mul_left_cancel₀ t b) (by linarith)).1
end
end
section
open RootBranch Polynomial JointProduct
section
-- JointPositions
def rawPart (A : Finset α) (u : Lengths α) : P := (child A u-1).comp (X+1)
def zp (i : ℕ) : K := (1+X)^i
def moving (U V : P) (l i : ℕ) := position U V (Z l*(U*V)) (zp i) (zp (l-i))
theorem raw_top (n : A.card=h) (p : 0< h) (u : Lengths α) :
    (rawPart A u).coeff h=zp (anchor A u) := by
  rw [rawPart,sub_comp,one_comp,coeff_sub,coeff_one,if_neg p.ne',sub_zero,child,F,gen_coeff,
    ← n,powersetCard_self,sum_singleton]
  rfl
theorem zp_ne (i : ℕ) : zp i≠0 := fun w => Z_ne i (by rw [Z,show ((1+X)^i:K)=0 from w,map_zero])
theorem raw_one (A : Finset α) (u : Lengths α) :
    (rawPart A u).coeff 1=(Splits.D A u).comp (X+1) := by
  rw [rawPart,sub_comp,one_comp,coeff_sub,coeff_one,if_neg (by decide : (1:ℕ)≠0),sub_zero]
  rw [Splits.D,← row_F,row,comp_assoc,sub_comp,X_comp,one_comp,add_sub_cancel_right,comp_X]
  rfl
theorem D_ne_zero (n : A.Nonempty) (u : Lengths α) : Splits.D A u ≠ 0 := by
  intro z
  have a := congrArg (fun t : K => t.eval 1) z
  simp only [Splits.D,profile,eval_finsetSum,eval_pow,eval_X,one_pow,eval_zero,
    sum_const,nsmul_eq_mul,mul_one] at a
  exact n.ne_empty (card_eq_zero.mp (Nat.cast_injective (R:=ℚ) (a.trans Nat.cast_zero.symm)))
theorem raw_one_ne (n : A.Nonempty) (u : Lengths α) : (rawPart A u).coeff 1≠0 := by
  rw [raw_one]
  intro e
  have g := congrArg (fun p : K => p.comp (X-1)) e
  apply D_ne_zero n u
  simpa [comp_assoc,add_comp] using g
theorem AtPlace.raw {l i : ℕ} (k : AtPlace A u m C' D' v l i) :
    rawPart A u=moving (rawPart C' v) (rawPart D' v) l i := by
  have e : Z l=Z i*Z (l-i) := by rw [← Z_add,Nat.add_sub_of_le k.1]
  rw [rawPart,k.2.1,across,moving,position,e,rawPart,rawPart]
  simp only [Z,zp,sub_comp,add_comp,mul_comp,one_comp,C_comp]
  ring
theorem moving_first {U V : P} {l i j : ℕ}
    (p : (moving U V l i).coeff 1=(moving U V l j).coeff 1) :
    zp i*U.coeff 1+zp (l-i)*V.coeff 1=zp j*U.coeff 1+zp (l-j)*V.coeff 1 := by
  simp only [moving,position,coeff_add,coeff_C_mul] at p
  exact add_right_cancel p
theorem raw_injective (e : rawPart A u=rawPart A' v) : child A u=child A' v := by
  have g := congrArg (fun p : P => p.comp (X-1)) e
  simpa [rawPart,comp_assoc,add_comp] using g
theorem Paired.on_diagonal [Nonempty β]
    (k : Paired s A B W u t A' B' V v h m b) (eq : nu A W=nu B W)
    {l i j i' j' : ℕ} (nn : D.Nonempty)
    (a : AtPlace A u m C D u l i) (d : AtPlace B u m C D u l j)
    (a' : AtPlace A' v m C D u l i') (d' : AtPlace B' v m C D u l j') :
    Same s u t v := by
  have first : (rawPart A u).coeff 1=(rawPart A' v).coeff 1 := by rw [raw_one,raw_one,k.dx]
  have second : (rawPart B u).coeff 1=(rawPart B' v).coeff 1 := by rw [raw_one,raw_one,k.dy]
  have prod : rawPart A u*rawPart B u=rawPart A' v*rawPart B' v := by
    simp only [rawPart,← mul_comp,k.p.product k.q k.same]
  have hpos : 0< h := k.p.pos.trans k.p.bt
  have y := raw_top k.p.flip.size hpos u
  have z := raw_top k.q.size hpos v
  have c : anchor B u=anchor A' v := by
    have j := total_observed (k.p.flip.size.trans k.q.size.symm) (eq.symm.trans k.left)
    rw [k.p.flip.halfspan,k.q.halfspan] at j
    exact j
  rw [a.raw,a'.raw] at first
  rw [d.raw,d'.raw] at second
  rw [a.raw,d.raw,a'.raw,d'.raw] at prod
  rw [d.raw,c] at y
  rw [a'.raw] at z
  have r := two_positions _ _ _ _ _ _ _ _ _ _ _ _ _ (raw_one_ne nn u)
    (moving_first first) (moving_first second) prod h _ (zp_ne _) y z
  rcases r with e|e
  · exact k.p.by_one k.q k.same (raw_injective (a.raw.trans (e.1.trans a'.raw.symm)))
  · exact k.p.by_one k.q.flip k.same (raw_injective (a.raw.trans (e.1.trans d'.raw.symm)))
end
end
section
open Polynomial RootBranch
section
-- ExteriorDegree
theorem part_degree (n : A.Nonempty) (u : Lengths α) :
    (F A u-1).natDegree=A.card := by
  rw [natDegree_sub_eq_left_of_natDegree_lt,F_degree]
  rw [natDegree_one,F_degree]
  exact card_pos.mpr n
theorem degree_Z_mul (e : ℕ) (L : P) : (Z e*L).natDegree=L.natDegree := by
  exact natDegree_C_mul (p:=L) (zp_ne e)
theorem Halves.child_short (p : Halves s A B W u h m b) (q : Halves t A' B' V v h m b)
    (eq : nu A W=nu A' V) : (child A u-child A' v).natDegree≤ m := by
  have r := p.join.left.short p.bound
  have d := q.join.left.short q.bound
  rw [gen_eq (p.size.trans q.size.symm) eq] at r
  rw [show child A u-child A' v=(F A (strip A u)-gen A' V)-(F A' (strip A' v)-gen A' V)
    by unfold child;ring]
  exact (natDegree_sub_le _ _).trans (max_le r d)
theorem Major.res_from_exterior (x : Major s A B C W u h m b) (a : Major t A' B' C' V v h m b)
    (same : nu s W=nu t V) (right : nu B W=nu B' V)
    (out : gen (s\C) W=gen (t\C') V) : F (A\C) u=F (A'\C') v := by
  rw [x.exterior,a.exterior,← gen_eq (x.flip.size.trans a.flip.size.symm) right,
    ← x.end_length a.toHalves same] at out
  have r : Z (u A)*((F (A\C) u-F (A'\C') v)*(child B u-1))=
      gen (A'\C') V-gen (A\C) W+
        Z (u A)*((F (A'\C') v-1)*(child B' v-child B u)) := by
    linear_combination out
  have n := (x.tree.proper x.flip.edge.1).1
  have bnd : (Z (u A)*((F (A\C) u-F (A'\C') v)*(child B u-1))).natDegree≤ h := by
    rw [r]
    apply natDegree_add_le _ _ |>.trans
    apply max_le
    · apply natDegree_sub_le _ _ |>.trans
      rw [gen_exact,gen_exact,x.res_size x.mem,a.res_size a.mem,max_self]
      exact x.bt.le
    · rw [degree_Z_mul]
      apply natDegree_mul_le.trans
      rw [part_degree (a.res_nonempty a.mem),a.res_size a.mem,← x.gap,add_comm b]
      exact Nat.add_le_add_right (a.flip.child_short x.flip right.symm) b
  apply sub_eq_zero.mp
  by_contra k
  rw [degree_Z_mul,child,natDegree_mul k (nonunit n _),part_degree n,x.flip.size] at bnd
  have j := eq_C_of_natDegree_eq_zero (p:=F (A\C) u-F (A'\C') v) (by omega)
  have z : (F (A\C) u-F (A'\C') v).eval 1=0 := by
    rw [eval_sub,(F_normal _ _).value,(F_normal _ _).value,sub_self]
  rw [j,eval_C] at z
  exact k (by rw [j,z,map_zero])
theorem Major.labelled [Nonempty β] (x : Major s A B C W u h m b) (a : Major t A' B' C' V v h m b)
    (same : nu s W=nu t V) (right : nu B W=nu B' V)
    (out : nu (s\C) W=nu (t\C') V) : Same s u t v := by
  have j := gen_eq (x.out_size.trans a.out_size.symm) out
  exact x.same_exterior a same right (x.res_from_exterior a same right j) j
end
section
variable (k : Doubles s A B C D W u t A' B' C' D' V v h m b)
include k
section
-- Assignment
theorem Doubles.score (eq : Splits.D C u=Splits.D D u) :
    profile (A\C) u*Splits.D B u≠profile (B\D) u*Splits.D A u := by
  refine JointProduct.equal_mark _ _ _ _ (X^(u C)*Splits.D C u) k.k.ne
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) (D_ne_zero (k.x.tree.proper k.x.st).1 u))
    k.x.partition_depth ?_
  rw [k.st,eq,k.y.partition_depth]
theorem Doubles.indexed [Nonempty β] (eq : Splits.D C u=Splits.D D u) :
    F (A\C) u=F (A'\C') v ∧ F (B\D) u=F (B'\D') v := by
  rcases k.pair with z|⟨l,r⟩
  · exact z
  have j := congrArg (fun P => row P 1) r
  simp only [row_F] at j
  have h := k.k.ne
  rw [k.x.partition_depth,k.y.partition_depth,k.st,eq,k.res_depth,j] at h
  exact (h rfl).elim
theorem Doubles.finish [Nonempty β] : Same s u t v := by
  by_cases z : Splits.D C u=Splits.D D u
  · obtain ⟨l,r⟩ := k.indexed z
    have w := k.cross_sum
    unfold crossing at w
    rw [← l,← r] at w
    have tag : row ((F (A\C) u-1)*(child B u-1)) 2≠row ((F (B\D) u-1)*(child A' v-1)) 2 := by
      rw [child,child,row_nonempty2,row_nonempty2]
      change profile (A\C) u*Splits.D B u≠profile (B\D) u*Splits.D A' v
      rw [← k.k.dx]
      exact k.score z
    have h' := JointProduct.scored (fun P => row P 2) _ _ _ _ _ _
      (nonunit (k.x.res_nonempty k.x.mem) u) (nonunit (k.y.res_nonempty k.y.mem) u)
      (k.x.product k.a.toHalves k.k.same) w tag
    exact k.x.by_one k.a.toHalves k.k.same (sub_left_inj.mp h'.1)
  · have h' := k.x.exterior_law k.y k.a k.d k.k.same k.st k.eq k.eq'
      k.cut_depth k.flip.cut_depth z
    exact k.x.labelled k.a k.k.same k.k.right h'
end
end
end
section
open RootBranch EdgeLoss
variable {e l i j : ℕ}
section
-- Reflection
theorem MapOn.self (A : Finset α) (u : Lengths α) : MapOn A u A u id :=
  ⟨fun _ _ _ _ k => k,by simp,by simp⟩
theorem reflect_of_lt (p : 0< e) (lt : i< j) (hj : j≤ l)
    (n : C.card=m) (d : D.card=m) (pos : 0< m)
    (k : ∀ x a,response e l (anchor C u) (anchor D u) i (packetFn C u a) (packetFn D u a) x =
      response e l (anchor C u) (anchor D u) j (packetFn C u a) (packetFn D u a) x) :
    across (child C u) (child D u) l i=across (child C u) (child D u) l j := by
  obtain ⟨e,h,g⟩ := endpoints (unitTest m) (packetFn C u) (packetFn D u)
    (u:=(anchor C u:ℝ)) (v:=(anchor D u:ℝ)) (e:=(e:ℝ)) (s:=(i:ℝ)) (r:=(j:ℝ)) (l:=(l:ℝ))
    (by exact_mod_cast p) (Nat.cast_nonneg _) (by exact_mod_cast lt) (by exact_mod_cast hj)
    (instances_mass n pos _) (instances_mass d pos _) k
  have a : i+j=l := by exact_mod_cast e
  have b : child C u=child D u := F_instances (Nat.cast_injective (R:=ℝ) h) g
  rw [across,across,b,show l-i=j by omega,show l-j=i by omega,mul_comm]
theorem reflect_equal (p : 0< e) (hi : i≤ l) (hj : j≤ l)
    (n : C.card=m) (d : D.card=m) (pos : 0< m)
    (k : ∀ x a,response e l (anchor C u) (anchor D u) i (packetFn C u a) (packetFn D u a) x =
      response e l (anchor C u) (anchor D u) j (packetFn C u a) (packetFn D u a) x) :
    across (child C u) (child D u) l i=across (child C u) (child D u) l j := by
  rcases lt_trichotomy i j with z|z|z
  · exact reflect_of_lt p z hj n d pos k
  · rw [z]
  · exact (reflect_of_lt p z hi n d pos (fun x a => (k x a).symm)).symm
theorem Paired.off_diagonal (k : Paired s A B W u t A' B' V v h m b)
    (low : m≤ b) (ne : nu A W≠nu B W)
    (x : Balanced A (restrict s u A) C)
    {f : α → β} (a : MapOn A (restrict s u A) A' (restrict t v A') f) :
    child A u=child A' v := by
  have g := k.p.placed low
  obtain ⟨i,hi,pi,si⟩ := g.coordinates g x (MapOn.self _ _)
  obtain ⟨j,hj,pj,sj⟩ := g.coordinates (k.q.placed low) x a
  rw [pi,pj]
  refine reflect_equal k.p.edge.1 hi hj (g.internal_size x)
    (g.internal_size (g.good.bisect x)) k.p.peak.pos ?_
  intro ξ a
  rw [← si,← sj,k.read ne (spot_open _ _)]
end
end
section
variable [Nonempty α] [Nonempty β]
section
-- LowBranch
theorem Paired.low (k : Paired s A B W u t A' B' V v h m b)
    (low : m≤ b) (ih : Recover h) : Same s u t v := by
  obtain ⟨f,a⟩ := k.p.small_map k.q ih k.left
  have g := k.p.placed low
  by_cases c : Central A (restrict s u A)
  · exact k.p.by_one k.q k.same (g.common_center (k.q.placed low) c k.left a)
  unfold Central at c
  push Not at c
  obtain ⟨C,x⟩ := c
  by_cases eq : nu A W=nu B W
  · obtain ⟨i,hi⟩ := g.coordinates g x (MapOn.self _ _)
    obtain ⟨i',hi'⟩ := g.coordinates (k.q.placed low) x a
    obtain ⟨_,d⟩ := k.p.small_map k.p.flip ih eq
    obtain ⟨_,e⟩ := k.p.small_map k.q.flip ih (eq.trans k.right)
    obtain ⟨j,hj⟩ := g.coordinates (k.p.flip.placed low) x d
    obtain ⟨j',hj'⟩ := g.coordinates (k.q.flip.placed low) x e
    exact k.on_diagonal eq (g.good.proper x.1).opp.1 hi hj hi' hj'
  · exact k.p.by_one k.q k.same (k.off_diagonal low eq x a)
theorem balanced_step (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (g : Halves s A B W u h m b) (ih : Recover h)
    (high : ∀ A' B', Paired s A B W u t A' B' V v h m b → b< m → Same s u t v) :
    Same s u t v := by
  by_cases z : Splits.D A u=Splits.D B u
  · rw [g.right] at z
    exact p.equal_depths q n same g.many g.edge z
  obtain ⟨a,e,dx,dy⟩ := p.match_depths q n same g.many g.edge
  have x := g.peak.transfer p q n same
  have sz : a.card=h := by have := g.full;have := e.2;omega
  have f : Halves t a (t\a) V v h m b := ⟨q,e,rfl,x,sz,g.gap⟩
  have j := p.match_records q n same g.many g.edge e dx dy (by rw [← g.right];exact z)
  rw [← g.right] at dy j
  have k : Paired s A B W u t a (t\a) V v h m b := ⟨g,f,same,dx,dy,z,j.1,j.2⟩
  rcases le_or_gt m b with l|l
  · exact k.low l ih
  · exact high _ _ k l
end
end
section
-- BalancedStep
theorem Halves.dichotomy (p : Halves s A B W u h m b) (z : b< m) :
    (∃ C, Major s A B C W u h m b) ∨ (big A u m=∅ ∧ ∃ D, Major s B A D W u h m b) := by
  rcases (big A u m).eq_empty_or_nonempty with k|⟨C,a⟩
  · have r := p.peak.seen
    rw [p.split_big,k,empty_union] at r
    obtain ⟨D,d⟩ := r
    exact .inr ⟨k,D,p.flip,z,d⟩
  · exact .inl ⟨C,p,z,a⟩
variable [Nonempty β]
theorem Paired.matched (k : Paired s A B W u t A' B' V v h m b)
    (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (a : Major t A' B' C' V v h m b) (d : Major t B' A' D' V v h m b)
    (g : Matched A B C D u A' B' C' D' v) : Same s u t v := by
  obtain ⟨l,r,g⟩ := g
  by_cases z : u C=u D
  · have w : ResidualPair A B C D u A' B' C' D' v := by
      rcases g with eq|⟨_,q⟩
      · exact .inl eq
      · exact x.res_pair y a d k.same z l r q
    exact Doubles.finish ⟨k,x,y,a,d,z,l,r,w⟩
  · obtain ⟨p,q⟩ := g.resolve_right (fun e => z e.1)
    exact x.distinct y a d k.same k.left k.right l r p q z
theorem Paired.permuted (k : Paired s A B W u t A' B' V v h m b)
    (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (a : Major t A' B' C' V v h m b) (d : Major t B' A' D' V v h m b)
    (g : Matched A B C D u B' A' D' C' v) (same : nu A W=nu B W) : Same s u t v := by
  obtain ⟨l,r,g⟩ := g
  by_cases z : u C=u D
  · refine k.matched x y a d ⟨z.trans r,z.symm.trans l,.inr ⟨z,?_⟩⟩
    rw [add_comm (F (A'\C') v)]
    rcases g with ⟨p,q⟩|⟨_,q⟩
    · rw [p,q]
    · exact q
  · obtain ⟨p,q⟩ := g.resolve_right (fun e => z e.1)
    exact x.distinct y d a k.same (same.trans k.right) (same.symm.trans k.left) l r p q z
theorem Paired.distinct_laws (k : Paired s A B W u t A' B' V v h m b)
    (x : Major s A B C W u h m b) (ne : nu A W≠nu B W) : Same s u t v := by
  obtain ⟨_,a,l,g⟩ := k.has_other x ne
  rcases (big B u m).eq_empty_or_nonempty with z|⟨D,w⟩
  · have missing : big B' v m=∅ := by
      by_contra q
      obtain ⟨D',p⟩ := nonempty_iff_ne_empty.mpr q
      have d : Major t B' A' D' V v h m b := ⟨k.q.flip,x.high,p⟩
      exact x.exclusive a d k.same k.left k.right z
    exact x.single a k.same k.right z missing g
  · have y : Major s B A D W u h m b := ⟨k.p.flip,x.high,w⟩
    obtain ⟨_,d,r,j⟩ := k.flip.has_other y ne.symm
    exact k.matched x y a d ⟨l,r,.inl ⟨g,j⟩⟩
theorem Paired.equal_laws (k : Paired s A B W u t A' B' V v h m b)
    (x : Major s A B C W u h m b) (eq : nu A W=nu B W) : Same s u t v := by
  rcases k.q.dichotomy x.high with ⟨_,a⟩|⟨w,_,a⟩
  · rcases (big B u m).eq_empty_or_nonempty with z|⟨D,j⟩
    · rcases (big B' v m).eq_empty_or_nonempty with f|⟨_,r⟩
      · exact x.single a k.same k.right z f (x.single_pair a k.same k.left k.right z f)
      · exact (x.exclusive a ⟨k.q.flip,x.high,r⟩ k.same k.left k.right z).elim
    · have y : Major s B A D W u h m b := ⟨k.p.flip,x.high,j⟩
      rcases (big B' v m).eq_empty_or_nonempty with f|⟨D',r⟩
      · exact (a.exclusive x y k.same.symm k.left.symm k.right.symm f).elim
      · have d : Major t B' A' D' V v h m b := ⟨k.q.flip,x.high,r⟩
        rcases x.match_both y a d k.same k.left k.right with q|q
        · exact k.matched x y a d q
        · exact k.permuted x y a d q eq
  · have l := eq.trans k.right
    have r := eq.symm.trans k.left
    rcases (big B u m).eq_empty_or_nonempty with z|⟨D,j⟩
    · exact x.single a k.same r z w (x.single_pair a k.same l r z w)
    · have y : Major s B A D W u h m b := ⟨k.p.flip,x.high,j⟩
      exact (a.exclusive x y k.same.symm l.symm r.symm w).elim
theorem Paired.with_large (k : Paired s A B W u t A' B' V v h m b)
    (x : Major s A B C W u h m b) : Same s u t v := by
  by_cases l : nu A W=nu B W
  · exact k.equal_laws x l
  · exact k.distinct_laws x l
theorem Paired.high (k : Paired s A B W u t A' B' V v h m b) (l : b< m) : Same s u t v := by
  rcases k.p.dichotomy l with ⟨_,x⟩|⟨_,_,x⟩
  · exact k.with_large x
  · exact k.flip.with_large x
theorem Good.balanced_step [Nonempty α] (p : Good s W u) (q : Good t V v)
    (n : s.card=t.card) (same : nu s W=nu t V) (e : Balanced s u A)
    (many : 2< s.card) (ih : Recover A.card) : Same s u t v := by
  obtain ⟨m,x⟩ := p.peak many
  have l := x.minor
  have i := e.2
  have k : Halves s A (s\A) W u A.card m (A.card-m) := ⟨p,e,rfl,x,rfl,by omega⟩
  exact Splits.balanced_step p q n same k ih fun _ _ a => a.high
end
end
end Splits
end
-- PermutationLaw
section
open Finset UniformOrders FirstCut
open scoped ENNReal
namespace PermutationLaw
noncomputable section
section Probability
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
theorem fiber [DecidableEq Z] (f : X → Z) (z : Z) :
    (PMF.map f (PMF.uniformOfFintype X)) z * (Fintype.card X : ℝ≥0∞) =
      ((univ.filter (fun x => f x = z)).card : ℝ≥0∞) := by
  rw [PMF.map_apply,tsum_fintype]
  have nz : (Fintype.card X : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ne := ENNReal.natCast_ne_top (Fintype.card X)
  trans (∑ x, if f x = z then (Fintype.card X : ℝ≥0∞)⁻¹ else 0) * (Fintype.card X : ℝ≥0∞)
  · apply congrArg (· * (Fintype.card X : ℝ≥0∞))
    refine sum_congr rfl fun x _ => ?_
    by_cases h : z=f x
    · simp [h, PMF.uniformOfFintype_apply]
    · simp [h,Ne.symm h]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_assoc,ENNReal.inv_mul_cancel nz ne,mul_one]
theorem total (f : X → Z) (g : Y → Z) (n : Fintype.card X = Fintype.card Y)
    (dist : PMF.map f (PMF.uniformOfFintype X)=PMF.map g (PMF.uniformOfFintype Y))
    (w : Z → ℝ) : ∑ x, w (f x) = ∑ y, w (g y) := by
  classical
  let S := univ.image f ∪ univ.image g
  have m : ∀ x ∈ univ, f x ∈ S := fun x _ => mem_union_left _ (mem_image_of_mem _ (mem_univ x))
  have k : ∀ y ∈ univ, g y ∈ S := fun y _ => mem_union_right _ (mem_image_of_mem _ (mem_univ y))
  rw [← sum_fiberwise_of_maps_to m,← sum_fiberwise_of_maps_to k]
  refine sum_congr rfl fun z _ => ?_
  have a := fiber f z
  rw [dist,n,fiber g] at a
  have b := congrArg ENNReal.toReal a
  simp only [ENNReal.toReal_natCast] at b
  calc
    _ = ∑ _ ∈ univ.filter (fun x => f x = z), w z := by
      refine sum_congr rfl fun x h => ?_
      rw [(mem_filter.mp h).2]
    _ = ∑ _ ∈ univ.filter (fun y => g y = z), w z := by
      rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,b]
    _ = _ := by
      refine sum_congr rfl fun y h => ?_
      rw [(mem_filter.mp h).2]
theorem lengths (f : X → List ℝ) (g : Y → List ℝ) (m n : ℕ)
    (u : ∀ x, (f x).length=m) (v : ∀ y, (g y).length=n)
    (law : PMF.map f (PMF.uniformOfFintype X) = PMF.map g (PMF.uniformOfFintype Y)) :
    m=n := by
  let x := Classical.arbitrary X
  have h : f x ∈ (PMF.map f (PMF.uniformOfFintype X)).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨x,PMF.mem_support_uniformOfFintype x,rfl⟩
  rw [law,PMF.mem_support_map_iff] at h
  obtain ⟨y,_,e⟩ := h
  exact (u x).symm.trans ((congrArg List.length e).symm.trans (v y))
end Probability
variable {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
abbrev Ordering (α : Type) [Fintype α] := Fin (Fintype.card α) ≃ α
def seq (σ : Ordering α) := List.ofFn (fun i => σ i)
theorem seq_mem (σ : Ordering α) : seq σ ∈ orders univ := by
  rw [UniformOrders.mem,seq,List.nodup_ofFn]
  refine ⟨σ.injective,?_⟩
  ext x
  simp only [List.mem_toFinset,List.mem_ofFn,mem_univ,iff_true]
  exact σ.surjective x
theorem number (α : Type) [DecidableEq α] [Fintype α] :
    Fintype.card (Ordering α) = (Fintype.card α).factorial := by
  rw [Fintype.card_equiv (Fintype.equivFin α).symm,Fintype.card_fin]
theorem bijections (f : List α → ℝ) :
    (∑ σ : Ordering α, f (seq σ)) = ∑ v ∈ orders (univ : Finset α), f v := by
  have m : Set.MapsTo (seq (α:=α)) (↑(univ : Finset (Ordering α)))
      (↑(orders (univ : Finset α))) := by
    intro i _
    exact seq_mem i
  have i : Set.InjOn (seq (α:=α)) (↑(univ : Finset (Ordering α))) := by
    intro a _ b _ h
    have e := List.ofFn_inj.mp h
    exact Equiv.ext (congrFun e)
  have n : (orders (univ : Finset α)).card ≤ (univ : Finset (Ordering α)).card := by
    rw [UniformOrders.card,card_univ,card_univ,number]
  have onto := surjOn_of_injOn_of_card_le (seq (α:=α)) m i n
  refine sum_bij (fun σ _ => seq σ) (fun a _ => seq_mem a) ?_ ?_ (fun _ _ => rfl)
  · exact fun a ha b hb h => i ha hb h
  · intro b hb
    obtain ⟨a,ha,h⟩ := onto hb
    exact ⟨a,ha,h⟩
def listForm (n : ℕ) (r : Record) := (List.range' 2 (n-1)).map r
def data (W : Finset α → ℝ) (σ : Ordering α) :=
  listForm (Fintype.card α) (trace W (seq σ))
def pad (n : ℕ) (l : List ℝ) : Record := fun k =>
  if k< 2 then 0 else l[min k n-2]?.getD 0
def Tiny (W : Finset α → ℝ) := ∀ s : Finset α, s.card ≤ 1 → W s=0
theorem restore {W : Finset α → ℝ} (tiny : Tiny W) (n : 2 ≤ Fintype.card α)
    (σ : Ordering α) : pad (Fintype.card α) (data W σ)=trace W (seq σ) := by
  have len0 : (seq σ).length=Fintype.card α := List.length_ofFn
  funext k
  unfold pad
  by_cases h : k< 2
  · rw [if_pos h,trace]
    symm
    apply tiny
    have e := List.toFinset_card_le ((seq σ).take k)
    rw [List.length_take] at e
    omega
  · rw [if_neg h]
    have a : min k (Fintype.card α)-2 < (List.range' 2 (Fintype.card α-1)).length := by
      rw [List.length_range'];omega
    unfold data listForm
    rw [List.getElem?_eq_getElem (by rwa [List.length_map]),
      List.getElem_map, List.getElem_range',one_mul,
      show 2+(min k (Fintype.card α)-2)=min k (Fintype.card α) by omega]
    simp only [Option.getD_some,trace]
    rcases le_total k (Fintype.card α) with u|u
    · rw [min_eq_left u]
    · rw [min_eq_right u,← len0,List.take_length,List.take_of_length_le (by omega : (seq σ).length≤ k)]
def distribution (W : Finset α → ℝ) : PMF (List ℝ) :=
  haveI : Nonempty (Ordering α) := ⟨(Fintype.equivFin α).symm⟩
  (PMF.uniformOfFintype (Ordering α)).map (data W)
theorem comparison {W : Finset α → ℝ} {V : Finset β → ℝ}
    (a : Tiny W) (b : Tiny V) (n : 2 ≤ Fintype.card α) (m : 2 ≤ Fintype.card β)
    (law : distribution W = distribution V) :
    Fintype.card α=Fintype.card β ∧ raw univ W=raw univ V := by
  have : Nonempty (Ordering α) := ⟨(Fintype.equivFin α).symm⟩
  have : Nonempty (Ordering β) := ⟨(Fintype.equivFin β).symm⟩
  unfold distribution at law
  have len := lengths (data W) (data V) (Fintype.card α-1) (Fintype.card β-1)
    (fun _ => by simp [data,listForm]) (fun _ => by simp [data,listForm]) law
  have e : Fintype.card α=Fintype.card β := by omega
  refine ⟨e,?_⟩
  funext g
  have h := total (data W) (data V) (by rw [number,number,e]) law
    (fun l => g (pad (Fintype.card α) l))
  have q (τ : Ordering β) : pad (Fintype.card α) (data V τ)=trace V (seq τ) := by
    rw [e,restore b m]
  simp_rw [restore a n,q] at h
  unfold raw
  rw [← bijections,← bijections]
  exact h
end
end PermutationLaw
end
-- ELModel
section
namespace ELModel
variable {V : Type*}
abbrev Leaf [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Type _ :=
  {v : V // G.degree v = 1}
def IsReducedTree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ) :
    Prop :=
  G.IsTree ∧ 2 ≤ Fintype.card (Leaf G) ∧ (∀ v, G.degree v ≠ 2) ∧ ∀ e ∈ G.edgeSet, 0 < ℓ e
def smallestSubtree (G : SimpleGraph V) (A : Set V) : G.Subgraph :=
  sInf {H : G.Subgraph | A ⊆ H.verts ∧ H.Connected}
noncomputable def spanLength (G : SimpleGraph V) (ℓ : Sym2 V → ℝ) (A : Set V) : ℝ :=
  ∑ᶠ e ∈ (smallestSubtree G A).edgeSet, ℓ e
noncomputable def record [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ)
    (σ : Fin (Fintype.card (Leaf G)) ≃ Leaf G) : List ℝ :=
  (List.range' 2 (Fintype.card (Leaf G) - 1)).map fun k =>
    spanLength G ℓ ((fun i => (σ i : V)) '' {i | (i : ℕ) < k})
noncomputable def lengthLaw [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : Sym2 V → ℝ) : PMF (List ℝ) :=
  haveI : Nonempty (Fin (Fintype.card (Leaf G)) ≃ Leaf G) :=
    ⟨(Fintype.equivFin (Leaf G)).symm⟩
  (PMF.uniformOfFintype (Fin (Fintype.card (Leaf G)) ≃ Leaf G)).map (record G ℓ)
end ELModel
open SimpleGraph Finset PermutationLaw FirstCut
namespace ELModel
noncomputable section
variable {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
variable (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ)
def vertices (s : Finset (Leaf G)) := (fun x : Leaf G => (x : V)) '' (s : Set (Leaf G))
def metric (s : Finset (Leaf G)) : ℝ := spanLength G ℓ (vertices G s)
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem single (A : Set V) (v : V) (hv : ∀ x ∈ A, x = v) :
    (smallestSubtree G A).edgeSet = ∅ := by
  have h : smallestSubtree G A ≤ G.singletonSubgraph v :=
    sInf_le (show A ⊆ (G.singletonSubgraph v).verts ∧ (G.singletonSubgraph v).Connected from
      ⟨fun x hx => hv x hx,Subgraph.singletonSubgraph_connected⟩)
  have e := Subgraph.edgeSet_mono h
  rw [edgeSet_singletonSubgraph] at e
  exact Set.eq_empty_of_subset_empty e
omit [DecidableEq V] in
theorem small (h : G.IsTree) : Tiny (metric G ℓ) := by
  intro s hs
  obtain ⟨v,hv⟩ : ∃ v : V, ∀ x ∈ vertices G s, x = v := by
    rcases s.eq_empty_or_nonempty with e|⟨a,ha⟩
    · obtain ⟨x⟩ := h.connected.nonempty
      exact ⟨x,by simp [vertices,e]⟩
    · refine ⟨a.val,?_⟩
      rintro x ⟨y,hy,rfl⟩
      exact congrArg Subtype.val (Finset.card_le_one.mp hs _ hy _ ha)
  unfold metric spanLength
  rw [single G _ v hv,finsum_mem_empty]
theorem first (σ : Ordering (Leaf G)) (k : ℕ) :
    vertices G ((seq σ).take k).toFinset =
      (fun i => (σ i : V)) '' {i | (i : ℕ) < k} := by
  ext x
  simp only [vertices,Set.mem_image,Finset.mem_coe,List.mem_toFinset,Set.mem_ofPred_eq,seq]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp hy
    have hi' := hi
    rw [List.length_take,List.length_ofFn] at hi'
    rw [List.getElem_take,List.getElem_ofFn] at ei
    exact ⟨⟨i,lt_of_lt_of_le hi' (min_le_right _ _)⟩,
      lt_of_lt_of_le hi' (min_le_left _ _),congrArg Subtype.val ei⟩
  · rintro ⟨i,hi,rfl⟩
    refine ⟨σ i,List.mem_iff_getElem.mpr ⟨i.val,?_,?_⟩,rfl⟩
    · rw [List.length_take,List.length_ofFn]
      exact lt_min hi i.isLt
    · rw [List.getElem_take,List.getElem_ofFn]
theorem record_eq : data (metric G ℓ)=record G ℓ := by
  funext σ
  unfold data listForm record
  apply List.map_congr_left
  intro k _
  rw [trace,metric,first]
theorem law_eq : distribution (metric G ℓ)=lengthLaw G ℓ := by
  unfold distribution lengthLaw
  rw [record_eq]
theorem extract (H : SimpleGraph V') [DecidableRel H.Adj] (v : Sym2 V' → ℝ)
    (g : IsReducedTree G ℓ) (h : IsReducedTree H v)
    (p : lengthLaw G ℓ=lengthLaw H v) :
    Fintype.card (Leaf G)=Fintype.card (Leaf H) ∧
    raw univ (metric G ℓ)=raw univ (metric H v) := by
  apply comparison (small G ℓ g.1) (small H v h.1) g.2.1 h.2.1
  rwa [law_eq,law_eq]
end
end ELModel
end
-- TreeEdges
section
open SimpleGraph
namespace ELModel
noncomputable section
variable {V : Type} {G : SimpleGraph V} {e f : Sym2 V} {U R : Set V}
def Side (G : SimpleGraph V) (e : Sym2 V) (U : Set V) : Prop :=
  ∀ x y, (x ∈ U ↔ y ∈ U) ↔ (G.deleteEdges {e}).Reachable x y
theorem Side.compl (h : Side G e U) : Side G e Uᶜ := by
  intro x y
  rw [Set.mem_compl_iff,Set.mem_compl_iff,not_iff_not,h]
private theorem cover_aux {u v x y : V} (p : G.Walk x y)
    (h : (G.deleteEdges {s(u,v)}).Reachable y u ∨
      (G.deleteEdges {s(u,v)}).Reachable y v) :
    (G.deleteEdges {s(u,v)}).Reachable x u ∨
    (G.deleteEdges {s(u,v)}).Reachable x v := by
  induction p with
  | nil => exact h
  | @cons i j k a p ih =>
    by_cases m : s(i,j)=s(u,v)
    · rcases Sym2.eq_iff.mp m with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact .inl (.refl _)
      · exact .inr (.refl _)
    · have b : (G.deleteEdges {s(u,v)}).Adj i j :=
        deleteEdges_adj.mpr ⟨a,fun q => m (Set.mem_singleton_iff.mp q)⟩
      exact (ih h).imp (fun z => b.reachable.trans z) (fun z => b.reachable.trans z)
theorem sides_exist (h : G.IsTree) (m : e ∈ G.edgeSet) :
    ∃ U, Side G e U := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    let D := G.deleteEdges {s(u,v)}
    have cover (x : V) : D.Reachable x u ∨ D.Reachable x v := by
      obtain ⟨p⟩ := h.connected.preconnected x u
      exact cover_aux p (.inl (.refl _))
    refine ⟨{x | D.Reachable x u},?_⟩
    intro x y
    change (D.Reachable x u ↔ D.Reachable y u) ↔ D.Reachable x y
    constructor
    · intro a
      rcases cover x with b|b
      · exact b.trans (a.mp b).symm
      · rcases cover y with c|c
        · exact (a.mpr c).trans c.symm
        · exact b.trans c.symm
    · intro a
      exact ⟨a.symm.trans,a.trans⟩
theorem Side.separates {u v : V} (h : G.IsTree) (a : G.Adj u v)
    (p : Side G s(u,v) U) : ¬ (u ∈ U ↔ v ∈ U) := by
  rw [p]
  exact isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp h.isAcyclic
    ((mem_edgeSet _).mpr a))
def slab (G : SimpleGraph V) (U : Set V) : G.Subgraph := (⊤ : G.Subgraph).induce U
theorem Side.connected (p : Side G e U) (n : U.Nonempty) :
    (slab G U).Connected := by
  obtain ⟨v,hv⟩ := n
  let D := G.deleteEdges {e}
  let c := D.connectedComponentMk v
  have h : U = c.supp := by
    ext x
    rw [ConnectedComponent.mem_supp_iff]
    change x ∈ U ↔ D.connectedComponentMk x=D.connectedComponentMk v
    rw [ConnectedComponent.eq]
    exact (show x ∈ U ↔ (x ∈ U ↔ v ∈ U) by simp [hv]).trans (p x v)
  rw [h,slab,← connected_induce_iff]
  apply Connected.mono _ c.connected_toSimpleGraph
  intro x y a
  exact deleteEdges_le {e} a
theorem Side.avoids (h : G.IsTree) (m : e ∈ G.edgeSet) (p : Side G e U) :
    e ∉ (slab G U).edgeSet := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    intro a
    have b := Subgraph.mem_edgeSet.mp a
    exact p.separates h ((mem_edgeSet _).mp m) ⟨fun _ => b.snd_mem,fun _ => b.fst_mem⟩
theorem reach_inside {H : G.Subgraph} (h : H.Connected) (b : e ∉ H.edgeSet)
    {x y : V} (hx : x ∈ H.verts) (hy : y ∈ H.verts) :
    (G.deleteEdges {e}).Reachable x y := by
  let φ : H.coe →g G.deleteEdges {e} :=
    { toFun := Subtype.val
      map_rel' := by
        intro i j a
        refine deleteEdges_adj.mpr ⟨H.adj_sub a,?_⟩
        intro w
        have eq : s(i.val,j.val) = e := Set.mem_singleton_iff.mp w
        exact b (eq ▸ (Subgraph.mem_edgeSet.mpr (show H.Adj i.val j.val from a))) }
  exact (h.coe.preconnected ⟨x,hx⟩ ⟨y,hy⟩).map φ
def Cross (A U : Set V) := (∃ x ∈ A, x ∈ U) ∧ ∃ y ∈ A, y ∉ U
theorem Side.forces (p : Side G e U) {H : G.Subgraph} (a : H.Connected)
    (c : Cross H.verts U) : e ∈ H.edgeSet := by
  obtain ⟨⟨x,hx,xu⟩,⟨y,hy,yu⟩⟩ := c
  by_contra b
  exact yu (((p x y).mpr (reach_inside a b hx hy)).mp xu)
theorem Side.criterion (h : G.IsTree) (m : e ∈ G.edgeSet) (p : Side G e U)
    (A : Set V) : e ∈ (smallestSubtree G A).edgeSet ↔ Cross A U := by
  constructor
  · intro a
    have q : A.Nonempty := by
      by_contra z
      obtain ⟨v⟩ := h.connected.nonempty
      rw [single G A v (fun x hx => (z ⟨x,hx⟩).elim)] at a
      exact a
    have no (R : Set V) (r : Side G e R) (sub : A ⊆ R) : False := by
      have k : smallestSubtree G A ≤ slab G R :=
        sInf_le (show A ⊆ (slab G R).verts ∧ (slab G R).Connected from
          ⟨sub, r.connected (q.mono sub)⟩)
      exact r.avoids h m (Subgraph.edgeSet_mono k a)
    constructor
    · by_contra z
      exact no Uᶜ p.compl (fun x hx u => z ⟨x,hx,u⟩)
    · by_contra z
      exact no U p (fun x hx => Classical.byContradiction fun u => z ⟨x,hx,u⟩)
  · rintro ⟨⟨x,hx,xu⟩,⟨y,hy,yu⟩⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [smallestSubtree,Subgraph.mem_edgeSet,Subgraph.sInf_adj]
      refine ⟨?_,(mem_edgeSet _).mp m⟩
      rintro H ⟨sub,conn⟩
      exact Subgraph.mem_edgeSet.mp (p.forces conn ⟨⟨x,sub hx,xu⟩,⟨y,sub hy,yu⟩⟩)
theorem Side.no_four (p : Side G e U) (r : Side G f R) (a : Cross U R)
    (b : Cross Uᶜ R) : False := by
  have k := r.forces (p.connected ⟨a.1.choose,a.1.choose_spec.1⟩) a
  have l := r.forces (p.compl.connected ⟨b.1.choose,b.1.choose_spec.1⟩) b
  induction f using Sym2.inductionOn with
  | _ i j =>
    have q : i ∈ U := (Subgraph.mem_edgeSet.mp k).fst_mem
    have w : i ∈ Uᶜ := (Subgraph.mem_edgeSet.mp l).fst_mem
    exact w q
end
end ELModel
end
-- GraphCuts
section
open SimpleGraph Finset FirstCut GainChain
namespace ELModel
noncomputable section
variable {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
variable (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ)
open scoped Classical
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem subtree_mono {A B : Set V} (s : A ⊆ B) :
    smallestSubtree G A ≤ smallestSubtree G B := by
  refine le_sInf fun H h => ?_
  exact sInf_le (show A ⊆ H.verts ∧ H.Connected from ⟨s.trans h.1,h.2⟩)
def edges (s : Finset (Leaf G)) : Finset (Sym2 V) :=
  (Set.toFinite (smallestSubtree G (vertices G s)).edgeSet).toFinset
omit [DecidableEq V] in
theorem mem_edges (s : Finset (Leaf G)) (e : Sym2 V) :
    e ∈ edges G s ↔ e ∈ (smallestSubtree G (vertices G s)).edgeSet :=
  Set.Finite.mem_toFinset _
omit [DecidableEq V] in
theorem sub_edges {a s : Finset (Leaf G)} (sub : a ⊆ s) : edges G a ⊆ edges G s := by
  intro e he
  rw [mem_edges] at he ⊢
  exact Subgraph.edgeSet_mono (subtree_mono G (Set.image_mono (show
    (a : Set (Leaf G)) ⊆ s from sub))) he
omit [DecidableEq V] in
theorem actual {s : Finset (Leaf G)} {e : Sym2 V} (he : e ∈ edges G s) :
    e ∈ G.edgeSet := Subgraph.edgeSet_subset _ ((mem_edges G s e).mp he)
omit [DecidableEq V] in
theorem metric_eq (s : Finset (Leaf G)) : metric G ℓ s=∑ e ∈ edges G s, ℓ e :=
  finsum_mem_eq_finite_toFinset_sum _ _
def base (e : Sym2 V) := if p : ∃ U, Side G e U then Classical.choose p else ∅
def zone (i : Sym2 V × Bool) : Set V := if i.2 then base G i.1 else (base G i.1)ᶜ
def leavesIn (i : Sym2 V × Bool) : Finset (Leaf G) :=
  univ.filter fun x => x.val ∈ zone G i
def both (s : Finset (Leaf G)) := edges G s ×ˢ (univ : Finset Bool)
def weight (i : Sym2 V × Bool) := ℓ i.1
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem side_base (h : G.IsTree) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Side G e (base G e) := by
  have p := sides_exist h he
  rw [base,dif_pos p]
  exact Classical.choose_spec p
omit [DecidableEq V] in
theorem zone_ok (h : G.IsTree) {s : Finset (Leaf G)} {i : Sym2 V × Bool}
    (hi : i ∈ both G s) : Side G i.1 (zone G i) := by
  have a := side_base G h (actual G (mem_product.mp hi).1)
  unfold zone
  split
  · exact a
  · exact a.compl
omit [DecidableEq V] in
theorem mem_leavesIn (i : Sym2 V × Bool) (x : Leaf G) : x ∈ leavesIn G i ↔ x.val ∈ zone G i :=
  mem_filter.trans (and_iff_right (mem_univ _))
theorem compatible (h : G.IsTree) (s : Finset (Leaf G)) :
    Compatible s (both G s) (leavesIn G) := by
  intro i hi j hj
  by_contra! a
  obtain ⟨p,q,r,t⟩ := a
  obtain ⟨x,hx,nx⟩ := Finset.not_subset.mp p
  obtain ⟨y,hy,ny⟩ := Finset.not_subset.mp q
  obtain ⟨v,hv,kv⟩ := Finset.not_disjoint_iff.mp r
  obtain ⟨w,_,nw⟩ := Finset.not_subset.mp t
  rw [mem_union] at nw
  simp only [mem_leavesIn] at hx nx hy ny hv kv nw
  exact (zone_ok G h hi).no_four (zone_ok G h hj)
    ⟨⟨v.val,hv,kv⟩,⟨x.val,hx,nx⟩⟩ ⟨⟨y.val,ny,hy⟩,⟨w.val,fun b => nw (.inl b),fun b => nw (.inr b)⟩⟩
omit [DecidableEq V] in
theorem hit (i : Sym2 V × Bool) (a : Finset (Leaf G)) :
    (∃ x ∈ vertices G a, x ∈ zone G i) ↔ ¬ Disjoint a (leavesIn G i) := by
  rw [not_disjoint_iff]
  constructor
  · rintro ⟨x,⟨y,hy,rfl⟩,hx⟩
    exact ⟨y,hy,(mem_leavesIn _ _ _).mpr hx⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨x.val,⟨x,hx,rfl⟩,(mem_leavesIn _ _ _).mp h⟩
omit [DecidableEq V] in
theorem crosses (h : G.IsTree) {e : Sym2 V} (he : e ∈ G.edgeSet)
    (a : Finset (Leaf G)) :
    e ∈ edges G a ↔ ¬ Disjoint a (leavesIn G (e,true)) ∧
                        ¬ Disjoint a (leavesIn G (e,false)) := by
  rw [mem_edges,(side_base G h he).criterion h he,← hit,← hit]
  rfl
theorem missing (h : G.IsTree) {e : Sym2 V} (he : e ∈ G.edgeSet)
    {a : Finset (Leaf G)} (an : a.Nonempty) :
    ℓ e - (if e ∈ edges G a then ℓ e else 0) =
      ∑ b : Bool, if Disjoint a (leavesIn G (e,b)) then weight ℓ (e,b) else 0 := by
  obtain ⟨x,hx⟩ := an
  have u : ¬ Disjoint a (leavesIn G (e,true)) ∨ ¬ Disjoint a (leavesIn G (e,false)) := by
    rw [not_disjoint_iff,not_disjoint_iff]
    by_cases m : x.val ∈ base G e
    · exact .inl ⟨x,hx,(mem_leavesIn _ _ _).mpr m⟩
    · exact .inr ⟨x,hx,(mem_leavesIn _ _ _).mpr m⟩
  rw [Fintype.sum_bool]
  simp only [weight]
  by_cases p : Disjoint a (leavesIn G (e,true))
  · have q := u.resolve_left (not_not.mpr p)
    simp [crosses G h he,p,q]
  · by_cases q : Disjoint a (leavesIn G (e,false)) <;> simp [crosses G h he,p,q]
theorem fits (h : G.IsTree) (s : Finset (Leaf G)) :
    Fits s (metric G ℓ) (metric G ℓ s) (both G s) (leavesIn G) (weight ℓ) := by
  intro a sub an
  have t : (∑ e ∈ edges G s, if e ∈ edges G a then ℓ e else 0)=metric G ℓ a := by
    rw [sum_ite_mem,inter_eq_right.mpr (sub_edges G sub),metric_eq]
  rw [← t,metric_eq,← sum_sub_distrib,both,sum_product]
  exact sum_congr rfl fun i hi => missing G ℓ h (actual G hi) an
def sideLaw (j : ℕ) := sideMix univ (metric G ℓ) (both G univ) (leavesIn G) (weight ℓ) j
def depthLaw (j : ℕ) :=
  DepthCut.selected univ (metric G ℓ) (both G univ) (leavesIn G) (weight ℓ) j
end
end ELModel
end
-- EdgeReduction
section
open Finset
namespace EdgeReduction
noncomputable section
variable {α : Type}
def carry (f : α → ℝ) (s : Finset α) : ℤ := ⌊∑ i ∈ s, f i⌋ - ∑ i ∈ s, ⌊f i⌋
theorem two (x y : ℝ) : 0 ≤ ⌊x+y⌋ - ⌊x⌋ - ⌊y⌋ ∧
    ⌊x+y⌋ - ⌊x⌋ - ⌊y⌋ ≤ 1 := by
  have u : ⌊x⌋+⌊y⌋ ≤ ⌊x+y⌋ := by
    rw [Int.le_floor,Int.cast_add]
    exact add_le_add (Int.floor_le x) (Int.floor_le y)
  have v : ⌊x+y⌋ < ⌊x⌋+⌊y⌋+2 := by
    rw [Int.floor_lt,Int.cast_add,Int.cast_add,Int.cast_ofNat]
    linarith [Int.lt_floor_add_one x,Int.lt_floor_add_one y]
  omega
theorem bounds (f : α → ℝ) (s : Finset α) : 0 ≤ carry f s ∧ carry f s ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [carry]
  | @insert a s ha ih =>
    unfold carry at *
    rw [sum_insert ha,sum_insert ha,card_insert_of_notMem ha]
    have pair := two (f a) (∑ i ∈ s, f i)
    omega
theorem scale (d : α → ℝ) (s : Finset α) :
    ∃ k : ℕ, ∀ a ∈ s, 0 < d a → 2 < (k:ℝ)*d a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨n,hn⟩ := exists_nat_gt (2 / d a)
    refine ⟨n+k,?_⟩
    intro i hi hp
    rw [Nat.cast_add]
    rcases mem_insert.mp hi with h|h
    · subst i
      apply lt_of_lt_of_le ((div_lt_iff₀ hp).mp hn)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg k)) hp.le
    · apply lt_of_lt_of_le (hk i h hp)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg n)) hp.le
theorem round_order (j i k : ℕ) (ji : j< i) {x y : ℝ} (gap : 2<(k:ℝ)*(y-x))
    :
    ⌊(i:ℝ)*k*x⌋ - ⌊(j:ℝ)*k*x⌋ < ⌊(i:ℝ)*k*y⌋ - ⌊(j:ℝ)*k*y⌋ := by
  have h : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast ji
  have a := mul_le_mul_of_nonneg_right h (show 0≤(k:ℝ)*(y-x) from by linarith)
  rw [← Int.cast_lt (R:=ℝ), Int.cast_sub,Int.cast_sub]
  linarith [Int.floor_le ((i:ℝ)*k*x),Int.lt_floor_add_one ((j:ℝ)*k*x),
    Int.lt_floor_add_one ((i:ℝ)*k*y),Int.floor_le ((j:ℝ)*k*y)]
variable [Fintype α]
def colors (x : α → ℝ) (k i : ℕ) (s : Finset α) : Fin (Fintype.card α + 1) :=
  ⟨(carry (fun b => (i:ℝ)*k*x b) s).toNat, by
    have h := bounds (fun b => (i:ℝ)*k*x b) s
    have le := card_le_univ s
    omega⟩
theorem indices (x : α → ℝ) (k : ℕ) :
    ∃ j i, j< i ∧ colors x k j=colors x k i := by
  classical
  obtain ⟨j,i,n,e⟩ := Finite.exists_ne_map_eq_of_infinite (colors x k)
  rcases lt_or_gt_of_ne n with h|h
  · exact ⟨j,i,h,e⟩
  · exact ⟨i,j,h,e.symm⟩
def weight (x : α → ℝ) (k j i : ℕ) (a : α) : ℤ :=
  ⌊(i:ℝ)*k*x a⌋ - ⌊(j:ℝ)*k*x a⌋
theorem exact_sum (x : α → ℝ) {k j i : ℕ} (h : colors x k j=colors x k i) (s : Finset α) :
    ∑ a ∈ s, weight x k j i a =
      ⌊(i:ℝ)*k*(∑ a ∈ s,x a)⌋ - ⌊(j:ℝ)*k*(∑ a ∈ s,x a)⌋ := by
  have e := congrArg Fin.val (congrFun h s)
  have b := bounds (fun a => (j:ℝ)*k*x a) s
  have c := bounds (fun a => (i:ℝ)*k*x a) s
  change (carry (fun a => (j:ℝ)*k*x a) s).toNat = (carry (fun a => (i:ℝ)*k*x a) s).toNat at e
  have z := congrArg (fun n : ℕ => (n : ℤ)) e
  simp only [Int.toNat_of_nonneg b.1,Int.toNat_of_nonneg c.1] at z
  unfold carry at z
  dsimp only at z
  unfold weight
  rw [sum_sub_distrib,mul_sum,mul_sum]
  omega
theorem preserve (x : α → ℝ) :
    ∃ w : α → ℤ,
    (∀ s t : Finset α, (∑ a ∈ s,x a)=(∑ a ∈ t,x a) →
       (∑ a ∈ s,w a)=(∑ a ∈ t,w a)) ∧
    (∀ s t : Finset α, (∑ a ∈ s,x a)<(∑ a ∈ t,x a) →
       (∑ a ∈ s,w a)<(∑ a ∈ t,w a)) := by
  classical
  let d : Finset α × Finset α → ℝ := fun p => (∑ a ∈ p.2,x a) - (∑ a ∈ p.1,x a)
  obtain ⟨k,hs⟩ := scale d univ
  obtain ⟨j,i,ji,h⟩ := indices x k
  refine ⟨weight x k j i,?_,?_⟩
  · intro s t e
    rw [exact_sum x h s,exact_sum x h t,e]
  · intro s t e
    rw [exact_sum x h s,exact_sum x h t]
    exact round_order j i k ji (hs (s,t) (mem_univ _) (sub_pos.mpr e))
theorem integer_lengths (x : α → ℝ) (xp : ∀ i, 0 < x i) :
    ∃ u : α → ℕ, (∀ i, 0 < u i) ∧
      (∀ s t : Finset α, (∑ a ∈ s,x a)=(∑ a ∈ t,x a) ↔
        (∑ a ∈ s,u a)=(∑ a ∈ t,u a)) ∧
      (∀ s t : Finset α, (∑ a ∈ s,x a)<(∑ a ∈ t,x a) ↔
        (∑ a ∈ s,u a)<(∑ a ∈ t,u a)) := by
  classical
  obtain ⟨w,eq,lt⟩ := preserve x
  have pos : ∀ i, 0< w i := by
    intro i
    simpa using lt ∅ {i} (by simpa using xp i)
  let u := fun i => (w i).toNat
  have value : ∀ s : Finset α, ∑ i ∈ s,w i = ((∑ i ∈ s,u i : ℕ):ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [sum_insert ha,sum_insert ha,Int.natCast_add,ih]
      exact congrArg (· + ((∑ i ∈ s,u i : ℕ):ℤ)) (Int.toNat_of_nonneg (pos a).le).symm
  refine ⟨u,(fun i => by unfold u; have h := pos i; omega),?_,?_⟩
  · intro s t
    have a := value s
    have b := value t
    constructor
    · intro h
      have z := eq _ _ h
      omega
    · intro h
      rcases lt_trichotomy (∑ i ∈ s,x i) (∑ i ∈ t,x i) with q|q|q
      · have z := lt _ _ q
        omega
      · exact q
      · have z := lt _ _ q
        omega
  · intro s t
    have a := value s
    have b := value t
    constructor
    · intro h
      have z := lt _ _ h
      omega
    · intro h
      rcases lt_trichotomy (∑ i ∈ s,x i) (∑ i ∈ t,x i) with q|q|q
      · exact q
      · have z := eq _ _ q
        omega
      · have z := lt _ _ q
        omega
end
end EdgeReduction
end
-- IntegerCase
section
open Finset SimpleGraph PermutationLaw
namespace ELModel
noncomputable section
open scoped Classical
theorem encode_sums {α : Type} [Fintype α] (x : α → ℝ) (p : ∀ i, 0< x i) :
    ∃ (w : α → ℕ) (f : ℝ → ℝ), (∀ i,0< w i) ∧
      (∀ s : Finset α, f (∑ a ∈ s,x a) = ∑ a ∈ s,(w a:ℝ)) ∧
      (∀ i j, (w i:ℝ)=(w j:ℝ) ↔ x i=x j) := by
  obtain ⟨w,pos,eq,_⟩ := EdgeReduction.integer_lengths x p
  let f (r : ℝ) := if h : ∃ s : Finset α, ∑ a ∈ s, x a = r then
      ((∑ a ∈ h.choose, w a : ℕ) : ℝ) else 0
  refine ⟨w,f,pos,?_,?_⟩
  · intro s
    have h : ∃ t : Finset α, ∑ a ∈ t,x a = ∑ a ∈ s,x a := ⟨s,rfl⟩
    rw [show f _ = ((∑ a ∈ h.choose, w a : ℕ) : ℝ) from dif_pos h,
        (eq _ _).mp h.choose_spec,Nat.cast_sum]
  · intro i j
    simpa using (eq {i} {j}).symm
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ)
variable (H : SimpleGraph W) [DecidableRel H.Adj] (m : Sym2 W → ℝ)
theorem push_length (d : Sym2 V → ℝ) (f : ℝ → ℝ)
    (p : ∀ s : Finset (Leaf G), f (metric G ℓ s) = metric G d s) :
    lengthLaw G d = (lengthLaw G ℓ).map (List.map f) := by
  rw [← law_eq,← law_eq]
  unfold distribution
  rw [PMF.map_comp]
  congr 1
  funext σ
  simp [data,listForm,List.map_map,Function.comp_def,FirstCut.trace,p]
omit [DecidableEq V] in
theorem push_integer {α : Type} (i : Sym2 V ↪ α) (x : α → ℝ) (w : α → ℕ) (f : ℝ → ℝ)
    (a : ∀ e ∈ G.edgeSet, x (i e)=ℓ e)
    (p : ∀ s : Finset α, f (∑ b ∈ s,x b)=∑ b ∈ s,(w b:ℝ)) :
    ∀ s : Finset (Leaf G), f (metric G ℓ s) = metric G (fun e => (w (i e):ℝ)) s := by
  intro s
  have b := p ((edges G s).map i)
  rw [sum_map,sum_map] at b
  have k : (∑ e ∈ edges G s,x (i e))=∑ e ∈ edges G s,ℓ e :=
    sum_congr rfl fun e he => a e (actual G he)
  rw [metric_eq,metric_eq,← k,b]
def rigid (G : SimpleGraph V) (ℓ : Sym2 V → ℝ)
    (H : SimpleGraph W) (m : Sym2 W → ℝ) : Prop :=
  ∃ φ : G ≃g H, ∀ e ∈ G.edgeSet, m (Sym2.map φ e)=ℓ e
def castLen {A : Type} (d : Sym2 A → ℕ) : Sym2 A → ℝ := fun e => (d e:ℝ)
theorem transport (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (law : lengthLaw G ℓ=lengthLaw H m) :
    ∃ (u : Sym2 V → ℕ) (v : Sym2 W → ℕ),
      (∀ i, 0< u i) ∧ (∀ i, 0< v i) ∧
      IsReducedTree G (castLen u) ∧ IsReducedTree H (castLen v) ∧
      lengthLaw G (castLen u)=lengthLaw H (castLen v) ∧
      (∀ e ∈ G.edgeSet, ∀ d ∈ H.edgeSet,
        castLen u e=castLen v d ↔ ℓ e=m d) ∧
      ∃ f : ℝ → ℝ, ∀ S : Finset (Sym2 V), (∀ e ∈ S,e ∈ G.edgeSet) →
        f (∑ e ∈ S,ℓ e)=∑ e ∈ S,castLen u e := by
  let A := Sym2 V ⊕ Sym2 W
  let i : Sym2 V ↪ A := ⟨Sum.inl,Sum.inl_injective⟩
  let j : Sym2 W ↪ A := ⟨Sum.inr,Sum.inr_injective⟩
  let x : A → ℝ := Sum.elim (fun e => if e ∈ G.edgeSet then ℓ e else 1)
    (fun e => if e ∈ H.edgeSet then m e else 1)
  have a (e) (he : e ∈ G.edgeSet) : x (i e) = ℓ e := if_pos he
  have b (e) (he : e ∈ H.edgeSet) : x (j e) = m e := if_pos he
  have pos : ∀ q,0< x q := by
    intro q
    cases q with
    | inl e =>
      by_cases z : e ∈ G.edgeSet
      · exact (a e z).symm ▸ g.2.2.2 e z
      · simp [x,z]
    | inr e =>
      by_cases z : e ∈ H.edgeSet
      · exact (b e z).symm ▸ h.2.2.2 e z
      · simp [x,z]
  obtain ⟨w,f,wp,sum,eq⟩ := encode_sums x pos
  refine ⟨w ∘ i,w ∘ j,fun e => wp _,fun e => wp _,
    ⟨g.1,g.2.1,g.2.2.1,fun e _ => Nat.cast_pos.mpr (wp _)⟩,
    ⟨h.1,h.2.1,h.2.2.1,fun e _ => Nat.cast_pos.mpr (wp _)⟩,?_,?_,?_⟩
  · have r := push_length G ℓ (castLen (w ∘ i)) f (push_integer G ℓ i x w f a sum)
    have t := push_length H m (castLen (w ∘ j)) f (push_integer H m j x w f b sum)
    rw [r,t,law]
  · intro e he d hd
    exact (eq (i e) (j d)).trans (by rw [a e he,b d hd])
  · refine ⟨f,fun S sub => ?_⟩
    have y := sum (S.map i)
    rw [sum_map,sum_map] at y
    have c : (∑ e ∈ S,x (i e))=∑ e ∈ S,ℓ e := sum_congr rfl fun e he => a _ (sub e he)
    rw [c] at y
    exact y
def IntegerCase : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (P : SimpleGraph A) [DecidableRel P.Adj]
    (a : Sym2 A → ℕ) {B : Type} [Fintype B] [DecidableEq B] (Q : SimpleGraph B)
    [DecidableRel Q.Adj] (b : Sym2 B → ℕ),
    (∀ i, 0< a i) → (∀ i, 0< b i) →
    IsReducedTree P (castLen a) → IsReducedTree Q (castLen b) →
    lengthLaw P (castLen a) = lengthLaw Q (castLen b) →
    rigid P (castLen a) Q (castLen b)
def RealCase : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (P : SimpleGraph A) [DecidableRel P.Adj]
    (a : Sym2 A → ℝ) {B : Type} [Fintype B] [DecidableEq B] (Q : SimpleGraph B)
    [DecidableRel Q.Adj] (b : Sym2 B → ℝ),
    IsReducedTree P a → IsReducedTree Q b → lengthLaw P a = lengthLaw Q b →
    rigid P a Q b
theorem reduction : RealCase ↔ IntegerCase := by
  constructor
  · intro real A _ _ P _ a B _ _ Q _ b _ _
    exact real P _ Q _
  · intro nat A _ _ P _ a B _ _ Q _ b g h l
    obtain ⟨u,v,u0,v0,g',h',l',eq,_⟩ := transport P a Q b g h l
    obtain ⟨φ,hφ⟩ := nat P u Q v u0 v0 g' h' l'
    refine ⟨φ,fun e he => ?_⟩
    exact ((eq e he _ (φ.map_mem_edgeSet_iff.mpr he)).mp (hφ e he).symm).symm
end
end ELModel
end
-- Directions
section
open SimpleGraph Finset
namespace ELModel
noncomputable section
variable {V : Type} {G : SimpleGraph V} {a b c x y : V} {e : Sym2 V} {U : Set V}
def ray (G : SimpleGraph V) (a b : V) : Set V :=
  {x | (G.deleteEdges {s(a,b)}).Reachable x b}
theorem tip (G : SimpleGraph V) (a b : V) : b ∈ ray G a b := Reachable.refl _
theorem Side.as_ray (p : Side G s(a,b) U) (hb : b ∈ U) : U=ray G a b := by
  ext x
  exact (show x ∈ U ↔ (x ∈ U ↔ b ∈ U) by simp [hb]).trans (p x b)
theorem towards (h : G.IsTree) (ab : G.Adj a b) : Side G s(a,b) (ray G a b) := by
  obtain ⟨U,p⟩ := sides_exist h ((mem_edgeSet _).mpr ab)
  by_cases hv : b ∈ U
  · rw [← p.as_ray hv]
    exact p
  · rw [← p.compl.as_ray hv]
    exact p.compl
theorem behind (h : G.IsTree) (ab : G.Adj a b) : a ∉ ray G a b := by
  intro m
  exact (towards h ab).separates h ab ⟨fun _ => tip _ _ _,fun _ => m⟩
theorem opposite (h : G.IsTree) (ab : G.Adj a b) : ray G b a = (ray G a b)ᶜ := by
  have k : Side G s(b,a) (ray G a b)ᶜ := by
    rw [Sym2.eq_swap];exact (towards h ab).compl
  exact (k.as_ray (behind h ab)).symm
theorem Side.constant_on (p : Side G e U) (xy : G.Adj x y) (ne : s(x,y) ≠ e) :
    x ∈ U ↔ y ∈ U := by
  exact (p x y).mpr (Adj.reachable (deleteEdges_adj.mpr ⟨xy,fun q =>
    ne (Set.mem_singleton_iff.mp q)⟩))
theorem Side.unique_edge (p : Side G s(a,b) U) (q : Side G e U)
    (h : G.IsTree) (ab : G.Adj a b) : s(a,b)=e :=
  Classical.byContradiction fun z => p.separates h ab (q.constant_on ab z)
theorem Side.orient (p : Side G e U) (h : G.IsTree) (he : e ∈ G.edgeSet) :
    ∃ a b, G.Adj a b ∧ e=s(a,b) ∧ U=ray G a b := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ab := (mem_edgeSet _).mp he
    by_cases hv : b ∈ U
    · exact ⟨a,b,ab,rfl,p.as_ray hv⟩
    · have hu : a ∈ U := by
        by_contra z
        exact p.separates h ab (by simp [hv,z])
      have r : Side G s(b,a) U := by rw [Sym2.eq_swap];exact p
      exact ⟨b,a,ab.symm,Sym2.eq_swap,r.as_ray hu⟩
private theorem first_aux (h : G.IsTree) (p : G.Walk x a) (xa : x ≠ a) :
    ∃ b, G.Adj a b ∧ x ∈ ray G a b := by
  induction p with
  | nil => exact (xa rfl).elim
  | @cons i j k ij p ih =>
    by_cases jk : j=k
    · subst j
      exact ⟨i,ij.symm,tip _ _ _⟩
    obtain ⟨b,kb,jb⟩ := ih jk
    have ne : s(i,j) ≠ s(k,b) := by
      rw [Ne,Sym2.eq_iff]
      exact fun z => z.elim (fun u => xa u.1) (fun u => jk u.2)
    exact ⟨b,kb,((towards h kb).constant_on ij ne).mpr jb⟩
theorem first_direction (h : G.IsTree) (xa : x ≠ a) :
    ∃ b, G.Adj a b ∧ x ∈ ray G a b := by
  obtain ⟨p⟩ := h.connected.preconnected x a
  exact first_aux h p xa
theorem Side.inside (p : Side G e U) (h : G.IsTree) (ab : G.Adj a b)
    (ha : a ∉ U) (hx : x ∈ U) (xb : x ∈ ray G a b) : U ⊆ ray G a b := by
  intro y hy
  by_contra z
  have m := (towards h ab).forces (p.connected ⟨x,hx⟩) ⟨⟨x,hx,xb⟩,⟨y,hy,z⟩⟩
  exact ha (Subgraph.mem_edgeSet.mp m).fst_mem
theorem separate (h : G.IsTree) (ab : G.Adj a b) (ac : G.Adj a c) (bc : b≠c) :
    Disjoint (ray G a b) (ray G a c) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have sub := (towards h ab).inside h ac (behind h ab) hx hy
  have ne : s(a,b) ≠ s(a,c) := by
    rw [Ne,Sym2.eq_iff]
    exact fun z => z.elim (fun u => bc u.2) (fun u => ac.ne u.1)
  exact behind h ac (((towards h ac).constant_on ab ne).mpr (sub (tip _ _ _)))
theorem narrower (h : G.IsTree) (ab : G.Adj a b) (bc : G.Adj b c) (ac : a≠c) :
    ray G b c ⊂ ray G a b := by
  have s := separate h ab.symm bc ac
  rw [opposite h ab] at s
  refine ⟨fun x hx => ?_,fun m => behind h bc (m (tip G a b))⟩
  by_contra z
  exact Set.disjoint_left.mp s z hx
variable [Fintype V]
theorem min_ray (P : Set V → Prop) (ab : G.Adj a b) (p : P (ray G a b)) :
    ∃ i j, G.Adj i j ∧ P (ray G i j) ∧
    ∀ x y, G.Adj x y → P (ray G x y) → ¬ray G x y ⊂ ray G i j := by
  classical
  let f (q : V × V) := (ray G q.1 q.2).ncard
  let S := univ.filter fun q : V × V => G.Adj q.1 q.2 ∧ P (ray G q.1 q.2)
  obtain ⟨⟨i,j⟩,m,k⟩ := S.exists_min_image f ⟨(a,b),mem_filter.mpr ⟨mem_univ _,ab,p⟩⟩
  obtain ⟨_,ij,d⟩ := mem_filter.mp m
  exact ⟨i,j,ij,d,fun x y xy u t =>
    (k (x,y) (mem_filter.mpr ⟨mem_univ _,xy,u⟩)).not_gt (Set.ncard_lt_ncard t)⟩
variable [DecidableRel G.Adj]
theorem ray_leaf (h : G.IsTree) (ab : G.Adj a b) : ∃ x : Leaf G, x.val ∈ ray G a b := by
  obtain ⟨i,j,ij,sub,k⟩ := min_ray (fun U => U ⊆ ray G a b) ab (Set.Subset.refl _)
  have d : G.degree j=1 := by
    refine degree_eq_one_iff_existsUnique_adj.mpr ⟨i,ij.symm,?_⟩
    intro y jy
    by_contra yi
    have s := narrower h ij jy (Ne.symm yi)
    exact k j y jy (s.1.trans sub) s
  exact ⟨⟨j,d⟩,sub (tip G i j)⟩
theorem Side.leaf (p : Side G e U) (h : G.IsTree) (he : e ∈ G.edgeSet) :
    ∃ x : Leaf G, x.val ∈ U := by
  obtain ⟨a,b,ab,_,rfl⟩ := p.orient h he
  exact ray_leaf h ab
theorem leaf_ray (h : G.IsTree) (l : Leaf G) :
    ∃ a, G.Adj a l.val ∧ ray G a l.val = {l.val} := by
  obtain ⟨a,la,uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp l.property
  refine ⟨a,la.symm,?_⟩
  ext x
  constructor
  · intro m
    by_contra xl
    obtain ⟨b,lb,xb⟩ := first_direction h (show x ≠ l.val from xl)
    rw [uniq b lb,opposite h la.symm] at xb
    exact xb m
  · intro e
    rw [Set.mem_singleton_iff.mp e]
    exact tip _ _ _
theorem three_rays {ℓ : Sym2 V → ℝ} (g : IsReducedTree G ℓ)
    (v : V) (nv : G.degree v ≠ 1) :
    ∃ a b c, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ a≠b ∧ a≠c ∧ b≠c := by
  have pos : 0< G.degree v := by
    obtain ⟨w⟩ := Fintype.card_pos_iff.mp (show 0< Fintype.card (Leaf G) by
      have := g.2.1; omega)
    have wv : w.val ≠ v := by
      intro e
      exact nv (e ▸ w.property)
    obtain ⟨a,va,_⟩ := first_direction g.1 wv
    exact (degree_pos_iff_exists_adj _ _).mpr ⟨a,va⟩
  have d : 2 < (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    have := g.2.2.1 v
    omega
  simpa only [mem_neighborFinset] using Finset.two_lt_card_iff.mp d
end
end ELModel
end
-- VertexVotes
section
open SimpleGraph
namespace ELModel
noncomputable section
variable {V : Type} {G : SimpleGraph V} {v a b c x y z : V} {e : Sym2 V} {U R : Set V}
def most (x y z : V) (U : Set V) :=
  (x ∈ U ∧ y ∈ U) ∨ (x ∈ U ∧ z ∈ U) ∨ (y ∈ U ∧ z ∈ U)
theorem most.mono (m : most x y z U) (s : U ⊆ R) : most x y z R :=
  m.imp (And.imp (@s _) (@s _)) (Or.imp (And.imp (@s _) (@s _)) (And.imp (@s _) (@s _)))
theorem most.compl : most x y z Uᶜ ↔ ¬most x y z U := by
  simp only [most,Set.mem_compl_iff]
  tauto
def Median (G : SimpleGraph V) (x y z v : V) :=
  ∀ e ∈ G.edgeSet, ∀ U, Side G e U → (v ∈ U ↔ most x y z U)
theorem of_center (h : G.IsTree)
    (m : ∀ b, G.Adj v b → ¬most x y z (ray G v b)) :
    Median G x y z v := by
  have hit {e : Sym2 V} (U : Set V) (p : Side G e U) (u : most x y z U) : v ∈ U := by
    by_contra w
    obtain ⟨t,ht⟩ : U.Nonempty := u.elim (fun a => ⟨x,a.1⟩)
      (fun a => a.elim (fun q => ⟨x,q.1⟩) (fun q => ⟨y,q.1⟩))
    obtain ⟨b,vb,tb⟩ := first_direction h (show t≠v by intro f;exact w (f ▸ ht))
    exact m b vb (u.mono (p.inside h vb w ht tb))
  intro d _ U p
  exact ⟨fun hv => Classical.byContradiction fun q => hit _ p.compl (most.compl.mpr q) hv,
    hit U p⟩
theorem eq_of_signs (h : G.IsTree)
    (same : ∀ e ∈ G.edgeSet, ∀ U, Side G e U → (a ∈ U ↔ b ∈ U)) : a=b := by
  by_contra ne
  obtain ⟨i,bi,ai⟩ := first_direction h ne
  exact behind h bi ((same _ ((mem_edgeSet _).mpr bi) _ (towards h bi)).mp ai)
theorem Median.unique (h : G.IsTree) (p : Median G x y z a) (q : Median G x y z b) : a=b :=
  eq_of_signs h fun e he U s => (p e he U s).trans (q e he U s).symm
variable [Fintype V]
theorem median_exists (h : G.IsTree) (x y z : V) : ∃ v, Median G x y z v := by
  by_cases r : ∃ a b, G.Adj a b ∧ most x y z (ray G a b)
  · obtain ⟨a,b,ab,m⟩ := r
    obtain ⟨i,j,ij,ijm,k⟩ := min_ray (most x y z) ab m
    refine ⟨j,of_center h ?_⟩
    intro t jt u
    by_cases it : i=t
    · subst t
      rw [opposite h ij,most.compl] at u
      exact u ijm
    exact k _ _ jt u (narrower h ij jt it)
  · obtain ⟨v⟩ := h.connected.nonempty
    exact ⟨v,of_center h (fun t vt m => r ⟨v,t,vt,m⟩)⟩
variable [DecidableRel G.Adj]
theorem located {ℓ : Sym2 V → ℝ} (g : IsReducedTree G ℓ) (v : V) :
    ∃ x y z : Leaf G, Median G x.val y.val z.val v := by
  by_cases hv : G.degree v=1
  · refine ⟨⟨v,hv⟩,⟨v,hv⟩,⟨v,hv⟩,?_⟩
    intro e _ U _
    simp [most]
  · obtain ⟨a,b,c,va,vb,vc,ab,ac,bc⟩ := three_rays g v hv
    obtain ⟨x,hx⟩ := ray_leaf g.1 va
    obtain ⟨y,hy⟩ := ray_leaf g.1 vb
    obtain ⟨z,hz⟩ := ray_leaf g.1 vc
    refine ⟨x,y,z,of_center g.1 ?_⟩
    intro t vt m
    have k {i l : V} (vi : G.Adj v i) (li : l ∈ ray G v i) (lt0 : l ∈ ray G v t) : i=t := by
      by_contra it
      exact Set.disjoint_left.mp (separate g.1 vi vt it) li lt0
    rcases m with u|u|u
    · exact ab ((k va hx u.1).trans (k vb hy u.2).symm)
    · exact ac ((k va hx u.1).trans (k vc hz u.2).symm)
    · exact bc ((k vb hy u.1).trans (k vc hz u.2).symm)
theorem Side.visible {ℓ : Sym2 V → ℝ} {f : Sym2 V} (g : IsReducedTree G ℓ)
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (p : Side G e U) (q : Side G f R)
    (same : ∀ l : Leaf G, l.val ∈ U ↔ l.val ∈ R) : U=R ∧ e=f := by
  have ur : U=R := by
    ext v
    obtain ⟨x,y,z,m⟩ := located g v
    rw [m e he U p,m f hf R q,most,most,same x,same y,same z]
  subst R
  obtain ⟨i,j,ij,rfl,_⟩ := p.orient g.1 he
  exact ⟨rfl,p.unique_edge q g.1 ij⟩
end
end ELModel
end
-- SplitIso
section
open SimpleGraph
namespace ELModel
noncomputable section
variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : Sym2 V → ℝ}
variable {H : SimpleGraph W} [DecidableRel H.Adj] {m : Sym2 W → ℝ}
variable {σ : Leaf G ≃ Leaf H}
def Charts (σ : Leaf G ≃ Leaf H) (U : Set V) (R : Set W) : Prop :=
  ∀ l : Leaf G, l.val ∈ U ↔ (σ l).val ∈ R
theorem Charts.flip {U : Set V} {R : Set W} (p : Charts σ U R) : Charts σ.symm R U := by
  intro l
  simpa using (p (σ.symm l)).symm
def Covers (σ : Leaf G ≃ Leaf H) (ℓ : Sym2 V → ℝ) (m : Sym2 W → ℝ) :=
  ∀ e ∈ G.edgeSet, ∀ U, Side G e U →
    ∃ f ∈ H.edgeSet, ∃ R, Side H f R ∧ Charts σ U R ∧ m f=ℓ e
def Matches (σ : Leaf G ≃ Leaf H) (v : V) (w : W) :=
  ∀ e ∈ G.edgeSet, ∀ U, Side G e U →
    ∀ f ∈ H.edgeSet, ∀ R, Side H f R → Charts σ U R → (v ∈ U ↔ w ∈ R)
theorem Matches.flip {v : V} {w : W} (p : Matches σ v w) : Matches σ.symm w v :=
  fun f hf R q e he U s a => (p e he U s f hf R q a.flip).symm
theorem matched (g : IsReducedTree G ℓ) (h : H.IsTree) (σ : Leaf G ≃ Leaf H) (v : V) :
    ∃ w, Matches σ v w := by
  obtain ⟨x,y,z,a⟩ := located g v
  obtain ⟨w,b⟩ := median_exists h (σ x).val (σ y).val (σ z).val
  refine ⟨w,?_⟩
  intro e he U p f hf R q s
  rw [a e he U p,b f hf R q,most,most,s x,s y,s z]
theorem Matches.unique {u v : V} {w : W} (h : G.IsTree) (cov : Covers σ ℓ m)
    (a : Matches σ u w) (b : Matches σ v w) : u=v := by
  refine eq_of_signs h ?_
  intro e he U p
  obtain ⟨f,hf,R,q,s,_⟩ := cov e he U p
  exact (a e he U p f hf R q s).trans (b e he U p f hf R q s).symm
theorem extend_leaves (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (ab : Covers σ ℓ m) (ba : Covers σ.symm m ℓ) :
    ∃ φ : V ≃ W, ∀ v, Matches σ v (φ v) := by
  choose f a using matched g h.1 σ
  choose k b using matched h g.1 σ.symm
  let φ : V ≃ W := ⟨f,k,fun v => (b (f v)).flip.unique g.1 ab (a v),
    fun w => (a (k w)).flip.unique h.1 ba (b w)⟩
  exact ⟨φ,a⟩
theorem across {x y : V} {u v : W} {f : Sym2 W} {R : Set W}
    (k : Covers σ.symm m ℓ) (hx : Matches σ x u) (hy : Matches σ y v)
    (a : G.Adj x y) (hf : f ∈ H.edgeSet) (q : Side H f R) (nu : u ∉ R) (rv : v ∈ R) :
    Charts σ (ray G x y) R ∧ m f=ℓ s(x,y) := by
  obtain ⟨e,he,U,p,c,d⟩ := k f hf R q
  have ny := (hy e he U p f hf R q c.flip).mpr rv
  have nx : x ∉ U := fun t => nu ((hx e he U p f hf R q c.flip).mp t)
  have ef : s(x,y)=e := by
    by_contra z
    exact nx ((p.constant_on a z).mpr ny)
  subst e
  rw [← p.as_ray ny]
  exact ⟨c.flip,d.symm⟩
theorem adjacent {x y : V} {u v : W} (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (ab : Covers σ ℓ m) (ba : Covers σ.symm m ℓ) (a : Matches σ x u) (b : Matches σ y v)
    (xy : G.Adj x y) : H.Adj u v ∧ m s(u,v)=ℓ s(x,y) := by
  have uv : u ≠ v := by
    intro t
    subst v
    exact xy.ne (a.unique g.1 ab b)
  obtain ⟨i,ui,vi⟩ := first_direction h.1 (Ne.symm uv)
  obtain ⟨j,vj,uj⟩ := first_direction h.1 uv
  have p := towards h.1 ui
  have q := towards h.1 vj
  have f := (mem_edgeSet _).mpr ui
  have d := (mem_edgeSet _).mpr vj
  obtain ⟨c,w⟩ := across ba a b xy f p (behind h.1 ui) vi
  obtain ⟨r,_⟩ := across ba a b xy d q.compl (fun n => n uj) (behind h.1 vj)
  have e := (Side.visible h f d p q.compl (fun l => (c.flip l).trans (r.flip l).symm)).2
  rcases Sym2.eq_iff.mp e with t|t
  · exact (uv t.1).elim
  · rw [t.2] at ui w
    exact ⟨ui,w⟩
theorem isometry (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (ab : Covers σ ℓ m) (ba : Covers σ.symm m ℓ) :
    ∃ φ : G ≃g H, (∀ e ∈ G.edgeSet, m (Sym2.map φ e)=ℓ e) ∧
      ∀ l : Leaf G, φ l.val=(σ l).val := by
  obtain ⟨f,t⟩ := extend_leaves g h ab ba
  let φ : G ≃g H := ⟨f,fun {x y} => ⟨
    fun a => (adjacent h g ba ab (t x).flip (t y).flip a).1,
    fun a => (adjacent g h ab ba (t x) (t y) a).1⟩⟩
  refine ⟨φ,?_,?_⟩
  · intro e he
    induction e using Sym2.inductionOn with
    | _ x y => exact (adjacent g h ab ba (t x) (t y) ((mem_edgeSet _).mp he)).2
  · intro l
    have sy : Matches σ l.val (σ l).val := fun _ _ _ _ _ _ _ _ c => c l
    exact (t l.val).flip.unique h.1 ba sy.flip
end
end ELModel
end
-- GraphSystem
section
open SimpleGraph Finset Splits
namespace ELModel
noncomputable section
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : Sym2 V → ℕ}
variable {H : SimpleGraph W} [DecidableRel H.Adj] {m : Sym2 W → ℕ}
variable {e : Sym2 V} {U : Set V} {i : Sym2 V × Bool}
def spans (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℕ) (a : Finset (Leaf G)) :=
  ∑ e ∈ edges G a, ℓ e
def splitWeights (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℕ) :=
  sumAt (both G univ) (leavesIn G) (fun i => ℓ i.1) univ
omit [DecidableEq V] in
theorem real_spans (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℕ) :
    Splits.val (spans G ℓ) = metric G (castLen ℓ) := by
  funext s
  rw [metric_eq]
  simp only [Splits.val,spans,castLen,Nat.cast_sum]
omit [DecidableEq V] in
theorem all_edges (g : G.IsTree) (he : e ∈ G.edgeSet) : e ∈ edges G univ := by
  have p := side_base G g he
  obtain ⟨x,hx⟩ := p.leaf g he
  obtain ⟨y,hy⟩ := p.compl.leaf g he
  rw [mem_edges,p.criterion g he]
  exact ⟨⟨x.val,⟨x,mem_univ _,rfl⟩,hx⟩,⟨y.val,⟨y,mem_univ _,rfl⟩,hy⟩⟩
omit [DecidableEq V] in
theorem zone_of_side (g : G.IsTree) (he : e ∈ G.edgeSet) (p : Side G e U) :
    ∃ i ∈ both G univ, i.1=e ∧ zone G i=U := by
  obtain ⟨a,b,ab,rfl,rfl⟩ := p.orient g he
  by_cases z : b ∈ base G s(a,b)
  · exact ⟨(_,true),mem_product.mpr ⟨all_edges g he,mem_univ _⟩,rfl,(side_base G g he).as_ray z⟩
  · exact ⟨(_,false),mem_product.mpr ⟨all_edges g he,mem_univ _⟩,rfl,
      (side_base G g he).compl.as_ray z⟩
omit [DecidableEq V] in
theorem index_proper (g : G.IsTree) (hi : i ∈ both G univ) :
    Proper univ (leavesIn G i) := by
  have he := actual G (mem_product.mp hi).1
  have p := zone_ok G g hi
  obtain ⟨x,hx⟩ := p.leaf g he
  obtain ⟨y,hy⟩ := p.compl.leaf g he
  exact ⟨⟨x,(mem_leavesIn G i x).mpr hx⟩,subset_univ _,
    fun z => hy ((mem_leavesIn G i y).mp (z (mem_univ _)))⟩
omit [DecidableEq V] in
theorem reverse_zone (G : SimpleGraph V) [DecidableRel G.Adj] (i : Sym2 V × Bool) :
    zone G (i.1,!i.2) = (zone G i)ᶜ := by
  rcases i with ⟨e,_|_⟩ <;> simp [zone]
theorem as_system (g : IsReducedTree G (castLen ℓ)) :
    System univ (spans G ℓ) (both G univ) (leavesIn G) (fun i => ℓ i.1) := by
  refine ⟨fun _ hi => index_proper g.1 hi,?_,⟨fun i => (i.1,!i.2),?_⟩,
    compatible G g.1 univ,?_,?_,?_⟩
  · intro i hi
    exact Nat.cast_pos (α:=ℝ) |>.mp (g.2.2.2 _ (actual G (mem_product.mp hi).1))
  · intro i hi
    refine ⟨mem_product.mpr ⟨(mem_product.mp hi).1,mem_univ _⟩,by simp,?_,rfl⟩
    ext l
    simp [mem_leavesIn,reverse_zone]
  · intro _ x _
    obtain ⟨a,ax,p⟩ := leaf_ray g.1 x
    obtain ⟨i,hi,_,eq⟩ := zone_of_side g.1 ((mem_edgeSet _).mpr ax) (towards g.1 ax)
    refine ⟨i,hi,?_⟩
    ext y
    rw [mem_leavesIn,eq,p,Set.mem_singleton_iff,mem_singleton]
    exact Subtype.val_injective.eq_iff
  · intro a _ ha
    have eq : Splits.val (spans G ℓ) a=0 := by
      rw [real_spans]; exact small _ _ g.1 a ha
    exact Nat.cast_eq_zero.mp eq
  · rw [real_spans]
    exact fits G (castLen ℓ) g.1 _
theorem graph_good (g : IsReducedTree G (castLen ℓ)) :
    Good univ (spans G ℓ) (splitWeights G ℓ) :=
  (as_system g).restrict_good (Finset.Subset.refl _)
omit [DecidableEq V] in
theorem index_unique (g : IsReducedTree G (castLen ℓ))
    (hi : i ∈ both G univ) {j : Sym2 V × Bool} (hj : j ∈ both G univ)
    (eq : leavesIn G i=leavesIn G j) : i=j := by
  have a := actual G (mem_product.mp hi).1
  have b := actual G (mem_product.mp hj).1
  have p := zone_ok G g.1 hi
  have q := zone_ok G g.1 hj
  obtain ⟨z,k⟩ := Side.visible g a b p q (fun l => by rw [← mem_leavesIn,← mem_leavesIn,eq])
  rcases i with ⟨i,c⟩
  rcases j with ⟨j,d⟩
  change i=j at k
  subst j
  have n : base G i ≠ (base G i)ᶜ := by
    obtain ⟨l,hl⟩ := (side_base G g.1 a).leaf g.1 a
    exact fun h => (show l.val ∈ (base G i)ᶜ by rw [← h];exact hl) hl
  cases c <;> cases d
  · rfl
  · exact (n z.symm).elim
  · exact (n z).elim
  · rfl
theorem weight_exact (g : IsReducedTree G (castLen ℓ)) (hi : i ∈ both G univ) :
    splitWeights G ℓ (leavesIn G i)=ℓ i.1 := by
  rw [splitWeights,sumAt,if_pos (index_proper g.1 hi),sum_eq_single_of_mem i hi]
  · simp
  · intro j hj ji
    rw [inter_univ,if_neg fun eq => ji (index_unique g hj hi eq)]
theorem covers_of_weights (g : IsReducedTree G (castLen ℓ)) (h : IsReducedTree H (castLen m))
    (σ : Leaf G ≃ Leaf H)
    (eq : ∀ A, splitWeights G ℓ A=splitWeights H m (A.map σ.toEmbedding)) :
    Covers σ (castLen ℓ) (castLen m) := by
  intro e he U p
  obtain ⟨i,hi,rfl,rfl⟩ := zone_of_side g.1 he p
  have z := eq (leavesIn G i)
  rw [weight_exact g hi] at z
  have pos : 0< splitWeights H m ((leavesIn G i).map σ.toEmbedding) := by
    rw [← z]; exact (as_system g).pos i hi
  obtain ⟨_,j,hj,ej⟩ := ((as_system h).active _ _).mp pos
  rw [inter_univ] at ej
  rw [← ej,weight_exact h hj] at z
  refine ⟨j.1,actual H (mem_product.mp hj).1,zone H j,zone_ok H h.1 hj,?_,?_⟩
  · intro l
    rw [← mem_leavesIn,← mem_leavesIn,ej]
    simp
  · show (m j.1:ℝ)=(ℓ i.1:ℝ)
    rw [z]
theorem rigid_of_weights (g : IsReducedTree G (castLen ℓ)) (h : IsReducedTree H (castLen m))
    (σ : Leaf G ≃ Leaf H)
    (eq : ∀ A, splitWeights G ℓ A=splitWeights H m (A.map σ.toEmbedding)) :
    rigid G (castLen ℓ) H (castLen m) := by
  have b : Covers σ.symm (castLen m) (castLen ℓ) := by
    apply covers_of_weights h g
    intro A
    rw [eq]
    congr 1
    ext x
    simp
  obtain ⟨φ,t,_⟩ := isometry g h (covers_of_weights g h σ eq) b
  exact ⟨φ,t⟩
end
end ELModel
end
-- Recovery
section
open Finset Splits
namespace ELModel
theorem from_splits (recover : ∀ n, 2 ≤ n → Recover n) : RealCase := by
  apply reduction.mpr
  intro V _ _ G _ ℓ W _ _ H _ m _ _ g h p
  obtain ⟨n,r⟩ := extract _ _ _ _ g h p
  have : Nonempty (Leaf G) := Fintype.card_pos_iff.mp ((by decide : 0< 2).trans_le g.2.1)
  have : Nonempty (Leaf H) := Fintype.card_pos_iff.mp ((by decide : 0< 2).trans_le h.2.1)
  have t := recover _ g.2.1 (graph_good g) (graph_good h)
    card_univ (card_univ.trans n.symm) (by unfold law; rw [real_spans,real_spans];exact r)
  obtain ⟨σ,hσ⟩ := t.equiv
  exact rigid_of_weights g h σ hσ
end ELModel
end
-- Reconstruction
section
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}
theorem Good.vertex_step [Nonempty α] [Nonempty β] (p : Good s W u) (q : Good t V v)
    (n : s.card=t.card) (same : nu s W=nu t V) (c : Central s u)
    (many : 2< s.card) (ih : ∀ j,2≤ j → j< s.card → Recover j) : Same s u t v := by
  obtain ⟨m,x⟩ := p.peak many
  have y := x.transfer p q n same
  have h := p.central_transfer q n same c
  have k : Comparison s W (short s u) t V (short t v) m :=
    ⟨x.centered p c,y.centered q h,n,same⟩
  exact center_unique p q many (many.trans_eq n) c h (k.unique ih)
theorem reconstruct (n : ℕ) (le : 2≤ n) : Recover n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le.eq_or_lt with e|e
    · rw [← e];exact recover_two
    intro X Y _ _ _ _ s t W u V v p q cs ct law_eq
    have k := cs.trans ct.symm
    have z := (same_nu k).mp law_eq
    have l := e.trans_eq cs.symm
    by_cases c : Central s u
    · exact p.vertex_step q k z c l (by rw [cs];exact fun j lo hi => ih j hi lo)
    · obtain ⟨A,h⟩ := not_forall.mp c
      have hA := not_not.mp h
      have w := hA.2
      exact p.balanced_step q k z hA l (ih _ (by omega) (by omega))
end
end Splits
namespace ELModel
theorem reconstruction : RealCase := from_splits Splits.reconstruct
end ELModel
end

theorem OMA.solution : type_of% @OMA.S_evans_lanoue_tree_from_random_subtree_lengths.main := by
  intro V _ _ G _ ℓ V' _ _ H _ ℓ' g h observed
  exact ELModel.reconstruction G ℓ H ℓ' g h observed
