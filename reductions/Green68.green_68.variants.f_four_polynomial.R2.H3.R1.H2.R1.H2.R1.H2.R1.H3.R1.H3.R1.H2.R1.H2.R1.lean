import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

section

/- Copied from Green68QuadraticPencilExtract.lean; private @eetswa7 AI-assisted research. Original source attribution retained below. -/

/-! Credit @eetswa7 (AI-assisted). Even finite differences recover the
quadratic matrix of the normalized smooth sheet as a linear pencil
whenever each fixed-leading-coordinate section is quadratic. -/
namespace Green68QuadraticPencilExtract
open Finset MvPolynomial
variable {K:Type*} [Field K]

private noncomputable def qeven (Q:MvPolynomial (Fin 3) K) (r u v:K) : K :=
  eval ![r,u,v] Q + eval ![r,-u,-v] Q - 2*eval ![r,0,0] Q

lemma even_monomial (a b c:ℕ) (h:a+b+c≤3) (r u v:K) :
    r^a*(u^b*v^c+(-u)^b*(-v)^c-2*((0:K)^b*(0:K)^c)) =
    ((1-r)*(0:K)^a+r*(1:K)^a)*(u^b*v^c+(-u)^b*(-v)^c-2*((0:K)^b*(0:K)^c)) := by
  by_cases ha:a≤1
  · have hh:a=0∨a=1:=by omega
    rcases hh with hh|hh <;> subst a <;> simp <;> ring
  · have hh:(b=0∧c=0)∨(b=1∧c=0)∨(b=0∧c=1):=by omega
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp <;> norm_num

lemma qeven_affine (Q:MvPolynomial (Fin 3) K) (hd:Q.totalDegree≤3) (r u v:K) :
    qeven Q r u v=(1-r)*qeven Q 0 u v+r*qeven Q 1 u v := by
  classical
  have ev (t x y:K) : eval ![t,x,y] Q = ∑ m∈Q.support,Q.coeff m*(t^(m 0)*x^(m 1)*y^(m 2)) := by
    rw [MvPolynomial.eval_eq']
    apply Finset.sum_congr rfl
    intro m hm
    simp [Fin.prod_univ_three]
  simp only [qeven,ev,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg : m 0+m 1+m 2≤3 := by
    have hh := (MvPolynomial.le_totalDegree hm).trans hd
    simpa [Finsupp.sum_fintype,Fin.sum_univ_three,add_assoc] using hh
  have hh := even_monomial (m 0) (m 1) (m 2) hdeg r u v
  linear_combination (Q.coeff m)*hh

private def qform (C:K→Fin 10→K) (r t u v:K) : K :=
  C r 0*t^2+C r 1*u^2+C r 2*v^2+2*C r 3*t*u+2*C r 4*t*v+2*C r 5*u*v

theorem qform_affine (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hQ:Q.totalDegree≤3) (C:K→Fin 10→K) (h2:(2:K)≠0)
    (hrep:∀ r t u v,
      r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        qform C r t u v+2*C r 6*t+2*C r 7*u+2*C r 8*v+C r 9)
    (r t u v:K) : qform C r t u v=(1-r)*qform C 0 t u v+r*qform C 1 t u v := by
  have hdiff (r t u v:K) : qeven Q r u v+2*r*t^2+
      (eval ![u,v] P-eval ![-u,-v] P)*t=2*qform C r t u v := by
    unfold qeven qform
    have h1:=hrep r t u v
    have hm:=hrep r (-t) (-u) (-v)
    have h0:=hrep r 0 0 0
    unfold qform at h1 hm h0
    linear_combination h1+hm-2*h0
  have hh : 2*(qform C r t u v-((1-r)*qform C 0 t u v+r*qform C 1 t u v))=0 := by
    linear_combination -hdiff r t u v+(1-r)*hdiff 0 t u v+r*hdiff 1 t u v+qeven_affine Q hQ r u v
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h2)

theorem coefficients_affine (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hQ:Q.totalDegree≤3) (C:K→Fin 10→K) (h2:(2:K)≠0)
    (hrep:∀ r t u v,
      r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        qform C r t u v+2*C r 6*t+2*C r 7*u+2*C r 8*v+C r 9)
    (r:K) : ∀ i:Fin 6,C r (Fin.castLE (by decide : 6≤10) i)=
      (1-r)*C 0 (Fin.castLE (by decide : 6≤10) i)+r*C 1 (Fin.castLE (by decide : 6≤10) i) := by
  have H:=qform_affine P Q hQ C h2 hrep r
  have h0 : C r 0=(1-r)*C 0 0+r*C 1 0 := by simpa [qform] using H 1 0 0
  have h1 : C r 1=(1-r)*C 0 1+r*C 1 1 := by simpa [qform] using H 0 1 0
  have h2' : C r 2=(1-r)*C 0 2+r*C 1 2 := by simpa [qform] using H 0 0 1
  have h3 : C r 3=(1-r)*C 0 3+r*C 1 3 := by
    have h:=H 1 1 0
    simp [qform] at h
    have hh:2*(C r 3-((1-r)*C 0 3+r*C 1 3))=0 := by linear_combination h-h0-h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h2)
  have h4 : C r 4=(1-r)*C 0 4+r*C 1 4 := by
    have h:=H 1 0 1
    simp [qform] at h
    have hh:2*(C r 4-((1-r)*C 0 4+r*C 1 4))=0 := by linear_combination h-h0-h2'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h2)
  have h5 : C r 5=(1-r)*C 0 5+r*C 1 5 := by
    have h:=H 0 1 1
    simp [qform] at h
    have hh:2*(C r 5-((1-r)*C 0 5+r*C 1 5))=0 := by linear_combination h-h1-h2'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h2)
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2'
  · exact h3
  · exact h4
  · exact h5

end Green68QuadraticPencilExtract

/- Copied from Green68FixedRCubicTop.lean; private @eetswa7 AI-assisted research. Original source attribution retained below. -/

/-! Credit @eetswa7 (AI-assisted). Exact fixed-r quadratic/cubic
coefficient decomposition of normalized cubic sheets. -/
namespace Green68FixedRCubicTop
open Finset MvPolynomial
variable {K:Type*} [Field K]

private noncomputable def qCoeff (Q:MvPolynomial (Fin 3) K) (r:K) (b c:ℕ) : K :=
  ∑ m∈Q.support, if m 1=b ∧ m 2=c then Q.coeff m*r^(m 0) else 0

lemma monomial_degree (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3)
    (m:Fin 3→₀ℕ) (hm:m∈Q.support) : m 0+m 1+m 2≤3 := by
  have hh:=(MvPolynomial.le_totalDegree hm).trans hQ
  simpa [Finsupp.sum_fintype,Fin.sum_univ_three,add_assoc] using hh

lemma qCoeff_top_constant (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3)
    (r:K) (b c:ℕ) (hbc:b+c=3) :
    qCoeff Q r b c=qCoeff Q 0 b c := by
  classical
  unfold qCoeff
  apply Finset.sum_congr rfl
  intro m hm
  split_ifs with h
  · have hd:=monomial_degree Q hQ m hm
    have hm0:m 0=0:=by omega
    simp [hm0]
  · rfl

private noncomputable def top (Q:MvPolynomial (Fin 3) K) (u v:K) : K :=
  qCoeff Q 0 3 0*u^3+qCoeff Q 0 2 1*u^2*v+qCoeff Q 0 1 2*u*v^2+qCoeff Q 0 0 3*v^3

theorem exact_expansion (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) (r u v:K) :
    eval ![r,u,v] Q =
      qCoeff Q r 0 0+qCoeff Q r 1 0*u+qCoeff Q r 0 1*v+
      qCoeff Q r 2 0*u^2+qCoeff Q r 1 1*u*v+qCoeff Q r 0 2*v^2+top Q u v := by
  classical
  unfold top
  rw [←qCoeff_top_constant Q hQ r 3 0 (by decide),
      ←qCoeff_top_constant Q hQ r 2 1 (by decide),
      ←qCoeff_top_constant Q hQ r 1 2 (by decide),
      ←qCoeff_top_constant Q hQ r 0 3 (by decide)]
  have ev : eval ![r,u,v] Q = ∑ m∈Q.support,Q.coeff m*(r^(m 0)*u^(m 1)*v^(m 2)) := by
    rw [MvPolynomial.eval_eq']
    apply Finset.sum_congr rfl
    intro m hm
    simp [Fin.prod_univ_three]
  rw [ev]
  simp only [qCoeff,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hd:=monomial_degree Q hQ m hm
  have hcases : (m 1=0∧m 2=0)∨(m 1=1∧m 2=0)∨(m 1=0∧m 2=1)∨
    (m 1=2∧m 2=0)∨(m 1=1∧m 2=1)∨(m 1=0∧m 2=2)∨
    (m 1=3∧m 2=0)∨(m 1=2∧m 2=1)∨(m 1=1∧m 2=2)∨(m 1=0∧m 2=3) := by omega
  rcases hcases with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|
    ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  all_goals simp [h1,h2] <;> ring

theorem affine_expansion (P:MvPolynomial (Fin 2) K) (hP:P.totalDegree≤1) (u v:K) :
    eval ![u,v] P =
      eval ![0,0] P+(eval ![1,0] P-eval ![0,0] P)*u+
      (eval ![0,1] P-eval ![0,0] P)*v := by
  classical
  have ev (a b:K):eval ![a,b] P=∑ m∈P.support,P.coeff m*(a^(m 0)*b^(m 1)) := by
    rw [MvPolynomial.eval_eq']
    apply Finset.sum_congr rfl; intro m hm
    simp [Fin.prod_univ_two]
  simp only [ev,Finset.sum_mul,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hd : m 0+m 1≤1 := by
    have hh:=(MvPolynomial.le_totalDegree hm).trans hP
    simpa [Finsupp.sum_fintype,Fin.sum_univ_two] using hh
  have hcases:(m 0=0∧m 1=0)∨(m 0=1∧m 1=0)∨(m 0=0∧m 1=1):=by omega
  rcases hcases with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [h1,h2]

theorem quadratic_rep_iff_top_zero (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hP:P.totalDegree≤1) (hQ:Q.totalDegree≤3) (h2:(2:K)≠0) (h3:(3:K)≠0) :
    (∃ C:K→Fin 10→K, ∀ r t u v,
      r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        C r 0*t^2+C r 1*u^2+C r 2*v^2+2*C r 3*t*u+2*C r 4*t*v+2*C r 5*u*v+
          2*C r 6*t+2*C r 7*u+2*C r 8*v+C r 9) ↔ ∀ u v,top Q u v=0 := by
  constructor
  · rintro ⟨C,hC⟩ u v
    have h0:=hC 0 0 0 0
    have h1:=hC 0 0 u v
    have h2v:=hC 0 0 (2*u) (2*v)
    have h3v:=hC 0 0 (3*u) (3*v)
    simp only [mul_zero,zero_mul,zero_add,zero_pow (by decide : 2≠0),add_zero] at h0 h1 h2v h3v
    rw [exact_expansion Q hQ] at h0 h1 h2v h3v
    unfold top at h0 h1 h2v h3v ⊢
    have hf : (6:K)*(qCoeff Q 0 3 0*u^3+qCoeff Q 0 2 1*u^2*v+
      qCoeff Q 0 1 2*u*v^2+qCoeff Q 0 0 3*v^3)=0 := by
      linear_combination h3v-3*h2v+3*h1-h0
    have h6:(6:K)≠0 := by simpa only [show (6:K)=2*3 by norm_num] using mul_ne_zero h2 h3
    exact (mul_eq_zero.mp hf).resolve_left h6
  · intro ht
    refine ⟨fun r=>![r,qCoeff Q r 2 0,qCoeff Q r 0 2,
      (eval ![1,0] P-eval ![0,0] P)/2,(eval ![0,1] P-eval ![0,0] P)/2,
      qCoeff Q r 1 1/2,eval ![0,0] P/2,qCoeff Q r 1 0/2,qCoeff Q r 0 1/2,qCoeff Q r 0 0],?_⟩
    intro r t u v
    rw [exact_expansion Q hQ,affine_expansion P hP,ht]
    dsimp
    field_simp
    ring
end Green68FixedRCubicTop

/- Copied from Green68ProjectiveChartLossBound.lean; private @eetswa7 AI-assisted research. Original source attribution retained below. -/

/-! Local official reduction support. Credit @eetswa7 with OpenAI Dot agents.
Arbitrary rational projective chart loses at most two q² points of a cap,
with no line-free hypothesis. -/
namespace Green68ProjectiveChartLossBound
open Finset
variable {K : Type*} [Field K]
theorem affine_equiv_collinear (f : (Fin 4→K) ≃ (Fin 4→K)) (D : (Fin 4→K)→(Fin 4→K))
    (hl : ∀ x v (t : K), f (x+t • v)=f x+t • D v)
    (S : Set (Fin 4→K)) (hS : Collinear K S) : Collinear K (f '' S) := by
  rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simpa using hS
  · rw [collinear_iff_of_mem ha] at hS
    obtain ⟨v,hv⟩ := hS
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨f a,D v,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨s,hs⟩ := hv x hx
    change x=s • v+a at hs
    have hx' : x=a+s • v := by simpa [add_comm] using hs
    refine ⟨s,?_⟩
    change f x=s • D v+f a
    rw [hx',hl,add_comm]

theorem affine_equiv_cap (f : (Fin 4→K) ≃ (Fin 4→K)) (D : (Fin 4→K)→(Fin 4→K))
    (hl : ∀ x v (t : K), f.symm (x+t • v)=f.symm x+t • D v)
    (B : Finset (Fin 4→K)) (cap : (∀ S⊆B,S.card=3 → ¬ Collinear K (S : Set (Fin 4→K)))) :
    (∀ S⊆B.map f.toEmbedding,S.card=3 → ¬ Collinear K (S : Set (Fin 4→K))) := by
  classical
  intro S hS hcard hcol
  let T:=S.map f.symm.toEmbedding
  have hT : T⊆B := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_map.mp hx
    obtain ⟨z,hz,hzy⟩ := mem_map.mp (hS hy)
    have he : f z=y:=hzy
    have he' : f.symm y=x:=hxy
    rw [← he,f.symm_apply_apply] at he'
    simpa [← he'] using hz
  apply cap T hT (by simpa [T] using hcard)
  have h := affine_equiv_collinear f.symm D hl (S : Set (Fin 4→K)) hcol
  simpa [T] using h

variable [Fintype K] [DecidableEq K]

lemma pivot_hyperplane_cap_bound (S:Finset (Fin 4→K))
    (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (a b c d e:K) (hc:c≠0)
    (hz:∀ x∈S,a+b*x 0+c*x 1+d*x 2+e*x 3=0) :
    S.card≤2*(Fintype.card K)^2 := by
  classical
  have hf (w:K×K) : (S.filter fun x=>(x 0,x 2)=w).card≤2 :=by
    by_contra! h
    obtain ⟨T,hTU,hT⟩:=exists_subset_card_eq (by omega:3≤(S.filter fun x=>(x 0,x 2)=w).card)
    have hS:T⊆S:=hTU.trans (filter_subset _ _)
    apply cap T hS hT
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2
      ⟨![w.1,-(a+b*w.1+d*w.2)/c,w.2,0],![0,-e/c,0,1],?_⟩
    intro x hx
    have hxU:=mem_filter.mp (hTU hx)
    have h0:x 0=w.1:=congrArg Prod.fst hxU.2
    have h2:x 2=w.2:=congrArg Prod.snd hxU.2
    have h1:x 1=(-e/c)*x 3+(-(a+b*w.1+d*w.2)/c) :=by
      have h:=hz x hxU.1
      rw [h0,h2] at h
      have he:x 1=(-e*x 3-(a+b*w.1+d*w.2))/c:=by
        apply (eq_div_iff hc).mpr
        linear_combination h
      rw [he]
      ring
    refine ⟨x 3,?_⟩
    funext i;fin_cases i <;> simp [h0,h1,h2] <;> ring
  rw [show S.card=∑ w:K×K,(S.filter fun x=>(x 0,x 2)=w).card from
    card_eq_sum_card_fiberwise (f:=fun x:Fin 4→K=>(x 0,x 2)) (t:=univ) (fun _ _=>mem_univ _)]
  calc
    _≤∑ _w:K×K,2 :=sum_le_sum (fun w _=>hf w)
    _= _ :=by simp [pow_two,mul_comm,mul_left_comm,mul_assoc]

lemma affine_form_cap_bound (S:Finset (Fin 4→K))
    (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (a:K) (c:Fin 4→K) (hn:a≠0∨c≠0)
    (hz:∀ x∈S,a+∑ i:Fin 4,c i*x i=0) :
    S.card≤2*(Fintype.card K)^2 := by
  classical
  by_cases hc:c=0
  · have ha:a≠0:=by simpa [hc] using hn
    have hS:S=∅ :=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact ha (by simpa [hc] using hz x hx)
    simp [hS]
  · have hi:∃ i:Fin 4,c i≠0 :=by
      by_contra! h
      exact hc (funext h)
    obtain ⟨i,hi⟩:=hi
    let e:Fin 4≃Fin 4:=Equiv.swap 1 i
    let E:(Fin 4→K)≃(Fin 4→K):={
      toFun:=fun x j=>x (e j)
      invFun:=fun y j=>y (e.symm j)
      left_inv:=by intro x;funext j;simp
      right_inv:=by intro x;funext j;simp}
    let T:=S.map E.toEmbedding
    have hcap:∀ U⊆T,U.card=3→¬Collinear K (U:Set (Fin 4→K)) :=
      affine_equiv_cap E E.symm (by intro x v t; rfl) S cap
    have hc':c (e 1)≠0 :=by simpa [e] using hi
    have hT : ∀ y∈T,a+(c (e 0))*y 0+(c (e 1))*y 1+(c (e 2))*y 2+(c (e 3))*y 3=0 :=by
      intro y hy
      obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
      have hsum: (∑ j:Fin 4,c (e j)*(E x) j)=∑ j:Fin 4,c j*x j :=by
        change (∑ j:Fin 4,c (e j)*x (e j))=_
        exact Fintype.sum_equiv e _ _ (fun _=>rfl)
      have he:=hz x hx
      rw [←hsum,Fin.sum_univ_four] at he
      linear_combination he
    have h:=pivot_hyperplane_cap_bound T hcap a (c (e 0)) (c (e 1)) (c (e 2)) (c (e 3)) hc' hT
    simpa [T] using h

/-- Nonzero leading coordinate of a rational projective transform defines
either an empty discarded affine locus or an affine hyperplane. -/
lemma common_chart_discard_bound
    (L:(Fin 5→K)≃ₗ[K](Fin 5→K))
    (S:Finset (Fin 4→K))
    (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))) :
    (S.filter fun x=>L (Fin.cons 1 x) 0=0).card≤2*(Fintype.card K)^2 :=by
  classical
  let a:=L (Pi.single (0:Fin 5) 1) 0
  let c:Fin 4→K:=fun i=>L (Pi.single i.succ 1) 0
  have expand (v:Fin 5→K) : L v 0=∑ j:Fin 5,v j*L (Pi.single j 1) 0 :=by
    have hv:∑ j:Fin 5,v j•(Pi.single j 1:Fin 5→K)=v:=by
      funext i
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · simp
    conv_lhs=>rw [←hv]
    simp [map_sum]
  have hn:a≠0∨c≠0:=by
    by_contra! h
    let v:=L.symm (Pi.single (0:Fin 5) 1)
    have he:=expand v
    rw [Fin.sum_univ_succ] at he
    have hv:L v 0=1:=by simp [v]
    rw [hv] at he
    have he':1=v 0*a+∑ j:Fin 4,v j.succ*c j :=he
    simp [h.1,h.2] at he'
  apply affine_form_cap_bound _ (fun T hT hn=>cap T (hT.trans (filter_subset _ _)) hn) a c hn
  intro x hx
  have he:=expand (Fin.cons 1 x)
  rw [(mem_filter.mp hx).2,Fin.sum_univ_succ] at he
  have hh:0=a+∑ j:Fin 4,x j*c j :=by
    simpa [a,c] using he
  simpa [mul_comm] using hh.symm
end Green68ProjectiveChartLossBound

/- Copied from Green68LinearSubstitution.lean; private @eetswa7 AI-assisted research. Original source attribution retained below. -/

/-! Credit @eetswa7 (AI-assisted). Linear coordinate substitutions preserve
total degree, and invertible binary changes preserve the exact cap and
no-line hypotheses in normalized smooth sheets. -/
namespace Green68LinearSubstitution
open Finset MvPolynomial
variable {K:Type*} [Field K]

theorem degree_bind_le {σ τ:Type*} [Fintype σ]
    (f:σ→MvPolynomial τ K) (hf:∀ i,(f i).totalDegree≤1)
    (Q:MvPolynomial σ K) : (bind₁ f Q).totalDegree≤Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ i∈m.support,m i := by
      apply sum_le_sum
      intro i hi
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hf i))
    _ ≤ Q.totalDegree := by simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hm

theorem eval_bind {σ τ:Type*} (f:σ→MvPolynomial τ K)
    (Q:MvPolynomial σ K) (y:τ→K) : eval y (bind₁ f Q)=eval (fun i=>eval y (f i)) Q := by
  change aeval y (bind₁ f Q)=aeval (fun i=>aeval y (f i)) Q
  rw [aeval_bind₁]

private noncomputable def subP (a b c d:K) (P:MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  bind₁ ![C a*X 0+C c*X 1,C b*X 0+C d*X 1] P

private noncomputable def subQ (a b c d:K) (Q:MvPolynomial (Fin 3) K) : MvPolynomial (Fin 3) K :=
  bind₁ ![X 0,C a*X 1+C c*X 2,C b*X 1+C d*X 2] Q

private lemma deg_lin (a c:K) (i j:Fin 3) :
    (C a*X i+C c*X j : MvPolynomial (Fin 3) K).totalDegree≤1 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)

theorem subP_degree (a b c d:K) (P:MvPolynomial (Fin 2) K) :
    (subP a b c d P).totalDegree≤P.totalDegree := by
  unfold subP
  apply degree_bind_le
  intro i
  fin_cases i <;> change (_ + _ : MvPolynomial (Fin 2) K).totalDegree≤1 <;>
    apply (totalDegree_add _ _).trans <;> apply max_le <;>
      exact (totalDegree_mul _ _).trans (by simp)

theorem subQ_degree (a b c d:K) (Q:MvPolynomial (Fin 3) K) :
    (subQ a b c d Q).totalDegree≤Q.totalDegree := by
  unfold subQ
  apply degree_bind_le
  intro i
  fin_cases i
  · simp
  · exact deg_lin _ _ _ _
  · exact deg_lin _ _ _ _

theorem subP_eval (a b c d u v:K) (P:MvPolynomial (Fin 2) K) :
    eval ![u,v] (subP a b c d P)=eval ![a*u+c*v,b*u+d*v] P := by
  unfold subP
  rw [eval_bind]
  congr 2
  funext i; fin_cases i <;> simp

theorem subQ_eval (a b c d r u v:K) (Q:MvPolynomial (Fin 3) K) :
    eval ![r,u,v] (subQ a b c d Q)=eval ![r,a*u+c*v,b*u+d*v] Q := by
  unfold subQ
  rw [eval_bind]
  congr 2
  funext i; fin_cases i <;> simp

theorem extension_basis (a b:K) (h:a≠0∨b≠0) : ∃ c d:K,a*d-b*c≠0 := by
  by_cases ha:a=0
  · exact ⟨1,0,by simpa [ha] using h.resolve_left (by simp [ha])⟩
  · exact ⟨0,1,by simpa using ha⟩

private def uvMap (a b c d:K) (x:Fin 4→K) : Fin 4→K :=
  ![x 0,x 1,a*x 2+c*x 3,b*x 2+d*x 3]

private noncomputable def uvInv (a b c d:K) (x:Fin 4→K) : Fin 4→K :=
  ![x 0,x 1,(d*x 2-c*x 3)/(a*d-b*c),(-b*x 2+a*x 3)/(a*d-b*c)]

private noncomputable def uvEquiv (a b c d:K) (h:a*d-b*c≠0) : (Fin 4→K) ≃ (Fin 4→K) where
  toFun:=uvMap a b c d
  invFun:=uvInv a b c d
  left_inv:=by
    intro x; funext i; fin_cases i
    · rfl
    · rfl
    · change (d*(a*x 2+c*x 3)-c*(b*x 2+d*x 3))/(a*d-b*c)=x 2
      apply (div_eq_iff h).mpr; ring
    · change (-b*(a*x 2+c*x 3)+a*(b*x 2+d*x 3))/(a*d-b*c)=x 3
      apply (div_eq_iff h).mpr; ring
  right_inv:=by
    intro x; funext i; fin_cases i
    · rfl
    · rfl
    · change a*((d*x 2-c*x 3)/(a*d-b*c))+c*((-b*x 2+a*x 3)/(a*d-b*c))=x 2
      rw [←mul_div_assoc,←mul_div_assoc,←add_div]
      apply (div_eq_iff h).mpr; ring
    · change b*((d*x 2-c*x 3)/(a*d-b*c))+d*((-b*x 2+a*x 3)/(a*d-b*c))=x 3
      rw [←mul_div_assoc,←mul_div_assoc,←add_div]
      apply (div_eq_iff h).mpr; ring

theorem uvMap_line (a b c d:K) (x v:Fin 4→K) (s:K) :
    uvMap a b c d (x+s•v)=uvMap a b c d x+s•uvMap a b c d v := by
  funext i; fin_cases i <;> simp [uvMap,Pi.add_apply,Pi.smul_apply] <;> ring

theorem uvInv_line (a b c d:K) (x v:Fin 4→K) (s:K) :
    uvInv a b c d (x+s•v)=uvInv a b c d x+s•uvInv a b c d v := by
  funext i; fin_cases i <;> simp [uvInv,Pi.add_apply,Pi.smul_apply] <;> ring

theorem uvMap_zero (a b c d:K) : uvMap a b c d (0:Fin 4→K)=0 := by
  funext i;fin_cases i <;> simp [uvMap]

theorem uvInv_zero (a b c d:K) : uvInv a b c d (0:Fin 4→K)=0 := by
  funext i;fin_cases i <;> simp [uvInv]

private noncomputable def model (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (x:Fin 4→K) : K :=
  x 0*(x 1)^2+x 1*eval ![x 2,x 3] P+eval ![x 0,x 2,x 3] Q

theorem model_sub (a b c d:K) (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (x:Fin 4→K) :
    model (subP a b c d P) (subQ a b c d Q) x=model P Q (uvMap a b c d x) := by
  unfold model
  rw [subP_eval,subQ_eval]
  simp [uvMap]

theorem cap_sub (a b c d:K) (h:a*d-b*c≠0)
    (V:Finset (Fin 4→K))
    (cap:∀ T⊆V,T.card=3→¬Collinear K (T:Set (Fin 4→K))) :
    ∀ T⊆V.map (uvEquiv a b c d h).symm.toEmbedding,T.card=3→¬Collinear K (T:Set (Fin 4→K)) := by
  apply Green68ProjectiveChartLossBound.affine_equiv_cap (uvEquiv a b c d h).symm
    (uvMap a b c d) _ V cap
  intro x v s
  exact uvMap_line a b c d x v s

theorem zero_and_noline_sub (a b c d:K) (h:a*d-b*c≠0)
    (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (V:Finset (Fin 4→K))
    (hzero:∀ x∈V, model P Q x=0)
    (hnoline:∀ x∈V,∀ v:Fin 4→K,v≠0→∃ s:K,model P Q (x+s•v)≠0) :
    (∀ x∈V.map (uvEquiv a b c d h).symm.toEmbedding, model (subP a b c d P) (subQ a b c d Q) x=0) ∧
    (∀ x∈V.map (uvEquiv a b c d h).symm.toEmbedding,∀ v:Fin 4→K,v≠0→∃ s:K,
       model (subP a b c d P) (subQ a b c d Q) (x+s•v)≠0) := by
  classical
  let e:=uvEquiv a b c d h
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,he⟩:=mem_map.mp hx
    have hey:uvMap a b c d x=y := by
      change e x=y
      rw [←he]; exact e.apply_symm_apply y
    rw [model_sub,hey]
    exact hzero y hy
  · intro x hx v hv
    obtain ⟨y,hy,he⟩:=mem_map.mp hx
    have hey:uvMap a b c d x=y := by
      change e x=y
      rw [←he]; exact e.apply_symm_apply y
    have hnv:uvMap a b c d v≠0 := by
      intro hz
      apply hv
      apply e.injective
      change uvMap a b c d v=uvMap a b c d 0
      rw [uvMap_zero,hz]
    obtain ⟨s,hs⟩:=hnoline y hy _ hnv
    refine ⟨s,?_⟩
    rw [model_sub,uvMap_line,hey]
    exact hs

end Green68LinearSubstitution

/- Copied from Green68CubicRootNormalization.lean; private @eetswa7 AI-assisted research. Original source attribution retained below. -/

/-! Credit @eetswa7 (AI-assisted). A rational root of the binary cubic
leading term allows an invertible direction change removing the pure
u³ term. Rootless leading cubic forbids every nonconstant fixed-r line
at nonzero r, regardless of lower terms. -/
namespace Green68CubicRootNormalization
open Finset MvPolynomial
open Green68FixedRCubicTop Green68LinearSubstitution
variable {K:Type*} [Field K]

theorem third_diff (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3)
    (r u v a b:K) :
    eval ![r,u+3*a,v+3*b] Q-3*eval ![r,u+2*a,v+2*b] Q+
      3*eval ![r,u+a,v+b] Q-eval ![r,u,v] Q=6*top Q a b := by
  rw [exact_expansion Q hQ,exact_expansion Q hQ,exact_expansion Q hQ,exact_expansion Q hQ]
  unfold top
  ring

theorem top_sub (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3)
    (a b c d u v:K) (h6:(6:K)≠0) :
    top (subQ a b c d Q) u v=top Q (a*u+c*v) (b*u+d*v) := by
  have hq := (subQ_degree a b c d Q).trans hQ
  have h₁:=third_diff (subQ a b c d Q) hq 0 0 0 u v
  have h₂:=third_diff Q hQ 0 0 0 (a*u+c*v) (b*u+d*v)
  simp only [zero_add,subQ_eval,mul_zero,add_zero] at h₁ h₂
  rw [show a*(3*u)+c*(3*v)=3*(a*u+c*v) by ring,
      show b*(3*u)+d*(3*v)=3*(b*u+d*v) by ring,
      show a*(2*u)+c*(2*v)=2*(a*u+c*v) by ring,
      show b*(2*u)+d*(2*v)=2*(b*u+d*v) by ring] at h₁
  have he:6*(top (subQ a b c d Q) u v-top Q (a*u+c*v) (b*u+d*v))=0 := by
    linear_combination h₂-h₁
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h6)

theorem top_degreeOf (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3)
    (h:top Q 1 0=0) : Q.degreeOf 1≤2 := by
  classical
  have hC:qCoeff Q 0 3 0=0 := by simpa [top] using h
  apply degreeOf_le_iff.mpr
  intro m hm
  have hd:=monomial_degree Q hQ m hm
  by_contra! hn
  have hm0:m 0=0:=by omega
  have hm1:m 1=3:=by omega
  have hm2:m 2=0:=by omega
  unfold qCoeff at hC
  rw [Finset.sum_eq_single m] at hC
  · have hz:Q.coeff m=0:=by simpa [hm0,hm1,hm2] using hC
    exact (Finsupp.mem_support_iff.mp hm) hz
  · intro n hn hnm
    split_ifs with he
    · exfalso
      have hnd:=monomial_degree Q hQ n hn
      apply hnm
      ext i; fin_cases i
      · simp only [Fin.zero_eta] at *
        omega
      · exact he.1.trans hm1.symm
      · exact he.2.trans hm2.symm
    · rfl
  · exact fun hnm=>False.elim (hnm hm)

theorem fixed_r_rootless_noline
    (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hP:P.totalDegree≤1) (hQ:Q.totalDegree≤3) (h2:(2:K)≠0) (h6:(6:K)≠0)
    (hroot:∀ a b:K,a≠0∨b≠0→top Q a b≠0)
    (x v:Fin 4→K) (hr:x 0≠0) (hv:v≠0) (hvr:v 0=0) :
    ∃ s:K,model P Q (x+s•v)≠0 := by
  classical
  by_contra! h
  have ev(s:K):x 0*(x 1+s*v 1)^2+(x 1+s*v 1)*eval ![x 2+s*v 2,x 3+s*v 3] P+
    eval ![x 0,x 2+s*v 2,x 3+s*v 3] Q=0 := by
    have e:=h s
    simpa [model,Pi.add_apply,Pi.smul_apply,hvr] using e
  by_cases hdir:v 2≠0∨v 3≠0
  · have h0:=ev 0
    have h1:=ev 1
    have h2v:=ev 2
    have h3v:=ev 3
    rw [affine_expansion P hP,exact_expansion Q hQ] at h0 h1 h2v h3v
    have hc:6*top Q (v 2) (v 3)=0 := by
      unfold top at *
      linear_combination h3v-3*h2v+3*h1-h0
    exact (hroot _ _ hdir) ((mul_eq_zero.mp hc).resolve_left h6)
  · push_neg at hdir
    obtain ⟨hvu,hvv⟩:=hdir
    have hv1:v 1≠0:=by
      intro h1
      apply hv
      funext i; fin_cases i <;> simp [hvr,h1,hvu,hvv]
    have h0:=ev 0
    have h1:=ev 1
    have hm:=ev (-1)
    simp [hvu,hvv] at h0 h1 hm
    have hc:2*x 0*(v 1)^2=0:=by linear_combination h1+hm-2*h0
    exact (mul_ne_zero (mul_ne_zero h2 hr) (pow_ne_zero _ hv1)) hc

end Green68CubicRootNormalization

/- Copied from Green68CubicRootTransport.lean; private @eetswa7 AI-assisted research. Original source attribution retained below. -/

/-! Credit @eetswa7 (AI-assisted). Transfer the nonzero cubic-top condition
through the invertible binary coordinate change. -/
namespace Green68CubicRootTransport
open Green68FixedRCubicTop Green68LinearSubstitution Green68CubicRootNormalization
open Finset MvPolynomial
variable {K:Type*} [Field K]

theorem top_sub_nonzero (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3)
    (a b c d:K) (hd:a*d-b*c≠0) (h6:(6:K)≠0)
    (hn:¬∀ u v,top Q u v=0) : ¬∀ u v,top (subQ a b c d Q) u v=0 := by
  intro hz
  apply hn
  intro u v
  let x:Fin 4→K:=![0,0,u,v]
  let y:Fin 4→K:=(uvEquiv a b c d hd).symm x
  have he:uvMap a b c d y=x := (uvEquiv a b c d hd).apply_symm_apply x
  have h₁:a*y 2+c*y 3=u := congrFun he 2
  have h₂:b*y 2+d*y 3=v := congrFun he 3
  have ht:=top_sub Q hQ a b c d (y 2) (y 3) h6
  rw [hz,h₁,h₂] at ht
  exact ht.symm

theorem rootless_iff_third_diff (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) (h6:(6:K)≠0) :
    (∀ a b:K,a≠0∨b≠0→top Q a b≠0) ↔
    ∀ a b:K,a≠0∨b≠0→
      eval ![0,3*a,3*b] Q-3*eval ![0,2*a,2*b] Q+
        3*eval ![0,a,b] Q-eval ![0,0,0] Q≠0 := by
  have h (a b:K):eval ![0,3*a,3*b] Q-3*eval ![0,2*a,2*b] Q+3*eval ![0,a,b] Q-eval ![0,0,0] Q = 6*top Q a b := by
    simpa only [zero_add] using third_diff Q hQ 0 0 0 a b
  constructor
  · intro hroot a b hab
    rw [h]
    exact mul_ne_zero h6 (hroot a b hab)
  · intro hroot a b hab
    have hc:=hroot a b hab
    rw [h] at hc
    exact fun he=>hc (by rw [he,mul_zero])

end Green68CubicRootTransport

/- Copied from Green68TernaryCubicTop.lean; private @eetswa7 AI-assisted research. Original source attribution retained below. -/

/-! Credit @eetswa7 (AI-assisted). For genuinely nonquadric fixed-t
sections the third directional difference of Q is exactly its homogeneous
degree-three component; a rational root direction permits a quadratic
coordinate chart. -/
namespace Green68TernaryCubicTop
open Finset MvPolynomial
variable {K:Type*} [Field K]

private noncomputable def diff (Q:MvPolynomial (Fin 3) K) (r u v a b c:K) : K :=
  eval ![r+3*a,u+3*b,v+3*c] Q-3*eval ![r+2*a,u+2*b,v+2*c] Q+
    3*eval ![r+a,u+b,v+c] Q-eval ![r,u,v] Q

theorem third_diff_top (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) (r u v a b c:K) :
    diff Q r u v a b c=6*eval ![a,b,c] (homogeneousComponent 3 Q) := by
  classical
  have ev (x y z:K) : eval ![x,y,z] Q=
      ∑ m∈Q.support,Q.coeff m*(x^(m 0)*y^(m 1)*z^(m 2)) := by
    rw [MvPolynomial.eval_eq']
    apply sum_congr rfl; intro m hm; simp [Fin.prod_univ_three]
  have evtop : eval ![a,b,c] (homogeneousComponent 3 Q)=
      ∑ m∈Q.support,if m.degree=3 then Q.coeff m*(a^(m 0)*b^(m 1)*c^(m 2)) else 0 := by
    rw [homogeneousComponent_apply,map_sum,Finset.sum_filter]
    apply sum_congr rfl
    intro m hm
    split_ifs with h
    · rw [eval_monomial]
      simp [Finsupp.prod_fintype,Fin.prod_univ_three]
    · rfl
  simp only [diff,ev,evtop,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  have hd:=Green68FixedRCubicTop.monomial_degree Q hQ m hm
  have hdeg:m.degree=m 0+m 1+m 2 := by
    change m.sum (fun _ e=>e)=_
    rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_three]
  rw [hdeg]
  have h0:m 0≤3:=by omega
  have h1:m 1≤3:=by omega
  have h2:m 2≤3:=by omega
  interval_cases e0:m 0 <;> interval_cases e1:m 1 <;> interval_cases e2:m 2
  all_goals first | omega | (norm_num <;> ring)

theorem diff_independent (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) (r u v a b c:K) :
    diff Q r u v a b c=diff Q 0 0 0 a b c := by
  rw [third_diff_top Q hQ,third_diff_top Q hQ]

theorem degreeOf_u_from_diff (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3)
    (h6:(6:K)≠0) (h:diff Q 0 0 0 0 1 0=0) : Q.degreeOf 1≤2 := by
  have hh:=Green68CubicRootNormalization.third_diff Q hQ 0 0 0 1 0
  have he:6*Green68FixedRCubicTop.top Q 1 0=0 := by
    calc
      _ = diff Q 0 0 0 0 1 0 := by simpa [diff] using hh.symm
      _ = 0 := h
  exact Green68CubicRootNormalization.top_degreeOf Q hQ ((mul_eq_zero.mp he).resolve_left h6)

theorem degreeOf_r_from_diff (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3)
    (h6:(6:K)≠0) (h:diff Q 0 0 0 1 0 0=0) : Q.degreeOf 0≤2 := by
  classical
  let e:Fin 3≃Fin 3:=Equiv.swap 0 1
  let Q':=rename e Q
  have hQ':Q'.totalDegree≤3:=(totalDegree_rename_le e Q).trans hQ
  have ev (r u v:K):eval ![r,u,v] Q'=eval ![u,r,v] Q := by
    unfold Q'
    rw [eval_rename]
    congr 2
    funext i;fin_cases i <;> simp [e,Equiv.swap_apply_def,Function.comp_def]
  have hh:diff Q' 0 0 0 0 1 0=0 := by
    unfold diff at h ⊢
    simp only [ev,zero_add,mul_zero,mul_one] at h ⊢
    exact h
  have hD:=degreeOf_u_from_diff Q' hQ' h6 hh
  have he := MvPolynomial.degreeOf_rename_of_injective (p:=Q) e.injective (0:Fin 3)
  have he' : Q'.degreeOf 1=Q.degreeOf 0 := by simpa [Q',e,Equiv.swap_apply_def] using he
  rwa [←he']
end Green68TernaryCubicTop

/- Copied from Green68FixedTNonquadric.lean; private @eetswa7 AI-assisted research. Original source attribution retained below. -/

/-! Credit @eetswa7 (AI-assisted). The fixed-t nonquadric hypothesis forces a
nonzero ternary homogeneous cubic direction. -/
namespace Green68FixedTNonquadric
open Finset MvPolynomial
open Green68TernaryCubicTop
variable {K:Type*} [Field K]

private noncomputable def coef3 (Q:MvPolynomial (Fin 3) K) (a b c:ℕ) : K :=
  ∑ m∈Q.support,if m 0=a ∧ m 1=b ∧ m 2=c then Q.coeff m else 0

theorem quadratic_eval (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤2) (x y z:K) :
    eval ![x,y,z] Q =
      coef3 Q 0 0 0+coef3 Q 1 0 0*x+coef3 Q 0 1 0*y+coef3 Q 0 0 1*z+
      coef3 Q 2 0 0*x^2+coef3 Q 0 2 0*y^2+coef3 Q 0 0 2*z^2+
      coef3 Q 1 1 0*x*y+coef3 Q 1 0 1*x*z+coef3 Q 0 1 1*y*z := by
  classical
  have ev:eval ![x,y,z] Q=∑ m∈Q.support,Q.coeff m*(x^(m 0)*y^(m 1)*z^(m 2)) := by
    rw [MvPolynomial.eval_eq']
    apply sum_congr rfl; intro m hm; simp [Fin.prod_univ_three]
  rw [ev]
  simp only [coef3,Finset.sum_mul,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  have hd:m 0+m 1+m 2≤2 := by
    have hh:=(MvPolynomial.le_totalDegree hm).trans hQ
    simpa [Finsupp.sum_fintype,Fin.sum_univ_three,add_assoc] using hh
  have h0:m 0≤2:=by omega
  have h1:m 1≤2:=by omega
  have h2:m 2≤2:=by omega
  interval_cases e0:m 0 <;> interval_cases e1:m 1 <;> interval_cases e2:m 2
  all_goals first | omega | (simp <;> ring)

theorem fixed_t_quadric (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hP:P.totalDegree≤2) (hQ:Q.totalDegree≤2) (h2:(2:K)≠0) :
    ∃ C':K→Fin 10→K,∀ t r u v,
      r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q=
        C' t 0*r^2+C' t 1*u^2+C' t 2*v^2+2*C' t 3*r*u+2*C' t 4*r*v+2*C' t 5*u*v+
          2*C' t 6*r+2*C' t 7*u+2*C' t 8*v+C' t 9 := by
  let R:=fun t:K=>C (t^2)*X 0+C t*rename (fun i:Fin 2=>i.succ) P+Q
  have hd(t:K):(R t).totalDegree≤2 := by
    unfold R
    apply (totalDegree_add _ _).trans
    apply max_le _ hQ
    apply (totalDegree_add _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X]; omega)
    · exact (totalDegree_mul _ _).trans (by simp [totalDegree_rename_le, (totalDegree_rename_le (fun i:Fin 2=>i.succ) P).trans hP])
  refine ⟨fun t=>![coef3 (R t) 2 0 0,coef3 (R t) 0 2 0,coef3 (R t) 0 0 2,
      coef3 (R t) 1 1 0/2,coef3 (R t) 1 0 1/2,coef3 (R t) 0 1 1/2,
      coef3 (R t) 1 0 0/2,coef3 (R t) 0 1 0/2,coef3 (R t) 0 0 1/2,
      coef3 (R t) 0 0 0],?_⟩
  intro t r u v
  have he:eval ![r,u,v] (R t)=r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q := by
    dsimp [R]
    simp only [map_add,map_mul,eval_C,eval_X,eval_rename,Matrix.cons_val_zero]
    have he':(![r,u,v] : Fin 3→K) ∘ (fun i:Fin 2=>i.succ)=![u,v] := by
      funext i;fin_cases i <;> rfl
    rw [he']
    ring
  rw [←he,quadratic_eval _ (hd t)]
  dsimp
  field_simp [h2]
  ring

theorem degree_le_two_of_diff_zero (p:ℕ) [Fact p.Prime] (hp:3<p)
    (Q:MvPolynomial (Fin 3) (ZMod p)) (hQ:Q.totalDegree≤3) (h6:(6:ZMod p)≠0)
    (h:∀ r u v,diff Q 0 0 0 r u v=0) : Q.totalDegree≤2 := by
  classical
  have htop:homogeneousComponent 3 Q=0 := by
    apply (homogeneousComponent_isHomogeneous (n:=3) (φ:=Q)).eq_zero_of_forall_eval_eq_zero_of_le_card
    · intro y
      have hy:(![y 0,y 1,y 2]:Fin 3→ZMod p)=y:=by funext i;fin_cases i <;> rfl
      have hh:=h (y 0) (y 1) (y 2)
      rw [third_diff_top Q hQ,hy] at hh
      exact (mul_eq_zero.mp hh).resolve_left h6
    · rw [Cardinal.mk_fintype,ZMod.card]
      exact_mod_cast (by omega : 3≤p)
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro m hm
  have hd:=MvPolynomial.le_totalDegree hm
  by_contra! hn
  have he:m.degree=3:=by
    change m.sum (fun _ e=>e)=3
    omega
  have hh:=coeff_homogeneousComponent (n:=3) (φ:=Q) m
  rw [htop,coeff_zero,if_pos he] at hh
  exact (Finsupp.mem_support_iff.mp hm) hh.symm

theorem nonquadric_diff_nonzero (p:ℕ) [Fact p.Prime] (hp:3<p) (h2:(2:ZMod p)≠0) (h6:(6:ZMod p)≠0)
    (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p))
    (hP:P.totalDegree≤2) (hQ:Q.totalDegree≤3)
    (hn:¬∃ C':ZMod p→Fin 10→ZMod p,∀ t r u v,
      r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q=
        C' t 0*r^2+C' t 1*u^2+C' t 2*v^2+2*C' t 3*r*u+2*C' t 4*r*v+2*C' t 5*u*v+
          2*C' t 6*r+2*C' t 7*u+2*C' t 8*v+C' t 9) :
    ∃ r u v,diff Q 0 0 0 r u v≠0 := by
  by_contra! h
  exact hn (fixed_t_quadric P Q hP (degree_le_two_of_diff_zero p hp Q hQ h6 h) h2)

end Green68FixedTNonquadric

/- Copied from Green68RootedBinaryPencil.lean; private @eetswa7 AI-assisted research. Original source attribution retained below. -/

/-! Credit @eetswa7 (AI-assisted). In the root-aligned binary cubic
residual, fixed r,v gives a binary quadratic in t,u. Its determinant
has the special form r*(A*r+B*v+C)-b². If nontrivial, singular fibres
cost at most 6p² cap points; if globally zero, F is affine in u. -/
namespace Green68RootedBinaryPencil
open Finset MvPolynomial
open Green68FixedRCubicTop
variable {K:Type*} [Field K]

theorem qCoeff_quad_affine (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) (r:K) :
    qCoeff Q r 2 0=(qCoeff Q 1 2 0-qCoeff Q 0 2 0)*r+qCoeff Q 0 2 0 := by
  classical
  simp only [qCoeff,Finset.sum_mul,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  by_cases h:m 1=2∧m 2=0
  · have hd:=monomial_degree Q hQ m hm
    have hh:m 0=0∨m 0=1:=by omega
    rcases hh with h0|h0 <;> simp [h,h0]
  · simp [h]

theorem no_u_cubic (Q:MvPolynomial (Fin 3) K) (hd:Q.degreeOf 1≤2) :
    qCoeff Q 0 3 0=0 := by
  classical
  unfold qCoeff
  apply sum_eq_zero
  intro m hm
  have hh: m 1≤2:=(degreeOf_le_iff.mp hd) m hm
  have h:m 1≠3:=by omega
  simp [h]

private noncomputable def evenU (Q:MvPolynomial (Fin 3) K) (r v:K):K :=
  (eval ![r,1,v] Q+eval ![r,-1,v] Q-2*eval ![r,0,v] Q)/2

theorem evenU_pencil (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) (r v:K) (h2:(2:K)≠0) :
    evenU Q r v=(qCoeff Q 1 2 0-qCoeff Q 0 2 0)*r+qCoeff Q 0 2 1*v+qCoeff Q 0 2 0 := by
  unfold evenU
  rw [exact_expansion Q hQ,exact_expansion Q hQ,exact_expansion Q hQ,qCoeff_quad_affine Q hQ]
  unfold top
  field_simp [h2]
  ring

theorem affine_in_u (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hP:P.totalDegree≤1) (hQ:Q.totalDegree≤3) (hd:Q.degreeOf 1≤2)
    (hA:qCoeff Q 1 2 0-qCoeff Q 0 2 0=0)
    (hB:qCoeff Q 0 2 1=0) (hC:qCoeff Q 0 2 0=0)
    (hP0:eval ![1,0] P-eval ![0,0] P=0) :
    ∀ r t u v,
      r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
      (eval ![r,1,v] Q-eval ![r,0,v] Q)*u+
      (r*t^2+t*eval ![0,v] P+eval ![r,0,v] Q) := by
  intro r t u v
  rw [affine_expansion P hP u v,affine_expansion P hP 0 v,hP0]
  rw [exact_expansion Q hQ r u v,exact_expansion Q hQ r 1 v,exact_expansion Q hQ r 0 v]
  have hqr:qCoeff Q r 2 0=0 := by rw [qCoeff_quad_affine Q hQ,hA,hC]; simp
  simp only [hqr,hB,hC,top,no_u_cubic Q hd]
  ring

end Green68RootedBinaryPencil

/- Copied from Green68RootedBinaryDetBound.lean; private @eetswa7 AI-assisted research. Original source attribution retained below. -/

/-! Credit @eetswa7 (AI-assisted). The exceptional binary determinants
in a root-aligned slice cost only O(p²) cap points. -/
namespace Green68RootedBinaryDetBound
open Finset
open scoped Classical
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem two_coord_bound (S:Finset (Fin 4→K))
    (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))) (r v:K)
    (hfix:∀ x∈S,x 0=r∧x 3=v) : S.card≤2*Fintype.card K := by
  classical
  have hf(t:K):(S.filter fun x=>x 1=t).card≤2 := by
    by_contra! hn
    obtain ⟨T,hT,ht⟩:=exists_subset_card_eq (by omega : 3≤(S.filter fun x=>x 1=t).card)
    have hTS:T⊆S:=hT.trans (filter_subset _ _)
    apply cap T hTS ht
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨![r,t,0,v],![0,0,1,0],?_⟩
    intro x hx
    change x∈T at hx
    have h0: x 0=r:=(hfix x (hTS hx)).1
    have h3: x 3=v:=(hfix x (hTS hx)).2
    have h1:x 1=t:=(mem_filter.mp (hT hx)).2
    refine ⟨x 2,?_⟩
    funext i;fin_cases i <;> simp [h0,h1,h3]
  rw [show S.card=∑ t:K,(S.filter fun x=>x 1=t).card from
    card_eq_sum_card_fiberwise (f:=fun x:Fin 4→K=>x 1) (t:=univ) (fun _ _=>mem_univ _)]
  calc
    _≤∑ _t:K,2:=sum_le_sum (fun t _=>hf t)
    _=2*Fintype.card K:=by simp [mul_comm]

theorem one_coord_bound (S:Finset (Fin 4→K))
    (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))) (r:K)
    (hfix:∀ x∈S,x 0=r) : S.card≤2*(Fintype.card K)^2 := by
  classical
  let c:Fin 4→K:=![1,0,0,0]
  have hc:c≠0:=by intro h; have he:(1:K)=0:=congrFun h 0; exact one_ne_zero he
  have he:∀ x∈S,-r+∑ i:Fin 4,c i*x i=0:=by
    intro x hx; simp [c,Fin.sum_univ_four,hfix x hx]
  exact Green68ProjectiveChartLossBound.affine_form_cap_bound S cap (-r) c (Or.inr hc) he

private def det (A B C b r v:K):K := r*(A*r+B*v+C)-b^2

theorem determinant_dichotomy (p:ℕ) [Fact p.Prime] (A B C b:ZMod p)
    (V:Finset (Fin 4→ZMod p))
    (cap:∀ T⊆V,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→ZMod p))) :
    (A=0∧B=0∧C=0∧b=0) ∨
    (∃ W⊆V,V.card≤W.card+6*p^2 ∧∀ y∈W,y 0≠0∧det A B C b (y 0) (y 3)≠0) := by
  classical
  by_cases hz:A=0∧B=0∧C=0∧b=0
  · exact Or.inl hz
  right
  let W:=V.filter fun y=>y 0≠0∧det A B C b (y 0) (y 3)≠0
  let U0:=V.filter fun y=>y 0=0
  let U:=V.filter fun y=>y 0≠0 ∧det A B C b (y 0) (y 3)=0
  have hWV:W⊆V:=filter_subset _ _
  have hU0V:U0⊆V:=filter_subset _ _
  have hUV:U⊆V:=filter_subset _ _
  have hU0:U0.card≤2*p^2:=by
    have hh:=one_coord_bound U0 (fun T hT=>cap T (hT.trans hU0V)) 0 (fun y hy=>(mem_filter.mp hy).2)
    simpa [ZMod.card] using hh
  have hU:U.card≤4*p^2 := by
    by_cases hB:B=0
    · let L:Polynomial (ZMod p):=Polynomial.C A*Polynomial.X^2+Polynomial.C C*Polynomial.X-Polynomial.C (b^2)
      have hL:L≠0 := by
        intro he
        have hA:A=0:=by
          have hh:=congrArg (fun F:Polynomial (ZMod p)=>F.coeff 2) he
          simp only [L,Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C,Polynomial.coeff_zero] at hh
          norm_num at hh
          exact hh
        have hC:C=0:=by
          have hh:=congrArg (fun F:Polynomial (ZMod p)=>F.coeff 1) he
          simp only [L,Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C,Polynomial.coeff_zero] at hh
          norm_num at hh
          exact hh
        have hb:b=0:=by
          have hh:=congrArg (fun F:Polynomial (ZMod p)=>F.coeff 0) he
          simp only [L,Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C,Polynomial.coeff_zero] at hh
          norm_num at hh
          exact hh
        exact hz ⟨hA,hB,hC,hb⟩
      have hd:L.natDegree≤2 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        have h0:k≠0:=by omega
        have h1:1≠k:=by omega
        have h2:k≠2:=by omega
        simp only [L,Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C,h0,h1,h2,if_false,mul_zero,zero_add,sub_zero]
      let E:=L.roots.toFinset
      have hE:E.card≤2:=(Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hd)
      have hlabel:∀ y∈U,y 0∈E := by
        intro y hy
        change y 0∈L.roots.toFinset
        rw [Multiset.mem_toFinset,Polynomial.mem_roots hL,Polynomial.IsRoot]
        have hdet:det A B C b (y 0) (y 3)=0:=(mem_filter.mp hy).2.2
        simp [hB,det] at hdet
        simp [L]
        linear_combination hdet
      have hf(r:ZMod p):(U.filter fun y=>y 0=r).card≤2*p^2:=by
        have hs:(U.filter fun y=>y 0=r)⊆V:=(filter_subset _ _).trans hUV
        have hh:=one_coord_bound _ (fun T hT=>cap T (hT.trans hs)) r (fun y hy=>(mem_filter.mp hy).2)
        simpa [ZMod.card] using hh
      rw [show U.card=∑ r∈E,(U.filter fun y=>y 0=r).card from
          card_eq_sum_card_fiberwise (f:=fun y:Fin 4→ZMod p=>y 0) (t:=E) hlabel]
      calc
        _≤∑ _r∈E,2*p^2:=sum_le_sum (fun r _=>hf r)
        _=E.card*(2*p^2):=by simp [mul_comm]
        _≤2*(2*p^2):=Nat.mul_le_mul_right _ hE
        _=_:=by ring
    · let f:=fun y:Fin 4→ZMod p=>(y 0,y 3)
      let E:=U.image f
      have hi:Set.InjOn Prod.fst (E:Set (ZMod p×ZMod p)) := by
        intro x hx y hy he
        obtain ⟨z,hz,rfl⟩:=mem_image.mp hx
        obtain ⟨w,hw,rfl⟩:=mem_image.mp hy
        have hzr: z 0≠0:=(mem_filter.mp hz).2.1
        have hzdet:det A B C b (z 0) (z 3)=0:=(mem_filter.mp hz).2.2
        have hwdet:det A B C b (w 0) (w 3)=0:=(mem_filter.mp hw).2.2
        change z 0=w 0 at he
        rw [←he] at hwdet
        have hh:z 0*B*(z 3-w 3)=0:=by unfold det at hzdet hwdet; linear_combination hzdet-hwdet
        have hv:z 3=w 3:=sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero hzr hB))
        exact Prod.ext he hv
      have hE:E.card≤p:=by
        rw [←card_image_of_injOn hi]
        exact (card_le_univ _).trans_eq (ZMod.card p)
      have hf(z:ZMod p×ZMod p):(U.filter fun y=>f y=z).card≤2*p:=by
        have hs:(U.filter fun y=>f y=z)⊆V:=(filter_subset _ _).trans hUV
        have hh:=two_coord_bound _ (fun T hT=>cap T (hT.trans hs)) z.1 z.2
          (fun y hy=>⟨congrArg Prod.fst (mem_filter.mp hy).2,congrArg Prod.snd (mem_filter.mp hy).2⟩)
        simpa [ZMod.card] using hh
      rw [show U.card=∑ z∈E,(U.filter fun y=>f y=z).card from
        card_eq_sum_card_fiberwise (f:=f) (t:=E) (fun y hy=>mem_image_of_mem f hy)]
      calc
        _≤∑ _z∈E,2*p:=sum_le_sum (fun z _=>hf z)
        _=E.card*(2*p):=by simp [mul_comm]
        _≤p*(2*p):=Nat.mul_le_mul_right _ hE
        _≤4*p^2:=by nlinarith
  have hpart:U0.card+U.card+W.card=V.card := by
    let V':=V.filter fun y=>y 0≠0
    have h1:U0.card+V'.card=V.card:=card_filter_add_card_filter_not (s:=V) (p:=fun y=>y 0=0)
    have heU:U=V'.filter fun y=>det A B C b (y 0) (y 3)=0:=by ext y; simp [U,V',and_assoc]
    have heW:W=V'.filter fun y=>det A B C b (y 0) (y 3)≠0:=by ext y; simp [W,V',and_assoc]
    rw [heU,heW]
    rw [add_assoc,card_filter_add_card_filter_not]
    exact h1
  exact ⟨W,hWV,by omega,fun y hy=>(mem_filter.mp hy).2⟩
end Green68RootedBinaryDetBound

/- Copied from Green68RootedRationalGraph.lean; private @eetswa7 AI-assisted research. Original source attribution retained below. -/

/-! Credit @eetswa7 (AI-assisted). An affine-u residual is precisely a
rational graph of numerator degree≤3 and denominator degree≤2, after
permuting coordinates. This is the class of the earlier B.H1, so it
should be reused rather than duplicated. -/
namespace Green68RootedRationalGraph
open MvPolynomial Finset
open Green68LinearSubstitution
variable {K:Type*} [Field K]

private noncomputable def denom (Q:MvPolynomial (Fin 3) K) : MvPolynomial (Fin 3) K :=
  bind₁ ![X 0,1,X 2] Q-bind₁ ![X 0,0,X 2] Q

private noncomputable def numerator (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) :
    MvPolynomial (Fin 3) K :=
  -(X 0*X 1^2+X 1*bind₁ ![0,X 2] P+bind₁ ![X 0,0,X 2] Q)

theorem denom_eval (Q:MvPolynomial (Fin 3) K) (r t v:K) :
    eval ![r,t,v] (denom Q)=eval ![r,1,v] Q-eval ![r,0,v] Q := by
  unfold denom
  rw [map_sub,eval_bind,eval_bind]
  have h1:(fun i=>eval ![r,t,v] ((![X 0,1,X 2]:Fin 3→MvPolynomial (Fin 3) K) i))=![r,1,v] := by
    funext i;fin_cases i <;> simp
  have h0:(fun i=>eval ![r,t,v] ((![X 0,0,X 2]:Fin 3→MvPolynomial (Fin 3) K) i))=![r,0,v] := by
    funext i;fin_cases i <;> simp
  rw [h1,h0]

theorem numerator_eval (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (r t v:K) :
    eval ![r,t,v] (numerator P Q)=-(r*t^2+t*eval ![0,v] P+eval ![r,0,v] Q) := by
  unfold numerator
  simp only [map_neg,map_add,map_mul,map_pow,eval_X,Matrix.cons_val_zero,Matrix.cons_val_one,eval_bind]
  have hP:(fun i=>eval ![r,t,v] ((![0,X 2]:Fin 2→MvPolynomial (Fin 3) K) i))=![0,v] := by
    funext i;fin_cases i <;> simp
  have hQ:(fun i=>eval ![r,t,v] ((![X 0,0,X 2]:Fin 3→MvPolynomial (Fin 3) K) i))=![r,0,v] := by
    funext i;fin_cases i <;> simp
  rw [hP,hQ]

theorem numerator_deg (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hP:P.totalDegree≤1) (hQ:Q.totalDegree≤3) :
    (numerator P Q).totalDegree≤3 := by
  have h1:(bind₁ (![0,X 2]:Fin 2→MvPolynomial (Fin 3) K) P).totalDegree≤1 :=
    (degree_bind_le _ (by intro i;fin_cases i <;> simp) P).trans hP
  have h2:(bind₁ (![X 0,0,X 2]:Fin 3→MvPolynomial (Fin 3) K) Q).totalDegree≤3 :=
    (degree_bind_le _ (by intro i;fin_cases i <;> simp) Q).trans hQ
  unfold numerator
  rw [totalDegree_neg]
  apply (totalDegree_add _ _).trans
  apply max_le _ h2
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp [h1]; omega)

theorem denom_deg (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) :
    (denom Q).totalDegree≤2 := by
  classical
  unfold denom
  have he:bind₁ (![X 0,1,X 2]:Fin 3→MvPolynomial (Fin 3) K) Q-
      bind₁ (![X 0,0,X 2]:Fin 3→MvPolynomial (Fin 3) K) Q =
      ∑ m∈Q.support, (bind₁ (![X 0,1,X 2]:Fin 3→MvPolynomial (Fin 3) K) (monomial m (Q.coeff m))-
        bind₁ (![X 0,0,X 2]:Fin 3→MvPolynomial (Fin 3) K) (monomial m (Q.coeff m))) := by
    have hleft:=congrArg (bind₁ (![X 0,1,X 2]:Fin 3→MvPolynomial (Fin 3) K)) Q.as_sum
    have hright:=congrArg (bind₁ (![X 0,0,X 2]:Fin 3→MvPolynomial (Fin 3) K)) Q.as_sum
    rw [map_sum] at hleft hright
    rw [hleft,hright,Finset.sum_sub_distrib]
  rw [he]
  apply totalDegree_finsetSum_le
  intro m hm
  have hprod (f:Fin 3→MvPolynomial (Fin 3) K):
      (∏ x∈m.support,f x^m x)=∏ x:Fin 3,f x^m x := by
    apply Finset.prod_subset (subset_univ _)
    intro x hx hn
    rw [Finsupp.notMem_support_iff.mp hn,pow_zero]
  rw [bind₁_monomial,bind₁_monomial,hprod,hprod]
  simp only [Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  by_cases hm1:m 1=0
  · simp [hm1]
  · simp only [one_pow,zero_pow hm1,mul_one,mul_zero,zero_mul,sub_zero]
    have hdeg:=Green68FixedRCubicTop.monomial_degree Q hQ m hm
    calc
      _≤(C (Q.coeff m):MvPolynomial (Fin 3) K).totalDegree+
        (X 0^m 0*X 2^m 2 : MvPolynomial (Fin 3) K).totalDegree :=totalDegree_mul _ _
      _≤ m 0+m 2:=by
        rw [totalDegree_C,zero_add]
        exact (totalDegree_mul _ _).trans (by simp)
      _≤2:=by omega

end Green68RootedRationalGraph

/- Copied from Green68RootedGraphBridge.lean; private @eetswa7 AI-assisted research. Original source attribution retained below. -/

/-! Credit @eetswa7 (AI-assisted). The affine-u subclass is subsumed by
the existing rational-chart hypothesis B.H1. -/
namespace Green68RootedGraphBridge
open Finset MvPolynomial
open Green68RootedRationalGraph Green68LinearSubstitution
variable {K:Type*} [Field K]

private def permute : (Fin 4→K) ≃ (Fin 4→K) where
  toFun:=fun x=>![x 2,x 0,x 1,x 3]
  invFun:=fun y=>![y 1,y 2,y 0,y 3]
  left_inv:=by intro x;funext i;fin_cases i <;> rfl
  right_inv:=by intro x;funext i;fin_cases i <;> rfl

theorem affine_to_graph (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (V:Finset (Fin 4→K))
    (cap:∀ T⊆V,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hlin:∀ r t u v,model P Q ![r,t,u,v]=
      (eval ![r,1,v] Q-eval ![r,0,v] Q)*u+model P Q ![r,t,0,v])
    (hz:∀ y∈V,model P Q y=0 ∧ eval ![y 0,1,y 3] Q-eval ![y 0,0,y 3] Q≠0) :
    ∃ A:Finset (Fin 4→K),(∀ T⊆A,T.card=3→¬Collinear K (T:Set (Fin 4→K))) ∧
      A.card=V.card ∧ ∀ y∈A,eval (Fin.tail y) (denom Q)≠0 ∧
        y 0*eval (Fin.tail y) (denom Q)=eval (Fin.tail y) (numerator P Q) := by
  classical
  let e:=permute (K:=K)
  refine ⟨V.map e.toEmbedding,?_,card_map _,?_⟩
  · apply Green68ProjectiveChartLossBound.affine_equiv_cap e e.symm _ V cap
    intro x v s
    funext i;fin_cases i <;> simp [e,permute,Pi.add_apply,Pi.smul_apply]
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    have htail:Fin.tail (e x)=![x 0,x 1,x 3]:=by funext i;fin_cases i <;> rfl
    change eval (Fin.tail (e x)) (denom Q)≠0 ∧ e x 0*eval (Fin.tail (e x)) (denom Q)=eval (Fin.tail (e x)) (numerator P Q)
    rw [htail,denom_eval,numerator_eval]
    refine ⟨(hz x hx).2,?_⟩
    have he:(![x 0,x 1,x 2,x 3]:Fin 4→K)=x:=by funext i;fin_cases i <;> rfl
    have hh:=hlin (x 0) (x 1) (x 2) (x 3)
    rw [he,(hz x hx).1] at hh
    change x 2*(eval ![x 0,1,x 3] Q-eval ![x 0,0,x 3] Q)=_
    dsimp [model] at hh ⊢
    linear_combination -hh
end Green68RootedGraphBridge

/- Copied from Green68RootedBinaryConic.lean; private @eetswa7 AI-assisted research. Original source attribution retained below. -/

/-! Credit @eetswa7 (AI-assisted). Nondegenerate zero-level binary
quadrics have at most one solution without a whole affine line. For
root-aligned cubic sheets the discarded points therefore cost ≤p². -/
namespace Green68RootedBinaryConic
open Finset MvPolynomial
open Green68FixedRCubicTop Green68RootedBinaryPencil
variable {K:Type*} [Field K]

private def binary (a b c d e f t u:K) : K :=
  a*t^2+2*b*t*u+c*u^2+2*d*t+2*e*u+f

private def border (a b c d e f:K) : K :=
  (a*c-b^2)*f-(c*d^2-2*b*d*e+a*e^2)

theorem center_identity (a b c d e f t u:K) (hdet:a*c-b^2≠0) :
    let t0:=(b*e-c*d)/(a*c-b^2)
    let u0:=(b*d-a*e)/(a*c-b^2)
    binary a b c d e f t u =
      a*(t-t0)^2+2*b*(t-t0)*(u-u0)+c*(u-u0)^2+
        border a b c d e f/(a*c-b^2) := by
  dsimp [binary,border]
  field_simp [hdet]
  ring

theorem zero_level_point (a b c d e f t u:K) (hdet:a*c-b^2≠0)
    (hborder:border a b c d e f=0) (hz:binary a b c d e f t u=0)
    (hl:∀ dt du:K,dt≠0∨du≠0→∃ s:K,binary a b c d e f (t+s*dt) (u+s*du)≠0) :
    t=(b*e-c*d)/(a*c-b^2) ∧ u=(b*d-a*e)/(a*c-b^2) := by
  let t0:=(b*e-c*d)/(a*c-b^2)
  let u0:=(b*d-a*e)/(a*c-b^2)
  change t=t0∧u=u0
  by_contra! hn
  have hv:t-t0≠0∨u-u0≠0 := by
    by_cases ht:t=t0
    · exact Or.inr (sub_ne_zero.mpr (hn ht))
    · exact Or.inl (sub_ne_zero.mpr ht)
  obtain ⟨s,hs⟩:=hl (t-t0) (u-u0) hv
  apply hs
  have hq:a*(t-t0)^2+2*b*(t-t0)*(u-u0)+c*(u-u0)^2=0 := by
    have hh:=center_identity a b c d e f t u hdet
    dsimp only at hh
    change binary a b c d e f t u=a*(t-t0)^2+2*b*(t-t0)*(u-u0)+c*(u-u0)^2+
      border a b c d e f/(a*c-b^2) at hh
    rw [hborder,zero_div,add_zero,hz] at hh
    exact hh.symm
  have hh:=center_identity a b c d e f (t+s*(t-t0)) (u+s*(u-u0)) hdet
  dsimp only at hh
  change binary a b c d e f (t+s*(t-t0)) (u+s*(u-u0))=
    a*(t+s*(t-t0)-t0)^2+2*b*(t+s*(t-t0)-t0)*(u+s*(u-u0)-u0)+c*(u+s*(u-u0)-u0)^2+
    border a b c d e f/(a*c-b^2) at hh
  rw [hh,hborder,zero_div,add_zero]
  linear_combination (1+s)^2*hq

private noncomputable def bCoef (P:MvPolynomial (Fin 2) K) : K := (eval ![1,0] P-eval ![0,0] P)/2
private noncomputable def dCoef (P:MvPolynomial (Fin 2) K) (v:K) : K := eval ![0,v] P/2
private noncomputable def eCoef (Q:MvPolynomial (Fin 3) K) (r v:K) : K :=
  (eval ![r,1,v] Q-eval ![r,-1,v] Q)/4
private noncomputable def fCoef (Q:MvPolynomial (Fin 3) K) (r v:K) : K := eval ![r,0,v] Q

private noncomputable def evalBorder (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (r v:K) : K :=
  border r (bCoef P) (evenU Q r v) (dCoef P v) (eCoef Q r v) (fCoef Q r v)

theorem binary_expand (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hP:P.totalDegree≤1) (hQ:Q.totalDegree≤3) (hu:Q.degreeOf 1≤2) (h2:(2:K)≠0)
    (r t u v:K) :
    r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
      binary r (bCoef P) (evenU Q r v) (dCoef P v) (eCoef Q r v) (fCoef Q r v) t u := by
  unfold binary bCoef evenU dCoef eCoef fCoef
  rw [affine_expansion P hP u v,affine_expansion P hP 0 v]
  rw [exact_expansion Q hQ r u v,exact_expansion Q hQ r 1 v,
      exact_expansion Q hQ r (-1) v,exact_expansion Q hQ r 0 v]
  simp only [top,no_u_cubic Q hu]
  have h4:(4:K)≠0:=by rw [show (4:K)=2*2 by ring]; exact mul_ne_zero h2 h2
  field_simp [h2,h4]
  ring

theorem zero_level_loss (p:ℕ) [Fact p.Prime] (P:MvPolynomial (Fin 2) (ZMod p))
    (Q:MvPolynomial (Fin 3) (ZMod p))
    (hP:P.totalDegree≤1) (hQ:Q.totalDegree≤3) (hu:Q.degreeOf 1≤2) (h2:(2:ZMod p)≠0)
    (V:Finset (Fin 4→ZMod p)) (hz:∀ y∈V,Green68LinearSubstitution.model P Q y=0)
    (hl:∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,Green68LinearSubstitution.model P Q (y+s•v)≠0)
    (hdet:∀ y∈V,y 0*evenU Q (y 0) (y 3)-(bCoef P)^2≠0) :
    (V.filter fun y=>evalBorder P Q (y 0) (y 3)=0).card≤p^2 := by
  classical
  let W:=V.filter fun y=>evalBorder P Q (y 0) (y 3)=0
  have hcenter (y:Fin 4→ZMod p) (hy:y∈W) :
      y 1=(bCoef P*eCoef Q (y 0) (y 3)-evenU Q (y 0) (y 3)*dCoef P (y 3))/
        (y 0*evenU Q (y 0) (y 3)-(bCoef P)^2) ∧
      y 2=(bCoef P*dCoef P (y 3)-y 0*eCoef Q (y 0) (y 3))/
        (y 0*evenU Q (y 0) (y 3)-(bCoef P)^2) := by
    have hyV:y∈V:=(mem_filter.mp hy).1
    have hb:evalBorder P Q (y 0) (y 3)=0:=(mem_filter.mp hy).2
    apply zero_level_point _ _ _ _ _ _ _ _ (hdet y hyV) hb
    · rw [←binary_expand P Q hP hQ hu h2]
      exact hz y hyV
    · intro dt du hd
      let d:Fin 4→ZMod p:=![0,dt,du,0]
      have hd':d≠0:=by
        intro he
        have ht:dt=0:=congrFun he 1
        have hu':du=0:=congrFun he 2
        rcases hd with h|h
        · exact h ht
        · exact h hu'
      obtain ⟨s,hs⟩:=hl y hyV d hd'
      refine ⟨s,?_⟩
      rw [←binary_expand P Q hP hQ hu h2]
      have he:y+s•d=(![y 0,y 1+s*dt,y 2+s*du,y 3]:Fin 4→ZMod p):=by
        funext i;fin_cases i <;> simp [d,Pi.add_apply,Pi.smul_apply]
      rw [he] at hs
      exact hs
  have hinj:Set.InjOn (fun y:Fin 4→ZMod p=>(y 0,y 3)) (W:Set (Fin 4→ZMod p)) := by
    intro x hx y hy hxy
    have h0:x 0=y 0:=congrArg Prod.fst hxy
    have h3:x 3=y 3:=congrArg Prod.snd hxy
    have hc:=hcenter x hx
    have hd:=hcenter y hy
    rw [h0,h3] at hc
    have h1:=hc.1.trans hd.1.symm
    have h2':=hc.2.trans hd.2.symm
    funext i;fin_cases i <;> assumption
  change W.card≤p^2
  rw [←card_image_of_injOn hinj]
  simpa [Fintype.card_prod,ZMod.card,pow_two] using (card_le_univ (W.image fun y=>(y 0,y 3)))
end Green68RootedBinaryConic

/- Copied from Green68FixedTRootUQuadratic.lean; private @eetswa7 AI-assisted research. Original source attribution retained below. -/
open Finset MvPolynomial
open Green68FixedRCubicTop Green68FixedTNonquadric Green68RootedBinaryPencil
namespace Green68FixedTRootUQuadratic
variable {K:Type*} [Field K]

private noncomputable def embedP (P:MvPolynomial (Fin 2) K) : MvPolynomial (Fin 3) K :=
  rename (fun i:Fin 2=>i.succ) P
private noncomputable def p2 (P:MvPolynomial (Fin 2) K) : K := coef3 (embedP P) 0 2 0
private noncomputable def p1 (P:MvPolynomial (Fin 2) K) (v:K) : K :=
  coef3 (embedP P) 0 1 0+coef3 (embedP P) 0 1 1*v

theorem embedP_eval (P:MvPolynomial (Fin 2) K) (u v:K) :
    eval ![0,u,v] (embedP P)=eval ![u,v] P := by
  unfold embedP
  rw [eval_rename]
  congr 1

theorem P_expand (P:MvPolynomial (Fin 2) K) (hP:P.totalDegree≤2) (u v:K) :
    eval ![u,v] P=p2 P*u^2+p1 P v*u+eval ![0,v] P := by
  have hd:(embedP P).totalDegree≤2 := (totalDegree_rename_le _ _).trans hP
  rw [←embedP_eval P u v,←embedP_eval P 0 v,quadratic_eval _ hd,quadratic_eval _ hd]
  unfold p2 p1
  ring

private noncomputable def q2 (Q:MvPolynomial (Fin 3) K) (r v:K) : K :=
  qCoeff Q r 2 0+qCoeff Q 0 2 1*v
private noncomputable def q1 (Q:MvPolynomial (Fin 3) K) (r v:K) : K :=
  qCoeff Q r 1 0+qCoeff Q r 1 1*v+qCoeff Q 0 1 2*v^2

theorem Q_expand (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) (hu:Q.degreeOf 1≤2) (r u v:K) :
    eval ![r,u,v] Q=q2 Q r v*u^2+q1 Q r v*u+eval ![r,0,v] Q := by
  rw [exact_expansion Q hQ r u v,exact_expansion Q hQ r 0 v]
  unfold q2 q1 top
  rw [no_u_cubic Q hu]
  ring

theorem q2_affine (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) (r v:K) :
    q2 Q r v=(qCoeff Q 1 2 0-qCoeff Q 0 2 0)*r+qCoeff Q 0 2 1*v+qCoeff Q 0 2 0 := by
  rw [q2,qCoeff_quad_affine Q hQ]
  ring

private noncomputable def leading (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (r t v:K) : K :=
  p2 P*t+q2 Q r v
private noncomputable def middle (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (r t v:K) : K :=
  t*p1 P v+q1 Q r v
private noncomputable def constant (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (r t v:K) : K :=
  r*t^2+t*eval ![0,v] P+eval ![r,0,v] Q
private noncomputable def discriminant (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (r t v:K) : K :=
  (middle P Q r t v)^2-4*leading P Q r t v*constant P Q r t v

theorem model_expand (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hP:P.totalDegree≤2) (hQ:Q.totalDegree≤3) (hu:Q.degreeOf 1≤2) (r t u v:K) :
    r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
    leading P Q r t v*u^2+middle P Q r t v*u+constant P Q r t v := by
  rw [P_expand P hP,Q_expand Q hQ hu]
  unfold leading middle constant
  ring

theorem discriminant_identity (A B C u:K) (hz:A*u^2+B*u+C=0) :
    (2*A*u+B)^2=B^2-4*A*C := by linear_combination 4*A*hz

end Green68FixedTRootUQuadratic


/- Copied from Green68FixedTRootRQuadratic.lean; private @eetswa7 AI-assisted research. Original source attribution retained below. -/
open Finset MvPolynomial
open Green68LinearSubstitution Green68FixedRCubicTop Green68FixedTRootUQuadratic
namespace Green68FixedTRootRQuadratic
variable {K:Type*} [Field K]

private noncomputable def pSub (b c:K) (P:MvPolynomial (Fin 2) K) : MvPolynomial (Fin 3) K :=
  bind₁ ![C b*X 1+X 0,C c*X 1+X 2] P
private noncomputable def qSwap (Q:MvPolynomial (Fin 3) K) : MvPolynomial (Fin 3) K :=
  rename (Equiv.swap (0:Fin 3) 1) Q

theorem pSub_degree (b c:K) (P:MvPolynomial (Fin 2) K) (hP:P.totalDegree≤2) :
    (pSub b c P).totalDegree≤2 := by
  apply le_trans _ hP
  unfold pSub
  apply degree_bind_le
  intro i
  fin_cases i <;> apply (totalDegree_add _ _).trans <;>
    exact max_le ((totalDegree_mul _ _).trans (by simp)) (by simp)

theorem pSub_eval (b c:K) (P:MvPolynomial (Fin 2) K) (r u v:K) :
    eval ![u,r,v] (pSub b c P)=eval ![b*r+u,c*r+v] P := by
  unfold pSub
  rw [eval_bind]
  congr 2
  funext i
  fin_cases i <;> simp

theorem qSwap_eval (Q:MvPolynomial (Fin 3) K) (r u v:K) :
    eval ![u,r,v] (qSwap Q)=eval ![r,u,v] Q := by
  unfold qSwap
  rw [eval_rename]
  have he : (![u,r,v]:Fin 3→K) ∘ (Equiv.swap (0:Fin 3) 1) = ![r,u,v] := by
    funext j; fin_cases j <;> rfl
  rw [he]

theorem qSwap_degree (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) :
    (qSwap Q).totalDegree≤3 := (totalDegree_rename_le _ _).trans hQ

theorem qSwap_degreeOf (Q:MvPolynomial (Fin 3) K) (hu:Q.degreeOf 0≤2) :
    (qSwap Q).degreeOf 1≤2 := by
  have he:(Equiv.swap (0:Fin 3) 1) 0=1:=by decide
  have hh:=degreeOf_rename_of_injective (p:=Q) (Equiv.swap (0:Fin 3) 1).injective 0
  simpa [qSwap,he] using hh.le.trans hu

lemma q2_constant (R:MvPolynomial (Fin 3) K) (hd:R.totalDegree≤2) (u v:K) :
    q2 R u v=qCoeff R 0 2 0 := by
  classical
  have h1:qCoeff R u 2 0=qCoeff R 0 2 0 := by
    unfold qCoeff
    apply sum_congr rfl
    intro m hm
    split_ifs with h
    · have htot:=monomial_degree R (hd.trans (by decide)) m hm
      have hh : m 0+m 1+m 2≤2 := by
        have hhh:=(MvPolynomial.le_totalDegree hm).trans hd
        simpa [Finsupp.sum_fintype,Fin.sum_univ_three,add_assoc] using hhh
      have hm0:m 0=0:=by omega
      simp [hm0]
    · rfl
  have h2:qCoeff R 0 2 1=0 := by
    unfold qCoeff
    apply sum_eq_zero
    intro m hm
    have hh : m 0+m 1+m 2≤2 := by
      have hhh:=(MvPolynomial.le_totalDegree hm).trans hd
      simpa [Finsupp.sum_fintype,Fin.sum_univ_three,add_assoc] using hhh
    have hn:¬(m 1=2∧m 2=1):=by omega
    simp [hn]
  rw [q2,h1,h2,zero_mul,add_zero]

private noncomputable def rP2 (b c:K) (P:MvPolynomial (Fin 2) K):K := qCoeff (pSub b c P) 0 2 0
private noncomputable def rP1 (b c:K) (P:MvPolynomial (Fin 2) K) (u v:K):K := q1 (pSub b c P) u v
private noncomputable def rQ2 (Q:MvPolynomial (Fin 3) K) (u v:K):K := q2 (qSwap Q) u v
private noncomputable def rQ1 (Q:MvPolynomial (Fin 3) K) (u v:K):K := q1 (qSwap Q) u v
private noncomputable def rLeading (b c:K) (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (t u v:K):K :=
  rP2 b c P*t+rQ2 Q u v
private noncomputable def rMiddle (a b c:K) (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (t u v:K):K :=
  a*t^2+t*rP1 b c P u v+rQ1 Q u v
private noncomputable def rConstant (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (t u v:K):K :=
  t*eval ![u,v] P+eval ![0,u,v] Q
private noncomputable def rDiscriminant (a b c:K) (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (t u v:K):K :=
  (rMiddle a b c P Q t u v)^2-4*rLeading b c P Q t u v*rConstant P Q t u v

private noncomputable def rModel (a b c:K) (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (y:Fin 4→K):K :=
  a*y 0*(y 1)^2+y 1*eval ![b*y 0+y 2,c*y 0+y 3] P+eval ![y 0,y 2,y 3] Q

theorem rQ2_affine (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) (u v:K) :
    rQ2 Q u v=(qCoeff (qSwap Q) 1 2 0-qCoeff (qSwap Q) 0 2 0)*u+
       qCoeff (qSwap Q) 0 2 1*v+qCoeff (qSwap Q) 0 2 0 := q2_affine _ (qSwap_degree Q hQ) u v

theorem rModel_expand (a b c:K) (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hP:P.totalDegree≤2) (hQ:Q.totalDegree≤3) (hr:Q.degreeOf 0≤2) (r t u v:K) :
    a*r*t^2+t*eval ![b*r+u,c*r+v] P+eval ![r,u,v] Q =
    rLeading b c P Q t u v*r^2+rMiddle a b c P Q t u v*r+rConstant P Q t u v := by
  have hpdeg:=pSub_degree b c P hP
  have hp1:(pSub b c P).degreeOf 1≤2 := (degreeOf_le_totalDegree _ _).trans hpdeg
  have hp := Q_expand (pSub b c P) (hpdeg.trans (by decide)) hp1 u r v
  rw [pSub_eval b c P r u v,pSub_eval b c P 0 u v,q2_constant _ hpdeg] at hp
  have hq:=Q_expand (qSwap Q) (qSwap_degree Q hQ) (qSwap_degreeOf Q hr) u r v
  rw [qSwap_eval Q r u v,qSwap_eval Q 0 u v] at hq
  rw [hp,hq]
  unfold rLeading rMiddle rConstant rP2 rP1 rQ2 rQ1
  simp
  ring

end Green68FixedTRootRQuadratic


/- Copied from Green68FixedTRootUSeparable.lean; private @eetswa7 AI-assisted research. Original source attribution retained below. -/
open Finset MvPolynomial
open Green68FixedTRootUQuadratic Green68RootedBinaryDetBound
namespace Green68FixedTRootUSeparable
variable {K:Type*} [Field K]

private noncomputable def discPoly (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (r v:K) : Polynomial K :=
  Polynomial.C (-4*p2 P*r)*Polynomial.X^3+
  Polynomial.C ((p1 P v)^2-4*(p2 P*eval ![0,v] P+q2 Q r v*r))*Polynomial.X^2+
  Polynomial.C (2*p1 P v*q1 Q r v-4*(p2 P*eval ![r,0,v] Q+q2 Q r v*eval ![0,v] P))*Polynomial.X+
  Polynomial.C ((q1 Q r v)^2-4*q2 Q r v*eval ![r,0,v] Q)

theorem discPoly_eval (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (r t v:K) :
    (discPoly P Q r v).eval t=discriminant P Q r t v := by
  simp [discPoly,discriminant,leading,middle,constant]
  ring

theorem discPoly_coeff3 (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (r v:K) :
    (discPoly P Q r v).coeff 3=-4*p2 P*r := by
  simp only [discPoly,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C]
  norm_num

theorem discPoly_degree (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (r v:K) :
    (discPoly P Q r v).natDegree≤3 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  have h0:k≠0:=by omega
  have h1:1≠k:=by omega
  have h2:2≠k:=by omega
  have h3:3≠k:=by omega
  simp only [discPoly,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C,h0,h1,h2.symm,h3.symm,if_false,mul_zero,zero_add,add_zero]

theorem discPoly_ne (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (r v:K)
    (h2:(2:K)≠0) (hp2:p2 P≠0) (hr:r≠0) : discPoly P Q r v≠0 := by
  intro h
  have hh:=discPoly_coeff3 P Q r v
  rw [h,Polynomial.coeff_zero] at hh
  have h4:(-4:K)≠0 := by
    rw [show (-4:K)=-(2*2) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero h2 h2)
  exact (mul_ne_zero (mul_ne_zero h4 hp2) hr) hh.symm

private def formQuad (A B C u:K):K:=A*u^2+B*u+C

lemma formQuad_lin_unique (A B C u w:K) (hA:A=0) (hB:B≠0)
    (hu:formQuad A B C u=0) (hw:formQuad A B C w=0) : u=w := by
  have he:B*(u-w)=0 := by unfold formQuad at hu hw; rw [hA] at hu hw; linear_combination hu-hw
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hB)

lemma formQuad_disc_unique (A B C u w:K) (h2:(2:K)≠0) (hA:A≠0)
    (hD:B^2-4*A*C=0) (hu:formQuad A B C u=0) (hw:formQuad A B C w=0) : u=w := by
  have h1:=discriminant_identity A B C u hu
  have h2':=discriminant_identity A B C w hw
  rw [hD] at h1 h2'
  have hu':2*A*u+B=0:=eq_zero_of_pow_eq_zero h1
  have hw':2*A*w+B=0:=eq_zero_of_pow_eq_zero h2'
  have he:2*A*(u-w)=0:=by linear_combination hu'-hw'
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero h2 hA))

theorem leading_zero_middle_nonzero (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hP:P.totalDegree≤2) (hQ:Q.totalDegree≤3) (hu:Q.degreeOf 1≤2)
    (x:Fin 4→K) (hz:Green68LinearSubstitution.model P Q x=0)
    (hl:∀ v:Fin 4→K,v≠0→∃ s:K,Green68LinearSubstitution.model P Q (x+s•v)≠0)
    (hA:leading P Q (x 0) (x 1) (x 3)=0) : middle P Q (x 0) (x 1) (x 3)≠0 := by
  intro hB
  have hC:constant P Q (x 0) (x 1) (x 3)=0 := by
    change x 0*(x 1)^2+x 1*eval ![x 2,x 3] P+eval ![x 0,x 2,x 3] Q=0 at hz
    rw [model_expand P Q hP hQ hu,hA,hB] at hz
    simpa using hz
  let d:Fin 4→K:=![0,0,1,0]
  have hd:d≠0 := by
    intro h
    exact one_ne_zero (congrFun h 2)
  obtain ⟨s,hs⟩:=hl d hd
  apply hs
  have hx:x+s•d=![x 0,x 1,x 2+s,x 3] := by
    funext i
    fin_cases i <;> simp [d,Pi.add_apply,Pi.smul_apply]
  rw [hx]
  change x 0*(x 1)^2+x 1*eval ![x 2+s,x 3] P+eval ![x 0,x 2+s,x 3] Q=0
  rw [model_expand P Q hP hQ hu,hA,hB,hC]
  ring

theorem separable_loss (p:ℕ) [Fact p.Prime]
    (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p))
    (hP:P.totalDegree≤2) (hQ:Q.totalDegree≤3) (hu:Q.degreeOf 1≤2)
    (h2:(2:ZMod p)≠0) (hp2:p2 P≠0)
    (V:Finset (Fin 4→ZMod p))
    (cap:∀ T⊆V,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→ZMod p)))
    (hz:∀ y∈V,Green68LinearSubstitution.model P Q y=0)
    (hl:∀ y∈V,∀ d:Fin 4→ZMod p,d≠0→∃ s:ZMod p,Green68LinearSubstitution.model P Q (y+s•d)≠0) :
    ∃ W⊆V,V.card≤W.card+6*p^2 ∧
      ∀ y∈W,y 0≠0 ∧ leading P Q (y 0) (y 1) (y 3)≠0 ∧ discriminant P Q (y 0) (y 1) (y 3)≠0 := by
  classical
  let U0:=V.filter fun y=>y 0=0
  let V1:=V.filter fun y=>y 0≠0
  let U1:=V1.filter fun y=>leading P Q (y 0) (y 1) (y 3)=0
  let V2:=V1.filter fun y=>leading P Q (y 0) (y 1) (y 3)≠0
  let U2:=V2.filter fun y=>discriminant P Q (y 0) (y 1) (y 3)=0
  let W:=V2.filter fun y=>discriminant P Q (y 0) (y 1) (y 3)≠0
  have hV1:V1⊆V:=filter_subset _ _
  have hV2:V2⊆V1:=filter_subset _ _
  have hUV1:U1⊆V:=(filter_subset _ _).trans hV1
  have hUV2:U2⊆V:=(filter_subset _ _).trans (hV2.trans hV1)
  have hU0:U0.card≤2*p^2 := by
    have hh:=one_coord_bound U0 (fun T hT=>cap T (hT.trans (filter_subset _ _))) 0 (fun y hy=>(mem_filter.mp hy).2)
    simpa [ZMod.card] using hh
  have hroot(y:Fin 4→ZMod p) (hy:y∈V) :
      formQuad (leading P Q (y 0) (y 1) (y 3)) (middle P Q (y 0) (y 1) (y 3)) (constant P Q (y 0) (y 1) (y 3)) (y 2)=0 := by
    unfold formQuad
    rw [←model_expand P Q hP hQ hu]
    exact hz y hy
  let proj:=fun y:Fin 4→ZMod p=>(y 0,y 3)
  have hU1:U1.card≤p^2 := by
    have hi:Set.InjOn proj (U1:Set (Fin 4→ZMod p)) := by
      intro x hx y hy hxy
      have hx0:x 0=y 0:=congrArg Prod.fst hxy
      have hx3:x 3=y 3:=congrArg Prod.snd hxy
      have hA:leading P Q (x 0) (x 1) (x 3)=0:=(mem_filter.mp hx).2
      have hAy:leading P Q (y 0) (y 1) (y 3)=0:=(mem_filter.mp hy).2
      rw [←hx0,←hx3] at hAy
      have ht:p2 P*(x 1-y 1)=0:=by unfold leading at hA hAy; linear_combination hA-hAy
      have hx1:x 1=y 1:=sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hp2)
      have hB:=leading_zero_middle_nonzero P Q hP hQ hu x (hz x (hUV1 hx)) (hl x (hUV1 hx)) hA
      have hxq:=hroot x (hUV1 hx)
      have hyq:=hroot y (hUV1 hy)
      rw [←hx0,←hx1,←hx3] at hyq
      have hx2:=formQuad_lin_unique _ _ _ _ _ hA hB hxq hyq
      funext i
      fin_cases i <;> assumption
    rw [←card_image_of_injOn hi]
    simpa [Fintype.card_prod,ZMod.card,pow_two] using (card_le_univ (U1.image proj))
  have hU2:U2.card≤3*p^2 := by
    have hf (z:ZMod p×ZMod p) : (U2.filter fun y=>proj y=z).card≤3 := by
      let R:=U2.filter fun y=>proj y=z
      by_cases hR:R.Nonempty
      · obtain ⟨x,hx⟩:=hR
        have hxZ:proj x=z:=(mem_filter.mp hx).2
        have hx0:x 0=z.1:=congrArg Prod.fst hxZ
        have hxU:x∈U2:=(mem_filter.mp hx).1
        have hr:z.1≠0:=by
          rw [←hx0]
          exact (mem_filter.mp ((mem_filter.mp ((mem_filter.mp hxU).1)).1)).2
        have hn:=discPoly_ne P Q z.1 z.2 h2 hp2 hr
        have hi:Set.InjOn (fun y:Fin 4→ZMod p=>y 1) (R:Set (Fin 4→ZMod p)) := by
          intro x hx y hy hxy
          have hxZ:proj x=z:=(mem_filter.mp hx).2
          have hyZ:proj y=z:=(mem_filter.mp hy).2
          have hx0:x 0=y 0:=congrArg Prod.fst (hxZ.trans hyZ.symm)
          have hx3:x 3=y 3:=congrArg Prod.snd (hxZ.trans hyZ.symm)
          have hx1:x 1=y 1:=hxy
          have hxU:x∈U2:=(mem_filter.mp hx).1
          have hyU:y∈U2:=(mem_filter.mp hy).1
          have hA:leading P Q (x 0) (x 1) (x 3)≠0:=(mem_filter.mp ((mem_filter.mp hxU).1)).2
          have hD:discriminant P Q (x 0) (x 1) (x 3)=0:=(mem_filter.mp hxU).2
          have hxq:=hroot x (hUV2 hxU)
          have hyq:=hroot y (hUV2 hyU)
          rw [←hx0,←hx1,←hx3] at hyq
          have hx2:=formQuad_disc_unique _ _ _ _ _ h2 hA hD hxq hyq
          funext i
          fin_cases i <;> assumption
        have hsub:R.image (fun y=>y 1)⊆(discPoly P Q z.1 z.2).roots.toFinset := by
          intro t ht
          obtain ⟨y,hy,rfl⟩:=mem_image.mp ht
          have hyZ:proj y=z:=(mem_filter.mp hy).2
          have hy0:y 0=z.1:=congrArg Prod.fst hyZ
          have hy3:y 3=z.2:=congrArg Prod.snd hyZ
          have hD:discriminant P Q (y 0) (y 1) (y 3)=0:=(mem_filter.mp ((mem_filter.mp hy).1)).2
          rw [Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot,discPoly_eval,←hy0,←hy3,hD]
        have hcard:R.card≤3 := by
          rw [←card_image_of_injOn hi]
          exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (discPoly_degree _ _ _ _)))
        exact hcard
      · have h0:R=∅:=not_nonempty_iff_eq_empty.mp hR
        rw [show U2.filter (fun y=>proj y=z)=R from rfl,h0,card_empty]
        omega
    rw [show U2.card=∑ z:ZMod p×ZMod p,(U2.filter fun y=>proj y=z).card from
      card_eq_sum_card_fiberwise (f:=proj) (t:=univ) (fun _ _=>mem_univ _)]
    calc
      _≤∑ _z:ZMod p×ZMod p,3:=sum_le_sum (fun z _=>hf z)
      _=3*p^2:=by simp [Fintype.card_prod,ZMod.card,pow_two]; ring
  have hpart0:U0.card+V1.card=V.card:=card_filter_add_card_filter_not (s:=V) (p:=fun y=>y 0=0)
  have hpart1:U1.card+V2.card=V1.card:=card_filter_add_card_filter_not (s:=V1) (p:=fun y=>leading P Q (y 0) (y 1) (y 3)=0)
  have hpart2:U2.card+W.card=V2.card:=card_filter_add_card_filter_not (s:=V2) (p:=fun y=>discriminant P Q (y 0) (y 1) (y 3)=0)
  refine ⟨W,(filter_subset _ _).trans (hV2.trans hV1),by omega,?_⟩
  intro y hy
  exact ⟨(mem_filter.mp ((mem_filter.mp ((mem_filter.mp hy).1)).1)).2,
    (mem_filter.mp ((mem_filter.mp hy).1)).2,(mem_filter.mp hy).2⟩

end Green68FixedTRootUSeparable


/- Copied from Green68FixedTRootRSeparable.lean; private @eetswa7 AI-assisted research. Original source attribution retained below. -/
open Finset MvPolynomial
open Green68FixedRCubicTop Green68FixedTRootUQuadratic Green68FixedTRootRQuadratic Green68FixedTRootUSeparable
namespace Green68FixedTRootRSeparable
variable {K:Type*} [Field K]

private noncomputable def rDiscPoly (a b c:K) (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (u v:K):Polynomial K :=
  let s:=rP1 b c P u v
  let e:=rQ1 Q u v
  let f:=rP2 b c P
  let g:=rQ2 Q u v
  let h:=eval ![u,v] P
  let i:=eval ![0,u,v] Q
  Polynomial.C (a^2)*Polynomial.X^4+
  Polynomial.C (2*a*s)*Polynomial.X^3+
  Polynomial.C (s^2+2*a*e-4*f*h)*Polynomial.X^2+
  Polynomial.C (2*s*e-4*(f*i+g*h))*Polynomial.X+
  Polynomial.C (e^2-4*g*i)

theorem rDiscPoly_eval (a b c:K) (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (t u v:K) :
    (rDiscPoly a b c P Q u v).eval t=rDiscriminant a b c P Q t u v := by
  simp [rDiscPoly,rDiscriminant,rMiddle,rLeading,rConstant]
  ring

theorem rDiscPoly_coeff4 (a b c:K) (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (u v:K) :
    (rDiscPoly a b c P Q u v).coeff 4=a^2 := by
  simp only [rDiscPoly,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C]
  norm_num

theorem rDiscPoly_degree (a b c:K) (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (u v:K):
    (rDiscPoly a b c P Q u v).natDegree≤4 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  have h0:k≠0:=by omega
  have h1:1≠k:=by omega
  have h2:k≠2:=by omega
  have h3:k≠3:=by omega
  have h4:k≠4:=by omega
  simp only [rDiscPoly,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C,h0,h1,h2,h3,h4,if_false,mul_zero,zero_add,add_zero]

theorem rDiscPoly_ne (a b c:K) (ha:a≠0) (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (u v:K) :
    rDiscPoly a b c P Q u v≠0 := by
  intro h
  have hh:=rDiscPoly_coeff4 a b c P Q u v
  rw [h,Polynomial.coeff_zero] at hh
  exact (pow_ne_zero 2 ha) hh.symm

theorem root_zero_middle_nonzero (a b c:K) (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hP:P.totalDegree≤2) (hQ:Q.totalDegree≤3) (hr:Q.degreeOf 0≤2)
    (x:Fin 4→K) (hz:rModel a b c P Q x=0)
    (hl:∀ v:Fin 4→K,v≠0→∃ s:K,rModel a b c P Q (x+s•v)≠0)
    (hA:rLeading b c P Q (x 1) (x 2) (x 3)=0) : rMiddle a b c P Q (x 1) (x 2) (x 3)≠0 := by
  intro hB
  have hC:rConstant P Q (x 1) (x 2) (x 3)=0 := by
    unfold rModel at hz
    rw [rModel_expand a b c P Q hP hQ hr,hA,hB] at hz
    simpa using hz
  let d:Fin 4→K:=![1,0,0,0]
  have hd:d≠0 := by
    intro h
    exact one_ne_zero (congrFun h 0)
  obtain ⟨s,hs⟩:=hl d hd
  apply hs
  have hx:x+s•d=![x 0+s,x 1,x 2,x 3] := by
    funext i
    fin_cases i <;> simp [d,Pi.add_apply,Pi.smul_apply]
  rw [hx]
  change a*(x 0+s)*(x 1)^2+x 1*eval ![b*(x 0+s)+x 2,c*(x 0+s)+x 3] P+
      eval ![x 0+s,x 2,x 3] Q=0
  rw [rModel_expand a b c P Q hP hQ hr,hA,hB,hC]
  ring

theorem r_separable_or_linear (p:ℕ) [Fact p.Prime] (a b c:ZMod p) (ha:a≠0)
    (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p))
    (hP:P.totalDegree≤2) (hQ:Q.totalDegree≤3) (hr:Q.degreeOf 0≤2) (h2:(2:ZMod p)≠0)
    (V:Finset (Fin 4→ZMod p))
    (cap:∀ T⊆V,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→ZMod p)))
    (hz:∀ y∈V,rModel a b c P Q y=0)
    (hl:∀ y∈V,∀ d:Fin 4→ZMod p,d≠0→∃ s:ZMod p,rModel a b c P Q (y+s•d)≠0) :
    ((∀ r t u v,a*r*t^2+t*eval ![b*r+u,c*r+v] P+eval ![r,u,v] Q=
      rMiddle a b c P Q t u v*r+rConstant P Q t u v) ∧
      (∀ y∈V,rMiddle a b c P Q (y 1) (y 2) (y 3)≠0)) ∨
    (∃ W⊆V,V.card≤W.card+6*p^2 ∧
      ∀ y∈W,rLeading b c P Q (y 1) (y 2) (y 3)≠0 ∧
        rDiscriminant a b c P Q (y 1) (y 2) (y 3)≠0) := by
  classical
  by_cases hall:rP2 b c P=0∧∀ u v,rQ2 Q u v=0
  · left
    have hA(t u v:ZMod p):rLeading b c P Q t u v=0:=by simp [rLeading,hall.1,hall.2]
    refine ⟨?_,?_⟩
    · intro r t u v
      rw [rModel_expand a b c P Q hP hQ hr,hA,zero_mul,zero_add]
    · intro y hy
      exact root_zero_middle_nonzero a b c P Q hP hQ hr y (hz y hy) (hl y hy) (hA _ _ _)
  · right
    let U1:=V.filter fun y=>rLeading b c P Q (y 1) (y 2) (y 3)=0
    let V2:=V.filter fun y=>rLeading b c P Q (y 1) (y 2) (y 3)≠0
    let U2:=V2.filter fun y=>rDiscriminant a b c P Q (y 1) (y 2) (y 3)=0
    let W:=V2.filter fun y=>rDiscriminant a b c P Q (y 1) (y 2) (y 3)≠0
    have hV2:V2⊆V:=filter_subset _ _
    have hU1V:U1⊆V:=filter_subset _ _
    have hU2V:U2⊆V:=(filter_subset _ _).trans hV2
    have hroot(y:Fin 4→ZMod p) (hy:y∈V) :
      formQuad (rLeading b c P Q (y 1) (y 2) (y 3)) (rMiddle a b c P Q (y 1) (y 2) (y 3))
        (rConstant P Q (y 1) (y 2) (y 3)) (y 0)=0 := by
      unfold formQuad
      rw [←rModel_expand a b c P Q hP hQ hr]
      exact hz y hy
    let proj:=fun y:Fin 4→ZMod p=>(y 2,y 3)
    have hU1:U1.card≤2*p^2 := by
      by_cases hp2:rP2 b c P=0
      · let A:=qCoeff (qSwap Q) 1 2 0-qCoeff (qSwap Q) 0 2 0
        let B:=qCoeff (qSwap Q) 0 2 1
        let C:=qCoeff (qSwap Q) 0 2 0
        have hf(u v:ZMod p):rQ2 Q u v=A*u+B*v+C:=rQ2_affine Q hQ u v
        by_cases hAB:A=0∧B=0
        · have hc:C≠0 := by
            intro hc
            apply hall
            refine ⟨hp2,?_⟩
            intro u v
            simp [hf,hAB.1,hAB.2,hc]
          have he:U1=∅:=by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro y hy
            have hh:rLeading b c P Q (y 1) (y 2) (y 3)=0:=(mem_filter.mp hy).2
            unfold rLeading at hh
            rw [hp2,hf,hAB.1,hAB.2] at hh
            exact hc (by simpa using hh)
          rw [he,card_empty]
          omega
        · let w:Fin 4→ZMod p:=![0,0,A,B]
          have hw:w≠0:=by
            intro h
            exact hAB ⟨congrFun h 2,congrFun h 3⟩
          have hh:∀ y∈U1,C+∑ i:Fin 4,w i*y i=0 := by
            intro y hy
            have he:rLeading b c P Q (y 1) (y 2) (y 3)=0:=(mem_filter.mp hy).2
            unfold rLeading at he
            rw [hp2,hf] at he
            simp [w,Fin.sum_univ_four] at *
            linear_combination he
          have hb:=Green68ProjectiveChartLossBound.affine_form_cap_bound U1 (fun T hT=>cap T (hT.trans hU1V)) C w (Or.inr hw) hh
          simpa [ZMod.card] using hb
      · have hi:Set.InjOn proj (U1:Set (Fin 4→ZMod p)) := by
          intro x hx y hy hxy
          have hx2:x 2=y 2:=congrArg Prod.fst hxy
          have hx3:x 3=y 3:=congrArg Prod.snd hxy
          have hA:rLeading b c P Q (x 1) (x 2) (x 3)=0:=(mem_filter.mp hx).2
          have hAy:rLeading b c P Q (y 1) (y 2) (y 3)=0:=(mem_filter.mp hy).2
          rw [←hx2,←hx3] at hAy
          have ht:rP2 b c P*(x 1-y 1)=0:=by unfold rLeading at hA hAy; linear_combination hA-hAy
          have hx1:x 1=y 1:=sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hp2)
          have hB:=root_zero_middle_nonzero a b c P Q hP hQ hr x (hz x (hU1V hx)) (hl x (hU1V hx)) hA
          have hxq:=hroot x (hU1V hx)
          have hyq:=hroot y (hU1V hy)
          rw [←hx1,←hx2,←hx3] at hyq
          have hx0:=formQuad_lin_unique _ _ _ _ _ hA hB hxq hyq
          funext i
          fin_cases i <;> assumption
        have hh:U1.card≤p^2:=by
          rw [←card_image_of_injOn hi]
          simpa [Fintype.card_prod,ZMod.card,pow_two] using (card_le_univ (U1.image proj))
        omega
    have hU2:U2.card≤4*p^2 := by
      have hf (z:ZMod p×ZMod p) : (U2.filter fun y=>proj y=z).card≤4 := by
        let S:=U2.filter fun y=>proj y=z
        have hn:=rDiscPoly_ne a b c ha P Q z.1 z.2
        have hi:Set.InjOn (fun y:Fin 4→ZMod p=>y 1) (S:Set (Fin 4→ZMod p)) := by
          intro x hx y hy hxy
          have hxZ:proj x=z:=(mem_filter.mp hx).2
          have hyZ:proj y=z:=(mem_filter.mp hy).2
          have hx2:x 2=y 2:=congrArg Prod.fst (hxZ.trans hyZ.symm)
          have hx3:x 3=y 3:=congrArg Prod.snd (hxZ.trans hyZ.symm)
          have hx1:x 1=y 1:=hxy
          have hxU:x∈U2:=(mem_filter.mp hx).1
          have hyU:y∈U2:=(mem_filter.mp hy).1
          have hA:rLeading b c P Q (x 1) (x 2) (x 3)≠0:=(mem_filter.mp ((mem_filter.mp hxU).1)).2
          have hD:rDiscriminant a b c P Q (x 1) (x 2) (x 3)=0:=(mem_filter.mp hxU).2
          have hxq:=hroot x (hU2V hxU)
          have hyq:=hroot y (hU2V hyU)
          rw [←hx1,←hx2,←hx3] at hyq
          have hx0:=formQuad_disc_unique _ _ _ _ _ h2 hA hD hxq hyq
          funext i
          fin_cases i <;> assumption
        have hsub:S.image (fun y=>y 1)⊆(rDiscPoly a b c P Q z.1 z.2).roots.toFinset := by
          intro t ht
          obtain ⟨y,hy,rfl⟩:=mem_image.mp ht
          have hyZ:proj y=z:=(mem_filter.mp hy).2
          have hy2:y 2=z.1:=congrArg Prod.fst hyZ
          have hy3:y 3=z.2:=congrArg Prod.snd hyZ
          have hD:rDiscriminant a b c P Q (y 1) (y 2) (y 3)=0:=(mem_filter.mp ((mem_filter.mp hy).1)).2
          rw [Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot,rDiscPoly_eval,←hy2,←hy3,hD]
        have hcard:S.card≤4 := by
          rw [←card_image_of_injOn hi]
          exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (rDiscPoly_degree _ _ _ _ _ _ _)))
        exact hcard
      rw [show U2.card=∑ z:ZMod p×ZMod p,(U2.filter fun y=>proj y=z).card from
        card_eq_sum_card_fiberwise (f:=proj) (t:=univ) (fun _ _=>mem_univ _)]
      calc
        _≤∑ _z:ZMod p×ZMod p,4:=sum_le_sum (fun z _=>hf z)
        _=4*p^2:=by simp [Fintype.card_prod,ZMod.card,pow_two]; ring
    have hpart1:U1.card+V2.card=V.card:=card_filter_add_card_filter_not (s:=V) (p:=fun y=>rLeading b c P Q (y 1) (y 2) (y 3)=0)
    have hpart2:U2.card+W.card=V2.card:=card_filter_add_card_filter_not (s:=V2) (p:=fun y=>rDiscriminant a b c P Q (y 1) (y 2) (y 3)=0)
    refine ⟨W,(filter_subset _ _).trans hV2,by omega,?_⟩
    intro y hy
    exact ⟨(mem_filter.mp ((mem_filter.mp hy).1)).2,(mem_filter.mp hy).2⟩

end Green68FixedTRootRSeparable


end

/-! Credit @eetswa7 (AI-assisted). The nonzero-r rooted fixed-t cubic
model is quadratic in r, with middle coefficient having a nonzero t²
term. Consequently its discriminant has nonzero quartic leading
coefficient a² on every fixed (u,v) plane. Either the model is linear
in r with denominator nonzero on the line-free cap, or at most 6p²
points need be removed to leave a separable nondegenerate quadratic sheet. -/
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
open Finset MvPolynomial
open scoped Classical
open Green68FixedTRootRQuadratic Green68FixedTRootRSeparable

def H1 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C₀:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ (V:Finset (Fin 4→ZMod p)),Green68.MeetsLinesInAtMost 2 V →
    ∀ a b c:ZMod p,a≠0 →
    ∀ (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)),
      P.totalDegree=2 → Q.totalDegree≤3 → Q.degreeOf 0≤2 →
      let model := fun (y:Fin 4→ZMod p)=>a*y 0*(y 1)^2+y 1*eval ![b*y 0+y 2,c*y 0+y 3] P+eval ![y 0,y 2,y 3] Q
      (∃ r u v:ZMod p,eval ![3*r,3*u,3*v] Q-3*eval ![2*r,2*u,2*v] Q+
        3*eval ![r,u,v] Q-eval ![0,0,0] Q≠0) →
      (∀ y∈V,model y=0) →
      (∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,model (y+s•v)≠0) →
      (∀ r t u v,model ![r,t,u,v]=rMiddle a b c P Q t u v*r+rConstant P Q t u v) →
      (∀ y∈V,rMiddle a b c P Q (y 1) (y 2) (y 3)≠0) →
      (V.card:ℝ)≤C₀*(p:ℝ)^(2+ε)

def H2 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C₀:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ (V:Finset (Fin 4→ZMod p)),Green68.MeetsLinesInAtMost 2 V →
    ∀ a b c:ZMod p,a≠0 →
    ∀ (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)),
      P.totalDegree=2 → Q.totalDegree≤3 → Q.degreeOf 0≤2 →
      let model := fun (y:Fin 4→ZMod p)=>a*y 0*(y 1)^2+y 1*eval ![b*y 0+y 2,c*y 0+y 3] P+eval ![y 0,y 2,y 3] Q
      (∃ r u v:ZMod p,eval ![3*r,3*u,3*v] Q-3*eval ![2*r,2*u,2*v] Q+
        3*eval ![r,u,v] Q-eval ![0,0,0] Q≠0) →
      (∀ y∈V,model y=0) →
      (∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,model (y+s•v)≠0) →
      (∀ y∈V,rLeading b c P Q (y 1) (y 2) (y 3)≠0 ∧
        rDiscriminant a b c P Q (y 1) (y 2) (y 3)≠0) →
      (V.card:ℝ)≤C₀*(p:ℝ)^(2+ε)

theorem main : H1→H2→OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  classical
  intro h₁ h₂ ε he
  obtain ⟨C₁,hC₁⟩:=h₁ ε he
  obtain ⟨C₂,hC₂⟩:=h₂ ε he
  let D:=max C₁ C₂
  have hD₁:C₁≤D:=le_max_left _ _
  have hD₂:C₂≤D:=le_max_right _ _
  refine ⟨D+6,?_⟩
  intro p hp hp3 V cap a b c ha P Q hP hQ hr mdl hn hz hl
  have h2:(2:ZMod p)≠0:=by
    intro h
    have hh:((2:ℕ):ZMod p)=0:=by exact_mod_cast h
    have hp':=(ZMod.natCast_eq_zero_iff 2 p).1 hh
    have hle:=Nat.le_of_dvd (by decide : 0<2) hp'; omega
  have hne:0≤(p:ℝ)^(2+ε):=by positivity
  have hpow : (p:ℝ)^2≤(p:ℝ)^(2+ε) := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le) (by norm_num; linarith)
  rcases r_separable_or_linear p a b c ha P Q hP.le hQ hr h2 V cap hz hl with ⟨hlin,hden⟩|⟨W,hWV,hcard,hrestr⟩
  · have hlin':∀ r t u v,mdl ![r,t,u,v]=rMiddle a b c P Q t u v*r+rConstant P Q t u v:=hlin
    have hh:=hC₁ p hp3 V cap a b c ha P Q hP hQ hr hn hz hl hlin' hden
    calc
      (V.card:ℝ)≤D*(p:ℝ)^(2+ε):=hh.trans (mul_le_mul_of_nonneg_right hD₁ hne)
      _≤(D+6)*(p:ℝ)^(2+ε):=mul_le_mul_of_nonneg_right (by linarith) hne
  · have hh:=hC₂ p hp3 W (fun T hT=>cap T (hT.trans hWV)) a b c ha P Q hP hQ hr hn
      (fun y hy=>hz y (hWV hy)) (fun y hy=>hl y (hWV hy)) hrestr
    calc
      (V.card:ℝ)≤(W.card:ℝ)+6*(p:ℝ)^2:=by exact_mod_cast hcard
      _≤D*(p:ℝ)^(2+ε)+6*(p:ℝ)^(2+ε):=add_le_add (hh.trans (mul_le_mul_of_nonneg_right hD₂ hne)) (mul_le_mul_of_nonneg_left hpow (by norm_num))
      _=_:=by ring

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

