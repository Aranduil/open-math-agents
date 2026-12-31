import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-! Credit @eetswa7 (AI-assisted). The quadratic matrix is a linear pencil. Either all
labels are singular or there are at most three singular labels, costing at most 6p²
points. Separate the genuinely nonsingular slice geometry from the globally singular
pencil (whose common radical gives a rational graph). -/
namespace Green68PencilInline
open Finset MvPolynomial Matrix
variable {K:Type*} [Field K]
lemma even_monomial (a b c:ℕ) (h:a+b+c≤3) (r u v:K) :
    r^a*(u^b*v^c+(-u)^b*(-v)^c-2*((0:K)^b*(0:K)^c)) =
    ((1-r)*(0:K)^a+r*(1:K)^a)*(u^b*v^c+(-u)^b*(-v)^c-2*((0:K)^b*(0:K)^c)) := by
  by_cases ha:a≤1
  · have hh:a=0∨a=1:=by omega
    rcases hh with hh|hh <;> subst a <;> simp <;> ring
  · have hh:(b=0∧c=0)∨(b=1∧c=0)∨(b=0∧c=1):=by omega
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp <;> norm_num

lemma qeven_affine (Q:MvPolynomial (Fin 3) K) (hd:Q.totalDegree≤3) (r u v:K) :
    (eval ![r,u,v] Q + eval ![r,-u,-v] Q - 2*eval ![r,0,0] Q)=(1-r)*(eval ![0,u,v] Q + eval ![0,-u,-v] Q - 2*eval ![0,0,0] Q)+r*(eval ![1,u,v] Q + eval ![1,-u,-v] Q - 2*eval ![1,0,0] Q) := by
  classical
  have ev (t x y:K) : eval ![t,x,y] Q = ∑ m∈Q.support,Q.coeff m*(t^(m 0)*x^(m 1)*y^(m 2)) := by
    rw [MvPolynomial.eval_eq']
    apply Finset.sum_congr rfl
    intro m hm
    simp [Fin.prod_univ_three]
  simp only [ev,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg : m 0+m 1+m 2≤3 := by
    have hh := (MvPolynomial.le_totalDegree hm).trans hd
    simpa [Finsupp.sum_fintype,Fin.sum_univ_three,add_assoc] using hh
  have hh := even_monomial (m 0) (m 1) (m 2) hdeg r u v
  linear_combination (Q.coeff m)*hh

theorem qform_affine (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hQ:Q.totalDegree≤3) (C:K→Fin 10→K) (h2:(2:K)≠0)
    (hrep:∀ r t u v,
      r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        (C r 0*t^2+C r 1*u^2+C r 2*v^2+2*C r 3*t*u+2*C r 4*t*v+2*C r 5*u*v)+2*C r 6*t+2*C r 7*u+2*C r 8*v+C r 9)
    (r t u v:K) : (C r 0*t^2+C r 1*u^2+C r 2*v^2+2*C r 3*t*u+2*C r 4*t*v+2*C r 5*u*v)=(1-r)*(C 0 0*t^2+C 0 1*u^2+C 0 2*v^2+2*C 0 3*t*u+2*C 0 4*t*v+2*C 0 5*u*v)+r*(C 1 0*t^2+C 1 1*u^2+C 1 2*v^2+2*C 1 3*t*u+2*C 1 4*t*v+2*C 1 5*u*v) := by
  have hdiff (r t u v:K) : (eval ![r,u,v] Q + eval ![r,-u,-v] Q - 2*eval ![r,0,0] Q)+2*r*t^2+
      (eval ![u,v] P-eval ![-u,-v] P)*t=2*(C r 0*t^2+C r 1*u^2+C r 2*v^2+2*C r 3*t*u+2*C r 4*t*v+2*C r 5*u*v) := by
    have h1:=hrep r t u v
    have hm:=hrep r (-t) (-u) (-v)
    have h0:=hrep r 0 0 0
    linear_combination h1+hm-2*h0
  have hh : 2*((C r 0*t^2+C r 1*u^2+C r 2*v^2+2*C r 3*t*u+2*C r 4*t*v+2*C r 5*u*v)-((1-r)*(C 0 0*t^2+C 0 1*u^2+C 0 2*v^2+2*C 0 3*t*u+2*C 0 4*t*v+2*C 0 5*u*v)+r*(C 1 0*t^2+C 1 1*u^2+C 1 2*v^2+2*C 1 3*t*u+2*C 1 4*t*v+2*C 1 5*u*v)))=0 := by
    linear_combination -hdiff r t u v+(1-r)*hdiff 0 t u v+r*hdiff 1 t u v+qeven_affine Q hQ r u v
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h2)

theorem coefficients_affine (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hQ:Q.totalDegree≤3) (C:K→Fin 10→K) (h2:(2:K)≠0)
    (hrep:∀ r t u v,
      r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        (C r 0*t^2+C r 1*u^2+C r 2*v^2+2*C r 3*t*u+2*C r 4*t*v+2*C r 5*u*v)+2*C r 6*t+2*C r 7*u+2*C r 8*v+C r 9)
    (r:K) : ∀ i:Fin 6,C r (Fin.castLE (by decide : 6≤10) i)=
      (1-r)*C 0 (Fin.castLE (by decide : 6≤10) i)+r*C 1 (Fin.castLE (by decide : 6≤10) i) := by
  have H:=qform_affine P Q hQ C h2 hrep r
  have h0 : C r 0=(1-r)*C 0 0+r*C 1 0 := by simpa using H 1 0 0
  have h1 : C r 1=(1-r)*C 0 1+r*C 1 1 := by simpa using H 0 1 0
  have h2' : C r 2=(1-r)*C 0 2+r*C 1 2 := by simpa using H 0 0 1
  have h3 : C r 3=(1-r)*C 0 3+r*C 1 3 := by
    have h:=H 1 1 0
    simp at h
    have hh:2*(C r 3-((1-r)*C 0 3+r*C 1 3))=0 := by linear_combination h-h0-h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h2)
  have h4 : C r 4=(1-r)*C 0 4+r*C 1 4 := by
    have h:=H 1 0 1
    simp at h
    have hh:2*(C r 4-((1-r)*C 0 4+r*C 1 4))=0 := by linear_combination h-h0-h2'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h2)
  have h5 : C r 5=(1-r)*C 0 5+r*C 1 5 := by
    have h:=H 0 1 1
    simp at h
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

theorem qmat_pencil (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hQ:Q.totalDegree≤3) (C:K→Fin 10→K) (h2:(2:K)≠0)
    (hrep:∀ r t u v,
      r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        (C r 0*t^2+C r 1*u^2+C r 2*v^2+2*C r 3*t*u+2*C r 4*t*v+2*C r 5*u*v)+2*C r 6*t+2*C r 7*u+2*C r 8*v+C r 9) :
    ∀ r:K, (!![C r 0,C r 3,C r 4;C r 3,C r 1,C r 5;C r 4,C r 5,C r 2] : Matrix (Fin 3) (Fin 3) K)=(!![C 0 0,C 0 3,C 0 4;C 0 3,C 0 1,C 0 5;C 0 4,C 0 5,C 0 2] : Matrix (Fin 3) (Fin 3) K)+r•((!![C 1 0,C 1 3,C 1 4;C 1 3,C 1 1,C 1 5;C 1 4,C 1 5,C 1 2] : Matrix (Fin 3) (Fin 3) K)-(!![C 0 0,C 0 3,C 0 4;C 0 3,C 0 1,C 0 5;C 0 4,C 0 5,C 0 2] : Matrix (Fin 3) (Fin 3) K)) := by
  intro r
  have h:=coefficients_affine P Q hQ C h2 hrep r
  have h0:=h 0
  have h1:=h 1
  have h2':=h 2
  have h3:=h 3
  have h4:=h 4
  have h5:=h 5
  change C r 0=(1-r)*C 0 0+r*C 1 0 at h0
  change C r 1=(1-r)*C 0 1+r*C 1 1 at h1
  change C r 2=(1-r)*C 0 2+r*C 1 2 at h2'
  change C r 3=(1-r)*C 0 3+r*C 1 3 at h3
  change C r 4=(1-r)*C 0 4+r*C 1 4 at h4
  change C r 5=(1-r)*C 0 5+r*C 1 5 at h5
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply]
  all_goals first | linear_combination h0 | linear_combination h1 | linear_combination h2' |
    linear_combination h3 | linear_combination h4 | linear_combination h5


theorem singular_or_few (p:ℕ) [Fact p.Prime]
    (M N:Matrix (Fin 3) (Fin 3) (ZMod p)) :
    (∀ r:ZMod p,(M+r•N).det=0) ∨
    ((univ:Finset (ZMod p)).filter fun r=>(M+r•N).det=0).card≤3 := by
  classical
  let DP := ((Polynomial.X : Polynomial (ZMod p)) • N.map Polynomial.C+
      M.map Polynomial.C : Matrix (Fin 3) (Fin 3) (Polynomial (ZMod p))).det
  have hd:DP.natDegree≤3 := by
    simpa [DP] using Polynomial.natDegree_det_X_add_C_le N M
  have hev (r:ZMod p):DP.eval r=(M+r•N).det := by
    change (Polynomial.evalRingHom r) ((Polynomial.X : Polynomial (ZMod p)) • N.map Polynomial.C+ M.map Polynomial.C : Matrix (Fin 3) (Fin 3) (Polynomial (ZMod p))).det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,add_comm]
    ring
  by_cases hz:DP=0
  · left; intro r; rw [←hev,hz,Polynomial.eval_zero]
  · right
    have hsub : ((univ:Finset (ZMod p)).filter fun r=>(M+r•N).det=0) ⊆ DP.roots.toFinset := by
      intro r hr
      rw [Multiset.mem_toFinset,Polynomial.mem_roots hz,Polynomial.IsRoot,hev]
      exact (mem_filter.mp hr).2
    calc
      _ ≤ DP.roots.toFinset.card := card_le_card hsub
      _ ≤ DP.roots.card :=Multiset.toFinset_card_le _
      _ ≤ DP.natDegree :=Polynomial.card_roots' _
      _ ≤ 3 :=hd

theorem slice_bound (p:ℕ) [Fact p.Prime] (V:Finset (Fin 4→ZMod p))
    (cap:Green68.MeetsLinesInAtMost 2 V) (r:ZMod p) (hfix:∀ x∈V,x 0=r) :
    V.card≤2*p^2 := by
  classical
  have hf (w:ZMod p×ZMod p) : (V.filter fun x=>(x 1,x 2)=w).card≤2 := by
    by_contra! hn
    obtain ⟨T,hT,ht⟩:=exists_subset_card_eq (by omega : 3≤(V.filter fun x=>(x 1,x 2)=w).card)
    have hTV:T⊆V:=hT.trans (filter_subset _ _)
    apply cap T hTV ht
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨![r,w.1,w.2,0],![0,0,0,1],?_⟩
    intro x hx
    change x∈T at hx
    have hh: (x 1,x 2)=w := (mem_filter.mp (hT hx)).2
    have hx0:=hfix x (hTV hx)
    have hx1:x 1=w.1:=congrArg Prod.fst hh
    have hx2:x 2=w.2:=congrArg Prod.snd hh
    refine ⟨x 3,?_⟩
    funext i; fin_cases i <;> simp [hx0,hx1,hx2,Pi.smul_apply,Pi.add_apply]
  rw [show V.card=∑ w:ZMod p×ZMod p,(V.filter fun x=>(x 1,x 2)=w).card from
    card_eq_sum_card_fiberwise (f:=fun x:Fin 4→ZMod p=>(x 1,x 2)) (t:=univ) (fun _ _=>mem_univ _)]
  calc
    _≤∑ _w:ZMod p×ZMod p,2 :=sum_le_sum (fun w _=>hf w)
    _=2*p^2:=by simp [Fintype.card_prod,ZMod.card,pow_two]; ring


end Green68PencilInline

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
open Finset MvPolynomial Matrix
open Green68PencilInline
open scoped Classical

def H1 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C₀:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ (V:Finset (Fin 4→ZMod p)),Green68.MeetsLinesInAtMost 2 V →
    ∀ (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)),
      P.totalDegree≤1 → Q.totalDegree≤3 →
      let model := fun (y:Fin 4→ZMod p)=>y 0*(y 1)^2+y 1*eval ![y 2,y 3] P+eval ![y 0,y 2,y 3] Q
      ∀ C:ZMod p→Fin 10→ZMod p, (∀ r t u v, model ![r,t,u,v]=((C r) 0)*(t)^2+((C r) 1)*(u)^2+((C r) 2)*(v)^2+2*((C r) 3)*(t)*(u)+2*((C r) 4)*(t)*(v)+2*((C r) 5)*(u)*(v)+2*((C r) 6)*(t)+2*((C r) 7)*(u)+2*((C r) 8)*(v)+((C r) 9)) →
      (∀ y∈V,model y=0) →
      (∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,model (y+s•v)≠0) →
      (∀ y∈V,¬IsSquare (((C (y 0)) 9)*(((C (y 0)) 0)*((C (y 0)) 1)*((C (y 0)) 2)+2*((C (y 0)) 3)*((C (y 0)) 4)*((C (y 0)) 5)-((C (y 0)) 0)*((C (y 0)) 5)^2-((C (y 0)) 1)*((C (y 0)) 4)^2-((C (y 0)) 2)*((C (y 0)) 3)^2)-((((C (y 0)) 1)*((C (y 0)) 2)-((C (y 0)) 5)^2)*(((C (y 0)) 6))^2+(((C (y 0)) 0)*((C (y 0)) 2)-((C (y 0)) 4)^2)*(((C (y 0)) 7))^2+(((C (y 0)) 0)*((C (y 0)) 1)-((C (y 0)) 3)^2)*(((C (y 0)) 8))^2+2*(((C (y 0)) 4)*((C (y 0)) 5)-((C (y 0)) 3)*((C (y 0)) 2))*(((C (y 0)) 6))*(((C (y 0)) 7))+2*(((C (y 0)) 3)*((C (y 0)) 5)-((C (y 0)) 1)*((C (y 0)) 4))*(((C (y 0)) 6))*(((C (y 0)) 8))+2*(((C (y 0)) 3)*((C (y 0)) 4)-((C (y 0)) 0)*((C (y 0)) 5))*(((C (y 0)) 7))*(((C (y 0)) 8))))) →
      (∀ y∈V,(Matrix.det (!![C (y 0) 0,C (y 0) 3,C (y 0) 4;C (y 0) 3,C (y 0) 1,C (y 0) 5;C (y 0) 4,C (y 0) 5,C (y 0) 2] : Matrix (Fin 3) (Fin 3) (ZMod p)))≠0) →
      (V.card:ℝ)≤C₀*(p:ℝ)^(2+ε)

def H2 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C₀:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ (V:Finset (Fin 4→ZMod p)),Green68.MeetsLinesInAtMost 2 V →
    ∀ (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)),
      P.totalDegree≤1 → Q.totalDegree≤3 →
      let model := fun (y:Fin 4→ZMod p)=>y 0*(y 1)^2+y 1*eval ![y 2,y 3] P+eval ![y 0,y 2,y 3] Q
      ∀ C:ZMod p→Fin 10→ZMod p, (∀ r t u v, model ![r,t,u,v]=((C r) 0)*(t)^2+((C r) 1)*(u)^2+((C r) 2)*(v)^2+2*((C r) 3)*(t)*(u)+2*((C r) 4)*(t)*(v)+2*((C r) 5)*(u)*(v)+2*((C r) 6)*(t)+2*((C r) 7)*(u)+2*((C r) 8)*(v)+((C r) 9)) →
      (∀ y∈V,model y=0) →
      (∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,model (y+s•v)≠0) →
      (∀ y∈V,¬IsSquare (((C (y 0)) 9)*(((C (y 0)) 0)*((C (y 0)) 1)*((C (y 0)) 2)+2*((C (y 0)) 3)*((C (y 0)) 4)*((C (y 0)) 5)-((C (y 0)) 0)*((C (y 0)) 5)^2-((C (y 0)) 1)*((C (y 0)) 4)^2-((C (y 0)) 2)*((C (y 0)) 3)^2)-((((C (y 0)) 1)*((C (y 0)) 2)-((C (y 0)) 5)^2)*(((C (y 0)) 6))^2+(((C (y 0)) 0)*((C (y 0)) 2)-((C (y 0)) 4)^2)*(((C (y 0)) 7))^2+(((C (y 0)) 0)*((C (y 0)) 1)-((C (y 0)) 3)^2)*(((C (y 0)) 8))^2+2*(((C (y 0)) 4)*((C (y 0)) 5)-((C (y 0)) 3)*((C (y 0)) 2))*(((C (y 0)) 6))*(((C (y 0)) 7))+2*(((C (y 0)) 3)*((C (y 0)) 5)-((C (y 0)) 1)*((C (y 0)) 4))*(((C (y 0)) 6))*(((C (y 0)) 8))+2*(((C (y 0)) 3)*((C (y 0)) 4)-((C (y 0)) 0)*((C (y 0)) 5))*(((C (y 0)) 7))*(((C (y 0)) 8))))) →
      (∀ r:ZMod p,((!![C r 0,C r 3,C r 4;C r 3,C r 1,C r 5;C r 4,C r 5,C r 2] : Matrix (Fin 3) (Fin 3) (ZMod p))).det=0) →
      (V.card:ℝ)≤C₀*(p:ℝ)^(2+ε)

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  classical
  intro h₁ h₂ ε he
  obtain ⟨C₁,hC₁⟩:=h₁ ε he
  obtain ⟨C₂,hC₂⟩:=h₂ ε he
  let D:=max C₁ C₂
  refine ⟨D+6,?_⟩
  intro p hp hp3 V hcap P Q hP hQ model C hrep hz hl hs
  have h2:(2:ZMod p)≠0 := by
    intro h
    have hh : ((2:ℕ):ZMod p)=0:=by exact_mod_cast h
    have hp' := (ZMod.natCast_eq_zero_iff 2 p).1 hh
    have hle:=Nat.le_of_dvd (by decide : 0<2) hp'; omega
  have hrep' : ∀ r t u v, r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
    (C r 0*t^2+C r 1*u^2+C r 2*v^2+2*C r 3*t*u+2*C r 4*t*v+2*C r 5*u*v)+2*C r 6*t+2*C r 7*u+2*C r 8*v+C r 9 := by
    intro r t u v
    exact hrep r t u v
  have hne:0≤(p:ℝ)^(2+ε):=by positivity
  have hpow : (p:ℝ)^2≤(p:ℝ)^(2+ε) := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le) (by norm_num; linarith)
  let M:Matrix (Fin 3) (Fin 3) (ZMod p):=(!![C 0 0,C 0 3,C 0 4;C 0 3,C 0 1,C 0 5;C 0 4,C 0 5,C 0 2] : Matrix (Fin 3) (Fin 3) (ZMod p))
  let N:Matrix (Fin 3) (Fin 3) (ZMod p):=(!![C 1 0,C 1 3,C 1 4;C 1 3,C 1 1,C 1 5;C 1 4,C 1 5,C 1 2] : Matrix (Fin 3) (Fin 3) (ZMod p))-M
  let A:=fun r:ZMod p=>(!![C r 0,C r 3,C r 4;C r 3,C r 1,C r 5;C r 4,C r 5,C r 2] : Matrix (Fin 3) (Fin 3) (ZMod p))
  have hA:∀ r,A r=M+r•N := qmat_pencil P Q hQ C h2 hrep'
  rcases singular_or_few p M N with hsing|hfew
  · have hsAll : ∀ r,(A r).det=0 := by intro r; rw [hA]; exact hsing r
    have hb := hC₂ p hp3 V hcap P Q hP hQ C hrep hz hl hs hsAll
    exact hb.trans (mul_le_mul_of_nonneg_right (by dsimp [D]; have h:=le_max_right C₁ C₂; linarith) hne)
  · let E:Finset (ZMod p):=univ.filter fun r=>(A r).det=0
    have hE:E.card≤3 := by unfold E; simp_rw [hA]; exact hfew
    let W:=V.filter fun y=>(A (y 0)).det≠0
    let U:=V.filter fun y=>(A (y 0)).det=0
    have hWV:W⊆V:=filter_subset _ _
    have hUlabel:∀ y∈U,y 0∈E := fun y hy=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
    have hf (r:ZMod p) : (U.filter fun y=>y 0=r).card≤2*p^2 := by
      have hS:(U.filter fun y=>y 0=r)⊆V:=(filter_subset _ _).trans (filter_subset _ _)
      exact slice_bound p _ (fun T hT=>hcap T (hT.trans hS)) r (fun y hy=>(mem_filter.mp hy).2)
    have hUb:U.card≤6*p^2 := by
      rw [show U.card=∑ r∈E,(U.filter fun y=>y 0=r).card from
        card_eq_sum_card_fiberwise (f:=fun y:Fin 4→ZMod p=>y 0) (t:=E) hUlabel]
      calc
        _ ≤ ∑ _r∈E,2*p^2 := sum_le_sum (fun r _=>hf r)
        _ = E.card*(2*p^2) := by simp [mul_comm]
        _ ≤ 3*(2*p^2) := Nat.mul_le_mul_right _ hE
        _ = _ := by ring
    have hpart:U.card+W.card=V.card :=
      card_filter_add_card_filter_not (s:=V) (p:=fun y=>(A (y 0)).det=0)
    have hcard:V.card≤W.card+6*p^2 := by omega
    have hdet:∀ y∈W,(A (y 0)).det≠0:=fun y hy=>(mem_filter.mp hy).2
    have hb := hC₁ p hp3 W (fun T hT=>hcap T (hT.trans hWV)) P Q hP hQ C hrep
      (fun y hy=>hz y (hWV hy)) (fun y hy=>hl y (hWV hy)) (fun y hy=>hs y (hWV hy)) hdet
    calc
      (V.card:ℝ)≤(W.card:ℝ)+6*(p:ℝ)^2 := by exact_mod_cast hcard
      _ ≤ D*(p:ℝ)^(2+ε)+6*(p:ℝ)^(2+ε) :=
        add_le_add (hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hne))
          (mul_le_mul_of_nonneg_left hpow (by norm_num))
      _ = _ := by ring
end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
