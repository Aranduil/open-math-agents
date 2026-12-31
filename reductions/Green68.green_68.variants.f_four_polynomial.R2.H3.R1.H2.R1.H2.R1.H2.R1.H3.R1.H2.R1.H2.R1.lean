import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-! Credit @eetswa7 (AI-assisted). The genuinely cubic fixed-r section has a nonzero homogeneous binary cubic top, independent of r. If it has a rational root, align the root with u, obtaining Q.degreeOf u ≤2, hence fixed-v quadratic slices. Otherwise every nonconstant fixed-r line is impossible at r≠0, so only varying-r lines need be checked. -/
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
open Finset MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C₀:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ (V:Finset (Fin 4→ZMod p)),Green68.MeetsLinesInAtMost 2 V →
    ∀ (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)),
      P.totalDegree≤1 → Q.totalDegree≤3 → Q.degreeOf 1≤2 →
      let model := fun (y:Fin 4→ZMod p)=>y 0*(y 1)^2+y 1*eval ![y 2,y 3] P+eval ![y 0,y 2,y 3] Q
      (¬∃ C:ZMod p→Fin 10→ZMod p,∀ r t u v, model ![r,t,u,v]=((C r) 0)*(t)^2+((C r) 1)*(u)^2+((C r) 2)*(v)^2+2*((C r) 3)*(t)*(u)+2*((C r) 4)*(t)*(v)+2*((C r) 5)*(u)*(v)+2*((C r) 6)*(t)+2*((C r) 7)*(u)+2*((C r) 8)*(v)+((C r) 9)) →
      (∀ y∈V,model y=0) →
      (∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,model (y+s•v)≠0) →
      (V.card:ℝ)≤C₀*(p:ℝ)^(2+ε)

def H2 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C₀:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ (V:Finset (Fin 4→ZMod p)),Green68.MeetsLinesInAtMost 2 V →
    ∀ (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)),
      P.totalDegree≤1 → Q.totalDegree≤3 →
      let model := fun (y:Fin 4→ZMod p)=>y 0*(y 1)^2+y 1*eval ![y 2,y 3] P+eval ![y 0,y 2,y 3] Q
      (∀ a b:ZMod p,a≠0∨b≠0→eval ![0,3*a,3*b] Q-3*eval ![0,2*a,2*b] Q+3*eval ![0,a,b] Q-eval ![0,0,0] Q≠0) →
      (∀ y∈V,y 0≠0 ∧ model y=0) →
      (∀ y∈V,∀ v:Fin 4→ZMod p,v 0≠0→∃ s:ZMod p,model (y+s•v)≠0) →
      (V.card:ℝ)≤C₀*(p:ℝ)^(2+ε)

theorem slice_zero_bound (p:ℕ) [Fact p.Prime] (V:Finset (Fin 4→ZMod p))
    (cap:Green68.MeetsLinesInAtMost 2 V) (hfix:∀ x∈V,x 0=0) :
    V.card≤2*p^2 := by
  classical
  have hf (w:ZMod p×ZMod p) : (V.filter fun x=>(x 1,x 2)=w).card≤2 := by
    by_contra! hn
    obtain ⟨T,hT,ht⟩:=exists_subset_card_eq (by omega : 3≤(V.filter fun x=>(x 1,x 2)=w).card)
    have hTV:T⊆V:=hT.trans (filter_subset _ _)
    apply cap T hTV ht
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨![0,w.1,w.2,0],![0,0,0,1],?_⟩
    intro x hx
    change x∈T at hx
    have hh: (x 1,x 2)=w := (mem_filter.mp (hT hx)).2
    have hx0:=hfix x (hTV hx)
    have hx1:x 1=w.1:=congrArg Prod.fst hh
    have hx2:x 2=w.2:=congrArg Prod.snd hh
    refine ⟨x 3,?_⟩
    funext i; fin_cases i <;> simp [hx0,hx1,hx2]
  rw [show V.card=∑ w:ZMod p×ZMod p,(V.filter fun x=>(x 1,x 2)=w).card from
    card_eq_sum_card_fiberwise (f:=fun x:Fin 4→ZMod p=>(x 1,x 2)) (t:=univ) (fun _ _=>mem_univ _)]
  calc
    _≤∑ _w:ZMod p×ZMod p,2 :=sum_le_sum (fun w _=>hf w)
    _=2*p^2:=by simp [Fintype.card_prod,ZMod.card,pow_two]; ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro h₁ h₂ ε he
  obtain ⟨C₁,hC₁⟩:=h₁ ε he
  obtain ⟨C₂,hC₂⟩:=h₂ ε he
  let D:=max C₁ C₂
  refine ⟨D+2,?_⟩
  intro p hp hp3 V hcap P Q hP hQ mdl hnquad hz hl
  let qCoeff (Q:MvPolynomial (Fin 3) (ZMod p)) (r:(ZMod p)) (b c:ℕ) : (ZMod p) :=
    ∑ m∈Q.support, if m 1=b ∧ m 2=c then Q.coeff m*r^(m 0) else 0

  have monomial_degree (Q:MvPolynomial (Fin 3) (ZMod p)) (hQ:Q.totalDegree≤3)
      (m:Fin 3→₀ℕ) (hm:m∈Q.support) : m 0+m 1+m 2≤3 := by
    have hh:=(MvPolynomial.le_totalDegree hm).trans hQ
    simpa [Finsupp.sum_fintype,Fin.sum_univ_three,add_assoc] using hh

  have qCoeff_top_constant (Q:MvPolynomial (Fin 3) (ZMod p)) (hQ:Q.totalDegree≤3)
      (r:(ZMod p)) (b c:ℕ) (hbc:b+c=3) :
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

  let top (Q:MvPolynomial (Fin 3) (ZMod p)) (u v:(ZMod p)) : (ZMod p) :=
    qCoeff Q 0 3 0*u^3+qCoeff Q 0 2 1*u^2*v+qCoeff Q 0 1 2*u*v^2+qCoeff Q 0 0 3*v^3

  have exact_expansion (Q:MvPolynomial (Fin 3) (ZMod p)) (hQ:Q.totalDegree≤3) (r u v:(ZMod p)) :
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

  have affine_expansion (P:MvPolynomial (Fin 2) (ZMod p)) (hP:P.totalDegree≤1) (u v:(ZMod p)) :
      eval ![u,v] P =
        eval ![0,0] P+(eval ![1,0] P-eval ![0,0] P)*u+
        (eval ![0,1] P-eval ![0,0] P)*v := by
    classical
    have ev (a b:(ZMod p)):eval ![a,b] P=∑ m∈P.support,P.coeff m*(a^(m 0)*b^(m 1)) := by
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

  have quadratic_rep_iff_top_zero (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p))
      (hP:P.totalDegree≤1) (hQ:Q.totalDegree≤3) (h2:(2:(ZMod p))≠0) (h3:(3:(ZMod p))≠0) :
      (∃ C:(ZMod p)→Fin 10→(ZMod p), ∀ r t u v,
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
      have hf : (6:(ZMod p))*(qCoeff Q 0 3 0*u^3+qCoeff Q 0 2 1*u^2*v+
        qCoeff Q 0 1 2*u*v^2+qCoeff Q 0 0 3*v^3)=0 := by
        linear_combination h3v-3*h2v+3*h1-h0
      have h6:(6:(ZMod p))≠0 := by simpa only [show (6:(ZMod p))=2*3 by norm_num] using mul_ne_zero h2 h3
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

  have affine_equiv_collinear (f : (Fin 4→(ZMod p)) ≃ (Fin 4→(ZMod p))) (D : (Fin 4→(ZMod p))→(Fin 4→(ZMod p)))
      (hl : ∀ x v (t : (ZMod p)), f (x+t • v)=f x+t • D v)
      (S : Set (Fin 4→(ZMod p))) (hS : Collinear (ZMod p) S) : Collinear (ZMod p) (f '' S) := by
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

  have affine_equiv_cap (f : (Fin 4→(ZMod p)) ≃ (Fin 4→(ZMod p))) (D : (Fin 4→(ZMod p))→(Fin 4→(ZMod p)))
      (hl : ∀ x v (t : (ZMod p)), f.symm (x+t • v)=f.symm x+t • D v)
      (B : Finset (Fin 4→(ZMod p))) (cap : (∀ S⊆B,S.card=3 → ¬ Collinear (ZMod p) (S : Set (Fin 4→(ZMod p))))) :
      (∀ S⊆B.map f.toEmbedding,S.card=3 → ¬ Collinear (ZMod p) (S : Set (Fin 4→(ZMod p)))) := by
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
    have h := affine_equiv_collinear f.symm D hl (S : Set (Fin 4→(ZMod p))) hcol
    simpa [T] using h


  have degree_bind_le {σ τ:Type} [Fintype σ]
      (f:σ→MvPolynomial τ (ZMod p)) (hf:∀ i,(f i).totalDegree≤1)
      (Q:MvPolynomial σ (ZMod p)) : (bind₁ f Q).totalDegree≤Q.totalDegree := by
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

  have eval_bind {σ τ:Type} (f:σ→MvPolynomial τ (ZMod p))
      (Q:MvPolynomial σ (ZMod p)) (y:τ→(ZMod p)) : eval y (bind₁ f Q)=eval (fun i=>eval y (f i)) Q := by
    change aeval y (bind₁ f Q)=aeval (fun i=>aeval y (f i)) Q
    rw [aeval_bind₁]

  let subP (a b c d:(ZMod p)) (P:MvPolynomial (Fin 2) (ZMod p)) : MvPolynomial (Fin 2) (ZMod p) :=
    bind₁ ![C a*X 0+C c*X 1,C b*X 0+C d*X 1] P

  let subQ (a b c d:(ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)) : MvPolynomial (Fin 3) (ZMod p) :=
    bind₁ ![X 0,C a*X 1+C c*X 2,C b*X 1+C d*X 2] Q

  have deg_lin (a c:(ZMod p)) (i j:Fin 3) :
      (C a*X i+C c*X j : MvPolynomial (Fin 3) (ZMod p)).totalDegree≤1 := by
    apply (totalDegree_add _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)

  have subP_degree (a b c d:(ZMod p)) (P:MvPolynomial (Fin 2) (ZMod p)) :
      (subP a b c d P).totalDegree≤P.totalDegree := by
    unfold subP
    apply degree_bind_le
    intro i
    fin_cases i <;> change (_ + _ : MvPolynomial (Fin 2) (ZMod p)).totalDegree≤1 <;>
      apply (totalDegree_add _ _).trans <;> apply max_le <;>
        exact (totalDegree_mul _ _).trans (by simp)

  have subQ_degree (a b c d:(ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)) :
      (subQ a b c d Q).totalDegree≤Q.totalDegree := by
    unfold subQ
    apply degree_bind_le
    intro i
    fin_cases i
    · simp
    · exact deg_lin _ _ _ _
    · exact deg_lin _ _ _ _

  have subP_eval (a b c d u v:(ZMod p)) (P:MvPolynomial (Fin 2) (ZMod p)) :
      eval ![u,v] (subP a b c d P)=eval ![a*u+c*v,b*u+d*v] P := by
    unfold subP
    rw [eval_bind]
    congr 2
    funext i; fin_cases i <;> simp

  have subQ_eval (a b c d r u v:(ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)) :
      eval ![r,u,v] (subQ a b c d Q)=eval ![r,a*u+c*v,b*u+d*v] Q := by
    unfold subQ
    rw [eval_bind]
    congr 2
    funext i; fin_cases i <;> simp

  have extension_basis (a b:(ZMod p)) (h:a≠0∨b≠0) : ∃ c d:(ZMod p),a*d-b*c≠0 := by
    by_cases ha:a=0
    · exact ⟨1,0,by simpa [ha] using h.resolve_left (by simp [ha])⟩
    · exact ⟨0,1,by simpa using ha⟩

  let uvMap (a b c d:(ZMod p)) (x:Fin 4→(ZMod p)) : Fin 4→(ZMod p) :=
    ![x 0,x 1,a*x 2+c*x 3,b*x 2+d*x 3]

  let uvInv (a b c d:(ZMod p)) (x:Fin 4→(ZMod p)) : Fin 4→(ZMod p) :=
    ![x 0,x 1,(d*x 2-c*x 3)/(a*d-b*c),(-b*x 2+a*x 3)/(a*d-b*c)]

  let uvEquiv (a b c d:(ZMod p)) (h:a*d-b*c≠0) : (Fin 4→(ZMod p)) ≃ (Fin 4→(ZMod p)) := {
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

    }

  have uvMap_line (a b c d:(ZMod p)) (x v:Fin 4→(ZMod p)) (s:(ZMod p)) :
      uvMap a b c d (x+s•v)=uvMap a b c d x+s•uvMap a b c d v := by
    funext i; fin_cases i <;> simp [uvMap,Pi.add_apply,Pi.smul_apply] <;> ring

  have uvInv_line (a b c d:(ZMod p)) (x v:Fin 4→(ZMod p)) (s:(ZMod p)) :
      uvInv a b c d (x+s•v)=uvInv a b c d x+s•uvInv a b c d v := by
    funext i; fin_cases i <;> simp [uvInv,Pi.add_apply,Pi.smul_apply] <;> ring

  have uvMap_zero (a b c d:(ZMod p)) : uvMap a b c d (0:Fin 4→(ZMod p))=0 := by
    funext i;fin_cases i <;> simp [uvMap]

  have uvInv_zero (a b c d:(ZMod p)) : uvInv a b c d (0:Fin 4→(ZMod p))=0 := by
    funext i;fin_cases i <;> simp [uvInv]

  let model (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p))
      (x:Fin 4→(ZMod p)) : (ZMod p) :=
    x 0*(x 1)^2+x 1*eval ![x 2,x 3] P+eval ![x 0,x 2,x 3] Q

  have model_sub (a b c d:(ZMod p)) (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p))
      (x:Fin 4→(ZMod p)) :
      model (subP a b c d P) (subQ a b c d Q) x=model P Q (uvMap a b c d x) := by
    unfold model
    rw [subP_eval,subQ_eval]
    simp [uvMap]

  have cap_sub (a b c d:(ZMod p)) (h:a*d-b*c≠0)
      (V:Finset (Fin 4→(ZMod p)))
      (cap:∀ T⊆V,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→(ZMod p)))) :
      ∀ T⊆V.map (uvEquiv a b c d h).symm.toEmbedding,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→(ZMod p))) := by
    apply affine_equiv_cap (uvEquiv a b c d h).symm
      (uvMap a b c d) _ V cap
    intro x v s
    exact uvMap_line a b c d x v s

  have zero_and_noline_sub (a b c d:(ZMod p)) (h:a*d-b*c≠0)
      (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)) (V:Finset (Fin 4→(ZMod p)))
      (hzero:∀ x∈V, model P Q x=0)
      (hnoline:∀ x∈V,∀ v:Fin 4→(ZMod p),v≠0→∃ s:(ZMod p),model P Q (x+s•v)≠0) :
      (∀ x∈V.map (uvEquiv a b c d h).symm.toEmbedding, model (subP a b c d P) (subQ a b c d Q) x=0) ∧
      (∀ x∈V.map (uvEquiv a b c d h).symm.toEmbedding,∀ v:Fin 4→(ZMod p),v≠0→∃ s:(ZMod p),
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


  have third_diff (Q:MvPolynomial (Fin 3) (ZMod p)) (hQ:Q.totalDegree≤3)
      (r u v a b:(ZMod p)) :
      eval ![r,u+3*a,v+3*b] Q-3*eval ![r,u+2*a,v+2*b] Q+
        3*eval ![r,u+a,v+b] Q-eval ![r,u,v] Q=6*top Q a b := by
    rw [exact_expansion Q hQ,exact_expansion Q hQ,exact_expansion Q hQ,exact_expansion Q hQ]
    unfold top
    ring

  have top_sub (Q:MvPolynomial (Fin 3) (ZMod p)) (hQ:Q.totalDegree≤3)
      (a b c d u v:(ZMod p)) (h6:(6:(ZMod p))≠0) :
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

  have top_degreeOf (Q:MvPolynomial (Fin 3) (ZMod p)) (hQ:Q.totalDegree≤3)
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

  have fixed_r_rootless_noline
      (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p))
      (hP:P.totalDegree≤1) (hQ:Q.totalDegree≤3) (h2:(2:(ZMod p))≠0) (h6:(6:(ZMod p))≠0)
      (hroot:∀ a b:(ZMod p),a≠0∨b≠0→top Q a b≠0)
      (x v:Fin 4→(ZMod p)) (hr:x 0≠0) (hv:v≠0) (hvr:v 0=0) :
      ∃ s:(ZMod p),model P Q (x+s•v)≠0 := by
    classical
    by_contra! h
    have ev(s:(ZMod p)):x 0*(x 1+s*v 1)^2+(x 1+s*v 1)*eval ![x 2+s*v 2,x 3+s*v 3] P+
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
    · push Not at hdir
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


  have top_sub_nonzero (Q:MvPolynomial (Fin 3) (ZMod p)) (hQ:Q.totalDegree≤3)
      (a b c d:(ZMod p)) (hd:a*d-b*c≠0) (h6:(6:(ZMod p))≠0)
      (hn:¬∀ u v,top Q u v=0) : ¬∀ u v,top (subQ a b c d Q) u v=0 := by
    intro hz
    apply hn
    intro u v
    let x:Fin 4→(ZMod p):=![0,0,u,v]
    let y:Fin 4→(ZMod p):=(uvEquiv a b c d hd).symm x
    have he:uvMap a b c d y=x := (uvEquiv a b c d hd).apply_symm_apply x
    have h₁:a*y 2+c*y 3=u := congrFun he 2
    have h₂:b*y 2+d*y 3=v := congrFun he 3
    have ht:=top_sub Q hQ a b c d (y 2) (y 3) h6
    rw [hz,h₁,h₂] at ht
    exact ht.symm

  have rootless_iff_third_diff (Q:MvPolynomial (Fin 3) (ZMod p)) (hQ:Q.totalDegree≤3) (h6:(6:(ZMod p))≠0) :
      (∀ a b:(ZMod p),a≠0∨b≠0→top Q a b≠0) ↔
      ∀ a b:(ZMod p),a≠0∨b≠0→
        eval ![0,3*a,3*b] Q-3*eval ![0,2*a,2*b] Q+
          3*eval ![0,a,b] Q-eval ![0,0,0] Q≠0 := by
    have h (a b:(ZMod p)):eval ![0,3*a,3*b] Q-3*eval ![0,2*a,2*b] Q+3*eval ![0,a,b] Q-eval ![0,0,0] Q = 6*top Q a b := by
      simpa only [zero_add] using third_diff Q hQ 0 0 0 a b
    constructor
    · intro hroot a b hab
      rw [h]
      exact mul_ne_zero h6 (hroot a b hab)
    · intro hroot a b hab
      have hc:=hroot a b hab
      rw [h] at hc
      exact fun he=>hc (by rw [he,mul_zero])

  have h2:(2:ZMod p)≠0 := by
    intro h
    have hh : ((2:ℕ):ZMod p)=0:=by exact_mod_cast h
    have hp' := (ZMod.natCast_eq_zero_iff 2 p).1 hh
    have hle:=Nat.le_of_dvd (by decide : 0<2) hp'; omega
  have h3:(3:ZMod p)≠0 := by
    intro h
    have hh : ((3:ℕ):ZMod p)=0:=by exact_mod_cast h
    have hp' := (ZMod.natCast_eq_zero_iff 3 p).1 hh
    have hle:=Nat.le_of_dvd (by decide : 0<3) hp'; omega
  have h6:(6:ZMod p)≠0:=by rw [show (6:ZMod p)=2*3 by ring]; exact mul_ne_zero h2 h3
  have htop:¬∀ u v,top Q u v=0:=fun h=>hnquad ((quadratic_rep_iff_top_zero P Q hP hQ h2 h3).2 h)
  have hne:0≤(p:ℝ)^(2+ε):=by positivity
  have hpow : (p:ℝ)^2≤(p:ℝ)^(2+ε) := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le) (by norm_num; linarith)
  by_cases hr:∃ a b:ZMod p,(a≠0∨b≠0) ∧ top Q a b=0
  · obtain ⟨a,b,hab,hrt⟩:=hr
    obtain ⟨c,d,hd⟩:=extension_basis a b hab
    let P':=subP a b c d P
    let Q':=subQ a b c d Q
    let e:=uvEquiv a b c d hd
    let W:=V.map e.symm.toEmbedding
    have hP':P'.totalDegree≤1:=(subP_degree a b c d P).trans hP
    have hQ':Q'.totalDegree≤3:=(subQ_degree a b c d Q).trans hQ
    have hroot:top Q' 1 0=0 := by
      change top (subQ a b c d Q) 1 0=0
      rw [top_sub Q hQ a b c d 1 0 h6]
      simpa using hrt
    have hqu:Q'.degreeOf 1≤2:=top_degreeOf Q' hQ' hroot
    have htop':¬∀ u v,top Q' u v=0:=top_sub_nonzero Q hQ a b c d hd h6 htop
    have hnquad':¬∃ C:ZMod p→Fin 10→ZMod p,∀ r t u v,
      r*t^2+t*eval ![u,v] P'+eval ![r,u,v] Q' =
        C r 0*t^2+C r 1*u^2+C r 2*v^2+2*C r 3*t*u+2*C r 4*t*v+2*C r 5*u*v+
          2*C r 6*t+2*C r 7*u+2*C r 8*v+C r 9 := fun h=>htop' ((quadratic_rep_iff_top_zero P' Q' hP' hQ' h2 h3).1 h)
    have hWcap:Green68.MeetsLinesInAtMost 2 W:=cap_sub a b c d hd V hcap
    have hW:=zero_and_noline_sub a b c d hd P Q V hz hl
    have hb:=hC₁ p hp3 W hWcap P' Q' hP' hQ' hqu hnquad' hW.1 hW.2
    have hcard:W.card=V.card:=card_map _
    rw [hcard] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by dsimp [D]; have h:=le_max_left C₁ C₂; linarith) hne)
  · have hroot:∀ a b:ZMod p,a≠0∨b≠0→top Q a b≠0:=by
      intro a b hab hzero
      exact hr ⟨a,b,hab,hzero⟩
    let W:=V.filter fun y=>y 0≠0
    let U:=V.filter fun y=>y 0=0
    have hWV:W⊆V:=filter_subset _ _
    have hUV:U⊆V:=filter_subset _ _
    have hUc:U.card≤2*p^2:=slice_zero_bound p U (fun T hT=>hcap T (hT.trans hUV)) (fun y hy=>(mem_filter.mp hy).2)
    have hpart:U.card+W.card=V.card:=card_filter_add_card_filter_not (s:=V) (p:=fun y=>y 0=0)
    have hcard:V.card≤W.card+2*p^2:=by omega
    have hb:=hC₂ p hp3 W (fun T hT=>hcap T (hT.trans hWV)) P Q hP hQ
      ((rootless_iff_third_diff Q hQ h6).1 hroot)
      (fun y hy=>⟨(mem_filter.mp hy).2,hz y (hWV hy)⟩)
      (fun y hy v hv=>hl y (hWV hy) v (fun he=>hv (congrFun he 0)))
    calc
      (V.card:ℝ)≤(W.card:ℝ)+2*(p:ℝ)^2:=by exact_mod_cast hcard
      _ ≤ D*(p:ℝ)^(2+ε)+2*(p:ℝ)^(2+ε):=
        add_le_add (hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hne))
          (mul_le_mul_of_nonneg_left hpow (by norm_num))
      _ = _ := by ring

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
