import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-! Credit @eetswa7 (AI-assisted). The genuinely cubic fixed-t residual
has a nonzero ternary cubic top. A root in the plane r=0 allows a binary
rotation eliminating u³. A root with nonzero r can instead be aligned
with r by an invertible shear, eliminating r³. In the remaining anisotropic
case every fixed-t nonconstant line is automatically impossible. -/
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
open Finset MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C₀:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ (V:Finset (Fin 4→ZMod p)),Green68.MeetsLinesInAtMost 2 V →
    ∀ a b c d:ZMod p,a*d-b*c≠0 →
    ∀ (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)),
      P.totalDegree=2 → Q.totalDegree≤3 → Q.degreeOf 1≤2 →
      let model := fun (y:Fin 4→ZMod p)=>y 0*(y 1)^2+y 1*eval ![a*y 2+c*y 3,b*y 2+d*y 3] P+eval ![y 0,y 2,y 3] Q
      (∃ r u v:ZMod p,eval ![3*r,3*u,3*v] Q-3*eval ![2*r,2*u,2*v] Q+
        3*eval ![r,u,v] Q-eval ![0,0,0] Q≠0) →
      (∀ y∈V,model y=0) →
      (∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,model (y+s•v)≠0) →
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
      (V.card:ℝ)≤C₀*(p:ℝ)^(2+ε)

def H3 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C₀:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ (V:Finset (Fin 4→ZMod p)),Green68.MeetsLinesInAtMost 2 V →
    ∀ (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)),
      P.totalDegree=2 → Q.totalDegree≤3 →
      let model := fun (y:Fin 4→ZMod p)=>y 0*(y 1)^2+y 1*eval ![y 2,y 3] P+eval ![y 0,y 2,y 3] Q
      (∀ r u v:ZMod p,r≠0∨u≠0∨v≠0→eval ![3*r,3*u,3*v] Q-3*eval ![2*r,2*u,2*v] Q+
        3*eval ![r,u,v] Q-eval ![0,0,0] Q≠0) →
      (∀ y∈V,model y=0) →
      (∀ y∈V,∀ v:Fin 4→ZMod p,v 1≠0→∃ s:ZMod p,model (y+s•v)≠0) →
      (V.card:ℝ)≤C₀*(p:ℝ)^(2+ε)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem main : H1→H2→H3→
    OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  classical
  intro h₁ h₂ h₃ ε he
  obtain ⟨C₁,hC₁⟩:=h₁ ε he
  obtain ⟨C₂,hC₂⟩:=h₂ ε he
  obtain ⟨C₃,hC₃⟩:=h₃ ε he
  let D:=max C₁ (max C₂ C₃)
  refine ⟨D,?_⟩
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


  have third_diff (Q:MvPolynomial (Fin 3) (ZMod p)) (hQ:Q.totalDegree≤3)
      (r u v a b:(ZMod p)) :
      eval ![r,u+3*a,v+3*b] Q-3*eval ![r,u+2*a,v+2*b] Q+
        3*eval ![r,u+a,v+b] Q-eval ![r,u,v] Q=6*top Q a b := by
    rw [exact_expansion Q hQ,exact_expansion Q hQ,exact_expansion Q hQ,exact_expansion Q hQ]
    unfold top
    ring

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


  let diff (Q:MvPolynomial (Fin 3) (ZMod p)) (r u v a b c:(ZMod p)) : (ZMod p) :=
    eval ![r+3*a,u+3*b,v+3*c] Q-3*eval ![r+2*a,u+2*b,v+2*c] Q+
      3*eval ![r+a,u+b,v+c] Q-eval ![r,u,v] Q

  have third_diff_top (Q:MvPolynomial (Fin 3) (ZMod p)) (hQ:Q.totalDegree≤3) (r u v a b c:(ZMod p)) :
      diff Q r u v a b c=6*eval ![a,b,c] (homogeneousComponent 3 Q) := by
    classical
    have ev (x y z:(ZMod p)) : eval ![x,y,z] Q=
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
    have hd:=monomial_degree Q hQ m hm
    have hdeg:m.degree=m 0+m 1+m 2 := by
      change m.sum (fun _ e=>e)=_
      rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_three]
    rw [hdeg]
    have h0:m 0≤3:=by omega
    have h1:m 1≤3:=by omega
    have h2:m 2≤3:=by omega
    interval_cases e0:m 0 <;> interval_cases e1:m 1 <;> interval_cases e2:m 2
    all_goals first | omega | (norm_num <;> ring)

  have diff_independent (Q:MvPolynomial (Fin 3) (ZMod p)) (hQ:Q.totalDegree≤3) (r u v a b c:(ZMod p)) :
      diff Q r u v a b c=diff Q 0 0 0 a b c := by
    rw [third_diff_top Q hQ,third_diff_top Q hQ]

  have degreeOf_u_from_diff (Q:MvPolynomial (Fin 3) (ZMod p)) (hQ:Q.totalDegree≤3)
      (h6:(6:(ZMod p))≠0) (h:diff Q 0 0 0 0 1 0=0) : Q.degreeOf 1≤2 := by
    have hh:=third_diff Q hQ 0 0 0 1 0
    have he:6*top Q 1 0=0 := by
      calc
        _ = diff Q 0 0 0 0 1 0 := by simpa [diff] using hh.symm
        _ = 0 := h
    exact top_degreeOf Q hQ ((mul_eq_zero.mp he).resolve_left h6)

  have degreeOf_r_from_diff (Q:MvPolynomial (Fin 3) (ZMod p)) (hQ:Q.totalDegree≤3)
      (h6:(6:(ZMod p))≠0) (h:diff Q 0 0 0 1 0 0=0) : Q.degreeOf 0≤2 := by
    classical
    let e:Fin 3≃Fin 3:=Equiv.swap 0 1
    let Q':=rename e Q
    have hQ':Q'.totalDegree≤3:=(totalDegree_rename_le e Q).trans hQ
    have ev (r u v:(ZMod p)):eval ![r,u,v] Q'=eval ![u,r,v] Q := by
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

  let coef3 (Q:MvPolynomial (Fin 3) (ZMod p)) (a b c:ℕ) : (ZMod p) :=
    ∑ m∈Q.support,if m 0=a ∧ m 1=b ∧ m 2=c then Q.coeff m else 0

  have quadratic_eval (Q:MvPolynomial (Fin 3) (ZMod p)) (hQ:Q.totalDegree≤2) (x y z:(ZMod p)) :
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

  have fixed_t_quadric (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p))
      (hP:P.totalDegree≤2) (hQ:Q.totalDegree≤2) (h2:(2:(ZMod p))≠0) :
      ∃ C':(ZMod p)→Fin 10→(ZMod p),∀ t r u v,
        r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q=
          C' t 0*r^2+C' t 1*u^2+C' t 2*v^2+2*C' t 3*r*u+2*C' t 4*r*v+2*C' t 5*u*v+
            2*C' t 6*r+2*C' t 7*u+2*C' t 8*v+C' t 9 := by
    let R:=fun t:(ZMod p)=>C (t^2)*X 0+C t*rename (fun i:Fin 2=>i.succ) P+Q
    have hd(t:(ZMod p)):(R t).totalDegree≤2 := by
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
      have he':(![r,u,v] : Fin 3→(ZMod p)) ∘ (fun i:Fin 2=>i.succ)=![u,v] := by
        funext i;fin_cases i <;> rfl
      rw [he']
      ring
    rw [←he,quadratic_eval _ (hd t)]
    dsimp
    field_simp [h2]
    ring

  have degree_le_two_of_diff_zero (hp:3<p)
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

  have nonquadric_diff_nonzero (hp:3<p) (h2:(2:ZMod p)≠0) (h6:(6:ZMod p)≠0)
      (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p))
      (hP:P.totalDegree≤2) (hQ:Q.totalDegree≤3)
      (hn:¬∃ C':ZMod p→Fin 10→ZMod p,∀ t r u v,
        r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q=
          C' t 0*r^2+C' t 1*u^2+C' t 2*v^2+2*C' t 3*r*u+2*C' t 4*r*v+2*C' t 5*u*v+
            2*C' t 6*r+2*C' t 7*u+2*C' t 8*v+C' t 9) :
      ∃ r u v,diff Q 0 0 0 r u v≠0 := by
    by_contra! h
    exact hn (fixed_t_quadric P Q hP (degree_le_two_of_diff_zero hp Q hQ h6 h) h2)


  let subR (a b c:(ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)) : MvPolynomial (Fin 3) (ZMod p) :=
    bind₁ ![C a*X 0,C b*X 0+X 1,C c*X 0+X 2] Q

  have subR_degree (a b c:(ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)) :
      (subR a b c Q).totalDegree≤Q.totalDegree := by
    unfold subR
    apply degree_bind_le
    intro i
    fin_cases i
    · exact (totalDegree_mul _ _).trans (by simp)
    · apply (totalDegree_add _ _).trans
      exact max_le ((totalDegree_mul _ _).trans (by simp)) (by simp)
    · apply (totalDegree_add _ _).trans
      exact max_le ((totalDegree_mul _ _).trans (by simp)) (by simp)

  have subR_eval (a b c r u v:(ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)) :
      eval ![r,u,v] (subR a b c Q)=eval ![a*r,b*r+u,c*r+v] Q := by
    unfold subR
    rw [eval_bind]
    congr 2
    funext i;fin_cases i <;> simp

  have diff_subQ (a b c d r u v:(ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)) :
      diff (subQ a b c d Q) 0 0 0 r u v=diff Q 0 0 0 r (a*u+c*v) (b*u+d*v) := by
    simp only [diff,zero_add,subQ_eval,mul_zero,add_zero]
    rw [show a*(3*u)+c*(3*v)=3*(a*u+c*v) by ring,
        show b*(3*u)+d*(3*v)=3*(b*u+d*v) by ring,
        show a*(2*u)+c*(2*v)=2*(a*u+c*v) by ring,
        show b*(2*u)+d*(2*v)=2*(b*u+d*v) by ring]

  have diff_subR (a b c r u v:(ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)) :
      diff (subR a b c Q) 0 0 0 r u v=diff Q 0 0 0 (a*r) (b*r+u) (c*r+v) := by
    simp only [diff,zero_add,subR_eval,mul_zero,add_zero]
    rw [show a*(3*r)=3*(a*r) by ring,
        show b*(3*r)+3*u=3*(b*r+u) by ring,
        show c*(3*r)+3*v=3*(c*r+v) by ring,
        show a*(2*r)=2*(a*r) by ring,
        show b*(2*r)+2*u=2*(b*r+u) by ring,
        show c*(2*r)+2*v=2*(c*r+v) by ring]

  let rMap (a b c:(ZMod p)) (x:Fin 4→(ZMod p)) : Fin 4→(ZMod p) :=
    ![a*x 0,x 1,b*x 0+x 2,c*x 0+x 3]

  let rInv (a b c:(ZMod p)) (x:Fin 4→(ZMod p)) : Fin 4→(ZMod p) :=
    ![x 0/a,x 1,x 2-b*(x 0/a),x 3-c*(x 0/a)]

  let rEquiv (a b c:(ZMod p)) (h:a≠0) : (Fin 4→(ZMod p)) ≃ (Fin 4→(ZMod p)) := {
    toFun:=rMap a b c
    invFun:=rInv a b c
    left_inv:=by
      intro x;funext i;fin_cases i <;> simp [rMap,rInv,h]
    right_inv:=by
      intro x;funext i;fin_cases i <;> simp [rMap,rInv,h]
      rw [mul_comm,div_mul_cancel₀ _ h]

    }

  have rMap_line (a b c:(ZMod p)) (x v:Fin 4→(ZMod p)) (s:(ZMod p)):
      rMap a b c (x+s•v)=rMap a b c x+s•rMap a b c v := by
    funext i;fin_cases i <;> simp [rMap,Pi.add_apply,Pi.smul_apply] <;> ring

  have rMap_zero (a b c:(ZMod p)):rMap a b c (0:Fin 4→(ZMod p))=0 := by
    funext i;fin_cases i <;> simp [rMap]

  have generic_transport (e:(Fin 4→(ZMod p))≃(Fin 4→(ZMod p)))
      (f g:(Fin 4→(ZMod p))→(ZMod p)) (hfg:∀ x,g x=f (e x))
      (hline:∀ x v (s:(ZMod p)),e (x+s•v)=e x+s•e v) (h0:e 0=0)
      (V:Finset (Fin 4→(ZMod p))) (cap:∀ T⊆V,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→(ZMod p))))
      (hz:∀ x∈V,f x=0) (hl:∀ x∈V,∀ v:Fin 4→(ZMod p),v≠0→∃ s:(ZMod p),f (x+s•v)≠0) :
      let W:=V.map e.symm.toEmbedding
      (∀ T⊆W,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→(ZMod p)))) ∧
      (∀ x∈W,g x=0) ∧ (∀ x∈W,∀ v:Fin 4→(ZMod p),v≠0→∃ s:(ZMod p),g (x+s•v)≠0) := by
    classical
    dsimp only
    refine ⟨affine_equiv_cap e.symm e hline V cap,?_,?_⟩
    · intro x hx
      obtain ⟨y,hy,he⟩:=mem_map.mp hx
      have hey:e x=y:=by rw [←he]; exact e.apply_symm_apply y
      rw [hfg,hey]; exact hz y hy
    · intro x hx v hv
      obtain ⟨y,hy,he⟩:=mem_map.mp hx
      have hey:e x=y:=by rw [←he]; exact e.apply_symm_apply y
      have hnv:e v≠0:=fun h=>hv (e.injective (h.trans h0.symm))
      obtain ⟨s,hs⟩:=hl y hy (e v) hnv
      refine ⟨s,?_⟩
      rw [hfg,hline,hey]; exact hs

  have subQ_diff_nonzero (Q:MvPolynomial (Fin 3) (ZMod p)) (a b c d:(ZMod p)) (hd:a*d-b*c≠0)
      (hn:∃ r u v,diff Q 0 0 0 r u v≠0) :
      ∃ r u v,diff (subQ a b c d Q) 0 0 0 r u v≠0 := by
    obtain ⟨r,u,v,hn⟩:=hn
    let x:Fin 4→(ZMod p):=![r,0,u,v]
    let y:Fin 4→(ZMod p):=(uvEquiv a b c d hd).symm x
    have he:uvMap a b c d y=x := (uvEquiv a b c d hd).apply_symm_apply x
    have hr:y 0=r:=congrFun he 0
    have hu:a*y 2+c*y 3=u:=congrFun he 2
    have hv:b*y 2+d*y 3=v:=congrFun he 3
    exact ⟨y 0,y 2,y 3,by rw [diff_subQ,hr,hu,hv]; exact hn⟩

  have subR_diff_nonzero (Q:MvPolynomial (Fin 3) (ZMod p)) (a b c:(ZMod p)) (ha:a≠0)
      (hn:∃ r u v,diff Q 0 0 0 r u v≠0) :
      ∃ r u v,diff (subR a b c Q) 0 0 0 r u v≠0 := by
    obtain ⟨r,u,v,hn⟩:=hn
    let x:Fin 4→(ZMod p):=![r,0,u,v]
    let y:Fin 4→(ZMod p):=(rEquiv a b c ha).symm x
    have he:rMap a b c y=x := (rEquiv a b c ha).apply_symm_apply x
    have hr:a*y 0=r:=congrFun he 0
    have hu:b*y 0+y 2=u:=congrFun he 2
    have hv:c*y 0+y 3=v:=congrFun he 3
    exact ⟨y 0,y 2,y 3,by rw [diff_subR,hr,hu,hv]; exact hn⟩

  have h2:(2:ZMod p)≠0:=by
    intro h
    have hh : ((2:ℕ):ZMod p)=0:=by exact_mod_cast h
    have hp' := (ZMod.natCast_eq_zero_iff 2 p).1 hh
    have hle:=Nat.le_of_dvd (by decide : 0<2) hp'; omega
  have h3:(3:ZMod p)≠0:=by
    intro h
    have hh : ((3:ℕ):ZMod p)=0:=by exact_mod_cast h
    have hp' := (ZMod.natCast_eq_zero_iff 3 p).1 hh
    have hle:=Nat.le_of_dvd (by decide : 0<3) hp'; omega
  have h6:(6:ZMod p)≠0:=by rw [show (6:ZMod p)=2*3 by ring]; exact mul_ne_zero h2 h3
  have hn:=nonquadric_diff_nonzero hp3 h2 h6 P Q hP.le hQ hnquad
  have hne:0≤(p:ℝ)^(2+ε):=by positivity
  by_cases hroot:∃ r u v:ZMod p,(r≠0∨u≠0∨v≠0) ∧ diff Q 0 0 0 r u v=0
  · obtain ⟨a,b,c,habc,hroot⟩:=hroot
    by_cases ha:a=0
    · subst a
      have hbc:b≠0∨c≠0:=habc.resolve_left (by simp)
      obtain ⟨d,f,hdf⟩:=extension_basis b c hbc
      let Q':=subQ b c d f Q
      let e:=uvEquiv b c d f hdf
      let W:=V.map e.symm.toEmbedding
      let g:=fun (y:Fin 4→ZMod p)=>y 0*(y 1)^2+y 1*eval ![b*y 2+d*y 3,c*y 2+f*y 3] P+eval ![y 0,y 2,y 3] Q'
      have hQ':Q'.totalDegree≤3:=(subQ_degree b c d f Q).trans hQ
      have hdroot:diff Q' 0 0 0 0 1 0=0:=by
        change diff (subQ b c d f Q) 0 0 0 0 1 0=0
        rw [diff_subQ]
        simpa using hroot
      have hdegree:Q'.degreeOf 1≤2:=degreeOf_u_from_diff Q' hQ' h6 hdroot
      have hn':∃ r u v,diff Q' 0 0 0 r u v≠0:=subQ_diff_nonzero Q b c d f hdf hn
      have hfg:∀ x,g x=mdl (e x) := by
        intro x
        dsimp [g,mdl,e,uvEquiv,uvMap,Q']
        rw [subQ_eval]
      have hW:=generic_transport e mdl g hfg (uvMap_line b c d f) (uvMap_zero b c d f) V hcap hz hl
      have hb:=hC₁ p hp3 W hW.1 b c d f hdf P Q' hP hQ' hdegree
        (by simpa [diff] using hn') hW.2.1 hW.2.2
      have hcard:W.card=V.card:=card_map _
      rw [hcard] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hne)
    · let Q':=subR a b c Q
      let e:=rEquiv a b c ha
      let W:=V.map e.symm.toEmbedding
      let g:=fun (y:Fin 4→ZMod p)=>a*y 0*(y 1)^2+y 1*eval ![b*y 0+y 2,c*y 0+y 3] P+eval ![y 0,y 2,y 3] Q'
      have hQ':Q'.totalDegree≤3:=(subR_degree a b c Q).trans hQ
      have hdroot:diff Q' 0 0 0 1 0 0=0:=by
        change diff (subR a b c Q) 0 0 0 1 0 0=0
        rw [diff_subR]
        simpa using hroot
      have hdegree:Q'.degreeOf 0≤2:=degreeOf_r_from_diff Q' hQ' h6 hdroot
      have hn':∃ r u v,diff Q' 0 0 0 r u v≠0:=subR_diff_nonzero Q a b c ha hn
      have hfg:∀ x,g x=mdl (e x) := by
        intro x
        dsimp [g,mdl,e,rEquiv,rMap,Q']
        rw [subR_eval]
      have hW:=generic_transport e mdl g hfg (rMap_line a b c) (rMap_zero a b c) V hcap hz hl
      have hb:=hC₂ p hp3 W hW.1 a b c ha P Q' hP hQ' hdegree
        (by simpa [diff] using hn') hW.2.1 hW.2.2
      have hcard:W.card=V.card:=card_map _
      rw [hcard] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right ((le_max_left C₂ C₃).trans (le_max_right _ _)) hne)
  · have hnr:∀ r u v:ZMod p,r≠0∨u≠0∨v≠0→diff Q 0 0 0 r u v≠0:=by
      intro r u v huv hh
      exact hroot ⟨r,u,v,huv,hh⟩
    have hb:=hC₃ p hp3 V hcap P Q hP hQ (by simpa [diff] using hnr) hz
      (fun y hy v hv=>hl y hy v (fun he=>hv (congrFun he 1)))
    exact hb.trans (mul_le_mul_of_nonneg_right ((le_max_right C₂ C₃).trans (le_max_right _ _)) hne)
end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
