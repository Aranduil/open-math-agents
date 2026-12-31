import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-! Credit @eetswa7 (AI-assisted). Root-aligned binary slices have determinant r*(A*r+B*v+C)-b². Unless all coefficients vanish, discard at most 7p² cap points on singular or zero-level exceptional fibres; if all vanish the model is affine in u, and its coefficient must be nonzero at every line-free zero. -/
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
      (∀ y∈V,
        let a:=y 0
        let b:=(eval ![1,0] P-eval ![0,0] P)/2
        let c:=(eval ![a,1,y 3] Q+eval ![a,-1,y 3] Q-2*eval ![a,0,y 3] Q)/2
        let d:=eval ![0,y 3] P/2
        let e:=(eval ![a,1,y 3] Q-eval ![a,-1,y 3] Q)/4
        let f:=eval ![a,0,y 3] Q
        a≠0 ∧ a*c-b^2≠0 ∧ (a*c-b^2)*f-(c*d^2-2*b*d*e+a*e^2)≠0) →
      (V.card:ℝ)≤C₀*(p:ℝ)^(2+ε)

def H2 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C₀:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ (V:Finset (Fin 4→ZMod p)),Green68.MeetsLinesInAtMost 2 V →
    ∀ (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)),
      P.totalDegree≤1 → Q.totalDegree≤3 → Q.degreeOf 1≤2 →
      let model := fun (y:Fin 4→ZMod p)=>y 0*(y 1)^2+y 1*eval ![y 2,y 3] P+eval ![y 0,y 2,y 3] Q
      (¬∃ C:ZMod p→Fin 10→ZMod p,∀ r t u v, model ![r,t,u,v]=((C r) 0)*(t)^2+((C r) 1)*(u)^2+((C r) 2)*(v)^2+2*((C r) 3)*(t)*(u)+2*((C r) 4)*(t)*(v)+2*((C r) 5)*(u)*(v)+2*((C r) 6)*(t)+2*((C r) 7)*(u)+2*((C r) 8)*(v)+((C r) 9)) →
      (∀ r t u v,model ![r,t,u,v]=(eval ![r,1,v] Q-eval ![r,0,v] Q)*u+model ![r,t,0,v]) →
      (∀ y∈V,model y=0 ∧ eval ![y 0,1,y 3] Q-eval ![y 0,0,y 3] Q≠0) →
      (V.card:ℝ)≤C₀*(p:ℝ)^(2+ε)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4000 in
theorem main : H1→H2→OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h₁ h₂ ε he
  obtain ⟨C₁,hC₁⟩:=h₁ ε he
  obtain ⟨C₂,hC₂⟩:=h₂ ε he
  let D:=max C₁ C₂
  refine ⟨D+7,?_⟩
  intro p hp hp3 V hcap P Q hP hQ hu mdl hnquad hz hl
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


  have qCoeff_quad_affine (Q:MvPolynomial (Fin 3) (ZMod p)) (hQ:Q.totalDegree≤3) (r:(ZMod p)) :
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

  have no_u_cubic (Q:MvPolynomial (Fin 3) (ZMod p)) (hd:Q.degreeOf 1≤2) :
      qCoeff Q 0 3 0=0 := by
    classical
    unfold qCoeff
    apply sum_eq_zero
    intro m hm
    have hh: m 1≤2:=(degreeOf_le_iff.mp hd) m hm
    have h:m 1≠3:=by omega
    simp [h]

  let evenU (Q:MvPolynomial (Fin 3) (ZMod p)) (r v:(ZMod p)):(ZMod p) :=
    (eval ![r,1,v] Q+eval ![r,-1,v] Q-2*eval ![r,0,v] Q)/2

  have evenU_pencil (Q:MvPolynomial (Fin 3) (ZMod p)) (hQ:Q.totalDegree≤3) (r v:(ZMod p)) (h2:(2:(ZMod p))≠0) :
      evenU Q r v=(qCoeff Q 1 2 0-qCoeff Q 0 2 0)*r+qCoeff Q 0 2 1*v+qCoeff Q 0 2 0 := by
    unfold evenU
    rw [exact_expansion Q hQ,exact_expansion Q hQ,exact_expansion Q hQ,qCoeff_quad_affine Q hQ]
    unfold top
    field_simp [h2]
    ring

  have affine_in_u (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p))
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


  have two_coord_bound (S:Finset (Fin 4→(ZMod p)))
      (cap:∀ T⊆S,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→(ZMod p)))) (r v:(ZMod p))
      (hfix:∀ x∈S,x 0=r∧x 3=v) : S.card≤2*Fintype.card (ZMod p) := by
    classical
    have hf(t:(ZMod p)):(S.filter fun x=>x 1=t).card≤2 := by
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
    rw [show S.card=∑ t:(ZMod p),(S.filter fun x=>x 1=t).card from
      card_eq_sum_card_fiberwise (f:=fun x:Fin 4→(ZMod p)=>x 1) (t:=univ) (fun _ _=>mem_univ _)]
    calc
      _≤∑ _t:(ZMod p),2:=sum_le_sum (fun t _=>hf t)
      _=2*Fintype.card (ZMod p):=by simp [mul_comm]

  have one_coord_bound (S:Finset (Fin 4→(ZMod p)))
      (cap:∀ T⊆S,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→(ZMod p)))) (r:(ZMod p))
      (hfix:∀ x∈S,x 0=r) : S.card≤2*(Fintype.card (ZMod p))^2 := by
    classical
    have hf(w:(ZMod p)×(ZMod p)):(S.filter fun x=>(x 1,x 2)=w).card≤2 := by
      by_contra! hn
      obtain ⟨T,hT,ht⟩:=exists_subset_card_eq (by omega : 3≤(S.filter fun x=>(x 1,x 2)=w).card)
      have hTS:T⊆S:=hT.trans (filter_subset _ _)
      apply cap T hTS ht
      refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨![r,w.1,w.2,0],![0,0,0,1],?_⟩
      intro x hx
      change x∈T at hx
      have hh: (x 1,x 2)=w := (mem_filter.mp (hT hx)).2
      have hx0:=hfix x (hTS hx)
      have hx1:x 1=w.1:=congrArg Prod.fst hh
      have hx2:x 2=w.2:=congrArg Prod.snd hh
      refine ⟨x 3,?_⟩
      funext i;fin_cases i <;> simp [hx0,hx1,hx2]
    rw [show S.card=∑ w:(ZMod p)×(ZMod p),(S.filter fun x=>(x 1,x 2)=w).card from
      card_eq_sum_card_fiberwise (f:=fun x:Fin 4→(ZMod p)=>(x 1,x 2)) (t:=univ) (fun _ _=>mem_univ _)]
    calc
      _≤∑ _w:(ZMod p)×(ZMod p),2 :=sum_le_sum (fun w _=>hf w)
      _=2*(Fintype.card (ZMod p))^2:=by simp [Fintype.card_prod,pow_two]; ring

  let det (A B C b r v:(ZMod p)):(ZMod p) := r*(A*r+B*v+C)-b^2

  have determinant_dichotomy (A B C b:ZMod p)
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

  let model (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p))
      (x:Fin 4→(ZMod p)) : (ZMod p) :=
    x 0*(x 1)^2+x 1*eval ![x 2,x 3] P+eval ![x 0,x 2,x 3] Q


  let binary (a b c d e f t u:(ZMod p)) : (ZMod p) :=
    a*t^2+2*b*t*u+c*u^2+2*d*t+2*e*u+f

  let border (a b c d e f:(ZMod p)) : (ZMod p) :=
    (a*c-b^2)*f-(c*d^2-2*b*d*e+a*e^2)

  have center_identity (a b c d e f t u:(ZMod p)) (hdet:a*c-b^2≠0) :
      let t0:=(b*e-c*d)/(a*c-b^2)
      let u0:=(b*d-a*e)/(a*c-b^2)
      binary a b c d e f t u =
        a*(t-t0)^2+2*b*(t-t0)*(u-u0)+c*(u-u0)^2+
          border a b c d e f/(a*c-b^2) := by
    dsimp [binary,border]
    field_simp [hdet]
    ring

  have zero_level_point (a b c d e f t u:(ZMod p)) (hdet:a*c-b^2≠0)
      (hborder:border a b c d e f=0) (hz:binary a b c d e f t u=0)
      (hl:∀ dt du:(ZMod p),dt≠0∨du≠0→∃ s:(ZMod p),binary a b c d e f (t+s*dt) (u+s*du)≠0) :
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

  let bCoef (P:MvPolynomial (Fin 2) (ZMod p)) : (ZMod p) := (eval ![1,0] P-eval ![0,0] P)/2
  let dCoef (P:MvPolynomial (Fin 2) (ZMod p)) (v:(ZMod p)) : (ZMod p) := eval ![0,v] P/2
  let eCoef (Q:MvPolynomial (Fin 3) (ZMod p)) (r v:(ZMod p)) : (ZMod p) :=
    (eval ![r,1,v] Q-eval ![r,-1,v] Q)/4
  let fCoef (Q:MvPolynomial (Fin 3) (ZMod p)) (r v:(ZMod p)) : (ZMod p) := eval ![r,0,v] Q

  let evalBorder (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)) (r v:(ZMod p)) : (ZMod p) :=
    border r (bCoef P) (evenU Q r v) (dCoef P v) (eCoef Q r v) (fCoef Q r v)

  have binary_expand (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p))
      (hP:P.totalDegree≤1) (hQ:Q.totalDegree≤3) (hu:Q.degreeOf 1≤2) (h2:(2:(ZMod p))≠0)
      (r t u v:(ZMod p)) :
      r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        binary r (bCoef P) (evenU Q r v) (dCoef P v) (eCoef Q r v) (fCoef Q r v) t u := by
    unfold binary bCoef evenU dCoef eCoef fCoef
    rw [affine_expansion P hP u v,affine_expansion P hP 0 v]
    rw [exact_expansion Q hQ r u v,exact_expansion Q hQ r 1 v,
        exact_expansion Q hQ r (-1) v,exact_expansion Q hQ r 0 v]
    simp only [top,no_u_cubic Q hu]
    have h4:(4:(ZMod p))≠0:=by rw [show (4:(ZMod p))=2*2 by ring]; exact mul_ne_zero h2 h2
    field_simp [h2,h4]
    ring

  have zero_level_loss (P:MvPolynomial (Fin 2) (ZMod p))
      (Q:MvPolynomial (Fin 3) (ZMod p))
      (hP:P.totalDegree≤1) (hQ:Q.totalDegree≤3) (hu:Q.degreeOf 1≤2) (h2:(2:ZMod p)≠0)
      (V:Finset (Fin 4→ZMod p)) (hz:∀ y∈V,model P Q y=0)
      (hl:∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,model P Q (y+s•v)≠0)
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
  have h2:(2:ZMod p)≠0:=by
    intro h
    have hh:((2:ℕ):ZMod p)=0:=by exact_mod_cast h
    have hp':=(ZMod.natCast_eq_zero_iff 2 p).1 hh
    have hle:=Nat.le_of_dvd (by decide : 0<2) hp'; omega
  let A:=qCoeff Q 1 2 0-qCoeff Q 0 2 0
  let B:=qCoeff Q 0 2 1
  let C:=qCoeff Q 0 2 0
  let b:=(eval ![1,0] P-eval ![0,0] P)/2
  have hne:0≤(p:ℝ)^(2+ε):=by positivity
  have hpow : (p:ℝ)^2≤(p:ℝ)^(2+ε) := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le) (by norm_num; linarith)
  rcases determinant_dichotomy A B C b V hcap with ⟨hA,hB,hC,hb⟩|⟨W,hWV,hcard,hdet⟩
  · have hP0:eval ![1,0] P-eval ![0,0] P=0:=(div_eq_zero_iff.mp hb).resolve_right h2
    have hlin:∀ r t u v,mdl ![r,t,u,v]=(eval ![r,1,v] Q-eval ![r,0,v] Q)*u+mdl ![r,t,0,v]:=affine_in_u P Q hP hQ hu hA hB hC hP0
    have hden:∀ y∈V,eval ![y 0,1,y 3] Q-eval ![y 0,0,y 3] Q≠0 := by
      intro y hy hzero
      let v:Fin 4→ZMod p:=![0,0,1,0]
      have hv:v≠0:=by intro h; have hh:(1:ZMod p)=0:=congrFun h 2; exact one_ne_zero hh
      obtain ⟨s,hs⟩:=hl y hy v hv
      apply hs
      have hyvec:(![y 0,y 1,y 2,y 3]:Fin 4→ZMod p)=y:=by funext i;fin_cases i <;> rfl
      have he:y+s•v=(![y 0,y 1,y 2+s,y 3]:Fin 4→ZMod p):=by funext i;fin_cases i <;> simp [v,Pi.add_apply,Pi.smul_apply]
      have hzero':mdl ![y 0,y 1,0,y 3]=0:=by
        have hh:=hz y hy
        rw [←hyvec,hlin,hzero,zero_mul,zero_add] at hh
        exact hh
      rw [he,hlin,hzero,zero_mul,zero_add,hzero']
    have hh:=hC₂ p hp3 V hcap P Q hP hQ hu hnquad hlin (fun y hy=>⟨hz y hy,hden y hy⟩)
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [D]; have h:=le_max_right C₁ C₂; linarith) hne)
  · have hhdet:∀ y∈W,y 0≠0 ∧ y 0*((eval ![y 0,1,y 3] Q+eval ![y 0,-1,y 3] Q-2*eval ![y 0,0,y 3] Q)/2)-((eval ![1,0] P-eval ![0,0] P)/2)^2≠0 := by
      intro y hy
      have ⟨hr,hd⟩:=hdet y hy
      refine ⟨hr,?_⟩
      change y 0*evenU Q (y 0) (y 3)-b^2≠0
      rw [evenU_pencil Q hQ _ _ h2]
      exact hd
    let U:=W.filter fun y=>evalBorder P Q (y 0) (y 3)=0
    let W':=W.filter fun y=>evalBorder P Q (y 0) (y 3)≠0
    have hUW:U⊆W:=filter_subset _ _
    have hW'W:W'⊆W:=filter_subset _ _
    have hUcard:U.card≤p^2:=zero_level_loss P Q hP hQ hu h2 W
      (fun y hy=>hz y (hWV hy)) (fun y hy=>hl y (hWV hy)) (fun y hy=>(hhdet y hy).2)
    have hpart:U.card+W'.card=W.card:=card_filter_add_card_filter_not (s:=W) (p:=fun y=>evalBorder P Q (y 0) (y 3)=0)
    have hcard':V.card≤W'.card+7*p^2:=by omega
    have hW'V:=hW'W.trans hWV
    have hrestr:∀ y∈W',y 0≠0∧y 0*evenU Q (y 0) (y 3)-(bCoef P)^2≠0∧evalBorder P Q (y 0) (y 3)≠0 :=
      fun y hy=>⟨(hhdet y (hW'W hy)).1,(hhdet y (hW'W hy)).2,(mem_filter.mp hy).2⟩
    have hh:=hC₁ p hp3 W' (fun T hT=>hcap T (hT.trans hW'V)) P Q hP hQ hu hnquad
      (fun y hy=>hz y (hW'V hy)) (fun y hy=>hl y (hW'V hy)) hrestr
    calc
      (V.card:ℝ)≤(W'.card:ℝ)+7*(p:ℝ)^2:=by exact_mod_cast hcard'
      _≤D*(p:ℝ)^(2+ε)+7*(p:ℝ)^(2+ε):=
        add_le_add (hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hne))
          (mul_le_mul_of_nonneg_left hpow (by norm_num))
      _=_:=by ring
end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
