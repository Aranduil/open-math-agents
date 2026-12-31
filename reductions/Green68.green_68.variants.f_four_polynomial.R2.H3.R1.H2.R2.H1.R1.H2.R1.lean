import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H1_R1
import Mathlib

/-! Credit @eetswa7 with OpenAI Dot agents. Projective normal forms for irreducible quadratic denominators. -/
/-!
Credit @eetswa7 (AI-assisted). Elementary norm surjectivity reused from
Green68NormAveragingBase. This proves exact affine norm-factorization of
quadratic radii, enabling a substantive ruled conic-bundle subcase.
-/
namespace Green68IrredQuadCanonicalNorm
open Finset
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
lemma square_image_large :
    Fintype.card K < 2*((univ : Finset K).image (fun x=>x^2)).card := by
  classical
  let S := (univ : Finset K).image (fun x=>x^2)
  have hzero : (0:K)∈S := by
    exact mem_image.mpr ⟨0, mem_univ _, by simp⟩
  have hsum : Fintype.card K = ∑ y∈S,((univ : Finset K).filter fun x=>x^2=y).card := by
    have h := card_eq_sum_card_fiberwise (f:=fun x : K=>x^2)
      (s:=(univ : Finset K)) (t:=S) (fun x hx => mem_image.mpr ⟨x,hx,rfl⟩)
    simpa using h
  have hf (y : K) (hy : y∈S) : ((univ : Finset K).filter fun x=>x^2=y).card  ≤  2 := by
    obtain ⟨z,hz,h⟩ := mem_image.mp hy
    have hsub : ((univ : Finset K).filter fun x=>x^2=y) ⊆ {z,-z} := by
      intro w hw
      have hw' := (mem_filter.mp hw).2
      have he : (w-z)*(w+z)=0 := by linear_combination hw'-h
      rcases mul_eq_zero.mp he with e|e
      · simp [sub_eq_zero.mp e]
      · have e' : w= -z := by linear_combination e
        simp [e']
    exact (card_le_card hsub).trans Finset.card_le_two
  have hf0 : ((univ : Finset K).filter fun x=>x^2=(0:K)).card = 1 := by
    have he : ((univ : Finset K).filter fun x=>x^2=(0:K)) = {0} := by
      ext x; simp
    rw [he]; simp
  have hsum' : ∑ y∈S,((univ : Finset K).filter fun x=>x^2=y).card  ≤  2*(S.card-1)+1 := by
    rw [← sum_erase_add _ _ hzero,hf0]
    have h' : ∑ y∈S.erase 0,((univ : Finset K).filter fun x=>x^2=y).card  ≤  ∑ _y∈S.erase 0,2 :=
      sum_le_sum (fun y hy=>hf y (mem_erase.mp hy).2)
    simp [card_erase_of_mem hzero] at h'
    omega
  rw [hsum]
  change (∑ y∈S,((univ : Finset K).filter fun x=>x^2=y).card) < 2*S.card
  have hpos : 0 < S.card := card_pos.mpr ⟨0,hzero⟩
  omega

lemma norm_exists (d r : K) (hd : d≠0) : ∃ x y : K, x^2-d*y^2=r := by
  classical
  let S := (univ : Finset K).image (fun x=>x^2)
  let T := S.image (fun y=>r+d*y)
  have hT : T.card=S.card := card_image_of_injective _ (fun x y h=>mul_left_cancel₀ hd (add_left_cancel h))
  have hI : (S∩T).Nonempty := by
    by_contra! h
    have he : (S∩T).card=0 := by rw [h]; simp
    have hU : (S∪T).card  ≤  Fintype.card K := card_le_univ _
    have hc := card_union_add_card_inter S T
    have hlarge := square_image_large (K:=K)
    change Fintype.card K < 2*S.card at hlarge
    omega
  obtain ⟨w,hw⟩ := hI
  obtain ⟨x,hx,hxw⟩ := mem_image.mp (mem_inter.mp hw).1
  obtain ⟨v,hv,hvw⟩ := mem_image.mp (mem_inter.mp hw).2
  obtain ⟨y,hy,hyv⟩ := mem_image.mp hv
  refine ⟨x,y,?_⟩
  rw [hxw,hyv,←hvw]
  ring


end Green68IrredQuadCanonicalNorm


/-! Credit @eetswa7 with OpenAI Dot agents: projective quadratic normal-form helpers. -/

namespace Green68IrredQuadHyperbolic
open scoped Classical
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def diag (a b c d:K) (v:Fin 4→K):K :=
  a*v 0^2+b*v 1^2+c*v 2^2+d*v 3^2

private def hyp (a d:K) (v:Fin 4→K):K :=
  v 0*v 1+a*v 2^2+d*v 3^2

private def U (b c y:K) (v:Fin 4→K):K :=
  v 0-v 1/(4*c)+(b*y/c)*v 2

private def V (b c y:K) (v:Fin 4→K):K :=
  (v 1-2*b*y*v 2)/(2*c)

private def transform (b c x y:K) (v:Fin 4→K):Fin 4→K :=
  ![x*U b c y v,y*U b c y v+v 2,U b c y v+V b c y v,v 3]

theorem transform_linear (b c x y:K) (v w:Fin 4→K) (s:K):
    transform b c x y (v+s•w)=transform b c x y v+s•transform b c x y w := by
  ext i
  fin_cases i <;> simp [transform,U,V,Pi.add_apply,Pi.smul_apply] <;> ring

theorem transform_injective (b c x y:K) (h2:(2:K)≠0) (hc:c≠0) (hx:x≠0) :
    Function.Injective (transform b c x y) := by
  intro v w h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2' := congrFun h 2
  have h3 := congrFun h 3
  simp only [transform, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_succ] at h0 h1 h2' h3
  have hu : U b c y v=U b c y w := mul_left_cancel₀ hx h0
  have hw : v 2=w 2 := by linear_combination h1-y*hu
  have hv : V b c y v=V b c y w := by linear_combination h2'-hu
  have h1' : v 1=w 1 := by
    unfold V at hv
    field_simp [h2,hc] at hv
    linear_combination hv+2*b*y*hw
  have h0' : v 0=w 0 := by
    unfold U at hu
    rw [h1',hw] at hu
    linear_combination hu
  ext i
  fin_cases i
  · exact h0'
  · exact h1'
  · exact hw
  · exact h3

theorem transform_identity (a b c d x y:K) (h2:(2:K)≠0) (hc:c≠0)
    (hq:a*x^2+b*y^2+c=0) (v:Fin 4→K):
    diag a b c d (transform b c x y v)=hyp (b+b^2*y^2/c) d v := by
  have h4:(4:K)≠0:=by rw [show (4:K)=2*2 by ring]; exact mul_ne_zero h2 h2
  change a*(x*U b c y v)^2+b*(y*U b c y v+v 2)^2+c*(U b c y v+V b c y v)^2+d*(v 3)^2 = v 0*v 1+(b+b^2*y^2/c)*(v 2)^2+d*(v 3)^2
  calc
    _ = (a*x^2+b*y^2+c)*(U b c y v)^2 +
        U b c y v*(2*b*y*v 2+2*c*V b c y v) +
        b*(v 2)^2+c*(V b c y v)^2+d*(v 3)^2 := by ring
    _ = _ := by rw [hq]; unfold U V; field_simp [h2,h4,hc]; ring

theorem isotropic_three (a b c:K) (ha:a≠0) (hb:b≠0) (hc:c≠0) :
    ∃ x y:K,a*x^2+b*y^2+c=0 ∧ (x≠0∨y≠0) := by
  obtain ⟨x,y,hxy⟩:=Green68IrredQuadCanonicalNorm.norm_exists (-b/a) (-c/a)
    (div_ne_zero (neg_ne_zero.mpr hb) ha)
  have h : a*x^2+b*y^2+c=0 := by field_simp [ha] at hxy; linear_combination hxy
  refine ⟨x,y,h,?_⟩
  by_contra! hn
  apply hc
  simpa [hn.1,hn.2] using h

theorem diagonal_hyperbolic (a b c d:K) (h2:(2:K)≠0)
    (ha:a≠0) (hb:b≠0) (hc:c≠0):
    ∃ (f:(Fin 4→K)→(Fin 4→K)) (e:K), Function.Bijective f ∧
      (∀ v w (s:K), f (v+s•w)=f v+s•f w) ∧
      (∀ v,diag a b c d (f v)=hyp e d v) := by
  obtain ⟨x,y,hxy,hne⟩:=isotropic_three a b c ha hb hc
  by_cases hx:x≠0
  · exact ⟨transform b c x y,b+b^2*y^2/c,
      Finite.injective_iff_bijective.mp (transform_injective b c x y h2 hc hx),
      transform_linear b c x y,transform_identity a b c d x y h2 hc hxy⟩
  · have hy:y≠0:=hne.resolve_left hx
    let S:(Fin 4→K)→(Fin 4→K):=fun v=>![v 1,v 0,v 2,v 3]
    have hS:Function.Injective S:=by
      intro v w h
      have h0:=congrFun h 0
      have h1:=congrFun h 1
      have h2:=congrFun h 2
      have h3:=congrFun h 3
      ext i;fin_cases i <;> simp_all [S]
    have hlin (v w:Fin 4→K) (s:K):S (v+s•w)=S v+s•S w:=by
      ext i;fin_cases i <;> simp [S,Pi.add_apply,Pi.smul_apply]
    have hsw (v:Fin 4→K):diag a b c d (S v)=diag b a c d v:=by simp [diag,S]; ring
    refine ⟨S ∘ transform a c y x,a+a^2*x^2/c,
      Finite.injective_iff_bijective.mp (hS.comp (transform_injective a c y x h2 hc hy)),?_,?_⟩
    · intro v w s
      simp only [Function.comp_apply,transform_linear,hlin]
    · intro v
      simp only [Function.comp_apply,hsw]
      apply transform_identity
      · exact h2
      · exact hc
      · linear_combination hxy
end Green68IrredQuadHyperbolic

namespace Green68GeneralBaseChart
open Finset
variable {K:Type*} [Field K]
private abbrev V (K:Type*) := Fin 4→K

private def hom (x:V K):V K:=Fin.cons 1 (Fin.tail x)
private def homDir (x:V K):V K:=Fin.cons 0 (Fin.tail x)
private def den (F:V K≃ₗ[K] V K) (x:V K):K:=F (hom x) 0
private def denDir (F:V K≃ₗ[K] V K) (x:V K):K:=F (homDir x) 0
private def num (F:V K≃ₗ[K] V K) (x:V K):V K:=Fin.cons (x 0) (Fin.tail (F (hom x)))
private def numDir (F:V K≃ₗ[K] V K) (x:V K):V K:=Fin.cons (x 0) (Fin.tail (F (homDir x)))
private def chart (F:V K≃ₗ[K] V K) (x:V K):V K:=(den F x)⁻¹ • num F x

theorem hom_aff (a v:V K) (s:K):hom (a+s•v)=hom a+s•homDir v:=by
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [hom,homDir]
  · simp [hom,homDir,Fin.tail]

theorem den_aff (F:V K≃ₗ[K] V K) (a v:V K) (s:K):
    den F (a+s•v)=den F a+s*denDir F v:=by
  simp [den,denDir,hom_aff,map_add,map_smul]

theorem num_aff (F:V K≃ₗ[K] V K) (a v:V K) (s:K):
    num F (a+s•v)=num F a+s•numDir F v:=by
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [num,numDir]
  · simp [num,numDir,Fin.tail,hom_aff,map_add,map_smul]

theorem hom_chart (F:V K≃ₗ[K] V K) (x:V K) (hx:den F x≠0):
    hom (chart F x)=(den F x)⁻¹ • F (hom x):=by
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [hom,den] at *
    exact (inv_mul_cancel₀ hx).symm
  · simp [hom,chart,num,Fin.tail]

theorem inverse_den (F:V K≃ₗ[K] V K) (x:V K) (hx:den F x≠0):
    den F.symm (chart F x)=(den F x)⁻¹:=by
  unfold den
  rw [hom_chart F x hx,map_smul,LinearEquiv.symm_apply_apply]
  simp [hom,den]

theorem inverse_chart (F:V K≃ₗ[K] V K) (x:V K) (hx:den F x≠0):
    chart F.symm (chart F x)=x:=by
  change (den F.symm (chart F x))⁻¹ • num F.symm (chart F x)=x
  rw [inverse_den F x hx,inv_inv]
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [num,chart,hx]
  · change den F x * F.symm (hom (chart F x)) j.succ = x j.succ
    rw [hom_chart F x hx,map_smul,LinearEquiv.symm_apply_apply]
    simp only [Pi.smul_apply,smul_eq_mul,hom,Fin.cons_succ,Fin.tail]
    rw [←mul_assoc,mul_inv_cancel₀ hx,one_mul]

theorem chart_line (F:V K≃ₗ[K] V K) (a v:V K) (s:K)
    (ha:den F a≠0) (hs:den F (a+s•v)≠0):
    chart F (a+s•v)=chart F a+(s/den F (a+s•v))•
      (numDir F v-(denDir F v/den F a)•num F a):=by
  have he:=den_aff F a v s
  ext i
  simp only [chart,num_aff,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [ha,hs]
  linear_combination (num F a i)*(-he)

theorem chart_collinear (F:V K≃ₗ[K] V K) (S:Set (V K))
    (hS:∀ x∈S,den F x≠0) (hc:Collinear K S):Collinear K (chart F '' S):=by
  rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simpa using hc
  · rw [collinear_iff_of_mem ha] at hc
    obtain ⟨v,hv⟩:=hc
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr
      ⟨chart F a,numDir F v-(denDir F v/den F a)•num F a,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩:=hy
    obtain ⟨s,hs⟩:=hv x hx
    change x=s•v+a at hs
    have hs':x=a+s•v:=by simpa [add_comm] using hs
    refine ⟨s/den F x,?_⟩
    change chart F x=(s/den F x)•_+chart F a
    rw [hs',chart_line F a v s (hS a ha) (hs' ▸ hS x hx),add_comm]

theorem chart_cap [DecidableEq K] (F:V K≃ₗ[K] V K) (B:Finset (V K))
    (cap:∀ S⊆B,S.card=3→¬Collinear K (S:Set (V K)))
    (hB:∀ x∈B,den F x≠0):
    (B.image (chart F)).card=B.card ∧
      (∀ S⊆B.image (chart F),S.card=3→¬ Collinear K (S:Set (V K))) := by
  classical
  have hinj (x y:V K) (hx:den F x≠0) (hy:den F y≠0) (h:chart F x=chart F y):x=y:=by
    rw [←inverse_chart F x hx,←inverse_chart F y hy,h]
  refine ⟨card_image_of_injOn (fun x hx y hy h=>hinj x y (hB x hx) (hB y hy) h),?_⟩
  intro S hS hcard hcol
  have hs (y:V K) (hy:y∈S):den F.symm y≠0:=by
    obtain ⟨x,hx,rfl⟩:=mem_image.mp (hS hy)
    rw [inverse_den F x (hB x hx)]
    exact inv_ne_zero (hB x hx)
  let T:=S.image (chart F.symm)
  have hT:T⊆B:=by
    intro z hz
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hz
    obtain ⟨x,hx,rfl⟩:=mem_image.mp (hS hy)
    simpa [inverse_chart F x (hB x hx)] using hx
  have hTcard:T.card=3:=by
    rw [card_image_of_injOn (f:=chart F.symm)
      (fun x hx y hy h=>by
        rw [←inverse_chart F.symm x (hs x hx),←inverse_chart F.symm y (hs y hy),h])]
    exact hcard
  apply cap T hT hTcard
  rw [Finset.coe_image]
  exact chart_collinear F.symm (S:Set (V K)) (fun y hy=>hs y hy) hcol

open MvPolynomial

private noncomputable def coordPoly (F:V K≃ₗ[K] V K) (i:Fin 4):MvPolynomial (Fin 3) K :=
  C (F (Pi.single 0 1) i)+∑ j:Fin 3,C (F (Pi.single j.succ 1) i)*X j

theorem coordPoly_eval (F:V K≃ₗ[K] V K) (i:Fin 4) (u:Fin 3→K):
    eval u (coordPoly F i)=F (Fin.cons 1 u) i:=by
  classical
  have h: (Fin.cons 1 u : V K)=Pi.single 0 1+
      ∑ j:Fin 3,(u j)•(Pi.single j.succ 1:V K):=by
    ext k
    refine Fin.cases ?_ (fun l=>?_) k
    · simp
    · simp [Pi.single_apply]
  rw [h,map_add,map_sum]
  simp [coordPoly,Pi.smul_apply,mul_comm]

theorem coordPoly_degree (F:V K≃ₗ[K] V K) (i:Fin 4):
    (coordPoly F i).totalDegree≤1:=by
  unfold coordPoly
  apply (totalDegree_add _ _).trans
  apply max_le
  · simp
  · apply totalDegree_finsetSum_le
    intro j hj
    exact (totalDegree_mul _ _).trans (by simp)

private noncomputable def chartPoly (F:V K≃ₗ[K] V K) (P:MvPolynomial (Fin 3) K) (d:ℕ):
    MvPolynomial (Fin 3) K :=
  ∑ m∈P.support,C (P.coeff m)*(coordPoly F 0)^(d-m.degree)*
    ∏ j:Fin 3,(coordPoly F j.succ)^(m j)

theorem chartPoly_degree (F:V K≃ₗ[K] V K) (P:MvPolynomial (Fin 3) K) (d:ℕ)
    (hP:P.totalDegree≤d):(chartPoly F P d).totalDegree≤d:=by
  classical
  unfold chartPoly
  apply totalDegree_finsetSum_le
  intro m hm
  have hmd:m.degree≤d:=(le_totalDegree hm).trans hP
  apply (totalDegree_mul _ _).trans
  have h1 : (C (P.coeff m)*(coordPoly F 0)^(d-m.degree)).totalDegree≤d-m.degree:=by
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d-m.degree) (coordPoly_degree F 0))
  have h2 : (∏ j:Fin 3,(coordPoly F j.succ)^(m j)).totalDegree ≤ m.degree:=by
    apply (totalDegree_finsetProd _ _).trans
    rw [Finsupp.degree_eq_sum]
    apply sum_le_sum
    intro j hj
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m j) (coordPoly_degree F j.succ))
  omega

theorem chartPoly_eval_scaled (F:V K≃ₗ[K] V K) (P:MvPolynomial (Fin 3) K) (d:ℕ)
    (hP:P.totalDegree≤d) (x:V K) (hx:den F x≠0):
    (den F x)^d*eval (Fin.tail (chart F x)) (chartPoly F.symm P d)=eval (Fin.tail x) P:=by
  classical
  let h:=den F x
  have h0:h≠0:=hx
  have hcoord (i:Fin 4):eval (Fin.tail (chart F x)) (coordPoly F.symm i)=h⁻¹*hom x i:=by
    rw [coordPoly_eval]
    change F.symm (hom (chart F x)) i=_
    rw [hom_chart F x hx,map_smul,LinearEquiv.symm_apply_apply]
    rfl
  unfold chartPoly
  rw [map_sum,Finset.mul_sum,eval_eq']
  apply sum_congr rfl
  intro m hm
  have hmd:m.degree≤d:=(le_totalDegree hm).trans hP
  have hmdeg:m.degree=m 0+m 1+m 2:=by simp [Finsupp.degree_eq_sum,Fin.sum_univ_three]
  simp only [map_mul,eval_C,map_pow,map_prod,hcoord,hom,Fin.cons_zero,Fin.cons_succ,mul_one]
  simp only [Fin.prod_univ_three,Fin.tail,mul_pow,inv_pow]
  simp only [show (0:Fin 3).succ=(1:Fin 4) by decide,show (1:Fin 3).succ=(2:Fin 4) by decide,show (2:Fin 3).succ=(3:Fin 4) by decide]
  have hp:h^(d-m.degree)*h^(m 0)*h^(m 1)*h^(m 2)=h^d:=by
    simp only [←pow_add]
    congr 1
    omega
  field_simp [h0]
  linear_combination -(P.coeff m*x 1^(m 0)*x 2^(m 1)*x 3^(m 2))*hp


end Green68GeneralBaseChart

namespace Green68QuadraticHomEval
open Finset MvPolynomial
variable {K:Type*} [Field K]

theorem degree_two_product (n:Fin 4→ℕ) (hn:∑ i:Fin 4,n i=2):
    ∃ i j:Fin 4,∀ v:Fin 4→K,(∏ k:Fin 4,v k^(n k))=v i*v j:=by
  simp only [Fin.sum_univ_four] at hn
  have h0:n 0≤2:=by omega
  have h1:n 1≤2:=by omega
  have h2:n 2≤2:=by omega
  have h3:n 3≤2:=by omega
  interval_cases hn0:n 0 <;> interval_cases hn1:n 1 <;>
    interval_cases hn2:n 2 <;> interval_cases hn3:n 3 <;> try omega
  · exact ⟨3,3,fun v=>by simp [Fin.prod_univ_four,hn0,hn1,hn2,hn3,pow_two]⟩
  · exact ⟨2,3,fun v=>by simp [Fin.prod_univ_four,hn0,hn1,hn2,hn3,pow_two]⟩
  · exact ⟨2,2,fun v=>by simp [Fin.prod_univ_four,hn0,hn1,hn2,hn3,pow_two]⟩
  · exact ⟨1,3,fun v=>by simp [Fin.prod_univ_four,hn0,hn1,hn2,hn3,pow_two]⟩
  · exact ⟨1,2,fun v=>by simp [Fin.prod_univ_four,hn0,hn1,hn2,hn3,pow_two]⟩
  · exact ⟨1,1,fun v=>by simp [Fin.prod_univ_four,hn0,hn1,hn2,hn3,pow_two]⟩
  · exact ⟨0,3,fun v=>by simp [Fin.prod_univ_four,hn0,hn1,hn2,hn3,pow_two]⟩
  · exact ⟨0,2,fun v=>by simp [Fin.prod_univ_four,hn0,hn1,hn2,hn3,pow_two]⟩
  · exact ⟨0,1,fun v=>by simp [Fin.prod_univ_four,hn0,hn1,hn2,hn3,pow_two]⟩
  · exact ⟨0,0,fun v=>by simp [Fin.prod_univ_four,hn0,hn1,hn2,hn3,pow_two]⟩

private noncomputable def homEval (P:MvPolynomial (Fin 3) K) (d:ℕ) (v:Fin 4→K):K :=
  ∑ m∈P.support,P.coeff m*v 0^(d-m.degree)*∏ j:Fin 3,v j.succ^(m j)

theorem homEval_quad (P:MvPolynomial (Fin 3) K) (hP:P.totalDegree≤2):
    ∃ Q:QuadraticForm K (Fin 4→K),∀ v,Q v=homEval P 2 v:=by
  classical
  have hx (m:P.support) : ∃ i j:Fin 4,∀ v:Fin 4→K,
      v 0^(2-m.val.degree)*(∏ l:Fin 3,v l.succ^(m.val l))=v i*v j:=by
    let n:Fin 4→ℕ:=Fin.cons (2-m.val.degree) m.val
    have hm:m.val.degree≤2:=(le_totalDegree m.prop).trans hP
    have hh:∑ i:Fin 4,n i=2:=by
      rw [Fin.sum_univ_succ]
      change 2-m.val.degree+(∑ i:Fin 3,m.val i)=2
      rw [←Finsupp.degree_eq_sum]
      omega
    obtain ⟨i,j,hij⟩:=degree_two_product (K:=K) n hh
    refine ⟨i,j,fun v=>?_⟩
    simpa [Fin.prod_univ_succ,n] using hij v
  choose i j hij using hx
  let Q:QuadraticForm K (Fin 4→K):=∑ m∈P.support.attach,
    P.coeff m.val • QuadraticMap.linMulLin (LinearMap.proj (i m)) (LinearMap.proj (j m))
  refine ⟨Q,fun v=>?_⟩
  unfold homEval
  simp only [Q,QuadraticMap.sum_apply,QuadraticMap.smul_apply,QuadraticMap.linMulLin_apply,
    LinearMap.proj_apply,smul_eq_mul]
  simp_rw [← hij]
  simp only [mul_assoc]
  exact sum_attach _ (fun m=>P.coeff m*(v 0^(2-m.degree)*∏ l:Fin 3,v l.succ^(m l)))

theorem homEval_diagonal [Invertible (2:K)] (P:MvPolynomial (Fin 3) K) (hP:P.totalDegree≤2):
    ∃ (F:(Fin 4→K)≃ₗ[K](Fin 4→K)) (a:Fin 4→K),
      ∀ v,homEval P 2 (F v)=∑ i:Fin 4,a i*(v i)^2:=by
  obtain ⟨Q,hQ⟩:=homEval_quad P hP
  obtain ⟨w,⟨e⟩⟩:=QuadraticForm.equivalent_weightedSumSquares Q
  have hdim:Module.finrank K (Fin 4→K)=4:=by simp
  let E:Fin 4≃Fin (Module.finrank K (Fin 4→K)):=finCongr hdim.symm
  let L:(Fin 4→K)≃ₗ[K](Fin (Module.finrank K (Fin 4→K))→K):=
    LinearEquiv.funCongrLeft K K E.symm
  refine ⟨L.trans e.symm.toLinearEquiv,w∘E,fun v=>?_⟩
  rw [←hQ]
  have he := e.symm.map_app (L v)
  change Q (e.symm (L v))=_ at he ⊢
  rw [he,QuadraticMap.weightedSumSquares_apply]
  rw [←Equiv.sum_comp E]
  apply sum_congr rfl
  intro i hi
  simp [L,pow_two,mul_assoc]

end Green68QuadraticHomEval


namespace Green68IrredQuadClassify
open Finset MvPolynomial
open Green68QuadraticHomEval Green68GeneralBaseChart Green68IrredQuadHyperbolic
variable {K:Type*} [Field K]

theorem sorted_bool : ∀ b:Fin 4→Bool,∃ e:Equiv.Perm (Fin 4),
    ∀ i j:Fin 4,i≤j→b (e j)=true→b (e i)=true := by decide

theorem ordered_diagonal [Invertible (2:K)] (D:MvPolynomial (Fin 3) K) (hD:D.totalDegree≤2):
    ∃ (F:(Fin 4→K)≃ₗ[K](Fin 4→K)) (a:Fin 4→K),
      (∀ v,homEval D 2 (F v)=diag (a 0) (a 1) (a 2) (a 3) v) ∧
      (∀ i j:Fin 4,i≤j→a j≠0→a i≠0):=by
  classical
  obtain ⟨F,a,hF⟩:=homEval_diagonal D hD
  obtain ⟨e,he⟩:=sorted_bool (fun i=>decide (a i≠0))
  let L:(Fin 4→K)≃ₗ[K](Fin 4→K):=LinearEquiv.funCongrLeft K K e.symm
  refine ⟨L.trans F,a∘e,?_,?_⟩
  · intro v
    rw [LinearEquiv.trans_apply,hF,←Equiv.sum_comp e]
    simp [L,Green68IrredQuadHyperbolic.diag,Fin.sum_univ_four]
  · intro i j hij hj
    have := he i j hij (by simpa using hj)
    simpa using this

theorem homEval_dehom (P:MvPolynomial (Fin 3) K) (d:ℕ) (u:Fin 3→K):
    homEval P d (Fin.cons 1 u)=eval u P:=by
  rw [eval_eq']
  simp [homEval]

theorem chartPoly_eval (F:(Fin 4→K)≃ₗ[K](Fin 4→K)) (P:MvPolynomial (Fin 3) K)
    (d:ℕ) (u:Fin 3→K):
    eval u (chartPoly F P d)=homEval P d (F (Fin.cons 1 u)):=by
  classical
  simp [chartPoly,homEval,coordPoly_eval]

theorem poly_eq_of_eval (p:ℕ) [Fact p.Prime] (hp:3<p)
    (A B:MvPolynomial (Fin 3) (ZMod p)) (hA:A.totalDegree≤2) (hB:B.totalDegree≤2)
    (h:∀ u,eval u A=eval u B):A=B:=by
  classical
  by_contra hn
  let D:=A-B
  have hD:D≠0:=sub_ne_zero.mpr hn
  have hd:D.totalDegree≤2:=(totalDegree_sub _ _).trans (max_le hA hB)
  have hz:∀ u:Fin 3→ZMod p,eval u D=0:=by intro u; simp [D,h u]
  have hfilter:(univ.filter (fun u:Fin 3→ZMod p=>eval u D=0))=univ:=by ext u; simp [hz]
  have hs:=schwartz_zippel_totalDegree hD (univ:Finset (ZMod p))
  have hs' : (1:ℚ≥0) ≤ (D.totalDegree:ℚ≥0)/(p:ℚ≥0) := by
    have hp0:(p:ℚ≥0)≠0:=by exact_mod_cast (Fact.out:Nat.Prime p).ne_zero
    simpa [hfilter,ZMod.card,hp0] using hs
  have hp0:(0:ℚ≥0)<(p:ℚ≥0):=by exact_mod_cast (Fact.out:Nat.Prime p).pos
  have hh := (le_div_iff₀ hp0).mp hs'
  have hh' : p≤D.totalDegree:=by exact_mod_cast (show (p:ℚ≥0)≤D.totalDegree by simpa using hh)
  omega

theorem no_factor (D U V:MvPolynomial (Fin 3) K) (hD:D.totalDegree=2)
    (hirr:Irreducible D) (hU:U.totalDegree≤1) (hV:V.totalDegree≤1)
    (h:D=U*V):False:=by
  have hn:D≠0:=hirr.ne_zero
  rcases hirr.isUnit_or_isUnit h with hh|hh
  · have hu:U.totalDegree=0:=(isUnit_iff_totalDegree_of_isReduced.mp hh).2
    have hd: D.totalDegree≤U.totalDegree+V.totalDegree:=by rw [h]; exact totalDegree_mul _ _
    omega
  · have hv:V.totalDegree=0:=(isUnit_iff_totalDegree_of_isReduced.mp hh).2
    have hd: D.totalDegree≤U.totalDegree+V.totalDegree:=by rw [h]; exact totalDegree_mul _ _
    omega

theorem reject_factor_eval (p:ℕ) [Fact p.Prime] (hp:3<p)
    (D U V:MvPolynomial (Fin 3) (ZMod p)) (hD:D.totalDegree=2)
    (hirr:Irreducible D) (hU:U.totalDegree≤1) (hV:V.totalDegree≤1)
    (he:∀ u,eval u D=eval u U*eval u V):False:=by
  apply no_factor D U V hD hirr hU hV
  apply poly_eq_of_eval p hp D (U*V) hD.le ((totalDegree_mul _ _).trans (by omega))
  intro u
  rw [map_mul]
  exact he u

theorem mul_C_degree (a:K) (P:MvPolynomial (Fin 3) K) (hP:P.totalDegree≤1):
    (C a*P).totalDegree≤1:=(totalDegree_mul _ _).trans (by simpa using hP)

theorem form_eval (D:MvPolynomial (Fin 3) K) (F:(Fin 4→K)≃ₗ[K](Fin 4→K))
    (q:(Fin 4→K)→K) (h:∀ v,homEval D 2 (F v)=q v) (u:Fin 3→K):
    eval u D=q (F.symm (Fin.cons 1 u)):=by
  rw [←homEval_dehom D 2 u]
  simpa using h (F.symm (Fin.cons 1 u))

theorem normal_form (p:ℕ) [Fact p.Prime] (hp:3<p)
    (D:MvPolynomial (Fin 3) (ZMod p)) (hD:D.totalDegree=2) (hirr:Irreducible D):
    (∃ (F:(Fin 4→ZMod p)≃ₗ[ZMod p](Fin 4→ZMod p)) (a d:ZMod p),a≠0∧¬IsSquare d∧
      ∀ v,homEval D 2 (F v)=a*(v 1^2-d*v 0^2)) ∨
    (∃ (F:(Fin 4→ZMod p)≃ₗ[ZMod p](Fin 4→ZMod p)) (a b:ZMod p),(a≠0∨b≠0)∧
      ∀ v,homEval D 2 (F v)=v 0*v 1+a*v 2^2+b*v 3^2) := by
  classical
  have h2:(2:ZMod p)≠0:=by
    intro h
    have hd:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp (by exact h)
    have hle:=Nat.le_of_dvd (by decide : 0<2) hd
    omega
  letI : Invertible (2:ZMod p):=invertibleOfNonzero h2
  obtain ⟨F,a,hF,hs⟩:=ordered_diagonal D hD.le
  let P (i:Fin 4):MvPolynomial (Fin 3) (ZMod p):=coordPoly F.symm i
  have hP (i:Fin 4):(P i).totalDegree≤1:=coordPoly_degree _ _
  have he (u:Fin 3→ZMod p):eval u D=a 0*(eval u (P 0))^2+
      a 1*(eval u (P 1))^2+a 2*(eval u (P 2))^2+a 3*(eval u (P 3))^2:=by
    simpa [Green68IrredQuadHyperbolic.diag,P,coordPoly_eval] using
      form_eval D F (Green68IrredQuadHyperbolic.diag (a 0) (a 1) (a 2) (a 3)) hF u
  by_cases h1:a 1=0
  · have h2z:a 2=0:=by by_contra hn; exact (hs 1 2 (by decide) hn) h1
    have h3z:a 3=0:=by by_contra hn; exact (hs 1 3 (by decide) hn) h1
    exfalso
    apply reject_factor_eval p hp D (C (a 0)*P 0) (P 0) hD hirr (mul_C_degree _ _ (hP 0)) (hP 0)
    intro u
    rw [he,map_mul,eval_C,h1,h2z,h3z]
    ring
  have ha:a 0≠0:=hs 0 1 (by decide) h1
  by_cases htwo:a 2=0
  · have hthree:a 3=0:=by by_contra hn; exact (hs 2 3 (by decide) hn) htwo
    let d:ZMod p := -a 1/a 0
    have hd:¬IsSquare d := by
      rintro ⟨r,hr⟩
      have hr':a 0*r^2= -a 1:=by
        dsimp [d] at hr
        field_simp [ha] at hr
        linear_combination -hr
      let U:=C (a 0)*(P 0-C r*P 1)
      let V:=P 0+C r*P 1
      have hU:U.totalDegree≤1:=mul_C_degree _ _ ((totalDegree_sub _ _).trans (max_le (hP 0) (mul_C_degree _ _ (hP 1))))
      have hV:V.totalDegree≤1:=(totalDegree_add _ _).trans (max_le (hP 0) (mul_C_degree _ _ (hP 1)))
      apply reject_factor_eval p hp D U V hD hirr hU hV
      intro u
      rw [he,htwo,hthree]
      simp [U,V]
      linear_combination (eval u (P 1))^2*hr'
    let L:(Fin 4→ZMod p)≃ₗ[ZMod p](Fin 4→ZMod p):=
      LinearEquiv.funCongrLeft _ _ (Equiv.swap 0 1)
    left
    refine ⟨L.trans F,a 0,d,ha,hd,?_⟩
    intro v
    rw [LinearEquiv.trans_apply,hF]
    simp [Green68IrredQuadHyperbolic.diag,L,htwo,hthree,d]
    field_simp [ha] <;> ring
  · right
    obtain ⟨f,e,hf,hlin,hq⟩:=diagonal_hyperbolic (a 0) (a 1) (a 2) (a 3) h2 ha h1 htwo
    have hf0:f 0=0:=by
      have hh:=hlin 0 0 1
      simp only [smul_zero,add_zero,one_smul] at hh
      exact add_left_cancel (show f 0+f 0=f 0+0 by simpa using hh.symm)
    let L:(Fin 4→ZMod p)≃ₗ[ZMod p](Fin 4→ZMod p):=LinearEquiv.ofBijective
      {toFun:=f, map_add':=by intro v w; simpa using hlin v w 1,
       map_smul':=by intro s v; simpa [hf0] using hlin 0 v s} hf
    let G:=L.trans F
    have hG (v:Fin 4→ZMod p):homEval D 2 (G v)=v 0*v 1+e*v 2^2+a 3*v 3^2:=by
      change homEval D 2 (F (f v))=_
      exact (hF _).trans (hq v)
    have hnon:e≠0∨a 3≠0:=by
      by_contra! hn
      let U:=coordPoly G.symm 0
      let V:=coordPoly G.symm 1
      apply reject_factor_eval p hp D U V hD hirr (coordPoly_degree _ _) (coordPoly_degree _ _)
      intro u
      simpa [U,V,coordPoly_eval,hn.1,hn.2] using form_eval D G
        (fun v=>v 0*v 1+e*v 2^2+a 3*v 3^2) hG u
    exact ⟨G,e,a 3,hnon,hG⟩


end Green68IrredQuadClassify

namespace Green68IrredQuadChartExtract
open Finset MvPolynomial Green68GeneralBaseChart Green68QuadraticHomEval
variable {K:Type*} [Field K]

theorem coordPoly_ne_zero (F:(Fin 4→K)≃ₗ[K](Fin 4→K)):coordPoly F 0≠0:=by
  intro hz
  have h (u:Fin 3→K):F (Fin.cons 1 u) 0=0:=by
    rw [←coordPoly_eval F 0 u,hz,map_zero]
  have hdir (u:Fin 3→K):F (Fin.cons 0 u) 0=0:=by
    have he:(Fin.cons 1 u:Fin 4→K)=Fin.cons 1 0+Fin.cons 0 u:=by
      ext i;refine Fin.cases ?_ (fun j=>?_) i <;> simp
    have hh:=h u
    rw [he,map_add,Pi.add_apply,h 0,zero_add] at hh
    exact hh
  have hall (v:Fin 4→K):F v 0=0:=by
    have hv:v=v 0•(Fin.cons 1 0:Fin 4→K)+Fin.cons 0 (Fin.tail v):=by
      ext i;refine Fin.cases ?_ (fun j=>?_) i <;> simp [Fin.tail]
    rw [hv,map_add,map_smul,Pi.add_apply,Pi.smul_apply,h 0,hdir _]
    simp
  have hh:=hall (F.symm (Pi.single 0 1))
  rw [LinearEquiv.apply_symm_apply,Pi.single_eq_same] at hh
  exact one_ne_zero hh

theorem zero_card (p:ℕ) [Fact p.Prime] (D:MvPolynomial (Fin 3) (ZMod p)) (hD:D≠0):
    (univ.filter (fun u:Fin 3→ZMod p=>eval u D=0)).card≤D.totalDegree*p^2:=by
  classical
  have hs:=schwartz_zippel_totalDegree hD (univ:Finset (ZMod p))
  have hs' : ((univ.filter (fun u:Fin 3→ZMod p=>eval u D=0)).card:ℚ≥0)/(p:ℚ≥0)^3 ≤ (D.totalDegree:ℚ≥0)/(p:ℚ≥0) := by
    simpa [ZMod.card] using hs
  have hpNat : 0 < p := (Fact.out : p.Prime).pos
  have hp0:(0:ℚ≥0)<p:=by exact_mod_cast hpNat
  have h := (div_le_div_iff₀ (pow_pos hp0 3) hp0).mp hs'
  have he : (p:ℚ≥0)^3 = (p:ℚ≥0)^2 * p := by ring
  rw [he, ← mul_assoc] at h
  have h' : ((univ.filter (fun u:Fin 3→ZMod p=>eval u D=0)).card:ℚ≥0) ≤ (D.totalDegree:ℚ≥0)*(p:ℚ≥0)^2 :=
    (mul_le_mul_iff_left₀ hp0).mp (by simpa only [mul_comm, mul_left_comm, mul_assoc] using h)
  exact_mod_cast h'

theorem chartPoly_eval (F:(Fin 4→K)≃ₗ[K](Fin 4→K)) (P:MvPolynomial (Fin 3) K)
    (d:ℕ) (u:Fin 3→K):
    eval u (chartPoly F P d)=homEval P d (F (Fin.cons 1 u)):=by
  classical
  simp [chartPoly,homEval,coordPoly_eval]

theorem chart_extract (p:ℕ) [Fact p.Prime]
    (A:Finset (Fin 4→ZMod p))
    (cap:∀ S⊆A,S.card=3→¬Collinear (ZMod p) (S:Set (Fin 4→ZMod p)))
    (N D:MvPolynomial (Fin 3) (ZMod p)) (hN:N.totalDegree≤3) (hD:D.totalDegree≤2)
    (hg:∀ x∈A,eval (Fin.tail x) D≠0 ∧ x 0*eval (Fin.tail x) D=eval (Fin.tail x) N)
    (F:(Fin 4→ZMod p)≃ₗ[ZMod p](Fin 4→ZMod p)) (q:(Fin 4→ZMod p)→ZMod p)
    (hq:∀ v,homEval D 2 (F v)=q v):
    ∃ (B:Finset (Fin 4→ZMod p)) (M:MvPolynomial (Fin 3) (ZMod p)),
      A.card≤B.card+p^2 ∧ M.totalDegree≤3 ∧
      (∀ S⊆B,S.card=3→¬Collinear (ZMod p) (S:Set (Fin 4→ZMod p))) ∧
      (∀ y∈B,q (hom y)≠0 ∧ y 0*q (hom y)=eval (Fin.tail y) M):=by
  classical
  let E:=F.symm
  let G:=A.filter fun x=>den E x≠0
  let R:=A.filter fun x=>den E x=0
  have htail : Set.InjOn Fin.tail (R:Set (Fin 4→ZMod p)):=by
    intro x hx y hy he
    have hxg:=hg x (mem_filter.mp hx).1
    have hyg:=hg y (mem_filter.mp hy).1
    rw [he] at hxg
    have he0:x 0=y 0:=mul_right_cancel₀ hyg.1 (hxg.2.trans hyg.2.symm)
    ext i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact he0
    · exact congrFun he j
  have hRsub : R.image Fin.tail⊆univ.filter (fun u:Fin 3→ZMod p=>eval u (coordPoly E 0)=0):=by
    intro u hu
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [coordPoly_eval]
    exact (mem_filter.mp hx).2
  have hR:R.card≤p^2:=by
    rw [←card_image_of_injOn htail]
    exact (card_le_card hRsub).trans ((zero_card p _ (coordPoly_ne_zero E)).trans
      (by have h:=coordPoly_degree E 0; exact Nat.mul_le_mul_right _ h |>.trans (by simp)))
  have hcard:A.card=G.card+R.card:=by
    simpa [G,R] using (card_filter_add_card_filter_not (s:=A) (p:=fun x=>den E x=0)).symm.trans (by simp [Nat.add_comm])
  have hGcap : ∀ S⊆G,S.card=3→¬Collinear (ZMod p) (S:Set (Fin 4→ZMod p)) :=
    fun S hS hcard=>cap S (hS.trans (filter_subset _ _)) hcard
  have hGne : ∀ x∈G,den E x≠0:=fun x hx=>(mem_filter.mp hx).2
  obtain ⟨hBcard,hBcap⟩:=chart_cap E G hGcap hGne
  let B:=G.image (chart E)
  let M:=chartPoly F N 3
  refine ⟨B,M,?_,chartPoly_degree F N 3 hN,hBcap,?_⟩
  · change A.card≤(G.image (chart E)).card+p^2
    rw [hBcard,hcard]
    omega
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
    have hxg:=hg x (mem_filter.mp hx).1
    have hne:=hGne x hx
    have hD':(den E x)^2*eval (Fin.tail (chart E x)) (chartPoly F D 2)=eval (Fin.tail x) D:=by
      simpa [E] using chartPoly_eval_scaled E D 2 hD x hne
    have hN':(den E x)^3*eval (Fin.tail (chart E x)) M=eval (Fin.tail x) N:=by
      simpa [E,M] using chartPoly_eval_scaled E N 3 hN x hne
    have hq':eval (Fin.tail (chart E x)) (chartPoly F D 2)=q (hom (chart E x)):=by
      rw [chartPoly_eval]
      exact hq _
    rw [hq'] at hD'
    refine ⟨?_,?_⟩
    · intro hz
      rw [hz,mul_zero] at hD'
      exact hxg.1 hD'.symm
    · apply mul_left_cancel₀ (pow_ne_zero 3 hne)
      have h0:(chart E x) 0=x 0/den E x:=by simp [chart,num,div_eq_mul_inv,mul_comm]
      rw [h0,hN']
      calc
        _=x 0*((den E x)^2*q (hom (chart E x))):=by field_simp [hne] <;> ring
        _=_:=by rw [hD',hxg.2]

end Green68IrredQuadChartExtract

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H1_R1_H2_R1
open MvPolynomial Finset
open Green68IrredQuadClassify Green68IrredQuadChartExtract

def H1 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ A:Finset (Fin 4→ZMod p),Green68.MeetsLinesInAtMost 2 A→
    ∀ N:MvPolynomial (Fin 3) (ZMod p),N.totalDegree≤3→
    ∀ a d:ZMod p,a≠0→¬IsSquare d→
    (∀ y∈A,a*(y 1^2-d)≠0 ∧ y 0*(a*(y 1^2-d))=eval (Fin.tail y) N)→
    (A.card:ℝ)≤C*(p:ℝ)^(2+ε)

def H2 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ A:Finset (Fin 4→ZMod p),Green68.MeetsLinesInAtMost 2 A→
    ∀ N:MvPolynomial (Fin 3) (ZMod p),N.totalDegree≤3→
    ∀ a b:ZMod p,(a≠0∨b≠0)→
    (∀ y∈A,y 1+a*y 2^2+b*y 3^2≠0 ∧ y 0*(y 1+a*y 2^2+b*y 3^2)=eval (Fin.tail y) N)→
    (A.card:ℝ)≤C*(p:ℝ)^(2+ε)

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H1_R1.H2 := by
  classical
  intro h1 h2 ε hε
  obtain ⟨C1,hC1⟩:=h1 ε hε
  obtain ⟨C2,hC2⟩:=h2 ε hε
  let C:=max 0 (max C1 C2)
  refine ⟨C+1,?_⟩
  intro p hp hlarge A cap N D hN hD hirr hg
  have hp1:(1:ℝ)≤p:=by exact_mod_cast hp.out.one_lt.le
  have hp2:(p:ℝ)^2≤(p:ℝ)^(2+ε):=by
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hC1' : C1≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hC2' : C2≤C := (le_max_right _ _).trans (le_max_right _ _)
  have hfinish (B:Finset (Fin 4→ZMod p)) (hcard:A.card≤B.card+p^2)
      (hbound:(B.card:ℝ)≤C*(p:ℝ)^(2+ε)) :
      (A.card:ℝ)≤(C+1)*(p:ℝ)^(2+ε):=by
    calc
      _≤(B.card:ℝ)+(p:ℝ)^2:=by exact_mod_cast hcard
      _≤C*(p:ℝ)^(2+ε)+(p:ℝ)^(2+ε):=add_le_add hbound hp2
      _=_:=by ring
  rcases normal_form p hlarge D hD hirr with ⟨F,a,d,ha,hd,hF⟩|⟨F,a,b,hab,hF⟩
  · obtain ⟨B,M,hcard,hM,hcap,hgraph⟩:=chart_extract p A cap N D hN hD.le hg F
      (fun v=>a*(v 1^2-d*v 0^2)) hF
    apply hfinish B hcard
    have hh:=hC1 p hlarge B hcap M hM a d ha hd (by
      intro y hy
      simpa [Green68GeneralBaseChart.hom,Fin.tail] using hgraph y hy)
    exact hh.trans (mul_le_mul_of_nonneg_right hC1' (by positivity))
  · obtain ⟨B,M,hcard,hM,hcap,hgraph⟩:=chart_extract p A cap N D hN hD.le hg F
      (fun v=>v 0*v 1+a*v 2^2+b*v 3^2) hF
    apply hfinish B hcard
    have hh:=hC2 p hlarge B hcap M hM a b hab (by
      intro y hy
      have hh:=hgraph y hy
      have h0:Green68GeneralBaseChart.hom y 0=1:=rfl
      have h1:Green68GeneralBaseChart.hom y 1=y 1:=rfl
      have h2:Green68GeneralBaseChart.hom y 2=y 2:=rfl
      have h3:Green68GeneralBaseChart.hom y 3=y 3:=rfl
      simpa only [h0,h1,h2,h3,one_mul] using hh)
    exact hh.trans (mul_le_mul_of_nonneg_right hC2' (by positivity))

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H1_R1_H2_R1

