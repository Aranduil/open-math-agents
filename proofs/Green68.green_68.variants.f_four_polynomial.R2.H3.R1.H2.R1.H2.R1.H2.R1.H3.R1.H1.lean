import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Credit: @eetswa7 (AI-assisted).
-- Smooth-point projective chart and affine shear, with original projective helper credits retained.

/-! Arbitrary rational projective chart transport for a cubic linefree cap.
Credit @eetswa7 with OpenAI Dot agents. Generalizes chart-swap arguments in
https://wiki.lefttosolve.com/api/lemmas/958b8c28758cc8de46c5 and
https://wiki.lefttosolve.com/api/lemmas/8fd8ea5417367222e9e4.
No claim is made that an arbitrary new affine chart retains every point:
the stated nonvanishing condition must be checked.
-/
namespace Green68GeneralProjectiveChart
open Finset MvPolynomial
variable {K : Type*} [Field K] [DecidableEq K]

abbrev P4 (K : Type*) := Fin 4 → K
abbrev P5 (K : Type*) := Fin 5 → K

def hom (x : P4 K) : P5 K := Fin.cons 1 x
def homDir (v : P4 K) : P5 K := Fin.cons 0 v

def chart (L : P5 K ≃ₗ[K] P5 K) (x : P4 K) : P4 K :=
  fun i => L (hom x) i.succ / L (hom x) 0

def denom (L : P5 K ≃ₗ[K] P5 K) (x : P4 K) : K := L (hom x) 0

def dir (L : P5 K ≃ₗ[K] P5 K) (x v : P4 K) : P4 K :=
  fun i => L (homDir v) i.succ - L (homDir v) 0 * chart L x i

theorem hom_line (x v : P4 K) (t : K) : hom (x+t•v)=hom x+t•homDir v := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [hom,homDir]

theorem denom_line (L : P5 K ≃ₗ[K] P5 K) (x v : P4 K) (t : K) :
    denom L (x+t•v)=denom L x+t*L (homDir v) 0 := by
  simp [denom,hom_line]

theorem hom_chart (L : P5 K ≃ₗ[K] P5 K) (x : P4 K) (hx : denom L x≠0) :
    hom (chart L x)=(denom L x)⁻¹ • L (hom x) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simpa [hom,denom] using (inv_mul_cancel₀ hx).symm
  · simp [hom,chart,denom,div_eq_mul_inv,mul_comm]

theorem inverse_denom (L : P5 K ≃ₗ[K] P5 K) (x : P4 K) (hx : denom L x≠0) :
    denom L.symm (chart L x)=(denom L x)⁻¹ := by
  rw [denom,hom_chart L x hx,map_smul,L.symm_apply_apply]
  simp [hom]

theorem chart_inverse (L : P5 K ≃ₗ[K] P5 K) (x : P4 K) (hx : denom L x≠0) :
    chart L.symm (chart L x)=x := by
  funext i
  change L.symm (hom (chart L x)) i.succ / L.symm (hom (chart L x)) 0 = x i
  rw [hom_chart L x hx,map_smul,L.symm_apply_apply]
  simp [hom,div_eq_mul_inv,hx,mul_assoc,mul_left_comm,mul_comm]

theorem chart_line (L : P5 K ≃ₗ[K] P5 K) (x v : P4 K) (t : K)
    (hx : denom L x≠0) (ht : denom L (x+t•v)≠0) :
    chart L (x+t•v)=chart L x + (t/denom L (x+t•v))•dir L x v := by
  rw [denom_line] at ht
  funext i
  simp only [chart,hom_line,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,denom_line,dir]
  change (L (hom x) i.succ+t*L (homDir v) i.succ)/(denom L x+t*L (homDir v) 0) =
    L (hom x) i.succ/denom L x + (t/(denom L x+t*L (homDir v) 0))*
      (L (homDir v) i.succ-L (homDir v) 0*(L (hom x) i.succ/denom L x))
  field_simp [hx,ht] <;> ring

theorem dir_ne_zero (L : P5 K ≃ₗ[K] P5 K) (x v : P4 K)
    (hx : denom L x≠0) (hv : v≠0) : dir L x v≠0 := by
  intro hd
  let q := L (homDir v) 0 / denom L x
  have hb : L (homDir v) = q • L (hom x) := by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · change L (homDir v) 0 = (L (homDir v) 0 / denom L x) * denom L x
      field_simp
    · have e := congrFun hd j
      change L (homDir v) j.succ - L (homDir v) 0 * chart L x j=0 at e
      change L (homDir v) j.succ = (L (homDir v) 0 / denom L x)*L (hom x) j.succ
      rw [sub_eq_zero.mp e]
      unfold chart denom
      ring
  have hb' : homDir v=q•hom x := L.injective (by simpa using hb)
  have hq : q=0 := by
    have e := congrFun hb' 0
    simpa [hom,homDir] using e.symm
  apply hv
  funext j
  have e := congrFun hb' j.succ
  simpa [hom,homDir,hq] using e

theorem collinear_image (L : P5 K ≃ₗ[K] P5 K) (S : Set (P4 K))
    (hchart : ∀ x∈S,denom L x≠0) (hcol : Collinear K S) :
    Collinear K (chart L '' S) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simpa using hcol
  · rw [collinear_iff_of_mem ha] at hcol
    obtain ⟨v,hv⟩ := hcol
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨chart L a,dir L a v,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨s,hs⟩ := hv x hx
    change x=s•v+a at hs
    have e : x=a+s•v := by simpa [add_comm] using hs
    rw [e] at hx
    refine ⟨s/denom L (a+s•v),?_⟩
    change chart L x=(s/denom L (a+s•v))•dir L a v+chart L a
    rw [e,chart_line L a v s (hchart a ha) (hchart _ hx),add_comm]

theorem chart_card (L : P5 K ≃ₗ[K] P5 K) (S : Finset (P4 K))
    (hchart : ∀ x∈S,denom L x≠0) :
    (S.image (chart L)).card=S.card := by
  apply card_image_of_injOn
  intro x hx y hy h
  rw [← chart_inverse L x (hchart x hx), ← chart_inverse L y (hchart y hy), h]

theorem chart_cap (L : P5 K ≃ₗ[K] P5 K) (B : Finset (P4 K))
    (hchart : ∀ x∈B,denom L x≠0)
    (cap : ∀ S⊆B,S.card=3 → ¬Collinear K (S:Set (P4 K))) :
    ∀ S⊆B.image (chart L),S.card=3 → ¬Collinear K (S:Set (P4 K)) := by
  classical
  intro S hS hcard hcol
  have hS1 : ∀ y∈S,denom L.symm y≠0 := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hS hy)
    rw [inverse_denom L x (hchart x hx)]
    exact inv_ne_zero (hchart x hx)
  let T := S.image (chart L.symm)
  have hT : T⊆B := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hS hy)
    simpa [chart_inverse L x (hchart x hx)] using hx
  apply cap T hT ((chart_card L.symm S hS1).trans hcard)
  rw [Finset.coe_image]
  exact collinear_image L.symm (S:Set (P4 K)) hS1 hcol

noncomputable def linePoly (F : MvPolynomial (Fin 4) K) (x v : Fin 4→K) : Polynomial K :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i=>Polynomial.C (x i)+Polynomial.C (v i)*Polynomial.X) F

theorem eval_linePoly (F : MvPolynomial (Fin 4) K) (x v : Fin 4→K) (t : K) :
    (linePoly F x v).eval t=(eval) (x+t • v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add f g hf hg =>
      simp [linePoly,MvPolynomial.eval₂_add] at hf hg ⊢
      rw [hf,hg]
  | mul_X f i hf =>
      simp [linePoly,MvPolynomial.eval₂_mul] at hf ⊢
      rw [hf]
      congr 1
      simp [mul_comm]

theorem linePoly_degree_le (F : MvPolynomial (Fin 4) K) (x v : Fin 4→K)
    (hF : F.totalDegree≤3) : (linePoly F x v).natDegree≤3 := by
  classical
  rw [linePoly,MvPolynomial.eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hd := (le_totalDegree hm).trans hF
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl)] at hd
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply (Polynomial.natDegree_prod_le _ _).trans
  have hlin (i : Fin 4) : (Polynomial.C (x i)+Polynomial.C (v i)*Polynomial.X).natDegree≤1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact (Polynomial.natDegree_C_mul_le ..).trans (by simp)
  exact (sum_le_sum (fun i hi=>show ((Polynomial.C (x i)+Polynomial.C (v i)*Polynomial.X)^m i).natDegree≤ m i from by
    simpa using Polynomial.natDegree_pow_le_of_le (m i) (hlin i))).trans hd

/-- Any rational projective transformation preserves line-free points of a cubic
on its common chart. The old polynomial is only required to have degree at most 3. -/
theorem chart_linefree (p : ℕ) [Fact p.Prime] (hp : 3<p)
    (L : P5 (ZMod p) ≃ₗ[ZMod p] P5 (ZMod p))
    (F : MvPolynomial (Fin 4) (ZMod p)) (hF : F.totalDegree≤3)
    (G : P4 (ZMod p)→Prop)
    (hbridge : ∀ y : P4 (ZMod p),denom L.symm y≠0 → G y → (eval) (chart L.symm y) F=0)
    (x : P4 (ZMod p)) (hx : denom L x≠0)
    (hline : ∀ w : P4 (ZMod p),w≠0 → ∃ t : ZMod p,(eval) (x+t•w) F≠0) :
    ∀ v : P4 (ZMod p),v≠0 → ∃ t : ZMod p,¬ G (chart L x+t•v) := by
  classical
  intro v hv
  by_contra! hall
  let a := chart L x
  let w := dir L.symm a v
  have ha : denom L.symm a≠0 := by
    change denom L.symm (chart L x)≠0
    rw [inverse_denom L x hx]
    exact inv_ne_zero hx
  have hw : w≠0 := dir_ne_zero L.symm a v ha hv
  let S := (univ : Finset (ZMod p)).filter fun t=>denom L.symm (a+t•v)≠0
  let d := denom L.symm a
  let e := L.symm (homDir v) 0
  have hS : p-1≤S.card := by
    have hsub : ((univ : Finset (ZMod p)).erase (-d/e))⊆S := by
      intro t ht
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [denom_line]
      change d+t*e≠0
      intro h
      by_cases he:e=0
      · exact ha (by simpa [he] using h)
      · apply (mem_erase.mp ht).1
        apply (eq_div_iff he).mpr
        linear_combination h
    have hc := card_le_card hsub
    simpa using hc
  let g := fun t : ZMod p=>t/denom L.symm (a+t•v)
  let T := S.image g
  have hinj : Set.InjOn g (S : Set (ZMod p)) := by
    intro s hs t ht h
    have hs' := (mem_filter.mp hs).2
    have ht' := (mem_filter.mp ht).2
    change s/denom L.symm (a+s•v)=t/denom L.symm (a+t•v) at h
    have h' := (div_eq_div_iff hs' ht').mp h
    rw [denom_line,denom_line] at h'
    change s*(d+t*e)=t*(d+s*e) at h'
    apply mul_right_cancel₀ ha
    linear_combination h'
  have hT : p-1≤T.card := hS.trans_eq (card_image_of_injOn hinj).symm
  let Q := linePoly F x w
  have hroots : ∀ s∈T,Q.eval s=0 := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    have ht' := (mem_filter.mp ht).2
    have hh := hbridge (a+t•v) ht' (hall t)
    rw [chart_line L.symm a v t ha ht'] at hh
    have hx' : chart L.symm a=x := chart_inverse L x hx
    rw [hx'] at hh
    exact (eval_linePoly F x w (g t)).trans hh
  have hQ : Q.natDegree≤3 := linePoly_degree_le F x w hF
  have hpn : 5≤p := by
    have hprime : p.Prime := Fact.out
    have hp4 : p≠4 := fun h=>by subst p; norm_num at hprime
    omega
  have hz : Q=0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q T hroots (by omega)
  obtain ⟨t,ht⟩ := hline w hw
  exact ht (by rw [← eval_linePoly F x w t]; change Q.eval t=0; rw [hz,Polynomial.eval_zero])

end Green68GeneralProjectiveChart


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


namespace Green68ConjugateBasis
open Finset MvPolynomial
variable {K E:Type*} [Field K] [Field E]
theorem homogeneous_eval₂_scale (i:K→+*E) (G:MvPolynomial (Fin 5) K) {n:ℕ}
    (hn:G.IsHomogeneous n) (a:E) (v:Fin 5→E):
    (eval₂ i (a • v)) G=a^n*(eval₂ i v) G:=by
  rw [eval₂_eq',eval₂_eq',Finset.mul_sum]
  apply sum_congr rfl
  intro m hm
  have hdeg:m.degree=n:=by rw [Finsupp.degree_eq_weight_one];exact hn (mem_support_iff.mp hm)
  have hsum:(∑ j:Fin 5,m j)=n:=by
    rw [← Finsupp.degree_eq_sum]
    exact hdeg
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,hsum]
  ring

end Green68ConjugateBasis
/-! Actual cubic homogenization and rational projective singularity bridge.
Credit @eetswa7 with OpenAI Dot agents. -/
namespace Green68HomogenizeSingularBridge
open MvPolynomial Finset Green68ConjugateBasis
variable {K:Type*} [Field K]

noncomputable def homogenize3 (F:MvPolynomial (Fin 4) K) : MvPolynomial (Fin 5) K :=
  X 0^3*rename Fin.succ (homogeneousComponent 0 F) +
  X 0^2*rename Fin.succ (homogeneousComponent 1 F) +
  X 0*rename Fin.succ (homogeneousComponent 2 F) +
  rename Fin.succ (homogeneousComponent 3 F)

theorem components3 (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree≤3) :
    homogeneousComponent 0 F+homogeneousComponent 1 F+homogeneousComponent 2 F+homogeneousComponent 3 F=F := by
  classical
  have hs : ∑ k∈range 4, homogeneousComponent k F=F := by
    ext1 m
    rw [coeff_sum]
    simp only [coeff_homogeneousComponent]
    by_cases hm : m.degree<4
    · rw [sum_eq_single_of_mem m.degree (mem_range.mpr hm)]
      · simp
      · intro j hj hne; simp [Ne.symm hne]
    · have hz : coeff m F=0 := by
        apply coeff_eq_zero_of_totalDegree_lt
        change F.totalDegree < m.degree
        omega
      simp [hz]
  simpa [Finset.sum_range_succ] using hs

theorem homogenize3_hom (F:MvPolynomial (Fin 4) K) : (homogenize3 F).IsHomogeneous 3 := by
  have hh (k:ℕ) : (rename Fin.succ (homogeneousComponent k F) : MvPolynomial (Fin 5) K).IsHomogeneous k :=
    (homogeneousComponent_isHomogeneous k F).rename_isHomogeneous
  unfold homogenize3
  exact (((isHomogeneous_X_pow (R:=K) (0:Fin 5) 3).mul (hh 0)).add
    ((isHomogeneous_X_pow (R:=K) (0:Fin 5) 2).mul (hh 1))).add
    ((isHomogeneous_X K (0:Fin 5)).mul (hh 2)) |>.add (hh 3)

theorem homogenize3_eval (F:MvPolynomial (Fin 4) K) (y:Fin 5→K) :
    eval y (homogenize3 F)=y 0^3*eval (Fin.tail y) (homogeneousComponent 0 F)+
      y 0^2*eval (Fin.tail y) (homogeneousComponent 1 F)+
      y 0*eval (Fin.tail y) (homogeneousComponent 2 F)+
      eval (Fin.tail y) (homogeneousComponent 3 F) := by
  simp [homogenize3,eval_rename,Function.comp_def,show Fin.tail y=(fun j=>y j.succ) from rfl]

theorem homogenize3_affine_eval (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree≤3) (x:Fin 4→K) :
    eval (Fin.cons 1 x) (homogenize3 F)=eval x F := by
  rw [homogenize3_eval]
  conv_rhs => rw [←components3 F hF]
  simp


end Green68HomogenizeSingularBridge

namespace Green68ConjugateCapModel
open Finset MvPolynomial
variable {K : Type*} [Field K]
lemma conic_bind_affine_degree_le {σ τ:Type*} (g : σ→MvPolynomial τ K)
    (hg : ∀ i,(g i).totalDegree≤1) (P:MvPolynomial σ K) :
    (bind₁ g P).totalDegree≤P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hm)
  apply Finset.sum_le_sum
  intro i hi
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hg i))


end Green68ConjugateCapModel

open MvPolynomial Finset
namespace Green68SmoothQuadraticChart
variable {K:Type*} [Field K]
theorem linear_component (H : MvPolynomial (Fin 4) K) :
    homogeneousComponent 1 H = ∑ i:Fin 4, C (eval 0 (pderiv i H))*X i := by
  classical
  have hg (i:Fin 4) : eval 0 (pderiv i H) = coeff (Finsupp.single i 1) H := by
    rw [eval_zero,constantCoeff_eq,coeff_pderiv]
    simp
  simp_rw [hg]
  ext1 m
  rw [coeff_homogeneousComponent,coeff_sum]
  simp only [coeff_C_mul,coeff_X]
  by_cases hm:m.degree=1
  · have hsum : m.sum (fun _ n=>n)=1 := hm
    obtain ⟨j,rfl⟩ := (Finsupp.sum_eq_one_iff m).mp hsum
    rw [sum_eq_single j]
    · simp [Finsupp.degree_eq_sum]
    · intro i hi hij
      have hn : Finsupp.single i (1:ℕ) ≠ Finsupp.single j 1 := by
        intro he
        have hh:=congrArg (fun s:Fin 4→₀ℕ=>s j) he
        simp [Finsupp.single_apply,hij] at hh
      simp [hn]
    · simp
  · rw [if_neg hm]
    symm
    apply sum_eq_zero
    intro i hi
    have hn : Finsupp.single i (1:ℕ) ≠ m := by
      intro he
      subst m
      simp [Finsupp.degree_eq_sum] at hm
    simp [hn]

noncomputable def chartLinear (a g:Fin 4→K) (hg:g 0≠0) : (Fin 5→K) ≃ₗ[K] (Fin 5→K) where
  toFun x := ![x 2-a 1*x 0,
    g 0*(x 1-a 0*x 0)+g 1*(x 2-a 1*x 0)+g 2*(x 3-a 2*x 0)+g 3*(x 4-a 3*x 0),
    x 0,x 3-a 2*x 0,x 4-a 3*x 0]
  invFun y := ![y 2,a 0*y 2+(y 1-g 1*y 0-g 2*y 3-g 3*y 4)/g 0,
    a 1*y 2+y 0,a 2*y 2+y 3,a 3*y 2+y 4]
  left_inv x := by
    funext i
    fin_cases i <;> simp <;> field_simp [hg] <;> ring
  right_inv x := by
    funext i
    fin_cases i <;> simp <;> field_simp [hg] <;> ring
  map_add' x y := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp <;> ring

theorem zero_component (H:MvPolynomial (Fin 4) K) (h0:eval 0 H=0) : homogeneousComponent 0 H=0 := by
  classical
  ext1 m
  rw [coeff_homogeneousComponent,coeff_zero]
  by_cases hm:m.degree=0
  · obtain rfl: m=0 := (Finsupp.degree_eq_zero_iff m).mp hm
    rw [eval_zero,constantCoeff_eq] at h0
    simp [h0]
  · simp [hm]

noncomputable def basePoint (g:Fin 4→K) (x:Fin 3→K) : Fin 4→K := ![(x 0-g 1-g 2*x 1-g 3*x 2)/g 0,1,x 1,x 2]
theorem base_gradient (g:Fin 4→K) (hg:g 0≠0) (x:Fin 3→K) : ∑ i:Fin 4,g i*basePoint g x i = x 0 := by
  rw [Fin.sum_univ_four]
  simp [basePoint]
  field_simp [hg]
  ring
noncomputable def baseSub (g:Fin 4→K) (i:Fin 4): MvPolynomial (Fin 3) K := ![(X 0-C (g 1)-C (g 2)*X 1-C (g 3)*X 2)*C ((g 0)⁻¹),1,X 1,X 2] i
theorem baseSub_degree (g:Fin 4→K) (i:Fin 4) : (baseSub g i).totalDegree≤1 := by
  fin_cases i
  · change ((X (0:Fin 3)-C (g 1)-C (g 2)*X 1-C (g 3)*X 2)*C ((g 0)⁻¹)).totalDegree≤1
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,add_zero]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_sub _ _).trans
      apply max_le
      · exact (totalDegree_sub_C_le _ _).trans (by simp)
      · exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)
  · simp [baseSub]
  · simp [baseSub]
  · simp [baseSub]
theorem baseSub_eval (g:Fin 4→K) (x:Fin 3→K) (i:Fin 4): eval x (baseSub g i)=basePoint g x i := by
  fin_cases i <;> simp [baseSub,basePoint,div_eq_mul_inv]
theorem bind_baseSub_eval (g:Fin 4→K) (x:Fin 3→K) (H:MvPolynomial (Fin 4) K): eval x (bind₁ (baseSub g) H)=eval (basePoint g x) H := by
  change eval₂Hom (RingHom.id K) x _ = _
  rw [eval₂Hom_bind₁]
  change eval (fun i=>eval x (baseSub g i)) H=_
  simp_rw [baseSub_eval]
noncomputable def quadB (g:Fin 4→K) (H:MvPolynomial (Fin 4) K) := bind₁ (baseSub g) (homogeneousComponent 2 H)
noncomputable def quadC (g:Fin 4→K) (H:MvPolynomial (Fin 4) K) := bind₁ (baseSub g) (homogeneousComponent 3 H)
theorem quadB_degree (g:Fin 4→K) (H:MvPolynomial (Fin 4) K): (quadB g H).totalDegree ≤ 2 :=
  (Green68ConjugateCapModel.conic_bind_affine_degree_le _ (baseSub_degree g) _).trans
    (homogeneousComponent_isHomogeneous _ _).totalDegree_le
theorem quadC_degree (g:Fin 4→K) (H:MvPolynomial (Fin 4) K): (quadC g H).totalDegree ≤ 3 :=
  (Green68ConjugateCapModel.conic_bind_affine_degree_le _ (baseSub_degree g) _).trans
    (homogeneousComponent_isHomogeneous _ _).totalDegree_le

-- Global homogeneous bridge.
open Green68HomogenizeSingularBridge
noncomputable def translated (a : Fin 4 → K) (F : MvPolynomial (Fin 4) K) := bind₁ (fun i => C (a i) + X i) F
theorem translated_degree (a : Fin 4 → K) (F : MvPolynomial (Fin 4) K) : (translated a F).totalDegree ≤ F.totalDegree := by
  apply Green68ConjugateCapModel.conic_bind_affine_degree_le
  intro i
  exact (totalDegree_add _ _).trans (by simp)
theorem translated_eval (a x : Fin 4 → K) (F : MvPolynomial (Fin 4) K) : eval x (translated a F) = eval (a+x) F := by
  change eval₂Hom (RingHom.id K) x _ = _
  rw [translated,eval₂Hom_bind₁]
  change eval (fun i=>eval x (C (a i)+X i)) F=_
  congr 2
  funext i
  simp
theorem translated_pderiv (a : Fin 4 → K) (F : MvPolynomial (Fin 4) K) (i : Fin 4) : pderiv i (translated a F) = translated a (pderiv i F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c => simp [translated]
  | add f g hf hg => simp [translated,map_add] at hf hg ⊢; rw [hf,hg]
  | mul_X f j hf =>
      by_cases h : i=j
      · subst j
        simp [translated,map_mul,map_add,pderiv_mul] at hf ⊢
        rw [hf]
        simp
      · simp [translated,map_mul,map_add,pderiv_mul,pderiv_X_of_ne (Ne.symm h)] at hf ⊢
        rw [hf]
        simp

def newLin (g:Fin 4→K) (W:Fin 5→K) : Fin 5→K := ![W 2,(W 1-g 1*W 0-g 2*W 3-g 3*W 4)/g 0,W 0,W 3,W 4]
theorem newLin_scale (g:Fin 4→K) (c:K) (W:Fin 5→K) : newLin g (c • W) = c • newLin g W := by
  funext i
  fin_cases i <;> simp [newLin,div_eq_mul_inv] <;> ring
theorem newLin_chart (a g:Fin 4→K) (hg:g 0≠0) (x:Fin 4→K) : newLin g (chartLinear a g hg (Fin.cons 1 x)) = Fin.cons 1 (x-a) := by
  have h1 : Fin.cons 1 x = ![1,x 0,x 1,x 2,x 3] := by
    funext i; fin_cases i <;> rfl
  have h2 : Fin.cons 1 (x-a) = ![1,x 0-a 0,x 1-a 1,x 2-a 2,x 3-a 3] := by
    funext i; fin_cases i <;> rfl
  rw [h1,h2]
  funext i
  fin_cases i <;> simp [newLin,chartLinear] <;> field_simp [hg] <;> ring
theorem newLin_affine (g:Fin 4→K) (y:Fin 4→K): newLin g (Fin.cons 1 y) = Fin.cons (y 1) (basePoint g ![y 0,y 2,y 3]) := by
  have h1 : Fin.cons 1 y = ![1,y 0,y 1,y 2,y 3] := by
    funext i; fin_cases i <;> rfl
  have h2 : Fin.cons (y 1) (basePoint g ![y 0,y 2,y 3]) =
      ![y 1,(y 0-g 1-g 2*y 2-g 3*y 3)/g 0,1,y 2,y 3] := by
    funext i; fin_cases i <;> rfl
  rw [h1,h2]
  funext i; fin_cases i <;> simp [newLin]
noncomputable def quadF (g:Fin 4→K) (H:MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K := X 0*X 1^2 + X 1*rename (fun i:Fin 3=> ![0,2,3] i) (quadB g H) + rename (fun i:Fin 3=> ![0,2,3] i) (quadC g H)
theorem quadF_eval (g:Fin 4→K) (H:MvPolynomial (Fin 4) K) (y:Fin 4→K) : eval y (quadF g H) = y 0*(y 1)^2 + y 1*eval ![y 0,y 2,y 3] (quadB g H) + eval ![y 0,y 2,y 3] (quadC g H) := by
  have he : (fun i:Fin 3=>y (![0,2,3] i))=![y 0,y 2,y 3] := by
    funext i
    fin_cases i <;> rfl
  simp [quadF,eval_rename,Function.comp_def,he]
theorem hom_new_eval (H:MvPolynomial (Fin 4) K) (h0:eval 0 H=0) (g:Fin 4→K) (hg:∀i,g i=eval 0 (pderiv i H)) (hg0:g 0≠0) (y:Fin 4→K): eval (newLin g (Fin.cons 1 y)) (homogenize3 H) = eval y (quadF g H) := by
  rw [newLin_affine,homogenize3_eval]
  simp only [Fin.cons_zero,Fin.tail_cons]
  rw [zero_component H h0]
  simp only [map_zero,mul_zero,zero_add]
  have hlin : eval (basePoint g ![y 0,y 2,y 3]) (homogeneousComponent 1 H)=y 0 := by
    rw [linear_component]
    simp_rw [map_sum,map_mul,eval_C,eval_X,←hg]
    exact base_gradient g hg0 _
  rw [hlin,quadF_eval,quadB,quadC,bind_baseSub_eval,bind_baseSub_eval]
  try ring
end Green68SmoothQuadraticChart


namespace Green68SmoothChartTransport
open Finset MvPolynomial Green68GeneralProjectiveChart
theorem transport (p:ℕ) [Fact p.Prime] (hp:3<p)
    (L : (Fin 5→ZMod p) ≃ₗ[ZMod p] (Fin 5→ZMod p))
    (F G : MvPolynomial (Fin 4) (ZMod p)) (hdeg:F.totalDegree≤3)
    (hforward : ∀ x, denom L x≠0 → eval x F=0 → eval (chart L x) G=0)
    (hback : ∀ y, denom L.symm y≠0 → eval y G=0 → eval (chart L.symm y) F=0)
    (B:Finset (Fin 4→ZMod p)) (hcap:(∀ T⊆B,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→ZMod p))))
    (hz:∀ x∈B,eval x F=0)
    (hline:∀ x∈B,∀ v:Fin 4→ZMod p,v≠0→∃ t:ZMod p,eval (x+t•v) F≠0) :
    ∃ A:Finset (Fin 4→ZMod p), (∀ T⊆A,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→ZMod p))) ∧
      B.card≤A.card+2*p^2 ∧ (∀ y∈A,eval y G=0) ∧
      (∀ y∈A,∀ v:Fin 4→ZMod p,v≠0→∃ t:ZMod p,eval (y+t•v) G≠0) := by
  classical
  let C:=B.filter (fun x=>denom L x≠0)
  let A:=C.image (chart L)
  have hC : ∀ x∈C,denom L x≠0 := fun x hx=>(mem_filter.mp hx).2
  have hCCap : (∀ T⊆C,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→ZMod p))) := fun S hS hSc=>hcap S (hS.trans (filter_subset _ _)) hSc
  have hAcap : (∀ T⊆A,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→ZMod p))) := chart_cap L C hC hCCap
  have hcard : A.card=C.card := chart_card L C hC
  have hdiscard := Green68ProjectiveChartLossBound.common_chart_discard_bound L B hcap
  have hpartition : C.card+(B.filter (fun x=>denom L x=0)).card=B.card := by
    simpa [C] using card_filter_add_card_filter_not (s:=B) (fun x=>denom L x≠0)
  change (B.filter (fun x=>denom L x=0)).card≤2*(Fintype.card (ZMod p))^2 at hdiscard
  rw [ZMod.card] at hdiscard
  refine ⟨A,hAcap,by omega,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
    exact hforward x (hC x hx) (hz x (mem_filter.mp hx).1)
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
    exact chart_linefree p hp L F hdeg (fun y=>eval y G=0) hback x (hC x hx) (hline x (mem_filter.mp hx).1)
theorem transport_homogeneous (p:ℕ) [Fact p.Prime] (hp:3<p)
    (L : (Fin 5→ZMod p) ≃ₗ[ZMod p] (Fin 5→ZMod p))
    (F G : MvPolynomial (Fin 4) (ZMod p)) (hdeg:F.totalDegree≤3)
    (H : (Fin 5→ZMod p)→ZMod p)
    (hscale : ∀ (c:ZMod p) (y:Fin 5→ZMod p), H (c•y)=c^3*H y)
    (hF : ∀ x,eval x F=H (L (hom x))) (hG : ∀ y,eval y G=H (hom y))
    (B:Finset (Fin 4→ZMod p)) (hcap:(∀ T⊆B,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→ZMod p))))
    (hz:∀ x∈B,eval x F=0)
    (hline:∀ x∈B,∀ v:Fin 4→ZMod p,v≠0→∃ t:ZMod p,eval (x+t•v) F≠0) :
    ∃ A:Finset (Fin 4→ZMod p), (∀ T⊆A,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→ZMod p))) ∧
      B.card≤A.card+2*p^2 ∧ (∀ y∈A,eval y G=0) ∧
      (∀ y∈A,∀ v:Fin 4→ZMod p,v≠0→∃ t:ZMod p,eval (y+t•v) G≠0) := by
  apply transport p hp L F G hdeg _ _ B hcap hz hline
  · intro x hx hzero
    rw [hG,hom_chart L x hx,hscale,←hF,hzero,mul_zero]
  · intro y hy hzero
    rw [hF,hom_chart L.symm y hy,map_smul,L.apply_symm_apply,hscale,←hG,hzero,mul_zero]
end Green68SmoothChartTransport

namespace Green68SmoothQuadraticShear
open MvPolynomial Finset
variable {K:Type} [Field K]
theorem finSuccEquiv_rename_succ (Q : MvPolynomial (Fin 2) K) :
    finSuccEquiv K 2 (rename Fin.succ Q) = Polynomial.C Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp,finSuccEquiv_X_succ]

theorem quadratic_base_split (B:MvPolynomial (Fin 3) K) (hB:B.totalDegree≤2) :
    ∃ (E:MvPolynomial (Fin 2) K) (L:MvPolynomial (Fin 3) K),
      E.totalDegree≤2 ∧ L.totalDegree≤1 ∧ B=rename Fin.succ E+X 0*L := by
  classical
  let P:=finSuccEquiv K 2 B
  let E:=P.coeff 0
  let L:=rename Fin.succ (P.coeff 1)+X 0*rename Fin.succ (P.coeff 2)
  have hd : P.natDegree<3 := by
    dsimp [P]; rw [natDegree_finSuccEquiv]
    have hh:=degreeOf_le_totalDegree B (0:Fin 3)
    omega
  have hc (i:ℕ) (hi:i≤2) : (P.coeff i).totalDegree≤2-i := by
    by_cases h:P.coeff i=0
    · simp [h]
    · have hh:=(totalDegree_coeff_finSuccEquiv_add_le B i h).trans hB
      change (P.coeff i).totalDegree+i≤2 at hh
      omega
  refine ⟨E,L,by simpa [E] using hc 0 (by decide),?_,?_⟩
  · dsimp [L]
    apply (totalDegree_add _ _).trans
    apply max_le
    · exact (totalDegree_rename_le _ _).trans (hc 1 (by decide))
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_X]
      have hh:=(totalDegree_rename_le Fin.succ (P.coeff 2)).trans (hc 2 (by decide))
      omega
  · apply (finSuccEquiv K 2).injective
    rw [map_add,map_mul,finSuccEquiv_X_zero,finSuccEquiv_rename_succ,show L=rename Fin.succ (P.coeff 1)+X 0*rename Fin.succ (P.coeff 2) from rfl,
      map_add,map_mul,finSuccEquiv_X_zero,finSuccEquiv_rename_succ,finSuccEquiv_rename_succ]
    change P=Polynomial.C (P.coeff 0)+Polynomial.X*(Polynomial.C (P.coeff 1)+Polynomial.X*Polynomial.C (P.coeff 2))
    calc
      _=∑ i∈range 3,Polynomial.C (P.coeff i)*Polynomial.X^i := P.as_sum_range_C_mul_X_pow' hd
      _=_ := by simp [sum_range_succ]; ring

theorem normalize (B C':MvPolynomial (Fin 3) K)
    (hB:B.totalDegree≤2) (hC:C'.totalDegree≤3) (h2:(2:K)≠0) :
    ∃ (E:MvPolynomial (Fin 2) K) (L D:MvPolynomial (Fin 3) K),
      E.totalDegree≤2 ∧ L.totalDegree≤1 ∧ D.totalDegree≤3 ∧
      ∀ r u v t:K, r*(t-eval ![r,u,v] L/2)^2+
        (t-eval ![r,u,v] L/2)*eval ![r,u,v] B+eval ![r,u,v] C'=
        r*t^2+t*eval ![u,v] E+eval ![r,u,v] D := by
  obtain ⟨E,L,hE,hL,hBE⟩:=quadratic_base_split B hB
  let Q : MvPolynomial (Fin 3) K:=rename Fin.succ E
  let D:= C'- C ((2:K)⁻¹)*(Q*L) - C ((2:K)⁻¹)^2*(X 0*L^2)
  refine ⟨E,L,D,hE,hL,?_,?_⟩
  · have hQ:Q.totalDegree≤2:=by exact (totalDegree_rename_le _ _).trans hE
    dsimp [D]
    apply (totalDegree_sub _ _).trans
    refine max_le ?_ ?_
    · apply (totalDegree_sub _ _).trans
      apply max_le hC
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,zero_add]
      exact (totalDegree_mul _ _).trans (by omega)
    · apply (totalDegree_mul _ _).trans
      have hzero: ((C ((2:K)⁻¹):MvPolynomial (Fin 3) K)^2).totalDegree≤0:=by
        exact (totalDegree_pow _ _).trans (by simp)
      have hpow := (totalDegree_pow L 2).trans (Nat.mul_le_mul_left 2 hL)
      have hx := totalDegree_mul (X (0:Fin 3)) (L^2)
      simp only [totalDegree_X] at hx
      omega
  · intro r u v t
    rw [hBE]
    simp [D,Q,eval_rename,Function.comp_def]
    field_simp [h2]
    ring
end Green68SmoothQuadraticShear

namespace Green68SmoothChartShearTransport
open MvPolynomial Finset
open scoped Classical
variable {K:Type*} [Field K]

theorem eval_affine_line (L:MvPolynomial (Fin 3) K) (hL:L.totalDegree≤1) (x v:Fin 3→K) (t:K) :
    eval (x+t•v) L = eval x L + t*(eval v L-eval 0 L) := by
  classical
  rw [L.as_sum]
  simp only [map_sum]
  rw [←sum_sub_distrib, mul_sum, ←sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  have hd := (le_totalDegree hm).trans hL
  have hsum : m.sum (fun _ n=>n) = 0 ∨ m.sum (fun _ n=>n)=1 := by omega
  rcases hsum with hz|hone
  · have hm0:m=0 := by
      ext i
      have hh : m i ≤ m.sum (fun _ n=>n) := by
        rw [Finsupp.sum_fintype _ _ (fun _=>rfl)]
        exact Finset.single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ i)
      simp; omega
    subst m
    simp
  · obtain ⟨i,rfl⟩ := (Finsupp.sum_eq_one_iff m).mp hone
    simp [eval_monomial, Finsupp.prod_single_index, Pi.add_apply, Pi.smul_apply,constantCoeff_eq]
    ring

def base (x:Fin 4→K) : Fin 3→K := ![x 0,x 2,x 3]

noncomputable def shear (L:MvPolynomial (Fin 3) K) : (Fin 4→K) ≃ (Fin 4→K) where
  toFun x := ![x 0,x 1+eval (base x) L/2,x 2,x 3]
  invFun x := ![x 0,x 1-eval (base x) L/2,x 2,x 3]
  left_inv x := by funext i; fin_cases i <;> simp [base] <;> ring
  right_inv x := by funext i; fin_cases i <;> simp [base] <;> ring

noncomputable def dir (L:MvPolynomial (Fin 3) K) (v:Fin 4→K) : Fin 4→K :=
  ![v 0,v 1-(eval (base v) L-eval 0 L)/2,v 2,v 3]

theorem shear_inv_line (L:MvPolynomial (Fin 3) K) (hL:L.totalDegree≤1) (x v:Fin 4→K) (t:K) :
    (shear L).symm (x+t•v)=(shear L).symm x+t•dir L v := by
  have hb : base (x+t•v)=base x+t•base v := by funext i; fin_cases i <;> rfl
  funext i; fin_cases i <;> simp [shear,dir,Pi.add_apply,Pi.smul_apply]
  rw [hb,eval_affine_line L hL,eval_zero]
  ring

theorem dir_ne_zero (L:MvPolynomial (Fin 3) K) (v:Fin 4→K) (hv:v≠0) :
    dir L v≠0 := by
  intro h
  have h0 : v 0=0 := by simpa [dir] using congrFun h 0
  have h2 : v 2=0 := by simpa [dir] using congrFun h 2
  have h3 : v 3=0 := by simpa [dir] using congrFun h 3
  have hb : base v=0 := by funext i; fin_cases i <;> simp [base,h0,h2,h3]
  have h1 : v 1=0 := by simpa [dir,hb] using congrFun h 1
  exact hv (by funext i; fin_cases i <;> simp [h0,h1,h2,h3])

theorem transport (L:MvPolynomial (Fin 3) K) (hL:L.totalDegree≤1)
    (B:Finset (Fin 4→K))
    (cap:∀ S⊆B,S.card=3→¬Collinear K (S:Set (Fin 4→K)))
    (f g:(Fin 4→K)→K) (hmodel:∀ y,g y=f ((shear L).symm y))
    (hz:∀ x∈B,f x=0)
    (hl:∀ x∈B,∀ v:Fin 4→K,v≠0→∃ t:K,f (x+t•v)≠0) :
    ∃ V:Finset (Fin 4→K), V.card=B.card ∧
      (∀ S⊆V,S.card=3→¬Collinear K (S:Set (Fin 4→K))) ∧
      (∀ y∈V,g y=0) ∧
      (∀ y∈V,∀ v:Fin 4→K,v≠0→∃ t:K,g (y+t•v)≠0) := by
  classical
  refine ⟨B.map (shear L).toEmbedding,by simp,?_,?_,?_⟩
  · exact Green68ProjectiveChartLossBound.affine_equiv_cap _ _ (shear_inv_line L hL) B cap
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    simpa [hmodel] using hz x hx
  · intro y hy v hv
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    obtain ⟨t,ht⟩:=hl x hx (dir L v) (dir_ne_zero L v hv)
    refine ⟨t,?_⟩
    rw [hmodel,shear_inv_line L hL]
    simp only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
    exact ht

end Green68SmoothChartShearTransport


/-! Smooth projective reciprocal chart and affine shear: normalization of
a line-free cubic cap to r t²+P(u,v)t+Q(r,u,v), with loss ≤2p².
Credit @eetswa7, agents regular_high, smooth_chart_basis, smooth_chart_polynomial,
smooth_chart_shear and root. Complete normalization theorem. -/
namespace Green68SmoothNormalizationAssembly
open MvPolynomial Finset Green68SmoothQuadraticChart Green68HomogenizeSingularBridge
open Green68GeneralProjectiveChart
open scoped Classical

theorem normalization (p:ℕ) [Fact p.Prime] (hp:3<p)
    (F:MvPolynomial (Fin 4) (ZMod p)) (hF:F.totalDegree≤3)
    (B:Finset (Fin 4→ZMod p))
    (cap:∀ T⊆B,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→ZMod p)))
    (hzero:∀ x∈B,eval x F=0)
    (hline:∀ x∈B,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,eval (x+s•v) F≠0)
    (hder:∀ x∈B,eval x (pderiv 0 F)≠0) :
    ∃ (V:Finset (Fin 4→ZMod p)) (P:MvPolynomial (Fin 2) (ZMod p))
      (Q:MvPolynomial (Fin 3) (ZMod p)),
      B.card≤V.card+2*p^2 ∧
      (∀ T⊆V,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→ZMod p))) ∧
      P.totalDegree≤2 ∧ Q.totalDegree≤3 ∧
      let model:=fun (y:Fin 4→ZMod p)=>
        y 0*(y 1)^2+y 1*eval ![y 2,y 3] P+eval ![y 0,y 2,y 3] Q
      (∀ y∈V,model y=0) ∧
      (∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,model (y+s•v)≠0) := by
  classical
  by_cases hB : B.Nonempty
  · obtain ⟨a,ha⟩:=hB
    let g:=fun i:Fin 4=>eval a (pderiv i F)
    have hg0:g 0≠0:=hder a ha
    let H:=translated a F
    have hH:H.totalDegree≤3:=(translated_degree a F).trans hF
    have hH0:eval 0 H=0:=by dsimp [H]; rw [translated_eval,add_zero];exact hzero a ha
    have hg (i:Fin 4):g i=eval 0 (pderiv i H):=by
      dsimp [g,H]
      rw [translated_pderiv,translated_eval,add_zero]
    let L:=chartLinear a g hg0
    let G:=quadF g H
    let Hnew:=fun W:Fin 5→ZMod p=>eval (newLin g W) (homogenize3 H)
    have hscale (c:ZMod p)(W:Fin 5→ZMod p):Hnew (c•W)=c^3*Hnew W:=by
      dsimp [Hnew]
      rw [newLin_scale]
      simpa using Green68ConjugateBasis.homogeneous_eval₂_scale (RingHom.id (ZMod p))
        (homogenize3 H) (homogenize3_hom H) c (newLin g W)
    have hFbridge (x:Fin 4→ZMod p):eval x F=Hnew (L (hom x)):=by
      dsimp [Hnew,L,hom]
      rw [newLin_chart,homogenize3_affine_eval H hH]
      change eval x F=eval (x-a) (translated a F)
      rw [translated_eval]
      congr 1
      abel
    have hGbridge (y:Fin 4→ZMod p):eval y G=Hnew (hom y):=by
      exact (hom_new_eval H hH0 g hg hg0 y).symm
    obtain ⟨A,hAcap,hcard,hAz,hAl⟩:=
      Green68SmoothChartTransport.transport_homogeneous p hp L F G hF Hnew hscale hFbridge hGbridge B cap hzero hline
    have h2:(2:ZMod p)≠0:=by
      intro hh
      have hdvd:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hh)
      have hle:p≤2:=Nat.le_of_dvd (by decide) hdvd
      omega
    obtain ⟨P,E,Q,hP,hE,hQ,heq⟩:=
      Green68SmoothQuadraticShear.normalize (quadB g H) (quadC g H) (quadB_degree g H) (quadC_degree g H) h2
    let model:=fun (y:Fin 4→ZMod p)=>
        y 0*(y 1)^2+y 1*eval ![y 2,y 3] P+eval ![y 0,y 2,y 3] Q
    have hmodel (y:Fin 4→ZMod p):model y=eval ((Green68SmoothChartShearTransport.shear E).symm y) G:=by
      dsimp [model,G]
      rw [quadF_eval]
      simpa [Green68SmoothChartShearTransport.shear,Green68SmoothChartShearTransport.base] using
        (heq (y 0) (y 2) (y 3) (y 1)).symm
    obtain ⟨V,hVA,hVcap,hVz,hVl⟩:=
      Green68SmoothChartShearTransport.transport E hE A hAcap (fun x=>eval x G) model hmodel hAz hAl
    exact ⟨V,P,Q,by omega,hVcap,hP,hQ,hVz,hVl⟩
  · have hbe:B=∅:=not_nonempty_iff_eq_empty.mp hB
    refine ⟨∅,0,0,?_,?_,by simp,by simp,?_,?_⟩
    · simp [hbe]
    · simp
    · simp
    · simp
end Green68SmoothNormalizationAssembly

theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := Green68SmoothNormalizationAssembly.normalization
