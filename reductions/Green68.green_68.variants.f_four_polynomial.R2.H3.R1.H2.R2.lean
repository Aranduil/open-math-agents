import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1
import Mathlib


-- Credit @eetswa7 with OpenAI Dot agents.
-- Lemma-only adaptation of the verified affine singular chart, using the
-- same projective coordinate swap but WITHOUT a line-free assumption.
-- Source: https://github.com/eetswa7/open-math-agents/blob/5a46294750540ca7b6283c426d8b3a759078e0d4/research/Green68ProjectiveSingularModelBoundExactFC.lean
namespace Green68OfficialAffineCore
open MvPolynomial Finset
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

theorem bind_affine_degree_le {σ τ:Type*} (g : σ→MvPolynomial τ K)
    (hg : ∀ i,(g i).totalDegree  ≤  1) (P:MvPolynomial σ K) :
    (bind₁ g P).totalDegree  ≤  P.totalDegree := by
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

theorem support_at_singular_origin (F : MvPolynomial (Fin 4) K)
    (h0 : eval 0 F=0) (h1 : ∀ i,eval 0 (pderiv i F)=0)
    {m : Fin 4→₀ ℕ} (hm : m∈F.support) : 2  ≤   m.degree := by
  by_contra! h
  have hn : m.degree=0 ∨ m.degree=1 := by omega
  rcases hn with hzero|hone
  · have hz := (Finsupp.degree_eq_zero_iff m).mp hzero
    subst m
    rw [eval_zero,constantCoeff_eq] at h0
    exact (mem_support_iff.mp hm) h0
  · change m.sum (fun _ n=>n)=1 at hone
    obtain ⟨i,rfl⟩ := (Finsupp.sum_eq_one_iff m).mp hone
    have hh := h1 i
    rw [eval_zero,constantCoeff_eq,coeff_pderiv] at hh
    simp at hh
    exact (mem_support_iff.mp hm) hh


theorem translate_singular (a : Fin 4 → K) (F : MvPolynomial (Fin 4) K)
    (ha : eval a F=0) (hs : ∀ i,eval a (pderiv i F)=0) :
    let H := bind₁ (fun i=>C (a i)+X i) F
    H.totalDegree   ≤   F.totalDegree ∧ (∀ m∈H.support,2   ≤   m.degree) ∧
      (∀ x : Fin 4→K, eval x H=(eval) (a+x) F) := by
  let translated := fun P : MvPolynomial (Fin 4) K => bind₁ (fun i=>C (a i)+X i) P
  change (translated F).totalDegree   ≤   F.totalDegree ∧ _ ∧ _
  have translated_degree (P : MvPolynomial (Fin 4) K) :
      (translated P).totalDegree   ≤   P.totalDegree := by
    apply bind_affine_degree_le
    intro i
    exact (totalDegree_add _ _).trans (by simp)
  have translated_eval (x : Fin 4 → K) (P : MvPolynomial (Fin 4) K) :
      eval x (translated P) = (eval) (a+x) P := by
    change eval₂Hom (RingHom.id K) x _ = _
    dsimp only [translated]
    rw [eval₂Hom_bind₁]
    change (eval) (fun i=>eval x (C (a i)+X i)) P = _
    congr 2
    funext i
    simp
  have translated_pderiv (P : MvPolynomial (Fin 4) K) (i : Fin 4) :
      pderiv i (translated P) = translated (pderiv i P) := by
    classical
    induction P using MvPolynomial.induction_on with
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
  refine ⟨translated_degree F,?_,fun x=>translated_eval x F⟩
  intro m hm
  apply support_at_singular_origin _ _ _ hm
  · rw [translated_eval,add_zero]
    exact ha
  · intro i
    rw [translated_pderiv,translated_eval,add_zero]
    exact hs i

theorem support_degree_sum4 (F : MvPolynomial (Fin 4) K) (hF : F.totalDegree  ≤  3)
    {m : Fin 4→₀ ℕ} (hm : m∈F.support) : m 0+m 1+m 2+m 3  ≤  3 := by
  have h := (le_totalDegree hm).trans hF
  change m.degree  ≤  3 at h
  simpa [Finsupp.degree_eq_sum,Fin.sum_univ_four] using h


theorem chart_poly_at_singular_origin (F : MvPolynomial (Fin 4) K)
    (hF : F.totalDegree   ≤   3) (hmin : ∀ m∈F.support,2   ≤   m.degree) :
    let G := ∑ m∈F.support, monomial
      (Finsupp.equivFunOnFinite.symm ![m 0,3-m.degree,m 2,m 3]) (F.coeff m)
    G.totalDegree   ≤   3 ∧ G.degreeOf 1   ≤   1 ∧
      ∀ x : Fin 4→K, x 1≠0 →
        x 1^3*(eval) (![x 0/x 1,(x 1)⁻¹,x 2/x 1,x 3/x 1]) G=eval x F := by
  classical
  let chartExp4 := fun m : Fin 4→₀ ℕ =>
    Finsupp.equivFunOnFinite.symm ![m 0,3-m.degree,m 2,m 3]
  let G := ∑ m∈F.support,monomial (chartExp4 m) (F.coeff m)
  let chartSwap := fun x : Fin 4→K => ![x 0/x 1,(x 1)⁻¹,x 2/x 1,x 3/x 1]
  change G.totalDegree   ≤   3 ∧ G.degreeOf 1   ≤   1 ∧
    ∀ x : Fin 4→K,x 1≠0→x 1^3*(eval) (chartSwap x) G=eval x F
  refine ⟨?_,?_,?_⟩
  · unfold G
    apply totalDegree_finsetSum_le
    intro m hm
    apply (totalDegree_monomial_le _ _).trans
    have hd := support_degree_sum4 F hF hm
    simp [chartExp4,Finsupp.sum_fintype,Finsupp.degree_eq_sum,Fin.sum_univ_four]
    omega
  · unfold G
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro m hm
    rw [degreeOf_monomial_eq _ _ (mem_support_iff.mp hm)]
    have h := hmin m hm
    simp [chartExp4]
    omega
  · intro x hx
    dsimp only [G]
    rw [map_sum,eval_eq',Finset.mul_sum]
    apply sum_congr rfl
    intro m hm
    have hd := support_degree_sum4 F hF hm
    have he : m.degree=m 0+m 1+m 2+m 3 := by simp [Finsupp.degree_eq_sum,Fin.sum_univ_four]
    rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
    simp [chartExp4,chartSwap,Fin.prod_univ_four,div_pow,inv_pow]
    field_simp [hx]
    have hpow' : x 1^(m 0)*x 1^(3-m.degree)*x 1^(m 2)*x 1^(m 3)*x 1^(m 1)=x 1^3 := by
      simp only [← pow_add]
      congr 1
      omega
    linear_combination -(F.coeff m*x 0^(m 0)*x 2^(m 2)*x 3^(m 3))*hpow'


theorem chart_swap_cap [DecidableEq K] (B : Finset (Fin 4→K))
    (cap : ∀ S⊆B,S.card=3 → ¬ Collinear K (S : Set (Fin 4→K)))
    (hchart : ∀ x∈B,x 1≠0) :
    let f := fun x : Fin 4→K => ![x 0/x 1,(x 1)⁻¹,x 2/x 1,x 3/x 1]
    (B.image f).card=B.card ∧
      (∀ S⊆B.image f,S.card=3 → ¬ Collinear K (S : Set (Fin 4→K))) := by
  classical
  let chartSwap := fun x : Fin 4→K => ![x 0/x 1,(x 1)⁻¹,x 2/x 1,x 3/x 1]
  let chartDir := fun (a v : Fin 4→K) =>
    ![v 0-a 0*(v 1/a 1),-(v 1/a 1),v 2-a 2*(v 1/a 1),v 3-a 3*(v 1/a 1)]
  have chartSwap_nonzero (y : Fin 4→K) (hy : y 1≠0) :
      chartSwap y 1≠0 := by simp [chartSwap,hy]

  have chartSwap_involutive (y : Fin 4→K) (hy : y 1≠0) :
      chartSwap (chartSwap y)=y := by
    funext i
    fin_cases i <;> simp [chartSwap,div_inv_eq_mul,hy]

  have chartSwap_inj (x y : Fin 4→K) (hx : x 1≠0) (hy : y 1≠0)
      (h : chartSwap x=chartSwap y) : x=y := by
    rw [← chartSwap_involutive x hx,← chartSwap_involutive y hy,h]

  have chartSwap_along_line (a v : Fin 4→K) (s : K)
      (ha : a 1≠0) (hs : (a+s • v) 1≠0) :
      chartSwap (a+s • v) =
        chartSwap a + (s/(a+s • v) 1) • chartDir a v := by
    have hs' : a 1+s*v 1≠0 := hs
    funext i
    fin_cases i <;> simp [chartSwap,chartDir] <;>
      field_simp [ha,hs'] <;> ring

  have chartSwap_collinear (S : Set (Fin 4→K))
      (hchart : ∀ x∈S,x 1≠0) (hcol : Collinear K S) :
      Collinear K (chartSwap '' S) := by
    classical
    rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simpa using hcol
    · rw [collinear_iff_of_mem ha] at hcol
      obtain ⟨v,hv⟩ := hcol
      apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
      refine ⟨chartSwap a,chartDir a v,?_⟩
      intro y hy
      obtain ⟨x,hx,rfl⟩ := hy
      obtain ⟨s,hs⟩ := hv x hx
      change x=s • v+a at hs
      have hx' : x=a+s • v := by simpa [add_comm] using hs
      rw [hx'] at hx
      refine ⟨s/(a+s • v) 1,?_⟩
      change chartSwap x=(s/(a+s • v) 1) • chartDir a v+chartSwap a
      rw [hx',chartSwap_along_line a v s (hchart a ha) (hchart _ hx),add_comm]

  have chartSwap_preserves_cap (B : Finset (Fin 4→K))
      (cap : ∀ S⊆B,S.card=3 → ¬ Collinear K (S : Set (Fin 4→K)))
      (hchart : ∀ x∈B,x 1≠0) :
      ∀ S⊆B.image chartSwap,S.card=3 → ¬ Collinear K (S : Set (Fin 4→K)) := by
    classical
    intro S hS hcard hcol
    have hS1 : ∀ y∈S,y 1≠0 := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hS hy)
      exact chartSwap_nonzero x (hchart x hx)
    let T := S.image chartSwap
    have hT : T⊆B := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hS hy)
      simpa [chartSwap_involutive x (hchart x hx)] using hx
    have hinj : Set.InjOn chartSwap (S : Set (Fin 4→K)) := fun x hx y hy h=>
      chartSwap_inj x y (hS1 x hx) (hS1 y hy) h
    have hTcard : T.card=3 := (card_image_of_injOn hinj).trans hcard
    apply cap T hT hTcard
    rw [Finset.coe_image]
    exact chartSwap_collinear (S : Set (Fin 4→K)) hS1 hcol

  have chartSwap_card (B : Finset (Fin 4→K)) (hchart : ∀ x∈B,x 1≠0) :
      (B.image chartSwap).card=B.card :=
    card_image_of_injOn (fun x hx y hy h=>chartSwap_inj x y (hchart x hx) (hchart y hy) h)

  exact ⟨chartSwap_card B hchart,chartSwap_preserves_cap B cap hchart⟩

theorem hyperplane_card_le (B : Finset (Fin 4→K)) [Fintype K] [DecidableEq K]
    (cap : ∀ T⊆B,T.card=3→¬Collinear K (T:Set (Fin 4→K))) (a : K) :
    (B.filter fun (x:Fin 4→K)=>x 1=a).card   ≤   2*(Fintype.card K)^2 := by
  classical
  let V := B.filter fun x=>x 1=a
  have hf (w:K×K) : (V.filter fun x=>(x 0,x 2)=w).card  ≤  2 := by
    let U := V.filter fun x=>(x 0,x 2)=w
    change U.card  ≤  2
    by_contra! h
    obtain ⟨T,hTU,hT⟩ := exists_subset_card_eq (by omega : 3  ≤  U.card)
    apply cap T (hTU.trans ((filter_subset _ _).trans (filter_subset _ _))) hT
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2
      ⟨![w.1,a,w.2,0],![0,0,0,1],?_⟩
    intro z hz
    have hz' := hTU hz
    have hzU := (mem_filter.mp hz').2
    have h0 : z 0=w.1 := congrArg Prod.fst hzU
    have h2 : z 2=w.2 := congrArg Prod.snd hzU
    have h1 := (mem_filter.mp (mem_filter.mp hz').1).2
    refine ⟨z 3,?_⟩
    funext i
    fin_cases i <;> simp [h0,h1,h2]
  change V.card  ≤  _
  rw [show V.card=∑ w:K×K,(V.filter fun x=>(x 0,x 2)=w).card from
    card_eq_sum_card_fiberwise (f:=fun x:Fin 4→K=>(x 0,x 2)) (t:=univ) (fun x hx=>mem_univ _)]
  calc
    _   ≤   ∑ _w:K×K,2 := sum_le_sum (fun w hw=>hf w)
    _ = _ := by simp [pow_two,mul_comm,mul_left_comm]


/-- The polynomial translation is invertible, in particular nonzero polynomials
do not become zero. -/
lemma translated_nonzero (a : Fin 4→K) (F : MvPolynomial (Fin 4) K)
    (hnz : F≠0) : bind₁ (fun i=>C (a i)+X i) F≠0 := by
  intro h
  have hc : bind₁ (fun i:Fin 4=>C (-a i)+X i) (bind₁ (fun i=>C (a i)+X i) F)=F := by
    rw [bind₁_bind₁]
    have he : (fun i:Fin 4=>bind₁ (fun j:Fin 4=>C (-a j)+X j) (C (a i)+X i))=X := by
      funext i
      rw [map_add,bind₁_C_right,bind₁_X_right]
      rw [←add_assoc,←map_add,add_neg_cancel,map_zero,zero_add]
    rw [he,bind₁_X_left]
    rfl
  rw [h,map_zero] at hc
  exact hnz hc.symm

/-- Swapping the homogenizing coordinate with coordinate 1 is injective
on all monomial exponents of total degree at most three. -/
lemma chart_poly_nonzero (H : MvPolynomial (Fin 4) K) (hnz : H≠0)
    (hdeg : H.totalDegree ≤ 3) :
    (∑ m∈H.support, monomial (Finsupp.equivFunOnFinite.symm ![m 0,3-m.degree,m 2,m 3]) (H.coeff m))≠0 := by
  classical
  let e (m : Fin 4→₀ ℕ) : Fin 4→₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0,3-m.degree,m 2,m 3]
  have hinj : Set.InjOn e (H.support : Set (Fin 4→₀ ℕ)) := by
    intro m hm n hn he
    have dm : m.degree  ≤  3 := (le_totalDegree hm).trans hdeg
    have dn : n.degree  ≤  3 := (le_totalDegree hn).trans hdeg
    have h0 := DFunLike.congr_fun he 0
    have h1 := DFunLike.congr_fun he 1
    have h2 := DFunLike.congr_fun he 2
    have h3 := DFunLike.congr_fun he 3
    simp [e] at h0 h1 h2 h3
    have hmdeg : m.degree=m 0+m 1+m 2+m 3 := by simp [Finsupp.degree_eq_sum,Fin.sum_univ_four]
    have hndeg : n.degree=n 0+n 1+n 2+n 3 := by simp [Finsupp.degree_eq_sum,Fin.sum_univ_four]
    have he1:m 1=n 1 := by omega
    ext i
    fin_cases i <;> assumption
  obtain ⟨m,hm⟩:=(support_nonempty.mpr hnz : H.support.Nonempty)
  intro h
  change (∑ n∈H.support, monomial (e n) (H.coeff n))=0 at h
  have hc := congrArg (coeff (e m)) h
  rw [coeff_sum,coeff_zero,Finset.sum_eq_single m] at hc
  · exact (mem_support_iff.mp hm) (by simpa [coeff_monomial] using hc)
  · intro n hn hnm
    have hen : e n≠e m :=fun he=>hnm (hinj hn hm he)
    simp [coeff_monomial,hen]
  · exact fun h=>False.elim (h hm)


theorem affine_singular_chart_core (p : ℕ) [Fact p.Prime]
    (F : MvPolynomial (Fin 4) (ZMod p)) (hnz : F≠0) (hF : F.totalDegree   ≤   3)
    (a : Fin 4→ZMod p) (ha : eval a F=0) (hs : ∀ i,eval a (pderiv i F)=0)
    (B : Finset (Fin 4→ZMod p)) (cap : Green68.MeetsLinesInAtMost 2 B)
    (hz : ∀ x∈B,eval x F=0) :
    ∃ (A : Finset (Fin 4→ZMod p)) (G : MvPolynomial (Fin 4) (ZMod p)),
      B.card   ≤   A.card+2*p^2 ∧ G≠0 ∧ G.totalDegree   ≤   3 ∧ G.degreeOf 1   ≤   1 ∧
      Green68.MeetsLinesInAtMost 2 A ∧ (∀ x∈A,eval x G=0) := by
  classical
  let T := B.filter fun x=>x 1≠a 1
  let E : (Fin 4→ZMod p) ≃ (Fin 4→ZMod p) := {
    toFun := fun x=>x-a
    invFun := fun x=>a+x
    left_inv := by intro x; ext j; change a j+(x j-a j)=x j; ring
    right_inv := by intro x; ext j; change a j+x j-a j=x j; ring }
  let U := T.map E.toEmbedding
  let swap := fun x : Fin 4→ZMod p => ![x 0/x 1,(x 1)⁻¹,x 2/x 1,x 3/x 1]
  let A := U.image swap
  let H := bind₁ (fun i=>C (a i)+X i) F
  let G := ∑ m∈H.support,monomial
    (Finsupp.equivFunOnFinite.symm ![m 0,3-m.degree,m 2,m 3]) (H.coeff m)
  obtain ⟨hHdeg,hHmin,hHeval⟩ := translate_singular a F ha hs
  have hH : H.totalDegree   ≤   3 := hHdeg.trans hF
  obtain ⟨hG,hGi,hGeval⟩ := chart_poly_at_singular_origin H hH hHmin
  have hu (x : Fin 4→ZMod p) (hx : x∈U) : x 1≠0 := by
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
    have hne := (mem_filter.mp hz).2
    change z 1-a 1≠0
    exact sub_ne_zero.mpr hne
  have hsym : ∀ x v (t:ZMod p), E.symm (x+t•v)=E.symm x+t•v := by
    intro x v t
    change a+(x+t•v)=(a+x)+t•v
    abel
  have hUc : Green68.MeetsLinesInAtMost 2 U :=
    affine_equiv_cap E id (by simpa using hsym) T
      (fun S hS hcard=>cap S (hS.trans (filter_subset _ _)) hcard)
  have hUzero : ∀ x∈U,eval x H=0 := by
    intro x hx
    obtain ⟨z,hz',rfl⟩ := mem_map.mp hx
    change eval (z-a) H=0
    rw [hHeval,show a+(z-a)=z by abel]
    exact hz z (mem_filter.mp hz').1
  obtain ⟨hcard,hAc⟩ := chart_swap_cap U hUc hu
  have hAcard : A.card=T.card := hcard.trans (card_map _)
  have hBcard : B.card   ≤   A.card+2*p^2 := by
    have hsplit := card_filter_add_card_filter_not (s:=B) (p:=fun x=>x 1=a 1)
    have hb := hyperplane_card_le B cap (a 1)
    simp [ZMod.card] at hb
    change _+T.card=B.card at hsplit
    omega
  have hAz : ∀ x∈A,eval x G=0 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have he := hGeval y (hu y hy)
    rw [hUzero y hy] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (hu y hy))
  have hGnz : G≠0 := chart_poly_nonzero H (translated_nonzero a F hnz) hH
  exact ⟨A,G,hBcard,hGnz,hG,hGi,hAc,hAz⟩

end Green68OfficialAffineCore

/-! Lemma-only infinity singular chart for direct official cubic reduction.
Credit @eetswa7 with OpenAI Dot agents. Refactors prior verified infinity
singularity proof without helper defs, using exact Green68 cap predicate. -/
namespace Green68InfinityReduction
open MvPolynomial Finset
variable {K:Type*} [Field K]

theorem linForm_hom (L:(Fin 4→K)→ₗ[K](Fin 4→K)) (j:Fin 4) :
    (∑ i:Fin 4,C (L (Pi.single i 1) j)*X i : MvPolynomial (Fin 4) K).IsHomogeneous 1 :=by
  apply IsHomogeneous.sum
  intro i hi
  exact isHomogeneous_C_mul_X _ _

theorem linForm_eval (L:(Fin 4→K)→ₗ[K](Fin 4→K)) (x:Fin 4→K) (j:Fin 4):
    eval x (∑ i:Fin 4,C (L (Pi.single i 1) j)*X i)=L x j:=by
  have hx : ∑ i:Fin 4,x i • (Pi.single i 1 :Fin 4→K)=x:=by
    convert Finset.univ_sum_single x using 1
    apply sum_congr rfl
    intro i hi
    ext k
    by_cases h:k=i  <;> simp [Pi.single_apply,h]
  conv_rhs=>rw [←hx]
  simp [mul_comm]

theorem linSub_eval (L:(Fin 4→K)→ₗ[K](Fin 4→K)) (F:MvPolynomial (Fin 4) K) (x:Fin 4→K):
    eval x (bind₁ (fun j=>∑ i:Fin 4,C (L (Pi.single i 1) j)*X i) F)=eval (L x) F:=by
  change eval₂Hom (RingHom.id K) x _=_
  rw [eval₂Hom_bind₁]
  change eval (fun j=>eval x (∑ i:Fin 4,C (L (Pi.single i 1) j)*X i)) F=_
  have he:(fun j:Fin 4=>eval x (∑ i:Fin 4,C (L (Pi.single i 1) j)*X i))=L x:=funext (linForm_eval L x)
  rw [he]

theorem linSub_hom (L:(Fin 4→K)→ₗ[K](Fin 4→K)) {F:MvPolynomial (Fin 4) K} {n:ℕ}
    (hF:F.IsHomogeneous n):
    (bind₁ (fun j=>∑ i:Fin 4,C (L (Pi.single i 1) j)*X i) F).IsHomogeneous n:=by
  change (aeval (fun j=>∑ i:Fin 4,C (L (Pi.single i 1) j)*X i) F).IsHomogeneous n
  simpa using hF.aeval _ (linForm_hom L)

theorem linSub_deriv_eval (L:(Fin 4→K)→ₗ[K](Fin 4→K)) (F:MvPolynomial (Fin 4) K)
    (x:Fin 4→K) (i:Fin 4):
    eval x (pderiv i (bind₁ (fun j=>∑ k:Fin 4,C (L (Pi.single k 1) j)*X k) F))=
      ∑ j:Fin 4,L (Pi.single i 1) j*eval (L x) (pderiv j F):=by
  classical
  let g (j:Fin 4):MvPolynomial (Fin 4) K:=∑ k:Fin 4,C (L (Pi.single k 1) j)*X k
  have hge(j:Fin 4):eval x (g j)=L x j:=linForm_eval L x j
  have hbe (F:MvPolynomial (Fin 4) K):eval x (bind₁ g F)=eval (L x) F:=linSub_eval L F x
  change eval x (pderiv i (bind₁ g F))=_
  induction F using MvPolynomial.induction_on with
  | C c=>simp
  | add f g hf hg=>simp [map_add,mul_add,sum_add_distrib] at hf hg ⊢;rw [hf,hg]
  | mul_X f j hf=>
    have h:bind₁ g (f*X j)=bind₁ g f*g j:=by simp
    rw [h,pderiv_mul,map_add,map_mul,map_mul,hf,hge,hbe]
    have hd:pderiv i (g j)=C (L (Pi.single i 1) j):=by
      simp only [g,map_sum,pderiv_C_mul,pderiv_X]
      rw [sum_eq_single i]
      · simp
      · intro k hk hki;simp [Pi.single_eq_of_ne hki]
      · simp
    rw [hd,eval_C]
    simp only [pderiv_mul,map_add,map_mul,eval_X,mul_add,sum_add_distrib]
    rw [sum_mul]
    have hs:∑ j':Fin 4,L (Pi.single i 1) j'*(eval (L x) f*eval (L x) (pderiv j' (X j)))=
        L (Pi.single i 1) j*eval (L x) f:=by
      rw [sum_eq_single j]
      · simp
      · intro k hk hkj;simp [pderiv_X_of_ne (Ne.symm hkj)]
      · simp
    rw [hs]
    congr 1
    · apply sum_congr rfl;intro k hk;ring
    · ring

theorem eval_axis_hom {G : MvPolynomial (Fin 4) K} {n : ℕ} (hG : G.IsHomogeneous n) (i : Fin 4) :
    eval (Pi.single i 1) G = coeff (Finsupp.single i n) G := by
  classical
  rw [eval_eq]
  have hz (m : Fin 4→₀ℕ) (hm : m∈G.support) (hne : m≠Finsupp.single i n) :
      G.coeff m * (∏ j∈m.support, (Pi.single i (1:K)) j ^ m j)=0 := by
    have hd : m.degree=n := by rw [Finsupp.degree_eq_weight_one]; exact hG (mem_support_iff.mp hm)
    have hb : ∃ j, j≠i ∧ m j≠0 := by
      by_contra! hn
      apply hne
      have hsum : m.degree=m i := by
        rw [Finsupp.degree_eq_sum]
        exact sum_eq_single i (fun j hj hji=>hn j hji) (by simp)
      ext j
      by_cases hj:j=i
      · subst j; simp [← hd,hsum]
      · simp [Finsupp.single_eq_of_ne hj,hn j hj]
    obtain ⟨j,hji,hj⟩:=hb
    have hj' : j∈m.support:=Finsupp.mem_support_iff.mpr hj
    rw [prod_eq_zero hj' (by simp [Pi.single_eq_of_ne hji,hj]),mul_zero]
  rw [sum_eq_single (Finsupp.single i n)]
  · by_cases hn:n=0
    · subst n; simp
    · simp [Finsupp.support_single _ hn]
  · exact hz
  · intro hm; simp [notMem_support_iff.mp hm]

theorem hom_degree_axis_le_one (G : MvPolynomial (Fin 4) K) (i : Fin 4)
    (hG : G.IsHomogeneous 3) (hv : eval (Pi.single i 1) G=0)
    (hd : ∀ j, eval (Pi.single i 1) (pderiv j G)=0) :
    G.degreeOf i ≤ 1 := by
  apply degreeOf_le_iff.mpr
  intro m hm
  have hn : m.degree=3 := by rw [Finsupp.degree_eq_weight_one]; exact hG (mem_support_iff.mp hm)
  by_contra! hmi
  have hsum : (∑ j : Fin 4, m j)=3 := by
    simpa [Finsupp.degree_eq_sum,Finsupp.sum_fintype] using hn
  have hle : m i ≤ 3 := (single_le_sum (fun j hj=>Nat.zero_le (m j)) (mem_univ i)).trans_eq hsum
  have hcases : m i=3 ∨ m i=2 := by omega
  rcases hcases with hi|hi
  · have hms : m=Finsupp.single i 3 := by
      ext j
      by_cases hj:j=i
      · subst j; simp [hi]
      · have hpair : m i + m j ≤ 3 := by
          rw [← hsum]
          calc
            m i+m j = ∑ k∈({i,j}:Finset (Fin 4)),m k := (sum_pair (Ne.symm hj)).symm
            _  ≤  ∑ k:Fin 4,m k := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
        simp [Finsupp.single_eq_of_ne hj,show m j=0 by omega]
    rw [hms] at hm
    exact mem_support_iff.mp hm ((eval_axis_hom hG i).symm.trans hv)
  · let r := m - Finsupp.single i 2
    have hr : Finsupp.single i 2 ≤ m := by
      intro j; by_cases hj:j=i  <;> simp [hj,hi]
    have hsplit : r+Finsupp.single i 2=m := tsub_add_cancel_of_le hr
    have hrdeg : r.degree=1 := by
      have hd := congrArg Finsupp.degree hsplit
      simp [map_add, Finsupp.degree_single,hn] at hd
      omega
    have hr1 : r.sum (fun _ a=>a)=1 := by exact hrdeg
    obtain ⟨j,hj⟩:= (Finsupp.sum_eq_one_iff r).mp hr1
    have hji : j≠i := by
      intro h; subst j
      have h' := congrArg (fun u : Fin 4→₀ℕ=>u i) hj
      simp [r,hi] at h'
    have hp := eval_axis_hom (hG.pderiv (i:=j)) i
    rw [hd j] at hp
    norm_num at hp
    rw [coeff_pderiv] at hp
    have hm' : Finsupp.single i 2 + Finsupp.single j 1=m := by simpa [hj,add_comm] using hsplit
    rw [hm'] at hp
    simp [Finsupp.single_eq_of_ne hji] at hp
    exact mem_support_iff.mp hm hp.symm

theorem hom_quad_axis_le_one (G : MvPolynomial (Fin 4) K) (i : Fin 4)
    (hG : G.IsHomogeneous 2) (hv : eval (Pi.single i 1) G=0) :
    G.degreeOf i ≤ 1 := by
  apply degreeOf_le_iff.mpr
  intro m hm
  by_contra! hmi
  have hn : m.degree=2 := by rw [Finsupp.degree_eq_weight_one]; exact hG (mem_support_iff.mp hm)
  have hsum : (∑ j : Fin 4, m j)=2 := by
    simpa [Finsupp.degree_eq_sum,Finsupp.sum_fintype] using hn
  have hle : m i ≤ 2 := (single_le_sum (fun j hj=>Nat.zero_le (m j)) (mem_univ i)).trans_eq hsum
  have hi : m i=2 := by omega
  have hms : m=Finsupp.single i 2 := by
    ext j
    by_cases hj:j=i
    · subst j; simp [hi]
    · have hpair : m i + m j ≤ 2 := by
        rw [← hsum]
        calc
          m i+m j = ∑ k∈({i,j}:Finset (Fin 4)),m k := (sum_pair (Ne.symm hj)).symm
          _  ≤  ∑ k:Fin 4,m k := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
      simp [Finsupp.single_eq_of_ne hj,show m j=0 by omega]
  rw [hms] at hm
  exact mem_support_iff.mp hm ((eval_axis_hom hG i).symm.trans hv)



theorem singular_direction_degree (L:(Fin 4→K)→ₗ[K](Fin 4→K))
    (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (i:Fin 4) (v:Fin 4→K) (hL:L (Pi.single i 1)=v)
    (h3:eval v (homogeneousComponent 3 F)=0)
    (hgrad:∀ j,eval v (pderiv j (homogeneousComponent 3 F))=0)
    (h2:eval v (homogeneousComponent 2 F)=0):
    let G:=bind₁ (fun j=>∑ k:Fin 4,C (L (Pi.single k 1) j)*X k) F
    G.totalDegree ≤ 3 ∧ G.degreeOf i ≤ 1:=by
  classical
  dsimp only
  let g (j:Fin 4):MvPolynomial (Fin 4) K:=∑ k:Fin 4,C (L (Pi.single k 1) j)*X k
  change (bind₁ g F).totalDegree ≤ 3 ∧ (bind₁ g F).degreeOf i ≤ 1
  have hs:∑ k∈range 4,homogeneousComponent k F=F:=by
    ext1 m
    rw [coeff_sum]
    simp only [coeff_homogeneousComponent]
    by_cases hm:m.degree < 4
    · rw [sum_eq_single_of_mem m.degree (mem_range.mpr hm)]
      · simp
      · intro j hj hne;simp [Ne.symm hne]
    · have hz:coeff m F=0:=by
        apply coeff_eq_zero_of_totalDegree_lt
        change F.totalDegree < m.degree
        omega
      simp [hz]
  have hsum:bind₁ g F=∑ k∈range 4,bind₁ g (homogeneousComponent k F):=by
    nth_rw 1 [←hs]
    simp only [map_sum]
  have hh(k:ℕ):(bind₁ g (homogeneousComponent k F)).IsHomogeneous k:=
    linSub_hom L (homogeneousComponent_isHomogeneous k F)
  rw [hsum]
  constructor
  · apply totalDegree_finsetSum_le
    intro k hk
    exact (hh k).totalDegree_le.trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hk))
  · apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro k hk
    have hk':k < 4:=mem_range.mp hk
    interval_cases k
    · exact (degreeOf_le_totalDegree _ _).trans ((hh 0).totalDegree_le.trans (by decide))
    · exact (degreeOf_le_totalDegree _ _).trans (hh 1).totalDegree_le
    · apply hom_quad_axis_le_one _ _ (hh 2)
      change eval (Pi.single i 1) (bind₁ (fun j=>∑ k:Fin 4,C (L (Pi.single k 1) j)*X k) (homogeneousComponent 2 F))=0
      rw [linSub_eval,hL]
      exact h2
    · apply hom_degree_axis_le_one _ _ (hh 3)
      · change eval (Pi.single i 1) (bind₁ (fun j=>∑ k:Fin 4,C (L (Pi.single k 1) j)*X k) (homogeneousComponent 3 F))=0
        rw [linSub_eval,hL];exact h3
      · intro j
        change eval (Pi.single i 1) (pderiv j (bind₁ (fun j=>∑ k:Fin 4,C (L (Pi.single k 1) j)*X k) (homogeneousComponent 3 F)))=0
        rw [linSub_deriv_eval,hL]
        simp [hgrad]

theorem axis_equiv_exists (v:Fin 4→K) (hv:v≠0):
    ∃ i:Fin 4,∃ L:(Fin 4→K) ≃ₗ[K](Fin 4→K),L (Pi.single i 1)=v:=by
  classical
  have hi:∃ i,v i≠0:=by by_contra! h;exact hv (funext h)
  obtain ⟨i,hi⟩:=hi
  let L:(Fin 4→K)→ₗ[K](Fin 4→K):=
    {toFun:=fun x=>x-Pi.single i (x i)+x i • v
     map_add':=by
       intro x y;ext j
       by_cases h:j=i  <;> simp [Pi.single_apply,h,add_mul]  <;> ring
     map_smul':=by
       intro c x;ext j
       by_cases h:j=i  <;> simp [Pi.single_apply,h]  <;> ring}
  have hL:Function.Bijective L:=by
    constructor
    · intro x y h
      have hxy:=congrFun h i
      have ht:x i=y i:=by
        apply mul_right_cancel₀ hi
        simpa [L] using hxy
      ext j
      have hj:=congrFun h j
      change x j-(Pi.single i (x i):Fin 4→K) j+x i*v j=
        y j-(Pi.single i (y i):Fin 4→K) j+y i*v j at hj
      rw [ht] at hj
      linear_combination hj
    · intro y
      let x:Fin 4→K:=y-(y i/v i) • v+Pi.single i (y i/v i)
      refine ⟨x,?_⟩
      have ht:x i=y i/v i:=by simp [x,hi]
      ext j
      change x j-(Pi.single i (x i):Fin 4→K) j+x i*v j=y j
      rw [ht]
      simp [x]
  refine ⟨i,LinearEquiv.ofBijective L hL,?_⟩
  change Pi.single i (1:K)-Pi.single i ((Pi.single i (1:K):Fin 4→K) i)+(Pi.single i (1:K):Fin 4→K) i • v=v
  simp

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



theorem infinity_singular_chart_core (p:ℕ) [Fact p.Prime] (hp:3 < p)
    (F:MvPolynomial (Fin 4) (ZMod p)) (hF:F.totalDegree ≤ 3) (hFn:F≠0)
    (v:Fin 4→ZMod p) (hv:v≠0)
    (h3:eval v (homogeneousComponent 3 F)=0)
    (hgrad:∀ j,eval v (pderiv j (homogeneousComponent 3 F))=0)
    (h2:eval v (homogeneousComponent 2 F)=0)
    (B:Finset (Fin 4→ZMod p)) (cap:Green68.MeetsLinesInAtMost 2 B)
    (hz:∀ x∈B,eval x F=0):
    ∃ (i:Fin 4) (G:MvPolynomial (Fin 4) (ZMod p)) (A:Finset (Fin 4→ZMod p)),
      A.card=B.card ∧ G≠0 ∧ G.totalDegree ≤ 3 ∧ G.degreeOf i ≤ 1 ∧
      Green68.MeetsLinesInAtMost 2 A ∧ (∀ y∈A,eval y G=0):=by
  classical
  obtain ⟨i,L,hL⟩:=axis_equiv_exists v hv
  let G:=bind₁ (fun j=>∑ k:Fin 4,C (L (Pi.single k 1) j)*X k) F
  obtain ⟨hG,hGi⟩:=singular_direction_degree L.toLinearMap F hF i v hL h3 hgrad h2
  have he(x:Fin 4→ZMod p):eval x G=eval (L x) F:=linSub_eval L.toLinearMap F x
  have hGn:G≠0:=by
    intro heG
    have hh:∀ x:Fin 4→ZMod p,eval x F=0:=by
      intro x
      have hy:=he (L.symm x)
      rw [heG,map_zero,LinearEquiv.apply_symm_apply] at hy
      exact hy.symm
    have hs:=schwartz_zippel_totalDegree hFn (univ:Finset (ZMod p))
    have hs':((p:ℚ≥0)^4)/((p:ℚ≥0)^4) ≤ (F.totalDegree:ℚ≥0)/(p:ℚ≥0):=by
      simpa [hh,ZMod.card] using hs
    have hp0:(0:ℚ≥0) < p:=by positivity
    rw [div_self (pow_ne_zero _ hp0.ne')] at hs'
    have hle: (p:ℚ≥0) ≤ F.totalDegree:=by
      simpa using (le_div_iff₀ hp0).mp hs'
    exact (not_le_of_gt hp) ((by exact_mod_cast hle : p ≤ F.totalDegree).trans hF)
  let A:=B.map L.symm.toEquiv.toEmbedding
  have hcap:Green68.MeetsLinesInAtMost 2 A:=by
    exact affine_equiv_cap L.symm.toEquiv L (by intro x v t;simp) B cap
  refine ⟨i,G,A,by simp [A],hGn,hG,hGi,hcap,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
  rw [he]
  simpa using hz x hx

end Green68InfinityReduction


-- Credit @eetswa7 with OpenAI Dot agents.
-- Rational projective singularities are removed by actual affine/projective
-- coordinate changes. The residual geometric case has no rational singular
-- point in projective space. No line-free restriction is needed for this split.
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2

open MvPolynomial Finset

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    ∀ B : Finset (Fin 4 → ZMod p), Green68.MeetsLinesInAtMost 2 B →
    ∀ F : MvPolynomial (Fin 4) (ZMod p), F ≠ 0 → F.totalDegree ≤ 3 →
      (∃ i : Fin 4, F.degreeOf i ≤ 1) →
      (∀ x ∈ B, eval x F = 0) → (B.card : ℝ) ≤ C * (p : ℝ) ^ (2+ε)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    ∀ B : Finset (Fin 4 → ZMod p), Green68.MeetsLinesInAtMost 2 B →
    ∀ F : MvPolynomial (Fin 4) (ZMod p), Irreducible F → F.totalDegree = 3 →
      (¬ ∃ a : Fin 4 → ZMod p, eval a F = 0 ∧ ∀ i, eval a (pderiv i F) = 0) →
      (¬ ∃ v : Fin 4 → ZMod p, v ≠ 0 ∧ eval v (homogeneousComponent 3 F) = 0 ∧
          (∀ j, eval v (pderiv j (homogeneousComponent 3 F)) = 0) ∧
          eval v (homogeneousComponent 2 F) = 0) →
      (∀ x ∈ B, eval x F = 0) → (B.card : ℝ) ≤ C * (p : ℝ) ^ (2+ε)

theorem main : H1 → H2 →
    OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1.H2 := by
  classical
  intro hlinear hreg ε he
  obtain ⟨C1,h1⟩ := hlinear ε he
  obtain ⟨C2,h2⟩ := hreg ε he
  let D := max 0 (max C1 C2)
  have hD : 0 ≤ D := le_max_left _ _
  have hC1 : C1 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : C2 ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D+9,?_⟩
  intro p hp B cap F hirr hdeg hzero
  have hp1 : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.out.one_lt.le
  have hp2 : (p:ℝ)^2 ≤ (p:ℝ)^(2+ε) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hnz : F ≠ 0 := hirr.ne_zero
  by_cases hlarge : 3 < p
  · by_cases ha : ∃ a : Fin 4→ZMod p, eval a F=0 ∧ ∀ i, eval a (pderiv i F)=0
    · obtain ⟨a,ha0,hgrad⟩ := ha
      obtain ⟨A,G,hcard,hGn,hG,hGi,hcap,hz⟩ :=
        Green68OfficialAffineCore.affine_singular_chart_core p F hnz (by omega)
          a ha0 hgrad B cap hzero
      have hb := h1 p hlarge A hcap G hGn hG ⟨1,hGi⟩ hz
      have hA : (A.card:ℝ) ≤ D*(p:ℝ)^(2+ε) :=
        hb.trans (mul_le_mul_of_nonneg_right hC1 (by positivity))
      calc
        _ ≤ (A.card:ℝ)+2*(p:ℝ)^2 := by exact_mod_cast hcard
        _ ≤ D*(p:ℝ)^(2+ε)+2*(p:ℝ)^(2+ε) :=
          add_le_add hA (mul_le_mul_of_nonneg_left hp2 (by norm_num))
        _ ≤ (D+9)*(p:ℝ)^(2+ε) := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · by_cases hv : ∃ v : Fin 4→ZMod p,v≠0 ∧ eval v (homogeneousComponent 3 F)=0 ∧
        (∀ j,eval v (pderiv j (homogeneousComponent 3 F))=0) ∧
        eval v (homogeneousComponent 2 F)=0
      · obtain ⟨v,hv0,hv3,hvgrad,hv2⟩ := hv
        obtain ⟨i,G,A,hcard,hGn,hG,hGi,hcap,hz⟩ :=
          Green68InfinityReduction.infinity_singular_chart_core p hlarge F (by omega) hnz
            v hv0 hv3 hvgrad hv2 B cap hzero
        rw [← hcard]
        exact (h1 p hlarge A hcap G hGn hG ⟨i,hGi⟩ hz).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      · exact (h2 p hlarge B cap F hirr hdeg ha hv hzero).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hbound : B.card ≤ p^4 := by simpa using B.card_le_univ
    have hsmall : (p:ℝ) ≤ 3 := by exact_mod_cast (show p ≤ 3 by omega)
    have hbound' : (B.card:ℝ) ≤ 9*(p:ℝ)^2 := by
      have hnat : (B.card:ℝ) ≤ (p:ℝ)^4 := by exact_mod_cast hbound
      have hh : (p:ℝ)^2 ≤ 9 := by nlinarith
      calc
        _ ≤ (p:ℝ)^4 := hnat
        _ = (p:ℝ)^2*(p:ℝ)^2 := by ring
        _ ≤ 9*(p:ℝ)^2 := mul_le_mul_of_nonneg_right hh (by positivity)
    calc
      _ ≤ 9*(p:ℝ)^2 := hbound'
      _ ≤ 9*(p:ℝ)^(2+ε) := mul_le_mul_of_nonneg_left hp2 (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2
