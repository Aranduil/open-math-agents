import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2
import Mathlib


-- Credit @eetswa7 with OpenAI Dot agents; lemma-only conjugate span and automatic coordinate basis, prior verified Unified source.

namespace Green68ConjugateSpanDescent
variable {K E ι : Type*} [Field K] [Field E]

/-- From a nonfixed element of an involutive field automorphism, obtain a
nonzero anti-invariant element. -/
theorem antiinvariant_exists (σ : E ≃+* E)
    (hinv : ∀ x, σ (σ x) = x) (θ : E) (hθ : θ ≠ σ θ) :
    ∃ δ : E, δ ≠ 0 ∧ σ δ = -δ := by
  refine ⟨θ-σ θ,sub_ne_zero.mpr hθ,?_⟩
  rw [map_sub,hinv]
  ring

/-- A conjugate pair of independent vectors spans a two dimensional subspace
with a basis of invariant vectors. Pairwise coefficient independence is
spelled out to avoid selecting bases or invoking projective machinery. -/
theorem invariant_pair (σ : E ≃+* E) (δ : E)
    (hδ : δ ≠ 0) (hanti : σ δ = -δ) (h2 : (2:E) ≠ 0)
    (v w : ι → E) (hvw : ∀ j, σ (v j)=w j) (hwv : ∀ j, σ (w j)=v j)
    (hlin : ∀ c d : E, (∀ j, c*v j+d*w j=0) → c=0 ∧ d=0) :
    let V := fun j => v j+w j
    let W := fun j => δ*(v j-w j)
    (∀ j, σ (V j)=V j) ∧ (∀ j, σ (W j)=W j) ∧
    (∀ c d : E, (∀ j, c*V j+d*W j=0) → c=0 ∧ d=0) ∧
    (∀ j, v j=(V j+W j/δ)/2 ∧ w j=(V j-W j/δ)/2) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    rw [map_add,hvw,hwv]
    ring
  · intro j
    rw [map_mul,map_sub,hanti,hvw,hwv]
    ring
  · intro c d h
    obtain ⟨hp,hm⟩ := hlin (c+d*δ) (c-d*δ) (fun j => by
      linear_combination h j)
    have hc : 2*c=0 := by linear_combination hp+hm
    have hd : 2*(d*δ)=0 := by linear_combination hp-hm
    exact ⟨(mul_eq_zero.mp hc).resolve_left h2,
      (mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left h2)).resolve_right hδ⟩
  · intro j
    constructor <;> field_simp [h2,hδ] <;> ring

/-- If the image of a field map is exactly the fixed field (surjectivity on
the fixed elements suffices), the invariant pair lifts to rational vectors. -/
theorem rational_pair (i : K →+* E) (σ : E ≃+* E) (δ : E)
    (hδ : δ ≠ 0) (hanti : σ δ = -δ) (h2 : (2:E) ≠ 0)
    (hfixed : ∀ x : E, σ x=x → ∃ y : K, i y=x)
    (v w : ι → E) (hvw : ∀ j, σ (v j)=w j) (hwv : ∀ j, σ (w j)=v j)
    (hlin : ∀ c d : E, (∀ j, c*v j+d*w j=0) → c=0 ∧ d=0) :
    ∃ V W : ι → K, (∀ j, i (V j)=v j+w j) ∧
      (∀ j, i (W j)=δ*(v j-w j)) ∧
      (∀ c d : E, (∀ j, c*i (V j)+d*i (W j)=0) → c=0 ∧ d=0) ∧
      (∀ j, v j=(i (V j)+i (W j)/δ)/2 ∧ w j=(i (V j)-i (W j)/δ)/2) := by
  classical
  obtain ⟨hV,hW,hind,hspan⟩ := invariant_pair σ δ hδ hanti h2 v w hvw hwv hlin
  choose V hV' using fun j => hfixed _ (hV j)
  choose W hW' using fun j => hfixed _ (hW j)
  refine ⟨V,W,hV',hW',?_,?_⟩
  · intro c d h
    apply hind c d
    intro j
    simpa [hV',hW'] using h j
  · intro j
    simpa [hV',hW'] using hspan j

/-- The slopes of the conjugate points in the invariant basis are
trace-zero. Both are genuinely nonrational, and their product descends. -/
theorem trace_zero_slopes (i : K →+* E) (σ : E ≃+* E) (δ : E)
    (hδ : δ ≠ 0) (hanti : σ δ = -δ) (h2 : (2:E) ≠ 0)
    (hfixed : ∀ x : E, σ x=x → ∃ y : K, i y=x)
    (hmap : ∀ y : K, σ (i y)=i y) :
    let a := δ⁻¹
    let b := -δ⁻¹
    a ≠ b ∧ (∀ t : K, a ≠ i t) ∧ (∀ t : K, b ≠ i t) ∧
      a+b=i 0 ∧ ∃ n : K, a*b=i n := by
  dsimp only
  have hsa : σ δ⁻¹=-δ⁻¹ := by rw [map_inv₀,hanti,inv_neg]
  have hsb : σ (-δ⁻¹)=δ⁻¹ := by rw [map_neg,hsa,neg_neg]
  have hab : δ⁻¹ ≠ -δ⁻¹ := by
    intro h
    have h' : (2:E)*δ⁻¹=0 := by linear_combination h
    exact inv_ne_zero hδ ((mul_eq_zero.mp h').resolve_left h2)
  refine ⟨hab,?_,?_,by simp,?_⟩
  · intro t ht
    apply hab
    calc
      δ⁻¹ = i t := ht
      _ = σ (i t) := (hmap t).symm
      _ = σ δ⁻¹ := by rw [ht]
      _ = -δ⁻¹ := hsa
  · intro t ht
    apply hab
    calc
      δ⁻¹ = σ (-δ⁻¹) := hsb.symm
      _ = σ (i t) := by rw [ht]
      _ = i t := hmap t
      _ = -δ⁻¹ := ht.symm
  obtain ⟨n,hn⟩ := hfixed (δ⁻¹*(-δ⁻¹)) (by rw [map_mul,hsa,hsb]; ring)
  exact ⟨n,hn.symm⟩

end Green68ConjugateSpanDescent

namespace Green68ConjugateBasis
open Finset
variable {K : Type*} [Field K] [Fintype K]

theorem extend_pair_basis (V W:Fin 5→K)
    (hind:∀ c d:K,(∀ j,c*V j+d*W j=0)→c=0∧d=0):
    ∃ L:(Fin 5→K) ≃ₗ[K] (Fin 5→K),
      L (Pi.single 0 1)=V ∧ L (Pi.single 1 1)=W :=by
  classical
  let f:Fin 2→(Fin 5→K):=![V,W]
  have hlin:LinearIndependent K f:=by
    rw [linearIndependent_fin2]
    constructor
    · change W≠0
      intro h
      have he:=hind 0 1 (fun j=>by simp [h])
      exact one_ne_zero he.2
    · intro a h
      change a • W=V at h
      have he:=hind (-1) a (fun j=>by
        have hh:=congrFun h j
        change a*W j=V j at hh
        linear_combination hh)
      exact neg_ne_zero.mpr one_ne_zero he.1
  let J:=Module.Basis.sumExtendIndex hlin
  let b:=Module.Basis.sumExtend hlin
  have hcard:Fintype.card J=3:=by
    have hc:=Module.finrank_eq_card_basis b
    change Module.finrank K (Fin 5→K)=Fintype.card (Fin 2⊕J) at hc
    rw [Module.finrank_fintype_fun_eq_card] at hc
    simp only [Fintype.card_fin,Fintype.card_sum] at hc
    omega
  let e:J ≃ Fin 3:=Fintype.equivOfCardEq (by simpa using hcard)
  let E:(Fin 2⊕J)≃Fin 5:=(Equiv.sumCongr (Equiv.refl _) e).trans finSumFinEquiv
  let b':Module.Basis (Fin 5) K (Fin 5→K):=b.reindex E
  let L: (Fin 5→K) ≃ₗ[K] (Fin 5→K):=b'.equivFun.symm
  have hb (i:Fin 2):b (Sum.inl i)=f i:=by
    simp only [b,Module.Basis.sumExtend,Module.Basis.reindex_apply,Module.Basis.coe_extend]
    rfl
  refine ⟨L,?_,?_⟩
  · have hE:E (Sum.inl (0:Fin 2))=0:=by
      change (finSumFinEquiv : Fin 2⊕Fin 3≃Fin 5) (Sum.inl _) = _
      rw [finSumFinEquiv_apply_left]
      rfl
    change b'.equivFun.symm (Pi.single 0 1)=V
    rw [Module.Basis.equivFun_symm_apply]
    simp [b',←hE,hb,f]
  · have hE:E (Sum.inl (1:Fin 2))=1:=by
      change (finSumFinEquiv : Fin 2⊕Fin 3≃Fin 5) (Sum.inl _) = _
      rw [finSumFinEquiv_apply_left]
      rfl
    change b'.equivFun.symm (Pi.single 1 1)=W
    rw [Module.Basis.equivFun_symm_apply]
    simp [b',←hE,hb,f]

end Green68ConjugateBasis



namespace Green68ConjugateBasis
open MvPolynomial Finset
variable {K E : Type*} [Field K] [Field E]




theorem linForm_hom (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (j:Fin 5):
    ((fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (j:Fin 5) => (∑ k:Fin 5,C (L (Pi.single k 1) j)*X k : MvPolynomial (Fin 5) K)) L j).IsHomogeneous 1:=by
  apply IsHomogeneous.sum
  intro k hk
  exact isHomogeneous_C_mul_X _ _

theorem linSub_hom (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) {F:MvPolynomial (Fin 5) K} {n:ℕ}
    (hF:F.IsHomogeneous n):((fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (F:MvPolynomial (Fin 5) K) => bind₁ (fun j=>∑ k:Fin 5,C (L (Pi.single k 1) j)*X k) F) L F).IsHomogeneous n:=by
  change (aeval ((fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (j:Fin 5) => (∑ k:Fin 5,C (L (Pi.single k 1) j)*X k : MvPolynomial (Fin 5) K)) L) F).IsHomogeneous n
  simpa using hF.aeval ((fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (j:Fin 5) => (∑ k:Fin 5,C (L (Pi.single k 1) j)*X k : MvPolynomial (Fin 5) K)) L) (linForm_hom L)

theorem linForm_eval₂ (i:K→+*E) (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (x:Fin 5→E) (j:Fin 5):
    (eval₂Hom i x) ((fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (j:Fin 5) => (∑ k:Fin 5,C (L (Pi.single k 1) j)*X k : MvPolynomial (Fin 5) K)) L j)=(fun (i:K→+*E) (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (x:Fin 5→E) (j:Fin 5) => ∑ k:Fin 5,i (L (Pi.single k 1) j)*x k) i L x j:=by
  simp 

theorem linSub_eval₂ (i:K→+*E) (L:(Fin 5→K) →ₗ[K] (Fin 5→K))
    (F:MvPolynomial (Fin 5) K) (x:Fin 5→E):
    (eval₂Hom i x) ((fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (F:MvPolynomial (Fin 5) K) => bind₁ (fun j=>∑ k:Fin 5,C (L (Pi.single k 1) j)*X k) F) L F)=(eval₂Hom i ((fun (i:K→+*E) (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (x:Fin 5→E) (j:Fin 5) => ∑ k:Fin 5,i (L (Pi.single k 1) j)*x k) i L x)) F:=by
  rw [eval₂Hom_bind₁]
  simp [linForm_eval₂]

theorem extApply_id (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (x:Fin 5→K):
    (fun (i:K→+*K) (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (x:Fin 5→K) (j:Fin 5) => ∑ k:Fin 5,i (L (Pi.single k 1) j)*x k) (RingHom.id K) L x=L x:=by
  have hx : ∑ j : Fin 5, x j • (Pi.single j 1 : Fin 5→K) = x := by
    convert Finset.univ_sum_single x using 1
    apply sum_congr rfl
    intro j hj
    ext k
    by_cases h:k=j <;> simp [Pi.single_apply,h]
  funext j
  conv_rhs=>rw [←hx]
  simp [mul_comm]

theorem linSub_eval (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (F:MvPolynomial (Fin 5) K) (x:Fin 5→K):
    eval x ((fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (F:MvPolynomial (Fin 5) K) => bind₁ (fun j=>∑ k:Fin 5,C (L (Pi.single k 1) j)*X k) F) L F)=eval (L x) F:=by
  change eval₂Hom (RingHom.id K) x _=eval₂Hom (RingHom.id K) (L x) _
  rw [linSub_eval₂,extApply_id]

theorem linSub_deriv_eval₂ (i:K→+*E) (L:(Fin 5→K) →ₗ[K] (Fin 5→K))
    (F:MvPolynomial (Fin 5) K) (x:Fin 5→E) (j:Fin 5):
    (eval₂Hom i x) (pderiv j ((fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (F:MvPolynomial (Fin 5) K) => bind₁ (fun j=>∑ k:Fin 5,C (L (Pi.single k 1) j)*X k) F) L F))=
      ∑ k:Fin 5,i (L (Pi.single j 1) k)*(eval₂Hom i ((fun (i:K→+*E) (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (x:Fin 5→E) (j:Fin 5) => ∑ k:Fin 5,i (L (Pi.single k 1) j)*x k) i L x)) (pderiv k F):=by
  classical
  induction F using MvPolynomial.induction_on with
  | C c => simp 
  | add f g hf hg => simp [map_add,mul_add,sum_add_distrib] at hf hg ⊢;rw [hf,hg]
  | mul_X f k hf =>
    have h:(fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (F:MvPolynomial (Fin 5) K) => bind₁ (fun j=>∑ k:Fin 5,C (L (Pi.single k 1) j)*X k) F) L (f*X k)=(fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (F:MvPolynomial (Fin 5) K) => bind₁ (fun j=>∑ k:Fin 5,C (L (Pi.single k 1) j)*X k) F) L f*(fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (j:Fin 5) => (∑ k:Fin 5,C (L (Pi.single k 1) j)*X k : MvPolynomial (Fin 5) K)) L k:=by simp 
    rw [h,pderiv_mul,map_add,map_mul,map_mul,hf,linForm_eval₂,linSub_eval₂]
    have hd:pderiv j ((fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (j:Fin 5) => (∑ k:Fin 5,C (L (Pi.single k 1) j)*X k : MvPolynomial (Fin 5) K)) L k)=C (L (Pi.single j 1) k):=by
      simp only [map_sum,pderiv_C_mul,pderiv_X]
      rw [sum_eq_single j]
      · simp
      · intro a ha haj;simp [Pi.single_eq_of_ne haj]
      · simp
    rw [hd,eval₂Hom_C]
    simp only [pderiv_mul,map_add,map_mul,eval₂Hom_X',mul_add,sum_add_distrib]
    rw [sum_mul]
    have hs:∑ l:Fin 5,i (L (Pi.single j 1) l)*
      ((eval₂Hom i ((fun (i:K→+*E) (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (x:Fin 5→E) (j:Fin 5) => ∑ k:Fin 5,i (L (Pi.single k 1) j)*x k) i L x)) f*(eval₂Hom i ((fun (i:K→+*E) (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (x:Fin 5→E) (j:Fin 5) => ∑ k:Fin 5,i (L (Pi.single k 1) j)*x k) i L x)) (pderiv l (X k)))=
        i (L (Pi.single j 1) k)*(eval₂Hom i ((fun (i:K→+*E) (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (x:Fin 5→E) (j:Fin 5) => ∑ k:Fin 5,i (L (Pi.single k 1) j)*x k) i L x)) f:=by
      rw [sum_eq_single k]
      · simp
      · intro a ha hak;simp [pderiv_X_of_ne (Ne.symm hak)]
      · simp
    rw [hs]
    congr 1
    · apply sum_congr rfl;intro a ha;ring
    · ring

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


namespace Green68ConjugateBasis
open Finset MvPolynomial Green68ConjugateSpanDescent
variable {K E:Type*} [Field K] [Field E]



theorem eval₂_conj (i:K→+*E) (σ:E≃+*E) (hmap:∀ a:K,σ (i a)=i a)
    (F:MvPolynomial (Fin 5) K) (v:Fin 5→E) :
    σ (eval₂ i v F)=eval₂ i (fun j=>σ (v j)) F := by
  change σ.toRingHom (eval₂Hom i v F)=eval₂Hom i _ F
  rw [map_eval₂Hom]
  have hi : σ.toRingHom.comp i=i := by ext a; exact hmap a
  rw [hi]
  rfl

theorem singular_conj (i:K→+*E) (σ:E≃+*E) (hmap:∀ a:K,σ (i a)=i a)
    (F:MvPolynomial (Fin 5) K) (v:Fin 5→E) (hv:(fun (i:K→+*E) (F:MvPolynomial (Fin 5) K) (v:Fin 5→E) => eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0) i F v) :
    (fun (i:K→+*E) (F:MvPolynomial (Fin 5) K) (v:Fin 5→E) => eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0) i F (fun j=>σ (v j)) := by
  constructor
  · rw [← eval₂_conj i σ hmap F v,hv.1,map_zero]
  · intro j
    rw [← eval₂_conj i σ hmap (pderiv j F) v,hv.2 j,map_zero]

theorem singular_scale (i:K→+*E) (F:MvPolynomial (Fin 5) K) (hF:F.IsHomogeneous 3)
    (a:E) (v:Fin 5→E) (hv:(fun (i:K→+*E) (F:MvPolynomial (Fin 5) K) (v:Fin 5→E) => eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0) i F v) :
    (fun (i:K→+*E) (F:MvPolynomial (Fin 5) K) (v:Fin 5→E) => eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0) i F (a • v) := by
  constructor
  · rw [homogeneous_eval₂_scale i F hF,hv.1,mul_zero]
  · intro j
    rw [homogeneous_eval₂_scale i _ (hF.pderiv (i:=j)),hv.2 j,mul_zero]

theorem rational_singular_of_proportional (i:K→+*E) (σ:E≃+*E)
    (hfixed:∀ a:E,σ a=a→∃ b:K,i b=a)
    (F:MvPolynomial (Fin 5) K) (hF:F.IsHomogeneous 3)
    (v:Fin 5→E) (hv:v≠0) (hvs:(fun (i:K→+*E) (F:MvPolynomial (Fin 5) K) (v:Fin 5→E) => eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0) i F v)
    (c:E) (hc:∀ j,σ (v j)=c*v j) :
    ∃ x:Fin 5→K,x≠0 ∧ eval x F=0 ∧ ∀ j,eval x (pderiv j F)=0 := by
  classical
  have hn : ∃ j:Fin 5,v j≠0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨j,hj⟩:=hn
  have hc0 : c≠0 := by
    intro h
    have hh : σ (v j)=0 := by rw [hc,h,zero_mul]
    exact hj (σ.injective (hh.trans σ.map_zero.symm))
  let u : Fin 5→E := fun k=>v k/v j
  have hu : u=(v j)⁻¹ • v := by
    funext k
    simp [u,div_eq_mul_inv,mul_comm]
  have huinv (k:Fin 5) : σ (u k)=u k := by
    change σ (v k/v j)=v k/v j
    rw [map_div₀,hc,hc]
    field_simp [hc0,hj]
  choose x hx using fun k=>hfixed (u k) (huinv k)
  have hx0 : x≠0 := by
    intro h
    have hh := hx j
    rw [h] at hh
    change i 0=v j/v j at hh
    rw [map_zero,div_self hj] at hh
    exact zero_ne_one hh
  have hus : (fun (i:K→+*E) (F:MvPolynomial (Fin 5) K) (v:Fin 5→E) => eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0) i F u := by
    rw [hu]
    exact singular_scale i F hF _ _ hvs
  refine ⟨x,hx0,?_,?_⟩
  · apply i.injective
    rw [map_zero,eval₂_comp]
    exact (show eval₂ i (i∘x) F=0 by
      have he:(i∘x)=u := funext hx
      rw [he];exact hus.1)
  · intro k
    apply i.injective
    rw [map_zero,eval₂_comp]
    have he:(i∘x)=u := funext hx
    rw [he]
    exact hus.2 k

theorem independent_conjugates (i:K→+*E) (σ:E≃+*E)
    (hfixed:∀ a:E,σ a=a→∃ b:K,i b=a)
    (F:MvPolynomial (Fin 5) K) (hF:F.IsHomogeneous 3)
    (hR:(fun (F:MvPolynomial (Fin 5) K) => ∀ x:Fin 5→K,x≠0→¬(eval x F=0 ∧ ∀ j,eval x (pderiv j F)=0)) F) (v:Fin 5→E) (hv:v≠0) (hvs:(fun (i:K→+*E) (F:MvPolynomial (Fin 5) K) (v:Fin 5→E) => eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0) i F v) :
    ∀ c d:E,(∀ j,c*v j+d*σ (v j)=0)→c=0∧d=0 := by
  have hprop : ¬ ∃ a:E,∀ j,σ (v j)=a*v j := by
    rintro ⟨a,ha⟩
    obtain ⟨x,hx,hxF,hxg⟩:=rational_singular_of_proportional i σ hfixed F hF v hv hvs a ha
    exact hR x hx ⟨hxF,hxg⟩
  intro c d h
  have hd : d=0 := by
    by_contra hd
    apply hprop
    refine ⟨-c/d,?_⟩
    intro j
    field_simp [hd]
    linear_combination h j
  have hc : c=0 := by
    by_contra hc
    apply hv
    funext j
    have hh:=h j
    rw [hd,zero_mul,add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hc
  exact ⟨hc,hd⟩

theorem extApply_slope (i:K→+*E) (L:(Fin 5→K)→ₗ[K](Fin 5→K))
    (V W:Fin 5→K) (hV:L (Pi.single 0 1)=V) (hW:L (Pi.single 1 1)=W) (a:E) :
    (fun (i:K→+*E) (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (x:Fin 5→E) (j:Fin 5) => ∑ k:Fin 5,i (L (Pi.single k 1) j)*x k) i L ![1,a,0,0,0]=fun j=>i (V j)+a*i (W j) := by
  funext j
  simp [Fin.sum_univ_succ,hV,hW,mul_comm]

theorem rational_nonsingular_linSub (L:(Fin 5→K)≃ₗ[K](Fin 5→K))
    (F:MvPolynomial (Fin 5) K) (hR:(fun (F:MvPolynomial (Fin 5) K) => ∀ x:Fin 5→K,x≠0→¬(eval x F=0 ∧ ∀ j,eval x (pderiv j F)=0)) F) :
    (fun (F:MvPolynomial (Fin 5) K) => ∀ x:Fin 5→K,x≠0→¬(eval x F=0 ∧ ∀ j,eval x (pderiv j F)=0)) ((fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (F:MvPolynomial (Fin 5) K) => bind₁ (fun j=>∑ k:Fin 5,C (L (Pi.single k 1) j)*X k) F) L.toLinearMap F) := by
  classical
  intro x hx hs
  have hxL : L x≠0 := by intro hh; exact hx (L.injective (hh.trans L.map_zero.symm))
  apply hR (L x) hxL
  refine ⟨(linSub_eval L.toLinearMap F x).symm.trans hs.1,?_⟩
  have hd (j:Fin 5) : (∑ k:Fin 5,L (Pi.single j 1) k * eval (L x) (pderiv k F))=0 := by
    have hh := linSub_deriv_eval₂ (RingHom.id K) L.toLinearMap F x j
    rw [extApply_id] at hh
    change eval x (pderiv j ((fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (F:MvPolynomial (Fin 5) K) => bind₁ (fun j=>∑ k:Fin 5,C (L (Pi.single k 1) j)*X k) F) L.toLinearMap F))=∑ k:Fin 5,L (Pi.single j 1) k*eval (L x) (pderiv k F) at hh
    exact hh.symm.trans (hs.2 j)
  have hall (r:Fin 5→K) : (∑ k:Fin 5,L r k*eval (L x) (pderiv k F))=0 := by
    have hr : L r = (fun (i:K→+*K) (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (x:Fin 5→K) (j:Fin 5) => ∑ k:Fin 5,i (L (Pi.single k 1) j)*x k) (RingHom.id K) L.toLinearMap r := (extApply_id _ _).symm
    rw [hr]
    simp only [RingHom.id_apply,sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro j hj
    have he : (∑ k:Fin 5,L (Pi.single j 1) k*r j*eval (L x) (pderiv k F)) =
        r j*(∑ k:Fin 5,L (Pi.single j 1) k*eval (L x) (pderiv k F)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      ring
    change (∑ k:Fin 5,L (Pi.single j 1) k*r j*eval (L x) (pderiv k F))=0
    rw [he,hd j,mul_zero]
  intro j
  have h := hall (L.symm (Pi.single j 1))
  simpa [Pi.single_apply] using h

/-- Under explicit involution and fixed-field descent hypotheses, a genuinely
nonrational singular point on a rational homogeneous cubic yields the supplied
rational-basis conjugate singular pair chart automatically. -/
theorem automatic_conjugate_basis_full [Fintype K] (i:K→+*E) (σ:E≃+*E)
    (hinv:∀ a:E,σ (σ a)=a) (hmap:∀ a:K,σ (i a)=i a)
    (hfixed:∀ a:E,σ a=a→∃ b:K,i b=a)
    (θ:E) (hθ:θ≠σ θ) (h2:(2:E)≠0)
    (F:MvPolynomial (Fin 5) K) (hF:F.IsHomogeneous 3)
    (hR:(fun (F:MvPolynomial (Fin 5) K) => ∀ x:Fin 5→K,x≠0→¬(eval x F=0 ∧ ∀ j,eval x (pderiv j F)=0)) F) (v:Fin 5→E) (hv:v≠0) (hvs:(fun (i:K→+*E) (F:MvPolynomial (Fin 5) K) (v:Fin 5→E) => eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0) i F v) :
    ∃ (G:MvPolynomial (Fin 5) K) (U:(Fin 5→K)≃ₗ[K](Fin 5→K))
      (s n:K) (a b:E),
      G.IsHomogeneous 3 ∧ (fun (F:MvPolynomial (Fin 5) K) => ∀ x:Fin 5→K,x≠0→¬(eval x F=0 ∧ ∀ j,eval x (pderiv j F)=0)) G ∧ (∀ x,eval (U x) G=eval x F) ∧
      a≠b ∧ a+b=i s ∧ a*b=i n ∧
      (∀ t:K,a≠i t) ∧ (∀ t:K,b≠i t) ∧
      (fun (i:K→+*E) (F:MvPolynomial (Fin 5) K) (v:Fin 5→E) => eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0) i G ![1,a,0,0,0] ∧ (fun (i:K→+*E) (F:MvPolynomial (Fin 5) K) (v:Fin 5→E) => eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0) i G ![1,b,0,0,0] := by
  classical
  obtain ⟨δ,hδ,hanti⟩:=antiinvariant_exists σ hinv θ hθ
  let w : Fin 5→E := fun j=>σ (v j)
  have hws : (fun (i:K→+*E) (F:MvPolynomial (Fin 5) K) (v:Fin 5→E) => eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0) i F w := singular_conj i σ hmap F v hvs
  have hind := independent_conjugates i σ hfixed F hF hR v hv hvs
  obtain ⟨V,W,hVe,hWe,hindE,hspan⟩:=rational_pair i σ δ hδ hanti h2 hfixed v w
    (fun _=>rfl) (fun j=>hinv (v j)) hind
  have hindK : ∀ c d:K,(∀ j,c*V j+d*W j=0)→c=0∧d=0 := by
    intro c d h
    obtain ⟨hc,hd⟩:=hindE (i c) (i d) (fun j=>by simpa using congrArg i (h j))
    exact ⟨i.injective (hc.trans i.map_zero.symm),i.injective (hd.trans i.map_zero.symm)⟩
  obtain ⟨L,hV,hW⟩:=extend_pair_basis V W hindK
  obtain ⟨hab,hanr,hbnr,hs,⟨n,hn⟩⟩:=trace_zero_slopes i σ δ hδ hanti h2 hfixed hmap
  let G := (fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (F:MvPolynomial (Fin 5) K) => bind₁ (fun j=>∑ k:Fin 5,C (L (Pi.single k 1) j)*X k) F) L.toLinearMap F
  have hG : G.IsHomogeneous 3 := linSub_hom L.toLinearMap hF
  have he : ∀ x,eval (L.symm x) G=eval x F := by
    intro x
    rw [linSub_eval]
    simp
  have hva : (fun (i:K→+*E) (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (x:Fin 5→E) (j:Fin 5) => ∑ k:Fin 5,i (L (Pi.single k 1) j)*x k) i L.toLinearMap ![1,δ⁻¹,0,0,0]=(2:E) • v := by
    rw [extApply_slope i L.toLinearMap V W hV hW]
    funext j
    have hh := (hspan j).1
    simp only [Pi.smul_apply,smul_eq_mul]
    field_simp [hδ,h2] at hh ⊢
    linear_combination -hh
  have hvb : (fun (i:K→+*E) (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (x:Fin 5→E) (j:Fin 5) => ∑ k:Fin 5,i (L (Pi.single k 1) j)*x k) i L.toLinearMap ![1,-δ⁻¹,0,0,0]=(2:E) • w := by
    rw [extApply_slope i L.toLinearMap V W hV hW]
    funext j
    have hh := (hspan j).2
    simp only [Pi.smul_apply,smul_eq_mul]
    field_simp [hδ,h2] at hh ⊢
    linear_combination -hh
  have hGa : (fun (i:K→+*E) (F:MvPolynomial (Fin 5) K) (v:Fin 5→E) => eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0) i G ![1,δ⁻¹,0,0,0] := by
    have hv2:=singular_scale i F hF (2:E) v hvs
    constructor
    · change eval₂Hom i _ ((fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (F:MvPolynomial (Fin 5) K) => bind₁ (fun j=>∑ k:Fin 5,C (L (Pi.single k 1) j)*X k) F) L.toLinearMap F)=0
      rw [linSub_eval₂,hva]
      exact hv2.1
    · intro j
      change eval₂Hom i _ (pderiv j ((fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (F:MvPolynomial (Fin 5) K) => bind₁ (fun j=>∑ k:Fin 5,C (L (Pi.single k 1) j)*X k) F) L.toLinearMap F))=0
      rw [linSub_deriv_eval₂,hva]
      simp [hv2.2]
  have hGb : (fun (i:K→+*E) (F:MvPolynomial (Fin 5) K) (v:Fin 5→E) => eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0) i G ![1,-δ⁻¹,0,0,0] := by
    have hw2:=singular_scale i F hF (2:E) w hws
    constructor
    · change eval₂Hom i _ ((fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (F:MvPolynomial (Fin 5) K) => bind₁ (fun j=>∑ k:Fin 5,C (L (Pi.single k 1) j)*X k) F) L.toLinearMap F)=0
      rw [linSub_eval₂,hvb]
      exact hw2.1
    · intro j
      change eval₂Hom i _ (pderiv j ((fun (L:(Fin 5→K) →ₗ[K] (Fin 5→K)) (F:MvPolynomial (Fin 5) K) => bind₁ (fun j=>∑ k:Fin 5,C (L (Pi.single k 1) j)*X k) F) L.toLinearMap F))=0
      rw [linSub_deriv_eval₂,hvb]
      simp [hw2.2]
  exact ⟨G,L.symm,0,n,δ⁻¹,-δ⁻¹,hG,rational_nonsingular_linSub L F hR,he,hab,hs,hn,hanr,hbnr,hGa,hGb⟩

theorem automatic_conjugate_basis [Fintype K] (i:K→+*E) (σ:E≃+*E)
    (hinv:∀ a:E,σ (σ a)=a) (hmap:∀ a:K,σ (i a)=i a)
    (hfixed:∀ a:E,σ a=a→∃ b:K,i b=a)
    (θ:E) (hθ:θ≠σ θ) (h2:(2:E)≠0)
    (F:MvPolynomial (Fin 5) K) (hF:F.IsHomogeneous 3)
    (hR:(fun (F:MvPolynomial (Fin 5) K) => ∀ x:Fin 5→K,x≠0→¬(eval x F=0 ∧ ∀ j,eval x (pderiv j F)=0)) F) (v:Fin 5→E) (hv:v≠0) (hvs:(fun (i:K→+*E) (F:MvPolynomial (Fin 5) K) (v:Fin 5→E) => eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0) i F v) :
    ∃ (G:MvPolynomial (Fin 5) K) (U:(Fin 5→K)≃ₗ[K](Fin 5→K))
      (s n:K) (a b:E),
      G.IsHomogeneous 3 ∧ (∀ x,eval (U x) G=eval x F) ∧
      a≠b ∧ a+b=i s ∧ a*b=i n ∧
      (∀ t:K,a≠i t) ∧ (∀ t:K,b≠i t) ∧
      (fun (i:K→+*E) (F:MvPolynomial (Fin 5) K) (v:Fin 5→E) => eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0) i G ![1,a,0,0,0] ∧ (fun (i:K→+*E) (F:MvPolynomial (Fin 5) K) (v:Fin 5→E) => eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0) i G ![1,b,0,0,0] := by
  obtain ⟨G,U,s,n,a,b,hG,hRG,he,hab,hs,hn,hanr,hbnr,hGa,hGb⟩ :=
    automatic_conjugate_basis_full i σ hinv hmap hfixed θ hθ h2 F hF hR v hv hvs
  exact ⟨G,U,s,n,a,b,hG,he,hab,hs,hn,hanr,hbnr,hGa,hGb⟩

end Green68ConjugateBasis



/-! Explicit homogenization bridge, credit @eetswa7 with OpenAI Dot agents. -/
namespace Green68OfficialHomogenizeCore
open MvPolynomial Finset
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

theorem singular_scale (i:K→+*E) (F:MvPolynomial (Fin 5) K) (hF:F.IsHomogeneous 3)
    (a:E) (v:Fin 5→E) (hv:(eval₂ i v F=0 ∧ ∀ j,eval₂ i v (pderiv j F)=0)) :
    (eval₂ i (a • v) F=0 ∧ ∀ j,eval₂ i (a • v) (pderiv j F)=0) := by
  constructor
  · rw [homogeneous_eval₂_scale i F hF,hv.1,mul_zero]
  · intro j
    rw [homogeneous_eval₂_scale i _ (hF.pderiv (i:=j)),hv.2 j,mul_zero]

theorem components3 (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree  ≤  3) :
    homogeneousComponent 0 F+homogeneousComponent 1 F+homogeneousComponent 2 F+homogeneousComponent 3 F=F := by
  classical
  have hs : ∑ k∈range 4, homogeneousComponent k F=F := by
    ext1 m
    rw [coeff_sum]
    simp only [coeff_homogeneousComponent]
    by_cases hm : m.degree < 4
    · rw [sum_eq_single_of_mem m.degree (mem_range.mpr hm)]
      · simp
      · intro j hj hne; simp [Ne.symm hne]
    · have hz : coeff m F=0 := by
        apply coeff_eq_zero_of_totalDegree_lt
        change F.totalDegree < m.degree
        omega
      simp [hz]
  simpa [Finset.sum_range_succ] using hs

theorem homogenize3_hom (F:MvPolynomial (Fin 4) K) : ((X 0^3*rename Fin.succ (homogeneousComponent 0 F) + X 0^2*rename Fin.succ (homogeneousComponent 1 F) + X 0*rename Fin.succ (homogeneousComponent 2 F) + rename Fin.succ (homogeneousComponent 3 F) : MvPolynomial (Fin 5) K)).IsHomogeneous 3 := by
  have hh (k:ℕ) : (rename Fin.succ (homogeneousComponent k F) : MvPolynomial (Fin 5) K).IsHomogeneous k :=
    (homogeneousComponent_isHomogeneous k F).rename_isHomogeneous
  exact (((isHomogeneous_X_pow (R:=K) (0:Fin 5) 3).mul (hh 0)).add
    ((isHomogeneous_X_pow (R:=K) (0:Fin 5) 2).mul (hh 1))).add
    ((isHomogeneous_X K (0:Fin 5)).mul (hh 2)) |>.add (hh 3)

theorem homogenize3_eval (F:MvPolynomial (Fin 4) K) (y:Fin 5→K) :
    eval y ((X 0^3*rename Fin.succ (homogeneousComponent 0 F) + X 0^2*rename Fin.succ (homogeneousComponent 1 F) + X 0*rename Fin.succ (homogeneousComponent 2 F) + rename Fin.succ (homogeneousComponent 3 F) : MvPolynomial (Fin 5) K))=y 0^3*eval (Fin.tail y) (homogeneousComponent 0 F)+
      y 0^2*eval (Fin.tail y) (homogeneousComponent 1 F)+
      y 0*eval (Fin.tail y) (homogeneousComponent 2 F)+
      eval (Fin.tail y) (homogeneousComponent 3 F) := by
  simp [eval_rename,Function.comp_def,show Fin.tail y=(fun j=>y j.succ) from rfl]

theorem homogenize3_affine_eval (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree  ≤  3) (x:Fin 4→K) :
    eval (Fin.cons 1 x) ((X 0^3*rename Fin.succ (homogeneousComponent 0 F) + X 0^2*rename Fin.succ (homogeneousComponent 1 F) + X 0*rename Fin.succ (homogeneousComponent 2 F) + rename Fin.succ (homogeneousComponent 3 F) : MvPolynomial (Fin 5) K))=eval x F := by
  rw [homogenize3_eval]
  conv_rhs => rw [←components3 F hF]
  simp

theorem pderiv_zero_rename (H:MvPolynomial (Fin 4) K) : pderiv 0 (rename Fin.succ H)=0 := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf,hg]
  | mul_X f j hf => simp [pderiv_mul,hf,pderiv_X_of_ne (Fin.succ_ne_zero j)]

theorem homogenize3_tail_deriv (F:MvPolynomial (Fin 4) K) (y:Fin 5→K) (j:Fin 4) :
    eval y (pderiv j.succ ((X 0^3*rename Fin.succ (homogeneousComponent 0 F) + X 0^2*rename Fin.succ (homogeneousComponent 1 F) + X 0*rename Fin.succ (homogeneousComponent 2 F) + rename Fin.succ (homogeneousComponent 3 F) : MvPolynomial (Fin 5) K)))=
      y 0^3*eval (Fin.tail y) (pderiv j (homogeneousComponent 0 F))+
      y 0^2*eval (Fin.tail y) (pderiv j (homogeneousComponent 1 F))+
      y 0*eval (Fin.tail y) (pderiv j (homogeneousComponent 2 F))+
      eval (Fin.tail y) (pderiv j (homogeneousComponent 3 F)) := by
  simp [pderiv_mul,pderiv_pow,pderiv_X_of_ne (Ne.symm (Fin.succ_ne_zero j)),
    pderiv_rename (Fin.succ_injective 4),eval_rename,Function.comp_def,show Fin.tail y=(fun j=>y j.succ) from rfl]

theorem homogenize3_first_deriv (F:MvPolynomial (Fin 4) K) (y:Fin 5→K) :
    eval y (pderiv 0 ((X 0^3*rename Fin.succ (homogeneousComponent 0 F) + X 0^2*rename Fin.succ (homogeneousComponent 1 F) + X 0*rename Fin.succ (homogeneousComponent 2 F) + rename Fin.succ (homogeneousComponent 3 F) : MvPolynomial (Fin 5) K)))=
      3*y 0^2*eval (Fin.tail y) (homogeneousComponent 0 F)+
      2*y 0*eval (Fin.tail y) (homogeneousComponent 1 F)+
      eval (Fin.tail y) (homogeneousComponent 2 F) := by
  simp [pderiv_mul,pderiv_pow,pderiv_zero_rename,eval_rename,Function.comp_def,show Fin.tail y=(fun j=>y j.succ) from rfl]
  ring

theorem homogenize3_affine_deriv (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree  ≤  3) (x:Fin 4→K) (j:Fin 4) :
    eval (Fin.cons 1 x) (pderiv j.succ ((X 0^3*rename Fin.succ (homogeneousComponent 0 F) + X 0^2*rename Fin.succ (homogeneousComponent 1 F) + X 0*rename Fin.succ (homogeneousComponent 2 F) + rename Fin.succ (homogeneousComponent 3 F) : MvPolynomial (Fin 5) K)))=eval x (pderiv j F) := by
  rw [homogenize3_tail_deriv]
  conv_rhs => rw [←components3 F hF]
  simp

theorem homogenize3_nonsingular (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree  ≤  3)
    (hA:∀ x:Fin 4→K,¬(eval x F=0 ∧ ∀ j,eval x (pderiv j F)=0)) (hI:∀ v:Fin 4→K,v≠0→¬(eval v (homogeneousComponent 3 F)=0 ∧ (∀ j,eval v (pderiv j (homogeneousComponent 3 F))=0) ∧ eval v (homogeneousComponent 2 F)=0)) :
    ∀ y:Fin 5→K,y≠0→¬(eval y (X 0^3*rename Fin.succ (homogeneousComponent 0 F) + X 0^2*rename Fin.succ (homogeneousComponent 1 F) + X 0*rename Fin.succ (homogeneousComponent 2 F) + rename Fin.succ (homogeneousComponent 3 F) : MvPolynomial (Fin 5) K)=0 ∧ ∀ j,eval y (pderiv j (X 0^3*rename Fin.succ (homogeneousComponent 0 F) + X 0^2*rename Fin.succ (homogeneousComponent 1 F) + X 0*rename Fin.succ (homogeneousComponent 2 F) + rename Fin.succ (homogeneousComponent 3 F) : MvPolynomial (Fin 5) K))=0) := by
  intro y hy hs
  by_cases h0:y 0=0
  · let v := Fin.tail y
    have hv : v≠0 := by
      intro h
      apply hy
      funext j
      refine Fin.cases ?_ (fun k=>?_) j
      · exact h0
      · exact congrFun h k
    apply hI v hv
    refine ⟨?_,?_,?_⟩
    · have hh:=hs.1
      rw [homogenize3_eval,h0] at hh
      simpa [v] using hh
    · intro j
      have hh:=hs.2 j.succ
      rw [homogenize3_tail_deriv,h0] at hh
      simpa [v] using hh
    · have hh:=hs.2 0
      rw [homogenize3_first_deriv,h0] at hh
      simpa [v] using hh
  · let x : Fin 4→K := fun j=> (y 0)⁻¹*y j.succ
    have hxy : (y 0)⁻¹ • y=Fin.cons 1 x := by
      funext j
      refine Fin.cases ?_ (fun k=>?_) j
      · simp [h0]
      · rfl
    have hExt : (eval₂ (RingHom.id K) y (X 0^3*rename Fin.succ (homogeneousComponent 0 F) + X 0^2*rename Fin.succ (homogeneousComponent 1 F) + X 0*rename Fin.succ (homogeneousComponent 2 F) + rename Fin.succ (homogeneousComponent 3 F) : MvPolynomial (Fin 5) K)=0 ∧ ∀ j,eval₂ (RingHom.id K) y (pderiv j (X 0^3*rename Fin.succ (homogeneousComponent 0 F) + X 0^2*rename Fin.succ (homogeneousComponent 1 F) + X 0*rename Fin.succ (homogeneousComponent 2 F) + rename Fin.succ (homogeneousComponent 3 F) : MvPolynomial (Fin 5) K))=0) := hs
    have ht := singular_scale (RingHom.id K) ((X 0^3*rename Fin.succ (homogeneousComponent 0 F) + X 0^2*rename Fin.succ (homogeneousComponent 1 F) + X 0*rename Fin.succ (homogeneousComponent 2 F) + rename Fin.succ (homogeneousComponent 3 F) : MvPolynomial (Fin 5) K)) (homogenize3_hom F) ((y 0)⁻¹) y hExt
    rw [hxy] at ht
    apply hA x
    refine ⟨?_,?_⟩
    · rw [←homogenize3_affine_eval F hF x]
      exact ht.1
    · intro j
      rw [←homogenize3_affine_deriv F hF x j]
      exact ht.2 j.succ


theorem homogenize_exponent (m:Fin 4→₀ℕ) (k:ℕ) :
    Finsupp.single (0:Fin 5) k + m.mapDomain Fin.succ = m.cons k := by
  classical
  ext j
  refine Fin.cases ?_ (fun l=>?_) j
  · rw [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.cons_zero]
    have h : (0:Fin 5)∉Set.range (Fin.succ : Fin 4→Fin 5) := by
      rintro ⟨l,hl⟩
      exact Fin.succ_ne_zero l hl
    rw [Finsupp.mapDomain_of_notMem_range _ _ h,add_zero]
  · rw [Finsupp.add_apply,Finsupp.single_eq_of_ne (Fin.succ_ne_zero l),Finsupp.cons_succ,
      Finsupp.mapDomain_apply (Fin.succ_injective 4),zero_add]

theorem homogenize3_monomial_formula (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree  ≤  3) :
    (X 0^3*rename Fin.succ (homogeneousComponent 0 F) + X 0^2*rename Fin.succ (homogeneousComponent 1 F) + X 0*rename Fin.succ (homogeneousComponent 2 F) + rename Fin.succ (homogeneousComponent 3 F) : MvPolynomial (Fin 5) K) = ∑ m∈F.support,monomial (m.cons (3-m.degree)) (F.coeff m) := by
  classical
  have he : (X 0^3*rename Fin.succ (homogeneousComponent 0 F) + X 0^2*rename Fin.succ (homogeneousComponent 1 F) + X 0*rename Fin.succ (homogeneousComponent 2 F) + rename Fin.succ (homogeneousComponent 3 F) : MvPolynomial (Fin 5) K) = ∑ d∈range 4,(X 0: MvPolynomial (Fin 5) K)^(3-d)*
      rename Fin.succ (homogeneousComponent d F) := by
    simp [Finset.sum_range_succ]
  rw [he]
  simp_rw [homogeneousComponent_apply,map_sum,mul_sum,rename_monomial,
    X_pow_eq_monomial,monomial_mul,one_mul,homogenize_exponent,Finset.sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  have hd : m.degree < 4 := by
    have hh := (le_totalDegree hm).trans hF
    change m.degree  ≤  3 at hh
    omega
  rw [sum_eq_single_of_mem m.degree (mem_range.mpr hd)]
  · simp
  · intro d hd' hne
    simp [Ne.symm hne]


end Green68OfficialHomogenizeCore

/-! Canonical involution and fixed field for a finite field of cardinality p².
Credit @eetswa7 with OpenAI Dot agents. -/
namespace Green68QuadraticFrobeniusDescent
open Finset Polynomial
variable (p:ℕ) [Fact p.Prime] {E:Type*} [Field E] [Fintype E] [CharP E p]

theorem quadratic_frobenius (i:ZMod p→+*E) (hc:Fintype.card E=p^2) (hp:2<p) :
    ∃ σ:E≃+*E,
      (∀ a:E,σ (σ a)=a) ∧ (∀ a:ZMod p,σ (i a)=i a) ∧
      (∀ a:E,σ a=a→∃ b:ZMod p,i b=a) ∧
      (∃ θ:E,θ≠σ θ) ∧ (2:E)≠0 := by
  classical
  have hinv : Function.Involutive (frobenius E p) := by
    intro x
    simp only [frobenius_def,←pow_mul,←pow_two]
    rw [←hc,FiniteField.pow_card]
  let σ : E≃+*E := RingEquiv.ofBijective (frobenius E p) hinv.bijective
  have hσ (a:E) : σ a=a^p := rfl
  have hσi (a:ZMod p) : σ (i a)=i a := by
    rw [hσ,←map_pow,ZMod.pow_card]
  let R := (univ : Finset E).filter fun a=>σ a=a
  let I := (univ : Finset (ZMod p)).image i
  have hI : I.card=p := by
    rw [show I.card=(univ : Finset (ZMod p)).card from card_image_of_injective _ i.injective]
    simp [ZMod.card]
  have hIR : I⊆R := by
    intro a ha
    obtain ⟨x,hx,rfl⟩:=mem_image.mp ha
    exact mem_filter.mpr ⟨mem_univ _,hσi x⟩
  have hR : R.card ≤ p := by
    let P : E[X] := X^p-X
    have hp1 : 1<p := (Fact.out : p.Prime).one_lt
    have hP : P≠0 := FiniteField.X_pow_card_sub_X_ne_zero E hp1
    have hdeg : P.natDegree=p := FiniteField.X_pow_card_sub_X_natDegree_eq E hp1
    rw [←hdeg]
    apply card_le_degree_of_subset_roots
    intro x hx
    have hx' : x∈R := hx
    have hh := (mem_filter.mp hx').2
    apply (mem_roots hP).mpr
    change P.eval x=0
    simp [P,←hσ,hh]
  have hRI : R=I := eq_of_subset_of_card_le hIR (hR.trans_eq hI.symm) |>.symm
  have hfixed (a:E) (ha:σ a=a) : ∃ b:ZMod p,i b=a := by
    have h : a∈R := mem_filter.mpr ⟨mem_univ _,ha⟩
    rw [hRI] at h
    obtain ⟨b,_,hb⟩:=mem_image.mp h
    exact ⟨b,hb⟩
  have hθ : ∃ θ:E,θ≠σ θ := by
    by_contra! hh
    have hRU : R=univ := by
      ext a
      exact ⟨fun _=>mem_univ _,fun _=>mem_filter.mpr ⟨mem_univ _,(hh a).symm⟩⟩
    rw [hRU,card_univ,hc] at hR
    have hp1 : 1<p := by omega
    nlinarith
  have h2 : (2:E)≠0 := by
    intro hh
    have hh' : p∣2 := (CharP.cast_eq_zero_iff E p 2).mp hh
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hh')
  exact ⟨σ,hinv,hσi,hfixed,hθ,h2⟩

end Green68QuadraticFrobeniusDescent


/-! Actual conjugate normal form, lemma-only for future official reduction.
Credit @eetswa7 with OpenAI Dot agents. Refactors earlier verified homogeneous
coefficient result, using local polynomial definitions solely within a proof. -/
namespace Green68OfficialConjugateNormal
open MvPolynomial Finset
open scoped BigOperators
variable {K E : Type*} [Field K] [Field E]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem actual_normal_eval_nonzero (i : K →+* E) (G : MvPolynomial (Fin 5) K)
    (hG : G.IsHomogeneous 3)
    (hRG : ∀ x:Fin 5→K,x≠0→¬(eval x G=0 ∧ ∀ j,eval x (pderiv j G)=0))
    (s n : K) (a b : E) (hab : a≠b) (hs : a+b=i s) (hn : a*b=i n)
    (ha : eval₂ i ![1,a,0,0,0] G=0) (hb : eval₂ i ![1,b,0,0,0] G=0)
    (hda : ∀ j,eval₂ i ![1,a,0,0,0] (pderiv j G)=0)
    (hdb : ∀ j,eval₂ i ![1,b,0,0,0] (pderiv j G)=0) :
    ∃ (l : Fin 3→K) (A B R : MvPolynomial (Fin 3) K), l≠0 ∧
      A.totalDegree  ≤  2 ∧ B.totalDegree  ≤  2 ∧ R.totalDegree  ≤  3 ∧
      ∀ y : Fin 5→K, eval y G =
        (l 0*y 2+l 1*y 3+l 2*y 4)*(y 1^2-s*y 1*y 0+n*y 0^2)+
        y 0*eval ![y 2,y 3,y 4] A+y 1*eval ![y 2,y 3,y 4] B+
        eval ![y 2,y 3,y 4] R := by
  classical
  let cub (c d e f x : E) : E := c*x^3+d*x^2+e*x+f

  let cubDeriv (c d e x : E) : E := 3*c*x^2+2*d*x+e

  let quad (c d e x : E) : E := c*x^2+d*x+e

  have cubic_double_root_coefficients (c d e f a b : E)
      (hab : a ≠ b)
      (ha : cub c d e f a = 0) (hb : cub c d e f b = 0)
      (hda : cubDeriv c d e a = 0) (hdb : cubDeriv c d e b = 0) :
      c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
    have h₁ : (b-a)^2 * (d+c*(b+2*a)) = 0 := by
      unfold cub at ha hb
      unfold cubDeriv at hda
      linear_combination hb - ha - (b-a)*hda
    have h₂ : (a-b)^2 * (d+c*(a+2*b)) = 0 := by
      unfold cub at ha hb
      unfold cubDeriv at hdb
      linear_combination ha - hb - (a-b)*hdb
    have hu : d+c*(b+2*a)=0 :=
      (mul_eq_zero.mp h₁).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hab)))
    have hv : d+c*(a+2*b)=0 :=
      (mul_eq_zero.mp h₂).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hab))
    have hc' : c * (a-b) = 0 := by linear_combination hu-hv
    have hc : c = 0 := (mul_eq_zero.mp hc').resolve_right (sub_ne_zero.mpr hab)
    have hd : d = 0 := by simpa [hc] using hu
    have he : e = 0 := by simpa [cubDeriv,hc,hd] using hda
    have hf : f = 0 := by simpa [cub,hc,hd,he] using ha
    exact ⟨hc,hd,he,hf⟩

  have quadratic_two_roots_coefficients (c d e a b : E) (hab : a ≠ b)
      (ha : quad c d e a = 0) (hb : quad c d e b = 0) :
      d = -(c*(a+b)) ∧ e = c*a*b := by
    have h : (a-b)*(c*(a+b)+d)=0 := by
      unfold quad at ha hb
      linear_combination ha-hb
    have h' := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab)
    have hd : d = -(c*(a+b)) := by linear_combination h'
    have he : e = c*a*b := by
      unfold quad at ha
      linear_combination ha - a*h'
    exact ⟨hd,he⟩

  have descend_quadratic (i : K →+* E)
      (s n c d e : K) (a b : E) (hab : a ≠ b)
      (hs : a+b=i s) (hn : a*b=i n)
      (ha : quad (i c) (i d) (i e) a = 0)
      (hb : quad (i c) (i d) (i e) b = 0) :
      d = -(c*s) ∧ e = c*n := by
    obtain ⟨hd,he⟩ := quadratic_two_roots_coefficients _ _ _ _ _ hab ha hb
    constructor
    · apply i.injective
      simpa [hs] using hd
    · apply i.injective
      simpa [mul_assoc,hn] using he

  have descend_cubic (i : K →+* E)
      (c d e f : K) (a b : E) (hab : a ≠ b)
      (ha : cub (i c) (i d) (i e) (i f) a = 0)
      (hb : cub (i c) (i d) (i e) (i f) b = 0)
      (hda : cubDeriv (i c) (i d) (i e) a = 0)
      (hdb : cubDeriv (i c) (i d) (i e) b = 0) :
      c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
    obtain ⟨hc,hd,he,hf⟩ := cubic_double_root_coefficients _ _ _ _ _ _ hab ha hb hda hdb
    exact ⟨i.injective (by simpa using hc), i.injective (by simpa using hd),
      i.injective (by simpa using he), i.injective (by simpa using hf)⟩

  let vectors : List (Fin 5 → Fin 4) :=
    [![3,0,0,0,0],
    ![2,1,0,0,0],
    ![2,0,1,0,0],
    ![2,0,0,1,0],
    ![2,0,0,0,1],
    ![1,2,0,0,0],
    ![1,1,1,0,0],
    ![1,1,0,1,0],
    ![1,1,0,0,1],
    ![1,0,2,0,0],
    ![1,0,1,1,0],
    ![1,0,1,0,1],
    ![1,0,0,2,0],
    ![1,0,0,1,1],
    ![1,0,0,0,2],
    ![0,3,0,0,0],
    ![0,2,1,0,0],
    ![0,2,0,1,0],
    ![0,2,0,0,1],
    ![0,1,2,0,0],
    ![0,1,1,1,0],
    ![0,1,1,0,1],
    ![0,1,0,2,0],
    ![0,1,0,1,1],
    ![0,1,0,0,2],
    ![0,0,3,0,0],
    ![0,0,2,1,0],
    ![0,0,2,0,1],
    ![0,0,1,2,0],
    ![0,0,1,1,1],
    ![0,0,1,0,2],
    ![0,0,0,3,0],
    ![0,0,0,2,1],
    ![0,0,0,1,2],
    ![0,0,0,0,3]]

  have vectors_nodup : vectors.Nodup := by decide

  have vectors_cover (v : Fin 5 → Fin 4)
      (hv : (v 0).val+(v 1).val+(v 2).val+(v 3).val+(v 4).val=3) :
      v ∈ vectors := by
    revert v
    decide

  let encode (v : Fin 5 → Fin 4) : Fin 5 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun j => (v j).val)

  have encode_apply (v : Fin 5 → Fin 4) (j : Fin 5) :
      encode v j = (v j).val := rfl

  have encode_inj : Function.Injective encode := by
    intro v w h
    funext j
    apply Fin.ext
    exact congrArg (fun f : Fin 5 →₀ ℕ => f j) h

  let term (F : MvPolynomial (Fin 5) K) (v : Fin 5 → Fin 4) :
      MvPolynomial (Fin 5) K :=
    C (F.coeff (encode v)) * X 0^(v 0).val * X 1^(v 1).val *
      X 2^(v 2).val * X 3^(v 3).val * X 4^(v 4).val

  have term_eq (F : MvPolynomial (Fin 5) K) (v : Fin 5 → Fin 4) :
      term F v = monomial (encode v) (F.coeff (encode v)) := by
    rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [term,encode,Fin.prod_univ_succ]
    ring

  have support_covered (F : MvPolynomial (Fin 5) K)
      (hF : F.IsHomogeneous 3) :
      F.support ⊆ vectors.toFinset.map ⟨encode,encode_inj⟩ := by
    classical
    intro m hm
    have hd := hF.degree_eq_sum_deg_support hm
    change 3 = m.sum (fun _ e => e) at hd
    rw [Finsupp.sum_fintype _ _ (fun _=>rfl)] at hd
    simp [Fin.sum_univ_succ] at hd
    have hmle : ∀ j : Fin 5, m j < 4 := by
      intro j
      fin_cases j
      · change m 0 < 4
        omega
      · change m 1 < 4
        omega
      · change m 2 < 4
        omega
      · change m 3 < 4
        omega
      · change m 4 < 4
        omega
    let v : Fin 5 → Fin 4 := fun j => ⟨m j,hmle j⟩
    have hv : v ∈ vectors := vectors_cover v (by
      change m 0+m 1+m 2+m 3+m 4=3
      omega)
    refine Finset.mem_map.mpr ⟨v,List.mem_toFinset.mpr hv,?_⟩
    ext j
    rfl

  have expansion (F : MvPolynomial (Fin 5) K) (hF : F.IsHomogeneous 3) :
      F = (vectors.map (term F)).sum := by
    classical
    rw [← List.sum_toFinset _ vectors_nodup]
    calc
      F = ∑ m ∈ F.support, monomial m (F.coeff m) := (F.support_sum_monomial_coeff).symm
      _ = ∑ m ∈ vectors.toFinset.map ⟨encode,encode_inj⟩,
          monomial m (F.coeff m) := by
        apply Finset.sum_subset (support_covered F hF)
        intro m hm hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
      _ = ∑ v ∈ vectors.toFinset, monomial (encode v) (F.coeff (encode v)) := by
        rw [Finset.sum_map]
        rfl
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v hv
        exact (term_eq F v).symm

  let cc (F : MvPolynomial (Fin 5) K)
      (a b c d e : Fin 4) : K := F.coeff (encode ![a,b,c,d,e])

  let pureBinary (F : MvPolynomial (Fin 5) K) : MvPolynomial (Fin 5) K :=
    C (cc F 3 0 0 0 0) * X 0^3 +
    C (cc F 2 1 0 0 0) * X 0^2 * X 1 +
    C (cc F 1 2 0 0 0) * X 0 * X 1^2 +
    C (cc F 0 3 0 0 0) * X 1^3

  let lin2 (F : MvPolynomial (Fin 5) K) : MvPolynomial (Fin 5) K :=
    C (cc F 2 0 1 0 0) * X 0^2 +
    C (cc F 1 1 1 0 0) * X 0 * X 1 +
    C (cc F 0 2 1 0 0) * X 1^2

  let lin3 (F : MvPolynomial (Fin 5) K) : MvPolynomial (Fin 5) K :=
    C (cc F 2 0 0 1 0) * X 0^2 +
    C (cc F 1 1 0 1 0) * X 0 * X 1 +
    C (cc F 0 2 0 1 0) * X 1^2

  let lin4 (F : MvPolynomial (Fin 5) K) : MvPolynomial (Fin 5) K :=
    C (cc F 2 0 0 0 1) * X 0^2 +
    C (cc F 1 1 0 0 1) * X 0 * X 1 +
    C (cc F 0 2 0 0 1) * X 1^2

  let q0 (F : MvPolynomial (Fin 5) K) : MvPolynomial (Fin 5) K :=
    C (cc F 1 0 2 0 0) * X 2^2 +
    C (cc F 1 0 1 1 0) * X 2 * X 3 +
    C (cc F 1 0 1 0 1) * X 2 * X 4 +
    C (cc F 1 0 0 2 0) * X 3^2 +
    C (cc F 1 0 0 1 1) * X 3 * X 4 +
    C (cc F 1 0 0 0 2) * X 4^2

  let q1 (F : MvPolynomial (Fin 5) K) : MvPolynomial (Fin 5) K :=
    C (cc F 0 1 2 0 0) * X 2^2 +
    C (cc F 0 1 1 1 0) * X 2 * X 3 +
    C (cc F 0 1 1 0 1) * X 2 * X 4 +
    C (cc F 0 1 0 2 0) * X 3^2 +
    C (cc F 0 1 0 1 1) * X 3 * X 4 +
    C (cc F 0 1 0 0 2) * X 4^2

  let r3 (F : MvPolynomial (Fin 5) K) : MvPolynomial (Fin 5) K :=
    C (cc F 0 0 3 0 0) * X 2^3 +
    C (cc F 0 0 2 1 0) * X 2^2 * X 3 +
    C (cc F 0 0 2 0 1) * X 2^2 * X 4 +
    C (cc F 0 0 1 2 0) * X 2 * X 3^2 +
    C (cc F 0 0 1 1 1) * X 2 * X 3 * X 4 +
    C (cc F 0 0 1 0 2) * X 2 * X 4^2 +
    C (cc F 0 0 0 3 0) * X 3^3 +
    C (cc F 0 0 0 2 1) * X 3^2 * X 4 +
    C (cc F 0 0 0 1 2) * X 3 * X 4^2 +
    C (cc F 0 0 0 0 3) * X 4^3

  have decomposition (F : MvPolynomial (Fin 5) K) (hF : F.IsHomogeneous 3) :
      F = pureBinary F + X 2 * lin2 F + X 3 * lin3 F + X 4 * lin4 F + X 0 * q0 F + X 1 * q1 F + r3 F := by
    calc
      F = (vectors.map (term F)).sum := expansion F hF
      _ = _ := by
        simp [vectors,term,cc,pureBinary,lin2,lin3,lin4,q0,q1,r3]
        ring

  let atSlope (a : E) : Fin 5 → E := ![1,a,0,0,0]

  have evaluate_binary (i : K →+* E) (F : MvPolynomial (Fin 5) K)
      (hF : F.IsHomogeneous 3) (a : E) :
      (MvPolynomial.eval₂ i (atSlope a)) F =
        cub
          (i (cc F 0 3 0 0 0)) (i (cc F 1 2 0 0 0))
          (i (cc F 2 1 0 0 0)) (i (cc F 3 0 0 0 0)) a := by
    calc
      _ = (MvPolynomial.eval₂ i (atSlope a)) (pureBinary F + X 2 * lin2 F + X 3 * lin3 F + X 4 * lin4 F + X 0 * q0 F + X 1 * q1 F + r3 F) :=
        congrArg (MvPolynomial.eval₂ i (atSlope a)) (decomposition F hF)
      _ = _ := by
        simp [atSlope,pureBinary,lin2,lin3,lin4,q0,q1,r3,
          cub]
        ring

  have evaluate_deriv1 (i : K →+* E) (F : MvPolynomial (Fin 5) K)
      (hF : F.IsHomogeneous 3) (a : E) :
      (MvPolynomial.eval₂ i (atSlope a)) (pderiv 1 F) =
        cubDeriv (i (cc F 0 3 0 0 0)) (i (cc F 1 2 0 0 0)) (i (cc F 2 1 0 0 0)) a := by
    calc
      _ = (MvPolynomial.eval₂ i (atSlope a)) (pderiv 1 (pureBinary F + X 2 * lin2 F + X 3 * lin3 F + X 4 * lin4 F + X 0 * q0 F + X 1 * q1 F + r3 F)) :=
        congrArg (fun G => (MvPolynomial.eval₂ i (atSlope a)) (pderiv 1 G))
          (decomposition F hF)
      _ = _ := by
        simp [atSlope,pureBinary,lin2,lin3,lin4,q0,q1,r3,pderiv_X,
          cubDeriv]
        ring

  have evaluate_deriv2 (i : K →+* E) (F : MvPolynomial (Fin 5) K)
      (hF : F.IsHomogeneous 3) (a : E) :
      (MvPolynomial.eval₂ i (atSlope a)) (pderiv 2 F) =
        quad (i (cc F 0 2 1 0 0)) (i (cc F 1 1 1 0 0)) (i (cc F 2 0 1 0 0)) a := by
    calc
      _ = (MvPolynomial.eval₂ i (atSlope a)) (pderiv 2 (pureBinary F + X 2 * lin2 F + X 3 * lin3 F + X 4 * lin4 F + X 0 * q0 F + X 1 * q1 F + r3 F)) :=
        congrArg (fun G => (MvPolynomial.eval₂ i (atSlope a)) (pderiv 2 G))
          (decomposition F hF)
      _ = _ := by
        simp [atSlope,pureBinary,lin2,lin3,lin4,q0,q1,r3,pderiv_X,
          quad]
        ring

  have evaluate_deriv3 (i : K →+* E) (F : MvPolynomial (Fin 5) K)
      (hF : F.IsHomogeneous 3) (a : E) :
      (MvPolynomial.eval₂ i (atSlope a)) (pderiv 3 F) =
        quad (i (cc F 0 2 0 1 0)) (i (cc F 1 1 0 1 0)) (i (cc F 2 0 0 1 0)) a := by
    calc
      _ = (MvPolynomial.eval₂ i (atSlope a)) (pderiv 3 (pureBinary F + X 2 * lin2 F + X 3 * lin3 F + X 4 * lin4 F + X 0 * q0 F + X 1 * q1 F + r3 F)) :=
        congrArg (fun G => (MvPolynomial.eval₂ i (atSlope a)) (pderiv 3 G))
          (decomposition F hF)
      _ = _ := by
        simp [atSlope,pureBinary,lin2,lin3,lin4,q0,q1,r3,pderiv_X,
          quad]
        ring

  have evaluate_deriv4 (i : K →+* E) (F : MvPolynomial (Fin 5) K)
      (hF : F.IsHomogeneous 3) (a : E) :
      (MvPolynomial.eval₂ i (atSlope a)) (pderiv 4 F) =
        quad (i (cc F 0 2 0 0 1)) (i (cc F 1 1 0 0 1)) (i (cc F 2 0 0 0 1)) a := by
    calc
      _ = (MvPolynomial.eval₂ i (atSlope a)) (pderiv 4 (pureBinary F + X 2 * lin2 F + X 3 * lin3 F + X 4 * lin4 F + X 0 * q0 F + X 1 * q1 F + r3 F)) :=
        congrArg (fun G => (MvPolynomial.eval₂ i (atSlope a)) (pderiv 4 G))
          (decomposition F hF)
      _ = _ := by
        simp [atSlope,pureBinary,lin2,lin3,lin4,q0,q1,r3,pderiv_X,
          quad]
        ring

  /- Exact polynomial identity for any homogeneous cubic in the specified
  rational coordinates and a pair of distinct extension-field singular slopes. -/
  have actual_normal_form (i : K →+* E) (F : MvPolynomial (Fin 5) K)
      (hF : F.IsHomogeneous 3) (s n : K) (a b : E) (hab : a ≠ b)
      (hs : a+b=i s) (hn : a*b=i n)
      (ha : (MvPolynomial.eval₂ i (atSlope a)) F = 0)
      (hb : (MvPolynomial.eval₂ i (atSlope b)) F = 0)
      (hda : ∀ j : Fin 5, (MvPolynomial.eval₂ i (atSlope a)) (pderiv j F)=0)
      (hdb : ∀ j : Fin 5, (MvPolynomial.eval₂ i (atSlope b)) (pderiv j F)=0) :
      F = (X 1^2-C s*X 1*X 0+C n*X 0^2)*(C (cc F 0 2 1 0 0)*X 2+C (cc F 0 2 0 1 0)*X 3+C (cc F 0 2 0 0 1)*X 4) + X 0*q0 F + X 1*q1 F + r3 F := by
    have h1a := hda 1
    have h1b := hdb 1
    rw [evaluate_binary i F hF] at ha hb
    rw [evaluate_deriv1 i F hF] at h1a h1b
    obtain ⟨hc,hd,he,hf⟩ := descend_cubic i
      (cc F 0 3 0 0 0) (cc F 1 2 0 0 0) (cc F 2 1 0 0 0) (cc F 3 0 0 0 0) a b hab ha hb h1a h1b
    have h2a := hda 2
    have h2b := hdb 2
    rw [evaluate_deriv2 i F hF] at h2a h2b
    obtain ⟨h2d,h2e⟩ := descend_quadratic i s n
      (cc F 0 2 1 0 0) (cc F 1 1 1 0 0) (cc F 2 0 1 0 0) a b hab hs hn h2a h2b
    have h3a := hda 3
    have h3b := hdb 3
    rw [evaluate_deriv3 i F hF] at h3a h3b
    obtain ⟨h3d,h3e⟩ := descend_quadratic i s n
      (cc F 0 2 0 1 0) (cc F 1 1 0 1 0) (cc F 2 0 0 1 0) a b hab hs hn h3a h3b
    have h4a := hda 4
    have h4b := hdb 4
    rw [evaluate_deriv4 i F hF] at h4a h4b
    obtain ⟨h4d,h4e⟩ := descend_quadratic i s n
      (cc F 0 2 0 0 1) (cc F 1 1 0 0 1) (cc F 2 0 0 0 1) a b hab hs hn h4a h4b
    calc
      F = pureBinary F + X 2 * lin2 F + X 3 * lin3 F + X 4 * lin4 F + X 0 * q0 F + X 1 * q1 F + r3 F := decomposition F hF
      _ = _ := by
        simp [pureBinary,lin2,lin3,lin4,hc,hd,he,hf,h2d,h2e,h3d,h3e,h4d,h4e]
        ring

  let q0T (F : MvPolynomial (Fin 5) K) : MvPolynomial (Fin 3) K :=
    C (cc F 1 0 2 0 0) * X 0^2 +
    C (cc F 1 0 1 1 0) * X 0 * X 1 +
    C (cc F 1 0 1 0 1) * X 0 * X 2 +
    C (cc F 1 0 0 2 0) * X 1^2 +
    C (cc F 1 0 0 1 1) * X 1 * X 2 +
    C (cc F 1 0 0 0 2) * X 2^2

  have q0_rename (F : MvPolynomial (Fin 5) K) :
      q0 F = rename (fun j : Fin 3 => j.succ.succ) (q0T F) := by
    simp [q0,q0T]

  have q0T_homogeneous (F : MvPolynomial (Fin 5) K) :
      (q0T F).IsHomogeneous 2 := by
    unfold q0T
    exact (((((isHomogeneous_C_mul_X_pow _ (0:Fin 3) 2).add ((isHomogeneous_C_mul_X _ (0:Fin 3)).mul (isHomogeneous_X K (1:Fin 3)))).add ((isHomogeneous_C_mul_X _ (0:Fin 3)).mul (isHomogeneous_X K (2:Fin 3)))).add (isHomogeneous_C_mul_X_pow _ (1:Fin 3) 2)).add ((isHomogeneous_C_mul_X _ (1:Fin 3)).mul (isHomogeneous_X K (2:Fin 3)))).add (isHomogeneous_C_mul_X_pow _ (2:Fin 3) 2)

  let q1T (F : MvPolynomial (Fin 5) K) : MvPolynomial (Fin 3) K :=
    C (cc F 0 1 2 0 0) * X 0^2 +
    C (cc F 0 1 1 1 0) * X 0 * X 1 +
    C (cc F 0 1 1 0 1) * X 0 * X 2 +
    C (cc F 0 1 0 2 0) * X 1^2 +
    C (cc F 0 1 0 1 1) * X 1 * X 2 +
    C (cc F 0 1 0 0 2) * X 2^2

  have q1_rename (F : MvPolynomial (Fin 5) K) :
      q1 F = rename (fun j : Fin 3 => j.succ.succ) (q1T F) := by
    simp [q1,q1T]

  have q1T_homogeneous (F : MvPolynomial (Fin 5) K) :
      (q1T F).IsHomogeneous 2 := by
    unfold q1T
    exact (((((isHomogeneous_C_mul_X_pow _ (0:Fin 3) 2).add ((isHomogeneous_C_mul_X _ (0:Fin 3)).mul (isHomogeneous_X K (1:Fin 3)))).add ((isHomogeneous_C_mul_X _ (0:Fin 3)).mul (isHomogeneous_X K (2:Fin 3)))).add (isHomogeneous_C_mul_X_pow _ (1:Fin 3) 2)).add ((isHomogeneous_C_mul_X _ (1:Fin 3)).mul (isHomogeneous_X K (2:Fin 3)))).add (isHomogeneous_C_mul_X_pow _ (2:Fin 3) 2)

  let r3T (F : MvPolynomial (Fin 5) K) : MvPolynomial (Fin 3) K :=
    C (cc F 0 0 3 0 0) * X 0^3 +
    C (cc F 0 0 2 1 0) * X 0^2 * X 1 +
    C (cc F 0 0 2 0 1) * X 0^2 * X 2 +
    C (cc F 0 0 1 2 0) * X 0 * X 1^2 +
    C (cc F 0 0 1 1 1) * X 0 * X 1 * X 2 +
    C (cc F 0 0 1 0 2) * X 0 * X 2^2 +
    C (cc F 0 0 0 3 0) * X 1^3 +
    C (cc F 0 0 0 2 1) * X 1^2 * X 2 +
    C (cc F 0 0 0 1 2) * X 1 * X 2^2 +
    C (cc F 0 0 0 0 3) * X 2^3

  have r3_rename (F : MvPolynomial (Fin 5) K) :
      r3 F = rename (fun j : Fin 3 => j.succ.succ) (r3T F) := by
    simp [r3,r3T]

  have r3T_homogeneous (F : MvPolynomial (Fin 5) K) :
      (r3T F).IsHomogeneous 3 := by
    unfold r3T
    exact (((((((((isHomogeneous_C_mul_X_pow _ (0:Fin 3) 3).add ((isHomogeneous_C_mul_X_pow _ (0:Fin 3) 2).mul (isHomogeneous_X K (1:Fin 3)))).add ((isHomogeneous_C_mul_X_pow _ (0:Fin 3) 2).mul (isHomogeneous_X K (2:Fin 3)))).add ((isHomogeneous_C_mul_X _ (0:Fin 3)).mul (isHomogeneous_X_pow (R := K) (1:Fin 3) 2))).add (((isHomogeneous_C_mul_X _ (0:Fin 3)).mul (isHomogeneous_X K (1:Fin 3))).mul (isHomogeneous_X K (2:Fin 3)))).add ((isHomogeneous_C_mul_X _ (0:Fin 3)).mul (isHomogeneous_X_pow (R := K) (2:Fin 3) 2))).add (isHomogeneous_C_mul_X_pow _ (1:Fin 3) 3)).add ((isHomogeneous_C_mul_X_pow _ (1:Fin 3) 2).mul (isHomogeneous_X K (2:Fin 3)))).add ((isHomogeneous_C_mul_X _ (1:Fin 3)).mul (isHomogeneous_X_pow (R := K) (2:Fin 3) 2))).add (isHomogeneous_C_mul_X_pow _ (2:Fin 3) 3)

  let lT (F : MvPolynomial (Fin 5) K) : MvPolynomial (Fin 3) K :=
    C (cc F 0 2 1 0 0)*X 0 + C (cc F 0 2 0 1 0)*X 1 + C (cc F 0 2 0 0 1)*X 2

  have lT_homogeneous (F : MvPolynomial (Fin 5) K) : (lT F).IsHomogeneous 1 := by
    unfold lT
    exact ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add
      (isHomogeneous_C_mul_X _ _)

  /- Homogeneous normal form with the actual transverse polynomials in exactly
  three variables, and degrees 1,2,2,3 established in the kernel. -/

  let l : Fin 3→K := ![cc G 0 2 1 0 0,cc G 0 2 0 1 0,cc G 0 2 0 0 1]
  have hform := actual_normal_form i G hG s n a b hab hs hn ha hb hda hdb
  have hl : l≠0 := by
    intro h
    have h0 : cc G 0 2 1 0 0=0 := congrFun h 0
    have h1 : cc G 0 2 0 1 0=0 := congrFun h 1
    have h2 : cc G 0 2 0 0 1=0 := congrFun h 2
    have hG' : G=X 0*q0 G+X 1*q1 G+r3 G := by simpa [h0,h1,h2] using hform
    have hv : (![1,0,0,0,0] : Fin 5→K)≠0 := by
      intro he
      have hh:=congrFun he 0
      simp [atSlope] at hh
    apply hRG (![1,0,0,0,0] : Fin 5→K) hv
    constructor
    · nth_rw 1 [hG']
      simp [atSlope,q0,q1,r3]
    · intro j
      fin_cases j <;> nth_rw 1 [hG'] <;> simp [atSlope,q0,q1,r3,pderiv_X]
  refine ⟨l,q0T G,q1T G,r3T G,hl,
    (q0T_homogeneous G).totalDegree_le,(q1T_homogeneous G).totalDegree_le,
    (r3T_homogeneous G).totalDegree_le,?_⟩
  intro y
  rw [q0_rename,q1_rename,r3_rename] at hform
  have hval := congrArg (MvPolynomial.eval y) hform
  have hbase : (y ∘ (fun j : Fin 3=>j.succ.succ)) = ![y 2,y 3,y 4] := by
    ext j
    fin_cases j <;> rfl
  simp only [map_add,map_mul,map_sub,map_pow,eval_X,eval_C,eval_rename,hbase] at hval
  change eval y G =
        (cc G 0 2 1 0 0*y 2+cc G 0 2 0 1 0*y 3+cc G 0 2 0 0 1*y 4)*(y 1^2-s*y 1*y 0+n*y 0^2)+
        y 0*eval ![y 2,y 3,y 4] (q0T G)+y 1*eval ![y 2,y 3,y 4] (q1T G)+
        eval ![y 2,y 3,y 4] (r3T G)
  linear_combination hval

end Green68OfficialConjugateNormal


namespace Green68GeneralProjectiveChart
open Finset MvPolynomial
variable {K : Type*} [Field K] [DecidableEq K]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hom_line (x v : (Fin 4 → K)) (t : K) : (Fin.cons 1) (x+t•v)=(Fin.cons 1) x+t•(Fin.cons 0) v := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem denom_line (L : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (x v : (Fin 4 → K)) (t : K) :
    (fun x => L (Fin.cons 1 x) 0) (x+t•v)=(fun x => L (Fin.cons 1 x) 0) x+t*L ((Fin.cons 0) v) 0 := by
  simp [hom_line]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hom_chart (L : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (x : (Fin 4 → K)) (hx : (fun x => L (Fin.cons 1 x) 0) x≠0) :
    (Fin.cons 1) ((fun x (i : Fin 4) => L (Fin.cons 1 x) i.succ / L (Fin.cons 1 x) 0) x)=((fun x => L (Fin.cons 1 x) 0) x)⁻¹ • L ((Fin.cons 1) x) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simpa [] using (inv_mul_cancel₀ hx).symm
  · simp [div_eq_mul_inv,mul_comm]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inverse_denom (L : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (x : (Fin 4 → K)) (hx : (fun x => L (Fin.cons 1 x) 0) x≠0) :
    (fun x => L.symm (Fin.cons 1 x) 0) ((fun x (i : Fin 4) => L (Fin.cons 1 x) i.succ / L (Fin.cons 1 x) 0) x)=((fun x => L (Fin.cons 1 x) 0) x)⁻¹ := by
  dsimp only
  rw [hom_chart L x hx,map_smul,L.symm_apply_apply]
  simp []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem chart_inverse (L : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (x : (Fin 4 → K)) (hx : (fun x => L (Fin.cons 1 x) 0) x≠0) :
    (fun x (i : Fin 4) => L.symm (Fin.cons 1 x) i.succ / L.symm (Fin.cons 1 x) 0) ((fun x (i : Fin 4) => L (Fin.cons 1 x) i.succ / L (Fin.cons 1 x) 0) x)=x := by
  funext i
  change L.symm ((Fin.cons 1) ((fun x (i : Fin 4) => L (Fin.cons 1 x) i.succ / L (Fin.cons 1 x) 0) x)) i.succ / L.symm ((Fin.cons 1) ((fun x (i : Fin 4) => L (Fin.cons 1 x) i.succ / L (Fin.cons 1 x) 0) x)) 0 = x i
  rw [hom_chart L x hx,map_smul,L.symm_apply_apply]
  simp [div_eq_mul_inv,hx,mul_assoc,mul_left_comm,mul_comm]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem chart_line (L : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (x v : (Fin 4 → K)) (t : K)
    (hx : (fun x => L (Fin.cons 1 x) 0) x≠0) (ht : (fun x => L (Fin.cons 1 x) 0) (x+t•v)≠0) :
    (fun x (i : Fin 4) => L (Fin.cons 1 x) i.succ / L (Fin.cons 1 x) 0) (x+t•v)=(fun x (i : Fin 4) => L (Fin.cons 1 x) i.succ / L (Fin.cons 1 x) 0) x + (t/(fun x => L (Fin.cons 1 x) 0) (x+t•v))•(fun x v (i : Fin 4) => L (Fin.cons 0 v) i.succ - L (Fin.cons 0 v) 0 * (L (Fin.cons 1 x) i.succ / L (Fin.cons 1 x) 0)) x v := by
  rw [denom_line] at ht
  funext i
  dsimp only
  simp only [hom_line,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,denom_line]
  change (L ((Fin.cons 1) x) i.succ+t*L ((Fin.cons 0) v) i.succ)/((fun x => L (Fin.cons 1 x) 0) x+t*L ((Fin.cons 0) v) 0) =
    L ((Fin.cons 1) x) i.succ/(fun x => L (Fin.cons 1 x) 0) x + (t/((fun x => L (Fin.cons 1 x) 0) x+t*L ((Fin.cons 0) v) 0))*
      (L ((Fin.cons 0) v) i.succ-L ((Fin.cons 0) v) 0*(L ((Fin.cons 1) x) i.succ/(fun x => L (Fin.cons 1 x) 0) x))
  field_simp [hx,ht] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem collinear_image (L : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (S : Set ((Fin 4 → K)))
    (hchart : ∀ x∈S,(fun x => L (Fin.cons 1 x) 0) x≠0) (hcol : Collinear K S) :
    Collinear K ((fun x (i : Fin 4) => L (Fin.cons 1 x) i.succ / L (Fin.cons 1 x) 0) '' S) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simpa using hcol
  · rw [collinear_iff_of_mem ha] at hcol
    obtain ⟨v,hv⟩ := hcol
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨(fun x (i : Fin 4) => L (Fin.cons 1 x) i.succ / L (Fin.cons 1 x) 0) a,(fun x v (i : Fin 4) => L (Fin.cons 0 v) i.succ - L (Fin.cons 0 v) 0 * (L (Fin.cons 1 x) i.succ / L (Fin.cons 1 x) 0)) a v,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨s,hs⟩ := hv x hx
    change x=s•v+a at hs
    have e : x=a+s•v := by simpa [add_comm] using hs
    rw [e] at hx
    refine ⟨s/(fun x => L (Fin.cons 1 x) 0) (a+s•v),?_⟩
    change (fun x (i : Fin 4) => L (Fin.cons 1 x) i.succ / L (Fin.cons 1 x) 0) x=(s/(fun x => L (Fin.cons 1 x) 0) (a+s•v))•(fun x v (i : Fin 4) => L (Fin.cons 0 v) i.succ - L (Fin.cons 0 v) 0 * (L (Fin.cons 1 x) i.succ / L (Fin.cons 1 x) 0)) a v+(fun x (i : Fin 4) => L (Fin.cons 1 x) i.succ / L (Fin.cons 1 x) 0) a
    rw [e,chart_line L a v s (hchart a ha) (hchart _ hx),add_comm]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem chart_card (L : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (S : Finset ((Fin 4 → K)))
    (hchart : ∀ x∈S,(fun x => L (Fin.cons 1 x) 0) x≠0) :
    (S.image ((fun x (i : Fin 4) => L (Fin.cons 1 x) i.succ / L (Fin.cons 1 x) 0))).card=S.card := by
  apply card_image_of_injOn
  intro x hx y hy h
  rw [← chart_inverse L x (hchart x hx), ← chart_inverse L y (hchart y hy), h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem chart_cap (L : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) (B : Finset ((Fin 4 → K)))
    (hchart : ∀ x∈B,(fun x => L (Fin.cons 1 x) 0) x≠0)
    (cap : ∀ S⊆B,S.card=3 → ¬Collinear K (S:Set ((Fin 4 → K)))) :
    ∀ S⊆B.image ((fun x (i : Fin 4) => L (Fin.cons 1 x) i.succ / L (Fin.cons 1 x) 0)),S.card=3 → ¬Collinear K (S:Set ((Fin 4 → K))) := by
  classical
  intro S hS hcard hcol
  have hS1 : ∀ y∈S,(fun x => L.symm (Fin.cons 1 x) 0) y≠0 := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hS hy)
    rw [inverse_denom L x (hchart x hx)]
    exact inv_ne_zero (hchart x hx)
  let T := S.image ((fun x (i : Fin 4) => L.symm (Fin.cons 1 x) i.succ / L.symm (Fin.cons 1 x) 0))
  have hT : T⊆B := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hS hy)
    simpa [chart_inverse L x (hchart x hx)] using hx
  apply cap T hT ((chart_card L.symm S hS1).trans hcard)
  rw [Finset.coe_image]
  exact collinear_image L.symm (S:Set ((Fin 4 → K))) hS1 hcol


end Green68GeneralProjectiveChart

namespace Green68ProjectiveChartLossBound
open Finset
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pivot_hyperplane_cap_bound (S:Finset (Fin 4→K))
    (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (a b c d e:K) (hc:c≠0)
    (hz:∀ x∈S,a+b*x 0+c*x 1+d*x 2+e*x 3=0) :
    S.card ≤ 2*(Fintype.card K)^2 := by
  classical
  have hf (w:K×K) : (S.filter fun x=>(x 0,x 2)=w).card ≤ 2 :=by
    by_contra! h
    obtain ⟨T,hTU,hT⟩:=exists_subset_card_eq (by omega:3 ≤ (S.filter fun x=>(x 0,x 2)=w).card)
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
    _ ≤ ∑ _w:K×K,2 :=sum_le_sum (fun w _=>hf w)
    _= _ :=by simp [pow_two,mul_comm,mul_left_comm,mul_assoc]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma affine_form_cap_bound (S:Finset (Fin 4→K))
    (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (a:K) (c:Fin 4→K) (hn:a≠0∨c≠0)
    (hz:∀ x∈S,a+∑ i:Fin 4,c i*x i=0) :
    S.card ≤ 2*(Fintype.card K)^2 := by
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

/- Nonzero leading coordinate of a rational projective transform defines
either an empty discarded affine locus or an affine hyperplane. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma common_chart_discard_bound
    (L:(Fin 5→K)≃ₗ[K](Fin 5→K))
    (S:Finset (Fin 4→K))
    (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))) :
    (S.filter fun x=>L (Fin.cons 1 x) 0=0).card ≤ 2*(Fintype.card K)^2 :=by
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

namespace Green68OfficialPivot
variable {K:Type*} [Field K] [DecidableEq K]
/- New leading coordinate equals the nonzero linear transverse form,
other two pair coordinates unchanged and transverse inverse independent
of those pair coordinates. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem pivot_exists (a b c : K) (h : a≠0 ∨ b≠0 ∨ c≠0) :
    ∃ T : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K), ∃ R : (Fin 3→K)→(Fin 3→K),
      R 0=0 ∧ ∀ y:(Fin 5 → K), (T.symm y) 0=y 1 ∧ (T.symm y) 1=y 3 ∧
        ![ (T.symm y) 2, (T.symm y) 3, (T.symm y) 4] = R ![y 0,y 2,y 4] ∧
        a*(T.symm y) 2+b*(T.symm y) 3+c*(T.symm y) 4=y 0 := by
  rcases h with ha | hb | hc
  · let T : (Fin 5→K) ≃ₗ[K] (Fin 5→K) := {
      toFun y := ![a*y 2+b*y 3+c*y 4,y 0,y 3,y 1,y 4]
      invFun y := ![y 1,y 3,(y 0-b*y 2-c*y 4)/a,y 2,y 4]
      map_add' x y := by
        ext i
        fin_cases i <;> simp [Pi.add_apply] <;> ring
      map_smul' t y := by
        ext i
        fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring
      left_inv y := by
        ext i
        fin_cases i <;> simp <;> field_simp [ha] <;> ring
      right_inv y := by
        ext i
        fin_cases i <;> simp <;> field_simp [ha] <;> ring
    }
    refine ⟨T,fun z=>![(z 0-b*z 1-c*z 2)/a,z 1,z 2],?_,?_⟩
    · ext i
      fin_cases i <;> simp
    · intro y
      refine ⟨rfl,rfl,rfl,?_⟩
      change a*((y 0-b*y 2-c*y 4)/a)+
        b*(y 2)+
        c*(y 4)=y 0
      field_simp [ha]
      ring
  · let T : (Fin 5→K) ≃ₗ[K] (Fin 5→K) := {
      toFun y := ![a*y 2+b*y 3+c*y 4,y 0,y 2,y 1,y 4]
      invFun y := ![y 1,y 3,y 2,(y 0-a*y 2-c*y 4)/b,y 4]
      map_add' x y := by
        ext i
        fin_cases i <;> simp [Pi.add_apply] <;> ring
      map_smul' t y := by
        ext i
        fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring
      left_inv y := by
        ext i
        fin_cases i <;> simp <;> field_simp [hb] <;> ring
      right_inv y := by
        ext i
        fin_cases i <;> simp <;> field_simp [hb] <;> ring
    }
    refine ⟨T,fun z=>![z 1,(z 0-a*z 1-c*z 2)/b,z 2],?_,?_⟩
    · ext i
      fin_cases i <;> simp
    · intro y
      refine ⟨rfl,rfl,rfl,?_⟩
      change a*(y 2)+
        b*((y 0-a*y 2-c*y 4)/b)+
        c*(y 4)=y 0
      field_simp [hb]
      ring
  · let T : (Fin 5→K) ≃ₗ[K] (Fin 5→K) := {
      toFun y := ![a*y 2+b*y 3+c*y 4,y 0,y 2,y 1,y 3]
      invFun y := ![y 1,y 3,y 2,y 4,(y 0-a*y 2-b*y 4)/c]
      map_add' x y := by
        ext i
        fin_cases i <;> simp [Pi.add_apply] <;> ring
      map_smul' t y := by
        ext i
        fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring
      left_inv y := by
        ext i
        fin_cases i <;> simp <;> field_simp [hc] <;> ring
      right_inv y := by
        ext i
        fin_cases i <;> simp <;> field_simp [hc] <;> ring
    }
    refine ⟨T,fun z=>![z 1,z 2,(z 0-a*z 1-b*z 2)/c],?_,?_⟩
    · ext i
      fin_cases i <;> simp
    · intro y
      refine ⟨rfl,rfl,rfl,?_⟩
      change a*(y 2)+
        b*(y 4)+
        c*((y 0-a*y 2-b*y 4)/c)=y 0
      field_simp [hc]
      ring



end Green68OfficialPivot
namespace Green68OfficialConjugateCapModel
open Finset MvPolynomial Green68GeneralProjectiveChart
variable {K : Type*} [Field K]

variable {E : Type*} [Field E]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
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


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cubic_scale (G:MvPolynomial (Fin 5) K) (hG:G.IsHomogeneous 3) (t:K) (y:Fin 5→K) :
    eval (t•y) G=t^3*eval y G := by
  simpa only [eval₂_id] using homogeneous_eval₂_scale (RingHom.id K) G hG t y

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma conic_bind_affine_degree_le {σ τ:Type*} (g : σ→MvPolynomial τ K)
    (hg : ∀ i,(g i).totalDegree ≤ 1) (P:MvPolynomial σ K) :
    (bind₁ g P).totalDegree ≤ P.totalDegree := by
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem normalized_cap_model
    (p:ℕ) [Fact p.Prime]
    (G:MvPolynomial (Fin 5) (ZMod p)) (hG:G.IsHomogeneous 3)
    (U:(Fin 5 → ZMod p)≃ₗ[ZMod p](Fin 5 → ZMod p))
    (F:MvPolynomial (Fin 4) (ZMod p))
    (hF:∀ x:(Fin 4 → ZMod p),eval x F=eval (U ((Fin.cons 1) x)) G)
    (s n:ZMod p) (l : Fin 3 → ZMod p) (hl : l ≠ 0)
    (A0 B0 R0 : MvPolynomial (Fin 3) (ZMod p))
    (hA0:A0.totalDegree ≤ 2) (hB0:B0.totalDegree ≤ 2) (hR0:R0.totalDegree ≤ 3)
    (hnormal : ∀ y : Fin 5→ZMod p, eval y G =
      (l 0*y 2+l 1*y 3+l 2*y 4)*((y 1)^2-s*y 1*y 0+n*(y 0)^2)+
        y 0*eval ![y 2,y 3,y 4] A0+y 1*eval ![y 2,y 3,y 4] B0+
        eval ![y 2,y 3,y 4] R0)
    (haniso : ∀ x z : ZMod p,z^2-s*z*x+n*x^2=0→x=0∧z=0)
    (S:Finset ((Fin 4 → ZMod p)))
    (cap:∀ W⊆S,W.card=3→¬Collinear (ZMod p) (W:Set ((Fin 4 → ZMod p))))
    (hz:∀ x∈S,eval x F=0) :
    ∃ (V:Finset ((Fin 4 → ZMod p))) (A B R:MvPolynomial (Fin 2) (ZMod p)),
      S.card ≤ V.card+2*p^2 ∧
      (∀ W⊆V,W.card=3→¬Collinear (ZMod p) (W:Set ((Fin 4 → ZMod p)))) ∧
      A.totalDegree ≤ 2 ∧ B.totalDegree ≤ 2 ∧ R.totalDegree ≤ 3 ∧
      (∀ x z : ZMod p,z^2-s*z*x+n*x^2=0→x=0 ∧ z=0) ∧
      (∀ y∈V,((y 2)^2-s*y 2*y 0+n*(y 0)^2)+y 0*eval ![y 1,y 3] A+
        y 2*eval ![y 1,y 3] B+eval ![y 1,y 3] R=0) := by
  classical
  have hL : l 0 ≠ 0 ∨ l 1 ≠ 0 ∨ l 2 ≠ 0 := by
    by_contra! hh
    apply hl
    funext j
    fin_cases j <;> simp [hh.1,hh.2.1,hh.2.2]
  obtain ⟨T,f,hf,hT⟩:=Green68OfficialPivot.pivot_exists _ _ _ hL
  let L:=U.trans T
  let S' := S.filter fun x=>(fun x => L (Fin.cons 1 x) 0) x≠0
  let V := S'.image ((fun x (i : Fin 4) => L (Fin.cons 1 x) i.succ / L (Fin.cons 1 x) 0))
  have hd : ∀ x∈S',(fun x => L (Fin.cons 1 x) 0) x≠0 :=fun x hx=>(mem_filter.mp hx).2
  have hVcard : V.card=S'.card :=chart_card L S' hd
  have hcap' : ∀ W⊆S',W.card=3→¬Collinear (ZMod p) (W:Set ((Fin 4 → ZMod p))) :=
    fun W hW hcard=>cap W (hW.trans (filter_subset _ _)) hcard
  have hVcap : ∀ W⊆V,W.card=3→¬Collinear (ZMod p) (W:Set ((Fin 4 → ZMod p))) :=
    chart_cap L S' hd hcap'
  have hlose := Green68ProjectiveChartLossBound.common_chart_discard_bound L S cap
  have hS : S.card ≤ V.card+2*p^2 :=by
    have hsplit:=card_filter_add_card_filter_not (s:=S) (p:=fun x=>(fun x => L (Fin.cons 1 x) 0) x=0)
    rw [←hVcard] at hsplit
    simp [ZMod.card] at hlose
    change (S.filter fun x=>(fun x => L (Fin.cons 1 x) 0) x=0).card ≤ 2*p^2 at hlose
    omega
  let g (j:Fin 3) : MvPolynomial (Fin 2) (ZMod p) :=
    C ((T.symm (Pi.single (0:Fin 5) 1)) j.succ.succ)+
    C ((T.symm (Pi.single (2:Fin 5) 1)) j.succ.succ)*X 0+
    C ((T.symm (Pi.single (4:Fin 5) 1)) j.succ.succ)*X 1
  have hgdeg (j:Fin 3) : (g j).totalDegree ≤ 1 :=by
    unfold g
    apply (totalDegree_add _ _).trans
    apply max_le
    · apply (totalDegree_add _ _).trans
      apply max_le
      · simp
      · exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)
  have hgEval (u v:ZMod p) (j:Fin 3) :
      eval ![u,v] (g j)=f ![1,u,v] j :=by
    let z:(Fin 5 → ZMod p):=![1,0,u,0,v]
    have hbase :=(hT z).2.2.1
    have hz' : z=(Pi.single (0:Fin 5) 1)+u•(Pi.single (2:Fin 5) 1)+v•(Pi.single (4:Fin 5) 1) :=by
      funext k
      fin_cases k <;> simp [z,Pi.single_apply]
    have hb' : (T.symm z) j.succ.succ = f ![1,u,v] j :=by
      have hh:=congrFun hbase j
      fin_cases j <;> simpa [z] using hh
    rw [←hb',hz']
    simp [g, map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  have bindEval (P:MvPolynomial (Fin 3) (ZMod p)) (y:(Fin 4 → ZMod p)) :
      eval ![y 1,y 3] (bind₁ g P)=eval (f ![1,y 1,y 3]) P :=by
    change eval₂Hom (RingHom.id _) ![y 1,y 3] (bind₁ g P)=_
    rw [eval₂Hom_bind₁]
    change eval (fun j=>eval ![y 1,y 3] (g j)) P=_
    congr 2
    funext j
    exact hgEval _ _ _
  let A:=bind₁ g (A0)
  let B:=bind₁ g (B0)
  let R:=bind₁ g (R0)
  have hA:A.totalDegree ≤ 2 :=(conic_bind_affine_degree_le g hgdeg _).trans hA0
  have hB:B.totalDegree ≤ 2 :=(conic_bind_affine_degree_le g hgdeg _).trans hB0
  have hR:R.totalDegree ≤ 3 :=(conic_bind_affine_degree_le g hgdeg _).trans hR0
  refine ⟨V,A,B,R,hS,hVcap,hA,hB,hR,?_,?_⟩
  · intro x z h
    exact haniso x z h
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
    let y : Fin 4 → ZMod p := (fun x (i : Fin 4) => L (Fin.cons 1 x) i.succ / L (Fin.cons 1 x) 0) x
    have he0 : eval (T.symm (Fin.cons (α := fun _ : Fin 5 => ZMod p) 1 y)) G=0 :=by
      rw [show (Fin.cons 1) y=((fun x => L (Fin.cons 1 x) 0) x)⁻¹•L ((Fin.cons 1) x) from hom_chart L x (hd x hx)]
      rw [map_smul,cubic_scale G hG]
      have hx' : T.symm (L ((Fin.cons 1) x))=U ((Fin.cons 1) x) :=by simp [L]
      rw [hx',←hF,hz x (mem_filter.mp hx).1,mul_zero]
    have he:=hnormal (T.symm (Fin.cons (α := fun _ : Fin 5 => ZMod p) 1 y))
    obtain ⟨h0,h1,hbase,hlead⟩:=hT (Fin.cons (α := fun _ : Fin 5 => ZMod p) 1 y)
    rw [he0,h0,h1,hbase,hlead] at he
    have e0 : (Fin.cons (α := fun _ : Fin 5 => ZMod p) (1 : ZMod p) y) 0 = 1 := by simp
    have e1:(Fin.cons (α := fun _ : Fin 5 => ZMod p) 1 y) 1=y 0:=rfl
    have e2:(Fin.cons (α := fun _ : Fin 5 => ZMod p) 1 y) 2=y 1:=rfl
    have e3:(Fin.cons (α := fun _ : Fin 5 => ZMod p) 1 y) 3=y 2:=rfl
    have e4:(Fin.cons (α := fun _ : Fin 5 => ZMod p) 1 y) 4=y 3:=rfl
    rw [e0,e1,e3,one_mul] at he
    rw [e2,e4] at he
    change ((y 2)^2-s*y 2*y 0+n*(y 0)^2)+y 0*eval ![y 1,y 3] A+y 2*eval ![y 1,y 3] B+
      eval ![y 1,y 3] R=0
    rw [show eval ![y 1,y 3] A=eval (f ![1,y 1,y 3]) (A0) from bindEval _ y,
      show eval ![y 1,y 3] B=eval (f ![1,y 1,y 3]) (B0) from bindEval _ y,
      show eval ![y 1,y 3] R=eval (f ![1,y 1,y 3]) (R0) from bindEval _ y]
    exact he.symm
end Green68OfficialConjugateCapModel


namespace Green68OfficialAutomaticQuadratic
open MvPolynomial Finset Green68ConjugateBasis Green68QuadraticFrobeniusDescent
open Green68OfficialHomogenizeCore Green68OfficialConjugateNormal Green68OfficialConjugateCapModel
variable {K E : Type*} [Field K] [Field E]

theorem descended_norm_anisotropic (i : K →+* E)
    (s n : K) (a b : E) (hs : a+b=i s) (hn : a*b=i n)
    (ha : ∀ t : K, a ≠ i t) (hb : ∀ t : K, b ≠ i t)
    (x z : K) (h : z^2-s*z*x+n*x^2=0) : x=0 ∧ z=0 := by
  by_cases hx : x=0
  · have hz : z^2=0 := by simpa [hx] using h
    exact ⟨hx,(mul_eq_zero.mp (show z*z=0 by simpa [pow_two] using hz)).elim id id⟩
  · exfalso
    have h' : (i z-a*i x)*(i z-b*i x)=0 := by
      have hmap := congrArg i h
      simp only [map_add,map_sub,map_mul,map_pow,map_zero] at hmap
      rw [← hs,← hn] at hmap
      linear_combination hmap
    have hx' : i x ≠ 0 := by
      intro hzero
      apply hx
      exact i.injective (by simpa using hzero)
    rcases mul_eq_zero.mp h' with h₁|h₂
    · apply ha (z/x)
      rw [map_div₀]
      apply (eq_div_iff hx').2
      exact sub_eq_zero.mp h₁ |>.symm
    · apply hb (z/x)
      rw [map_div₀]
      apply (eq_div_iff hx').2
      exact sub_eq_zero.mp h₂ |>.symm


theorem automatic_quadratic_singular_cap_model
    (p:ℕ) [Fact p.Prime] (hp:2 < p)
    {E:Type*} [Field E] [Fintype E] [CharP E p] (hc:Fintype.card E=p^2) (i:ZMod p→+*E)
    (F:MvPolynomial (Fin 4) (ZMod p)) (hF:F.totalDegree  ≤  3)
    (hA:∀ x:Fin 4→ZMod p,¬(eval x F=0 ∧ ∀ j,eval x (pderiv j F)=0))
    (hI:∀ v:Fin 4→ZMod p,v≠0→¬(eval v (homogeneousComponent 3 F)=0 ∧
      (∀ j,eval v (pderiv j (homogeneousComponent 3 F))=0) ∧ eval v (homogeneousComponent 2 F)=0))
    (v:Fin 5→E) (hv:v≠0)
    (hvs: let H : MvPolynomial (Fin 5) (ZMod p) := (
      X 0^3*rename Fin.succ (homogeneousComponent 0 F) +
      X 0^2*rename Fin.succ (homogeneousComponent 1 F) +
      X 0*rename Fin.succ (homogeneousComponent 2 F) +
      rename Fin.succ (homogeneousComponent 3 F));
      eval₂ i v H=0 ∧ ∀ j,eval₂ i v (pderiv j H)=0)
    (S:Finset (Fin 4→ZMod p)) (hcap:Green68.MeetsLinesInAtMost 2 S)
    (hz:∀ x∈S,eval x F=0) :
    ∃ (s n:ZMod p) (V:Finset (Fin 4→ZMod p)) (A B R:MvPolynomial (Fin 2) (ZMod p)),
      S.card  ≤  V.card+2*p^2 ∧ Green68.MeetsLinesInAtMost 2 V ∧
      A.totalDegree  ≤  2 ∧ B.totalDegree  ≤  2 ∧ R.totalDegree  ≤  3 ∧
      (∀ x z:ZMod p,z^2-s*z*x+n*x^2=0→x=0 ∧ z=0) ∧
      (∀ y∈V,(y 2)^2-s*y 2*y 0+n*(y 0)^2+y 0*eval ![y 1,y 3] A+
        y 2*eval ![y 1,y 3] B+eval ![y 1,y 3] R=0) := by
  have hHhom := homogenize3_hom F
  have hHnonsing := homogenize3_nonsingular F hF hA hI
  obtain ⟨σ,hσ,hmap,hfixed,⟨θ,hθ⟩,h2⟩:=quadratic_frobenius p i hc hp
  obtain ⟨G,U,s,n,a,b,hG,hRG,he,hab,hs,hn,han,hbn,ha,hb⟩ :=
    automatic_conjugate_basis_full i σ hσ hmap hfixed θ hθ h2 _
      hHhom hHnonsing v hv hvs
  have hbri : ∀ x:Fin 4→ZMod p,eval x F=eval (U (Fin.cons 1 x)) G := by
    intro x
    rw [he]
    exact (homogenize3_affine_eval F hF x).symm
  obtain ⟨l,A0,B0,R0,hl,hA0,hB0,hR0,hnormal⟩ :=
    actual_normal_eval_nonzero i G hG hRG s n a b hab hs hn ha.1 hb.1 ha.2 hb.2
  obtain ⟨V,A,B,R,hcard,hVc,hAd,hBd,hRd,hq,hVeq⟩ :=
    normalized_cap_model p G hG U F hbri s n l hl A0 B0 R0 hA0 hB0 hR0 hnormal
      (descended_norm_anisotropic i s n a b hs hn han hbn) S hcap hz
  exact ⟨s,n,V,A,B,R,hcard,hVc,hAd,hBd,hRd,hq,hVeq⟩

end Green68OfficialAutomaticQuadratic

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H2_R1
open MvPolynomial Finset

def H1 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ V:Finset (Fin 4→ZMod p),Green68.MeetsLinesInAtMost 2 V→
    ∀ s n:ZMod p,(∀ x z:ZMod p,z^2-s*z*x+n*x^2=0→x=0 ∧ z=0)→
    ∀ A B R:MvPolynomial (Fin 2) (ZMod p),A.totalDegree  ≤  2→B.totalDegree  ≤  2→R.totalDegree  ≤  3→
    (∀ y∈V,(y 2)^2-s*y 2*y 0+n*(y 0)^2+y 0*eval ![y 1,y 3] A+
      y 2*eval ![y 1,y 3] B+eval ![y 1,y 3] R=0)→
    (V.card:ℝ)  ≤  C*(p:ℝ)^(2+ε)

def H2 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ B:Finset (Fin 4→ZMod p), Green68.MeetsLinesInAtMost 2 B→
    ∀ F:MvPolynomial (Fin 4) (ZMod p),Irreducible F→F.totalDegree=3→
      (¬∃ a:Fin 4→ZMod p,eval a F=0 ∧ ∀ j,eval a (pderiv j F)=0)→
      (¬∃ v:Fin 4→ZMod p,v≠0 ∧ eval v (homogeneousComponent 3 F)=0 ∧
        (∀ j,eval v (pderiv j (homogeneousComponent 3 F))=0) ∧
        eval v (homogeneousComponent 2 F)=0)→
      (let G : MvPolynomial (Fin 5) (ZMod p) :=
         (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))^3*rename Fin.succ (homogeneousComponent 0 F) +
         (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))^2*rename Fin.succ (homogeneousComponent 1 F) +
         (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))*rename Fin.succ (homogeneousComponent 2 F) +
         rename Fin.succ (homogeneousComponent 3 F);
       ¬∃ (E:Type) (hE:Field E) (hEfin:Fintype E),
        letI : Field E := hE
        letI : Fintype E := hEfin
        ∃ (_:CharP E p) (i:ZMod p→+*E), Fintype.card E=p^2 ∧
          ∃ v:Fin 5→E,v≠0 ∧ eval₂ i v G=0 ∧ ∀ j,eval₂ i v (pderiv j G)=0)→
      (∀ x∈B,eval x F=0)→(B.card:ℝ)  ≤  C*(p:ℝ)^(2+ε)

theorem main : H1→H2→OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2.H2 := by
  classical
  intro h1 h2 ε he
  obtain ⟨C1,hC1⟩:=h1 ε he
  obtain ⟨C2,hC2⟩:=h2 ε he
  refine ⟨max C1 C2+2,?_⟩
  intro p hp hp3 B hB F hirr hdeg ha hi hz
  have hpos : 0  ≤  (p:ℝ)^(2+ε) := by positivity
  let G : MvPolynomial (Fin 5) (ZMod p) :=
    (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))^3*rename Fin.succ (homogeneousComponent 0 F) +
    (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))^2*rename Fin.succ (homogeneousComponent 1 F) +
    (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))*rename Fin.succ (homogeneousComponent 2 F) +
    rename Fin.succ (homogeneousComponent 3 F)
  by_cases hq : ∃ (E:Type) (hE:Field E) (hEfin:Fintype E),
    letI : Field E := hE
    letI : Fintype E := hEfin
    ∃ (_:CharP E p) (i:ZMod p→+*E), Fintype.card E=p^2 ∧
      ∃ v:Fin 5→E,v≠0 ∧ eval₂ i v G=0 ∧ ∀ j,eval₂ i v (pderiv j G)=0
  · obtain ⟨E,hE,hEfin,hrest⟩:=hq
    letI : Field E := hE
    letI : Fintype E := hEfin
    obtain ⟨hchar,i,hEc,v,hv,hvs,hgrad⟩:=hrest
    letI : CharP E p := hchar
    have hA : ∀ x:Fin 4→ZMod p,¬(eval x F=0 ∧ ∀ j,eval x (pderiv j F)=0) :=
      fun x hx=>ha ⟨x,hx⟩
    have hI : ∀ v:Fin 4→ZMod p,v≠0→¬(eval v (homogeneousComponent 3 F)=0 ∧
      (∀ j,eval v (pderiv j (homogeneousComponent 3 F))=0) ∧ eval v (homogeneousComponent 2 F)=0) :=
      fun v hv hs=>hi ⟨v,hv,hs⟩
    obtain ⟨s,n,V,A,P,R,hcard,hV,hAd,hPd,hRd,hqanis,heq⟩:=
      Green68OfficialAutomaticQuadratic.automatic_quadratic_singular_cap_model p (by omega) hEc i F hdeg.le hA hI v hv ⟨hvs,hgrad⟩ B hB hz
    have hVb := hC1 p hp3 V hV s n hqanis A P R hAd hPd hRd heq
    have hb : (B.card:ℝ)  ≤  (V.card:ℝ)+2*(p:ℝ)^2 := by exact_mod_cast hcard
    have hp2 : (p:ℝ)^2  ≤  (p:ℝ)^(2+ε) := by
      rw [←Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ p by omega)) (by linarith)
    calc
      _  ≤  (V.card:ℝ)+2*(p:ℝ)^2 := hb
      _  ≤  max C1 C2*(p:ℝ)^(2+ε)+2*(p:ℝ)^(2+ε) :=
        add_le_add (hVb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos))
          (mul_le_mul_of_nonneg_left hp2 (by norm_num))
      _ = _ := by ring
  · exact (hC2 p hp3 B hB F hirr hdeg ha hi hq hz).trans
      (mul_le_mul_of_nonneg_right (by linarith [le_max_right C1 C2]) hpos)

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H2_R1
