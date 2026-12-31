import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H1_R1
import Mathlib

/-! Credit @eetswa7 with OpenAI Dot agents (common-radical helper). Future exact B.H1.R1.H1 reduction. Inlined the locally verified derivative normalization and direct coefficient extraction; affine equivalence and denominator chart reused from the immediate parent. No public submission; pending parent merge. -/

/-! Credit @eetswa7 with OpenAI Dot agents, common-radical helper.
Affine derivative normalization of the linear-denominator graph numerator,
with both the constant and linear-in-label transverse quadratic terms
removed in two directions. Includes a complete quadratic-slice isotropic
subcase bound; does not solve the general arbitrary-sparse graph leaf. -/
namespace Green68LinearDenominatorDerivativeNormal
open Finset Polynomial
variable {K : Type*} [Field K]

private def binary (a c d u v : K) : K := a*u^3+c*u*v^2+d*v^3

private def numerator (a c d : K) (q b h l m k : Polynomial K) (r u v : K) : K :=
  binary a c d u v + q.eval r*u^2 + b.eval r*u*v + h.eval r*v^2 +
  l.eval r*u+m.eval r*v+k.eval r

/-- The two affine shifts remove the two transverse quadratic coefficients. -/
private noncomputable def shiftU (a : K) (q : Polynomial K) := -C ((3*a)⁻¹)*q

private noncomputable def shiftV (c : K) (b : Polynomial K) := -C ((2*c)⁻¹)*b

private noncomputable def newH (c d : K) (h U V : Polynomial K) := h+C c*U+C (3*d)*V

private noncomputable def newL (a c : K) (q b l U V : Polynomial K) :=
  l+C (3*a)*U^2+C c*V^2+C 2*q*U+b*V

private noncomputable def newM (c d : K) (b h m U V : Polynomial K) :=
  m+C (2*c)*U*V+C (3*d)*V^2+b*U+C 2*h*V

private noncomputable def newK (a c d : K) (q b h l m k U V : Polynomial K) :=
  k+C a*U^3+C c*U*V^2+C d*V^3+q*U^2+b*U*V+h*V^2+l*U+m*V

lemma normalize_identity (a c d : K) (q b h l m k : Polynomial K)
    (ha : 3*a ≠ 0) (hc : 2*c ≠ 0) (r u v : K) :
    let U:=shiftU a q; let V:=shiftV c b
    numerator a c d q b h l m k r (u+U.eval r) (v+V.eval r) =
    numerator a c d 0 0 (newH c d h U V) (newL a c q b l U V)
        (newM c d b h m U V) (newK a c d q b h l m k U V) r u v := by
  dsimp only
  have hU:3*a*(shiftU a q).eval r+q.eval r=0 := by
    simp only [shiftU,eval_mul,eval_neg,eval_C]
    calc
      _= -((3*a)*(3*a)⁻¹)*q.eval r+q.eval r := by ring
      _=0 := by rw [mul_inv_cancel₀ ha]; ring
  have hV:2*c*(shiftV c b).eval r+b.eval r=0 := by
    simp only [shiftV,eval_mul,eval_neg,eval_C]
    calc
      _= -((2*c)*(2*c)⁻¹)*b.eval r+b.eval r := by ring
      _=0 := by rw [mul_inv_cancel₀ hc]; ring
  simp only [numerator,binary,newH,newL,newM,newK,eval_add,eval_mul,eval_pow,eval_C,eval_zero]
  linear_combination u^2*hU+u*v*hV

lemma shiftU_degree (a : K) (q : Polynomial K) (hq:q.natDegree≤1) :
    (shiftU a q).natDegree≤1 := by
  unfold shiftU
  exact Polynomial.natDegree_mul_le.trans (by simpa only [natDegree_neg,natDegree_C,zero_add] using hq)

lemma shiftV_degree (c : K) (b : Polynomial K) (hb:b.natDegree≤1) :
    (shiftV c b).natDegree≤1 := by
  unfold shiftV
  exact Polynomial.natDegree_mul_le.trans (by simpa only [natDegree_neg,natDegree_C,zero_add] using hb)

set_option maxHeartbeats 1500000 in
lemma new_coeff_degrees (a c d : K) (q b h l m k U V:Polynomial K)
    (hq:q.natDegree≤1) (hb:b.natDegree≤1) (hh:h.natDegree≤1)
    (hl:l.natDegree≤2) (hm:m.natDegree≤2) (hk:k.natDegree≤3)
    (hU:U.natDegree≤1) (hV:V.natDegree≤1) :
    (newH c d h U V).natDegree≤1 ∧ (newL a c q b l U V).natDegree≤2 ∧
      (newM c d b h m U V).natDegree≤2 ∧ (newK a c d q b h l m k U V).natDegree≤3 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold newH; compute_degree! <;> omega
  · unfold newL; compute_degree! <;> omega
  · unfold newM; compute_degree! <;> omega
  · unfold newK; compute_degree! <;> omega

/-- Coordinates are `(w,r,u,v)`. Affine equivalence subtracts shifts from
u and v, so inverse substitution is the normalized numerator identity. -/
private def shear (U V : Polynomial K) : (Fin 4→K) ≃ (Fin 4→K) where
  toFun := fun x=>![x 0,x 1,x 2-U.eval (x 1),x 3-V.eval (x 1)]
  invFun := fun y=>![y 0,y 1,y 2+U.eval (y 1),y 3+V.eval (y 1)]
  left_inv := by intro x; funext i; fin_cases i <;> simp
  right_inv := by intro x; funext i; fin_cases i <;> simp

lemma eval_affine (U : Polynomial K) (hU:U.natDegree≤1) (r s t:K) :
    U.eval (r+t*s)=U.eval r+t*(U.coeff 1*s) := by
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hU]
  simp
  ring

lemma shear_inv_line (U V : Polynomial K) (hU:U.natDegree≤1) (hV:V.natDegree≤1)
    (x v : Fin 4→K) (t:K) :
    (shear U V).symm (x+t•v)=(shear U V).symm x+
      t•(![v 0,v 1,v 2+U.coeff 1*v 1,v 3+V.coeff 1*v 1] : Fin 4→K) := by
  funext i
  fin_cases i <;> simp [shear,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  · rw [eval_affine U hU]; ring
  · rw [eval_affine V hV]; ring

/-- Lossless cap normalization with lower-degree coefficients retained
and all degree bounds preserved. The surviving v² coefficient remains affine. -/
theorem normalize_cap (a c d : K) (q b h l m k : Polynomial K)
    (ha:3*a≠0) (hc:2*c≠0)
    (hq:q.natDegree≤1) (hb:b.natDegree≤1) (hh:h.natDegree≤1)
    (hl:l.natDegree≤2) (hm:m.natDegree≤2) (hk:k.natDegree≤3)
    (S:Finset (Fin 4→K)) (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hgraph:∀ x∈S,x 1≠0 ∧ x 1*x 0=numerator a c d q b h l m k (x 1) (x 2) (x 3)) :
    ∃ (T:Finset (Fin 4→K)) (h' l' m' k':Polynomial K),
      T.card=S.card ∧ (∀ W⊆T,W.card=3→¬Collinear K (W:Set (Fin 4→K))) ∧
      h'.natDegree≤1 ∧ l'.natDegree≤2 ∧ m'.natDegree≤2 ∧ k'.natDegree≤3 ∧
      (∀ y∈T,y 1≠0 ∧ y 1*y 0=numerator a c d 0 0 h' l' m' k' (y 1) (y 2) (y 3)) := by
  classical
  let U:=shiftU a q
  let V:=shiftV c b
  have hU:U.natDegree≤1 := shiftU_degree a q hq
  have hV:V.natDegree≤1 := shiftV_degree c b hb
  obtain ⟨hH,hL,hM,hK⟩:=new_coeff_degrees a c d q b h l m k U V hq hb hh hl hm hk hU hV
  refine ⟨S.map (shear U V).toEmbedding,newH c d h U V,newL a c q b l U V,
    newM c d b h m U V,newK a c d q b h l m k U V,by simp,?_,hH,hL,hM,hK,?_⟩
  · exact Green68OfficialSplitDenom.affine_equiv_cap (shear U V) _ (shear_inv_line U V hU hV) S cap
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    obtain ⟨hr,hx'⟩:=hgraph x hx
    refine ⟨hr,?_⟩
    have hi:=normalize_identity a c d q b h l m k ha hc (x 1) (x 2-U.eval (x 1)) (x 3-V.eval (x 1))
    simp only [←show U=shiftU a q from rfl,←show V=shiftV c b from rfl,sub_add_cancel] at hi
    change x 1*x 0=_
    exact hx'.trans hi

/-- Pure binary cubic case c=0: use the two diagonal derivatives instead. -/
lemma normalize_identity_pure (a d : K) (q b h l m k : Polynomial K)
    (ha : 3*a≠0) (hd : 3*d≠0) (r u v : K) :
    let U:=shiftU a q; let V:=shiftU d h
    numerator a 0 d q b h l m k r (u+U.eval r) (v+V.eval r) =
    numerator a 0 d 0 b 0 (newL a 0 q b l U V)
        (newM 0 d b h m U V) (newK a 0 d q b h l m k U V) r u v := by
  dsimp only
  have hU:3*a*(shiftU a q).eval r+q.eval r=0 := by
    simp only [shiftU,eval_mul,eval_neg,eval_C]
    calc
      _= -((3*a)*(3*a)⁻¹)*q.eval r+q.eval r := by ring
      _=0 := by rw [mul_inv_cancel₀ ha]; ring
  have hV:3*d*(shiftU d h).eval r+h.eval r=0 := by
    simp only [shiftU,eval_mul,eval_neg,eval_C]
    calc
      _= -((3*d)*(3*d)⁻¹)*h.eval r+h.eval r := by ring
      _=0 := by rw [mul_inv_cancel₀ hd]; ring
  simp only [numerator,binary,newL,newM,newK,eval_add,eval_mul,eval_pow,eval_C,eval_zero]
  linear_combination u^2*hU+v^2*hV

/-- Complementary exact affine normalization for a u³+d v³, a,d≠0.
Only the uv coefficient survives among the transverse quadratic terms. -/
theorem normalize_cap_pure (a d : K) (q b h l m k : Polynomial K)
    (ha:3*a≠0) (hd:3*d≠0)
    (hq:q.natDegree≤1) (hb:b.natDegree≤1) (hh:h.natDegree≤1)
    (hl:l.natDegree≤2) (hm:m.natDegree≤2) (hk:k.natDegree≤3)
    (S:Finset (Fin 4→K)) (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hgraph:∀ x∈S,x 1≠0 ∧ x 1*x 0=numerator a 0 d q b h l m k (x 1) (x 2) (x 3)) :
    ∃ (T:Finset (Fin 4→K)) (l' m' k':Polynomial K),
      T.card=S.card ∧ (∀ W⊆T,W.card=3→¬Collinear K (W:Set (Fin 4→K))) ∧
      l'.natDegree≤2 ∧ m'.natDegree≤2 ∧ k'.natDegree≤3 ∧
      (∀ y∈T,y 1≠0 ∧ y 1*y 0=numerator a 0 d 0 b 0 l' m' k' (y 1) (y 2) (y 3)) := by
  classical
  let U:=shiftU a q
  let V:=shiftU d h
  have hU:U.natDegree≤1 := shiftU_degree a q hq
  have hV:V.natDegree≤1 := shiftU_degree d h hh
  obtain ⟨_,hL,hM,hK⟩:=new_coeff_degrees a 0 d q b h l m k U V hq hb hh hl hm hk hU hV
  refine ⟨S.map (shear U V).toEmbedding,newL a 0 q b l U V,
    newM 0 d b h m U V,newK a 0 d q b h l m k U V,by simp,?_,hL,hM,hK,?_⟩
  · exact Green68OfficialSplitDenom.affine_equiv_cap (shear U V) _ (shear_inv_line U V hU hV) S cap
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    obtain ⟨hr,hx'⟩:=hgraph x hx
    refine ⟨hr,?_⟩
    have hi:=normalize_identity_pure a d q b h l m k ha hd (x 1) (x 2-U.eval (x 1)) (x 3-V.eval (x 1))
    simp only [←show U=shiftU a q from rfl,←show V=shiftU d h from rfl,sub_add_cancel] at hi
    change x 1*x 0=_
    exact hx'.trans hi

variable [Fintype K] [DecidableEq K]

/-- A cap contained in one affine line per value of a field-valued key
has cardinality at most 2q. -/
lemma cap_line_partition (S:Finset (Fin 4→K))
    (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (key: (Fin 4→K)→K) (a v : K→Fin 4→K)
    (hline:∀ x∈S,∃ t:K,x=t•v (key x)+a (key x)) :
    S.card≤2*Fintype.card K := by
  classical
  have hf (k:K):(S.filter fun x=>key x=k).card≤2 := by
    by_contra! hn
    obtain ⟨T,hTS,hT⟩:=exists_subset_card_eq (by omega:3≤(S.filter fun x=>key x=k).card)
    apply cap T (hTS.trans (filter_subset _ _)) hT
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨a k,v k,?_⟩
    intro x hx
    change x∈T at hx
    obtain ⟨hs,hk⟩:=mem_filter.mp (hTS hx)
    simpa [hk] using hline x hs
  rw [show S.card=∑ k:K,(S.filter fun x=>key x=k).card from
    card_eq_sum_card_fiberwise (f:=key) (t:=univ) (fun _ _=>mem_univ _)]
  calc
    _ ≤ ∑ _k:K,2 := sum_le_sum (fun k _=>hf k)
    _ = _ := by simp [mul_comm]

/-- Every quadratic graph slice with a nonzero isotropic leading direction
is covered by q affine lines, including degenerate quadratic forms. -/
lemma isotropic_slice_bound (S:Finset (Fin 4→K))
    (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (r A B C L M N s t:K) (hst:s≠0∨t≠0) (hiso:A*s^2+B*s*t+C*t^2=0)
    (hgraph:∀ x∈S,x 1=r ∧ x 0=A*x 2^2+B*x 2*x 3+C*x 3^2+L*x 2+M*x 3+N) :
    S.card≤2*Fintype.card K := by
  classical
  by_cases hs:s=0
  · have ht:t≠0:=hst.resolve_left (by simp [hs])
    have hC:C=0:=by
      apply (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero 2 ht)
      simpa [hs] using hiso
    apply cap_line_partition S cap (fun x=>x 2)
      (fun k=>![A*k^2+L*k+N,r,k,0]) (fun k=>![B*k+M,0,0,1])
    intro x hx
    obtain ⟨hr,hx'⟩:=hgraph x hx
    refine ⟨x 3,?_⟩
    funext i; fin_cases i <;> simp [hx',hC,hr,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · let e:=t/s
    have hE:A+B*e+C*e^2=0 := by
      unfold e
      field_simp [hs] <;> linear_combination hiso
    apply cap_line_partition S cap (fun x=>x 3-e*x 2)
      (fun k=>![C*k^2+M*k+N,r,0,k]) (fun k=>![B*k+2*C*e*k+L+M*e,0,1,e])
    intro x hx
    obtain ⟨hr,hx'⟩:=hgraph x hx
    refine ⟨x 2,?_⟩
    funext i
    fin_cases i <;> simp [hx',hr,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    · linear_combination (x 2)^2*hE
    · ring

/-- A square discriminant yields an explicit nonzero isotropic vector. -/
lemma square_discriminant_isotropic (A B C:K) (h2:(2:K)≠0)
    (hs:IsSquare (B^2-4*A*C)) : ∃ s t:K,(s≠0∨t≠0) ∧ A*s^2+B*s*t+C*t^2=0 := by
  by_cases hA:A=0
  · exact ⟨1,0,Or.inl one_ne_zero,by simp [hA]⟩
  · obtain ⟨e,he⟩:=hs
    refine ⟨-B+e,2*A,Or.inr (mul_ne_zero h2 hA),?_⟩
    linear_combination -A*he

/-- For the quadratic transverse numerator class, all labels with square
binary discriminant together contribute at most 2q² cap points. -/
theorem all_isotropic_labels_bound (q b h l m k : Polynomial K) (h2:(2:K)≠0)
    (S:Finset (Fin 4→K)) (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hgraph:∀ x∈S,x 1≠0 ∧ x 1*x 0=numerator 0 0 0 q b h l m k (x 1) (x 2) (x 3))
    (hdisc:∀ x∈S,IsSquare ((b.eval (x 1))^2-4*q.eval (x 1)*h.eval (x 1))) :
    S.card≤2*(Fintype.card K)^2 := by
  classical
  have hf (r:K):(S.filter fun x=>x 1=r).card≤2*Fintype.card K := by
    let T:=S.filter fun x=>x 1=r
    by_cases hT:T.Nonempty
    · obtain ⟨x,hx⟩:=hT
      obtain ⟨hxS,hxr⟩:=mem_filter.mp hx
      have hr:r≠0:=hxr ▸ (hgraph x hxS).1
      have hd:IsSquare ((b.eval r)^2-4*q.eval r*h.eval r):=by simpa [←hxr] using hdisc x hxS
      obtain ⟨u,v,hn,hi⟩:=square_discriminant_isotropic (q.eval r) (b.eval r) (h.eval r) h2 hd
      have hi':(q.eval r/r)*u^2+(b.eval r/r)*u*v+(h.eval r/r)*v^2=0:=by
        field_simp [hr] <;> linear_combination hi
      apply isotropic_slice_bound T (fun U hU=>cap U (hU.trans (filter_subset _ _))) r
        (q.eval r/r) (b.eval r/r) (h.eval r/r) (l.eval r/r) (m.eval r/r) (k.eval r/r) u v hn hi'
      intro y hy
      obtain ⟨hyS,hyR⟩:=mem_filter.mp hy
      refine ⟨hyR,?_⟩
      have he:=(hgraph y hyS).2
      rw [hyR] at he
      simp [numerator,binary] at he
      field_simp [hr] <;> linear_combination he
    · have hz:T=∅:=not_nonempty_iff_eq_empty.mp hT
      simp [←show T=S.filter (fun x=>x 1=r) from rfl,hz]
  rw [show S.card=∑ r:K,(S.filter fun x=>x 1=r).card from
    card_eq_sum_card_fiberwise (f:=fun x:Fin 4→K=>x 1) (t:=univ) (fun _ _=>mem_univ _)]
  calc
    _≤∑ _r:K,2*Fintype.card K:=sum_le_sum (fun r _=>hf r)
    _= _ := by simp [pow_two,mul_comm,mul_left_comm,mul_assoc]

end Green68LinearDenominatorDerivativeNormal

/-! Credit @eetswa7 with OpenAI Dot agents, common-radical helper. Direct extraction of binary transverse cubic coefficients from the exact H1 numerator. -/
namespace Green68LinearDenominatorCoefficientExtract
open Finset Polynomial Green68LinearDenominatorDerivativeNormal
variable {K:Type*} [Field K]

/-- Collect the coefficient of u^i v^j as a univariate polynomial in r. -/
private noncomputable def coefficientPoly (N:MvPolynomial (Fin 3) K) (i j:ℕ) : Polynomial K :=
  ∑ e∈N.support, if e 1=i ∧ e 2=j then C (N.coeff e)*X^(e 0) else 0

lemma coefficientPoly_degree (N:MvPolynomial (Fin 3) K) (hN:N.totalDegree≤3) (i j:ℕ) :
    (coefficientPoly N i j).natDegree≤3-i-j := by
  classical
  unfold coefficientPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  split_ifs with h
  · have hd : e 0+e 1+e 2≤3 := by
      have hh:=(MvPolynomial.le_totalDegree he).trans hN
      simpa [Finsupp.sum_fintype,Fin.sum_univ_three,add_assoc] using hh
    rcases h with ⟨h1,h2⟩
    apply Polynomial.natDegree_mul_le.trans
    simp only [Polynomial.natDegree_C,zero_add,Polynomial.natDegree_X_pow]
    omega
  · simp

lemma coefficientPoly_eval (N:MvPolynomial (Fin 3) K) (i j:ℕ) (r:K) :
    (coefficientPoly N i j).eval r =
      ∑ e∈N.support, if e 1=i ∧ e 2=j then N.coeff e*r^(e 0) else 0 := by
  classical
  unfold coefficientPoly
  rw [Polynomial.eval_finsetSum]
  apply sum_congr rfl
  intro e he
  split_ifs <;> simp

lemma coefficientPoly_const (N:MvPolynomial (Fin 3) K) (hN:N.totalDegree≤3)
    (i j:ℕ) (hij:i+j=3) (r:K) :
    (coefficientPoly N i j).eval r=(coefficientPoly N i j).coeff 0 := by
  have hd:=coefficientPoly_degree N hN i j
  have hz:(coefficientPoly N i j).natDegree=0:=by omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hz]
  simp

/-- Exact coefficient bridge from the actual H1 multivariate numerator,
with its exact total-degree≤3 hypothesis. -/
lemma coefficientPoly_expand (N:MvPolynomial (Fin 3) K) (hN:N.totalDegree≤3) (r u v:K) :
    MvPolynomial.eval ![r,u,v] N =
      (coefficientPoly N 3 0).coeff 0*u^3+(coefficientPoly N 2 1).coeff 0*u^2*v+
      (coefficientPoly N 1 2).coeff 0*u*v^2+(coefficientPoly N 0 3).coeff 0*v^3+
      (coefficientPoly N 2 0).eval r*u^2+(coefficientPoly N 1 1).eval r*u*v+
      (coefficientPoly N 0 2).eval r*v^2+(coefficientPoly N 1 0).eval r*u+
      (coefficientPoly N 0 1).eval r*v+(coefficientPoly N 0 0).eval r := by
  classical
  rw [←coefficientPoly_const N hN 3 0 (by decide) r,
    ←coefficientPoly_const N hN 2 1 (by decide) r,
    ←coefficientPoly_const N hN 1 2 (by decide) r,
    ←coefficientPoly_const N hN 0 3 (by decide) r]
  simp only [MvPolynomial.eval_eq',Fin.prod_univ_three,coefficientPoly_eval,Finset.sum_mul,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have hd:e 0+e 1+e 2≤3 := by
    have hh:=(MvPolynomial.le_totalDegree he).trans hN
    simpa [Finsupp.sum_fintype,Fin.sum_univ_three,add_assoc] using hh
  have hc:(e 1=3∧e 2=0)∨(e 1=2∧e 2=1)∨(e 1=1∧e 2=2)∨(e 1=0∧e 2=3)∨
      (e 1=2∧e 2=0)∨(e 1=1∧e 2=1)∨(e 1=0∧e 2=2)∨(e 1=1∧e 2=0)∨
      (e 1=0∧e 2=1)∨(e 1=0∧e 2=0) := by omega
  rcases hc with h|h|h|h|h|h|h|h|h|h <;> rcases h with ⟨h1,h2⟩ <;> simp [h1,h2] <;> ring


/-- Full binary transverse cubic, before depressing the mixed term. -/
private def fullNumerator (a j c d : K) (q b h l m k : Polynomial K) (r u v : K) : K :=
  numerator a c d q b h l m k r u v+j*u^2*v

lemma extracted_full (N:MvPolynomial (Fin 3) K) (hN:N.totalDegree≤3) (r u v:K) :
    MvPolynomial.eval ![r,u,v] N =
      fullNumerator ((coefficientPoly N 3 0).coeff 0) ((coefficientPoly N 2 1).coeff 0)
        ((coefficientPoly N 1 2).coeff 0) ((coefficientPoly N 0 3).coeff 0)
        (coefficientPoly N 2 0) (coefficientPoly N 1 1) (coefficientPoly N 0 2)
        (coefficientPoly N 1 0) (coefficientPoly N 0 1) (coefficientPoly N 0 0) r u v := by
  rw [coefficientPoly_expand N hN]
  simp [fullNumerator,numerator,binary]
  ring

/-- A nonzero binary cubic admits a rational direction with nonzero value
in characteristic different from 2 and 3. Four explicit labels suffice. -/
lemma nonzero_binary_direction (a j c d:K) (h2:(2:K)≠0) (h3:(3:K)≠0)
    (hn:a≠0∨j≠0∨c≠0∨d≠0) : ∃ t:K,a+j*t+c*t^2+d*t^3≠0 := by
  by_contra! h
  have h0:=h 0
  have h1:=h 1
  have hm:=h (-1)
  have ht:=h 2
  have ha:a=0:=by simpa using h0
  have hc0:2*c=0:=by linear_combination h1+hm-2*h0
  have hc:c=0:=(mul_eq_zero.mp hc0).resolve_left h2
  have hd0:(2*3)*d=0:=by linear_combination ht-2*h1+h0-hc*2
  have hd:d=0:=(mul_eq_zero.mp hd0).resolve_left (mul_ne_zero h2 h3)
  have hj:j=0:=by linear_combination h1-ha-hc-hd
  exact hn.elim (fun h=>h ha) (fun h=>h.elim (fun h=>h hj) (fun h=>h.elim (fun h=>h hc) (fun h=>h hd)))

/-- Choose the u-axis by the shear v→v+t*u. -/
private noncomputable def firstQ (t:K) (q b h:Polynomial K) := q+C t*b+C (t^2)*h
private noncomputable def firstB (t:K) (b h:Polynomial K) := b+C (2*t)*h
private noncomputable def firstL (t:K) (l m:Polynomial K) := l+C t*m

lemma first_identity (a j c d t:K) (q b h l m k:Polynomial K) (r u v:K) :
    fullNumerator a j c d q b h l m k r u (v+t*u)=
      fullNumerator (a+j*t+c*t^2+d*t^3) (j+2*c*t+3*d*t^2) (c+3*d*t) d
        (firstQ t q b h) (firstB t b h) h (firstL t l m) m k r u v := by
  simp [fullNumerator,numerator,binary,firstQ,firstB,firstL]
  ring

/-- Now remove the u²v coefficient by u→u+s*v. -/
private noncomputable def secondB (s:K) (q b:Polynomial K) := b+C (2*s)*q
private noncomputable def secondH (s:K) (q b h:Polynomial K) := h+C s*b+C (s^2)*q
private noncomputable def secondM (s:K) (l m:Polynomial K) := m+C s*l

lemma depress_identity (a j c d s:K) (q b h l m k:Polynomial K)
    (hs:3*a*s+j=0) (r u v:K) :
    fullNumerator a j c d q b h l m k r (u+s*v) v=
      numerator a (c+2*j*s+3*a*s^2) (d+c*s+j*s^2+a*s^3)
        q (secondB s q b) (secondH s q b h) l (secondM s l m) k r u v := by
  simp only [fullNumerator,numerator,binary,secondB,secondH,secondM,eval_add,eval_mul,eval_C]
  linear_combination u^2*v*hs

lemma first_degrees (t:K) (q b h l m:Polynomial K)
    (hq:q.natDegree≤1) (hb:b.natDegree≤1) (hh:h.natDegree≤1)
    (hl:l.natDegree≤2) (hm:m.natDegree≤2) :
    (firstQ t q b h).natDegree≤1 ∧ (firstB t b h).natDegree≤1 ∧ (firstL t l m).natDegree≤2 := by
  refine ⟨?_,?_,?_⟩
  · unfold firstQ; compute_degree!
  · unfold firstB; compute_degree!
  · unfold firstL; compute_degree!

lemma second_degrees (s:K) (q b h l m:Polynomial K)
    (hq:q.natDegree≤1) (hb:b.natDegree≤1) (hh:h.natDegree≤1)
    (hl:l.natDegree≤2) (hm:m.natDegree≤2) :
    (secondB s q b).natDegree≤1 ∧ (secondH s q b h).natDegree≤1 ∧ (secondM s l m).natDegree≤2 := by
  refine ⟨?_,?_,?_⟩
  · unfold secondB; compute_degree!
  · unfold secondH; compute_degree!
  · unfold secondM; compute_degree!

/-- Combined base-coordinate equivalence (w,r unchanged). The inverse
performs first v→v+t*u, then the u-shift in the new coordinates. -/
private def baseShear (t s:K) : (Fin 4→K) ≃ (Fin 4→K) where
  toFun := fun x=>![x 0,x 1,x 2-s*(x 3-t*x 2),x 3-t*x 2]
  invFun := fun y=>![y 0,y 1,y 2+s*y 3,y 3+t*(y 2+s*y 3)]
  left_inv := by intro x; funext i; fin_cases i <;> simp <;> ring
  right_inv := by intro x; funext i; fin_cases i <;> simp <;> ring

lemma baseShear_inv_line (t s:K) (x v:Fin 4→K) (a:K) :
    (baseShear t s).symm (x+a•v)=(baseShear t s).symm x+a•(baseShear t s).symm v := by
  funext i
  fin_cases i <;> simp [baseShear,Pi.add_apply,smul_eq_mul] <;> ring

/-- From any actual degree≤3 numerator whose transverse binary cubic is
nonzero, extract univariate coefficients and losslessly choose a depressed
binary cubic with nonzero u³ coefficient. -/
theorem extract_and_depress (N:MvPolynomial (Fin 3) K) (hN:N.totalDegree≤3)
    (h2:(2:K)≠0) (h3:(3:K)≠0)
    (hn:(coefficientPoly N 3 0).coeff 0≠0∨(coefficientPoly N 2 1).coeff 0≠0∨
        (coefficientPoly N 1 2).coeff 0≠0∨(coefficientPoly N 0 3).coeff 0≠0)
    (S:Finset (Fin 4→K)) (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hgraph:∀ x∈S,x 1≠0 ∧ x 1*x 0=MvPolynomial.eval (Fin.tail x) N) :
    ∃ (T:Finset (Fin 4→K)) (a c d:K) (q b h l m k:Polynomial K),
      a≠0 ∧ T.card=S.card ∧ (∀ W⊆T,W.card=3→¬Collinear K (W:Set (Fin 4→K))) ∧
      q.natDegree≤1 ∧ b.natDegree≤1 ∧ h.natDegree≤1 ∧ l.natDegree≤2 ∧ m.natDegree≤2 ∧ k.natDegree≤3 ∧
      (∀ y∈T,y 1≠0 ∧ y 1*y 0=numerator a c d q b h l m k (y 1) (y 2) (y 3)) := by
  classical
  let a:=(coefficientPoly N 3 0).coeff 0
  let j:=(coefficientPoly N 2 1).coeff 0
  let c:=(coefficientPoly N 1 2).coeff 0
  let d:=(coefficientPoly N 0 3).coeff 0
  let q:=coefficientPoly N 2 0
  let b:=coefficientPoly N 1 1
  let h:=coefficientPoly N 0 2
  let l:=coefficientPoly N 1 0
  let m:=coefficientPoly N 0 1
  let k:=coefficientPoly N 0 0
  have hq:q.natDegree≤1:=coefficientPoly_degree N hN 2 0
  have hb:b.natDegree≤1:=coefficientPoly_degree N hN 1 1
  have hh:h.natDegree≤1:=coefficientPoly_degree N hN 0 2
  have hl:l.natDegree≤2:=coefficientPoly_degree N hN 1 0
  have hm:m.natDegree≤2:=coefficientPoly_degree N hN 0 1
  have hk:k.natDegree≤3:=coefficientPoly_degree N hN 0 0
  obtain ⟨t,ht⟩:=nonzero_binary_direction a j c d h2 h3 hn
  let a':=a+j*t+c*t^2+d*t^3
  let j':=j+2*c*t+3*d*t^2
  let c':=c+3*d*t
  let Q:=firstQ t q b h
  let B:=firstB t b h
  let L:=firstL t l m
  let s:= -j'/(3*a')
  have hs:3*a'*s+j'=0:=by
    dsimp [s]
    have ha':a'≠0:=ht
    field_simp [h3,ha'] <;> ring
  obtain ⟨hQ,hB,hL⟩:=first_degrees t q b h l m hq hb hh hl hm
  obtain ⟨hB',hH',hM'⟩:=second_degrees s Q B h L m hQ hB hh hL hm
  refine ⟨S.map (baseShear t s).toEmbedding,a',c'+2*j'*s+3*a'*s^2,d+c'*s+j'*s^2+a'*s^3,
    Q,secondB s Q B,secondH s Q B h,L,secondM s L m,k,ht,by simp,?_,hQ,hB',hH',hL,hM',hk,?_⟩
  · exact Green68OfficialSplitDenom.affine_equiv_cap (baseShear t s) (baseShear t s).symm
      (baseShear_inv_line t s) S cap
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    obtain ⟨hr,hx'⟩:=hgraph x hx
    refine ⟨hr,?_⟩
    have htup:Fin.tail x=(![x 1,x 2,x 3]:Fin 3→K):=by funext i;fin_cases i <;> rfl
    rw [htup,extracted_full N hN] at hx'
    have h1:=first_identity a j c d t q b h l m k (x 1) (x 2) (x 3-t*x 2)
    have h2:=depress_identity a' j' c' d s Q B h L m k hs (x 1)
      (x 2-s*(x 3-t*x 2)) (x 3-t*x 2)
    rw [sub_add_cancel] at h1 h2
    change x 1*x 0=_
    change fullNumerator a j c d q b h l m k (x 1) (x 2) (x 3)=_ at h1
    exact hx'.trans (h1.trans h2)

end Green68LinearDenominatorCoefficientExtract

namespace Green68LinearDenominatorCoefficientExtract
open Finset Polynomial Green68LinearDenominatorDerivativeNormal
variable {K:Type*} [Field K]

lemma normalize_identity_cube (a : K) (q b h l m k : Polynomial K)
    (ha:3*a≠0) (r u v:K) :
    let U:=shiftU a q
    numerator a 0 0 q b h l m k r (u+U.eval r) v =
    numerator a 0 0 0 b h (newL a 0 q b l U 0) (newM 0 0 b h m U 0)
      (newK a 0 0 q b h l m k U 0) r u v := by
  dsimp only
  have hU:3*a*(shiftU a q).eval r+q.eval r=0 := by
    simp only [shiftU,eval_mul,eval_neg,eval_C]
    calc
      _= -((3*a)*(3*a)⁻¹)*q.eval r+q.eval r := by ring
      _=0 := by rw [mul_inv_cancel₀ ha]; ring
  simp only [numerator,binary,newL,newM,newK,eval_add,eval_mul,eval_pow,eval_C,eval_zero]
  linear_combination u^2*hU

/-- For a pure cube the derivative span is one-dimensional. Remove just u². -/
theorem normalize_cap_cube (a : K) (q b h l m k : Polynomial K)
    (ha:3*a≠0)
    (hq:q.natDegree≤1) (hb:b.natDegree≤1) (hh:h.natDegree≤1)
    (hl:l.natDegree≤2) (hm:m.natDegree≤2) (hk:k.natDegree≤3)
    (S:Finset (Fin 4→K)) (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hgraph:∀ x∈S,x 1≠0 ∧ x 1*x 0=numerator a 0 0 q b h l m k (x 1) (x 2) (x 3)) :
    ∃ (T:Finset (Fin 4→K)) (l' m' k':Polynomial K),
      T.card=S.card ∧ (∀ W⊆T,W.card=3→¬Collinear K (W:Set (Fin 4→K))) ∧
      l'.natDegree≤2 ∧ m'.natDegree≤2 ∧ k'.natDegree≤3 ∧
      (∀ y∈T,y 1≠0 ∧ y 1*y 0=numerator a 0 0 0 b h l' m' k' (y 1) (y 2) (y 3)) := by
  classical
  let U:=shiftU a q
  have hU:U.natDegree≤1 := shiftU_degree a q hq
  obtain ⟨_,hL,hM,hK⟩:=new_coeff_degrees a 0 0 q b h l m k U 0 hq hb hh hl hm hk hU (by simp)
  refine ⟨S.map (shear U 0).toEmbedding,newL a 0 q b l U 0,
    newM 0 0 b h m U 0,newK a 0 0 q b h l m k U 0,by simp,?_,hL,hM,hK,?_⟩
  · exact Green68OfficialSplitDenom.affine_equiv_cap (shear U 0) _ (shear_inv_line U 0 hU (by simp)) S cap
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    obtain ⟨hr,hx'⟩:=hgraph x hx
    refine ⟨hr,?_⟩
    have hi:=normalize_identity_cube a q b h l m k ha (x 1) (x 2-U.eval (x 1)) (x 3)
    simp only [←show U=shiftU a q from rfl,sub_add_cancel] at hi
    change x 1*x 0=numerator a 0 0 0 b h _ _ _ (x 1) (x 2-U.eval (x 1)) (x 3-(0:Polynomial K).eval (x 1))
    simpa using hx'.trans hi

/-- The entire nonzero binary-transverse-cubic branch is reduced to three
explicit derivative-normalized shapes, arranged as one remaining hypothesis. -/
theorem extract_and_normalize (N:MvPolynomial (Fin 3) K) (hN:N.totalDegree≤3)
    (h2:(2:K)≠0) (h3:(3:K)≠0)
    (hn:(coefficientPoly N 3 0).coeff 0≠0∨(coefficientPoly N 2 1).coeff 0≠0∨
        (coefficientPoly N 1 2).coeff 0≠0∨(coefficientPoly N 0 3).coeff 0≠0)
    (S:Finset (Fin 4→K)) (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hgraph:∀ x∈S,x 1≠0 ∧ x 1*x 0=MvPolynomial.eval (Fin.tail x) N) :
    ∃ (T:Finset (Fin 4→K)) (a c d:K) (b h l m k:Polynomial K),
      a≠0 ∧ T.card=S.card ∧ (∀ W⊆T,W.card=3→¬Collinear K (W:Set (Fin 4→K))) ∧
      b.natDegree≤1 ∧ h.natDegree≤1 ∧ l.natDegree≤2 ∧ m.natDegree≤2 ∧ k.natDegree≤3 ∧
      (c≠0→b=0) ∧ (c=0→d≠0→h=0) ∧
      (∀ y∈T,y 1≠0 ∧ y 1*y 0=numerator a c d 0 b h l m k (y 1) (y 2) (y 3)) := by
  classical
  obtain ⟨U,a,c,d,q,b,h,l,m,k,ha,hU,hcap,hq,hb,hh,hl,hm,hk,hg⟩:=
    extract_and_depress N hN h2 h3 hn S cap hgraph
  by_cases hc:c=0
  · subst c
    by_cases hd:d=0
    · subst d
      obtain ⟨T,l',m',k',hT,hTcap,hL,hM,hK,hTg⟩:=
        normalize_cap_cube a q b h l m k (mul_ne_zero h3 ha) hq hb hh hl hm hk U hcap hg
      exact ⟨T,a,0,0,b,h,l',m',k',ha,hT.trans hU,hTcap,hb,hh,hL,hM,hK,by simp,by simp,hTg⟩
    · obtain ⟨T,l',m',k',hT,hTcap,hL,hM,hK,hTg⟩:=
        normalize_cap_pure a d q b h l m k (mul_ne_zero h3 ha) (mul_ne_zero h3 hd) hq hb hh hl hm hk U hcap hg
      exact ⟨T,a,0,d,b,0,l',m',k',ha,hT.trans hU,hTcap,hb,by simp,hL,hM,hK,by simp,by simp,hTg⟩
  · obtain ⟨T,h',l',m',k',hT,hTcap,hH,hL,hM,hK,hTg⟩:=
      normalize_cap a c d q b h l m k (mul_ne_zero h3 ha) (mul_ne_zero h2 hc) hq hb hh hl hm hk U hcap hg
    exact ⟨T,a,c,d,0,h',l',m',k',ha,hT.trans hU,hTcap,by simp,hH,hL,hM,hK,by simp,by simp [hc],hTg⟩

end Green68LinearDenominatorCoefficientExtract

namespace Green68OfficialLinearDenominatorChart
open Finset MvPolynomial Green68OfficialSplitDenom
variable {K:Type*} [Field K]

/-- Reuse the already-verified split denominator affine normalization with
second factor 1 to put every nonconstant degree-one denominator at r. -/
theorem normalized (N D:MvPolynomial (Fin 3) K) (hN:N.totalDegree≤3) (hD:D.totalDegree=1)
    (S:Finset (Fin 4→K)) (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hgraph:∀ x∈S,eval (Fin.tail x) D≠0 ∧ x 0*eval (Fin.tail x) D=eval (Fin.tail x) N) :
    ∃ (T:Finset (Fin 4→K)) (Q:MvPolynomial (Fin 3) K),T.card=S.card ∧ Q.totalDegree≤3 ∧
      (∀ U⊆T,U.card=3→¬Collinear K (U:Set (Fin 4→K))) ∧
      (∀ y∈T,y 1≠0 ∧ y 1*y 0=eval (Fin.tail y) Q) := by
  classical
  obtain ⟨a,b,c,d,hD',hn⟩:=degree_one_affine_nonconstant D hD
  let l:Fin 3→K:=![b,c,d]
  have hl:∃ i,l i≠0:=by
    rcases hn with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨i,hi⟩:=hl
  let e:=Equiv.swap i (0:Fin 3)
  let ll:=l∘e.symm
  have hb:ll 0≠0:=by simpa [ll,e] using hi
  let L:Fin 3→K:=0
  have hg:∀ y∈S,(a+∑ j:Fin 3,l j*y j.succ)≠0 ∧
      (1+∑ j:Fin 3,L j*y j.succ)≠0 ∧
      y 0*(a+∑ j:Fin 3,l j*y j.succ)*(1+∑ j:Fin 3,L j*y j.succ)=eval (Fin.tail y) N := by
    intro y hy
    have he:eval (Fin.tail y) D=a+∑ j:Fin 3,l j*y j.succ:=by
      rw [hD']; simp [l,Fin.tail,Fin.sum_univ_three]; ring
    obtain ⟨h1,h2⟩:=hgraph y hy
    rw [he] at h1 h2
    exact ⟨h1,by simp [L],by simpa [L] using h2⟩
  obtain ⟨U,P,hU,hP,hUcap,hUg⟩:=split_permute_core e a 1 l L N hN S cap hg
  have hg':∀ x∈U,(a+ll 0*x 1+ll 1*x 2+ll 2*x 3)≠0 ∧ (1+0*x 1+0*x 2+0*x 3)≠0 ∧
      x 0*(a+ll 0*x 1+ll 1*x 2+ll 2*x 3)*(1+0*x 1+0*x 2+0*x 3)=eval (Fin.tail x) P := by
    intro x hx
    have he:=hUg x hx
    have hL: a+∑ j:Fin 3,l (e.symm j)*x j.succ=a+ll 0*x 1+ll 1*x 2+ll 2*x 3:=by
      simp [ll,Fin.sum_univ_three];ring
    rw [hL] at he
    simpa [L] using he
  obtain ⟨T,Q,hT,hQ,hTcap,hTg⟩:=split_normalize_core a (ll 0) (ll 1) (ll 2) 1 0 0 0 hb P hP U hUcap hg'
  refine ⟨T,Q,hT.trans hU,hQ,hTcap,?_⟩
  intro y hy
  obtain ⟨hr,_,he⟩:=hTg y hy
  exact ⟨hr,by simpa [mul_comm] using he⟩

end Green68OfficialLinearDenominatorChart

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H1_R1_H1_R1
open Finset MvPolynomial
open Green68LinearDenominatorCoefficientExtract Green68LinearDenominatorDerivativeNormal
open scoped Classical

/-- Polynomial graphs, after eliminating the constant denominator. -/
def H1 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ S:Finset (Fin 4→ZMod p),Green68.MeetsLinesInAtMost 2 S→
    ∀ N:MvPolynomial (Fin 3) (ZMod p),N.totalDegree≤3→
    (∀ x∈S,x 0=eval (Fin.tail x) N)→(S.card:ℝ)≤C*(p:ℝ)^(2+ε)

/-- The quadratic-transverse residual; all occupied labels with square
leading discriminant have been discarded at O(p²) cost. -/
def H2 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ S:Finset (Fin 4→ZMod p),Green68.MeetsLinesInAtMost 2 S→
    ∀ q b h l m k:Polynomial (ZMod p),q.natDegree≤1→b.natDegree≤1→h.natDegree≤1→
    l.natDegree≤2→m.natDegree≤2→k.natDegree≤3→
    (∀ x∈S,x 1≠0 ∧ x 1*x 0=numerator 0 0 0 q b h l m k (x 1) (x 2) (x 3))→
    (∀ x∈S,¬IsSquare ((b.eval (x 1))^2-4*q.eval (x 1)*h.eval (x 1)))→
    (S.card:ℝ)≤C*(p:ℝ)^(2+ε)

/-- The nonzero transverse binary cubic normalized by its derivative span. -/
def H3 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ S:Finset (Fin 4→ZMod p),Green68.MeetsLinesInAtMost 2 S→
    ∀ (a c d:ZMod p) (b h l m k:Polynomial (ZMod p)),a≠0→
    b.natDegree≤1→h.natDegree≤1→l.natDegree≤2→m.natDegree≤2→k.natDegree≤3→
    (c≠0→b=0)→(c=0→d≠0→h=0)→
    (∀ x∈S,x 1≠0 ∧ x 1*x 0=numerator a c d 0 b h l m k (x 1) (x 2) (x 3))→
    (S.card:ℝ)≤C*(p:ℝ)^(2+ε)

theorem main : H1→H2→H3→OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H1_R1.H1 := by
  classical
  intro h1 h2 h3 ε hε
  obtain ⟨C1,hC1⟩:=h1 ε hε
  obtain ⟨C2,hC2⟩:=h2 ε hε
  obtain ⟨C3,hC3⟩:=h3 ε hε
  let M:=max 0 (max C1 (max C2 C3))
  have hM:0≤M:=le_max_left _ _
  have hc1:C1≤M:=(le_max_left _ _).trans (le_max_right _ _)
  have hc2:C2≤M:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hc3:C3≤M:=(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨M+2,?_⟩
  intro p hp hp3 S cap N D hN hD hg
  have hp1:(1:ℝ)≤(p:ℝ):=by exact_mod_cast hp.out.one_le
  have hpow:(p:ℝ)^2≤(p:ℝ)^(2+ε):=by
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hne2:(2:ZMod p)≠0:=by
    intro h
    have hdvd:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hh:=Nat.le_of_dvd (by decide : 0<2) hdvd
    omega
  have hne3:(3:ZMod p)≠0:=by
    intro h
    have hdvd:p∣3:=(ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have hh:=Nat.le_of_dvd (by decide : 0<3) hdvd
    omega
  by_cases hd:D.totalDegree=0
  · by_cases hS:S.Nonempty
    · obtain ⟨x,hx⟩:=hS
      have hD':D=MvPolynomial.C (D.coeff 0):=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
      let c:=D.coeff 0
      have hc:c≠0:=by
        have he:=(hg x hx).1
        rw [hD',eval_C] at he
        exact he
      let Q:=MvPolynomial.C c⁻¹*N
      have hQ:Q.totalDegree≤3:=by
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hN)
      have hQg:∀ y∈S,y 0=eval (Fin.tail y) Q:=by
        intro y hy
        have he:=(hg y hy).2
        rw [hD'] at he
        simp only [eval_C] at he
        calc
          y 0=eval (Fin.tail y) N/c:=(eq_div_iff hc).2 he
          _=eval (Fin.tail y) Q:=by simp [Q,div_eq_mul_inv,mul_comm]
      have h:=hC1 p hp3 S cap Q hQ hQg
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · have he:S=∅:=not_nonempty_iff_eq_empty.mp hS
      rw [he]; simp; positivity
  · have hd':D.totalDegree=1:=by omega
    obtain ⟨T,Q,hT,hQ,hcap,hQg⟩:=Green68OfficialLinearDenominatorChart.normalized N D hN hd' S cap hg
    by_cases H:(coefficientPoly Q 3 0).coeff 0≠0∨(coefficientPoly Q 2 1).coeff 0≠0∨
        (coefficientPoly Q 1 2).coeff 0≠0∨(coefficientPoly Q 0 3).coeff 0≠0
    · obtain ⟨U,a,c,d,b,h,l,m,k,ha,hU,hUcap,hb,hh,hl,hm,hk,hb0,hh0,hUg⟩:=
        extract_and_normalize Q hQ hne2 hne3 H T hcap hQg
      rw [←hT,←hU]
      exact (hC3 p hp3 U hUcap a c d b h l m k ha hb hh hl hm hk hb0 hh0 hUg).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · push_neg at H
      obtain ⟨h30,h21,h12,h03⟩:=H
      let q:=coefficientPoly Q 2 0
      let b:=coefficientPoly Q 1 1
      let h:=coefficientPoly Q 0 2
      let l:=coefficientPoly Q 1 0
      let m:=coefficientPoly Q 0 1
      let k:=coefficientPoly Q 0 0
      have hq:q.natDegree≤1:=coefficientPoly_degree Q hQ 2 0
      have hb:b.natDegree≤1:=coefficientPoly_degree Q hQ 1 1
      have hh:h.natDegree≤1:=coefficientPoly_degree Q hQ 0 2
      have hl:l.natDegree≤2:=coefficientPoly_degree Q hQ 1 0
      have hm:m.natDegree≤2:=coefficientPoly_degree Q hQ 0 1
      have hk:k.natDegree≤3:=coefficientPoly_degree Q hQ 0 0
      have hG:∀ y∈T,y 1≠0 ∧ y 1*y 0=numerator 0 0 0 q b h l m k (y 1) (y 2) (y 3):=by
        intro y hy
        obtain ⟨hr,he⟩:=hQg y hy
        refine ⟨hr,?_⟩
        have htail:Fin.tail y=(![y 1,y 2,y 3]:Fin 3→ZMod p):=by funext i;fin_cases i <;> rfl
        rw [htail,coefficientPoly_expand Q hQ,h30,h21,h12,h03] at he
        simpa [numerator,binary,q,b,h,l,m,k] using he
      let P:=fun x:Fin 4→ZMod p=>IsSquare ((b.eval (x 1))^2-4*q.eval (x 1)*h.eval (x 1))
      let W:=T.filter P
      let V:=T.filter fun x=>¬P x
      have hW:W⊆T:=filter_subset _ _
      have hV:V⊆T:=filter_subset _ _
      have hw:W.card≤2*p^2:=by
        simpa [ZMod.card] using all_isotropic_labels_bound q b h l m k hne2 W
          (fun U hU=>hcap U (hU.trans hW)) (fun x hx=>hG x (hW hx)) (fun x hx=>(mem_filter.mp hx).2)
      have hv: (V.card:ℝ)≤C2*(p:ℝ)^(2+ε):=
        hC2 p hp3 V (fun U hU=>hcap U (hU.trans hV)) q b h l m k hq hb hh hl hm hk
          (fun x hx=>hG x (hV hx)) (fun x hx=>(mem_filter.mp hx).2)
      have hpart:W.card+V.card=T.card:=card_filter_add_card_filter_not (s:=T) (p:=P)
      rw [←hT,←hpart,Nat.cast_add]
      calc
        (W.card:ℝ)+(V.card:ℝ)≤2*(p:ℝ)^2+C2*(p:ℝ)^(2+ε):=
          add_le_add (by exact_mod_cast hw) hv
        _≤2*(p:ℝ)^(2+ε)+M*(p:ℝ)^(2+ε):=
          add_le_add (mul_le_mul_of_nonneg_left hpow (by norm_num)) (mul_le_mul_of_nonneg_right hc2 (by positivity))
        _=(M+2)*(p:ℝ)^(2+ε):=by ring

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H1_R1_H1_R1
