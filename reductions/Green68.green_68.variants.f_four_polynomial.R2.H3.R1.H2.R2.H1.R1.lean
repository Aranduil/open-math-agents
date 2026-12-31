import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2
import Mathlib

/-! Coordinate-linear graph extraction. Credit @eetswa7 with OpenAI Dot agents. -/
namespace Green68CoordinateLinearExtract
open MvPolynomial Finset
variable {K:Type*} [Field K]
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

theorem finSuccEquiv_rename_succ (Q : MvPolynomial (Fin 3) K) :
    finSuccEquiv K 3 (rename Fin.succ Q) = Polynomial.C Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp,finSuccEquiv_X_succ]

theorem rational_coordinate_form (F : MvPolynomial (Fin 4) K) (h : F.degreeOf 0≤1) :
    F=X 0*rename Fin.succ (((finSuccEquiv K 3 F).coeff 1))-rename Fin.succ ((-(finSuccEquiv K 3 F).coeff 0)) := by
  let A := finSuccEquiv K 3 F
  have hdeg : A.natDegree<2 := by
    dsimp [A]; rw [natDegree_finSuccEquiv]; omega
  have hpoly : A=Polynomial.C (A.coeff 0)+Polynomial.C (A.coeff 1)*Polynomial.X := by
    calc
      _ = ∑ i∈range 2,Polynomial.C (A.coeff i)*Polynomial.X^i := A.as_sum_range_C_mul_X_pow' hdeg
      _ = _ := by simp [Finset.sum_range_succ]
  apply (finSuccEquiv K 3).injective
  rw [map_sub,map_mul,finSuccEquiv_X_zero,finSuccEquiv_rename_succ,finSuccEquiv_rename_succ]
  change A=Polynomial.X*Polynomial.C (A.coeff 1)-Polynomial.C (-A.coeff 0)
  rw [map_neg,sub_neg_eq_add]
  exact hpoly.trans (by ring)

theorem numerator_denominator_degree (F : MvPolynomial (Fin 4) K) (hF : F.totalDegree≤3) :
    ((-(finSuccEquiv K 3 F).coeff 0)).totalDegree≤3 ∧ (((finSuccEquiv K 3 F).coeff 1)).totalDegree≤2 := by
  constructor
  · dsimp
    by_cases hz : (finSuccEquiv K 3 F).coeff 0=0
    · simp [hz]
    · have hh := (totalDegree_coeff_finSuccEquiv_add_le F 0 hz).trans hF
      simpa using hh
  · dsimp
    by_cases hz : (finSuccEquiv K 3 F).coeff 1=0
    · simp [hz]
    · have hh := (totalDegree_coeff_finSuccEquiv_add_le F 1 hz).trans hF
      omega

theorem rational_coordinate_eval (F : MvPolynomial (Fin 4) K) (h : F.degreeOf 0≤1)
    (x : Fin 4→K) :
    eval x F=x 0*(eval) (Fin.tail x) (((finSuccEquiv K 3 F).coeff 1))-(eval) (Fin.tail x) ((-(finSuccEquiv K 3 F).coeff 0)) := by
  nth_rw 1 [rational_coordinate_form F h]
  simp [eval_rename,Function.comp_def]
  rfl

theorem tail_fiber_card_le [DecidableEq K] (B:Finset (Fin 4→K))
    (hcap : ∀ S⊆B,S.card=3 → ¬Collinear K (S:Set (Fin 4→K)))
    (u:Fin 3→K) : (B.filter (fun x=>Fin.tail x=u)).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ (B.filter (fun x=>Fin.tail x=u)).card by omega)
  apply hcap S (hS.trans (filter_subset _ _)) hcard
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨Fin.cons 0 u,Fin.cons 1 (0:Fin 3→K),?_⟩
  intro x hx
  have htail := (mem_filter.mp (hS hx)).2
  refine ⟨x 0,?_⟩
  change x=x 0 • Fin.cons 1 (0:Fin 3→K)+Fin.cons 0 u
  funext j
  refine Fin.cases ?_ (fun k=>?_) j
  · simp
  · simpa [Fin.tail] using congrFun htail k

theorem poly_zero_card_le (p:ℕ) [Fact p.Prime]
    (D:MvPolynomial (Fin 3) (ZMod p)) (hD:D≠0) :
    (univ.filter (fun u:Fin 3→ZMod p=>eval u D=0)).card ≤ D.totalDegree*p^2 := by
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

theorem tail_zero_cap_bound (p:ℕ) [Fact p.Prime]
    (D:MvPolynomial (Fin 3) (ZMod p)) (hD:D≠0)
    (B:Finset (Fin 4→ZMod p)) (cap:Green68.MeetsLinesInAtMost 2 B)
    (hz:∀ x∈B,eval (Fin.tail x) D=0) :
    B.card ≤ 2*(D.totalDegree*p^2) := by
  classical
  let R := (univ:Finset (Fin 3→ZMod p)).filter (fun u=>eval u D=0)
  have hmem : ∀ x∈B,Fin.tail x∈R := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,hz x hx⟩
  calc
    B.card = ∑ u∈R,(B.filter (fun x=>Fin.tail x=u)).card :=
      card_eq_sum_card_fiberwise (f:=Fin.tail) (s:=B) (t:=R) (fun x hx=>hmem x hx)
    _ ≤ ∑ _u∈R,2 := sum_le_sum (fun u _=>tail_fiber_card_le B cap u)
    _ = 2*R.card := by simp [mul_comm]
    _ ≤ 2*(D.totalDegree*p^2) := Nat.mul_le_mul_left _ (poly_zero_card_le p D hD)

set_option maxHeartbeats 2000000 in
theorem coordinate_linear_cap_graph_extract
    (p:ℕ) [Fact p.Prime] (F:MvPolynomial (Fin 4) (ZMod p))
    (hF:F.totalDegree ≤ 3) (hFn:F≠0) (i:Fin 4) (hi:F.degreeOf i ≤ 1)
    (B:Finset (Fin 4→ZMod p)) (cap:Green68.MeetsLinesInAtMost 2 B)
    (hz:∀ x∈B,eval x F=0) :
    B.card ≤ 6*p^2 ∨ ∃ (A:Finset (Fin 4→ZMod p)) (N D:MvPolynomial (Fin 3) (ZMod p)),
      B.card ≤ A.card+4*p^2 ∧ N.totalDegree ≤ 3 ∧ D≠0 ∧ D.totalDegree ≤ 2 ∧
      Green68.MeetsLinesInAtMost 2 A ∧
      (∀ y∈A,eval (Fin.tail y) D≠0 ∧ y 0*eval (Fin.tail y) D=eval (Fin.tail y) N) := by
  classical
  let e := Equiv.swap i (0:Fin 4)
  have hei : e i=0 := Equiv.swap_apply_left _ _
  let E : (Fin 4→ZMod p) ≃ (Fin 4→ZMod p) :=
    {toFun:=fun x=>x ∘ e.symm, invFun:=fun x=>x ∘ e,
      left_inv:=by intro x;ext j;simp, right_inv:=by intro x;ext j;simp}
  let G := rename e F
  let U := B.map E.toEmbedding
  have hGdeg : G.totalDegree ≤ 3 := (totalDegree_renameEquiv e F).le.trans hF
  have hGn : G≠0 := by
    intro heq
    apply hFn
    apply rename_injective e e.injective
    simpa [G] using heq
  have hGi : G.degreeOf 0 ≤ 1 := by
    simpa [G,hei] using (degreeOf_rename_of_injective (p:=F) e.injective i).le.trans hi
  have hUcap : Green68.MeetsLinesInAtMost 2 U :=
    affine_equiv_cap E E.symm (by intros;rfl) B cap
  have hUzero : ∀ x∈U,eval x G=0 := by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    change eval (E x) (rename e F)=0
    rw [eval_rename]
    have he : (E x) ∘ e=x := by funext j;simp [E,Function.comp_def]
    rw [he]
    exact hz x hx
  have hUcard : U.card=B.card := by simp [U]
  let N := - (finSuccEquiv (ZMod p) 3 G).coeff 0
  let D := (finSuccEquiv (ZMod p) 3 G).coeff 1
  obtain ⟨hN,hD⟩ := numerator_denominator_degree G hGdeg
  have hform : G=X 0*rename Fin.succ D-rename Fin.succ N := rational_coordinate_form G hGi
  have heval : ∀ x∈U,x 0*eval (Fin.tail x) D=eval (Fin.tail x) N := by
    intro x hx
    have h := hUzero x hx
    rw [rational_coordinate_eval G hGi,sub_eq_zero] at h
    exact h
  by_cases hn : D=0
  · left
    have hnN : N≠0 := by
      intro h
      exact hGn (by rw [hform,hn,h];simp)
    have hzeroN : ∀ x∈U,eval (Fin.tail x) N=0 := by
      intro x hx
      have h := heval x hx
      simpa [hn] using h.symm
    have h := tail_zero_cap_bound p N hnN U hUcap hzeroN
    rw [←hUcard]
    calc U.card ≤ 2*(N.totalDegree*p^2) := h
      _ ≤ 6*p^2 := by
        calc 2*(N.totalDegree*p^2) ≤ 2*(3*p^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hN)
          _ = 6*p^2 := by ring
  · right
    let A := U.filter (fun x=>eval (Fin.tail x) D≠0)
    let Ebad := U.filter (fun x=>eval (Fin.tail x) D=0)
    have hbadcap : Green68.MeetsLinesInAtMost 2 Ebad := fun S hS=>hUcap S (hS.trans (filter_subset _ _))
    have hbad := tail_zero_cap_bound p D hn Ebad hbadcap (fun x hx=>(mem_filter.mp hx).2)
    have hbad' : Ebad.card ≤ 4*p^2 := by
      calc Ebad.card ≤ 2*(D.totalDegree*p^2) := hbad
        _ ≤ 2*(2*p^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD)
        _ = 4*p^2 := by ring
    have hsplit : A.card+Ebad.card=U.card := by
      exact (Nat.add_comm _ _).trans (Finset.card_filter_add_card_filter_not (s:=U) (fun x=>eval (Fin.tail x) D=0))
    refine ⟨A,N,D,?_,hN,hn,hD,fun S hS=>hUcap S (hS.trans (filter_subset _ _)),?_⟩
    · omega
    · intro y hy
      exact ⟨(mem_filter.mp hy).2,heval y (mem_filter.mp hy).1⟩
end Green68CoordinateLinearExtract


/-! Lemma-only split denominator normalization for a future official reduction.
Credit @eetswa7 with OpenAI Dot agents. Refactors the prior rational graph
classification and lossless chart proof, without requiring a line-free point.
Source: https://github.com/eetswa7/open-math-agents/blob/5a46294750540ca7b6283c426d8b3a759078e0d4/research/Green68ProjectiveSingularModelBoundExactFC.lean
-/
namespace Green68OfficialSplitDenom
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
    (hg : ∀ i,(g i).totalDegree   ≤   1) (P:MvPolynomial σ K) :
    (bind₁ g P).totalDegree   ≤   P.totalDegree := by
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

theorem nonzero_polynomial_degree_zero_isUnit (D : MvPolynomial (Fin 3) K) (hne : D≠0)
    (hdeg : D.totalDegree=0) : IsUnit D := by
  rw [isUnit_iff_totalDegree_of_isReduced]
  refine ⟨isUnit_iff_ne_zero.mpr ?_,hdeg⟩
  intro hc
  apply hne
  rw [totalDegree_eq_zero_iff_eq_C.mp hdeg,hc,map_zero]

theorem denominator_cases (D : MvPolynomial (Fin 3) K) (hne : D≠0) (hd : D.totalDegree ≤ 2) :
    D.totalDegree=0 ∨ D.totalDegree=1 ∨
      (D.totalDegree=2 ∧ Irreducible D) ∨
      ∃ U V : MvPolynomial (Fin 3) K,D=U*V ∧ U.totalDegree=1 ∧ V.totalDegree=1 := by
  classical
  by_cases h0 : D.totalDegree=0
  · exact Or.inl h0
  by_cases h1 : D.totalDegree=1
  · exact Or.inr (Or.inl h1)
  have h2 : D.totalDegree=2 := by omega
  by_cases hirr : Irreducible D
  · exact Or.inr (Or.inr (Or.inl ⟨h2,hirr⟩))
  · right; right; right
    rw [irreducible_iff] at hirr
    push_neg at hirr
    have hnunit : ¬IsUnit D := by
      intro hu
      have hz := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
      omega
    obtain ⟨U,V,hD,hU,hV⟩ := hirr hnunit
    have hUnz : U≠0 := by intro hh; apply hne; simp [hD,hh]
    have hVnz : V≠0 := by intro hh; apply hne; simp [hD,hh]
    have hUpos : 0<U.totalDegree := by
      by_contra! hh
      exact hU (nonzero_polynomial_degree_zero_isUnit U hUnz (by omega))
    have hVpos : 0<V.totalDegree := by
      by_contra! hh
      exact hV (nonzero_polynomial_degree_zero_isUnit V hVnz (by omega))
    have hsum : U.totalDegree+V.totalDegree=2 := by
      rw [← totalDegree_mul_of_isDomain hUnz hVnz,← hD,h2]
    exact ⟨U,V,hD,by omega,by omega⟩

theorem degree_le_one_support_shape (Q : MvPolynomial (Fin 3) K) (hQ : Q.totalDegree ≤ 1)
    {m : Fin 3→₀ ℕ} (hm : m∈Q.support) :
    m=0 ∨ m=Finsupp.single 0 1 ∨ m=Finsupp.single 1 1 ∨ m=Finsupp.single 2 1 := by
  have hdeg := (le_totalDegree hm).trans hQ
  change m.degree ≤ 1 at hdeg
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_three] at hdeg
  have hc : (m 0=0 ∧ m 1=0 ∧ m 2=0) ∨ m 0=1 ∨ m 1=1 ∨ m 2=1 := by omega
  rcases hc with h|h|h|h
  · left; ext i; fin_cases i <;> simp [h.1,h.2.1,h.2.2]
  · right; left
    ext i; fin_cases i <;> simp [Finsupp.single_apply] <;> omega
  · right; right; left
    ext i; fin_cases i <;> simp [Finsupp.single_apply] <;> omega
  · right; right; right
    ext i; fin_cases i <;> simp [Finsupp.single_apply] <;> omega

theorem degree_le_one_affine (Q : MvPolynomial (Fin 3) K) (hQ : Q.totalDegree ≤ 1) :
    ∃ a b c d : K,Q=C a+C b*X 0+C c*X 1+C d*X 2 := by
  classical
  let S : Finset (Fin 3→₀ ℕ) := {0,Finsupp.single 0 1,Finsupp.single 1 1,Finsupp.single 2 1}
  have hsub : Q.support⊆S := by
    intro m hm
    simpa [S] using degree_le_one_support_shape Q hQ hm
  have hsum : (∑ m∈S,monomial m (Q.coeff m))=Q := by
    calc
      _ = ∑ m∈Q.support,monomial m (Q.coeff m) := by
        symm
        apply sum_subset hsub
        intro m hm hnot
        rw [notMem_support_iff.mp hnot,monomial_zero]
      _ = Q := support_sum_monomial_coeff Q
  have hmono (i : Fin 3) (r : K) : monomial (Finsupp.single i 1) r=C r*X i := by
    rw [← add_zero (Finsupp.single i 1),monomial_single_add,pow_one,monomial_zero']
    ring
  refine ⟨Q.coeff 0,Q.coeff (Finsupp.single 0 1),Q.coeff (Finsupp.single 1 1),
    Q.coeff (Finsupp.single 2 1),?_⟩
  nth_rw 1 [← hsum]
  have h0 : (0 : Fin 3→₀ℕ)∉({Finsupp.single 0 1,Finsupp.single 1 1,Finsupp.single 2 1} : Finset (Fin 3→₀ℕ)) := by simp [Finsupp.single_eq_zero,eq_comm]
  have h1 : (Finsupp.single 0 1 : Fin 3→₀ℕ)∉({Finsupp.single 1 1,Finsupp.single 2 1} : Finset (Fin 3→₀ℕ)) := by simp [Finsupp.single_eq_single_iff]
  have h2 : (Finsupp.single 1 1 : Fin 3→₀ℕ)∉({Finsupp.single 2 1} : Finset (Fin 3→₀ℕ)) := by simp [Finsupp.single_eq_single_iff]
  change (∑ m∈({0,Finsupp.single 0 1,Finsupp.single 1 1,Finsupp.single 2 1}:Finset (Fin 3→₀ℕ)),monomial m (Q.coeff m)) = _
  rw [sum_insert h0,sum_insert h1,sum_insert h2,sum_singleton]
  simp [hmono,monomial_zero',add_assoc]

theorem degree_one_affine_nonconstant (Q : MvPolynomial (Fin 3) K) (hQ : Q.totalDegree=1) :
    ∃ a b c d : K,Q=C a+C b*X 0+C c*X 1+C d*X 2 ∧ (b≠0 ∨ c≠0 ∨ d≠0) := by
  obtain ⟨a,b,c,d,h⟩ := degree_le_one_affine Q (by omega)
  refine ⟨a,b,c,d,h,?_⟩
  by_contra! hz
  rw [h,hz.1,hz.2.1,hz.2.2] at hQ
  simp at hQ


theorem split_permute_core (e:Fin 3≃Fin 3) (a A:K) (l L:Fin 3→K)
    (P:MvPolynomial (Fin 3) K) (hP:P.totalDegree  ≤  3)
    (S:Finset (Fin 4→K)) (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hgraph:∀ x∈S, (a+∑ i:Fin 3,l i*x i.succ)≠0 ∧
      (A+∑ i:Fin 3,L i*x i.succ)≠0 ∧
      x 0*(a+∑ i:Fin 3,l i*x i.succ)*(A+∑ i:Fin 3,L i*x i.succ)=eval (Fin.tail x) P) :
    ∃ (T:Finset (Fin 4→K)) (Q:MvPolynomial (Fin 3) K),
      T.card=S.card ∧ Q.totalDegree  ≤  3 ∧
      (∀ U⊆T,U.card=3→¬Collinear K (U:Set (Fin 4→K))) ∧
      (∀ y∈T, (a+∑ i:Fin 3,l (e.symm i)*y i.succ)≠0 ∧
        (A+∑ i:Fin 3,L (e.symm i)*y i.succ)≠0 ∧
        y 0*(a+∑ i:Fin 3,l (e.symm i)*y i.succ)*(A+∑ i:Fin 3,L (e.symm i)*y i.succ)=
          eval (Fin.tail y) Q) := by
  classical
  let E : (Fin 4→K) ≃ (Fin 4→K) := {
    toFun := fun x=>Fin.cons (x 0) (Fin.tail x ∘ e.symm)
    invFun := fun x=>Fin.cons (x 0) (Fin.tail x ∘ e)
    left_inv := by intro x; ext j; refine Fin.cases ?_ (fun i=>?_) j <;> simp [Fin.tail]
    right_inv := by intro x; ext j; refine Fin.cases ?_ (fun i=>?_) j <;> simp [Fin.tail] }
  let Q:=rename e P
  have hz (x:Fin 4→K) : E x 0=x 0 := rfl
  have hf (u : K) (m : Fin 3→K) (x:Fin 4→K) :
      u+∑ i:Fin 3,m (e.symm i)*(E x) i.succ=u+∑ i:Fin 3,m i*x i.succ := by
    congr 1
    apply Fintype.sum_equiv e.symm
    intro i
    rfl
  have heval (x:Fin 4→K) : eval (Fin.tail (E x)) Q=eval (Fin.tail x) P := by
    change eval (Fin.tail (E x)) (rename e P)=eval (Fin.tail x) P
    rw [eval_rename]
    have h : Fin.tail (E x) ∘ e=Fin.tail x := by
      ext i
      simp [E,Fin.tail]
    rw [h]
  have hsym : ∀ x v (t:K), E.symm (x+t • v)=E.symm x+t • E.symm v := by
    intro x v t
    ext j
    refine Fin.cases ?_ (fun i=>?_) j <;> rfl
  refine ⟨S.map E.toEmbedding,Q,by simp,(totalDegree_rename_le e P).trans hP,
    affine_equiv_cap E E.symm hsym S cap,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
  simp only [Equiv.toEmbedding_apply,hz,hf,heval]
  exact hgraph x hx

theorem split_normalize_core (a b c d A B C D : K) (hb:b≠0) (P:MvPolynomial (Fin 3) K)
    (hP:P.totalDegree  ≤  3) (S:Finset (Fin 4→K)) (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hgraph:∀ x∈S, (a+b*x 1+c*x 2+d*x 3)≠0 ∧ (A+B*x 1+C*x 2+D*x 3)≠0 ∧
      x 0*(a+b*x 1+c*x 2+d*x 3)*(A+B*x 1+C*x 2+D*x 3)=eval (Fin.tail x) P) :
    ∃ (T:Finset (Fin 4→K)) (Q:MvPolynomial (Fin 3) K),
      T.card=S.card ∧ Q.totalDegree  ≤  3 ∧
      (∀ U⊆T,U.card=3→¬Collinear K (U:Set (Fin 4→K))) ∧
      (∀ y∈T, y 1≠0 ∧ ((A-B*a/b)+(B/b)*y 1+(C-B*c/b)*y 2+(D-B*d/b)*y 3)≠0 ∧
        y 0*y 1*((A-B*a/b)+(B/b)*y 1+(C-B*c/b)*y 2+(D-B*d/b)*y 3)=eval (Fin.tail y) Q) := by
  classical
  let E : (Fin 4→K) ≃ (Fin 4→K) := {
    toFun := fun x=>![x 0,a+b*x 1+c*x 2+d*x 3,x 2,x 3]
    invFun := fun y=>![y 0,(y 1-a-c*y 2-d*y 3)/b,y 2,y 3]
    left_inv := by intro x; funext i; fin_cases i <;> simp <;> field_simp [hb] <;> ring
    right_inv := by intro x; funext i; fin_cases i <;> simp <;> field_simp [hb] <;> ring }
  let R := fun v:Fin 4→K => ![v 0,(v 1-c*v 2-d*v 3)/b,v 2,v 3]
  have hsym : ∀ x v (t:K), E.symm (x+t • v)=E.symm x+t • R v := by
    intro x v t
    ext i; fin_cases i <;> simp [E,R] <;> field_simp [hb] <;> ring
  let sub : Fin 3→MvPolynomial (Fin 3) K := ![MvPolynomial.C b⁻¹*(X 0-MvPolynomial.C a-MvPolynomial.C c*X 1-MvPolynomial.C d*X 2),X 1,X 2]
  let Q := bind₁ sub P
  have hsub (i:Fin 3) : (sub i).totalDegree  ≤  1 := by
    fin_cases i <;> simp [sub]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    simp only [sub_eq_add_neg]
    apply (totalDegree_add _ _).trans
    apply max_le
    · apply (totalDegree_add _ _).trans
      apply max_le
      · apply (totalDegree_add _ _).trans
        simp
      · rw [totalDegree_neg]
        exact (totalDegree_mul _ _).trans (by simp)
    · rw [totalDegree_neg]
      exact (totalDegree_mul _ _).trans (by simp)
  have hf (y:Fin 4→K) :
      a+b*(E.symm y) 1+c*(E.symm y) 2+d*(E.symm y) 3=y 1 := by
    simp [E]
    field_simp [hb]
    ring
  have hg (y:Fin 4→K) :
      A+B*(E.symm y) 1+C*(E.symm y) 2+D*(E.symm y) 3=
      (A-B*a/b)+(B/b)*y 1+(C-B*c/b)*y 2+(D-B*d/b)*y 3 := by
    simp [E]
    field_simp [hb]
    ring
  have heval (y:Fin 4→K) : eval (Fin.tail y) Q=eval (Fin.tail (E.symm y)) P := by
    change eval₂Hom (RingHom.id K) (Fin.tail y) (bind₁ sub P)=_
    rw [eval₂Hom_bind₁]
    change eval (fun i=>eval (Fin.tail y) (sub i)) P=_
    congr 2
    funext i
    fin_cases i <;> simp [sub,E,Fin.tail,div_eq_mul_inv,mul_comm]
  have hz (y:Fin 4→K) : (E.symm y) 0=y 0:=rfl
  refine ⟨S.map E.toEmbedding,Q,by simp,(bind_affine_degree_le _ hsub P).trans hP,
    affine_equiv_cap E R hsym S cap,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
  simp only [Equiv.toEmbedding_apply]
  obtain ⟨h1,h2,h3⟩:=hgraph x hx
  have h1' := hf (E x)
  have h2' := hg (E x)
  have h3' := heval (E x)
  have h0 := hz (E x)
  simp only [Equiv.symm_apply_apply] at h1' h2' h3' h0
  rw [← h2',← h1',h3',← h0]
  exact ⟨h1,h2,h3⟩

theorem swap_split_core [DecidableEq K] (P : MvPolynomial (Fin 3) K)
    (hP : P.totalDegree  ≤  3) (a b c d : K) (S : Finset (Fin 4→K))
    (cap : ∀ U⊆S,U.card=3→¬Collinear K (U:Set (Fin 4→K)))
    (hgraph : ∀ y∈S,y 1≠0 ∧ (a+b*y 1+c*y 2+d*y 3)≠0 ∧
      y 0*y 1*(a+b*y 1+c*y 2+d*y 3)=eval (Fin.tail y) P) :
    ∃ (T : Finset (Fin 4→K)) (N D : MvPolynomial (Fin 3) K),
      T.card=S.card ∧ N.totalDegree  ≤  3 ∧ D.totalDegree  ≤  1 ∧
      (∀ U⊆T,U.card=3→¬Collinear K (U:Set (Fin 4→K))) ∧
      (∀ y∈T,eval (Fin.tail y) D≠0 ∧ y 0*eval (Fin.tail y) D=eval (Fin.tail y) N) := by
  classical
  let swap := fun y : Fin 4→K => ![y 0/y 1,(y 1)⁻¹,y 2/y 1,y 3/y 1]
  let exp := fun m : Fin 3→₀ ℕ => Finsupp.equivFunOnFinite.symm ![3-m.degree,m 1,m 2]
  let N := ∑ m∈P.support,monomial (exp m) (P.coeff m)
  let D : MvPolynomial (Fin 3) K := C b+C a*X 0+C c*X 1+C d*X 2
  have hdeg (m) (hm : m∈P.support) : m 0+m 1+m 2  ≤  3 := by
    have h := (le_totalDegree hm).trans hP
    change m.degree  ≤  3 at h
    simpa [Finsupp.degree_eq_sum,Fin.sum_univ_three] using h
  have hN : N.totalDegree  ≤  3 := by
    unfold N
    apply totalDegree_finsetSum_le
    intro m hm
    apply (totalDegree_monomial_le _ _).trans
    have hd := hdeg m hm
    simp [exp,Finsupp.sum_fintype,Finsupp.degree_eq_sum,Fin.sum_univ_three]
    omega
  have hD : D.totalDegree  ≤  1 := by
    unfold D
    apply (totalDegree_add _ _).trans
    apply max_le
    · apply (totalDegree_add _ _).trans
      apply max_le
      · apply (totalDegree_add _ _).trans
        apply max_le
        · simp
        · exact (totalDegree_mul _ _).trans (by simp)
      · exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)
  have hEval (t u v : K) (ht:t≠0) :
      t^3*eval ![t⁻¹,u/t,v/t] N=eval ![t,u,v] P := by
    dsimp only [N]
    rw [map_sum,eval_eq',Finset.mul_sum]
    apply sum_congr rfl
    intro m hm
    have hd := hdeg m hm
    have he : m.degree=m 0+m 1+m 2 := by simp [Finsupp.degree_eq_sum,Fin.sum_univ_three]
    have hpow : t^(m 0)*t^(3-m.degree)*t^(m 1)*t^(m 2)=t^3 := by
      simp only [← pow_add]
      congr 1
      omega
    rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
    simp [exp,Fin.prod_univ_three,div_pow,inv_pow]
    field_simp [ht]
    linear_combination -(P.coeff m*u^(m 1)*v^(m 2))*hpow
  have hchart : ∀ y∈S,y 1≠0 := fun y hy=>(hgraph y hy).1
  obtain ⟨hcard,hcap⟩ := chart_swap_cap S cap hchart
  refine ⟨S.image swap,N,D,hcard,hN,hD,hcap,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
  obtain ⟨ht,hf,hg⟩:=hgraph x hx
  have hE : x 1*eval (Fin.tail (swap x)) D=a+b*x 1+c*x 2+d*x 3 := by
    simp [D,swap,Fin.tail]
    field_simp [ht]
    ring
  have h1 : (![x 1,x 2,x 3] : Fin 3→K)=Fin.tail x := by
    funext i; fin_cases i <;> rfl
  have h2 : (![(x 1)⁻¹,x 2/x 1,x 3/x 1] : Fin 3→K)=Fin.tail (swap x) := by
    funext i; fin_cases i <;> rfl
  have hh := hEval (x 1) (x 2) (x 3) ht
  rw [h1,h2,← hg,← hE] at hh
  refine ⟨?_,?_⟩
  · intro h
    rw [h,mul_zero] at hE
    exact hf hE.symm
  · change (x 0/x 1)*eval (Fin.tail (swap x)) D=eval (Fin.tail (swap x)) N
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff ht).mpr
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    linear_combination -hh

theorem reducible_denominator_cap_chart [DecidableEq K]
    (P D1 D2 : MvPolynomial (Fin 3) K) (hP : P.totalDegree  ≤  3)
    (h1 : D1.totalDegree=1) (h2 : D2.totalDegree=1)
    (S : Finset (Fin 4→K)) (cap : ∀ U⊆S,U.card=3→¬Collinear K (U:Set (Fin 4→K)))
    (hgraph : ∀ y∈S,eval (Fin.tail y) (D1*D2)≠0 ∧
      y 0*eval (Fin.tail y) (D1*D2)=eval (Fin.tail y) P) :
    ∃ (T : Finset (Fin 4→K)) (N D : MvPolynomial (Fin 3) K),
      T.card=S.card ∧ N.totalDegree  ≤  3 ∧ D.totalDegree  ≤  1 ∧
      (∀ U⊆T,U.card=3→¬Collinear K (U:Set (Fin 4→K))) ∧
      (∀ y∈T,eval (Fin.tail y) D≠0 ∧ y 0*eval (Fin.tail y) D=eval (Fin.tail y) N) := by
  obtain ⟨a,b,c,d,hD1,hD1ne⟩:=degree_one_affine_nonconstant D1 h1
  obtain ⟨A,B,C,D,hD2,hD2ne⟩:=degree_one_affine_nonconstant D2 h2
  let l : Fin 3→K := ![b,c,d]
  let L : Fin 3→K := ![B,C,D]
  have hl:∃ j,l j≠0:=by
    rcases hD1ne with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨i,hi⟩:=hl
  let e := Equiv.swap i (0:Fin 3)
  let ll:=l∘e.symm
  let LL:=L∘e.symm
  have hb : ll 0≠0 :=by simpa [ll,e] using hi
  have hGraph : ∀ y∈S, (a+∑ i:Fin 3,l i*y i.succ)≠0 ∧
      (A+∑ i:Fin 3,L i*y i.succ)≠0 ∧
      y 0*(a+∑ i:Fin 3,l i*y i.succ)*(A+∑ i:Fin 3,L i*y i.succ)=eval (Fin.tail y) P := by
    intro y hy
    obtain ⟨hn,hg⟩:=hgraph y hy
    have hE : eval (Fin.tail y) (D1*D2)=
        (a+∑ i:Fin 3,l i*y i.succ)*(A+∑ i:Fin 3,L i*y i.succ) := by
      rw [hD1,hD2]
      simp [l,L,Fin.sum_univ_three,Fin.tail]
      ring
    rw [hE] at hn hg
    exact ⟨left_ne_zero_of_mul hn,right_ne_zero_of_mul hn,by simpa [mul_assoc] using hg⟩
  obtain ⟨U,Q,hU,hQ,hcap,hg⟩:=split_permute_core e a A l L P hP S cap hGraph
  have hg' : ∀ x∈U, (a+ll 0*x 1+ll 1*x 2+ll 2*x 3)≠0 ∧
      (A+LL 0*x 1+LL 1*x 2+LL 2*x 3)≠0 ∧
      x 0*(a+ll 0*x 1+ll 1*x 2+ll 2*x 3)*(A+LL 0*x 1+LL 1*x 2+LL 2*x 3)=eval (Fin.tail x) Q := by
    intro x hx
    have hh:=hg x hx
    have hL1 : a+∑ i:Fin 3,l (e.symm i)*x i.succ=a+ll 0*x 1+ll 1*x 2+ll 2*x 3 := by
      simp [ll,Fin.sum_univ_three]
      ring
    have hL2 : A+∑ i:Fin 3,L (e.symm i)*x i.succ=A+LL 0*x 1+LL 1*x 2+LL 2*x 3 := by
      simp [LL,Fin.sum_univ_three]
      ring
    rw [hL1,hL2] at hh
    exact hh
  obtain ⟨V,R,hV,hR,hVcap,hVg⟩:=split_normalize_core a (ll 0) (ll 1) (ll 2)
    A (LL 0) (LL 1) (LL 2) hb Q hQ U hcap hg'
  obtain ⟨T,N,D',hT,hN,hD,hTcap,hTg⟩ := swap_split_core R hR
    (A-LL 0*a/ll 0) (LL 0/ll 0) (LL 1-LL 0*ll 1/ll 0) (LL 2-LL 0*ll 2/ll 0) V hVcap hVg
  exact ⟨T,N,D',hT.trans (hV.trans hU),hN,hD,hTcap,hTg⟩

end Green68OfficialSplitDenom


-- Credit @eetswa7 with OpenAI Dot agents.
-- Future reduction of the coordinate-linear cubic cap class to two rational
-- graph models. The deleted vertical-zero fibres cost at most 4p².
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H1_R1
open MvPolynomial Finset

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    ∀ A : Finset (Fin 4 → ZMod p), Green68.MeetsLinesInAtMost 2 A →
    ∀ N D : MvPolynomial (Fin 3) (ZMod p), N.totalDegree ≤ 3 → D.totalDegree ≤ 1 →
      (∀ y∈A, eval (Fin.tail y) D≠0 ∧ y 0*eval (Fin.tail y) D=eval (Fin.tail y) N) →
      (A.card : ℝ) ≤ C * (p : ℝ) ^ (2+ε)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    ∀ A : Finset (Fin 4 → ZMod p), Green68.MeetsLinesInAtMost 2 A →
    ∀ N D : MvPolynomial (Fin 3) (ZMod p), N.totalDegree ≤ 3 →
      D.totalDegree=2 → Irreducible D →
      (∀ y∈A, eval (Fin.tail y) D≠0 ∧ y 0*eval (Fin.tail y) D=eval (Fin.tail y) N) →
      (A.card : ℝ) ≤ C * (p : ℝ) ^ (2+ε)

theorem main : H1 → H2 →
    OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2.H1 := by
  classical
  intro hlo hquad ε hε
  obtain ⟨C1,h1⟩ := hlo ε hε
  obtain ⟨C2,h2⟩ := hquad ε hε
  let M := max 0 (max C1 C2)
  have hM : 0 ≤ M := le_max_left _ _
  have hC1 : C1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : C2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M+6,?_⟩
  intro p hp hlarge B cap F hnz hdeg hcoord hz
  have hp1 : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.out.one_lt.le
  have hp2 : (p:ℝ)^2 ≤ (p:ℝ)^(2+ε) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  obtain ⟨i,hi⟩ := hcoord
  rcases Green68CoordinateLinearExtract.coordinate_linear_cap_graph_extract p F hdeg hnz i hi B cap hz with
    hsmall | ⟨A,N,D,hcard,hN,hDn,hD,hcap,hg⟩
  · calc
      _ ≤ 6*(p:ℝ)^2 := by exact_mod_cast hsmall
      _ ≤ 6*(p:ℝ)^(2+ε) := mul_le_mul_of_nonneg_left hp2 (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hsize : (A.card:ℝ) ≤ M*(p:ℝ)^(2+ε) := by
      rcases Green68OfficialSplitDenom.denominator_cases D hDn hD with d0|d1|hirr|⟨D1,D2,hfact,hD1,hD2⟩
      · exact (h1 p hlarge A hcap N D hN (by omega) hg).trans
          (mul_le_mul_of_nonneg_right hC1 (by positivity))
      · exact (h1 p hlarge A hcap N D hN (by omega) hg).trans
          (mul_le_mul_of_nonneg_right hC1 (by positivity))
      · exact (h2 p hlarge A hcap N D hN hirr.1 hirr.2 hg).trans
          (mul_le_mul_of_nonneg_right hC2 (by positivity))
      · have hg' : ∀ y∈A,eval (Fin.tail y) (D1*D2)≠0 ∧
            y 0*eval (Fin.tail y) (D1*D2)=eval (Fin.tail y) N := by
          rw [←hfact]
          exact hg
        obtain ⟨T,N',D',hT,hN',hD',hTcap,hTg⟩ :=
          Green68OfficialSplitDenom.reducible_denominator_cap_chart N D1 D2 hN hD1 hD2 A hcap hg'
        rw [←hT]
        exact (h1 p hlarge T hTcap N' D' hN' hD' hTg).trans
          (mul_le_mul_of_nonneg_right hC1 (by positivity))
    calc
      _ ≤ (A.card:ℝ)+4*(p:ℝ)^2 := by exact_mod_cast hcard
      _ ≤ M*(p:ℝ)^(2+ε)+4*(p:ℝ)^(2+ε) :=
        add_le_add hsize (mul_le_mul_of_nonneg_left hp2 (by norm_num))
      _ ≤ _ := by
        rw [←add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H1_R1
