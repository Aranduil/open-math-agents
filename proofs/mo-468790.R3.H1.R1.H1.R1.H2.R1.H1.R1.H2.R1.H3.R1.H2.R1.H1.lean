import OMAReductions.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

/-!
OpenAI, openai/math (Apache-2.0)
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
部分 Lean 移植来自 laurilehtinen，https://github.com/lefttosolve2/open-math-agents/pull/383012
本文按依赖裁剪、重组并修改证明，缩写原命名空间 OAI.NumberTheory.Transcendence 为 OAT。
-/

-- Curves.PeriodGeneration
section
section
noncomputable section
namespace OAT.Curves
open KaehlerDifferential Analytic
namespace regularWord
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
  {ι:k →+* ℂ} {x y z:Sol ι A} [IsAnalyticCurve (Sol ι A)]
lemma trans (γ:πpath x y) (δ:πpath y z) (w) :
    regularWord (γ.trans δ) w =
      ∑ i ∈ Finset.range (w.length+1),regularWord δ (w.take i) * regularWord γ (w.drop i):= by
  simp only [regularWord,iteratedIntegral_trans,Series.sum_splits,
    List.length_map,List.map_take,List.map_drop]
lemma mem_of_spanning (F:IntermediateField qbar ℂ)
    (hx:∀ a,x a ∈ F) (hy:∀ a,y a ∈ F) (γ:πpath x y)
    {α:Type} {ω:α→ Ω[A⁄k]}
    (hω:Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    (n:ℕ) (h:∀ w:List α,w.length ≤ n→ regularWord γ (w.map ω) ∈ F)
    (l:List Ω[A⁄k]) (hl:l.length ≤ n):regularWord γ l ∈ F:= by
  let M:AddSubgroup (πpath x y→ ℂ):= {
    carrier:= {f | f γ ∈ F}
    zero_mem':= zero_mem F
    add_mem':= fun hx hy => F.add_mem hx hy
    neg_mem':= fun hx => F.neg_mem hx }
  exact regularPathFn_mem M (fun a _ ha => F.mul_mem (hx a) ha) (fun a _ ha => F.mul_mem (hy a) ha)
    hω n h l hl
open Path.Homotopic.Quotient
private lemma comm_term (F:IntermediateField qbar ℂ) (p:πpath x y)
    (l:List Ω[A⁄k])
    (hx:∀ γ:πpath x x,∀ w,w.length ≤ l.length + 2→ regularWord γ w ∈ F)
    (hy:∀ γ:πpath y y,∀ w,w.length ≤ l.length + 2→ regularWord γ w ∈ F)
    (hp:∀ w,w.length ≤ l.length→ regularWord p w ∈ F)
    (γ:πpath x x) (a b) :
    regularWord p (a::l) * regularWord γ [b] -
      regularWord γ [a] * regularWord p (l ++ [b]) ∈ F:= by
  let δ:= p.symm.trans (γ.trans p)
  let w:= (a::l) ++ [b]
  have len:w.length = l.length + 2:= by simp [w]
  have eq:γ.trans p = p.trans δ:= by rw [← trans_assoc,trans_symm,refl_trans]
  have ea:regularWord γ [a] = regularWord δ [a]:= by
    have:regularWord (γ.trans p) [a] = regularWord (p.trans δ) [a]:= by rw [eq]
    rwa [single_trans,single_trans,add_comm,add_right_inj] at this
  have h₁:regularWord (γ.trans p) w - regularWord p w -
      regularWord p (a::l) * regularWord γ [b] ∈ F:= by
    rw [trans,Finset.sum_range_succ,List.take_length,List.drop_length,nil,mul_one,
      add_sub_cancel_right,len,Finset.sum_range_succ,
      show w.take (l.length+1) = a::l by simp [w],
      show w.drop (l.length+1) = [b] by simp [w],
      add_sub_cancel_right]
    refine sum_mem fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact mul_mem (hp _ (by rw [List.length_take]; omega))
      (hx _ _ (by rw [List.length_drop]; omega))
  have h₂:regularWord (p.trans δ) w - regularWord p w -
      regularWord γ [a] * regularWord p (l ++ [b]) ∈ F:= by
    rw [trans,Finset.sum_range_succ',List.take_zero,List.drop_zero,nil,one_mul,
      add_sub_cancel_right,len,Finset.sum_range_succ',
      show w.take 1 = [a] from rfl,show w.drop 1 = l ++ [b] from rfl,
      ea,add_sub_cancel_right]
    exact sum_mem fun i _ => mul_mem (hy _ _ (by rw [List.length_take]; omega))
      (hp _ (by rw [List.length_drop]; omega))
  rw [eq] at h₁
  simpa using sub_mem h₂ h₁
private lemma proportional {ι:Type*} (F:IntermediateField qbar ℂ)
    {f g:ι→ ℂ} (hf:∀ i,f i ∈ F) (hg:∀ i,g i ∈ F)
    {u v:ℂ} (hu:u ∉ F) (h:∀ i,u * g i - f i * v ∈ F) :
    ∃ c:ℂ,∀ i,c * f i = g i:= by
  have key (z) (hz:z ∈ F) (h:u * z ∈ F):z = 0:= by
    by_contra hn
    exact hu ((mul_div_cancel_right₀ u hn) ▸ div_mem h hz)
  by_cases hf':∀ i,f i = 0
  · exact ⟨0,fun i => (zero_mul _).trans (key _ (hg i) (by simpa [hf'] using h i)).symm⟩
  obtain ⟨j,hj⟩:= not_forall.mp hf'
  refine ⟨g j / f j,fun i => ?_⟩
  rw [div_mul_eq_mul_div,div_eq_iff hj,← sub_eq_zero]
  refine key _ (sub_mem (mul_mem (hg j) (hf i)) (mul_mem (hg i) (hf j))) ?_
  convert sub_mem (mul_mem (h j) (hf i)) (mul_mem (h i) (hf j)) using 1
  ring
open TensorProduct
theorem mem_of_loops [Perfect] [SmoothCurve k A] [ConnectedSpace (Sol ι A)]
    (F:IntermediateField qbar ℂ)
    (hr:2 ≤ Module.finrank ℂ (LoopChar x)) (p:πpath x y)
    (w:List Ω[A⁄k])
    (hx:∀ γ:πpath x x,∀ l,l.length ≤ w.length+1→ regularWord γ l ∈ F)
    (hy:∀ γ:πpath y y,∀ l,l.length ≤ w.length+1→ regularWord γ l ∈ F) :
    regularWord p w ∈ F:= by
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    cases w with
    | nil => rw [nil]; exact one_mem _
    | cons a l =>
      rw [List.length_cons] at hx hy
      have hp (u) (hu:u.length ≤ l.length):regularWord p u ∈ F :=
        ih u (Nat.lt_succ_of_le hu)
          (fun γ v h => hx γ v (by omega)) (fun γ v h => hy γ v (by omega))
      by_contra bad
      let:= ι.toAlgebra
      obtain ⟨e,he⟩:= Perfect.equiv_exists x
      let f:= e (1 ⊗ₜ[k] classOf k A a)
      refine not_le_of_gt (show 1 < _ from hr) (finrank_le_one f fun g => ?_)
      obtain ⟨g,rfl⟩:= e.surjective g
      induction g with
      | zero => exact ⟨0,by simp⟩
      | add g h hg hh =>
        obtain ⟨u,hu⟩:= hg
        obtain ⟨v,hv⟩:= hh
        exact ⟨u+v,by rw [add_smul,hu,hv,map_add]⟩
      | tmul z r =>
        obtain ⟨b,rfl⟩:= classOf_surjective k A r
        obtain ⟨c,hc⟩:= proportional F
          (fun γ => hx γ [a] (by simp)) (fun γ => hx γ [b] (by simp)) bad
          (fun γ => comm_term F p l hx hy hp γ a b)
        have heq:c • f = e (1 ⊗ₜ[k] classOf k A b):= by
          apply LoopChar.ext; intro γ
          simp only [f,LoopChar.smul_apply,he,hc]
        exact ⟨z * c,by rw [mul_smul,heq,← map_smul,smul_tmul',smul_eq_mul,mul_one]⟩
end regularWord
open Topology
lemma paths_component {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f:C(X,Y)) (hf:IsEmbedding f) (z:Y) (hz:Set.range f = pathComponent z) :
    ConnectedSpace X ∧ ∀ x y,Function.Surjective (fun γ:πpath x y => γ.map f):= by
  constructor
  · rw [hf.toHomeomorph.connectedSpace_iff,← isConnected_iff_connectedSpace,hz]
    exact isPathConnected_pathComponent.isConnected
  intro x y
  rintro ⟨p⟩
  have h:Joined z (f x):= (Set.ext_iff.mp hz _).mp (Set.mem_range_self _)
  have hall (t):p t ∈ Set.range f:= by
    rw [hz]
    exact h.trans ⟨(p.subpath 0 t).cast p.source.symm rfl⟩
  choose q hq using hall
  let r:Path x y:= ⟨⟨q,hf.continuous_iff.mpr (p.continuous.congr (fun t => (hq t).symm))⟩,
    hf.injective ((hq 0).trans p.source),hf.injective ((hq 1).trans p.target)⟩
  exact ⟨.mk r,congrArg (fun q => Path.Homotopic.Quotient.mk q) (Path.ext (funext hq))⟩
lemma restrict_algebraic {A B:Type} [CommRing A] [CommRing B]
    [Algebra qbar A] [Algebra qbar B] [Algebra A B] [IsScalarTower qbar A B]
    (s:A) [IsLocalization.Away s B] {y:Sol (algebraMap qbar ℂ) B}
    (hy:∀ a,y.restrict A a ∈ qbar) (b:B):y b ∈ qbar:= by
  obtain ⟨⟨a,t⟩,h⟩:= IsLocalization.surj (Submonoid.powers s) b
  change b * _ = _ at h
  have h':= congrArg y h
  rw [map_mul] at h'
  rw [(eq_div_iff ((IsLocalization.map_units B t).map y).ne_zero).mpr h']
  exact div_mem (hy _) (hy _)
noncomputable local instance curveAnalytic0 {k A:Type} [Field k] [CommRing A] [Algebra k A] {ι:k →+* ℂ} [CurveTopo] [SmoothCurve k A]:IsAnalyticCurve (Sol ι A):= analyticCurve
theorem exists_cover_of_period [CurveTopo] [CurveConn] [CurveComponents]
    [IteratedComparison] {z} (hz:z ∈ periods) :
    ∃ L:Line qbar,2 ≤ (L.poles (algebraMap qbar ℂ)).card ∧ ∃ B:Cover L,GeoConn qbar B ∧
      ∃ x y:Sol (algebraMap qbar ℂ) B,(∀ a,x a ∈ qbar) ∧ (∀ a,y a ∈ qbar) ∧
        ∃ (p:πpath x y),∃ w,z = regularWord p w:= by
  classical
  obtain ⟨A,_,_,_,x,y,hx,hy,p,w,rfl⟩:= (IteratedComparison.mem_periods_iff z).mp hz
  obtain ⟨e,-,he⟩:= CurveComponents.cut x
  let C:= Localization.Away e
  have hr:Set.range (Sol.restrict A (B:= C)) = pathComponent x:= by
    rw [Sol.range_restrict_away e]
    ext y
    exact isUnit_iff_ne_zero.trans (he y)
  obtain ⟨hc,hp⟩:= paths_component (Sol.restrictC A)
    (Sol.isOpenEmbedding_restrict_away C e).isEmbedding x hr
  obtain ⟨u,rfl⟩:= (Set.ext_iff.mp hr x).mpr (Joined.refl x)
  obtain ⟨v,rfl⟩:= (Set.ext_iff.mp hr y).mpr ⟨Quotient.out p⟩
  obtain ⟨p,rfl⟩:= hp u v p
  erw [regularWord.restrict p]
  obtain ⟨P,hP⟩:= exists_projection_through (algebraMap qbar ℂ) {u,v}
  obtain ⟨x,rfl⟩:= hP u (by simp)
  obtain ⟨y,rfl⟩:= hP v (by simp)
  obtain ⟨p,rfl⟩:= P.surjective_path (algebraMap qbar ℂ) x y p
  erw [regularWord.restrict p]
  exact ⟨P.L,P.two_le_poles (algebraMap qbar ℂ),P.B,
    (CurveConn.iff_connected _ (algebraMap qbar ℂ)).mpr ((P.connected_iff (algebraMap qbar ℂ)).mpr hc),x,y,
    restrict_algebraic P.s (restrict_algebraic e hx),
    restrict_algebraic P.s (restrict_algebraic e hy),
    p,_,rfl⟩
theorem OrdinaryLoopField.assemblyStep [CurveTopo] [CurveConn] [CurveComponents]
    [Perfect] [FreeCover] [IteratedComparison]:OrdinaryLoopField where
  upper:= regularWord.mem_periodField
  lower F h:= by
    refine IntermediateField.adjoin_le_iff.mpr (fun z hz => ?_)
    obtain ⟨L,hL,B,hB,x,y,hx,hy,p,w,rfl⟩:= exists_cover_of_period hz
    have:= hB.connected (algebraMap qbar ℂ)
    obtain ⟨β,_,⟨b⟩,-⟩:= FreeCover.basis_card B (algebraMap qbar ℂ)
    have hr:2 ≤ Module.finrank ℂ (LoopChar x):= by
      rw [b.finrank_loopChar]
      exact hL.trans b.card_poles_le
    have loop (z:Sol (algebraMap qbar ℂ) B) (hz:∀ a,z a ∈ qbar) (γ:πpath z z)
        (l:List Ω[B⁄qbar]):regularWord γ l ∈ F:= by
      obtain ⟨α,_,ω,hω,hh⟩:= h L hL B hB z hz l.length
      have hz' (a):z a ∈ F:= F.algebraMap_mem ⟨_,hz a⟩
      exact regularWord.mem_of_spanning F hz' hz' γ hω _ (hh γ) l le_rfl
    exact regularWord.mem_of_loops F hr p w
      (fun γ l _ => loop x hx γ l) (fun γ l _ => loop y hy γ l)
end OAT.Curves
end
end
end

-- Curves.Capture
section
section
noncomputable section
namespace OAT.Curves
open KaehlerDifferential Drive Groups
variable {K:IntermediateField ℚ ℂ}
noncomputable local instance curveAnalytic1 {k A:Type} [Field k] [CommRing A] [Algebra k A] {ι:k →+* ℂ} [CurveTopo] [SmoothCurve k A]:IsAnalyticCurve (Sol ι A):= analyticCurve
namespace PathFrame
variable [NumberField K]
variable {A α:Type} [CommRing A] [Algebra K A] [SmoothCurve K A] [Finite α] [DecidableEq α]
  (F:PathFrame K A α) [CurveTopo] [Perfect]
theorem matrixField_iff (n:ℕ) (M:IntermediateField qbar ℂ) :
    matrixField qbar (F.vertex n).P ≤ M ↔
      ∀ γ:πpath F.xc F.yc,∀ w:List Ω[A⁄K],w.length ≤ n→ regularWord γ w ∈ M:= by
  rw [matrixField_le_iff,vertex_P]
  simp_rw [F.b.compGL_row_mem F.basis]
  constructor
  · intro h γ
    refine regularWord.mem_of_spanning M
      (fun a => M.algebraMap_mem (inclQbar K (F.x a)))
      (fun a => M.algebraMap_mem (inclQbar K (F.y a)))
      γ F.basis.span n (fun w hw => h ⟨w,hw⟩ γ)
  · intro h w γ
    exact h γ _ ((List.length_map ..).trans_le w.2)
lemma word_mem_change (n:ℕ)
    {B:Type} [CommRing B] [Algebra qbar B] [SmoothCurve qbar B]
    {x y:Sol (algebraMap qbar ℂ) B} (hx:∀ b,x b ∈ qbar) (hy:∀ b,y b ∈ qbar)
    (f:A →+* B) (hf:IsChange (inclQbar K).toRingHom f)
    (xe:∀ a,x (f a) = F.xc a) (ye:∀ a,y (f a) = F.yc a)
    (γ:πpath x y) (w:List Ω[B⁄qbar]) (hw:w.length ≤ n) :
    regularWord γ w ∈ matrixField qbar (F.vertex n).P:= by
  let:= (inclQbar K).toRingHom.toAlgebra
  let:= f.toAlgebra
  let:= Algebra.compHom B (inclQbar K).toRingHom
  have:IsScalarTower K qbar B:= .of_algebraMap_eq fun _ => rfl
  have:IsScalarTower K A B:= .of_algebraMap_eq fun a => (hf.commutes a).symm
  change IsChange (algebraMap K qbar) (algebraMap A B) at hf
  have:Algebra.IsPushout K qbar A B :=
    ⟨.of_equiv hf.tensorEquiv.toLinearEquiv (fun a => by simp)⟩
  let g:= IsScalarTower.toAlgHom K A B
  let c:C(Sol (algebraMap qbar ℂ) B,Sol (algebraMap K ℂ) A):= ⟨_,(hf.solHomeomorph (algebraMap qbar ℂ)).continuous⟩
  let M:= matrixField qbar (F.vertex n).P
  refine regularWord.mem_of_spanning M (fun a => M.algebraMap_mem ⟨_,hx a⟩)
    (fun a => M.algebraMap_mem ⟨_,hy a⟩) γ
    (F.basis.baseChange g (HdR.isBaseChange ..)).span n ?_ w hw
  intro l hl
  have e:l.map (fun i => omegaMapTo qbar g (F.ω i)) =
      (l.map F.ω).map (omegaMapTo qbar g):= (List.map_map ..).symm
  have ex:c x = F.xc:= Sol.ext xe
  have ey:c y = F.yc:= Sol.ext ye
  rw [e,← regularWord.mapTo γ g c (fun _ _ => rfl),← regularWord.cast _ ex.symm ey.symm]
  exact (F.matrixField_iff n M).mp le_rfl _ _ ((List.length_map ..).trans_le hl)
end PathFrame
namespace LoopCapture
open IntermediateField
private lemma finite_periods {s:Set ℂ} (hs:s.Finite) (h:s ⊆ periodField) :
    ∃ t:Set ℂ,t.Finite ∧ t.Nonempty ∧ t ⊆ periods ∧ s ⊆ adjoin qbar t:= by
  choose u hu he using fun x:s => exists_finset_of_mem_adjoin (h x.2)
  have:= hs.fintype
  refine ⟨insert 0 (⋃ x,(u x:Set ℂ)),(Set.finite_iUnion (fun _ => Finset.finite_toSet _)).insert 0,
    ⟨0,Set.mem_insert ..⟩,Set.insert_subset (log_mem_periods (by simp)) (Set.iUnion_subset hu),?_⟩
  intro x hx
  exact adjoin.mono qbar _ _
    ((Set.subset_iUnion (fun a => (u a:Set ℂ)) ⟨x,hx⟩).trans (Set.subset_insert ..)) (he ⟨x,hx⟩)
private def Catches (K:IntermediateField ℚ ℂ) (s:Set ℂ) :=
  ∃ (ι:Type) (_:DecidableEq ι) (_:Fintype ι) (V:Vertex K ι),
    Loops V ∧ s ⊆ matrixField qbar V.P
private lemma catches_union {s t} (hs:Catches K s) (ht:Catches K t) :
    Catches K (s ∪ t):= by
  obtain ⟨ι,_,_,V,hv,hs⟩:= hs
  obtain ⟨κ,_,_,W,hw,ht⟩:= ht
  refine ⟨_,_,_,V.sum W,hv.sum hw,?_⟩
  rw [matrixField_sum]
  exact Set.union_subset (hs.trans (SetLike.coe_subset_coe.mpr le_sup_left))
    (ht.trans (SetLike.coe_subset_coe.mpr le_sup_right))
private lemma catches_finite {s:Set ℂ} (hs:s.Finite) (hne:s.Nonempty)
    (h:∀ x ∈ s,Catches K {x}):Catches K s:= by
  induction s,hs using Set.Finite.induction_on with
  | empty => simp at hne
  | @insert x s _ _ ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs'
    · simpa using h x (Set.mem_insert ..)
    rw [← Set.singleton_union]
    exact catches_union (h x (Set.mem_insert ..)) (ih hs' (fun a ha => h a (.inr ha)))
variable [CurveTopo] [CurveConn] [FreeCover] [FreeCurve] [Perfect]
private lemma catches_cover [NumberField K]
    {L:Line qbar} (hL:2 ≤ (L.poles (algebraMap qbar ℂ)).card)
    {B:Cover L} (hB:GeoConn qbar B)
    {x y:Sol (algebraMap qbar ℂ) B} (hx:∀ b,x b ∈ qbar) (hy:∀ b,y b ∈ qbar)
    {L':Line K} {A:Cover L'} (e:Cover.Change (inclQbar K).toRingHom A B)
    (x' y':Sol (.id K) A) (xe:∀ a,x (e a) = x' a) (ye:∀ a,y (e a) = y' a)
    (p:πpath x y) (w:List Ω[B⁄qbar]) :
    Catches K {regularWord p w}:= by
  classical
  have:= hB.connected (algebraMap qbar ℂ)
  let g:Sol (algebraMap qbar ℂ) B ≃ₜ Sol (algebraMap K ℂ) A:= e.homeo rfl
  have:= g.connectedSpace_iff.mp this
  have hA:= (CurveConn.iff_connected _ _).mpr this
  have hL':2 ≤ (L'.poles (algebraMap K ℂ)).card:= by rw [e.line.poles] at hL; exact hL
  obtain ⟨β,_,⟨b⟩,-⟩:= FreeCover.basis_card B (algebraMap qbar ℂ)
  have hr:2 ≤ Module.finrank ℂ (LoopChar x):= by
    rw [b.finrank_loopChar]; exact hL.trans b.card_poles_le
  let n:= w.length + 1
  obtain ⟨α,_,F,hF,hF'⟩:= PathFrame.exists_frame x' x'
  obtain ⟨δ,_,G,hG,hG'⟩:= PathFrame.exists_frame y' y'
  have v:= Loops.frame hL' A hA F (hF.trans hF'.symm) n (Nat.succ_pos _)
  have t:= Loops.frame hL' A hA G (hG.trans hG'.symm) n (Nat.succ_pos _)
  refine ⟨_,_,_,_,v.sum t,Set.singleton_subset_iff.mpr ?_⟩
  rw [matrixField_sum]
  subst x' y'
  refine regularWord.mem_of_loops _ hr p w ?_ ?_
  · exact fun γ l hl => (le_sup_left (a:= matrixField qbar _))
      (F.word_mem_change n hx hx _ e.isChange xe (by rw [PathFrame.yc,hF']; exact xe) γ l hl)
  · exact fun γ l hl => (le_sup_right (b:= matrixField qbar _))
      (G.word_mem_change n hy hy _ e.isChange ye (by rw [PathFrame.yc,hG']; exact ye) γ l hl)
theorem assemblyStep [CurveComponents] [IteratedComparison]:LoopCapture where
  capture E _ s hs h:= by
    obtain ⟨t,ht,hne,htp,hst⟩:= finite_periods hs h
    have:= ht.fintype
    choose L hL B hB x y hx hy p w hw using
      fun z:t => exists_cover_of_period (htp z.property)
    choose x' hx' using fun z => exists_extend_of_mem_range (x z)
      (fun a => ⟨⟨_,hx z a⟩,rfl⟩)
    choose y' hy' using fun z => exists_extend_of_mem_range (y z)
      (fun a => ⟨⟨_,hy z a⟩,rfl⟩)
    let i:qbar:= ⟨Complex.I,IsIntegral.of_pow (n:= 2) (by decide)
      (Complex.I_sq.symm ▸ isIntegral_one.neg)⟩
    obtain ⟨K,_,_,hK,hi,he⟩:= Cover.spread_qbar B (fun _ => Set.finite_empty)
      (fun z => (Set.finite_singleton (x' z)).insert (y' z)) (Set.finite_singleton i) E
    obtain ⟨u,hu⟩:= hi (Set.mem_singleton i)
    have hi:(u:ℂ) = Complex.I:= congrArg Subtype.val hu
    refine ⟨K,inferInstance,hK,hi ▸ u.property,?_⟩
    suffices Catches K t by
      obtain ⟨_,_,_,V,hV,htV⟩:= this
      exact ⟨_,_,_,V,hV,fun z hz => adjoin_le_iff.mpr htV (hst hz)⟩
    refine catches_finite ht hne ?_
    intro z hz
    lift z to t using hz
    rw [hw]
    obtain ⟨L',A,e,-,ep⟩:= he z
    obtain ⟨a,ha⟩:= ep (x' z) (.inr rfl)
    obtain ⟨b,hb⟩:= ep (y' z) (.inl rfl)
    exact catches_cover (hL z) (hB z) (hx z) (hy z) e a b
      (fun d => (hx' z _).symm.trans (congrArg Subtype.val (ha d).symm))
      (fun d => (hy' z _).symm.trans (congrArg Subtype.val (hb d).symm))
      (p z) (w z)
end LoopCapture
end OAT.Curves
end
end
end

theorem OMA.solution : OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  exact @OAT.Curves.LoopCapture.assemblyStep
